#!/usr/bin/env python3
"""
Deterministic Yosys+ABC benchmarking, structural inspection, equivalence checking,
and cycle-exact RTLIL JSON simulation for the `rtlil-verified-opt` skill.

All operations match Graphiti's single-clock RTLIL semantics
(`Graphiti/Projects/RTLIL/JsonImport.lean` & `JsonSemantics.lean`).
"""

from __future__ import annotations

import argparse
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict, deque
from pathlib import Path
from typing import Any

SUPPORTED_CELL_TYPES = {
    "$not", "$pos", "$neg", "$reduce_and", "$reduce_or", "$logic_not",
    "$and", "$or", "$xor", "$xnor", "$add", "$sub", "$mul",
    "$shl", "$shr", "$sshr", "$eq", "$ne", "$lt", "$le", "$gt", "$ge",
    "$logic_and", "$logic_or",
    "$mux", "$pmux", "$lut",
    "$ff", "$dff", "$dffe", "$sdff", "$sdffe", "$sdffce",
    "$mem_v2",
}

SEQ_CELL_TYPES = {"$ff", "$dff", "$dffe", "$sdff", "$sdffe", "$sdffce", "$mem_v2"}


def find_yosys(explicit: str | None = None) -> str:
    candidates = [
        explicit,
        os.environ.get("YOSYS_BIN"),
        shutil.which("yosys"),
        shutil.which("yowasp-yosys"),
        "/tmp/yosys-venv/bin/yowasp-yosys",
    ]
    for c in candidates:
        if c and Path(c).exists():
            return c
    raise FileNotFoundError(
        "Could not locate Yosys binary. Pass --yosys or set YOSYS_BIN."
    )


def common_cwd(paths: list[Path]) -> Path:
    resolved = [p.resolve() for p in paths]
    dirs = [p if p.is_dir() else p.parent for p in resolved]
    if not dirs:
        return Path.cwd()
    return Path(os.path.commonpath([str(d) for d in dirs]))


def rel_for_yosys(path: Path, cwd: Path) -> str:
    return os.path.relpath(path.resolve(), cwd.resolve())


def run_yosys(yosys_bin: str, script: str, cwd: Path) -> tuple[int, str]:
    with tempfile.TemporaryDirectory(prefix=".rtlil_bench_log_", dir=str(cwd)) as td:
        log_rel = os.path.relpath(Path(td) / "yosys.log", cwd)
        log_abs = Path(td) / "yosys.log"
        cmd = [yosys_bin, "-q", "-l", log_rel, "-p", script]
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        log_text = log_abs.read_text(errors="replace") if log_abs.exists() else ""
        if proc.stdout:
            log_text = log_text + "\n" + proc.stdout
        return proc.returncode, log_text


def parse_param_int(val: Any, default: int = 0) -> int:
    if val is None:
        return default
    if isinstance(val, int):
        return val
    s = str(val).strip()
    if not s:
        return default
    if all(ch in "01" for ch in s):
        return int(s, 2)
    try:
        return int(s, 0)
    except ValueError:
        return default


def format_bits_compact(bits: list[Any]) -> str:
    if not bits:
        return "[]"
    if all(isinstance(b, int) for b in bits):
        lo = bits[0]
        if bits == list(range(lo, lo + len(bits))):
            return f"freshNetBits {lo} {len(bits)}" if len(bits) > 1 else f"[net {lo}]"
    if all(b in ("0", "1") for b in bits):
        val = sum((1 << i) for i, b in enumerate(bits) if b == "1")
        return f"const({len(bits)}'d{val})"
    # Summarize runs
    if len(bits) <= 6:
        return str(bits)
    return f"[{bits[0]}..{bits[-1]}](w={len(bits)})"


def load_module(json_path: Path, top: str) -> dict[str, Any]:
    data = json.loads(json_path.read_text())
    mods = data.get("modules", {})
    if top not in mods:
        raise KeyError(f"Module '{top}' not found in {json_path} (found: {list(mods.keys())})")
    return mods[top]


def analyze_json_health(mod: dict[str, Any]) -> dict[str, Any]:
    cells = mod.get("cells", {})
    unknown_types = sorted({c["type"] for c in cells.values() if c["type"] not in SUPPORTED_CELL_TYPES})
    clocks = set()
    has_xz = False
    max_bit = 1
    for p in mod.get("ports", {}).values():
        for b in p.get("bits", []):
            if isinstance(b, int):
                max_bit = max(max_bit, b)
            elif b in ("x", "z"):
                has_xz = True
    for c in cells.values():
        ctype = c["type"]
        conns = c.get("connections", {})
        if ctype in {"$dff", "$dffe", "$sdff", "$sdffe", "$sdffce"} and "CLK" in conns:
            clocks.add(tuple(conns["CLK"]))
        for bs in conns.values():
            for b in bs:
                if isinstance(b, int):
                    max_bit = max(max_bit, b)
                elif b in ("x", "z"):
                    has_xz = True
    return {
        "num_ports": len(mod.get("ports", {})),
        "num_cells": len(cells),
        "num_nets": len(mod.get("netnames", {})),
        "next_free_bit_id": max_bit + 1,
        "single_clock_domain": len(clocks) <= 1,
        "clock_nets": [list(c) for c in sorted(clocks)],
        "unknown_cell_types": unknown_types,
        "has_xz": has_xz,
    }


# ---------------------------------------------------------------------------
# Subcommand: ingest
# ---------------------------------------------------------------------------

def cmd_ingest(args: argparse.Namespace) -> int:
    yosys = find_yosys(args.yosys)
    out_path = Path(args.out).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    inc_paths = [Path(d).resolve() for d in (args.include or [])]
    v_paths = [Path(v).resolve() for v in args.verilog]
    cwd = common_cwd([out_path, *inc_paths, *v_paths])
    inc_flags = " ".join(f"-I {rel_for_yosys(d, cwd)}" for d in inc_paths)
    v_files = " ".join(rel_for_yosys(v, cwd) for v in v_paths)
    out_rel = rel_for_yosys(out_path, cwd)
    script = (
        f"read_verilog {inc_flags} {v_files}; "
        f"hierarchy -check -top {args.top}; "
        f"flatten; proc; opt_clean; memory -nomap; opt_clean; "
        f"check -assert; write_json {out_rel}"
    )
    rc, log = run_yosys(yosys, script, cwd)
    if rc != 0:
        sys.stderr.write(f"Yosys ingest failed (rc={rc}):\n{log[-3000:]}\n")
        return rc
    mod = load_module(out_path, args.top)
    health = analyze_json_health(mod)
    result = {"top": args.top, "out": str(out_path), **health}
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"Ingested {args.top} -> {out_path}")
        print(
            f"  ports={health['num_ports']} cells={health['num_cells']} "
            f"nets={health['num_nets']} nextFreeBitId={health['next_free_bit_id']}"
        )
        print(
            f"  singleClock={health['single_clock_domain']} "
            f"unknownCells={health['unknown_cell_types']} hasXZ={health['has_xz']}"
        )
    return 0


# ---------------------------------------------------------------------------
# Subcommand: inspect
# ---------------------------------------------------------------------------

def cmd_inspect(args: argparse.Namespace) -> int:
    json_path = Path(args.input).resolve()
    mod = load_module(json_path, args.top)
    health = analyze_json_health(mod)

    # Reverse map bit -> public net names
    bit_to_nets: dict[int, list[str]] = defaultdict(list)
    net_summary = []
    for nname in sorted(mod.get("netnames", {}).keys()):
        ninfo = mod["netnames"][nname]
        bits = ninfo.get("bits", [])
        hide = ninfo.get("hide_name", 0)
        if not hide:
            net_summary.append({"name": nname, "width": len(bits), "bits": format_bits_compact(bits)})
            for b in bits:
                if isinstance(b, int):
                    bit_to_nets[b].append(nname)

    ports_out = []
    for pname in sorted(mod.get("ports", {}).keys()):
        pinfo = mod["ports"][pname]
        bits = pinfo.get("bits", [])
        ports_out.append({
            "name": pname,
            "direction": pinfo["direction"],
            "width": len(bits),
            "bits": format_bits_compact(bits),
        })

    # Alphabetically sorted cells — matches Lean `JsonImport` cell index `hv.cellAt i`!
    sorted_cell_names = sorted(mod.get("cells", {}).keys())
    cells_out = []
    wide_arith = []
    mux_candidates = []
    bit_driver: dict[int, tuple[int, str, str]] = {}

    for idx, cname in enumerate(sorted_cell_names):
        c = mod["cells"][cname]
        ctype = c["type"]
        conns = c.get("connections", {})
        params = c.get("parameters", {})
        y_bits = conns.get("Y") or conns.get("Q") or []
        for b in y_bits:
            if isinstance(b, int):
                bit_driver[b] = (idx, cname, ctype)

        conns_fmt = {k: format_bits_compact(v) for k, v in sorted(conns.items())}
        cells_out.append({
            "index": idx,
            "name": cname,
            "type": ctype,
            "width": len(y_bits),
            "connections": conns_fmt,
        })
        if ctype in {"$mul", "$add", "$sub"} and (ctype == "$mul" or len(y_bits) >= 13):
            wide_arith.append({"index": idx, "name": cname, "type": ctype, "y_width": len(y_bits)})
        if ctype == "$mux" and len(y_bits) >= 4:
            mux_candidates.append((idx, cname, conns))

    # Detect muxes whose A and B inputs are driven by same-type arithmetic/mux cells (sharing candidates)
    sharing_hints = []
    for idx, cname, conns in mux_candidates:
        a_drvs = {bit_driver[b][0] for b in conns.get("A", []) if isinstance(b, int) and b in bit_driver}
        b_drvs = {bit_driver[b][0] for b in conns.get("B", []) if isinstance(b, int) and b in bit_driver}
        if len(a_drvs) == 1 and len(b_drvs) == 1:
            ai, bi = next(iter(a_drvs)), next(iter(b_drvs))
            if ai != bi:
                ac, bc = cells_out[ai], cells_out[bi]
                sharing_hints.append({
                    "mux_index": idx,
                    "mux_name": cname,
                    "a_driver": f"[{ai}] {ac['type']} {ac['name']}",
                    "b_driver": f"[{bi}] {bc['type']} {bc['name']}",
                })

    # Count cell types
    type_counts: dict[str, int] = defaultdict(int)
    ff_bits = 0
    for c in cells_out:
        type_counts[c["type"]] += 1
        if c["type"] in {"$ff", "$dff", "$dffe", "$sdff", "$sdffe", "$sdffce"}:
            ff_bits += c["width"]

    report = {
        "top": args.top,
        "health": health,
        "ff_bits_rtlil": ff_bits,
        "cell_type_counts": dict(sorted(type_counts.items())),
        "ports": ports_out,
        "wide_arith_hotspots": wide_arith,
        "mux_sharing_hints": sharing_hints,
        "public_nets": net_summary,
        "cells": cells_out,
    }
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(f"=== Structural Inspection: {args.top} ({json_path.name}) ===")
        print(f"Health: {health}")
        print(f"RTLIL FF bits: {ff_bits} | Cell types: {dict(sorted(type_counts.items()))}")
        print("\n-- Ports --")
        for p in ports_out:
            print(f"  {p['direction']:6s} {p['name']:18s} w={p['width']:3d}  {p['bits']}")
        print("\n-- Wide Arithmetic Hotspots --")
        for h in wide_arith:
            print(f"  [{h['index']:3d}] {h['type']:6s} w={h['y_width']:3d}  {h['name']}")
        if sharing_hints:
            print("\n-- Mux Resource-Sharing Hints --")
            for s in sharing_hints:
                print(f"  mux [{s['mux_index']}] {s['mux_name']}: A={s['a_driver']} | B={s['b_driver']}")
        print("\n-- Public Nets --")
        for n in net_summary:
            print(f"  {n['name']:28s} w={n['width']:3d}  {n['bits']}")
        print("\n-- Cells (Lean `hv.cellAt` order) --")
        for c in cells_out:
            print(f"  [{c['index']:3d}] {c['type']:11s} w={c['width']:3d}  {c['name']}  {c['connections']}")
    return 0


# ---------------------------------------------------------------------------
# Subcommand: bench
# ---------------------------------------------------------------------------

def parse_yosys_stat(log: str, top: str) -> dict[str, Any]:
    # Extract the LAST `=== <top> ===` section from `stat` using lookahead
    # so the closing delimiter never consumes the next `=== <top> ===` header.
    pattern = rf"===\s+{re.escape(top)}\s+===(.*?)(?=\n===\s+|\nEnd of script|\Z)"
    matches = re.findall(pattern, log, flags=re.DOTALL)
    section = matches[-1] if matches else log

    cell_breakdown: dict[str, int] = {}
    total_cells = None
    for line in section.splitlines():
        m_tot = re.match(r"^\s+(\d+)\s+cells\s*$", line)
        if m_tot:
            total_cells = int(m_tot.group(1))
        m_cell = re.match(r"^\s+(\d+)\s+(\S+)\s*$", line)
        if m_cell:
            cnt, name = int(m_cell.group(1)), m_cell.group(2)
            if name.startswith("$_") or name.startswith("$"):
                cell_breakdown[name] = cnt

    ff_cells = sum(
        cnt for name, cnt in cell_breakdown.items()
        if any(tok in name for tok in ("DFF", "SDFF", "ADFF", "DLATCH"))
    )
    lut_cells = cell_breakdown.get("$lut", 0)
    and_gates = cell_breakdown.get("$_AND_", 0)
    not_gates = cell_breakdown.get("$_NOT_", 0)
    if total_cells is None:
        total_cells = sum(cell_breakdown.values())
    comb_gates = total_cells - ff_cells

    # Extract Longest topological path in <top>
    ltp_matches = re.findall(
        rf"Longest topological path in {re.escape(top)} \(length=(\d+)\):", log
    )
    ltp = int(ltp_matches[-1]) if ltp_matches else None
    return {
        "ffs": ff_cells,
        "comb_gates": comb_gates,
        "total_cells": total_cells,
        "luts": lut_cells,
        "and_gates": and_gates,
        "not_gates": not_gates,
        "ltp": ltp,
        "cell_breakdown": dict(sorted(cell_breakdown.items())),
    }


def load_into_yosys_prefix(
    inputs: list[Path], includes: list[Path], top: str, tmp_dir: Path, cwd: Path, write_verilog: Path | None = None
) -> str:
    inc_flags = " ".join(f"-I {rel_for_yosys(d, cwd)}" for d in includes)
    if len(inputs) == 1 and inputs[0].suffix == ".json":
        # Avoid Yosys `read_json` autoidx collision by round-tripping through clean Verilog after `check -assert`
        v_tmp = write_verilog.resolve() if write_verilog else (tmp_dir / f"{top}_roundtrip.v")
        v_tmp.parent.mkdir(parents=True, exist_ok=True)
        in_rel = rel_for_yosys(inputs[0], cwd)
        v_rel = rel_for_yosys(v_tmp, cwd)
        return (
            f"read_json {in_rel}; check -assert; "
            f"write_verilog -noattr {v_rel}; "
            f"design -reset; read_verilog {v_rel}; "
        )
    v_str = " ".join(rel_for_yosys(p, cwd) for p in inputs)
    extra = f"write_verilog -noattr {rel_for_yosys(write_verilog, cwd)}; " if write_verilog else ""
    return f"read_verilog {inc_flags} {v_str}; {extra}"


ABC_RESYN2 = (
    "strash;balance;rewrite;refactor;balance;rewrite;rewrite,-z;"
    "balance;refactor,-z;rewrite,-z;balance"
)


def cmd_bench(args: argparse.Namespace) -> int:
    yosys = find_yosys(args.yosys)
    inputs = [Path(p).resolve() for p in args.inputs]
    includes = [Path(d).resolve() for d in (args.include or [])]
    write_v = Path(args.write_verilog).resolve() if args.write_verilog else None
    all_paths = [*inputs, *includes, *([write_v] if write_v else [])]
    cwd = common_cwd(all_paths)
    targets = ["cmos2", "lut6", "aig"] if args.target == "all" else [args.target]

    out: dict[str, Any] = {
        "top": args.top,
        "inputs": [str(p) for p in inputs],
    }

    with tempfile.TemporaryDirectory(prefix=".rtlil_bench_tmp_", dir=str(cwd)) as td:
        tmp_dir = Path(td)
        # If input is a single RTLIL JSON, validate & round-trip to Verilog ONCE and reuse across all variants!
        effective_inputs = inputs
        if len(inputs) == 1 and inputs[0].suffix == ".json":
            mod_data = load_module(inputs[0], args.top)
            cells_dict = mod_data.get("cells", {})
            is_native_lut6 = bool(cells_dict) and all(
                c.get("type") == "$lut" and parse_param_int(c.get("parameters", {}).get("WIDTH"), 0) <= 6
                for c in cells_dict.values()
            )
            v_rt = write_v if write_v else (tmp_dir / f"{args.top}_roundtrip.v")
            v_rt.parent.mkdir(parents=True, exist_ok=True)
            in_rel = rel_for_yosys(inputs[0], cwd)
            v_rel = rel_for_yosys(v_rt, cwd)
            extra_stat = "; opt_clean; ltp -noff; stat" if is_native_lut6 else ""
            rc_rt, log_rt = run_yosys(
                yosys,
                f"read_json {in_rel}; check -assert; write_verilog -noattr {v_rel}{extra_stat}",
                cwd,
            )
            if rc_rt != 0:
                sys.stderr.write(f"Yosys JSON check/export failed:\n{log_rt[-1500:]}\n")
                return 1
            if is_native_lut6:
                nstat = parse_yosys_stat(log_rt, args.top)
                nstat["max_lut_k"] = max(
                    (parse_param_int(c.get("parameters", {}).get("WIDTH"), 0) for c in cells_dict.values()),
                    default=0,
                )
                out["native_lut6"] = nstat
            effective_inputs = [v_rt]
            wrote_v = True
        else:
            wrote_v = False

        def run_variant(key: str, post_cmd: str, emit_v: bool = False) -> bool:
            nonlocal wrote_v
            wv = write_v if (emit_v and not wrote_v) else None
            prefix = load_into_yosys_prefix(effective_inputs, includes, args.top, tmp_dir, cwd, wv)
            if wv is not None:
                wrote_v = True
            rc, log = run_yosys(yosys, prefix + post_cmd, cwd)
            if rc != 0:
                out[f"{key}_error"] = log[-1500:]
                return False
            out[key] = parse_yosys_stat(log, args.top)
            return True

        direct_only = getattr(args, "direct_only", False)
        native_only = getattr(args, "native_only", False)

        if native_only:
            targets = set()

        if "cmos2" in targets:
            if direct_only:
                ok = run_variant(
                    "standard_cmos2",
                    f"hierarchy -top {args.top}; flatten; proc; techmap; abc -g cmos2; opt_clean; ltp -noff; stat",
                    emit_v=True,
                )
            else:
                ok = run_variant(
                    "standard_cmos2",
                    f"synth -flatten -top {args.top}; abc -g cmos2; opt_clean; ltp -noff; stat",
                    emit_v=True,
                )
            if not ok:
                sys.stderr.write(f"Yosys cmos2 bench failed:\n{out.get('standard_cmos2_error', '')}\n")
                return 1
            if args.aggressive and not direct_only:
                run_variant(
                    "aggressive_share_cmos2",
                    f"hierarchy -top {args.top}; proc; flatten; opt -full; share -aggressive; opt -full; "
                    f"synth -flatten -top {args.top}; abc -g cmos2; opt_clean; ltp -noff; stat",
                )

        if "lut6" in targets:
            ok = run_variant(
                "direct_lut6",
                f"hierarchy -top {args.top}; flatten; proc; techmap; opt_clean; "
                f"abc -lut 6 -script +strash;if,-K,6; opt_clean; ltp -noff; stat",
                emit_v=True,
            )
            if not ok:
                sys.stderr.write(f"Yosys direct lut6 bench failed:\n{out.get('direct_lut6_error', '')}\n")
                return 1
            if not direct_only:
                run_variant(
                    "area_lut6",
                    f"hierarchy -top {args.top}; flatten; proc; techmap; opt_clean; "
                    f"abc -lut 6 -script +strash;if,-a,-K,6; opt_clean; ltp -noff; stat",
                )
                ok = run_variant(
                    "standard_lut6",
                    f"synth -flatten -top {args.top}; abc -lut 6; opt_clean; ltp -noff; stat",
                )
                if not ok:
                    sys.stderr.write(f"Yosys lut6 bench failed:\n{out.get('standard_lut6_error', '')}\n")
                    return 1
                if args.aggressive:
                    run_variant(
                        "aggressive_lut6",
                        f"synth -flatten -top {args.top}; "
                        f"abc -lut 6 -script +{ABC_RESYN2};dch,-f;if,-K,6;mfs2;lutpack,-S,1; "
                        f"opt_clean; ltp -noff; stat",
                    )

        if "aig" in targets:
            ok = run_variant(
                "direct_aig",
                f"hierarchy -top {args.top}; flatten; proc; techmap; aigmap; opt_clean; ltp -noff; stat",
                emit_v=True,
            )
            if not ok:
                sys.stderr.write(f"Yosys direct aig bench failed:\n{out.get('direct_aig_error', '')}\n")
                return 1
            if not direct_only:
                ok = run_variant(
                    "standard_aig",
                    f"synth -flatten -top {args.top}; abc -g AND; aigmap; opt_clean; ltp -noff; stat",
                )
                if not ok:
                    sys.stderr.write(f"Yosys aig bench failed:\n{out.get('standard_aig_error', '')}\n")
                    return 1
                if args.aggressive:
                    run_variant(
                        "aggressive_aig",
                        f"synth -flatten -top {args.top}; "
                        f"abc -g AND -script +{ABC_RESYN2};map; aigmap; opt_clean; ltp -noff; stat",
                    )

    if args.json:
        print(json.dumps(out, indent=2))
    else:
        if "standard_cmos2" in out:
            s = out["standard_cmos2"]
            print(
                f"[standard cmos2]         {args.top}: FFs={s['ffs']}  comb={s['comb_gates']}  "
                f"total={s['total_cells']}  LTP={s['ltp']}"
            )
        if "aggressive_share_cmos2" in out:
            a = out["aggressive_share_cmos2"]
            print(
                f"[aggressive share+cmos2] {args.top}: FFs={a['ffs']}  comb={a['comb_gates']}  "
                f"total={a['total_cells']}  LTP={a['ltp']}"
            )
        if "native_lut6" in out:
            n = out["native_lut6"]
            print(f"[native $lut <=6]        {args.top}: LUT6={n['luts']}  maxK={n.get('max_lut_k', 6)}  levels={n['ltp']}")
        if "direct_lut6" in out:
            d = out["direct_lut6"]
            print(f"[direct if -K 6]         {args.top}: LUT6={d['luts']}  FFs={d['ffs']}  levels={d['ltp']}")
        if "area_lut6" in out:
            ar = out["area_lut6"]
            print(f"[area if -a -K 6]        {args.top}: LUT6={ar['luts']}  FFs={ar['ffs']}  levels={ar['ltp']}")
        if "standard_lut6" in out:
            s = out["standard_lut6"]
            print(f"[standard lut6]          {args.top}: LUT6={s['luts']}  FFs={s['ffs']}  levels={s['ltp']}")
        if "aggressive_lut6" in out:
            a = out["aggressive_lut6"]
            print(f"[aggressive resyn2+lut6] {args.top}: LUT6={a['luts']}  FFs={a['ffs']}  levels={a['ltp']}")
        if "direct_aig" in out:
            d = out["direct_aig"]
            print(
                f"[direct aig]             {args.top}: AND={d['and_gates']}  NOT={d['not_gates']}  "
                f"total={d['total_cells']}  LTP={d['ltp']}"
            )
        if "standard_aig" in out:
            s = out["standard_aig"]
            print(
                f"[standard aig]           {args.top}: AND={s['and_gates']}  NOT={s['not_gates']}  "
                f"total={s['total_cells']}  LTP={s['ltp']}"
            )
        if "aggressive_aig" in out:
            a = out["aggressive_aig"]
            print(
                f"[aggressive resyn2+aig]  {args.top}: AND={a['and_gates']}  NOT={a['not_gates']}  "
                f"total={a['total_cells']}  LTP={a['ltp']}"
            )
    return 0


# ---------------------------------------------------------------------------
# Subcommand: equiv
# ---------------------------------------------------------------------------

def cmd_equiv(args: argparse.Namespace) -> int:
    yosys = find_yosys(args.yosys)
    gold_paths = [Path(p).resolve() for p in args.gold]
    gate_paths = [Path(p).resolve() for p in args.gate]
    includes = [Path(d).resolve() for d in (args.include or [])]
    cwd = common_cwd([*gold_paths, *gate_paths, *includes])
    inc_flags = " ".join(f"-I {rel_for_yosys(d, cwd)}" for d in includes)

    def read_side(ps: list[Path], role: str, tmp_dir: Path) -> str:
        if len(ps) == 1 and ps[0].suffix == ".json":
            v_tmp = tmp_dir / f"{role}.v"
            in_rel = rel_for_yosys(ps[0], cwd)
            v_rel = rel_for_yosys(v_tmp, cwd)
            rc, log = run_yosys(yosys, f"read_json {in_rel}; check -assert; write_verilog -noattr {v_rel}", cwd)
            if rc != 0:
                raise RuntimeError(f"Failed to convert {ps[0]} to Verilog:\n{log[-2000:]}")
            return f"read_verilog {v_rel}; hierarchy -top {args.top}; flatten; rename {args.top} {role}; "
        v_str = " ".join(rel_for_yosys(p, cwd) for p in ps)
        return f"read_verilog {inc_flags} {v_str}; hierarchy -top {args.top}; flatten; rename {args.top} {role}; "

    with tempfile.TemporaryDirectory(prefix=".rtlil_bench_eq_", dir=str(cwd)) as td:
        tmp_dir = Path(td)
        eq_cmds = (
            "equiv_simple; equiv_induct; "
            if args.seq == 0
            else f"equiv_simple -seq {args.seq}; equiv_induct -seq {args.seq}; "
        )
        script = (
            read_side(gold_paths, "gold", tmp_dir)
            + "design -stash gold; "
            + read_side(gate_paths, "gate", tmp_dir)
            + "design -copy-from gold -as gold gold; "
            + "proc; techmap; opt; "
            + "equiv_make gold gate equiv; hierarchy -top equiv; "
            + eq_cmds
            + "equiv_status -assert"
        )
        rc, log = run_yosys(yosys, script, cwd)

    status_m = re.findall(r"Of those cells (\d+) are proven and (\d+) are unproven", log)
    if status_m:
        proven, unproven = int(status_m[-1][0]), int(status_m[-1][1])
    else:
        unproven_m = re.findall(r"Found (\d+) unproven \$equiv cells", log)
        proven_m = re.findall(r"Found (\d+) proven \$equiv cells", log)
        unproven = int(unproven_m[-1]) if unproven_m else None
        proven = int(proven_m[-1]) if proven_m else None
    if rc == 0:
        status = "PROVEN"
    elif unproven is not None and unproven > 0:
        status = "INCONCLUSIVE"
    else:
        status = "ERROR"

    res = {
        "top": args.top,
        "seq": args.seq,
        "status": status,
        "proven_equiv_cells": proven,
        "unproven_equiv_cells": unproven,
        "returncode": rc,
    }
    if status != "PROVEN":
        res["tail_log"] = "\n".join(log.splitlines()[-25:])
    if args.json:
        print(json.dumps(res, indent=2))
    else:
        print(f"[equiv -seq {args.seq}] {args.top}: {status} (proven={proven}, unproven={unproven})")
        if status != "PROVEN":
            print(res["tail_log"])
    return 0 if status == "PROVEN" else 2


# ---------------------------------------------------------------------------
# Subcommand: sim (Cycle-exact 2-state RTLIL JSON simulator)
# ---------------------------------------------------------------------------

def mask_bits(w: int) -> int:
    return (1 << w) - 1 if w > 0 else 0


def sext(val: int, w_in: int, w_out: int) -> int:
    if w_in == 0:
        return 0
    val &= mask_bits(w_in)
    if val & (1 << (w_in - 1)):
        val -= 1 << w_in
    return val & mask_bits(w_out)


def ext_val(val: int, w_in: int, w_out: int, signed: bool) -> int:
    return sext(val, w_in, w_out) if signed else (val & mask_bits(w_in)) & mask_bits(w_out)


def to_signed(val: int, w: int) -> int:
    if w == 0:
        return 0
    val &= mask_bits(w)
    return val - (1 << w) if (val & (1 << (w - 1))) else val


class RtlilSim:
    """2-state cycle-exact simulator matching `Graphiti/Projects/RTLIL/JsonSemantics.lean`."""

    def __init__(self, mod: dict[str, Any]):
        self.mod = mod
        self.ports = mod.get("ports", {})
        self.cells = mod.get("cells", {})
        self.in_ports = {k: v["bits"] for k, v in self.ports.items() if v["direction"] == "input"}
        self.out_ports = {k: v["bits"] for k, v in self.ports.items() if v["direction"] == "output"}

        self.comb_cells: list[tuple[str, dict[str, Any]]] = []
        self.seq_cells: list[tuple[str, dict[str, Any]]] = []
        for cname in sorted(self.cells.keys()):
            c = self.cells[cname]
            if c["type"] in SEQ_CELL_TYPES:
                self.seq_cells.append((cname, c))
            else:
                self.comb_cells.append((cname, c))

        # Topological sort of combinational cells by net-bit dependencies
        bit_to_cell: dict[int, int] = {}
        for i, (_, c) in enumerate(self.comb_cells):
            for b in c.get("connections", {}).get("Y", []):
                if isinstance(b, int):
                    bit_to_cell[b] = i
        indeg = [0] * len(self.comb_cells)
        adj: list[list[int]] = [[] for _ in self.comb_cells]
        for i, (_, c) in enumerate(self.comb_cells):
            seen = set()
            for pname, bs in c.get("connections", {}).items():
                if pname == "Y":
                    continue
                for b in bs:
                    if isinstance(b, int) and b in bit_to_cell:
                        u = bit_to_cell[b]
                        if u != i and u not in seen:
                            seen.add(u)
                            adj[u].append(i)
                            indeg[i] += 1
        q = deque(i for i, d in enumerate(indeg) if d == 0)
        order = []
        while q:
            u = q.popleft()
            order.append(u)
            for v in adj[u]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
        if len(order) != len(self.comb_cells):
            raise RuntimeError("Combinational cycle detected in RTLIL JSON")
        self.comb_order = [self.comb_cells[i] for i in order]

        self.net_val: dict[int, int] = {}
        self.mem_state: dict[str, dict[int, int]] = {}
        self.reset_state(random_init=False)

    def reset_state(self, random_init: bool = False, rng: random.Random | None = None) -> None:
        self.net_val.clear()
        self.mem_state.clear()
        for cname, c in self.seq_cells:
            if c["type"] == "$mem_v2":
                self.mem_state[cname] = {}
            else:
                for b in c.get("connections", {}).get("Q", []):
                    if isinstance(b, int):
                        self.net_val[b] = (rng.randint(0, 1) if (random_init and rng) else 0)
        # Apply Yosys net init attributes
        for ninfo in self.mod.get("netnames", {}).values():
            init_str = ninfo.get("attributes", {}).get("init")
            if init_str:
                bits = ninfo.get("bits", [])
                for i, ch in enumerate(reversed(str(init_str))):
                    if i < len(bits) and isinstance(bits[i], int) and ch in ("0", "1"):
                        self.net_val[bits[i]] = int(ch)

    def read_bits(self, bits: list[Any], width: int | None = None) -> int:
        w = len(bits) if width is None else width
        val = 0
        for i in range(min(w, len(bits))):
            b = bits[i]
            if b == "1":
                bit = 1
            elif b == "0" or b in ("x", "z"):
                bit = 0
            else:
                bit = self.net_val.get(b, 0)
            if bit:
                val |= 1 << i
        return val

    def write_bits(self, bits: list[Any], val: int) -> None:
        for i, b in enumerate(bits):
            if isinstance(b, int):
                self.net_val[b] = (val >> i) & 1

    def eval_comb(self, inputs: dict[str, int]) -> dict[str, int]:
        for pname, pbits in self.in_ports.items():
            self.write_bits(pbits, inputs.get(pname, 0))
        for cname, c in self.comb_order:
            ctype = c["type"]
            p = c.get("parameters", {})
            conns = c.get("connections", {})
            y_bits = conns.get("Y", [])
            wY = parse_param_int(p.get("Y_WIDTH") or p.get("WIDTH"), len(y_bits))
            a_bits = conns.get("A", [])
            wA = parse_param_int(p.get("A_WIDTH") or p.get("WIDTH"), len(a_bits))
            aS = bool(parse_param_int(p.get("A_SIGNED"), 0))
            b_bits = conns.get("B", [])
            wB = parse_param_int(p.get("B_WIDTH") or p.get("WIDTH"), len(b_bits))
            bS = bool(parse_param_int(p.get("B_SIGNED"), 0))

            if ctype in {"$not", "$pos", "$neg", "$reduce_and", "$reduce_or", "$logic_not"}:
                a = self.read_bits(a_bits, wA)
                if ctype == "$not":
                    y = (~ext_val(a, wA, wY, aS)) & mask_bits(wY)
                elif ctype == "$pos":
                    y = ext_val(a, wA, wY, aS)
                elif ctype == "$neg":
                    y = (-ext_val(a, wA, wY, aS)) & mask_bits(wY)
                elif ctype == "$reduce_and":
                    y = 1 if (a == mask_bits(wA)) else 0
                elif ctype == "$reduce_or":
                    y = 1 if (a != 0) else 0
                else:  # $logic_not
                    y = 1 if (a == 0) else 0
            elif ctype == "$mux":
                a = self.read_bits(a_bits, wY)
                b = self.read_bits(b_bits, wY)
                s = self.read_bits(conns.get("S", []), 1)
                y = b if s == 1 else a
            elif ctype == "$lut":
                a = self.read_bits(a_bits, wA)
                lut_mask = parse_param_int(p.get("LUT"), 0)
                y = (lut_mask >> a) & 1
            elif ctype == "$pmux":
                s_bits = conns.get("S", [])
                sw = parse_param_int(p.get("S_WIDTH"), len(s_bits))
                a = self.read_bits(a_bits, wY)
                b = self.read_bits(b_bits, sw * wY)
                s = self.read_bits(s_bits, sw)
                y = a
                for k in range(sw):
                    if (s >> k) & 1:
                        y = (b >> (k * wY)) & mask_bits(wY)
                        break
            else:
                a = self.read_bits(a_bits, wA)
                b = self.read_bits(b_bits, wB)
                if ctype in {"$and", "$or", "$xor", "$xnor", "$add", "$sub", "$mul"}:
                    ea = ext_val(a, wA, wY, aS)
                    eb = ext_val(b, wB, wY, bS)
                    if ctype == "$and":
                        y = ea & eb
                    elif ctype == "$or":
                        y = ea | eb
                    elif ctype == "$xor":
                        y = ea ^ eb
                    elif ctype == "$xnor":
                        y = (~(ea ^ eb)) & mask_bits(wY)
                    elif ctype == "$add":
                        y = (ea + eb) & mask_bits(wY)
                    elif ctype == "$sub":
                        y = (ea - eb) & mask_bits(wY)
                    else:
                        y = (ea * eb) & mask_bits(wY)
                elif ctype == "$shl":
                    y = (ext_val(a, wA, wY, aS) << b) & mask_bits(wY)
                elif ctype in {"$shr", "$sshr"}:
                    w = max(wA, wY)
                    ea = ext_val(a, wA, w, aS)
                    if ctype == "$sshr" and aS:
                        y = (to_signed(ea, w) >> b) & mask_bits(wY)
                    else:
                        y = (ea >> b) & mask_bits(wY)
                elif ctype in {"$eq", "$ne", "$lt", "$le", "$gt", "$ge"}:
                    w = max(wA, wB)
                    s = aS and bS
                    ea = ext_val(a, wA, w, s)
                    eb = ext_val(b, wB, w, s)
                    va, vb = (to_signed(ea, w), to_signed(eb, w)) if s else (ea, eb)
                    cmp_map = {
                        "$eq": va == vb, "$ne": va != vb,
                        "$lt": va < vb, "$le": va <= vb,
                        "$gt": va > vb, "$ge": va >= vb,
                    }
                    y = 1 if cmp_map[ctype] else 0
                elif ctype == "$logic_and":
                    y = 1 if (a != 0 and b != 0) else 0
                elif ctype == "$logic_or":
                    y = 1 if (a != 0 or b != 0) else 0
                else:
                    raise NotImplementedError(f"Unsupported cell type in sim: {ctype} ({cname})")
            self.write_bits(y_bits, y)

        return {pname: self.read_bits(pbits) for pname, pbits in self.out_ports.items()}

    def step_clock(self) -> None:
        next_writes: list[tuple[list[Any], int]] = []
        for cname, c in self.seq_cells:
            ctype = c["type"]
            p = c.get("parameters", {})
            conns = c.get("connections", {})
            if ctype == "$mem_v2":
                continue
            q_bits = conns.get("Q", [])
            w = parse_param_int(p.get("WIDTH"), len(q_bits))
            d_val = self.read_bits(conns.get("D", []), w)
            q_val = self.read_bits(q_bits, w)
            if ctype in {"$ff", "$dff"}:
                nxt = d_val
            elif ctype == "$dffe":
                en_pol = bool(parse_param_int(p.get("EN_POLARITY"), 1))
                en = (self.read_bits(conns.get("EN", []), 1) == 1) == en_pol
                nxt = d_val if en else q_val
            elif ctype == "$sdff":
                srst_pol = bool(parse_param_int(p.get("SRST_POLARITY"), 1))
                srst_val = parse_param_int(p.get("SRST_VALUE"), 0) & mask_bits(w)
                rst = (self.read_bits(conns.get("SRST", []), 1) == 1) == srst_pol
                nxt = srst_val if rst else d_val
            elif ctype in {"$sdffe", "$sdffce"}:
                srst_pol = bool(parse_param_int(p.get("SRST_POLARITY"), 1))
                en_pol = bool(parse_param_int(p.get("EN_POLARITY"), 1))
                srst_val = parse_param_int(p.get("SRST_VALUE"), 0) & mask_bits(w)
                rst = (self.read_bits(conns.get("SRST", []), 1) == 1) == srst_pol
                en = (self.read_bits(conns.get("EN", []), 1) == 1) == en_pol
                if ctype == "$sdffe":
                    nxt = srst_val if rst else (d_val if en else q_val)
                else:
                    nxt = (srst_val if rst else d_val) if en else q_val
            else:
                raise NotImplementedError(f"Unsupported seq cell: {ctype}")
            next_writes.append((q_bits, nxt))
        for q_bits, nxt in next_writes:
            self.write_bits(q_bits, nxt)


def cmd_sim(args: argparse.Namespace) -> int:
    gold_mod = load_module(Path(args.gold).resolve(), args.top)
    gate_mod = load_module(Path(args.gate).resolve(), args.top)
    sim_g = RtlilSim(gold_mod)
    sim_o = RtlilSim(gate_mod)
    rng = random.Random(args.seed)

    if set(sim_g.in_ports.keys()) != set(sim_o.in_ports.keys()) or set(sim_g.out_ports.keys()) != set(sim_o.out_ports.keys()):
        raise RuntimeError("Port interface mismatch between gold and gate modules")

    # Corner values plus random (or exhaustive) vectors
    mismatches = []
    history = []
    if args.exhaustive:
        if sim_g.seq_cells or sim_o.seq_cells:
            raise RuntimeError("--exhaustive is only supported for purely combinational circuits")
        in_items = sorted(sim_g.in_ports.items())
        total_bits = sum(len(bits) for _, bits in in_items)
        if total_bits > 16:
            raise RuntimeError(f"--exhaustive refused: {total_bits} input bits (>16)")
        n_vecs = 1 << total_bits
        for mask in range(n_vecs):
            inp = {}
            shift = 0
            for pname, pbits in in_items:
                w = len(pbits)
                inp[pname] = (mask >> shift) & mask_bits(w)
                shift += w
            og = sim_g.eval_comb(inp)
            oo = sim_o.eval_comb(inp)
            if og != oo:
                mismatches.append({"t": mask, "gold": og, "gate": oo, "recent_inputs": [{"t": mask, "in": inp, "gold": og, "gate": oo}]})
                break
        cycles_run = n_vecs
    else:
        cycles_run = args.cycles
        for t in range(args.cycles):
            inp: dict[str, int] = {}
            for pname, pbits in sim_g.in_ports.items():
                w = len(pbits)
                if pname in ("clk", "clock"):
                    inp[pname] = 0
                elif args.reset_port and pname == args.reset_port:
                    inp[pname] = args.reset_active if t < args.reset_cycles else (1 - args.reset_active)
                elif t == args.reset_cycles:
                    inp[pname] = 0
                elif t == args.reset_cycles + 1:
                    inp[pname] = mask_bits(w)
                elif args.max_val is not None and w > 1:
                    inp[pname] = rng.randint(0, min(args.max_val, mask_bits(w)))
                else:
                    inp[pname] = rng.randint(0, mask_bits(w))
            og = sim_g.eval_comb(inp)
            oo = sim_o.eval_comb(inp)
            history.append({"t": t, "in": inp, "gold": og, "gate": oo})
            if t >= args.warmup and og != oo:
                mismatches.append({"t": t, "gold": og, "gate": oo, "recent_inputs": history[max(0, t - 8):t + 1]})
                break
            sim_g.step_clock()
            sim_o.step_clock()

    res = {
        "top": args.top,
        "cycles": cycles_run,
        "exhaustive": bool(args.exhaustive),
        "warmup": args.warmup,
        "seed": args.seed,
        "passed": len(mismatches) == 0,
        "mismatch": mismatches[0] if mismatches else None,
    }
    if args.json:
        print(json.dumps(res, indent=2))
    else:
        if res["passed"]:
            mode = "EXHAUSTIVE" if args.exhaustive else f"seed={args.seed}"
            print(f"[sim] PASS: {cycles_run} vectors matched bit-for-bit ({mode}, warmup={args.warmup})")
        else:
            m = mismatches[0]
            print(f"[sim] FAIL at vector t={m['t']}: gold={m['gold']} gate={m['gate']}")
    return 0 if res["passed"] else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="RTLIL verified optimization benchmark & inspection helper")
    ap.add_argument("--yosys", help="Explicit path to yosys / yowasp-yosys binary")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_ing = sub.add_parser("ingest", help="Synthesize Verilog to clean word-level RTLIL JSON")
    p_ing.add_argument("--top", required=True)
    p_ing.add_argument("--out", required=True)
    p_ing.add_argument("-I", "--include", action="append")
    p_ing.add_argument("--json", action="store_true")
    p_ing.add_argument("verilog", nargs="+")
    p_ing.set_defaults(func=cmd_ingest)

    p_ins = sub.add_parser("inspect", help="Dump structural report, Lean cellAt indices, and optimization hints")
    p_ins.add_argument("--top", required=True)
    p_ins.add_argument("--json", action="store_true")
    p_ins.add_argument("input")
    p_ins.set_defaults(func=cmd_inspect)

    p_b = sub.add_parser("bench", help="Measure Yosys+ABC cmos2, lut6, and/or aig PPA")
    p_b.add_argument("--top", required=True)
    p_b.add_argument("-I", "--include", action="append")
    p_b.add_argument("--target", choices=["cmos2", "lut6", "aig", "all"], default="cmos2")
    p_b.add_argument("--aggressive", action="store_true", help="Also run aggressive Yosys/ABC optimization")
    p_b.add_argument("--direct-only", action="store_true", help="Skip synth -flatten (fast direct if -K 6 / aigmap / cmos2 for huge >40K-cell designs)")
    p_b.add_argument("--native-only", action="store_true", help="Verify check -assert, report native $lut <= 6 metrics, and export Verilog WITHOUT running or showing Yosys+ABC baselines")
    p_b.add_argument("--write-verilog", help="Optional path to emit clean Verilog")
    p_b.add_argument("--json", action="store_true")
    p_b.add_argument("inputs", nargs="+")
    p_b.set_defaults(func=cmd_bench)

    p_eq = sub.add_parser("equiv", help="Run Yosys equiv_make + equiv_induct sequential equivalence check")
    p_eq.add_argument("--top", required=True)
    p_eq.add_argument("--gold", nargs="+", required=True)
    p_eq.add_argument("--gate", nargs="+", required=True)
    p_eq.add_argument("-I", "--include", action="append")
    p_eq.add_argument("--seq", type=int, default=8)
    p_eq.add_argument("--json", action="store_true")
    p_eq.set_defaults(func=cmd_equiv)

    p_sim = sub.add_parser("sim", help="Cycle-exact RTLIL JSON golden vs candidate simulation")
    p_sim.add_argument("--top", required=True)
    p_sim.add_argument("--gold", required=True)
    p_sim.add_argument("--gate", required=True)
    p_sim.add_argument("--cycles", type=int, default=500)
    p_sim.add_argument("--warmup", type=int, default=0)
    p_sim.add_argument("--seed", type=int, default=42)
    p_sim.add_argument("--reset-port", default=None)
    p_sim.add_argument("--reset-active", type=int, default=0)
    p_sim.add_argument("--reset-cycles", type=int, default=3)
    p_sim.add_argument("--max-val", type=int, default=None)
    p_sim.add_argument("--exhaustive", action="store_true", help="Test all 2^N input combinations (N <= 16, comb only)")
    p_sim.add_argument("--json", action="store_true")
    p_sim.set_defaults(func=cmd_sim)

    parsed = ap.parse_args()
    return parsed.func(parsed)


if __name__ == "__main__":
    raise SystemExit(main())
