#!/usr/bin/env python3
"""
Pluggable headless CLI adapters for running `rtlil-verified-opt` across multiple
AI coding agent harnesses:

  - agy      (Google Antigravity CLI: `agy -p ... --output-format json`)
  - claude   (Anthropic Claude Code: `claude -p ... --output-format json`)
  - codex    (OpenAI Codex CLI:      `codex exec ... --json`)
  - opencode (OpenCode CLI:          `opencode run ... --format json`)
  - custom   (Arbitrary shell template via `--custom-cmd`)

All adapters expose a uniform `run_prompt(...) -> HarnessResult` interface and
support `--dry-run` so evaluation pipelines can inspect commands and prompts
without invoking external binaries or spending tokens.
"""

from __future__ import annotations

import json
import os
import shlex
import shutil
import subprocess
import tempfile
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any


@dataclass
class HarnessResult:
    harness: str
    command: list[str]
    workdir: str
    returncode: int
    duration_s: float
    final_text: str
    stdout: str = ""
    stderr: str = ""
    model: str | None = None
    usage: dict[str, Any] = field(default_factory=dict)
    dry_run: bool = False

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


class HarnessAdapter:
    name: str = "base"
    binary: str = ""

    def binary_path(self, explicit_bin: str | None = None) -> str | None:
        if explicit_bin:
            return explicit_bin
        return shutil.which(self.binary) if self.binary else None

    def is_available(self, explicit_bin: str | None = None) -> bool:
        return self.binary_path(explicit_bin) is not None

    def build_command(
        self,
        prompt: str,
        prompt_file: Path,
        workdir: Path,
        *,
        binary: str,
        model: str | None = None,
        effort: str | None = None,
        extra_args: list[str] | None = None,
        output_file: Path | None = None,
    ) -> tuple[list[str], str | None]:
        """Return `(argv, stdin_text)` for executing the prompt."""
        raise NotImplementedError

    def parse_output(
        self, stdout: str, stderr: str, output_file: Path | None = None
    ) -> tuple[str, dict[str, Any]]:
        """Extract `(final_text, usage_dict)` from harness output."""
        if output_file and output_file.exists():
            return output_file.read_text(errors="replace").strip(), {}
        return stdout.strip(), {}

    def run_prompt(
        self,
        prompt: str,
        workdir: Path,
        *,
        explicit_bin: str | None = None,
        model: str | None = None,
        effort: str | None = None,
        extra_args: list[str] | None = None,
        timeout_s: int = 1800,
        dry_run: bool = False,
        log_dir: Path | None = None,
    ) -> HarnessResult:
        workdir = workdir.resolve()
        bin_path = self.binary_path(explicit_bin) or self.binary
        if not dry_run and not shutil.which(bin_path) and not Path(bin_path).exists():
            raise FileNotFoundError(
                f"Harness '{self.name}' binary '{bin_path}' not found on PATH. "
                f"Install it or pass --harness-bin."
            )

        with tempfile.TemporaryDirectory(prefix=f"harness_{self.name}_") as td:
            td_path = Path(td)
            prompt_file = (log_dir / "prompt.md") if log_dir else (td_path / "prompt.md")
            prompt_file.parent.mkdir(parents=True, exist_ok=True)
            prompt_file.write_text(prompt)
            output_file = td_path / "last_message.txt"

            cmd, stdin_text = self.build_command(
                prompt,
                prompt_file,
                workdir,
                binary=bin_path,
                model=model,
                effort=effort,
                extra_args=extra_args,
                output_file=output_file,
            )

            if dry_run:
                return HarnessResult(
                    harness=self.name,
                    command=cmd,
                    workdir=str(workdir),
                    returncode=0,
                    duration_s=0.0,
                    final_text="[dry-run]",
                    model=model,
                    dry_run=True,
                )

            t0 = time.monotonic()
            proc = subprocess.run(
                cmd,
                cwd=str(workdir),
                input=stdin_text,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                timeout=timeout_s if timeout_s > 0 else None,
            )
            elapsed = round(time.monotonic() - t0, 2)
            final_text, usage = self.parse_output(proc.stdout, proc.stderr, output_file)

            if log_dir:
                (log_dir / "stdout.log").write_text(proc.stdout)
                (log_dir / "stderr.log").write_text(proc.stderr)
                (log_dir / "final_response.txt").write_text(final_text)

            return HarnessResult(
                harness=self.name,
                command=cmd,
                workdir=str(workdir),
                returncode=proc.returncode,
                duration_s=elapsed,
                final_text=final_text,
                stdout=proc.stdout,
                stderr=proc.stderr,
                model=model,
                usage=usage,
                dry_run=False,
            )


class AgyAdapter(HarnessAdapter):
    """Google Antigravity CLI (`agy`)."""

    name = "agy"
    binary = "agy"

    def build_command(
        self,
        prompt: str,
        prompt_file: Path,
        workdir: Path,
        *,
        binary: str,
        model: str | None = None,
        effort: str | None = None,
        extra_args: list[str] | None = None,
        output_file: Path | None = None,
    ) -> tuple[list[str], str | None]:
        cmd = [
            binary,
            "-p",
            prompt,
            "--output-format",
            "json",
            "--dangerously-skip-permissions",
        ]
        if model:
            cmd += ["--model", model]
        if effort:
            cmd += ["--effort", effort]
        if extra_args:
            cmd += extra_args
        return cmd, None

    def parse_output(
        self, stdout: str, stderr: str, output_file: Path | None = None
    ) -> tuple[str, dict[str, Any]]:
        return _parse_json_or_jsonl(stdout)


class ClaudeAdapter(HarnessAdapter):
    """Anthropic Claude Code CLI (`claude`)."""

    name = "claude"
    binary = "claude"

    def build_command(
        self,
        prompt: str,
        prompt_file: Path,
        workdir: Path,
        *,
        binary: str,
        model: str | None = None,
        effort: str | None = None,
        extra_args: list[str] | None = None,
        output_file: Path | None = None,
    ) -> tuple[list[str], str | None]:
        cmd = [
            binary,
            "-p",
            prompt,
            "--output-format",
            "json",
            "--permission-mode",
            "bypassPermissions",
        ]
        if model:
            cmd += ["--model", model]
        if extra_args:
            cmd += extra_args
        return cmd, None

    def parse_output(
        self, stdout: str, stderr: str, output_file: Path | None = None
    ) -> tuple[str, dict[str, Any]]:
        return _parse_json_or_jsonl(stdout)


class CodexAdapter(HarnessAdapter):
    """OpenAI Codex CLI (`codex exec`)."""

    name = "codex"
    binary = "codex"

    def build_command(
        self,
        prompt: str,
        prompt_file: Path,
        workdir: Path,
        *,
        binary: str,
        model: str | None = None,
        effort: str | None = None,
        extra_args: list[str] | None = None,
        output_file: Path | None = None,
    ) -> tuple[list[str], str | None]:
        cmd = [binary, "exec", "--json", "--full-auto"]
        if model:
            cmd += ["--model", model]
        if output_file:
            cmd += ["--output-last-message", str(output_file)]
        if extra_args:
            cmd += extra_args
        cmd.append(prompt)
        return cmd, None

    def parse_output(
        self, stdout: str, stderr: str, output_file: Path | None = None
    ) -> tuple[str, dict[str, Any]]:
        text, usage = _parse_json_or_jsonl(stdout)
        if output_file and output_file.exists():
            msg = output_file.read_text(errors="replace").strip()
            if msg:
                text = msg
        return text, usage


class OpenCodeAdapter(HarnessAdapter):
    """OpenCode CLI (`opencode run`)."""

    name = "opencode"
    binary = "opencode"

    def build_command(
        self,
        prompt: str,
        prompt_file: Path,
        workdir: Path,
        *,
        binary: str,
        model: str | None = None,
        effort: str | None = None,
        extra_args: list[str] | None = None,
        output_file: Path | None = None,
    ) -> tuple[list[str], str | None]:
        cmd = [binary, "run", "--format", "json"]
        if model:
            cmd += ["--model", model]
        if extra_args:
            cmd += extra_args
        cmd.append(prompt)
        return cmd, None

    def parse_output(
        self, stdout: str, stderr: str, output_file: Path | None = None
    ) -> tuple[str, dict[str, Any]]:
        return _parse_json_or_jsonl(stdout)


class CustomTemplateAdapter(HarnessAdapter):
    """Generic shell template adapter using `{prompt_file}`, `{workdir}`, `{model}`."""

    name = "custom"
    binary = "sh"

    def __init__(self, template: str):
        self.template = template

    def build_command(
        self,
        prompt: str,
        prompt_file: Path,
        workdir: Path,
        *,
        binary: str,
        model: str | None = None,
        effort: str | None = None,
        extra_args: list[str] | None = None,
        output_file: Path | None = None,
    ) -> tuple[list[str], str | None]:
        rendered = self.template.format(
            prompt_file=shlex.quote(str(prompt_file)),
            workdir=shlex.quote(str(workdir)),
            model=shlex.quote(model or ""),
            output_file=shlex.quote(str(output_file or "")),
        )
        return ["bash", "-lc", rendered], None


def _parse_json_or_jsonl(stdout: str) -> tuple[str, dict[str, Any]]:
    raw = stdout.strip()
    if not raw:
        return "", {}
    # Case 1: single JSON object (agy / claude `--output-format json`)
    try:
        obj = json.loads(raw)
        if isinstance(obj, dict):
            text = (
                obj.get("result")
                or obj.get("response")
                or obj.get("text")
                or obj.get("message")
                or raw
            )
            usage = {
                k: obj[k]
                for k in ("usage", "total_cost_usd", "cost_usd", "duration_ms", "num_turns", "session_id")
                if k in obj
            }
            return str(text), usage
    except json.JSONDecodeError:
        pass

    # Case 2: JSONL stream (codex `--json`, opencode `--format json`)
    texts: list[str] = []
    usage: dict[str, Any] = {}
    for line in raw.splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            ev = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(ev, dict):
            for key in ("result", "text", "content", "message"):
                val = ev.get(key)
                if isinstance(val, str) and val:
                    texts.append(val)
            if isinstance(ev.get("part"), dict) and isinstance(ev["part"].get("text"), str):
                texts.append(ev["part"]["text"])
            if isinstance(ev.get("item"), dict) and isinstance(ev["item"].get("text"), str):
                texts.append(ev["item"]["text"])
            if "usage" in ev and isinstance(ev["usage"], dict):
                usage = ev["usage"]
    return (texts[-1] if texts else raw), usage


ADAPTERS: dict[str, type[HarnessAdapter]] = {
    "agy": AgyAdapter,
    "claude": ClaudeAdapter,
    "codex": CodexAdapter,
    "opencode": OpenCodeAdapter,
}


def get_adapter(name: str, custom_cmd: str | None = None) -> HarnessAdapter:
    if name == "custom":
        if not custom_cmd:
            raise ValueError("--custom-cmd is required when --harness=custom")
        return CustomTemplateAdapter(custom_cmd)
    if name not in ADAPTERS:
        raise ValueError(f"Unknown harness '{name}'. Supported: {sorted(ADAPTERS.keys()) + ['custom']}")
    return ADAPTERS[name]()


def detect_harnesses() -> dict[str, str | None]:
    return {name: cls().binary_path() for name, cls in ADAPTERS.items()}


if __name__ == "__main__":
    print(json.dumps(detect_harnesses(), indent=2))
