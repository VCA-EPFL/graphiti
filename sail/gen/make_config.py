#!/usr/bin/env python3
"""RV32I, machine mode only, from sail-riscv's own config/config.json.in.

usage: make_config.py config.json.in > sail-config-rv32i.json
Every choice that differs from the default is in this file."""
import json, re, sys

text = open(sys.argv[1]).read()
for k, v in {
    "CONFIG__BASE__XLEN": "32", "CONFIG__V__VLEN_EXP": "3", "CONFIG__V__ELEN_EXP": "3",
    "CONFIG__V__SUPPORT": "Disabled", "CONFIG__PHYSADDR__BITS": "32",
    "CONFIG_XLEN_IS_32": "true", "CONFIG_XLEN_IS_64": "false",
    "CONFIG_ELEN_IS_32": "false", "CONFIG_ELEN_IS_64": "false",
    "CONFIG_MIDELEG_DELEGATABLE_BITS_VALUE": "0x0000_0000",
}.items():
    text = text.replace("@" + k + "@", v)
text = re.sub(r"^\s*//.*$", "", text, flags=re.M)
text = re.sub(r"\s//[^\"\n]*$", "", text, flags=re.M)
c = json.loads(re.sub(r"@\w+@", "", text))

# 1. No extension, except Ziccif: it only says that a fetch of 4 bytes is one access.
def off(x):
    for v in x.values():
        if isinstance(v, dict):
            if "supported" in v:
                v["supported"] = False
            off(v)
off(c["extensions"])
c["extensions"]["Ziccif"]["supported"] = True
c["extensions"]["V"]["support_level"] = "Disabled"

# 2. Machine mode only: nothing to write in misa, no counters to set up, no F or V state.
c["base"]["writable_misa"] = False
c["base"]["mstatus"] = {"fs_legal_states": "ExtContext_Off", "vs_legal_states": "ExtContext_Off"}

# 3. No memory protection.
c["memory"]["pmp"].update(count=0, usable_count=0)

# 4. A misaligned load or store raises the exception "address misaligned".
trap = {"Some": "AlignmentException"}
c["memory"]["misaligned"]["exceptions"]["load_store"] = trap

# 5. Two regions: memory from 0, and the devices from 0x80000000 to the end.  Fetches from devices are not allowed.
def bits(n):
    return {"len": 64, "value": hex(n)}
def region(base, size, io):
    return {"base": bits(base), "size": bits(size), "include_in_device_tree": not io, "attributes": {
        "mem_type": "IOMemory" if io else "MainMemory", "cacheable": not io, "coherent": True, "executable": not io,
        "readable": True, "writable": True, "read_idempotent": not io, "write_idempotent": not io,
        "misaligned_exceptions": {"load_store": trap, "vector": trap, "amo": "AccessFault"},
        "atomic_support": "AMONone", "misaligned_atomicity_granule_size_exp": 0, "vector_misaligned_atomicity_granule_size_exp": 0,
        "reservability": "RsrvNone", "supports_cbo_zero": False, "supports_pte_read": False, "supports_pte_write": False}}
c["memory"]["regions"] = [region(0, 0x80000000, False), region(0x80000000, 0x80000000, True)]

# 6. No device inside the model.
c["platform"]["clint"]["supported"] = False
c["platform"]["simple_interrupt_generator"]["supported"] = False

json.dump(c, sys.stdout, indent=1)
