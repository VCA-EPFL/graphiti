/-
The platform hooks that the Sail model leaves open, for a machine that has none of the features
that use them.  Sail copies this file into the generated model.

The model declares them as axioms (`RiscvExtras.lean`); these definitions take their place, so no
theorem about the model depends on such an axiom.

- LR/SC is not in this model: there is never a reservation.
- There is no HTIF terminal, no source of random bits, and no experimental extension.
-/
import Sail.Sail
import THE_MODULE_NAME.Defs

open Sail
open ConcurrencyInterfaceV1

namespace THE_MODULE_NAME.Functions

def load_reservation (_addr : physaddrbits) (_width : Nat) : SailM Unit := pure ()

def cancel_reservation (_ : Unit) : SailM Unit := pure ()

def match_reservation (_addr : physaddrbits) : Bool := false

def valid_reservation (_ : Unit) : Bool := false

def plat_term_write (_ : BitVec 8) : SailM Unit := pure ()

def get_16_random_bits (_ : Unit) : SailM (BitVec 16) := throw Error.Exit

def sys_enable_experimental_extensions (_ : Unit) : Bool := false

end THE_MODULE_NAME.Functions
