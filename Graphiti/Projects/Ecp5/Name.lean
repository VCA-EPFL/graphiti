/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean

/-!
# Names as numbers

The database and the text of a configuration are full of names, such as `H02E0701`.  To compare two of them as strings, the kernel makes lists of
characters, then of bytes, and needs about 1 to 6 ms.  So a name is the number that its bytes make: `n!"A0"` is `0x4130`.  The kernel compares
numbers directly.
-/

namespace Graphiti.Ecp5

abbrev Name := Nat

def Name.ofString (s : String) : Name := s.toUTF8.foldl (fun n b => 256 * n + b.toNat) 0

/-- The number of a name, computed when the file is read. -/
macro:max "n!" s:str : term => return Lean.Syntax.mkNumLit (toString (Name.ofString s.getString))

/-- One name after the other. -/
def Name.join (l : List Name) : Name := l.foldl (fun a b => (a <<< (8 * (b.log2 / 8 + 1))) + b) 0

example : Name.join [n!"SLICE", n!"A", n!".MODE"] = n!"SLICEA.MODE" := by decide +kernel

end Graphiti.Ecp5
