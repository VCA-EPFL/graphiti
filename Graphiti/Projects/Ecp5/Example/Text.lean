/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.File

/-!
# An accumulator of 8 bits, placed and routed by nextpnr

```
module top(input clk, input [7:0] a, output reg [7:0] s);
always @(posedge clk) s <= s + a;
endmodule
```

`accumulator.config` is the file that nextpnr wrote.
-/

namespace Graphiti.Ecp5.Example

ecp5_chip text from "accumulator.config"

end Graphiti.Ecp5.Example
