import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Fast
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Netlist

/-!
`lake env lean --run export.lean DESIGN OUT.json` writes a netlist in the JSON format of Yosys: `pipeline` (one instruction
per cycle), `dual` (two) or `fast` (two, with a faster clock).  The nets keep their numbers as names, for `slices.py`.
Nothing here is proved.
-/

open Graphiti.RTLIL.Json
open Graphiti.AtomicActions.Rv32 Graphiti.AtomicActions.Lowering

def bj : Bit → String | .net n => toString n | .zero => "\"0\"" | .one => "\"1\"" | .x => "\"x\"" | _ => "\"z\""
def bsj (l : List Bit) : String := "[" ++ ",".intercalate (l.map bj) ++ "]"
def bin (w n : Nat) : String := "\"" ++ String.ofList ((List.range w).reverse.map fun k => if n.testBit k then '1' else '0') ++ "\""
def b1 (b : Bool) : Nat := if b then 1 else 0
def un : UnaryOp → String | .not => "$not" | .pos => "$pos" | .reduceAnd => "$reduce_and" | .reduceOr => "$reduce_or" | .logicNot => "$logic_not" | _ => panic! "un"
def bi : BinaryOp → String | .and => "$and" | .or => "$or" | .xor => "$xor" | .add => "$add" | .sub => "$sub" | .shl => "$shl" | .shr => "$shr" | .sshr => "$sshr" | .eq => "$eq" | .lt => "$lt" | _ => panic! "bi"
abbrev P := List (String × Nat × Nat)
abbrev C := List (String × Bool × List Bit)
def enc : CellSpec → String × P × C
  | .unary o s wa wy a y => (un o, [("A_SIGNED",32,b1 s),("A_WIDTH",32,wa),("Y_WIDTH",32,wy)], [("A",true,a),("Y",false,y)])
  | .binary o s s' wa wb wy a b y => (bi o, [("A_SIGNED",32,b1 s),("B_SIGNED",32,b1 s'),("A_WIDTH",32,wa),("B_WIDTH",32,wb),("Y_WIDTH",32,wy)], [("A",true,a),("B",true,b),("Y",false,y)])
  | .mux w a b s y => ("$mux", [("WIDTH",32,w)], [("A",true,a),("B",true,b),("S",true,s),("Y",false,y)])
  | .dff w p c d q => ("$dff", [("WIDTH",32,w),("CLK_POLARITY",1,b1 p)], [("CLK",true,c),("D",true,d),("Q",false,q)])
  | .dffe w p e c d en q => ("$dffe", [("WIDTH",32,w),("CLK_POLARITY",1,b1 p),("EN_POLARITY",1,b1 e)], [("CLK",true,c),("D",true,d),("EN",true,en),("Q",false,q)])
  | .mem w sz off ab _ wps rps =>
    let nr := rps.length; let nw := wps.length; let xs := fun n => List.replicate n Bit.x
    ("$mem_v2", [("WIDTH",32,w),("SIZE",32,sz),("OFFSET",32,off),("ABITS",32,ab),("RD_PORTS",32,nr),("WR_PORTS",32,nw),
      ("RD_CLK_ENABLE",nr,0),("RD_CLK_POLARITY",nr,2^nr-1),("RD_TRANSPARENCY_MASK",nr*nw,0),("RD_COLLISION_X_MASK",nr*nw,0),("RD_WIDE_CONTINUATION",nr,0),
      ("RD_CE_OVER_SRST",nr,0),("WR_CLK_ENABLE",nw,2^nw-1),("WR_CLK_POLARITY",nw,2^nw-1),("WR_PRIORITY_MASK",nw*nw,0),("WR_WIDE_CONTINUATION",nw,0)],
     [("RD_CLK",true,xs nr),("RD_EN",true,List.replicate nr .one),("RD_ARST",true,List.replicate nr .zero),("RD_SRST",true,List.replicate nr .zero),
      ("RD_ADDR",true,rps.flatMap (·.addrBits)),("RD_DATA",false,rps.flatMap (·.dataBits)),("WR_CLK",true,wps.flatMap (·.clkBits)),
      ("WR_EN",true,wps.flatMap (·.enBits)),("WR_ADDR",true,wps.flatMap (·.addrBits)),("WR_DATA",true,wps.flatMap (·.dataBits))])
  | _ => panic! "cell"
def cj (c : Cell) : String :=
  let (ty,p,cs) := enc c.spec
  let xp := match c.spec with
    | .mem w sz _ _ i _ r =>
      let xs := fun n => "\"" ++ String.ofList (List.replicate n 'x') ++ "\""
      let ini := match i with | _ :: _ => String.ofList (List.replicate (w*sz) '0') | _ => "x"
      ",\"MEMID\":\"\\\\" ++ c.name ++ "\",\"INIT\":\"" ++ ini ++ "\",\"RD_ARST_VALUE\":" ++ xs (w*r.length) ++ ",\"RD_SRST_VALUE\":" ++ xs (w*r.length) ++ ",\"RD_INIT_VALUE\":" ++ xs (w*r.length)
    | _ => ""
  s!"\"{c.name}\":\{\"hide_name\":0,\"type\":\"{ty}\",\"parameters\":\{{",".intercalate (p.map fun (k,w,v) => s!"\"{k}\":{bin w v}")}{xp}},\"attributes\":\{},\"port_directions\":\{{",".intercalate (cs.map fun (k,i,_) => s!"\"{k}\":\"{if i then "input" else "output"}\"")}},\"connections\":\{{",".intercalate (cs.map fun (k,_,l) => s!"\"{k}\":{bsj l}")}}}"
/-- The nets that a line drives: the first one and how many. -/
def drives : Line → List (Nat × Nat)
  | .wire (w := w) (.net n _) _ | .reg (w := w) (.net n _) .. => [(n, w)]
  | _ => []

/-- The names of the ports that `soc.v` uses: `dbus_req_addr` is `da`. -/
def short (s : String) : String :=
  match s.splitOn "_" with
  | bus :: rest =>
    let names := [("req_valid", "v"), ("req_ready", "r"), ("req_addr", "a"), ("req_data", "d"), ("req_sel", "s"), ("req_we", "we"),
      ("resp_valid", "rv"), ("resp_ready", "rr"), ("resp_data", "rd")]
    match names.lookup ("_".intercalate rest) with
    | some x => (bus.take 1).toString ++ x
    | none => s
  | [] => s

def mj (m : YosysModule) (words : List (Nat × Nat)) (tables late : List Nat) : String :=
  let ini := m.inits.map fun (n,v) => s!"\"init_{n}\":\{\"hide_name\":0,\"bits\":[{n}],\"attributes\":\{\"init\":\"{b1 v}\"}}"
  let names := words.flatMap fun (n, w) => (List.range w).map fun i => s!"\"N_{n}_{i}\":\{\"hide_name\":0,\"bits\":[{n + i}],\"attributes\":\{}}"
  s!"\{\"tables\":{tables},\"late\":{late},\"modules\":\{\"top\":\{\"attributes\":\{\"top\":\"1\"},\"ports\":\{{",".intercalate (m.ports.map fun p => s!"\"{short p.name}\":\{\"direction\":\"{match p.direction with | .input => "input" | _ => "output"}\",\"bits\":{bsj p.bits}}")}},\"cells\":\{{",\n".intercalate (m.cells.zipIdx.map fun (c, i) => cj { c with name := c.name ++ toString i })}},\"netnames\":\{{",".intercalate (ini ++ names)}}}}}"

namespace Graphiti.AtomicActions.Rv32.Dual
open Exp (mux)

def netOf : Exp w → Nat
  | .net n _ => n
  | _ => 0

/-- Each bit of these lines is one table of at most six inputs: the new equations, except the words that the mapper does better. -/
def tables : List Nat :=
  let mapper := [Fast.loaded got drespD sizeM 0, Fast.loaded gotDev mrespD sizeM 0].map Line.key ++ Fast.places.map Line.key ++
    [netOf nextPc, netOf target, netOf elsewhere, netOf (file opC0), 1666 + 4480, 6384 + 48]
  ((Fast.request ++ Fast.next ++ Fast.shape ++ Fast.operands ++ Fast.targets ++ Fast.control ++ Fast.after).filter fun l =>
    !mapper.contains l.key).flatMap (fun l => (drives l).flatMap fun (n, w) => (List.range w).map (n + ·)) ++
    [back, ireqV, off0, off1, badTarget, wrong, wrongFirst, jumped].map netOf

end Graphiti.AtomicActions.Rv32.Dual

def main : List String → IO UInt32
  | ["pipeline", out] => do IO.FS.writeFile out (mj Pipeline.rtl [] [] []); return 0
  | ["dual", out] => do IO.FS.writeFile out (mj Dual.rtl (Dual.lines.flatMap drives) [] []); return 0
  | ["fast", out] => do IO.FS.writeFile out (mj Dual.fast (Dual.Fast.lines.flatMap drives) Dual.tables [1709]); return 0
  | _ => do IO.eprintln "export.lean DESIGN OUT.json"; return 1
