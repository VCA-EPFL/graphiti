/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gurvan Debaussart
-/

module

public import Graphiti.Projects.Noc.Lang
public import Graphiti.Projects.Noc.Buffer
public import Graphiti.Projects.Noc.Topology.Torus
public import Graphiti.Projects.Noc.BuildExpr
public import Graphiti.Projects.Noc.BuildModule

-- Needed to run the `#eval!` commands below.
public meta import Graphiti.Core.Graph.ExprHigh
public meta import Graphiti.Projects.Noc.Buffer
public meta import Graphiti.Projects.Noc.Topology.Torus
public meta import Graphiti.Projects.Noc.BuildExpr

@[expose] public section

namespace Graphiti.Projects.Noc.Examples

  abbrev Data : Type := Nat

  def dt : DirectedTorus :=
    {
      size_x := 2
      size_y := 2
    }

  def topo := dt.to_topology

  def n : Noc Data dt.netsz :=
    {
      topology := topo
      routing_policy := dt.AbsoluteRoutingPolicy Data
      buffer := Buffer.Unbounded.bag dt.netsz (dt.AbsoluteFlit Data)
      DataS := "Nat"
    }

  -- If we want to extract to hardware, we have to implement a router
  --  * Router require inputs which all goes to a bag. mkhead does not require
  --    extra care
  --  * A second arbiter takes values from the bag and compare the destination
  --  `rid` with the current `rid`, output a decision id
  --  * We have an output component which takes an output direction and a Flit,
  --  and output it to the correct `Flit`

  -- The n.router is special in our cases because it is very simple:
  -- It does not require a MkHead (The head is exactly the destination)
  -- Which mean the implementation of a Router should be quite easy?

  def tmp := n.build_expr

  #eval! tmp
  #eval! tmp |> toString |> IO.print

  def tmp' := n.build_expr

  #eval! tmp' |> toString |> IO.print


end Graphiti.Projects.Noc.Examples
