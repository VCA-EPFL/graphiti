/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Receptive
import Graphiti.Projects.AtomicActions.Lowering.OnePass
import Graphiti.Projects.AtomicActions.Lowering.Contract
import Graphiti.Projects.AtomicActions.Lowering.Machine
import Graphiti.Projects.AtomicActions.Lowering.Ram
import Graphiti.Projects.AtomicActions.Lowering.Steady
import Graphiti.Projects.AtomicActions.Lowering.Compose
import Graphiti.Projects.AtomicActions.Lowering.Subst
import Graphiti.Projects.AtomicActions.Lowering.Join
import Graphiti.Projects.AtomicActions.Lowering.Rename
import Graphiti.Projects.AtomicActions.Lowering.Rules
import Graphiti.Projects.AtomicActions.Lowering.Instance
import Graphiti.Projects.AtomicActions.Lowering.Parts
import Graphiti.Projects.AtomicActions.Lowering.Schedule
import Graphiti.Projects.AtomicActions.Lowering.Gates
import Graphiti.Projects.AtomicActions.Lowering.Line
import Graphiti.Projects.AtomicActions.Lowering.Lines
import Graphiti.Projects.AtomicActions.Lowering.Slots
import Graphiti.Projects.AtomicActions.Lowering.Stage
import Graphiti.Projects.AtomicActions.Lowering.Wide
import Graphiti.Projects.AtomicActions.Lowering.Text
import Graphiti.Projects.AtomicActions.Lowering.Print
import Graphiti.Projects.AtomicActions.Examples.RunningTotalByte
import Graphiti.Projects.AtomicActions.Examples.RunningTotalRTL
import Graphiti.Projects.AtomicActions.Examples.LoweringCheats
import Graphiti.Projects.AtomicActions.Examples.TwoPerCycle
import Graphiti.Projects.AtomicActions.Examples.TwoTotalsRTL
import Graphiti.Projects.AtomicActions.Examples.PairSum
import Graphiti.Projects.AtomicActions.Examples.PairSumRTL
import Graphiti.Projects.AtomicActions.Examples.PipelinedCpuRTL
import Graphiti.Projects.AtomicActions.Examples.CpuParts
import Graphiti.Projects.AtomicActions.Examples.CpuFromParts
import Graphiti.Projects.AtomicActions.Examples.MergeRTL
import Graphiti.Projects.AtomicActions.Examples.Rv32.CoreRTL
import Graphiti.Projects.AtomicActions.Examples.Rv32.System
import Graphiti.Projects.AtomicActions.Examples.Rv32.SpecCases
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Correct
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Cases
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.RTL
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.RTL
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.FastRTL
import Graphiti.Projects.AtomicActions.Examples.Rv32.Closed
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Memories
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Memories
import Graphiti.Projects.AtomicActions.Examples.Rv32.Files
import Graphiti.Projects.AtomicActions.Ecp5.Print
import Graphiti.Projects.AtomicActions.Examples.RunningTotalMapped
import Graphiti.Projects.AtomicActions.Examples.Rv32.Mapped
import Graphiti.Projects.AtomicActions.Examples.Rv32.MappedCorrect
import Graphiti.Projects.AtomicActions.Ecp5.ChipRuns
import Graphiti.Projects.AtomicActions.Ecp5.ChipPrint
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Chip
