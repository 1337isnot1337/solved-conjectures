/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/CurvatureVariance/Statements/Percolation/OpenGraph.lean. Changed here: the module keywords and import paths.
  See ../LICENSE-lean-pool.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.Edge
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.LatticeGraph
import Conjectures.FPPLimitShape.CurvatureVariance.Statements.Lattice.Vertex

/-!
# `CurvatureVariance.openGraph`

One of the definitions in which the statements of this library are written: the main theorem
`CurvatureVariance.lintegral_exp_passageTime_le` (Theorem `thm:main`), its corollary
`CurvatureVariance.evariance_passageTime_floorVertex_le_uniform`, the theorem at one direction
`CurvatureVariance.evariance_passageTime_floorVertex_le`, the results the paper cites and their
companions. Each statement and each definition is in a file of its own, and depends only on Mathlib
and on these definitions.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace CurvatureVariance

/-- The open subgraph of bond percolation on `ℤ^d`: the graph whose edges are the open edges,
those of the set `S` of nearest-neighbour edges. -/
def openGraph (m : ℕ) (S : Set (Edge m)) : SimpleGraph (Vertex m) :=
  SimpleGraph.fromEdgeSet ((↑) '' S)

end CurvatureVariance
