import Conjectures.CompoundTraceJSVSimulation
import Conjectures.CompoundTraceJSVTestCost
import Conjectures.CompoundTraceJSVWeightCost

/-! Work bounds for the matching sampler on one tape. -/

namespace CompoundTrace.RandomTape.JSV

def flipCost (n : ℕ) := 40*(n+1)

def transitionCost (n w : ℕ) :=
  flipCost n + weightCost n w + weightCost n w + (w+1) + acceptCost w + 1

def walkWidth (n h b : ℕ) :=
  (2*accuracy n (rounds n h) + 1 + walkSteps n h) + weightBits n h b + 2

def walkCost (n h b : ℕ) :=
  4*(bitLimit n h+1) + 2*(n+1) + (1 + walkSteps n h * transitionCost n (walkWidth n h b))

end CompoundTrace.RandomTape.JSV
