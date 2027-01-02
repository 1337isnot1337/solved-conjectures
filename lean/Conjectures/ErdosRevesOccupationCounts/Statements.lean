import Conjectures.ErdosRevesOccupationCounts.Crossings
import Conjectures.ErdosRevesOccupationCounts.Model
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Statements of the main theorems that are not formalized

These definitions record, in the notation of this development, the main probabilistic theorems of
PROOF.md and BOUNDARY.md whose proofs are **not** formalized. They are propositions, not theorems:
nothing in the development assumes them. `W` is the law of the walk (independent fair signs).

* `Theorem1Comparison`: inequality (1) of PROOF Theorem 1;
* `Theorem1Uniform`: the order bound and (2) of PROOF Theorem 1 on one event;
* `Theorem1LimitSet`: the set of subsequential limits `[0, 1/16]` (this part uses the singleton
  constant of Feng and Hao);
* `Theorem2` and `Theorem2Frequency`: PROOF Theorem 2;
* `Theorem3Bound` and `Theorem3`: PROOF Theorem 3, (18) and the infinite `limsup`;
* `BoundaryEndpoint` and `BoundaryZero`: the two curves `g_5` and `g_c`, `c > 5`, of BOUNDARY.md and
  the README. -/

open MeasureTheory Filter Finset
open scoped Topology

namespace ErdosRevesOccupationCounts

/-- `h_n = log(n+2)`. -/
noncomputable def hlog (n : ℕ) : ℝ := Real.log (n + 2)

/-- `ℓ_r = 1 + log r`. -/
noncomputable def ell (r : ℕ) : ℝ := 1 + Real.log r

/-- **PROOF Theorem 1, inequality (1)** (statement only). There is an absolute `C` such that almost
surely, for all large `n` and every `1 ≤ r ≤ n + 1`,
`|f_r(n) - B(n)/2| ≤ C(√(B(n) ℓ_r h_n) + ℓ_r h_n)`. -/
def Theorem1Comparison : Prop :=
  ∃ C : ℝ, ∀ᵐ ω ∂W, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ n + 1 →
    |(f ω r n : ℝ) - B ω n / 2| ≤ C * (Real.sqrt (B ω n * ell r * hlog n) + ell r * hlog n)

/-- **PROOF Theorem 1, order bound and (2)** (statement only). On one event of probability one,
`sup_r f_r(n) = O(h_n²)`, and every positive integer sequence `R(n)` with `log R(n) = o(log n)`
(which may be chosen after seeing the path) has `max_{r ≤ R(n)} |f_r(n) - f_1(n)| = o((log n)²)`. -/
def Theorem1Uniform : Prop :=
  ∀ᵐ ω ∂W, (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (f ω r n : ℝ) ≤ C * hlog n ^ 2) ∧
    ∀ R : ℕ → ℕ, (∀ n, 1 ≤ R n) →
      Tendsto (fun n => Real.log (R n) / Real.log n) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc 1 (R n),
        |(f ω r n : ℝ) - f ω 1 n| ≤ ε * Real.log n ^ 2

/-- **PROOF Theorem 1, limit set** (statement only). On one event of probability one, for every
`R` as above and every `1 ≤ r(n) ≤ R(n)`, the subsequential limits of `f_{r(n)}(n)/(log n)²` are
exactly `[0, 1/16]`. -/
def Theorem1LimitSet : Prop :=
  ∀ᵐ ω ∂W, ∀ R : ℕ → ℕ, (∀ n, 1 ≤ R n) →
    Tendsto (fun n => Real.log (R n) / Real.log n) atTop (𝓝 0) →
    ∀ r : ℕ → ℕ, (∀ n, 1 ≤ r n ∧ r n ≤ R n) →
      {x : ℝ | MapClusterPt x atTop fun n => (f ω (r n) n : ℝ) / Real.log n ^ 2} =
        Set.Icc 0 (1 / 16)

/-- **PROOF Theorem 2, (12)** (statement only): for each deterministic positive integer sequence,
almost surely `f_{r(n)}(n) = 0` infinitely often, i.e. the liminf is zero. -/
def Theorem2 : Prop :=
  ∀ r : ℕ → ℕ, (∀ n, 1 ≤ r n) → ∀ᵐ ω ∂W, ∃ᶠ n : ℕ in atTop, f ω (r n) n = 0

/-- **PROOF Theorem 2, upper frequency** (statement only): along a deterministic strictly
increasing sequence of times on which `r(n) → ∞`, the zero counts have positive upper frequency. -/
def Theorem2Frequency : Prop :=
  ∀ r : ℕ → ℕ, (∀ n, 1 ≤ r n) → ∀ ν : ℕ → ℕ, StrictMono ν → Tendsto (r ∘ ν) atTop atTop →
    ∀ᵐ ω ∂W, ∃ c > (0 : ℝ), ∃ᶠ J in atTop,
      c ≤ (((range J).filter fun j => f ω (r (ν j)) (ν j) = 0).card : ℝ) / J

/-- **PROOF Theorem 3, (18)** (statement only). -/
def Theorem3Bound : Prop :=
  ∀ D > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
    (r : ℝ) ≤ D * Real.sqrt n → c ≤ W.real {ω | m ≤ f ω r n}

/-- **PROOF Theorem 3** (statement only): if `2 ≤ r(n) ≤ D√n` infinitely often, or `r(n) = 1`
eventually, then almost surely `limsup f_{r(n)}(n) = ∞`. -/
def Theorem3 : Prop :=
  ∀ r : ℕ → ℕ, (∀ n, 1 ≤ r n) →
    ((∃ D > (0 : ℝ), ∃ᶠ n : ℕ in atTop, 2 ≤ r n ∧ (r n : ℝ) ≤ D * Real.sqrt n) ∨
      ∀ᶠ n : ℕ in atTop, r n = 1) →
    ∀ᵐ ω ∂W, ∀ m : ℕ, ∃ᶠ n : ℕ in atTop, m ≤ f ω (r n) n

/-- `g_c(n) = 2 log log n + c log log log n`. -/
noncomputable def gc (c : ℝ) (n : ℕ) : ℝ :=
  2 * Real.log (Real.log n) + c * Real.log (Real.log (Real.log n))

/-- **BOUNDARY, equality at 5** (statement only): if `r(n) ≤ √(n g_5(n)) + O(√(n/log log n))`
eventually, then almost surely `limsup f_{r(n)}(n) = ∞`. -/
def BoundaryEndpoint : Prop :=
  ∀ r : ℕ → ℕ, (∀ n, 1 ≤ r n) →
    (∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (r n : ℝ) ≤ Real.sqrt (n * gc 5 n) + K * Real.sqrt (n / Real.log (Real.log n))) →
    ∀ᵐ ω ∂W, ∀ m : ℕ, ∃ᶠ n : ℕ in atTop, m ≤ f ω (r n) n

/-- **BOUNDARY, beyond 5** (statement only): if `r(n) ≥ √(n g_c(n)) - O(√(n/log log n))` eventually
for some `c > 5`, then almost surely `f_{r(n)}(n) = 0` eventually. -/
def BoundaryZero : Prop :=
  ∀ c > (5 : ℝ), ∀ r : ℕ → ℕ, (∀ n, 1 ≤ r n) →
    (∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.sqrt (n * gc c n) - K * Real.sqrt (n / Real.log (Real.log n)) ≤ r n) →
    ∀ᵐ ω ∂W, ∀ᶠ n : ℕ in atTop, f ω (r n) n = 0

end ErdosRevesOccupationCounts
