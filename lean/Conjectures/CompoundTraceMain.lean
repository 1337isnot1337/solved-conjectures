import Conjectures.CompoundTraceGuarantee
import Conjectures.CompoundTraceCost
import Conjectures.CompoundTraceBits

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

variable {t : ℕ}

variable {Q : I → I → ℚ}
open Function.Embedding

abbrev Schedule (Q : I → I → ℚ) (ε : ℚ) :=
  Tests I (digits Q) (duration (Fintype.card I) ε)

def request (Q : I → I → ℚ) (ε : ℚ) (a : Schedule Q ε) :=
  query Q (digits Q) (duration (Fintype.card I) ε) a

def approximation (Q : I → I → ℚ) (ε : ℚ) (k : Degree I) (e : Equiv.Perm I)
    (z : Schedule Q ε → ℚ) : ℚ :=
  answer Q (digits Q) (duration (Fintype.card I) ε) k e z

theorem requests (hQ : ∀ i j, 0 ≤ Q i j) (ε : ℚ) (a : Schedule Q ε) :
    Fintype.card (request Q ε a).V = duration (Fintype.card I) ε * Fintype.card I ∧
      ∀ i j, 0 ≤ closed (request Q ε a) i j :=
  ⟨order Q (duration_pos _ _) a,query_nn (binary hQ).nn (duration_pos _ _) a⟩

/-- The randomized reduction assumes a maximum-weight assignment and a
joint distribution of accurate ordinary permanent estimates. The assignment
solver, the Jerrum–Sinclair–Vigoda sampler and the bit-operation running
time are outside this theorem. -/
theorem reduction_bound {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {ε : ℚ} {δ : ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) (k : Degree I) (he : 0 < ε) (h1 : ε < 1)
    (e : Equiv.Perm I) (hm : Optimal Q e) (hp : Law p) (z : Ω → Schedule Q ε → ℚ)
    (hz : ∀ a : Schedule Q ε, 1 - δ / Fintype.card (Schedule Q ε) ≤
      chance p (fun ω => Succeeds (request Q ε a) (z ω a))) :
    (∀ ω, 0 ≤ approximation Q ε k e (z ω)) ∧
    (rho (lift Q) k = 0 → ∀ ω, approximation Q ε k e (z ω) = 0) ∧
    1-δ ≤ chance p (fun ω => Close ε (rho (lift Q) k) (approximation Q ε k e (z ω))) := by
  have h := binary hQ
  refine ⟨fun ω => answer_nn Q k e (z ω),fun hk ω => deterministic hm h.nn hk (z ω),?_⟩
  exact guarantee h hm k (duration_pos _ _) (by exact_mod_cast he : (0:ℝ) < ε)
    (by exact_mod_cast h1.le) (duration_range _ he).1 hp z hz

end
end CompoundTrace
