import Conjectures.MooreLimitWeights
import Conjectures.MooreFactorResult
import Conjectures.MooreFactorGap
import Conjectures.MooreRootsMatrix

/-! Limiting masses of these narrow spectral clusters must be rational.
The argument retains a common filter for all integral trace identities. -/

namespace MooreGap.Limit
open Finset Filter Real Topology Roots
open scoped Classical
noncomputable section

variable {k : ℕ} {T : ℕ → Multiset (Finset ℝ)}
  {R : ℕ → Multiset ℝ} {b : ℕ → ℝ → Fin k} {c a : Fin k → ℝ} {t δ ε L : ℕ → ℝ}

theorem rational (neg : ∀ i, a i = -a i.rev) (mass : ∑ i, c i = 1)
    (symm : ∀ i, c i = c i.rev)
    (small : Tendsto δ atTop (𝓝 0)) (err : Tendsto ε atTop (𝓝 0))
    (lim : ∀ i, Tendsto (fun n => proportion (R n) (b n) i) atTop (𝓝 (c i)))
    (h : ∀ᶠ n in atTop, R n = ((T n).map Finset.val).sum ∧ ∀ S ∈ T n,
      Factor.Valid S ∧ Clustered S (b n) (L n) (ε n) ∧
      ∀ x ∈ S, |x - (t n * a (b n x) - c (b n x))| ≤ δ n) :
    ∀ i, ∃ q : ℚ, c i = (q:ℝ) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have sub : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have mem := membership (u:=u) neg mass (small.mono_left sub) (err.mono_left sub)
    (fun i => (lim i).mono_left sub) (h.filter_mono sub)
  exact Factor.rational symm mem
    (Factor.bounded_trace (u:=(u:Filter ℕ)) (t:=t) neg (fun _ hv => hv))

theorem mem_roots (A : Multiset (Finset ℝ)) (S : Finset ℝ) (hs : S ∈ A)
    (x : ℝ) (hx : x ∈ S) : x ∈ (A.map Finset.val).sum := by
  induction A using Multiset.induction_on with
  | empty => simp at hs
  | cons U A ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.mem_add]
    rcases Multiset.mem_cons.mp hs with rfl|h
    · exact Or.inl hx
    · exact Or.inr (ih h)

end
end MooreGap.Limit
