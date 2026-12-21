import Conjectures.MooreNonlinearSum

/-! The trace on the nonintegral spectrum, counting each eigenvalue with multiplicity. -/

namespace MooreGap.Nonlinear
open Finset Real Polynomial Filter
open scoped Classical

private theorem in_total {T : Multiset (ℤ[X] × Finset ℝ)} {q : ℤ[X] × Finset ℝ}
    (hq : q ∈ T) {x : ℝ} (hx : x ∈ q.2) :
    x ∈ (T.map fun r => r.2.val).sum := by
  induction T using Multiset.induction_on with
  | empty => simp at hq
  | cons t T ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.mem_add]
    rcases Multiset.mem_cons.mp hq with rfl|h
    · exact Or.inl hx
    exact Or.inr (ih h)

theorem filtered {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℕ in atTop, ∀ a : ℝ, 0 ≤ a → a ≤ (log z)^(1/8:ℝ)/8 →
      ∀ {p : ℤ[X]} {V : Type} (S : Finset V) (y : V → ℝ),
        p.Monic → (p.map (Int.castRingHom ℝ)).Splits →
        (p.map (Int.castRingHom ℝ)).roots = S.val.map y →
        (∀ i ∈ S, |(y i)^2 - 5*(z:ℝ)^2| ≤ 4*a) →
        (a+1)*|∑ i ∈ S with ¬ ∃ t : ℤ, y i = (t:ℝ), y i| ≤ ε*S.card*z := by
  filter_upwards [trace he] with z step
  intro a ha small p V S y hm sp roots near
  obtain ⟨T,hT,_,total⟩ := Factor.decompose hm sp
  rw [roots] at total
  have h : (a+1)*|((S.val.map y).map term).sum| ≤ ε*(S.val.map y).card*z := by
    rw [total]
    apply sum_bound T ha
    intro q hq
    apply term_bound (hT q hq) he
    intro size
    apply step a ha small (hT q hq) size
    intro x hx
    have mem := in_total hq hx
    rw [← total] at mem
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp mem
    exact near i hi
  rw [Multiset.map_map,Multiset.card_map] at h
  rw [sum_filter]
  exact h

end MooreGap.Nonlinear
