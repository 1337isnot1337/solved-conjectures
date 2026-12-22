import Conjectures.TenCycleConnect
import Conjectures.TenCycleMany

/-! Union over the ordered pairs of disjoint original lines. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset
open scoped Classical
noncomputable section

variable {Λ P : Type} [Fintype Λ]

variable [DecidableEq Λ] {pts : Λ → Finset P} {r : ℕ} {p : ℝ}

theorem Pr_three (LH : LineHyp pts r) (hp : 0 ≤ p) (hp' : p ≤ 1) (C : ℕ) :
    Pr p (fun ω => ¬ P3 pts C ω) ≤ (Fintype.card Λ:ℝ)^2 * ((r:ℝ)^2*p)^C := by
  let S := univ.filter (fun t : Λ × Λ => ¬ Meets pts t.1 t.2)
  let E (t : Λ × Λ) (ω : Λ → Bool) :=
    C ≤ (connectors pts t.1 t.2 ∩ selected ω).card
  have cover : ∀ ω, ¬ P3 pts C ω → ∃ t ∈ S, E t ω := by
    intro ω h
    unfold P3 at h
    push Not at h
    obtain ⟨L,L',hd,hc⟩ := h
    refine ⟨(L,L'),mem_filter.mpr ⟨mem_univ _,hd⟩,?_⟩
    simpa only [E,connectors_selected] using hc.le
  have prob : ∀ t ∈ S, Pr p (E t) ≤ ((r:ℝ)^2*p)^C := by
    intro t ht
    have h := connectors_card LH (mem_filter.mp ht).2
    refine (Pr_many hp hp' _ C).trans ?_
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hp) _
  refine (Pr_cover hp hp' S E cover prob).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have sz : S.card ≤ (Fintype.card Λ)^2 := by
    simpa only [card_univ,Fintype.card_prod,sq] using
      (card_le_card (show S ⊆ univ from filter_subset _ _))
  exact_mod_cast sz

end
end DukeErdosRodlTenCycles.Sample
