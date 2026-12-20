import Conjectures.FourierCircuitMaximal

namespace FourierDim.Circuits
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G] {L : Finset G} {a : ℝ} {b : G}

/-- Once the quotient construction stops, fewer than 7a labels suffice to
hit every short representation of any fixed nonzero target. -/
theorem Rare.cover (rare : Rare L a) (hb : b ≠ 0) :
    ∃ X ⊆ L, (X.card:ℝ) < 7*a ∧ ∀ T, Short L b T → ∃ x ∈ T, x ∈ X := by
  let A := L.powerset.filter (Short L b)
  have nonempty (T : Finset G) (ht : T ∈ A) : T.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hb (by simpa using (mem_filter.mp ht).2.2.2.symm)
  obtain ⟨F,sub,dis,meet⟩ := maximal_apart A nonempty
  have short (T : Finset G) (ht : T ∈ F) : Short L b T := (mem_filter.mp (sub ht)).2
  refine ⟨F.biUnion id,?_,?_,?_⟩
  · intro x hx
    obtain ⟨T,t,xt⟩ := mem_biUnion.mp hx
    exact (short T t).1 xt
  · have bound : (F.biUnion id).card ≤ F.card * 7 :=
      card_biUnion_le_card_mul F id 7 fun T t => (short T t).2.1
    rw [mul_comm]
    exact lt_of_le_of_lt (by exact_mod_cast bound : ((F.biUnion id).card:ℝ) ≤ F.card * 7)
      (mul_lt_mul_of_pos_right (rare b hb F short dis) (by norm_num))
  intro T t
  exact meet T (mem_filter.mpr ⟨mem_powerset.mpr t.1,t⟩)

end
end FourierDim.Circuits
