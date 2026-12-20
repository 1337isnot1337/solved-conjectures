import Conjectures.PCFIdealEvent

/-! Multiply the avoidance bounds one group at a time when every
group occupies at most half a palette on the test. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}

private theorem exp_miss {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ 1/2) :
    exp (-2*u) ≤ 1-u := by
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*u)) (show 0 ≤ 1-u by linarith)
  nlinarith only [h,mul_nonneg hu (sub_nonneg.mpr hl)]

theorem System.Law.avoid_many [Nonempty Ω] (h : M.Law F) (pos : 0 < Q)
    {U : Finset V} (cap : ∀ y ∈ U, Q ≤ (M.colors y).card)
    (small : ∀ y ∈ U, 2*(U ∩ M.group y).card ≤ Q)
    (S : Finset V) (sub : S ⊆ U) (distinct : ∀ y ∈ S, x ∉ M.group y) :
    exp (-2*((S.card:ℝ)/Q)) ≤ prob (avoids F x S) := by
  induction S using Finset.strongInductionOn with
  | _ S rec =>
    by_cases ne : S.Nonempty
    · obtain ⟨y,hy⟩ := ne
      let T := S ∩ M.group y
      have nt : T.Nonempty := ⟨y,mem_inter.mpr ⟨hy,M.member _⟩⟩
      have st : T ⊆ S := inter_subset_left
      have ss : S \ T ⊆ S := sdiff_subset
      have ih := rec _ (sdiff_ssubset st nt) (ss.trans sub) (fun i hi => distinct i (ss hi))
      have outside : ∀ z ∈ T, ∀ i ∈ S \ T, i ∉ M.group z := by
        intro z hz i hi
        rw [(M.same (mem_inter.mp hz).2).1]
        exact fun e => (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨ss hi,e⟩)
      have lim := h.miss pos (fun z hz => cap z (sub (st hz)))
        (fun z hz => distinct z (st hz)) outside
      rw [sdiff_union_of_subset st] at lim
      have ht : 2*T.card ≤ Q := (Nat.mul_le_mul_left 2
        (card_le_card (inter_subset_inter sub (Subset.refl _)))).trans (small y (sub hy))
      have size : (T.card:ℝ)/Q ≤ 1/2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        norm_num
        rw [mul_comm]
        exact_mod_cast ht
      have eq : (S.card:ℝ) = T.card + ((S \ T).card:ℝ) := by
        rw [add_comm]
        exact_mod_cast (card_sdiff_add_card_eq_card st).symm
      rw [eq,add_div,mul_add,exp_add]
      exact (mul_le_mul (exp_miss (by positivity) size) ih (exp_pos _).le (by linarith)).trans lim
    rw [not_nonempty_iff_eq_empty.mp ne,prob_avoids_empty]
    simp

end
end PCF
