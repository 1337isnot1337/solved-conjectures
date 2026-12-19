import Conjectures.Erdos176Counting

/-!
An elementary local lemma for words. The cost of imposing one more
variable is bounded by a factor R. Removing every variable occurring in
an event therefore costs at most R to the size of its support.
-/
namespace E176.Local
noncomputable section
open Finset
open scoped Classical

variable {α ι : Type} [Fintype α]
variable (S : ι → Finset α) (bad : ι → (α → Bool) → Prop)
variable {R : ℝ}

lemma remove (U : Finset α) (hR : 1 ≤ R)
    (h : ∀ V ⊆ U, ∀ y ∈ V, count S bad (V.erase y) ≤ R * count S bad V)
    (W : Finset α) : count S bad (U \ W) ≤ R^W.card * count S bad U := by
  have hr : 0 ≤ R := by linarith
  induction W using Finset.induction_on with
  | empty => simp
  | @insert x W hx ih =>
    have he : U \ insert x W = (U \ W).erase x := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [he,card_insert_of_notMem hx,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hr)
    by_cases ht : x ∈ U \ W
    · exact h _ sdiff_subset x ht
    rw [erase_eq_of_notMem ht]
    exact le_mul_of_one_le_left (assignments_nonneg _) hR

variable [Fintype ι] (p : ι → ℝ)

lemma ratio (hR : 1 ≤ R)
    (dep : ∀ i σ τ, (∀ a ∈ S i, σ a = τ a) → bad i σ → bad i τ)
    (hp : ∀ i, 0 ≤ p i)
    (bound : ∀ i, assignments (bad i) ≤ p i * 2^Fintype.card α)
    (through : ∀ x, ∑ i ∈ univ.filter (fun i => x ∈ S i), p i * R^(S i).card ≤ 1 - 1/R)
    (U : Finset α) : ∀ x ∈ U, count S bad (U.erase x) ≤ R * count S bad U := by
  have hr : 0 < R := by linarith
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro x hx
    let V := U.erase x
    have hc := charge S bad U x p dep bound
    have hv : ∀ W ⊆ V, ∀ y ∈ W, count S bad (W.erase y) ≤ R * count S bad W :=
      fun W h => ih W (Finset.ssubset_of_subset_of_ssubset h (erase_ssubset hx))
    have hnn : 0 ≤ count S bad V := assignments_nonneg _
    have cost : (∑ i ∈ incident S U x, p i * count S bad (U \ S i)) ≤
        (1-1/R) * count S bad V := by
      calc
        _ ≤ ∑ i ∈ incident S U x, p i * R^(S i).card * count S bad V := by
          refine sum_le_sum fun i hi => ?_
          have hxi := (mem_filter.mp hi).2.1
          have he : U \ S i = V \ S i := by
            ext y
            simp only [V,mem_sdiff,mem_erase]
            constructor
            · rintro ⟨hu,hs⟩
              exact ⟨⟨by rintro rfl; exact hs hxi,hu⟩,hs⟩
            exact fun h => ⟨h.1.2,h.2⟩
          rw [he,mul_assoc]
          exact mul_le_mul_of_nonneg_left (remove S bad V hR hv _) (hp i)
        _ = (∑ i ∈ incident S U x, p i * R^(S i).card) * count S bad V := (sum_mul ..).symm
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hnn
          refine le_trans ?_ (through x)
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => mul_nonneg (hp i) (by positivity))
          exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
    have hf : 1/R * count S bad V ≤ count S bad U := by
      change count S bad V ≤ _ at hc
      linarith
    rw [one_div,inv_mul_le_iff₀ hr] at hf
    exact hf

theorem avoid (hR : 1 ≤ R) (hne : ∀ i, (S i).Nonempty)
    (dep : ∀ i σ τ, (∀ a ∈ S i, σ a = τ a) → bad i σ → bad i τ)
    (hp : ∀ i, 0 ≤ p i)
    (bound : ∀ i, assignments (bad i) ≤ p i * 2^Fintype.card α)
    (through : ∀ x, ∑ i ∈ univ.filter (fun i => x ∈ S i), p i * R^(S i).card ≤ 1 - 1/R) :
    ∃ σ, ∀ i, ¬bad i σ := by
  have rem := remove S bad univ hR (fun V _ => ratio S bad p hR dep hp bound through V) univ
  rw [sdiff_self] at rem
  have he (σ : α → Bool) : good S bad ∅ σ := by
    intro i hi
    obtain ⟨x,hx⟩ := hne i
    exact False.elim (notMem_empty x (hi hx))
  have ht : 0 < count S bad ∅ := by
    simp [count,assignments,he]
  have ho : 0 < count S bad univ := pos_of_mul_pos_right (ht.trans_le rem)
    (pow_nonneg (by linarith) _)
  by_contra! h
  have hz (σ : α → Bool) : ¬good S bad univ σ := by
    obtain ⟨i,hi⟩ := h σ
    exact fun e => e i (subset_univ _) hi
  simp [count,assignments,hz] at ho

end
end E176.Local
