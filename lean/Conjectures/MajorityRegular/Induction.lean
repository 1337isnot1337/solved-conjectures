module

public import Conjectures.MajorityRegular.Relax

/-!
# Induction on the number of active constraints

Use only shorter systems to bound the cost of relaxations, even when a
relaxation keeps every index and simply deactivates one trial.
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical
variable {V I : Type*} [Fintype V] {s B : ℕ}
  {t : Tests V I} {S : System V I} {w : ℕ → ℝ} {X Y L : ℝ}

theorem controlled (ht : Limited t s B) (hb : Budget s B w X Y L)
    (hf : Fits t S) : Controlled t s w S := by
  suffices aux : ∀ n : ℕ, ∀ R : System V I, R.keys.card = n → Fits t R → Controlled t s w R from
    aux S.keys.card S rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hn hr
    have earlier : Earlier t s w n := fun A ha hl => ih _ hl A rfl ha
    intro i _ T hT u hu hn'
    by_cases hh : s ≤ T.card
    · have hc : T.card ≤ 2*s := by
        have bound := (card_le_card (insert_subset hu hT)).trans (ht.width i)
        rw [card_insert_of_notMem hn'] at bound
        omega
      obtain ⟨pos,d,hd,g,H,p,coeff⟩ := hb.count T.card hh hc
      let U : Finset V := {t.center i, u}
      have hv : t.center i ≠ u := by
        intro e
        exact ht.loopless i (e.symm ▸ hu)
      have hcard : U.card = 2 := by simp [U,hv]
      have hdis : Disjoint U T := by
        rw [disjoint_left]
        intro x hx h
        rcases mem_insert.mp hx with he|he
        · exact ht.loopless i (he ▸ hT h)
        · exact hn' ((mem_singleton.mp he) ▸ h)
      have a := marked_pivot ht hb.toAccount earlier hr hn.le hdis (hd.trans hh) hd p (t.word i)
      rw [hcard,show (3:ℝ)^2 = 9 by norm_num,← mul_assoc _ _ (Z t s R)] at a
      apply le_of_mul_le_mul_left _ (show 0 < 9 * levelCount T.card s by positivity)
      simp only [pivot,and_assoc]
      rw [← mul_assoc _ (w T.card)]
      exact a.trans (mul_le_mul_of_nonneg_right coeff (mass_nn _))
    · have hz : mass (fun c => pivot t s i T u c ∧ accepts t s R c) = 0 := by
        apply sum_eq_zero
        intro c _
        have he : ¬pivot t s i T u c := by
          intro H
          exact hh (H.1 ▸ card_filter_le _ _)
        simp [he,mark]
      rw [hz]
      exact mul_nonneg (hb.nn _) (mass_nn _)

theorem survival (ht : Limited t s B) (hb : Budget s B w X Y L)
    (hf : Fits t S) : 0 < Z t s S := by
  have pre : ∀ n : ℕ, ∀ R : System V I, R.keys.card = n → Fits t R → 0 < Z t s R := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hn hr
      by_cases he : R.keys = ∅
      · simp [Z,accepts,he,mass,mark]
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
      have smaller : (excise R {i}).keys.card < n := by
        rw [← hn]
        simp only [excise,sdiff_singleton_eq_erase]
        exact card_erase_lt_of_mem hi
      have before := ih _ smaller (excise R {i}) rfl hr
      have hctrl : Earlier t s w n := fun _ h _ => controlled ht hb h
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hb.small) before)
        (normalized_drop ht hb.toAccount hctrl hr hn.le hi)
  exact pre _ S rfl hf

theorem feasible [Fintype I] (ht : Limited t s B) (hb : Budget s B w X Y L) :
    ∃ c, ∀ i, ¬violation t s i (t.trials i) c := by
  let S : System V I := ⟨univ, t.trials⟩
  have positive := survival ht hb (S := S) (fun _ => Subset.rfl)
  by_contra! hn
  have hz : Z t s S = 0 := by
    apply sum_eq_zero
    intro c _
    obtain ⟨i,hi⟩ := hn c
    have h : ¬accepts t s S c := fun H => H i (mem_univ i) hi
    simp [h,mark]
  exact positive.ne' hz

end
end RegularMajority
