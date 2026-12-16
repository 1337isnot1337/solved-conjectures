module

public import Conjectures.MajorityRegular.Flux

/-!
# Averaging the rates and closing the induction at degree 83
-/

@[expose] public section

namespace RegularMajority.Smooth
noncomputable section
open Finset
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I} {n : ℕ}

section Crossing
variable {T D U : Finset V} {s d : ℕ} {g : ℕ → ℝ} {H : ℝ}

omit [Fintype V] in
lemma combine_rates [Fintype I] (ht : Setup t) (b : Draw V) (hm' : T.card ≤ 82)
    (f : Finset V → ℝ) {M : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M)
    (usual : ∀ D ∈ T.powersetCard 18,
      f D ≤ (1 + ((T.card-18 : ℕ) : ℝ) * H * (L-1)) * M)
    (better : ∀ D ∈ T.powersetCard 18,
      f D ≤ (1 + ((T.card-18 : ℕ) : ℝ) * H * goodInc + H * fee * extra t T b D) * M) :
    ∑ D ∈ T.powersetCard 18, f D ≤ ((T.powersetCard 18).card : ℝ) *
      ((1 + ((T.card-18 : ℕ) : ℝ) * H * slope T.card) * M) := by
  by_cases hm : 75 ≤ T.card
  · have count := mul_le_mul_of_nonneg_left (count_extra ht b hm hm') (mul_nonneg hH feenn)
    refine (sum_le_sum better).trans ?_
    rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_assoc _ _ M]
    apply mul_le_mul_of_nonneg_right _ hM
    have hn : 0 ≤ ((T.powersetCard 18).card : ℝ) * ((T.card-18 : ℕ) : ℝ) * H := by positivity
    simp only [slope,inc,ite_eq_left hm,Nat.cast_ofNat,goodInc,fee] at count ⊢
    linarith only [count,hn]
  · have eq : slope T.card = L-1 := by norm_num [slope,inc,hm,L]
    rw [eq,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum usual

lemma usual_rate (ht : Setup t) (ih : Earlier t 41 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (A : Finset V) (b : Draw V)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) :
    ∑ c, rate A.card g (hits A b c) * mark (accepts t 41 S c) ≤
      (1 + A.card * H * (L-1)) * Z t 41 S := by
  apply rate_cost A b hg (accepts t 41 S) L
  intro v _
  obtain ⟨R,ha,hz⟩ := align_sites ht.toLimited account ih hf hn b (∅ ∪ {v})
  refine ⟨accepts t 41 R,by simpa [Z] using hz,?_,?_⟩
  · intro c h
    exact accepts_after ha h (by simp [fixedAt]) (fun _ _ => rfl) (fun _ _ _ => rfl)
  · intro c h
    apply accepts_after ha h (by simp [fixedAt])
    · intro x hx
      have e : x ∉ ({v} : Finset V) := fun hm => hx (mem_union_right _ hm)
      simp [splice,e]
    · intro x hx he
      simp [splice,hx] at he

theorem marked_pivot [Fintype I] (ht : Setup t) (ih : Earlier t 41 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n)
    (b : Draw V) (hm : 41 ≤ T.card) (hm' : T.card ≤ 82)
    (hu : Disjoint U T) (hu' : U.card = 2)
    (p : Shift (T.card-18) 23 g H) (henv : Envelope g H) :
    9 * levelCount T.card 41 *
      mass (fun c => hits T b c = 41 ∧ fixedAt b U c ∧ accepts t 41 S c) ≤
      layer T.card 41 *
        (((1 + ((T.card-18 : ℕ) : ℝ) * H * slope T.card) * L^20) * Z t 41 S) := by
  choose R ha hz using fun D : Finset V =>
    align_sites ht.toLimited account ih hf hn b (U ∪ D)
  have hfr (D) : Fits t (R D) := fun i => ((ha D).active i).trans (hf i)
  have hnr (D) : (R D).keys.card ≤ n := (card_le_card (ha D).keys).trans hn
  have hH := (p.bounds 0).1.trans (p.bounds 0).2
  have hL := zero_le_one.trans Lge
  have bound (D : Finset V) (hd : D ∈ T.powersetCard 18) :
      Z t 41 (R D) ≤ L^20 * Z t 41 S := by
    obtain ⟨_,hcard⟩ := mem_powersetCard.mp hd
    refine (hz D).trans (mul_le_mul_of_nonneg_right ?_ (Znn _ _))
    exact pow_le_pow_right₀ Lge ((card_union_le U D).trans (by omega))
  rw [show (9:ℝ) = 3^U.card by norm_num [hu'],mul_assoc _ (L^20)]
  apply averaged_crossing b hu (by omega : 18 ≤ T.card) (by decide : 18 ≤ 41)
    p (accepts t 41 S) (fun D => accepts t 41 (R D))
  · apply combine_rates ht b hm' _ hH (mul_nonneg (pow_nonneg hL _) (Znn _ _))
    · intro D hd
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hd
      refine (usual_rate ht ih (hfr D) (hnr D) (T \ D) b p.bounds).trans ?_
      rw [card_sdiff_of_subset hsub,hcard]
      have := sub_nonneg.mpr Lge
      exact mul_le_mul_of_nonneg_left (bound D hd) (by positivity)
    · intro D hd
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hd
      refine (refined_rate ht ih (hfr D) (hnr D) b (room_after ht hf (ha D) hd) p.bounds henv).trans ?_
      rw [card_sdiff_of_subset hsub,hcard]
      have hn : 0 ≤ extra t T b D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mark_nn _
      have := feenn
      have := goodnn
      exact mul_le_mul_of_nonneg_left (bound D hd) (by positivity)
  · intro D _ _ _ hc hf' ho he
    exact accepts_after (ha D) hc hf' ho he

end Crossing

/-! ## Closing the induction with the improved row bounds -/

theorem controlled [Fintype I] (ht : Setup t)
    (hf : Fits t S) : Controlled t 41 weight S := by
  suffices aux : ∀ n : ℕ, ∀ R : System V I, R.keys.card = n → Fits t R → Controlled t 41 weight R from
    aux S.keys.card S rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hn hr
    have earlier : Earlier t 41 weight n := fun A ha hl => ih _ hl A rfl ha
    intro i _ T hT u hu hn'
    by_cases hh : 41 ≤ T.card
    · have hc : T.card ≤ 82 := by
        have bound := (card_le_card (insert_subset hu hT)).trans (ht.width i)
        rw [card_insert_of_notMem hn'] at bound
        omega
      obtain ⟨pos,p,henv,coeff⟩ := row_bound hh hc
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
      have a := marked_pivot ht earlier hr hn.le (t.word i) hh hc hdis hcard p henv
      rw [← mul_assoc _ _ (Z t 41 R)] at a
      apply le_of_mul_le_mul_left _ (show 0 < 9 * levelCount T.card 41 by positivity)
      simp only [pivot,and_assoc]
      rw [← mul_assoc _ (weight T.card)]
      exact a.trans (mul_le_mul_of_nonneg_right coeff (mass_nn _))
    · have hz : mass (fun c => pivot t 41 i T u c ∧ accepts t 41 R c) = 0 := by
        apply sum_eq_zero
        intro c _
        have he : ¬pivot t 41 i T u c := by
          intro H
          exact hh (H.1 ▸ card_filter_le _ _)
        simp [he,mark]
      rw [hz]
      exact mul_nonneg (account.nn _) (mass_nn _)

theorem survival [Fintype I] (ht : Setup t)
    (hf : Fits t S) : 0 < Z t 41 S := by
  have pre : ∀ n : ℕ, ∀ R : System V I, R.keys.card = n → Fits t R → 0 < Z t 41 R := by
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
      have hctrl : Earlier t 41 weight n := fun _ h _ => controlled ht h
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr account.small) before)
        (normalized_drop ht.toLimited account hctrl hr hn.le hi)
  exact pre _ S rfl hf

theorem feasible [Fintype I] (ht : Setup t) :
    ∃ c, ∀ i, ¬violation t 41 i (t.trials i) c := by
  let S : System V I := ⟨univ, t.trials⟩
  have positive := survival ht (S := S) (fun _ => Subset.rfl)
  by_contra! hn
  have hz : Z t 41 S = 0 := by
    apply sum_eq_zero
    intro c _
    obtain ⟨i,hi⟩ := hn c
    have h : ¬accepts t 41 S c := fun H => H i (mem_univ i) hi
    simp [h,mark]
  exact positive.ne' hz

end
end RegularMajority.Smooth
