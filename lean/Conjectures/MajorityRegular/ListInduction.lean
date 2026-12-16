module

public import Conjectures.MajorityRegular.ListFlux

/-!
# The weighted induction for the 81 and 82 list window
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset

noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I}
  {n : ℕ} {U T : Finset V} {i : I}

section Induction

lemma usual_rate {g : ℕ → ℝ} {H : ℝ} (ht : Setup t) (ih : Earlier t 40 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (A : Finset V) (b : Draw V)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) :
    ∑ c, rate A.card g (hits A b c) * mark (accepts t 40 S c) ≤
      (1 + A.card * H * (L-1)) * Z t 40 S := by
  apply rate_cost A b hg (accepts t 40 S) L
  intro v _
  obtain ⟨R,ha,hz⟩ := align_sites ht.toLimited account ih hf hn b (∅ ∪ {v})
  refine ⟨accepts t 40 R,by simpa [Z] using hz,?_,?_⟩
  · intro c h
    exact accepts_after ha h (by simp [fixedAt]) (fun _ _ => rfl) (fun _ _ _ => rfl)
  · intro c h
    apply accepts_after ha h (by simp [fixedAt])
    · intro x hx
      have e : x ∉ ({v} : Finset V) := fun hm => hx (mem_union_right _ hm)
      simp [splice,e]
    · intro x hx he
      simp [splice,hx] at he

/-- Either kind of row can use the same crossing. The number d here
counts marks on the primary test only. -/
lemma apply_row {d : ℕ} {f : ℕ → ℝ} {H R : ℝ}
    (ht : Setup t) (ih : Earlier t 40 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (b : Draw V)
    (hu : Disjoint U T) (hu' : U.card = 2)
    (hd : d ≤ T.card) (hs : d ≤ 40)
    (hpos : 0 < levelCount T.card 40) (p : Shift (T.card-d) (40-d) f H)
    (hr : 0 ≤ R)
    (cost : ∀ D ∈ T.powersetCard d, ∀ A, Fits t A → A.keys.card ≤ n →
      ∑ c, rate (T \ D).card f (hits (T \ D) b c) * mark (accepts t 40 A c) ≤
        R * Z t 40 A)
    (coeff : (layer T.card 40 : ℝ) * (R * L^(2+d)) ≤
      9 * levelCount T.card 40 * weight T.card) :
    mass (fun c => hits T b c = 40 ∧ fixedAt b U c ∧ accepts t 40 S c) ≤
      weight T.card * Z t 40 S := by
  choose A ha hz using fun D : Finset V =>
    align_sites ht.toLimited account ih hf hn b (U ∪ D)
  apply le_of_mul_le_mul_left _ (show 0 < 9 * levelCount T.card 40 by positivity)
  rw [← mul_assoc _ (weight T.card)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right coeff (mass_nn _))
  rw [show (9:ℝ) = 3^U.card by norm_num [hu'],mul_assoc _ _ (Z t 40 S)]
  apply weighted_crossing b hu hd hs p (accepts t 40 S) (fun D => accepts t 40 (A D))
  · intro D hD
    refine (cost D hD _ (fun i => ((ha D).active i).trans (hf i))
      ((card_le_card (ha D).keys).trans hn)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hz D).trans ?_) hr
    apply mul_le_mul_of_nonneg_right _ (mass_nn _)
    apply pow_le_pow_right₀ Lge
    rw [← hu',← (mem_powersetCard.mp hD).2]
    exact card_union_le _ _
  · intro D _ _ _ hc hfix ho he
    exact accepts_after (ha D) hc hfix ho he

theorem marked_pivot (ht : Setup t) (ih : Earlier t 40 weight n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (hm : 40 ≤ T.card) (hm' : T.card ≤ 80)
    (hu : Disjoint U T) (hu' : U.card = 2) :
    mass (fun c => hits T (t.word i) c = 40 ∧ fixedAt (t.word i) U c ∧ accepts t 40 S c) ≤
      weight T.card * Z t 40 S := by
  rcases hm'.eq_or_lt with he|hs
  · have h : Shift (T.card-0) (40-0) g H := by rw [he]; exact last_shift
    refine apply_row (R := 1+overhead) ht ih hf hn _ hu hu' (Nat.zero_le _)
      (Nat.zero_le _) (by rw [he]; exact last_row.1) h
      (by norm_num [overhead,L,X,Y,P,factor]) ?_ (by rw [he]; exact last_row.2)
    intro D hd A hf' hn'
    have e : D = ∅ := card_eq_zero.mp (mem_powersetCard.mp hd).2
    rw [e,sdiff_empty]
    exact last_rate ht ih hf' hn' hT he
  · obtain ⟨pos,p,coeff⟩ := short_row hm hs
    have hp := (p.bounds 0).1.trans (p.bounds 0).2
    have hl := sub_nonneg.mpr Lge
    refine apply_row (d := 17) (R := 1 + ((T.card-17 : ℕ) : ℝ) * peak (T.card-17) * (L-1))
      ht ih hf hn _ hu hu' (by omega) (by decide) pos p (by positivity) ?_ coeff
    intro D hd A hf' hn'
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hd
    have a := usual_rate ht ih hf' hn' (T \ D) (t.word i) p.bounds
    rw [card_sdiff_of_subset hsub,hc] at a ⊢
    exact a

theorem controlled (ht : Setup t)
    (hf : Fits t S) : Controlled t 40 weight S := by
  suffices aux : ∀ n : ℕ, ∀ R : System V I, R.keys.card = n → Fits t R → Controlled t 40 weight R from
    aux S.keys.card S rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hn hr
    have earlier : Earlier t 40 weight n := fun A ha hl => ih _ hl A rfl ha
    intro i _ T hT u hu hn'
    by_cases hh : 40 ≤ T.card
    · have hc : T.card ≤ 80 := by
        have bound := (card_le_card (insert_subset hu hT)).trans (ht.width i)
        rw [card_insert_of_notMem hn'] at bound
        omega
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
      simpa only [pivot,and_assoc] using marked_pivot ht earlier hr hn.le hT hh hc hdis hcard
    · have hz : mass (fun c => pivot t 40 i T u c ∧ accepts t 40 R c) = 0 := by
        apply sum_eq_zero
        intro c _
        have he : ¬pivot t 40 i T u c := by
          intro H
          exact hh (H.1 ▸ card_filter_le _ _)
        simp [he,mark]
      rw [hz]
      exact mul_nonneg (account.nn _) (mass_nn _)

theorem survival (ht : Setup t)
    (hf : Fits t S) : 0 < Z t 40 S := by
  have pre : ∀ n : ℕ, ∀ R : System V I, R.keys.card = n → Fits t R → 0 < Z t 40 R := by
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
      have hctrl : Earlier t 40 weight n := fun _ h _ => controlled ht h
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr account.small) before)
        (normalized_drop ht.toLimited account hctrl hr hn.le hi)
  exact pre _ S rfl hf

theorem feasible [Fintype I] (ht : Setup t) :
    ∃ c, ∀ i, ¬violation t 40 i (t.trials i) c := by
  let S : System V I := ⟨univ, t.trials⟩
  have positive := survival ht (S := S) (fun _ => Subset.rfl)
  by_contra! hn
  have hz : Z t 40 S = 0 := by
    apply sum_eq_zero
    intro c _
    obtain ⟨i,hi⟩ := hn c
    have h : ¬accepts t 40 S c := fun H => H i (mem_univ i) hi
    simp [h,mark]
  exact positive.ne' hz

end Induction

end
end RegularMajority.ListBound
