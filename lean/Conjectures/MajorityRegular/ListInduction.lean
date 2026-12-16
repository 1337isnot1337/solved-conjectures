module

public import Conjectures.MajorityRegular.ListFlux

/-!
# Pivotal induction for the two list windows
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset

noncomputable section
open scoped Classical

variable {θ : Window} {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I}
  {n : ℕ} {U T : Finset V} {i : I}

section Induction

variable {s B : ℕ} {w : ℕ → ℝ} {x y l : ℝ}

lemma usual_rate {g : ℕ → ℝ} {H : ℝ} (ht : Limited t s B)
    (hb : Account s B w x y l) (ih : Earlier t s w n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (A : Finset V) (b : Draw V)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ H) :
    ∑ c, rate A.card g (hits A b c) * mark (accepts t s S c) ≤
      (1 + A.card * H * (l-1)) * Z t s S := by
  apply rate_cost A b hg (accepts t s S) l
  intro v _
  obtain ⟨R,ha,hz⟩ := align_sites ht hb ih hf hn b (∅ ∪ {v})
  refine ⟨accepts t s R,by simpa [Z] using hz,?_,?_⟩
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
    (ht : Limited t s B)
    (hb : Account s B w x y l) (ih : Earlier t s w n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (b : Draw V)
    (hu : Disjoint U T) (hu' : U.card = 2)
    (hd : d ≤ T.card) (hs : d ≤ s)
    (hpos : 0 < levelCount T.card s) (p : Shift (T.card-d) (s-d) f H)
    (hr : 0 ≤ R)
    (cost : ∀ D ∈ T.powersetCard d, ∀ A, Fits t A → A.keys.card ≤ n →
      ∑ c, rate (T \ D).card f (hits (T \ D) b c) * mark (accepts t s A c) ≤
        R * Z t s A)
    (coeff : (layer T.card s : ℝ) * (R * l^(2+d)) ≤
      9 * levelCount T.card s * w T.card) :
    mass (fun c => hits T b c = s ∧ fixedAt b U c ∧ accepts t s S c) ≤
      w T.card * Z t s S := by
  choose A ha hz using fun D : Finset V =>
    align_sites ht hb ih hf hn b (U ∪ D)
  apply le_of_mul_le_mul_left _ (show 0 < 9 * levelCount T.card s by positivity)
  rw [← mul_assoc _ (w T.card)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right coeff (mass_nn _))
  rw [show (9:ℝ) = 3^U.card by norm_num [hu'],mul_assoc _ _ (Z t s S)]
  apply weighted_crossing b hu hd hs p (accepts t s S) (fun D => accepts t s (A D))
  · intro D hD
    refine (cost D hD _ (fun i => ((ha D).active i).trans (hf i))
      ((card_le_card (ha D).keys).trans hn)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hz D).trans ?_) hr
    apply mul_le_mul_of_nonneg_right _ (mass_nn _)
    apply pow_le_pow_right₀ hb.large
    rw [← hu',← (mem_powersetCard.mp hD).2]
    exact card_union_le _ _
  · intro D _ _ _ hc hfix ho he
    exact accepts_after (ha D) hc hfix ho he

theorem marked_pivot (ht : Setup θ t) (ih : Earlier t θ.s (weight θ) n)
    (hf : Fits t S) (hn : S.keys.card ≤ n) (hT : T ⊆ t.trials i)
    (hm : θ.s ≤ T.card) (hm' : T.card ≤ 2*θ.s)
    (hu : Disjoint U T) (hu' : U.card = 2) :
    mass (fun c => hits T (t.word i) c = θ.s ∧ fixedAt (t.word i) U c ∧ accepts t θ.s S c) ≤
      weight θ T.card * Z t θ.s S := by
  have bounds := θ.bounds
  by_cases he : 2*θ.s-1 ≤ T.card
  · obtain ⟨pos,p,coeff⟩ := long_row he hm'
    have hl := sub_nonneg.mpr Lge
    refine apply_row (d := 0) (R := 1 + cap T.card * (L-1))
      ht.toLimited (account θ) ih hf hn _ hu hu' (Nat.zero_le _) (Nat.zero_le _) pos p
      (by positivity) ?_ coeff
    intro D hd A hf' hn'
    have e : D = ∅ := card_eq_zero.mp (mem_powersetCard.mp hd).2
    rw [e,sdiff_empty]
    exact long_rate ht ih hf' hn' hT he hm'
  · obtain ⟨pos,p,coeff⟩ := short_row hm (lt_of_not_ge he)
    have hp := (p.bounds 0).1.trans (p.bounds 0).2
    have hl := sub_nonneg.mpr Lge
    refine apply_row (d := 19) (R := 1 + ((T.card-19 : ℕ) : ℝ) * H (T.card-19) (θ.s-19) * (L-1))
      ht.toLimited (account θ) ih hf hn _ hu hu' (by omega) (by omega) pos p (by positivity) ?_ coeff
    intro D hd A hf' hn'
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hd
    have a := usual_rate ht.toLimited (account θ) ih hf' hn' (T \ D) (t.word i) p.bounds
    rw [card_sdiff_of_subset hsub,hc] at a ⊢
    exact a

/-- A row estimate using only smaller systems suffices for the entire
induction, for any threshold and any account of prices. -/
def PivotRule (t : Tests V I) (s : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃S : System V I⦄ ⦃i : I⦄ ⦃T U : Finset V⦄,
    Earlier t s w n → Fits t S → S.keys.card ≤ n → T ⊆ t.trials i →
    s ≤ T.card → T.card ≤ 2*s → Disjoint U T → U.card = 2 →
    mass (fun c => hits T (t.word i) c = s ∧ fixedAt (t.word i) U c ∧ accepts t s S c) ≤
      w T.card * Z t s S

theorem PivotRule.controlled (step : PivotRule t s w) (ht : Limited t s B)
    (hb : Account s B w x y l)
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
      simpa only [pivot,and_assoc] using step earlier hr hn.le hT hh hc hdis hcard
    · have hz : mass (fun c => pivot t s i T u c ∧ accepts t s R c) = 0 := by
        apply sum_eq_zero
        intro c _
        have he : ¬pivot t s i T u c := by
          intro H
          exact hh (H.1 ▸ card_filter_le _ _)
        simp [he,mark]
      rw [hz]
      exact mul_nonneg (hb.nn _) (mass_nn _)

theorem PivotRule.survival (step : PivotRule t s w) (ht : Limited t s B)
    (hb : Account s B w x y l)
    (hf : Fits t S) : 0 < Z t s S := by
  have pre : ∀ n : ℕ, ∀ R : System V I, R.keys.card = n → Fits t R → 0 < Z t s R := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hn hr
      by_cases he : R.keys = ∅
      · simp [Z,accepts,he,mass,mark]
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
      have smaller := (omitted hi hn.le).1
      have before := ih _ smaller (excise R {i}) rfl hr
      have hctrl : Earlier t s w n := fun _ h _ => step.controlled ht hb h
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hb.small) before)
        (normalized_drop ht hb hctrl hr hn.le hi)
  exact pre _ S rfl hf

theorem PivotRule.feasible [Fintype I] (step : PivotRule t s w) (ht : Limited t s B)
    (hb : Account s B w x y l) :
    ∃ c, ∀ i, ¬violation t s i (t.trials i) c := by
  let S : System V I := ⟨univ, t.trials⟩
  have positive := step.survival ht hb (S := S) (fun _ => Subset.rfl)
  by_contra! hn
  have hz : Z t s S = 0 := by
    apply sum_eq_zero
    intro c _
    obtain ⟨i,hi⟩ := hn c
    have h : ¬accepts t s S c := fun H => H i (mem_univ i) hi
    simp [h,mark]
  exact positive.ne' hz

theorem pivot_rule (ht : Setup θ t) : PivotRule t θ.s (weight θ) := by
  intro n S i T U
  exact marked_pivot ht

theorem controlled (ht : Setup θ t) (hf : Fits t S) : Controlled t θ.s (weight θ) S :=
  (pivot_rule ht).controlled ht.toLimited (account θ) hf

theorem feasible [Fintype I] (ht : Setup θ t) :
    ∃ c, ∀ i, ¬violation t θ.s i (t.trials i) c :=
  (pivot_rule ht).feasible ht.toLimited (account θ)

end Induction

end

end RegularMajority.ListBound
