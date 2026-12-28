import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Random colours with repair

Every element of a finite type `I` gets an independent uniform colour.  Every element which has
the colour of one of its neighbours is then recoloured by a new colour.  This file bounds the
number of initial colourings after which a prescribed set `E` is rainbow.  The estimates are
written as weighted sums over all colourings.
-/

namespace LaneMorrisonIsolated

open Finset Function

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]

/-- Averaging over one coordinate. -/
lemma sum_sum_update (F : (I → C) → ℝ) (j : I) :
    ∑ ω : I → C, ∑ c, F (update ω j c) = Fintype.card C * ∑ ω, F ω := by
  have h : ∑ p : (I → C) × C, F (update p.1 j p.2) = ∑ p : (I → C) × C, F p.1 := by
    refine Finset.sum_bij' (fun p _ => (update p.1 j p.2, p.1 j))
      (fun p _ => (update p.1 j p.2, p.1 j)) ?_ ?_ ?_ ?_ ?_ <;> simp
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h, mul_sum]
  simp

/-- Exposing the coordinates of `J` in increasing order: if each factor has conditional mean at
most `θ`, the product has mean at most `θ ^ #J`. -/
lemma sum_prod_le [Nonempty C] (ord : I → ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (g : I → (I → C) → ℝ)
    (J : Finset I) (hg : ∀ j ∈ J, ∀ ω, 0 ≤ g j ω)
    (hdep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ord i ≤ ord j → ∀ ω c, g i (update ω j c) = g i ω)
    (hsum : ∀ j ∈ J, ∀ ω, ∑ c, g j (update ω j c) ≤ θ * Fintype.card C) :
    ∑ ω, ∏ j ∈ J, g j ω ≤ θ ^ #J * Fintype.card (I → C) := by
  induction J using Finset.induction_on_max_value ord with
  | empty => simp
  | insert a s ha hmax ih =>
    have ih' := ih (fun j hj => hg j (mem_insert_of_mem hj))
      (fun i hi j hj => hdep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (fun j hj => hsum j (mem_insert_of_mem hj))
    have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
    have h1 := sum_sum_update (fun ω => ∏ j ∈ insert a s, g j ω) a
    have h2 : ∑ ω : I → C, ∑ c, ∏ j ∈ insert a s, g j (update ω a c) ≤
        ∑ ω : I → C, θ * Fintype.card C * ∏ j ∈ s, g j ω := by
      refine sum_le_sum fun ω _ => ?_
      have : ∀ c, ∏ j ∈ insert a s, g j (update ω a c) =
          g a (update ω a c) * ∏ j ∈ s, g j ω := by
        intro c
        rw [prod_insert ha]
        congr 1
        refine prod_congr rfl fun i hi => ?_
        exact hdep i (mem_insert_of_mem hi) a (mem_insert_self _ _)
          (fun h => ha (h ▸ hi)) (hmax i hi) ω c
      simp only [this]
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hsum a (mem_insert_self _ _) ω)
        (prod_nonneg fun j hj => hg j (mem_insert_of_mem hj) ω)
    rw [h1, ← mul_sum] at h2
    have h3 : ∑ ω : I → C, ∏ j ∈ insert a s, g j ω ≤ θ * ∑ ω : I → C, ∏ j ∈ s, g j ω := by
      refine le_of_mul_le_mul_left ?_ hC
      linarith
    rw [card_insert_of_notMem ha, pow_succ']
    nlinarith

section Duplicates

variable [DecidableEq C] (ord : I → ℕ) (ω : I → C)

/-- The colour of `e` already occurs at an earlier element of `S`. -/
def Seen (S : Finset I) (e : I) : Prop := ∃ i ∈ S, ord i < ord e ∧ ω i = ω e

instance (S : Finset I) (e : I) : Decidable (Seen ord ω S e) := by
  unfold Seen; infer_instance

variable {ord}

omit [Fintype I] [Fintype C] in
/-- First occurrences of repeated colours are no more frequent than later occurrences. -/
lemma card_first_le (hord : Injective ord) (S : Finset I) :
    #{e ∈ S | ¬ Seen ord ω S e ∧ ∃ i ∈ S, i ≠ e ∧ ω i = ω e} ≤ #{e ∈ S | Seen ord ω S e} := by
  classical
  have h : ∀ e ∈ ({e ∈ S | ¬ Seen ord ω S e ∧ ∃ i ∈ S, i ≠ e ∧ ω i = ω e} : Finset I),
      ∃ i ∈ S, i ≠ e ∧ ω i = ω e := fun e he => (mem_filter.1 he).2.2
  choose! f hf using h
  refine card_le_card_of_injOn f ?_ ?_
  · intro e he
    obtain ⟨h1, h2, h3⟩ := hf e he
    rw [mem_coe, mem_filter] at he
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨h1, e, he.1, ?_, h3.symm⟩
    refine lt_of_le_of_ne (not_lt.1 fun h => he.2.1 ⟨f e, h1, h, h3⟩) ?_
    exact fun h => h2 (hord h.symm)
  · intro e he e' he' hee
    have h3 := (hf e he).2.2
    have h3' := (hf e' he').2.2
    rw [mem_coe, mem_filter] at he he'
    have hc : ω e = ω e' := by rw [← h3, ← h3', hee]
    by_contra hne
    rcases lt_or_gt_of_ne (hord.ne hne) with h | h
    · exact he'.2.1 ⟨e, he.1, h, hc⟩
    · exact he.2.1 ⟨e', he'.1, h, hc.symm⟩

end Duplicates

section Event

variable [DecidableEq C] (nb : I → Finset I) (E A T : Finset I)

/-- After the repair, no two elements of `E` have kept the same initial colour. -/
def StaysRainbow (ω : I → C) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ω e = ω f →
    (∃ i ∈ nb e, ω i = ω e) ∨ ∃ i ∈ nb f, ω i = ω f

instance (ω : I → C) : Decidable (StaysRainbow nb E ω) := by
  unfold StaysRainbow; infer_instance

/-- The elements of `A` that can be paired with `e`: the colour is unique in `A` and does not
occur on the neighbours of `e` or `f` outside `E`. -/
def partners (e : I) (ω : I → C) : Finset I :=
  {f ∈ A | (∀ i ∈ A, i ≠ f → ω i ≠ ω f) ∧ (∀ i ∈ nb f \ E, ω i ≠ ω f) ∧
    (∀ i ∈ nb e \ E, ω i ≠ ω f) ∧ f ∉ nb e}

/-- An unusable choice for `f`, when the coordinates of `A` are exposed in order. -/
def Fails (ord : I → ℕ) (e f : I) (ω : I → C) : Prop :=
  (∃ i ∈ nb f \ E, ω i = ω f) ∨ (∃ i ∈ nb e \ E, ω i = ω f) ∨ Seen ord ω A f

instance (ord : I → ℕ) (e f : I) (ω : I → C) : Decidable (Fails nb E A ord e f ω) := by
  unfold Fails; infer_instance

variable {nb E A T}

omit [Fintype C] in
lemma card_partners {ord : I → ℕ} (hord : Injective ord) (e : I) (ω : I → C) {d : ℕ}
    (hd : #(nb e ∩ A) ≤ d) :
    #A ≤ #(partners nb E A e ω) + 2 * #{f ∈ A | Fails nb E A ord e f ω} + d := by
  have hsub : A ⊆ partners nb E A e ω ∪ ({f ∈ A | Fails nb E A ord e f ω} ∪
      ({f ∈ A | ¬ Seen ord ω A f ∧ ∃ i ∈ A, i ≠ f ∧ ω i = ω f} ∪ (nb e ∩ A))) := by
    intro f hf
    simp only [mem_union, partners, mem_filter, mem_inter, hf, true_and, and_true]
    by_cases h1 : Fails nb E A ord e f ω
    · exact Or.inr (Or.inl h1)
    by_cases h2 : f ∈ nb e
    · exact Or.inr (Or.inr (Or.inr h2))
    by_cases h3 : ∃ i ∈ A, i ≠ f ∧ ω i = ω f
    · exact Or.inr (Or.inr (Or.inl ⟨fun h => h1 (Or.inr (Or.inr h)), h3⟩))
    refine Or.inl ⟨fun i hi hne hc => h3 ⟨i, hi, hne, hc⟩, fun i hi hc => h1 (Or.inl ⟨i, hi, hc⟩),
      fun i hi hc => h1 (Or.inr (Or.inl ⟨i, hi, hc⟩)), h2⟩
  have h1 := card_first_le ω hord A
  have h2 : #{f ∈ A | Seen ord ω A f} ≤ #{f ∈ A | Fails nb E A ord e f ω} :=
    card_le_card fun f hf => by
      rw [mem_filter] at hf ⊢
      exact ⟨hf.1, Or.inr (Or.inr hf.2)⟩
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  have h4 := card_union_le {f ∈ A | Fails nb E A ord e f ω}
    ({f ∈ A | ¬ Seen ord ω A f ∧ ∃ i ∈ A, i ≠ f ∧ ω i = ω f} ∪ (nb e ∩ A))
  have h5 := card_union_le {f ∈ A | ¬ Seen ord ω A f ∧ ∃ i ∈ A, i ≠ f ∧ ω i = ω f} (nb e ∩ A)
  omega

/-- Many failures are unlikely. -/
lemma card_many_fails [Nonempty C] {ord : I → ℕ} (hord : Injective ord) (hAE : A ⊆ E)
    {d m : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (hd : ∀ e, #(nb e) ≤ d)
    (hC : Q * (2 * d + #A) ≤ Fintype.card C) (e : I) :
    (#{ω : I → C | m ≤ #{f ∈ A | Fails nb E A ord e f ω}} : ℝ) * Q ^ m ≤
      2 ^ #A * Fintype.card (I → C) := by
  have key := sum_prod_le (C := C) ord (θ := 2) (by norm_num)
    (fun f ω => if Fails nb E A ord e f ω then Q else 1) A
    (fun f _ ω => by split_ifs <;> linarith) ?_ ?_
  · refine le_trans ?_ key
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun ω : I → C =>
      ∏ f ∈ A, if Fails nb E A ord e f ω then Q else 1) _ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ =>
        prod_nonneg fun f _ => by split_ifs <;> linarith)
    intro ω hω
    rw [mem_filter] at hω
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    exact pow_le_pow_right₀ hQ hω.2
  · intro i hi j hj hij hle ω c
    have hlt : ord i < ord j := lt_of_le_of_ne hle (hord.ne hij)
    have : Fails nb E A ord e i (update ω j c) ↔ Fails nb E A ord e i ω := by
      have hout : ∀ x ∈ E, ∀ S : Finset I, ∀ y ∈ S \ E, y ≠ x := fun x hx S y hy h =>
        (mem_sdiff.1 hy).2 (h ▸ hx)
      unfold Fails Seen
      rw [update_of_ne hij]
      refine or_congr (exists_congr fun y => and_congr_right fun hy => ?_)
        (or_congr (exists_congr fun y => and_congr_right fun hy => ?_)
        (exists_congr fun y => and_congr_right fun hy => and_congr_right fun hy' => ?_))
      · rw [update_of_ne (hout j (hAE hj) _ y hy)]
      · rw [update_of_ne (hout j (hAE hj) _ y hy)]
      · rw [update_of_ne (fun h => by subst h; omega)]
    simp only [this]
  · intro j hj ω
    let bad : Finset C := (nb j).image ω ∪ ((nb e).image ω ∪ A.image ω)
    have hbad : ((#bad : ℕ) : ℝ) ≤ 2 * d + #A := by
      have h1 : #bad ≤ 2 * d + #A := by
        have a1 := card_union_le ((nb j).image ω) ((nb e).image ω ∪ A.image ω)
        have a2 := card_union_le ((nb e).image ω) (A.image ω)
        have a3 := (card_image_le (s := nb j) (f := ω)).trans (hd j)
        have a4 := (card_image_le (s := nb e) (f := ω)).trans (hd e)
        have a5 := card_image_le (s := A) (f := ω)
        change #((nb j).image ω ∪ ((nb e).image ω ∪ A.image ω)) ≤ _
        omega
      exact_mod_cast h1
    have hle : ∀ c, (if Fails nb E A ord e j (update ω j c) then Q else 1) ≤
        1 + if c ∈ bad then Q else 0 := by
      intro c
      have : Fails nb E A ord e j (update ω j c) → c ∈ bad := by
        have hne : ∀ S : Finset I, ∀ y ∈ S \ E, y ≠ j := fun S y hy h =>
          (mem_sdiff.1 hy).2 (h ▸ hAE hj)
        rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩ | ⟨y, hy, h', h⟩)
        · rw [update_of_ne (hne _ y hy), update_self] at h
          exact mem_union_left _ (mem_image.2 ⟨y, (mem_sdiff.1 hy).1, h⟩)
        · rw [update_of_ne (hne _ y hy), update_self] at h
          exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨y, (mem_sdiff.1 hy).1, h⟩))
        · rw [update_of_ne (fun e => by subst e; omega), update_self] at h
          exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨y, hy, h⟩))
      split_ifs <;> first | linarith | exact absurd (this ‹_›) ‹_›
    refine (sum_le_sum fun c _ => hle c).trans ?_
    rw [sum_add_distrib, sum_ite_mem, univ_inter]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    nlinarith

/-- With many partners for each element of `T`, survival of the rainbow property is unlikely. -/
lemma card_rainbow_of_partners [Nonempty C] {ord : I → ℕ} (hord : Injective ord)
    (hAE : A ⊆ E) (hTE : T ⊆ E) (hE : E ⊆ A ∪ T) (hAT : Disjoint A T)
    (hsymm : ∀ e f, f ∈ nb e → e ∈ nb f) (hirr : ∀ e, e ∉ nb e) {L : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : (Fintype.card C : ℝ) - L / 2 + 3 / 2 * #T ≤ θ * Fintype.card C) :
    (#{ω : I → C | StaysRainbow nb E ω ∧ ∀ e ∈ T, L ≤ #(partners nb E A e ω)} : ℝ) ≤
      θ ^ #T * Fintype.card (I → C) := by
  let hit : I → (I → C) → Prop := fun e ω => ω e ∈ (partners nb E A e ω).image ω
  let g : I → (I → C) → ℝ := fun e ω =>
    if L ≤ #(partners nb E A e ω) then
      (if Seen ord ω T e then 2 else if hit e ω then 1 / 2 else 1) else 0
  have hg0 : ∀ e ω, 0 ≤ g e ω := by
    intro e ω; simp only [g]; split_ifs <;> norm_num
  -- changing a coordinate in `T` does not change the partners
  have hpart : ∀ j ∈ T, ∀ (e : I) (ω : I → C) (c : C), partners nb E A e (update ω j c) = partners nb E A e ω := by
    intro j hj e ω c
    have hA : ∀ y ∈ A, y ≠ j := fun y hy h => disjoint_left.1 hAT hy (h ▸ hj)
    have hout : ∀ S : Finset I, ∀ y ∈ S \ E, y ≠ j := fun S y hy h =>
      (mem_sdiff.1 hy).2 (h ▸ hTE hj)
    unfold partners
    refine filter_congr fun f hf => ?_
    rw [update_of_ne (hA f hf)]
    refine and_congr (forall₂_congr fun y hy => ?_) (and_congr (forall₂_congr fun y hy => ?_)
      (and_congr (forall₂_congr fun y hy => ?_) Iff.rfl))
    · rw [update_of_ne (hA y hy)]
    · rw [update_of_ne (hout _ y hy)]
    · rw [update_of_ne (hout _ y hy)]
  have himg : ∀ j ∈ T, ∀ (e : I) (ω : I → C) (c : C), (partners nb E A e ω).image (update ω j c) =
      (partners nb E A e ω).image ω := by
    intro j hj e ω c
    refine image_congr fun y hy => ?_
    exact update_of_ne (fun h => disjoint_left.1 hAT (mem_filter.1 hy).1
      (by rw [h]; exact hj)) _ _
  have key := sum_prod_le (C := C) ord hθ0 g T (fun e _ ω => hg0 e ω) ?_ ?_
  · refine le_trans ?_ key
    rw [← nsmul_one]
    refine (card_nsmul_le_sum _ (fun ω : I → C => ∏ e ∈ T, g e ω) _ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => prod_nonneg fun f _ => hg0 _ _)
    intro ω hω
    obtain ⟨-, hR, hL⟩ := mem_filter.1 hω
    have hdup : ∀ e ∈ T, hit e ω → ∃ i ∈ T, i ≠ e ∧ ω i = ω e := by
      intro e he hh
      by_contra hno
      push Not at hno
      obtain ⟨f, hf, hfe⟩ := mem_image.1 hh
      obtain ⟨hfA, h1, h2, h3, h4⟩ := mem_filter.1 hf
      have hne : e ≠ f := fun h => disjoint_left.1 hAT hfA (h ▸ he)
      rcases hR e (hTE he) f (hAE hfA) hne hfe.symm with ⟨i, hi, hc⟩ | ⟨i, hi, hc⟩
      · by_cases hiE : i ∈ E
        · rcases mem_union.1 (hE hiE) with hA | hT
          · by_cases hif : i = f
            · exact h4 (hif ▸ hi)
            · exact h1 i hA hif (hc.trans hfe.symm)
          · by_cases hie : i = e
            · exact hirr e (hie ▸ hi)
            · exact hno i hT hie hc
        · exact h3 i (mem_sdiff.2 ⟨hi, hiE⟩) (hc.trans hfe.symm)
      · by_cases hiE : i ∈ E
        · rcases mem_union.1 (hE hiE) with hA | hT
          · by_cases hif : i = f
            · exact hirr f (hif ▸ hi)
            · exact h1 i hA hif hc
          · by_cases hie : i = e
            · exact h4 (hsymm _ _ (hie ▸ hi))
            · exact hno i hT hie (hc.trans hfe)
        · exact h2 i (mem_sdiff.2 ⟨hi, hiE⟩) hc
    have hp : ∏ e ∈ T, g e ω = ∏ e ∈ T, (if Seen ord ω T e then (2 : ℝ) else 1) *
        (if ¬ Seen ord ω T e ∧ hit e ω then 1 / 2 else 1) := by
      refine prod_congr rfl fun e he => ?_
      simp only [g, hL e he, ite_true]
      split_ifs <;> simp_all
    rw [hp, prod_mul_distrib, prod_ite, prod_ite]
    simp only [prod_const, one_pow, mul_one]
    have hcard : #{e ∈ T | ¬ Seen ord ω T e ∧ hit e ω} ≤ #{e ∈ T | Seen ord ω T e} := by
      refine le_trans (card_le_card fun e he => ?_) (card_first_le ω hord T)
      rw [mem_filter] at he ⊢
      exact ⟨he.1, he.2.1, hdup e he.1 he.2.2⟩
    have h2 : (2 : ℝ) ^ #{e ∈ T | ¬ Seen ord ω T e ∧ hit e ω} ≤
        2 ^ #{e ∈ T | Seen ord ω T e} := pow_le_pow_right₀ (by norm_num) hcard
    rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact h2
  · intro i hi j hj hij hle ω c
    have hlt : ord i < ord j := lt_of_le_of_ne hle (hord.ne hij)
    have h1 : Seen ord (update ω j c) T i ↔ Seen ord ω T i := by
      unfold Seen
      rw [update_of_ne hij]
      refine exists_congr fun y => and_congr_right fun hy => and_congr_right fun hy' => ?_
      rw [update_of_ne (fun h => by subst h; omega)]
    simp only [g, hit, h1, himg j hj, hpart j hj, update_of_ne hij]
  · intro j hj ω
    by_cases hL : L ≤ #(partners nb E A j ω)
    swap
    · simp only [g, hpart j hj, hL, ite_false, sum_const_zero]
      positivity
    have hle : ∀ c, g j (update ω j c) ≤ 1 - (if c ∈ (partners nb E A j ω).image ω then 1 / 2
        else 0) + if c ∈ T.image ω then 3 / 2 else 0 := by
      intro c
      have hs : Seen ord (update ω j c) T j → c ∈ T.image ω := by
        rintro ⟨y, hy, h', h⟩
        rw [update_of_ne (fun e => by subst e; omega), update_self] at h
        exact mem_image.2 ⟨y, hy, h⟩
      simp only [g, hit, himg j hj, hpart j hj, hL, ite_true, update_self]
      split_ifs <;> first | (norm_num; done) | exact absurd (hs ‹_›) ‹_›
    refine (sum_le_sum fun c _ => hle c).trans ?_
    rw [sum_add_distrib, sum_sub_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h1 : #((partners nb E A j ω).image ω) = #(partners nb E A j ω) := by
      refine card_image_of_injOn fun a ha b hb hab => ?_
      by_contra hne
      exact (mem_filter.1 hb).2.1 a (mem_filter.1 ha).1 hne hab
    have h2 : (#(T.image ω) : ℝ) ≤ #T := by exact_mod_cast card_image_le
    have h3 : (L : ℝ) ≤ #((partners nb E A j ω).image ω) := by rw [h1]; exact_mod_cast hL
    linarith

/-- The probability that `E` stays rainbow, for a partition of `E` into `A` and `T`. -/
theorem card_staysRainbow_le [Nonempty C] {ord : I → ℕ} (hord : Injective ord)
    (hAE : A ⊆ E) (hTE : T ⊆ E) (hE : E ⊆ A ∪ T) (hAT : Disjoint A T)
    (hsymm : ∀ e f, f ∈ nb e → e ∈ nb f) (hirr : ∀ e, e ∉ nb e) {L d d' m : ℕ} {θ Q : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : (Fintype.card C : ℝ) - L / 2 + 3 / 2 * #T ≤ θ * Fintype.card C)
    (hQ : 1 ≤ Q) (hd : ∀ e, #(nb e) ≤ d) (hd' : ∀ e ∈ T, #(nb e ∩ A) ≤ d')
    (hC : Q * (2 * d + #A) ≤ Fintype.card C) (hL : L + 2 * m + d' ≤ #A) :
    (#{ω : I → C | StaysRainbow nb E ω} : ℝ) ≤
      (#T * (2 ^ #A / Q ^ m) + θ ^ #T) * Fintype.card (I → C) := by
  have hsub : ({ω : I → C | StaysRainbow nb E ω} : Finset _) ⊆
      (T.biUnion fun e => univ.filter fun ω : I → C => m ≤ #{f ∈ A | Fails nb E A ord e f ω}) ∪
      univ.filter fun ω : I → C =>
        StaysRainbow nb E ω ∧ ∀ e ∈ T, L ≤ #(partners nb E A e ω) := by
    intro ω hω
    rw [mem_filter] at hω
    by_cases h : ∃ e ∈ T, m ≤ #{f ∈ A | Fails nb E A ord e f ω}
    · obtain ⟨e, he, h⟩ := h
      exact mem_union_left _ (mem_biUnion.2 ⟨e, he, by simpa using h⟩)
    · push Not at h
      refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, hω.2, fun e he => ?_⟩)
      have := card_partners (nb := nb) (E := E) hord e ω (hd' e he)
      have := h e he
      omega
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_biUnion_le _))
  have h2 : (#{ω : I → C | StaysRainbow nb E ω} : ℝ) ≤
      ∑ e ∈ T, (#{ω : I → C | m ≤ #{f ∈ A | Fails nb E A ord e f ω}} : ℝ) +
      #{ω : I → C | StaysRainbow nb E ω ∧ ∀ e ∈ T, L ≤ #(partners nb E A e ω)} := by
    exact_mod_cast h1
  have h3 : ∑ e ∈ T, (#{ω : I → C | m ≤ #{f ∈ A | Fails nb E A ord e f ω}} : ℝ) ≤
      ∑ _e ∈ T, 2 ^ #A / Q ^ m * Fintype.card (I → C) := by
    refine sum_le_sum fun e _ => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact card_many_fails hord hAE hQ hd hC e
  rw [sum_const, nsmul_eq_mul] at h3
  have h4 := card_rainbow_of_partners (C := C) hord hAE hTE hE hAT hsymm hirr hθ0 hθ
  linarith

end Event

end LaneMorrisonIsolated
