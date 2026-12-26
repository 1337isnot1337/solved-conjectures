import Conjectures.CillerueloQuasiSidon.StageMarks

/-!
# From a sequence of concrete stages to the goal

A `StageSeq` is a sequence of consecutive `Stage`s (`StageMarks`) with growing widths, a common
volume constant and discarded proportions tending to zero, together with a relation `Crs s`
between marks of stage `s` and of stage `s + 1` on which the sum of the values is injective and
which discards a vanishing proportion of the pairs of an old level in the second half of stage `s`
and a new level of stage `s + 1`.

`goal_of_stageSeq` proves the goal from a `StageSeq`. Everything about pairs inside one stage is
proved; what a construction still has to supply is the sequence of parameters of the stages and,
for the pairs of consecutive stages, the relation `Crs` with its two properties.
-/

open Finset
open scoped Classical

namespace CillerueloQuasiSidon

/-- A sequence of stages with consecutive levels, a common volume constant and injectivity on the
retained pairs of consecutive stages; no asymptotic hypothesis. -/
structure StageChain where
  /-- the stages -/
  St : ℕ → Stage
  /-- a common volume constant -/
  Cv : ℝ
  /-- the retained pairs of an old mark and a new mark -/
  Crs : ∀ s, (St s).Mk → (St (s + 1)).Mk → Prop
  hh : ∀ s, (St (s + 1)).h = (St s).h + (St s).W
  hW : ∀ s, 1 ≤ (St s).W
  hCv : ∀ s, (St s).Cv ≤ Cv
  crs_valid : ∀ s μ ν, Crs s μ ν → (St s).Valid μ ∧ (St (s + 1)).Valid ν
  crs_inj : ∀ s μ ν μ' ν', Crs s μ ν → Crs s μ' ν' →
    (St s).val μ + (St (s + 1)).val ν = (St s).val μ' + (St (s + 1)).val ν' → μ = μ' ∧ ν = ν'

/-- A sequence of stages. See the module docstring. -/
structure StageSeq extends StageChain where
  wide : ∀ J : ℕ, ∃ s₀, ∀ s, s₀ ≤ s → J ≤ (St s).W
  small : ∀ ε : ℝ, 0 < ε → ∃ s₀, ∀ s, s₀ ≤ s → (St s).frac ≤ ε
  crs_bad : ∀ ε : ℝ, 0 < ε → ∃ s₀, ∀ s, s₀ ≤ s → ∀ a b, a < (St s).W → b < (St (s + 1)).W →
    (St s).W ≤ 2 * a →
    (((((St s).marks a ×ˢ (St (s + 1)).marks b).filter fun p => ¬ Crs s p.1 p.2).card : ℝ) ≤
      ε * ((St s).marks a).card * ((St (s + 1)).marks b).card)

namespace StageChain

variable (Q : StageChain)

lemma Cv_pos : 0 < Q.Cv := lt_of_lt_of_le (Q.St 0).hCv (Q.hCv 0)

lemma h_lt (s : ℕ) : (Q.St s).h < (Q.St (s + 1)).h := by
  have := Q.hh s
  have := Q.hW s
  omega

lemma h_strictMono : StrictMono fun s => (Q.St s).h := strictMono_nat_of_lt_succ Q.h_lt

lemma h_ge (s : ℕ) : s + (Q.St 0).h ≤ (Q.St s).h := by
  induction s with
  | zero => simp
  | succ s ih => have := Q.h_lt s; omega

/-- The stage of a level. -/
def stageOf (l : ℕ) : ℕ := Nat.findGreatest (fun s => (Q.St s).h ≤ l) l

lemma stageOf_eq {s l : ℕ} (h1 : (Q.St s).h ≤ l) (h2 : l < (Q.St (s + 1)).h) : Q.stageOf l = s := by
  unfold stageOf
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => h1, fun n hn _ => ?_⟩
  · have := Q.h_ge s; omega
  · have : (Q.St (s + 1)).h ≤ (Q.St n).h := Q.h_strictMono.monotone hn
    omega

lemma stageOf_spec {l : ℕ} (hl : (Q.St 0).h ≤ l) :
    (Q.St (Q.stageOf l)).h ≤ l ∧ l < (Q.St (Q.stageOf l + 1)).h := by
  have hP : (Q.St (Q.stageOf l)).h ≤ l := by
    unfold stageOf
    exact Nat.findGreatest_spec (P := fun s => (Q.St s).h ≤ l) (Nat.zero_le l) hl
  refine ⟨hP, ?_⟩
  by_contra hcon
  push Not at hcon
  have hle : Q.stageOf l + 1 ≤ l := by have := Q.h_ge (Q.stageOf l + 1); omega
  have := Nat.le_findGreatest (P := fun s => (Q.St s).h ≤ l) hle hcon
  unfold stageOf at this
  omega

/-- The raw marks of level `a` of stage `s`. -/
def rawOf (s a : ℕ) : Finset ℕ := ((Q.St s).marks a).image (Q.St s).val

/-- The raw marks of a level. -/
def Y (l : ℕ) : Finset ℕ :=
  if (Q.St 0).h ≤ l then Q.rawOf (Q.stageOf l) (l - (Q.St (Q.stageOf l)).h) else ∅

lemma Y_eq {s a : ℕ} (ha : a < (Q.St s).W) : Q.Y ((Q.St s).h + a) = Q.rawOf s a := by
  have h0 : (Q.St 0).h ≤ (Q.St s).h + a := by have := Q.h_ge s; omega
  have e : Q.stageOf ((Q.St s).h + a) = s :=
    Q.stageOf_eq (Nat.le_add_right _ _) (by have := Q.hh s; omega)
  simp only [Y, h0, ↓reduceIte, e, Nat.add_sub_cancel_left]

/-- A level from the first one on is `h s + a` for a stage `s` and `a < W`. -/
lemma level_split {l : ℕ} (hl : (Q.St 0).h ≤ l) :
    ∃ s a, a < (Q.St s).W ∧ l = (Q.St s).h + a := by
  obtain ⟨h1, h2⟩ := Q.stageOf_spec hl
  have := Q.hh (Q.stageOf l)
  exact ⟨Q.stageOf l, l - (Q.St (Q.stageOf l)).h, by omega, by omega⟩

lemma card_rawOf {s a : ℕ} (ha : a < (Q.St s).W) : (Q.rawOf s a).card = ((Q.St s).marks a).card := by
  refine card_image_of_injOn fun m hm m' hm' e => ?_
  exact (Q.St s).val_inj ⟨a, ha, hm⟩ ⟨a, ha, hm'⟩ e

/-- The upper density constant. -/
noncomputable def top : ℝ := stageDelta * Q.Cv

lemma top_pos : 0 < Q.top := by
  have := Q.Cv_pos
  unfold top stageDelta
  positivity

lemma marks_le {s a : ℕ} (ha : a < (Q.St s).W) :
    (((Q.St s).marks a).card : ℝ) ≤ Q.top * 2 ^ ((Q.St s).h + a) := by
  refine ((Q.St s).card_marks_le ha).trans ?_
  unfold top
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Q.hCv s) Stage.delta_bounds.1)
    (by positivity)

lemma card_Y_le (l : ℕ) : ((Q.Y l).card : ℝ) ≤ Q.top * 2 ^ l := by
  by_cases hl : (Q.St 0).h ≤ l
  · obtain ⟨s, a, ha, rfl⟩ := Q.level_split hl
    rw [Q.Y_eq ha, Q.card_rawOf ha]
    exact Q.marks_le ha
  · simp only [Y, hl, ↓reduceIte, card_empty, Nat.cast_zero]
    have := Q.top_pos
    positivity

lemma two_pow_mul_le {x y l : ℕ} (hx : x ≤ l) (hy : y ≤ l) : (2 : ℝ) ^ x * 2 ^ y ≤ 4 ^ l := by
  rw [show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hx) (pow_le_pow_right₀ (by norm_num) hy)
    (by positivity) (by positivity)

/-- The bound for discarded pairs of marks of two levels, from a relative bound. -/
lemma discard_bound {s t a b l : ℕ} {ε ε' : ℝ} (ha : a < (Q.St s).W) (hb : b < (Q.St t).W)
    (hx : (Q.St s).h + a ≤ l) (hy : (Q.St t).h + b ≤ l) (hε : 0 ≤ ε') (he : ε' * Q.top ^ 2 ≤ ε)
    {c : ℕ} (hc : (c : ℝ) ≤ ε' * ((Q.St s).marks a).card * ((Q.St t).marks b).card) :
    (c : ℝ) ≤ ε * 4 ^ l := by
  have h1 := Q.marks_le ha
  have h2 := Q.marks_le hb
  have ht := Q.top_pos.le
  calc (c : ℝ) ≤ ε' * ((Q.St s).marks a).card * ((Q.St t).marks b).card := hc
    _ ≤ ε' * (Q.top * 2 ^ ((Q.St s).h + a)) * (Q.top * 2 ^ ((Q.St t).h + b)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hε) h2 (by positivity) (by positivity)
    _ = (ε' * Q.top ^ 2) * (2 ^ ((Q.St s).h + a) * 2 ^ ((Q.St t).h + b)) := by ring
    _ ≤ ε * 4 ^ l :=
        mul_le_mul he (two_pow_mul_le hx hy) (by positivity)
          (le_trans (mul_nonneg hε (sq_nonneg _)) he)

/-- The staged construction of a chain of stages. -/
noncomputable def toStageData : StageData where
  h s := (Q.St s).h
  Y := Q.Y
  κ := 1
  c := stageDelta / (12288 * Q.Cv)
  C := Q.top
  InStage s p := ∃ μ ν, (Q.St s).Ret μ ν ∧ p = s((Q.St s).val μ, (Q.St s).val ν)
  Cross s x y := ∃ μ ν, Q.Crs s μ ν ∧ x = (Q.St s).val μ ∧ y = (Q.St (s + 1)).val ν
  hκ := one_pos
  hc := by
    have := Q.Cv_pos
    unfold stageDelta
    positivity
  h_lt := Q.h_lt
  hrange l x hx := by
    by_cases hl : (Q.St 0).h ≤ l
    · obtain ⟨s, a, ha, rfl⟩ := Q.level_split hl
      rw [Q.Y_eq ha] at hx
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
      simpa only [one_mul] using (Q.St s).val_range ha hm
    · simp only [Y, hl, ↓reduceIte, notMem_empty] at hx
  low l hl := by
    have : ¬ (Q.St 0).h ≤ l := by omega
    simp only [Y, this, ↓reduceIte]
  card_ge l hl := by
    obtain ⟨s, a, ha, rfl⟩ := Q.level_split hl
    rw [Q.Y_eq ha, Q.card_rawOf ha]
    refine le_trans ?_ ((Q.St s).card_marks_ge ha)
    have h1 := (Q.St s).hCv
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left Stage.delta_bounds.1 (by positivity)
      (mul_le_mul_of_nonneg_left (Q.hCv s) (by norm_num))
  card_le := Q.card_Y_le
  inStage_mem s p := by
    rintro ⟨μ, ν, ⟨a, b, h1, h2, _⟩, rfl⟩ x hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · refine ⟨(Q.St s).h + a, Nat.le_add_right _ _, by have := Q.hh s; have := a.isLt; omega, ?_⟩
      rw [Q.Y_eq a.isLt]
      exact mem_image_of_mem _ h1
    · refine ⟨(Q.St s).h + b, Nat.le_add_right _ _, by have := Q.hh s; have := b.isLt; omega, ?_⟩
      rw [Q.Y_eq b.isLt]
      exact mem_image_of_mem _ h2
  cross_mem s x y := by
    rintro ⟨μ, ν, h, rfl, rfl⟩
    obtain ⟨⟨a, ha, h1⟩, b, hb, h2⟩ := Q.crs_valid s μ ν h
    constructor
    · refine ⟨(Q.St s).h + a, Nat.le_add_right _ _, by have := Q.hh s; omega, ?_⟩
      rw [Q.Y_eq ha]
      exact mem_image_of_mem _ h1
    · refine ⟨(Q.St (s + 1)).h + b, Nat.le_add_right _ _,
        by have : (Q.St (s + 2)).h = _ := Q.hh (s + 1); omega, ?_⟩
      rw [Q.Y_eq hb]
      exact mem_image_of_mem _ h2
  inj_in s p q := by
    rintro ⟨μ, ν, h, rfl⟩ ⟨μ', ν', h', rfl⟩ e
    obtain ⟨rfl, rfl⟩ := (Q.St s).val_sum_inj h h' e
    rfl
  inj_cross s x y x' y' := by
    rintro ⟨μ, ν, h, rfl, rfl⟩ ⟨μ', ν', h', rfl, rfl⟩ e
    obtain ⟨rfl, rfl⟩ := Q.crs_inj s μ ν μ' ν' h h' e
    exact ⟨rfl, rfl⟩

/-- Pairs inside a stage: few are discarded if `frac` is small. -/
lemma bad_in_of {ε : ℝ} (hε : 0 < ε) (s : ℕ) (hfrac : (Q.St s).frac ≤ ε / Q.top ^ 2) :
    ∀ l m, Q.toStageData.h s ≤ m → m ≤ l → l < Q.toStageData.h (s + 1) →
      ((((Q.toStageData.Y l) ×ˢ (Q.toStageData.Y m)).filter fun p : ℕ × ℕ =>
        ¬ Q.toStageData.InStage s s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l := by
    have ht := Q.top_pos
    intro l m hm hml hl
    change (Q.St s).h ≤ m at hm
    change l < (Q.St (s + 1)).h at hl
    change ((((Q.Y l) ×ˢ (Q.Y m)).filter fun p : ℕ × ℕ =>
      ¬ ∃ μ ν, (Q.St s).Ret μ ν ∧ s(p.1, p.2) = s((Q.St s).val μ, (Q.St s).val ν)).card : ℝ) ≤
        ε * 4 ^ l
    obtain ⟨a, rfl⟩ : ∃ a, l = (Q.St s).h + a := ⟨l - (Q.St s).h, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, m = (Q.St s).h + b := ⟨m - (Q.St s).h, by omega⟩
    have ha : a < (Q.St s).W := by have := Q.hh s; omega
    have hb : b < (Q.St s).W := by omega
    rw [Q.Y_eq ha, Q.Y_eq hb]
    set bad := ((Q.St s).marks a ×ˢ (Q.St s).marks b).filter fun p =>
      ¬ ((Q.St s).Ret p.1 p.2 ∨ (Q.St s).Ret p.2 p.1) with hbad
    refine Q.discard_bound (s := s) (t := s) (a := a) (b := b) (ε' := ε / Q.top ^ 2) ha hb le_rfl
      hml (by positivity) (le_of_eq (by field_simp)) ?_
    have h1 : (bad.card : ℝ) ≤ ε / Q.top ^ 2 * ((Q.St s).marks a).card *
        ((Q.St s).marks b).card := by
      refine ((Q.St s).card_nonRet_le ⟨a, ha⟩ ⟨b, hb⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    refine le_trans ?_ h1
    refine Nat.cast_le.2 (le_trans (card_le_card ?_) (card_image_le
      (f := fun p => ((Q.St s).val p.1, (Q.St s).val p.2)) (s := bad)))
    rintro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, rawOf, mem_image] at hp
    obtain ⟨⟨⟨μ, hμ, rfl⟩, ν, hν, rfl⟩, hn⟩ := hp
    refine mem_image.2 ⟨(μ, ν), mem_filter.2 ⟨mem_product.2 ⟨hμ, hν⟩, ?_⟩, rfl⟩
    rintro (h | h)
    · exact hn ⟨μ, ν, h, rfl⟩
    · exact hn ⟨ν, μ, h, Sym2.eq_swap⟩

/-- Pairs of consecutive stages: few are discarded if `Crs` misses few pairs. -/
lemma bad_cross_of {ε : ℝ} (hε : 0 < ε) (s : ℕ)
    (hcrs : ∀ a b, a < (Q.St s).W → b < (Q.St (s + 1)).W → (Q.St s).W ≤ 2 * a →
      (((((Q.St s).marks a ×ˢ (Q.St (s + 1)).marks b).filter fun p => ¬ Q.Crs s p.1 p.2).card : ℝ)
        ≤ ε / Q.top ^ 2 * ((Q.St s).marks a).card * ((Q.St (s + 1)).marks b).card)) :
    ∀ m l, Q.toStageData.h s + Q.toStageData.h (s + 1) ≤ 2 * m → m < Q.toStageData.h (s + 1) →
      Q.toStageData.h (s + 1) ≤ l → l < Q.toStageData.h (s + 2) →
      ((((Q.toStageData.Y m) ×ˢ (Q.toStageData.Y l)).filter fun p : ℕ × ℕ =>
        ¬ Q.toStageData.Cross s p.1 p.2).card : ℝ) ≤ ε * 4 ^ l := by
    have ht := Q.top_pos
    intro m l hm hms hl hls
    change (Q.St s).h + (Q.St (s + 1)).h ≤ 2 * m at hm
    change m < (Q.St (s + 1)).h at hms
    change (Q.St (s + 1)).h ≤ l at hl
    change l < (Q.St (s + 2)).h at hls
    change ((((Q.Y m) ×ˢ (Q.Y l)).filter fun p : ℕ × ℕ =>
      ¬ ∃ μ ν, Q.Crs s μ ν ∧ p.1 = (Q.St s).val μ ∧ p.2 = (Q.St (s + 1)).val ν).card : ℝ) ≤
        ε * 4 ^ l
    have e1 := Q.hh s
    have e2 : (Q.St (s + 2)).h = _ := Q.hh (s + 1)
    obtain ⟨a, rfl⟩ : ∃ a, m = (Q.St s).h + a := ⟨m - (Q.St s).h, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, l = (Q.St (s + 1)).h + b := ⟨l - (Q.St (s + 1)).h, by omega⟩
    have ha : a < (Q.St s).W := by omega
    have hb : b < (Q.St (s + 1)).W := by omega
    rw [Q.Y_eq ha, Q.Y_eq hb]
    set bad := ((Q.St s).marks a ×ˢ (Q.St (s + 1)).marks b).filter fun p => ¬ Q.Crs s p.1 p.2
      with hbad
    refine Q.discard_bound (s := s) (t := s + 1) (a := a) (b := b) (ε' := ε / Q.top ^ 2) ha hb
      (by omega) le_rfl (by positivity) (le_of_eq (by field_simp)) ?_
    have h1 := hcrs a b ha hb (by omega)
    refine le_trans ?_ h1
    refine Nat.cast_le.2 (le_trans (card_le_card ?_) (card_image_le
      (f := fun p => ((Q.St s).val p.1, (Q.St (s + 1)).val p.2)) (s := bad)))
    rintro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, rawOf, mem_image] at hp
    obtain ⟨⟨⟨μ, hμ, rfl⟩, ν, hν, rfl⟩, hn⟩ := hp
    refine mem_image.2 ⟨(μ, ν), mem_filter.2 ⟨mem_product.2 ⟨hμ, hν⟩, ?_⟩, rfl⟩
    exact fun h => hn ⟨μ, ν, h, rfl, rfl⟩

end StageChain

namespace StageSeq

/-- The staged family of a sequence of stages. -/
noncomputable def toStageFamily (Q : StageSeq) : StageFamily where
  toStageData := Q.toStageChain.toStageData
  wide J := by
    obtain ⟨s₀, hs⟩ := Q.wide J
    refine ⟨s₀, fun s h => ?_⟩
    have := hs s h
    have := Q.hh s
    change J + (Q.St s).h ≤ (Q.St (s + 1)).h
    omega
  bad_in ε hε := by
    have ht := Q.toStageChain.top_pos
    obtain ⟨s₀, hs⟩ := Q.small (ε / Q.toStageChain.top ^ 2) (by positivity)
    exact ⟨s₀, fun s h => Q.toStageChain.bad_in_of hε s (hs s h)⟩
  bad_cross ε hε := by
    have ht := Q.toStageChain.top_pos
    obtain ⟨s₀, hs⟩ := Q.crs_bad (ε / Q.toStageChain.top ^ 2) (by positivity)
    exact ⟨s₀, fun s h => Q.toStageChain.bad_cross_of hε s (hs s h)⟩

end StageSeq

/-- **The goal from a sequence of concrete stages.** -/
theorem goal_of_stageSeq (Q : StageSeq) : Goal := goal_of_stages Q.toStageFamily

end CillerueloQuasiSidon
