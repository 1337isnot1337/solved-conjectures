import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite entropy calculus in bits

A finite experiment is a law `p : Ω → ℝ` on a finite type and random variables are functions on `Ω`.
`mass p f ω` is the probability that the variable `f` takes the value it has at `ω`, and
`H p f` is the entropy of `f` in bits. Conditional entropies and mutual informations are the usual
signed sums of joint entropies.
-/

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {Ω Ω₁ : Type*} [Fintype Ω] [Fintype Ω₁] {α β γ δ : Type*}

/-- A probability vector on a finite type. -/
structure IsLaw (p : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1

/-- The pair of two random variables. -/
def pr (f : Ω → α) (g : Ω → β) (ω : Ω) : α × β := (f ω, g ω)

@[inherit_doc] infixr:70 " ⋈ " => pr

omit [Fintype Ω] in
@[simp] lemma pr_apply (f : Ω → α) (g : Ω → β) (ω : Ω) : (f ⋈ g) ω = (f ω, g ω) := rfl

/-- The probability of the value that `f` takes at `ω`. -/
noncomputable def mass (p : Ω → ℝ) (f : Ω → α) (ω : Ω) : ℝ :=
  ∑ ω', if f ω' = f ω then p ω' else 0

/-- Entropy of the random variable `f` in bits. -/
noncomputable def H (p : Ω → ℝ) (f : Ω → α) : ℝ := -∑ ω, p ω * Real.logb 2 (mass p f ω)

/-- Conditional entropy `H(f ∣ g)`. -/
noncomputable def Hc (p : Ω → ℝ) (f : Ω → α) (g : Ω → β) : ℝ := H p (f ⋈ g) - H p g

/-- Mutual information `I(f; g)`. -/
noncomputable def MI (p : Ω → ℝ) (f : Ω → α) (g : Ω → β) : ℝ := H p f + H p g - H p (f ⋈ g)

/-- Conditional mutual information `I(f; g ∣ h)`. -/
noncomputable def MIc (p : Ω → ℝ) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : ℝ :=
  Hc p f h - Hc p f (g ⋈ h)

lemma mass_congr (p : Ω → ℝ) {f : Ω → α} {g : Ω → β}
    (h : ∀ ω ω', f ω = f ω' ↔ g ω = g ω') : mass p f = mass p g := by
  funext ω
  simp only [mass, h]

lemma H_congr (p : Ω → ℝ) {f : Ω → α} {g : Ω → β}
    (h : ∀ ω ω', f ω = f ω' ↔ g ω = g ω') : H p f = H p g := by
  simp only [H, mass_congr p h]

lemma mass_eq_of_eq (p : Ω → ℝ) (f : Ω → α) {ω ω' : Ω} (h : f ω = f ω') :
    mass p f ω = mass p f ω' := by simp only [mass, h]

section law
variable {p : Ω → ℝ} (hp : IsLaw p)
include hp

lemma le_mass (f : Ω → α) (ω : Ω) : p ω ≤ mass p f ω := by
  unfold mass
  have := single_le_sum (f := fun ω' => if f ω' = f ω then p ω' else 0)
    (fun i _ => by split_ifs; exacts [hp.nonneg i, le_rfl]) (mem_univ ω)
  simpa using this

lemma mass_nonneg (f : Ω → α) (ω : Ω) : 0 ≤ mass p f ω := (hp.nonneg ω).trans (le_mass hp f ω)

lemma mass_pos (f : Ω → α) {ω : Ω} (h : 0 < p ω) : 0 < mass p f ω := h.trans_le (le_mass hp f ω)

lemma mass_mono {f : Ω → α} {g : Ω → β} (h : ∀ ω ω', g ω = g ω' → f ω = f ω') (ω : Ω) :
    mass p g ω ≤ mass p f ω := by
  unfold mass
  refine sum_le_sum fun i _ => ?_
  by_cases h1 : g i = g ω
  · simp [h1, h _ _ h1]
  · simp only [h1, ite_false]; split_ifs; exacts [hp.nonneg i, le_rfl]

lemma mass_le_one (f : Ω → α) (ω : Ω) : mass p f ω ≤ 1 := by
  rw [← hp.sum_one]; unfold mass
  refine sum_le_sum fun i _ => ?_
  split_ifs; exacts [le_rfl, hp.nonneg i]

lemma H_nonneg (f : Ω → α) : 0 ≤ H p f := by
  unfold H
  rw [neg_nonneg]
  refine sum_nonpos fun ω _ => mul_nonpos_of_nonneg_of_nonpos (hp.nonneg ω) ?_
  exact Real.logb_nonpos (by norm_num) (mass_nonneg hp f ω) (mass_le_one hp f ω)

/-- A variable determined by another one has smaller entropy. -/
lemma H_mono {f : Ω → α} {g : Ω → β} (h : ∀ ω ω', g ω = g ω' → f ω = f ω') : H p f ≤ H p g := by
  unfold H
  rw [neg_le_neg_iff]
  refine sum_le_sum fun ω _ => ?_
  rcases (hp.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (mass_pos hp g h0)
      (mass_mono hp h ω)) h0.le

lemma H_const {f : Ω → α} (h : ∀ ω ω', f ω = f ω') : H p f = 0 := by
  have : ∀ ω, mass p f ω = 1 := fun ω => by
    rw [← hp.sum_one]; exact sum_congr rfl fun i _ => by simp [h i ω]
  simp [H, this]

/-- Summing over the values of `f` in the support. -/
lemma sum_div_mass [DecidableEq α] (f : Ω → α) (φ : α → ℝ) :
    ∑ ω, p ω * (φ (f ω) / mass p f ω) = ∑ a ∈ (univ.filter (0 < p ·)).image f, φ a := by
  have e : ∑ ω, p ω * (φ (f ω) / mass p f ω)
      = ∑ ω ∈ univ.filter (0 < p ·), p ω * (φ (f ω) / mass p f ω) := by
    rw [sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · rfl
    · simp [le_antisymm (not_lt.1 h) (hp.nonneg ω)]
  rw [e, ← sum_fiberwise_of_maps_to (g := f) (t := (univ.filter (0 < p ·)).image f)
    (fun x hx => mem_image_of_mem f hx)]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ω₀, h0, rfl⟩ := mem_image.1 ha
  have h0' : 0 < p ω₀ := (mem_filter.1 h0).2
  have hm := mass_pos hp f h0'
  have : ∀ ω ∈ (univ.filter (0 < p ·)).filter (fun ω => f ω = f ω₀),
      p ω * (φ (f ω) / mass p f ω) = p ω * (φ (f ω₀) / mass p f ω₀) := fun ω hω => by
    have := (mem_filter.1 hω).2
    rw [this, mass_eq_of_eq p f this]
  rw [sum_congr rfl this, ← sum_mul]
  have : ∑ ω ∈ (univ.filter (0 < p ·)).filter (fun ω => f ω = f ω₀), p ω = mass p f ω₀ := by
    rw [filter_filter, sum_filter]; unfold mass
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : f ω = f ω₀
    · by_cases h2 : 0 < p ω
      · simp [h1, h2]
      · simp [h1, le_antisymm (not_lt.1 h2) (hp.nonneg ω)]
    · simp [h1]
  rw [this]; field_simp

lemma sum_image_le {f : Ω → α} {g : Ω → β} (c : α → β → ℝ) (c0 : ∀ a b, 0 ≤ c a b)
    (c1 : ∀ b (t : Finset α), ∑ a ∈ t, c a b ≤ 1) :
    ∑ ω, p ω * (c (f ω) (g ω) * mass p g ω / mass p (f ⋈ g) ω) ≤ 1 := by
  let m : β → ℝ := fun b => ∑ ω', if g ω' = b then p ω' else 0
  have m0 : ∀ b, 0 ≤ m b := fun b => sum_nonneg fun i _ => by
    split_ifs; exacts [hp.nonneg i, le_rfl]
  have h1 := sum_div_mass hp (f ⋈ g) (fun ab => c ab.1 ab.2 * m ab.2)
  have h2 : ∑ b ∈ (univ.filter (0 < p ·)).image g, m b = 1 := by
    rw [← sum_div_mass hp g m, ← hp.sum_one]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · change p ω * (mass p g ω / mass p g ω) = _
      rw [div_self (mass_pos hp g h0).ne', mul_one]
  change ∑ ω, p ω * (c (f ω) (g ω) * mass p g ω / mass p (f ⋈ g) ω) = _ at h1
  rw [h1, ← h2]
  calc _ ≤ ∑ ab ∈ ((univ.filter (0 < p ·)).image f) ×ˢ ((univ.filter (0 < p ·)).image g),
        c ab.1 ab.2 * m ab.2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => mul_nonneg (c0 _ _) (m0 _)
        intro ab h
        obtain ⟨ω, h', rfl⟩ := mem_image.1 h
        exact mem_product.2 ⟨mem_image_of_mem _ h', mem_image_of_mem _ h'⟩
    _ = ∑ b ∈ (univ.filter (0 < p ·)).image g, (∑ a ∈ (univ.filter (0 < p ·)).image f, c a b) * m b := by
        rw [sum_product_right]; simp only [sum_mul]
    _ ≤ _ := sum_le_sum fun b _ => by
        have := mul_le_mul_of_nonneg_right (c1 b ((univ.filter (0 < p ·)).image f)) (m0 b)
        simpa using this

omit [Fintype Ω] hp in
lemma logb_le_sub_one {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ (x - 1) / Real.log 2 := by
  unfold Real.logb
  exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hx) (Real.log_nonneg (by norm_num))

lemma Hc_eq (f : Ω → α) (g : Ω → β) :
    Hc p f g = -∑ ω, p ω * Real.logb 2 (mass p (f ⋈ g) ω / mass p g ω) := by
  unfold Hc H
  rw [← neg_add', ← sub_eq_add_neg, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  rcases (hp.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [Real.logb_div (mass_pos hp _ h0).ne' (mass_pos hp _ h0).ne']; ring

/-- Conditional Gibbs inequality: coding with the wrong conditional law never helps. -/
lemma Hc_le_cross {f : Ω → α} {g : Ω → β} (c : α → β → ℝ) (c0 : ∀ a b, 0 ≤ c a b)
    (c1 : ∀ b (t : Finset α), ∑ a ∈ t, c a b ≤ 1) (hc : ∀ ω, 0 < p ω → 0 < c (f ω) (g ω)) :
    Hc p f g ≤ -∑ ω, p ω * Real.logb 2 (c (f ω) (g ω)) := by
  rw [Hc_eq hp, neg_le_neg_iff]
  have key : ∑ ω, (p ω * Real.logb 2 (c (f ω) (g ω)) -
      p ω * Real.logb 2 (mass p (f ⋈ g) ω / mass p g ω)) ≤
      ∑ ω, (p ω * (c (f ω) (g ω) * mass p g ω / mass p (f ⋈ g) ω) - p ω) / Real.log 2 := by
    refine sum_le_sum fun ω _ => ?_
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · have a := mass_pos hp (f ⋈ g) h0
      have b := mass_pos hp g h0
      have d := hc ω h0
      have := logb_le_sub_one (x := c (f ω) (g ω) * mass p g ω / mass p (f ⋈ g) ω) (by positivity)
      rw [← mul_sub, ← Real.logb_div d.ne' (by positivity)]
      have e : c (f ω) (g ω) / (mass p (f ⋈ g) ω / mass p g ω)
        = c (f ω) (g ω) * mass p g ω / mass p (f ⋈ g) ω := by field_simp
      rw [e]
      calc _ ≤ _ := mul_le_mul_of_nonneg_left this h0.le
        _ = _ := by ring
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, hp.sum_one] at key
  have := sum_image_le hp c c0 c1 (f := f) (g := g)
  have h2 : (∑ ω, p ω * (c (f ω) (g ω) * mass p g ω / mass p (f ⋈ g) ω) - 1) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  linarith

/-- The equality case of the conditional Gibbs inequality. -/
lemma mass_eq_of_cross {f : Ω → α} {g : Ω → β} (c : α → β → ℝ) (c0 : ∀ a b, 0 ≤ c a b)
    (c1 : ∀ b (t : Finset α), ∑ a ∈ t, c a b ≤ 1) (hc : ∀ ω, 0 < p ω → 0 < c (f ω) (g ω))
    (h : -∑ ω, p ω * Real.logb 2 (c (f ω) (g ω)) ≤ Hc p f g) {ω : Ω} (hω : 0 < p ω) :
    mass p (f ⋈ g) ω = mass p g ω * c (f ω) (g ω) := by
  let t : Ω → ℝ := fun ω => c (f ω) (g ω) * mass p g ω / mass p (f ⋈ g) ω
  have tpos : ∀ ω, 0 < p ω → 0 < t ω := fun ω h0 =>
    div_pos (mul_pos (hc ω h0) (mass_pos hp _ h0)) (mass_pos hp _ h0)
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : ∑ ω, p ω * Real.log (t ω) =
      Real.log 2 * (∑ ω, p ω * Real.logb 2 (c (f ω) (g ω)) + Hc p f g) := by
    rw [Hc_eq hp, ← sub_eq_add_neg, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · have a := mass_pos hp (f ⋈ g) h0
      have b := mass_pos hp g h0
      have d := hc ω h0
      rw [← mul_sub, ← Real.logb_div d.ne' (by positivity)]
      have e : c (f ω) (g ω) / (mass p (f ⋈ g) ω / mass p g ω) = t ω := by
        simp only [t]; field_simp
      rw [e, Real.logb]; field_simp
  have h1 := sum_image_le hp c c0 c1 (f := f) (g := g)
  have h2 : ∑ ω, p ω * (t ω - 1 - Real.log (t ω)) ≤ 0 := by
    simp only [mul_sub, sum_sub_distrib, hlog, mul_one, hp.sum_one]
    have : 0 ≤ Real.log 2 * (∑ ω, p ω * Real.logb 2 (c (f ω) (g ω)) + Hc p f g) :=
      mul_nonneg l2.le (by linarith)
    change ∑ ω, p ω * t ω ≤ 1 at h1
    linarith
  have h3 : ∀ ω ∈ univ, 0 ≤ p ω * (t ω - 1 - Real.log (t ω)) := fun ω _ => by
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_nonneg h0.le (by linarith [Real.log_le_sub_one_of_pos (tpos ω h0)])
  have h4 := (sum_eq_zero_iff_of_nonneg h3).1 (le_antisymm h2 (sum_nonneg h3)) ω (mem_univ ω)
  have h5 : t ω = 1 := by
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (tpos ω hω) hne
    rcases mul_eq_zero.1 h4 with h6 | h6
    · exact hω.ne' h6
    · linarith
  have h6 := (div_eq_one_iff_eq (mass_pos hp (f ⋈ g) hω).ne').1 h5
  rw [← h6]; ring

lemma Hc_eq_cross {f : Ω → α} {g : Ω → β} (c : Ω → ℝ)
    (h : ∀ ω, 0 < p ω → mass p (f ⋈ g) ω = mass p g ω * c ω) :
    Hc p f g = -∑ ω, p ω * Real.logb 2 (c ω) := by
  rw [Hc_eq hp]; congr 1
  refine sum_congr rfl fun ω _ => ?_
  rcases (hp.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [h ω h0, mul_div_cancel_left₀ _ (mass_pos hp _ h0).ne']

/-- Conditioning reduces entropy, with conditioning variables compared by what they determine. -/
lemma Hc_anti (f : Ω → α) {g : Ω → β} {h : Ω → γ} (hgh : ∀ ω ω', h ω = h ω' → g ω = g ω') :
    Hc p f h ≤ Hc p f g := by
  let m2 : α → γ → ℝ := fun a c => if hc : ∃ ω, h ω = c then
    (∑ ω', if f ω' = a ∧ g ω' = g hc.choose then p ω' else 0) / mass p g hc.choose else 0
  have hh : ∀ ω, ∀ a, m2 a (h ω) = (∑ ω', if f ω' = a ∧ g ω' = g ω then p ω' else 0) / mass p g ω := by
    intro ω a
    have hc : ∃ ω', h ω' = h ω := ⟨ω, rfl⟩
    have := hgh _ _ hc.choose_spec
    simp only [m2, dite_eq_left hc, this, mass_eq_of_eq p g this]
  have nn : ∀ (q : Ω → Prop) [DecidablePred q], 0 ≤ ∑ ω', if q ω' then p ω' else 0 := fun q _ =>
    sum_nonneg fun i _ => by split_ifs; exacts [hp.nonneg i, le_rfl]
  have hv : ∀ ω, m2 (f ω) (h ω) = mass p (f ⋈ g) ω / mass p g ω := fun ω => by
    rw [hh]; simp only [mass, pr_apply, Prod.mk.injEq]
  have := Hc_le_cross hp (f := f) (g := h) m2 ?_ ?_ ?_
  · refine this.trans_eq ?_
    rw [Hc_eq hp]; simp only [hv]
  · intro a c
    by_cases hc : ∃ ω, h ω = c
    · obtain ⟨ω, rfl⟩ := hc
      rw [hh]; exact div_nonneg (nn _) (mass_nonneg hp _ _)
    · simp [m2, hc]
  · intro c t
    by_cases hc : ∃ ω, h ω = c
    · obtain ⟨ω, rfl⟩ := hc
      simp only [hh, ← sum_div]
      refine div_le_one_of_le₀ ?_ (mass_nonneg hp _ _)
      rw [sum_comm]; unfold mass
      refine sum_le_sum fun i _ => ?_
      by_cases hi : g i = g ω
      · simp only [hi, and_true, ite_true, sum_ite_eq]
        split_ifs; exacts [le_rfl, hp.nonneg i]
      · simp [hi]
    · simp [m2, hc]
  · intro ω h0
    rw [hv]; exact div_pos (mass_pos hp _ h0) (mass_pos hp _ h0)

lemma Hc_nonneg (f : Ω → α) (g : Ω → β) : 0 ≤ Hc p f g :=
  sub_nonneg.2 (H_mono hp fun ω ω' h => by simpa using (Prod.ext_iff.1 h).2)

lemma MIc_nonneg (f : Ω → α) (g : Ω → β) (h : Ω → γ) : 0 ≤ MIc p f g h :=
  sub_nonneg.2 (Hc_anti hp f fun ω ω' e => by simpa using (Prod.ext_iff.1 e).2)

lemma Hc_le_H (f : Ω → α) (g : Ω → β) : Hc p f g ≤ H p f := by
  have h1 := Hc_anti hp f (g := fun _ => ()) (h := g) (fun _ _ _ => rfl)
  have h2 : H p (fun _ : Ω => ()) = 0 := H_const hp fun _ _ => rfl
  have h3 : H p (f ⋈ fun _ : Ω => ()) = H p f := H_congr p fun _ _ => by simp
  unfold Hc at h1 ⊢; linarith

lemma MI_nonneg (f : Ω → α) (g : Ω → β) : 0 ≤ MI p f g := by
  have := Hc_le_H hp f g
  unfold Hc at this; unfold MI; linarith

lemma Hc_le_card [Fintype α] [Nonempty α] (f : Ω → α) (g : Ω → β) :
    Hc p f g ≤ Real.logb 2 (Fintype.card α) := by
  have c : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  refine (Hc_le_cross hp (fun _ _ => (Fintype.card α : ℝ)⁻¹) (fun _ _ => by positivity)
    (fun _ t => ?_) (fun _ _ => by positivity)).trans_eq ?_
  · rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one c]
    exact_mod_cast card_le_univ t
  · rw [← sum_mul, hp.sum_one, Real.logb_inv]; ring

lemma H_le_card [Fintype α] [Nonempty α] (f : Ω → α) : H p f ≤ Real.logb 2 (Fintype.card α) := by
  have h1 := Hc_le_card hp f (fun _ => ())
  have h2 : H p (fun _ : Ω => ()) = 0 := H_const hp fun _ _ => rfl
  have h3 : H p (f ⋈ fun _ : Ω => ()) = H p f := H_congr p fun _ _ => by simp
  unfold Hc at h1; linarith

end law

/-! ### Transport -/

/-- The law of the random variable `F`. -/
noncomputable def push (p : Ω → ℝ) (F : Ω → Ω₁) (a : Ω₁) : ℝ := ∑ ω, if F ω = a then p ω else 0

lemma sum_push (p : Ω → ℝ) (F : Ω → Ω₁) (φ : Ω₁ → ℝ) :
    ∑ a, push p F a * φ a = ∑ ω, p ω * φ (F ω) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  simp [ite_mul]

lemma push_isLaw {p : Ω → ℝ} (hp : IsLaw p) (F : Ω → Ω₁) : IsLaw (push p F) where
  nonneg a := sum_nonneg fun i _ => by split_ifs; exacts [hp.nonneg i, le_rfl]
  sum_one := by
    have := sum_push p F (fun _ => 1)
    simpa [hp.sum_one] using this

lemma mass_push (p : Ω → ℝ) (F : Ω → Ω₁) (g : Ω₁ → α) (ω : Ω) :
    mass (push p F) g (F ω) = mass p (g ∘ F) ω := by
  have := sum_push p F (fun a => if g a = g (F ω) then 1 else 0)
  simpa [mass] using this

lemma H_push (p : Ω → ℝ) (F : Ω → Ω₁) (g : Ω₁ → α) : H (push p F) g = H p (g ∘ F) := by
  unfold H
  rw [sum_push p F (fun a => Real.logb 2 (mass (push p F) g a))]
  simp only [mass_push]

omit [Fintype Ω₁] in
lemma mass_eq_push (p : Ω → ℝ) (F : Ω → Ω₁) (ω : Ω) : mass p F ω = push p F (F ω) := rfl

lemma H_eq_sum_push (p : Ω → ℝ) (F : Ω → Ω₁) :
    H p F = -∑ a, push p F a * Real.logb 2 (push p F a) := by
  rw [sum_push p F (fun a => Real.logb 2 (push p F a))]; rfl

end RelayInitialSlope
