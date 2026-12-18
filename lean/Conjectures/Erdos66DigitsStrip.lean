module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsStrip.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsVariation

/-! A row consists of one whole left column and all its admissible right
partners. Compare any two low-support pairs in that row, including pairs
with different outgoing carries. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos66.Digit

abbrev StripPoint := Σ _ : Bool, ℕ × ℕ

def StripPoint.x (q a : ℕ) (p : StripPoint) := p.2.1 + q*a

def StripPoint.y (q s a : ℕ) (p : StripPoint) := p.2.2 + q*partner s a p.1

def rate (c : ℝ) (d x : ℕ) := weight c (rounded d x)

theorem rate_one (c : ℝ) : rate c 1 = weight c := by
  funext x
  simp [rate, rounded]

theorem rate_nonneg (c : ℝ) (d x : ℕ) : 0 ≤ rate c d x := weight_nonneg _ _

namespace Block

def strip (A : Block) (R : Finset ℕ) (s t a : ℕ) : Finset StripPoint :=
  (univ : Finset Bool).sigma fun e ↦
    if partner s a e ∈ R then A.pairs t false e else ∅

variable {A : Block} {R : Finset ℕ} {s t a : ℕ} {p : StripPoint}

theorem mem_strip :
    p ∈ A.strip R s t a ↔ partner s a p.1 ∈ R ∧ p.2 ∈ A.pairs t false p.1 := by
  rw [strip, mem_sigma]
  split <;> simp [*]

theorem strip_x (hp : p ∈ A.strip R s t a) :
    InColumn A.q a (p.x A.q a) :=
  in_column (A.left_lt _ (mem_pairs.mp (mem_strip.mp hp).2).1.1) _

theorem strip_y (hp : p ∈ A.strip R s t a) :
    InColumn A.q (partner s a p.1) (p.y A.q s a) :=
  in_column (A.right_lt _ (mem_pairs.mp (mem_strip.mp hp).2).1.2) _

theorem strip_sum (hR : ∀ b ∈ R, 0 < b) (hp : p ∈ A.strip R s t a) :
    p.x A.q a + p.y A.q s a = t + A.q * s := by
  obtain ⟨h₁, h₂⟩ := mem_strip.mp hp
  have h₃ := (mem_pairs.mp h₂).2
  simp only [Bool.toNat_false, Nat.add_zero] at h₃
  have h₄ := (partner_eq (e := p.1) (hR _ h₁)).mpr (show partner s a p.1 = _ by rfl)
  calc
    _ = p.2.1 + p.2.2 + A.q * (a + partner s a p.1) := by
      unfold StripPoint.x StripPoint.y
      ring
    _ = t + A.q * (a + partner s a p.1 + p.1.toNat) := by rw [h₃]; ring
    _ = _ := by rw [h₄]

theorem row_eq_sum (A : Block) (R : Finset ℕ) (s t a : ℕ) (f g : ℕ → ℝ) :
    A.row R s t a f g =
      ∑ p ∈ A.strip R s t a, f (p.x A.q a) * g (p.y A.q s a) := by
  rw [strip, sum_sigma]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases h : partner s a e ∈ R
  · simp only [h, ↓reduceIte]
    rfl
  · simp [h]

theorem row_nonneg (A : Block) (R : Finset ℕ) (s t a : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ A.row R s t a f g := by
  rw [row_eq_sum]
  exact sum_nonneg fun _ _ ↦ mul_nonneg (hf _) (hg _)

theorem row_div (A : Block) (R : Finset ℕ) (s t a : ℕ) (f g : ℕ → ℝ) (ρ σ : ℝ) :
    A.row R s t a (fun x ↦ f x / ρ) (fun y ↦ g y / σ) =
      A.row R s t a f g / (ρ*σ) := by
  rw [row_eq_sum, row_eq_sum, sum_div]
  exact sum_congr rfl fun _ _ ↦ div_mul_div_comm _ _ _ _

theorem card_strip_le (A : Block) (R : Finset ℕ) (s t a : ℕ) :
    #(A.strip R s t a) ≤ A.cyclic t false := by
  rw [strip, card_sigma]
  refine sum_le_sum fun e _ ↦ ?_
  split <;> simp

theorem card_strip (A : Block) (t : ℕ) (hp : ∀ e, partner s a e ∈ R) :
    #(A.strip R s t a) = A.cyclic t false := by
  rw [strip, card_sigma]
  simp only [hp, ↓reduceIte, cyclic]

theorem row_empty (A : Block) (t : ℕ) (f g : ℕ → ℝ)
    (hp : ∀ e, partner s a e ∉ R) :
    A.row R s t a f g = 0 := by
  simp [row, hp]

theorem row_small {k d d' : ℕ} {c : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hka : k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (s t : ℕ) :
    A.row R s t a (rate c d) (rate c d') ≤
      (A.cyclic t false : ℝ) * ((c * log (((t + A.q * s : ℕ) : ℝ)+2) / k) / A.q) := by
  have hl : 0 ≤ log (((t + A.q * s : ℕ) : ℝ)+2) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (t + A.q*s)])
  rw [row_eq_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.card_strip_le R s t a))
    (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  have hkn := hR _ (mem_strip.mp hp).1
  have hsum := strip_sum (fun b hb ↦ hk.trans_le (hR b hb)) hp
  have hx := (strip_x hp).round hd
  have hy := (strip_y hp).round hd'
  exact weight_pair_small hc A.pos hk (hx.lower hka) (hy.lower hkn)
    ((Nat.mul_div_le _ _).trans (by omega)) ((Nat.mul_div_le _ _).trans (by omega))

theorem row_compare {B : Block} (hAB : A.q = B.q) {k d d' r r' : ℕ} {c η : ℝ}
    (hc : 0 < c) (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k)
    (hka : k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (hr : r ∣ B.q) (hr' : r' ∣ B.q) (s t : ℕ) :
    (#(B.strip R s t a) : ℝ) * A.row R s t a (rate c d) (rate c d') ≤
      (#(A.strip R s t a) : ℝ) * ((1+η)^2 * B.row R s t a (rate c r) (rate c r')) := by
  rw [row_eq_sum, row_eq_sum, mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const, mul_sum]
  refine sum_le_sum fun z hz ↦ ?_
  have hxa := (strip_x hp).round hd
  have hya := (strip_y hp).round hd'
  have hxb := (strip_x hz).round hr
  have hyb := (strip_y hz).round hr'
  rw [hAB] at hxa hya ⊢
  have h₁ := weight_close hc hη B.pos hk he hka hka (Nat.le_succ _) (Nat.le_succ _) hxa hxb
  have h₂ := weight_close hc hη B.pos hk he (hR _ (mem_strip.mp hp).1)
    (hR _ (mem_strip.mp hz).1)
    (by unfold partner; have hp' := bit_bound p.1; have hz' := bit_bound z.1; omega)
    (by unfold partner; have hp' := bit_bound p.1; have hz' := bit_bound z.1; omega) hya hyb
  exact (mul_le_mul h₁ h₂ (weight_nonneg _ _)
    (mul_nonneg (by linarith) (weight_nonneg _ _))).trans_eq
    (by unfold rate; ring)

end Block
end Erdos66.Digit
