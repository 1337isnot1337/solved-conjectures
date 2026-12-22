module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsMean.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsStrip

/-! Whole-row comparison at a change of scale. No flatness is needed for
a single output carry. The error is a relative error on complete rows
plus at most two endpoint rows. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def sample (c : ℝ) (d : ℕ) (ρ : ℝ) (x : ℕ) := rate c d x / ρ

theorem sample_nonneg (c : ℝ) (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℕ) :
    0 ≤ sample c d ρ x := div_nonneg (rate_nonneg _ _ _) hρ

def relError (l u η : ℝ) := u * (1+η)^2 - l

theorem relError_nonneg {l u η : ℝ} (hl : l ≤ 1) (hu : 1 ≤ u) (hη : 0 ≤ η) :
    0 ≤ relError l u η :=
  sub_nonneg.mpr (hl.trans (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by linarith))))

def cap (c u : ℝ) (k n : ℕ) := u * (c * log ((n:ℝ)+2) / k)

theorem cap_nonneg {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (k n : ℕ) :
    0 ≤ cap c u k n := by
  have hl : 0 ≤ log ((n:ℝ)+2) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold cap
  positivity

theorem row_algebra {l u η I S q D C : ℝ}
    (hl : l ≤ 1) (hu : 1 ≤ u) (hη : 0 ≤ η)
    (hI : 0 ≤ I) (hq : 0 < q) (hD : 0 < D)
    (hC : l * (q*D) ≤ C ∧ C ≤ u * (q*D))
    (h₁ : q*S ≤ C*((1+η)^2 * I)) (h₂ : C*I ≤ q*((1+η)^2 * S)) :
    |S/D - I| ≤ relError l u η * I := by
  let R := (1+η)^2
  have hR : 1 ≤ R := one_le_pow₀ (by linarith)
  have h' : 0 ≤ R := by linarith
  have hU : R ≤ u*R := le_mul_of_one_le_left h' hu
  have h₃ : S/D ≤ u*R*I := by
    apply (div_le_iff₀ hD).mpr
    apply (mul_le_mul_iff_right₀ hq).mp
    exact (h₁.trans (mul_le_mul_of_nonneg_right hC.2 (mul_nonneg h' hI))).trans_eq (by
      unfold R
      ring)
  have h₄ : l*I ≤ R*(S/D) := by
    rw [← mul_div_assoc, le_div_iff₀ hD]
    apply (mul_le_mul_iff_right₀ hq).mp
    exact le_trans (le_of_eq (show q*(l*I*D) = l*(q*D)*I by ring))
      ((mul_le_mul_of_nonneg_right hC.1 hI).trans h₂)
  change |S/D - I| ≤ (u*R-l)*I
  apply abs_le.mpr
  constructor
  · have hD' := mul_nonneg (sub_nonneg.mpr (hl.trans (hR.trans hU))) hI
    by_cases h : I ≤ S/D
    · linarith
    · have h₅ := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (le_of_not_ge h))
      have h₆ := mul_le_mul_of_nonneg_right hU hI
      linarith
  · linarith [mul_le_mul_of_nonneg_right hl hI]

namespace Block

/-- Lower and upper relative bounds for every cyclic total, with the
two stage densities factored out. -/
structure Flat (A : Block) (ρ σ l u : ℝ) : Prop where
  left_pos : 0 < ρ
  right_pos : 0 < σ
  mean_eq : A.mean = A.q * (ρ*σ)
  lower : l ≤ 1
  upper : 1 ≤ u
  estimate : ∀ t < A.q, l*A.mean ≤ (A.cyclic t false : ℝ) ∧ (A.cyclic t false : ℝ) ≤ u*A.mean

variable {A : Block} {R : Finset ℕ} {a s t k d d' : ℕ} {c ρ σ l u η : ℝ}

theorem full_flat (q : ℕ) (hq : 0 < q) : (full q hq).Flat 1 1 1 1 where
  left_pos := one_pos
  right_pos := one_pos
  lower := le_rfl
  upper := le_rfl
  mean_eq := by
    have H := (full q hq).free_flat (Or.inl rfl) (show 0 < (full q hq).q from hq) false
    rw [← H, cyclic_full hq hq]
    simp [full]
  estimate t ht := by
    have H := (full q hq).free_flat (Or.inl rfl) ht false
    rw [H, one_mul]
    exact ⟨le_rfl, le_rfl⟩

theorem Flat.row_upper (hA : A.Flat ρ σ l u) (hc : 0 < c)
    (hk : 0 < k) (hka : k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (s : ℕ) (ht : t < A.q) :
    A.row R s t a (sample c d ρ) (sample c d' σ) ≤ cap c u k (t+A.q*s) := by
  have hD := mul_pos hA.left_pos hA.right_pos
  have hq : (0:ℝ) < A.q := by exact_mod_cast A.pos
  have hlog : 0 ≤ log (((t+A.q*s : ℕ):ℝ)+2) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (t+A.q*s)])
  unfold sample
  rw [row_div]
  apply (div_le_iff₀ hD).mpr
  refine (row_small hc hk hka hR hd hd' s t).trans ?_
  refine (mul_le_mul_of_nonneg_right (hA.estimate t ht).2 (by positivity)).trans_eq ?_
  rw [hA.mean_eq]
  unfold cap
  field_simp

theorem Flat.two_partners (hA : A.Flat ρ σ l u) (hc : 0 < c)
    (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a)
    (hR : ∀ b ∈ R, k ≤ b) (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    (ht : t < A.q) (hp : ∀ e, partner s a e ∈ R) :
    |A.row R s t a (sample c d ρ) (sample c d' σ) -
        (full A.q A.pos).row R s t a (weight c) (weight c)| ≤
      relError l u η * (full A.q A.pos).row R s t a (weight c) (weight c) := by
  let F := full A.q A.pos
  have hl : (1:ℕ) ∣ F.q := one_dvd _
  have H₁ := row_compare (A := A) (B := F) rfl hc hk hη he hka hR hd hd' hl hl s t
  have H₂ := row_compare (A := F) (B := A) rfl hc hk hη he hka hR hl hl hd hd' s t
  have hF : #(F.strip R s t a) = A.q := (F.card_strip t hp).trans (cyclic_full _ ht false)
  rw [hF, A.card_strip t hp, rate_one] at H₁ H₂
  have hC := hA.estimate t ht
  rw [hA.mean_eq] at hC
  unfold sample
  rw [row_div]
  exact row_algebra hA.lower hA.upper hη
    (F.row_nonneg R s t a (weight_nonneg c) (weight_nonneg c))
    (by exact_mod_cast A.pos) (mul_pos hA.left_pos hA.right_pos) hC H₁ H₂

theorem Flat.row_error (hA : A.Flat ρ σ l u) (hc : 0 < c)
    (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a)
    (hR : ∀ b ∈ R, k ≤ b) (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    (s : ℕ) (ht : t < A.q) :
    |A.row R s t a (sample c d ρ) (sample c d' σ) -
        (full A.q A.pos).row R s t a (weight c) (weight c)| ≤
      relError l u η * (full A.q A.pos).row R s t a (weight c) (weight c) +
      if ¬(partner s a false ∈ R ↔ partner s a true ∈ R) then cap c u k (t+A.q*s) else 0 := by
  let F := full A.q A.pos
  have hpos := F.row_nonneg R s t a (weight_nonneg c) (weight_nonneg c)
  have hu : 0 ≤ relError l u η := relError_nonneg hA.lower hA.upper hη
  by_cases hh : partner s a false ∈ R ↔ partner s a true ∈ R
  · rw [ite_eq_right (not_not.mpr hh), add_zero]
    by_cases hf : partner s a false ∈ R
    · exact hA.two_partners hc hk hη he hka hR hd hd' ht (by
        rintro (_ | _)
        · exact hf
        · exact hh.mp hf)
    · have hnone : ∀ e, partner s a e ∉ R := by
        rintro (_ | _)
        · exact hf
        · exact fun h ↦ hf (hh.mpr h)
      simp only [row_empty _ _ _ _ hnone, sub_self, abs_zero, mul_zero, le_refl]
  · rw [ite_eq_left hh]
    apply le_add_of_nonneg_of_le (mul_nonneg hu hpos)
    have hpos' := A.row_nonneg R s t a (sample_nonneg c d hA.left_pos.le)
      (sample_nonneg c d' hA.right_pos.le)
    have hk' : 0 < k := by omega
    have h₁ := hA.row_upper hc hk' hka hR hd hd' s ht
    have h₂ := (full_flat A.q A.pos).row_upper hc hk' hka hR (one_dvd _) (one_dvd _) s ht
    have hs : sample c 1 1 = weight c := by
      funext x
      simp [sample, rate, rounded]
    rw [hs] at h₂
    have hcmp : cap c 1 k (t+A.q*s) ≤ cap c u k (t+A.q*s) := by
      have hbase := cap_nonneg hc.le (show (0:ℝ) ≤ 1 by norm_num) k (t+A.q*s)
      unfold cap at hbase ⊢
      rw [one_mul] at hbase
      exact mul_le_mul_of_nonneg_right hA.upper hbase
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hpos).trans h₁,
      (sub_le_self _ hpos').trans (h₂.trans hcmp)⟩

end Block
end Erdos66.Digit
