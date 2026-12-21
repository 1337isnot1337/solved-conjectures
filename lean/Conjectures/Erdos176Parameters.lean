import Conjectures.Erdos176Tile

/-!
# An integral parameter choice

Use lengths M j 4^j and dimensions 16 · 2^j. This realizes the
square-root scale up to fixed factors and avoids rounding a logarithm
at every level. The step cutoffs are nested powers of two.
-/

namespace E176.Level
open Finset
noncomputable section

def b (M j : ℕ) := M * j * 4^j
def dim (j : ℕ) := 16 * 2^j
def power (j : ℕ) := j * 8^j
def cutoff (j : ℕ) := 2^power j

variable {M j : ℕ}

lemma square (j : ℕ) : dim j ^ 2 = 256*4^j := by
  rw [dim,mul_pow,← pow_mul,mul_comm j, pow_mul]
  rfl

lemma low_dim (j : ℕ) : 10 ≤ dim j := by
  have h : 1 ≤ 2^j := one_le_pow₀ (by decide)
  unfold dim
  omega

lemma length_low (hM : 16 ≤ M) (hj : M ≤ j) : 4^j ≤ b M j ∧ dim j ≤ b M j ∧ M ≤ b M j := by
  have hmj : M ≤ M*j := Nat.le_mul_of_pos_right M (by omega)
  have hmp : M*j ≤ b M j := Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨Nat.le_mul_of_pos_left _ (by omega),
    Nat.mul_le_mul (hM.trans hmj) (Nat.pow_le_pow_left (by decide) _),hmj.trans hmp⟩

lemma length_high (hj : M ≤ j) : b M j ≤ 2^(4*j) := by
  have h : j ≤ 2^j := Nat.lt_two_pow_self.le
  calc
    _ ≤ 2^j * 2^j * 4^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hj.trans h) h)
    _ = 2^(4*j) := by rw [← mul_pow,← mul_pow,pow_mul]; rfl

lemma power_step (j : ℕ) : 8 * power j < power (j+1) := by
  unfold power
  rw [pow_succ]
  nlinarith [show 0 < 8^j by positivity]

lemma power_strict : StrictMono power := strictMono_nat_of_lt_succ fun j => by
  have := power_step j
  omega

lemma cutoff_strict : StrictMono cutoff := fun _ _ h =>
  Nat.pow_lt_pow_right (by decide) (power_strict h)

lemma cutoff_dvd {j k : ℕ} (h : j ≤ k) : cutoff j ∣ cutoff k :=
  pow_dvd_pow 2 (power_strict.monotone h)

lemma grid_gap (hM : 16 ≤ M) (hj : M ≤ j) :
    cutoff j * b M (j+1) ^ (4*dim (j+1)^2) ≤ cutoff (j+1) := by
  have hbig : 8192 ≤ 2^(j+1) :=
    (by decide : 8192 ≤ 2^13).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have cost : 2 * (4*(j+1)*(4*dim (j+1)^2)) ≤ power (j+1) := by
    rw [square,power,show 8 = 2*4 by decide,mul_pow]
    calc
      _ = (j+1) * (8192 * 4^(j+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbig)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (length_high (show M ≤ j+1 by omega))
    (4*dim (j+1)^2))).trans ?_
  unfold cutoff
  rw [← pow_mul,← pow_add]
  have := power_step j
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma ample_gap (hM : 16 ≤ M) (hj : M ≤ j) :
    M*b M j*cutoff (j+1) ≤ cutoff (j+2) := by
  have h : M ≤ j+1 := by omega
  have hl := (length_low hM (by omega : M ≤ j+2)).2.2
  have hm : b M j ≤ b M (j+2) := by
    unfold b
    gcongr <;> omega
  have hx : 2 ≤ 4*dim (j+2)^2 := by
    have h₁ := one_le_pow₀ (show 1 ≤ dim (j+2) by have := low_dim (j+2); omega) (n:=2)
    omega
  rw [mul_comm]
  refine le_trans (Nat.mul_le_mul_left _ ?_) (grid_gap hM h)
  exact (Nat.mul_le_mul hl hm).trans ((sq _).ge.trans
    (Nat.pow_le_pow_right (show 1 ≤ b M (j+2) by omega) hx))

lemma step_space (hM : 16 ≤ M) (hj : M ≤ j) :
    2 * (b M j * cutoff (j+1)) < Q (b M j) (dim j) ^ dim j := by
  have hs : dim j ^ 2 / 4 = 64 * 4^j := by rw [square]; omega
  have upper : 1 + (4*j+power (j+1)) < 2*j * (64*4^j) * dim j := by
    have key : 2*j * (64*4^j) * dim j = 2048*j*8^j := by
      unfold dim
      rw [show 8 = 4*2 by decide,mul_pow]
      ring
    rw [key,power,pow_succ]
    have h₁ : 1 ≤ 8^j := one_le_pow₀ (by decide)
    have h₂ : 1 ≤ j := by omega
    nlinarith
  have he : 4^j = 2^(2*j) := by rw [pow_mul]; rfl
  calc
    _ ≤ 2 * (2^(4*j) * cutoff (j+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (length_high hj))
    _ = 2^(1+(4*j+power (j+1))) := by rw [pow_add,pow_add,pow_one,cutoff]
    _ < 2^(2*j * (64*4^j) * dim j) := Nat.pow_lt_pow_right (by decide) upper
    _ = ((4^j)^(dim j^2 / 4)) ^ dim j := by rw [hs,pow_mul _ _ (dim j),pow_mul _ _ (64*4^j),he]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_left (length_low hM hj).1 _) _

end
end E176.Level
