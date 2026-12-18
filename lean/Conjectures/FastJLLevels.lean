import Conjectures.FastJLRisk

/-! A geometric sequence of support sizes. The sum of all exceptional
probabilities through level j is bounded in terms of its last term. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

def width (B p j : ℕ) := B^(p-j)
def loss (k : ℕ) : ℝ := 2 * exp (-(6*(k:ℝ)))
def chargePair (N k : ℕ) : ℝ := 2*budget N k + 6*k
def price (B : ℕ) : ℝ := 22 + 2*log B

variable {B p j l : ℕ} {A : Type} [Fintype A]
@[simp] theorem width_zero (B p : ℕ) : width B p 0 = B^p := by simp [width]
@[simp] theorem width_last (B p : ℕ) : width B p p = 1 := by simp [width]
theorem width_pos (hB : 1 < B) (p j : ℕ) : 0 < width B p j :=
  pow_pos (by omega) _
theorem width_mono (hB : 1 < B) (p : ℕ) (h : j ≤ l) :
    width B p l ≤ width B p j := Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left h p)
theorem width_le (hB : 1 < B) (p j : ℕ) : width B p j ≤ B^p :=
  (width_mono hB p (Nat.zero_le j)).trans_eq (width_zero _ _)
theorem width_next (B : ℕ) (h : j+1 ≤ p) :
    width B p j = B * width B p (j+1) := by
  unfold width
  rw [show p-j=p-(j+1)+1 by omega,pow_succ']
theorem width_lt (hB : 1 < B) (h : j+1 ≤ p) :
    width B p (j+1) < width B p j := by
  rw [width_next B h]
  exact lt_mul_of_one_lt_left (width_pos hB _ _) hB
theorem width_ratio (B : ℕ) (h : j ≤ p) :
    B^j * width B p j = B^p := by rw [width,← pow_add,Nat.add_sub_of_le h]
theorem width_grid (hB : 1 < B) {u : ℕ} (hu : 1 ≤ u) (hle : u ≤ B^p) :
    ∃ j ≤ p, u ≤ width B p j ∧ width B p j ≤ B*u := by
  have h : ∃ j, width B p j ≤ u := ⟨p,by simpa using hu⟩
  have hp : Nat.find h ≤ p := Nat.find_min' h (by simpa using hu)
  have hf := Nat.find_spec h
  have hm := @Nat.find_min _ _ h
  generalize Nat.find h = i at hp hf hm
  cases i with
  | zero =>
    rw [width_zero] at hf
    exact ⟨0,by omega,by simpa using hle,by rw [width_zero]; exact hf.trans (Nat.le_mul_of_pos_left u (by omega))⟩
  | succ i =>
    exact ⟨i,by omega,(not_le.mp (hm (Nat.lt_succ_self _))).le,
      by rw [width_next B hp]; exact Nat.mul_le_mul_left _ hf⟩

theorem exp_step {x y : ℝ} (h : x+1 ≤ y) : 2*exp x ≤ exp y := by
  calc
    _ ≤ exp 1 * exp x := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1:ℝ)]) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)

theorem loss_half (h : j < l) : 2*loss l ≤ loss j := by
  have h₁ : (j:ℝ)+1 ≤ l := by exact_mod_cast h
  unfold loss
  exact mul_le_mul_of_nonneg_left (exp_step (by linarith)) (by norm_num)

theorem loss_small (hj : 0 < j) : 2*loss j < 1 := by
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [loss,exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  linarith [add_one_le_exp (6*(j:ℝ))]

theorem risk.levels (hB : 1 < B) (hl : l ≤ p) (P : ℕ → A → Prop)
    (h : ∀ j ≤ l, risk (P j) ≤ loss (width B p j)) :
    risk (fun a => ∀ j ≤ l, P j a) ≤ 2*loss (width B p l) := by
  induction l with
  | zero =>
    simp only [Nat.le_zero]
    simpa using (h 0 le_rfl).trans
      (le_mul_of_one_le_left (by unfold loss; positivity) (by norm_num : (1:ℝ) ≤ 2))
  | succ i ih =>
    have ht := ih (by omega) (fun j hj => h j (by omega))
    have h₁ := both (ht.trans (loss_half (width_lt hB hl))) (h _ le_rfl)
    rw [two_mul]
    refine slant h₁ ?_
    intro a ha j hj
    rcases hj.eq_or_lt with rfl|hj
    · exact ha.2
    exact ha.1 j (by omega)

end
end FastJL
