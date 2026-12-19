import Conjectures.FastJLBudget

/-! Accumulating fourth moments over geometric shells. -/
namespace FastJL
open Real
noncomputable section

def Caps {I : Type} [Fintype I] (B p j : ℕ) (M q : ℝ) (x : V I) : Prop :=
  ∀ i ≤ j, Cap (width B p i) x (M*q^i)
def Profile {I : Type} [Fintype I] (B p : ℕ) (M q : ℝ) (Q : Rotation I) : Prop :=
  ∀ j ≤ p, Mix (width B p j) Q (M*q^j)

variable {I : Type} [Fintype I] {B p j l : ℕ} {M q : ℝ} {x : V I}

theorem Profile.caps {Q : Rotation I} (h : Profile B p M q Q)
    (hB : 1 < B) (hj : j ≤ p) (hx : Ball (width B p j) x) : Caps B p j M q (Q.act x) :=
  fun i hi => h i (hi.trans hj) x (hx.mono (width_mono hB p hi))

theorem Profile.mono {Q : Rotation I} (h : Profile B p M q Q) (hM : 0 ≤ M)
    (hq : 0 ≤ q) {v : ℝ} (hv : q ≤ v) : Profile B p M v Q :=
  fun _ hj => (h _ hj).mono le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hv _) hM)

def ratio (B : ℕ) (q : ℝ) : ℝ := B * q^4
def offset (M q : ℝ) : ℝ := M^4/q^2
def var (M q : ℝ) : ℝ := M^2+2*offset M q

theorem var_pos (hM : 0 < M) (q : ℝ) : 0 < var M q := by
  unfold var offset
  positivity

def mass (B p j : ℕ) (M q : ℝ) (x : V I) : ℝ :=
  (↑(B^p : ℕ):ℝ) * four (trim (width B p j) (M*q^j) x)

theorem mass_base (hB : 1 < B) (p : ℕ) (M q : ℝ) (h : len x ≤ 1) :
    mass B p 0 M q x ≤ M^2 := by
  have hn : 0 < B^p := pow_pos (by omega) _
  rw [mass,width_zero,pow_zero,mul_one]
  exact (mul_le_mul_of_nonneg_left (trim_base _ _ h) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

theorem mass_shift (hB : 1 < B) (hj : j ≤ p) (q : ℝ) :
    (↑(B^p : ℕ):ℝ) * (q^j)^4 / width B p j = ratio B q ^ j := by
  have hw := width_pos hB p j
  have hn : (↑(B^p : ℕ):ℝ) = (B:ℝ)^j * width B p j := by
    rw [← Nat.cast_pow,← Nat.cast_mul,width_ratio B hj]
  rw [hn,ratio,mul_pow (B:ℝ),← pow_mul q,← pow_mul q, Nat.mul_comm 4 j]
  field_simp

theorem mass_step (hB : 1 < B) (hj : j+1 ≤ p)
    (hx : Cap (width B p j) x (M*q^j)) :
    mass B p (j+1) M q x ≤ mass B p j M q x + offset M q * ratio B q ^ (j+1) := by
  unfold mass
  refine (mul_le_mul_of_nonneg_left (trim_next _ _ hx (width_pos hB _ _))
    (by positivity)).trans_eq ?_
  rw [mul_add,← mass_shift hB hj,offset,pow_succ q]
  have hw := width_pos hB p (j+1)
  field_simp

theorem mass_weak (hB : 1 < B) (hj : j ≤ p) (hr : 2 ≤ ratio B q)
    (hu : len x ≤ 1) (hx : Caps B p j M q x) :
    mass B p j M q x ≤ var M q * ratio B q ^ j := by
  have hm : 0 ≤ offset M q := by unfold offset; positivity
  induction j with
  | zero =>
    rw [pow_zero,mul_one,var]
    exact (mass_base hB _ _ _ hu).trans (by linarith)
  | succ i ih =>
    have h₁ := ih (by omega) (fun j hj => hx j (by omega))
    have h₂ := mass_step hB hj (hx i (by omega))
    have h₃ : var M q ≤ (var M q-offset M q)*ratio B q := by
      unfold var
      nlinarith [sq_nonneg M, mul_nonneg (show 0 ≤ M^2+offset M q by positivity)
        (show 0 ≤ ratio B q-2 by linarith)]
    rw [pow_succ] at h₂ ⊢
    have hp : 0 < ratio B q := by linarith
    linarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ratio B q^i by positivity)]

theorem mass_strong (hB : 1 < B) (hj : j ≤ p) (hr : ratio B q ≤ 1/2)
    (hu : len x ≤ 1) (hx : Caps B p j M q x) :
    mass B p j M q x + offset M q * ratio B q ^ j ≤ var M q := by
  have hm : 0 ≤ offset M q := by unfold offset; positivity
  have hp : 0 ≤ ratio B q := by unfold ratio; positivity
  induction j with
  | zero =>
    rw [pow_zero,mul_one,var]
    linarith [mass_base hB p M q hu]
  | succ i ih =>
    have h₁ := ih (by omega) (fun j hj => hx j (by omega))
    have h₂ := mass_step hB hj (hx i (by omega))
    rw [pow_succ] at h₂ ⊢
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ offset M q * ratio B q^i by positivity)]

end
end FastJL
