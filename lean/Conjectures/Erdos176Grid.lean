import Conjectures.Erdos176Proportional

/-!
# Rounded grids for the simultaneous Erdős 176 theorem

We sample the coordinates at the left grid boundary. For geometry we lift
the coordinates back to the original integer without reducing modulo one
again. This preserves the exact arithmetic progression identities even
when the grid quotient has nonconstant increments.
-/
namespace E176
noncomputable section
open Finset

structure Grid (B D : ℕ) where
  A : ℕ
  H : ℕ
  hb : 10 ≤ B
  hd : 10 ≤ D
  hdb : D ≤ B
  ha : 0 < A
  hh : 0 < H
  tiny : H = 1 ∨ H * B^(4*D^2) ≤ A

namespace Grid
variable {B D : ℕ} (g : Grid B D)

def coeff (r : Fin D) : ℝ := g.H / ((g.A:ℝ)*(Q B D:ℝ)^(r.val+1))
def idx (n : ℤ) := n / (g.H:ℤ)
def mark (n : ℤ) := lab B g.coeff (g.idx n)
def y (n : ℤ) (j : ℕ) := yval B g.coeff (g.idx n) j
def pad (n : ℤ) (j : ℕ) (r : Fin D) :=
  (B:ℝ)^j * ((n % (g.H:ℤ) : ℤ):ℝ) / ((g.A:ℝ)*(Q B D:ℝ)^(r.val+1))
def lift (n : ℤ) (j : ℕ) (r : Fin D) := g.y n j r + g.pad n j r
def square (n : ℤ) (j E : ℕ) := (B:ℝ)^(E-j) * ∑ r, g.lift n j r ^ 2
def delta (a : ℤ) (d p j : ℕ) (r : Fin D) :=
  g.lift (pt a d p) j r - g.lift a j r
def energy (a : ℤ) (d p : ℕ) := ∑ r, g.delta a d p 0 r ^ 2

theorem congruent (n : ℤ) (j : ℕ) (r : Fin D) :
    Rel (g.lift n j r) ((B:ℝ)^j*n / ((g.A:ℝ)*(Q B D:ℝ)^(r.val+1))) := by
  have h : ((n % (g.H:ℤ):ℤ):ℝ) + g.H * (g.idx n:ℝ) = n := by
    unfold idx
    exact_mod_cast Int.emod_add_mul_ediv n (g.H:ℤ)
  refine ((relFrac _).add (Rel.refl (g.pad n j r))).trans ?_
  unfold pad coeff
  conv_rhs => rw [← h]
  ring_nf
  exact Rel.refl _

theorem raw (a : ℤ) (d p : ℕ) (r : Fin D) :
    Rel (g.delta a d p 0 r) (((p*d:ℕ):ℝ) / ((g.A:ℝ)*(Q B D:ℝ)^(r.val+1))) := by
  refine ((g.congruent _ _ _).sub (g.congruent _ _ _)).trans ?_
  unfold pt
  push_cast
  ring_nf
  exact Rel.refl _

theorem shift (n : ℤ) (j : ℕ) (r : Fin D) :
    Rel ((B:ℝ)^j * g.lift n 0 r) (g.lift n j r) := by
  have h := (g.congruent n 0 r).nmul (B^j)
  rw [Nat.cast_pow,pow_zero,one_mul,← mul_div_assoc] at h
  exact h.trans (g.congruent n j r).symm

theorem pad_nonneg (n : ℤ) (j : ℕ) (r : Fin D) : 0 ≤ g.pad n j r := by
  have h : 0 ≤ ((n % (g.H:ℤ):ℤ):ℝ) := by
    exact_mod_cast Int.emod_nonneg n (by exact_mod_cast g.hh.ne' : (g.H:ℤ) ≠ 0)
  unfold pad
  positivity

theorem pad_bound (n : ℤ) {j : ℕ} (hj : j ≤ D^2) (r : Fin D) :
    3 * (B:ℝ)^(13+D^2) * g.pad n j r ≤ 1 := by
  have hb := g.hb
  have hd := g.hd
  have hD : 100 ≤ D^2 := (by decide : 100 ≤ 10^2).trans (Nat.pow_le_pow_left hd _)
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hq : (1:ℝ) ≤ Q B D := by
    unfold Q
    rw [Nat.cast_pow]
    exact one_le_pow₀ h1
  have ha := g.ha
  have hh := g.hh
  rcases g.tiny with h|h
  · simp [pad,h]
  have hmod : (0:ℝ) ≤ ((n % (g.H:ℤ):ℤ):ℝ) :=
    by exact_mod_cast Int.emod_nonneg n (by exact_mod_cast hh.ne' : (g.H:ℤ) ≠ 0)
  have hm : ((n % (g.H:ℤ):ℤ):ℝ) ≤ g.H :=
    by exact_mod_cast (Int.emod_lt_of_pos n (by exact_mod_cast hh : (0:ℤ) < g.H)).le
  have h3 : (3:ℝ) ≤ B := by exact_mod_cast (show 3 ≤ B by omega)
  have hQ : 0 < (Q B D:ℝ) := by linarith
  unfold pad
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ (B:ℝ) * (B:ℝ)^(13+D^2) * ((B:ℝ)^j*g.H) := by gcongr
    _ = (g.H:ℝ) * (B:ℝ)^(1+(13+D^2)+j) := by simp only [pow_add,pow_one]; ring
    _ ≤ (g.H:ℝ) * (B:ℝ)^(4*D^2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity)
    _ ≤ g.A := by exact_mod_cast h
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)

end Grid
end
end E176
