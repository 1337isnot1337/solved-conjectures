import Conjectures.Erdos176Grid

/-! Control the error in both families of observations under grid rounding. -/
namespace E176.Grid
noncomputable section
open Finset

variable {B D : ℕ} (g : Grid B D)

private theorem rounding (n : ℤ) {j : ℕ} (hj : j ≤ D^2) (r : Fin D) :
    (B:ℝ)^12 * |g.lift n j r - g.y n j r| ≤ 1 := by
  have hb := g.hb
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  rw [lift, add_sub_cancel_left, abs_of_nonneg (g.pad_nonneg _ _ _)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (g.pad_nonneg _ _ _)) (g.pad_bound n hj r)
  exact (pow_le_pow_right₀ h1 (show 12 ≤ 13+D^2 by omega)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

private theorem single (n : ℤ) {j E : ℕ} (hj : j ≤ E) (he : E ≤ D^2) (r : Fin D) :
    0 ≤ g.lift n j r ^ 2 - g.y n j r ^ 2 ∧
      (B:ℝ)^13 * ((B:ℝ)^(E-j) * (g.lift n j r ^ 2 - g.y n j r ^ 2)) ≤ 1 := by
  have hb := g.hb
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hy : 0 ≤ g.y n j r := Int.fract_nonneg _
  have hy' : g.y n j r < 1 := Int.fract_lt_one _
  have hd := g.pad_nonneg n j r
  have hr := g.rounding n (hj.trans he) r
  rw [lift, add_sub_cancel_left, abs_of_nonneg hd] at hr
  have hp := (le_mul_of_one_le_left hd (one_le_pow₀ h1)).trans hr
  rw [sq_sub_sq, lift, add_sub_cancel_left, mul_comm _ (g.pad n j r)]
  refine ⟨mul_nonneg hd (by linarith), ?_⟩
  calc
    _ ≤ (B:ℝ)^13 * ((B:ℝ)^(D^2) * (g.pad n j r * 3)) := by
      have hex : E-j ≤ D^2 := by omega
      have h3 : g.y n j r + g.pad n j r + g.y n j r ≤ 3 := by linarith
      have h0 : 0 ≤ g.y n j r + g.pad n j r + g.y n j r := by linarith
      gcongr
    _ = 3 * (B:ℝ)^(13+D^2) * g.pad n j r := by rw [pow_add]; ring
    _ ≤ 1 := g.pad_bound n (hj.trans he) r

theorem square_error (n : ℤ) {j E : ℕ} (hj : j ≤ E) (he : E ≤ D^2) :
    (B:ℝ)^12 * |g.square n j E - normAt B g.coeff (g.idx n) j E| ≤ 1 := by
  let f := fun r => (B:ℝ)^(E-j) * (g.lift n j r ^ 2 - g.y n j r ^ 2)
  have hf : g.square n j E - normAt B g.coeff (g.idx n) j E = ∑ r, f r := by
    unfold square normAt f y
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  have hnn : 0 ≤ ∑ r, f r :=
    sum_nonneg fun r _ => mul_nonneg (by positivity) (g.single n hj he r).1
  rw [hf,abs_of_nonneg hnn]
  have hb := g.hb
  have hpos : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc, ← pow_succ', mul_sum, mul_one]
  calc
    _ ≤ ∑ _ : Fin D, (1:ℝ) := sum_le_sum fun r _ => (g.single n hj he r).2
    _ ≤ B := by simpa using (show (D:ℝ) ≤ B by exact_mod_cast g.hdb)

private theorem combine (hb : 10 ≤ B) {a b x y : ℝ}
    (ha : (B:ℝ)^12 * |a-x| ≤ 1) (hb' : (B:ℝ)^12 * |b-y| ≤ 1)
    (hc : (B:ℝ)^12 * |x-y| < 1) : (B:ℝ)^11 * |a-b| < 1 := by
  have ht : |a-b| ≤ |a-x| + |b-y| + |x-y| := by
    rw [show a-b = (a-x)-(b-y)+(x-y) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  apply lt_of_mul_lt_mul_left (a:=(B:ℝ)) _ (by positivity)
  rw [← mul_assoc, ← pow_succ',mul_one]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
  rw [show 11+1 = 12 by decide,mul_add,mul_add]
  linarith

theorem gap_small {a : ℤ} {d p : ℕ} (hp : g.mark (pt a d p) = g.mark a) (j r : Fin D) :
    (B:ℝ)^11 * |g.delta a d p j.val r| < 1 := by
  have hb := g.hb
  have hh := congrFun (congrArg Prod.fst hp) (j,r)
  have hj := j.isLt.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  apply combine hb (g.rounding _ hj r) (g.rounding _ hj r)
  apply cell (by have h : 0 < B := by omega
                 positivity)
  simpa only [mark,lab,y,U,Nat.cast_pow] using hh

theorem level_bound (e : Scale D) : level e ≤ D^2 := by
  rcases e with i|i
  · exact i.isLt.le.trans (Nat.le_self_pow (by decide) _)
  rw [sq]
  exact Nat.mul_le_mul_right D i.isLt

def F (a : ℤ) (d j E t : ℕ) := g.square (pt a d t) j E - g.square a j E

theorem close_square {a : ℤ} {d t : ℕ} (hp : g.mark (pt a d t) = g.mark a)
    (j : Fin D) (e : Scale D) (hj : j.val ≤ level e) :
    ∃ x : ℝ, Rel (g.F a d j.val (level e) t) x ∧ (B:ℝ)^11 * |x| < 1 := by
  let P := normAt B g.coeff (g.idx (pt a d t)) j.val (level e)
  let R := normAt B g.coeff (g.idx a) j.val (level e)
  let f := fun (n : ℤ) (y : ℝ) => g.square n j.val (level e) - y + Int.fract y
  have hf (n : ℤ) (y : ℝ) : Rel (g.square n j.val (level e)) (f n y) := by
    have h := (Rel.refl (g.square n j.val (level e) - y)).add (relFrac y).symm
    rwa [sub_add_cancel] at h
  refine ⟨_, (hf _ P).sub (hf _ R), ?_⟩
  apply combine g.hb (x:=Int.fract P) (y:=Int.fract R)
  · unfold f
    rw [add_sub_cancel_right]
    exact g.square_error _ hj (level_bound e)
  · unfold f
    rw [add_sub_cancel_right]
    exact g.square_error _ hj (level_bound e)
  have hb := g.hb
  apply cell (by have h : 0 < B := by omega
                 positivity)
  have h := congrFun (congrArg Prod.snd hp) (j,e)
  simpa only [P,R,mark,lab,hj,ite_true,U,Nat.cast_pow] using h

end
end E176.Grid
