import Conjectures.Erdos176Detect

/-!
Small congruent quantities agree exactly. This forces the coordinate
differences at the selected scale to be linear in the position.
-/
namespace E176
noncomputable section
open Finset

variable {B D : ℕ}

theorem less (hb : 10 ≤ B) {x c : ℝ} (h : (B:ℝ)^12 * |x| < 1)
    (hc : 0 ≤ c) (hu : c ≤ (B:ℝ)^2) :
    |c*x| < 1/4 ∧ (B:ℝ)^6 * |c*x| < 1/4 := by
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have h4 : (4:ℝ) ≤ (B:ℝ)^4 :=
    (by norm_num : (4:ℝ) ≤ 10^4).trans (pow_le_pow_left₀ (by norm_num) h10 _)
  have he : 4 * ((B:ℝ)^6 * |c*x|) < 1 := by
    rw [abs_mul, abs_of_nonneg hc]
    refine lt_of_le_of_lt ?_ h
    calc
      _ ≤ (B:ℝ)^4 * ((B:ℝ)^6 * ((B:ℝ)^2 * |x|)) := by gcongr
      _ = _ := by ring
  have h1 : (1:ℝ) ≤ (B:ℝ)^6 := one_le_pow₀ (by linarith)
  constructor <;> linarith [le_mul_of_one_le_left (abs_nonneg (c*x)) h1]

theorem proportional (hb : 10 ≤ B) {a : ℤ} {d p q : ℕ} (hpB : p ≤ B) (hqB : q ≤ B)
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hq : lab B (theta B D) (pt a d q) = lab B (theta B D) a) (r : Fin D) :
    (p:ℝ)*delta B D a d q 0 r = (q:ℝ)*delta B D a d p 0 r := by
  let z : Fin D := ⟨0, Nat.zero_lt_of_lt r.isLt⟩
  have h2 : B ≤ B^2 := Nat.le_self_pow (by decide) _
  have h1 := (less hb (gap_small hb hq z r) (Nat.cast_nonneg p)
    (by exact_mod_cast hpB.trans h2)).1
  have h0 := (less hb (gap_small hb hp z r) (Nat.cast_nonneg q)
    (by exact_mod_cast hqB.trans h2)).1
  apply Rel.eq
  · refine ((raw B D a d q r).nmul p).trans (Rel.trans ?_ ((raw B D a d p r).nmul q).symm)
    push_cast
    ring_nf
    exact Rel.refl _
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  change |(p:ℝ)*delta B D a d q z.val r| + |(q:ℝ)*delta B D a d p z.val r| < 1
  linarith

private theorem base_small (hb : 10 ≤ B) {x : ℝ} (hx : (B:ℝ)^6*x^2 < B) :
    (B:ℝ)*|x| < 1/4 := by
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have h3 : (16:ℝ) ≤ (B:ℝ)^3 :=
    (by norm_num : (16:ℝ) ≤ 10^3).trans (pow_le_pow_left₀ (by norm_num) h10 _)
  have hg : (B:ℝ)^3 * ((B:ℝ)^3*x^2) < B := by linarith
  have hh : 16*((B:ℝ)^3*x^2) < B := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right h3 (by positivity)) hg
  have hh' : 16*((B:ℝ)^2*x^2) < 1 :=
    lt_of_mul_lt_mul_left (a:=(B:ℝ)) (by linarith) (by positivity)
  have he : ((B:ℝ)*|x|)^2 < (1/4:ℝ)^2 := by rw [mul_pow, sq_abs]; linarith
  nlinarith

theorem both_small (hb : 10 ≤ B) {a : ℤ} {d p q s : ℕ} (hpos : 0 < p)
    (hpB : p ≤ B) (hqB : q ≤ B)
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (hq : lab B (theta B D) (pt a d q) = lab B (theta B D) a)
    (j : Fin D) (hj : j.val + j.val ≤ s)
    (hs : (B:ℝ)^6 * ((B:ℝ)^s * energy B D a d p) < B) (r : Fin D) :
    |(B:ℝ)^j.val * delta B D a d p 0 r| < 1/4 ∧
    |(B:ℝ)^j.val * delta B D a d q 0 r| < 1/4 := by
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hd : delta B D a d p 0 r ^ 2 ≤ energy B D a d p :=
    single_le_sum (f:=fun i => delta B D a d p 0 i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)
  have he : ((B:ℝ)^j.val * delta B D a d p 0 r)^2 ≤ (B:ℝ)^s * energy B D a d p := by
    rw [mul_pow, ← pow_mul, mul_two]
    exact mul_le_mul (pow_le_pow_right₀ h1 hj) hd (sq_nonneg _) (by positivity)
  have hx := base_small hb (lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity)) hs)
  refine ⟨lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) h1) hx, ?_⟩
  have h1p : (1:ℝ) ≤ p := by exact_mod_cast hpos
  refine lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) h1p) ?_
  rw [← Nat.abs_cast (R:=ℝ) p, ← abs_mul, mul_left_comm, proportional hb hpB hqB hp hq,
    mul_left_comm, abs_mul, Nat.abs_cast]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hqB) (abs_nonneg _)) hx

theorem lifted (hb : 10 ≤ B) {a : ℤ} {d p : ℕ}
    (hp : lab B (theta B D) (pt a d p) = lab B (theta B D) a)
    (j r : Fin D) (h : |(B:ℝ)^j.val * delta B D a d p 0 r| < 1/4) :
    delta B D a d p j.val r = (B:ℝ)^j.val * delta B D a d p 0 r := by
  have hg := gap_quarter hb (gap_small hb hp j r)
  apply Rel.eq
  · have e (n : ℤ) := scale B (theta B D) n 0 j.val (Nat.zero_le _) r
    simp only [Nat.sub_zero] at e
    unfold delta
    rw [mul_sub]
    exact ((e _).sub (e _)).symm
  exact lt_of_le_of_lt (abs_sub _ _) (by linarith)

end
end E176
