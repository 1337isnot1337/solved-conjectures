import Conjectures.Erdos176Rounding

/-!
Pick the first denominator separating a nonzero difference from zero.
Unlike in the fixed-length construction the step need not be a multiple
of the scale A. The lower cutoff A compensates for this denominator.
-/
namespace E176.Grid
noncomputable section
open Finset
open scoped Classical

variable {B D : ℕ} (g : Grid B D)

theorem gap_quarter (hb : 10 ≤ B) {x : ℝ} (hx : (B:ℝ)^11 * |x| < 1) : |x| < 1/4 := by
  have h : (10:ℝ) ≤ B := by exact_mod_cast hb
  have h4 : (4:ℝ) ≤ (B:ℝ)^11 := by
    exact (by norm_num : (4:ℝ) ≤ 10^11).trans (pow_le_pow_left₀ (by norm_num) h _)
  linarith [mul_le_mul_of_nonneg_right h4 (abs_nonneg x)]

private theorem first {q x D A : ℕ} (ha : 0 < A) (hq : 0 < q) (hx : A ≤ x)
    (h : 2*x < A*q^D) :
    ∃ r : Fin D, let z := (x:ℝ) / ((A:ℝ)*(q:ℝ)^(r.val+1))
                 1 ≤ 2*(q:ℝ)*z ∧ z < 1/2 := by
  have hex : ∃ n : ℕ, 2*x < A*q^n := ⟨D,h⟩
  let n := Nat.find hex
  have hs : 2*x < A*q^n := Nat.find_spec hex
  have hn : 0 < n := by
    by_contra! hn
    rw [show n = 0 by omega, pow_zero, mul_one] at hs
    omega
  have hd : n ≤ D := Nat.find_min' hex h
  let r : Fin D := ⟨n-1, by omega⟩
  have hm : A*q^r.val ≤ 2*x := le_of_not_gt (Nat.find_min hex (show r.val < n from
    Nat.sub_lt hn (by decide)))
  have hr : r.val+1 = n := Nat.sub_add_cancel hn
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨r, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity), pow_succ, one_mul]
    have hr' : (A:ℝ)*(q:ℝ)^r.val ≤ 2*x := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_right hr' hqr.le]
  rw [hr, div_lt_iff₀ (by positivity)]
  have : (2:ℝ)*x < (A:ℝ)*(q:ℝ)^n := by exact_mod_cast hs
  linarith

theorem energy_ge (hb : 10 ≤ B) {a : ℤ} {d p : ℕ}
    (hp : g.mark (pt a d p) = g.mark a)
    (hx : g.A ≤ p*d) (h : 2*(p*d) < g.A*(Q B D)^D) :
    1 ≤ (B:ℝ)^6 * ((B:ℝ)^(D^2) * g.energy a d p) := by
  have hq : 0 < Q B D := pow_pos (by omega : 0 < B) _
  obtain ⟨r, hl, hu⟩ := first g.ha hq hx h
  have hsmall := gap_quarter hb (g.gap_small hp (⟨0, Nat.zero_lt_of_lt r.isLt⟩) r)
  change |g.delta a d p 0 r| < 1/4 at hsmall
  have he := (g.raw a d p r).eq (by
    rw [abs_lt]
    have hnon : 0 ≤ ((p*d:ℕ):ℝ)/(g.A*(Q B D:ℝ)^(r.val+1)) := by positivity
    constructor <;> linarith [(abs_lt.mp hsmall).1, (abs_lt.mp hsmall).2])
  rw [← he] at hl
  have hsq : 1 ≤ (2*(Q B D:ℝ)*g.delta a d p 0 r)^2 := one_le_pow₀ hl
  have hE : g.delta a d p 0 r ^ 2 ≤ g.energy a d p :=
    single_le_sum (f:=fun i => g.delta a d p 0 i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)
  have h10 : (10:ℝ) ≤ B := by exact_mod_cast hb
  have h4 : (4:ℝ) ≤ (B:ℝ)^6 := (by norm_num : (4:ℝ) ≤ 10^6).trans
    (pow_le_pow_left₀ (by norm_num) h10 _)
  have hQ : (Q B D:ℝ)^2 ≤ (B:ℝ)^(D^2) := by
    rw [Q, Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  refine hsq.trans ?_
  rw [mul_pow, mul_pow, mul_assoc, show (2:ℝ)^2 = 4 by norm_num]
  have hE0 := (sq_nonneg _).trans hE
  gcongr

theorem energy_at (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) {a : ℤ} {d p : ℕ}
    (hp : g.mark (pt a d p) = g.mark a)
    (hx : g.A ≤ p*d) (h : 2*(p*d) < g.A*(Q B D)^D) :
    ∃ s ≤ D^2, 1 ≤ (B:ℝ)^6 * ((B:ℝ)^s * g.energy a d p) ∧
      (B:ℝ)^6 * ((B:ℝ)^s * g.energy a d p) < B := by
  have hex : ∃ s : ℕ, 1 ≤ (B:ℝ)^6 * ((B:ℝ)^s * g.energy a d p) :=
    ⟨_, g.energy_ge hb hp hx h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (g.energy_ge hb hp hx h), Nat.find_spec hex, ?_⟩
  have hb' : (10:ℝ) ≤ B := by exact_mod_cast hb
  cases hs : Nat.find hex with
  | zero =>
    rw [pow_zero, one_mul, energy, mul_sum]
    calc
      _ < ∑ _ : Fin D, (1:ℝ) := by
        have : Nonempty (Fin D) := ⟨⟨0,hd⟩⟩
        refine sum_lt_sum_of_nonempty univ_nonempty fun r _ => ?_
        have h0 : (B:ℝ)^11 * |g.delta a d p 0 r| < 1 :=
          g.gap_small hp ⟨0,hd⟩ r
        have h1 := gap_quarter hb h0
        refine lt_of_le_of_lt (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)) h0
        · exact pow_le_pow_right₀ (by linarith) (by decide)
        · rw [← sq_abs]
          nlinarith [abs_nonneg (g.delta a d p 0 r)]
      _ ≤ (B:ℝ) := by simpa using (show (D:ℝ) ≤ B by exact_mod_cast hdb)
  | succ t =>
    have hl := lt_of_not_ge (Nat.find_min hex (show t < Nat.find hex by omega))
    rw [pow_succ _ t]
    linarith [mul_lt_mul_of_pos_right hl (show (0:ℝ) < B by linarith)]

end
end E176.Grid
