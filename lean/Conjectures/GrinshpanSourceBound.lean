import Conjectures.GrinshpanSource
import Conjectures.GrinshpanKoebe
import Conjectures.GrinshpanInitial

namespace Grinshpan.Flow
open Finset PowerSeries
noncomputable section

/-- The sum of the positive powers of a series with zero constant coefficient. -/
def positivePowers {R : Type} [CommRing R] (H : PowerSeries R) : PowerSeries R :=
  mk fun n => coeff n (∑ k ∈ range n, H^(k+1))

section
variable {R : Type} [CommRing R] {H : PowerSeries R}

private theorem truncate_powers (hz : constantCoeff H = 0) {n m : ℕ} (hm : n ≤ m) :
    coeff n (positivePowers H) = coeff n (∑ k ∈ range m, H^(k+1)) := by
  induction m,hm using Nat.le_induction with
  | base => rw [positivePowers,coeff_mk]
  | succ m hm ih => rw [sum_range_succ,map_add,power_zero hz (by omega),add_zero,ih]

private theorem geometric (hz : constantCoeff H = 0) :
    positivePowers H = H + H * positivePowers H := by
  ext n
  have hmul : coeff n (H * positivePowers H) =
      coeff n (H * ∑ k ∈ range n, H^(k+1)) := by
    rw [coeff_mul,coeff_mul]
    refine sum_congr rfl fun ij hij => ?_
    have he := mem_antidiagonal.mp hij
    rw [truncate_powers hz (show ij.2 ≤ n by omega)]
  rw [map_add,hmul,← map_add,truncate_powers hz (Nat.le_succ n),sum_range_succ',
    zero_add,pow_one,add_comm H,mul_sum]
  simp only [pow_succ']

private theorem grouped {l a : R} {E : PowerSeries R}
    (hz : constantCoeff H = 0) (hr : H = C l * X + X * (C a + E) * H) :
    positivePowers H = C l * X + X * (C (a+l) * positivePowers H + E * positivePowers H) := by
  rw [map_add]
  linear_combination (1-X*(C a+E)) * geometric hz + (1+positivePowers H) * hr

end

private abbrev totals := positivePowers positiveInverse

private theorem koebe_rec :
    totals = X + X * (C (3:ℝ) * totals + positiveInverse * totals) := by
  have hc : 1 + positiveInverse = cat := by
    rw [positiveInverse,mul_comm,add_comm,cat_eq]
  have ht : positiveInverse = C 1 * X + X * (C (2:ℝ) + positiveInverse) * positiveInverse := by
    calc
      _ = X * (1 + positiveInverse)^2 := by rw [hc]; rfl
      _ = _ := by rw [map_one,map_ofNat]; ring
  simpa [show (2:ℝ)+1 = 3 by norm_num] using grouped (by simp [positiveInverse]) ht

private def tailMass (p k : ℕ) :=
  ((2*p-1).factorial:ℝ) / (((p-1-k).factorial:ℝ) * ((p+k).factorial:ℝ))

private theorem step_mass {p k : ℕ} (hk : k+1 < p) :
    tailMass p k = coeff p (positiveInverse^(k+1)) + tailMass p (k+1) := by
  rw [reflected_power (by omega) (by omega),reflected,tailMass,tailMass,
    show p-(k+1) = p-1-k by omega,show p+(k+1)=p+k+1 by omega,
    show p-1-k = p-1-(k+1)+1 by omega,Nat.factorial_succ (p-1-(k+1)),Nat.factorial_succ (p+k)]
  have ha := factorial_pos (p-1-(k+1))
  have hb := factorial_pos (p+k)
  have hx : ((p-1-(k+1)+1:ℕ):ℝ) + (k+1:ℕ) = p := by exact_mod_cast (by omega : p-1-(k+1)+1+(k+1)=p)
  push_cast at hx ⊢
  field_simp
  linear_combination -hx

private theorem mass_zero {p : ℕ} (hp : 0 < p) :
    tailMass p 0 = (p.centralBinom : ℝ) / 2 := by
  have hb : (p.centralBinom:ℝ) * p.factorial * p.factorial = (2*p).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show p ≤ 2*p by omega)
    rw [show 2*p-p = p by omega] at h
    exact_mod_cast h
  have hx (n : ℕ) (hn : 0 < n) : (n.factorial:ℝ) = n * ((n-1).factorial:ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred hn.ne' |>.symm
  rw [hx (2*p) (by omega),hx p hp] at hb
  have ha := factorial_pos (p-1)
  have hy : (0:ℝ) < p := by exact_mod_cast hp
  rw [tailMass,Nat.sub_zero,Nat.add_zero,hx p hp]
  push_cast at hb
  field_simp
  apply mul_left_cancel₀ hy.ne'
  linear_combination -hb

private theorem mass_eq (n : ℕ) :
    coeff (n+1) totals = ((n+1).centralBinom:ℝ)/2 := by
  have aux (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range k, coeff (n+1) (positiveInverse^(i+1)) + tailMass (n+1) k =
        tailMass (n+1) 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,add_assoc,← step_mass (by omega),ih (by omega)]
  have ht : tailMass (n+1) n = 1 := by
    rw [tailMass,show 2*(n+1)-1 = n+1+n by omega,show n+1-1-n=0 by omega]
    simp [Nat.factorial_ne_zero]
  rw [← mass_zero (by omega),← aux n le_rfl,ht,totals,positivePowers,coeff_mk,map_sum,
    sum_range_succ,power_diag (by simp [positiveInverse])]
  simp [positiveInverse,cat_const]

private theorem source_ratio {b z D q : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hq : 3 ≤ q) (hd : 0 ≤ D) (he : 9 - z^2 = 2 * D)
    (hs : q*b + (3-z) ≤ q) :
    b ≤ 1 ∧ b^2*D ≤ (3*q/2)*(1-b^2) := by
  have hz3 : z ≤ 3 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have h1 : 0 ≤ 1-b^2 := by nlinarith
  have h2 : 9-z^2 ≤ 3*q*(1-b^2) := by
    rcases le_total (3*b) z with h|h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hq) h1]
    have ht := mul_le_mul (show 3-z ≤ q*(1-b) by linarith) (show 3+z ≤ 3*(1+b) by linarith)
        (by linarith) (by linarith)
    linarith
  exact ⟨hb1,by nlinarith [mul_nonneg h1 hd]⟩

variable {A l : ℂ} {E H : PowerSeries ℂ}

private theorem source_step (hA : ‖A‖ ≤ 1) (hl : ‖l‖ = 1) (hE : Major E positiveInverse)
    (hr : H = C l * X + X * (C (2*A) + E) * H) (n : ℕ) :
    ‖coeff (n+1) (positivePowers H)‖ + (3-‖2*A+l‖)*coeff n totals ≤ coeff (n+1) totals := by
  have hz : constantCoeff H = 0 := by rw [hr]; simp
  have hrec := grouped hz hr
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs (j : ℕ) (hj : j ≤ n) : ‖coeff j (positivePowers H)‖ ≤ coeff j totals := by
      cases j with
      | zero => simp [totals,positivePowers]
      | succ j =>
        have z : ‖2*A+l‖ ≤ 3 := by
          exact (norm_add_le _ _).trans (by rw [norm_mul,hl];norm_num;linarith)
        have hn : 0 ≤ coeff j totals := by
          cases j with
          | zero => simp [totals,positivePowers]
          | succ j => rw [mass_eq]; positivity
        exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr z) hn)).trans (ih j (by omega))
    have hm : ‖coeff n (E * positivePowers H)‖ ≤ coeff n (positiveInverse * totals) := by
      rw [coeff_mul,coeff_mul]
      refine norm_sum_le_of_le _ fun ij hij => ?_
      have := mem_antidiagonal.mp hij
      rw [norm_mul]
      exact mul_le_mul (hE _) (hs _ (by omega)) (norm_nonneg _) (hE.nn _)
    have hb : ‖coeff (n+1) (C l * X)‖ ≤ coeff (R:=ℝ) (n+1) X := by
      rw [coeff_C_mul,norm_mul,hl,one_mul,coeff_X,coeff_X]
      split <;> simp
    have ht := congrArg (coeff (n+1)) koebe_rec
    rw [map_add,coeff_succ_X_mul,map_add,coeff_C_mul] at ht
    rw [hrec,map_add,coeff_succ_X_mul,map_add,coeff_C_mul n,ht]
    have hmul := mul_le_mul_of_nonneg_left (hs n le_rfl) (norm_nonneg (2*A+l))
    have hnorm (a b c : ℂ) : ‖a + (b+c)‖ ≤ ‖a‖+(‖b‖+‖c‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    refine (add_le_add (hnorm _ _ _) le_rfl).trans ?_
    rw [norm_mul]
    linarith

/-- The coefficient sum B in (4), with k running from 1 through p. -/
def sourceCoeff (l : ℂ) (H : PowerSeries ℂ) (p : ℕ) : ℂ :=
  (∑ k ∈ range p, l^(k+1) * coeff p (H^(k+1))) / ((p.centralBinom:ℂ)/2)

private theorem source_norm (p : ℕ) :
    ‖sourceCoeff l H p‖ * ((p.centralBinom:ℝ)/2) =
    ‖coeff p (positivePowers (C l * H))‖ := by
  rw [sourceCoeff,norm_div,norm_div,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num,
    div_mul_cancel₀ _ (by have := Nat.centralBinom_pos p; positivity),positivePowers,coeff_mk,map_sum]
  simp only [mul_pow,← map_pow,coeff_C_mul]

private theorem source_three (hA : ‖A‖ ≤ 1) (hl : ‖l‖ = 1) (hE : Major E positiveInverse)
    (hr : C l * H = C l * X + X * (C (2*A) + E) * (C l * H)) :
    Source 3 l (sourceCoeff l H 3) A := by
  have hz : constantCoeff (C l * H) = 0 := by rw [hr]; simp
  have hE0 : coeff 0 E = 0 := norm_le_zero_iff.mp (by simpa [positiveInverse] using hE 0)
  have hE1 : ‖coeff 1 E‖ ≤ 1 := by simpa [positiveInverse,cat_const] using hE 1
  apply cubic hA hl hE1
  let S := positivePowers (C l * H)
  have hc (n : ℕ) : coeff (n+1) S = (if n = 0 then l else 0) + ((2*A+l) * coeff n S +
      ∑ j ∈ range (n+1), coeff j E * coeff (n-j) S) := by
    have e := congrArg (coeff (n+1)) (grouped hz hr)
    rw [map_add,coeff_C_mul,coeff_X,coeff_succ_X_mul,map_add,coeff_C_mul,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
    simpa only [Nat.succ_inj,mul_ite,mul_one,mul_zero] using e
  have h0 : coeff 0 S = 0 := by simp [S,positivePowers]
  have h1 := hc 0
  simp [h0] at h1
  have h2 := hc 1
  simp [sum_range_succ,h0,h1,hE0] at h2
  have h3 := hc 2
  simp [sum_range_succ,h0,h1,h2,hE0] at h3
  have hm : (3:ℕ).centralBinom = 20 := by decide
  rw [sourceCoeff,hm,show (∑ k ∈ range 3, l^(k+1) * coeff 3 (H^(k+1))) = coeff 3 S by
    simp only [S,positivePowers,coeff_mk,map_sum,mul_pow,← map_pow,coeff_C_mul],h3]
  push_cast
  ring

/-- Assume the reciprocal tail bound from the linear-index argument:
1 - X/H = 2 A X + X E with E majorized by the positive Koebe inverse.
Then the grouped expansion gives the source estimate for every p ≥ 3. -/
theorem source_bound {p : ℕ} (hp : 3 ≤ p) (hA : ‖A‖ ≤ 1) (hl : ‖l‖ = 1)
    (hr : H = X + X * (C (2*A) + E) * H) (hE : Major E positiveInverse) :
    Source p l (sourceCoeff l H p) A := by
  have hrec : C l * H = C l * X + X * (C (2*A) + E) * (C l * H) := by
    linear_combination C l * hr
  by_cases h3 : p = 3
  · subst p; exact source_three hA hl hE hrec
  obtain _|n := p
  · omega
  have hs := source_step hA hl hE hrec n
  have ht : coeff n totals = (n.centralBinom:ℝ)/2 := by
    obtain _|n := n
    · omega
    exact mass_eq n
  rw [ht,mass_eq,← source_norm] at hs
  let q : ℝ := 2*(2*n+1)/(n+1)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hq : 3 ≤ q := by unfold q; rw [le_div_iff₀ (by positivity)]; linarith
  have hmul : ((n+1).centralBinom:ℝ)/2 = q * ((n.centralBinom:ℝ)/2) := by
    have he : ((n:ℝ)+1) * (n+1).centralBinom = 2*(2*(n:ℝ)+1) * n.centralBinom :=
      by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    unfold q
    field_simp
    linarith
  rw [hmul] at hs
  have hgain : q * ‖sourceCoeff l H (n+1)‖ + (3 - ‖2*A+l‖) ≤ q := by
    apply le_of_mul_le_mul_right _ (show 0 < (n.centralBinom:ℝ)/2 by have := Nat.centralBinom_pos n; positivity)
    linarith
  have hd : 0 ≤ distance l A := by
    unfold distance
    nlinarith [norm_nonneg A,sq_nonneg ‖l-A‖]
  have hg : (Scalar.source (n+1):ℝ) = 3*q/2 := by
    rw [Scalar.source,ite_eq_right (by omega),Scalar.invGamma,
      show 2*(n+1)-1 = 2*n+1 by omega]
    unfold q
    push_cast
    ring
  rw [Source,hg,deficit]
  exact source_ratio (norm_nonneg _) (norm_nonneg _) hq hd (distance_eq hl A) hgain

end
end Grinshpan.Flow
