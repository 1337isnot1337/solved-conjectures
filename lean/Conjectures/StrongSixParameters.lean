import Conjectures.StrongSixImages

/-!
# A field-size bound for the slope construction

Both floors are specified by integer powers. Once the digit base is
sufficiently large compared with the dimensions, the parameter range
lies between its (4k−4)-th and (4k−3)-rd powers. These inequalities
suffice for the digit capacities and all the tests for the random table.
-/

namespace StrongSixShift
open Finset Matrix
open scoped Classical
noncomputable section

private def tests (k : ℕ) := k*((k+1)*(4*k)+((2*k-1)*k^4+k))+k

private def baseMin (k r : ℕ) :=
  2^(4*k) + 2*k^6 + 2*tests k + r*((k-1)*k^6) + 32

/-- To lose at most a fraction 1/r of the ambient count, it suffices
that the field order is at least this integer. -/
def fieldBound (k r : ℕ) := baseMin k r ^ (4*k)

private theorem floor_root (x n : ℕ) (hn : 0 < n) :
    ∃ y : ℕ, y^n ≤ x ∧ x < (y+1)^n := by
  have some : ∃ y : ℕ, x < (y+1)^n :=
    ⟨x,(Nat.lt_succ_self x).trans_le (Nat.le_self_pow hn.ne' _)⟩
  refine ⟨Nat.find some,?_,Nat.find_spec some⟩
  cases he : Nat.find some with
  | zero => simp [zero_pow hn.ne']
  | succ i => exact le_of_not_gt (Nat.find_min some (show i < Nat.find some by omega))

variable {k p a b r : ℕ}

private theorem base_parts (big : baseMin k r ≤ b) :
    32 ≤ b ∧ 2*k^6 < b ∧ 2^(4*k) ≤ b ∧ 2*tests k ≤ b ∧ r*((k-1)*k^6) ≤ b := by
  unfold baseMin at big
  generalize 2^(4*k) = n at big ⊢
  omega

private theorem box (hk : 32 ≤ k) (big : baseMin k r ≤ b)
    (ha : a^k ≤ p^(k-1)) (ha' : p^(k-1) < (a+1)^k)
    (hb : b^(4*k) ≤ p) (hb' : p < (b+1)^(4*k)) :
    b^(4*(k-1)) ≤ a ∧ a ≤ b^(4*(k-1)+1) ∧ p ≤ b^(4*k+1) := by
  have hb₀ : 1 ≤ b := (by decide : 1 ≤ 32).trans (base_parts big).1
  have bound (i : ℕ) (hi : i ≤ 4*k) : (b+1)^i ≤ b^(i+1) := by
    have hh : 2^i ≤ b := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans (base_parts big).2.2.1
    calc
      _ ≤ (2*b)^i := Nat.pow_le_pow_left (by omega) _
      _ = 2^i*b^i := mul_pow _ _ _
      _ ≤ b*b^i := Nat.mul_le_mul_right _ hh
      _ = _ := (pow_succ' b i).symm
  have lower : (b^(4*(k-1)))^k ≤ p^(k-1) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hb _)
    rw [← pow_mul,← pow_mul,show 4*(k-1)*k = 4*k*(k-1) by ac_rfl]
  have upper : a^k ≤ ((b+1)^(4*(k-1)))^k := by
    refine ha.trans ((Nat.pow_le_pow_left hb'.le _).trans_eq ?_)
    rw [← pow_mul,← pow_mul,show 4*k*(k-1) = 4*(k-1)*k by ac_rfl]
  have hk' : k ≠ 0 := by omega
  refine ⟨?_,le_trans ?_ (bound (4*(k-1)) (by omega)),hb'.le.trans (bound _ le_rfl)⟩
  · exact Nat.le_of_lt_succ (lt_of_not_ge fun h =>
      (lower.trans_lt ha').not_ge (Nat.pow_le_pow_left h _))
  exact le_of_not_gt fun h => upper.not_gt (Nat.pow_lt_pow_left h hk')

private theorem capacities (hk : 32 ≤ k) (big : baseMin k r ≤ b)
    (alo : b^(4*(k-1)) ≤ a) (ahi : a ≤ b^(4*(k-1)+1)) (hb : b^(4*k) ≤ p) :
    b ≤ a ∧ a ≤ b^(4*k) ∧ (k-1)*a^2 < b^(2*(4*k)) ∧ 2*k^6*(a*b^2) < p := by
  have hm : 2*k^6 < b := (base_parts big).2.1
  have hb₀ : 0 < b := by omega
  have hk' : k-1 < b := by have := Nat.le_self_pow (by decide : 6 ≠ 0) k; omega
  have ha : b ≤ a := (Nat.le_self_pow (by omega : 4*(k-1) ≠ 0) b).trans alo
  have ha₀ : 0 < a := hb₀.trans_le ha
  refine ⟨ha,ahi.trans (Nat.pow_le_pow_right hb₀ (by omega)),?_,?_⟩
  · calc
      _ < b*a^2 := Nat.mul_lt_mul_of_pos_right hk' (pow_pos ha₀ _)
      _ ≤ b*(b^(4*(k-1)+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ahi _)
      _ ≤ _ := by rw [← pow_mul,← pow_succ']; exact Nat.pow_le_pow_right hb₀ (by omega)
  · calc
      _ < b*(a*b^2) := Nat.mul_lt_mul_of_pos_right hm (Nat.mul_pos ha₀ (pow_pos hb₀ _))
      _ ≤ b*(b^(4*(k-1)+1)*b^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ahi)
      _ = b^(4*k) := by rw [← pow_add,← pow_succ',show 4*(k-1)+1+2+1 = 4*k by omega]
      _ ≤ p := hb

/-- The zero-tail threshold of Lemma 2. -/
def zeroRate (k p : ℕ) := (p : ℝ)^((-1 : ℝ) / ((8*k : ℕ) : ℝ))

private theorem zeroRate_spec (hk : 32 ≤ k) (hp : 0 < p) :
    0 ≤ zeroRate k p ∧ zeroRate k p ≤ 1 ∧
      zeroRate k p ^ (8*k) = (p : ℝ)⁻¹ := by
  have h : (1:ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have h' := zero_lt_one.trans_le h
  have ht : (0:ℝ) < ((8*k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold zeroRate
  refine ⟨Real.rpow_nonneg h'.le _, Real.rpow_le_one_of_one_le_of_nonpos h
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le),?_⟩
  rw [← Real.rpow_mul_natCast h'.le,div_mul_cancel₀ _ ht.ne',Real.rpow_neg_one]

private theorem carry_test (hk : 32 ≤ k) (hp : 0 < p) (big : baseMin k r ≤ b)
    (hb : p < (b+1)^(4*k)) : 4 ≤ b*zeroRate k p := by
  have hb' : 32 ≤ b := (base_parts big).1
  have eq : 4^ (8*k) * p ≤ b^(8*k) := by
    have h : 16*(b+1) ≤ b^2 := by nlinarith
    calc
      _ ≤ 4^(8*k)*(b+1)^(4*k) := Nat.mul_le_mul_left _ hb.le
      _ = (16*(b+1))^(4*k) := by
        rw [mul_pow,show 16 = 4^2 by decide,← pow_mul,show 2*(4*k) = 8*k by omega]
      _ ≤ (b^2)^(4*k) := Nat.pow_le_pow_left h _
      _ = _ := by rw [← pow_mul,show 2*(4*k) = 8*k by omega]
  have hr := zeroRate_spec hk hp
  by_contra! bad
  have hpow := pow_lt_pow_left₀ bad
    (mul_nonneg (Nat.cast_nonneg _) hr.1) (show 8*k ≠ 0 by omega)
  rw [mul_pow,hr.2.2,← div_eq_mul_inv,div_lt_iff₀ (Nat.cast_pos.mpr hp)] at hpow
  exact hpow.not_ge (by exact_mod_cast eq)

private theorem samples (hk : 32 ≤ k) (hb : 0 < b) (alo : b^(4*(k-1)) ≤ a)
    (hupper : p ≤ b^(4*k+1)) : p^(k+4) ≤ (a^(k-1))^2 := by
  have he : (4*k+1)*(k+4) ≤ 4*(k-1)*((k-1)*2) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 32+n-1 = 31+n by omega]
    ring_nf
    omega
  calc
    _ ≤ (b^(4*k+1))^(k+4) := Nat.pow_le_pow_left hupper _
    _ ≤ (b^(4*(k-1)))^((k-1)*2) := by rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right hb he
    _ ≤ a^((k-1)*2) := Nat.pow_le_pow_left alo _
    _ = _ := pow_mul _ _ _

private theorem table_test (hk : 32 ≤ k) (hp : 0 < p) (ht : 2*tests k ≤ p)
    (hs : p^(k+4) ≤ (a^(k-1))^2) :
    (p : ℝ)^tests k ≤ Real.exp ((a : ℝ)^(k-1) *
      min (zeroRate k p) (1 / Real.sqrt ((p : ℝ)^k)) / 2) := by
  have hp' : (1:ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have h₀ := zero_lt_one.trans_le hp'
  have hr := zeroRate_spec hk hp
  have root : (p : ℝ) ≤ Real.sqrt ((p : ℝ)^k) :=
    Real.le_sqrt_of_sq_le (pow_le_pow_right₀ hp' (by omega))
  have hmin : 1 / Real.sqrt ((p : ℝ)^k) ≤ zeroRate k p := by
    refine (one_div_le_one_div_of_le h₀ root).trans ?_
    rw [one_div,← hr.2.2]
    exact pow_le_of_le_one hr.1 hr.2.1 (by omega)
  have hk' : (p : ℝ)^2 * Real.sqrt ((p : ℝ)^k) ≤ (a : ℝ)^(k-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (pow_nonneg h₀.le _),← pow_mul,← pow_add,
      show 2*2+k = k+4 by omega]
    exact_mod_cast hs
  rw [min_eq_right hmin,mul_one_div]
  calc
    _ ≤ Real.exp (p : ℝ) ^ tests k :=
      pow_le_pow_left₀ h₀.le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      have hreal : 2*(tests k : ℝ) ≤ p := by exact_mod_cast ht
      refine le_trans ?_ ((le_div_iff₀ (h₀.trans_le root)).mpr hk')
      nlinarith only [mul_le_mul_of_nonneg_right hreal h₀.le]

private theorem power_gap (a n : ℕ) :
    (a+1)^(n+1) ≤ (a+1)*a^n + n*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t := Nat.mul_le_mul_right (a+1) ih
    have h := Nat.mul_le_mul_right (a+1) (Nat.pow_le_pow_left (Nat.le_succ a) n)
    simp only [pow_succ] at t ⊢
    nlinarith only [t,h]

private theorem near_full {e a r N s : ℕ} (hr : r*e ≤ a)
    (h0 : N*a^e ≤ s*(a+1)^e) : r*N ≤ r*s + N := by
  have hr' : r * (a+1)^e ≤ r*a^e + (a+1)^e := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
    have hh := Nat.mul_le_mul_left r (power_gap a e)
    have hh₂ := Nat.mul_le_mul_right ((a+1)^e) hr
    rw [pow_succ] at hh
    nlinarith only [hh,hh₂,Nat.zero_le ((a+1)^e)]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.succ_pos a) e)
  nlinarith only [Nat.mul_le_mul_left N hr', Nat.mul_le_mul_left r h0]

set_option maxHeartbeats 600000 in
/-- The separating slopes of Lemma 2 with the uniform incidence estimate
of §3. For every positive r the size loss is at most N/r. -/
theorem prime_family (M H U F : Type) [Field F] [Fintype F] [Fintype H] [Fintype U] [Fintype M]
    {k p r : ℕ} [CharP F p] (hp : Fintype.card F = p)
    (hk : 32 ≤ k) (hk' : Fintype.card (Option H) = k)
    (hm : Fintype.card M = k^6) (hu : Fintype.card U = (2*k-1)*k^4+k)
    (large : fieldBound k r ≤ p) :
    let N := matrixSize (Option H) (M ⊕ Option H) F
    let Q := matrixSize (Option H) (Blocks H (4*k) ⊕ U) F
    ∃ C : Finset (Matrix (M ⊕ Option H) (Blocks H (4*k) ⊕ U) F),
      Separates (Option H) (C : Set (Matrix (M ⊕ Option H) (Blocks H (4*k) ⊕ U) F)) ∧
      C.card ≤ N ∧ r*N ≤ r*C.card + N ∧
      ∀ (f : Matrix (Option H) (M ⊕ Option H) F → Matrix (Option H) (Blocks H (4*k) ⊕ U) F)
        (g : Matrix (M ⊕ Option H) (Blocks H (4*k) ⊕ U) F → Matrix (Option H) (Blocks H (4*k) ⊕ U) F)
        (A : Finset (Matrix (Option H) (M ⊕ Option H) F)) (B : Finset _), B ⊆ C →
        |(incidences f g A B : ℝ) - (A.card : ℝ)*B.card / Q| ≤ (N:ℝ)^2/(p*(Q:ℝ)) := by
  intro N Q
  have hk0 : 0 < k := by omega
  have hd : Fintype.card H = k-1 := by rw [Fintype.card_option] at hk'; omega
  let : Nonempty H := Fintype.card_pos_iff.mp (by omega)
  let : Nonempty M := Fintype.card_pos_iff.mp (by rw [hm]; exact pow_pos hk0 _)
  obtain ⟨a,ha,ha'⟩ := floor_root (p^(k-1)) k hk0
  obtain ⟨b,hb,hb'⟩ := floor_root p (4*k) (by omega)
  have big : baseMin k r ≤ b := Nat.le_of_lt_succ (lt_of_not_ge fun h =>
      (large.trans_lt hb').not_ge (Nat.pow_le_pow_left h _))
  obtain ⟨b32,_,_,ht,hr⟩ := base_parts big
  obtain ⟨alo,ahi,up⟩ := box hk big ha ha' hb hb'
  obtain ⟨ba,hc,he,hn⟩ := capacities hk big alo ahi hb
  have hbp : b ≤ p := (Nat.le_self_pow (by omega : 4*k≠0) b).trans hb
  have hap := hc.trans hb
  have hp0 : 0 < p := by omega
  have hρ := (zeroRate_spec hk hp0).1
  have hcarry := carry_test hk hp0 big hb'
  have hcoord : 2 ≤ a * zeroRate k p :=
    (by norm_num : (2:ℝ) ≤ 4).trans (hcarry.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ba) hρ))
  have htest := table_test hk hp0 (ht.trans hbp) (samples hk (by omega) alo up)
  have hN : N = p^(k*(k^6+k)) := by
    unfold N
    rw [matrixSize_eq, Fintype.card_sum,hp,hk',hm]
  obtain ⟨hsize,hlow⟩ := slope_size_bounds (k:=k) (m:=k^6)
    (u:=Fintype.card U) hk0 rfl hu ha ha'.le
  have hcount : a^(Fintype.card H * Fintype.card M) * p^((Fintype.card H+1)*Fintype.card U) ≤ N := by
    rw [hd,hm,hN,Nat.sub_add_cancel hk0]
    exact hsize
  have small := signed_projection_sum H U F hk hk' hu
  rw [hp] at small
  obtain ⟨C,hsep,hcard,hinc⟩ := choose_family M H U F hp (by omega) (zeroRate k p)
    hρ (by omega : 0<a) hap (by omega : 0<b) hbp (by omega : 0<4*k) hcoord hcarry
    (by exact_mod_cast hc) (by rw [hd]; exact_mod_cast he) (by rw [hm]; exact_mod_cast hn)
    (by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sum,block_count,hk',hd,hu,Nat.cast_pow]
      exact htest)
    hcount (by rw [hm]; exact small)
  refine ⟨C,hsep,hcard.trans_le hcount,?_,hinc⟩
  rw [hcard,hd,hm,hN,Nat.sub_add_cancel hk0]
  exact near_full (hr.trans ba) hlow

end
end StrongSixShift
