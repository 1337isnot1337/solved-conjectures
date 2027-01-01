import Conjectures.PythagoreanAverages.FiniteValues
import Conjectures.PythagoreanAverages.Periodic
import Conjectures.PythagoreanAverages.PretProgression

/-!
# Pythagorean averages: periodic models for phases near Dirichlet characters

A phase that agrees with a Dirichlet character outside a sparse set of primes is approximated by
periodic functions of bounded valuations.  Hence the averages of two such phases over the integer
triangles converge.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology
open scoped ComplexConjugate

/-- The part of an integer composed of primes up to `M`. -/
def smooth (M z : ℕ) : ℕ := ∏ p ∈ Nat.primesLE M, p ^ z.factorization p

theorem smooth_pos (M z : ℕ) : 0 < smooth M z :=
  prod_pos fun _ hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _

theorem smooth_factorization {M z p : ℕ} (hp : p.Prime) :
    (smooth M z).factorization p = if p ≤ M then z.factorization p else 0 := by
  rw [smooth, Nat.factorization_prod fun q hq => (pow_pos (Nat.mem_primesLE.mp hq).2.pos _).ne',
    Finset.sum_apply']
  have h : ∀ q ∈ Nat.primesLE M, (q ^ z.factorization q).factorization p =
      if p = q then z.factorization q else 0 := fun q hq => by
    rw [(Nat.mem_primesLE.mp hq).2.factorization_pow, Finsupp.single_apply]
    by_cases h : p = q
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [sum_congr rfl h, sum_ite_eq]
  simp [Nat.mem_primesLE, hp]

theorem smooth_dvd {M z : ℕ} (hz : 0 < z) : smooth M z ∣ z := by
  rw [← (Nat.factorization_le_iff_dvd (smooth_pos M z).ne' hz.ne')]
  intro p
  by_cases hp : p.Prime
  · rw [smooth_factorization hp]; split_ifs <;> omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- A phase and a character that agree at the prime factors of an integer agree at the integer. -/
theorem phase_eq_char {ξ : Phase} {k : ℕ} (χ : DirichletCharacter ℂ k) {r : ℕ} :
    0 < r → (∀ p : ℕ, p.Prime → p ∣ r → (ξ (pr p) : ℂ) = χ (p : ZMod k)) →
      (ξ (pr r) : ℂ) = χ (r : ZMod k) := by
  induction r using induction_on_primes with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _ _; rw [pr_one, map_one, Nat.cast_one, map_one]; rfl
  | prime_mul p a hp ih =>
    intro hpos h
    have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
    rw [pr_mul hp.pos ha, map_mul, Circle.coe_mul, h p hp (dvd_mul_right _ _),
      ih ha fun p' hp' hd => h p' hp' (hd.mul_left p), Nat.cast_mul, map_mul]

open scoped Classical in
/-- The periodic model of a phase: the character at the part without small primes times the values
at the small primes, cut off at large valuations. -/
def charModel (ξ : Phase) {k : ℕ} (χ : DirichletCharacter ℂ k) (M K z : ℕ) : ℂ :=
  if ∀ p ∈ Nat.primesLE M, ¬ p ^ K ∣ z then
    χ ((z / smooth M z : ℕ) : ZMod k) * ∏ p ∈ Nat.primesLE M, (ξ (pr p) : ℂ) ^ z.factorization p
  else 0

theorem norm_charModel_le (ξ : Phase) {k : ℕ} (χ : DirichletCharacter ℂ k) (M K z : ℕ) :
    ‖charModel ξ χ M K z‖ ≤ 1 := by
  unfold charModel
  split_ifs
  · rw [norm_mul, norm_prod, prod_eq_one fun p _ => by rw [norm_pow, norm_phase, one_pow], mul_one]
    exact DirichletCharacter.norm_le_one χ _
  · rw [norm_zero]; exact zero_le_one

/-- The model is exact when all small valuations are small and the phase agrees with the
character at the large prime factors. -/
theorem charModel_eq {ξ : Phase} {k : ℕ} (χ : DirichletCharacter ℂ k) {M K z : ℕ} (hz : 0 < z)
    (h1 : ∀ p ∈ Nat.primesLE M, ¬ p ^ K ∣ z)
    (h2 : ∀ p : ℕ, p.Prime → M < p → p ∣ z → (ξ (pr p) : ℂ) = χ (p : ZMod k)) :
    charModel ξ χ M K z = ξ (pr z) := by
  unfold charModel
  rw [ite_eq_left h1]
  have hd := smooth_dvd (M := M) hz
  have hr : 0 < z / smooth M z := Nat.div_pos (Nat.le_of_dvd hz hd) (smooth_pos M z)
  rw [← phase_eq_char (ξ := ξ) χ hr fun p hp hdiv => h2 p hp ?_ (hdiv.trans (Nat.div_dvd_of_dvd hd))]
  · conv_rhs => rw [← Nat.div_mul_cancel hd]
    rw [pr_mul hr (smooth_pos M z), map_mul, Circle.coe_mul]
    congr 1
    rw [smooth, pr_prod _ _ fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _, map_prod,
      coe_circle_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [pr_pow (Nat.mem_primesLE.mp hp).2.pos, map_pow, Circle.coe_pow]
  · by_contra hle
    have h3 := (hp.dvd_iff_one_le_factorization hr.ne').mp hdiv
    rw [Nat.factorization_div hd, Finsupp.tsub_apply, smooth_factorization hp,
      ite_eq_left (not_lt.mp hle)] at h3
    omega

/-- The period of the model. -/
def modelPeriod (k M K : ℕ) : ℕ := k * ∏ p ∈ Nat.primesLE M, p ^ K

theorem modelPeriod_pos {k : ℕ} (hk : 0 < k) (M K : ℕ) : 0 < modelPeriod k M K :=
  Nat.mul_pos hk (prod_pos fun _ hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _)

/-- The model depends only on the residue class modulo its period. -/
theorem charModel_congr (ξ : Phase) {k : ℕ} (χ : DirichletCharacter ℂ k) {M K z z' : ℕ}
    (h : z ≡ z' [MOD modelPeriod k M K]) : charModel ξ χ M K z = charModel ξ χ M K z' := by
  have hpow : ∀ p ∈ Nat.primesLE M, ∀ j ≤ K, (p ^ j ∣ z ↔ p ^ j ∣ z') := by
    intro p hp j hj
    have h1 : p ^ j ∣ modelPeriod k M K :=
      (pow_dvd_pow p hj).trans ((dvd_prod_of_mem (fun p => p ^ K) hp).mul_left k)
    exact (h.of_dvd h1).dvd_iff dvd_rfl
  have hcond : (∀ p ∈ Nat.primesLE M, ¬ p ^ K ∣ z) ↔ ∀ p ∈ Nat.primesLE M, ¬ p ^ K ∣ z' :=
    forall₂_congr fun p hp => not_congr (hpow p hp K le_rfl)
  unfold charModel
  by_cases h1 : ∀ p ∈ Nat.primesLE M, ¬ p ^ K ∣ z
  swap
  · rw [ite_eq_right h1, ite_eq_right (hcond.not.mp h1)]
  have h1' := hcond.mp h1
  rw [ite_eq_left h1, ite_eq_left h1']
  have hval : ∀ p ∈ Nat.primesLE M, z.factorization p = z'.factorization p := by
    intro p hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    have hz : z ≠ 0 := fun h0 => h1 p hp (h0 ▸ dvd_zero _)
    have hz' : z' ≠ 0 := fun h0 => h1' p hp (h0 ▸ dvd_zero _)
    have h2 : z.factorization p < K := by
      by_contra hcon
      exact h1 p hp ((hp'.pow_dvd_iff_le_factorization hz).mpr (not_lt.mp hcon))
    have h3 : z'.factorization p < K := by
      by_contra hcon
      exact h1' p hp ((hp'.pow_dvd_iff_le_factorization hz').mpr (not_lt.mp hcon))
    refine le_antisymm ?_ ?_
    · exact (hp'.pow_dvd_iff_le_factorization hz').mp
        ((hpow p hp _ h2.le).mp (Nat.ordProj_dvd z p))
    · exact (hp'.pow_dvd_iff_le_factorization hz).mp
        ((hpow p hp _ h3.le).mpr (Nat.ordProj_dvd z' p))
  have hs : smooth M z = smooth M z' := prod_congr rfl fun p hp => by rw [hval p hp]
  rw [prod_congr rfl fun p hp => by rw [hval p hp], hs]
  congr 2
  have hsK : smooth M z' ∣ ∏ p ∈ Nat.primesLE M, p ^ K := by
    refine prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_
    have hp' := (Nat.mem_primesLE.mp hp).2
    have hz' : z' ≠ 0 := fun h0 => h1' p hp (h0 ▸ dvd_zero _)
    by_contra hcon
    exact h1' p hp ((hp'.pow_dvd_iff_le_factorization hz').mpr (by omega))
  have hdz : ∀ {w}, smooth M w = smooth M z' → (∀ p ∈ Nat.primesLE M, ¬ p ^ K ∣ w) →
      smooth M z' ∣ w := by
    intro w hw _
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · exact dvd_zero _
    · rw [← hw]; exact smooth_dvd h0
  have h4 : k * smooth M z' ∣ modelPeriod k M K := Nat.mul_dvd_mul_left k hsK
  have h5 := h.of_dvd h4
  rw [ZMod.natCast_eq_natCast_iff]
  refine Nat.ModEq.mul_right_cancel' (smooth_pos M z').ne' ?_
  rw [Nat.div_mul_cancel (hdz hs h1), Nat.div_mul_cancel (hdz rfl h1')]
  exact h5

theorem norm_mul_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem evalInt_modEq (a : Quad) {D : ℤ} {m n m' n' : ℤ} (h1 : m ≡ m' [ZMOD D]) (h2 : n ≡ n' [ZMOD D]) :
    a.eval m n ≡ a.eval m' n' [ZMOD D] := by
  cases a
  · exact h1.mul h2
  · exact (h1.pow 2).sub (h2.pow 2)
  · exact (h1.pow 2).add (h2.pow 2)
  · exact (h1.pow 2).sub ((h2.pow 2).mul_left 4)

/-- The least residue of the value of a form, a periodic function of the pair. -/
def resVal (a : Quad) (D : ℕ) (x : ℕ × ℕ) : ℕ := (a.eval x.1 x.2 % D).toNat

theorem resVal_fst (a : Quad) (D m n : ℕ) : resVal a D (m + D, n) = resVal a D (m, n) := by
  unfold resVal
  have h : a.eval ((m + D : ℕ) : ℤ) n ≡ a.eval m n [ZMOD D] :=
    evalInt_modEq a (by push_cast; exact Int.add_modEq_right) rfl
  exact congrArg Int.toNat h

theorem resVal_snd (a : Quad) (D m n : ℕ) : resVal a D (m, n + D) = resVal a D (m, n) := by
  unfold resVal
  have h : a.eval m ((n + D : ℕ) : ℤ) ≡ a.eval m n [ZMOD D] :=
    evalInt_modEq a rfl (by push_cast; exact Int.add_modEq_right)
  exact congrArg Int.toNat h

theorem resVal_modEq (a : Quad) {D c m n : ℕ} (hD : 0 < D) (hc : a.slope ≤ c) (h : c * n < m) :
    resVal a D (m, n) ≡ a.val m n [MOD D] := by
  have h1 := a.cast_val hc h
  rw [← Int.natCast_modEq_iff, h1, resVal,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hD.ne'))]
  exact Int.mod_modEq _ _

/-- Averages of two phases near Dirichlet characters converge over the integer triangles. -/
theorem scalar_converge {q : Fin 3 → Quad} {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) {α β : Phase}
    {k l : ℕ} [NeZero k] [NeZero l] {χ : DirichletCharacter ℂ k} {χ' : DirichletCharacter ℂ l}
    (hα : NearChar α χ) (hβ : NearChar β χ') :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ((N : ℂ) ^ 2)⁻¹ *
      ∑ x ∈ tri c N, (α (ratA q x) : ℂ) * β (ratB q x)) atTop (𝓝 L) := by
  classical
  have hc0 : 0 < c := lt_of_lt_of_le (q 0).slope_pos (hc 0)
  refine exists_lim_of_approx fun ε hε => ?_
  let a : ℕ → ℝ := fun p => (if phaseFun α p = χ (p : ZMod k) then 0 else 1) / (p : ℝ)
  let b : ℕ → ℝ := fun p => (if phaseFun β p = χ' (p : ZMod l) then 0 else 1) / (p : ℝ)
  have ha0 : ∀ p, 0 ≤ a p := fun p => by simp only [a]; split_ifs <;> positivity
  have hb0 : ∀ p, 0 ≤ b p := fun p => by simp only [b]; split_ifs <;> positivity
  obtain ⟨M₁, hM₁⟩ := exists_tail_le ha0 hα (show 0 < ε / 2000 by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_tail_le hb0 hβ (show 0 < ε / 2000 by positivity)
  set M := max M₁ M₂
  obtain ⟨κ, hκ⟩ := exists_valuation_bound q hc M (show 0 < ε / 4 by positivity)
  set K := 2 * κ
  set D := modelPeriod (k * l) M K
  have hD : 0 < D := modelPeriod_pos (Nat.mul_pos (NeZero.pos k) (NeZero.pos l)) M K
  have hDk : modelPeriod k M K ∣ D := Nat.mul_dvd_mul_right (dvd_mul_right k l) _
  have hDl : modelPeriod l M K ∣ D := Nat.mul_dvd_mul_right (dvd_mul_left l k) _
  let φ : ℕ × ℕ → ℂ := fun x =>
    charModel α χ M K (resVal (q 0) D x) * conj (charModel α χ M K (resVal (q 2) D x)) *
      (charModel β χ' M K (resVal (q 1) D x) * conj (charModel β χ' M K (resVal (q 2) D x)))
  have hφ1 : ∀ x, ‖φ x‖ ≤ 1 := by
    intro x
    have h := fun z => norm_charModel_le α χ M K z
    have h' := fun z => norm_charModel_le β χ' M K z
    exact norm_mul_le_one (norm_mul_le_one (h _) ((RCLike.norm_conj _).trans_le (h _)))
      (norm_mul_le_one (h' _) ((RCLike.norm_conj _).trans_le (h' _)))
  obtain ⟨L, hL⟩ := tendsto_periodic hc0 hD (φ := φ)
    (fun m n => by simp only [φ, resVal_fst]) (fun m n => by simp only [φ, resVal_snd]) hφ1
  refine ⟨_, L, hL, ?_⟩
  let Bad : ℕ → Finset ℕ := fun N => (primesIn M (2 * N ^ 2)).filter fun p =>
    ¬ (phaseFun α p = χ (p : ZMod k) ∧ phaseFun β p = χ' (p : ZMod l))
  have hBad : ∀ N, ∑ p ∈ Bad N, 1 / (p : ℝ) ≤ ε / 1000 := by
    intro N
    have h1 := hM₁ M (le_max_left _ _) (2 * N ^ 2)
    have h2 := hM₂ M (le_max_right _ _) (2 * N ^ 2)
    have h3 : ∑ p ∈ Bad N, 1 / (p : ℝ) ≤ ∑ p ∈ primesIn M (2 * N ^ 2), (a p + b p) := by
      rw [sum_filter]
      refine sum_le_sum fun p _ => ?_
      have hp : (0 : ℝ) ≤ 1 / p := by positivity
      simp only [a, b]
      split_ifs with h4 h5 h6 h6 <;> first | positivity | (exfalso; tauto) | simp
    rw [sum_add_distrib] at h3
    linarith
  have hgood : ∀ N, ∀ x ∈ tri c N, ¬ (SmallBad q M κ x ∨ SparseBad q (Bad N) x) →
      φ x = (α (ratA q x) : ℂ) * β (ratB q x) := by
    intro N x hx hnot
    rw [not_or] at hnot
    have hx' := mem_tri.mp hx
    have hpos := fun i => (q i).val_pos (hc i) hx'.2 hx'.1.2.1
    have hle := fun i => (q i).val_le hx'.1.1.2 hx'.1.2.2
    have h1 : ∀ i, ∀ p ∈ Nat.primesLE M, ¬ p ^ K ∣ (q i).val x.1 x.2 := fun i p hp hdiv =>
      hnot.1 ⟨(p, i), mem_product.mpr ⟨hp, mem_univ _⟩,
        ((Nat.mem_primesLE.mp hp).2.pow_dvd_iff_le_factorization (hpos i).ne').mp hdiv⟩
    have h2 : ∀ i, ∀ p : ℕ, p.Prime → M < p → p ∣ (q i).val x.1 x.2 →
        phaseFun α p = χ (p : ZMod k) ∧ phaseFun β p = χ' (p : ZMod l) := by
      intro i p hp hMp hdiv
      by_contra hcon
      exact hnot.2 ⟨(p, i), mem_product.mpr ⟨mem_filter.mpr ⟨mem_primesIn.mpr
        ⟨hp, hMp, (Nat.le_of_dvd (hpos i) hdiv).trans (hle i)⟩, hcon⟩, mem_univ _⟩, hdiv⟩
    have h3 : ∀ i, charModel α χ M K (resVal (q i) D x) = α (pr ((q i).val x.1 x.2)) := fun i => by
      rw [charModel_congr α χ ((resVal_modEq (q i) hD (hc i) hx'.2).of_dvd hDk)]
      exact charModel_eq χ (hpos i) (h1 i) fun p hp hMp hdiv => (h2 i p hp hMp hdiv).1
    have h4 : ∀ i, charModel β χ' M K (resVal (q i) D x) = β (pr ((q i).val x.1 x.2)) := fun i => by
      rw [charModel_congr β χ' ((resVal_modEq (q i) hD (hc i) hx'.2).of_dvd hDl)]
      exact charModel_eq χ' (hpos i) (h1 i) fun p hp hMp hdiv => (h2 i p hp hMp hdiv).2
    have h5 : ∀ (ξ : Phase) (r s : PosRat), (ξ (r / s) : ℂ) = ξ r * conj (ξ s : ℂ) := fun ξ r s => by
      rw [map_div, Circle.coe_div, div_eq_mul_inv, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
    simp only [φ, h3, h4, ratA, ratB, h5]
  filter_upwards [hκ, eventually_ge_atTop 1] with N hN hN1
  have hN' : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN1
    positivity
  rw [← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ hN']
  have h1 : ∀ x ∈ tri c N, ‖(α (ratA q x) : ℂ) * β (ratB q x) - φ x‖ ≤
      2 * if SmallBad q M κ x ∨ SparseBad q (Bad N) x then 1 else 0 := by
    intro x hx
    split_ifs with h
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_phase, norm_phase]; linarith [hφ1 x]
    · rw [hgood N x hx h, sub_self, norm_zero, mul_zero]
  refine (norm_sum_le_of_le _ h1).trans ?_
  rw [← mul_sum, sum_boole]
  have h2 := cnt_or_le (tri c N) (SmallBad q M κ) (SparseBad q (Bad N))
  have h3 := cnt_sparse_le q hc (E := Bad N)
    (fun p hp => (mem_primesIn.mp (mem_filter.mp hp).1).1) N
  have h4 : 240 * (N : ℝ) ^ 2 * ∑ p ∈ Bad N, 1 / (p : ℝ) ≤ 240 * (N : ℝ) ^ 2 * (ε / 1000) :=
    mul_le_mul_of_nonneg_left (hBad N) (by positivity)
  unfold cnt at h2 h3 hN
  have h5 : (((tri c N).filter fun x => SmallBad q M κ x ∨ SparseBad q (Bad N) x).card : ℝ) ≤
      ε / 2 * (N : ℝ) ^ 2 := by
    refine le_trans (le_of_eq ?_) (h2.trans ((add_le_add hN (h3.trans h4)).trans ?_))
    · congr!
    · nlinarith
  linarith

end PythagoreanAverages

end
