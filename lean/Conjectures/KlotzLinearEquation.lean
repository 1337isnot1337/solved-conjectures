module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Conjectures.PomeranceSarkozyMertensRemainder

/-! # Klotz's question for one homogeneous linear equation (partial formalization)

For a homogeneous equation `∑ c i * n i = 0` with integer coefficients, a set of positive
integers is free if it contains no solution (repetitions allowed). With
`H_A(N) = ∑_{n ≤ N, n ∈ A} 1/n` and `L(N) = max_{A free} H_A(N)`, the written result
(`results/klotz-linear-equation`) claims

  `sup_A liminf H_A(N)/log N = sup_A limsup H_A(N)/log N = lim L(N)/log N`.

Proved here, for every coefficient vector:
* `tendsto_L_div_log`: the limit of `L(N)/log N` exists (it equals `inf_y d_y w_y`, the
  prime-cutoff constant of Section 6 of the proof);
* `klotz_limit_exists_and_sup_le_limit`: in addition
  `sup liminf ≤ sup limsup ≤ lim L(N)/log N`;
* `klotzStatement_iff`: the full statement is equivalent to the single remaining inequality
  `lim L(N)/log N ≤ sup_A liminf H_A(N)/log N`.

The full statement `KlotzStatement` is proved when the coefficients sum to zero, when they
are all of one sign (and not all zero), and whenever at most two coefficients are nonzero.
The general case with at least three nonzero coefficients of mixed signs (Sections 2–5 of the
written proof, using a scale-limit construction) is **not** formalized.
The Mertens-type bound is imported from `PomeranceSarkozyMertensRemainder`.
-/

@[expose] public section

namespace KlotzLinearEquation

open Finset Filter Topology

variable {k : ℕ}

/-- A set of positive integers is *free* for the homogeneous equation
`∑ c i * n i = 0` if no tuple of its elements (repetitions allowed) solves it. -/
def IsFree (c : Fin k → ℤ) (A : Set ℕ) : Prop :=
  (∀ n ∈ A, 0 < n) ∧ ∀ x : Fin k → ℕ, (∀ i, x i ∈ A) → ∑ i, c i * (x i : ℤ) ≠ 0

/-- Reciprocal weight of a finite set. -/
noncomputable def wt (F : Finset ℕ) : ℝ := ∑ n ∈ F, (n : ℝ)⁻¹

open Classical in
/-- The harmonic sum `H_A(N) = ∑_{n ≤ N, n ∈ A} 1/n`. -/
noncomputable def H (A : Set ℕ) (N : ℕ) : ℝ := ∑ n ∈ (Icc 1 N).filter (· ∈ A), (1 : ℝ) / n

/-- `L(N)`: the largest value of `H_A(N)` over free sets `A`. -/
noncomputable def L (c : Fin k → ℤ) (N : ℕ) : ℝ := sSup {h | ∃ A, IsFree c A ∧ H A N = h}

theorem IsFree.mono {c : Fin k → ℤ} {A B : Set ℕ} (h : IsFree c A) (hBA : B ⊆ A) :
    IsFree c B :=
  ⟨fun n hn => h.1 n (hBA hn), fun x hx => h.2 x (fun i => hBA (hx i))⟩

theorem IsFree.dilate {c : Fin k → ℤ} {A : Set ℕ} (h : IsFree c A) (m : ℕ) :
    IsFree c {s | m * s ∈ A} := by
  refine ⟨fun n hn => ?_, fun x hx hsum => ?_⟩
  · have := h.1 _ hn
    exact Nat.pos_of_mul_pos_left this
  · apply h.2 (fun i => m * x i) hx
    have : ∑ i, c i * ((m * x i : ℕ) : ℤ) = (m : ℤ) * ∑ i, c i * (x i : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
    rw [this, hsum, mul_zero]

theorem isFree_empty (c : Fin k → ℤ) (hk : 0 < k) : IsFree c ∅ :=
  ⟨fun _ h => h.elim, fun _ hx => ((hx ⟨0, hk⟩).elim)⟩

/-- `n ↦ 1/n` as a monoid hom. -/
noncomputable def invHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by push_cast; rw [mul_inv]

/-- `n ↦ 1/√n` as a monoid hom. -/
noncomputable def invSqrtHom : ℕ →* ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_one' := by simp
  map_mul' m n := by push_cast; rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]

theorem sum_le_euler (f : ℕ →* ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ p, p.Prime → f p < 1)
    (s : Finset ℕ) (F : Finset ℕ) (hF : ∀ n ∈ F, n ∈ Nat.factoredNumbers s) :
    ∑ n ∈ F, f n ≤ ∏ p ∈ s with p.Prime, (1 - f p)⁻¹ := by
  have hh := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) (fun {p} hp => by rw [Real.norm_of_nonneg (hf0 p)]; exact hf1 p hp) s).2
  rw [← Finset.sum_subtype_of_mem (fun n => f n) hF]
  exact sum_le_hasSum _ (fun i _ => hf0 i) hh


/-! ## Smooth and rough parts -/

/-- `m` is `y`-rough: every prime factor exceeds `y`. -/
def Rough (y m : ℕ) : Prop := ∀ p, p.Prime → p ∣ m → y < p

/-- The `y`-smooth part of `n`. -/
noncomputable def sp (y n : ℕ) : ℕ := ∏ p ∈ n.primeFactors with p ≤ y, p ^ n.factorization p

/-- The `y`-rough part of `n`. -/
noncomputable def rp (y n : ℕ) : ℕ := ∏ p ∈ n.primeFactors with ¬ p ≤ y, p ^ n.factorization p

theorem sp_mul_rp (y n : ℕ) (hn : n ≠ 0) : sp y n * rp y n = n := by
  unfold sp rp
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem prime_mem_of_dvd_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) {q : ℕ}
    (hq : q.Prime) (hd : q ∣ ∏ p ∈ S, p ^ e p) : q ∈ S := by
  obtain ⟨a, ha, hqa⟩ := (Nat.Prime.prime hq).dvd_finsetProd_iff _ |>.mp hd
  have := (Nat.prime_dvd_prime_iff_eq hq (hS a ha)).mp (hq.dvd_of_dvd_pow hqa)
  rw [this]; exact ha

theorem rp_rough (y n : ℕ) : Rough y (rp y n) := by
  intro q hq hd
  have := prime_mem_of_dvd_prod (fun p hp => Nat.prime_of_mem_primeFactors
    (Finset.mem_filter.mp hp).1) _ hq hd
  have := (Finset.mem_filter.mp this).2
  omega

theorem sp_smooth (y n : ℕ) : sp y n ∈ Nat.smoothNumbers (y + 1) := by
  rw [Nat.mem_smoothNumbers']
  intro q hq hd
  have := prime_mem_of_dvd_prod (fun p hp => Nat.prime_of_mem_primeFactors
    (Finset.mem_filter.mp hp).1) _ hq hd
  have := (Finset.mem_filter.mp this).2
  omega

theorem rp_pos (y n : ℕ) (hn : n ≠ 0) : 0 < rp y n := by
  rcases Nat.eq_zero_or_pos (rp y n) with h | h
  · have := sp_mul_rp y n hn; rw [h, mul_zero] at this; omega
  · exact h

theorem rp_dvd (y n : ℕ) (hn : n ≠ 0) : rp y n ∣ n :=
  ⟨sp y n, by rw [mul_comm]; exact (sp_mul_rp y n hn).symm⟩

theorem rp_le (y n : ℕ) (hn : n ≠ 0) : rp y n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (rp_dvd y n hn)

/-- The product `∏_{p ≤ y} (1 - 1/p)`. -/
noncomputable def d (y : ℕ) : ℝ := ∏ p ∈ Nat.primesBelow (y + 1), (1 - (p : ℝ)⁻¹)

theorem one_sub_inv_prime_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - (p : ℝ)⁻¹ := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
  linarith

theorem d_pos (y : ℕ) : 0 < d y :=
  Finset.prod_pos fun _ hp => one_sub_inv_prime_pos (Nat.prime_of_mem_primesBelow hp)

theorem wt_le_d_inv (y : ℕ) (F : Finset ℕ) (hF : ∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) :
    wt F ≤ (d y)⁻¹ := by
  have h := sum_le_euler invHom (fun n => inv_nonneg.mpr (Nat.cast_nonneg n))
    (fun p hp => inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (Nat.primesBelow (y + 1)) F
    (fun n hn => by rw [← Nat.smoothNumbers_eq_factoredNumbers_primesBelow]; exact hF n hn)
  rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primesBelow hp)] at h
  unfold wt d
  rw [← Finset.prod_inv_distrib]
  exact h

/-- `w_y`: the supremum of reciprocal weights of finite free sets of `y`-smooth numbers. -/
noncomputable def w (c : Fin k → ℤ) (y : ℕ) : ℝ :=
  sSup {t | ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) ∧ IsFree c ↑F ∧ wt F = t}

theorem w_bdd (c : Fin k → ℤ) (y : ℕ) :
    BddAbove {t | ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) ∧ IsFree c ↑F ∧
      wt F = t} :=
  ⟨(d y)⁻¹, by rintro t ⟨F, hF, -, rfl⟩; exact wt_le_d_inv y F hF⟩

theorem wt_le_w (c : Fin k → ℤ) (y : ℕ) (F : Finset ℕ)
    (hF : ∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) (hfree : IsFree c ↑F) : wt F ≤ w c y :=
  le_csSup (w_bdd c y) ⟨F, hF, hfree, rfl⟩

theorem w_nonneg (c : Fin k → ℤ) (hk : 0 < k) (y : ℕ) : 0 ≤ w c y := by
  have := wt_le_w c y ∅ (by simp) (by simpa using isFree_empty c hk)
  simpa [wt] using this

theorem w_le (c : Fin k → ℤ) (hk : 0 < k) (y : ℕ) : w c y ≤ (d y)⁻¹ :=
  csSup_le ⟨_, ∅, by simp, by simpa using isFree_empty c hk, rfl⟩
    (by rintro t ⟨F, hF, -, rfl⟩; exact wt_le_d_inv y F hF)

/-- A finite free set inside `m` times the `y`-smooth numbers has weight at most `w_y / m`. -/
theorem wt_fiber_le (c : Fin k → ℤ) (y m : ℕ) (hm : 0 < m) (G : Finset ℕ)
    (hG : IsFree c ↑G) (hGm : ∀ n ∈ G, ∃ s ∈ Nat.smoothNumbers (y + 1), n = m * s) :
    wt G ≤ w c y / m := by
  set G' := G.image (· / m) with hG'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hinj : Set.InjOn (· / m) (G : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨s, -, rfl⟩ := hGm a ha
    obtain ⟨t, -, rfl⟩ := hGm b hb
    simp only [Nat.mul_div_cancel_left _ hm] at hab
    rw [hab]
  have hwt : wt G = (m : ℝ)⁻¹ * wt G' := by
    unfold wt
    rw [hG', Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨s, -, rfl⟩ := hGm n hn
    rw [Nat.mul_div_cancel_left _ hm]; push_cast; rw [mul_inv]
  have hsm : ∀ n ∈ G', n ∈ Nat.smoothNumbers (y + 1) := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨s, hs, rfl⟩ := hGm a ha
    simpa [Nat.mul_div_cancel_left _ hm] using hs
  have hfree : IsFree c ↑G' := by
    refine (hG.dilate m).mono ?_
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t, -, rfl⟩ := hGm a ha
    simpa [Nat.mul_div_cancel_left _ hm] using ha
  rw [hwt, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (wt_le_w c y G' hsm hfree) (inv_nonneg.mpr hmR.le)


/-! ## Harmonic sums over numbers avoiding a finite set of primes -/

/-- The numbers `m ≤ N` not divisible by any element of `P`. -/
def RF (P : Finset ℕ) (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)

/-- `∑_{m ≤ N, p ∤ m for p ∈ P} 1/m`. -/
noncomputable def R (P : Finset ℕ) (N : ℕ) : ℝ := ∑ m ∈ RF P N, (m : ℝ)⁻¹

/-- `∏_{p ∈ P} (1 - 1/p)`. -/
noncomputable def dP (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - (p : ℝ)⁻¹)

theorem R_insert (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (q : ℕ) (hq : q.Prime) (hqP : q ∉ P)
    (N : ℕ) : R (insert q P) N = R P N - (q : ℝ)⁻¹ * R P (N / q) := by
  have hq0 : 0 < q := hq.pos
  unfold R RF
  rw [← Finset.sum_filter_add_sum_filter_not ((Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m))
    (fun m => q ∣ m)]
  have h1 : ((Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)).filter (fun m => ¬ q ∣ m) =
      (Icc 1 N).filter (fun m => ∀ p ∈ insert q P, ¬ p ∣ m) := by
    ext m; simp only [Finset.mem_filter, Finset.forall_mem_insert]; tauto
  have h2 : ((Icc 1 N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)).filter (fun m => q ∣ m) =
      ((Icc 1 (N / q)).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)).image (q * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨h1m, hmN⟩, hP'⟩, ⟨m', rfl⟩⟩
      refine ⟨m', ⟨⟨?_, ?_⟩, fun p hp hpm => hP' p hp (Dvd.dvd.mul_left hpm q)⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m' with h | h
        · subst h; simp at h1m
        · exact h
      · rw [Nat.le_div_iff_mul_le hq0]; linarith
    · rintro ⟨m', ⟨⟨h1m, hmN⟩, hP'⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, fun p hp hpm => ?_⟩, dvd_mul_right q m'⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq0.ne' (by omega))
      · have := (Nat.le_div_iff_mul_le hq0).mp hmN; linarith
      · have hpp := hP p hp
        rcases (Nat.Prime.dvd_mul hpp).mp hpm with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp h
          subst this; exact hqP hp
        · exact hP' p hp h
  rw [h1, h2, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hq0 hab),
    Finset.mul_sum]
  have : ∑ x ∈ (Icc 1 (N / q)).filter (fun m => ∀ p ∈ P, ¬ p ∣ m), ((q * x : ℕ) : ℝ)⁻¹ =
      ∑ i ∈ (Icc 1 (N / q)).filter (fun m => ∀ p ∈ P, ¬ p ∣ m), (q : ℝ)⁻¹ * (i : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun i _ => ?_; push_cast; rw [mul_inv]
  rw [this]; ring

theorem abs_log_sub_log_div_le (N q : ℕ) (hq : 0 < q) :
    |Real.log N - Real.log ((N / q : ℕ) : ℝ)| ≤ Real.log (2 * q) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hqR
  have hl2q : Real.log q ≤ Real.log (2 * q) := Real.log_le_log (by linarith) (by linarith)
  rcases Nat.eq_zero_or_pos (N / q) with ha | ha
  · rw [ha]; simp only [Nat.cast_zero, Real.log_zero, sub_zero]
    have hNq : N < q := by
      rcases Nat.lt_or_ge N q with h | h
      · exact h
      · exact absurd ha (Nat.div_pos h hq).ne'
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp; linarith
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [abs_of_nonneg (Real.log_nonneg hN1)]
      exact (Real.log_le_log (by linarith) (by exact_mod_cast hNq.le)).trans hl2q
  · set a := N / q with ha_def
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have h1 : a * q ≤ N := Nat.div_mul_le_self N q
    have h2 : N < (a + 1) * q := by
      have := Nat.lt_div_mul_add (a := N) hq
      rw [← ha_def] at this; linarith
    have h1R : (a : ℝ) * q ≤ N := by exact_mod_cast h1
    have h2R : (N : ℝ) ≤ 2 * a * q := by
      have : (N : ℝ) < (a + 1) * q := by exact_mod_cast h2
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith
    have hNpos : (0 : ℝ) < N := by nlinarith
    rw [← Real.log_div hNpos.ne' haR.ne']
    have hlo : (q : ℝ) ≤ N / a := by rw [le_div_iff₀ haR]; linarith
    have hhi : (N : ℝ) / a ≤ 2 * q := by rw [div_le_iff₀ haR]; linarith
    rw [abs_of_nonneg (Real.log_nonneg (hqR.trans hlo))]
    exact Real.log_le_log (by linarith) hhi

theorem R_empty (N : ℕ) : R ∅ N = (harmonic N : ℝ) := by
  unfold R RF; rw [harmonic_eq_sum_Icc]; push_cast; simp

theorem R_asymp (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∃ C : ℝ, ∀ N : ℕ, |R P N - dP P * Real.log N| ≤ C := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨1, fun N => ?_⟩
    rw [R_empty, dP, Finset.prod_empty, one_mul]
    have hu := harmonic_le_one_add_log N
    have hl := log_add_one_le_harmonic N
    push_cast at hl
    have : Real.log N ≤ Real.log (N + 1) := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
    rw [abs_le]; constructor <;> linarith
  | insert q P hqP ih =>
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hq : q.Prime := hP q (Finset.mem_insert_self q P)
    obtain ⟨C, hC⟩ := ih hP'
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine ⟨2 * C + Real.log (2 * q), fun N => ?_⟩
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    have hqi0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    have hqi1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqR
    have hd0 : 0 ≤ dP P := Finset.prod_nonneg fun p hp =>
      (one_sub_inv_prime_pos (hP' p hp)).le
    have hd1 : dP P ≤ 1 := Finset.prod_le_one₀ (fun p hp => (one_sub_inv_prime_pos (hP' p hp)).le)
      (fun p _ => by have : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p); linarith)
    rw [R_insert P hP' q hq hqP N, dP, Finset.prod_insert hqP, ← dP]
    have e : R P N - (q : ℝ)⁻¹ * R P (N / q) - (1 - (q : ℝ)⁻¹) * dP P * Real.log N =
        (R P N - dP P * Real.log N) - (q : ℝ)⁻¹ * (R P (N / q) - dP P * Real.log ((N / q : ℕ) : ℝ))
        + (q : ℝ)⁻¹ * dP P * (Real.log N - Real.log ((N / q : ℕ) : ℝ)) := by ring
    rw [e]
    have hA := hC N
    have hB := hC (N / q)
    have hD := abs_log_sub_log_div_le N q hq.pos
    have hlog2q : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
    calc _ ≤ |R P N - dP P * Real.log N| +
          |(q : ℝ)⁻¹ * (R P (N / q) - dP P * Real.log ((N / q : ℕ) : ℝ))| +
          |(q : ℝ)⁻¹ * dP P * (Real.log N - Real.log ((N / q : ℕ) : ℝ))| := by
            apply (abs_add_le _ _).trans; gcongr; exact abs_sub _ _
      _ ≤ C + 1 * C + 1 * 1 * Real.log (2 * q) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hqi0, abs_of_nonneg hd0]
            gcongr
      _ = 2 * C + Real.log (2 * q) := by ring


/-! ## A Mertens-type upper bound `1 / d N = O(log N)` -/

theorem telescope (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) = 1 - (N : ℝ)⁻¹ := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih h]
      push_cast; ring

theorem log_inv_one_sub_inv_le {p : ℕ} (hp : p.Prime) :
    Real.log (1 - (p : ℝ)⁻¹)⁻¹ ≤ ((p : ℝ) - 1)⁻¹ := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos := one_sub_inv_prime_pos hp
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  have e : (1 - (p : ℝ)⁻¹)⁻¹ - 1 = ((p : ℝ) - 1)⁻¹ := by
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h1' : (p : ℝ) - 1 ≠ 0 := by linarith
    have : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp
    rw [this, inv_div]
    field_simp
    ring
  linarith

theorem primesBelow_eq_filter_Icc (N : ℕ) :
    Nat.primesBelow (N + 1) = (Icc 0 N).filter Nat.Prime := by
  ext p; simp [Nat.primesBelow]

theorem d_inv_le_log : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N → (d N)⁻¹ ≤ K * Real.log N := by
  obtain ⟨B, hB⟩ := PomeranceSarkozy.primeReciprocalSum_logLog_bounded
  refine ⟨Real.exp (B + 1), Real.exp_pos _, fun N hN => ?_⟩
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hS := hB N hNR
  have hPS : PomeranceSarkozy.primeReciprocalSum N = ∑ p ∈ Nat.primesBelow (N + 1), (p : ℝ)⁻¹ := by
    unfold PomeranceSarkozy.primeReciprocalSum
    rw [primesBelow_eq_filter_Icc, Nat.floor_natCast]
    simp only [one_div]
  have hlog : Real.log (d N)⁻¹ ≤ Real.log (Real.log N) + B + 1 := by
    unfold d
    rw [← Finset.prod_inv_distrib, Real.log_prod (fun p hp =>
      (inv_pos.mpr (one_sub_inv_prime_pos (Nat.prime_of_mem_primesBelow hp))).ne')]
    calc ∑ p ∈ Nat.primesBelow (N + 1), Real.log (1 - (p : ℝ)⁻¹)⁻¹
        ≤ ∑ p ∈ Nat.primesBelow (N + 1), ((p : ℝ) - 1)⁻¹ :=
          Finset.sum_le_sum fun p hp => log_inv_one_sub_inv_le (Nat.prime_of_mem_primesBelow hp)
      _ = ∑ p ∈ Nat.primesBelow (N + 1), (p : ℝ)⁻¹ +
          ∑ p ∈ Nat.primesBelow (N + 1), (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) := by
          rw [← Finset.sum_add_distrib]; congr 1; ext p; ring
      _ ≤ ∑ p ∈ Nat.primesBelow (N + 1), (p : ℝ)⁻¹ +
          ∑ n ∈ Icc 2 N, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) := by
          refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun n : ℕ => ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) ?_ ?_) _
          · intro p hp
            have h2 := (Nat.prime_of_mem_primesBelow hp).two_le
            have := Nat.lt_of_mem_primesBelow hp
            simp only [Finset.mem_Icc]; constructor <;> omega
          · intro n hn _
            have : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have : ((n : ℝ))⁻¹ ≤ ((n : ℝ) - 1)⁻¹ :=
              inv_anti₀ (by linarith) (by linarith)
            linarith
      _ ≤ (Real.log (Real.log N) + B) + 1 := by
          rw [telescope N (by omega)]
          have : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
          rw [← hPS]
          have := (abs_le.mp hS).2
          linarith
  have hdpos : 0 < (d N)⁻¹ := inv_pos.mpr (d_pos N)
  calc (d N)⁻¹ = Real.exp (Real.log (d N)⁻¹) := (Real.exp_log hdpos).symm
    _ ≤ Real.exp (Real.log (Real.log N) + (B + 1)) := by
        apply Real.exp_le_exp.mpr; linarith
    _ = Real.exp (B + 1) * Real.log N := by
        rw [Real.exp_add, Real.exp_log hlogN, mul_comm]


/-! ## Basic properties of `L` -/

open Classical in
theorem H_eq_wt (A : Set ℕ) (N : ℕ) : H A N = wt ((Icc 1 N).filter (· ∈ A)) := by
  unfold H wt; simp only [one_div]

theorem H_coe (F : Finset ℕ) (N : ℕ) (hF : F ⊆ Icc 1 N) : H (↑F : Set ℕ) N = wt F := by
  classical
  rw [H_eq_wt]; congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_coe]
  exact ⟨fun h => h.2, fun h => ⟨hF h, h⟩⟩

theorem L_set_finite (c : Fin k → ℤ) (N : ℕ) :
    {h | ∃ A, IsFree c A ∧ H A N = h}.Finite := by
  classical
  apply ((Icc 1 N).powerset.finite_toSet.image wt).subset
  rintro h ⟨A, -, rfl⟩
  refine ⟨(Icc 1 N).filter (· ∈ A), ?_, (H_eq_wt A N).symm⟩
  rw [Finset.mem_coe, Finset.mem_powerset]; exact Finset.filter_subset _ _

theorem L_set_nonempty (c : Fin k → ℤ) (hk : 0 < k) (N : ℕ) :
    {h | ∃ A, IsFree c A ∧ H A N = h}.Nonempty := ⟨_, ∅, isFree_empty c hk, rfl⟩

theorem H_le_L (c : Fin k → ℤ) {A : Set ℕ} (hA : IsFree c A) (N : ℕ) : H A N ≤ L c N :=
  le_csSup (L_set_finite c N).bddAbove ⟨A, hA, rfl⟩

theorem exists_H_eq_L (c : Fin k → ℤ) (hk : 0 < k) (N : ℕ) :
    ∃ A, IsFree c A ∧ H A N = L c N :=
  (L_set_nonempty c hk N).csSup_mem (L_set_finite c N)

theorem wt_le_L (c : Fin k → ℤ) (N : ℕ) (F : Finset ℕ) (hF : F ⊆ Icc 1 N)
    (hfree : IsFree c ↑F) : wt F ≤ L c N := by
  rw [← H_coe F N hF]; exact H_le_L c hfree N

/-! ## Decomposition by rough parts -/

/-- The fiber of a free finite set over a fixed `y`-rough part has weight at most `w_y / m`. -/
theorem wt_fiber_rp_le (c : Fin k → ℤ) (y : ℕ) (F : Finset ℕ) (hF : IsFree c ↑F) (m : ℕ)
    (hm : 0 < m) : wt (F.filter (fun n => rp y n = m)) ≤ w c y / m := by
  apply wt_fiber_le c y m hm _ (hF.mono (by intro n hn; exact (Finset.mem_filter.mp hn).1))
  intro n hn
  obtain ⟨hnF, hnm⟩ := Finset.mem_filter.mp hn
  have hn0 : n ≠ 0 := (hF.1 n hnF).ne'
  refine ⟨sp y n, sp_smooth y n, ?_⟩
  rw [← hnm, mul_comm, sp_mul_rp y n hn0]

/-- The rough numbers up to `N`. -/
def RS (y N : ℕ) : Finset ℕ := RF (Nat.primesBelow (y + 1)) N

theorem rough_iff (y m : ℕ) : Rough y m ↔ ∀ p ∈ Nat.primesBelow (y + 1), ¬ p ∣ m := by
  constructor
  · intro h p hp hpm
    have := h p (Nat.prime_of_mem_primesBelow hp) hpm
    have := Nat.lt_of_mem_primesBelow hp
    omega
  · intro h p hp hpm
    by_contra hle
    exact h p (by rw [Nat.mem_primesBelow]; exact ⟨by omega, hp⟩) hpm

theorem rp_mem_RS (y N n : ℕ) (hn : n ≠ 0) (hnN : n ≤ N) : rp y n ∈ RS y N := by
  unfold RS RF
  rw [Finset.mem_filter, Finset.mem_Icc, ← rough_iff]
  exact ⟨⟨rp_pos y n hn, (rp_le y n hn).trans hnN⟩, rp_rough y n⟩

theorem wt_RS (y N : ℕ) : wt (RS y N) = R (Nat.primesBelow (y + 1)) N := rfl

/-- Upper bound: `L(N) ≤ w_y · R_y(N)`. -/
theorem L_le (c : Fin k → ℤ) (hk : 0 < k) (y N : ℕ) :
    L c N ≤ w c y * R (Nat.primesBelow (y + 1)) N := by
  classical
  obtain ⟨A, hA, hAL⟩ := exists_H_eq_L c hk N
  rw [← hAL, H_eq_wt]
  set F := (Icc 1 N).filter (· ∈ A) with hFdef
  have hFfree : IsFree c ↑F := hA.mono (by intro n hn; exact (Finset.mem_filter.mp hn).2)
  have hmaps : ∀ n ∈ F, rp y n ∈ RS y N := by
    intro n hn
    have := (Finset.mem_filter.mp hn).1
    rw [Finset.mem_Icc] at this
    exact rp_mem_RS y N n (by omega) this.2
  have hsplit : wt F = ∑ m ∈ RS y N, wt (F.filter (fun n => rp y n = m)) := by
    unfold wt; exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hsplit, ← wt_RS, wt, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm0 : 0 < m := by
    unfold RS RF at hm
    have := (Finset.mem_filter.mp hm).1; rw [Finset.mem_Icc] at this; omega
  rw [← div_eq_mul_inv]
  exact wt_fiber_rp_le c y F hFfree m hm0


/-! ## The tail estimate -/

theorem sum_Ioc_inv_le (N s : ℕ) (hs : 1 ≤ s) :
    ∑ m ∈ Ioc (N / s) N, (m : ℝ)⁻¹ ≤ 1 + Real.log s := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg hsR
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp; linarith
  set a := N / s with ha
  have haN : a ≤ N := Nat.div_le_self N s
  have hsplit := Finset.sum_Ioc_consecutive (fun m : ℕ => (m : ℝ)⁻¹) (Nat.zero_le a) haN
  have hH : ∀ n : ℕ, ∑ m ∈ Ioc 0 n, (m : ℝ)⁻¹ = (harmonic n : ℝ) := by
    intro n; rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [hH, hH] at hsplit
  have h1 := harmonic_le_one_add_log N
  have h2 := log_add_one_le_harmonic a
  push_cast at h2
  have hlt : N < (a + 1) * s := by
    have := Nat.lt_div_mul_add (a := N) (show 0 < s by omega)
    rw [← ha] at this; linarith
  have hltR : (N : ℝ) < (a + 1) * s := by exact_mod_cast hlt
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have : Real.log N ≤ Real.log (a + 1) + Real.log s := by
    rw [← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log hNR hltR.le
  linarith

theorem inv_mul_one_add_log_le (s : ℕ) (hs : 1 ≤ s) :
    (s : ℝ)⁻¹ * (1 + Real.log s) ≤ 3 * (Real.sqrt s)⁻¹ := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hq : (1 : ℝ) ≤ Real.sqrt s := by rw [Real.one_le_sqrt]; exact hsR
  have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (by linarith)
  have hlog : Real.log s ≤ 2 * Real.sqrt s := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt s by linarith)
    rw [Real.log_sqrt (by linarith)] at h
    linarith
  have hpos : (0 : ℝ) < Real.sqrt s := by linarith
  have key : ∀ t : ℝ, 0 < t → (s : ℝ) = t * t → (s : ℝ)⁻¹ * (3 * t) = 3 * t⁻¹ := by
    intro t ht e; rw [e]; field_simp
  rw [← key _ hpos hsq.symm]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by linarith))

/-- The constant `T_y = 3 ∏_{p ≤ y} (1 - p^{-1/2})^{-1}` bounding the tail. -/
noncomputable def T (y : ℕ) : ℝ := 3 * ∏ p ∈ Nat.primesBelow (y + 1), (1 - (Real.sqrt p)⁻¹)⁻¹

theorem sum_inv_sqrt_le (y : ℕ) (S : Finset ℕ) (hS : ∀ s ∈ S, s ∈ Nat.smoothNumbers (y + 1)) :
    ∑ s ∈ S, (Real.sqrt s)⁻¹ ≤ ∏ p ∈ Nat.primesBelow (y + 1), (1 - (Real.sqrt p)⁻¹)⁻¹ := by
  have h := sum_le_euler invSqrtHom (fun n => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (fun p hp => by
      show (Real.sqrt p)⁻¹ < 1
      apply inv_lt_one_of_one_lt₀
      rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast hp.one_lt)
    (Nat.primesBelow (y + 1)) S
    (fun n hn => by rw [← Nat.smoothNumbers_eq_factoredNumbers_primesBelow]; exact hS n hn)
  rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primesBelow hp)] at h
  exact h

/-- Numbers whose rough part is at most `N` but which exceed `N` have bounded total weight. -/
theorem tail_le (y N : ℕ) (E : Finset ℕ) (hE0 : ∀ n ∈ E, n ≠ 0)
    (hE : ∀ n ∈ E, rp y n ≤ N ∧ N < n) : wt E ≤ T y := by
  set Sm := E.image (sp y)
  have hsplit : wt E = ∑ s ∈ Sm, wt (E.filter (fun n => sp y n = s)) := by
    unfold wt; exact (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem _ hn)
      _).symm
  have hsm : ∀ s ∈ Sm, s ∈ Nat.smoothNumbers (y + 1) := by
    intro s hs; obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hs; exact sp_smooth y n
  have hfib : ∀ s ∈ Sm, wt (E.filter (fun n => sp y n = s)) ≤ (s : ℝ)⁻¹ * (1 + Real.log s) := by
    intro s hs
    have hs0 : 0 < s := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers (hsm s hs))
    set G := E.filter (fun n => sp y n = s)
    have hG : ∀ n ∈ G, n = s * rp y n ∧ rp y n ≤ N ∧ N < n := by
      intro n hn
      obtain ⟨hnE, hns⟩ := Finset.mem_filter.mp hn
      exact ⟨by rw [← hns, sp_mul_rp y n (hE0 n hnE)], hE n hnE⟩
    have hinj : Set.InjOn (rp y) (G : Set ℕ) := by
      intro a ha b hb hab
      rw [(hG a ha).1, (hG b hb).1, hab]
    have hwt : wt G = (s : ℝ)⁻¹ * ∑ m ∈ G.image (rp y), (m : ℝ)⁻¹ := by
      unfold wt
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      conv_lhs => rw [(hG n hn).1]
      push_cast; rw [mul_inv]
    rw [hwt]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg s))
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      inv_nonneg.mpr (Nat.cast_nonneg _))) (sum_Ioc_inv_le N s hs0)
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨he, hle, hlt⟩ := hG n hn
    rw [Finset.mem_Ioc]
    refine ⟨?_, hle⟩
    rw [Nat.div_lt_iff_lt_mul hs0]
    rw [he] at hlt; linarith [mul_comm s (rp y n)]
  rw [hsplit]
  calc ∑ s ∈ Sm, wt (E.filter (fun n => sp y n = s))
      ≤ ∑ s ∈ Sm, 3 * (Real.sqrt s)⁻¹ := Finset.sum_le_sum fun s hs =>
        (hfib s hs).trans (inv_mul_one_add_log_le s
          (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers (hsm s hs))))
    _ = 3 * ∑ s ∈ Sm, (Real.sqrt s)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ T y := by unfold T; gcongr; exact sum_inv_sqrt_le y Sm hsm


/-! ## The lower bound for `L(N)` -/

theorem d_split (y N : ℕ) (hyN : y ≤ N) :
    d N = d y * ∏ p ∈ (Nat.primesBelow (N + 1)).filter (fun p => ¬ p ≤ y), (1 - (p : ℝ)⁻¹) := by
  unfold d
  rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow (N + 1)) (fun p => p ≤ y)]
  congr 2
  ext p; simp only [Finset.mem_filter, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩

theorem L_ge_aux (c : Fin k → ℤ) (hk : 0 < k) (y N : ℕ) (hyN : y ≤ N) (F : Finset ℕ)
    (hFs : ∀ n ∈ F, n ∈ Nat.smoothNumbers (N + 1)) (hFfree : IsFree c ↑F) :
    w c y * R (Nat.primesBelow (y + 1)) N - L c N ≤ w c y * (d y / d N) - wt F + T y := by
  classical
  set Q := (Nat.primesBelow (N + 1)).filter (fun p => ¬ p ≤ y) with hQ
  set M := F.image (rp y) ∪ RS y N with hMdef
  set G : ℕ → Finset ℕ := fun m => F.filter (fun n => rp y n = m) with hGdef
  have hF0 : ∀ n ∈ F, n ≠ 0 := fun n hn => (hFfree.1 n hn).ne'
  have hwy0 := w_nonneg c hk y
  -- every element of `M` is a product of primes in `(y, N]`
  have hM : ∀ m ∈ M, m ∈ Nat.factoredNumbers Q := by
    intro m hm
    have hsm : m ∈ Nat.smoothNumbers (N + 1) ∧ Rough y m := by
      rcases Finset.mem_union.mp hm with h | h
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
        exact ⟨Nat.mem_smoothNumbers_of_dvd (hFs n hn) (rp_dvd y n (hF0 n hn)), rp_rough y n⟩
      · unfold RS RF at h
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
        rw [Finset.mem_Icc] at h1
        exact ⟨Nat.mem_smoothNumbers_of_lt (by omega) (by omega), (rough_iff y m).mpr h2⟩
    rw [Nat.mem_factoredNumbers']
    intro p hp hpm
    have h1 := (Nat.mem_smoothNumbers'.mp hsm.1) p hp hpm
    have h2 := hsm.2 p hp hpm
    rw [hQ, Finset.mem_filter, Nat.mem_primesBelow]
    exact ⟨⟨h1, hp⟩, by omega⟩
  have hMpos : ∀ m ∈ M, 0 < m := fun m hm =>
    Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers (hM m hm))
  have hMsum : ∑ m ∈ M, (m : ℝ)⁻¹ ≤ d y / d N := by
    have h := sum_le_euler invHom (fun n => inv_nonneg.mpr (Nat.cast_nonneg n))
      (fun p hp => inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) Q M hM
    rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primesBelow
      (Finset.mem_filter.mp hp).1)] at h
    have hdy := d_pos y
    have hdN := d_pos N
    rw [d_split y N hyN, Finset.prod_inv_distrib] at *
    rw [div_mul_cancel_left₀ hdy.ne']
    exact h
  have hfib : ∀ m ∈ M, wt (G m) ≤ w c y / m := fun m hm =>
    wt_fiber_rp_le c y F hFfree m (hMpos m hm)
  have hsplitF : wt F = ∑ m ∈ M, wt (G m) := by
    unfold wt
    exact (Finset.sum_fiberwise_of_maps_to (fun n hn =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)) _).symm
  -- the truncation of `F` at `N`
  set F' := F.filter (· ≤ N) with hF'def
  have hF'sub : F' ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hnF, hnN⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_Icc]; exact ⟨Nat.one_le_iff_ne_zero.mpr (hF0 n hnF), hnN⟩
  have hF'free : IsFree c ↑F' := hFfree.mono (by
    intro n hn; exact (Finset.mem_filter.mp hn).1)
  have hL : wt F' ≤ L c N := wt_le_L c N F' hF'sub hF'free
  have hsplitF' : wt F' = ∑ m ∈ RS y N, wt (F'.filter (fun n => rp y n = m)) := by
    unfold wt
    refine (Finset.sum_fiberwise_of_maps_to (fun n hn => ?_) _).symm
    have := hF'sub hn; rw [Finset.mem_Icc] at this
    exact rp_mem_RS y N n (by omega) this.2
  have hGsplit : ∀ m, wt (G m) = wt (F'.filter (fun n => rp y n = m)) +
      wt ((G m).filter (fun n => ¬ n ≤ N)) := by
    intro m
    unfold wt
    rw [← Finset.sum_filter_add_sum_filter_not (G m) (fun n => n ≤ N)]
    congr 1
    rw [hGdef, hF'def, Finset.filter_filter, Finset.filter_filter]
    congr 1; ext n; simp only [Finset.mem_filter]; tauto
  -- the tail
  set E := (F.filter (fun n => ¬ n ≤ N)).filter (fun n => rp y n ∈ RS y N) with hEdef
  have htail : ∑ m ∈ RS y N, wt ((G m).filter (fun n => ¬ n ≤ N)) ≤ T y := by
    have hE : wt E = ∑ m ∈ RS y N, wt ((G m).filter (fun n => ¬ n ≤ N)) := by
      unfold wt
      rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := RS y N) (g := rp y)
        (fun n hn => (Finset.mem_filter.mp hn).2)]
      refine Finset.sum_congr rfl fun m hm => ?_
      congr 1
      ext n
      simp only [hEdef, hGdef, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, -⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨⟨h1, h2⟩, by rw [h3]; exact hm⟩, h3⟩
    rw [← hE]
    apply tail_le y N E
    · intro n hn; exact hF0 n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    · intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
      obtain ⟨-, h3⟩ := Finset.mem_filter.mp h1
      unfold RS RF at h2
      have := (Finset.mem_filter.mp h2).1; rw [Finset.mem_Icc] at this
      exact ⟨this.2, by omega⟩
  -- assemble
  have hwR : w c y * R (Nat.primesBelow (y + 1)) N = ∑ m ∈ RS y N, w c y / m := by
    unfold R; rw [Finset.mul_sum]; rfl
  have hRSM : RS y N ⊆ M := Finset.subset_union_right
  have hdef : ∑ m ∈ RS y N, (w c y / m - wt (G m)) ≤ ∑ m ∈ M, (w c y / m - wt (G m)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hRSM (fun m hm _ => sub_nonneg.mpr (hfib m hm))
  have hMeq : ∑ m ∈ M, (w c y / m - wt (G m)) = w c y * ∑ m ∈ M, (m : ℝ)⁻¹ - wt F := by
    rw [Finset.sum_sub_distrib, hsplitF, Finset.mul_sum]; rfl
  have hGsum : ∑ m ∈ RS y N, wt (G m) = wt F' +
      ∑ m ∈ RS y N, wt ((G m).filter (fun n => ¬ n ≤ N)) := by
    rw [hsplitF', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hGsplit m
  have hmul : w c y * ∑ m ∈ M, (m : ℝ)⁻¹ ≤ w c y * (d y / d N) :=
    mul_le_mul_of_nonneg_left hMsum hwy0
  rw [Finset.sum_sub_distrib, ← hwR, hGsum] at hdef
  linarith

/-- Lower bound: `w_y R_y(N) - L(N) ≤ (b_y - b_N) / d_N + T_y` with `b_y = d_y w_y`. -/
theorem L_ge (c : Fin k → ℤ) (hk : 0 < k) (y N : ℕ) (hyN : y ≤ N) :
    w c y * R (Nat.primesBelow (y + 1)) N - L c N ≤
      (d y * w c y - d N * w c N) / d N + T y := by
  have hdN := d_pos N
  have e : (d y * w c y - d N * w c N) / d N = w c y * (d y / d N) - w c N := by
    field_simp
  rw [e]
  apply le_of_forall_pos_lt_add
  intro δ hδ
  obtain ⟨t, ⟨F, hFs, hFfree, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
    (⟨_, ∅, by simp, by simpa using isFree_empty c hk, rfl⟩ :
      {t | ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ Nat.smoothNumbers (N + 1)) ∧ IsFree c ↑F ∧
        wt F = t}.Nonempty) (show w c N - δ < w c N by linarith)
  have := L_ge_aux c hk y N hyN F hFs hFfree
  linarith


/-! ## Existence of `lim L(N) / log N` -/

theorem T_pos (y : ℕ) : 0 < T y := by
  unfold T
  apply mul_pos (by norm_num)
  apply Finset.prod_pos
  intro p hp
  apply inv_pos.mpr
  have : (1 : ℝ) < Real.sqrt p := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
  have : (Real.sqrt p)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
  linarith

/-- The limiting constant `b = inf_y d_y w_y`. -/
noncomputable def klotzConstant (c : Fin k → ℤ) : ℝ := ⨅ y : ℕ, d y * w c y

theorem klotzConstant_bdd (c : Fin k → ℤ) (hk : 0 < k) :
    BddBelow (Set.range fun y : ℕ => d y * w c y) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact mul_nonneg (d_pos y).le (w_nonneg c hk y)⟩

/-- Existence of the limit, with the explicit hypothesis `0 < k`; see `tendsto_L_div_log`. -/
theorem tendsto_L_div_log_of_pos (c : Fin k → ℤ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => L c N / Real.log N) atTop (𝓝 (klotzConstant c)) := by
  set b := klotzConstant c with hb
  obtain ⟨K, hK0, hK⟩ := d_inv_le_log
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (2 * (K + 1)) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηK : η * (K + 1) = ε / 2 := by rw [hη]; field_simp
  obtain ⟨y, hy⟩ : ∃ y : ℕ, d y * w c y < b + η :=
    exists_lt_of_ciInf_lt (show b < b + η by linarith)
  have hby : b ≤ d y * w c y := ciInf_le (klotzConstant_bdd c hk) y
  obtain ⟨C, hC⟩ := R_asymp (Nat.primesBelow (y + 1)) (fun p hp => Nat.prime_of_mem_primesBelow hp)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hwy0 := w_nonneg c hk y
  set D := w c y * C + T y with hD
  have hD0 : 0 ≤ D := by have := T_pos y; positivity
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * (D + 1) / ε)
  filter_upwards [hlog, eventually_ge_atTop (max y 2)] with N hlogN hN
  simp only [Function.comp] at hlogN
  have hyN : y ≤ N := le_of_max_le_left hN
  have h2N : 2 ≤ N := le_of_max_le_right hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast h2N
  have hlpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hDlog : D / Real.log N < ε / 2 := by
    rw [div_lt_iff₀ hlpos]
    have : 2 * (D + 1) / ε * ε = 2 * (D + 1) := by field_simp
    nlinarith
  -- upper estimate
  have hup := L_le c hk y N
  have hRN := abs_le.mp (hC N)
  have hdd : dP (Nat.primesBelow (y + 1)) = d y := rfl
  rw [hdd] at hRN
  have hdN := d_pos N
  have hdy := d_pos y
  -- lower estimate
  have hlow := L_ge c hk y N hyN
  have hbN : b ≤ d N * w c N := ciInf_le (klotzConstant_bdd c hk) N
  have hKN := hK N h2N
  have hfrac : (d y * w c y - d N * w c N) / d N ≤ (d y * w c y - b) * (K * Real.log N) := by
    calc (d y * w c y - d N * w c N) / d N ≤ (d y * w c y - b) / d N := by
          gcongr
      _ = (d y * w c y - b) * (d N)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (d y * w c y - b) * (K * Real.log N) := by
          apply mul_le_mul_of_nonneg_left hKN; linarith
  rw [Real.dist_eq, abs_lt]
  have hTpos := T_pos y
  constructor
  · -- `L/log N > b - ε`
    have h1 : L c N ≥ w c y * (d y * Real.log N - C) - (d y * w c y - b) * (K * Real.log N) - T y := by
      have : w c y * (d y * Real.log N - C) ≤ w c y * R (Nat.primesBelow (y + 1)) N :=
        mul_le_mul_of_nonneg_left (by linarith) hwy0
      linarith
    have h2 : L c N / Real.log N ≥ d y * w c y - (d y * w c y - b) * K - D / Real.log N := by
      rw [ge_iff_le, le_div_iff₀ hlpos]
      have e : (d y * w c y - (d y * w c y - b) * K - D / Real.log N) * Real.log N =
          w c y * (d y * Real.log N - C) - (d y * w c y - b) * (K * Real.log N) - T y := by
        rw [hD]; field_simp; ring
      rw [e]; linarith
    have h3 : (d y * w c y - b) * K ≤ η * K := by
      apply mul_le_mul_of_nonneg_right (by linarith) hK0.le
    have h4 : η * K ≤ ε / 2 := by nlinarith
    linarith
  · -- `L/log N < b + ε`
    have h1 : L c N ≤ d y * w c y * Real.log N + w c y * C := by
      have : w c y * R (Nat.primesBelow (y + 1)) N ≤ w c y * (d y * Real.log N + C) :=
        mul_le_mul_of_nonneg_left (by linarith) hwy0
      nlinarith
    have h2 : L c N / Real.log N ≤ d y * w c y + w c y * C / Real.log N := by
      rw [div_le_iff₀ hlpos, add_mul, div_mul_cancel₀ _ hlpos.ne']; linarith
    have h3 : w c y * C / Real.log N ≤ D / Real.log N := by
      gcongr; rw [hD]; linarith
    have h4 : η ≤ ε / 2 := by
      have : η ≤ η * (K + 1) := by nlinarith
      linarith
    linarith


/-! ## The supremum chain -/

/-- Free sets for the equation, as a type. -/
abbrev FreeSet (c : Fin k → ℤ) := {A : Set ℕ // IsFree c A}

instance FreeSet.nonempty (c : Fin k → ℤ) [NeZero k] : Nonempty (FreeSet c) :=
  ⟨⟨∅, isFree_empty c (Nat.pos_of_ne_zero (NeZero.ne k))⟩⟩

/-- **Existence of the limit.** `L(N) / log N` converges, to `inf_y d_y w_y`. -/
theorem tendsto_L_div_log (c : Fin k → ℤ) [NeZero k] :
    Tendsto (fun N : ℕ => L c N / Real.log N) atTop (𝓝 (klotzConstant c)) :=
  tendsto_L_div_log_of_pos c (Nat.pos_of_ne_zero (NeZero.ne k))

theorem H_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ H A N := by
  unfold H; exact Finset.sum_nonneg fun n _ => by positivity

theorem ratio_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ H A N / Real.log N :=
  div_nonneg (H_nonneg A N) (Real.log_natCast_nonneg N)

theorem ratio_le (c : Fin k → ℤ) {A : Set ℕ} (hA : IsFree c A) (N : ℕ) :
    H A N / Real.log N ≤ L c N / Real.log N :=
  div_le_div_of_nonneg_right (H_le_L c hA N) (Real.log_natCast_nonneg N)

theorem ratio_bddAbove (c : Fin k → ℤ) (hk : 0 < k) {A : Set ℕ} (hA : IsFree c A) :
    IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => H A N / Real.log N) :=
  (tendsto_L_div_log_of_pos c hk).isBoundedUnder_le.mono_le (Eventually.of_forall (ratio_le c hA))

theorem ratio_bddBelow (A : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => H A N / Real.log N) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall (ratio_nonneg A))

theorem liminf_le_limsup_ratio (c : Fin k → ℤ) (hk : 0 < k) {A : Set ℕ} (hA : IsFree c A) :
    liminf (fun N : ℕ => H A N / Real.log N) atTop ≤
      limsup (fun N : ℕ => H A N / Real.log N) atTop :=
  liminf_le_limsup (ratio_bddAbove c hk hA) (ratio_bddBelow A)

theorem limsup_ratio_le (c : Fin k → ℤ) (hk : 0 < k) {A : Set ℕ} (hA : IsFree c A) :
    limsup (fun N : ℕ => H A N / Real.log N) atTop ≤ klotzConstant c := by
  rw [← (tendsto_L_div_log_of_pos c hk).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall (ratio_le c hA))
    (ratio_bddBelow A).isCoboundedUnder_le (tendsto_L_div_log_of_pos c hk).isBoundedUnder_le

/-- **Main formalized statement (partial).** For every homogeneous linear equation
`∑ c i * n i = 0` with at least one variable:

* `L(N) / log N` converges (to `klotzConstant c = inf_y d_y w_y`);
* `sup_A liminf H_A(N)/log N ≤ sup_A limsup H_A(N)/log N ≤ lim L(N)/log N`.

The reverse inequality `lim L(N)/log N ≤ sup_A liminf H_A(N)/log N` (the construction of
Sections 2–5 of the written proof) is *not* formalized here. -/
theorem klotz_limit_exists_and_sup_le_limit (c : Fin k → ℤ) [NeZero k] :
    Tendsto (fun N : ℕ => L c N / Real.log N) atTop (𝓝 (klotzConstant c)) ∧
    (⨆ A : FreeSet c, liminf (fun N : ℕ => H A.1 N / Real.log N) atTop) ≤
      (⨆ A : FreeSet c, limsup (fun N : ℕ => H A.1 N / Real.log N) atTop) ∧
    (⨆ A : FreeSet c, limsup (fun N : ℕ => H A.1 N / Real.log N) atTop) ≤ klotzConstant c := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hbdd : BddAbove (Set.range fun A : FreeSet c =>
      limsup (fun N : ℕ => H A.1 N / Real.log N) atTop) :=
    ⟨klotzConstant c, by rintro _ ⟨A, rfl⟩; exact limsup_ratio_le c hk A.2⟩
  refine ⟨tendsto_L_div_log_of_pos c hk, ?_, ?_⟩
  · exact ciSup_mono hbdd fun A => liminf_le_limsup_ratio c hk A.2
  · exact ciSup_le fun A => limsup_ratio_le c hk A.2


/-! ## The full statement, and the cases in which it is proved here -/

/-- The full theorem of the written result for the equation `∑ c i * n i = 0`:
`lim L(N)/log N` exists and equals both `sup_A liminf H_A(N)/log N` and
`sup_A limsup H_A(N)/log N`. -/
def KlotzStatement (c : Fin k → ℤ) : Prop :=
  ∃ C : ℝ, Tendsto (fun N : ℕ => L c N / Real.log N) atTop (𝓝 C) ∧
    (⨆ A : FreeSet c, liminf (fun N : ℕ => H A.1 N / Real.log N) atTop) = C ∧
    (⨆ A : FreeSet c, limsup (fun N : ℕ => H A.1 N / Real.log N) atTop) = C

/-- What remains: the full statement is equivalent to the single inequality
`lim L(N)/log N ≤ sup_A liminf H_A(N)/log N`. -/
theorem klotzStatement_iff (c : Fin k → ℤ) [NeZero k] :
    KlotzStatement c ↔
      klotzConstant c ≤ ⨆ A : FreeSet c, liminf (fun N : ℕ => H A.1 N / Real.log N) atTop := by
  obtain ⟨hT, h1, h2⟩ := klotz_limit_exists_and_sup_le_limit c
  constructor
  · rintro ⟨C, hC, hl, -⟩
    rw [tendsto_nhds_unique hT hC, hl]
  · intro h
    exact ⟨klotzConstant c, hT, le_antisymm (h1.trans h2) h, le_antisymm h2 (h.trans h1)⟩

theorem harmonic_div_log_tendsto :
    Tendsto (fun N : ℕ => (harmonic N : ℝ) / Real.log N) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (2 / ε)
  filter_upwards [hlog, eventually_ge_atTop 2] with N hlogN hN
  simp only [Function.comp] at hlogN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hu := harmonic_le_one_add_log N
  have hl := log_add_one_le_harmonic N
  push_cast at hl
  have hmono : Real.log N ≤ Real.log (N + 1) := Real.log_le_log (by linarith) (by linarith)
  rw [Real.dist_eq, abs_lt]
  have e : (harmonic N : ℝ) / Real.log N - 1 = ((harmonic N : ℝ) - Real.log N) / Real.log N := by
    field_simp
  rw [e]
  have h1 : 1 / Real.log N < ε := by
    rw [div_lt_iff₀ hlpos]
    have : 2 / ε * ε = 2 := by field_simp
    nlinarith
  constructor
  · have : 0 ≤ ((harmonic N : ℝ) - Real.log N) / Real.log N :=
      div_nonneg (by linarith) hlpos.le
    linarith
  · calc ((harmonic N : ℝ) - Real.log N) / Real.log N ≤ 1 / Real.log N := by
          gcongr; linarith
      _ < ε := h1

theorem H_le_harmonic (A : Set ℕ) (N : ℕ) : H A N ≤ harmonic N := by
  classical
  rw [harmonic_eq_sum_Icc, H_eq_wt]; push_cast
  unfold wt
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))

theorem H_pos_set (N : ℕ) : H {n | 0 < n} N = harmonic N := by
  classical
  rw [harmonic_eq_sum_Icc, H_eq_wt]; push_cast
  unfold wt
  congr 1
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]; omega

/-- If the coefficients sum to zero, only the empty set is free and everything vanishes. -/
theorem klotzStatement_of_sum_eq_zero (c : Fin k → ℤ) [NeZero k] (hs : ∑ i, c i = 0) :
    KlotzStatement c := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hempty : ∀ A : Set ℕ, IsFree c A → A = ∅ := by
    intro A hA
    by_contra hne
    obtain ⟨n, hn⟩ := Set.nonempty_iff_ne_empty.mpr hne
    apply hA.2 (fun _ => n) (fun _ => hn)
    rw [← Finset.sum_mul, hs, zero_mul]
  have hH : ∀ A : FreeSet c, ∀ N : ℕ, H A.1 N / Real.log N = 0 := by
    intro A N
    rw [hempty A.1 A.2]
    unfold H; simp
  rw [klotzStatement_iff]
  have hL : ∀ N, L c N = 0 := by
    intro N
    obtain ⟨A, hA, hAL⟩ := exists_H_eq_L c hk N
    rw [← hAL, hempty A hA]; unfold H; simp
  have hC : klotzConstant c = 0 := by
    refine tendsto_nhds_unique (tendsto_L_div_log_of_pos c hk) ?_
    simp only [hL, zero_div]; exact tendsto_const_nhds
  rw [hC]
  have : (fun A : FreeSet c => liminf (fun N : ℕ => H A.1 N / Real.log N) atTop) = fun _ => 0 := by
    funext A; simp only [hH A]; exact liminf_const 0
  rw [this, ciSup_const]

/-- If all coefficients have the same sign and one is nonzero, every set of positive integers
is free, and the common value is `1`. -/
theorem klotzStatement_of_signDefinite (c : Fin k → ℤ) [NeZero k]
    (hsign : (∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0)) (hne : ∃ i, c i ≠ 0) : KlotzStatement c := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨j, hj⟩ := hne
  have hfree : IsFree c {n | 0 < n} := by
    refine ⟨fun n hn => hn, fun x hx hsum => ?_⟩
    have hxj : (0 : ℤ) < x j := by exact_mod_cast hx j
    rcases hsign with h | h
    · have hpos : 0 < ∑ i, c i * (x i : ℤ) := by
        calc (0 : ℤ) < c j * x j := mul_pos (lt_of_le_of_ne (h j) (Ne.symm hj)) hxj
          _ ≤ ∑ i, c i * (x i : ℤ) := Finset.single_le_sum (f := fun i => c i * (x i : ℤ))
              (fun i _ => mul_nonneg (h i) (Nat.cast_nonneg _)) (Finset.mem_univ j)
      omega
    · have h1 : -c j * x j ≤ ∑ i, -c i * (x i : ℤ) :=
        Finset.single_le_sum (f := fun i => -c i * (x i : ℤ))
          (fun i _ => mul_nonneg (by linarith [h i]) (Nat.cast_nonneg _)) (Finset.mem_univ j)
      have h2 : ∑ i, -c i * (x i : ℤ) = -∑ i, c i * (x i : ℤ) := by
        rw [← Finset.sum_neg_distrib]; simp [neg_mul]
      have h3 : 0 < -c j * x j := mul_pos (by have := h j; omega) hxj
      omega
  rw [klotzStatement_iff]
  obtain ⟨hT, -, -⟩ := klotz_limit_exists_and_sup_le_limit c
  have hC1 : klotzConstant c ≤ 1 := by
    refine le_of_tendsto_of_tendsto' hT harmonic_div_log_tendsto fun N => ?_
    obtain ⟨A, -, hAL⟩ := exists_H_eq_L c hk N
    rw [← hAL]
    exact div_le_div_of_nonneg_right (H_le_harmonic A N) (Real.log_natCast_nonneg N)
  have hpos : liminf (fun N : ℕ => H {n | 0 < n} N / Real.log N) atTop = 1 := by
    simp only [H_pos_set]; exact harmonic_div_log_tendsto.liminf_eq
  have hbdd : BddAbove (Set.range fun A : FreeSet c =>
      liminf (fun N : ℕ => H A.1 N / Real.log N) atTop) :=
    ⟨klotzConstant c, by
      rintro _ ⟨A, rfl⟩
      exact (liminf_le_limsup_ratio c hk A.2).trans (limsup_ratio_le c hk A.2)⟩
  calc klotzConstant c ≤ 1 := hC1
    _ = liminf (fun N : ℕ => H (⟨{n | 0 < n}, hfree⟩ : FreeSet c).1 N / Real.log N) atTop :=
        hpos.symm
    _ ≤ _ := le_ciSup hbdd (⟨{n | 0 < n}, hfree⟩ : FreeSet c)


/-- If one free set is optimal at every cutoff, the full statement holds. -/
theorem klotzStatement_of_universal (c : Fin k → ℤ) [NeZero k] (E : Set ℕ) (hE : IsFree c E)
    (hopt : ∀ A : Set ℕ, IsFree c A → ∀ N, H A N ≤ H E N) : KlotzStatement c := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hLE : ∀ N, L c N = H E N := by
    intro N
    obtain ⟨A, hA, hAL⟩ := exists_H_eq_L c hk N
    exact le_antisymm (hAL ▸ hopt A hA N) (H_le_L c hE N)
  rw [klotzStatement_iff]
  have hT := tendsto_L_div_log_of_pos c hk
  simp only [hLE] at hT
  have hbdd : BddAbove (Set.range fun A : FreeSet c =>
      liminf (fun N : ℕ => H A.1 N / Real.log N) atTop) :=
    ⟨klotzConstant c, by
      rintro _ ⟨A, rfl⟩
      exact (liminf_le_limsup_ratio c hk A.2).trans (limsup_ratio_le c hk A.2)⟩
  calc klotzConstant c = liminf (fun N : ℕ => H (⟨E, hE⟩ : FreeSet c).1 N / Real.log N) atTop :=
        hT.liminf_eq.symm
    _ ≤ _ := le_ciSup hbdd (⟨E, hE⟩ : FreeSet c)

/-! ## Two nonzero coefficients of opposite signs -/

/-- Avoiding all pairs `{Q m, P m}`. -/
def PairFree (P Q : ℕ) (A : Set ℕ) : Prop := (∀ n ∈ A, 0 < n) ∧ ∀ m, Q * m ∈ A → P * m ∉ A

/-- The exponent of the largest power of `Q` dividing `n`. -/
noncomputable def qval (Q n : ℕ) : ℕ := Nat.findGreatest (fun v => Q ^ v ∣ n) n

theorem qval_dvd (Q n : ℕ) : Q ^ qval Q n ∣ n :=
  Nat.findGreatest_spec (P := fun v => Q ^ v ∣ n) (Nat.zero_le n) (by simp)

theorem le_qval {Q n v : ℕ} (hQ : 2 ≤ Q) (hn : 0 < n) (h : Q ^ v ∣ n) : v ≤ qval Q n := by
  have h1 : Q ^ v ≤ n := Nat.le_of_dvd hn h
  have h2 : v < 2 ^ v := Nat.lt_two_pow_self
  have h3 : 2 ^ v ≤ Q ^ v := Nat.pow_le_pow_left hQ v
  exact Nat.le_findGreatest (P := fun v => Q ^ v ∣ n) (by omega) h

theorem qval_mul_Q {Q m : ℕ} (hQ : 2 ≤ Q) (hm : 0 < m) : qval Q (Q * m) = qval Q m + 1 := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have h1 : Q ^ (qval Q m + 2) ∣ Q * m :=
      (Nat.pow_dvd_pow Q (by omega)).trans (qval_dvd Q (Q * m))
    rw [show qval Q m + 2 = (qval Q m + 1) + 1 by ring, pow_succ'] at h1
    have h2 : Q ^ (qval Q m + 1) ∣ m := Nat.dvd_of_mul_dvd_mul_left (by omega) h1
    have := le_qval hQ hm h2
    omega
  · apply le_qval hQ (by positivity)
    rw [pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left Q (qval_dvd Q m)

theorem qval_mul_P {P Q m : ℕ} (hQ : 2 ≤ Q) (hcop : Nat.Coprime P Q) (hP : 0 < P) (hm : 0 < m) :
    qval Q (P * m) = qval Q m := by
  apply le_antisymm
  · apply le_qval hQ hm
    exact (Nat.Coprime.pow_left _ hcop.symm).dvd_of_dvd_mul_left (qval_dvd Q (P * m))
  · exact le_qval hQ (by positivity) (Dvd.dvd.mul_left (qval_dvd Q m) P)

/-- The numbers whose `Q`-exponent is even. -/
def evenQ (Q : ℕ) : Set ℕ := {n | 0 < n ∧ Even (qval Q n)}

theorem evenQ_pairFree {P Q : ℕ} (hQ : 2 ≤ Q) (hcop : Nat.Coprime P Q) (hP : 0 < P) :
    PairFree P Q (evenQ Q) := by
  refine ⟨fun n hn => hn.1, fun m hQm hPm => ?_⟩
  have hm : 0 < m := Nat.pos_of_mul_pos_left hQm.1
  have h1 := hQm.2
  have h2 := hPm.2
  rw [qval_mul_Q hQ hm] at h1
  rw [qval_mul_P hQ hcop hP hm] at h2
  exact (Nat.not_even_iff_odd.mpr (Even.add_one h2)) h1

theorem H_le_H_evenQ {P Q : ℕ} (hPQ : P < Q) (hcop : Nat.Coprime P Q) (hP : 0 < P)
    (A : Set ℕ) (hA : PairFree P Q A) (N : ℕ) : H A N ≤ H (evenQ Q) N := by
  classical
  have hQ : 2 ≤ Q := by
    rcases Nat.lt_or_ge Q 2 with h | h
    · exfalso
      interval_cases Q
      · omega
      · have : P = 0 := by omega
        omega
    · exact h
  rw [H_eq_wt, H_eq_wt]
  set AN := (Icc 1 N).filter (· ∈ A)
  set EN := (Icc 1 N).filter (· ∈ evenQ Q)
  set Ae := AN.filter (fun n => Even (qval Q n))
  set Ao := AN.filter (fun n => ¬ Even (qval Q n))
  set φ : ℕ → ℕ := fun n => P * (n / Q)
  have hAN : ∀ n ∈ AN, 0 < n ∧ n ≤ N ∧ n ∈ A := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_Icc] at h1; exact ⟨by omega, h1.2, h2⟩
  -- for `n ∈ Ao`, `Q ∣ n`
  have hQdvd : ∀ n ∈ Ao, Q ∣ n ∧ 0 < n / Q := by
    intro n hn
    obtain ⟨hnA, hodd⟩ := Finset.mem_filter.mp hn
    have hn0 := (hAN n hnA).1
    have hv : 1 ≤ qval Q n := by
      rcases Nat.eq_zero_or_pos (qval Q n) with h | h
      · rw [h] at hodd; exact absurd ⟨0, rfl⟩ hodd
      · exact h
    have hd : Q ∣ n := by
      have := (Nat.pow_dvd_pow Q hv).trans (qval_dvd Q n); rwa [pow_one] at this
    exact ⟨hd, Nat.div_pos (Nat.le_of_dvd hn0 hd) (by omega)⟩
  have hinj : Set.InjOn φ (Ao : Set ℕ) := by
    intro a ha b hb hab
    have h1 := Nat.eq_of_mul_eq_mul_left hP hab
    rw [← Nat.div_mul_cancel (hQdvd a ha).1, ← Nat.div_mul_cancel (hQdvd b hb).1, h1]
  have hφ : ∀ n ∈ Ao, 0 < φ n ∧ φ n ≤ n ∧ φ n ∉ A ∧ φ n ∈ EN := by
    intro n hn
    obtain ⟨hd, hpos⟩ := hQdvd n hn
    obtain ⟨hnA, hodd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnN, hnAA⟩ := hAN n hnA
    have hle : P * (n / Q) ≤ n := by
      calc P * (n / Q) ≤ Q * (n / Q) := Nat.mul_le_mul_right _ hPQ.le
        _ = n := Nat.mul_div_cancel' hd
    have hφpos : 0 < P * (n / Q) := Nat.mul_pos hP hpos
    refine ⟨hφpos, hle, ?_, ?_⟩
    · exact hA.2 (n / Q) (by rw [Nat.mul_div_cancel' hd]; exact hnAA)
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hφpos, hle.trans hnN⟩, hφpos, ?_⟩
    have hv : qval Q n = qval Q (n / Q) + 1 := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd]
      exact qval_mul_Q hQ hpos
    show Even (qval Q (P * (n / Q)))
    rw [qval_mul_P hQ hcop hP hpos]
    rw [hv, Nat.even_add_one, not_not] at hodd
    exact hodd
  have hsplit : wt AN = wt Ae + wt Ao := by
    unfold wt; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hAo : wt Ao ≤ wt (Ao.image φ) := by
    unfold wt
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨h1, h2, -, -⟩ := hφ n hn
    exact inv_anti₀ (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hdisj : Disjoint Ae (Ao.image φ) := by
    rw [Finset.disjoint_left]
    intro x hxe hxi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hxi
    exact (hφ n hn).2.2.1 (hAN _ (Finset.mem_filter.mp hxe).1).2.2
  have hsub : Ae ∪ Ao.image φ ⊆ EN := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨hxA, hev⟩ := Finset.mem_filter.mp h
      obtain ⟨hx0, hxN, -⟩ := hAN x hxA
      rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hx0, hxN⟩, hx0, hev⟩
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      exact (hφ n hn).2.2.2
  have hU : wt Ae + wt (Ao.image φ) ≤ wt EN := by
    unfold wt
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  linarith


/-- `evenQ Q` is optimal at every cutoff among pair-free sets. -/
theorem pairFree_universal {P Q : ℕ} (hPQ : P < Q) (hcop : Nat.Coprime P Q) (hP : 0 < P) :
    PairFree P Q (evenQ Q) ∧ ∀ A, PairFree P Q A → ∀ N, H A N ≤ H (evenQ Q) N :=
  ⟨evenQ_pairFree (by omega) hcop hP, fun A hA N => H_le_H_evenQ hPQ hcop hP A hA N⟩

/-- **Two nonzero coefficients of opposite signs.** For `a x_i - b x_j = 0`
(all other coefficients zero) the full statement holds; here a single free set
(numbers with an even exponent of `Q = max(a,b)/gcd(a,b)`) is optimal at every cutoff. -/
theorem klotzStatement_of_two_opposite (c : Fin k → ℤ) [NeZero k] (i j : Fin k) (hij : i ≠ j)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hci : c i = a) (hcj : c j = -b)
    (hzero : ∀ l, l ≠ i → l ≠ j → c l = 0) : KlotzStatement c := by
  have hsum : ∀ x : Fin k → ℕ, ∑ l, c l * (x l : ℤ) = a * x i - b * x j := by
    intro x
    rw [Fintype.sum_eq_add i j hij (fun l hl => by rw [hzero l hl.1 hl.2, zero_mul]), hci, hcj]
    ring
  by_cases hab : a = b
  · apply klotzStatement_of_sum_eq_zero
    rw [Fintype.sum_eq_add i j hij (fun l hl => hzero l hl.1 hl.2), hci, hcj, hab]; ring
  set g := Nat.gcd a b with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set a' := a / g
  set b' := b / g
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg0
  have ha' : a = a' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have hb' : b = b' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  have ha'0 : 0 < a' := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at ha'; omega)
  have hb'0 : 0 < b' := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hb'; omega)
  have hne : a' ≠ b' := by intro h; apply hab; rw [ha', hb', h]
  -- solutions of `a x = b y`
  have hsol : ∀ x y : ℕ, a * x = b * y → ∃ m, x = b' * m ∧ y = a' * m := by
    intro x y hxy
    rw [ha', hb', mul_assoc, mul_assoc, mul_comm g x, mul_comm g y, ← mul_assoc, ← mul_assoc] at hxy
    have h1 : a' * x = b' * y := Nat.eq_of_mul_eq_mul_right hg0 hxy
    have h2 : b' ∣ x := hcop.symm.dvd_of_dvd_mul_left ⟨y, h1⟩
    obtain ⟨m, rfl⟩ := h2
    refine ⟨m, rfl, ?_⟩
    have : b' * (a' * m) = b' * y := by rw [← h1]; ring
    exact (Nat.eq_of_mul_eq_mul_left hb'0 this).symm
  set P := min a' b'
  set Q := max a' b'
  have hPQ : P < Q := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [P, Q, min_eq_left h.le, max_eq_right h.le]; exact h
    · simp only [P, Q, min_eq_right h.le, max_eq_left h.le]; exact h
  have hP0 : 0 < P := lt_min ha'0 hb'0
  have hcopPQ : Nat.Coprime P Q := by
    rcases le_total a' b' with h | h
    · simp only [P, Q, min_eq_left h, max_eq_right h]; exact hcop
    · simp only [P, Q, min_eq_right h, max_eq_left h]; exact hcop.symm
  -- membership of the pair in `A`
  have hpair : ∀ (A : Set ℕ) (m : ℕ), (b' * m ∈ A ∧ a' * m ∈ A) ↔ (Q * m ∈ A ∧ P * m ∈ A) := by
    intro A m
    rcases le_total a' b' with h | h
    · simp only [P, Q, min_eq_left h, max_eq_right h]
    · simp only [P, Q, min_eq_right h, max_eq_left h]; tauto
  have hfwd : ∀ A, IsFree c A → PairFree P Q A := by
    intro A hA
    refine ⟨hA.1, fun m hQm hPm => ?_⟩
    obtain ⟨hb'm, ha'm⟩ := (hpair A m).mpr ⟨hQm, hPm⟩
    apply hA.2 (fun l => if l = i then b' * m else if l = j then a' * m else Q * m)
    · intro l
      split_ifs <;> assumption
    · rw [hsum]
      have e1 : (if i = i then b' * m else if i = j then a' * m else Q * m) = b' * m := by simp
      have e2 : (if j = i then b' * m else if j = j then a' * m else Q * m) = a' * m := by
        simp [hij.symm]
      rw [e1, e2, ha', hb']; push_cast; ring
  have hbwd : ∀ A, PairFree P Q A → IsFree c A := by
    intro A hA
    refine ⟨hA.1, fun x hx h0 => ?_⟩
    rw [hsum] at h0
    have hxy : a * x i = b * x j := by
      have : (a : ℤ) * x i = b * x j := by linarith
      exact_mod_cast this
    obtain ⟨m, hxi, hxj⟩ := hsol _ _ hxy
    have hm := (hpair A m).mp ⟨hxi ▸ hx i, hxj ▸ hx j⟩
    exact hA.2 m hm.1 hm.2
  obtain ⟨hE, hopt⟩ := pairFree_universal hPQ hcopPQ hP0
  exact klotzStatement_of_universal c (evenQ Q) (hbwd _ hE) (fun A hA N => hopt A (hfwd A hA) N)


/-- The full statement holds whenever at most two coefficients are nonzero. -/
theorem klotzStatement_of_card_nonzero_le_two (c : Fin k → ℤ) [NeZero k]
    (h : (Finset.univ.filter (fun i => c i ≠ 0)).card ≤ 2) : KlotzStatement c := by
  set S := Finset.univ.filter (fun i => c i ≠ 0) with hS
  have hout : ∀ l, l ∉ S → c l = 0 := by
    intro l hl; by_contra h'; exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h'⟩)
  have hin : ∀ l, l ∈ S → c l ≠ 0 := fun l hl => (Finset.mem_filter.mp hl).2
  interval_cases hcard : S.card
  · apply klotzStatement_of_sum_eq_zero
    rw [Finset.card_eq_zero] at hcard
    exact Finset.sum_eq_zero fun l _ => hout l (by rw [hcard]; exact Finset.notMem_empty l)
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have hci := hin i (by rw [hi]; exact Finset.mem_singleton_self i)
    have h0 : ∀ l, l ≠ i → c l = 0 := fun l hl => hout l (by rw [hi]; simpa using hl)
    apply klotzStatement_of_signDefinite c _ ⟨i, hci⟩
    rcases lt_or_gt_of_ne hci with h' | h'
    · right; intro l
      by_cases hl : l = i
      · rw [hl]; exact h'.le
      · rw [h0 l hl]
    · left; intro l
      by_cases hl : l = i
      · rw [hl]; exact h'.le
      · rw [h0 l hl]
  · obtain ⟨i, j, hij, hij'⟩ := Finset.card_eq_two.mp hcard
    have hci := hin i (by rw [hij']; simp)
    have hcj := hin j (by rw [hij']; simp)
    have h0 : ∀ l, l ≠ i → l ≠ j → c l = 0 := fun l h1 h2 =>
      hout l (by rw [hij']; simp [h1, h2])
    have hall : ∀ l, l = i ∨ l = j ∨ c l = 0 := by
      intro l
      by_cases h1 : l = i
      · exact Or.inl h1
      · by_cases h2 : l = j
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (h0 l h1 h2))
    rcases lt_or_gt_of_ne hci with hi | hi <;> rcases lt_or_gt_of_ne hcj with hj | hj
    · apply klotzStatement_of_signDefinite c _ ⟨i, hci⟩
      right; intro l
      rcases hall l with rfl | rfl | h'
      · exact hi.le
      · exact hj.le
      · rw [h']
    · -- `c i < 0 < c j`
      apply klotzStatement_of_two_opposite c j i (Ne.symm hij) (c j).toNat (-c i).toNat
        (by omega) (by omega) (by omega) (by omega)
      intro l h1 h2; exact h0 l h2 h1
    · -- `c j < 0 < c i`
      apply klotzStatement_of_two_opposite c i j hij (c i).toNat (-c j).toNat
        (by omega) (by omega) (by omega) (by omega)
      exact h0
    · apply klotzStatement_of_signDefinite c _ ⟨i, hci⟩
      left; intro l
      rcases hall l with rfl | rfl | h'
      · exact hi.le
      · exact hj.le
      · rw [h']

end KlotzLinearEquation

#print axioms KlotzLinearEquation.klotz_limit_exists_and_sup_le_limit
#print axioms KlotzLinearEquation.klotzStatement_iff
#print axioms KlotzLinearEquation.klotzStatement_of_card_nonzero_le_two
#print axioms KlotzLinearEquation.klotzStatement_of_sum_eq_zero
#print axioms KlotzLinearEquation.klotzStatement_of_signDefinite
#print axioms KlotzLinearEquation.klotzStatement_of_two_opposite
#print axioms KlotzLinearEquation.tendsto_L_div_log
