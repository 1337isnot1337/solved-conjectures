module

public import Conjectures.KlotzLinearEquation
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic

/-! # The three logarithmic densities of a homogeneous system (Klotz)

A homogeneous system is a nonempty collection of nonempty finite sets of positive integers,
closed under multiplication by every positive integer. A set of positive integers is free if it
contains no member of the system. With `H_A(x) = ∑_{n ≤ x, n ∈ A} 1/n` and
`L(x) = max_{A free} H_A(x)`, put

* `a = sup_A liminf H_A(x) / log x` (`HomogeneousSystem.bestLower`),
* `b = sup_A limsup H_A(x) / log x` (`HomogeneousSystem.bestUpper`),
* `c = lim L(x) / log x` (`HomogeneousSystem.HasFiniteCoefficient`).

This file proves the complete theorem of `results/klotz-logarithmic-density/proof.md`:

* `klotz_range`: `c` always exists and `0 ≤ a ≤ b ≤ c < 1`;
* `klotz_realization`: every such triple is attained by a system in which every forbidden set is a
  pair `{x, r x}` with `r ≥ 2`, and with free sets attaining both suprema;
* `klotz_exact_range`: the two statements combined.

The convergence argument generalizes the one in `Conjectures.KlotzLinearEquation` from one linear
equation to all hereditary dilation-invariant families (`Fam`). The bound for primitive sets uses
random multiplication by primes in place of Sperner's theorem, and the continuous family of
divisor-closed sets uses the weights `2^{-p}`; the rest follows the written proof.
-/

@[expose] public section

namespace KlotzLogarithmicDensity

open Finset Filter Topology
open KlotzLinearEquation (wt H sp rp d Rough R RF RS T sp_smooth rp_rough sp_mul_rp rp_pos rp_dvd rp_le
  d_pos wt_le_d_inv invHom sum_le_euler rough_iff rp_mem_RS wt_RS H_eq_wt H_coe tail_le d_split
  d_inv_le_log T_pos R_asymp dP H_nonneg ratio_nonneg ratio_bddBelow harmonic_div_log_tendsto
  H_le_harmonic H_pos_set)

/-! ## Dilation-invariant hereditary families -/

/-- A hereditary, dilation-invariant family of sets of positive integers. The admissible sets of
any homogeneous system form such a family (`HomogeneousSystem.fam` below). -/
structure Fam where
  /-- The admissible sets. -/
  Free : Set ℕ → Prop
  empty : Free ∅
  pos : ∀ {A}, Free A → ∀ n ∈ A, 0 < n
  mono : ∀ {A B}, Free A → B ⊆ A → Free B
  dilate : ∀ {A}, Free A → ∀ m, Free {s | m * s ∈ A}

/-- `L(N)`: the largest value of `H_A(N)` over admissible sets `A`. -/
noncomputable def L (c : Fam) (N : ℕ) : ℝ := sSup {h | ∃ A, c.Free A ∧ H A N = h}

/-- `w_y`: the supremum of reciprocal weights of finite free sets of `y`-smooth numbers. -/
noncomputable def w (c : Fam) (y : ℕ) : ℝ :=
  sSup {t | ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) ∧ c.Free ↑F ∧ wt F = t}

theorem w_bdd (c : Fam) (y : ℕ) :
    BddAbove {t | ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) ∧ c.Free ↑F ∧
      wt F = t} :=
  ⟨(d y)⁻¹, by rintro t ⟨F, hF, -, rfl⟩; exact wt_le_d_inv y F hF⟩

theorem wt_le_w (c : Fam) (y : ℕ) (F : Finset ℕ)
    (hF : ∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) (hfree : c.Free ↑F) : wt F ≤ w c y :=
  le_csSup (w_bdd c y) ⟨F, hF, hfree, rfl⟩

theorem w_nonneg (c : Fam) (y : ℕ) : 0 ≤ w c y := by
  have := wt_le_w c y ∅ (by simp) (by simpa using c.empty)
  simpa [wt] using this

theorem w_le (c : Fam) (y : ℕ) : w c y ≤ (d y)⁻¹ :=
  csSup_le ⟨_, ∅, by simp, by simpa using c.empty, rfl⟩
    (by rintro t ⟨F, hF, -, rfl⟩; exact wt_le_d_inv y F hF)

/-- A finite free set inside `m` times the `y`-smooth numbers has weight at most `w_y / m`. -/
theorem wt_fiber_le (c : Fam) (y m : ℕ) (hm : 0 < m) (G : Finset ℕ)
    (hG : c.Free ↑G) (hGm : ∀ n ∈ G, ∃ s ∈ Nat.smoothNumbers (y + 1), n = m * s) :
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
  have hfree : c.Free ↑G' := by
    refine c.mono (c.dilate hG m) ?_
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t, -, rfl⟩ := hGm a ha
    simpa [Nat.mul_div_cancel_left _ hm] using ha
  rw [hwt, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (wt_le_w c y G' hsm hfree) (inv_nonneg.mpr hmR.le)


/-! ## Harmonic sums over numbers avoiding a finite set of primes -/

theorem L_set_finite (c : Fam) (N : ℕ) :
    {h | ∃ A, c.Free A ∧ H A N = h}.Finite := by
  classical
  apply ((Icc 1 N).powerset.finite_toSet.image wt).subset
  rintro h ⟨A, -, rfl⟩
  refine ⟨(Icc 1 N).filter (· ∈ A), ?_, (H_eq_wt A N).symm⟩
  rw [Finset.mem_coe, Finset.mem_powerset]; exact Finset.filter_subset _ _

theorem L_set_nonempty (c : Fam) (N : ℕ) :
    {h | ∃ A, c.Free A ∧ H A N = h}.Nonempty := ⟨_, ∅, c.empty, rfl⟩

theorem H_le_L (c : Fam) {A : Set ℕ} (hA : c.Free A) (N : ℕ) : H A N ≤ L c N :=
  le_csSup (L_set_finite c N).bddAbove ⟨A, hA, rfl⟩

theorem exists_H_eq_L (c : Fam) (N : ℕ) :
    ∃ A, c.Free A ∧ H A N = L c N :=
  (L_set_nonempty c N).csSup_mem (L_set_finite c N)

theorem wt_le_L (c : Fam) (N : ℕ) (F : Finset ℕ) (hF : F ⊆ Icc 1 N)
    (hfree : c.Free ↑F) : wt F ≤ L c N := by
  rw [← H_coe F N hF]; exact H_le_L c hfree N

/-! ## Decomposition by rough parts -/

/-- The fiber of a free finite set over a fixed `y`-rough part has weight at most `w_y / m`. -/
theorem wt_fiber_rp_le (c : Fam) (y : ℕ) (F : Finset ℕ) (hF : c.Free ↑F) (m : ℕ)
    (hm : 0 < m) : wt (F.filter (fun n => rp y n = m)) ≤ w c y / m := by
  apply wt_fiber_le c y m hm _ (c.mono hF (by intro n hn; exact (Finset.mem_filter.mp hn).1))
  intro n hn
  obtain ⟨hnF, hnm⟩ := Finset.mem_filter.mp hn
  have hn0 : n ≠ 0 := (c.pos hF n hnF).ne'
  refine ⟨sp y n, sp_smooth y n, ?_⟩
  rw [← hnm, mul_comm, sp_mul_rp y n hn0]


/-- Upper bound: `L(N) ≤ w_y · R_y(N)`. -/
theorem L_le (c : Fam) (y N : ℕ) :
    L c N ≤ w c y * R (Nat.primesBelow (y + 1)) N := by
  classical
  obtain ⟨A, hA, hAL⟩ := exists_H_eq_L c N
  rw [← hAL, H_eq_wt]
  set F := (Icc 1 N).filter (· ∈ A) with hFdef
  have hFfree : c.Free ↑F := c.mono hA (by intro n hn; exact (Finset.mem_filter.mp hn).2)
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



theorem L_ge_aux (c : Fam) (y N : ℕ) (hyN : y ≤ N) (F : Finset ℕ)
    (hFs : ∀ n ∈ F, n ∈ Nat.smoothNumbers (N + 1)) (hFfree : c.Free ↑F) :
    w c y * R (Nat.primesBelow (y + 1)) N - L c N ≤ w c y * (d y / d N) - wt F + T y := by
  classical
  set Q := (Nat.primesBelow (N + 1)).filter (fun p => ¬ p ≤ y) with hQ
  set M := F.image (rp y) ∪ RS y N with hMdef
  set G : ℕ → Finset ℕ := fun m => F.filter (fun n => rp y n = m) with hGdef
  have hF0 : ∀ n ∈ F, n ≠ 0 := fun n hn => (c.pos hFfree n hn).ne'
  have hwy0 := w_nonneg c y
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
  have hF'free : c.Free ↑F' := c.mono hFfree (by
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
theorem L_ge (c : Fam) (y N : ℕ) (hyN : y ≤ N) :
    w c y * R (Nat.primesBelow (y + 1)) N - L c N ≤
      (d y * w c y - d N * w c N) / d N + T y := by
  have hdN := d_pos N
  have e : (d y * w c y - d N * w c N) / d N = w c y * (d y / d N) - w c N := by
    field_simp
  rw [e]
  apply le_of_forall_pos_lt_add
  intro δ hδ
  obtain ⟨t, ⟨F, hFs, hFfree, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
    (⟨_, ∅, by simp, by simpa using c.empty, rfl⟩ :
      {t | ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ Nat.smoothNumbers (N + 1)) ∧ c.Free ↑F ∧
        wt F = t}.Nonempty) (show w c N - δ < w c N by linarith)
  have := L_ge_aux c y N hyN F hFs hFfree
  linarith



/-- The limiting constant `b = inf_y d_y w_y`. -/
noncomputable def coeff (c : Fam) : ℝ := ⨅ y : ℕ, d y * w c y

theorem coeff_bdd (c : Fam) :
    BddBelow (Set.range fun y : ℕ => d y * w c y) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact mul_nonneg (d_pos y).le (w_nonneg c y)⟩

/-- Existence of the limit, with the explicit hypothesis `0 < k`; see `tendsto_L_div_log`. -/
theorem tendsto_L_div_log_of_pos (c : Fam) :
    Tendsto (fun N : ℕ => L c N / Real.log N) atTop (𝓝 (coeff c)) := by
  set b := coeff c with hb
  obtain ⟨K, hK0, hK⟩ := d_inv_le_log
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (2 * (K + 1)) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηK : η * (K + 1) = ε / 2 := by rw [hη]; field_simp
  obtain ⟨y, hy⟩ : ∃ y : ℕ, d y * w c y < b + η :=
    exists_lt_of_ciInf_lt (show b < b + η by linarith)
  have hby : b ≤ d y * w c y := ciInf_le (coeff_bdd c) y
  obtain ⟨C, hC⟩ := R_asymp (Nat.primesBelow (y + 1)) (fun p hp => Nat.prime_of_mem_primesBelow hp)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hwy0 := w_nonneg c y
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
  have hup := L_le c y N
  have hRN := abs_le.mp (hC N)
  have hdd : dP (Nat.primesBelow (y + 1)) = d y := rfl
  rw [hdd] at hRN
  have hdN := d_pos N
  have hdy := d_pos y
  -- lower estimate
  have hlow := L_ge c y N hyN
  have hbN : b ≤ d N * w c N := ciInf_le (coeff_bdd c) N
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
abbrev FreeSet (c : Fam) := {A : Set ℕ // c.Free A}


theorem ratio_le (c : Fam) {A : Set ℕ} (hA : c.Free A) (N : ℕ) :
    H A N / Real.log N ≤ L c N / Real.log N :=
  div_le_div_of_nonneg_right (H_le_L c hA N) (Real.log_natCast_nonneg N)

theorem ratio_bddAbove (c : Fam) {A : Set ℕ} (hA : c.Free A) :
    IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => H A N / Real.log N) :=
  (tendsto_L_div_log_of_pos c).isBoundedUnder_le.mono_le (Eventually.of_forall (ratio_le c hA))

theorem ratio_bddBelow (A : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ => H A N / Real.log N) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall (ratio_nonneg A))

theorem liminf_le_limsup_ratio (c : Fam) {A : Set ℕ} (hA : c.Free A) :
    liminf (fun N : ℕ => H A N / Real.log N) atTop ≤
      limsup (fun N : ℕ => H A N / Real.log N) atTop :=
  liminf_le_limsup (ratio_bddAbove c hA) (ratio_bddBelow A)

theorem limsup_ratio_le (c : Fam) {A : Set ℕ} (hA : c.Free A) :
    limsup (fun N : ℕ => H A N / Real.log N) atTop ≤ coeff c := by
  rw [← (tendsto_L_div_log_of_pos c).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall (ratio_le c hA))
    (ratio_bddBelow A).isCoboundedUnder_le (tendsto_L_div_log_of_pos c).isBoundedUnder_le

/-! ## Bounding the limiting coefficient -/

theorem coeff_le (c : Fam) (y : ℕ) : coeff c ≤ d y * w c y := ciInf_le (coeff_bdd c) y

theorem coeff_nonneg (c : Fam) : 0 ≤ coeff c :=
  le_ciInf fun y => mul_nonneg (d_pos y).le (w_nonneg c y)

theorem coeff_le_of (c : Fam) (y : ℕ) (t : ℝ)
    (h : ∀ F : Finset ℕ, (∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) → c.Free ↑F →
      d y * wt F ≤ t) : coeff c ≤ t := by
  refine (coeff_le c y).trans ?_
  have hd := d_pos y
  have : w c y ≤ t / d y := by
    refine csSup_le ⟨_, ∅, by simp, by simpa using c.empty, rfl⟩ ?_
    rintro _ ⟨F, hF, hf, rfl⟩
    rw [le_div_iff₀ hd, mul_comm]; exact h F hF hf
  rw [le_div_iff₀ hd] at this
  linarith

theorem le_coeff_of (c : Fam) (t : ℝ)
    (h : ∀ y : ℕ, ∀ δ > 0, ∃ F : Finset ℕ, (∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) ∧
      c.Free ↑F ∧ t - δ ≤ d y * wt F) : t ≤ coeff c := by
  refine le_ciInf fun y => le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨F, hF, hf, hle⟩ := h y δ hδ
  have := mul_le_mul_of_nonneg_left (wt_le_w c y F hF hf) (d_pos y).le
  linarith

/-! ## The probability model on smooth numbers -/

open Classical in
/-- Weight `1/n` on the `y`-smooth numbers, and zero elsewhere. -/
noncomputable def g (y n : ℕ) : ℝ := if n ∈ Nat.smoothNumbers (y + 1) then (n : ℝ)⁻¹ else 0

theorem g_nonneg (y n : ℕ) : 0 ≤ g y n := by
  unfold g; split_ifs
  · positivity
  · exact le_rfl

theorem g_of_mem {y n : ℕ} (h : n ∈ Nat.smoothNumbers (y + 1)) : g y n = (n : ℝ)⁻¹ := by
  simp [g, h]

theorem hasSum_g (y : ℕ) : HasSum (g y) (d y)⁻¹ := by
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := invHom) (fun {p} hp => by
      show ‖((p : ℝ)⁻¹)‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (y + 1)).2
  have h2 := (hasSum_subtype_iff_indicator (f := fun n => invHom n)).mp h
  unfold d
  rw [← Finset.prod_inv_distrib]
  change HasSum _ (∏ p ∈ Nat.primesBelow (y + 1), (1 - invHom p)⁻¹)
  convert h2 using 1
  funext n
  by_cases hn : n ∈ Nat.smoothNumbers (y + 1)
  · rw [Set.indicator_of_mem hn, g_of_mem hn]; rfl
  · rw [Set.indicator_of_notMem hn]; simp [g, hn]

theorem smooth_mul_iff {y q n : ℕ} (hq : q ∈ Nat.smoothNumbers (y + 1)) :
    q * n ∈ Nat.smoothNumbers (y + 1) ↔ n ∈ Nat.smoothNumbers (y + 1) := by
  constructor
  · intro h
    exact Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left n q)
  · intro h; exact Nat.mul_mem_smoothNumbers hq h

theorem hasSum_g_dvd (y q : ℕ) (hq : q ∈ Nat.smoothNumbers (y + 1)) :
    HasSum (fun n => (if q ∣ n then 1 else 0) * g y n) ((q : ℝ)⁻¹ * (d y)⁻¹) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hq)
  have hinj : Function.Injective (fun n => q * n) := fun a b h => Nat.eq_of_mul_eq_mul_left hq0 h
  rw [← hinj.hasSum_iff]
  · convert (hasSum_g y).mul_left (q : ℝ)⁻¹ using 1
    funext n
    simp only [Function.comp, dvd_mul_right, ite_true, one_mul]
    unfold g
    simp only [smooth_mul_iff hq]
    split_ifs
    · push_cast; rw [mul_inv]
    · simp
  · intro n hn
    rw [ite_eq_right, zero_mul]
    rintro ⟨k, rfl⟩; exact hn ⟨k, rfl⟩

theorem wt_eq_sum_g {y : ℕ} {F : Finset ℕ} (hF : ∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) :
    wt F = ∑ n ∈ F, g y n :=
  Finset.sum_congr rfl fun n hn => (g_of_mem (hF n hn)).symm

/-- The proportion of smooth numbers divisible by `q` is at most `1/q`. -/
theorem wt_dvd_le {y q : ℕ} (hq : q ∈ Nat.smoothNumbers (y + 1)) {F : Finset ℕ}
    (hF : ∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) (hd : ∀ n ∈ F, q ∣ n) :
    d y * wt F ≤ (q : ℝ)⁻¹ := by
  have h : wt F ≤ (q : ℝ)⁻¹ * (d y)⁻¹ := by
    rw [wt_eq_sum_g hF]
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_le_hasSum F (fun n _ => ?_)
      (hasSum_g_dvd y q hq))
    · rw [ite_eq_left (hd n hn), one_mul]
    · split_ifs <;> simp [g_nonneg]
  calc d y * wt F ≤ d y * ((q : ℝ)⁻¹ * (d y)⁻¹) := mul_le_mul_of_nonneg_left h (d_pos y).le
    _ = _ := by have := (d_pos y).ne'; field_simp

/-- Finite sets of smooth numbers approximate the total mass. -/
theorem exists_big (y : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : Finset ℕ, (∀ n ∈ B, n ∈ Nat.smoothNumbers (y + 1)) ∧ 1 - δ ≤ d y * wt B := by
  classical
  have hd := d_pos y
  have h := (hasSum_g y).eventually (lt_mem_nhds (show (d y)⁻¹ - δ / d y < (d y)⁻¹ by
    have : 0 < δ / d y := by positivity
    linarith))
  obtain ⟨B, hB⟩ := h.exists
  refine ⟨B.filter (· ∈ Nat.smoothNumbers (y + 1)), fun n hn => (Finset.mem_filter.mp hn).2, ?_⟩
  have e : wt (B.filter (· ∈ Nat.smoothNumbers (y + 1))) = ∑ n ∈ B, g y n := by
    unfold wt g; rw [Finset.sum_filter]
  rw [e]
  have := mul_le_mul_of_nonneg_left hB.le hd.le
  have e2 : d y * ((d y)⁻¹ - δ / d y) = 1 - δ := by field_simp
  linarith

theorem wt_mono {F G : Finset ℕ} (h : F ⊆ G) : wt F ≤ wt G :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem wt_nonneg (F : Finset ℕ) : 0 ≤ wt F := Finset.sum_nonneg fun _ _ => by positivity

theorem d_mul_wt_le_one {y : ℕ} {F : Finset ℕ} (hF : ∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) :
    d y * wt F ≤ 1 := by
  have := mul_le_mul_of_nonneg_left (wt_le_d_inv y F hF) (d_pos y).le
  rwa [mul_inv_cancel₀ (d_pos y).ne'] at this

/-! ## Counting prime divisors in a finite set of primes -/

/-- The number of primes of `P` dividing `n`. -/
def om (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter (· ∣ n)).card

/-- `∑_{p ∈ P} 1/p`. -/
noncomputable def ms (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹

theorem ms_nonneg (P : Finset ℕ) : 0 ≤ ms P := Finset.sum_nonneg fun _ _ => by positivity

theorem om_eq (P : Finset ℕ) (n : ℕ) : (om P n : ℝ) = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by
  unfold om; rw [Finset.card_filter]; push_cast; rfl

theorem om_mono (P : Finset ℕ) {m n : ℕ} (h : m ∣ n) : om P m ≤ om P n := by
  unfold om
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at *
  exact ⟨hp.1, hp.2.trans h⟩

theorem prime_smooth {y p : ℕ} (hp : p.Prime) (h : p ≤ y) : p ∈ Nat.smoothNumbers (y + 1) := by
  rw [Nat.mem_smoothNumbers']
  intro q hq hqp
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  omega

/-- The second moment about the mean of the number of prime divisors in `P`. -/
theorem variance_le {y : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≤ y) (D : Finset ℕ) :
    ∑ n ∈ D, ((om P n : ℝ) - ms P) ^ 2 * g y n ≤ ms P * (d y)⁻¹ := by
  classical
  set W := (d y)⁻¹ with hW
  have hW0 : 0 < W := inv_pos.mpr (d_pos y)
  have h1 : HasSum (fun n => (om P n : ℝ) * g y n) (ms P * W) := by
    have := hasSum_sum (f := fun p n => (if p ∣ n then (1 : ℝ) else 0) * g y n) (s := P)
      (a := fun p => (p : ℝ)⁻¹ * W)
      (fun p hp => hasSum_g_dvd y p (prime_smooth (hP p hp).1 (hP p hp).2))
    rw [ms, Finset.sum_mul]
    convert this using 2 with n
    rw [om_eq, Finset.sum_mul]
  have hpq : ∀ p ∈ P, ∀ q ∈ P, HasSum (fun n => ((if p ∣ n then (1 : ℝ) else 0) *
      (if q ∣ n then (1 : ℝ) else 0)) * g y n)
      ((if p = q then (p : ℝ)⁻¹ else (p : ℝ)⁻¹ * (q : ℝ)⁻¹) * W) := by
    intro p hp q hq
    obtain ⟨hp1, hp2⟩ := hP p hp
    obtain ⟨hq1, hq2⟩ := hP q hq
    by_cases h : p = q
    · subst h
      rw [ite_eq_left rfl]
      convert hasSum_g_dvd y p (prime_smooth hp1 hp2) using 2 with n
      split_ifs <;> simp
    · rw [ite_eq_right h]
      have := hasSum_g_dvd y (p * q) (Nat.mul_mem_smoothNumbers (prime_smooth hp1 hp2)
        (prime_smooth hq1 hq2))
      push_cast at this
      rw [mul_inv] at this
      convert this using 2 with n
      have hc : Nat.Coprime p q := (Nat.coprime_primes hp1 hq1).mpr h
      have : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases a : p ∣ n <;> by_cases b : q ∣ n <;> simp [this, a, b]
  have h2 : HasSum (fun n => (om P n : ℝ) ^ 2 * g y n)
      (∑ p ∈ P, ∑ q ∈ P, (if p = q then (p : ℝ)⁻¹ else (p : ℝ)⁻¹ * (q : ℝ)⁻¹) * W) := by
    have := hasSum_sum (s := P) (fun p hp => hasSum_sum (s := P) (fun q hq => hpq p hp q hq))
    convert this using 2 with n
    rw [om_eq, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
  have h2le : (∑ p ∈ P, ∑ q ∈ P, (if p = q then (p : ℝ)⁻¹ else (p : ℝ)⁻¹ * (q : ℝ)⁻¹) * W) ≤
      (ms P ^ 2 + ms P) * W := by
    have : ∀ p ∈ P, ∑ q ∈ P, (if p = q then (p : ℝ)⁻¹ else (p : ℝ)⁻¹ * (q : ℝ)⁻¹) * W ≤
        ((p : ℝ)⁻¹ * ms P + (p : ℝ)⁻¹) * W := by
      intro p hp
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hW0.le
      calc _ ≤ ∑ q ∈ P, ((p : ℝ)⁻¹ * (q : ℝ)⁻¹ + if p = q then (p : ℝ)⁻¹ else 0) := by
            refine Finset.sum_le_sum fun q _ => ?_
            have : 0 ≤ (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by positivity
            split_ifs <;> linarith
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hp]; rfl
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold ms; ring
  have h3 := (h2.sub (h1.mul_left (2 * ms P))).add ((hasSum_g y).mul_left (ms P ^ 2))
  have h4 : ∑ n ∈ D, ((om P n : ℝ) - ms P) ^ 2 * g y n ≤
      (∑ p ∈ P, ∑ q ∈ P, (if p = q then (p : ℝ)⁻¹ else (p : ℝ)⁻¹ * (q : ℝ)⁻¹) * W) -
        2 * ms P * (ms P * W) + ms P ^ 2 * (d y)⁻¹ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
      (sum_le_hasSum D (fun n _ => ?_) h3)
    · ring
    · have : 0 ≤ ((om P n : ℝ) - ms P) ^ 2 * g y n := mul_nonneg (sq_nonneg _) (g_nonneg y n)
      nlinarith
  refine h4.trans ?_
  rw [← hW]
  nlinarith

/-- Chebyshev's inequality in the smooth model. -/
theorem chebyshev {y : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≤ y) {F : Finset ℕ}
    (hF : ∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1)) {t : ℝ} (ht : 0 < t)
    (h : ∀ n ∈ F, t ≤ |(om P n : ℝ) - ms P|) : d y * wt F ≤ ms P / t ^ 2 := by
  have hv := variance_le hP F
  have h1 : t ^ 2 * wt F ≤ ms P * (d y)⁻¹ := by
    refine le_trans ?_ hv
    rw [wt_eq_sum_g hF, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (g_nonneg y n)
    rw [← sq_abs ((om P n : ℝ) - ms P)]
    exact pow_le_pow_left₀ ht.le (h n hn) 2
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h1 (d_pos y).le
  have e : d y * (ms P * (d y)⁻¹) = ms P := by have := (d_pos y).ne'; field_simp
  rw [e] at this; linarith

/-! ## The random-multiple argument -/

/-- Average of `f` over multiplication by a prime `p ∈ P` chosen with probability
proportional to `1/p`. -/
noncomputable def step (P : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (ms P)⁻¹ * ∑ p ∈ P, (p : ℝ)⁻¹ * f (n * p)

theorem step_nonneg {P : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (n : ℕ) : 0 ≤ step P f n :=
  mul_nonneg (inv_nonneg.mpr (ms_nonneg P)) (Finset.sum_nonneg fun p _ =>
    mul_nonneg (by positivity) (hf _))

theorem step_le_one {P : Finset ℕ} {f : ℕ → ℝ} (hP : 0 < ms P) (hf : ∀ n, f n ≤ 1) (n : ℕ) :
    step P f n ≤ 1 := by
  unfold step
  have : ∑ p ∈ P, (p : ℝ)⁻¹ * f (n * p) ≤ ms P := by
    refine Finset.sum_le_sum fun p _ => ?_
    have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    nlinarith [hf (n * p)]
  calc _ ≤ (ms P)⁻¹ * ms P := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hP.le)
    _ = 1 := inv_mul_cancel₀ hP.ne'

/-- One averaging step changes the expectation by at most `δ`. -/
theorem step_expect {y : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≤ y) (hm : 0 < ms P)
    {δ : ℝ} (hδ : 0 < δ) (hδP : 1 ≤ δ ^ 2 * ms P) (N : ℕ) (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hf1 : ∀ n, f n ≤ 1) (hfN : ∀ n, N < n → f n = 0) :
    ∑ n ∈ range (N + 1), f n * g y n - δ * (d y)⁻¹ ≤
      ∑ n ∈ range (N + 1), step P f n * g y n := by
  classical
  set D := range (N + 1)
  set W := (d y)⁻¹
  have hW0 : 0 < W := inv_pos.mpr (d_pos y)
  have key : ∀ p ∈ P, ∑ n ∈ D, (p : ℝ)⁻¹ * f (n * p) * g y n =
      ∑ n ∈ D, (if p ∣ n then (1 : ℝ) else 0) * (f n * g y n) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hP p hp
    have hp0 := hp1.pos
    have e : ∀ n, (p : ℝ)⁻¹ * f (n * p) * g y n = f (n * p) * g y (n * p) := by
      intro n
      unfold g
      rw [mul_comm n p]
      simp only [smooth_mul_iff (prime_smooth hp1 hp2)]
      split_ifs
      · push_cast; rw [mul_inv]; ring
      · simp
    simp only [e, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij_ne_zero (fun n _ _ => n * p) ?_ ?_ ?_ ?_
    · intro n hn hne
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, dvd_mul_left p n⟩
      by_contra hlt
      apply hne; rw [hfN _ (by omega), zero_mul]
    · intro a _ _ b _ _ h; exact Nat.eq_of_mul_eq_mul_right hp0 h
    · intro b hb hne
      rw [Finset.mem_filter, Finset.mem_range] at hb
      obtain ⟨hb1, k, rfl⟩ := hb
      refine ⟨k, ?_, ?_, mul_comm _ _⟩
      · rw [Finset.mem_range]; nlinarith
      · rwa [mul_comm k p]
    · intro n _ _; rfl
  have h1 : ∑ n ∈ D, step P f n * g y n = ∑ n ∈ D, (ms P)⁻¹ * om P n * (f n * g y n) := by
    have : ∀ n, step P f n * g y n = (ms P)⁻¹ * ∑ p ∈ P, (p : ℝ)⁻¹ * f (n * p) * g y n := by
      intro n; unfold step; rw [mul_assoc, Finset.sum_mul]
    simp only [this]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl key, Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [om_eq, ← Finset.sum_mul]; ring
  have hv := variance_le hP D
  have hg : ∑ n ∈ D, g y n ≤ W := sum_le_hasSum D (fun n _ => g_nonneg y n) (hasSum_g y)
  have hpt : ∀ n ∈ D, f n * g y n ≤ (ms P)⁻¹ * om P n * (f n * g y n) +
      (δ / 2 * g y n + (δ / 2) * (ms P)⁻¹ * (((om P n : ℝ) - ms P) ^ 2 * g y n)) := by
    intro n _
    have hg0 := g_nonneg y n
    have hi : 0 < (ms P)⁻¹ := inv_pos.mpr hm
    set z := (om P n : ℝ) - ms P with hz
    have hx : (ms P)⁻¹ * om P n = 1 + (ms P)⁻¹ * z := by
      rw [hz, mul_sub, inv_mul_cancel₀ hm.ne']; ring
    have hq : (ms P)⁻¹ ≤ δ ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hm]; exact hδP
    -- `-(M⁻¹ z) f ≤ δ/2 + δ/2 M⁻¹ z²`
    have hb : -((ms P)⁻¹ * z) * f n ≤ δ / 2 + δ / 2 * (ms P)⁻¹ * z ^ 2 := by
      have h2 : |(ms P)⁻¹ * z| ≤ δ / 2 + δ / 2 * (ms P)⁻¹ * z ^ 2 := by
        rw [abs_mul, abs_of_pos hi, ← sq_abs z]
        have ha := abs_nonneg z
        have h3 : 0 ≤ (1 - δ * |z|) ^ 2 := sq_nonneg _
        -- 2 δ|z| ≤ 1 + δ²z²
        have h4 : δ * ((ms P)⁻¹ * |z|) ≤ δ * (δ / 2 + δ / 2 * (ms P)⁻¹ * |z| ^ 2) := by
          have h5 : (ms P)⁻¹ * (2 * (δ * |z|)) ≤ (ms P)⁻¹ * (1 + δ ^ 2 * |z| ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hi.le
          nlinarith
        exact le_of_mul_le_mul_left h4 hδ
      have h6 : -((ms P)⁻¹ * z) * f n ≤ |(ms P)⁻¹ * z| := by
        calc _ ≤ |-((ms P)⁻¹ * z) * f n| := le_abs_self _
          _ = |(ms P)⁻¹ * z| * f n := by rw [abs_mul, abs_neg, abs_of_nonneg (hf0 n)]
          _ ≤ |(ms P)⁻¹ * z| * 1 := mul_le_mul_of_nonneg_left (hf1 n) (abs_nonneg _)
          _ = _ := mul_one _
      linarith
    rw [hx]
    nlinarith [mul_le_mul_of_nonneg_right hb hg0]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← h1] at hsum
  have h7 : δ / 2 * (ms P)⁻¹ * ∑ n ∈ D, ((om P n : ℝ) - ms P) ^ 2 * g y n ≤ δ / 2 * W := by
    calc _ ≤ δ / 2 * (ms P)⁻¹ * (ms P * W) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = δ / 2 * W := by field_simp
  have h8 : δ / 2 * ∑ n ∈ D, g y n ≤ δ / 2 * W := mul_le_mul_of_nonneg_left hg (by positivity)
  linarith

theorem iterate_zero_of {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (f : ℕ → ℝ) (i : ℕ) :
    ∀ m, (∀ r, 1 ≤ r → f (m * r) = 0) → (step P)^[i] f m = 0 := by
  induction i with
  | zero => intro m h; simpa using h 1 le_rfl
  | succ i ih =>
    intro m h
    rw [Function.iterate_succ_apply']
    rw [step, Finset.sum_eq_zero, mul_zero]
    intro p hp
    have hz : (step P)^[i] f (m * p) = 0 := by
      apply ih
      intro r hr
      rw [mul_assoc]; exact h _ (Nat.mul_pos (hP p hp) hr)
    rw [hz, mul_zero]

theorem sum_iterate_le_one {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (hm : 0 < ms P) (f : ℕ → ℝ)
    (hf1 : ∀ n, f n ≤ 1)
    (hanti : ∀ n, f n ≠ 0 → ∀ p ∈ P, ∀ r, 1 ≤ r → f (n * p * r) = 0) (k : ℕ) :
    ∀ n, ∑ i ∈ range k, (step P)^[i] f n ≤ 1 := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
    have e : ∑ i ∈ range k, step P ((step P)^[i] f) n =
        step P (fun m => ∑ i ∈ range k, (step P)^[i] f m) n := by
      unfold step
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    by_cases h : f n = 0
    · rw [h, add_zero, e]; exact step_le_one hm ih n
    · have : ∑ i ∈ range k, step P ((step P)^[i] f) n = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [step, Finset.sum_eq_zero, mul_zero]
        intro p hp
        rw [iterate_zero_of hP f i (n * p) (hanti n h p hp), mul_zero]
      rw [this, zero_add]; exact hf1 n

/-- A set of smooth numbers containing no two elements `n` and `n p r` with `p ∈ P` is rare. -/
theorem rare_of_chain {y : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≤ y) (hm : 0 < ms P)
    {δ : ℝ} (hδ : 0 < δ) (hδP : 1 ≤ δ ^ 2 * ms P) {F : Finset ℕ}
    (hF : ∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1))
    (hanti : ∀ n ∈ F, ∀ p ∈ P, ∀ r, 1 ≤ r → n * p * r ∉ F) (k : ℕ) (hk : 0 < k) :
    d y * wt F ≤ 1 / k + k * δ := by
  classical
  set f : ℕ → ℝ := fun n => if n ∈ F then 1 else 0 with hf
  set N := F.sup id with hN
  set W := (d y)⁻¹ with hW
  have hW0 : 0 < W := inv_pos.mpr (d_pos y)
  have hFN : ∀ n ∈ F, n ≤ N := fun n hn => Finset.le_sup (f := id) hn
  have h0F : 0 ∉ F := fun h => Nat.ne_zero_of_mem_smoothNumbers (hF 0 h) rfl
  have hP0 : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hprop : ∀ i, (∀ n, 0 ≤ (step P)^[i] f n) ∧ (∀ n, (step P)^[i] f n ≤ 1) ∧
      (∀ n, N < n → (step P)^[i] f n = 0) ∧ (step P)^[i] f 0 = 0 := by
    intro i
    induction i with
    | zero =>
      refine ⟨fun n => ?_, fun n => ?_, fun n hn => ?_, ?_⟩
      · simp only [Function.iterate_zero, id, hf]; split_ifs <;> norm_num
      · simp only [Function.iterate_zero, id, hf]; split_ifs <;> norm_num
      · simp only [Function.iterate_zero, id, hf]
        rw [ite_eq_right]; intro h; have := hFN n h; omega
      · simp only [Function.iterate_zero, id, hf]; rw [ite_eq_right h0F]
    | succ i ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨step_nonneg ih.1, step_le_one hm ih.2.1, fun n hn => ?_, ?_⟩
      · rw [step, Finset.sum_eq_zero, mul_zero]
        intro p hp
        rw [ih.2.2.1 _ (lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n (hP0 p hp))), mul_zero]
      · rw [step, Finset.sum_eq_zero, mul_zero]
        intro p _; rw [zero_mul, ih.2.2.2, mul_zero]
  have hE : ∀ i, wt F - i * (δ * W) ≤ ∑ n ∈ range (N + 1), (step P)^[i] f n * g y n := by
    intro i
    induction i with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero, Function.iterate_zero, id, hf, ite_mul, one_mul]
      rw [wt_eq_sum_g hF, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => g_nonneg y n)
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := hFN n hn; omega, hn⟩
    | succ i ih =>
      obtain ⟨a, b, c, -⟩ := hprop i
      have := step_expect hP hm hδ hδP N _ a b c
      simp only [Function.iterate_succ_apply']
      push_cast; linarith
  have hsum : ∑ i ∈ range k, (wt F - i * (δ * W)) ≤ W := by
    refine (Finset.sum_le_sum fun i _ => hE i).trans ?_
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun n _ => ?_)
      (sum_le_hasSum (range (N + 1)) (fun n _ => g_nonneg y n) (hasSum_g y))
    rw [← Finset.sum_mul]
    have := sum_iterate_le_one hP0 hm f (hprop 0).2.1 (by
      intro n hn p hp r hr
      have hnF : n ∈ F := by by_contra h; exact hn (by simp [hf, h])
      simp only [hf]; rw [ite_eq_right (hanti n hnF p hp r hr)]) k n
    nlinarith [g_nonneg y n]
  have hlow : (k : ℝ) * (wt F - k * (δ * W)) ≤ ∑ i ∈ range k, (wt F - i * (δ * W)) := by
    have : ∀ i ∈ range k, wt F - k * (δ * W) ≤ wt F - i * (δ * W) := by
      intro i hi
      have : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
      have h0 : 0 < δ * W := by positivity
      nlinarith
    calc _ = ∑ _i ∈ range k, (wt F - k * (δ * W)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum this
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : wt F - k * (δ * W) ≤ W / k := by
    rw [le_div_iff₀ hkR]; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (d_pos y).le
  have e1 : d y * (wt F - k * (δ * W)) = d y * wt F - k * δ := by
    rw [hW]; have := (d_pos y).ne'; field_simp
  have e2 : d y * (W / k) = 1 / k := by
    rw [hW]; have := (d_pos y).ne'; field_simp
  rw [e1, e2] at h2
  linarith

/-! ## Families given by a set of allowed integers -/

/-- `H_{A ∪ B} ≤ H_A + H_B`, stated for a cover. -/
theorem H_le_add {A B C : Set ℕ} (h : A ⊆ B ∪ C) (N : ℕ) : H A N ≤ H B N + H C N := by
  classical
  simp only [H_eq_wt]
  have hs : (Icc 1 N).filter (· ∈ A) ⊆
      (Icc 1 N).filter (· ∈ B) ∪ (Icc 1 N).filter (· ∈ C) := by
    intro n hn
    simp only [Finset.mem_union, Finset.mem_filter] at *
    rcases h hn.2 with h | h
    · exact Or.inl ⟨hn.1, h⟩
    · exact Or.inr ⟨hn.1, h⟩
  refine (wt_mono hs).trans ?_
  unfold wt
  rw [← Finset.sum_union_inter]
  have : 0 ≤ ∑ n ∈ (Icc 1 N).filter (· ∈ B) ∩ (Icc 1 N).filter (· ∈ C), (n : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

theorem H_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) : H A N ≤ H B N := by
  classical
  simp only [H_eq_wt]
  apply wt_mono
  intro n hn
  rw [Finset.mem_filter] at *
  exact ⟨hn.1, h hn.2⟩

theorem H_add_of_disjoint {A B C : Set ℕ} (h : ∀ n, 0 < n → (n ∈ A ↔ n ∈ B ∨ n ∈ C))
    (hd : ∀ n, n ∈ B → n ∉ C) (N : ℕ) : H A N = H B N + H C N := by
  classical
  simp only [H_eq_wt]
  unfold wt
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (h n h1.1).mp h2 with h3 | h3
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, (h n h1.1).mpr (Or.inl h2)⟩
      · exact ⟨h1, (h n h1.1).mpr (Or.inr h2)⟩
  · rw [Finset.disjoint_left]
    intro n h1 h2
    exact hd n (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

/-- The family of all sets of positive integers inside a divisor-closed set `E`. -/
def inside (E : Set ℕ) (hE : ∀ m n, m * n ∈ E → n ∈ E) : Fam where
  Free A := ∀ n ∈ A, 0 < n ∧ n ∈ E
  empty := by simp
  pos h n hn := (h n hn).1
  mono h hBA n hn := h n (hBA hn)
  dilate {A} h m n hn := ⟨Nat.pos_of_mul_pos_left (h _ hn).1, hE m n (h _ hn).2⟩

theorem L_inside (E : Set ℕ) (hE : ∀ m n, m * n ∈ E → n ∈ E) (N : ℕ) :
    L (inside E hE) N = H E N := by
  classical
  apply le_antisymm
  · obtain ⟨A, hA, h⟩ := exists_H_eq_L (inside E hE) N
    rw [← h]; exact H_mono (fun n hn => (hA n hn).2) N
  · have : H {n | 0 < n ∧ n ∈ E} N = H E N := by
      simp only [H_eq_wt]; congr 1
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1.1, h2⟩
    rw [← this]
    exact H_le_L (inside E hE) (fun n hn => hn) N

/-- A divisor-closed set has a logarithmic density. -/
theorem tendsto_inside (E : Set ℕ) (hE : ∀ m n, m * n ∈ E → n ∈ E) :
    Tendsto (fun N : ℕ => H E N / Real.log N) atTop (𝓝 (coeff (inside E hE))) := by
  have := tendsto_L_div_log_of_pos (inside E hE)
  simpa only [L_inside] using this

/-- Monotonicity of the coefficient, with an error set. -/
theorem coeff_le_add (c₁ c₂ : Fam) (f : ℕ → ℝ) (t : ℝ)
    (hf : ∀ η > 0, ∀ᶠ N : ℕ in atTop, f N / Real.log N ≤ t + η)
    (h : ∀ N, L c₁ N ≤ L c₂ N + f N) : coeff c₁ ≤ coeff c₂ + t := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 := tendsto_L_div_log_of_pos c₁
  have h2 := (tendsto_L_div_log_of_pos c₂).add_const (t + η)
  have : coeff c₁ ≤ coeff c₂ + (t + η) := by
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hf η hη] with N hN
    calc L c₁ N / Real.log N ≤ (L c₂ N + f N) / Real.log N :=
          div_le_div_of_nonneg_right (h N) (Real.log_natCast_nonneg N)
      _ = L c₂ N / Real.log N + f N / Real.log N := add_div _ _ _
      _ ≤ _ := by linarith
  linarith

theorem coeff_mono (c₁ c₂ : Fam) (h : ∀ A, c₁.Free A → c₂.Free A) : coeff c₁ ≤ coeff c₂ := by
  have := coeff_le_add c₁ c₂ (fun _ => 0) 0 (by intro η hη; simp [hη.le]) (by
    intro N
    obtain ⟨A, hA, hN⟩ := exists_H_eq_L c₁ N
    rw [← hN, add_zero]; exact H_le_L c₂ (h A hA) N)
  simpa using this

/-! ## The Davenport–Erdős property -/

/-- Integers having no divisor in `D`. -/
def noDiv (D : Set ℕ) : Set ℕ := {n | ∀ a ∈ D, ¬ a ∣ n}

theorem noDiv_closed (D : Set ℕ) : ∀ m n, m * n ∈ noDiv D → n ∈ noDiv D :=
  fun m n h a ha hd => h a ha (hd.trans (dvd_mul_left n m))

theorem davenport_erdos (D : Set ℕ) (η : ℝ) (hη : 0 < η) : ∃ t : ℕ, ∀ᶠ N : ℕ in atTop,
    H {n | n ∈ noDiv (D ∩ {a | a ≤ t}) ∧ n ∉ noDiv D} N / Real.log N ≤ η := by
  classical
  set c := inside (noDiv D) (noDiv_closed D) with hc
  obtain ⟨y, hy⟩ : ∃ y : ℕ, d y * w c y < coeff c + η / 4 :=
    exists_lt_of_ciInf_lt (show coeff c < coeff c + η / 4 by linarith)
  obtain ⟨B, hB, hBw⟩ := exists_big y (η / 4) (by linarith)
  set t := B.sup id with ht
  set c' := inside (noDiv (D ∩ {a | a ≤ t})) (noDiv_closed _) with hc'
  have hcc : coeff c' ≤ coeff c + η / 2 := by
    apply coeff_le_of c' y
    intro F hF hfree
    have h1 : wt F ≤ wt (F ∩ B) + wt (F \ B) := by
      unfold wt; rw [Finset.sum_inter_add_sum_sdiff]
    have h2 : wt (F ∩ B) ≤ w c y := by
      apply wt_le_w c y _ (fun n hn => hF n (Finset.mem_inter.mp hn).1)
      intro n hn
      rw [Finset.mem_coe, Finset.mem_inter] at hn
      obtain ⟨h3, h4⟩ := hfree n hn.1
      refine ⟨h3, fun a ha hd => h4 a ⟨ha, ?_⟩ hd⟩
      exact (Nat.le_of_dvd h3 hd).trans (Finset.le_sup (f := id) hn.2)
    have h3 : d y * (wt B + wt (F \ B)) ≤ 1 := by
      have : wt B + wt (F \ B) = wt (B ∪ F \ B) := by
        unfold wt; rw [Finset.sum_union Finset.disjoint_sdiff]
      rw [this]
      apply d_mul_wt_le_one
      intro n hn
      rcases Finset.mem_union.mp hn with h | h
      · exact hB n h
      · exact hF n (Finset.mem_sdiff.mp h).1
    have hd := d_pos y
    have h4 := mul_le_mul_of_nonneg_left h1 hd.le
    have h5 := mul_le_mul_of_nonneg_left h2 hd.le
    rw [mul_add] at h3 h4
    linarith
  refine ⟨t, ?_⟩
  have hlim := (tendsto_inside _ (noDiv_closed (D ∩ {a | a ≤ t}))).sub
    (tendsto_inside _ (noDiv_closed D))
  have hev := hlim.eventually (gt_mem_nhds (show coeff c' - coeff c < η by linarith))
  filter_upwards [hev] with N hN
  have e := H_add_of_disjoint (A := noDiv (D ∩ {a | a ≤ t}))
    (B := {n | n ∈ noDiv (D ∩ {a | a ≤ t}) ∧ n ∉ noDiv D}) (C := noDiv D) (by
      intro n _
      constructor
      · intro h; by_cases h' : n ∈ noDiv D
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
      · rintro (h | h)
        · exact h.1
        · exact fun a ha => h a ha.1) (fun n h => h.2) N
  rw [e, add_div, add_sub_cancel_right] at hN
  exact hN.le

/-! ## Sets without proper multiples by primes of a given set are sparse -/

/-- Sets containing no two elements `n`, `n p r` with `p ∈ P`, `r ≥ 1`. -/
def chainFam (P : Finset ℕ) : Fam where
  Free A := (∀ n ∈ A, 0 < n) ∧ ∀ n ∈ A, ∀ p ∈ P, ∀ r, 1 ≤ r → n * p * r ∉ A
  empty := by simp
  pos h := h.1
  mono h hBA := ⟨fun n hn => h.1 n (hBA hn),
    fun n hn p hp r hr hm => h.2 n (hBA hn) p hp r hr (hBA hm)⟩
  dilate {A} h m := ⟨fun n hn => Nat.pos_of_mul_pos_left (h.1 _ hn), by
    intro n hn p hp r hr hm
    apply h.2 _ hn p hp r hr
    have : m * n * p * r = m * (n * p * r) := by ring
    rw [this]; exact hm⟩

theorem exists_primes (k : ℕ) (X : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ k < p) ∧ X ≤ ms P := by
  classical
  by_contra hcon
  push Not at hcon
  apply not_summable_one_div_on_primes
  set K := ∑ n ∈ range (k + 1), ((n : ℝ)⁻¹)
  refine summable_of_sum_le (c := K + X) (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n)
    fun u => ?_
  have h1 := hcon (u.filter (fun p => p.Prime ∧ k < p)) (fun p hp => (Finset.mem_filter.mp hp).2)
  have h2 : ∑ n ∈ u, Set.indicator {p | Nat.Prime p} (fun n : ℕ => (1 : ℝ) / n) n =
      ∑ p ∈ u.filter Nat.Prime, (p : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Set.indicator_apply]
  rw [h2, ← Finset.sum_filter_add_sum_filter_not (u.filter Nat.Prime) (fun p => p ≤ k)]
  have h3 : ∑ p ∈ (u.filter Nat.Prime).filter (fun p => p ≤ k), (p : ℝ)⁻¹ ≤ K := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_range]; omega
  have h4 : ∑ p ∈ (u.filter Nat.Prime).filter (fun p => ¬ p ≤ k), (p : ℝ)⁻¹ =
      ms (u.filter (fun p => p.Prime ∧ k < p)) := by
    unfold ms
    rw [Finset.filter_filter]; simp only [not_le]
  linarith

/-- For any `η > 0` and `k` there is a finite set of primes above `k` such that every set in the
corresponding chain family has upper logarithmic density at most `η`, uniformly. -/
theorem exists_chainFam_small (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ k < p) ∧ coeff (chainFam P) ≤ η := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / η)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 0 < K := by exact_mod_cast hK0
  set δ := η / (2 * K) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨P, hP, hm⟩ := exists_primes k (1 / δ ^ 2)
  refine ⟨P, hP, ?_⟩
  have hm0 : 0 < ms P := lt_of_lt_of_le (by positivity) hm
  apply coeff_le_of _ (P.sup id)
  intro F hF hfree
  have := rare_of_chain (P := P) (fun p hp => ⟨(hP p hp).1, Finset.le_sup (f := id) hp⟩) hm0 hδ0
    (by rw [div_le_iff₀ (by positivity)] at hm; linarith) hF
    (fun n hn p hp r hr h => hfree.2 n (by exact_mod_cast hn) p hp r hr (by exact_mod_cast h))
    K hK1
  refine this.trans ?_
  have h1 : 1 / (K : ℝ) ≤ η / 2 := by
    rw [div_lt_iff₀ hη] at hK
    rw [div_le_iff₀ hK0]; linarith
  have h2 : K * δ = η / 2 := by rw [hδ]; field_simp
  linarith

/-- The primitive sets: no two distinct members are comparable by divisibility. -/
def primFam : Fam where
  Free A := (∀ n ∈ A, 0 < n) ∧ ∀ n ∈ A, ∀ r, 2 ≤ r → n * r ∉ A
  empty := by simp
  pos h := h.1
  mono h hBA := ⟨fun n hn => h.1 n (hBA hn), fun n hn r hr hm => h.2 n (hBA hn) r hr (hBA hm)⟩
  dilate {A} h m := ⟨fun n hn => Nat.pos_of_mul_pos_left (h.1 _ hn), by
    intro n hn r hr hm
    apply h.2 _ hn r hr
    rw [mul_assoc]; exact hm⟩

/-- Behrend's theorem in qualitative form: finite primitive sets have weight `o(log N)`. -/
theorem coeff_primFam : coeff primFam = 0 := by
  apply le_antisymm _ (coeff_nonneg _)
  refine le_of_forall_pos_le_add fun η hη => ?_
  rw [zero_add]
  obtain ⟨P, hP, h⟩ := exists_chainFam_small 0 η hη
  refine (coeff_mono _ _ fun A hA => ?_).trans h
  refine ⟨hA.1, fun n hn p hp r hr => ?_⟩
  rw [mul_assoc]
  exact hA.2 n hn _ (by nlinarith [(hP p hp).1.two_le])

/-! ## A continuous family of divisor-closed sets -/

/-- `s(n) = ∑_{p ∣ n} 2^{-p}`, a function nondecreasing under divisibility. -/
noncomputable def s (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, (1 / 2 : ℝ) ^ p

theorem s_nonneg (n : ℕ) : 0 ≤ s n := Finset.sum_nonneg fun _ _ => by positivity

theorem s_le_one (n : ℕ) : s n ≤ 1 := by
  have h : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1 := by
    have := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
    simp only [pow_succ']
    convert this using 1; norm_num
  have e : s n = ∑ k ∈ n.primeFactors.image (· - 1), (1 / 2 : ℝ) ^ (k + 1) := by
    unfold s
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have := (Nat.prime_of_mem_primeFactors hp).pos
      congr 1; omega
    · intro a ha b hb hab
      have h1 := (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp ha)).pos
      have h2 := (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hb)).pos
      simp only at hab; omega
  rw [e]
  exact sum_le_hasSum _ (fun _ _ => by positivity) h

theorem s_mono {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) : s m ≤ s n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono h hn) fun _ _ _ => by positivity

theorem s_mul_prime {n p r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hp : p.Prime) (h : ¬ p ∣ n) :
    s n + (1 / 2) ^ p ≤ s (n * p * r) := by
  have h1 : s (n * p) = s n + (1 / 2) ^ p := by
    unfold s
    rw [Nat.primeFactors_mul hn hp.ne_zero, hp.primeFactors, Finset.sum_union, Finset.sum_singleton]
    rw [Finset.disjoint_singleton_right]
    exact fun hm => h (Nat.dvd_of_mem_primeFactors hm)
  rw [← h1]
  exact s_mono (Nat.mul_ne_zero (Nat.mul_ne_zero hn hp.ne_zero) hr) (dvd_mul_right _ _)

theorem s_pos {n : ℕ} (hn : 2 ≤ n) : 0 < s n := by
  unfold s
  apply Finset.sum_pos (fun _ _ => by positivity)
  exact Nat.nonempty_primeFactors.mpr hn

/-- `E_t = {n ≥ 1 : s(n) ≤ t}`. -/
def E (t : ℝ) : Set ℕ := {n | 0 < n ∧ s n ≤ t}

theorem E_closed (t : ℝ) : ∀ m n, m * n ∈ E t → n ∈ E t := by
  rintro m n ⟨h1, h2⟩
  exact ⟨Nat.pos_of_mul_pos_left h1, (s_mono h1.ne' (dvd_mul_left n m)).trans h2⟩

/-- The logarithmic density of `E_t`. -/
noncomputable def Fd (t : ℝ) : ℝ := coeff (inside (E t) (E_closed t))

theorem tendsto_Fd (t : ℝ) :
    Tendsto (fun N : ℕ => H (E t) N / Real.log N) atTop (𝓝 (Fd t)) :=
  tendsto_inside _ _

theorem tendsto_const_div_log (K : ℝ) :
    Tendsto (fun N : ℕ => K / Real.log N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem Fd_zero : Fd 0 = 0 := by
  refine tendsto_nhds_unique (tendsto_Fd 0) ?_
  refine squeeze_zero (fun N => ratio_nonneg _ N) (fun N => ?_) (tendsto_const_div_log 1)
  refine div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg N)
  classical
  rw [H_eq_wt]
  have : (Icc 1 N).filter (· ∈ E 0) ⊆ {1} := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_singleton]
    by_contra hne
    have := s_pos (show 2 ≤ n by omega)
    linarith
  refine (wt_mono this).trans ?_
  simp [wt]

theorem Fd_one : Fd 1 = 1 := by
  refine tendsto_nhds_unique (tendsto_Fd 1) ?_
  have : E 1 = {n | 0 < n} := by
    ext n; exact ⟨fun h => h.1, fun h => ⟨h, s_le_one n⟩⟩
  simp only [this, H_pos_set]
  exact harmonic_div_log_tendsto

/-- Weight of the multiples of `q` up to `N`. -/
theorem H_multiples_le (q : ℕ) (hq : 0 < q) (N : ℕ) :
    H {n | q ∣ n} N ≤ (q : ℝ)⁻¹ * harmonic N := by
  classical
  rw [H_eq_wt, harmonic_eq_sum_Icc]
  push_cast
  rw [Finset.mul_sum]
  have : ∑ i ∈ Icc 1 N, (q : ℝ)⁻¹ * (i : ℝ)⁻¹ = wt ((Icc 1 N).image (q * ·)) := by
    unfold wt
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rw [mul_inv]
  rw [this]
  apply wt_mono
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
  obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hn
  rw [Finset.mem_image]
  refine ⟨k, ?_, rfl⟩
  rw [Finset.mem_Icc]
  exact ⟨Nat.pos_of_mul_pos_left h1, (Nat.le_mul_of_pos_left k hq).trans h2⟩

theorem H_biUnion_le {ι : Type*} (I : Finset ι) (A : Set ℕ) (B : ι → Set ℕ)
    (h : ∀ n ∈ A, ∃ i ∈ I, n ∈ B i) (N : ℕ) : H A N ≤ ∑ i ∈ I, H (B i) N := by
  classical
  induction I using Finset.induction_on generalizing A with
  | empty =>
    have : A = ∅ := by
      ext n; simp only [Set.mem_empty_iff_false, iff_false]
      intro hn; obtain ⟨i, hi, -⟩ := h n hn; simp at hi
    rw [this]; simp [H]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    refine (H_le_add (B := B i) (C := {n | n ∈ A ∧ n ∉ B i}) ?_ N).trans ?_
    · intro n hn
      by_cases h' : n ∈ B i
      · exact Or.inl h'
      · exact Or.inr ⟨hn, h'⟩
    · have := ih {n | n ∈ A ∧ n ∉ B i} (by
        rintro n ⟨h1, h2⟩
        obtain ⟨k, hk, hk'⟩ := h n h1
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact absurd hk' h2
        · exact ⟨k, hk, hk'⟩)
      linarith

theorem sum_inv_sq_le (k : ℕ) (hk : 0 < k) (P : Finset ℕ) (hP : ∀ p ∈ P, k < p) :
    ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ := by
  set m := max k (P.sup id)
  have h1 : P ⊆ Ioc k m := by
    intro p hp
    rw [Finset.mem_Ioc]
    exact ⟨hP p hp, (Finset.le_sup (f := id) hp).trans (le_max_right _ _)⟩
  have h2 := sum_Ioc_inv_sq_le_sub (α := ℝ) hk.ne' (le_max_left k (P.sup id))
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => by positivity).trans (h2.trans ?_)
  have : 0 ≤ ((m : ℕ) : ℝ)⁻¹ := by positivity
  linarith

/-- The layers `{t < s ≤ t'}` are uniformly sparse as `t' - t → 0`. -/
theorem layer_small (η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ t t' : ℝ, t' - t ≤ δ →
    ∀ᶠ N : ℕ in atTop, H {n | 0 < n ∧ t < s n ∧ s n ≤ t'} N / Real.log N ≤ η := by
  obtain ⟨k, hk⟩ := exists_nat_gt (8 / η)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 0 < k := by exact_mod_cast hk0
  obtain ⟨P, hP, hPs⟩ := exists_chainFam_small k (η / 4) (by linarith)
  refine ⟨(1 / 2) ^ (P.sup id + 1), by positivity, fun t t' htt => ?_⟩
  have hev1 := (tendsto_L_div_log_of_pos (chainFam P)).eventually
    (gt_mem_nhds (show coeff (chainFam P) < η / 2 by linarith))
  have hev2 := harmonic_div_log_tendsto.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hev1, hev2] with N h1 h2
  set A : Set ℕ := {n | 0 < n ∧ t < s n ∧ s n ≤ t'} with hA
  have hfree : (chainFam P).Free {n | n ∈ A ∧ ∀ p ∈ P, ¬ p ^ 2 ∣ n} := by
    refine ⟨fun n hn => hn.1.1, ?_⟩
    rintro n ⟨⟨h0, ha, hb⟩, hsq⟩ p hp r hr ⟨⟨h0', ha', hb'⟩, hsq'⟩
    obtain ⟨hp1, hp2⟩ := hP p hp
    by_cases hd : p ∣ n
    · apply hsq' p hp
      rw [sq]
      exact (mul_dvd_mul_right hd p).trans (dvd_mul_right _ _)
    · have h3 := s_mul_prime h0.ne' (show r ≠ 0 by omega) hp1 hd
      have h4 : (1 / 2 : ℝ) ^ (P.sup id + 1) < (1 / 2) ^ p := by
        apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        have : p ≤ P.sup id := Finset.le_sup (f := id) hp
        omega
      linarith
  have hcov := H_le_add (A := A) (B := {n | n ∈ A ∧ ∀ p ∈ P, ¬ p ^ 2 ∣ n})
    (C := {n | ∃ p ∈ P, p ^ 2 ∣ n}) (by
      intro n hn
      by_cases h : ∀ p ∈ P, ¬ p ^ 2 ∣ n
      · exact Or.inl ⟨hn, h⟩
      · push Not at h; exact Or.inr h) N
  have hsq := H_biUnion_le P {n | ∃ p ∈ P, p ^ 2 ∣ n} (fun p => {n | p ^ 2 ∣ n})
    (fun n hn => hn) N
  have hharm : 0 ≤ (harmonic N : ℝ) := (H_nonneg _ N).trans (H_le_harmonic ∅ N)
  have hsq2 : ∑ p ∈ P, H {n | p ^ 2 ∣ n} N ≤ (k : ℝ)⁻¹ * harmonic N := by
    refine (Finset.sum_le_sum fun p hp =>
      H_multiples_le (p ^ 2) (pow_pos (hP p hp).1.pos 2) N).trans ?_
    rw [← Finset.sum_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (sum_inv_sq_le k hk1 P fun p hp => (hP p hp).2) hharm
  have hl := Real.log_natCast_nonneg N
  have hkinv : (k : ℝ)⁻¹ ≤ η / 8 := by
    rw [div_lt_iff₀ hη] at hk
    rw [inv_le_iff_one_le_mul₀ hk0]; linarith
  have hfin : H A N ≤ L (chainFam P) N + η / 8 * harmonic N := by
    have := H_le_L _ hfree N
    have := mul_le_mul_of_nonneg_right hkinv hharm
    linarith
  calc H A N / Real.log N ≤ (L (chainFam P) N + η / 8 * harmonic N) / Real.log N :=
        div_le_div_of_nonneg_right hfin hl
    _ = L (chainFam P) N / Real.log N + η / 8 * (harmonic N / Real.log N) := by ring
    _ ≤ η := by nlinarith

/-! ## Families defined by forbidden pairs -/

/-- Sets avoiding the pairs `{n, n r}` with `r ≥ 2` and `B n r`. -/
def pairFam (B : ℕ → ℕ → Prop) (hB : ∀ m n r, 0 < m * n → B n r → B (m * n) r) : Fam where
  Free A := (∀ n ∈ A, 0 < n) ∧ ∀ n ∈ A, ∀ r, 2 ≤ r → B n r → n * r ∉ A
  empty := by simp
  pos h := h.1
  mono h hBA := ⟨fun n hn => h.1 n (hBA hn),
    fun n hn r hr hb hm => h.2 n (hBA hn) r hr hb (hBA hm)⟩
  dilate {A} h m := ⟨fun n hn => Nat.pos_of_mul_pos_left (h.1 _ hn), by
    intro n hn r hr hb hm
    apply h.2 _ hn r hr (hB m n r (h.1 _ hn) hb)
    rw [mul_assoc]; exact hm⟩

/-- Sets avoiding all ratios in `Q`. -/
def ratioFam (Q : Set ℕ) : Fam := pairFam (fun _ r => r ∈ Q) (fun _ _ _ _ h => h)

theorem wt_cover {ι : Type*} (I : Finset ι) (A : Finset ℕ) (B : ι → Finset ℕ)
    (h : ∀ n ∈ A, ∃ i ∈ I, n ∈ B i) : wt A ≤ ∑ i ∈ I, wt (B i) := by
  classical
  have h1 : wt A ≤ ∑ n ∈ A, ∑ i ∈ I, if n ∈ B i then (n : ℝ)⁻¹ else 0 := by
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨i, hi, hb⟩ := h n hn
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun i => if n ∈ B i then (n : ℝ)⁻¹ else 0) (fun j _ => by
        split_ifs <;> positivity) hi)
    simp [hb]
  refine h1.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter]
  exact wt_mono fun n hn => (Finset.mem_filter.mp hn).2

theorem om_mul {P : Finset ℕ} {n r : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ^ 2 ∣ n * r) :
    om P (n * r) = om P n + om P r := by
  classical
  unfold om
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (hP p h1).1.dvd_mul.mp h2 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.mul_right r⟩
      · exact ⟨h1, h2.mul_left n⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    obtain ⟨-, h5⟩ := Finset.mem_filter.mp h2
    apply (hP p h3).2
    rw [sq]; exact mul_dvd_mul h4 h5

/-- **Many forbidden ratios at small finite cost.** There is a set `Q` of ratios whose complement
has logarithmic density zero, while avoiding every ratio in `Q` costs at most `ε`. -/
theorem exists_ratio_set (ε : ℝ) (hε : 0 < ε) : ∃ Q : Set ℕ,
    Tendsto (fun N : ℕ => H Qᶜ N / Real.log N) atTop (𝓝 0) ∧ 1 - ε ≤ coeff (ratioFam Q) := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hkinv : (k : ℝ)⁻¹ ≤ ε / 2 := by
    rw [div_lt_iff₀ hε] at hk
    rw [inv_le_iff_one_le_mul₀ hk0]; linarith
  choose P hP hPm using fun j : ℕ => exists_primes (k + j) (2 ^ j * (64 / ε))
  have hM0 : ∀ j, 0 < ms (P j) := fun j => lt_of_lt_of_le (by positivity) (hPm j)
  have hMinv : ∀ j, 16 / ms (P j) ≤ ε / 4 * (1 / 2) ^ j := by
    intro j
    rw [div_le_iff₀ (hM0 j)]
    calc (16 : ℝ) = ε / 4 * (1 / 2) ^ j * (2 ^ j * (64 / ε)) := by
          rw [one_div, inv_pow]; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPm j) (by positivity)
  refine ⟨{r | ∃ j, ms (P j) / 2 ≤ om (P j) r}, ?_, ?_⟩
  · -- the complement has density zero
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha (ratio_nonneg _ N),
      fun η hη => ?_⟩
    have hlim : Tendsto (fun j : ℕ => ε / 4 * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (ε / 4)
      simpa using this
    obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
    set S : Set ℕ := {r | (om (P j) r : ℝ) < ms (P j) / 2} with hS
    have hScl' : ∀ m n, m * n ∈ S → n ∈ S := by
      intro m n h
      have h1 : (om (P j) n : ℝ) ≤ om (P j) (m * n) := by
        exact_mod_cast om_mono (P j) (dvd_mul_left n m)
      exact lt_of_le_of_lt h1 h
    have hc : coeff (inside S hScl') < η := by
      refine lt_of_le_of_lt (coeff_le_of _ ((P j).sup id) (4 / ms (P j)) ?_) ?_
      · intro F hF hfree
        have := chebyshev (P := P j) (fun p hp => ⟨(hP j p hp).1, Finset.le_sup (f := id) hp⟩) hF
          (t := ms (P j) / 2) (by have := hM0 j; positivity) (by
            intro n hn
            have h1 : (om (P j) n : ℝ) < ms (P j) / 2 := (hfree n (by exact_mod_cast hn)).2
            rw [abs_sub_comm]
            exact le_trans (by linarith) (le_abs_self _))
        refine this.trans (le_of_eq ?_)
        have := (hM0 j).ne'
        field_simp; norm_num
      · refine lt_of_le_of_lt ?_ hj
        refine le_trans ?_ (hMinv j)
        exact div_le_div_of_nonneg_right (by norm_num) (hM0 j).le
    filter_upwards [(tendsto_inside S hScl').eventually (gt_mem_nhds hc)] with N hN
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (H_mono ?_ N)
      (Real.log_natCast_nonneg N)) hN
    intro r hr
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le] at hr
    exact hr j
  · -- the finite optimum is close to one
    apply le_coeff_of
    intro y δ hδ
    obtain ⟨B, hB, hBw⟩ := exists_big y δ hδ
    set P' : ℕ → Finset ℕ := fun j => (P j).filter (· ≤ y) with hP'
    have hom : ∀ j n, n ∈ Nat.smoothNumbers (y + 1) → om (P' j) n = om (P j) n := by
      intro j n hn
      unfold om; congr 1
      ext p; simp only [hP', Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have := (Nat.mem_smoothNumbers'.mp hn) p (hP j p h1).1 h2
        exact ⟨⟨h1, by omega⟩, h2⟩
    have hmsle : ∀ j, ms (P' j) ≤ ms (P j) := fun j =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    set good : ℕ → Prop := fun n => (∀ p, p.Prime → k < p → ¬ p ^ 2 ∣ n) ∧
      ∀ j, |(om (P' j) n : ℝ) - ms (P' j)| < ms (P j) / 4 with hgood
    set F := B.filter good with hFdef
    have hFs : ∀ n ∈ F, n ∈ Nat.smoothNumbers (y + 1) := fun n hn =>
      hB n (Finset.mem_filter.mp hn).1
    refine ⟨F, hFs, ⟨fun n hn =>
      Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers (hFs n (by exact_mod_cast hn))), ?_⟩, ?_⟩
    · rintro n hn r hr ⟨j, hj⟩ hnr
      rw [Finset.mem_coe] at hn hnr
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hn
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp hnr
      have h5 := om_mul (P := P j) (n := n) (r := r) (fun p hp =>
        ⟨(hP j p hp).1, h3 p (hP j p hp).1 (by have := (hP j p hp).2; omega)⟩)
      have h6 := abs_lt.mp (h2 j)
      have h7 := abs_lt.mp (h4 j)
      rw [hom j _ (hFs _ hn)] at h6
      rw [hom j _ (hFs _ hnr), h5] at h7
      push_cast at h7
      linarith [h6.1, h7.2]
    · -- weight of the bad set
      set I := (Nat.primesBelow (y + 1)).filter (k < ·) with hI
      have hcov1 : wt B ≤ wt F + wt (B.filter (fun n => ¬ good n)) := by
        unfold wt; rw [Finset.sum_filter_add_sum_filter_not]
      have hcov2 : wt (B.filter (fun n => ¬ good n)) ≤
          ∑ i ∈ I.disjSum (range (y + 1)), wt (Sum.elim (fun p => B.filter (fun n => p ^ 2 ∣ n))
            (fun j => B.filter (fun n => ms (P j) / 4 ≤ |(om (P' j) n : ℝ) - ms (P' j)|)) i) := by
        apply wt_cover
        intro n hn
        obtain ⟨hnB, hng⟩ := Finset.mem_filter.mp hn
        rw [hgood] at hng
        simp only [not_and_or, not_forall, not_not, not_lt] at hng
        rcases hng with ⟨p, hp, hkp, hd⟩ | ⟨j, hj⟩
        · refine ⟨Sum.inl p, ?_, Finset.mem_filter.mpr ⟨hnB, hd⟩⟩
          rw [Finset.inl_mem_disjSum, hI, Finset.mem_filter, Nat.mem_primesBelow]
          have := (Nat.mem_smoothNumbers'.mp (hB n hnB)) p hp ((dvd_pow_self p two_ne_zero).trans hd)
          exact ⟨⟨this, hp⟩, hkp⟩
        · refine ⟨Sum.inr j, ?_, Finset.mem_filter.mpr ⟨hnB, hj⟩⟩
          rw [Finset.inr_mem_disjSum, Finset.mem_range]
          by_contra hjy
          have : P' j = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro p hp; have := (hP j p hp).2; omega
          have hM := hM0 j
          rw [this] at hj
          simp only [om, ms, Finset.filter_empty, Finset.card_empty, Finset.sum_empty,
            Nat.cast_zero, sub_zero, abs_zero] at hj
          unfold ms at hM
          linarith
      rw [Finset.sum_disjSum] at hcov2
      simp only [Sum.elim_inl, Sum.elim_inr] at hcov2
      have hd := d_pos y
      have b1 : d y * ∑ p ∈ I, wt (B.filter (fun n => p ^ 2 ∣ n)) ≤ ε / 2 := by
        rw [Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum fun p hp => ?_)
          ((sum_inv_sq_le k hk1 I fun p hp => (Finset.mem_filter.mp hp).2).trans hkinv)
        have h1 := (Finset.mem_filter.mp hp).1
        rw [Nat.mem_primesBelow] at h1
        have hps := prime_smooth h1.2 (show p ≤ y by omega)
        have := wt_dvd_le (y := y) (q := p ^ 2) (by rw [sq]; exact Nat.mul_mem_smoothNumbers hps hps)
          (F := B.filter (fun n => p ^ 2 ∣ n)) (fun n hn => hB n (Finset.mem_filter.mp hn).1)
          (fun n hn => (Finset.mem_filter.mp hn).2)
        push_cast at this; exact this
      have b2 : d y * ∑ j ∈ range (y + 1),
          wt (B.filter (fun n => ms (P j) / 4 ≤ |(om (P' j) n : ℝ) - ms (P' j)|)) ≤ ε / 2 := by
        rw [Finset.mul_sum]
        have : ∀ j ∈ range (y + 1), d y *
            wt (B.filter (fun n => ms (P j) / 4 ≤ |(om (P' j) n : ℝ) - ms (P' j)|)) ≤
            ε / 4 * (1 / 2) ^ j := by
          intro j _
          refine le_trans ?_ (hMinv j)
          have hM := hM0 j
          refine (chebyshev (P := P' j) (t := ms (P j) / 4) (fun p hp => ?_)
            (fun n hn => hB n (Finset.mem_filter.mp hn).1) (by positivity)
            (fun n hn => (Finset.mem_filter.mp hn).2)).trans ?_
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
            exact ⟨(hP j p h1).1, h2⟩
          · calc ms (P' j) / (ms (P j) / 4) ^ 2 ≤ ms (P j) / (ms (P j) / 4) ^ 2 :=
                  div_le_div_of_nonneg_right (hmsle j) (by positivity)
              _ = 16 / ms (P j) := by field_simp; norm_num
        refine (Finset.sum_le_sum this).trans ?_
        rw [← Finset.mul_sum]
        have := sum_le_hasSum (range (y + 1)) (fun _ _ => by positivity) hasSum_geometric_two
        nlinarith
      have h1 := mul_le_mul_of_nonneg_left (hcov1.trans (add_le_add_right hcov2 (wt F))) hd.le
      rw [mul_add, mul_add] at h1
      linarith

/-! ## Sets avoiding ratios on long intervals -/

theorem H_cut (A : Set ℕ) (N : ℕ) : H A N = H {n | n ∈ A ∧ n ≤ N} N := by
  classical
  simp only [H_eq_wt]; congr 1
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]; tauto

theorem harmonic_nonneg' (N : ℕ) : (0 : ℝ) ≤ harmonic N :=
  (H_nonneg ∅ N).trans (H_le_harmonic ∅ N)

theorem H_le_const (t N : ℕ) : H {n | n ≤ t} N ≤ harmonic t := by
  classical
  rw [H_eq_wt, harmonic_eq_sum_Icc]; push_cast
  apply wt_mono
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at *
  exact ⟨hn.1.1, hn.2⟩

theorem H_div_le (A : Set ℕ) (m : ℕ) (hm : 0 < m) (N : ℕ) :
    H {n | n ∈ A ∧ m ∣ n} N ≤ H {r | m * r ∈ A} N := by
  classical
  set S := (Icc 1 N).filter (· ∈ {n | n ∈ A ∧ m ∣ n}) with hS
  have e : H {n | n ∈ A ∧ m ∣ n} N = wt S := by rw [H_eq_wt]; congr!
  rw [e, H_eq_wt]
  have hSm : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ n ∈ A ∧ m ∣ n := by
    intro n hn
    simp only [hS, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2⟩
  have hinj : Set.InjOn (· / m) (S : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨-, -, -, k, rfl⟩ := hSm a ha
    obtain ⟨-, -, -, l, rfl⟩ := hSm b hb
    simp only [Nat.mul_div_cancel_left _ hm] at hab
    rw [hab]
  have h1 : wt S ≤ wt (S.image (· / m)) := by
    unfold wt
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨h0, -, -, k, rfl⟩ := hSm n hn
    simp only [Nat.mul_div_cancel_left _ hm]
    have hk : 0 < k := Nat.pos_of_mul_pos_left h0
    have : k ≤ m * k := Nat.le_mul_of_pos_left k hm
    exact inv_anti₀ (by exact_mod_cast hk) (by exact_mod_cast this)
  refine le_trans h1 (wt_mono (F := S.image (· / m)) ?_)
  intro r hr
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨h0, hN, hA, k, rfl⟩ := hSm n hn
  simp only [Nat.mul_div_cancel_left _ hm, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
  exact ⟨⟨Nat.pos_of_mul_pos_left h0, (Nat.le_mul_of_pos_left k hm).trans hN⟩, hA⟩

/-- If `A` avoids the ratios of `Q` in the ranges `(t i, N i]` and the complement of `Q` has
logarithmic density zero, then `A` has vanishing normalized weight along the cutoffs `N i`. -/
theorem sparse_of_avoid {ι : Type*} {l : Filter ι} (Q : Set ℕ)
    (hQ : Tendsto (fun N : ℕ => H Qᶜ N / Real.log N) atTop (𝓝 0)) (A : Set ℕ)
    (hA : ∀ n ∈ A, 0 < n) (N t : ι → ℕ) (hN : Tendsto N l atTop)
    (ht : Tendsto (fun i => (harmonic (t i) : ℝ) / Real.log (N i)) l (𝓝 0))
    (h : ∀ i, ∀ n ∈ A, ∀ r ∈ Q, t i < r → r ≤ N i → n * r ∉ A) :
    Tendsto (fun i => H A (N i) / Real.log (N i)) l (𝓝 0) := by
  classical
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun i => lt_of_lt_of_le ha (ratio_nonneg _ _),
    fun η hη => ?_⟩
  obtain ⟨m, hm⟩ := davenport_erdos A (η / 2) (by linarith)
  set D := (Icc 1 m).filter (· ∈ A) with hD
  have hlim : Tendsto (fun i => (D.card : ℝ) * (H Qᶜ (N i) / Real.log (N i) +
      (harmonic (t i) : ℝ) / Real.log (N i))) l (𝓝 0) := by
    simpa using ((hQ.comp hN).add ht).const_mul (D.card : ℝ)
  filter_upwards [hN.eventually hm, hlim.eventually (gt_mem_nhds (show 0 < η / 2 by linarith))]
    with i h1 h2
  set M := N i
  have hcov := H_le_add (A := A) (B := {n | n ∈ noDiv (A ∩ {a | a ≤ m}) ∧ n ∉ noDiv A})
    (C := {n | n ∈ A ∧ ∃ a ∈ D, a ∣ n}) (by
      intro n hn
      by_cases h' : n ∈ noDiv (A ∩ {a | a ≤ m})
      · exact Or.inl ⟨h', fun h'' => h'' n hn dvd_rfl⟩
      · right
        simp only [noDiv, Set.mem_ofPred_eq, not_forall, not_not] at h'
        obtain ⟨a, ⟨ha1, ha2⟩, ha3⟩ := h'
        refine ⟨hn, a, ?_, ha3⟩
        rw [hD, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hA a ha1, ha2⟩, ha1⟩) M
  have hU := H_biUnion_le D {n | n ∈ A ∧ ∃ a ∈ D, a ∣ n} (fun a => {n | n ∈ A ∧ a ∣ n})
    (by rintro n ⟨h3, a, ha, hd⟩; exact ⟨a, ha, h3, hd⟩) M
  have hpiece : ∀ a ∈ D, H {n | n ∈ A ∧ a ∣ n} M ≤ H Qᶜ M + harmonic (t i) := by
    intro a ha
    rw [hD, Finset.mem_filter, Finset.mem_Icc] at ha
    refine (H_div_le A a ha.1.1 M).trans ?_
    rw [H_cut]
    refine (H_le_add (B := Qᶜ) (C := {r | r ≤ t i}) ?_ M).trans
      (add_le_add_right (H_le_const _ _) _)
    rintro r ⟨h3, h4⟩
    by_cases hr : r ∈ Q
    · right
      by_contra hlt
      exact h i a ha.2 r hr (not_le.mp hlt) h4 h3
    · exact Or.inl hr
  have hU2 : H {n | n ∈ A ∧ ∃ a ∈ D, a ∣ n} M ≤ D.card * (H Qᶜ M + harmonic (t i)) := by
    refine hU.trans ((Finset.sum_le_sum hpiece).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hl := Real.log_natCast_nonneg M
  calc H A M / Real.log M ≤ (H {n | n ∈ noDiv (A ∩ {a | a ≤ m}) ∧ n ∉ noDiv A} M +
        D.card * (H Qᶜ M + harmonic (t i))) / Real.log M :=
        div_le_div_of_nonneg_right (by linarith) hl
    _ = H {n | n ∈ noDiv (A ∩ {a | a ≤ m}) ∧ n ∉ noDiv A} M / Real.log M +
        D.card * (H Qᶜ M / Real.log M + harmonic (t i) / Real.log M) := by ring
    _ < η := by linarith

/-! ## Rapidly growing cutoffs -/

/-- `τ₀ = 2`, `τ_{i+1} = τ_i^{i+2}`. -/
def tau : ℕ → ℕ
  | 0 => 2
  | i + 1 => tau i ^ (i + 2)

theorem two_le_tau (i : ℕ) : 2 ≤ tau i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (Nat.le_self_pow (by omega) _)

theorem tau_sq_le (i : ℕ) : tau i * tau i ≤ tau (i + 1) := by
  rw [← sq]; exact Nat.pow_le_pow_right (by have := two_le_tau i; omega) (by omega)

theorem tau_strictMono : StrictMono tau := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h1 := two_le_tau i
  have h2 := tau_sq_le i
  nlinarith

theorem log_tau_succ (i : ℕ) : Real.log (tau (i + 1)) = (i + 2) * Real.log (tau i) := by
  show Real.log ((tau i ^ (i + 2) : ℕ) : ℝ) = _
  push_cast; rw [Real.log_pow]; push_cast; ring

theorem half_le_log_tau (i : ℕ) : (1 / 2 : ℝ) ≤ Real.log (tau i) := by
  have h1 : (2 : ℝ) ≤ tau i := by exact_mod_cast two_le_tau i
  have := Real.log_le_log (by norm_num) h1
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

theorem harmonic_tau_tendsto :
    Tendsto (fun i : ℕ => (harmonic (tau i * tau i) : ℝ) / Real.log (tau (i + 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ => (4 : ℝ) / (i + 2 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  refine squeeze_zero (fun i => div_nonneg (harmonic_nonneg' _) (Real.log_natCast_nonneg _))
    (fun i => ?_) h1
  have hx := half_le_log_tau i
  have hh := harmonic_le_one_add_log (tau i * tau i)
  have h0 : (tau i : ℝ) ≠ 0 := by have := two_le_tau i; positivity
  push_cast at hh
  rw [Real.log_mul h0 h0] at hh
  rw [log_tau_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have : (0 : ℝ) < i + 2 := by positivity
  nlinarith

/-- The ratios of `Q` in the alternate intervals `[τ_{2k}, τ_{2k+1}]`. -/
def alt (Q : Set ℕ) : Set ℕ := {r | r ∈ Q ∧ ∃ k, tau (2 * k) ≤ r ∧ r ≤ tau (2 * k + 1)}

theorem tendsto_two_mul_add (a : ℕ) : Tendsto (fun j : ℕ => 2 * j + a) atTop atTop :=
  tendsto_atTop_mono (fun j => by show j ≤ 2 * j + a; omega) tendsto_id

theorem permanent (Q : Set ℕ) (hQ : Tendsto (fun N : ℕ => H Qᶜ N / Real.log N) atTop (𝓝 0))
    (A : Set ℕ) (hA : (ratioFam Q).Free A) :
    Tendsto (fun N : ℕ => H A N / Real.log N) atTop (𝓝 0) :=
  sparse_of_avoid Q hQ A hA.1 id (fun _ => 1) tendsto_id
    (tendsto_const_div_log _) (fun _ n hn r hr h1 _ => hA.2 n hn r h1 hr)

theorem intermittent (Q : Set ℕ) (hQ : Tendsto (fun N : ℕ => H Qᶜ N / Real.log N) atTop (𝓝 0))
    (A : Set ℕ) (hA : (ratioFam (alt Q)).Free A) :
    Tendsto (fun j : ℕ => H A (tau (2 * j + 1)) / Real.log (tau (2 * j + 1))) atTop (𝓝 0) := by
  refine sparse_of_avoid Q hQ A hA.1 (fun j => tau (2 * j + 1)) (fun j => tau (2 * j))
    (tau_strictMono.tendsto_atTop.comp (tendsto_two_mul_add 1)) ?_ ?_
  · refine squeeze_zero (fun i => div_nonneg (harmonic_nonneg' _) (Real.log_natCast_nonneg _))
      (fun j => ?_) (harmonic_tau_tendsto.comp (tendsto_two_mul_add 0))
    refine div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    have h1 : tau (2 * j) ≤ tau (2 * j) * tau (2 * j) :=
      Nat.le_mul_of_pos_left _ (by have := two_le_tau (2 * j); omega)
    calc (harmonic (tau (2 * j)) : ℝ) = H {n | 0 < n} (tau (2 * j)) := (H_pos_set _).symm
      _ ≤ _ := by
        rw [H_cut]
        refine le_trans ?_ (H_le_const (tau (2 * j) * tau (2 * j)) (tau (2 * j)))
        exact H_mono (fun n hn => hn.2.trans h1) _
  · intro j n hn r hr h1 h2
    exact hA.2 n hn r (by have := two_le_tau (2 * j); omega) ⟨hr, j, h1.le, h2⟩

/-! ## The three-threshold system -/

section Construction

variable (Q : Set ℕ)

/-- The rule deciding which pairs `{n, n r}` are forbidden. -/
def Bad (u v w : ℝ) (n r : ℕ) : Prop :=
  (u < s n ∧ r ∈ alt Q) ∨ (v < s n ∧ r ∈ Q) ∨ w < s n

theorem Bad.dilate (u v w : ℝ) (m n r : ℕ) (h0 : 0 < m * n) (h : Bad Q u v w n r) :
    Bad Q u v w (m * n) r := by
  have hs := s_mono h0.ne' (dvd_mul_left n m)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · exact Or.inl ⟨h1.trans_le hs, h2⟩
  · exact Or.inr (Or.inl ⟨h1.trans_le hs, h2⟩)
  · exact Or.inr (Or.inr (h1.trans_le hs))

/-- The admissible family of the three-threshold system. -/
def sys (u v w : ℝ) : Fam := pairFam (Bad Q u v w) (Bad.dilate Q u v w)

/-- The finite-optimum coefficient of the three-threshold system. -/
noncomputable def Cf (u v w : ℝ) : ℝ := coeff (sys Q u v w)

theorem Cf_le_add (u : ℝ) (η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ v v' w w' : ℝ,
    v' - v ≤ δ → w' - w ≤ δ → Cf Q u v' w' ≤ Cf Q u v w + η := by
  obtain ⟨δ, hδ, h⟩ := layer_small (η / 2) (by linarith)
  refine ⟨δ, hδ, fun v v' w w' hv hw => ?_⟩
  refine coeff_le_add _ _ (fun N => H {n | 0 < n ∧ v < s n ∧ s n ≤ v'} N +
    H {n | 0 < n ∧ w < s n ∧ s n ≤ w'} N) η ?_ ?_
  · intro η' hη'
    filter_upwards [h v v' hv, h w w' hw] with N h1 h2
    rw [add_div]; linarith
  · intro N
    obtain ⟨A, hA, hN⟩ := exists_H_eq_L (sys Q u v' w') N
    rw [← hN]
    set L1 : Set ℕ := {n | 0 < n ∧ v < s n ∧ s n ≤ v'} with hL1
    set L2 : Set ℕ := {n | 0 < n ∧ w < s n ∧ s n ≤ w'} with hL2
    set A' : Set ℕ := {n | n ∈ A ∧ n ∉ L1 ∧ n ∉ L2} with hA'
    have hfree : (sys Q u v w).Free A' := by
      refine ⟨fun n hn => hA.1 n hn.1, ?_⟩
      rintro n ⟨h1, h2, h3⟩ r hr hb ⟨h4, -, -⟩
      have h0 := hA.1 n h1
      refine hA.2 n h1 r hr ?_ h4
      rcases hb with ⟨h5, h6⟩ | ⟨h5, h6⟩ | h5
      · exact Or.inl ⟨h5, h6⟩
      · refine Or.inr (Or.inl ⟨?_, h6⟩)
        by_contra h7; exact h2 ⟨h0, h5, not_lt.mp h7⟩
      · refine Or.inr (Or.inr ?_)
        by_contra h7; exact h3 ⟨h0, h5, not_lt.mp h7⟩
    have h1 := H_le_add (A := A) (B := A') (C := L1 ∪ L2) (by
      intro n hn
      by_cases h1 : n ∈ L1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : n ∈ L2
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨hn, h1, h2⟩) N
    have h2 := H_le_add (A := L1 ∪ L2) (B := L1) (C := L2) (fun _ h => h) N
    have h3 := H_le_L _ hfree N
    linarith

theorem continuous_Cf_diag (u : ℝ) : Continuous fun v => Cf Q u v v := by
  rw [Metric.continuous_iff]
  intro v ε hε
  obtain ⟨δ, hδ, h⟩ := Cf_le_add Q u (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun v' hv' => ?_⟩
  rw [Real.dist_eq, abs_lt] at *
  have h1 := h v v' v v' hv'.2.le hv'.2.le
  have h2 := h v' v v' v (by linarith [hv'.1]) (by linarith [hv'.1])
  constructor <;> linarith

theorem continuous_Cf_right (u v : ℝ) : Continuous fun w => Cf Q u v w := by
  rw [Metric.continuous_iff]
  intro w ε hε
  obtain ⟨δ, hδ, h⟩ := Cf_le_add Q u (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun w' hw' => ?_⟩
  rw [Real.dist_eq, abs_lt] at *
  have h1 := h v v w w' (by linarith) hw'.2.le
  have h2 := h v v w' w (by linarith) (by linarith [hw'.1])
  constructor <;> linarith

theorem continuous_Fd : Continuous Fd := by
  have key : ∀ η > 0, ∃ δ > 0, ∀ t t' : ℝ, t' - t ≤ δ → Fd t' ≤ Fd t + η := by
    intro η hη
    obtain ⟨δ, hδ, h⟩ := layer_small η hη
    refine ⟨δ, hδ, fun t t' htt => ?_⟩
    refine coeff_le_add _ _ (fun N => H {n | 0 < n ∧ t < s n ∧ s n ≤ t'} N) η ?_ ?_
    · intro η' hη'
      filter_upwards [h t t' htt] with N h1
      linarith
    · intro N
      rw [L_inside, L_inside]
      apply H_le_add
      intro n hn
      by_cases h1 : s n ≤ t
      · exact Or.inl ⟨hn.1, h1⟩
      · exact Or.inr ⟨hn.1, not_le.mp h1, hn.2⟩
  rw [Metric.continuous_iff]
  intro v ε hε
  obtain ⟨δ, hδ, h⟩ := key (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun v' hv' => ?_⟩
  rw [Real.dist_eq, abs_lt] at *
  have h1 := h v v' hv'.2.le
  have h2 := h v' v (by linarith [hv'.1])
  constructor <;> linarith

theorem E_free {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) : (sys Q u v w).Free (E u) := by
  refine ⟨fun n hn => hn.1, fun n hn r _ hb => ?_⟩
  exfalso
  have := hn.2
  rcases hb with ⟨h, -⟩ | ⟨h, -⟩ | h <;> linarith

/-- Beyond the third threshold an admissible set is primitive. -/
theorem prim_part {u v w : ℝ} {A : Set ℕ} (hA : (sys Q u v w).Free A) :
    primFam.Free {n | n ∈ A ∧ w < s n} :=
  ⟨fun n hn => hA.1 n hn.1, fun n hn r hr hm => hA.2 n hn.1 r hr (Or.inr (Or.inr hn.2)) hm.1⟩

theorem Cf_diag_self (u : ℝ) : Cf Q u u u = Fd u := by
  apply le_antisymm
  · have := coeff_le_add (sys Q u u u) (inside (E u) (E_closed u)) (L primFam) 0 (by
      intro η hη
      have := (tendsto_L_div_log_of_pos primFam).eventually
        (gt_mem_nhds (show coeff primFam < 0 + η by rw [coeff_primFam]; linarith))
      exact this.mono fun N h => h.le) (by
      intro N
      obtain ⟨A, hA, hN⟩ := exists_H_eq_L (sys Q u u u) N
      rw [← hN, L_inside]
      refine (H_le_add (B := E u) (C := {n | n ∈ A ∧ u < s n}) ?_ N).trans
        (add_le_add_right (H_le_L _ (prim_part Q hA) N) _)
      intro n hn
      by_cases h : s n ≤ u
      · exact Or.inl ⟨hA.1 n hn, h⟩
      · exact Or.inr ⟨hn, not_le.mp h⟩)
    simpa [Fd, Cf] using this
  · refine le_of_tendsto_of_tendsto' (tendsto_Fd u) (tendsto_L_div_log_of_pos (sys Q u u u))
      fun N => ratio_le _ (E_free Q le_rfl le_rfl) N

theorem Cf_one_ge (u v : ℝ) : coeff (ratioFam Q) ≤ Cf Q u v 1 := by
  apply coeff_mono
  intro A hA
  refine ⟨hA.1, fun n hn r hr hb => hA.2 n hn r hr ?_⟩
  rcases hb with ⟨-, h⟩ | ⟨-, h⟩ | h
  · exact h.1
  · exact h
  · exact absurd (s_le_one n) (not_le.mpr h)

variable {Q}

/-- The part beyond the second threshold has logarithmic density zero. -/
theorem outside_v (hQ : Tendsto (fun N : ℕ => H Qᶜ N / Real.log N) atTop (𝓝 0)) {u v w : ℝ}
    {A : Set ℕ} (hA : (sys Q u v w).Free A) :
    Tendsto (fun N : ℕ => H {n | n ∈ A ∧ v < s n} N / Real.log N) atTop (𝓝 0) := by
  apply permanent Q hQ
  exact ⟨fun n hn => hA.1 n hn.1,
    fun n hn r hr hb hm => hA.2 n hn.1 r hr (Or.inr (Or.inl ⟨hn.2, hb⟩)) hm.1⟩

/-- The part beyond the first threshold is negligible along the odd cutoffs. -/
theorem outside_u (hQ : Tendsto (fun N : ℕ => H Qᶜ N / Real.log N) atTop (𝓝 0)) {u v w : ℝ}
    {A : Set ℕ} (hA : (sys Q u v w).Free A) :
    Tendsto (fun j : ℕ => H {n | n ∈ A ∧ u < s n} (tau (2 * j + 1)) /
      Real.log (tau (2 * j + 1))) atTop (𝓝 0) := by
  apply intermittent Q hQ
  exact ⟨fun n hn => hA.1 n hn.1,
    fun n hn r hr hb hm => hA.2 n hn.1 r hr (Or.inl ⟨hn.2, hb⟩) hm.1⟩

theorem liminf_le_Fd (hQ : Tendsto (fun N : ℕ => H Qᶜ N / Real.log N) atTop (𝓝 0)) {u v w : ℝ}
    {A : Set ℕ} (hA : (sys Q u v w).Free A) :
    liminf (fun N : ℕ => H A N / Real.log N) atTop ≤ Fd u := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨m, hm1, hm2⟩ := exists_between hcon
  have h1 := eventually_lt_of_lt_liminf hm2 (ratio_bddBelow A)
  have hcut : Tendsto (fun j : ℕ => tau (2 * j + 1)) atTop atTop :=
    tau_strictMono.tendsto_atTop.comp (tendsto_two_mul_add 1)
  have h2 := ((tendsto_Fd u).comp hcut).add (outside_u hQ hA)
  rw [add_zero] at h2
  obtain ⟨j, h3, h4⟩ := ((hcut.eventually h1).and (h2.eventually (gt_mem_nhds hm1))).exists
  have h5 := H_le_add (A := A) (B := E u) (C := {n | n ∈ A ∧ u < s n}) (by
    intro n hn
    by_cases h : s n ≤ u
    · exact Or.inl ⟨hA.1 n hn, h⟩
    · exact Or.inr ⟨hn, not_le.mp h⟩) (tau (2 * j + 1))
  have h6 := div_le_div_of_nonneg_right h5 (Real.log_natCast_nonneg (tau (2 * j + 1)))
  rw [add_div] at h6
  simp only [Function.comp] at h4
  linarith

theorem limsup_le_Cf (hQ : Tendsto (fun N : ℕ => H Qᶜ N / Real.log N) atTop (𝓝 0)) {u v w : ℝ}
    {A : Set ℕ} (hA : (sys Q u v w).Free A) :
    limsup (fun N : ℕ => H A N / Real.log N) atTop ≤ Cf Q u v v := by
  have h1 := (tendsto_L_div_log_of_pos (sys Q u v v)).add (outside_v hQ hA)
  rw [add_zero] at h1
  rw [Cf, ← h1.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun N => ?_)
    (ratio_bddBelow A).isCoboundedUnder_le h1.isBoundedUnder_le
  have hfree : (sys Q u v v).Free {n | n ∈ A ∧ s n ≤ v} := by
    refine ⟨fun n hn => hA.1 n hn.1, fun n hn r hr hb hm => ?_⟩
    have := hn.2
    rcases hb with h | ⟨h, -⟩ | h
    · exact hA.2 n hn.1 r hr (Or.inl h) hm.1
    · linarith
    · linarith
  have h5 := H_le_add (A := A) (B := {n | n ∈ A ∧ s n ≤ v}) (C := {n | n ∈ A ∧ v < s n}) (by
    intro n hn
    by_cases h : s n ≤ v
    · exact Or.inl ⟨hn, h⟩
    · exact Or.inr ⟨hn, not_le.mp h⟩) N
  have h6 := H_le_L _ hfree N
  show H A N / Real.log N ≤ L (sys Q u v v) N / Real.log N + _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_natCast_nonneg N)

/-- A single admissible set whose upper logarithmic density reaches `C(v,v)`. -/
theorem exists_upper (Q : Set ℕ) {u v w : ℝ} (hvw : v ≤ w) :
    ∃ A, (sys Q u v w).Free A ∧
      Cf Q u v v ≤ limsup (fun N : ℕ => H A N / Real.log N) atTop := by
  choose A hA hAL using fun j : ℕ => exists_H_eq_L (sys Q u v v) (tau (2 * j + 1 + 1))
  set B : Set ℕ := {n | ∃ j, n ∈ A j ∧ s n ≤ v ∧ tau (2 * j + 1) * tau (2 * j + 1) < n ∧
    n ≤ tau (2 * j + 1 + 1)} with hB
  have hfree : (sys Q u v w).Free B := by
    refine ⟨fun n ⟨j, hj, _⟩ => (hA j).1 n hj, ?_⟩
    rintro n ⟨i, hi, hsi, hi1, hi2⟩ r hr hb ⟨j, hj, -, hj1, hj2⟩
    have hU : u < s n ∧ r ∈ alt Q := by
      rcases hb with h | ⟨h, -⟩ | h
      · exact h
      · linarith
      · linarith
    rcases lt_trichotomy i j with hij | hij | hij
    · obtain ⟨hu, -, k, hk1, hk2⟩ := hU
      have h2i : 2 ≤ n := by have := two_le_tau (2 * i + 1); nlinarith
      have h1 : tau (2 * i + 1 + 1) ≤ tau (2 * j + 1) := tau_strictMono.monotone (by omega)
      -- the ratio lies strictly between the two cutoffs
      have h2 : tau (2 * j + 1) < r := by
        by_contra hle
        have : n * r ≤ tau (2 * j + 1) * tau (2 * j + 1) :=
          Nat.mul_le_mul (hi2.trans h1) (not_lt.mp hle)
        omega
      have h3 : r < tau (2 * j + 1 + 1) := by nlinarith
      have h4 : 2 * j + 1 < 2 * k + 1 := tau_strictMono.lt_iff_lt.mp (h2.trans_le hk2)
      have h5 : 2 * k < 2 * j + 1 + 1 := tau_strictMono.lt_iff_lt.mp (hk1.trans_lt h3)
      omega
    · subst hij
      exact (hA i).2 n hi r hr (Or.inl hU) hj
    · have h1 : tau (2 * j + 1 + 1) ≤ tau (2 * i + 1) := tau_strictMono.monotone (by omega)
      have h2 := two_le_tau (2 * i + 1)
      nlinarith
  refine ⟨B, hfree, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨m, hm1, hm2⟩ := exists_between hcon
  have h1 := eventually_lt_of_limsup_lt hm1 (ratio_bddAbove (sys Q u v w) hfree)
  have hcut : Tendsto (fun j : ℕ => tau (2 * j + 1 + 1)) atTop atTop :=
    tau_strictMono.tendsto_atTop.comp (tendsto_two_mul_add 2)
  have hp : Tendsto (fun N : ℕ => L primFam N / Real.log N) atTop (𝓝 0) := by
    have := tendsto_L_div_log_of_pos primFam
    rwa [coeff_primFam] at this
  have h2 := (((tendsto_L_div_log_of_pos (sys Q u v v)).comp hcut).sub (hp.comp hcut)).sub
    (harmonic_tau_tendsto.comp (tendsto_two_mul_add 1))
  rw [sub_zero, sub_zero] at h2
  obtain ⟨j, h3, h4⟩ := ((hcut.eventually h1).and (h2.eventually (lt_mem_nhds hm2))).exists
  simp only [Function.comp] at h4
  set N := tau (2 * j + 1 + 1)
  set t := tau (2 * j + 1) * tau (2 * j + 1)
  have c1 := H_le_add (A := {n | n ∈ A j ∧ n ≤ N}) (B := B)
    (C := {n | n ∈ A j ∧ v < s n} ∪ {n | n ≤ t}) (by
      rintro n ⟨hn, hnN⟩
      by_cases h : s n ≤ v
      · by_cases h' : n ≤ t
        · exact Or.inr (Or.inr h')
        · exact Or.inl ⟨j, hn, h, not_le.mp h', hnN⟩
      · exact Or.inr (Or.inl ⟨hn, not_le.mp h⟩)) N
  rw [← H_cut, hAL] at c1
  have c2 := H_le_add (A := {n | n ∈ A j ∧ v < s n} ∪ {n | n ≤ t})
    (B := {n | n ∈ A j ∧ v < s n}) (C := {n | n ≤ t}) (fun _ h => h) N
  have c3 := H_le_L _ (prim_part Q (hA j)) N
  have c4 := H_le_const t N
  have c5 : L (sys Q u v v) N ≤ H B N + L primFam N + harmonic t := by linarith
  have c6 := div_le_div_of_nonneg_right c5 (Real.log_natCast_nonneg N)
  rw [add_div, add_div] at c6
  linarith

end Construction

/-- The realization in terms of the pair rule, with integer cutoffs. -/
theorem realize_fam (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c < 1) :
    ∃ (B : ℕ → ℕ → Prop) (hB : ∀ m n r, 0 < m * n → B n r → B (m * n) r),
      coeff (pairFam B hB) = c ∧
      (∀ A, (pairFam B hB).Free A → liminf (fun N : ℕ => H A N / Real.log N) atTop ≤ a) ∧
      (∀ A, (pairFam B hB).Free A → limsup (fun N : ℕ => H A N / Real.log N) atTop ≤ b) ∧
      (∃ A, (pairFam B hB).Free A ∧ Tendsto (fun N : ℕ => H A N / Real.log N) atTop (𝓝 a)) ∧
      (∃ A, (pairFam B hB).Free A ∧ limsup (fun N : ℕ => H A N / Real.log N) atTop = b) := by
  obtain ⟨Q, hQ, hQc⟩ := exists_ratio_set ((1 - c) / 2) (by linarith)
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := intermediate_value_Icc (zero_le_one' ℝ) continuous_Fd.continuousOn
    (show a ∈ Set.Icc (Fd 0) (Fd 1) by rw [Fd_zero, Fd_one]; constructor <;> linarith)
  obtain ⟨v, ⟨huv, hv1⟩, hv⟩ := intermediate_value_Icc hu1 (continuous_Cf_diag Q u).continuousOn
    (show b ∈ Set.Icc (Cf Q u u u) (Cf Q u 1 1) by
      rw [Cf_diag_self, hu]
      exact ⟨hab, by have := Cf_one_ge Q u 1; linarith⟩)
  obtain ⟨w, ⟨hvw, hw1⟩, hw⟩ := intermediate_value_Icc hv1 (continuous_Cf_right Q u v).continuousOn
    (show c ∈ Set.Icc (Cf Q u v v) (Cf Q u v 1) by
      simp only at hv
      rw [hv]
      exact ⟨hbc, by have := Cf_one_ge Q u v; linarith⟩)
  simp only at hv hw
  refine ⟨Bad Q u v w, Bad.dilate Q u v w, hw, ?_, ?_, ?_, ?_⟩
  · intro A hA; rw [← hu]; exact liminf_le_Fd hQ hA
  · intro A hA; rw [← hv]; exact limsup_le_Cf hQ hA
  · refine ⟨E u, E_free Q huv hvw, ?_⟩
    have := tendsto_Fd u
    rwa [hu] at this
  · obtain ⟨A, hA, h⟩ := exists_upper Q (u := u) hvw
    refine ⟨A, hA, le_antisymm ?_ ?_⟩
    · rw [← hv]; exact limsup_le_Cf hQ hA
    · rw [← hv]; exact h

/-! ## Real cutoffs -/

theorem tendsto_log_floor :
    Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) / Real.log x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.log ((⌊x⌋₊ : ℝ) / x)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_nat_floor_div_atTop (R := ℝ))
    rwa [Real.log_one] at this
  have h2 : Tendsto (fun x : ℝ => 1 + Real.log ((⌊x⌋₊ : ℝ) / x) * (Real.log x)⁻¹) atTop (𝓝 1) := by
    simpa using (h1.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)).const_add 1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hfl : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx.le
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.log_div (by exact_mod_cast hfl.ne') (by linarith)]
  field_simp; ring

theorem floor_ratio (f : ℕ → ℝ) : (fun x : ℝ => f ⌊x⌋₊ / Real.log x) =ᶠ[atTop]
    fun x : ℝ => f ⌊x⌋₊ / Real.log (⌊x⌋₊ : ℝ) * (Real.log (⌊x⌋₊ : ℝ) / Real.log x) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hfl : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl' : (1 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hfl
  have := (Real.log_pos hfl').ne'
  field_simp

theorem tendsto_real {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun N : ℕ => f N / Real.log N) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => f ⌊x⌋₊ / Real.log x) atTop (𝓝 c) := by
  have h1 := (h.comp (tendsto_nat_floor_atTop (α := ℝ))).mul tendsto_log_floor
  rw [mul_one] at h1
  exact h1.congr' (floor_ratio f).symm

/-- Lower logarithmic density, with real cutoffs. -/
noncomputable def lowerDensity (A : Set ℕ) : ℝ :=
  liminf (fun x : ℝ => H A ⌊x⌋₊ / Real.log x) atTop

/-- Upper logarithmic density, with real cutoffs. -/
noncomputable def upperDensity (A : Set ℕ) : ℝ :=
  limsup (fun x : ℝ => H A ⌊x⌋₊ / Real.log x) atTop

theorem ratio_isBounded (A : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => H A N / Real.log N) :=
  harmonic_div_log_tendsto.isBoundedUnder_le.mono_le (Eventually.of_forall fun N =>
    div_le_div_of_nonneg_right (H_le_harmonic A N) (Real.log_natCast_nonneg N))

theorem real_ratio_bddBelow (A : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun x : ℝ => H A ⌊x⌋₊ / Real.log x) :=
  isBoundedUnder_of_eventually_ge ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx =>
    div_nonneg (H_nonneg A _) (Real.log_nonneg hx))

theorem real_ratio_bddAbove (A : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => H A ⌊x⌋₊ / Real.log x) :=
  (tendsto_real harmonic_div_log_tendsto).isBoundedUnder_le.mono_le
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx =>
      div_le_div_of_nonneg_right (H_le_harmonic A _) (Real.log_nonneg hx))

theorem upperDensity_eq (A : Set ℕ) :
    upperDensity A = limsup (fun N : ℕ => H A N / Real.log N) atTop := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun m hm => ?_
    have h1 := eventually_lt_of_limsup_lt hm (ratio_isBounded A)
    have hm0 : 0 ≤ m := by
      obtain ⟨N, hN⟩ := h1.exists; exact (ratio_nonneg A N).trans hN.le
    refine limsup_le_of_le (real_ratio_bddBelow A).isCoboundedUnder_le ?_
    filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually h1, floor_ratio (H A),
      eventually_ge_atTop (2 : ℝ)] with x h2 h3 h4
    rw [h3]
    have hfl : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by push_cast; linarith)
    have h5 : Real.log (⌊x⌋₊ : ℝ) / Real.log x ≤ 1 := by
      rw [div_le_one (Real.log_pos (by linarith))]
      exact Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
    have h6 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) / Real.log x :=
      div_nonneg (Real.log_nonneg hfl) (Real.log_nonneg (by linarith))
    nlinarith
  · refine le_of_forall_gt_imp_ge_of_dense fun m hm => ?_
    have h1 := eventually_lt_of_limsup_lt hm (real_ratio_bddAbove A)
    refine limsup_le_of_le (ratio_bddBelow A).isCoboundedUnder_le ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1] with N hN
    rw [Nat.floor_natCast] at hN
    exact hN.le

theorem lowerDensity_eq (A : Set ℕ) :
    lowerDensity A = liminf (fun N : ℕ => H A N / Real.log N) atTop := by
  apply le_antisymm
  · refine le_of_forall_lt_imp_le_of_dense fun m hm => ?_
    have h1 := eventually_lt_of_lt_liminf hm (real_ratio_bddBelow A)
    refine le_liminf_of_le (ratio_isBounded A).isCoboundedUnder_ge ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1] with N hN
    rw [Nat.floor_natCast] at hN
    exact hN.le
  · refine le_of_forall_lt_imp_le_of_dense fun m hm => ?_
    have h1 := eventually_lt_of_lt_liminf hm (ratio_bddBelow A)
    have h2 : Tendsto (fun x : ℝ => m * (Real.log (⌊x⌋₊ : ℝ) / Real.log x)) atTop (𝓝 m) := by
      simpa using tendsto_log_floor.const_mul m
    refine le_of_forall_lt_imp_le_of_dense fun m' hm' => ?_
    refine le_liminf_of_le (real_ratio_bddAbove A).isCoboundedUnder_ge ?_
    filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually h1, floor_ratio (H A),
      eventually_ge_atTop (2 : ℝ), h2.eventually (lt_mem_nhds hm')] with x h3 h4 h5 h7
    rw [h4]
    have hfl : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by push_cast; linarith)
    have h6 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) / Real.log x :=
      div_nonneg (Real.log_nonneg hfl) (Real.log_nonneg (by linarith))
    exact h7.le.trans (mul_le_mul_of_nonneg_right h3.le h6)

/-! ## Homogeneous systems and the main theorems -/

/-- A homogeneous system: a nonempty collection of nonempty finite sets of positive integers,
closed under multiplication of every member by any positive integer. -/
structure HomogeneousSystem where
  /-- The forbidden finite sets. -/
  forbidden : Set (Finset ℕ)
  nonempty : forbidden.Nonempty
  member_nonempty : ∀ S ∈ forbidden, S.Nonempty
  member_pos : ∀ S ∈ forbidden, ∀ n ∈ S, 0 < n
  dilate : ∀ S ∈ forbidden, ∀ m : ℕ, 0 < m → S.image (fun n => m * n) ∈ forbidden

namespace HomogeneousSystem

/-- A set of positive integers is free if it contains no forbidden set. -/
def Free (σ : HomogeneousSystem) (A : Set ℕ) : Prop :=
  (∀ n ∈ A, 0 < n) ∧ ∀ S ∈ σ.forbidden, ¬ (S : Set ℕ) ⊆ A

/-- `L(x) = max_{A free} H_A(x)`; see `isGreatest_maxWeight`. -/
noncomputable def maxWeight (σ : HomogeneousSystem) (x : ℝ) : ℝ :=
  sSup {h | ∃ A, σ.Free A ∧ H A ⌊x⌋₊ = h}

/-- `a`: the supremum of the lower logarithmic densities of free sets. -/
noncomputable def bestLower (σ : HomogeneousSystem) : ℝ :=
  ⨆ A : {A : Set ℕ // σ.Free A}, lowerDensity A.1

/-- `b`: the supremum of the upper logarithmic densities of free sets. -/
noncomputable def bestUpper (σ : HomogeneousSystem) : ℝ :=
  ⨆ A : {A : Set ℕ // σ.Free A}, upperDensity A.1

/-- `c` is the limiting coefficient of the finite optima. -/
def HasFiniteCoefficient (σ : HomogeneousSystem) (c : ℝ) : Prop :=
  Tendsto (fun x : ℝ => σ.maxWeight x / Real.log x) atTop (𝓝 c)

/-- The free sets form a hereditary dilation-invariant family. -/
def fam (σ : HomogeneousSystem) : Fam where
  Free := σ.Free
  empty := ⟨by simp, fun S hS h => by
    obtain ⟨n, hn⟩ := σ.member_nonempty S hS
    exact h (Finset.mem_coe.mpr hn)⟩
  pos h := h.1
  mono h hBA := ⟨fun n hn => h.1 n (hBA hn), fun S hS hSB => h.2 S hS (hSB.trans hBA)⟩
  dilate {A} h m := by
    refine ⟨fun n hn => Nat.pos_of_mul_pos_left (h.1 _ hn), fun S hS hSA => ?_⟩
    obtain ⟨n, hn⟩ := σ.member_nonempty S hS
    have hm : 0 < m := Nat.pos_of_mul_pos_right (h.1 _ (hSA (Finset.mem_coe.mpr hn)))
    refine h.2 _ (σ.dilate S hS m hm) ?_
    intro k hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hk)
    exact hSA (Finset.mem_coe.mpr hl)

theorem maxWeight_eq (σ : HomogeneousSystem) (x : ℝ) : σ.maxWeight x = L σ.fam ⌊x⌋₊ := rfl

theorem isGreatest_maxWeight (σ : HomogeneousSystem) (x : ℝ) :
    IsGreatest {h | ∃ A, σ.Free A ∧ H A ⌊x⌋₊ = h} (σ.maxWeight x) := by
  obtain ⟨A, hA, h⟩ := exists_H_eq_L σ.fam ⌊x⌋₊
  refine ⟨⟨A, hA, h⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact H_le_L σ.fam hA _

theorem hasFiniteCoefficient (σ : HomogeneousSystem) : σ.HasFiniteCoefficient (coeff σ.fam) :=
  tendsto_real (tendsto_L_div_log_of_pos σ.fam)

/-- Losing one element of a forbidden set costs a positive proportion. -/
theorem coeff_lt_one (σ : HomogeneousSystem) : coeff σ.fam < 1 := by
  classical
  obtain ⟨S, hS⟩ := σ.nonempty
  set y := S.sup id with hy
  have hle : ∀ n ∈ S, n ≤ y := fun n hn => Finset.le_sup (f := id) hn
  obtain ⟨n₀, hn₀⟩ := σ.member_nonempty S hS
  have hy0 : 0 < y := lt_of_lt_of_le (σ.member_pos S hS n₀ hn₀) (hle n₀ hn₀)
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy0
  have hd := d_pos y
  have key : coeff σ.fam ≤ 1 - d y * (y : ℝ)⁻¹ := by
    apply coeff_le_of _ y
    intro F hF hfree
    have hnot := hfree.2 S hS
    rw [Finset.coe_subset, Finset.not_subset] at hnot
    obtain ⟨n, hnS, hnF⟩ := hnot
    have hnpos := σ.member_pos S hS n hnS
    have h1 := d_mul_wt_le_one (y := y) (F := insert n F) (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact Nat.mem_smoothNumbers_of_lt hnpos (by have := hle k hnS; omega)
      · exact hF k h)
    have h2 : wt (insert n F) = (n : ℝ)⁻¹ + wt F := by
      unfold wt; rw [Finset.sum_insert hnF]
    have h3 : (y : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast hnpos) (by exact_mod_cast hle n hnS)
    have h4 := mul_le_mul_of_nonneg_left h3 hd.le
    rw [h2, mul_add] at h1
    linarith
  have : 0 < d y * (y : ℝ)⁻¹ := by positivity
  linarith

instance (σ : HomogeneousSystem) : Nonempty {A : Set ℕ // σ.Free A} := ⟨⟨∅, σ.fam.empty⟩⟩

theorem lowerDensity_nonneg (A : Set ℕ) : 0 ≤ lowerDensity A := by
  rw [lowerDensity_eq]
  exact le_liminf_of_le (ratio_isBounded A).isCoboundedUnder_ge
    (Eventually.of_forall (ratio_nonneg A))

theorem lowerDensity_le_upperDensity (A : Set ℕ) : lowerDensity A ≤ upperDensity A :=
  liminf_le_limsup (real_ratio_bddAbove A) (real_ratio_bddBelow A)

theorem upperDensity_le (σ : HomogeneousSystem) {A : Set ℕ} (hA : σ.Free A) :
    upperDensity A ≤ coeff σ.fam := by
  rw [upperDensity_eq]; exact limsup_ratio_le σ.fam hA

theorem bddAbove_upper (σ : HomogeneousSystem) :
    BddAbove (Set.range fun A : {A : Set ℕ // σ.Free A} => upperDensity A.1) :=
  ⟨coeff σ.fam, by rintro _ ⟨A, rfl⟩; exact σ.upperDensity_le A.2⟩

theorem bddAbove_lower (σ : HomogeneousSystem) :
    BddAbove (Set.range fun A : {A : Set ℕ // σ.Free A} => lowerDensity A.1) :=
  ⟨coeff σ.fam, by
    rintro _ ⟨A, rfl⟩; exact (lowerDensity_le_upperDensity _).trans (σ.upperDensity_le A.2)⟩

end HomogeneousSystem

open HomogeneousSystem

/-- **Range theorem.** For every homogeneous system the limit `c` of `L(x) / log x` exists, and
`0 ≤ a ≤ b ≤ c < 1`. -/
theorem klotz_range (σ : HomogeneousSystem) :
    ∃ c : ℝ, σ.HasFiniteCoefficient c ∧
      0 ≤ σ.bestLower ∧ σ.bestLower ≤ σ.bestUpper ∧ σ.bestUpper ≤ c ∧ c < 1 := by
  refine ⟨coeff σ.fam, σ.hasFiniteCoefficient, ?_, ?_, ?_, σ.coeff_lt_one⟩
  · exact (lowerDensity_nonneg _).trans (le_ciSup σ.bddAbove_lower ⟨∅, σ.fam.empty⟩)
  · exact ciSup_mono σ.bddAbove_upper fun A => lowerDensity_le_upperDensity A.1
  · exact ciSup_le fun A => σ.upperDensity_le A.2

/-- **Realization theorem.** Every triple `0 ≤ a ≤ b ≤ c < 1` is attained by a homogeneous system
all of whose forbidden sets are pairs `{x, r x}` with an integer `r ≥ 2`. Moreover some free set
has logarithmic density `a`, and some free set has upper logarithmic density `b`. -/
theorem klotz_realization (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c < 1) :
    ∃ σ : HomogeneousSystem,
      (∀ S ∈ σ.forbidden, ∃ x r : ℕ, 0 < x ∧ 2 ≤ r ∧ S = {x, r * x}) ∧
      σ.bestLower = a ∧ σ.bestUpper = b ∧ σ.HasFiniteCoefficient c ∧
      (∃ A, σ.Free A ∧ Tendsto (fun x : ℝ => H A ⌊x⌋₊ / Real.log x) atTop (𝓝 a)) ∧
      (∃ A, σ.Free A ∧ upperDensity A = b) := by
  classical
  obtain ⟨B, hB, h1, h2, h3, ⟨A₁, hA₁, h4⟩, ⟨A₂, hA₂, h5⟩⟩ := realize_fam a b c ha hab hbc hc
  -- some pair is forbidden, since otherwise the coefficient would be one
  obtain ⟨n₀, r₀, hn₀, hr₀, hb₀⟩ : ∃ n r, 0 < n ∧ 2 ≤ r ∧ B n r := by
    by_contra hcon
    push Not at hcon
    have hall : (pairFam B hB).Free {n | 0 < n} :=
      ⟨fun n hn => hn, fun n hn r hr hb => absurd hb (hcon n r hn hr)⟩
    have := le_of_tendsto_of_tendsto' harmonic_div_log_tendsto
      (tendsto_L_div_log_of_pos (pairFam B hB)) (fun N => by
        rw [← H_pos_set]; exact ratio_le _ hall N)
    linarith
  let σ : HomogeneousSystem :=
    { forbidden := {S | ∃ n r, 0 < n ∧ 2 ≤ r ∧ B n r ∧ S = {n, r * n}}
      nonempty := ⟨_, n₀, r₀, hn₀, hr₀, hb₀, rfl⟩
      member_nonempty := by rintro _ ⟨n, r, -, -, -, rfl⟩; exact ⟨n, by simp⟩
      member_pos := by
        rintro _ ⟨n, r, hn, hr, -, rfl⟩ k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hn
        · exact Nat.mul_pos (by omega) hn
      dilate := by
        rintro _ ⟨n, r, hn, hr, hb, rfl⟩ m hm
        refine ⟨m * n, r, Nat.mul_pos hm hn, hr, hB m n r (Nat.mul_pos hm hn) hb, ?_⟩
        rw [Finset.image_insert, Finset.image_singleton]
        congr 2; ring }
  have hiff : ∀ A, σ.Free A ↔ (pairFam B hB).Free A := by
    intro A
    constructor
    · rintro ⟨h6, h7⟩
      refine ⟨h6, fun n hn r hr hb hm => h7 {n, r * n} ⟨n, r, h6 n hn, hr, hb, rfl⟩ ?_⟩
      intro k hk
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · exact hn
      · rwa [mul_comm]
    · rintro ⟨h6, h7⟩
      refine ⟨h6, ?_⟩
      rintro _ ⟨n, r, hn, hr, hb, rfl⟩ hsub
      refine h7 n (hsub (by simp)) r hr hb ?_
      rw [mul_comm]; exact hsub (by simp)
  have hcoef : σ.HasFiniteCoefficient c := by
    have e : ∀ x, σ.maxWeight x = L (pairFam B hB) ⌊x⌋₊ := by
      intro x; unfold HomogeneousSystem.maxWeight L; simp only [hiff]
    have := tendsto_real (tendsto_L_div_log_of_pos (pairFam B hB))
    rw [h1] at this
    unfold HomogeneousSystem.HasFiniteCoefficient
    simpa only [e] using this
  have hA₁' := tendsto_real h4
  refine ⟨σ, ?_, ?_, ?_, hcoef, ⟨A₁, (hiff _).mpr hA₁, hA₁'⟩,
    ⟨A₂, (hiff _).mpr hA₂, by rw [upperDensity_eq]; exact h5⟩⟩
  · rintro S ⟨n, r, hn, hr, -, rfl⟩; exact ⟨n, r, hn, hr, rfl⟩
  · apply le_antisymm
    · refine ciSup_le fun A => ?_
      rw [lowerDensity_eq]; exact h2 A.1 ((hiff _).mp A.2)
    · refine le_trans (le_of_eq ?_) (le_ciSup σ.bddAbove_lower ⟨A₁, (hiff _).mpr hA₁⟩)
      exact hA₁'.liminf_eq.symm
  · apply le_antisymm
    · refine ciSup_le fun A => ?_
      rw [upperDensity_eq]; exact h3 A.1 ((hiff _).mp A.2)
    · refine le_trans (le_of_eq ?_) (le_ciSup σ.bddAbove_upper ⟨A₂, (hiff _).mpr hA₂⟩)
      rw [upperDensity_eq]; exact h5.symm

/-- **Main theorem.** A real triple `(a, b, c)` arises from a homogeneous system exactly when
`0 ≤ a ≤ b ≤ c < 1`. -/
theorem klotz_exact_range (a b c : ℝ) :
    (∃ σ : HomogeneousSystem,
      σ.bestLower = a ∧ σ.bestUpper = b ∧ σ.HasFiniteCoefficient c) ↔
      0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c < 1 := by
  constructor
  · rintro ⟨σ, rfl, rfl, hc⟩
    obtain ⟨c', hc', h1, h2, h3, h4⟩ := klotz_range σ
    obtain rfl := tendsto_nhds_unique hc hc'
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨σ, -, h5, h6, h7, -⟩ := klotz_realization a b c h1 h2 h3 h4
    exact ⟨σ, h5, h6, h7⟩

end KlotzLogarithmicDensity
