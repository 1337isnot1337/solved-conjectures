/-
Sampling polynomials with all zeros on the unit circle: power norms on a regular polygon
(Section 7), the minimizers for `1 ≤ p < ∞`, and the smallest cases.
-/
import Conjectures.ErdosPolynomialSampling.Norm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace ErdosPolynomialSampling

open Complex Polynomial Finset Filter
open scoped Real Topology

variable {n : ℕ}

/-! ### The power norms and their duals -/

/-- The unnormalized `ℓ^p` norm. -/
noncomputable def lpNorm (n : ℕ) (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (Fin (n + 1) → ℝ) :=
  Seminorm.of (fun v => (∑ j, |v j| ^ p) ^ (1 / p))
    (fun u v => by
      refine le_trans ?_ (Real.Lp_add_le univ (fun j => |u j|) (fun j => |v j|) hp
        |>.trans_eq (by simp only [abs_abs]))
      refine Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        (sum_le_sum fun j _ => Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith))
        (one_div_nonneg.2 (by linarith))
      exact (abs_add_le _ _).trans_eq (abs_of_nonneg (by positivity)).symm)
    (fun a v => by
      have hp0 : p ≠ 0 := by linarith
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _), one_div,
        Real.rpow_rpow_inv (abs_nonneg _) hp0])

/-- The `ℓ^∞` norm. -/
noncomputable def supNorm (n : ℕ) : Seminorm ℝ (Fin (n + 1) → ℝ) :=
  normSeminorm ℝ (Fin (n + 1) → ℝ)

lemma lpNorm_apply (p : ℝ) (hp : 1 ≤ p) (v : Fin (n + 1) → ℝ) :
    lpNorm n p hp v = (∑ j, |v j| ^ p) ^ (1 / p) := rfl

lemma lpNorm_isAbsNorm (p : ℝ) (hp : 1 ≤ p) : IsAbsNorm (lpNorm n p hp) := by
  have hp0 : p ≠ 0 := by linarith
  refine ⟨fun v hv => ?_, fun u v h => by simp only [lpNorm_apply, h]⟩
  have hnn : ∀ j ∈ (univ : Finset (Fin (n + 1))), 0 ≤ |v j| ^ p := fun j _ =>
    Real.rpow_nonneg (abs_nonneg _) _
  rw [lpNorm_apply, Real.rpow_eq_zero (sum_nonneg hnn) (one_div_ne_zero hp0),
    sum_eq_zero_iff_of_nonneg hnn] at hv
  funext j
  have := hv j (mem_univ _)
  rwa [Real.rpow_eq_zero (abs_nonneg _) hp0, abs_eq_zero] at this

lemma lpNorm_perm (p : ℝ) (hp : 1 ≤ p) (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → ℝ) :
    lpNorm n p hp (u ∘ σ) = lpNorm n p hp u := by
  rw [lpNorm_apply, lpNorm_apply]
  congr 1
  exact Equiv.sum_comp σ fun j => |u j| ^ p

lemma supNorm_le_iff (v : Fin (n + 1) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    supNorm n v ≤ c ↔ ∀ j, |v j| ≤ c :=
  pi_norm_le_iff_of_nonneg hc

lemma abs_le_supNorm (v : Fin (n + 1) → ℝ) (j) : |v j| ≤ supNorm n v :=
  norm_le_pi_norm v j

lemma supNorm_isAbsNorm : IsAbsNorm (supNorm n) := by
  refine ⟨fun v hv => ?_, fun u v h => ?_⟩
  · exact norm_eq_zero.1 hv
  · have key : ∀ u v : Fin (n + 1) → ℝ, (∀ j, |u j| = |v j|) → supNorm n u ≤ supNorm n v := by
      intro u v h
      rw [supNorm_le_iff _ (apply_nonneg _ _)]
      exact fun j => (h j).le.trans (abs_le_supNorm v j)
    exact le_antisymm (key u v h) (key v u fun j => (h j).symm)

lemma supNorm_perm (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → ℝ) :
    supNorm n (u ∘ σ) = supNorm n u := by
  refine le_antisymm ?_ ?_
  · rw [supNorm_le_iff _ (apply_nonneg _ _)]
    exact fun j => abs_le_supNorm u (σ j)
  · rw [supNorm_le_iff _ (apply_nonneg _ _)]
    intro j
    have := abs_le_supNorm (u ∘ σ) (σ.symm j)
    simpa using this

lemma dual_supNorm {y : Fin (n + 1) → ℝ} (hy : ∀ j, 0 ≤ y j) :
    dual (supNorm n) y = ∑ j, y j := by
  have hΦ := supNorm_isAbsNorm (n := n)
  refine le_antisymm (hΦ.dual_le fun v hv => ?_) ?_
  · rw [supNorm_le_iff _ zero_le_one] at hv
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (hy j) ((le_abs_self _).trans (hv j))
  · have := hΦ.le_dual y fun _ => 1
    simp only [mul_one] at this
    refine this.trans (mul_le_of_le_one_right (hΦ.dual_nonneg _) ?_)
    rw [supNorm_le_iff _ zero_le_one]
    simp

/-- The dual maximizer of the `ℓ^p` norm. -/
noncomputable def lpMax (p q : ℝ) (y : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  y j ^ (q - 1) / (∑ k, y k ^ q) ^ (1 / p)

section Holder

variable {p q : ℝ} (hpq : p.HolderConjugate q) {y : Fin (n + 1) → ℝ} (hy : ∀ j, 0 ≤ y j)
include hpq hy

lemma lpMax_spec (hpos : 0 < ∑ k, y k ^ q) :
    (∀ j, 0 ≤ lpMax p q y j) ∧ lpNorm n p hpq.lt.le (lpMax p q y) = 1 ∧
    ∑ j, y j * lpMax p q y j = (∑ k, y k ^ q) ^ (1 / q) := by
  set S := ∑ k, y k ^ q with hS
  have hp0 := hpq.pos.ne'
  have hq0 := hpq.symm.pos.ne'
  have hq1 := hpq.symm.lt
  have hD : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hpos _
  have hn0 : ∀ j, 0 ≤ lpMax p q y j := fun j =>
    div_nonneg (Real.rpow_nonneg (hy j) _) hD.le
  refine ⟨hn0, ?_, ?_⟩
  · have h1 : ∀ j, |lpMax p q y j| ^ p = y j ^ q / S := by
      intro j
      rw [abs_of_nonneg (hn0 j), lpMax, ← hS,
        Real.div_rpow (Real.rpow_nonneg (hy j) _) hD.le, ← Real.rpow_mul (hy j),
        ← Real.rpow_mul hpos.le, one_div, inv_mul_cancel₀ hp0, Real.rpow_one,
        hpq.symm.sub_one_mul_conj]
    rw [lpNorm_apply, sum_congr rfl fun j _ => h1 j, ← sum_div, ← hS, div_self hpos.ne',
      Real.one_rpow]
  · have h1 : ∀ j, y j * lpMax p q y j = y j ^ q / S ^ (1 / p) := by
      intro j
      rw [lpMax, ← hS, ← mul_div_assoc]
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one (y j)]
      rw [← Real.rpow_add' (hy j) (by rw [add_sub_cancel]; exact hq0), add_sub_cancel]
    rw [sum_congr rfl fun j _ => h1 j, ← sum_div, ← hS]
    rw [div_eq_iff hD.ne', ← Real.rpow_add hpos]
    have : 1 / q + 1 / p = 1 := by
      rw [add_comm, one_div, one_div, hpq.inv_add_inv_eq_one]
    rw [this, Real.rpow_one]

lemma dual_lpNorm (hpos : 0 < ∑ k, y k ^ q) :
    dual (lpNorm n p hpq.lt.le) y = (∑ k, y k ^ q) ^ (1 / q) := by
  have hΦ := lpNorm_isAbsNorm (n := n) p hpq.lt.le
  obtain ⟨_, h1, h2⟩ := lpMax_spec hpq hy hpos
  refine le_antisymm (hΦ.dual_le fun v hv => ?_) ?_
  · have h3 := Real.inner_le_Lp_mul_Lq univ y v hpq.symm
    have h4 : ∑ j, |y j| ^ q = ∑ j, y j ^ q :=
      sum_congr rfl fun j _ => by rw [abs_of_nonneg (hy j)]
    rw [h4] at h3
    refine h3.trans (mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) ?_)
    exact hv
  · rw [← h2]
    have := hΦ.le_dual y (lpMax p q y)
    rwa [h1, mul_one] at this

/-- The maximizer of a linear functional on the `ℓ^p` ball is unique. -/
lemma eq_lpMax (hpos : 0 < ∑ k, y k ^ q) {v : Fin (n + 1) → ℝ}
    (hv : lpNorm n p hpq.lt.le v ≤ 1)
    (he : ∑ j, y j * v j = dual (lpNorm n p hpq.lt.le) y) : v = lpMax p q y := by
  have hΦ := lpNorm_isAbsNorm (n := n) p hpq.lt.le
  obtain ⟨_, h1, h2⟩ := lpMax_spec hpq hy hpos
  set z := lpMax p q y with hz
  set M := (∑ k, y k ^ q) ^ (1 / q) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hpos _
  rw [dual_lpNorm hpq hy hpos, ← hM] at he
  by_contra hne
  set u : Fin (n + 1) → ℝ := fun j => (v j + z j) / 2 with hu
  have hp1 := hpq.lt
  have hp0 := hpq.pos
  have hsum : ∀ x : Fin (n + 1) → ℝ, lpNorm n p hpq.lt.le x ≤ 1 → ∑ j, |x j| ^ p ≤ 1 := by
    intro x hx
    rw [lpNorm_apply] at hx
    by_contra h
    exact (Real.one_lt_rpow (not_le.1 h) (one_div_pos.2 hp0)).not_ge hx
  have hconv := strictConvexOn_rpow hp1
  have hmid : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ((a + b) / 2) ^ p ≤ (a ^ p + b ^ p) / 2 ∧ (a ≠ b → ((a + b) / 2) ^ p < (a ^ p + b ^ p) / 2) := by
    intro a b ha hb
    have e : (a + b) / 2 = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by simp only [smul_eq_mul]; ring
    have e' : (a ^ p + b ^ p) / 2 = (1 / 2 : ℝ) • a ^ p + (1 / 2 : ℝ) • b ^ p := by
      simp only [smul_eq_mul]; ring
    rw [e, e']
    exact ⟨hconv.convexOn.2 ha hb (by norm_num) (by norm_num) (by norm_num),
      fun hab => hconv.2 ha hb hab (by norm_num) (by norm_num) (by norm_num)⟩
  have habs : ∀ j, |u j| ≤ (|v j| + |z j|) / 2 := by
    intro j
    rw [hu]; simp only
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le
  have hle : ∀ j, |u j| ^ p ≤ (|v j| ^ p + |z j| ^ p) / 2 := fun j =>
    (Real.rpow_le_rpow (abs_nonneg _) (habs j) hp0.le).trans
      (hmid _ _ (abs_nonneg _) (abs_nonneg _)).1
  have hlt : ∃ j, |u j| ^ p < (|v j| ^ p + |z j| ^ p) / 2 := by
    by_cases h : ∀ j, |v j| = |z j|
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      have hvz : v j = -z j := (abs_eq_abs.1 (h j)).resolve_left hj
      have hz0 : z j ≠ 0 := fun h0 => hj (by rw [hvz, h0, neg_zero])
      refine ⟨j, ?_⟩
      have hu0 : u j = 0 := by rw [hu]; simp only; rw [hvz, neg_add_cancel, zero_div]
      rw [hu0, abs_zero, Real.zero_rpow hp0.ne', h j]
      have := Real.rpow_pos_of_pos (abs_pos.2 hz0) p
      linarith
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j, (Real.rpow_le_rpow (abs_nonneg _) (habs j) hp0.le).trans_lt
        ((hmid _ _ (abs_nonneg _) (abs_nonneg _)).2 hj)⟩
  have hu1 : ∑ j, |u j| ^ p < 1 := by
    obtain ⟨j, hj⟩ := hlt
    refine (sum_lt_sum (fun j _ => hle j) ⟨j, mem_univ _, hj⟩).trans_le ?_
    rw [← sum_div, sum_add_distrib]
    have a := hsum v hv
    have b := hsum z h1.le
    linarith
  have hun : lpNorm n p hpq.lt.le u < 1 := by
    rw [lpNorm_apply]
    exact Real.rpow_lt_one (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hu1
      (one_div_pos.2 hp0)
  have hyu : ∑ j, y j * u j = M := by
    have : ∀ j, y j * u j = (y j * v j + y j * z j) / 2 := fun j => by rw [hu]; ring
    rw [sum_congr rfl fun j _ => this j, ← sum_div, sum_add_distrib, he, h2]
    ring
  have := hΦ.le_dual y u
  rw [hyu, dual_lpNorm hpq hy hpos, ← hM] at this
  exact this.not_gt (mul_lt_of_lt_one_right hM0 hun)

end Holder

/-! ### The power sums of chords on a regular polygon -/

/-- `S_q(a) = ∑_k |sin (π (k - a) / N)| ^ q`. -/
noncomputable def S (n : ℕ) (q a : ℝ) : ℝ := ∑ k : Fin (n + 1), sinVec n a k ^ q

lemma sinVec_nonneg (a : ℝ) (k : Fin (n + 1)) : 0 ≤ sinVec n a k := abs_nonneg _

lemma S_periodic (q : ℝ) : Function.Periodic (S n q) 1 := by
  intro a
  unfold S
  refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun k => ?_
  rw [sinVec_add_one, Equiv.subRight_apply]

lemma continuous_S {q : ℝ} (hq : 0 < q) : Continuous (S n q) := by
  unfold S sinVec
  refine continuous_finsetSum _ fun k _ => ?_
  exact (Continuous.abs (by fun_prop)).rpow_const fun _ => Or.inr hq.le

lemma S_pos (hn : n ≠ 0) {q : ℝ} (a : ℝ) : 0 < S n q a := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have : ∃ k : Fin (n + 1), 0 < sinVec n a k := by
    by_contra h
    push Not at h
    have h0 : ∀ k : Fin (n + 1), Real.sin (π * ((k.val : ℝ) - a) / (n + 1)) = 0 := fun k =>
      abs_eq_zero.1 (le_antisymm (h k) (sinVec_nonneg a k))
    have h1 := h0 0
    have h2 := h0 ⟨1, by omega⟩
    have e : π * (((1 : ℕ) : ℝ) - a) / (n + 1)
        = π * (((0 : ℕ) : ℝ) - a) / (n + 1) + π / (n + 1) := by push_cast; ring
    rw [Fin.val_zero] at h1
    change Real.sin (π * (((1 : ℕ) : ℝ) - a) / (n + 1)) = 0 at h2
    rw [e, Real.sin_add, h1, zero_mul, zero_add] at h2
    have hs : 0 < Real.sin (π / (n + 1)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ hN]
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      nlinarith [Real.pi_pos]
    have hc := (mul_eq_zero.1 h2).resolve_right hs.ne'
    have := Real.sin_sq_add_cos_sq (π * (((0 : ℕ) : ℝ) - a) / (n + 1))
    rw [h1, hc] at this
    norm_num at this
  obtain ⟨k, hk⟩ := this
  exact sum_pos' (fun _ _ => Real.rpow_nonneg (sinVec_nonneg _ _) _)
    ⟨k, mem_univ _, Real.rpow_pos_of_pos hk _⟩

lemma rolle_iterate (m : ℕ) : ∀ (g : ℕ → ℝ → ℝ),
    (∀ k < m, ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (g k) (g (k + 1) y) y) →
    ∀ z : Fin (m + 1) → ℝ, StrictMono z → (∀ i, z i ∈ Set.Ioo (-1 : ℝ) 1) →
      (∀ i, g 0 (z i) = 0) → ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1, g m ξ = 0 := by
  induction m with
  | zero => exact fun g _ z _ hz h0 => ⟨z 0, hz 0, h0 0⟩
  | succ m ih =>
    intro g hg z hz hmem h0
    have hroll : ∀ i : Fin (m + 1), ∃ x ∈ Set.Ioo (z i.castSucc) (z i.succ), g 1 x = 0 := by
      intro i
      have hab := hz i.castSucc_lt_succ
      have hsub : Set.Icc (z i.castSucc) (z i.succ) ⊆ Set.Ioo (-1) 1 := fun x hx =>
        ⟨(hmem _).1.trans_le hx.1, hx.2.trans_lt (hmem _).2⟩
      exact exists_hasDerivAt_eq_zero hab
        (fun x hx => (hg 0 m.succ_pos x (hsub hx)).continuousAt.continuousWithinAt)
        (by rw [h0, h0]) fun x hx => hg 0 m.succ_pos x (hsub (Set.Ioo_subset_Icc_self hx))
    choose x hx hx0 using hroll
    refine ih (fun k => g (k + 1)) (fun k hk => hg (k + 1) (by omega)) x ?_
      (fun i => ⟨(hmem _).1.trans (hx i).1, (hx i).2.trans (hmem _).2⟩) hx0
    intro a b hab
    have : z a.succ ≤ z b.castSucc := hz.monotone (Fin.succ_le_castSucc_iff.2 hab)
    exact (hx a).2.trans_le (this.trans (hx b).1.le)

/-- A divided difference is a value of the derivative. -/
lemma divided_difference (g : ℕ → ℝ → ℝ)
    (hg : ∀ k < n, ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (g k) (g (k + 1) y) y)
    (y : Fin (n + 1) → ℝ) (hy : Function.Injective y) (hmem : ∀ i, y i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1,
      ∑ i, g 0 (y i) / ∏ j ∈ univ.erase i, (y i - y j) = g n ξ / n.factorial := by
  set I := Lagrange.interpolate univ y fun i => g 0 (y i) with hI
  have hdeg : I.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    exact (Lagrange.degree_interpolate_lt (fun i => g 0 (y i)) (s := univ) hy.injOn).trans_eq
      (by simp)
  have hnd : I.natDegree ≤ n := by
    by_cases h : I = 0
    · simp [h]
    · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h).2 hdeg)
  set e : ℕ → ℝ → ℝ := fun k x => g k x - (derivative^[k] I).eval x with he
  set σ := Tuple.sort y with hσ
  have hsm : StrictMono (y ∘ σ) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hy.comp σ.injective)
  obtain ⟨ξ, hξ, h0⟩ := rolle_iterate n e (fun k hk x hx => by
      have := (derivative^[k] I).hasDerivAt x
      rw [he]
      simp only [Function.iterate_succ_apply']
      exact (hg k hk x hx).sub this) (y ∘ σ) hsm (fun i => hmem _) fun i => by
    rw [he]
    simp only [Function.iterate_zero, id_eq, Function.comp]
    rw [hI, Lagrange.eval_interpolate_at_node _ hy.injOn (mem_univ _), sub_self]
  refine ⟨ξ, hξ, ?_⟩
  have hC : derivative^[n] I = C ((n.factorial : ℝ) * I.coeff n) := by
    have h1 : (derivative^[n] I).natDegree = 0 :=
      Nat.le_zero.1 ((natDegree_iterate_derivative I n).trans (by omega))
    rw [eq_C_of_natDegree_eq_zero h1, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul]
  have hc := Lagrange.coeff_eq_sum (s := univ) (v := y) hy.injOn (P := I) (by simpa using hdeg)
  rw [card_univ, Fintype.card_fin, add_tsub_cancel_right] at hc
  have hgn : g n ξ = (n.factorial : ℝ) * I.coeff n := by
    have := h0
    rw [he] at this
    simp only [hC, eval_C] at this
    linarith
  rw [hgn, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero), hc]
  refine sum_congr rfl fun i _ => ?_
  rw [hI, Lagrange.eval_interpolate_at_node _ hy.injOn (mem_univ _)]

/-- The derivatives of `((1 - y) / 2) ^ r`. -/
noncomputable def fd (r : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (2 : ℝ) ^ (-r) * ((-1) ^ k * ∏ h ∈ range k, (r - h)) * (1 - y) ^ (r - k)

lemma hasDerivAt_fd (r : ℝ) (k : ℕ) {y : ℝ} (hy : y < 1) :
    HasDerivAt (fd r k) (fd r (k + 1) y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := (hasDerivAt_id y).const_sub 1
  have h2 := h1.rpow_const (p := r - k) (Or.inl (by linarith : (1 : ℝ) - y ≠ 0))
  refine (h2.const_mul _).congr_deriv ?_
  unfold fd
  rw [prod_range_succ, pow_succ, show r - ((k + 1 : ℕ) : ℝ) = r - k - 1 by push_cast; ring]
  ring

/-- The sign `σ` of the comparison. -/
noncomputable def sig (n : ℕ) (q : ℝ) : ℝ := (-1) ^ (n + 1) * ∏ h ∈ range (n + 1), (q / 2 - h)

lemma hasDerivAt_S {q a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ha2 : a ≠ 1 / 2) :
    ∃ c > 0, HasDerivAt (S n q) (-(c * Real.sin (2 * π * a) * sig n q)) a := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  set r := q / 2 with hr
  set θ : Fin (n + 1) → ℝ → ℝ := fun k x => 2 * π * ((k.val : ℝ) - x) / (n + 1) with hθ
  set y : Fin (n + 1) → ℝ := fun k => Real.cos (θ k a) with hy
  have h2a : ∀ m : ℤ, 2 * a ≠ m := by
    intro m h
    have h1 : (0 : ℝ) < m := h ▸ by linarith
    have h2 : (m : ℝ) < 2 := h ▸ by linarith
    have h1' : (0 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < 2 := by exact_mod_cast h2
    have : m = 1 := by omega
    rw [this, Int.cast_one] at h
    exact ha2 (by linarith)
  have hNθ : ∀ k, ((n + 1 : ℕ) : ℝ) * θ k a = (k.val : ℤ) * (2 * π) - 2 * π * a := by
    intro k
    rw [hθ]; push_cast; field_simp
  have hsinθ : ∀ k, Real.sin (θ k a) ≠ 0 := by
    intro k h
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
    rw [hθ] at hm
    simp only at hm
    refine h2a (2 * k.val - m * (n + 1)) ?_
    have : (m : ℝ) * (n + 1) = 2 * ((k.val : ℝ) - a) := by
      have := congrArg (fun x => x * ((n : ℝ) + 1) / π) hm
      have hpi := Real.pi_ne_zero
      field_simp at this
      linear_combination this
    push_cast
    linear_combination this
  have hmem : ∀ k, y k ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro k
    have h1 := Real.sin_sq_add_cos_sq (θ k a)
    have h2 : 0 < Real.sin (θ k a) ^ 2 := pow_two_pos_of_ne_zero (hsinθ k)
    have h3 : Real.cos (θ k a) ^ 2 < 1 := by linarith
    have h4 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h3)
    exact h4
  have hinj : Function.Injective y := by
    intro k l h
    obtain ⟨m, hm⟩ := Real.cos_eq_cos_iff.1 h
    have hk := k.isLt
    have hl := l.isLt
    have hpi := Real.pi_ne_zero
    rcases hm with hm | hm
    · have e : (l.val : ℝ) - k.val = m * (n + 1) := by
        rw [hθ] at hm
        simp only at hm
        field_simp at hm
        linear_combination hm
      have e' : (l.val : ℤ) - k.val = m * (n + 1) := by exact_mod_cast e
      have : m = 0 := by
        rcases lt_trichotomy m 0 with h | h | h
        · have : m * ((n : ℤ) + 1) ≤ -1 * ((n : ℤ) + 1) :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        · exact h
        · have : 1 * ((n : ℤ) + 1) ≤ m * ((n : ℤ) + 1) :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
      rw [this, zero_mul] at e'
      exact Fin.ext (by omega)
    · exfalso
      refine h2a (k.val + l.val - m * (n + 1)) ?_
      rw [hθ] at hm
      simp only at hm
      field_simp at hm
      push_cast
      linear_combination -hm
  have hs2 : Real.sin (2 * π * a) ≠ 0 := by
    intro h
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
    refine h2a m ?_
    have hpi := Real.pi_ne_zero
    exact mul_right_cancel₀ hpi (by linear_combination -hm)
  set T := Polynomial.Chebyshev.T ℝ (n + 1 : ℕ) with hT
  set u := Real.cos (2 * π * a) with hu
  have hTy : ∀ k, T.eval (y k) = u := by
    intro k
    rw [hy, hT]
    simp only
    rw [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, hNθ, hu, Real.cos_int_mul_two_pi_sub]
  have hTd : T.natDegree = n + 1 := by
    rw [hT, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hTl : T.leadingCoeff = 2 ^ n := by
    rw [hT, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, add_tsub_cancel_right]
  have hfac : T - C u = C ((2 : ℝ) ^ n) * Lagrange.nodal univ y := by
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    have hT0 : T ≠ 0 := leadingCoeff_ne_zero.1 (hTl ▸ h2n)
    have hTdeg : T.degree = ((n + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hT0, hTd]
    have hlt : (C u).degree < T.degree := by
      rw [hTdeg]
      exact degree_C_le.trans_lt (by exact_mod_cast n.succ_pos)
    have hsub : (T - C u).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt hlt, hTdeg]
    refine eq_of_degree_le_of_eval_index_eq (s := univ) (v := y) hinj.injOn ?_ ?_ ?_ ?_
    · rw [hsub, card_univ, Fintype.card_fin]
    · rw [hsub, degree_C_mul h2n, Lagrange.degree_nodal, card_univ, Fintype.card_fin]
    · rw [leadingCoeff_sub_of_degree_lt hlt, hTl, leadingCoeff_mul, leadingCoeff_C,
        Lagrange.nodal_monic.leadingCoeff, mul_one]
    · intro i _
      rw [eval_sub, eval_C, hTy, sub_self, eval_mul, Lagrange.eval_nodal_at_node (mem_univ i),
        mul_zero]
  have hT' : ∀ k, (derivative T).eval (y k) = 2 ^ n * ∏ j ∈ univ.erase k, (y k - y j) := by
    intro k
    have h := congrArg (fun P : ℝ[X] => (derivative P).eval (y k)) hfac
    simp only [derivative_sub, derivative_C, sub_zero, derivative_C_mul, eval_mul, eval_C] at h
    rw [h, Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ k), Lagrange.eval_nodal]
  have hchain : ∀ k, (derivative T).eval (y k) * Real.sin (θ k a)
      = -((n + 1) * Real.sin (2 * π * a)) := by
    intro k
    have h1 : HasDerivAt (fun x => T.eval (Real.cos x))
        ((derivative T).eval (y k) * -Real.sin (θ k a)) (θ k a) := by
      have h := (T.hasDerivAt (Real.cos (θ k a))).comp (θ k a) (Real.hasDerivAt_cos (θ k a))
      exact h
    have h2 : HasDerivAt (fun x => T.eval (Real.cos x))
        (-Real.sin (((n + 1 : ℕ) : ℝ) * θ k a) * ((n + 1 : ℕ) : ℝ)) (θ k a) := by
      have e : (fun x => T.eval (Real.cos x)) = fun x => Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
        funext x; rw [hT, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
      rw [e]
      have := ((hasDerivAt_id (θ k a)).const_mul (((n + 1 : ℕ) : ℝ))).cos
      simpa using this
    have h3 := h1.unique h2
    rw [hNθ, Real.sin_int_mul_two_pi_sub] at h3
    push_cast at h3
    linear_combination -h3
  have hT0 : ∀ k, (derivative T).eval (y k) ≠ 0 := by
    intro k h
    have := hchain k
    rw [h, zero_mul] at this
    exact neg_ne_zero.2 (mul_ne_zero hN.ne' hs2) this.symm
  obtain ⟨ξ, hξ, hdd⟩ := divided_difference (n := n) (fun k => fd r (k + 1))
    (fun k _ x hx => hasDerivAt_fd r (k + 1) hx.2) y hinj hmem
  -- the derivative of each term
  have hfS : ∀ᶠ x in 𝓝 a, S n q x = ∑ k, fd r 0 (Real.cos (θ k x)) := by
    refine Eventually.of_forall fun x => sum_congr rfl fun k _ => ?_
    have h1 : (1 - Real.cos (θ k x)) = 2 * sinVec n x k ^ 2 := by
      have e : θ k x = 2 * (π * ((k.val : ℝ) - x) / (n + 1)) := by rw [hθ]; ring
      rw [sinVec, sq_abs, e, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (π * ((k.val : ℝ) - x) / (n + 1))
      linear_combination -this
    have hsn := sinVec_nonneg (n := n) x k
    rw [fd, h1, prod_range_zero, pow_zero, mul_one, mul_one, Nat.cast_zero, sub_zero,
      Real.mul_rpow two_pos.le (sq_nonneg _), ← mul_assoc, ← Real.rpow_add two_pos,
      neg_add_cancel, Real.rpow_zero, one_mul, ← Real.rpow_natCast_mul hsn]
    congr 1; rw [hr]; push_cast; ring
  have hterm : ∀ k, HasDerivAt (fun x => fd r 0 (Real.cos (θ k x)))
      (-(2 * π * Real.sin (2 * π * a)) * (fd r 1 (y k) / (derivative T).eval (y k))) a := by
    intro k
    have h1 : HasDerivAt (θ k) (-(2 * π / (n + 1))) a := by
      have := (((hasDerivAt_id a).const_sub (k.val : ℝ)).const_mul (2 * π)).div_const
        ((n : ℝ) + 1)
      refine this.congr_deriv ?_
      ring
    have h2 := (hasDerivAt_fd r 0 (hmem k).2).comp a h1.cos
    refine h2.congr_deriv ?_
    have h3 := hchain k
    have hsin : Real.sin (θ k a) = -((n + 1) * Real.sin (2 * π * a)) / (derivative T).eval (y k) := by
      rw [eq_div_iff (hT0 k), mul_comm]; exact h3
    rw [zero_add, hsin]
    have := hT0 k
    field_simp
  have hderiv : HasDerivAt (S n q)
      (∑ k, -(2 * π * Real.sin (2 * π * a)) * (fd r 1 (y k) / (derivative T).eval (y k))) a := by
    have := HasDerivAt.fun_sum (u := univ) fun k _ => hterm k
    exact this.congr_of_eventuallyEq hfS
  have h1ξ : 0 < 1 - ξ := sub_pos.2 hξ.2
  refine ⟨2 * π * (2 : ℝ) ^ (-r) * (1 - ξ) ^ (r - ((n + 1 : ℕ) : ℝ)) / (2 ^ n * n.factorial),
    ?_, hderiv.congr_deriv ?_⟩
  · have := Real.rpow_pos_of_pos h1ξ (r - ((n + 1 : ℕ) : ℝ))
    have := Real.rpow_pos_of_pos two_pos (-r)
    have := Real.pi_pos
    have := n.factorial_pos
    positivity
  · have e : ∀ k, fd r 1 (y k) / (derivative T).eval (y k)
        = (fd r 1 (y k) / ∏ j ∈ univ.erase k, (y k - y j)) / 2 ^ n := by
      intro k
      rw [hT', div_div, mul_comm ((2 : ℝ) ^ n)]
    simp only [zero_add] at hdd
    rw [← mul_sum, sum_congr rfl fun k _ => e k, ← sum_div, hdd, sig, ← hr]
    unfold fd
    ring

lemma S_one (q : ℝ) : S n q 1 = S n q 0 := by
  have := S_periodic (n := n) q 0
  rwa [zero_add] at this

lemma S_fract (q a : ℝ) : S n q (Int.fract a) = S n q a := by
  have := (S_periodic (n := n) q).int_mul (⌊a⌋) (Int.fract a)
  rw [mul_one, Int.fract_add_floor] at this
  exact this.symm

lemma sin_two_pi_pos {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2) : 0 < Real.sin (2 * π * a) := by
  have := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

lemma sin_two_pi_neg {a : ℝ} (h0 : 1 / 2 < a) (h1 : a < 1) : Real.sin (2 * π * a) < 0 := by
  have := Real.pi_pos
  have h := sin_two_pi_pos (a := a - 1 / 2) (by linarith) (by linarith)
  rw [show 2 * π * (a - 1 / 2) = 2 * π * a - π by ring, Real.sin_sub_pi] at h
  linarith

/-- Monotonicity on both halves of the period, according to the sign of `σ`. -/
lemma S_mono {q : ℝ} (hq : 0 < q) :
    (0 < sig n q → StrictAntiOn (S n q) (Set.Icc 0 (1 / 2)) ∧
      StrictMonoOn (S n q) (Set.Icc (1 / 2) 1)) ∧
    (sig n q < 0 → StrictMonoOn (S n q) (Set.Icc 0 (1 / 2)) ∧
      StrictAntiOn (S n q) (Set.Icc (1 / 2) 1)) ∧
    (sig n q = 0 → ∀ a, S n q a = S n q 0) := by
  have hc := (continuous_S (n := n) hq)
  have d1 : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      ∃ c > 0, HasDerivAt (S n q) (-(c * Real.sin (2 * π * x) * sig n q)) x ∧
        0 < Real.sin (2 * π * x) := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨c, hc, hd⟩ := hasDerivAt_S (n := n) (q := q) hx.1 (by linarith [hx.2]) hx.2.ne
    exact ⟨c, hc, hd, sin_two_pi_pos hx.1 hx.2⟩
  have d2 : ∀ x ∈ interior (Set.Icc (1 / 2 : ℝ) 1),
      ∃ c > 0, HasDerivAt (S n q) (-(c * Real.sin (2 * π * x) * sig n q)) x ∧
        Real.sin (2 * π * x) < 0 := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨c, hc, hd⟩ := hasDerivAt_S (n := n) (q := q) (by linarith [hx.1]) hx.2 hx.1.ne'
    exact ⟨c, hc, hd, sin_two_pi_neg hx.1 hx.2⟩
  have pos_of : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), 0 < sig n q → deriv (S n q) x < 0 := by
    intro x hx hs
    obtain ⟨c, hc, hd, hsin⟩ := d1 x hx
    rw [hd.deriv]
    exact neg_neg_of_pos (mul_pos (mul_pos hc hsin) hs)
  refine ⟨fun hs => ⟨?_, ?_⟩, fun hs => ⟨?_, ?_⟩, fun hs => ?_⟩
  · exact strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun x hx => pos_of x hx hs
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x hx => ?_
    obtain ⟨c, hc, hd, hsin⟩ := d2 x hx
    rw [hd.deriv]
    exact neg_pos.2 (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hsin) hs)
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x hx => ?_
    obtain ⟨c, hc, hd, hsin⟩ := d1 x hx
    rw [hd.deriv]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (mul_pos hc hsin) hs)
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun x hx => ?_
    obtain ⟨c, hc, hd, hsin⟩ := d2 x hx
    rw [hd.deriv]
    exact neg_neg_of_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc hsin) hs)
  · have zero : ∀ x, x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)) ∨ x ∈ interior (Set.Icc (1 / 2 : ℝ) 1)
        → HasDerivAt (S n q) 0 x := by
      intro x hx
      rcases hx with hx | hx
      · obtain ⟨c, _, hd, _⟩ := d1 x hx
        rwa [hs, mul_zero, neg_zero] at hd
      · obtain ⟨c, _, hd, _⟩ := d2 x hx
        rwa [hs, mul_zero, neg_zero] at hd
    have const : ∀ u v : ℝ, (∀ x ∈ Set.Ioo u v, HasDerivAt (S n q) 0 x) →
        ∀ x ∈ Set.Icc u v, S n q x = S n q u := by
      intro u v h x hx
      have mono := monotoneOn_of_deriv_nonneg (convex_Icc u v) hc.continuousOn
        (fun y hy => by
          rw [interior_Icc] at hy
          exact (h y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          rw [(h y hy).deriv])
      have anti := antitoneOn_of_deriv_nonpos (convex_Icc u v) hc.continuousOn
        (fun y hy => by
          rw [interior_Icc] at hy
          exact (h y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          rw [(h y hy).deriv])
      have hu : u ∈ Set.Icc u v := ⟨le_rfl, hx.1.trans hx.2⟩
      exact le_antisymm (anti hu hx hx.1) (mono hu hx hx.1)
    have c1 := const 0 (1 / 2) fun x hx => zero x (Or.inl (by rwa [interior_Icc]))
    have c2 := const (1 / 2) 1 fun x hx => zero x (Or.inr (by rwa [interior_Icc]))
    intro a
    rw [← S_fract q a]
    have h0 := Int.fract_nonneg a
    have h1 := Int.fract_lt_one a
    rcases le_total (Int.fract a) (1 / 2) with h | h
    · exact c1 _ ⟨h0, h⟩
    · rw [c2 _ ⟨h, h1.le⟩]
      exact c1 _ ⟨by norm_num, le_rfl⟩

/-- **The comparison of Section 7**, case `σ > 0`: the maximum is attained exactly at the
samples. -/
theorem S_max_of_pos {q : ℝ} (hq : 0 < q) (hs : 0 < sig n q) (a : ℝ) :
    S n q a ≤ S n q 0 ∧ (S n q a = S n q 0 ↔ Int.fract a = 0) := by
  obtain ⟨h1, h2⟩ := (S_mono hq).1 hs
  rw [← S_fract q a]
  have h0 := Int.fract_nonneg a
  have h3 := Int.fract_lt_one a
  set b := Int.fract a
  have lt : b ≠ 0 → S n q b < S n q 0 := by
    intro hb
    have hb0 : 0 < b := lt_of_le_of_ne h0 (Ne.symm hb)
    rcases le_total b (1 / 2) with h | h
    · exact h1 ⟨le_rfl, by norm_num⟩ ⟨h0, h⟩ hb0
    · rw [← S_one]
      exact h2 ⟨h, h3.le⟩ ⟨by norm_num, le_rfl⟩ h3
  by_cases hb : b = 0
  · rw [hb]; simp
  · exact ⟨(lt hb).le, fun h => absurd h (lt hb).ne, fun h => absurd h hb⟩

/-- Case `σ < 0`: the maximum is attained exactly at the gap midpoints. -/
theorem S_max_of_neg {q : ℝ} (hq : 0 < q) (hs : sig n q < 0) (a : ℝ) :
    S n q a ≤ S n q (1 / 2) ∧ (S n q a = S n q (1 / 2) ↔ Int.fract a = 1 / 2) := by
  obtain ⟨h1, h2⟩ := (S_mono hq).2.1 hs
  rw [← S_fract q a]
  have h0 := Int.fract_nonneg a
  have h3 := Int.fract_lt_one a
  set b := Int.fract a
  have lt : b ≠ 1 / 2 → S n q b < S n q (1 / 2) := by
    intro hb
    rcases le_total b (1 / 2) with h | h
    · exact h1 ⟨h0, h⟩ ⟨by norm_num, le_rfl⟩ (lt_of_le_of_ne h hb)
    · exact h2 ⟨le_rfl, by norm_num⟩ ⟨h, h3.le⟩ (lt_of_le_of_ne h (Ne.symm hb))
  by_cases hb : b = 1 / 2
  · rw [hb]; simp
  · exact ⟨(lt hb).le, fun h => absurd h (lt hb).ne, fun h => absurd h hb⟩

/-- Case `σ = 0`: the sum is constant. -/
theorem S_const {q : ℝ} (hq : 0 < q) (hs : sig n q = 0) (a : ℝ) : S n q a = S n q 0 :=
  (S_mono hq).2.2 hs a

/-- For `q = 2 r` with an integer `1 ≤ r < N` the sum is `N (2r choose r) / 4 ^ r`. -/
theorem S_even {r : ℕ} (hr : 1 ≤ r) (hrn : r < n + 1) (a : ℝ) :
    S n (2 * r) a = (n + 1) * (2 * r).choose r / 4 ^ r := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hNc : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  set x : Fin (n + 1) → ℝ := fun k => π * ((k.val : ℝ) - a) / (n + 1) with hx
  set z : Fin (n + 1) → ℂ := fun k => exp (((2 * x k : ℝ)) * I) with hz
  have h1 : ∀ k, (4 : ℂ) ^ r * ((sinVec n a k ^ (2 * (r : ℝ)) : ℝ) : ℂ)
      = ∑ m ∈ range (2 * r + 1), (-1) ^ r * (-1) ^ m * (2 * r).choose m
          * (z k) ^ ((m : ℤ) - r) := by
    intro k
    have hz0 : z k ≠ 0 := exp_ne_zero _
    have e1 : sinVec n a k ^ (2 * (r : ℝ)) = (Real.sin (x k) ^ 2) ^ r := by
      rw [show (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, sinVec, sq_abs]
    have e2 : (4 : ℂ) * ((Real.sin (x k) ^ 2 : ℝ) : ℂ) = (-1) * (z k)⁻¹ * (1 - z k) ^ 2 := by
      have h := exp_sub_exp (2 * x k) 0
      rw [ofReal_zero, zero_mul, exp_zero, add_zero, sub_zero] at h
      rw [show 2 * x k / 2 = x k by ring] at h
      have hw : exp ((x k : ℂ) * I) ^ 2 = z k := by
        rw [hz, ← exp_nat_mul]; congr 1; push_cast; ring
      have : (1 - z k) ^ 2 = -4 * z k * ((Real.sin (x k) : ℝ) : ℂ) ^ 2 := by
        rw [show (1 - z k) = -(z k - 1) by ring, neg_sq, show z k - 1 = _ from h, ← hw]
        linear_combination (4 * exp ((x k : ℂ) * I) ^ 2 * ((Real.sin (x k) : ℝ) : ℂ) ^ 2) * I_sq
      rw [this, ofReal_pow]
      field_simp
    have e3 : (1 - z k) ^ (2 * r)
        = ∑ m ∈ range (2 * r + 1), (-z k) ^ m * (2 * r).choose m := by
      rw [show 1 - z k = -z k + 1 by ring, add_pow]
      simp
    rw [e1, ofReal_pow, ← mul_pow, e2, mul_pow, mul_pow, ← pow_mul, e3, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, neg_pow (z k), inv_pow]
    ring
  have h2 : ∀ m ∈ range (2 * r + 1), ∑ k, (z k) ^ ((m : ℤ) - r)
      = if m = r then ((n : ℂ) + 1) else 0 := by
    intro m hm
    rw [mem_range] at hm
    split_ifs with h
    · subst h; simp
    set d : ℤ := (m : ℤ) - r with hd
    have hd0 : d ≠ 0 := by omega
    set ζ : ℂ := exp ((d : ℂ) * (2 * π * I) / (n + 1)) with hζ
    have hζ1 : ζ ≠ 1 := by
      intro h'
      obtain ⟨j, hj⟩ := exp_eq_one_iff.1 h'
      have h3 : (d : ℂ) = j * (n + 1) := by
        have h2pi : (2 * (π : ℂ) * I) ≠ 0 := two_pi_I_ne_zero
        refine mul_right_cancel₀ h2pi ?_
        rw [div_eq_iff hNc] at hj
        linear_combination hj
      have h4 : d = j * (n + 1) := by exact_mod_cast h3
      have h5 : -((n : ℤ) + 1) < d ∧ d < (n : ℤ) + 1 := by omega
      rcases lt_trichotomy j 0 with h6 | h6 | h6
      · have : j * ((n : ℤ) + 1) ≤ -1 * ((n : ℤ) + 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · rw [h6, zero_mul] at h4; exact hd0 h4
      · have : 1 * ((n : ℤ) + 1) ≤ j * ((n : ℤ) + 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    have hζN : ζ ^ (n + 1) = 1 := by
      rw [hζ, ← exp_nat_mul]
      have : ((n + 1 : ℕ) : ℂ) * ((d : ℂ) * (2 * π * I) / (n + 1)) = d * (2 * π * I) := by
        push_cast; field_simp
      rw [this, exp_int_mul_two_pi_mul_I]
    have hzk : ∀ k : Fin (n + 1), (z k) ^ d
        = exp ((d : ℂ) * (((-(2 * π * a / (n + 1)) : ℝ)) * I)) * ζ ^ k.val := by
      intro k
      rw [hz, ← exp_int_mul, hζ, ← exp_nat_mul, ← exp_add, hx]
      congr 1; push_cast; field_simp; ring
    rw [sum_congr rfl fun k _ => hzk k, ← mul_sum, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k),
      geom_sum_eq hζ1, hζN, sub_self, zero_div, mul_zero]
  have h3 : (4 : ℂ) ^ r * ((S n (2 * r) a : ℝ) : ℂ) = (2 * r).choose r * (n + 1) := by
    unfold S
    rw [ofReal_sum, mul_sum, sum_congr rfl fun k _ => h1 k, sum_comm]
    rw [sum_congr rfl fun m hm => by rw [← mul_sum, h2 m hm, mul_ite, mul_zero]]
    rw [sum_ite_eq' (range (2 * r + 1)) r, ite_eq_left (mem_range.2 (by omega)), ← mul_pow]
    simp
  rw [eq_div_iff (by positivity), mul_comm, mul_comm ((n : ℝ) + 1)]
  exact_mod_cast h3

/-! ### The sharp values on the regular polygon -/

lemma dualH_regT_lp {p q : ℝ} (hpq : p.HolderConjugate q) (hn : n ≠ 0) (t0 a : ℝ) :
    dual (lpNorm n p hpq.lt.le) (H (regT n t0) (fun _ => 1) (t0 + 2 * π * a / (n + 1)))
      = (n + 1 : ℝ)⁻¹ * S n q a ^ (1 / q) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hΦ := lpNorm_isAbsNorm (n := n) p hpq.lt.le
  rw [show H (regT n t0) (fun _ => 1) (t0 + 2 * π * a / (n + 1))
    = fun j => (n + 1 : ℝ)⁻¹ * sinVec n a j from funext fun j => by
      rw [H_regT, one_mul], hΦ.dual_smul (inv_nonneg.2 hN.le),
    dual_lpNorm hpq (sinVec_nonneg a) (S_pos hn a)]
  rfl

lemma exists_isMax_S {q : ℝ} (hq : 0 < q) : ∃ a0, ∀ a, S n q a ≤ S n q a0 := by
  obtain ⟨a0, _, h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.2 zero_le_one) (continuous_S (n := n) hq).continuousOn
  refine ⟨a0, fun a => ?_⟩
  rw [← S_fract q a]
  exact h ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

lemma isGreatest_maxSin_lp {p q : ℝ} (hpq : p.HolderConjugate q) (hn : n ≠ 0) {a0 : ℝ}
    (h0 : ∀ a, S n q a ≤ S n q a0) :
    IsGreatest ((fun a => dual (lpNorm n p hpq.lt.le) (sinVec n a)) '' Set.Icc 0 1)
      (S n q a0 ^ (1 / q)) := by
  have e : ∀ a, dual (lpNorm n p hpq.lt.le) (sinVec n a) = S n q a ^ (1 / q) := fun a =>
    dual_lpNorm hpq (sinVec_nonneg a) (S_pos hn a)
  refine ⟨⟨Int.fract a0, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩, ?_⟩
  · simp only [e, S_fract]
  · rintro x ⟨a, _, rfl⟩
    simp only [e]
    exact Real.rpow_le_rpow (S_pos hn a).le (h0 a) (one_div_nonneg.2 hpq.symm.pos.le)

lemma isGreatest_maxSin_sup {a0 : ℝ} (h0 : ∀ a, S n 1 a ≤ S n 1 a0) :
    IsGreatest ((fun a => dual (supNorm n) (sinVec n a)) '' Set.Icc 0 1) (S n 1 a0) := by
  have e : ∀ a, dual (supNorm n) (sinVec n a) = S n 1 a := fun a => by
    rw [dual_supNorm (sinVec_nonneg a)]; simp only [S, Real.rpow_one]
  refine ⟨⟨Int.fract a0, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩, ?_⟩
  · simp only [e, S_fract]
  · rintro x ⟨a, _, rfl⟩
    simp only [e]
    exact h0 a

/-- The minimum on a regular polygon for a cyclically invariant absolute norm. -/
theorem regular_value {Φ : Seminorm ℝ (Fin (n + 1) → ℝ)} (hΦ : IsAbsNorm Φ) (hc : IsCyclic Φ)
    {M : ℝ} (hM : IsGreatest ((fun a => dual Φ (sinVec n a)) '' Set.Icc 0 1) M) (t0 : ℝ) :
    IsLeast {y | ∃ P, IsAdm n P ∧ Φ (samp (regT n t0) (fun _ => 1) P) = y} ((n + 1) / M) := by
  have hlam : ∀ _j : Fin (n + 1), (0 : ℝ) < 1 := fun _ => one_pos
  obtain ⟨θ, hθ⟩ := hΦ.exists_isMaxΦ (regT n t0) fun _ => 1
  have h := (theorem_three hΦ hlam (isSorted_regT t0) hθ).2.1
  rwa [regular_dual hΦ hc one_pos t0 hM hθ, one_mul, mul_inv, inv_inv, ← div_eq_mul_inv] at h

/-- **Formula (10)** for `1 < p < ∞`: the sharp `ℓ^p` value is `N / (max S_q) ^ (1/q)`. -/
theorem formula_ten {p q : ℝ} (hpq : p.HolderConjugate q) (hn : n ≠ 0) {a0 : ℝ}
    (h0 : ∀ a, S n q a ≤ S n q a0) (v : Fin (n + 1) → ℂ) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ x : ℝ, IsLeast {y | ∃ P, IsAdm n P ∧
        lpNorm n p hpq.lt.le (fun j => ‖P.eval (v j)‖) = y} x ∧
      x ≤ (n + 1) / S n q a0 ^ (1 / q) ∧
      (x = (n + 1) / S n q a0 ^ (1 / q) ↔ IsRegularDesign v) :=
  symmetric_norm_design (lpNorm_isAbsNorm p hpq.lt.le) (lpNorm_perm p hpq.lt.le) hn
    (isGreatest_maxSin_lp hpq hn h0) v hv

/-- **Formula (10)** for `p = ∞`, with `q = 1`. -/
theorem formula_ten_sup (hn : n ≠ 0) {a0 : ℝ} (h0 : ∀ a, S n 1 a ≤ S n 1 a0)
    (v : Fin (n + 1) → ℂ) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ x : ℝ, IsLeast {y | ∃ P, IsAdm n P ∧ supNorm n (fun j => ‖P.eval (v j)‖) = y} x ∧
      x ≤ (n + 1) / S n 1 a0 ∧ (x = (n + 1) / S n 1 a0 ↔ IsRegularDesign v) :=
  symmetric_norm_design supNorm_isAbsNorm supNorm_perm hn (isGreatest_maxSin_sup h0) v hv

/-- The sharp `ℓ^2` value is `√(2 N)`. -/
theorem sharp_l2 (hn : n ≠ 0) (t0 : ℝ) :
    IsLeast {y | ∃ P, IsAdm n P ∧
      lpNorm n 2 one_le_two (samp (regT n t0) (fun _ => 1) P) = y}
      (Real.sqrt (2 * (n + 1))) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have hS : ∀ a, S n 2 a = (n + 1) / 2 := by
    intro a
    have := S_even (n := n) (r := 1) le_rfl (by omega) a
    rw [Nat.cast_one, mul_one] at this
    rw [this]
    norm_num
    ring
  have h := regular_value (lpNorm_isAbsNorm (n := n) 2 one_le_two)
    (fun u => lpNorm_perm 2 one_le_two (Equiv.addRight 1) u)
    (isGreatest_maxSin_lp hpq hn (a0 := 0) fun a => by rw [hS, hS]) t0
  have e : ((n : ℝ) + 1) / S n 2 0 ^ (1 / 2 : ℝ) = Real.sqrt (2 * (n + 1)) := by
    rw [hS, ← Real.sqrt_eq_rpow, div_eq_iff (Real.sqrt_ne_zero'.2 (by positivity)),
      ← Real.sqrt_mul (by positivity),
      show 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) / 2) = ((n : ℝ) + 1) ^ 2 by ring,
      Real.sqrt_sq hN.le]
  rwa [e] at h

/-! ### The `ℓ^2` and `ℓ^1` minimizers -/

/-- Discrete Parseval identity on a regular polygon. -/
lemma parseval {P : ℂ[X]} (hP : P.natDegree ≤ n) (t0 : ℝ) :
    ∑ j, ‖P.eval (w (regT n t0) j)‖ ^ 2 = (n + 1) * ∑ k ∈ range (n + 1), ‖P.coeff k‖ ^ 2 := by
  set t := regT n t0
  have ht : IsSorted t := isSorted_regT t0
  have hconj : ∀ j, (starRingEnd ℂ) (w t j) = (w t j)⁻¹ := by
    intro j
    rw [w, ← exp_conj, ← exp_neg, map_mul, conj_ofReal, conj_I, mul_neg]
  have horth : ∀ k ∈ range (n + 1), ∀ l ∈ range (n + 1),
      ∑ j, w t j ^ k * (w t j)⁻¹ ^ l = if k = l then ((n : ℂ) + 1) else 0 := by
    intro k hk l hl
    rw [mem_range] at hk hl
    have hw0 : ∀ j, w t j ≠ 0 := fun j => exp_ne_zero _
    split_ifs with h
    · subst h
      rw [sum_congr rfl fun j _ => by rw [← mul_pow, mul_inv_cancel₀ (hw0 j), one_pow]]
      simp
    have hstep : ∀ j : Fin (n + 1), w t j = w t 0 * (w t 1) ^ j.val * (w t 0)⁻¹ ^ j.val := by
      intro j
      rw [w, w, w, inv_pow, ← exp_nat_mul, ← exp_nat_mul, ← exp_neg, ← exp_add, ← exp_add]
      congr 1
      have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      have : t j = t 0 + j.val * t 1 - j.val * t 0 := by
        unfold t regT
        rw [h1, Fin.val_zero]
        push_cast; ring
      rw [this]; push_cast; ring
    set ρ : ℂ := w t 1 * (w t 0)⁻¹ with hρ
    set d : ℤ := (k : ℤ) - l with hd
    have hterm : ∀ j : Fin (n + 1), w t j ^ k * (w t j)⁻¹ ^ l
        = w t 0 ^ d * (ρ ^ d) ^ j.val := by
      intro j
      rw [inv_pow, ← div_eq_mul_inv, ← zpow_natCast (w t j) k, ← zpow_natCast (w t j) l,
        ← zpow_sub₀ (hw0 j), ← hd, hstep j, mul_assoc, ← mul_pow, ← hρ, mul_zpow,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm d]
    have hn0 : n ≠ 0 := by omega
    have hρv : ρ = exp (2 * π * I / (n + 1)) := by
      rw [hρ, w, w, ← exp_neg, ← exp_add]
      congr 1
      have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      have : t 1 = t 0 + 2 * π / (n + 1) := by
        unfold t regT
        rw [h1, Fin.val_zero]
        push_cast; ring
      rw [this]; push_cast; ring
    have hprim : IsPrimitiveRoot ρ (n + 1) := by
      rw [hρv]
      have := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
      rwa [Nat.cast_add_one] at this
    have h1 : ρ ^ d ≠ 1 := by
      intro h'
      have h2 := (hprim.zpow_eq_one_iff_dvd d).1 h'
      have h3 : d = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by push_cast; rw [abs_lt]; omega)
      omega
    have h2 : (ρ ^ d) ^ (n + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hprim.pow_eq_one,
        one_zpow]
    rw [sum_congr rfl fun j _ => hterm j, ← mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => (ρ ^ d) ^ j), geom_sum_eq h1, h2, sub_self, zero_div,
      mul_zero]
  have heval : ∀ j, P.eval (w t j) = ∑ k ∈ range (n + 1), P.coeff k * w t j ^ k := fun j =>
    eval_eq_sum_range' (Nat.lt_succ_of_le hP) _
  have key : ∑ j, P.eval (w t j) * (starRingEnd ℂ) (P.eval (w t j))
      = (n + 1) * ∑ k ∈ range (n + 1), P.coeff k * (starRingEnd ℂ) (P.coeff k) := by
    have e : ∀ j, P.eval (w t j) * (starRingEnd ℂ) (P.eval (w t j))
        = ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
          (P.coeff k * (starRingEnd ℂ) (P.coeff l)) * (w t j ^ k * (w t j)⁻¹ ^ l) := by
      intro j
      rw [heval, map_sum, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [map_mul, map_pow, hconj]; ring
    rw [sum_congr rfl fun j _ => e j, sum_comm, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_comm, sum_congr rfl fun l hl => by rw [← mul_sum, horth k hk l hl, mul_ite, mul_zero]]
    rw [sum_ite_eq, ite_eq_left hk, mul_comm]
  simp only [Complex.mul_conj'] at key
  exact_mod_cast key

/-- The `ℓ^2` minimizers on a regular polygon are exactly `z ^ n + c` with `‖c‖ = 1`. -/
theorem l2_minimizers (hn : n ≠ 0) (t0 : ℝ) (P : ℂ[X]) :
    (IsAdm n P ∧ lpNorm n 2 one_le_two (samp (regT n t0) (fun _ => 1) P)
        = Real.sqrt (2 * (n + 1))) ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ P = X ^ n + C c := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hval : ∀ P : ℂ[X], P.natDegree ≤ n →
      lpNorm n 2 one_le_two (samp (regT n t0) (fun _ => 1) P)
        = Real.sqrt ((n + 1) * ∑ k ∈ range (n + 1), ‖P.coeff k‖ ^ 2) := by
    intro P hP
    rw [lpNorm_apply, ← Real.sqrt_eq_rpow, ← parseval hP t0]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Real.rpow_two, sq_abs, samp, one_mul]
  have split : ∀ f : ℕ → ℝ, ∑ k ∈ range (n + 1), f k
      = f 0 + f n + ∑ k ∈ Ioo 0 n, f k := by
    intro f
    have : range (n + 1) = insert 0 (insert n (Ioo 0 n)) := by
      ext k; simp only [mem_range, mem_insert, mem_Ioo]; omega
    rw [this, sum_insert (by simp; omega), sum_insert (by simp), add_assoc]
  have two : ∀ {c : ℂ}, ‖c‖ = 1 → (X ^ n + C c).natDegree ≤ n ∧
      ∑ k ∈ range (n + 1), ‖(X ^ n + C c).coeff k‖ ^ 2 = 2 := by
    intro c hc
    refine ⟨natDegree_X_pow_add_C.le, ?_⟩
    have h1 : ∑ k ∈ Ioo 0 n, ‖(X ^ n + C c).coeff k‖ ^ 2 = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [mem_Ioo] at hk
      rw [coeff_add, coeff_X_pow, ite_eq_right hk.2.ne, coeff_C, ite_eq_right hk.1.ne', add_zero, norm_zero,
        zero_pow two_ne_zero]
    rw [split, h1, add_zero, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_C, coeff_C,
      ite_eq_right hnpos.ne, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hn, zero_add, add_zero, hc, norm_one]
    norm_num
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    set P := ∏ i, (X - C (z i)) with hP
    have hPm : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hPd : P.natDegree = n := by
      rw [hP, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
    have hcn : P.coeff n = 1 := by
      have := hPm.coeff_natDegree; rwa [hPd] at this
    have hc0 : ‖P.coeff 0‖ = 1 := by
      rw [coeff_zero_eq_eval_zero, hP, eval_prod, norm_prod]
      exact prod_eq_one fun i _ => by rw [eval_sub, eval_X, eval_C, zero_sub, norm_neg, hz]
    rw [hval P hPd.le, Real.sqrt_inj (by positivity) (by positivity), split, hc0, hcn,
      norm_one] at h
    have h0 : ∑ k ∈ Ioo 0 n, ‖P.coeff k‖ ^ 2 = 0 := by
      have := mul_left_cancel₀ hN.ne' (h.trans (mul_comm _ _))
      linear_combination this
    rw [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h0
    refine ⟨P.coeff 0, hc0, ?_⟩
    ext k
    rw [coeff_add, coeff_X_pow, coeff_C]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ite_eq_right hnpos.ne, ite_eq_left rfl, zero_add]
    rw [ite_eq_right hk.ne', add_zero]
    rcases lt_trichotomy k n with h' | rfl | h'
    · rw [ite_eq_right h'.ne]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h0 k (mem_Ioo.2 ⟨hk, h'⟩)))
    · rw [ite_eq_left rfl, hcn]
    · rw [ite_eq_right h'.ne', coeff_eq_zero_of_natDegree_lt (hPd ▸ h')]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨?_, by rw [hval _ (two hc).1, (two hc).2, mul_comm]⟩
    set α : ℂ := exp ((arg (-c) / n : ℝ) * I) with hα
    have hαn : α ^ n = -c := by
      rw [hα, ← exp_nat_mul]
      have : ((n : ℕ) : ℂ) * (((arg (-c) / n : ℝ) : ℂ) * I) = (arg (-c) : ℝ) * I := by
        have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
        push_cast; field_simp
      rw [this]
      have := norm_mul_exp_arg_mul_I (-c)
      rwa [norm_neg, hc, ofReal_one, one_mul] at this
    have hζ := Complex.isPrimitiveRoot_exp n hn
    refine ⟨fun i => exp (2 * π * I / n) ^ i.val * α, fun i => ?_, ?_⟩
    · have h1 : ‖exp (2 * π * I / n)‖ = 1 := hζ.norm'_eq_one hn
      rw [norm_mul, norm_pow, h1, one_pow, one_mul, hα, norm_exp_ofReal_mul_I]
    · have := X_pow_sub_C_eq_prod hζ hnpos hαn
      rw [C_neg, sub_neg_eq_add] at this
      rw [this, Fin.prod_univ_eq_prod_range (fun i => X - C (exp (2 * π * I / n) ^ i * α))]

/-- The `ℓ^1` minimum on a regular polygon is `N`, and the minimizers are the polynomials
`W(z) / (z - w_j)`. -/
theorem l1_minimizers (t0 : ℝ) :
    IsLeast {y | ∃ P, IsAdm n P ∧ ∑ j, ‖P.eval (w (regT n t0) j)‖ = y} (n + 1) ∧
    ∀ P, (IsAdm n P ∧ ∑ j, ‖P.eval (w (regT n t0) j)‖ = n + 1) ↔
      ∃ j : Fin (n + 1), P = ∏ i : Fin n, (X - C (w (regT n t0) (j.succAbove i))) := by
  set t := regT n t0 with htdef
  have ht : IsSorted t := isSorted_regT t0
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hadm : ∀ j : Fin (n + 1), IsAdm n (∏ i : Fin n, (X - C (w t (j.succAbove i)))) :=
    fun j => ⟨_, fun i => norm_w _ _, rfl⟩
  have hval : ∀ j : Fin (n + 1),
      ∑ k, ‖(∏ i : Fin n, (X - C (w t (j.succAbove i)))).eval (w t k)‖ = n + 1 := by
    intro j
    rw [sum_eq_single j]
    · have e : ∏ i : Fin n, ‖w t j - w t (j.succAbove i)‖ = absW t j := by
        have : univ.erase j = univ.image j.succAbove := by
          rw [Fin.image_succAbove_univ, compl_singleton]
        unfold absW
        rw [this, prod_image fun a _ b _ h => Fin.succAbove_right_injective h]
      rw [eval_prod, norm_prod]
      simp only [eval_sub, eval_X, eval_C]
      rw [e, htdef, absW_regT]
    · intro k _ hk
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hk
      rw [eval_prod, prod_eq_zero (mem_univ i) (by rw [eval_sub, eval_X, eval_C, hi, sub_self]),
        norm_zero]
    · simp
  have hlow : ∀ P, IsAdm n P → (n + 1 : ℝ) ≤ ∑ j, ‖P.eval (w t j)‖ ∧
      ((∑ j, ‖P.eval (w t j)‖ = n + 1) → ∃ j, ∀ k ≠ j, P.eval (w t k) = 0) := by
    intro P hP
    obtain ⟨b, hb, hab, _⟩ := admissible_data ht hP
    set s := arg (V t b) with hs
    have h1 : ∑ j, (-1) ^ (n - j.val) * b j / absW t j * Real.cos (s - t j / 2) = 1 := by
      rw [← re_V, hs, re_arg, hb]
    have hle : ∀ j, (-1) ^ (n - j.val) * b j / absW t j * Real.cos (s - t j / 2)
        ≤ |b j| / (n + 1) * |Real.cos (s - t j / 2)| := by
      intro j
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_div, abs_mul, abs_neg_one_pow, one_mul, htdef, absW_regT, abs_of_pos hN]
    have hle2 : ∀ j, |b j| / (n + 1) * |Real.cos (s - t j / 2)| ≤ |b j| / (n + 1) := fun j =>
      mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hN.le) (Real.abs_cos_le_one _)
    have hsum : ∑ j, ‖P.eval (w t j)‖ = ∑ j, |b j| := sum_congr rfl fun j _ => (hab j).symm
    have h2 : 1 ≤ ∑ j, |b j| / (n + 1) :=
      h1.symm.le.trans (sum_le_sum fun j _ => (hle j).trans (hle2 j))
    refine ⟨?_, fun h => ?_⟩
    · rw [hsum]
      rwa [← sum_div, one_le_div hN] at h2
    have h3 : ∑ j, |b j| / (n + 1) = 1 := by
      rw [← sum_div, ← hsum, h, div_self hN.ne']
    have heq := (sum_eq_sum_iff_of_le fun j _ => (hle j).trans (hle2 j)).1 (h1.trans h3.symm)
    have hcos : ∀ j, b j ≠ 0 → Real.sin (s - t j / 2) = 0 := by
      intro j hj
      have h4 : |b j| / (n + 1) * |Real.cos (s - t j / 2)| = |b j| / (n + 1) :=
        le_antisymm (hle2 j) ((heq j (mem_univ _)).symm.le.trans (hle j))
      have h5 : |Real.cos (s - t j / 2)| = 1 :=
        mul_left_cancel₀ (div_ne_zero (abs_ne_zero.2 hj) hN.ne') (h4.trans (mul_one _).symm)
      have h6 := Real.sin_sq_add_cos_sq (s - t j / 2)
      rw [← sq_abs (Real.cos _), h5] at h6
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have huniq : ∀ j k, b j ≠ 0 → b k ≠ 0 → j = k := by
      intro j k hj hk
      have h4 := hcos j hj
      have h5 := hcos k hk
      have h6 : Real.sin ((t j - t k) / 2) = 0 := by
        rw [show (t j - t k) / 2 = (s - t k / 2) - (s - t j / 2) by ring, Real.sin_sub, h4, h5]
        ring
      by_contra hne
      exact sin_half_ne ht hne h6
    have hex : ∃ j, b j ≠ 0 := by
      by_contra h'
      push Not at h'
      simp only [h', mul_zero, zero_div, zero_mul, sum_const_zero] at h1
      exact zero_ne_one h1
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, fun k hk => ?_⟩
    have : b k = 0 := by
      by_contra h'
      exact hk (huniq k j h' hj)
    have := hab k
    rw [‹b k = 0›, abs_zero] at this
    exact norm_eq_zero.1 this.symm
  refine ⟨⟨⟨_, hadm 0, hval 0⟩, ?_⟩, fun P => ⟨?_, ?_⟩⟩
  · rintro y ⟨P, hP, rfl⟩
    exact (hlow P hP).1
  · rintro ⟨hP, h⟩
    obtain ⟨j, hj⟩ := (hlow P hP).2 h
    refine ⟨j, ?_⟩
    obtain ⟨z, _, hPz⟩ := hP
    have hPm : P.Monic := hPz ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hPd : P.natDegree = n := by
      rw [hPz, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
    have hcn : P.coeff n = 1 := by
      have := hPm.coeff_natDegree; rwa [hPd] at this
    have hdeg : P.degree < ((n + 1 : ℕ)) :=
      degree_le_natDegree.trans_lt (by rw [hPd]; exact_mod_cast n.lt_succ_self)
    have := prod_X_sub_eq_of_roots hdeg (by rw [hcn]; exact one_ne_zero)
      (fun i => w t (j.succAbove i))
      (fun a b h => j.succAbove_right_injective (w_injective ht h))
      (fun i => hj _ (Fin.succAbove_ne _ _))
    rwa [hcn, inv_one, C_1, one_mul] at this
  · rintro ⟨j, rfl⟩
    exact ⟨hadm j, hval j⟩

/-! ### Recovering every minimizer for `1 < p < ∞` -/

/-- `sgn(x) |x| ^ (q - 1)`. -/
noncomputable def sp (q x : ℝ) : ℝ := sg x * |x| ^ (q - 1)

lemma sp_neg {q : ℝ} (hq : 1 < q) (x : ℝ) : sp q (-x) = -sp q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [sp, Real.zero_rpow (sub_pos.2 hq).ne']
  · rw [sp, sp, sg_neg hx, abs_neg, neg_mul]

lemma sp_neg_one_pow {q : ℝ} (hq : 1 < q) (m : ℕ) (x : ℝ) :
    sp q ((-1) ^ m * x) = (-1) ^ m * sp q x := by
  rcases neg_one_pow_eq_or ℝ m with h | h
  · rw [h, one_mul, one_mul]
  · rw [h, neg_one_mul, neg_one_mul, sp_neg hq]

lemma continuous_sp {q : ℝ} (hq : 1 < q) : Continuous (sp q) := by
  have hq' : 0 < q - 1 := sub_pos.2 hq
  have : sp q = fun x => if 0 ≤ x then |x| ^ (q - 1) else -(|x| ^ (q - 1)) := by
    funext x; unfold sp sg; split_ifs <;> ring
  rw [this]
  have hc : Continuous fun x : ℝ => |x| ^ (q - 1) :=
    continuous_abs.rpow_const fun _ => Or.inr hq'.le
  refine Continuous.if_le hc hc.neg continuous_const continuous_id fun x hx => ?_
  rw [← hx, abs_zero, Real.zero_rpow hq'.ne', neg_zero]

/-- The data `b_j = sgn(D_j) |D_j| ^ (q - 1)`, `D_j = (-1)^{N-j} cos (s - t_j / 2)`. -/
noncomputable def bP (q : ℝ) (t : Fin (n + 1) → ℝ) (θ : ℝ) (j : Fin (n + 1)) : ℝ :=
  sp q ((-1) ^ (n - j.val) * Real.cos ((θ + π) / 2 - t j / 2))

/-- The polynomial `Q_b / L(b)` of the angle `θ`. -/
noncomputable def Pθ (q : ℝ) (t : Fin (n + 1) → ℝ) (θ : ℝ) : ℂ[X] := normQ t (bP q t θ)

lemma bP_two_pi {q : ℝ} (hq : 1 < q) (t : Fin (n + 1) → ℝ) (θ : ℝ) :
    bP q t (θ + 2 * π) = fun j => (-1) * bP q t θ j := by
  funext j
  unfold bP
  rw [show (θ + 2 * π + π) / 2 - t j / 2 = (θ + π) / 2 - t j / 2 + π by ring, Real.cos_add_pi,
    mul_neg, sp_neg hq, neg_one_mul]

lemma Pθ_periodic {q : ℝ} (hq : 1 < q) (t : Fin (n + 1) → ℝ) :
    Function.Periodic (Pθ q t) (2 * π) := by
  intro θ
  unfold Pθ
  rw [bP_two_pi hq]
  exact eq_Pmin_of_le.normQ_smul _ (by norm_num)

section Recover

variable {p q : ℝ} (hpq : p.HolderConjugate q) (hn : n ≠ 0) (t0 : ℝ)
include hpq hn

omit hpq in
lemma sum_H_pos (θ : ℝ) : 0 < ∑ k, H (regT n t0) (fun _ => 1) θ k ^ q := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  set a := (θ - t0) * (n + 1) / (2 * π) with ha
  have hθ : θ = t0 + 2 * π * a / (n + 1) := by
    have := Real.pi_ne_zero
    rw [ha]; field_simp; ring
  have : ∀ k, H (regT n t0) (fun _ => 1) θ k ^ q = ((n : ℝ) + 1)⁻¹ ^ q * sinVec n a k ^ q := by
    intro k
    rw [hθ, H_regT, one_mul, Real.mul_rpow (inv_nonneg.2 hN.le) (sinVec_nonneg _ _)]
  rw [sum_congr rfl fun k _ => this k, ← mul_sum]
  exact mul_pos (Real.rpow_pos_of_pos (inv_pos.2 hN) _) (S_pos hn a)

/-- The extremal pair of a maximizing angle gives the polynomial `Pθ`. -/
lemma extremal_lp {θ : ℝ}
    (hθ : IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ) :
    let v := lpMax p q (H (regT n t0) (fun _ => 1) θ)
    IsExtremal (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ v ∧
      PΦ (regT n t0) (fun _ => 1) θ v = Pθ q (regT n t0) θ ∧
      ∃ κ > 0, ∀ j, alt (regT n t0) ((θ + π) / 2) (fun k => v k / 1) j
        = κ * bP q (regT n t0) θ j := by
  intro v
  set t := regT n t0 with htdef
  have ht : IsSorted t := isSorted_regT t0
  have hlam : ∀ _j : Fin (n + 1), (0 : ℝ) < 1 := fun _ => one_pos
  have hy := H_nonneg hlam ht θ
  have hpos := sum_H_pos (q := q) hn t0 θ
  rw [← htdef] at hpos
  have hspec := lpMax_spec hpq hy hpos
  have hext : IsExtremal (lpNorm n p hpq.lt.le) t (fun _ => 1) θ v :=
    ⟨hθ, hspec.1, hspec.2.1.le, hspec.2.2.trans (dual_lpNorm hpq hy hpos).symm⟩
  have hN : (0 : ℝ) < n + 1 := by positivity
  set D := (∑ k, H t (fun _ => 1) θ k ^ q) ^ (1 / p) with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hpos _
  set κ := ((n : ℝ) + 1)⁻¹ ^ (q - 1) / D with hκ
  have hκ0 : 0 < κ := div_pos (Real.rpow_pos_of_pos (inv_pos.2 hN) _) hD0
  have halt : ∀ j, alt t ((θ + π) / 2) (fun k => v k / 1) j = κ * bP q t θ j := by
    intro j
    have hH : H t (fun _ => 1) θ j = |Real.cos ((θ + π) / 2 - t j / 2)| * ((n : ℝ) + 1)⁻¹ := by
      rw [H_eq', one_mul, htdef, absW_regT, div_eq_mul_inv]
    have hv : v j = |Real.cos ((θ + π) / 2 - t j / 2)| ^ (q - 1)
        * ((n : ℝ) + 1)⁻¹ ^ (q - 1) / D := by
      change H t (fun _ => 1) θ j ^ (q - 1) / D = _
      rw [hH, Real.mul_rpow (abs_nonneg _) (inv_nonneg.2 hN.le)]
    rw [alt, div_one, hv, bP, sp_neg_one_pow hpq.symm.lt, sp, hκ]
    ring
  refine ⟨hext, ?_, κ, hκ0, halt⟩
  unfold PΦ Pθ
  rw [show (alt t ((θ + π) / 2) fun k => v k / 1) = fun j => κ * bP q t θ j from funext halt]
  exact eq_Pmin_of_le.normQ_smul _ hκ0.ne'

/-- **Every minimizer for `1 < p < ∞`** on a regular polygon is `Pθ` for a maximizing angle,
and every maximizing angle gives a minimizer. -/
theorem lp_minimizers {θ0 : ℝ}
    (h0 : IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ0) (P : ℂ[X]) :
    (IsAdm n P ∧ lpNorm n p hpq.lt.le (samp (regT n t0) (fun _ => 1) P)
      = (dual (lpNorm n p hpq.lt.le) (H (regT n t0) (fun _ => 1) θ0))⁻¹) ↔
    ∃ θ, IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ
      ∧ P = Pθ q (regT n t0) θ := by
  set t := regT n t0 with htdef
  have ht : IsSorted t := isSorted_regT t0
  have hlam : ∀ _j : Fin (n + 1), (0 : ℝ) < 1 := fun _ => one_pos
  have hΦ := lpNorm_isAbsNorm (n := n) p hpq.lt.le
  rw [(theorem_three hΦ hlam ht h0).2.2 P]
  constructor
  · rintro ⟨θ, v, h, rfl⟩
    have hy := H_nonneg hlam ht θ
    have hpos := sum_H_pos (q := q) hn t0 θ
    rw [← htdef] at hpos
    have hv := eq_lpMax hpq hy hpos h.le_one h.pair
    refine ⟨θ, h.max, ?_⟩
    rw [hv]
    exact (extremal_lp hpq hn t0 h.max).2.1
  · rintro ⟨θ, hθ, rfl⟩
    have := extremal_lp hpq hn t0 hθ
    exact ⟨θ, _, this.1, this.2.1.symm⟩

/-- Two maximizing angles give the same polynomial only if they agree modulo `2 π`. -/
theorem Pθ_injective {θ θ' : ℝ}
    (hθ : IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ)
    (hθ' : IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ')
    (h : Pθ q (regT n t0) θ = Pθ q (regT n t0) θ') : ∃ m : ℤ, θ' - θ = m * (2 * π) := by
  set t := regT n t0 with htdef
  have ht : IsSorted t := isSorted_regT t0
  have hlam : ∀ _j : Fin (n + 1), (0 : ℝ) < 1 := fun _ => one_pos
  have hΦ := lpNorm_isAbsNorm (n := n) p hpq.lt.le
  have key : ∀ θ, IsMaxΦ (lpNorm n p hpq.lt.le) t (fun _ => 1) θ →
      ∃ ρ : ℝ, 0 < ρ ∧ V t (bP q t θ) = (ρ : ℂ) * exp (((θ + π) / 2 : ℝ) * I) := by
    intro θ hθ
    obtain ⟨hext, _, κ, hκ, halt⟩ := extremal_lp hpq hn t0 hθ
    have h1 := V_extremal hΦ hlam ht hext
    rw [← htdef] at h1 halt
    have h2 : V t (alt t ((θ + π) / 2) fun k => lpMax p q (H t (fun _ => 1) θ) k / 1)
        = (κ : ℂ) * V t (bP q t θ) := by
      rw [V, V, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [halt j]; push_cast; ring
    have hR := dualH_pos hΦ hlam ht hθ
    refine ⟨dual (lpNorm n p hpq.lt.le) (H t (fun _ => 1) θ) / κ, div_pos hR hκ, ?_⟩
    have hκc : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
    refine mul_left_cancel₀ hκc ?_
    rw [← h2, h1, ← mul_assoc, ← ofReal_mul, mul_div_cancel₀ _ hκ.ne']
  obtain ⟨ρ, hρ, hV⟩ := key θ hθ
  obtain ⟨ρ', hρ', hV'⟩ := key θ' hθ'
  have hL : ∀ {θ ρ : ℝ}, 0 < ρ → V t (bP q t θ) = (ρ : ℂ) * exp (((θ + π) / 2 : ℝ) * I) →
      L t (bP q t θ) ≠ 0 := by
    intro θ ρ hρ hV
    rw [L_eq ht, hV]
    refine mul_ne_zero ?_ (mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (exp_ne_zero _))
    exact norm_pos_iff.1 (norm_phase t ▸ one_pos)
  have hl := hL hρ hV
  have hl' := hL hρ' hV'
  have hdata : ∀ j, (bP q t θ' j : ℂ) = L t (bP q t θ') / L t (bP q t θ) * bP q t θ j := by
    intro j
    have h1 := congrArg (fun P : ℂ[X] => P.eval (w t j)) h
    simp only [Pθ, normQ, eval_mul, eval_C, eval_Q_node ht] at h1
    have he := exp_ne_zero (((n : ℝ) * t j / 2 : ℝ) * I)
    field_simp at h1 ⊢
    linear_combination -h1
  have hex : ∃ j, bP q t θ j ≠ 0 := by
    by_contra h'
    push Not at h'
    apply hl
    rw [L_eq ht, V, sum_eq_zero (fun j _ => by rw [h']; simp), mul_zero]
  obtain ⟨j0, hj0⟩ := hex
  set κ : ℝ := bP q t θ' j0 / bP q t θ j0 with hκ
  have hratio : L t (bP q t θ') / L t (bP q t θ) = (κ : ℂ) := by
    rw [hκ, ofReal_div, eq_div_iff (ofReal_ne_zero.2 hj0), ← hdata]
  have hVV : V t (bP q t θ') = (κ : ℂ) * V t (bP q t θ) := by
    rw [V, V, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : bP q t θ' j = κ * bP q t θ j := by
      have := hdata j
      rw [hratio] at this
      exact_mod_cast this
    rw [this]; push_cast; ring
  rw [hV, hV'] at hVV
  have hsin : Real.sin ((θ' + π) / 2 - (θ + π) / 2) = 0 := by
    have h1 : (ρ' : ℂ) * exp ((((θ' + π) / 2 - (θ + π) / 2 : ℝ)) * I) = ((κ * ρ : ℝ) : ℂ) := by
      rw [ofReal_sub, sub_mul, exp_sub, ← mul_div_assoc, hVV, div_eq_iff (exp_ne_zero _),
        ofReal_mul]
      ring
    have h2 := congrArg Complex.im h1
    rw [im_ofReal_mul, exp_ofReal_mul_I_im, ofReal_im] at h2
    exact (mul_eq_zero.1 h2).resolve_left hρ'.ne'
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hsin
  exact ⟨m, by linear_combination (-2) * hm⟩

/-- Maximizing angles are the maximizers of `S_q`. -/
lemma isMax_iff (θ : ℝ) :
    IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ ↔
      ∀ a, S n q a ≤ S n q ((θ - t0) * (n + 1) / (2 * π)) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hq := hpq.symm.pos
  have hθ : ∀ θ : ℝ, θ = t0 + 2 * π * ((θ - t0) * (n + 1) / (2 * π)) / (n + 1) := by
    intro θ
    have := Real.pi_ne_zero
    field_simp; ring
  have hval : ∀ θ : ℝ, dual (lpNorm n p hpq.lt.le) (H (regT n t0) (fun _ => 1) θ)
      = (n + 1 : ℝ)⁻¹ * S n q ((θ - t0) * (n + 1) / (2 * π)) ^ (1 / q) := by
    intro θ
    conv_lhs => rw [hθ θ]
    exact dualH_regT_lp hpq hn t0 _
  have hmono : ∀ a b : ℝ, (n + 1 : ℝ)⁻¹ * S n q a ^ (1 / q) ≤ (n + 1 : ℝ)⁻¹ * S n q b ^ (1 / q)
      ↔ S n q a ≤ S n q b := by
    intro a b
    rw [mul_le_mul_iff_right₀ (inv_pos.2 hN),
      Real.rpow_le_rpow_iff (S_pos hn a).le (S_pos hn b).le (one_div_pos.2 hq)]
  constructor
  · intro h a
    have := h (t0 + 2 * π * a / (n + 1))
    rw [hval, hval] at this
    have e : (t0 + 2 * π * a / (n + 1) - t0) * (n + 1) / (2 * π) = a := by
      have := Real.pi_ne_zero
      field_simp; ring
    rw [e, hmono] at this
    exact this
  · intro h θ'
    rw [hval, hval, hmono]
    exact h _

/-- If `σ ≠ 0` there are exactly `N` minimizers. -/
theorem lp_minimizers_card (hs : sig n q ≠ 0) :
    ∃ P : Fin (n + 1) → ℂ[X], Function.Injective P ∧
      ∀ Q, (∃ θ, IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ
        ∧ Q = Pθ q (regT n t0) θ) ↔ ∃ l, Q = P l := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hq := hpq.symm.pos
  obtain ⟨c, hc0, hc1, hmax⟩ : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ b : ℝ, (∀ a, S n q a ≤ S n q b) ↔ Int.fract b = c := by
    have mk : ∀ c : ℝ, (∀ a, S n q a ≤ S n q c ∧ (S n q a = S n q c ↔ Int.fract a = c)) →
        ∀ b : ℝ, (∀ a, S n q a ≤ S n q b) ↔ Int.fract b = c := by
      intro c h b
      constructor
      · intro hb
        exact (h b).2.1 (le_antisymm (h b).1 (hb c))
      · intro hb a
        rw [(h b).2.2 hb]; exact (h a).1
    rcases lt_or_gt_of_ne hs with h | h
    · exact ⟨1 / 2, by norm_num, by norm_num, mk _ (S_max_of_neg hq h)⟩
    · exact ⟨0, le_rfl, one_pos, mk _ (S_max_of_pos hq h)⟩
  set θ : Fin (n + 1) → ℝ := fun l => t0 + 2 * π * (l.val + c) / (n + 1) with hθ
  have hpi := Real.pi_ne_zero
  have ha : ∀ l, (θ l - t0) * (n + 1) / (2 * π) = l.val + c := by
    intro l; rw [hθ]; field_simp; ring
  have hθmax : ∀ l, IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) (θ l) := by
    intro l
    rw [isMax_iff hpq hn t0, ha, hmax, Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hc0, hc1⟩]
  refine ⟨fun l => Pθ q (regT n t0) (θ l), fun a b hab => ?_, fun Q => ⟨?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := Pθ_injective hpq hn t0 (hθmax a) (hθmax b) hab
    have h1 : (b.val : ℝ) - a.val = m * (n + 1) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have e : (θ b - θ a) * (n + 1) = 2 * π * ((b.val : ℝ) - a.val) := by
        rw [hθ]; simp only; field_simp; ring
      rw [hm] at e
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      linear_combination -e
    have h2 : (b.val : ℤ) - a.val = m * (n + 1) := by exact_mod_cast h1
    have ha' := a.isLt
    have hb' := b.isLt
    have h3 : (b.val : ℤ) - a.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (n : ℤ) + 1) ⟨m, by rw [h2, mul_comm]⟩
        (by rw [abs_lt]; omega)
    exact Fin.ext (by omega)
  · rintro ⟨x, hx, rfl⟩
    rw [isMax_iff hpq hn t0, hmax] at hx
    set a := (x - t0) * (n + 1) / (2 * π) with haa
    set z := ⌊a⌋ with hz
    set l : Fin (n + 1) := ⟨(z % (n + 1)).toNat, by
      have h1 := Int.emod_nonneg z (show ((n : ℤ) + 1) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos z (show (0 : ℤ) < (n : ℤ) + 1 by omega)
      omega⟩ with hl
    have hlv : (l.val : ℤ) = z % (n + 1) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    have hx' : x = θ l + (z / (n + 1) : ℤ) * (2 * π) := by
      have h1 : a = z + c := by
        rw [← hx, hz, Int.floor_add_fract]
      have h2 : z = l.val + (z / (n + 1)) * (n + 1) := by
        rw [hlv, mul_comm]; exact (Int.emod_add_mul_ediv z (n + 1)).symm
      have h3 : (z : ℝ) = l.val + ((z / (n + 1) : ℤ) : ℝ) * (n + 1) := by
        exact_mod_cast h2
      have h4 : x = t0 + 2 * π * a / (n + 1) := by
        rw [haa]; field_simp; ring
      rw [h4, h1, h3, hθ]; field_simp; ring
    refine ⟨l, ?_⟩
    rw [hx']
    exact (Pθ_periodic hpq.symm.lt _).int_mul _ _
  · rintro ⟨l, rfl⟩
    exact ⟨_, hθmax l, rfl⟩

/-- If `σ = 0` every angle is maximizing. -/
theorem lp_circle (hs : sig n q = 0) (θ : ℝ) :
    IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ := by
  rw [isMax_iff hpq hn t0]
  intro a
  have hq := hpq.symm.pos
  rw [S_const hq hs a, S_const hq hs ((θ - t0) * (n + 1) / (2 * π))]

/-- When every angle is maximizing the coefficients of `Pθ` depend continuously on `θ`. -/
theorem lp_continuous
    (hall : ∀ θ, IsMaxΦ (lpNorm n p hpq.lt.le) (regT n t0) (fun _ => 1) θ) (k : ℕ) :
    Continuous fun θ => (Pθ q (regT n t0) θ).coeff k := by
  set t := regT n t0 with htdef
  have ht : IsSorted t := isSorted_regT t0
  have hlam : ∀ _j : Fin (n + 1), (0 : ℝ) < 1 := fun _ => one_pos
  have hΦ := lpNorm_isAbsNorm (n := n) p hpq.lt.le
  have hq := hpq.symm.lt
  have hb : ∀ j, Continuous fun θ => bP q t θ j := by
    intro j
    unfold bP
    exact (continuous_sp hq).comp (by fun_prop)
  have hQ : Continuous fun θ => (Q t (bP q t θ)).coeff k := by
    have : (fun θ => (Q t (bP q t θ)).coeff k) = fun θ => ∑ j,
        (exp (((n : ℝ) * t j / 2 : ℝ) * I) * (bP q t θ j : ℂ))
          * (Lagrange.basis univ (w t) j).coeff k := by
      funext θ
      rw [Q, Lagrange.interpolate_apply, finsetSum_coeff]
      exact sum_congr rfl fun j _ => coeff_C_mul _
    rw [this]
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul (continuous_ofReal.comp (hb j))).mul continuous_const
  have hL : Continuous fun θ => L t (bP q t θ) := by
    have : (fun θ => L t (bP q t θ)) = fun θ => phase t * V t (bP q t θ) :=
      funext fun θ => L_eq ht _
    rw [this]
    unfold V
    refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
    refine (continuous_ofReal.comp ?_).mul continuous_const
    exact (continuous_const.mul (hb j)).div_const _
  have hL0 : ∀ θ, L t (bP q t θ) ≠ 0 := by
    intro θ h
    obtain ⟨hext, _, κ, hκ, halt⟩ := extremal_lp hpq hn t0 (hall θ)
    have h1 := norm_L_extremal hΦ hlam ht hext
    rw [← htdef] at h1 halt
    have h2 : L t (alt t ((θ + π) / 2) fun k => lpMax p q (H t (fun _ => 1) θ) k / 1)
        = (κ : ℂ) * L t (bP q t θ) := by
      rw [L_eq ht, L_eq ht, mul_left_comm]
      congr 1
      rw [V, V, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [halt j]; push_cast; ring
    rw [h2, h, mul_zero, norm_zero] at h1
    exact (dualH_pos hΦ hlam ht (hall θ)).ne h1
  have : (fun θ => (Pθ q t θ).coeff k)
      = fun θ => (L t (bP q t θ))⁻¹ * (Q t (bP q t θ)).coeff k := by
    funext θ; rw [Pθ, normQ, coeff_C_mul]
  rw [this]
  exact (hL.inv₀ hL0).mul hQ

end Recover

/-- **An angle at a sample**: that sample is a zero of `Pθ`, and every gap not adjacent to it
contains a zero. -/
theorem zeros_at_sample {q : ℝ} (hq : 1 < q) {t : Fin (n + 1) → ℝ} (ht : IsSorted t)
    (i : Fin (n + 1)) :
    (Pθ q t (t i)).eval (w t i) = 0 ∧
    ∀ j, j ≠ i → j + 1 ≠ i → ∃ x ∈ Set.Ioo (t j) (nxt t j), (Pθ q t (t i)).eval (exp (x * I)) = 0 := by
  have hcos : ∀ k, Real.cos ((t i + π) / 2 - t k / 2) = -Real.sin ((t i - t k) / 2) := by
    intro k
    rw [← Real.cos_add_pi_div_two]; congr 1; ring
  have hzero : bP q t (t i) i = 0 := by
    rw [bP, hcos, sub_self, zero_div, Real.sin_zero, neg_zero, mul_zero]
    simp [sp, Real.zero_rpow (sub_pos.2 hq).ne']
  refine ⟨?_, fun j hj hj1 => ?_⟩
  · rw [Pθ, normQ, eval_mul, eval_Q_node ht, hzero, ofReal_zero, mul_zero, mul_zero]
  set b := bP q t (t i) with hb
  have hsign : ∀ k, k ≠ i → ∃ m > 0, b k = (-1) ^ (n - k.val) * (if k < i then -m else m) := by
    intro k hk
    have h1 := ht.lt_add k i
    have h2 := ht.lt_add i k
    have hs : Real.sin ((t i - t k) / 2) ≠ 0 := sin_half_ne ht (Ne.symm hk)
    refine ⟨|Real.sin ((t i - t k) / 2)| ^ (q - 1), Real.rpow_pos_of_pos (abs_pos.2 hs) _, ?_⟩
    rw [hb, bP, sp_neg_one_pow hq, hcos, sp_neg hq, sp]
    congr 1
    unfold sg
    split_ifs with h3 h4 h4
    · rw [one_mul]
    · exfalso
      have := ht.1 (lt_of_le_of_ne (not_lt.1 h4) (Ne.symm hk))
      have : Real.sin ((t i - t k) / 2) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      linarith
    · exfalso
      have := ht.1 h4
      exact h3 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · simp
  have hprod : F t b (t j) * F t b (nxt t j) < 0 := by
    obtain ⟨m, hm, e⟩ := hsign j hj
    obtain ⟨m', hm', e'⟩ := hsign (j + 1) hj1
    rw [F_node ht]
    unfold nxt
    split_ifs with hl
    · subst hl
      rw [Fin.last_add_one] at e' hj1
      rw [F_add_two_pi, F_node ht, e', e]
      have hi0 : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.2 (Ne.symm hj1)
      have hil : ¬(Fin.last n < i) := not_lt.2 (Fin.le_last _)
      rw [ite_eq_right hil, ite_eq_left hi0, Fin.val_last, Fin.val_zero, Nat.sub_self,
        Nat.sub_zero, pow_zero, one_mul]
      have : (-1 : ℝ) ^ n * ((-1) ^ n * -m') = -m' := by
        rw [← mul_assoc, neg_one_pow_sq, one_mul]
      rw [this]
      exact mul_neg_of_pos_of_neg hm (neg_neg_of_pos hm')
    · have hjn : j.val < n := Fin.val_lt_last hl
      have hv : (j + 1 : Fin (n + 1)).val = j.val + 1 :=
        Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hl)
      have hiff : (j + 1 < i) ↔ (j < i) := by
        have h1 : j.val ≠ i.val := fun h => hj (Fin.ext h)
        have h2 : j.val + 1 ≠ i.val := fun h => hj1 (Fin.ext (hv.trans h))
        rw [Fin.lt_def, Fin.lt_def, hv]; omega
      have hpow : (-1 : ℝ) ^ (n - j.val) = -(-1) ^ (n - (j.val + 1)) := by
        rw [show n - j.val = n - (j.val + 1) + 1 by omega, pow_succ, mul_neg_one]
      rw [F_node ht, e, e', hv, hpow]
      have hs := neg_one_pow_sq (n - (j.val + 1))
      by_cases h : j < i
      · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
        have : -(-1 : ℝ) ^ (n - (j.val + 1)) * -m * ((-1) ^ (n - (j.val + 1)) * -m')
            = -(m * m') := by linear_combination (-(m * m')) * hs
        rw [this]; exact neg_neg_of_pos (mul_pos hm hm')
      · rw [ite_eq_right h, ite_eq_right (mt hiff.1 h)]
        have : -(-1 : ℝ) ^ (n - (j.val + 1)) * m * ((-1) ^ (n - (j.val + 1)) * m')
            = -(m * m') := by linear_combination (-(m * m')) * hs
        rw [this]; exact neg_neg_of_pos (mul_pos hm hm')
  obtain ⟨x, hx, h0⟩ := exists_root_of_mul_neg (continuous_F _ _) (lt_nxt ht j) hprod
  refine ⟨x, hx, ?_⟩
  rw [Pθ, ← hb, normQ, eval_mul, eval_Q ht, h0, ofReal_zero, mul_zero, mul_zero]

/-! ### Small cases -/

/-- For the cube roots of unity the polynomial omitting the gap through `-1` is
`z ^ 2 - z / 2 + 1`. -/
lemma P0_two : P0 2 = X ^ 2 - C (1 / 2 : ℂ) * X + 1 := by
  have h1 : Real.sin (π / 6) = 1 / 2 := Real.sin_pi_div_six
  have h5 : Real.sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, h1]
  have h3 : Real.sin (π / 2) = 1 := Real.sin_pi_div_two
  have e0 : (2 * ((0 : ℕ) : ℝ) + 1) * π / (2 * (((2 : ℕ) : ℝ) + 1)) = π / 6 := by
    push_cast; ring
  have e1 : (2 * ((1 : ℕ) : ℝ) + 1) * π / (2 * (((2 : ℕ) : ℝ) + 1)) = π / 2 := by
    push_cast; ring
  have e2 : (2 * ((2 : ℕ) : ℝ) + 1) * π / (2 * (((2 : ℕ) : ℝ) + 1)) = 5 * π / 6 := by
    push_cast; ring
  have e : π / (2 * (((2 : ℕ) : ℝ) + 1)) = π / 6 := by push_cast; ring
  unfold P0
  rw [sum_range_succ, sum_range_succ, sum_range_one, e0, e1, e2, e, h1, h3, h5]
  have a : (((-1 : ℝ) ^ 2 * (1 / 2) : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  have b : (((-1 : ℝ) ^ 0 / (1 / 2) : ℝ) : ℂ) = 2 := by push_cast; ring
  have c : (((-1 : ℝ) ^ 1 / 1 : ℝ) : ℂ) = -1 := by push_cast; ring
  have d : (((-1 : ℝ) ^ 2 / (1 / 2) : ℝ) : ℂ) = 2 := by push_cast; ring
  have half : C (1 / 2 : ℂ) * C 2 = 1 := by rw [← C_mul]; norm_num
  rw [a, b, c, d, pow_zero, pow_one, C_neg, C_1]
  linear_combination (X ^ 2 + 1) * half

lemma P0_one : P0 1 = X - 1 := by
  have h3 : Real.sin (3 * π / 4) = Real.sin (π / 4) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub]
  have h0 : Real.sin (π / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]; positivity
  have e0 : (2 * ((0 : ℕ) : ℝ) + 1) * π / (2 * (((1 : ℕ) : ℝ) + 1)) = π / 4 := by
    push_cast; ring
  have e1 : (2 * ((1 : ℕ) : ℝ) + 1) * π / (2 * (((1 : ℕ) : ℝ) + 1)) = 3 * π / 4 := by
    push_cast; ring
  have e : π / (2 * (((1 : ℕ) : ℝ) + 1)) = π / 4 := by push_cast; ring
  unfold P0
  rw [sum_range_succ, sum_range_one, e0, e1, e, h3]
  set c := Real.sin (π / 4) with hc
  have a : (((-1 : ℝ) ^ 1 * c : ℝ) : ℂ) = -c := by push_cast; ring
  have b : (((-1 : ℝ) ^ 0 / c : ℝ) : ℂ) = (c : ℂ)⁻¹ := by push_cast; ring
  have d : (((-1 : ℝ) ^ 1 / c : ℝ) : ℂ) = -(c : ℂ)⁻¹ := by push_cast; ring
  have inv : C (c : ℂ) * C (c : ℂ)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (ofReal_ne_zero.2 h0), C_1]
  rw [a, b, d, pow_zero, pow_one, C_neg, C_neg]
  linear_combination (X - 1) * inv

/-- For the two samples `1, -1` the minimizers of the maximum are `z - i` and `z + i`. -/
theorem two_samples (Q : ℂ[X]) :
    IsMinimizer (regT 1 0) (fun _ => 1) Q ↔ Q = X - C I ∨ Q = X + C I := by
  have hI : exp (((0 + ((1 : ℕ) : ℝ) * π / (((1 : ℕ) : ℝ) + 1) : ℝ)) * I) = I := by
    rw [show (0 : ℝ) + ((1 : ℕ) : ℝ) * π / (((1 : ℕ) : ℝ) + 1) = π / 2 by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ofReal_zero, ofReal_one, zero_add, one_mul]
  have h0 : exp (((2 * π * ((0 : Fin 2).val : ℝ) / (((1 : ℕ) : ℝ) + 1) : ℝ)) * I) = 1 := by
    simp
  have h1 : exp (((2 * π * ((1 : Fin 2).val : ℝ) / (((1 : ℕ) : ℝ) + 1) : ℝ)) * I) = -1 := by
    rw [show 2 * π * ((1 : Fin 2).val : ℝ) / (((1 : ℕ) : ℝ) + 1) = π by
      rw [Fin.val_one]; push_cast; ring, exp_pi_mul_I]
  have hCI : C I * C I = (-1 : ℂ[X]) := by rw [← C_mul, I_mul_I, C_neg, C_1]
  have r0 : rot 1 I (rot 1 1 (P0 1)) = X - C I := by
    simp only [rot, P0_one, pow_one, inv_one, C_1, one_mul, comp_X, sub_comp, X_comp, one_comp,
      inv_I, C_neg]
    linear_combination (-X : ℂ[X]) * hCI
  have r1 : rot 1 I (rot 1 (-1) (P0 1)) = X + C I := by
    have : (-1 : ℂ)⁻¹ = -1 := by norm_num
    simp only [rot, P0_one, pow_one, this, C_neg, C_1, sub_comp, X_comp, one_comp, mul_comp,
      neg_comp, inv_I]
    linear_combination (-X : ℂ[X]) * hCI
  rw [minimizers_rotated_grid, hI, Fin.exists_fin_two, h0, h1, r0, r1]

end ErdosPolynomialSampling
