import Conjectures.BellSkandera.Newton
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bell–Skandera: real-rooted polynomials with natural number coefficients

* `card_roots_of_real_zeros`: a real polynomial whose complex zeros are real has as many real
  roots as its degree.
* `newton_nat`: Newton's inequalities for a polynomial with natural number coefficients, only
  real zeros and positive coefficients up to its degree.
* `coeff_pos_of_real_zeros`: such a polynomial with constant term `1` has positive coefficients
  up to its degree.
-/

namespace BellSkandera

open Polynomial

/-- A real polynomial whose complex zeros are all real has as many real roots (with
multiplicity) as its degree. -/
theorem card_roots_of_real_zeros : ∀ (d : ℕ) (f : ℝ[X]), f.natDegree = d → f ≠ 0 →
    (∀ z : ℂ, aeval z f = 0 → z.im = 0) → f.roots.card = f.natDegree := by
  intro d
  induction d with
  | zero => intro f hd _ _; rw [hd]; exact Nat.eq_zero_of_le_zero (hd ▸ card_roots' f)
  | succ d ih =>
    intro f hd hf0 hreal
    have hdeg : (f.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      rw [degree_map, degree_eq_natDegree hf0, hd]; exact_mod_cast Nat.succ_ne_zero d
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
    have hz' : aeval z f = 0 := by rwa [IsRoot, eval_map_algebraMap] at hz
    have him := hreal z hz'
    have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hx : f.IsRoot z.re := by
      rw [hzre] at hz'
      have : ((eval z.re f : ℝ) : ℂ) = 0 := by
        rw [← hz', ← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
      exact_mod_cast this
    set g := f /ₘ (X - C z.re)
    have hfg : (X - C z.re) * g = f := mul_divByMonic_eq_iff_isRoot.2 hx
    have hg0 : g ≠ 0 := by rintro hg; rw [hg, mul_zero] at hfg; exact hf0 hfg.symm
    have hgd : g.natDegree = d := by
      have := congrArg natDegree hfg
      rw [natDegree_mul (X_sub_C_ne_zero _) hg0, natDegree_X_sub_C, hd] at this
      omega
    have hgreal : ∀ w : ℂ, aeval w g = 0 → w.im = 0 := by
      intro w hw
      apply hreal w
      rw [← hfg, map_mul, hw, mul_zero]
    have := ih g hgd hg0 hgreal
    rw [← hfg, roots_mul (by rw [hfg]; exact hf0), roots_X_sub_C, Multiset.card_add,
      Multiset.card_singleton, this, natDegree_mul (X_sub_C_ne_zero _) hg0, natDegree_X_sub_C]

/-- **Newton's inequalities** for a polynomial with natural number coefficients, only real
zeros and positive coefficients up to its degree `n`:
`a_{j-1} a_{j+1} (j+1)(n-j+1) ≤ a_j^2 j (n-j)` for `0 < j < n`. -/
theorem newton_nat (f : ℕ[X]) (hreal : ∀ z : ℂ, aeval z f = 0 → z.im = 0)
    (hpos : ∀ i ≤ f.natDegree, 0 < f.coeff i) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ f.natDegree) :
    f.coeff (j - 1) * f.coeff (j + 1) * ((j + 1) * (f.natDegree - j + 1)) ≤
      f.coeff j ^ 2 * (j * (f.natDegree - j)) := by
  set g : ℝ[X] := f.map (algebraMap ℕ ℝ)
  have hinj : Function.Injective (algebraMap ℕ ℝ) := Nat.cast_injective
  have hgd : g.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have hgc : ∀ i, g.coeff i = (f.coeff i : ℝ) := fun i => coeff_map _ i
  have hf0 : f ≠ 0 := by
    intro h; have := hpos 0 (Nat.zero_le _); simp [h] at this
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf0
  have hgreal : ∀ z : ℂ, aeval z g = 0 → z.im = 0 := by
    intro z hz; apply hreal z; rwa [aeval_map_algebraMap] at hz
  have hs := card_roots_of_real_zeros _ g rfl hg0 hgreal
  have hgpos : ∀ i ≤ g.natDegree, 0 < g.coeff i := by
    intro i hi; rw [hgc]; exact_mod_cast hpos i (hgd ▸ hi)
  have := newton hs hgpos hj1 (hgd ▸ hj2)
  rw [hgc, hgc, hgc, hgd] at this
  exact_mod_cast this

lemma esymm_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) (k : ℕ) : 0 ≤ s.esymm k := by
  induction s using Multiset.induction_on generalizing k with
  | empty => rcases k with _ | k <;> simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := fun k => ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) k
    rcases k with _ | k
    · simp
    · rw [esymm_cons_succ]; have := ih' k; have := ih' (k + 1); positivity

lemma esymm_pos {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 < x) {k : ℕ} (hk : k ≤ s.card) :
    0 < s.esymm k := by
  induction s using Multiset.induction_on generalizing k with
  | empty => obtain rfl : k = 0 := by simpa using hk
             simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 0 < x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rcases k with _ | k
    · simp
    · rw [Multiset.card_cons] at hk
      rw [esymm_cons_succ]
      have := esymm_nonneg hs' (k + 1)
      have := ih hs' (k := k) (by omega)
      positivity

/-- A polynomial with natural number coefficients, constant term `1` and only real zeros has
positive coefficients up to its degree. -/
theorem coeff_pos_of_real_zeros (f : ℕ[X]) (h0 : f.coeff 0 = 1)
    (hreal : ∀ z : ℂ, aeval z f = 0 → z.im = 0) : ∀ i ≤ f.natDegree, 0 < f.coeff i := by
  set g : ℝ[X] := f.map (algebraMap ℕ ℝ)
  have hinj : Function.Injective (algebraMap ℕ ℝ) := Nat.cast_injective
  have hgd : g.natDegree = f.natDegree := natDegree_map_eq_of_injective hinj f
  have hgc : ∀ i, g.coeff i = (f.coeff i : ℝ) := fun i => coeff_map _ i
  have hf0 : f ≠ 0 := by intro h; simp [h] at h0
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf0
  have hgreal : ∀ z : ℂ, aeval z g = 0 → z.im = 0 := by
    intro z hz; apply hreal z; rwa [aeval_map_algebraMap] at hz
  have hs := card_roots_of_real_zeros _ g rfl hg0 hgreal
  -- the roots are negative
  have hneg : ∀ x ∈ g.roots, 0 < -x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hx0 : 0 ≤ x := by linarith
    have hev : g.eval x = 0 := (mem_roots hg0).1 hx
    rw [eval_eq_sum_range] at hev
    have hterm : ∀ i ∈ Finset.range (g.natDegree + 1), 0 ≤ g.coeff i * x ^ i := by
      intro i _; rw [hgc]; positivity
    have := Finset.single_le_sum hterm (Finset.mem_range.2 (Nat.succ_pos _))
    rw [hgc, h0] at this
    simp at this
    linarith
  set s := g.roots.map (fun x => -x)
  have hspos : ∀ y ∈ s, 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    exact hneg x hx
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hs
  have hprod' : (g.roots.map fun a => X - C a) = s.map fun a => X + C a := by
    rw [Multiset.map_map]; congr 1; funext a; simp [sub_eq_add_neg]
  have hcard : s.card = g.natDegree := by rw [Multiset.card_map, hs]
  have hlc : 0 < g.leadingCoeff := by
    rw [leadingCoeff, hgc]
    rw [hgd]
    exact_mod_cast Nat.pos_of_ne_zero (by
      have := (leadingCoeff_ne_zero.2 hf0); rwa [leadingCoeff] at this)
  intro i hi
  have hc : g.coeff i = g.leadingCoeff * s.esymm (s.card - i) := by
    conv_lhs => rw [← hprod]
    rw [coeff_C_mul, hprod', Multiset.prod_X_add_C_coeff s (by omega)]
  have : 0 < g.coeff i := by
    rw [hc]; exact mul_pos hlc (esymm_pos hspos (by omega))
  rw [hgc] at this
  exact_mod_cast this


end BellSkandera
