import Conjectures.BellSkandera.Factor
import Conjectures.BellSkandera.Normalized
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Bell–Skandera theorem

Let `f` be a polynomial with natural number coefficients, constant term `1` and only real zeros.
Then there is a finite simplicial complex with exactly `f.coeff j` faces of cardinality `j`, for
every `j` (`bell_skandera`). A complex is a finite down-closed family of finite sets of natural
numbers; the empty face is counted by `f.coeff 0 = 1`.

Outline:

* joins multiply face polynomials, so it is enough to treat `f` irreducible over `ℤ`
  (`realizable_of_irreducible`);
* by Kruskal–Katona it is enough to bound the least shadow `minShadow (p + 1) a_{p+1}` by `a_p`
  at every rank `p` (`realizable_poly_of_minShadow_le`);
* rank zero is trivial (`minShadow_one_le`); rank one follows from Newton's inequalities
  (`rank_one`); rank two in degree three follows from Newton's inequalities, `approx_two` and three
  small cases (`rank_two_of_natDegree_three`);
* for irreducible `f` of degree at least four, the ranks `p ≥ 2` are treated in
  `shadow_of_irreducible`, using the arithmetic bounds of `arith_bounds`.
-/

namespace BellSkandera

open Polynomial
open scoped Finset

/-- **Kruskal–Katona criterion for polynomials.** If `f.coeff 0 = 1` and each coefficient
`f.coeff (j+1)` can be realized as a family of `(j+1)`-sets with at most `f.coeff j` shadow
sets, then `f` is the f-polynomial of a simplicial complex. -/
theorem realizable_poly_of_minShadow_le (f : ℕ[X]) (h0 : f.coeff 0 = 1)
    (hsh : ∀ j, minShadow (j + 1) (f.coeff (j + 1)) ≤ f.coeff j) :
    Realizable fun j => f.coeff j :=
  realizable_of_minShadow_le _ h0 f.natDegree (fun _ hj => coeff_eq_zero_of_natDegree_lt hj) hsh

/-- Rank one: `n ≤ C(a, 2)` edges fit on `a` vertices, so their shadow has at most `a`
vertices. -/
theorem minShadow_two_le {a n : ℕ} (hn : n ≤ a.choose 2) : minShadow 2 n ≤ a := by
  have h1 := minShadow_le_minShadowOn hn
  have h2 := minShadowOn_le_choose (N := a) (h := 1) hn
  simpa using h1.trans h2

/-- Rank zero: a family of singletons has at most one shadow set (the empty set). -/
theorem minShadow_one_le (n : ℕ) : minShadow 1 n ≤ 1 := by
  have hn : n ≤ n.choose 1 := by simp
  have h1 := minShadow_le_minShadowOn hn
  have h2 := minShadowOn_le_choose (N := n) (h := 0) hn
  simpa using h1.trans h2

/-- The coefficient of `X` is at least the degree. -/
lemma natDegree_le_coeff_one {f : ℕ[X]} (hf : Good f) (hd : 2 ≤ f.natDegree) :
    f.natDegree ≤ f.coeff 1 := by
  have hpos : ∀ i ≤ f.natDegree, 0 < nb f i := fun i hi => nb_pos hf hi
  have hd0 : (0 : ℝ) < f.natDegree := by
    have : 0 < f.natDegree := by omega
    exact_mod_cast this
  have h0 : nb f 0 = 1 := by simp [nb, hf.coeff_zero]
  have hq : nb f (0 + 1) = nb f 1 * nb f 0 := by rw [h0, mul_one]
  have h := lc_tangent hpos (nb_logConcave hf) (p := 0) (by omega) hq (i := f.natDegree) le_rfl
  rw [pow_zero, mul_one, h0, one_mul] at h
  have hlead : 1 ≤ nb f f.natDegree := by
    unfold nb
    rw [Nat.choose_self, Nat.cast_one, div_one]
    exact_mod_cast coeff_pos_of_real_zeros f hf.coeff_zero hf.real _ le_rfl
  have h1 : 1 ≤ nb f 1 := by
    by_contra hlt
    push Not at hlt
    have := pow_lt_one₀ (hpos 1 (by omega)).le hlt (show f.natDegree ≠ 0 by omega)
    linarith
  unfold nb at h1
  rw [Nat.choose_one_right, one_le_div hd0] at h1
  exact_mod_cast h1

/-- The shadow inequality at rank one. -/
lemma rank_one {f : ℕ[X]} (hf : Good f) (hd : 2 ≤ f.natDegree) :
    minShadow 2 (f.coeff 2) ≤ f.coeff 1 := by
  have h1 := natDegree_le_coeff_one hf hd
  have hN := newton_nat f hf.real (coeff_pos_of_real_zeros f hf.coeff_zero hf.real) (j := 1)
    le_rfl (by omega)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.sub_self, hf.coeff_zero, show f.natDegree - 1 = e + 1 by omega] at hN
  rw [he] at h1
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h1
  apply minShadow_two_le
  have hc := two_mul_choose_two (f.coeff 1)
  simp only [Nat.reduceAdd] at hN
  rw [ht] at hN hc ⊢
  rw [show 2 + e + t - 1 = e + t + 1 by omega] at hc
  have h2 : (e + 2) * (2 * f.coeff 2) ≤ (e + 2) * ((2 + e + t) * (e + t + 1)) := by
    have h3 : (2 + e + t) * (e + 1) ≤ (e + 2) * (e + t + 1) := by nlinarith
    have h4 := Nat.mul_le_mul_left (2 + e + t) h3
    nlinarith
  have := Nat.le_of_mul_le_mul_left h2 (by omega)
  omega

/-- The shadow inequality at rank two in degree three. -/
lemma rank_two_of_natDegree_three {f : ℕ[X]} (hf : Good f) (hd : f.natDegree = 3) :
    minShadow 3 (f.coeff 3) ≤ f.coeff 2 := by
  have hpos := coeff_pos_of_real_zeros f hf.coeff_zero hf.real
  have hN1 := newton_nat f hf.real hpos (j := 1) le_rfl (by omega)
  have hN2 := newton_nat f hf.real hpos (j := 2) (by norm_num) (by omega)
  rw [hd] at hN1 hN2
  simp only [Nat.sub_self, hf.coeff_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] at hN1 hN2
  have p2 := hpos 2 (by omega)
  have p3 := hpos 3 (by omega)
  set a := f.coeff 1
  set m := f.coeff 2
  set A := f.coeff 3
  have h1 : 3 * m ≤ a ^ 2 := by omega
  have h2 : 3 * (a * A) ≤ m ^ 2 := by omega
  have h3 : 27 * A ^ 2 ≤ m ^ 3 := by
    have h4 : (3 * (a * A)) ^ 2 ≤ (m ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
    have h5 := Nat.mul_le_mul_right (9 * A ^ 2) h1
    have h6 : m * (27 * A ^ 2) ≤ m * m ^ 3 := by nlinarith
    exact Nat.le_of_mul_le_mul_left h6 p2
  have hm : ∀ c, c ^ 3 < 27 * A ^ 2 → c < m := by
    intro c hc
    by_contra h
    push Not at h
    have := Nat.pow_le_pow_left h 3
    omega
  rcases Nat.lt_or_ge A 4 with h4 | h4
  · -- small leading coefficients
    have hsh : minShadow 3 A ≤ shTab 4 3 A :=
      (minShadow_le_minShadowOn (N := 4) (by simp [Nat.choose]; omega)).trans
        (minShadowOn_le_shTab _ _ _ (by simp [Nat.choose]; omega))
    refine hsh.trans ?_
    clear_value A
    interval_cases A
    · have := hm 2 (by norm_num); exact le_trans (by decide) this
    · have := hm 4 (by norm_num); exact le_trans (by decide) this
    · have := hm 6 (by norm_num); exact le_trans (by decide) this.le
  · have h8 : 8 ≤ m := hm 7 (by nlinarith)
    have h8' : (8 : ℝ) ≤ m := by exact_mod_cast h8
    have hm0 : (0 : ℝ) < m := by linarith
    have h3' : (27 : ℝ) * A ^ 2 ≤ m ^ 3 := by exact_mod_cast h3
    have hA0 : (0 : ℝ) ≤ A := by positivity
    set t : ℝ := 3 * A / m with ht
    have ht0 : 0 ≤ t := by positivity
    have ht2 : 3 * t ^ 2 ≤ m := by
      rw [ht, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have htm : m * t = 3 * A := by rw [ht]; field_simp
    refine approx_two.minShadow_le (y := t + 11 / 4) (by norm_num) (by norm_num)
      (by push_cast; linarith) ?_ ?_
    · have e : rb (t + 11 / 4) 2 = (t + 11 / 4) * (t + 7 / 4) / 2 := by
        simp only [rb, Finset.prod_range_succ, Finset.prod_range_zero]; push_cast; ring
      rw [e]
      by_cases h : t ≤ 38 / 25
      · nlinarith
      · push Not at h; nlinarith
    · push_cast
      linarith

/-- An irreducible polynomial of the class is the f-polynomial of a simplicial complex. -/
theorem realizable_irreducible {f : ℕ[X]} (hf : Good f) (hirr : Irreducible (toZ f)) :
    Realizable fun j => f.coeff j := by
  apply realizable_poly_of_minShadow_le f hf.coeff_zero
  intro p
  by_cases hp : p + 1 ≤ f.natDegree
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), minShadow_zero]; exact Nat.zero_le _
  rcases p with _ | _ | p
  · rw [hf.coeff_zero]; exact minShadow_one_le _
  · exact rank_one hf hp
  · by_cases h4 : 4 ≤ f.natDegree
    · exact shadow_of_irreducible hf hirr h4 (by omega) hp
    · obtain rfl : p = 0 := by omega
      exact rank_two_of_natDegree_three hf (by omega)

/-- **The Bell–Skandera theorem.** Let `f` be a polynomial with natural number coefficients,
constant term `1` and only real zeros. There is a finite simplicial complex `K` with exactly
`f.coeff j` faces of cardinality `j`, for every `j`. -/
theorem bell_skandera (f : ℕ[X]) (h0 : f.coeff 0 = 1)
    (hreal : ∀ z : ℂ, aeval z f = 0 → z.im = 0) :
    ∃ K : Finset (Finset ℕ), (∀ s ∈ K, ∀ t ⊆ s, t ∈ K) ∧ ∀ j, #{s ∈ K | #s = j} = f.coeff j :=
  realizable_of_irreducible (fun _ hg hirr => realizable_irreducible hg hirr) f ⟨h0, hreal⟩

end BellSkandera
