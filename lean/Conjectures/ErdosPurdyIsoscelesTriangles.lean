import Conjectures.ErdosPurdyIsoscelesTriangles.Assembly
import Conjectures.ErdosPurdyIsoscelesTriangles.LocalCounts

/-!
# The maximum number of isosceles triangles in every fixed dimension at least three

`maxTriangles d n` is the largest number of unordered noncollinear triples with at least two equal
side lengths among `n` points of Euclidean `d`-space; an equilateral triangle counts once.

* `three_dimensions`: for large `n`, `maxTriangles 3 n` is the maximum over `c + m = n` of
  `m C(c,2) + c J(m) + T(c)`.
* `even_dimensions`, `odd_dimensions`: for large `n`, `maxTriangles d n` is `C(n,3)` minus the
  minimum of the losses `Σ B₀(c_i)` over `Σ c_i = n - 1`, respectively
  `Σ B(c_i) + C(m,3) + s (C(m,2) - J(m))` over `s + m = n`, `s = Σ c_i`.
* `three_dimensions_extremizers`, `even_extremizers`, `odd_extremizers`: every maximizing set lies
  on circles of one radius about a common center in mutually orthogonal planes, together with the
  center (even `d`) or with the perpendicular line without the center (odd `d`), in the stated
  proportions.
* `three_dimensions_stability`, `even_stability`, `odd_stability`: concentration of sets that are
  nearly maximizing.
* `even_limit`, `odd_limit`: the limiting fractions `1 - 1 / p²` and `(2p² / (2p² + 1))²`.
* `even_search_region`, `odd_search_region`, `even_quasipolynomial`, `odd_quasipolynomial`: the
  bounded integer search and the eventual quasipolynomials.
* `even_dimensions_midpoints`, `odd_dimensions_midpoints`, `even_extremizers_midpoints`,
  `odd_extremizers_midpoints`, `even_limit_midpoints`, `odd_limit_midpoints`: the convention in
  which the collinear triples formed by two points and their midpoint also count.  There the
  odd-dimensional maximum is strictly larger than the formula; its exact value is not determined.

The local counts (`axialPairs_le`, `axialPairs_attained`, `circle_max`, `circle_center_max`,
`alternative_support_max`) are in the submodule `LocalCounts`.  No published theorem is assumed.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset Filter
open scoped Classical Topology

set_option linter.unusedSectionVars false

/-- The largest number of isosceles triangles among `n` points of Euclidean `d`-space. -/
noncomputable def maxTriangles (d n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset (Site d), #S = n ∧ triangleCount S = k}

/-- The same maximum when the collinear triples formed by two points and their midpoint count. -/
noncomputable def maxEqualSides (d n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset (Site d), #S = n ∧ equalSidesCount S = k}

lemma isGreatest_max (b : Prop) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsGreatest {k | ∃ S : Finset (Site d), #S = n ∧ cnt b S = k}
      (sSup {k | ∃ S : Finset (Site d), #S = n ∧ cnt b S = k}) := by
  obtain ⟨S, hS, hext⟩ := exists_ext b n (exists_card (E := Site d) (by simpa using hd) n)
  have h : IsGreatest {k | ∃ S : Finset (Site d), #S = n ∧ cnt b S = k} (cnt b S) :=
    ⟨⟨S, hS, rfl⟩, by rintro k ⟨S', hS', rfl⟩; exact hext S' (hS'.trans hS.symm)⟩
  rw [h.csSup_eq]; exact h

/-- `maxTriangles d n` is attained. -/
theorem maxTriangles_isGreatest {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsGreatest {k | ∃ S : Finset (Site d), #S = n ∧ triangleCount S = k} (maxTriangles d n) := by
  have h := isGreatest_max False hd n
  simp only [cnt_false] at h; exact h

/-- `maxEqualSides d n` is attained. -/
theorem maxEqualSides_isGreatest {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsGreatest {k | ∃ S : Finset (Site d), #S = n ∧ equalSidesCount S = k} (maxEqualSides d n) := by
  have h := isGreatest_max True hd n
  simp only [cnt_true] at h; exact h

lemma max_eq_of_isGreatest {b : Prop} {d n k : ℕ} {v : ℤ}
    (h1 : IsGreatest {k | ∃ S : Finset (Site d), #S = n ∧ cnt b S = k} k)
    (h2 : IsGreatest {k : ℤ | ∃ S : Finset (Site d), #S = n ∧ (cnt b S : ℤ) = k} v) :
    (k : ℤ) = v := by
  obtain ⟨⟨S, hS, rfl⟩, h3⟩ := h1
  obtain ⟨⟨S', hS', rfl⟩, h4⟩ := h2
  exact le_antisymm (h4 ⟨S, hS, rfl⟩) (Nat.cast_le.2 (h3 ⟨S', hS', rfl⟩))

/-! ### The formulas -/

/-- **Even dimension.** For large `n` the maximum is `C(n,3)` minus the least value of
`Σ B₀(c_i)` over nonnegative `c_1 + ⋯ + c_p = n - 1`. -/
theorem even_dimensions {p : ℕ} (hp : 2 ≤ p) : ∃ N, ∀ n ≥ N, ∃ L : ℤ,
    IsLeast {L | ∃ c : Fin p → ℕ, ∑ i, c i + 1 = n ∧ ∑ i, B₀ (c i) = L} L ∧
      (maxTriangles (2 * p) n : ℤ) = (n.choose 3 : ℤ) - L := by
  obtain ⟨N, hN⟩ := even_value (Site (2 * p)) hp (by simp) False
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨L, hL⟩ := evenLosses_least (p := p) (by omega) (le_of_max_le_right hn)
  have h := hN n (le_of_max_le_left hn) L (by simp only [BB, ite_false]; exact hL)
  have hm := maxTriangles_isGreatest (d := 2 * p) (by omega) n
  simp only [← cnt_false] at hm
  exact ⟨L, hL, max_eq_of_isGreatest hm h⟩

/-- **Odd dimension.** For large `n` the maximum is `C(n,3)` minus the least value of
`Σ B(c_i) + C(m,3) + s (C(m,2) - J(m))` over nonnegative sizes with `s + m = n`, `s = Σ c_i`. -/
theorem odd_dimensions {p : ℕ} (hp : 1 ≤ p) : ∃ N, ∀ n ≥ N, ∃ L : ℤ,
    IsLeast {L | ∃ (c : Fin p → ℕ) (m : ℕ), ∑ i, c i + m = n ∧
      (∑ i, B (c i)) + (m.choose 3 : ℤ) + (∑ i, (c i : ℤ)) * ((m.choose 2 : ℤ) - J m) = L} L ∧
      (maxTriangles (2 * p + 1) n : ℤ) = (n.choose 3 : ℤ) - L := by
  obtain ⟨N, hN⟩ := odd_value (Site (2 * p + 1)) hp (by simp)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨L, hL⟩ := oddLosses_least p n
  have hm := maxTriangles_isGreatest (d := 2 * p + 1) (by omega) n
  simp only [← cnt_false] at hm
  exact ⟨L, hL, max_eq_of_isGreatest hm (hN n hn L hL)⟩

lemma spatialScore_eq (c m : ℕ) :
    spatialScore c m = ((c + m).choose 3 : ℤ) - oddLoss (fun _ : Fin 1 => c) m := by
  have h1 := choose_three_int (c + m)
  have h2 := choose_three_int c
  have h3 := choose_three_int m
  have h4 := two_choose c
  have h5 := two_choose m
  unfold spatialScore oddLoss B
  simp only [univ_unique, sum_singleton]
  push_cast at h1
  refine mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) ?_
  linear_combination h1 - h2 - h3 + 3 * m * h4 + 3 * c * h5

/-- **Three dimensions.** For large `n` the maximum is the largest value of
`m C(c,2) + c J(m) + T(c)` over nonnegative `c + m = n`. -/
theorem three_dimensions : ∃ N, ∀ n ≥ N,
    IsGreatest {k : ℤ | ∃ c m : ℕ, c + m = n ∧
      (m : ℤ) * (c.choose 2 : ℤ) + (c : ℤ) * J m + T c = k} (maxTriangles 3 n : ℤ) := by
  obtain ⟨N, hN⟩ := odd_dimensions (p := 1) le_rfl
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨L, hL, h⟩ := hN n hn
  change (maxTriangles 3 n : ℤ) = _ at h
  rw [h]
  constructor
  · obtain ⟨c, m, hc, hcL⟩ := hL.1
    have hc' : c = fun _ => c 0 := funext fun i => by rw [Subsingleton.elim i 0]
    simp only [univ_unique, sum_singleton, Fin.default_eq_zero] at hc
    refine ⟨c 0, m, hc, ?_⟩
    have h1 := spatialScore_eq (c 0) m
    rw [hc, ← hc'] at h1
    rw [← hcL]; exact h1
  · rintro k ⟨c, m, hc, rfl⟩
    have h1 := spatialScore_eq c m
    rw [hc] at h1
    have h2 := hL.2 ⟨fun _ => c, m, by simpa using hc, rfl⟩
    change spatialScore c m ≤ _
    rw [h1]; exact sub_le_sub_left h2 _

/-! ### Maximizing sets -/

lemma abs_of_bounds {k x y ε δ n : ℝ} (hn : 0 ≤ n) (h1 : (x - δ) * n ≤ k)
    (h2 : k ≤ (x + y * δ) * n) (hδ : δ ≤ ε) (hyδ : y * δ ≤ ε) : |k - x * n| ≤ ε * n := by
  have h3 : δ * n ≤ ε * n := mul_le_mul_of_nonneg_right hδ hn
  have h4 : y * δ * n ≤ ε * n := mul_le_mul_of_nonneg_right hyδ hn
  rw [abs_le]; constructor <;> linarith

lemma card_circ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Finset E) (o : E)
    (P : Submodule ℝ E) (ρ : ℝ) :
    #{x ∈ S | x - o ∈ P ∧ ‖x - o‖ = ρ} = #(circ S o P ρ) := by
  unfold circ OnCirc; congr

lemma even_shape (b : Prop) {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset (Site (2 * p)), N ≤ #S → IsExt b S →
      ∃ (P : Fin p → Submodule ℝ (Site (2 * p))) (o : Site (2 * p)) (ρ : ℝ),
        (∀ l, Module.finrank ℝ (P l) = 2) ∧ (∀ l k, l ≠ k → P l ⟂ P k) ∧ 0 < ρ ∧ o ∈ S ∧
        (∀ x ∈ S, x = o ∨ ∃ l, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∧
        ∀ l, |(#{x ∈ S | x - o ∈ P l ∧ ‖x - o‖ = ρ} : ℝ) - 1 / p * #S| ≤ ε * #S := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ : 0 < ε / p := by positivity
  obtain ⟨N, hN⟩ := even_structure (Site (2 * p)) hp (by simp) b hδ
  refine ⟨N, fun S hS hext => ?_⟩
  obtain ⟨P, o, ρ, hP, hρ, ho, hsup, hc, hcard, _⟩ := hN S hS hext
  refine ⟨P, o, ρ, hP.two, hP.ortho, hρ, ho, fun x hx => (hsup x hx).symm, fun l => ?_⟩
  have h1 : ∑ l, (#(circ S o (P l) ρ) : ℝ) + 1 = #S := by exact_mod_cast hcard.symm
  have h2 := (upper_of_lower (p := p) (y := 0) (by omega) (by field_simp; ring) h1.le hc
    (by nlinarith [Nat.cast_nonneg (α := ℝ) #S])).1 l
  rw [card_circ]
  exact abs_of_bounds (y := p) (δ := ε / p) (Nat.cast_nonneg _) (hc l) h2
    (div_le_self hε.le (by linarith)) (by field_simp; exact le_rfl)

/-- **Maximizing sets in even dimension.** They consist of the center and points on `p` circles of
one radius about it in mutually orthogonal planes, each circle carrying `(1/p + o(1)) n` points. -/
theorem even_extremizers {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset (Site (2 * p)), N ≤ #S →
      (∀ S' : Finset (Site (2 * p)), #S' = #S → triangleCount S' ≤ triangleCount S) →
      ∃ (P : Fin p → Submodule ℝ (Site (2 * p))) (o : Site (2 * p)) (ρ : ℝ),
        (∀ l, Module.finrank ℝ (P l) = 2) ∧ (∀ l k, l ≠ k → P l ⟂ P k) ∧ 0 < ρ ∧ o ∈ S ∧
        (∀ x ∈ S, x = o ∨ ∃ l, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∧
        ∀ l, |(#{x ∈ S | x - o ∈ P l ∧ ‖x - o‖ = ρ} : ℝ) - 1 / p * #S| ≤ ε * #S := by
  obtain ⟨N, hN⟩ := even_shape False hp hε
  exact ⟨N, fun S hS h => hN S hS fun S' hS' => by simpa only [cnt_false] using h S' hS'⟩

lemma alpha_split {p : ℕ} (hp : 1 ≤ p) : (p : ℝ) * (alpha p / p) + (1 - alpha p) = 1 := by
  have : (p : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- **Maximizing sets in odd dimension.** They lie on `p` circles of one radius about a common
center in mutually orthogonal planes and on the perpendicular line through the center, without the
center.  With `α = alpha p = 2p²/(2p²+1)` each circle carries `(α/p + o(1)) n` points and the line
`(1 - α + o(1)) n`. -/
theorem odd_extremizers {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset (Site (2 * p + 1)), N ≤ #S →
      (∀ S' : Finset (Site (2 * p + 1)), #S' = #S → triangleCount S' ≤ triangleCount S) →
      ∃ (P : Fin p → Submodule ℝ (Site (2 * p + 1))) (W : Submodule ℝ (Site (2 * p + 1)))
        (o : Site (2 * p + 1)) (ρ : ℝ),
        (∀ l, Module.finrank ℝ (P l) = 2) ∧ (∀ l k, l ≠ k → P l ⟂ P k) ∧
        Module.finrank ℝ W = 1 ∧ (∀ l, P l ⟂ W) ∧ 0 < ρ ∧ o ∉ S ∧
        (∀ x ∈ S, (∃ l, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∨ x - o ∈ W) ∧
        (∀ l, |(#{x ∈ S | x - o ∈ P l ∧ ‖x - o‖ = ρ} : ℝ) - alpha p / p * #S| ≤ ε * #S) ∧
        |(#{x ∈ S | x - o ∈ W} : ℝ) - (1 - alpha p) * #S| ≤ ε * #S := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ : 0 < ε / p := by positivity
  have hE : Module.finrank ℝ (Site (2 * p + 1)) = 2 * p + 1 := by simp
  obtain ⟨N, hN⟩ := odd_center (Site (2 * p + 1)) hp hE hδ
  refine ⟨N, fun S hS hmax => ?_⟩
  obtain ⟨P, W, o, ρ, hP, hW, hPW, hρ, ho, hsup, hc, hl⟩ := hN S hS fun S' hS' => by
    simpa only [cnt_false] using hmax S' hS'
  have h1 : ∑ l, (#(circ S o (P l) ρ) : ℝ) + #(lin S o W) = #S := by
    exact_mod_cast support_card (arr_odd hE hP hW hPW hρ) hsup
  obtain ⟨h2, h3⟩ := upper_of_lower (p := p) hp (alpha_split hp) h1.le hc hl
  have h4 : ε / p ≤ ε := div_le_self hε.le hp'
  have h5 : (p : ℝ) * (ε / p) ≤ ε := by field_simp; exact le_rfl
  exact ⟨P, W, o, ρ, hP.two, hP.ortho, hW, hPW, hρ, ho, hsup,
    fun l => by rw [card_circ]; exact abs_of_bounds (Nat.cast_nonneg _) (hc l) (h2 l) h4 h5,
    abs_of_bounds (Nat.cast_nonneg _) hl h3 h4 h5⟩

/-! ### Stability -/

lemma stable_ord {d : ℕ} {S : Finset (Site d)} {a : ℝ}
    (h : a / 6 * (#S : ℝ) ^ 3 ≤ equalSidesCount S) : a * (#S : ℝ) ^ 3 ≤ ordCnt True S := by
  rw [ordCnt_eq, cnt_true]; push_cast; linarith

/-- **Concentration in odd dimension.** Sets with nearly the maximal number of counted triples,
even when midpoint triples are included in the count, have almost all their points on such circles
and line. -/
theorem odd_stability {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset (Site (2 * p + 1)), N ≤ #S →
      (alpha p ^ 2 - η) / 6 * (#S : ℝ) ^ 3 ≤ equalSidesCount S →
      ∃ (P : Fin p → Submodule ℝ (Site (2 * p + 1))) (W : Submodule ℝ (Site (2 * p + 1)))
        (o : Site (2 * p + 1)) (ρ : ℝ),
        (∀ l, Module.finrank ℝ (P l) = 2) ∧ (∀ l k, l ≠ k → P l ⟂ P k) ∧
        Module.finrank ℝ W = 1 ∧ (∀ l, P l ⟂ W) ∧ 0 < ρ ∧
        (∀ l, |(#{x ∈ S | x - o ∈ P l ∧ ‖x - o‖ = ρ} : ℝ) - alpha p / p * #S| ≤ ε * #S) ∧
        |(#{x ∈ S | x - o ∈ W} : ℝ) - (1 - alpha p) * #S| ≤ ε * #S := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ : 0 < ε / p := by positivity
  have hE : Module.finrank ℝ (Site (2 * p + 1)) = 2 * p + 1 := by simp
  obtain ⟨η, hη, N, hN⟩ := stability_odd (E := Site (2 * p + 1)) hp hE hδ
  refine ⟨η, hη, N, fun S hS h => ?_⟩
  obtain ⟨P, W, o, ρ, hP, hW, hPW, hρ, hc, hl⟩ := hN True S hS (stable_ord h)
  have h1 : ∑ l, (#(circ S o (P l) ρ) : ℝ) + #(lin S o W) ≤ #S := by
    have := card_split (arr_odd hE hP hW hPW hρ) S o
    exact_mod_cast (by omega : ∑ l, #(circ S o (P l) ρ) + #(lin S o W) ≤ #S)
  obtain ⟨h2, h3⟩ := upper_of_lower (p := p) hp (alpha_split hp) h1 hc hl
  have h4 : ε / p ≤ ε := div_le_self hε.le hp'
  have h5 : (p : ℝ) * (ε / p) ≤ ε := by field_simp; exact le_rfl
  exact ⟨P, W, o, ρ, hP.two, hP.ortho, hW, hPW, hρ,
    fun l => by rw [card_circ]; exact abs_of_bounds (Nat.cast_nonneg _) (hc l) (h2 l) h4 h5,
    abs_of_bounds (Nat.cast_nonneg _) hl h3 h4 h5⟩

/-- **Concentration in even dimension.** The circles of a nearly maximizing set have a common
center; among any three of them two have equal radii. -/
theorem even_stability {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset (Site (2 * p)), N ≤ #S →
      (1 - 1 / (p : ℝ) ^ 2 - η) / 6 * (#S : ℝ) ^ 3 ≤ equalSidesCount S →
      ∃ (P : Fin p → Submodule ℝ (Site (2 * p))) (o : Site (2 * p)) (ρ : Fin p → ℝ),
        (∀ l, Module.finrank ℝ (P l) = 2) ∧ (∀ l k, l ≠ k → P l ⟂ P k) ∧ (∀ l, 0 < ρ l) ∧
        (∀ l m k, l ≠ m → l ≠ k → m ≠ k → ρ l = ρ m ∨ ρ l = ρ k ∨ ρ m = ρ k) ∧
        ∀ l, |(#{x ∈ S | x - o ∈ P l ∧ ‖x - o‖ = ρ l} : ℝ) - 1 / p * #S| ≤ ε * #S := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ : 0 < ε / p := by positivity
  have hE : Module.finrank ℝ (Site (2 * p)) = 2 * p := by simp
  obtain ⟨η, hη, N, hN⟩ := stability_even (E := Site (2 * p)) hp hE hδ
  refine ⟨η, hη, N, fun S hS h => ?_⟩
  obtain ⟨P, o, ρ, hP, hρ, hc, hr⟩ := hN True S hS (stable_ord h)
  refine ⟨P, o, ρ, hP.two, hP.ortho, hρ, hr, fun l => ?_⟩
  have h1 : ∑ l, (#(circ S o (P l) (ρ l)) : ℝ) + 0 ≤ #S := by
    have := card_split (arr_even (by omega) hE hP hρ hr) S o
    rw [add_zero]
    exact_mod_cast (by omega : ∑ l, #(circ S o (P l) (ρ l)) ≤ #S)
  have h2 := (upper_of_lower (p := p) (y := 0) (by omega) (by field_simp; ring) h1 hc
    (by nlinarith [Nat.cast_nonneg (α := ℝ) #S])).1 l
  rw [card_circ]
  exact abs_of_bounds (y := p) (δ := ε / p) (Nat.cast_nonneg _) (hc l) h2
    (div_le_self hε.le (by linarith)) (by field_simp; exact le_rfl)

/-! ### Three dimensions -/

lemma alpha_one : alpha 1 = 2 / 3 := by unfold alpha; norm_num

lemma axis_eq {P W : Submodule ℝ (Site 3)} (hP : Module.finrank ℝ P = 2)
    (hW : Module.finrank ℝ W = 1) (hPW : P ⟂ W) : W = Pᗮ := by
  have h1 := Submodule.finrank_add_finrank_orthogonal P
  have h2 : Module.finrank ℝ (Site 3) = 3 := by simp
  exact Submodule.eq_of_le_of_finrank_le hPW.symm (by omega)

/-- **Maximizing sets in three dimensions** lie on a circle and its axis; the center is absent. -/
theorem three_dimensions_extremizers {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset (Site 3), N ≤ #S →
      (∀ S' : Finset (Site 3), #S' = #S → triangleCount S' ≤ triangleCount S) →
      ∃ (P : Submodule ℝ (Site 3)) (o : Site 3) (ρ : ℝ),
        Module.finrank ℝ P = 2 ∧ 0 < ρ ∧ o ∉ S ∧
        (∀ x ∈ S, (x - o ∈ P ∧ ‖x - o‖ = ρ) ∨ x - o ∈ Pᗮ) ∧
        |(#{x ∈ S | x - o ∈ P ∧ ‖x - o‖ = ρ} : ℝ) - 2 / 3 * #S| ≤ ε * #S ∧
        |(#{x ∈ S | x - o ∈ Pᗮ} : ℝ) - 1 / 3 * #S| ≤ ε * #S := by
  obtain ⟨N, hN⟩ := odd_extremizers (p := 1) le_rfl hε
  refine ⟨N, fun S hS hmax => ?_⟩
  obtain ⟨P, W, o, ρ, h1, _, h2, h3, h4, h5, h6, h7, h8⟩ := hN S hS hmax
  have hW : W = (P 0)ᗮ := axis_eq (h1 0) h2 (h3 0)
  rw [hW, alpha_one] at h8
  have h9 := h7 0
  rw [alpha_one] at h9
  refine ⟨P 0, o, ρ, h1 0, h4, h5, fun x hx => ?_, by simpa using h9, ?_⟩
  · rcases h6 x hx with ⟨l, hl⟩ | h
    · rw [Subsingleton.elim l 0] at hl; exact Or.inl hl
    · exact Or.inr (hW ▸ h)
  · have e : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
    rw [e] at h8; exact h8

/-- **Concentration in three dimensions.** If `I(S) ≥ (2/27 - o(1)) n³`, some circle contains
`(2/3 + o(1)) n` points and its axis `(1/3 + o(1)) n` points. -/
theorem three_dimensions_stability {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset (Site 3), N ≤ #S →
      (2 / 27 - η) * (#S : ℝ) ^ 3 ≤ triangleCount S →
      ∃ (P : Submodule ℝ (Site 3)) (o : Site 3) (ρ : ℝ), Module.finrank ℝ P = 2 ∧ 0 < ρ ∧
        |(#{x ∈ S | x - o ∈ P ∧ ‖x - o‖ = ρ} : ℝ) - 2 / 3 * #S| ≤ ε * #S ∧
        |(#{x ∈ S | x - o ∈ Pᗮ} : ℝ) - 1 / 3 * #S| ≤ ε * #S := by
  obtain ⟨η, hη, N, hN⟩ := odd_stability (p := 1) le_rfl hε
  refine ⟨η / 6, by positivity, N, fun S hS h => ?_⟩
  have h0 : (triangleCount S : ℝ) ≤ equalSidesCount S := by
    have := (cnt_true_le S).1
    rw [cnt_false, cnt_true] at this; exact_mod_cast this
  obtain ⟨P, W, o, ρ, h1, _, h2, h3, h4, h7, h8⟩ := hN S hS (by
    rw [alpha_one]
    refine le_trans (le_of_eq ?_) (h.trans h0)
    ring)
  have hW : W = (P 0)ᗮ := axis_eq (h1 0) h2 (h3 0)
  rw [hW, alpha_one] at h8
  have h9 := h7 0
  rw [alpha_one] at h9
  refine ⟨P 0, o, ρ, h1 0, h4, by simpa using h9, ?_⟩
  have e : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  rw [e] at h8; exact h8

/-! ### Limiting fractions -/

lemma tendsto_fraction {F : ℕ → ℕ} {θ K : ℝ} {N : ℕ}
    (h : ∀ n ≥ N, |6 * (F n : ℝ) - θ * (n : ℝ) ^ 3| ≤ K * (n : ℝ) ^ 2) :
    Tendsto (fun n => (F n : ℝ) / (n.choose 3 : ℝ)) atTop (𝓝 θ) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => 6 * (F n : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 θ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (by simpa using hinv.const_mul K)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast le_of_max_le_right hn
    have e : 6 * (F n : ℝ) / (n : ℝ) ^ 3 - θ = (6 * F n - θ * (n : ℝ) ^ 3) / (n : ℝ) ^ 3 := by
      field_simp
    rw [Real.dist_eq, e, abs_div, abs_of_pos (pow_pos hn0 3), div_le_iff₀ (pow_pos hn0 3)]
    refine (h n (le_of_max_le_left hn)).trans (le_of_eq ?_)
    field_simp
  have h2 : Tendsto (fun n : ℕ => 6 * (n.choose 3 : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹) * (1 - 2 * (n : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa using (hinv.const_sub 1).mul ((hinv.const_mul 2).const_sub 1)
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h4 : (n : ℝ) * ((n - 1) * (n - 2)) = 6 * (n.choose 3 : ℝ) := by
      exact_mod_cast choose_three_int n
    rw [← h4]; field_simp
  have h5 := h1.div h2 one_ne_zero
  rw [div_one] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  change 6 * (F n : ℝ) / (n : ℝ) ^ 3 / (6 * (n.choose 3 : ℝ) / (n : ℝ) ^ 3) = _
  rw [div_div_div_cancel_right₀ (pow_ne_zero 3 hn0), mul_div_mul_left _ _ (by norm_num)]

lemma choose_real (n : ℕ) : 6 * (n.choose 3 : ℝ) = (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 2 * n := by
  have h4 : (n : ℝ) * ((n - 1) * (n - 2)) = 6 * (n.choose 3 : ℝ) := by
    exact_mod_cast choose_three_int n
  rw [← h4]; ring

lemma even_bound {p : ℕ} (hp : 2 ≤ p) : ∃ (K : ℝ) (N : ℕ), ∀ n ≥ N,
    |6 * (maxTriangles (2 * p) n : ℝ) - (1 - 1 / (p : ℝ) ^ 2) * (n : ℝ) ^ 3| ≤
      K * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := even_dimensions hp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨30 + 6 * p + p, max N 1, fun n hn => ?_⟩
  obtain ⟨L, hL, hF⟩ := hN n (le_of_max_le_left hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  obtain ⟨⟨c, hc, hcL⟩, hmin⟩ := hL
  have hcR : ∑ i, (c i : ℝ) = n - 1 := by
    have : ∑ i, (c i : ℝ) + 1 = n := by exact_mod_cast hc
    linarith
  have h1 := even_lower False c
  simp only [BB, ite_false] at h1
  rw [hcL, hcR] at h1
  obtain ⟨c', hc', h2⟩ := even_upper False (p := p) (by omega) (n - 1)
  simp only [BB, ite_false] at h2
  have h3 : (L : ℝ) ≤ ((∑ i, B₀ (c' i) : ℤ) : ℝ) := by
    exact_mod_cast hmin ⟨c', by have := le_of_max_le_right hn; omega, rfl⟩
  have hF' : 6 * (maxTriangles (2 * p) n : ℝ) = 6 * (n.choose 3 : ℝ) - 6 * L := by
    have : (maxTriangles (2 * p) n : ℝ) = (n.choose 3 : ℝ) - L := by exact_mod_cast hF
    rw [this]; ring
  rw [hF', choose_real]
  have hN1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [Nat.cast_sub (le_of_max_le_right hn)]; ring
  rw [hN1] at h2
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hq0 : (0 : ℝ) < 1 / (p : ℝ) ^ 2 := by positivity
  have hq1 : 1 / (p : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hr1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have e1 : ((n : ℝ) - 1) ^ 3 / (p : ℝ) ^ 2 =
      1 / (p : ℝ) ^ 2 * (n : ℝ) ^ 3 - 1 / (p : ℝ) ^ 2 * (3 * (n : ℝ) ^ 2 - 3 * n + 1) := by ring
  have e2 : p * (((n : ℝ) - 1) / p + 1) ^ 3 ≤
      1 / (p : ℝ) ^ 2 * (n : ℝ) ^ 3 + 3 * (1 / (p : ℝ) * (n : ℝ) ^ 2) + 3 * n + p := by
    have h5 : p * (((n : ℝ) - 1) / p + 1) ^ 3 ≤ p * ((n : ℝ) / p + 1) ^ 3 := by
      have : 0 ≤ ((n : ℝ) - 1) / p := div_nonneg (by linarith) (by linarith)
      gcongr; linarith
    refine h5.trans (le_of_eq ?_)
    field_simp; ring
  have h6 : 1 / (p : ℝ) ^ 2 * (3 * (n : ℝ) ^ 2 - 3 * n + 1) ≤ 1 * (3 * (n : ℝ) ^ 2 - 3 * n + 1) :=
    mul_le_mul_of_nonneg_right hq1 (by nlinarith)
  have h7 : 1 / (p : ℝ) * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hr1 (by positivity)
  have h8 : (p : ℝ) * 1 ≤ p * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [e1] at h1
  rw [abs_le]
  constructor <;> nlinarith

lemma odd_bound {p : ℕ} (hp : 1 ≤ p) : ∃ (K : ℝ) (N : ℕ), ∀ n ≥ N,
    |6 * (maxTriangles (2 * p + 1) n : ℝ) - alpha p ^ 2 * (n : ℝ) ^ 3| ≤ K * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := odd_dimensions hp
  refine ⟨3 * (p : ℝ) ^ 2 + 20, max N 1, fun n hn => ?_⟩
  obtain ⟨L, hL, hF⟩ := hN n (le_of_max_le_left hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  obtain ⟨⟨c, m, hc, hcL⟩, hmin⟩ := hL
  have h1 := odd_lower hp c m (n := n) (by exact_mod_cast hc)
  have hcL' : oddLoss c m = L := hcL
  rw [hcL'] at h1
  obtain ⟨c', m', hc', _, h2⟩ := odd_upper hp n
  have h3 : (L : ℝ) ≤ oddLoss c' m' := Int.cast_le.2 (hmin ⟨c', m', hc', rfl⟩)
  have hF' : 6 * (maxTriangles (2 * p + 1) n : ℝ) = 6 * (n.choose 3 : ℝ) - 6 * L := by
    have : (maxTriangles (2 * p + 1) n : ℝ) = (n.choose 3 : ℝ) - L := by exact_mod_cast hF
    rw [this]; ring
  rw [hF', choose_real]
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h4 : 0 ≤ (alpha p * n - ∑ i, (c i : ℝ)) ^ 2 * n := by positivity
  have h5 : (3 * (p : ℝ) ^ 2 + 14) * n ≤ (3 * (p : ℝ) ^ 2 + 14) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

/-- In even dimension the limiting fraction of all triples is `1 - 1 / p²`. -/
theorem even_limit {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun n => (maxTriangles (2 * p) n : ℝ) / (n.choose 3 : ℝ)) atTop
      (𝓝 (1 - 1 / (p : ℝ) ^ 2)) := by
  obtain ⟨K, N, h⟩ := even_bound hp
  exact tendsto_fraction h

/-- In odd dimension the limiting fraction of all triples is `(2p² / (2p² + 1))²`. -/
theorem odd_limit {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n => (maxTriangles (2 * p + 1) n : ℝ) / (n.choose 3 : ℝ)) atTop
      (𝓝 ((2 * (p : ℝ) ^ 2 / (2 * (p : ℝ) ^ 2 + 1)) ^ 2)) := by
  obtain ⟨K, N, h⟩ := odd_bound hp
  exact tendsto_fraction h

/-! ### The bounded search and quasipolynomials -/

/-- In even dimension the sizes of a minimizing tuple differ by at most `2` for large `n`; the
written argument gives `6`. -/
theorem even_search_region {p : ℕ} (hp : 2 ≤ p) : ∃ N, ∀ n ≥ N, ∀ c : Fin p → ℕ,
    ∑ i, c i + 1 = n →
    (∀ c' : Fin p → ℕ, ∑ i, c' i + 1 = n → ∑ i, B₀ (c i) ≤ ∑ i, B₀ (c' i)) →
    ∀ i j, c i ≤ c j + 2 :=
  even_min_spread (by omega)

/-- In odd dimension the circle sizes of a minimizing tuple differ by at most `2` for large `n`
(the written argument gives `6`), and `|m - n / (2p² + 1)| ≤ 6p + 6`. -/
theorem odd_search_region {p : ℕ} (hp : 1 ≤ p) : ∃ N, ∀ n ≥ N, ∀ (c : Fin p → ℕ) (m : ℕ),
    ∑ i, c i + m = n →
    (∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ i, c' i + m' = n → oddLoss c m ≤ oddLoss c' m') →
    (∀ i j, c i ≤ c j + 2) ∧ |(m : ℝ) - n / (2 * (p : ℝ) ^ 2 + 1)| ≤ 6 * (p : ℝ) + 6 := by
  obtain ⟨N, hN⟩ := odd_min_shape hp 0
  refine ⟨N, fun n hn c m hc hmin => ?_⟩
  obtain ⟨_, h1, h2⟩ := hN n hn c m hc hmin
  refine ⟨h1, ?_⟩
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h3 : ∑ i, (c i : ℝ) ≤ p * (2 * p * m + 9) := by
    have := sum_le_card_nsmul univ (fun k => (c k : ℝ)) (2 * p * m + 9) fun k _ => by
      exact_mod_cast (h2 k).1
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have h4 : (p : ℝ) * (2 * p * m - 6 * p - 5) ≤ ∑ i, (c i : ℝ) := by
    have := card_nsmul_le_sum univ (fun k => (c k : ℝ)) (2 * p * (m : ℝ) - 6 * p - 5)
      fun k _ => by
        have h5 : 2 * (p : ℝ) * m ≤ c k + 6 * p + 5 := by exact_mod_cast (h2 k).2
        linarith
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hcR : ∑ i, (c i : ℝ) + m = n := by exact_mod_cast hc
  have hD : (0 : ℝ) < 2 * (p : ℝ) ^ 2 + 1 := by positivity
  have e : (m : ℝ) - n / (2 * (p : ℝ) ^ 2 + 1) =
      ((2 * (p : ℝ) ^ 2 + 1) * m - n) / (2 * (p : ℝ) ^ 2 + 1) := by field_simp
  rw [e, abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
  constructor <;> nlinarith

open Polynomial in
/-- The polynomial `C(X,3)`. -/
noncomputable def chooseThree : ℚ[X] := C (1 / 6) * (X * ((X - 1) * (X - 2)))

lemma chooseThree_eval (n : ℕ) : chooseThree.eval (n : ℚ) = (n.choose 3 : ℚ) := by
  have h : (n : ℚ) * ((n - 1) * (n - 2)) = 6 * (n.choose 3 : ℚ) := by
    exact_mod_cast choose_three_int n
  simp only [chooseThree, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_ofNat]
  linarith

/-- In dimension `2p` the maximum is eventually a quasipolynomial with period dividing `6p`. -/
theorem even_quasipolynomial {p : ℕ} (hp : 2 ≤ p) :
    ∃ (Q : ℕ → Polynomial ℚ) (N : ℕ), ∀ n ≥ N,
      (maxTriangles (2 * p) n : ℚ) = (Q (n % (6 * p))).eval (n : ℚ) := by
  obtain ⟨N₁, h1⟩ := even_dimensions hp
  obtain ⟨Q, N₂, h2⟩ := even_quasi (p := p) (by omega)
  refine ⟨fun r => chooseThree - Q r, max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨L, hL, h3⟩ := h1 n (le_of_max_le_left hn)
  have h4 := h2 n (le_of_max_le_right hn) L hL
  rw [Polynomial.eval_sub, chooseThree_eval, ← h4]
  exact_mod_cast h3

/-- In dimension `2p + 1` the maximum is eventually a quasipolynomial with period dividing
`6(2p² + 1)`. -/
theorem odd_quasipolynomial {p : ℕ} (hp : 1 ≤ p) :
    ∃ (Q : ℕ → Polynomial ℚ) (N : ℕ), ∀ n ≥ N,
      (maxTriangles (2 * p + 1) n : ℚ) = (Q (n % (6 * (2 * p ^ 2 + 1)))).eval (n : ℚ) := by
  obtain ⟨N₁, h1⟩ := odd_dimensions hp
  obtain ⟨Q, N₂, h2⟩ := odd_quasi (p := p) hp
  refine ⟨fun r => chooseThree - Q r, max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨L, hL, h3⟩ := h1 n (le_of_max_le_left hn)
  have h4 := h2 n (le_of_max_le_right hn) L hL
  rw [Polynomial.eval_sub, chooseThree_eval, ← h4]
  exact_mod_cast h3

/-! ### Counting collinear midpoint triples as well -/

/-- **Even dimension, midpoint triples counted.** The formula holds with `B` in place of `B₀`. -/
theorem even_dimensions_midpoints {p : ℕ} (hp : 2 ≤ p) : ∃ N, ∀ n ≥ N, ∃ L : ℤ,
    IsLeast {L | ∃ c : Fin p → ℕ, ∑ i, c i + 1 = n ∧ ∑ i, B (c i) = L} L ∧
      (maxEqualSides (2 * p) n : ℤ) = (n.choose 3 : ℤ) - L := by
  obtain ⟨N, hN⟩ := even_value (Site (2 * p)) hp (by simp) True
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨L, hL⟩ := sums_least (p := p) (by omega) (le_of_max_le_right hn) B
  have h := hN n (le_of_max_le_left hn) L (by simp only [BB, ite_true]; exact hL)
  have hm := maxEqualSides_isGreatest (d := 2 * p) (by omega) n
  simp only [← cnt_true] at hm
  exact ⟨L, hL, max_eq_of_isGreatest hm h⟩

/-- **Odd dimension, midpoint triples counted.** For large `n` the maximum is strictly larger than
the value of the formula in `odd_dimensions`. -/
theorem odd_dimensions_midpoints {p : ℕ} (hp : 1 ≤ p) : ∃ N, ∀ n ≥ N, ∃ L : ℤ,
    IsLeast {L | ∃ (c : Fin p → ℕ) (m : ℕ), ∑ i, c i + m = n ∧
      (∑ i, B (c i)) + (m.choose 3 : ℤ) + (∑ i, (c i : ℤ)) * ((m.choose 2 : ℤ) - J m) = L} L ∧
      (n.choose 3 : ℤ) - L < maxEqualSides (2 * p + 1) n := by
  obtain ⟨N, hN⟩ := odd_strict (Site (2 * p + 1)) hp (by simp)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨L, hL⟩ := oddLosses_least p n
  obtain ⟨S, hS, h⟩ := hN n hn L hL
  have hm := (maxEqualSides_isGreatest (d := 2 * p + 1) (by omega) n).2 ⟨S, hS, rfl⟩
  rw [cnt_true] at h
  exact ⟨L, hL, h.trans_le (Nat.cast_le.2 hm)⟩

/-- **Even dimension, midpoint triples counted.** Maximizing sets have the same structure. -/
theorem even_extremizers_midpoints {p : ℕ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset (Site (2 * p)), N ≤ #S →
      (∀ S' : Finset (Site (2 * p)), #S' = #S → equalSidesCount S' ≤ equalSidesCount S) →
      ∃ (P : Fin p → Submodule ℝ (Site (2 * p))) (o : Site (2 * p)) (ρ : ℝ),
        (∀ l, Module.finrank ℝ (P l) = 2) ∧ (∀ l k, l ≠ k → P l ⟂ P k) ∧ 0 < ρ ∧ o ∈ S ∧
        (∀ x ∈ S, x = o ∨ ∃ l, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∧
        ∀ l, |(#{x ∈ S | x - o ∈ P l ∧ ‖x - o‖ = ρ} : ℝ) - 1 / p * #S| ≤ ε * #S := by
  obtain ⟨N, hN⟩ := even_shape True hp hε
  exact ⟨N, fun S hS h => hN S hS fun S' hS' => by simpa only [cnt_true] using h S' hS'⟩

/-- **Odd dimension, midpoint triples counted.** Maximizing sets lie on the same support in the
same proportions; nothing is claimed about the center. -/
theorem odd_extremizers_midpoints {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset (Site (2 * p + 1)), N ≤ #S →
      (∀ S' : Finset (Site (2 * p + 1)), #S' = #S → equalSidesCount S' ≤ equalSidesCount S) →
      ∃ (P : Fin p → Submodule ℝ (Site (2 * p + 1))) (W : Submodule ℝ (Site (2 * p + 1)))
        (o : Site (2 * p + 1)) (ρ : ℝ),
        (∀ l, Module.finrank ℝ (P l) = 2) ∧ (∀ l k, l ≠ k → P l ⟂ P k) ∧
        Module.finrank ℝ W = 1 ∧ (∀ l, P l ⟂ W) ∧ 0 < ρ ∧
        (∀ x ∈ S, (∃ l, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∨ x - o ∈ W) ∧
        (∀ l, |(#{x ∈ S | x - o ∈ P l ∧ ‖x - o‖ = ρ} : ℝ) - alpha p / p * #S| ≤ ε * #S) ∧
        |(#{x ∈ S | x - o ∈ W} : ℝ) - (1 - alpha p) * #S| ≤ ε * #S := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hδ : 0 < ε / p := by positivity
  have hE : Module.finrank ℝ (Site (2 * p + 1)) = 2 * p + 1 := by simp
  obtain ⟨N, hN⟩ := odd_structure (Site (2 * p + 1)) hp hE True hδ
  refine ⟨N, fun S hS hmax => ?_⟩
  obtain ⟨P, W, o, ρ, hP, hW, hPW, hρ, hsup, hc, hl⟩ := hN S hS fun S' hS' => by
    simpa only [cnt_true] using hmax S' hS'
  have h1 : ∑ l, (#(circ S o (P l) ρ) : ℝ) + #(lin S o W) = #S := by
    exact_mod_cast support_card (arr_odd hE hP hW hPW hρ) hsup
  obtain ⟨h2, h3⟩ := upper_of_lower (p := p) hp (alpha_split hp) h1.le hc hl
  have h4 : ε / p ≤ ε := div_le_self hε.le hp'
  have h5 : (p : ℝ) * (ε / p) ≤ ε := by field_simp; exact le_rfl
  exact ⟨P, W, o, ρ, hP.two, hP.ortho, hW, hPW, hρ, hsup,
    fun l => by rw [card_circ]; exact abs_of_bounds (Nat.cast_nonneg _) (hc l) (h2 l) h4 h5,
    abs_of_bounds (Nat.cast_nonneg _) hl h3 h4 h5⟩

lemma max_close {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : maxTriangles d n ≤ maxEqualSides d n ∧
    maxEqualSides d n ≤ maxTriangles d n + n ^ 2 := by
  have h1 := maxTriangles_isGreatest hd n
  have h2 := maxEqualSides_isGreatest hd n
  constructor
  · obtain ⟨S, hS, h⟩ := h1.1
    have h3 := (cnt_true_le S).1
    rw [cnt_false, cnt_true, h] at h3
    exact h3.trans (h2.2 ⟨S, hS, rfl⟩)
  · obtain ⟨S, hS, h⟩ := h2.1
    have h3 := (cnt_true_le S).2
    rw [cnt_false, cnt_true, h, hS] at h3
    exact h3.trans (Nat.add_le_add_right (h1.2 ⟨S, hS, rfl⟩) _)

lemma bound_midpoints {d : ℕ} (hd : 1 ≤ d) {θ K : ℝ} {n : ℕ}
    (h : |6 * (maxTriangles d n : ℝ) - θ * (n : ℝ) ^ 3| ≤ K * (n : ℝ) ^ 2) :
    |6 * (maxEqualSides d n : ℝ) - θ * (n : ℝ) ^ 3| ≤ (K + 6) * (n : ℝ) ^ 2 := by
  have h1 : (maxTriangles d n : ℝ) ≤ maxEqualSides d n := by exact_mod_cast (max_close hd n).1
  have h2 : (maxEqualSides d n : ℝ) ≤ maxTriangles d n + (n : ℝ) ^ 2 := by
    exact_mod_cast (max_close hd n).2
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The limiting fraction in even dimension is unchanged when midpoint triples count. -/
theorem even_limit_midpoints {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun n => (maxEqualSides (2 * p) n : ℝ) / (n.choose 3 : ℝ)) atTop
      (𝓝 (1 - 1 / (p : ℝ) ^ 2)) := by
  obtain ⟨K, N, h⟩ := even_bound hp
  exact tendsto_fraction fun n hn => bound_midpoints (by omega) (h n hn)

/-- The limiting fraction in odd dimension is unchanged when midpoint triples count. -/
theorem odd_limit_midpoints {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n => (maxEqualSides (2 * p + 1) n : ℝ) / (n.choose 3 : ℝ)) atTop
      (𝓝 ((2 * (p : ℝ) ^ 2 / (2 * (p : ℝ) ^ 2 + 1)) ^ 2)) := by
  obtain ⟨K, N, h⟩ := odd_bound hp
  exact tendsto_fraction fun n hn => bound_midpoints (by omega) (h n hn)

/-! ### The sizes occurring in maximizing sets, and regular polygons -/

/-- **Circle sizes of maximizing sets, even dimension.** For large `n` the numbers of points of a
maximizing set on its `p` circles form a minimizing tuple of the formula in `even_dimensions`;
in particular they differ by at most `2`. -/
theorem even_extremizer_sizes {p : ℕ} (hp : 2 ≤ p) :
    ∃ N : ℕ, ∀ S : Finset (Site (2 * p)), N ≤ #S →
      (∀ S' : Finset (Site (2 * p)), #S' = #S → triangleCount S' ≤ triangleCount S) →
      ∃ (P : Fin p → Submodule ℝ (Site (2 * p))) (o : Site (2 * p)) (ρ : ℝ) (c : Fin p → ℕ),
        (∀ l, Module.finrank ℝ (P l) = 2) ∧ (∀ l k, l ≠ k → P l ⟂ P k) ∧ 0 < ρ ∧ o ∈ S ∧
        (∀ x ∈ S, x = o ∨ ∃ l, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∧
        (∀ l, #{x ∈ S | x - o ∈ P l ∧ ‖x - o‖ = ρ} = c l) ∧ ∑ l, c l + 1 = #S ∧
        (∀ c' : Fin p → ℕ, ∑ l, c' l + 1 = #S → ∑ l, B₀ (c l) ≤ ∑ l, B₀ (c' l)) ∧
        ∀ l k, c l ≤ c k + 2 := by
  obtain ⟨N₁, hN₁⟩ := even_structure (Site (2 * p)) hp (by simp) False one_pos
  obtain ⟨N₂, hN₂⟩ := even_search_region hp
  refine ⟨max N₁ N₂, fun S hS hmax => ?_⟩
  have hext : IsExt False S := fun S' hS' => by simpa only [cnt_false] using hmax S' hS'
  obtain ⟨P, o, ρ, hP, hρ, ho, hsup, _, hcard, hloss⟩ := hN₁ S (le_of_max_le_left hS) hext
  have hmin : ∀ c' : Fin p → ℕ, ∑ l, c' l + 1 = #S →
      ∑ l, B₀ #(circ S o (P l) ρ) ≤ ∑ l, B₀ (c' l) := by
    intro c' hc'
    obtain ⟨S', h1, h2⟩ := even_build (E := Site (2 * p)) (by omega) (by simp) False c'
    have h3 : (nc False S S S : ℤ) ≤ nc False S' S' S' := by
      exact_mod_cast hext.nc_le (h1.trans hc')
    simp only [BB, ite_false] at h2 hloss
    linarith
  exact ⟨P, o, ρ, fun l => #(circ S o (P l) ρ), hP.two, hP.ortho, hρ, ho,
    fun x hx => (hsup x hx).symm, fun l => card_circ S o (P l) ρ, hcard.symm, hmin,
    hN₂ #S (le_of_max_le_right hS) _ hcard.symm hmin⟩

/-- **Sizes of maximizing sets, odd dimension.** For large `n` the numbers of points of a
maximizing set on its `p` circles and on the line minimize the loss in `odd_dimensions`; in
particular the circle sizes differ by at most `2`. -/
theorem odd_extremizer_sizes {p : ℕ} (hp : 1 ≤ p) :
    ∃ N : ℕ, ∀ S : Finset (Site (2 * p + 1)), N ≤ #S →
      (∀ S' : Finset (Site (2 * p + 1)), #S' = #S → triangleCount S' ≤ triangleCount S) →
      ∃ (P : Fin p → Submodule ℝ (Site (2 * p + 1))) (W : Submodule ℝ (Site (2 * p + 1)))
        (o : Site (2 * p + 1)) (ρ : ℝ) (c : Fin p → ℕ) (m : ℕ),
        (∀ l, Module.finrank ℝ (P l) = 2) ∧ (∀ l k, l ≠ k → P l ⟂ P k) ∧
        Module.finrank ℝ W = 1 ∧ (∀ l, P l ⟂ W) ∧ 0 < ρ ∧ o ∉ S ∧
        (∀ x ∈ S, (∃ l, x - o ∈ P l ∧ ‖x - o‖ = ρ) ∨ x - o ∈ W) ∧
        (∀ l, #{x ∈ S | x - o ∈ P l ∧ ‖x - o‖ = ρ} = c l) ∧ #{x ∈ S | x - o ∈ W} = m ∧
        ∑ l, c l + m = #S ∧
        (∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ l, c' l + m' = #S → oddLoss c m ≤ oddLoss c' m') ∧
        (∀ l k, c l ≤ c k + 2) ∧ |(m : ℝ) - #S / (2 * (p : ℝ) ^ 2 + 1)| ≤ 6 * (p : ℝ) + 6 := by
  have hE : Module.finrank ℝ (Site (2 * p + 1)) = 2 * p + 1 := by simp
  obtain ⟨N₁, hN₁⟩ := odd_center (Site (2 * p + 1)) hp hE one_pos
  obtain ⟨N₂, hN₂⟩ := odd_search_region hp
  obtain ⟨N₃, hN₃⟩ := odd_min_large hp 4
  refine ⟨max N₁ (max N₂ N₃), fun S hS hmax => ?_⟩
  simp only [max_le_iff] at hS
  have hext : IsExt False S := fun S' hS' => by simpa only [cnt_false] using hmax S' hS'
  obtain ⟨P, W, o, ρ, hP, hW, hPW, hρ, ho, hsup, _, _⟩ := hN₁ S hS.1 hext
  have hcard := support_card (arr_odd hE hP hW hPW hρ) hsup
  have hloss := odd_loss_ge hE hP hW hPW hρ False hsup
  rw [nc_line hW.le lin_on, ite_eq_right ho] at hloss
  obtain ⟨L, hL⟩ := oddLosses_least p #S
  obtain ⟨c₀, m₀, hc₀, hL₀, hmin₀⟩ := isLeast_odd hL
  obtain ⟨S', h1, h2, _⟩ := odd_build hE c₀ (hN₃ #S hS.2.2 c₀ m₀ hc₀ hmin₀).2
  have h3 : (nc False S S S : ℤ) ≤ nc False S' S' S' := by
    exact_mod_cast hext.nc_le (h1.trans hc₀)
  have hmin : ∀ (c' : Fin p → ℕ) (m' : ℕ), ∑ l, c' l + m' = #S →
      oddLoss (fun l => #(circ S o (P l) ρ)) #(lin S o W) ≤ oddLoss c' m' := by
    intro c' m' hc'
    have h4 := hmin₀ c' m' hc'
    have h5 := h2 False
    linarith
  obtain ⟨h6, h7⟩ := hN₂ #S hS.2.1 _ _ hcard hmin
  exact ⟨P, W, o, ρ, fun l => #(circ S o (P l) ρ), #(lin S o W), hP.two, hP.ortho, hW, hPW, hρ,
    ho, hsup, fun l => card_circ S o (P l) ρ, by unfold lin; congr, hcard, hmin, h6, h7⟩

section Polygons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma count_of_rr (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) {X : Finset Circle}
    (h : 6 * T #X ≤ 3 * ((∑ x ∈ X, rr X x : ℕ) : ℤ) - 2 * (EE X : ℤ)) :
    (triangleCount (X.image (cpt φ o ρ)) : ℤ) = T #X := by
  have h1 := nc_circle (P := ⊤) (fun _ => Submodule.mem_top) False o hρ (φ := φ) X
  have h2 := cnt_add_nc False (X.image (cpt φ o ρ))
  rw [card_image_of_injective _ (cpt_injective φ o hρ), h1, cnt_false] at h2
  have h3 := circle_upper X
  linarith

/-- The regular `c`-gon attains the maximum `T c` of `circle_max` unless `6 ∣ c`.  Here
`cpt φ o ρ` parametrizes the circle of radius `ρ` about `o` in the plane `φ(ℂ)`, and `gon c` is the
set of `c`-th roots of unity. -/
theorem regular_polygon_count (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) {c : ℕ}
    (hc : c % 6 ≠ 0) : (triangleCount ((gon c).image (cpt φ o ρ)) : ℤ) = T c := by
  have hn0 : c ≠ 0 := by rintro rfl; simp at hc
  have hcard := card_gon hn0
  have hr : ∀ x ∈ gon c, 2 * ((c - 1) / 2) ≤ rr (gon c) x := by
    intro x hx
    have h1 : #(gon c \ {x, -x}) ≤ rr (gon c) x := by
      refine card_le_card fun y hy => ?_
      obtain ⟨h4, h5⟩ := mem_sdiff.1 hy
      refine mem_filter.2 ⟨h4, gon_refl hn0 hx h4, fun h => h5 ?_⟩
      simpa using sq_eq_sq_circle.1 h
    have h2 := le_card_sdiff ({x, -x} : Finset Circle) (gon c)
    have h3 : #({x, -x} : Finset Circle) ≤ 2 := card_le_two
    obtain ⟨k, hk⟩ := rr_even (gon c) x
    omega
  have h4 := sum_rr_ge hr
  rw [hcard] at h4
  have h5 : ((c * (2 * ((c - 1) / 2)) : ℕ) : ℤ) ≤ _ := Nat.cast_le.2 h4
  have e : ((c : ℤ) - 1) / 2 = ((c - 1) / 2 : ℕ) := by omega
  have key := count_of_rr φ o hρ (X := gon c)
  rw [hcard] at key
  refine key ?_
  unfold T
  rw [e]
  push_cast at h5 ⊢
  split_ifs with h6
  · have h7 : (EE (gon c) : ℤ) ≤ 2 * c := by
      have := EE_le (gon c); rw [hcard] at this; exact_mod_cast this
    have e2 : 3 * (2 * (c : ℤ) / 3) = 2 * c := by omega
    linarith
  · have hE : EE (gon c) = 0 := by
      refine EE_zero (n := c) (by omega) fun x hx y hy _ => ?_
      rw [(mem_gon hn0).1 hx, (mem_gon hn0).1 hy]
    rw [hE]; push_cast; linarith

/-- When `6 ∣ c` and `c > 0`, deleting a vertex of the regular `(c + 1)`-gon attains `T c`. -/
theorem deleted_polygon_count (φ : ℂ →ₗᵢ[ℝ] E) (o : E) {ρ : ℝ} (hρ : 0 < ρ) {c : ℕ}
    (hc : c % 6 = 0) (hc0 : 0 < c) :
    (triangleCount (((gon (c + 1)).erase 1).image (cpt φ o ρ)) : ℤ) = T c := by
  have hn0 : c + 1 ≠ 0 := by omega
  have hno : Odd (c + 1) := Nat.odd_iff.2 (by omega)
  have h1 : (1 : Circle) ∈ gon (c + 1) := (mem_gon hn0).2 (one_pow _)
  have hcard : #((gon (c + 1)).erase 1) = c := by rw [card_erase_of_mem h1, card_gon hn0]; omega
  have hr : ∀ x ∈ (gon (c + 1)).erase 1, c - 2 ≤ rr ((gon (c + 1)).erase 1) x := by
    intro x hx
    obtain ⟨hx1, hx⟩ := mem_erase.1 hx
    have h4 : #((gon (c + 1)) \ {1, x, x ^ 2}) ≤ rr ((gon (c + 1)).erase 1) x := by
      refine card_le_card fun y hy => ?_
      obtain ⟨h5, h6⟩ := mem_sdiff.1 hy
      simp only [mem_insert, mem_singleton, not_or] at h6
      exact mem_filter.2 ⟨mem_erase.2 ⟨h6.1, h5⟩, mem_erase.2 ⟨fun h => h6.2.2
        (mul_inv_eq_one.1 h).symm, gon_refl hn0 hx h5⟩, gon_sq hno hx h5 h6.2.1⟩
    have h5 := le_card_sdiff ({1, x, x ^ 2} : Finset Circle) (gon (c + 1))
    have h6 : #({1, x, x ^ 2} : Finset Circle) ≤ 3 := card_le_three
    rw [card_gon hn0] at h5
    omega
  have hE : EE ((gon (c + 1)).erase 1) = 0 :=
    EE_zero (n := c + 1) (by omega) fun x hx y hy _ => by
      rw [(mem_gon hn0).1 (mem_of_mem_erase hx), (mem_gon hn0).1 (mem_of_mem_erase hy)]
  have h4 := sum_rr_ge hr
  rw [hcard] at h4
  have h5 : ((c * (c - 2) : ℕ) : ℤ) ≤ _ := Nat.cast_le.2 h4
  have key := count_of_rr φ o hρ (X := (gon (c + 1)).erase 1)
  rw [hcard] at key
  refine key ?_
  obtain ⟨k, hk⟩ : ∃ k, c = 2 * (k + 1) := ⟨c / 2 - 1, by omega⟩
  have e1 : ((c : ℤ) - 1) / 2 = k := by omega
  have e2 : c - 2 = 2 * k := by omega
  unfold T
  rw [ite_eq_right (by omega), e1, hE]
  rw [e2] at h5
  push_cast at h5 ⊢; linarith

end Polygons

end ErdosPurdyIsoscelesTriangles
