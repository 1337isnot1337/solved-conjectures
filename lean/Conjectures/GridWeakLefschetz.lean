import Conjectures.GridWeakLefschetz.Core
import Conjectures.GridWeakLefschetz.NormalForm
import Conjectures.GridWeakLefschetz.Generic
import Conjectures.GridWeakLefschetz.Example
import Conjectures.GridWeakLefschetz.Matching

/-!
# Nonsquare grids fail the weak Lefschetz property

Let `X` be an `a × b` grid on a smooth quadric in projective three-space over a field `K` of
characteristic zero, with `2 ≤ a ≤ b`, and let `d ≥ 1`. Let `A` be the quotient of the polynomial
ring in four variables by the `d`-th powers of the linear forms dual to the points of `X`.

* `not_hasWLP_of_lt`: if `a < b` and `a ≤ d`, then `A` fails the weak Lefschetz property. This is
  Conjecture 8.1 of Favacchio and Migliore.
* `hasWLP_iff`: `A` has the weak Lefschetz property if and only if `d ≤ a - 1`, or `a = b` and
  `a - 1` divides `d`.
* `sum_finrank_ker_ge`: a lower bound for the kernels of the multiplication maps in the case
  `a < b`, together with the fact that none of these maps is surjective.

Lemma 3 of the written proof is `forcedValue_square`, and Lemma 4 is `exists_matching`. The theorem
`isGrid_gridPt` shows that grids exist.

Nothing is assumed from the literature. The definitions are in
`Conjectures.GridWeakLefschetz.Defs`.
-/

namespace GridWeakLefschetz

open MvPolynomial Module

universe u

variable {K : Type u} [Field K] [CharZero K] {a b : ℕ} {p : Fin a × Fin b → Fin 4 → K}

/-- For a general linear form the kernels and cokernels have the same dimensions as for a grid in
normal form. -/
theorem exists_general (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : IsGrid p) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 → c ≠ 0 ∧
      ∃ (x : Fin a → K) (y : Fin b → K), Function.Injective x ∧ Function.Injective y ∧
        (∀ i j, x i ≠ y j) ∧
        ∀ d j, finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) =
            kerDim (gridPt x y) (apex K) d j ∧
          finrank K (cone p c d j) = finrank K (cone (gridPt x y) (apex K) d j) := by
  obtain ⟨g, hg, h⟩ := exists_normal_form ha hb hp
  refine ⟨g, hg, fun P hP => ?_⟩
  obtain ⟨S, x, y, c, hx, hy, hxy, hc, hS, hpS⟩ := h P hP
  have key := finrank_eq_of_normal_form S (gridPt x y) p c hc hpS (apex K) P 1 one_ne_zero
    (by rw [one_smul]; exact hS)
  refine ⟨?_, x, y, hx, hy, hxy, fun d j => ⟨?_, (key d j).2⟩⟩
  · rw [hS, Ne, LinearEquiv.map_eq_zero_iff]
    intro h0
    have := congrFun h0 1
    simp [apex] at this
  · have h1 := finrank_ker_mulMap p P d j
    have h2 := finrank_ker_mulMap (gridPt x y) (apex K) d j
    rw [(key d (j + 1)).1, (key d j).1, (key d (j + 1)).2] at h1
    rw [kerDim]
    omega

/-- The common lower bound. Write `d = (a - 1) q + r` with `1 ≤ r ≤ a - 1` and `1 ≤ q`. -/
theorem forcedValue_sub_le (ha : 2 ≤ a) (hab : a ≤ b) (hp : IsGrid p) {d q r : ℕ}
    (h1 : 1 ≤ r) (h2 : r ≤ a - 1) (hd : d = (a - 1) * q + r) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 →
      (∀ j, j + 1 < d + q → ¬ Function.Surjective (mulMap (powerIdeal p d) c j)) ∧
      forcedValue a b d q ≤ upperValue a b d q +
        ∑ j ∈ Finset.range (d + q - 1),
          finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) := by
  obtain ⟨g, hg, h⟩ := exists_general ha (ha.trans hab) hp
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [show A + 2 - 1 = A + 1 by omega] at h2 hd
  have hqA : q ≤ (A + 1) * q := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨g, hg, fun c hc => ?_⟩
  obtain ⟨-, x, y, hx, hy, hxy, hdim⟩ := h c hc
  constructor
  · intro j hj hs
    rw [mulMap_surjective_iff, (hdim d (j + 1)).2] at hs
    have := cone_pos (x := x) (y := y) (d := d) (q := q) (by omega) hxy
      (by rw [hd]; have : (A + 2) * q = (A + 1) * q + q := by ring
          omega) (by omega) hj
    omega
  · have h3 := forcedValue_le (d := d) (q := q) (by omega) hx hy hxy (by omega) (by
      intro m hm
      have h4 : (A + 1) * m ≤ (A + 1) * q := Nat.mul_le_mul_left _ hm
      have h5 : (A + 2) * m = (A + 1) * m + m := by ring
      omega)
    refine h3.trans (Nat.add_le_add_left ?_ _)
    have h4 : ∀ j, finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) =
        kerDim (gridPt x y) (apex K) d j := fun j => (hdim d j).1
    simp only [h4]
    rw [show d + q - 1 = (d - 1) + q by omega, Finset.sum_range_add]
    exact Nat.le_add_left _ _

/-- The size of the failure. Write `d = (a - 1) q + r` with `1 ≤ r ≤ a - 1`. If `a < b`, then for
a general linear form no multiplication map into a degree at most `d + q - 1` is surjective, and
the kernels of these maps have total dimension at least `q * choose (a - r + 1) 2`. -/
theorem sum_finrank_ker_ge (ha : 2 ≤ a) (hab : a < b) (hp : IsGrid p) {d q r : ℕ}
    (h1 : 1 ≤ r) (h2 : r ≤ a - 1) (hd : d = (a - 1) * q + r) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 →
      (∀ j, j + 1 ≤ d + q - 1 → ¬ Function.Surjective (mulMap (powerIdeal p d) c j)) ∧
      q * (a - r + 1).choose 2 ≤ ∑ j ∈ Finset.range (d + q - 1),
        finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) := by
  obtain ⟨g, hg, h⟩ := forcedValue_sub_le ha hab.le hp h1 h2 hd
  refine ⟨g, hg, fun c hc => ⟨fun j hj => (h c hc).1 j (by omega), ?_⟩⟩
  have h3 := (h c hc).2
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  rw [show A + 2 - 1 = A + 1 by omega] at h2 hd
  have h4 := upperValue_add_le A q r δ h1 h2 (by omega)
  rw [← hd] at h4
  omega

/-- The corresponding bound for square grids. -/
theorem sum_finrank_ker_ge_square (ha : 2 ≤ a) {p : Fin a × Fin a → Fin 4 → K} (hp : IsGrid p)
    {d q r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ a - 1) (hd : d = (a - 1) * q + r) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 →
      (∀ j, j + 1 ≤ d + q - 1 → ¬ Function.Surjective (mulMap (powerIdeal p d) c j)) ∧
      q * (a - r).choose 2 ≤ ∑ j ∈ Finset.range (d + q - 1),
        finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) := by
  obtain ⟨g, hg, h⟩ := forcedValue_sub_le ha le_rfl hp h1 h2 hd
  refine ⟨g, hg, fun c hc => ⟨fun j hj => (h c hc).1 j (by omega), ?_⟩⟩
  have h3 := (h c hc).2
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [show A + 2 - 1 = A + 1 by omega] at h2 hd
  have h4 := forcedValue_square A q r h1 h2
  rw [← hd] at h4
  omega

/-- A nonzero kernel together with nonzero cokernels excludes every linear form. -/
theorem not_isLefschetz_of_sum_pos {I : Ideal (MvPolynomial (Fin 4) K)} {N n : ℕ} (hn : 0 < n)
    {g : MvPolynomial (Fin 4) K} (hg : g ≠ 0) (h : ∀ c, eval c g ≠ 0 →
      (∀ j, j + 1 ≤ N → ¬ Function.Surjective (mulMap I c j)) ∧
      n ≤ ∑ j ∈ Finset.range N, finrank K (LinearMap.ker (mulMap I c j))) (c : Fin 4 → K) :
    ¬ IsLefschetz I c := by
  refine not_isLefschetz_of_general hg N (fun c hc => ?_) c
  obtain ⟨h1, h2⟩ := h c hc
  obtain ⟨j, hj, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn.trans_le h2).ne'
  rw [Finset.mem_range] at hj
  refine ⟨j, hj, fun hi => h3 ?_, h1 j hj⟩
  rw [LinearMap.ker_eq_bot.2 hi, finrank_bot]

theorem exists_quotient_remainder {a d : ℕ} (ha : 2 ≤ a) (hd : a ≤ d) :
    ∃ q r, 1 ≤ q ∧ 1 ≤ r ∧ r ≤ a - 1 ∧ d = (a - 1) * q + r := by
  have h1 := Nat.div_add_mod (d - 1) (a - 1)
  have h2 := Nat.mod_lt (d - 1) (show 0 < a - 1 by omega)
  exact ⟨(d - 1) / (a - 1), (d - 1) % (a - 1) + 1,
    (Nat.one_le_div_iff (by omega)).2 (by omega), by omega, by omega, by omega⟩

/-- **Theorem 1, for every linear form.** If `b > a ≥ 2` and `d ≥ a`, then there is no linear form
for which all multiplication maps are injective or surjective. -/
theorem not_isLefschetz_of_lt (ha : 2 ≤ a) (hab : a < b) (hp : IsGrid p) {d : ℕ} (hd : a ≤ d)
    (c : Fin 4 → K) : ¬ IsLefschetz (powerIdeal p d) c := by
  obtain ⟨q, r, hq, h1, h2, h3⟩ := exists_quotient_remainder ha hd
  obtain ⟨g, hg, h⟩ := sum_finrank_ker_ge ha hab hp h1 h2 h3
  exact not_isLefschetz_of_sum_pos (Nat.mul_pos hq (Nat.choose_pos (by omega))) hg h c

/-- **Theorem 1** (Conjecture 8.1 of Favacchio and Migliore). If `b > a ≥ 2` and `d ≥ a`, then the
quotient by the `d`-th powers of the linear forms dual to an `a × b` grid fails the weak Lefschetz
property. -/
theorem not_hasWLP_of_lt (ha : 2 ≤ a) (hab : a < b) (hp : IsGrid p) {d : ℕ} (hd : a ≤ d) :
    ¬ HasWLP (powerIdeal p d) := fun h =>
  let ⟨c, hc⟩ := h.exists_isLefschetz
  not_isLefschetz_of_lt ha hab hp hd c hc

/-- For `d ≤ a - 1` the weak Lefschetz property holds. -/
theorem hasWLP_of_lt (ha : 2 ≤ a) (hab : a ≤ b) (hp : IsGrid p) {d : ℕ} (hd : d ≤ a - 1) :
    HasWLP (powerIdeal p d) := by
  obtain ⟨g, hg, h⟩ := exists_general ha (ha.trans hab) hp
  refine ⟨g, hg, fun c hc j => ?_⟩
  obtain ⟨hc0, x, y, hx, hy, hxy, hdim⟩ := h c hc
  by_cases hj : j + 1 < d
  · left
    rw [mulMap_injective_iff]
    exact kerDim_eq_zero_of_lt p hc0 hj
  · right
    rw [mulMap_surjective_iff, (hdim d (j + 1)).2]
    refine cone_eq_zero (by omega) hab hx hy hxy ?_
    obtain ⟨β, hβ⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ j + 1 + 1 by omega)
    obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' ha
    rw [show j + 1 + 1 - d = β + 1 by omega, hβ, mul_add, add_mul]
    omega

/-- For square grids the weak Lefschetz property holds if `a - 1` divides `d ≥ a`. -/
theorem hasWLP_of_dvd (ha : 2 ≤ a) {p : Fin a × Fin a → Fin 4 → K} (hp : IsGrid p) {d : ℕ}
    (hd : a ≤ d) (hdvd : a - 1 ∣ d) : HasWLP (powerIdeal p d) := by
  obtain ⟨g, hg, h⟩ := exists_general ha ha hp
  refine ⟨g, hg, fun c hc j => ?_⟩
  obtain ⟨hc0, x, y, hx, hy, hxy, hdim⟩ := h c hc
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [show A + 2 - 1 = A + 1 by omega] at hdvd
  obtain ⟨e, he⟩ := hdvd
  obtain ⟨q, rfl⟩ : ∃ q, e = q + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    omega
  have he' : d = (A + 1) * q + (A + 1) := by rw [he]; ring
  by_cases hj : j + 1 < d
  · left
    rw [mulMap_injective_iff]
    exact kerDim_eq_zero_of_lt p hc0 hj
  by_cases hj' : j + 1 < d + q
  · left
    rw [mulMap_injective_iff, (hdim d j).1]
    have hqA : q ≤ (A + 1) * q := Nat.le_mul_of_pos_left _ (by omega)
    have h1 := le_forcedValue (d := d) (q := q) (by omega) hx hy hxy (by omega) (by
      intro m hm
      have h4 : A * m ≤ A * q := Nat.mul_le_mul_left _ hm
      have h5 : (A + 2) * m = A * m + 2 * m := by ring
      have h6 : (A + 1) * q = A * q + q := by ring
      omega)
    have h2 := forcedValue_square A q (A + 1) (by omega) le_rfl
    rw [← he', show A + 2 - (A + 1) = 1 by omega, Nat.choose_eq_zero_of_lt (by omega : 1 < 2),
      mul_zero, add_zero] at h2
    have h3 : ∑ m ∈ Finset.range q, kerDim (gridPt x y) (apex K) d (d - 1 + m) = 0 := by omega
    have h4 := Finset.sum_eq_zero_iff.1 h3 (j + 1 - d) (Finset.mem_range.2 (by omega))
    rwa [show d - 1 + (j + 1 - d) = j by omega] at h4
  · right
    rw [mulMap_surjective_iff, (hdim d (j + 1)).2]
    refine cone_eq_zero (by omega) le_rfl hx hy hxy ?_
    obtain ⟨β, hβ⟩ := Nat.exists_eq_add_of_le (show d + (q + 1) ≤ j + 1 + 1 by omega)
    rw [show j + 1 + 1 - d = q + 1 + β by omega, hβ, he]
    have : (A + 2) * (q + 1 + β) = (A + 1) * (q + 1) + (q + 1) + β + (A + 1) * β := by ring
    omega

/-- For square grids every linear form fails if `d ≥ a` and `a - 1` does not divide `d`. -/
theorem not_isLefschetz_of_not_dvd (ha : 2 ≤ a) {p : Fin a × Fin a → Fin 4 → K} (hp : IsGrid p)
    {d : ℕ} (hd : a ≤ d) (hdvd : ¬ a - 1 ∣ d) (c : Fin 4 → K) :
    ¬ IsLefschetz (powerIdeal p d) c := by
  obtain ⟨q, r, hq, h1, h2, h3⟩ := exists_quotient_remainder ha hd
  obtain ⟨g, hg, h⟩ := sum_finrank_ker_ge_square ha hp h1 h2 h3
  have hr : r ≠ a - 1 := by
    rintro rfl
    exact hdvd ⟨q + 1, by rw [h3]; ring⟩
  exact not_isLefschetz_of_sum_pos (Nat.mul_pos hq (Nat.choose_pos (by omega))) hg h c

/-- One linear form with injective or surjective multiplication maps suffices for the numerical
condition of Corollary 2. -/
theorem condition_of_isLefschetz (ha : 2 ≤ a) (hab : a ≤ b) (hp : IsGrid p) {d : ℕ}
    {c : Fin 4 → K} (h : IsLefschetz (powerIdeal p d) c) :
    d ≤ a - 1 ∨ a = b ∧ a - 1 ∣ d := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  rcases hab.lt_or_eq with hab | rfl
  · exact not_isLefschetz_of_lt ha hab hp (by omega) c h
  · exact not_isLefschetz_of_not_dvd ha hp (by omega) (h2 rfl) c h

/-- **Corollary 2.** Let `2 ≤ a ≤ b`. The quotient by the `d`-th powers of the linear forms dual to
an `a × b` grid has the weak Lefschetz property if and only if `d ≤ a - 1`, or `a = b` and `a - 1`
divides `d`. -/
theorem hasWLP_iff (ha : 2 ≤ a) (hab : a ≤ b) (hp : IsGrid p) (d : ℕ) :
    HasWLP (powerIdeal p d) ↔ d ≤ a - 1 ∨ a = b ∧ a - 1 ∣ d := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h.exists_isLefschetz
    exact condition_of_isLefschetz ha hab hp hc
  · rintro (h | ⟨rfl, h⟩)
    · exact hasWLP_of_lt ha hab hp h
    · by_cases hd : a ≤ d
      · exact hasWLP_of_dvd ha hp hd h
      · exact hasWLP_of_lt ha le_rfl hp (by omega)

/-- The same characterization for the existence of one linear form with injective or surjective
multiplication maps. -/
theorem exists_isLefschetz_iff (ha : 2 ≤ a) (hab : a ≤ b) (hp : IsGrid p) (d : ℕ) :
    (∃ c, IsLefschetz (powerIdeal p d) c) ↔ d ≤ a - 1 ∨ a = b ∧ a - 1 ∣ d :=
  ⟨fun ⟨_, hc⟩ => condition_of_isLefschetz ha hab hp hc,
    fun h => ((hasWLP_iff ha hab hp d).2 h).exists_isLefschetz⟩

open MvPolynomial Module

universe v

variable {K : Type v} [Field K] [CharZero K] {a b : ℕ} {p : Fin a × Fin b → Fin 4 → K}

/-- Up to the degree `d + q - 1` the kernels account exactly for the difference between the forced
value `V` and the dimension of the algebra in degree `d + q - 1`. -/
theorem sum_finrank_ker_add_finrank (ha : 2 ≤ a) (hab : a ≤ b) (hp : IsGrid p) {d q r : ℕ}
    (h1 : 1 ≤ r) (h2 : r ≤ a - 1) (hd : d = (a - 1) * q + r) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 →
      ∑ j ∈ Finset.range (d + q - 1), finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) +
        finrank K (gradedPiece (powerIdeal p d) (d + q - 1)) = forcedValue a b d q := by
  obtain ⟨g, hg, h⟩ := exists_general ha (ha.trans hab) hp
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [show A + 2 - 1 = A + 1 by omega] at h2 hd
  refine ⟨g, hg, fun c hc => ?_⟩
  obtain ⟨hc0, x, y, hx, hy, hxy, hdim⟩ := h c hc
  have k1 := sum_kerDim p c d (d - 1) q
  have k2 : ∑ m ∈ Finset.range q, finrank K (cone p c d (d - 1 + m + 1)) =
      ∑ m ∈ Finset.range q, symBound (A + 2) b (m + 1) (d + m + 1) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [show d - 1 + m + 1 = d + m by omega, (hdim d (d + m)).2]
    refine le_antisymm ?_ ?_
    · have := finrank_cone_le (by omega) hx hy hxy d (d + m)
      rwa [show d + m + 1 - d = m + 1 by omega] at this
    · refine symBound_le_finrank_cone (by omega) hxy d (m + 1) (d + m) ?_ (by omega)
      have h4 : (A + 1) * (m + 1) ≤ (A + 1) * q := Nat.mul_le_mul_left _ hm
      have h5 : (A + 2) * (m + 1) = (A + 1) * (m + 1) + (m + 1) := by ring
      omega
  rw [k2, sum_symBound, finrank_fat_of_lt _ (show d - 1 < d by omega),
    show d - 1 + 3 = d + 2 by omega, show d - 1 + q = d + q - 1 by omega] at k1
  rw [finrank_gradedPiece, forcedValue, show d + q - 1 = (d - 1) + q by omega,
    Finset.sum_range_add, Finset.sum_eq_zero fun j hj => ?_, zero_add,
    show d - 1 + q = d + q - 1 by omega]
  · exact k1
  · rw [Finset.mem_range] at hj
    exact kerDim_eq_zero_of_lt p hc0 (by omega)

/-- For square grids the total dimension of the kernels is exactly `q * choose (a - r) 2`. -/
theorem sum_finrank_ker_eq_square (ha : 2 ≤ a) {p : Fin a × Fin a → Fin 4 → K} (hp : IsGrid p)
    {d q r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ a - 1) (hd : d = (a - 1) * q + r) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 →
      ∑ j ∈ Finset.range (d + q - 1),
        finrank K (LinearMap.ker (mulMap (powerIdeal p d) c j)) = q * (a - r).choose 2 := by
  obtain ⟨g, hg, h⟩ := exists_general ha ha hp
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [show A + 2 - 1 = A + 1 by omega] at h2 hd
  have hqA : q ≤ (A + 1) * q := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨g, hg, fun c hc => ?_⟩
  obtain ⟨hc0, x, y, hx, hy, hxy, hdim⟩ := h c hc
  have k1 := forcedValue_le (d := d) (q := q) (by omega) hx hy hxy (by omega) (by
    intro m hm
    have h4 : (A + 1) * m ≤ (A + 1) * q := Nat.mul_le_mul_left _ hm
    have h5 : (A + 2) * m = (A + 1) * m + m := by ring
    omega)
  have k2 := le_forcedValue (d := d) (q := q) (by omega) hx hy hxy (by omega) (by
    intro m hm
    have h4 : A * m ≤ A * q := Nat.mul_le_mul_left _ hm
    have h5 : (A + 2) * m = A * m + 2 * m := by ring
    have h6 : (A + 1) * q = A * q + q := by ring
    omega)
  have k3 := forcedValue_square A q r h1 h2
  rw [← hd] at k3
  rw [show d + q - 1 = (d - 1) + q by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun j hj => ?_, zero_add]
  · rw [Finset.sum_congr rfl fun m _ => (hdim d (d - 1 + m)).1]
    omega
  · rw [Finset.mem_range] at hj
    exact kerDim_eq_zero_of_lt p hc0 (by omega)

end GridWeakLefschetz
