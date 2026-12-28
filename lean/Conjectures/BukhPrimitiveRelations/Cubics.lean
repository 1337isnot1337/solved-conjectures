import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Binary cubics in characteristic five

A binary cubic `a X³ + b X² Y + c X Y² + d Y³` is the vector `(a, b, c, d)`. The six points of the
projective line over `𝔽₅` give the evaluation functionals `ev`. The ten pencils of the written
proof are given here by equations over `𝔽₅`: the pencil `C` is cut out by `w₁ C` and `w₂ C`, and is
spanned by the products of linear forms over the two halves of the partition `side C` of the six
points into triples.

The main results are `R_mem` (off zero the function `R` takes the values zero and one), `R_zero`,
`R_eq_zero_of_mem_V` and `exists_parameters` (five good parameters over a field with at least
125 elements).
-/

namespace BukhPrimitiveRelations

open Finset

local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The functional evaluating a cubic at a point of the projective line over `𝔽₅`; the index
five stands for the point at infinity. -/
def ev : Fin 6 → Fin 4 → ZMod 5 :=
  ![![0, 0, 0, 1], ![1, 1, 1, 1], ![3, 4, 2, 1], ![2, 4, 3, 1], ![4, 1, 4, 1], ![1, 0, 0, 0]]

/-- The first equation of each pencil. -/
def w₁ : Fin 10 → Fin 4 → ZMod 5 :=
  ![![0, 1, 4, 1], ![0, 1, 3, 4], ![0, 1, 0, 4], ![0, 1, 1, 3], ![0, 1, 0, 1], ![0, 1, 2, 4],
    ![0, 1, 3, 2], ![0, 1, 1, 1], ![0, 1, 2, 2], ![0, 1, 4, 3]]

/-- The second equation of each pencil. -/
def w₂ : Fin 10 → Fin 4 → ZMod 5 :=
  ![![1, 0, 2, 2], ![1, 0, 3, 1], ![1, 0, 1, 0], ![1, 0, 0, 4], ![1, 0, 4, 0], ![1, 0, 3, 4],
    ![1, 0, 0, 3], ![1, 0, 2, 3], ![1, 0, 0, 2], ![1, 0, 0, 1]]

/-- The partition of the six points into two triples that belongs to a pencil. -/
def side : Fin 10 → Fin 6 → Bool :=
  ![![true, true, true, false, false, false], ![true, true, false, true, false, false],
    ![true, true, false, false, true, false], ![true, true, false, false, false, true],
    ![true, false, true, true, false, false], ![true, false, true, false, true, false],
    ![true, false, true, false, false, true], ![true, false, false, true, true, false],
    ![true, false, false, true, false, true], ![true, false, false, false, true, true]]

set_option maxRecDepth 100000 in
theorem ev_det : ∀ x y z t : Fin 6, x < y → y < z → z < t →
    Matrix.det (Matrix.of ![ev x, ev y, ev z, ev t]) ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pencil_det : ∀ C C' : Fin 10, C ≠ C' →
    Matrix.det (Matrix.of ![w₁ C, w₂ C, w₁ C', w₂ C']) ≠ 0 := by decide +kernel

theorem ev_span : ∀ (C : Fin 10) (x y : Fin 6), side C x = side C y →
    ∃ a b c : ZMod 5, ∀ i, ev y i = a * w₁ C i + b * w₂ C i + c * ev x i := by decide +kernel

theorem w₁_span : ∀ (C : Fin 10) (x y z : Fin 6),
    (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ side C x = side C y ∧ side C x = side C z) →
    ∃ a b c : ZMod 5, ∀ i, w₁ C i = a * ev x i + b * ev y i + c * ev z i := by decide +kernel

theorem w₂_span : ∀ (C : Fin 10) (x y z : Fin 6),
    (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ side C x = side C y ∧ side C x = side C z) →
    ∃ a b c : ZMod 5, ∀ i, w₂ C i = a * ev x i + b * ev y i + c * ev z i := by decide +kernel

theorem exists_side : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
    ∃ C, side C x = side C y ∧ side C x = side C z := by decide +kernel

theorem side_card : ∀ (C : Fin 10) (x : Fin 6),
    (univ.filter fun y => side C x = side C y).card = 3 := by decide +kernel

/-- The value of `R` in terms of the set `Z` of rational roots and the number `w` of pencils
containing the cubic. -/
def rval (Z : Finset (Fin 6)) (w : ℤ) : ℤ :=
  (∑ x, if x ∈ Z then 1 else 0) - (∑ x, ∑ y, if x < y ∧ x ∈ Z ∧ y ∈ Z then 1 else 0) + w -
    (if (0 : Fin 6) ∈ Z ∧ (5 : Fin 6) ∈ Z then 1 else 0) -
    (if (1 : Fin 6) ∈ Z ∧ (2 : Fin 6) ∈ Z then 1 else 0) -
    (if (3 : Fin 6) ∈ Z ∧ (4 : Fin 6) ∈ Z then 1 else 0)

/-- One of the three pairs of the involution `x ↦ 2 / x` consists of roots. -/
def HasPair (Z : Finset (Fin 6)) : Prop :=
  ((0 : Fin 6) ∈ Z ∧ (5 : Fin 6) ∈ Z) ∨ ((1 : Fin 6) ∈ Z ∧ (2 : Fin 6) ∈ Z) ∨
    ((3 : Fin 6) ∈ Z ∧ (4 : Fin 6) ∈ Z)

instance (Z : Finset (Fin 6)) : Decidable (HasPair Z) := by unfold HasPair; infer_instance

theorem rval_table : ∀ Z : Finset (Fin 6), Z.card ≤ 3 → ∀ w : Fin 2,
    (w = 1 → Z ≠ ∅ → Z.card = 3) → (Z.card = 3 → w = 1) →
    (rval Z (w : ℕ) = 0 ∨ rval Z (w : ℕ) = 1) ∧ (HasPair Z → rval Z (w : ℕ) = 0) := by
  decide +kernel

theorem rval_univ : rval univ 10 = -2 := by decide +kernel

section OverField

variable {K : Type*} [Field K] [Algebra (ZMod 5) K]

/-- The value of a functional over `𝔽₅` on a vector over `K`. -/
def ap (φ : Fin 4 → ZMod 5) (v : Fin 4 → K) : K := ∑ i, algebraMap (ZMod 5) K (φ i) * v i

theorem ap_add (φ : Fin 4 → ZMod 5) (v w : Fin 4 → K) : ap φ (v + w) = ap φ v + ap φ w := by
  simp [ap, mul_add, Finset.sum_add_distrib]

theorem ap_zero (φ : Fin 4 → ZMod 5) : ap φ (0 : Fin 4 → K) = 0 := by simp [ap]

theorem ap_neg (φ : Fin 4 → ZMod 5) (v : Fin 4 → K) : ap φ (-v) = -ap φ v := by
  simp [ap, Finset.sum_neg_distrib]

theorem ap_comb {φ α β γ : Fin 4 → ZMod 5} {a b c : ZMod 5}
    (h : ∀ i, φ i = a * α i + b * β i + c * γ i) {v : Fin 4 → K} (h₁ : ap α v = 0)
    (h₂ : ap β v = 0) (h₃ : ap γ v = 0) : ap φ v = 0 := by
  have : ap φ v = algebraMap _ K a * ap α v + algebraMap _ K b * ap β v +
      algebraMap _ K c * ap γ v := by
    simp only [ap, h, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, h₁, h₂, h₃]; ring

theorem eq_zero_of_det {α β γ δ : Fin 4 → ZMod 5}
    (h : Matrix.det (Matrix.of ![α, β, γ, δ]) ≠ 0) {v : Fin 4 → K} (h₁ : ap α v = 0)
    (h₂ : ap β v = 0) (h₃ : ap γ v = 0) (h₄ : ap δ v = 0) : v = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero
    (M := (Matrix.of ![α, β, γ, δ]).map (algebraMap (ZMod 5) K)) ?_ ?_
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 h
  · ext i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

open scoped Classical in
/-- The rational roots of a cubic. -/
noncomputable def roots (v : Fin 4 → K) : Finset (Fin 6) := univ.filter fun x => ap (ev x) v = 0

theorem mem_roots {v : Fin 4 → K} {x : Fin 6} : x ∈ roots v ↔ ap (ev x) v = 0 := by
  simp [roots]

/-- Membership in the pencil `C`. -/
def InPencil (C : Fin 10) (v : Fin 4 → K) : Prop := ap (w₁ C) v = 0 ∧ ap (w₂ C) v = 0

open scoped Classical in
/-- The function `R` of the written proof: indicators of the cubics with a given rational root,
minus those with two given roots, plus the ten pencils, minus the three pairs of the involution. -/
noncomputable def R (v : Fin 4 → K) : ℤ :=
  (∑ x, if ap (ev x) v = 0 then 1 else 0) -
    (∑ x, ∑ y, if x < y ∧ ap (ev x) v = 0 ∧ ap (ev y) v = 0 then 1 else 0) +
    (∑ C, if InPencil C v then 1 else 0) -
    (if ap (ev 0) v = 0 ∧ ap (ev 5) v = 0 then 1 else 0) -
    (if ap (ev 1) v = 0 ∧ ap (ev 2) v = 0 then 1 else 0) -
    (if ap (ev 3) v = 0 ∧ ap (ev 4) v = 0 then 1 else 0)

open scoped Classical in
theorem R_eq (v : Fin 4 → K) :
    R v = rval (roots v) (∑ C, if InPencil C v then 1 else 0) := by
  simp only [R, rval, mem_roots]

theorem R_zero : R (0 : Fin 4 → K) = -2 := by
  classical
  rw [R_eq, ← rval_univ]
  congr 1
  · ext x; simp [mem_roots, ap_zero]
  · simp [InPencil, ap_zero]

theorem InPencil.neg {C : Fin 10} {v : Fin 4 → K} : InPencil C (-v) ↔ InPencil C v := by
  simp [InPencil, ap_neg]

theorem R_neg (v : Fin 4 → K) : R (-v) = R v := by
  classical
  have h : roots (-v) = roots v := by ext x; simp [mem_roots, ap_neg]
  simp only [R_eq, h, InPencil.neg]

theorem card_roots_le {v : Fin 4 → K} (hv : v ≠ 0) : (roots v).card ≤ 3 := by
  by_contra! h
  obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq (show 4 ≤ (roots v).card by omega)
  let e := t.orderEmbOfFin hc
  have he : ∀ i, ap (ev (e i)) v = 0 := fun i =>
    mem_roots.1 (ht (t.orderEmbOfFin_mem hc i))
  exact hv (eq_zero_of_det (ev_det (e 0) (e 1) (e 2) (e 3) (e.strictMono (by decide))
    (e.strictMono (by decide)) (e.strictMono (by decide))) (he 0) (he 1) (he 2) (he 3))

theorem pencil_unique {v : Fin 4 → K} (hv : v ≠ 0) {C C' : Fin 10} (h : InPencil C v)
    (h' : InPencil C' v) : C = C' := by
  by_contra hne
  exact hv (eq_zero_of_det (pencil_det C C' hne) h.1 h.2 h'.1 h'.2)

open scoped Classical in
/-- The data that determine the value of `R` on a nonzero cubic. -/
theorem pencil_data {v : Fin 4 → K} (hv : v ≠ 0) :
    ∃ w : Fin 2, (∑ C, if InPencil C v then (1 : ℤ) else 0) = (w : ℕ) ∧
      (w = 1 ↔ ∃ C, InPencil C v) ∧ (w = 1 → roots v ≠ ∅ → (roots v).card = 3) ∧
      ((roots v).card = 3 → w = 1) := by
  have h3 := card_roots_le hv
  have hA : (∃ C, InPencil C v) → roots v ≠ ∅ → (roots v).card = 3 := by
    rintro ⟨C, hC⟩ hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    refine le_antisymm h3 ?_
    rw [← side_card C x]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨a, b, c, h⟩ := ev_span C x y (by simpa using hy)
    exact mem_roots.2 (ap_comb h hC.1 hC.2 (mem_roots.1 hx))
  have hB : (roots v).card = 3 → ∃ C, InPencil C v := by
    intro h
    obtain ⟨x, y, z, hxy, hxz, hyz, hr⟩ := Finset.card_eq_three.1 h
    have hx : ap (ev x) v = 0 := mem_roots.1 (by simp [hr])
    have hy : ap (ev y) v = 0 := mem_roots.1 (by simp [hr])
    have hz : ap (ev z) v = 0 := mem_roots.1 (by simp [hr])
    obtain ⟨C, h1, h2⟩ := exists_side x y z hxy hxz hyz
    obtain ⟨a, b, c, h3⟩ := w₁_span C x y z ⟨hxy, hxz, hyz, h1, h2⟩
    obtain ⟨a', b', c', h4⟩ := w₂_span C x y z ⟨hxy, hxz, hyz, h1, h2⟩
    exact ⟨C, ap_comb h3 hx hy hz, ap_comb h4 hx hy hz⟩
  by_cases hC : ∃ C, InPencil C v
  · obtain ⟨C, hC'⟩ := hC
    refine ⟨1, ?_, by simpa using ⟨C, hC'⟩, fun _ => hA ⟨C, hC'⟩, fun _ => rfl⟩
    rw [Finset.sum_eq_single C]
    · simp [hC']
    · intro C' _ hne
      exact ite_eq_right fun h => hne (pencil_unique hv h hC')
    · simp
  · refine ⟨0, ?_, by simpa using hC, by simp, fun h => absurd (hB h) hC⟩
    push Not at hC
    simp [hC]

theorem R_mem {v : Fin 4 → K} (hv : v ≠ 0) : R v = 0 ∨ R v = 1 := by
  classical
  obtain ⟨w, hw, -, h1, h2⟩ := pencil_data hv
  rw [R_eq, hw]
  exact (rval_table _ (card_roots_le hv) w h1 h2).1

/-- The space `(X - zY) span {X² + 2Y², XY}`, by its equations. -/
def InV (z : K) (v : Fin 4 → K) : Prop :=
  v 3 + 2 * z * v 0 = 0 ∧ v 2 + z * v 1 + (z ^ 2 - 2) * v 0 = 0

omit [Algebra (ZMod 5) K] in
theorem InV.neg {z : K} {v : Fin 4 → K} : InV z (-v) ↔ InV z v := by
  have h1 : -v 3 + 2 * z * -v 0 = -(v 3 + 2 * z * v 0) := by ring
  have h2 : -v 2 + z * -v 1 + (z ^ 2 - 2) * -v 0 = -(v 2 + z * v 1 + (z ^ 2 - 2) * v 0) := by
    ring
  simp only [InV, Pi.neg_apply, h1, h2, neg_eq_zero]

theorem algebraMap_ofNat (n : ℕ) [n.AtLeastTwo] :
    algebraMap (ZMod 5) K (OfNat.ofNat n) = OfNat.ofNat n := map_ofNat _ n

theorem five_eq_zero : (5 : K) = 0 := by
  rw [← algebraMap_ofNat 5, show (OfNat.ofNat 5 : ZMod 5) = 0 from rfl, map_zero]

theorem two_ne_zero' : (2 : K) ≠ 0 := by
  intro h
  have h5 := five_eq_zero (K := K)
  exact one_ne_zero (α := K) (by linear_combination h5 - 2 * h)

omit [Algebra (ZMod 5) K] in
theorem vec_eq_zero {v : Fin 4 → K} (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0)
    (h3 : v 3 = 0) : v = 0 := by
  ext i; fin_cases i <;> assumption

theorem V_disjoint {z z' : K} (hz : z ≠ z') {v : Fin 4 → K} (h : InV z v) (h' : InV z' v) :
    v = 0 := by
  have hzz : z - z' ≠ 0 := sub_ne_zero.2 hz
  have h0 : v 0 = 0 := by
    have : (2 * (z - z')) * v 0 = 0 := by linear_combination h.1 - h'.1
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero' hzz)
  have h1 : v 1 = 0 := by
    have : (z - z') * v 1 = 0 := by
      linear_combination h.2 - h'.2 - (z ^ 2 - z' ^ 2) * h0
    exact (mul_eq_zero.1 this).resolve_left hzz
  refine vec_eq_zero h0 h1 ?_ ?_
  · linear_combination h.2 - z * h1 - (z ^ 2 - 2) * h0
  · linear_combination h.1 - 2 * z * h0

/-- The coefficients of the quadratic in `z` whose vanishing means that the space of `z`
meets the pencil `C`. -/
def c₂ (C : Fin 10) : ZMod 5 :=
  w₂ C 2 * w₁ C 1 - w₁ C 2 * w₂ C 1 + 2 * w₁ C 3 * w₂ C 2 - 2 * w₂ C 3 * w₁ C 2

/-- The linear coefficient; see `c₂`. -/
def c₁ (C : Fin 10) : ZMod 5 :=
  -w₁ C 0 * w₂ C 2 - 2 * w₁ C 3 * w₂ C 1 + w₂ C 0 * w₁ C 2 + 2 * w₂ C 3 * w₁ C 1

/-- The constant coefficient; see `c₂`. -/
def c₀ (C : Fin 10) : ZMod 5 :=
  (w₁ C 0 + 2 * w₁ C 2) * w₂ C 1 - (w₂ C 0 + 2 * w₂ C 2) * w₁ C 1

theorem coeff_ne : ∀ C, c₂ C ≠ 0 ∨ c₁ C ≠ 0 ∨ c₀ C ≠ 0 := by decide +kernel

/-- The parameter `z` is not rational over `𝔽₅` and its space meets every pencil only at zero. -/
def Good (z : K) : Prop :=
  (∀ t : ZMod 5, z ≠ algebraMap (ZMod 5) K t) ∧ ∀ C, algebraMap (ZMod 5) K (c₂ C) * z ^ 2 +
    algebraMap (ZMod 5) K (c₁ C) * z + algebraMap (ZMod 5) K (c₀ C) ≠ 0

theorem Good.not_pencil {z : K} (hz : Good z) {v : Fin 4 → K} (hv : v ≠ 0) (h : InV z v)
    (C : Fin 10) : ¬ InPencil C v := by
  rintro ⟨h1, h2⟩
  have hd := hz.2 C
  simp only [ap, Fin.sum_univ_four] at h1 h2
  simp only [c₀, c₁, c₂, map_add, map_sub, map_mul, map_neg, map_ofNat] at hd
  generalize algebraMap (ZMod 5) K (w₁ C 0) = p at *
  generalize algebraMap (ZMod 5) K (w₁ C 1) = q at *
  generalize algebraMap (ZMod 5) K (w₁ C 2) = r at *
  generalize algebraMap (ZMod 5) K (w₁ C 3) = s at *
  generalize algebraMap (ZMod 5) K (w₂ C 0) = p' at *
  generalize algebraMap (ZMod 5) K (w₂ C 1) = q' at *
  generalize algebraMap (ZMod 5) K (w₂ C 2) = r' at *
  generalize algebraMap (ZMod 5) K (w₂ C 3) = s' at *
  have e3 : v 3 = -(2 * z * v 0) := by linear_combination h.1
  have e2 : v 2 = -(z * v 1) - (z ^ 2 - 2) * v 0 := by linear_combination h.2
  rw [e3, e2] at h1 h2
  have h0 : v 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : _ * v 0 = 0)).resolve_left hd
    linear_combination (q' - z * r') * h1 - (q - z * r) * h2
  have h1' : v 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : _ * v 1 = 0)).resolve_left hd
    linear_combination (p - (z ^ 2 - 2) * r - 2 * z * s) * h2 -
      (p' - (z ^ 2 - 2) * r' - 2 * z * s') * h1
  exact hv (vec_eq_zero h0 h1' (by rw [e2, h0, h1']; ring) (by rw [e3, h0]; ring))

theorem ap_ev (v : Fin 4 → K) : ap (ev 0) v = v 3 ∧ ap (ev 1) v = v 0 + v 1 + v 2 + v 3 ∧
    ap (ev 2) v = 3 * v 0 + 4 * v 1 + 2 * v 2 + v 3 ∧
    ap (ev 3) v = 2 * v 0 + 4 * v 1 + 3 * v 2 + v 3 ∧
    ap (ev 4) v = 4 * v 0 + v 1 + 4 * v 2 + v 3 ∧ ap (ev 5) v = v 0 := by
  have h2 : algebraMap (ZMod 5) K 2 = 2 := algebraMap_ofNat 2
  have h3 : algebraMap (ZMod 5) K 3 = 3 := algebraMap_ofNat 3
  have h4 : algebraMap (ZMod 5) K 4 = 4 := algebraMap_ofNat 4
  simp [ap, ev, Fin.sum_univ_four, h2, h3, h4]

theorem Good.hasPair {z : K} (hz : Good z) {v : Fin 4 → K} (h : InV z v)
    (hne : roots v ≠ ∅) : HasPair (roots v) := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := ap_ev v
  have h5 := five_eq_zero (K := K)
  have n0 : z - 0 ≠ 0 := sub_ne_zero.2 (by simpa using hz.1 0)
  have n1 : z - 1 ≠ 0 := sub_ne_zero.2 (by simpa using hz.1 1)
  have n2 : z - 2 ≠ 0 := sub_ne_zero.2 (fun h => hz.1 2 (h.trans (algebraMap_ofNat 2).symm))
  have n3 : z - 3 ≠ 0 := sub_ne_zero.2 (fun h => hz.1 3 (h.trans (algebraMap_ofNat 3).symm))
  have n4 : z - 4 ≠ 0 := sub_ne_zero.2 (fun h => hz.1 4 (h.trans (algebraMap_ofNat 4).symm))
  obtain ⟨g1, g2⟩ := h
  have e3 : v 3 = -(2 * z * v 0) := by linear_combination g1
  have e2 : v 2 = -(z * v 1) - (z ^ 2 - 2) * v 0 := by linear_combination g2
  rw [mem_roots] at hx
  simp only [HasPair, mem_roots, a0, a1, a2, a3, a4, a5]
  fin_cases x
  · left
    have hx : v 3 = 0 := a0 ▸ hx
    refine ⟨hx, (mul_eq_zero.1 (?_ : (2 * (z - 0)) * v 0 = 0)).resolve_left
      (mul_ne_zero two_ne_zero' n0)⟩
    linear_combination g1 - hx
  · right; left
    have hx := a1.symm.trans hx
    refine ⟨hx, ?_⟩
    rw [e2, e3] at hx ⊢
    have hb : v 1 + (z + 3) * v 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : (z - 1) * _ = 0)).resolve_left n1
      linear_combination -hx
    linear_combination (4 - 2 * z) * hb - v 0 * h5
  · right; left
    have hx := a2.symm.trans hx
    refine ⟨?_, hx⟩
    rw [e2, e3] at hx ⊢
    have hb : v 1 + (z + 3) * v 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : (z - 2) * _ = 0)).resolve_left n2
      linear_combination 2 * hx + (2 * v 0 + (z - 2) * (v 1 + (z + 3) * v 0)) * h5
    linear_combination (1 - z) * hb
  · right; right
    have hx := a3.symm.trans hx
    refine ⟨hx, ?_⟩
    rw [e2, e3] at hx ⊢
    have hb : v 1 + (z + 2) * v 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : (z - 3) * _ = 0)).resolve_left n3
      linear_combination 3 * hx + (3 * (v 1 + (z + 2) * v 0) +
        2 * ((z - 3) * (v 1 + (z + 2) * v 0))) * h5
    linear_combination (1 - 4 * z) * hb + (z + 2) * v 0 * h5
  · right; right
    have hx := a4.symm.trans hx
    refine ⟨?_, hx⟩
    rw [e2, e3] at hx ⊢
    have hb : v 1 + (z + 2) * v 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : (z - 4) * _ = 0)).resolve_left n4
      linear_combination hx + (3 * v 1 + (2 * z + 4) * v 0 +
        (z - 4) * (v 1 + (z + 2) * v 0)) * h5
    linear_combination (4 - 3 * z) * hb
  · left
    have hx : v 0 = 0 := a5 ▸ hx
    exact ⟨by rw [e3, hx]; ring, hx⟩

theorem R_eq_zero_of_mem_V {z : K} (hz : Good z) {v : Fin 4 → K} (hv : v ≠ 0) (h : InV z v) :
    R v = 0 := by
  classical
  obtain ⟨w, hw, h0, h1, h2⟩ := pencil_data hv
  have hw0 : w = 0 := by
    have : ¬ w = 1 := fun hw1 => by
      obtain ⟨C, hC⟩ := h0.1 hw1
      exact hz.not_pencil hv h C hC
    omega
  rw [R_eq, hw]
  by_cases hr : roots v = ∅
  · rw [hr, hw0]; decide
  · exact (rval_table _ (card_roots_le hv) w h1 h2).2 (hz.hasPair h hr)

open Polynomial in
/-- A field with at least 125 elements has five distinct good parameters. -/
theorem exists_parameters [Fintype K] (hK : 125 ≤ Fintype.card K) :
    ∃ z : Fin 5 ↪ K, ∀ i, Good (z i) := by
  classical
  let p : Fin 10 → K[X] := fun C => Polynomial.C (algebraMap (ZMod 5) K (c₂ C)) * X ^ 2 +
    Polynomial.C (algebraMap (ZMod 5) K (c₁ C)) * X + Polynomial.C (algebraMap (ZMod 5) K (c₀ C))
  have hp : ∀ C, p C ≠ 0 := by
    intro C h
    have k0 := congrArg (fun q => q.coeff 0) h
    have k1 := congrArg (fun q => q.coeff 1) h
    have k2 := congrArg (fun q => q.coeff 2) h
    simp [p, coeff_X, coeff_C, coeff_X_pow] at k0 k1 k2
    rcases coeff_ne C with h | h | h
    · exact h k2
    · exact h k1
    · exact h k0
  let bad : Finset K := univ.image (algebraMap (ZMod 5) K) ∪
    univ.biUnion fun C => (p C).roots.toFinset
  have hbad : bad.card ≤ 25 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (univ.image (algebraMap (ZMod 5) K)).card ≤ 5 :=
      Finset.card_image_le.trans (by simp [ZMod.card])
    have h2 : (univ.biUnion fun C => (p C).roots.toFinset).card ≤ 10 * 2 := by
      refine (Finset.card_biUnion_le_card_mul _ _ 2 fun C _ => ?_).trans (by simp)
      exact (Multiset.toFinset_card_le _).trans ((p C).card_roots'.trans natDegree_quadratic_le)
    omega
  have hgood : 5 ≤ badᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨e⟩ : Nonempty (Fin 5 ↪ {z // z ∈ badᶜ}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe] using hgood)
  refine ⟨e.trans (Function.Embedding.subtype _), fun i => ?_⟩
  have hi := (e i).2
  simp only [bad, Finset.mem_compl, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Multiset.mem_toFinset, not_or, not_exists] at hi
  refine ⟨fun t ht => hi.1 t ht.symm, fun C hC => hi.2 C ?_⟩
  rw [Polynomial.mem_roots (hp C)]
  simpa [p, IsRoot] using hC

end OverField

end BukhPrimitiveRelations
