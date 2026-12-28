import Conjectures.BukhPrimitiveRelations.Attain
import Conjectures.BukhPrimitiveRelations.Cubics

/-!
# The vector with two coefficients `-2`

Rows and columns are indexed by the binary cubics over a field with `5 ^ j` elements, and the
label at `(x, y)` depends only on `x - y`. This proves that `(1, 1, 1, 1, 1, -2, -2)` is attainable.
-/

namespace BukhPrimitiveRelations

open Finset Matrix

attribute [local instance] fact_prime_five

section Coset

variable {V κ : Type*} [AddCommGroup V] [AddCommGroup κ] [Fintype κ]

open scoped Classical in
/-- The indicator of `x - y ∈ ker g` has rank at most the number of values of `g`. -/
theorem facRank_ker (g : V →+ κ) :
    FacRank (Matrix.of fun x y : V => if g (x - y) = 0 then (1 : ℤ) else 0) (Fintype.card κ) := by
  refine .of_sum le_rfl (fun x c => if g x = c then 1 else 0)
    (fun c y => if g y = c then 1 else 0) fun x y => ?_
  simp only [Matrix.of_apply, map_sub, sub_eq_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, eq_comm (a := g x)]

end Coset

section OverField

variable {K : Type*} [Field K] [Algebra (ZMod 5) K] [Fintype K]

/-- `ap` as an additive map. -/
def apHom (φ : Fin 4 → ZMod 5) : (Fin 4 → K) →+ K where
  toFun := ap φ
  map_zero' := ap_zero φ
  map_add' := ap_add φ

omit [Algebra (ZMod 5) K] [Fintype K] in
/-- The two equations of the space of `z` as an additive map. -/
def vHom (z : K) : (Fin 4 → K) →+ K × K where
  toFun v := (v 3 + 2 * z * v 0, v 2 + z * v 1 + (z ^ 2 - 2) * v 0)
  map_zero' := by simp
  map_add' v w := by ext <;> simp <;> ring

open scoped Classical in
theorem facRank_one_eq (φ : Fin 4 → ZMod 5) :
    FacRank (Matrix.of fun x y : Fin 4 → K => if ap φ (x - y) = 0 then (1 : ℤ) else 0)
      (Fintype.card K ^ 2) :=
  (facRank_ker (apHom (K := K) φ)).mono (Nat.le_self_pow two_ne_zero _)

open scoped Classical in
theorem facRank_two_eq (φ ψ : Fin 4 → ZMod 5) :
    FacRank (Matrix.of fun x y : Fin 4 → K =>
      if ap φ (x - y) = 0 ∧ ap ψ (x - y) = 0 then (1 : ℤ) else 0) (Fintype.card K ^ 2) := by
  have h := facRank_ker ((apHom φ).prod (apHom (K := K) ψ))
  rw [Fintype.card_prod, ← sq] at h
  convert h using 4
  simp [apHom]

omit [Algebra (ZMod 5) K] in
open scoped Classical in
theorem facRank_V (z : K) :
    FacRank (Matrix.of fun x y : Fin 4 → K => if InV z (x - y) then (1 : ℤ) else 0)
      (Fintype.card K ^ 2) := by
  have h := facRank_ker (vHom z)
  rw [Fintype.card_prod, ← sq] at h
  convert h using 5
  simp only [vHom, InV, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero]

open scoped Classical in
theorem facRank_pencil (C : Fin 10) :
    FacRank (Matrix.of fun x y : Fin 4 → K => if InPencil C (x - y) then (1 : ℤ) else 0)
      (Fintype.card K ^ 2) := by
  convert facRank_two_eq (K := K) (w₁ C) (w₂ C) using 4
  exact if_congr Iff.rfl rfl rfl

theorem facRank_R :
    FacRank (Matrix.of fun x y : Fin 4 → K => R (x - y)) (55 * Fintype.card K ^ 2) := by
  classical
  have h1 := FacRank.sum univ fun x _ => facRank_one_eq (K := K) (ev x)
  have h2 := FacRank.sum univ fun x _ => FacRank.sum univ fun y _ =>
    (facRank_two_eq (K := K) (ev x) (ev y)).smul (if x < y then 1 else 0)
  have h3 := FacRank.sum univ fun C _ => facRank_pencil (K := K) C
  have h := ((((h1.sub h2).add h3).sub (facRank_two_eq (ev 0) (ev 5))).sub
    (facRank_two_eq (ev 1) (ev 2))).sub (facRank_two_eq (ev 3) (ev 4))
  have h' := h.mono (l := 55 * Fintype.card K ^ 2)
    (le_of_eq (by simp only [Finset.card_univ, Fintype.card_fin]; ring))
  convert h' using 1
  ext x y
  simp only [R, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← ite_and, ite_mul, one_mul, zero_mul]

/-- The diagonal vector of the first construction. The label `5` is the default one and the label
`6` records where `R` is one. -/
def seed : Fin 7 → ℤ := ![1, 1, 1, 1, 1, -2, -2]

theorem coord_of_ne {I X : Type*} [DecidableEq I] [DecidableEq X] {a : I → ℤ} {c : X → X → I}
    {x y : X} {k : I} (h : x ≠ y) (hk : c x y = k) (i : I) :
    coord a c i x y = if k = i then 1 else 0 := by
  subst hk
  simp [coord, h]

open scoped Classical in
/-- The label determined by the spaces containing a cubic and by the value of `R`. -/
noncomputable def labelOf (p : Fin 5 → Prop) (r : ℤ) : Fin 7 :=
  if h : ∃ i, p i then (Classical.choose h).castLE (by omega) else if r = 1 then 6 else 5

theorem seed_witness (z : Fin 5 ↪ K) (hz : ∀ i, Good (z i)) :
    ∃ c : (Fin 4 → K) → (Fin 4 → K) → Fin 7, (∀ x y, c x y = c y x) ∧
      ∀ [DecidableEq (Fin 4 → K)], ∀ i,
        FacRank (coord seed c i) (61 * Fintype.card K ^ 2) := by
  classical
  let l : (Fin 4 → K) → Fin 7 := fun v => labelOf (fun i => InV (z i) v) (R v)
  have hlneg : ∀ v, l (-v) = l v := fun v => by simp only [l, InV.neg, R_neg]
  have hV : ∀ v, v ≠ 0 → ∀ i, InV (z i) v → l v = i.castLE (by omega) ∧ R v = 0 ∧
      ∀ k, InV (z k) v → k = i := by
    intro v hv i hi
    have hu : ∀ k, InV (z k) v → k = i := fun k hk => by
      by_contra hne
      exact hv (V_disjoint (fun h => hne (z.injective h)) hk hi)
    have hex : ∃ i, InV (z i) v := ⟨i, hi⟩
    refine ⟨?_, R_eq_zero_of_mem_V (hz i) hv hi, hu⟩
    simp only [l, labelOf, dite_eq_left hex]
    rw [hu _ (Classical.choose_spec hex)]
  have hN : ∀ v, (¬ ∃ i, InV (z i) v) → l v = if R v = 1 then 6 else 5 := by
    intro v h
    simp only [l, labelOf, dite_eq_right h]
  refine ⟨fun x y => l (x - y), fun x y => by
    change l (x - y) = l (y - x)
    rw [← hlneg, neg_sub], ?_⟩
  intro inst i
  have e5 : ∀ i : Fin 5, coord seed (fun x y => l (x - y)) (i.castLE (by omega)) =
      Matrix.of fun x y : Fin 4 → K => if InV (z i) (x - y) then (1 : ℤ) else 0 := by
    intro i
    ext x y
    by_cases hxy : x = y
    · subst hxy
      have : seed (i.castLE (by omega)) = 1 := by fin_cases i <;> rfl
      simp [coord, InV, this]
    · have hv : x - y ≠ 0 := sub_ne_zero.2 hxy
      rw [Matrix.of_apply]
      by_cases hex : ∃ k, InV (z k) (x - y)
      · obtain ⟨k, hk⟩ := hex
        obtain ⟨h1, -, h3⟩ := hV _ hv k hk
        rw [coord_of_ne hxy h1]
        by_cases hki : k = i
        · subst hki; simp [hk]
        · have : ¬ InV (z i) (x - y) := fun h => hki (h3 i h).symm
          simp [this, Fin.ext_iff] at hki ⊢
          exact hki
      · rw [coord_of_ne hxy (hN _ hex)]
        push Not at hex
        have := i.2
        rw [ite_eq_right (hex i), ite_eq_right]
        split_ifs <;> simp [Fin.ext_iff] <;> omega
  have e6 : coord seed (fun x y => l (x - y)) 6 = Matrix.of fun x y : Fin 4 → K => R (x - y) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.of_apply, sub_self, R_zero]; simp [coord, seed]
    · have hv : x - y ≠ 0 := sub_ne_zero.2 hxy
      rw [Matrix.of_apply]
      by_cases hex : ∃ k, InV (z k) (x - y)
      · obtain ⟨k, hk⟩ := hex
        obtain ⟨h1, h2, -⟩ := hV _ hv k hk
        rw [coord_of_ne hxy h1, h2, ite_eq_right]
        have := k.2
        simp [Fin.ext_iff]; omega
      · rw [coord_of_ne hxy (hN _ hex)]
        rcases R_mem hv with h | h <;> simp [h]
  have e4 : coord seed (fun x y => l (x - y)) 5 = (Matrix.of fun x y : Fin 4 → K => (1 : ℤ)) -
      (Matrix.of fun x y : Fin 4 → K => R (x - y)) -
      ∑ i, Matrix.of fun x y : Fin 4 → K => if InV (z i) (x - y) then (1 : ℤ) else 0 := by
    ext x y
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.sum_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, R_zero]; simp [coord, seed, InV]
    · have hv : x - y ≠ 0 := sub_ne_zero.2 hxy
      by_cases hex : ∃ k, InV (z k) (x - y)
      · obtain ⟨k, hk⟩ := hex
        obtain ⟨h1, h2, h3⟩ := hV _ hv k hk
        rw [coord_of_ne hxy h1, h2, ite_eq_right, Finset.sum_eq_single k]
        · simp [hk]
        · intro b _ hb
          exact ite_eq_right fun h => hb (h3 b h)
        · simp
        · have := k.2
          simp [Fin.ext_iff]; omega
      · rw [coord_of_ne hxy (hN _ hex)]
        push Not at hex
        rcases R_mem hv with h | h <;> simp [h, hex]
  have hq : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
  have h5 : ∀ i : Fin 5, FacRank (coord seed (fun x y => l (x - y)) (i.castLE (by omega)))
      (61 * Fintype.card K ^ 2) := fun i => by
    rw [e5]; exact (facRank_V (z i)).mono (by omega)
  have h6 : FacRank (coord seed (fun x y => l (x - y)) 6) (61 * Fintype.card K ^ 2) := by
    rw [e6]; exact facRank_R.mono (by omega)
  have h4 : FacRank (coord seed (fun x y => l (x - y)) 5) (61 * Fintype.card K ^ 2) := by
    rw [e4]
    refine ((FacRank.ones.sub facRank_R).sub
      (FacRank.sum univ fun i _ => facRank_V (z i))).mono ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  fin_cases i
  · exact h5 0
  · exact h5 1
  · exact h5 2
  · exact h5 3
  · exact h5 4
  · exact h4
  · exact h6

end OverField

/-- The vector `e₁ + e₂ + e₃ + e₄ + e₅ - 2 e₆ - 2 e₇` is attainable. -/
theorem attainable_seed : Attainable seed := by
  classical
  refine ⟨61 * 25 ^ 3, fun n => ?_⟩
  set m := Nat.sqrt n + 1 with hm
  set j := Nat.log 25 m + 1 with hj
  have h1 : m < 25 ^ j := Nat.lt_pow_succ_log_self (by norm_num) m
  have h2 : 25 ^ j ≤ 25 * m := by
    rw [hj, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 25 (by omega))
  let K := GaloisField 5 (j + 2)
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 5 ^ (j + 2) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 5 (j + 2) (by omega)
  have hsq : Fintype.card K ^ 2 = 25 ^ j * 625 := by
    rw [hcard, ← pow_mul, mul_comm, pow_mul, pow_add]; norm_num
  obtain ⟨z, hz⟩ := exists_parameters (K := K) (by
    rw [hcard, show 125 = 5 ^ 3 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨c, hc, hr⟩ := seed_witness z hz
  obtain ⟨e⟩ : Nonempty (Fin n ↪ (Fin 4 → K)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      show Fintype.card K ^ 4 = Fintype.card K ^ 2 * Fintype.card K ^ 2 by ring, hsq]
    have : n < m * m := Nat.lt_succ_sqrt n
    nlinarith
  refine ⟨fun x y => c (e x) (e y), fun x y => hc _ _, fun i => ?_⟩
  rw [coord_submatrix]
  refine ((hr i).submatrix _ _).mono ?_
  rw [hsq]
  omega

end BukhPrimitiveRelations
