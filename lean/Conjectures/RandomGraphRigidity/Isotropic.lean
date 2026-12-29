import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting isotropic tuples over a finite field

For a symmetric bilinear form `B` of rank `ρ` on a space of dimension `n` over a field with `q`
elements, `q` odd, the number of `k`-tuples that are pairwise orthogonal, and orthogonal to
themselves, is at most `3 ^ k * q ^ (n k - c)`.  This is the counting form of Lemma 7 of the text on
complements of bounded-degree graphs, which bounds the dimension of the same set.
-/

open Finset Module

namespace RandomGraphRigidity

set_option linter.unusedSectionVars false

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [Fintype E] [DecidableEq E]

open Classical in
theorem card_mem_submodule (S : Submodule K E) :
    #(univ.filter fun x => x ∈ S) = Fintype.card K ^ finrank K S := by
  rw [← Module.card_eq_pow_finrank (K := K) (V := S), Fintype.card_subtype]

theorem card_line_zeros {B : LinearMap.BilinForm K E} (hB : B.IsSymm) {u : E} (hu : B u u ≠ 0)
    (x : E) : #(univ.filter fun t : K => B (x + t • u) (x + t • u) = 0) ≤ 2 := by
  let P : Polynomial K := .C (B u u) * .X ^ 2 + .C (2 * B x u) * .X + .C (B x x)
  have hdeg : P.natDegree = 2 := Polynomial.natDegree_quadratic hu
  have hP : P ≠ 0 := fun h => by rw [h] at hdeg; simp at hdeg
  have h1 : (univ.filter fun t : K => B (x + t • u) (x + t • u) = 0) ⊆ P.roots.toFinset := by
    intro t ht
    have h2 := (mem_filter.1 ht).2
    have h3 : B u x = B x u := hB.eq u x
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h3] at h2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    linear_combination h2
  calc _ ≤ #P.roots.toFinset := card_le_card h1
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 2 := hdeg ▸ Polynomial.card_roots' P

open Classical in
/-- A quadratic form that is not zero on `U` has few zeros in `U`. -/
theorem card_zeros {B : LinearMap.BilinForm K E} (hB : B.IsSymm) {U : Submodule K E} {u : E}
    (huU : u ∈ U) (hu : B u u ≠ 0) :
    Fintype.card K * #(univ.filter fun x => x ∈ U ∧ B x x = 0) ≤
      2 * Fintype.card K ^ finrank K U := by
  have h1 : ∀ t : K, #(univ.filter fun x => x ∈ U ∧ B (x + t • u) (x + t • u) = 0) =
      #(univ.filter fun x => x ∈ U ∧ B x x = 0) := by
    intro t
    refine Finset.card_bij (fun x _ => x + t • u) ?_ (fun x _ y _ h => add_right_cancel h) ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨add_mem hx.1 (U.smul_mem t huU), hx.2⟩
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨y - t • u, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, sub_add_cancel]
      exact ⟨sub_mem hy.1 (U.smul_mem t huU), hy.2⟩
  have h2 : Fintype.card K * #(univ.filter fun x => x ∈ U ∧ B x x = 0) =
      ∑ t : K, #((univ.filter fun x => x ∈ U).filter
        fun x => B (x + t • u) (x + t • u) = 0) := by
    simp only [Finset.filter_filter, h1, sum_const, card_univ, smul_eq_mul]
  have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset K))
    (t := univ.filter fun x => x ∈ U) (fun (t : K) (x : E) => B (x + t • u) (x + t • u) = 0)
  unfold bipartiteAbove bipartiteBelow at h3
  rw [h2, h3, ← card_mem_submodule U]
  calc _ ≤ ∑ x ∈ univ.filter (fun x => x ∈ U), 2 :=
        Finset.sum_le_sum fun x _ => card_line_zeros hB hu x
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The dimension of the radical of `B`. -/
noncomputable def rad (B : LinearMap.BilinForm K E) : ℕ := finrank K (B.orthogonal ⊤)

theorem finrank_orth {B : LinearMap.BilinForm K E} (hB : B.IsSymm) {X : Submodule K E}
    (hX : B.orthogonal ⊤ ≤ X) : finrank K X + finrank K (B.orthogonal X) = finrank K E + rad B := by
  rw [LinearMap.BilinForm.finrank_add_finrank_orthogonal hB.isRefl, inf_eq_right.2 hX, rad]

/-- An isotropic space that contains the radical has at most half of the remaining dimension. -/
theorem isotropic_dim {B : LinearMap.BilinForm K E} (hB : B.IsSymm) {X : Submodule K E}
    (hX : B.orthogonal ⊤ ≤ X) (hX' : X ≤ B.orthogonal X) :
    2 * finrank K X ≤ finrank K E + rad B := by
  have h1 := finrank_orth hB hX
  have h2 := Submodule.finrank_mono hX'
  omega

open Classical in
/-- There are few isotropic vectors in the orthogonal space of `X` outside of `X`. -/
theorem card_new {B : LinearMap.BilinForm K E} (hB : B.IsSymm) (h2 : (2 : K) ≠ 0)
    {X : Submodule K E} (hX : B.orthogonal ⊤ ≤ X) (hX' : X ≤ B.orthogonal X) :
    Fintype.card K * #(univ.filter fun x => x ∈ B.orthogonal X ∧ B x x = 0 ∧ x ∉ X) ≤
      2 * Fintype.card K ^ finrank K (B.orthogonal X) := by
  by_cases h : ∃ u ∈ B.orthogonal X, B u u ≠ 0
  · obtain ⟨u, huU, hu⟩ := h
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (card_zeros hB huU hu)
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  · push Not at h
    have h3 : B.orthogonal X ≤ B.orthogonal (B.orthogonal X) := by
      intro x hx y hy
      have h4 := h (y + x) (add_mem hy hx)
      have h5 : B x y = B y x := hB.eq x y
      simp only [map_add, LinearMap.add_apply, h x hx, h y hy, h5] at h4
      have h6 : 2 * B y x = 0 := by linear_combination h4
      exact (mul_eq_zero.1 h6).resolve_left h2
    have h4 := finrank_orth hB hX
    have h5 := finrank_orth hB (hX.trans hX')
    have h6 : X = B.orthogonal X := by
      refine Submodule.eq_of_le_of_finrank_le hX' ?_
      have := Submodule.finrank_mono h3
      omega
    have h7 : (univ.filter fun x => x ∈ B.orthogonal X ∧ B x x = 0 ∧ x ∉ X) = ∅ := by
      refine filter_eq_empty_iff.2 fun x _ hx => hx.2.2 ?_
      rw [h6]; exact hx.1
    rw [h7]; simp

open Classical in
/-- The pairwise orthogonal isotropic `t`-tuples in the orthogonal space of `X`. -/
noncomputable def iso (B : LinearMap.BilinForm K E) (t : ℕ) (X : Submodule K E) :
    Finset (Fin t → E) :=
  univ.filter fun b => (∀ i, b i ∈ B.orthogonal X) ∧ ∀ i j, B (b i) (b j) = 0

open Classical in
theorem iso_succ_le (B : LinearMap.BilinForm K E) (t : ℕ) (X : Submodule K E) :
    #(iso B (t + 1) X) ≤ ∑ x ∈ univ.filter (fun x => x ∈ B.orthogonal X ∧ B x x = 0),
      #(iso B t (X ⊔ Submodule.span K {x})) := by
  have h : iso B (t + 1) X ⊆ (univ.filter (fun x => x ∈ B.orthogonal X ∧ B x x = 0)).biUnion
      fun x => (iso B t (X ⊔ Submodule.span K {x})).image (Fin.cons x) := by
    intro b hb
    obtain ⟨h1, h2⟩ := (mem_filter.1 hb).2
    refine mem_biUnion.2 ⟨b 0, mem_filter.2 ⟨mem_univ _, h1 0, h2 0 0⟩, mem_image.2 ⟨Fin.tail b, ?_, ?_⟩⟩
    · refine mem_filter.2 ⟨mem_univ _, fun i => ?_, fun i j => h2 _ _⟩
      intro y hy
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy2
      have h3 : B y1 (b i.succ) = 0 := h1 i.succ y1 hy1
      change B (y1 + c • b 0) (b i.succ) = 0
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h3, h2, smul_zero, add_zero]
    · exact Fin.cons_self_tail b
  exact (card_le_card h).trans (card_biUnion_le.trans
    (Finset.sum_le_sum fun x _ => card_image_le))

/-- The codimension of the tuples with `i` steps that increase the dimension, twice. -/
def cod (ρ t j i : ℤ) : ℤ := 2 * (i * j) + i * (i + 1) + 2 * ((t - i) * (ρ - j - i))

theorem card_iso_le {B : LinearMap.BilinForm K E} (hB : B.IsSymm) (h2 : (2 : K) ≠ 0) (ρ : ℕ)
    (hρ : rad B + ρ = finrank K E) (t : ℕ) :
    ∀ (j : ℕ) (X : Submodule K E), B.orthogonal ⊤ ≤ X → X ≤ B.orthogonal X →
      finrank K X = rad B + j → ∀ e : ℕ,
      (∀ i : ℕ, i ≤ t → 2 * (i + j) ≤ ρ →
        2 * (finrank K E * t : ℤ) ≤ 2 * e + cod ρ t j i) →
      #(iso B t X) ≤ 3 ^ t * Fintype.card K ^ e := by
  classical
  have hq : 0 < Fintype.card K := Fintype.card_pos
  induction t with
  | zero =>
    intro j X _ _ _ e _
    have h1 : #(iso B 0 X) ≤ 1 := by
      refine (card_le_univ _).trans ?_
      simp
    exact h1.trans (by simpa using Nat.one_le_pow _ _ hq)
  | succ t ih =>
    intro j X hX hX' hj e he
    have hjρ : 2 * j ≤ ρ := by
      have := isotropic_dim hB hX hX'
      omega
    have horth := finrank_orth hB hX
    set q := Fintype.card K with hqdef
    -- the exponent is at least the dimension of `X`
    have he0 : rad B + j ≤ e := by
      have h1 := he 0 (Nat.zero_le _) (by omega)
      unfold cod at h1
      have h3 : (finrank K E : ℤ) = rad B + ρ := by exact_mod_cast hρ.symm
      push_cast at h1
      rw [h3] at h1
      have h4 : (0 : ℤ) ≤ t * (rad B + j) := by positivity
      have h5 : ((rad B + j : ℕ) : ℤ) ≤ e := by push_cast; linarith
      exact_mod_cast h5
    obtain ⟨e₁, rfl⟩ := Nat.exists_eq_add_of_le he0
    have hstay : #(iso B t X) ≤ 3 ^ t * q ^ e₁ := by
      refine ih j X hX hX' hj e₁ fun i hi hij => ?_
      have h1 := he i (by omega) hij
      unfold cod at h1 ⊢
      have h3 : (finrank K E : ℤ) = rad B + ρ := by exact_mod_cast hρ.symm
      push_cast at h1
      rw [h3] at h1 ⊢
      have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
      linarith
    have hsplit : #(iso B (t + 1) X) ≤ q ^ (rad B + j) * (3 ^ t * q ^ e₁) +
        ∑ x ∈ univ.filter (fun x => x ∈ B.orthogonal X ∧ B x x = 0 ∧ x ∉ X),
          #(iso B t (X ⊔ Submodule.span K {x})) := by
      refine (iso_succ_le B t X).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => x ∈ X)]
      refine Nat.add_le_add ?_ (le_of_eq ?_)
      · calc _ ≤ ∑ x ∈ univ.filter (fun x => x ∈ X), 3 ^ t * q ^ e₁ := by
              refine (Finset.sum_le_sum fun x hx => ?_).trans
                (Finset.sum_le_sum_of_subset (fun x hx => ?_))
              · have hxX := (mem_filter.1 hx).2
                rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hxX)]
                exact hstay
              · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
          _ = _ := by rw [sum_const, smul_eq_mul, card_mem_submodule, hj]
      · rw [filter_filter]
        simp only [and_assoc]
    by_cases hcase : 2 * (j + 1) ≤ ρ
    · -- the exponent for the steps that increase the dimension
      have he2 : finrank K E ≤ rad B + j + e₁ + (j + 1) := by
        have h1 := he 1 (by omega) (by omega)
        unfold cod at h1
        have h3 : (finrank K E : ℤ) = rad B + ρ := by exact_mod_cast hρ.symm
        push_cast at h1
        have h4 : (0 : ℤ) ≤ t * (finrank K E - ρ + j + 1) := by
          have h6 : (finrank K E : ℤ) - ρ + j + 1 = rad B + j + 1 := by rw [h3]; ring
          rw [h6]; positivity
        have h5 : (finrank K E : ℤ) ≤ ((rad B + j + e₁ + (j + 1) : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast h5
      obtain ⟨e₂, he₂⟩ := Nat.exists_eq_add_of_le he2
      have hgrow : ∀ x ∈ univ.filter (fun x => x ∈ B.orthogonal X ∧ B x x = 0 ∧ x ∉ X),
          #(iso B t (X ⊔ Submodule.span K {x})) ≤ 3 ^ t * q ^ e₂ := by
        intro x hx
        obtain ⟨hx1, hx2, hx3⟩ := (mem_filter.1 hx).2
        refine ih (j + 1) _ (hX.trans le_sup_left) ?_ ?_ e₂ fun i hi hij => ?_
        · intro y hy z hz
          obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy2
          obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Submodule.mem_sup.1 hz
          obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hz2
          have a1 : B z1 y1 = 0 := hX' hy1 z1 hz1
          have a2 : B z1 x = 0 := hx1 z1 hz1
          have a3 : B x y1 = 0 := (show B x y1 = B y1 x from hB.eq x y1).trans (hx1 y1 hy1)
          change B (z1 + c' • x) (y1 + c • x) = 0
          simp [a1, a2, a3, hx2]
        · rw [Submodule.finrank_sup_span_singleton hx3, hj, add_assoc]
        · have h1 := he (i + 1) (by omega) (by omega)
          unfold cod at h1 ⊢
          have h3 : (finrank K E : ℤ) = rad B + ρ := by exact_mod_cast hρ.symm
          have h4 : (rad B + j + e₁ : ℤ) + (j + 1) = finrank K E + e₂ := by exact_mod_cast he₂
          push_cast at h1 ⊢
          rw [h3] at h1 h4 ⊢
          linarith
      have hcount := card_new hB h2 hX hX'
      set Z := univ.filter (fun x => x ∈ B.orthogonal X ∧ B x x = 0 ∧ x ∉ X) with hZ
      have h5 : ∑ x ∈ Z, #(iso B t (X ⊔ Submodule.span K {x})) ≤ #Z * (3 ^ t * q ^ e₂) :=
        (Finset.sum_le_sum hgrow).trans_eq (by rw [sum_const, smul_eq_mul])
      have h6 : q ^ (j + 1) * (#Z * q ^ e₂) ≤ q ^ (j + 1) * (2 * q ^ (rad B + j + e₁)) := by
        calc q ^ (j + 1) * (#Z * q ^ e₂) = q ^ j * q ^ e₂ * (q * #Z) := by ring
          _ ≤ q ^ j * q ^ e₂ * (2 * q ^ finrank K (B.orthogonal X)) :=
              Nat.mul_le_mul_left _ hcount
          _ = 2 * q ^ (j + e₂ + finrank K (B.orthogonal X)) := by ring
          _ = 2 * q ^ ((j + 1) + (rad B + j + e₁)) := by congr 2; omega
          _ = _ := by ring
      have h7 := Nat.le_of_mul_le_mul_left h6 (pow_pos hq _)
      calc _ ≤ _ := hsplit
        _ ≤ q ^ (rad B + j) * (3 ^ t * q ^ e₁) + #Z * (3 ^ t * q ^ e₂) := Nat.add_le_add_left h5 _
        _ = 3 ^ t * (q ^ (rad B + j + e₁) + #Z * q ^ e₂) := by ring
        _ ≤ 3 ^ t * (q ^ (rad B + j + e₁) + 2 * q ^ (rad B + j + e₁)) := by gcongr
        _ = _ := by ring
    · have hZ : (univ.filter fun x => x ∈ B.orthogonal X ∧ B x x = 0 ∧ x ∉ X) = ∅ := by
        refine filter_eq_empty_iff.2 fun x _ ⟨hx1, hx2, hx3⟩ => hcase ?_
        have h1 : X ⊔ Submodule.span K {x} ≤ B.orthogonal (X ⊔ Submodule.span K {x}) := by
          intro y hy z hz
          obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy2
          obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Submodule.mem_sup.1 hz
          obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hz2
          have a1 : B z1 y1 = 0 := hX' hy1 z1 hz1
          have a2 : B z1 x = 0 := hx1 z1 hz1
          have a3 : B x y1 = 0 := (show B x y1 = B y1 x from hB.eq x y1).trans (hx1 y1 hy1)
          change B (z1 + c' • x) (y1 + c • x) = 0
          simp [a1, a2, a3, hx2]
        have h3 := isotropic_dim hB (hX.trans le_sup_left) h1
        rw [Submodule.finrank_sup_span_singleton hx3, hj] at h3
        omega
      rw [hZ, sum_empty, add_zero] at hsplit
      calc _ ≤ _ := hsplit
        _ = 1 * (3 ^ t * q ^ (rad B + j + e₁)) := by ring
        _ ≤ 3 * (3 ^ t * q ^ (rad B + j + e₁)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring

end RandomGraphRigidity
