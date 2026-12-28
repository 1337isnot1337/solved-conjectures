import Conjectures.TournamentRank.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Lower bounds for the rank

`card_le_of_labels_le` bounds the order of an admissible matrix with distinct positive integer
labels at most `A` in terms of its rank, by reduction modulo two on a class of labels with the same
2-adic valuation. `card_le_mul_rank` is the bound for labels with few values.
-/

open Matrix

namespace TournamentRank

section Lower

variable {ι : Type*} [Fintype ι]

/-- `J - I` is its own inverse modulo two in even order. -/
theorem det_ne_zero_of_odd [DecidableEq ι] (hc : Even (Fintype.card ι)) (Q : Matrix ι ι ℤ)
    (h0 : ∀ i, Q i i = 0) (h1 : ∀ i j, i ≠ j → Odd (Q i j)) : Q.det ≠ 0 := by
  intro hdet
  let J : Matrix ι ι (ZMod 2) := of fun _ _ => 1
  have hQ : (Int.castRingHom (ZMod 2)).mapMatrix Q = J - 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [J, h0]
    · obtain ⟨k, hk⟩ := h1 i j hij
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [J, hij, hk, h2]
  have hJ : J * J = 0 := by
    ext i j
    simp only [J, Matrix.mul_apply, of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Matrix.zero_apply]
    exact (ZMod.natCast_eq_zero_iff_even).2 hc
  have h2 : J + J = 0 := by
    ext i j
    simpa using CharTwo.add_self_eq_zero (J i j)
  have hsq : (J - 1) * (J - 1) = 1 := by
    have : (J - 1) * (J - 1) = J * J - (J + J) + 1 := by noncomm_ring
    rw [this, hJ, h2]
    simp
  have hd := congrArg Matrix.det hsq
  rw [Matrix.det_mul, ← hQ, ← RingHom.map_det, hdet] at hd
  simp at hd

/-- Labels with the same number of factors two. -/
theorem card_class_le {a : ι → ℕ} {M : Matrix ι ι ℝ} (hM : Admissible (fun i => (a i : ℝ)) M)
    (k : ℕ) (S : Finset ι) (hS : ∀ i ∈ S, ∃ q, Odd q ∧ a i = 2 ^ k * q) :
    S.card ≤ M.rank + 1 := by
  classical
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := 2 * (S.card / 2)) (by omega)
  have hex : ∀ i j : T, ∃ q : ℤ, M i j = 2 ^ k * q ∧ (i = j → q = 0) ∧ (i ≠ j → Odd q) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ⟨0, by simp [hM.diag], fun _ => rfl, fun h => absurd rfl h⟩
    · have hij' : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
      obtain ⟨p, hp, hap⟩ := hS i (hTS i.2)
      obtain ⟨q, hq, haq⟩ := hS j (hTS j.2)
      rcases hM.entry i j hij' with h | h
      · exact ⟨p, by rw [h, hap]; push_cast; ring, fun h => absurd h hij,
          fun _ => by exact_mod_cast hp⟩
      · exact ⟨q, by rw [h, haq]; push_cast; ring, fun h => absurd h hij,
          fun _ => by exact_mod_cast hq⟩
  choose Q hQM hQ0 hQ1 using hex
  have hcard : Fintype.card T = 2 * (S.card / 2) := by simpa using hT
  have hdet : (of Q).det ≠ 0 := det_ne_zero_of_odd (by rw [hcard]; exact even_two_mul _) (of Q)
    (fun i => hQ0 i i rfl) fun i j h => hQ1 i j h
  have hsub : M.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι) =
      (2 ^ k : ℝ) • (Int.castRingHom ℝ).mapMatrix (of Q) := by
    ext i j
    simp [hQM]
  have hu : IsUnit (M.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι)) := by
    rw [Matrix.isUnit_iff_isUnit_det, hsub, Matrix.det_smul, ← RingHom.map_det, isUnit_iff_ne_zero]
    refine mul_ne_zero (by positivity) ?_
    simpa using hdet
  have h := Matrix.rank_submatrix_le M (Subtype.val : T → ι) (Subtype.val : T → ι)
  rw [Matrix.rank_of_isUnit _ hu, hcard] at h
  omega

/-- An explicit form of the lower bound: for distinct positive integer labels at most `A` and every
`t`, the order is at most `t (rank M + 1) + A / 2 ^ t`. -/
theorem card_le_of_labels_le {a : ι → ℕ} (ha : Function.Injective a) (hpos : ∀ i, 0 < a i) {A : ℕ}
    (hA : ∀ i, a i ≤ A) {M : Matrix ι ι ℝ} (hM : Admissible (fun i => (a i : ℝ)) M) (t : ℕ) :
    Fintype.card ι ≤ t * (M.rank + 1) + A / 2 ^ t := by
  classical
  have h2 : (0 : ℕ) < 2 ^ t := by positivity
  let D := Finset.univ.filter fun i => 2 ^ t ∣ a i
  let S : ℕ → Finset ι := fun k => Finset.univ.filter fun i => ∃ q, Odd q ∧ a i = 2 ^ k * q
  have hD : D.card ≤ A / 2 ^ t := by
    have h : D.card ≤ (Finset.Icc 1 (A / 2 ^ t)).card := by
      refine Finset.card_le_card_of_injOn (fun i => a i / 2 ^ t) ?_ ?_
      · intro i hi
        have hi' : 2 ^ t ∣ a i := (Finset.mem_filter.1 hi).2
        exact Finset.mem_coe.2 (Finset.mem_Icc.2
          ⟨Nat.div_pos (Nat.le_of_dvd (hpos i) hi') h2, Nat.div_le_div_right (hA i)⟩)
      · intro i hi j hj hij
        have hi' : 2 ^ t ∣ a i := (Finset.mem_filter.1 hi).2
        have hj' : 2 ^ t ∣ a j := (Finset.mem_filter.1 hj).2
        exact ha ((Nat.div_left_inj hi' hj').1 hij)
    simpa using h
  have hcov : (Finset.univ : Finset ι) ⊆ (Finset.range t).biUnion S ∪ D := by
    intro i _
    obtain ⟨k, q, hq, hk⟩ := Nat.exists_eq_two_pow_mul_odd (hpos i).ne'
    by_cases hkt : k < t
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2
        ⟨k, Finset.mem_range.2 hkt, Finset.mem_filter.2 ⟨Finset.mem_univ _, q, hq, hk⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [hk]
      exact (pow_dvd_pow 2 (not_lt.1 hkt)).mul_right q
  have hS : ((Finset.range t).biUnion S).card ≤ t * (M.rank + 1) := by
    refine (Finset.card_biUnion_le_card_mul _ _ (M.rank + 1) fun k _ => ?_).trans (by simp)
    exact card_class_le hM k (S k) fun i hi => (Finset.mem_filter.1 hi).2
  have h1 := Finset.card_le_card hcov
  have h3 := Finset.card_union_le ((Finset.range t).biUnion S) D
  rw [Finset.card_univ] at h1
  omega

/-- `b (J - I)` is invertible in order at least two. -/
theorem card_fiber_le {a : ι → ℝ} {M : Matrix ι ι ℝ} (hM : Admissible a M) {b : ℝ} (hb : b ≠ 0)
    (S : Finset ι) (hS : ∀ i ∈ S, a i = b) (h2 : 2 ≤ S.card) : S.card ≤ M.rank := by
  classical
  let J : Matrix S S ℝ := of fun _ _ => 1
  have hsub : M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι) = b • (J - 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [J, hM.diag]
    · have hij' : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
      have h : M i j = b := by
        rcases hM.entry i j hij' with h | h
        · rw [h, hS i i.2]
        · rw [h, hS j j.2]
      simp [J, hij, h]
  have hn : (0 : ℝ) < (S.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast h2
    linarith
  have hJ : J * J = (S.card : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hinv : (b • (J - 1)) * (b⁻¹ • (((S.card : ℝ) - 1)⁻¹ • J - 1)) = 1 := by
    have h1 : (J - 1) * (((S.card : ℝ) - 1)⁻¹ • J - 1) =
        ((S.card : ℝ) - 1)⁻¹ • (J * J) - J - ((S.card : ℝ) - 1)⁻¹ • J + 1 := by
      simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb, one_smul, h1, hJ]
    have h3 : ((S.card : ℝ) - 1)⁻¹ • (S.card : ℝ) • J - J - ((S.card : ℝ) - 1)⁻¹ • J = 0 := by
      ext i j
      simp only [J, Matrix.sub_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_one,
        Matrix.zero_apply]
      field_simp
      ring
    rw [h3, zero_add]
  have hu : IsUnit (M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) := by
    rw [hsub]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hinv)
  have h := Matrix.rank_submatrix_le M (Subtype.val : S → ι) (Subtype.val : S → ι)
  rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_coe] at h

/-- Part 2 of the theorem on few values: if the nonzero labels take at most `G` values and the order
`n` exceeds `G`, then the rank is at least `n / G`. Repeated labels are allowed. -/
theorem card_le_mul_rank {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {G : ℕ}
    (hG : (Set.range a).ncard ≤ G) (hn : G < Fintype.card ι) {M : Matrix ι ι ℝ}
    (hM : Admissible a M) : Fintype.card ι ≤ G * M.rank := by
  classical
  by_contra hlt
  push Not at hlt
  have hG' : (Finset.univ.image a).card ≤ G := by
    rwa [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hr : ∀ v ∈ Finset.univ.image a,
      (Finset.univ.filter fun i => a i = v).card ≤ max 1 M.rank := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
    by_cases h2 : 2 ≤ (Finset.univ.filter fun j => a j = a i).card
    · exact (card_fiber_le hM (ha i) _ (fun j hj => (Finset.mem_filter.1 hj).2) h2).trans
        (le_max_right _ _)
    · exact (by omega : _ ≤ 1).trans (le_max_left _ _)
  have h1 := Finset.card_le_mul_card_image (f := a) Finset.univ (max 1 M.rank) hr
  rw [Finset.card_univ] at h1
  have h2 : max 1 M.rank * (Finset.univ.image a).card ≤ max 1 M.rank * G :=
    Nat.mul_le_mul_left _ hG'
  rcases le_total 1 M.rank with h | h
  · rw [max_eq_right h] at h1 h2
    linarith [mul_comm M.rank G]
  · rw [max_eq_left h] at h1 h2
    omega

end Lower

end TournamentRank
