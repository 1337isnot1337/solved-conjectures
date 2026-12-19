module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraNorm.lean
-- Import paths adapted for the shared package.

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Ring

/-!
Section 2. The finite-field norm along a line and the odd layers.
The line polynomial is constructed from the characteristic polynomial of
multiplication by minus the base point divided by the direction.
-/

@[expose] public section

open Polynomial Finset

namespace Erdos66

section NormLine

variable (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]

theorem norm_line_polynomial (u v : E) (hv : v ≠ 0) :
    ∃ P : K[X], (∀ t : K, P.eval t = Algebra.norm K (u + t • v)) ∧
      P.natDegree ≤ Module.finrank K E ∧ P.coeff (Module.finrank K E) = Algebra.norm K v := by
  let f := Algebra.lmul K E (-(u / v))
  refine ⟨C (Algebra.norm K v) * f.charpoly, ?_, ?_, ?_⟩
  · intro t
    have hm : algebraMap K (Module.End K E) t = Algebra.lmul K E (algebraMap K E t) :=
      ((Algebra.lmul K E).commutes t).symm
    have hfactor : v * (algebraMap K E t - -(u / v)) = u + t • v := by
      rw [sub_neg_eq_add, mul_add, mul_div_cancel₀ _ hv, Algebra.smul_def, mul_comm v, add_comm]
    rw [eval_mul, eval_C, LinearMap.eval_charpoly, hm]
    unfold f
    rw [← map_sub, ← Algebra.norm_apply, ← map_mul, hfactor]
  · exact (natDegree_C_mul_le _ _).trans f.charpoly_natDegree.le
  · rw [coeff_C_mul, ← f.charpoly_natDegree, f.charpoly_monic.coeff_natDegree, mul_one]

theorem odd_norm_difference_polynomial (u v : E) (hodd : Odd (Module.finrank K E)) :
    ∃ P : K[X],
      (∀ t : K, P.eval t = Algebra.norm K (u + t • v) - Algebra.norm K (u - t • v)) ∧
      P.natDegree ≤ Module.finrank K E ∧
      P.coeff (Module.finrank K E) = 2 * Algebra.norm K v ∧ (v = 0 → P = 0) := by
  by_cases hv : v = 0
  · subst v
    exact ⟨0, by simp⟩
  obtain ⟨P, hp, dp, cp⟩ := norm_line_polynomial K u v hv
  obtain ⟨Q, hq, dq, cq⟩ := norm_line_polynomial K u (-v) (neg_ne_zero.mpr hv)
  have hn : Algebra.norm K (-v) = -Algebra.norm K v := by
    calc
      _ = Algebra.norm K (algebraMap K E (-1) * v) := by simp
      _ = _ := by rw [map_mul, Algebra.norm_algebraMap, hodd.neg_one_pow, neg_one_mul]
  refine ⟨P - Q, ?_, (natDegree_sub_le _ _).trans (max_le dp dq), ?_, fun h ↦ (hv h).elim⟩
  · intro t
    rw [eval_sub, hp, hq, smul_neg, sub_eq_add_neg u]
  · rw [coeff_sub, cp, cq, hn, sub_neg_eq_add, two_mul]

end NormLine

section Layers

variable {K : Type*} [Field K] {k : ℕ}
    {E : Fin k → Type*} [∀ i, Field (E i)] [∀ i, Algebra K (E i)]
    [∀ i, FiniteDimensional K (E i)]

noncomputable def layeredNorm (K : Type*) [Field K] {k : ℕ} {E : Fin k → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra K (E i)] (v : ∀ i, E i) : K :=
  ∑ i, Algebra.norm K (v i)

/-- If the direction is nonzero, the largest moving layer has an uncancelled odd term. -/
theorem layered_norm_difference (h2 : (2 : K) ≠ 0)
    (dims : ∀ i, Module.finrank K (E i) = 2 * i.val + 1)
    (y h : ∀ i, E i) (hh : h ≠ 0) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree < 2 * k ∧
      ∀ t : K, P.eval t = layeredNorm K (y + t • h) - layeredNorm K (y - t • h) := by
  classical
  have block (i : Fin k) :
      ∃ P : K[X],
        (∀ t : K, P.eval t = Algebra.norm K (y i + t • h i) -
          Algebra.norm K (y i - t • h i)) ∧
        P.natDegree ≤ 2 * i.val + 1 ∧
        P.coeff (2 * i.val + 1) = 2 * Algebra.norm K (h i) ∧ (h i = 0 → P = 0) := by
    simpa only [dims i] using
      odd_norm_difference_polynomial K (y i) (h i) ⟨i.val, dims i⟩
  choose P he hd hc hz using block
  let J := univ.filter fun i ↦ h i ≠ 0
  have hJ : J.Nonempty := by
    by_contra hempty
    apply hh
    funext i
    by_contra hi
    exact hempty ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := J.exists_max_image Fin.val hJ
  have hi' : h i ≠ 0 := (mem_filter.mp hi).2
  have hcoeff : (∑ j, P j).coeff (2 * i.val + 1) = 2 * Algebra.norm K (h i) := by
    rw [finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _), hc]
    intro j _ hji
    by_cases hj : h j = 0
    · rw [hz j hj, coeff_zero]
    have hle := hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    have hlt : j.val < i.val := lt_of_le_of_ne hle (fun e ↦ hji (Fin.ext e))
    exact coeff_eq_zero_of_natDegree_lt ((hd j).trans_lt (by omega))
  refine ⟨∑ i, P i, ?_, ?_, ?_⟩
  · intro heq
    rw [heq, coeff_zero] at hcoeff
    exact (mul_ne_zero h2 (Algebra.norm_ne_zero_iff.mpr hi')) hcoeff.symm
  · have hd' : (∑ j, P j).natDegree ≤ 2 * k - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (hd j).trans (by omega)
    exact hd'.trans_lt (Nat.sub_lt (by have := i.isLt; omega) (by decide))
  · intro t
    simp only [eval_finsetSum, he, layeredNorm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      sum_sub_distrib]

end Layers

section Collision

variable {K : Type*} [Field K] {k : ℕ} {ι : Type*}

/-- A nonzero polynomial of degree below twice the threshold cannot vanish at
both signs of the radii of that many pairs with distinct nonzero squares. -/
theorem signed_roots_lt (h2 : (2 : K) ≠ 0) (P : K[X]) (hp : P ≠ 0)
    (hd : P.natDegree < 2 * k) (s : Finset ι) (r : ι → K)
    (hr : ∀ i ∈ s, r i ≠ 0)
    (hinj : Set.InjOn (fun i ↦ (r i)^2) (s : Set ι))
    (hroot : ∀ i ∈ s, P.eval (r i) = 0 ∧ P.eval (-r i) = 0) :
    s.card < k := by
  classical
  have hi : Set.InjOn r (s : Set ι) :=
    fun _ ha _ hb e ↦ hinj ha hb (congrArg (fun x : K ↦ x ^ 2) e)
  have hj : Set.InjOn (fun i ↦ -r i) (s : Set ι) :=
    fun _ ha _ hb e ↦ hi ha hb (neg_injective e)
  have dis : Disjoint (s.image r) (s.image fun i ↦ -r i) := by
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨i, hsi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hsj, e⟩ := mem_image.mp hb
    have ej : i = j := hinj hsi hsj (by change r i ^ 2 = r j ^ 2; rw [← e, neg_sq])
    subst j
    exact (mul_ne_zero h2 (hr i hsi)) (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact e.symm)
  have hcard : (s.image r ∪ s.image fun i ↦ -r i).card ≤ P.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    apply (mem_roots hp).mpr
    rcases mem_union.mp hx with ha | hb
    · obtain ⟨i, hsi, rfl⟩ := mem_image.mp ha
      exact (hroot i hsi).1
    · obtain ⟨i, hsi, rfl⟩ := mem_image.mp hb
      exact (hroot i hsi).2
  rw [card_union_of_disjoint dis, card_image_of_injOn hi, card_image_of_injOn hj] at hcard
  omega

end Collision

private theorem odd_block_dimensions (k : ℕ) : (∑ i : Fin k, (2 * i.val + 1)) = k ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 * i + 1)]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

/-- The scalar coloring on exactly k² coordinates, for every odd prime.
The bound applies to every finite selection of symmetric pairs. -/
theorem exists_layered_coloring (p : ℕ) [Fact p.Prime] (hp : 2 < p) (k : ℕ) :
    ∃ C : (Fin (k ^ 2) → ZMod p) → ZMod p,
      ∀ (y h : Fin (k ^ 2) → ZMod p), h ≠ 0 →
      ∀ (s : Finset (ZMod p)), (∀ x ∈ s, x ≠ 0) →
        Set.InjOn (fun x ↦ x ^ 2) (s : Set (ZMod p)) →
        (∀ x ∈ s, C (y + x • h) = C (y - x • h)) → s.card < k := by
  let E := fun i : Fin k ↦ GaloisField p (2 * i.val + 1)
  have dims (i : Fin k) : Module.finrank (ZMod p) (E i) = 2 * i.val + 1 :=
    GaloisField.finrank p (by omega)
  have hdim : Module.finrank (ZMod p) (Fin (k ^ 2) → ZMod p) =
      Module.finrank (ZMod p) (∀ i, E i) := by
    rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype]
    simp only [dims, odd_block_dimensions]
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  refine ⟨fun x ↦ layeredNorm (ZMod p) (e x), ?_⟩
  intro y h hh s hs hinj heq
  obtain ⟨P, hP, hd, he⟩ :=
    layered_norm_difference h2 dims (e y) (e h) (fun h0 ↦ hh (e.map_eq_zero_iff.mp h0))
  refine signed_roots_lt h2 P hP hd s id hs hinj ?_
  intro t ht
  have eq := heq t ht
  simp only [map_add, map_sub, map_smul] at eq
  rw [id, he, he, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
  exact ⟨sub_eq_zero.mpr eq, sub_eq_zero.mpr eq.symm⟩

end Erdos66
