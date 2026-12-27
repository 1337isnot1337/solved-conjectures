import Mathlib.Tactic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

/-!
# A half-rank bound for testing the max-flow min-cut property

Formalization of `results/abdi-schwarcz-mfmc-test/PROOF.md`.

Let `H` be a finite family of sets on a finite ground set `V`.  The written theorem is for
clutters; neither the antichain condition nor nonemptiness of the members is needed as a
hypothesis (a family with an empty member has no cover, hence no failure).  Idealness is
integrality of the covering polyhedron: every extreme point of `coverPoly H` is an integer
vector.  A failure at weights `w` with cover value `t` means that no packing has `t` members.

* `two_mul_degree_le_rank`, `exists_least_hole`: the lemma on integer sums.
* `half_rank`: the theorem, for a failure of least cover value and then least total weight;
  `exists_least_failure` shows that a clutter without the max-flow min-cut property has one.
* `exists_small_failure`, `isMFMC_iff_small_tests`: the test with cover value at most
  `(n - 2) / 2` and total weight at most `(n + 1) ^ 2 / 8`.
* `isIdeal_restrict`: idealness passes to the restriction to a set of elements.
* `cycles_sharp`: two disjoint odd cycles show that the factor two in the lemma is sharp.
-/

namespace AbdiSchwarczMfmcTest

open Finset

/-! ## Cones over finitely many vectors -/

section Cone

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- A nonnegative combination can be rewritten on a linearly independent subfamily. -/
lemma exists_indep_rep (g : ι → E) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ S : Finset ι, ∃ d : ι → ℝ, (∀ i ∈ S, 0 < d i) ∧
      ∑ i ∈ S, d i • g i = ∑ i, c i • g i ∧ LinearIndependent ℝ (fun i : S => g i) := by
  classical
  let P : ℕ → Prop := fun n => ∃ S : Finset ι, S.card = n ∧ ∃ d : ι → ℝ,
    (∀ i ∈ S, 0 < d i) ∧ ∑ i ∈ S, d i • g i = ∑ i, c i • g i
  have hP : ∃ n, P n := by
    refine ⟨_, univ.filter (fun i => c i ≠ 0), rfl, c, ?_, ?_⟩
    · intro i hi
      exact lt_of_le_of_ne (hc i) (Ne.symm (mem_filter.1 hi).2)
    · refine sum_filter_of_ne (fun i _ h => ?_)
      intro h0
      exact h (by rw [h0, zero_smul])
  obtain ⟨S, hS, d, hd, hsum⟩ := Nat.find_spec hP
  refine ⟨S, d, hd, hsum, ?_⟩
  by_contra hdep
  obtain ⟨e, he, j, hj⟩ := Fintype.not_linearIndependent_iff.1 hdep
  -- a dependence on `S` with a positive coefficient
  obtain ⟨f, hf, i₀, hi₀, hpos⟩ : ∃ f : ι → ℝ, ∑ i ∈ S, f i • g i = 0 ∧ ∃ i ∈ S, 0 < f i := by
    let f : ι → ℝ := fun i => if h : i ∈ S then e ⟨i, h⟩ else 0
    have hf : ∑ i ∈ S, f i • g i = 0 := by
      rw [← he, ← sum_coe_sort S]
      refine sum_congr rfl (fun i _ => ?_)
      simp [f]
    have hfj : f j.1 = e j := by simp [f]
    rcases lt_or_gt_of_ne hj with h | h
    · refine ⟨-f, ?_, j.1, j.2, ?_⟩
      · simp [hf]
      · simpa [hfj] using h
    · exact ⟨f, hf, j.1, j.2, by rwa [hfj]⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_image (S.filter (fun i => 0 < f i)) (fun i => d i / f i)
    ⟨i₀, mem_filter.2 ⟨hi₀, hpos⟩⟩
  obtain ⟨hmS, hfm⟩ := mem_filter.1 hm
  set θ := d m / f m with hθ
  have hθ0 : 0 < θ := div_pos (hd m hmS) hfm
  let d' : ι → ℝ := fun i => d i - θ * f i
  have hd' : ∀ i ∈ S, 0 ≤ d' i := by
    intro i hi
    simp only [d', sub_nonneg]
    by_cases h : 0 < f i
    · exact (le_div_iff₀ h).1 (hmin i (mem_filter.2 ⟨hi, h⟩))
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hθ0.le (not_lt.1 h)) (hd i hi).le
  have hm0 : d' m = 0 := by
    simp only [d', hθ]
    field_simp
    ring
  have hlt : (S.filter (fun i => d' i ≠ 0)).card < S.card := by
    refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
    exact (mem_filter.1 (h hmS)).2 hm0
  refine Nat.find_min hP (hS ▸ hlt) ⟨_, rfl, d', ?_, ?_⟩
  · intro i hi
    rw [mem_filter] at hi
    obtain ⟨hiS, hne⟩ := hi
    exact lt_of_le_of_ne (hd' i hiS) (Ne.symm hne)
  · rw [← hsum]
    refine (sum_subset (filter_subset _ _) (fun i hi hn => ?_)).trans ?_
    · have h0 : d' i = 0 := by
        by_contra h
        exact hn (mem_filter.2 ⟨hi, h⟩)
      rw [h0, zero_smul]
    simp only [d', sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hf, smul_zero, sub_zero]

end Cone

section Farkas

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W]

omit [Fintype W] in
/-- A finitely generated cone is closed. -/
lemma isClosed_cone (g : ι → W → ℝ) :
    IsClosed {x : W → ℝ | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • g i} := by
  classical
  have key : {x : W → ℝ | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • g i} =
      ⋃ S ∈ {S : Finset ι | LinearIndependent ℝ (fun i : S => g i)},
        Fintype.linearCombination ℝ (fun i : S => g i) '' {c | ∀ i, 0 ≤ c i} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_image,
      Fintype.linearCombination_apply, exists_prop]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨S, d, hd, hsum, hli⟩ := exists_indep_rep g c hc
      refine ⟨S, hli, fun i => d i, fun i => (hd i i.2).le, ?_⟩
      rw [← hsum]
      exact sum_coe_sort S (fun i => d i • g i)
    · rintro ⟨S, _, c, hc, rfl⟩
      refine ⟨fun i => if h : i ∈ S then c ⟨i, h⟩ else 0, fun i => ?_, ?_⟩
      · dsimp only
        split
        · exact hc _
        · exact le_rfl
      · rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [hi]), ← sum_coe_sort S]
        exact sum_congr rfl (fun i _ => by simp [i.2])
  rw [key]
  refine Set.Finite.isClosed_biUnion (Set.toFinite _) (fun S hS => ?_)
  have hinj : Function.Injective (Fintype.linearCombination ℝ (fun i : S => g i)) :=
    linearIndependent_iff_injective_fintypeLinearCombination.1 hS
  refine (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hinj)).isClosedMap _ ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))

/-- Farkas' lemma. -/
lemma farkas (g : ι → W → ℝ) (b : W → ℝ)
    (hb : ¬ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • g i) :
    ∃ f : (W → ℝ) →L[ℝ] ℝ, (∀ i, 0 ≤ f (g i)) ∧ f b < 0 := by
  classical
  set C := {x : W → ℝ | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • g i} with hC
  have hconv : Convex ℝ C := by
    rintro x ⟨c, hc, rfl⟩ y ⟨d, hd, rfl⟩ a a' ha ha' _
    refine ⟨fun i => a * c i + a' * d i,
      fun i => add_nonneg (mul_nonneg ha (hc i)) (mul_nonneg ha' (hd i)), ?_⟩
    simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum]
  obtain ⟨f, u, hfb, hfC⟩ := geometric_hahn_banach_point_closed hconv (isClosed_cone g) hb
  have h0 : u < 0 := by
    have := hfC 0 ⟨0, fun _ => le_rfl, by simp⟩
    simpa using this
  refine ⟨f, fun i => ?_, hfb.trans h0⟩
  by_contra hneg
  push Not at hneg
  have ha : 0 ≤ u / f (g i) := (div_pos_of_neg_of_neg h0 hneg).le
  have hmem : (u / f (g i)) • g i ∈ C := by
    refine ⟨Pi.single i (u / f (g i)), fun j => ?_, ?_⟩
    · rw [Pi.single_apply]
      split
      · exact ha
      · exact le_rfl
    · rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
  have := hfC _ hmem
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
  exact lt_irrefl _ this

end Farkas

/-! ## The lemma on integer sums -/

section Lemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An integer vector as a real vector. -/
def toR (u : V → ℤ) : V → ℝ := fun v => (u v : ℝ)

/-- `u` lies in the nonnegative real cone of `A`. -/
def InCone (A : Finset (V → ℤ)) (u : V → ℤ) : Prop :=
  ∃ c : (V → ℤ) → ℝ, (∀ a ∈ A, 0 ≤ c a) ∧ toR u = ∑ a ∈ A, c a • toR a

/-- A sum of generators, with repetition, the empty sum included. -/
def IsSum (A : Finset (V → ℤ)) (u : V → ℤ) : Prop := u ∈ AddSubmonoid.closure (A : Set (V → ℤ))

/-- A hole: an integer vector of the cone which is not a sum of generators. -/
def IsHole (A : Finset (V → ℤ)) (u : V → ℤ) : Prop := InCone A u ∧ ¬ IsSum A u

/-- The real rank of the generators. -/
noncomputable def rank (A : Finset (V → ℤ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (toR '' (A : Set (V → ℤ))))

/-- A degree functional: one on each generator, integral on integer vectors. -/
structure IsDegree (A : Finset (V → ℤ)) (h : (V → ℝ) →ₗ[ℝ] ℝ) : Prop where
  one : ∀ a ∈ A, h (toR a) = 1
  int : ∀ u : V → ℤ, ∃ z : ℤ, h (toR u) = z

omit [Fintype V] [DecidableEq V] in
lemma toR_add (a b : V → ℤ) : toR (a + b) = toR a + toR b := by
  ext v; simp [toR]

omit [Fintype V] [DecidableEq V] in
lemma toR_sub (a b : V → ℤ) : toR (a - b) = toR a - toR b := by
  ext v; simp [toR]

omit [Fintype V] [DecidableEq V] in
lemma toR_sum {κ : Type*} (s : Finset κ) (f : κ → V → ℤ) :
    toR (∑ i ∈ s, f i) = ∑ i ∈ s, toR (f i) := by
  ext v; simp [toR]

omit [Fintype V] [DecidableEq V] in
lemma toR_nsmul (n : ℕ) (a : V → ℤ) : toR (n • a) = (n : ℝ) • toR a := by
  ext v; simp [toR]

omit [Fintype V] [DecidableEq V] in
lemma isSum_gen {A : Finset (V → ℤ)} {a : V → ℤ} (ha : a ∈ A) : IsSum A a :=
  AddSubmonoid.subset_closure ha

/-- Vectors whose reductions modulo two have no vanishing subsum are independent over `ℝ`. -/
lemma indep_of_no_even_subsum {κ : Type*} [Fintype κ] [DecidableEq κ] (m : κ → V → ℤ)
    (h : ∀ s : Finset κ, (∀ v, Even (∑ i ∈ s, m i v)) → s = ∅) :
    LinearIndependent ℝ (fun i => toR (m i)) := by
  classical
  let M : Matrix V κ ℤ := fun v i => m i v
  let M₂ : Matrix V κ (ZMod 2) := M.map (Int.castRingHom (ZMod 2))
  have hinj : LinearMap.ker M₂.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have hs := h (univ.filter (fun i => c i ≠ 0)) (fun v => by
      have hv : ∑ i, (m i v : ZMod 2) * c i = 0 := congrFun hc v
      rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_sum, sum_filter]
      refine Eq.trans ?_ hv
      refine sum_congr rfl (fun i _ => ?_)
      split
      · next hi => rw [h01 _ hi, mul_one]
      · next hi => rw [not_not.1 hi, mul_zero])
    funext i
    by_contra hi
    have : i ∈ univ.filter (fun i => c i ≠ 0) := mem_filter.2 ⟨mem_univ _, hi⟩
    simp [hs] at this
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  let N₂ : Matrix κ V (ZMod 2) := LinearMap.toMatrix' L
  have hN : N₂ * M₂ = 1 := by
    have := congrArg LinearMap.toMatrix' hL
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at this
  let N : Matrix κ V ℤ := fun i v => (N₂ i v).val
  have hNN : N.map (Int.castRingHom (ZMod 2)) = N₂ := by
    ext i v
    exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
  have hdet : (N * M).det ≠ 0 := by
    intro h0
    have := congrArg (Int.castRingHom (ZMod 2)) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hNN, hN, Matrix.det_one,
      map_zero] at this
    exact one_ne_zero this
  have hdetR : ((N * M).map (Int.castRingHom ℝ)).det ≠ 0 := by
    have := RingHom.map_det (Int.castRingHom ℝ) (N * M)
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    simpa using hdet
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 : (M.map (Int.castRingHom ℝ)).mulVec c = 0 := by
    funext v
    have := congrFun hc v
    rw [Finset.sum_apply] at this
    exact (sum_congr rfl (fun i _ => mul_comm _ _)).trans this
  have h2 : ((N * M).map (Int.castRingHom ℝ)).mulVec c = 0 := by
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetR h2) i

/-- Coefficients of an integer vector on independent integer vectors are rational. -/
lemma exists_common_denominator {κ : Type*} [Fintype κ] [DecidableEq κ] (m : κ → V → ℤ)
    (hli : LinearIndependent ℝ (fun i => toR (m i))) (c : κ → ℝ) (w : V → ℤ)
    (hw : toR w = ∑ i, c i • toR (m i)) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, ∃ z : ℤ, (q : ℝ) * c i = z := by
  classical
  let M : Matrix V κ ℚ := fun v i => (m i v : ℚ)
  have hinj : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro d hd
    have h0 : ∑ i, (d i : ℝ) • toR (m i) = 0 := by
      funext v
      have h1 : ∑ i, (m i v : ℚ) * d i = 0 := congrFun hd v
      have h2 := congrArg (fun x : ℚ => (x : ℝ)) h1
      simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] at h2
      rw [Finset.sum_apply, Pi.zero_apply]
      exact (sum_congr rfl (fun i _ => mul_comm _ _)).trans h2
    funext i
    have := Fintype.linearIndependent_iff.1 hli (fun i => (d i : ℝ)) h0 i
    exact_mod_cast this
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  let N : Matrix κ V ℚ := LinearMap.toMatrix' L
  have hN : N * M = 1 := by
    have := congrArg LinearMap.toMatrix' hL
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
      LinearMap.toMatrix'_toLin'] at this
  have hc : c = (N.map (Rat.castHom ℝ)).mulVec (toR w) := by
    have h1 : (M.map (Rat.castHom ℝ)).mulVec c = toR w := by
      funext v
      rw [congrFun hw v, Finset.sum_apply]
      refine sum_congr rfl (fun i _ => ?_)
      change ((m i v : ℚ) : ℝ) * c i = c i * (m i v : ℝ)
      rw [Rat.cast_intCast, mul_comm]
    rw [← h1, Matrix.mulVec_mulVec, ← Matrix.map_mul, hN,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  let r : κ → ℚ := fun i => ∑ v, N i v * (w v : ℚ)
  have hr : ∀ i, c i = (r i : ℝ) := by
    intro i
    rw [hc]
    simp [Matrix.mulVec, dotProduct, r, toR]
  refine ⟨∏ i, (r i).den, prod_pos (fun i _ => (r i).den_pos), fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (r i).den) (mem_univ i)
  refine ⟨(r i).num * k, ?_⟩
  have hq : ((∏ i, (r i).den : ℕ) : ℚ) * r i = ((r i).num * k : ℤ) := by
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num (r i)]
    ring
  rw [hr i]
  exact_mod_cast hq

section
variable {A : Finset (V → ℤ)} {h : (V → ℝ) →ₗ[ℝ] ℝ}

omit [Fintype V] [DecidableEq V] in
lemma degree_combination (hh : IsDegree A h) {u : V → ℤ} (s : Finset (V → ℤ)) (hs : s ⊆ A)
    (c : (V → ℤ) → ℝ) (hu : toR u = ∑ a ∈ s, c a • toR a) : h (toR u) = ∑ a ∈ s, c a := by
  rw [hu, map_sum]
  exact sum_congr rfl (fun a ha => by rw [map_smul, hh.one a (hs ha), smul_eq_mul, mul_one])

omit [DecidableEq V] in
lemma inCone_of_subset {u : V → ℤ} (s : Finset (V → ℤ)) (hs : s ⊆ A)
    (c : (V → ℤ) → ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) (hu : toR u = ∑ a ∈ s, c a • toR a) :
    InCone A u := by
  refine ⟨fun a => if a ∈ s then c a else 0, fun a _ => ?_, ?_⟩
  · dsimp only
    split
    · next ha => exact hc a ha
    · exact le_rfl
  · rw [hu, ← sum_subset hs (fun a _ ha => by simp [ha])]
    exact sum_congr rfl (fun a ha => by simp [ha])

omit [DecidableEq V] in
lemma card_le_rank (s : Finset (V → ℤ)) (hs : s ⊆ A)
    (hli : LinearIndependent ℝ (fun a : s => toR a.1)) : s.card ≤ rank A := by
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_coe] at h1
  rw [← h1]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨a, rfl⟩
  exact ⟨a.1, hs a.2, rfl⟩

/-- **Halving.** If every integer cone vector of degree below `t` is a sum, `rank A < 2 t`,
and `2 u` is a sum of generators, then `u` is a sum. -/
lemma isSum_of_two_nsmul (hh : IsDegree A h) (t : ℤ) (hr : (rank A : ℤ) < 2 * t)
    (hlow : ∀ u, InCone A u → h (toR u) < t → IsSum A u)
    (u : V → ℤ) (hu : IsSum A ((2 : ℕ) • u)) : IsSum A u := by
  classical
  obtain ⟨M, hM, hMs⟩ := AddSubmonoid.exists_multiset_of_mem_closure hu
  clear hu
  induction hn : M.card using Nat.strong_induction_on generalizing M u with
  | _ n ih =>
  rcases eq_or_ne M 0 with h0 | h0
  · have : u = 0 := by
      funext v
      have := congrFun hMs v
      simp [h0] at this
      simp; omega
    rw [this]; exact zero_mem _
  -- a minimal nonempty sublist with even sum
  let P : ℕ → Prop := fun k => ∃ N ≤ M, N ≠ 0 ∧ N.card = k ∧ ∃ x, N.sum = (2 : ℕ) • x
  have hP : ∃ k, P k := ⟨_, M, le_rfl, h0, rfl, u, hMs⟩
  obtain ⟨N, hNM, hN0, hNk, x, hx⟩ := Nat.find_spec hP
  have hmin : ∀ N' ≤ N, N' ≠ 0 → (∃ y, N'.sum = (2 : ℕ) • y) → N' = N := by
    intro N' hle hne hy
    refine Multiset.eq_of_le_of_card_le hle ?_
    rw [hNk]
    exact Nat.find_min' hP ⟨N', hle.trans hNM, hne, rfl, hy⟩
  have hNA : ∀ a ∈ N, a ∈ A := fun a ha => hM a (Multiset.mem_of_le hNM ha)
  have hxsum : IsSum A x := by
    by_cases hnd : N.Nodup
    swap
    · rw [Multiset.nodup_iff_le] at hnd
      push Not at hnd
      obtain ⟨a, ha⟩ := hnd
      have h2 : (a ::ₘ a ::ₘ 0).sum = (2 : ℕ) • a := by
        simp [two_mul]
      have := hmin _ ha (by simp) ⟨a, h2⟩
      have hxa : x = a := by
        rw [this, hx] at h2
        funext v
        have := congrFun h2 v
        simp at this
        omega
      rw [hxa]
      exact isSum_gen (hNA a (Multiset.mem_of_le ha (by simp)))
    obtain ⟨T, rfl⟩ : ∃ T : Finset (V → ℤ), N = T.val := ⟨⟨N, hnd⟩, rfl⟩
    have hTA : T ⊆ A := fun a ha => hNA a ha
    have hTsum : ∑ a ∈ T, a = (2 : ℕ) • x := by
      rw [← hx, sum_eq_multiset_sum, Multiset.map_id']
    have hxR : toR x = ∑ a ∈ T, (1 / 2 : ℝ) • toR a := by
      rw [← smul_sum, ← toR_sum, hTsum, toR_nsmul, smul_smul]
      norm_num
    have hdeg : h (toR x) = (T.card : ℝ) / 2 := by
      rw [degree_combination hh T hTA _ hxR, sum_const, nsmul_eq_mul]
      ring
    obtain ⟨s, hs⟩ := hh.int x
    have hcard : (T.card : ℤ) = 2 * s := by
      have : (T.card : ℝ) = 2 * s := by rw [← hs, hdeg]; ring
      exact_mod_cast this
    -- deleting one vector leaves an independent family
    have hrank : T.card ≤ rank A + 1 := by
      obtain ⟨a, ha⟩ : T.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        exact hN0 rfl
      have hli : LinearIndependent ℝ (fun b : T.erase a => toR b.1) := by
        refine indep_of_no_even_subsum (fun b : T.erase a => b.1) (fun U hU => ?_)
        by_contra hne
        let U' := U.map (Function.Embedding.subtype (fun b => b ∈ T.erase a))
        have hU' : U' ⊆ T.erase a := by
          intro b hb
          obtain ⟨b', _, rfl⟩ := mem_map.1 hb
          exact b'.2
        have hle : U'.val ≤ T.val := val_le_iff.2 (hU'.trans (erase_subset _ _))
        have heven : ∀ v, Even (∑ b ∈ U', b v) := by
          intro v
          rw [sum_map]
          exact hU v
        choose y hy using heven
        have := hmin _ hle (by
          rw [Ne, val_eq_zero]
          simpa [U'] using hne) ⟨y, by
          have : ∑ b ∈ U', b = (2 : ℕ) • y := by
            funext v
            rw [Finset.sum_apply, hy v]
            simp
            ring
          rw [← this, sum_eq_multiset_sum, Multiset.map_id']⟩
        have haU : a ∈ U' := by
          rw [val_inj] at this
          rw [this]; exact ha
        exact (mem_erase.1 (hU' haU)).1 rfl
      have := card_le_rank _ ((erase_subset a T).trans hTA) hli
      rw [card_erase_of_mem ha] at this
      omega
    have hxC : InCone A x := inCone_of_subset T hTA _ (fun _ _ => by norm_num) hxR
    have hst : s ≤ t := by omega
    rcases lt_or_eq_of_le hst with hlt | heq
    · exact hlow x hxC (by rw [hs]; exact_mod_cast hlt)
    have hdep : ¬ LinearIndependent ℝ (fun b : T => toR b.1) := by
      intro hli
      have := card_le_rank T hTA hli
      omega
    obtain ⟨e, he, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
    have hesum : ∑ i, e i = 0 := by
      have := congrArg h he
      rw [map_sum, map_zero] at this
      rw [← this]
      exact sum_congr rfl (fun i _ => by
        rw [map_smul, hh.one _ (hTA i.2), smul_eq_mul, mul_one])
    obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => |e i|) ⟨j₀, mem_univ _⟩
    have hD : 0 < |e j| := lt_of_lt_of_le (abs_pos.2 hj₀) (hj j₀ (mem_univ _))
    have hej : e j ≠ 0 := abs_pos.1 hD
    -- scale the dependence so that the coefficient at `j` becomes one
    let c : T → ℝ := fun i => 1 / 2 + e i / (2 * e j)
    have hcj : c j = 1 := by
      simp only [c]
      field_simp
      norm_num
    have hc0 : ∀ i, 0 ≤ c i := by
      intro i
      have h1 : |e i / (2 * e j)| ≤ 1 / 2 := by
        rw [abs_div, abs_mul, abs_two, div_le_iff₀ (by positivity)]
        linarith [hj i (mem_univ _)]
      have := (abs_le.1 h1).1
      simp only [c]; linarith
    have hxc : toR x = ∑ i : T, c i • toR i.1 := by
      have : ∑ i : T, (e i / (2 * e j)) • toR i.1 = 0 := by
        have : ∑ i : T, (e i / (2 * e j)) • toR i.1 = (2 * e j)⁻¹ • ∑ i : T, e i • toR i.1 := by
          rw [smul_sum]
          exact sum_congr rfl (fun i _ => by rw [smul_smul, div_eq_inv_mul])
        rw [this, he, smul_zero]
      simp only [c, add_smul, sum_add_distrib]
      rw [this, add_zero, hxR, ← sum_coe_sort T]
    have hsub : toR (x - j.1) = ∑ i ∈ univ.erase j, c i • toR i.1 := by
      rw [toR_sub, hxc, ← sum_erase_add _ _ (mem_univ j), hcj, one_smul, add_sub_cancel_right]
    have hC : InCone A (x - j.1) := by
      let c' : (V → ℤ) → ℝ := fun a => if ha : a ∈ T then c ⟨a, ha⟩ else 0
      refine inCone_of_subset (T.erase j.1) ((erase_subset _ _).trans hTA) c' (fun a _ => ?_) ?_
      · simp only [c']
        split
        · exact hc0 _
        · exact le_rfl
      · rw [hsub]
        refine sum_bij (fun i _ => i.1) (fun i hi => ?_) (fun i _ i' _ e => Subtype.ext e)
          (fun a ha => ?_) (fun i _ => by simp [c'])
        · exact mem_erase.2 ⟨fun e => (mem_erase.1 hi).1 (Subtype.ext e), i.2⟩
        · obtain ⟨hne, haT⟩ := mem_erase.1 ha
          exact ⟨⟨a, haT⟩, mem_erase.2 ⟨fun e => hne (congrArg Subtype.val e), mem_univ _⟩, rfl⟩
    have hjA := hTA j.2
    have hlt : h (toR (x - j.1)) < t := by
      rw [toR_sub, map_sub, hh.one _ hjA, hs, heq]
      linarith
    have := add_mem (hlow _ hC hlt) (isSum_gen hjA)
    rwa [sub_add_cancel] at this
  -- the remainder
  have hrest : (M - N).sum = (2 : ℕ) • (u - x) := by
    have h1 : (M - N).sum + N.sum = M.sum := by
      rw [← Multiset.sum_add, Multiset.sub_add_cancel hNM]
    rw [hMs, hx] at h1
    rw [smul_sub, ← h1, add_sub_cancel_right]
  have hcard : (M - N).card < n := by
    rw [Multiset.card_sub hNM, ← hn]
    have h1 := Multiset.card_pos.2 hN0
    have h2 := Multiset.card_le_card hNM
    omega
  have := ih _ hcard (u - x) (M - N)
    (fun a ha => hM a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)) hrest rfl
  have := add_mem this hxsum
  rwa [sub_add_cancel] at this

/-- **The lemma on integer sums.** A hole of least degree has degree at most half the rank. -/
theorem two_mul_degree_le_rank (hh : IsDegree A h) (w : V → ℤ) (hw : IsHole A w)
    (hmin : ∀ u, IsHole A u → h (toR w) ≤ h (toR u)) : 2 * h (toR w) ≤ rank A := by
  classical
  obtain ⟨t, ht⟩ := hh.int w
  rw [ht]
  by_contra hcon
  have hr : (rank A : ℤ) < 2 * t := by
    have : (rank A : ℝ) < 2 * t := lt_of_not_ge hcon
    exact_mod_cast this
  have hlow : ∀ u, InCone A u → h (toR u) < t → IsSum A u := by
    intro u hu hlt
    by_contra hns
    have := hmin u ⟨hu, hns⟩
    rw [ht] at this
    exact absurd hlt (not_lt.2 this)
  obtain ⟨⟨c, hc, hwc⟩, hns⟩ := hw
  -- a representation on an independent set
  obtain ⟨S', d', hd', hsum', hli'⟩ := exists_indep_rep (fun a : A => toR a.1) (fun a => c a)
    (fun a => hc a a.2)
  let S : Finset (V → ℤ) := S'.map (Function.Embedding.subtype (fun a => a ∈ A))
  let d : (V → ℤ) → ℝ := fun a => if ha : a ∈ A then d' ⟨a, ha⟩ else 0
  have hSA : S ⊆ A := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_map.1 ha
    exact b.2
  have hd : ∀ a ∈ S, 0 < d a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
    simpa [d] using hd' b hb
  have hwd : toR w = ∑ a ∈ S, d a • toR a := by
    rw [hwc, ← sum_coe_sort A, ← hsum', sum_map]
    exact sum_congr rfl (fun a _ => by simp [d])
  have hli : LinearIndependent ℝ (fun a : S => toR a.1) := by
    have hmem : ∀ a : S, ∃ b : S', b.1.1 = a.1 := by
      intro a
      obtain ⟨b, hb, e⟩ := mem_map.1 a.2
      exact ⟨⟨b, hb⟩, e⟩
    choose φ hφ using hmem
    have hφi : Function.Injective φ := by
      intro a b e
      apply Subtype.ext
      rw [← hφ a, ← hφ b, e]
    have h1 : LinearIndependent ℝ (fun a : S => toR (φ a).1.1) := hli'.comp φ hφi
    have h2 : (fun a : S => toR (φ a).1.1) = fun a : S => toR a.1 :=
      funext (fun a => congrArg toR (hφ a))
    rwa [h2] at h1
  have hdeg : (t : ℝ) = ∑ a ∈ S, d a := by rw [← ht, degree_combination hh S hSA d hwd]
  have hlt1 : ∀ a ∈ S, d a < 1 := by
    intro a ha
    by_contra h1
    push Not at h1
    have hsub : toR (w - a) = ∑ b ∈ S, (d b - if b = a then 1 else 0) • toR b := by
      simp only [sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul, sum_ite_eq', ite_eq_left ha,
        toR_sub, hwd]
    have hC : InCone A (w - a) := by
      refine inCone_of_subset S hSA _ (fun b hb => ?_) hsub
      split
      · next e => rw [e]; linarith
      · simpa using (hd b hb).le
    have h2 : h (toR (w - a)) < t := by
      rw [toR_sub, map_sub, hh.one a (hSA ha), ht]; linarith
    have := add_mem (hlow _ hC h2) (isSum_gen (hSA ha))
    rw [sub_add_cancel] at this
    exact hns this
  set z : V → ℤ := ∑ a ∈ S, a - w with hz
  have hzR : toR z = ∑ a ∈ S, (1 - d a) • toR a := by
    simp only [sub_smul, one_smul, sum_sub_distrib, hz, toR_sub, toR_sum, hwd]
  have hzsum : IsSum A z := by
    refine hlow z (inCone_of_subset S hSA _ (fun a ha => by linarith [hlt1 a ha]) hzR) ?_
    rw [degree_combination hh S hSA _ hzR, sum_sub_distrib, ← hdeg, sum_const, nsmul_eq_mul,
      mul_one]
    have h1 := card_le_rank S hSA hli
    have h2 : (S.card : ℤ) - t < t := by omega
    exact_mod_cast h2
  -- all large multiples are sums
  have hwS : toR w = ∑ a : S, d a.1 • toR a.1 := by
    rw [hwd]; exact (sum_coe_sort S (fun a => d a • toR a)).symm
  obtain ⟨q, hq, hqz⟩ := exists_common_denominator (fun a : S => a.1) hli (fun a => d a.1) w hwS
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ a ∈ S, (q : ℝ) ≤ N₀ * d a := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (∑ a ∈ S, (q : ℝ) / d a)
    refine ⟨N₀, fun a ha => ?_⟩
    rw [← div_le_iff₀ (hd a ha)]
    exact le_trans (single_le_sum (f := fun a => (q : ℝ) / d a)
      (fun b hb => div_nonneg (Nat.cast_nonneg _) (hd b hb).le) ha) hN₀
  have hlarge : ∀ N, N₀ ≤ N → IsSum A (N • w) := by
    intro N hN
    obtain ⟨j, hj, hdvd⟩ : ∃ j < q, q ∣ N + j := by
      refine ⟨(q - N % q) % q, Nat.mod_lt _ hq, ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
      have h1 := Nat.mod_lt N hq
      rcases Nat.eq_zero_or_pos (N % q) with h0 | h0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (show q - N % q < q by omega),
          Nat.add_sub_cancel' h1.le, Nat.mod_self]
    have hk : ∀ a ∈ S, ∃ k : ℕ, (k : ℝ) = (N + j) * d a - j := by
      intro a ha
      obtain ⟨m, hm⟩ := hdvd
      obtain ⟨y, hy⟩ := hqz ⟨a, ha⟩
      have h1 : ((N : ℝ) + j) * d a - j = ((m : ℤ) * y - j : ℤ) := by
        have h2 : ((N : ℝ) + j) = q * m := by exact_mod_cast hm
        push_cast
        rw [h2, ← hy]; ring
      have h3 : (0 : ℝ) ≤ (N + j) * d a - j := by
        have h4 := hN₀ a ha
        have h5 : (N₀ : ℝ) * d a ≤ N * d a :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (hd a ha).le
        have h6 : (j : ℝ) ≤ q := by exact_mod_cast hj.le
        have h7 : (0 : ℝ) ≤ j * d a := mul_nonneg (Nat.cast_nonneg _) (hd a ha).le
        nlinarith
      rw [h1] at h3 ⊢
      have h8 : (0 : ℤ) ≤ (m : ℤ) * y - j := by exact_mod_cast h3
      refine ⟨((m : ℤ) * y - j).toNat, ?_⟩
      exact_mod_cast Int.toNat_of_nonneg h8
    choose! k hk using hk
    have heq : N • w = j • z + ∑ a ∈ S, k a • a := by
      have : toR (N • w) = toR (j • z + ∑ a ∈ S, k a • a) := by
        rw [toR_add, toR_sum, toR_nsmul, toR_nsmul, hzR, hwd, smul_sum, smul_sum,
          ← sum_add_distrib]
        refine sum_congr rfl (fun a ha => ?_)
        rw [toR_nsmul, hk a ha, smul_smul, smul_smul, ← add_smul]
        congr 1
        ring
      funext v
      exact Int.cast_injective (congrFun this v)
    rw [heq]
    exact add_mem (nsmul_mem hzsum _)
      (sum_mem (fun a ha => nsmul_mem (isSum_gen (hSA ha)) _))
  have hhalve : ∀ m : ℕ, IsSum A (2 ^ m • w) → IsSum A w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro h1
      rw [pow_succ', mul_smul] at h1
      exact ih (isSum_of_two_nsmul hh t hr hlow _ h1)
  exact hns (hhalve N₀ (hlarge _ Nat.lt_two_pow_self.le))

/-- If there is a hole, there is one of least degree, and its degree is at most half the rank. -/
theorem exists_least_hole (hh : IsDegree A h) (hA : ∃ u, IsHole A u) :
    ∃ w, IsHole A w ∧ (∀ u, IsHole A u → h (toR w) ≤ h (toR u)) ∧ 2 * h (toR w) ≤ rank A := by
  classical
  have hnat : ∀ u, IsHole A u → ∃ n : ℕ, h (toR u) = n := by
    rintro u ⟨⟨c, hc, hu⟩, _⟩
    obtain ⟨z, hz⟩ := hh.int u
    have h0 : (0 : ℝ) ≤ z := by
      rw [← hz, degree_combination hh A subset_rfl c hu]
      exact sum_nonneg hc
    refine ⟨z.toNat, ?_⟩
    rw [hz]
    exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast h0)).symm
  have hP : ∃ n : ℕ, ∃ u, IsHole A u ∧ h (toR u) = n := by
    obtain ⟨u, hu⟩ := hA
    obtain ⟨n, hn⟩ := hnat u hu
    exact ⟨n, u, hu, hn⟩
  obtain ⟨w, hw, hwn⟩ := Nat.find_spec hP
  have hmin : ∀ u, IsHole A u → h (toR w) ≤ h (toR u) := by
    intro u hu
    obtain ⟨n, hn⟩ := hnat u hu
    rw [hwn, hn]
    exact_mod_cast Nat.find_min' hP ⟨u, hu, hn⟩
  exact ⟨w, hw, hmin, two_mul_degree_le_rank hh w hw hmin⟩

end
end Lemma

/-! ## Clutters -/

section Clutter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `B` meets every member. -/
def IsCover (H : Finset (Finset V)) (B : Finset V) : Prop := ∀ E ∈ H, (E ∩ B).Nonempty

/-- The weight of a set of elements. -/
def wt (w : V → ℕ) (B : Finset V) : ℕ := ∑ v ∈ B, w v

/-- The number of members of `P`, with repetition, through `v`. -/
def load (P : Multiset (Finset V)) (v : V) : ℕ := P.countP (fun E => v ∈ E)

/-- Members with repetition whose incidence vectors sum to at most `w`. -/
def IsPacking (H : Finset (Finset V)) (w : V → ℕ) (P : Multiset (Finset V)) : Prop :=
  (∀ E ∈ P, E ∈ H) ∧ ∀ v, load P v ≤ w v

/-- `t` is the minimum weight of a cover. -/
def IsCoverNumber (H : Finset (Finset V)) (w : V → ℕ) (t : ℕ) : Prop :=
  (∃ B, IsCover H B ∧ wt w B = t) ∧ ∀ B, IsCover H B → t ≤ wt w B

/-- `p` is the maximum size of a packing. -/
def IsPackingNumber (H : Finset (Finset V)) (w : V → ℕ) (p : ℕ) : Prop :=
  (∃ P, IsPacking H w P ∧ P.card = p) ∧ ∀ P, IsPacking H w P → P.card ≤ p

/-- The max-flow min-cut property. -/
def IsMFMC (H : Finset (Finset V)) : Prop :=
  ∀ w t, IsCoverNumber H w t → ∃ P, IsPacking H w P ∧ P.card = t

/-- The covering polyhedron. -/
def coverPoly (H : Finset (Finset V)) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∀ E ∈ H, 1 ≤ ∑ v ∈ E, x v}

/-- Ideal: every extreme point of the covering polyhedron is integral. -/
def IsIdeal (H : Finset (Finset V)) : Prop :=
  ∀ x ∈ Set.extremePoints ℝ (coverPoly H), ∀ v, ∃ z : ℤ, x v = z

/-- A failure of the max-flow min-cut property with cover value `t`. -/
def IsFailure (H : Finset (Finset V)) (w : V → ℕ) (t : ℕ) : Prop :=
  IsCoverNumber H w t ∧ ¬ ∃ P, IsPacking H w P ∧ P.card = t

/-- A failure of least cover value and, among those, least total weight. -/
def IsLeastFailure (H : Finset (Finset V)) (w : V → ℕ) (t : ℕ) : Prop :=
  IsFailure H w t ∧ ∀ w' t', IsFailure H w' t' → t < t' ∨ t = t' ∧ ∑ v, w v ≤ ∑ v, w' v

/-- The elements of positive weight. -/
def supp (w : V → ℕ) : Finset V := univ.filter (fun v => w v ≠ 0)

/-- The restriction to `S`: discard every member using an element outside `S`. -/
def restrict (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) := H.filter (· ⊆ S)

/-- A minimum-weight cover of the restriction to `S`. -/
def IsMinCoverOn (H : Finset (Finset V)) (w : V → ℕ) (S B : Finset V) : Prop :=
  B ⊆ S ∧ IsCover (restrict H S) B ∧ ∀ C ⊆ S, IsCover (restrict H S) C → wt w B ≤ wt w C

open Classical in
/-- The members of the restriction to the support which meet each minimum cover once. -/
noncomputable def exactMembers (H : Finset (Finset V)) (w : V → ℕ) : Finset (Finset V) :=
  (restrict H (supp w)).filter (fun E => ∀ B, IsMinCoverOn H w (supp w) B → (E ∩ B).card = 1)

/-- The incidence vector. -/
def incVec (E : Finset V) : V → ℤ := fun v => if v ∈ E then 1 else 0

/-- The real rank of the exact incidence vectors. -/
noncomputable def exactRank (H : Finset (Finset V)) (w : V → ℕ) : ℕ :=
  rank ((exactMembers H w).image incVec)

/-! ### Extreme points and idealness -/

/-- A proper convex combination of two numbers at least `m` equals `m` only if both do. -/
lemma eq_of_convex_eq {p q a b m : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (ha : m ≤ a) (hb : m ≤ b) (h : m = p * a + q * b) : a = m ∧ b = m := by
  have h1 := mul_nonneg hp.le (sub_nonneg.2 ha)
  have h2 := mul_nonneg hq.le (sub_nonneg.2 hb)
  have h3 : p * (a - m) + q * (b - m) = 0 := by linear_combination -h - m * hpq
  have h4 : p * (a - m) = 0 := by linarith
  have h5 : q * (b - m) = 0 := by linarith
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hp.ne'),
    sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hq.ne')⟩

/-- Lower the coordinates outside `S` to at most one. -/
def trunc (S : Finset V) (x : V → ℝ) : V → ℝ := fun v => if v ∈ S then x v else min (x v) 1

omit [Fintype V] in
lemma trunc_le (S : Finset V) (x : V → ℝ) (v : V) : trunc S x v ≤ x v := by
  unfold trunc; split
  · exact le_rfl
  · exact min_le_left _ _

omit [Fintype V] in
lemma trunc_mem {H : Finset (Finset V)} (S : Finset V) {x : V → ℝ} (hx : x ∈ coverPoly H) :
    trunc S x ∈ coverPoly H := by
  have h0 : ∀ v, 0 ≤ trunc S x v := by
    intro v; unfold trunc; split
    · exact hx.1 v
    · exact le_min (hx.1 v) zero_le_one
  refine ⟨h0, fun E hE => ?_⟩
  by_cases h : ∃ v ∈ E, trunc S x v ≠ x v
  · obtain ⟨v, hv, hne⟩ := h
    have h1 : trunc S x v = 1 := by
      unfold trunc at hne ⊢
      split
      · next hs => simp [hs] at hne
      · next hs =>
        rw [ite_eq_right hs] at hne
        exact min_eq_right (le_of_lt (lt_of_not_ge (fun h => hne (min_eq_left h))))
    rw [← h1]
    exact single_le_sum (fun u _ => h0 u) hv
  · push Not at h
    rw [sum_congr rfl h]
    exact hx.2 E hE

omit [Fintype V] [DecidableEq V] in
lemma isClosed_coverPoly (H : Finset (Finset V)) : IsClosed (coverPoly H) := by
  simp only [coverPoly, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter (fun v => isClosed_le continuous_const
    (continuous_apply v))) (isClosed_iInter (fun E => isClosed_iInter (fun _ => ?_)))
  exact isClosed_le continuous_const (continuous_finsetSum _ (fun v _ => continuous_apply v))

/-- **Idealness passes to restrictions.** -/
theorem isIdeal_restrict {H : Finset (Finset V)} (hI : IsIdeal H) (S : Finset V) :
    IsIdeal (restrict H S) := by
  intro x hx v
  obtain ⟨hxm, hxe⟩ := mem_extremePoints.1 hx
  -- coordinates outside `S` vanish
  have hout : ∀ u ∉ S, x u = 0 := by
    intro u hu
    have hmem : ∀ s : ℝ, 0 ≤ s → Function.update x u s ∈ coverPoly (restrict H S) := by
      intro s hs
      refine ⟨fun a => ?_, fun E hE => ?_⟩
      · rw [Function.update_apply]
        split
        · exact hs
        · exact hxm.1 a
      · have : ∑ a ∈ E, Function.update x u s a = ∑ a ∈ E, x a := by
          refine sum_congr rfl (fun a ha => Function.update_of_ne ?_ _ _)
          rintro rfl
          exact hu ((mem_filter.1 hE).2 ha)
        rw [this]; exact hxm.2 E hE
    have hseg : x ∈ openSegment ℝ (Function.update x u 0) (Function.update x u (2 * x u)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext a
      by_cases ha : a = u
      · subst ha; simp
      · simp [Function.update_of_ne ha]; ring
    have := (hxe _ (hmem 0 le_rfl) _ (hmem (2 * x u) (mul_nonneg zero_le_two (hxm.1 u))) hseg).1
    have := congrFun this u
    simpa using this.symm
  by_cases hv : v ∉ S
  · exact ⟨0, by rw [hout v hv]; simp⟩
  rw [not_not] at hv
  -- lift to a vertex of the whole polyhedron
  let F : Set (V → ℝ) := {y | y ∈ coverPoly H ∧ (∀ u ∈ S, y u = x u) ∧ ∀ u ∉ S, y u ≤ 1}
  have hFc : IsCompact F := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ))
      (b := fun u => max (x u) 1)) ?_ ?_
    · have : F = coverPoly H ∩ ((⋂ u ∈ S, {y | y u = x u}) ∩ ⋂ u ∈ Sᶜ, {y | y u ≤ 1}) := by
        ext y
        simp only [F, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_compl]
      rw [this]
      exact (isClosed_coverPoly H).inter (IsClosed.inter
        (isClosed_biInter (fun u _ => isClosed_eq (continuous_apply u) continuous_const))
        (isClosed_biInter (fun u _ => isClosed_le (continuous_apply u) continuous_const)))
    · rintro y ⟨hy, hyS, hyo⟩
      refine ⟨fun u => hy.1 u, fun u => ?_⟩
      by_cases hu : u ∈ S
      · exact le_trans (hyS u hu).le (le_max_left _ _)
      · exact le_trans (hyo u hu) (le_max_right _ _)
  have hFne : F.Nonempty := by
    refine ⟨fun u => if u ∈ S then x u else 1, ⟨fun u => ?_, fun E hE => ?_⟩,
      fun u hu => ite_eq_left hu, fun u hu => (ite_eq_right hu).le⟩
    · dsimp only
      split
      · exact hxm.1 u
      · exact zero_le_one
    · by_cases hES : E ⊆ S
      · rw [sum_congr rfl (fun u hu => ite_eq_left (hES hu))]
        exact hxm.2 E (mem_filter.2 ⟨hE, hES⟩)
      · obtain ⟨u, hu, huS⟩ := not_subset.1 hES
        refine le_trans ?_ (single_le_sum (fun a _ => ?_) hu)
        · rw [ite_eq_right huS]
        · split
          · exact hxm.1 a
          · exact zero_le_one
  let f : (V → ℝ) → ℝ := fun y => ∑ u ∈ Sᶜ, y u
  have hf : Continuous f := continuous_finsetSum _ (fun u _ => continuous_apply u)
  obtain ⟨y₀, hy₀, hmin⟩ := hFc.exists_isMinOn hFne hf.continuousOn
  let G : Set (V → ℝ) := F ∩ {y | f y = f y₀}
  have hGc : IsCompact G := hFc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨y, hy⟩ := hGc.extremePoints_nonempty ⟨y₀, hy₀, rfl⟩
  obtain ⟨⟨hyF, hyf⟩, hye⟩ := mem_extremePoints.1 hy
  have hext : y ∈ Set.extremePoints ℝ (coverPoly H) := by
    refine mem_extremePoints.2 ⟨hyF.1, fun a ha b hb hab => ?_⟩
    obtain ⟨p, q, hp, hq, hpq, hcomb⟩ := hab
    have hproj : ∀ c ∈ coverPoly H,
        (fun u => if u ∈ S then c u else 0) ∈ coverPoly (restrict H S) := by
      intro c hc
      refine ⟨fun u => ?_, fun E hE => ?_⟩
      · dsimp only
        split
        · exact hc.1 u
        · exact le_rfl
      · obtain ⟨hEH, hES⟩ := mem_filter.1 hE
        rw [sum_congr rfl (fun u hu => ite_eq_left (hES hu))]
        exact hc.2 E hEH
    have hseg : x ∈ openSegment ℝ (fun u => if u ∈ S then a u else 0)
        (fun u => if u ∈ S then b u else 0) := by
      refine ⟨p, q, hp, hq, hpq, ?_⟩
      funext u
      by_cases hu : u ∈ S
      · have := congrFun hcomb u
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [ite_eq_left hu, ite_eq_left hu, this, hyF.2.1 u hu]
      · simp [hu, hout u hu]
    obtain ⟨h1, h2⟩ := hxe _ (hproj a ha) _ (hproj b hb) hseg
    have key : ∀ c ∈ coverPoly H, (fun u => if u ∈ S then c u else 0) = x → trunc S c ∈ F := by
      intro c hc hcx
      refine ⟨trunc_mem S hc, fun u hu => ?_, fun u hu => ?_⟩
      · have := congrFun hcx u
        simp only [ite_eq_left hu] at this
        simp [trunc, hu, this]
      · simp [trunc, hu]
    have haF := key a ha h1
    have hbF := key b hb h2
    have hfy : f y = p * f a + q * f b := by
      simp only [f, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun u _ => (congrFun hcomb u).symm)
    have hle : ∀ c : V → ℝ, f (trunc S c) ≤ f c := fun c => sum_le_sum (fun u _ => trunc_le S c u)
    have hma : f y₀ ≤ f (trunc S a) := hmin haF
    have hmb : f y₀ ≤ f (trunc S b) := hmin hbF
    have hyf' : f y = f y₀ := hyf
    have h3 := hle a
    have h4 := hle b
    obtain ⟨hfa, hfb⟩ := eq_of_convex_eq hp hq hpq (hma.trans h3) (hmb.trans h4)
      (hyf'.symm.trans hfy)
    have hfix : ∀ c : V → ℝ, f c = f y₀ → f y₀ ≤ f (trunc S c) → trunc S c = c := by
      intro c hc hm
      have heq : ∑ u ∈ Sᶜ, trunc S c u = ∑ u ∈ Sᶜ, c u :=
        le_antisymm (hle c) (hc.le.trans hm)
      have := (sum_eq_sum_iff_of_le (fun u _ => trunc_le S c u)).1 heq
      funext u
      by_cases hu : u ∈ S
      · simp [trunc, hu]
      · exact this u (mem_compl.2 hu)
    have haG : a ∈ G := by
      rw [← hfix a hfa hma]
      exact ⟨haF, by rw [hfix a hfa hma]; exact hfa⟩
    have hbG : b ∈ G := by
      rw [← hfix b hfb hmb]
      exact ⟨hbF, by rw [hfix b hfb hmb]; exact hfb⟩
    exact hye a haG b hbG ⟨p, q, hp, hq, hpq, hcomb⟩
  obtain ⟨z, hz⟩ := hI y hext v
  exact ⟨z, by rw [← hyF.2.1 v hv, hz]⟩

/-- For an ideal clutter the linear program over the covering polyhedron has value at
least the minimum cover weight. -/
lemma le_weight_of_ideal {H : Finset (Finset V)} (hI : IsIdeal H) (w : V → ℕ)
    (t : ℕ) (ht : IsCoverNumber H w t) (x : V → ℝ) (hx : x ∈ coverPoly H) :
    (t : ℝ) ≤ ∑ v, (w v : ℝ) * x v := by
  classical
  let f : (V → ℝ) → ℝ := fun y => ∑ v, (w v : ℝ) * y v
  let g : (V → ℝ) → ℝ := fun y => ∑ v, y v
  have hf : Continuous f :=
    continuous_finsetSum _ (fun v _ => continuous_const.mul (continuous_apply v))
  have hg : Continuous g := continuous_finsetSum _ (fun v _ => continuous_apply v)
  let F : Set (V → ℝ) := coverPoly H ∩ Set.Iic 1
  have hFc : IsCompact F := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := 1))
      ((isClosed_coverPoly H).inter isClosed_Iic) ?_
    rintro y ⟨hy, hy1⟩
    exact ⟨fun v => hy.1 v, hy1⟩
  have htr : ∀ c ∈ coverPoly H, trunc ∅ c ∈ F := by
    intro c hc
    refine ⟨trunc_mem ∅ hc, fun v => ?_⟩
    simp [trunc]
  have hFne : F.Nonempty := ⟨_, htr x hx⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hFc.exists_isMinOn hFne hf.continuousOn
  let G : Set (V → ℝ) := F ∩ {y | f y = f y₀}
  have hGc : IsCompact G := hFc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨y₁, hy₁, hmin₁⟩ := hGc.exists_isMinOn ⟨y₀, hy₀, rfl⟩ hg.continuousOn
  let K : Set (V → ℝ) := G ∩ {y | g y = g y₁}
  have hKc : IsCompact K := hGc.inter_right (isClosed_eq hg continuous_const)
  obtain ⟨y, hy⟩ := hKc.extremePoints_nonempty ⟨y₁, hy₁, rfl⟩
  obtain ⟨⟨⟨hyF, hyf⟩, hyg⟩, hye⟩ := mem_extremePoints.1 hy
  have hyf' : f y = f y₀ := hyf
  have hyg' : g y = g y₁ := hyg
  have hext : y ∈ Set.extremePoints ℝ (coverPoly H) := by
    refine mem_extremePoints.2 ⟨hyF.1, fun a ha b hb hab => ?_⟩
    obtain ⟨p, q, hp, hq, hpq, hcomb⟩ := hab
    have hlin : ∀ c : V → ℝ, ∑ v, c v * y v
        = p * ∑ v, c v * a v + q * ∑ v, c v * b v := by
      intro c
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun v _ => ?_)
      rw [← congrFun hcomb v]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hfy : f y = p * f a + q * f b := hlin (fun v => (w v : ℝ))
    have hgy : g y = p * g a + q * g b := by simpa [g] using hlin (fun _ => 1)
    have haF := htr a ha
    have hbF := htr b hb
    have hfle : ∀ c : V → ℝ, f (trunc ∅ c) ≤ f c := fun c =>
      sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (trunc_le ∅ c v) (Nat.cast_nonneg _))
    have hgle : ∀ c : V → ℝ, g (trunc ∅ c) ≤ g c := fun c => sum_le_sum (fun v _ => trunc_le ∅ c v)
    have hma : f y₀ ≤ f (trunc ∅ a) := hmin haF
    have hmb : f y₀ ≤ f (trunc ∅ b) := hmin hbF
    obtain ⟨hfa, hfb⟩ := eq_of_convex_eq hp hq hpq (hma.trans (hfle a)) (hmb.trans (hfle b))
      (hyf'.symm.trans hfy)
    have haG : trunc ∅ a ∈ G := ⟨haF, le_antisymm (hfa ▸ hfle a) hma⟩
    have hbG : trunc ∅ b ∈ G := ⟨hbF, le_antisymm (hfb ▸ hfle b) hmb⟩
    have h1a : g y₁ ≤ g (trunc ∅ a) := hmin₁ haG
    have h1b : g y₁ ≤ g (trunc ∅ b) := hmin₁ hbG
    obtain ⟨hga, hgb⟩ := eq_of_convex_eq hp hq hpq (h1a.trans (hgle a)) (h1b.trans (hgle b))
      (hyg'.symm.trans hgy)
    have hfix : ∀ c : V → ℝ, g c = g y₁ → g y₁ ≤ g (trunc ∅ c) → trunc ∅ c = c := by
      intro c hc hm
      have heq : ∑ v, trunc ∅ c v = ∑ v, c v := le_antisymm (hgle c) (hc.le.trans hm)
      have := (sum_eq_sum_iff_of_le (fun v _ => trunc_le ∅ c v)).1 heq
      funext v
      exact this v (mem_univ _)
    have haK : a ∈ K := by
      rw [← hfix a hga h1a]
      exact ⟨haG, by rw [hfix a hga h1a]; exact hga⟩
    have hbK : b ∈ K := by
      rw [← hfix b hgb h1b]
      exact ⟨hbG, by rw [hfix b hgb h1b]; exact hgb⟩
    exact hye a haK b hbK ⟨p, q, hp, hq, hpq, hcomb⟩
  -- the vertex `y` gives a cover
  let B : Finset V := univ.filter (fun v => 1 ≤ y v)
  have hB : IsCover H B := by
    intro E hE
    have h1 := hyF.1.2 E hE
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ E, y v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [sum_eq_zero hcon] at h1
      linarith
    obtain ⟨z, hz⟩ := hI y hext v
    refine ⟨v, mem_inter.2 ⟨hv, mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩
    have h2 : 0 < y v := lt_of_le_of_ne (hyF.1.1 v) (Ne.symm hne)
    rw [hz] at h2 ⊢
    exact_mod_cast (show (0 : ℤ) < z by exact_mod_cast h2)
  have h1 : (t : ℝ) ≤ wt w B := by exact_mod_cast ht.2 B hB
  have h2 : (wt w B : ℝ) ≤ f y := by
    simp only [wt, Nat.cast_sum, f]
    refine le_trans (sum_le_sum (fun v hv => ?_)) (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (hyF.1.1 v)))
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (mem_filter.1 hv).2
  have h3 : f y ≤ f x := by
    rw [hyf']
    refine le_trans (hmin (htr x hx)) (sum_le_sum (fun v _ => ?_))
    exact mul_le_mul_of_nonneg_left (trunc_le ∅ x v) (Nat.cast_nonneg _)
  exact h1.trans (h2.trans h3)

/-- Linear programming duality: an ideal clutter has a fractional packing of value `t`. -/
lemma exists_frac_packing {H : Finset (Finset V)} (hI : IsIdeal H) (w : V → ℕ)
    (t : ℕ) (ht : IsCoverNumber H w t) :
    ∃ y : Finset V → ℝ, (∀ E, 0 ≤ y E) ∧ (∀ v, ∑ E ∈ H with v ∈ E, y E ≤ w v) ∧
      ∑ E ∈ H, y E = t := by
  classical
  let g : H ⊕ V → V ⊕ Unit → ℝ := Sum.elim
    (fun E => Sum.elim (fun v => if v ∈ E.1 then 1 else 0) (fun _ => 1))
    (fun u => Sum.elim (Pi.single u 1) (fun _ => 0))
  let b : V ⊕ Unit → ℝ := Sum.elim (fun v => (w v : ℝ)) (fun _ => (t : ℝ))
  by_cases hb : ∃ c : H ⊕ V → ℝ, (∀ i, 0 ≤ c i) ∧ b = ∑ i, c i • g i
  · obtain ⟨c, hc, hbc⟩ := hb
    let y : Finset V → ℝ := fun E => if h : E ∈ H then c (Sum.inl ⟨E, h⟩) else 0
    have hy : ∀ E : H, y E.1 = c (Sum.inl E) := fun E => by simp [y]
    refine ⟨y, fun E => ?_, fun v => ?_, ?_⟩
    · simp only [y]
      split
      · exact hc _
      · exact le_rfl
    · have h1 := congrFun hbc (Sum.inl v)
      simp only [b, g, Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, Sum.elim_inr, Pi.single_apply, mul_ite, mul_one, mul_zero,
        sum_ite_eq, mem_univ, ite_true] at h1
      have h2 : ∑ E ∈ H with v ∈ E, y E
          = ∑ E : H, if v ∈ E.1 then c (Sum.inl E) else 0 := by
        rw [sum_filter, ← sum_coe_sort H]
        exact sum_congr rfl (fun E _ => by rw [hy])
      rw [h2, h1]
      exact le_add_of_nonneg_right (hc _)
    · have h1 := congrFun hbc (Sum.inr ())
      simp only [b, g, Sum.elim_inr, Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_sum_type, mul_one, mul_zero, sum_const_zero, add_zero] at h1
      rw [h1, ← sum_coe_sort H]
      exact sum_congr rfl (fun E _ => hy E)
  · exfalso
    obtain ⟨f, hf, hfb⟩ := farkas g b hb
    let x : V → ℝ := fun v => f (Pi.single (Sum.inl v) 1)
    let s : ℝ := f (Pi.single (Sum.inr ()) 1)
    have hexp : ∀ z : V ⊕ Unit → ℝ, f z = (∑ v, z (Sum.inl v) * x v) + z (Sum.inr ()) * s := by
      intro z
      have hz : z = ∑ i, z i • (Pi.single i 1 : V ⊕ Unit → ℝ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum, Fintype.sum_sum_type]
      simp [x, s, map_smul]
    have hx0 : ∀ v, 0 ≤ x v := by
      intro v
      have := hf (Sum.inr v)
      rw [hexp] at this
      simpa [g, Pi.single_apply, ite_mul] using this
    have hxE : ∀ E ∈ H, 0 ≤ (∑ v ∈ E, x v) + s := by
      intro E hE
      have := hf (Sum.inl ⟨E, hE⟩)
      rw [hexp] at this
      simpa [g, ite_mul, sum_ite_mem] using this
    have hb' : (∑ v, (w v : ℝ) * x v) + t * s < 0 := by
      rw [hexp] at hfb
      simpa [b] using hfb
    have hs : s < 0 := by
      by_contra hs
      push Not at hs
      have h1 : 0 ≤ ∑ v, (w v : ℝ) * x v :=
        sum_nonneg (fun v _ => mul_nonneg (Nat.cast_nonneg _) (hx0 v))
      have h2 : 0 ≤ (t : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs
      linarith
    have hmem : (fun v => x v / (-s)) ∈ coverPoly H := by
      refine ⟨fun v => div_nonneg (hx0 v) (by linarith), fun E hE => ?_⟩
      rw [← sum_div, one_le_div (by linarith)]
      have := hxE E hE
      linarith
    have := le_weight_of_ideal hI w t ht _ hmem
    have h1 : ∑ v, (w v : ℝ) * (x v / (-s)) = (∑ v, (w v : ℝ) * x v) / (-s) := by
      rw [sum_div]
      exact sum_congr rfl (fun v _ => by ring)
    rw [h1, le_div_iff₀ (by linarith)] at this
    linarith

/-! ### Basic facts on covers and packings -/

omit [Fintype V] in
lemma sum_load (P : Multiset (Finset V)) (B : Finset V) :
    ∑ v ∈ B, load P v = (P.map (fun E => (E ∩ B).card)).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [load]
  | cons E P ih =>
    simp only [load, Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [sum_add_distrib, ih, add_comm]
    congr 1
    rw [sum_boole, inter_comm, filter_mem_eq_inter]
    rfl

omit [Fintype V] in
lemma card_le_sum_inter {H : Finset (Finset V)} {P : Multiset (Finset V)} {B : Finset V}
    (hP : ∀ E ∈ P, E ∈ H) (hB : IsCover H B) :
    P.card ≤ (P.map (fun E => (E ∩ B).card)).sum := by
  have := Multiset.sum_map_le_sum_map (s := P) (fun _ => 1) (fun E => (E ∩ B).card)
    (fun E hE => card_pos.2 (hB E (hP E hE)))
  simpa using this

omit [Fintype V] in
lemma packing_sub {H : Finset (Finset V)} {w : V → ℕ} {P Q : Multiset (Finset V)}
    (hP : IsPacking H w P) (hQ : Q ≤ P) : IsPacking H w Q :=
  ⟨fun E hE => hP.1 E (Multiset.mem_of_le hQ hE),
    fun v => (Multiset.countP_le_of_le _ hQ).trans (hP.2 v)⟩

omit [Fintype V] in
lemma exists_packing_card {H : Finset (Finset V)} {w : V → ℕ} {P : Multiset (Finset V)} {n : ℕ}
    (hP : IsPacking H w P) (hn : n ≤ P.card) : ∃ Q, IsPacking H w Q ∧ Q.card = n := by
  have : 0 < (P.powersetCard n).card := by
    rw [Multiset.card_powersetCard]
    exact Nat.choose_pos hn
  obtain ⟨Q, hQ⟩ := Multiset.card_pos_iff_exists_mem.1 this
  obtain ⟨h1, h2⟩ := Multiset.mem_powersetCard.1 hQ
  exact ⟨Q, packing_sub hP h1, h2⟩

/-- A clutter failing the max-flow min-cut property has a least failure. -/
theorem exists_least_failure {H : Finset (Finset V)} (hm : ¬ IsMFMC H) :
    ∃ w t, IsLeastFailure H w t := by
  classical
  have hfail : ∃ w t, IsFailure H w t := by
    by_contra hcon
    exact hm (fun w t ht => by
      by_contra h
      exact hcon ⟨w, t, ht, h⟩)
  have h1 : ∃ t, ∃ w, IsFailure H w t := by
    obtain ⟨w, t, h⟩ := hfail
    exact ⟨t, w, h⟩
  set t := Nat.find h1 with ht
  have h2 : ∃ s, ∃ w, IsFailure H w t ∧ ∑ v, w v = s := by
    obtain ⟨w, hw⟩ := Nat.find_spec h1
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨w, hw, hs⟩ := Nat.find_spec h2
  refine ⟨w, t, hw, fun w' t' h' => ?_⟩
  rcases lt_or_eq_of_le (Nat.find_min' h1 ⟨w', h'⟩ : t ≤ t') with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rw [hs]
    exact Nat.find_min' h2 ⟨w', (by change IsFailure H w' (Nat.find h1); rw [h]; exact h'), rfl⟩

/-- Minimum covers of the restriction to the support are the traces of minimum covers. -/
lemma isCover_union_compl {H : Finset (Finset V)} {S B : Finset V}
    (hB : IsCover (restrict H S) B) : IsCover H (B ∪ Sᶜ) := by
  intro E hE
  by_cases hES : E ⊆ S
  · exact (hB E (mem_filter.2 ⟨hE, hES⟩)).mono (inter_subset_inter_left subset_union_left)
  · obtain ⟨v, hv, hvS⟩ := not_subset.1 hES
    exact ⟨v, mem_inter.2 ⟨hv, mem_union_right _ (mem_compl.2 hvS)⟩⟩

lemma wt_eq_of_supp (w : V → ℕ) (B C : Finset V) (h : B ∩ supp w = C ∩ supp w) :
    wt w B = wt w C := by
  have key : ∀ D : Finset V, wt w D = wt w (D ∩ supp w) := by
    intro D
    refine (sum_subset inter_subset_left (fun v hv hn => ?_)).symm
    by_contra h0
    exact hn (mem_inter.2 ⟨hv, mem_filter.2 ⟨mem_univ _, h0⟩⟩)
  rw [key B, key C, h]

/-- For a member inside the support, meeting every minimum cover of the restriction once is
the same as meeting every minimum cover of the whole clutter once. -/
lemma mem_exactMembers {H : Finset (Finset V)} {w : V → ℕ} {t : ℕ} (ht : IsCoverNumber H w t)
    (E : Finset V) : E ∈ exactMembers H w ↔
      E ∈ H ∧ E ⊆ supp w ∧ ∀ B, IsCover H B → wt w B = t → (E ∩ B).card = 1 := by
  classical
  unfold exactMembers
  rw [mem_filter, restrict, mem_filter, and_assoc]
  refine and_congr_right (fun hE => and_congr_right (fun hES => ?_))
  have hsame : ∀ B : Finset V, E ∩ (B ∩ supp w) = E ∩ B := by
    intro B
    rw [inter_comm B, ← inter_assoc, inter_eq_left.2 hES]
  have htrace : ∀ B, IsCover H B → IsCover (restrict H (supp w)) (B ∩ supp w) := by
    intro B hB F hF
    obtain ⟨hFH, hFS⟩ := mem_filter.1 hF
    rw [inter_comm B, ← inter_assoc, inter_eq_left.2 hFS]
    exact hB F hFH
  have hext : ∀ C ⊆ supp w, wt w (C ∪ (supp w)ᶜ) = wt w C := by
    intro C _
    refine wt_eq_of_supp w _ _ ?_
    rw [union_inter_distrib_right, inter_comm (supp w)ᶜ, inter_compl, union_empty]
  have hlow : ∀ C ⊆ supp w, IsCover (restrict H (supp w)) C → t ≤ wt w C := by
    intro C hC hcov
    rw [← hext C hC]
    exact ht.2 _ (isCover_union_compl hcov)
  constructor
  · intro h B hB hwt
    rw [← hsame]
    refine h _ ⟨inter_subset_right, htrace B hB, fun C hC hcov => ?_⟩
    rw [wt_eq_of_supp w (B ∩ supp w) B (by rw [inter_assoc, inter_self]), hwt]
    exact hlow C hC hcov
  · rintro h B ⟨hBS, hcov, hmin⟩
    have h1 : wt w B = t := by
      refine le_antisymm ?_ (hlow B hBS hcov)
      obtain ⟨C, hC, hCt⟩ := ht.1
      have := hmin _ inter_subset_right (htrace C hC)
      rwa [wt_eq_of_supp w (C ∩ supp w) C (by rw [inter_assoc, inter_self]), hCt] at this
    have h2 := h _ (isCover_union_compl hcov) (by rw [hext B hBS, h1])
    have h3 : E ∩ (supp w)ᶜ = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact disjoint_compl_right.mono_left hES
    rwa [inter_union_distrib_left, h3, union_empty] at h2

omit [Fintype V] in
lemma sum_incVec (E B : Finset V) : ∑ v ∈ B, (incVec E v : ℝ) = (E ∩ B).card := by
  simp only [incVec, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rw [sum_boole, filter_mem_eq_inter, inter_comm]

/-- **The theorem.** -/
theorem half_rank {H : Finset (Finset V)} (hI : IsIdeal H) {w : V → ℕ} {t : ℕ}
    (hw : IsLeastFailure H w t) :
    IsPackingNumber H w (t - 1) ∧
      (∀ v, ∃ B, IsCover H B ∧ wt w B = t ∧ v ∈ B) ∧
      (∀ E ∈ exactMembers H w, 3 ≤ E.card) ∧
      2 * t ≤ exactRank H w ∧ exactRank H w + 2 ≤ (supp w).card ∧
      ∑ v, w v ≤ t * ((supp w).card + 1 - 2 * t) ∧
      8 * (t * ((supp w).card + 1 - 2 * t)) ≤ ((supp w).card + 1) ^ 2 := by
  classical
  obtain ⟨⟨ht, hnp⟩, hleast⟩ := hw
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hnp ⟨0, ⟨by simp, fun v => by simp [load]⟩, rfl⟩
  -- smaller failures do not exist
  have hpack : ∀ w' t', IsCoverNumber H w' t' → (t' < t ∨ t' = t ∧ ∑ v, w' v < ∑ v, w v) →
      ∃ P, IsPacking H w' P ∧ P.card = t' := by
    intro w' t' ht' hlt
    by_contra hcon
    rcases hleast w' t' ⟨ht', hcon⟩ with h | ⟨h, hs⟩ <;> omega
  have hnoP : ∀ P, IsPacking H w P → P.card ≤ t - 1 := by
    intro P hP
    by_contra hcon
    exact hnp (exists_packing_card hP (by omega))
  -- lower one coordinate
  have hdown : ∀ v, w v ≠ 0 → ∃ w' : V → ℕ, (∀ u, w' u + (if u = v then 1 else 0) = w u) := by
    intro v hv
    refine ⟨fun u => w u - (if u = v then 1 else 0), fun u => Nat.sub_add_cancel ?_⟩
    split
    · next e => rw [e]; omega
    · omega
  have hwtd : ∀ (w' : V → ℕ) (v : V), (∀ u, w' u + (if u = v then 1 else 0) = w u) →
      ∀ B : Finset V, wt w' B + (if v ∈ B then 1 else 0) = wt w B := by
    intro w' v hw' B
    unfold wt
    rw [← sum_ite_eq' B v (fun _ => 1), ← sum_add_distrib]
    exact sum_congr rfl (fun u _ => hw' u)
  have hsumd : ∀ (w' : V → ℕ) (v : V), (∀ u, w' u + (if u = v then 1 else 0) = w u) →
      ∑ u, w' u < ∑ u, w u := by
    intro w' v hw'
    have := hwtd w' v hw' univ
    simp [wt] at this
    omega
  have hcovered : ∀ v, ∃ B, IsCover H B ∧ wt w B = t ∧ v ∈ B := by
    intro v
    by_cases hv : w v = 0
    · obtain ⟨B, hB, hBt⟩ := ht.1
      refine ⟨insert v B, fun E hE => (hB E hE).mono (inter_subset_inter_left
        (subset_insert _ _)), ?_, mem_insert_self _ _⟩
      by_cases hvB : v ∈ B
      · rw [insert_eq_of_mem hvB, hBt]
      · unfold wt at hBt ⊢
        rw [sum_insert hvB, hv, zero_add, hBt]
    by_contra hcon
    push Not at hcon
    obtain ⟨w', hw'⟩ := hdown v hv
    have ht' : IsCoverNumber H w' t := by
      refine ⟨?_, fun B hB => ?_⟩
      · obtain ⟨B, hB, hBt⟩ := ht.1
        have := hwtd w' v hw' B
        rw [ite_eq_right (hcon B hB hBt)] at this
        exact ⟨B, hB, by omega⟩
      · have h1 := hwtd w' v hw' B
        have h2 := ht.2 B hB
        by_cases hvB : v ∈ B
        · rw [ite_eq_left hvB] at h1
          have : wt w B ≠ t := fun h => hcon B hB h hvB
          omega
        · rw [ite_eq_right hvB] at h1
          omega
    obtain ⟨P, hP, hPc⟩ := hpack w' t ht' (Or.inr ⟨rfl, hsumd w' v hw'⟩)
    exact hnp ⟨P, ⟨hP.1, fun u => (hP.2 u).trans (by have := hw' u; omega)⟩, hPc⟩
  have hpn : IsPackingNumber H w (t - 1) := by
    refine ⟨?_, hnoP⟩
    obtain ⟨v, hv⟩ : ∃ v, w v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨B, _, hBt⟩ := ht.1
      exact ht0 (by rw [← hBt]; exact sum_eq_zero (fun v _ => hcon v))
    obtain ⟨w', hw'⟩ := hdown v hv
    obtain ⟨B, hB, hBt, hvB⟩ := hcovered v
    have ht' : IsCoverNumber H w' (t - 1) := by
      refine ⟨⟨B, hB, ?_⟩, fun C hC => ?_⟩
      · have := hwtd w' v hw' B
        rw [ite_eq_left hvB] at this
        omega
      · have h1 := hwtd w' v hw' C
        have h2 := ht.2 C hC
        split at h1 <;> omega
    obtain ⟨P, hP, hPc⟩ := hpack w' (t - 1) ht' (Or.inl (by omega))
    exact ⟨P, ⟨hP.1, fun u => (hP.2 u).trans (by have := hw' u; omega)⟩, hPc⟩
  -- the fractional packing
  obtain ⟨y, hy0, hyl, hyt⟩ := exists_frac_packing hI w t ht
  have hswap : ∀ B : Finset V, ∑ E ∈ H, y E * ((E ∩ B).card : ℝ)
      = ∑ v ∈ B, ∑ E ∈ H with v ∈ E, y E := by
    intro B
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun E _ => ?_)
    rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_comm, nsmul_eq_mul, mul_comm]
  have htight : ∀ B, IsCover H B → wt w B = t →
      (∀ E ∈ H, y E ≠ 0 → (E ∩ B).card = 1) ∧ ∀ v ∈ B, ∑ E ∈ H with v ∈ E, y E = w v := by
    intro B hB hBt
    have h1 : ∀ E ∈ H, y E ≤ y E * ((E ∩ B).card : ℝ) := fun E hE =>
      le_mul_of_one_le_right (hy0 E) (by exact_mod_cast card_pos.2 (hB E hE))
    have h2 := sum_le_sum h1
    have h3 : ∑ v ∈ B, ∑ E ∈ H with v ∈ E, y E ≤ ∑ v ∈ B, (w v : ℝ) :=
      sum_le_sum (fun v _ => hyl v)
    have h4 : ∑ v ∈ B, (w v : ℝ) = t := by exact_mod_cast hBt
    rw [hyt, hswap] at h2
    constructor
    · intro E hE hne
      have heq : ∑ E ∈ H, y E = ∑ E ∈ H, y E * ((E ∩ B).card : ℝ) := by
        rw [hyt, hswap]
        linarith
      have := (sum_eq_sum_iff_of_le h1).1 heq E hE
      have : ((E ∩ B).card : ℝ) = 1 := by
        refine mul_left_cancel₀ hne ?_
        rw [mul_one, ← this]
      exact_mod_cast this
    · exact (sum_eq_sum_iff_of_le (fun v _ => hyl v)).1 (by linarith)
  have hload : ∀ v, ∑ E ∈ H with v ∈ E, y E = w v := by
    intro v
    obtain ⟨B, hB, hBt, hv⟩ := hcovered v
    exact (htight B hB hBt).2 v hv
  set X := exactMembers H w with hX
  have hmemX : ∀ E, E ∈ X ↔
      E ∈ H ∧ E ⊆ supp w ∧ ∀ B, IsCover H B → wt w B = t → (E ∩ B).card = 1 :=
    fun E => mem_exactMembers ht E
  have hyX : ∀ E ∈ H, y E ≠ 0 → E ∈ X := by
    intro E hE hne
    refine (hmemX E).2 ⟨hE, fun v hv => ?_, fun B hB hBt => (htight B hB hBt).1 E hE hne⟩
    refine mem_filter.2 ⟨mem_univ _, fun h => hne ?_⟩
    have h1 := hload v
    rw [h, Nat.cast_zero] at h1
    exact (sum_eq_zero_iff_of_nonneg (fun F _ => hy0 F)).1 h1 E (mem_filter.2 ⟨hE, hv⟩)
  have hXH : X ⊆ H := fun E hE => ((hmemX E).1 hE).1
  -- the cone of the exact vectors
  set A : Finset (V → ℤ) := X.image incVec with hA
  have hinj : Function.Injective (incVec (V := V)) := by
    intro E F h
    ext v
    have := congrFun h v
    simp only [incVec] at this
    constructor <;> intro hv <;> by_contra hn <;> simp [hv, hn] at this
  have hrep : ∀ u : V → ℤ, InCone A u → ∃ c : Finset V → ℝ, (∀ E ∈ X, 0 ≤ c E) ∧
      ∀ v, (u v : ℝ) = ∑ E ∈ X, c E * (incVec E v : ℝ) := by
    rintro u ⟨c, hc, hu⟩
    refine ⟨fun E => c (incVec E), fun E hE => hc _ (mem_image_of_mem _ hE), fun v => ?_⟩
    have := congrFun hu v
    rw [hA, sum_image (fun _ _ _ _ h => hinj h), Finset.sum_apply] at this
    exact this
  obtain ⟨B₀, hB₀, hB₀t⟩ := ht.1
  let h : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v ∈ B₀, LinearMap.proj v
  have happ : ∀ x : V → ℝ, h x = ∑ v ∈ B₀, x v := fun x => by simp [h]
  have hdeg : IsDegree A h := by
    refine ⟨fun a ha => ?_, fun u => ⟨∑ v ∈ B₀, u v, ?_⟩⟩
    · obtain ⟨E, hE, rfl⟩ := mem_image.1 ha
      rw [happ]
      unfold toR
      rw [sum_incVec, ((hmemX E).1 hE).2.2 B₀ hB₀ hB₀t, Nat.cast_one]
    · rw [happ]
      simp [toR]
  have hwA : InCone A (fun v => (w v : ℤ)) := by
    refine ⟨fun a => ∑ E ∈ X with incVec E = a, y E,
      fun a _ => sum_nonneg (fun E _ => hy0 E), ?_⟩
    funext v
    have h1 : ∑ E ∈ X, y E * (incVec E v : ℝ) = w v := by
      rw [← hload v, sum_filter]
      have h2 : ∑ E ∈ X, y E * (incVec E v : ℝ) = ∑ E ∈ H, y E * (incVec E v : ℝ) := by
        refine sum_subset hXH (fun E hE hn => ?_)
        have : y E = 0 := by
          by_contra h
          exact hn (hyX E hE h)
        rw [this, zero_mul]
      rw [h2]
      exact sum_congr rfl (fun E _ => by simp [incVec])
    have h3 : toR (fun v => (w v : ℤ)) v = w v := by simp [toR]
    rw [h3, ← h1, hA, sum_image (fun _ _ _ _ h => hinj h), Finset.sum_apply]
    refine sum_congr rfl (fun E hE => ?_)
    have : (X.filter (fun F => incVec F = incVec E)) = {E} := by
      ext F
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hinj h.2, fun h => ⟨h ▸ hE, h ▸ rfl⟩⟩
    change y E * (incVec E v : ℝ) = (∑ F ∈ X with incVec F = incVec E, y F) * (incVec E v : ℝ)
    rw [this, sum_singleton]
  have hhw : h (toR (fun v => (w v : ℤ))) = t := by
    rw [happ, ← hB₀t]
    simp [toR, wt]
  have hsumX : ∀ P : Multiset (Finset V), (∀ E ∈ P, E ∈ X) →
      IsSum A (fun v => (load P v : ℤ)) := by
    intro P
    induction P using Multiset.induction_on with
    | empty =>
      intro _
      have : (fun v => (load (0 : Multiset (Finset V)) v : ℤ)) = 0 := by
        funext v; simp [load]
      rw [this]; exact zero_mem _
    | cons E P ih =>
      intro hP
      have : (fun v => (load (E ::ₘ P) v : ℤ)) = incVec E + fun v => (load P v : ℤ) := by
        funext v
        simp only [load, Multiset.countP_cons, Pi.add_apply, incVec]
        push_cast
        ring
      rw [this]
      exact add_mem (isSum_gen (mem_image_of_mem _ (hP E (Multiset.mem_cons_self _ _))))
        (ih (fun F hF => hP F (Multiset.mem_cons_of_mem hF)))
  have hhole : IsHole A (fun v => (w v : ℤ)) := by
    refine ⟨hwA, fun hs => ?_⟩
    obtain ⟨M, hM, hMs⟩ := AddSubmonoid.exists_multiset_of_mem_closure hs
    have hlift : ∀ M : Multiset (V → ℤ), (∀ a ∈ M, a ∈ A) → ∃ P : Multiset (Finset V),
        (∀ E ∈ P, E ∈ X) ∧ P.map incVec = M := by
      intro M
      induction M using Multiset.induction_on with
      | empty => exact fun _ => ⟨0, by simp, rfl⟩
      | cons a M ih =>
        intro hM
        obtain ⟨P, hP, hPM⟩ := ih (fun b hb => hM b (Multiset.mem_cons_of_mem hb))
        obtain ⟨E, hE, rfl⟩ := mem_image.1 (hM a (Multiset.mem_cons_self _ _))
        refine ⟨E ::ₘ P, fun F hF => ?_, by rw [Multiset.map_cons, hPM]⟩
        rcases Multiset.mem_cons.1 hF with rfl | h
        · exact hE
        · exact hP F h
    obtain ⟨P, hP, rfl⟩ := hlift M hM
    have hl : ∀ v, load P v = w v := by
      intro v
      have h1 : ∀ Q : Multiset (Finset V), (Q.map incVec).sum v = (load Q v : ℤ) := by
        intro Q
        induction Q using Multiset.induction_on with
        | empty => simp [load]
        | cons E Q ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, load,
            Multiset.countP_cons, incVec]
          push_cast
          ring
      have := congrFun hMs v
      rw [h1] at this
      exact_mod_cast this
    have hPt : P.card = t := by
      have h1 := sum_load P B₀
      rw [Multiset.map_congr rfl (fun E hE => ((hmemX E).1 (hP E hE)).2.2 B₀ hB₀ hB₀t)] at h1
      rw [sum_congr rfl (fun v _ => hl v)] at h1
      simp at h1
      rw [← h1]
      exact hB₀t
    exact hnp ⟨P, ⟨fun E hE => hXH (hP E hE), fun v => (hl v).le⟩, hPt⟩
  have hleastdeg : ∀ u, IsHole A u → h (toR (fun v => (w v : ℤ))) ≤ h (toR u) := by
    rintro u ⟨huC, hus⟩
    rw [hhw]
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc, hu⟩ := hrep u huC
    have hu0 : ∀ v, 0 ≤ u v := by
      intro v
      have : (0 : ℝ) ≤ u v := by
        rw [hu v]
        refine sum_nonneg (fun E hE => mul_nonneg (hc E hE) ?_)
        simp only [incVec]
        split <;> norm_num
      exact_mod_cast this
    set n : V → ℕ := fun v => (u v).toNat with hn
    have hnu : ∀ v, (n v : ℤ) = u v := fun v => Int.toNat_of_nonneg (hu0 v)
    have hnR : ∀ v, (n v : ℝ) = u v := fun v => by exact_mod_cast hnu v
    have hweight : ∀ C : Finset V, (wt n C : ℝ) = ∑ E ∈ X, c E * ((E ∩ C).card : ℝ) := by
      intro C
      simp only [wt, Nat.cast_sum, hnR, hu]
      rw [sum_comm]
      exact sum_congr rfl (fun E _ => by rw [← mul_sum, sum_incVec])
    have hB : ∀ B, IsCover H B → wt w B = t → (wt n B : ℝ) = ∑ E ∈ X, c E := by
      intro B hB hBt
      rw [hweight]
      exact sum_congr rfl (fun E hE => by
        rw [((hmemX E).1 hE).2.2 B hB hBt, Nat.cast_one, mul_one])
    have hC : ∀ C, IsCover H C → (∑ E ∈ X, c E) ≤ (wt n C : ℝ) := by
      intro C hC
      rw [hweight]
      exact sum_le_sum (fun E hE =>
        le_mul_of_one_le_right (hc E hE) (by exact_mod_cast card_pos.2 (hC E (hXH hE))))
    have hhu : h (toR u) = ∑ E ∈ X, c E := by
      rw [happ, ← hB B₀ hB₀ hB₀t]
      simp only [wt, Nat.cast_sum, hnR]
      rfl
    set m := wt n B₀ with hm
    have htm : IsCoverNumber H n m := by
      refine ⟨⟨B₀, hB₀, rfl⟩, fun C hCc => ?_⟩
      have h1 := hC C hCc
      rw [← hB B₀ hB₀ hB₀t] at h1
      exact_mod_cast h1
    have hmt : m < t := by
      rw [hhu, ← hB B₀ hB₀ hB₀t] at hlt
      exact_mod_cast hlt
    obtain ⟨P, hP, hPm⟩ := hpack n m htm (Or.inl hmt)
    have htightP : ∀ B, IsCover H B → wt w B = t →
        (∀ E ∈ P, (E ∩ B).card = 1) ∧ ∀ v ∈ B, load P v = n v := by
      intro B hBc hBt
      have hBm : wt n B = m := by
        have : (wt n B : ℝ) = (m : ℝ) := by rw [hB B hBc hBt, hm, hB B₀ hB₀ hB₀t]
        exact_mod_cast this
      have h1 := card_le_sum_inter hP.1 hBc
      have h2 : ∑ v ∈ B, load P v ≤ wt n B := sum_le_sum (fun v _ => hP.2 v)
      rw [sum_load] at h2
      constructor
      · intro E hE
        by_contra hne
        have h3 : (P.map (fun _ => 1)).sum < (P.map (fun E => (E ∩ B).card)).sum :=
          Multiset.sum_lt_sum (fun F hF => card_pos.2 (hBc F (hP.1 F hF)))
            ⟨E, hE, lt_of_le_of_ne (card_pos.2 (hBc E (hP.1 E hE))) (Ne.symm hne)⟩
        simp at h3
        omega
      · refine (sum_eq_sum_iff_of_le (fun v _ => hP.2 v)).1 ?_
        rw [sum_load]
        change _ = wt n B
        omega
    have hln : ∀ v, load P v = n v := by
      intro v
      obtain ⟨B, hBc, hBt, hv⟩ := hcovered v
      exact (htightP B hBc hBt).2 v hv
    have hPX : ∀ E ∈ P, E ∈ X := by
      intro E hE
      refine (hmemX E).2 ⟨hP.1 E hE, fun v hv => ?_,
        fun B hBc hBt => (htightP B hBc hBt).1 E hE⟩
      refine mem_filter.2 ⟨mem_univ _, fun hwv => ?_⟩
      have h1 : 0 < load P v := Multiset.countP_pos_of_mem hE hv
      have h2 : (u v : ℝ) = 0 := by
        rw [hu v]
        refine sum_eq_zero (fun F hF => ?_)
        have : v ∉ F := fun hvF => (mem_filter.1 (((hmemX F).1 hF).2.1 hvF)).2 hwv
        simp [incVec, this]
      rw [← hnR] at h2
      rw [hln] at h1
      exact absurd (show n v = 0 by exact_mod_cast h2) (by omega)
    have := hsumX P hPX
    have heq : (fun v => (load P v : ℤ)) = u := by
      funext v
      rw [hln, hnu]
    rw [heq] at this
    exact hus this
  -- the lemma
  have hrank : 2 * t ≤ rank A := by
    have := two_mul_degree_le_rank hdeg _ hhole hleastdeg
    rw [hhw] at this
    exact_mod_cast this
  have h3 : ∀ E ∈ X, 3 ≤ E.card := by
    intro E hE
    obtain ⟨hEH, hES, hEB⟩ := (hmemX E).1 hE
    by_contra hcon
    have hsub : ∀ v, (if v ∈ E then 1 else 0) ≤ w v := by
      intro v
      split
      · next hv => exact Nat.pos_of_ne_zero (mem_filter.1 (hES hv)).2
      · exact Nat.zero_le _
    set w' : V → ℕ := fun v => w v - (if v ∈ E then 1 else 0) with hw'
    have hadd : ∀ v, w' v + (if v ∈ E then 1 else 0) = w v :=
      fun v => Nat.sub_add_cancel (hsub v)
    have hwt : ∀ C : Finset V, wt w' C + (E ∩ C).card = wt w C := by
      intro C
      have : (E ∩ C).card = ∑ v ∈ C, (if v ∈ E then 1 else 0) := by
        rw [sum_boole, filter_mem_eq_inter, inter_comm]
        rfl
      rw [this]
      unfold wt
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun v _ => hadd v)
    have ht' : IsCoverNumber H w' (t - 1) := by
      refine ⟨⟨B₀, hB₀, ?_⟩, fun C hC => ?_⟩
      · have := hwt B₀
        rw [hEB B₀ hB₀ hB₀t] at this
        omega
      · have h1 := hwt C
        have h2 := ht.2 C hC
        have h4 : (E ∩ C).card ≤ E.card := card_le_card inter_subset_left
        by_cases hCt : wt w C = t
        · rw [hEB C hC hCt] at h1
          omega
        · omega
    obtain ⟨P, hP, hPc⟩ := hpack w' (t - 1) ht' (Or.inl (by omega))
    refine hnp ⟨E ::ₘ P, ⟨fun F hF => ?_, fun v => ?_⟩, by rw [Multiset.card_cons]; omega⟩
    · rcases Multiset.mem_cons.1 hF with rfl | h
      · exact hEH
      · exact hP.1 F h
    · have h1 := hP.2 v
      have h2 := hadd v
      unfold load at h1 ⊢
      rw [Multiset.countP_cons]
      omega
  -- the largest exact member
  have hXne : X.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have h1 : rank A = 0 := by
      unfold rank
      simp [hA, h]
    omega
  obtain ⟨E₀, hE₀, hmax⟩ := exists_max_image X card hXne
  set d := E₀.card with hd
  have hd3 : 3 ≤ d := h3 E₀ hE₀
  obtain ⟨hE₀H, hE₀S, hE₀B⟩ := (hmemX E₀).1 hE₀
  have hrd : rank A + d ≤ (supp w).card + 1 := by
    choose Bc hBc hBct hBcv using hcovered
    have hmeet : ∀ u ∈ E₀, ∀ v ∈ E₀, (v ∈ Bc u ↔ v = u) := by
      intro u hu v hv
      obtain ⟨a, ha⟩ := card_eq_one.1 (hE₀B _ (hBc u) (hBct u))
      have hua : u = a := mem_singleton.1 (ha ▸ mem_inter.2 ⟨hu, hBcv u⟩)
      constructor
      · intro h
        rw [hua]
        exact mem_singleton.1 (ha ▸ mem_inter.2 ⟨hv, h⟩)
      · rintro rfl
        exact hBcv v
    obtain ⟨u₀, hu₀⟩ : E₀.Nonempty := card_pos.1 (by omega)
    set I := E₀.erase u₀ with hIdef
    set S := supp w with hSdef
    let φ : I → V → ℝ := fun u v =>
      (if v ∈ Bc u.1 then 1 else 0) - (if v ∈ Bc u₀ then 1 else 0)
    let L : (V → ℝ) →ₗ[ℝ] ((↥Sᶜ → ℝ) × (I → ℝ)) :=
      LinearMap.prod (LinearMap.pi (fun v => LinearMap.proj v.1))
        (LinearMap.pi (fun u => ∑ v ∈ S, φ u v • LinearMap.proj v))
    have hL1 : ∀ x v, (L x).1 v = x v.1 := fun x v => rfl
    have hL2 : ∀ x u, (L x).2 u = ∑ v ∈ S, φ u v * x v := by
      intro x u
      simp [L]
    have hker : Submodule.span ℝ (toR '' (A : Set (V → ℤ))) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨E, hE, rfl⟩ := mem_image.1 ha
      obtain ⟨_, hES, hEB⟩ := (hmemX E).1 hE
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine Prod.ext (funext fun v => ?_) (funext fun u => ?_)
      · rw [hL1]
        have : v.1 ∉ E := fun h => (mem_compl.1 v.2) (hES h)
        simp [toR, incVec, this]
      · rw [hL2]
        have key : ∀ B : Finset V, IsCover H B → wt w B = t →
            ∑ v ∈ S, (if v ∈ B then (1 : ℝ) else 0) * toR (incVec E) v = 1 := by
          intro B hB hBt
          have h1 : ∑ v ∈ S, (if v ∈ B then (1 : ℝ) else 0) * toR (incVec E) v
              = ∑ v ∈ S, if v ∈ E ∩ B then 1 else 0 := by
            refine sum_congr rfl (fun v _ => ?_)
            by_cases h1 : v ∈ E <;> by_cases h2 : v ∈ B <;> simp [toR, incVec, h1, h2]
          rw [h1, sum_boole, filter_mem_eq_inter,
            inter_eq_right.2 (inter_subset_left.trans hES), hEB B hB hBt, Nat.cast_one]
        simp only [φ, sub_mul, sum_sub_distrib]
        rw [key _ (hBc _) (hBct _), key _ (hBc _) (hBct _), sub_self]
        rfl
    have hsurj : Function.Surjective L := by
      rintro ⟨p, q⟩
      have hIS : ∀ u : I, u.1 ∈ S := fun u => hE₀S (mem_of_mem_erase u.2)
      let x : V → ℝ := fun v =>
        if hv : v ∈ S then (if hi : v ∈ I then q ⟨v, hi⟩ else 0) else p ⟨v, mem_compl.2 hv⟩
      refine ⟨x, Prod.ext (funext fun v => ?_) (funext fun u => ?_)⟩
      · rw [hL1]
        simp only [x, dite_eq_right (mem_compl.1 v.2)]
      · rw [hL2, sum_eq_single u.1]
        · have h1 : x u.1 = q u := by simp [x, hIS u, u.2]
          have h2 : φ u u.1 = 1 := by
            have hu := mem_erase.1 u.2
            have h3 : u.1 ∉ Bc u₀ := fun h => hu.1 ((hmeet u₀ hu₀ u.1 hu.2).1 h)
            simp [φ, hBcv, h3]
          rw [h1, h2, one_mul]
        · intro v hv hne
          by_cases hi : v ∈ I
          · have hu := mem_erase.1 u.2
            have hv' := mem_erase.1 hi
            have h1 : v ∉ Bc u.1 := fun h => hne ((hmeet u.1 hu.2 v hv'.2).1 h)
            have h2 : v ∉ Bc u₀ := fun h => hv'.1 ((hmeet u₀ hu₀ v hv'.2).1 h)
            simp [φ, h1, h2]
          · simp [x, hv, hi]
        · exact fun h => absurd (hIS u) h
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_pi,
      Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, card_compl] at h1
    have h2 := Submodule.finrank_mono hker
    have h4 : I.card + 1 = d := card_erase_add_one hu₀
    have h5 := card_le_univ S
    unfold rank
    omega
  have htot : ∑ v, w v ≤ d * t := by
    have h1 : ((∑ v, w v : ℕ) : ℝ) = ∑ E ∈ H, y E * (E.card : ℝ) := by
      have h2 := hswap univ
      simp only [inter_univ] at h2
      rw [h2]
      push_cast
      exact sum_congr rfl (fun v _ => (hload v).symm)
    have h3 : ∑ E ∈ H, y E * (E.card : ℝ) ≤ ∑ E ∈ H, y E * (d : ℝ) := by
      refine sum_le_sum (fun E hE => ?_)
      by_cases h : y E = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax E (hyX E hE h)) (hy0 E)
    rw [← sum_mul, hyt, ← h1, mul_comm (t : ℝ)] at h3
    exact_mod_cast h3
  have htot' : ∑ v, w v ≤ t * ((supp w).card + 1 - 2 * t) :=
    htot.trans ((mul_comm d t).le.trans (Nat.mul_le_mul_left t (by omega)))
  refine ⟨hpn, hcovered, h3, hrank, by change rank A + 2 ≤ _; omega, htot', ?_⟩
  have hk : 2 * t ≤ (supp w).card + 1 := by omega
  have h8 : 8 * (t * ((supp w).card + 1 - 2 * t)) ≤ ((supp w).card + 1) ^ 2 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, Nat.add_sub_cancel_left]
    have := two_mul_le_add_sq (4 * t : ℤ) (2 * t + m)
    have h9 : 8 * (t * m) ≤ (2 * t + m) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((m : ℤ) - 2 * t)]
    exact h9
  exact h8

/-- **The test.** A failure can be found at cover value at most `(n - 2) / 2` and total weight
at most `(n + 1) ^ 2 / 8`, where `n` is the number of elements. -/
theorem exists_small_failure {H : Finset (Finset V)} (hI : IsIdeal H)
    (hm : ¬ IsMFMC H) :
    ∃ w t, IsFailure H w t ∧ t ≤ (Fintype.card V - 2) / 2 ∧
      8 * ∑ v, w v ≤ (Fintype.card V + 1) ^ 2 := by
  obtain ⟨w, t, hw⟩ := exists_least_failure hm
  obtain ⟨_, _, _, h1, h2, h5, h3⟩ := half_rank hI hw
  have h4 := card_le_univ (supp w)
  refine ⟨w, t, hw.1, ?_,
    (Nat.mul_le_mul_left 8 h5).trans (h3.trans (Nat.pow_le_pow_left (by omega) 2))⟩
  omega

/-- For an ideal clutter, the max-flow min-cut property need only be checked on the weights
of cover value at most `(n - 2) / 2` and total weight at most `(n + 1) ^ 2 / 8`. -/
theorem isMFMC_iff_small_tests {H : Finset (Finset V)} (hI : IsIdeal H) :
    IsMFMC H ↔ ∀ w t, t ≤ (Fintype.card V - 2) / 2 → 8 * ∑ v, w v ≤ (Fintype.card V + 1) ^ 2 →
      IsCoverNumber H w t → ∃ P, IsPacking H w P ∧ P.card = t := by
  refine ⟨fun h w t _ _ ht => h w t ht, fun h => ?_⟩
  by_contra hm
  obtain ⟨w, t, hf, h1, h2⟩ := exists_small_failure hI hm
  exact hf.2 (h w t h1 h2 hf.1)

end Clutter

/-! ## Sharpness of the lemma: two disjoint odd cycles -/

section Sharp

variable (s : ℕ) [NeZero s]

/-- The vector of the edge from `j` to `j + 1` on cycle `i`: a leading one (at `none`)
followed by the vertex incidences. -/
def edgeVec (e : Fin 2 × ZMod s) : Option (Fin 2 × ZMod s) → ℤ
  | none => 1
  | some p => if p = e then 1 else if p = (e.1, e.2 + 1) then 1 else 0

/-- The edge vectors of two disjoint cycles of length `s`. -/
def cycleGens : Finset (Option (Fin 2 × ZMod s) → ℤ) := univ.image (edgeVec s)

/-- The degree is the leading coordinate. -/
def leading : (Option (Fin 2 × ZMod s) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj none

variable {s}

omit [NeZero s] in
lemma succ_ne (hs : 3 ≤ s) (j : ZMod s) : j + 1 ≠ j := by
  have : Fact (1 < s) := ⟨by omega⟩
  intro h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero j).symm))

omit [NeZero s] in
lemma edgeVec_inj (hs : 3 ≤ s) : Function.Injective (edgeVec s) := by
  intro e f h
  by_contra hne
  have h4 : (e.1, e.2 + 1) ≠ e := fun h => succ_ne hs e.2 (congrArg Prod.snd h)
  -- both ends of `e` lie on the edge `f`
  have key : ∀ p : Fin 2 × ZMod s, edgeVec s e (some p) = 1 → p = f ∨ p = (f.1, f.2 + 1) := by
    intro p hp
    rw [h] at hp
    simp only [edgeVec] at hp
    by_cases h1 : p = f
    · exact Or.inl h1
    by_cases h2 : p = (f.1, f.2 + 1)
    · exact Or.inr h2
    rw [ite_eq_right h1, ite_eq_right h2] at hp
    exact absurd hp zero_ne_one
  have k1 := key e (by simp [edgeVec])
  have k2 := key (e.1, e.2 + 1) (by simp [edgeVec])
  rcases k1 with h1 | h1
  · exact hne h1
  rcases k2 with h2 | h2
  swap
  · obtain ⟨ha, hb⟩ := Prod.mk.inj h2
    exact hne (Prod.ext ha (add_right_cancel hb))
  have h6 := congrArg Prod.snd h1
  have h7 := congrArg Prod.snd h2
  simp only at h6 h7
  have h8 : (2 : ZMod s) = 0 := by
    have : f.2 + 2 = f.2 + 0 := by
      calc f.2 + 2 = (f.2 + 1) + 1 := by ring
        _ = e.2 + 1 := by rw [← h6]
        _ = f.2 + 0 := by rw [h7, add_zero]
    exact add_left_cancel this
  have h9 : ((2 : ℕ) : ZMod s) = 0 := by exact_mod_cast h8
  rw [ZMod.natCast_eq_zero_iff] at h9
  have := Nat.le_of_dvd (by norm_num) h9
  omega

/-- The coordinate of a combination at a vertex is the sum of its two edge coefficients. -/
lemma vertex_coord (hs : 3 ≤ s) (c : Fin 2 × ZMod s → ℝ) (i : Fin 2) (j : ZMod s) :
    (∑ e, c e • toR (edgeVec s e)) (some (i, j + 1)) = c (i, j) + c (i, j + 1) := by
  have h : ∀ e, c e * toR (edgeVec s e) (some (i, j + 1))
      = (if e = (i, j + 1) then c e else 0) + (if e = (i, j) then c e else 0) := by
    intro e
    simp only [toR, edgeVec]
    by_cases h1 : e = (i, j + 1)
    · have h2 : e ≠ (i, j) := fun h => succ_ne hs j (by rw [h1] at h; exact congrArg Prod.snd h)
      rw [ite_eq_left h1.symm, ite_eq_left h1, ite_eq_right h2]
      simp
    by_cases h2 : e = (i, j)
    · rw [ite_eq_right (Ne.symm h1), ite_eq_left (by rw [h2]), ite_eq_right h1, ite_eq_left h2]
      simp
    · have h3 : (i, j + 1) ≠ (e.1, e.2 + 1) := by
        intro h
        obtain ⟨ha, hb⟩ := Prod.mk.inj h
        exact h2 (Prod.ext ha.symm (add_right_cancel hb).symm)
      rw [ite_eq_right (Ne.symm h1), ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]
      simp
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- Around one cycle, integrality of the vertex coordinates makes twice each coefficient
integral and all coefficients congruent modulo one. -/
lemma cycle_parity (hodd : Odd s) (c : ZMod s → ℝ)
    (h : ∀ j, ∃ z : ℤ, c j + c (j + 1) = z) :
    (∃ z : ℤ, 2 * c 0 = z) ∧ ∀ j, ∃ z : ℤ, c j - c 0 = z := by
  have halt : ∀ n : ℕ, ∃ z : ℤ, c n - (-1) ^ n * c 0 = z := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨y, hy⟩ := h n
      refine ⟨y - z, ?_⟩
      push_cast
      rw [← hz, ← hy, pow_succ]
      ring
  have h2 : ∃ z : ℤ, 2 * c 0 = z := by
    obtain ⟨z, hz⟩ := halt s
    rw [ZMod.natCast_self, hodd.neg_one_pow] at hz
    exact ⟨z, by rw [← hz]; ring⟩
  refine ⟨h2, fun j => ?_⟩
  obtain ⟨z, hz⟩ := halt j.val
  rw [ZMod.natCast_zmod_val] at hz
  rcases neg_one_pow_eq_or ℝ j.val with e | e <;> rw [e] at hz
  · exact ⟨z, by rw [← hz]; ring⟩
  · obtain ⟨y, hy⟩ := h2
    exact ⟨z - y, by push_cast; rw [← hz, ← hy]; ring⟩

lemma indep_edgeVec (hs : 3 ≤ s) (hodd : Odd s) :
    LinearIndependent ℝ (fun e => toR (edgeVec s e)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h : ∀ i j, c (i, j + 1) = -c (i, j) := by
    intro i j
    have := vertex_coord hs c i j
    rw [hc, Pi.zero_apply] at this
    linarith
  rintro ⟨i, j⟩
  have halt : ∀ n : ℕ, c (i, (n : ZMod s)) = (-1) ^ n * c (i, 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [h, ih, pow_succ]
      ring
  have h0 : c (i, 0) = 0 := by
    have := halt s
    rw [ZMod.natCast_self, hodd.neg_one_pow] at this
    linarith
  have := halt j.val
  rw [ZMod.natCast_zmod_val, h0, mul_zero] at this
  exact this

lemma sum_cycleGens (hs : 3 ≤ s) {M : Type*} [AddCommMonoid M]
    (f : (Option (Fin 2 × ZMod s) → ℤ) → M) :
    ∑ a ∈ cycleGens s, f a = ∑ e, f (edgeVec s e) :=
  sum_image (fun _ _ _ _ h => edgeVec_inj hs h)

/-- **Sharpness.** For two disjoint cycles of odd length `s ≥ 3` the edge vectors are zero-one
vectors of rank `2 s`, the leading coordinate is a degree, and the least degree of a hole is
exactly `s`: half the sum of all generators is such a hole. -/
theorem cycles_sharp (hs : 3 ≤ s) (hodd : Odd s) :
    (∀ a ∈ cycleGens s, ∀ v, a v = 0 ∨ a v = 1) ∧
      rank (cycleGens s) = 2 * s ∧ IsDegree (cycleGens s) (leading s) ∧
      (∃ w, IsHole (cycleGens s) w ∧ leading s (toR w) = s ∧
        toR w = ∑ a ∈ cycleGens s, (1 / 2 : ℝ) • toR a) ∧
      ∀ u, IsHole (cycleGens s) u → (s : ℝ) ≤ leading s (toR u) := by
  have hli := indep_edgeVec hs hodd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha v
    obtain ⟨e, _, rfl⟩ := mem_image.1 ha
    cases v with
    | none => exact Or.inr rfl
    | some p =>
      simp only [edgeVec]
      split
      · exact Or.inr rfl
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
  · have h1 := finrank_span_eq_card hli
    have h2 : toR '' (cycleGens s : Set (Option (Fin 2 × ZMod s) → ℤ))
        = Set.range (fun e => toR (edgeVec s e)) := by
      rw [cycleGens, coe_image, coe_univ, Set.image_univ, ← Set.range_comp]
      rfl
    unfold rank
    rw [h2, h1, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  · refine ⟨fun a ha => ?_, fun u => ⟨u none, rfl⟩⟩
    obtain ⟨e, _, rfl⟩ := mem_image.1 ha
    simp [leading, toR, edgeVec]
  · let w : Option (Fin 2 × ZMod s) → ℤ := fun v => match v with
      | none => s
      | some _ => 1
    have hw : toR w = ∑ e, (1 / 2 : ℝ) • toR (edgeVec s e) := by
      funext v
      cases v with
      | none =>
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, toR, edgeVec, w, Int.cast_one, Int.cast_natCast,
          smul_eq_mul, mul_one, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
          ZMod.card, nsmul_eq_mul]
        push_cast
        ring
      | some p =>
        obtain ⟨i, j⟩ := p
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by ring⟩
        rw [vertex_coord hs]
        simp [toR, w]
        norm_num
    have hwA : toR w = ∑ a ∈ cycleGens s, (1 / 2 : ℝ) • toR a := by
      rw [sum_cycleGens hs (fun a => (1 / 2 : ℝ) • toR a)]
      exact hw
    refine ⟨w, ⟨⟨fun _ => 1 / 2, fun _ _ => by norm_num, hwA⟩, fun hsum => ?_⟩, ?_, hwA⟩
    · obtain ⟨M, hM, hMs⟩ := AddSubmonoid.exists_multiset_of_mem_closure hsum
      have h1 : M.sum = ∑ a ∈ cycleGens s, M.count a • a :=
        sum_multiset_count_of_subset M _ (fun a ha => hM a (Multiset.mem_toFinset.1 ha))
      rw [hMs, sum_cycleGens hs (fun a => M.count a • a)] at h1
      have h2 : ∑ e, ((M.count (edgeVec s e) : ℝ) - 1 / 2) • toR (edgeVec s e) = 0 := by
        have h3 : toR w = ∑ e, (M.count (edgeVec s e) : ℝ) • toR (edgeVec s e) := by
          rw [h1, toR_sum]
          exact sum_congr rfl (fun e _ => toR_nsmul _ _)
        simp only [sub_smul, sum_sub_distrib]
        rw [← h3, ← hw, sub_self]
      have h4 := Fintype.linearIndependent_iff.1 hli _ h2 (0, 0)
      have h5 : 2 * M.count (edgeVec s (0, 0)) = 1 := by
        have : (2 : ℝ) * M.count (edgeVec s (0, 0)) = 1 := by linarith
        exact_mod_cast this
      omega
    · simp [leading, toR, w]
  · rintro u ⟨⟨c, hc, hu⟩, hus⟩
    rw [sum_cycleGens hs (fun a => c a • toR a)] at hu
    set d : Fin 2 × ZMod s → ℝ := fun e => c (edgeVec s e) with hd
    have hd0 : ∀ e, 0 ≤ d e := fun e => hc _ (mem_image_of_mem _ (mem_univ _))
    have hpar : ∀ i, (∃ z : ℤ, 2 * d (i, 0) = z) ∧ ∀ j, ∃ z : ℤ, d (i, j) - d (i, 0) = z := by
      intro i
      refine cycle_parity hodd (fun j => d (i, j)) (fun j => ⟨u (some (i, j + 1)), ?_⟩)
      rw [← vertex_coord hs d i j, ← hu]
      rfl
    have hlead : leading s (toR u) = ∑ e, d e := by
      rw [hu, map_sum]
      exact sum_congr rfl (fun e _ => by simp [leading, toR, edgeVec, hd])
    -- if both cycles carry integers, `u` is a sum of generators
    have hnot : ¬ ∀ i, ∃ z : ℤ, d (i, 0) = z := by
      intro hint
      apply hus
      have hnat : ∀ e, ∃ n : ℕ, (n : ℝ) = d e := by
        rintro ⟨i, j⟩
        obtain ⟨z, hz⟩ := hint i
        obtain ⟨y, hy⟩ := (hpar i).2 j
        have h1 : d (i, j) = ((y + z : ℤ) : ℝ) := by push_cast; rw [← hy, ← hz]; ring
        have h2 : 0 ≤ y + z := by
          have := hd0 (i, j)
          rw [h1] at this
          exact_mod_cast this
        refine ⟨(y + z).toNat, ?_⟩
        rw [h1]
        exact_mod_cast Int.toNat_of_nonneg h2
      choose n hn using hnat
      have heq : u = ∑ e, n e • edgeVec s e := by
        have : toR u = toR (∑ e, n e • edgeVec s e) := by
          rw [hu, toR_sum]
          exact sum_congr rfl (fun e _ => by rw [toR_nsmul, hn])
        funext v
        exact Int.cast_injective (congrFun this v)
      rw [heq]
      exact sum_mem (fun e _ => nsmul_mem (isSum_gen (mem_image_of_mem _ (mem_univ _))) _)
    -- the leading coordinate forces the two cycles to have the same fractional part
    have hboth : (∃ z : ℤ, d (0, 0) + d (1, 0) = z) := by
      have hcyc : ∀ i, ∃ z : ℤ, ∑ j, d (i, j) = s * d (i, 0) + z := by
        intro i
        choose y hy using (hpar i).2
        refine ⟨∑ j, y j, ?_⟩
        have : ∀ j, d (i, j) = d (i, 0) + y j := fun j => by rw [← hy j]; ring
        rw [sum_congr rfl (fun j _ => this j), sum_add_distrib, sum_const, card_univ, ZMod.card,
          nsmul_eq_mul, Int.cast_sum]
      obtain ⟨z₀, h0⟩ := hcyc 0
      obtain ⟨z₁, h1⟩ := hcyc 1
      have htot : (u none : ℝ) = (s * d (0, 0) + z₀) + (s * d (1, 0) + z₁) := by
        have := hlead
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, h0, h1] at this
        exact this
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨a, ha⟩ := (hpar 0).1
      obtain ⟨b, hb⟩ := (hpar 1).1
      refine ⟨u none - z₀ - z₁ - k * (a + b), ?_⟩
      have hsk : (s : ℝ) = 2 * k + 1 := by exact_mod_cast hk
      push_cast
      rw [htot, ← ha, ← hb, hsk]
      ring
    have hhalf : ∀ i, ¬ ∃ z : ℤ, d (i, 0) = z := by
      intro i hi
      apply hnot
      intro i'
      obtain ⟨z, hz⟩ := hi
      obtain ⟨y, hy⟩ := hboth
      have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
      rcases h01 i with rfl | rfl <;> rcases h01 i' with rfl | rfl
      · exact ⟨z, hz⟩
      · exact ⟨y - z, by push_cast; rw [← hy, ← hz]; ring⟩
      · exact ⟨y - z, by push_cast; rw [← hy, ← hz]; ring⟩
      · exact ⟨z, hz⟩
    have hge : ∀ e, (1 / 2 : ℝ) ≤ d e := by
      rintro ⟨i, j⟩
      obtain ⟨a, ha⟩ := (hpar i).1
      obtain ⟨y, hy⟩ := (hpar i).2 j
      have h2 : 2 * d (i, j) = ((a + 2 * y : ℤ) : ℝ) := by push_cast; rw [← ha, ← hy]; ring
      have h3 : a + 2 * y ≠ 0 := by
        intro h
        apply hhalf i
        refine ⟨-y, ?_⟩
        have : a = -2 * y := by omega
        rw [this] at ha
        push_cast at ha ⊢
        linarith
      have h4 : (0 : ℤ) ≤ a + 2 * y := by
        have := hd0 (i, j)
        have h5 : (0 : ℝ) ≤ ((a + 2 * y : ℤ) : ℝ) := by rw [← h2]; linarith
        exact_mod_cast h5
      have h6 : (1 : ℝ) ≤ ((a + 2 * y : ℤ) : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ a + 2 * y by omega)
      linarith
    rw [hlead]
    refine le_trans ?_ (sum_le_sum (fun e _ => hge e))
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    push_cast
    linarith

end Sharp

/-! ### Further statements and a concrete example -/

section Further
open Finset

open Finset

section General
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Weak duality. -/
lemma packing_le_cover {H : Finset (Finset V)} {w : V → ℕ} {P : Multiset (Finset V)} {B : Finset V}
    (hP : IsPacking H w P) (hB : IsCover H B) : P.card ≤ wt w B := by
  refine (card_le_sum_inter hP.1 hB).trans ?_
  rw [← sum_load]
  exact sum_le_sum (fun v _ => hP.2 v)

/-- With nonempty members, the file's MFMC is "max packing = min cover" for all weights. -/
theorem isMFMC_iff_eq {H : Finset (Finset V)} (hne : ∀ E ∈ H, E.Nonempty) :
    IsMFMC H ↔ ∀ w, ∃ t, IsCoverNumber H w t ∧ IsPackingNumber H w t := by
  classical
  have hcov : ∀ w : V → ℕ, ∃ t, IsCoverNumber H w t := by
    intro w
    have h : ∃ t, ∃ B, IsCover H B ∧ wt w B = t :=
      ⟨_, univ, fun E hE => by simpa using hne E hE, rfl⟩
    exact ⟨Nat.find h, Nat.find_spec h, fun B hB => Nat.find_min' h ⟨B, hB, rfl⟩⟩
  constructor
  · intro hm w
    obtain ⟨t, ht⟩ := hcov w
    obtain ⟨B, hB, hBt⟩ := ht.1
    exact ⟨t, ht, hm w t ht, fun P hP => hBt ▸ packing_le_cover hP hB⟩
  · intro h w t ht
    obtain ⟨s, hs, hp⟩ := h w
    have : s = t := by
      obtain ⟨B, hB, hBs⟩ := hs.1
      obtain ⟨C, hC, hCt⟩ := ht.1
      exact le_antisymm (hCt ▸ hs.2 C hC) (hBs ▸ ht.2 B hB)
    exact this ▸ hp.1

omit [Fintype V] in
/-- Extreme points of the restricted polyhedron vanish outside `S`. -/
theorem extreme_restrict_vanishes {H : Finset (Finset V)} {S : Finset V} {x : V → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (coverPoly (restrict H S))) : ∀ u ∉ S, x u = 0 := by
  obtain ⟨hxm, hxe⟩ := mem_extremePoints.1 hx
  intro u hu
  have hmem : ∀ s : ℝ, 0 ≤ s → Function.update x u s ∈ coverPoly (restrict H S) := by
    intro s hs
    refine ⟨fun a => ?_, fun E hE => ?_⟩
    · rw [Function.update_apply]
      split
      · exact hs
      · exact hxm.1 a
    · have : ∑ a ∈ E, Function.update x u s a = ∑ a ∈ E, x a := by
        refine sum_congr rfl (fun a ha => Function.update_of_ne ?_ _ _)
        rintro rfl
        exact hu ((mem_filter.1 hE).2 ha)
      rw [this]; exact hxm.2 E hE
  have hseg : x ∈ openSegment ℝ (Function.update x u 0) (Function.update x u (2 * x u)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext a
    by_cases ha : a = u
    · subst ha; simp
    · simp [Function.update_of_ne ha]; ring
  have := (hxe _ (hmem 0 le_rfl) _ (hmem (2 * x u) (mul_nonneg zero_le_two (hxm.1 u))) hseg).1
  have := congrFun this u
  simpa using this.symm

/-- "Decreasing any positive coordinate drops the minimum by one." -/
theorem drop_one {H : Finset (Finset V)} (hI : IsIdeal H) {w : V → ℕ} {t : ℕ}
    (hw : IsLeastFailure H w t) (v : V) (hv : w v ≠ 0) :
    IsCoverNumber H (fun u => w u - if u = v then 1 else 0) (t - 1) := by
  obtain ⟨_, hc, _⟩ := half_rank hI hw
  obtain ⟨B, hB, hBt, hvB⟩ := hc v
  have key : ∀ C : Finset V,
      wt (fun u => w u - if u = v then 1 else 0) C + (if v ∈ C then 1 else 0) = wt w C := by
    intro C
    unfold wt
    rw [← sum_ite_eq' C v (fun _ => 1), ← sum_add_distrib]
    refine sum_congr rfl (fun u _ => Nat.sub_add_cancel ?_)
    split
    · next e => rw [e]; omega
    · omega
  refine ⟨⟨B, hB, ?_⟩, fun C hC => ?_⟩
  · have := key B
    rw [ite_eq_left hvB] at this
    omega
  · have h1 := key C
    have h2 := hw.1.1.2 C hC
    split at h1 <;> omega

/-- The intermediate bound `r ≤ k - d + 1`, for every exact member. -/
theorem rank_add_card_le {H : Finset (Finset V)} (hI : IsIdeal H) {w : V → ℕ} {t : ℕ}
    (hw : IsLeastFailure H w t) (E₀ : Finset V) (hE₀ : E₀ ∈ exactMembers H w) :
    exactRank H w + E₀.card ≤ (supp w).card + 1 := by
  classical
  obtain ⟨_, hcovered, h3, _⟩ := half_rank hI hw
  have ht := hw.1.1
  have hd3 := h3 E₀ hE₀
  have hmemX := fun E => mem_exactMembers (H := H) (w := w) ht E
  obtain ⟨_, hE₀S, hE₀B⟩ := (hmemX E₀).1 hE₀
  unfold exactRank rank
  choose Bc hBc hBct hBcv using hcovered
  have hmeet : ∀ u ∈ E₀, ∀ v ∈ E₀, (v ∈ Bc u ↔ v = u) := by
    intro u hu v hv
    obtain ⟨a, ha⟩ := card_eq_one.1 (hE₀B _ (hBc u) (hBct u))
    have hua : u = a := mem_singleton.1 (ha ▸ mem_inter.2 ⟨hu, hBcv u⟩)
    constructor
    · intro h
      rw [hua]
      exact mem_singleton.1 (ha ▸ mem_inter.2 ⟨hv, h⟩)
    · rintro rfl
      exact hBcv v
  obtain ⟨u₀, hu₀⟩ : E₀.Nonempty := card_pos.1 (by omega)
  set I := E₀.erase u₀ with hIdef
  set S := supp w with hSdef
  let φ : I → V → ℝ := fun u v =>
    (if v ∈ Bc u.1 then 1 else 0) - (if v ∈ Bc u₀ then 1 else 0)
  let L : (V → ℝ) →ₗ[ℝ] ((↥Sᶜ → ℝ) × (I → ℝ)) :=
    LinearMap.prod (LinearMap.pi (fun v => LinearMap.proj v.1))
      (LinearMap.pi (fun u => ∑ v ∈ S, φ u v • LinearMap.proj v))
  have hL1 : ∀ x v, (L x).1 v = x v.1 := fun x v => rfl
  have hL2 : ∀ x u, (L x).2 u = ∑ v ∈ S, φ u v * x v := by
    intro x u
    simp [L]
  have hker : Submodule.span ℝ (toR '' (((exactMembers H w).image incVec : Finset (V → ℤ)) :
      Set (V → ℤ))) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨E, hE, rfl⟩ := mem_image.1 ha
    obtain ⟨_, hES, hEB⟩ := (hmemX E).1 hE
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Prod.ext (funext fun v => ?_) (funext fun u => ?_)
    · rw [hL1]
      have : v.1 ∉ E := fun h => (mem_compl.1 v.2) (hES h)
      simp [toR, incVec, this]
    · rw [hL2]
      have key : ∀ B : Finset V, IsCover H B → wt w B = t →
          ∑ v ∈ S, (if v ∈ B then (1 : ℝ) else 0) * toR (incVec E) v = 1 := by
        intro B hB hBt
        have h1 : ∑ v ∈ S, (if v ∈ B then (1 : ℝ) else 0) * toR (incVec E) v
            = ∑ v ∈ S, if v ∈ E ∩ B then 1 else 0 := by
          refine sum_congr rfl (fun v _ => ?_)
          by_cases h1 : v ∈ E <;> by_cases h2 : v ∈ B <;> simp [toR, incVec, h1, h2]
        rw [h1, sum_boole, filter_mem_eq_inter,
          inter_eq_right.2 (inter_subset_left.trans hES), hEB B hB hBt, Nat.cast_one]
      simp only [φ, sub_mul, sum_sub_distrib]
      rw [key _ (hBc _) (hBct _), key _ (hBc _) (hBct _), sub_self]
      rfl
  have hsurj : Function.Surjective L := by
    rintro ⟨p, q⟩
    have hIS : ∀ u : I, u.1 ∈ S := fun u => hE₀S (mem_of_mem_erase u.2)
    let x : V → ℝ := fun v =>
      if hv : v ∈ S then (if hi : v ∈ I then q ⟨v, hi⟩ else 0) else p ⟨v, mem_compl.2 hv⟩
    refine ⟨x, Prod.ext (funext fun v => ?_) (funext fun u => ?_)⟩
    · rw [hL1]
      simp only [x, dite_eq_right (mem_compl.1 v.2)]
    · rw [hL2, sum_eq_single u.1]
      · have h1 : x u.1 = q u := by simp [x, hIS u, u.2]
        have h2 : φ u u.1 = 1 := by
          have hu := mem_erase.1 u.2
          have h3 : u.1 ∉ Bc u₀ := fun h => hu.1 ((hmeet u₀ hu₀ u.1 hu.2).1 h)
          simp [φ, hBcv, h3]
        rw [h1, h2, one_mul]
      · intro v hv hne
        by_cases hi : v ∈ I
        · have hu := mem_erase.1 u.2
          have hv' := mem_erase.1 hi
          have h1 : v ∉ Bc u.1 := fun h => hne ((hmeet u.1 hu.2 v hv'.2).1 h)
          have h2 : v ∉ Bc u₀ := fun h => hv'.1 ((hmeet u₀ hu₀ v hv'.2).1 h)
          simp [φ, h1, h2]
        · simp [x, hv, hi]
      · exact fun h => absurd (hIS u) h
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, card_compl] at h1
  have h2 := Submodule.finrank_mono hker
  have h4 : I.card + 1 = E₀.card := card_erase_add_one hu₀
  have h5 := card_le_univ S
  omega

end General

/-! ### Non-vacuity: the triangles of `K4` (edges 12,13,14,23,24,34 = 0..5) -/

def Q6 : Finset (Finset (Fin 6)) := {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {3, 4, 5}}

theorem Q6_clutter : (∀ E ∈ Q6, E.Nonempty) ∧ ∀ E ∈ Q6, ∀ F ∈ Q6, E ⊆ F → E = F := by decide

def tri : Fin 4 → List (Fin 6) := ![[0, 1, 3], [0, 2, 4], [1, 2, 5], [3, 4, 5]]

def star : Fin 4 → Fin 6 → Bool := fun i e =>
  (![[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]] i : List (Fin 6)).contains e

def cands : List (Fin 6 → ℤ) := [
![0,0,0,0,0,1], ![1,0,0,0,0,0], ![0,1,-1,-1,1,0], ![0,0,0,0,1,0], ![0,1,0,0,0,0], ![1,0,-1,-1,0,1], ![1,-1,0,0,-1,1], ![0,0,0,1,0,0], ![0,0,1,0,0,0], ![0,0,0,0,1,-1], ![0,0,1,0,0,-1], ![0,0,1,0,-1,0], ![0,1,0,-1,0,0], ![0,0,0,1,0,-1], ![0,0,0,1,-1,0], ![0,0,1,0,-1,-1], ![0,1,-1,0,0,0], ![1,0,0,-1,0,0], ![1,0,-1,0,0,0], ![1,1,-1,0,0,0], ![1,-1,0,0,0,0], ![0,0,1,0,1,-1], ![0,0,1,0,-1,1], ![0,1,0,0,0,-1], ![0,1,0,1,0,-1], ![0,1,0,-1,0,1], ![0,1,0,-1,0,-1], ![1,0,0,0,-1,0], ![1,0,0,1,-1,0], ![1,0,0,-1,1,0], ![1,0,0,-1,-1,0], ![1,-1,1,0,0,0], ![1,-1,-1,0,0,0], ![0,0,1,1,0,-1], ![0,0,1,1,-1,0], ![0,0,1,2,-1,-1], ![0,1,0,0,1,-1], ![0,1,0,-1,1,0], ![0,1,0,-1,2,-1], ![0,1,-1,0,1,0], ![0,1,-1,-1,0,0], ![0,1,-2,-1,0,1], ![0,2,-1,0,1,-1], ![1,0,0,0,-1,1], ![1,0,0,-1,0,1], ![1,0,0,-1,-1,2], ![1,0,-1,0,0,1], ![1,0,-1,-1,0,0], ![1,0,-2,-1,1,0], ![1,1,-1,-2,0,0], ![1,-1,0,0,0,1], ![1,-1,0,0,-1,0], ![1,-1,1,0,-2,0], ![1,-1,-1,0,0,2], ![1,-2,0,1,-1,0], ![2,0,-1,0,-1,1], ![2,-1,0,-1,0,1]]

def good (F : Fin 6 → Bool) (T : Fin 4 → Bool) : Bool :=
  (!decide (∀ i, T i = true → (tri i).countP F ≠ 1)) ||
  decide (∀ e, F e = false) ||
  cands.any (fun d => decide (∃ e, d e ≠ 0) && decide (∀ e, F e = false → d e = 0) &&
    decide (∀ i, T i = true → ((tri i).map d).sum = 0)) ||
  decide (∃ i : Fin 4, (∀ e, F e = star i e) ∧
    ∀ j : Fin 4, T j = true ∨ ∀ e ∈ tri j, F e = false)

lemma good_all : ∀ a b c d e f g h i j : Bool, good ![a, b, c, d, e, f] ![g, h, i, j] = true := by
  decide +kernel

lemma mem_Q6 (x : Fin 6 → ℝ) : x ∈ coverPoly Q6 ↔
    (∀ v, 0 ≤ x v) ∧ ∀ i, 1 ≤ ((tri i).map x).sum := by
  have h : ∀ i : Fin 4, ∑ v ∈ (tri i).toFinset, x v = ((tri i).map x).sum :=
    fun i => List.sum_toFinset x (by revert i; decide)
  have hQ : Q6 = univ.image (fun i => (tri i).toFinset) := by decide
  unfold coverPoly
  rw [hQ]
  simp only [Set.mem_ofPred_eq, forall_mem_image, mem_univ, true_implies, h]

theorem Q6_ideal : IsIdeal Q6 := by
  classical
  intro x hx v
  obtain ⟨hxm, hxe⟩ := mem_extremePoints.1 hx
  obtain ⟨h0, h1⟩ := (mem_Q6 x).1 hxm
  have hle : ∀ e, x e ≤ 1 := by
    intro e
    by_contra hc
    push Not at hc
    let y : Fin 6 → ℝ := Function.update x e 1
    let z : Fin 6 → ℝ := Function.update x e (2 * x e - 1)
    have hmem : ∀ s : ℝ, 1 ≤ s → Function.update x e s ∈ coverPoly Q6 := by
      intro s hs
      refine ⟨fun a => ?_, fun E hE => ?_⟩
      · rw [Function.update_apply]; split
        · linarith
        · exact h0 a
      · by_cases he : e ∈ E
        · refine le_trans ?_ (single_le_sum (fun a _ => ?_) he)
          · simpa using hs
          · rw [Function.update_apply]; split
            · linarith
            · exact h0 a
        · have : ∑ a ∈ E, Function.update x e s a = ∑ a ∈ E, x a :=
            sum_congr rfl (fun a ha => Function.update_of_ne (fun h => he (by rw [← h]; exact ha)) _ _)
          rw [this]; exact hxm.2 E hE
    have hseg : x ∈ openSegment ℝ y z := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext a
      by_cases ha : a = e
      · subst ha; simp [y, z]; ring
      · simp [y, z, Function.update_of_ne ha]; ring
    have := (hxe _ (hmem 1 le_rfl) _ (hmem (2 * x e - 1) (by linarith)) hseg).1
    have := congrFun this e
    simp at this
    linarith
  set F : Fin 6 → Bool := fun e => decide (x e ≠ 0 ∧ x e ≠ 1) with hF
  set T : Fin 4 → Bool := fun i => decide (((tri i).map x).sum = 1) with hT
  have hFf : ∀ e, F e = false → x e = 0 ∨ x e = 1 := by
    intro e he
    simp [hF] at he
    by_cases h : x e = 0
    · exact Or.inl h
    · exact Or.inr (he h)
  have hFt : ∀ e, F e = true → 0 < x e ∧ x e < 1 := by
    intro e he
    simp [hF] at he
    exact ⟨lt_of_le_of_ne (h0 e) (Ne.symm he.1), lt_of_le_of_ne (hle e) he.2⟩
  have hg : good F T = true := by
    have hF6 : F = ![F 0, F 1, F 2, F 3, F 4, F 5] := by
      funext e; fin_cases e <;> rfl
    have hT4 : T = ![T 0, T 1, T 2, T 3] := by
      funext e; fin_cases e <;> rfl
    rw [hF6, hT4]; exact good_all ..
  unfold good at hg
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · -- a tight triangle cannot have exactly one fractional edge
    exfalso
    apply hg
    intro i hi hc
    have hs : ((tri i).map x).sum = 1 := by simpa [hT] using hi
    have key : ∀ a b c : Fin 6, x a + x b + x c = 1 → List.countP F [a, b, c] ≠ 1 := by
      intro a b c habc hcnt
      have one : ∀ a b c : Fin 6, x a + x b + x c = 1 → F a = true → F b = false → F c = false →
          False := by
        intro a b c h ha hb hc
        have := hFt a ha
        rcases hFf b hb with h2 | h2 <;> rcases hFf c hc with h3 | h3 <;> linarith [this.1, this.2]
      cases ha : F a <;> cases hb : F b <;> cases hc : F c <;>
        simp [ha, hb, hc] at hcnt
      · exact one c a b (by linarith) hc ha hb
      · exact one b a c (by linarith) hb ha hc
      · exact one a b c habc ha hb hc
    fin_cases i <;> simp [tri] at hs hc <;> exact key _ _ _ (by rw [← hs]; ring) hc
  · rcases hFf v (hg v) with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  · -- a direction of perturbation contradicts extremality
    exfalso
    obtain ⟨d, _, ⟨⟨e₀, he₀⟩, hsupp⟩, htight⟩ := hg
    have hsmall : ∀ᶠ ε : ℝ in nhds 0, (∀ e, 0 ≤ x e + ε * (d e : ℝ)) ∧
        ∀ i, 1 ≤ ((tri i).map (fun e => x e + ε * (d e : ℝ))).sum := by
      refine Filter.Eventually.and (Filter.eventually_all.2 fun e => ?_)
        (Filter.eventually_all.2 fun i => ?_)
      · cases he : F e
        · exact Filter.Eventually.of_forall (fun ε => by simp [hsupp e he, h0 e])
        · have : Filter.Tendsto (fun ε : ℝ => x e + ε * (d e : ℝ)) (nhds 0) (nhds (x e)) :=
            (by fun_prop : Continuous fun ε : ℝ => x e + ε * (d e : ℝ)).tendsto' 0 _ (by simp)
          exact (this.eventually_const_lt (hFt e he).1).mono fun _ h => h.le
      · have hsum : ∀ ε : ℝ, ((tri i).map (fun e => x e + ε * (d e : ℝ))).sum
            = ((tri i).map x).sum + ε * (((tri i).map d).sum : ℤ) := by
          intro ε
          fin_cases i <;> simp [tri] <;> ring
        simp only [hsum]
        cases hi : T i
        · have hlt : 1 < ((tri i).map x).sum := by
            refine lt_of_le_of_ne (h1 i) (fun h => ?_)
            simp [hT, ← h] at hi
          have : Filter.Tendsto (fun ε : ℝ => ((tri i).map x).sum + ε * (((tri i).map d).sum : ℤ))
              (nhds 0) (nhds ((tri i).map x).sum) :=
            (by fun_prop : Continuous fun ε : ℝ =>
              ((tri i).map x).sum + ε * (((tri i).map d).sum : ℤ)).tendsto' 0 _ (by simp)
          exact (this.eventually_const_lt hlt).mono fun _ h => h.le
        · refine Filter.Eventually.of_forall (fun ε => ?_)
          rw [htight i hi]
          simpa using h1 i
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hsmall
    have hm : ∀ ε : ℝ, |ε| < δ → (fun e => x e + ε * (d e : ℝ)) ∈ coverPoly Q6 :=
      fun ε hε => (mem_Q6 _).2 (hb (by simpa [Real.dist_eq] using hε))
    have hseg : x ∈ openSegment ℝ (fun e => x e + δ / 2 * (d e : ℝ))
        (fun e => x e + (-(δ / 2)) * (d e : ℝ)) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext a; simp; ring
    have := (hxe _ (hm _ (by rw [abs_of_pos (by linarith)]; linarith))
      _ (hm _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)) hseg).1
    have := congrFun this e₀
    have h2 : δ / 2 * (d e₀ : ℝ) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · exact he₀ (by exact_mod_cast h)
  · -- the three edges at a vertex of `K4`: the values are one half and the last triangle fails
    exfalso
    obtain ⟨i, hi, hj⟩ := hg
    have tight : ∀ j, T j = true → ((tri j).map x).sum = 1 := fun j h => by simpa [hT] using h
    have zero : ∀ j, (∀ e ∈ tri j, F e = false) → ∀ a b c : Fin 6, tri j = [a, b, c] →
        x a = 0 ∨ x a = 1 := fun j h a b c e => hFf a (h a (by simp [e]))
    have frac : ∀ e, star i e = true → 0 < x e ∧ x e < 1 := fun e he => hFt e (by rw [hi]; exact he)
    have out : ∀ e, star i e = false → x e = 0 ∨ x e = 1 := fun e he => hFf e (by rw [hi]; exact he)
    have T_of : ∀ j : Fin 4, (∃ e ∈ tri j, star i e = true) → T j = true := by
      intro j ⟨e, he, hs⟩
      rcases hj j with h | h
      · exact h
      · have := h e he
        rw [hi, hs] at this
        exact absurd this (by simp)
    have a1 := h1 0
    have a2 := h1 1
    have a3 := h1 2
    have a4 := h1 3
    have key : ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → (c = 0 ∨ c = 1) → a + b + c = 1 → c = 0 := by
      intro a b c ha _ hb hc h
      rcases hc with hc | hc
      · exact hc
      · linarith
    fin_cases i
    · have t1 := tight 0 (T_of 0 (by decide))
      have t2 := tight 1 (T_of 1 (by decide))
      have t3 := tight 2 (T_of 2 (by decide))
      simp [tri] at t1 t2 t3 a4
      have p := frac 0 (by decide); have q := frac 1 (by decide); have r := frac 2 (by decide)
      have c3 := key _ _ _ p.1 p.2 q.1 (out 3 (by decide)) (by linarith)
      have c4 := key _ _ _ p.1 p.2 r.1 (out 4 (by decide)) (by linarith)
      have c5 := key _ _ _ q.1 q.2 r.1 (out 5 (by decide)) (by linarith)
      linarith
    · have t1 := tight 0 (T_of 0 (by decide))
      have t2 := tight 1 (T_of 1 (by decide))
      have t4 := tight 3 (T_of 3 (by decide))
      simp [tri] at t1 t2 t4 a3
      have p := frac 0 (by decide); have q := frac 3 (by decide); have r := frac 4 (by decide)
      have c1 := key _ _ _ p.1 p.2 q.1 (out 1 (by decide)) (by linarith)
      have c2 := key _ _ _ p.1 p.2 r.1 (out 2 (by decide)) (by linarith)
      have c5 := key _ _ _ q.1 q.2 r.1 (out 5 (by decide)) (by linarith)
      linarith
    · have t1 := tight 0 (T_of 0 (by decide))
      have t3 := tight 2 (T_of 2 (by decide))
      have t4 := tight 3 (T_of 3 (by decide))
      simp [tri] at t1 t3 t4 a2
      have p := frac 1 (by decide); have q := frac 3 (by decide); have r := frac 5 (by decide)
      have c0 := key _ _ _ p.1 p.2 q.1 (out 0 (by decide)) (by linarith)
      have c2 := key _ _ _ p.1 p.2 r.1 (out 2 (by decide)) (by linarith)
      have c4 := key _ _ _ q.1 q.2 r.1 (out 4 (by decide)) (by linarith)
      linarith
    · have t2 := tight 1 (T_of 1 (by decide))
      have t3 := tight 2 (T_of 2 (by decide))
      have t4 := tight 3 (T_of 3 (by decide))
      simp [tri] at t2 t3 t4 a1
      have p := frac 2 (by decide); have q := frac 4 (by decide); have r := frac 5 (by decide)
      have c0 := key _ _ _ p.1 p.2 q.1 (out 0 (by decide)) (by linarith)
      have c1 := key _ _ _ p.1 p.2 r.1 (out 1 (by decide)) (by linarith)
      have c3 := key _ _ _ q.1 q.2 r.1 (out 3 (by decide)) (by linarith)
      linarith

set_option maxRecDepth 8000 in
theorem Q6_failure : IsFailure Q6 (fun _ => 1) 2 := by
  have h2 : ∀ B : Finset (Fin 6), IsCover Q6 B → 2 ≤ B.card := by
    unfold IsCover; decide
  refine ⟨⟨⟨{0, 5}, by unfold IsCover; decide, by decide⟩,
    fun B hB => by simpa [wt] using h2 B hB⟩, ?_⟩
  rintro ⟨P, hP, hc⟩
  obtain ⟨E, F, rfl⟩ := Multiset.card_eq_two.1 hc
  have hd : ∀ E ∈ Q6, ∀ F ∈ Q6, ∃ v, v ∈ E ∧ v ∈ F := by decide
  obtain ⟨v, hE, hF⟩ := hd E (hP.1 E (by simp)) F (hP.1 F (by simp))
  have := hP.2 v
  simp [load, hE] at this
  rw [← Multiset.cons_zero, Multiset.countP_cons] at this
  simp [hF] at this

theorem Q6_not_MFMC : ¬ IsMFMC Q6 := fun h =>
  Q6_failure.2 (h _ _ Q6_failure.1)

/-- The all-ones weight is a least failure, so `half_rank` is not vacuous. -/
theorem Q6_least : IsLeastFailure Q6 (fun _ => 1) 2 := by
  obtain ⟨w, t, hw⟩ := exists_least_failure Q6_not_MFMC
  obtain ⟨_, _, _, h1, h2, _⟩ := half_rank Q6_ideal hw
  have ht2 : t ≤ 2 := by
    rcases hw.2 _ _ Q6_failure with h | ⟨h, _⟩ <;> omega
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hw.1.2 ⟨0, ⟨by simp, fun v => by simp [load]⟩, rfl⟩
  have ht1 : t ≠ 1 := by
    rintro rfl
    apply hw.1.2
    have : ∃ E ∈ Q6, ∀ v ∈ E, w v ≠ 0 := by
      by_contra hc
      push Not at hc
      have hB : IsCover Q6 (univ.filter (fun v => w v = 0)) := by
        intro E hE
        obtain ⟨v, hv, h⟩ := hc E hE
        exact ⟨v, mem_inter.2 ⟨hv, mem_filter.2 ⟨mem_univ _, h⟩⟩⟩
      have := hw.1.1.2 _ hB
      rw [wt, sum_eq_zero (fun v hv => (mem_filter.1 hv).2)] at this
      omega
    obtain ⟨E, hE, h⟩ := this
    refine ⟨{E}, ⟨fun F hF => by rwa [Multiset.mem_singleton.1 hF], fun v => ?_⟩, rfl⟩
    rw [load, ← Multiset.cons_zero, Multiset.countP_cons]
    by_cases hv : v ∈ E
    · simp [hv]; exact Nat.pos_of_ne_zero (h v hv)
    · simp [hv]
  have ht : t = 2 := by omega
  subst ht
  have hk : (supp w).card = Fintype.card (Fin 6) := by
    have := card_le_univ (supp w)
    simp only [Fintype.card_fin] at this ⊢
    omega
  have hall := (card_eq_iff_eq_univ _).1 hk
  have h6 : 6 ≤ ∑ v, w v := by
    have : ∀ v, 1 ≤ w v := fun v => by
      have : v ∈ supp w := hall ▸ mem_univ v
      exact Nat.pos_of_ne_zero (mem_filter.1 this).2
    simpa using sum_le_sum (s := univ) (fun v _ => this v)
  refine ⟨Q6_failure, fun w' t' h' => ?_⟩
  rcases hw.2 w' t' h' with h | ⟨h, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by simpa using h6.trans hs⟩

/-- All the bounds are attained at `n = 6`: `t = 2 = (n-2)/2`, `r = 4`, `k = 6`, total `6`. -/
theorem Q6_tight : exactRank Q6 (fun _ => 1) = 4 ∧ (supp (fun _ : Fin 6 => 1)).card = 6 := by
  obtain ⟨_, _, _, h1, h2, _⟩ := half_rank Q6_ideal Q6_least
  have h : (supp (fun _ : Fin 6 => 1)).card = 6 := by decide
  exact ⟨by omega, h⟩


end Further

end AbdiSchwarczMfmcTest

