import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Covering numbers and the covering index

`covNum l K` is the least number of translates of `l • K` whose union contains `K`, and
`coin K` is the infimum of `covNum l K / (1 - l)` over `0 < l ≤ 1 / 2`. This file has the
general facts: finiteness for convex bodies, monotonicity, affine invariance, products with
cubes (Lemma 5 of the written proof) and the lower bound from a measure.
-/

open Set MeasureTheory
open scoped Pointwise

namespace CoveringIndexConvexBodies

section Defs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The translates `c + l • K`, `c ∈ t`, cover `K`. -/
def IsTranslateCover (l : ℝ) (K : Set V) (t : Finset V) : Prop :=
  K ⊆ ⋃ c ∈ t, c +ᵥ l • K

/-- `N_l(K)`: the least number of translates of `l • K` whose union contains `K`. (If no finite
family of translates covers `K`, the value is `0`; this does not happen for convex bodies and
`l ≠ 0`, see `exists_cover`.) -/
noncomputable def covNum (l : ℝ) (K : Set V) : ℕ :=
  sInf {n | ∃ t : Finset V, t.card = n ∧ IsTranslateCover l K t}

/-- The covering index of Bezdek and Khan: the infimum of `N_l(K) / (1 - l)` over
`0 < l ≤ 1 / 2`. -/
noncomputable def coin (K : Set V) : ℝ :=
  sInf ((fun l : ℝ => (covNum l K : ℝ) / (1 - l)) '' Ioc 0 (1 / 2))

/-- The cube `[-1, 1] ^ m`, a point for `m = 0`. -/
def cube (m : ℕ) : Set (Fin m → ℝ) := {y | ∀ i, |y i| ≤ 1}

end Defs

section Basic

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {l l' : ℝ} {K : Set V} {t : Finset V}

lemma mem_translate {c x : V} : x ∈ (c +ᵥ l • K : Set V) ↔ ∃ y ∈ K, c + l • y = x := by
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact vadd_mem_vadd_set (smul_mem_smul_set hy)

lemma isTranslateCover_iff :
    IsTranslateCover l K t ↔ ∀ x ∈ K, ∃ c ∈ t, ∃ y ∈ K, c + l • y = x := by
  simp only [IsTranslateCover, subset_def, mem_iUnion, exists_prop, mem_translate]

lemma covNum_le {n : ℕ} (h : IsTranslateCover l K t) (hn : t.card ≤ n) : covNum l K ≤ n := by
  refine le_trans (Nat.sInf_le ?_) hn
  exact ⟨t, rfl, h⟩

lemma exists_cover_card (h : ∃ t, IsTranslateCover l K t) :
    ∃ t, IsTranslateCover l K t ∧ t.card = covNum l K := by
  obtain ⟨t, ht⟩ := h
  have hne : {n | ∃ t : Finset V, t.card = n ∧ IsTranslateCover l K t}.Nonempty :=
    ⟨t.card, t, rfl, ht⟩
  obtain ⟨s, hs, hc⟩ := Nat.sInf_mem hne
  exact ⟨s, hc, hs⟩

lemma le_covNum {n : ℕ} (h : ∃ t, IsTranslateCover l K t)
    (hn : ∀ t, IsTranslateCover l K t → n ≤ t.card) : n ≤ covNum l K := by
  obtain ⟨t, ht, hc⟩ := exists_cover_card h
  exact hc ▸ hn t ht

lemma covNum_eq_zero (h : ¬ ∃ t, IsTranslateCover l K t) : covNum l K = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inr (eq_empty_of_forall_notMem ?_))
  rintro n ⟨t, -, ht⟩
  exact h ⟨t, ht⟩

lemma one_le_covNum (h : ∃ t, IsTranslateCover l K t) (hK : K.Nonempty) : 1 ≤ covNum l K := by
  refine le_covNum h fun t ht => ?_
  obtain ⟨x, hx⟩ := hK
  obtain ⟨c, hc, -⟩ := isTranslateCover_iff.1 ht x hx
  exact Finset.card_pos.2 ⟨c, hc⟩

lemma coin_bddBelow : BddBelow ((fun l : ℝ => (covNum l K : ℝ) / (1 - l)) '' Ioc 0 (1 / 2)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (by linarith [hl.2])

lemma coin_le (hl : 0 < l) (hl' : l ≤ 1 / 2) : coin K ≤ covNum l K / (1 - l) :=
  csInf_le coin_bddBelow ⟨l, ⟨hl, hl'⟩, rfl⟩

lemma coin_le_two_mul {n : ℕ} (h : covNum (1 / 2) K ≤ n) : coin K ≤ 2 * n := by
  have h1 := coin_le (K := K) (l := 1 / 2) (by norm_num) le_rfl
  have h2 : (covNum (1 / 2) K : ℝ) ≤ n := by exact_mod_cast h
  have h3 : (covNum (1 / 2) K : ℝ) / (1 - 1 / 2) = 2 * covNum (1 / 2) K := by ring
  linarith

lemma le_coin {a : ℝ} (h : ∀ l, 0 < l → l ≤ 1 / 2 → a * (1 - l) ≤ covNum l K) : a ≤ coin K := by
  refine le_csInf ⟨_, 1 / 2, by norm_num, rfl⟩ ?_
  rintro _ ⟨l, hl, rfl⟩
  exact (le_div_iff₀ (by linarith [hl.2])).2 (h l hl.1 hl.2)

/-- Finitely many translates of `l • K` cover a convex body `K`. -/
lemma exists_cover [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V]
    (hK : IsCompact K) (hi : (interior K).Nonempty) (hl : l ≠ 0) :
    ∃ t, IsTranslateCover l K t := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun c : V => c +ᵥ l • interior K)
    (fun c => (isOpen_interior.smul₀ hl).vadd c) (fun x _ => by
      refine mem_iUnion.2 ⟨x - l • p, mem_translate.2 ⟨p, hp, by simp⟩⟩)
  refine ⟨t, ht.trans ?_⟩
  exact iUnion₂_mono fun c _ => vadd_set_mono (smul_set_mono interior_subset)

/-- `N_l(K)` does not increase with `l`. -/
lemma covNum_anti (hK : Convex ℝ K) (hl : 0 < l) (hll : l ≤ l')
    (h : ∃ t, IsTranslateCover l K t) : covNum l' K ≤ covNum l K := by
  classical
  obtain ⟨t, ht, hc⟩ := exists_cover_card h
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact (covNum_le (t := ∅) (empty_subset _) le_rfl).trans (Nat.zero_le _)
  rw [← hc]
  refine covNum_le (t := t.image fun c => c - (l' - l) • p) ?_ Finset.card_image_le
  rw [isTranslateCover_iff] at ht ⊢
  intro x hx
  obtain ⟨c, hc, y, hy, rfl⟩ := ht x hx
  have hl' : 0 < l' := hl.trans_le hll
  refine ⟨_, Finset.mem_image_of_mem _ hc, (l / l') • y + (1 - l / l') • p,
    hK hy hp (by positivity) (by rw [sub_nonneg, div_le_one hl']; exact hll) (by ring), ?_⟩
  have h1 : l' * (l / l') = l := by field_simp
  have h2 : l' * (1 - l / l') = l' - l := by field_simp
  rw [smul_add, smul_smul, smul_smul, h1, h2]
  abel

lemma IsTranslateCover.affine_image [DecidableEq W] (h : IsTranslateCover l K t)
    (e : V →ᵃ[ℝ] W) : IsTranslateCover l (e '' K) (t.image fun c => e c - l • e 0) := by
  rw [isTranslateCover_iff] at h ⊢
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, y, hy, rfl⟩ := h x hx
  refine ⟨_, Finset.mem_image_of_mem _ hc, e y, mem_image_of_mem _ hy, ?_⟩
  have h1 : ∀ v, e v = e.linear v + e 0 := fun v => by
    have := e.map_vadd 0 v
    simpa using this
  rw [h1 (c + l • y), h1 c, h1 y, map_add, map_smul, smul_add]
  abel

lemma covNum_affine_image_le (e : V ≃ᵃ[ℝ] W) (h : ∃ t, IsTranslateCover l K t) :
    covNum l (e '' K) ≤ covNum l K := by
  classical
  obtain ⟨t, ht, hc⟩ := exists_cover_card h
  exact hc ▸ covNum_le (ht.affine_image e.toAffineMap) Finset.card_image_le

/-- Covering numbers are affine invariants. -/
theorem covNum_affine_image (e : V ≃ᵃ[ℝ] W) : covNum l (e '' K) = covNum l K := by
  classical
  have hK : e.symm '' (e '' K) = K := by
    rw [image_image]
    simp
  by_cases h : ∃ t, IsTranslateCover l K t
  · refine (covNum_affine_image_le e h).antisymm ?_
    obtain ⟨t, ht⟩ := h
    have := covNum_affine_image_le (l := l) (K := e '' K) e.symm
      ⟨_, ht.affine_image e.toAffineMap⟩
    rwa [hK] at this
  · rw [covNum_eq_zero h, covNum_eq_zero]
    rintro ⟨t, ht⟩
    have := ht.affine_image e.symm.toAffineMap
    exact h ⟨t.image fun c => e.symm c - l • e.symm 0, hK ▸ this⟩

/-- The covering index is an affine invariant. -/
theorem coin_affine_image (e : V ≃ᵃ[ℝ] W) : coin (e '' K) = coin K := by
  simp only [coin, covNum_affine_image]

theorem coin_linear_image (e : V ≃ₗ[ℝ] W) : coin (e '' K) = coin K :=
  coin_affine_image e.toAffineEquiv

theorem coin_neg : coin (-K) = coin K := by
  rw [← coin_linear_image (K := K) (LinearEquiv.neg ℝ)]
  congr 1
  ext x
  simp

theorem coin_smul {a : ℝ} (ha : a ≠ 0) : coin (a • K) = coin K :=
  coin_linear_image (LinearEquiv.smulOfNeZero ℝ V a ha)

/-! ### Products -/

lemma covNum_prod_le {L : Set W} (h : ∃ t, IsTranslateCover l K t)
    (h' : ∃ t, IsTranslateCover l L t) :
    covNum l (K ×ˢ L) ≤ covNum l K * covNum l L := by
  obtain ⟨t, ht, hc⟩ := exists_cover_card h
  obtain ⟨u, hu, hd⟩ := exists_cover_card h'
  rw [← hc, ← hd, ← Finset.card_product]
  refine covNum_le (t := t ×ˢ u) ?_ le_rfl
  rw [isTranslateCover_iff] at ht hu ⊢
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨c, hc, a, ha, rfl⟩ := ht x hx
  obtain ⟨d, hd, b, hb, rfl⟩ := hu y hy
  exact ⟨(c, d), Finset.mem_product.2 ⟨hc, hd⟩, (a, b), ⟨ha, hb⟩, rfl⟩

lemma exists_cover_pi {k : ℕ} {t : Finset V} (h : IsTranslateCover l K t) :
    IsTranslateCover l (univ.pi fun _ : Fin k => K) (Fintype.piFinset fun _ : Fin k => t) := by
  rw [isTranslateCover_iff] at h ⊢
  intro x hx
  choose c hc y hy hxy using fun i => h (x i) (hx i (mem_univ i))
  exact ⟨c, Fintype.mem_piFinset.2 hc, y, fun i _ => hy i, funext hxy⟩

lemma covNum_pi_le {k : ℕ} (h : ∃ t, IsTranslateCover l K t) :
    covNum l (univ.pi fun _ : Fin k => K) ≤ covNum l K ^ k := by
  obtain ⟨t, ht, hc⟩ := exists_cover_card h
  refine covNum_le (exists_cover_pi ht) ?_
  rw [Fintype.card_piFinset_const, hc]

lemma cube_half_cover (m : ℕ) : ∃ t, IsTranslateCover (1 / 2) (cube m) t ∧ t.card ≤ 2 ^ m := by
  classical
  refine ⟨Fintype.piFinset fun _ : Fin m => {-1 / 2, 1 / 2}, ?_, ?_⟩
  · rw [isTranslateCover_iff]
    intro x hx
    have hx' := fun i => abs_le.1 (hx i)
    refine ⟨fun i => if 0 ≤ x i then 1 / 2 else -1 / 2, ?_,
      fun i => if 0 ≤ x i then 2 * x i - 1 else 2 * x i + 1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      split_ifs <;> simp
    · intro i
      obtain ⟨h1, h2⟩ := hx' i
      dsimp only
      split_ifs with h <;> rw [abs_le] <;> constructor <;> linarith
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
  · rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left Finset.card_le_two m

/-- Lemma 5, upper bound. -/
lemma covNum_prod_cube_le (m : ℕ) (h : ∃ t, IsTranslateCover (1 / 2) K t) :
    covNum (1 / 2) (K ×ˢ cube m) ≤ 2 ^ m * covNum (1 / 2) K := by
  obtain ⟨t, ht, hc⟩ := cube_half_cover m
  rw [mul_comm]
  exact (covNum_prod_le h ⟨t, ht⟩).trans (Nat.mul_le_mul_left _ (covNum_le ht hc))

/-- Lemma 5, lower bound. -/
lemma le_covNum_prod_cube (m : ℕ) (hl : 0 < l) (hl1 : l < 1)
    (h : ∃ t, IsTranslateCover l (K ×ˢ cube m) t) :
    2 ^ m * covNum l K ≤ covNum l (K ×ˢ cube m) := by
  classical
  refine le_covNum h fun t ht => ?_
  rw [isTranslateCover_iff] at ht
  let v : (Fin m → Bool) → Fin m → ℝ := fun b i => if b i then 1 else -1
  have hv : ∀ b, v b ∈ cube m := by
    intro b i
    dsimp only [v]
    split_ifs <;> simp
  let u : (Fin m → Bool) → Finset (V × (Fin m → ℝ)) := fun b =>
    t.filter fun c => ∃ y ∈ cube m, c.2 + l • y = v b
  have hu : ∀ b, covNum l K ≤ (u b).card := by
    intro b
    refine covNum_le (t := (u b).image Prod.fst) ?_ Finset.card_image_le
    rw [isTranslateCover_iff]
    intro x hx
    obtain ⟨c, hc, y, hy, hxy⟩ := ht (x, v b) ⟨hx, hv b⟩
    refine ⟨c.1, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hc, y.2, hy.2, ?_⟩), y.1, hy.1, ?_⟩
    · exact congrArg Prod.snd hxy
    · exact congrArg Prod.fst hxy
  have hd : ((Finset.univ : Finset (Fin m → Bool)) : Set (Fin m → Bool)).PairwiseDisjoint u := by
    intro b _ b' _ hbb
    refine Finset.disjoint_left.2 fun c hc hc' => hbb ?_
    obtain ⟨-, y, hy, h1⟩ := Finset.mem_filter.1 hc
    obtain ⟨-, z, hz, h2⟩ := Finset.mem_filter.1 hc'
    funext i
    have h3 := congrFun h1 i
    have h4 := congrFun h2 i
    obtain ⟨y1, y2⟩ := abs_le.1 (hy i)
    obtain ⟨z1, z2⟩ := abs_le.1 (hz i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v] at h3 h4
    have p1 := mul_le_mul_of_nonneg_left y1 hl.le
    have p2 := mul_le_mul_of_nonneg_left y2 hl.le
    have p3 := mul_le_mul_of_nonneg_left z1 hl.le
    have p4 := mul_le_mul_of_nonneg_left z2 hl.le
    cases hb : b i <;> cases hb' : b' i <;> simp only [hb, hb'] at h3 h4 ⊢ <;>
      norm_num at h3 h4 <;> linarith
  calc 2 ^ m * covNum l K = ∑ _b : Fin m → Bool, covNum l K := by simp
    _ ≤ ∑ b, (u b).card := Finset.sum_le_sum fun b _ => hu b
    _ = (Finset.univ.biUnion u).card := (Finset.card_biUnion hd).symm
    _ ≤ t.card := Finset.card_le_card
      (Finset.biUnion_subset.2 fun b _ => Finset.filter_subset _ _)

/-- If every translate of `l • K` has measure at most `a`, then a covering family has at least
`μ K / a` members. -/
lemma measure_le_card [MeasurableSpace V] (μ : Measure V) {a : ENNReal}
    (h : ∀ c : V, μ (c +ᵥ l • K) ≤ a) (ht : IsTranslateCover l K t) : μ K ≤ t.card * a := by
  calc μ K ≤ μ (⋃ c ∈ t, c +ᵥ l • K) := measure_mono ht
    _ ≤ ∑ c ∈ t, μ (c +ᵥ l • K) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ t, a := Finset.sum_le_sum fun c _ => h c
    _ = t.card * a := by simp

end Basic

end CoveringIndexConvexBodies
