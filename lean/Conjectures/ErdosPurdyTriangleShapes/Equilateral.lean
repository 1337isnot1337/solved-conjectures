import Conjectures.ErdosPurdyTriangleShapes.Inner
import Conjectures.ErdosPurdyTriangleShapes.Squares
import Conjectures.ErdosPurdyIsoscelesTriangles.Build
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Exact counts on orthogonal circles

`rigidScore` and `regularScore` are the formulas `R` and `A`.  For equilateral targets they bound
the number of triangles on orthogonal circles of one radius, and both are attained for every vector
of circle sizes.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

/-- The formula `R` for the partition `u` of `n`. -/
def rigidScore {r : ℕ} (n : ℕ) (u : Fin r → ℕ) : ℕ :=
  (∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard 3, ∏ i ∈ T, u i) +
    ∑ i, orthogonalPairs (u i) * (n - u i)

/-- The formula `A` for the partition `u` of `n`. -/
def regularScore {r : ℕ} (n : ℕ) (u : Fin r → ℕ) : ℕ :=
  rigidScore n u + ∑ i, internalEquilaterals (u i)

/-- The ordered version of the third elementary symmetric sum. -/
def e3 {r : ℕ} (u : Fin r → ℕ) : ℕ :=
  ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then u i * (u j * u k) else 0

lemma e3_eq {r : ℕ} (u : Fin r → ℕ) :
    e3 u = 6 * ∑ T ∈ (Finset.univ : Finset (Fin r)).powersetCard 3, ∏ i ∈ T, u i := by
  set Q : Fin r → Fin r → Fin r → Prop := fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k with hQ
  have hs : IsSym Q := ⟨fun h => ⟨h.2.2, h.1.symm, h.2.1.symm⟩,
    fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => h.1⟩
  have h1 : e3 u = ∑ t ∈ (univ ×ˢ univ ×ˢ univ : Finset (Fin r × Fin r × Fin r)) with
      Q t.1 t.2.1 t.2.2, u t.1 * (u t.2.1 * u t.2.2) := by
    rw [sum_filter, sum_product]
    unfold e3
    exact sum_congr rfl fun i _ => by rw [sum_product]
  rw [h1, ← sum_fiberwise_of_maps_to (g := fun t : Fin r × Fin r × Fin r =>
    ({t.1, t.2.1, t.2.2} : Finset (Fin r))) (t := univ.powersetCard 3), mul_sum]
  · refine sum_congr rfl fun T hT => ?_
    have hT3 := (mem_powersetCard.1 hT).2
    have h2 : ∀ t ∈ {t ∈ {t ∈ (univ ×ˢ univ ×ˢ univ : Finset (Fin r × Fin r × Fin r)) |
        Q t.1 t.2.1 t.2.2} | ({t.1, t.2.1, t.2.2} : Finset (Fin r)) = T},
        u t.1 * (u t.2.1 * u t.2.2) = ∏ i ∈ T, u i := by
      intro t ht
      obtain ⟨ht', rfl⟩ := mem_filter.1 ht
      have hq : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := (mem_filter.1 ht').2
      obtain ⟨a, b, c⟩ := hq
      rw [prod_insert (by simp [a, b]), prod_insert (by simp [c]), prod_singleton]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
    congr 1
    have h3 : cnt Q T = 1 := by
      unfold cnt
      rw [← hT3, powersetCard_self, filter_singleton, ite_eq_left, card_singleton]
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hT3
      exact ⟨x, by simp, y, by simp, z, by simp, hxy, hxz, hyz⟩
    have h4 := ordCnt_eq hs T
    rw [h3, mul_one] at h4
    rw [← h4]
    unfold ordCnt
    refine congrArg card ?_
    ext ⟨i, j, k⟩
    simp only [mem_filter, mem_product, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨by simp, h⟩
    · rintro ⟨⟨hi, hj, hk⟩, h⟩
      refine ⟨h, eq_of_subset_of_card_le ?_ ?_⟩
      · intro a; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
      · rw [hT3, card_eq_three.2 ⟨i, j, k, h.1, h.2.1, h.2.2, rfl⟩]
  · rintro t ht
    have hq : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := (mem_filter.1 ht).2
    obtain ⟨a, b, c⟩ := hq
    exact mem_powersetCard.2 ⟨subset_univ _, card_eq_three.2 ⟨_, _, _, a, b, c, rfl⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r : ℕ}

/-- Circles with a common center in orthogonal planes. -/
structure Circles (P : Fin r → Submodule ℝ E) (φ : Fin r → ℂ →ₗᵢ[ℝ] E) (ρ : Fin r → ℝ) : Prop where
  frame : IsFrame P
  mem : ∀ i z, φ i z ∈ P i
  pos : ∀ i, 0 < ρ i

/-- The point set with angles `F i` on the `i`-th circle. -/
noncomputable def conf (φ : Fin r → ℂ →ₗᵢ[ℝ] E) (o : E) (ρ : Fin r → ℝ)
    (F : Fin r → Finset Real.Angle) : Finset E := univ.biUnion fun i => arc (φ i) o (ρ i) (F i)

variable {P : Fin r → Submodule ℝ E} {φ : Fin r → ℂ →ₗᵢ[ℝ] E} {ρ : Fin r → ℝ} {o : E}

namespace Circles

variable (h : Circles P φ ρ)
include h

lemma mem_arc {i : Fin r} {F : Finset Real.Angle} {x : E} (hx : x ∈ arc (φ i) o (ρ i) F) :
    x - o ∈ P i ∧ ‖x - o‖ = ρ i := by
  obtain ⟨θ, -, rfl⟩ := mem_image.1 hx
  exact ept_onCirc (h.mem i) o (h.pos i) θ

lemma disj (F : Fin r → Finset Real.Angle) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (arc (φ i) o (ρ i) (F i)) (arc (φ j) o (ρ j) (F j)) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  obtain ⟨a1, a2⟩ := h.mem_arc h1
  obtain ⟨b1, -⟩ := h.mem_arc h2
  have := frame_disj h.frame hij a1 b1
  rw [this, norm_zero] at a2
  exact (h.pos i).ne a2

lemma card_conf (F : Fin r → Finset Real.Angle) : #(conf φ o ρ F) = ∑ i, #(F i) := by
  unfold conf
  rw [card_biUnion fun i _ j _ hij => h.disj F hij]
  exact sum_congr rfl fun i _ => card_arc _ _ (h.pos i) _

/-- Count on orthogonal circles when every transversal triple qualifies. -/
lemma ordCnt_conf {Q : E → E → E → Prop} (hQ : IsSym Q) (F : Fin r → Finset Real.Angle)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b c,
      Q (ept (φ i) o (ρ i) a) (ept (φ j) o (ρ j) b) (ept (φ k) o (ρ k) c))
    (M : Fin r → Fin r → ℕ) (hM : ∀ i j, i ≠ j → tri Q (arc (φ i) o (ρ i) (F i))
      (arc (φ i) o (ρ i) (F i)) (arc (φ j) o (ρ j) (F j)) = M i j * #(F j))
    (I : Fin r → ℕ) (hI : ∀ i, tri Q (arc (φ i) o (ρ i) (F i)) (arc (φ i) o (ρ i) (F i))
      (arc (φ i) o (ρ i) (F i)) = I i) :
    ordCnt Q (conf φ o ρ F) = e3 (fun i => #(F i)) +
      3 * ∑ i, ∑ j, (if i ≠ j then M i j * #(F j) else 0) + ∑ i, I i := by
  rw [ordCnt_eq_tri, conf, tri_split hQ _ fun i j hij => h.disj F hij]
  congr 1
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · rw [ite_eq_left hc, ite_eq_left hc]
      unfold tri
      rw [filter_true_of_mem, card_product, card_product, card_arc _ _ (h.pos i),
        card_arc _ _ (h.pos j), card_arc _ _ (h.pos k)]
      rintro ⟨x, y, z⟩ hx
      simp only [mem_product] at hx
      obtain ⟨a, -, ha⟩ := mem_image.1 hx.1
      obtain ⟨b, -, hb⟩ := mem_image.1 hx.2.1
      obtain ⟨c, -, hc'⟩ := mem_image.1 hx.2.2
      dsimp only
      rw [← ha, ← hb, ← hc']
      exact ht i j k hc.1 hc.2.1 hc.2.2 a b c
    · rw [ite_eq_right hc, ite_eq_right hc]
  · congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · exact hM i j hij
    · rfl
  · exact sum_congr rfl fun i _ => hI i

end Circles

/-! ### The quarter turn and the third of a turn -/

/-- The quarter turn. -/
noncomputable def qt : Real.Angle := ((π / 2 : ℝ) : Real.Angle)

/-- The third of a turn. -/
noncomputable def tt : Real.Angle := ((2 * π / 3 : ℝ) : Real.Angle)

lemma two_qt : 2 • qt = (π : Real.Angle) := by
  unfold qt; exact Real.Angle.two_nsmul_coe_div_two π

lemma two_qt_ne : 2 • qt ≠ 0 := by rw [two_qt]; exact Real.Angle.pi_ne_zero

lemma four_qt : 4 • qt = 0 := by
  rw [show 4 = 2 * 2 by norm_num, mul_nsmul, two_qt, Real.Angle.two_nsmul_coe_pi]

lemma cos_qt : qt.cos = 0 := by unfold qt; rw [Real.Angle.cos_coe, Real.cos_pi_div_two]

lemma three_tt : 3 • tt = 0 := by
  unfold tt
  rw [← Real.Angle.natCast_mul_eq_nsmul]
  have : ((3 : ℕ) : ℝ) * (2 * π / 3) = 2 * π := by push_cast; ring
  rw [this, Real.Angle.coe_two_pi]

lemma cos_tt : tt.cos = -1 / 2 := by
  unfold tt
  rw [Real.Angle.cos_coe]
  have : 2 * π / 3 = π - π / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

lemma tt_ne : tt ≠ 0 := by
  intro h
  have := cos_tt
  rw [h, Real.Angle.cos_zero] at this
  norm_num at this

lemma two_tt_ne : 2 • tt ≠ 0 := by
  intro h
  have h3 := three_tt
  rw [show 3 = 2 + 1 by norm_num, add_nsmul, h, zero_add, one_nsmul] at h3
  exact tt_ne h3

/-- One radian has infinite order. -/
lemma radian_order (k : ℕ) (h : k • ((1 : ℝ) : Real.Angle) = 0) : k = 0 := by
  rw [← Real.Angle.natCast_mul_eq_nsmul, mul_one, Real.Angle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  by_contra hk
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hm
    exact hk (by exact_mod_cast hm.symm)
  refine irrational_pi ⟨(k : ℚ) / (2 * m), ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  push_cast
  rw [div_eq_iff (by positivity), ← hm, zsmul_eq_mul]
  ring

/-! ### Equilateral targets -/

/-- `Q` is the class of equilateral triangles whose squared side is `s`. -/
def EquiClass (Q : E → E → E → Prop) (s : ℝ) : Prop :=
  ∀ x y z, Q x y z ↔ dist x y ^ 2 = s ∧ dist y z ^ 2 = s ∧ dist z x ^ 2 = s

lemma Target.equiClass (τ : Target) (hL : τ.L = {1}) (h : τ.a = τ.b ∧ τ.b = τ.c) :
    EquiClass (τ.Q (E := E)) (τ.a ^ 2) := by
  have ha := τ.pos
  intro x y z
  have hmem : ∀ q, q ∈ τ.sides ↔ q = (τ.a, τ.a, τ.a) := by
    intro q; rw [τ.mem_sides, ← h.2, ← h.1]; tauto
  simp only [pow_left_inj₀ dist_nonneg ha.le two_ne_zero]
  constructor
  · rintro ⟨q, hq, t, ht, e1, e2, e3⟩
    rw [hL, Set.mem_singleton_iff] at ht
    rw [(hmem q).1 hq, ht] at e1 e2 e3
    simp only [one_mul] at e1 e2 e3
    exact ⟨e1, e2, e3⟩
  · rintro ⟨e1, e2, e3⟩
    refine ⟨(τ.a, τ.a, τ.a), (hmem _).2 rfl, 1, by rw [hL]; rfl, ?_, ?_, ?_⟩ <;>
      simp only [one_mul] <;> assumption

lemma sum_ne_eq (M : Fin r → ℕ) (u : Fin r → ℕ) {n : ℕ} (hn : ∑ i, u i = n) :
    ∑ i, ∑ j, (if i ≠ j then M i * u j else 0) = ∑ i, M i * (n - u i) := by
  refine sum_congr rfl fun i _ => ?_
  have h1 : ∑ j, (if i ≠ j then M i * u j else 0) = ∑ j ∈ univ.erase i, M i * u j := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp [eq_comm]
  rw [h1, ← mul_sum]
  congr 1
  have := add_sum_erase univ u (mem_univ i)
  omega

variable {ω : ℝ}

/-- Congruent equilateral triangles on circles of one radius. -/
theorem ordCnt_rigid (h : Circles P φ fun _ => ω) {Q : E → E → E → Prop} (hQs : IsSym Q)
    (hQ : EquiClass Q (2 * ω ^ 2)) (F : Fin r → Finset Real.Angle) {n : ℕ}
    (hn : ∑ i, #(F i) = n) :
    ordCnt Q (conf φ o (fun _ => ω) F) =
      e3 (fun i => #(F i)) + 6 * ∑ i, sh qt (F i) * (n - #(F i)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [ordCnt, conf, e3]
  have hω : 0 < ω := h.pos ⟨0, hr⟩
  have hω2 : 0 < ω ^ 2 := by positivity
  have hd : ∀ i j, i ≠ j → ∀ a b,
      dist (ept (φ i) o ω a) (ept (φ j) o ω b) ^ 2 = 2 * ω ^ 2 := by
    intro i j hij a b
    rw [dist_sq_ortho (frame_inner h.frame hij (ept_onCirc (h.mem i) o hω a).1
      (ept_onCirc (h.mem j) o hω b).1), (ept_onCirc (h.mem i) o hω a).2,
      (ept_onCirc (h.mem j) o hω b).2]; ring
  rw [h.ordCnt_conf hQs F (M := fun i _ => 2 * sh qt (F i)) (I := fun _ => 0)]
  · rw [sum_const_zero, add_zero, sum_ne_eq _ _ hn]
    simp only [mul_assoc]
    rw [← mul_sum, ← mul_assoc, show 3 * 2 = 6 by norm_num]
  · intro i j k hij hik hjk a b c
    exact (hQ _ _ _).2 ⟨hd i j hij a b, hd j k hjk b c, hd k i hik.symm c a⟩
  · intro i j hij
    rw [← pr_eq two_qt_ne]
    refine tri_mixed hω hω Q (F i) (F j) qt fun a b c => ?_
    rw [hQ, hd i j hij, hd j i hij.symm, dist_ept _ _ hω, cos_qt]
    constructor
    · rintro ⟨h1, -⟩
      have := mul_left_cancel₀ (show 2 * ω ^ 2 ≠ 0 by positivity) (h1.trans (mul_one _).symm)
      linarith
    · intro h1; exact ⟨by rw [h1]; ring, rfl, rfl⟩
  · intro i
    unfold arc
    rw [tri_image (ept_injective _ o hω) (ept_injective _ o hω) (ept_injective _ o hω),
      card_eq_zero, filter_eq_empty_iff]
    rintro ⟨a, b, c⟩ - hq
    rw [hQ, dist_ept _ _ hω, dist_ept _ _ hω, dist_ept _ _ hω] at hq
    have key : ∀ θ : Real.Angle, 2 * ω ^ 2 * (1 - θ.cos) = 2 * ω ^ 2 → θ.cos = 0 := by
      intro θ h1
      have := mul_left_cancel₀ (show 2 * ω ^ 2 ≠ 0 by positivity) (h1.trans (mul_one _).symm)
      linarith
    have h1 := key _ hq.1
    have h2 := key _ hq.2.1
    have h3 := key _ hq.2.2
    have h4 : c - a = -((a - b) + (b - c)) := by abel
    have s1 := (a - b).cos_sq_add_sin_sq
    have s2 := (b - c).cos_sq_add_sin_sq
    rw [h4, Real.Angle.cos_neg, Real.Angle.cos_add, h1, h2] at h3
    rw [h1] at s1
    rw [h2] at s2
    have : ((a - b).sin * (b - c).sin) ^ 2 = 1 := by nlinarith
    have h5 : (a - b).sin * (b - c).sin = 0 := by linarith
    rw [h5] at this; norm_num at this

/-- Similar equilateral triangles on circles of one radius. -/
theorem ordCnt_regular (h : Circles P φ fun _ => ω) {Q : E → E → E → Prop} (hQs : IsSym Q)
    (hQ : IsoClass Q 1) (F : Fin r → Finset Real.Angle) {n : ℕ} (hn : ∑ i, #(F i) = n) :
    ordCnt Q (conf φ o (fun _ => ω) F) =
      e3 (fun i => #(F i)) + 6 * ∑ i, sh qt (F i) * (n - #(F i)) + 2 * ∑ i, ctr tt (F i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [ordCnt, conf, e3]
  have hω : 0 < ω := h.pos ⟨0, hr⟩
  have hd : ∀ i j, i ≠ j → ∀ a b,
      dist (ept (φ i) o ω a) (ept (φ j) o ω b) ^ 2 = 2 * ω ^ 2 := by
    intro i j hij a b
    rw [dist_sq_ortho (frame_inner h.frame hij (ept_onCirc (h.mem i) o hω a).1
      (ept_onCirc (h.mem j) o hω b).1), (ept_onCirc (h.mem i) o hω a).2,
      (ept_onCirc (h.mem j) o hω b).2]; ring
  rw [h.ordCnt_conf hQs F (M := fun i _ => 2 * sh qt (F i)) (I := fun i => 2 * ctr tt (F i))]
  · rw [sum_ne_eq _ _ hn, ← mul_sum]
    simp only [mul_assoc]
    rw [← mul_sum, ← mul_assoc, show 3 * 2 = 6 by norm_num]
  · intro i j k hij hik hjk a b c
    refine (hQ _ _ _).2 ⟨fun he => ?_, Or.inl ⟨?_, ?_⟩⟩
    · have := hd i j hij a b
      rw [he, dist_self] at this
      have : 0 < ω ^ 2 := by positivity
      nlinarith
    · rw [hd j k hjk, hd k i hik.symm]
    · rw [hd i j hij, hd j k hjk, one_mul]
  · intro i j hij
    rw [← pr_eq two_qt_ne]
    refine tri_mixed hω hω Q (F i) (F j) qt fun a b c => ?_
    rw [hQ.mixed one_pos (h.frame.ortho i j hij) (h.mem i) (h.mem j) hω hω, cos_qt]
    have : 1 - 1 * (ω ^ 2 + ω ^ 2) / (2 * ω ^ 2) = 0 := by field_simp; ring
    rw [this]
  · intro i
    rw [tri_inner hQ one_pos (φ i) o hω (by rw [cos_tt]; norm_num) two_tt_ne, ite_eq_left three_tt]

end ErdosPurdyTriangleShapes
