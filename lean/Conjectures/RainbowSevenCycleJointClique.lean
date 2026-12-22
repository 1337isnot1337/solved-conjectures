import Conjectures.RainbowSevenCycleDefs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint-clique inequalities (`WALKS.md` §1, Plasma AI Theorem 2.1 & Lemma 2.2)

Self-contained, unconditional proofs of:
1. `weighted_hajnal_lemma` (Plasma AI Lemma 2.2): For any nonempty family `𝒞` of tight joint cliques
   (each of weight `m = max_{K joint clique} w(K)`), `w(⋂ 𝒞) + w(⋃ 𝒞) ≥ 2m`, hence `w(⋂ 𝒞) ≥ 2m - W`.
2. `normal_cone_representation`: Farkas / normal-cone representation for the joint-clique polytope
   via `ProperCone.hyperplane_separation'` and sequential compactness.
3. `joint_clique_edge_bound` (Plasma AI Theorem 2.1): If `w ≥ 0`, `m > 0`, `m ≤ W`, and every
   joint clique has weight `≤ m`, then `Q(w) ≤ (m² + (W - m)²) / 2`.
4. `exists_large_joint_clique`: Corollary when `Q > W² / 4`, giving a joint clique of weight
   at least `W / 2 + √(Q - W² / 4)`.
5. `anticomplete_defect_lemma` (`WALKS.md` §1 Lemma): For disjoint anticomplete `X, Y`,
   `Q(w) + (w(X) - u)_+ (w(Y) - u)_+ ≤ (m² + u²) / 2` where `u = W - m ≥ 0`.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical RealInnerProductSpace

section WeightedGraphDefs

variable {V : Type*} [Fintype V]

/-- Total vertex weight on a set `S : Finset V`. -/
def setWeight (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, w i

/-- Weighted degree of `i` in `G` under vertex weights `w`. -/
noncomputable def weightedDeg (G : SimpleGraph V) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ G.neighborFinset i, w j

/-- Total edge weight `Q(w) = ∑_{ij ∈ E(G)} w_i w_j = (1/2) ∑_i ∑_{j ~ i} w_i w_j`. -/
noncomputable def edgeWeight (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, w i * w j

lemma edgeWeight_eq_half_sum_mul_deg (G : SimpleGraph V) (w : V → ℝ) :
    edgeWeight G w = (1 / 2 : ℝ) * ∑ i : V, w i * weightedDeg G w i := by
  unfold edgeWeight weightedDeg
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]

/-- Symmetry of the bilinear edge form `∑_i ∑_{j ~ i} u_i v_j = ∑_i ∑_{j ~ i} v_i u_j`. -/
lemma edgeBilinear_symm (G : SimpleGraph V) (u v : V → ℝ) :
    ∑ i : V, ∑ j ∈ G.neighborFinset i, u i * v j =
    ∑ i : V, ∑ j ∈ G.neighborFinset i, v i * u j := by
  have h1 : ∀ f : V → V → ℝ,
      ∑ i : V, ∑ j ∈ G.neighborFinset i, f i j =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, f j i := by
    intro f
    have hfilt : ∀ (g : V → V → ℝ) (i : V), ∑ j ∈ G.neighborFinset i, g i j =
        ∑ j : V, if G.Adj i j then g i j else 0 := by
      intro g i
      rw [← Finset.sum_filter]
      congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [hfilt f, hfilt (fun i j => f j i)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    simp [SimpleGraph.adj_comm]
  calc
    ∑ i : V, ∑ j ∈ G.neighborFinset i, u i * v j
        = ∑ i : V, ∑ j ∈ G.neighborFinset i, u j * v i := h1 (fun i j => u i * v j)
    _ = ∑ i : V, ∑ j ∈ G.neighborFinset i, v i * u j := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring

/-- Exact quadratic expansion of `edgeWeight G (w + ε v)`. -/
lemma edgeWeight_add_smul (G : SimpleGraph V) (w v : V → ℝ) (ε : ℝ) :
    edgeWeight G (fun i => w i + ε * v i) =
      edgeWeight G w + ε * (∑ i : V, weightedDeg G w i * v i) + ε ^ 2 * edgeWeight G v := by
  have hsym := edgeBilinear_symm G w v
  have hexp :
      ∑ i : V, ∑ j ∈ G.neighborFinset i, (w i + ε * v i) * (w j + ε * v j) =
        (∑ i : V, ∑ j ∈ G.neighborFinset i, w i * w j) +
        ε * (∑ i : V, ∑ j ∈ G.neighborFinset i, w i * v j) +
        ε * (∑ i : V, ∑ j ∈ G.neighborFinset i, v i * w j) +
        ε ^ 2 * (∑ i : V, ∑ j ∈ G.neighborFinset i, v i * v j) := by
    have hpt : ∀ i j, (w i + ε * v i) * (w j + ε * v j) =
        w i * w j + ε * (w i * v j) + ε * (v i * w j) + ε ^ 2 * (v i * v j) := fun i j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdeg : ∑ i : V, ∑ j ∈ G.neighborFinset i, v i * w j = ∑ i : V, weightedDeg G w i * v i := by
    apply Finset.sum_congr rfl; intro i _
    rw [weightedDeg, ← Finset.mul_sum, mul_comm]
  unfold edgeWeight
  rw [hexp, hsym, hdeg]
  ring

/-- Looplessness bound: `2 * Q(w) ≤ W² - ∑ w_i²`. -/
lemma two_mul_edgeWeight_le (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    2 * edgeWeight G w ≤ (∑ i : V, w i) ^ 2 - ∑ i : V, (w i) ^ 2 := by
  unfold edgeWeight
  have hsq : (∑ i : V, w i) ^ 2 - ∑ i : V, (w i) ^ 2 =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, w i * w j := by
    rw [sq, Finset.sum_mul_sum]
    have hsplit : ∀ i : V, ∑ j : V, w i * w j =
        (w i) ^ 2 + ∑ j ∈ Finset.univ.erase i, w i * w j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    simp_rw [hsplit, Finset.sum_add_distrib]
    ring
  have hle : ∑ i : V, ∑ j ∈ G.neighborFinset i, w i * w j ≤
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, w i * w j := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      exact Finset.mem_erase.mpr ⟨hj.ne.symm, Finset.mem_univ _⟩
    · intro j _ _; exact mul_nonneg (hw i) (hw j)
  linarith

/-- Stronger looplessness bound when `X, Y` are disjoint and anticomplete:
`2 * Q(w) ≤ W² - ∑ w_i² - 2 w(X) w(Y)`. -/
lemma two_mul_edgeWeight_le_anticomplete (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {X Y : Finset V} (hXY : Disjoint X Y)
    (hanti : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    2 * edgeWeight G w ≤
      (∑ i : V, w i) ^ 2 - ∑ i : V, (w i) ^ 2 - 2 * setWeight w X * setWeight w Y := by
  unfold edgeWeight setWeight
  have hsq : (∑ i : V, w i) ^ 2 - ∑ i : V, (w i) ^ 2 =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, w i * w j := by
    rw [sq, Finset.sum_mul_sum]
    have hsplit : ∀ i : V, ∑ j : V, w i * w j =
        (w i) ^ 2 + ∑ j ∈ Finset.univ.erase i, w i * w j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    simp_rw [hsplit, Finset.sum_add_distrib]
    ring
  have hrow : ∀ i : V,
      ∑ j ∈ G.neighborFinset i, w i * w j +
      (if i ∈ X then ∑ j ∈ Y, w i * w j else 0) +
      (if i ∈ Y then ∑ j ∈ X, w i * w j else 0) ≤
      ∑ j ∈ Finset.univ.erase i, w i * w j := by
    intro i
    by_cases hiX : i ∈ X
    · have hiY : i ∉ Y := Finset.disjoint_left.mp hXY hiX
      rw [ite_eq_left hiX, ite_eq_right hiY, add_zero]
      have hdisj : Disjoint (G.neighborFinset i) Y := by
        rw [Finset.disjoint_left]; intro j hjG hjY
        exact hanti i hiX j hjY ((G.mem_neighborFinset i j).mp hjG)
      rw [← Finset.sum_union hdisj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rw [Finset.mem_union] at hj
        rcases hj with hjG | hjY
        · exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset i j).mp hjG).ne.symm, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨fun h => hiY (h ▸ hjY), Finset.mem_univ _⟩
      · intro j _ _; exact mul_nonneg (hw i) (hw j)
    · by_cases hiY : i ∈ Y
      · rw [ite_eq_right hiX, ite_eq_left hiY, add_zero]
        have hdisj : Disjoint (G.neighborFinset i) X := by
          rw [Finset.disjoint_left]; intro j hjG hjX
          exact hanti j hjX i hiY ((G.mem_neighborFinset i j).mp hjG).symm
        rw [← Finset.sum_union hdisj]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [Finset.mem_union] at hj
          rcases hj with hjG | hjX
          · exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset i j).mp hjG).ne.symm, Finset.mem_univ _⟩
          · exact Finset.mem_erase.mpr ⟨fun h => hiX (h ▸ hjX), Finset.mem_univ _⟩
        · intro j _ _; exact mul_nonneg (hw i) (hw j)
      · rw [ite_eq_right hiX, ite_eq_right hiY, add_zero, add_zero]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset i j).mp hj).ne.symm, Finset.mem_univ _⟩
        · intro j _ _; exact mul_nonneg (hw i) (hw j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  simp only [Finset.sum_add_distrib] at hsum
  have hXY1 : ∑ i : V, (if i ∈ X then ∑ j ∈ Y, w i * w j else 0) =
      (∑ i ∈ X, w i) * (∑ j ∈ Y, w j) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul_sum]
  have hXY2 : ∑ i : V, (if i ∈ Y then ∑ j ∈ X, w i * w j else 0) =
      (∑ i ∈ X, w i) * (∑ j ∈ Y, w j) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul_sum,
      mul_comm]
  rw [hXY1, hXY2] at hsum
  linarith

end WeightedGraphDefs

/-! ## 1. Weighted Hajnal Lemma (Plasma AI Lemma 2.2) -/

section WeightedHajnal

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- **Weighted Hajnal Lemma (Plasma AI Lemma 2.2)**:
If every joint clique of `G` has weight at most `m` under `w`, then for any nonempty finite
family `𝒞` of tight joint cliques (each of weight `m`),
`w(⋂ 𝒞) + w(⋃ 𝒞) ≥ 2m`, and hence `w(⋂ 𝒞) ≥ 2m - w(V)`. -/
theorem weighted_hajnal_lemma (G : SimpleGraph V) (w : V → ℝ) (m : ℝ)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m)
    (𝒞 : Finset (Finset V)) (hne : 𝒞.Nonempty)
    (htight : ∀ K ∈ 𝒞, IsJointClique G K ∧ setWeight w K = m) :
    2 * m ≤ setWeight w (𝒞.inf' hne id) + setWeight w (𝒞.biUnion id) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton C =>
      have hC := htight C (Finset.mem_singleton_self C)
      have hbi : ({C} : Finset (Finset V)).biUnion id = C := by ext z; simp
      rw [Finset.inf'_singleton, hbi]
      dsimp only [id_eq]
      linarith [hC.2]
  | cons C 𝒞' hnotmem hne' ih =>
      have htight' : ∀ K ∈ 𝒞', IsJointClique G K ∧ setWeight w K = m :=
        fun K hK => htight K (Finset.mem_cons_of_mem hK)
      have hC := htight C (Finset.mem_cons_self C 𝒞')
      have hIH := ih htight'
      let I : Finset V := 𝒞'.inf' hne' id
      let U : Finset V := 𝒞'.biUnion id
      let K' : Finset V := I ∪ (C ∩ U)
      have hK'_jc : IsJointClique G K' := by
        intro x hx y hy
        simp only [K', Finset.mem_union, Finset.mem_inter] at hx hy
        have hI_mem : ∀ z ∈ I, ∀ K ∈ 𝒞', z ∈ K := fun z hz K hK => Finset.inf'_le (f := id) hK hz
        rcases hx with hxI | ⟨hxC, hxU⟩ <;> rcases hy with hyI | ⟨hyC, hyU⟩
        · obtain ⟨K₀, hK₀⟩ := hne'
          exact (htight' K₀ hK₀).1 x (hI_mem x hxI K₀ hK₀) y (hI_mem y hyI K₀ hK₀)
        · obtain ⟨K₁, hK₁, hyK₁⟩ := Finset.mem_biUnion.mp hyU
          exact (htight' K₁ hK₁).1 x (hI_mem x hxI K₁ hK₁) y hyK₁
        · obtain ⟨K₁, hK₁, hxK₁⟩ := Finset.mem_biUnion.mp hxU
          exact (htight' K₁ hK₁).1 x hxK₁ y (hI_mem y hyI K₁ hK₁)
        · exact hC.1 x hxC y hyC
      have hK'_le : setWeight w K' ≤ m := hcap K' hK'_jc
      have hI_sub_U : I ⊆ U := by
        intro z hz
        obtain ⟨K₀, hK₀⟩ := hne'
        exact Finset.mem_biUnion.mpr ⟨K₀, hK₀, Finset.inf'_le (f := id) hK₀ hz⟩
      have hinter_eq : I ∩ (C ∩ U) = C ∩ I := by
        ext z; simp only [Finset.mem_inter]
        exact ⟨fun ⟨hI, hC, _⟩ => ⟨hC, hI⟩, fun ⟨hC, hI⟩ => ⟨hI, hC, hI_sub_U hI⟩⟩
      have hsum1 : setWeight w K' + setWeight w (C ∩ I) =
          setWeight w I + setWeight w (C ∩ U) := by
        unfold setWeight; rw [← hinter_eq]; exact Finset.sum_union_inter
      have hsum2 : setWeight w (C ∪ U) + setWeight w (C ∩ U) =
          setWeight w C + setWeight w U := by
        unfold setWeight; exact Finset.sum_union_inter
      have hinf_eq : (𝒞'.cons C hnotmem).inf' (Finset.cons_nonempty hnotmem) id = C ∩ I := by
        apply le_antisymm
        · exact le_inf (Finset.inf'_le (f := id) (Finset.mem_cons_self C 𝒞'))
            (Finset.le_inf' hne' _ fun K hK => Finset.inf'_le (f := id) (Finset.mem_cons_of_mem hK))
        · refine Finset.le_inf' (Finset.cons_nonempty hnotmem) _ fun K hK => ?_
          rcases Finset.mem_cons.mp hK with rfl | hK'
          · exact Finset.inter_subset_left
          · exact Finset.inter_subset_right.trans (Finset.inf'_le (f := id) hK')
      have hbi_eq : (𝒞'.cons C hnotmem).biUnion id = C ∪ U := by
        rw [Finset.cons_eq_insert, Finset.biUnion_insert]; rfl
      rw [hinf_eq, hbi_eq]
      linarith [hC.2]

lemma weighted_hajnal_inter_ge (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (m : ℝ)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m)
    (𝒞 : Finset (Finset V)) (hne : 𝒞.Nonempty)
    (htight : ∀ K ∈ 𝒞, IsJointClique G K ∧ setWeight w K = m) :
    2 * m - ∑ i : V, w i ≤ setWeight w (𝒞.inf' hne id) := by
  have h1 := weighted_hajnal_lemma G w m hcap 𝒞 hne htight
  have h2 : setWeight w (𝒞.biUnion id) ≤ ∑ i : V, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)
  linarith

end WeightedHajnal

/-! ## 2. Normal-cone / Farkas representation for the joint-clique polytope -/

section NormalCone

variable {V : Type*} [Fintype V]

/-- **Normal-cone / Farkas lemma** for our constraint system. -/
theorem normal_cone_representation {w : V → ℝ} (_hw : ∀ i, 0 ≤ w i)
    {m : ℝ} (hm : 0 < m)
    (𝒯 : Finset (Finset V)) (h𝒯 : ∀ K ∈ 𝒯, setWeight w K = m)
    (g : V → ℝ)
    (hopt : ∀ v : V → ℝ, (∀ i, w i = 0 → 0 ≤ v i) →
      (∀ K ∈ 𝒯, ∑ i ∈ K, v i ≤ 0) → ∑ i : V, g i * v i ≤ 0) :
    ∃ (α : Finset V → ℝ) (β : V → ℝ),
      (∀ K ∈ 𝒯, 0 ≤ α K) ∧
      (∀ i, 0 ≤ β i) ∧
      (∀ i, w i ≠ 0 → β i = 0) ∧
      ∀ i, g i = (∑ K ∈ 𝒯, if i ∈ K then α K else 0) - β i := by
  let E := EuclideanSpace ℝ V
  let S : Set E := {x : E | ∃ (α : Finset V → ℝ) (β : V → ℝ),
    (∀ K ∈ 𝒯, 0 ≤ α K) ∧ (∀ i, 0 ≤ β i) ∧ (∀ i, w i ≠ 0 → β i = 0) ∧
    ∀ i, x.ofLp i = (∑ K ∈ 𝒯, if i ∈ K then α K else 0) - β i}
  have hzero : (0 : E) ∈ S :=
    ⟨0, 0, fun _ _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩
  have hadd : ∀ {x y : E}, x ∈ S → y ∈ S → x + y ∈ S := by
    rintro x y ⟨α₁, β₁, hα₁, hβ₁, hβ₁0, hx⟩ ⟨α₂, β₂, hα₂, hβ₂, hβ₂0, hy⟩
    refine ⟨fun K => α₁ K + α₂ K, fun i => β₁ i + β₂ i,
      fun K hK => add_nonneg (hα₁ K hK) (hα₂ K hK),
      fun i => add_nonneg (hβ₁ i) (hβ₂ i),
      fun i hi => by simp [hβ₁0 i hi, hβ₂0 i hi],
      fun i => ?_⟩
    show x.ofLp i + y.ofLp i = _
    rw [hx i, hy i]
    have hsplit : ∑ K ∈ 𝒯, (if i ∈ K then α₁ K + α₂ K else 0) =
        (∑ K ∈ 𝒯, if i ∈ K then α₁ K else 0) + (∑ K ∈ 𝒯, if i ∈ K then α₂ K else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro K _; split_ifs <;> ring
    rw [hsplit]; ring
  have hsmul : ∀ (c : NNReal) {x : E}, x ∈ S → c • x ∈ S := by
    rintro c x ⟨α, β, hα, hβ, hβ0, hx⟩
    refine ⟨fun K => (c : ℝ) * α K, fun i => (c : ℝ) * β i,
      fun K hK => mul_nonneg c.coe_nonneg (hα K hK),
      fun i => mul_nonneg c.coe_nonneg (hβ i),
      fun i hi => by simp [hβ0 i hi],
      fun i => ?_⟩
    show (c : ℝ) * x.ofLp i = _
    rw [hx i]
    have hmul : ∑ K ∈ 𝒯, (if i ∈ K then (c : ℝ) * α K else 0) =
        (c : ℝ) * ∑ K ∈ 𝒯, (if i ∈ K then α K else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro K _; split_ifs <;> ring
    rw [hmul]; ring
  have hclosed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro xn x hxn hlim
    choose αn βn hαn hβn hβn0 hxneq using hxn
    have hpair : ∀ n, ∑ i : V, (xn n).ofLp i * w i = m * ∑ K ∈ 𝒯, αn n K := by
      intro n
      have h1 : ∀ i : V, (xn n).ofLp i * w i =
          (∑ K ∈ 𝒯, if i ∈ K then αn n K * w i else 0) := by
        intro i
        rw [hxneq n i]
        have hbw : βn n i * w i = 0 := by
          by_cases hwi : w i = 0
          · simp [hwi]
          · simp [hβn0 n i hwi]
        rw [sub_mul, hbw, sub_zero, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro K _; split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ K ∈ 𝒯, ∑ i : V, (if i ∈ K then αn n K * w i else 0) = m * αn n K := by
        intro K hK
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
        have hKw : ∑ i ∈ K, w i = m := h𝒯 K hK
        rw [hKw, mul_comm]
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    have hcoord_tendsto : ∀ i : V, Filter.Tendsto (fun n => (xn n).ofLp i) Filter.atTop (nhds (x.ofLp i)) :=
      fun i => (EuclideanSpace.proj i).continuous.tendsto x |>.comp hlim
    have hpair_tendsto : Filter.Tendsto (fun n => ∑ i : V, (xn n).ofLp i * w i)
        Filter.atTop (nhds (∑ i : V, x.ofLp i * w i)) :=
      tendsto_finsetSum Finset.univ fun i _ => (hcoord_tendsto i).mul_const (w i)
    obtain ⟨M₁, hM₁_nn, hM₁⟩ : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ n, ∀ K ∈ 𝒯, αn n K ≤ M₁ := by
      obtain ⟨B, hB⟩ := hpair_tendsto.isBoundedUnder_le
      rw [Filter.eventually_map, Filter.eventually_atTop] at hB
      obtain ⟨N₀, hN₀⟩ := hB
      let M0 : ℝ := max (max B 0) ((Finset.range (N₀ + 1)).sup' ⟨0, by simp⟩
        (fun n => ∑ i : V, (xn n).ofLp i * w i))
      refine ⟨max (M0 / m) 0, le_max_right _ _, fun n K hK => ?_⟩
      have hle_M0 : ∑ i : V, (xn n).ofLp i * w i ≤ M0 := by
        by_cases hn : N₀ ≤ n
        · exact le_trans (hN₀ n hn) (le_trans (le_max_left _ _) (le_max_left _ _))
        · exact le_trans (Finset.le_sup' (f := fun k => ∑ i : V, (xn k).ofLp i * w i)
            (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
      have hK_le_sum : αn n K ≤ ∑ K' ∈ 𝒯, αn n K' :=
        Finset.single_le_sum (fun K' hK' => hαn n K' hK') hK
      have hm_le : m * αn n K ≤ M0 := by
        calc
          m * αn n K ≤ m * ∑ K' ∈ 𝒯, αn n K' := mul_le_mul_of_nonneg_left hK_le_sum (le_of_lt hm)
          _ = ∑ i : V, (xn n).ofLp i * w i := (hpair n).symm
          _ ≤ M0 := hle_M0
      exact le_trans ((le_div_iff₀ hm).mpr (by linarith)) (le_max_left _ _)
    obtain ⟨M₂, hM₂_nn, hM₂⟩ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ n, ∀ i : V, βn n i ≤ M₂ := by
      have hlow : ∀ i : V, ∃ C : ℝ, ∀ n, -C ≤ (xn n).ofLp i := by
        intro i
        obtain ⟨B, hB⟩ := (hcoord_tendsto i).isBoundedUnder_ge
        rw [Filter.eventually_map, Filter.eventually_atTop] at hB
        obtain ⟨N₀, hN₀⟩ := hB
        let L : ℝ := min B ((Finset.range (N₀ + 1)).inf' ⟨0, by simp⟩ (fun n => (xn n).ofLp i))
        refine ⟨-L, fun n => ?_⟩
        rw [neg_neg]
        by_cases hn : N₀ ≤ n
        · exact le_trans (min_le_left _ _) (hN₀ n hn)
        · exact le_trans (min_le_right _ _)
            (Finset.inf'_le (f := fun k => (xn k).ofLp i) (Finset.mem_range.mpr (by omega)))
      choose Ci hCi using hlow
      let Cmax : ℝ := ∑ i : V, |Ci i|
      refine ⟨(𝒯.card : ℝ) * M₁ + Cmax, by positivity, fun n i => ?_⟩
      have hβeq : βn n i = (∑ K ∈ 𝒯, if i ∈ K then αn n K else 0) - (xn n).ofLp i := by
        linarith [hxneq n i]
      have hsum_le : (∑ K ∈ 𝒯, if i ∈ K then αn n K else 0) ≤ (𝒯.card : ℝ) * M₁ := by
        calc
          (∑ K ∈ 𝒯, if i ∈ K then αn n K else 0)
              ≤ ∑ K ∈ 𝒯, M₁ := Finset.sum_le_sum fun K hK => by
                split_ifs
                · exact hM₁ n K hK
                · exact hM₁_nn
          _ = (𝒯.card : ℝ) * M₁ := by simp
      have hneg : -(xn n).ofLp i ≤ Cmax := by
        have h1 : -(xn n).ofLp i ≤ Ci i := by linarith [hCi i n]
        have h2 : Ci i ≤ |Ci i| := le_abs_self _
        have h3 : |Ci i| ≤ Cmax :=
          Finset.single_le_sum (fun j _ => abs_nonneg (Ci j)) (Finset.mem_univ i)
        linarith
      linarith
    let Kbox : Set (({K // K ∈ 𝒯} → ℝ) × (V → ℝ)) :=
      Set.pi Set.univ (fun _ => Set.Icc 0 M₁) ×ˢ Set.pi Set.univ (fun _ => Set.Icc 0 M₂)
    have hKcomp : IsCompact Kbox :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    let seq : ℕ → ({K // K ∈ 𝒯} → ℝ) × (V → ℝ) := fun n => (fun K => αn n K.1, βn n)
    have hseq_mem : ∀ n, seq n ∈ Kbox := fun n =>
      ⟨fun K _ => ⟨hαn n K.1 K.2, hM₁ n K.1 K.2⟩, fun i _ => ⟨hβn n i, hM₂ n i⟩⟩
    obtain ⟨⟨α', β'⟩, hmem, φ, hφ_mono, hφ_lim⟩ := hKcomp.tendsto_subseq hseq_mem
    let α : Finset V → ℝ := fun K => if h : K ∈ 𝒯 then α' ⟨K, h⟩ else 0
    refine ⟨α, β', ?_, ?_, ?_, ?_⟩
    · intro K hK
      simpa [α, dite_eq_left hK] using (hmem.1 ⟨K, hK⟩ trivial).1
    · intro i
      exact (hmem.2 i trivial).1
    · intro i hi
      have hβ_lim : Filter.Tendsto (fun n => βn (φ n) i) Filter.atTop (nhds (β' i)) :=
        ((continuous_apply i).comp continuous_snd).tendsto _ |>.comp hφ_lim
      have hzero_seq : (fun n => βn (φ n) i) = fun _ => 0 := funext fun n => hβn0 (φ n) i hi
      rw [hzero_seq] at hβ_lim
      exact tendsto_nhds_unique hβ_lim tendsto_const_nhds
    · intro i
      have hlhs : Filter.Tendsto (fun n => (xn (φ n)).ofLp i) Filter.atTop (nhds (x.ofLp i)) :=
        (hcoord_tendsto i).comp hφ_mono.tendsto_atTop
      have hrhs : Filter.Tendsto
          (fun n => (∑ K ∈ 𝒯, if i ∈ K then αn (φ n) K else 0) - βn (φ n) i)
          Filter.atTop
          (nhds ((∑ K ∈ 𝒯, if i ∈ K then α K else 0) - β' i)) := by
        refine Filter.Tendsto.sub ?_ ?_
        · apply tendsto_finsetSum 𝒯; intro K hK
          by_cases hiK : i ∈ K
          · simp only [ite_eq_left hiK, α, dite_eq_left hK]
            exact ((continuous_apply ⟨K, hK⟩).comp continuous_fst).tendsto _ |>.comp hφ_lim
          · simp only [ite_eq_right hiK]; exact tendsto_const_nhds
        · exact ((continuous_apply i).comp continuous_snd).tendsto _ |>.comp hφ_lim
      have heq_seq : (fun n => (xn (φ n)).ofLp i) =
          fun n => (∑ K ∈ 𝒯, if i ∈ K then αn (φ n) K else 0) - βn (φ n) i :=
        funext fun n => hxneq (φ n) i
      rw [heq_seq] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
  let C : ProperCone ℝ E := {
    carrier := S
    zero_mem' := hzero
    add_mem' := hadd
    smul_mem' := fun c _ hx => hsmul c hx
    isClosed' := hclosed
  }
  let gE : E := WithLp.toLp 2 g
  have hg_mem : gE ∈ C := by
    by_contra hnot
    obtain ⟨y, hyC, hyg⟩ := C.hyperplane_separation' hnot
    let v : V → ℝ := fun i => -(y.ofLp i)
    have hv_zero : ∀ i, w i = 0 → 0 ≤ v i := by
      intro i hwi
      let x : E := WithLp.toLp 2 (fun j => if j = i then (-1 : ℝ) else 0)
      have hxC : x ∈ C := by
        refine ⟨0, fun j => if j = i then (1 : ℝ) else 0,
          fun _ _ => le_rfl,
          fun j => by dsimp only; split_ifs <;> norm_num,
          fun j hj => by dsimp only; split_ifs with hji; subst hji; exact absurd hwi hj; rfl,
          fun j => by simp only [x, Pi.zero_apply, ite_self, Finset.sum_const_zero, zero_sub]; split_ifs <;> norm_num⟩
      have hxy := hyC x hxC
      have hinner : ⟪x, y⟫ = -(y.ofLp i) := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, x]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      dsimp only [v]
      linarith
    have hv_clique : ∀ K ∈ 𝒯, ∑ i ∈ K, v i ≤ 0 := by
      intro K hK
      let x : E := WithLp.toLp 2 (fun j => if j ∈ K then (1 : ℝ) else 0)
      have hxC : x ∈ C := by
        refine ⟨fun K' => if K' = K then (1 : ℝ) else 0, 0,
          fun K' _ => by dsimp only; split_ifs <;> norm_num,
          fun _ => le_rfl, fun _ _ => rfl, fun j => ?_⟩
        simp only [x, Pi.zero_apply, sub_zero]
        rw [Finset.sum_eq_single K]
        · split_ifs <;> simp_all
        · intro K' _ hne; split_ifs <;> simp_all
        · intro hnotK; exact absurd hK hnotK
      have hxy := hyC x hxC
      have hinner : ⟪x, y⟫ = ∑ i ∈ K, y.ofLp i := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, x]
        have : ∀ j : V, y.ofLp j * (if j ∈ K then (1 : ℝ) else 0) = if j ∈ K then y.ofLp j else 0 := by
          intro j; split_ifs <;> ring
        simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hvsum : ∑ i ∈ K, v i = -(∑ i ∈ K, y.ofLp i) := by
        simp [v, Finset.sum_neg_distrib]
      linarith
    have hle := hopt v hv_zero hv_clique
    have hinner_g : ⟪gE, y⟫ = -(∑ i : V, g i * v i) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, gE, v]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    linarith
  rcases hg_mem with ⟨α, β, hα, hβ, hβ0, hg⟩
  exact ⟨α, β, hα, hβ, hβ0, hg⟩

end NormalCone

/-! ## 3. Shared polytope helpers + Plasma AI Theorem 2.1 + Anticomplete Defect Lemma (`WALKS.md` §1) -/

section MainInequalities

variable {V : Type*} [Fintype V]

/-- The bounded feasible polytope `P(G, m, B)` for vertex weights. -/
private def feasiblePolytope (G : SimpleGraph V) (m B : ℝ) : Set (V → ℝ) :=
  {x : V → ℝ |
    (∀ i, 0 ≤ x i) ∧ m ≤ ∑ i : V, x i ∧ ∑ i : V, x i ≤ B ∧
    ∀ K : Finset V, IsJointClique G K → setWeight x K ≤ m}

private lemma feasiblePolytope_isCompact (G : SimpleGraph V) (m B : ℝ) :
    IsCompact (feasiblePolytope G m B) := by
  have h1 : IsClosed {x : V → ℝ | ∀ i, 0 ≤ x i} := by
    have : {x : V → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : V, {x : V → ℝ | 0 ≤ x i} := by ext x; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : V → ℝ | m ≤ ∑ i : V, x i} :=
    isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)
  have h3 : IsClosed {x : V → ℝ | ∑ i : V, x i ≤ B} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have h4 : IsClosed {x : V → ℝ | ∀ K : Finset V, IsJointClique G K → setWeight x K ≤ m} := by
    have : {x : V → ℝ | ∀ K : Finset V, IsJointClique G K → setWeight x K ≤ m} =
        ⋂ K : Finset V, ⋂ _ : IsJointClique G K, {x : V → ℝ | setWeight x K ≤ m} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun K => isClosed_iInter fun _ =>
      isClosed_le (continuous_finsetSum K fun i _ => continuous_apply i) continuous_const
  have hP_closed : IsClosed (feasiblePolytope G m B) := by
    have heq : feasiblePolytope G m B =
        {x | ∀ i, 0 ≤ x i} ∩ ({x | m ≤ ∑ i, x i} ∩ ({x | ∑ i, x i ≤ B} ∩
          {x | ∀ K, IsJointClique G K → setWeight x K ≤ m})) := by
      ext x; simp [feasiblePolytope]
    rw [heq]
    exact h1.inter (h2.inter (h3.inter h4))
  have hP_sub : feasiblePolytope G m B ⊆ Set.pi Set.univ (fun _ => Set.Icc 0 B) := by
    intro x hx i _
    exact ⟨hx.1 i, le_trans (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)) hx.2.2.1⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hP_closed hP_sub

/-- Given `x ∈ feasiblePolytope G m B` with `m < ∑ x < B`, any direction `v` feasible
for the tight constraints admits `ε₀ > 0` with `x + ε v ∈ feasiblePolytope G m B` for `ε ∈ (0, ε₀]`. -/
private lemma exists_step_in_polytope (G : SimpleGraph V) {m B : ℝ}
    {x : V → ℝ} (hxP : x ∈ feasiblePolytope G m B)
    (hmW : m < ∑ i : V, x i) (hWB : ∑ i : V, x i < B)
    {v : V → ℝ}
    (hv0 : ∀ i, x i = 0 → 0 ≤ v i)
    (hvK : ∀ K : Finset V, IsJointClique G K → setWeight x K = m → ∑ i ∈ K, v i ≤ 0) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → (fun i => x i + ε * v i) ∈ feasiblePolytope G m B := by
  let W := ∑ i : V, x i
  let dW := ∑ i : V, v i
  let c1 : ℝ := (W - m) / (|dW| + 1)
  let c2 : ℝ := (B - W) / (|dW| + 1)
  have hc1 : 0 < c1 := div_pos (by linarith) (by positivity)
  have hc2 : 0 < c2 := div_pos (by linarith) (by positivity)
  have hpos_x : ∃ δ₁ > 0, ∀ i : V, ∀ ε : ℝ, 0 < ε → ε ≤ δ₁ → 0 ≤ x i + ε * v i := by
    let Spos : Finset V := Finset.univ.filter (fun i => 0 < x i)
    by_cases hS : Spos.Nonempty
    · let δ := Spos.inf' hS (fun i => x i / (|v i| + 1))
      have hδ : 0 < δ := by
        rw [Finset.lt_inf'_iff]; intro i hi
        exact div_pos (Finset.mem_filter.mp hi).2 (by positivity)
      refine ⟨δ, hδ, fun i ε hε hεle => ?_⟩
      by_cases hxi : x i = 0
      · rw [hxi, zero_add]; exact mul_nonneg (le_of_lt hε) (hv0 i hxi)
      · have hxi_pos : 0 < x i := lt_of_le_of_ne (hxP.1 i) (Ne.symm hxi)
        have hiS : i ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi_pos⟩
        have h1 : ε * (|v i| + 1) ≤ x i :=
          (le_div_iff₀ (by positivity)).mp (le_trans hεle (Finset.inf'_le _ hiS))
        have h2 : -(ε * |v i|) ≤ ε * v i := by have := neg_abs_le (v i); nlinarith
        nlinarith
    · refine ⟨1, zero_lt_one, fun i ε hε _ => ?_⟩
      have hxi : x i = 0 := by
        by_contra hne
        exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hxP.1 i) (Ne.symm hne)⟩⟩
      rw [hxi, zero_add]; exact mul_nonneg (le_of_lt hε) (hv0 i hxi)
  have hpos_K : ∃ δ₂ > 0, ∀ K : Finset V, IsJointClique G K →
      ∀ ε : ℝ, 0 < ε → ε ≤ δ₂ → setWeight (fun i => x i + ε * v i) K ≤ m := by
    let SlackK : Finset (Finset V) :=
      Finset.univ.filter (fun K : Finset V => IsJointClique G K ∧ setWeight x K < m)
    by_cases hSK : SlackK.Nonempty
    · let δ := SlackK.inf' hSK (fun K => (m - setWeight x K) / (|∑ i ∈ K, v i| + 1))
      have hδ : 0 < δ := by
        rw [Finset.lt_inf'_iff]; intro K hK
        exact div_pos (by linarith [(Finset.mem_filter.mp hK).2.2]) (by positivity)
      refine ⟨δ, hδ, fun K hKjc ε hε hεle => ?_⟩
      have hlin : setWeight (fun i => x i + ε * v i) K = setWeight x K + ε * ∑ i ∈ K, v i := by
        unfold setWeight; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin]
      rcases eq_or_lt_of_le (hxP.2.2.2 K hKjc) with heq | hlt
      · have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε) (hvK K hKjc heq); linarith
      · have hKS : K ∈ SlackK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKjc, hlt⟩
        have h1 : ε * (|∑ i ∈ K, v i| + 1) ≤ m - setWeight x K :=
          (le_div_iff₀ (by positivity)).mp (le_trans hεle (Finset.inf'_le _ hKS))
        have h2 : ε * ∑ i ∈ K, v i ≤ ε * |∑ i ∈ K, v i| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
        nlinarith
    · refine ⟨1, zero_lt_one, fun K hKjc ε hε _ => ?_⟩
      have heq : setWeight x K = m := by
        rcases eq_or_lt_of_le (hxP.2.2.2 K hKjc) with h | hlt
        · exact h
        · exact absurd ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKjc, hlt⟩⟩ hSK
      have hlin : setWeight (fun i => x i + ε * v i) K = setWeight x K + ε * ∑ i ∈ K, v i := by
        unfold setWeight; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, heq]
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε) (hvK K hKjc heq); linarith
  obtain ⟨δ₁, hδ₁, h1⟩ := hpos_x
  obtain ⟨δ₂, hδ₂, h2⟩ := hpos_K
  refine ⟨min (min c1 c2) (min δ₁ δ₂), by positivity, fun ε hε hεle => ?_⟩
  have hεc1 : ε ≤ c1 := le_trans hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hεc2 : ε ≤ c2 := le_trans hεle (le_trans (min_le_left _ _) (min_le_right _ _))
  have hεδ1 : ε ≤ δ₁ := le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεδ2 : ε ≤ δ₂ := le_trans hεle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hsum_v : ∑ i : V, (x i + ε * v i) = W + ε * dW := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨fun i => h1 i ε hε hεδ1, ?_, ?_, fun K hK => h2 K hK ε hε hεδ2⟩
  · rw [hsum_v]
    have h1' : ε * (|dW| + 1) ≤ W - m := (le_div_iff₀ (by positivity)).mp hεc1
    have h2' : -(ε * |dW|) ≤ ε * dW := by have := neg_abs_le dW; nlinarith
    nlinarith
  · rw [hsum_v]
    have h1' : ε * (|dW| + 1) ≤ B - W := (le_div_iff₀ (by positivity)).mp hεc2
    have h2' : ε * dW ≤ ε * |dW| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
    nlinarith

/-- Quadratic directional-derivative optimality: if `f(ε) = ε * d + ε² * q ≤ 0` for all `ε ∈ (0, ε₀]`,
then `d ≤ 0`. -/
private lemma linear_nonpos_of_quad_nonpos {d q ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hle : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ε * d + ε ^ 2 * q ≤ 0) : d ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let ε : ℝ := min ε₀ (d / (2 * (|q| + 1)))
  have hε_pos : 0 < ε := lt_min hε₀ (div_pos hpos (by positivity))
  have h1 := hle ε hε_pos (min_le_left _ _)
  have h2 : ε * (|q| + 1) ≤ d / 2 := by
    have h2_le : ε ≤ d / (2 * (|q| + 1)) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|q| + 1))).mp h2_le
    linarith
  have h3 : -(ε * |q|) ≤ ε * q := by have := neg_abs_le q; nlinarith
  have h4 : 0 < ε * (d + ε * q) := mul_pos hε_pos (by nlinarith)
  linarith

/-- Shared Hajnal + normal-cone contradiction:
if `g` lies in the normal cone at `x`, `g i ≤ M` everywhere, `0 ≤ M`, `∑ g_i x_i > m * M`,
and `∑ x_i < 2 * m`, then `False`. -/
private lemma normal_cone_hajnal_contradiction (G : SimpleGraph V)
    {x g : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i) {m M : ℝ} (hm : 0 < m)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight x K ≤ m)
    (hW_lt : ∑ i : V, x i < 2 * m)
    (hopt : ∀ v : V → ℝ, (∀ i, x i = 0 → 0 ≤ v i) →
      (∀ K ∈ Finset.univ.filter (fun K : Finset V => IsJointClique G K ∧ setWeight x K = m),
        ∑ i ∈ K, v i ≤ 0) → ∑ i : V, g i * v i ≤ 0)
    (hg_le : ∀ i : V, g i ≤ M) (hM_nn : 0 ≤ M)
    (hpair_gt : m * M < ∑ i : V, g i * x i) : False := by
  let 𝒯 : Finset (Finset V) :=
    Finset.univ.filter (fun K : Finset V => IsJointClique G K ∧ setWeight x K = m)
  obtain ⟨α, β, hα, _, hβ0, hg_rep⟩ := normal_cone_representation hx_nn hm 𝒯
    (fun K hK => (Finset.mem_filter.mp hK).2.2) g hopt
  let L : ℝ := ∑ K ∈ 𝒯, α K
  have hpair_g : ∑ i : V, g i * x i = m * L := by
    have h1 : ∀ i : V, g i * x i = ∑ K ∈ 𝒯, if i ∈ K then α K * x i else 0 := by
      intro i
      rw [hg_rep i]
      have hbx : β i * x i = 0 := by
        by_cases hxi : x i = 0
        · simp [hxi]
        · simp [hβ0 i hxi]
      rw [sub_mul, hbx, sub_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro K _; split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ K ∈ 𝒯, ∑ i : V, (if i ∈ K then α K * x i else 0) = m * α K := by
      intro K hK
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      have hKw : ∑ i ∈ K, x i = m := (Finset.mem_filter.mp hK).2.2
      rw [hKw, mul_comm]
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
  have hL_gt : M < L := by nlinarith
  have hL_pos : 0 < L := by linarith
  let 𝒯pos : Finset (Finset V) := 𝒯.filter (fun K => 0 < α K)
  have h𝒯pos_ne : 𝒯pos.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hL0 : L = 0 := by
      apply Finset.sum_eq_zero; intro K hK
      have hnot : ¬ 0 < α K := fun hpos =>
        Finset.notMem_empty K (hemp ▸ Finset.mem_filter.mpr ⟨hK, hpos⟩)
      linarith [hα K hK]
    linarith
  have hI_pos : 0 < setWeight x (𝒯pos.inf' h𝒯pos_ne id) := by
    have hhaj := weighted_hajnal_inter_ge G hx_nn m hcap 𝒯pos h𝒯pos_ne (fun K hK =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2)
    linarith
  obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ : ∃ i₀ ∈ 𝒯pos.inf' h𝒯pos_ne id, 0 < x i₀ := by
    by_contra hnone; push Not at hnone
    have : setWeight x (𝒯pos.inf' h𝒯pos_ne id) ≤ 0 := Finset.sum_nonpos hnone
    linarith
  have hgi₀ : g i₀ = L := by
    rw [hg_rep i₀, hβ0 i₀ (ne_of_gt hi₀_pos), sub_zero]
    dsimp only [L]
    apply Finset.sum_congr rfl; intro K hK
    by_cases hpos : 0 < α K
    · have hi₀K : i₀ ∈ K := Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨hK, hpos⟩) hi₀_mem
      rw [ite_eq_left hi₀K]
    · have h0 : α K = 0 := le_antisymm (not_lt.mp hpos) (hα K hK)
      rw [h0]; split_ifs <;> rfl
  linarith [hg_le i₀]

/-- Key local-optimality degree bound (`WALKS.md` §1):
If `w ≥ 0`, every joint clique has weight `≤ m`, and every positive-weight vertex has
`weightedDeg G w j ≥ W - m`, then EVERY vertex `i` has `weightedDeg G w i ≤ m`. -/
private lemma weightedDeg_le_of_support_deg_ge (G : SimpleGraph V)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {m : ℝ}
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m)
    (hsupp : ∀ j : V, 0 < w j → (∑ k : V, w k) - m ≤ weightedDeg G w j) :
    ∀ i : V, weightedDeg G w i ≤ m := by
  intro i
  by_contra hgt
  push Not at hgt
  let S : Finset V := (G.neighborFinset i).filter (fun j => 0 < w j)
  have hS_weight : setWeight w S = weightedDeg G w i := by
    unfold setWeight weightedDeg
    rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset i) (fun j => 0 < w j) w]
    have h0 : ∑ j ∈ (G.neighborFinset i).filter (fun j => ¬ 0 < w j), w j = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      linarith [hw j, (Finset.mem_filter.mp hj).2]
    linarith
  have hS_jc : IsJointClique G S := by
    intro j hj k hk
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj hk
    refine ⟨⟨i, hj.1.symm, hk.1⟩, ?_⟩
    have hdj : (∑ r : V, w r) - m ≤ weightedDeg G w j := hsupp j hj.2
    have hinter_pos : 0 < setWeight w (G.neighborFinset i ∩ G.neighborFinset j) := by
      have hU : setWeight w (G.neighborFinset i ∪ G.neighborFinset j) ≤ ∑ r : V, w r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => hw r)
      have hui : setWeight w (G.neighborFinset i ∪ G.neighborFinset j) +
          setWeight w (G.neighborFinset i ∩ G.neighborFinset j) =
          weightedDeg G w i + weightedDeg G w j := Finset.sum_union_inter
      linarith
    have hne : (G.neighborFinset i ∩ G.neighborFinset j).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp] at hinter_pos; simp [setWeight] at hinter_pos
    obtain ⟨t, ht⟩ := hne
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at ht
    exact ⟨t, i, ht.2, ht.1.symm, hk.1⟩
  linarith [hcap S hS_jc]

/-- **Plasma AI Theorem 2.1 (unconditional proof)**:
In any finite simple graph `G` with nonnegative vertex weights `w`, total weight `W = ∑ w_i`,
and `0 < m ≤ W` bounding every joint clique's weight, we have
`Q(w) ≤ (m² + (W - m)²) / 2`. -/
theorem joint_clique_edge_bound (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {m : ℝ} (hm : 0 < m) (hmW : m ≤ ∑ i : V, w i)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m) :
    edgeWeight G w ≤ (m ^ 2 + (∑ i : V, w i - m) ^ 2) / 2 := by
  by_contra hviol
  push Not at hviol
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := by
    by_contra h0
    have hsum0 : ∑ i : V, w i = 0 := Finset.sum_eq_zero fun i _ =>
      absurd (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)
    linarith
  let F : (V → ℝ) → ℝ := fun x => edgeWeight G x - (m ^ 2 + (∑ i : V, x i - m) ^ 2) / 2
  let B : ℝ := 2 * (n + 1 : ℝ) * m
  have hcoerc : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → B ≤ ∑ i : V, x i → F x ≤ 0 := by
    intro x hx hbig
    have h2Q := two_mul_edgeWeight_le G hx
    have hcs : (∑ i : V, x i) ^ 2 ≤ (n : ℝ) * ∑ i : V, (x i) ^ 2 := by
      simpa [n] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := x)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsq_ge : (∑ i : V, x i) ^ 2 / (n : ℝ) ≤ ∑ i : V, (x i) ^ 2 :=
      (div_le_iff₀ hnR).mpr (by linarith)
    have hW_pos : 0 ≤ ∑ i : V, x i := Finset.sum_nonneg fun i _ => hx i
    have hnum : 2 * (n : ℝ) * m * (∑ i : V, x i) ≤ (∑ i : V, x i) ^ 2 := by
      dsimp only [B] at hbig; nlinarith
    have hdiv : 2 * m * (∑ i : V, x i) ≤ (∑ i : V, x i) ^ 2 / (n : ℝ) :=
      (le_div_iff₀ hnR).mpr (by linarith)
    dsimp only [F]; nlinarith
  have hw_mem : w ∈ feasiblePolytope G m B := by
    refine ⟨hw, hmW, ?_, hcap⟩
    by_contra hgt; push Not at hgt
    have := hcoerc w hw (le_of_lt hgt); dsimp only [F] at this; linarith
  have hF_cont : Continuous F := by
    unfold F edgeWeight
    refine Continuous.sub ?_ ?_
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (continuous_apply i).mul (continuous_apply j))
    · exact (continuous_const.add (((continuous_finsetSum _ fun i _ => continuous_apply i).sub
        continuous_const).pow 2)).div_const 2
  obtain ⟨x, hxP, hxmax⟩ :=
    (feasiblePolytope_isCompact G m B).exists_isMaxOn ⟨w, hw_mem⟩ hF_cont.continuousOn
  have hFx_pos : 0 < F x := lt_of_lt_of_le (by dsimp only [F]; linarith) (hxmax hw_mem)
  let W : ℝ := ∑ i : V, x i
  let u : ℝ := W - m
  have hx_nn : ∀ i, 0 ≤ x i := hxP.1
  have hW_lt_B : W < B := by by_contra hge; push Not at hge; linarith [hcoerc x hx_nn hge]
  have hW_gt_m : m < W := by
    by_contra hle; push Not at hle
    have hWm : W = m := le_antisymm hle hxP.2.1
    have h2Q := two_mul_edgeWeight_le G hx_nn
    have hsq_nn : 0 ≤ ∑ i : V, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    dsimp only [F] at hFx_pos; nlinarith
  let g : V → ℝ := fun i => weightedDeg G x i - u
  have hopt : ∀ v : V → ℝ, (∀ i, x i = 0 → 0 ≤ v i) →
      (∀ K ∈ Finset.univ.filter (fun K : Finset V => IsJointClique G K ∧ setWeight x K = m),
        ∑ i ∈ K, v i ≤ 0) → ∑ i : V, g i * v i ≤ 0 := by
    intro v hv0 hvK
    obtain ⟨ε₀, hε₀, hfeas⟩ := exists_step_in_polytope G hxP hW_gt_m hW_lt_B hv0
      (fun K hKjc hKeq => hvK K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKjc, hKeq⟩))
    apply linear_nonpos_of_quad_nonpos (q := edgeWeight G v - (∑ i : V, v i) ^ 2 / 2) hε₀
    intro ε hε hεle
    have hle : F (fun i => x i + ε * v i) ≤ F x := hxmax (hfeas ε hε hεle)
    have hQ := edgeWeight_add_smul G x v ε
    have hsum_v : ∑ i : V, (x i + ε * v i) = W + ε * ∑ i : V, v i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hgv : ∑ i : V, g i * v i = (∑ i : V, weightedDeg G x i * v i) - u * ∑ i : V, v i := by
      simp only [g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiff_eq : F (fun i => x i + ε * v i) - F x =
        ε * (∑ i : V, g i * v i) + ε ^ 2 * (edgeWeight G v - (∑ i : V, v i) ^ 2 / 2) := by
      dsimp only [F]
      rw [hQ, hsum_v, hgv]
      dsimp only [u, W]
      ring
    linarith [hle, hdiff_eq]
  have hsupp : ∀ j : V, 0 < x j → u ≤ weightedDeg G x j := by
    intro j hj
    let v : V → ℝ := fun i => if i = j then -1 else 0
    have hle := hopt v (fun i hi => by dsimp only [v]; split_ifs with h; subst h; linarith; exact le_rfl)
      (fun K _ => Finset.sum_nonpos fun i _ => by dsimp only [v]; split_ifs <;> norm_num)
    have hsum : ∑ i : V, g i * v i = -(g j) := by
      rw [Finset.sum_eq_single j]
      · simp [v]
      · intro i _ hij; simp [v, hij]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    dsimp only [g] at hsum; linarith
  have hdeg_le : ∀ i : V, weightedDeg G x i ≤ m :=
    weightedDeg_le_of_support_deg_ge G hx_nn hxP.2.2.2 hsupp
  have hgx_val : ∑ i : V, g i * x i = 2 * edgeWeight G x - u * W := by
    have hQ := edgeWeight_eq_half_sum_mul_deg G x
    have : ∑ i : V, g i * x i = (∑ i : V, x i * weightedDeg G x i) - u * ∑ i : V, x i := by
      simp only [g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring
    linarith
  have h2Q_gt : m ^ 2 + u ^ 2 < 2 * edgeWeight G x := by dsimp only [F, u, W] at hFx_pos ⊢; linarith
  have hm_gt_u : u < m := by
    by_contra hle; push Not at hle
    obtain ⟨j, hj⟩ : ∃ j : V, 0 < x j := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ => hnone i]
    rcases eq_or_lt_of_le hle with hum | hlt
    · have hgx0 : ∑ i : V, g i * x i = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rcases eq_or_lt_of_le (hx_nn i) with h0 | hpos
        · rw [← h0, mul_zero]
        · have : weightedDeg G x i = u := le_antisymm (by linarith [hdeg_le i]) (hsupp i hpos)
          dsimp only [g]; rw [this, sub_self, zero_mul]
      have hW_eq : W = 2 * u := by dsimp only [u] at hum ⊢; linarith
      nlinarith
    · linarith [hsupp j hj, hdeg_le j]
  have hW_lt2m : W < 2 * m := by dsimp only [u] at hm_gt_u; linarith
  have hpair_gt : m * (m - u) < ∑ i : V, g i * x i := by
    have hW_eq : W = m + u := by dsimp only [u]; ring
    nlinarith
  exact normal_cone_hajnal_contradiction G hx_nn hm hxP.2.2.2 hW_lt2m hopt
    (fun i => by dsimp only [g]; linarith [hdeg_le i]) (by linarith) hpair_gt

/-- Corollary of Plasma AI Theorem 2.1 (`WALKS.md` §1):
If `w ≥ 0` and `Q(w) > W² / 4`, there exists a joint clique `K`
with weight `w(K) ≥ W / 2 + √(Q(w) - W² / 4)`. -/
theorem exists_large_joint_clique (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hQ : (∑ i : V, w i) ^ 2 / 4 < edgeWeight G w) :
    ∃ K : Finset V, IsJointClique G K ∧
      (∑ i : V, w i) / 2 + Real.sqrt (edgeWeight G w - (∑ i : V, w i) ^ 2 / 4) ≤ setWeight w K := by
  let W := ∑ i : V, w i
  have hW_pos : 0 < W := by
    by_contra hle; push Not at hle
    have hW0 : W = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => hw i)
    have hxi0 : ∀ i : V, w i = 0 := fun i =>
      le_antisymm (by linarith [Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)]) (hw i)
    have hQ0 : edgeWeight G w = 0 := by unfold edgeWeight; simp [hxi0]
    have hW0' : ∑ i : V, w i = 0 := hW0
    rw [hQ0, hW0'] at hQ; norm_num at hQ
  let JCs : Finset (Finset V) := Finset.univ.filter (IsJointClique G)
  have hne : JCs.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image JCs (setWeight w) hne
  have hKjc : IsJointClique G K := (Finset.mem_filter.mp hKmem).2
  let m := setWeight w K
  have hcap : ∀ K' : Finset V, IsJointClique G K' → setWeight w K' ≤ m :=
    fun K' hK' => hKmax K' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'⟩)
  have hm_le_W : m ≤ W :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)
  have hm_gt_half : W / 2 < m := by
    by_contra hle; push Not at hle
    have hbound := joint_clique_edge_bound G hw (m := W / 2) (by linarith) (by linarith)
      (fun K' hK' => le_trans (hcap K' hK') hle)
    have : ((W / 2) ^ 2 + (W - W / 2) ^ 2) / 2 = W ^ 2 / 4 := by ring
    linarith
  have hbound := joint_clique_edge_bound G hw (by linarith) hm_le_W hcap
  have hid : (m ^ 2 + (W - m) ^ 2) / 2 = W ^ 2 / 4 + (m - W / 2) ^ 2 := by ring
  have hsqrt : Real.sqrt (edgeWeight G w - W ^ 2 / 4) ≤ m - W / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
  exact ⟨K, hKjc, by linarith⟩

/-- **Anticomplete Defect Lemma (`WALKS.md` §1 Lemma)**:
For disjoint vertex sets `X, Y` with no edge joining them, nonnegative weights `w`,
and `0 < m ≤ W` bounding every joint clique's weight, letting `u = W - m ≥ 0`:
`Q(w) + max(w(X) - u, 0) * max(w(Y) - u, 0) ≤ (m² + u²) / 2`. -/
theorem anticomplete_defect_lemma (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {m : ℝ} (hm : 0 < m) (hmW : m ≤ ∑ i : V, w i)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m)
    {X Y : Finset V} (hXY : Disjoint X Y)
    (hanti : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    edgeWeight G w +
      max (setWeight w X - (∑ i : V, w i - m)) 0 * max (setWeight w Y - (∑ i : V, w i - m)) 0 ≤
      (m ^ 2 + (∑ i : V, w i - m) ^ 2) / 2 := by
  by_contra hviol
  push Not at hviol
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := by
    by_contra h0
    have hsum0 : ∑ i : V, w i = 0 := Finset.sum_eq_zero fun i _ =>
      absurd (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)
    linarith
  let F : (V → ℝ) → ℝ := fun x =>
    edgeWeight G x +
    max (setWeight x X - (∑ i : V, x i - m)) 0 * max (setWeight x Y - (∑ i : V, x i - m)) 0 -
    (m ^ 2 + (∑ i : V, x i - m) ^ 2) / 2
  let B : ℝ := 4 * (n + 1 : ℝ) * m
  have hcoerc : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → B ≤ ∑ i : V, x i → F x ≤ 0 := by
    intro x hx hbig
    have h2Q := two_mul_edgeWeight_le G hx
    have hX : setWeight x X ≤ ∑ i : V, x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hx i)
    have hY : setWeight x Y ≤ ∑ i : V, x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hx i)
    have h1 : max (setWeight x X - (∑ i : V, x i - m)) 0 ≤ m := max_le (by linarith) (le_of_lt hm)
    have h2 : max (setWeight x Y - (∑ i : V, x i - m)) 0 ≤ m := max_le (by linarith) (le_of_lt hm)
    have hpr : max (setWeight x X - (∑ i : V, x i - m)) 0 *
        max (setWeight x Y - (∑ i : V, x i - m)) 0 ≤ m ^ 2 := by
      nlinarith [le_max_right (setWeight x X - (∑ i : V, x i - m)) 0,
        le_max_right (setWeight x Y - (∑ i : V, x i - m)) 0]
    have hcs : (∑ i : V, x i) ^ 2 ≤ (n : ℝ) * ∑ i : V, (x i) ^ 2 := by
      simpa [n] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := x)
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsq_ge : (∑ i : V, x i) ^ 2 / (n : ℝ) ≤ ∑ i : V, (x i) ^ 2 :=
      (div_le_iff₀ hnR).mpr (by linarith)
    have hW_nn : 0 ≤ ∑ i : V, x i := Finset.sum_nonneg fun i _ => hx i
    have hnum : 4 * (n : ℝ) * m * (∑ i : V, x i) ≤ (∑ i : V, x i) ^ 2 := by
      dsimp only [B] at hbig; nlinarith
    have hdiv : 4 * m * (∑ i : V, x i) ≤ (∑ i : V, x i) ^ 2 / (n : ℝ) :=
      (le_div_iff₀ hnR).mpr (by linarith)
    dsimp only [F, B] at hbig ⊢; nlinarith
  have hw_mem : w ∈ feasiblePolytope G m B := by
    refine ⟨hw, hmW, ?_, hcap⟩
    by_contra hgt; push Not at hgt
    have := hcoerc w hw (le_of_lt hgt); dsimp only [F] at this; linarith
  have hF_cont : Continuous F := by
    unfold F edgeWeight setWeight
    have hsum_all : Continuous (fun x : V → ℝ => ∑ i : V, x i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have hsumX : Continuous (fun x : V → ℝ => ∑ i ∈ X, x i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have hsumY : Continuous (fun x : V → ℝ => ∑ i ∈ Y, x i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    refine Continuous.sub (Continuous.add ?_ ?_) ?_
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (continuous_apply i).mul (continuous_apply j))
    · exact ((hsumX.sub (hsum_all.sub continuous_const)).max continuous_const).mul
        ((hsumY.sub (hsum_all.sub continuous_const)).max continuous_const)
    · exact (continuous_const.add ((hsum_all.sub continuous_const).pow 2)).div_const 2
  obtain ⟨x, hxP, hxmax⟩ :=
    (feasiblePolytope_isCompact G m B).exists_isMaxOn ⟨w, hw_mem⟩ hF_cont.continuousOn
  have hFx_pos : 0 < F x := lt_of_lt_of_le (by dsimp only [F]; linarith) (hxmax hw_mem)
  have hx_nn : ∀ i, 0 ≤ x i := hxP.1
  let W : ℝ := ∑ i : V, x i
  let u : ℝ := W - m
  let a : ℝ := setWeight x X - u
  let b : ℝ := setWeight x Y - u
  have hQ_le : edgeWeight G x ≤ (m ^ 2 + u ^ 2) / 2 :=
    joint_clique_edge_bound G hx_nn hm hxP.2.1 hxP.2.2.2
  have ha_pos : 0 < a := by
    by_contra hle; push Not at hle
    have : max a 0 = 0 := max_eq_right hle
    dsimp only [F, a, b, u, W] at hFx_pos this
    rw [this, zero_mul, add_zero] at hFx_pos; linarith
  have hb_pos : 0 < b := by
    by_contra hle; push Not at hle
    have : max b 0 = 0 := max_eq_right hle
    dsimp only [F, a, b, u, W] at hFx_pos this
    rw [this, mul_zero, add_zero] at hFx_pos; linarith
  have hW_lt_B : W < B := by by_contra hge; push Not at hge; linarith [hcoerc x hx_nn hge]
  have hW_gt_m : m < W := by
    by_contra hle; push Not at hle
    have hWm : W = m := le_antisymm hle hxP.2.1
    have h2Q := two_mul_edgeWeight_le_anticomplete G hx_nn hXY hanti
    have hsq_nn : 0 ≤ ∑ i : V, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hu0 : u = 0 := by dsimp only [u]; linarith
    have ha_eq : a = setWeight x X := by dsimp only [a]; linarith
    have hb_eq : b = setWeight x Y := by dsimp only [b]; linarith
    have hFx_val : F x = edgeWeight G x + a * b - m ^ 2 / 2 := by
      dsimp only [F, a, b, u, W] at *
      rw [max_eq_left (le_of_lt ha_pos), max_eq_left (le_of_lt hb_pos), hu0]; ring
    nlinarith
  have hab_le : a + b ≤ m - u := by
    have hXY_sum : setWeight x X + setWeight x Y ≤ W := by
      rw [show setWeight x X + setWeight x Y = setWeight x (X ∪ Y) from (Finset.sum_union hXY).symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hx_nn i)
    dsimp only [a, b, u]; linarith
  have hW_lt2m : W < 2 * m := by dsimp only [u] at hab_le; linarith
  let g : V → ℝ := fun i =>
    weightedDeg G x i - u - a - b + (if i ∈ X then b else 0) + (if i ∈ Y then a else 0)
  have hopt : ∀ v : V → ℝ, (∀ i, x i = 0 → 0 ≤ v i) →
      (∀ K ∈ Finset.univ.filter (fun K : Finset V => IsJointClique G K ∧ setWeight x K = m),
        ∑ i ∈ K, v i ≤ 0) → ∑ i : V, g i * v i ≤ 0 := by
    intro v hv0 hvK
    obtain ⟨ε₁, hε₁, hfeas⟩ := exists_step_in_polytope G hxP hW_gt_m hW_lt_B hv0
      (fun K hKjc hKeq => hvK K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKjc, hKeq⟩))
    let dW := ∑ i : V, v i
    let dX := ∑ i ∈ X, v i
    let dY := ∑ i ∈ Y, v i
    let ε₀ : ℝ := min ε₁ (min (a / (|dX - dW| + 1)) (b / (|dY - dW| + 1)))
    have hε₀ : 0 < ε₀ := lt_min hε₁ (lt_min (div_pos ha_pos (by positivity)) (div_pos hb_pos (by positivity)))
    apply linear_nonpos_of_quad_nonpos (q := edgeWeight G v + (dX - dW) * (dY - dW) - dW ^ 2 / 2) hε₀
    intro ε hε hεle
    have hle : F (fun i => x i + ε * v i) ≤ F x := hxmax (hfeas ε hε (le_trans hεle (min_le_left _ _)))
    have hεX : ε * (|dX - dW| + 1) ≤ a :=
      (le_div_iff₀ (by positivity)).mp (le_trans hεle (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hεY : ε * (|dY - dW| + 1) ≤ b :=
      (le_div_iff₀ (by positivity)).mp (le_trans hεle (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hsum_v : ∑ i : V, (x i + ε * v i) = W + ε * dW := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_X : setWeight (fun i => x i + ε * v i) X = setWeight x X + ε * dX := by
      unfold setWeight; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_Y : setWeight (fun i => x i + ε * v i) Y = setWeight x Y + ε * dY := by
      unfold setWeight; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have haε : 0 ≤ a + ε * (dX - dW) := by have := neg_abs_le (dX - dW); nlinarith
    have hbε : 0 ≤ b + ε * (dY - dW) := by have := neg_abs_le (dY - dW); nlinarith
    have hQ := edgeWeight_add_smul G x v ε
    have hgv : ∑ i : V, g i * v i =
        (∑ i : V, weightedDeg G x i * v i) - (u + a + b) * dW + b * dX + a * dY := by
      have hXsum : ∑ i : V, (if i ∈ X then b else 0) * v i = b * dX := by
        have : ∀ i : V, (if i ∈ X then b else 0) * v i = if i ∈ X then b * v i else 0 := by
          intro i; split_ifs <;> ring
        simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
        rfl
      have hYsum : ∑ i : V, (if i ∈ Y then a else 0) * v i = a * dY := by
        have : ∀ i : V, (if i ∈ Y then a else 0) * v i = if i ∈ Y then a * v i else 0 := by
          intro i; split_ifs <;> ring
        simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
        rfl
      have hsplit : ∀ i : V, g i * v i =
          weightedDeg G x i * v i - (u + a + b) * v i +
          (if i ∈ X then b else 0) * v i + (if i ∈ Y then a else 0) * v i := by
        intro i; dsimp only [g]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hXsum, hYsum]
    have hdiff_eq : F (fun i => x i + ε * v i) - F x =
        ε * (∑ i : V, g i * v i) + ε ^ 2 * (edgeWeight G v + (dX - dW) * (dY - dW) - dW ^ 2 / 2) := by
      dsimp only [F]
      rw [hsum_X, hsum_Y, hsum_v, hQ]
      have haε' : setWeight x X + ε * dX - (W + ε * dW - m) = a + ε * (dX - dW) := by
        dsimp only [a, u]; ring
      have hbε' : setWeight x Y + ε * dY - (W + ε * dW - m) = b + ε * (dY - dW) := by
        dsimp only [b, u]; ring
      rw [haε', hbε', max_eq_left haε, max_eq_left hbε,
        max_eq_left (le_of_lt ha_pos), max_eq_left (le_of_lt hb_pos), hgv]
      dsimp only [a, b, u, W]
      ring
    linarith [hle, hdiff_eq]
  have hsupp : ∀ j : V, 0 < x j → u ≤ weightedDeg G x j := by
    intro j hj
    let v : V → ℝ := fun i => if i = j then -1 else 0
    have hle := hopt v (fun i hi => by dsimp only [v]; split_ifs with h; subst h; linarith; exact le_rfl)
      (fun K _ => Finset.sum_nonpos fun i _ => by dsimp only [v]; split_ifs <;> norm_num)
    have hsum : ∑ i : V, g i * v i = -(g j) := by
      rw [Finset.sum_eq_single j]
      · simp [v]
      · intro i _ hij; simp [v, hij]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hg0 : 0 ≤ g j := by linarith
    dsimp only [g] at hg0
    by_cases hjX : j ∈ X
    · have hjY : j ∉ Y := Finset.disjoint_left.mp hXY hjX
      rw [ite_eq_left hjX, ite_eq_right hjY] at hg0; linarith
    · by_cases hjY : j ∈ Y
      · rw [ite_eq_right hjX, ite_eq_left hjY] at hg0; linarith
      · rw [ite_eq_right hjX, ite_eq_right hjY] at hg0; linarith
  have hdeg_le : ∀ i : V, weightedDeg G x i ≤ m :=
    weightedDeg_le_of_support_deg_ge G hx_nn hxP.2.2.2 hsupp
  have hg_le : ∀ i : V, g i ≤ m - u - a - b := by
    intro i
    dsimp only [g]
    by_cases hiX : i ∈ X
    · have hiY : i ∉ Y := Finset.disjoint_left.mp hXY hiX
      rw [ite_eq_left hiX, ite_eq_right hiY]
      have hdisj : Disjoint (G.neighborFinset i) Y := by
        rw [Finset.disjoint_left]; intro j hjG hjY
        exact hanti i hiX j hjY ((G.mem_neighborFinset i j).mp hjG)
      have hle : weightedDeg G x i + setWeight x Y ≤ W := by
        unfold weightedDeg setWeight; rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hx_nn j)
      dsimp only [b, u] at *; linarith
    · by_cases hiY : i ∈ Y
      · rw [ite_eq_right hiX, ite_eq_left hiY]
        have hdisj : Disjoint (G.neighborFinset i) X := by
          rw [Finset.disjoint_left]; intro j hjG hjX
          exact hanti j hjX i hiY ((G.mem_neighborFinset i j).mp hjG).symm
        have hle : weightedDeg G x i + setWeight x X ≤ W := by
          unfold weightedDeg setWeight; rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hx_nn j)
        dsimp only [a, u] at *; linarith
      · rw [ite_eq_right hiX, ite_eq_right hiY]
        linarith [hdeg_le i]
  have hgx_val : ∑ i : V, g i * x i = 2 * edgeWeight G x - u * W + 2 * a * b - m * (a + b) := by
    have hQ := edgeWeight_eq_half_sum_mul_deg G x
    have hXsum : ∑ i : V, (if i ∈ X then b else 0) * x i = b * setWeight x X := by
      have : ∀ i : V, (if i ∈ X then b else 0) * x i = if i ∈ X then b * x i else 0 := by
        intro i; split_ifs <;> ring
      simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      rfl
    have hYsum : ∑ i : V, (if i ∈ Y then a else 0) * x i = a * setWeight x Y := by
      have : ∀ i : V, (if i ∈ Y then a else 0) * x i = if i ∈ Y then a * x i else 0 := by
        intro i; split_ifs <;> ring
      simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
      rfl
    have hsplit : ∀ i : V, g i * x i =
        x i * weightedDeg G x i - (u + a + b) * x i +
        (if i ∈ X then b else 0) * x i + (if i ∈ Y then a else 0) * x i := by
      intro i; dsimp only [g]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hXsum, hYsum]
    have hxX : setWeight x X = a + u := by dsimp only [a]; ring
    have hxY : setWeight x Y = b + u := by dsimp only [b]; ring
    have hW_eq : W = m + u := by dsimp only [u]; ring
    linarith [hQ, hxX, hxY, hW_eq]
  have hFx_val : 0 < 2 * edgeWeight G x + 2 * a * b - (m ^ 2 + u ^ 2) := by
    dsimp only [F, a, b, u, W] at hFx_pos ⊢
    rw [max_eq_left (le_of_lt ha_pos), max_eq_left (le_of_lt hb_pos)] at hFx_pos
    linarith
  have hpair_gt : m * (m - u - a - b) < ∑ i : V, g i * x i := by
    have hW_eq : W = m + u := by dsimp only [u]; ring
    nlinarith
  exact normal_cone_hajnal_contradiction G hx_nn hm hxP.2.2.2 hW_lt2m hopt
    hg_le (by linarith) hpair_gt

end MainInequalities

end RainbowSevenCycle
