import Conjectures.SpanningCubeBridge
import Conjectures.SpanningCubeLarge
import Conjectures.SpanningCubeMatch
import Mathlib.Combinatorics.SimpleGraph.Copy

/-! # Spanning hypercubes in dense graphs (Erdős Problem 1035)

There is a constant `c > 0` such that every graph on `2 ^ d` vertices with
minimum degree above `(1 - c) * 2 ^ d` contains the `d`-dimensional hypercube
as a spanning subgraph, for every `d`.

The proof follows Howe, Huffman, Kohlmeyer and Kruer,
*Spanning hypercubes in graphs of high minimum degree* (2026).
-/

noncomputable section
open scoped Classical
open Finset Real Filter Erdos1035Spanning

namespace SpanningCube

/-- Two permutations exist for every dense relation in large dimension. -/
theorem large_placements : ∃ (N : ℕ) (η : ℝ), 0 < η ∧ ∀ n ≥ N, ∀ R : W n → W n → Prop,
    DenseRel η R → ∃ f g : Equiv.Perm (W n), ∀ y o, R (f (ngb y o)) (g y) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 10 ^ 24 ≤ D := ⟨_, le_rfl⟩
  have D1 : (10 : ℝ) ^ 24 ≤ D := by exact_mod_cast hD
  have D0 : (0 : ℝ) < D := by linarith
  let η : ℝ := 1 / (8 * (D : ℝ) ^ 12)
  have η0 : 0 < η := by positivity
  have hη : (D : ℝ) ^ 8 * η ≤ 1 / (8 * D ^ 2) := by
    have : (D : ℝ) ^ 8 * η = 1 / (8 * D ^ 2) * (1 / D ^ 2) := by simp only [η]; field_simp
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  have η12 : η * D ^ 12 = 1 / 8 := by simp only [η]; field_simp
  have η8 : η ≤ 1 / 8 := by
    rw [← η12]; exact le_mul_of_one_le_right η0.le (one_le_pow₀ (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (exists_big hD η0.le hη)
  refine ⟨N, η, η0, fun n hn R hR => ?_⟩
  obtain ⟨⟨L, K, Q, B⟩, h17, h16, h78⟩ := hN n hn
  have m0 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨κ, F, l, a1, a2, a3, a4, a5, a6, a7⟩ := exists_design hD B.hL B.hL' h17 h16 h78
  let X : Design n D L (Fin (L + 1) × W n × Fin κ) :=
    ⟨fun a => a.1, F, l, fun a => Nat.lt_succ_iff.mp a.1.isLt, a1, a2, a3, a4, a5,
      fun i s y => by convert a6 i s y, fun i a => by convert a7 i a⟩
  have p : 0 < 1 - η := by linarith
  obtain ⟨S, b1, b2, b3, b4⟩ := exists_columns (L := L) R hD (κ := (1 - η)⁻¹)
    ((one_le_inv₀ p).mpr (by linarith)) (fun v => by
      rw [inv_mul_eq_div, le_div_iff₀ p]
      have a : (#{a | R a v} : ℝ) + #{a | ¬R a v} = 2 ^ n := by
        have : ((#(univ : Finset (W n)) : ℕ) : ℝ) = 2 ^ n := by simp
        rw [← this]
        exact_mod_cast card_filter_add_card_filter_not (s := univ) fun a => R a v
      have := hR.2 v
      linarith) (by
      have a : (1 - η)⁻¹ ≤ exp (2 * η) := by
        rw [inv_le_iff_one_le_mul₀ p]
        have := add_one_le_exp (2 * η)
        nlinarith
      calc
        _ ≤ exp (2 * η) ^ D ^ 12 := by gcongr
        _ = exp (2 * (η * D ^ 12)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := exp_le_exp.mpr (by rw [η12]; norm_num))
  exact exists_pair B X hR ⟨S, b1, b2, b3, b4⟩

/-- The graph of the `d`-dimensional hypercube. -/
def cube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- **Erdős Problem 1035.** A minimum degree close to the order of the graph
forces a spanning hypercube, with one constant for all dimensions. -/
theorem spanning_hypercube : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (V : Type*) [Fintype V],
    Fintype.card V = 2 ^ d → ∀ G : SimpleGraph V, (1 - c) * 2 ^ d < (G.minDegree : ℝ) →
      (cube d).IsContained G := by
  obtain ⟨N, η, η0, h⟩ := large_placements
  obtain ⟨c, c0, hc⟩ := all_dimensions (N + 1) (η / 2) (by positivity) fun d hd G hG => by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    exact (hall_iff G (by simp)).mpr
      (spans_of_placements (h n (by omega)) (by simp) G hG)
  refine ⟨c, c0, fun d V _ hV G hG => ?_⟩
  obtain ⟨e, he⟩ := hc d V hV G fun v => by
    refine hG.trans_le ?_
    have : (univ.filter fun w => G.Adj v w) = G.neighborFinset v := by ext; simp
    rw [this, G.card_neighborFinset_eq_degree]
    exact_mod_cast G.minDegree_le_degree v
  refine ⟨⟨⟨e, fun {x y} hxy => he x y ?_⟩, e.injective⟩⟩
  obtain ⟨i, hi⟩ := card_eq_one.mp (show #{i | x i ≠ y i} = 1 from hxy)
  refine ⟨i, ?_, fun j hj => ?_⟩
  · have : i ∈ ({i | x i ≠ y i} : Finset (Fin d)) := by rw [hi]; exact mem_singleton_self i
    exact (mem_filter.mp this).2
  · have : j ∈ ({i | x i ≠ y i} : Finset (Fin d)) := mem_filter.mpr ⟨mem_univ _, hj⟩
    rw [hi] at this; exact mem_singleton.mp this

end SpanningCube

