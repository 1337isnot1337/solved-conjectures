import Conjectures.BukhGraphMultiplicity.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From integer matrices to graphs

A symmetric integer matrix `H` of order `N` is replaced by a simple graph on `N q²` vertices. Every
entry becomes a zero-one block on the points of the affine plane over `ZMod q`, using lines of
different slopes.
-/

namespace BukhGraphMultiplicity

open Matrix Finset

/-- The points of the affine plane over `ZMod q`. -/
abbrev Plane (q : ℕ) := ZMod q × ZMod q

/-- The index of the line of slope `i` through `p`. -/
def line {q : ℕ} (i : ℕ) (p : Plane q) : ZMod q := p.2 - i * p.1

theorem eq_of_line_eq {q : ℕ} [Fact q.Prime] {i j : ℕ} (hi : i < q) (hj : j < q) (hij : i ≠ j)
    {p p' : Plane q} (h1 : line i p = line i p') (h2 : line j p = line j p') : p = p' := by
  unfold line at h1 h2
  have hne : (i : ZMod q) - j ≠ 0 := fun h => hij (by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (sub_eq_zero.1 h)
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this)
  have h3 : ((i : ZMod q) - j) * (p.1 - p'.1) = 0 := by linear_combination h2 - h1
  have h4 : p.1 = p'.1 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hne)
  refine Prod.ext h4 ?_
  rw [h4] at h1
  exact sub_left_injective h1

/-- The number of directions used for the entry `a`. -/
def dirs (a : ℤ) : ℕ := if a < 0 then a.natAbs else a.natAbs + 1

/-- The zero-one block replacing the entry `a`. -/
def blk {q : ℕ} (a : ℤ) (p p' : Plane q) : Prop :=
  p ≠ p' ∧ if a < 0 then ∃ i < dirs a, line i p = line i p' else ∀ i < dirs a, line i p ≠ line i p'

theorem blk_comm {q : ℕ} (a : ℤ) (p p' : Plane q) : blk a p p' ↔ blk a p' p := by
  unfold blk; simp only [ne_comm (a := p), eq_comm (a := line _ p), ne_comm (a := line _ p)]

open Classical in
/-- Each block is `a I` up to a combination of the all-ones matrix and matrices of parallel
lines. -/
theorem blk_eq {q : ℕ} [Fact q.Prime] (a : ℤ) (ha : dirs a ≤ q) (p p' : Plane q) :
    (if blk a p p' then 1 else 0 : ℝ) = (if p = p' then (a : ℝ) else 0) +
      if a < 0 then ∑ i ∈ range (dirs a), (if line i p = line i p' then 1 else 0 : ℝ)
      else 1 - ∑ i ∈ range (dirs a), (if line i p = line i p' then 1 else 0 : ℝ) := by
  by_cases hp : p = p'
  · subst hp
    by_cases h : a < 0
    · have : (a.natAbs : ℝ) = -a := by
        rw [Nat.cast_natAbs, abs_of_neg h]; push_cast; rfl
      simp [blk, h, dirs, this]
    · have : (a.natAbs : ℝ) = a := by
        rw [Nat.cast_natAbs, abs_of_nonneg (not_lt.1 h)]
      simp [blk, h, dirs, this]
  · have hsum : ∑ i ∈ range (dirs a), (if line i p = line i p' then 1 else 0 : ℝ) =
        if ∃ i < dirs a, line i p = line i p' then 1 else 0 := by
      split_ifs with h
      · obtain ⟨i, hi, hl⟩ := h
        rw [Finset.sum_eq_single_of_mem i (mem_range.2 hi), ite_eq_left hl]
        intro j hj hji
        rw [ite_eq_right fun h => hp (eq_of_line_eq ((mem_range.1 hj).trans_le ha) (hi.trans_le ha) hji
          h hl)]
      · push Not at h
        exact Finset.sum_eq_zero fun i hi => ite_eq_right (h i (mem_range.1 hi))
    rw [hsum, ite_eq_right hp, zero_add]
    unfold blk
    by_cases h : a < 0
    · simp [h, hp]
    · by_cases h' : ∃ i < dirs a, line i p = line i p'
      · have h'' : ¬ ∀ i < dirs a, line i p ≠ line i p' := by push Not; exact h'
        simp only [h, h', h'', ite_true, ite_false, and_false, sub_self]
      · have h'' : ∀ i < dirs a, line i p ≠ line i p' := by push Not at h'; exact h'
        simp only [h, h', ite_false, sub_zero, hp, ne_eq, not_false_eq_true, true_and]
        exact ite_eq_left h''

variable {N : ℕ}

/-- The graph obtained from a symmetric integer matrix. -/
def blowup (H : Matrix (Fin N) (Fin N) ℤ) (hH : H.IsSymm) (q : ℕ) :
    SimpleGraph (Fin N × Plane q) where
  Adj u v := blk (H u.1 v.1) u.2 v.2
  symm := ⟨fun u v h => by rw [← hH.apply]; exact (blk_comm _ _ _).1 h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Blow-up.** The multiplicity in the matrix is inherited up to an error of smaller order. -/
theorem blowup_mult (H : Matrix (Fin N) (Fin N) ℤ) (hH : H.IsSymm) (K : ℕ)
    (hK : ∀ i j, |H i j| ≤ K) (q : ℕ) [Fact q.Prime] (hq : K < q) (μ : ℝ) :
    mult (H.map (Int.cast : ℤ → ℝ)) μ * q ^ 2 ≤ Es (N * q ^ 2) μ + N * (K + 1) * q := by
  classical
  let E := Module.End.eigenspace (toLin' (H.map (Int.cast : ℤ → ℝ))) μ
  have hdir : ∀ i j, dirs (H i j) ≤ K + 1 := fun i j => by
    have := abs_le.1 (hK i j)
    unfold dirs
    split_ifs <;> omega
  let Λ : (Plane q → E) →ₗ[ℝ] (Fin N × Fin (K + 1) × ZMod q → ℝ) :=
    { toFun := fun x t => ∑ p, if line t.2.1 p = t.2.2 then (x p).1 t.1 else 0
      map_add' := fun x y => by
        ext t
        simp only [Pi.add_apply, Submodule.coe_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      map_smul' := fun c x => by
        ext t
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp }
  have hΛ : ∀ x t, Λ x t = ∑ p, if line t.2.1 p = t.2.2 then (x p).1 t.1 else 0 := fun _ _ => rfl
  have hfr : mult (H.map (Int.cast : ℤ → ℝ)) μ * q ^ 2 ≤
      Module.finrank ℝ (LinearMap.ker Λ) + N * (K + 1) * q := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Λ
    have h2 : Module.finrank ℝ (LinearMap.range Λ) ≤ N * (K + 1) * q := by
      refine (Submodule.finrank_le _).trans ?_
      simp [ZMod.card, mul_assoc]
    have h3 : Module.finrank ℝ (Plane q → E) = mult (H.map (Int.cast : ℤ → ℝ)) μ * q ^ 2 := by
      rw [Module.finrank_pi_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul]
      rw [mult]; ring
    omega
  refine hfr.trans (Nat.add_le_add_right ?_ _)
  have hEs := graphMult_le_Es (blowup H hH q) μ
  have hcard : Fintype.card (Fin N × Plane q) = N * q ^ 2 := by
    simp [ZMod.card, pow_two]
  rw [hcard] at hEs
  refine le_trans ?_ hEs
  let L : LinearMap.ker Λ →ₗ[ℝ] (Fin N × Plane q → ℝ) :=
    { toFun := fun x u => (x.1 u.2).1 u.1
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hL : ∀ x u, L x u = (x.1 u.2).1 u.1 := fun _ _ => rfl
  rw [graphMult_def]
  refine le_mult_of_injective (V := LinearMap.ker Λ) L (fun x y hxy => ?_) fun x => ?_
  · exact Subtype.ext (funext fun p => Subtype.ext (funext fun i => congrFun hxy (i, p)))
  · have hz : ∀ (v : Fin N) (i : ℕ) (hi : i < K + 1) (p : Plane q),
        ∑ p', (if line i p = line i p' then 1 else 0 : ℝ) * (x.1 p').1 v = 0 := fun v i hi p => by
      have := congrFun (LinearMap.mem_ker.1 x.2) (v, ⟨i, hi⟩, line i p)
      rw [hΛ] at this
      refine Eq.trans ?_ this
      exact Finset.sum_congr rfl fun p' _ => by simp [eq_comm]
    have hs : ∀ v : Fin N, ∑ p', (x.1 p').1 v = 0 := fun v => by
      have h1 : ∑ p', (x.1 p').1 v =
          ∑ c, ∑ p', (if line 0 p' = c then (x.1 p').1 v else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p' _ => by simp
      rw [h1]
      refine Finset.sum_eq_zero fun c _ => ?_
      exact congrFun (LinearMap.mem_ker.1 x.2) (v, ⟨0, by omega⟩, c)
    funext ⟨u, p⟩
    have hev := congrFun (mem_eigenspace.1 (x.1 p).2) u
    rw [Pi.smul_apply, hL, ← Pi.smul_apply, ← hev]
    simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Fintype.sum_prod_type (α₁ := Fin N),
      map_apply, hL]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hadj : ∀ p', (blowup H hH q).Adj (u, p) (v, p') ↔ blk (H u v) p p' := fun _ => Iff.rfl
    simp only [hadj, blk_eq _ ((hdir u v).trans hq), add_mul, Finset.sum_add_distrib]
    have hfirst : ∑ p', (if p = p' then (H u v : ℝ) else 0) * (x.1 p').1 v = H u v * (x.1 p).1 v := by
      simp
    rw [hfirst, add_eq_left]
    have hsecond : ∑ p', (∑ i ∈ range (dirs (H u v)),
        (if line i p = line i p' then 1 else 0 : ℝ)) * (x.1 p').1 v = 0 := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i hi => hz v i ((mem_range.1 hi).trans_le (hdir u v)) p
    split_ifs
    · exact hsecond
    · simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hs, hsecond, sub_zero]

/-! ### Disjoint unions -/

theorem graphMult_sum_le {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (G' : SimpleGraph W) (μ : ℝ) :
    graphMult G μ + graphMult G' μ ≤ graphMult (G ⊕g G') μ := by
  classical
  let E := Module.End.eigenspace (toLin' (G.adjMatrix ℝ)) μ
  let E' := Module.End.eigenspace (toLin' (G'.adjMatrix ℝ)) μ
  have h : graphMult G μ + graphMult G' μ = Module.finrank ℝ (E × E') := by
    rw [Module.finrank_prod, graphMult_def, graphMult_def]; rfl
  rw [h, graphMult_def]
  let L : (E × E') →ₗ[ℝ] (V ⊕ W → ℝ) :=
    { toFun := fun x => Sum.elim x.1.1 x.2.1
      map_add' := fun x y => by ext (i | i) <;> rfl
      map_smul' := fun c x => by ext (i | i) <;> rfl }
  refine le_mult_of_injective L (fun x y hxy => ?_) fun x => ?_
  · exact Prod.ext (Subtype.ext (funext fun i => congrFun hxy (Sum.inl i)))
      (Subtype.ext (funext fun i => congrFun hxy (Sum.inr i)))
  · have h1 := mem_eigenspace.1 x.1.2
    have h2 := mem_eigenspace.1 x.2.2
    funext i
    rcases i with i | i
    · have := congrFun h1 i
      simpa [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, L] using this
    · have := congrFun h2 i
      simpa [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, L] using this

theorem Es_add_le (a b : ℕ) (μ : ℝ) : Es a μ + Es b μ ≤ Es (a + b) μ := by
  obtain ⟨G, hG⟩ := exists_graph_Es a μ
  obtain ⟨G', hG'⟩ := exists_graph_Es b μ
  have := graphMult_le_Es (G ⊕g G') μ
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
  rw [← hG, ← hG']
  exact (graphMult_sum_le G G' μ).trans this

theorem mul_Es_le (k v : ℕ) (μ : ℝ) : k * Es v μ ≤ Es (k * v) μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (Es_add_le _ _ _)

/-- Disjoint copies and isolated vertices. -/
theorem div_mul_Es_le (n v : ℕ) (μ : ℝ) : n / v * Es v μ ≤ Es n μ := by
  have h := (Nat.le_add_right _ _).trans (Es_add_le (n / v * v) (n % v) μ)
  rw [Nat.div_add_mod'] at h
  exact (mul_Es_le _ _ _).trans h

end BukhGraphMultiplicity
