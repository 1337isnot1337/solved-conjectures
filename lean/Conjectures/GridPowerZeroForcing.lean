import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Nat.Dist
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Zero forcing and maximum nullity of grid powers

For `b, ℓ, k ≥ 1` with `max b ℓ ≥ k + 1`, the zero forcing number and the real maximum nullity
of the `k`-th power of the `b × ℓ` grid are both `k * min b ℓ`
(`zeroForcingNumber_grid_power`, `maxNullity_grid_power`). This settles Conjecture 12 of
Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker (arXiv:2610.03892) for `b ≤ ℓ`; its printed form
`Z = b * k` for `ℓ ≥ k + 1` holds exactly when `b ≤ ℓ` (`printed_conjecture_iff`).
-/

namespace GridPowerZeroForcing

open Matrix Polynomial Finset Filter Asymptotics
open scoped Topology Kronecker Pointwise

/-! ## Definitions -/

section Defs

variable {V : Type*}

/-- The `k`-th power of `G`: distinct vertices at distance at most `k` are adjacent. -/
def graphPower (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.edist x y ≤ k
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [SimpleGraph.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- The grid `P_b □ P_ℓ`. -/
def grid (b ℓ : ℕ) : SimpleGraph (Fin b × Fin ℓ) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph b) (SimpleGraph.pathGraph ℓ)

/-- `Forced G S v`: `v` is eventually black when the vertices of `S` start black, under the rule
that a black vertex `u` with exactly one white neighbour `v` turns `v` black. -/
inductive Forced (G : SimpleGraph V) (S : Set V) : V → Prop
  | init {v} : v ∈ S → Forced G S v
  | force (u v) : Forced G S u → G.Adj u v → (∀ w, G.Adj u w → w ≠ v → Forced G S w) →
      Forced G S v

/-- `S` is a zero forcing set. -/
def IsZeroForcing (G : SimpleGraph V) (S : Set V) : Prop := ∀ v, Forced G S v

/-- The zero forcing number `Z(G)`. -/
noncomputable def zeroForcingNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ S : Finset V, S.card = n ∧ IsZeroForcing G S}

/-- The set `𝒮(G)` of real symmetric matrices whose off-diagonal support is the edge set. -/
def patternMatrices (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {A | A.IsSymm ∧ ∀ x y, x ≠ y → (A x y ≠ 0 ↔ G.Adj x y)}

variable [Fintype V]

/-- The nullity of a square matrix. -/
noncomputable def nullity (A : Matrix V V ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker A.mulVecLin)

/-- The maximum nullity `M(G)`. -/
noncomputable def maxNullity (G : SimpleGraph V) : ℕ :=
  sSup (nullity '' patternMatrices G)

/-- The minimum rank `mr(G)`. -/
noncomputable def minRank (G : SimpleGraph V) : ℕ :=
  sInf (Matrix.rank '' patternMatrices G)

lemma rank_add_nullity (A : Matrix V V ℝ) : A.rank + nullity A = Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi] at h
  exact h

lemma nullity_le_card (A : Matrix V V ℝ) : nullity A ≤ Fintype.card V := by
  have := rank_add_nullity A
  omega

end Defs

/-! ## General facts on zero forcing -/

section General

variable {V W : Type*}

lemma univ_isZeroForcing [Fintype V] (G : SimpleGraph V) :
    IsZeroForcing G ((Finset.univ : Finset V) : Set V) :=
  fun _ => .init (by simp)

lemma zeroForcingNumber_le [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (h : IsZeroForcing G S) : zeroForcingNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, h⟩

lemma exists_min_forcing [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = zeroForcingNumber G ∧ IsZeroForcing G S :=
  Nat.sInf_mem (s := {n | ∃ S : Finset V, S.card = n ∧ IsZeroForcing G S})
    ⟨_, Finset.univ, rfl, univ_isZeroForcing G⟩

/-- A kernel vector of a matrix in `𝒮(H)` vanishing on a zero forcing set is zero. -/
lemma kernel_eq_zero [Fintype V] {H : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ patternMatrices H) {S : Set V} (hS : IsZeroForcing H S) {x : V → ℝ}
    (hx : A *ᵥ x = 0) (h0 : ∀ s ∈ S, x s = 0) : x = 0 := by
  have key : ∀ v, Forced H S v → x v = 0 := by
    intro v hv
    induction hv with
    | init h => exact h0 _ h
    | force u v _ huv _ ihu ihw =>
      have hrow : ∑ w, A u w * x w = 0 := congrFun hx u
      rw [Finset.sum_eq_single v] at hrow
      · exact (mul_eq_zero.1 hrow).resolve_left ((hA.2 u v huv.ne).2 huv)
      · intro w _ hwv
        by_cases hwu : w = u
        · rw [hwu, ihu, mul_zero]
        · by_cases hadj : H.Adj u w
          · rw [ihw w hadj hwv, mul_zero]
          · have : A u w = 0 := by
              by_contra hne
              exact hadj ((hA.2 u w (Ne.symm hwu)).1 hne)
            rw [this, zero_mul]
      · simp
  funext v
  exact key v (hS v)

/-- `M(H) ≤ Z(H)`, one matrix at a time. -/
lemma nullity_le_zeroForcingNumber [Fintype V] {H : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ patternMatrices H) : nullity A ≤ zeroForcingNumber H := by
  obtain ⟨S, hS, hf⟩ := exists_min_forcing H
  let r : LinearMap.ker A.mulVecLin →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x s => (x : V → ℝ) s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact kernel_eq_zero hA hf (LinearMap.mem_ker.1 x.2)
      (fun s hs => congrFun hx ⟨s, hs⟩)
  have := LinearMap.finrank_le_finrank_of_injective hr
  rwa [Module.finrank_pi, Fintype.card_coe, hS] at this

lemma maxNullity_le_zeroForcingNumber [Fintype V] (H : SimpleGraph V) :
    maxNullity H ≤ zeroForcingNumber H := by
  unfold maxNullity
  rcases (nullity '' patternMatrices H).eq_empty_or_nonempty with h | h
  · simp [h]
  · exact csSup_le h (by rintro _ ⟨A, hA, rfl⟩; exact nullity_le_zeroForcingNumber hA)

lemma nullity_le_maxNullity [Fintype V] {H : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ patternMatrices H) : nullity A ≤ maxNullity H :=
  le_csSup ⟨Fintype.card V, by rintro _ ⟨B, _, rfl⟩; exact nullity_le_card B⟩ ⟨A, hA, rfl⟩

/-- A graph with an edge has a zero forcing set missing one vertex. -/
lemma zeroForcingNumber_lt_card [Fintype V] {H : SimpleGraph V} {u v : V} (h : H.Adj u v) :
    zeroForcingNumber H < Fintype.card V := by
  classical
  have hf : IsZeroForcing H ((Finset.univ.erase v : Finset V) : Set V) := by
    intro x
    by_cases hx : x = v
    · subst hx
      refine .force u x (.init (by simpa using h.ne)) h (fun w _ hw => .init (by simpa using hw))
    · exact .init (by simpa using hx)
  refine lt_of_le_of_lt (zeroForcingNumber_le hf) ?_
  rw [← Finset.card_univ]
  exact Finset.card_erase_lt_of_mem (Finset.mem_univ v)

/-! ### Invariance under graph isomorphisms -/

lemma Forced.map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {S : Set V} {v : V}
    (h : Forced G S v) : Forced H (e '' S) (e v) := by
  induction h with
  | init h => exact .init (Set.mem_image_of_mem _ h)
  | force u v _ huv _ ihu ihw =>
    refine .force (e u) (e v) ihu (e.map_adj_iff.2 huv) (fun w hw hne => ?_)
    have hw' : G.Adj u (e.symm w) := by
      rw [← e.map_adj_iff, e.apply_symm_apply]
      exact hw
    have := ihw _ hw' (fun h => hne (by rw [← h, e.apply_symm_apply]))
    rwa [e.apply_symm_apply] at this

lemma zeroForcingNumber_le_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : zeroForcingNumber H ≤ zeroForcingNumber G := by
  classical
  obtain ⟨S, hS, hf⟩ := exists_min_forcing G
  have : IsZeroForcing H ((S.image e : Finset W) : Set W) := by
    intro w
    rw [Finset.coe_image]
    have := Forced.map e (hf (e.symm w))
    rwa [e.apply_symm_apply] at this
  calc zeroForcingNumber H ≤ (S.image e).card := zeroForcingNumber_le this
    _ ≤ S.card := Finset.card_image_le
    _ = _ := hS

lemma zeroForcingNumber_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : zeroForcingNumber G = zeroForcingNumber H :=
  le_antisymm (zeroForcingNumber_le_of_iso e.symm) (zeroForcingNumber_le_of_iso e)

/-- A matrix of nullity `n` in `𝒮(G)` transports along an isomorphism. -/
lemma exists_pattern_of_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {A : Matrix V V ℝ}
    (hA : A ∈ patternMatrices G) :
    ∃ B ∈ patternMatrices H, nullity B = nullity A := by
  refine ⟨A.submatrix e.symm.toEquiv e.symm.toEquiv, ⟨?_, fun x y hxy => ?_⟩, ?_⟩
  · exact hA.1.submatrix _
  · have := hA.2 (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h))
    exact this.trans e.symm.map_adj_iff
  · have h1 := rank_add_nullity (A.submatrix e.symm.toEquiv e.symm.toEquiv)
    have h2 := rank_add_nullity A
    rw [Matrix.rank_submatrix] at h1
    have h3 := Fintype.card_congr e.toEquiv
    omega

end General

/-! ## The grid -/

lemma pathGraph_walk_le {n : ℕ} {u v : Fin n} (p : (SimpleGraph.pathGraph n).Walk u v) :
    Nat.dist u v ≤ p.length := by
  induction p with
  | nil => simp [Nat.dist_self]
  | cons h _ ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    unfold Nat.dist at ih ⊢
    omega

lemma pathGraph_edist_le {n : ℕ} (d : ℕ) (u v : Fin n) (h : u.val + d = v.val) :
    (SimpleGraph.pathGraph n).edist u v ≤ d := by
  induction d generalizing v with
  | zero =>
    have : u = v := Fin.ext (by omega)
    simp [this]
  | succ d ih =>
    have hlt : u.val + d < n := by omega
    have h1 := ih ⟨u.val + d, hlt⟩ rfl
    have h2 : (SimpleGraph.pathGraph n).Adj ⟨u.val + d, hlt⟩ v := by
      rw [SimpleGraph.pathGraph_adj]
      left
      show u.val + d + 1 = v.val
      omega
    refine le_trans (SimpleGraph.edist_triangle (v := ⟨u.val + d, hlt⟩)) ?_
    rw [SimpleGraph.edist_eq_one_iff_adj.2 h2]
    exact_mod_cast add_le_add_left h1 1

lemma pathGraph_edist {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).edist u v = (Nat.dist u v : ℕ) := by
  apply le_antisymm
  · rcases le_total u.val v.val with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact pathGraph_edist_le _ u v (by omega)
    · rw [Nat.dist_eq_sub_of_le_right h, SimpleGraph.edist_comm]
      exact pathGraph_edist_le _ v u (by omega)
  · rw [SimpleGraph.edist]
    exact le_iInf fun p => by exact_mod_cast pathGraph_walk_le p

lemma grid_power_adj {b ℓ k : ℕ} (x y : Fin b × Fin ℓ) :
    (graphPower (grid b ℓ) k).Adj x y ↔
      x ≠ y ∧ Nat.dist x.1 y.1 + Nat.dist x.2 y.2 ≤ k := by
  show x ≠ y ∧ (grid b ℓ).edist x y ≤ k ↔ _
  rw [grid, SimpleGraph.edist_boxProd, pathGraph_edist, pathGraph_edist]
  norm_cast

/-- Exchanging the two factors of the grid. -/
def gridSwap (b ℓ k : ℕ) : graphPower (grid b ℓ) k ≃g graphPower (grid ℓ b) k where
  toEquiv := Equiv.prodComm _ _
  map_rel_iff' := by
    intro x y
    simp only [grid_power_adj, Equiv.prodComm_apply, ne_eq, Prod.swap_inj]
    exact and_congr_right fun _ => by rw [Prod.fst_swap, Prod.snd_swap, Prod.fst_swap,
      Prod.snd_swap, add_comm]

/-- The first `k` columns. -/
def firstColumns (b ℓ k : ℕ) : Finset (Fin b × Fin ℓ) :=
  univ ×ˢ univ.filter (fun j : Fin ℓ => j.val < k)

/-- The first `k` columns force the whole `k`-th power of the grid. -/
lemma firstColumns_isZeroForcing (b ℓ k : ℕ) (hk : 1 ≤ k) :
    IsZeroForcing (graphPower (grid b ℓ) k) (firstColumns b ℓ k : Set (Fin b × Fin ℓ)) := by
  have key : ∀ t (i : Fin b) (j : Fin ℓ), j.val = t →
      Forced (graphPower (grid b ℓ) k) (firstColumns b ℓ k : Set (Fin b × Fin ℓ)) (i, j) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i j hj
      by_cases htk : t < k
      · exact .init (by simp [firstColumns, hj, htk])
      · have hlt : t - k < ℓ := by omega
        refine .force (i, ⟨t - k, hlt⟩) (i, j) (ih (t - k) (by omega) i _ rfl) ?_ ?_
        · rw [grid_power_adj]
          refine ⟨fun h => ?_, ?_⟩
          · have := congrArg (fun p : Fin b × Fin ℓ => p.2.val) h
            simp at this
            omega
          · simp only [Nat.dist_self, zero_add]
            rw [Nat.dist_eq_sub_of_le (by omega)]
            omega
        · intro w hw hne
          rw [grid_power_adj] at hw
          by_cases hwt : w.2.val < t
          · exact ih w.2.val hwt w.1 w.2 rfl
          · refine absurd ?_ hne
            have h2 := hw.2
            simp only at h2
            rw [Nat.dist_eq_sub_of_le (show t - k ≤ w.2.val by omega)] at h2
            have h3 : Nat.dist i.val w.1.val = 0 := by omega
            have h4 := Nat.eq_of_dist_eq_zero h3
            exact Prod.ext (Fin.ext h4.symm) (Fin.ext (show w.2.val = j.val by omega))
  intro v
  exact key v.2.val v.1 v.2 rfl

/-- The upper bound `Z ≤ b k`. -/
lemma zeroForcingNumber_grid_le (b ℓ k : ℕ) (hk : 1 ≤ k) :
    zeroForcingNumber (graphPower (grid b ℓ) k) ≤ b * k := by
  refine (zeroForcingNumber_le (firstColumns_isZeroForcing b ℓ k hk)).trans ?_
  have : (univ.filter (fun j : Fin ℓ => j.val < k)).card ≤ k := by
    have := Finset.card_le_card_of_injOn (s := univ.filter (fun j : Fin ℓ => j.val < k))
      (t := range k) (fun j => j.val) (by intro j hj; simpa using hj)
      Fin.val_injective.injOn
    simpa using this
  rw [firstColumns, card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ this

/-! ## The polynomial -/

/-- The points `cos ((2r+1)π/(2ℓ))`, `r = 0, …, ℓ-1`. -/
noncomputable def lam (ℓ r : ℕ) : ℝ := Real.cos ((2 * r + 1) * Real.pi / (2 * ℓ))

/-- The elements `k-1, k-3, …, -(k-1)` of the set `S`, indexed by `m = 0, …, k-1`. -/
def tval (k m : ℕ) : ℤ := (k : ℤ) - 1 - 2 * m

/-- The ellipse through the shifted points. -/
noncomputable def quad (ℓ : ℕ) (t : ℤ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 2
    - MvPolynomial.C (2 * Real.cos (t * Real.pi / ℓ)) * (MvPolynomial.X 0 * MvPolynomial.X 1)
    + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (Real.sin (t * Real.pi / ℓ) ^ 2)

/-- The polynomial `f` of total degree `k`. -/
noncomputable def fpoly (k ℓ : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (∏ m ∈ range (k / 2), quad ℓ (tval k m)) *
    (if Odd k then MvPolynomial.X 0 - MvPolynomial.X 1 else 1)

noncomputable def fval (k ℓ : ℕ) (x y : ℝ) : ℝ := MvPolynomial.eval ![x, y] (fpoly k ℓ)

lemma prod_range_pair {M : Type*} [CommMonoid M] (k : ℕ) (g : ℕ → M) :
    ∏ m ∈ range k, g m =
      (∏ m ∈ range (k / 2), g m * g (k - 1 - m)) * (if Odd k then g (k / 2) else 1) := by
  have h1 : ∏ m ∈ range k, g m
      = (∏ m ∈ range (k / 2), g m) * ∏ x ∈ range (k % 2 + k / 2), g (k / 2 + x) := by
    rw [← prod_range_add]
    congr 2
    omega
  have h2 : ∏ x ∈ range (k / 2), g (k / 2 + (k % 2 + x)) = ∏ m ∈ range (k / 2), g (k - 1 - m) := by
    rw [← prod_range_reflect (fun x => g (k / 2 + (k % 2 + x)))]
    refine prod_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    congr 1
    omega
  have h3 : ∏ x ∈ range (k % 2), g (k / 2 + x) = if Odd k then g (k / 2) else 1 := by
    rcases Nat.even_or_odd k with h | h
    · rw [ite_eq_right (Nat.not_odd_iff_even.2 h), Nat.even_iff.1 h, prod_range_zero]
    · rw [ite_eq_left h, Nat.odd_iff.1 h, prod_range_one, add_zero]
  rw [h1, prod_range_add, h2, h3, prod_mul_distrib]
  ac_rfl

lemma tval_reflect (k m : ℕ) (h : m < k) : tval k (k - 1 - m) = -tval k m := by
  unfold tval
  omega

lemma eval_quad (ℓ : ℕ) (t : ℤ) (x β : ℝ) :
    MvPolynomial.eval ![x, Real.cos β] (quad ℓ t)
      = (x - Real.cos (β + t * Real.pi / ℓ)) * (x - Real.cos (β - t * Real.pi / ℓ)) := by
  simp only [quad, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Real.cos_add, Real.cos_sub]
  linear_combination
    Real.sin (t * Real.pi / ℓ) ^ 2 * Real.sin_sq_add_cos_sq β
      - (Real.cos β) ^ 2 * Real.sin_sq_add_cos_sq (t * Real.pi / ℓ)

/-- `f(x, cos β) = ∏_{t ∈ S} (x - cos (β + tπ/ℓ))`. -/
lemma fval_cos (k ℓ : ℕ) (x β : ℝ) :
    fval k ℓ x (Real.cos β)
      = ∏ m ∈ range k, (x - Real.cos (β + tval k m * Real.pi / ℓ)) := by
  rw [prod_range_pair k (fun m => x - Real.cos (β + tval k m * Real.pi / ℓ))]
  unfold fval fpoly
  rw [map_mul, map_prod]
  congr 1
  · refine prod_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [eval_quad, tval_reflect k m (by omega)]
    push_cast
    ring_nf
  · split_ifs with h
    · have : tval k (k / 2) = 0 := by
        have := Nat.odd_iff.1 h
        unfold tval
        omega
      simp [this]
    · simp

lemma fval_swap (k ℓ : ℕ) (x y : ℝ) : fval k ℓ x y = (-1) ^ k * fval k ℓ y x := by
  have hq : ∀ t : ℤ, MvPolynomial.eval ![x, y] (quad ℓ t)
      = MvPolynomial.eval ![y, x] (quad ℓ t) := by
    intro t
    simp only [quad, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  unfold fval fpoly
  simp only [map_mul, map_prod, hq]
  rcases Nat.even_or_odd k with h | h
  · rw [ite_eq_right (Nat.not_odd_iff_even.2 h), h.neg_one_pow]
    simp
  · rw [ite_eq_left h, h.neg_one_pow]
    simp only [map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

/-! ### Lemma 1: the zeros -/

/-- Every `cos (aπ/(2ℓ))` with `a` odd is one of the points `lam ℓ r`. -/
lemma exists_lam (ℓ : ℕ) (hℓ : 0 < ℓ) (a : ℤ) (ha : Odd a) :
    ∃ r < ℓ, Real.cos (a * Real.pi / (2 * ℓ)) = lam ℓ r := by
  have hℓ' : (ℓ : ℝ) ≠ 0 := by positivity
  set c := a % (4 * ℓ) with hc
  have hc0 : 0 ≤ c := Int.emod_nonneg _ (by omega)
  have hc1 : c < 4 * ℓ := Int.emod_lt_of_pos _ (by omega)
  have hdiv : a = 4 * ℓ * (a / (4 * ℓ)) + c := by rw [hc, Int.mul_ediv_add_emod]
  have hcodd : c % 2 = 1 := by
    have h1 : c % 2 = a % 2 := by
      rw [hc]
      exact Int.emod_emod_of_dvd a (Dvd.dvd.mul_right (by norm_num) _)
    rw [h1]
    exact Int.odd_iff.1 ha
  have hcos : Real.cos (a * Real.pi / (2 * ℓ)) = Real.cos (c * Real.pi / (2 * ℓ)) := by
    have : (a : ℝ) * Real.pi / (2 * ℓ)
        = c * Real.pi / (2 * ℓ) + (a / (4 * ℓ) : ℤ) * (2 * Real.pi) := by
      conv_lhs => rw [hdiv]
      push_cast
      field_simp
      ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have main : ∀ d : ℤ, 0 ≤ d → d < 2 * ℓ → d % 2 = 1 →
      ∃ r < ℓ, Real.cos (d * Real.pi / (2 * ℓ)) = lam ℓ r := by
    intro d h0 h1 h2
    refine ⟨(d / 2).toNat, by omega, ?_⟩
    have : d = 2 * ((d / 2).toNat : ℤ) + 1 := by omega
    unfold lam
    congr 1
    conv_lhs => rw [this]
    push_cast
    ring
  rw [hcos]
  by_cases h : c < 2 * ℓ
  · exact main c hc0 h hcodd
  · obtain ⟨r, hr, h'⟩ := main (4 * ℓ - c) (by omega) (by omega) (by omega)
    refine ⟨r, hr, ?_⟩
    rw [← h']
    have : ((4 * ℓ - c : ℤ) : ℝ) * Real.pi / (2 * ℓ)
        = 2 * Real.pi - c * Real.pi / (2 * ℓ) := by
      push_cast
      field_simp
      ring
    rw [this, Real.cos_two_pi_sub]

/-- The set `Λ` of the first `n` points. -/
noncomputable def lamSet (ℓ n : ℕ) : Finset ℝ := (range n).image (lam ℓ)

lemma lam_injOn (ℓ : ℕ) : Set.InjOn (lam ℓ) (Set.Iio ℓ) := by
  intro r hr s hs h
  simp only [Set.mem_Iio] at hr hs
  have hℓ' : (0 : ℝ) < ℓ := by
    have : 0 < ℓ := by omega
    exact_mod_cast this
  have mem : ∀ r < ℓ, (2 * r + 1) * Real.pi / (2 * ℓ) ∈ Set.Icc 0 Real.pi := by
    intro r hr
    have h1 : (2 * r + 1 : ℝ) ≤ 2 * ℓ := by exact_mod_cast (show 2 * r + 1 ≤ 2 * ℓ by omega)
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have := Real.injOn_cos (mem r hr) (mem s hs) h
  field_simp at this
  have h2 : (2 * r + 1 : ℝ) = 2 * s + 1 := by linarith
  have h3 : 2 * r + 1 = 2 * s + 1 := by exact_mod_cast h2
  omega

lemma lamSet_card {ℓ n : ℕ} (h : n ≤ ℓ) : (lamSet ℓ n).card = n := by
  rw [lamSet, card_image_of_injOn, card_range]
  exact (lam_injOn ℓ).mono (fun r hr => by
    simp only [coe_range, Set.mem_Iio] at hr ⊢
    omega)

/-- **Lemma 1.** For each `j`, exactly `k` of the numbers `x ∈ Λ` satisfy `f(x, λ_j) = 0`. -/
theorem lemma1 (k ℓ j : ℕ) (hkℓ : k < ℓ) :
    ((lamSet ℓ ℓ).filter (fun x => fval k ℓ x (lam ℓ j) = 0)).card = k := by
  have hℓ : 0 < ℓ := by omega
  have hℓ' : (ℓ : ℝ) ≠ 0 := by positivity
  set a : ℕ → ℤ := fun m => 2 * j + 1 + 2 * tval k m with ha
  set z : ℕ → ℝ := fun m => Real.cos (a m * Real.pi / (2 * ℓ)) with hz
  have hfac : ∀ x, fval k ℓ x (lam ℓ j) = ∏ m ∈ range k, (x - z m) := by
    intro x
    rw [lam, fval_cos]
    refine prod_congr rfl fun m _ => ?_
    simp only [hz, ha]
    congr 2
    push_cast
    field_simp
  have hset : (lamSet ℓ ℓ).filter (fun x => fval k ℓ x (lam ℓ j) = 0) = (range k).image z := by
    ext x
    simp only [mem_filter, mem_image, hfac, prod_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro ⟨_, m, hm, h⟩
      exact ⟨m, hm, h.symm⟩
    · rintro ⟨m, hm, h⟩
      refine ⟨?_, m, hm, h.symm⟩
      obtain ⟨r, hr, h'⟩ := exists_lam ℓ hℓ (a m) ⟨j + tval k m, by simp only [ha]; ring⟩
      rw [← h, lamSet, mem_image]
      exact ⟨r, mem_range.2 hr, h'.symm⟩
  rw [hset, card_image_of_injOn, card_range]
  intro m hm m' hm' h
  simp only [coe_range, Set.mem_Iio] at hm hm'
  obtain ⟨n, hn⟩ := Real.cos_eq_cos_iff.1 h
  have hpi := Real.pi_ne_zero
  have key : a m' = 4 * ℓ * n + a m ∨ a m' = 4 * ℓ * n - a m := by
    rcases hn with hn | hn
    · left
      field_simp at hn
      have : (a m' : ℝ) = 4 * ℓ * n + a m := by linarith
      exact_mod_cast this
    · right
      field_simp at hn
      have : (a m' : ℝ) = 4 * ℓ * n - a m := by linarith
      exact_mod_cast this
  simp only [ha, tval] at key
  rcases key with key | key
  · have h1 : (ℓ : ℤ) ∣ (m : ℤ) - m' := ⟨n, by linarith⟩
    have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    omega
  · have h3 : (2 * ℓ : ℤ) * n = 2 * j + 1 + 2 * ((k : ℤ) - 1 - m - m') := by linarith
    have h4 : (2 * ℓ : ℤ) * n = 2 * (ℓ * n) := by ring
    omega

/-- Lemma 1, second part: `f` has exactly `bk` zeros in `Λ' × Λ`. -/
theorem lemma1_count (b k ℓ : ℕ) (_hbℓ : b ≤ ℓ) (hkℓ : k < ℓ) :
    ((univ : Finset (Fin b × Fin ℓ)).filter
      (fun p => fval k ℓ (lam ℓ p.1) (lam ℓ p.2) = 0)).card = b * k := by
  have row : ∀ i : ℕ, (univ.filter (fun j : Fin ℓ => fval k ℓ (lam ℓ i) (lam ℓ j) = 0)).card
      = k := by
    intro i
    refine Eq.trans ?_ (lemma1 k ℓ i hkℓ)
    refine card_bij (fun (j : Fin ℓ) _ => lam ℓ j) ?_ ?_ ?_
    · intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨mem_image.2 ⟨j, mem_range.2 j.2, rfl⟩, ?_⟩
      rw [fval_swap, hj.2, mul_zero]
    · intro j _ j' _ h
      exact Fin.ext (lam_injOn ℓ j.2 j'.2 h)
    · intro x hx
      rw [mem_filter, lamSet, mem_image] at hx
      obtain ⟨⟨r, hr, rfl⟩, h⟩ := hx
      rw [mem_range] at hr
      refine ⟨⟨r, hr⟩, ?_, rfl⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [fval_swap, h, mul_zero]
  rw [card_filter, Fintype.sum_prod_type]
  simp only [← card_filter, row]
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### Lemma 2: the top coefficients -/

/-- Coefficient of `x^d₀ y^d₁`. -/
noncomputable abbrev xy (p q : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 p + Finsupp.single 1 q

lemma xy_eta (d : Fin 2 →₀ ℕ) : xy (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp [xy]

/-- Substituting `x ↦ Xτ`, `y ↦ τ`, to read off homogeneous components. -/
noncomputable def homog : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] (ℝ[X])[X] :=
  MvPolynomial.aeval ![C X * X, X]

lemma coeff_homog (g : MvPolynomial (Fin 2) ℝ) (n p : ℕ) :
    ((homog g).coeff n).coeff p = if p ≤ n then g.coeff (xy p (n - p)) else 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial d r =>
    have h : homog (MvPolynomial.monomial d r) = C (C r * X ^ d 0) * X ^ (d 0 + d 1) := by
      rw [homog, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (algebraMap ℝ (ℝ[X])[X]) r = C (C r) from rfl, C_mul, C_pow, mul_pow, pow_add]
      ring
    rw [h, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    have hiff : p ≤ n → (d = xy p (n - p) ↔ n = d 0 + d 1 ∧ p = d 0) := by
      intro hp
      constructor
      · intro e
        rw [e]
        simp [xy]
        omega
      · rintro ⟨h1, h2⟩
        conv_lhs => rw [← xy_eta d]
        rw [h2, h1, Nat.add_sub_cancel_left]
    by_cases hn : n = d 0 + d 1
    · rw [ite_eq_left hn, coeff_C_mul_X_pow]
      by_cases hp : p ≤ n
      · rw [ite_eq_left hp]
        by_cases e : p = d 0
        · rw [ite_eq_left e, ite_eq_left ((hiff hp).2 ⟨hn, e⟩)]
        · rw [ite_eq_right e, ite_eq_right (fun h => e ((hiff hp).1 h).2)]
      · rw [ite_eq_right hp, ite_eq_right (by omega)]
    · rw [ite_eq_right hn, coeff_zero]
      split_ifs with hp e
      · exact absurd ((hiff hp).1 e).1 hn
      · rfl
      · rfl
  | add a b ha hb =>
    rw [map_add, coeff_add, coeff_add, ha, hb, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> simp

/-- The dehomogenised top part of `f`. -/
noncomputable def topPoly (k ℓ : ℕ) : ℝ[X] :=
  (∏ m ∈ range (k / 2),
    (X ^ 2 - C (2 * Real.cos (tval k m * Real.pi / ℓ)) * X + 1)) *
      (if Odd k then X - 1 else 1)

lemma homog_quad (ℓ : ℕ) (t : ℤ) :
    homog (quad ℓ t) = C (X ^ 2 - C (2 * Real.cos (t * Real.pi / ℓ)) * X + 1) * X ^ 2
      - C (C (Real.sin (t * Real.pi / ℓ) ^ 2)) := by
  have hC : ∀ r : ℝ, homog (MvPolynomial.C r) = C (C r) := fun r => by
    rw [homog, MvPolynomial.aeval_C]; rfl
  have h0 : homog (MvPolynomial.X 0) = C X * X := by simp [homog]
  have h1 : homog (MvPolynomial.X 1) = X := by simp [homog]
  unfold quad
  simp only [map_add, map_sub, map_mul, map_pow, map_one, hC, h0, h1]
  ring

lemma homog_fpoly (k ℓ : ℕ) :
    (homog (fpoly k ℓ)).natDegree ≤ k ∧ (homog (fpoly k ℓ)).coeff k = topPoly k ℓ := by
  set P := ∏ m ∈ range (k / 2), homog (quad ℓ (tval k m)) with hP
  set R : (ℝ[X])[X] := homog (if Odd k then MvPolynomial.X 0 - MvPolynomial.X 1 else 1) with hR
  have hq : ∀ t, (homog (quad ℓ t)).natDegree ≤ 2 := by
    intro t
    rw [homog_quad]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) ?_)
    simp
  have hPd : P.natDegree ≤ (range (k / 2)).card * 2 := by
    refine (natDegree_prod_le _ _).trans ?_
    exact sum_le_card_nsmul _ _ _ (fun m _ => hq _)
  have hPc : P.coeff ((range (k / 2)).card * 2)
      = ∏ m ∈ range (k / 2), (X ^ 2 - C (2 * Real.cos (tval k m * Real.pi / ℓ)) * X + 1) := by
    rw [hP, coeff_prod_of_natDegree_le _ _ _ (fun m _ => hq _)]
    refine prod_congr rfl fun m _ => ?_
    rw [homog_quad, coeff_sub, coeff_C_mul_X_pow, coeff_C, ite_eq_left rfl, ite_eq_right two_ne_zero,
      sub_zero]
  have hRd : R.natDegree ≤ k % 2 ∧ R.coeff (k % 2) = if Odd k then X - 1 else 1 := by
    rw [hR]
    rcases Nat.even_or_odd k with h | h
    · simp [Nat.not_odd_iff_even.2 h, Nat.even_iff.1 h]
    · have : homog (MvPolynomial.X 0 - MvPolynomial.X 1) = C (X - 1) * X := by
        rw [map_sub, C_sub, C_1, sub_mul, one_mul]
        simp [homog]
      rw [ite_eq_left h, ite_eq_left h, this, Nat.odd_iff.1 h, coeff_C_mul_X, ite_eq_left rfl]
      exact ⟨natDegree_C_mul_le _ _ |>.trans natDegree_X_le, rfl⟩
  have hk : (range (k / 2)).card * 2 + k % 2 = k := by
    rw [card_range]
    omega
  have hf : homog (fpoly k ℓ) = P * R := by rw [fpoly, map_mul, map_prod]
  rw [hf]
  constructor
  · exact natDegree_mul_le.trans ((add_le_add hPd hRd.1).trans hk.le)
  · conv_lhs => rw [← hk]
    rw [coeff_mul_add_eq_of_natDegree_le hPd hRd.1, hPc, hRd.2, topPoly]

lemma fpoly_degree (k ℓ : ℕ) (d : Fin 2 →₀ ℕ) (hd : d ∈ (fpoly k ℓ).support) :
    d 0 + d 1 ≤ k := by
  have h := coeff_homog (fpoly k ℓ) (d 0 + d 1) (d 0)
  rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, xy_eta] at h
  rw [MvPolynomial.mem_support_iff] at hd
  refine le_trans (le_natDegree_of_ne_zero fun h0 => hd ?_) (homog_fpoly k ℓ).1
  rw [← h, h0, coeff_zero]

lemma coeff_fpoly_top (k ℓ p : ℕ) (hp : p ≤ k) :
    (fpoly k ℓ).coeff (xy p (k - p)) = (topPoly k ℓ).coeff p := by
  have h := coeff_homog (fpoly k ℓ) k p
  rw [(homog_fpoly k ℓ).2, ite_eq_left hp] at h
  exact h.symm

/-- Coefficients of `∏_{m<k} (X - ω^m)` do not vanish when `ω` has order larger than `k`. -/
lemma coeff_qprod_ne_zero (ω : ℂ) (hω : ω ≠ 0) (k : ℕ) (h1 : ∀ j, 0 < j → j ≤ k → ω ^ j ≠ 1)
    (p : ℕ) (hp : p ≤ k) : (∏ m ∈ range k, (X - C (ω ^ m))).coeff p ≠ 0 := by
  set R := ∏ m ∈ range k, (X - C (ω ^ m)) with hR
  have hdeg : R.natDegree = k := by
    rw [hR, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  have hmon : R.Monic := monic_prod_X_sub_C _ _
  induction hp using Nat.decreasingInduction with
  | self =>
    have := hmon.coeff_natDegree
    rw [hdeg] at this
    rw [this]
    exact one_ne_zero
  | of_succ q hq ih =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hid : (X - C (ω ^ n)) * R.comp (C ω * X) = C (ω ^ n) * ((C ω * X - 1) * R) := by
      have hc : R.comp (C ω * X)
          = C (ω ^ n) * (∏ m ∈ range n, (X - C (ω ^ m))) * (C ω * X - 1) := by
        rw [hR, Polynomial.prod_comp, prod_range_succ']
        congr 1
        · rw [C_pow, ← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
          refine prod_congr rfl fun m _ => ?_
          rw [sub_comp, X_comp, C_comp, pow_succ', C_mul, mul_sub]
        · rw [sub_comp, X_comp, C_comp, pow_zero, C_1]
      have hR' : R = (∏ m ∈ range n, (X - C (ω ^ m))) * (X - C (ω ^ n)) := by
        rw [hR, prod_range_succ]
      rw [hc]
      conv_rhs => rw [hR']
      ring
    have h := congrArg (fun P : ℂ[X] => P.coeff (q + 1)) hid
    simp only [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, comp_C_mul_X_coeff, one_mul,
      mul_assoc] at h
    intro h0
    rw [h0] at h
    have hz : R.coeff (q + 1) * (ω ^ n * (ω ^ (q + 1) - 1)) = 0 := by
      linear_combination -h
    have h2 := h1 (q + 1) (by omega) (by omega)
    exact mul_ne_zero ih (mul_ne_zero (pow_ne_zero _ hω) (sub_ne_zero.2 h2)) hz

lemma map_topPoly (k ℓ : ℕ) :
    (topPoly k ℓ).map Complex.ofRealHom
      = ∏ m ∈ range k,
          (X - C (Complex.exp (tval k m * Real.pi / ℓ * Complex.I))) := by
  rw [prod_range_pair k (fun m => X - C (Complex.exp (tval k m * Real.pi / ℓ * Complex.I)))]
  unfold topPoly
  rw [Polynomial.map_mul, Polynomial.map_prod]
  congr 1
  · refine prod_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [tval_reflect k m (by omega)]
    set θ : ℝ := tval k m * Real.pi / ℓ with hθ
    have e1 : (tval k m : ℂ) * Real.pi / ℓ * Complex.I = θ * Complex.I := by
      rw [hθ]; push_cast; ring
    have e2 : ((-tval k m : ℤ) : ℂ) * Real.pi / ℓ * Complex.I = -(θ : ℂ) * Complex.I := by
      rw [hθ]; push_cast; ring
    rw [e1, e2]
    have hsum : Complex.exp (θ * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)
        = ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos]
    have hprod : Complex.exp (θ * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      ring_nf
      exact Complex.exp_zero
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_one, map_X, map_C, Complex.ofRealHom_eq_coe]
    rw [← hsum, C_add]
    have hprod' : C (Complex.exp (θ * Complex.I)) * C (Complex.exp (-(θ : ℂ) * Complex.I))
        = (1 : ℂ[X]) := by rw [← C_mul, hprod, C_1]
    linear_combination -hprod'
  · split_ifs with h
    · have : tval k (k / 2) = 0 := by
        have := Nat.odd_iff.1 h
        unfold tval
        omega
      simp [this]
    · simp

/-- **Lemma 2.** Every coefficient of `x^p y^(k-p)` in `f` is nonzero. -/
theorem lemma2 (k ℓ p : ℕ) (hkℓ : k < ℓ) (hp : p ≤ k) :
    (fpoly k ℓ).coeff (xy p (k - p)) ≠ 0 := by
  have hℓ : ℓ ≠ 0 := by omega
  rw [coeff_fpoly_top k ℓ p hp]
  intro h0
  set ζ : ℂ := Complex.exp (Real.pi / ℓ * Complex.I) with hζ
  set ω : ℂ := ζ ^ 2 with hω
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hprim : IsPrimitiveRoot ω ℓ := by
    have : ω = Complex.exp (2 * Real.pi * Complex.I / ℓ) := by
      rw [hω, hζ, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [this]
    exact Complex.isPrimitiveRoot_exp ℓ hℓ
  set a : ℂ := (ζ ^ (k - 1))⁻¹ with ha
  have ha0 : a ≠ 0 := inv_ne_zero (pow_ne_zero _ hζ0)
  have hroot : ∀ m < k,
      Complex.exp (tval k (k - 1 - m) * Real.pi / ℓ * Complex.I) = a * ω ^ m := by
    intro m hm
    have e : (tval k (k - 1 - m) : ℂ) = 2 * m - ((k - 1 : ℕ) : ℂ) := by
      have : tval k (k - 1 - m) = 2 * m - ((k - 1 : ℕ) : ℤ) := by unfold tval; omega
      rw [this]; push_cast; ring
    rw [ha, hω, ← pow_mul, hζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      ← Complex.exp_add, e]
    congr 1
    push_cast
    ring
  have hfac : (topPoly k ℓ).map Complex.ofRealHom
      = C (a ^ k) * (∏ m ∈ range k, (X - C (ω ^ m))).comp (C a⁻¹ * X) := by
    rw [map_topPoly, ← prod_range_reflect, Polynomial.prod_comp, C_pow]
    conv_rhs => rw [← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [hroot m hm, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ ha0, C_1, one_mul, C_mul]
  have h := congrArg (fun P : ℂ[X] => P.coeff p) hfac
  simp only [coeff_map, h0, map_zero, coeff_C_mul, comp_C_mul_X_coeff] at h
  have := coeff_qprod_ne_zero ω (pow_ne_zero _ hζ0) k
    (fun j hj hjk => hprim.pow_ne_one_of_pos_of_lt hj.ne' (by omega)) p hp
  exact mul_ne_zero (pow_ne_zero _ ha0) (mul_ne_zero this (pow_ne_zero _ (inv_ne_zero ha0)))
    h.symm

/-! ## Divided differences and Lemma 3 -/

/-- The divided difference `[X]h`. -/
noncomputable def dd (X : Finset ℝ) (h : ℝ → ℝ) : ℝ := ∑ x ∈ X, h x / ∏ y ∈ X.erase x, (x - y)

lemma dd_sum {ι : Type*} (X : Finset ℝ) (s : Finset ι) (c : ι → ℝ) (h : ι → ℝ → ℝ) :
    dd X (fun x => ∑ i ∈ s, c i * h i x) = ∑ i ∈ s, c i * dd X (h i) := by
  unfold dd
  simp only [sum_div, mul_sum, mul_div_assoc]
  exact sum_comm

lemma dd_eq_coeff (s : Finset ℝ) (P : ℝ[X]) (h : P.natDegree < s.card) :
    dd s (fun x => P.eval x) = P.coeff (s.card - 1) :=
  (Lagrange.coeff_eq_sum (v := id) Function.injective_id.injOn
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h))).symm

lemma dd_pow (s : Finset ℝ) (a : ℕ) (h : a < s.card) :
    dd s (fun x => x ^ a) = if a = s.card - 1 then 1 else 0 := by
  have := dd_eq_coeff s (X ^ a) (by rwa [natDegree_X_pow])
  simp only [eval_pow, eval_X, coeff_X_pow] at this
  rw [this]
  simp only [eq_comm]

/-- `[X]x^(a+1) = z [X]x^a + [X \ z]x^a`. -/
lemma dd_rec (s : Finset ℝ) (z : ℝ) (hz : z ∈ s) (a : ℕ) :
    dd s (fun x => x ^ (a + 1)) = z * dd s (fun x => x ^ a) + dd (s.erase z) (fun x => x ^ a) := by
  have hne : ∀ x ∈ s, ∏ y ∈ s.erase x, (x - y) ≠ 0 := fun x _ =>
    prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 (ne_of_mem_erase hy).symm
  have key : dd s (fun x => x ^ (a + 1)) - z * dd s (fun x => x ^ a)
      = dd (s.erase z) (fun x => x ^ a) := by
    unfold dd
    rw [mul_sum, ← sum_sub_distrib, ← sum_erase_add _ _ hz]
    have h0 : z ^ (a + 1) / ∏ y ∈ s.erase z, (z - y)
        - z * (z ^ a / ∏ y ∈ s.erase z, (z - y)) = 0 := by ring
    rw [h0, add_zero]
    refine sum_congr rfl fun x hx => ?_
    have hxz : x ≠ z := ne_of_mem_erase hx
    have hzmem : z ∈ s.erase x := mem_erase.2 ⟨hxz.symm, hz⟩
    have hsplit : ∏ y ∈ s.erase x, (x - y) = (x - z) * ∏ y ∈ (s.erase z).erase x, (x - y) := by
      rw [erase_right_comm, mul_prod_erase (s.erase x) (fun y => x - y) hzmem]
    have h1 : x - z ≠ 0 := sub_ne_zero.2 hxz
    have h2 : ∏ y ∈ (s.erase z).erase x, (x - y) ≠ 0 :=
      prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 (ne_of_mem_erase hy).symm
    rw [hsplit]
    field_simp
    ring
  linear_combination key

lemma fval_eq_sum (k ℓ : ℕ) (x y : ℝ) :
    fval k ℓ x y = ∑ d ∈ (fpoly k ℓ).support, (fpoly k ℓ).coeff d * (x ^ d 0 * y ^ d 1) := by
  rw [fval, MvPolynomial.eval_eq']
  simp [Fin.prod_univ_two]

lemma dd_dd_fval (k ℓ : ℕ) (s t : Finset ℝ) :
    dd s (fun x => dd t (fun y => fval k ℓ x y))
      = ∑ d ∈ (fpoly k ℓ).support, (fpoly k ℓ).coeff d *
          (dd s (fun x => x ^ d 0) * dd t (fun y => y ^ d 1)) := by
  have h1 : ∀ x, dd t (fun y => fval k ℓ x y)
      = ∑ d ∈ (fpoly k ℓ).support, ((fpoly k ℓ).coeff d * dd t (fun y => y ^ d 1)) * x ^ d 0 := by
    intro x
    have : (fun y => fval k ℓ x y)
        = fun y => ∑ d ∈ (fpoly k ℓ).support, ((fpoly k ℓ).coeff d * x ^ d 0) * y ^ d 1 := by
      funext y
      rw [fval_eq_sum]
      exact sum_congr rfl fun d _ => by ring
    rw [this, dd_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [funext h1, dd_sum]
  exact sum_congr rfl fun d _ => by ring

/-- A nonzero polynomial of degree in `[q, |Λ|)` has a nonvanishing divided difference on some
`q+1` points of `Λ`. -/
lemma exists_dd_ne_zero (L : Finset ℝ) (g : ℝ[X]) (q : ℕ) (hg : g ≠ 0) (hq : q ≤ g.natDegree)
    (hL : g.natDegree < L.card) :
    ∃ Y ⊆ L, Y.card = q + 1 ∧ dd Y (fun y => g.eval y) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Z, hZL, hZ⟩ := exists_subset_card_eq (show q ≤ L.card by omega)
  have hZinj : Set.InjOn (id : ℝ → ℝ) Z := Function.injective_id.injOn
  set I := Lagrange.interpolate Z id (fun x => g.eval x) with hI
  have hIdeg : I.degree < (q : WithBot ℕ) := by
    have := Lagrange.degree_interpolate_lt (fun x => g.eval x) hZinj
    rwa [hZ] at this
  have hagree : ∀ z ∈ L, g.eval z = I.eval z := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · exact (Lagrange.eval_interpolate_at_node (fun x => g.eval x) hZinj hzZ).symm
    set Y := insert z Z with hY
    have hYc : Y.card = q + 1 := by rw [hY, card_insert_of_notMem hzZ, hZ]
    have hYinj : Set.InjOn (id : ℝ → ℝ) Y := Function.injective_id.injOn
    set J := Lagrange.interpolate Y id (fun x => g.eval x) with hJ
    have hJdeg : J.degree < (Y.card : WithBot ℕ) :=
      Lagrange.degree_interpolate_lt (fun x => g.eval x) hYinj
    have hJe : ∀ y ∈ Y, J.eval y = g.eval y := fun y hy =>
      Lagrange.eval_interpolate_at_node (fun x => g.eval x) hYinj hy
    have h0 : J.coeff q = 0 := by
      have h1 := Lagrange.coeff_eq_sum (v := id) hYinj hJdeg
      rw [hYc, Nat.add_sub_cancel] at h1
      rw [h1]
      have h2 := hcon Y (insert_subset hz hZL) hYc
      rw [dd] at h2
      refine Eq.trans ?_ h2
      exact sum_congr rfl fun y hy => by simp only [id]; rw [hJe y hy]
    have hJq : J.degree < (q : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hm'
      · exact h0
      · apply coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le hJdeg ?_
        rw [hYc]
        exact_mod_cast Nat.succ_le_of_lt hm'
    have hJI : J = I := by
      refine eq_of_degrees_lt_of_eval_finset_eq Z ?_ ?_ ?_
      · rwa [hZ]
      · rwa [hZ]
      · intro y hy
        rw [hJe y (mem_insert_of_mem hy)]
        exact (Lagrange.eval_interpolate_at_node (fun x => g.eval x) hZinj hy).symm
    rw [← hJI, hJe z (mem_insert_self _ _)]
  have hgI : g = I := by
    refine eq_of_degrees_lt_of_eval_finset_eq L ?_ ?_ hagree
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hL)
    · exact lt_of_lt_of_le hIdeg (by exact_mod_cast (show q ≤ L.card by omega))
  have : g.natDegree < q := by
    rw [natDegree_lt_iff_degree_lt hg]
    rwa [hgI]
  omega

/-- **Lemma 3.** For every `X ⊆ Λ'` with `p+1` elements there is `Y ⊆ Λ` with `q+1` elements
such that `[X]_x [Y]_y f ≠ 0`. -/
theorem lemma3 (k ℓ b p q : ℕ) (hkℓ : k < ℓ) (hpq : p + q ≤ k)
    (s : Finset ℝ) (_hs : s ⊆ lamSet ℓ b) (hsc : s.card = p + 1) :
    ∃ t ⊆ lamSet ℓ ℓ, t.card = q + 1 ∧ dd s (fun x => dd t (fun y => fval k ℓ x y)) ≠ 0 := by
  set g : ℝ[X] := ∑ d ∈ (fpoly k ℓ).support,
    C ((fpoly k ℓ).coeff d * dd s (fun x => x ^ d 0)) * X ^ d 1 with hg
  have hzero : ∀ a, a < p → dd s (fun x => x ^ a) = 0 := by
    intro a ha
    rw [dd_pow s a (by omega), ite_eq_right (by omega)]
  have hcoeff : ∀ m, k - p ≤ m →
      g.coeff m = if m = k - p then (fpoly k ℓ).coeff (xy p (k - p)) else 0 := by
    intro m hm
    have hterm : ∀ d ∈ (fpoly k ℓ).support,
        (C ((fpoly k ℓ).coeff d * dd s (fun x => x ^ d 0)) * X ^ d 1).coeff m
          = if d = xy p (k - p) ∧ m = k - p then (fpoly k ℓ).coeff d else 0 := by
      intro d hd
      have hdk := fpoly_degree k ℓ d hd
      rw [coeff_C_mul_X_pow]
      by_cases h : m = d 1
      · rw [ite_eq_left h]
        rcases lt_or_ge (d 0) p with h0 | h0
        · rw [hzero _ h0, mul_zero, ite_eq_right]
          rintro ⟨rfl, _⟩
          simp [xy] at h0
        · have e0 : d 0 = p := by omega
          have e1 : d 1 = k - p := by omega
          have e : d = xy p (k - p) := (xy_eta d).symm.trans (by rw [e0, e1])
          rw [ite_eq_left ⟨e, by omega⟩, e0, dd_pow s p (by omega), ite_eq_left (by omega), mul_one]
      · rw [ite_eq_right h, ite_eq_right]
        rintro ⟨rfl, h'⟩
        simp [xy] at h
        omega
    rw [hg, finsetSum_coeff, sum_congr rfl hterm]
    by_cases h : m = k - p
    · rw [ite_eq_left h]
      simp only [h, and_true]
      rw [sum_ite_eq']
      split_ifs with h'
      · rfl
      · exact (MvPolynomial.notMem_support_iff.1 h').symm
    · simp [h]
  have htop : g.coeff (k - p) ≠ 0 := by
    rw [hcoeff _ le_rfl, ite_eq_left rfl]
    exact lemma2 k ℓ p hkℓ (by omega)
  have hg0 : g ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have hdeg : g.natDegree = k - p := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
      (le_natDegree_of_ne_zero htop)
    rw [hcoeff m hm.le, ite_eq_right (by omega)]
  obtain ⟨t, ht, htc, htne⟩ := exists_dd_ne_zero (lamSet ℓ ℓ) g q hg0 (by omega)
    (by rw [hdeg, lamSet_card le_rfl]; omega)
  refine ⟨t, ht, htc, fun h => htne ?_⟩
  rw [← h, dd_dd_fval]
  have : (fun y => g.eval y) = fun y => ∑ d ∈ (fpoly k ℓ).support,
      ((fpoly k ℓ).coeff d * dd s (fun x => x ^ d 0)) * y ^ d 1 := by
    funext y
    simp [hg, eval_finsetSum]
  rw [this, dd_sum]
  exact sum_congr rfl fun d _ => by ring

/-! ## Jacobi matrices -/

/-- A Jacobi matrix: real symmetric tridiagonal with positive entries next to the diagonal. -/
def IsJacobi {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  J.IsSymm ∧ (∀ i j : Fin n, i.val + 1 < j.val → J i j = 0) ∧
    (∀ i j : Fin n, i.val + 1 = j.val → 0 < J i j)

/-- The monic polynomial with roots `μ`. -/
noncomputable def specPoly {n : ℕ} (μ : Fin n → ℝ) : ℝ[X] := ∏ r, (X - C (μ r))

/-- Rows of an orthogonal matrix diagonalising a symmetric matrix with simple spectrum, built
from any choice of eigenvectors. -/
lemma diag_of_eigenvectors {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm)
    {μ : Fin n → ℝ} (hμ : Function.Injective μ) (w : Fin n → Fin n → ℝ) (hw : ∀ r, w r ≠ 0)
    (he : ∀ r, J *ᵥ w r = μ r • w r) :
    ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      (∀ r j, Q r j = (Real.sqrt (w r ⬝ᵥ w r))⁻¹ * w r j) →
      Q * Qᵀ = 1 ∧ Q * J = diagonal μ * Q := by
  intro Q hQ
  have horth : ∀ r s, r ≠ s → w r ⬝ᵥ w s = 0 := by
    intro r s hrs
    have h1 : w r ⬝ᵥ (J *ᵥ w s) = μ s * (w r ⬝ᵥ w s) := by
      rw [he, dotProduct_smul, smul_eq_mul]
    have h2 : w r ⬝ᵥ (J *ᵥ w s) = μ r * (w r ⬝ᵥ w s) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hJ.eq, he, smul_dotProduct, smul_eq_mul]
    have h3 : (μ r - μ s) * (w r ⬝ᵥ w s) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (hμ.ne hrs))
  have hpos : ∀ r, 0 < w r ⬝ᵥ w r := fun r => by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h => hw r ?_
    exact dotProduct_self_eq_zero.1 h.symm
  have hQrow : ∀ r, Q r = (Real.sqrt (w r ⬝ᵥ w r))⁻¹ • w r := fun r => funext fun j => hQ r j
  constructor
  · ext r s
    rw [mul_apply']
    change Q r ⬝ᵥ Q s = _
    rw [hQrow, hQrow, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    by_cases h : r = s
    · subst h
      rw [one_apply_eq, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos r).le,
        inv_mul_cancel₀ (hpos r).ne']
    · rw [horth r s h, mul_zero, mul_zero, one_apply_ne h]
  · ext r j
    rw [diagonal_mul, mul_apply']
    change Q r ⬝ᵥ (fun i => J i j) = _
    have : (fun i => J i j) = J j := funext fun i => hJ.apply j i
    rw [this, dotProduct_comm, hQrow, dotProduct_smul]
    have := congrFun (he r) j
    rw [show J j ⬝ᵥ w r = (J *ᵥ w r) j from rfl, this]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma exists_eigenvector {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hc : J.charpoly = specPoly μ) (r : Fin n) : ∃ w ≠ 0, J *ᵥ w = μ r • w := by
  have h0 : (scalar (Fin n) (μ r) - J).det = 0 := by
    rw [← eval_charpoly, hc, specPoly, eval_prod]
    exact prod_eq_zero (mem_univ r) (by simp)
  obtain ⟨w, hw, h⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine ⟨w, hw, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h
  rw [← h]
  ext i
  simp [mulVec_diagonal]

lemma symm_diagonalize {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsSymm)
    {μ : Fin n → ℝ} (hμ : Function.Injective μ) (hc : J.charpoly = specPoly μ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 ∧ J = Qᵀ * diagonal μ * Q := by
  choose w hw he using fun r => exists_eigenvector hc r
  set Q : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r j => (Real.sqrt (w r ⬝ᵥ w r))⁻¹ * w r j with hQ
  obtain ⟨h1, h2⟩ := diag_of_eigenvectors hJ hμ w hw he Q (fun r j => rfl)
  refine ⟨Q, h1, ?_⟩
  rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, mul_eq_one_comm.1 h1, Matrix.one_mul]

lemma charpoly_conj {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) (μ : Fin n → ℝ) :
    (Qᵀ * diagonal μ * Q).charpoly = specPoly μ := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul, charpoly_diagonal, specPoly]

/-! ### Lemma 4: the analytic family of Jacobi matrices -/

section Family

open InnerProductSpace

variable {n : ℕ} (μ : Fin n → ℝ)

/-- The Krylov vectors `D^j u`. -/
noncomputable def krylov (u : Fin n → ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun r => μ r ^ j.val * u r)

/-- Their Gram–Schmidt normalisation. -/
noncomputable def qvec (u : Fin n → ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  gramSchmidtNormed ℝ (krylov μ u) j

/-- `T(u) = Q(u)ᵀ D Q(u)`. -/
noncomputable def Tmat (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ r, qvec μ u i r * μ r * qvec μ u j r

/-- The positive orthant. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {u | ∀ i, 0 < u i}

/-- Multiplication by `D`. -/
noncomputable def Dmap : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun r => μ r * x r)
  map_add' x y := by ext r; simp [mul_add]
  map_smul' c x := by ext r; simp [mul_left_comm]

lemma krylov_succ (u : Fin n → ℝ) (i j : Fin n) (h : i.val + 1 = j.val) :
    Dmap μ (krylov μ u i) = krylov μ u j := by
  ext r
  simp [Dmap, krylov, ← h, pow_succ', mul_assoc]

variable {μ}

lemma krylov_independent (hμ : Function.Injective μ) {u : Fin n → ℝ} (hu : ∀ r, u r ≠ 0) :
    LinearIndependent ℝ (krylov μ u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : (vandermonde μ) *ᵥ c = 0 := by
    funext r
    have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x r) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, krylov,
      smul_eq_mul, PiLp.zero_apply] at this
    have h2 : (∑ j, μ r ^ j.val * c j) * u r = 0 := by
      rw [sum_mul]
      refine Eq.trans (sum_congr rfl fun j _ => ?_) this
      ring
    exact (mul_eq_zero.1 h2).resolve_right (hu r)
  have hdet : (vandermonde μ).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hμ
  have := eq_zero_of_mulVec_eq_zero hdet h0
  exact fun i => congrFun this i

lemma qvec_orthonormal (hμ : Function.Injective μ) {u : Fin n → ℝ} (hu : u ∈ orthant n) :
    Orthonormal ℝ (qvec μ u) :=
  gramSchmidtNormed_orthonormal (krylov_independent hμ fun r => (hu r).ne')

lemma inner_eq_sum (x y : EuclideanSpace ℝ (Fin n)) : inner ℝ x y = ∑ r, x r * y r := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun r _ => by simp [mul_comm]

lemma Tmat_inner (u : Fin n → ℝ) (i j : Fin n) :
    Tmat μ u i j = inner ℝ (qvec μ u i) (Dmap μ (qvec μ u j)) := by
  rw [inner_eq_sum]
  simp only [Tmat, of_apply]
  exact sum_congr rfl fun r _ => by simp [Dmap, mul_assoc]

lemma Tmat_symm (u : Fin n → ℝ) : (Tmat μ u).IsSymm :=
  IsSymm.ext fun i j => by
    simp only [Tmat, of_apply]
    exact sum_congr rfl fun r _ => by ring

/-- `Q(u)`, with rows indexed by the eigenvalues. -/
noncomputable def Qmat (μ : Fin n → ℝ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r j => qvec μ u j r

lemma Tmat_eq (u : Fin n → ℝ) : Tmat μ u = (Qmat μ u)ᵀ * diagonal μ * Qmat μ u := by
  ext i j
  rw [mul_apply]
  simp only [Tmat, Qmat, mul_diagonal, transpose_apply, of_apply]

lemma Qmat_orth (hμ : Function.Injective μ) {u : Fin n → ℝ} (hu : u ∈ orthant n) :
    Qmat μ u * (Qmat μ u)ᵀ = 1 := by
  refine mul_eq_one_comm.1 ?_
  ext i j
  rw [mul_apply, one_apply]
  have := orthonormal_iff_ite.1 (qvec_orthonormal hμ hu) i j
  rw [inner_eq_sum] at this
  exact this

lemma span_qvec (u : Fin n → ℝ) (s : Set (Fin n)) :
    Submodule.span ℝ (qvec μ u '' s) = Submodule.span ℝ (gramSchmidt ℝ (krylov μ u) '' s) :=
  span_gramSchmidtNormed _ _

lemma Tmat_jacobi (hμ : Function.Injective μ) {u : Fin n → ℝ} (hu : u ∈ orthant n) :
    IsJacobi (Tmat μ u) := by
  have hli := krylov_independent hμ (fun r => (hu r).ne')
  have hq := qvec_orthonormal hμ hu
  refine ⟨Tmat_symm u, ?_⟩
  have hD : ∀ j j' : Fin n, j.val + 1 = j'.val →
      (Submodule.span ℝ (krylov μ u '' Set.Iic j)).map (Dmap μ)
        ≤ Submodule.span ℝ (krylov μ u '' Set.Iic j') := by
    intro j j' h
    rw [Submodule.map_span_le]
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_Iic, Fin.le_def] at hi
    have hi' : i.val + 1 < n := by omega
    rw [krylov_succ μ u i ⟨i.val + 1, hi'⟩ rfl]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    simp only [Set.mem_Iic, Fin.le_def]
    omega
  have hmem : ∀ j : Fin n, qvec μ u j ∈ Submodule.span ℝ (krylov μ u '' Set.Iic j) := by
    intro j
    rw [← span_gramSchmidt_Iic ℝ (krylov μ u) j, ← span_qvec]
    exact Submodule.subset_span ⟨j, Set.self_mem_Iic, rfl⟩
  have horth : ∀ (i j : Fin n), j < i → ∀ x ∈ Submodule.span ℝ (krylov μ u '' Set.Iic j),
      inner ℝ (qvec μ u i) x = 0 := by
    intro i j hij x hx
    rw [← span_gramSchmidt_Iic ℝ (krylov μ u) j, ← span_qvec] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, hm, rfl⟩ := hy
      exact hq.2 ((lt_of_le_of_lt hm hij).ne')
    | zero => exact inner_zero_right _
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  have zero : ∀ i j : Fin n, j.val + 1 < i.val → Tmat μ u i j = 0 := by
    intro i j h
    have hj' : j.val + 1 < n := by omega
    rw [Tmat_inner]
    refine horth i ⟨j.val + 1, hj'⟩ (Fin.lt_def.2 h) _ ?_
    exact hD j _ rfl (Submodule.mem_map_of_mem (hmem j))
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · rw [← (Tmat_symm (μ := μ) u).apply i j]
    exact zero j i h
  · rw [← (Tmat_symm (μ := μ) u).apply i j, Tmat_inner]
    set g := gramSchmidt ℝ (krylov μ u) with hg
    have hg0 : ∀ m, g m ≠ 0 := fun m => gramSchmidt_ne_zero m hli
    have hqg : ∀ m, qvec μ u m = ‖g m‖⁻¹ • g m := fun m => rfl
    have hperp : ∀ m : Fin n, ∀ x ∈ Submodule.span ℝ (krylov μ u '' Set.Iio m),
        inner ℝ (g m) x = 0 := by
      intro m x hx
      rw [← span_gramSchmidt_Iio ℝ (krylov μ u) m] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        exact gramSchmidt_orthogonal ℝ _ (ne_of_gt ha)
      | zero => exact inner_zero_right _
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
    have hsub : ∀ m, krylov μ u m - g m ∈ Submodule.span ℝ (krylov μ u '' Set.Iio m) := by
      intro m
      rw [← span_gramSchmidt_Iio ℝ (krylov μ u) m, hg, gramSchmidt_def, sub_sub_cancel]
      refine Submodule.sum_mem _ fun a ha => ?_
      rw [Submodule.starProjection_singleton]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Finset.mem_Iio.1 ha, rfl⟩)
    have hle : Submodule.span ℝ (krylov μ u '' Set.Iio i)
        ≤ Submodule.span ℝ (krylov μ u '' Set.Iic i) :=
      Submodule.span_mono (Set.image_mono Set.Iio_subset_Iic_self)
    have hIic : Set.Iio j = Set.Iic i := by
      ext a
      simp only [Set.mem_Iio, Set.mem_Iic, Fin.lt_def, Fin.le_def]
      omega
    have key : inner ℝ (g j) (Dmap μ (g i)) = inner ℝ (g j) (g j) := by
      have h1 : Dmap μ (g i) = krylov μ u j - Dmap μ (krylov μ u i - g i) := by
        rw [map_sub, krylov_succ μ u i j h, sub_sub_cancel]
      have h2 : inner ℝ (g j) (Dmap μ (krylov μ u i - g i)) = 0 := by
        refine hperp j _ ?_
        rw [hIic]
        refine (?_ : (Submodule.span ℝ (krylov μ u '' Set.Iio i)).map (Dmap μ) ≤ _)
          (Submodule.mem_map_of_mem (hsub i))
        rw [Submodule.map_span_le]
        rintro _ ⟨a, ha, rfl⟩
        simp only [Set.mem_Iio, Fin.lt_def] at ha
        have ha' : a.val + 1 < n := by omega
        rw [krylov_succ μ u a ⟨a.val + 1, ha'⟩ rfl]
        refine Submodule.subset_span ⟨_, ?_, rfl⟩
        simp only [Set.mem_Iic, Fin.le_def]
        omega
      have h3 : inner ℝ (g j) (krylov μ u j) = inner ℝ (g j) (g j) := by
        have := hperp j _ (hsub j)
        rw [inner_sub_right, sub_eq_zero] at this
        exact this
      rw [h1, inner_sub_right, h2, sub_zero, h3]
    rw [hqg, hqg, map_smul, inner_smul_left, inner_smul_right, key]
    have hpos : ∀ m, 0 < ‖g m‖⁻¹ := fun m => inv_pos.2 (norm_pos_iff.2 (hg0 m))
    exact mul_pos (by simpa using hpos j) (mul_pos (hpos i) (real_inner_self_pos.2 (hg0 j)))

lemma Tmat_charpoly (hμ : Function.Injective μ) {u : Fin n → ℝ} (hu : u ∈ orthant n) :
    (Tmat μ u).charpoly = specPoly μ := by
  rw [Tmat_eq]
  exact charpoly_conj (Qmat_orth hμ hu) μ

lemma analytic_coord (r : Fin n) (u : Fin n → ℝ) : AnalyticAt ℝ (fun v : Fin n → ℝ => v r) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).analyticAt u

lemma analytic_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (h : 0 < f x) : AnalyticAt ℝ (fun y => Real.sqrt (f y)) x := by
  have h2 : AnalyticAt ℝ (fun y => Real.log (f y)) x := (analyticAt_log h).comp hf
  have h3 : AnalyticAt ℝ (fun y => Real.log (f y) * 2⁻¹) x := h2.fun_mul analyticAt_const
  have h1 : AnalyticAt ℝ (fun y => Real.exp (Real.log (f y) * 2⁻¹)) x := analyticAt_rexp.comp h3
  refine h1.congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, one_div]

lemma analytic_qvec (hμ : Function.Injective μ) {u : Fin n → ℝ} (hu : u ∈ orthant n)
    (j r : Fin n) : AnalyticAt ℝ (fun v => qvec μ v j r) u := by
  have hli := krylov_independent hμ (fun r => (hu r).ne')
  have hne : ∀ m, 0 < ∑ s, gramSchmidt ℝ (krylov μ u) m s * gramSchmidt ℝ (krylov μ u) m s := by
    intro m
    rw [← inner_eq_sum]
    exact real_inner_self_pos.2 (gramSchmidt_ne_zero m hli)
  have hk : ∀ j r : Fin n, AnalyticAt ℝ (fun v => krylov μ v j r) u := fun j r =>
    analyticAt_const.fun_mul (analytic_coord r u)
  have hg : ∀ j r : Fin n, AnalyticAt ℝ (fun v => gramSchmidt ℝ (krylov μ v) j r) u := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro r
      have heq : (fun v => gramSchmidt ℝ (krylov μ v) j r) = fun v => krylov μ v j r -
          ∑ i ∈ Iio j,
            (∑ s, gramSchmidt ℝ (krylov μ v) i s * krylov μ v j s) /
              (∑ s, gramSchmidt ℝ (krylov μ v) i s * gramSchmidt ℝ (krylov μ v) i s) *
              gramSchmidt ℝ (krylov μ v) i r := by
        funext v
        rw [gramSchmidt_def]
        simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [Submodule.starProjection_singleton, PiLp.smul_apply, smul_eq_mul, inner_eq_sum,
          ← real_inner_self_eq_norm_sq, inner_eq_sum]
        rfl
      have hsum : ∀ (f g : (Fin n → ℝ) → Fin n → ℝ), (∀ s, AnalyticAt ℝ (fun v => f v s) u) →
          (∀ s, AnalyticAt ℝ (fun v => g v s) u) →
          AnalyticAt ℝ (fun v => ∑ s, f v s * g v s) u := fun f g hf hg =>
        Finset.analyticAt_fun_sum _ fun s _ => (hf s).fun_mul (hg s)
      have hterm : ∀ i ∈ Iio j, AnalyticAt ℝ (fun v =>
          (∑ s, gramSchmidt ℝ (krylov μ v) i s * krylov μ v j s) /
            (∑ s, gramSchmidt ℝ (krylov μ v) i s * gramSchmidt ℝ (krylov μ v) i s) *
            gramSchmidt ℝ (krylov μ v) i r) u := by
        intro i hi
        have hij := Finset.mem_Iio.1 hi
        have h1 := hsum (fun v s => gramSchmidt ℝ (krylov μ v) i s) (fun v s => krylov μ v j s)
          (ih i hij) (hk j)
        have h2 := hsum (fun v s => gramSchmidt ℝ (krylov μ v) i s)
          (fun v s => gramSchmidt ℝ (krylov μ v) i s) (ih i hij) (ih i hij)
        exact (h1.fun_div h2 (hne i).ne').fun_mul (ih i hij r)
      rw [heq]
      exact (hk j r).fun_sub (Finset.analyticAt_fun_sum _ hterm)
  have heq : (fun v => qvec μ v j r) = fun v =>
      (Real.sqrt (∑ s, gramSchmidt ℝ (krylov μ v) j s * gramSchmidt ℝ (krylov μ v) j s))⁻¹ *
        gramSchmidt ℝ (krylov μ v) j r := by
    funext v
    rw [← inner_eq_sum, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    simp [qvec, gramSchmidtNormed]
  rw [heq]
  refine AnalyticAt.fun_mul (AnalyticAt.fun_inv (analytic_sqrt ?_ (hne j))
    (Real.sqrt_ne_zero'.2 (hne j))) (hg j r)
  exact Finset.analyticAt_fun_sum _ fun s _ => (hg j s).fun_mul (hg j s)

lemma analytic_Tmat (hμ : Function.Injective μ) (i j : Fin n) :
    AnalyticOnNhd ℝ (fun u => Tmat μ u i j) (orthant n) := fun u hu => by
  simp only [Tmat, of_apply]
  exact Finset.analyticAt_fun_sum _ fun r _ =>
    ((analytic_qvec hμ hu i r).fun_mul analyticAt_const).fun_mul (analytic_qvec hμ hu j r)

/-- Every Jacobi matrix with spectrum `μ` is some `T(u)` with `u` positive. -/
lemma Tmat_surj (hμ : Function.Injective μ) (J : Matrix (Fin n) (Fin n) ℝ) (hJ : IsJacobi J)
    (hc : J.charpoly = specPoly μ) : ∃ u ∈ orthant n, Tmat μ u = J := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨0, fun i => i.elim0, by ext i; exact i.elim0⟩
  set z : Fin n := ⟨0, hn⟩ with hz
  have hfirst : ∀ (w : Fin n → ℝ) (r : Fin n), J *ᵥ w = μ r • w → w z = 0 → w = 0 := by
    intro w r he h0
    have key : ∀ m (i : Fin n), i.val = m → w i = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro i hi
        rcases Nat.eq_zero_or_pos m with hm | hm
        · have : i = z := Fin.ext (by simp [hz]; omega)
          rw [this, h0]
        set p : Fin n := ⟨m - 1, by omega⟩ with hp
        have hpv : p.val = m - 1 := rfl
        have hrow := congrFun he p
        rw [Pi.smul_apply, ih (m - 1) (by omega) p rfl, smul_zero] at hrow
        change ∑ j, J p j * w j = 0 at hrow
        rw [sum_eq_single i] at hrow
        · exact (mul_eq_zero.1 hrow).resolve_left (hJ.2.2 p i (by omega)).ne'
        · intro j _ hj
          have hjm : j.val ≠ m := fun h => hj (Fin.ext (by omega))
          rcases lt_or_gt_of_ne hjm with h | h
          · rw [ih j.val h j rfl, mul_zero]
          · rw [hJ.2.1 p j (by omega), zero_mul]
        · simp
    funext i
    exact key i.val i rfl
  choose w hw he using fun r => exists_eigenvector hc r
  have hwz : ∀ r, w r z ≠ 0 := fun r h => hw r (hfirst _ r (he r) h)
  -- change signs so that the first entries are positive
  set w' : Fin n → Fin n → ℝ := fun r => w r z • w r with hw'
  have hw'0 : ∀ r, w' r ≠ 0 := fun r => smul_ne_zero (hwz r) (hw r)
  have he' : ∀ r, J *ᵥ w' r = μ r • w' r := by
    intro r
    simp only [hw', mulVec_smul, he r]
    exact smul_comm _ _ _
  set Q : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r j => (Real.sqrt (w' r ⬝ᵥ w' r))⁻¹ * w' r j with hQ
  obtain ⟨hQo, hQJ⟩ := diag_of_eigenvectors hJ.1 hμ w' hw'0 he' Q (fun r j => rfl)
  set u : Fin n → ℝ := fun r => Q r z with hu
  have hupos : u ∈ orthant n := by
    intro r
    have h1 : 0 < w' r ⬝ᵥ w' r :=
      lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _)
        fun h => hw'0 r (dotProduct_self_eq_zero.1 h.symm)
    have h2 : 0 < w' r z := by
      simp only [hw', Pi.smul_apply, smul_eq_mul]
      exact mul_self_pos.2 (hwz r)
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 h1)) h2
  refine ⟨u, hupos, ?_⟩
  set col : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun r => Q r j) with hcol
  have horth : ∀ i j, inner ℝ (col i) (col j) = if i = j then 1 else 0 := by
    intro i j
    have h' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQo
    have := congrFun (congrFun h' i) j
    rw [mul_apply, one_apply] at this
    rw [inner_eq_sum]
    exact this
  have hDcol : ∀ j, Dmap μ (col j) = ∑ i, J i j • col i := by
    intro j
    ext r
    have := congrFun (congrFun hQJ r) j
    rw [mul_apply, diagonal_mul] at this
    simp only [Dmap, hcol, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← this]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hDlt : ∀ j j' : Fin n, j.val + 1 = j'.val →
      (Submodule.span ℝ (col '' Set.Iio j)).map (Dmap μ)
        ≤ Submodule.span ℝ (col '' Set.Iio j') := by
    intro j j' h
    rw [Submodule.map_span_le]
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_Iio, Fin.lt_def] at hi
    rw [hDcol]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : a.val < j'.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Fin.lt_def.2 ha, rfl⟩)
    · rw [← hJ.1.apply a i, hJ.2.1 i a (by omega), zero_smul]
      exact zero_mem _
  -- the Krylov vectors are triangular in the columns of `Q`
  have htri : ∀ m (j : Fin n), j.val = m → ∃ c : ℝ, 0 < c ∧
      krylov μ u j - c • col j ∈ Submodule.span ℝ (col '' Set.Iio j) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have : j = z := Fin.ext hj
      refine ⟨1, one_pos, ?_⟩
      have h : krylov μ u j = col j := by
        ext r
        simp [krylov, hcol, this, hz, hu]
      rw [h, one_smul, sub_self]
      exact zero_mem _
    | succ m ih =>
      intro j hj
      set p : Fin n := ⟨m, by omega⟩ with hp
      have hpj : p.val + 1 = j.val := by simp [hp, hj]
      obtain ⟨c, hc0, hmem⟩ := ih p rfl
      refine ⟨c * J j p, mul_pos hc0 (by
        rw [hJ.1.apply p j]; exact hJ.2.2 p j hpj), ?_⟩
      have h1 : krylov μ u j - (c * J j p) • col j
          = Dmap μ (krylov μ u p - c • col p) + c • (Dmap μ (col p) - J j p • col j) := by
        rw [map_sub, map_smul, krylov_succ μ u p j hpj, smul_sub, smul_smul]
        abel
      rw [h1]
      refine add_mem (hDlt p j hpj (Submodule.mem_map_of_mem hmem))
        (Submodule.smul_mem _ _ ?_)
      rw [hDcol, ← sum_erase_add _ _ (mem_univ j), add_sub_cancel_right]
      refine Submodule.sum_mem _ fun a ha => ?_
      have haj : a.val ≠ j.val := fun h => ne_of_mem_erase ha (Fin.ext h)
      rcases lt_or_gt_of_ne haj with h | h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Fin.lt_def.2 h, rfl⟩)
      · rw [← hJ.1.apply a p, hJ.2.1 p a (by omega), zero_smul]
        exact zero_mem _
  have hspan : ∀ j : Fin n, Submodule.span ℝ (krylov μ u '' Set.Iio j)
      = Submodule.span ℝ (col '' Set.Iio j) := by
    intro j
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨c, _, hmem⟩ := htri i.val i rfl
      have h1 : krylov μ u i = (krylov μ u i - c • col i) + c • col i := by abel
      rw [h1]
      refine add_mem (Submodule.span_mono (Set.image_mono
        (Set.Iio_subset_Iio (le_of_lt hi))) hmem)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have main : ∀ i : Fin n, col i ∈ Submodule.span ℝ (krylov μ u '' Set.Iic i) := by
        intro i
        induction i using WellFoundedLT.induction with
        | ind i ih =>
          obtain ⟨c, hc0, hmem⟩ := htri i.val i rfl
          have hlow : Submodule.span ℝ (col '' Set.Iio i)
              ≤ Submodule.span ℝ (krylov μ u '' Set.Iic i) := by
            rw [Submodule.span_le]
            rintro _ ⟨a, ha, rfl⟩
            exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 (le_of_lt ha)))
              (ih a ha)
          have h1 : col i = c⁻¹ • (krylov μ u i - (krylov μ u i - c • col i)) := by
            rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
          rw [h1]
          exact Submodule.smul_mem _ _ (sub_mem
            (Submodule.subset_span ⟨i, Set.self_mem_Iic, rfl⟩) (hlow hmem))
      exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.2 hi)) (main i)
  have hqcol : ∀ j, qvec μ u j = col j := by
    intro j
    obtain ⟨c, hc0, hmem⟩ := htri j.val j rfl
    set g := gramSchmidt ℝ (krylov μ u) with hg
    have hsub : krylov μ u j - g j ∈ Submodule.span ℝ (krylov μ u '' Set.Iio j) := by
      rw [← span_gramSchmidt_Iio ℝ (krylov μ u) j, hg, gramSchmidt_def, sub_sub_cancel]
      refine Submodule.sum_mem _ fun a ha => ?_
      rw [Submodule.starProjection_singleton]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Finset.mem_Iio.1 ha, rfl⟩)
    have hd : g j - c • col j ∈ Submodule.span ℝ (col '' Set.Iio j) := by
      have h1 : g j - c • col j = (krylov μ u j - c • col j) - (krylov μ u j - g j) := by abel
      rw [h1]
      exact sub_mem hmem (hspan j ▸ hsub)
    have hperp : ∀ x ∈ Submodule.span ℝ (col '' Set.Iio j),
        inner ℝ (g j - c • col j) x = 0 := by
      intro x hx
      have h1 : inner ℝ (g j) x = 0 := by
        rw [← hspan j, ← span_gramSchmidt_Iio ℝ (krylov μ u) j] at hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a, ha, rfl⟩ := hy
          exact gramSchmidt_orthogonal ℝ _ (ne_of_gt ha)
        | zero => exact inner_zero_right _
        | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
        | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
      have h2 : inner ℝ (col j) x = 0 := by
        clear h1
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a, ha, rfl⟩ := hy
          rw [horth, ite_eq_right (ne_of_gt ha)]
        | zero => exact inner_zero_right _
        | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
        | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
      rw [inner_sub_left, inner_smul_left, h1, h2, mul_zero, sub_zero]
    have hgc : g j = c • col j := by
      rw [← sub_eq_zero]
      exact inner_self_eq_zero.1 (hperp _ hd)
    have hn1 : ‖col j‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, horth,
        ite_eq_left rfl, one_pow]
    show ‖g j‖⁻¹ • g j = col j
    rw [hgc, norm_smul, hn1, mul_one, Real.norm_of_nonneg hc0.le, smul_smul,
      inv_mul_cancel₀ hc0.ne', one_smul]
  have hQQ : Qmat μ u = Q := by
    ext r j
    show qvec μ u j r = Q r j
    rw [hqcol]
  rw [Tmat_eq, hQQ, Matrix.mul_assoc, ← hQJ, ← Matrix.mul_assoc, mul_eq_one_comm.1 hQo,
    Matrix.one_mul]

/-- **Lemma 4.** `u ↦ T(u)` is a real-analytic map from the positive orthant onto the set of all
Jacobi matrices with spectrum `μ`. -/
theorem lemma4 (hμ : Function.Injective μ) :
    (∀ i j, AnalyticOnNhd ℝ (fun u => Tmat μ u i j) (orthant n)) ∧
    Tmat μ '' orthant n = {J | IsJacobi J ∧ J.charpoly = specPoly μ} := by
  refine ⟨analytic_Tmat hμ, ?_⟩
  ext J
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Tmat_jacobi hμ hu, Tmat_charpoly hμ hu⟩
  · rintro ⟨hJ, hc⟩
    exact Tmat_surj hμ J hJ hc

end Family

/-! ## Lemma 5: the perturbation -/

section Perturb

variable {n : ℕ}

/-- The symmetric tridiagonal matrix with diagonal `α` and all neighbouring entries `ε`. -/
noncomputable def tri (α : Fin n → ℝ) (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then α i else if Nat.dist i j = 1 then ε else 0

lemma tri_symm (α : Fin n → ℝ) (ε : ℝ) : (tri α ε).IsSymm :=
  IsSymm.ext fun i j => by
    simp only [tri, of_apply, Nat.dist_comm j.val]
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma pow_symm {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsSymm) (a : ℕ) (i j : Fin n) :
    (T ^ a) i j = (T ^ a) j i :=
  (IsSymm.pow hT a).apply j i

/-- Powers of a tridiagonal matrix vanish beyond distance `a`. -/
lemma pow_tridiagonal (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i j : Fin n, 1 < Nat.dist i j → T i j = 0) (a : ℕ) (i j : Fin n)
    (h : a < Nat.dist i j) : (T ^ a) i j = 0 := by
  induction a generalizing j with
  | zero =>
    rw [pow_zero, one_apply_ne]
    rintro rfl
    simp [Nat.dist_self] at h
  | succ a ih =>
    rw [pow_succ, mul_apply]
    refine sum_eq_zero fun m _ => ?_
    rcases Nat.lt_or_ge a (Nat.dist i m) with h1 | h1
    · rw [ih m h1, zero_mul]
    · rw [hT m j, mul_zero]
      have := Nat.dist.triangle_inequality i.val m.val j.val
      omega

/-- The nodes `μ_i, …, μ_{i'}`. -/
noncomputable def nodes (μ : Fin n → ℝ) (i j : Fin n) : Finset ℝ := (Icc i j).image μ

lemma nodes_card {μ : Fin n → ℝ} (hμ : Function.Injective μ) (i j : Fin n) :
    (nodes μ i j).card = j.val + 1 - i.val := by
  rw [nodes, card_image_of_injective _ hμ, Fin.card_Icc]

lemma isBigO_pow_mono {m l : ℕ} (h : m ≤ l) :
    (fun ε : ℝ => ε ^ l) =O[𝓝 0] (fun ε => ε ^ m) := by
  rcases h.eq_or_lt with rfl | h
  · exact isBigO_refl _ _
  · exact (isLittleO_pow_pow h).isBigO

/-- The asymptotics of the powers of `tri`. -/
lemma tri_pow_asymp {μ : Fin n → ℝ} (hμ : Function.Injective μ) (α : ℝ → Fin n → ℝ)
    (hα : ∀ r, (fun ε => α ε r - μ r) =O[𝓝 0] (fun ε => ε)) (a : ℕ) :
    ∀ i j : Fin n, i ≤ j →
      (fun ε => (tri (α ε) ε ^ a) i j
          - ε ^ (j.val - i.val) * dd (nodes μ i j) (fun x => x ^ a))
        =O[𝓝 0] (fun ε => ε ^ (j.val - i.val + 1)) := by
  induction a with
  | zero =>
    intro i j hij
    rw [Fin.le_def] at hij
    have hc := nodes_card hμ i j
    have h0 : ∀ ε, (tri (α ε) ε ^ 0) i j
        - ε ^ (j.val - i.val) * dd (nodes μ i j) (fun x => x ^ 0) = 0 := by
      intro ε
      rw [dd_pow _ _ (by omega), pow_zero, one_apply]
      by_cases h : i = j
      · subst h
        rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self, pow_zero, mul_one, sub_self]
      · have : i.val ≠ j.val := fun e => h (Fin.ext e)
        rw [ite_eq_right h, ite_eq_right (by omega), mul_zero, sub_self]
    simp only [h0]
    exact isBigO_zero _ _
  | succ a ih =>
    have bound : ∀ i j : Fin n,
        (fun ε => (tri (α ε) ε ^ a) i j) =O[𝓝 0] (fun ε => ε ^ Nat.dist i j) := by
      have le_case : ∀ i j : Fin n, i ≤ j →
          (fun ε => (tri (α ε) ε ^ a) i j) =O[𝓝 0] (fun ε => ε ^ Nat.dist i j) := by
        intro i j hij
        rw [Nat.dist_eq_sub_of_le (Fin.le_def.1 hij)]
        have h1 := (ih i j hij).trans (isBigO_pow_mono (Nat.le_succ _))
        have h2 := (isBigO_refl (fun ε : ℝ => ε ^ (j.val - i.val)) (𝓝 0)).mul
          (isBigO_const_const (dd (nodes μ i j) (fun x => x ^ a)) (one_ne_zero' ℝ) (𝓝 (0 : ℝ)))
        simp only [mul_one] at h2
        refine (h1.add h2).congr_left fun ε => ?_
        ring
      intro i j
      rcases le_total i j with h | h
      · exact le_case i j h
      · rw [Nat.dist_comm]
        refine (le_case j i h).congr_left fun ε => ?_
        exact pow_symm (tri_symm _ _) a j i
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    set p := j.val - i.val with hp
    have hαt : ∀ r, (fun ε => α ε r) =O[𝓝 0] (fun _ => (1 : ℝ)) := by
      intro r
      have h1 := (hα r).trans ((isBigO_pow_mono (Nat.zero_le 1)).congr_left fun ε => pow_one ε)
      simp only [pow_zero] at h1
      refine (h1.add (isBigO_const_const (μ r) (one_ne_zero' ℝ) (𝓝 (0 : ℝ)))).congr_left
        fun ε => ?_
      ring
    -- the diagonal step
    have hdiag : (fun ε => (tri (α ε) ε ^ a) i j * α ε j
          - ε ^ p * (μ j * dd (nodes μ i j) (fun x => x ^ a)))
        =O[𝓝 0] (fun ε => ε ^ (p + 1)) := by
      have h1 := (ih i j hij).mul (hαt j)
      simp only [mul_one] at h1
      have h2 := (isBigO_refl (fun ε : ℝ => ε ^ p) (𝓝 0)).mul
        ((hα j).const_mul_left (dd (nodes μ i j) (fun x => x ^ a)))
      have h3 := h2.congr_right (g₂ := fun ε => ε ^ (p + 1)) fun ε => (pow_succ ε p).symm
      refine (h1.add h3).congr_left fun ε => ?_
      ring
    -- the neighbours
    set nb : ℝ → Fin n → ℝ := fun ε m =>
      if Nat.dist m j = 1 then (tri (α ε) ε ^ a) i m * ε else 0 with hnb
    have hsplit : ∀ ε, (tri (α ε) ε ^ (a + 1)) i j
        = (tri (α ε) ε ^ a) i j * α ε j + ∑ m, nb ε m := by
      intro ε
      have h1 : ∀ m, (tri (α ε) ε ^ a) i m * tri (α ε) ε m j
          = (if m = j then (tri (α ε) ε ^ a) i j * α ε j else 0) + nb ε m := by
        intro m
        by_cases h : m = j
        · subst h
          simp [tri, hnb, Nat.dist_self]
        · simp [tri, hnb, h]
      rw [pow_succ, mul_apply, sum_congr rfl fun m _ => h1 m, sum_add_distrib,
        sum_ite_eq' univ j (fun _ => (tri (α ε) ε ^ a) i j * α ε j), ite_eq_left (mem_univ j)]
    have hrec : dd (nodes μ i j) (fun x => x ^ (a + 1))
        = μ j * dd (nodes μ i j) (fun x => x ^ a)
          + dd ((nodes μ i j).erase (μ j)) (fun x => x ^ a) :=
      dd_rec _ _ (mem_image_of_mem _ (mem_Icc.2 ⟨hij, le_rfl⟩)) a
    have herase : (nodes μ i j).erase (μ j) = (Ico i j).image μ := by
      rw [nodes, ← image_erase hμ, Icc_erase_right]
    have hmul : ∀ {f : ℝ → ℝ} {d : ℕ}, f =O[𝓝 0] (fun ε => ε ^ d) → p ≤ d →
        (fun ε => f ε * ε) =O[𝓝 0] (fun ε => ε ^ (p + 1)) := by
      intro f d hf hd
      have h1 := hf.mul (isBigO_refl (fun ε : ℝ => ε) (𝓝 0))
      exact (h1.congr_right fun ε => (pow_succ ε d).symm).trans (isBigO_pow_mono (by omega))
    have hnbsum : (fun ε => (∑ m, nb ε m)
          - ε ^ p * dd ((nodes μ i j).erase (μ j)) (fun x => x ^ a))
        =O[𝓝 0] (fun ε => ε ^ (p + 1)) := by
      rw [herase]
      by_cases hlt : i.val < j.val
      · set m0 : Fin n := ⟨j.val - 1, by omega⟩ with hm0
        have hm0v : m0.val = j.val - 1 := rfl
        have hIco : Ico i j = Icc i m0 := by
          ext x
          simp only [mem_Ico, mem_Icc, Fin.lt_def, Fin.le_def]
          omega
        rw [hIco]
        have hd0 : Nat.dist m0 j = 1 := by
          rw [Nat.dist_eq_sub_of_le (by omega)]
          omega
        have h1 := (ih i m0 (Fin.le_def.2 (by omega))).mul (isBigO_refl (fun ε : ℝ => ε) (𝓝 0))
        have h2 : (fun ε => ((tri (α ε) ε ^ a) i m0
              - ε ^ (m0.val - i.val) * dd (nodes μ i m0) (fun x => x ^ a)) * ε)
            =O[𝓝 0] (fun ε => ε ^ (p + 1)) :=
          (h1.congr_right fun ε => (pow_succ ε _).symm).trans (isBigO_pow_mono (by omega))
        have h3 : (fun ε => ∑ m ∈ univ.erase m0, nb ε m) =O[𝓝 0] (fun ε => ε ^ (p + 1)) := by
          refine IsBigO.fun_sum fun m hm => ?_
          have hmm : m.val ≠ j.val - 1 := fun e => ne_of_mem_erase hm (Fin.ext e)
          by_cases h : Nat.dist m j = 1
          · simp only [hnb, ite_eq_left h]
            refine hmul (bound i m) ?_
            unfold Nat.dist at h ⊢
            omega
          · simp only [hnb, ite_eq_right h]
            exact isBigO_zero _ _
        refine (h2.add h3).congr_left fun ε => ?_
        rw [← sum_erase_add univ _ (mem_univ m0)]
        have e : p = m0.val - i.val + 1 := by omega
        have e' : nb ε m0 = (tri (α ε) ε ^ a) i m0 * ε := by simp only [hnb, ite_eq_left hd0]
        rw [e', e, pow_succ, nodes]
        ring
      · have he : i = j := Fin.ext (by omega)
        have h0 : Ico i j = ∅ := by rw [he, Ico_self]
        have h1 : ∀ ε : ℝ, ε ^ p * dd ((Ico i j).image μ) (fun x => x ^ a) = 0 := by
          intro ε
          simp [h0, dd]
        simp only [h1, sub_zero]
        refine IsBigO.fun_sum fun m _ => ?_
        by_cases h : Nat.dist m j = 1
        · simp only [hnb, ite_eq_left h]
          exact hmul (bound i m) (by omega)
        · simp only [hnb, ite_eq_right h]
          exact isBigO_zero _ _
    refine (hdiag.add hnbsum).congr_left fun ε => ?_
    rw [hsplit, hrec]
    ring

/-- The characteristic values of `tri α ε` at the points `μ`. -/
noncomputable def charMap (μ : Fin n → ℝ) (p : ℝ × (Fin n → ℝ)) : Fin n → ℝ :=
  fun r => (scalar (Fin n) (μ r) - tri p.2 p.1).det

lemma contDiff_charMap (μ : Fin n → ℝ) : ContDiff ℝ 1 (charMap μ) := by
  refine contDiff_pi.2 fun r => ?_
  have h : ∀ i j : Fin n, ContDiff ℝ 1
      (fun p : ℝ × (Fin n → ℝ) => (scalar (Fin n) (μ r) - tri p.2 p.1) i j) := by
    intro i j
    simp only [Matrix.sub_apply, tri, of_apply]
    refine contDiff_const.sub ?_
    split_ifs
    · exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_snd
    · exact contDiff_fst
    · exact contDiff_const
  unfold charMap
  simp only [det_apply]
  exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => h _ _).const_smul _

lemma charMap_zero (μ α : Fin n → ℝ) (r : Fin n) :
    charMap μ (0, α) r = ∏ s, (μ r - α s) := by
  have : scalar (Fin n) (μ r) - tri α 0 = diagonal (fun s => μ r - α s) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [tri]
    · simp [tri, h]
  rw [charMap, this, det_diagonal]

lemma exists_curve {μ : Fin n → ℝ} (hμ : Function.Injective μ) :
    ∃ α : ℝ → Fin n → ℝ, α 0 = μ ∧ (∀ r, (fun ε => α ε r - μ r) =O[𝓝 0] (fun ε => ε)) ∧
      ∀ᶠ ε in 𝓝 0, (tri (α ε) ε).charpoly = specPoly μ := by
  set c : Fin n → ℝ := fun r => ∏ s ∈ univ.erase r, (μ r - μ s) with hc
  have hc0 : ∀ r, c r ≠ 0 := fun r =>
    prod_ne_zero_iff.2 fun s hs => sub_ne_zero.2 (hμ.ne (ne_of_mem_erase hs).symm)
  have hdf : HasStrictFDerivAt (charMap μ) (fderiv ℝ (charMap μ) (0, μ)) (0, μ) :=
    (contDiff_charMap μ).contDiffAt.hasStrictFDerivAt one_ne_zero
  set f' := fderiv ℝ (charMap μ) (0, μ) with hf'
  -- the partial derivative in the diagonal entries is diagonal
  have hpart : HasFDerivAt (fun α => charMap μ (0, α))
      (f' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) μ := by
    refine hdf.hasFDerivAt.comp μ ?_
    exact hasFDerivAt_prodMk_right 0 μ
  have hpart' : HasFDerivAt (fun α => charMap μ (0, α))
      (ContinuousLinearMap.pi fun r => (-c r) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) r) μ := by
    refine hasFDerivAt_pi.2 fun r => ?_
    have h1 : HasFDerivAt (fun α : Fin n → ℝ => ∏ s, (μ r - α s))
        (∑ s, (∏ t ∈ univ.erase s, (μ r - μ t)) •
          -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) s) μ :=
      HasFDerivAt.finsetProd (u := univ) (g := fun s (α : Fin n → ℝ) => μ r - α s)
        fun s _ => (hasFDerivAt_apply s μ).const_sub (μ r)
    have h2 : (∑ s, (∏ t ∈ univ.erase s, (μ r - μ t)) •
          -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) s)
        = (-c r) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r := by
      rw [sum_eq_single r]
      · exact (smul_neg _ _).trans (neg_smul (c r) _).symm
      · intro s _ hs
        rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm hs, mem_univ r⟩) (sub_self _), zero_smul]
      · simp
    rw [h2] at h1
    simp only [charMap_zero]
    exact h1
  have heq := hpart.unique hpart'
  have hinv : (f' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)).IsInvertible := by
    rw [heq]
    set L := ContinuousLinearMap.pi fun r => (-c r) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) r with hL
    have hinj : Function.Injective L.toLinearMap := by
      intro x y h
      funext r
      have := congrFun h r
      simp [hL] at this
      exact this.resolve_right (hc0 r)
    exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv, by
      ext x r; rfl⟩
  set α := hdf.implicitFunctionOfProdDomain hinv with hα
  have h00 : charMap μ (0, μ) = 0 := by
    funext r
    rw [charMap_zero, prod_eq_zero (mem_univ r) (sub_self _), Pi.zero_apply]
  have hα0 : α 0 = μ :=
    (hdf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.1 rfl
  refine ⟨α, hα0, ?_, ?_⟩
  · intro r
    have h1 := (hdf.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.isBigO_sub
    simp only [sub_zero] at h1
    change (fun x => α x - α 0) =O[𝓝 0] (fun x => x) at h1
    rw [hα0] at h1
    exact (isBigO_pi.1 h1) r
  · filter_upwards [hdf.eventually_apply_implicitFunctionOfProdDomain hinv] with ε hε
    have hroot : ∀ r, (tri (α ε) ε).charpoly.eval (μ r) = 0 := by
      intro r
      rw [eval_charpoly]
      have := congrFun (hε.trans h00) r
      exact this
    have hm : (specPoly μ).Monic := monic_prod_X_sub_C _ _
    have hd : (specPoly μ).degree = (n : WithBot ℕ) := by
      rw [specPoly, degree_prod]
      simp only [degree_X_sub_C]
      simp
    have hd' : (tri (α ε) ε).charpoly.degree = (n : WithBot ℕ) := by
      rw [charpoly_degree_eq_dim, Fintype.card_fin]
    refine eq_of_degree_le_of_eval_finset_eq (univ.image μ) ?_ (hd'.trans hd.symm) ?_ ?_
    · rw [hd', card_image_of_injective _ hμ, card_univ, Fintype.card_fin]
    · rw [(charpoly_monic _).leadingCoeff, hm.leadingCoeff]
    · intro x hx
      obtain ⟨r, _, rfl⟩ := mem_image.1 hx
      rw [hroot, specPoly, eval_prod, prod_eq_zero (mem_univ r) (by simp)]

/-- **Lemma 5.** For every small `ε > 0` there is a Jacobi matrix `T_ε` with spectrum `μ`, all
entries next to the diagonal equal to `ε`, diagonal entries `μ_r + O(ε)`, and
`(T_ε^a)_{i i'} = ε^p [μ_i, …, μ_{i'}] x^a + O(ε^(p+1))` for `p = i' - i`. -/
theorem lemma5 {μ : Fin n → ℝ} (hμ : Function.Injective μ) :
    ∃ α : ℝ → Fin n → ℝ,
      (∀ᶠ ε in 𝓝[>] 0, IsJacobi (tri (α ε) ε) ∧ (tri (α ε) ε).charpoly = specPoly μ) ∧
      (∀ r, (fun ε => α ε r - μ r) =O[𝓝 0] (fun ε => ε)) ∧
      ∀ (a : ℕ) (i j : Fin n), i ≤ j →
        (fun ε => (tri (α ε) ε ^ a) i j
            - ε ^ (j.val - i.val) * dd (nodes μ i j) (fun x => x ^ a))
          =O[𝓝 0] (fun ε => ε ^ (j.val - i.val + 1)) := by
  obtain ⟨α, _, hα, hc⟩ := exists_curve hμ
  refine ⟨α, ?_, hα, fun a => tri_pow_asymp hμ α hα a⟩
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h1 h2
  refine ⟨⟨tri_symm _ _, fun i j h => ?_, fun i j h => ?_⟩, h1⟩
  · have hne : i ≠ j := fun e => by rw [e] at h; omega
    have hd : Nat.dist i.val j.val ≠ 1 := by unfold Nat.dist; omega
    simp [tri, hne, hd]
  · have hne : i ≠ j := fun e => by rw [e] at h; omega
    have hd : Nat.dist i.val j.val = 1 := by unfold Nat.dist; omega
    simpa [tri, hne, hd] using h2

end Perturb

/-! ## The lower bound -/

/-- `F = f(A ⊗ I, I ⊗ B)`. -/
noncomputable def Fmat (k ℓ : ℕ) {b : ℕ} (A : Matrix (Fin b) (Fin b) ℝ)
    (B : Matrix (Fin ℓ) (Fin ℓ) ℝ) : Matrix (Fin b × Fin ℓ) (Fin b × Fin ℓ) ℝ :=
  ∑ d ∈ (fpoly k ℓ).support, (fpoly k ℓ).coeff d • ((A ^ d 0) ⊗ₖ (B ^ d 1))

lemma Fmat_apply (k ℓ : ℕ) {b : ℕ} (A : Matrix (Fin b) (Fin b) ℝ)
    (B : Matrix (Fin ℓ) (Fin ℓ) ℝ) (x y : Fin b × Fin ℓ) :
    Fmat k ℓ A B x y = ∑ d ∈ (fpoly k ℓ).support,
      (fpoly k ℓ).coeff d * ((A ^ d 0) x.1 y.1 * (B ^ d 1) x.2 y.2) := by
  simp [Fmat, Matrix.sum_apply, kroneckerMap_apply]

lemma conj_pow {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) (μ : Fin n → ℝ) (a : ℕ) :
    (Qᵀ * diagonal μ * Q) ^ a = Qᵀ * diagonal (fun r => μ r ^ a) * Q := by
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.1 hQ
  induction a with
  | zero => simp [hQ']
  | succ a ih =>
    have h : diagonal (fun r => μ r ^ (a + 1))
        = diagonal (fun r => μ r ^ a) * diagonal μ := by
      rw [diagonal_mul_diagonal]
      simp only [pow_succ]
    rw [pow_succ, ih, h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQ, Matrix.one_mul]

lemma rank_conj_diagonal {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m ℝ}
    (hW : W * Wᵀ = 1) (v : m → ℝ) :
    nullity (Wᵀ * diagonal v * W) = (univ.filter fun x => v x = 0).card := by
  have hW' : Wᵀ * W = 1 := mul_eq_one_comm.1 hW
  have hdet : IsUnit W.det := isUnit_det_of_right_inverse hW
  have hdet' : IsUnit Wᵀ.det := isUnit_det_of_right_inverse hW'
  have hr : (Wᵀ * diagonal v * W).rank = (univ.filter fun x => ¬ v x = 0).card := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ hdet, rank_mul_eq_right_of_isUnit_det _ _ hdet',
      rank_diagonal, Fintype.card_subtype]
  have h1 := rank_add_nullity (Wᵀ * diagonal v * W)
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset m)) (fun x => v x = 0)
  rw [card_univ] at h2
  omega

lemma kron_orth {b ℓ : ℕ} {P : Matrix (Fin b) (Fin b) ℝ} {Q : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hP : P * Pᵀ = 1) (hQ : Q * Qᵀ = 1) : (P ⊗ₖ Q) * (P ⊗ₖ Q)ᵀ = 1 := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hP, hQ, one_kronecker_one]

lemma Fmat_nullity (k ℓ b : ℕ) (hbℓ : b ≤ ℓ) (hkℓ : k < ℓ)
    {P : Matrix (Fin b) (Fin b) ℝ} {Q : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hP : P * Pᵀ = 1) (hQ : Q * Qᵀ = 1) :
    nullity (Fmat k ℓ (Pᵀ * diagonal (fun i : Fin b => lam ℓ i) * P)
      (Qᵀ * diagonal (fun j : Fin ℓ => lam ℓ j) * Q)) = b * k := by
  have h : Fmat k ℓ (Pᵀ * diagonal (fun i : Fin b => lam ℓ i) * P)
      (Qᵀ * diagonal (fun j : Fin ℓ => lam ℓ j) * Q)
      = (P ⊗ₖ Q)ᵀ * diagonal (fun x : Fin b × Fin ℓ => fval k ℓ (lam ℓ x.1) (lam ℓ x.2))
          * (P ⊗ₖ Q) := by
    have hd : diagonal (fun x : Fin b × Fin ℓ => fval k ℓ (lam ℓ x.1) (lam ℓ x.2))
        = ∑ d ∈ (fpoly k ℓ).support, (fpoly k ℓ).coeff d •
            (diagonal (fun i : Fin b => lam ℓ i ^ d 0) ⊗ₖ
              diagonal (fun j : Fin ℓ => lam ℓ j ^ d 1)) := by
      ext x y
      simp only [diagonal_kronecker_diagonal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        simp only [diagonal_apply_eq, fval_eq_sum]
      · simp [hxy]
    rw [hd, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [conj_pow hP, conj_pow hQ, mul_smul_comm, smul_mul_assoc, ← kroneckerMap_transpose,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
  rw [h, rank_conj_diagonal (kron_orth hP hQ), lemma1_count b k ℓ hbℓ hkℓ]

/-- Entries of `F` at pairs farther apart than `k` vanish. -/
lemma Fmat_nonedge (k ℓ b : ℕ) {A : Matrix (Fin b) (Fin b) ℝ} {B : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hA : IsJacobi A) (hB : IsJacobi B) (x y : Fin b × Fin ℓ)
    (h : k < Nat.dist x.1 y.1 + Nat.dist x.2 y.2) : Fmat k ℓ A B x y = 0 := by
  have tri0 : ∀ {n} {T : Matrix (Fin n) (Fin n) ℝ}, IsJacobi T →
      ∀ i j : Fin n, 1 < Nat.dist i j → T i j = 0 := by
    intro n T hT i j hij
    rcases le_total i.val j.val with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hij
      exact hT.2.1 i j (by omega)
    · rw [Nat.dist_eq_sub_of_le_right h] at hij
      rw [← hT.1.apply i j]
      exact hT.2.1 j i (by omega)
  rw [Fmat_apply]
  refine sum_eq_zero fun d hd => ?_
  have hdk := fpoly_degree k ℓ d hd
  rcases Nat.lt_or_ge (d 0) (Nat.dist x.1 y.1) with h0 | h0
  · rw [pow_tridiagonal A (tri0 hA) _ _ _ h0, zero_mul, mul_zero]
  · rw [pow_tridiagonal B (tri0 hB) (d 1) x.2 y.2 (by omega), mul_zero, mul_zero]

/-- A permutation carrying a block of positions onto a given set of values. -/
lemma exists_perm_nodes {n : ℕ} {v : Fin n → ℝ} (hv : Function.Injective v) (s : Finset ℝ)
    (hs : s ⊆ univ.image v) (i j : Fin n) (hc : (Icc i j).card = s.card) :
    ∃ σ : Equiv.Perm (Fin n), nodes (v ∘ σ) i j = s := by
  set S := univ.filter (fun r => v r ∈ s) with hS
  have himg : S.image v = s := by
    ext x
    simp only [hS, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hx
      obtain ⟨r, _, rfl⟩ := mem_image.1 (hs hx)
      exact ⟨r, hx, rfl⟩
  have hSc : (Icc i j).card = S.card := by
    rw [hc, ← himg, card_image_of_injective _ hv]
  let e : {x // x ∈ Icc i j} ≃ {x // x ∈ S} := equivOfCardEq hSc
  refine ⟨e.extendSubtype, ?_⟩
  have h1 : (Icc i j).image e.extendSubtype = S := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      exact e.extendSubtype_mem a ha
    · rw [card_image_of_injective _ (Equiv.injective _), hSc]
  rw [nodes, ← image_image, h1, himg]

/-- Each edge entry of `F` is nonzero somewhere on the parameter domain. -/
lemma Fmat_edge (k ℓ b : ℕ) (hbℓ : b ≤ ℓ) (hkℓ : k < ℓ) (i i' : Fin b) (j j' : Fin ℓ)
    (hi : i ≤ i') (hj : j ≤ j')
    (hpq : (i'.val - i.val) + (j'.val - j.val) ≤ k) :
    ∃ u ∈ orthant b, ∃ v ∈ orthant ℓ,
      Fmat k ℓ (Tmat (fun r : Fin b => lam ℓ r) u) (Tmat (fun r : Fin ℓ => lam ℓ r) v)
        (i, j) (i', j') ≠ 0 := by
  set μ : Fin b → ℝ := fun r => lam ℓ r with hμdef
  set ν : Fin ℓ → ℝ := fun r => lam ℓ r with hνdef
  have hμ : Function.Injective μ := fun x y h =>
    Fin.ext (lam_injOn ℓ (lt_of_lt_of_le x.2 hbℓ) (lt_of_lt_of_le y.2 hbℓ) h)
  have hν : Function.Injective ν := fun x y h => Fin.ext (lam_injOn ℓ x.2 y.2 h)
  have himg : ∀ n : ℕ, univ.image (fun r : Fin n => lam ℓ r) = lamSet ℓ n := by
    intro n
    ext x
    simp only [lamSet, mem_image, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨r, h⟩ => ⟨r, r.2, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩
  have hμimg : univ.image μ = lamSet ℓ b := himg b
  have hνimg : univ.image ν = lamSet ℓ ℓ := himg ℓ
  have hi' : i.val ≤ i'.val := hi
  have hj' : j.val ≤ j'.val := hj
  set p := i'.val - i.val with hp
  set q := j'.val - j.val with hq
  obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq (s := lamSet ℓ b) (n := p + 1)
    (by rw [lamSet_card hbℓ]; omega)
  obtain ⟨t, ht, htc, hne⟩ := lemma3 k ℓ b p q hkℓ hpq s hs hsc
  obtain ⟨σ, hσ⟩ := exists_perm_nodes hμ s (hμimg ▸ hs) i i' (by rw [Fin.card_Icc]; omega)
  obtain ⟨τ, hτ⟩ := exists_perm_nodes hν t (hνimg ▸ ht) j j' (by rw [Fin.card_Icc]; omega)
  obtain ⟨α, hαJ, _, hαp⟩ := lemma5 (hμ.comp σ.injective)
  obtain ⟨β, hβJ, _, hβp⟩ := lemma5 (hν.comp τ.injective)
  set c := dd s (fun x => dd t (fun y => fval k ℓ x y)) with hcdef
  have hlim : (fun ε => Fmat k ℓ (tri (α ε) ε) (tri (β ε) ε) (i, j) (i', j') - ε ^ (p + q) * c)
      =O[𝓝 0] (fun ε => ε ^ (p + q + 1)) := by
    have hterm : ∀ d : Fin 2 →₀ ℕ,
        (fun ε => (fpoly k ℓ).coeff d *
            ((tri (α ε) ε ^ d 0) i i' * (tri (β ε) ε ^ d 1) j j'
              - (ε ^ p * dd s (fun x => x ^ d 0)) * (ε ^ q * dd t (fun x => x ^ d 1))))
          =O[𝓝 0] (fun ε => ε ^ (p + q + 1)) := by
      intro d
      refine IsBigO.const_mul_left ?_ _
      have h1 := hαp (d 0) i i' hi
      have h2 := hβp (d 1) j j' hj
      rw [hσ] at h1
      rw [hτ] at h2
      rw [← hp] at h1
      rw [← hq] at h2
      have lead : ∀ (e : ℕ) (D : ℝ), (fun ε : ℝ => ε ^ e * D) =O[𝓝 0] (fun ε => ε ^ e) := by
        intro e D
        have := (isBigO_refl (fun ε : ℝ => ε ^ e) (𝓝 0)).mul
          (isBigO_const_const D (one_ne_zero' ℝ) (𝓝 (0 : ℝ)))
        simpa only [mul_one] using this
      have h3 : (fun ε => (tri (β ε) ε ^ d 1) j j') =O[𝓝 0] (fun ε => ε ^ q) := by
        refine ((h2.trans (isBigO_pow_mono (Nat.le_succ _))).add
          (lead q (dd t (fun x => x ^ d 1)))).congr_left fun ε => ?_
        ring
      have h4 := (h1.mul h3).congr_right (g₂ := fun ε => ε ^ (p + q + 1)) fun ε => by ring
      have h5 := ((lead p (dd s (fun x => x ^ d 0))).mul h2).congr_right
        (g₂ := fun ε => ε ^ (p + q + 1)) fun ε => by ring
      refine (h4.add h5).congr_left fun ε => ?_
      ring
    refine (IsBigO.fun_sum (s := (fpoly k ℓ).support) fun d _ => hterm d).congr_left fun ε => ?_
    rw [Fmat_apply, hcdef, dd_dd_fval, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Fmat k ℓ (tri (α ε) ε) (tri (β ε) ε) (i, j) (i', j') ≠ 0 := by
    have hsmall : (fun ε : ℝ => ε ^ (p + q + 1)) =o[𝓝 0] (fun ε => ε ^ (p + q)) :=
      isLittleO_pow_pow (Nat.lt_succ_self _)
    have h1 := (hlim.trans_isLittleO hsmall).def (half_pos (abs_pos.2 hne))
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h2 h3
    intro h0
    have hε : (0 : ℝ) < ε ^ (p + q) := pow_pos h3 _
    rw [h0, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos hε] at h2
    have := mul_pos hε (abs_pos.2 hne)
    nlinarith
  obtain ⟨ε, h1, h2, h3⟩ := (hev.and (hαJ.and hβJ)).exists
  have spec : ∀ {n : ℕ} (μ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      specPoly (μ ∘ σ) = specPoly μ := fun μ σ =>
    Equiv.prod_comp σ (fun r => X - C (μ r))
  obtain ⟨u, hu, hTu⟩ := Tmat_surj hμ _ h2.1 (h2.2.trans (spec μ σ))
  obtain ⟨v, hv, hTv⟩ := Tmat_surj hν _ h3.1 (h3.2.trans (spec ν τ))
  exact ⟨u, hu, v, hv, by rw [hTu, hTv]; exact h1⟩

/-- Finitely many analytic functions, none identically zero on a connected open set, have a
common point of nonvanishing. -/
lemma exists_all_ne_zero {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) (hc : IsPreconnected U) (hne : U.Nonempty) (s : Finset ι) (h : ι → E → ℝ)
    (ha : ∀ e ∈ s, AnalyticOnNhd ℝ (h e) U) (hw : ∀ e ∈ s, ∃ x ∈ U, h e x ≠ 0) :
    ∃ x ∈ U, ∀ e ∈ s, h e x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  | insert a s _ ih =>
    obtain ⟨x, hx, hxs⟩ := ih (fun e he => ha e (mem_insert_of_mem he))
      (fun e he => hw e (mem_insert_of_mem he))
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ e ∈ s, h e y ≠ 0 := by
      refine Filter.Eventually.and (IsOpen.mem_nhds hU hx) ?_
      rw [eventually_all_finset]
      exact fun e he => ((ha e (mem_insert_of_mem he)) x hx).continuousAt.eventually_ne (hxs e he)
    have h2 : ∃ᶠ y in 𝓝 x, h a y ≠ 0 := by
      intro h0
      obtain ⟨y, hy, hay⟩ := hw a (mem_insert_self _ _)
      refine hay ((ha a (mem_insert_self _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hc hx ?_ hy)
      filter_upwards [h0] with z hz
      simpa using hz
    obtain ⟨y, hay, hyU, hys⟩ := (h2.and_eventually h1).exists
    refine ⟨y, hyU, fun e he => ?_⟩
    rcases mem_insert.1 he with rfl | he
    · exact hay
    · exact hys e he

lemma orthant_eq (n : ℕ) : orthant n = Set.univ.pi fun _ => Set.Ioi 0 := by
  ext u
  simp [orthant]

/-- The lower bound: a matrix in `𝒮(G^k)` of nullity `bk`. -/
theorem exists_matrix (b ℓ k : ℕ) (hbℓ : b ≤ ℓ) (hkℓ : k < ℓ) :
    ∃ A ∈ patternMatrices (graphPower (grid b ℓ) k), nullity A = b * k := by
  set μ : Fin b → ℝ := fun r => lam ℓ r with hμdef
  set ν : Fin ℓ → ℝ := fun r => lam ℓ r with hνdef
  have hμ : Function.Injective μ := fun x y h =>
    Fin.ext (lam_injOn ℓ (lt_of_lt_of_le x.2 hbℓ) (lt_of_lt_of_le y.2 hbℓ) h)
  have hν : Function.Injective ν := fun x y h => Fin.ext (lam_injOn ℓ x.2 y.2 h)
  set Ω : Set ((Fin b → ℝ) × (Fin ℓ → ℝ)) := orthant b ×ˢ orthant ℓ with hΩ
  have hopen : IsOpen Ω := by
    rw [hΩ, orthant_eq, orthant_eq]
    exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).prod
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi)
  have hconn : IsPreconnected Ω := by
    rw [hΩ, orthant_eq, orthant_eq]
    exact ((convex_pi fun _ _ => convex_Ioi _).prod
      (convex_pi fun _ _ => convex_Ioi _)).isPreconnected
  have hnonempty : Ω.Nonempty :=
    ⟨(fun _ => 1, fun _ => 1), fun _ => one_pos, fun _ => one_pos⟩
  set F : (Fin b → ℝ) × (Fin ℓ → ℝ) → Matrix (Fin b × Fin ℓ) (Fin b × Fin ℓ) ℝ :=
    fun w => Fmat k ℓ (Tmat μ w.1) (Tmat ν w.2) with hF
  have hpow : ∀ {n : ℕ} (T : (Fin b → ℝ) × (Fin ℓ → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, AnalyticOnNhd ℝ (fun w => T w i j) Ω) →
      ∀ a i j, AnalyticOnNhd ℝ (fun w => (T w ^ a) i j) Ω := by
    intro n T hT a
    induction a with
    | zero =>
      intro i j
      simp only [pow_zero]
      exact analyticOnNhd_const
    | succ a ih =>
      intro i j w hw
      simp only [pow_succ, mul_apply]
      exact Finset.analyticAt_fun_sum _ fun m _ => (ih i m w hw).fun_mul (hT m j w hw)
  have hT1 : ∀ i j, AnalyticOnNhd ℝ (fun w => Tmat μ w.1 i j) Ω := fun i j w hw =>
    (analytic_Tmat hμ i j w.1 hw.1).comp analyticAt_fst
  have hT2 : ∀ i j, AnalyticOnNhd ℝ (fun w => Tmat ν w.2 i j) Ω := fun i j w hw =>
    (analytic_Tmat hν i j w.2 hw.2).comp analyticAt_snd
  have hFa : ∀ x y, AnalyticOnNhd ℝ (fun w => F w x y) Ω := by
    intro x y w hw
    simp only [hF, Fmat_apply]
    exact Finset.analyticAt_fun_sum _ fun d _ => analyticAt_const.fun_mul
      ((hpow _ hT1 _ _ _ w hw).fun_mul (hpow _ hT2 _ _ _ w hw))
  have hsymm : ∀ w, (F w).IsSymm := by
    intro w
    refine IsSymm.ext fun x y => ?_
    simp only [hF, Fmat_apply]
    refine sum_congr rfl fun d _ => ?_
    rw [pow_symm (Tmat_symm _), pow_symm (Tmat_symm (μ := ν) _)]
  classical
  set E := univ.filter (fun e : (Fin b × Fin ℓ) × (Fin b × Fin ℓ) =>
    (graphPower (grid b ℓ) k).Adj e.1 e.2) with hE
  have hwit : ∀ e ∈ E, ∃ w ∈ Ω, F w e.1 e.2 ≠ 0 := by
    rintro ⟨x, y⟩ he
    rw [hE, mem_filter, grid_power_adj] at he
    have hd := he.2.2
    have mm : ∀ {n : ℕ} (i j : Fin n), (max i j).val - (min i j).val = Nat.dist i j := by
      intro n i j
      rcases le_total i j with h | h
      · rw [max_eq_right h, min_eq_left h, Nat.dist_eq_sub_of_le (Fin.le_def.1 h)]
      · rw [max_eq_left h, min_eq_right h, Nat.dist_eq_sub_of_le_right (Fin.le_def.1 h)]
    obtain ⟨u, hu, v, hv, h⟩ := Fmat_edge k ℓ b hbℓ hkℓ (min x.1 y.1) (max x.1 y.1)
      (min x.2 y.2) (max x.2 y.2) min_le_max min_le_max (by rw [mm, mm]; exact hd)
    refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
    have swap : ∀ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ), T.IsSymm → ∀ (a : ℕ) (i j : Fin n),
        (T ^ a) (min i j) (max i j) = (T ^ a) i j := by
      intro n T hT a i j
      rcases le_total i j with h | h
      · rw [max_eq_right h, min_eq_left h]
      · rw [max_eq_left h, min_eq_right h, pow_symm hT]
    have : F (u, v) x y = Fmat k ℓ (Tmat μ u) (Tmat ν v) (min x.1 y.1, min x.2 y.2)
        (max x.1 y.1, max x.2 y.2) := by
      simp only [hF, Fmat_apply]
      refine sum_congr rfl fun d _ => ?_
      rw [swap _ (Tmat_symm _), swap _ (Tmat_symm (μ := ν) _)]
    rw [this]
    exact h
  obtain ⟨w, hw, hall⟩ := exists_all_ne_zero hopen hconn hnonempty E
    (fun e w => F w e.1 e.2) (fun e _ => hFa e.1 e.2) hwit
  refine ⟨F w, ⟨hsymm w, fun x y hxy => ?_⟩, ?_⟩
  · constructor
    · intro h
      rw [grid_power_adj]
      refine ⟨hxy, ?_⟩
      by_contra hlt
      exact h (Fmat_nonedge k ℓ b (Tmat_jacobi hμ hw.1) (Tmat_jacobi hν hw.2) x y
        (not_le.1 hlt))
    · intro h
      exact hall (x, y) (mem_filter.2 ⟨mem_univ _, h⟩)
  · have h1 := Fmat_nullity k ℓ b hbℓ hkℓ (Qmat_orth hμ hw.1) (Qmat_orth hν hw.2)
    rw [← Tmat_eq, ← Tmat_eq] at h1
    exact h1

/-! ## The theorem -/

lemma grid_values_of_le (b ℓ k : ℕ) (hbℓ : b ≤ ℓ) (hk : 1 ≤ k) (hkℓ : k < ℓ) :
    zeroForcingNumber (graphPower (grid b ℓ) k) = b * k ∧
      maxNullity (graphPower (grid b ℓ) k) = b * k := by
  obtain ⟨A, hA, hn⟩ := exists_matrix b ℓ k hbℓ hkℓ
  have h1 : b * k ≤ maxNullity (graphPower (grid b ℓ) k) := hn ▸ nullity_le_maxNullity hA
  have h2 := maxNullity_le_zeroForcingNumber (graphPower (grid b ℓ) k)
  have h3 := zeroForcingNumber_grid_le b ℓ k hk
  omega

lemma grid_values (b ℓ k : ℕ) (hk : 1 ≤ k) (h : k + 1 ≤ max b ℓ) :
    zeroForcingNumber (graphPower (grid b ℓ) k) = k * min b ℓ ∧
      maxNullity (graphPower (grid b ℓ) k) = k * min b ℓ := by
  rcases le_total b ℓ with hbℓ | hbℓ
  · rw [max_eq_right hbℓ] at h
    rw [min_eq_left hbℓ, mul_comm]
    exact grid_values_of_le b ℓ k hbℓ hk h
  · rw [max_eq_left hbℓ] at h
    rw [min_eq_right hbℓ, mul_comm]
    obtain ⟨A, hA, hn⟩ := exists_matrix ℓ b k hbℓ h
    obtain ⟨B, hB, hBn⟩ := exists_pattern_of_iso (gridSwap ℓ b k) hA
    have h1 : ℓ * k ≤ maxNullity (graphPower (grid b ℓ) k) :=
      hn ▸ hBn ▸ nullity_le_maxNullity hB
    have h2 := maxNullity_le_zeroForcingNumber (graphPower (grid b ℓ) k)
    have h3 := (grid_values_of_le ℓ b k hbℓ hk h).1
    rw [zeroForcingNumber_iso (gridSwap b ℓ k)]
    rw [zeroForcingNumber_iso (gridSwap b ℓ k)] at h2
    omega

/-- **Theorem.** `Z((P_b □ P_ℓ)^k) = k · min b ℓ` whenever `max b ℓ ≥ k + 1`. -/
theorem zeroForcingNumber_grid_power (b ℓ k : ℕ) (_hb : 1 ≤ b) (_hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (h : k + 1 ≤ max b ℓ) :
    zeroForcingNumber (graphPower (grid b ℓ) k) = k * min b ℓ :=
  (grid_values b ℓ k hk h).1

/-- **Theorem.** `M((P_b □ P_ℓ)^k) = k · min b ℓ` whenever `max b ℓ ≥ k + 1`. -/
theorem maxNullity_grid_power (b ℓ k : ℕ) (_hb : 1 ≤ b) (_hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (h : k + 1 ≤ max b ℓ) :
    maxNullity (graphPower (grid b ℓ) k) = k * min b ℓ :=
  (grid_values b ℓ k hk h).2

/-- The printed Conjecture 12, `Z = bk` for `ℓ ≥ k + 1`, holds exactly when `b ≤ ℓ`. -/
theorem printed_conjecture_iff (b ℓ k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (hℓ : k + 1 ≤ ℓ) :
    zeroForcingNumber (graphPower (grid b ℓ) k) = b * k ↔ b ≤ ℓ := by
  rw [zeroForcingNumber_grid_power b ℓ k hb (by omega) hk (le_max_of_le_right hℓ), mul_comm b]
  constructor
  · intro h
    have := Nat.eq_of_mul_eq_mul_left hk h
    omega
  · intro h
    rw [min_eq_left h]

/-- **Minimum rank.** For `b ≤ ℓ` and `k ≤ ℓ - 1`, `mr((P_b □ P_ℓ)^k) = b (ℓ - k)`. -/
theorem minRank_grid_power (b ℓ k : ℕ) (hbℓ : b ≤ ℓ) (hk : 1 ≤ k) (hkℓ : k < ℓ) :
    minRank (graphPower (grid b ℓ) k) = b * (ℓ - k) := by
  obtain ⟨A, hA, hn⟩ := exists_matrix b ℓ k hbℓ hkℓ
  have hM := (grid_values_of_le b ℓ k hbℓ hk hkℓ).2
  have hcard : Fintype.card (Fin b × Fin ℓ) = b * ℓ := by simp
  have key : ∀ B ∈ patternMatrices (graphPower (grid b ℓ) k), b * (ℓ - k) ≤ B.rank := by
    intro B hB
    have h1 := nullity_le_maxNullity hB
    have h2 := rank_add_nullity B
    rw [Nat.mul_sub]
    omega
  have hr : A.rank = b * (ℓ - k) := by
    have h2 := rank_add_nullity A
    rw [Nat.mul_sub]
    omega
  apply le_antisymm
  · exact Nat.sInf_le ⟨A, hA, hr⟩
  · exact le_csInf ⟨_, A, hA, rfl⟩ (by rintro _ ⟨B, hB, rfl⟩; exact key B hB)

/-- **The range of `k` is best possible.** -/
theorem range_best_possible (b ℓ k : ℕ) (hk : 1 ≤ k) (h : max b ℓ ≤ k) (hbℓ : 2 ≤ b * ℓ) :
    zeroForcingNumber (graphPower (grid b ℓ) k) < k * min b ℓ := by
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; simp at hbℓ)
  have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero (by rintro rfl; simp at hbℓ)
  have edge : ∃ x y : Fin b × Fin ℓ, (graphPower (grid b ℓ) k).Adj x y := by
    rcases Nat.lt_or_ge 1 b with h2 | h2
    · refine ⟨(⟨0, hb⟩, ⟨0, hℓ⟩), (⟨1, h2⟩, ⟨0, hℓ⟩), (grid_power_adj _ _).2 ⟨?_, ?_⟩⟩
      · simp [Prod.ext_iff]
      · show Nat.dist 0 1 + Nat.dist 0 0 ≤ k
        rw [Nat.dist_self, Nat.dist_eq_sub_of_le (Nat.zero_le 1)]
        omega
    · have h3 : 1 < ℓ := by
        have : b = 1 := by omega
        rw [this, one_mul] at hbℓ
        omega
      refine ⟨(⟨0, hb⟩, ⟨0, hℓ⟩), (⟨0, hb⟩, ⟨1, h3⟩), (grid_power_adj _ _).2 ⟨?_, ?_⟩⟩
      · simp [Prod.ext_iff]
      · show Nat.dist 0 0 + Nat.dist 0 1 ≤ k
        rw [Nat.dist_self, Nat.dist_eq_sub_of_le (Nat.zero_le 1)]
        omega
  obtain ⟨x, y, hxy⟩ := edge
  have h1 := zeroForcingNumber_lt_card hxy
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  refine lt_of_lt_of_le h1 ?_
  rcases le_total b ℓ with hle | hle
  · rw [min_eq_left hle, mul_comm k]
    exact Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) h)
  · rw [min_eq_right hle]
    exact Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) h)

/-- **Why two variables.** If `h` is a nonzero polynomial of degree at most `k` and
`h(A ⊗ I + I ⊗ B)` has nullity at least `bk`, where `A`, `B` are symmetric with simple spectra of
sizes `b` and `ℓ`, then `k ≤ ℓ - b + 1`. -/
theorem one_variable_obstruction (b ℓ k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (μ : Fin b → ℝ) (ν : Fin ℓ → ℝ) (hμ : Function.Injective μ) (hν : Function.Injective ν)
    (A : Matrix (Fin b) (Fin b) ℝ) (B : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) (hAs : A.charpoly = specPoly μ)
    (hBs : B.charpoly = specPoly ν) (h : ℝ[X]) (h0 : h ≠ 0) (hd : h.natDegree ≤ k)
    (hn : b * k ≤ nullity (aeval (A ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)
      + (1 : Matrix (Fin b) (Fin b) ℝ) ⊗ₖ B) h)) :
    k + b ≤ ℓ + 1 := by
  obtain ⟨P, hP, hAP⟩ := symm_diagonalize hA hμ hAs
  obtain ⟨Q, hQ, hBQ⟩ := symm_diagonalize hB hν hBs
  set W := P ⊗ₖ Q with hW
  have hWo : W * Wᵀ = 1 := kron_orth hP hQ
  have hWo' : Wᵀ * W = 1 := mul_eq_one_comm.1 hWo
  set e : Fin b × Fin ℓ → ℝ := fun x => μ x.1 + ν x.2 with he
  have hsum : A ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) + (1 : Matrix (Fin b) (Fin b) ℝ) ⊗ₖ B
      = Wᵀ * diagonal e * W := by
    have h1 : diagonal e = diagonal μ ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)
        + (1 : Matrix (Fin b) (Fin b) ℝ) ⊗ₖ diagonal ν := by
      rw [← diagonal_one, ← diagonal_one, diagonal_kronecker_diagonal,
        diagonal_kronecker_diagonal, diagonal_add]
      simp [he]
    have h2 : Pᵀ * 1 * P = 1 := by rw [Matrix.mul_one, mul_eq_one_comm.1 hP]
    have h3 : Qᵀ * 1 * Q = 1 := by rw [Matrix.mul_one, mul_eq_one_comm.1 hQ]
    rw [h1, Matrix.mul_add, Matrix.add_mul, hW, ← kroneckerMap_transpose]
    simp only [← mul_kronecker_mul]
    rw [h2, h3, ← hAP, ← hBQ]
  have hpow : ∀ a : ℕ, (Wᵀ * diagonal e * W) ^ a = Wᵀ * diagonal (fun x => e x ^ a) * W := by
    intro a
    induction a with
    | zero => simp [hWo']
    | succ a ih =>
      have h1 : diagonal (fun x => e x ^ (a + 1))
          = diagonal (fun x => e x ^ a) * diagonal e := by
        rw [diagonal_mul_diagonal]
        simp only [pow_succ]
      rw [pow_succ, ih, h1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wᵀ, hWo, Matrix.one_mul]
  have haev : aeval (Wᵀ * diagonal e * W) h = Wᵀ * diagonal (fun x => h.eval (e x)) * W := by
    have h1 : diagonal (fun x => h.eval (e x))
        = ∑ i ∈ range (h.natDegree + 1), h.coeff i • diagonal (fun x => e x ^ i) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        simp only [diagonal_apply_eq, eval_eq_sum_range]
      · simp [hxy]
    rw [aeval_eq_sum_range, h1, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [hpow, mul_smul_comm, smul_mul_assoc]
  rw [hsum, haev, rank_conj_diagonal hWo] at hn
  set R := h.roots.toFinset with hR
  have hRc : R.card ≤ k :=
    (Multiset.toFinset_card_le _).trans ((card_roots' h).trans hd)
  set L := univ.image μ with hL
  set L' := univ.image ν with hL'
  have hLc : L.card = b := by rw [hL, card_image_of_injective _ hμ, card_univ, Fintype.card_fin]
  have hL'c : L'.card = ℓ := by
    rw [hL', card_image_of_injective _ hν, card_univ, Fintype.card_fin]
  set Z := univ.filter fun x => h.eval (e x) = 0 with hZ
  have hmaps : ∀ x ∈ Z, e x ∈ R := fun x hx => by
    rw [hR, Multiset.mem_toFinset, mem_roots h0]
    exact (mem_filter.1 hx).2
  have hfib : ∀ c ∈ R, (Z.filter fun x => e x = c).card ≤ b := by
    intro c _
    refine le_trans (card_le_card_of_injOn (fun x => x.1) (t := univ) (fun _ _ => mem_univ _) ?_)
      (by simp)
    intro x hx y hy hxy
    have h1 := (mem_filter.1 hx).2
    have h2 := (mem_filter.1 hy).2
    simp only [he] at h1 h2
    have hxy' : x.1 = y.1 := hxy
    refine Prod.ext hxy' (hν ?_)
    rw [hxy'] at h1
    linarith
  have hZc := card_eq_sum_card_fiberwise (s := Z) (t := R) (f := e) hmaps
  have hle : Z.card ≤ R.card * b := by
    rw [hZc]
    exact (sum_le_card_nsmul _ _ _ hfib).trans_eq (smul_eq_mul _ _)
  have hRk : R.card = k := by
    refine le_antisymm hRc (Nat.le_of_mul_le_mul_right ?_ hb)
    rw [mul_comm]
    exact hn.trans hle
  have hfull : ∀ c ∈ R, (Z.filter fun x => e x = c).card = b := by
    intro c hc
    refine le_antisymm (hfib c hc) (not_lt.1 fun hlt => ?_)
    have h1 : ∑ d ∈ R, (Z.filter fun x => e x = d).card < ∑ _d ∈ R, b :=
      sum_lt_sum hfib ⟨c, hc, hlt⟩
    rw [← hZc, sum_const, smul_eq_mul, hRk, mul_comm] at h1
    omega
  have hsub : R + L.image (fun x => -x) ⊆ L' := by
    intro z hz
    obtain ⟨c, hc, m, hm, rfl⟩ := Finset.mem_add.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hm
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    have himg : (Z.filter fun x => e x = c).image Prod.fst = univ := by
      refine eq_of_subset_of_card_le (subset_univ _) ?_
      rw [card_image_of_injOn, hfull c hc, card_univ, Fintype.card_fin]
      intro x hx y hy hxy
      have h1 := (mem_filter.1 hx).2
      have h2 := (mem_filter.1 hy).2
      simp only [he] at h1 h2
      refine Prod.ext hxy (hν ?_)
      rw [hxy] at h1
      linarith
    have hi : i ∈ (Z.filter fun x => e x = c).image Prod.fst := by
      rw [himg]; exact mem_univ i
    obtain ⟨y, hy, hyi⟩ := mem_image.1 hi
    have h1 := (mem_filter.1 hy).2
    simp only [he, hyi] at h1
    refine mem_image.2 ⟨y.2, mem_univ _, ?_⟩
    linarith
  have hRne : R.Nonempty := card_pos.1 (by omega)
  have hLne : (L.image fun x => -x).Nonempty := (card_pos.1 (by omega : 0 < L.card)).image _
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hRne hLne
  have h2 := card_le_card hsub
  rw [card_image_of_injective _ neg_injective, hRk, hLc] at hcd
  omega

/-! ### Further statements and sanity checks -/

section Further

/-- The written proof says that `f` has total degree exactly `k`. -/
theorem fpoly_totalDegree (k ℓ : ℕ) (hkℓ : k < ℓ) : (fpoly k ℓ).totalDegree = k := by
  have hsum : ∀ d : Fin 2 →₀ ℕ, (d.sum fun _ e => e) = d 0 + d 1 := fun d => by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  refine le_antisymm (Finset.sup_le fun d hd => ?_) ?_
  · rw [hsum]
    exact fpoly_degree k ℓ d hd
  · have h := lemma2 k ℓ 0 hkℓ (Nat.zero_le _)
    have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
    rw [hsum] at this
    simpa [xy] using this

/-- `dd` agrees with the definition of the divided difference in the written proof: the top
coefficient of the interpolating polynomial, for an arbitrary function `h`. -/
theorem dd_eq_coeff_interpolate (X : Finset ℝ) (h : ℝ → ℝ) :
    dd X h = (Lagrange.interpolate X id h).coeff (X.card - 1) := by
  have hinj : Set.InjOn (id : ℝ → ℝ) X := Function.injective_id.injOn
  rw [Lagrange.coeff_eq_sum (v := id) hinj (Lagrange.degree_interpolate_lt h hinj), dd]
  refine sum_congr rfl fun x hx => ?_
  have := Lagrange.eval_interpolate_at_node h hinj hx
  simp only [id_eq] at this ⊢
  rw [this]

/-- The identity `mr(G) + M(G) = |V|`, which ties the three matrix definitions together. -/
theorem minRank_add_maxNullity {V : Type*} [Fintype V] (G : SimpleGraph V) :
    minRank G + maxNullity G = Fintype.card V := by
  classical
  have hne : (patternMatrices G).Nonempty := by
    refine ⟨G.adjMatrix ℝ, G.isSymm_adjMatrix, fun x y _ => ?_⟩
    simp [SimpleGraph.adjMatrix_apply]
  have hbdd : BddAbove (nullity '' patternMatrices G) :=
    ⟨Fintype.card V, by rintro _ ⟨B, _, rfl⟩; exact nullity_le_card B⟩
  obtain ⟨A, hA, hAn⟩ : maxNullity G ∈ nullity '' patternMatrices G :=
    Nat.sSup_mem (hne.image _) hbdd
  obtain ⟨B, hB, hBr⟩ : minRank G ∈ Matrix.rank '' patternMatrices G :=
    Nat.sInf_mem (hne.image _)
  have h1 : minRank G ≤ A.rank := Nat.sInf_le ⟨A, hA, rfl⟩
  have h2 := nullity_le_maxNullity hB
  have h3 := rank_add_nullity A
  have h4 := rank_add_nullity B
  omega

/-- The case `(b, ℓ, k) = (3, 2, 1)`: the value is `2`, not the printed `b k = 3`. -/
theorem zeroForcingNumber_grid_three_two_one :
    zeroForcingNumber (graphPower (grid 3 2) 1) = 2 :=
  zeroForcingNumber_grid_power 3 2 1 (by omega) (by omega) le_rfl (by omega)

/-- Conjecture 12 as printed is false. -/
theorem printed_conjecture_false :
    ¬ ∀ b ℓ k : ℕ, 1 ≤ b → 1 ≤ k → k + 1 ≤ ℓ →
      zeroForcingNumber (graphPower (grid b ℓ) k) = b * k := fun h => by
  have h1 := h 3 2 1 (by omega) le_rfl le_rfl
  rw [zeroForcingNumber_grid_three_two_one] at h1
  omega

end Further

end GridPowerZeroForcing
