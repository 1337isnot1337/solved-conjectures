import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Ruzsa's exponent question for higher sumsets

For finite nonempty `A, B` in a torsion-free abelian group with `|A| = m` and
`|A + rB| = m + D`, how large can `|A + hB| - |A + rB|` be, where `1 ≤ r < h`?

`excessValues G r h m D` is the set of values of `|A + hB| - |A + rB|` over such pairs. The pair
`(m, D)` is attainable when this set is nonempty.

* `theorem1`: for `1 ≤ D ≤ m`, `r = 1`, `h = 2`, the maximum lies between `D^{3/2}/24` and
  `D √((1 + 2D + D²/m)/2)`.
* `excess_le_order`: the upper bound `≪_{r,h} D [D (1 + D/m)^{p-1}]^{1-1/p}`, `p = h/r`.
* `theorem2`: for attainable pairs with `m ≥ 1` and `D > 0` the maximum has order `D^{2-r/h}`
  if `D ≤ m` and `m^{2-r/h} (D/m)^{h/r}` if `D ≥ m`, with constants depending only on `r, h`.
* `excess_eq_zero`, `not_attainable`, `attainable_of_le`, `finite_not_attainable`: the remaining
  claims about which pairs occur.
* `excessValues_eq_int`: every nontrivial torsion-free group gives the same values as `ℤ`.
* `exists_card_nsmul_eq`: for all large `T` some `B ⊆ ℤ` has `|rB| = T` and `|hB| ≫ T^{h/r}`.

`pluennecke` proves Plünnecke's inequality between two arbitrary orders, which Mathlib has only
from order one. The proof is Petridis's minimum-weight separating set argument.

The theorems requiring the groups to be nontrivial do so because the trivial group has only one
finite nonempty set.

Written results: `results/ruzsa-higher-sumsets`.
-/

namespace RuzsaHigherSumsets

open Finset
open scoped Pointwise

/-! ## Plünnecke's inequality between two arbitrary orders

The proof follows G. Petridis, *Plünnecke's inequality*: a separating set of minimum weight in
the addition graph may be taken inside the bottom and top layers. -/

section Pluennecke

/-- The elementary counting step. `E v w` is a bipartite graph between `U` and `W`, every `T ⊆ U`
has at least `c·|T|` neighbours, and `δ v` is at least one and at most the degree of every
neighbour of `v`. -/
lemma layer_count {α β : Type*} [DecidableEq β] (U : Finset α) (W : Finset β) (N : α → Finset β)
    (hN : ∀ v ∈ U, N v ⊆ W) (c : ℝ)
    (hexp : ∀ T ⊆ U, c * (T.card : ℝ) ≤ (T.biUnion N).card)
    (δ : α → ℕ) (hδ1 : ∀ v ∈ U, 1 ≤ δ v)
    (hδ : ∀ v ∈ U, ∀ w ∈ N v, δ v ≤ (U.filter fun u => w ∈ N u).card) :
    c * (∑ v ∈ U, (δ v : ℝ)) + ((U.biUnion N).card - c * U.card)
      ≤ ∑ v ∈ U, ((N v).card : ℝ) := by
  classical
  set M := (∑ v ∈ U, δ v) + 1 with hM
  have hδM : ∀ v ∈ U, δ v ≤ M := fun v hv => by
    have := single_le_sum (fun i _ => Nat.zero_le (δ i)) hv
    omega
  have layer : ∑ v ∈ U, δ v = ∑ k ∈ range M, (U.filter fun v => k < δ v).card := by
    have h1 : ∀ v ∈ U, δ v = ∑ k ∈ range M, if k < δ v then 1 else 0 := by
      intro v hv
      rw [sum_boole]
      have : (range M).filter (fun k => k < δ v) = range (δ v) := by
        ext k
        simp only [mem_filter, mem_range]
        have := hδM v hv
        omega
      simp [this]
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun k _ => by rw [sum_boole]; simp
  set deg : β → ℕ := fun w => (U.filter fun u => w ∈ N u).card with hdeg
  have hdegsum : ∑ w ∈ W, deg w = ∑ v ∈ U, (N v).card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := W)
      (fun v w => w ∈ N v)
    simp only [bipartiteAbove, bipartiteBelow] at h
    rw [show (∑ w ∈ W, deg w) = ∑ b ∈ W, (U.filter fun a => b ∈ N a).card from rfl, ← h]
    refine sum_congr rfl fun v hv => ?_
    rw [filter_mem_eq_inter, inter_eq_right.2 (hN v hv)]
  have hupper : ∑ k ∈ range M, (W.filter fun w => k < deg w).card ≤ ∑ w ∈ W, deg w := by
    have h1 : ∑ k ∈ range M, (W.filter fun w => k < deg w).card
        = ∑ w ∈ W, ((range M).filter fun k => k < deg w).card := by
      exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := range M) (t := W)
        (fun k w => k < deg w)
    rw [h1]
    refine sum_le_sum fun w _ => ?_
    calc ((range M).filter fun k => k < deg w).card ≤ (range (deg w)).card := by
          refine card_le_card fun k hk => ?_
          simp only [mem_filter, mem_range] at hk ⊢
          exact hk.2
      _ = deg w := card_range _
  have hsub : ∀ k, (U.filter fun v => k < δ v).biUnion N ⊆ W.filter fun w => k < deg w := by
    intro k w hw
    obtain ⟨v, hv, hwv⟩ := mem_biUnion.1 hw
    rw [mem_filter] at hv ⊢
    exact ⟨hN v hv.1 hwv, lt_of_lt_of_le hv.2 (hδ v hv.1 w hwv)⟩
  have hstep : ∀ k ∈ range M, c * ((U.filter fun v => k < δ v).card : ℝ)
      + (if k = 0 then (((U.biUnion N).card : ℝ) - c * U.card) else 0)
      ≤ ((W.filter fun w => k < deg w).card : ℝ) := by
    intro k _
    split_ifs with hk
    · subst hk
      have h0 : U.filter (fun v => 0 < δ v) = U := filter_true_of_mem fun v hv => hδ1 v hv
      rw [h0]
      have h2 := hsub 0
      rw [h0] at h2
      have h3 : ((U.biUnion N).card : ℝ) ≤ ((W.filter fun w => 0 < deg w).card : ℝ) := by
        exact_mod_cast card_le_card h2
      linarith
    · rw [add_zero]
      refine (hexp _ (filter_subset _ _)).trans ?_
      exact_mod_cast card_le_card (hsub k)
  have htot := sum_le_sum hstep
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq' (range M),
    ite_eq_left (mem_range.2 (by omega))] at htot
  have e1 : ∑ x ∈ range M, ((U.filter fun v => x < δ v).card : ℝ) = ∑ v ∈ U, (δ v : ℝ) := by
    exact_mod_cast layer.symm
  rw [e1] at htot
  refine htot.trans ?_
  exact_mod_cast hupper.trans_eq hdegsum

variable {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (h : ℕ)

/-- Vertices of layer `i` reachable from layer zero along paths avoiding `S`. -/
def reach (S : ℕ → Finset G) : ℕ → Finset G
  | 0 => A \ S 0
  | i + 1 => (reach S i + B) \ S (i + 1)

lemma reach_subset (S : ℕ → Finset G) (i : ℕ) : reach A B S i ⊆ A + i • B := by
  induction i with
  | zero => simp [reach]
  | succ i ih =>
    rw [succ_nsmul, ← add_assoc]
    exact sdiff_subset.trans (add_subset_add_right ih)

/-- `S` is a separating set of the addition graph with `h + 1` layers. -/
def IsSep (S : ℕ → Finset G) : Prop :=
  (∀ i ≤ h, S i ⊆ A + i • B) ∧ (∀ i, h < i → S i = ∅) ∧ reach A B S h = ∅

/-- The weight of a set of vertices, a vertex of layer `i` weighing `c⁻¹ ^ i`. -/
noncomputable def wt (c : ℝ) (S : ℕ → Finset G) : ℝ :=
  ∑ i ∈ range (h + 1), (S i).card * c⁻¹ ^ i

lemma exists_min_sep (c : ℝ) (S₀ : ℕ → Finset G) (hS₀ : IsSep A B h S₀) :
    ∃ S, IsSep A B h S ∧ ∀ S', IsSep A B h S' → wt h c S ≤ wt h c S' := by
  classical
  set fam := (Fintype.piFinset fun i : Fin (h + 1) => (A + (i : ℕ) • B).powerset).image
    (fun g i => if hi : i < h + 1 then g ⟨i, hi⟩ else ∅) with hfam
  have mem : ∀ S, IsSep A B h S → S ∈ fam := by
    intro S hS
    refine mem_image.2 ⟨fun i => S i, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i => mem_powerset.2 (hS.1 i (by omega))
    · funext i
      split_ifs with hi
      · rfl
      · exact (hS.2.1 i (by omega)).symm
  obtain ⟨S, hS, hmin⟩ := exists_min_image (fam.filter (IsSep A B h)) (wt h c)
    ⟨S₀, mem_filter.2 ⟨mem _ hS₀, hS₀⟩⟩
  exact ⟨S, (mem_filter.1 hS).2, fun S' hS' => hmin S' (mem_filter.2 ⟨mem _ hS', hS'⟩)⟩

omit [AddCommGroup G] [DecidableEq G] in
lemma wt_update (c : ℝ) (hc : 0 < c) (S S' : ℕ → Finset G) (j k : ℕ) (hj : j ≤ h) (hk : k ≤ h)
    (hjk : j ≠ k) (hother : ∀ i, i ≠ j → i ≠ k → S' i = S i) (x y : ℕ)
    (hx : (S' j).card + x ≤ (S j).card) (hy : (S' k).card ≤ (S k).card + y) :
    wt h c S' ≤ wt h c S - x * c⁻¹ ^ j + y * c⁻¹ ^ k := by
  have key : ∀ i ∈ range (h + 1), ((S' i).card : ℝ) * c⁻¹ ^ i
      ≤ (S i).card * c⁻¹ ^ i - (if i = j then (x : ℝ) * c⁻¹ ^ j else 0)
        + (if i = k then (y : ℝ) * c⁻¹ ^ k else 0) := by
    intro i _
    have hp : (0 : ℝ) ≤ c⁻¹ ^ i := by positivity
    by_cases h1 : i = j
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right hjk, add_zero, ← sub_mul]
      refine mul_le_mul_of_nonneg_right ?_ hp
      have : ((S' i).card : ℝ) + x ≤ (S i).card := by exact_mod_cast hx
      linarith
    · by_cases h2 : i = k
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, sub_zero, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ hp
        exact_mod_cast hy
      · rw [ite_eq_right h1, ite_eq_right h2, hother i h1 h2]
        linarith
  have := sum_le_sum key
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq' (range (h + 1)),
    sum_ite_eq' (range (h + 1)), ite_eq_left (mem_range.2 (by omega)),
    ite_eq_left (mem_range.2 (by omega))] at this
  exact this

/-- With the middle layers above `i` empty, an unblocked continuation reaches the top. -/
lemma reach_top (S : ℕ → Finset G) :
    ∀ d i, i + d = h → (∀ l, i < l → l < h → S l = ∅) → ∀ x ∈ reach A B S i,
      ∀ y ∈ d • B, (d ≠ 0 → x + y ∉ S h) → x + y ∈ reach A B S h := by
  intro d
  induction d with
  | zero =>
    intro i hi _ x hx y hy _
    rw [zero_nsmul, mem_zero] at hy
    subst hy
    rw [add_zero, ← hi]
    exact hx
  | succ d ih =>
    intro i hi hS x hx y hy hout
    rw [succ_nsmul'] at hy
    obtain ⟨b, hb, y', hy', rfl⟩ := mem_add.1 hy
    have hxb : x + b ∈ reach A B S (i + 1) := by
      refine mem_sdiff.2 ⟨add_mem_add hx hb, ?_⟩
      by_cases hd : d = 0
      · subst hd
        rw [zero_nsmul, mem_zero] at hy'
        subst hy'
        have := hout (by omega)
        rw [add_zero] at this
        rwa [show i + 1 = h by omega]
      · rw [hS (i + 1) (by omega) (by omega)]
        exact notMem_empty _
    have := ih (i + 1) (by omega) (fun l hl hl' => hS l (by omega) hl') _ hxb y' hy'
      (fun _ => by rw [add_assoc]; exact hout (by omega))
    rwa [add_assoc] at this

/-- Separating sets of minimum weight can be pushed to the bottom and top layers. -/
lemma push_down (c : ℝ) (hc : 0 < c) :
    ∀ j, j < h → ∀ S, IsSep A B h S → (∀ S', IsSep A B h S' → wt h c S ≤ wt h c S') →
      (∀ i, j < i → i < h → S i = ∅) →
      ∃ T, IsSep A B h T ∧ (∀ S', IsSep A B h S' → wt h c T ≤ wt h c S') ∧
        ∀ i, 0 < i → i < h → T i = ∅ := by
  intro j
  induction j with
  | zero => exact fun _ S hS hmin hz => ⟨S, hS, hmin, hz⟩
  | succ j ih =>
    intro hj S hS hmin hz
    set U1 := S (j + 1) with hU1
    set R := reach A B S with hR
    have hRh : R h = ∅ := hS.2.2
    have hz' : ∀ i, j + 1 < i → i < h → S i = ∅ := hz
    let N : G → Finset G := fun v => (v +ᵥ B).filter fun w => ∃ y ∈ (h - (j + 2)) • B, w + y ∉ S h
    let P : G → Finset G := fun v => (R j).filter fun u => ∃ b ∈ B, u + b = v
    have hcpow : ∀ n : ℕ, 0 < c⁻¹ ^ n := fun n => pow_pos (inv_pos.2 hc) n
    -- replacing a part of the layer by its predecessors
    have back : ∀ T ⊆ U1, IsSep A B h
        (Function.update (Function.update S (j + 1) (U1 \ T)) j (S j ∪ T.biUnion P)) := by
      intro T hT
      set S' := Function.update (Function.update S (j + 1) (U1 \ T)) j (S j ∪ T.biUnion P)
        with hS'
      have S'j : S' j = S j ∪ T.biUnion P := by simp [hS']
      have S'j1 : S' (j + 1) = U1 \ T := by simp [hS']
      have S'ne : ∀ i, i ≠ j → i ≠ j + 1 → S' i = S i := fun i h1 h2 => by
        rw [hS', Function.update_of_ne h1, Function.update_of_ne h2]
      have low : ∀ i ≤ j, reach A B S' i ⊆ R i := by
        intro i
        induction i with
        | zero =>
          intro _
          rw [hR]
          refine sdiff_subset_sdiff Subset.rfl ?_
          by_cases h0 : j = 0
          · subst h0; rw [S'j]; exact subset_union_left
          · rw [S'ne 0 (by omega) (by omega)]
        | succ i ihi =>
          intro hi
          rw [hR]
          refine sdiff_subset_sdiff (add_subset_add_right (ihi (by omega))) ?_
          by_cases h0 : j = i + 1
          · rw [← h0, S'j]; exact subset_union_left
          · rw [S'ne (i + 1) (by omega) (by omega)]
      have high : ∀ i, j + 1 ≤ i → reach A B S' i ⊆ R i := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base =>
          intro x hx
          change x ∈ (reach A B S' j + B) \ S' (j + 1) at hx
          rw [mem_sdiff] at hx
          obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 hx.1
          have huR : u ∈ R j := low j le_rfl hu
          rw [hR]
          refine mem_sdiff.2 ⟨add_mem_add huR hb, fun hmem => ?_⟩
          have hT' : u + b ∈ T := by
            by_contra hnot
            exact hx.2 (by rw [S'j1]; exact mem_sdiff.2 ⟨hmem, hnot⟩)
          have : u ∈ S' j := by
            rw [S'j]
            exact mem_union_right _ (mem_biUnion.2 ⟨_, hT', mem_filter.2 ⟨huR, b, hb, rfl⟩⟩)
          have hnot : u ∉ S' j := by
            cases j with
            | zero => exact (mem_sdiff.1 hu).2
            | succ j => exact (mem_sdiff.1 hu).2
          exact hnot this
        | succ i hi ihi =>
          rw [hR]
          refine sdiff_subset_sdiff (add_subset_add_right ihi) ?_
          rw [S'ne (i + 1) (by omega) (by omega)]
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · by_cases h1 : i = j
        · subst h1
          rw [S'j]
          refine union_subset (hS.1 i hi) (biUnion_subset.2 fun v _ => ?_)
          exact (filter_subset _ _).trans (reach_subset A B S i)
        · by_cases h2 : i = j + 1
          · subst h2
            rw [S'j1]
            exact sdiff_subset.trans (hS.1 _ hi)
          · rw [S'ne i h1 h2]
            exact hS.1 i hi
      · rw [S'ne i (by omega) (by omega)]
        exact hS.2.1 i hi
      · exact subset_empty.1 (hRh ▸ high h (by omega))
    -- replacing a part of the layer by its successors
    have forth : ∀ T ⊆ U1, IsSep A B h
        (Function.update (Function.update S (j + 1) (U1 \ T)) (j + 2)
          (S (j + 2) ∪ T.biUnion N)) := by
      intro T hT
      set S' := Function.update (Function.update S (j + 1) (U1 \ T)) (j + 2)
        (S (j + 2) ∪ T.biUnion N) with hS'
      have S'j2 : S' (j + 2) = S (j + 2) ∪ T.biUnion N := by simp [hS']
      have S'j1 : S' (j + 1) = U1 \ T := by simp [hS']
      have S'ne : ∀ i, i ≠ j + 1 → i ≠ j + 2 → S' i = S i := fun i h1 h2 => by
        rw [hS', Function.update_of_ne h2, Function.update_of_ne h1]
      have sub : ∀ i, i ≠ j + 1 → S i ⊆ S' i := by
        intro i hi
        by_cases h2 : i = j + 2
        · rw [h2, S'j2]; exact subset_union_left
        · rw [S'ne i hi h2]
      have low : ∀ i ≤ j, reach A B S' i = R i := by
        intro i
        induction i with
        | zero =>
          intro _
          simp only [hR, reach]
          rw [S'ne 0 (by omega) (by omega)]
        | succ i ihi =>
          intro hi
          simp only [hR, reach]
          rw [S'ne (i + 1) (by omega) (by omega), ← hR, ihi (by omega)]
      have mid : ∀ x ∈ reach A B S' (j + 1), x ∈ R (j + 1) ∨ x ∈ T := by
        intro x hx
        change x ∈ (reach A B S' j + B) \ S' (j + 1) at hx
        rw [mem_sdiff, low j le_rfl, S'j1] at hx
        by_cases hxT : x ∈ T
        · exact Or.inr hxT
        · refine Or.inl ?_
          rw [hR]
          exact mem_sdiff.2 ⟨hx.1, fun hm => hx.2 (mem_sdiff.2 ⟨hm, hxT⟩)⟩
      have high : ∀ i, j + 2 ≤ i → i ≤ h → ∀ x ∈ reach A B S' i,
          x ∈ R i ∨ ∀ y ∈ (h - i) • B, x + y ∈ S h := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base =>
          intro _ x hx
          change x ∈ (reach A B S' (j + 1) + B) \ S' (j + 2) at hx
          rw [mem_sdiff, S'j2, mem_union, not_or] at hx
          obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 hx.1
          rcases mid u hu with huR | huT
          · left
            rw [hR]
            exact mem_sdiff.2 ⟨add_mem_add huR hb, hx.2.1⟩
          · right
            intro y hy
            by_contra hnot
            exact hx.2.2 (mem_biUnion.2 ⟨u, huT,
              mem_filter.2 ⟨vadd_mem_vadd_finset hb, y, hy, hnot⟩⟩)
        | succ i hi ihi =>
          intro hih x hx
          change x ∈ (reach A B S' i + B) \ S' (i + 1) at hx
          rw [mem_sdiff] at hx
          obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 hx.1
          rcases ihi (by omega) u hu with huR | hblock
          · left
            rw [hR]
            exact mem_sdiff.2 ⟨add_mem_add huR hb, fun hm => hx.2 (sub (i + 1) (by omega) hm)⟩
          · right
            intro y hy
            rw [add_assoc]
            refine hblock (b + y) ?_
            rw [show h - i = (h - (i + 1)) + 1 by omega, succ_nsmul']
            exact add_mem_add hb hy
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · by_cases h1 : i = j + 2
        · subst h1
          rw [S'j2]
          refine union_subset (hS.1 _ hi) (biUnion_subset.2 fun v hv => ?_)
          refine (filter_subset _ _).trans fun w hw => ?_
          obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 hw
          rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul, ← add_assoc, vadd_eq_add]
          exact add_mem_add (hS.1 (j + 1) (by omega) (hT hv)) hb
        · by_cases h2 : i = j + 1
          · subst h2
            rw [S'j1]
            exact sdiff_subset.trans (hS.1 _ hi)
          · rw [S'ne i h2 h1]
            exact hS.1 i hi
      · rw [S'ne i (by omega) (by omega)]
        exact hS.2.1 i hi
      · refine eq_empty_of_forall_notMem fun x hx => ?_
        have hxS : x ∉ S' h := by
          have : reach A B S' h ⊆ reach A B S' h := Subset.rfl
          have key : ∀ n, ∀ z ∈ reach A B S' n, z ∉ S' n := by
            intro n z hz
            cases n with
            | zero => exact (mem_sdiff.1 hz).2
            | succ n => exact (mem_sdiff.1 hz).2
          exact key h x hx
        rcases high h (by omega) le_rfl x hx with h1 | h1
        · rw [hRh] at h1
          exact notMem_empty _ h1
        · have := h1 0 (by simp)
          rw [add_zero] at this
          exact hxS (sub h (by omega) this)
    have cardsd : ∀ T ⊆ U1, (U1 \ T).card + T.card ≤ U1.card := fun T hT =>
      (card_sdiff_add_card_eq_card hT).le
    have expF : ∀ T ⊆ U1, c * (T.card : ℝ) ≤ (T.biUnion N).card := by
      intro T hT
      have h1 := hmin _ (forth T hT)
      have h2 := wt_update h c hc S
        (Function.update (Function.update S (j + 1) (U1 \ T)) (j + 2) (S (j + 2) ∪ T.biUnion N))
        (j + 1) (j + 2) (by omega) (by omega) (by omega)
        (fun i a b => by rw [Function.update_of_ne b, Function.update_of_ne a])
        T.card (T.biUnion N).card
        (by rw [Function.update_of_ne (by omega), Function.update_self]; exact cardsd T hT)
        (by rw [Function.update_self]; exact card_union_le _ _)
      have h3 : (T.card : ℝ) * c⁻¹ ^ (j + 1) ≤ (T.biUnion N).card * c⁻¹ ^ (j + 2) := by linarith
      rw [show c⁻¹ ^ (j + 2) = c⁻¹ ^ (j + 1) * c⁻¹ from rfl] at h3
      have h4 : (T.card : ℝ) ≤ (T.biUnion N).card * c⁻¹ := by
        refine le_of_mul_le_mul_right ?_ (hcpow (j + 1))
        calc _ ≤ _ := h3
          _ = (T.biUnion N).card * c⁻¹ * c⁻¹ ^ (j + 1) := by ring
      rw [← div_eq_mul_inv, le_div_iff₀ hc] at h4
      linarith
    have expB : ∀ T ⊆ U1, c⁻¹ * (T.card : ℝ) ≤ (T.biUnion P).card := by
      intro T hT
      have h1 := hmin _ (back T hT)
      have h2 := wt_update h c hc S
        (Function.update (Function.update S (j + 1) (U1 \ T)) j (S j ∪ T.biUnion P))
        (j + 1) j (by omega) (by omega) (by omega)
        (fun i a b => by rw [Function.update_of_ne b, Function.update_of_ne a])
        T.card (T.biUnion P).card
        (by rw [Function.update_of_ne (by omega), Function.update_self]; exact cardsd T hT)
        (by rw [Function.update_self]; exact card_union_le _ _)
      have h3 : (T.card : ℝ) * c⁻¹ ^ (j + 1) ≤ (T.biUnion P).card * c⁻¹ ^ j := by linarith
      rw [show c⁻¹ ^ (j + 1) = c⁻¹ * c⁻¹ ^ j from pow_succ' _ _] at h3
      refine le_of_mul_le_mul_right ?_ (hcpow j)
      calc c⁻¹ * (T.card : ℝ) * c⁻¹ ^ j = T.card * (c⁻¹ * c⁻¹ ^ j) := by ring
        _ ≤ _ := h3
    set U0 := U1.biUnion P with hU0
    set U2 := U1.biUnion N with hU2
    have degF : ∀ v ∈ U1, 1 ≤ (P v).card := by
      intro v hv
      have := expB {v} (singleton_subset_iff.2 hv)
      rw [singleton_biUnion, card_singleton, Nat.cast_one, mul_one] at this
      have h0 : (0 : ℝ) < (P v).card := lt_of_lt_of_le (inv_pos.2 hc) this
      exact_mod_cast h0
    have degB : ∀ v ∈ U1, 1 ≤ (N v).card := by
      intro v hv
      have := expF {v} (singleton_subset_iff.2 hv)
      rw [singleton_biUnion, card_singleton, Nat.cast_one, mul_one] at this
      have h0 : (0 : ℝ) < (N v).card := lt_of_lt_of_le hc this
      exact_mod_cast h0
    -- Plünnecke's two degree conditions
    have inner : ∀ u ∈ R j, ∀ b ∈ B, ∀ d ∈ B, u + b + d ∈ N (u + b) → u + d ∈ U1 := by
      intro u hu b hb d hd hw
      by_contra hnot
      have hw' := (mem_filter.1 hw).2
      obtain ⟨y, hy, hout⟩ := hw'
      have hud : u + d ∈ R (j + 1) := by
        rw [hR]
        exact mem_sdiff.2 ⟨add_mem_add hu hd, hnot⟩
      have hby : b + y ∈ (h - (j + 1)) • B := by
        rw [show h - (j + 1) = (h - (j + 2)) + 1 by omega, succ_nsmul']
        exact add_mem_add hb hy
      have e : u + d + (b + y) = u + b + d + y := by abel
      have := reach_top A B h S (h - (j + 1)) (j + 1) (by omega) hz' _ hud _ hby
        (fun _ => e ▸ hout)
      rw [← hR, hRh] at this
      exact notMem_empty _ this
    have hPcard : ∀ v, (P v).card = (B.filter fun b => v - b ∈ R j).card := by
      intro v
      refine card_bij' (fun u _ => v - u) (fun b _ => v - b) (fun u hu => ?_) (fun b hb => ?_)
        (fun u _ => sub_sub_cancel _ _) (fun b _ => sub_sub_cancel _ _)
      · obtain ⟨huR, b, hb, rfl⟩ := mem_filter.1 hu
        refine mem_filter.2 ⟨by rwa [add_sub_cancel_left], ?_⟩
        rwa [show u + b - (u + b - u) = u by abel]
      · obtain ⟨hb, hm⟩ := mem_filter.1 hb
        exact mem_filter.2 ⟨hm, b, hb, by abel⟩
    have countF := layer_count U1 U2 N (fun v hv => subset_biUnion_of_mem N hv) c expF
      (fun v => (P v).card) degF (fun v hv w hw => by
        obtain ⟨d, hd, rfl⟩ := mem_vadd_finset.1 (mem_filter.1 hw).1
        rw [vadd_eq_add] at hw ⊢
        rw [hPcard]
        refine card_le_card_of_injOn (fun b => v - b + d) ?_
          (fun a _ b _ e => sub_right_injective (add_right_cancel e))
        intro b hb
        obtain ⟨hb, hm⟩ := mem_filter.1 hb
        have hvb : v - b + b = v := sub_add_cancel _ _
        have h1 : v - b + d ∈ U1 := inner _ hm b hb d hd (by rwa [hvb])
        have e : v - b + d + b = v + d := by abel
        refine mem_filter.2 ⟨h1, mem_filter.2 ⟨mem_vadd_finset.2 ⟨b, hb, e⟩, ?_⟩⟩
        exact (mem_filter.1 hw).2)
    have countB := layer_count U1 U0 P (fun v hv => subset_biUnion_of_mem P hv) c⁻¹ expB
      (fun v => (N v).card) degB (fun v hv u hu => by
        obtain ⟨huR, b, hb, rfl⟩ := mem_filter.1 hu
        refine card_le_card_of_injOn (fun w => w - b) ?_ (fun x _ y _ e => sub_left_injective e)
        intro w hw
        obtain ⟨d, hd, rfl⟩ := mem_vadd_finset.1 (mem_filter.1 hw).1
        rw [vadd_eq_add] at hw ⊢
        have e : u + b + d - b = u + d := by abel
        have h1 : u + d ∈ U1 := inner u huR b hb d hd hw
        change u + b + d - b ∈ U1.filter fun v' => u ∈ P v'
        rw [e]
        exact mem_filter.2 ⟨h1, mem_filter.2 ⟨huR, d, hd, rfl⟩⟩)
    have hsmall : c * (U0.card : ℝ) ≤ U1.card := by
      have h1 := expF U1 Subset.rfl
      rw [← hU2] at h1
      rw [← hU2] at countF
      rw [← hU0] at countB
      have h2 := mul_le_mul_of_nonneg_left countB hc.le
      rw [mul_add, mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
        one_mul] at h2
      linarith
    have hsep := back U1 Subset.rfl
    rw [sdiff_self, ← hU0] at hsep
    set S' := Function.update (Function.update S (j + 1) ∅) j (S j ∪ U0) with hS'
    refine ih (by omega) S' hsep (fun S'' hS'' => le_trans ?_ (hmin S'' hS'')) ?_
    · have h2 := wt_update h c hc S S' (j + 1) j (by omega) (by omega) (by omega)
        (fun i a b => by rw [hS', Function.update_of_ne b, Function.update_of_ne a])
        U1.card U0.card
        (by rw [hS', Function.update_of_ne (by omega), Function.update_self]; simp; exact le_rfl)
        (by rw [hS', Function.update_self]; exact card_union_le _ _)
      have h3 : (U0.card : ℝ) * c⁻¹ ^ j ≤ U1.card * c⁻¹ ^ (j + 1) := by
        rw [pow_succ', ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hcpow j).le
        rw [← div_eq_mul_inv, le_div_iff₀ hc]
        linarith
      linarith
    · intro i hi hih
      rw [hS', Function.update_of_ne (by omega)]
      by_cases h1 : i = j + 1
      · subst h1; rw [Function.update_self]
      · rw [Function.update_of_ne h1]
        exact hz i (by omega) hih

/-- **Plünnecke's inequality** between two orders: some nonempty `X ⊆ A` satisfies
`(|X + hB| / |X|)^r ≤ (|A + rB| / |A|)^h`. -/
theorem pluennecke (hA : A.Nonempty) (r : ℕ) (hr : 1 ≤ r) (hrh : r ≤ h) :
    ∃ X ⊆ A, X.Nonempty ∧
      (X + h • B).card ^ r * A.card ^ h ≤ (A + r • B).card ^ h * X.card ^ r := by
  classical
  have hh : h ≠ 0 := by omega
  rcases B.eq_empty_or_nonempty with rfl | hB
  · refine ⟨A, Subset.rfl, hA, ?_⟩
    simp [nsmul_empty hh, zero_pow (show r ≠ 0 by omega)]
  have hne : (A.powerset.filter (·.Nonempty)).Nonempty :=
    ⟨A, mem_filter.2 ⟨mem_powerset_self _, hA⟩⟩
  obtain ⟨X, hX, hXmin⟩ := exists_min_image (A.powerset.filter (·.Nonempty))
    (fun X => ((X + h • B).card : ℝ) / X.card) hne
  rw [mem_filter, mem_powerset] at hX
  obtain ⟨hXA, hXne⟩ := hX
  refine ⟨X, hXA, hXne, ?_⟩
  set μ : ℝ := ((X + h • B).card : ℝ) / X.card with hμ
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
  have hμpos : 0 < μ := by
    refine div_pos ?_ hXpos
    exact_mod_cast (hXne.add (hB.nsmul (n := h))).card_pos
  set c : ℝ := μ ^ ((h : ℝ)⁻¹) with hcdef
  have hc : 0 < c := Real.rpow_pos_of_pos hμpos _
  have hch : c ^ h = μ := Real.rpow_inv_natCast_pow hμpos.le hh
  -- the layer of order `r` separates
  let S₁ : ℕ → Finset G := fun i => if i = r then A + r • B else ∅
  have hS₁ : IsSep A B h S₁ := by
    refine ⟨fun i _ => ?_, fun i hi => ite_eq_right (by omega), ?_⟩
    · simp only [S₁]
      split_ifs with hi
      · rw [hi]
      · exact empty_subset _
    · have : ∀ i, r ≤ i → reach A B S₁ i = ∅ := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base =>
          obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
          refine sdiff_eq_empty_iff_subset.2 ?_
          rw [show S₁ (n + 1) = A + (n + 1) • B from ite_eq_left rfl, succ_nsmul, ← add_assoc]
          exact add_subset_add_right (reach_subset A B S₁ n)
        | succ i _ ih => simp [reach, ih]
      exact this h hrh
  obtain ⟨S₀, hS₀, hmin₀⟩ := exists_min_sep A B h c S₁ hS₁
  obtain ⟨S, hS, hmin, hmid⟩ := push_down A B h c hc (h - 1) (by omega) S₀ hS₀ hmin₀
    (fun i _ _ => by omega)
  set Y := A \ S 0 with hY
  have htop : Y + h • B ⊆ S h := by
    intro z hz
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_add.1 hz
    by_contra hnot
    have := reach_top A B h S h 0 (zero_add h) (fun l hl hl' => hmid l hl hl') a ha y hy
      (fun _ => hnot)
    rw [hS.2.2] at this
    exact notMem_empty _ this
  have hYbound : (Y.card : ℝ) ≤ (S h).card * c⁻¹ ^ h := by
    have h1 : μ * Y.card ≤ (S h).card := by
      rcases Y.eq_empty_or_nonempty with h0 | h0
      · simp [h0]
      · have h2 := hXmin Y (mem_filter.2 ⟨mem_powerset.2 sdiff_subset, h0⟩)
        rw [le_div_iff₀ (by exact_mod_cast h0.card_pos)] at h2
        exact h2.trans (by exact_mod_cast card_le_card htop)
    rw [inv_pow, hch, ← div_eq_mul_inv, le_div_iff₀ hμpos]
    linarith
  have hwt : (A.card : ℝ) ≤ wt h c S := by
    have h1 : ((S 0).card : ℝ) * c⁻¹ ^ 0 + (S h).card * c⁻¹ ^ h ≤ wt h c S := by
      have h2 : ({0, h} : Finset ℕ) ⊆ range (h + 1) := by
        intro i hi
        rw [mem_insert, mem_singleton] at hi
        rw [mem_range]
        omega
      have h3 := sum_le_sum_of_subset_of_nonneg
        (f := fun i => ((S i).card : ℝ) * c⁻¹ ^ i) h2 (fun i _ _ => by positivity)
      rwa [sum_pair hh.symm] at h3
    have h4 : A.card ≤ (S 0).card + Y.card := by
      rw [hY, add_comm]
      exact card_le_card_sdiff_add_card
    have h5 : (A.card : ℝ) ≤ (S 0).card + Y.card := by exact_mod_cast h4
    rw [pow_zero, mul_one] at h1
    linarith
  have hfin : (A.card : ℝ) ≤ (A + r • B).card * c⁻¹ ^ r := by
    refine hwt.trans ((hmin S₁ hS₁).trans_eq ?_)
    have : ∀ i ∈ range (h + 1), ((S₁ i).card : ℝ) * c⁻¹ ^ i
        = if i = r then ((A + r • B).card : ℝ) * c⁻¹ ^ r else 0 := by
      intro i _
      simp only [S₁]
      split_ifs with hi
      · rw [hi]
      · simp
    rw [wt, sum_congr rfl this, sum_ite_eq' (range (h + 1)), ite_eq_left (mem_range.2 (by omega))]
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hc r)] at hfin
  have h6 : ((A.card : ℝ) * c ^ r) ^ h ≤ ((A + r • B).card : ℝ) ^ h :=
    pow_le_pow_left₀ (by positivity) hfin h
  rw [mul_pow, ← pow_mul, mul_comm r h, pow_mul, hch, hμ, div_pow, mul_div_assoc',
    div_le_iff₀ (pow_pos hXpos r)] at h6
  rw [mul_comm]
  exact_mod_cast h6

end Pluennecke

/-! ## The projection bound -/

section Projection

lemma card_image_le_card_image {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (hfg : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    (s.image g).card ≤ (s.image f).card := by
  classical
  have h1 : (s.image fun x => (f x, g x)).image Prod.snd = s.image g := by
    rw [image_image]; rfl
  have h2 : (s.image fun x => (f x, g x)).image Prod.fst = s.image f := by
    rw [image_image]; rfl
  rw [← h1, ← h2]
  refine card_image_le.trans (card_image_of_injOn ?_).ge
  intro p hp q hq hpq
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
  exact Prod.ext hpq (hfg x hx y hy hpq)

variable {α : Type*} [DecidableEq α]

/-- The number of members of `T` agreeing with `t` on the coordinates below `i`. -/
def prefixCount {h : ℕ} (T : Finset (Fin h → α)) (i : ℕ) (t : Fin h → α) : ℕ :=
  (T.filter fun s => ∀ k : Fin h, (k : ℕ) < i → s k = t k).card

lemma prefixCount_zero {h : ℕ} (T : Finset (Fin h → α)) (t : Fin h → α) :
    prefixCount T 0 t = T.card := by
  unfold prefixCount
  rw [filter_true_of_mem]
  intro s _ k hk
  omega

lemma prefixCount_pos {h : ℕ} (T : Finset (Fin h → α)) (i : ℕ) {t : Fin h → α} (ht : t ∈ T) :
    0 < prefixCount T i t :=
  card_pos.2 ⟨t, mem_filter.2 ⟨ht, fun _ _ => rfl⟩⟩

lemma sum_prefix_ratio : ∀ (h : ℕ) (T : Finset (Fin h → α)) (J : Finset (Fin h)),
    ∑ t ∈ T, ∏ i ∈ J, ((prefixCount T i t : ℝ) / prefixCount T (i + 1) t)
      ≤ T.card * (T.image fun t (j : J) => t j).card := by
  intro h
  induction h with
  | zero =>
    intro T J
    have hJ : J = ∅ := eq_empty_of_forall_notMem fun i _ => i.elim0
    subst hJ
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    have h1 : 1 ≤ (T.image fun t (j : (∅ : Finset (Fin 0))) => t j).card :=
      (hT.image _).card_pos
    simp only [prod_empty, sum_const, nsmul_eq_mul, mul_one]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast h1)
  | succ h ih =>
    intro T J
    set proj := fun t : Fin (h + 1) → α => fun j : J => t j with hproj
    set heads := T.image fun t => t 0 with hheads
    set Ty : α → Finset (Fin h → α) := fun y => (T.filter fun t => t 0 = y).image Fin.tail
      with hTy
    set J' : Finset (Fin h) := univ.filter fun i => i.succ ∈ J with hJ'
    have hinj : ∀ y, Set.InjOn Fin.tail (T.filter fun t => t 0 = y : Set (Fin (h + 1) → α)) := by
      intro y a ha b hb hab
      rw [coe_filter] at ha hb
      rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, ha.2, hb.2, hab]
    have hTycard : ∀ y, (Ty y).card = (T.filter fun t => t 0 = y).card := fun y =>
      card_image_of_injOn (hinj y)
    have hsum : ∑ y ∈ heads, ((Ty y).card : ℝ) = T.card := by
      have := card_eq_sum_card_image (fun t : Fin (h + 1) → α => t 0) T
      rw [← hheads] at this
      simp only [hTycard]
      exact_mod_cast this.symm
    have hpc : ∀ y (s : Fin h → α) (i : ℕ),
        prefixCount T (i + 1) (Fin.cons y s) = prefixCount (Ty y) i s := by
      intro y s i
      unfold prefixCount
      simp only [hTy]
      rw [filter_image, card_image_of_injOn, filter_filter]
      · congr 1
        ext t
        simp only [mem_filter, and_congr_right_iff]
        intro _
        constructor
        · intro H
          refine ⟨by simpa using H 0 (by simp), fun k hk => ?_⟩
          have := H k.succ (by simpa using hk)
          simpa [Fin.tail] using this
        · rintro ⟨h0, H⟩ k hk
          induction k using Fin.cases with
          | zero => simpa using h0
          | succ k =>
            have := H k (by simpa using hk)
            simpa [Fin.tail] using this
      · exact (hinj y).mono (by
          intro a ha
          simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at ha ⊢
          exact ha.1)
    have hfac : ∀ y (s : Fin h → α), ∏ i ∈ J,
          ((prefixCount T i (Fin.cons y s) : ℝ) / prefixCount T (i + 1) (Fin.cons y s))
        = (if (0 : Fin (h + 1)) ∈ J then (T.card : ℝ) / (Ty y).card else 1)
          * ∏ i ∈ J', ((prefixCount (Ty y) i s : ℝ) / prefixCount (Ty y) (i + 1) s) := by
      intro y s
      rw [← Fintype.prod_ite_mem J, Fin.prod_univ_succ]
      congr 1
      · split_ifs with h0
        · rw [Fin.val_zero, prefixCount_zero, hpc, prefixCount_zero]
        · rfl
      · rw [hJ', prod_filter]
        refine prod_congr rfl fun i _ => ?_
        split_ifs
        · rw [Fin.val_succ, hpc, hpc]
        · rfl
    have hsplit : ∀ F : (Fin (h + 1) → α) → ℝ,
        ∑ t ∈ T, F t = ∑ y ∈ heads, ∑ s ∈ Ty y, F (Fin.cons y s) := by
      intro F
      rw [← sum_fiberwise_of_maps_to (s := T) (t := heads) (g := fun t => t 0)
        (fun t ht => mem_image_of_mem _ ht)]
      refine sum_congr rfl fun y _ => ?_
      simp only [hTy]
      rw [sum_image (hinj y)]
      refine sum_congr rfl fun t ht => ?_
      rw [← (mem_filter.1 ht).2, Fin.cons_self_tail]
    have hbound : ∀ y ∈ heads, (((Ty y).image fun t (j : J') => t j).card
        ≤ ((T.filter fun t => t 0 = y).image proj).card) := by
      intro y _
      simp only [hTy, image_image]
      refine card_image_le_card_image _ proj _ fun a _ b _ hab => ?_
      funext j
      have hj : (j : Fin h).succ ∈ J := (mem_filter.1 j.2).2
      exact congrFun hab ⟨_, hj⟩
    rw [hsplit]
    have hstep : ∀ y ∈ heads, ∑ s ∈ Ty y, ∏ i ∈ J,
          ((prefixCount T i (Fin.cons y s) : ℝ) / prefixCount T (i + 1) (Fin.cons y s))
        ≤ (if (0 : Fin (h + 1)) ∈ J then (T.card : ℝ) / (Ty y).card else 1)
          * ((Ty y).card * ((Ty y).image fun t (j : J') => t j).card) := by
      intro y _
      simp only [hfac, ← mul_sum]
      refine mul_le_mul_of_nonneg_left (ih (Ty y) J') ?_
      split_ifs <;> positivity
    refine (sum_le_sum hstep).trans ?_
    split_ifs with h0
    · have h1 : ∀ y ∈ heads, (T.card : ℝ) / (Ty y).card
            * ((Ty y).card * ((Ty y).image fun t (j : J') => t j).card)
          ≤ T.card * ((T.filter fun t => t 0 = y).image proj).card := by
        intro y hy
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hy
        have hpos : (0 : ℝ) < (Ty (t 0)).card := by
          rw [hTycard]
          exact_mod_cast card_pos.2
            (⟨t, mem_filter.2 ⟨ht, rfl⟩⟩ : (T.filter fun s => s 0 = t 0).Nonempty)
        rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbound _ hy) (by positivity)
      refine (sum_le_sum h1).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : ∑ y ∈ heads, ((T.filter fun t => t 0 = y).image proj).card
          ≤ (T.image proj).card := by
        rw [← card_biUnion]
        · exact card_le_card (biUnion_subset.2 fun y _ => image_subset_image (filter_subset _ _))
        · intro a _ b _ hab
          refine disjoint_left.2 fun p hpa hpb => hab ?_
          obtain ⟨t, ht, rfl⟩ := mem_image.1 hpa
          obtain ⟨u, hu, e⟩ := mem_image.1 hpb
          have := congrFun e ⟨0, h0⟩
          simp only [hproj] at this
          rw [← (mem_filter.1 ht).2, ← (mem_filter.1 hu).2, this]
      exact_mod_cast h2
    · have h1 : ∀ y ∈ heads, (1 : ℝ) * ((Ty y).card * ((Ty y).image fun t (j : J') => t j).card)
          ≤ (Ty y).card * (T.image proj).card := by
        intro y hy
        rw [one_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast (hbound y hy).trans (card_le_card (image_subset_image (filter_subset _ _)))
      refine (sum_le_sum h1).trans_eq ?_
      rw [← sum_mul, hsum]

/-- If every projection of `T ⊆ α^h` to `r` coordinates has at most `d` values,
then `|T|^r ≤ d^h`. -/
theorem card_pow_le_of_projections {h r : ℕ} (hr : 1 ≤ r) (hrh : r ≤ h) (T : Finset (Fin h → α))
    (d : ℕ) (hd : ∀ J : Finset (Fin h), J.card = r → (T.image fun t (j : J) => t j).card ≤ d) :
    T.card ^ r ≤ d ^ h := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [zero_pow (show r ≠ 0 by omega)]
  set Js := powersetCard r (univ : Finset (Fin h)) with hJs
  have hJcard : Js.card = h.choose r := by simp [hJs]
  have hNpos : 0 < h.choose r := Nat.choose_pos hrh
  set N : ℝ := (h.choose r : ℝ) with hN
  have hNr : 0 < N := by rw [hN]; exact_mod_cast hNpos
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hcount : ∀ i : Fin h, (Js.filter fun J => i ∈ J).card = (h - 1).choose (r - 1) := by
    intro i
    have e : Js.filter (fun J => i ∈ J)
        = (powersetCard (r - 1) (univ.erase i)).image (insert i) := by
      ext J
      simp only [hJs, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
      constructor
      · rintro ⟨hJ, hi⟩
        refine ⟨J.erase i, ⟨erase_subset_erase _ (subset_univ _), ?_⟩, insert_erase hi⟩
        rw [card_erase_of_mem hi, hJ]
      · rintro ⟨K, ⟨hK, hc⟩, rfl⟩
        have hiK : i ∉ K := fun h' => (mem_erase.1 (hK h')).1 rfl
        exact ⟨by rw [card_insert_of_notMem hiK, hc]; omega, mem_insert_self _ _⟩
    rw [e, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    intro a ha b hb hab
    have hia : i ∉ a := fun h' => (mem_erase.1 ((mem_powersetCard.1 ha).1 h')).1 rfl
    have hib : i ∉ b := fun h' => (mem_erase.1 ((mem_powersetCard.1 hb).1 h')).1 rfl
    rw [← erase_insert hia, ← erase_insert hib, hab]
  set Q : Finset (Fin h) → (Fin h → α) → ℝ := fun J t =>
    ∏ i ∈ J, ((prefixCount T i t : ℝ) / prefixCount T (i + 1) t) with hQ
  have htel : ∀ t ∈ T, ∏ J ∈ Js, Q J t = (T.card : ℝ) ^ ((h - 1).choose (r - 1)) := by
    intro t ht
    set q : Fin h → ℝ := fun i => (prefixCount T i t : ℝ) / prefixCount T (i + 1) t with hq
    have h1 : ∏ J ∈ Js, Q J t = ∏ i : Fin h, q i ^ (h - 1).choose (r - 1) := by
      have h2 : ∀ J ∈ Js, Q J t = ∏ i : Fin h, if i ∈ J then q i else 1 := fun J _ =>
        (Fintype.prod_ite_mem J q).symm
      rw [prod_congr rfl h2, prod_comm]
      refine prod_congr rfl fun i _ => ?_
      rw [← prod_filter, prod_const, hcount]
    have h3 : ∏ i : Fin h, q i = T.card := by
      have key : ∀ n, ∏ i ∈ range n,
            ((prefixCount T i t : ℝ) / prefixCount T (i + 1) t)
          = (T.card : ℝ) / prefixCount T n t := by
        intro n
        induction n with
        | zero =>
          rw [prod_range_zero, prefixCount_zero, div_self hTpos.ne']
        | succ n ih =>
          have h0 : (prefixCount T n t : ℝ) ≠ 0 := by
            exact_mod_cast (prefixCount_pos T n ht).ne'
          rw [prod_range_succ, ih, div_mul_div_cancel₀ h0]
      have hlast : prefixCount T h t = 1 := by
        unfold prefixCount
        rw [card_eq_one]
        refine ⟨t, ?_⟩
        ext s
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, H⟩
          funext k
          exact H k k.isLt
        · rintro rfl
          exact ⟨ht, fun _ _ => rfl⟩
      rw [hq, Fin.prod_univ_eq_prod_range
        (fun i => (prefixCount T i t : ℝ) / prefixCount T (i + 1) t), key, hlast]
      simp
    rw [h1, prod_pow, h3]
  have hQ0 : ∀ J t, 0 ≤ Q J t := fun J t => prod_nonneg fun i _ => by positivity
  have hamgm : ∀ t ∈ T, (T.card : ℝ) ^ (((h - 1).choose (r - 1) : ℝ) * N⁻¹)
      ≤ ∑ J ∈ Js, N⁻¹ * Q J t := by
    intro t ht
    have := Real.geom_mean_le_arith_mean_weighted Js (fun _ => N⁻¹) (fun J => Q J t)
      (fun _ _ => by positivity)
      (by rw [sum_const, hJcard, nsmul_eq_mul, hN, mul_inv_cancel₀ hNr.ne'])
      (fun J _ => hQ0 J t)
    rw [Real.finsetProd_rpow _ _ (fun J _ => hQ0 J t), htel t ht, ← Real.rpow_natCast,
      ← Real.rpow_mul hTpos.le] at this
    exact this
  have hexp : ((h - 1).choose (r - 1) : ℝ) * N⁻¹ = (r : ℝ) / h := by
    have h1 : h * (h - 1).choose (r - 1) = h.choose r * r := by
      obtain ⟨a, rfl⟩ : ∃ a, h = a + 1 := ⟨h - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
      exact Nat.add_one_mul_choose_eq a b
    have h2 : (h : ℝ) * ((h - 1).choose (r - 1) : ℝ) = N * r := by
      rw [hN]; exact_mod_cast h1
    have hh : (h : ℝ) ≠ 0 := by
      have : 0 < h := by omega
      positivity
    field_simp
    linear_combination h2
  have hfinal : (T.card : ℝ) ^ ((r : ℝ) / h) ≤ d := by
    have h1 := sum_le_sum hamgm
    rw [sum_const, nsmul_eq_mul, sum_comm, hexp] at h1
    have h2 : ∑ J ∈ Js, ∑ t ∈ T, N⁻¹ * Q J t ≤ (T.card : ℝ) * d := by
      have h3 : ∀ J ∈ Js, ∑ t ∈ T, N⁻¹ * Q J t ≤ N⁻¹ * (T.card * d) := by
        intro J hJ
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_prefix_ratio h T J).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact_mod_cast hd J (mem_powersetCard.1 hJ).2
      refine (sum_le_sum h3).trans_eq ?_
      rw [sum_const, hJcard, nsmul_eq_mul, ← hN, ← mul_assoc, mul_inv_cancel₀ hNr.ne', one_mul]
    exact le_of_mul_le_mul_left (h1.trans h2) hTpos
  have h4 := pow_le_pow_left₀ (by positivity) hfinal h
  have h5 : ((T.card : ℝ) ^ ((r : ℝ) / h)) ^ h = (T.card : ℝ) ^ r := by
    have hh : (h : ℝ) ≠ 0 := by
      have : 0 < h := by omega
      positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le, div_mul_cancel₀ _ hh, Real.rpow_natCast]
  rw [h5] at h4
  exact_mod_cast h4

end Projection

/-! ## The upper bounds -/

section Upper

variable (A B : Finset ℤ)

/-- The points of `a + qB` lying in no translate `a' + qB` with `a' ∈ A`, `a' > a`. -/
def newAt (q : ℕ) (a : ℤ) : Finset ℤ :=
  (a +ᵥ q • B) \ (A.filter (a < ·)).biUnion fun a' => a' +ᵥ q • B

lemma sum_newAt (q : ℕ) : ∑ a ∈ A, (newAt A B q a).card = (A + q • B).card := by
  have hU : A.biUnion (newAt A B q) = A + q • B := by
    ext z
    rw [mem_biUnion]
    constructor
    · rintro ⟨a, ha, hz⟩
      obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 (mem_sdiff.1 hz).1
      exact add_mem_add ha hy
    · intro hz
      obtain ⟨a, ha, y, hy, rfl⟩ := mem_add.1 hz
      set F := A.filter fun a' => a + y ∈ a' +ᵥ q • B with hF
      have hne : F.Nonempty := ⟨a, mem_filter.2 ⟨ha, vadd_mem_vadd_finset hy⟩⟩
      have hm := mem_filter.1 (F.max'_mem hne)
      refine ⟨F.max' hne, hm.1, mem_sdiff.2 ⟨hm.2, fun hbad => ?_⟩⟩
      obtain ⟨a', ha', hz'⟩ := mem_biUnion.1 hbad
      rw [mem_filter] at ha'
      exact absurd (F.le_max' a' (mem_filter.2 ⟨ha'.1, hz'⟩)) (not_le.2 ha'.2)
  rw [← hU, card_biUnion]
  intro a ha b hb hab
  refine disjoint_left.2 fun z hza hzb => ?_
  rcases lt_or_gt_of_ne hab with h | h
  · exact (mem_sdiff.1 hza).2 (mem_biUnion.2 ⟨b, mem_filter.2 ⟨hb, h⟩, (mem_sdiff.1 hzb).1⟩)
  · exact (mem_sdiff.1 hzb).2 (mem_biUnion.2 ⟨a, mem_filter.2 ⟨ha, h⟩, (mem_sdiff.1 hza).1⟩)

variable {A B}

lemma sum_mem_pointwise {ι : Type*} (s : Finset ι) (f : ι → Finset ℤ) (g : ι → ℤ)
    (hg : ∀ i ∈ s, g i ∈ f i) : ∑ i ∈ s, g i ∈ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact add_mem_add (hg a (mem_insert_self _ _))
      (ih fun i hi => hg i (mem_insert_of_mem hi))

lemma nsmul_nonneg_of (h0 : ∀ b ∈ B, 0 ≤ b) (q : ℕ) : ∀ y ∈ q • B, 0 ≤ y := by
  induction q with
  | zero => simp
  | succ q ih =>
    intro y hy
    rw [succ_nsmul] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hy
    exact add_nonneg (ih u hu) (h0 v hv)

lemma one_le_newAt (hz : (0 : ℤ) ∈ B) (h0 : ∀ b ∈ B, 0 ≤ b) (q : ℕ) {a : ℤ} :
    1 ≤ (newAt A B q a).card := by
  refine card_pos.2 ⟨a, mem_sdiff.2 ⟨?_, fun hbad => ?_⟩⟩
  · refine mem_vadd_finset.2 ⟨0, ?_, by simp⟩
    have := nsmul_mem_nsmul (n := q) hz
    rwa [smul_zero] at this
  · obtain ⟨a', ha', hmem⟩ := mem_biUnion.1 hbad
    obtain ⟨y, hy, e⟩ := mem_vadd_finset.1 hmem
    have := nsmul_nonneg_of h0 q y hy
    have := (mem_filter.1 ha').2
    rw [vadd_eq_add] at e
    omega

/-- The projection bound: `e_a ^ r ≤ d_a ^ h`. -/
lemma newAt_pow_le {r h : ℕ} (hr : 1 ≤ r) (hrh : r ≤ h) (a : ℤ) :
    (newAt A B h a).card ^ r ≤ (newAt A B r a).card ^ h := by
  classical
  -- lexicographically first representations of the new points of order `h`
  set reps : ℤ → Finset (Lex (Fin h → ℤ)) := fun z =>
    ((Fintype.piFinset fun _ : Fin h => B).filter fun f => a + ∑ i, f i = z).image toLex
    with hreps
  have hne : ∀ z ∈ newAt A B h a, (reps z).Nonempty := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 (mem_sdiff.1 hz).1
    obtain ⟨f, rfl⟩ := mem_nsmul.1 hy
    refine Nonempty.image ⟨fun i => (f i : ℤ), mem_filter.2
      ⟨Fintype.mem_piFinset.2 fun i => (f i).2, ?_⟩⟩ _
    rw [vadd_eq_add, List.sum_ofFn]
  set pick : ℤ → (Fin h → ℤ) := fun z =>
    if hz : (reps z).Nonempty then ofLex ((reps z).min' hz) else 0 with hpick
  have spec : ∀ z ∈ newAt A B h a,
      (∀ i, pick z i ∈ B) ∧ a + ∑ i, pick z i = z ∧
      ∀ g : Fin h → ℤ, (∀ i, g i ∈ B) → a + ∑ i, g i = z → toLex (pick z) ≤ toLex g := by
    intro z hz
    have hzne := hne z hz
    have hp : pick z = ofLex ((reps z).min' hzne) := dite_eq_left hzne
    obtain ⟨f, hf, hfe⟩ := mem_image.1 ((reps z).min'_mem hzne)
    have hpf : pick z = f := by rw [hp, ← hfe]; rfl
    rw [mem_filter, Fintype.mem_piFinset] at hf
    refine ⟨hpf ▸ hf.1, hpf ▸ hf.2, fun g hg hsum => ?_⟩
    rw [hpf, hfe]
    exact (reps z).min'_le _ (mem_image.2 ⟨g, mem_filter.2
      ⟨Fintype.mem_piFinset.2 hg, hsum⟩, rfl⟩)
  set T := (newAt A B h a).image pick with hT
  have hTcard : T.card = (newAt A B h a).card := by
    refine card_image_of_injOn fun z hz w hw e => ?_
    rw [← (spec z hz).2.1, ← (spec w hw).2.1, e]
  rw [← hTcard]
  refine card_pow_le_of_projections hr hrh T _ fun J hJ => ?_
  have hsumJ : ∀ g : Fin h → ℤ, (∀ i, g i ∈ B) → ∑ j : J, g j ∈ r • B := by
    intro g hg
    have := sum_mem_pointwise (s := J) (f := fun _ => B) (g := g) fun i _ => hg i
    rw [sum_const, hJ] at this
    rwa [sum_coe_sort J g]
  have hmaps : ∀ f ∈ T, a + ∑ j : J, f j ∈ newAt A B r a := by
    intro f hf
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hf
    have hs := spec z hz
    refine mem_sdiff.2 ⟨vadd_mem_vadd_finset (hsumJ _ hs.1), fun hbad => ?_⟩
    obtain ⟨a', ha', hmem⟩ := mem_biUnion.1 hbad
    obtain ⟨y, hy, e⟩ := mem_vadd_finset.1 hmem
    refine (mem_sdiff.1 hz).2 (mem_biUnion.2 ⟨a', ha', mem_vadd_finset.2
      ⟨y + ∑ i ∈ Jᶜ, pick z i, ?_, ?_⟩⟩)
    · have hc := sum_mem_pointwise (s := Jᶜ) (f := fun _ => B) (g := pick z) fun i _ => hs.1 i
      rw [sum_const, card_compl, Fintype.card_fin, hJ] at hc
      have := add_mem_add hy hc
      rwa [← add_nsmul, show r + (h - r) = h by omega] at this
    · rw [vadd_eq_add] at e ⊢
      have h1 := sum_add_sum_compl J (pick z)
      have h2 := sum_coe_sort J (pick z)
      have h3 := hs.2.1
      omega
  have himg : (T.image fun t (j : J) => t j).card
      ≤ (T.image fun t => a + ∑ j : J, t j).card := by
    refine card_image_le_card_image T _ _ fun f hf g hg hfg => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hf
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hg
    have hsum : ∑ j : J, pick z j = ∑ j : J, pick w j := by omega
    by_contra hne'
    set D := J.filter fun i => pick z i ≠ pick w i with hD
    have hDne : D.Nonempty := by
      by_contra h0
      apply hne'
      funext j
      by_contra hj
      exact h0 ⟨j, mem_filter.2 ⟨j.2, hj⟩⟩
    set i0 := D.min' hDne with hi0
    have hi0D := mem_filter.1 (D.min'_mem hDne)
    -- the representation with the larger restriction can be made smaller
    have swap : ∀ z w : ℤ, z ∈ newAt A B h a → w ∈ newAt A B h a →
        ∑ j : J, pick z j = ∑ j : J, pick w j → (∀ i ∈ J, i < i0 → pick z i = pick w i) →
        pick w i0 < pick z i0 → False := by
      intro z w hz hw hsum hbefore hlt
      set g : Fin h → ℤ := fun i => if i ∈ J then pick w i else pick z i with hg
      have hgB : ∀ i, g i ∈ B := fun i => by
        simp only [hg]; split_ifs
        exacts [(spec w hw).1 i, (spec z hz).1 i]
      have hgsum : a + ∑ i, g i = z := by
        have h1 := sum_add_sum_compl J g
        have h2 := sum_add_sum_compl J (pick z)
        have h3 : ∑ i ∈ J, g i = ∑ i ∈ J, pick w i := sum_congr rfl fun i hi => ite_eq_left hi
        have h4 : ∑ i ∈ Jᶜ, g i = ∑ i ∈ Jᶜ, pick z i :=
          sum_congr rfl fun i hi => ite_eq_right (mem_compl.1 hi)
        have h5 := sum_coe_sort J (pick z)
        have h6 := sum_coe_sort J (pick w)
        have h7 := (spec z hz).2.1
        omega
      have hle := (spec z hz).2.2 g hgB hgsum
      have hlt' : toLex g < toLex (pick z) := by
        refine ⟨i0, fun j hj => ?_, ?_⟩
        · change g j = pick z j
          simp only [hg]
          split_ifs with hjJ
          exacts [(hbefore j hjJ hj).symm, rfl]
        · change g i0 < pick z i0
          simp only [hg, ite_eq_left (show i0 ∈ J from hi0D.1)]
          exact hlt
      exact absurd hle (not_le.2 hlt')
    have hbefore : ∀ i ∈ J, i < i0 → pick z i = pick w i := by
      intro i hi hlt
      by_contra hn
      exact absurd (D.min'_le i (mem_filter.2 ⟨hi, hn⟩)) (not_le.2 hlt)
    rcases lt_or_gt_of_ne hi0D.2 with h1 | h1
    · exact swap w z hw hz hsum.symm (fun i hi hlt => (hbefore i hi hlt).symm) h1
    · exact swap z w hz hw hsum hbefore h1
  refine himg.trans (card_le_card fun y hy => ?_)
  obtain ⟨f, hf, rfl⟩ := mem_image.1 hy
  exact hmaps f hf

/-- For nonempty `B` and `r ≤ h`, `|A + rB| ≤ |A + hB|`. -/
lemma card_add_nsmul_mono {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G)
    (hB : B.Nonempty) {r h : ℕ} (hrh : r ≤ h) :
    (A + r • B).card ≤ (A + h • B).card := by
  obtain ⟨b, hb⟩ := hB
  refine card_le_card_of_injOn (fun x => x + (h - r) • b) (fun x hx => ?_)
    (fun x _ y _ e => add_right_cancel e)
  have h1 := add_mem_add hx (nsmul_mem_nsmul (n := h - r) hb)
  rwa [add_assoc, ← add_nsmul, show r + (h - r) = h by omega] at h1

lemma card_add_card_le {s t : Finset ℤ} (hs : s.Nonempty) (ht : t.Nonempty) :
    s.card + t.card ≤ (s + t).card + 1 := by
  have := cauchy_davenport_add_of_linearOrder_isCancelAdd hs ht
  have := hs.card_pos
  omega

/-- The bound `|hB| ≤ 1 + m ((1 + D/m)^{h/r} - 1)`, from Plünnecke. -/
lemma card_nsmul_le {r h : ℕ} (hr : 1 ≤ r) (hrh : r ≤ h) (hA : A.Nonempty) (hB : B.Nonempty)
    (K : ℝ) (hK : K = ((A + r • B).card : ℝ) / A.card) :
    ((h • B).card : ℝ) ≤ 1 + A.card * (K ^ ((h : ℝ) / r) - 1) := by
  obtain ⟨X, hXA, hX, hineq⟩ := pluennecke A B h hA r hr hrh
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hKpos : 0 ≤ K := by rw [hK]; positivity
  have hr0 : (r : ℝ) ≠ 0 := by
    have : 0 < r := by omega
    positivity
  have h1 : (((X + h • B).card : ℝ) / X.card) ^ r ≤ K ^ h := by
    rw [hK, div_pow, div_pow, div_le_div_iff₀ (pow_pos hXpos r) (pow_pos hApos h)]
    exact_mod_cast hineq
  have h2 : ((X + h • B).card : ℝ) / X.card ≤ K ^ ((h : ℝ) / r) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hKpos _)
      (show r ≠ 0 by omega)).1 ?_
    refine h1.trans_eq ?_
    rw [← Real.rpow_natCast (K ^ ((h : ℝ) / r)), ← Real.rpow_mul hKpos, div_mul_cancel₀ _ hr0,
      Real.rpow_natCast]
  rw [div_le_iff₀ hXpos] at h2
  have h3 : ((X.card : ℝ) + (h • B).card) ≤ (X + h • B).card + 1 := by
    exact_mod_cast card_add_card_le hX (hB.nsmul (n := h))
  have hK1 : 1 ≤ K := by
    rw [hK, le_div_iff₀ hApos, one_mul]
    have h4 := card_add_nsmul_mono A B hB (Nat.zero_le r)
    rw [zero_nsmul, add_zero] at h4
    exact_mod_cast h4
  have h5 : 1 ≤ K ^ ((h : ℝ) / r) := Real.one_le_rpow hK1 (by positivity)
  have h6 : (X.card : ℝ) * (K ^ ((h : ℝ) / r) - 1) ≤ A.card * (K ^ ((h : ℝ) / r) - 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hXA) (by linarith)
  linarith

/-- Summing a per-step bound over the starting points. -/
lemma excess_le_of_steps {r h : ℕ} (c : ℝ)
    (hstep : ∀ a, ((newAt A B h a).card : ℝ) - (newAt A B r a).card
      ≤ c * ((newAt A B r a).card - 1))
    (D : ℕ) (hD : (A + r • B).card = A.card + D) :
    ((A + h • B).card : ℝ) - (A + r • B).card ≤ c * D := by
  have h1 := sum_le_sum (s := A) fun a _ => hstep a
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib] at h1
  rw [← Nat.cast_sum, ← Nat.cast_sum, sum_newAt, sum_newAt, hD] at h1
  rw [hD]
  push_cast at h1 ⊢
  simpa using h1

/-- The integer form of the general upper bound. -/
lemma excess_le_int {r h : ℕ} (hr : 1 ≤ r) (hrh : r < h) (hA : A.Nonempty)
    (hz : (0 : ℤ) ∈ B) (h0 : ∀ b ∈ B, 0 ≤ b) (D : ℕ) (hD : (A + r • B).card = A.card + D) :
    ((A + h • B).card : ℝ) - (A + r • B).card
      ≤ 2 * D * (1 + A.card * ((1 + (D : ℝ) / A.card) ^ ((h : ℝ) / r) - 1))
        ^ (1 - (r : ℝ) / h) := by
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hrpos : (0 : ℝ) < r := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hhpos : (0 : ℝ) < h := by
    have : 0 < h := by omega
    exact_mod_cast this
  set p : ℝ := (h : ℝ) / r with hp
  have hp1 : 1 ≤ p := by
    rw [hp, le_div_iff₀ hrpos, one_mul]
    exact_mod_cast hrh.le
  set H : ℝ := 1 + A.card * ((1 + (D : ℝ) / A.card) ^ p - 1) with hH
  have hHB : ((h • B).card : ℝ) ≤ H := by
    refine card_nsmul_le hr hrh.le hA ⟨0, hz⟩ _ ?_
    rw [hD]
    push_cast
    field_simp
  have hH1 : 1 ≤ H := by
    have h1 : (1 : ℝ) ≤ ((h • B).card : ℝ) := by
      exact_mod_cast (Nonempty.nsmul (n := h) ⟨0, hz⟩ : (h • B).Nonempty).card_pos
    linarith
  have he : (r : ℝ) / h = p⁻¹ := by rw [hp, inv_div]
  have hθ : 0 ≤ 1 - (r : ℝ) / h := by
    rw [sub_nonneg, div_le_one hhpos]
    exact_mod_cast hrh.le
  set M := H ^ (1 - (r : ℝ) / h) with hM
  have hM1 : 1 ≤ M := Real.one_le_rpow hH1 hθ
  have := excess_le_of_steps (A := A) (B := B) (r := r) (h := h) (2 * M) (fun a => ?_) D hD
  · calc _ ≤ 2 * M * (D : ℝ) := this
      _ = 2 * D * M := by ring
  set d := (newAt A B r a).card with hd
  set e := (newAt A B h a).card with he'
  have hd1 : 1 ≤ d := one_le_newAt hz h0 r
  have hed : e ^ r ≤ d ^ h := newAt_pow_le hr hrh.le a
  have heH : (e : ℝ) ≤ H := by
    refine le_trans ?_ hHB
    have : e ≤ (h • B).card := by
      refine (card_le_card sdiff_subset).trans (card_vadd_finset _ _).le
    exact_mod_cast this
  rcases eq_or_lt_of_le hd1 with h1 | h1
  · have he1 : e ≤ 1 := by
      rw [← h1, one_pow] at hed
      by_contra hc
      have := Nat.one_lt_pow (show r ≠ 0 by omega) (show 1 < e by omega)
      omega
    have : (e : ℝ) ≤ 1 := by exact_mod_cast he1
    rw [← h1]
    simp [this]
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast h1
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    have hdpos : (0 : ℝ) < d := by linarith
    have hedp : (e : ℝ) ≤ (d : ℝ) ^ p := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show r ≠ 0 by omega)).1 ?_
      rw [← Real.rpow_natCast ((d : ℝ) ^ p), ← Real.rpow_mul (by positivity), hp,
        div_mul_cancel₀ _ hrpos.ne', Real.rpow_natCast]
      exact_mod_cast hed
    have hkey : (e : ℝ) ≤ M * d := by
      have h2 : (e : ℝ) = (e : ℝ) ^ (1 - p⁻¹) * (e : ℝ) ^ p⁻¹ := by
        rw [← Real.rpow_add_of_nonneg he0 (by rw [← he]; exact hθ) (by rw [← he]; positivity)]
        rw [sub_add_cancel, Real.rpow_one]
      have h3 : (e : ℝ) ^ (1 - p⁻¹) ≤ M := by
        rw [hM, he]
        exact Real.rpow_le_rpow he0 heH (by rw [← he]; exact hθ)
      have h4 : (e : ℝ) ^ p⁻¹ ≤ d := by
        have h5 := Real.rpow_le_rpow (z := p⁻¹) he0 hedp (by rw [← he]; positivity)
        rwa [Real.rpow_rpow_inv hdpos.le (by positivity)] at h5
      rw [h2]
      exact mul_le_mul h3 h4 (Real.rpow_nonneg he0 _) (le_trans zero_le_one hM1)
    have h6 : M * d ≤ 2 * M * (d - 1) := by
      have : M * d ≤ M * (2 * (d - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have : (0 : ℝ) ≤ d := by positivity
    linarith

/-- The integer form of the sharper bound for the orders one and two. -/
lemma excess_two_le_int (hA : A.Nonempty) (hz : (0 : ℤ) ∈ B) (h0 : ∀ b ∈ B, 0 ≤ b) (D : ℕ)
    (hD : (A + B).card = A.card + D) :
    ((A + 2 • B).card : ℝ) - (A + B).card
      ≤ D * Real.sqrt ((1 + 2 * D + (D : ℝ) ^ 2 / A.card) / 2) := by
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set H : ℝ := 1 + 2 * D + (D : ℝ) ^ 2 / A.card with hH
  have hHB : ((2 • B).card : ℝ) ≤ H := by
    have h1 := card_nsmul_le (A := A) (B := B) (r := 1) (h := 2) le_rfl (by omega) hA ⟨0, hz⟩
      (1 + D / A.card) (by rw [one_nsmul, hD]; push_cast; field_simp)
    refine h1.trans_eq ?_
    rw [Nat.cast_ofNat, Nat.cast_one, div_one, Real.rpow_two, hH]
    field_simp
    ring
  have hH1 : 1 ≤ H := by
    have : (0 : ℝ) ≤ (D : ℝ) ^ 2 / A.card := by positivity
    have : (0 : ℝ) ≤ D := by positivity
    linarith
  set z : ℝ := (Real.sqrt (1 + 8 * H) - 1) / 2 with hzdef
  have hsq : Real.sqrt (1 + 8 * H) ^ 2 = 1 + 8 * H := Real.sq_sqrt (by linarith)
  have hz2 : z * (z + 1) = 2 * H := by
    rw [hzdef]; linear_combination hsq / 4
  have hz1 : 1 ≤ z := by
    have h9 : (3 : ℝ) ≤ Real.sqrt (1 + 8 * H) := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [hzdef]; linarith
  have hzs : z / 2 ≤ Real.sqrt (H / 2) := by
    refine (Real.le_sqrt (by linarith) (by linarith)).2 ?_
    nlinarith
  have key := excess_le_of_steps (A := A) (B := B) (r := 1) (h := 2) (Real.sqrt (H / 2))
    (fun a => ?_) D (by rw [one_nsmul]; exact hD)
  · rw [one_nsmul] at key
    calc _ ≤ Real.sqrt (H / 2) * D := key
      _ = D * Real.sqrt (H / 2) := mul_comm _ _
  set d := (newAt A B 1 a).card with hd
  set e := (newAt A B 2 a).card with he'
  have hd1 : 1 ≤ d := one_le_newAt hz h0 1
  set N := B.filter fun b => a + b ∈ newAt A B 1 a with hN
  have hNd : N.card ≤ d := by
    refine card_le_card_of_injOn (fun b => a + b) (fun b hb => (mem_filter.1 hb).2)
      (fun x _ y _ e => add_left_cancel e)
  have hsub : newAt A B 2 a ⊆ N.sym2.image fun s =>
      a + Sym2.lift ⟨fun x y => x + y, fun x y => add_comm x y⟩ s := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 (mem_sdiff.1 hw).1
    rw [two_nsmul] at hy
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := mem_add.1 hy
    have mem : ∀ b c : ℤ, b ∈ B → c ∈ B → b + c = b1 + b2 → b ∈ N := by
      intro b c hb hc hbc
      refine mem_filter.2 ⟨hb, mem_sdiff.2 ⟨vadd_mem_vadd_finset (by rwa [one_nsmul]),
        fun hbad => ?_⟩⟩
      obtain ⟨a', ha', hmem⟩ := mem_biUnion.1 hbad
      obtain ⟨u, hu, e⟩ := mem_vadd_finset.1 hmem
      rw [one_nsmul] at hu
      refine (mem_sdiff.1 hw).2 (mem_biUnion.2 ⟨a', ha', mem_vadd_finset.2 ⟨u + c, ?_, ?_⟩⟩)
      · rw [two_nsmul]; exact add_mem_add hu hc
      · rw [vadd_eq_add] at e ⊢
        rw [vadd_eq_add]
        omega
    refine mem_image.2 ⟨s(b1, b2), ?_, rfl⟩
    exact mk_mem_sym2_iff.2 ⟨mem b1 b2 hb1 hb2 rfl, mem b2 b1 hb2 hb1 (add_comm _ _)⟩
  have hepairs : 2 * e ≤ d * (d + 1) := by
    have h1 : e ≤ (N.card + 1).choose 2 := by
      have := (card_le_card hsub).trans card_image_le
      rwa [card_sym2] at this
    have h2 : (N.card + 1).choose 2 ≤ (d + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have h3 : 2 * (d + 1).choose 2 = d * (d + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (d + 1)]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
    omega
  have heH : (e : ℝ) ≤ H := by
    refine le_trans ?_ hHB
    have : e ≤ (2 • B).card := (card_le_card sdiff_subset).trans (card_vadd_finset _ _).le
    exact_mod_cast this
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hpr : 2 * (e : ℝ) ≤ d * (d + 1) := by exact_mod_cast hepairs
  have main : (e : ℝ) - d ≤ z / 2 * (d - 1) := by
    rcases le_total (d : ℝ) z with h | h
    · have : (d : ℝ) * (d - 1) ≤ z * (d - 1) := mul_le_mul_of_nonneg_right h (by linarith)
      nlinarith
    · have : (z - 1) * z ≤ (d - 1) * z := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
  exact main.trans (mul_le_mul_of_nonneg_right hzs (by linarith))

end Upper

/-! ## Reduction from torsion-free groups to the integers -/

section Transfer

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]

/-- Finitely many points of a torsion-free group can be modelled by integers. -/
lemma exists_int_model (A B : Finset G) (n : ℕ) :
    ∃ A' B' : Finset ℤ, A'.card = A.card ∧ B'.card = B.card ∧
      ∀ q ≤ n, (A' + q • B').card = (A + q • B).card ∧ (q • B').card = (q • B).card := by
  classical
  set H := AddSubgroup.closure ((A ∪ B : Finset G) : Set G) with hH
  have : AddGroup.FG H := AddGroup.closure_finset_fg (A ∪ B)
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.2 inferInstance
  have : HasUniqueDiv H := ⟨fun n hn a b e => Subtype.ext
    (eq_of_nsmul_eq_nsmul_of_addCommute (M := G) hn (AddCommute.all _ _) (congrArg Subtype.val e))⟩
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := H)
  have lift : ∀ S : Finset G, S ⊆ A ∪ B → ∃ S' : Finset H, S'.image H.subtype = S := by
    intro S hS
    refine ⟨S.subtype (· ∈ H), ?_⟩
    have h1 : (S.subtype (· ∈ H)).map (Function.Embedding.subtype _) = S :=
      subtype_map_of_mem fun x hx => AddSubgroup.subset_closure (mem_coe.2 (hS hx))
    rw [map_eq_image] at h1
    exact h1
  obtain ⟨A0, hA0⟩ := lift A subset_union_left
  obtain ⟨B0, hB0⟩ := lift B subset_union_right
  set F : Finset H := (range (n + 1)).biUnion (fun q => (A0 + q • B0) ∪ q • B0) ∪ (A0 ∪ B0)
    with hF
  -- an integer evaluation separating the points of `F`
  let poly : H → Polynomial ℤ := fun x => ∑ i : Fin k, Polynomial.monomial (i : ℕ) (b.repr x i)
  have hpoly : ∀ x, poly x = 0 → x = 0 := by
    intro x hx
    have : ∀ i, b.repr x i = 0 := by
      intro i
      have := congrArg (fun p => p.coeff (i : ℕ)) hx
      simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Polynomial.coeff_zero, Fin.val_inj, sum_ite_eq', mem_univ, ite_true] at this
      exact this
    exact b.repr.map_eq_zero_iff.1 (Finsupp.ext this)
  set bad : Finset ℤ := F.biUnion fun x => F.biUnion fun y => (poly (x - y)).roots.toFinset
    with hbad
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let φ : H →+ ℤ := AddMonoidHom.mk' (fun x => (poly x).eval t) (fun x y => by
    have : poly (x + y) = poly x + poly y := by
      simp only [poly, map_add, Finsupp.add_apply, sum_add_distrib]
    simp only [this, Polynomial.eval_add])
  have hinj : Set.InjOn φ (F : Set H) := by
    intro x hx y hy e
    by_contra hne
    have h0 : poly (x - y) ≠ 0 := fun h => hne (sub_eq_zero.1 (hpoly _ h))
    refine ht (mem_biUnion.2 ⟨x, hx, mem_biUnion.2 ⟨y, hy, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots h0).2 ?_)⟩⟩)
    change φ (x - y) = 0
    rw [map_sub, e, sub_self]
  have hsubinj : Set.InjOn H.subtype (Set.univ : Set H) := Subtype.val_injective.injOn
  have card_eq : ∀ S : Finset H, S ⊆ F → (S.image φ).card = (S.image H.subtype).card := by
    intro S hS
    rw [card_image_of_injOn (hinj.mono (coe_subset.2 hS)),
      card_image_of_injective _ (show Function.Injective H.subtype from Subtype.val_injective)]
  refine ⟨A0.image φ, B0.image φ, ?_, ?_, fun q hq => ?_⟩
  · rw [card_eq A0 (subset_union_left.trans subset_union_right), hA0]
  · rw [card_eq B0 (subset_union_right.trans subset_union_right), hB0]
  have hq' : q ∈ range (n + 1) := mem_range.2 (by omega)
  have hsub : (A0 + q • B0) ∪ q • B0 ⊆ F := fun x hx =>
    mem_union_left _ (mem_biUnion.2 ⟨q, hq', hx⟩)
  constructor
  · rw [← image_nsmul φ, ← image_add, card_eq _ (subset_union_left.trans hsub), image_add,
      image_nsmul H.subtype, hA0, hB0]
  · rw [← image_nsmul φ, card_eq _ (subset_union_right.trans hsub), image_nsmul H.subtype, hB0]

/-- Integer model in which moreover `0` is the least element of `B`. -/
lemma exists_normal_model (A B : Finset G) (hB : B.Nonempty) (n : ℕ) :
    ∃ A' B' : Finset ℤ, A'.card = A.card ∧ (0 : ℤ) ∈ B' ∧ (∀ b ∈ B', 0 ≤ b) ∧
      ∀ q ≤ n, (A' + q • B').card = (A + q • B).card := by
  obtain ⟨A', B', hA, hBc, h⟩ := exists_int_model A B n
  have hB' : B'.Nonempty := card_pos.1 (hBc ▸ hB.card_pos)
  set m := B'.min' hB' with hm
  have sing : ∀ (a : ℤ) (s : Finset ℤ), a +ᵥ s = {a} + s := fun a s => by
    rw [singleton_add]
  have trans : ∀ q : ℕ, q • ((-m) +ᵥ B') = (q • (-m)) +ᵥ (q • B') := by
    intro q
    rw [sing, nsmul_add, nsmul_singleton, ← sing]
  refine ⟨A', (-m) +ᵥ B', hA, ?_, ?_, fun q hq => ?_⟩
  · exact mem_vadd_finset.2 ⟨m, B'.min'_mem hB', by simp⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := mem_vadd_finset.1 hb
    have := B'.min'_le c hc
    rw [vadd_eq_add]
    omega
  · rw [trans, ← (h q hq).1]
    have : A' + ((q • (-m)) +ᵥ (q • B')) = (q • (-m)) +ᵥ (A' + q • B') := by
      rw [sing, sing, add_left_comm]
    rw [this, card_vadd_finset]

/-- **General upper bound**, explicit form. -/
theorem excess_le {r h : ℕ} (hr : 1 ≤ r) (hrh : r < h) (A B : Finset G) (hA : A.Nonempty)
    (hB : B.Nonempty) (D : ℕ) (hD : (A + r • B).card = A.card + D) :
    ((A + h • B).card : ℝ) - (A + r • B).card
      ≤ 2 * D * (1 + A.card * ((1 + (D : ℝ) / A.card) ^ ((h : ℝ) / r) - 1))
        ^ (1 - (r : ℝ) / h) := by
  obtain ⟨A', B', hAc, hz, h0, hq⟩ := exists_normal_model A B hB h
  have hA' : A'.Nonempty := card_pos.1 (hAc ▸ hA.card_pos)
  have := excess_le_int hr hrh hA' hz h0 D (by rw [hq r hrh.le, hD, hAc])
  rwa [hq r hrh.le, hq h le_rfl, hAc] at this

/-- **Upper bound for the orders one and two** (the right inequality of Theorem 1). -/
theorem excess_two_le (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (D : ℕ)
    (hD : (A + B).card = A.card + D) :
    ((A + 2 • B).card : ℝ) - (A + B).card
      ≤ D * Real.sqrt ((1 + 2 * D + (D : ℝ) ^ 2 / A.card) / 2) := by
  obtain ⟨A', B', hAc, hz, h0, hq⟩ := exists_normal_model A B hB 2
  have hA' : A'.Nonempty := card_pos.1 (hAc ▸ hA.card_pos)
  have h1 := hq 1 (by omega)
  rw [one_nsmul, one_nsmul] at h1
  have := excess_two_le_int hA' hz h0 D (by rw [h1, hD, hAc])
  rwa [h1, hq 2 le_rfl, hAc] at this

/-- **Bound (2)**: `|A+hB| - |A+rB| ≪_{r,h} D [D (1+D/m)^{p-1}]^{1-1/p}` with `p = h/r`. -/
theorem excess_le_order {r h : ℕ} (hr : 1 ≤ r) (hrh : r < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type*) [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
      (A B : Finset G), A.Nonempty → B.Nonempty → ∀ D : ℕ, (A + r • B).card = A.card + D →
      ((A + h • B).card : ℝ) - (A + r • B).card
        ≤ C * D * (D * (1 + (D : ℝ) / A.card) ^ ((h : ℝ) / r - 1)) ^ (1 - (r : ℝ) / h) := by
  set p : ℝ := (h : ℝ) / r with hp
  have hrpos : (0 : ℝ) < r := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hhpos : (0 : ℝ) < h := by
    have : 0 < h := by omega
    exact_mod_cast this
  have hp1 : 1 ≤ p := by
    rw [hp, le_div_iff₀ hrpos, one_mul]
    exact_mod_cast hrh.le
  set θ : ℝ := 1 - (r : ℝ) / h with hθdef
  have hθ : 0 ≤ θ := by
    rw [hθdef, sub_nonneg, div_le_one hhpos]
    exact_mod_cast hrh.le
  refine ⟨2 * (1 + p) ^ θ, mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) _), ?_⟩
  intro G _ _ _ A B hA hB D hD
  have h1 := excess_le hr hrh A B hA hB D hD
  rcases Nat.eq_zero_or_pos D with hD0 | hD0
  · subst hD0
    simpa using h1
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD0
  set K : ℝ := 1 + (D : ℝ) / A.card with hK
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) ≤ (D : ℝ) / A.card := by positivity
    linarith
  have hKpos : 0 < K := by linarith
  -- the mean value estimate `K^p - 1 ≤ p (K - 1) K^(p-1)`
  have hmv : K ^ p - 1 ≤ p * (K - 1) * K ^ (p - 1) := by
    have h2 := one_add_mul_self_le_rpow_one_add (s := K⁻¹ - 1)
      (by have := inv_pos.2 hKpos; linarith) hp1
    rw [add_sub_cancel, Real.inv_rpow hKpos.le] at h2
    have h3 : 0 < K ^ p := Real.rpow_pos_of_pos hKpos _
    have h4 := mul_le_mul_of_nonneg_right h2 h3.le
    rw [inv_mul_cancel₀ h3.ne'] at h4
    have h5 : K ^ p = K ^ (p - 1) * K := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add_one hKpos.ne']
    have h6 : (K⁻¹ - 1) * K ^ p = -((K - 1) * K ^ (p - 1)) := by
      rw [h5]; field_simp; ring
    have h7 : (1 + p * (K⁻¹ - 1)) * K ^ p = K ^ p - p * ((K - 1) * K ^ (p - 1)) := by
      linear_combination p * h6
    rw [h7] at h4
    linarith
  set X : ℝ := D * K ^ (p - 1) with hX
  have hKp : 1 ≤ K ^ (p - 1) := Real.one_le_rpow hK1 (by linarith)
  have hX1 : 1 ≤ X := by
    calc (1 : ℝ) = 1 * 1 := (mul_one _).symm
      _ ≤ D * K ^ (p - 1) := mul_le_mul hDr hKp zero_le_one (by positivity)
  have hH : 1 + A.card * (K ^ p - 1) ≤ (1 + p) * X := by
    have h2 := mul_le_mul_of_nonneg_left hmv hApos.le
    have h3 : (A.card : ℝ) * (K - 1) = D := by
      rw [hK]; field_simp; ring
    have h4 : (A.card : ℝ) * (p * (K - 1) * K ^ (p - 1)) = p * X := by
      rw [hX, ← h3]; ring
    nlinarith
  have hH0 : 0 ≤ 1 + A.card * (K ^ p - 1) := by
    have : 1 ≤ K ^ p := Real.one_le_rpow hK1 (by linarith)
    have := mul_nonneg hApos.le (sub_nonneg.2 this)
    linarith
  refine h1.trans ?_
  have h5 := Real.rpow_le_rpow hH0 hH hθ
  rw [Real.mul_rpow (by linarith) (by linarith)] at h5
  calc 2 * (D : ℝ) * (1 + A.card * (K ^ p - 1)) ^ θ
      ≤ 2 * D * ((1 + p) ^ θ * X ^ θ) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 2 * (1 + p) ^ θ * D * X ^ θ := by ring

end Transfer

/-! ## The set of attainable excesses, and starting points placed in separate layers -/

section Levels

/-- The values of `|A+hB| - |A+rB|` over finite nonempty `A, B` with `|A| = m` and
`|A+rB| = m + D`. -/
def excessValues (G : Type*) [AddCommGroup G] [DecidableEq G] (r h m D : ℕ) : Set ℕ :=
  {n | ∃ A B : Finset G, A.Nonempty ∧ B.Nonempty ∧ A.card = m ∧ (A + r • B).card = m + D ∧
    (A + h • B).card = m + D + n}

variable {r h : ℕ}

lemma mem_excessValues_int {G : Type*} [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
    (hrh : r ≤ h) (A B : Finset G) (hB : B.Nonempty) (m D n : ℕ) (hm : A.card = m) (hm1 : 1 ≤ m)
    (hD : (A + r • B).card = m + D) (hn : m + D + n ≤ (A + h • B).card) :
    ∃ N ∈ excessValues ℤ r h m D, n ≤ N := by
  obtain ⟨A', B', hA', hB', hq⟩ := exists_int_model A B h
  have hBne : B'.Nonempty := card_pos.1 (hB' ▸ hB.card_pos)
  have h1 := (hq r hrh).1
  have h2 := (hq h le_rfl).1
  have h3 := card_add_nsmul_mono A' B' hBne hrh
  refine ⟨(A' + h • B').card - (m + D), ⟨A', B', card_pos.1 (by omega), hBne, by omega,
    by omega, by omega⟩, by omega⟩

/-- Copies of the sets `F i` placed in distinct layers of `G × ℤ`. -/
lemma exists_of_layers {G : Type*} [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
    {ι : Type*} [Fintype ι] (hrh : r ≤ h) (B : Finset G) (hB : B.Nonempty) (F : ι → Finset G)
    (m D : ℕ) (hm : ∑ i, (F i).card = m) (hm1 : 1 ≤ m) (hD : ∑ i, (F i + r • B).card = m + D) :
    ∃ N ∈ excessValues ℤ r h m D, ∑ i, ((F i + h • B).card - (F i + r • B).card) ≤ N := by
  classical
  set e : ι → ℤ := fun i => ((Fintype.equivFin ι i : ℕ) : ℤ) with he
  have einj : Function.Injective e := fun a b hab =>
    (Fintype.equivFin ι).injective (Fin.ext (by simp only [he] at hab; exact_mod_cast hab))
  set lv : (ι → Finset G) → Finset (G × ℤ) := fun F => univ.biUnion fun i => F i ×ˢ {e i} with hlv
  have card_lv : ∀ F : ι → Finset G, (lv F).card = ∑ i, (F i).card := by
    intro F
    rw [hlv, card_biUnion]
    · simp
    · intro a _ b _ hab
      refine disjoint_left.2 fun x hxa hxb => hab (einj ?_)
      rw [mem_product, mem_singleton] at hxa hxb
      rw [← hxa.2, ← hxb.2]
  have nsm : ∀ q : ℕ, q • (B ×ˢ ({0} : Finset ℤ)) = (q • B) ×ˢ ({0} : Finset ℤ) := by
    intro q
    induction q with
    | zero =>
      rw [zero_nsmul, zero_nsmul]
      change ({0} : Finset (G × ℤ)) = {0} ×ˢ {0}
      rw [singleton_product_singleton]
      rfl
    | succ q ih =>
      rw [succ_nsmul, succ_nsmul, ih, product_add_product_comm, singleton_add_singleton,
        add_zero]
  have add_lv : ∀ q : ℕ, lv F + q • (B ×ˢ ({0} : Finset ℤ)) = lv (fun i => F i + q • B) := by
    intro q
    rw [nsm, hlv]
    simp only
    have e2 : ∀ i, (F i + q • B) ×ˢ {e i} = F i ×ˢ {e i} + (q • B) ×ˢ ({0} : Finset ℤ) := by
      intro i
      rw [product_add_product_comm, singleton_add_singleton, add_zero]
    simp only [e2]
    ext x
    simp only [mem_add, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨i, hy⟩, z, hz, rfl⟩
      exact ⟨i, y, hy, z, hz, rfl⟩
    · rintro ⟨i, y, hy, z, hz, rfl⟩
      exact ⟨y, ⟨i, hy⟩, z, hz, rfl⟩
  have mono : ∀ i, (F i + r • B).card ≤ (F i + h • B).card := fun i =>
    card_add_nsmul_mono _ _ hB hrh
  refine mem_excessValues_int hrh (lv F) (B ×ˢ {0}) (hB.product (singleton_nonempty _)) m D _
    (by rw [card_lv, hm]) hm1 (by rw [add_lv, card_lv, hD]) ?_
  rw [add_lv, card_lv, ← hD, ← sum_add_distrib]
  exact (sum_congr rfl fun i _ => by have := mono i; omega).le

/-- A set with at least two elements has `|qB| ≥ q + 1`. -/
lemma card_nsmul_ge {B : Finset ℤ} (hB : 2 ≤ B.card) (q : ℕ) : q + 1 ≤ (q • B).card := by
  have hne : B.Nonempty := card_pos.1 (by omega)
  induction q with
  | zero => simp
  | succ q ih =>
    have := card_add_card_le (hne.nsmul (n := q)) hne
    rw [succ_nsmul]
    omega

/-- For `D > 0` the excess is at least `h - r`, and `D ≥ r`. -/
lemma excess_int_lower (hrh : r ≤ h) {m D N : ℕ} (hD : 0 < D)
    (hN : N ∈ excessValues ℤ r h m D) : r ≤ D ∧ h - r ≤ N := by
  obtain ⟨A, B, hA, hB, hm, hr, hh⟩ := hN
  have hB2 : 2 ≤ B.card := by
    by_contra hc
    have h1 : B.card = 1 := by have := hB.card_pos; omega
    obtain ⟨b, rfl⟩ := card_eq_one.1 h1
    rw [nsmul_singleton, add_comm A, singleton_add, card_vadd_finset] at hr
    omega
  have hne : B.Nonempty := hB
  constructor
  · have h1 := card_add_card_le hA (hne.nsmul (n := r))
    have := card_nsmul_ge hB2 r
    omega
  · have h1 := card_add_card_le (hA.add (hne.nsmul (n := r))) (hne.nsmul (n := h - r))
    rw [add_assoc, ← add_nsmul, show r + (h - r) = h by omega] at h1
    have := card_nsmul_ge hB2 (h - r)
    omega

lemma int_add_Icc (a b c d : ℤ) (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  ext z
  simp only [mem_add, mem_Icc]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    omega
  · intro hz
    refine ⟨max a (z - d), by omega, z - max a (z - d), by omega, by ring⟩

lemma nsmul_Icc_one (q : ℕ) : q • Icc (0 : ℤ) 1 = Icc (0 : ℤ) q := by
  induction q with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, Icc_self, singleton_zero]
  | succ q ih =>
    rw [succ_nsmul, ih, int_add_Icc _ _ _ _ (Int.natCast_nonneg q) zero_le_one]
    simp

/-- Every `r ≤ D ≤ m` is attainable; if `r ∣ D` the excess can be taken at least
`(D/r)(h-r)`. -/
lemma attain_small (hr : 1 ≤ r) (hrh : r ≤ h) {m D : ℕ} (hrD : r ≤ D) (hDm : D ≤ m) :
    ∃ N ∈ excessValues ℤ r h m D, (D % r = 0 → D / r * (h - r) ≤ N) := by
  set q := D / r with hq
  set g := D % r with hg
  have hqg : r * q + g = D := Nat.div_add_mod D r
  have hgr : g < r := Nat.mod_lt _ (by omega)
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff (by omega)).2 hrD
  have hqD : q ≤ r * q := Nat.le_mul_of_pos_left _ (by omega)
  set n := m - (q - 1) with hn
  have hn1 : 1 ≤ n := by omega
  -- the single block, possibly with one gap
  set K : Finset ℤ := if g = 0 then Icc 0 ((n : ℤ) - 1)
    else insert 0 (Icc ((g : ℤ) + 1) ((g : ℤ) + n - 1)) with hK
  have hKcard : K.card = n := by
    rw [hK]
    split_ifs with h0
    · rw [Int.card_Icc]; omega
    · rw [card_insert_of_notMem (by rw [mem_Icc]; omega), Int.card_Icc]
      omega
  have hKsum : ∀ t : ℕ, r ≤ t → (K + Icc (0 : ℤ) t).card = n + g + t := by
    intro t ht
    have : K + Icc (0 : ℤ) t = Icc (0 : ℤ) ((n : ℤ) + g + t - 1) := by
      rw [hK]
      split_ifs with h0
      · rw [int_add_Icc _ _ _ _ (by omega) (by omega)]
        congr 1
        omega
      · have hn2 : 2 ≤ n := by omega
        rw [insert_eq, union_add, singleton_add, int_add_Icc _ _ _ _ (by omega) (by omega)]
        ext z
        simp only [mem_union, mem_vadd_finset, mem_Icc, vadd_eq_add, zero_add, exists_eq_right]
        omega
    rw [this, Int.card_Icc]
    omega
  set F : Option (Fin (q - 1)) → Finset ℤ := fun i => i.elim K fun _ => {0} with hF
  have hB : (Icc (0 : ℤ) 1).Nonempty := ⟨0, by simp⟩
  have hpt : ∀ t : ℕ, (({0} : Finset ℤ) + Icc (0 : ℤ) t).card = t + 1 := by
    intro t
    rw [singleton_add, card_vadd_finset, Int.card_Icc]
    omega
  have hsum : ∀ t : ℕ, r ≤ t → ∑ i, (F i + t • Icc (0 : ℤ) 1).card
      = (n + g + t) + (q - 1) * (t + 1) := by
    intro t ht
    rw [Fintype.sum_option]
    simp only [hF, Option.elim, nsmul_Icc_one, hKsum t ht, hpt, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
  obtain ⟨N, hN, hle⟩ := exists_of_layers (r := r) (h := h) hrh (Icc (0 : ℤ) 1) hB F m D (by
    rw [Fintype.sum_option]
    simp only [hF, Option.elim, hKcard, card_singleton, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega) (by omega) (by
    rw [hsum r le_rfl]
    have : (q - 1) * (r + 1) + r + 1 = q * r + q := by
      obtain ⟨a, ha⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
      rw [ha, Nat.add_sub_cancel]; ring
    rw [mul_comm] at this
    have e : r * q = q * r := mul_comm _ _
    rw [mul_comm (q - 1)]
    omega)
  refine ⟨N, hN, fun h0 => le_trans ?_ hle⟩
  have hterm : ∀ i, h - r ≤ (F i + h • Icc (0 : ℤ) 1).card - (F i + r • Icc (0 : ℤ) 1).card := by
    intro i
    cases i with
    | none =>
      simp only [hF, Option.elim, nsmul_Icc_one, hKsum r le_rfl, hKsum h hrh]
      omega
    | some i =>
      simp only [hF, Option.elim, nsmul_Icc_one, hpt]
      omega
  refine le_trans ?_ (sum_le_sum fun i _ => hterm i)
  rw [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, smul_eq_mul,
    show q - 1 + 1 = q by omega]

/-- A long block with one gap together with `t` isolated starts. -/
lemma core_and_singletons (hrh : r ≤ h) (B : Finset ℤ) (M : ℕ) (h0 : (0 : ℤ) ∈ B)
    (hM : (M : ℤ) ∈ B) (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ M) (hd1 : 1 ≤ r * M) (n g t : ℕ)
    (hg : g ≤ r * M) (hn : 2 * (r * M) ≤ n) :
    ∃ N ∈ excessValues ℤ r h (n + t) (r * M + g + t * ((r • B).card - 1)),
      t * ((h • B).card - (r • B).card) ≤ N := by
  set d := r * M with hd
  have hne : B.Nonempty := ⟨0, h0⟩
  have hrB : ∀ x ∈ r • B, 0 ≤ x ∧ x ≤ (d : ℤ) := by
    have : ∀ q : ℕ, ∀ x ∈ q • B, 0 ≤ x ∧ x ≤ (q : ℤ) * M := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        intro x hx
        rw [succ_nsmul] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hx
        have h1 := ih u hu
        have h2 := hB v hv
        push_cast
        constructor <;> nlinarith
    intro x hx
    simpa [hd] using this r x hx
  have h0r : (0 : ℤ) ∈ r • B := by
    have := nsmul_mem_nsmul (n := r) h0
    rwa [smul_zero] at this
  have hdr : (d : ℤ) ∈ r • B := by
    have := nsmul_mem_nsmul (n := r) hM
    rwa [nsmul_eq_mul, ← Nat.cast_mul] at this
  set K : Finset ℤ := Icc 0 ((d : ℤ) - 1) ∪ Icc ((d : ℤ) + g) ((n : ℤ) + g - 1) with hK
  have hKcard : K.card = n := by
    rw [hK, card_union_of_disjoint, Int.card_Icc, Int.card_Icc]
    · omega
    · refine disjoint_left.2 fun x hx hy => ?_
      rw [mem_Icc] at hx hy
      omega
  have hKr : (K + r • B).card = n + g + d := by
    have : K + r • B = Icc (0 : ℤ) ((n : ℤ) + g + d - 1) := by
      refine Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
      · obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
        have := hrB y hy
        rw [hK, mem_union, mem_Icc, mem_Icc] at hx
        rw [mem_Icc]
        omega
      · rw [mem_Icc] at hz
        have mk : ∀ x y : ℤ, ((0 ≤ x ∧ x ≤ d - 1) ∨ (d + g ≤ x ∧ x ≤ n + g - 1)) →
            y ∈ r • B → x + y = z → z ∈ K + r • B := by
          intro x y hx hy e
          rw [← e]
          refine add_mem_add ?_ hy
          rw [hK, mem_union, mem_Icc, mem_Icc]
          exact hx
        by_cases h1 : z ≤ d - 1
        · exact mk z 0 (by omega) h0r (add_zero _)
        by_cases h2 : z ≤ 2 * d - 1
        · exact mk (z - d) d (by omega) hdr (by ring)
        by_cases h3 : z ≤ n + g - 1
        · exact mk z 0 (by omega) h0r (add_zero _)
        · exact mk (z - d) d (by omega) hdr (by ring)
    rw [this, Int.card_Icc]
    omega
  have hpt : ∀ q : ℕ, (({0} : Finset ℤ) + q • B).card = (q • B).card := by
    intro q
    rw [singleton_add, card_vadd_finset]
  set F : Option (Fin t) → Finset ℤ := fun i => i.elim K fun _ => {0} with hF
  have hs : 1 ≤ (r • B).card := card_pos.2 ⟨0, h0r⟩
  obtain ⟨N, hN, hle⟩ := exists_of_layers (r := r) (h := h) hrh B hne F (n + t)
    (d + g + t * ((r • B).card - 1)) (by
    rw [Fintype.sum_option]
    simp only [hF, Option.elim, hKcard, card_singleton, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]) (by omega) (by
    rw [Fintype.sum_option]
    simp only [hF, Option.elim, hKr, hpt, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    obtain ⟨a, ha⟩ : ∃ a, (r • B).card = a + 1 := ⟨(r • B).card - 1, by omega⟩
    rw [ha, Nat.add_sub_cancel, mul_add, mul_one]
    omega)
  refine ⟨N, hN, le_trans ?_ hle⟩
  rw [Fintype.sum_option]
  simp only [hF, Option.elim, hpt, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.le_add_left _ _

end Levels

/-! ## Thin bases: the range `D ≤ m` -/

section Thin

variable {r h : ℕ}

lemma exists_root (j x : ℕ) (hj : j ≠ 0) : ∃ k, k ^ j ≤ x ∧ x < (k + 1) ^ j := by
  have hex : ∃ n, x < n ^ j :=
    ⟨x + 1, lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_self_pow hj _)⟩
  have hpos : 0 < Nat.find hex := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0, zero_pow hj] at this
    omega
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    omega
  · rw [Nat.sub_add_cancel hpos]
    exact Nat.find_spec hex

/-- The integers with `h` digits in base `k`, at most one of them nonzero. -/
def thin (h k : ℕ) : Finset ℤ :=
  (range h ×ˢ range k).image fun p => ((k ^ p.1 * p.2 : ℕ) : ℤ)

lemma thin_bounds {k : ℕ} (hk : 1 ≤ k) :
    ∀ b ∈ thin h k, 0 ≤ b ∧ b ≤ ((k ^ (h - 1) * (k - 1) : ℕ) : ℤ) := by
  intro b hb
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
  rw [mem_product, mem_range, mem_range] at hp
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ?_⟩
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hk (by omega)) (by omega)

lemma mem_thin {k i a : ℕ} (hi : i < h) (ha : a < k) : ((k ^ i * a : ℕ) : ℤ) ∈ thin h k :=
  mem_image.2 ⟨(i, a), mem_product.2 ⟨mem_range.2 hi, mem_range.2 ha⟩, rfl⟩

lemma sum_digits (L F n : ℕ) : ∑ i ∈ range n, F / L ^ i % L * L ^ i = F % L ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]

lemma pow_le_card_thin {k q : ℕ} (hk : 1 ≤ k) (hq : q ≤ h) : k ^ q ≤ (q • thin h k).card := by
  have : (range (k ^ q)).image (fun n : ℕ => (n : ℤ)) ⊆ q • thin h k := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hn
    have e : (n : ℤ) = ∑ i ∈ range q, ((k ^ i * (n / k ^ i % k) : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, Nat.cast_inj]
      conv_lhs => rw [← Nat.mod_eq_of_lt hn, ← sum_digits]
      exact sum_congr rfl fun i _ => mul_comm _ _
    have := sum_mem_pointwise (range q) (fun _ => thin h k)
      (fun i => ((k ^ i * (n / k ^ i % k) : ℕ) : ℤ)) fun i hi =>
        mem_thin (lt_of_lt_of_le (mem_range.1 hi) hq) (Nat.mod_lt _ (by omega))
    rw [sum_const, card_range] at this
    rwa [e]
  refine le_trans ?_ (card_le_card this)
  rw [card_image_of_injective _ Nat.cast_injective, card_range]

lemma card_thin_le (k : ℕ) : (thin h k).card ≤ h * k := by
  refine card_image_le.trans ?_
  rw [card_product, card_range, card_range]

/-- The construction for `D` large and at most `m`. -/
lemma thin_construction (hr : 1 ≤ r) (hrh : r < h) {k m D : ℕ} (hk : 5 ≤ k)
    (hlo : 3 * r * k ^ h ≤ D) (hDm : D ≤ m) :
    ∃ N t : ℕ, N ∈ excessValues ℤ r h m D ∧
      t * ((h • thin h k).card - (r • thin h k).card) ≤ N ∧
      D < 3 * t * ((r • thin h k).card - 1) := by
  set B := thin h k with hB
  set M := k ^ (h - 1) * (k - 1) with hM
  set d := r * M with hd
  set s := (r • B).card - 1 with hs
  have hk1 : 1 ≤ k := by omega
  have h0 : (0 : ℤ) ∈ B := by
    have := mem_thin (h := h) (k := k) (i := 0) (a := 0) (by omega) (by omega)
    simpa using this
  have hMB : (M : ℤ) ∈ B := mem_thin (by omega) (by omega)
  have hkr : k ≤ k ^ r := Nat.le_self_pow (by omega) k
  have hcardr : k ^ r ≤ (r • B).card := pow_le_card_thin hk1 hrh.le
  have hs4 : 4 ≤ s := by omega
  have hdk : d ≤ r * k ^ h := by
    refine Nat.mul_le_mul le_rfl ?_
    have : k ^ h = k ^ (h - 1) * k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hM, this]
    exact Nat.mul_le_mul le_rfl (by omega)
  have h3d : 3 * d ≤ D := by nlinarith
  have hsd : s ≤ d := by
    have hsub : r • B ⊆ Icc (0 : ℤ) d := by
      have : ∀ q : ℕ, q • B ⊆ Icc (0 : ℤ) (q * M) := by
        intro q
        induction q with
        | zero =>
          intro x hx
          rw [zero_nsmul, mem_zero] at hx
          simp [hx]
        | succ q ih =>
          intro x hx
          rw [succ_nsmul] at hx
          obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hx
          have h1 := mem_Icc.1 (ih hu)
          have h2 := thin_bounds hk1 v hv
          rw [← hM] at h2
          rw [mem_Icc]
          push_cast
          constructor <;> nlinarith [h2.1, h2.2]
      simpa [hd] using this r
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  have hd1 : 1 ≤ d := by omega
  set t := (D - d) / s with ht
  set g := (D - d) % s with hg
  have htg : s * t + g = D - d := Nat.div_add_mod _ _
  have hgs : g < s := Nat.mod_lt _ (by omega)
  have ht1 : 1 ≤ t := (Nat.one_le_div_iff (by omega)).2 (by omega)
  have h4t : 4 * t ≤ D := by
    have : 4 * t ≤ s * t := Nat.mul_le_mul hs4 le_rfl
    omega
  have htm : t ≤ m := by omega
  obtain ⟨N, hN, hle⟩ := core_and_singletons hrh.le B M h0 hMB (thin_bounds hk1) hd1 (m - t) g t
    (by omega) (by rw [← hd]; omega)
  have hD' : d + g + t * s = D := by
    rw [mul_comm t]
    omega
  rw [Nat.sub_add_cancel htm, ← hd, ← hs, hD'] at hN
  refine ⟨N, t, hN, hle, ?_⟩
  have h2 : s ≤ s * t := Nat.le_mul_of_pos_right _ ht1
  have e : 3 * t * s = 3 * (s * t) := by ring
  omega

/-- Bound (5): for `r ≤ D ≤ m` there is an excess of order at least `D^{2-r/h}`. -/
lemma lower_mid (hr : 1 ≤ r) (hrh : r < h) :
    ∃ C : ℕ, ∀ m D : ℕ, r ≤ D → D ≤ m →
      ∃ N ∈ excessValues ℤ r h m D, D ^ (2 * h - r) ≤ C * N ^ h := by
  set k0 := 2 * h ^ r + 5 with hk0
  set D0 := 3 * r * k0 ^ h with hD0
  refine ⟨D0 ^ (2 * h - r) + (3 * r * 2 ^ h) ^ (h - r) * (6 * h ^ r) ^ h, fun m D hrD hDm => ?_⟩
  by_cases hsmall : D < D0
  · obtain ⟨N, hN, _⟩ := attain_small hr hrh.le hrD hDm
    have hN1 : 1 ≤ N := by
      have := (excess_int_lower hrh.le (by omega) hN).2
      omega
    refine ⟨N, hN, ?_⟩
    calc D ^ (2 * h - r) ≤ D0 ^ (2 * h - r) := Nat.pow_le_pow_left hsmall.le _
      _ ≤ (D0 ^ (2 * h - r) + (3 * r * 2 ^ h) ^ (h - r) * (6 * h ^ r) ^ h) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ hN1)
  obtain ⟨k, hk1, hk2⟩ := exists_root h (D / (3 * r)) (by omega)
  have hk0k : k0 ≤ k := by
    by_contra hc
    have h1 : (k + 1) ^ h ≤ k0 ^ h := Nat.pow_le_pow_left (by omega) h
    have h2 : k0 ^ h ≤ D / (3 * r) := by
      rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hD0]
      omega
    omega
  have hlo : 3 * r * k ^ h ≤ D := by
    have := (Nat.le_div_iff_mul_le (show 0 < 3 * r by omega)).1 hk1
    rwa [mul_comm]
  have hhi : D ≤ 3 * r * 2 ^ h * k ^ h := by
    have h1 := (Nat.div_lt_iff_lt_mul (show 0 < 3 * r by omega)).1 hk2
    have h2 : (k + 1) ^ h ≤ (2 * k) ^ h := Nat.pow_le_pow_left (by omega) h
    rw [mul_pow] at h2
    have h3 := Nat.mul_le_mul_right (3 * r) h2
    have e : 2 ^ h * k ^ h * (3 * r) = 3 * r * 2 ^ h * k ^ h := by ring
    omega
  obtain ⟨N, t, hN, hle, hD⟩ := thin_construction hr hrh (k := k) (by omega) hlo hDm
  refine ⟨N, hN, ?_⟩
  set B := thin h k with hB
  have hk1' : 1 ≤ k := by omega
  have hcard : k ^ h ≤ (h • B).card := pow_le_card_thin hk1' le_rfl
  have hrcard : (r • B).card ≤ (h * k) ^ r :=
    Finset.card_nsmul_le.trans (Nat.pow_le_pow_left (card_thin_le k) r)
  have hsplit : k ^ h = k ^ (h - r) * k ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hrh.le]
  have h2s : 2 * (h * k) ^ r ≤ k ^ h := by
    rw [mul_pow, hsplit, ← mul_assoc]
    refine Nat.mul_le_mul ?_ le_rfl
    exact le_trans (by omega : 2 * h ^ r ≤ k) (Nat.le_self_pow (by omega) k)
  have hA : t * k ^ h ≤ 2 * N := by
    have h1 : k ^ h ≤ 2 * ((h • B).card - (r • B).card) := by omega
    calc t * k ^ h ≤ t * (2 * ((h • B).card - (r • B).card)) := Nat.mul_le_mul le_rfl h1
      _ = 2 * (t * ((h • B).card - (r • B).card)) := by ring
      _ ≤ 2 * N := Nat.mul_le_mul le_rfl hle
  have hDk : D * k ^ (h - r) ≤ 6 * h ^ r * N := by
    have h1 : D ≤ 3 * t * (h * k) ^ r :=
      le_trans hD.le (Nat.mul_le_mul le_rfl ((Nat.sub_le _ _).trans hrcard))
    calc D * k ^ (h - r) ≤ 3 * t * (h * k) ^ r * k ^ (h - r) := Nat.mul_le_mul h1 le_rfl
      _ = 3 * h ^ r * (t * k ^ h) := by rw [mul_pow, hsplit]; ring
      _ ≤ 3 * h ^ r * (2 * N) := Nat.mul_le_mul le_rfl hA
      _ = 6 * h ^ r * N := by ring
  calc D ^ (2 * h - r) = D ^ h * D ^ (h - r) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ D ^ h * (3 * r * 2 ^ h * k ^ h) ^ (h - r) :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hhi _)
    _ = (3 * r * 2 ^ h) ^ (h - r) * (D * k ^ (h - r)) ^ h := by
        rw [mul_pow (3 * r * 2 ^ h), mul_pow D, ← pow_mul k, ← pow_mul k, mul_comm h (h - r)]
        ring
    _ ≤ (3 * r * 2 ^ h) ^ (h - r) * (6 * h ^ r * N) ^ h :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hDk _)
    _ = (3 * r * 2 ^ h) ^ (h - r) * (6 * h ^ r) ^ h * N ^ h := by
        simp only [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _) le_rfl

end Thin

/-! ## Unions of coordinate segments -/

section Box

/-- `⌈x / l⌉` for a nonnegative integer `x`. -/
def ceilDiv (l : ℕ) (x : ℤ) : ℕ := (x.toNat + l - 1) / l

lemma ceilDiv_le_iff {l k : ℕ} {x : ℤ} (hl : 1 ≤ l) (hx : 0 ≤ x) :
    ceilDiv l x ≤ k ↔ x ≤ (k : ℤ) * l := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  unfold ceilDiv
  rw [Int.toNat_natCast, ← Nat.cast_mul, Nat.cast_le, ← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
  omega

lemma ceilDiv_zero {l : ℕ} : ceilDiv l 0 = 0 := by
  unfold ceilDiv
  rcases Nat.eq_zero_or_pos l with h | h
  · simp [h]
  · exact Nat.div_eq_of_lt (by simp; omega)

lemma one_le_ceilDiv {l : ℕ} {x : ℤ} (hl : 1 ≤ l) (hx : 0 < x) : 1 ≤ ceilDiv l x := by
  unfold ceilDiv
  exact (Nat.one_le_div_iff (by omega)).2 (by omega)

lemma ceilDiv_add_le {l : ℕ} {x y : ℤ} (hl : 1 ≤ l) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ceilDiv l (x + y) ≤ ceilDiv l x + ceilDiv l y := by
  rw [ceilDiv_le_iff hl (by omega), Nat.cast_add, add_mul]
  exact add_le_add ((ceilDiv_le_iff hl hx).1 le_rfl) ((ceilDiv_le_iff hl hy).1 le_rfl)

variable {s : ℕ}

/-- `qB₀`, where `B₀` is the union of the segments `[0, ℓ i]` on the coordinate axes. -/
def axes (ℓ : Fin s → ℕ) (q : ℕ) : Finset (Fin s → ℤ) :=
  (Fintype.piFinset fun i => Icc (0 : ℤ) (q * ℓ i)).filter fun x => ∑ i, ceilDiv (ℓ i) (x i) ≤ q

variable {ℓ : Fin s → ℕ}

lemma mem_axes (hℓ : ∀ i, 1 ≤ ℓ i) {q : ℕ} {x : Fin s → ℤ} :
    x ∈ axes ℓ q ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, ceilDiv (ℓ i) (x i) ≤ q := by
  rw [axes, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (mem_Icc.1 (h1 i)).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => mem_Icc.2 ⟨h1 i, (ceilDiv_le_iff (hℓ i) (h1 i)).1 ?_⟩, h2⟩
    exact (single_le_sum (f := fun j => ceilDiv (ℓ j) (x j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans h2

lemma axes_add_one (hℓ : ∀ i, 1 ≤ ℓ i) (q : ℕ) : axes ℓ q + axes ℓ 1 = axes ℓ (q + 1) := by
  refine Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    rw [mem_axes hℓ] at hx hy ⊢
    refine ⟨fun i => add_nonneg (hx.1 i) (hy.1 i), ?_⟩
    have := sum_le_sum (s := univ) fun i _ => ceilDiv_add_le (hℓ i) (hx.1 i) (hy.1 i)
    rw [sum_add_distrib] at this
    exact this.trans (add_le_add hx.2 hy.2)
  · rw [mem_axes hℓ] at hz
    have hzero : (0 : Fin s → ℤ) ∈ axes ℓ 1 :=
      (mem_axes hℓ).2 ⟨fun _ => le_rfl, by simp [ceilDiv_zero]⟩
    by_cases hq : ∑ i, ceilDiv (ℓ i) (z i) ≤ q
    · exact mem_add.2 ⟨z, (mem_axes hℓ).2 ⟨hz.1, hq⟩, 0, hzero, add_zero _⟩
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (s := univ)
      (f := fun i => ceilDiv (ℓ i) (z i)) (by omega)
    set c := ceilDiv (ℓ i) (z i) with hc
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 hi
    have hup : z i ≤ (c : ℤ) * ℓ i := (ceilDiv_le_iff (hℓ i) (hz.1 i)).1 le_rfl
    have hlow : ((c - 1 : ℕ) : ℤ) * ℓ i < z i := by
      by_contra h
      have := (ceilDiv_le_iff (k := c - 1) (hℓ i) (hz.1 i)).2 (not_lt.1 h)
      omega
    set y : Fin s → ℤ := Pi.single i (z i - ((c - 1 : ℕ) : ℤ) * ℓ i) with hy
    have e : ((c : ℤ)) * ℓ i = ((c - 1 : ℕ) : ℤ) * ℓ i + ℓ i := by
      rw [Nat.cast_sub hc1]; ring
    have hpos : (0 : ℤ) ≤ ((c - 1 : ℕ) : ℤ) * ℓ i := by positivity
    have hyval : ∀ j, j ≠ i → y j = 0 := fun j hj => Pi.single_eq_of_ne hj _
    have hyi : y i = z i - ((c - 1 : ℕ) : ℤ) * ℓ i := Pi.single_eq_same _ _
    have hymem : y ∈ axes ℓ 1 := by
      refine (mem_axes hℓ).2 ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [hyi]; omega
        · rw [hyval j hj]
      · rw [sum_eq_single i (fun j _ hj => by rw [hyval j hj, ceilDiv_zero])
          (fun h => absurd (mem_univ i) h), ceilDiv_le_iff (hℓ i) (by rw [hyi]; omega), hyi]
        push_cast [Nat.cast_one]
        omega
    refine mem_add.2 ⟨z - y, (mem_axes hℓ).2 ⟨fun j => ?_, ?_⟩, y, hymem, sub_add_cancel _ _⟩
    · rw [Pi.sub_apply]
      by_cases hj : j = i
      · subst hj; rw [hyi]; omega
      · rw [hyval j hj, sub_zero]; exact hz.1 j
    · have h1 : ∀ j, j ≠ i → ceilDiv (ℓ j) ((z - y) j) = ceilDiv (ℓ j) (z j) := fun j hj => by
        rw [Pi.sub_apply, hyval j hj, sub_zero]
      have h2 : ceilDiv (ℓ i) ((z - y) i) ≤ c - 1 := by
        rw [Pi.sub_apply, hyi, sub_sub_cancel]
        exact (ceilDiv_le_iff (hℓ i) hpos).2 le_rfl
      have h3 := add_sum_erase univ (fun j => ceilDiv (ℓ j) (z j)) (mem_univ i)
      have h4 := add_sum_erase univ (fun j => ceilDiv (ℓ j) ((z - y) j)) (mem_univ i)
      rw [sum_congr rfl fun j hj => h1 j (ne_of_mem_erase hj)] at h4
      omega

lemma nsmul_axes (hℓ : ∀ i, 1 ≤ ℓ i) (q : ℕ) : q • axes ℓ 1 = axes ℓ q := by
  induction q with
  | zero =>
    ext x
    rw [zero_nsmul, mem_zero, mem_axes hℓ]
    constructor
    · rintro rfl
      exact ⟨fun _ => le_rfl, by simp [ceilDiv_zero]⟩
    · rintro ⟨h1, h2⟩
      funext i
      have h3 : ceilDiv (ℓ i) (x i) ≤ 0 :=
        (single_le_sum (f := fun j => ceilDiv (ℓ j) (x j)) (fun _ _ => Nat.zero_le _)
          (mem_univ i)).trans h2
      rw [ceilDiv_le_iff (hℓ i) (h1 i), Nat.cast_zero, zero_mul] at h3
      exact le_antisymm h3 (h1 i)
  | succ q ih => rw [succ_nsmul, ih, axes_add_one hℓ]

/-- The number of points of `qB₀`, by recursion on the list of lengths. -/
def cnt : List ℕ → ℕ → ℕ
  | [], _ => 1
  | a :: l, q => cnt l q + a * ∑ k ∈ range q, cnt l k

lemma sum_range_ceilDiv (a q : ℕ) (ha : 1 ≤ a) (g : ℕ → ℕ) :
    ∑ x ∈ range (q * a + 1), g (ceilDiv a (x : ℤ)) = g 0 + a * ∑ k ∈ range q, g (k + 1) := by
  induction q with
  | zero => simp [ceilDiv_zero]
  | succ q ih =>
    have e : (q + 1) * a + 1 = (q * a + 1) + a := by ring
    rw [e, sum_range_add, ih, sum_range_succ, mul_add, ← add_assoc]
    congr 1
    have : ∀ j ∈ range a, g (ceilDiv a ((q * a + 1 + j : ℕ) : ℤ)) = g (q + 1) := by
      intro j hj
      rw [mem_range] at hj
      congr 1
      have h1 : ceilDiv a ((q * a + 1 + j : ℕ) : ℤ) ≤ q + 1 := by
        rw [ceilDiv_le_iff ha (Int.natCast_nonneg _), ← Nat.cast_mul, Nat.cast_le]
        have : (q + 1) * a = q * a + a := by ring
        omega
      have h2 : ¬ ceilDiv a ((q * a + 1 + j : ℕ) : ℤ) ≤ q := by
        rw [ceilDiv_le_iff ha (Int.natCast_nonneg _), ← Nat.cast_mul, Nat.cast_le]
        omega
      omega
    rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul]

lemma card_axes : ∀ (s : ℕ) (ℓ : Fin s → ℕ), (∀ i, 1 ≤ ℓ i) → ∀ q,
    (axes ℓ q).card = cnt (List.ofFn ℓ) q := by
  intro s
  induction s with
  | zero =>
    intro ℓ hℓ q
    rw [List.ofFn_zero, cnt, card_eq_one]
    refine ⟨0, eq_singleton_iff_unique_mem.2 ⟨(mem_axes hℓ).2 ⟨fun i => i.elim0, by simp⟩,
      fun x _ => funext fun i => i.elim0⟩⟩
  | succ s ih =>
    intro ℓ hℓ q
    set a := ℓ 0 with ha
    set ℓ' : Fin s → ℕ := Fin.tail ℓ with hℓ'
    have hℓ'1 : ∀ i, 1 ≤ ℓ' i := fun i => hℓ i.succ
    have hsplit : (axes ℓ q).card
        = ∑ x ∈ range (q * a + 1), (axes ℓ' (q - ceilDiv a (x : ℤ))).card := by
      rw [← card_sigma]
      symm
      refine card_bij (fun p _ => Fin.cons (p.1 : ℤ) p.2) (fun p hp => ?_) (fun p _ p' _ e => ?_)
        (fun x hx => ?_)
      · rw [mem_sigma, mem_range, mem_axes hℓ'1] at hp
        have hc : ceilDiv a (p.1 : ℤ) ≤ q := by
          rw [ceilDiv_le_iff (hℓ 0) (Int.natCast_nonneg _), ← ha, ← Nat.cast_mul, Nat.cast_le]
          omega
        rw [mem_axes hℓ]
        refine ⟨fun i => ?_, ?_⟩
        · induction i using Fin.cases with
          | zero => exact Int.natCast_nonneg _
          | succ i => exact hp.2.1 i
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have : ∑ i : Fin s, ceilDiv (ℓ i.succ) (p.2 i) ≤ q - ceilDiv a (p.1 : ℤ) := hp.2.2
          rw [← ha]
          omega
      · have h1 := Fin.cons_inj.1 e
        obtain ⟨x, y⟩ := p
        obtain ⟨x', y'⟩ := p'
        simp only at h1
        obtain ⟨h2, rfl⟩ := h1
        rw [Int.ofNat_inj] at h2
        rw [h2]
      · rw [mem_axes hℓ, Fin.sum_univ_succ, ← ha] at hx
        have h0 : ((x 0).toNat : ℤ) = x 0 := Int.toNat_of_nonneg (hx.1 0)
        have hxa := (ceilDiv_le_iff (k := q) (hℓ 0) (hx.1 0)).1 (by rw [← ha]; omega)
        rw [← ha, ← h0, ← Nat.cast_mul, Nat.cast_le] at hxa
        refine ⟨⟨(x 0).toNat, Fin.tail x⟩, mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_of_le hxa),
          (mem_axes hℓ'1).2 ⟨fun i => hx.1 i.succ, ?_⟩⟩, ?_⟩
        · change ∑ i : Fin s, ceilDiv (ℓ i.succ) (x i.succ) ≤ q - ceilDiv a ((x 0).toNat : ℤ)
          rw [h0]
          omega
        · change Fin.cons ((x 0).toNat : ℤ) (Fin.tail x) = x
          rw [h0, Fin.cons_self_tail]
    rw [hsplit, List.ofFn_succ, cnt]
    change _ = cnt (List.ofFn ℓ') q + a * ∑ k ∈ range q, cnt (List.ofFn ℓ') k
    rw [sum_congr rfl fun x _ => ih ℓ' hℓ'1 _,
      sum_range_ceilDiv a q (hℓ 0) (fun c => cnt (List.ofFn ℓ') (q - c)), Nat.sub_zero,
      ← sum_range_reflect (fun k => cnt (List.ofFn ℓ') k) q]
    congr 2
    exact sum_congr rfl fun k _ => by congr 1; omega

lemma cnt_one (l : List ℕ) : cnt l 1 = 1 + l.sum := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
    have : ∀ l : List ℕ, cnt l 0 = 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp [cnt, ih]
    simp [cnt, ih, this]
    ring

/-- `|qB₀|` when `n` axes all have length `L`. -/
def gsum (n q L : ℕ) : ℕ := ∑ j ∈ range (q + 1), n.choose j * q.choose j * L ^ j

lemma gsum_eq {n q L N : ℕ} (hN : q < N) :
    gsum n q L = ∑ j ∈ range N, n.choose j * q.choose j * L ^ j := by
  refine sum_subset (range_subset_range.2 hN) fun j _ hj => ?_
  rw [mem_range] at hj
  rw [Nat.choose_eq_zero_of_lt (show q < j by omega), mul_zero, zero_mul]

lemma sum_gsum (n q L : ℕ) :
    ∑ k ∈ range q, gsum n k L = ∑ j ∈ range (q + 1), n.choose j * q.choose (j + 1) * L ^ j := by
  have h1 : ∀ k ∈ range q, gsum n k L = ∑ j ∈ range (q + 1), n.choose j * k.choose j * L ^ j :=
    fun k hk => gsum_eq (by rw [mem_range] at hk; omega)
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hockey : ∀ n : ℕ, ∑ k ∈ range n, k.choose j = n.choose (j + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← sum_mul, ← mul_sum, hockey]

lemma cnt_replicate (n L q : ℕ) : cnt (List.replicate n L) q = gsum n q L := by
  induction n generalizing q with
  | zero =>
    rw [List.replicate_zero, cnt, gsum, sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (show 0 < j by omega), zero_mul, zero_mul]
    · simp
  | succ n ih =>
    rw [List.replicate_succ, cnt, ih, sum_congr rfl fun k _ => ih k, sum_gsum, gsum, gsum,
      sum_range_succ' (fun j => (n + 1).choose j * q.choose j * L ^ j),
      sum_range_succ' (fun j => n.choose j * q.choose j * L ^ j),
      sum_range_succ (fun j => n.choose j * q.choose (j + 1) * L ^ j),
      Nat.choose_succ_self, mul_zero, zero_mul, add_zero, mul_sum]
    simp only [Nat.choose_zero_right, pow_zero, mul_one]
    rw [add_right_comm, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ', pow_succ]
    ring

lemma cnt_cons_cons (a b : ℕ) (l : List ℕ) (q : ℕ) :
    cnt (a :: b :: l) q = cnt l q + (a + b) * (∑ k ∈ range q, cnt l k)
      + a * b * ∑ k ∈ range q, ∑ i ∈ range k, cnt l i := by
  simp only [cnt, sum_add_distrib, ← mul_sum]
  ring

/-! ### Adding further points -/

variable {p : ℕ}

/-- The set `B`: the axis segments together with the points `z k`. -/
def boxSet (ℓ : Fin s → ℕ) (z : Fin p → Fin s → ℤ) : Finset (Fin s → ℤ) :=
  axes ℓ 1 ∪ univ.image z

lemma union_nsmul {M : Type*} [AddCommMonoid M] [DecidableEq M] (A B : Finset M) (n : ℕ) :
    n • (A ∪ B) = (range (n + 1)).biUnion fun i => i • B + (n - i) • A := by
  refine Subset.antisymm ?_ (biUnion_subset.2 fun i hi => ?_)
  swap
  · rw [mem_range] at hi
    have h1 : B ⊆ A ∪ B := subset_union_right
    have h2 : A ⊆ A ∪ B := subset_union_left
    refine (add_subset_add (nsmul_subset_nsmul_left (n := i) h1)
      (nsmul_subset_nsmul_left (n := n - i) h2)).trans ?_
    rw [← add_nsmul, show i + (n - i) = n by omega]
  induction n with
  | zero =>
    intro x hx
    simpa using hx
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hx
    obtain ⟨i, hi, hu'⟩ := mem_biUnion.1 (ih hu)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hu'
    rw [mem_range] at hi
    rcases mem_union.1 hv with hv | hv
    · refine mem_biUnion.2 ⟨i, mem_range.2 (by omega), ?_⟩
      rw [show n + 1 - i = (n - i) + 1 by omega, succ_nsmul, add_assoc]
      exact add_mem_add ha (add_mem_add hb hv)
    · refine mem_biUnion.2 ⟨i + 1, mem_range.2 (by omega), ?_⟩
      rw [show n + 1 - (i + 1) = n - i by omega, succ_nsmul,
        show a + b + v = (a + v) + b by abel]
      exact add_mem_add (add_mem_add ha hv) hb

/-- The translate of `(r - |μ|)B₀` belonging to the multiset `μ` of added points. -/
def cell (ℓ : Fin s → ℕ) (z : Fin p → Fin s → ℤ) (r : ℕ) (μ : Multiset (Fin p)) :
    Finset (Fin s → ℤ) :=
  (μ.map z).sum +ᵥ axes ℓ (r - μ.card)

lemma mem_nsmul_boxSet (hℓ : ∀ i, 1 ≤ ℓ i) (z : Fin p → Fin s → ℤ) (r : ℕ) (x : Fin s → ℤ) :
    x ∈ r • boxSet ℓ z ↔ ∃ μ : Multiset (Fin p), μ.card ≤ r ∧ x ∈ cell ℓ z r μ := by
  have himg : ∀ (i : ℕ) (w : Fin s → ℤ), w ∈ i • univ.image z ↔
      ∃ μ : Multiset (Fin p), μ.card = i ∧ (μ.map z).sum = w := by
    intro i
    induction i with
    | zero =>
      intro w
      rw [zero_nsmul, mem_zero]
      constructor
      · rintro rfl
        exact ⟨0, rfl, by simp⟩
      · rintro ⟨μ, hμ, rfl⟩
        rw [Multiset.card_eq_zero.1 hμ]
        simp
    | succ i ih =>
      intro w
      rw [succ_nsmul]
      constructor
      · intro hw
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hw
        obtain ⟨μ, hμ, rfl⟩ := (ih u).1 hu
        obtain ⟨k, _, rfl⟩ := mem_image.1 hv
        exact ⟨k ::ₘ μ, by simp [hμ], by simp [add_comm]⟩
      · rintro ⟨μ, hμ, rfl⟩
        obtain ⟨k, hk⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < μ.card)
        obtain ⟨ν, rfl⟩ := Multiset.exists_cons_of_mem hk
        rw [Multiset.map_cons, Multiset.sum_cons, add_comm (z k)]
        refine add_mem_add ((ih _).2 ⟨ν, ?_, rfl⟩) (mem_image_of_mem _ (mem_univ _))
        simpa using hμ
  rw [boxSet, union_nsmul, mem_biUnion]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hx
    obtain ⟨μ, hμ, rfl⟩ := (himg i u).1 hu
    rw [mem_range] at hi
    refine ⟨μ, by omega, mem_vadd_finset.2 ⟨v, ?_, rfl⟩⟩
    rwa [nsmul_axes hℓ, ← hμ] at hv
  · rintro ⟨μ, hμ, hx⟩
    obtain ⟨v, hv, rfl⟩ := mem_vadd_finset.1 hx
    refine ⟨μ.card, mem_range.2 (by omega), add_mem_add ((himg _ _).2 ⟨μ, rfl, rfl⟩) ?_⟩
    rwa [nsmul_axes hℓ]

/-- A point of `qB₀` with `k` positive coordinates has `k ≤ q`; if `q = k` it lies in the
corresponding box. -/
lemma axes_block (hℓ : ∀ i, 1 ≤ ℓ i) {q k : ℕ} {x : Fin s → ℤ} (hx : x ∈ axes ℓ q)
    (β : Fin k → Fin s) (hβ : Function.Injective β) (hpos : ∀ j, 0 < x (β j)) :
    k ≤ q ∧ (q ≤ k → (∀ j, x (β j) ≤ ℓ (β j)) ∧ ∀ i, (∀ j, β j ≠ i) → x i = 0) := by
  rw [mem_axes hℓ] at hx
  set c := fun i => ceilDiv (ℓ i) (x i) with hc
  have h1 : ∀ j, 1 ≤ c (β j) := fun j => one_le_ceilDiv (hℓ _) (hpos j)
  have h2 : k ≤ ∑ j, c (β j) := by
    have := sum_le_sum (s := univ) fun j (_ : j ∈ (univ : Finset (Fin k))) => h1 j
    simpa using this
  have h3 : ∑ j, c (β j) = ∑ i ∈ univ.image β, c i := (sum_image fun a _ b _ e => hβ e).symm
  have h4 := sum_sdiff (f := c) (subset_univ (univ.image β))
  have h5 : ∑ i, c i ≤ q := hx.2
  refine ⟨by omega, fun hq => ⟨fun j => ?_, fun i hi => ?_⟩⟩
  · have h6 : c (β j) ≤ 1 := by
      by_contra h
      have : ∑ i : Fin k, 1 < ∑ i, c (β i) :=
        sum_lt_sum (fun i _ => h1 i) ⟨j, mem_univ _, by omega⟩
      simp at this
      omega
    have := (ceilDiv_le_iff (hℓ _) (hx.1 _)).1 h6
    simpa using this
  · have h6 : c i ≤ ∑ a ∈ univ \ univ.image β, c a := by
      refine single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩)
      obtain ⟨j, _, e⟩ := mem_image.1 h
      exact hi j e
    have h7 : c i ≤ 0 := by omega
    have := (ceilDiv_le_iff (hℓ i) (hx.1 i)).1 h7
    exact le_antisymm (by simpa using this) (hx.1 i)

lemma extend_mem_axes (hℓ : ∀ i, 1 ≤ ℓ i) {k : ℕ} {β : Fin k → Fin s}
    (hβ : Function.Injective β) {L : ℕ} (hL : ∀ j, ℓ (β j) = L) {w : Fin k → ℤ}
    (h0 : ∀ j, 0 ≤ w j) (h1 : ∀ j, w j ≤ L) : Function.extend β w 0 ∈ axes ℓ k := by
  have hout : ∀ i, (¬∃ j, β j = i) → Function.extend β w 0 i = 0 := fun i hi =>
    Function.extend_apply' _ _ _ hi
  have hin : ∀ j, Function.extend β w 0 (β j) = w j := fun j => hβ.extend_apply _ _ _
  refine (mem_axes hℓ).2 ⟨fun i => ?_, ?_⟩
  · by_cases hi : ∃ j, β j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hin]; exact h0 j
    · rw [hout i hi]
  · rw [← sum_subset (subset_univ (univ.image β)) (fun i _ hi => by
        rw [hout i (fun ⟨j, e⟩ => hi (mem_image.2 ⟨j, mem_univ _, e⟩)), ceilDiv_zero]),
      sum_image fun a _ b _ e => hβ e]
    have : ∀ j ∈ (univ : Finset (Fin k)), ceilDiv (ℓ (β j)) (Function.extend β w 0 (β j)) ≤ 1 := by
      intro j _
      rw [hin, ceilDiv_le_iff (hℓ _) (h0 j), hL]
      simpa using h1 j
    exact (sum_le_sum this).trans (by simp)

lemma card_extend_image {k : ℕ} {β : Fin k → Fin s} (hβ : Function.Injective β)
    (S : Fin k → Finset ℤ) :
    ((Fintype.piFinset S).image fun w => Function.extend β w (0 : Fin s → ℤ)).card
      = ∏ j, (S j).card := by
  rw [card_image_of_injective, Fintype.card_piFinset]
  intro a b e
  funext j
  have := congrFun e (β j)
  simp only at this
  rwa [hβ.extend_apply, hβ.extend_apply] at this

lemma pow_le_card_nsmul_axes (hℓ : ∀ i, 1 ≤ ℓ i) {k : ℕ} {β : Fin k → Fin s}
    (hβ : Function.Injective β) {L : ℕ} (hL : ∀ j, ℓ (β j) = L) :
    (L + 1) ^ k ≤ (axes ℓ k).card := by
  have := card_extend_image hβ fun _ => Icc (0 : ℤ) L
  have e : ∏ _j : Fin k, (Icc (0 : ℤ) L).card = (L + 1) ^ k := by
    rw [prod_const, Int.card_Icc, card_univ, Fintype.card_fin]
    congr 1
  rw [e] at this
  rw [← this]
  refine card_le_card fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
  rw [Fintype.mem_piFinset] at hw
  exact extend_mem_axes hℓ hβ hL (fun j => (mem_Icc.1 (hw j)).1) fun j => (mem_Icc.1 (hw j)).2

/-- The overlap (3): `|rB ∩ (v + rB)| = ∏ a`. -/
lemma card_inter_translate (hℓ : ∀ i, 1 ≤ ℓ i) {r : ℕ} {β : Fin r → Fin s}
    (hβ : Function.Injective β) {L : ℕ} (hL : ∀ j, ℓ (β j) = L) (z : Fin p → Fin s → ℤ)
    (hz0 : ∀ k i, 0 ≤ z k i) (hzβ : ∀ k j, z k (β j) = 0) (a : Fin r → ℕ)
    (ha : ∀ j, 1 ≤ a j ∧ a j ≤ L) :
    ∃ v : Fin s → ℤ, (∀ j, v (β j) = (L : ℤ) + 1 - a j) ∧
      (r • boxSet ℓ z ∩ (v +ᵥ r • boxSet ℓ z)).card = ∏ j, a j := by
  set v : Fin s → ℤ := Function.extend β (fun j => (L : ℤ) + 1 - a j) 0 with hv
  have hvβ : ∀ j, v (β j) = (L : ℤ) + 1 - a j := fun j => hβ.extend_apply _ _ _
  have hv0 : ∀ i, (¬∃ j, β j = i) → v i = 0 := fun i hi => Function.extend_apply' _ _ _ hi
  refine ⟨v, hvβ, ?_⟩
  have hsub : axes ℓ r ⊆ r • boxSet ℓ z := by
    rw [← nsmul_axes hℓ]
    exact nsmul_subset_nsmul_left subset_union_left
  have hsum0 : ∀ μ : Multiset (Fin p), ∀ i, 0 ≤ (μ.map z).sum i := by
    intro μ i
    induction μ using Multiset.induction with
    | empty => simp
    | cons k μ ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply]
      exact add_nonneg (hz0 k i) ih
  have hsumβ : ∀ μ : Multiset (Fin p), ∀ j, (μ.map z).sum (β j) = 0 := by
    intro μ j
    induction μ using Multiset.induction with
    | empty => simp
    | cons k μ ih => rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, hzβ, ih, add_zero]
  have hnonneg : ∀ y ∈ r • boxSet ℓ z, ∀ i, 0 ≤ y i := by
    intro y hy i
    obtain ⟨μ, _, hy⟩ := (mem_nsmul_boxSet hℓ z r y).1 hy
    obtain ⟨w, hw, rfl⟩ := mem_vadd_finset.1 hy
    exact add_nonneg (hsum0 μ i) (((mem_axes hℓ).1 hw).1 i)
  have e : r • boxSet ℓ z ∩ (v +ᵥ r • boxSet ℓ z)
      = (Fintype.piFinset fun j => Icc ((L : ℤ) + 1 - a j) L).image
          fun w => Function.extend β w 0 := by
    ext x
    rw [mem_inter]
    constructor
    · rintro ⟨hx1, hx2⟩
      obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hx2
      have hlow : ∀ j, (L : ℤ) + 1 - a j ≤ (v +ᵥ y) (β j) := by
        intro j
        rw [vadd_eq_add, Pi.add_apply, hvβ]
        have := hnonneg y hy (β j)
        omega
      have hpos : ∀ j, 0 < (v +ᵥ y) (β j) := fun j => by
        have := hlow j
        have := ha j
        omega
      obtain ⟨μ, hμ, hx⟩ := (mem_nsmul_boxSet hℓ z r _).1 hx1
      obtain ⟨w, hw, hwx⟩ := mem_vadd_finset.1 hx
      have hwx' : ∀ j, w (β j) = (v +ᵥ y) (β j) := fun j => by
        rw [← hwx, vadd_eq_add ((μ.map z).sum), Pi.add_apply, hsumβ, zero_add]
      have h1 := (axes_block hℓ hw β hβ fun j => (hwx' j).symm ▸ hpos j).1
      have hμ0 : μ = 0 := Multiset.card_eq_zero.1 (by omega)
      have hwx'' : w = v +ᵥ y := by simpa [hμ0] using hwx
      rw [hμ0, Multiset.card_zero, Nat.sub_zero, hwx''] at hw
      obtain ⟨hle, hout⟩ := (axes_block hℓ hw β hβ hpos).2 le_rfl
      refine mem_image.2 ⟨fun j => (v +ᵥ y) (β j), Fintype.mem_piFinset.2 fun j =>
        mem_Icc.2 ⟨hlow j, hL j ▸ hle j⟩, ?_⟩
      funext i
      by_cases hi : ∃ j, β j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hβ.extend_apply]
      · rw [Function.extend_apply' _ _ _ hi, hout i fun j e => hi ⟨j, e⟩, Pi.zero_apply]
    · intro hx
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
      rw [Fintype.mem_piFinset] at hw
      have hw' : ∀ j, (L : ℤ) + 1 - a j ≤ w j ∧ w j ≤ L := fun j => mem_Icc.1 (hw j)
      refine ⟨hsub (extend_mem_axes hℓ hβ hL (fun j => ?_) fun j => (hw' j).2),
        mem_vadd_finset.2 ⟨Function.extend β (fun j => w j - ((L : ℤ) + 1 - a j)) 0,
          hsub (extend_mem_axes hℓ hβ hL (fun j => ?_) fun j => ?_), ?_⟩⟩
      · have := hw' j; have := ha j; omega
      · have := hw' j; omega
      · have := hw' j; have := ha j; omega
      · funext i
        rw [vadd_eq_add, Pi.add_apply]
        by_cases hi : ∃ j, β j = i
        · obtain ⟨j, rfl⟩ := hi
          rw [hvβ, hβ.extend_apply, hβ.extend_apply]
          ring
        · rw [hv0 i hi, Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
          simp
  rw [e, card_extend_image hβ]
  refine prod_congr rfl fun j _ => ?_
  rw [Int.card_Icc]
  have := ha j
  omega

end Box

/-! ## The range `D ≥ m` -/

section Large

variable {r h : ℕ}

lemma prod_digit {n i L a : ℕ} (hi : i < n) :
    ∏ j : Fin n, (if (j : ℕ) < i then L else if (j : ℕ) = i then a else 1) = L ^ i * a := by
  rw [Fin.prod_univ_eq_prod_range fun j => if j < i then L else if j = i then a else 1]
  have h1 : ∏ j ∈ range n, (if j < i then L else if j = i then a else 1)
      = ∏ j ∈ range (i + 1), if j < i then L else if j = i then a else 1 := by
    symm
    refine prod_subset (range_subset_range.2 hi) fun j _ hj => ?_
    rw [mem_range] at hj
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h1, prod_range_succ, ite_eq_right (lt_irrefl i), ite_eq_left rfl,
    prod_congr rfl fun j hj => ite_eq_left (mem_range.1 hj), prod_const, card_range]

lemma pow_succ_le_add (b j : ℕ) : (b + 1) ^ j ≤ b ^ j + j * (b + 1) ^ (j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : b * (j * (b + 1) ^ (j - 1)) ≤ j * (b + 1) ^ j := by
      rcases j with _ | j
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        calc b * ((j + 1) * (b + 1) ^ j) = (j + 1) * ((b + 1) ^ j * b) := by ring
          _ ≤ (j + 1) * ((b + 1) ^ j * (b + 1)) := by gcongr; omega
    have h2 := Nat.mul_le_mul_left b ih
    have h3 : b ^ j ≤ (b + 1) ^ j := Nat.pow_le_pow_left (by omega) j
    have e1 : (b + 1) ^ (j + 1) = b * (b + 1) ^ j + (b + 1) ^ j := by ring
    have e2 : b * (b ^ j + j * (b + 1) ^ (j - 1)) = b ^ (j + 1) + b * (j * (b + 1) ^ (j - 1)) := by
      ring
    have e3 : (j + 1) * (b + 1) ^ j = j * (b + 1) ^ j + (b + 1) ^ j := by ring
    rw [Nat.add_sub_cancel]
    omega

/-- `|C + rB₀| ≤ k^h + (points outside the cube)` for `C ⊆ [0,k)^h`. -/
lemma card_outside_le {k L : ℕ} (hL : 1 ≤ L) (C : Finset (Fin h → ℤ))
    (hC : ∀ c ∈ C, ∀ i, 0 ≤ c i ∧ c i < k) :
    (C + axes (fun _ : Fin h => L) r).card
      ≤ k ^ h + ∑ J ∈ (univ.powerset : Finset (Finset (Fin h))).filter
          (fun J => 1 ≤ J.card ∧ J.card ≤ r), (r * L) ^ J.card * k ^ (h - J.card) := by
  classical
  set Js := (univ.powerset : Finset (Finset (Fin h))).filter
    (fun J => 1 ≤ J.card ∧ J.card ≤ r) with hJs
  set inner : Finset (Fin h → ℤ) := Fintype.piFinset fun _ => Ico (0 : ℤ) k with hinner
  set box : Finset (Fin h) → Finset (Fin h → ℤ) := fun J => Fintype.piFinset fun i =>
    if i ∈ J then Ico (k : ℤ) (k + r * L) else Ico (0 : ℤ) k with hbox
  have hsub : C + axes (fun _ : Fin h => L) r ⊆ inner ∪ Js.biUnion box := by
    intro x hx
    obtain ⟨c, hc, y, hy, rfl⟩ := mem_add.1 hx
    rw [mem_axes (fun _ => hL)] at hy
    set J := univ.filter fun i => (k : ℤ) ≤ (c + y) i with hJ
    have hxc : ∀ i, 0 ≤ (c + y) i := fun i => add_nonneg (hC c hc i).1 (hy.1 i)
    rcases J.eq_empty_or_nonempty with h0 | h0
    · refine mem_union_left _ (Fintype.mem_piFinset.2 fun i => mem_Ico.2 ⟨hxc i, ?_⟩)
      by_contra h
      have : i ∈ J := mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩
      rw [h0] at this
      exact notMem_empty _ this
    have hJr : J.card ≤ r := by
      have h1 : ∀ i ∈ J, 1 ≤ ceilDiv L (y i) := by
        intro i hi
        have h2 := (mem_filter.1 hi).2
        have h3 := hC c hc i
        rw [Pi.add_apply] at h2
        exact one_le_ceilDiv hL (by omega)
      have := sum_le_sum h1
      rw [sum_const, smul_eq_mul, mul_one] at this
      exact this.trans ((sum_le_sum_of_subset (subset_univ J)).trans hy.2)
    refine mem_union_right _ (mem_biUnion.2 ⟨J, mem_filter.2
      ⟨mem_powerset.2 (subset_univ _), h0.card_pos, hJr⟩, Fintype.mem_piFinset.2 fun i => ?_⟩)
    split_ifs with hi
    · have h2 := (mem_filter.1 hi).2
      have h3 := hC c hc i
      have h4 : y i ≤ (r : ℤ) * L := by
        refine (ceilDiv_le_iff hL (hy.1 i)).1 (le_trans ?_ hy.2)
        exact single_le_sum (f := fun j => ceilDiv L (y j)) (fun _ _ => Nat.zero_le _)
          (mem_univ i)
      refine mem_Ico.2 ⟨h2, ?_⟩
      rw [Pi.add_apply]
      omega
    · refine mem_Ico.2 ⟨hxc i, not_le.1 fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ?_
    (card_biUnion_le.trans (sum_le_sum fun J _ => ?_))))
  · rw [hinner, Fintype.card_piFinset]
    simp
  · rw [hbox, Fintype.card_piFinset]
    have : ∀ i : Fin h, (if i ∈ J then Ico (k : ℤ) (k + r * L) else Ico (0 : ℤ) k).card
        = if i ∈ J then r * L else k := by
      intro i
      split_ifs
      · rw [Int.card_Ico, add_sub_cancel_left, ← Nat.cast_mul, Int.toNat_natCast]
      · simp
    simp only [this]
    rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter,
      filter_notMem_eq_sdiff, card_univ_sdiff, Fintype.card_fin]

/-- The construction for `D ≥ m` with `m` large. -/
lemma large_construction (hr : 1 ≤ r) (hrh : r < h) :
    ∃ m0 C : ℕ, ∀ m D : ℕ, m0 ≤ m → m ≤ D →
      ∃ N ∈ excessValues ℤ r h m D,
        D ^ (h * h) * m ^ (r * (2 * h - r)) ≤ C * N ^ (h * r) * m ^ (h * h) := by
  set M := 5 * 2 ^ h * r ^ r with hM
  set P := (2 * h) ^ r + r with hP
  set K0 := M * (2 * h ^ r + 2) + 10 * P * (2 * h) ^ r + 5 * h with hK0
  refine ⟨K0 ^ h + 1, M ^ (r * ((h - r) * h)) * (8 * h ^ r) ^ (r * h), fun m D hm hmD => ?_⟩
  clear_value M P K0
  have hh0 : h ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hrr : 1 ≤ r ^ r := Nat.one_le_pow _ _ hr
  have h2h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hM5 : 5 ≤ M := by
    have : 5 * 1 * 1 ≤ 5 * 2 ^ h * r ^ r := by gcongr
    omega
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_left _ _) hm
  have hD1 : 1 ≤ D := hm1.trans hmD
  -- the side of the cube holding the long block
  obtain ⟨k', hk1, hk2⟩ := exists_root h (m - 1) hh0
  set k := k' + 1 with hk
  have hmk : m ≤ k ^ h := by omega
  have hkm : (k - 1) ^ h + 1 ≤ m := by rw [hk, Nat.add_sub_cancel]; omega
  have hkK : K0 ≤ k := by
    by_contra hc
    have : k ^ h ≤ K0 ^ h := Nat.pow_le_pow_left (by omega) h
    omega
  have hk5h : 5 * h ≤ k := by omega
  have h4k : 4 * k ^ h ≤ 5 * m := by
    have h1 := pow_succ_le_add k' h
    rw [← hk] at h1
    have h2 : 5 * (h * k ^ (h - 1)) ≤ k ^ h := by
      have e : k ^ h = k ^ (h - 1) * k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [e, ← mul_assoc, mul_comm (k ^ (h - 1))]
      exact Nat.mul_le_mul hk5h le_rfl
    rw [hk, Nat.add_sub_cancel] at hkm
    omega
  -- the common length of the axes
  obtain ⟨L, hL1, hL2⟩ := exists_root r (k ^ r * D / (m * M ^ r)) hr0
  have hMr : 0 < m * M ^ r := Nat.mul_pos hm1 (Nat.pow_pos (by omega))
  have hLlow : L ^ r * (m * M ^ r) ≤ k ^ r * D := (Nat.le_div_iff_mul_le hMr).1 hL1
  have hLup : k ^ r * D < (L + 1) ^ r * (m * M ^ r) := (Nat.div_lt_iff_lt_mul hMr).1 hL2
  have hLbig : 2 * h ^ r + 2 ≤ L := by
    by_contra hc
    have h1 : (L + 1) * M ≤ k := by
      have h2 : (L + 1) * M ≤ (2 * h ^ r + 2) * M := Nat.mul_le_mul (by omega) le_rfl
      have h3 : M * (2 * h ^ r + 2) ≤ K0 := by omega
      rw [mul_comm M] at h3
      omega
    have h4 : (L + 1) ^ r * (m * M ^ r) ≤ k ^ r * D :=
      calc (L + 1) ^ r * (m * M ^ r) = ((L + 1) * M) ^ r * m := by
            rw [mul_pow, mul_assoc, mul_comm (M ^ r)]
        _ ≤ k ^ r * D := Nat.mul_le_mul (Nat.pow_le_pow_left h1 r) hmD
    omega
  have hL : 1 ≤ L := by omega
  set ℓ : Fin h → ℕ := fun _ => L with hℓ
  have hℓ1 : ∀ i, 1 ≤ ℓ i := fun _ => hL
  set z : Fin 0 → Fin h → ℤ := fun i => i.elim0 with hz
  set B := boxSet ℓ z with hB
  have hBaxes : B = axes ℓ 1 := by rw [hB, boxSet, univ_eq_empty, image_empty, union_empty]
  have hrB : ∀ q, q • B = axes ℓ q := fun q => by rw [hBaxes, nsmul_axes hℓ1]
  have h0B : (0 : Fin h → ℤ) ∈ B := by
    rw [hBaxes]
    exact (mem_axes hℓ1).2 ⟨fun _ => le_rfl, by simp [ceilDiv_zero]⟩
  set S := (r • B).card with hS
  have hSlow : (L + 1) ^ r ≤ S := by
    rw [hS, hrB]
    exact pow_le_card_nsmul_axes hℓ1 (Fin.castLE_injective hrh.le) fun _ => rfl
  have hSup : S ≤ (h * (L + 1)) ^ r := by
    have h1 : B.card ≤ h * (L + 1) := by
      rw [hBaxes, card_axes h ℓ hℓ1, cnt_one, List.sum_ofFn]
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have : h * (L + 1) = h * L + h := by ring
      omega
    exact Finset.card_nsmul_le.trans (Nat.pow_le_pow_left h1 r)
  have hSL : S ≤ (2 * h) ^ r * L ^ r := by
    refine hSup.trans ?_
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ r
    have e1 : h * (L + 1) = h * L + h := by ring
    have e2 : 2 * h * L = h * L + h * L := by ring
    have : h ≤ h * L := Nat.le_mul_of_pos_right _ hL
    omega
  have hS1 : 1 ≤ S := le_trans (Nat.one_le_pow _ _ (by omega)) hSlow
  -- the long block
  have hcube : m ≤ (Fintype.piFinset fun _ : Fin h => Ico (0 : ℤ) k).card := by
    rw [Fintype.card_piFinset]
    simpa using hmk
  obtain ⟨Q, hQsub, hQ⟩ := exists_subset_card_eq hcube
  set e := Q.equivFin with he
  set Cj : ℕ → Finset (Fin h → ℤ) := fun j =>
    (univ.filter fun a : Fin Q.card => (a : ℕ) < j).image fun a => ((e.symm a : Q) : Fin h → ℤ)
    with hCj
  have einj : Function.Injective fun a : Fin Q.card => ((e.symm a : Q) : Fin h → ℤ) :=
    Subtype.val_injective.comp e.symm.injective
  have hCjsub : ∀ j, Cj j ⊆ Q := by
    intro j x hx
    obtain ⟨a, _, rfl⟩ := mem_image.1 hx
    exact (e.symm a).2
  have hCjcard : ∀ j ≤ m, (Cj j).card = j := by
    intro j hj
    rw [hCj]
    simp only
    rw [card_image_of_injective _ einj]
    have : (univ.filter fun a : Fin Q.card => (a : ℕ) < j)
        = (range j).attachFin fun x hx => by rw [mem_range] at hx; omega := by
      ext a
      simp [mem_attachFin]
    rw [this, card_attachFin, card_range]
  have hCjmono : ∀ i j, i ≤ j → Cj i ⊆ Cj j := by
    intro i j hij
    refine image_subset_image fun a ha => ?_
    rw [mem_filter] at ha ⊢
    exact ⟨ha.1, lt_of_lt_of_le ha.2 hij⟩
  have hCjstep : ∀ j, j + 1 ≤ m → (Cj (j + 1) + r • B).card ≤ (Cj j + r • B).card + S := by
    intro j hj
    have h1 : (Cj (j + 1) \ Cj j).card = 1 := by
      rw [card_sdiff_of_subset (hCjmono _ _ (by omega)), hCjcard _ hj, hCjcard _ (by omega)]
      omega
    obtain ⟨c, hc⟩ := card_eq_one.1 h1
    have h2 : Cj (j + 1) ⊆ Cj j ∪ {c} := by
      rw [← hc, union_sdiff_of_subset (hCjmono _ _ (by omega))]
    calc (Cj (j + 1) + r • B).card ≤ ((Cj j ∪ {c}) + r • B).card :=
          card_le_card (add_subset_add_right h2)
      _ ≤ (Cj j + r • B).card + ({c} + r • B).card := by rw [union_add]; exact card_union_le _ _
      _ = (Cj j + r • B).card + S := by rw [singleton_add, card_vadd_finset]
  -- (5): the long block alone does not use up `D`
  have hU0 : 2 * (Cj m + r • B).card ≤ 2 * m + D := by
    have hQbounds : ∀ c ∈ Cj m, ∀ i, 0 ≤ c i ∧ c i < k := by
      intro c hc i
      have := Fintype.mem_piFinset.1 (hQsub (hCjsub m hc)) i
      exact mem_Ico.1 this
    have h1 := card_outside_le (r := r) hL (Cj m) hQbounds
    rw [← hrB] at h1
    set Js := (univ.powerset : Finset (Finset (Fin h))).filter
      (fun J => 1 ≤ J.card ∧ J.card ≤ r) with hJs
    have hterm : ∀ J ∈ Js, (r * L) ^ J.card * k ^ (h - J.card) * (M * m) ≤ r ^ r * (k ^ h * D) := by
      intro J hJ
      obtain ⟨_, hj1, hjr⟩ := mem_filter.1 hJ
      set j := J.card with hj
      have key : L ^ j * (M * m) ≤ k ^ j * D := by
        have hMj : M ≤ M ^ j := Nat.le_self_pow (by omega) M
        have h2 : (L * M) ^ j * m ≤ k ^ j * D := by
          rcases le_total (L * M) k with h3 | h3
          · exact Nat.mul_le_mul (Nat.pow_le_pow_left h3 j) hmD
          · have h4 : (L * M) ^ j * m * k ^ (r - j) ≤ k ^ j * D * k ^ (r - j) := by
              calc (L * M) ^ j * m * k ^ (r - j)
                  ≤ (L * M) ^ j * m * (L * M) ^ (r - j) :=
                    Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h3 _)
                _ = L ^ r * (m * M ^ r) := by
                    have e : (L * M) ^ j * (L * M) ^ (r - j) = (L * M) ^ r := by
                      rw [← pow_add, Nat.add_sub_cancel' hjr]
                    rw [mul_right_comm, e, mul_pow]; ring
                _ ≤ k ^ r * D := hLlow
                _ = k ^ j * D * k ^ (r - j) := by
                    have e : k ^ j * k ^ (r - j) = k ^ r := by
                      rw [← pow_add, Nat.add_sub_cancel' hjr]
                    rw [mul_right_comm, e]
            exact Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by omega))
        calc L ^ j * (M * m) ≤ L ^ j * (M ^ j * m) :=
              Nat.mul_le_mul le_rfl (Nat.mul_le_mul hMj le_rfl)
          _ = (L * M) ^ j * m := by rw [mul_pow]; ring
          _ ≤ k ^ j * D := h2
      have e1 : (r * L) ^ j * k ^ (h - j) * (M * m) = r ^ j * (L ^ j * (M * m)) * k ^ (h - j) := by
        rw [mul_pow]; ring
      have e2 : k ^ j * k ^ (h - j) = k ^ h := by
        rw [← pow_add, Nat.add_sub_cancel' (hjr.trans hrh.le)]
      calc _ = r ^ j * (L ^ j * (M * m)) * k ^ (h - j) := e1
        _ ≤ r ^ r * (k ^ j * D) * k ^ (h - j) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hr hjr) key) le_rfl
        _ = r ^ r * (k ^ h * D) := by rw [← e2]; ring
    have hsum : (∑ J ∈ Js, (r * L) ^ J.card * k ^ (h - J.card)) * (M * m)
        ≤ 2 ^ h * (r ^ r * (k ^ h * D)) := by
      rw [sum_mul]
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, smul_eq_mul]
      refine Nat.mul_le_mul ?_ le_rfl
      exact (card_le_card (filter_subset _ _)).trans (by simp)
    have h4out : 4 * (∑ J ∈ Js, (r * L) ^ J.card * k ^ (h - J.card)) ≤ D := by
      set X := ∑ J ∈ Js, (r * L) ^ J.card * k ^ (h - J.card) with hX
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 5 * (2 ^ h * r ^ r) * m from
        Nat.mul_pos (by positivity) hm1)
      have e1 : 4 * X * (5 * (2 ^ h * r ^ r) * m) = 4 * (X * (M * m)) := by rw [hM]; ring
      have e2 : 4 * (2 ^ h * (r ^ r * (k ^ h * D))) = (2 ^ h * r ^ r) * D * (4 * k ^ h) := by ring
      have e3 : D * (5 * (2 ^ h * r ^ r) * m) = (2 ^ h * r ^ r) * D * (5 * m) := by ring
      rw [e1, e3]
      refine (Nat.mul_le_mul le_rfl hsum).trans ?_
      rw [e2]
      exact Nat.mul_le_mul le_rfl h4k
    have hk4 : 4 * k ^ h ≤ 4 * m + D := by omega
    omega
  -- choose the number of isolated starts
  have hUm : m + D ≤ (Cj (m - m) + r • B).card + m * S := by
    have h1 : 2 * D ≤ m * S := by
      have h2 : 2 * M ^ r ≤ k ^ r := by
        have h3 : 2 * M ≤ k := by
          have h4 : 2 * M ≤ M * (2 * h ^ r + 2) := by
            rw [mul_comm]; exact Nat.mul_le_mul le_rfl (by omega)
          omega
        calc 2 * M ^ r ≤ 2 ^ r * M ^ r :=
              Nat.mul_le_mul (Nat.le_self_pow hr0 2) le_rfl
          _ = (2 * M) ^ r := (mul_pow _ _ _).symm
          _ ≤ k ^ r := Nat.pow_le_pow_left h3 r
      have h3 : 2 * D * M ^ r ≤ m * S * M ^ r :=
        calc 2 * D * M ^ r = 2 * M ^ r * D := by ring
          _ ≤ k ^ r * D := Nat.mul_le_mul h2 le_rfl
          _ ≤ (L + 1) ^ r * (m * M ^ r) := hLup.le
          _ ≤ S * (m * M ^ r) := Nat.mul_le_mul hSlow le_rfl
          _ = m * S * M ^ r := by ring
      exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by omega))
    omega
  have hex : ∃ t, m + D ≤ (Cj (m - t) + r • B).card + t * S := ⟨m, hUm⟩
  set t := Nat.find hex with ht
  have htspec : m + D ≤ (Cj (m - t) + r • B).card + t * S := Nat.find_spec hex
  have htm : t ≤ m := Nat.find_le hUm
  have ht1 : 1 ≤ t := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [h0, Nat.sub_zero, zero_mul] at htspec
    omega
  have hFS : (Cj (m - t) + r • B).card + t * S < m + D + S := by
    have h1 := Nat.find_min hex (show t - 1 < t by omega)
    have h2 := card_le_card (add_subset_add_right (t := r • B)
      (hCjmono (m - t) (m - (t - 1)) (by omega)))
    have h3 := hCjstep (m - t) (by omega)
    rw [show m - (t - 1) = m - t + 1 by omega] at h1 h2
    have h4 : t * S = (t - 1) * S + S := by
      conv_lhs => rw [show t = t - 1 + 1 by omega]
      rw [add_mul, one_mul]
    omega
  set F := (Cj (m - t) + r • B).card + t * S - (m + D) with hF
  have hFlt : F < S := by omega
  have h2tS : D ≤ 2 * (t * S) := by
    have h1 := card_le_card (add_subset_add_right (t := r • B) (hCjmono (m - t) m (by omega)))
    omega
  -- write `F` as a sum of boundedly many products
  set q := F / L ^ r with hq
  have hLr : 0 < L ^ r := Nat.pow_pos (by omega)
  have hqle : q ≤ (2 * h) ^ r := by
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hLr).2 (lt_of_lt_of_le hFlt ?_))
    exact hSL.trans (Nat.mul_le_mul (by omega) le_rfl)
  set dig : Fin r → ℕ := fun i => F / L ^ (i : ℕ) % L with hdig
  set I := Fin q ⊕ {i : Fin r // dig i ≠ 0} with hI
  set a : I → Fin r → ℕ := Sum.elim (fun _ _ => L)
    (fun i j => if (j : ℕ) < (i.1 : ℕ) then L else if (j : ℕ) = (i.1 : ℕ) then dig i.1 else 1)
    with ha
  have hab : ∀ x j, 1 ≤ a x j ∧ a x j ≤ L := by
    intro x j
    cases x with
    | inl x => exact ⟨hL, le_rfl⟩
    | inr i =>
      have h1 : dig i.1 < L := Nat.mod_lt _ (by omega)
      have h2 := i.2
      simp only [ha, Sum.elim_inr]
      split_ifs <;> omega
  have haF : ∑ x, ∏ j, a x j = F := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ x : Fin q, ∏ j, a (Sum.inl x) j = q * L ^ r := by
      simp [ha]
    have h2 : ∑ i : {i : Fin r // dig i ≠ 0}, ∏ j, a (Sum.inr i) j = F % L ^ r := by
      have h3 : ∀ i : {i : Fin r // dig i ≠ 0},
          ∏ j, a (Sum.inr i) j = dig i.1 * L ^ (i.1 : ℕ) := by
        intro i
        simp only [ha, Sum.elim_inr]
        rw [prod_digit i.1.isLt, mul_comm]
      rw [sum_congr rfl fun i _ => h3 i, ← sum_subtype (univ.filter fun i => dig i ≠ 0)
          (fun i => by simp) (fun i : Fin r => dig i * L ^ (i : ℕ)),
        sum_filter_of_ne (p := fun i => dig i ≠ 0)
          (fun i _ hi h0 => hi (by rw [h0, zero_mul])),
        Fin.sum_univ_eq_sum_range (fun i => F / L ^ i % L * L ^ i), sum_digits]
    rw [h1, h2, mul_comm]
    exact Nat.div_add_mod F (L ^ r)
  have hIcard : Fintype.card I ≤ P := by
    change Fintype.card (Fin q ⊕ {i : Fin r // dig i ≠ 0}) ≤ P
    rw [Fintype.card_sum, Fintype.card_fin, hP]
    refine add_le_add hqle ?_
    exact (Fintype.card_subtype_le _).trans (by simp)
  -- there are enough isolated starts for the pairs
  have h2I : 4 * P ≤ t := by
    have h1 : 8 * P * S ≤ D := by
      have h2 : 8 * P * (2 * h) ^ r * k ^ r ≤ m * M ^ r := by
        have h3 : 10 * P * (2 * h) ^ r ≤ k := by omega
        have h4 : k ≤ k ^ (h - r) := Nat.le_self_pow (by omega) k
        have h5 : k ^ (h - r) * k ^ r = k ^ h := by rw [← pow_add, Nat.sub_add_cancel hrh.le]
        have h6 : 10 * (P * (2 * h) ^ r * k ^ r) ≤ 10 * m :=
          calc 10 * (P * (2 * h) ^ r * k ^ r) = 10 * P * (2 * h) ^ r * k ^ r := by ring
            _ ≤ k ^ (h - r) * k ^ r := Nat.mul_le_mul (h3.trans h4) le_rfl
            _ = k ^ h := h5
            _ ≤ 10 * m := by omega
        have h7 : 8 * P * (2 * h) ^ r * k ^ r = 8 * (P * (2 * h) ^ r * k ^ r) := by ring
        have h8 : m * 8 ≤ m * M ^ r :=
          Nat.mul_le_mul le_rfl ((show 8 ≤ M by
            have : 5 * 2 * 1 ≤ 5 * 2 ^ h * r ^ r := by
              gcongr
              exact Nat.le_self_pow hh0 2
            omega).trans (Nat.le_self_pow hr0 M))
        omega
      have h3 : 8 * P * S * k ^ r ≤ D * k ^ r :=
        calc 8 * P * S * k ^ r ≤ 8 * P * ((2 * h) ^ r * L ^ r) * k ^ r :=
              Nat.mul_le_mul (Nat.mul_le_mul le_rfl hSL) le_rfl
          _ = L ^ r * (8 * P * (2 * h) ^ r * k ^ r) := by ring
          _ ≤ L ^ r * (m * M ^ r) := Nat.mul_le_mul le_rfl h2
          _ ≤ k ^ r * D := hLlow
          _ = D * k ^ r := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right h3 (Nat.pow_pos (by omega))
    have h4 : 4 * P * (2 * S) ≤ t * (2 * S) := by
      have e1 : 4 * P * (2 * S) = 8 * P * S := by ring
      have e2 : t * (2 * S) = 2 * (t * S) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h4 (by omega)
  set n1 := Fintype.card I with hn1
  set rest := t - 2 * n1 with hrest
  have hβ : Function.Injective (Fin.castLE hrh.le) := Fin.castLE_injective hrh.le
  have hpair : ∀ x : I, ∃ v : Fin h → ℤ, v ≠ 0 ∧ (({0, v} : Finset (Fin h → ℤ)) + r • B).card
      + ∏ j, a x j = 2 * S := by
    intro x
    obtain ⟨v, hv1, hv2⟩ := card_inter_translate hℓ1 hβ (L := L) (fun _ => rfl) z
      (fun k => k.elim0) (fun k => k.elim0) (a x) (hab x)
    rw [← hB] at hv2
    refine ⟨v, fun h0 => ?_, ?_⟩
    · have h1 := hv1 ⟨0, hr⟩
      rw [h0, Pi.zero_apply] at h1
      have := (hab x ⟨0, hr⟩).2
      omega
    · rw [insert_eq, union_add, singleton_add, singleton_add, zero_vadd, ← hv2,
        card_union_add_card_inter, card_vadd_finset]
      omega
  choose v hv0 hvc using hpair
  set G : (Unit ⊕ I) ⊕ Fin rest → Finset (Fin h → ℤ) :=
    Sum.elim (Sum.elim (fun _ => Cj (m - t)) fun x => {0, v x}) fun _ => {0} with hG
  have hpt : ∀ u : ℕ, (({0} : Finset (Fin h → ℤ)) + u • B).card = (u • B).card := by
    intro u
    rw [singleton_add, card_vadd_finset]
  have hGsum : ∀ f : Finset (Fin h → ℤ) → ℕ, ∑ i, f (G i)
      = f (Cj (m - t)) + (∑ x, f {0, v x}) + rest * f {0} := by
    intro f
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [hG]
  obtain ⟨N, hN, hle⟩ := exists_of_layers (r := r) (h := h) hrh.le B ⟨0, h0B⟩ G m D (by
    rw [hGsum card, hCjcard _ (by omega), card_singleton,
      sum_congr rfl fun x _ => card_pair (hv0 x).symm, sum_const, card_univ, smul_eq_mul,
      ← hn1]
    omega) hm1 (by
    rw [hGsum fun X => (X + r • B).card, hpt, ← hS]
    have h1 : (∑ x, (({0, v x} : Finset (Fin h → ℤ)) + r • B).card) + F = n1 * (2 * S) := by
      rw [← haF, ← sum_add_distrib, sum_congr rfl fun x _ => hvc x, sum_const, card_univ,
        smul_eq_mul, ← hn1]
    have h2 : n1 * (2 * S) + rest * S = t * S := by
      have : t = 2 * n1 + rest := by omega
      rw [this]; ring
    omega)
  refine ⟨N, hN, ?_⟩
  have hhB : (L + 1) ^ h ≤ (h • B).card := by
    rw [hrB]
    exact pow_le_card_nsmul_axes hℓ1 Function.injective_id fun _ => rfl
  have h2S : 2 * S ≤ (L + 1) ^ h := by
    have h1 : (L + 1) ^ h = (L + 1) ^ (h - r) * (L + 1) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrh.le]
    have h2 : 2 * h ^ r ≤ (L + 1) ^ (h - r) :=
      le_trans (by omega : 2 * h ^ r ≤ L + 1) (Nat.le_self_pow (by omega) _)
    calc 2 * S ≤ 2 * (h * (L + 1)) ^ r := Nat.mul_le_mul le_rfl hSup
      _ = 2 * h ^ r * (L + 1) ^ r := by rw [mul_pow, mul_assoc]
      _ ≤ (L + 1) ^ h := h1 ▸ Nat.mul_le_mul h2 le_rfl
  have hN4 : t * (L + 1) ^ h ≤ 4 * N := by
    have h1 : rest * ((h • B).card - S) ≤ N := by
      refine le_trans ?_ hle
      rw [hGsum fun X => (X + h • B).card - (X + r • B).card, hpt, hpt, ← hS]
      exact Nat.le_add_left _ _
    have h3 : (L + 1) ^ h ≤ 2 * ((h • B).card - S) := by omega
    have h4 : t ≤ 2 * rest := by omega
    calc t * (L + 1) ^ h ≤ 2 * rest * (2 * ((h • B).card - S)) := Nat.mul_le_mul h4 h3
      _ = 4 * (rest * ((h • B).card - S)) := by ring
      _ ≤ 4 * N := Nat.mul_le_mul le_rfl h1
  have hDN : D * (L + 1) ^ (h - r) ≤ 8 * h ^ r * N := by
    have h1 : D ≤ 2 * t * (h * (L + 1)) ^ r := by
      refine h2tS.trans ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl hSup)
    have h2 : (L + 1) ^ r * (L + 1) ^ (h - r) = (L + 1) ^ h := by
      rw [← pow_add, Nat.add_sub_cancel' hrh.le]
    calc D * (L + 1) ^ (h - r) ≤ 2 * t * (h * (L + 1)) ^ r * (L + 1) ^ (h - r) :=
          Nat.mul_le_mul h1 le_rfl
      _ = 2 * h ^ r * (t * (L + 1) ^ h) := by rw [mul_pow, ← h2]; ring
      _ ≤ 2 * h ^ r * (4 * N) := Nat.mul_le_mul le_rfl hN4
      _ = 8 * h ^ r * N := by ring
  -- combine the estimates
  have hfin : D ^ (h * h) * m ^ (r * (h - r))
      ≤ (8 * h ^ r * N) ^ (r * h) * (m * M ^ r) ^ ((h - r) * h) := by
    have h1 : k ^ r * D ≤ (L + 1) ^ r * (m * M ^ r) := hLup.le
    have e1 : h * h = r * h + (h - r) * h := by rw [← add_mul, Nat.add_sub_cancel' hrh.le]
    have h2 : m ^ (r * (h - r)) ≤ (k ^ r) ^ ((h - r) * h) := by
      refine (Nat.pow_le_pow_left hmk _).trans_eq ?_
      rw [← pow_mul, ← pow_mul]
      congr 1; ring
    calc D ^ (h * h) * m ^ (r * (h - r))
        ≤ D ^ (r * h) * D ^ ((h - r) * h) * (k ^ r) ^ ((h - r) * h) := by
          rw [← pow_add, ← e1]; exact Nat.mul_le_mul le_rfl h2
      _ = D ^ (r * h) * (k ^ r * D) ^ ((h - r) * h) := by rw [mul_pow (k ^ r)]; ring
      _ ≤ D ^ (r * h) * ((L + 1) ^ r * (m * M ^ r)) ^ ((h - r) * h) :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h1 _)
      _ = (D * (L + 1) ^ (h - r)) ^ (r * h) * (m * M ^ r) ^ ((h - r) * h) := by
          have e2 : ((L + 1) ^ r) ^ ((h - r) * h) = ((L + 1) ^ (h - r)) ^ (r * h) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
          rw [mul_pow ((L + 1) ^ r), mul_pow D, e2]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hDN _) le_rfl
  have e1 : r * (2 * h - r) = r * (h - r) + r * h := by
    rw [← mul_add]; congr 1; omega
  have e2 : (h - r) * h + r * h = h * h := by rw [← add_mul, Nat.sub_add_cancel hrh.le]
  calc D ^ (h * h) * m ^ (r * (2 * h - r))
      = D ^ (h * h) * m ^ (r * (h - r)) * m ^ (r * h) := by rw [e1, pow_add, mul_assoc]
    _ ≤ (8 * h ^ r * N) ^ (r * h) * (m * M ^ r) ^ ((h - r) * h) * m ^ (r * h) :=
        Nat.mul_le_mul hfin le_rfl
    _ = M ^ (r * ((h - r) * h)) * (8 * h ^ r) ^ (r * h) * N ^ (h * r) * m ^ (h * h) := by
        rw [mul_pow (8 * h ^ r), mul_pow m, ← pow_mul M, mul_comm h r, ← e2, pow_add]
        ring

end Large

/-! ## Prescribing the size of an iterated sumset -/

section Prescribe

/-- What the constructions of §4 provide: `|rB| = T`, a large `hB`, and every small overlap
`F` of `rB` with one of its translates. -/
def Prescribed (r h m0 C T : ℕ) : Prop :=
  ∃ (s : ℕ) (B : Finset (Fin s → ℤ)), (0 : Fin s → ℤ) ∈ B ∧ (r • B).card = T ∧
    T ^ h ≤ C * (h • B).card ^ r ∧
    ∀ F, 1 ≤ F → F ≤ m0 → ∃ v : Fin s → ℤ, v ≠ 0 ∧ (r • B ∩ (v +ᵥ r • B)).card = F

/-- The case `r = 1`: `h` segments of nearly equal lengths. -/
lemma prescribe_one {h : ℕ} (hh : 1 < h) (m0 : ℕ) :
    ∃ T0 C : ℕ, ∀ T, T0 ≤ T → Prescribed 1 h m0 C T := by
  refine ⟨h * (m0 + 1) + 1, h ^ h, fun T hT => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  set q := (T - 1) / (n + 1) with hq
  set rem := (T - 1) % (n + 1) with hrem
  have hqr : (n + 1) * q + rem = T - 1 := Nat.div_add_mod _ _
  have hrlt : rem < n + 1 := Nat.mod_lt _ (by omega)
  have hqm : m0 + 1 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega), mul_comm]
    omega
  set ℓ : Fin (n + 1) → ℕ := Fin.cons (q + rem) fun _ => q with hℓ
  have hℓq : ∀ i, q ≤ ℓ i := by
    intro i
    induction i using Fin.cases with
    | zero => simp [hℓ]
    | succ i => simp [hℓ]
  have hℓ1 : ∀ i, 1 ≤ ℓ i := fun i => le_trans (by omega) (hℓq i)
  set z : Fin 0 → Fin (n + 1) → ℤ := fun i => i.elim0 with hz
  set B := boxSet ℓ z with hB
  have hBaxes : B = axes ℓ 1 := by rw [hB, boxSet, univ_eq_empty, image_empty, union_empty]
  have hrB : ∀ u, u • B = axes ℓ u := fun u => by rw [hBaxes, nsmul_axes hℓ1]
  have hcard : (1 • B).card = T := by
    rw [hrB, card_axes _ ℓ hℓ1, cnt_one, List.sum_ofFn, Fin.sum_univ_succ]
    simp only [hℓ, Fin.cons_zero, Fin.cons_succ, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
    have : (n + 1) * q = q + n * q := by ring
    omega
  refine ⟨n + 1, B, ?_, hcard, ?_, fun F hF hFm => ?_⟩
  · rw [hBaxes]
    exact (mem_axes hℓ1).2 ⟨fun _ => le_rfl, by simp [ceilDiv_zero]⟩
  · have h1 : (q + 1) ^ (n + 1) ≤ ((n + 1) • B).card := by
      rw [hrB]
      have h2 : (Fintype.piFinset fun _ : Fin (n + 1) => Icc (0 : ℤ) q) ⊆ axes ℓ (n + 1) := by
        intro x hx
        rw [Fintype.mem_piFinset] at hx
        refine (mem_axes hℓ1).2 ⟨fun i => (mem_Icc.1 (hx i)).1, ?_⟩
        have : ∀ i ∈ (univ : Finset (Fin (n + 1))), ceilDiv (ℓ i) (x i) ≤ 1 := by
          intro i _
          have hxi := mem_Icc.1 (hx i)
          rw [ceilDiv_le_iff (hℓ1 i) hxi.1, Nat.cast_one, one_mul]
          exact le_trans hxi.2 (by exact_mod_cast hℓq i)
        exact (sum_le_sum this).trans (by simp)
      refine le_trans (le_of_eq ?_) (card_le_card h2)
      rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_fin]
      congr 1
    have h3 : T ≤ (n + 1) * (q + 1) := by
      have : (n + 1) * (q + 1) = (n + 1) * q + (n + 1) := by ring
      omega
    rw [pow_one]
    calc T ^ (n + 1) ≤ ((n + 1) * (q + 1)) ^ (n + 1) := Nat.pow_le_pow_left h3 _
      _ = (n + 1) ^ (n + 1) * (q + 1) ^ (n + 1) := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul le_rfl h1
  · have hβ : Function.Injective fun _ : Fin 1 => (0 : Fin (n + 1)) := fun a b _ =>
      Subsingleton.elim a b
    obtain ⟨v, hv1, hv2⟩ := card_inter_translate hℓ1 hβ (L := q + rem) (fun _ => by simp [hℓ]) z
      (fun k => k.elim0) (fun k => k.elim0) (fun _ => F) (fun _ => ⟨hF, by omega⟩)
    rw [← hB] at hv2
    refine ⟨v, fun h0 => ?_, by simpa using hv2⟩
    have := hv1 0
    rw [h0, Pi.zero_apply] at this
    omega

/-- The case `r ≥ 2`: two segments of adjustable lengths and `r - 1` further points. -/
lemma prescribe_two {h p : ℕ} (hp : 1 ≤ p) (m0 : ℕ) :
    ∃ T0 C : ℕ, ∀ T, T0 ≤ T → Prescribed (p + 1) h m0 C T := by
  set r := p + 1 with hr
  set n := h + r * r with hn
  set I : Finset (Multiset (Fin p)) :=
    (range (r + 1)).biUnion fun i => (univ.sym i).image Sym.toMultiset with hI
  have memI : ∀ μ : Multiset (Fin p), μ ∈ I ↔ μ.card ≤ r := by
    intro μ
    rw [hI, mem_biUnion]
    constructor
    · rintro ⟨i, hi, hμ⟩
      obtain ⟨σ, _, rfl⟩ := mem_image.1 hμ
      rw [mem_range] at hi
      rw [Sym.card_coe]
      omega
    · intro hμ
      refine ⟨μ.card, mem_range.2 (by omega), mem_image.2 ⟨Sym.mk μ rfl, ?_, rfl⟩⟩
      exact mem_sym_iff.2 fun _ _ => mem_univ _
  have h0I : (0 : Multiset (Fin p)) ∈ I := (memI 0).2 (by simp)
  set c : ℕ → ℕ := fun j => ∑ μ ∈ I, (n + 2).choose j * (r - μ.card).choose j with hc
  set Cs := ∑ j ∈ range (r + 1), c j with hCs
  set P0 : ℕ → ℕ := fun L => ∑ j ∈ range (r + 1), c j * L ^ j with hP0
  set Q : ℕ → ℕ := fun L =>
    ∑ μ ∈ I, ∑ j ∈ range (r + 1), n.choose j * (r - μ.card).choose (j + 2) * L ^ j with hQ
  set CQ := ∑ j ∈ range (r + 1), ∑ μ ∈ I, n.choose j * (r - μ.card).choose (j + 2) with hCQ
  have hcr : 1 ≤ c r := by
    have h1 : (n + 2).choose r * (r - (0 : Multiset (Fin p)).card).choose r ≤ c r :=
      single_le_sum (f := fun μ : Multiset (Fin p) => (n + 2).choose r * (r - μ.card).choose r)
        (fun _ _ => Nat.zero_le _) h0I
    rw [Multiset.card_zero, Nat.sub_zero, Nat.choose_self, mul_one] at h1
    have hrr : r ≤ r * r := Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (Nat.choose_pos (by omega)) h1
  have hP0low : ∀ L, L ^ r ≤ P0 L := by
    intro L
    refine le_trans ?_ (single_le_sum (f := fun j => c j * L ^ j) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (Nat.lt_succ_self r)))
    exact Nat.le_mul_of_pos_left _ hcr
  have hP0up : ∀ L, 1 ≤ L → P0 L ≤ Cs * L ^ r := by
    intro L hL
    rw [hCs, sum_mul]
    refine sum_le_sum fun j hj => Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hL ?_)
    rw [mem_range] at hj
    omega
  have hP0diff : ∀ L, P0 (L + 1) ≤ P0 L + r * Cs * (L + 1) ^ (r - 1) := by
    intro L
    have e : r * Cs * (L + 1) ^ (r - 1)
        = ∑ j ∈ range (r + 1), c j * (r * (L + 1) ^ (r - 1)) := by
      rw [← sum_mul, ← hCs]; ring
    rw [e, hP0]
    simp only
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_add]
    refine Nat.mul_le_mul le_rfl ((pow_succ_le_add L j).trans (add_le_add le_rfl ?_))
    rw [mem_range] at hj
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hQlow : ∀ L, L ^ (r - 2) ≤ Q L := by
    intro L
    have h1 : ∑ j ∈ range (r + 1), n.choose j * (r - (0 : Multiset (Fin p)).card).choose (j + 2)
        * L ^ j ≤ Q L :=
      single_le_sum (f := fun μ : Multiset (Fin p) => ∑ j ∈ range (r + 1),
        n.choose j * (r - μ.card).choose (j + 2) * L ^ j) (fun _ _ => Nat.zero_le _) h0I
    refine le_trans ?_ h1
    refine le_trans ?_ (single_le_sum (f := fun j => n.choose j
      * (r - (0 : Multiset (Fin p)).card).choose (j + 2) * L ^ j) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (show r - 2 < r + 1 by omega)))
    rw [Multiset.card_zero, Nat.sub_zero, show r - 2 + 2 = r by omega, Nat.choose_self, mul_one]
    have hrr : r ≤ r * r := Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
  have hQup : ∀ L, 1 ≤ L → Q L ≤ CQ * L ^ (r - 2) := by
    intro L hL
    rw [hQ]
    simp only
    rw [sum_comm, hCQ, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun μ _ => ?_
    by_cases hj : j ≤ r - 2
    · exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hL hj)
    · rw [Nat.choose_eq_zero_of_lt (show r - μ.card < j + 2 by omega), mul_zero, zero_mul,
        zero_mul]
  have hCQ1 : 1 ≤ CQ := by
    have h1 := (hQlow 1).trans (hQup 1 le_rfl)
    simpa using h1
  set L0 := 9 * CQ * CQ * (r * Cs) + CQ + m0 + 2 with hL0
  refine ⟨P0 L0 + 1, Cs ^ h, fun T hT => ?_⟩
  have hex : ∃ L, T ≤ P0 L := by
    refine ⟨T, le_trans ?_ (hP0low T)⟩
    exact Nat.le_self_pow (by omega) T
  set L := Nat.find hex with hLdef
  have hLT : T ≤ P0 L := Nat.find_spec hex
  have hLL0 : L0 < L := by
    by_contra hcon
    have h1 : P0 L ≤ P0 L0 :=
      sum_le_sum fun j _ => Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) j)
    omega
  have hLpos : 1 ≤ L := by omega
  have hprev : P0 (L - 1) < T := by
    have := Nat.find_min hex (show L - 1 < L by omega)
    omega
  set E := P0 L - T with hE
  have hEle : E ≤ r * Cs * L ^ (r - 1) := by
    have h1 := hP0diff (L - 1)
    rw [Nat.sub_add_cancel hLpos] at h1
    omega
  set u := Nat.sqrt (E / Q L) with hu
  have hQpos : 0 < Q L := lt_of_lt_of_le (Nat.pow_pos hLpos) (hQlow L)
  have huQ : u * u * Q L ≤ E :=
    (Nat.le_div_iff_mul_le hQpos).1 (Nat.sqrt_le (E / Q L))
  have hEu : E < (u + 1) * (u + 1) * Q L :=
    (Nat.div_lt_iff_lt_mul hQpos).1 (Nat.lt_succ_sqrt (E / Q L))
  set F0 := E - u * u * Q L with hF0
  have huu : u * u ≤ r * Cs * L := by
    have h1 : u * u * L ^ (r - 2) ≤ r * Cs * L * L ^ (r - 2) := by
      calc u * u * L ^ (r - 2) ≤ u * u * Q L := Nat.mul_le_mul le_rfl (hQlow L)
        _ ≤ r * Cs * L ^ (r - 1) := huQ.trans hEle
        _ = r * Cs * L * L ^ (r - 2) := by
            rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hLpos)
  have h3u : (2 * u + 1) * CQ < L ∧ u < L := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0]
      constructor <;> omega
    have h1 : 3 * CQ * u < L := by
      refine Nat.mul_self_lt_mul_self_iff.1 ?_
      calc 3 * CQ * u * (3 * CQ * u) = 9 * CQ * CQ * (u * u) := by ring
        _ ≤ 9 * CQ * CQ * (r * Cs * L) := Nat.mul_le_mul le_rfl huu
        _ = 9 * CQ * CQ * (r * Cs) * L := by ring
        _ < L * L := Nat.mul_lt_mul_of_pos_right (by omega) hLpos
    have h2 : (2 * u + 1) * CQ ≤ 3 * CQ * u := by
      have : (2 * u + 1) * CQ ≤ (3 * u) * CQ := Nat.mul_le_mul (by omega) le_rfl
      have e : 3 * u * CQ = 3 * CQ * u := by ring
      omega
    have h3 : u ≤ 3 * CQ * u := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨h3u, huL⟩ := h3u
  have hF0lt : F0 < L ^ (r - 1) := by
    have h1 : F0 < (2 * u + 1) * Q L := by
      have e : (u + 1) * (u + 1) * Q L = u * u * Q L + (2 * u + 1) * Q L := by ring
      omega
    have h2 : (2 * u + 1) * Q L ≤ (2 * u + 1) * CQ * L ^ (r - 2) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul le_rfl (hQup L hLpos)
    have h3 : (2 * u + 1) * CQ * L ^ (r - 2) ≤ L * L ^ (r - 2) :=
      Nat.mul_le_mul h3u.le le_rfl
    have h4 : L ^ (r - 1) = L * L ^ (r - 2) := by
      rw [← pow_succ']; congr 1; omega
    omega
  -- the coordinates
  set blk : Fin r → Fin r → Fin (n + 2) := fun k l =>
    (Fin.natAdd h (finProdFinEquiv (k, l))).succ.succ with hblk
  have blk_inj : ∀ k l k' l', blk k l = blk k' l' → k = k' ∧ l = l' := by
    intro k l k' l' e
    have h1 := Fin.natAdd_injective _ _ (Fin.succ_injective _ (Fin.succ_injective _ e))
    exact Prod.ext_iff.1 (finProdFinEquiv.injective h1)
  set res : Fin h → Fin (n + 2) := fun i => (Fin.castAdd (r * r) i).succ.succ with hres
  have res_inj : Function.Injective res := fun a b e =>
    Fin.castAdd_injective _ _ (Fin.succ_injective _ (Fin.succ_injective _ e))
  set ℓ : Fin (n + 2) → ℕ := Fin.cons (L + u) (Fin.cons (L - u) fun _ => L) with hℓ
  have hℓ1 : ∀ i, 1 ≤ ℓ i := by
    intro i
    induction i using Fin.cases with
    | zero => simp only [hℓ, Fin.cons_zero]; omega
    | succ i =>
      induction i using Fin.cases with
      | zero => simp only [hℓ, Fin.cons_succ, Fin.cons_zero]; omega
      | succ i => simp only [hℓ, Fin.cons_succ]; omega
  have hℓblk : ∀ k l, ℓ (blk k l) = L := fun k l => by simp [hℓ, hblk]
  have hℓres : ∀ i, ℓ (res i) = L := fun i => by simp [hℓ, hres]
  have hβ : ∀ k, Function.Injective (blk k) := fun k a b e => (blk_inj _ _ _ _ e).2
  -- the further points
  set dig : Fin p → ℕ := fun k => F0 / L ^ (k : ℕ) % L with hdig
  set f : Fin p → Fin p → ℕ := fun k l =>
    if (l : ℕ) < (k : ℕ) then L else if (l : ℕ) = (k : ℕ) then dig k else 1 with hf
  set w : Fin p → Fin r → ℕ := fun k =>
    Fin.cons (if dig k = 0 then L + 1 else L)
      (fun l => if dig k = 0 then 1 else L + 1 - f k l) with hw
  have hdigL : ∀ k, dig k < L := fun k => Nat.mod_lt _ (by omega)
  have hfb : ∀ k l, dig k ≠ 0 → 1 ≤ f k l ∧ f k l ≤ L := by
    intro k l h0
    have := hdigL k
    simp only [hf]
    split_ifs <;> omega
  have hw1 : ∀ k l, 1 ≤ w k l := by
    intro k l
    induction l using Fin.cases with
    | zero =>
      simp only [hw, Fin.cons_zero]
      split_ifs <;> omega
    | succ l =>
      simp only [hw, Fin.cons_succ]
      split_ifs with h0
      · exact le_rfl
      · have := hfb k l h0; omega
  have hwL : ∀ k (l : Fin p), w k l.succ ≤ L := by
    intro k l
    simp only [hw, Fin.cons_succ]
    split_ifs with h0
    · omega
    · have := hfb k l h0; omega
  have hw0 : ∀ k, L ≤ w k 0 := by
    intro k
    simp only [hw, Fin.cons_zero]
    split_ifs <;> omega
  set z : Fin p → Fin (n + 2) → ℤ := fun k =>
    Function.extend (blk k.succ) (fun l => (w k l : ℤ)) 0 with hz
  have zin : ∀ k l, z k (blk k.succ l) = w k l := fun k l => (hβ _).extend_apply _ _ _
  have zout : ∀ k i, (∀ l, blk k.succ l ≠ i) → z k i = 0 := fun k i hi =>
    Function.extend_apply' _ _ _ fun ⟨l, e⟩ => hi l e
  have z0 : ∀ k i, 0 ≤ z k i := by
    intro k i
    by_cases hi : ∃ l, blk k.succ l = i
    · obtain ⟨l, rfl⟩ := hi
      rw [zin]; exact Int.natCast_nonneg _
    · rw [zout k i fun l e => hi ⟨l, e⟩]
  have zother : ∀ k k' l, k' ≠ k.succ → z k (blk k' l) = 0 := by
    intro k k' l hne
    exact zout _ _ fun l' e => hne (blk_inj _ _ _ _ e).1.symm
  have zres : ∀ k i, z k (res i) = 0 := by
    intro k i
    refine zout _ _ fun l e => ?_
    have h1 := Fin.succ_injective _ (Fin.succ_injective _ e)
    have h2 := congrArg Fin.val h1
    rw [Fin.val_natAdd, Fin.val_castAdd] at h2
    have := i.isLt
    omega
  set B := boxSet ℓ z with hB
  -- the sum of added points
  have sum0 : ∀ μ : Multiset (Fin p), ∀ i, 0 ≤ (μ.map z).sum i := by
    intro μ i
    induction μ using Multiset.induction with
    | empty => simp
    | cons k μ ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply]
      exact add_nonneg (z0 k i) ih
  have sum_blk : ∀ (μ : Multiset (Fin p)) (k : Fin p) (l : Fin r),
      (μ.map z).sum (blk k.succ l) = μ.count k * z k (blk k.succ l) := by
    intro μ k l
    induction μ using Multiset.induction with
    | empty => simp
    | cons k' μ ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons]
      by_cases hk : k = k'
      · subst hk
        rw [ite_eq_left rfl]
        push_cast
        ring
      · rw [ite_eq_right hk, zother k' k.succ l (fun e => hk (Fin.succ_injective _ e)), zero_add,
          add_zero]
  have sum_block0 : ∀ (μ : Multiset (Fin p)) l, (μ.map z).sum (blk 0 l) = 0 := by
    intro μ l
    induction μ using Multiset.induction with
    | empty => simp
    | cons k μ ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, add_zero,
        zother k 0 l (Fin.succ_ne_zero k).symm]
  -- which translates can meet
  have key : ∀ μ ν : Multiset (Fin p), μ.card ≤ r → ∀ k, ν.count k < μ.count k →
      ∀ x, x ∈ cell ℓ z r μ → x ∈ cell ℓ z r ν → ν = 0 ∧ μ = {k} := by
    intro μ ν hμ k hcount x hxμ hxν
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hxμ
    obtain ⟨y', hy', e⟩ := mem_vadd_finset.1 hxν
    have hy0 := (mem_axes hℓ1).1 hy
    have hpos : ∀ l, 0 < y' (blk k.succ l) := by
      intro l
      have h1 := congrFun e (blk k.succ l)
      simp only [vadd_eq_add, Pi.add_apply, sum_blk] at h1
      have h2 : (1 : ℤ) ≤ z k (blk k.succ l) := by rw [zin]; exact_mod_cast hw1 k l
      have h3 : (ν.count k : ℤ) + 1 ≤ μ.count k := by exact_mod_cast hcount
      have h4 := mul_le_mul_of_nonneg_right h3 (le_trans zero_le_one h2)
      rw [add_mul, one_mul] at h4
      have := hy0.1 (blk k.succ l)
      omega
    have h1 := (axes_block hℓ1 hy' _ (hβ k.succ) hpos).1
    have hν : ν = 0 := Multiset.card_eq_zero.1 (by omega)
    refine ⟨hν, ?_⟩
    have ex : y' = (μ.map z).sum + y := by
      simpa [hν, vadd_eq_add] using e
    rw [hν, Multiset.card_zero, Nat.sub_zero] at hy'
    have hbox := (axes_block hℓ1 hy' _ (hβ k.succ) hpos).2 le_rfl
    have hcnt1 : 1 ≤ μ.count k := by omega
    have hx0 := hbox.1 0
    rw [hℓblk, ex, Pi.add_apply, sum_blk, zin] at hx0
    have hc1 : μ.count k = 1 := by
      by_contra hcon
      have h2 : (2 : ℤ) * L ≤ (μ.count k : ℤ) * (w k 0 : ℤ) :=
        mul_le_mul (by exact_mod_cast (show 2 ≤ μ.count k by omega)) (by exact_mod_cast hw0 k)
          (by positivity) (by positivity)
      have := hy0.1 (blk k.succ 0)
      omega
    have hothers : ∀ k', k' ≠ k → μ.count k' = 0 := by
      intro k' hk'
      by_contra hcon
      have h2 := hbox.2 (blk k'.succ 0) fun l e' =>
        hk' (Fin.succ_injective _ (blk_inj _ _ _ _ e').1).symm
      rw [ex, Pi.add_apply, sum_blk, zin] at h2
      have h3 : (0 : ℤ) < (μ.count k' : ℤ) * (w k' 0 : ℤ) := by
        refine mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hcon) ?_
        exact_mod_cast hw1 k' 0
      have := hy0.1 (blk k'.succ 0)
      omega
    refine Multiset.ext.2 fun k' => ?_
    rw [Multiset.count_singleton]
    split_ifs with h2
    · rw [h2, hc1]
    · exact hothers k' h2
  have disj : ∀ μ ν : Multiset (Fin p), μ.card ≤ r → ν.card ≤ r → μ ≠ ν → μ ≠ 0 → ν ≠ 0 →
      Disjoint (cell ℓ z r μ) (cell ℓ z r ν) := by
    intro μ ν hμ hν hne hμ0 hν0
    refine disjoint_left.2 fun x hxμ hxν => ?_
    obtain ⟨k, hk⟩ : ∃ k, μ.count k ≠ ν.count k := by
      by_contra hcon
      exact hne (Multiset.ext.2 fun k => by_contra fun h => hcon ⟨k, h⟩)
    rcases lt_or_gt_of_ne hk with h1 | h1
    · exact hμ0 (key ν μ hν k h1 x hxν hxμ).1
    · exact hν0 (key μ ν hμ k h1 x hxμ hxν).1
  -- the size of one overlap
  have cell0 : cell ℓ z r 0 = axes ℓ r := by
    simp [cell]
  have overlap : ∀ k : Fin p, (cell ℓ z r 0 ∩ cell ℓ z r {k}).card = F0 / L ^ (k : ℕ) % L
      * L ^ (k : ℕ) := by
    intro k
    have c1 : cell ℓ z r {k} = z k +ᵥ axes ℓ p := by
      simp [cell, hr]
    rw [cell0, c1]
    change _ = dig k * L ^ (k : ℕ)
    have zblk : ∀ x : Fin (n + 2) → ℤ, x ∈ axes ℓ r ∩ (z k +ᵥ axes ℓ p) →
        (∀ l, (w k l : ℤ) ≤ x (blk k.succ l) ∧ x (blk k.succ l) ≤ L) ∧
          ∀ i, (∀ l, blk k.succ l ≠ i) → x i = 0 := by
      intro x hx
      rw [mem_inter] at hx
      obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hx.2
      have hlow : ∀ l, (w k l : ℤ) ≤ (z k +ᵥ y) (blk k.succ l) := by
        intro l
        rw [vadd_eq_add, Pi.add_apply, zin]
        have := ((mem_axes hℓ1).1 hy).1 (blk k.succ l)
        omega
      have hpos : ∀ l, 0 < (z k +ᵥ y) (blk k.succ l) := fun l =>
        lt_of_lt_of_le (by exact_mod_cast hw1 k l) (hlow l)
      have hbox := (axes_block hℓ1 hx.1 _ (hβ k.succ) hpos).2 le_rfl
      exact ⟨fun l => ⟨hlow l, by have := hbox.1 l; rwa [hℓblk] at this⟩, hbox.2⟩
    by_cases h0 : dig k = 0
    · rw [h0, zero_mul, card_eq_zero]
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h1 := (zblk x hx).1 0
      have h2 : w k 0 = L + 1 := by simp [hw, h0]
      rw [h2] at h1
      push_cast at h1
      omega
    have hwk0 : w k 0 = L := by simp [hw, h0]
    set β : Fin r → Fin (n + 2) := blk k.succ with hβdef
    set S : Fin r → Finset ℤ := fun l => Icc (w k l : ℤ) L with hS
    have e : axes ℓ r ∩ (z k +ᵥ axes ℓ p)
        = (Fintype.piFinset S).image fun g => Function.extend β g 0 := by
      ext x
      constructor
      · intro hx
        have h1 := zblk x hx
        refine mem_image.2 ⟨fun l => x (β l), Fintype.mem_piFinset.2 fun l =>
          mem_Icc.2 (h1.1 l), ?_⟩
        funext i
        by_cases hi : ∃ l, β l = i
        · obtain ⟨l, rfl⟩ := hi
          rw [(hβ k.succ).extend_apply]
        · rw [Function.extend_apply' _ _ _ hi, h1.2 i fun l e => hi ⟨l, e⟩, Pi.zero_apply]
      · intro hx
        obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
        rw [Fintype.mem_piFinset] at hg
        have hg' : ∀ l, (w k l : ℤ) ≤ g l ∧ g l ≤ L := fun l => mem_Icc.1 (hg l)
        have hg0 : g 0 = L := by
          have := hg' 0
          rw [hwk0] at this
          omega
        have hinj' : Function.Injective fun l : Fin p => β l.succ := fun a b e =>
          Fin.succ_injective _ (hβ k.succ e)
        set d : Fin p → ℤ := fun l => g l.succ - (w k l.succ : ℤ) with hd
        have hmem : Function.extend (fun l : Fin p => β l.succ) d 0 ∈ axes ℓ p := by
          refine extend_mem_axes hℓ1 hinj' (fun l => hℓblk _ _) (fun l => ?_) fun l => ?_
          · have := hg' l.succ; simp only [hd]; omega
          · have := hg' l.succ; simp only [hd]; omega
        refine mem_inter.2 ⟨extend_mem_axes hℓ1 (hβ k.succ) (fun l => hℓblk _ _)
          (fun l => le_trans (Int.natCast_nonneg _) (hg' l).1) fun l => (hg' l).2,
          mem_vadd_finset.2 ⟨_, hmem, ?_⟩⟩
        funext i
        rw [vadd_eq_add, Pi.add_apply]
        by_cases hi : ∃ l, β l = i
        · obtain ⟨l, rfl⟩ := hi
          rw [(hβ k.succ).extend_apply, hβdef, zin]
          induction l using Fin.cases with
          | zero =>
            rw [Function.extend_apply', Pi.zero_apply, add_zero, hwk0, hg0]
            rintro ⟨l, e⟩
            exact Fin.succ_ne_zero l (hβ k.succ e)
          | succ l =>
            rw [hinj'.extend_apply d 0 l]
            simp only [hd]
            ring
        · rw [Function.extend_apply' _ _ _ hi, zout k i fun l e => hi ⟨l, e⟩,
            Function.extend_apply' _ _ _ fun ⟨l, e⟩ => hi ⟨l.succ, e⟩]
          simp
    rw [e, card_extend_image (hβ k.succ), Fin.prod_univ_succ]
    have h1 : (S 0).card = 1 := by
      simp only [hS]
      rw [hwk0, Int.card_Icc]
      omega
    have h2 : ∀ l : Fin p, (S l.succ).card = f k l := by
      intro l
      have h3 : w k l.succ = L + 1 - f k l := by simp [hw, h0]
      simp only [hS]
      rw [h3, Int.card_Icc]
      have := hfb k l h0
      omega
    rw [h1, one_mul, prod_congr rfl fun l _ => h2 l]
    simp only [hf]
    rw [prod_digit k.isLt, mul_comm]
  -- the size of `rB`
  have hunion : r • B = I.biUnion (cell ℓ z r) := by
    ext x
    rw [hB, mem_nsmul_boxSet hℓ1, mem_biUnion]
    simp only [memI]
  have hcellcard : ∀ μ, (cell ℓ z r μ).card = cnt (List.ofFn ℓ) (r - μ.card) := by
    intro μ
    rw [cell, card_vadd_finset, card_axes _ ℓ hℓ1]
  have hsumcells : (∑ μ ∈ I, (cell ℓ z r μ).card) + u * u * Q L = P0 L := by
    have h1 : ∀ μ ∈ I, (cell ℓ z r μ).card
        + u * u * (∑ j ∈ range (r + 1), n.choose j * (r - μ.card).choose (j + 2) * L ^ j)
        = ∑ j ∈ range (r + 1), (n + 2).choose j * (r - μ.card).choose j * L ^ j := by
      intro μ _
      set q := r - μ.card with hq
      have hqr : q < r + 1 := by omega
      set f0 := cnt (List.replicate n L) with hf0
      have e1 : List.ofFn ℓ = (L + u) :: (L - u) :: List.replicate n L := by
        rw [hℓ, List.ofFn_succ, List.ofFn_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, List.ofFn_const]
      have e2 : (L + u) + (L - u) = L + L := by omega
      have e3 : (L + u) * (L - u) + u * u = L * L := by
        have h1 : u ≤ L := huL.le
        zify [h1]
        ring
      have e4 : ∑ k ∈ range q, ∑ i ∈ range k, f0 i
          = ∑ j ∈ range (r + 1), n.choose j * q.choose (j + 2) * L ^ j := by
        have h1 : ∀ k ∈ range q, ∑ i ∈ range k, f0 i
            = ∑ j ∈ range (r + 1), n.choose j * k.choose (j + 1) * L ^ j := by
          intro k hk
          rw [mem_range] at hk
          rw [hf0, sum_congr rfl fun i _ => cnt_replicate n L i, sum_gsum]
          refine sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_
          rw [mem_range] at hj
          rw [Nat.choose_eq_zero_of_lt (show k < j + 1 by omega), mul_zero, zero_mul]
        rw [sum_congr rfl h1, sum_comm]
        refine sum_congr rfl fun j _ => ?_
        have hockey : ∀ m : ℕ, ∑ k ∈ range m, k.choose (j + 1) = m.choose (j + 2) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ' m (j + 1), add_comm]
        rw [← sum_mul, ← mul_sum, hockey]
      have e5 : cnt (List.replicate (n + 2) L) q
          = ∑ j ∈ range (r + 1), (n + 2).choose j * q.choose j * L ^ j := by
        rw [cnt_replicate, gsum_eq hqr]
      have e6 : List.replicate (n + 2) L = L :: L :: List.replicate n L := rfl
      rw [hcellcard, e1, ← hq, ← e4, ← e5, e6, cnt_cons_cons, cnt_cons_cons, e2, ← hf0,
        ← e3, add_mul ((L + u) * (L - u)), add_assoc]
    have h2 := sum_congr rfl h1
    rw [sum_add_distrib, ← mul_sum] at h2
    rw [h2, sum_comm, hP0]
    exact sum_congr rfl fun j _ => by rw [hc]; simp only; rw [sum_mul]
  have hincl : (r • B).card + ∑ k : Fin p, F0 / L ^ (k : ℕ) % L * L ^ (k : ℕ)
      = ∑ μ ∈ I, (cell ℓ z r μ).card := by
    set W := (I.erase 0).biUnion (cell ℓ z r) with hW
    have h1 : r • B = cell ℓ z r 0 ∪ W := by
      rw [hunion, hW]
      conv_lhs => rw [← insert_erase h0I]
      rw [biUnion_insert]
    have hpd : (↑(I.erase 0) : Set (Multiset (Fin p))).PairwiseDisjoint (cell ℓ z r) := by
      intro μ hμ ν hν hne
      rw [mem_coe, mem_erase, memI] at hμ hν
      exact disj μ ν hμ.2 hν.2 hne hμ.1 hν.1
    have h2 : W.card = ∑ μ ∈ I.erase 0, (cell ℓ z r μ).card := card_biUnion hpd
    have h3 : cell ℓ z r 0 ∩ W
        = univ.biUnion fun k : Fin p => cell ℓ z r 0 ∩ cell ℓ z r {k} := by
      refine Subset.antisymm (fun x hx => ?_) (biUnion_subset.2 fun k _ => ?_)
      · rw [mem_inter] at hx
        obtain ⟨μ, hμ, hxμ⟩ := mem_biUnion.1 hx.2
        rw [mem_erase, memI] at hμ
        obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hμ.1
        have := key μ 0 hμ.2 k (by simpa using Multiset.count_pos.2 hk) x hxμ hx.1
        exact mem_biUnion.2 ⟨k, mem_univ _, mem_inter.2 ⟨hx.1, this.2 ▸ hxμ⟩⟩
      · refine inter_subset_inter_left ?_
        refine subset_biUnion_of_mem (cell ℓ z r) (mem_erase.2 ⟨Multiset.singleton_ne_zero _,
          (memI _).2 (by simp [hr])⟩)
    have h4 : (cell ℓ z r 0 ∩ W).card = ∑ k : Fin p, F0 / L ^ (k : ℕ) % L * L ^ (k : ℕ) := by
      rw [h3, card_biUnion]
      · exact sum_congr rfl fun k _ => overlap k
      · intro a _ b _ hab
        refine (disj {a} {b} (by simp [hr]) (by simp [hr])
          (fun e => hab (Multiset.singleton_inj.1 e)) (Multiset.singleton_ne_zero _)
          (Multiset.singleton_ne_zero _)).mono inter_subset_right inter_subset_right
    rw [h1, ← h4, card_union_add_card_inter, h2, add_sum_erase I (fun μ => (cell ℓ z r μ).card) h0I]
  have hdigsum : ∑ k : Fin p, F0 / L ^ (k : ℕ) % L * L ^ (k : ℕ) = F0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => F0 / L ^ k % L * L ^ k), sum_digits]
    exact Nat.mod_eq_of_lt (by rwa [show r - 1 = p by omega] at hF0lt)
  have hrB : (r • B).card = T := by omega
  refine ⟨n + 2, B, ?_, hrB, ?_, fun F hF hFm => ?_⟩
  · rw [hB, boxSet]
    exact mem_union_left _ ((mem_axes hℓ1).2 ⟨fun _ => le_rfl, by simp [ceilDiv_zero]⟩)
  · have h1 : (L + 1) ^ h ≤ (h • B).card := by
      refine (pow_le_card_nsmul_axes hℓ1 res_inj hℓres).trans (card_le_card ?_)
      rw [← nsmul_axes hℓ1, hB]
      exact nsmul_subset_nsmul_left subset_union_left
    have h2 : T ≤ Cs * L ^ r := hLT.trans (hP0up L hLpos)
    calc T ^ h ≤ (Cs * L ^ r) ^ h := Nat.pow_le_pow_left h2 h
      _ = Cs ^ h * (L ^ h) ^ r := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r]
      _ ≤ Cs ^ h * (h • B).card ^ r :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left
            ((Nat.pow_le_pow_left (Nat.le_succ L) h).trans h1) r)
  · set a : Fin r → ℕ := Fin.cons F fun _ => 1 with ha
    have hab : ∀ j, 1 ≤ a j ∧ a j ≤ L := by
      intro j
      induction j using Fin.cases with
      | zero => simp only [ha, Fin.cons_zero]; omega
      | succ j => simp only [ha, Fin.cons_succ]; omega
    obtain ⟨v, hv1, hv2⟩ := card_inter_translate hℓ1 (hβ 0) (L := L) (hℓblk 0) z z0
      (fun k l => zother k 0 l (Fin.succ_ne_zero k).symm) a hab
    rw [← hB] at hv2
    refine ⟨v, fun h0 => ?_, ?_⟩
    · have h1 := hv1 0
      rw [h0, Pi.zero_apply] at h1
      have := (hab 0).2
      omega
    · rw [hv2, Fin.prod_univ_succ]
      simp [ha]

lemma prescribe {r h : ℕ} (hr : 1 ≤ r) (hrh : r < h) (m0 : ℕ) :
    ∃ T0 C : ℕ, ∀ T, T0 ≤ T → Prescribed r h m0 C T := by
  rcases eq_or_lt_of_le hr with h1 | h1
  · rw [← h1]
    exact prescribe_one (by omega) m0
  · obtain ⟨p, rfl⟩ : ∃ p, r = p + 1 := ⟨r - 1, by omega⟩
    exact prescribe_two (by omega) m0

/-- **Statement (6)**: for all large `T` there is a set `B` of integers with `|rB| = T` and
`|hB| ≫ T^{h/r}`. -/
theorem exists_card_nsmul_eq {r h : ℕ} (hr : 1 ≤ r) (hrh : r < h) :
    ∃ T0 C : ℕ, ∀ T, T0 ≤ T →
      ∃ B : Finset ℤ, (r • B).card = T ∧ T ^ h ≤ C * (h • B).card ^ r := by
  obtain ⟨T0, C, H⟩ := prescribe hr hrh 0
  refine ⟨T0, C, fun T hT => ?_⟩
  obtain ⟨s, B, _, hrB, hhB, _⟩ := H T hT
  obtain ⟨_, B', _, _, hq⟩ := exists_int_model ∅ B h
  exact ⟨B', by rw [(hq r hrh.le).2, hrB], by rwa [(hq h le_rfl).2]⟩

/-- The construction for `m` bounded and `D` large. -/
lemma small_construction {r h : ℕ} (hr : 1 ≤ r) (hrh : r < h) (m0 : ℕ) :
    ∃ D0 C : ℕ, ∀ m D : ℕ, 1 ≤ m → m < m0 → D0 ≤ D →
      ∃ N ∈ excessValues ℤ r h m D,
        D ^ (h * h) * m ^ (r * (2 * h - r)) ≤ C * N ^ (h * r) * m ^ (h * h) := by
  obtain ⟨T0, C, H⟩ := prescribe hr hrh m0
  refine ⟨m0 * (T0 + 4 ^ r * C + 1), m0 ^ (h * h) * (C ^ h * 2 ^ (h * r)) * m0 ^ (r * (2 * h - r)),
    fun m D hm1 hm0 hD => ?_⟩
  set T := (m + D + m - 1) / m with hT
  set F := m * T - (m + D) with hF
  have hdm := Nat.div_add_mod (m + D + m - 1) m
  have hmod := Nat.mod_lt (m + D + m - 1) (show m > 0 by omega)
  rw [← hT] at hdm
  have hge : m + D ≤ m * T := by omega
  have hFm : F < m := by omega
  have hTbig : T0 + 4 ^ r * C + 1 ≤ T := by
    by_contra hc
    have h1 : m * T ≤ m0 * (T0 + 4 ^ r * C + 1) := Nat.mul_le_mul hm0.le (by omega)
    omega
  have hTD : D ≤ m0 * T := le_trans (by omega : D ≤ m * T) (Nat.mul_le_mul hm0.le le_rfl)
  obtain ⟨s, B, h0B, hrB, hhB, hover⟩ := H T (by omega)
  -- the pair of starting points, present when a correction is needed
  set e := if F = 0 then 0 else 1 with he
  have h2e : 2 * e ≤ m := by
    simp only [he]
    split_ifs <;> omega
  have hpair : ∀ _ : Fin e, ∃ v : Fin s → ℤ, v ≠ 0 ∧
      (({0, v} : Finset (Fin s → ℤ)) + r • B).card + F = 2 * T := by
    intro x
    have hF0 : F ≠ 0 := by
      intro h0
      have := x.isLt
      simp only [he, h0, ite_true] at this
      omega
    obtain ⟨v, hv0, hv⟩ := hover F (by omega) (by omega)
    refine ⟨v, hv0, ?_⟩
    rw [insert_eq, union_add, singleton_add, singleton_add, zero_vadd, ← hv,
      card_union_add_card_inter, card_vadd_finset, hrB, two_mul]
  choose v hv0 hvc using hpair
  set rest := m - 2 * e with hrest
  set G : Fin e ⊕ Fin rest → Finset (Fin s → ℤ) :=
    Sum.elim (fun x => {0, v x}) fun _ => {0} with hG
  have hpt : ∀ u : ℕ, (({0} : Finset (Fin s → ℤ)) + u • B).card = (u • B).card := by
    intro u
    rw [singleton_add, card_vadd_finset]
  have heF : e * F = F := by
    simp only [he]
    split_ifs with h0
    · rw [h0]
    · rw [one_mul]
  have hBne : B.Nonempty := ⟨0, h0B⟩
  obtain ⟨N, hN, hle⟩ := exists_of_layers (r := r) (h := h) hrh.le B hBne G m D (by
    rw [Fintype.sum_sum_type]
    simp only [hG, Sum.elim_inl, Sum.elim_inr, card_singleton, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    rw [sum_congr rfl fun x _ => card_pair (hv0 x).symm, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega) hm1 (by
    rw [Fintype.sum_sum_type]
    simp only [hG, Sum.elim_inl, Sum.elim_inr, hpt, hrB, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
    have h1 : (∑ x, (({0, v x} : Finset (Fin s → ℤ)) + r • B).card) + F = e * (2 * T) := by
      have := sum_congr rfl fun x (_ : x ∈ (univ : Finset (Fin e))) => hvc x
      rwa [sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        smul_eq_mul, heF] at this
    have h2 : e * (2 * T) + rest * T = m * T := by
      have : m = 2 * e + rest := by omega
      rw [this]; ring
    omega)
  refine ⟨N, hN, ?_⟩
  set H1 := (h • B).card with hH1
  have h4T : 4 * T ≤ H1 := by
    have h1 : (4 * T) ^ r ≤ H1 ^ r := by
      have h2 : (4 * T) ^ r * C ≤ H1 ^ r * C := by
        have h3 : 4 ^ r * C ≤ T ^ (h - r) :=
          le_trans (by omega : 4 ^ r * C ≤ T) (Nat.le_self_pow (by omega) T)
        have h4 : T ^ (h - r) * T ^ r = T ^ h := by rw [← pow_add, Nat.sub_add_cancel hrh.le]
        calc (4 * T) ^ r * C = 4 ^ r * C * T ^ r := by rw [mul_pow]; ring
          _ ≤ T ^ (h - r) * T ^ r := Nat.mul_le_mul h3 le_rfl
          _ = T ^ h := h4
          _ ≤ C * H1 ^ r := hhB
          _ = H1 ^ r * C := mul_comm _ _
      refine Nat.le_of_mul_le_mul_right h2 (Nat.pos_of_ne_zero fun h0 => ?_)
      rw [h0, zero_mul] at hhB
      have : 0 < T ^ h := Nat.pow_pos (by omega)
      omega
    exact (Nat.pow_le_pow_iff_left (by omega)).1 h1
  have hH2N : H1 ≤ 2 * N := by
    obtain ⟨i⟩ : Nonempty (Fin e ⊕ Fin rest) := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · exact ⟨Sum.inr ⟨0, by omega⟩⟩
      · exact ⟨Sum.inl ⟨0, h0⟩⟩
    have h1 := (single_le_sum (f := fun i => (G i + h • B).card - (G i + r • B).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hle
    have h2 : H1 ≤ (G i + h • B).card := by
      have : (G i).Nonempty := by
        cases i with
        | inl x => exact ⟨0, mem_insert_self _ _⟩
        | inr x => exact ⟨0, mem_singleton_self _⟩
      exact card_le_card_add_left this
    have h3 : (G i + r • B).card ≤ 2 * T := by
      cases i with
      | inl x =>
        have := hvc x
        simp only [hG, Sum.elim_inl]
        omega
      | inr x =>
        simp only [hG, Sum.elim_inr, hpt, hrB]
        omega
    omega
  have h1 : D ^ (h * h) ≤ m0 ^ (h * h) * (C ^ h * 2 ^ (h * r)) * N ^ (h * r) := by
    calc D ^ (h * h) ≤ (m0 * T) ^ (h * h) := Nat.pow_le_pow_left hTD _
      _ = m0 ^ (h * h) * (T ^ h) ^ h := by rw [mul_pow, pow_mul T]
      _ ≤ m0 ^ (h * h) * (C * H1 ^ r) ^ h := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hhB _)
      _ ≤ m0 ^ (h * h) * (C * (2 * N) ^ r) ^ h :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left
            (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hH2N _)) _)
      _ = m0 ^ (h * h) * (C ^ h * 2 ^ (h * r)) * N ^ (h * r) := by
          rw [mul_pow C, ← pow_mul, mul_comm r h, mul_pow 2]; ring
  have h2 : m ^ (r * (2 * h - r)) ≤ m0 ^ (r * (2 * h - r)) := Nat.pow_le_pow_left hm0.le _
  have h3 := Nat.mul_le_mul h1 h2
  refine h3.trans (le_trans (le_of_eq (by ring)) (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (show 0 < m by omega))))

end Prescribe

/-! ## The theorems -/

section Main

variable {r h : ℕ}

/-- The values of the excess do not depend on the nontrivial torsion-free group. -/
theorem excessValues_eq_int (G : Type*) [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
    [Nontrivial G] (hrh : r ≤ h) (m D : ℕ) : excessValues G r h m D = excessValues ℤ r h m D := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro n ⟨A, B, hA, hB, hm, hr, hh⟩
    obtain ⟨A', B', hA', hB', hq⟩ := exists_int_model A B h
    exact ⟨A', B', card_pos.1 (hA' ▸ hA.card_pos), card_pos.1 (hB' ▸ hB.card_pos), by omega,
      by rw [(hq r hrh).1, hr], by rw [(hq h le_rfl).1, hh]⟩
  · rintro n ⟨A, B, hA, hB, hm, hr, hh⟩
    obtain ⟨g, hg⟩ := exists_ne (0 : G)
    set φ : ℤ →+ G := zmultiplesHom G g with hφ
    have inj : Function.Injective φ := by
      refine (injective_iff_map_eq_zero φ).2 fun k hk => ?_
      rw [hφ, zmultiplesHom_apply] at hk
      have : HasUniqueDiv G := ⟨fun n hn a b e =>
        eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) e⟩
      by_contra h0
      obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
      · rw [natCast_zsmul] at hk
        exact hg (nsmul_right_injective (M := G) (n := n) (by omega)
          (hk.trans (nsmul_zero _).symm))
      · rw [neg_zsmul, neg_eq_zero, natCast_zsmul] at hk
        exact hg (nsmul_right_injective (M := G) (n := n) (by omega)
          (hk.trans (nsmul_zero _).symm))
    have key : ∀ q : ℕ, (A.image φ + q • B.image φ).card = (A + q • B).card := by
      intro q
      rw [← image_nsmul φ, ← image_add, card_image_of_injective _ inj]
    exact ⟨A.image φ, B.image φ, hA.image _, hB.image _,
      by rw [card_image_of_injective _ inj, hm], by rw [key, hr], by rw [key, hh]⟩

/-- For `D = 0` the maximum is zero. -/
theorem excess_eq_zero (G : Type*) [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
    [Nontrivial G] (hr : 1 ≤ r) (hrh : r < h) {m : ℕ} (hm : 1 ≤ m) :
    excessValues G r h m 0 = {0} := by
  rw [excessValues_eq_int G hrh.le]
  refine Set.Subset.antisymm (fun n hn => ?_) (Set.singleton_subset_iff.2 ?_)
  · obtain ⟨A, B, hA, hB, hAm, hr0, hh0⟩ := hn
    have hB1 : B.card = 1 := by
      have h1 : ¬ 2 ≤ B.card := by
        intro h2
        have h3 := card_add_card_le hA (hB.nsmul (n := r))
        have := card_nsmul_ge h2 r
        omega
      have := hB.card_pos
      omega
    obtain ⟨b, rfl⟩ := card_eq_one.1 hB1
    rw [nsmul_singleton, add_comm A, singleton_add, card_vadd_finset] at hh0
    rw [Set.mem_singleton_iff]
    omega
  · have hcard : ∀ q : ℕ, (Ico (0 : ℤ) m + q • ({0} : Finset ℤ)).card = m := by
      intro q
      rw [nsmul_singleton, smul_zero, singleton_zero, add_zero, Int.card_Ico]
      omega
    exact ⟨Ico 0 m, {0}, card_pos.1 (by rw [Int.card_Ico]; omega), singleton_nonempty _,
      by rw [Int.card_Ico]; omega, by rw [hcard]; omega, by rw [hcard]; omega⟩

/-- There is no attainable pair with `0 < D < r`. -/
theorem not_attainable (G : Type*) [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
    [Nontrivial G] (hrh : r ≤ h) {m D : ℕ} (hD : 0 < D) (hDr : D < r) :
    excessValues G r h m D = ∅ := by
  rw [excessValues_eq_int G hrh]
  refine Set.eq_empty_of_forall_notMem fun N hN => ?_
  have := (excess_int_lower hrh hD hN).1
  omega

/-- Every pair with `r ≤ D ≤ m` is attainable. -/
theorem attainable_of_le (G : Type*) [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
    [Nontrivial G] (hr : 1 ≤ r) (hrh : r < h) {m D : ℕ} (hrD : r ≤ D) (hDm : D ≤ m) :
    (excessValues G r h m D).Nonempty := by
  rw [excessValues_eq_int G hrh.le]
  obtain ⟨N, hN, _⟩ := attain_small hr hrh.le hrD hDm
  exact ⟨N, hN⟩

/-- Apart from finitely many exceptions every `m ≥ 1`, `D ≥ r` is attainable. -/
theorem finite_not_attainable (G : Type*) [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
    [Nontrivial G] (hr : 1 ≤ r) (hrh : r < h) :
    {x : ℕ × ℕ | 1 ≤ x.1 ∧ r ≤ x.2 ∧ excessValues G r h x.1 x.2 = ∅}.Finite := by
  obtain ⟨m0, _, hlarge⟩ := large_construction hr hrh
  obtain ⟨D0, _, hsmall⟩ := small_construction hr hrh m0
  refine ((Set.finite_Iio m0).prod (Set.finite_Iio (max D0 m0))).subset ?_
  rintro ⟨m, D⟩ ⟨hm, hD, he⟩
  simp only at hm hD he
  rw [excessValues_eq_int G hrh.le] at he
  have hne : ∀ N, N ∉ excessValues ℤ r h m D := fun N hN => by
    rw [he] at hN
    exact hN
  have hmD : m < D := by
    by_contra hc
    obtain ⟨N, hN, _⟩ := attain_small hr hrh.le hD (not_lt.1 hc)
    exact hne N hN
  have hm0 : m < m0 := by
    by_contra hc
    obtain ⟨N, hN, _⟩ := hlarge m D (not_lt.1 hc) hmD.le
    exact hne N hN
  have hD0 : D < D0 := by
    by_contra hc
    obtain ⟨N, hN, _⟩ := hsmall m D hm hm0 (not_lt.1 hc)
    exact hne N hN
  exact ⟨hm0, lt_of_lt_of_le hD0 (le_max_left _ _)⟩

/-- Lower bound for every attainable pair with `D ≥ m`, in integer form. -/
lemma lower_high (hr : 1 ≤ r) (hrh : r < h) :
    ∃ C : ℕ, ∀ m D : ℕ, 1 ≤ m → 0 < D → m ≤ D → (excessValues ℤ r h m D).Nonempty →
      ∃ N ∈ excessValues ℤ r h m D,
        D ^ (h * h) * m ^ (r * (2 * h - r)) ≤ C * N ^ (h * r) * m ^ (h * h) := by
  obtain ⟨m0, C1, hlarge⟩ := large_construction hr hrh
  obtain ⟨D0, C2, hsmall⟩ := small_construction hr hrh m0
  refine ⟨C1 + C2 + D0 ^ (h * h) * m0 ^ (r * (2 * h - r)), fun m D hm hD hmD hne => ?_⟩
  have up : ∀ (N C : ℕ), C ≤ C1 + C2 + D0 ^ (h * h) * m0 ^ (r * (2 * h - r)) →
      D ^ (h * h) * m ^ (r * (2 * h - r)) ≤ C * N ^ (h * r) * m ^ (h * h) →
      D ^ (h * h) * m ^ (r * (2 * h - r))
        ≤ (C1 + C2 + D0 ^ (h * h) * m0 ^ (r * (2 * h - r))) * N ^ (h * r) * m ^ (h * h) :=
    fun N C hC h1 => h1.trans (Nat.mul_le_mul (Nat.mul_le_mul hC le_rfl) le_rfl)
  by_cases h1 : m0 ≤ m
  · obtain ⟨N, hN, hb⟩ := hlarge m D h1 hmD
    exact ⟨N, hN, up N C1 (by omega) hb⟩
  by_cases h2 : D0 ≤ D
  · obtain ⟨N, hN, hb⟩ := hsmall m D hm (by omega) h2
    exact ⟨N, hN, up N C2 (by omega) hb⟩
  obtain ⟨N, hN⟩ := hne
  have hN1 : 1 ≤ N := by
    have := (excess_int_lower hrh.le hD hN).2
    omega
  refine ⟨N, hN, up N (D0 ^ (h * h) * m0 ^ (r * (2 * h - r))) (by omega) ?_⟩
  have h3 : D ^ (h * h) * m ^ (r * (2 * h - r)) ≤ D0 ^ (h * h) * m0 ^ (r * (2 * h - r)) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  refine h3.trans ((Nat.le_mul_of_pos_right _
    (Nat.pow_pos (n := h * r) (show 0 < N by omega))).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < m by omega))))

/-- The order of magnitude in Theorem 2. -/
noncomputable def order (r h m D : ℕ) : ℝ :=
  if D ≤ m then (D : ℝ) ^ (2 - (r : ℝ) / h)
  else (m : ℝ) ^ (2 - (r : ℝ) / h) * ((D : ℝ) / m) ^ ((h : ℝ) / r)

lemma le_mul_of_pow_le {x y C : ℝ} {n : ℕ} (hn : n ≠ 0) (hy : 0 ≤ y) (hC : 1 ≤ C)
    (hxy : x ^ n ≤ C * y ^ n) : x ≤ C * y := by
  refine le_of_pow_le_pow_left₀ hn (mul_nonneg (by linarith) hy) (hxy.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC hn) (pow_nonneg hy _)

lemma order_lower (hr : 1 ≤ r) (hrh : r < h) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m D : ℕ, 1 ≤ m → 0 < D → (excessValues ℤ r h m D).Nonempty →
      ∃ N ∈ excessValues ℤ r h m D, order r h m D ≤ C * N := by
  obtain ⟨C1, hmid⟩ := lower_mid hr hrh
  obtain ⟨C2, hhigh⟩ := lower_high hr hrh
  refine ⟨(C1 : ℝ) + C2 + 1, by
    have h1 : (0 : ℝ) ≤ C1 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ C2 := Nat.cast_nonneg _
    linarith, fun m D hm hD hne => ?_⟩
  have hC : (1 : ℝ) ≤ (C1 : ℝ) + C2 + 1 := by
    have h1 : (0 : ℝ) ≤ C1 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ C2 := Nat.cast_nonneg _
    linarith
  have hh : (h : ℝ) ≠ 0 := by
    have : 0 < h := by omega
    positivity
  have hr' : (r : ℝ) ≠ 0 := by
    have : 0 < r := by omega
    positivity
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h2h : ((2 * h - r : ℕ) : ℝ) = 2 * h - r := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold order
  split_ifs with hDm
  · have hrD : r ≤ D := by
      obtain ⟨N, hN⟩ := hne
      exact (excess_int_lower hrh.le hD hN).1
    obtain ⟨N, hN, hb⟩ := hmid m D hrD hDm
    refine ⟨N, hN, le_mul_of_pow_le (n := h) (by omega) (Nat.cast_nonneg _) hC ?_⟩
    have e : ((D : ℝ) ^ (2 - (r : ℝ) / h)) ^ h = (D : ℝ) ^ (2 * h - r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le, ← Real.rpow_natCast (D : ℝ) (2 * h - r),
        h2h]
      congr 1
      field_simp
    rw [e]
    have hb' : (D : ℝ) ^ (2 * h - r) ≤ C1 * (N : ℝ) ^ h := by exact_mod_cast hb
    refine hb'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h2 : (0 : ℝ) ≤ C2 := Nat.cast_nonneg _
    linarith
  · obtain ⟨N, hN, hb⟩ := hhigh m D hm hD (by omega) hne
    refine ⟨N, hN, le_mul_of_pow_le (n := h * r) (Nat.mul_ne_zero (by omega) (by omega))
      (Nat.cast_nonneg _) hC ?_⟩
    have e : ((m : ℝ) ^ (2 - (r : ℝ) / h) * ((D : ℝ) / m) ^ ((h : ℝ) / r)) ^ (h * r)
        = (D : ℝ) ^ (h * h) * (m : ℝ) ^ (r * (2 * h - r)) / (m : ℝ) ^ (h * h) := by
      have e1 : ((m : ℝ) ^ (2 - (r : ℝ) / h)) ^ (h * r) = (m : ℝ) ^ (r * (2 * h - r)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le,
          ← Real.rpow_natCast (m : ℝ) (r * (2 * h - r))]
        congr 1
        rw [Nat.cast_mul, Nat.cast_mul, h2h]
        field_simp
      have e2 : (((D : ℝ) / m) ^ ((h : ℝ) / r)) ^ (h * r) = ((D : ℝ) / m) ^ (h * h) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((D : ℝ) / m) (h * h)]
        congr 1
        rw [Nat.cast_mul, Nat.cast_mul]
        field_simp
      rw [mul_pow, e1, e2, div_pow]
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have hb' : (D : ℝ) ^ (h * h) * (m : ℝ) ^ (r * (2 * h - r))
        ≤ C2 * (N : ℝ) ^ (h * r) * (m : ℝ) ^ (h * h) := by exact_mod_cast hb
    refine hb'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity))
    have h1 : (0 : ℝ) ≤ C1 := Nat.cast_nonneg _
    linarith

lemma order_upper (hr : 1 ≤ r) (hrh : r < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ m D : ℕ, 1 ≤ m → 0 < D →
      ∀ N ∈ excessValues ℤ r h m D, (N : ℝ) ≤ C * order r h m D := by
  obtain ⟨C0, hC0, H⟩ := excess_le_order hr hrh
  set p : ℝ := (h : ℝ) / r with hp
  set θ : ℝ := 1 - (r : ℝ) / h with hθ
  have hrpos : (0 : ℝ) < r := by
    have : 0 < r := by omega
    exact_mod_cast this
  have hhpos : (0 : ℝ) < h := by
    have : 0 < h := by omega
    exact_mod_cast this
  have hp1 : 1 ≤ p := by
    rw [hp, le_div_iff₀ hrpos, one_mul]
    exact_mod_cast hrh.le
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_one hhpos]
    exact_mod_cast hrh.le
  have hpθ : p * θ = p - 1 := by
    rw [hp, hθ]
    field_simp
  have h2θ : 2 - (r : ℝ) / h = 1 + θ := by rw [hθ]; ring
  set c : ℝ := 2 ^ ((p - 1) * θ) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos two_pos _
  refine ⟨C0 * c, mul_pos hC0 hcpos, fun m D hm hD N hN => ?_⟩
  obtain ⟨A, B, hA, hB, hAm, hAr, hAh⟩ := hN
  have h1 := H ℤ A B hA hB D (by rw [hAr, hAm])
  rw [hAr, hAh, hAm, Nat.cast_add, add_sub_cancel_left] at h1
  refine h1.trans ?_
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set K : ℝ := 1 + (D : ℝ) / m with hK
  have hKpos : 0 < K := by positivity
  have hKp : 0 < K ^ (p - 1) := Real.rpow_pos_of_pos hKpos _
  have key : ∀ t : ℝ, 0 < t → K ≤ 2 * t →
      ((D : ℝ) * K ^ (p - 1)) ^ θ ≤ c * ((D : ℝ) ^ θ * t ^ ((p - 1) * θ)) := by
    intro t ht hKt
    have h2 : K ^ (p - 1) ≤ (2 * t) ^ (p - 1) :=
      Real.rpow_le_rpow hKpos.le hKt (by linarith)
    have h3 := Real.rpow_le_rpow (mul_nonneg hDpos.le hKp.le)
      (mul_le_mul_of_nonneg_left h2 hDpos.le) hθ0
    refine h3.trans_eq ?_
    rw [Real.mul_rpow two_pos.le ht.le,
      Real.mul_rpow hDpos.le (mul_nonneg (Real.rpow_nonneg two_pos.le _)
        (Real.rpow_nonneg ht.le _)),
      Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul ht.le, ← hc]
    ring
  unfold order
  rw [← hp, h2θ]
  split_ifs with hDm
  · have hKt : K ≤ 2 * 1 := by
      have : (D : ℝ) / m ≤ 1 := (div_le_one hmpos).2 (by exact_mod_cast hDm)
      linarith
    have h2 := key 1 one_pos hKt
    rw [Real.one_rpow, mul_one] at h2
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0.le hDpos.le)).trans_eq ?_
    rw [Real.rpow_add hDpos, Real.rpow_one]
    ring
  · set ρ : ℝ := (D : ℝ) / m with hρ
    have hρpos : 0 < ρ := div_pos hDpos hmpos
    have hρ1 : 1 ≤ ρ := by
      rw [hρ, le_div_iff₀ hmpos, one_mul]
      exact_mod_cast (show m ≤ D by omega)
    have h2 := key ρ hρpos (by rw [hK]; linarith)
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0.le hDpos.le)).trans_eq ?_
    have e : (D : ℝ) = m * ρ := by rw [hρ]; field_simp
    have e2 : ρ ^ p = ρ * ρ ^ θ * ρ ^ ((p - 1) * θ) := by
      have h3 : p = 1 + θ + (p - 1) * θ := by linear_combination -hpθ
      conv_lhs => rw [h3]
      rw [Real.rpow_add hρpos, Real.rpow_add hρpos, Real.rpow_one]
    rw [e2, e, Real.mul_rpow hmpos.le hρpos.le, Real.rpow_add hmpos, Real.rpow_one]
    ring

/-- The values of the excess have a maximum. -/
lemma exists_isGreatest (hr : 1 ≤ r) (hrh : r < h) {m D : ℕ} (hm : 1 ≤ m) (hD : 0 < D)
    (hne : (excessValues ℤ r h m D).Nonempty) :
    ∃ M, IsGreatest (excessValues ℤ r h m D) M := by
  obtain ⟨C, _, H⟩ := order_upper hr hrh
  have hbdd : BddAbove (excessValues ℤ r h m D) := by
    refine ⟨⌈C * order r h m D⌉₊, fun N hN => ?_⟩
    have := (H m D hm hD N hN).trans (Nat.le_ceil _)
    exact_mod_cast this
  exact ⟨_, Nat.sSup_mem hne hbdd, fun N hN => le_csSup hbdd hN⟩

/-- **Theorem 2**: for every attainable pair with `D > 0` the maximum `M` of
`|A+hB| - |A+rB|` has order `D^{2-r/h}` when `D ≤ m` and `m^{2-r/h} (D/m)^{h/r}` when `D ≥ m`,
uniformly in `m`, `D` and in the torsion-free group. -/
theorem theorem2 (hr : 1 ≤ r) (hrh : r < h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (G : Type*) [AddCommGroup G] [DecidableEq G]
      [IsAddTorsionFree G] [Nontrivial G] (m D : ℕ), 1 ≤ m → 0 < D →
      (excessValues G r h m D).Nonempty →
      ∃ M, IsGreatest (excessValues G r h m D) M ∧
        c * order r h m D ≤ M ∧ (M : ℝ) ≤ C * order r h m D := by
  obtain ⟨C1, hC1, hlow⟩ := order_lower hr hrh
  obtain ⟨C2, hC2, hup⟩ := order_upper hr hrh
  have hC1' : 0 < C1 := lt_of_lt_of_le one_pos hC1
  refine ⟨C1⁻¹, C2, inv_pos.2 hC1', hC2, ?_⟩
  intro G _ _ _ _ m D hm hD hne
  rw [excessValues_eq_int G hrh.le] at hne ⊢
  obtain ⟨M, hM⟩ := exists_isGreatest hr hrh hm hD hne
  obtain ⟨N, hN, hNb⟩ := hlow m D hm hD hne
  refine ⟨M, hM, ?_, hup m D hm hD M hM.1⟩
  rw [inv_mul_le_iff₀ hC1']
  exact hNb.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hM.2 hN) hC1'.le)

lemma card_five (b : ℕ) (hb : 2 ≤ b) :
    ({0, 1, 2, ((b + 1 : ℕ) : ℤ), ((2 * (b + 1) : ℕ) : ℤ)} : Finset ℤ).card = 5 := by
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_insert_of_notMem, card_singleton]
  all_goals simp only [mem_insert, mem_singleton]; push_cast; try simp only [false_or, not_or]
  all_goals omega

/-- The explicit lower bound of Theorem 1. -/
lemma theorem1_lower {m D : ℕ} (hD : 1 ≤ D) (hDm : D ≤ m) :
    ∃ N ∈ excessValues ℤ 1 2 m D, (D : ℝ) ^ (3 / 2 : ℝ) / 24 ≤ N := by
  have hsq : ∀ N : ℕ, D ^ 3 ≤ 576 * N ^ 2 → (D : ℝ) ^ (3 / 2 : ℝ) / 24 ≤ N := by
    intro N h
    have h1 : (D : ℝ) ^ (3 / 2 : ℝ) ≤ 24 * N := by
      refine le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by omega) (by positivity) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
      norm_num
      exact_mod_cast h
    linarith
  by_cases h27 : D < 27
  · obtain ⟨N, hN, hle⟩ := attain_small (r := 1) (h := 2) le_rfl (by omega) hD hDm
    have h1 := hle (Nat.mod_one D)
    rw [Nat.div_one] at h1
    refine ⟨N, hN, hsq N ?_⟩
    have hDN : D ≤ N := by omega
    calc D ^ 3 = D * D ^ 2 := by ring
      _ ≤ 576 * N ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hDN 2)
  obtain ⟨k, hk1, hk2⟩ := exists_root 2 (D / 3) (by omega)
  have hk3 : 3 ≤ k := by
    by_contra hc
    have : (k + 1) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have h3k : 3 * k ^ 2 ≤ D := by
    have := (Nat.le_div_iff_mul_le (show 0 < 3 by omega)).1 hk1
    omega
  have hDup : D < 3 * (k + 1) ^ 2 := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < 3 by omega)).1 hk2
    omega
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  set B := thin 2 (b + 1) with hB
  set M := (b + 1) * b with hM
  have hMe : (b + 1) ^ (2 - 1) * (b + 1 - 1) = M := by
    rw [hM, show 2 - 1 = 1 by omega, pow_one, Nat.add_sub_cancel]
  have h0 : (0 : ℤ) ∈ B := by
    have := mem_thin (h := 2) (k := b + 1) (i := 0) (a := 0) (by omega) (by omega)
    simpa using this
  have hMB : (M : ℤ) ∈ B := by
    have := mem_thin (h := 2) (k := b + 1) (i := 1) (a := b) (by omega) (by omega)
    rwa [pow_one] at this
  have hbounds := thin_bounds (h := 2) (k := b + 1) (by omega)
  rw [hMe] at hbounds
  have hBcard : B.card ≤ 2 * b + 1 := by
    have hsub : B ⊆ (range (b + 1)).image (fun a : ℕ => (a : ℤ))
        ∪ (Ico 1 (b + 1)).image (fun a : ℕ => (((b + 1) * a : ℕ) : ℤ)) := by
      intro x hx
      obtain ⟨⟨i, a⟩, hp, rfl⟩ := mem_image.1 hx
      rw [mem_product, mem_range, mem_range] at hp
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        exact mem_union_left _ (mem_image.2 ⟨a, mem_range.2 hp.2, by simp⟩)
      have hi1 : i = 1 := by omega
      subst hi1
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        exact mem_union_left _ (mem_image.2 ⟨0, mem_range.2 (by omega), by simp⟩)
      exact mem_union_right _ (mem_image.2 ⟨a, mem_Ico.2 ⟨ha, hp.2⟩, by rw [pow_one]⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    refine le_trans (add_le_add card_image_le card_image_le) ?_
    rw [card_range, Nat.card_Ico]
    omega
  have hlow : b + 1 ≤ B.card := by
    have := pow_le_card_thin (h := 2) (k := b + 1) (q := 1) (by omega) (by omega)
    rwa [pow_one, one_nsmul] at this
  have h2B : (b + 1) ^ 2 ≤ (2 • B).card := pow_le_card_thin (by omega) le_rfl
  set s := B.card - 1 with hs
  have hsb : b ≤ s := by omega
  have hsb2 : s ≤ 2 * b := by omega
  have h3M : 3 * M ≤ D := by
    have : M ≤ (b + 1) ^ 2 := by rw [hM, sq]; exact Nat.mul_le_mul le_rfl (by omega)
    omega
  have hsM : s ≤ M := by
    have : 2 * b ≤ M := by rw [hM]; exact Nat.mul_le_mul (by omega) le_rfl
    omega
  set t := (D - M) / s with ht
  set g := (D - M) % s with hg
  have htg : s * t + g = D - M := Nat.div_add_mod _ _
  have hgs : g < s := Nat.mod_lt _ (by omega)
  have ht1 : 1 ≤ t := (Nat.one_le_div_iff (by omega)).2 (by omega)
  have h4t : 2 * t ≤ D := by
    have : 2 * t ≤ s * t := Nat.mul_le_mul (by omega) le_rfl
    omega
  have htM : t * 2 ≤ D - M := by
    have : 2 * t ≤ s * t := Nat.mul_le_mul (by omega) le_rfl
    omega
  have hb2 : 2 ≤ b := by omega
  have hs4 : 4 ≤ s := by
    have hsub : ({0, 1, 2, ((b + 1 : ℕ) : ℤ), ((2 * (b + 1) : ℕ) : ℤ)} : Finset ℤ) ⊆ B := by
      have mem0 : ∀ a ≤ b, (a : ℤ) ∈ B := by
        intro a ha
        have := mem_thin (h := 2) (k := b + 1) (i := 0) (a := a) (by omega) (by omega)
        simpa using this
      have mem1 : ∀ a ≤ b, ((a * (b + 1) : ℕ) : ℤ) ∈ B := by
        intro a ha
        have := mem_thin (h := 2) (k := b + 1) (i := 1) (a := a) (by omega) (by omega)
        rwa [pow_one, mul_comm] at this
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact_mod_cast mem0 1 (by omega)
      · exact_mod_cast mem0 2 hb2
      · simpa using mem1 1 (by omega)
      · exact mem1 2 hb2
    have h5 := card_five b hb2
    have := card_le_card hsub
    omega
  have h4tD : 4 * t ≤ D := by
    have : 4 * t ≤ s * t := Nat.mul_le_mul hs4 le_rfl
    omega
  have htm : t ≤ m := by omega
  obtain ⟨N, hN, hle⟩ := core_and_singletons (r := 1) (h := 2) (by omega) B M h0 hMB hbounds
    (by rw [one_mul, hM]; exact Nat.mul_le_mul (show 1 ≤ b + 1 by omega) (show 1 ≤ b by omega))
    (m - t) g t (by rw [one_mul]; omega) (by rw [one_mul]; omega)
  have hD' : M + g + t * s = D := by
    rw [mul_comm t]
    omega
  rw [Nat.sub_add_cancel htm, one_nsmul, ← hs, one_mul, hD'] at hN
  rw [one_nsmul] at hle
  refine ⟨N, hN, hsq N ?_⟩
  have h1 : t * (b * b) ≤ N := by
    refine le_trans (Nat.mul_le_mul le_rfl ?_) hle
    have : (b + 1) ^ 2 = b * b + 2 * b + 1 := by ring
    omega
  have h2 : D ≤ 6 * t * b := by
    have h3 : s ≤ s * t := Nat.le_mul_of_pos_right _ ht1
    have h4 : D - M < s * t + s := by omega
    have h5 : s * t + s ≤ 2 * (s * t) := by omega
    have h6 : s * t ≤ 2 * b * t := Nat.mul_le_mul hsb2 le_rfl
    have e : 2 * (2 * b * t) * 3 = 2 * (6 * t * b) := by ring
    omega
  have h3 : D * b ≤ 6 * N := by
    calc D * b ≤ 6 * t * b * b := Nat.mul_le_mul h2 le_rfl
      _ = 6 * (t * (b * b)) := by ring
      _ ≤ 6 * N := Nat.mul_le_mul le_rfl h1
  have h4 : D ≤ 16 * (b * b) := by
    have h5 : (b + 1 + 1) ^ 2 ≤ (2 * b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : (2 * b) ^ 2 = 4 * (b * b) := by ring
    omega
  calc D ^ 3 = D * D * D := by ring
    _ ≤ D * D * (16 * (b * b)) := Nat.mul_le_mul le_rfl h4
    _ = 16 * (D * b) ^ 2 := by ring
    _ ≤ 16 * (6 * N) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h3 2)
    _ = 576 * N ^ 2 := by ring

/-- **Theorem 1**: for `1 ≤ D ≤ m` the largest value `M` of `|A+2B| - |A+B|` over finite nonempty
`A, B` with `|A| = m` and `|A+B| = m + D` satisfies
`D^{3/2}/24 ≤ M ≤ D √((1 + 2D + D²/m)/2)`, in every nontrivial torsion-free abelian group. -/
theorem theorem1 (G : Type*) [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
    [Nontrivial G] (m D : ℕ) (hD : 1 ≤ D) (hDm : D ≤ m) :
    ∃ M, IsGreatest (excessValues G 1 2 m D) M ∧ (D : ℝ) ^ (3 / 2 : ℝ) / 24 ≤ M ∧
      (M : ℝ) ≤ D * Real.sqrt ((1 + 2 * D + (D : ℝ) ^ 2 / m) / 2) := by
  rw [excessValues_eq_int G (by omega : 1 ≤ 2)]
  obtain ⟨N, hN, hNb⟩ := theorem1_lower hD hDm
  obtain ⟨M, hM⟩ := exists_isGreatest (r := 1) (h := 2) le_rfl (by omega) (by omega : 1 ≤ m)
    (by omega : 0 < D) ⟨N, hN⟩
  refine ⟨M, hM, hNb.trans (by exact_mod_cast hM.2 hN), ?_⟩
  obtain ⟨A, B, hA, hB, hAm, hAr, hAh⟩ := hM.1
  rw [one_nsmul] at hAr
  have h1 := excess_two_le A B hA hB D (by rw [hAr, hAm])
  rwa [hAr, hAh, hAm, Nat.cast_add, add_sub_cancel_left] at h1

end Main

end RuzsaHigherSumsets

/-! ### The sharper constant of the written proof -/


namespace RuzsaHigherSumsets

open Finset
open scoped Pointwise

/-- The lower bound of Theorem 1 with the constant `1/(12√3)` of §3 of the written proof. -/
lemma theorem1_lower_sharp {m D : ℕ} (hD : 1 ≤ D) (hDm : D ≤ m) :
    ∃ N ∈ excessValues ℤ 1 2 m D, (D : ℝ) ^ (3 / 2 : ℝ) / (12 * Real.sqrt 3) ≤ N := by
  have hsq : ∀ N : ℕ, D ^ 3 ≤ 432 * N ^ 2 →
      (D : ℝ) ^ (3 / 2 : ℝ) / (12 * Real.sqrt 3) ≤ N := by
    intro N h
    have h1 : (D : ℝ) ^ (3 / 2 : ℝ) ≤ 12 * Real.sqrt 3 * N := by
      refine le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by omega) (by positivity) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
        mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        show (12 : ℝ) ^ 2 * 3 = 432 by norm_num]
      exact_mod_cast h
    rw [div_le_iff₀ (by positivity), mul_comm (N : ℝ)]
    exact h1
  by_cases h27 : D < 27
  · obtain ⟨N, hN, hle⟩ := attain_small (r := 1) (h := 2) le_rfl (by omega) hD hDm
    have h1 := hle (Nat.mod_one D)
    rw [Nat.div_one] at h1
    refine ⟨N, hN, hsq N ?_⟩
    have hDN : D ≤ N := by omega
    calc D ^ 3 = D * D ^ 2 := by ring
      _ ≤ 432 * N ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hDN 2)
  obtain ⟨k, hk1, hk2⟩ := exists_root 2 (D / 3) (by omega)
  have hk3 : 3 ≤ k := by
    by_contra hc
    have : (k + 1) ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have h3k : 3 * k ^ 2 ≤ D := by
    have := (Nat.le_div_iff_mul_le (show 0 < 3 by omega)).1 hk1
    omega
  have hDup : D < 3 * (k + 1) ^ 2 := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < 3 by omega)).1 hk2
    omega
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  set B := thin 2 (b + 1) with hB
  set M := (b + 1) * b with hM
  have hMe : (b + 1) ^ (2 - 1) * (b + 1 - 1) = M := by
    rw [hM, show 2 - 1 = 1 by omega, pow_one, Nat.add_sub_cancel]
  have h0 : (0 : ℤ) ∈ B := by
    have := mem_thin (h := 2) (k := b + 1) (i := 0) (a := 0) (by omega) (by omega)
    simpa using this
  have hMB : (M : ℤ) ∈ B := by
    have := mem_thin (h := 2) (k := b + 1) (i := 1) (a := b) (by omega) (by omega)
    rwa [pow_one] at this
  have hbounds := thin_bounds (h := 2) (k := b + 1) (by omega)
  rw [hMe] at hbounds
  have hBcard : B.card ≤ 2 * b + 1 := by
    have hsub : B ⊆ (range (b + 1)).image (fun a : ℕ => (a : ℤ))
        ∪ (Ico 1 (b + 1)).image (fun a : ℕ => (((b + 1) * a : ℕ) : ℤ)) := by
      intro x hx
      obtain ⟨⟨i, a⟩, hp, rfl⟩ := mem_image.1 hx
      rw [mem_product, mem_range, mem_range] at hp
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        exact mem_union_left _ (mem_image.2 ⟨a, mem_range.2 hp.2, by simp⟩)
      have hi1 : i = 1 := by omega
      subst hi1
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        exact mem_union_left _ (mem_image.2 ⟨0, mem_range.2 (by omega), by simp⟩)
      exact mem_union_right _ (mem_image.2 ⟨a, mem_Ico.2 ⟨ha, hp.2⟩, by rw [pow_one]⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    refine le_trans (add_le_add card_image_le card_image_le) ?_
    rw [card_range, Nat.card_Ico]
    omega
  have hlow : b + 1 ≤ B.card := by
    have := pow_le_card_thin (h := 2) (k := b + 1) (q := 1) (by omega) (by omega)
    rwa [pow_one, one_nsmul] at this
  have h2B : (b + 1) ^ 2 ≤ (2 • B).card := pow_le_card_thin (by omega) le_rfl
  set s := B.card - 1 with hs
  have hsb : b ≤ s := by omega
  have hsb2 : s ≤ 2 * b := by omega
  have h3M : 3 * M ≤ D := by
    have : M ≤ (b + 1) ^ 2 := by rw [hM, sq]; exact Nat.mul_le_mul le_rfl (by omega)
    omega
  have hsM : s ≤ M := by
    have : 2 * b ≤ M := by rw [hM]; exact Nat.mul_le_mul (by omega) le_rfl
    omega
  set t := (D - M) / s with ht
  set g := (D - M) % s with hg
  have htg : s * t + g = D - M := Nat.div_add_mod _ _
  have hgs : g < s := Nat.mod_lt _ (by omega)
  have ht1 : 1 ≤ t := (Nat.one_le_div_iff (by omega)).2 (by omega)
  have h4t : 2 * t ≤ D := by
    have : 2 * t ≤ s * t := Nat.mul_le_mul (by omega) le_rfl
    omega
  have htM : t * 2 ≤ D - M := by
    have : 2 * t ≤ s * t := Nat.mul_le_mul (by omega) le_rfl
    omega
  have hb2 : 2 ≤ b := by omega
  have hs4 : 4 ≤ s := by
    have hsub : ({0, 1, 2, ((b + 1 : ℕ) : ℤ), ((2 * (b + 1) : ℕ) : ℤ)} : Finset ℤ) ⊆ B := by
      have mem0 : ∀ a ≤ b, (a : ℤ) ∈ B := by
        intro a ha
        have := mem_thin (h := 2) (k := b + 1) (i := 0) (a := a) (by omega) (by omega)
        simpa using this
      have mem1 : ∀ a ≤ b, ((a * (b + 1) : ℕ) : ℤ) ∈ B := by
        intro a ha
        have := mem_thin (h := 2) (k := b + 1) (i := 1) (a := a) (by omega) (by omega)
        rwa [pow_one, mul_comm] at this
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact_mod_cast mem0 1 (by omega)
      · exact_mod_cast mem0 2 hb2
      · simpa using mem1 1 (by omega)
      · exact mem1 2 hb2
    have h5 := card_five b hb2
    have := card_le_card hsub
    omega
  have h4tD : 4 * t ≤ D := by
    have : 4 * t ≤ s * t := Nat.mul_le_mul hs4 le_rfl
    omega
  have htm : t ≤ m := by omega
  obtain ⟨N, hN, hle⟩ := core_and_singletons (r := 1) (h := 2) (by omega) B M h0 hMB hbounds
    (by rw [one_mul, hM]; exact Nat.mul_le_mul (show 1 ≤ b + 1 by omega) (show 1 ≤ b by omega))
    (m - t) g t (by rw [one_mul]; omega) (by rw [one_mul]; omega)
  have hD' : M + g + t * s = D := by
    rw [mul_comm t]
    omega
  rw [Nat.sub_add_cancel htm, one_nsmul, ← hs, one_mul, hD'] at hN
  rw [one_nsmul] at hle
  refine ⟨N, hN, hsq N ?_⟩
  have h1 : t * (b * b) ≤ N := by
    refine le_trans (Nat.mul_le_mul le_rfl ?_) hle
    have : (b + 1) ^ 2 = b * b + 2 * b + 1 := by ring
    omega
  have h2 : D ≤ 6 * t * b := by
    have h3 : s ≤ s * t := Nat.le_mul_of_pos_right _ ht1
    have h4 : D - M < s * t + s := by omega
    have h5 : s * t + s ≤ 2 * (s * t) := by omega
    have h6 : s * t ≤ 2 * b * t := Nat.mul_le_mul hsb2 le_rfl
    have e : 2 * (2 * b * t) * 3 = 2 * (6 * t * b) := by ring
    omega
  have h3 : D * b ≤ 6 * N := by
    calc D * b ≤ 6 * t * b * b := Nat.mul_le_mul h2 le_rfl
      _ = 6 * (t * (b * b)) := by ring
      _ ≤ 6 * N := Nat.mul_le_mul le_rfl h1
  have h4 : D ≤ 12 * (b * b) := by
    have h5 : (b + 1 + 1) ^ 2 ≤ (2 * b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : (2 * b) ^ 2 = 4 * (b * b) := by ring
    omega
  calc D ^ 3 = D * D * D := by ring
    _ ≤ D * D * (12 * (b * b)) := Nat.mul_le_mul le_rfl h4
    _ = 12 * (D * b) ^ 2 := by ring
    _ ≤ 12 * (6 * N) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h3 2)
    _ = 432 * N ^ 2 := by ring

/-- **Theorem 1** with the lower constant `1/(12√3)`: for `1 ≤ D ≤ m` the largest value `M` of `|A+2B| - |A+B|` over finite nonempty
`A, B` with `|A| = m` and `|A+B| = m + D` satisfies
`D^{3/2}/24 ≤ M ≤ D √((1 + 2D + D²/m)/2)`, in every nontrivial torsion-free abelian group. -/
theorem theorem1_sharp (G : Type*) [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G]
    [Nontrivial G] (m D : ℕ) (hD : 1 ≤ D) (hDm : D ≤ m) :
    ∃ M, IsGreatest (excessValues G 1 2 m D) M ∧ (D : ℝ) ^ (3 / 2 : ℝ) / (12 * Real.sqrt 3) ≤ M ∧
      (M : ℝ) ≤ D * Real.sqrt ((1 + 2 * D + (D : ℝ) ^ 2 / m) / 2) := by
  rw [excessValues_eq_int G (by omega : 1 ≤ 2)]
  obtain ⟨N, hN, hNb⟩ := theorem1_lower_sharp hD hDm
  obtain ⟨M, hM⟩ := exists_isGreatest (r := 1) (h := 2) le_rfl (by omega) (by omega : 1 ≤ m)
    (by omega : 0 < D) ⟨N, hN⟩
  refine ⟨M, hM, hNb.trans (by exact_mod_cast hM.2 hN), ?_⟩
  obtain ⟨A, B, hA, hB, hAm, hAr, hAh⟩ := hM.1
  rw [one_nsmul] at hAr
  have h1 := excess_two_le A B hA hB D (by rw [hAr, hAm])
  rwa [hAr, hAh, hAm, Nat.cast_add, add_sub_cancel_left] at h1

end RuzsaHigherSumsets
