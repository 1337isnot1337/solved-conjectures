import Conjectures.CliqueFreePackingSharpFlags
import Conjectures.CliqueFreePackingSharpReads
import Conjectures.CliqueFreePackingSharpBounds

/-! Proposal reads on one resource. A proposal can affect a cell via
a conflict or through the other resource at its first endpoint, and
through both resources at its second endpoint. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {N : Cell B k V → Finset (Cell B k V)}
    {q x : Cell B k V → ℝ} {θ R μ U p : ℝ}

def kept (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool)
    (i : Cell B k V) : Bool := decide (accepted G D ω i)

theorem kept_iff {ω : Cell B k V → Bool} {i : Cell B k V} :
    kept G D ω i = true ↔ accepted G D ω i := decide_eq_true_iff

theorem line_subset (D : B → Board k V) (b : B) (z : Fin k ⊕ V) :
    line D b z ⊆ support D b := by
  cases z <;> intro j hj <;> exact (resource_iff.mp hj).1

theorem other_disjoint (D : B → Board k V) (b : B) (z : Fin k ⊕ V) :
    Set.PairwiseDisjoint (↑(line D b z)) (opposite D z) := by
  cases z with
  | inl r => exact distinct_on_row D b r
  | inr v => exact distinct_on_col D b v

theorem Neighbors.disjoint (hn : Neighbors N D) {b : B} {Y : Finset (Cell B k V)}
    (sub : Y ⊆ support D b) : Set.PairwiseDisjoint (↑Y) N := by
  intro i hi j hj ne
  refine disjoint_left.mpr fun a ai aj => ne ?_
  exact hn.unique a i j (hn.symm _ _ ai) (hn.symm _ _ aj)
    ((supported_iff.mp (sub hi)).1.trans (supported_iff.mp (sub hj)).1.symm)

theorem Rare.load_rate (rare : Rare N q D θ) (dom : ∀ i, q i ≤ 5*θ*x i)
    (light : ∀ i, mass x (N i) ≤ R) (i : Cell B k V) :
    (∑ j ∈ N i, q j) ≤ 5*θ*R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (light i)
    (mul_nonneg (by norm_num) rare.pos))
  rw [mass,mul_sum]
  exact sum_le_sum fun j _ => dom j

variable [DecidableEq B] [DecidableEq V]

def firstFlags (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (z : Fin k ⊕ V) (i : Cell B k V) := N i ∪ opposite D z i

def secondFlags (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (i : Cell B k V) := N i ∪ both D i

theorem Rare.flag_rates (rare : Rare N q D θ) (dom : ∀ i, q i ≤ 5*θ*x i)
    (light : ∀ i, mass x (N i) ≤ R) (z : Fin k ⊕ V) (i : Cell B k V) :
    (∑ j ∈ firstFlags N D z i, q j) ≤ competition R θ ∧
    (∑ j ∈ secondFlags N D i, q j) ≤ competition R θ := by
  have union (X Y : Finset (Cell B k V)) :
      ∑ j ∈ X ∪ Y, q j ≤ (∑ j ∈ X, q j) + ∑ j ∈ Y, q j := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => rare.nonneg j)
  have h := rare.load_rate dom light i
  have r : ∑ j ∈ rowSet D i, q j ≤ θ := rare.rate _ (.inl (row i))
  have c : ∑ j ∈ colSet D i, q j ≤ θ := rare.rate _ (.inr (col i))
  unfold competition
  constructor
  · refine (union _ _).trans ?_
    linarith only [h,opposite_rate (i:=i) z rare,rare.pos]
  refine (union _ _).trans ?_
  unfold both
  linarith only [h,union (rowSet D i) (colSet D i),r,c]

theorem rivals_bound (rare : Rare (trimmed G D) q D θ) (dom : ∀ i, q i ≤ 5*θ*x i)
    (light : ∀ i, mass x (trimmed G D i) ≤ R) : Rivals (rivals G D) q R θ := by
  refine ⟨rivals_irrefl G D,rivals_sym G D,fun i => ?_⟩
  have sub : rivals G D i ⊆ secondFlags (trimmed G D) D i := by
    intro j hj
    obtain ⟨_,hi,hj,e⟩ := mem_rivals.mp hj
    rcases e with ⟨he,hr|hc⟩|adj
    · rw [← he] at hj
      exact mem_union_right _ (mem_union_left _ (resource_iff.mpr ⟨hj,hr.symm⟩))
    · rw [← he] at hj
      exact mem_union_right _ (mem_union_right _ (resource_iff.mpr ⟨hj,hc.symm⟩))
    exact mem_union_left _ (mem_trimmed.mpr ⟨hi,adj⟩)
  exact (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => rare.nonneg j)).trans
    (rare.flag_rates dom light (.inl (row i)) i).2

omit [DecidableEq B] [DecidableEq V] in
private theorem resource_rev {W : Type} (g : Cell B k V → W) (i j : Cell B k V)
    (hj : j ∈ support D j.1) (h : i ∈ resource (support D j.1) g (g j)) :
    i ∈ support D i.1 ∧ j ∈ resource (support D i.1) g (g i) := by
  obtain ⟨hi,e⟩ := resource_iff.mp h
  rw [(supported_iff.mp hi).1]
  exact ⟨hi,resource_iff.mpr ⟨hj,e.symm⟩⟩

theorem flag_influence (hn : Neighbors N D) (hx : ∀ i, 0 ≤ x i)
    (hm : 0 ≤ μ) (hu : 0 ≤ U) (hr : 0 ≤ R) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (tiny : ∀ i, x i ≤ μ) (light : ∀ i, mass x (N i) ≤ R)
    (rows : ∀ i ∈ support D i.1, mass x (rowSet D i) ≤ 2*U)
    (cols : ∀ i ∈ support D i.1, mass x (colSet D i) ≤ 2*U)
    (b : B) (z : Fin k ⊕ V) (a : Cell B k V) :
    influence (line D b z) N (firstFlags N D z) (secondFlags N D) x p a ≤
      μ*(2*p+(R+4*U)) := by
  let L := line D b z
  have active (i) (hi : i ∈ L.biUnion N) : i ∈ support D i.1 := by
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hi
    exact hn.mem j _ h
  have le (S : Finset (Cell B k V)) : p*(∑ i ∈ S, x i) ≤ mass x S :=
    mul_le_of_le_one_left (mass_nonneg hx _) hp'
  have rowC := reversed_cost hp hx (by positivity : (0:ℝ) ≤ 2*U) active (resource_rev row)
    (fun i hi => (le _).trans (rows i hi)) a
  have colC := reversed_cost hp hx (by positivity : (0:ℝ) ≤ 2*U) active (resource_rev col)
    (fun i hi => (le _).trans (cols i hi)) a
  have other := (first_union (L.biUnion N) (rowSet D) (colSet D) hp hx a).trans
    (add_le_add rowC colC)
  have near := reversed_cost (F:=N) hp hx hr active
    (fun _ _ _ e => ⟨hn.mem _ _ e,hn.symm _ _ e⟩) (fun i _ => (le _).trans (light i)) a
  have pair := hn.disjoint (line_subset D b z)
  have t : ∀ i ∈ L, x i ≤ μ := fun i _ => tiny i
  have first := (first_union L N (opposite D z) hp hx a).trans (add_le_add
    (first_cap hp hm t (distinct_reads pair a))
    (first_cap hp hm t (distinct_reads (other_disjoint D b z) a)))
  have last := (first_union (L.biUnion N) N (both D) hp hx a).trans (add_le_add near other)
  exact (add_le_add first (second_cap hp hm hx t pair last)).trans_eq (by ring)

end
end CliqueFreePacking.Sharp
