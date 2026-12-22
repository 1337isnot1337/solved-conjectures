import Conjectures.CliqueFreePackingProposals
import Conjectures.CliqueFreePackingDrift
import Conjectures.CliqueFreePackingNeighborhood

/-!
# Proposal flags at two conflicting cells

At the first endpoint i we test only the resource U other than the
one whose drift we are computing. At j we test its row and column.
After conditioning on both conflict tests, the remaining sets of
flags have total probability sum 3θ − qᵢ − 2qⱼ.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

private theorem cover_flags {I : Type} [DecidableEq I] {i j : I}
    {X Y U V W : Finset I} (hi : i ∈ Y) (hj : j ∈ X) :
    X ∪ Y ∪ U ∪ V ∪ W = X ∪ Y ∪ (U.erase i ∪ V.erase j ∪ W.erase j) := by
  ext z
  by_cases h : z = i
  · subst z; simp [hi]
  by_cases h' : z = j
  · subst z; simp [hj]
  simp only [mem_union,mem_erase]
  tauto

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V}
    {i j : Cell B k V} {U : Finset (Cell B k V)} {q x : Cell B k V → ℝ} {θ τ : ℝ}

abbrev boardNeighbors (G : SimpleGraph V) (D : B → Board k V) :=
  conflicts G D (closed G D)

abbrev rowSet (D : B → Board k V) (j : Cell B k V) :=
  resource (support D j.1) row (row j)

abbrev colSet (D : B → Board k V) (j : Cell B k V) :=
  resource (support D j.1) col (col j)

theorem neighbor_mem (h : j ∈ boardNeighbors G D i) : j ∈ support D j.1 := by
  obtain ⟨_,_,hr,hu,hi,ht,_⟩ := (mem_filter.mp h).2
  rw [← hr] at hi ht
  exact mem_filter.mpr ⟨mem_univ _,rfl,hi,hu,ht⟩

theorem reverse_neighbor (hi : i ∈ support D i.1) (h : j ∈ boardNeighbors G D i) :
    i ∈ boardNeighbors G D j := by
  obtain ⟨hn,ne,hr,_,_,_,adj⟩ := (mem_filter.mp h).2
  obtain ⟨_,ha,hb,hc⟩ := (mem_filter.mp hi).2
  rw [← hr] at ha hc
  exact mem_filter.mpr ⟨mem_univ _,closed_sym hn,ne.symm,hr.symm,hb,ha,hc,adj.symm⟩

private theorem part_eq {b : B} (h : i ∈ support D b) : i.1 = b :=
  (mem_filter.mp h).2.1

private theorem board_ne (h : j ∈ boardNeighbors G D i) : i.1 ≠ j.1 :=
  (mem_filter.mp h).2.2.1

private theorem resource_mem {K L : Type} {x : K} {S : Finset K} {f : K → L} {l : L} :
    x ∈ resource S f l ↔ x ∈ S ∧ f x = l := mem_filter

variable [DecidableEq B] [DecidableEq V]

/-- No flag other than that of i is forced on the board of i. -/
theorem disjoint_after (hm : CoverMatching G D) (hi : i ∈ support D i.1)
    (h : j ∈ boardNeighbors G D i) (hu : U ⊆ support D i.1) :
    Disjoint (boardNeighbors G D i ∪ boardNeighbors G D j) (U.erase i) := by
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨ne,hz'⟩ := mem_erase.mp hz'
  have hs := hu hz'
  rcases mem_union.mp hz with h₁|h₂
  · exact disjoint_left.mp (external G D (closed G D) i.1 i hi) h₁ hs
  have hzj := reverse_neighbor (neighbor_mem h) h₂
  exact ne (hm.unique (closed G D) i.1 z hs i hi j hzj h)

private theorem row_col_disjoint (D : B → Board k V) (j : Cell B k V) :
    Disjoint ((rowSet D j).erase j) ((colSet D j).erase j) := by
  refine disjoint_left.mpr ?_
  intro z hr hc
  obtain ⟨ne,hr⟩ := mem_erase.mp hr
  obtain ⟨hs,h₁⟩ := resource_mem.mp hr
  have h₂ := (resource_mem.mp (mem_erase.mp hc).2).2
  exact ne (Prod.ext (part_eq hs) (Prod.ext h₁ h₂))

private theorem other_board (ne : i.1 ≠ j.1) (hu : U ⊆ support D i.1)
    {S : Finset (Cell B k V)} (hs : S ⊆ support D j.1) :
    Disjoint (U.erase i) (S.erase j) := by
  refine disjoint_left.mpr ?_
  intro z hz hz'
  have h₁ := part_eq (hu (mem_erase.mp hz).2)
  have h₂ := part_eq (hs (mem_erase.mp hz').2)
  exact ne (h₁.symm.trans h₂)

/-- The three resource tests left after the forced proposals are removed. -/
def remainingFlags (D : B → Board k V) (U : Finset (Cell B k V)) (i j : Cell B k V) :=
  U.erase i ∪ (rowSet D j).erase j ∪ (colSet D j).erase j

theorem remaining_flags (hm : CoverMatching G D) (hi : i ∈ support D i.1)
    (h : j ∈ boardNeighbors G D i) (hu : U ⊆ support D i.1) (hiu : i ∈ U)
    (hU : ∑ a ∈ U, q a = θ) (hr : ∑ a ∈ rowSet D j, q a = θ)
    (hc : ∑ a ∈ colSet D j, q a = θ) :
    Disjoint (boardNeighbors G D i ∪ boardNeighbors G D j) (remainingFlags D U i j) ∧
    ∑ a ∈ remainingFlags D U i j, q a = 3*θ - (q i + 2*q j) := by
  have hj := neighbor_mem h
  have hji := reverse_neighbor hi h
  have ne := board_ne h
  have str : rowSet D j ⊆ support D j.1 := fun _ hf => (resource_mem.mp hf).1
  have stc : colSet D j ⊆ support D j.1 := fun _ hf => (resource_mem.mp hf).1
  have hjr : j ∈ rowSet D j := resource_mem.mpr ⟨hj,rfl⟩
  have hjc : j ∈ colSet D j := resource_mem.mpr ⟨hj,rfl⟩
  unfold remainingFlags
  constructor
  · have dr := disjoint_after hm hj hji str
    have dc := disjoint_after hm hj hji stc
    rw [union_comm] at dr dc
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨disjoint_after hm hi h hu,dr⟩,dc⟩
  rw [sum_union (disjoint_union_left.mpr
    ⟨other_board ne hu stc,row_col_disjoint D j⟩),sum_union (other_board ne hu str)]
  linarith only [hU,hr,hc,sum_erase_add U q hiu,sum_erase_add (rowSet D j) q hjr,
    sum_erase_add (colSet D j) q hjc]

/-- The normalized pair bound with the common-neighbor contribution
expressed in the old weights. The first endpoint's tested resource
is missing, whereas both resources of j are present. -/
theorem board_joint (hm : CoverMatching G D) (hi : i ∈ support D i.1)
    (h : j ∈ boardNeighbors G D i) (hu : U ⊆ support D i.1) (hiu : i ∈ U)
    (hU : ∑ a ∈ U, q a = θ) (hr : ∑ a ∈ rowSet D j, q a = θ)
    (hc : ∑ a ∈ colSet D j, q a = θ)
    (hq : ∀ a, 0 ≤ q a) (hq' : ∀ a, q a < 1) (dom : ∀ a, q a ≤ τ*x a)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1/6) (small : τ*load (boardNeighbors G D) x i ≤ 1/2) :
    let N := boardNeighbors G D
    let test := mean (law q) (fun ω => resourceTest q θ (N i) U ω *
      cellTest q θ (N j) (rowSet D j) (colSet D j) ω)
    1-6*θ^2 ≤ test ∧ test ≤ 1+τ*common N x i j+2*(τ*load N x i)^2+
      4*(q i + 2*q j)+36*θ^2 := by
  intro N test
  obtain ⟨hd,hZ⟩ := remaining_flags hm hi h hu hiu hU hr hc
  let s := ∑ a ∈ N i ∩ N j, q a
  have h₀ : 0 ≤ s := sum_nonneg fun a _ => hq a
  have h₁ : s ≤ τ*load N x i := by
    unfold load
    rw [mul_sum]
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun a _ _ => hq a)).trans (sum_le_sum fun a _ => dom a)
  have h₂ : s ≤ τ*common N x i j := by
    have eq : common N x i j = ∑ a ∈ N i ∩ N j, x a := by
      unfold common
      refine sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp only [mem_inter]
    rw [eq,mul_sum]
    exact sum_le_sum fun a _ => dom a
  have cover := cover_flags (U:=U) (V:=rowSet D j) (W:=colSet D j) (reverse_neighbor hi h) h
  obtain ⟨lo,up⟩ := joint_mean hq hq' ht ht' (add_nonneg (hq i) (mul_nonneg (by norm_num) (hq j)))
    cover hd hZ rfl (h₁.trans small)
  refine ⟨lo,up.trans ?_⟩
  linarith only [h₂,pow_le_pow_left₀ h₀ h₁ 2]

end
end CliqueFreePacking.Drift
