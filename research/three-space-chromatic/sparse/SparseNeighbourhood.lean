import SparseColourCost

/-!
# Two finite consequences of excluding four-cycles

Counting two-step walks bounds the number of edges in a small set.
A union of neighbourhoods rules out small separators once the
smaller side has order at most a fixed multiple of the cut size.
-/

namespace SparseColour
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Two distinct vertices have at most one common neighbour in U. -/
def NoSquare (U : Finset V) : Prop := ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
  (neighbours G U x ∩ neighbours G U y).card ≤ 1

theorem restrict_square {U A : Finset V} (h : NoSquare G U) (a : A ⊆ U) :
    NoSquare G A := by
  intro x hx y hy ne
  refine le_trans (card_le_card ?_) (h x (a hx) y (a hy) ne)
  intro z hz
  obtain ⟨p,q⟩ := mem_inter.mp hz
  exact mem_inter.mpr ⟨filter_subset_filter _ a p,filter_subset_filter _ a q⟩

private theorem walks (A : Finset V) :
    ∑ z ∈ A, (neighbours G A z).card ^ 2 =
      ∑ x ∈ A, ∑ y ∈ A, (neighbours G A x ∩ neighbours G A y).card := by
  have item (x y : V) : (neighbours G A x ∩ neighbours G A y).card =
      ∑ z ∈ A, (if G.Adj z x then 1 else 0) * (if G.Adj z y then 1 else 0) := by
    have h : neighbours G A x ∩ neighbours G A y =
        A.filter (fun z => G.Adj z x ∧ G.Adj z y) := by
      ext z
      simp [neighbours, G.adj_comm z,and_assoc,and_left_comm]
    rw [h,card_filter]
    apply sum_congr rfl
    intro z _
    by_cases p : G.Adj z x <;> simp [p]
  simp_rw [item]
  symm
  calc
    _ = ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A,
        (if G.Adj z x then 1 else 0) * (if G.Adj z y then 1 else 0) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum,← sum_mul,neighbours,card_filter,pow_two]

theorem small_arcs {A : Finset V} (h : NoSquare G A) {r : ℕ}
    (rp : 0 < r) (few : A.card ≤ r*r) :
    (arcs G A A).card ≤ 2*r*A.card := by
  let d := fun x => (neighbours G A x).card
  have row (x : V) (hx : x ∈ A) :
      (∑ y ∈ A, (neighbours G A x ∩ neighbours G A y).card) ≤ A.card + d x := by
    have upper (y) (hy : y ∈ A) :
        (neighbours G A x ∩ neighbours G A y).card ≤ 1 + if x = y then d x else 0 := by
      by_cases e : x = y
      · subst y
        simp [d]
      simpa [e] using h x hx y hy e
    apply (sum_le_sum upper).trans
    simp [sum_add_distrib, hx]
  have hi := sum_le_sum row
  rw [← walks, sum_add_distrib, sum_const, smul_eq_mul] at hi
  change ∑ x ∈ A, d x ^ 2 ≤ _ at hi
  have low (x : V) (_ : x ∈ A) : 2*r*d x ≤ (d x)^2 + r*r := by
    nlinarith [sq_nonneg ((d x : ℤ) - r)]
  have lo := sum_le_sum low
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at lo
  rw [arcs_sum]
  change ∑ x ∈ A, d x ≤ _
  have pr : 1 ≤ r := rp
  apply le_of_mul_le_mul_left _ rp
  have hr := Nat.mul_le_mul_right (∑ x ∈ A, d x) pr
  have b := Nat.mul_le_mul_left A.card few
  nlinarith only [hr,lo,hi,b]

private theorem union_lower {H : Finset V} (h : NoSquare G H) {d : ℕ}
    (lo : ∀ x ∈ H, d ≤ (neighbours G H x).card) (A : Finset V) (ah : A ⊆ H) :
    A.card*d ≤ (A.biUnion (neighbours G H)).card + A.card*A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    obtain ⟨xH,a⟩ := insert_subset_iff.mp ah
    let N := neighbours G H
    have inter : N x ∩ A.biUnion N ⊆ A.biUnion (fun y => N x ∩ N y) := by
      intro z hz
      obtain ⟨u,v⟩ := mem_inter.mp hz
      obtain ⟨y,m,p⟩ := mem_biUnion.mp v
      exact mem_biUnion.mpr ⟨y,m,mem_inter.mpr ⟨u,p⟩⟩
    have b : (N x ∩ A.biUnion N).card ≤ A.card := by
      apply (card_le_card inter).trans
      apply card_biUnion_le.trans
      have e (y) (hy : y ∈ A) : (N x ∩ N y).card ≤ 1 :=
        h x xH y (a hy) (by rintro rfl; contradiction)
      simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum e
    have u := card_union_add_card_inter (N x) (A.biUnion N)
    rw [card_insert_of_notMem hx,biUnion_insert]
    dsimp only [N] at b u
    nlinarith [ih a,lo x xH]

theorem separated {H S : Finset V} (h : NoSquare G H) (sh : S ⊆ H)
    {d c : ℕ} (degree : ∀ x ∈ H, d ≤ (neighbours G H x).card)
    (large : (c+2)*(c+2) < d) (size : 2 ≤ S.card)
    (localExp : S.card ≤ c * (boundary G S (H \ S)).card) :
    d < (boundary G S (H \ S)).card := by
  let B := boundary G S (H \ S)
  have union (j : ℕ) (hj : j ≤ S.card) : j*d ≤ S.card + B.card + j*j := by
    obtain ⟨A,a,e⟩ := exists_subset_card_eq hj
    have sub : A.biUnion (neighbours G H) ⊆ S ∪ B := by
      intro y hy
      obtain ⟨x,xA,m⟩ := mem_biUnion.mp hy
      obtain ⟨yH,xy⟩ := mem_filter.mp m
      by_cases b : y ∈ S
      · exact mem_union_left _ b
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yH,b⟩,x,a xA,xy⟩)
    have u := union_lower G h degree A (a.trans sh)
    rw [e] at u
    exact u.trans (Nat.add_le_add_right ((card_le_card sub).trans (card_union_le _ _)) _)
  by_contra! b
  change B.card ≤ d at b
  change S.card ≤ c * B.card at localExp
  by_cases few : S.card < c+2
  · have s := union 2 size
    nlinarith
  have s := union (c+2) (by omega)
  nlinarith [Nat.mul_le_mul_left c b]

end
end SparseColour
