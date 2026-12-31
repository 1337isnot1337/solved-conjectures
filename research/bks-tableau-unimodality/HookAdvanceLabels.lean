import HookAdvanceCount
import HookGrid

/-!
# Reinstating the boundary of the Young diagram

The mark sum on the full interval is the number of hooks outside G.
Deleting the first row and column gives a frame of the required area.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells Moves

variable {a : Shape} {P H G : Finset ℕ} {N : ℕ}

private theorem total (ha : a.Pairwise (· ≥ ·)) (G : Finset ℕ) :
    tally G a + interiorMarks G (sources a) (targets a) = a.sum := by
  have h := decreasing ha
  rw [row_tally,interiorMarks,sources,sum_image (rows h).injective.injOn,
    ← sum_add_distrib,← cells_total a]
  apply sum_congr rfl
  intro i _
  have eq : marks G (targets a) (pivot a i) =
      ((range (width a i.val)).filter fun b => hook a i b ∉ G).image (col a) := by
    ext x
    constructor
    · intro hx
      obtain ⟨m,lt,g⟩ := mem_filter.mp hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp m
      have hi := lt_of_not_ge fun le => (beyond h i le).not_ge lt.le
      rw [(difference h i hi).2] at g
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_range.mpr hi,g⟩,rfl⟩
    intro hx
    obtain ⟨b,m,rfl⟩ := mem_image.mp hx
    obtain ⟨k,g⟩ := mem_filter.mp m
    have hi := mem_range.mp k
    obtain ⟨l,t⟩ := difference h i hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨b,mem_range.mpr (hi.trans_le (h (Nat.zero_le _))),rfl⟩,
      l,by rwa [t]⟩
  rw [eq,card_image_of_injective _ (cols a).injective,card_filter_add_card_filter_not,card_range]

private theorem restore (r : Core P H N) (l : 0 < N) (G : Finset ℕ) :
    interiorMarks G (insert N P) (insert 0 H) = markTotal G P H N := by
  have no : N ∉ P := fun h => lt_irrefl N (r.piv _ h).2
  have empty : 0 ∉ H := fun h => lt_irrefl 0 (r.vac _ h).1
  have add (p : ℕ) (pos : 0 < p) :
      (marks G (insert 0 H) p).card = (marks G H p).card + if p ∈ G then 0 else 1 := by
    have ne : 0 ∉ marks G H p := fun h => empty (mem_filter.mp h).1
    unfold marks at *
    rw [filter_insert,Nat.sub_zero]
    by_cases yes : p ∈ G
    · simp [yes]
    simp [pos,yes,card_insert_of_notMem ne]
  have top : marks G H N = H.filter fun b => N-b ∉ G :=
    filter_congr fun b h => and_iff_right (r.vac _ h).2
  have side : (∑ p ∈ P, (marks G (insert 0 H) p).card) =
      interiorMarks G P H + (P.filter fun p => p ∉ G).card := by
    rw [interiorMarks,card_filter,← sum_add_distrib]
    exact sum_congr rfl fun p hp => by simpa only [ite_not] using add p (r.piv _ hp).1
  rw [interiorMarks,sum_insert no,add _ l,top,side]
  unfold markTotal
  omega

private theorem ends (p : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (wide : 2 ≤ width a 0) (tall : 2 ≤ a.length) (size : N+1 = width a 0 + a.length) :
    N ∈ sources a ∧ 0 ∈ targets a ∧
    Frame ((sources a).erase N) ((targets a).erase 0) N a.sum := by
  let i : Fin a.length := ⟨0,by omega⟩
  have ant := decreasing p
  have endP : pivot a i = N := by
    simp only [pivot,heights,Fin.val_rev,i]
    omega
  have endH : col a 0 = 0 := by
    have h := first_col pos
    have k := card_filter_add_card_filter_not (s := univ) (fun j : Fin a.length => 0 < width a j.val)
    rw [card_univ,Fintype.card_fin] at k
    unfold height at h
    unfold col
    omega
  have pN : N ∈ sources a := mem_image.mpr ⟨i,mem_univ _,endP⟩
  have h0 : 0 ∈ targets a := mem_image.mpr ⟨0,mem_range.mpr (by omega),endH⟩
  have apart : Disjoint (sources a) (targets a) :=
    (layout ant (marks := fun _ => ∅) (by simp)).apart
  have sp : (sources a).card = a.length := by
    rw [sources,card_image_of_injective _ (rows ant).injective,card_univ,Fintype.card_fin]
  have sh : (targets a).card = width a 0 := by
    rw [targets,card_image_of_injective _ (cols a).injective,card_range]
  have kp := card_erase_of_mem pN
  have kh := card_erase_of_mem h0
  refine ⟨pN,h0,⟨⟨apart.mono (erase_subset _ _) (erase_subset _ _),?_,?_⟩,
    by omega,by omega,by omega,?_⟩⟩
  · intro x hx
    obtain ⟨ne,m⟩ := mem_erase.mp hx
    have lt : 0 < x := Nat.pos_of_ne_zero fun e => disjoint_left.mp apart m (by rwa [e])
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    have le := (rows ant).antitone (show i ≤ j from Nat.zero_le _)
    exact ⟨lt,by omega⟩
  · intro x hx
    obtain ⟨ne,m⟩ := mem_erase.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact ⟨Nat.pos_of_ne_zero ne,(difference ant i (mem_range.mp hj)).1.trans_eq endP⟩
  rw [show ((sources a).erase N).card+1 = (sources a).card by omega,
    ← mass_eq ant]
  exact sum_erase_add (sources a) (fun x => x) pN

theorem boundary (p : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (wide : 2 ≤ width a 0) (tall : 2 ≤ a.length) (size : N+1 = width a 0 + a.length) :
    ∃ P H, Frame P H N a.sum ∧ P.card+1 = a.length ∧ H.card+1 = width a 0 ∧
      ∀ K : Finset ℕ, tally K a + markTotal K P H N = a.sum := by
  obtain ⟨pN,h0,r⟩ := ends p pos wide tall size
  refine ⟨_,_,r,?_,?_,?_⟩
  · rw [card_erase_of_mem pN,sources,card_image_of_injective _ (rows (decreasing p)).injective,
      card_univ,Fintype.card_fin]
    omega
  · rw [card_erase_of_mem h0,targets,card_image_of_injective _ (cols a).injective,card_range]
    omega
  intro K
  rw [← restore r.toCore (by omega),insert_erase pN,insert_erase h0]
  exact total p K

theorem largest_gap (p : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (wide : 2 ≤ width a 0) (tall : 2 ≤ a.length) (size : N+1 = width a 0 + a.length)
    (sem : Closed G) (tail : Tail G a.sum) (bad : tally G a ≤ G.card) :
    ∀ i ∈ G, i+N < a.sum := by
  obtain ⟨P,H,r,_,_,eq⟩ := boundary p pos wide tall size
  apply r.outer sem tail
  have := eq G
  omega

end HookAudit.Gaps
