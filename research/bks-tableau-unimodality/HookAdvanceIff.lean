import HookAdvanceEdge

/-! # Exact equality cases for the hook inequality through n−2 -/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {P H G : Finset ℕ} {N n m u v : ℕ} {a : Shape}

private theorem coverage (mark : N ∉ G)
    (top : ∀ i ∈ Icc 1 n, i ∉ G → i ≠ N → i ≤ u →
      N-i ∈ H ∧ N-(N-i) = i)
    (side : ∀ i ∈ Icc 1 n, i ∉ G → i ≠ N → u < i →
      i-u ∈ P ∧ i-u ∉ G) :
    n ≤ G.card + markTotal G P H N := by
  let A := H.filter fun b => N-b ∉ G
  let B := P.filter fun p => p ∉ G
  let U := A.image fun b => N-b
  let V := B.image fun p => u+p
  have sub : Icc 1 n ⊆ insert N G ∪ U ∪ V := by
    intro i hi
    by_cases gap : i ∈ G
    · exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem gap))
    by_cases e : i = N
    · exact mem_union_left _ (mem_union_left _ (mem_insert.mpr (Or.inl e)))
    rcases le_or_gt i u with h|h
    · obtain ⟨b,f⟩ := top i hi gap e h
      exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨N-i,mem_filter.mpr ⟨b,by rwa [f]⟩,f⟩))
    exact mem_union_right _ (mem_image.mpr ⟨i-u,mem_filter.mpr (side i hi gap e h),
      Nat.add_sub_of_le h.le⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have k := card_union_le (insert N G) U
  have left : U.card ≤ A.card := card_image_le
  have right : V.card ≤ B.card := card_image_le
  rw [Nat.card_Icc] at h
  rw [card_insert_of_notMem mark] at k
  rw [markTotal,ite_eq_right mark]
  unfold A B at *
  omega

private theorem cover (endN : N ≤ n)
    (endpt : ∀ i ≤ n, i ≠ N → i ≤ u+v)
    (top : ∀ i, 0 < i → i ≤ u → m ∣ i → N-i ∈ H)
    (side : ∀ i, 0 < i → i ≤ v → m ∣ i → i ∈ P)
    (um : m ∣ u) (un : u < N)
    (nongaps : ∀ i ≤ n, i ∉ G ↔ m ∣ i ∨ i = N) :
    n ≤ G.card + markTotal G P H N := by
  apply coverage (u := u) ((nongaps N endN).mpr (Or.inr rfl))
  · intro i hi no ne small
    obtain ⟨l,h⟩ := mem_Icc.mp hi
    have d := ((nongaps _ h).mp no).resolve_right ne
    exact ⟨top i l small d,by omega⟩
  intro i hi no ne big
  obtain ⟨_,h⟩ := mem_Icc.mp hi
  have d := Nat.dvd_sub (((nongaps _ h).mp no).resolve_right ne) um
  have := endpt i h ne
  exact ⟨side _ (by omega) (by omega) d,(nongaps _ (by omega)).mpr (Or.inl d)⟩

theorem Frame.converse (r : Frame P H N n) (big : 2 ≤ m)
    (form : ThinDivisor (H.card+1) (P.card+1) n m)
    (nongaps : ∀ i ≤ n, i ∉ G ↔ m ∣ i ∨ i = N) :
    n ≤ G.card + markTotal G P H N := by
  have dim := r.dim
  have tall := r.tall
  rcases form with ⟨eq,l,h⟩|⟨eq,l,h⟩
  · rw [Nat.add_sub_cancel] at l h
    obtain ⟨x,y⟩ := r.hook_positions (by omega)
    exact cover (u := H.card) (v := P.card) (by omega)
      (fun _ _ _ => by omega) (fun j lo hi _ => x j lo hi) (fun j lo hi _ => y j lo hi)
      l (by omega) nongaps
  obtain ⟨x,y⟩ := r.second_positions (by omega) big l h
  exact cover (u := H.card+1) (v := P.card+1) (by omega)
    (fun _ _ _ => by omega) x y l (by omega) nongaps

theorem equality_iff (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (u : Unequal a) (sem : Closed G) (non : G.Nonempty) (seven : 7 ≤ a.sum)
    (cap : ∀ i ∈ G, i+2 ≤ a.sum) :
    tally G a = G.card ↔
      ∃ m, 2 ≤ m ∧ ThinDivisor (width a 0) a.length a.sum m ∧
        ∀ i ≤ a.sum, (i ∉ G ↔ m ∣ i ∨ i = width a 0+a.length-1) := by
  refine ⟨fun eq => equality_pattern shape pos u sem non seven cap eq.le,?_⟩
  rintro ⟨m,big,form,pattern⟩
  have wide : 2 ≤ width a 0 := by obtain ⟨i,h,l⟩ := u; omega
  have tall : 2 ≤ a.length := by
    obtain ⟨i,h,l⟩ := u
    have := ((cell_iff shape i 0).mpr h).trans_le (height_le _ _)
    have : i ≠ 0 := by rintro rfl; exact lt_irrefl _ l
    omega
  obtain ⟨P,H,r,k,j,count⟩ := boundary shape pos wide tall
    (N := width a 0+a.length-1) (by omega)
  have h := r.converse big (by rwa [k,j]) pattern
  have d := count G
  have l := lower shape sem
  rw [show before G a.sum = G from filter_eq_self.mpr fun i hi => by
    have := cap i hi
    omega] at l
  omega

end HookAudit.Gaps
