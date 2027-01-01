import HookAdvanceSteps
import HookAdvanceDivisor
import HookAdvanceStrict

/-!
# Classification of the possible failures of strictness through n−2

With n and n−1 outside the gaps, equality forces the interior to
have at most one cell. A common divisor then determines the whole
set of nongaps through n.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells Moves

variable {G P H T X Y : Finset ℕ} {N n D u v : ℕ} {a : Shape}

private theorem initial (z : SpanData G T X Y N D)
    (hu : u ∈ X) (up : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (vp : ∀ i ∈ Y, i ≤ v)
    (one : 1 ∈ T) : ∀ i, 0 < i → i ≤ u → i ∈ X := by
  have first := z.prefix hu up 1 one (z.range _ (z.left _ hu).1).1
  have other := z.reverse.prefix hv vp 1 one (z.range _ (z.right _ hv).1).1
  intro i lo
  induction i, lo using Nat.le_induction with
  | base => exact fun _ => first
  | succ i hi ih =>
    intro b
    exact z.prefix hu up _ (z.add (z.longest hu up hv vp) (ih (by omega)) other) b

private theorem all_from_one (z : SpanData G T X Y N D)
    (hu : u ∈ X) (up : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (vp : ∀ i ∈ Y, i ≤ v)
    (one : 1 ∈ T) : ∀ i, 0 < i → i ≤ D → i ∈ T := by
  intro i lo hi
  have e := z.ends hu up hv vp
  rcases le_or_gt i u with left|right
  · exact (z.left _ (initial z hu up hv vp one i lo left)).1
  by_cases big : i = D
  · exact big ▸ z.last
  have j := initial z.reverse hv vp hu up one (i-u) (by omega) (by omega)
  have r := z.add (z.longest hu up hv vp) hu j
  rwa [Nat.add_sub_of_le right.le] at r

/-- In the first case the diagram is a hook. In the second the
deletion of the first row and first column leaves exactly one cell. -/
def ThinDivisor (L d n m : ℕ) : Prop :=
  (n+1 = L+d ∧ m ∣ L-1 ∧ m ∣ d-1) ∨ (n = L+d ∧ m ∣ L ∧ m ∣ d)

theorem Frame.equality (r : Frame P H N n) (sem : Closed G)
    (cap : ∀ i ∈ G, i+2 ≤ n) (bad : n ≤ G.card + markTotal G P H N)
    (bound : ∀ K : Finset ℕ, Closed K → (∀ i ∈ K, i ≤ n) → K.card + markTotal K P H N ≤ n)
    (fail : ¬ Tail G n) :
    ∃ m, 2 ≤ m ∧ ThinDivisor (H.card+1) (P.card+1) n m ∧
      ∀ i ≤ n, (i ∉ G ↔ m ∣ i ∨ i = N) := by
  obtain ⟨f,b,z⟩ := r.spanData sem cap bad
  let u := (fromTop G H N f).max' z.nonempty
  let v := (fromSide G P f).max' z.reverse.nonempty
  have hu : u ∈ fromTop G H N f := max'_mem _ _
  have hv : v ∈ fromSide G P f := max'_mem _ _
  have up : ∀ i ∈ fromTop G H N f, i ≤ u := fun i h => le_max' _ i h
  have vp : ∀ i ∈ fromSide G P f, i ≤ v := fun i h => le_max' _ i h
  have endpts := z.ends hu up hv vp
  have mark := z.longest hu up hv vp
  obtain ⟨m,pos,first,left,right,step⟩ := z.common hu up hv vp
  have size := z.size
  have good : score H f ∉ G := b.good sem (Subset.rfl)
  have big : 2 ≤ m := by
    by_contra! h
    obtain rfl : m = 1 := by omega
    apply fail
    intro i hi
    have c := cap i hi
    have lt : i < score H f := by
      by_contra! large
      have ne : i ≠ score H f := fun e => good (e ▸ hi)
      have e := all_from_one z hu up hv vp first (i-score H f) (by omega) (by omega)
      exact (mem_filter.mp e).2 (by rwa [Nat.add_sub_of_le large])
    omega
  have notDiv : ¬m ∣ N := by
    intro d
    have one : m ∣ 1 := by
      rcases endpts with p|p
      · rw [show 1 = N-(u+v) by omega]
        exact Nat.dvd_sub d (Nat.dvd_add left right)
      rw [show 1 = u+v-N by omega]
      exact Nat.dvd_sub (Nat.dvd_add left right) d
    exact (by omega : m ≠ 1) (Nat.dvd_one.mp one)
  have small (i) (lo : 0 < i) (hi : i < N) (out : i ∉ G) : m ∣ i :=
    step i (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by omega⟩,sem.add _ good i out⟩) hi.ne
  have zero := r.force_zero b sem cap bad bound mark notDiv small
  have area := r.area b
  have dim := r.dim
  have num := card_image_of_injective P b.inv.injective
  have boundU := area.row (Nat.sub_pos_of_lt (b.top_cell hu).2.1)
    (fun e => disjoint_left.mp b.disjoint e (b.top_cell hu).2.2)
  have boundV := area.column (b.side_cell hv).2.2
  have hu' := (b.top_cell hu).2.1
  refine ⟨m,big,?_,?_⟩
  · rcases endpts with p|p
    · left
      exact ⟨by omega,by rwa [show H.card+1-1 = u by omega],
        by rwa [show P.card+1-1 = v by omega]⟩
    right
    exact ⟨by omega,by rwa [show H.card+1 = u by omega],
      by rwa [show P.card+1 = v by omega]⟩
  intro i hi
  have m0 : m ∉ G := by
    have h := (mem_filter.mp first).2
    rwa [zero,zero_add] at h
  constructor
  · intro h
    by_cases eq : i = N
    · exact Or.inr eq
    left
    by_cases low : i = 0
    · exact low ▸ dvd_zero _
    exact step i (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      by rwa [zero,zero_add]⟩) eq
  rintro (d|rfl)
  · obtain ⟨j,rfl⟩ := d
    clear hi
    induction j with
    | zero => simpa using sem.zero
    | succ j ih =>
      rw [Nat.mul_succ]
      exact sem.add _ ih _ m0
  exact mark

theorem equality_pattern (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (u : Unequal a) (sem : Closed G) (non : G.Nonempty) (seven : 7 ≤ a.sum)
    (cap : ∀ i ∈ G, i+2 ≤ a.sum) (bad : tally G a ≤ G.card) :
    ∃ m, 2 ≤ m ∧ ThinDivisor (width a 0) a.length a.sum m ∧
      ∀ i ≤ a.sum, (i ∉ G ↔ m ∣ i ∨ i = width a 0+a.length-1) := by
  have wide : 2 ≤ width a 0 := by obtain ⟨i,h,l⟩ := u; omega
  have tall : 2 ≤ a.length := by
    obtain ⟨i,h,l⟩ := u
    have := ((cell_iff shape i 0).mpr h).trans_le (height_le _ _)
    have : i ≠ 0 := by rintro rfl; exact lt_irrefl _ l
    omega
  obtain ⟨P,H,r,k,j,count⟩ := boundary shape pos wide tall
    (N := width a 0+a.length-1) (by omega)
  have fail : ¬ Tail G a.sum := fun h => (sharp_strict shape pos u sem non seven h).not_ge bad
  have bound (K) (c : Closed K) (h : ∀ i ∈ K, i ≤ a.sum) :
      K.card + markTotal K P H (width a 0+a.length-1) ≤ a.sum := by
    have l := lower shape c
    rw [show before K a.sum = K from filter_eq_self.mpr h] at l
    exact (Nat.add_le_add_right l _).trans_eq (count K)
  have t := r.equality sem cap (by have := count G; omega) bound fail
  rwa [j,k] at t

end HookAudit.Gaps
