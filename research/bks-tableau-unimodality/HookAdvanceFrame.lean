import HookAdvanceChain
import HookAdvanceGain
import HookAdvanceMass

/-! # Matching gains satisfy the score constraints -/

namespace HookAudit.Gaps
open Finset Moves

def offsets (G : Finset ℕ) (t n : ℕ) :=
  (Icc 1 (n-t)).filter fun i => t+i ∉ G

structure Frame (P H : Finset ℕ) (N n : ℕ) : Prop extends Core P H N where
  long : 0 < H.card
  tall : 0 < P.card
  dim : P.card+H.card+1 = N
  volume : mass P + N = n + mass (range (P.card+1))

def Tail (G : Finset ℕ) (n : ℕ) :=
  ∀ i ∈ G, i+3 ≤ n ∧ (n%2 = 0 → i+4 ≤ n)

variable {G P H : Finset ℕ} {N n x y : ℕ} {f : ℕ → ℕ}

theorem Frame.area (r : Frame P H N n) (a : Swap G P H N f) :
    Area (P.image f) N n (score H f) := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact (a.pivot i hi).1.ne' e
  rw [card_image_of_injective _ a.inv.injective,a.balance,r.volume]

theorem Frame.gains (r : Frame P H N n) (a : Swap G P H N f) (sem : Closed G)
    (tail : ∀ i ∈ G, i+2 ≤ n)
    (count : (offsets G (score H f) n).card ≤
      (fromTop G H N f).card + (fromSide G P f).card + if N ∈ G then 0 else 1) :
    SpanData G (offsets G (score H f) n) (fromTop G H N f) (fromSide G P f)
      N (n-score H f) := by
  let t := score H f
  have dim := r.dim
  have tall := r.tall
  have wide := r.long
  have area := r.area a
  have init : t+N ≤ n := area.base
  have num := card_image_of_injective P a.inv.injective
  have inT {i} (lo : 0 < i) (hi : i ≤ n-t) (ok : t+i ∉ G) :
      i ∈ offsets G t n := mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,ok⟩
  have tailOk (i : ℕ) (hi : i ≤ 1) : n-t-i ∈ offsets G t n := by
    refine inT (by omega) (by omega) ?_
    intro m
    have := tail _ m
    omega
  have no (i) (h : i ∈ fromTop G H N f) : N-i ∉ P.image f :=
    fun e => disjoint_left.mp a.disjoint e (a.top_cell h).2.2
  have both (i) (hi : i ∈ fromTop G H N f) (j) (hj : j ∈ fromSide G P f) :
      0 < i+j ∧ i+j ≤ n-t := by
    obtain ⟨pos,lt,_⟩ := a.top_cell hi
    have h := area.pair (show 0 < N-i by omega) (no i hi) (a.side_cell hj).2.2
    change score H f + _ + _ ≤ _ at h
    unfold t
    omega
  change SpanData G (offsets G t n) _ _ N (n-t)
  refine ⟨⟨by omega,by omega⟩,tailOk 0 (by decide),tailOk 1 (by decide),
    fun i hi => mem_Icc.mp (mem_filter.mp hi).1,count,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨pos,lt,_⟩ := a.top_cell hi
    have h := area.row (show 0 < N-i by omega) (no i hi)
    have b : i+2 ≤ n-t := by unfold t; omega
    exact ⟨inT pos (by omega) (a.top_add sem hi),lt,b⟩
  · intro j hj
    obtain ⟨pos,lt,p⟩ := a.side_cell hj
    have h := area.column p
    have b : j+2 ≤ n-t := by unfold t; omega
    exact ⟨inT pos (by omega) (a.side_add sem hj),lt,b⟩
  · intro i hi j hj
    refine ⟨?_,(both i hi j hj).2⟩
    intro e
    exact no i hi (by rw [← e,Nat.add_sub_cancel_left]; exact (a.side_cell hj).2.2)
  · intro i hi j hj ui vj
    obtain ⟨pos,lt,_⟩ := a.top_cell hi
    have h := area.twice (show 0 < N-i by omega) (no _ hi) (a.side_cell hj).2.2
      (by rw [show N-i+1 = N-(i-1) by omega]; exact no _ ui) (a.side_cell vj).2.2
    unfold t
    omega
  · intro h
    exact inT (by omega) (by omega) (sem.add _ (a.good sem (Subset.rfl)) _ h)
  · intro i hi j hj miss
    obtain ⟨p,b⟩ := both i hi j hj
    have g : t+(i+j) ∈ G := by_contra fun no => miss (inT p b no)
    obtain ⟨c,e,l,k,onY,onX⟩ := a.missing sem hi hj g
    exact ⟨inT (by omega) (by omega) c,e,l,k,fun y hy ne =>
      inT (both i hi y hy).1 (both i hi y hy).2 (onY y hy ne),fun x hx ne =>
      inT (both x hx j hj).1 (both x hx j hj).2 (onX x hx ne)⟩
  intro k ok i hi low
  have pos := (mem_Icc.mp (mem_filter.mp hi).1).1
  exact inT (by omega) low (by rw [← add_assoc]; exact sem.add _ (mem_filter.mp hi).2 _ ok)

end HookAudit.Gaps
