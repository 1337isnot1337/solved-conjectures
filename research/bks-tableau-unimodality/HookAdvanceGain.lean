import HookAdvanceSwap

/-!
# Gains at opposite endpoints

Two gains add unless they use the same old edge. If the sum
is missing, their shared edge gives the displaced length.
-/

namespace HookAudit.Gaps
open Finset Moves

def fromTop (G H : Finset ℕ) (N : ℕ) (f : ℕ → ℕ) :=
  (H.filter fun b => N-b ∉ G).image fun b => N-f b

def fromSide (G P : Finset ℕ) (f : ℕ → ℕ) :=
  (P.filter fun p => p ∉ G).image f

variable {G P H : Finset ℕ} {N p b x y : ℕ} {f : ℕ → ℕ}

theorem Swap.top_cell (a : Swap G P H N f) (h : x ∈ fromTop G H N f) :
    0 < x ∧ x < N ∧ N-x ∈ H.image f := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have p := (mem_filter.mp hi).1
  obtain ⟨lo,up⟩ := a.hole _ p
  have := (a.vac _ p).1
  exact ⟨by omega,by omega,mem_image.mpr ⟨i,p,by omega⟩⟩

theorem Swap.side_cell (a : Swap G P H N f) (h : y ∈ fromSide G P f) :
    0 < y ∧ y < N ∧ y ∈ P.image f := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have p := (mem_filter.mp hi).1
  obtain ⟨lo,up⟩ := a.pivot _ p
  exact ⟨lo,up.trans_lt (a.piv _ p).2,mem_image.mpr ⟨i,p,rfl⟩⟩

private theorem side_score (a : Swap G P H N f) (hp : p ∈ P) {J : Finset ℕ}
    (sub : J ⊆ H) (keep : f p ∈ H → f p ∈ J) :
    score J f = score (J.erase (f p)) f + (p-f p) := by
  rcases a.right _ hp with e|e
  · have no : p ∉ J := fun h => disjoint_left.mp a.apart hp (sub h)
    rw [e,erase_eq_of_notMem no,Nat.sub_self,add_zero]
  have h := sum_erase_add J (fun i => f i-i) (keep e.1)
  rw [a.inv p] at h
  exact h.symm

theorem Swap.top_add (a : Swap G P H N f) (sem : Closed G) (h : x ∈ fromTop G H N f) :
    score H f + x ∉ G := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨m,e⟩ := mem_filter.mp hi
  have t := sem.add _ (a.good sem (erase_subset i H)) _ e
  have eq : score (H.erase i) f + (f i-i) = score H f :=
    sum_erase_add H (fun j => f j-j) m
  have l := a.hole _ m
  rwa [show score H f+(N-f i) = score (H.erase i) f + (N-i) by omega]

theorem Swap.side_add (a : Swap G P H N f) (sem : Closed G) (h : y ∈ fromSide G P f) :
    score H f + y ∉ G := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨m,e⟩ := mem_filter.mp hi
  have t := sem.add _ (a.good sem (erase_subset (f i) H)) _ e
  have eq := side_score a m (Subset.rfl) id
  have l := a.pivot _ m
  rwa [show score H f+f i = score (H.erase (f i)) f + i by omega]

private theorem both (a : Swap G P H N f) (sem : Closed G)
    (hb : b ∈ H) (ok : N-b ∉ G) (hp : p ∈ P) (good : p ∉ G) (ne : f p ≠ b) :
    score H f + (N-f b+f p) ∉ G := by
  have e : score (H.erase b) f + (f b-b) = score H f :=
    sum_erase_add H (fun j => f j-j) hb
  have d := side_score a hp (erase_subset b H) (fun h => mem_erase.mpr ⟨ne,h⟩)
  have l := a.hole _ hb
  have r := a.pivot _ hp
  have m := a.good sem ((erase_subset (f p) (H.erase b)).trans (erase_subset b H))
  have t := sem.add _ (sem.add _ m _ ok) _ good
  rwa [show score H f + (N-f b+f p) =
    score ((H.erase b).erase (f p)) f + (N-b) + p by omega]

theorem Swap.missing (a : Swap G P H N f) (sem : Closed G)
    (hx : x ∈ fromTop G H N f) (hy : y ∈ fromSide G P f)
    (bad : score H f + (x+y) ∈ G) :
    score H f + N ∉ G ∧ N ∈ G ∧ x+y < N ∧ N-(x+y) ∉ G ∧
    (∀ j ∈ fromSide G P f, j ≠ y → score H f + (x+j) ∉ G) ∧
    (∀ i ∈ fromTop G H N f, i ≠ x → score H f + (i+y) ∉ G) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨bi,ok⟩ := mem_filter.mp hi
  obtain ⟨pi,good⟩ := mem_filter.mp hp
  have e : f p = i := by
    by_contra ne
    exact both a sem bi ok pi good ne bad
  have r := (a.right _ pi).resolve_left fun g =>
    disjoint_left.mp a.apart pi (g ▸ (show f p ∈ H by rwa [e]))
  have l : f i = p := a.inv.eq_iff.mpr e.symm
  have low := a.piv _ pi
  have sub : score (H.erase i) f + (f i-i) = score H f :=
    sum_erase_add H (fun j => f j-j) bi
  have m := a.good sem (erase_subset i H)
  refine ⟨?_,?_,by omega,?_,?_,?_⟩
  · have t := sem.add _ (sem.add _ m _ ok) _ good
    rwa [show score H f + N = score (H.erase i) f + (N-i) + p by omega]
  · by_contra no
    have t := sem.add _ m N no
    exact t (by rwa [show score (H.erase i) f + N = score H f + (N-f i+f p) by omega])
  · rw [show N-(N-f i+f p) = p-f p by omega]
    exact r.2.2
  · intro j hj ne
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    obtain ⟨m',g⟩ := mem_filter.mp hq
    exact both a sem bi ok m' g (by rwa [← e])
  intro j hj ne
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  obtain ⟨m',g⟩ := mem_filter.mp hq
  exact both a sem m' g pi good (by intro z; exact ne (by rw [← z,e]))

end HookAudit.Gaps
