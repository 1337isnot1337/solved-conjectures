import HookRuns

/-! # The strict inequality with the longer direction first -/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

/-- A positive row strictly shorter than the first one. -/
def Unequal (a : Shape) := ∃ i, 0 < width a i ∧ width a i < width a 0

private theorem split (L : ℕ) (u : Shape) (shape : (L::u).Pairwise (· ≥ ·)) :
    ∃ m t, 0 < m ∧ L::u = slab m L t ∧ ∀ x ∈ t, x < L := by
  induction u with
  | nil => exact ⟨1,[],by decide,rfl,by simp⟩
  | cons y u ih =>
    obtain ⟨p,k⟩ := List.pairwise_cons.mp shape
    have : y ≤ L := p y List.mem_cons_self
    rcases this.eq_or_lt with rfl|lt
    · obtain ⟨m,t,_,e,q⟩ := ih k
      refine ⟨m+1,t,by omega,?_,q⟩
      rw [start,← e]
    refine ⟨1,y::u,by decide,rfl,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|m
    · exact lt
    exact ((List.pairwise_cons.mp k).1 x m).trans_lt lt

private theorem rectangle {m L : ℕ} : ¬ Unequal (List.replicate m L) := by
  rintro ⟨i,k,h⟩
  by_cases x : i < m
  · have z : 0 < m := by omega
    simp [width,x,z] at h
  simp [width,x] at k

private theorem pad {t : Shape} (v : ∀ x ∈ t, 0 < x) (ne : t ≠ []) :
    0 < t.sum := by
  cases t with
  | nil => contradiction
  | cons x t =>
    have := v _ List.mem_cons_self
    rw [List.sum_cons]
    omega

theorem wide {a : Shape} (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (unequal : Unequal a) (orient : a.length ≤ width a 0)
    {G : Finset ℕ} (sem : Closed G) (non : G.Nonempty) (seven : 7 ≤ a.sum)
    (top : ∀ g ∈ G, 2*g ≤ a.sum) : G.card < tally G a := by
  let P := G.max' non
  have mem : P ∈ G := max'_mem _ _
  have bound : ∀ g ∈ G, g ≤ P := fun g m => le_max' _ g m
  have big := top P mem
  by_contra! bad
  cases a with
  | nil => simp at seven
  | cons L u =>
    change (L::u).length ≤ L at orient
    obtain ⟨m,t,k,e,q⟩ := split L u shape
    rw [e] at shape pos unequal orient bad big seven
    have ne : t ≠ [] := by
      rintro rfl
      exact rectangle (by simpa [slab] using unequal)
    have h : 0 < t.sum := pad (fun x hx => pos _ (List.mem_append.mpr (Or.inr hx))) ne
    rw [size] at big seven
    simp only [slab,List.length_append,List.length_replicate] at orient
    obtain ⟨low,hi⟩ := limit_run shape q h orient k sem mem bound big bad
    rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
    · change tally G (L::t) ≤ _ at bad
      change (L::t).Pairwise _ at shape
      exact (single (List.pairwise_cons.mp shape).2 h sem mem bound low
        (by omega : 2*P ≤ L+t.sum) (by omega)).not_ge bad
    change tally G (L::L::t) ≤ _ at bad
    change (L::L::t).Pairwise _ at shape
    exact (double (List.pairwise_cons.mp shape).2 h q (by omega) sem mem bound low
      (by omega)).not_ge bad

end HookAudit.Gaps
