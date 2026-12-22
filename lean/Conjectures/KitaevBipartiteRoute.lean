import Conjectures.KitaevBipartiteOrder
import Conjectures.KitaevOpenWord

/-!
# A cyclic sequence of bipartite rounds

In a round based at i, start with i a unit behind the other letters.
Advance the nonneighbors in A, then i, then the neighbors in A, then i.
The transition to the next round takes care of the other outside letters.
-/

namespace KitaevTours.Bipartite
open Finset Surplus Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D F : Costs V} {A : Finset V} {i j z x y : V}

structure Flat (G : SimpleGraph V) (A : Finset V) (D F : Costs V) : Prop extends Normalized G A D F where
  outside : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → F.c x y ≠ 0

omit [DecidableEq V] in
theorem Flat.independent (H : Flat G A D F) (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ A) :
    ¬ G.Adj a b := by
  intro e
  have := H.between a ha b hb e.ne
  have := H.source a ha b e
  omega

omit [DecidableEq V] in
private theorem Flat.missing (H : Flat G A D F) (hx : x ∈ A) (hi : i ∉ A)
    (e : ¬G.Adj x i) : F.c x i = 2 := by
  rw [H.adjusted x hx i hi]
  apply ite_eq_right
  rintro ⟨w,hw,zero⟩
  have nw : w ∉ A := fun h => H.independent x hx w h hw
  exact H.outside w nw i hi (fun h => e (h ▸ hw)) zero

def state (G : SimpleGraph V) (A : Finset V) (j i : V) (t k : ℕ) (x : V) : ℕ :=
  if x ∈ A then if turn G j i x < k then t+2 else t+1
  else if x = i then if k ≤ width V then t else if k ≤ 2*width V+1 then t+1 else t+2
  else t+1

def base (i : V) (t : ℕ) (x : V) := if x = i then t else t+1

theorem first (G : SimpleGraph V) (j : V) (hi : i ∉ A) (t : ℕ) :
    state G A j i t 0 = base i t := by
  funext x
  by_cases e : x = i
  · simp [state,base,e,hi]
  simp [state,base,e]

private theorem ordered (G : SimpleGraph V) (A : Finset V) (j i : V) (t k : ℕ) (x : V) :
    state G A j i t k x ≤ state G A j i t (k+1) x := by
  unfold state
  split_ifs <;> omega

private theorem legal (H : Flat G A D F) (hi : i ∉ A) (j : V) (t k : ℕ) :
    F.Legal (state G A j i t k) := by
  intro x y
  by_cases ne : x = y
  · subst y
    exact Nat.le_add_right _ _
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ A
    · rw [H.between y hy x hx (Ne.symm ne)]
      simp only [state,ite_eq_left hx,ite_eq_left hy]
      split_ifs <;> omega
    have pos : 1 ≤ F.c x y := by rw [H.adjusted x hx y hy]; split <;> decide
    by_cases e : y = i
    · subst y
      simp only [state,ite_eq_left hx,ite_eq_right hi,ite_true]
      by_cases edge : G.Adj x i
      · have := adjacent j edge
        split_ifs <;> omega
      have := H.missing hx hi edge
      split_ifs <;> omega
    simp only [state,ite_eq_left hx,ite_eq_right hy,ite_eq_right e]
    split <;> omega
  by_cases hy : y ∈ A
  · have := bound G j i y
    simp only [state,ite_eq_right hx,ite_eq_left hy]
    split_ifs <;> omega
  have := H.outside x hx y hy ne
  by_cases e : x = i
  · have n : y ≠ i := fun h => ne (e.trans h.symm)
    simp only [state,ite_eq_right hx,ite_eq_right hy,ite_eq_left e,ite_eq_right n]
    split_ifs <;> omega
  simp only [state,ite_eq_right hx,ite_eq_right hy,ite_eq_right e]
  split_ifs <;> omega

private theorem cuts (H : Flat G A D F) (hi : i ∉ A) (j : V) (t k : ℕ) :
    ∃ w, F.Walk (base i t) (state G A j i t k) w ∧
      ∀ m ≤ k, Hit (base i t) w (state G A j i t m) := by
  induction k with
  | zero =>
    have hl := legal H hi j t 0
    rw [first G j hi] at hl
    refine ⟨[],by simp [Walk,first G j hi,hl],?_⟩
    intro m hm
    rw [show m = 0 by omega,first G j hi]
    exact Hit.end_of (after_nil _)
  | succ k ih =>
    obtain ⟨w,hw,seen⟩ := ih
    obtain ⟨s,hs⟩ := F.walk (legal H hi j t k) (legal H hi j t (k+1)) (ordered G A j i t k)
    refine ⟨w ++ s,F.join hw hs,fun m hm => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl|lt
    · exact Hit.end_of (F.join hw hs).1
    exact (seen m (by omega)).left s

def Round (G : SimpleGraph V) (A : Finset V) (j : V) (h : V → ℕ) (w : List V) (i : V) :=
  ∃ t, ∀ k ≤ 2*width V+2, Hit h w (state G A j i t k)

theorem round (H : Flat G A D F) (hi : i ∉ A) (hz : z ∉ A) (ne : i ≠ z) (j : V) (t : ℕ) :
    ∃ w, F.Walk (base i t) (base z (t+1)) w ∧ Round G A j (base i t) w i := by
  obtain ⟨w,hw,seen⟩ := cuts H hi j t (2*width V+2)
  have hl := legal H hz j (t+1) 0
  rw [first G j hz] at hl
  have le (x : V) : state G A j i t (2*width V+2) x ≤ base z (t+1) x := by
    by_cases h : x = z
    · subst x
      simp [state,base,hz,ne.symm]
    simp only [state,base,ite_eq_right h]
    split_ifs <;> omega
  obtain ⟨s,hs⟩ := F.walk (legal H hi j t _) hl le
  exact ⟨w ++ s,F.join hw hs,t,fun k h => (seen k h).left s⟩

end
end KitaevTours.Bipartite
