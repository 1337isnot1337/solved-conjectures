import Conjectures.KitaevLastOrder
import Conjectures.KitaevBlockRoute

/-! Put a cut just before the first full visit that it can precede.
Equal positions are ordered by the exchange rule on pairs of cuts. -/

namespace KitaevTours.Last.Block
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X : Finset V} {i : V} {p : Chunk V} {b c : Block V}

def options (D : SemiTransitive G) (X : Finset V) (p : Chunk V) : Finset ℕ :=
  insert (capacity V + 1) (((neighbors G X).filter fun i =>
    D.costs.c i p.last ≤ p.weight D).image (number D univ))

def slot (D : SemiTransitive G) (X : Finset V) (p : Chunk V) : ℕ :=
  (options D X p).min' (insert_nonempty _ _)

theorem slot_le (hi : i ∈ neighbors G X) (good : D.costs.c i p.last ≤ p.weight D) :
    slot D X p ≤ number D univ i :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,good⟩,rfl⟩))

theorem slot_mem (h : slot D X p < capacity V + 1) :
    ∃ i ∈ neighbors G X, D.costs.c i p.last ≤ p.weight D ∧ number D univ i = slot D X p := by
  have m : slot D X p ∈ options D X p := min'_mem _ _
  obtain ⟨i,hi,e⟩ := mem_image.mp ((mem_insert.mp m).resolve_left h.ne)
  exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,e⟩

def key (D : SemiTransitive G) (X : Finset V) : Block V → ℕ
  | full i => 2 * number D univ i + 1
  | path p => 2 * slot D X p

theorem ceiling (D : SemiTransitive G) (X : Finset V) (b : Block V) :
    key D X b ≤ 2 * (capacity V + 1) := by
  cases b with
  | full i =>
    have := num_bound D univ i
    simp only [key]
    omega
  | path p =>
    have h : slot D X p ≤ capacity V + 1 := min'_le _ _ (mem_insert_self _ _)
    exact Nat.mul_le_mul_left 2 h

theorem at_full (e : key D X c = key D X (full i)) : c = full i := by
  cases c with
  | full j =>
    simp only [key] at e
    rw [unique D univ (show number D univ j = number D univ i by omega)]
  | path q =>
    simp only [key] at e
    omega

def Ready (D : SemiTransitive G) (X : Finset V) (b c : Block V) :=
  key D X b < key D X c ∨ key D X b = key D X c ∧ Fits D X b c

theorem Ready.le (h : Ready D X b c) : key D X b ≤ key D X c :=
  h.elim Nat.le_of_lt fun e => e.1.le

theorem adjacent (h : Ready D X b c)
    (gap : ∀ i ∈ neighbors G X, key D X (full i) ≤ key D X b ∨
      key D X c ≤ key D X (full i)) : Fits D X b c := by
  rcases h with lt|⟨_,fit⟩
  case inr => exact fit
  cases b with
  | full i =>
    intro a ha le reach
    cases c with
    | full j =>
      have r : number D univ j ≤ number D univ a := weak reach
      simp only [key] at lt
      omega
    | path q =>
      have r : D.costs.c a q.first = 0 := zero.mpr reach
      have ok := D.costs.tri a q.first q.last
      rw [r,zero_add] at ok
      have := slot_le (D:=D) (p:=q) ha ok
      simp only [key] at lt
      omega
  | path p =>
    have upper := ceiling D X c
    obtain ⟨j,hj,g,e⟩ := slot_mem (D:=D) (X:=X) (p:=p) (by
      simp only [key] at lt upper
      omega)
    have r := gap j hj
    have eq : key D X c = key D X (full j) := by
      simp only [key] at r lt ⊢
      omega
    rw [at_full eq]
    exact g

theorem first_le_all {bs : List (Block V)} (chain : (b::bs).IsChain (Ready D X))
    (hc : c ∈ b::bs) : key D X b ≤ key D X c := by
  induction bs generalizing b with
  | nil => rw [List.mem_singleton.mp hc]
  | cons a bs ih =>
    rcases List.mem_cons.mp hc with rfl|m
    · exact le_rfl
    obtain ⟨adj,tail⟩ := List.isChain_cons_cons.mp chain
    exact adj.le.trans (ih tail m)

theorem fit_chain {bs : List (Block V)} (chain : (b::bs).IsChain (Ready D X))
    (all : ∀ i ∈ neighbors G X,
      key D X (full i) ≤ key D X b ∨ full i ∈ b::bs) :
    (b::bs).IsChain (Fits D X) := by
  induction bs generalizing b with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨adj,tail⟩ := List.isChain_cons_cons.mp chain
    have step (i) (hi : i ∈ neighbors G X) :
        key D X (full i) ≤ key D X b ∨ full i ∈ c :: cs := by
      rcases all i hi with le|m
      · exact Or.inl le
      rcases List.mem_cons.mp m with e|h
      · exact Or.inl (le_of_eq (congrArg (key D X) e))
      exact Or.inr h
    exact List.isChain_cons_cons.mpr
      ⟨adjacent adj fun i hi => (step i hi).imp_right (first_le_all tail),
       ih tail fun i hi => (step i hi).imp_left fun le => le.trans adj.le⟩

end
end KitaevTours.Last.Block
