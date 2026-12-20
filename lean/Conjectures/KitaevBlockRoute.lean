import Conjectures.KitaevBlocks

/-! Concatenate the full visits and the cut tours. The level at the
next entry is the sum of the preceding block costs. -/

namespace KitaevTours.Last
open Finset Surplus Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X : Finset V} {i : V} {h g : V → ℕ} {w v : List V}

private theorem path (D : SemiTransitive G) (X : Finset V) (a b : V) (vs : List V) (t : ℕ) :
    ∃ w, Route D (level (row D X a) t) (level (row D X b) (t+D.costs.cost a b vs)) w ∧
      ∀ y ∈ (a :: vs) ++ [b], Outside D X (level (row D X a) t) w y := by
  induction vs generalizing a t with
  | nil =>
    obtain ⟨p,hp⟩ := interpolate ((row_legal D X a).level t)
      ((row_legal D X b).level (t+D.costs.c b a)) (by
        intro x
        have := row_next D X a b x
        unfold level
        omega)
    refine ⟨p,hp,?_⟩
    intro y hy
    simp at hy
    rcases hy with rfl|rfl
    · exact ⟨t,[],p,rfl,after_nil _⟩
    exact ⟨_,Hit.end_of hp.1⟩
  | cons z vs ih =>
    obtain ⟨p,hp⟩ := interpolate ((row_legal D X a).level t)
      ((row_legal D X z).level (t+D.costs.c z a)) (by
        intro x
        have := row_next D X a z x
        unfold level
        omega)
    obtain ⟨q,hq,all⟩ := ih z (t+D.costs.c z a)
    rw [Costs.cost,← add_assoc]
    refine ⟨_,hp.join hq,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|h'
    · exact ⟨t,[],_,rfl,after_nil _⟩
    exact (all y h').lift (fun _ h => h.right hp.1)

namespace Block

def Covered (D : SemiTransitive G) (X : Finset V) (h : V → ℕ) (w : List V) : Block V → Prop
  | full i => Seen D X h w i
  | path c => ∀ x ∈ c.nodes, Outside D X h w x

theorem Covered.lift {b : Block V} (p : Covered D X h w b)
    (f : ∀ u, Hit h w u → Hit g v u) : Covered D X g v b := by
  cases b with
  | full i => exact Seen.lift p f
  | path c => exact fun x hx => Outside.lift (p x hx) f

theorem run (D : SemiTransitive G) (X : Finset V) (b : Block V) (t : ℕ) :
    ∃ w, Route D (entry D X t b) (exit D X t b) w ∧ Covered D X (entry D X t b) w b := by
  cases b with
  | full i => exact visit D X i t
  | path c => exact Last.path D X c.first c.last c.rest t

def bill (D : SemiTransitive G) (bs : List (Block V)) := (bs.map (pay D)).sum

theorem assemble (dj : Disjoint X (neighbors G X)) (b : Block V) (bs : List (Block V))
    (ok : ∀ c ∈ b :: bs, Valid D X c) (fit : (b :: bs).IsChain (Fits D X))
    (t k : ℕ) (room : t + bill D (b::bs) + 1 ≤ k)
    (start : Legal D h) (le : ∀ x, h x ≤ entry D X t b x) :
    ∃ out, Route D h (fun _ => k) out ∧ ∀ c ∈ b :: bs, Covered D X h out c := by
  induction bs generalizing b h t with
  | nil =>
    obtain ⟨p,hp⟩ := interpolate start (entry_legal D X t b) le
    obtain ⟨q,hq,seen⟩ := run D X b t
    have endlegal := hq.2 q [] (by simp)
    rw [hq.1] at endlegal
    simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at room
    obtain ⟨r,hr⟩ := interpolate endlegal (constant D k)
      (fun x => (exit_bound (ok _ List.mem_cons_self) t x).trans room)
    refine ⟨_,(hp.join hq).join hr,fun c hc => ?_⟩
    rw [List.mem_singleton.mp hc]
    exact seen.lift (fun _ hit => (hit.right hp.1).left r)
  | cons c cs ih =>
    obtain ⟨p,hp⟩ := interpolate start (entry_legal D X t b) le
    obtain ⟨q,hq,seen⟩ := run D X b t
    have endlegal := hq.2 q [] (by simp)
    rw [hq.1] at endlegal
    have later (x) (hx : x ∈ c :: cs) := ok x (List.mem_cons_of_mem _ hx)
    obtain ⟨adj,tail⟩ := List.isChain_cons_cons.mp fit
    have space : t + pay D b + bill D (c::cs) + 1 ≤ k := by
      change t + (pay D b + bill D (c::cs)) + 1 ≤ k at room
      omega
    obtain ⟨r,hr,rest⟩ := ih c later tail (t+pay D b) space endlegal
      (link dj (ok b List.mem_cons_self) (later c List.mem_cons_self) adj t)
    refine ⟨_,(hp.join hq).join hr,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact seen.lift (fun _ hit => (hit.right hp.1).left r)
    exact (rest x hx).lift (fun _ hit => hit.right (hp.join hq).1)

theorem word (none : NoTwoTwo D X) (dj : Disjoint X (neighbors G X))
    (b : Block V) (bs : List (Block V)) (ok : ∀ c ∈ b :: bs, Valid D X c)
    (fit : (b :: bs).IsChain (Fits D X)) (inside : ∀ i ∈ neighbors G X, full i ∈ b :: bs)
    (outside : ∀ x ∉ X, x ∉ neighbors G X → ∃ c : Chunk V, path c ∈ b :: bs ∧ x ∈ c.nodes)
    (k : ℕ) (large : 2 ≤ k) (room : bill D (b::bs)+1 ≤ k) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  have n := valid_head dj (ok b List.mem_cons_self)
  obtain ⟨w,walk,all⟩ := assemble dj b bs ok fit 0 k (by omega) (initial_legal D X)
    (fun x => (initial_le D n x).trans (entry_ge D X 0 b x))
  refine finish none dj large walk (fun i hi => all _ (inside i hi)) ?_
  intro x hx h
  obtain ⟨c,hc,mem⟩ := outside x hx h
  exact (all _ hc : Covered D X (initial D X) w (path c)) x mem

end Block
end
end KitaevTours.Last
