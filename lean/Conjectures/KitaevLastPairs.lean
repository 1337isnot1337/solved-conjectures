import Conjectures.KitaevLastRoute

/-! Nonalternation witnesses from the rows and the intermediate
vectors at full visits. -/

namespace KitaevTours.Last
open Finset Surplus SemiTransitive Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : SemiTransitive G} {X : Finset V} {w : List V} {x y i : V}

def Outside (D : SemiTransitive G) (X : Finset V) (h : V → ℕ) (w : List V) (i : V) :=
  ∃ t, Hit h w (level (row D X i) t)

theorem Outside.lift {h g : V → ℕ} {v : List V} (s : Outside D X h w i)
    (f : ∀ p, Hit h w p → Hit g v p) : Outside D X g v i := by
  obtain ⟨t,a⟩ := s
  exact ⟨t,f _ a⟩

local notation "O" => (fun _ : V => (0 : ℕ))

theorem Seen.adj (p : Seen D X O w y) (ne : x ≠ y) (alt : Alternates x y w) :
    G.Adj x y := by
  obtain ⟨t,first,last,_⟩ := p
  have h := first.spread last alt
  simp only [point,level,high,D.costs.diag] at h
  have := bound D y x
  exact (D.pair_iff _ _ ne).mp ((D.costs.pair _ _ ne).resolve_right (by omega))

theorem outside_adj (p : Outside D X O w x) (q : Outside D X O w y)
    (nx : x ∉ X) (ny : y ∉ X) (ne : x ≠ y) (alt : Alternates x y w) : G.Adj x y := by
  obtain ⟨t,first⟩ := p
  obtain ⟨s,last⟩ := q
  have h := last.spread first alt
  simp only [level,row_eq D nx,row_eq D ny,D.costs.diag] at h
  exact (D.pair_iff _ _ ne).mp ((D.costs.pair _ _ ne).resolve_right (by omega))

omit [DecidableEq V] in
private theorem mid_absent (D : SemiTransitive G) (X : Finset V) (n : x ≠ i)
    (e : ¬G.Adj x i) (k : ℕ) : during D X i k x = D.costs.c x i := by
  have no : ¬marked D X i k x := fun h => e h.1
  simp [during,mid,n,no]

theorem outside_cross (disj : Disjoint X (neighbors G X))
    (visits : ∀ i ∈ neighbors G X, Seen D X O w i)
    (hx : x ∈ X) (ny : y ∉ X) (hy : y ∉ neighbors G X)
    (q : Outside D X O w y) (alt : Alternates x y w) : False := by
  obtain ⟨t,hit⟩ := q
  rcases achieves D hx y with eq|⟨i,e,eq⟩
  · have init : Hit O w O := ⟨[],w,rfl,after_nil _⟩
    have h := hit.spread init alt
    simp only [level,eq,row_eq D ny,D.costs.diag] at h
    omega
  have hi := (mem_neighbors (X:=X)).mpr ⟨x,hx,e⟩
  obtain ⟨s,_,_,inside,_⟩ := visits i hi
  have h := hit.spread (inside 1 (by omega)) alt
  have yi : y ≠ i := fun a => hy (a ▸ hi)
  have nx := disjoint_left.mp disj hx
  have ex : during D X i 1 x = D.costs.c x i := by
    rw [during_eq D nx e,priority,ite_eq_left hx]
    split_ifs <;> omega
  have ey : during D X i 1 y + D.costs.c i y = 2 := by
    by_cases edge : G.Adj y i
    · have := (D.pair_iff _ _ yi).mpr edge
      rw [during_eq D hy edge,priority,ite_eq_right ny,ite_eq_left (by decide : 0 < 1)]
      omega
    rw [mid_absent D X yi edge]
    exact missing D yi edge
  simp only [level,eq,ex,row_eq D ny,D.costs.diag] at h
  omega

theorem comparable (disj : Disjoint X (neighbors G X))
    (visits : ∀ i ∈ neighbors G X, Seen D X O w i)
    (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) (r : D.Reach x y)
    (alt : Alternates x y w) : False := by
  obtain ⟨i,xi,iy,e⟩ := penultimate r ne
  have hi := (mem_neighbors (X:=X)).mpr ⟨y,hy,e.symm⟩
  have ni : x ≠ i := fun a => disjoint_left.mp disj hx (a ▸ hi)
  obtain ⟨s,_,_,inside,_⟩ := visits i hi
  have init : Hit O w O := ⟨[],w,rfl,after_nil _⟩
  have h := (inside 2 (by omega)).spread init alt
  have a := zero.mpr xi
  have b := zero.mpr iy
  have ex : during D X i 2 x = 2 := by
    by_cases edge : G.Adj x i
    · have := (D.pair_iff _ _ ni).mpr edge
      have l : D.costs.c x i = 1 := by omega
      rw [during_eq D (disjoint_left.mp disj hx) edge,priority,ite_eq_left hx,ite_eq_left l]
      simp [l]
    rw [mid_absent D X ni edge]
    have := missing D ni edge
    omega
  have ey : during D X i 2 y = 0 := by
    rw [during_eq D (disjoint_left.mp disj hy) e.symm,priority,ite_eq_left hy,b]
    split_ifs <;> omega
  simp only [level,ex,ey] at h
  omega

theorem ahead (none : NoTwoTwo D X) (disj : Disjoint X (neighbors G X))
    (g : Group D X i x) (hy : y ∈ X) (no : ¬D.Reach y x)
    (seen : Seen D X O w i) : ∃ b, Hit O w b ∧ b y < b x := by
  obtain ⟨s,_,_,inside,afterwards⟩ := seen
  by_cases cond : Group D X i y → number D X x ≤ number D X y
  · have le := post_other none disj g hy no cond
    refine ⟨_,afterwards (number D X x + 1) (Nat.add_le_add_right (num_bound D X x) _),?_⟩
    simp only [level,post_self g]
    omega
  push Not at cond
  obtain ⟨p,lt⟩ := cond
  have small : priority D X i x < priority D X i y := by
    simp [priority,g.mem,hy,zero.mpr p.reach,zero.mpr g.reach]
    have := num_bound D X x
    omega
  have upper : priority D X i y ≤ capacity V+3 := by
    unfold priority
    split_ifs <;> omega
  refine ⟨_,inside _ upper,?_⟩
  simp only [level,during_eq D (disjoint_left.mp disj g.mem) (g.adj disj).symm,
    during_eq D (disjoint_left.mp disj hy) (p.adj disj).symm,ite_eq_left small,
    ite_eq_right (lt_irrefl _),zero.mpr p.reach,zero.mpr g.reach]
  omega

end
end KitaevTours.Last
