import Conjectures.KitaevLastPairs

/-! Start the word by advancing each independent source once. Choose
the order of these moves after the rest of the route is known. -/

namespace KitaevTours.Last
open Finset Surplus SemiTransitive Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {X A : Finset V} {w : List V}

private theorem prefix_exists (cover : ∀ x ∈ A, x ∈ w) :
    ∃ p : List V, (∀ x, p.count x = if x ∈ A then 1 else 0) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬Alternates x y (p ++ w) := by
  induction w generalizing A with
  | nil =>
    have no (x) : x ∉ A := fun h => List.not_mem_nil (cover x h)
    exact ⟨[],by simp [no],fun x hx => (no x hx).elim⟩
  | cons v vs ih =>
    have sub (x) (hx : x ∈ A.erase v) : x ∈ vs :=
      (List.mem_cons.mp (cover x (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    obtain ⟨p,cnt,fail⟩ := ih sub
    refine ⟨p ++ if v ∈ A then [v] else [],?_,?_⟩
    · intro x
      by_cases e : x = v
      · subst x
        by_cases h : v ∈ A <;> simp [cnt,h]
      by_cases h : v ∈ A <;> simp [cnt,h,e,Ne.symm e]
    intro x hx y hy ne alt
    by_cases xv : x = v
    · subst v
      have h := (alt p [x,x] vs (by simp [hx])).1
      simp [ne] at h
    by_cases yv : y = v
    · subst v
      have h := (alt p [y,y] vs (by simp [hy])).2
      simp [ne.symm] at h
    let f (z : V) := decide (z ≠ v)
    have fx : f x := by simp [f,xv]
    have fy : f y := by simp [f,yv]
    apply fail x (mem_erase.mpr ⟨xv,hx⟩) y (mem_erase.mpr ⟨yv,hy⟩) ne
    rw [← alternates_filter f fx fy]
    have h := (alternates_filter f fx fy).mpr alt
    by_cases hv : v ∈ A <;> simpa [f,hv] using h

def initial (D : SemiTransitive G) (X : Finset V) (x : V) :=
  if x ∈ X ∧ Source D x then 1 else 0

omit [DecidableEq V] in
theorem source_cost {x y : V} (hx : Source D x) (ne : x ≠ y) :
    1 ≤ D.costs.c x y :=
  Nat.one_le_iff_ne_zero.mpr fun e => ne (hx y (zero.mp e)).symm

theorem initial_legal (D : SemiTransitive G) (X : Finset V) : Legal D (initial D X) := by
  intro x y e
  rw [initial]
  split
  · next h => have := source_cost h.2 e.ne; omega
  exact Nat.zero_le _

variable [Fintype V]

omit [Fintype V] in
theorem initial_le (D : SemiTransitive G) {i : V} (hi : i ∉ X) (x : V) :
    initial D X x ≤ D.costs.c x i := by
  rw [initial]
  split
  · next h => exact source_cost h.2 (fun e => hi (e ▸ h.1))
  exact Nat.zero_le _

omit [Fintype V] in
private theorem seed_route (D : SemiTransitive G) (X : Finset V) {p : List V}
    (cnt : ∀ x, p.count x = initial D X x) :
    Route D (fun _ => 0) (initial D X) p := by
  refine ⟨funext (fun x => by simp [after,cnt]),?_⟩
  intro s r h x y e
  have low := cnt x
  rw [h,List.count_append,initial] at low
  simp only [after,zero_add]
  split at low
  · next a => have := source_cost a.2 e.ne; omega
  omega

theorem finish (none : NoTwoTwo D X) (dj : Disjoint X (neighbors G X))
    {k : ℕ} (large : 2 ≤ k)
    (walk : Route D (initial D X) (fun _ => k) w)
    (full : ∀ i ∈ neighbors G X, Seen D X (initial D X) w i)
    (part : ∀ i ∉ X, i ∉ neighbors G X → Outside D X (initial D X) w i) :
    ∃ out : List V, (∀ x, out.count x = k) ∧ Represents G out := by
  let A := X.filter (Source D)
  have cover (x) (hx : x ∈ A) : x ∈ w := by
    have h := congrFun walk.1 x
    have src := mem_filter.mp hx
    simp only [after,initial,ite_eq_left src] at h
    exact List.count_pos_iff.mp (by omega)
  obtain ⟨p,cnt,fail⟩ := prefix_exists cover
  have c (x) : p.count x = initial D X x := by simp [cnt,initial,A]
  have start := seed_route D X c
  have all := start.join walk
  let out := p ++ w
  let O : V → ℕ := fun _ => 0
  have seen (i) (hi : i ∈ neighbors G X) : Seen D X O out i :=
    (full i hi).lift (fun _ h => h.right start.1)
  have other (i) (n : i ∉ X) (hi : i ∉ neighbors G X) : Outside D X O out i :=
    (part i n hi).lift (fun _ h => h.right start.1)
  have copies (x : V) : out.count x = k := by simpa [after,out] using congrFun all.1 x
  have win (x y) (hx : x ∈ X) (hy : y ∈ X) (no : ¬D.Reach y x)
      (alt : Alternates x y out) : ∃ b, Hit O out b ∧ b y < b x := by
    by_cases s : Source D x
    · have ns : ¬Source D y := fun ny =>
        fail x (mem_filter.mpr ⟨hx,s⟩) y (mem_filter.mpr ⟨hy,ny⟩)
          (fun e => no (e ▸ Relation.ReflTransGen.refl)) alt
      exact ⟨initial D X,⟨p,w,rfl,start.1⟩,by simp [initial,hx,hy,s,ns]⟩
    obtain ⟨i,g⟩ := group_of hx s
    exact ahead none dj g hy no (seen i g.label)
  refine ⟨out,copies,fun x => List.count_pos_iff.mp (by rw [copies];omega),?_⟩
  intro x y ne
  rw [← alternates_iff ne]
  refine ⟨fun alt => ?_,fun e => all.edge e⟩
  have rev : Alternates y x out := fun a b c' e => (alt a b c' e).symm
  by_cases sx : x ∈ neighbors G X
  · exact ((seen x sx).adj ne.symm rev).symm
  by_cases sy : y ∈ neighbors G X
  · exact (seen y sy).adj ne alt
  by_cases hx : x ∈ X
  · by_cases hy : y ∈ X
    · by_cases r : D.Reach x y
      · exact (comparable dj seen hx hy ne r alt).elim
      by_cases r' : D.Reach y x
      · exact (comparable dj seen hy hx ne.symm r' rev).elim
      obtain ⟨g,a,hg⟩ := win x y hx hy r' alt
      obtain ⟨f,b,hf⟩ := win y x hy hx r rev
      have := a.spread b alt
      omega
    exact (outside_cross dj seen hx hy sy (other y hy sy) alt).elim
  by_cases hy : y ∈ X
  · exact (outside_cross dj seen hy hx sx (other x hx sx) rev).elim
  exact outside_adj (other x hx sx) (other y hy sy) hx hy ne alt

end
end KitaevTours.Last
