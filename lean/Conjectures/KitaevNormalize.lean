import Conjectures.KitaevTreeTour

/-!
# Normalization for the open-list proof of Kitaev's bound

After the independent letters become sources, a second shift ensures
that every other vertex has a zero-cost step to their neighborhood.
Rebuild the rows and columns of the sources using the downward closures
of their neighborhoods. This leaves tour prices on the complement fixed.
-/

namespace KitaevTours.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D E K : Costs V} {A : Finset V} {a x y : V}

/-- In the zero-cost order, x is below some neighbor of a. -/
def Below (G : SimpleGraph V) (K : Costs V) (a x : V) : Prop :=
  ∃ w, G.Adj a w ∧ K.c w x = 0

private theorem below_of_adj (K : Costs V) (h : G.Adj a x) : Below G K a x :=
  ⟨x,h,K.diag x⟩

private theorem Below.down (h : Below G K a x) (e : K.c x y = 0) : Below G K a y := by
  obtain ⟨w,hw,z⟩ := h
  exact ⟨w,hw,by have := K.tri w x y; omega⟩

private def incoming (G : SimpleGraph V) (K : Costs V) (a x : V) : ℕ :=
  if Below G K a x then 1 else 2

private def outgoing (G : SimpleGraph V) (K : Costs V) (a x : V) : ℕ :=
  if G.Adj a x then 0 else if Below G K a x then 1 else 0

private theorem in_bounds (G : SimpleGraph V) (K : Costs V) (a x : V) :
    1 ≤ incoming G K a x ∧ incoming G K a x ≤ 2 := by
  unfold incoming
  split <;> decide

private theorem out_bound (G : SimpleGraph V) (K : Costs V) (a x : V) :
    outgoing G K a x ≤ 1 := by
  unfold outgoing
  split_ifs <;> decide

private theorem in_triangle (G : SimpleGraph V) (K : Costs V) (a x y : V) :
    incoming G K a y ≤ incoming G K a x + K.c x y := by
  by_cases hz : K.c x y = 0
  · by_cases b : Below G K a x
    · simp [incoming,b,b.down hz]
    have := in_bounds G K a y
    rw [show incoming G K a x = 2 from ite_eq_right b]
    omega
  have := in_bounds G K a y
  have := in_bounds G K a x
  omega

/-- Properties needed only on the complement of A when restoring the
source rows. A zero-cost interval between two neighbors stays in the
neighborhood, and all pairs of neighbors have cost at most one. -/
private structure Restore (G : SimpleGraph V) (A : Finset V) (K : Costs V) : Prop where
  graph : ∀ x y, x ≠ y → (K.c x y + K.c y x = 1 ↔ G.Adj x y)
  independent : ∀ a ∈ A, ∀ b ∈ A, ¬G.Adj a b
  close : ∀ a ∈ A, ∀ u w, G.Adj a u → G.Adj a w → K.c w u ≤ 1
  interval : ∀ a ∈ A, ∀ v ∉ A, ∀ u w, G.Adj a u → G.Adj a w →
    K.c v u = 0 → K.c w v = 0 → G.Adj a v

namespace Restore

private theorem out_triangle (h : Restore G A K) (ha : a ∈ A) (hx : x ∉ A) (y : V) :
    outgoing G K a x ≤ K.c x y + outgoing G K a y := by
  by_cases hz : K.c x y = 0
  · by_cases hx' : G.Adj a x
    · simp [outgoing,hx']
    by_cases b : Below G K a x
    · have hy : ¬G.Adj a y := by
        obtain ⟨w,hw,zero⟩ := b
        exact fun e => hx' (h.interval a ha x hx y w e hw hz zero)
      simp [outgoing,hx',hy,b,b.down hz]
    simp [outgoing,hx',b]
  have := out_bound G K a x
  omega

private theorem through (h : Restore G A K) (ha : a ∈ A) (x y : V) :
    K.c x y ≤ outgoing G K a x + incoming G K a y := by
  by_cases ne : x = y
  · subst y
    rw [K.diag]
    exact Nat.zero_le _
  have pair := K.pair x y ne
  by_cases b : Below G K a y
  · have low := in_bounds G K a y
    by_cases e : G.Adj a x
    · obtain ⟨w,hw,hz⟩ := b
      have := h.close a ha w x hw e
      have := K.tri x w y
      omega
    by_cases bx : Below G K a x
    · rw [outgoing,ite_eq_right e,ite_eq_left bx]
      omega
    have hne : K.c y x ≠ 0 := fun hz => bx (b.down hz)
    omega
  rw [incoming,ite_eq_right b]
  omega

private def entry (G : SimpleGraph V) (A : Finset V) (K : Costs V) (x y : V) : ℕ :=
  if x ∈ A then
    if y ∈ A then if x = y then 0 else 1 else incoming G K x y
  else if y ∈ A then outgoing G K y x else K.c x y

private theorem triangle (h : Restore G A K) (x y z : V) :
    entry G A K x z ≤ entry G A K x y + entry G A K y z := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
    simp only [entry,hx,hy,hz,ite_true,ite_false]
  · split_ifs <;> grind
  · by_cases ne : x = y
    · subst y
      simp
    rw [ite_eq_right ne]
    have := in_bounds G K x z
    have := in_bounds G K y z
    omega
  · have := in_bounds G K x y
    split <;> omega
  · exact in_triangle G K x y z
  · by_cases ne : y = z
    · subst z
      simp
    rw [ite_eq_right ne]
    have := out_bound G K z x
    omega
  · exact h.through hy x z
  · exact h.out_triangle hz hx y
  exact K.tri x y z

private theorem pair (h : Restore G A K) (x y : V) (ne : x ≠ y) :
    entry G A K x y + entry G A K y x = if G.Adj x y then 1 else 2 := by
  have sym : G.Adj y x ↔ G.Adj x y := ⟨fun e => e.symm,fun e => e.symm⟩
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [entry,hx,hy,ne,ne.symm,h.independent x hx y hy]
  · by_cases e : G.Adj x y
    · simp [entry,hx,hy,e,incoming,outgoing,below_of_adj K e]
    simp only [entry,hx,hy,e,ite_true,ite_false,incoming,outgoing]
    split <;> rfl
  · by_cases e : G.Adj x y
    · simp [entry,hx,hy,e,e.symm,incoming,outgoing,below_of_adj K e.symm]
    simp only [entry,hx,hy,sym,e,ite_true,ite_false,incoming,outgoing]
    split <;> rfl
  simp only [entry,hx,hy,ite_false]
  split
  · next e => exact (h.graph x y ne).mpr e
  next e => exact (K.pair x y ne).resolve_left (fun he => e ((h.graph x y ne).mp he))

private def matrix (h : Restore G A K) : Costs V where
  c := entry G A K
  diag x := by by_cases hx : x ∈ A <;> simp [entry,hx,K.diag]
  tri := h.triangle
  pair x y ne := by rw [h.pair x y ne]; split <;> simp

private theorem away (h : Restore G A K) (hx : x ∉ A) (hy : y ∉ A) :
    h.matrix.c x y = K.c x y := by
  simp [matrix,entry,hx,hy]

private theorem tour (h : Restore G A K) (T : Tour V) (sub : ∀ x ∈ T.nodes, x ∉ A) :
    T.price h.matrix = T.price K := by
  have walk (x z) (vs : List V) (hx : x ∉ A) (hz : z ∉ A) (hv : ∀ v ∈ vs, v ∉ A) :
      h.matrix.cost x z vs = K.cost x z vs := by
    induction vs generalizing x with
    | nil => exact h.away hz hx
    | cons v vs ih =>
      have nv := hv v List.mem_cons_self
      rw [Costs.cost,Costs.cost,h.away nv hx,ih _ nv (fun w hw => hv w (List.mem_cons_of_mem _ hw))]
  have nr := sub _ List.mem_cons_self
  exact walk T.root T.root T.tail nr nr fun v hv => sub v (List.mem_cons_of_mem _ hv)

end Restore

variable [Fintype V]

/-- The normalized costs have a zero-cost step to S from every vertex
outside A. The price of each tour outside A is unchanged. -/
structure Normalized (G : SimpleGraph V) (A : Finset V) (D F : Costs V) : Prop where
  graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y)
  tours : ∀ T : Tour V, (∀ x ∈ T.nodes, x ∉ A) → T.price F = T.price D
  exit : ∀ x ∉ A, ∃ w ∈ neighbors G A, F.c w x = 0
  between : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → F.c b a = 1
  source : ∀ a ∈ A, ∀ x, G.Adj a x → F.c x a = 0
  adjusted : ∀ a ∈ A, ∀ x ∉ A, F.c a x = if Below G F a x then 1 else 2

private theorem restore_shift (h : SourceMatrix G A D E) (ne : (neighbors G A).Nonempty) :
    ∃ K : Costs V, Restore G A K ∧ (∀ U : Tour V, U.price K = U.price D) ∧
      ∀ v, ∃ w ∈ neighbors G A, K.c w v = 0 := by
  choose p hp low using fun v => (neighbors G A).exists_min_image (fun w => E.c w v) ne
  let m (v) := E.c (p v) v
  have zero (w) (hw : w ∈ neighbors G A) : m w = 0 := by
    have he : m w ≤ E.c w w := low w w hw
    rw [E.diag] at he
    omega
  have legal (x y) : 0 ≤ (E.c x y : ℤ) - (m y : ℤ) + (m x : ℤ) := by
    have hlow : m y ≤ E.c (p x) y := low y (p x) (hp x)
    have ht : E.c (p x) y ≤ m x + E.c x y := E.tri _ _ _
    omega
  obtain ⟨K,cost,pair,tours⟩ := shift_matrix E (fun v => m v) legal
  have eq (x y) : K.c x y + m y = E.c x y + m x := by
    have := cost x y
    omega
  have zw {a w} (ha : a ∈ A) (e : G.Adj a w) : m w = 0 :=
    zero w (mem_neighbors.mpr ⟨a,ha,e⟩)
  have neighbor {a w} (ha : a ∈ A) (e : G.Adj a w) : E.c a w = 1 := by
    have := (h.graph _ _ e.ne).mpr e
    have := h.outgoing _ ha _ e
    omega
  refine ⟨K,?_,fun U => (tours U).trans (h.tours U),?_⟩
  · constructor
    · intro x y hxy
      rw [pair,h.graph x y hxy]
    · intro a ha b hb e
      have := h.between a ha b hb e.ne
      have := h.outgoing a ha b e
      omega
    · intro a ha u w eu ew
      have := eq w u
      have := zw ha eu
      have := zw ha ew
      have := E.tri w a u
      have := h.outgoing a ha w ew
      have := neighbor ha eu
      omega
    intro a ha v hv u w eu ew uv vw
    have av : a ≠ v := fun e => hv (e ▸ ha)
    apply (h.graph a v av).mp
    have := eq v u
    have := eq w v
    have := zw ha eu
    have := h.outgoing a ha u eu
    have := neighbor ha ew
    have := E.tri v u a
    have := E.tri a w v
    have := h.incoming a ha v av
    omega
  intro v
  refine ⟨p v,hp v,?_⟩
  have he : K.c (p v) v + m v = m v + m (p v) := eq (p v) v
  have := zero _ (hp v)
  omega

theorem SourceMatrix.normalize (h : SourceMatrix G A D E) (ne : (neighbors G A).Nonempty) :
    ∃ F : Costs V, Normalized G A D F := by
  obtain ⟨K,r,tours,exit⟩ := restore_shift h ne
  have outside {x} (hx : x ∈ neighbors G A) : x ∉ A := by
    obtain ⟨a,ha,e⟩ := mem_neighbors.mp hx
    exact fun h' => r.independent a ha x h' e
  refine ⟨r.matrix,?_,fun T sub => (r.tour T sub).trans (tours T),?_,?_,?_,?_⟩
  · intro x y hxy
    change Restore.entry G A K x y + Restore.entry G A K y x = 1 ↔ G.Adj x y
    rw [r.pair x y hxy]
    by_cases e : G.Adj x y <;> simp [e]
  · intro x hx
    obtain ⟨w,hw,hz⟩ := exit x
    exact ⟨w,hw,(r.away (outside hw) hx).trans hz⟩
  · intro a ha b hb ne'
    simp [Restore.matrix,Restore.entry,ha,hb,ne'.symm]
  · intro a ha x e
    have hx := outside (mem_neighbors.mpr ⟨a,ha,e⟩)
    simp [Restore.matrix,Restore.entry,ha,hx,Surplus.outgoing,e]
  intro a ha x hx
  have same : Below G r.matrix a x ↔ Below G K a x := by
    constructor
    · rintro ⟨w,e,hz⟩
      exact ⟨w,e,(r.away (outside (mem_neighbors.mpr ⟨a,ha,e⟩)) hx).symm.trans hz⟩
    rintro ⟨w,e,hz⟩
    exact ⟨w,e,(r.away (outside (mem_neighbors.mpr ⟨a,ha,e⟩)) hx).trans hz⟩
  simp only [same]
  simp [Restore.matrix,Restore.entry,ha,hx,Surplus.incoming]

/-- End the one-surplus reduction with the normalized matrix required
for the open-list word construction. -/
theorem Optimum.one_normalized [DecidableEq V] (h : Optimum G A)
    (one : A.card = (neighbors G A).card + 1) (ne : (neighbors G A).Nonempty)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    (∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out) ∨
    ∃ F : Costs V, Normalized G A D.costs F := by
  rcases h.one_sources one D hn with word|⟨_,hE⟩
  · exact .inl word
  exact .inr (hE.normalize ne)

end
end KitaevTours.Surplus
