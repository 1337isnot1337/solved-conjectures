import Conjectures.KitaevObstruction

/-!
# Changing costs at the obstruction to an odd tour insertion

Use the potential c(p,v) + [v=p] for both origin changes at once, then
reassign only costs incident to y. In the directed formulas below, the
cost from v to w is D.c w v.
-/

namespace KitaevTours.Obstruction
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {D : Costs V} {p q x y z v w : V}

/-- The two conclusions about each neighbor of y needed for the change. -/
structure Corner (D : Costs V) (p y : V) : Prop where
  separate : p ≠ y
  nonedge : ¬ Link D p y
  neighbor : ∀ z, Link D y z →
    D.c y p + D.c z y - D.c z p = 1 ∧ ¬ Link D p z

namespace Corner

private def potential (D : Costs V) (p v : V) := D.c v p + if v = p then 1 else 0

private def shift (D : Costs V) (p v w : V) :=
  potential D p v + D.c w v - potential D p w

private theorem bounds (D : Costs V) (v w : V) : D.c w v + D.c v w ≤ 2 := by
  by_cases h : w = v
  · simp [h,D.diag]
  have := D.pair _ _ h
  omega

private theorem shift_eq (D : Costs V) (p v w : V) :
    shift D p v w + potential D p w = potential D p v + D.c w v := by
  unfold shift
  apply Nat.sub_add_cancel
  unfold potential
  have := D.tri w v p
  by_cases hw : w = p
  · subst w
    by_cases hv : v = p
    · subst v
      simp
    have := D.pair _ _ hv
    simp [hv, D.diag]
    omega
  rw [ite_eq_right hw]
  omega

private theorem diagonal (D : Costs V) (p v : V) : shift D p v v = 0 := by
  simp [shift,D.diag]

private theorem out_p (hv : p ≠ v) : shift D p p v = 1 := by
  simp [shift,potential,hv.symm,D.diag]

private theorem opposite_sum (D : Costs V) (p v w : V) :
    shift D p v w + shift D p w v = D.c w v + D.c v w := by
  have := shift_eq D p v w
  have := shift_eq D p w v
  omega

private theorem triangle (D : Costs V) (p v w z : V) :
    shift D p v z ≤ shift D p v w + shift D p w z := by
  have := shift_eq D p v w
  have := shift_eq D p w z
  have := shift_eq D p v z
  have := D.tri z w v
  omega

private theorem neighbor_cost (h : Corner D p y) (e : Link D y z) :
    shift D p y z = 1 ∧ shift D p z y = 0 ∧ shift D p z p = 1 := by
  obtain ⟨hy,hp⟩ := h.neighbor z e
  have hz : p ≠ z := by
    rintro rfl
    exact h.nonedge e.symm
  have hs : shift D p y z = 1 := by
    simpa [shift, potential, hz.symm, h.separate.symm] using hy
  have := opposite_sum D p y z
  have := opposite_sum D p p z
  have := out_p (D := D) hz
  have := D.pair p z hz
  unfold Link at e hp
  omega

/-- Upward closure of the neighbors of y in the shifted zero-cost order. -/
private def up (D : Costs V) (p y v : V) :=
  ∃ z, Link D y z ∧ shift D p z v = 0

private theorem neighbor_up (p : V) (e : Link D y z) : up D p y z :=
  ⟨z,e,diagonal D p z⟩

private theorem outside (h : Corner D p y) : ¬ up D p y p := by
  rintro ⟨z,he,hz⟩
  rw [(h.neighbor_cost he).2.2] at hz
  contradiction

private theorem up_closed (hv : up D p y v) (hvw : shift D p v w = 0) : up D p y w := by
  obtain ⟨z,he,hz⟩ := hv
  have := triangle D p z v w
  exact ⟨z,he,by omega⟩

private theorem up_cost (h : Corner D p y) (hv : up D p y v) : shift D p y v ≤ 1 := by
  obtain ⟨z,he,hz⟩ := hv
  have := triangle D p y z v
  have := (h.neighbor_cost he).1
  omega

private theorem between (h : Corner D p y) (hne : v ≠ y) (hv : up D p y v)
    (hvw : shift D p v w = 0) (ew : Link D y w) : Link D y v := by
  have := triangle D p v w y
  have := (h.neighbor_cost ew).2.1
  have := h.up_cost hv
  have := opposite_sum D p y v
  have := D.pair _ _ hne
  unfold Link
  omega

private def outCost (D : Costs V) (p y v : V) := if up D p y v then 0 else 1
private def inCost (D : Costs V) (p y v : V) :=
  if up D p y v ∧ ¬ Link D y v then 2 else 1

private theorem source (D : Costs V) (p y v w : V) :
    outCost D p y w ≤ outCost D p y v + shift D p v w := by
  unfold outCost
  split_ifs with hw _ hv
  · omega
  · omega
  · have hne : shift D p v w ≠ 0 := fun he => hw (up_closed hv he)
    omega
  omega

private theorem sink (h : Corner D p y) (hv : v ≠ y) (w : V) :
    inCost D p y v ≤ shift D p v w + inCost D p y w := by
  unfold inCost
  split_ifs with h₁ h₂
  · omega
  · have hne : shift D p v w ≠ 0 := by
      intro he
      exact h₂ ⟨up_closed h₁.1 he, fun hw => h₁.2 (h.between hv h₁.1 he hw)⟩
    omega
  · omega
  omega

private theorem through (h : Corner D p y) (v w : V) :
    shift D p v w ≤ inCost D p y v + outCost D p y w := by
  have := opposite_sum D p v w
  have := bounds D v w
  unfold inCost outCost
  split_ifs with hv _ hw
  · omega
  · omega
  · by_cases he : Link D y v
    · have := triangle D p v y w
      have := (h.neighbor_cost he).2.1
      have := h.up_cost hw
      omega
    have hne : shift D p w v ≠ 0 := fun h0 => hv ⟨up_closed hw h0,he⟩
    omega
  omega

private def entry (D : Costs V) (p y v w : V) :=
  if v = y then (if w = y then 0 else outCost D p y w)
  else if w = y then inCost D p y v else shift D p v w

private theorem entry_diagonal (D : Costs V) (p y v : V) : entry D p y v v = 0 := by
  by_cases hv : v = y <;> simp [entry,hv,diagonal]

private theorem entry_triangle (h : Corner D p y) (u v w : V) :
    entry D p y u w ≤ entry D p y u v + entry D p y v w := by
  by_cases hu : u = y
  · subst u
    by_cases hw : w = y
    · subst w
      rw [entry_diagonal]
      exact Nat.zero_le _
    by_cases hv : v = y
    · subst v
      omega
    simpa [entry,hw,hv] using source D p y v w
  by_cases hw : w = y
  · subst w
    by_cases hv : v = y
    · subst v
      omega
    simpa [entry,hu,hv] using h.sink hu v
  by_cases hv : v = y
  · subst v
    simpa [entry,hu,hw] using h.through u w
  simpa [entry,hu,hv,hw] using triangle D p u v w

private theorem entry_pair (D : Costs V) (p y v w : V) :
    entry D p y v w + entry D p y w v = D.c w v + D.c v w := by
  have pair (z) (hz : z ≠ y) : outCost D p y z + inCost D p y z = D.c z y + D.c y z := by
    by_cases he : Link D y z
    · simpa [outCost,inCost,neighbor_up p he,he] using (show 1 = D.c z y + D.c y z from Eq.symm he)
    have hh : D.c z y + D.c y z = 2 := (D.pair _ _ hz).resolve_left he
    by_cases hu : up D p y z <;> simp [outCost,inCost,hu,he,hh]
  by_cases hv : v = y
  · subst v
    by_cases hw : w = y
    · subst w
      simp [entry_diagonal,D.diag]
    simpa [entry,hw] using pair w hw
  by_cases hw : w = y
  · subst w
    simpa [entry,hv,add_comm] using pair v hv
  simpa [entry,hv,hw] using opposite_sum D p v w

/-- Extend the shifted costs at y using the two columns in the proof. -/
def replace (h : Corner D p y) : Costs V where
  c v w := entry D p y w v
  diag v := entry_diagonal _ _ _ _
  tri u v w := by
    rw [add_comm]
    exact h.entry_triangle w v u
  pair v w hne := by
    rw [entry_pair]
    exact D.pair v w hne

theorem pairs (h : Corner D p y) (v w : V) :
    h.replace.c v w + h.replace.c w v = D.c v w + D.c w v :=
  entry_pair D p y w v

theorem links (h : Corner D p y) (v w : V) :
    Link h.replace v w ↔ Link D v w := by
  rw [Link,Link,h.pairs]

private theorem away (h : Corner D p y) (hv : v ≠ y) (hw : w ≠ y) :
    h.replace.c w v + potential D p w = potential D p v + D.c w v := by
  change entry D p y v w + _ = _
  rw [entry, ite_eq_right hv, ite_eq_right hw]
  exact shift_eq D p v w

private theorem path (h : Corner D p y) (u z : V) (xs : List V)
    (hu : u ≠ y) (hz : z ≠ y) (hx : y ∉ xs) :
    h.replace.cost u z xs + potential D p z = potential D p u + D.cost u z xs := by
  induction xs generalizing u with
  | nil => exact h.away hu hz
  | cons v vs ih =>
    have hv : v ≠ y := fun he => hx (by simp [he])
    have := h.away hu hv
    specialize ih v hv (fun he => hx (List.mem_cons_of_mem _ he))
    rw [Costs.cost, Costs.cost]
    omega

/-- The correction by a potential cancels on every tour avoiding y. -/
theorem tour (h : Corner D p y) (T : Tour V) (hy : y ∉ T.nodes) :
    T.price h.replace = T.price D := by
  have hu : T.root ≠ y := fun he => hy (by simp [Tour.nodes,he])
  have he := h.path T.root T.root T.tail hu hu (fun hv => hy (List.mem_cons_of_mem _ hv))
  unfold Tour.price
  omega

theorem insertion (h : Corner D p y) (hpq : p ≠ q) (hqy : q ≠ y)
    (hyx : Link D y x) (hqx : Link D q x) :
    h.replace.c y p + h.replace.c x y + h.replace.c q x ≤ h.replace.c q p + 1 := by
  have hxy : x ≠ y := by
    rintro rfl
    simp [Link,D.diag] at hyx
  have h₁ : h.replace.c y p = 1 := by
    change entry D p y p y = 1
    simp [entry,h.separate,inCost,h.outside]
  have h₂ : h.replace.c x y = 0 := by
    change entry D p y y x = 0
    simp [entry,hxy,outCost,neighbor_up p hyx]
  have h₃ : h.replace.c q p = 1 := by
    change entry D p y p q = 1
    simp [entry,h.separate,hqy,out_p hpq]
  have := (h.links q x).mpr hqx
  unfold Link at this
  omega

/-- Insert the matched pair into the specified step p → q. -/
theorem longer {a : ℕ} {vs : List V} (h : Corner D p y)
    (good : Tour.Good D ⟨p,q :: vs⟩ a)
    (fresh : (p :: y :: x :: q :: vs).Nodup)
    (hyx : Link D y x) (hqx : Link D q x) :
    Tour.Good h.replace ⟨p,y :: x :: q :: vs⟩ (a+1) := by
  have hpq : p ≠ q := fun e => (List.nodup_cons.mp fresh).1 (by simp [e])
  have hy := (List.nodup_cons.mp (List.nodup_cons.mp fresh).2).1
  have hn : y ∉ q :: vs := fun he => hy (List.mem_cons_of_mem _ he)
  have hqy : q ≠ y := fun e => hn (by simp [e])
  have ha : y ∉ p :: q :: vs := by simp [h.separate.symm,hn]
  refine ⟨fresh,?_,by omega,?_⟩
  · have hs := good.size
    simp only [Tour.nodes,List.length_cons] at hs ⊢
    omega
  have he := h.tour ⟨p,q :: vs⟩ ha
  have hi := h.insertion hpq hqy hyx hqx
  have hc := good.cheap
  simp only [Tour.price, Costs.cost] at he hc ⊢
  omega

end Corner

private theorem link_ne (e : Link D x y) : x ≠ y := by
  rintro rfl
  simp [Link,D.diag] at e

namespace Frame
variable {I : Type*} [Fintype I] {a : ℕ} {i : I}

/-- The changed matrix agrees on the cost of the indexed tour. -/
theorem preserve (C : Frame D I a) (h : Corner D p y) (hy : ∀ j, C.u j ≠ y) :
    ∑ j, h.replace.c (C.u (C.next j)) (C.u j) = a := by
  have he := sum_congr (s₁ := univ) rfl
    (fun j _ => h.away (hy j) (hy (C.next j)))
  rw [sum_add_distrib, sum_add_distrib,
    Equiv.sum_comp C.next (fun j => Corner.potential D p (C.u j)), C.price, add_comm _ a] at he
  exact Nat.add_right_cancel he

/-- The hypotheses that forced the obstruction now give a permitted
matrix on the same graph which admits insertion into the specified step. -/
theorem replacement [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Frame D I a) (graph : ∀ v w, v ≠ w → (Link D v w ↔ G.Adj v w))
    (mate : V → V)
    (matching : MatchingOn G (univ \ univ.image C.u) mate)
    (bad : ∀ v ∈ univ \ univ.image C.u, C.Expensive v (mate v))
    (four : ∀ v ∈ univ \ univ.image C.u, ∀ w ∈ univ \ univ.image C.u,
      v ≠ w → mate v ≠ w → G.Adj (mate v) w →
        C.Four w (mate v) v (mate w) ∧ C.Four (mate v) w (mate w) v)
    (hx : x ∈ univ \ univ.image C.u) (contact : G.Adj (C.u (C.next i)) x)
    (step : C.u i ≠ C.u (C.next i)) :
    ∃ E : Costs V, (∀ v w, E.c v w + E.c w v = D.c v w + D.c w v) ∧
      (∀ v w, v ≠ w → (Link E v w ↔ G.Adj v w)) ∧
      (∑ j, E.c (C.u (C.next j)) (C.u j)) = a ∧
      E.c (mate x) (C.u i) + E.c x (mate x) + E.c (C.u (C.next i)) x ≤
        E.c (C.u (C.next i)) (C.u i) + 1 ∧
      ∀ vs : List V, Tour.Good D ⟨C.u i,C.u (C.next i) :: vs⟩ a →
        (C.u i :: mate x :: x :: C.u (C.next i) :: vs).Nodup →
        Tour.Good E ⟨C.u i,mate x :: x :: C.u (C.next i) :: vs⟩ (a+1) := by
  obtain ⟨hy,inv,xy⟩ := matching x hx
  have outside (j) : C.u j ≠ mate x := by
    intro he
    exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨j,mem_univ _,he⟩)
  have hxy := (graph _ _ xy.ne).mpr xy
  have hqx := (graph _ _ contact.ne).mpr contact
  have pair : C.Pair x (mate x) := ⟨hxy, bad x hx, by
    have := bad _ hy
    rwa [inv] at this⟩
  have h : Corner D (C.u i) (mate x) := by
    refine ⟨outside i,(pair.only_contact hqx).1 i,?_⟩
    intro z e
    obtain ⟨hc,hn⟩ := C.obstruction graph mate matching bad four hx contact z
      ((graph _ _ (link_ne e)).mp e)
    exact ⟨hc,fun hz => hn ((graph _ _ (link_ne hz)).mp hz)⟩
  exact ⟨h.replace, h.pairs, fun v w hv => (h.links _ _).trans (graph _ _ hv),
    C.preserve h outside, h.insertion step (outside _) hxy.symm hqx,
    fun _ good fresh => h.longer good fresh hxy.symm hqx⟩

end Frame
end
end KitaevTours.Obstruction
