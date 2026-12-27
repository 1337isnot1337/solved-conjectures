import GPTwinDefs

/-!
# Reversing one arc at the start of the middle block

A walk entering x and taking the new arc can leave the ranked path
only by passing the rank of its predecessor or by taking an exit that
x can reach directly. Either possibility supplies a shorter walk.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U D E : Arcs V} {A C S : Finset V}
    {a b c u v w x z : V} {r : V → ℕ} {i j k n : ℕ}

/-- Locate an arc that prevents a walk from surviving a change. -/
private theorem missing_arc (path : Walk D n u v) :
    Walk E n u v ∨ ∃ i j a b, n = i+1+j ∧ Walk D i u a ∧
      D a b ∧ ¬ E a b ∧ Walk D j b v := by
  induction n generalizing u with
  | zero => exact .inl path
  | succ n ih =>
    obtain ⟨d, ud, tail⟩ := path
    by_cases keep : E u d
    · rcases ih tail with prior | ⟨i,j,a,b,len,left,ab,no,right⟩
      · exact .inl ⟨d, keep, prior⟩
      exact .inr ⟨i+1,j,a,b,by omega,⟨d,ud,left⟩,ab,no,right⟩
    exact .inr ⟨0,n,u,d,by omega,rfl,ud,keep,tail⟩

/-- Stop at the first exit from C. -/
private theorem leave_set (hu : u ∈ C) (hw : w ∉ C) (path : Walk E n u w) :
    ∃ i j b z, n = i+1+j ∧ b ∈ C ∧ z ∉ C ∧
      Walk E i u b ∧ E b z ∧ Walk E j z w := by
  induction n generalizing u with
  | zero => exact (hw ((show u = w from path) ▸ hu)).elim
  | succ n ih =>
    obtain ⟨v, uv, rest⟩ := path
    by_cases hv : v ∈ C
    · obtain ⟨i,j,b,z,len,hb,hz,start,bz,tail⟩ := ih hv rest
      exact ⟨i+1,j,b,z,by omega,hb,hz,⟨v,uv,start⟩,bz,tail⟩
    exact ⟨0,n,u,v,by omega,hu,hv,rfl,uv,rest⟩

private theorem advancement (rank : Ranked E C r C.card)
    (endpt : b ∈ C) (path : Walk E n a b) : a ∈ C ∧ r b ≤ r a + n := by
  induction n generalizing a with
  | zero =>
    rw [show a = b from path]
    exact ⟨endpt, le_rfl⟩
  | succ n ih =>
    obtain ⟨c, ac, cb⟩ := path
    obtain ⟨hc, last⟩ := ih cb
    obtain ⟨ha, step⟩ := rank.step _ _ hc ac
    exact ⟨ha, by omega⟩

private theorem short_route (ord : PathOrder U C r) (rank : Ranked E C r C.card)
    (ha : a ∈ C) (hb : b ∈ C) (le : r a ≤ r b) : Walk E (r b - r a) a b := by
  induction len : r b - r a generalizing a with
  | zero => exact ord.inj a ha b hb (by omega)
  | succ n ih =>
    have := rank.lt b hb
    obtain ⟨c, hc, next⟩ := rank.onto (r a + 1) (by omega)
    exact ⟨c, rank.next _ ha _ hc next.symm, ih hc (by omega) (by omega)⟩

variable [DecidableEq V]

/-- The first exit either has a direct shortcut or can be approached
from a along the ranked path without first going back to x. -/
private theorem bypass (ord : PathOrder U (insert x A) r)
    (rank : Ranked E (insert x A) r (insert x A).card) (first : r x = 0)
    (barrier : ∀ a, E a x → ∀ b ∈ A, ∀ w, w ∉ A → w ≠ x → E b w → r a ≤ r b ∨ E x w)
    (out : w ∉ insert x A) (ax : E a x) (xc : E x c) (hc : c ∈ A) (rest : Walk E n c w) :
    ∃ k < n+2, Walk E k a w := by
  have mx : x ∈ insert x A := mem_insert_self ..
  have ma := (rank.step _ _ mx ax).1
  obtain ⟨i,j,b,z,len,hb,hz,start,bz,tail⟩ := leave_set (mem_insert_of_mem hc) out rest
  have cases : r a ≤ r b ∨ E x z := by
    rcases mem_insert.mp hb with rfl | ba
    · exact .inr bz
    exact barrier a ax b ba z (fun ha => hz (mem_insert_of_mem ha))
      (fun eq => hz (mem_insert.mpr (.inl eq))) bz
  rcases cases with le | direct
  · have := (advancement rank hb start).2
    have := (rank.step _ _ (mem_insert_of_mem hc) xc).2
    exact ⟨r b - r a + (j+1), by omega, Two.append (short_route ord rank ma hb le)
      (show Walk E (j+1) b w from ⟨z,bz,tail⟩)⟩
  exact ⟨j+2, by omega, ⟨x,ax,z,direct,tail⟩⟩

/-- Each piece of a new geodesic with initial vertex different from x
and final vertex off the ranked path was already present in D. -/
private theorem old_piece (changed : ∀ a b, E a b → ¬ D a b → a = x ∧ b ∈ A)
    (ord : PathOrder U (insert x A) r) (rank : Ranked E (insert x A) r (insert x A).card)
    (first : r x = 0)
    (barrier : ∀ a, E a x → ∀ b ∈ A, ∀ w, w ∉ A → w ≠ x → E b w → r a ≤ r b ∨ E x w)
    (ux : u ≠ x) (out : w ∉ insert x A) (start : Walk E i u v) (piece : Walk E j v z)
    (tail : Walk E k z w) (short : ∀ l < i+j+k, ¬ Walk E l u w) : Walk D j v z := by
  rcases missing_arc (E := D) piece with old | ⟨f,g,a,b,len,va,ab,no,rest⟩
  · exact old
  obtain ⟨rfl, hb⟩ := changed a b ab no
  have pre := Two.append start va
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show i+f ≠ 0 by
    intro eq
    rw [eq] at pre
    exact ux pre)
  rw [hd] at pre
  obtain ⟨a, ua, ax⟩ := Two.last_arc pre
  obtain ⟨l, bound, path⟩ := bypass ord rank first barrier out ax ab hb (Two.append rest tail)
  exact (short (d+l) (by omega) (Two.append ua path)).elim

/-- A shortest old walk between two retained vertices avoids the
selected x, hence remains available after the change. -/
private theorem retained_distance (o : Orients U D) (e : Orients U E)
    (same : Outside D E x) (changed : ∀ a b, E a b → ¬ D a b → a = x ∧ b ∈ A)
    (g : General D S) (xs : x ∈ S) (us : u ∈ S) (ws : w ∈ S)
    (ux : u ≠ x) (wx : w ≠ x) (uw : u ≠ w)
    (short : ∀ l < n, ¬ Walk E l u w) : ∀ l < n, ¬ Walk D l u w := by
  classical
  intro l lt path
  have ex : ∃ k, Walk D k u w := ⟨l, path⟩
  rcases missing_arc (E := E) (Nat.find_spec ex) with keep | ⟨i,j,a,b,len,start,ab,no,tail⟩
  · exact short _ ((Nat.find_min' ex path).trans_lt lt) keep
  have bx : b = x := by
    by_cases ax : a = x
    · subst a
      have back := ((e _ _).2.2 ((o _ _).1 ab)).resolve_left no
      exact (changed _ _ back ((o _ _).2.1 ab)).1
    exact by_contra fun bx => no ((same _ _ ax bx).mp ab)
  subst b
  apply g u us x xs w ws ux wx.symm uw
  exact ⟨i+1, j, Two.append start (show Walk D 1 a x from ⟨x,ab,rfl⟩), tail,
    fun _ h => Nat.find_min ex (by omega)⟩

/-- Add x at the front of a ranked path by changing only arcs out of x.
If every exit before a predecessor of x is directly accessible from x,
dropping x from a general position set suffices. -/
theorem middle_transfer (o : Orients U D) (e : Orients U E) (xa : x ∉ A)
    (same : Outside D E x) (changed : ∀ a b, E a b → ¬ D a b → a = x ∧ b ∈ A)
    (ord : PathOrder U (insert x A) r) (rank : Ranked E (insert x A) r (insert x A).card)
    (first : r x = 0)
    (barrier : ∀ a, E a x → ∀ b ∈ A, ∀ w, w ∉ A → w ≠ x → E b w → r a ≤ r b ∨ E x w)
    (g : General D S) (xs : x ∈ S) (two : (S ∩ A).card ≤ 2) : General E (S.erase x) := by
  rintro u hu v hv w hw uv vw uw ⟨m,n,left,right,short⟩
  have out : w ∉ insert x A := by
    intro inside
    have mid := (advancement rank inside right).1
    have start := (advancement rank mid left).1
    have picked : S.erase x ∩ insert x A = S ∩ A := by
      ext a
      by_cases ax : a = x <;> simp [ax, xa]
    have sub : insert u ({v,w} : Finset V) ⊆ S.erase x ∩ insert x A :=
      insert_subset (mem_inter.mpr ⟨hu,start⟩) (insert_subset (mem_inter.mpr ⟨hv,mid⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw,inside⟩)))
    rw [picked] at sub
    have many := (card_le_card sub).trans two
    rw [card_insert_of_notMem (show u ∉ ({v,w} : Finset V) by simp [uv,uw]), card_pair vw] at many
    omega
  obtain ⟨ux,us⟩ := mem_erase.mp hu
  obtain ⟨wx,ws⟩ := mem_erase.mp hw
  apply g u us v (mem_of_mem_erase hv) w ws uv vw uw
  refine ⟨m,n,?_,?_,retained_distance o e same changed g xs us ws ux wx uw short⟩
  · exact old_piece changed ord rank first barrier ux out (show Walk E 0 u u from rfl) left right
      (by simpa using short)
  exact old_piece changed ord rank first barrier ux out left right
    (show Walk E 0 w w from rfl) short

end GPInterval.Rank.Pair
