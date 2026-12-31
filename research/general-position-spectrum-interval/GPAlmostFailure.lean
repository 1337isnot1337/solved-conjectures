import GPAlmostProject
import GPAlmostCore

/-! # A new geodesic after extending a ranked path

The retained vertices keep their old shortest walks, since these walks
avoid the deleted selection x. A new violation must therefore contain
an arc that was absent before the extension.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {D E : Arcs V} {P S : Finset V} {x a b : V} {n : ℕ} {s : V → ℕ}

/-- If a walk is lost, split at its first lost arc. -/
private theorem first_change (path : Walk D n a b) :
    Walk E n a b ∨ ∃ u v i j, n = i + 1 + j ∧ Walk D i a u ∧ Walk E i a u ∧
      D u v ∧ ¬ E u v ∧ Walk D j v b := by
  induction n generalizing a with
  | zero => exact .inl path
  | succ n ih =>
    obtain ⟨w, aw, rest⟩ := path
    by_cases keep : E a w
    · rcases ih rest with old | ⟨u, v, i, j, len, left, prior, uv, no, right⟩
      · exact .inl ⟨w, keep, old⟩
      exact .inr ⟨u, v, i+1, j, by omega, ⟨w, aw, left⟩, ⟨w, keep, prior⟩, uv, no, right⟩
    exact .inr ⟨a, w, 0, n, by omega, rfl, rfl, aw, keep, rest⟩

/-- Any old route shorter than n gives a shortest old route shorter than n,
and hence also a new one between the retained selections. -/
private theorem retained (same : Outside D E x) (g : General D S) (xs : x ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (ax : a ≠ x) (bx : b ≠ x) (ab : a ≠ b)
    (short : ∀ k < n, ¬ Walk E k a b) : ∀ k < n, ¬ Walk D k a b := by
  classical
  intro k lt path
  have reach : ∃ i, Walk D i a b := ⟨k, path⟩
  rcases first_change (E := E) (Nat.find_spec reach) with old |
    ⟨u, v, i, j, len, left, _, uv, no, right⟩
  · exact short _ ((Nat.find_min' reach path).trans_lt lt) old
  apply g a ha x xs b hb ax bx.symm ab
  by_cases ux : u = x
  · subst u
    exact ⟨i, j+1, left, ⟨v, uv, right⟩, fun _ h => Nat.find_min reach (by omega)⟩
  have vx : v = x := by_contra fun ne => no ((same u v ux ne).mp uv)
  subst v
  exact ⟨i+1, j, Two.append left (show Walk D 1 u x from ⟨x, uv, rfl⟩), right,
    fun _ h => Nat.find_min reach (by omega)⟩

variable [DecidableEq V]

/-- A new violation must leave the enlarged path. Before its first new
arc it follows an old walk to x. That arc leads into P, so the endpoint
outside the path cannot be an immediate successor of x. -/
private theorem through (same : Outside D E x)
    (change : ∀ a b, E a b → ¬ D a b → a = x ∧ b ∈ P)
    (rank : Ranked E (insert x P) s (insert x P).card) (g : General D S) (xs : x ∈ S)
    (two : (S ∩ P).card ≤ 2) (bad : ¬ General E (S.erase x)) :
    ∃ u ∈ S ∩ P, ∃ w ∈ S, w ∉ insert x P ∧ ¬ E x w ∧ Between E u x w ∧
      ∃ i, Walk D i u x ∧ Two.Geo E u x i := by
  by_contra avoid
  apply bad
  rintro u hu v hv w hw uv vw uw ⟨m, n, left, right, short⟩
  obtain ⟨ux, us⟩ := mem_erase.mp hu
  obtain ⟨wx, ws⟩ := mem_erase.mp hw
  have out : w ∉ insert x P := by
    intro wh
    have vh := (walk_bound rank wh right).1
    have uh := (walk_bound rank vh left).1
    have keep {a : V} (ha : a ∈ S.erase x) (inside : a ∈ insert x P) : a ∈ S ∩ P :=
      mem_inter.mpr ⟨mem_of_mem_erase ha, (mem_insert.mp inside).resolve_left (ne_of_mem_erase ha)⟩
    exact two.not_gt (two_lt_card_iff.mpr
      ⟨u, v, w, keep hu uh, keep hv vh, keep hw wh, uv, uw, vw⟩)
  have forbid {i j : ℕ} {c : V} (len : m + n = i + 1 + j) (hc : c ∈ P)
      (old : Walk D i u x) (pre : Walk E i u x) (xc : E x c) (tail : Walk E j c w) : False := by
    have up := (mem_insert.mp (walk_bound rank (mem_insert_self ..) pre).1).resolve_left ux
    have pos : 0 < j := by
      apply Nat.pos_of_ne_zero
      rintro rfl
      exact out (mem_insert_of_mem ((show c = w from tail) ▸ hc))
    have suffix : Walk E (j+1) x w := ⟨c, xc, tail⟩
    have best : Two.Geo E u w (i + (j+1)) :=
      ⟨Two.append pre suffix, fun l h => short l (by omega)⟩
    apply avoid
    exact ⟨u, mem_inter.mpr ⟨us, up⟩, w, ws, out,
      fun xw => short (i+1) (by omega) (Two.append pre (show Walk E 1 x w from ⟨w, xw, rfl⟩)),
      ⟨i, j+1, pre, suffix, best.2⟩, i, old, (Two.geo_split best pre suffix).1⟩
  rcases first_change (E := D) left with prior | ⟨a, c, i, j, len, pre, old, ac, no, tail⟩
  · rcases first_change (E := D) right with last | ⟨a, c, i, j, len, pre, old, ac, no, tail⟩
    · exact g u us v (mem_of_mem_erase hv) w ws uv vw uw
        ⟨m, n, prior, last, retained same g xs us ws ux wx uw short⟩
    obtain ⟨rfl, hc⟩ := change a c ac no
    exact forbid (by omega) hc (Two.append prior old) (Two.append left pre) ac tail
  obtain ⟨rfl, hc⟩ := change a c ac no
  exact forbid (by omega) hc old pre ac (Two.append tail right)

variable [Fintype V] {U : Arcs V} {X : Finset V} {z e p : V} {r : V → ℕ} {t k d : ℕ}

/-- With x first in the clique, the old walk via x to each y is too
long to be shortest. A shortest route must enter the terminal set at y. -/
private theorem short_entry {b : V → ℕ} (ctx : LeafCtx U t z X P r e x p)
    (base : PathOrder U P b) (shift : ∀ v ∈ P, s v = b v + k)
    (o : Orients U D) (rank : Ranked D P b P.card) (g : General D S)
    (all : insert z X ⊆ S) (out : ∀ y ∈ X.erase x, D x y)
    (ha : a ∈ S ∩ P) (ax : Walk D d a x) :
    ∀ y ∈ X.erase x, Via U P s a y d := by
  classical
  intro y hy
  obtain ⟨as', ap⟩ := mem_inter.mp ha
  have away : a ∉ insert z X :=
    (mem_sdiff.mp (show a ∈ univ \ insert z X by rwa [← ctx.cover])).2
  have xh : x ∈ insert z X := mem_insert_of_mem ctx.hx
  have yh : y ∈ insert z X := mem_insert_of_mem (mem_of_mem_erase hy)
  have ay : a ≠ y := fun eq => away (eq.symm ▸ yh)
  have step : Walk D 1 x y := ⟨y, out y hy, rfl⟩
  have reach : ∃ n, Walk D n a y := ⟨_, Two.append ax step⟩
  have bound : Nat.find reach ≤ d := by
    apply le_of_not_gt
    intro lt
    exact g a as' x (all xh) y (all yh) (fun eq => away (eq.symm ▸ xh))
      (ne_of_mem_erase hy).symm ay ⟨d, 1, ax, step, fun _ h => Nat.find_min reach (by omega)⟩
  have best := Nat.find_spec reach
  obtain ⟨l, len⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find reach ≠ 0 by
    intro h
    rw [h] at best
    exact ay best)
  rw [len] at best
  obtain ⟨j, pre, jy⟩ := Two.last_arc best
  have jp : j ∈ P := by
    rw [ctx.cover]
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro jh
    have ne : j ≠ y := by rintro rfl; exact (o _ _).2.1 jy jy
    exact g a as' j (all jh) y (all yh) (fun eq => away (eq.symm ▸ jh)) ne ay
      ⟨l, 1, pre, ⟨y, jy, rfl⟩, fun _ h => Nat.find_min reach (by omega)⟩
  exact ⟨j, jp, (o _ _).1 jy, l, by omega,
    (step_walk_shift shift).mpr ((step_walk_out base o rank ap jp).mpr pre)⟩

/-- Appending x, or prepending it in the reversed order, forces a shortest
route through x to z. The same starting vertex can reach each remaining
clique vertex through P within the length of the prefix up to x. -/
theorem almost_failure {b : V → ℕ} (ctx : LeafCtx U t z X P r e x p)
    (base : PathOrder U P b) (ext : PathOrder U (insert x P) s)
    (shift : ∀ v ∈ P, s v = b v + k) :
    ∃ a ∈ P, ∃ d f, Two.Geo (Step U (insert x P) s) a x d ∧
      Hit U P s x z x f ∧ LeastHit U P s x z a (d+f) ∧
      ∀ y ∈ X.erase x, Via U P s a y d := by
  obtain ⟨D, S, o, rank, g, size, all, two, dec⟩ :=
    apex_full ctx base (fun v => if v = x then 1 else 0)
  have out (y) (hy : y ∈ X.erase x) : D x y := by
    obtain ⟨ne, hy⟩ := mem_erase.mp hy
    refine ((o x y).2.2 (ctx.cl x ctx.hx y hy ne.symm)).resolve_right ?_
    intro yx
    simpa [ne] using dec y hy x ctx.hx yx
  obtain ⟨E, st, re, same, change⟩ := almost_extend ctx base ext shift o rank out
  have xs : x ∈ S := all (mem_insert_of_mem ctx.hx)
  have bad : ¬ General E (S.erase x) := by
    intro gen
    have low := score_bound E _ gen
    have high := st.bound
    rw [card_insert_of_notMem (fun h => ctx.out (mem_of_mem_erase h)),
      card_erase_add_one ctx.hx, ctx.size] at high
    have := card_erase_add_one xs
    exact ctx.cut_gap st (mem_insert_self ..) (insert_subset_insert z (erase_subset _ _))
      (by rw [card_insert_of_notMem (fun h => ctx.out (mem_of_mem_erase h)),
        card_erase_add_one ctx.hx, ctx.size]) (by omega)
  obtain ⟨a, ha, w, _, away, no, bt, i, old, geo⟩ := through same change re g xs two.le bad
  have xq : x ∈ insert x P := mem_insert_self ..
  have wz : w = z := by
    have wh : w ∈ insert z (X.erase x) := by
      by_contra miss
      apply away
      rw [← almost_cover ctx]
      exact mem_sdiff.mpr ⟨mem_univ _, miss⟩
    apply (mem_insert.mp wh).resolve_right
    intro hy
    exact no (st.into (almost_away ctx xq) wh ((o x w).1 (out w hy)))
  subst w
  have ap := (mem_inter.mp ha).2
  have aq : a ∈ insert x P := mem_insert_of_mem ap
  obtain ⟨d, f, ax, hit, least⟩ := project_z ctx ext st re aq xq bt
  have eq : i = d := Two.geo_unique geo
    ⟨(step_walk_out ext st.o re aq xq).mp ax.1,
      fun l lt walk => ax.2 l lt ((step_walk_out ext st.o re aq xq).mpr walk)⟩
  subst i
  exact ⟨a, ap, d, f, ax, hit, least, short_entry ctx base shift o rank g all out ha old⟩

end GPInterval.Rank.Pair.Top
