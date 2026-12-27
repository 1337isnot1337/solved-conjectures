import GPHamCluster
import GPHamPotential
import GPHamFlip

/-!
# A crossing from the first neighbourhood

If all arcs between the neighbourhood N and the rest of J point into N,
selected sink moves exclude each of their tails. The shortest-path
potential at one such tail v also excludes its neighbours in N. We can
then enlarge the transitive set by at least two vertices.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {J N B S : Finset V}
  {e v : V} {r : V → ℕ} {t : ℕ}

/-- Adjoin the unselected v as a source. The only new transitivity
check is a two-edge walk from v through a selected vertex. -/
private theorem crossing_transitive (sym : ∀ x y, U x y ↔ U y x)
    (o : Orients U D) (g : General D S) (vj : v ∈ J) (vs : v ∉ S)
    (src : ∀ x ∈ S ∩ J, x ≠ v → U v x → D v x)
    (clean : ∀ x ∈ S ∩ J, ∀ y ∈ J, v ≠ x → x ≠ y → v ≠ y →
      ¬ Between (restricted D J) v x y) :
    TransitiveOn D (insert v (S ∩ J)) := by
  have ne (x) (hx : x ∈ S ∩ J) : x ≠ v := fun h => vs (h ▸ inter_subset_left hx)
  have no (x) (hx : x ∈ insert v (S ∩ J)) (xv : D x v) : False := by
    rcases mem_insert.mp hx with rfl | hx
    · exact (o x x).2.1 xv xv
    exact (o x v).2.1 xv (src x hx (ne x hx) ((sym _ _).mp ((o x v).1 xv)))
  intro a ha x hx y hy ax xy
  have hy := (mem_insert.mp hy).resolve_left (fun eq => no x hx (eq ▸ xy))
  have hx := (mem_insert.mp hx).resolve_left (fun eq => no a ha (eq ▸ ax))
  rcases mem_insert.mp ha with eq | ha
  · subst a
    have nx : x ≠ y := fun h => by subst y; exact (o x x).2.1 xy xy
    by_contra miss
    apply clean x hx y (inter_subset_right hy) (ne x hx).symm nx (ne y hy).symm
    refine ⟨1, 1, ⟨x, ⟨ax, vj, inter_subset_right hx⟩, rfl⟩,
      ⟨y, ⟨xy, inter_subset_right hx, inter_subset_right hy⟩, rfl⟩, ?_⟩
    intro k hk walk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact (ne y hy).symm walk
    obtain ⟨z, az, zy⟩ := walk
    exact miss ((show z = y from zy) ▸ az.1)
  exact general_transitive o g a (inter_subset_left ha) x (inter_subset_left hx)
    y (inter_subset_left hy) ax xy

variable [Fintype V]

/-- A selected vertex outside N and adjacent to N could become a sink,
forcing an arc from N. -/
private theorem crossing_separated (ctx : Exterior U t J B) (he : e ∈ B)
    (d : Initial U t J B e r D) (g : General D S) (big : t < S.card)
    (ban : ∀ E, Initial U t J B e r E → ∀ i ∈ N, ∀ x ∈ J, x ∉ N → ¬ E i x) :
    ∀ i ∈ N, ∀ x ∈ (S ∩ J) \ N, ¬ U i x := by
  intro i hi x hx ix
  obtain ⟨xs, xn⟩ := mem_sdiff.mp hx
  obtain ⟨E, next, _, sink⟩ := d.sink ctx he g big xs
  exact ban E next i hi x (inter_subset_right xs) xn (((next.o i x).2.2 ix).resolve_right (sink i))

/-- There are at most three selected exterior vertices. Replacing the
selected part of N by N and adjoining one more vertex costs too much. -/
private theorem crossing_count (ctx : Exterior U t J B)
    (big : t < S.card) (small : (S ∩ B.erase e).card ≤ 2)
    (loss : ∃ i ∈ N, i ∉ S)
    (size : ((S ∩ J) \ N).card + 1 + N.card ≤ cap U J) : False := by
  obtain ⟨i, hi, out⟩ := loss
  have fewer : ((S ∩ J) ∩ N).card < N.card := by
    apply card_lt_card
    exact ⟨inter_subset_right, fun h => out (inter_subset_left (inter_subset_left (h hi)))⟩
  have cover : S ∩ B.erase e = (S \ J).erase e := by
    ext x
    simp [ctx.cover, and_left_comm]
  rw [cover, card_erase_eq_ite] at small
  have := ctx.cap_eq
  have := card_inter_add_card_sdiff S J
  have := card_inter_add_card_sdiff (S ∩ J) N
  split at small <;> omega

/-- With N a union of cliques and v outside N adjacent to N, it is
impossible for every high initial orientation to point all crossing
edges towards N. -/
theorem crossing_contradiction (ctx : Exterior U t J B)
    (ord : PathOrder U B r) (he : e ∈ B) (first : r e = 0)
    (tight : cap U (insert e J) = t) (nj : N ⊆ J) (cl : ¬ ContainsP3 U N)
    (vj : v ∈ J) (vn : v ∉ N) (contact : ∃ i ∈ N, U v i)
    (ban : ∀ D, Initial U t J B e r D → ∀ i ∈ N, ∀ x ∈ J, x ∉ N → ¬ D i x) : False := by
  obtain ⟨D, d⟩ := initial ctx ord he first tight
  obtain ⟨E, S, state, g, big, src, clean⟩ := crossing_choice ctx he d vj
  let A := (S ∩ J) \ N
  have sep := crossing_separated ctx he state g big ban
  obtain ⟨i, hi, vi⟩ := contact
  have vs : v ∉ S := fun h => sep i hi v (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h, vj⟩, vn⟩)
    ((ctx.sym v i).mp vi)
  have out : i ∉ S := by
    intro h
    have is : i ∈ S ∩ J := mem_inter.mpr ⟨h, nj hi⟩
    have ei := src i is (fun eq => vn (eq ▸ hi)) vi
    obtain ⟨F, changed, iv⟩ := crossing_flip ctx he state vj g big vs clean is ei
    exact ban F changed i hi v vj vn iv
  have sub : A ⊆ S ∩ J := sdiff_subset
  have tr := crossing_transitive ctx.sym state.o g vj vs src clean
  have inc := insert_subset_insert v sub
  refine crossing_count ctx big (state.small ctx ord he first g) ⟨i, hi, out⟩ ?_
  exact cluster_merge ctx.sym ctx.loopless state.o nj (sub.trans inter_subset_right) vj vn
    (fun h => vs (inter_subset_left (sub h))) (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h)
    sep cl (fun x hx y hy z hz => tr x (inc hx) y (inc hy) z (inc hz))
    (fun x hx => src x (sub hx) (fun eq => vs (eq ▸ inter_subset_left (sub hx))))

end GPInterval.Rank.Pair.Top
