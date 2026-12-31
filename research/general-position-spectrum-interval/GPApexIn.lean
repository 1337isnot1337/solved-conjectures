import GPApexFull
import GPMiddleReversal

/-! # The inward cut at the last vertex of the initial path

Work with all arcs reversed. The path now starts at e. Flipping its
arc to the selected vertex x prepends x to the path. If every neighbour
of x on the original path lay at or after every neighbour of z, the
single-vertex transfer lemma would preserve the remaining selections.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {t : ℕ}
    {z e x p : V} {X P : Finset V} {r : V → ℕ}

/-- After the flip the reverse path starts at x and no arc enters it. -/
private theorem prepend_x (ctx : LeafCtx U t z X P r e x p)
    (o : Orients U D) (rank : Ranked D P (fun v => P.card - 1 - r v) P.card)
    (out : ∀ y ∈ X.erase x, D x y) (xp : x ∉ P)
    (ord : PathOrder U (insert x P) (fun v => P.card - r v)) :
    Ranked (Flip.reverse D e x) (insert x P) (fun v => P.card - r v) (insert x P).card := by
  have endpt := ctx.last
  have top := ctx.next
  have incoming (u : V) (ux : D u x) : u ∈ P := by
    rw [ctx.cover]
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hu
    rcases mem_insert.mp hu with rfl | h
    · exact ctx.anti _ ctx.hx ((o _ _).1 ux)
    have ne : u ≠ x := by rintro rfl; exact ctx.loopless _ ((o _ _).1 ux)
    exact (o _ _).2.1 ux (out u (mem_erase.mpr ⟨ne,h⟩))
  refine ⟨ord.lt, ord.onto, ?_, ?_⟩
  · intro u hu v hv step
    rcases mem_insert.mp hv with eq | vp
    · subst v
      omega
    have vl := ctx.ord.lt v vp
    rcases mem_insert.mp hu with eq | up
    · subst u
      exact .inr ⟨rfl, ctx.ord.inj v vp e ctx.he (by omega)⟩
    have ul := ctx.ord.lt u up
    exact .inl ⟨rank.next u up v vp (by omega), .inr (fun eq => xp (eq ▸ vp))⟩
  intro u v hv arc
  rcases arc with ⟨uv,_⟩ | ⟨rfl,rfl⟩
  · rcases mem_insert.mp hv with eq | vp
    · subst v
      exact ⟨mem_insert_of_mem (incoming u uv), by omega⟩
    obtain ⟨up,step⟩ := rank.step _ _ vp uv
    have ul := ctx.ord.lt u up
    have vl := ctx.ord.lt v vp
    exact ⟨mem_insert_of_mem up, by omega⟩
  exact ⟨mem_insert_self .., by omega⟩

/-- A neighbour of x on P strictly precedes the last neighbour of z.
It suffices for the rank of c to bound the ranks of the neighbours of z. -/
theorem apex_in (ctx : LeafCtx U t z X P r e x p) {c : V}
    (last : ∀ v ∈ P, U z v → r v ≤ r c) : ∃ j ∈ P, U x j ∧ r j < r c := by
  by_contra no
  obtain ⟨D, S, o, g, size, xs, two, rank, out⟩ := apex_inward ctx
  have xp : x ∉ P := by
    rw [ctx.cover]
    exact fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem ctx.hx)
  have ord : PathOrder U (insert x P) (fun v => P.card - r v) := by
    simpa [card_insert_of_notMem xp] using turn_segment ctx.sym ctx.ext
  have rev := Bip.orients_rev ctx.sym o
  have ex : Bip.rev D e x := ((rev _ _).2.2 ctx.edge).resolve_right
    (fun edge => xp (rank.step x e ctx.he edge).1)
  let E := Flip.reverse (Bip.rev D) e x
  have oe : Orients U E := Flip.orients rev ctx.sym ex
  have path := prepend_x ctx rev rank out xp ord
  have same : Outside (Bip.rev D) E x := by
    intro a b ax bx
    exact ⟨fun h => .inl ⟨h,.inr bx⟩, fun h => (h.resolve_right fun eq => ax eq.1).1⟩
  have changed (a b : V) (arc : E a b) (fresh : ¬ Bip.rev D a b) : a = x ∧ b ∈ P := by
    obtain ⟨rfl,rfl⟩ := arc.resolve_left (fun h => fresh h.1)
    exact ⟨rfl,ctx.he⟩
  -- An exit to the clique has a shortcut from x. For the only other
  -- exit, to z, the inequality follows from the absence of an early chord.
  have gate (a : V) (ax : E a x) (b : V) (hb : b ∈ P) (w : V)
      (wp : w ∉ P) (wx : w ≠ x) (bw : E b w) :
      P.card - r a ≤ P.card - r b ∨ E x w := by
    by_cases wz : w = z
    · subst w
      have ne : a ≠ x := by rintro rfl; exact ctx.loopless _ ((oe _ _).1 ax)
      have ap := (mem_insert.mp (path.step _ _ (mem_insert_self ..) ax).1).resolve_left ne
      have ca : r c ≤ r a := le_of_not_gt
        (fun lt => no ⟨a,ap,(ctx.sym _ _).mp ((oe _ _).1 ax),lt⟩)
      have bc := last b hb ((ctx.sym _ _).mp ((oe _ _).1 bw))
      exact .inl (by omega)
    have hw : w ∈ X := by
      by_contra h
      apply wp
      rw [ctx.cover]
      exact mem_sdiff.mpr ⟨mem_univ _,fun m => h ((mem_insert.mp m).resolve_left wz)⟩
    exact .inr (.inl ⟨out w (mem_erase.mpr ⟨wx,hw⟩),.inr wx⟩)
  have keep := middle_transfer rev oe xp same changed ord path
    (by rw [ctx.next, Nat.sub_self]) gate (Bip.general_rev g) xs two
  have st : Bip.State U ((insert z X).erase x) E := by
    refine ⟨oe, ?_⟩
    rw [sdiff_erase (mem_univ x), ← ctx.cover]
    exact ⟨_,ord,path⟩
  have high := score_bound E _ keep
  have low := st.bound
  have count := card_erase_add_one (show x ∈ insert z X from mem_insert_of_mem ctx.hx)
  rw [card_insert_of_notMem ctx.out] at count
  have := ctx.size
  have := card_erase_add_one xs
  have zx : z ≠ x := fun eq => ctx.out (eq.symm ▸ ctx.hx)
  exact ctx.cut_gap st (mem_erase.mpr ⟨zx,mem_insert_self ..⟩)
    (erase_subset _ _) (by omega) (by omega)

end GPInterval.Rank.Pair.Top
