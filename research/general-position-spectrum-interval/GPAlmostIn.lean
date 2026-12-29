import GPAlmostFailure
import GPAlmostEntry

/-!
# Reachability for the cut directed into the extended path

Reverse the entire orientation. The additional vertex x becomes first,
with the last neighbour c of z now the earliest contact. The first
entry rule then gives a lower bound on every route from z into P.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U : Arcs V} {P X : Finset V}
    {z e x p c a y : V} {r s : V → ℕ} {t d k : ℕ}

/-- A final step to y after following the reversed path becomes the
first step from y into the original path. -/
private theorem via_enter (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U P r) (bound : ∀ v ∈ P, r v ≤ k)
    (flip : ∀ v ∈ P, s v = k - r v) :
    Via U P s a y d ↔ Enter U P r y a d := by
  constructor
  · rintro ⟨j, hj, jy, l, le, w⟩
    exact ⟨j, hj, (sym _ _).mp jy, l, le, (step_walk_rev sym ord bound flip).mp w⟩
  rintro ⟨j, hj, yj, l, le, w⟩
  exact ⟨j, hj, (sym _ _).mp yj, l, le, (step_walk_rev sym ord bound flip).mpr w⟩

/-- Reversing the order and the endpoints preserves the distance. -/
private theorem geo_reverse (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U P r) (bound : ∀ v ∈ P, r v ≤ k)
    (flip : ∀ v ∈ P, s v = k - r v) :
    Two.Geo (Step U P s) a x d ↔ Two.Geo (Step U P r) x a d := by
  simp only [Two.Geo, step_walk_rev sym ord bound flip]

variable [DecidableEq V]

/-- In reversed order the least distance to a contact is exactly
the rank of c, since the path begins at x. -/
private theorem reverse_contact (last : LastHit U P r z c) (ext : PathOrder U (insert x P) s)
    (sx : s x = 0) (flip : ∀ v ∈ P, s v = P.card - r v) :
    LeastHit U P s x z x (s c) := by
  refine ⟨⟨c, last.mem, last.adj, ?_⟩, ?_⟩
  · have w := step_walk_up ext (mem_insert_self x P) (mem_insert_of_mem last.mem)
      (by omega : s x ≤ s c)
    rwa [sx, Nat.sub_zero] at w
  rintro n ⟨j, hj, zj, w⟩
  have rise := (walk_bound (step_rank ext) (mem_insert_of_mem hj) w).2
  have := last.last j hj zj
  rw [flip j hj] at rise
  rw [flip c last.mem]
  omega

variable [Fintype V]

/-- The inward cut gives an accessible vertex before the last contact.
No route to such a vertex staying in P after leaving z can beat the
route through x. -/
theorem almost_in (ctx : LeafCtx U t z X P r e x p) (last : LastHit U P r z c) :
    InDist U X P r x z c := by
  let s := fun v => P.card - r v
  have xp : x ∉ P := fun h => (ctx.ord.lt x h).ne ctx.next
  have ext : PathOrder U (insert x P) s := by
    simpa [s, card_insert_of_notMem xp] using turn_segment ctx.sym ctx.ext
  have sx : s x = 0 := by simp [s, ctx.next]
  have fin (v) (hv : v ∈ P) : r v ≤ P.card := (ctx.ord.lt v hv).le
  have flip (v) (_ : v ∈ P) : s v = P.card - r v := rfl
  have fext (v) (hv : v ∈ insert x P) : r v ≤ P.card := by
    rcases mem_insert.mp hv with rfl | hv
    · exact ctx.next.le
    exact fin v hv
  have rev (a : V) (d : ℕ) :
      Two.Geo (Step U (insert x P) s) a x d ↔ Two.Geo (Step U (insert x P) r) x a d :=
    geo_reverse ctx.sym ctx.ext fext (fun _ _ => rfl)
  have least := reverse_contact last ext sx flip
  have rc := ctx.ord.lt c last.mem
  constructor
  · obtain ⟨a, ha, d, f, dist, hit, best, via⟩ :=
      almost_failure ctx (turn_segment ctx.sym ctx.ord) ext (k := 1)
        (fun u hu => by have := ctx.ord.lt u hu; unfold s; omega)
    refine ⟨a, ha, ?_, d, (rev a d).mp dist,
      fun y hy => (via_enter ctx.sym ctx.ord fin flip).mp (via y hy)⟩
    -- Otherwise following the reversed path to c beats going via x.
    by_contra! ca
    have le : s a ≤ s c := by unfold s; omega
    have toC : Hit U P s x z a (s c - s a) :=
      ⟨c, last.mem, last.adj,
        step_walk_up ext (mem_insert_of_mem ha) (mem_insert_of_mem last.mem) le⟩
    have := best.2 _ toC
    have := least.2 _ hit
    have := Two.geo_pos dist (fun eq => xp (eq ▸ ha))
    omega
  intro a ha ac d dist access n route
  have via (y) (hy : y ∈ X.erase x) : Via U P s a y d :=
    (via_enter ctx.sym ctx.ord fin flip).mpr (access _ hy)
  rcases almost_entry ctx ext ha ((rev a d).mpr dist) via with
    ⟨f, hit, best⟩ | ⟨m, f, geo, _, best⟩
  · obtain ⟨j, hj, jz, l, le, w⟩ := (via_enter ctx.sym ctx.ord fin flip).mpr route
    have toZ : Hit U P s x z a l := ⟨j, hj, (ctx.sym _ _).mp jz,
      step_walk_sub (subset_insert x P) (k := 0) (fun _ _ => rfl) w⟩
    have := best.2 _ toZ
    have bound := least.2 _ hit
    unfold s at bound
    omega
  -- The other alternative goes through a before reaching a contact
  -- from x. The rank of a alone already exceeds that of c.
  have bound := best.2 _ least.1
  have rise := (walk_bound (step_rank ext) (mem_insert_of_mem ha) geo.1).2
  rw [sx] at rise
  unfold s at bound rise
  omega

end GPInterval.Rank.Pair.Top
