import GPAlmostStep

/-! # Reading distances from a shortest path to the omitted vertex -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {P X : Finset V}
  {z e x p a b : V} {r s : V → ℕ} {t : ℕ}

theorem almost_cover (ctx : LeafCtx U t z X P r e x p) :
    univ \ insert z (X.erase x) = insert x P := by
  have xz : x ≠ z := fun eq => ctx.out (eq ▸ ctx.hx)
  rw [ctx.cover]
  ext v
  by_cases vx : v = x
  · simp [vx, xz]
  simp [vx]

theorem almost_away (ctx : LeafCtx U t z X P r e x p) (ha : a ∈ insert x P) :
    a ∉ insert z (X.erase x) :=
  (mem_sdiff.mp (show a ∈ univ \ insert z (X.erase x) by rwa [almost_cover ctx])).2

/-- Every last step into z comes from P, since z misses the entire clique. -/
theorem almost_contact (ctx : LeafCtx U t z X P r e x p) (az : U a z) :
    a ∈ P := by
  rw [ctx.cover]
  refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  intro h
  rcases mem_insert.mp h with rfl | ax
  · exact ctx.loopless _ az
  exact ctx.anti _ ax ((ctx.sym _ _).mp az)

/-- A shortest path through b determines a shortest prefix and a walk
from b to a contact of z. Together they attain the least distance from
a to any such contact, measured on the extended path alone. -/
theorem project_z (ctx : LeafCtx U t z X P r e x p)
    (ext : PathOrder U (insert x P) s) (st : Bip.State U (insert z (X.erase x)) D)
    (rank : Ranked D (insert x P) s (insert x P).card)
    (ha : a ∈ insert x P) (hb : b ∈ insert x P) (bt : Between D a b z) :
    ∃ d f, Two.Geo (Step U (insert x P) s) a b d ∧ Hit U P s x z b f ∧
      LeastHit U P s x z a (d+f) := by
  obtain ⟨d, n, pre, tail, all⟩ := Two.geo_between bt
  cases n with
  | zero =>
    have bz : b = z := tail.1
    exact (almost_away ctx hb (mem_insert.mpr (.inl bz))).elim
  | succ f =>
    obtain ⟨j, rest, jz⟩ := Two.last_arc tail.1
    have edge := (st.o j z).1 jz
    have hj := almost_contact ctx edge
    have jq : j ∈ insert x P := mem_insert_of_mem hj
    have left := (step_walk_out ext st.o rank ha hb).mpr pre.1
    have right := (step_walk_out ext st.o rank hb jq).mpr rest
    have zj := (ctx.sym _ _).mp edge
    refine ⟨d, f, ⟨left, fun k lt w => pre.2 k lt ((step_walk_out ext st.o rank ha hb).mp w)⟩,
      ⟨j, hj, zj, right⟩, ⟨j, hj, zj, Two.append left right⟩, ?_⟩
    rintro l ⟨v, hv, zv, w⟩
    have vq : v ∈ insert x P := mem_insert_of_mem hv
    have vz := st.into (almost_away ctx vq) (mem_insert_self ..) ((ctx.sym _ _).mp zv)
    have av := (step_walk_out ext st.o rank ha vq).mp w
    exact le_of_not_gt fun lt => all.2 (l+1) (by omega)
      (Two.append av (show Walk D 1 v z from ⟨z, vz, rfl⟩))

end GPInterval.Rank.Pair.Top
