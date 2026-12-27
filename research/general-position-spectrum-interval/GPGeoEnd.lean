import GPGeoCross

/-!
# The final order at a terminal cut

First extend the selected part of W by either z or v, and then by e.
The resulting bound forces u and e into the selection. A geodesic
through e now excludes every neighbour of v, so all three additional
vertices can be used at once.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {W K S T : Finset V}
    {e u v z : V}

omit [Fintype V] in
private theorem add_anchor (g : GeoCut U W K e u) (o : Orients U D)
    (sub : T ⊆ W) (tr : TransitiveOn D T)
    (pred : ∀ x ∈ T, ∀ y ∈ T, D x y → U e y → U e x) :
    T.card + 1 ≤ anchoredCap U e (insert e W) := by
  obtain ⟨F, of', tf, _, sink⟩ := insert_sink g.sym g.loopless o tr e
    (fun x hx _ y hy xy ye => (g.sym _ _).mp (pred x hx y hy xy ((g.sym _ _).mp ye)))
  have bound := anchored_le (insert_subset_insert e sub)
    (show Anchored U e (insert e T) from ⟨F, of', tf, fun _ x _ => sink x⟩)
  rwa [card_insert_of_notMem (fun h => g.ew (sub h))] at bound

omit [Fintype V] in
private theorem add_pair (g : GeoCut U W K e u) (o : Orients U D)
    (sub : T ⊆ W) (tr : TransitiveOn D T) (zw : z ∈ W) (zt : z ∉ T)
    (same : ∀ x ∈ T, ∀ y ∈ T, D x y → (U e x ↔ U e y))
    (pred : ∀ x ∈ T, ∀ y ∈ T, D x y → U z y → U z x) :
    T.card + 2 ≤ anchoredCap U e (insert e W) := by
  obtain ⟨F, of', tf, keep, sink⟩ := insert_sink g.sym g.loopless o tr z
    (fun x hx _ y hy xy yz => (g.sym _ _).mp (pred x hx y hy xy ((g.sym _ _).mp yz)))
  have rel : ∀ x ∈ insert z T, ∀ y ∈ insert z T, F x y → y ≠ z → (U e x ↔ U e y) := by
    intro x hx y hy xy yz
    have xz : x ≠ z := fun eq => sink y (eq ▸ xy)
    exact same x ((mem_insert.mp hx).resolve_left xz) y ((mem_insert.mp hy).resolve_left yz)
      ((keep x y xz yz).mpr xy)
  rw [show T.card + 2 = (insert z T).card + 1 by rw [card_insert_of_notMem zt]]
  by_cases ez : U e z
  · have rev : TransitiveOn (Bip.rev F) (insert z T) :=
      fun a ha b hb c hc ab bc => tf c hc b hb a ha bc ab
    refine add_anchor g (Bip.orients_rev g.sym of') (insert_subset zw sub) rev ?_
    intro x hx y hy xy ey
    by_cases xz : x = z
    · exact xz.symm ▸ ez
    exact (rel y hy x hx xy xz).mp ey
  exact add_anchor g of' (insert_subset zw sub) tf
    fun x hx y hy xy ey => (rel x hx y hy xy (fun eq => ez (eq ▸ ey))).mpr ey

omit [Fintype V] in
private theorem add_three (g : GeoCut U W K e u) (o : Orients U D)
    (sub : T ⊆ W) (tr : TransitiveOn D T)
    (vw : v ∈ W) (zw : z ∈ W) (ev : U e v) (vz : U v z) (ez : ¬ U e z)
    (none : ∀ x ∈ T, ¬ U e x) (away : ∀ x ∈ T, ¬ U v x)
    (pred : ∀ x ∈ T, ∀ y ∈ T, D x y → U z y → U z x) :
    T.card + 3 ≤ anchoredCap U e (insert e W) := by
  have zt : z ∉ T := fun h => away z h vz
  have miss : ∀ x ∈ insert z T, ¬ U e x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | xt
    · exact ez
    exact none x xt
  have vt : v ∉ insert z T := fun h => miss v h ev
  obtain ⟨F, of', tf, _, last⟩ := insert_sink g.sym g.loopless o tr z
    (fun x hx _ y hy xy yz => (g.sym _ _).mp (pred x hx y hy xy ((g.sym _ _).mp yz)))
  have rev : TransitiveOn (Bip.rev F) (insert z T) :=
    fun a ha b hb c hc ab bc => tf c hc b hb a ha bc ab
  obtain ⟨E, oe, te, _, sink⟩ :=
    insert_sink g.sym g.loopless (Bip.orients_rev g.sym of') rev v (by
      intro x _ _ y hy xy yv
      rcases mem_insert.mp hy with rfl | yt
      · exact (last x xy).elim
      exact (away y yt ((g.sym _ _).mp yv)).elim)
  have back : TransitiveOn (Bip.rev E) (insert v (insert z T)) :=
    fun a ha b hb c hc ab bc => te c hc b hb a ha bc ab
  rw [show T.card + 3 = (insert v (insert z T)).card + 1 by
    rw [card_insert_of_notMem vt, card_insert_of_notMem zt]]
  refine add_anchor g (Bip.orients_rev g.sym oe) (insert_subset vw (insert_subset zw sub)) back ?_
  intro x _ y hy xy ey
  rcases mem_insert.mp hy with rfl | yt
  · exact (sink x xy).elim
  exact (miss y yt ey).elim

/-- Once e sends every edge into W, prioritizing the neighbours of z
and then those of v forces an anchored selection larger than optimum. -/
theorem geo_end (g : GeoCut U W K e u) (h : GeoHigh U W K e u D)
    (gen : General D S) (big : anchoredCap U e (insert e W) + K.card < S.card)
    (vw : v ∈ W) (zw : z ∈ W) (ev : D e v) (vz : U v z) (ez : ¬ U e z)
    (out : ∀ x ∈ S ∩ W, U e x → D e x)
    (cross : ∀ r ∈ S ∩ W, ¬ U e r → ∀ n ∈ W, U e n → ¬ D r n)
    (early : ∀ r ∈ S ∩ W, r ≠ z → ¬ U e r → ¬ D r z)
    (zfirst : ∀ x ∈ S ∩ W, ∀ y ∈ S ∩ W, x ≠ z → y ≠ z →
      (U e x ↔ U e y) → D x y → U z y → U z x)
    (vfirst : ∀ x ∈ S ∩ W, ∀ y ∈ S ∩ W, x ≠ z → y ≠ z →
      (U e x ↔ U e y) → (U z x ↔ U z y) → D x y → U v y → U v x) :
    False := by
  have o := h.cut.o
  have edge := (o _ _).1 ev
  have tr : TransitiveOn D (S ∩ W) := fun x hx y hy w hw =>
    general_transitive o gen x (inter_subset_left hx) y (inter_subset_left hy)
      w (inter_subset_left hw)
  have sep := geo_cross g h gen big out cross
  have same : ∀ x ∈ S ∩ W, ∀ y ∈ S ∩ W, D x y → (U e x ↔ U e y) := by
    intro x hx y hy xy
    have link := (o _ _).1 xy
    exact ⟨fun ex => by_contra fun ey => sep x hx ex y hy ey link,
      fun ey => by_contra fun ex => sep y hy ey x hx ex ((g.sym _ _).mp link)⟩
  have when_out (zt : z ∉ S ∩ W) :
      ∀ x ∈ S ∩ W, ∀ y ∈ S ∩ W, D x y → U z y → U z x :=
    fun x hx y hy xy => zfirst x hx y hy (fun eq => zt (eq ▸ hx))
      (fun eq => zt (eq ▸ hy)) (same x hx y hy xy) xy
  have small : (S ∩ W).card + 2 ≤ anchoredCap U e (insert e W) := by
    by_cases zt : z ∈ S ∩ W
    case neg => exact add_pair g o inter_subset_right tr zw zt same (when_out zt)
    have vt : v ∉ S ∩ W := fun hit => sep v hit edge z zt ez vz
    refine add_pair g o inter_subset_right tr vw vt same ?_
    intro x hx y hy xy vy
    by_cases xz : x = z
    · exact xz.symm ▸ vz
    have yz : y ≠ z := by
      rintro rfl
      exact early x hx xz (fun ex => ez ((same x hx _ hy xy).mp ex)) xy
    have eq := same x hx y hy xy
    refine vfirst x hx y hy xz yz eq ⟨?_, zfirst x hx y hy xz yz eq xy⟩ xy vy
    intro zx
    have far : ¬ U e x := fun ex => sep x hx ex z zt ez ((g.sym _ _).mp zx)
    have start := ((o z x).2.2 zx).resolve_right (early x hx xz far)
    exact (o z y).1 (tr z zt x hx y hy start xy)
  obtain ⟨us, es, eq, none⟩ := geo_count g h gen big out small
  have away : ∀ x ∈ S ∩ W, ¬ U v x := by
    intro x hx vx
    have step := ((o v x).2.2 vx).resolve_right (cross x hx (none x hx) v vw edge)
    exact geo_block g h gen us es vw ev x hx (none x hx) step
  have := add_three g o inter_subset_right tr vw zw edge vz ez none away
    (when_out (fun hit => away z hit vz))
  omega

end GPInterval.Rank.Pair
