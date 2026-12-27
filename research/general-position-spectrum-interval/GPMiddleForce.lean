import GPTwinGate
import GPMiddleReversal
import GPMiddleStart

/-!
# Forcing an order beside a separated path

The transitive witness on the far side contains x as a source. Keep
the arcs into the path and into x fixed while forcing the order on the
remaining vertices. After x is selected, moving it to the front gives
a second opportunity to force the same order.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {A B R : Finset V} {x q : V} {s : V → ℕ}

/-- Keep the prescribed orientation on R while preparing a geodesic
on A. No edge enters A together with the protected source x. -/
private theorem start_protected (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U A s) (sub : R ⊆ univ \ A) (xr : x ∈ R)
    (o : Orients U D) (tr : TransitiveOn D R) (src : ∀ v, U x v → D x v) :
    ∃ E, Orients U E ∧ Ranked E A s A.card ∧ R.card ≤ score E ∧
      ∀ u v, v ∈ insert x A → E u v → u ∈ insert x A := by
  have join : Join U ∅ := ⟨sym, by simp⟩
  have sep (v : V) (h : v ∈ R) : v ∉ A := (mem_sdiff.mp (sub h)).2
  obtain ⟨F, of', prep, rank⟩ := prepare_order U D ∅ A R join o
    (fun v h => ⟨notMem_empty _, sep v h⟩) tr s ord
  rw [empty_sdiff, empty_union] at prep
  let E : Arcs V := fun u v => if u ∈ R ∧ v ∈ R then D u v else F u v
  have oe : Orients U E := by
    intro u v
    by_cases h : u ∈ R ∧ v ∈ R
    · simpa only [E, ite_eq_left h, ite_eq_left h.symm] using o u v
    have k : ¬ (v ∈ R ∧ u ∈ R) := fun e => h e.symm
    simpa only [E, ite_eq_right h, ite_eq_right k] using of' u v
  have same (u v : V) (va : v ∈ A) : E u v ↔ F u v := by
    simp [E, show v ∉ R from fun h => sep v h va]
  have eRank : Ranked E A s A.card :=
    ⟨rank.lt, rank.onto, fun u hu v hv h => (same _ _ hv).mpr (rank.next u hu v hv h),
      fun u v hv e => rank.step u v hv ((same _ _ hv).mp e)⟩
  have pe : Prepared U E ∅ A R := by
    refine ⟨sep, ?_, by simp, ?_, ?_⟩
    · intro u hu v hv e
      simpa [E, show u ∉ R from fun h => sep u h hu] using prep.out u hu v hv e
    · intro u hu v hv e
      by_contra h
      exact h (prep.barrier u hu v hv (by simpa [E, h] using e))
    intro u hu v hv w hw
    simpa [E, hu, hv, hw] using tr u hu v hv w hw
  have g := prepared_general U E ∅ A R ∅ join oe pe (empty_subset _) (empty_subset _) (by simp)
  rw [empty_union] at g
  refine ⟨E, oe, eRank, score_bound E _ g, ?_⟩
  intro u v hv e
  rcases mem_insert.mp hv with rfl | va
  · by_cases ua : u ∈ A
    · exact mem_insert_of_mem ua
    have ur := pe.barrier u ua _ xr e
    have xu := src u ((sym _ _).mp ((oe _ _).1 e))
    exact ((oe _ _).2.1 e (by simpa [E, xr, ur] using xu)).elim
  exact mem_insert_of_mem (eRank.step _ _ va e).1

omit [Fintype V] in
private theorem middle_prepend (ord : PathOrder U A s) (xa : x ∉ A)
    (head : ∀ y ∈ A, s y = 0 → U x y) :
    ∃ r, PathOrder U (insert x A) r ∧ r x = 0 ∧ ∀ y ∈ A, r y = 1 + s y := by
  let r (y : V) := if y = x then 0 else 1 + s y
  have zero : r x = 0 := ite_eq_left rfl
  have rest (y : V) (hy : y ∈ A) : r y = 1 + s y := ite_eq_right (fun h : y = x => xa (h ▸ hy))
  have size := card_insert_of_notMem xa
  refine ⟨r, ⟨?_, ?_, ?_, ?_⟩, zero, rest⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | h
    · omega
    rw [rest _ h]
    have := ord.lt _ h
    omega
  · rintro (_ | j) hj
    · exact ⟨x, mem_insert_self .., zero⟩
    obtain ⟨u, hu, step⟩ := ord.onto j (by omega)
    exact ⟨u, mem_insert_of_mem hu, by rw [rest _ hu, step]; omega⟩
  · intro u hu v hv eq
    rcases mem_insert.mp hu with rfl | ha <;> rcases mem_insert.mp hv with rfl | hb
    · rfl
    · have := rest _ hb
      omega
    · have := rest _ ha
      omega
    exact ord.inj _ ha _ hb (by rw [rest _ ha, rest _ hb] at eq; omega)
  intro u hu v hv next
  rcases mem_insert.mp hv with rfl | va
  · omega
  rw [rest _ va] at next
  rcases mem_insert.mp hu with rfl | ua
  · exact head _ va (by omega)
  rw [rest _ ua] at next
  exact ord.next _ ua _ va (by omega)

/-- Prepending x only changes arcs from x into A. A newly entered
vertex outside A is either directly reachable from x or reached
after passing back through the predecessor of x. -/
private theorem middle_reverse {S : Finset V} {t : ℕ}
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U A s) (xa : x ∉ A) (head : ∀ y ∈ A, s y = 0 → U x y)
    (barrier : ∀ a ∈ A, U x a → ∀ b ∈ A, ∀ w, w ∉ A → w ≠ x → U b w → s a ≤ s b ∨ w = q)
    (o : Orients U D) (rank : Ranked D A s A.card)
    (closed : ∀ u v, v ∈ insert x A → D u v → u ∈ insert x A)
    (xq : U x q) (qa : q ∉ A) (g : General D S) (xs : x ∈ S)
    (two : (S ∩ A).card ≤ 2) (hi : t < S.card) :
    ∃ E, Bip.State U ((univ \ A).erase x) E ∧ t ≤ score E := by
  obtain ⟨r, path, first, offset⟩ := middle_prepend ord xa head
  have res : Ranked (restricted D A) A s A.card :=
    ⟨rank.lt, rank.onto, fun u hu v hv e => ⟨rank.next _ hu _ hv e, hu, hv⟩,
      fun u v hv e => rank.step u v hv e.1⟩
  obtain ⟨E, oe, same, next⟩ := extend_rank sym loopless o xa res
    (fun u v hv e => .inr (rank.step _ _ hv e).1) path first offset
  have right {a : V} (e : E a x) : a ∈ A := by
    have ax : a ≠ x := by rintro rfl; exact loopless _ ((oe _ _).1 e)
    exact (mem_insert.mp (next.step _ _ (mem_insert_self ..) e).1).resolve_left ax
  have noReturn {b : V} (hb : b ∉ A) (edge : E x b) : D x b := by
    apply ((o _ _).2.2 ((oe _ _).1 edge)).resolve_right
    intro d
    have bx : b ≠ x := by rintro rfl; exact loopless _ ((o _ _).1 d)
    exact hb ((mem_insert.mp (closed _ _ (mem_insert_self ..) d)).resolve_left bx)
  have changed (a b) (edge : E a b) (fresh : ¬ D a b) : a = x ∧ b ∈ A := by
    by_cases ax : a = x
    · subst a
      exact ⟨rfl, Classical.byContradiction fun h => fresh (noReturn h edge)⟩
    by_cases bx : b = x
    · subst b
      have aa := right edge
      have adj := (o _ _).2.2 ((oe _ _).1 edge)
      exact (fresh (adj.resolve_right fun e => xa (rank.step _ _ aa e).1)).elim
    exact (fresh ((same _ _ ax bx).mpr edge)).elim
  have gate (a) (e : E a x) (b) (hb : b ∈ A) (w) (wa : w ∉ A) (wx : w ≠ x) (bw : E b w) :
      r a ≤ r b ∨ E x w := by
    have aa := right e
    rcases barrier _ aa ((sym _ _).mp ((oe _ _).1 e)) _ hb _ wa wx ((oe _ _).1 bw) with le | wq
    · left
      rw [offset _ aa, offset _ hb]
      omega
    subst w
    exact .inr (((oe _ _).2.2 xq).resolve_right (fun h => qa (right h)))
  have keep := middle_transfer o oe xa same changed path next first gate g xs two
  have sz := score_bound E _ keep
  have := card_erase_add_one xs
  refine ⟨E, ⟨oe, ?_⟩, by omega⟩
  rw [sdiff_erase (mem_univ x), Finset.sdiff_sdiff_eq_self (subset_univ _)]
  exact ⟨r, path, next⟩

/-- Prepend x to a path with an exit q. If each exit from the path,
other than to x and q, is at least as late as every neighbour of x
on the path, the capacity of the complement is attained whenever
the complement minus x contains an induced three-vertex path. -/
theorem middle_gate (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U A s) (xa : x ∉ A) (qa : q ∉ A)
    (head : ∀ y ∈ A, s y = 0 → U x y)
    (only : ∀ y ∈ univ \ A, U x y ↔ y = q)
    (barrier : ∀ a ∈ A, U x a → ∀ b ∈ A, ∀ w, w ∉ A → w ≠ x → U b w → s a ≤ s b ∨ w = q)
    (bad : ContainsP3 U ((univ \ A).erase x)) :
    ∃ D, Orients U D ∧ score D = cap U (univ \ A) := by
  by_contra no
  have miss : Bip.Missing U (cap U (univ \ A)) := fun D o e => no ⟨D, o, e⟩
  let B := (univ \ A).erase x
  have xb : x ∉ B := notMem_erase _ _
  have xq := (only q (mem_sdiff.mpr ⟨mem_univ _, qa⟩)).mpr rfl
  have qx : q ≠ x := by rintro rfl; exact loopless _ xq
  have qb : q ∈ B := by simp [B, qa, qx]
  have onlyB (u) (h : u ∈ B) : U x u ↔ u = q := only u (mem_of_mem_erase h)
  have eq : insert x B = univ \ A := insert_erase (mem_sdiff.mpr ⟨mem_univ _, xa⟩)
  have size := middle_anchor_ge sym loopless xb onlyB
  obtain ⟨R, sub, xr, sz, D, o, tr, src⟩ :=
    middle_anchor sym loopless xb (fun u hu => (onlyB u hu).mp)
  rw [eq] at sub size
  have low := sz.symm.trans_le (trans_bound o sub tr)
  obtain ⟨F, of', rank, lower, closedF⟩ := start_protected sym ord sub xr o tr src
  obtain ⟨k, inj, small⟩ := leaf_order sym loopless qb bad
  have dis : Disjoint B (insert x A) := by
    apply disjoint_left.mpr
    intro u hu h
    obtain ⟨ne, out⟩ := mem_erase.mp hu
    exact (mem_sdiff.mp out).2 ((mem_insert.mp h).resolve_left ne)
  obtain ⟨E, S, oe, fixed, g, big, fwd⟩ :=
    force_off sym miss of' (size.trans (sz.symm.trans_le lower)) closedF dis k inj
  have eRank : Ranked E A s A.card :=
    ⟨rank.lt, rank.onto, fun u hu v hv e =>
      (fixed _ _ (mem_insert_of_mem hv)).mpr (rank.next _ hu _ hv e),
      fun u v hv e => rank.step u v hv ((fixed _ _ (mem_insert_of_mem hv)).mp e)⟩
  have closed (u v) (hv : v ∈ insert x A) (e : E u v) : u ∈ insert x A :=
    closedF _ _ hv ((fixed _ _ hv).mp e)
  have state : Bip.State U (univ \ A) E := by
    refine ⟨oe, ?_⟩
    rw [Finset.sdiff_sdiff_eq_self (subset_univ _)]
    exact ⟨s, ord, eRank⟩
  have two : (S ∩ A).card ≤ 2 := by
    have sub' : S ∩ A ⊆ S \ (univ \ A) := fun _ h =>
      mem_sdiff.mpr ⟨(mem_inter.mp h).1, fun t => (mem_sdiff.mp t).2 (mem_inter.mp h).2⟩
    exact (card_le_card sub').trans (state.path_count g)
  have few := small (S ∩ B) inter_subset_right E oe
    (fun _ h _ h' _ h'' => general_transitive oe g _ (inter_subset_left h)
      _ (inter_subset_left h') _ (inter_subset_left h''))
    (fun u hu v hv => fwd _ hu _ (inter_subset_right hv))
  have xs : x ∈ S := by
    by_contra h
    have subset : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
      intro u hu
      by_cases ua : u ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hu, ua⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨hu, mem_erase.mpr
        ⟨fun e => h (e ▸ hu), mem_sdiff.mpr ⟨mem_univ _, ua⟩⟩⟩)
    have := (card_le_card subset).trans (card_union_le _ _)
    omega
  obtain ⟨L, st, hi⟩ := middle_reverse sym loopless ord xa head barrier oe eRank closed xq qa
    g xs two big
  obtain ⟨T, subT, G, og, tg, fw, many⟩ := selected_order U sym B k inj st hi miss
  have := small T subT G og tg fw
  omega

end GPInterval.Rank.Pair
