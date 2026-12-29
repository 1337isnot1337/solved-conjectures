import GPSplit

/-!
# Exactly two selections away from a split

If every spanning path starts with two noncontacts, apply the suffix
construction with d = 2. Otherwise a second vertex is a contact.
Direct the interior of that path towards this contact, with every
edge between the interior and the two endpoints going outwards.
Only the endpoints then fail to reach the sink.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {A B K S : Finset V} {a b x : V} {r : V → ℕ}

/-- A path directed towards a final contact lets every vertex reach b. -/
private theorem four_reach (sub : K ⊆ A) (ord : PathOrder U K r)
    (rank : Ranked D K r K.card) (hx : x ∈ K) (xb : U x b)
    (last : ∀ y ∈ K, r y ≤ r x) (y : V) (hy : y ∈ K) :
    ∃ n, Walk (sideWithSink U D A b) n y b := by
  induction dist : r x - r y generalizing y with
  | zero =>
    have := last y hy
    have eq := ord.inj y hy x hx (by omega)
    subst y
    exact ⟨1, b, .inr ⟨sub hx, rfl, xb⟩, rfl⟩
  | succ n ih =>
    have := rank.lt x hx
    obtain ⟨v, hv, rv⟩ := rank.onto (r y + 1) (by omega)
    obtain ⟨k, w⟩ := ih v hv (by omega)
    exact ⟨k + 1, v, .inl ⟨rank.next y hy v hv rv.symm, sub hy, sub hv⟩, w⟩

variable [Fintype V] [DecidableEq V]

/-- Orient K as a geodesic with its last vertex at a contact. No arc
from the two noncontacts outside K can enter K. -/
private theorem four_interior (cut : SplitCut U A B a b)
    (dis : Disjoint K S) (cover : K ∪ S = A) (size : S.card = 2)
    (no : ∀ y ∈ S, ¬ U y b) (ord : PathOrder U K r) (hx : x ∈ K) (xb : U x b)
    (last : ∀ y ∈ K, r y ≤ r x) :
    ∃ D, Orients U D ∧ scoreOn D A ≤ 4 ∧ awayScore U D A b = 2 := by
  obtain ⟨F, o⟩ := simple_orientation U cut.sym cut.loopless
  obtain ⟨D, d, _, rank⟩ := prepare_order U F ∅ K ∅ ⟨cut.sym, by simp⟩ o
    (by simp) (by simp [TransitiveOn]) _ ord
  have ka : K ⊆ A := cover ▸ subset_union_left
  have sa : S ⊆ A := cover ▸ subset_union_right
  have cover' (y : V) (hy : y ∈ A) : y ∈ K ∨ y ∈ S :=
    mem_union.mp (cover.symm ▸ hy)
  refine ⟨D, d, ?_, le_antisymm ?_ ?_⟩
  · have piece : SourcePiece D D K :=
      fun u v hv => ⟨fun e => ⟨(rank.step u v hv e).1, e⟩, And.right⟩
    have bound := (join_bounds (F := D) dis piece (fun _ _ _ _ => Iff.rfl)).2.2
    rw [cover] at bound
    have small := path_score_le ord rank
    obtain ⟨T, sub, _, eq⟩ := scoreOn_max D S
    have := card_le_card sub
    omega
  · obtain ⟨T, sub, _, away, eq⟩ := awayScore_max U D A b
    have ts : T ⊆ S := by
      intro y hy
      refine (cover' y (sub hy)).resolve_left fun yk => ?_
      obtain ⟨n, w⟩ := four_reach ka ord rank hx xb last y yk
      exact away y hy n w
    exact eq.symm.trans_le ((card_le_card ts).trans_eq size)
  have gen : General (restricted D A) S := by
    intro u hu v hv w hw uv vw uw
    have := two_lt_card_iff.mpr ⟨u, v, w, hu, hv, hw, uv, uw, vw⟩
    omega
  have away : Away U D A b S := by
    intro y hy n
    induction n generalizing y with
    | zero =>
      exact ne_of_mem_of_not_mem (sa hy) (disjoint_right.mp cut.dis cut.hb)
    | succ n ih =>
      rintro ⟨v, ⟨e, _, hv⟩ | ⟨_, _, touch⟩, rest⟩
      · exact ih v ((cover' v hv).resolve_left fun vk =>
          disjoint_right.mp dis hy (rank.step y v vk e).1) rest
      exact no y hy touch
  exact size.symm.trans_le (awayScore_bound U D A b S sa gen away)

private theorem four_second (cut : SplitCut U A B a b)
    (hard : ∀ r, PathOrder U A r → ∀ y ∈ A, r y = 0 → ¬ U y b)
    (ord : PathOrder U A r) (hx : x ∈ A) (second : r x = 1) (xb : U x b) :
    ∃ D, Orients U D ∧ scoreOn D A ≤ 4 ∧ awayScore U D A b = 2 := by
  have big := ord.lt x hx
  obtain ⟨L, hL, first⟩ := ord.onto 0 (by omega)
  obtain ⟨R, hR, last⟩ := ord.onto (A.card - 1) (by omega)
  have lr : L ≠ R := fun h => by rw [h] at first; omega
  have nl := hard _ ord L hL first
  have nr := hard _ (turn_segment cut.sym ord) R hR (by omega)
  have hR' := mem_erase.mpr ⟨lr.symm, hR⟩
  have sz := card_erase_add_one hL
  have rev := turn_segment cut.sym (drop_start ord hL first)
  have interior := drop_start rev hR' (by omega)
  let K := (A.erase L).erase R
  have dis : Disjoint K {L, R} := by simp [K]
  have cover : K ∪ {L, R} = A := by
    rw [union_comm, insert_union, singleton_union]
    exact (congrArg (insert L) (insert_erase hR')).trans (insert_erase hL)
  have no : ∀ y ∈ ({L, R} : Finset V), ¬ U y b := by
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact nl
    obtain rfl := mem_singleton.mp h
    exact nr
  have xk : x ∈ K := mem_erase.mpr ⟨fun eq => nr (eq ▸ xb),
    mem_erase.mpr ⟨fun eq => nl (eq ▸ xb), hx⟩⟩
  refine four_interior cut dis cover (card_pair lr) no interior xk xb ?_
  intro y _
  omega

/-- If no Hamilton path has a contact endpoint, exactly two vertices
can be selected away from b while the full score on A is at most four. -/
theorem four_away (cut : SplitCut U A B a b) (path : HasPath U A)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b) :
    ∃ D, Orients U D ∧ scoreOn D A ≤ 4 ∧ awayScore U D A b = 2 := by
  by_cases second : ∃ r, PathOrder U A r ∧ ∃ x ∈ A, r x = 1 ∧ U x b
  · obtain ⟨_, ord, _, hx, pos, xb⟩ := second
    exact four_second cut hard ord hx pos xb
  have big : 2 ≤ A.card := by
    obtain ⟨r, ord⟩ := path
    have := ord.lt a cut.ha
    have ne : r a ≠ 0 := fun eq => hard _ ord a cut.ha eq cut.ab
    omega
  refine split_tail cut path 2 le_rfl big ?_
  intro r ord
  constructor
  · intro x hx y hy ne
    obtain ⟨xa, xlt⟩ := mem_filter.mp hx
    obtain ⟨ya, ylt⟩ := mem_filter.mp hy
    have diff : r x ≠ r y := fun eq => ne (ord.inj x xa y ya eq)
    by_cases h : r x + 1 = r y
    · exact ord.next x xa y ya h
    exact (cut.sym x y).mpr (ord.next y ya x xa (by omega))
  intro x hx e
  obtain ⟨xa, xlt⟩ := mem_filter.mp hx
  have xb := (cut.sym b x).mp e
  have ne : r x ≠ 0 := fun eq => hard _ ord x xa eq xb
  exact second ⟨r, ord, x, xa, by omega, xb⟩

end GPInterval.Rank.Pair.Top
