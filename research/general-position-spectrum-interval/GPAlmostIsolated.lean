import GPHamilton
import GPInducedSide

/-! # An isolated vertex outside a spanning path -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An isolated vertex contributes exactly one to every score. -/
theorem isolated_score (D : Arcs V) (z : V)
    (dead : ∀ u v, D u v → u ≠ z ∧ v ≠ z) :
    score D = scoreOn D (univ \ {z}) + 1 := by
  let A : Finset V := univ \ {z}
  have inside (v : V) : v ∈ A ↔ v ≠ z := by simp [A]
  have eq : restricted D A = D := by
    funext u v
    exact propext ⟨And.left, fun h =>
      ⟨h, (inside u).mpr (dead _ _ h).1, (inside v).mpr (dead _ _ h).2⟩⟩
  change score D = scoreOn D A + 1
  apply le_antisymm
  · obtain ⟨S, g, size⟩ := score_max D
    have sub : S \ {z} ⊆ A := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    have gen : General (restricted D A) (S \ {z}) := by
      rw [eq]
      exact fun u hu v hv w hw => g u (sdiff_subset hu) v (sdiff_subset hv) w (sdiff_subset hw)
    have bd := card_le_card_sdiff_add_card (s := S) (t := ({z} : Finset V))
    rw [card_singleton, size] at bd
    exact bd.trans (Nat.add_le_add_right (scoreOn_bound D A _ sub gen) _)
  obtain ⟨T, sub, g, size⟩ := scoreOn_max D A
  rw [eq] at g
  have ends {u v : V} {n : ℕ} (uv : u ≠ v) (h : Walk D n u v) : u ≠ z ∧ v ≠ z := by
    cases n with
    | zero => exact (uv h).elim
    | succ n =>
      obtain ⟨_, _, last⟩ := Two.last_arc h
      obtain ⟨_, first, _⟩ := h
      exact ⟨(dead _ _ first).1, (dead _ _ last).2⟩
  have gen : General D (insert z T) := by
    intro u hu v hv w hw uv vw uw bet
    obtain ⟨m, n, p, q, short⟩ := bet
    obtain ⟨uz, vz⟩ := ends uv p
    have wz := (ends vw q).2
    exact g u ((mem_insert.mp hu).resolve_left uz) v ((mem_insert.mp hv).resolve_left vz)
      w ((mem_insert.mp hw).resolve_left wz) uv vw uw ⟨m, n, p, q, short⟩
  have out : z ∉ T := fun h => (inside z).mp (sub h) rfl
  simpa only [card_insert_of_notMem out, size] using score_bound D _ gen

/-- Restrict an optimal transitive set first to A, then regard A as
the entire vertex type. At most the vertex z is lost. -/
private theorem cap_without {U D : Arcs V} (o : Orients U D) (z : V)
    {A : Finset V} (cover : A = univ \ {z}) :
    cap U univ ≤ cap (fun u v : ↥A => U u v) univ + 1 := by
  have step := cap_growth U D o A univ (subset_univ _)
  have one : univ \ A = {z} := by ext v; simp [cover]
  rw [one, card_singleton] at step
  obtain ⟨T, E, sub, oe, tr, size⟩ := cap_attained U D o A
  let f : ↥T ↪ ↥A := ⟨fun v => ⟨v, sub v.2⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun x : ↥A => x.val) eq)⟩
  have ht : TransitiveOn (fun u v : ↥A => E u v) (T.attach.map f) := by
    intro u hu v hv w hw
    obtain ⟨u, _, rfl⟩ := mem_map.mp hu
    obtain ⟨v, _, rfl⟩ := mem_map.mp hv
    obtain ⟨w, _, rfl⟩ := mem_map.mp hw
    exact tr u u.2 v v.2 w w.2
  have bound := Pair.trans_bound (U := fun u v : ↥A => U u v)
    (fun u v => oe u v) (subset_univ _) ht
  rw [card_map, card_attach, size] at bound
  exact step.trans (Nat.add_le_add_right bound _)

/-- Apply the Hamilton path theorem on the other vertices, then
extend the resulting orientation by adjoining the isolated vertex. -/
theorem omitted_isolated_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (z : V) (isol : ∀ v, ¬ U z v)
    (path : HasPath U (univ \ {z})) (t : ℕ) (lo : 3 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  let A : Finset V := univ \ {z}
  let W : Arcs ↥A := fun u v => U u v
  obtain ⟨r, ord⟩ := path
  have span : HasPath W univ := by
    refine ⟨fun u => r u, ?_, ?_, ?_, ?_⟩
    · intro u _
      rw [card_univ, Fintype.card_coe]
      exact ord.lt _ u.2
    · intro j hj
      rw [card_univ, Fintype.card_coe] at hj
      obtain ⟨u, hu, eq⟩ := ord.onto _ hj
      exact ⟨⟨u, hu⟩, mem_univ _, eq⟩
    · exact fun u _ v _ eq => Subtype.ext (ord.inj _ u.2 _ v.2 eq)
    exact fun u _ v _ => ord.next _ u.2 _ v.2
  obtain ⟨F, of'⟩ := simple_orientation U sym loopless
  have top : t ≤ cap W univ + 1 := hi.trans (cap_without of' z rfl)
  have size : 2 ≤ Fintype.card ↥A := by
    have bound := Pair.capacity_le_card W univ
    rw [card_univ] at bound
    omega
  obtain ⟨E, oe, sizeE⟩ := (traceable_spectrum W (fun u v => sym u v)
    (fun u => loopless u) span size (t - 1)).mpr ⟨by omega, by omega⟩
  let D : Arcs V := fun u v => ∃ hu : u ∈ A, ∃ hv : v ∈ A, E ⟨u, hu⟩ ⟨v, hv⟩
  have inside (u : V) : u ∈ A ↔ u ≠ z := by simp [A]
  have od : Orients U D := by
    intro u v
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hu, hv, uv⟩
      exact (oe ⟨u, hu⟩ ⟨v, hv⟩).1 uv
    · rintro ⟨hu, hv, uv⟩ ⟨_, _, vu⟩
      exact (oe ⟨u, hu⟩ ⟨v, hv⟩).2.1 uv vu
    intro uv
    have hu := (inside u).mpr (fun eq => isol v (eq ▸ uv))
    have hv := (inside v).mpr (fun eq => isol u (eq ▸ (sym _ _).mp uv))
    exact ((oe ⟨u, hu⟩ ⟨v, hv⟩).2.2 uv).imp
      (fun h => ⟨hu, hv, h⟩) (fun h => ⟨hv, hu, h⟩)
  have dead : ∀ u v, D u v → u ≠ z ∧ v ≠ z := by
    rintro u v ⟨hu, hv, _⟩
    exact ⟨(inside u).mp hu, (inside v).mp hv⟩
  have equal : scoreOn D A = score E := by
    apply scoreOn_subtype
    intro u v
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨u.2, v.2, h⟩⟩
  refine ⟨D, od, ?_⟩
  rw [isolated_score D z dead, equal, sizeE]
  omega

end GPInterval.Rank
