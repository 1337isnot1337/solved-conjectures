import GPComponentSource
import GPTwinForce
import GPComponentTournament

/-!
# Forcing an outside order while preserving a clique orientation

Start with a largest transitive set off the clique and its attachments.
Its vertices and a maximum selection inside the clique coexist because
their two sets have no edges between them. Forcing an order outside
the clique then excludes one vertex from the selected outside part.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {X W H : Finset V} {p q : V} {t : ℕ}

/-- Orient each of the two selected pieces with outward boundary. -/
theorem component_seed (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (cut : Gap.Boundary U X p q) (eq : W = ((univ \ X).erase p).erase q) :
    ∃ E, Orients U E ∧ SourcePiece D E X ∧ cap U W + scoreOn D X ≤ score E := by
  obtain ⟨T, F, sub, of', tr, size⟩ := cap_attained U D o W
  have outside (v) (h : v ∈ T) : v ∉ X ∧ v ≠ p ∧ v ≠ q := by
    have := sub h
    rw [eq] at this
    obtain ⟨vq, mem⟩ := mem_erase.mp this
    obtain ⟨vp, rest⟩ := mem_erase.mp mem
    exact ⟨(mem_sdiff.mp rest).2, vp, vq⟩
  have tx : Disjoint T X := disjoint_left.mpr fun _ h => (outside _ h).1
  have sep (v) (hv : v ∈ T) (u) (hu : u ∈ X) (e : U v u) : False := by
    obtain ⟨vx, vp, vq⟩ := outside v hv
    exact (cut.adj _ hu _ ((sym _ _).mp e)).elim vx (fun h => h.elim vp vq)
  obtain ⟨L, ol, piece, _⟩ := add_source sym of' of' T
  obtain ⟨E, oe, ex, stay⟩ := add_source sym o ol X
  have et := piece.preserve oe tx sep sym stay
  obtain ⟨A, sa, ga, na⟩ := et.realize
  obtain ⟨B, sb, gb, nb⟩ := ex.realize
  have both := et.union sa ga gb (fun v hv => ex.separate tx.symm v (sb hv))
  have bound := score_bound E _ both
  have dis : Disjoint A B := (tx.mono_left sa).mono_right sb
  rw [card_union_of_disjoint dis, na, nb, transitive_score tr, size] at bound
  exact ⟨E, oe, ex, bound⟩

/-- An order on H rules out a full-capacity transitive selection there.
All arcs into X are fixed, so the same prescribed piece can still be used. -/
private theorem component_select (m : MissingDegree U t) (o : Orients U D)
    (cut : Gap.Boundary U X p q) (eq : W = ((univ \ X).erase p).erase q)
    (dis : Disjoint H X) (p3 : ContainsP3 U H) (lo : t ≤ cap U W + scoreOn D X) :
    ∃ G S, Orients U G ∧ SourcePiece D G X ∧ General G S ∧
      t < S.card ∧ (S ∩ H).card < cap U H := by
  obtain ⟨E, oe, ex, high⟩ := component_seed m.sym o cut eq
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := p3
  obtain ⟨r, inj, exclude⟩ := excluding_order U m.sym m.loopless _ ha hb hc ab bc ac no
  have missing : Bip.Missing U t := fun F f e => m.miss ⟨F, f, e⟩
  obtain ⟨G, S, og, same, g, big, fwd⟩ :=
    force_off m.sym missing oe (lo.trans high)
      (fun u v hv edge => ((ex u v hv).mp edge).1) dis r inj
  have gx : SourcePiece D G X := fun u v hv => (same u v hv).trans (ex u v hv)
  refine ⟨G, S, og, gx, g, big, exclude _ inter_subset_right G og ?_ ?_⟩
  · exact fun _ h _ h' _ h'' => general_transitive og g _ (inter_subset_left h)
      _ (inter_subset_left h') _ (inter_subset_left h'')
  exact fun _ h _ h' => fwd _ h _ (inter_subset_right h')

/-- Losing at most one place on removing p and q allows the forced
order to cover every vertex outside X. -/
theorem component_force (m : MissingDegree U t) (cl : Clique U X)
    (cut : Gap.Boundary U X p q) (eq : W = ((univ \ X).erase p).erase q)
    (p3 : ContainsP3 U (univ \ X)) (hi : cap U (univ \ X) < t)
    (near : cap U (univ \ X) ≤ cap U W + 1) : False := by
  obtain ⟨F, of'⟩ := simple_orientation U m.sym m.loopless
  have total := cap_growth U F of' (univ \ X) univ (subset_univ _)
  rw [Finset.sdiff_sdiff_eq_self (subset_univ _)] at total
  have := m.high
  obtain ⟨D, o, count⟩ :=
    clique_score m.sym m.loopless cl (t - cap U (univ \ X) + 1) (by omega) (by omega)
  obtain ⟨G, S, _, piece, g, big, small⟩ :=
    component_select m o cut eq sdiff_disjoint p3 (by omega)
  have := piece.bound g
  have sub : S \ X ⊆ S ∩ (univ \ X) := fun _ h => mem_inter.mpr
    ⟨sdiff_subset h, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩⟩
  have := card_le_card sub
  have := card_inter_add_card_sdiff S X
  omega

private theorem force_with_loss (m : MissingDegree U t) (cut : Gap.Boundary U X p q)
    (eq : W = ((univ \ X).erase p).erase q) (p3 : ContainsP3 U W)
    (o : Orients U D) (loss : Loss U D p X) (count : cap U W + scoreOn D X = t) : False := by
  have dis : Disjoint W X := by
    rw [eq]
    exact sdiff_disjoint.mono_left ((erase_subset _ _).trans (erase_subset _ _))
  obtain ⟨G, S, og, piece, g, big, small⟩ := component_select m o cut eq dis p3 count.ge
  have sub : S.erase p ⊆ insert q ((S ∩ W) ∪ (S ∩ X)) := by
    intro v hv
    obtain ⟨vp, vs⟩ := mem_erase.mp hv
    by_cases vq : v = q
    · exact mem_insert.mpr (.inl vq)
    apply mem_insert_of_mem
    by_cases vx : v ∈ X
    · exact mem_union_right _ (mem_inter.mpr ⟨vs, vx⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨vs, by simp [eq, vx, vp, vq]⟩)
  have bound := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le (S ∩ W) (S ∩ X)
  rw [card_erase_eq_ite] at bound
  split at bound
  · have := piece.loss og cut.px loss g ‹p ∈ S›
    omega
  have := piece.bound g
  omega

/-- When there is a mixed attachment, select an orientation of X
that loses a place whenever this attachment is selected. Then it
suffices to impose the excluding order on W alone. -/
theorem component_force_loss (m : MissingDegree U t) (cl : Clique U X)
    (cut : Gap.Boundary U X p q) (eq : W = ((univ \ X).erase p).erase q)
    (p3 : ContainsP3 U W) (mix : Mixed U p X)
    (lo : cap U W + 3 ≤ t) (hi : t ≤ cap U W + X.card) : False := by
  obtain ⟨D, o, size, loss⟩ :=
    loss_tournament m.sym m.loopless cl mix (t - cap U W) (by omega) (by omega)
  exact force_with_loss m cut eq p3 o loss (by omega)

end GPInterval.Rank.Pair
