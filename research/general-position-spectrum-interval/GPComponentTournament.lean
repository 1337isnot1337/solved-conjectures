import GPComponentThree
import GPComponentSource
import GPInducedSide

/-!
# A tournament forcing a selected arc between two parts of a clique

A universal source or sink adds one to the score and belongs to every
maximum set. Two such vertices at opposite ends force the required arc.
For score three on small cliques one extreme vertex suffices.
-/

namespace GPInterval.Rank.Pair
open Finset
open scoped Classical

variable {V : Type*} {U D E : Arcs V} {X S : Finset V} {x a b p : V}

/-- Realize any allowed clique score, keeping an orientation of the
whole graph available. -/
theorem clique_score [Fintype V] (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U X) (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ X.card) :
    ∃ D, Orients U D ∧ scoreOn D X = s := by
  obtain ⟨F, edges, size⟩ := complete_score (V := ↥X) s lo (by rwa [Fintype.card_coe])
  obtain ⟨L, ol⟩ := simple_orientation U sym loopless
  let E : Arcs V := fun u v =>
    if h : u ∈ X ∧ v ∈ X then F ⟨u,h.1⟩ ⟨v,h.2⟩ else L u v
  refine ⟨E, ?_, (scoreOn_subtype (E := F) (fun u v => ?_)).trans size⟩
  · intro u v
    by_cases h : u ∈ X ∧ v ∈ X
    · simp only [E, dite_eq_left h, dite_eq_left h.symm]
      obtain ⟨inside, asymm, cover⟩ := edges ⟨u,h.1⟩ ⟨v,h.2⟩
      have ne : U u v → u ≠ v := fun h e => loopless v (e ▸ h)
      exact ⟨fun uv => cl u h.1 v h.2 (fun eq => inside uv (Subtype.ext eq)), asymm,
        fun uv => cover (fun eq => ne uv (congrArg Subtype.val eq))⟩
    have hv : ¬ (v ∈ X ∧ u ∈ X) := fun hv => h hv.symm
    simpa only [E, dite_eq_right h, dite_eq_right hv] using ol u v
  simp only [E, dite_eq_left (And.intro u.2 v.2)]

/-- At full score put every non-neighbour before every neighbour of p. -/
theorem loss_transitive [Fintype V] (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (cl : Clique U X) (mix : Mixed U p X) :
    ∃ D, Orients U D ∧ TransitiveOn D X ∧ Loss U D p X := by
  obtain ⟨D, o, key, step⟩ := key_order sym loopless (fun v => if U v p then 0 else 1)
  have tr : TransitiveOn D X := by
    intro u hu v _ w hw uv vw
    obtain ⟨ne, arc⟩ := step _ _ _ uv vw
    exact arc (cl u hu w hw ne)
  refine ⟨D, o, tr, ?_⟩
  intro T sub _ size
  have eq : T = X := eq_of_subset_of_card_le sub (size.trans (transitive_score tr)).symm.le
  subst T
  obtain ⟨⟨a, ha, ap⟩, d, hd, dp⟩ := mix
  have da : d ≠ a := fun eq => dp (eq.symm ▸ ap)
  refine ⟨d, hd, a, ha, dp, ap, ((o _ _).2.2 (cl _ hd _ ha da)).resolve_right ?_⟩
  intro back
  simpa [dp, ap] using key a d back

variable [DecidableEq V]

/-- Adding a source adjacent to the entire clique has no effect on
general position among the remaining vertices. -/
private theorem source_iff (hx : x ∈ X) (same : Outside D E x)
    (src : ∀ v, ¬ E v x) (out : ∀ v ∈ X, v ≠ x → E x v) (sub : S ⊆ X) :
    General (restricted E X) S ↔ General (restricted D (X.erase x)) (S.erase x) := by
  have away : Outside (restricted D (X.erase x)) (restricted E X) x := by
    intro u v ux vx
    simp only [restricted, mem_erase, and_iff_right ux, and_iff_right vx, same u v ux vx]
  have orig : ∀ u, ¬ restricted D (X.erase x) u x :=
    fun _ e => notMem_erase _ _ e.2.2
  have new : ∀ u, ¬ restricted E X u x := fun u e => src u e.1
  have back : Outside (restricted E X) (restricted D (X.erase x)) x :=
    fun u v hu hv => (away u v hu hv).symm
  have cmp (u v w : V) (ux : u ≠ x) (vx : v ≠ x) :
      Between (restricted D (X.erase x)) u v w ↔ Between (restricted E X) u v w := by
    have agree (a b : V) (ax : a ≠ x) (n : ℕ) :
        Walk (restricted D (X.erase x)) n a b ↔ Walk (restricted E X) n a b :=
      ⟨Track.source_walk away orig ax, Track.source_walk back new ax⟩
    simp only [Between, agree u v ux, agree v w vx, agree u w ux]
  constructor
  · intro g u hu v hv w hw uv vw uw ev
    exact g u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) w (mem_of_mem_erase hw) uv vw uw
      ((cmp u v w (mem_erase.mp hu).1 (mem_erase.mp hv).1).mp ev)
  rintro g u hu v hv w hw uv vw uw ev
  obtain ⟨i,j,l,r,short⟩ := show Between (restricted E X) u v w from ev
  have pos : i ≠ 0 := by rintro rfl; exact uv l
  have pos' : j ≠ 0 := by rintro rfl; exact vw r
  have ux : u ≠ x := by
    rintro rfl
    exact short 1 (by omega) ⟨w, ⟨out _ (sub hw) uw.symm, hx, sub hw⟩, rfl⟩
  have endpt {a b : V} {n : ℕ} (nz : n ≠ 0) (path : Walk (restricted E X) n a b) : b ≠ x := by
    rintro rfl
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨c, _, edge⟩ := Two.last_arc path
      exact new c edge
  have vx := endpt pos l
  exact g _ (mem_erase.mpr ⟨ux,hu⟩) _ (mem_erase.mpr ⟨vx,hv⟩)
    _ (mem_erase.mpr ⟨endpt pos' r,hw⟩) uv vw uw ((cmp u v w ux vx).mpr ev)

private theorem place_source (sym : ∀ u v, U u v ↔ U v u) (cl : Clique U X)
    (hx : x ∈ X) (o : Orients U D) :
    ∃ E, Orients U E ∧ (∀ v ∈ X, v ≠ x → E x v) ∧
      ∀ T ⊆ X, General (restricted E X) T ↔ General (restricted D (X.erase x)) (T.erase x) := by
  obtain ⟨E, oe, same, src, _⟩ := Track.make_source U D sym o x {x}
    (by simp [General]) (mem_singleton_self _)
  have out (v : V) (hv : v ∈ X) (vx : v ≠ x) : E x v :=
    ((oe _ _).2.2 (cl _ hx _ hv vx.symm)).resolve_right (src _)
  exact ⟨E, oe, out, fun _ sub => source_iff hx same src out sub⟩

omit [DecidableEq V] in
private theorem reverse_general (D : Arcs V) (X S : Finset V) :
    General (restricted (Bip.rev D) X) S ↔ General (restricted D X) S := by
  have eq : restricted (Bip.rev D) X = Bip.rev (restricted D X) := by
    funext u v
    simp only [restricted, Bip.rev, show u ∈ X ∧ v ∈ X ↔ v ∈ X ∧ u ∈ X from and_comm]
  rw [eq]
  exact ⟨fun g => Bip.general_rev g, fun g => Bip.general_rev g⟩

private theorem place_sink (sym : ∀ u v, U u v ↔ U v u) (cl : Clique U X)
    (hx : x ∈ X) (o : Orients U D) :
    ∃ E, Orients U E ∧ (∀ v ∈ X, v ≠ x → E v x) ∧
      ∀ T ⊆ X, General (restricted E X) T ↔ General (restricted D (X.erase x)) (T.erase x) := by
  obtain ⟨E, oe, out, part⟩ := place_source sym cl hx (Bip.orients_rev sym o)
  refine ⟨Bip.rev E, Bip.orients_rev sym oe, out, fun T sub => ?_⟩
  rw [reverse_general, part T sub, reverse_general]


private theorem extreme_size (hx : x ∈ X)
    (part : ∀ T ⊆ X, General (restricted E X) T ↔ General (restricted D (X.erase x)) (T.erase x)) :
    scoreOn E X = scoreOn D (X.erase x) + 1 ∧
    ∀ T ⊆ X, General (restricted E X) T → T.card = scoreOn E X →
      x ∈ T ∧ (T.erase x).card = scoreOn D (X.erase x) := by
  have bound (T : Finset V) (sub : T ⊆ X) (g : General (restricted E X) T) :
      (T.erase x).card ≤ scoreOn D (X.erase x) :=
    scoreOn_bound D _ _ (erase_subset_erase _ sub) ((part _ sub).mp g)
  have count : scoreOn E X = scoreOn D (X.erase x) + 1 := by
    apply le_antisymm
    · obtain ⟨T, sub, g, size⟩ := scoreOn_max E X
      have le := bound T sub g
      by_cases h : x ∈ T
      · have := card_erase_add_one h
        omega
      rw [erase_eq_of_notMem h] at le
      omega
    obtain ⟨T, sub, g, size⟩ := scoreOn_max D (X.erase x)
    have out : x ∉ T := fun h => notMem_erase _ _ (sub h)
    have incl : insert x T ⊆ X := insert_subset hx (sub.trans (erase_subset _ _))
    have good := (part _ incl).mpr (by rwa [erase_insert out])
    have := scoreOn_bound E X _ incl good
    rwa [card_insert_of_notMem out, size] at this
  refine ⟨count, ?_⟩
  intro T sub g size
  have le := bound T sub g
  by_cases h : x ∈ T
  · have := card_erase_add_one h
    exact ⟨h, by omega⟩
  rw [erase_eq_of_notMem h] at le
  omega

private theorem erase_clique (cl : Clique U X) (x : V) : Clique U (X.erase x) :=
  fun u hu v hv => cl u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)

/-- With at most four vertices, every triple meets one fixed part of
the partition by adjacency to p. Force a vertex in the other part. -/
private theorem loss_small [Fintype V] (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (cl : Clique U X) (mix : Mixed U p X)
    (lo : 3 ≤ X.card) (hi : X.card ≤ 4) :
    ∃ D, Orients U D ∧ scoreOn D X = 3 ∧ Loss U D p X := by
  have meet : (∀ T ⊆ X, T.card = 3 → ∃ a ∈ T, U a p) ∨
      (∀ T ⊆ X, T.card = 3 → ∃ d ∈ T, ¬ U d p) := by
    by_contra! no
    obtain ⟨⟨Y, yx, cy, yn⟩, Z, zx, cz, zy⟩ := no
    have dis : Disjoint Y Z := disjoint_left.mpr (fun z hz hz' => yn z hz (zy z hz'))
    have bound := card_le_card (union_subset yx zx)
    rw [card_union_of_disjoint dis] at bound
    omega
  obtain ⟨⟨a, ha, ap⟩, d, hd, dp⟩ := mix
  rcases meet with pos | neg
  · obtain ⟨D, od, cnt⟩ := clique_score sym loopless (erase_clique cl d) 2 le_rfl
      (by rw [card_erase_of_mem hd]; omega)
    obtain ⟨E, oe, out, part⟩ := place_source sym cl hd od
    obtain ⟨sz, sel⟩ := extreme_size hd part
    refine ⟨E, oe, by omega, ?_⟩
    intro T sub g size
    obtain ⟨b, hb, bp⟩ := pos T sub (by omega)
    exact ⟨d, (sel _ sub g size).1, b, hb, dp, bp, out b (sub hb) (fun eq => dp (eq ▸ bp))⟩
  obtain ⟨D, od, cnt⟩ := clique_score sym loopless (erase_clique cl a) 2 le_rfl
    (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨E, oe, inn, part⟩ := place_sink sym cl ha od
  obtain ⟨sz, sel⟩ := extreme_size ha part
  refine ⟨E, oe, by omega, ?_⟩
  intro T sub g size
  obtain ⟨b, hb, bp⟩ := neg T sub (by omega)
  exact ⟨b, hb, a, (sel _ sub g size).1, bp, ap, inn b (sub hb) (fun eq => bp (eq.symm ▸ ap))⟩

/-- Realize every score from three to the order of the clique with
a directed non-neighbour to neighbour arc in every maximum set. -/
theorem loss_tournament [Fintype V] (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (cl : Clique U X) (mix : Mixed U p X)
    (s : ℕ) (lo : 3 ≤ s) (hi : s ≤ X.card) :
    ∃ D, Orients U D ∧ scoreOn D X = s ∧ Loss U D p X := by
  by_cases three : s = 3
  · subst s
    by_cases big : 5 ≤ X.card
    · exact loss_three sym loopless cl mix big
    exact loss_small sym loopless cl mix hi (by omega)
  obtain ⟨⟨a, ha, ap⟩, d, hd, dp⟩ := mix
  have ad : a ≠ d := fun eq => dp (eq ▸ ap)
  have ay : a ∈ X.erase d := mem_erase.mpr ⟨ad, ha⟩
  have cy := erase_clique cl d
  obtain ⟨D, od, count⟩ := clique_score sym loopless (erase_clique cy a) (s - 2) (by omega)
    (by rw [card_erase_of_mem ay, card_erase_of_mem hd]; omega)
  obtain ⟨F, of', _, part₁⟩ := place_sink sym cy ay od
  obtain ⟨sz₁, sel₁⟩ := extreme_size ay part₁
  obtain ⟨E, oe, out, part₂⟩ := place_source sym cl hd of'
  obtain ⟨sz₂, sel₂⟩ := extreme_size hd part₂
  refine ⟨E, oe, by omega, ?_⟩
  intro T sub g size
  obtain ⟨dt, rest⟩ := sel₂ T sub g size
  have at' := (sel₁ _ (erase_subset_erase _ sub) ((part₂ _ sub).mp g) rest).1
  exact ⟨d, dt, a, mem_of_mem_erase at', dp, ap, out a ha ad⟩

end GPInterval.Rank.Pair
