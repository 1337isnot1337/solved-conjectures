import Conjectures.RamaniPortCost.Crown
import Conjectures.RamaniPortCost.Examples
import Mathlib.Combinatorics.Configuration

/-!
# The two templates from projective planes

The port graphs of the pencil construction and of the order-eight construction, derived from
the incidence geometry of a finite projective plane, and the resulting costs.
-/

namespace RamaniPortCost

open Finset Configuration

open HasLines (mkLine mkLine_ax)
open HasPoints (mkPoint mkPoint_ax)

variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

omit [Fintype P] [Fintype L] in
theorem line_unique {p q : P} {l l' : L} (hpq : p ≠ q) (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ l')
    (h4 : q ∈ l') : l = l' :=
  (Nondegenerate.eq_or_eq h1 h2 h3 h4).resolve_left hpq

open Classical in
/-- The set of points on a line. -/
noncomputable def linePoints (l : L) : Finset P := univ.filter fun p => p ∈ l

omit [ProjectivePlane P L] [Fintype L] in
theorem mem_linePoints {l : L} {p : P} : p ∈ linePoints l ↔ p ∈ l := by simp [linePoints]

theorem card_linePoints (l : L) : (linePoints (P := P) l).card = ProjectivePlane.order P L + 1 := by
  classical
  rw [← ProjectivePlane.pointCount_eq P l, pointCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype, linePoints]

open Classical in
theorem card_lines_through (p : P) :
    (univ.filter fun l : L => p ∈ l).card = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.lineCount_eq L p, lineCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem linePoints_injective : Function.Injective (linePoints : L → Finset P) := by
  intro l l' h
  have h1 : 1 < (linePoints (P := P) l).card := by
    rw [card_linePoints]; have := ProjectivePlane.one_lt_order P L; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 h1
  exact line_unique hpq (mem_linePoints.1 hp) (mem_linePoints.1 hq)
    (mem_linePoints.1 (h ▸ hp)) (mem_linePoints.1 (h ▸ hq))

open Classical in
/-- The template whose edges are the point sets of the retained lines. -/
noncomputable def lineTemplate (𝓡 : Finset L) : Finset (Finset P) := 𝓡.image linePoints

omit [ProjectivePlane P L] [Fintype L] in
theorem mem_lineTemplate {𝓡 : Finset L} {e : Finset P} :
    e ∈ lineTemplate 𝓡 ↔ ∃ l ∈ 𝓡, linePoints l = e := by simp [lineTemplate]

theorem card_lineTemplate (𝓡 : Finset L) : (lineTemplate (P := P) 𝓡).card = 𝓡.card := by
  classical exact card_image_of_injective _ linePoints_injective

omit [Fintype L] in
/-- Two ports are adjacent exactly when their joining line is retained. -/
theorem portGraph_adj [DecidableEq P] {𝓡 : Finset L} {B : Finset P} {u v : {p // p ∉ B}}
    {l : L} (huv : u ≠ v) (hu : u.1 ∈ l) (hv : v.1 ∈ l) :
    (portGraph (lineTemplate 𝓡) B).Adj u v ↔ l ∈ 𝓡 := by
  have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
  constructor
  · rintro ⟨-, e, he, h1, h2⟩
    obtain ⟨l', hl', rfl⟩ := mem_lineTemplate.1 he
    exact line_unique hne hu hv (mem_linePoints.1 h1) (mem_linePoints.1 h2) ▸ hl'
  · exact fun h => ⟨huv, _, mem_lineTemplate.2 ⟨l, h, rfl⟩, mem_linePoints.2 hu, mem_linePoints.2 hv⟩

section Pencil

variable (o : P) (sel : Finset L)

open Classical in
/-- The retained lines of the pencil construction: those avoiding the center `o` and the selected
lines through it. -/
noncomputable def pencilLines : Finset L := univ.filter fun l => o ∉ l ∨ l ∈ sel

open Classical in
/-- The private points of the pencil construction: the points other than `o` on selected lines. -/
noncomputable def pencilPrivate : Finset P := univ.filter fun p => p ≠ o ∧ ∃ l ∈ sel, p ∈ l

variable {o sel}

omit [ProjectivePlane P L] [Fintype P] in
theorem mem_pencilLines {l : L} : l ∈ pencilLines o sel ↔ o ∉ l ∨ l ∈ sel := by
  simp [pencilLines]

omit [ProjectivePlane P L] [Fintype L] in
theorem mem_pencilPrivate {p : P} :
    p ∈ pencilPrivate o sel ↔ p ≠ o ∧ ∃ l ∈ sel, p ∈ l := by simp [pencilPrivate]

variable (o sel) in
omit [ProjectivePlane P L] [Fintype L] in
theorem center_notMem : o ∉ pencilPrivate o sel := by simp [pencilPrivate]

theorem card_erase_center [DecidableEq P] {l : L} (hl : o ∈ l) :
    ((linePoints l).erase o).card = ProjectivePlane.order P L := by
  rw [card_erase_of_mem (mem_linePoints.2 hl), card_linePoints, Nat.add_sub_cancel]

/-- `|B| = h q`. -/
theorem card_pencilPrivate (hsel : ∀ l ∈ sel, o ∈ l) :
    (pencilPrivate o sel).card = sel.card * ProjectivePlane.order P L := by
  classical
  have : pencilPrivate o sel = sel.biUnion fun l => (linePoints l).erase o := by
    ext p
    simp only [mem_pencilPrivate, mem_biUnion, mem_erase, mem_linePoints]
    exact ⟨fun ⟨h, l, hl, hp⟩ => ⟨l, hl, h, hp⟩, fun ⟨l, hl, h, hp⟩ => ⟨h, l, hl, hp⟩⟩
  rw [this, card_biUnion, sum_congr rfl fun l hl => card_erase_center (hsel l hl), sum_const,
    smul_eq_mul]
  intro l hl l' hl' hne
  refine Finset.disjoint_left.2 ?_
  intro p hp hp'
  rw [mem_erase, mem_linePoints] at hp hp'
  exact hne (line_unique hp.1 hp.2 (hsel l hl) hp'.2 (hsel l' hl'))

/-- `|E| = q² + h`. -/
theorem card_pencilLines (hsel : ∀ l ∈ sel, o ∈ l) :
    (pencilLines o sel).card = ProjectivePlane.order P L ^ 2 + sel.card := by
  classical
  have h1 : pencilLines o sel = (univ.filter fun l : L => ¬o ∈ l) ∪ sel := by
    ext l; simp [pencilLines]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset L)) (fun l => o ∈ l)
  rw [card_lines_through, card_univ, ProjectivePlane.card_lines P L] at h2
  rw [h1, card_union_of_disjoint]
  · omega
  · rw [Finset.disjoint_left]
    exact fun l hl hl' => (mem_filter.1 hl).2 (hsel l hl')

/-- Every point lies on a retained line as soon as one line is selected. -/
theorem pencil_cover [DecidableEq P] (hsel : ∀ l ∈ sel, o ∈ l) (h1 : 1 ≤ sel.card) (p : P) :
    ∃ e ∈ lineTemplate (pencilLines o sel), p ∈ e := by
  classical
  by_cases hp : p = o
  · obtain ⟨l, hl⟩ := card_pos.1 h1
    exact ⟨_, mem_lineTemplate.2 ⟨l, mem_pencilLines.2 (.inr hl), rfl⟩,
      mem_linePoints.2 (hp ▸ hsel l hl)⟩
  · have h2 : 1 < (univ.filter fun l : L => p ∈ l).card := by
      rw [card_lines_through]; have := ProjectivePlane.one_lt_order P L; omega
    obtain ⟨l, hl, hne⟩ := exists_mem_ne h2 (mkLine hp : L)
    have hl := (mem_filter.1 hl).2
    refine ⟨_, mem_lineTemplate.2 ⟨l, mem_pencilLines.2 (.inl fun ho => hne ?_), rfl⟩,
      mem_linePoints.2 hl⟩
    exact line_unique hp hl ho (mkLine_ax hp).1 (mkLine_ax hp).2

/-- **The port graph of the pencil construction** consists of the isolated center and a complete
`(q + 1 - h)`-partite graph with `q` vertices per part. -/
theorem pencil_portGraph [DecidableEq P] (hsel : ∀ l ∈ sel, o ∈ l)
    (hh : sel.card < ProjectivePlane.order P L) :
    ∃ f, IsPencilGraph (portGraph (lineTemplate (pencilLines o sel)) (pencilPrivate o sel))
      ⟨o, center_notMem o sel⟩ (ProjectivePlane.order P L + 1 - sel.card)
      (ProjectivePlane.order P L) f := by
  classical
  let S := {l : L // o ∈ l ∧ l ∉ sel}
  have hS : Fintype.card S = ProjectivePlane.order P L + 1 - sel.card := by
    rw [Fintype.card_subtype, ← card_lines_through o, ← card_sdiff_of_subset fun l hl =>
      mem_filter.2 ⟨mem_univ l, hsel l hl⟩]
    congr 1; ext l; simp
  let e : S ≃ Fin (ProjectivePlane.order P L + 1 - sel.card) := Fintype.equivFinOfCardEq hS
  have hS0 : Nonempty S := by rw [← Fintype.card_pos_iff, hS]; omega
  let c : {p // p ∉ pencilPrivate o sel} → S := fun p =>
    if hp : p.1 = o then Classical.choice hS0 else ⟨mkLine hp, (mkLine_ax hp).2, fun h =>
      p.2 (mem_pencilPrivate.2 ⟨hp, _, h, (mkLine_ax hp).1⟩)⟩
  have hc : ∀ p : {p // p ∉ pencilPrivate o sel}, p.1 ≠ o → ∀ l : S, c p = l ↔ p.1 ∈ l.1 := by
    intro p hp l
    have h1 : c p = ⟨mkLine hp, _⟩ := dite_eq_right hp
    rw [h1, Subtype.ext_iff]
    constructor
    · intro h; rw [← h]; exact (mkLine_ax hp).1
    · exact fun h => line_unique hp (mkLine_ax hp).1 (mkLine_ax hp).2 h l.2.1
  have hne : ∀ p : {p // p ∉ pencilPrivate o sel}, p ≠ ⟨o, center_notMem o sel⟩ ↔ p.1 ≠ o :=
    fun p => not_congr Subtype.ext_iff
  refine ⟨fun p => e (c p), fun u v => ?_, fun k => ?_⟩
  · rw [hne, hne, e.injective.ne_iff]
    by_cases huv : u = v
    · subst huv; simp
    have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    rw [portGraph_adj huv (mkLine_ax (L := L) huv').1 (mkLine_ax huv').2]
    obtain ⟨hul, hvl⟩ := mkLine_ax (L := L) huv'
    generalize (mkLine huv' : L) = l at hul hvl
    have hport : ∀ p : {p // p ∉ pencilPrivate o sel}, p.1 ≠ o → p.1 ∈ l → l ∉ sel :=
      fun p hp hpl h => p.2 (mem_pencilPrivate.2 ⟨hp, l, h, hpl⟩)
    have hlsel : l ∉ sel := by
      by_cases hu : u.1 = o
      · exact hport v (fun hv => huv' (hu.trans hv.symm)) hvl
      · exact hport u hu hul
    have hmem : l ∈ pencilLines o sel ↔ o ∉ l := by simp [mem_pencilLines, hlsel]
    rw [hmem]
    constructor
    · intro ho
      have hu : u.1 ≠ o := fun h => ho (h ▸ hul)
      have hv : v.1 ≠ o := fun h => ho (h ▸ hvl)
      refine ⟨hu, hv, fun h => ho ?_⟩
      have h1 := (hc u hu (c v)).1 h
      have h2 := (hc v hv (c v)).1 rfl
      exact line_unique huv' h1 h2 hul hvl ▸ (c v).2.1
    · rintro ⟨hu, hv, h⟩ ho
      exact h (((hc u hu ⟨l, ho, hlsel⟩).2 hul).trans ((hc v hv ⟨l, ho, hlsel⟩).2 hvl).symm)
  · obtain ⟨l, rfl⟩ := e.surjective k
    refine Eq.trans ?_ (card_erase_center l.2.1)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p _ q _ h => Subtype.ext h)
      fun p hp => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
      rw [hne] at h1
      exact mem_erase.2 ⟨h1, mem_linePoints.2 ((hc p h1 l).1 (e.injective h2))⟩
    · rw [mem_erase, mem_linePoints] at hp
      have hpB : p ∉ pencilPrivate o sel := fun h => by
        obtain ⟨-, l', hl', hpl'⟩ := mem_pencilPrivate.1 h
        exact l.2.2 (line_unique hp.1 hp.2 l.2.1 hpl' (hsel l' hl') ▸ hl')
      refine ⟨⟨p, hpB⟩, mem_filter.2 ⟨mem_univ _, (hne _).2 hp.1, ?_⟩, rfl⟩
      exact congrArg e ((hc ⟨p, hpB⟩ hp.1 l).2 hp.2)

variable [DecidableEq P]

/-- The product bound for the pencil construction, for every `N ≥ 1`. -/
theorem pencil_productCost (hsel : ∀ l ∈ sel, o ∈ l) (hh : sel.card < ProjectivePlane.order P L)
    {N : ℕ} (hN : 1 ≤ N) :
    productCost (portGraph (lineTemplate (pencilLines o sel)) (pencilPrivate o sel))
      (fun _ => 1) N = 1 + ProjectivePlane.order P L *
        (ProjectivePlane.order P L + 1 - sel.card : ℕ) * sideCeil N -
        ProjectivePlane.order P L * roundGain N := by
  obtain ⟨f, hf⟩ := pencil_portGraph hsel hh
  exact hf.productCost (by omega) (by omega) hN

/-- **The pencil construction, large `N`**, conditional on the published decomposition theorem:
`P_N = 1 + q (q + 1 - h) t - q ε_N`. -/
theorem pencil_portCost (hsel : ∀ l ∈ sel, o ∈ l) (hh : sel.card < ProjectivePlane.order P L)
    (hdec : PartiteDecompositionTheorem
      (portGraph (lineTemplate (pencilLines o sel)) (pencilPrivate o sel))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      portCost (portGraph (lineTemplate (pencilLines o sel)) (pencilPrivate o sel))
        (fun _ => 1) N = 1 + ProjectivePlane.order P L *
          (ProjectivePlane.order P L + 1 - sel.card : ℕ) * sideCeil N -
          ProjectivePlane.order P L * roundGain N := by
  obtain ⟨N₀, h⟩ := portCost_eq_of_decompositionTheorem _ (fun _ => one_pos) hdec
  exact ⟨N₀ + 1, fun N hN => (h N (by omega)).1.trans (pencil_productCost hsel hh (by omega))⟩

/-- The pencil formula holds for every `N ≥ 1` exactly when `q + 1 - h ≤ 3`. -/
theorem pencil_all_orders_iff (hsel : ∀ l ∈ sel, o ∈ l)
    (hh : sel.card < ProjectivePlane.order P L) :
    (∀ N, 1 ≤ N → portCost (portGraph (lineTemplate (pencilLines o sel)) (pencilPrivate o sel))
        (fun _ => 1) N = 1 + ProjectivePlane.order P L *
          (ProjectivePlane.order P L + 1 - sel.card : ℕ) * sideCeil N -
          ProjectivePlane.order P L * roundGain N) ↔
      ProjectivePlane.order P L + 1 - sel.card ≤ 3 := by
  obtain ⟨f, hf⟩ := pencil_portGraph hsel hh
  exact hf.all_orders_iff (by omega) (by omega)

end Pencil

section Deleted

variable (𝓓 : Finset L)

open Classical in
/-- The private points when the lines `𝓓` are deleted: those on at most one deleted line. -/
noncomputable def deletedPrivate : Finset P :=
  univ.filter fun p => (𝓓.filter fun l => p ∈ l).card ≤ 1

variable {𝓓}

/-- **The port graph after deleting nine lines, no three concurrent.**  The ports are the pairwise
intersections of the deleted lines, and two are adjacent exactly when their pairs of deleted lines
are disjoint. -/
theorem deleted_portGraph [DecidableEq P] [DecidableEq L] (h9 : 𝓓.card = 9)
    (h3 : ∀ p : P, ∀ S ⊆ 𝓓, (∀ l ∈ S, p ∈ l) → S.card ≤ 2) :
    ∃ e, IsDisjointPairGraph (portGraph (lineTemplate 𝓓ᶜ) (deletedPrivate (P := P) 𝓓)) e := by
  classical
  let D : P → Finset L := fun p => 𝓓.filter fun l => p ∈ l
  have hD : ∀ p : {p // p ∉ deletedPrivate (P := P) 𝓓}, (D p.1).card = 2 := by
    intro p
    have h1 : 1 < (D p.1).card := by
      have := p.2
      simp only [deletedPrivate, mem_filter, mem_univ, true_and, not_le] at this
      exact this
    have h2 := h3 p.1 (D p.1) (filter_subset _ _) fun l hl => (mem_filter.1 hl).2
    omega
  let ι : 𝓓 ≃ Fin 9 := 𝓓.equivFinOfCardEq h9
  let g : {p // p ∉ deletedPrivate (P := P) 𝓓} → {s : Finset (Fin 9) // s.card = 2} := fun p =>
    ⟨((D p.1).subtype (· ∈ 𝓓)).map ι.toEmbedding, by
      rw [card_map, card_subtype, filter_true_of_mem fun l hl => (mem_filter.1 hl).1, hD p]⟩
  have hg : ∀ p x, x ∈ (g p).1 ↔ p.1 ∈ (ι.symm x).1 := by
    intro p x
    simp only [g, mem_map_equiv, mem_subtype, D, mem_filter, (ι.symm x).2, true_and]
  have hinj : Function.Injective g := by
    intro p q hpq
    obtain ⟨x, y, hxy, hs⟩ := card_eq_two.1 (g p).2
    have hx : x ∈ (g p).1 := by rw [hs]; simp
    have hy : y ∈ (g p).1 := by rw [hs]; simp
    by_contra hne
    have hne' : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
    have := line_unique hne' ((hg p x).1 hx) ((hg q x).1 (hpq ▸ hx)) ((hg p y).1 hy)
      ((hg q y).1 (hpq ▸ hy))
    exact hxy (ι.symm.injective (Subtype.ext this))
  have hsurj : Function.Surjective g := by
    intro s
    obtain ⟨x, y, hxy, hs⟩ := card_eq_two.1 s.2
    have hl : (ι.symm x).1 ≠ (ι.symm y).1 := fun h => hxy (ι.symm.injective (Subtype.ext h))
    obtain ⟨hp1, hp2⟩ := mkPoint_ax (P := P) hl
    generalize (mkPoint hl : P) = p at hp1 hp2
    have hp : p ∉ deletedPrivate (P := P) 𝓓 := by
      simp only [deletedPrivate, mem_filter, mem_univ, true_and, not_le]
      exact one_lt_card.2 ⟨_, mem_filter.2 ⟨(ι.symm x).2, hp1⟩, _,
        mem_filter.2 ⟨(ι.symm y).2, hp2⟩, hl⟩
    refine ⟨⟨p, hp⟩, Subtype.ext (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · rw [hs]
      intro z hz
      rw [hg]
      rcases mem_insert.1 hz with rfl | hz
      · exact hp1
      · rw [mem_singleton.1 hz]; exact hp2
    · rw [(g _).2, s.2]
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, ⟨fun u v => ?_⟩⟩
  change _ ↔ Disjoint (g u).1 (g v).1
  by_cases huv : u = v
  · subst huv
    have hne : ¬Disjoint (g u).1 (g u).1 := by
      rw [disjoint_self_iff_empty, ← card_eq_zero, (g u).2]; norm_num
    exact iff_of_false (SimpleGraph.irrefl _) hne
  have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
  obtain ⟨hul, hvl⟩ := mkLine_ax (L := L) huv'
  rw [portGraph_adj huv hul hvl, mem_compl, Finset.disjoint_left]
  generalize (mkLine huv' : L) = l at hul hvl
  constructor
  · intro hl x hx hx'
    rw [hg] at hx hx'
    exact hl (line_unique huv' hul hvl hx hx' ▸ (ι.symm x).2)
  · intro h hl
    refine h (a := ι ⟨l, hl⟩) ?_ ?_ <;> rw [hg] <;> simpa

/-- There are 36 ports, so in a plane of order eight there are 37 private points. -/
theorem card_deletedPrivate [DecidableEq P] [DecidableEq L] (h9 : 𝓓.card = 9)
    (h3 : ∀ p : P, ∀ S ⊆ 𝓓, (∀ l ∈ S, p ∈ l) → S.card ≤ 2)
    (h8 : ProjectivePlane.order P L = 8) : (deletedPrivate (P := P) 𝓓).card = 37 := by
  obtain ⟨e, -⟩ := deleted_portGraph h9 h3
  have h1 : Fintype.card {p // p ∉ deletedPrivate (P := P) 𝓓} = 36 := by
    rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]; rfl
  rw [Fintype.card_subtype_compl, Fintype.card_coe, ProjectivePlane.card_points P L, h8] at h1
  omega

/-- The product bound for the order-eight construction, for every `N ≥ 1`. -/
theorem deleted_productCost [DecidableEq P] [DecidableEq L] (h9 : 𝓓.card = 9)
    (h3 : ∀ p : P, ∀ S ⊆ 𝓓, (∀ l ∈ S, p ∈ l) → S.card ≤ 2) {N : ℕ} (hN : 1 ≤ N) :
    productCost (portGraph (lineTemplate 𝓓ᶜ) (deletedPrivate (P := P) 𝓓)) (fun _ => 1) N =
      36 * sideCeil N - 8 * roundGain N := by
  obtain ⟨e, he⟩ := deleted_portGraph h9 h3
  exact he.productCost hN

/-- **The order-eight construction, large `N`**, conditional on the published decomposition
theorem: `P_N = 36 t - 8 ε_N`. -/
theorem deleted_portCost [DecidableEq P] [DecidableEq L] (h9 : 𝓓.card = 9)
    (h3 : ∀ p : P, ∀ S ⊆ 𝓓, (∀ l ∈ S, p ∈ l) → S.card ≤ 2)
    (hdec : PartiteDecompositionTheorem
      (portGraph (lineTemplate 𝓓ᶜ) (deletedPrivate (P := P) 𝓓))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      portCost (portGraph (lineTemplate 𝓓ᶜ) (deletedPrivate (P := P) 𝓓)) (fun _ => 1) N =
        36 * sideCeil N - 8 * roundGain N := by
  obtain ⟨N₀, h⟩ := portCost_eq_of_decompositionTheorem _ (fun _ => one_pos) hdec
  exact ⟨N₀ + 1, fun N hN => (h N (by omega)).1.trans (deleted_productCost h9 h3 (by omega))⟩

/-- The order-eight formula fails for four rows. -/
theorem deleted_four_rows [DecidableEq P] [DecidableEq L] (h9 : 𝓓.card = 9)
    (h3 : ∀ p : P, ∀ S ⊆ 𝓓, (∀ l ∈ S, p ∈ l) → S.card ≤ 2) :
    portCost (portGraph (lineTemplate 𝓓ᶜ) (deletedPrivate (P := P) 𝓓)) (fun _ => 1) 4 ≠
      36 * sideCeil 4 - 8 * roundGain 4 := by
  obtain ⟨e, he⟩ := deleted_portGraph h9 h3
  exact he.four_rows

end Deleted

end RamaniPortCost
