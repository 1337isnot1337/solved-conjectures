import Conjectures.HouWangSharedNeighbors.Copies

/-!
# The constructions do not contain the expanded tree

Both constructions have the form `famOf r W S H J`. An embedding of the expansion would have to
use two disjoint stars off `W`, whose edges use `2k` points of `S`, and then too many pairs of `J`
at one point of `W`.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r : ℕ} {T : SimpleGraph (Fin m)} {A : Finset (Fin m)}

/-- `I` is nonempty and induces a graph without isolated vertices in `H`. -/
def Tr {V : Type*} (H : SimpleGraph V) (I : Finset V) : Prop :=
  I.Nonempty ∧ ∀ x ∈ I, ∃ y ∈ I, H.Adj x y

/-- The common form of both constructions. An `r`-set off `W` is present if its trace on `S` has no
isolated vertex in `H`. An `r`-set meeting `W` is absent exactly if it meets `W` in a pair not
in `J` and misses `S`. -/
def famOf (r : ℕ) (W S : Finset (Fin n)) (H : SimpleGraph (Fin n)) (J : Finset (Finset (Fin n))) :
    Family n :=
  (univ.powersetCard r).filter fun X =>
    if Disjoint X W then Tr H (X ∩ S) else ¬ ((X ∩ W).card = 2 ∧ X ∩ W ∉ J ∧ Disjoint X S)

/-- The two shapes of core graph: `4l + 1` vertices, or two parts of `2l + 1` vertices with all
edges inside the parts. -/
structure Shape (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (l : ℕ) : Prop where
  deg : ∀ v, (nb H v).card ≤ 2 * l
  match_lt : ¬ HasMatching H (2 * l + 1)
  parts : S.card = 4 * l + 1 ∨ ∃ S₁ S₂, Disjoint S₁ S₂ ∧ S = S₁ ∪ S₂ ∧ S₁.card = 2 * l + 1 ∧
    S₂.card = 2 * l + 1 ∧ ∀ x y, H.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)

section stars

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {H : SimpleGraph V} {S : Finset V}
  {c : V} {N : Finset ι} {D : ι → Finset V}
  (hN : ∀ y ∈ N, c ∈ D y ∧ Tr H (D y ∩ S))
  (hD : ∀ y ∈ N, ∀ y' ∈ N, y ≠ y' → ∀ z ∈ D y, z ∈ D y' → z = c)
include hN hD

/-- The traces of a star centred in `S` give distinct neighbours of the centre. -/
lemma star_in (hc : c ∈ S) :
    ∃ f : ι → V, Set.InjOn f N ∧ ∀ y ∈ N, H.Adj c (f y) ∧ f y ∈ D y ∩ S := by
  have h : ∀ y ∈ N, ∃ z, H.Adj c z ∧ z ∈ D y ∩ S := fun y hy => by
    obtain ⟨z, hz, h⟩ := (hN y hy).2.2 c (mem_inter.mpr ⟨(hN y hy).1, hc⟩)
    exact ⟨z, h, hz⟩
  have : Nonempty V := ⟨c⟩
  choose! f hf using h
  refine ⟨f, fun y hy y' hy' he => ?_, hf⟩
  by_contra hne
  have h1 := (mem_inter.mp (hf y hy).2).1
  have h2 := (mem_inter.mp (hf y' hy').2).1
  exact (hf y hy).1.ne (hD y hy y' hy' hne _ h1 (he ▸ h2)).symm

/-- The traces of a star centred off `S` give a matching. -/
lemma star_out (hc : c ∉ S) : HasMatching H N.card ∧ 2 * N.card ≤ (N.biUnion D ∩ S).card := by
  have h : ∀ y ∈ N, ∃ p : V × V, H.Adj p.1 p.2 ∧ p.1 ∈ D y ∩ S ∧ p.2 ∈ D y ∩ S := fun y hy => by
    obtain ⟨x, hx⟩ := (hN y hy).2.1
    obtain ⟨z, hz, h⟩ := (hN y hy).2.2 x hx
    exact ⟨(x, z), h, hx, hz⟩
  have : Nonempty V := ⟨c⟩
  choose! p hp using h
  have hdis : ∀ y ∈ N, ∀ y' ∈ N, y ≠ y' →
      Disjoint ({(p y).1, (p y).2} : Finset V) {(p y').1, (p y').2} := by
    intro y hy y' hy' hne
    rw [disjoint_left]; intro z hz hz'
    have a1 : z ∈ D y ∩ S := by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [(hp y hy).2.1, (hp y hy).2.2]
    have a2 : z ∈ D y' ∩ S := by
      simp only [mem_insert, mem_singleton] at hz'
      rcases hz' with rfl | rfl
      exacts [(hp y' hy').2.1, (hp y' hy').2.2]
    exact hc (hD y hy y' hy' hne z (mem_inter.mp a1).1 (mem_inter.mp a2).1 ▸ (mem_inter.mp a1).2)
  constructor
  · let e := N.equivFin
    refine ⟨fun i => (p (e.symm i)).1, fun i => (p (e.symm i)).2, fun i => (hp _ (e.symm i).2).1,
      fun i i' hne => hdis _ (e.symm i).2 _ (e.symm i').2 fun he => hne ?_⟩
    exact e.symm.injective (Subtype.ext he)
  · have h1 : (N.biUnion fun y => ({(p y).1, (p y).2} : Finset V)).card = 2 * N.card := by
      rw [card_biUnion hdis, sum_congr rfl fun y hy => card_pair (hp y hy).1.ne, sum_const,
        smul_eq_mul, mul_comm]
    rw [← h1]
    refine card_le_card (biUnion_subset.mpr fun y hy => ?_)
    have h2 := (hp y hy).2
    have h3 : D y ∩ S ⊆ N.biUnion D ∩ S := inter_subset_inter_right (subset_biUnion_of_mem D hy)
    exact insert_subset (h3 h2.1) (singleton_subset_iff.mpr (h3 h2.2))

lemma star_or : N.card ≤ (nb H c).card ∨ HasMatching H N.card := by
  by_cases hc : c ∈ S
  · obtain ⟨f, hf, h⟩ := star_in hN hD hc
    left; rw [← card_image_of_injOn hf]
    refine card_le_card fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact mem_nb.mpr (h y hy).1
  · exact Or.inr (star_out hN hD hc).1

/-- A star with at least one petal uses more points of `S` than it has petals. -/
lemma star_points (hpos : N.Nonempty) : N.card + 1 ≤ (N.biUnion D ∩ S).card := by
  by_cases hc : c ∈ S
  · obtain ⟨f, hf, h⟩ := star_in hN hD hc
    have hcn : c ∉ N.image f := fun h' => by
      obtain ⟨y, hy, he⟩ := mem_image.mp h'
      exact (h y hy).1.ne he.symm
    rw [← card_image_of_injOn hf, ← card_insert_of_notMem hcn]
    obtain ⟨y₀, hy₀⟩ := hpos
    refine card_le_card (insert_subset
      (mem_inter.mpr ⟨mem_biUnion.mpr ⟨y₀, hy₀, (hN y₀ hy₀).1⟩, hc⟩) fun z hz => ?_)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨y, hy, (mem_inter.mp (h y hy).2).1⟩,
      (mem_inter.mp (h y hy).2).2⟩
  · have := (star_out hN hD hc).2
    have := card_pos.mpr hpos
    omega

end stars

/-- **Lower bound.** -/
theorem famOf_free {l b : ℕ} (hl : 1 ≤ l) (hT : T.IsAcyclic)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) (hk : ∀ x ∈ A, 2 * l + 1 ≤ (nb T x).card)
    (hb : ∀ y x₁ x₂, x₁ ∈ A → x₂ ∈ A → x₁ ≠ x₂ → T.Adj x₁ y → T.Adj x₂ y →
      (nb T x₁).card = 2 * l + 1 → (nb T x₂).card = 2 * l + 1 → b + 2 ≤ (nb T y).card)
    {W S : Finset (Fin n)} {H : SimpleGraph (Fin n)} {J : Finset (Finset (Fin n))}
    (hW : W.card + 1 = A.card) (hWS : Disjoint W S) (hH : Shape H S l)
    (hJ : S.card = 4 * l + 1 ∨ ∀ w ∈ W, (J.filter (w ∈ ·)).card < b) :
    Free T r (famOf r W S H J) := by
  by_contra hF
  obtain ⟨φ, P, C⟩ := exists_copy (fun E hE => (mem_powersetCard.mp (mem_filter.mp hE).1).2) hp hF
  have hmem : ∀ x y, x ∈ A → T.Adj x y → Disjoint (He φ P x y) W → Tr H (He φ P x y ∩ S) := by
    intro x y hx h hd
    have := (mem_filter.mp (C.mem x y hx h)).2
    rw [ite_eq_left (show Disjoint (insert (φ x) (insert (φ y) (P x y))) W from hd)] at this
    exact this
  have h2S : ∀ I : Finset (Fin n), Tr H I → ∃ x ∈ I, ∃ y ∈ I, H.Adj x y := fun I hI => by
    obtain ⟨x, hx⟩ := hI.1; obtain ⟨y, hy, h⟩ := hI.2 x hx; exact ⟨x, hx, y, hy, h⟩
  -- a star of `2l+1` tree edges off `W` is impossible
  have nostar : ∀ x ∈ A, ∀ N ⊆ nb T x, (∀ y ∈ N, Disjoint (He φ P x y) W) → N.card ≤ 2 * l := by
    intro x hx N hN hd
    by_contra hcon; push Not at hcon
    rcases star_or (H := H) (S := S) (c := φ x) (N := N) (D := He φ P x)
      (fun y hy => ⟨by simp [He], hmem x y hx (mem_nb.mp (hN hy)) (hd y hy)⟩)
      (fun y hy y' hy' hne z hz hz' => by
        rcases C.meet hx (mem_nb.mp (hN hy)) hx (mem_nb.mp (hN hy'))
          (fun e => hne (congrArg Prod.snd e)) hz hz' with h | h
        exacts [h.2, absurd h.1 hne]) with h | h
    · have := hH.deg (φ x); omega
    · exact hH.match_lt (h.mono hcon)
  set A' := A.filter fun x => φ x ∉ W with hA'
  set Bj := univ.filter fun y => y ∉ A ∧ φ y ∈ W with hBj
  let AE := (A ×ˢ univ).filter fun p : Fin m × Fin m => T.Adj p.1 p.2
  have mAE : ∀ p : Fin m × Fin m, p ∈ AE ↔ p.1 ∈ A ∧ T.Adj p.1 p.2 := fun p => by simp [AE]
  set Pr := AE.filter fun p => ¬ Disjoint (P p.1 p.2) W with hPr
  -- the points of `W` that are used
  have hcount : A.card - A'.card + Bj.card + Pr.card ≤ W.card := by
    have h1 : ((univ.filter fun x => φ x ∈ W).image φ).card = A.card - A'.card + Bj.card := by
      rw [card_image_of_injective _ φ.injective]
      have e1 : univ.filter (fun x => φ x ∈ W) = A.filter (fun x => φ x ∈ W) ∪ Bj := by
        ext x; simp only [hBj, mem_filter, mem_univ, true_and, mem_union]; tauto
      rw [e1, card_union_of_disjoint]
      · have := card_filter_add_card_filter_not (s := A) (fun x => φ x ∈ W)
        rw [← hA'] at this; omega
      · rw [disjoint_left]; intro x h h'
        exact (mem_filter.mp h').2.1 (mem_filter.mp h).1
    have h2 : Pr.card ≤ (Pr.biUnion fun p => P p.1 p.2 ∩ W).card := by
      rw [card_biUnion]
      · rw [card_eq_sum_ones]
        refine sum_le_sum fun p hp => card_pos.mpr ?_
        exact not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hp).2
      · intro p hp q hq hpq
        have a := (mAE p).mp (mem_filter.mp hp).1
        have a' := (mAE q).mp (mem_filter.mp hq).1
        exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left
          (C.dis _ _ _ _ a.1 a.2 a'.1 a'.2 hpq))
    have h3 : Disjoint ((univ.filter fun x => φ x ∈ W).image φ)
        (Pr.biUnion fun p => P p.1 p.2 ∩ W) := by
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨w, -, rfl⟩ := mem_image.mp hz
      obtain ⟨p, hp, hw⟩ := mem_biUnion.mp hz'
      have a := (mAE p).mp (mem_filter.mp hp).1
      exact C.off _ _ a.1 a.2 w (mem_inter.mp hw).1
    have h4 := card_le_card (show (univ.filter fun x => φ x ∈ W).image φ ∪
        (Pr.biUnion fun p => P p.1 p.2 ∩ W) ⊆ W from union_subset
          (fun z hz => by obtain ⟨w, hw, rfl⟩ := mem_image.mp hz; exact (mem_filter.mp hw).2)
          (biUnion_subset.mpr fun p _ => inter_subset_right))
    rw [card_union_of_disjoint h3, h1] at h4; omega
  have hA'A : A'.card ≤ A.card := card_filter_le _ _
  have hu1 : 1 ≤ A'.card := by omega
  -- edges at `A'`, and those avoiding `W`
  set E₀ := AE.filter fun p => p.1 ∈ A' with hE₀
  set Ea := E₀.filter fun p => Disjoint (He φ P p.1 p.2) W with hEa
  have cE₀ : A'.card * (2 * l + 1) ≤ E₀.card := by
    have : E₀ = A'.biUnion fun x => (nb T x).image fun y => (x, y) := by
      ext ⟨x, y⟩
      simp only [hE₀, mem_filter, mAE, mem_biUnion, mem_image, mem_nb, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨x, h3, y, h2, rfl, rfl⟩
      · rintro ⟨x', h1, y', h2, rfl, rfl⟩; exact ⟨⟨(mem_filter.mp h1).1, h2⟩, h1⟩
    rw [this, card_biUnion]
    · rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      rw [card_image_of_injective _ (fun y y' h => congrArg Prod.snd h)]
      exact hk x (mem_filter.mp hx).1
    · intro x _ x' _ hne
      rw [Function.onFun, disjoint_left]; intro p hp hp'
      obtain ⟨y, -, rfl⟩ := mem_image.mp hp
      obtain ⟨y', -, h⟩ := mem_image.mp hp'
      exact hne (congrArg Prod.fst h).symm
  -- an edge at `A'` meeting `W` does so at its other endpoint or a private point
  have hmeet : ∀ x y, x ∈ A' → T.Adj x y → ¬ Disjoint (He φ P x y) W → y ∈ Bj ∨ (x, y) ∈ Pr := by
    intro x y hx h hd
    obtain ⟨hxA, hxW⟩ := mem_filter.mp hx
    obtain ⟨z, hz, hzW⟩ := not_disjoint_iff.mp hd
    simp only [He, mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact absurd hzW hxW
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, (hp _ _ h).mp hxA, hzW⟩)
    · exact Or.inr (mem_filter.mpr ⟨(mAE _).mpr ⟨hxA, h⟩, not_disjoint_iff.mpr ⟨z, hz, hzW⟩⟩)
  have cEa : E₀.card + 1 ≤ Ea.card + (A'.card + Bj.card) + Pr.card := by
    have hne : (A' ∪ Bj).Nonempty := (card_pos.mp hu1).mono subset_union_left
    have h1 := forest_pairs hT hp _ hne
    have h2 := card_union_le A' Bj
    have h3 : E₀ ⊆ Ea ∪ orE T A (A' ∪ Bj) ∪ Pr := by
      rintro ⟨x, y⟩ hp'
      obtain ⟨h4, h5⟩ := mem_filter.mp hp'
      obtain ⟨h6, h7⟩ := (mAE _).mp h4
      by_cases hd : Disjoint (He φ P x y) W
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp', hd⟩))
      · rcases hmeet x y h5 h7 hd with h | h
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
            ⟨mem_product.mpr ⟨mem_union_left _ h5, mem_union_right _ h⟩, h6, h7⟩))
        · exact mem_union_right _ h
    have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  have hEa' : ∀ p ∈ Ea, p.1 ∈ A ∧ T.Adj p.1 p.2 ∧ Tr H (He φ P p.1 p.2 ∩ S) := by
    intro p hp'
    obtain ⟨h1, h2⟩ := mem_filter.mp hp'
    obtain ⟨h3, h4⟩ := (mAE _).mp (mem_filter.mp h1).1
    exact ⟨h3, h4, hmem _ _ h3 h4 h2⟩
  -- the forest bound on `S`
  have cS : Ea.card ≤ 4 * l := by
    rcases hH.parts with hS | ⟨S₁, S₂, hd, hS, h1, h2, h3⟩
    · rcases Ea.eq_empty_or_nonempty with he | hne
      · rw [he, card_empty]; omega
      · have := C.forest_bound hT Ea S (fun p hp' => by
          obtain ⟨a, b, c⟩ := hEa' p hp'
          obtain ⟨x, hx, y, hy, h⟩ := h2S _ c
          exact ⟨a, b, by
            rw [← card_pair h.ne]
            exact card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))⟩) hne
        omega
    · have aux : ∀ S' : Finset (Fin n), S'.card = 2 * l + 1 →
          (Ea.filter fun p => 2 ≤ (He φ P p.1 p.2 ∩ S').card).card ≤ 2 * l := by
        intro S' hS'
        rcases (Ea.filter fun p => 2 ≤ (He φ P p.1 p.2 ∩ S').card).eq_empty_or_nonempty with he | hne
        · rw [he, card_empty]; omega
        · have := C.forest_bound hT _ S' (fun p hp' => by
            obtain ⟨h4, h5⟩ := mem_filter.mp hp'
            exact ⟨(hEa' p h4).1, (hEa' p h4).2.1, h5⟩) hne
          omega
      have h4 : Ea ⊆ (Ea.filter fun p => 2 ≤ (He φ P p.1 p.2 ∩ S₁).card) ∪
          Ea.filter fun p => 2 ≤ (He φ P p.1 p.2 ∩ S₂).card := by
        intro p hp'
        obtain ⟨x, hx, y, hy, h⟩ := h2S _ (hEa' p hp').2.2
        have hx := (mem_inter.mp hx).1
        have hy := (mem_inter.mp hy).1
        rcases h3 x y h with ⟨a, b⟩ | ⟨a, b⟩
        · refine mem_union_left _ (mem_filter.mpr ⟨hp', ?_⟩)
          rw [← card_pair h.ne]
          exact card_le_card (insert_subset (mem_inter.mpr ⟨hx, a⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy, b⟩)))
        · refine mem_union_right _ (mem_filter.mpr ⟨hp', ?_⟩)
          rw [← card_pair h.ne]
          exact card_le_card (insert_subset (mem_inter.mpr ⟨hx, a⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy, b⟩)))
      have := (card_le_card h4).trans (card_union_le _ _)
      have := aux S₁ h1; have := aux S₂ h2
      omega
  -- hence at most two vertices of `A` are off `W`
  have hu2 : A'.card ≤ 2 := by
    by_contra hcon; push Not at hcon
    obtain ⟨u, hu⟩ : ∃ u, A'.card = u + 3 := ⟨A'.card - 3, by omega⟩
    rw [hu] at cE₀ cEa hcount hA'A
    have : u ≤ u * l := Nat.le_mul_of_pos_right _ hl
    have : Bj.card + Pr.card ≤ u + 2 := by omega
    nlinarith
  -- every vertex of `A'` has an edge meeting `W`
  have hloss : ∀ x ∈ A', ∃ y, T.Adj x y ∧ (y ∈ Bj ∨ (x, y) ∈ Pr) := by
    intro x hx
    by_contra hcon; push Not at hcon
    have hxA := (mem_filter.mp hx).1
    have := nostar x hxA (nb T x) subset_rfl fun y hy => by
      by_contra hd
      rcases hmeet x y hx (mem_nb.mp hy) hd with h | h
      exacts [(hcon y (mem_nb.mp hy)).1 h, (hcon y (mem_nb.mp hy)).2 h]
    have := hk x hxA; omega
  have hA2 : A'.card = 2 := by
    by_contra hne
    have h1 : A'.card = 1 := by omega
    have h2 : Bj.card = 0 := by omega
    have h3 : Pr.card = 0 := by omega
    obtain ⟨x, hx⟩ := card_pos.mp hu1
    obtain ⟨y, -, h | h⟩ := hloss x hx
    · rw [card_eq_zero.mp h2] at h; simp at h
    · rw [card_eq_zero.mp h3] at h; simp at h
  obtain ⟨x₁, x₂, hx, hA'2⟩ := card_eq_two.mp hA2
  have hx₁ : x₁ ∈ A' := by simp [hA'2]
  have hx₂ : x₂ ∈ A' := by simp [hA'2]
  have hx₁A := (mem_filter.mp hx₁).1
  have hx₂A := (mem_filter.mp hx₂).1
  have hbp : Bj.card + Pr.card ≤ 1 := by omega
  obtain ⟨y, hy₁, hy₂, hyB⟩ : ∃ y, T.Adj x₁ y ∧ T.Adj x₂ y ∧ y ∈ Bj := by
    obtain ⟨y₁, h1, h1'⟩ := hloss x₁ hx₁
    obtain ⟨y₂, h2, h2'⟩ := hloss x₂ hx₂
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · have : y₁ = y₂ := card_le_one.mp (by omega) _ h1' _ h2'
      exact ⟨y₁, h1, this ▸ h2, h1'⟩
    · have := card_pos.mpr ⟨_, h1'⟩; have := card_pos.mpr ⟨_, h2'⟩; omega
    · have := card_pos.mpr ⟨_, h1'⟩; have := card_pos.mpr ⟨_, h2'⟩; omega
    · have := card_le_one.mp (by omega) _ h1' _ h2'
      exact absurd (congrArg Prod.fst this) hx
  have hB1 := card_pos.mpr ⟨y, hyB⟩
  have hBy : ∀ z ∈ Bj, z = y := fun z hz => card_le_one.mp (by omega) _ hz _ hyB
  have hPr0 : Pr = ∅ := card_eq_zero.mp (by omega)
  have hyW := (mem_filter.mp hyB).2.2
  have havoid : ∀ x ∈ A', ∀ z ∈ (nb T x).erase y, Disjoint (He φ P x z) W := by
    intro x hx' z hz
    obtain ⟨h1, h2⟩ := mem_erase.mp hz
    by_contra hd
    rcases hmeet x z hx' (mem_nb.mp h2) hd with h | h
    · exact h1 (hBy z h)
    · rw [hPr0] at h; simp at h
  have hdeg : ∀ x ∈ A', T.Adj x y → (nb T x).card = 2 * l + 1 := by
    intro x hx' h
    have h1 := nostar x (mem_filter.mp hx').1 _ (erase_subset _ _) (havoid x hx')
    rw [card_erase_of_mem (mem_nb.mpr h)] at h1
    have := hk x (mem_filter.mp hx').1; omega
  have hdy := hb y x₁ x₂ hx₁A hx₂A hx hy₁ hy₂ (hdeg _ hx₁ hy₁) (hdeg _ hx₂ hy₂)
  -- the points of `S` used by the two stars
  let Q : Fin m → Finset (Fin n) := fun x => ((nb T x).erase y).biUnion (He φ P x) ∩ S
  have hQ : ∀ x ∈ A', T.Adj x y → 2 * l + 1 ≤ (Q x).card := by
    intro x hx' h
    have hxA := (mem_filter.mp hx').1
    have hc : ((nb T x).erase y).card = 2 * l := by
      rw [card_erase_of_mem (mem_nb.mpr h), hdeg x hx' h]; omega
    have := star_points (H := H) (S := S) (c := φ x) (N := (nb T x).erase y) (D := He φ P x)
      (fun z hz => ⟨by simp [He], hmem x z hxA (mem_nb.mp (mem_of_mem_erase hz)) (havoid x hx' z hz)⟩)
      (fun z hz z' hz' hne w hw hw' => by
        rcases C.meet hxA (mem_nb.mp (mem_of_mem_erase hz)) hxA (mem_nb.mp (mem_of_mem_erase hz'))
          (fun e => hne (congrArg Prod.snd e)) hw hw' with h | h
        exacts [h.2, absurd h.1 hne]) (card_pos.mp (by omega))
    rw [hc] at this; exact this
  have hcyc := common_unique hT hp hx₁A hx hy₁ hy₂
  have hQd : Disjoint (Q x₁) (Q x₂) := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨y₁, h1, h1'⟩ := mem_biUnion.mp (mem_inter.mp hz).1
    obtain ⟨y₂, h2, h2'⟩ := mem_biUnion.mp (mem_inter.mp hz').1
    have a1 := mem_nb.mp (mem_of_mem_erase h1)
    have a2 := mem_nb.mp (mem_of_mem_erase h2)
    rcases C.meet hx₁A a1 hx₂A a2 (fun e => hx (congrArg Prod.fst e)) h1' h2' with h | h
    · exact hx h.1
    · exact ne_of_mem_erase h1 (hcyc y₁ a1 (h.1 ▸ a2))
  have hQS : Q x₁ ∪ Q x₂ ⊆ S := union_subset inter_subset_right inter_subset_right
  have hQc := card_union_of_disjoint hQd
  have hq1 := hQ x₁ hx₁ hy₁
  have hq2 := hQ x₂ hx₂ hy₂
  have hS2 : S.card ≤ 4 * l + 2 ∧ (S.card = 4 * l + 1 → False) := by
    constructor
    · rcases hH.parts with hS | ⟨S₁, S₂, hd, hS, h1, h2, -⟩
      · omega
      · rw [hS, card_union_of_disjoint hd]; omega
    · intro h; have := card_le_card hQS; omega
  have hSQ : Q x₁ ∪ Q x₂ = S := eq_of_subset_of_card_le hQS (by omega)
  have hJ := hJ.resolve_left hS2.2 (φ y) hyW
  -- the other neighbours of `y` give pairs in `J`
  have hxs : ∀ x ∈ (nb T y).filter (fun x => x ∉ A'), {φ y, φ x} ∈ J.filter (φ y ∈ ·) := by
    intro x hx'
    obtain ⟨h1, h2⟩ := mem_filter.mp hx'
    have had : T.Adj x y := (mem_nb.mp h1).symm
    have hyA := (hp _ _ hy₁).mp hx₁A
    have hxA : x ∈ A := (hp _ _ had).mpr hyA
    have hxW : φ x ∈ W := by by_contra h; exact h2 (mem_filter.mpr ⟨hxA, h⟩)
    have hPW : Disjoint (P x y) W := by
      by_contra h
      have : (x, y) ∈ Pr := mem_filter.mpr ⟨(mAE _).mpr ⟨hxA, had⟩, h⟩
      rw [hPr0] at this; simp at this
    have hW2 : He φ P x y ∩ W = {φ y, φ x} := by
      ext z
      simp only [He, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h | h, hz⟩
        exacts [Or.inr h, Or.inl h, absurd hz (disjoint_left.mp hPW h)]
      · rintro (rfl | rfl)
        exacts [⟨Or.inr (Or.inl rfl), hyW⟩, ⟨Or.inl rfl, hxW⟩]
    have hoff : Disjoint (He φ P x y) S := by
      rw [disjoint_left]; intro z hz hzS
      have hzW : z ∉ W := fun h => disjoint_left.mp hWS h hzS
      have aux : ∀ x' ∈ A', z ∈ Q x' → False := by
        intro x' hx' hzQ
        obtain ⟨y', h3, h4⟩ := mem_biUnion.mp (mem_inter.mp hzQ).1
        rcases C.meet hxA had (mem_filter.mp hx').1 (mem_nb.mp (mem_of_mem_erase h3))
          (fun e => ne_of_mem_erase h3 (congrArg Prod.snd e).symm) hz h4 with h | h
        · exact hzW (h.2 ▸ hxW)
        · exact ne_of_mem_erase h3 h.1.symm
      rw [← hSQ] at hzS
      exact (mem_union.mp hzS).elim (aux _ hx₁) (aux _ hx₂)
    have hin := (mem_filter.mp (C.mem x y hxA had)).2
    change (if Disjoint (He φ P x y) W then _ else ¬ ((He φ P x y ∩ W).card = 2 ∧
      He φ P x y ∩ W ∉ J ∧ Disjoint (He φ P x y) S)) at hin
    rw [ite_eq_right (not_disjoint_iff.mpr ⟨φ x, by simp [He], hxW⟩), hW2] at hin
    refine mem_filter.mpr ⟨?_, by simp⟩
    by_contra hnJ
    exact hin ⟨card_pair fun e => had.ne (φ.injective e).symm, hnJ, hoff⟩
  have h1 : ((nb T y).filter fun x => x ∉ A').card ≤ (J.filter (φ y ∈ ·)).card := by
    refine card_le_card_of_injOn (fun x => {φ y, φ x}) hxs fun x hx' x' hx'' h => ?_
    have h1 : φ x ∈ ({φ y, φ x'} : Finset (Fin n)) := by
      have h : ({φ y, φ x} : Finset (Fin n)) = {φ y, φ x'} := h
      rw [← h]; simp
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact absurd (φ.injective h1) (mem_nb.mp (mem_filter.mp hx').1).ne'
    · exact φ.injective h1
  have h2 := card_filter_add_card_filter_not (s := nb T y) (fun x => x ∈ A')
  have h3 : ((nb T y).filter fun x => x ∈ A').card ≤ 2 := by
    rw [← hA2]; exact card_le_card fun x hx' => (mem_filter.mp hx').2
  omega

end

end HouWangSharedNeighbors
