import Conjectures.ErdosFowlerSosWilsonLines.Core

/-!
# A sharp line bound for finite linear spaces

The theorems of `results/erdos-fowler-sos-wilson-lines/PROOF.md`. The line bound and the
classification are proved in `ErdosFowlerSosWilsonLines.Core`. This file states constructions B and C as written in PROOF.md, their equivalence with
`IsPlaneDeletion`, the disjoint-line classification, and the replacements in construction A. -/

namespace ErdosFowlerSosWilsonLines

open Finset

/-- An affine plane of order `q`, PROOF.md Section 1: `q²` points, `q + 1` parallel classes,
each a partition into `q` sets of size `q`; lines from different classes meet once and any two
points determine a line. -/
structure AffinePlane (q : ℕ) where
  line : Fin (q + 1) → Fin q → Finset (Fin (q ^ 2))
  card_line : ∀ i j, (line i j).card = q
  partition : ∀ i t, ∃! j, t ∈ line i j
  meet : ∀ i i', i ≠ i' → ∀ j j', ∃! t, t ∈ line i j ∧ t ∈ line i' j'
  join : ∀ t t', t ≠ t' → ∃! p : Fin (q + 1) × Fin q, t ∈ line p.1 p.2 ∧ t' ∈ line p.1 p.2

variable {n : ℕ}

/-- The new points: `(g, j)` stands for line `j` of the `g`-th chosen class. -/
abbrev Entry (n : ℕ) := Fin n × Fin (n + 1)

def grp (g : Fin n) : Finset (Entry n) := univ.filter fun p => p.1 = g

def row (A : AffinePlane (n + 1)) (γ : Fin n ↪ Fin (n + 2)) (t : Fin ((n + 1) ^ 2)) :
    Finset (Entry n) := univ.filter fun p => t ∈ A.line (γ p.1) p.2

/-- Construction B. -/
def linesB (A : AffinePlane (n + 1)) (γ : Fin n ↪ Fin (n + 2)) :
    Finset (Finset (Entry n ⊕ Unit)) :=
  univ.image (fun g => insert (Sum.inr ()) ((grp g).image Sum.inl)) ∪
    univ.image (fun t => (row A γ t).image Sum.inl)

/-- Construction C with one marked point. -/
def linesC1 (A : AffinePlane (n + 1)) (γ : Fin n ↪ Fin (n + 2)) (u : Fin (n + 2))
    (a : Fin (n + 1)) : Finset (Finset (Entry n ⊕ Unit)) :=
  univ.image (fun g => (grp g).image Sum.inl) ∪
    univ.image (fun t => (row A γ t).image Sum.inl ∪
      if t ∈ A.line u a then {Sum.inr ()} else ∅)

/-- Two marked points, before deleting a group entry. -/
def linesC2full (A : AffinePlane (n + 1)) (γ : Fin n ↪ Fin (n + 2)) (u : Fin 2 → Fin (n + 2))
    (a : Fin 2 → Fin (n + 1)) : Finset (Finset (Entry n ⊕ Fin 2)) :=
  univ.image (fun g => (grp g).image Sum.inl) ∪
    univ.image (fun t => (row A γ t).image Sum.inl ∪
      (univ.filter fun k => t ∈ A.line (u k) (a k)).image Sum.inr)

/-- The points left after deleting the group entry `d`. -/
abbrev Kept (d : Entry n) := {x : Entry n ⊕ Fin 2 // x ≠ Sum.inl d}

/-- Construction C with two marked points. -/
def linesC2 (A : AffinePlane (n + 1)) (γ : Fin n ↪ Fin (n + 2)) (u : Fin 2 → Fin (n + 2))
    (a : Fin 2 → Fin (n + 1)) (d : Entry n) : Finset (Finset (Kept d)) :=
  (linesC2full A γ u a).image fun L => L.subtype fun x => x ≠ Sum.inl d

def IsB (n : ℕ) (lines : LineFamily n) : Prop :=
  ∃ (A : AffinePlane (n + 1)) (γ : Fin n ↪ Fin (n + 2))
    (e : Entry n ⊕ Unit ≃ Fin (n ^ 2 + n + 1)), lines = (linesB A γ).image (image e)

def IsC1 (n : ℕ) (lines : LineFamily n) : Prop :=
  ∃ (A : AffinePlane (n + 1)) (γ : Fin n ↪ Fin (n + 2)) (u : Fin (n + 2)) (a : Fin (n + 1)),
    (∀ g, γ g ≠ u) ∧
    ∃ e : Entry n ⊕ Unit ≃ Fin (n ^ 2 + n + 1), lines = (linesC1 A γ u a).image (image e)

def IsC2 (n : ℕ) (lines : LineFamily n) : Prop :=
  ∃ (A : AffinePlane (n + 1)) (γ : Fin n ↪ Fin (n + 2)) (u : Fin 2 → Fin (n + 2))
    (a : Fin 2 → Fin (n + 1)) (d : Entry n),
    Function.Injective u ∧ (∀ g k, γ g ≠ u k) ∧
    ∃ e : Kept d ≃ Fin (n ^ 2 + n + 1), lines = (linesC2 A γ u a d).image (image e)

/-! ### Traces -/

@[simp] lemma mem_trace {α β : Type*} [Fintype α] [DecidableEq β] {φ : α → β} {M : Finset β}
    {x : α} : x ∈ trace φ M ↔ φ x ∈ M := by simp [trace]

def big {α : Type*} (F : Finset (Finset α)) : Finset (Finset α) := F.filter fun L => 2 ≤ L.card

lemma big_trace_equiv {X β : Type*} [Fintype X] [DecidableEq X] [DecidableEq β] {v : ℕ}
    (P : Finset (Finset β)) (f : X → β) (e : X ≃ Fin v) (φ : Fin v → β)
    (h : ∀ x, φ (e x) = f x) :
    big (P.image (trace φ)) = (big (P.image (trace f))).image (image e) := by
  have htr : ∀ M, trace φ M = (trace f M).image e := by
    intro M
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.injective.mem_finset_image]
    simp [trace, h]
  unfold big
  rw [filter_image, filter_image, image_image]
  have : (P.filter fun M => 2 ≤ (trace φ M).card) = P.filter fun M => 2 ≤ (trace f M).card := by
    refine filter_congr fun M _ => ?_
    rw [htr, card_image_of_injective _ e.injective]
  rw [this]
  exact image_congr fun M _ => htr M

lemma big_split {X β ι κ G : Type*} [Fintype X] [Fintype ι] [Fintype κ] [Fintype G]
    [DecidableEq X] [DecidableEq β] (R : ι → Finset β) (C : κ → Finset β) (γ : G → κ)
    (f : X → β) (gl : G → Finset X) (rl : ι → Finset X)
    (hr : ∀ t, trace f (R t) = rl t) (hg : ∀ g, trace f (C (γ g)) = gl g)
    (hu : ∀ i, (∀ g, γ g ≠ i) → (trace f (C i)).card ≤ 1)
    (hr2 : ∀ t, 2 ≤ (rl t).card) (hg2 : ∀ g, 2 ≤ (gl g).card) :
    big ((univ.image R ∪ univ.image C).image (trace f)) = univ.image gl ∪ univ.image rl := by
  ext L
  simp only [big, mem_filter, mem_image, mem_union, mem_univ, true_and]
  constructor
  · rintro ⟨⟨M, (⟨t, rfl⟩ | ⟨i, rfl⟩), rfl⟩, h2⟩
    · exact Or.inr ⟨t, (hr t).symm⟩
    · by_cases hi : ∃ g, γ g = i
      · obtain ⟨g, rfl⟩ := hi
        exact Or.inl ⟨g, (hg g).symm⟩
      · have := hu i fun g e => hi ⟨g, e⟩
        omega
  · rintro (⟨g, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨⟨_, Or.inr ⟨_, rfl⟩, hg g⟩, hg2 g⟩
    · exact ⟨⟨_, Or.inl ⟨t, rfl⟩, hr t⟩, hr2 t⟩

/-- A dual picture of the projective closure of `A`: `pt (i, j)` for affine lines, `Z` for the
line at infinity, `R t` for affine points and `C i` for points at infinity. -/
structure Frame (A : AffinePlane (n + 1)) (β : Type*) where
  R : Fin ((n + 1) ^ 2) → Finset β
  C : Fin (n + 2) → Finset β
  pt : Fin (n + 2) × Fin (n + 1) → β
  Z : β
  inj : Function.Injective pt
  ne : ∀ p, pt p ≠ Z
  ptR : ∀ p t, pt p ∈ R t ↔ t ∈ A.line p.1 p.2
  ptC : ∀ p i, pt p ∈ C i ↔ p.1 = i
  ZR : ∀ t, Z ∉ R t
  ZC : ∀ i, Z ∈ C i

namespace Frame

variable {A : AffinePlane (n + 1)} {β : Type*} [DecidableEq β] (F : Frame A β)
  (γ : Fin n ↪ Fin (n + 2))

def P : Finset (Finset β) := univ.image F.R ∪ univ.image F.C

def fB : Entry n ⊕ Unit → β := Sum.elim (fun p => F.pt (γ p.1, p.2)) (fun _ => F.Z)

def fC1 (u : Fin (n + 2)) (a : Fin (n + 1)) : Entry n ⊕ Unit → β :=
  Sum.elim (fun p => F.pt (γ p.1, p.2)) (fun _ => F.pt (u, a))

def fC2 (u : Fin 2 → Fin (n + 2)) (a : Fin 2 → Fin (n + 1)) : Entry n ⊕ Fin 2 → β :=
  Sum.elim (fun p => F.pt (γ p.1, p.2)) (fun k => F.pt (u k, a k))

omit [DecidableEq β] in
lemma entry_inj : Function.Injective fun p : Entry n => F.pt (γ p.1, p.2) := by
  intro p q h
  have := F.inj h
  simp only [Prod.mk.injEq, γ.injective.eq_iff] at this
  exact Prod.ext this.1 this.2

omit [DecidableEq β] in
lemma fB_inj : Function.Injective (F.fB γ) := by
  rintro (p | ⟨⟩) (q | ⟨⟩) h
  · exact congrArg _ (F.entry_inj γ h)
  · exact absurd h (F.ne _)
  · exact absurd h.symm (F.ne _)
  · rfl

omit [DecidableEq β] in
lemma fC1_inj {u a} (hu : ∀ g, γ g ≠ u) : Function.Injective (F.fC1 γ u a) := by
  rintro (p | ⟨⟩) (q | ⟨⟩) h
  · exact congrArg _ (F.entry_inj γ h)
  · exact absurd (congrArg Prod.fst (F.inj h)) (hu _)
  · exact absurd (congrArg Prod.fst (F.inj h)).symm (hu _)
  · rfl

omit [DecidableEq β] in
lemma fC2_inj {u a} (hu : Function.Injective u) (hγ : ∀ g k, γ g ≠ u k) :
    Function.Injective (F.fC2 γ u a) := by
  rintro (p | k) (q | l) h
  · exact congrArg _ (F.entry_inj γ h)
  · exact absurd (congrArg Prod.fst (F.inj h)) (hγ _ _)
  · exact absurd (congrArg Prod.fst (F.inj h)).symm (hγ _ _)
  · exact congrArg _ (hu (congrArg Prod.fst (F.inj h)))

lemma card_grp (g : Fin n) : (grp g).card = n + 1 := by
  have : grp g = univ.image fun j : Fin (n + 1) => (g, j) := by
    ext p
    simp only [grp, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro rfl; exact ⟨p.2, rfl⟩
    · rintro ⟨j, rfl⟩; rfl
  rw [this, card_image_of_injective _ (fun a b h => congrArg Prod.snd h), card_univ,
    Fintype.card_fin]

lemma card_row (A : AffinePlane (n + 1)) (γ : Fin n ↪ Fin (n + 2)) (t) :
    (row A γ t).card = n := by
  choose F hF using fun i => A.partition i t
  have : row A γ t = univ.image fun g => (g, F (γ g)) := by
    ext p
    simp only [row, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      exact ⟨p.1, Prod.ext rfl ((hF _).2 _ h).symm⟩
    · rintro ⟨g, rfl⟩; exact (hF _).1
  rw [this, card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_univ,
    Fintype.card_fin]

lemma big_B (hn : 2 ≤ n) : big (F.P.image (trace (F.fB γ))) = linesB A γ := by
  refine big_split F.R F.C γ (F.fB γ) _ _ ?_ ?_ ?_ ?_ ?_
  · intro t
    ext (p | ⟨⟩) <;> simp [mem_trace, fB, row, F.ptR, F.ZR]
  · intro g
    ext (p | ⟨⟩) <;> simp [mem_trace, fB, grp, F.ptC, F.ZC]
  · intro i hi
    refine card_le_one_iff_subset_singleton.2 ⟨Sum.inr (), ?_⟩
    rintro (p | ⟨⟩) h
    · simp only [mem_trace, fB, Sum.elim_inl, F.ptC] at h
      exact absurd h (hi _)
    · simp
  · intro t
    rw [card_image_of_injective _ Sum.inl_injective, card_row]; omega
  · intro g
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inl_injective,
      card_grp]; omega

lemma big_C1 (hn : 2 ≤ n) {u a} (hu : ∀ g, γ g ≠ u) :
    big (F.P.image (trace (F.fC1 γ u a))) = linesC1 A γ u a := by
  refine big_split F.R F.C γ (F.fC1 γ u a) _ _ ?_ ?_ ?_ ?_ ?_
  · intro t
    ext (p | ⟨⟩)
    · by_cases h : t ∈ A.line u a <;> simp [mem_trace, fC1, row, F.ptR, h]
    · by_cases h : t ∈ A.line u a <;> simp [mem_trace, fC1, F.ptR, h]
  · intro g
    ext (p | ⟨⟩)
    · simp [mem_trace, fC1, grp, F.ptC]
    · simpa [mem_trace, fC1, F.ptC] using fun h => hu g h.symm
  · intro i hi
    refine card_le_one_iff_subset_singleton.2 ⟨Sum.inr (), ?_⟩
    rintro (p | ⟨⟩) h
    · simp only [mem_trace, fC1, Sum.elim_inl, F.ptC] at h
      exact absurd h (hi _)
    · simp
  · intro t
    refine le_trans ?_ (card_le_card subset_union_left)
    rw [card_image_of_injective _ Sum.inl_injective, card_row]; omega
  · intro g
    rw [card_image_of_injective _ Sum.inl_injective, card_grp]; omega

lemma big_C2 (hn : 3 ≤ n) {u a} (hu : Function.Injective u) (hγ : ∀ g k, γ g ≠ u k)
    (d : Entry n) :
    big (F.P.image (trace fun x : Kept d => F.fC2 γ u a x.1)) = linesC2 A γ u a d := by
  have htr : ∀ (M : Finset β) (N : Finset (Entry n ⊕ Fin 2)), trace (F.fC2 γ u a) M = N →
      trace (fun x : Kept d => F.fC2 γ u a x.1) M = N.subtype fun x => x ≠ Sum.inl d := by
    rintro M N rfl
    ext x
    simp [trace]
  have hcard : ∀ N : Finset (Entry n ⊕ Fin 2), N.card - 1 ≤
      (N.subtype fun x => x ≠ Sum.inl d).card := by
    intro N
    rw [card_subtype, filter_ne']
    exact pred_card_le_card_erase
  have : linesC2 A γ u a d =
      univ.image (fun g => ((grp g).image Sum.inl).subtype fun x => x ≠ Sum.inl d) ∪
      univ.image (fun t => ((row A γ t).image Sum.inl ∪
        (univ.filter fun k => t ∈ A.line (u k) (a k)).image Sum.inr).subtype
          fun x => x ≠ Sum.inl d) := by
    rw [linesC2, linesC2full, image_union, image_image, image_image]; rfl
  rw [this]
  refine big_split F.R F.C γ _ _ _ ?_ ?_ ?_ ?_ ?_
  · intro t
    refine htr _ _ ?_
    ext (p | k) <;> simp [mem_trace, fC2, row, F.ptR]
  · intro g
    refine htr _ _ ?_
    ext (p | k)
    · simp [mem_trace, fC2, grp, F.ptC]
    · simpa [mem_trace, fC2, F.ptC] using fun h => hγ g k h.symm
  · intro i hi
    refine card_le_one.2 ?_
    rintro ⟨p | k, hx⟩ h ⟨q | l, hy⟩ h'
    all_goals simp only [mem_trace, fC2, Sum.elim_inl,
      Sum.elim_inr, F.ptC] at h h'
    · exact absurd h (hi _)
    · exact absurd h (hi _)
    · exact absurd h' (hi _)
    · have := hu (h.trans h'.symm)
      subst this; rfl
  · intro t
    refine le_trans ?_ (hcard _)
    have h1 := card_le_card (subset_union_left (s₁ := (row A γ t).image Sum.inl)
      (s₂ := (univ.filter fun k => t ∈ A.line (u k) (a k)).image Sum.inr))
    rw [card_image_of_injective _ Sum.inl_injective, card_row] at h1
    omega
  · intro g
    refine le_trans ?_ (hcard _)
    rw [card_image_of_injective _ Sum.inl_injective, card_grp]; omega

end Frame

/-! ### Constructions B and C are plane deletions -/

/-- The dual of the projective closure of an affine plane. -/
lemma exists_frame (hn : 1 ≤ n) (A : AffinePlane (n + 1)) :
    ∃ F : Frame A (DualPoint (Fin (n + 2)) (n + 1)), IsPlane (n + 1) F.P := by
  choose c hc using fun i t => A.partition i t
  have hiff : ∀ i j t, c i t = j ↔ t ∈ A.line i j := by
    intro i j t
    constructor
    · rintro rfl; exact (hc i t).1
    · intro h; exact ((hc i t).2 j h).symm
  have orth : Orth c := by
    intro g g' hg r r' h h'
    refine (A.meet g g' hg (c g r) (c g' r)).unique ⟨(hc g r).1, (hc g' r).1⟩ ⟨?_, ?_⟩
    · exact (hiff _ _ _).1 h.symm
    · exact (hiff _ _ _).1 h'.symm
  refine ⟨⟨rowLine c, coordLine, Sum.inl, Sum.inr (), Sum.inl_injective,
    fun _ => Sum.inl_ne_inr, ?_, ?_, fun _ => inr_notMem_rowLine, fun _ => inr_mem_coordLine⟩,
    dual_plane (by omega) (Fintype.card_fin _) (Fintype.card_fin _) c orth⟩
  · rintro ⟨i, j⟩ t
    rw [inl_mem_rowLine, hiff]
  · rintro ⟨i, j⟩ i'
    exact inl_mem_coordLine

lemma deletion_of_model {X β : Type*} [Fintype X] [DecidableEq X] [Fintype β] [DecidableEq β]
    {P : Finset (Finset β)} (hP : IsPlane (n + 1) P) (f : X → β) (hf : Function.Injective f)
    (e : X ≃ Fin (n ^ 2 + n + 1)) {M₁ M₂ : Finset β} (h1 : M₁ ∈ P) (h2 : M₂ ∈ P)
    (h12 : M₁ ≠ M₂) (c1 : (trace f M₁).card ≤ 1) (c2 : (trace f M₂).card ≤ 1)
    {lines : LineFamily n} (h : lines = (big (P.image (trace f))).image (image e)) :
    IsPlaneDeletion n lines := by
  let e' : β ≃ Fin ((n + 1) ^ 2 + (n + 1) + 1) := Fintype.equivFinOfCardEq hP.card_points
  let φ : Fin (n ^ 2 + n + 1) → Fin ((n + 1) ^ 2 + (n + 1) + 1) := fun x => e' (f (e.symm x))
  have hφ : Function.Injective φ := e'.injective.comp (hf.comp e.symm.injective)
  have htr : ∀ M : Finset β, trace φ (M.image e') = (trace f M).image e := by
    intro M
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.injective.mem_finset_image]
    simp [trace, φ, e'.injective.mem_finset_image]
  have hc : ∀ M : Finset β, (trace φ (M.image e')).card = (trace f M).card := fun M => by
    rw [htr, card_image_of_injective _ e.injective]
  refine ⟨P.image (image e'), hP.toProjectivePlane e', ⟨φ, hφ⟩, M₁.image e',
    mem_image_of_mem _ h1, M₂.image e', mem_image_of_mem _ h2,
    fun hh => h12 (image_injective e'.injective hh), ?_, ?_, ?_⟩
  · exact (hc M₁).trans_le c1
  · exact (hc M₂).trans_le c2
  · change lines = big ((P.image (image e')).image (trace φ))
    have : (P.image (image e')).image (trace φ) = P.image (trace fun x => f (e.symm x)) := by
      rw [image_image]
      refine image_congr fun M _ => ?_
      ext x
      simp [trace, φ, e'.injective.mem_finset_image]
    rw [this, h]
    exact (big_trace_equiv P f e _ fun x => by rw [e.symm_apply_apply]).symm

lemma two_unused (γ : Fin n ↪ Fin (n + 2)) (u : Fin (n + 2)) :
    ∃ u', u' ≠ u ∧ ∀ g, γ g ≠ u' := by
  by_contra hc
  push Not at hc
  have : (univ : Finset (Fin (n + 2))) ⊆ insert u (univ.image γ) := by
    intro x _
    rw [mem_insert, mem_image]
    by_cases hx : x = u
    · exact Or.inl hx
    · obtain ⟨g, hg⟩ := hc x hx
      exact Or.inr ⟨g, mem_univ _, hg⟩
  have h1 := card_le_card this
  have h2 := card_insert_le u (univ.image γ)
  have h3 := card_image_le (s := univ) (f := γ)
  simp only [card_univ, Fintype.card_fin] at h1 h3
  omega

lemma exists_unused (γ : Fin n ↪ Fin (n + 2)) : ∃ u, ∀ g, γ g ≠ u := by
  by_contra hc
  push Not at hc
  have := Fintype.card_le_of_surjective γ hc
  simp at this

lemma deletion_of_B (hn : 3 ≤ n) {lines : LineFamily n} (h : IsB n lines) :
    IsPlaneDeletion n lines := by
  obtain ⟨A, γ, e, rfl⟩ := h
  obtain ⟨F, hF⟩ := exists_frame (by omega) A
  obtain ⟨u, hu⟩ := exists_unused γ
  obtain ⟨u', huu, hu'⟩ := two_unused γ u
  have mem : ∀ i, F.C i ∈ F.P := fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have small : ∀ i, (∀ g, γ g ≠ i) → (trace (F.fB γ) (F.C i)).card ≤ 1 := by
    intro i hi
    refine card_le_one_iff_subset_singleton.2 ⟨Sum.inr (), ?_⟩
    rintro (p | ⟨⟩) h
    · simp only [mem_trace, Frame.fB, Sum.elim_inl, F.ptC] at h
      exact absurd h (hi _)
    · simp
  have hne : F.C u' ≠ F.C u := by
    intro h
    have : F.pt (u, 0) ∈ F.C u' := h ▸ (F.ptC _ _).2 rfl
    exact huu ((F.ptC _ _).1 this).symm
  refine deletion_of_model hF (F.fB γ) (F.fB_inj γ) e (mem u') (mem u) hne (small _ hu')
    (small _ hu) ?_
  rw [F.big_B γ (by omega)]

lemma deletion_of_C1 (hn : 3 ≤ n) {lines : LineFamily n} (h : IsC1 n lines) :
    IsPlaneDeletion n lines := by
  obtain ⟨A, γ, u, a, hu, e, rfl⟩ := h
  obtain ⟨F, hF⟩ := exists_frame (by omega) A
  obtain ⟨u', huu, hu'⟩ := two_unused γ u
  have mem : ∀ i, F.C i ∈ F.P := fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have small : ∀ i, (∀ g, γ g ≠ i) → (trace (F.fC1 γ u a) (F.C i)).card ≤ 1 := by
    intro i hi
    refine card_le_one_iff_subset_singleton.2 ⟨Sum.inr (), ?_⟩
    rintro (p | ⟨⟩) h
    · simp only [mem_trace, Frame.fC1, Sum.elim_inl, F.ptC] at h
      exact absurd h (hi _)
    · simp
  have hne : F.C u' ≠ F.C u := by
    intro h
    have : F.pt (u, 0) ∈ F.C u' := h ▸ (F.ptC _ _).2 rfl
    exact huu ((F.ptC _ _).1 this).symm
  refine deletion_of_model hF _ (F.fC1_inj γ hu) e (mem u') (mem u) hne (small _ hu')
    (small _ hu) ?_
  rw [F.big_C1 γ (by omega) hu]

lemma deletion_of_C2 (hn : 3 ≤ n) {lines : LineFamily n} (h : IsC2 n lines) :
    IsPlaneDeletion n lines := by
  obtain ⟨A, γ, u, a, d, hu, hγ, e, rfl⟩ := h
  obtain ⟨F, hF⟩ := exists_frame (by omega) A
  have mem : ∀ i, F.C i ∈ F.P := fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have small : ∀ i, (∀ g, γ g ≠ i) →
      (trace (fun x : Kept d => F.fC2 γ u a x.1) (F.C i)).card ≤ 1 := by
    intro i hi
    refine card_le_one.2 ?_
    rintro ⟨p | k, hx⟩ h ⟨q | l, hy⟩ h'
    all_goals simp only [mem_trace, Frame.fC2, Sum.elim_inl,
      Sum.elim_inr, F.ptC] at h h'
    · exact absurd h (hi _)
    · exact absurd h (hi _)
    · exact absurd h' (hi _)
    · have := hu (h.trans h'.symm)
      subst this; rfl
  have hne : F.C (u 0) ≠ F.C (u 1) := by
    intro h
    have : F.pt (u 1, 0) ∈ F.C (u 0) := h ▸ (F.ptC _ _).2 rfl
    exact zero_ne_one (hu ((F.ptC _ _).1 this)).symm
  refine deletion_of_model hF _ (fun x y h => Subtype.ext (F.fC2_inj γ hu hγ h)) e
    (mem (u 0)) (mem (u 1)) hne (small _ fun g => hγ g 0) (small _ fun g => hγ g 1) ?_
  rw [F.big_C2 γ hn hu hγ d]

/-! ### Every plane deletion is construction B or C -/

lemma exists_equiv_of_range {X β : Type*} [Fintype X] {v : ℕ} (hX : Fintype.card X = v)
    (f : X → β) (φ : Fin v → β) (hφ : Function.Injective φ) (h : ∀ y, ∃ x, f x = φ y) :
    ∃ e : X ≃ Fin v, ∀ x, φ (e x) = f x := by
  choose g hg using h
  have ginj : Function.Injective g := fun a b e => hφ (by rw [← hg a, ← hg b, e])
  have gbij := (Fintype.bijective_iff_injective_and_card g).2 ⟨ginj, by rw [Fintype.card_fin, hX]⟩
  let eq := Equiv.ofBijective g gbij
  refine ⟨eq.symm, fun x => ?_⟩
  rw [← hg]
  exact congrArg f (eq.apply_symm_apply x)

lemma card_Kept (d : Entry n) : Fintype.card (Kept d) = n ^ 2 + n + 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have : n * (n + 1) = n ^ 2 + n := by ring
  omega

lemma card_X : Fintype.card (Entry n ⊕ Unit) = n ^ 2 + n + 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit]
  ring

lemma model_of_deletion (hn : 3 ≤ n) {lines : LineFamily n} (h : IsPlaneDeletion n lines) :
    IsB n lines ∨ IsC1 n lines ∨ IsC2 n lines := by
  obtain ⟨P, hP, φ, M1, h1, M2, h2, h12, c1, c2, rfl⟩ := h
  have hPl := hP.isPlane
  have hPd := hP.2.1
  obtain ⟨c, hc1, hc2⟩ := hPl.meet h1 h2
  -- classes: lines through `c`
  have hdeg : (thru P c).card = n + 2 := hPl.deg c
  let K : Fin (n + 2) ≃ thru P c := (Finset.equivFinOfCardEq hdeg).symm
  have hKP : ∀ i, (K i).1 ∈ P := fun i => (mem_thru.1 (K i).2).1
  have hKc : ∀ i, c ∈ (K i).1 := fun i => (mem_thru.1 (K i).2).2
  have hKsize : ∀ i, ((K i).1.erase c).card = n + 1 := fun i => by
    rw [card_erase_of_mem (hKc i), hPl.size _ (hKP i)]; rfl
  let E : ∀ i, Fin (n + 1) ≃ (K i).1.erase c := fun i => (Finset.equivFinOfCardEq (hKsize i)).symm
  let pt : Fin (n + 2) × Fin (n + 1) → Fin ((n + 1) ^ 2 + (n + 1) + 1) := fun p => (E p.1 p.2).1
  have ptK : ∀ p, pt p ∈ (K p.1).1 := fun p => mem_of_mem_erase (E p.1 p.2).2
  have ptc : ∀ p, pt p ≠ c := fun p => ne_of_mem_erase (E p.1 p.2).2
  have Kuniq : ∀ i i' x, x ≠ c → x ∈ (K i).1 → x ∈ (K i').1 → i = i' := by
    intro i i' x hx a b
    exact K.injective (Subtype.ext (hPd.eq_of_mem (hKP i) (hKP i') hx a (hKc i) b (hKc i')))
  have ptC : ∀ p i, pt p ∈ (K i).1 ↔ p.1 = i := by
    intro p i
    constructor
    · intro h; exact Kuniq _ _ _ (ptc p) (ptK p) h
    · rintro rfl; exact ptK p
  have ptinj : Function.Injective pt := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have : i = i' := (ptC (i, j) i').1 (h ▸ ptK (i', j'))
    subst this
    rw [(E i).injective (Subtype.ext h : E i j = E i j')]
  have ptsurj : ∀ x, x ≠ c → ∃ p, pt p = x := by
    intro x hx
    obtain ⟨M, hM, a, b⟩ := hPd.line (mem_univ c) (mem_univ x) hx.symm
    let i := K.symm ⟨M, mem_thru.2 ⟨hM, a⟩⟩
    have hi : (K i).1 = M := congrArg Subtype.val (K.apply_symm_apply _)
    have hx' : x ∈ (K i).1.erase c := mem_erase.2 ⟨hx, hi ▸ b⟩
    refine ⟨(i, (E i).symm ⟨x, hx'⟩), ?_⟩
    exact congrArg Subtype.val ((E i).apply_symm_apply _)
  -- affine points: lines off `c`
  have hoff : (P.filter fun M => c ∉ M).card = (n + 1) ^ 2 := by
    have h3 := card_filter_add_card_filter_not (s := P) (fun M => c ∈ M)
    have h4 : (P.filter fun M => c ∈ M).card = n + 2 := hdeg
    have h5 := hPl.card_lines
    omega
  let T : Fin ((n + 1) ^ 2) ≃ (P.filter fun M => c ∉ M) := (Finset.equivFinOfCardEq hoff).symm
  have hTP : ∀ t, (T t).1 ∈ P := fun t => (mem_filter.1 (T t).2).1
  have hTc : ∀ t, c ∉ (T t).1 := fun t => (mem_filter.1 (T t).2).2
  have Tsurj : ∀ M ∈ P, c ∉ M → ∃ t, (T t).1 = M := fun M hM hc =>
    ⟨T.symm ⟨M, mem_filter.2 ⟨hM, hc⟩⟩, congrArg Subtype.val (T.apply_symm_apply _)⟩
  have Tinj : ∀ t t', (T t).1 = (T t').1 → t = t' := fun t t' h => T.injective (Subtype.ext h)
  let line : Fin (n + 2) → Fin (n + 1) → Finset (Fin ((n + 1) ^ 2)) :=
    fun i j => univ.filter fun t => pt (i, j) ∈ (T t).1
  have memline : ∀ i j t, t ∈ line i j ↔ pt (i, j) ∈ (T t).1 := by simp [line]
  have card_line : ∀ i j, (line i j).card = n + 1 := by
    intro i j
    have himg : (line i j).image (fun t => (T t).1) = (thru P (pt (i, j))).erase (K i).1 := by
      ext M
      simp only [mem_image, mem_erase, mem_thru, memline]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨fun e => hTc t (e ▸ hKc i), hTP t, ht⟩
      · rintro ⟨hne, hM, hx⟩
        have hc : c ∉ M := fun hc => hne (hPd.eq_of_mem hM (hKP i) (ptc (i, j)) hx hc
          (ptK (i, j)) (hKc i))
        obtain ⟨t, ht⟩ := Tsurj M hM hc
        exact ⟨t, ht ▸ hx, ht⟩
    have := congrArg card himg
    rw [card_image_of_injective _ (fun t t' h => Tinj t t' h),
      card_erase_of_mem (mem_thru.2 ⟨hKP i, ptK (i, j)⟩), hPl.deg] at this
    exact this
  have partition : ∀ i t, ∃! j, t ∈ line i j := by
    intro i t
    obtain ⟨z, hzT, hzK⟩ := hPl.meet (hTP t) (hKP i)
    have hzc : z ≠ c := fun e => hTc t (e ▸ hzT)
    obtain ⟨⟨i', j⟩, hp⟩ := ptsurj z hzc
    have : i' = i := (ptC (i', j) i).1 (hp ▸ hzK)
    subst this
    refine ⟨j, (memline _ _ _).2 (hp ▸ hzT), fun j' h => ?_⟩
    change t ∈ line i' j' at h
    rw [memline] at h
    have e : pt (i', j') = pt (i', j) := by
      by_contra hne
      exact hTc t (hPd.eq_of_mem (hTP t) (hKP i') hne h (hp ▸ hzT) (ptK _) (ptK _) ▸ hKc i')
    exact (Prod.mk.inj (ptinj e)).2
  have meet : ∀ i i', i ≠ i' → ∀ j j', ∃! t, t ∈ line i j ∧ t ∈ line i' j' := by
    intro i i' hii j j'
    have hne : pt (i, j) ≠ pt (i', j') := fun e => hii (Prod.mk.inj (ptinj e)).1
    obtain ⟨M, hM, a, b⟩ := hPd.line (mem_univ _) (mem_univ _) hne
    have hc : c ∉ M := by
      intro hc
      have e1 : M = (K i).1 := hPd.eq_of_mem hM (hKP i) (ptc _) a hc (ptK (i, j)) (hKc i)
      exact hii ((ptC (i', j') i).1 (e1 ▸ b)).symm
    obtain ⟨t, rfl⟩ := Tsurj M hM hc
    refine ⟨t, ⟨(memline _ _ _).2 a, (memline _ _ _).2 b⟩, fun t' h => ?_⟩
    change t' ∈ line i j ∧ t' ∈ line i' j' at h
    rw [memline, memline] at h
    exact Tinj _ _ (hPd.eq_of_mem (hTP t') hM hne h.1 h.2 a b)
  have join : ∀ t t', t ≠ t' → ∃! p : Fin (n + 2) × Fin (n + 1),
      t ∈ line p.1 p.2 ∧ t' ∈ line p.1 p.2 := by
    intro t t' htt
    obtain ⟨z, hz, hz'⟩ := hPl.meet (hTP t) (hTP t')
    have hzc : z ≠ c := fun e => hTc t (e ▸ hz)
    obtain ⟨p, hp⟩ := ptsurj z hzc
    refine ⟨p, ⟨(memline _ _ _).2 (hp ▸ hz), (memline _ _ _).2 (hp ▸ hz')⟩, fun q hq => ?_⟩
    change t ∈ line q.1 q.2 ∧ t' ∈ line q.1 q.2 at hq
    rw [memline, memline] at hq
    apply ptinj
    rw [hp]
    by_contra hne
    exact htt (Tinj _ _ (hPd.eq_of_mem (hTP t) (hTP t') hne hq.1 hz hq.2 hz'))
  let A : AffinePlane (n + 1) := ⟨line, card_line, partition, meet, join⟩
  let F : Frame A (Fin ((n + 1) ^ 2 + (n + 1) + 1)) :=
    ⟨fun t => (T t).1, fun i => (K i).1, pt, c, ptinj, ptc,
      fun p t => (memline _ _ _).symm, ptC, hTc, hKc⟩
  have FP : F.P = P := by
    ext M
    simp only [Frame.P, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨t, rfl⟩ | ⟨i, rfl⟩)
      exacts [hTP t, hKP i]
    · intro hM
      by_cases hc : c ∈ M
      · exact Or.inr ⟨K.symm ⟨M, mem_thru.2 ⟨hM, hc⟩⟩,
          congrArg Subtype.val (K.apply_symm_apply _)⟩
      · exact Or.inl (Tsurj M hM hc)
  -- the two special classes
  let u0 := K.symm ⟨M1, mem_thru.2 ⟨h1, hc1⟩⟩
  let u1 := K.symm ⟨M2, mem_thru.2 ⟨h2, hc2⟩⟩
  have hu0 : (K u0).1 = M1 := congrArg Subtype.val (K.apply_symm_apply _)
  have hu1 : (K u1).1 = M2 := congrArg Subtype.val (K.apply_symm_apply _)
  have h01 : u0 ≠ u1 := fun e => h12 (by rw [← hu0, ← hu1, e])
  have hrest : (({u0, u1} : Finset (Fin (n + 2)))ᶜ).card = n := by
    rw [card_compl, card_pair h01, Fintype.card_fin]; rfl
  let Γ := (Finset.equivFinOfCardEq hrest).symm
  let γ : Fin n ↪ Fin (n + 2) := ⟨fun g => (Γ g).1, fun a b h => Γ.injective (Subtype.ext h)⟩
  have hγ0 : ∀ g, γ g ≠ u0 := fun g e => by
    have := (Γ g).2
    rw [mem_compl, mem_insert, mem_singleton] at this
    exact this (Or.inl e)
  have hγ1 : ∀ g, γ g ≠ u1 := fun g e => by
    have := (Γ g).2
    rw [mem_compl, mem_insert, mem_singleton] at this
    exact this (Or.inr e)
  have γsurj : ∀ i, i ≠ u0 → i ≠ u1 → ∃ g, γ g = i := by
    intro i a b
    have : i ∈ (({u0, u1} : Finset (Fin (n + 2)))ᶜ) := by simp [a, b]
    exact ⟨Γ.symm ⟨i, this⟩, congrArg Subtype.val (Γ.apply_symm_apply _)⟩
  -- at most one point of `φ` on `M1` and on `M2`
  have one1 : ∀ x y, φ x ∈ M1 → φ y ∈ M1 → x = y := fun x y a b =>
    card_le_one.1 c1 x (mem_filter.2 ⟨mem_univ _, a⟩) y (mem_filter.2 ⟨mem_univ _, b⟩)
  have one2 : ∀ x y, φ x ∈ M2 → φ y ∈ M2 → x = y := fun x y a b =>
    card_le_one.1 c2 x (mem_filter.2 ⟨mem_univ _, a⟩) y (mem_filter.2 ⟨mem_univ _, b⟩)
  have finish : ∀ {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ Fin (n ^ 2 + n + 1))
      (f : X → Fin ((n + 1) ^ 2 + (n + 1) + 1)) (_ : ∀ x, φ (e x) = f x)
      (L : Finset (Finset X)), big (F.P.image (trace f)) = L →
      (P.image (trace φ)).filter (fun L => 2 ≤ L.card) = L.image (image e) := by
    intro X _ _ e f he L hL
    rw [← hL, FP]
    exact big_trace_equiv P f e φ he
  by_cases hc : ∃ x0, φ x0 = c
  · obtain ⟨x0, hx0⟩ := hc
    have hr : ∀ y, ∃ x, F.fB γ x = φ y := by
      intro y
      by_cases hy : φ y = c
      · exact ⟨Sum.inr (), hy.symm⟩
      obtain ⟨⟨i, j⟩, hp⟩ := ptsurj _ hy
      have hi0 : i ≠ u0 := fun e => by
        have a : φ y ∈ M1 := by rw [← hp, ← hu0]; exact (ptC (i, j) u0).2 e
        exact hy (by rw [one1 y x0 a (hx0 ▸ hc1), hx0])
      have hi1 : i ≠ u1 := fun e => by
        have a : φ y ∈ M2 := by rw [← hp, ← hu1]; exact (ptC (i, j) u1).2 e
        exact hy (by rw [one2 y x0 a (hx0 ▸ hc2), hx0])
      obtain ⟨g, hg⟩ := γsurj i hi0 hi1
      exact ⟨Sum.inl (g, j), by rw [← hp, ← hg]; rfl⟩
    obtain ⟨e, he⟩ := exists_equiv_of_range card_X (F.fB γ) φ φ.injective hr
    exact Or.inl ⟨A, γ, e, finish e _ he _ (F.big_B γ (by omega))⟩
  -- `c` is deleted
  have notc : ∀ y, φ y ≠ c := fun y h => hc ⟨y, h⟩
  have one : ∀ u, u = u0 ∨ u = u1 → ∀ x y, φ x ∈ (K u).1 → φ y ∈ (K u).1 → x = y := by
    rintro u (rfl | rfl) x y a b
    · exact one1 x y (hu0 ▸ a) (hu0 ▸ b)
    · exact one2 x y (hu1 ▸ a) (hu1 ▸ b)
  have single : ∀ u, (u = u0 ∨ u = u1) → (∀ y i j, pt (i, j) = φ y → i = u ∨ ∃ g, γ g = i) →
      (∀ g, γ g ≠ u) → ∀ x1, φ x1 ∈ (K u).1 →
      IsC1 n ((P.image (trace φ)).filter fun L => 2 ≤ L.card) := by
    intro u hu hcover hγu x1 hx1
    obtain ⟨⟨i, a⟩, hp⟩ := ptsurj _ (notc x1)
    have : i = u := (ptC (i, a) u).1 (hp ▸ hx1)
    subst this
    have hr : ∀ y, ∃ x, F.fC1 γ i a x = φ y := by
      intro y
      obtain ⟨⟨i', j⟩, hq⟩ := ptsurj _ (notc y)
      rcases hcover y i' j hq with rfl | ⟨g, hg⟩
      · have : y = x1 := one i' hu y x1 (hq ▸ (ptC (i', j) i').2 rfl) hx1
        exact ⟨Sum.inr (), by rw [this, ← hp]; rfl⟩
      · exact ⟨Sum.inl (g, j), by rw [← hq, ← hg]; rfl⟩
    obtain ⟨e, he⟩ := exists_equiv_of_range card_X (F.fC1 γ i a) φ φ.injective hr
    exact ⟨A, γ, i, a, hγu, e, finish e _ he _ (F.big_C1 γ (by omega) hγu)⟩
  have cover : ∀ i, i = u0 ∨ i = u1 ∨ ∃ g, γ g = i := by
    intro i
    by_cases a : i = u0
    · exact Or.inl a
    by_cases b : i = u1
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (γsurj i a b))
  -- not every point can be a group entry
  have some_special : ∃ y, φ y ∈ (K u0).1 ∨ φ y ∈ (K u1).1 := by
    by_contra hno
    have : ∀ y, ∃ p : Entry n, F.pt (γ p.1, p.2) = φ y := by
      intro y
      obtain ⟨⟨i, j⟩, hq⟩ := ptsurj _ (notc y)
      rcases cover i with h | h | ⟨g, hg⟩
      · exact absurd ⟨y, Or.inl (hq ▸ (ptC (i, j) u0).2 h)⟩ hno
      · exact absurd ⟨y, Or.inr (hq ▸ (ptC (i, j) u1).2 h)⟩ hno
      · exact ⟨(g, j), by rw [← hq, ← hg]⟩
    choose s hs using this
    have := Fintype.card_le_of_injective s fun a b h => φ.injective (by rw [← hs a, ← hs b, h])
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    have e : n * (n + 1) = n ^ 2 + n := by ring
    omega
  by_cases s0 : ∃ x, φ x ∈ (K u0).1
  · by_cases s1 : ∃ x, φ x ∈ (K u1).1
    · obtain ⟨x1, hx1⟩ := s0
      obtain ⟨x2, hx2⟩ := s1
      obtain ⟨⟨i, a0⟩, hp0⟩ := ptsurj _ (notc x1)
      obtain ⟨⟨i', a1⟩, hp1⟩ := ptsurj _ (notc x2)
      have e0 : i = u0 := (ptC (i, a0) u0).1 (hp0 ▸ hx1)
      have e1 : i' = u1 := (ptC (i', a1) u1).1 (hp1 ▸ hx2)
      rw [e0] at hp0
      rw [e1] at hp1
      let u : Fin 2 → Fin (n + 2) := ![u0, u1]
      let a : Fin 2 → Fin (n + 1) := ![a0, a1]
      have uinj : Function.Injective u := by
        intro k l h
        fin_cases k <;> fin_cases l
        exacts [rfl, absurd h h01, absurd h.symm h01, rfl]
      have uγ : ∀ g k, γ g ≠ u k := by
        intro g k
        fin_cases k
        exacts [hγ0 g, hγ1 g]
      have hd : ∃ d : Entry n, ∀ y, φ y ≠ pt (γ d.1, d.2) := by
        by_contra hno
        push Not at hno
        choose s hs using hno
        have himg : ∀ x : Entry n ⊕ Fin 2, ∃ y, φ y = F.fC2 γ u a x := by
          rintro (d | k)
          · exact ⟨s d, hs d⟩
          · fin_cases k
            exacts [⟨x1, hp0.symm⟩, ⟨x2, hp1.symm⟩]
        choose w hw using himg
        have := Fintype.card_le_of_injective w fun x y h =>
          F.fC2_inj γ uinj uγ (by rw [← hw x, ← hw y, h])
        rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin] at this
        have e : n * (n + 1) = n ^ 2 + n := by ring
        omega
      obtain ⟨d, hd⟩ := hd
      have hr : ∀ y, ∃ x : Kept d, F.fC2 γ u a x.1 = φ y := by
        intro y
        obtain ⟨⟨i, j⟩, hq⟩ := ptsurj _ (notc y)
        rcases cover i with h | h | ⟨g, hg⟩
        · have : y = x1 := one u0 (Or.inl rfl) y x1 (hq ▸ (ptC (i, j) u0).2 h) hx1
          exact ⟨⟨Sum.inr 0, Sum.inr_ne_inl⟩, by rw [this, ← hp0]; rfl⟩
        · have : y = x2 := one u1 (Or.inr rfl) y x2 (hq ▸ (ptC (i, j) u1).2 h) hx2
          exact ⟨⟨Sum.inr 1, Sum.inr_ne_inl⟩, by rw [this, ← hp1]; rfl⟩
        · refine ⟨⟨Sum.inl (g, j), fun e => ?_⟩, by rw [← hq, ← hg]; rfl⟩
          exact hd y (by rw [← Sum.inl.inj e, ← hq, ← hg])
      obtain ⟨e, he⟩ := exists_equiv_of_range (card_Kept d) (fun x : Kept d => F.fC2 γ u a x.1)
        φ φ.injective hr
      exact Or.inr (Or.inr ⟨A, γ, u, a, d, uinj, uγ, e,
        finish e _ he _ (F.big_C2 γ hn uinj uγ d)⟩)
    · obtain ⟨x1, hx1⟩ := s0
      refine Or.inr (Or.inl (single u0 (Or.inl rfl) (fun y i j h => ?_) hγ0 x1 hx1))
      rcases cover i with e | e | e
      · exact Or.inl e
      · exact absurd ⟨y, h ▸ (ptC (i, j) u1).2 e⟩ s1
      · exact Or.inr e
  · obtain ⟨x1, hx1 | hx1⟩ := some_special
    · exact absurd ⟨x1, hx1⟩ s0
    refine Or.inr (Or.inl (single u1 (Or.inr rfl) (fun y i j h => ?_) hγ1 x1 hx1))
    rcases cover i with e | e | e
    · exact absurd ⟨y, h ▸ (ptC (i, j) u0).2 e⟩ s0
    · exact Or.inl e
    · exact Or.inr e

/-- `IsPlaneDeletion` is exactly constructions B and C as written. -/
theorem planeDeletion_iff (n : ℕ) (hn : 3 ≤ n) (lines : LineFamily n) :
    IsPlaneDeletion n lines ↔ IsB n lines ∨ IsC1 n lines ∨ IsC2 n lines := by
  refine ⟨model_of_deletion hn, ?_⟩
  rintro (h | h | h)
  exacts [deletion_of_B hn h, deletion_of_C1 hn h, deletion_of_C2 hn h]

/-- Theorem 2 in the written form. -/
theorem equality_iff_written (n : ℕ) (hn : 5 ≤ n) (lines : LineFamily n) :
    (IsTwoDesignOn univ lines ∧ lines.card = n ^ 2 + 3 * n + 1 ∧ ¬ IsNearPencil lines ∧
        ¬ IsProjectivePlane n lines ∧ ¬ IsOneLineBreak n lines) ↔
      IsTwoLineBreak n lines ∨ IsB n lines ∨ IsC1 n lines ∨ IsC2 n lines := by
  rw [equality_iff n hn, planeDeletion_iff n (by omega)]

/-! ### Disjoint lines: equality exactly in construction C -/

def HasDisjoint (n : ℕ) (lines : LineFamily n) : Prop :=
  ∃ A ∈ lines, ∃ B ∈ lines, A.card = n + 1 ∧ B.card = n + 1 ∧ Disjoint A B

lemma not_disjoint_B (_hn : 3 ≤ n) {lines : LineFamily n} (h : IsB n lines) :
    ¬ HasDisjoint n lines := by
  obtain ⟨A, γ, e, rfl⟩ := h
  rintro ⟨L, hL, -, -, hc, -, -⟩
  obtain ⟨M, hM, rfl⟩ := mem_image.1 hL
  rw [card_image_of_injective _ e.injective] at hc
  rcases mem_union.1 hM with hM | hM
  · obtain ⟨g, -, rfl⟩ := mem_image.1 hM
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inl_injective,
      Frame.card_grp] at hc
    omega
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hM
    rw [card_image_of_injective _ Sum.inl_injective, Frame.card_row] at hc
    omega

lemma disjoint_C1 (hn : 3 ≤ n) {lines : LineFamily n} (h : IsC1 n lines) :
    HasDisjoint n lines := by
  obtain ⟨A, γ, u, a, -, e, rfl⟩ := h
  have mem : ∀ g, ((grp g).image Sum.inl).image e ∈ (linesC1 A γ u a).image (image e) :=
    fun g => mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ g)))
  have card : ∀ g : Fin n, (((grp g).image (Sum.inl (β := Unit))).image e).card = n + 1 := by
    intro g
    rw [card_image_of_injective _ e.injective, card_image_of_injective _ Sum.inl_injective,
      Frame.card_grp]
  refine ⟨_, mem ⟨0, by omega⟩, _, mem ⟨1, by omega⟩, card _, card _, ?_⟩
  rw [disjoint_image e.injective, disjoint_image Sum.inl_injective, disjoint_left]
  intro p a b
  simp only [grp, mem_filter, mem_univ, true_and] at a b
  rw [a] at b
  exact absurd (congrArg Fin.val b) (by simp)

lemma disjoint_C2 (hn : 3 ≤ n) {lines : LineFamily n} (h : IsC2 n lines) :
    HasDisjoint n lines := by
  obtain ⟨A, γ, u, a, d, -, -, e, rfl⟩ := h
  have mem : ∀ g, (((grp g).image Sum.inl).subtype fun x => x ≠ Sum.inl d).image e ∈
      (linesC2 A γ u a d).image (image e) := fun g => mem_image_of_mem _
    (mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ g))))
  have card : ∀ g, g ≠ d.1 →
      ((((grp g).image Sum.inl).subtype fun x => x ≠ Sum.inl d).image e).card = n + 1 := by
    intro g hg
    rw [card_image_of_injective _ e.injective, card_subtype, filter_true_of_mem,
      card_image_of_injective _ Sum.inl_injective, Frame.card_grp]
    intro x hx e
    subst e
    obtain ⟨p, hp, h⟩ := mem_image.1 hx
    cases Sum.inl.inj h
    exact hg (mem_filter.1 hp).2.symm
  obtain ⟨g, g', h1, h2, h12⟩ : ∃ g g' : Fin n, g ≠ d.1 ∧ g' ≠ d.1 ∧ g ≠ g' := by
    have : 1 < (univ.erase d.1).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨g, hg, g', hg', h⟩ := one_lt_card.1 this
    exact ⟨g, g', ne_of_mem_erase hg, ne_of_mem_erase hg', h⟩
  refine ⟨_, mem g, _, mem g', card _ h1, card _ h2, ?_⟩
  rw [disjoint_image e.injective, disjoint_left]
  intro x a b
  rw [mem_subtype, mem_image] at a b
  obtain ⟨p, hp, hpx⟩ := a
  obtain ⟨q, hq, hqx⟩ := b
  cases Sum.inl.inj (hpx.trans hqx.symm)
  exact h12 ((mem_filter.1 hp).2.symm.trans (mem_filter.1 hq).2)

/-- With two disjoint lines of size `n + 1`, equality occurs precisely in construction C. -/
theorem disjoint_classification (n : ℕ) (hn : 5 ≤ n) (lines : LineFamily n) :
    (IsTwoDesignOn univ lines ∧ lines.card = n ^ 2 + 3 * n + 1 ∧ HasDisjoint n lines) ↔
      IsC1 n lines ∨ IsC2 n lines := by
  constructor
  · rintro ⟨h, hb, hd⟩
    have hd' := hd
    obtain ⟨A, hA, B, hB, hAc, hBc, hAB⟩ := hd'
    have hno : ¬ ∃ x ∈ A, x ∈ B := fun ⟨x, a, b⟩ => disjoint_left.1 hAB a b
    rcases (equality_iff_written n hn lines).1 ⟨h, hb,
      fun c => hno (nearPencil_meet c hA hB (by omega) (by omega)),
      fun c => hno (c.isPlane.meet hA hB),
      fun c => hno ((oneLineBreak_lines c).2 A hA B hB hAc hBc)⟩ with c | c | c | c
    · exact absurd ((twoLineBreak_spec (by omega) c).2.2.2.2.2 A hA B hB hAc hBc) hno
    · exact absurd hd (not_disjoint_B (by omega) c)
    exacts [Or.inl c, Or.inr c]
  · intro hc
    have hd : HasDisjoint n lines :=
      hc.elim (disjoint_C1 (by omega)) (disjoint_C2 (by omega))
    have h := (equality_iff_written n hn lines).2 (Or.inr (Or.inr hc))
    exact ⟨h.1, h.2.1, hd⟩

/-! ### Construction A: each replacement is a near pencil or a projective plane -/

/-- A linear space on `S` with `|S|` lines is a near pencil or a projective plane
(de Bruijn–Erdős equality case). -/
theorem deBruijn_erdos_eq {α : Type*} [DecidableEq α] {S : Finset α} {R : Finset (Finset α)}
    (h : IsTwoDesignOn S R) (h2 : 2 ≤ R.card) (heq : R.card = S.card) :
    (∃ L ∈ R, L.card + 1 = S.card) ∨
      ∃ s, 2 ≤ s ∧ S.card = s ^ 2 + s + 1 ∧ ∀ L ∈ R, L.card = s + 1 := by
  -- no line is all of `S`
  have hfull : ∀ L ∈ R, L.card < S.card := by
    intro L hL
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h.sub hL, fun e => ?_⟩)
    obtain ⟨M, hM, hML⟩ := exists_mem_ne (by omega : 1 < R.card) L
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (h.two hM)
    exact hML (h.eq_of_mem hM hL hxy hx hy (e ▸ h.sub hM hx) (e ▸ h.sub hM hy))
  have hdeg : ∀ x ∈ S, (thru R x).card < R.card := by
    intro x hx
    by_contra hc
    have hall : thru R x = R :=
      eq_of_subset_of_card_le (filter_subset _ _) (not_lt.1 hc)
    have h1 := h.sum_thru hx
    rw [hall] at h1
    have h3 : R.card ≤ ∑ L ∈ R, (L.card - 1) := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun L hL => by have := h.two hL; omega
    have := card_pos.2 ⟨x, hx⟩
    omega
  -- Conway's double count
  have key : ∀ L ∈ R, ∀ x ∈ S, x ∉ L → (thru R x).card = L.card := by
    set b : ℚ := (R.card : ℚ) with hb
    have hbpos : 0 < b := by rw [hb]; exact_mod_cast (by omega : 0 < R.card)
    let f : Finset α → α → ℚ := fun L x => if x ∈ L then 0 else (b - (thru R x).card)⁻¹
    let g : Finset α → α → ℚ := fun L x => if x ∈ L then 0 else (b - L.card)⁻¹
    have cnt : ∀ x ∈ S, (R.filter fun L => x ∉ L).card + (thru R x).card = R.card := by
      intro x _
      rw [add_comm]
      exact card_filter_add_card_filter_not (s := R) (fun L => x ∈ L)
    have sumf : ∑ x ∈ S, ∑ L ∈ R, f L x = S.card := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun x hx => ?_
      simp only [f]
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      have := cnt x hx
      have h3 : ((R.filter fun L => x ∉ L).card : ℚ) = b - (thru R x).card := by
        rw [hb, ← this]; push_cast; ring
      rw [h3, mul_inv_cancel₀, Nat.cast_one]
      have h4 : ((thru R x).card : ℚ) < b := by rw [hb]; exact_mod_cast hdeg x hx
      exact (sub_pos.2 h4).ne'
    have sumg : ∑ L ∈ R, ∑ x ∈ S, g L x = R.card := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun L hL => ?_
      simp only [g]
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      have h3 : ((S.filter fun x => x ∉ L).card : ℚ) = b - L.card := by
        have e : (S.filter fun x => x ∉ L) = S \ L := by
          ext; simp
        rw [e, card_sdiff_of_subset (h.sub hL), Nat.cast_sub (card_le_card (h.sub hL)), hb, heq]
      rw [h3, mul_inv_cancel₀, Nat.cast_one]
      have h4 : (L.card : ℚ) < b := by rw [hb, heq]; exact_mod_cast hfull L hL
      exact (sub_pos.2 h4).ne'
    have le : ∀ p ∈ R ×ˢ S, g p.1 p.2 ≤ f p.1 p.2 := by
      rintro ⟨L, x⟩ hp
      rw [mem_product] at hp
      simp only [f, g]
      split
      · exact le_refl _
      · next hx =>
        have h1 := h.card_le_thru hp.1 hp.2 hx
        have h4 : ((thru R x).card : ℚ) < b := by rw [hb]; exact_mod_cast hdeg x hp.2
        refine inv_anti₀ (sub_pos.2 h4) ?_
        have : (L.card : ℚ) ≤ (thru R x).card := by exact_mod_cast h1
        linarith
    have eqsum : ∑ p ∈ R ×ˢ S, g p.1 p.2 = ∑ p ∈ R ×ˢ S, f p.1 p.2 := by
      rw [sum_product, sum_product_right, sumg, sumf, heq]
    intro L hL x hx hxL
    have := (sum_eq_sum_iff_of_le le).1 eqsum (L, x) (mem_product.2 ⟨hL, hx⟩)
    simp only [f, g, hxL, ite_false] at this
    exact_mod_cast (sub_right_inj.1 (inv_injective this)).symm
  have meets : ∀ L ∈ R, ∀ M ∈ R, (∃ x ∈ M, x ∉ L) → ∃ z ∈ L, z ∈ M := by
    rintro L hL M hM ⟨x, hxM, hxL⟩
    exact h.meets hL (h.sub hM hxM) hxL (key L hL x (h.sub hM hxM) hxL).le hM hxM
  by_cases hcov : ∃ L ∈ R, ∃ M ∈ R, L ≠ M ∧ S ⊆ L ∪ M
  · obtain ⟨L, hL, M, hM, hLM, hS⟩ := hcov
    left
    -- one of the two has a single private point
    have priv : ∀ (A B : Finset α), A ∈ R → B ∈ R → A ≠ B → ¬ B ⊆ A := by
      intro A B hA hB hAB hsub
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (h.two hB)
      exact hAB (h.eq_of_mem hA hB hxy (hsub hx) (hsub hy) hx hy)
    have small : (L \ M).card ≤ 1 ∨ (M \ L).card ≤ 1 := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      obtain ⟨a, ha, a', ha', haa⟩ := one_lt_card.1 hc.1
      obtain ⟨c, hc', c', hc'', hcc⟩ := one_lt_card.1 hc.2
      rw [mem_sdiff] at ha ha' hc' hc''
      have hac : a ≠ c := fun e => ha.2 (e ▸ hc'.1)
      have hac' : a' ≠ c' := fun e => ha'.2 (e ▸ hc''.1)
      obtain ⟨N, hN, h1, h2⟩ := h.line (h.sub hL ha.1) (h.sub hM hc'.1) hac
      obtain ⟨N', hN', h3, h4⟩ := h.line (h.sub hL ha'.1) (h.sub hM hc''.1) hac'
      have NL : N ≠ L := fun e => hc'.2 (e ▸ h2)
      have NM : N ≠ M := fun e => ha.2 (e ▸ h1)
      have N'L : N' ≠ L := fun e => hc''.2 (e ▸ h4)
      have N'M : N' ≠ M := fun e => ha'.2 (e ▸ h3)
      have NN : N ≠ N' := fun e => NL (h.eq_of_mem hN hL haa h1 (e ▸ h3) ha.1 ha'.1)
      have out : ∃ x ∈ N', x ∉ N := ⟨a', h3, fun e =>
        NL (h.eq_of_mem hN hL haa h1 e ha.1 ha'.1)⟩
      obtain ⟨z, hz, hz'⟩ := meets N hN N' hN' out
      rcases mem_union.1 (hS (h.sub hN hz)) with hzL | hzM
      · have e1 : z = a := by
          by_contra hne
          exact NL (h.eq_of_mem hN hL hne hz h1 hzL ha.1)
        have e2 : z = a' := by
          by_contra hne
          exact N'L (h.eq_of_mem hN' hL hne hz' h3 hzL ha'.1)
        exact haa (e1.symm.trans e2)
      · have e1 : z = c := by
          by_contra hne
          exact NM (h.eq_of_mem hN hM hne hz h2 hzM hc'.1)
        have e2 : z = c' := by
          by_contra hne
          exact N'M (h.eq_of_mem hN' hM hne hz' h4 hzM hc''.1)
        exact hcc (e1.symm.trans e2)
    have finish : ∀ A B : Finset α, A ∈ R → B ∈ R → A ≠ B → S ⊆ A ∪ B → (B \ A).card ≤ 1 →
        A.card + 1 = S.card := by
      intro A B hA hB hAB hS hc
      have e : S \ A = B \ A := by
        ext x
        simp only [mem_sdiff]
        constructor
        · rintro ⟨hx, hxA⟩
          exact ⟨(mem_union.1 (hS hx)).resolve_left hxA, hxA⟩
        · rintro ⟨hx, hxA⟩
          exact ⟨h.sub hB hx, hxA⟩
      have h1 := card_sdiff_add_card_eq_card (h.sub hA)
      rw [e] at h1
      have h3 : 0 < (B \ A).card := by
        rw [card_pos, sdiff_nonempty]
        exact priv A B hA hB hAB
      omega
    rcases small with s | s
    · exact ⟨M, hM, finish M L hM hL hLM.symm (by rwa [union_comm]) s⟩
    · exact ⟨L, hL, finish L M hL hM hLM hS s⟩
  · have offboth : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → L.card = M.card := by
      intro L hL M hM hLM
      have : ¬ S ⊆ L ∪ M := fun hs => hcov ⟨L, hL, M, hM, hLM, hs⟩
      obtain ⟨x, hx, hxn⟩ := not_subset.1 this
      rw [mem_union, not_or] at hxn
      rw [← key L hL x hx hxn.1, ← key M hM x hx hxn.2]
    obtain ⟨L, hL, M, hM, hLM⟩ := one_lt_card.1 (by omega : 1 < R.card)
    have size : ∀ N ∈ R, N.card = L.card := by
      intro N hN
      by_cases e : N = L
      · rw [e]
      · exact offboth N hN L hL e
    obtain ⟨x, hx, hxL⟩ : ∃ x ∈ S, x ∉ L := by
      by_contra hc
      push Not at hc
      have := card_le_card (show S ⊆ L from hc)
      have := hfull L hL
      omega
    have hr := key L hL x hx hxL
    have h2L := h.two hL
    obtain ⟨s, hs⟩ : ∃ s, L.card = s + 1 := ⟨L.card - 1, by omega⟩
    have h1 := h.sum_thru hx
    have h3 : ∑ N ∈ thru R x, (N.card - 1) = (s + 1) * s := by
      rw [sum_congr rfl (g := fun _ => s), sum_const, smul_eq_mul, hr, hs]
      intro N hN
      rw [size N (mem_thru.1 hN).1, hs]; rfl
    have hS : S.card = s ^ 2 + s + 1 := by
      have := card_pos.2 ⟨x, hx⟩
      have e : (s + 1) * s = s ^ 2 + s := by ring
      omega
    by_cases hs2 : 2 ≤ s
    · exact Or.inr ⟨s, hs2, hS, fun N hN => (size N hN).trans hs⟩
    · left
      have : s = 1 := by omega
      subst this
      exact ⟨L, hL, by rw [hs, hS]; rfl⟩

/-- The replacements in construction A. -/
theorem replacement_nearPencil_or_plane {S : Finset (Fin (n ^ 2 + n + 1))} {R : LineFamily n}
    (_hn : 1 ≤ n) (hS : S.card = n + 1) (hR : R.card = n + 1) (h : IsTwoDesignOn S R) :
    (∃ L ∈ R, L.card + 1 = S.card) ∨
      ∃ s, 2 ≤ s ∧ S.card = s ^ 2 + s + 1 ∧ ∀ L ∈ R, L.card = s + 1 :=
  deBruijn_erdos_eq h (by omega) (by omega)

/-! ### The prime-order examples of Section 1 -/

theorem exists_plane_of_prime (p : ℕ) [Fact p.Prime] :
    ∃ plane : LineFamily p, IsProjectivePlane p plane := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : ZMod p ≃ Fin p := Fintype.equivFinOfCardEq (ZMod.card p)
  let F : Option (ZMod p) → ZMod p × ZMod p → Fin p := fun g r =>
    g.elim (e r.1) fun m => e (r.2 + m * r.1)
  have orth : Orth F := by
    rintro (_ | m) (_ | m') hg r r' h h'
    · exact absurd rfl hg
    · have a : r.1 = r'.1 := e.injective h
      have b : r.2 + m' * r.1 = r'.2 + m' * r'.1 := e.injective h'
      rw [← a] at b
      exact Prod.ext a (add_right_cancel b)
    · have a : r.1 = r'.1 := e.injective h'
      have b : r.2 + m * r.1 = r'.2 + m * r'.1 := e.injective h
      rw [← a] at b
      exact Prod.ext a (add_right_cancel b)
    · have a : r.2 + m * r.1 = r'.2 + m * r'.1 := e.injective h
      have b : r.2 + m' * r.1 = r'.2 + m' * r'.1 := e.injective h'
      have hm : m - m' ≠ 0 := sub_ne_zero.2 fun c => hg (by rw [c])
      have c : (m - m') * (r.1 - r'.1) = 0 := by linear_combination a - b
      have d : r.1 = r'.1 := sub_eq_zero.1 ((mul_eq_zero.1 c).resolve_left hm)
      rw [← d] at a
      exact Prod.ext d (add_right_cancel a)
  have h := dual_plane (q := p) hp.two_le (Γ := Option (ZMod p)) (ρ := ZMod p × ZMod p)
    (by rw [Fintype.card_option, ZMod.card]) (by rw [Fintype.card_prod, ZMod.card, sq]) F orth
  exact ⟨_, h.toProjectivePlane (Fintype.equivFinOfCardEq h.card_points)⟩

end ErdosFowlerSosWilsonLines
