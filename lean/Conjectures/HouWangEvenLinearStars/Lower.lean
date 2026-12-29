import Conjectures.HouWangEvenLinearStars.Config

/-!
# The construction avoids the forbidden configurations

A star centred in the core uses distinct neighbours of its centre, except that one petal at `z` may
have a trace of the second kind. Two disjoint stars with `2l + 1` petals need `4l + 4` points of the
core. For trees the forest bound of `Conjectures.HouWangSharedNeighbors.Copies` reduces to these two
statements.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

set_option linter.unusedSectionVars false

noncomputable section

namespace Cfg

variable {n l : ℕ} (C : Cfg n l) {ι : Type*} {c : Fin n} {N : Finset ι} {D : ι → Finset (Fin n)}

section

variable (hc : ∀ y ∈ N, c ∈ D y)
  (hD : ∀ y ∈ N, ∀ y' ∈ N, y ≠ y' → ∀ z ∈ D y, z ∈ D y' → z = c)
include hD

/-- Petals with a point in `T` other than the centre are at most as many as the points of `T`. -/
lemma petals_inj {T : Finset (Fin n)} (h : ∀ y ∈ N, ∃ z ∈ D y, z ≠ c ∧ z ∈ T) : N.card ≤ T.card := by
  have : Nonempty (Fin n) ∨ N = ∅ := by
    rcases N.eq_empty_or_nonempty with h' | ⟨y, hy⟩
    exacts [Or.inr h', Or.inl ⟨(h y hy).choose⟩]
  rcases this with hne | rfl
  · choose! f hf using h
    refine card_le_card_of_injOn f (fun y hy => (hf y hy).2.2) fun y hy y' hy' he => ?_
    by_contra hyy
    exact (hf y hy).2.1 (hD y hy y' hy' hyy _ (hf y hy).1 (he ▸ (hf y' hy').1))
  · simp

variable (hN : ∀ y ∈ N, C.Ok (D y ∩ C.S))
include hN

lemma petals_out (hcS : c ∉ C.S) : 2 * N.card ≤ (N.biUnion D ∩ C.S).card := by
  have h : N.biUnion D ∩ C.S = N.biUnion fun y => D y ∩ C.S := biUnion_inter _ _ _
  rw [h, card_biUnion, mul_comm, ← smul_eq_mul]
  · exact card_nsmul_le_sum _ _ _ fun y hy => (hN y hy).two_le
  · intro y hy y' hy' hne
    rw [Function.onFun, disjoint_left]; intro z hz hz'
    obtain ⟨h1, h2⟩ := mem_inter.mp hz
    exact hcS (hD y hy y' hy' hne z h1 (mem_inter.mp hz').1 ▸ h2)

include hc

/-- **A star has at most `2l + 1` petals.** -/
lemma petals_le : N.card ≤ 2 * l + 1 := by
  by_cases hcS : c ∈ C.S
  swap
  · have h1 := C.petals_out hD hN hcS
    have h2 := card_le_card (inter_subset_right : N.biUnion D ∩ C.S ⊆ C.S)
    rw [C.card_S] at h2; omega
  by_cases hz : c = C.z
  · subst hz
    have h1 : (N.filter fun y => ∃ z ∈ D y, C.G.Adj C.z z).card ≤ 2 * l := by
      rw [← C.deg_z]
      refine petals_inj (D := D) (fun y hy y' hy' => hD y (mem_filter.mp hy).1 y'
        (mem_filter.mp hy').1) fun y hy => ?_
      obtain ⟨z, h1, h2⟩ := (mem_filter.mp hy).2
      exact ⟨z, h1, h2.ne', mem_nb.mpr h2⟩
    have h2 : (N.filter fun y => ¬ ∃ z ∈ D y, C.G.Adj C.z z).card ≤ 1 := by
      rw [card_le_one]
      have key : ∀ y ∈ N.filter fun y => ¬ ∃ z ∈ D y, C.G.Adj C.z z,
          (∃ u ∈ D y, u ∈ C.P₀) ∧ (C.c ∈ D y ∨ C.P₀ ⊆ D y) := by
        intro y hy
        obtain ⟨hy, h⟩ := mem_filter.mp hy
        rcases hN y hy with h' | ⟨-, -, ⟨u, hu, hu'⟩, -, h'⟩
        · obtain ⟨w, hw, h2⟩ := h'.2 C.z (mem_inter.mpr ⟨hc y hy, hcS⟩)
          exact absurd ⟨w, (mem_inter.mp hw).1, h2⟩ h
        · exact ⟨⟨u, (mem_inter.mp hu).1, hu'⟩, h'.imp (fun h => (mem_inter.mp h).1)
            fun h => h.trans inter_subset_left⟩
      intro y hy y' hy'
      by_contra hne
      have hm := hD y (mem_filter.mp hy).1 y' (mem_filter.mp hy').1 hne
      obtain ⟨⟨u, hu, hu'⟩, h1⟩ := key y hy
      obtain ⟨⟨w, hw, hw'⟩, h2⟩ := key y' hy'
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact C.Q₀_ne C.hc (hm _ h1 h2)
        · exact C.P₀_ne hu' (hm _ hu (h2 hu'))
      · exact C.P₀_ne hw' (hm _ (h1 hw') hw)
    have h3 := card_filter_add_card_filter_not (s := N) fun y => ∃ z ∈ D y, C.G.Adj C.z z
    omega
  · rw [← C.deg hcS hz]
    refine petals_inj hD fun y hy => ?_
    have hcQ := mem_inter.mpr ⟨hc y hy, hcS⟩
    have : ∃ w ∈ D y ∩ C.S, C.G.Adj c w := by
      rcases hN y hy with h | ⟨-, h1, ⟨u, hu, hu'⟩, ⟨w, hw, hw'⟩, -⟩
      · exact h.2 c hcQ
      · rcases mem_union.mp (h1 (mem_erase.mpr ⟨hz, hcQ⟩)) with h | h
        · exact ⟨w, hw, C.parts.comP c h w (mem_union_right _ hw')⟩
        · exact ⟨u, hu, (C.parts.comP u hu' c (mem_union_right _ h)).symm⟩
    obtain ⟨w, hw, h⟩ := this
    exact ⟨w, (mem_inter.mp hw).1, h.ne', mem_nb.mpr h⟩

/-- **A star uses more points of the core than it has petals.** -/
lemma petals_points (hpos : N.Nonempty) : N.card + 1 ≤ (N.biUnion D ∩ C.S).card := by
  by_cases hcS : c ∈ C.S
  · obtain ⟨y₀, hy₀⟩ := hpos
    have hcU : c ∈ N.biUnion D ∩ C.S := mem_inter.mpr ⟨mem_biUnion.mpr ⟨y₀, hy₀, hc _ hy₀⟩, hcS⟩
    rw [← card_erase_add_one hcU]
    refine Nat.add_le_add_right (petals_inj hD fun y hy => ?_) 1
    obtain ⟨z, hz, hzc⟩ := exists_mem_ne (hN y hy).two_le c
    obtain ⟨h1, h2⟩ := mem_inter.mp hz
    exact ⟨z, h1, hzc, mem_erase.mpr ⟨hzc, mem_inter.mpr ⟨mem_biUnion.mpr ⟨y, hy, h1⟩, h2⟩⟩⟩
  · have := C.petals_out hD hN hcS
    have := card_pos.mpr hpos
    omega

end

/-- Members off `W` have permitted traces. -/
lemma ok_of_mem {r : ℕ} {W X : Finset (Fin n)} (hX : X ∈ C.fam r W) (hd : Disjoint X W) :
    C.Ok (X ∩ C.S) := (mem_filter.mp hX).2.resolve_left fun h => h hd

/-- The construction has no linear `(2l + 2)`-star. -/
theorem no_star (r : ℕ) : ¬ HasLinStar (C.fam r ∅) (2 * l + 2) := by
  rintro ⟨c, E, h1, h2⟩
  have := C.petals_le (c := c) (N := univ) (D := E) (fun i _ => (h1 i).2)
    (fun i _ j _ hij z hz hz' => by
      have := mem_inter.mpr ⟨hz, hz'⟩
      rwa [h2 i j hij, mem_singleton] at this)
    fun i _ => C.ok_of_mem (h1 i).1 (disjoint_empty_right _)
  rw [card_univ, Fintype.card_fin] at this; omega

/-- The construction has no two disjoint linear `(2l + 1)`-stars. -/
theorem no_two_stars (r : ℕ) : ¬ HasTwoLinStars (C.fam r ∅) (2 * l + 1) := by
  rintro ⟨c, c', E, E', ⟨h1, h2⟩, ⟨h1', h2'⟩, hd⟩
  have key : ∀ (c : Fin n) (E : Fin (2 * l + 1) → Finset (Fin n)),
      (∀ i, E i ∈ C.fam r ∅ ∧ c ∈ E i) → (∀ i j, i ≠ j → E i ∩ E j = {c}) →
      2 * l + 2 ≤ (univ.biUnion E ∩ C.S).card := by
    intro c E h1 h2
    have := C.petals_points (c := c) (N := univ) (D := E) (fun i _ => (h1 i).2)
      (fun i _ j _ hij z hz hz' => by
        have := mem_inter.mpr ⟨hz, hz'⟩
        rwa [h2 i j hij, mem_singleton] at this)
      (fun i _ => C.ok_of_mem (h1 i).1 (disjoint_empty_right _)) univ_nonempty
    rwa [card_univ, Fintype.card_fin] at this
  have a1 := key c E h1 h2
  have a2 := key c' E' h1' h2'
  have a3 : Disjoint (univ.biUnion E ∩ C.S) (univ.biUnion E' ∩ C.S) := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp (mem_inter.mp hz).1
    obtain ⟨j, -, hj⟩ := mem_biUnion.mp (mem_inter.mp hz').1
    exact disjoint_left.mp (hd i j) hi hj
  have a4 := card_le_card (union_subset (inter_subset_right : univ.biUnion E ∩ C.S ⊆ C.S)
    (inter_subset_right : univ.biUnion E' ∩ C.S ⊆ C.S))
  rw [card_union_of_disjoint a3, C.card_S] at a4
  omega

/-- **The construction avoids the expanded tree.** -/
theorem fam_free {m r : ℕ} {T : SimpleGraph (Fin m)} {A : Finset (Fin m)} (hl : 1 ≤ l)
    (hT : T.IsAcyclic) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hk : ∀ x ∈ A, 2 * l + 2 ≤ (nb T x).card) {W : Finset (Fin n)} (hW : W.card + 1 = A.card) :
    Free T r (C.fam r W) := by
  by_contra hF
  obtain ⟨φ, P, K⟩ := exists_copy (fun E hE => (mem_powersetCard.mp (mem_filter.mp hE).1).2) hp hF
  have hmem : ∀ x y, x ∈ A → T.Adj x y → Disjoint (He φ P x y) W → C.Ok (He φ P x y ∩ C.S) :=
    fun x y hx h hd => C.ok_of_mem (K.mem x y hx h) hd
  -- the petals at one vertex
  have hstar : ∀ x ∈ A, ∀ N ⊆ nb T x, ∀ y ∈ N, ∀ y' ∈ N, y ≠ y' → ∀ z ∈ He φ P x y,
      z ∈ He φ P x y' → z = φ x := by
    intro x hx N hN y hy y' hy' hne z hz hz'
    rcases K.meet hx (mem_nb.mp (hN hy)) hx (mem_nb.mp (hN hy'))
      (fun e => hne (congrArg Prod.snd e)) hz hz' with h | h
    exacts [h.2, absurd h.1 hne]
  have nostar : ∀ x ∈ A, ∀ N ⊆ nb T x, (∀ y ∈ N, Disjoint (He φ P x y) W) → N.card ≤ 2 * l + 1 :=
    fun x hx N hN hd => C.petals_le (D := He φ P x) (fun y _ => by simp [He]) (hstar x hx N hN)
      fun y hy => hmem x y hx (mem_nb.mp (hN hy)) (hd y hy)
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
          (K.dis _ _ _ _ a.1 a.2 a'.1 a'.2 hpq))
    have h3 : Disjoint ((univ.filter fun x => φ x ∈ W).image φ)
        (Pr.biUnion fun p => P p.1 p.2 ∩ W) := by
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨w, -, rfl⟩ := mem_image.mp hz
      obtain ⟨p, hp, hw⟩ := mem_biUnion.mp hz'
      have a := (mAE p).mp (mem_filter.mp hp).1
      exact K.off _ _ a.1 a.2 w (mem_inter.mp hw).1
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
  have cE₀ : A'.card * (2 * l + 2) ≤ E₀.card := by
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
  -- the forest bound on the core
  have cS : Ea.card ≤ 4 * l + 2 := by
    rcases Ea.eq_empty_or_nonempty with he | hne
    · rw [he, card_empty]; omega
    · have := K.forest_bound hT Ea C.S (fun p hp' => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hp'
        obtain ⟨h3, h4⟩ := (mAE _).mp (mem_filter.mp h1).1
        exact ⟨h3, h4, (hmem _ _ h3 h4 h2).two_le⟩) hne
      rw [C.card_S] at this; omega
  -- hence at most two vertices of `A` are off `W`
  have hu2 : A'.card ≤ 2 := by
    by_contra hcon; push Not at hcon
    obtain ⟨u, hu⟩ : ∃ u, A'.card = u + 3 := ⟨A'.card - 3, by omega⟩
    rw [hu] at cE₀ cEa hcount hA'A
    have : Bj.card + Pr.card ≤ u + 2 := by omega
    nlinarith [Nat.zero_le (u * l)]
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
  have havoid : ∀ x ∈ A', ∀ z ∈ (nb T x).erase y, Disjoint (He φ P x z) W := by
    intro x hx' z hz
    obtain ⟨h1, h2⟩ := mem_erase.mp hz
    by_contra hd
    rcases hmeet x z hx' (mem_nb.mp h2) hd with h | h
    · exact h1 (hBy z h)
    · rw [hPr0] at h; simp at h
  -- the points of the core used by the two stars
  let Q : Fin m → Finset (Fin n) := fun x => ((nb T x).erase y).biUnion (He φ P x) ∩ C.S
  have hQ : ∀ x ∈ A', T.Adj x y → 2 * l + 2 ≤ (Q x).card := by
    intro x hx' h
    have hxA := (mem_filter.mp hx').1
    have hc : 2 * l + 1 ≤ ((nb T x).erase y).card := by
      rw [card_erase_of_mem (mem_nb.mpr h)]; have := hk x hxA; omega
    have := C.petals_points (c := φ x) (N := (nb T x).erase y) (D := He φ P x)
      (fun z _ => by simp [He]) (hstar x hxA _ (erase_subset _ _))
      (fun z hz => hmem x z hxA (mem_nb.mp (mem_of_mem_erase hz)) (havoid x hx' z hz))
      (card_pos.mp (by omega))
    exact (Nat.add_le_add_right hc 1).trans this
  have hcyc := common_unique hT hp hx₁A hx hy₁ hy₂
  have hQd : Disjoint (Q x₁) (Q x₂) := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨y₁, h1, h1'⟩ := mem_biUnion.mp (mem_inter.mp hz).1
    obtain ⟨y₂, h2, h2'⟩ := mem_biUnion.mp (mem_inter.mp hz').1
    have a1 := mem_nb.mp (mem_of_mem_erase h1)
    have a2 := mem_nb.mp (mem_of_mem_erase h2)
    rcases K.meet hx₁A a1 hx₂A a2 (fun e => hx (congrArg Prod.fst e)) h1' h2' with h | h
    · exact hx h.1
    · exact ne_of_mem_erase h1 (hcyc y₁ a1 (h.1 ▸ a2))
  have hQc := card_le_card (union_subset (inter_subset_right : Q x₁ ⊆ C.S)
    (inter_subset_right : Q x₂ ⊆ C.S))
  rw [card_union_of_disjoint hQd, C.card_S] at hQc
  have := hQ x₁ hx₁ hy₁
  have := hQ x₂ hx₂ hy₂
  omega

/-! ### Sizes with `W` -/

lemma fam_eq (r : ℕ) (W : Finset (Fin n)) : C.fam r W = meet r W ∪ C.off r W := by
  ext X
  simp only [fam, off, meet, mem_union, mem_filter]
  by_cases h : Disjoint X W <;> simp [h]

lemma fam_card {r : ℕ} {W : Finset (Fin n)} (hWS : Disjoint W C.S) : (C.fam r W).card =
    n.choose r - (n - W.card).choose r + coreSize r (2 * l + 2) (n - W.card) := by
  rw [C.fam_eq, card_union_of_disjoint, meet_card, C.off_card_core hWS]
  rw [disjoint_left]; intro X h h'
  exact (mem_filter.mp h).2 (mem_filter.mp h').2.1

/-! ### The two descriptions agree -/

lemma Fits.mem_iff {C : Cfg n l} {u : Fin (4 * l + 3) ↪ Fin n} (hu : C.Fits u) {r : ℕ}
    {W X : Finset (Fin n)} : X ∈ C.fam r W ↔ X.card = r ∧
      (¬ Disjoint X W ∨ Allowed (2 * l + 2) (univ.filter fun i => u i ∈ X)) := by
  rw [fam, mem_filter, mem_powersetCard, hu.ok_inter]
  simp only [subset_univ, true_and]

end Cfg

/-- The families of the theorem for trees are the families of the configurations. -/
lemma treeFamily_iff {n r q l : ℕ} (hl : 1 ≤ l) {F : Family n} : TreeFamily r q (2 * l + 2) F ↔
    ∃ (C : Cfg n l) (W : Finset (Fin n)), W.card = q ∧ Disjoint W C.S ∧ F = C.fam r W := by
  have key : ∀ h, h = 4 * l + 3 → ((∃ (W : Finset (Fin n)) (u : Fin h ↪ Fin n),
      W.card = q ∧ Disjoint W (univ.image u) ∧ ∀ X : Finset (Fin n), X ∈ F ↔ X.card = r ∧
        (¬ Disjoint X W ∨ Allowed (2 * l + 2) (univ.filter fun i => u i ∈ X))) ↔
      ∃ (C : Cfg n l) (W : Finset (Fin n)), W.card = q ∧ Disjoint W C.S ∧ F = C.fam r W) := by
    rintro _ rfl
    constructor
    · rintro ⟨W, u, h1, h2, h3⟩
      obtain ⟨C, hu⟩ := Cfg.exists_of_embedding hl u
      exact ⟨C, W, h1, hu.im ▸ h2, by ext X; rw [h3, hu.mem_iff]⟩
    · rintro ⟨C, W, h1, h2, rfl⟩
      obtain ⟨u, hu⟩ := C.exists_fits
      exact ⟨W, u, h1, hu.im ▸ h2, fun X => hu.mem_iff⟩
  exact key _ (by omega)

/-- The families of the theorem for stars are the families of the configurations. -/
lemma starFamily_iff {n r l : ℕ} (hl : 1 ≤ l) {F : Family n} : StarFamily r (2 * l + 2) F ↔
    ∃ C : Cfg n l, F = C.fam r ∅ := by
  have h1 : StarFamily r (2 * l + 2) F ↔ TreeFamily r 0 (2 * l + 2) F := by
    constructor
    · rintro ⟨u, h⟩
      exact ⟨∅, u, rfl, disjoint_empty_left _, fun X => by simp [h]⟩
    · rintro ⟨W, u, h1, -, h⟩
      rw [card_eq_zero] at h1; subst h1
      exact ⟨u, fun X => by simpa using h X⟩
  rw [h1, treeFamily_iff hl]
  constructor
  · rintro ⟨C, W, h1, -, h⟩
    rw [card_eq_zero] at h1; subst h1
    exact ⟨C, h⟩
  · rintro ⟨C, h⟩
    exact ⟨C, ∅, rfl, disjoint_empty_left _, h⟩

end

end HouWangEvenLinearStars
