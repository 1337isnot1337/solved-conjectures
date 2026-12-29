import Conjectures.HouWangSharedNeighbors.Cases
import Conjectures.HouWangSharedNeighbors.InnerGraph

/-!
# The constructions

Both constructions are free of the expanded tree. We give their sizes and show that they exist.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r l b q : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}

/-- The number of vertices of the core graph. -/
abbrev coreCard (l : ℕ) (second : Bool) : ℕ := if second then 4 * l + 2 else 4 * l + 1

lemma coreCard_eq (l : ℕ) (second : Bool) :
    coreCard l second = if second then 2 * (2 * l + 1) else 2 * (2 * l + 1) - 1 := by
  cases second <;> simp [coreCard] <;> omega

/-- The core graphs have the shape needed for freeness. -/
lemma core_shape (hl : 1 ≤ l) (second : Bool) (u : Fin (coreCard l second) ↪ Fin n) :
    Shape (img u (coreGr (2 * l + 1) second _)) (univ.image u) l := by
  have hS : ∀ x y, (img u (coreGr (2 * l + 1) second (coreCard l second))).Adj x y →
      x ∈ univ.image u := by
    rintro x y ⟨i, j, -, rfl, -⟩; exact mem_image_of_mem _ (mem_univ _)
  have hc : (univ.image u).card = coreCard l second := by
    rw [card_image_of_injective _ u.injective, card_univ, Fintype.card_fin]
  cases second
  · exact shape_of_card (fun v => nb_img_card v fun i => ((first_reg hl).deg i (mem_univ _)).le) hS hc
  · have hu : univ.image u = (lowPart l).image u ∪ (highPart l).image u := by
      rw [← image_union]; congr 1; ext i
      simp only [lowPart, highPart, mem_union, mem_filter, mem_univ, true_and, true_iff]
      exact em _
    have hd : Disjoint ((lowPart l).image u) ((highPart l).image u) := by
      rw [disjoint_image u.injective, disjoint_left]
      exact fun i h h' => (mem_filter.mp h').2 (mem_filter.mp h).2
    rw [hu]
    refine shape_of_parts hd (by rw [card_image_of_injective _ u.injective, parts_card.1])
      (by rw [card_image_of_injective _ u.injective, parts_card.2]) ?_
    rintro x y ⟨i, j, h, rfl, rfl⟩
    exact (second_adj.mp h).2.imp (fun h => ⟨mem_image_of_mem _ h.1, mem_image_of_mem _ h.2⟩)
      fun h => ⟨mem_image_of_mem _ h.1, mem_image_of_mem _ h.2⟩

/-- Both constructions are free of the expanded tree. -/
theorem construction_free (hl : 1 ≤ l) (hT : T.IsAcyclic)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) (hk : ∀ x ∈ A, 2 * l + 1 ≤ (nb T x).card)
    (hb : ∀ y x₁ x₂, x₁ ∈ A → x₂ ∈ A → x₁ ≠ x₂ → T.Adj x₁ y → T.Adj x₂ y →
      (nb T x₁).card = 2 * l + 1 → (nb T x₂).card = 2 * l + 1 → b + 2 ≤ (nb T y).card)
    (hA : A.card = q + 1) {second : Bool} (hs : second = true → 1 ≤ b)
    (hF : Construction r q (2 * l + 1) b second F) : Free T r F := by
  obtain ⟨W, u, J, hW, hWS, -, hJ, -, rfl⟩ := (construction_iff (coreCard_eq l second)).mp hF
  refine famOf_free hl hT hp hk hb (by omega) hWS (core_shape hl second u) ?_
  cases second
  · left; rw [card_image_of_injective _ u.injective, card_univ, Fintype.card_fin]; rfl
  · right; intro w hw
    have := (hJ rfl).2 w hw
    have := hs rfl
    omega

/-- The sizes of the constructions. -/
theorem construction_card (hr : 2 ≤ r) {second : Bool}
    (hF : Construction r q (2 * l + 1) b second F) :
    F.card + (if second then (q.choose 2 - q * (b - 1) / 2) *
      (n - q - (4 * l + 2)).choose (r - 2) else 0) =
      n.choose r - (n - q).choose r + fCore r l second (n - q - coreCard l second) := by
  obtain ⟨W, u, J, hW, hWS, hJs, hJ, hJ', rfl⟩ := (construction_iff (coreCard_eq l second)).mp hF
  have hc : (univ.image u).card = coreCard l second := by
    rw [card_image_of_injective _ u.injective, card_univ, Fintype.card_fin]
  have h1 := famOf_card (H := img u (coreGr (2 * l + 1) second _)) hr hWS hJs
  have h2 := omitted_le hr hWS hJs
  rw [tsum_img, hW, hc] at h1
  rw [hW, hc] at h2
  change _ = _ + fCore r l second _ - _ at h1
  cases second
  · rw [hJ' rfl, card_powersetCard, hW, Nat.sub_self, zero_mul, Nat.sub_zero] at h1
    simpa [hJ' rfl] using h1
  · rw [(hJ rfl).1] at h1 h2
    simp only [coreCard, ite_true] at h1 h2 ⊢
    omega

/-- The constructions exist. -/
theorem exists_construction (hn : q + (4 * l + 2) ≤ n) (hb : b + 1 ≤ q) (second : Bool) :
    ∃ F : Family n, Construction r q (2 * l + 1) b second F := by
  have hcc : coreCard l second ≤ 4 * l + 2 := by cases second <;> simp [coreCard]
  obtain ⟨W, -, hW⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := q)
    (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := univ \ W) (n := coreCard l second)
    (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW]; omega)
  let e := (equivFinOfCardEq hSc).symm
  let u : Fin (coreCard l second) ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hu : Disjoint W (univ.image u) := by
    rw [disjoint_right]; intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact (mem_sdiff.mp (hS (e i).2)).2
  obtain ⟨J, h1, h2, h3⟩ := exists_inner W (e := b - 1) (by omega)
  rw [hW] at h2
  cases second
  · exact ⟨_, (construction_iff (coreCard_eq l false)).mpr
      ⟨W, u, W.powersetCard 2, hW, hu, subset_rfl, by simp, fun _ => rfl, rfl⟩⟩
  · exact ⟨_, (construction_iff (coreCard_eq l true)).mpr
      ⟨W, u, J, hW, hu, h1, fun _ => ⟨h2, h3⟩, by simp, rfl⟩⟩

end

end HouWangSharedNeighbors
