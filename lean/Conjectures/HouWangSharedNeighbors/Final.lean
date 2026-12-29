import Conjectures.HouWangSharedNeighbors.Cases

/-!
# From near equality to equality

Once there are no bad points and the rich pairs off `W` form a core graph, the exact bound off `W`
and the size of the omitted part give the constructions.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r L l b q : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}
  {W : Finset (Fin n)}

lemma meet_split (hr : ∀ E ∈ F, E.card = r) (hoB : offBad F L W = ∅) :
    F = offGood F L W ∪ (F ∩ meet r W) := by
  ext E; rw [mem_union, mem_inter]
  constructor
  · intro hE
    by_cases hd : Disjoint E W
    · left
      by_contra h
      have : E ∈ offBad F L W :=
        mem_filter.mpr ⟨hE, hd, fun h' => h (mem_filter.mpr ⟨hE, hd, h'⟩)⟩
      rw [hoB] at this; simp at this
    · exact Or.inr ⟨hE, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hr E hE⟩, hd⟩⟩
  · rintro (h | h)
    exacts [(mem_filter.mp h).1, h.1]

/-- Equality in both parts identifies the family. -/
lemma eq_famOf (hr : ∀ E ∈ F, E.card = r) (hoB : offBad F L W = ∅) {S : Finset (Fin n)}
    {H : SimpleGraph (Fin n)} {J : Family n} (h1 : offGood F L W = offFam r W S H)
    (h2 : F ∩ meet r W = meet r W \ omitted r W S J) : F = famOf r W S H J := by
  rw [famOf_eq, ← h1, ← h2]; exact meet_split hr hoB

lemma omitted_all {S : Finset (Fin n)} : omitted r W S (W.powersetCard 2) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro X hX
  obtain ⟨-, h1, h2, -⟩ := mem_filter.mp hX
  exact h2 (mem_powersetCard.mpr ⟨inter_subset_right, h1⟩)

/-- The second core graph as an image. -/
lemma second_img {H : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)} (hS : Disjoint S₁ S₂)
    (h1 : S₁.card = 2 * l + 1) (h2 : S₂.card = 2 * l + 1)
    (hE : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ((x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂))) :
    ∃ u : Fin (4 * l + 2) ↪ Fin n, univ.image u = S₁ ∪ S₂ ∧
      H = img u (coreGr (2 * l + 1) true (4 * l + 2)) := by
  let e₁ := (equivFinOfCardEq h1).symm
  let e₂ := (equivFinOfCardEq h2).symm
  let f : Fin (4 * l + 2) → Fin n := fun i =>
    if h : i.val < 2 * l + 1 then e₁ ⟨i.val, h⟩ else e₂ ⟨i.val - (2 * l + 1), by omega⟩
  have f1 : ∀ i : Fin (4 * l + 2), i ∈ lowPart l → f i ∈ S₁ := fun i hi => by
    have h := (mem_filter.mp hi).2
    simp only [f, h, ↓reduceDIte]; exact (e₁ _).2
  have f2 : ∀ i : Fin (4 * l + 2), i ∈ highPart l → f i ∈ S₂ := fun i hi => by
    have h := (mem_filter.mp hi).2
    simp only [f, h, ↓reduceDIte]; exact (e₂ _).2
  have lh : ∀ i : Fin (4 * l + 2), i ∈ lowPart l ∨ i ∈ highPart l := fun i => by
    by_cases h : i.val < 2 * l + 1
    exacts [Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩), Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)]
  have n12 : ∀ {z}, z ∈ S₁ → z ∉ S₂ := fun h => disjoint_left.mp hS h
  have hinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val < 2 * l + 1 <;> by_cases hj : j.val < 2 * l + 1
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (e₁.injective (Subtype.ext hij))
      exact Fin.ext this
    · exact absurd (f2 j (mem_filter.mpr ⟨mem_univ _, hj⟩))
        (n12 (hij ▸ f1 i (mem_filter.mpr ⟨mem_univ _, hi⟩)))
    · exact absurd (f2 i (mem_filter.mpr ⟨mem_univ _, hi⟩))
        (n12 (hij ▸ f1 j (mem_filter.mpr ⟨mem_univ _, hj⟩)))
    · simp only [f, hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (e₂.injective (Subtype.ext hij))
      simp only at this
      exact Fin.ext (by omega)
  have himg : univ.image (⟨f, hinj⟩ : Fin (4 * l + 2) ↪ Fin n) = S₁ ∪ S₂ := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hz
      exact (lh i).elim (fun h => mem_union_left _ (f1 i h)) fun h => mem_union_right _ (f2 i h)
    · rw [card_union_of_disjoint hS, h1, h2, card_image_of_injective _ (Function.Embedding.injective _), card_univ,
        Fintype.card_fin]; omega
  refine ⟨⟨f, hinj⟩, himg, ?_⟩
  have key : ∀ i j, H.Adj (f i) (f j) ↔ (coreGr (2 * l + 1) true (4 * l + 2)).Adj i j := by
    intro i j
    rw [hE, second_adj, hinj.ne_iff]
    refine and_congr_right fun _ => ?_
    have aux : ∀ i, (f i ∈ S₁ ↔ i ∈ lowPart l) ∧ (f i ∈ S₂ ↔ i ∈ highPart l) := fun i => by
      refine ⟨⟨fun h => (lh i).resolve_right fun h' => n12 h (f2 i h'), f1 i⟩,
        ⟨fun h => (lh i).resolve_left fun h' => n12 (f1 i h') h, f2 i⟩⟩
    rw [(aux i).1, (aux i).2, (aux j).1, (aux j).2]
  ext x y
  constructor
  · intro h
    have hx : x ∈ S₁ ∪ S₂ := by have := ((hE x y).mp h).2; rw [mem_union]; tauto
    have hy : y ∈ S₁ ∪ S₂ := by have := ((hE x y).mp h).2; rw [mem_union]; tauto
    rw [← himg] at hx hy
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hy
    exact ⟨i, j, (key i j).mp h, rfl, rfl⟩
  · rintro ⟨i, j, h, rfl, rfl⟩; exact (key i j).mpr h

/-- A graph with `2l(2l+1)` edges inside two parts of size `2l+1` is complete on each. -/
lemma complete_parts {H : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)}
    (h1 : S₁.card = 2 * l + 1) (h2 : S₂.card = 2 * l + 1)
    (hE : ∀ x y, H.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂))
    (he : 2 * l * (2 * l) + 2 * l ≤ (prs H).card) (x y : Fin n) :
    H.Adj x y ↔ x ≠ y ∧ ((x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)) := by
  refine ⟨fun h => ⟨h.ne, hE x y h⟩, fun ⟨hne, h⟩ => ?_⟩
  have hsub : prs H ⊆ S₁.powersetCard 2 ∪ S₂.powersetCard 2 := by
    intro P hP
    have hc := prs_card_two hP
    obtain ⟨a, b, hab, rfl⟩ := mem_prs.mp hP
    rw [mem_union, mem_powersetCard, mem_powersetCard]
    exact (hE a b hab).imp
      (fun h => ⟨insert_subset h.1 (singleton_subset_iff.mpr h.2), hc⟩)
      (fun h => ⟨insert_subset h.1 (singleton_subset_iff.mpr h.2), hc⟩)
  have hc : (S₁.powersetCard 2 ∪ S₂.powersetCard 2).card ≤ (prs H).card := by
    refine (card_union_le _ _).trans ?_
    rw [card_powersetCard, card_powersetCard, h1, h2]
    have h3 := Nat.add_one_mul_choose_eq (2 * l) 1
    rw [Nat.choose_one_right, show 1 + 1 = 2 from rfl] at h3
    have : (2 * l + 1) * (2 * l) = 2 * l * (2 * l) + 2 * l := by ring
    omega
  have heq := eq_of_subset_of_card_le hsub hc
  rw [← pair_mem_prs, heq, mem_union, mem_powersetCard, mem_powersetCard]
  exact h.imp (fun h => ⟨insert_subset h.1 (singleton_subset_iff.mpr h.2), card_pair hne⟩)
    (fun h => ⟨insert_subset h.1 (singleton_subset_iff.mpr h.2), card_pair hne⟩)

lemma parts_deg {H : SimpleGraph (Fin n)} {S₁ S₂ : Finset (Fin n)} (hS : Disjoint S₁ S₂)
    (h1 : S₁.card = 2 * l + 1) (h2 : S₂.card = 2 * l + 1)
    (hE : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ((x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂))) :
    (∀ x ∈ S₁, (nb H x).card = 2 * l ∧ nb H x ⊆ S₁) ∧
      ∀ x ∈ S₂, (nb H x).card = 2 * l ∧ nb H x ⊆ S₂ := by
  have hn : ∀ x ∈ S₁, x ∉ S₂ := fun x h h' => disjoint_left.mp hS h h'
  constructor
  · intro x hx
    have : nb H x = S₁.erase x := by
      ext y; rw [mem_nb, hE, mem_erase]; have := hn x hx; tauto
    rw [this, card_erase_of_mem hx, h1]; exact ⟨rfl, erase_subset _ _⟩
  · intro x hx
    have : nb H x = S₂.erase x := by
      ext y; rw [mem_nb, hE, mem_erase]; have := fun h => hn x h hx; tauto
    rw [this, card_erase_of_mem hx, h2]; exact ⟨rfl, erase_subset _ _⟩

/-- `q` disjoint blocks of sets meeting `W`. -/
lemma meet_ge (n q s : ℕ) : q * n.choose (s + 1) + (n - q).choose (s + 2) ≤
    n.choose (s + 2) + q * q * n ^ s := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := choose_shift n (q + 1) s
    have h2 : (n - q).choose (s + 2) = (n - (q + 1)).choose (s + 2) + (n - (q + 1)).choose (s + 1) ∨
        n - q = 0 := by
      rcases Nat.eq_zero_or_pos (n - q) with h | h
      · exact Or.inr h
      · left; rw [show n - q = n - (q + 1) + 1 by omega, Nat.choose_succ_succ' _ (s + 1), add_comm]
    have h3 : (q + 1) * (q + 1) * n ^ s = q * q * n ^ s + (q + 1) * n ^ s + q * n ^ s := by ring
    rw [add_mul, one_mul, h3]
    rcases h2 with h2 | h2
    · omega
    · have h4 : n - (q + 1) = 0 := by omega
      rw [h4] at h1 ⊢
      simp only [Nat.choose_zero_succ] at h1 ⊢
      omega

namespace Sit

variable (C : Sit T A r l q b L F W)
include C

/-- **End of the first case.** -/
lemma end_one (hz : bad F L W = ∅) {H : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (R : Reg H S l) (hWS : Disjoint W S)
    (hle : (offGood F L W).card ≤ (offFam r W S H).card ∧
      ((offGood F L W).card = (offFam r W S H).card → offGood F L W = offFam r W S H))
    (hopt : tsum r (n - q - (4 * l + 1)) H S ≤ fCore r l false (n - q - (4 * l + 1)) ∧
      (tsum r (n - q - (4 * l + 1)) H S = fCore r l false (n - q - (4 * l + 1)) →
        ∃ u : Fin (4 * l + 1) ↪ Fin n, univ.image u = S ∧
          H = img u (coreGr (2 * l + 1) false (4 * l + 1))))
    (hv : (meet r W).card + fCore r l false (n - q - (4 * l + 1)) ≤ F.card) :
    Construction r q (2 * l + 1) b false F := by
  have hoB := C.offBad_empty hz
  have hsp := count_split (L := L) (W := W) C.free.1
  rw [hoB, card_empty, add_zero] at hsp
  have hoc := offFam_card (r := r) (H := H) hWS
  rw [C.cardW, R.card] at hoc
  rw [hoc] at hle
  have hms : miss r F W = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨u, hu, hH⟩ := hopt.2 (by omega)
  have h1 := hle.2 (by omega)
  have h2 : F ∩ meet r W = meet r W \ omitted r W S (W.powersetCard 2) := by
    rw [omitted_all, sdiff_empty]
    exact inter_eq_right.mpr (sdiff_eq_empty_iff_subset.mp hms)
  refine (construction_iff (h := 4 * l + 1) (by simp; omega)).mpr
    ⟨W, u, W.powersetCard 2, C.cardW, hu ▸ hWS, subset_rfl, by simp, fun _ => rfl, ?_⟩
  rw [hu, ← hH]; exact eq_famOf C.free.1 hoB h1 h2

/-- **End of the second case.** -/
lemma end_two (hb : ∀ w ∈ W, (inner F L W w).card < b) (hz : bad F L W = ∅)
    (hJ : (richIn F L W).card = q * (b - 1) / 2) {H : SimpleGraph (Fin n)}
    (hH : ∀ x y, H.Adj x y → (richG (offGood F L W) L).Adj x y) {S₁ S₂ : Finset (Fin n)}
    (hS : Disjoint S₁ S₂) (h1 : S₁.card = 2 * l + 1) (h2 : S₂.card = 2 * l + 1)
    (hE : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ((x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)))
    (hd₁ : ∀ x ∈ S₁, (nb H x).card = 2 * l ∧ nb H x ⊆ S₁)
    (hd₂ : ∀ x ∈ S₂, (nb H x).card = 2 * l ∧ nb H x ⊆ S₂) (hWS : Disjoint W (S₁ ∪ S₂))
    (hle : (offGood F L W).card ≤ (offFam r W (S₁ ∪ S₂) H).card ∧
      ((offGood F L W).card = (offFam r W (S₁ ∪ S₂) H).card →
        offGood F L W = offFam r W (S₁ ∪ S₂) H))
    (hv : (meet r W).card + fCore r l true (n - q - (4 * l + 2)) ≤ F.card +
      (q.choose 2 - q * (b - 1) / 2) * (n - q - (4 * l + 2)).choose (r - 2)) :
    Construction r q (2 * l + 1) b true F := by
  have hoB := C.offBad_empty hz
  have hSc : (S₁ ∪ S₂).card = 4 * l + 2 := by rw [card_union_of_disjoint hS, h1, h2]; omega
  obtain ⟨u, hu, hHu⟩ := second_img hS h1 h2 hE
  have hoc := offFam_card (r := r) (H := H) hWS
  rw [C.cardW, hSc, ← hu, hHu, tsum_img] at hoc
  rw [← hHu, hu] at hoc
  change _ = fCore r l true _ at hoc
  have hJs : richIn F L W ⊆ W.powersetCard 2 := filter_subset _ _
  have hom := omitted_card (r := r) (by have := C.hr; omega) hWS hJs
  rw [C.cardW, hSc, hJ] at hom
  have hsub : F ∩ meet r W ⊆ meet r W \ omitted r W (S₁ ∪ S₂) (richIn F L W) := by
    intro E hEF
    obtain ⟨hEF, hEm⟩ := mem_inter.mp hEF
    refine mem_sdiff.mpr ⟨hEm, fun ho => ?_⟩
    obtain ⟨-, a, b', c⟩ := mem_filter.mp ho
    exact C.touch hb hz hJ hH hS (card_pos.mp (by omega)) (card_pos.mp (by omega)) hd₁ hd₂ hEF a b' c
  have hF := card_le_card (meet_split C.free.1 hoB).le
  have hF' := hF.trans (card_union_le _ _)
  have hsc := card_le_card hsub
  have hos : omitted r W (S₁ ∪ S₂) (richIn F L W) ⊆ meet r W := omitted_subset
  have hosc := card_le_card hos
  rw [card_sdiff_of_subset hos] at hsc
  have e1 := hle.2 (by omega)
  have e2 := eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset hos]; omega)
  refine (construction_iff (h := 4 * l + 2) (by simp; omega)).mpr
    ⟨W, u, richIn F L W, C.cardW, hu ▸ hWS, hJs, fun _ => ⟨hJ, fun x hx => ?_⟩, by simp, ?_⟩
  · have h3 := hb x hx
    rw [← C.inner_card hx] at h3
    exact Nat.le_sub_one_of_lt h3
  · rw [hu, ← hHu]; exact eq_famOf C.free.1 hoB e1 e2

end Sit

end

end HouWangSharedNeighbors
