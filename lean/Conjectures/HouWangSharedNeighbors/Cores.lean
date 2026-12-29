import Conjectures.HouWangSharedNeighbors.Sizes
import Conjectures.HouWangSharedNeighbors.Uniqueness
import Conjectures.HouWangSharedNeighbors.Arith
import Mathlib.Data.Nat.Choose.Basic

/-!
# The two core graphs

Their degrees, triangles and shapes, the form `famOf` of the constructions, and the comparison of
the counts for large orders.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

/-- The core graph as a graph on `0, …, h-1`. -/
def coreGr (k : ℕ) (second : Bool) (h : ℕ) : SimpleGraph (Fin h) where
  Adj i j := Core k second i.val j.val
  symm := ⟨fun _ _ hij => by
    unfold Core at hij ⊢
    refine ⟨hij.1.symm, ?_⟩
    have h2 := hij.2
    split_ifs at h2 ⊢ with hs
    · exact h2.symm
    · rcases h2 with h | h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The image of a graph under an embedding. -/
def img {h n : ℕ} (u : Fin h ↪ Fin n) (G : SimpleGraph (Fin h)) : SimpleGraph (Fin n) where
  Adj a b := ∃ i j, G.Adj i j ∧ u i = a ∧ u j = b
  symm := ⟨fun _ _ ⟨i, j, h, h1, h2⟩ => ⟨j, i, h.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨_, _, h, h1, h2⟩ => h.ne (u.injective (h1.trans h2.symm))⟩

section image

variable {h n : ℕ} {u : Fin h ↪ Fin n} {G : SimpleGraph (Fin h)}

lemma img_adj {i j : Fin h} : (img u G).Adj (u i) (u j) ↔ G.Adj i j := by
  constructor
  · rintro ⟨i', j', h, h1, h2⟩
    rwa [← u.injective h1, ← u.injective h2]
  · intro h; exact ⟨i, j, h, rfl, rfl⟩

lemma tr_img {I : Finset (Fin h)} : Tr (img u G) (I.image u) ↔ Tr G I := by
  simp only [Tr, image_nonempty, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    exists_exists_and_eq_and, img_adj]

lemma tr_img_inter {X : Finset (Fin n)} : Tr (img u G) (X ∩ univ.image u) ↔
    (∃ i, u i ∈ X) ∧ ∀ i, u i ∈ X → ∃ j, u j ∈ X ∧ G.Adj i j := by
  have : X ∩ univ.image u = (univ.filter fun i => u i ∈ X).image u := by
    ext z; simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨h, i, rfl⟩; exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨h, i, rfl⟩
  rw [this, tr_img]
  simp [Tr, Finset.Nonempty]

lemma tsum_img {r x : ℕ} : tsum r x (img u G) (univ.image u) = tsum r x G univ := by
  have : traces r (img u G) (univ.image u) = (traces r G univ).image (image u) := by
    ext I
    simp only [traces, mem_filter, mem_powerset, mem_image, subset_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨I', -, rfl⟩ := subset_image_iff.mp h1
      rw [card_image_of_injective _ u.injective] at h3
      exact ⟨I', ⟨tr_img.mp h2, h3⟩, rfl⟩
    · rintro ⟨I', ⟨h2, h3⟩, rfl⟩
      exact ⟨image_subset_image (subset_univ _), tr_img.mpr h2,
        by rwa [card_image_of_injective _ u.injective]⟩
  rw [tsum, tsum, this, sum_image fun I _ I' _ h => image_injective u.injective h]
  exact sum_congr rfl fun I _ => by rw [card_image_of_injective _ u.injective]

lemma nb_img_card (v : Fin n) {d : ℕ} (hd : ∀ i, (nb G i).card ≤ d) :
    (nb (img u G) v).card ≤ d := by
  by_cases hv : ∃ i, u i = v
  · obtain ⟨i, rfl⟩ := hv
    have : nb (img u G) (u i) ⊆ (nb G i).image u := by
      intro z hz
      obtain ⟨i', j, h, h1, rfl⟩ := mem_nb.mp hz
      rw [u.injective h1] at h
      exact mem_image_of_mem _ (mem_nb.mpr h)
    exact ((card_le_card this).trans card_image_le).trans (hd i)
  · have : nb (img u G) v = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro z hz
      obtain ⟨i, -, -, h1, -⟩ := mem_nb.mp hz
      exact hv ⟨i, h1⟩
    rw [this]; simp

end image

/-- **The constructions in common form.** -/
lemma construction_iff {n r q k b h : ℕ} {second : Bool} {F : Family n}
    (hh : h = if second then 2 * k else 2 * k - 1) :
    Construction r q k b second F ↔ ∃ (W : Finset (Fin n)) (u : Fin h ↪ Fin n) (J : Family n),
      W.card = q ∧ Disjoint W (univ.image u) ∧ J ⊆ W.powersetCard 2 ∧
      (second = true → J.card = q * (b - 1) / 2 ∧ ∀ x ∈ W, (J.filter fun P => x ∈ P).card ≤ b - 1) ∧
      (second = false → J = W.powersetCard 2) ∧
      F = famOf r W (univ.image u) (img u (coreGr k second h)) J := by
  subst hh
  have key : ∀ (W : Finset (Fin n)) (u : Fin (if second then 2 * k else 2 * k - 1) ↪ Fin n)
      (J : Family n), (∀ X : Finset (Fin n), X ∈ F ↔ X.card = r ∧
        if Disjoint X W then
          (∃ i, u i ∈ X) ∧ ∀ i, u i ∈ X → ∃ j, u j ∈ X ∧ Core k second i.val j.val
        else ¬ (second = true ∧ (X ∩ W).card = 2 ∧ X ∩ W ∉ J ∧ Disjoint X (univ.image u))) ↔
      F = famOf r W (univ.image u) (img u (coreGr k second _))
        (if second = true then J else W.powersetCard 2) := by
    intro W u J
    rw [Finset.ext_iff]
    refine forall_congr' fun X => ?_
    rw [famOf, mem_filter, mem_powersetCard]
    simp only [subset_univ, true_and]
    refine iff_congr Iff.rfl (and_congr_right fun _ => ?_)
    by_cases hd : Disjoint X W
    · simp only [hd, ite_true]; exact (tr_img_inter (u := u) (G := coreGr k second _) (X := X)).symm
    · simp only [hd, ite_false]
      refine not_congr ?_
      cases second
      · simp only [Bool.false_eq_true, false_and, ite_false, false_iff]
        rintro ⟨h1, h2, -⟩
        exact h2 (mem_powersetCard.mpr ⟨inter_subset_right, h1⟩)
      · simp only [true_and, ite_true]
  constructor
  · rintro ⟨W, u, J, h1, h2, h3, h4⟩
    refine ⟨W, u, if second = true then J else W.powersetCard 2, h1, h2, ?_, ?_, ?_, (key W u J).mp h4⟩
    · cases second
      · simp
      · simp only [ite_true]; exact fun P hP => mem_powersetCard.mpr ((h3 rfl).1 P hP)
    · rintro rfl; simp only [ite_true]; exact (h3 rfl).2
    · rintro rfl; simp
  · rintro ⟨W, u, J, h1, h2, h3, h4, h5, h6⟩
    refine ⟨W, u, J, h1, h2, fun h => ⟨fun P hP => mem_powersetCard.mp (h3 hP), h4 h⟩,
      (key W u J).mpr ?_⟩
    rw [h6]; congr 1
    cases second
    · simpa using h5 rfl
    · simp

section shapes

variable {n l : ℕ} {H : SimpleGraph (Fin n)}

lemma matched_le {V : Type*} [DecidableEq V] {j : ℕ} {f g : Fin j → V}
    (hne : ∀ i, f i ≠ g i) (hd : ∀ i i', i ≠ i' → Disjoint ({f i, g i} : Finset V) {f i', g i'})
    (I : Finset (Fin j)) (S : Finset V) (hI : ∀ i ∈ I, f i ∈ S ∧ g i ∈ S) :
    2 * I.card ≤ S.card := by
  have h1 : (I.biUnion fun i => ({f i, g i} : Finset V)).card = 2 * I.card := by
    rw [card_biUnion fun i _ i' _ h => hd i i' h, sum_congr rfl fun i _ => card_pair (hne i),
      sum_const, smul_eq_mul, mul_comm]
  rw [← h1]
  exact card_le_card (biUnion_subset.mpr fun i hi =>
    insert_subset (hI i hi).1 (singleton_subset_iff.mpr (hI i hi).2))

lemma shape_of_card {S : Finset (Fin n)} (hd : ∀ v, (nb H v).card ≤ 2 * l)
    (hS : ∀ x y, H.Adj x y → x ∈ S) (hc : S.card = 4 * l + 1) : Shape H S l := by
  refine ⟨hd, ?_, Or.inl hc⟩
  rintro ⟨f, g, h1, h2⟩
  have := matched_le (fun i => (h1 i).ne) h2 univ S fun i _ => ⟨hS _ _ (h1 i), hS _ _ (h1 i).symm⟩
  rw [card_univ, Fintype.card_fin] at this; omega

lemma shape_of_parts {S₁ S₂ : Finset (Fin n)} (hdis : Disjoint S₁ S₂) (h1 : S₁.card = 2 * l + 1)
    (h2 : S₂.card = 2 * l + 1)
    (hE : ∀ x y, H.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)) : Shape H (S₁ ∪ S₂) l := by
  refine ⟨fun v => ?_, ?_, Or.inr ⟨S₁, S₂, hdis, rfl, h1, h2, hE⟩⟩
  · have aux : ∀ S' : Finset (Fin n), S'.card = 2 * l + 1 → v ∈ S' →
        (∀ y, H.Adj v y → y ∈ S') → (nb H v).card ≤ 2 * l := by
      intro S' hc hv hy
      have : nb H v ⊆ S'.erase v := fun y hy' =>
        mem_erase.mpr ⟨(mem_nb.mp hy').ne', hy y (mem_nb.mp hy')⟩
      have := card_le_card this
      rw [card_erase_of_mem hv] at this; omega
    by_cases hv1 : v ∈ S₁
    · exact aux S₁ h1 hv1 fun y hy => ((hE v y hy).resolve_right fun h =>
        disjoint_left.mp hdis hv1 h.1).2
    by_cases hv2 : v ∈ S₂
    · exact aux S₂ h2 hv2 fun y hy => ((hE v y hy).resolve_left fun h => hv1 h.1).2
    · have : nb H v = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        (hE v y (mem_nb.mp hy)).elim (fun h => hv1 h.1) fun h => hv2 h.1
      rw [this]; simp
  · rintro ⟨f, g, h3, h4⟩
    have a1 := matched_le (fun i => (h3 i).ne) h4 (univ.filter fun i => f i ∈ S₁) S₁ fun i hi => by
      have hi := (mem_filter.mp hi).2
      exact ⟨hi, ((hE _ _ (h3 i)).resolve_right fun h => disjoint_left.mp hdis hi h.1).2⟩
    have a2 := matched_le (fun i => (h3 i).ne) h4 (univ.filter fun i => ¬ f i ∈ S₁) S₂ fun i hi =>
      (hE _ _ (h3 i)).resolve_left fun h => (mem_filter.mp hi).2 h.1
    have a3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * l + 1))))
      (fun i => f i ∈ S₁)
    rw [card_univ, Fintype.card_fin] at a3
    omega

end shapes

section first

variable {l : ℕ}

lemma card_fin_filter (h : ℕ) (p : ℕ → Prop) :
    (univ.filter fun j : Fin h => p j.val).card = ((range h).filter p).card := by
  rw [← card_image_of_injective _ Fin.val_injective]
  congr 1; ext x
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
  exact ⟨fun ⟨a, h1, h2⟩ => h2 ▸ ⟨a.2, h1⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩

lemma first_reg (hl : 1 ≤ l) : Reg (coreGr (2 * l + 1) false (4 * l + 1)) univ l := by
  refine ⟨by simp, fun v _ => ?_, fun _ _ _ => mem_univ _⟩
  have h1 : (nb (coreGr (2 * l + 1) false (4 * l + 1)) v).card =
      ((range (4 * l + 1)).filter (Core (2 * l + 1) false v.val)).card :=
    card_fin_filter _ (Core (2 * l + 1) false v.val)
  rw [h1]
  obtain ⟨i, hi⟩ := v
  change ((range (4 * l + 1)).filter (Core (2 * l + 1) false i)).card = 2 * l
  have cases5 : i < l ∨ (l ≤ i ∧ i < 2 * l) ∨ (2 * l ≤ i ∧ i < 3 * l) ∨ (3 * l ≤ i ∧ i < 4 * l) ∨
    i = 4 * l := by omega
  rcases cases5 with h | h | h | h | h
  · have : (range (4 * l + 1)).filter (Core (2 * l + 1) false i) =
        (Ico (2 * l) (4 * l + 1)).erase (2 * l + i) := by
      ext j; simp only [mem_filter, mem_range, mem_erase, mem_Ico, core_false_iff]; omega
    rw [this, card_erase_of_mem (mem_Ico.mpr (by omega)), Nat.card_Ico]; omega
  · have : (range (4 * l + 1)).filter (Core (2 * l + 1) false i) = Ico (2 * l) (4 * l) := by
      ext j; simp only [mem_filter, mem_range, mem_Ico, core_false_iff]; omega
    rw [this, Nat.card_Ico]; omega
  · have : (range (4 * l + 1)).filter (Core (2 * l + 1) false i) =
        insert (4 * l) ((range (2 * l)).erase (i - 2 * l)) := by
      ext j; simp only [mem_filter, mem_range, mem_erase, mem_insert, core_false_iff]; omega
    rw [this, card_insert_of_notMem (by simp; omega), card_erase_of_mem (mem_range.mpr (by omega)),
      card_range]; omega
  · have : (range (4 * l + 1)).filter (Core (2 * l + 1) false i) = range (2 * l) := by
      ext j; simp only [mem_filter, mem_range, core_false_iff]; omega
    rw [this, card_range]
  · have : (range (4 * l + 1)).filter (Core (2 * l + 1) false i) =
        range l ∪ Ico (2 * l) (3 * l) := by
      ext j; simp only [mem_filter, mem_range, mem_union, mem_Ico, core_false_iff]; omega
    rw [this, card_union_of_disjoint (by rw [disjoint_left]; intro x; simp; omega), card_range,
      Nat.card_Ico]; omega

lemma core_triple {a b c : ℕ} (h1 : Core (2 * l + 1) false a b) (h2 : Core (2 * l + 1) false a c)
    (h3 : Core (2 * l + 1) false b c) :
    (a < l ∧ 2 * l ≤ b ∧ b < 3 * l ∧ b ≠ 2 * l + a ∧ c = 4 * l) ∨
    (b < l ∧ 2 * l ≤ a ∧ a < 3 * l ∧ a ≠ 2 * l + b ∧ c = 4 * l) ∨
    (a < l ∧ 2 * l ≤ c ∧ c < 3 * l ∧ c ≠ 2 * l + a ∧ b = 4 * l) ∨
    (c < l ∧ 2 * l ≤ a ∧ a < 3 * l ∧ a ≠ 2 * l + c ∧ b = 4 * l) ∨
    (b < l ∧ 2 * l ≤ c ∧ c < 3 * l ∧ c ≠ 2 * l + b ∧ a = 4 * l) ∨
    (c < l ∧ 2 * l ≤ b ∧ b < 3 * l ∧ b ≠ 2 * l + c ∧ a = 4 * l) := by
  have side : ∀ {i j}, Core (2 * l + 1) false i j → i ≤ 4 * l ∧ j ≤ 4 * l ∧ i ≠ j ∧
      (i = 4 * l → j < l ∨ (2 * l ≤ j ∧ j < 3 * l)) ∧
      (j = 4 * l → i < l ∨ (2 * l ≤ i ∧ i < 3 * l)) ∧
      (i < 4 * l → j < 4 * l → (i < 2 * l ∧ 2 * l ≤ j ∨ 2 * l ≤ i ∧ j < 2 * l) ∧
        (i < l → j ≠ 2 * l + i) ∧ (j < l → i ≠ 2 * l + j)) := by
    intro i j h
    rw [core_false_iff] at h
    obtain ⟨h0, h | h | h | h⟩ := h <;> refine ⟨?_, ?_, h0, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := side h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := side h2
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := side h3
  clear side h1 h2 h3
  by_cases ha : a = 4 * l
  · have := c6 (by omega) (by omega); have := a4 ha; have := b4 ha
    clear a4 a5 a6 b4 b5 b6 c4 c5 c6
    rcases Nat.lt_or_ge b l with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  by_cases hb : b = 4 * l
  · have := b6 (by omega) (by omega); have := a5 hb; have := c4 hb
    clear a4 a5 a6 b4 b5 b6 c4 c5 c6
    rcases Nat.lt_or_ge a l with h | h
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  by_cases hc : c = 4 * l
  · have := a6 (by omega) (by omega); have := b5 hc; have := c5 hc
    clear a4 a5 a6 b4 b5 b6 c4 c5 c6
    rcases Nat.lt_or_ge a l with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · have := (a6 (by omega) (by omega)).1; have := (b6 (by omega) (by omega)).1
    have := (c6 (by omega) (by omega)).1
    clear a4 a5 a6 b4 b5 b6 c4 c5 c6
    exfalso; omega

lemma first_tri : (tri (coreGr (2 * l + 1) false (4 * l + 1))).card ≤ l * (l - 1) := by
  have hsub : tri (coreGr (2 * l + 1) false (4 * l + 1)) ⊆ (range l).offDiag.image fun p =>
      univ.filter fun v : Fin (4 * l + 1) => v.val = p.1 ∨ v.val = 2 * l + p.2 ∨ v.val = 4 * l := by
    intro P hP
    obtain ⟨hc, had⟩ := mem_tri.mp hP
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hc
    have h1 : Core (2 * l + 1) false a.val b.val := had a (by simp) b (by simp) hab
    have h2 : Core (2 * l + 1) false a.val c.val := had a (by simp) c (by simp) hac
    have h3 : Core (2 * l + 1) false b.val c.val := had b (by simp) c (by simp) hbc
    have aux : ∀ x y z : Fin (4 * l + 1), ({a, b, c} : Finset (Fin (4 * l + 1))) = {x, y, z} →
        (x.val < l ∧ 2 * l ≤ y.val ∧ y.val < 3 * l ∧ y.val ≠ 2 * l + x.val ∧ z.val = 4 * l) →
        ({a, b, c} : Finset (Fin (4 * l + 1))) ∈ (range l).offDiag.image fun p =>
          univ.filter fun v : Fin (4 * l + 1) =>
            v.val = p.1 ∨ v.val = 2 * l + p.2 ∨ v.val = 4 * l := by
      intro x y z he h
      rw [he]
      refine mem_image.mpr ⟨(x.val, y.val - 2 * l), ?_, ?_⟩
      · rw [mem_offDiag, mem_range, mem_range]; dsimp only; omega
      · ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
        omega
    have key := core_triple h1 h2 h3
    rcases key with h | h | h | h | h | h
    · exact aux a b c rfl h
    · exact aux b a c (by ext; simp; tauto) h
    · exact aux a c b (by ext; simp; tauto) h
    · exact aux c a b (by ext; simp; tauto) h
    · exact aux b c a (by ext; simp; tauto) h
    · exact aux c b a (by ext; simp; tauto) h
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [offDiag_card, card_range, Nat.mul_sub_one]

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {S : Finset V}

lemma Reg.prs_card (R : Reg H S l) : (prs H).card = 2 * l * (2 * l) + l := by
  have h1 := handshake H
  have h2 : ∑ v, (nb H v).card = ∑ v ∈ S, (nb H v).card := by
    refine (sum_subset (subset_univ S) fun v _ hv => ?_).symm
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun y hy => hv (R.sup _ _ (mem_nb.mp hy))
  rw [h2, sum_congr rfl R.deg, sum_const, smul_eq_mul, R.card] at h1
  nlinarith

lemma Reg.tr3_card (R : Reg H S l) :
    (tr3 H).card + 2 * (tri H).card = (4 * l + 1) * (2 * l).choose 2 := by
  rw [← sum_choose_deg, ← R.card, ← smul_eq_mul, ← sum_const, ← sum_subset (subset_univ S)]
  · exact sum_congr rfl fun v hv => by rw [R.deg v hv]
  · intro v _ hv
    have : nb H v = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hv (R.sup _ _ (mem_nb.mp hy))
    rw [this]; rfl

end first

section second

variable {l : ℕ}

/-- The two parts of the second core graph. -/
def lowPart (l : ℕ) : Finset (Fin (4 * l + 2)) := univ.filter fun i => i.val < 2 * l + 1

/-- See `lowPart`. -/
def highPart (l : ℕ) : Finset (Fin (4 * l + 2)) := univ.filter fun i => ¬ i.val < 2 * l + 1

lemma parts_card : (lowPart l).card = 2 * l + 1 ∧ (highPart l).card = 2 * l + 1 := by
  have h1 : (lowPart l).card = 2 * l + 1 := by
    have : lowPart l = univ.image (Fin.castLE (by omega) : Fin (2 * l + 1) → Fin (4 * l + 2)) := by
      ext i; simp only [lowPart, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, h⟩ => h ▸ j.2⟩
    rw [this, card_image_of_injective _ (Fin.castLE_injective _), card_univ, Fintype.card_fin]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (4 * l + 2))))
    (fun i => i.val < 2 * l + 1)
  rw [card_univ, Fintype.card_fin] at h2
  rw [lowPart] at h1 ⊢; rw [highPart]; omega

lemma second_adj {i j : Fin (4 * l + 2)} : (coreGr (2 * l + 1) true (4 * l + 2)).Adj i j ↔
    i ≠ j ∧ ((i ∈ lowPart l ∧ j ∈ lowPart l) ∨ (i ∈ highPart l ∧ j ∈ highPart l)) := by
  show Core (2 * l + 1) true i.val j.val ↔ _
  simp only [Core, ite_true, lowPart, highPart, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff]
  tauto

lemma second_prs : (prs (coreGr (2 * l + 1) true (4 * l + 2))).card = 2 * l * (2 * l) + 2 * l := by
  have h1 := handshake (coreGr (2 * l + 1) true (4 * l + 2))
  have h2 : ∀ v, (nb (coreGr (2 * l + 1) true (4 * l + 2)) v).card = 2 * l := by
    intro v
    by_cases hv : v ∈ lowPart l
    · have : nb (coreGr (2 * l + 1) true (4 * l + 2)) v = (lowPart l).erase v := by
        ext j; rw [mem_nb, second_adj, mem_erase]
        have : v ∉ highPart l := fun h => (mem_filter.mp h).2 (mem_filter.mp hv).2
        tauto
      rw [this, card_erase_of_mem hv, parts_card.1]; rfl
    · have hv' : v ∈ highPart l := mem_filter.mpr ⟨mem_univ _, fun h => hv (mem_filter.mpr
        ⟨mem_univ _, h⟩)⟩
      have : nb (coreGr (2 * l + 1) true (4 * l + 2)) v = (highPart l).erase v := by
        ext j; rw [mem_nb, second_adj, mem_erase]; tauto
      rw [this, card_erase_of_mem hv', parts_card.2]; rfl
  rw [sum_congr rfl fun v _ => h2 v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  nlinarith

lemma second_tr3 : (tr3 (coreGr (2 * l + 1) true (4 * l + 2))).card ≤
    2 * (2 * l + 1).choose 3 := by
  have h : tr3 (coreGr (2 * l + 1) true (4 * l + 2)) ⊆
      (lowPart l).powersetCard 3 ∪ (highPart l).powersetCard 3 := by
    intro I hI
    obtain ⟨-, hc, hne, hT⟩ := mem_filter.mp hI
    have aux : ∀ P : Finset (Fin (4 * l + 2)), (∀ i j,
        (coreGr (2 * l + 1) true (4 * l + 2)).Adj i j → i ∈ P → j ∈ P) →
        (∃ x ∈ I, x ∈ P) → I ⊆ P := by
      rintro P hP ⟨x, hx, hxP⟩
      obtain ⟨y, hy, hxy⟩ := hT x hx
      have hyP := hP _ _ hxy hxP
      intro z hz
      by_contra hzP
      obtain ⟨w, hw, hzw⟩ := hT z hz
      have hwP : w ∉ P := fun h => hzP (hP _ _ hzw.symm h)
      have h4 : ({x, y, z, w} : Finset (Fin (4 * l + 2))) ⊆ I := by
        intro a; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl | rfl) <;> assumption
      have h5 : ({x, y, z, w} : Finset (Fin (4 * l + 2))).card = 4 := by
        have n1 : x ≠ z := fun e => hzP (e ▸ hxP)
        have n2 : x ≠ w := fun e => hwP (e ▸ hxP)
        have n3 : y ≠ z := fun e => hzP (e ▸ hyP)
        have n4 : y ≠ w := fun e => hwP (e ▸ hyP)
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hzw.ne] <;>
          simp [hxy.ne, n1, n2, n3, n4]
      have := card_le_card h4; omega
    have hdis : ∀ i, i ∈ lowPart l → i ∉ highPart l := fun i h h' =>
      (mem_filter.mp h').2 (mem_filter.mp h).2
    obtain ⟨x, hx⟩ := hne
    by_cases hxl : x ∈ lowPart l
    · refine mem_union_left _ (mem_powersetCard.mpr ⟨aux _ (fun i j hij hi => ?_) ⟨x, hx, hxl⟩, hc⟩)
      have := second_adj.mp hij; have := hdis i hi; tauto
    · refine mem_union_right _ (mem_powersetCard.mpr ⟨aux _ (fun i j hij hi => ?_)
        ⟨x, hx, mem_filter.mpr ⟨mem_univ _, fun h => hxl (mem_filter.mpr ⟨mem_univ _, h⟩)⟩⟩, hc⟩)
      have := second_adj.mp hij; have := hdis i; tauto
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [card_powersetCard, card_powersetCard, parts_card.1, parts_card.2]; omega

end second

/-- A power is negligible against the next binomial coefficient. -/
lemma small_pow (K s : ℕ) : ∃ x₀, 1 ≤ x₀ ∧ ∀ x ≥ x₀, K * (x + 1) ^ s < x.choose (s + 1) := by
  obtain ⟨K₀, n₀, hK, h⟩ := pow_le_mul_choose (s + 1) 1
  refine ⟨n₀ + K * K₀ + 1, by omega, fun x hx => ?_⟩
  have h1 := h (x + 1) (by omega)
  rw [Nat.add_sub_cancel, pow_succ] at h1
  have h2 : 0 < (x + 1) ^ s := Nat.pow_pos (by omega)
  have h3 : (x + 1) ^ s * (K * K₀ + 1) ≤ (x + 1) ^ s * (x + 1) := Nat.mul_le_mul_left _ (by omega)
  by_contra hcon; push Not at hcon
  have h4 := Nat.mul_le_mul_left K₀ hcon
  nlinarith

/-- `f_{H₁}` and `f_{H₂}`, with `x` points outside the core. -/
def fCore (r l : ℕ) (second : Bool) (x : ℕ) : ℕ :=
  tsum r x (coreGr (2 * l + 1) second (if second then 4 * l + 2 else 4 * l + 1)) univ

/-- **The first core is optimal** among `2l`-regular graphs on `4l + 1` vertices. -/
lemma first_opt {r l : ℕ} (hr : 4 ≤ r) (hl : 1 ≤ l) : ∃ x₀, ∀ x ≥ x₀, ∀ (n : ℕ)
    (H : SimpleGraph (Fin n)) (S : Finset (Fin n)), Reg H S l →
      tsum r x H S ≤ fCore r l false x ∧ (tsum r x H S = fCore r l false x →
        ∃ u : Fin (4 * l + 1) ↪ Fin n, univ.image u = S ∧
          H = img u (coreGr (2 * l + 1) false (4 * l + 1))) := by
  obtain ⟨x₀, h0, hx₀⟩ := small_pow (2 ^ (4 * l + 1)) (r - 4)
  refine ⟨x₀, fun x hx n H S R => ?_⟩
  have iso : (tri H).card ≤ l * (l - 1) → ∃ u : Fin (4 * l + 1) ↪ Fin n, univ.image u = S ∧
      H = img u (coreGr (2 * l + 1) false (4 * l + 1)) := by
    intro ht
    obtain ⟨u, h1, h2⟩ := R.iso_core hl ht
    refine ⟨u, h1, ?_⟩
    ext a b
    constructor
    · intro hab
      have ha := R.sup _ _ hab; have hb := R.sup _ _ hab.symm
      rw [← h1] at ha hb
      obtain ⟨i, -, rfl⟩ := mem_image.mp ha; obtain ⟨j, -, rfl⟩ := mem_image.mp hb
      exact ⟨i, j, (h2 i j).mp hab, rfl, rfl⟩
    · rintro ⟨i, j, h, rfl, rfl⟩; exact (h2 i j).mpr h
  by_cases ht : (tri H).card ≤ l * (l - 1)
  · obtain ⟨u, h1, h2⟩ := iso ht
    refine ⟨?_, fun _ => ⟨u, h1, h2⟩⟩
    rw [h2, ← h1, tsum_img]; exact le_rfl
  · have h1 := (tsum_expand hr (by omega : 1 ≤ x) (r := r) R.sup).2
    have h2 := (tsum_expand hr (by omega : 1 ≤ x) (r := r) (first_reg hl).sup).1
    have h3 := R.tr3_card
    have h4 := (first_reg hl).tr3_card
    have h5 := first_tri (l := l)
    rw [R.prs_card, R.card] at h1
    rw [(first_reg hl).prs_card] at h2
    have h6 := hx₀ x hx
    rw [show r - 4 + 1 = r - 3 by omega] at h6
    have h7 : 2 ^ (4 * l + 1) * x ^ (r - 4) ≤ 2 ^ (4 * l + 1) * (x + 1) ^ (r - 4) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have h8 : (tr3 H).card + 1 ≤ (tr3 (coreGr (2 * l + 1) false (4 * l + 1))).card := by omega
    have h9 := Nat.mul_le_mul_right (x.choose (r - 3)) h8
    have : tsum r x H S < fCore r l false x := by
      change _ < tsum r x (coreGr (2 * l + 1) false (4 * l + 1)) univ
      rw [add_mul, one_mul] at h9; omega
    exact ⟨this.le, fun h => absurd h this.ne⟩

/-- **Comparison of the two constructions.** -/
lemma compare {r l : ℕ} (hr : 4 ≤ r) (hl : 1 ≤ l) : ∃ x₀, ∀ x ≥ x₀, ∀ c,
    (l ≤ c → fCore r l true x < fCore r l false (x + 1) + c * x.choose (r - 2)) ∧
    (c < l → fCore r l false (x + 1) + c * x.choose (r - 2) < fCore r l true x) := by
  obtain ⟨x₁, h1, hx₁⟩ := small_pow (2 ^ (4 * l + 2)) (r - 4)
  set s3 := (tr3 (coreGr (2 * l + 1) false (4 * l + 1))).card with hs3
  obtain ⟨x₂, h2, hx₂⟩ := small_pow ((2 * l * (2 * l) + l) + s3 + 2 ^ (4 * l + 1)) (r - 3)
  refine ⟨x₁ + x₂, fun x hx c => ?_⟩
  have g1 := hx₁ x (by omega)
  have g2 := hx₂ x (by omega)
  rw [show r - 4 + 1 = r - 3 by omega] at g1
  rw [show r - 3 + 1 = r - 2 by omega] at g2
  have R := first_reg (l := l) hl
  obtain ⟨a1, a2⟩ := tsum_expand hr (by omega : 1 ≤ x + 1) R.sup
  obtain ⟨b1, b2⟩ := tsum_expand (H := coreGr (2 * l + 1) true (4 * l + 2)) (S := univ) hr
    (by omega : 1 ≤ x) (fun _ _ _ => mem_univ _)
  rw [R.prs_card, ← hs3] at a1 a2
  rw [second_prs] at b1 b2
  rw [R.card] at a2
  rw [card_univ, Fintype.card_fin] at b2
  have p : (x + 1).choose (r - 2) = x.choose (r - 2) + x.choose (r - 3) := by
    rw [show r - 2 = r - 3 + 1 by omega, Nat.choose_succ_succ, add_comm]
  rw [p] at a1 a2
  change (l ≤ c → tsum r x (coreGr (2 * l + 1) true (4 * l + 2)) univ <
    tsum r (x + 1) (coreGr (2 * l + 1) false (4 * l + 1)) univ + _) ∧
    (c < l → tsum r (x + 1) (coreGr (2 * l + 1) false (4 * l + 1)) univ + _ <
      tsum r x (coreGr (2 * l + 1) true (4 * l + 2)) univ)
  constructor
  · intro hc
    have h3 := R.tr3_card
    have h4 := first_tri (l := l)
    have h5 := second_tr3 (l := l)
    have h6 := Nat.add_one_mul_choose_eq (2 * l) 2
    have h7 : 2 * (2 * l + 1).choose 3 + 1 ≤ 2 * l * (2 * l) + l + s3 := by
      have h8 : l * (l - 1) ≤ l * l := Nat.mul_le_mul_left _ (by omega)
      have h9 : l ≤ l * l := Nat.le_mul_self l
      have h10 : 0 ≤ l * (2 * l).choose 2 := Nat.zero_le _
      rw [← hs3] at h3
      nlinarith
    have h8 : x.choose (r - 3) ≤ (x + 1).choose (r - 3) := Nat.choose_le_choose _ (by omega)
    have h9 : 2 ^ (4 * l + 2) * x ^ (r - 4) ≤ 2 ^ (4 * l + 2) * (x + 1) ^ (r - 4) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have k1 := Nat.mul_le_mul_right (x.choose (r - 3)) h7
    have k2 := Nat.mul_le_mul_right (x.choose (r - 3)) h5
    have k3 := Nat.mul_le_mul_left s3 h8
    have k4 := Nat.mul_le_mul_right (x.choose (r - 2)) hc
    rw [add_mul, add_mul, one_mul] at k1
    rw [mul_add] at a1
    have e1 : (2 * l * (2 * l) + 2 * l) * x.choose (r - 2) =
      (2 * l * (2 * l) + l) * x.choose (r - 2) + l * x.choose (r - 2) := by ring
    rw [e1] at b2
    omega
  · intro hc
    have k1 : x.choose (r - 3) ≤ (x + 1) ^ (r - 3) :=
      (Nat.choose_le_choose _ (by omega)).trans (Nat.choose_le_pow (x + 1) _)
    have k2 : (x + 1).choose (r - 3) ≤ (x + 1) ^ (r - 3) := Nat.choose_le_pow _ _
    have k3 : (x + 1) ^ (r - 4) ≤ (x + 1) ^ (r - 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have k4 := Nat.mul_le_mul_right (x.choose (r - 2)) (show c + 1 ≤ l by omega)
    have j1 := Nat.mul_le_mul_left (2 * l * (2 * l) + l) k1
    have j2 := Nat.mul_le_mul_left s3 k2
    have j3 := Nat.mul_le_mul_left (2 ^ (4 * l + 1)) k3
    rw [add_mul, add_mul _ s3] at g2
    rw [mul_add] at a2
    rw [add_mul, one_mul] at k4
    have e1 : (2 * l * (2 * l) + 2 * l) * x.choose (r - 2) =
      (2 * l * (2 * l) + l) * x.choose (r - 2) + l * x.choose (r - 2) := by ring
    rw [e1] at b1
    have := Nat.zero_le ((tr3 (coreGr (2 * l + 1) true (4 * l + 2))).card * x.choose (r - 3))
    omega

end

end HouWangSharedNeighbors
