import Conjectures.HouWangSharedNeighbors.TwoStars
import Conjectures.HouWangSharedNeighbors.Cores

/-!
# The two cases of the upper bound

Either some point of `W` has `b` rich pairs inside `W`, and then there are no two disjoint stars
off `W`, or all points have fewer, and then enough pairs inside `W` are absent.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r L l b q : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}
  {W : Finset (Fin n)}

lemma TreeData.b_lt (hT : TreeData T A l b) (hA : A.card = q + 1) : b + 1 ≤ q := by
  obtain ⟨x₁, hx₁, x₂, -, y, -, h1, -, -, -, hy⟩ := hT.shared
  have : nb T y ⊆ A := fun x hx =>
    (hT.bip _ _ (mem_nb.mp hx).symm).mpr ((hT.bip _ _ h1).mp hx₁)
  have := card_le_card this
  omega

/-- The common assumptions of the two cases. -/
structure Sit (T : SimpleGraph (Fin m)) (A : Finset (Fin m)) (r l q b L : ℕ) (F : Family n)
    (W : Finset (Fin n)) : Prop where
  free : Free T r F
  tree : TreeData T A l b
  cardA : A.card = q + 1
  cardW : W.card = q
  hl : 1 ≤ l
  hr : 4 ≤ r
  hL : m + 2 * (m * m * r) + r + (4 * l) * (r + 3) + 4 * l + 2 + (2 * l + 2) * (r + 3) ≤ L
  many : m + (2 * (2 * l * r) + r) + 1 ≤ (goods F L W).card
  big : 4 * l + 2 ≤ n

namespace Sit

variable (C : Sit T A r l q b L F W)
include C

lemma unif : ∀ E ∈ offGood F L W, E.card = r := fun E hE => C.free.1 E (mem_filter.mp hE).1

lemma star : ¬ HasLinStar (offGood F L W) (2 * l + 1) :=
  no_star C.free.1 C.tree (by rw [C.cardW, C.cardA]) (by have := C.hL; omega)
    (by have := C.many; have e : (2 * l + 1) * r = 2 * l * r + r := by ring
        rw [e]; omega) C.free

lemma hL' : (2 * l + 2) * (r + 3) ≤ L := by have := C.hL; omega

lemma hV : 2 * (2 * l + 1) ≤ Fintype.card (Fin n) := by
  rw [Fintype.card_fin]; have := C.big; omega

lemma link_le (v : Fin n) :
    (prs (linkG (offGood F L W) L v)).card ≤ 2 * l * (2 * l) + 2 * l :=
  (Nat.le_add_right _ _).trans (linkG_edges C.unif C.star C.hL' C.hl C.hV v)

lemma link_deg (v x : Fin n) : (nb (linkG (offGood F L W) L v) x).card ≤ 2 * l :=
  linkG_deg C.unif C.star C.hL' v x

lemma link_match (v : Fin n) : ¬ HasMatching (linkG (offGood F L W) L v) (2 * l + 1) :=
  no_star_split C.unif C.star C.hL' v (by omega)

lemma off {x y : Fin n} (h : (richG (offGood F L W) L).Adj x y) : x ∉ W := by
  obtain ⟨E, hE, hs, -⟩ := h.2 ∅ (by simp)
  exact disjoint_left.mp (mem_filter.mp hE).2.1 (hs (by simp))

lemma offBad_empty (hz : bad F L W = ∅) : offBad F L W = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro E hE
  obtain ⟨hE, hd, h⟩ := mem_filter.mp hE
  apply h
  have : E ∩ goods F L W = E := inter_eq_left.mpr fun x hx => by
    rcases mem_cases (F := F) (L := L) (W := W) x with h | h | h
    · exact absurd h (disjoint_left.mp hd hx)
    · rw [hz] at h; simp at h
    · exact h
  rw [this, C.free.1 E hE]; have := C.hr; omega

/-- Two graph stars at points that are not bad. -/
lemma no_two {w₀ w' : Fin n} (hw₀ : w₀ ∈ W) (Nw F₀ : Finset (Fin n)) (hNw : Nw ⊆ W.erase w₀)
    (hNc : b ≤ Nw.card) (hNr : ∀ w ∈ Nw, w ≠ w' → Rich F L {w₀, w})
    (hF₀r : F₀.card ≤ r) (hF₀ : w' ∈ Nw → F₀ ∈ F ∧ F₀ ∩ W = {w₀, w'})
    {H : SimpleGraph (Fin n)} (hH : ∀ x y, H.Adj x y → (richG (offGood F L W) L).Adj x y)
    {x y : Fin n} (hx : (nb H x).card = 2 * l) (hy : (nb H y).card = 2 * l)
    (hxy : Disjoint (insert x (nb H x)) (insert y (nb H y)))
    (hxF : Disjoint (insert x (nb H x)) F₀) (hyF : Disjoint (insert y (nb H y)) F₀)
    (hxb : x ∉ bad F L W) (hyb : y ∉ bad F L W) : False := by
  have hgood : ∀ x, (nb H x).card = 2 * l → x ∉ bad F L W → Good F L W x := by
    intro x hx hxb
    obtain ⟨y, hy⟩ := card_pos.mp (by have := C.hl; omega : 0 < (nb H x).card)
    have := C.off (hH _ _ (mem_nb.mp hy))
    exact (mem_filter.mp (((mem_cases x).resolve_left this).resolve_left hxb)).2
  exact no_two_stars C.hl C.free.1 C.tree (by rw [C.cardW, C.cardA])
    (by have := C.hL; omega) (by have := C.many; omega) C.free hw₀ Nw F₀ hNw hNc hNr hF₀r hF₀ hH
    hx hy hxy hxF hyF (hgood x hx hxb) (hgood y hy hyb)

/-- The rich neighbours of `w` inside `W`. -/
def _root_.HouWangSharedNeighbors.inner (F : Family n) (L : ℕ) (W : Finset (Fin n)) (w : Fin n) :
    Finset (Fin n) := (W.erase w).filter fun x => Rich F L {w, x}

section caseOne

variable {w₀ : Fin n} (hw₀ : w₀ ∈ W) (hb : b ≤ (inner F L W w₀).card)
include hw₀ hb

lemma no_two_one {H : SimpleGraph (Fin n)}
    (hH : ∀ x y, H.Adj x y → (richG (offGood F L W) L).Adj x y)
    {x y : Fin n} (hx : (nb H x).card = 2 * l) (hy : (nb H y).card = 2 * l)
    (hxy : Disjoint (insert x (nb H x)) (insert y (nb H y)))
    (hxb : x ∉ bad F L W) (hyb : y ∉ bad F L W) : False :=
  C.no_two (w' := w₀) hw₀ (inner F L W w₀) ∅ (filter_subset _ _) hb
    (fun _ hw _ => (mem_filter.mp hw).2) (by simp)
    (fun h => absurd (mem_filter.mp h).1 (by simp)) hH hx hy hxy (by simp) (by simp) hxb hyb

/-- Two nearly complete parts give two stars. -/
lemma no_parts {H : SimpleGraph (Fin n)}
    (hH : ∀ x y, H.Adj x y → (richG (offGood F L W) L).Adj x y) {S₁ S₂ : Finset (Fin n)}
    (hS : Disjoint S₁ S₂) (h1 : S₁.card = 2 * l + 1) (h2 : S₂.card = 2 * l + 1)
    (hE : ∀ x y, H.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂))
    (he : 2 * l * (2 * l) + l + (bad F L W).card ≤ (prs H).card) : False := by
  obtain ⟨x, -, hxb, hx, hxs⟩ := full_vertex hS h1 h2 hE he (bad F L W) le_rfl
  obtain ⟨y, -, hyb, hy, hys⟩ := full_vertex hS.symm h2 h1 (fun x y h => (hE x y h).symm) he
    (bad F L W) le_rfl
  exact C.no_two_one hw₀ hb hH hx hy
    (disjoint_of_subset_left hxs (disjoint_of_subset_right hys hS)) hxb hyb

lemma link_one (v : Fin n) : (prs (linkG (offGood F L W) L v)).card ≤
    2 * l * (2 * l) + l + ((bad F L W).card - 1) := by
  by_contra hcon; push Not at hcon
  rcases edge_structure C.hl (C.link_deg v) (C.link_match v) C.hV (by omega) with
    ⟨S₁, S₂, h, h1, h2, h3⟩ | ⟨h, -⟩
  · exact C.no_parts hw₀ hb (linkG_le v) h h1 h2 h3 (by omega)
  · omega

/-- The core graph in the first case. -/
lemma core_one (hz : bad F L W = ∅) {H : SimpleGraph (Fin n)}
    (hH : ∀ x y, H.Adj x y → (richG (offGood F L W) L).Adj x y)
    (hHd : ∀ v, (nb H v).card ≤ 2 * l) (hHm : ¬ HasMatching H (2 * l + 1))
    (he : (prs H).card = 2 * l * (2 * l) + l) : ∃ S, Reg H S l := by
  rcases edge_structure C.hl hHd hHm C.hV he.ge with
    ⟨S₁, S₂, h, h1, h2, h3⟩ | ⟨-, ⟨x, y, hx, hy, hxy⟩ | ⟨S, h1, h2, h3⟩⟩
  · exact (C.no_parts hw₀ hb hH h h1 h2 h3 (by rw [hz, he]; simp)).elim
  · exact (C.no_two_one hw₀ hb hH hx hy hxy (by rw [hz]; simp) (by rw [hz]; simp)).elim
  · exact ⟨S, h1, h2, h3⟩

end caseOne

section caseTwo

lemma inner_card {w : Fin n} (hw : w ∈ W) :
    ((richIn F L W).filter (w ∈ ·)).card = (inner F L W w).card := by
  symm
  refine card_bij (fun x _ => ({w, x} : Finset (Fin n))) (fun x hx => ?_) (fun x hx y _ h => ?_)
    fun P hP => ?_
  · obtain ⟨hx, hR⟩ := mem_filter.mp hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hw (singleton_subset_iff.mpr hx), card_pair hne.symm⟩, hR⟩, by simp⟩
  · have h1 : x ∈ ({w, y} : Finset (Fin n)) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at h1
    exact h1.resolve_left (ne_of_mem_erase (mem_filter.mp hx).1)
  · obtain ⟨hP, hwP⟩ := mem_filter.mp hP
    obtain ⟨hP, hR⟩ := mem_filter.mp hP
    obtain ⟨hPW, hPc⟩ := mem_powersetCard.mp hP
    obtain ⟨x, hx⟩ := card_eq_one.mp (by rw [card_erase_of_mem hwP, hPc] : (P.erase w).card = 1)
    have hxP : x ∈ P.erase w := by rw [hx]; simp
    have : P = {w, x} := by rw [← insert_erase hwP, hx]
    exact ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨ne_of_mem_erase hxP, hPW (mem_of_mem_erase hxP)⟩,
      this ▸ hR⟩, this.symm⟩

lemma inner_sum : ∑ w ∈ W, (inner F L W w).card = 2 * (richIn F L W).card := by
  rw [← sum_congr rfl fun w hw => C.inner_card hw]
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := richIn F L W)
    (fun w P => w ∈ P)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this, sum_congr rfl fun P hP => ?_, sum_const, smul_eq_mul, mul_comm]
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp (mem_filter.mp hP).1
  rw [filter_mem_eq_inter, inter_eq_right.mpr h1, h2]

variable (hb : ∀ w ∈ W, (inner F L W w).card < b)
include hb

lemma pairs_le : (richIn F L W).card ≤ q * (b - 1) / 2 := by
  have h1 := sum_le_card_nsmul W (fun w => (inner F L W w).card) (b - 1) fun w hw => by have := hb w hw; omega
  rw [C.inner_sum, C.cardW, smul_eq_mul] at h1
  omega

/-- A member meeting `W` in an absent pair meets the core. -/
lemma touch (hz : bad F L W = ∅) (hJ : (richIn F L W).card = q * (b - 1) / 2)
    {H : SimpleGraph (Fin n)}
    (hH : ∀ x y, H.Adj x y → (richG (offGood F L W) L).Adj x y) {S₁ S₂ : Finset (Fin n)}
    (hS : Disjoint S₁ S₂) (h1 : S₁.Nonempty) (h2 : S₂.Nonempty)
    (hE₁ : ∀ x ∈ S₁, (nb H x).card = 2 * l ∧ nb H x ⊆ S₁)
    (hE₂ : ∀ x ∈ S₂, (nb H x).card = 2 * l ∧ nb H x ⊆ S₂) {E : Finset (Fin n)} (hE : E ∈ F)
    (hc : (E ∩ W).card = 2) (hEJ : E ∩ W ∉ richIn F L W) : ¬ Disjoint E (S₁ ∪ S₂) := by
  intro hd
  rw [disjoint_union_right] at hd
  obtain ⟨w, w', hne, hEW⟩ := card_eq_two.mp hc
  have key : ∀ w w', w ≠ w' → E ∩ W = {w, w'} → (inner F L W w).card = b - 1 → False := by
    intro w w' hne hEW hcard
    have hs : ({w, w'} : Finset (Fin n)) ⊆ W := hEW ▸ inter_subset_right
    have hw : w ∈ W := hs (by simp)
    have hw' : w' ∈ W := hs (by simp)
    have hnR : ¬ Rich F L {w, w'} := fun h => hEJ (hEW ▸ mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨hs, card_pair hne⟩, h⟩)
    have hn : w' ∉ inner F L W w := fun h => hnR (mem_filter.mp h).2
    obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h2
    have hxs := insert_subset hx (hE₁ x hx).2
    have hys := insert_subset hy (hE₂ y hy).2
    refine C.no_two (w' := w') hw (insert w' (inner F L W w)) E
      (insert_subset (mem_erase.mpr ⟨hne.symm, hw'⟩) (filter_subset _ _))
      (by rw [card_insert_of_notMem hn, hcard]; omega)
      (fun z hz hzw => (mem_filter.mp ((mem_insert.mp hz).resolve_left hzw)).2)
      (C.free.1 E hE).le (fun _ => ⟨hE, hEW⟩) hH (hE₁ x hx).1 (hE₂ y hy).1
      (disjoint_of_subset_left hxs (disjoint_of_subset_right hys hS))
      (disjoint_of_subset_left hxs hd.1.symm) (disjoint_of_subset_left hys hd.2.symm)
      (by rw [hz]; simp) (by rw [hz]; simp)
  have hwW : ({w, w'} : Finset (Fin n)) ⊆ W := hEW ▸ inter_subset_right
  have k1 : (inner F L W w).card ≠ b - 1 := key w w' hne hEW
  have k2 : (inner F L W w').card ≠ b - 1 := key w' w hne.symm (by rw [hEW, pair_comm])
  have b1 := hb w (hwW (by simp))
  have b2 := hb w' (hwW (by simp))
  have s1 := sum_sdiff hwW (f := fun w => (inner F L W w).card)
  rw [sum_pair hne, C.inner_sum, hJ] at s1
  have s2 := sum_le_card_nsmul (W \ {w, w'}) (fun w => (inner F L W w).card) (b - 1)
    fun x hx => by
    have := hb x (mem_sdiff.mp hx).1; omega
  rw [card_sdiff_of_subset hwW, card_pair hne, C.cardW, smul_eq_mul] at s2
  have hq2 : 2 ≤ q := by
    have := card_le_card hwW; rwa [card_pair hne, C.cardW] at this
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  rw [Nat.add_sub_cancel] at s2
  have e : (q' + 2) * (b - 1) = q' * (b - 1) + 2 * (b - 1) := by ring
  rw [e] at s1
  omega

end caseTwo

end Sit

end

end HouWangSharedNeighbors
