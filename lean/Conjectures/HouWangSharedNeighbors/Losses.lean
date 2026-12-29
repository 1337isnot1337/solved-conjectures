import Conjectures.HouWangSharedNeighbors.Sparse
import Conjectures.HouWangSharedNeighbors.Stars

/-!
# Bad points and absent pairs

The points off `W` that are not good, and the pairs inside `W` that are not rich, each force about
`C(n, r-2)` sets meeting `W` to be missing. The members off `W` with at most one good point are
few.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r L : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}
  {W : Finset (Fin n)}

/-- The points off `W` that are not good. -/
def bad (F : Family n) (L : ℕ) (W : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ W ∧ ¬ Good F L W x

/-- The members off `W` with at least two good points. -/
def offGood (F : Family n) (L : ℕ) (W : Finset (Fin n)) : Family n :=
  F.filter fun E => Disjoint E W ∧ 2 ≤ (E ∩ goods F L W).card

/-- The members off `W` with at most one good point. -/
def offBad (F : Family n) (L : ℕ) (W : Finset (Fin n)) : Family n :=
  F.filter fun E => Disjoint E W ∧ ¬ 2 ≤ (E ∩ goods F L W).card

/-- The rich pairs inside `W`. -/
def richIn (F : Family n) (L : ℕ) (W : Finset (Fin n)) : Family n :=
  (W.powersetCard 2).filter (Rich F L)

lemma mem_cases (x : Fin n) : x ∈ W ∨ x ∈ bad F L W ∨ x ∈ goods F L W := by
  by_cases h : x ∈ W
  · exact Or.inl h
  by_cases h' : Good F L W x
  · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, h'⟩))
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, h, h'⟩))

lemma bad_card : (bad F L W).card + W.card + (goods F L W).card = n := by
  have h1 : Disjoint (bad F L W) W := disjoint_left.mpr fun x hx => (mem_filter.mp hx).2.1
  have h2 : Disjoint (bad F L W ∪ W) (goods F L W) := disjoint_left.mpr fun x hx hx' => by
    have hg := (mem_filter.mp hx').2
    rcases mem_union.mp hx with h | h
    exacts [(mem_filter.mp h).2.2 hg, hg.1 h]
  rw [← card_union_of_disjoint h1, ← card_union_of_disjoint h2]
  have : bad F L W ∪ W ∪ goods F L W = univ := by
    ext x; simp only [mem_union, mem_univ, iff_true]
    rcases mem_cases (F := F) (L := L) (W := W) x with h | h | h <;> tauto
  rw [this, card_univ, Fintype.card_fin]

/-- Sets of size `a` with at most one point off `Z`. -/
def nearly (Z : Finset (Fin n)) (a : ℕ) : Family n :=
  (univ.powersetCard a).filter fun K => (K \ Z).card ≤ 1

lemma nearly_card (Z : Finset (Fin n)) (a : ℕ) : (nearly Z (a + 1)).card ≤ 2 * n * Z.card ^ a := by
  have h : nearly Z (a + 1) ⊆ Z.powersetCard (a + 1) ∪
      ((univ : Finset (Fin n)) ×ˢ Z.powersetCard a).image fun p => insert p.1 p.2 := by
    intro K hK
    obtain ⟨hK, h1⟩ := mem_filter.mp hK
    have hKc := (mem_powersetCard.mp hK).2
    rcases (K \ Z).eq_empty_or_nonempty with he | ⟨g, hg⟩
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨sdiff_eq_empty_iff_subset.mp he, hKc⟩)
    · have hgK := (mem_sdiff.mp hg).1
      refine mem_union_right _ (mem_image.mpr ⟨(g, K.erase g), mem_product.mpr ⟨mem_univ _,
        mem_powersetCard.mpr ⟨fun y hy => ?_, ?_⟩⟩, insert_erase hgK⟩)
      · by_contra hyZ
        exact ne_of_mem_erase hy (card_le_one.mp h1 y (mem_sdiff.mpr ⟨mem_of_mem_erase hy, hyZ⟩) g hg)
      · rw [card_erase_of_mem hgK, hKc]; rfl
  have hZ : Z.card ≤ n := (card_le_univ _).trans (by simp)
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  have h1 : (Z.powersetCard (a + 1)).card ≤ n * Z.card ^ a := by
    rw [card_powersetCard]
    refine (Nat.choose_le_pow _ _).trans ?_
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ hZ
  have h2 : (((univ : Finset (Fin n)) ×ˢ Z.powersetCard a).image fun p => insert p.1 p.2).card ≤
      n * Z.card ^ a := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fin, card_powersetCard]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
  rw [two_mul, add_mul]; omega

/-- **Members with at most one good point.** -/
lemma offBad_card (hr : ∀ E ∈ F, E.card = r) (h4 : 4 ≤ r)
    (hsp : (prsIn (richG F L) (bad F L W)).card ≤ m * (bad F L W).card) :
    (offBad F L W).card ≤ 2 * (L + m) * (n * (bad F L W).card ^ (r - 2)) := by
  set Z := bad F L W with hZ
  let P1 : Family n := ((Z ×ˢ Z).filter fun p => ¬ Rich F L {p.1, p.2}).biUnion fun p =>
    (cover F L {p.1, p.2}).biUnion fun v => (nearly Z (r - 3)).image fun K => K ∪ {p.1, p.2, v}
  let P2 : Family n := (prsIn (richG F L) Z).biUnion fun P =>
    (nearly Z (r - 2)).image fun K => K ∪ P
  have hsub : offBad F L W ⊆ P1 ∪ P2 := by
    intro E hE
    obtain ⟨hE, hd, h2⟩ := mem_filter.mp hE
    have hEc := hr E hE
    have hEZ : E \ Z ⊆ E ∩ goods F L W := fun x hx => by
      obtain ⟨hx, hxZ⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨hx, ((mem_cases x).resolve_left (disjoint_left.mp hd hx)).resolve_left hxZ⟩
    have h1 : (E \ Z).card ≤ 1 := (card_le_card hEZ).trans (by omega)
    have h3 := card_sdiff_add_card_inter E Z
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < (E ∩ Z).card)
    obtain ⟨hx, hxZ⟩ := mem_inter.mp hx
    obtain ⟨hy, hyZ⟩ := mem_inter.mp hy
    have near : ∀ S ⊆ E, (E \ S) ∈ nearly Z (r - S.card) := fun S hS =>
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_sdiff_of_subset hS, hEc]⟩,
        (card_le_card (sdiff_subset_sdiff sdiff_subset subset_rfl)).trans h1⟩
    by_cases hR : Rich F L {x, y}
    · refine mem_union_right _ (mem_biUnion.mpr ⟨{x, y}, mem_filter.mpr
        ⟨pair_mem_prs.mpr ⟨hxy, hR⟩, insert_subset hxZ (singleton_subset_iff.mpr hyZ)⟩,
          mem_image.mpr ⟨E \ {x, y}, ?_, ?_⟩⟩)
      · have := near {x, y} (insert_subset hx (singleton_subset_iff.mpr hy))
        rwa [card_pair hxy] at this
      · exact sdiff_union_of_subset (insert_subset hx (singleton_subset_iff.mpr hy))
    · obtain ⟨v, hv, hvE, hvn⟩ := cover_spec hR hE
        (insert_subset hx (singleton_subset_iff.mpr hy))
      simp only [mem_insert, mem_singleton, not_or] at hvn
      have hs : ({x, y, v} : Finset (Fin n)) ⊆ E :=
        insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hvE))
      refine mem_union_left _ (mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hxZ, hyZ⟩,
        hR⟩, mem_biUnion.mpr ⟨v, hv, mem_image.mpr ⟨E \ {x, y, v}, ?_, sdiff_union_of_subset hs⟩⟩⟩)
      have := near _ hs
      rwa [card_eq_three.mpr ⟨x, y, v, hxy, Ne.symm hvn.1, Ne.symm hvn.2, rfl⟩] at this
  have c1 : P1.card ≤ Z.card * Z.card * (L * (2 * n * Z.card ^ (r - 4))) := by
    refine (card_biUnion_le_card_mul _ _ (L * (2 * n * Z.card ^ (r - 4))) fun p _ => ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_product _ _).le))
    refine (card_biUnion_le_card_mul _ _ (2 * n * Z.card ^ (r - 4)) fun v _ => ?_).trans
      (Nat.mul_le_mul_right _ (cover_card _ _ _))
    refine card_image_le.trans ?_
    have := nearly_card Z (r - 4)
    rwa [show r - 4 + 1 = r - 3 by omega] at this
  have c2 : P2.card ≤ m * Z.card * (2 * n * Z.card ^ (r - 3)) := by
    refine (card_biUnion_le_card_mul _ _ (2 * n * Z.card ^ (r - 3)) fun P _ => ?_).trans
      (Nat.mul_le_mul_right _ hsp)
    refine card_image_le.trans ?_
    have := nearly_card Z (r - 3)
    rwa [show r - 3 + 1 = r - 2 by omega] at this
  have e1 : Z.card * Z.card * (L * (2 * n * Z.card ^ (r - 4))) = 2 * L * (n * Z.card ^ (r - 2)) := by
    rw [show r - 2 = r - 4 + 1 + 1 by omega, pow_succ, pow_succ]; ring
  have e2 : m * Z.card * (2 * n * Z.card ^ (r - 3)) = 2 * m * (n * Z.card ^ (r - 2)) := by
    rw [show r - 2 = r - 3 + 1 by omega, pow_succ]; ring
  have := (card_le_card hsub).trans (card_union_le _ _)
  have e3 : 2 * (L + m) * (n * Z.card ^ (r - 2)) =
    2 * L * (n * Z.card ^ (r - 2)) + 2 * m * (n * Z.card ^ (r - 2)) := by ring
  rw [e3]; omega

/-- The missing sets meeting `W`. -/
def miss (r : ℕ) (F : Family n) (W : Finset (Fin n)) : Family n := meet r W \ F

lemma miss_trace (hr : ∀ E ∈ F, E.card = r) (h2 : 2 ≤ r) {K P : Finset (Fin n)} (hPK : P ⊆ K)
    (hP : P.card = 2) (hPW : ¬ Disjoint P W) (hpoor : ¬ Rich F L P) :
    (n - K.card).choose (r - 2) ≤
      ((miss r F W).filter fun E => E ∩ K = P).card + L * n ^ (r - 3) := by
  have h1 := card_trace K P hPK (r := r) (by omega)
  rw [Fintype.card_fin, hP] at h1
  have h3 := card_filter_poor hr hpoor
  rw [Fintype.card_fin, hP, Nat.sub_sub] at h3
  rw [← h1]
  refine (card_le_card (t := ((miss r F W).filter fun E => E ∩ K = P) ∪ F.filter (P ⊆ ·)) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left h3 _))
  intro E hE
  obtain ⟨hE, hEK⟩ := mem_filter.mp hE
  have hPE : P ⊆ E := hEK ▸ inter_subset_left
  by_cases hEF : E ∈ F
  · exact mem_union_right _ (mem_filter.mpr ⟨hEF, hPE⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hE, fun hd =>
      hPW (disjoint_of_subset_left hPE hd)⟩, hEF⟩, hEK⟩)

/-- **Missing sets.** -/
lemma miss_card (hr : ∀ E ∈ F, E.card = r) (h3 : 3 ≤ r) :
    (bad F L W).card * (n - (W.card + 1)).choose (r - 2) ≤
      r * (miss r F W).card + (bad F L W).card * (L * n ^ (r - 3)) ∧
    ((bad F L W).card + (W.powersetCard 2 \ richIn F L W).card) *
        (n - (W.card + 1)).choose (r - 2) ≤ (miss r F W).card +
      (((bad F L W).card + (W.powersetCard 2 \ richIn F L W).card) * L +
        (bad F L W).card * (bad F L W).card) * n ^ (r - 3) := by
  set Z := bad F L W with hZ
  set Q := W.powersetCard 2 \ richIn F L W with hQ
  have h1 : ∀ x ∈ Z, ∃ w ∈ W, ¬ Rich F L {w, x} := by
    intro x hx
    obtain ⟨-, hxW, hx⟩ := mem_filter.mp hx
    by_contra h; push Not at h
    exact hx ⟨hxW, h⟩
  have hZW : ∀ x ∈ Z, x ∉ W := fun x hx => (mem_filter.mp hx).2.1
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have hZ0 : Z = ∅ := eq_empty_of_isEmpty Z
    have hQ0 : Q = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro P hP
      have := (mem_powersetCard.mp (mem_sdiff.mp hP).1).2
      rw [eq_empty_of_isEmpty P] at this; simp at this
    rw [hZ0, hQ0]; simp
  choose! w hw using h1
  let M1 : Fin n → Family n := fun x =>
    ((miss r F W).filter fun E => (E ∩ W).card = 1).filter fun E => w x ∈ E ∧ x ∈ E
  have b1 : ∀ x ∈ Z, (n - (W.card + 1)).choose (r - 2) ≤ (M1 x).card + L * n ^ (r - 3) := by
    intro x hx
    have hne : w x ≠ x := fun e => hZW x hx (e ▸ (hw x hx).1)
    have := miss_trace (K := insert x W) (P := {w x, x}) hr (by omega)
      (insert_subset (mem_insert_of_mem (hw x hx).1) (by simp)) (card_pair hne)
      (not_disjoint_iff.mpr ⟨w x, by simp, (hw x hx).1⟩) (hw x hx).2
    rw [card_insert_of_notMem (hZW x hx)] at this
    refine this.trans (Nat.add_le_add_right (card_le_card fun E hE => ?_) _)
    obtain ⟨hE, hEK⟩ := mem_filter.mp hE
    have hEW : E ∩ W = {w x} := by
      ext y; rw [mem_inter, mem_singleton]
      constructor
      · rintro ⟨a, b⟩
        have : y ∈ E ∩ insert x W := mem_inter.mpr ⟨a, mem_insert_of_mem b⟩
        rw [hEK, mem_insert, mem_singleton] at this
        exact this.resolve_right fun e => hZW x hx (e ▸ b)
      · rintro rfl
        have : w x ∈ E ∩ insert x W := by rw [hEK]; simp
        exact ⟨(mem_inter.mp this).1, (hw x hx).1⟩
    have hs : ∀ y ∈ ({w x, x} : Finset (Fin n)), y ∈ E := fun y hy => (mem_inter.mp (hEK ▸ hy)).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hE, by rw [hEW]; simp⟩, hs _ (by simp), hs _ (by simp)⟩
  have b2 : ∀ P ∈ Q, (n - (W.card + 1)).choose (r - 2) ≤
      (((miss r F W).filter fun E => ¬ (E ∩ W).card = 1).filter fun E => E ∩ W = P).card +
        L * n ^ (r - 3) := by
    intro P hP
    obtain ⟨hP, hnR⟩ := mem_sdiff.mp hP
    obtain ⟨hPW, hPc⟩ := mem_powersetCard.mp hP
    have := miss_trace (K := W) (P := P) (W := W) (L := L) hr (by omega) hPW hPc (by
      rw [disjoint_iff_inter_eq_empty, inter_eq_left.mpr hPW]
      intro e; rw [e] at hPc; simp at hPc) fun h => hnR (mem_filter.mpr ⟨hP, h⟩)
    refine ((Nat.choose_le_choose _ (by omega)).trans this).trans
      (Nat.add_le_add_right (card_le_card fun E hE => ?_) _)
    obtain ⟨hE, hEW⟩ := mem_filter.mp hE
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hE, by rw [hEW]; omega⟩, hEW⟩
  set m1 := (miss r F W).filter fun E => (E ∩ W).card = 1 with hm1
  set m2 := (miss r F W).filter fun E => ¬ (E ∩ W).card = 1 with hm2
  have hm12 : m1.card + m2.card = (miss r F W).card := card_filter_add_card_filter_not _
  have hdc : ∑ x ∈ Z, (M1 x).card = ∑ E ∈ m1, (Z.filter fun x => w x ∈ E ∧ x ∈ E).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Z) (t := m1)
      (fun x E => w x ∈ E ∧ x ∈ E)
    simpa only [bipartiteAbove, bipartiteBelow] using this
  have hmr : ∀ E ∈ m1, E.card = r := fun E hE => (mem_powersetCard.mp (mem_filter.mp
    (mem_sdiff.mp (mem_filter.mp hE).1).1).1).2
  have s1 := sum_le_sum b1
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, hdc] at s1
  constructor
  · refine s1.trans (Nat.add_le_add_right ?_ _)
    refine (sum_le_card_nsmul m1 _ r fun E hE => ?_).trans ?_
    · rw [← hmr E hE]; exact card_le_card fun x hx => (mem_filter.mp hx).2.2
    · rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  · have s2 := sum_le_sum b2
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul] at s2
    have s3 : ∑ P ∈ Q, (m2.filter fun E => E ∩ W = P).card ≤ m2.card := by
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
      · intro P _ P' _ hne
        rw [Function.onFun, disjoint_left]; intro E h h'
        exact hne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
    have s4 : ∑ E ∈ m1, (Z.filter fun x => w x ∈ E ∧ x ∈ E).card ≤
        m1.card + Z.card * Z.card * n ^ (r - 3) := by
      let R : Fin n × Fin n → Finset (Fin n) → Prop := fun p E => w p.1 ∈ E ∧ p.1 ∈ E ∧ p.2 ∈ E
      have t1 : ∀ E ∈ m1, (Z.filter fun x => w x ∈ E ∧ x ∈ E).card ≤
          1 + (((Z ×ˢ Z).filter fun p => p.1 ≠ p.2).filter fun p => R p E).card := by
        intro E _
        set B := Z.filter fun x => w x ∈ E ∧ x ∈ E with hB
        rcases B.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
        · rw [he]; simp
        · have : (B.erase x₀).card ≤
              (((Z ×ˢ Z).filter fun p => p.1 ≠ p.2).filter fun p => R p E).card := by
            refine card_le_card_of_injOn (fun x => (x, x₀)) (fun x hx => ?_)
              fun x _ y _ h => congrArg Prod.fst h
            have hx := mem_coe.mp hx
            obtain ⟨a1, a2, a3⟩ := mem_filter.mp (mem_of_mem_erase hx)
            obtain ⟨c1, c2, c3⟩ := mem_filter.mp hx₀
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a1, c1⟩,
              ne_of_mem_erase hx⟩, a2, a3, c3⟩)
          rw [card_erase_of_mem hx₀] at this; omega
      refine (sum_le_sum t1).trans ?_
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      refine Nat.add_le_add_left ?_ _
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (Z ×ˢ Z).filter fun p => p.1 ≠ p.2) (t := m1) R
      simp only [bipartiteAbove, bipartiteBelow] at this
      rw [← this]
      refine (sum_le_card_nsmul _ _ (n ^ (r - 3)) fun p hp => ?_).trans ?_
      · obtain ⟨hp, hne⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        have hw1 := (hw p.1 hp1).1
        have hc3 : ({w p.1, p.1, p.2} : Finset (Fin n)).card = 3 :=
          card_eq_three.mpr ⟨_, _, _, fun e => hZW _ hp1 (by rw [← e]; exact hw1),
            fun e => hZW _ hp2 (by rw [← e]; exact hw1), hne, rfl⟩
        have := card_super (r := r) {w p.1, p.1, p.2} (by omega)
        rw [hc3] at this
        refine (card_le_card fun E hE => ?_).trans this
        obtain ⟨hE, h1, h2, h3⟩ := mem_filter.mp hE
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hmr E hE⟩,
          insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3))⟩
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_product _ _).le)
    have e1 : ((Z.card + Q.card) * L + Z.card * Z.card) * n ^ (r - 3) =
        Z.card * (L * n ^ (r - 3)) + Q.card * (L * n ^ (r - 3)) + Z.card * Z.card * n ^ (r - 3) := by
      ring
    rw [add_mul, e1]; omega

end

end HouWangSharedNeighbors
