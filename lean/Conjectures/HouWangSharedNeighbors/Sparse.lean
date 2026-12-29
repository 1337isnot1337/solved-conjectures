import Conjectures.HouWangSharedNeighbors.Embed
import Conjectures.HouWangSharedNeighbors.Patterns
import Conjectures.HouWangSharedNeighbors.PairCount
import Conjectures.HouWangSharedNeighbors.Sizes
import Conjectures.KaulReinigerGraphPacking.Tools

/-!
# The graph of rich pairs is sparse

If `F` contains no expansion of the tree, its graph of rich pairs contains no copy of the tree, so
it has at most `m n` edges. Hence almost all members of `F` contain a spanning star of rich pairs.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {n m r L : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}

/-- A forest embeds in every nonempty set of vertices of large degree. -/
lemma embed_forest (hT : T.IsAcyclic) (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (hne : X.Nonempty) (hX : ∀ x ∈ X, m ≤ (nbIn G X x).card) (s : Finset (Fin m)) :
    ∃ φ : Fin m → Fin n, (∀ x ∈ s, φ x ∈ X) ∧ Set.InjOn φ s ∧
      ∀ x ∈ s, ∀ y ∈ s, T.Adj x y → G.Adj (φ x) (φ y) := by
  have hXc : m ≤ X.card := by
    obtain ⟨x, hx⟩ := hne
    exact (hX x hx).trans (card_filter_le _ _)
  induction hc : s.card using Nat.strong_induction_on generalizing s with
  | _ c ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · obtain ⟨x, -⟩ := hne
      exact ⟨fun _ => x, by simp, by simp, by simp⟩
    obtain ⟨v, hv, h1⟩ := KaulReinigerGraphPacking.isDegenerate_one_of_isAcyclic hT s hs
    have hcv := card_erase_add_one hv
    obtain ⟨φ, p1, p2, p3⟩ := ih _ (by omega) (s.erase v) rfl
    have hsm : s.card ≤ m := (card_le_univ _).trans (by simp)
    have hlt : ((s.erase v).image φ).card < m := card_image_le.trans_lt (by omega)
    obtain ⟨z, hzX, hz, hzad⟩ : ∃ z ∈ X, z ∉ (s.erase v).image φ ∧
        ∀ y ∈ s, T.Adj v y → G.Adj z (φ y) := by
      by_cases hN : (s.filter (T.Adj v)).Nonempty
      · obtain ⟨y, hy⟩ := hN
        obtain ⟨hys, hvy⟩ := mem_filter.mp hy
        have hye : y ∈ s.erase v := mem_erase.mpr ⟨hvy.ne', hys⟩
        obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card
          (hlt.trans_le (hX (φ y) (p1 y hye)))
        obtain ⟨hzX, had⟩ := mem_filter.mp hz
        refine ⟨z, hzX, hz', fun y' hy' h => ?_⟩
        rw [card_le_one.mp h1 y' (mem_filter.mpr ⟨hy', h⟩) y hy]; exact had.symm
      · obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card (hlt.trans_le hXc)
        exact ⟨z, hz, hz', fun y hy h => absurd ⟨y, mem_filter.mpr ⟨hy, h⟩⟩ hN⟩
    have e1 : ∀ x ∈ s, x ≠ v → Function.update φ v z x = φ x ∧ φ x ≠ z := fun x hx hne =>
      ⟨Function.update_of_ne hne _ _, fun h =>
        hz (h ▸ mem_image_of_mem _ (mem_erase.mpr ⟨hne, hx⟩))⟩
    refine ⟨Function.update φ v z, fun x hx => ?_, fun x hx y hy h => ?_, fun x hx y hy h => ?_⟩
    · by_cases hxv : x = v
      · subst hxv; simpa using hzX
      · rw [(e1 x hx hxv).1]; exact p1 x (mem_erase.mpr ⟨hxv, hx⟩)
    · by_cases hxv : x = v <;> by_cases hyv : y = v
      · rw [hxv, hyv]
      · subst hxv; rw [(e1 y hy hyv).1, Function.update_self] at h
        exact absurd h.symm (e1 y hy hyv).2
      · subst hyv; rw [(e1 x hx hxv).1, Function.update_self] at h
        exact absurd h (e1 x hx hxv).2
      · rw [(e1 x hx hxv).1, (e1 y hy hyv).1] at h
        exact p2 (mem_coe.mpr (mem_erase.mpr ⟨hxv, hx⟩)) (mem_coe.mpr (mem_erase.mpr ⟨hyv, hy⟩)) h
    · by_cases hxv : x = v
      · subst hxv; rw [Function.update_self, (e1 y hy h.ne').1]; exact hzad y hy h
      by_cases hyv : y = v
      · subst hyv; rw [Function.update_self, (e1 x hx hxv).1]; exact (hzad x hx h.symm).symm
      · rw [(e1 x hx hxv).1, (e1 y hy hyv).1]
        exact p3 x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) h

/-- A graph without a copy of the forest is sparse. -/
lemma sparse (hT : T.IsAcyclic) (G : SimpleGraph (Fin n))
    (hG : ¬ ∃ φ : Fin m → Fin n, Function.Injective φ ∧ ∀ x y, T.Adj x y → G.Adj (φ x) (φ y))
    (X : Finset (Fin n)) : (prsIn G X).card ≤ m * X.card := by
  induction hc : X.card using Nat.strong_induction_on generalizing X with
  | _ c ih =>
    rcases X.eq_empty_or_nonempty with rfl | hne
    · have : prsIn G ∅ = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro P hP
        obtain ⟨h1, h2⟩ := mem_filter.mp hP
        have := prs_card_two h1; rw [subset_empty.mp h2] at this; simp at this
      rw [this]; simp
    by_cases h : ∀ x ∈ X, m ≤ (nbIn G X x).card
    · obtain ⟨φ, -, h2, h3⟩ := embed_forest hT G X hne h univ
      exact absurd ⟨φ, fun x y h => h2 (by simp) (by simp) h, fun x y => h3 x (by simp) y (by simp)⟩ hG
    push Not at h
    obtain ⟨x, hx, hd⟩ := h
    have hcx := card_erase_add_one hx
    have h1 := ih _ (by omega) (X.erase x) rfl
    have h2 : prsIn G X ⊆ prsIn G (X.erase x) ∪ (nbIn G X x).image fun y => {x, y} := by
      intro P hP
      obtain ⟨hP, hs⟩ := mem_filter.mp hP
      by_cases hxP : x ∈ P
      · obtain ⟨a, b, hab, rfl⟩ := mem_prs.mp hP
        have ha := hs (by simp : a ∈ ({a, b} : Finset (Fin n)))
        have hb := hs (by simp : b ∈ ({a, b} : Finset (Fin n)))
        simp only [mem_insert, mem_singleton] at hxP
        rcases hxP with rfl | rfl
        · exact mem_union_right _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hab⟩, rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩, pair_comm _ _⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hP, fun y hy =>
          mem_erase.mpr ⟨fun e => hxP (e ▸ hy), hs hy⟩⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 := card_image_le (s := nbIn G X x) (f := fun y => ({x, y} : Finset (Fin n)))
    rw [← hc, ← hcx, mul_add, mul_one]; omega

variable (hr : ∀ E ∈ F, E.card = r) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
  (hL : m + 2 * (m * m * r) ≤ L) (hF : Free T r F)
include hr hp hL hF

/-- The graph of rich pairs contains no copy of the tree. -/
lemma richG_no_copy : ¬ ∃ φ : Fin m → Fin n, Function.Injective φ ∧
    ∀ x y, T.Adj x y → (richG F L).Adj (φ x) (φ y) := by
  rintro ⟨φ, hφ, h⟩
  exact not_free_of_mixed hr hp ⟨φ, hφ⟩ (fun _ _ => False) (fun _ _ => ∅) (by simp) (by simp)
    (fun x y _ hxy _ => (h x y hxy).2) hL hF

lemma richG_sparse (hT : T.IsAcyclic) : (prs (richG F L)).card ≤ m * n := by
  have := sparse hT _ (richG_no_copy hr hp hL hF) univ
  rw [card_univ, Fintype.card_fin] at this
  refine (card_le_card fun P hP => ?_).trans this
  exact mem_filter.mpr ⟨hP, subset_univ _⟩

/-- Few points have `|A|` common rich neighbours. -/
lemma few_common (R Y : Finset (Fin n)) (hR : R.card = A.card)
    (hRY : ∀ w ∈ R, ∀ y ∈ Y, (richG F L).Adj w y) : Y.card < m := by
  by_contra hcon; push Not at hcon
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · have hm : m = 0 := by simpa using hcon
    subst hm
    exact richG_no_copy hr hp hL hF ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩
  obtain ⟨f, -, h2, h3⟩ := extend_into (∅ : Finset (Fin m)) A (fun _ => y₀) (by simp) (by simp) R
    (by simp) hR.ge
  rw [empty_union] at h3
  obtain ⟨φ, p1, p2, p3⟩ := extend_into A (univ \ A) f h3 disjoint_sdiff Y (by
    rw [disjoint_left]; intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy'
    exact (hRY _ (h2 x hx) _ hy).ne rfl) (((card_le_univ _).trans (by simp)).trans hcon)
  rw [union_sdiff_of_subset (subset_univ A)] at p3
  refine richG_no_copy hr hp hL hF ⟨φ, fun x y h => p3 (by simp) (by simp) h, fun x y hxy => ?_⟩
  by_cases hx : x ∈ A
  · have hy := (hp _ _ hxy).mp hx
    exact hRY _ (p1 x hx ▸ h2 x hx) _ (p2 y (by simp [hy]))
  · have hy : y ∈ A := by by_contra h; exact hx ((hp _ _ hxy).mpr h)
    exact (hRY _ (p1 y hy ▸ h2 y hy) _ (p2 x (by simp [hx]))).symm

omit hr hp hL hF in
/-- The number of `r`-sets containing `P`. -/
lemma card_super (P : Finset (Fin n)) (hP : P.card ≤ r) :
    ((univ.powersetCard r).filter (P ⊆ ·)).card ≤ n ^ (r - P.card) := by
  have h := card_trace P P subset_rfl hP
  rw [Fintype.card_fin] at h
  have : (univ.powersetCard r).filter (P ⊆ ·) = (univ.powersetCard r).filter fun X => X ∩ P = P := by
    ext X; simp only [mem_filter, inter_eq_right]
  rw [this, h]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

/-- The `i`-sets containing a rich pair. -/
def pairSets (F : Family n) (L i : ℕ) : Family n :=
  (univ.powersetCard i).filter fun S => ∃ P ∈ prs (richG F L), P ⊆ S

/-- Members in which some `i`-set gains `s` points. -/
def gains (F : Family n) (L i s : ℕ) : Family n :=
  F.filter fun E => ∃ S ⊆ E, S.card = i ∧ i + s ≤ (cl (cover F L) E S).card

/-- Members with two disjoint rich pairs. -/
def twoPairs (F : Family n) (L : ℕ) : Family n :=
  F.filter fun E => ∃ P ∈ prs (richG F L), ∃ Q ∈ prs (richG F L), Disjoint P Q ∧ P ∪ Q ⊆ E

/-- Members in which some `i`-set with a rich pair gains a point. -/
def pairGains (F : Family n) (L i : ℕ) : Family n :=
  F.filter fun E => ∃ S ∈ pairSets F L i, S ⊆ E ∧ i + 1 ≤ (cl (cover F L) E S).card

omit hp hL hF in
lemma gains_card (i : ℕ) : (gains F L i 2).card ≤ (2 ^ r * L) ^ 2 * n ^ (r - 2) := by
  have := card_gain_all (i := i) (s := 2) (cover_card F L) (gains F L i 2)
    (fun E h => hr E (mem_filter.mp h).1) (fun E h => (mem_filter.mp h).2)
  rwa [Fintype.card_fin] at this

omit hp hL hF in
lemma twoPairs_card (h4 : 4 ≤ r) (hG : (prs (richG F L)).card ≤ m * n) :
    (twoPairs F L).card ≤ m * m * n ^ (r - 2) := by
  have h1 : twoPairs F L ⊆ ((prs (richG F L) ×ˢ prs (richG F L)).filter fun p => Disjoint p.1 p.2).biUnion
      fun p => (univ.powersetCard r).filter (p.1 ∪ p.2 ⊆ ·) := by
    intro E hE
    obtain ⟨hE, P, hP, Q, hQ, hd, hs⟩ := mem_filter.mp hE
    exact mem_biUnion.mpr ⟨(P, Q), mem_filter.mpr ⟨mem_product.mpr ⟨hP, hQ⟩, hd⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hr E hE⟩, hs⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (n ^ (r - 4)) ?_).trans ?_)
  · intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨hP, hQ⟩ := mem_product.mp hp
    have hc4 : (p.1 ∪ p.2).card = 4 := by
      rw [card_union_of_disjoint hd, prs_card_two hP, prs_card_two hQ]
    have := card_super (r := r) (p.1 ∪ p.2) (by omega)
    rwa [hc4] at this
  · refine (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans ?_
    rw [card_product, show r - 2 = 2 + (r - 4) by omega, pow_add]
    calc _ ≤ m * n * (m * n) * n ^ (r - 4) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hG hG)
      _ = _ := by ring

omit hp hL hF in
lemma pairGains_card (h4 : 4 ≤ r) (hG : (prs (richG F L)).card ≤ m * n) {i : ℕ} (hi : 3 ≤ i)
    (hi' : i ≤ 4) : (pairGains F L i).card ≤ m * (2 ^ r * L) * n ^ (r - 2) := by
  have h1 : (pairSets F L i).card ≤ m * n * n ^ (i - 2) := by
    have : pairSets F L i ⊆ (prs (richG F L)).biUnion fun P => (univ.powersetCard i).filter (P ⊆ ·) := by
      intro S hS
      obtain ⟨hS, P, hP, hPS⟩ := mem_filter.mp hS
      exact mem_biUnion.mpr ⟨P, hP, mem_filter.mpr ⟨hS, hPS⟩⟩
    refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ (n ^ (i - 2)) ?_).trans
      (Nat.mul_le_mul_right _ hG))
    intro P hP
    have := card_super (r := i) P (by rw [prs_card_two hP]; omega)
    rwa [prs_card_two hP] at this
  have h2 := card_gain (cover_card F L) (pairSets F L i) (pairGains F L i) (s := 1) (fun S hS =>
    (mem_powersetCard.mp (mem_filter.mp hS).1).2) (fun E h => hr E (mem_filter.mp h).1) (fun E h => (mem_filter.mp h).2)
  rw [Fintype.card_fin, pow_one] at h2
  rcases Nat.eq_or_lt_of_le hi' with rfl | hlt
  · rcases Nat.eq_or_lt_of_le h4 with rfl | h5
    · -- here `S` is the whole member, so no point can be gained
      have : pairGains F L 4 = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro E hE
        obtain ⟨hE, S, -, -, h⟩ := mem_filter.mp hE
        have := card_le_card (cl_subset (c := cover F L) (E := E) (S := S))
        have := hr E hE; omega
      rw [this, card_empty]; exact Nat.zero_le _
    · refine h2.trans ?_
      calc _ ≤ m * n * n ^ (4 - 2) * (2 ^ r * L) * n ^ (r - 4 - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ = m * (2 ^ r * L) * n ^ (1 + 2 + (r - 4 - 1)) := by rw [pow_add, pow_add]; ring
        _ = _ := by rw [show 1 + 2 + (r - 4 - 1) = r - 2 by omega]
  · obtain rfl : i = 3 := by omega
    refine h2.trans ?_
    calc _ ≤ m * n * n ^ (3 - 2) * (2 ^ r * L) * n ^ (r - 3 - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ = m * (2 ^ r * L) * n ^ (1 + 1 + (r - 3 - 1)) := by rw [pow_add, pow_add]; ring
      _ = _ := by rw [show 1 + 1 + (r - 3 - 1) = r - 2 by omega]

omit hp hL hF in
/-- **Spanning stars.** All but few members contain a spanning star of rich pairs. -/
lemma few_starless (h4 : 4 ≤ r) (hG : (prs (richG F L)).card ≤ m * n) :
    (F.filter fun E => ¬ ∃ x ∈ E, ∀ v ∈ E, v ≠ x → Rich F L {x, v}).card ≤
      (2 * (2 ^ r * L) ^ 2 + m * m + 2 * (m * (2 ^ r * L))) * n ^ (r - 2) := by
  have hsub : (F.filter fun E => ¬ ∃ x ∈ E, ∀ v ∈ E, v ≠ x → Rich F L {x, v}) ⊆
      (gains F L 2 2 ∪ gains F L 3 2) ∪ twoPairs F L ∪ (pairGains F L 3 ∪ pairGains F L 4) := by
    intro E hE
    obtain ⟨hE, hno⟩ := mem_filter.mp hE
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨⟨g2, g3⟩, gB⟩, k3, k4⟩ := hcon
    refine hno (rich_spanning_star (c := cover F L) (fun _ => subset_rfl) hE (by rw [hr E hE]; exact h4)
      ?_ ?_ ?_)
    · intro S hS h1 h2
      by_contra h; push Not at h
      have : S.card = 2 ∨ S.card = 3 := by omega
      rcases this with h3 | h3
      · exact g2 (mem_filter.mpr ⟨hE, S, hS, h3, h3 ▸ h⟩)
      · exact g3 (mem_filter.mpr ⟨hE, S, hS, h3, h3 ▸ h⟩)
    · intro x hx y hy u hu v hv hxy huv hxu hxv hyu hyv h1 h2
      refine gB (mem_filter.mpr ⟨hE, {x, y}, pair_mem_prs.mpr ⟨hxy, h1⟩, {u, v},
        pair_mem_prs.mpr ⟨huv, h2⟩, ?_, ?_⟩)
      · simp [hxu, hxv, hyu, hyv, eq_comm]
      · intro z hz; simp only [mem_union, mem_insert, mem_singleton] at hz
        rcases hz with (rfl | rfl) | rfl | rfl <;> assumption
    · intro x hx y hy hxy h1 S hS hxS hyS h3 h4
      by_contra h; push Not at h
      have hSS : S ∈ pairSets F L S.card := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
        {x, y}, pair_mem_prs.mpr ⟨hxy, h1⟩, insert_subset hxS (singleton_subset_iff.mpr hyS)⟩
      have : S.card = 3 ∨ S.card = 4 := by omega
      rcases this with h5 | h5
      · exact k3 (mem_filter.mpr ⟨hE, S, h5 ▸ hSS, hS, by omega⟩)
      · exact k4 (mem_filter.mpr ⟨hE, S, h5 ▸ hSS, hS, by omega⟩)
  have e1 := card_le_card hsub
  have e2 := card_union_le ((gains F L 2 2 ∪ gains F L 3 2) ∪ twoPairs F L) (pairGains F L 3 ∪ pairGains F L 4)
  have e3 := card_union_le (gains F L 2 2 ∪ gains F L 3 2) (twoPairs F L)
  have e4 := card_union_le (gains F L 2 2) (gains F L 3 2)
  have e5 := card_union_le (pairGains F L 3) (pairGains F L 4)
  have e6 := gains_card (L := L) hr 2; have e7 := gains_card (L := L) hr 3
  have e8 := pairGains_card hr h4 hG (i := 3) (by omega) (by omega)
  have e9 := pairGains_card hr h4 hG (i := 4) (by omega) (by omega)
  have e10 := twoPairs_card hr h4 hG
  have : (2 * (2 ^ r * L) ^ 2 + m * m + 2 * (m * (2 ^ r * L))) * n ^ (r - 2) =
    2 * ((2 ^ r * L) ^ 2 * n ^ (r - 2)) + m * m * n ^ (r - 2) +
      2 * (m * (2 ^ r * L) * n ^ (r - 2)) := by ring
  rw [this]; omega

end

end HouWangSharedNeighbors
