import Conjectures.HouWangSharedNeighbors.Lower
import Conjectures.HouWangSharedNeighbors.Triangles

/-!
# Counting the constructions

The number of members of `famOf`, and the two leading terms of the part off `W`.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

section fibre

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of `r`-sets with a given trace. -/
lemma card_trace (K I : Finset V) (hI : I ⊆ K) {r : ℕ} (hr : I.card ≤ r) :
    ((univ.powersetCard r).filter fun X => X ∩ K = I).card =
      (Fintype.card V - K.card).choose (r - I.card) := by
  rw [← card_univ, ← card_sdiff_of_subset (subset_univ K), ← card_powersetCard]
  have hdis : ∀ Y ⊆ univ \ K, Disjoint Y I ∧ (Y ∪ I) ∩ K = I ∧ (Y ∪ I) \ K = Y := by
    intro Y hY
    have h1 : ∀ z ∈ Y, z ∉ K := fun z hz => (mem_sdiff.mp (hY hz)).2
    refine ⟨disjoint_left.mpr fun z hz hz' => h1 z hz (hI hz'), ?_, ?_⟩
    · ext z; simp only [mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_left fun h' => h1 z h' h.2, fun h => ⟨Or.inr h, hI h⟩⟩
    · ext z; simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_right fun h' => h.2 (hI h'), fun h => ⟨Or.inl h, h1 z h⟩⟩
  refine card_bij' (fun X _ => X \ K) (fun Y _ => Y ∪ I) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨h1, h2⟩ := mem_filter.mp hX
    rw [mem_powersetCard] at h1 ⊢
    refine ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, ?_⟩
    have := card_sdiff_add_card_inter X K
    rw [h2, h1.2] at this; omega
  · intro Y hY
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hY
    obtain ⟨a, b, c⟩ := hdis Y h1
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, b⟩
    rw [card_union_of_disjoint a, h2]; omega
  · intro X hX
    have h2 := (mem_filter.mp hX).2
    show X \ K ∪ I = X
    rw [← h2]; exact sdiff_union_inter X K
  · intro Y hY
    exact (hdis Y (mem_powersetCard.mp hY).1).2.2

/-- The number of `r`-sets whose trace belongs to a given family. -/
lemma card_traces (K : Finset V) (𝓘 : Finset (Finset V)) {r : ℕ} (hI : ∀ I ∈ 𝓘, I ⊆ K ∧ I.card ≤ r) :
    ((univ.powersetCard r).filter fun X => X ∩ K ∈ 𝓘).card =
      ∑ I ∈ 𝓘, (Fintype.card V - K.card).choose (r - I.card) := by
  rw [← sum_congr rfl fun I h => card_trace K I (hI I h).1 (hI I h).2, ← card_biUnion]
  · congr 1; ext X; simp only [mem_filter, mem_biUnion]
    exact ⟨fun h => ⟨_, h.2, h.1, rfl⟩, fun ⟨I, h1, h2, h3⟩ => ⟨h2, h3 ▸ h1⟩⟩
  · intro I _ I' _ hne
    rw [Function.onFun, disjoint_left]; intro X h h'
    exact hne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)

/-- The traces of `r`-sets on `S` allowed by `H`. -/
def traces (r : ℕ) (H : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun I => Tr H I ∧ I.card ≤ r

/-- `f_H`, with `x` the number of points outside `S`. -/
def tsum (r x : ℕ) (H : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ I ∈ traces r H S, x.choose (r - I.card)

/-- The allowed three-element traces. -/
def tr3 (H : SimpleGraph V) : Finset (Finset V) := univ.filter fun I => I.card = 3 ∧ Tr H I

lemma Tr.two_le {H : SimpleGraph V} {I : Finset V} (h : Tr H I) : 2 ≤ I.card := by
  obtain ⟨x, hx⟩ := h.1; obtain ⟨y, hy, hxy⟩ := h.2 x hx
  rw [← card_pair hxy.ne]
  exact card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))

lemma tr_card_two {H : SimpleGraph V} {I : Finset V} : (I.card = 2 ∧ Tr H I) ↔ I ∈ prs H := by
  constructor
  · rintro ⟨h2, h⟩
    obtain ⟨x, hx⟩ := h.1; obtain ⟨y, hy, hxy⟩ := h.2 x hx
    refine mem_prs.mpr ⟨x, y, hxy, (eq_of_subset_of_card_le
      (insert_subset hx (singleton_subset_iff.mpr hy)) ?_).symm⟩
    rw [card_pair hxy.ne]; exact h2.le
  · intro h
    refine ⟨prs_card_two h, ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := mem_prs.mp h
    refine ⟨⟨x, by simp⟩, fun z hz => ?_⟩
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [⟨y, by simp, hxy⟩, ⟨x, by simp, hxy.symm⟩]

/-- The two leading terms of `tsum`. -/
lemma tsum_expand {r x : ℕ} (hr : 4 ≤ r) (hx : 1 ≤ x) {H : SimpleGraph V} {S : Finset V}
    (hS : ∀ a b, H.Adj a b → a ∈ S) :
    (prs H).card * x.choose (r - 2) + (tr3 H).card * x.choose (r - 3) ≤ tsum r x H S ∧
    tsum r x H S ≤ (prs H).card * x.choose (r - 2) + (tr3 H).card * x.choose (r - 3) +
      2 ^ S.card * x ^ (r - 4) := by
  have hTS : ∀ I, Tr H I → I ⊆ S := fun I h z hz => by
    obtain ⟨y, -, h⟩ := h.2 z hz; exact hS _ _ h
  have h1 : traces r H S = prs H ∪ (tr3 H ∪ (traces r H S).filter fun I => 4 ≤ I.card) := by
    ext I
    rw [mem_union, mem_union, ← tr_card_two]
    simp only [traces, tr3, mem_filter, mem_powerset, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := h2.two_le
      by_cases a : I.card = 2
      · exact Or.inl ⟨a, h2⟩
      by_cases b : I.card = 3
      · exact Or.inr (Or.inl ⟨b, h2⟩)
      · exact Or.inr (Or.inr ⟨⟨h1, h2, h3⟩, by omega⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩)
      exacts [⟨hTS I h2, h2, by omega⟩, ⟨hTS I h2, h2, by omega⟩, h1]
  have h2 : tsum r x H S = (prs H).card * x.choose (r - 2) + ((tr3 H).card * x.choose (r - 3) +
      ∑ I ∈ (traces r H S).filter fun I => 4 ≤ I.card, x.choose (r - I.card)) := by
    rw [tsum, h1, sum_union, sum_union]
    · rw [← h1]
      congr 1
      · rw [sum_congr rfl fun I hI => by rw [prs_card_two hI], sum_const, smul_eq_mul]
      · congr 1
        rw [sum_congr rfl fun I hI => by rw [(mem_filter.mp hI).2.1], sum_const, smul_eq_mul]
    · rw [disjoint_left]; intro I h h'
      have := (mem_filter.mp h).2.1; have := (mem_filter.mp h').2; omega
    · rw [disjoint_left]; intro I h h'
      have := prs_card_two h
      rcases mem_union.mp h' with h' | h'
      · have := (mem_filter.mp h').2.1; omega
      · have := (mem_filter.mp h').2; omega
  have h3 : ∑ I ∈ (traces r H S).filter fun I => 4 ≤ I.card, x.choose (r - I.card) ≤
      2 ^ S.card * x ^ (r - 4) := by
    refine (sum_le_card_nsmul _ _ (x ^ (r - 4)) fun I hI => ?_).trans ?_
    · exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hx (by
        have := (mem_filter.mp hI).2; omega))
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ (((card_filter_le _ _).trans (card_filter_le _ _)).trans ?_)
      rw [card_powerset]
  rw [h2]; constructor <;> omega

/-- Counting pairs of adjacent edges. -/
lemma sum_choose_deg (H : SimpleGraph V) :
    ∑ v, (nb H v).card.choose 2 = (tr3 H).card + 2 * (tri H).card := by
  have h1 : ∀ v, (nb H v).card.choose 2 =
      ((tr3 H).filter fun I => v ∈ I ∧ ∀ w ∈ I, w ≠ v → H.Adj v w).card := by
    intro v
    rw [← card_powersetCard]
    refine card_bij' (fun P _ => insert v P) (fun I _ => I.erase v) ?_ ?_ ?_ ?_
    · intro P hP
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp hP
      have hv : v ∉ P := fun h => (mem_nb.mp (h1 h)).ne rfl
      have had : ∀ w ∈ P, H.Adj v w := fun w hw => mem_nb.mp (h1 hw)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ⟨v, by simp⟩, fun x hx => ?_⟩,
        by simp, fun w hw hne => had w ((mem_insert.mp hw).resolve_left hne)⟩
      · rw [card_insert_of_notMem hv, h2]
      · rcases mem_insert.mp hx with rfl | hx
        · obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < P.card)
          exact ⟨w, mem_insert_of_mem hw, had w hw⟩
        · exact ⟨v, by simp, (had x hx).symm⟩
    · intro I hI
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hI
      refine mem_powersetCard.mpr ⟨fun w hw => mem_nb.mpr (h3 w (mem_of_mem_erase hw)
        (ne_of_mem_erase hw)), ?_⟩
      rw [card_erase_of_mem h2, (mem_filter.mp h1).2.1]
    · intro P hP
      have hv : v ∉ P := fun h => (mem_nb.mp ((mem_powersetCard.mp hP).1 h)).ne rfl
      exact erase_insert hv
    · intro I hI
      exact insert_erase (mem_filter.mp hI).2.1
  rw [sum_congr rfl fun v _ => h1 v]
  have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
    (t := tr3 H) (fun v I => v ∈ I ∧ ∀ w ∈ I, w ≠ v → H.Adj v w)
  simp only [bipartiteAbove, bipartiteBelow] at h2
  rw [h2]
  have h3 : tri H = (tr3 H).filter (· ∈ tri H) := by
    ext I; rw [mem_filter]
    refine ⟨fun h => ⟨mem_filter.mpr ⟨mem_univ _, (mem_tri.mp h).1, ?_⟩, h⟩, fun h => h.2⟩
    obtain ⟨h3, had⟩ := mem_tri.mp h
    refine ⟨card_pos.mp (by omega), fun x hx => ?_⟩
    obtain ⟨y, hy, hne⟩ := exists_mem_ne (by omega : 1 < I.card) x
    exact ⟨y, hy, had x hx y hy hne.symm⟩
  rw [h3, card_filter, mul_sum, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun I hI => ?_
  obtain ⟨-, hc, hne, hT⟩ := mem_filter.mp hI
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hc
  have ta := hT a (by simp); have tb := hT b (by simp); have tc := hT c (by simp)
  simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, SimpleGraph.irrefl,
    false_or, or_false] at ta tb tc
  have e1 := H.adj_comm b a; have e2 := H.adj_comm c a; have e3 := H.adj_comm c b
  have pa : (∀ w ∈ ({a, b, c} : Finset V), w ≠ a → H.Adj a w) ↔ H.Adj a b ∧ H.Adj a c := by
    simp [Ne.symm hab, Ne.symm hac]
  have pb : (∀ w ∈ ({a, b, c} : Finset V), w ≠ b → H.Adj b w) ↔ H.Adj a b ∧ H.Adj b c := by
    simp [hab, Ne.symm hbc, e1]
  have pc : (∀ w ∈ ({a, b, c} : Finset V), w ≠ c → H.Adj c w) ↔ H.Adj a c ∧ H.Adj b c := by
    simp [hac, hbc, e2, e3]
  have ht : ({a, b, c} : Finset V) ∈ tri H ↔ H.Adj a b ∧ H.Adj a c ∧ H.Adj b c := by
    rw [mem_tri]
    refine ⟨fun h => ⟨h.2 a (by simp) b (by simp) hab, h.2 a (by simp) c (by simp) hac,
      h.2 b (by simp) c (by simp) hbc⟩, fun ⟨h1, h2, h3⟩ => ⟨hc, fun x hx y hy hxy => ?_⟩⟩
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [absurd rfl hxy, h1, h2, h1.symm, absurd rfl hxy, h3, h2.symm, h3.symm, absurd rfl hxy]
  have hf : (univ.filter fun v => v ∈ ({a, b, c} : Finset V) ∧
      ∀ w ∈ ({a, b, c} : Finset V), w ≠ v → H.Adj v w).card =
      (if H.Adj a b ∧ H.Adj a c then 1 else 0) + ((if H.Adj a b ∧ H.Adj b c then 1 else 0) +
        if H.Adj a c ∧ H.Adj b c then 1 else 0) := by
    rw [← filter_filter, filter_univ_mem, card_filter, sum_insert (by simp [hab, hac]),
      sum_insert (by simp [hbc]), sum_singleton]
    simp only [pa, pb, pc]
  rw [hf]
  simp only [ht]
  rw [e1] at tb; rw [e2, e3] at tc
  clear hf ht pa pb pc e1 e2 e3 hT hne hc hI h1 h2 h3
  by_cases x1 : H.Adj a b <;> by_cases x2 : H.Adj a c <;> by_cases x3 : H.Adj b c <;>
    first
      | (simp [x1, x2, x3]; done)
      | (exfalso; tauto)

end fibre

section fam

variable {n r : ℕ} {W S : Finset (Fin n)} {H : SimpleGraph (Fin n)} {J : Finset (Finset (Fin n))}

/-- The members off `W`. -/
def offFam (r : ℕ) (W S : Finset (Fin n)) (H : SimpleGraph (Fin n)) : Family n :=
  (univ.powersetCard r).filter fun X => Disjoint X W ∧ Tr H (X ∩ S)

/-- The omitted sets that meet `W`. -/
def omitted (r : ℕ) (W S : Finset (Fin n)) (J : Finset (Finset (Fin n))) : Family n :=
  (univ.powersetCard r).filter fun X => (X ∩ W).card = 2 ∧ X ∩ W ∉ J ∧ Disjoint X S

lemma offFam_card (hWS : Disjoint W S) :
    (offFam r W S H).card = tsum r (n - W.card - S.card) H S := by
  have h := card_traces (W ∪ S) (traces r H S) (r := r) (fun I hI => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hI
    exact ⟨(mem_powerset.mp h1).trans subset_union_right, h3⟩)
  rw [card_union_of_disjoint hWS, Fintype.card_fin, ← Nat.sub_sub] at h
  rw [tsum, ← h]
  congr 1; ext X
  simp only [offFam, mem_filter, traces, mem_powerset]
  refine and_congr_right fun hX => ?_
  have hc := (mem_powersetCard.mp hX).2
  constructor
  · rintro ⟨h1, h2⟩
    have : X ∩ (W ∪ S) = X ∩ S := by
      rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp h1, empty_union]
    rw [this]; exact ⟨inter_subset_right, h2, hc ▸ card_le_card inter_subset_left⟩
  · rintro ⟨h1, h2, -⟩
    have hd : Disjoint X W := disjoint_left.mpr fun z hz hz' =>
      disjoint_left.mp hWS hz' (h1 (mem_inter.mpr ⟨hz, mem_union_left _ hz'⟩))
    refine ⟨hd, ?_⟩
    rwa [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp hd, empty_union] at h2

lemma omitted_card (hr : 2 ≤ r) (hWS : Disjoint W S) (hJ : J ⊆ W.powersetCard 2) :
    (omitted r W S J).card = (W.card.choose 2 - J.card) * (n - W.card - S.card).choose (r - 2) := by
  have h := card_traces (W ∪ S) (W.powersetCard 2 \ J) (r := r) (fun I hI => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp (mem_sdiff.mp hI).1
    exact ⟨h1.trans subset_union_left, by omega⟩)
  rw [card_union_of_disjoint hWS, Fintype.card_fin, ← Nat.sub_sub,
    sum_congr rfl fun I hI => by rw [(mem_powersetCard.mp (mem_sdiff.mp hI).1).2], sum_const,
    smul_eq_mul, card_sdiff_of_subset hJ, card_powersetCard] at h
  rw [← h]
  congr 1; ext X
  simp only [omitted, mem_filter, mem_sdiff, mem_powersetCard]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    have : X ∩ (W ∪ S) = X ∩ W := by
      rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp h3, union_empty]
    rw [this]; exact ⟨⟨inter_subset_right, h1⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hd : Disjoint X S := disjoint_left.mpr fun z hz hz' =>
      disjoint_left.mp hWS (h1 (mem_inter.mpr ⟨hz, mem_union_right _ hz'⟩)) hz'
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp hd, union_empty] at h2 h3
    exact ⟨h2, h3, hd⟩

/-- The `r`-sets meeting `W`. -/
def meet (r : ℕ) (W : Finset (Fin n)) : Family n :=
  (univ.powersetCard r).filter fun X => ¬ Disjoint X W

lemma meet_card : (meet r W).card = n.choose r - (n - W.card).choose r := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).powersetCard r)
    (fun X => Disjoint X W)
  have h2 : ((univ.powersetCard r).filter fun X => Disjoint X W) = (univ \ W).powersetCard r := by
    ext X; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨fun h => ⟨fun z hz => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp h.2 hz⟩, h.1⟩,
      fun h => ⟨h.2, disjoint_left.mpr fun z hz => (mem_sdiff.mp (h.1 hz)).2⟩⟩
  rw [h2, card_powersetCard, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin] at h1
  rw [meet]; omega

lemma omitted_subset : omitted r W S J ⊆ meet r W := by
  intro X hX
  obtain ⟨h1, h2, -, -⟩ := mem_filter.mp hX
  refine mem_filter.mpr ⟨h1, fun hd => ?_⟩
  rw [disjoint_iff_inter_eq_empty.mp hd] at h2; simp at h2

lemma famOf_eq : famOf r W S H J = offFam r W S H ∪ (meet r W \ omitted r W S J) := by
  ext X
  simp only [famOf, offFam, meet, omitted, mem_union, mem_sdiff, mem_filter]
  by_cases h : Disjoint X W
  · simp [h]
  · simp only [h, ite_false, false_and, and_false, not_false_eq_true, and_true, false_or]
    tauto

/-- **The size of a construction.** -/
lemma famOf_card (hr : 2 ≤ r) (hWS : Disjoint W S) (hJ : J ⊆ W.powersetCard 2) :
    (famOf r W S H J).card = n.choose r - (n - W.card).choose r +
      tsum r (n - W.card - S.card) H S -
        (W.card.choose 2 - J.card) * (n - W.card - S.card).choose (r - 2) := by
  have hd : Disjoint (offFam r W S H) (meet r W \ omitted r W S J) := by
    rw [disjoint_left]; intro X h h'
    exact (mem_filter.mp (mem_sdiff.mp h').1).2 (mem_filter.mp h).2.1
  rw [famOf_eq, card_union_of_disjoint hd, card_sdiff_of_subset omitted_subset, offFam_card hWS,
    ← omitted_card hr hWS hJ, ← meet_card]
  have := card_le_card (omitted_subset (r := r) (W := W) (S := S) (J := J))
  omega

lemma omitted_le (hr : 2 ≤ r) (hWS : Disjoint W S) (hJ : J ⊆ W.powersetCard 2) :
    (W.card.choose 2 - J.card) * (n - W.card - S.card).choose (r - 2) ≤
      n.choose r - (n - W.card).choose r := by
  rw [← omitted_card hr hWS hJ, ← meet_card]; exact card_le_card omitted_subset

end fam

end

end HouWangSharedNeighbors
