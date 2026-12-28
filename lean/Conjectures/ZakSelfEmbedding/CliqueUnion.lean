import Conjectures.ZakSelfEmbedding.Size
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# The two exceptional graphs, and unions of complete graphs

`not_selfPacks_of_isException` proves that `2K₄ ∪ 3K₁` and `3K₄ ∪ 2K₁` do not embed in their
complements.  `cliqueUnion_classification` proves that they are the only graphs with complete
components which satisfy the edge bound and do not embed in their complements.  The proof contains
the sufficiency direction of the Gale–Ryser theorem in the symmetric case (`exists_rows`).
-/

open Finset

namespace ZakSelfEmbedding

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-! ## The exceptions do not pack -/

/-- Each image of a `K₄` meets each `K₄` at most once, so the images need many isolated vertices. -/
lemma k4s_bound {r n : ℕ} (hn : 4 * r ≤ n) (h : SelfPacks (k4s r n)) : 8 * r ≤ r ^ 2 + n := by
  obtain ⟨f, hf⟩ := h
  set A : Finset (Fin n) := univ.filter (fun x => x.val / 4 < r) with hA
  have hAc : A.card = 4 * r := by
    have : A = (univ : Finset (Fin (4 * r))).map (Fin.castLEEmb hn) := by
      ext x
      simp only [hA, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hx; exact ⟨⟨x.val, by omega⟩, rfl⟩
      · rintro ⟨y, rfl⟩; have := y.2; simp only [Fin.castLEEmb_apply, Fin.val_castLE]; omega
    rw [this, card_map, card_univ, Fintype.card_fin]
  have h1 : (A.filter (fun x => f x ∈ A)).card ≤ (range r ×ˢ range r).card := by
    refine card_le_card_of_injOn (fun x => (x.val / 4, (f x).val / 4)) ?_ ?_
    · intro x hx
      simp only [hA, mem_coe, mem_filter, mem_univ, true_and] at hx
      simpa using hx
    · intro x hx y hy hxy
      simp only [hA, mem_coe, mem_filter, mem_univ, true_and] at hx hy
      simp only [Prod.mk.injEq] at hxy
      by_contra hne
      exact hf x y ⟨hne, hxy.1, hx.1⟩ ⟨fun e => hne (f.injective e), hxy.2, hx.2⟩
  have h2 : (A.filter (fun x => f x ∉ A)).card ≤ Aᶜ.card := by
    refine card_le_card_of_injOn f ?_ f.injective.injOn
    intro x hx
    simp only [mem_coe, mem_filter] at hx
    simpa using hx.2
  have h3 := card_filter_add_card_filter_not (s := A) (fun x => f x ∈ A)
  rw [card_product, card_range] at h1
  rw [card_compl, Fintype.card_fin] at h2
  rw [hAc] at h2 h3
  have : r ^ 2 = r * r := by ring
  omega

omit [Fintype V] in
/-- The two exceptional graphs do not embed in their complements. -/
theorem not_selfPacks_of_isException {F : SimpleGraph V} (h : IsException F) : ¬ SelfPacks F := by
  rintro hF
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have := k4s_bound (by norm_num) (SelfPacks.of_iso e.symm hF); omega
  · have := k4s_bound (by norm_num) (SelfPacks.of_iso e.symm hF); omega

/-- `2K₄ ∪ 3K₁` has order 11, 12 edges and maximum degree 3. -/
theorem k4s_two : (k4s 2 11).edgeFinset.card = 12 ∧ (k4s 2 11).maxDegree = 3 := by
  decide +kernel

/-- `3K₄ ∪ 2K₁` has order 14, 18 edges and maximum degree 3. -/
theorem k4s_three : (k4s 3 14).edgeFinset.card = 18 ∧ (k4s 3 14).maxDegree = 3 := by
  decide +kernel

/-! ## Gale–Ryser, sufficiency for equal row and column sums -/

/-- The number of ones in the first `p` columns. -/
def cols (t : ℕ) (R : ℕ → Finset ℕ) (p : ℕ) : ℕ := ∑ i ∈ range t, (R i ∩ range p).card

lemma cols_succ (t : ℕ) (R : ℕ → Finset ℕ) (p : ℕ) :
    cols t R (p + 1) = cols t R p + ((range t).filter (fun i => p ∈ R i)).card := by
  rw [cols, cols, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [range_add_one]
  split_ifs with h
  · rw [inter_insert_of_mem h, card_insert_of_notMem (by simp)]
  · rw [inter_insert_of_notMem h, add_zero]

/-- **Gale–Ryser**, sufficiency in the symmetric case: a zero-one matrix, given by its rows, with
row sums and column sums `a`. -/
lemma exists_rows {t : ℕ} {a : ℕ → ℕ} (ha : Antitone a)
    (h : ∀ p, ∑ j ∈ range p, a j ≤ ∑ i ∈ range t, min p (a i)) :
    ∃ R : ℕ → Finset ℕ, (∀ i ∈ range t, R i ⊆ range t ∧ (R i).card = a i) ∧
      ∀ j < t, ((range t).filter (fun i => j ∈ R i)).card = a j := by
  have hat : ∀ i, a i ≤ t := fun i => by
    have h1 := h 1
    rw [sum_range_one] at h1
    refine (ha (Nat.zero_le i)).trans (h1.trans ?_)
    refine (sum_le_card_nsmul (range t) _ 1 fun i _ => min_le_left _ _).trans (by simp)
  set P : (ℕ → Finset ℕ) → Prop := fun R => (∀ i ∈ range t, R i ⊆ range t ∧ (R i).card = a i) ∧
      ∀ p, ∑ j ∈ range p, a j ≤ cols t R p with hP
  have h0 : ∃ R, P R := by
    refine ⟨fun i => range (a i), fun i _ => ⟨range_subset_range.mpr (hat i), card_range _⟩,
      fun p => (h p).trans_eq ?_⟩
    refine sum_congr rfl fun i _ => ?_
    have : range (a i) ∩ range p = range (min p (a i)) := by ext; simp [and_comm]
    rw [this, card_range]
  obtain ⟨R, hR⟩ := h0
  induction hk : ∑ p ∈ range t, cols t R p using Nat.strong_induction_on generalizing R with
  | _ k ih =>
  obtain ⟨hR1, hR2⟩ := hR
  have htot : cols t R t = ∑ j ∈ range t, a j :=
    sum_congr rfl fun i hi => by rw [inter_eq_left.mpr (hR1 i hi).1, (hR1 i hi).2]
  by_cases hc : ∀ p ≤ t, cols t R p = ∑ j ∈ range p, a j
  · refine ⟨R, hR1, fun j hj => ?_⟩
    have h1 := hc (j + 1) hj
    rw [cols_succ, hc j hj.le, sum_range_succ] at h1
    omega
  push Not at hc
  obtain ⟨p, hpt, hp⟩ := hc
  have hp0 : 0 < p := Nat.pos_of_ne_zero fun e => hp (by simp [e, cols])
  -- the last column before `p` at which the partial sums agree
  obtain ⟨i, hip, hi, himax⟩ : ∃ i < p, cols t R i = ∑ j ∈ range i, a j ∧
      ∀ q, i < q → q ≤ p → cols t R q ≠ ∑ j ∈ range q, a j := by
    set S := (range p).filter (fun i => cols t R i = ∑ j ∈ range i, a j) with hS
    have hne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hp0, by simp [cols]⟩⟩
    have h1 := S.max'_mem hne
    refine ⟨S.max' hne, by simpa using (mem_filter.mp h1).1, (mem_filter.mp h1).2, ?_⟩
    intro q hq hqp he
    rcases hqp.eq_or_lt with rfl | hlt
    · exact hp he
    · exact absurd (S.le_max' q (mem_filter.mpr ⟨mem_range.mpr hlt, he⟩)) (by omega)
  have hex : ∃ q, p < q ∧ cols t R q = ∑ j ∈ range q, a j :=
    ⟨t, lt_of_le_of_ne hpt fun e => hp (e ▸ htot), htot⟩
  obtain ⟨hpj, hj⟩ := Nat.find_spec hex
  have hjmin := fun q => Nat.find_min (H := hex) (m := q)
  have hjt : Nat.find hex ≤ t :=
    Nat.find_min' hex ⟨lt_of_le_of_ne hpt fun e => hp (e ▸ htot), htot⟩
  obtain ⟨j, hje⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hje] at hpj hj hjmin hjt
  have hgap : ∀ q, i < q → q ≤ j → ∑ l ∈ range q, a l < cols t R q := by
    intro q h1 h2
    refine lt_of_le_of_ne (hR2 q) (Ne.symm ?_)
    rcases le_or_gt q p with h3 | h3
    · exact himax q h1 h3
    · exact fun e => hjmin q (by omega) ⟨h3, e⟩
  have c1 := cols_succ t R i
  have c2 := cols_succ t R j
  have g1 := hgap (i + 1) (by omega) (by omega)
  have g2 := hgap j (by omega) le_rfl
  rw [sum_range_succ] at g1 hj
  have haij := ha (show i ≤ j by omega)
  obtain ⟨r, hr1, hr2⟩ : ∃ r ∈ (range t).filter (fun l => i ∈ R l),
      r ∉ (range t).filter (fun l => j ∈ R l) := by
    refine not_subset.mp fun hsub => ?_
    have := card_le_card hsub
    omega
  rw [mem_filter] at hr1 hr2
  have hjr : j ∉ R r := fun e => hr2 ⟨hr1.1, e⟩
  set R' : ℕ → Finset ℕ := Function.update R r (insert j ((R r).erase i)) with hR'
  have hcols : ∀ q, cols t R' q + (if i < q ∧ q ≤ j then 1 else 0) = cols t R q := by
    intro q
    rw [cols, cols, ← add_sum_erase _ _ hr1.1, ← add_sum_erase _ _ hr1.1]
    have e1 : ∑ l ∈ (range t).erase r, (R' l ∩ range q).card =
        ∑ l ∈ (range t).erase r, (R l ∩ range q).card :=
      sum_congr rfl fun l hl => by rw [hR', Function.update_of_ne (ne_of_mem_erase hl)]
    have e2 : (R' r ∩ range q).card + (if i < q ∧ q ≤ j then 1 else 0) =
        (R r ∩ range q).card := by
      rw [hR', Function.update_self]
      have e3 : ((R r).erase i ∩ range q).card + (if i < q then 1 else 0) =
          (R r ∩ range q).card := by
        rw [erase_inter]
        split_ifs with h
        · rw [card_erase_add_one (by simp [hr1.2, h])]
        · rw [erase_eq_of_notMem (by simp [h]), add_zero]
      by_cases hjq : j < q
      · rw [insert_inter_of_mem (by simpa using hjq),
          card_insert_of_notMem (by simp [hjr])]
        rw [ite_eq_left (by omega)] at e3
        rw [ite_eq_right (by omega)]
        exact e3
      · rw [insert_inter_of_notMem (by simpa using hjq)]
        by_cases hiq : i < q
        · rw [ite_eq_left (by omega)]; rwa [ite_eq_left hiq] at e3
        · rw [ite_eq_right (by omega)]; rwa [ite_eq_right hiq] at e3
    rw [e1]
    omega
  refine ih (∑ q ∈ range t, cols t R' q) ?_ R' ⟨?_, ?_⟩ rfl
  · rw [← hk]
    refine sum_lt_sum (fun q _ => by have := hcols q; omega)
      ⟨j, mem_range.mpr (by omega), ?_⟩
    have := hcols j
    rw [ite_eq_left ⟨by omega, le_rfl⟩] at this
    omega
  · intro l hl
    by_cases hlr : l = r
    · subst hlr
      rw [hR', Function.update_self]
      refine ⟨insert_subset (mem_range.mpr (by omega))
        ((erase_subset _ _).trans (hR1 l hl).1), ?_⟩
      rw [card_insert_of_notMem (by simp [hjr]), card_erase_add_one hr1.2]
      exact (hR1 l hl).2
    · rw [hR', Function.update_of_ne hlr]
      exact hR1 l hl
  · intro q
    have h1 := hcols q
    have h2 := hR2 q
    split_ifs at h1 with h3
    · have := hgap q h3.1 h3.2; omega
    · omega

/-! ## Packing a union of complete graphs -/

/-- A listing of the components of a union of complete graphs by nonincreasing order. -/
structure Listing (F : SimpleGraph V) (t : ℕ) (a : ℕ → ℕ) (κ : V → ℕ) : Prop where
  adj : ∀ x y, F.Adj x y ↔ x ≠ y ∧ κ x = κ y
  anti : Antitone a
  card : ∀ i, (univ.filter (fun x => κ x = i)).card = a i
  pos : ∀ i, 0 < a i ↔ i < t

lemma exists_listing (F : SimpleGraph V) (hF : ∀ x y, F.Reachable x y → x ≠ y → F.Adj x y) :
    ∃ t a κ, Listing F t a κ := by
  set C := F.ConnectedComponent
  set e := Fintype.equivFin C
  set b : Fin (Fintype.card C) → ℕ := fun i =>
    (univ.filter (fun x => e (F.connectedComponentMk x) = i)).card with hb
  set σ := Tuple.sort (fun i => OrderDual.toDual (b i))
  have hσ : Monotone ((fun i => OrderDual.toDual (b i)) ∘ σ) := Tuple.monotone_sort _
  set κ : V → ℕ := fun x => (σ.symm (e (F.connectedComponentMk x))).val with hκ
  have hcard : ∀ i : Fin (Fintype.card C), (univ.filter (fun x => κ x = i.val)).card = b (σ i) := by
    intro i
    rw [hb]
    refine congrArg card (filter_congr fun x _ => ?_)
    rw [hκ, Fin.val_inj, Equiv.symm_apply_eq]
  have hpos : ∀ i, 0 < (univ.filter (fun x => κ x = i)).card ↔ i < Fintype.card C := by
    intro i
    rw [card_pos]
    constructor
    · rintro ⟨x, hx⟩
      rw [← (mem_filter.mp hx).2]
      exact Fin.is_lt _
    · intro hi
      obtain ⟨x, hx⟩ := (e.symm (σ ⟨i, hi⟩)).exists_rep
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hx' : F.connectedComponentMk x = e.symm (σ ⟨i, hi⟩) := hx
      simp [hκ, hx']
  refine ⟨Fintype.card C, fun i => (univ.filter (fun x => κ x = i)).card, κ, ?_, ?_,
    fun i => rfl, hpos⟩
  · intro x y
    have : κ x = κ y ↔ F.Reachable x y := by
      rw [hκ, Fin.val_inj, σ.symm.apply_eq_iff_eq, e.apply_eq_iff_eq, ConnectedComponent.eq]
    rw [this]
    exact ⟨fun h => ⟨h.ne, h.reachable⟩, fun h => hF x y h.2 h.1⟩
  · intro i j hij
    by_cases hj : j < Fintype.card C
    · have h1 := hcard ⟨j, hj⟩
      have h2 := hcard ⟨i, by omega⟩
      have h3 : b (σ ⟨j, hj⟩) ≤ b (σ ⟨i, by omega⟩) := hσ (Fin.mk_le_mk.mpr hij)
      dsimp only at h1 h2 ⊢
      omega
    · have := mt (hpos j).mp hj
      dsimp only
      omega

/-- Equal fibre sizes give a bijection which respects the labels. -/
lemma exists_equiv_of_fibres {W : Type*} [Fintype W] (g : V → ℕ) (k : W → ℕ)
    (h : ∀ i, (univ.filter (fun x => g x = i)).card = (univ.filter (fun x => k x = i)).card) :
    ∃ f : V ≃ W, ∀ x, k (f x) = g x := by
  have : ∀ i, Nonempty ({x // g x = i} ≃ {x // k x = i}) := fun i => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    exact h i
  exact ⟨Equiv.ofFiberEquiv fun i => (this i).some, Equiv.ofFiberEquiv_map _⟩

lemma Listing.sum {F : SimpleGraph V} {t : ℕ} {a : ℕ → ℕ} {κ : V → ℕ} (L : Listing F t a κ)
    (g : ℕ → ℕ) : ∑ x, g (κ x) = ∑ i ∈ range t, a i * g i := by
  have hm : ∀ x ∈ (univ : Finset V), κ x ∈ range t := fun x _ => by
    rw [mem_range, ← L.pos, ← L.card, card_pos]
    exact ⟨x, by simp⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, L.card, smul_eq_mul]

lemma Listing.degree {F : SimpleGraph V} {t : ℕ} {a : ℕ → ℕ} {κ : V → ℕ} (L : Listing F t a κ)
    (x : V) : F.degree x = a (κ x) - 1 := by
  rw [← L.card, ← card_neighborFinset_eq_degree, ← card_erase_of_mem (a := x) (by simp)]
  congr 1
  ext y
  rw [mem_neighborFinset, L.adj]
  simp only [mem_erase, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- The Gale–Ryser inequalities give a packing. -/
lemma Listing.packs {F : SimpleGraph V} {t : ℕ} {a : ℕ → ℕ} {κ : V → ℕ} (L : Listing F t a κ)
    (h : ∀ p, ∑ j ∈ range p, a j ≤ ∑ i ∈ range t, min p (a i)) : SelfPacks F := by
  obtain ⟨R, hR1, hR2⟩ := exists_rows L.anti h
  have hκ : ∀ x, κ x ∈ range t := fun x => by
    rw [mem_range, ← L.pos, ← L.card, card_pos]
    exact ⟨x, by simp⟩
  have hc : ∀ i : ℕ, i ∈ range t → Nonempty ({x // κ x = i} ≃ {j // j ∈ R i}) := fun i hi => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_coe, L.card, (hR1 i hi).2]
  set g : V → ℕ := fun x => ((hc (κ x) (hκ x)).some ⟨x, rfl⟩).val with hg
  have hgR : ∀ x, g x ∈ R (κ x) := fun x => ((hc (κ x) (hκ x)).some ⟨x, rfl⟩).2
  have hgi : ∀ i (hi : i ∈ range t) x (hx : κ x = i), g x = ((hc i hi).some ⟨x, hx⟩).val := by
    rintro i hi x rfl; rfl
  have hinj : ∀ x y, κ x = κ y → g x = g y → x = y := by
    intro x y hxy he
    rw [hgi (κ y) (hκ y) x hxy, hgi (κ y) (hκ y) y rfl] at he
    simpa using he
  obtain ⟨f, hf⟩ := exists_equiv_of_fibres g κ fun j => by
    rw [L.card]
    have h1 : (univ.filter (fun x => g x = j)).card =
        ((range t).filter (fun i => j ∈ R i)).card := by
      refine card_bij (fun x _ => κ x) ?_ ?_ ?_
      · intro x hx
        rw [← (mem_filter.mp hx).2]
        exact mem_filter.mpr ⟨hκ x, hgR x⟩
      · intro x hx y hy hxy
        exact hinj x y hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      · intro i hi
        rw [mem_filter] at hi
        set x := (hc i hi.1).some.symm ⟨j, hi.2⟩ with hx
        refine ⟨x.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, x.2⟩
        rw [hgi i hi.1 x.1 x.2]
        simp [hx]
    rw [h1]
    by_cases hj : j < t
    · exact hR2 j hj
    · have h2 := mt (L.pos j).mp hj
      rw [card_eq_zero.mpr]
      · omega
      · refine filter_eq_empty_iff.mpr fun i hi hji => hj ?_
        simpa using (hR1 i hi).1 hji
  refine ⟨f, fun x y hxy hadj => ?_⟩
  rw [L.adj] at hxy hadj
  rw [hf, hf] at hadj
  exact hxy.1 (hinj x y hxy.2 hadj.2)

/-- Four copies per class and singletons afterwards: the exceptional graphs. -/
lemma Listing.iso {F : SimpleGraph V} {a : ℕ → ℕ} {κ : V → ℕ} {r n : ℕ} (L : Listing F 5 a κ)
    (k : Fin n → ℕ) (hk : ∀ i j, (k4s r n).Adj i j ↔ i ≠ j ∧ k i = k j)
    (hc : ∀ i, a i = (univ.filter (fun x => k x = i)).card) : Nonempty (F ≃g k4s r n) := by
  obtain ⟨f, hf⟩ := exists_equiv_of_fibres κ k fun i => (L.card i).trans (hc i)
  refine ⟨⟨f, fun {x y} => ?_⟩⟩
  rw [hk, L.adj, hf, hf, f.injective.ne_iff]

private lemma quad_up {m k c : ℤ} (h : k ≤ m) (hc : c ≤ 2 * k) :
    k ^ 2 - c * k ≤ m ^ 2 - c * m := by nlinarith

private lemma quad_down {m k c : ℤ} (h : m ≤ k) (hc : 2 * k ≤ c) :
    k ^ 2 - c * k ≤ m ^ 2 - c * m := by nlinarith

/-- The arithmetic of a violated Gale–Ryser inequality. -/
lemma numeric {t n p q : ℕ} {a : ℕ → ℕ} (ha : Antitone a) (hn : ∑ i ∈ range t, a i = n)
    (hE : ∑ i ∈ range t, a i * (a i - 1) + 2 * (a 0 - 1) ≤ 4 * n - 14) (hn7 : 7 ≤ 2 * n)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t)
    (h : n + p * q + 1 ≤ ∑ i ∈ range p, a i + ∑ i ∈ range q, a i) :
    (p = 2 ∨ p = 3) ∧ (∀ i < p, a i = 4) ∧ (∀ i, p ≤ i → i < t → a i ≤ 1) ∧
      n = if p = 2 then 11 else 14 := by
  have hsplit : ∀ g : ℕ → ℤ, ∑ i ∈ range q, g i = ∑ i ∈ range p, g i + ∑ i ∈ Ico p q, g i :=
    fun g => (sum_range_add_sum_Ico g hpq).symm
  have hsplit' : ∀ g : ℕ → ℤ, ∑ i ∈ range t, g i = ∑ i ∈ range q, g i + ∑ i ∈ Ico q t, g i :=
    fun g => (sum_range_add_sum_Ico g hqt).symm
  have hAq : ∑ i ∈ range q, a i ≤ n :=
    hn ▸ sum_le_sum_of_subset (range_subset_range.mpr hqt)
  have ha0 : q + 1 ≤ a 0 := by
    have h1 : ∑ i ∈ range p, a i ≤ p * a 0 := by
      simpa using sum_le_card_nsmul (range p) a (a 0) fun i _ => ha (Nat.zero_le i)
    by_contra hc
    have : p * a 0 ≤ p * q := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsub : ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) ^ 2 - m := fun m => by
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel]; push_cast; ring
  have hE' : ∑ i ∈ range t, ((a i : ℤ) ^ 2 - a i) + 2 * (a 0 : ℤ) + 12 ≤ 4 * n := by
    have h1 : ((∑ i ∈ range t, a i * (a i - 1) : ℕ) : ℤ) =
        ∑ i ∈ range t, ((a i : ℤ) ^ 2 - a i) := by
      rw [Nat.cast_sum]; exact sum_congr rfl fun i _ => hsub _
    rw [← h1]
    omega
  have hz : (n : ℤ) + p * q + 1 ≤ ∑ i ∈ range p, (a i : ℤ) + ∑ i ∈ range q, (a i : ℤ) := by
    exact_mod_cast h
  have hrest : 0 ≤ ∑ i ∈ Ico q t, ((a i : ℤ) ^ 2 - a i) :=
    sum_nonneg fun i _ => by rw [← hsub]; positivity
  have key : ∑ i ∈ range p, ((a i : ℤ) ^ 2 - 9 * a i) + ∑ i ∈ Ico p q, ((a i : ℤ) ^ 2 - 5 * a i)
      + 2 * a 0 + 4 * (p * q) + 16 + ∑ i ∈ Ico q t, ((a i : ℤ) ^ 2 - a i) ≤ 0 := by
    rw [hsplit' , hsplit] at hE'
    rw [hsplit] at hz
    simp only [sum_sub_distrib, ← mul_sum] at hE' hz ⊢
    linarith
  have i1 : ∀ m : ℕ, (-20 : ℤ) ≤ (m : ℤ) ^ 2 - 9 * m := fun m => by
    rcases le_or_gt m 4 with h | h
    · have : (m : ℤ) ≤ 4 := by exact_mod_cast h
      linarith [quad_down (c := 9) this (by norm_num)]
    · have : (5 : ℤ) ≤ m := by exact_mod_cast h
      linarith [quad_up (c := 9) this (by norm_num)]
  have i2 : ∀ m : ℕ, (-6 : ℤ) ≤ (m : ℤ) ^ 2 - 5 * m := fun m => by
    rcases le_or_gt m 2 with h | h
    · have : (m : ℤ) ≤ 2 := by exact_mod_cast h
      linarith [quad_down (c := 5) this (by norm_num)]
    · have : (3 : ℤ) ≤ m := by exact_mod_cast h
      linarith [quad_up (c := 5) this (by norm_num)]
  have s1 : (p : ℤ) * (-20) ≤ ∑ i ∈ range p, ((a i : ℤ) ^ 2 - 9 * a i) := by
    simpa using card_nsmul_le_sum (range p) (fun i => (a i : ℤ) ^ 2 - 9 * a i) (-20) fun i _ => i1 _
  have s2 : ((q : ℤ) - p) * (-6) ≤ ∑ i ∈ Ico p q, ((a i : ℤ) ^ 2 - 5 * a i) := by
    have := card_nsmul_le_sum (Ico p q) (fun i => (a i : ℤ) ^ 2 - 5 * a i) (-6) fun i _ => i2 _
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hpq] at this
    exact this
  have ha0' : (q : ℤ) + 1 ≤ a 0 := by exact_mod_cast ha0
  have hpq' : (p : ℤ) ≤ q := by exact_mod_cast hpq
  have hcase : (p = 2 ∧ q = 2) ∨ (p = 3 ∧ q = 3) := by
    have h1 : (4 * (p : ℤ) - 4) * q - 14 * p + 18 ≤ 0 := by nlinarith
    have hp4 : p < 4 := by
      by_contra hc
      have : (4 : ℤ) ≤ p := by exact_mod_cast not_lt.mp hc
      nlinarith
    interval_cases p <;> push_cast at h1 <;> omega
  have hones : (∑ i ∈ Ico q t, ((a i : ℤ) ^ 2 - a i) ≤ 0) →
      ∀ i, q ≤ i → i < t → a i ≤ 1 := by
    intro h0 i h1 h2
    have h3 := (sum_eq_zero_iff_of_nonneg (s := Ico q t) (f := fun i => (a i : ℤ) ^ 2 - a i)
      (fun i _ => by rw [← hsub]; positivity)).mp (le_antisymm h0 hrest) i
      (mem_Ico.mpr ⟨h1, h2⟩)
    by_contra hc
    have : (2 : ℤ) ≤ a i := by exact_mod_cast not_le.mp hc
    nlinarith
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h10 := ha (show 0 ≤ 1 by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, Ico_self, zero_add, add_zero] at key h hAq
    rw [hsplit' (fun i => (a i : ℤ) ^ 2 - a i)] at hE'
    simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hE'
    have b1 := i1 (a 1)
    have b0 : (-12 : ℤ) ≤ (a 0 : ℤ) ^ 2 - 7 * a 0 := by
      rcases le_or_gt (a 0) 3 with h | h
      · have : (a 0 : ℤ) ≤ 3 := by exact_mod_cast h
        linarith [quad_down (c := 7) this (by norm_num)]
      · have : (4 : ℤ) ≤ a 0 := by exact_mod_cast h
        linarith [quad_up (c := 7) this (by norm_num)]
    push_cast at key
    have c0 : a 0 ≤ 4 := by
      by_contra hc
      have : (5 : ℤ) ≤ a 0 := by exact_mod_cast not_le.mp hc
      linarith [quad_up (c := 7) this (by norm_num)]
    have c1 : 4 ≤ a 1 := by
      by_contra hc
      have : (a 1 : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp hc)
      linarith [quad_down (c := 9) this (by norm_num)]
    have e0 : a 0 = 4 := by omega
    have e1 : a 1 = 4 := by omega
    rw [e0, e1] at key hE' h
    push_cast at key hE'
    refine ⟨Or.inl rfl, fun i hi => by interval_cases i <;> assumption, hones (by linarith), ?_⟩
    rw [ite_eq_left rfl]
    omega
  · have h10 := ha (show 0 ≤ 1 by norm_num)
    have h21 := ha (show 1 ≤ 2 by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, Ico_self, zero_add, add_zero] at key h hAq
    rw [hsplit' (fun i => (a i : ℤ) ^ 2 - a i)] at hE'
    simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hE'
    have b0 := i1 (a 0)
    have b1 := i1 (a 1)
    have b2 := i1 (a 2)
    push_cast at key
    have c0 : a 0 ≤ 4 := by
      by_contra hc
      have : (5 : ℤ) ≤ a 0 := by exact_mod_cast not_le.mp hc
      linarith
    have c2 : 4 ≤ a 2 := by
      by_contra hc
      have : (a 2 : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp hc)
      linarith [quad_down (c := 9) this (by norm_num)]
    have e0 : a 0 = 4 := by omega
    have e1 : a 1 = 4 := by omega
    have e2 : a 2 = 4 := by omega
    rw [e0, e1, e2] at key hE' h
    push_cast at key hE'
    refine ⟨Or.inr rfl, fun i hi => by interval_cases i <;> assumption, hones (by linarith), ?_⟩
    rw [ite_eq_right (by norm_num)]
    omega

/-- **Classification for unions of complete graphs.** Let every component of `F` be complete, and
let `e(F) + Δ(F) ≤ 2n - 7`. Then `F` embeds in its complement unless it is `2K₄ ∪ 3K₁` or
`3K₄ ∪ 2K₁`. -/
theorem cliqueUnion_classification (F : SimpleGraph V)
    (hF : ∀ x y, F.Reachable x y → x ≠ y → F.Adj x y)
    (h : F.edgeFinset.card + F.maxDegree + 7 ≤ 2 * Fintype.card V) :
    SelfPacks F ↔ ¬ IsException F := by
  refine ⟨fun h1 h2 => not_selfPacks_of_isException h2 h1, fun hex => ?_⟩
  obtain ⟨t, a, κ, L⟩ := exists_listing F hF
  by_contra hno
  have hGR : ∃ p, ∑ i ∈ range t, min p (a i) < ∑ j ∈ range p, a j := by
    by_contra hc
    push Not at hc
    exact hno (L.packs hc)
  obtain ⟨p, hp⟩ := hGR
  have hn : ∑ i ∈ range t, a i = Fintype.card V := by
    have := L.sum (fun _ => 1)
    simpa using this.symm
  have hbig : ∀ m, ∑ i ∈ range m, a i ≤ Fintype.card V := by
    intro m
    rw [← hn]
    rcases le_total m t with h1 | h1
    · exact sum_le_sum_of_subset (range_subset_range.mpr h1)
    · refine (sum_subset (range_subset_range.mpr h1) fun i _ hi => ?_).symm.le
      have := mt (L.pos i).mp (by simpa using hi)
      omega
  -- the number of classes of order larger than `p`
  obtain ⟨q, hqt, hq1, hq2⟩ : ∃ q ≤ t, (∀ i < q, p < a i) ∧ ∀ i, q ≤ i → a i ≤ p := by
    have hex : ∃ q, a q ≤ p := ⟨t, by have := mt (L.pos t).mp (lt_irrefl t); omega⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (by have := mt (L.pos t).mp (lt_irrefl t); omega),
      fun i hi => not_le.mp (Nat.find_min hex hi),
        fun i hi => (L.anti hi).trans (Nat.find_spec hex)⟩
  have hmin : ∑ i ∈ range t, min p (a i) + ∑ i ∈ range q, a i = q * p + Fintype.card V := by
    rw [← hn, ← sum_range_add_sum_Ico _ hqt, ← sum_range_add_sum_Ico a hqt]
    have e1 : ∑ i ∈ range q, min p (a i) = q * p := by
      rw [sum_congr rfl fun i hi => min_eq_left (hq1 i (mem_range.mp hi)).le]; simp
    have e2 : ∑ i ∈ Ico q t, min p (a i) = ∑ i ∈ Ico q t, a i :=
      sum_congr rfl fun i hi => min_eq_right (hq2 i (mem_Ico.mp hi).1)
    rw [e1, e2]
    ring
  have hmain : Fintype.card V + p * q + 1 ≤ ∑ i ∈ range p, a i + ∑ i ∈ range q, a i := by
    rw [mul_comm p q]; omega
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun e => by subst e; simp at hp
  have hq0 : 1 ≤ q := Nat.pos_of_ne_zero fun e => by
    subst e
    have := hbig p
    rw [mul_zero, range_zero, sum_empty] at hmain
    omega
  -- extend the list by empty classes when `p` exceeds the number of classes
  have hext : ∀ g : ℕ → ℕ, (∀ i, t ≤ i → g i = 0) →
      ∑ i ∈ range (max t p), g i = ∑ i ∈ range t, g i := fun g hg =>
    (sum_subset (range_subset_range.mpr (le_max_left _ _)) fun i _ hi =>
      hg i (by simpa using hi)).symm
  have hzero : ∀ i, t ≤ i → a i = 0 := fun i hi => by
    have := mt (L.pos i).mp (by omega)
    omega
  have hdeg : ∑ x, F.degree x = ∑ i ∈ range t, a i * (a i - 1) := by
    rw [← L.sum (fun i => a i - 1)]
    exact sum_congr rfl fun x _ => L.degree x
  rw [F.sum_degrees_eq_twice_card_edges] at hdeg
  have hmax : a 0 - 1 ≤ F.maxDegree := by
    have h0 : 0 < a 0 := (L.pos 0).mpr (by omega)
    rw [← L.card, card_pos] at h0
    obtain ⟨x, hx⟩ := h0
    have := F.degree_le_maxDegree x
    rwa [L.degree, (mem_filter.mp hx).2] at this
  have hE : ∑ i ∈ range t, a i * (a i - 1) + 2 * (a 0 - 1) ≤ 4 * Fintype.card V - 14 := by omega
  have hn' := (hext a hzero).trans hn
  rw [← hext (fun i => a i * (a i - 1)) fun i hi => by simp [hzero i hi]] at hE
  obtain ⟨m, hm23, hm4, hm1, hmn⟩ : ∃ m, (m = 2 ∨ m = 3) ∧ (∀ i < m, a i = 4) ∧
      (∀ i, m ≤ i → i < max t p → a i ≤ 1) ∧ Fintype.card V = if m = 2 then 11 else 14 := by
    rcases le_total p q with h1 | h1
    · exact ⟨p, numeric L.anti hn' hE (by omega) hp1 h1 (by omega) hmain⟩
    · exact ⟨q, numeric L.anti hn' hE (by omega) hq0 h1 (by omega) (by rw [mul_comm q p]; omega)⟩
  have hmt : m ≤ t := by
    have := (L.pos (m - 1)).mp (by rw [hm4 _ (by omega)]; norm_num)
    omega
  have hm1' : ∀ i, m ≤ i → i < t → a i = 1 := fun i h1 h2 => by
    have := hm1 i h1 (by omega)
    have := (L.pos i).mpr h2
    omega
  have ht5 : t = 5 := by
    rw [← sum_range_add_sum_Ico _ hmt, sum_congr rfl (fun i hi => hm4 i (mem_range.mp hi)),
      sum_congr rfl (fun i hi => hm1' i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2), hmn] at hn
    simp only [sum_const, card_range, Nat.card_Ico, smul_eq_mul] at hn
    rcases hm23 with rfl | rfl <;> simp at hn <;> omega
  subst ht5
  refine hex ?_
  rcases hm23 with rfl | rfl
  · refine Or.inl (L.iso (fun i => if i.val < 8 then i.val / 4 else i.val - 6) (by decide) ?_)
    intro i
    rcases lt_or_ge i 5 with hi | hi
    · interval_cases i
      · rw [hm4 0 (by norm_num)]; decide
      · rw [hm4 1 (by norm_num)]; decide
      · rw [hm1' 2 (by norm_num) (by norm_num)]; decide
      · rw [hm1' 3 (by norm_num) (by norm_num)]; decide
      · rw [hm1' 4 (by norm_num) (by norm_num)]; decide
    · rw [hzero i hi, eq_comm, card_eq_zero, filter_eq_empty_iff]
      intro x _
      have := x.2
      split_ifs <;> omega
  · refine Or.inr (L.iso (fun i => if i.val < 12 then i.val / 4 else i.val - 9) (by decide) ?_)
    intro i
    rcases lt_or_ge i 5 with hi | hi
    · interval_cases i
      · rw [hm4 0 (by norm_num)]; decide
      · rw [hm4 1 (by norm_num)]; decide
      · rw [hm4 2 (by norm_num)]; decide
      · rw [hm1' 3 (by norm_num) (by norm_num)]; decide
      · rw [hm1' 4 (by norm_num) (by norm_num)]; decide
    · rw [hzero i hi, eq_comm, card_eq_zero, filter_eq_empty_iff]
      intro x _
      have := x.2
      split_ifs <;> omega

end ZakSelfEmbedding
