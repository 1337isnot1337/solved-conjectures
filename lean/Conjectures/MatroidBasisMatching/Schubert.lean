import Conjectures.MatroidBasisMatching.Chains

/-!
# Nonbases of Schubert matroids

For a strictly increasing sequence `s : Fin r → Fin n`, the Schubert matroid of `s` has as bases
the `r`-sets whose increasing enumeration is at least `s` in every coordinate.  Its nonbases of size `r` are
exactly the sets accepted by the tests `({x | x < s i}, i + 1)`, whose cores form a chain.
-/

namespace MatroidBasisMatching

open Finset

variable {n r : ℕ}

/-- The initial segment of the first `m` elements of `Fin n`. -/
def initial (n m : ℕ) : Finset (Fin n) := {x | (x : ℕ) < m}

lemma initial_mono {m m' : ℕ} (h : m ≤ m') : initial n m ⊆ initial n m' := by
  intro x hx
  rw [initial, mem_filter] at *
  exact ⟨hx.1, by omega⟩

/-- `B` is an `r`-set whose increasing enumeration dominates `s`. -/
def Dominates (s : Fin r → Fin n) (B : Finset (Fin n)) : Prop :=
  ∃ h : #B = r, ∀ i, s i ≤ B.orderEmbOfFin h i

/-- The `i`-th element of `B` lies below `m` exactly when `B` has at least `i + 1` elements
below `m`. -/
lemma orderEmb_lt_iff {B : Finset (Fin n)} (h : #B = r) (i : Fin r) (m : ℕ) :
    (B.orderEmbOfFin h i : ℕ) < m ↔ (i : ℕ) + 1 ≤ #(B ∩ initial n m) := by
  have e : #(B ∩ initial n m) = #{j : Fin r | (B.orderEmbOfFin h j : ℕ) < m} := by
    refine (card_nbij (fun j => B.orderEmbOfFin h j) ?_ ?_ ?_).symm
    · intro j hj
      rw [mem_coe, mem_filter] at hj
      rw [mem_coe, mem_inter, initial, mem_filter]
      exact ⟨orderEmbOfFin_mem B h j, mem_univ _, hj.2⟩
    · exact fun a _ b _ hab => (B.orderEmbOfFin h).injective hab
    · intro x hx
      rw [mem_coe, mem_inter, initial, mem_filter] at hx
      have h1 : x ∈ Set.range (B.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hx.1
      obtain ⟨j, rfl⟩ := h1
      exact ⟨j, by simpa using hx.2.2, rfl⟩
  rw [e]
  constructor
  · intro hi
    rw [← Fin.card_Iic i]
    refine card_le_card fun j hj => ?_
    rw [mem_Iic] at hj
    rw [mem_filter]
    have h1 : B.orderEmbOfFin h j ≤ B.orderEmbOfFin h i := (B.orderEmbOfFin h).monotone hj
    exact ⟨mem_univ _, lt_of_le_of_lt h1 hi⟩
  · intro hi
    by_contra hcon
    have h1 : #{j : Fin r | (B.orderEmbOfFin h j : ℕ) < m} ≤ #(Iio i) := by
      refine card_le_card fun j hj => ?_
      rw [mem_filter] at hj
      rw [mem_Iio]
      by_contra hij
      have h2 : B.orderEmbOfFin h i ≤ B.orderEmbOfFin h j :=
        (B.orderEmbOfFin h).monotone (not_lt.1 hij)
      have h3 : (B.orderEmbOfFin h i : ℕ) ≤ B.orderEmbOfFin h j := h2
      omega
    rw [Fin.card_Iio] at h1
    omega

/-- The sets failing to dominate `s` are the union of the tests `({x | x < s i}, i + 1)`. -/
theorem not_dominates_iff (s : Fin r → Fin n) {B : Finset (Fin n)} (hB : #B = r) :
    ¬ Dominates s B ↔ B ∈ unionThr r (fun i : Fin r => initial n (s i)) (fun i => i + 1) := by
  rw [mem_unionThr, Dominates]
  push Not
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h hB
    exact ⟨hB, i, (orderEmb_lt_iff hB i _).1 hi⟩
  · rintro ⟨_, i, hi⟩ h
    exact ⟨i, (orderEmb_lt_iff h i _).2 hi⟩

/-- **Existence of Schubert matroids**: the `r`-sets dominating a strictly increasing sequence are
the bases of a matroid. -/
theorem exists_schubert_matroid (s : Fin r → Fin n) (hs : StrictMono s) :
    ∃ M : Matroid (Fin n), M.eRank = r ∧ ∀ B, B ∈ basisFamily M ↔ Dominates s B := by
  let P : Finset (Fin n) → Prop := fun I => #I ≤ r ∧ ∀ i : Fin r, #(I ∩ initial n (s i)) ≤ i
  have hP : ∀ I : Finset (Fin n), #I = r → (P I ↔ Dominates s I) := by
    intro I hI
    have h1 := not_dominates_iff s hI
    rw [mem_unionThr] at h1
    constructor
    · intro h
      by_contra hc
      obtain ⟨_, i, hi⟩ := h1.1 hc
      have := h.2 i; omega
    · intro h
      refine ⟨hI.le, fun i => ?_⟩
      by_contra hc
      exact (h1.2 ⟨hI, i, by omega⟩) h
  obtain ⟨M, _, hM, hB⟩ := exists_matroid_of_indep P r (by simp [P])
    (fun I J hJ hIJ => ⟨(card_le_card hIJ).trans hJ.1,
      fun i => (card_le_card (inter_subset_inter_right hIJ)).trans (hJ.2 i)⟩)
    (by
      intro I J hI hJ hlt
      by_cases h : ∃ i : Fin r, #(I ∩ initial n (s i)) = i
      · obtain ⟨m, hm, hmax⟩ := exists_max_image
          ({i : Fin r | #(I ∩ initial n (s i)) = i} : Finset (Fin r)) id
          (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simpa using hi⟩)
        have hm' := (mem_filter.1 hm).2
        have h1 : #(I \ initial n (s m)) < #(J \ initial n (s m)) := by
          have a1 := card_sdiff_add_card_inter I (initial n (s m))
          have a2 := card_sdiff_add_card_inter J (initial n (s m))
          have a3 := hJ.2 m
          omega
        obtain ⟨x, hx, hxI⟩ := exists_mem_notMem_of_card_lt_card h1
        rw [mem_sdiff] at hx
        have hxI' : x ∉ I := fun h => hxI (mem_sdiff.2 ⟨h, hx.2⟩)
        refine ⟨x, hx.1, hxI', by rw [card_insert_of_notMem hxI']; have := hJ.1; omega,
          fun i => ?_⟩
        rcases le_or_gt i m with him | him
        · have h2 : s i ≤ s m := hs.monotone him
          rw [insert_inter_of_notMem fun h => hx.2 (initial_mono h2 h)]
          exact hI.2 i
        · have h2 : #(I ∩ initial n (s i)) ≠ i := fun hc =>
            not_lt.2 (hmax i (by simpa using hc)) him
          have h3 := hI.2 i
          have h4 : insert x I ∩ initial n (s i) ⊆ insert x (I ∩ initial n (s i)) := by
            intro y; simp only [mem_inter, mem_insert]; tauto
          have h5 := (card_le_card h4).trans (card_insert_le _ _)
          omega
      · push Not at h
        obtain ⟨x, hx, hxI⟩ := exists_mem_notMem_of_card_lt_card hlt
        refine ⟨x, hx, hxI, by rw [card_insert_of_notMem hxI]; have := hJ.1; omega, fun i => ?_⟩
        have h3 := hI.2 i
        have h2 := h i
        have h4 : insert x I ∩ initial n (s i) ⊆ insert x (I ∩ initial n (s i)) := by
          intro y; simp only [mem_inter, mem_insert]; tauto
        have h5 := (card_le_card h4).trans (card_insert_le _ _)
        omega)
    (fun I hI => hI.1)
    (by
      have hc : #(univ.image s) = r := by
        rw [card_image_of_injective _ hs.injective, card_univ, Fintype.card_fin]
      refine ⟨univ.image s, ⟨hc.le, fun i => ?_⟩, hc⟩
      refine (card_le_card (show univ.image s ∩ initial n (s i) ⊆ (Iio i).image s from ?_)).trans
        (card_image_le.trans (by rw [Fin.card_Iio]))
      intro x hx
      rw [mem_inter, mem_image, initial, mem_filter] at hx
      obtain ⟨⟨j, _, rfl⟩, _, hj⟩ := hx
      exact mem_image_of_mem _ (mem_Iio.2 (hs.lt_iff_lt.1 hj)))
  refine ⟨M, hM, fun B => ?_⟩
  rw [hB]
  exact ⟨fun h => (hP B h.2).1 h.1, fun h => ⟨(hP B h.1).2 h, h.1⟩⟩

/-- **Nonbases of Schubert matroids.**  Let `p ≥ 2`, `r ≥ 1`, `n ≥ p r`, and let `M` be the
Schubert matroid of `s`.  If its nonbases of size `r` contain no `p` pairwise disjoint sets, their
number satisfies the Erdős bound. -/
theorem schubert_nonbases_bound {p : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hn : p * r ≤ n)
    (s : Fin r → Fin n) (hs : StrictMono s) (M : Matroid (Fin n))
    (hM : ∀ B, B ∈ basisFamily M ↔ Dominates s B)
    (hno : ¬ HasMatching (powersetCard r univ \ basisFamily M) p) :
    #(powersetCard r univ \ basisFamily M) ≤ emcBound n r p := by
  have h : powersetCard r univ \ basisFamily M =
      unionThr r (fun i : Fin r => initial n (s i)) (fun i => i + 1) := by
    ext B
    rw [mem_sdiff, mem_powersetCard, hM]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact (not_dominates_iff s h1).1 h2
    · intro h1
      have h2 := (mem_unionThr.1 h1).1
      exact ⟨⟨subset_univ _, h2⟩, (not_dominates_iff s h2).2 h1⟩
  rw [h] at hno ⊢
  have h1 := chain_bound hp hr (by rwa [Fintype.card_fin]) _ _ (fun i j => by
    rcases le_total i j with hij | hij
    · exact Or.inl (initial_mono (hs.monotone hij))
    · exact Or.inr (initial_mono (hs.monotone hij))) hno
  rwa [Fintype.card_fin] at h1

/-- **Every matching-free union of initial tests is the family of nonbases of a Schubert matroid.**
The least sequence avoiding all tests is attained coordinatewise. -/
theorem tests_eq_schubert_nonbases {ι : Type*} [Fintype ι] {p : ℕ} (hn : p * r ≤ n)
    (m t : ι → ℕ) (hno : ¬ HasMatching (unionThr r (fun i => initial n (m i)) t) p) :
    ∃ s : Fin r → Fin n, StrictMono s ∧
      ∀ B, #B = r → (B ∈ unionThr r (fun i => initial n (m i)) t ↔ ¬ Dominates s B) := by
  have hn' : p * r ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have ht := one_le_threshold hn' hno
  let A : Finset (Finset (Fin n)) :=
    powersetCard r univ \ unionThr r (fun i => initial n (m i)) t
  have hA : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [sdiff_eq_empty_iff_subset] at h
    obtain ⟨g, _, g2, g3⟩ := extend_disjoint (r := r) hn' (fun _ : Fin p => ∅)
      (by simp) (fun _ _ _ => by simp)
    exact hno ⟨g, fun i => h (mem_powersetCard.2 ⟨subset_univ _, g2 i⟩), g3⟩
  have hAc : ∀ B ∈ A, #B = r := fun B hB => (mem_powersetCard.1 (mem_sdiff.1 hB).1).2
  have hmin : ∀ i : Fin r, ∃ B, ∃ hB : B ∈ A, ∀ C, ∀ hC : C ∈ A,
      B.orderEmbOfFin (hAc B hB) i ≤ C.orderEmbOfFin (hAc C hC) i := by
    intro i
    obtain ⟨B, _, hB⟩ := exists_min_image A.attach
      (fun B => B.1.orderEmbOfFin (hAc B.1 B.2) i) (attach_nonempty_iff.2 hA)
    exact ⟨B.1, B.2, fun C hC => hB ⟨C, hC⟩ (mem_attach _ _)⟩
  choose D hD hDmin using hmin
  refine ⟨fun i => (D i).orderEmbOfFin (hAc _ (hD i)) i, fun i j hij => ?_, fun B hB => ?_⟩
  · exact (hDmin i (D j) (hD j)).trans_lt (((D j).orderEmbOfFin _).strictMono hij)
  constructor
  · rintro hBt ⟨h1, h2⟩
    obtain ⟨_, i, hi⟩ := mem_unionThr.1 hBt
    have h3 := ht i
    have h4 := card_le_card (inter_subset_left : B ∩ initial n (m i) ⊆ B)
    let l : Fin r := ⟨t i - 1, by omega⟩
    have h5 := (orderEmb_lt_iff h1 l (m i)).2 (by change t i - 1 + 1 ≤ _; omega)
    have h6 : ((D l).orderEmbOfFin (hAc _ (hD l)) l : ℕ) < m i := lt_of_le_of_lt (h2 l) h5
    have h7 := (orderEmb_lt_iff (hAc _ (hD l)) l (m i)).1 h6
    exact (mem_sdiff.1 (hD l)).2 (mem_unionThr.2 ⟨hAc _ (hD l), i, by
      change t i - 1 + 1 ≤ _ at h7; omega⟩)
  · intro h
    by_contra hc
    have hBA : B ∈ A := mem_sdiff.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hB⟩, hc⟩
    exact h ⟨hB, fun i => hDmin i B hBA⟩

end MatroidBasisMatching
