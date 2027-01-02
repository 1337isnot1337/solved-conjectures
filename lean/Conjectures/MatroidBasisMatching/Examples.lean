import Conjectures.MatroidBasisMatching.TwoCores

/-!
# Separating examples

Two disjoint five-element blocks have a cover of total cost two but none by a single test of cost
two.  A nine-vertex chain of tests is covered neither by a single test of cost two nor by two tests
of cost one.  A shifted intersecting family on six vertices has no cover of total cost one and no
matching-free chain cover.
-/

namespace MatroidBasisMatching

open Finset

section General

variable {V : Type*} [DecidableEq V]

/-- If a test accepts all `r`-subsets of `X`, its core contains at least `#X - r + t` elements
of `X`. -/
lemma core_of_block [Fintype V] {r t : ℕ} {X U : Finset V} (ht : 1 ≤ t) (hX : r ≤ #X)
    (h : powersetCard r X ⊆ Thr r t U) : #X + t ≤ #(X ∩ U) + r := by
  have htr : t ≤ r := by
    obtain ⟨B, hB⟩ := powersetCard_nonempty.2 hX
    have h1 := mem_Thr.1 (h hB)
    have := card_le_card (inter_subset_left : B ∩ U ⊆ B)
    omega
  by_contra hcon
  have h1 := card_sdiff_add_card_inter X U
  obtain ⟨C, hC1, hC2⟩ := exists_subset_card_eq (s := X \ U) (n := r - t + 1) (by omega)
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_subsuperset_card_eq (hC1.trans sdiff_subset)
    (by omega : #C ≤ r) hX
  have h2 := (mem_Thr.1 (h (mem_powersetCard.2 ⟨hB2, hB3⟩))).2
  have h3 : B ∩ U ⊆ B \ C := by
    intro x hx
    rw [mem_inter] at hx
    exact mem_sdiff.2 ⟨hx.1, fun hc => (mem_sdiff.1 (hC1 hc)).2 hx.2⟩
  have h4 := card_le_card h3
  rw [card_sdiff_of_subset hB1] at h4
  omega

/-- A test of cost zero accepts nothing, so a cover of total cost one is a single test. -/
lemma cover_cost_one [Fintype V] {ι : Type*} [Fintype ι] {r : ℕ} {U : ι → Finset V} {t : ι → ℕ}
    (ht : ∀ i, 1 ≤ t i) (hcost : ∑ i, #(U i) / t i ≤ 1) {G : Finset (Finset V)}
    (hG : ∀ B ∈ G, ∃ i, B ∈ Thr r (t i) (U i)) (hne : G.Nonempty) :
    ∃ i, #(U i) / t i ≤ 1 ∧ G ⊆ Thr r (t i) (U i) := by
  classical
  have hpos : ∀ i B, B ∈ Thr r (t i) (U i) → 1 ≤ #(U i) / t i := fun i B hB =>
    (Nat.le_div_iff_mul_le (ht i)).2 (by
      rw [one_mul]; exact (mem_Thr.1 hB).2.trans (card_le_card inter_subset_right))
  obtain ⟨B, hB⟩ := hne
  obtain ⟨i, hi⟩ := hG B hB
  refine ⟨i, (single_le_sum (f := fun i => #(U i) / t i) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans hcost, fun C hC => ?_⟩
  obtain ⟨j, hj⟩ := hG C hC
  by_cases hij : i = j
  · rwa [hij]
  · have h1 := sum_le_sum_of_subset (f := fun i => #(U i) / t i) (subset_univ {i, j})
    rw [sum_pair hij] at h1
    have h2 := hpos i B hi
    have h3 := hpos j C hj
    omega

end General

section Blocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Two disjoint five-element blocks.**  The triples inside either block are covered by the two
tests `(X, 3)` and `(Y, 3)`, each of cost one, but by no single test of cost at most two. -/
theorem two_blocks {X Y : Finset V} (hX : #X = 5) (hY : #Y = 5) (hXY : Disjoint X Y) :
    (powersetCard 3 X ∪ powersetCard 3 Y ⊆ Thr 3 3 X ∪ Thr 3 3 Y ∧ #X / 3 + #Y / 3 = 2) ∧
      ∀ (U : Finset V) (t : ℕ), 1 ≤ t → #U / t ≤ 2 →
        ¬ powersetCard 3 X ∪ powersetCard 3 Y ⊆ Thr 3 t U := by
  refine ⟨⟨union_subset_union (fun B hB => ?_) (fun B hB => ?_), by rw [hX, hY]⟩,
    fun U t ht hcost h => ?_⟩
  · rw [mem_powersetCard] at hB
    exact mem_Thr.2 ⟨hB.2, by rw [inter_eq_left.2 hB.1, hB.2]⟩
  · rw [mem_powersetCard] at hB
    exact mem_Thr.2 ⟨hB.2, by rw [inter_eq_left.2 hB.1, hB.2]⟩
  · have h1 := core_of_block ht (by omega) (subset_union_left.trans h)
    have h2 := core_of_block ht (by omega) (subset_union_right.trans h)
    have h3 : #(X ∩ U) + #(Y ∩ U) ≤ #U := by
      rw [← card_union_of_disjoint (hXY.mono inter_subset_left inter_subset_left)]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    have h4 := (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_of_le hcost)
    have h5 := card_le_card (inter_subset_left : X ∩ U ⊆ X)
    omega

end Blocks

section Nine

/-- The triples of nine vertices that meet the first three at least twice, together with all
triples of the first seven. -/
def nineFamily : Finset (Finset (Fin 9)) := Thr 3 2 {0, 1, 2} ∪ powersetCard 3 {0, 1, 2, 3, 4, 5, 6}

/-- The nine-vertex family is a union of two tests on a chain and has no three disjoint members. -/
theorem nine_chain : nineFamily = Thr 3 2 {0, 1, 2} ∪ Thr 3 3 {0, 1, 2, 3, 4, 5, 6} ∧
    ({0, 1, 2} : Finset (Fin 9)) ⊆ {0, 1, 2, 3, 4, 5, 6} ∧ ¬ HasMatching nineFamily 3 := by
  have e : nineFamily = Thr 3 2 {0, 1, 2} ∪ Thr 3 3 {0, 1, 2, 3, 4, 5, 6} := by
    rw [nineFamily]; congr 1
  refine ⟨e, by decide, ?_⟩
  rw [e]
  exact union_core_no_matching (a := 1) (p := 3) (U := ({0, 1, 2} : Finset (Fin 9)))
    (W := {0, 1, 2, 3, 4, 5, 6}) (by omega) (by omega) (by decide) (by decide)

/-- Core sizes needed to cover the nine-vertex family with one test. -/
theorem nine_core_sizes {U : Finset (Fin 9)} {t : ℕ} (ht : 1 ≤ t) (h : nineFamily ⊆ Thr 3 t U) :
    t ≤ 3 ∧ (t = 1 → 5 ≤ #U) ∧ (t = 2 → 6 ≤ #U) ∧ (t = 3 → #U = 9) := by
  have h1 := core_of_block ht (by decide) (subset_union_right.trans h)
  have h2 : #(({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)) ∩ U) ≤ 7 :=
    (card_le_card inter_subset_left).trans (by decide)
  have h3 : #(({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)) ∩ U) ≤ #U := card_le_card inter_subset_right
  have h4 : #({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)) = 7 := by decide
  refine ⟨by omega, fun h => by omega, fun h => by omega, ?_⟩
  rintro rfl
  have h5 : U = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨B, hB, hx⟩ : ∃ B ∈ nineFamily, x ∈ B := by
      have : ∀ x : Fin 9, ∃ B ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 1, 6}, {0, 1, 7},
          {0, 1, 8}} : Finset (Finset (Fin 9))), (#B = 3 ∧ 2 ≤ #(B ∩ {0, 1, 2})) ∧ x ∈ B := by
        decide
      obtain ⟨B, _, hB, hx⟩ := this x
      exact ⟨B, mem_union_left _ (mem_Thr.2 hB), hx⟩
    obtain ⟨h6, h7⟩ := mem_Thr.1 (h hB)
    exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by omega)) hx
  rw [h5, card_univ, Fintype.card_fin]

/-- **Separation, one test**: no test of cost at most two covers the nine-vertex family. -/
theorem nine_no_single_cover (U : Finset (Fin 9)) {t : ℕ} (ht : 1 ≤ t) (hcost : #U / t ≤ 2) :
    ¬ nineFamily ⊆ Thr 3 t U := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := nine_core_sizes ht h
  have h5 := (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_of_le hcost)
  obtain rfl | rfl | rfl : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  · have := h2 rfl; omega
  · have := h3 rfl; omega
  · have := h4 rfl; omega

/-- A test of cost at most one accepts at most `15` of the `35` triples of the first seven
vertices. -/
theorem nine_cost_one (U : Finset (Fin 9)) {t : ℕ} (ht : 1 ≤ t) (hcost : #U / t ≤ 1) :
    #{B ∈ powersetCard 3 ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)) | t ≤ #(B ∩ U)} ≤ 15 := by
  set X : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6} with hX
  have hXc : #X = 7 := by decide
  have h1 : {B ∈ powersetCard 3 X | t ≤ #(B ∩ U)} =
      {B ∈ powersetCard 3 X | t ≤ #(B ∩ (X ∩ U))} := by
    refine filter_congr fun B hB => ?_
    rw [← inter_assoc, inter_eq_left.2 (mem_powersetCard.1 hB).1]
  have h2 : #(X ∩ U) ≤ 2 * t - 1 := by
    have h3 := (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_of_le hcost)
    have := card_le_card (inter_subset_right : X ∩ U ⊆ U)
    omega
  rw [h1, card_thr _ _ inter_subset_left, hXc]
  by_cases h3 : t ≤ 3
  · refine (thrCount_mono_core h2 (by omega)).trans ?_
    obtain rfl | rfl | rfl : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    all_goals decide
  · rw [thrCount, Icc_eq_empty (by omega)]; simp

/-- **Separation, two tests**: two tests of cost at most one do not cover the nine-vertex family. -/
theorem nine_no_pair_cover (U W : Finset (Fin 9)) {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hU : #U / t ≤ 1) (hW : #W / k ≤ 1) : ¬ nineFamily ⊆ Thr 3 t U ∪ Thr 3 k W := by
  intro h
  have h1 := nine_cost_one U ht hU
  have h2 := nine_cost_one W hk hW
  have h3 : powersetCard 3 ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)) ⊆
      {B ∈ powersetCard 3 ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)) | t ≤ #(B ∩ U)} ∪
      {B ∈ powersetCard 3 ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)) | k ≤ #(B ∩ W)} := by
    intro B hB
    rcases mem_union.1 (h (mem_union_right _ hB)) with h' | h'
    · exact mem_union_left _ (mem_filter.2 ⟨hB, (mem_Thr.1 h').2⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hB, (mem_Thr.1 h').2⟩)
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  rw [card_powersetCard, show #({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)) = 7 by decide,
    show Nat.choose 7 3 = 35 by decide] at h4
  omega

end Nine

section Six

/-- On vertices `0, …, 5`: the triple `{1, 2, 3}` and all triples through `0` meeting it. -/
def sixFamily : Finset (Finset (Fin 6)) :=
  {B ∈ powersetCard 3 univ | B = {1, 2, 3} ∨ 0 ∈ B ∧ 1 ≤ #(B ∩ {1, 2, 3})}

/-- The ten members of `sixFamily`. -/
lemma sixFamily_eq : sixFamily = {{1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3},
    {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}} := by decide

/-- The six-vertex family has no two disjoint members. -/
theorem six_intersecting : ¬ HasMatching sixFamily 2 := by
  rintro ⟨f, hf, hd⟩
  have h : ∀ A ∈ sixFamily, ∀ B ∈ sixFamily, ¬ Disjoint A B := by rw [sixFamily_eq]; decide
  exact h _ (hf 0) _ (hf 1) (hd (by decide))

/-- The six-vertex family is shifted: replacing an element by a smaller one stays inside. -/
theorem six_shifted : ∀ B ∈ sixFamily, ∀ j ∈ B, ∀ i < j, i ∉ B →
    insert i (B.erase j) ∈ sixFamily := by rw [sixFamily_eq]; decide

set_option maxRecDepth 20000 in
/-- No single test of cost at most one covers the six-vertex family. -/
theorem six_no_single_cover (U : Finset (Fin 6)) {t : ℕ} (ht : 1 ≤ t) (hcost : #U / t ≤ 1) :
    ¬ sixFamily ⊆ Thr 3 t U := by
  intro h
  have h1 := (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_of_le hcost)
  have h2 : ∀ B ∈ sixFamily, t ≤ #(B ∩ U) := fun B hB => (mem_Thr.1 (h hB)).2
  have h3 : t ≤ 3 := (h2 {1, 2, 3} (by rw [sixFamily_eq]; decide)).trans
    ((card_le_card inter_subset_left).trans (by decide))
  rw [sixFamily_eq] at h2
  have key : ∀ U : Finset (Fin 6), ∀ t ∈ Icc 1 3, (∀ B ∈ ({{1, 2, 3}, {0, 1, 4}, {0, 2, 4},
      {0, 3, 4}, {0, 1, 5}, {0, 2, 5}, {0, 3, 5}} : Finset (Finset (Fin 6))), t ≤ #(B ∩ U)) →
      2 * t ≤ #U := by decide
  have h4 := key U t (mem_Icc.2 ⟨ht, h3⟩) fun B hB => h2 B (by
    revert B; decide)
  omega

/-- **The cost hypothesis is not necessary for avoiding a matching**: no finite cover of the
six-vertex family has total cost at most one. -/
theorem six_no_cover {ι : Type*} [Fintype ι] (U : ι → Finset (Fin 6)) (t : ι → ℕ)
    (ht : ∀ i, 1 ≤ t i) (hcost : ∑ i, #(U i) / t i ≤ 1) :
    ¬ ∀ B ∈ sixFamily, ∃ i, B ∈ Thr 3 (t i) (U i) := by
  intro h
  obtain ⟨i, h1, h2⟩ := cover_cost_one ht hcost h ⟨{1, 2, 3}, by rw [sixFamily_eq]; decide⟩
  exact six_no_single_cover (U i) (ht i) h1 h2

/-- The six-vertex family is not contained in a union of tests on a chain without two disjoint
members. -/
theorem six_no_chain_cover {ι : Type*} [Fintype ι] (U : ι → Finset (Fin 6)) (t : ι → ℕ)
    (hchain : ∀ i j, U i ⊆ U j ∨ U j ⊆ U i) (hno : ¬ HasMatching (unionThr 3 U t) 2) :
    ¬ sixFamily ⊆ unionThr 3 U t := by
  intro h
  obtain ⟨X, s, h1, _, h3, h4⟩ := chain_cover_two (by omega) (by simp) U t hchain hno
  refine six_no_single_cover X h1 ?_ (h.trans h4)
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h1, h3]
  omega

end Six

end MatroidBasisMatching
