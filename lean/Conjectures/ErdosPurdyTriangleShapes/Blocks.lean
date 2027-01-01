import Conjectures.ErdosPurdyTriangleShapes.Columns
import Conjectures.ErdosPurdyTriangleShapes.Levels

/-!
# Equality in the column bound

A finite set with at least three full cosets of `H` and exactly `2 * #H` points without both
neighbors along `D` is one block of consecutive cosets, up to one partial coset at an end.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-! ### Finite sets of integers -/

/-- The integers of `C` without both neighbors in `C`. -/
noncomputable def ends (C : Finset ℤ) : Finset ℤ := {j ∈ C | ¬ (j + 1 ∈ C ∧ j - 1 ∈ C)}

lemma max_mem_ends {C : Finset ℤ} (h : C.Nonempty) : C.max' h ∈ ends C :=
  mem_filter.2 ⟨C.max'_mem h, fun h1 => by have := C.le_max' _ h1.1; omega⟩

lemma min_mem_ends {C : Finset ℤ} (h : C.Nonempty) : C.min' h ∈ ends C :=
  mem_filter.2 ⟨C.min'_mem h, fun h1 => by have := C.min'_le _ h1.2; omega⟩

lemma one_le_ends {C : Finset ℤ} (h : C.Nonempty) : 1 ≤ #(ends C) :=
  card_pos.2 ⟨_, max_mem_ends h⟩

lemma two_le_ends {C : Finset ℤ} (h : 2 ≤ #C) : 2 ≤ #(ends C) := by
  have hne : C.Nonempty := card_pos.1 (by omega)
  have h1 : C.min' hne < C.max' hne := min'_lt_max'_of_card _ (by omega)
  rw [← card_pair h1.ne]
  exact card_le_card (by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact min_mem_ends hne
    · rw [mem_singleton.1 hx]; exact max_mem_ends hne)

/-- Three integers with only two ends form an interval. -/
lemma interval_of_ends {C : Finset ℤ} (h3 : 3 ≤ #C) (h : #(ends C) ≤ 2) :
    ∃ a b, a < b ∧ C = Icc a b := by
  have hne : C.Nonempty := card_pos.1 (by omega)
  have h1 : C.min' hne < C.max' hne := min'_lt_max'_of_card _ (by omega)
  set a := C.min' hne with ha
  set b := C.max' hne with hb
  have hE : ends C = {a, b} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact min_mem_ends hne
      · rw [mem_singleton.1 hx]; exact max_mem_ends hne
    · rw [card_pair h1.ne]; exact h
  have inner : ∀ j ∈ C, j ≠ a → j ≠ b → j + 1 ∈ C ∧ j - 1 ∈ C := by
    intro j hj h2 h3
    by_contra hno
    have : j ∈ ends C := mem_filter.2 ⟨hj, hno⟩
    rw [hE] at this; simp [h2, h3] at this
  obtain ⟨w, hw, hwa, hwb⟩ : ∃ w ∈ C, w ≠ a ∧ w ≠ b := by
    by_contra hno
    push Not at hno
    have : C ⊆ {a, b} := fun w hw => by
      by_cases h2 : w = a
      · rw [h2]; simp
      · rw [hno w hw h2]; simp
    have := (card_le_card this).trans (card_le_two)
    omega
  have bd : ∀ j ∈ C, a ≤ j ∧ j ≤ b := fun j hj => ⟨C.min'_le j hj, C.le_max' j hj⟩
  have up : ∀ k : ℕ, w + k ≤ b → w + k ∈ C := by
    intro k
    induction k with
    | zero => intro _; simpa
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      have h4 := ih (by omega)
      have h5 := bd w hw
      have := (inner _ h4 (by omega) (by omega)).1
      rwa [add_assoc] at this
  have dn : ∀ k : ℕ, a ≤ w - k → w - k ∈ C := by
    intro k
    induction k with
    | zero => intro _; simpa
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      have h4 := ih (by omega)
      have h5 := bd w hw
      have := (inner _ h4 (by omega) (by omega)).2
      rwa [sub_sub] at this
  refine ⟨a, b, h1, ?_⟩
  ext j
  rw [mem_Icc]
  refine ⟨bd j, fun hj => ?_⟩
  rcases le_total w j with h4 | h4
  · have := up (j - w).toNat (by omega)
    rwa [show w + ((j - w).toNat : ℤ) = j by omega] at this
  · have := dn (w - j).toNat (by omega)
    rwa [show w - ((w - j).toNat : ℤ) = j by omega] at this

/-! ### Coordinates on a line of cosets -/

section Line

variable {G : Type*} [AddCommGroup G] {H : AddSubgroup G} [Fintype H] {D : G}
  (hD : ∀ k : ℤ, k • D ∈ H → k = 0)

include hD in
omit [Fintype H] in
lemma coord_inj (x : G) (h : G) : Function.Injective fun j : ℤ => x + (j • D + h) := by
  intro i j hij
  have h1 : i • D = j • D := add_right_cancel (add_left_cancel hij)
  have := hD (i - j) (by rw [sub_zsmul, h1]; simp)
  omega

/-- The levels at which the column of `h` based at `x` meets `F`. -/
noncomputable def colAt (hD : ∀ k : ℤ, k • D ∈ H → k = 0) (F : Finset G) (x : G) (h : H) :
    Finset ℤ := F.preimage (fun j : ℤ => x + (j • D + (h : G))) (coord_inj hD x h).injOn

omit [Fintype H] in
lemma mem_colAt {F : Finset G} {x : G} {h : H} {j : ℤ} :
    j ∈ colAt hD F x h ↔ x + (j • D + (h : G)) ∈ F := mem_preimage

/-- Points on the line of `x`. -/
def OnLine (H : AddSubgroup G) (D x z : G) : Prop := ∃ (j : ℤ) (h : H), z = x + (j • D + (h : G))

omit [Fintype H] in
lemma OnLine.symm {x y : G} (h : OnLine H D x y) : OnLine H D y x := by
  obtain ⟨j, t, rfl⟩ := h
  exact ⟨-j, -t, by rw [neg_zsmul, AddSubgroup.coe_neg]; abel⟩

omit [Fintype H] in
lemma OnLine.trans {x y z : G} (h : OnLine H D x y) (h' : OnLine H D y z) : OnLine H D x z := by
  obtain ⟨j, t, rfl⟩ := h
  obtain ⟨k, s, rfl⟩ := h'
  exact ⟨j + k, t + s, by rw [add_zsmul, AddSubgroup.coe_add]; abel⟩

/-- Counting a property along the line of `x`. -/
lemma card_line (F : Finset G) (x : G) (p : G → Prop) [DecidablePred p] :
    #{z ∈ F | OnLine H D x z ∧ p z} =
      ∑ h : H, #{j ∈ colAt hD F x h | p (x + (j • D + (h : G)))} := by
  rw [← card_sigma]
  symm
  refine card_bij (fun t _ => x + (t.2 • D + (t.1 : G))) ?_ ?_ ?_
  · rintro ⟨h, j⟩ ht
    obtain ⟨-, ht⟩ := mem_sigma.1 ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨(mem_colAt hD).1 h1, ⟨j, h, rfl⟩, h2⟩
  · rintro ⟨g, i⟩ _ ⟨h, j⟩ _ he
    obtain ⟨h1, h2⟩ := cols_inj hD (add_left_cancel he)
    dsimp only at h1 h2
    rw [h1, h2]
  · intro z hz
    obtain ⟨h1, ⟨j, h, rfl⟩, h2⟩ := mem_filter.1 hz
    exact ⟨⟨h, j⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨(mem_colAt hD).2 h1, h2⟩⟩, rfl⟩

omit [Fintype H] in
lemma ends_colAt (F : Finset G) (x : G) (h : H) :
    {j ∈ colAt hD F x h | ¬ (x + (j • D + (h : G)) + D ∈ F ∧ x + (j • D + (h : G)) - D ∈ F)} =
      ends (colAt hD F x h) := by
  refine filter_congr fun j _ => ?_
  rw [mem_colAt, mem_colAt,
    show x + ((j + 1) • D + (h : G)) = x + (j • D + (h : G)) + D by
      rw [add_zsmul, one_zsmul]; abel,
    show x + ((j - 1) • D + (h : G)) = x + (j • D + (h : G)) - D by
      rw [sub_zsmul, one_zsmul]; abel]

/-- The boundary points on the line of `x`. -/
lemma card_bdry_line (F : Finset G) (x : G) :
    #{z ∈ bdry D F | OnLine H D x z} = ∑ h : H, #(ends (colAt hD F x h)) := by
  have h1 := card_line hD F x fun z => ¬ (z + D ∈ F ∧ z - D ∈ F)
  simp only [ends_colAt] at h1
  rw [← h1]
  congr 1
  ext z
  unfold bdry
  simp only [mem_filter]
  tauto

omit [Fintype H] in
/-- A full coset meets every column. -/
lemma full_mem_colAt {F : Finset G} {x : G} {j : ℤ} (h : FullAt H F (x + j • D)) (t : H) :
    j ∈ colAt hD F x t :=
  (mem_colAt hD).2 (by rw [← add_assoc]; exact h t t.2)

include hD in
/-- Two full cosets of one line have `2 * #H` boundary points on it. -/
lemma line_two {F : Finset G} {x : G} {i j : ℤ} (hij : i ≠ j) (hi : FullAt H F (x + i • D))
    (hj : FullAt H F (x + j • D)) : 2 * Fintype.card H ≤ #{z ∈ bdry D F | OnLine H D x z} := by
  rw [card_bdry_line hD, mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun h _ => two_le_ends ?_
  rw [← card_pair hij]
  exact card_le_card (insert_subset_iff.2 ⟨full_mem_colAt hD hi h,
    singleton_subset_iff.2 (full_mem_colAt hD hj h)⟩)

include hD in
lemma line_one {F : Finset G} {x : G} (hx : FullAt H F x) :
    Fintype.card H ≤ #{z ∈ bdry D F | OnLine H D x z} := by
  rw [card_bdry_line hD, ← card_univ, card_eq_sum_ones]
  exact sum_le_sum fun h _ => one_le_ends ⟨0, full_mem_colAt hD (by simpa) h⟩

include hD in
lemma line_pos {F : Finset G} {x : G} (hx : x ∈ F) : 0 < #{z ∈ bdry D F | OnLine H D x z} := by
  rw [card_bdry_line hD]
  refine lt_of_lt_of_le (one_le_ends ⟨0, ?_⟩) (single_le_sum
    (f := fun h : H => #(ends (colAt hD F x h))) (fun _ _ => Nat.zero_le _) (mem_univ 0))
  rw [mem_colAt]; simpa

omit [Fintype H] in
lemma line_disj {F : Finset G} {x y : G} (h : ¬ OnLine H D x y) :
    Disjoint {z ∈ bdry D F | OnLine H D x z} {z ∈ bdry D F | OnLine H D y z} := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  exact h ((mem_filter.1 h1).2.trans (mem_filter.1 h2).2.symm)

include hD in
/-- Three full cosets and few boundary points force a single line. -/
lemma one_line {F : Finset G} (hb : #(bdry D F) ≤ 2 * Fintype.card H) {x y z : G}
    (hx : FullAt H F x) (hy : FullAt H F y) (hz : FullAt H F z) (hxy : y - x ∉ H)
    (hxz : z - x ∉ H) (hyz : z - y ∉ H) : ∃ x₀, FullAt H F x₀ ∧ ∀ w ∈ F, OnLine H D x₀ w := by
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have pair : ∀ {u v : G}, FullAt H F u → FullAt H F v → v - u ∉ H → OnLine H D u v →
      ∀ w ∈ F, OnLine H D u w := by
    rintro u v hu hv huv ⟨j, t, rfl⟩ w hw
    by_contra hno
    have hj : (0 : ℤ) ≠ j := by
      rintro rfl
      refine huv ?_
      rw [zero_zsmul, zero_add, add_sub_cancel_left]; exact t.2
    have h1 := line_two hD (F := F) (x := u) hj (by simpa) (hv.shift (by
      rw [show u + j • D - (u + (j • D + (t : G))) = -(t : G) by abel]; exact neg_mem t.2))
    have h2 := line_pos hD hw
    have h3 : #{z ∈ bdry D F | OnLine H D u z} + #{z ∈ bdry D F | OnLine H D w z} ≤
        #(bdry D F) := by
      rw [← card_union_of_disjoint (line_disj hno)]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    omega
  by_cases h1 : OnLine H D x y
  · exact ⟨x, hx, pair hx hy hxy h1⟩
  by_cases h2 : OnLine H D x z
  · exact ⟨x, hx, pair hx hz hxz h2⟩
  by_cases h3 : OnLine H D y z
  · exact ⟨y, hy, pair hy hz hyz h3⟩
  exfalso
  have a1 := line_one hD hx
  have a2 := line_one hD hy
  have a3 := line_one hD hz
  have b1 : #{w ∈ bdry D F | OnLine H D x w} + #{w ∈ bdry D F | OnLine H D y w} +
      #{w ∈ bdry D F | OnLine H D z w} ≤ #(bdry D F) := by
    rw [← card_union_of_disjoint (line_disj h1), ← card_union_of_disjoint
      (disjoint_union_left.2 ⟨line_disj h2, line_disj h3⟩)]
    exact card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (filter_subset _ _))
  omega

/-- Every column is an interval. -/
lemma columns_interval {F : Finset G} (hb : #(bdry D F) ≤ 2 * Fintype.card H) {x : G}
    (h3 : ∀ h, 3 ≤ #(colAt hD F x h)) :
    ∀ h, ∃ a b, a < b ∧ colAt hD F x h = Icc a b := by
  have h1 : ∑ h : H, #(ends (colAt hD F x h)) ≤ 2 * Fintype.card H := by
    rw [← card_bdry_line hD]; exact (card_filter_le _ _).trans hb
  have h2 : ∀ h, 2 ≤ #(ends (colAt hD F x h)) := fun h => two_le_ends (by have := h3 h; omega)
  intro h
  refine interval_of_ends (h3 h) ?_
  by_contra hno
  have h4 : ∑ _h : H, 2 < ∑ h : H, #(ends (colAt hD F x h)) :=
    sum_lt_sum (fun h _ => h2 h) ⟨h, mem_univ _, by omega⟩
  rw [sum_const, card_univ, smul_eq_mul] at h4
  omega

end Line

/-! ### Column ends -/

section Shape

variable {H : Type*} [Fintype H]

/-- Two different lower ends leave one exceptional column. -/
lemma shape_low {a b : H → ℤ} {f s j₀ : ℤ} (hj : ∀ h, a h ≤ j₀ ∧ j₀ ≤ b h)
    (hsum : ∑ h, (b h - a h + 1) = f * Fintype.card H + s) (hs : -1 ≤ s ∧ s ≤ 1)
    (hpart : ∀ j j' h h', a h ≤ j → j ≤ b h → (∃ g, j < a g ∨ b g < j) →
      a h' ≤ j' → j' ≤ b h' → (∃ g, j' < a g ∨ b g < j') → j = j')
    {h₁ g₁ : H} (hne : a h₁ < a g₁) :
    ∃ B t, ∀ h, b h = B ∧ B - a h + 1 = f + if h = t then s else 0 := by
  obtain ⟨g, -, hg⟩ := exists_max_image univ a ⟨h₁, mem_univ _⟩
  have hg := fun h => hg h (mem_univ h)
  have hlt : a h₁ < a g := hne.trans_le (hg g₁)
  have key : ∀ h, a h < a g → a h = a g - 1 := fun h hh => by
    have := hj h; have := hj g
    exact hpart _ _ h h le_rfl (by omega) ⟨g, by omega⟩ (by omega) (by omega) ⟨g, by omega⟩
  obtain ⟨k, -, hk⟩ := exists_min_image univ b ⟨h₁, mem_univ _⟩
  have hk := fun h => hk h (mem_univ h)
  have hb : ∀ h, b h = b k := fun h => by
    by_contra hno
    have h1 := hk h
    have := hj h; have := hj h₁; have := hj k; have := hj g
    have := hpart (b h) (a h₁) h h₁ (by omega) le_rfl ⟨k, by omega⟩ le_rfl (by omega) ⟨g, by omega⟩
    omega
  set T : Finset H := {h | a h < a g} with hT
  have e : ∀ h, b h - a h + 1 = (b k - a g + 1) + if a h < a g then 1 else 0 := fun h => by
    rw [hb h]
    split_ifs with h1
    · have := key h h1; omega
    · have := hg h; omega
  have hsum' : (b k - a g + 1) * Fintype.card H + #T = f * Fintype.card H + s := by
    rw [← hsum, sum_congr rfl fun h _ => e h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_comm, sum_boole]
  have t1 : 0 < #T := card_pos.2 ⟨h₁, mem_filter.2 ⟨mem_univ _, hlt⟩⟩
  have t2 : #T < Fintype.card H := card_lt_univ_of_notMem (x := g) fun h =>
    (mem_filter.1 h).2.false
  set N : ℤ := (Fintype.card H : ℤ) with hN
  have t2' : (#T : ℤ) < N := by exact Nat.cast_lt.2 t2
  have t1' : (0 : ℤ) < #T := by exact_mod_cast t1
  have hdiv : (f - (b k - a g + 1)) * N = #T - s := by linarith
  have hq : f - (b k - a g + 1) = 0 ∨ f - (b k - a g + 1) = 1 := by
    have h1 : f - (b k - a g + 1) < 2 := by
      by_contra hno
      have := mul_le_mul_of_nonneg_right (not_lt.1 hno) (show 0 ≤ N by omega)
      omega
    have h2 : -1 < f - (b k - a g + 1) := by
      by_contra hno
      have := mul_le_mul_of_nonneg_right (not_lt.1 hno) (show 0 ≤ N by omega)
      omega
    omega
  rcases hq with h1 | h1
  · rw [h1, zero_mul] at hdiv
    have h2 : #T = 1 := by omega
    obtain ⟨t, ht⟩ := card_eq_one.1 h2
    refine ⟨b k, t, fun h => ⟨hb h, ?_⟩⟩
    have h3 : a h < a g ↔ h = t := by
      have := Finset.ext_iff.1 ht h
      rw [hT, mem_filter, mem_singleton] at this; simpa using this
    have h4 := e h
    rw [hb h] at h4
    simp only [h3] at h4
    split_ifs at h4 ⊢ <;> omega
  · rw [h1, one_mul] at hdiv
    have h2 : #Tᶜ = 1 := by
      rw [card_compl]; omega
    obtain ⟨t, ht⟩ := card_eq_one.1 h2
    refine ⟨b k, t, fun h => ⟨hb h, ?_⟩⟩
    have h3 : ¬ a h < a g ↔ h = t := by
      have := Finset.ext_iff.1 ht h
      rw [mem_compl, hT, mem_filter, mem_singleton] at this; simpa using this
    have h4 := e h
    rw [hb h] at h4
    by_cases h5 : h = t
    · rw [ite_eq_right (h3.2 h5)] at h4; rw [ite_eq_left h5]; omega
    · rw [ite_eq_left (not_not.1 fun h6 => h5 (h3.1 h6))] at h4; rw [ite_eq_right h5]; omega

/-- One end is the same for all columns, and the lengths agree up to one column. -/
lemma shape_cases {a b : H → ℤ} {f s j₀ : ℤ} (hj : ∀ h, a h ≤ j₀ ∧ j₀ ≤ b h)
    (hsum : ∑ h, (b h - a h + 1) = f * Fintype.card H + s) (hs : -1 ≤ s ∧ s ≤ 1)
    (hc : 2 ≤ Fintype.card H)
    (hpart : ∀ j j' h h', a h ≤ j → j ≤ b h → (∃ g, j < a g ∨ b g < j) →
      a h' ≤ j' → j' ≤ b h' → (∃ g, j' < a g ∨ b g < j') → j = j') :
    (∃ B t, ∀ h, b h = B ∧ B - a h + 1 = f + if h = t then s else 0) ∨
      ∃ A t, ∀ h, a h = A ∧ b h - A + 1 = f + if h = t then s else 0 := by
  by_cases h1 : ∃ h₁ g₁, a h₁ < a g₁
  · obtain ⟨h₁, g₁, h1⟩ := h1
    exact Or.inl (shape_low hj hsum hs hpart h1)
  by_cases h2 : ∃ h₁ g₁, b g₁ < b h₁
  · obtain ⟨h₁, g₁, h2⟩ := h2
    obtain ⟨B, t, h3⟩ := shape_low (a := fun h => -b h) (b := fun h => -a h) (f := f) (s := s)
      (j₀ := -j₀) (fun h => by have := hj h; constructor <;> omega)
      (by rw [← hsum]; exact sum_congr rfl fun h _ => by ring) hs
      (fun j j' h h' c1 c2 ⟨g, c3⟩ c4 c5 ⟨g', c6⟩ => by
        have := hpart (-j) (-j') h h' (by omega) (by omega) ⟨g, by omega⟩ (by omega) (by omega)
          ⟨g', by omega⟩
        omega) (h₁ := h₁) (g₁ := g₁) (by omega)
    refine Or.inr ⟨-B, t, fun h => ?_⟩
    obtain ⟨h4, h5⟩ := h3 h
    exact ⟨by omega, by rw [← h5]; ring⟩
  push Not at h1 h2
  obtain ⟨t⟩ : Nonempty H := Fintype.card_pos_iff.1 (by omega)
  have a1 : ∀ h, a h = a t := fun h => le_antisymm (h1 t h) (h1 h t)
  have b1 : ∀ h, b h = b t := fun h => le_antisymm (h2 h t) (h2 t h)
  simp only [a1, b1] at hsum
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  have h3 : (b t - a t + 1 - f) * Fintype.card H = s := by linarith
  have h4 : b t - a t + 1 - f = 0 := by
    by_contra hno
    rcases Int.lt_or_gt_of_ne hno with h5 | h5
    · have := mul_le_mul_of_nonneg_right (show b t - a t + 1 - f ≤ -1 by omega)
        (show (0 : ℤ) ≤ Fintype.card H by omega)
      omega
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ b t - a t + 1 - f by omega)
        (show (0 : ℤ) ≤ Fintype.card H by omega)
      omega
  rw [h4, zero_mul] at h3
  exact Or.inl ⟨b t, t, fun h => ⟨b1 h, by rw [a1, ← h3]; simp; omega⟩⟩

end Shape

/-! ### The block -/

section Block

variable {G : Type*} [AddCommGroup G] {H : AddSubgroup G} [Fintype H] {D : G}

/-- Few points lie in two cosets and a partial one. -/
lemma three_full {F : Finset G} (h3 : 3 * Fintype.card H < #F)
    (hpart : ∀ x ∈ F, ∀ y ∈ F, ¬ FullAt H F x → ¬ FullAt H F y → y - x ∈ H) :
    ∃ x y z, FullAt H F x ∧ FullAt H F y ∧ FullAt H F z ∧ y - x ∉ H ∧ z - x ∉ H ∧ z - y ∉ H := by
  let C : G → Finset G := fun c => univ.image fun t : H => c + (t : G)
  have hC : ∀ c, #(C c) ≤ Fintype.card H := fun c => card_image_le
  have memC : ∀ {c z}, z - c ∈ H → z ∈ C c := fun {c z} h =>
    mem_image.2 ⟨⟨_, h⟩, mem_univ _, add_sub_cancel _ _⟩
  obtain ⟨p, hp⟩ : ∃ p, ∀ z ∈ F, ¬ FullAt H F z → z ∈ C p := by
    by_cases h : ∃ p ∈ F, ¬ FullAt H F p
    · obtain ⟨p, hp, hp'⟩ := h
      exact ⟨p, fun z hz hz' => memC (hpart p hp z hz hp' hz')⟩
    · push Not at h
      exact ⟨0, fun z hz hz' => absurd (h z hz) hz'⟩
  have cover : ∀ a b, (∀ z ∈ F, FullAt H F z → z ∈ C a ∨ z ∈ C b) → False := by
    intro a b hab
    have h1 : F ⊆ C a ∪ C b ∪ C p := by
      intro z hz
      by_cases hf : FullAt H F z
      · exact mem_union_left _ (mem_union.2 (hab z hz hf))
      · exact mem_union_right _ (hp z hz hf)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have := hC a; have := hC b; have := hC p
    omega
  obtain ⟨x, hx⟩ : ∃ x, FullAt H F x := by
    by_contra hno
    push Not at hno
    exact cover 0 0 fun z _ hf => absurd hf (hno z)
  obtain ⟨y, hy, hxy⟩ : ∃ y, FullAt H F y ∧ y - x ∉ H := by
    by_contra hno
    push Not at hno
    exact cover x x fun z _ hf => Or.inl (memC (hno z hf))
  by_contra hno
  push Not at hno
  refine cover x y fun z _ hf => ?_
  by_cases h1 : z - x ∈ H
  · exact Or.inl (memC h1)
  · exact Or.inr (memC (hno x y z hx hy hf hxy h1))

/-- Equality in the column bound forces one block of cosets, up to a partial one at an end. -/
theorem block_form (hD : ∀ k : ℤ, k • D ∈ H → k = 0) {F : Finset G} {f : ℕ} {s : ℤ} (hf : 4 ≤ f)
    (hs : -1 ≤ s ∧ s ≤ 1) (hcard : (#F : ℤ) = f * Fintype.card H + s) (hc : 2 ≤ Fintype.card H)
    (hpart : ∀ x ∈ F, ∀ y ∈ F, ¬ FullAt H F x → ¬ FullAt H F y → y - x ∈ H)
    (hb : ctr D F + 2 * Fintype.card H = #F) :
    ∃ c, F = (cols H D (lens H f s)).image (fun z => c + z) ∨
      F = (cols H D (lens H f s)).image (fun z => c - z) := by
  have hb' : #(bdry D F) ≤ 2 * Fintype.card H := by have := ctr_add_bdry D F; omega
  have h3 : 3 * Fintype.card H < #F := by
    have : (4 * Fintype.card H : ℤ) ≤ f * Fintype.card H :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (Nat.cast_nonneg _)
    omega
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := three_full h3 hpart
  obtain ⟨o, -, hline⟩ := one_line hD hb' hx hy hz hxy hxz hyz
  obtain ⟨i, t, hi⟩ := hline x hx.mem
  obtain ⟨j, u, hj⟩ := hline y hy.mem
  obtain ⟨k, v, hk⟩ := hline z hz.mem
  have lev : ∀ {w : G} {l : ℤ} {t : H}, FullAt H F w → w = o + (l • D + (t : G)) →
      FullAt H F (o + l • D) := fun {w l t} hw e => hw.shift (by
    rw [e, show o + l • D - (o + (l • D + (t : G))) = -(t : G) by abel]; exact neg_mem t.2)
  have dif : ∀ {w w' : G} {l l' : ℤ} {t t' : H}, w' - w ∉ H → w = o + (l • D + (t : G)) →
      w' = o + (l' • D + (t' : G)) → l ≠ l' := by
    rintro w w' l l' t t' hw rfl rfl rfl
    refine hw ?_
    rw [show o + (l • D + (t' : G)) - (o + (l • D + (t : G))) = t' - t by abel]
    exact sub_mem t'.2 t.2
  have hcol : ∀ h, 3 ≤ #(colAt hD F o h) := fun h => by
    have h4 : #({i, j, k} : Finset ℤ) = 3 :=
      card_eq_three.2 ⟨i, j, k, dif hxy hi hj, dif hxz hi hk, dif hyz hj hk, rfl⟩
    rw [← h4]
    refine card_le_card ?_
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact full_mem_colAt hD (lev hx hi) h
    · exact full_mem_colAt hD (lev hy hj) h
    · exact full_mem_colAt hD (lev hz hk) h
  choose a b hab hIcc using columns_interval hD hb' hcol
  have mem : ∀ (l : ℤ) (h : H), o + (l • D + (h : G)) ∈ F ↔ a h ≤ l ∧ l ≤ b h := fun l h => by
    rw [← mem_colAt hD, hIcc, mem_Icc]
  have hsum : ∑ h : H, (b h - a h + 1) = (f : ℤ) * Fintype.card H + s := by
    rw [← hcard]
    have h4 := card_line hD F o fun _ => True
    simp only [and_true, filter_true] at h4
    rw [filter_true_of_mem hline] at h4
    rw [h4]; push_cast
    refine sum_congr rfl fun h _ => ?_
    rw [hIcc, Int.card_Icc]; have := hab h; omega
  have nf : ∀ (l : ℤ) (h : H), (∃ g, l < a g ∨ b g < l) →
      ¬ FullAt H F (o + (l • D + (h : G))) := by
    rintro l h ⟨g, hg⟩ hf
    have h4 := hf (g - h) (sub_mem g.2 h.2)
    rw [show o + (l • D + (h : G)) + ((g : G) - h) = o + (l • D + (g : G)) by abel, mem] at h4
    omega
  have hsh := shape_cases (a := a) (b := b) (f := f) (s := s) (j₀ := i)
    (fun h => (mem i h).1 ((mem_colAt hD).1 (full_mem_colAt hD (lev hx hi) h))) hsum hs hc
    (fun l l' h h' c1 c2 c3 c4 c5 c6 => by
      have h4 := hpart _ ((mem l h).2 ⟨c1, c2⟩) _ ((mem l' h').2 ⟨c4, c5⟩) (nf l h c3) (nf l' h' c6)
      have h5 : (l' - l) • D ∈ H := by
        have h6 := sub_mem h4 (sub_mem h'.2 h.2)
        rwa [show o + (l' • D + (h' : G)) - (o + (l • D + (h : G))) - ((h' : G) - h) =
          (l' - l) • D by rw [sub_zsmul]; abel] at h6
      have := hD _ h5
      omega)
  have hlen : ∀ h : H, (lens H f s h : ℤ) = f + if h = 0 then s else 0 := by
    intro h; unfold lens; split_ifs <;> omega
  rcases hsh with ⟨B, t, ht⟩ | ⟨A, t, ht⟩
  · refine ⟨o + B • D + t, Or.inr ?_⟩
    ext w
    rw [mem_image]
    constructor
    · intro hw
      obtain ⟨l, h, rfl⟩ := hline w hw
      obtain ⟨h4, h5⟩ := (mem l h).1 hw
      obtain ⟨h6, h7⟩ := ht h
      have h8 := hlen (t - h)
      simp only [sub_eq_zero, eq_comm (a := t)] at h8
      refine ⟨(B - l) • D + ((t - h : H) : G), (mem_cols hD _ _ _).2
        ⟨by omega, by split_ifs at h7 h8 <;> omega⟩, ?_⟩
      rw [sub_zsmul, AddSubgroup.coe_sub]; abel
    · rintro ⟨w', hw', rfl⟩
      obtain ⟨⟨h, l⟩, hl, rfl⟩ := mem_image.1 hw'
      have hl : l < lens H f s h := mem_range.1 (mem_sigma.1 hl).2
      have h8 := hlen h
      obtain ⟨h6, h7⟩ := ht (t - h)
      simp only [sub_eq_self] at h7
      have e : o + B • D + (t : G) - (l • D + (h : G)) =
          o + ((B - l : ℤ) • D + ((t - h : H) : G)) := by
        rw [sub_zsmul, natCast_zsmul, AddSubgroup.coe_sub]; abel
      change o + B • D + (t : G) - (l • D + (h : G)) ∈ F
      rw [e, mem]
      omega
  · refine ⟨o + A • D + t, Or.inl ?_⟩
    ext w
    rw [mem_image]
    constructor
    · intro hw
      obtain ⟨l, h, rfl⟩ := hline w hw
      obtain ⟨h4, h5⟩ := (mem l h).1 hw
      obtain ⟨h6, h7⟩ := ht h
      have h8 := hlen (h - t)
      simp only [sub_eq_zero] at h8
      refine ⟨(l - A) • D + ((h - t : H) : G), (mem_cols hD _ _ _).2
        ⟨by omega, by split_ifs at h7 h8 <;> omega⟩, ?_⟩
      rw [sub_zsmul, AddSubgroup.coe_sub]; abel
    · rintro ⟨w', hw', rfl⟩
      obtain ⟨⟨h, l⟩, hl, rfl⟩ := mem_image.1 hw'
      have hl : l < lens H f s h := mem_range.1 (mem_sigma.1 hl).2
      have h8 := hlen h
      obtain ⟨h6, h7⟩ := ht (t + h)
      simp only [add_eq_left] at h7
      have e : o + A • D + (t : G) + (l • D + (h : G)) =
          o + ((A + l : ℤ) • D + ((t + h : H) : G)) := by
        rw [add_zsmul, natCast_zsmul, AddSubgroup.coe_add]; abel
      change o + A • D + (t : G) + (l • D + (h : G)) ∈ F
      rw [e, mem]
      omega

/-- A set with one missing translate is a path. -/
theorem path_form {b : G} (hb : ∀ k : ℕ, 0 < k → k • b ≠ 0) {F : Finset G}
    (h : defect b F = 1) : ∃ c, F = (path b #F).image fun z => c - z := by
  obtain ⟨e, he⟩ := card_eq_one.1 h
  have he : ∀ x, x ∈ F ∧ x + b ∉ F ↔ x = e := fun x => by
    have := Finset.ext_iff.1 he x
    rwa [mem_filter, mem_singleton] at this
  have hinj : Function.Injective fun k : ℕ => e - k • b := by
    intro i j hij
    have hij : i • b = j • b := sub_right_injective hij
    rcases lt_trichotomy i j with h | h | h
    · refine absurd ?_ (hb (j - i) (by omega))
      have h1 : j • b = (j - i) • b + i • b := by rw [← add_nsmul]; congr 1; omega
      rw [h1] at hij; exact right_eq_add.1 hij
    · exact h
    · refine absurd ?_ (hb (i - j) (by omega))
      have h1 : i • b = (i - j) • b + j • b := by rw [← add_nsmul]; congr 1; omega
      rw [h1] at hij; exact right_eq_add.1 hij.symm
  set K : Finset ℕ := F.preimage (fun k : ℕ => e - k • b) hinj.injOn with hK
  have hmem : ∀ k : ℕ, k ∈ K ↔ e - k • b ∈ F := fun k => by rw [hK, mem_preimage]
  have hrun : ∀ x ∈ F, ∃ k ∈ K, x = e - k • b ∧ ∀ l ≤ k, l ∈ K := by
    intro x hx
    obtain ⟨k, h1, h2⟩ := exists_run hb hx
    have h3 : x + k • b = e := (he _).1 ⟨h1 k le_rfl, h2⟩
    have h4 : ∀ l ≤ k, l ∈ K := fun l hl => (hmem l).2 (by
      have : e - l • b = x + (k - l) • b := by
        have h5 : k • b = (k - l) • b + l • b := by rw [← add_nsmul]; congr 1; omega
        rw [← h3, h5]; abel
      rw [this]; exact h1 _ (by omega))
    exact ⟨k, h4 k le_rfl, by rw [← h3]; abel, h4⟩
  have hKF : K.image (fun k : ℕ => e - k • b) = F := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact (hmem k).1 hk
    · intro hx
      obtain ⟨k, hk, h1, -⟩ := hrun x hx
      exact ⟨k, hk, h1.symm⟩
  have hdown : ∀ k ∈ K, ∀ l ≤ k, l ∈ K := by
    intro k hk l hl
    have h0 := (hmem k).1 hk
    obtain ⟨k', -, h1, h2⟩ := hrun _ h0
    have h1 : k = k' := hinj h1
    exact h2 l (h1 ▸ hl)
  have hKr : K = range #K := by
    refine eq_of_subset_of_card_le (fun k hk => ?_) (by rw [card_range])
    have h1 : range (k + 1) ⊆ K := fun l hl => hdown k hk l (by have := mem_range.1 hl; omega)
    have h2 := card_le_card h1
    rw [card_range] at h2
    exact mem_range.2 h2
  have hKc : #K = #F := by rw [← hKF, card_image_of_injective _ hinj]
  refine ⟨e, ?_⟩
  unfold path
  rw [image_image, ← hKc, ← hKr]
  exact hKF.symm

end Block

end ErdosPurdyTriangleShapes
