import Conjectures.ShatteredMatchings.Basic
import Conjectures.ShatteredMatchings.Prob
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Columns and their smallest elements

An `r`-system of size `k` is represented by a labelling of the ground set with the labels
`none, 0, …, k - 1`. A column is a function `w` from the ground set to `Fin N`. In every block we
take the `w`-smallest element, where ties are broken by the order of the ground set. This file
contains the resulting transversals and the probabilities needed for random columns.
-/

namespace ShatteredMatchings

open Finset

variable {X : Type*} [Fintype X] [LinearOrder X] {r k N : ℕ}

/-- Labellings that represent `r`-systems of size `k`. The label `none` marks the elements outside
the system. -/
abbrev Lab (X : Type*) [Fintype X] (r k : ℕ) : Type _ :=
  {l : X → Option (Fin k) // ∀ i, #{x | l x = some i} = r}

/-- The block with label `i`. -/
def Lab.block (l : Lab X r k) (i : Fin k) : Finset X := {x | l.1 x = some i}

/-- The elements of the labelled system. -/
def Lab.supp (l : Lab X r k) : Finset X := {x | l.1 x ≠ none}

/-- `x` is the smallest element of its block, with ties broken by the order of `X`. -/
def IsMin (l : Lab X r k) (w : X → Fin N) (x : X) : Prop :=
  ∀ x', l.1 x' = l.1 x → x' ≠ x → w x < w x' ∨ (w x = w x' ∧ x < x')

noncomputable instance (l : Lab X r k) (w : X → Fin N) (x : X) : Decidable (IsMin l w x) :=
  Classical.propDecidable _

/-- The smallest elements of the blocks. -/
noncomputable def mins (l : Lab X r k) (w : X → Fin N) : Finset X := {x ∈ l.supp | IsMin l w x}

/-- The elements of the system that are not smallest in their blocks. -/
noncomputable def rest (l : Lab X r k) (w : X → Fin N) : Finset X := {x ∈ l.supp | ¬ IsMin l w x}

omit [LinearOrder X] in
lemma Lab.mem_block {l : Lab X r k} {i : Fin k} {x : X} : x ∈ l.block i ↔ l.1 x = some i := by
  simp [Lab.block]

omit [LinearOrder X] in
lemma Lab.mem_supp {l : Lab X r k} {x : X} : x ∈ l.supp ↔ ∃ i, x ∈ l.block i := by
  simp [Lab.supp, Lab.mem_block, Option.ne_none_iff_exists']

omit [LinearOrder X] in
lemma Lab.card_block (l : Lab X r k) (i : Fin k) : #(l.block i) = r := l.2 i

omit [LinearOrder X] in
lemma Lab.block_disjoint (l : Lab X r k) {i j : Fin k} (h : i ≠ j) :
    Disjoint (l.block i) (l.block j) :=
  disjoint_left.2 fun _ hx hx' => h (Option.some_injective _
    ((Lab.mem_block.1 hx).symm.trans (Lab.mem_block.1 hx')))

lemma Lab.supp_eq (l : Lab X r k) : l.supp = univ.biUnion l.block := by
  ext x; simp [Lab.mem_supp]

lemma Lab.card_supp (l : Lab X r k) : #l.supp = r * k := by
  rw [l.supp_eq, card_biUnion fun i _ j _ h => l.block_disjoint h]
  simp [l.card_block, mul_comm]

lemma mem_mins {l : Lab X r k} {w : X → Fin N} {x : X} :
    x ∈ mins l w ↔ x ∈ l.supp ∧ IsMin l w x := by
  classical
  simp [mins]

lemma mem_rest {l : Lab X r k} {w : X → Fin N} {x : X} :
    x ∈ rest l w ↔ x ∈ l.supp ∧ ¬ IsMin l w x := by
  classical
  simp [rest]

lemma IsMin.unique {l : Lab X r k} {w : X → Fin N} {x y : X} (hx : IsMin l w x)
    (hy : IsMin l w y) (h : l.1 x = l.1 y) : x = y := by
  by_contra hne
  rcases hx y h.symm (Ne.symm hne) with h1 | ⟨h1, h2⟩ <;>
    rcases hy x h hne with h3 | ⟨h3, h4⟩
  · exact lt_asymm h1 h3
  · exact absurd h3 h1.ne'
  · exact absurd h1 h3.ne'
  · exact lt_asymm h2 h4

lemma exists_isMin (hr : 1 ≤ r) (l : Lab X r k) (w : X → Fin N) (i : Fin k) :
    ∃ x ∈ l.block i, IsMin l w x := by
  obtain ⟨x, hx, hmin⟩ := exists_min_image (l.block i) (fun x => toLex (w x, x))
    (card_pos.1 (by rw [l.card_block]; exact hr))
  refine ⟨x, hx, fun x' h hne => ?_⟩
  have := hmin x' (Lab.mem_block.2 (h.trans (Lab.mem_block.1 hx)))
  rw [Prod.Lex.toLex_le_toLex] at this
  rcases this with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, lt_of_le_of_ne h2 hne.symm⟩

/-! ### From labellings to systems -/

/-- Every `r`-system of size `k` is given by a labelling. -/
lemma exists_lab {M : Finset (Finset X)} (hM : IsSystem r M) (hk : #M = k) :
    ∃ l : Lab X r k, M = univ.image l.block := by
  classical
  let e := M.equivFinOfCardEq hk
  have huniq : ∀ A ∈ M, ∀ B ∈ M, ∀ y, y ∈ A → y ∈ B → A = B := by
    intro A hA B hB y hyA hyB
    by_contra hAB
    exact disjoint_left.1 (hM.2 hA hB hAB) hyA hyB
  let f : X → Option (Fin k) := fun x => if h : ∃ A : M, x ∈ A.1 then some (e h.choose) else none
  have hf : ∀ x i, f x = some i ↔ x ∈ (e.symm i).1 := by
    intro x i
    by_cases h : ∃ A : M, x ∈ A.1
    · have h1 := h.choose_spec
      simp only [f, h, dite_true, Option.some.injEq]
      constructor
      · intro h2; rw [← h2]; simpa using h1
      · intro h2
        rw [← e.symm.injective.eq_iff, Equiv.symm_apply_apply]
        exact Subtype.ext (huniq _ h.choose.2 _ (e.symm i).2 x h1 h2)
    · simp only [f, h, dite_false, reduceCtorEq, false_iff]
      exact fun h2 => h ⟨_, h2⟩
  have hb : ∀ i, ({x | f x = some i} : Finset X) = (e.symm i).1 := fun i => by
    ext x; simp [hf]
  refine ⟨⟨f, fun i => by rw [hb]; exact hM.1 _ (e.symm i).2⟩, ?_⟩
  ext A
  simp only [Lab.block, mem_image, mem_univ, true_and, hb]
  exact ⟨fun hA => ⟨e ⟨A, hA⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e.symm i).2⟩

lemma Lab.verts_eq (l : Lab X r k) : verts (univ.image l.block) = l.supp := by
  ext x; simp [mem_verts, Lab.mem_supp]

lemma isTransversal_mins (hr : 1 ≤ r) (l : Lab X r k) (w : X → Fin N) :
    IsTransversal (univ.image l.block) (mins l w) := by
  refine ⟨fun x hx => by rw [l.verts_eq]; exact (mem_mins.1 hx).1, fun A hA => ?_⟩
  obtain ⟨i, _, rfl⟩ := mem_image.1 hA
  obtain ⟨x, hx, hmin⟩ := exists_isMin hr l w i
  rw [card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [mem_inter, mem_singleton, mem_mins]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact h1.unique hmin ((Lab.mem_block.1 h2).trans (Lab.mem_block.1 hx).symm)
  · rintro rfl
    exact ⟨⟨Lab.mem_supp.2 ⟨i, hx⟩, hmin⟩, hx⟩

lemma supp_sdiff_mins (l : Lab X r k) (w : X → Fin N) : l.supp \ mins l w = rest l w := by
  ext x; simp only [mem_sdiff, mem_mins, mem_rest]; tauto

/-- Lemma 2 for columns. -/
theorem not_guarantee_of_columns (hr : 1 ≤ r) (c : Lab X r k → X → Fin N)
    (h : ∀ l l', ¬ Disjoint (rest l (c l)) (rest l' (c l'))) :
    ¬ Guarantee (α := X) IsMaxIntersecting r k := by
  classical
  have hex : ∀ M : Finset (Finset X), ∃ S, IsSystem r M → #M = k →
      ∃ l : Lab X r k, M = univ.image l.block ∧ S = mins l (c l) := by
    intro M
    by_cases hM : IsSystem r M ∧ #M = k
    · obtain ⟨l, hl⟩ := exists_lab hM.1 hM.2
      exact ⟨_, fun _ _ => ⟨l, hl, rfl⟩⟩
    · exact ⟨∅, fun h1 h2 => (hM ⟨h1, h2⟩).elim⟩
  choose S hS using hex
  refine not_guarantee_of_crossing S (fun M h1 h2 => ?_) fun M M' h1 h2 h1' h2' => ?_
  · obtain ⟨l, hl, hs⟩ := hS M h1 h2
    rw [hs]; conv => arg 1; rw [hl]
    exact isTransversal_mins hr l (c l)
  · obtain ⟨l, hl, hs⟩ := hS M h1 h2
    obtain ⟨l', hl', hs'⟩ := hS M' h1' h2'
    rw [hs, hs']
    conv => arg 1; arg 1; arg 1; rw [hl]
    conv => arg 1; arg 2; arg 1; rw [hl']
    rw [l.verts_eq, l'.verts_eq, supp_sdiff_mins, supp_sdiff_mins]
    exact h l l'

/-- Lemma 8 for columns. -/
theorem not_guarantee_slice_of_columns {h : ℕ} (hX : Fintype.card X = 2 * h) (hr : 1 ≤ r)
    (c : Lab X r k → X → Fin N)
    (hc : ∀ l l', ¬ Disjoint (rest l (c l)) (rest l' (c l')) ∨
      ¬ Disjoint (mins l (c l)) (mins l' (c l'))) :
    ¬ Guarantee (α := X) (IsMaxIntersectingSlice h) r k := by
  classical
  have hex : ∀ M : Finset (Finset X), ∃ S, IsSystem r M → #M = k →
      ∃ l : Lab X r k, M = univ.image l.block ∧ S = mins l (c l) := by
    intro M
    by_cases hM : IsSystem r M ∧ #M = k
    · obtain ⟨l, hl⟩ := exists_lab hM.1 hM.2
      exact ⟨_, fun _ _ => ⟨l, hl, rfl⟩⟩
    · exact ⟨∅, fun h1 h2 => (hM ⟨h1, h2⟩).elim⟩
  choose S hS using hex
  refine not_guarantee_slice_of_crossing hX S (fun M h1 h2 => ?_) fun M M' h1 h2 h1' h2' => ?_
  · obtain ⟨l, hl, hs⟩ := hS M h1 h2
    rw [hs]; conv => arg 1; rw [hl]
    exact isTransversal_mins hr l (c l)
  · obtain ⟨l, hl, hs⟩ := hS M h1 h2
    obtain ⟨l', hl', hs'⟩ := hS M' h1' h2'
    rw [hs, hs']
    conv => arg 1; arg 1; arg 1; arg 1; rw [hl]
    conv => arg 1; arg 1; arg 2; arg 1; rw [hl']
    rw [l.verts_eq, l'.verts_eq, supp_sdiff_mins, supp_sdiff_mins]
    exact hc l l'

/-- There are at most `n ^ n` labellings. -/
lemma card_lab_le (hr : 2 ≤ r) : Fintype.card (Lab X r k) ≤ Fintype.card X ^ Fintype.card X := by
  classical
  rcases isEmpty_or_nonempty (Lab X r k) with h | ⟨⟨l⟩⟩
  · simp
  have h1 : r * k ≤ Fintype.card X := by rw [← l.card_supp]; exact card_le_univ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, zero_add, one_pow]
    rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | h0
    · simp [h0]
    · exact Nat.one_le_pow _ _ h0
  · refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    exact Nat.pow_le_pow_left (by nlinarith) _

/-! ### Tail bounds for random columns -/

section Tails

variable {V : Type*} [Fintype V] [Nonempty V]

omit [Fintype X] [LinearOrder X] [Fintype V] [Nonempty V] in
lemma count_eq_sum (C : Finset X) (p : V → Prop) [DecidablePred p] (w : X → V) :
    (#{x ∈ C | p (w x)} : ℝ) = ∑ x ∈ C, if p (w x) then (1 : ℝ) else 0 := by
  rw [card_filter]; push_cast; rfl

omit [Nonempty V] in
lemma avg_ite (p : V → Prop) [DecidablePred p] : avg (fun v => if p v then (1 : ℝ) else 0) = pr p := by
  simp only [pr]; congr 1; funext v; congr

lemma count_upper (C : Finset X) (p : V → Prop) [DecidablePred p] {μ M t : ℝ}
    (hμ : #C * pr p ≤ μ) (hM : μ ≤ M) (hMpos : 0 < M) (ht : 0 ≤ t) (htM : t ≤ 2 * M) :
    pr (fun w : X → V => μ + t ≤ #{x ∈ C | p (w x)}) ≤ Real.exp (-(t ^ 2 / (4 * M))) := by
  simp only [count_eq_sum]
  refine chernoff_upper C (S := fun x => {x})
    (Q := fun x (w : X → V) => if p (w x) then (1 : ℝ) else 0)
    (fun x _ a b h => by simp only [h x rfl]) (fun a _ b _ hab => by simpa using hab)
    (fun x _ w => by split_ifs <;> norm_num) (fun x _ w => by split_ifs <;> norm_num)
    ?_ hM hMpos ht htM
  refine le_trans (le_of_eq ?_) hμ
  rw [sum_congr rfl fun x _ => (avg_coord x fun v => if p v then (1 : ℝ) else 0).trans (avg_ite p)]
  simp

lemma count_lower (C : Finset X) (p : V → Prop) [DecidablePred p] {μ M t : ℝ}
    (hμ : μ ≤ #C * pr p) (hM : #C * pr p ≤ M) (hMpos : 0 < M) (ht : 0 ≤ t) :
    pr (fun w : X → V => (#{x ∈ C | p (w x)} : ℝ) ≤ μ - t) ≤ Real.exp (-(t ^ 2 / (2 * M))) := by
  simp only [count_eq_sum]
  have h : ∑ x ∈ C, avg (fun w : X → V => if p (w x) then (1 : ℝ) else 0) = #C * pr p := by
    rw [sum_congr rfl fun x _ =>
      (avg_coord x fun v => if p v then (1 : ℝ) else 0).trans (avg_ite p)]
    simp
  exact chernoff_lower C (S := fun x => {x})
    (Q := fun x (w : X → V) => if p (w x) then (1 : ℝ) else 0)
    (fun x _ a b h => by simp only [h x rfl]) (fun a _ b _ hab => by simpa using hab)
    (fun x _ w => by split_ifs <;> norm_num) (fun x _ w => by split_ifs <;> norm_num)
    (h ▸ hμ) (h ▸ hM) hMpos ht

omit [LinearOrder X] in
lemma Lab.pairwiseDisjoint (l : Lab X r k) :
    ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint fun i => (l.block i : Set X) :=
  fun _ _ _ _ h => disjoint_coe.2 (l.block_disjoint h)

/-- Upper tail for the number of blocks with a property. -/
lemma blocks_upper (l : Lab X r k) (p : Fin k → (X → V) → Prop)
    [∀ i w, Decidable (p i w)] (hp : ∀ i, DependsOn (p i) (l.block i)) {μ M t : ℝ}
    (hμ : ∑ i, pr (p i) ≤ μ) (hM : μ ≤ M) (hMpos : 0 < M) (ht : 0 ≤ t) (htM : t ≤ 2 * M) :
    pr (fun w : X → V => μ + t ≤ #{i | p i w}) ≤ Real.exp (-(t ^ 2 / (4 * M))) := by
  have h : ∀ w, (#{i | p i w} : ℝ) = ∑ i, if p i w then (1 : ℝ) else 0 := fun w => by
    rw [card_filter]; push_cast; rfl
  simp only [h]
  refine chernoff_upper univ (S := fun i => (l.block i : Set X))
    (Q := fun i (w : X → V) => if p i w then (1 : ℝ) else 0)
    (fun i _ a b h => by simp only [hp i h]) l.pairwiseDisjoint
    (fun x _ w => by split_ifs <;> norm_num) (fun x _ w => by split_ifs <;> norm_num)
    ?_ hM hMpos ht htM
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hμ
  simp only [pr]; congr 1; funext v; congr

/-- The number of labelled elements in a set, block by block. -/
lemma Lab.sum_block (l : Lab X r k) (C : Finset X) (hC : C ⊆ l.supp) (f : X → ℝ) :
    ∑ i, ∑ x ∈ l.block i with x ∈ C, f x = ∑ x ∈ C, f x := by
  rw [← sum_biUnion fun i _ j _ h => disjoint_filter_filter (l.block_disjoint h)]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => (Lab.mem_supp.1 (hC h)).imp fun _ hi => ⟨hi, h⟩⟩

/-- Lower tail for the number of elements of a set with a property that is decided within the
block of the element. -/
lemma block_count_lower [Nonempty X] (hr : 1 ≤ r) (l : Lab X r k) (C : Finset X)
    (hC : C ⊆ l.supp) (P : (X → V) → X → Prop) [∀ w x, Decidable (P w x)]
    (hP : ∀ i, ∀ x ∈ l.block i, DependsOn (fun w => P w x) (l.block i)) {ρ μ t : ℝ}
    (hρ : ∀ x ∈ C, ρ ≤ pr (fun w => P w x)) (hμ : μ ≤ #C * ρ) (ht : 0 ≤ t) :
    pr (fun w : X → V => (#{x ∈ C | P w x} : ℝ) ≤ μ - t) ≤
      Real.exp (-(t ^ 2 / (2 * r ^ 2 * Fintype.card X))) := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  let Q : Fin k → (X → V) → ℝ := fun i w =>
    (∑ x ∈ l.block i with x ∈ C, if P w x then (1 : ℝ) else 0) / r
  have hQ1 : ∀ w, ∑ i, Q i w = #{x ∈ C | P w x} / r := fun w => by
    simp only [Q]
    rw [← sum_div, l.sum_block C hC (fun x => if P w x then (1 : ℝ) else 0), card_filter]
    push_cast; rfl
  have hQ2 : ∑ i, avg (Q i) = (∑ x ∈ C, pr (fun w => P w x)) / r := by
    rw [← l.sum_block C hC, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have h1 : Q i = fun w => (1 / r : ℝ) * ∑ x ∈ l.block i with x ∈ C,
        if P w x then (1 : ℝ) else 0 := by
      funext w; simp only [Q]; ring
    rw [h1, avg_mul_left, avg_sum, one_div, inv_mul_eq_div]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [pr]; congr 1; funext w; congr
  have h0 : ∀ i w, 0 ≤ Q i w := fun i w =>
    div_nonneg (sum_nonneg fun x _ => by split_ifs <;> norm_num) hr0.le
  have h1 : ∀ i w, Q i w ≤ 1 := fun i w => by
    rw [div_le_one hr0]
    calc _ ≤ ∑ x ∈ l.block i with x ∈ C, (1 : ℝ) :=
          sum_le_sum fun x _ => by split_ifs <;> norm_num
      _ ≤ r := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (card_le_card (filter_subset _ _)).trans (l.card_block i).le
  have hlow : μ / r ≤ ∑ i, avg (Q i) := by
    rw [hQ2]
    refine div_le_div_of_nonneg_right (hμ.trans ?_) hr0.le
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hρ
  have hup : ∑ i, avg (Q i) ≤ Fintype.card X := by
    rw [hQ2, div_le_iff₀ hr0]
    calc ∑ x ∈ C, pr (fun w => P w x) ≤ ∑ x ∈ C, 1 := sum_le_sum fun x _ => pr_le_one _
      _ = #C := by simp
      _ ≤ Fintype.card X := by exact_mod_cast card_le_univ _
      _ ≤ _ := le_mul_of_one_le_right hn.le hr1
  have key := chernoff_lower univ (S := fun i => (l.block i : Set X)) (Q := Q)
    (fun i _ a b h => by
      simp only [Q]
      congr 1
      refine sum_congr rfl fun x hx => ?_
      simp only [iff_of_eq (hP i x (mem_filter.1 hx).1 h)])
    l.pairwiseDisjoint (fun i _ => h0 i) (fun i _ => h1 i) hlow hup hn
    (div_nonneg ht hr0.le)
  refine (pr_mono fun w hw => ?_).trans (key.trans (le_of_eq ?_))
  · rw [hQ1, ← sub_div]
    exact div_le_div_of_nonneg_right hw hr0.le
  · congr 2; field_simp

end Tails

/-! ### The smallest element of a block -/

lemma dependsOn_isMin (l : Lab X r k) {i : Fin k} {x : X} (hx : x ∈ l.block i) :
    DependsOn (fun w : X → Fin N => IsMin l w x) (l.block i) := by
  intro a b h
  refine propext (forall_congr' fun x' => forall_congr' fun hx' => ?_)
  rw [h x hx, h x' (Lab.mem_block.2 (hx'.trans (Lab.mem_block.1 hx)))]

lemma pr_ge [NeZero N] {u : ℕ} (hu : u ≤ N) :
    pr (fun v : Fin N => u ≤ (v : ℕ)) = ((N : ℝ) - u) / N := by
  rw [pr_eq_card, Fintype.card_fin]
  congr 1
  have h : #{v : Fin N | u ≤ (v : ℕ)} = N - u := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun v => (v : ℕ) < u)
    simp only [not_lt, card_univ, Fintype.card_fin] at h1
    have h2 : #{v : Fin N | (v : ℕ) < u} = u := by
      rw [Fin.card_filter_val_lt]; exact min_eq_right hu
    omega
  rw [h, Nat.cast_sub hu]

lemma pr_eq_value [NeZero N] (v : Fin N) : pr (fun u : Fin N => u = v) = 1 / N := by
  rw [pr_eq_card, filter_eq', ite_eq_left (mem_univ v)]; simp

/-- The probability that `x` has the value `v` and all other elements of its block have values at
least `u`. -/
lemma pr_value_and_ge [NeZero N] (l : Lab X r k) {i : Fin k} {x : X} (hx : x ∈ l.block i)
    (v : Fin N) {u : ℕ} (hu : u ≤ N) :
    pr (fun w : X → Fin N => w x = v ∧ ∀ x' ∈ l.block i, x' ≠ x → u ≤ (w x' : ℕ)) =
      1 / N * (((N : ℝ) - u) / N) ^ (r - 1) := by
  have h1 := pr_forall_coord (V := Fin N) (l.block i)
    (fun x' a => if x' = x then a = v else u ≤ (a : ℕ))
  have h2 : ∀ w : X → Fin N, (w x = v ∧ ∀ x' ∈ l.block i, x' ≠ x → u ≤ (w x' : ℕ)) ↔
      ∀ x' ∈ l.block i, if x' = x then w x' = v else u ≤ (w x' : ℕ) := by
    intro w
    constructor
    · rintro ⟨h, h'⟩ x' hx'
      split_ifs with he
      · rw [he, h]
      · exact h' x' hx' he
    · intro h
      refine ⟨by simpa using h x hx, fun x' hx' hne => by simpa [hne] using h x' hx'⟩
  rw [pr_congr h2, h1, ← mul_prod_erase _ _ hx]
  simp only [ite_true]
  rw [pr_eq_value, prod_congr rfl (g := fun _ => ((N : ℝ) - u) / N) fun x' hx' => ?_, prod_const,
    card_erase_of_mem hx, l.card_block]
  simp only [ne_of_mem_erase hx', ite_false]
  exact pr_ge hu

lemma pow_add_mul_pow_le (a q : ℕ) : a ^ (q + 1) + (q + 1) * a ^ q ≤ (a + 1) ^ (q + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc a ^ (q + 1 + 1) + (q + 1 + 1) * a ^ (q + 1)
        ≤ (a ^ (q + 1) + (q + 1) * a ^ q) * (a + 1) := by
          have : 0 ≤ (q + 1) * a ^ q := Nat.zero_le _
          ring_nf; ring_nf at this; omega
      _ ≤ (a + 1) ^ (q + 1) * (a + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

lemma sum_pow_le (a q : ℕ) :
    (q + 1) * ∑ j ∈ range a, (j + 1) ^ q ≤ a ^ (q + 1) + (q + 1) * a ^ q := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, mul_add]
    have := pow_add_mul_pow_le a q
    omega

/-- The probability that an element has the value `v` and is not the smallest of its block. -/
lemma le_pr_value_not_isMin [NeZero N] (l : Lab X r k) {x : X} (hx : x ∈ l.supp) (v : Fin N) :
    1 / N * (1 - (((N : ℝ) - (v : ℕ)) / N) ^ (r - 1)) ≤
      pr (fun w : X → Fin N => w x = v ∧ ¬ IsMin l w x) := by
  obtain ⟨i, hi⟩ := Lab.mem_supp.1 hx
  have h1 := pr_or (fun w : X → Fin N => w x = v ∧ ¬ IsMin l w x)
    (fun w => w x = v ∧ ∀ x' ∈ l.block i, x' ≠ x → (v : ℕ) ≤ (w x' : ℕ))
  have h2 : pr (fun w : X → Fin N => w x = v) ≤ pr (fun w : X → Fin N =>
      (w x = v ∧ ¬ IsMin l w x) ∨
        (w x = v ∧ ∀ x' ∈ l.block i, x' ≠ x → (v : ℕ) ≤ (w x' : ℕ))) := by
    refine pr_mono fun w hw => ?_
    by_cases hm : IsMin l w x
    · refine Or.inr ⟨hw, fun x' hx' hne => ?_⟩
      rcases hm x' ((Lab.mem_block.1 hx').trans (Lab.mem_block.1 hi).symm) hne with h | h
      · exact hw ▸ Fin.le_def.1 h.le
      · exact hw ▸ Fin.le_def.1 h.1.le
    · exact Or.inl ⟨hw, hm⟩
  rw [pr_value_and_ge l hi v v.2.le] at h1
  rw [pr_coord x (fun u => u = v), pr_eq_value] at h2
  linarith

/-- The probability that an element has the value `v` and is the smallest of its block. -/
lemma le_pr_value_isMin [NeZero N] (l : Lab X r k) {x : X} (hx : x ∈ l.supp) (v : Fin N) :
    1 / N * (((N : ℝ) - ((v : ℕ) + 1 : ℕ)) / N) ^ (r - 1) ≤
      pr (fun w : X → Fin N => w x = v ∧ IsMin l w x) := by
  obtain ⟨i, hi⟩ := Lab.mem_supp.1 hx
  rw [← pr_value_and_ge l hi v (u := (v : ℕ) + 1) v.2]
  refine pr_mono fun w hw => ⟨hw.1, fun x' hx' hne => Or.inl ?_⟩
  have := hw.2 x' (Lab.mem_block.2 (hx'.trans (Lab.mem_block.1 hi))) hne
  rw [hw.1]
  exact Fin.lt_def.2 this

/-- An element is the smallest of its block with probability at most `1 / r + 1 / N`. -/
lemma pr_isMin_le [NeZero N] (hr : 1 ≤ r) (l : Lab X r k) {i : Fin k} {x : X}
    (hx : x ∈ l.block i) :
    pr (fun w : X → Fin N => IsMin l w x) ≤ 1 / r + 1 / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have h1 : pr (fun w : X → Fin N => IsMin l w x) ≤
      ∑ v : Fin N, 1 / N * (((N : ℝ) - (v : ℕ)) / N) ^ q := by
    refine (pr_mono (q := fun w => ∃ v : Fin N, w x = v ∧
      ∀ x' ∈ l.block i, x' ≠ x → (v : ℕ) ≤ (w x' : ℕ)) fun w hw => ⟨w x, rfl, ?_⟩).trans
      ((pr_exists _).trans (le_of_eq (sum_congr rfl fun v _ => ?_)))
    · intro x' hx' hne
      rcases hw x' ((Lab.mem_block.1 hx').trans (Lab.mem_block.1 hx).symm) hne with h | h
      · exact Fin.le_def.1 h.le
      · exact Fin.le_def.1 h.1.le
    · rw [pr_value_and_ge l hx v v.2.le, Nat.add_sub_cancel]
  refine h1.trans ?_
  have h2 : ∑ v : Fin N, 1 / N * (((N : ℝ) - (v : ℕ)) / N) ^ q =
      (∑ j ∈ range N, ((j : ℝ) + 1) ^ q) / N ^ (q + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun v => 1 / N * (((N : ℝ) - (v : ℕ)) / N) ^ q) N,
      ← sum_range_reflect, sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ N := mem_range.1 hj
    have : ((N - 1 - j : ℕ) : ℝ) = N - 1 - j := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, show (N : ℝ) - (N - 1 - j) = j + 1 by ring, div_pow, pow_succ]
    field_simp
  have h3 : ((q : ℝ) + 1) * ∑ j ∈ range N, ((j : ℝ) + 1) ^ q ≤ N ^ (q + 1) + (q + 1) * N ^ q := by
    exact_mod_cast sum_pow_le N q
  rw [h2, div_le_iff₀ (by positivity)]
  have hq : (0 : ℝ) < q + 1 := by positivity
  push_cast
  calc ∑ j ∈ range N, ((j : ℝ) + 1) ^ q
      ≤ (N ^ (q + 1) + (q + 1) * N ^ q) / (q + 1) := by
        rw [le_div_iff₀ hq, mul_comm]; exact h3
    _ = (1 / (q + 1) + 1 / N) * N ^ (q + 1) := by
        rw [pow_succ]; field_simp

end ShatteredMatchings
