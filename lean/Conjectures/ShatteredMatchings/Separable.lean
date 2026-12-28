import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separable families and disjointly representable sets

The exact number of subsets of an `n`-element set that forces a `t`-separable family, with a proof
of Dilworth's theorem for finite preorders, and the exact number that forces `t` disjointly
representable members (Füredi and Quinn).
-/

namespace ShatteredMatchings

open Finset

variable {α : Type*}

/-- A family is `t`-separable if some `t`-element set `T` has the property that for every ordered
pair of different elements of `T` some member contains the first and not the second element. -/
def IsSeparable (t : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ T : Finset α, #T = t ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ A ∈ F, x ∈ A ∧ y ∉ A

/-- The least `s` such that every family of at least `s` subsets of an `n`-element set is
`t`-separable. -/
noncomputable def sepNum (n t : ℕ) : ℕ :=
  sInf {s | ∀ F : Finset (Finset (Fin n)), s ≤ #F → IsSeparable t F}

/-- A family has `t` disjointly representable members if there are members `A 1, …, A t` and
elements `x 1, …, x t` such that `x i` belongs to `A j` exactly if `i = j`. -/
def IsRepresentable (t : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ (A : Fin t → Finset α) (x : Fin t → α), (∀ i, A i ∈ F) ∧ ∀ i j, x i ∈ A j ↔ i = j

/-- The least `s` such that every family of at least `s` subsets of an `n`-element set has `t`
disjointly representable members. -/
noncomputable def repNum (n t : ℕ) : ℕ :=
  sInf {s | ∀ F : Finset (Finset (Fin n)), s ≤ #F → IsRepresentable t F}

/-! ### Dilworth's theorem -/

/-- No `w` pairwise incomparable elements in `s`. -/
def NoAntichain [Preorder α] (w : ℕ) (s : Finset α) : Prop :=
  ∀ T ⊆ s, #T = w → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x ≤ y

/-- A chain through a maximal element whose removal lowers the width (Galvin). -/
lemma exists_chain_removal [Preorder α] [DecidableEq α] {w : ℕ} {s : Finset α} {a : α}
    (ha : a ∈ s) (hmax : ∀ x ∈ s, a ≤ x → x ≤ a) (hs : NoAntichain (w + 1) s)
    {col : α → ℕ} (hcol : ∀ x ∈ s.erase a, col x < w)
    (hchain : ∀ x ∈ s.erase a, ∀ y ∈ s.erase a, col x = col y → x ≤ y ∨ y ≤ x) :
    ∃ K ⊆ s, a ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x ≤ y ∨ y ≤ x) ∧ NoAntichain w (s \ K) := by
  classical
  by_cases h0 : NoAntichain w (s.erase a)
  · refine ⟨{a}, by simpa using ha, mem_singleton_self a, fun x hx y hy => ?_, ?_⟩
    · rw [mem_singleton.1 hx, mem_singleton.1 hy]; exact Or.inl le_rfl
    · rwa [sdiff_singleton_eq_erase]
  -- `w`-element antichains
  let Anti : Finset α → Prop := fun T => T ⊆ s.erase a ∧ #T = w ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ≤ y
  obtain ⟨T0, hT0⟩ : ∃ T, Anti T := by
    simp only [NoAntichain, not_forall] at h0
    obtain ⟨T, h1, h2, h3⟩ := h0
    push Not at h3
    exact ⟨T, h1, h2, h3⟩
  have hhit : ∀ T, Anti T → ∀ i < w, ∃ x ∈ T, col x = i := by
    intro T ⟨h1, h2, h3⟩ i hi
    have hinj : Set.InjOn col T := by
      intro x hx y hy hxy
      by_contra hne
      rcases hchain x (h1 hx) y (h1 hy) hxy with h | h
      · exact h3 x hx y hy hne h
      · exact h3 y hy x hx (Ne.symm hne) h
    have himg : T.image col = range w :=
      eq_of_subset_of_card_le (fun j hj => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
        exact mem_range.2 (hcol x (h1 hx))) (by rw [card_image_of_injOn hinj, h2, card_range])
    exact mem_image.1 (himg ▸ mem_range.2 hi)
  -- the largest element of each colour on an antichain
  have hbest : ∀ i : Fin w, ∃ x, x ∈ s.erase a ∧ col x = i ∧ (∃ T, Anti T ∧ x ∈ T) ∧
      ∀ z T, Anti T → z ∈ T → col z = i → z ≤ x := by
    intro i
    let S : Finset α := {x ∈ s.erase a | col x = i ∧ ∃ T, Anti T ∧ x ∈ T}
    obtain ⟨y, hy, hyi⟩ := hhit T0 hT0 i i.2
    obtain ⟨x, hx⟩ := S.exists_maximal ⟨y, mem_filter.2 ⟨hT0.1 hy, hyi, T0, hT0, hy⟩⟩
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx.1
    refine ⟨x, h1, h2, h3, fun z T hT hz hzi => ?_⟩
    rcases hchain z (hT.1 hz) x h1 (hzi.trans h2.symm) with h | h
    · exact h
    · exact hx.2 (mem_filter.2 ⟨hT.1 hz, hzi, T, hT, hz⟩) h
  choose x hxs hxi hxT hxmax using hbest
  have hxinj : Function.Injective x := fun i j h => Fin.ext (by rw [← hxi i, ← hxi j, h])
  have hanti : ∀ i j, i ≠ j → ¬ x i ≤ x j := by
    intro i j hij hle
    obtain ⟨T, hT, hxjT⟩ := hxT j
    obtain ⟨y, hy, hyi⟩ := hhit T hT i i.2
    have hyx : y ≤ x j := (hxmax i y T hT hy hyi).trans hle
    refine hT.2.2 y hy (x j) hxjT (fun h => hij (Fin.ext ?_)) hyx
    rw [← hyi, h, hxi]
  have hane : ∀ i, x i ≠ a := fun i => ne_of_mem_erase (hxs i)
  obtain ⟨i, hi⟩ : ∃ i, x i ≤ a := by
    have hcard : #(insert a (univ.image x)) = w + 1 := by
      rw [card_insert_of_notMem, card_image_of_injective _ hxinj, card_univ, Fintype.card_fin]
      simpa using hane
    obtain ⟨y, hy, z, hz, hyz, hle⟩ := hs _ (by
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact ha
      · obtain ⟨i, _, rfl⟩ := mem_image.1 hy
        exact mem_of_mem_erase (hxs i)) hcard
    rcases mem_insert.1 hy with rfl | hy' <;> rcases mem_insert.1 hz with h | hz'
    · exact (hyz h.symm).elim
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hz'
      exact ⟨i, hmax _ (mem_of_mem_erase (hxs i)) hle⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hy'
      exact ⟨i, h ▸ hle⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hy'
      obtain ⟨j, _, rfl⟩ := mem_image.1 hz'
      exact (hanti i j (fun h => hyz (h ▸ rfl)) hle).elim
  refine ⟨insert a {z ∈ s.erase a | col z = i ∧ z ≤ x i}, ?_, mem_insert_self _ _, ?_, ?_⟩
  · intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact ha
    · exact mem_of_mem_erase (mem_filter.1 hz).1
  · intro y hy z hz
    rcases mem_insert.1 hy with rfl | hy <;> rcases mem_insert.1 hz with rfl | hz
    · exact Or.inl le_rfl
    · exact Or.inr ((mem_filter.1 hz).2.2.trans hi)
    · exact Or.inl ((mem_filter.1 hy).2.2.trans hi)
    · have h1 := mem_filter.1 hy
      have h2 := mem_filter.1 hz
      exact hchain y h1.1 z h2.1 (h1.2.1.trans h2.2.1.symm)
  · intro T hT hTw
    by_contra hcon
    push Not at hcon
    have hTs : T ⊆ s.erase a := fun z hz => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 (hT hz)
      exact mem_erase.2 ⟨fun h => h2 (h ▸ mem_insert_self _ _), h1⟩
    have hTA : Anti T := ⟨hTs, hTw, hcon⟩
    obtain ⟨y, hy, hyi⟩ := hhit T hTA i i.2
    exact (mem_sdiff.1 (hT hy)).2 (mem_insert_of_mem (mem_filter.2
      ⟨hTs hy, hyi, hxmax i y T hTA hy hyi⟩))

/-- Dilworth's theorem for finite sets in a preorder: without `w + 1` pairwise incomparable
elements the set is a union of `w` chains. -/
theorem dilworth [Preorder α] (s : Finset α) (w : ℕ) (hs : NoAntichain (w + 1) s) :
    ∃ col : α → ℕ, (∀ x ∈ s, col x < w) ∧
      ∀ x ∈ s, ∀ y ∈ s, col x = col y → x ≤ y ∨ y ≤ x := by
  classical
  induction hn : #s using Nat.strong_induction_on generalizing s w with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨a, ha⟩ := s.exists_maximal hne
    have hsub : NoAntichain (w + 1) (s.erase a) := fun T hT => hs T (hT.trans (erase_subset _ _))
    obtain ⟨col, h1, h2⟩ := ih _ (card_erase_lt_of_mem ha.1) (s.erase a) w hsub rfl
    obtain ⟨K, hKs, haK, hK, hKw⟩ := exists_chain_removal ha.1 (fun x hx h => ha.2 hx h) hs h1 h2
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := by
      rcases w with _ | v
      · obtain ⟨x, hx, y, hy, hxy, -⟩ := hs {a} (by simpa using ha.1) (by simp)
        exact (hxy ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm)).elim
      · exact ⟨v, rfl⟩
    have hlt : #(s \ K) < #s :=
      card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.1 (h ha.1)).2 haK⟩
    obtain ⟨c, h3, h4⟩ := ih _ hlt (s \ K) v hKw rfl
    refine ⟨fun x => if x ∈ K then v else c x, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · dsimp only
      split_ifs with h
      · omega
      · have := h3 x (mem_sdiff.2 ⟨hx, h⟩); omega
    · by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
      · exact hK x hxK y hyK
      · have := h3 y (mem_sdiff.2 ⟨hy, hyK⟩)
        simp only [hxK, hyK, ite_true, ite_false] at hxy
        omega
      · have := h3 x (mem_sdiff.2 ⟨hx, hxK⟩)
        simp only [hxK, hyK, ite_true, ite_false] at hxy
        omega
      · simp only [hxK, hyK, ite_false] at hxy
        exact h4 x (mem_sdiff.2 ⟨hx, hxK⟩) y (mem_sdiff.2 ⟨hy, hyK⟩) hxy

/-! ### The balanced product -/

lemma tangent_le (f x : ℕ) : ((x : ℝ) + 1) * (1 + 1 / (f + 1)) ^ f ≤
    (f + 1) * (1 + 1 / (f + 1)) ^ x := by
  have hf : (0 : ℝ) < f + 1 := by positivity
  rcases le_total f x with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hb := one_add_mul_le_pow (a := (1 / (f + 1) : ℝ))
      (by have : (0 : ℝ) ≤ 1 / (f + 1) := by positivity
          linarith) d
    rw [pow_add]
    have : ((f + d : ℕ) : ℝ) + 1 = (f + 1) * (1 + d * (1 / (f + 1))) := by
      push_cast; field_simp; ring
    rw [this]
    calc (f + 1) * (1 + d * (1 / (f + 1) : ℝ)) * (1 + 1 / (f + 1)) ^ f
        ≤ (f + 1) * (1 + 1 / (f + 1)) ^ d * (1 + 1 / (f + 1)) ^ f := by gcongr
      _ = _ := by ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    push_cast at hf ⊢
    have hq : (0 : ℝ) < x + d + 2 := by positivity
    have hb := one_add_mul_le_pow (a := (-(1 / (x + d + 2)) : ℝ))
      (by have : (1 : ℝ) / (x + d + 2) ≤ 1 := by
            rw [div_le_one hq]; linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x),
              (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
          linarith) d
    have hinv : (1 + -(1 / (x + d + 2)) : ℝ) * (1 + 1 / (x + d + 1)) = 1 := by field_simp; ring
    have h1 : ((x : ℝ) + 1) ≤ (x + d + 1) * (1 + -(1 / (x + d + 2))) ^ d := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hf.le)
      have h2 : (x + d + 1 : ℝ) * (1 / (x + d + 2)) ≤ 1 := by
        rw [mul_one_div, div_le_one hq]; linarith
      nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    calc ((x : ℝ) + 1) * (1 + 1 / (x + d + 1)) ^ (x + d)
        ≤ ((x + d + 1) * (1 + -(1 / (x + d + 2))) ^ d) * (1 + 1 / (x + d + 1)) ^ (x + d) := by
          gcongr
      _ = (x + d + 1) * ((1 + -(1 / (x + d + 2))) * (1 + 1 / (x + d + 1))) ^ d *
            (1 + 1 / (x + d + 1)) ^ x := by rw [mul_pow, pow_add]; ring
      _ = _ := by rw [hinv, one_pow, mul_one]

lemma sum_div_eq (n w : ℕ) (hw : 0 < w) : ∑ i ∈ range w, (n + i) / w = n := by
  induction n with
  | zero => exact sum_eq_zero fun i hi => by rw [zero_add]; exact Nat.div_eq_of_lt (mem_range.1 hi)
  | succ n ih =>
    have h1 := sum_range_succ (fun i => (n + i) / w) w
    have h2 := sum_range_succ' (fun i => (n + i) / w) w
    have h3 : (n + w) / w = n / w + 1 := Nat.add_div_right n hw
    have h4 : ∑ i ∈ range w, (n + 1 + i) / w = ∑ i ∈ range w, (n + (i + 1)) / w :=
      sum_congr rfl fun i _ => by congr 1; ring
    rw [h4]
    simp only [add_zero] at h2
    omega

/-- The balanced product. -/
def balanced (n w : ℕ) : ℕ := ∏ i ∈ range w, ((n + i) / w + 1)

/-- Among all sequences of `w` natural numbers with sum `n`, the balanced one maximizes the product
of the numbers increased by one. -/
lemma prod_le_balanced {n w : ℕ} (hw : 0 < w) (a : ℕ → ℕ) (ha : ∑ i ∈ range w, a i = n) :
    ∏ i ∈ range w, (a i + 1) ≤ balanced n w := by
  set f := n / w with hf
  set ρ : ℝ := 1 + 1 / (f + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have h1 : (∏ i ∈ range w, ((a i : ℝ) + 1)) * (ρ ^ f) ^ w ≤ (f + 1) ^ w * ρ ^ n := by
    calc (∏ i ∈ range w, ((a i : ℝ) + 1)) * (ρ ^ f) ^ w
        = ∏ i ∈ range w, (((a i : ℝ) + 1) * ρ ^ f) := by
          rw [prod_mul_distrib, prod_const, card_range]
      _ ≤ ∏ i ∈ range w, ((f + 1) * ρ ^ a i) :=
          prod_le_prod₀ (fun i _ => by positivity) fun i _ => tangent_le f (a i)
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, ha]
  have h2 : (∏ i ∈ range w, ((((n + i) / w : ℕ) : ℝ) + 1)) * (ρ ^ f) ^ w =
      (f + 1) ^ w * ρ ^ n := by
    calc (∏ i ∈ range w, ((((n + i) / w : ℕ) : ℝ) + 1)) * (ρ ^ f) ^ w
        = ∏ i ∈ range w, ((((n + i) / w : ℕ) + 1) * ρ ^ f) := by
          rw [prod_mul_distrib, prod_const, card_range]
      _ = ∏ i ∈ range w, ((f + 1) * ρ ^ ((n + i) / w)) := by
          refine prod_congr rfl fun i hi => ?_
          have h3 : (n + i) / w = f ∨ (n + i) / w = f + 1 := by
            have h4 : f ≤ (n + i) / w := Nat.div_le_div_right (Nat.le_add_right _ _)
            have h5 : (n + i) / w ≤ (n + w) / w :=
              Nat.div_le_div_right (by have := mem_range.1 hi; omega)
            rw [Nat.add_div_right n hw] at h5
            omega
          rcases h3 with h3 | h3 <;> rw [h3]
          rw [pow_succ, hρ]; push_cast; field_simp
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum,
            sum_div_eq n w hw]
  rw [← h2] at h1
  have h3 := le_of_mul_le_mul_right h1 (by positivity)
  rw [balanced, ← Nat.cast_le (α := ℝ), Nat.cast_prod, Nat.cast_prod]
  simpa using h3

/-! ### Theorem 11 -/

/-- A family that is not `(w + 1)`-separable has at most `balanced n w` members. -/
theorem card_le_of_not_separable [Fintype α] [DecidableEq α] {w : ℕ} (hw : 0 < w)
    {F : Finset (Finset α)} (hF : ¬ IsSeparable (w + 1) F) :
    #F ≤ balanced (Fintype.card α) w := by
  classical
  let _ : Preorder α :=
    { le := fun x y => ∀ A ∈ F, x ∈ A → y ∈ A
      le_refl := fun _ _ _ h => h
      le_trans := fun _ _ _ h1 h2 A hA h => h2 A hA (h1 A hA h) }
  have hno : NoAntichain (w + 1) (univ : Finset α) := by
    intro T _ hT
    by_contra hcon
    push Not at hcon
    refine hF ⟨T, hT, fun x hx y hy hxy => ?_⟩
    have h := hcon x hx y hy hxy
    change ¬ ∀ A ∈ F, x ∈ A → y ∈ A at h
    push Not at h
    exact h
  obtain ⟨col, h1, h2⟩ := dilworth univ w hno
  let φ : Finset α → ℕ → ℕ := fun A i => if i < w then #{x ∈ A | col x = i} else 0
  have hsum : ∑ i ∈ range w, #{x | col x = i} = Fintype.card α := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := col) (t := range w)
      fun x hx => by simpa using h1 x (mem_univ x)]
  refine le_trans ?_ (prod_le_balanced hw (fun i => #{x | col x = i}) hsum)
  have hinj : Set.InjOn (fun A : Finset α => fun i : ℕ => fun _ : i ∈ range w =>
      #{x ∈ A | col x = i}) F := by
    intro A hA B hB hAB
    have hcell : ∀ i ∈ range w, ({x ∈ A | col x = i} : Finset α) = {x ∈ B | col x = i} := by
      intro i hi
      have hc : #{x ∈ A | col x = i} = #{x ∈ B | col x = i} := congrFun (congrFun hAB i) hi
      by_cases hsub : ({x ∈ A | col x = i} : Finset α) ⊆ {x ∈ B | col x = i}
      · exact eq_of_subset_of_card_le hsub hc.ge
      · obtain ⟨x, hx, hx'⟩ := not_subset.1 hsub
        obtain ⟨hxA, hxi⟩ := mem_filter.1 hx
        have hxB : x ∉ B := fun h => hx' (mem_filter.2 ⟨h, hxi⟩)
        refine (eq_of_subset_of_card_le (fun y hy => ?_) hc.le).symm
        obtain ⟨hyB, hyi⟩ := mem_filter.1 hy
        refine mem_filter.2 ⟨?_, hyi⟩
        rcases h2 x (mem_univ _) y (mem_univ _) (hxi.trans hyi.symm) with h | h
        · exact h A hA hxA
        · exact (hxB (h B hB hyB)).elim
    ext x
    have hx := hcell (col x) (mem_range.2 (h1 x (mem_univ x)))
    have := congrArg (x ∈ ·) hx
    simpa using this
  calc #F ≤ #((range w).pi fun i => range (#{x | col x = i} + 1)) :=
        card_le_card_of_injOn _ (fun A _ => by
          refine mem_coe.2 (mem_pi.2 fun i _ => mem_range.2 ?_)
          exact Nat.lt_succ_of_le (card_le_card (filter_subset_filter _ (subset_univ A)))) hinj
    _ = _ := by rw [card_pi]; simp

/-- There is a family with `balanced n w` members that is not `(w + 1)`-separable. -/
theorem exists_not_separable (n : ℕ) {w : ℕ} (hw : 0 < w) :
    ∃ F : Finset (Finset (Fin n)), #F = balanced n w ∧ ¬ IsSeparable (w + 1) F := by
  classical
  let S : Fin w → ℕ := fun i => (n + (w - 1 - i)) / w
  let set : (Fin w → ℕ) → Finset (Fin n) := fun c =>
    {x | (x : ℕ) / w < c ⟨x % w, Nat.mod_lt _ hw⟩}
  let P : Finset (Fin w → ℕ) := Fintype.piFinset fun i => range (S i + 1)
  have key : ∀ c ∈ P, ∀ c' ∈ P, set c = set c' → ∀ i, c' i ≤ c i := by
    intro c _ c' hc' h i
    by_contra hlt
    push Not at hlt
    have h1 : c' i ≤ S i := Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hc' i))
    have h2 : c i + 1 ≤ (n + (w - 1 - i)) / w := by
      have : c i + 1 ≤ S i := by omega
      exact this
    rw [Nat.le_div_iff_mul_le hw] at h2
    have hiw := i.2
    have h3 : i + w * c i < n := by
      have : (c i + 1) * w = w * c i + w := by ring
      omega
    have hd : (i + w * c i) / w = c i := by
      rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hiw, zero_add]
    have hm : (⟨(i + w * c i) % w, Nat.mod_lt _ hw⟩ : Fin w) = i := by
      ext; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hiw]
    have h4 : (⟨i + w * c i, h3⟩ : Fin n) ∈ set c' := by
      simp only [set, mem_filter, mem_univ, true_and, hd, hm]; exact hlt
    rw [← h] at h4
    simp only [set, mem_filter, mem_univ, true_and, hd, hm] at h4
    exact lt_irrefl _ h4
  have hinj : Set.InjOn set P := fun c hc c' hc' h =>
    funext fun i => le_antisymm (key c' hc' c hc h.symm i) (key c hc c' hc' h i)
  refine ⟨P.image set, ?_, ?_⟩
  · rw [card_image_of_injOn hinj, Fintype.card_piFinset]
    simp only [card_range, S]
    rw [balanced, ← prod_range_reflect, ← Fin.prod_univ_eq_prod_range
      (fun i => (n + (w - 1 - i)) / w + 1) w]
  · rintro ⟨T, hT, hsep⟩
    obtain ⟨x, hx, y, hy, hxy, hmod⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := T) (t := range w) (f := fun x : Fin n => (x : ℕ) % w)
      (by rw [card_range]; omega) (fun x _ => by simpa using Nat.mod_lt _ hw)
    have hfin : ∀ x y : Fin n, x ∈ T → y ∈ T → x ≠ y → (x : ℕ) % w = y % w →
        ¬ (x : ℕ) / w ≤ y / w := by
      intro x y hx hy hxy hmod hle
      obtain ⟨A, hA, hyA, hxA⟩ := hsep y hy x hx (Ne.symm hxy)
      obtain ⟨c, _, rfl⟩ := mem_image.1 hA
      simp only [set, mem_filter, mem_univ, true_and] at hyA hxA
      simp only [hmod] at hxA
      omega
    rcases le_total ((x : ℕ) / w) (y / w) with h | h
    · exact hfin x y hx hy hxy hmod h
    · exact hfin y x hy hx (Ne.symm hxy) hmod.symm h

/-- Theorem 11 in the note on separable families, without the restriction `t ≤ n`. -/
theorem sepNum_eq {n t : ℕ} (ht : 2 ≤ t) :
    sepNum n t = 1 + ∏ i ∈ range (t - 1), ((n + i) / (t - 1) + 1) := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 < w ∧ t = w + 1 := ⟨t - 1, by omega, by omega⟩
  rw [Nat.add_sub_cancel]
  change _ = 1 + balanced n w
  have hmem : 1 + balanced n w ∈
      {s | ∀ F : Finset (Finset (Fin n)), s ≤ #F → IsSeparable (w + 1) F} := by
    intro F hF
    by_contra hcon
    have := card_le_of_not_separable hw hcon
    rw [Fintype.card_fin] at this
    omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun s hs => ?_)
  obtain ⟨F, hF, hno⟩ := exists_not_separable n hw
  by_contra hlt
  exact hno (hs F (by omega))

/-! ### Proposition 12 -/

lemma card_small_sets (n t : ℕ) :
    #{B : Finset (Fin n) | #B < t} = ∑ i ∈ range t, n.choose i := by
  classical
  rw [card_eq_sum_card_fiberwise (f := card) (t := range t) fun B hB => by simpa using hB]
  refine sum_congr rfl fun i hi => ?_
  have h : ({B ∈ ({B : Finset (Fin n) | #B < t} : Finset _) | #B = i} : Finset _) =
      powersetCard i univ := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_range.1 hi, h⟩⟩
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]

/-- The upper bound in Proposition 12, from the Sauer–Shelah lemma. -/
theorem isRepresentable_of_card {n t : ℕ} (F : Finset (Finset (Fin n)))
    (hF : 1 + ∑ i ∈ range t, n.choose i ≤ #F) : IsRepresentable t F := by
  classical
  obtain ⟨T, hT, hTt⟩ : ∃ T, F.Shatters T ∧ #T = t := by
    by_contra hcon
    push Not at hcon
    have hsub : F.shatterer ⊆ ({B : Finset (Fin n) | #B < t} : Finset _) := by
      intro B hB
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      by_contra hge
      obtain ⟨T, hTB, hTt⟩ := exists_subset_card_eq (not_lt.1 hge)
      exact hcon T ((mem_shatterer.1 hB).mono_right hTB) hTt
    have h1 := (card_le_card_shatterer F).trans (card_le_card hsub)
    rw [card_small_sets] at h1
    omega
  let e := T.equivFinOfCardEq hTt
  have h : ∀ i : Fin t, ∃ A ∈ F, T ∩ A = {(e.symm i : Fin n)} := fun i =>
    hT (by simp)
  choose A hA hAT using h
  refine ⟨A, fun i => e.symm i, hA, fun i j => ?_⟩
  have h1 : (e.symm i : Fin n) ∈ A j ↔ (e.symm i : Fin n) ∈ T ∩ A j := by simp
  rw [h1, hAT, mem_singleton, Subtype.coe_inj, e.symm.injective.eq_iff]

/-- The subsets in which every member has at most `t - 2` smaller elements outside the set. In the
language of words these are the words without the subsequence `0 ⋯ 0 1` of length `t`. -/
def avoiding (n t : ℕ) : Finset (Finset (Fin n)) :=
  {A | ∀ a ∈ A, #{y | y < a ∧ y ∉ A} + 1 < t}

theorem not_isRepresentable_avoiding {n t : ℕ} (ht : 1 ≤ t) :
    ¬ IsRepresentable t (avoiding n t) := by
  classical
  rintro ⟨A, x, hA, hx⟩
  have hinj : Function.Injective x := fun i j h => (hx i j).1 (h ▸ (hx j j).2 rfl)
  obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset (Fin t)) x ⟨⟨0, ht⟩, mem_univ _⟩
  have h1 := (mem_filter.1 (hA j)).2 (x j) ((hx j j).2 rfl)
  have h2 : #((univ.erase j).image x) ≤ #{y | y < x j ∧ y ∉ A j} := by
    refine card_le_card fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    have hij := ne_of_mem_erase hi
    exact mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (hj i (mem_univ i)) fun h => hij (hinj h),
      fun h => hij ((hx i j).1 h)⟩
  rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at h2
  omega

theorem le_card_avoiding (n t : ℕ) : ∑ i ∈ range t, n.choose i ≤ #(avoiding n t) := by
  classical
  rw [← card_small_sets]
  let φ : Finset (Fin n) → Finset (Fin n) := fun B => {x | x ∉ B ∧ #{y ∈ B | y < x} + 1 < t}
  have hφ : ∀ B x, x ∈ φ B ↔ x ∉ B ∧ #{y ∈ B | y < x} + 1 < t := fun B x => by simp [φ]
  have hmono : ∀ (B : Finset (Fin n)) (x y : Fin n), x ≤ y →
      #{z ∈ B | z < x} ≤ #{z ∈ B | z < y} := fun B x y h =>
    card_le_card fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans_le h⟩
  -- the elements outside `φ B` below an element with few predecessors in `B`
  have hbelow : ∀ B x, #{y ∈ B | y < x} + 1 < t →
      ({y | y < x ∧ y ∉ φ B} : Finset (Fin n)) = {y ∈ B | y < x} := by
    intro B x hx
    ext y
    simp only [mem_filter, mem_univ, true_and, hφ, not_and, not_lt]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hcon
      have := h2 fun h => hcon ⟨h, h1⟩
      have := hmono B y x h1.le
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => (h h1).elim⟩
  have hfew : ∀ B : Finset (Fin n), #B < t → ∀ x ∈ B, #{y ∈ B | y < x} + 1 < t := by
    intro B hB x hx
    have : #{y ∈ B | y < x} < #B :=
      card_lt_card ⟨filter_subset _ _, fun h => lt_irrefl _ (mem_filter.1 (h hx)).2⟩
    omega
  have hrec : ∀ B : Finset (Fin n), #B < t → ∀ x, x ∈ B ↔
      x ∉ φ B ∧ #{y | y < x ∧ y ∉ φ B} + 1 < t := by
    intro B hB x
    constructor
    · intro hx
      have h1 := hfew B hB x hx
      exact ⟨fun h => ((hφ B x).1 h).1 hx, by rw [hbelow B x h1]; exact h1⟩
    · rintro ⟨h1, h2⟩
      by_contra hx
      have h3 : ¬ #{y ∈ B | y < x} + 1 < t := fun h => h1 ((hφ B x).2 ⟨hx, h⟩)
      have h4 : #{y ∈ B | y < x} ≤ #{y | y < x ∧ y ∉ φ B} := card_le_card fun y hy => by
        obtain ⟨h5, h6⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨mem_univ _, h6, fun h => ((hφ B y).1 h).1 h5⟩
      omega
  refine card_le_card_of_injOn φ (fun B _ => ?_) fun B hB B' hB' h => ?_
  · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun a ha => ?_⟩)
    have h1 := ((hφ B a).1 ha).2
    rw [hbelow B a h1]
    exact h1
  · ext x
    have hB1 : #B < t := by simpa using hB
    have hB1' : #B' < t := by simpa using hB'
    rw [hrec B hB1 x, hrec B' hB1' x, h]

/-- Proposition 12 (Füredi and Quinn), without the restriction `t ≤ n`. -/
theorem repNum_eq {n t : ℕ} (ht : 1 ≤ t) : repNum n t = 1 + ∑ i ∈ range t, n.choose i := by
  have hmem : 1 + ∑ i ∈ range t, n.choose i ∈
      {s | ∀ F : Finset (Finset (Fin n)), s ≤ #F → IsRepresentable t F} := fun F hF =>
    isRepresentable_of_card F hF
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun s hs => ?_)
  by_contra hlt
  exact not_isRepresentable_avoiding ht (hs _ (by have := le_card_avoiding n t; omega))

end ShatteredMatchings
