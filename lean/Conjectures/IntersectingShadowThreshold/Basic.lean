import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Intersecting shadow thresholds: definitions, shifting and prefixes

Families are finite sets of finite sets of naturals. The ground set `[n]` of the written
proof is `range n = {0, …, n - 1}`, and `∂^[j]` is Mathlib's iterated shadow.
-/

namespace IntersectingShadowThreshold

open Finset
open scoped FinsetFamily

/-- Any member of `𝒜` and any member of `ℬ` have at least `t` common points. -/
def Cross (t : ℕ) (𝒜 ℬ : Finset (Finset ℕ)) : Prop :=
  ∀ X ∈ 𝒜, ∀ Y ∈ ℬ, t ≤ #(X ∩ Y)

/-- Any two members of `𝒜`, possibly equal, have at least `t` common points. -/
def TInt (t : ℕ) (𝒜 : Finset (Finset ℕ)) : Prop :=
  ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, t ≤ #(X ∩ Y)

lemma Cross.symm {t : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} (h : Cross t 𝒜 ℬ) : Cross t ℬ 𝒜 :=
  fun X hX Y hY => by rw [inter_comm]; exact h Y hY X hX

lemma TInt.mono {t : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} (h : TInt t ℬ) (hs : 𝒜 ⊆ ℬ) : TInt t 𝒜 :=
  fun X hX Y hY => h X (hs hX) Y (hs hY)

lemma tInt_union {t : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} :
    TInt t (𝒜 ∪ ℬ) ↔ TInt t 𝒜 ∧ TInt t ℬ ∧ Cross t 𝒜 ℬ := by
  constructor
  · intro h
    exact ⟨h.mono subset_union_left, h.mono subset_union_right,
      fun X hX Y hY => h X (mem_union_left _ hX) Y (mem_union_right _ hY)⟩
  · rintro ⟨h1, h2, h3⟩ X hX Y hY
    rcases mem_union.1 hX with hX | hX <;> rcases mem_union.1 hY with hY | hY
    · exact h1 X hX Y hY
    · exact h3 X hX Y hY
    · exact h3.symm X hX Y hY
    · exact h2 X hX Y hY

/-- A family closed under replacing an element of a member by a smaller unused one. -/
def Shifted (𝒜 : Finset (Finset ℕ)) : Prop :=
  ∀ X ∈ 𝒜, ∀ y ∈ X, ∀ x < y, x ∉ X → insert x (X.erase y) ∈ 𝒜

/-! ### Shifting -/

/-- The mate of `X` under the shift from `y` to `x`. -/
lemma compress_eq {x y : ℕ} (X : Finset ℕ) :
    UV.compress {x} {y} X = if y ∈ X ∧ x ∉ X then insert x (X.erase y) else X := by
  unfold UV.compress
  simp only [disjoint_singleton_left, singleton_subset_iff, and_comm (a := x ∉ X)]
  split_ifs with h
  · have : x ≠ y := fun e => h.2 (e ▸ h.1)
    ext a
    simp only [sup_eq_union, mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    grind
  · rfl

lemma inter_swap_swap {x y : ℕ} {X Y : Finset ℕ} (hX : y ∈ X ∧ x ∉ X) (hY : y ∈ Y ∧ x ∉ Y) :
    #(insert x (X.erase y) ∩ insert x (Y.erase y)) = #(X ∩ Y) := by
  have : insert x (X.erase y) ∩ insert x (Y.erase y) = insert x ((X ∩ Y).erase y) := by
    ext a; simp only [mem_inter, mem_insert, mem_erase]; grind
  rw [this, card_insert_of_notMem (by simp [hX.2]), card_erase_add_one (by simp [hX.1, hY.1])]

lemma inter_swap_old {x y : ℕ} {X Y : Finset ℕ} (hX : ¬ (y ∈ X ∧ x ∉ X)) (hY : y ∈ Y ∧ x ∉ Y) :
    #(X ∩ Y) ≤ #(X ∩ insert x (Y.erase y)) := by
  by_cases hy : y ∈ X
  · have hx : x ∈ X := by by_contra h; exact hX ⟨hy, h⟩
    have : X ∩ insert x (Y.erase y) = insert x ((X ∩ Y).erase y) := by
      ext a; simp only [mem_inter, mem_insert, mem_erase]; grind
    rw [this, card_insert_of_notMem (by simp [hY.2]), card_erase_add_one (by simp [hy, hY.1])]
  · apply card_le_card
    intro a; simp only [mem_inter, mem_insert, mem_erase]; grind

lemma inter_swap_comm {x y : ℕ} {X Y : Finset ℕ} (hX : y ∈ X ∧ x ∉ X) (hY : y ∈ Y ∧ x ∉ Y) :
    insert x (X.erase y) ∩ Y = X ∩ insert x (Y.erase y) := by
  ext a; simp only [mem_inter, mem_insert, mem_erase]; grind

lemma cross_old_new {t x y : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} (h : Cross t 𝒜 ℬ) {X Y : Finset ℕ}
    (hX : X ∈ 𝒜) (hX' : UV.compress {x} {y} X ∈ 𝒜) (hY : Y ∈ ℬ) :
    t ≤ #(X ∩ UV.compress {x} {y} Y) := by
  rw [compress_eq] at hX' ⊢
  split_ifs with h2
  · split_ifs at hX' with h1
    · rw [← inter_swap_comm h1 h2]; exact h _ hX' _ hY
    · exact (h _ hX _ hY).trans (inter_swap_old h1 h2)
  · exact h _ hX _ hY

lemma cross_compression {t x y : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} (h : Cross t 𝒜 ℬ) :
    Cross t (UV.compression {x} {y} 𝒜) (UV.compression {x} {y} ℬ) := by
  intro X hX Y hY
  rw [UV.mem_compression] at hX hY
  obtain ⟨hX, hX'⟩ | ⟨hXn, b, hb, rfl⟩ := hX
  · obtain ⟨hY, hY'⟩ | ⟨-, c, hc, rfl⟩ := hY
    · exact h _ hX _ hY
    · exact cross_old_new h hX hX' hc
  · obtain ⟨hY, hY'⟩ | ⟨hYn, c, hc, rfl⟩ := hY
    · rw [inter_comm]; exact cross_old_new h.symm hY hY' hb
    · rw [compress_eq] at hXn hYn ⊢
      rw [compress_eq]
      split_ifs at hXn with h1
      · split_ifs at hYn with h2
        · rw [ite_eq_left h1, ite_eq_left h2, inter_swap_swap h1 h2]; exact h _ hb _ hc
        · exact absurd hc hYn
      · exact absurd hb hXn

/-- What a sequence of shifts preserves. -/
structure Reduces (𝒜 𝒜' : Finset (Finset ℕ)) : Prop where
  card : #𝒜' = #𝒜
  shadow : ∀ j, #(∂^[j] 𝒜') ≤ #(∂^[j] 𝒜)
  sized : ∀ r, (𝒜 : Set (Finset ℕ)).Sized r → (𝒜' : Set (Finset ℕ)).Sized r
  ground : ∀ n, (∀ X ∈ 𝒜, X ⊆ range n) → ∀ X ∈ 𝒜', X ⊆ range n

lemma Reduces.refl (𝒜 : Finset (Finset ℕ)) : Reduces 𝒜 𝒜 :=
  ⟨rfl, fun _ => le_rfl, fun _ h => h, fun _ h => h⟩

lemma Reduces.trans {𝒜 ℬ 𝒞 : Finset (Finset ℕ)} (h : Reduces 𝒜 ℬ) (h' : Reduces ℬ 𝒞) :
    Reduces 𝒜 𝒞 :=
  ⟨h'.card.trans h.card, fun j => (h'.shadow j).trans (h.shadow j),
    fun r hr => h'.sized r (h.sized r hr), fun n hn => h'.ground n (h.ground n hn)⟩

lemma shadow_iterate_compression (x y j : ℕ) (𝒜 : Finset (Finset ℕ)) :
    ∂^[j] (UV.compression {x} {y} 𝒜) ⊆ UV.compression {x} {y} (∂^[j] 𝒜) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (shadow_mono ih).trans (UV.shadow_compression_subset_compression_shadow _ _ ?_)
    intro a ha
    rw [mem_singleton] at ha
    subst ha
    exact ⟨y, mem_singleton_self y, by simpa using UV.isCompressed_self _ _⟩

lemma reduces_compression {x y : ℕ} (hxy : x < y) (𝒜 : Finset (Finset ℕ)) :
    Reduces 𝒜 (UV.compression {x} {y} 𝒜) := by
  refine ⟨UV.card_compression _ _ _, fun j => ?_, fun r hr => hr.uvCompression (by simp),
    fun n hn X hX => ?_⟩
  · exact (card_le_card (shadow_iterate_compression x y j 𝒜)).trans (UV.card_compression _ _ _).le
  · rw [UV.mem_compression] at hX
    obtain ⟨hX, -⟩ | ⟨-, b, hb, rfl⟩ := hX
    · exact hn X hX
    · rw [compress_eq]
      split_ifs with h
      · intro a ha
        rw [mem_insert, mem_erase] at ha
        rcases ha with rfl | ha
        · exact mem_range.2 (hxy.trans (mem_range.1 (hn b hb h.1)))
        · exact hn b hb ha.2
      · exact hn b hb

/-- Sum of all entries of all members. -/
def weight (𝒜 : Finset (Finset ℕ)) : ℕ := ∑ X ∈ 𝒜, ∑ a ∈ X, a

lemma sum_compress {x y : ℕ} (hxy : x < y) (X : Finset ℕ) :
    ∑ a ∈ UV.compress {x} {y} X, a ≤ ∑ a ∈ X, a ∧
    (UV.compress {x} {y} X ≠ X → ∑ a ∈ UV.compress {x} {y} X, a < ∑ a ∈ X, a) := by
  rw [compress_eq]
  split_ifs with h
  · have h1 : ∑ a ∈ insert x (X.erase y), a = x + ∑ a ∈ X.erase y, a :=
      sum_insert (by simp [h.2])
    have h2 : ∑ a ∈ X.erase y, a + y = ∑ a ∈ X, a := sum_erase_add _ _ h.1
    constructor
    · omega
    · intro; omega
  · exact ⟨le_rfl, fun h => absurd rfl h⟩

lemma weight_compression {x y : ℕ} (hxy : x < y) (𝒜 : Finset (Finset ℕ)) :
    weight (UV.compression {x} {y} 𝒜) ≤ weight 𝒜 ∧
    (UV.compression {x} {y} 𝒜 ≠ 𝒜 → weight (UV.compression {x} {y} 𝒜) < weight 𝒜) := by
  have e : weight (UV.compression {x} {y} 𝒜) =
      ∑ X ∈ 𝒜 with UV.compress {x} {y} X ∈ 𝒜, ∑ a ∈ X, a +
      ∑ X ∈ 𝒜 with UV.compress {x} {y} X ∉ 𝒜, ∑ a ∈ UV.compress {x} {y} X, a := by
    unfold weight UV.compression
    rw [sum_union UV.compress_disjoint, filter_image, sum_image UV.compress_injOn]
  have e' : weight 𝒜 = ∑ X ∈ 𝒜 with UV.compress {x} {y} X ∈ 𝒜, ∑ a ∈ X, a +
      ∑ X ∈ 𝒜 with UV.compress {x} {y} X ∉ 𝒜, ∑ a ∈ X, a :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [e, e']
  refine ⟨Nat.add_le_add_left (sum_le_sum fun X _ => (sum_compress hxy X).1) _, fun hne => ?_⟩
  refine Nat.add_lt_add_left (sum_lt_sum_of_nonempty ?_ fun X hX => (sum_compress hxy X).2 ?_) _
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hne
    have h' : ∀ X ∈ 𝒜, UV.compress {x} {y} X ∈ 𝒜 := by
      intro X hX; by_contra hc
      have : X ∈ ({X ∈ 𝒜 | UV.compress {x} {y} X ∉ 𝒜} : Finset _) := mem_filter.2 ⟨hX, hc⟩
      rw [h] at this; simp at this
    ext X
    rw [UV.mem_compression]
    constructor
    · rintro (h | ⟨h, b, hb, rfl⟩)
      · exact h.1
      · exact h' b hb
    · intro hX; exact Or.inl ⟨hX, h' X hX⟩
  · intro h
    have := (mem_filter.1 hX)
    rw [h] at this
    exact this.2 this.1

lemma exists_compression_ne {𝒜 : Finset (Finset ℕ)} (h : ¬ Shifted 𝒜) :
    ∃ x y, x < y ∧ UV.compression {x} {y} 𝒜 ≠ 𝒜 := by
  unfold Shifted at h
  push Not at h
  obtain ⟨X, hX, y, hy, x, hxy, hx, hn⟩ := h
  refine ⟨x, y, hxy, fun he => hn ?_⟩
  have := UV.compress_mem_compression (u := {x}) (v := {y}) hX
  rwa [he, compress_eq, ite_eq_left ⟨hy, hx⟩] at this

/-- Two families can be shifted simultaneously. -/
theorem exists_shifted_pair (𝒜 ℬ : Finset (Finset ℕ)) :
    ∃ 𝒜' ℬ', Shifted 𝒜' ∧ Shifted ℬ' ∧ Reduces 𝒜 𝒜' ∧ Reduces ℬ ℬ' ∧
      (∀ t, TInt t 𝒜 → TInt t 𝒜') ∧ (∀ t, TInt t ℬ → TInt t ℬ') ∧
      (∀ t, Cross t 𝒜 ℬ → Cross t 𝒜' ℬ') := by
  by_cases h : Shifted 𝒜 ∧ Shifted ℬ
  · exact ⟨𝒜, ℬ, h.1, h.2, .refl _, .refl _, fun _ h => h, fun _ h => h, fun _ h => h⟩
  · have : ∃ x y, x < y ∧
        (UV.compression {x} {y} 𝒜 ≠ 𝒜 ∨ UV.compression {x} {y} ℬ ≠ ℬ) := by
      by_cases hA : Shifted 𝒜
      · obtain ⟨x, y, h1, h2⟩ := exists_compression_ne fun hB => h ⟨hA, hB⟩
        exact ⟨x, y, h1, Or.inr h2⟩
      · obtain ⟨x, y, h1, h2⟩ := exists_compression_ne hA
        exact ⟨x, y, h1, Or.inl h2⟩
    obtain ⟨x, y, hxy, hne⟩ := this
    have hdec : weight (UV.compression {x} {y} 𝒜) + weight (UV.compression {x} {y} ℬ) <
        weight 𝒜 + weight ℬ := by
      have h1 := weight_compression hxy 𝒜
      have h2 := weight_compression hxy ℬ
      rcases hne with hne | hne
      · have := h1.2 hne; omega
      · have := h2.2 hne; omega
    obtain ⟨𝒜', ℬ', s1, s2, r1, r2, t1, t2, t3⟩ :=
      exists_shifted_pair (UV.compression {x} {y} 𝒜) (UV.compression {x} {y} ℬ)
    exact ⟨𝒜', ℬ', s1, s2, (reduces_compression hxy 𝒜).trans r1,
      (reduces_compression hxy ℬ).trans r2, fun t h => t1 t (cross_compression h),
      fun t h => t2 t (cross_compression h), fun t h => t3 t (cross_compression h)⟩
termination_by weight 𝒜 + weight ℬ

theorem exists_shifted (𝒜 : Finset (Finset ℕ)) :
    ∃ 𝒜', Shifted 𝒜' ∧ Reduces 𝒜 𝒜' ∧ ∀ t, TInt t 𝒜 → TInt t 𝒜' := by
  obtain ⟨𝒜', -, h1, -, h2, -, h3, -⟩ := exists_shifted_pair 𝒜 ∅
  exact ⟨𝒜', h1, h2, h3⟩

/-! ### Prefixes -/

/-- Number of elements of `X` in the prefix `[r]`. -/
def pre (X : Finset ℕ) (r : ℕ) : ℕ := #(X ∩ range r)

lemma pre_le (X : Finset ℕ) (r : ℕ) : pre X r ≤ r := by
  simpa [pre] using card_le_card (inter_subset_right (s₁ := X) (s₂ := range r))

lemma pre_le_card (X : Finset ℕ) (r : ℕ) : pre X r ≤ #X := card_le_card inter_subset_left

lemma pre_succ (X : Finset ℕ) (r : ℕ) : pre X (r + 1) = pre X r + if r ∈ X then 1 else 0 := by
  unfold pre
  rw [range_add_one]
  split_ifs with h
  · rw [inter_insert_of_mem h, card_insert_of_notMem (by simp)]
  · rw [inter_insert_of_notMem h, add_zero]

lemma pre_mono (X : Finset ℕ) {r s : ℕ} (h : r ≤ s) : pre X r ≤ pre X s :=
  card_le_card (inter_subset_inter_left (range_mono h))

lemma pre_add_le (X : Finset ℕ) (r c : ℕ) : pre X (r + c) ≤ pre X r + c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← add_assoc, pre_succ]
    split_ifs <;> omega

lemma pre_of_subset {X : Finset ℕ} {r : ℕ} (h : X ⊆ range r) : pre X r = #X := by
  rw [pre, inter_eq_left.2 h]

/-- **Prefix lemma**, display (5). -/
theorem exists_prefix {t : ℕ} (ht : 1 ≤ t) {𝒜 ℬ : Finset (Finset ℕ)} (hA : Shifted 𝒜)
    (h : Cross t 𝒜 ℬ) {X Y : Finset ℕ} (hX : X ∈ 𝒜) (hY : Y ∈ ℬ) :
    ∃ r, r + t ≤ pre X r + pre Y r := by
  by_contra hcon
  push Not at hcon
  induction hc : #(X ∩ Y) generalizing X with
  | zero => have := h X hX Y hY; omega
  | succ c ih =>
    have hne : (X ∩ Y).Nonempty := card_pos.1 (by omega)
    set p := (X ∩ Y).max' hne with hp
    have hpm : p ∈ X ∩ Y := max'_mem _ _
    obtain ⟨hpX, hpY⟩ := mem_inter.1 hpm
    -- counting up to `p + 1`
    have hcount : pre X (p + 1) + pre Y (p + 1) = #((X ∪ Y) ∩ range (p + 1)) + #(X ∩ Y) := by
      unfold pre
      rw [← card_union_add_card_inter, ← union_inter_distrib_right]
      congr 2
      ext a
      simp only [mem_inter, mem_range]
      constructor
      · rintro ⟨⟨h1, -⟩, h2, -⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have : a ≤ p := le_max' _ _ (mem_inter.2 ⟨h1, h2⟩)
        exact ⟨⟨h1, by omega⟩, h2, by omega⟩
    have ht' := h X hX Y hY
    have hlt := hcon (p + 1)
    have hfree : ((range (p + 1)).filter fun a => a ∉ X ∪ Y).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hn
      have : (X ∪ Y) ∩ range (p + 1) = range (p + 1) := by
        rw [inter_eq_right]; intro a ha
        have := hn ha
        by_contra hc; exact this hc
      rw [this, card_range] at hcount
      omega
    set q := ((range (p + 1)).filter fun a => a ∉ X ∪ Y).max' hfree with hq
    have hqm : q ∈ (range (p + 1)).filter fun a => a ∉ X ∪ Y := max'_mem _ _
    rw [mem_filter, mem_range, mem_union, not_or] at hqm
    obtain ⟨hq1, hqX, hqY⟩ := hqm
    have hqp : q < p := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq1 with h | h
      · exact h
      · rw [h] at hqX; exact absurd hpX hqX
    have hcov : ∀ a, q < a → a ≤ p → a ∈ X ∪ Y := by
      intro a h1 h2
      by_contra hn
      have : a ≤ q := le_max' _ _ (mem_filter.2 ⟨mem_range.2 (by omega), hn⟩)
      omega
    have hstep : ∀ c, ∀ r, q < r → r + c = p → pre X r + pre Y r + c ≤ pre X p + pre Y p := by
      intro c
      induction c with
      | zero => intro r _ h; simp at h; subst h; omega
      | succ c ih' =>
        intro r h1 h2
        have := ih' (r + 1) (by omega) (by omega)
        rw [pre_succ, pre_succ] at this
        have := mem_union.1 (hcov r h1 (by omega))
        by_cases h3 : r ∈ X <;> by_cases h4 : r ∈ Y <;> simp_all <;> omega
    have hX' := hA X hX p hpX q hqp hqX
    have hpre : ∀ r, pre (insert q (X.erase p)) r ≤
        pre X r + if q < r ∧ r ≤ p then 1 else 0 := by
      intro r
      unfold pre
      split_ifs with h
      · refine (card_le_card (t := insert q (X ∩ range r)) ?_).trans (card_insert_le _ _)
        intro a; simp only [mem_inter, mem_insert, mem_erase, mem_range]; grind
      · by_cases hr : q < r
        · have hr' : p < r := by by_contra hn; exact h ⟨hr, by omega⟩
          have hs : insert q (X.erase p) ∩ range r = insert q ((X ∩ range r).erase p) := by
            ext a; simp only [mem_inter, mem_insert, mem_erase, mem_range]; grind
          rw [hs]
          refine (card_insert_le _ _).trans ?_
          rw [card_erase_add_one (by simp [hpX, hr'])]; simp
        · refine card_le_card ?_
          intro a; simp only [mem_inter, mem_insert, mem_erase, mem_range]; grind
    refine ih hX' ?_ ?_
    · intro r
      have h1 := hpre r
      have h2 := hcon r
      split_ifs at h1 with h3
      · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h3.2
        have h4 := hstep c r h3.1 hc.symm
        rw [pre_succ, pre_succ, ite_eq_left hpX, ite_eq_left hpY] at hlt
        omega
      · omega
    · have : insert q (X.erase p) ∩ Y = (X ∩ Y).erase p := by
        ext a; simp only [mem_inter, mem_insert, mem_erase]; grind
      rw [this, card_erase_of_mem hpm, hc]; rfl

/-- A witness of the prefix lemma gives `t` common points in the prefix. -/
lemma common_of_prefix {t r : ℕ} {X Y : Finset ℕ} (h : r + t ≤ pre X r + pre Y r) :
    t ≤ #(X ∩ Y ∩ range r) := by
  unfold pre at h
  have h1 := card_union_add_card_inter (X ∩ range r) (Y ∩ range r)
  have h2 : #(X ∩ range r ∪ Y ∩ range r) ≤ r := by
    rw [← union_inter_distrib_right]
    simpa using card_le_card (inter_subset_right (s₁ := X ∪ Y) (s₂ := range r))
  rw [← inter_inter_distrib_right] at h1
  omega

/-- The traces on `[p]` meet in `t` points as soon as `|X| + |Y| ≤ p + t`. -/
theorem trace_inter {t : ℕ} (ht : 1 ≤ t) {𝒜 ℬ : Finset (Finset ℕ)} (hA : Shifted 𝒜)
    (h : Cross t 𝒜 ℬ) {X Y : Finset ℕ} (hX : X ∈ 𝒜) (hY : Y ∈ ℬ) {p : ℕ} (hp : #X + #Y ≤ p + t) :
    t ≤ #(X ∩ Y ∩ range p) := by
  obtain ⟨r, hr⟩ := exists_prefix ht hA h hX hY
  have h1 := pre_le_card X r
  have h2 := pre_le_card Y r
  exact (common_of_prefix hr).trans (card_le_card (inter_subset_inter_left (range_mono (by omega))))

/-! ### Hits -/

/-- `X` hits `(u, v)`: some prefix `[u + 2h]`, `h ≤ v`, contains at least `u + h` points of `X`. -/
def Hit (u v : ℕ) (X : Finset ℕ) : Prop := ∃ h ≤ v, u + h ≤ pre X (u + 2 * h)

/-- The walk `2 |X ∩ [r]| - r` takes every value up to its current one. -/
lemma walk_ivt (X : Finset ℕ) (u : ℕ) : ∀ r, r + u ≤ 2 * pre X r →
    ∃ r' ≤ r, 2 * pre X r' = r' + u := by
  intro r
  induction r with
  | zero => intro h; exact ⟨0, le_rfl, by have := pre_le X 0; omega⟩
  | succ r ih =>
    intro h
    by_cases h' : r + u ≤ 2 * pre X r
    · obtain ⟨r', h1, h2⟩ := ih h'; exact ⟨r', by omega, h2⟩
    · refine ⟨r + 1, le_rfl, ?_⟩
      rw [pre_succ] at h ⊢
      split_ifs at h ⊢ <;> omega

lemma hit_of_walk {X : Finset ℕ} {u v r : ℕ} (h : r + u ≤ 2 * pre X r) (hr : r ≤ u + 2 * v + 1) :
    Hit u v X := by
  obtain ⟨r', h1, h2⟩ := walk_ivt X u r h
  have h3 := pre_le X r'
  have h4 : u + 2 * (pre X r' - u) = r' := by omega
  exact ⟨pre X r' - u, by omega, by rw [h4]; omega⟩

/-- The consequence of the prefix lemma at the end of Section 2. Here `m = t + 2w + 2` and
`d = t + w + 1`. If `X` misses `(t, w)` while `Y` has at most `d - 1` points in `[r]`, then `w ≥ 1`
and `Y` hits `(t + 1, w - 1)`. -/
theorem hit_of_miss {t w r : ℕ} {X Y : Finset ℕ} (hX : ¬ Hit t w X)
    (hY : pre Y r ≤ t + w) (h : r + t ≤ pre X r + pre Y r) :
    1 ≤ w ∧ Hit (t + 1) (w - 1) Y := by
  have h1 : pre X (t + 2 * w) < t + w := by
    by_contra hn; exact hX ⟨w, le_rfl, by omega⟩
  have hr : r < t + 2 * w := by
    by_contra hn
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
    have := pre_add_le X (t + 2 * w) c
    omega
  have h2 : 2 * pre X r < r + t := by
    by_contra hn; exact hX (hit_of_walk (not_lt.1 hn) (by omega))
  have h3 := pre_le Y r
  have hw : 1 ≤ w := by omega
  exact ⟨hw, hit_of_walk (r := r) (by omega) (by omega)⟩

lemma hit_trace {u v p : ℕ} {X : Finset ℕ} (hp : u + 2 * v ≤ p) :
    Hit u v (X ∩ range p) ↔ Hit u v X := by
  unfold Hit pre
  refine exists_congr fun h => and_congr_right fun hv => ?_
  rw [inter_assoc, inter_eq_right.2 (range_mono (by omega : u + 2 * h ≤ p))]

/-- Every member of a shifted `t`-intersecting family of `k`-sets hits `(t, k - t)`. -/
lemma hit_full {t k : ℕ} (ht : 1 ≤ t) {𝒜 : Finset (Finset ℕ)} (hA : Shifted 𝒜) (h : TInt t 𝒜)
    (hk : (𝒜 : Set (Finset ℕ)).Sized k) {X : Finset ℕ} (hX : X ∈ 𝒜) : Hit t (k - t) X := by
  obtain ⟨r, hr⟩ := exists_prefix ht hA h hX hX
  have h1 := pre_le_card X r
  have h2 : #X = k := hk hX
  exact hit_of_walk (r := r) (by omega) (by omega)

end IntersectingShadowThreshold
