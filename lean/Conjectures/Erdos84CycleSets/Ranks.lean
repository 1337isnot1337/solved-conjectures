import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ranks in finite sets and the greedy array estimate
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

section Ranks

variable {α : Type*} [LinearOrder α]

/-- The ranks of the elements of a finite set are `1, …, |S|`, each taken once. -/
lemma card_rank (S : Finset α) {i j : ℕ} (hi : 1 ≤ i) (hj : j ≤ #S) :
    #{s ∈ S | i ≤ #{x ∈ S | x ≤ s} ∧ #{x ∈ S | x ≤ s} ≤ j} = j + 1 - i := by
  have hinj : Set.InjOn (fun s => #{x ∈ S | x ≤ s}) S := by
    have key : ∀ s ∈ S, ∀ t ∈ S, s < t → #{x ∈ S | x ≤ s} < #{x ∈ S | x ≤ t} := by
      intro s _ t ht hst
      refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
      · rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hst.le⟩
      · have := (mem_filter.1 (h (mem_filter.2 ⟨ht, le_rfl⟩))).2
        exact absurd this (not_le.2 hst)
    intro s hs t ht h
    rcases lt_trichotomy s t with h1 | h1 | h1
    · exact absurd h (key s hs t ht h1).ne
    · exact h1
    · exact absurd h (key t ht s hs h1).ne'
  have himg : S.image (fun s => #{x ∈ S | x ≤ s}) = Icc 1 #S := by
    refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hn
      exact mem_Icc.2 ⟨card_pos.2 ⟨s, mem_filter.2 ⟨hs, le_rfl⟩⟩, card_filter_le _ _⟩
    · rw [card_image_of_injOn hinj]; simp
  rw [← card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
  have : (S.filter fun s => i ≤ #{x ∈ S | x ≤ s} ∧ #{x ∈ S | x ≤ s} ≤ j).image
      (fun s => #{x ∈ S | x ≤ s}) = Icc i j := by
    ext n
    simp only [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨s, ⟨-, h⟩, rfl⟩; exact h
    · intro h
      have : n ∈ S.image (fun s => #{x ∈ S | x ≤ s}) := by
        rw [himg, mem_Icc]; omega
      obtain ⟨s, hs, rfl⟩ := mem_image.1 this
      exact ⟨s, ⟨hs, h⟩, rfl⟩
  rw [this, Nat.card_Icc]

/-- The number of elements of `S` in `(a, b]`. -/
def up (S : Finset α) (a b : α) : ℕ := #{s ∈ S | a < s ∧ s ≤ b}

/-- The number of elements of `S` in `[a, b)`. -/
def dn (S : Finset α) (a b : α) : ℕ := #{s ∈ S | a ≤ s ∧ s < b}

lemma card_up (S : Finset α) (x : α) {i j : ℕ} (hi : 1 ≤ i) (hj : j ≤ #{s ∈ S | x < s}) :
    #{s ∈ S | x < s ∧ i ≤ up S x s ∧ up S x s ≤ j} = j + 1 - i := by
  rw [← card_rank _ hi hj]
  congr 1
  ext s
  rw [mem_filter, mem_filter, mem_filter]
  simp only [up, filter_filter, and_assoc]

lemma up_mono_right {S : Finset α} {a b b' : α} (h : b ≤ b') : up S a b ≤ up S a b' :=
  card_le_card fun s hs => by
    rw [mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.1, hs.2.2.trans h⟩

lemma up_lt {S : Finset α} {a b b' : α} (hb : b' ∈ S) (hab : a < b') (h : b < b') :
    up S a b < up S a b' :=
  card_lt_card ⟨fun s hs => by
    rw [mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.1, hs.2.2.trans h.le⟩, fun h1 => by
    have := (mem_filter.1 (h1 (mem_filter.2 ⟨hb, hab, le_rfl⟩))).2.2
    exact absurd this (not_le.2 h)⟩

lemma dn_lt {S : Finset α} {a a' b : α} (hb : a' ∈ S) (hab : a' < b) (h : a' < a) :
    dn S a b < dn S a' b :=
  card_lt_card ⟨fun s hs => by
    rw [mem_filter] at hs ⊢; exact ⟨hs.1, h.le.trans hs.2.1, hs.2.2⟩, fun h1 => by
    have := (mem_filter.1 (h1 (mem_filter.2 ⟨hb, le_rfl, hab⟩))).2.1
    exact absurd this (not_le.2 h)⟩

lemma up_subset {S S' : Finset α} (h : S ⊆ S') (a b : α) : up S a b ≤ up S' a b :=
  card_le_card (filter_subset_filter _ h)

lemma up_add {S : Finset α} {a b c : α} (h1 : a ≤ b) (h2 : b ≤ c) :
    up S a c = up S a b + up S b c := by
  unfold up
  rw [← card_union_of_disjoint]
  · congr 1
    ext s
    simp only [mem_union, mem_filter]
    constructor
    · rintro ⟨h, h3, h4⟩
      rcases le_or_gt s b with h5 | h5
      · exact .inl ⟨h, h3, h5⟩
      · exact .inr ⟨h, h5, h4⟩
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩)
      · exact ⟨h, h3, h4.trans h2⟩
      · exact ⟨h, h1.trans_lt h3, h4⟩
  · refine disjoint_left.2 fun s hs hs' => ?_
    rw [mem_filter] at hs hs'
    exact absurd hs.2.2 (not_le.2 hs'.2.1)

lemma up_le_all {S : Finset α} (a b : α) : up S a b ≤ #{s ∈ S | a < s} :=
  card_le_card fun s hs => by
    rw [mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.1⟩

/-- An element of `S` is among the first `k` successors of at most `k` elements. -/
lemma card_up_fiber (S : Finset α) {x : α} (hx : x ∈ S) (k : ℕ) :
    #{s ∈ S | s < x ∧ up S s x ≤ k} ≤ k := by
  set X := S.filter fun s => s < x ∧ up S s x ≤ k with hX
  rcases X.eq_empty_or_nonempty with h | h
  · simp [h]
  · set a := X.min' h
    have ha := X.min'_mem h
    have ha' := (mem_filter.1 ha).2
    refine le_trans ?_ ha'.2
    have h1 : insert x (X.erase a) ⊆ S.filter fun s => a < s ∧ s ≤ x := by
      intro s hs
      rcases mem_insert.1 hs with rfl | hs
      · exact mem_filter.2 ⟨hx, ha'.1, le_rfl⟩
      · have h2 := mem_of_mem_erase hs
        exact mem_filter.2 ⟨(mem_filter.1 h2).1, lt_of_le_of_ne (X.min'_le _ h2)
          (ne_of_mem_erase hs).symm, (mem_filter.1 h2).2.1.le⟩
    refine le_trans (le_of_eq ?_) (card_le_card h1)
    rw [card_insert_of_notMem, card_erase_of_mem ha]
    · have := card_pos.2 h; omega
    · intro h3
      exact lt_irrefl x (mem_filter.1 (mem_of_mem_erase h3)).2.1

/-- Fewer than `k` successors: at most `k` elements. -/
lemma card_few_above (S : Finset α) (k : ℕ) : #{s ∈ S | #{x ∈ S | s < x} < k} ≤ k := by
  set X := S.filter fun s => #{x ∈ S | s < x} < k with hX
  rcases X.eq_empty_or_nonempty with h | h
  · simp [h]
  · have ha := X.min'_mem h
    have ha' := (mem_filter.1 ha).2
    have h1 : X.erase (X.min' h) ⊆ S.filter fun x => X.min' h < x := fun s hs => by
      have h2 := mem_of_mem_erase hs
      exact mem_filter.2 ⟨(mem_filter.1 h2).1, lt_of_le_of_ne (X.min'_le _ h2)
        (ne_of_mem_erase hs).symm⟩
    have := card_le_card h1
    rw [card_erase_of_mem ha] at this
    omega

end Ranks

section Int

private lemma card_neg (S : Finset ℤ) (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ s, P s ↔ Q (-s)) : #{s ∈ S | P s} = #{s ∈ S.image Neg.neg | Q s} := by
  rw [filter_image, card_image_of_injective _ neg_injective]
  exact congrArg card (filter_congr fun s _ => h s)

private lemma dn_eq_up (S : Finset ℤ) (a b : ℤ) : dn S a b = up (S.image Neg.neg) (-b) (-a) :=
  card_neg S _ _ fun s => by omega

lemma card_dn (S : Finset ℤ) (x : ℤ) {i j : ℕ} (hi : 1 ≤ i) (hj : j ≤ #{s ∈ S | s < x}) :
    #{s ∈ S | s < x ∧ i ≤ dn S s x ∧ dn S s x ≤ j} = j + 1 - i := by
  rw [← card_up (S.image Neg.neg) (-x) hi (by rwa [← card_neg S (fun s => s < x) _ fun s => by omega])]
  refine card_neg S _ _ fun s => ?_
  rw [dn_eq_up]
  exact and_congr (by omega) Iff.rfl

lemma card_dn_fiber (S : Finset ℤ) {x : ℤ} (hx : x ∈ S) (k : ℕ) :
    #{s ∈ S | x < s ∧ dn S x s ≤ k} ≤ k := by
  refine le_trans (le_of_eq ?_) (card_up_fiber (S.image Neg.neg) (mem_image_of_mem _ hx) k)
  refine card_neg S _ _ fun s => ?_
  rw [dn_eq_up]
  exact and_congr (by omega) Iff.rfl

lemma card_few_below (S : Finset ℤ) (k : ℕ) : #{s ∈ S | #{x ∈ S | x < s} < k} ≤ k := by
  refine le_trans (le_of_eq ?_) (card_few_above (S.image Neg.neg) k)
  refine card_neg S _ _ fun s => ?_
  rw [card_neg S (fun x => x < s) (fun x => -s < x) fun x => by omega]

end Int

/-- If `t` steps in `S` always cover more than `D`, then `k t` steps cover more than `k D`. -/
lemma hop {S : Finset ℤ} {t : ℕ} (ht : 1 ≤ t) {D : ℤ}
    (h : ∀ s ∈ S, ∀ s' ∈ S, s < s' → t ≤ up S s s' → D < s' - s) :
    ∀ k : ℕ, 1 ≤ k → ∀ s ∈ S, ∀ s' ∈ S, k * t ≤ up S s s' → k * D < s' - s := by
  intro k hk
  have hlt : ∀ s s', 1 ≤ up S s s' → s < s' := fun s s' h1 => by
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < up S s s' from h1)
    have := (mem_filter.1 hx).2
    exact this.1.trans_le this.2
  induction k, hk using Nat.le_induction with
  | base =>
    intro s hs s' hs' h1
    have := h s hs s' hs' (hlt _ _ (by omega)) (by omega)
    simpa using this
  | succ k hk ih =>
    intro s hs s' hs' h1
    have h2 : t ≤ #{x ∈ S | s < x} := by
      have := up_le_all (S := S) s s'
      nlinarith
    have h3 := card_up S s ht h2
    obtain ⟨x, hx⟩ : ∃ x ∈ S, s < x ∧ t ≤ up S s x ∧ up S s x ≤ t := by
      have : 0 < #{x ∈ S | s < x ∧ t ≤ up S s x ∧ up S s x ≤ t} := by omega
      obtain ⟨x, hx⟩ := card_pos.1 this
      exact ⟨x, (mem_filter.1 hx)⟩
    obtain ⟨hxS, hsx, h4, h5⟩ := hx
    have h6 : x ≤ s' := by
      by_contra h7
      push Not at h7
      have := up_mono_right (S := S) (a := s) h7.le
      nlinarith
    have h7 := up_add (S := S) hsx.le h6
    have h8 := ih x hxS s' hs' (by nlinarith)
    have h9 := h s hs x hxS hsx h4
    push_cast
    linarith

/-! ## The array estimate -/

section Arrays

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Some `r` terms have at least their share of a sum. -/
lemma exists_heavy_subset (U : Finset ι) (g : ι → ℕ) {r : ℕ} (hr : r ≤ #U) :
    ∃ U₀ ⊆ U, #U₀ = r ∧ r * ∑ u ∈ U, g u ≤ #U * ∑ u ∈ U₀, g u := by
  induction hn : #U - r generalizing U with
  | zero => exact ⟨U, subset_rfl, by omega, by rw [show r = #U by omega]⟩
  | succ n ih =>
    have hU : U.Nonempty := card_pos.1 (by omega)
    obtain ⟨a, ha, hmin⟩ := exists_min_image U g hU
    have hc := card_erase_of_mem ha
    obtain ⟨U₀, h1, h2, h3⟩ := ih (U.erase a) (by omega) (by omega)
    refine ⟨U₀, h1.trans (erase_subset _ _), h2, ?_⟩
    have h4 := add_sum_erase U g ha
    have h5 : #(U.erase a) * g a ≤ ∑ u ∈ U.erase a, g u := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun u hu => hmin u (mem_of_mem_erase hu)
    obtain ⟨k, hk⟩ : ∃ k, #U = k + 1 := ⟨#U - 1, by omega⟩
    rw [hc, hk] at h3 h5
    simp only [Nat.add_sub_cancel] at h3 h5
    rw [← h4, hk]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have : r = 0 := by omega
      simp [this]
    · refine le_of_mul_le_mul_left ?_ hkpos
      calc k * (r * (g a + ∑ u ∈ U.erase a, g u))
          = r * (k * g a) + k * (r * ∑ u ∈ U.erase a, g u) := by ring
        _ ≤ r * (∑ u ∈ U.erase a, g u) + k * (r * ∑ u ∈ U.erase a, g u) := by gcongr
        _ = (k + 1) * (r * ∑ u ∈ U.erase a, g u) := by ring
        _ ≤ (k + 1) * (k * ∑ u ∈ U₀, g u) := by gcongr
        _ = k * ((k + 1) * ∑ u ∈ U₀, g u) := by ring

/-- The labels seen in a subarray. -/
def labels (E : ι → κ → Prop) [∀ i j, Decidable (E i j)] (f : ι → κ → ℤ) (U : Finset ι)
    (V : Finset κ) : Finset ℤ :=
  ((U ×ˢ V).filter fun p => E p.1 p.2).image fun p => f p.1 p.2

/-- **The greedy array estimate** (Section 2 of `CUT.md`). In a labelled array with at least
`1 / k` of its cells occupied and at most `D` equal labels in any row or column, some `r` rows and
at most `|V| / r + 1` columns show at least `|V| / (2 k D)` labels. -/
theorem exists_small_subarray (U : Finset ι) (V : Finset κ) (E : ι → κ → Prop)
    [∀ i j, Decidable (E i j)] (f : ι → κ → ℤ) {D k r : ℕ}
    (hE : #U * #V ≤ k * #{p ∈ U ×ˢ V | E p.1 p.2})
    (hrow : ∀ u ∈ U, ∀ l, #{v ∈ V | E u v ∧ f u v = l} ≤ D)
    (hcol : ∀ v ∈ V, ∀ l, #{u ∈ U | E u v ∧ f u v = l} ≤ D)
    (hr : 1 ≤ r) (hrU : r ≤ #U) :
    ∃ U₀ ⊆ U, #U₀ = r ∧ ∃ V₀ ⊆ V, #V₀ ≤ #V / r + 1 ∧ #V ≤ 2 * k * D * #(labels E f U₀ V₀) := by
  have hcells : ∀ U' ⊆ U, #{p ∈ U' ×ˢ V | E p.1 p.2} = ∑ u ∈ U', #{v ∈ V | E u v} := by
    intro U' _
    rw [card_filter, sum_product]
    exact sum_congr rfl fun u _ => (card_filter _ _).symm
  obtain ⟨U₀, hU₀, hc, h1⟩ := exists_heavy_subset U (fun u => #{v ∈ V | E u v}) hrU
  rw [← hcells U subset_rfl, ← hcells U₀ hU₀] at h1
  have hUpos : 0 < #U := by omega
  have h2 : r * #V ≤ k * #{p ∈ U₀ ×ˢ V | E p.1 p.2} := by
    refine le_of_mul_le_mul_left ?_ hUpos
    calc #U * (r * #V) = r * (#U * #V) := by ring
      _ ≤ r * (k * #{p ∈ U ×ˢ V | E p.1 p.2}) := by gcongr
      _ = k * (r * #{p ∈ U ×ˢ V | E p.1 p.2}) := by ring
      _ ≤ k * (#U * #{p ∈ U₀ ×ˢ V | E p.1 p.2}) := by gcongr
      _ = _ := by ring
  refine ⟨U₀, hU₀, hc, ?_⟩
  suffices H : ∀ j, ∃ V₀ ⊆ V, #V₀ ≤ j ∧
      (#V ≤ 2 * k * D * #(labels E f U₀ V₀) ∨ j * r ≤ 2 * k * D * #(labels E f U₀ V₀)) by
    obtain ⟨V₀, h3, h4, h5⟩ := H (#V / r + 1)
    refine ⟨V₀, h3, h4, h5.elim id fun h6 => le_trans ?_ h6⟩
    have := Nat.lt_div_mul_add (a := #V) (b := r) (by omega)
    nlinarith
  intro j
  induction j with
  | zero => exact ⟨∅, empty_subset _, by simp, .inr (by simp)⟩
  | succ j ih =>
    obtain ⟨V₀, h3, h4, h5⟩ := ih
    by_cases h6 : #V ≤ 2 * k * D * #(labels E f U₀ V₀)
    · exact ⟨V₀, h3, by omega, .inl h6⟩
    have h5 := h5.resolve_left h6
    push Not at h6
    set Λ := labels E f U₀ V₀ with hΛ
    have hseen : #{p ∈ U₀ ×ˢ V | E p.1 p.2 ∧ f p.1 p.2 ∈ Λ} ≤ r * (#Λ * D) := by
      rw [card_filter, sum_product, ← hc, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun u hu => ?_
      rw [← card_filter]
      refine (card_le_mul_card_image (f := fun v => f u v) _ D fun l _ => ?_).trans ?_
      · rw [filter_filter]
        refine le_trans (card_le_card fun v hv => ?_) (hrow u (hU₀ hu) l)
        rw [mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.1.1, hv.2.2⟩
      · rw [mul_comm]
        gcongr
        intro l hl
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hl
        exact (mem_filter.1 hv).2.2
    have hsplit : #{p ∈ U₀ ×ˢ V | E p.1 p.2} ≤ #{p ∈ U₀ ×ˢ V | E p.1 p.2 ∧ f p.1 p.2 ∈ Λ} +
        #{p ∈ U₀ ×ˢ V | E p.1 p.2 ∧ f p.1 p.2 ∉ Λ} := by
      rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]
    have hV : V.Nonempty := card_pos.1 (by omega)
    obtain ⟨v, hv, h7⟩ : ∃ v ∈ V, r ≤ 2 * k * #{u ∈ U₀ | E u v ∧ f u v ∉ Λ} := by
      by_contra hcon
      push Not at hcon
      have h8 : 2 * k * #{p ∈ U₀ ×ˢ V | E p.1 p.2 ∧ f p.1 p.2 ∉ Λ} < #V * r := by
        rw [card_filter, sum_product_right, mul_sum, ← smul_eq_mul (#V), ← sum_const]
        refine sum_lt_sum_of_nonempty hV fun v hv => ?_
        rw [← card_filter]
        exact hcon v hv
      have h9 : k * #{p ∈ U₀ ×ˢ V | E p.1 p.2 ∧ f p.1 p.2 ∈ Λ} ≤ k * (r * (#Λ * D)) := by gcongr
      have h10 := Nat.mul_le_mul_left k hsplit
      have h11 : r * (2 * k * D * #Λ) ≤ r * #V := Nat.mul_le_mul_left r h6.le
      nlinarith
    refine ⟨insert v V₀, insert_subset hv h3, (card_insert_le _ _).trans (by omega), .inr ?_⟩
    have h8 : #{u ∈ U₀ | E u v ∧ f u v ∉ Λ} ≤
        D * #(({u ∈ U₀ | E u v ∧ f u v ∉ Λ} : Finset ι).image fun u => f u v) := by
      refine card_le_mul_card_image _ D fun l _ => ?_
      rw [filter_filter]
      refine le_trans (card_le_card fun u hu => ?_) (hcol v hv l)
      rw [mem_filter] at hu ⊢
      exact ⟨hU₀ hu.1, hu.2.1.1, hu.2.2⟩
    have h9 : #Λ + #(({u ∈ U₀ | E u v ∧ f u v ∉ Λ} : Finset ι).image fun u => f u v) ≤
        #(labels E f U₀ (insert v V₀)) := by
      rw [← card_union_of_disjoint]
      · refine card_le_card (union_subset ?_ ?_)
        · refine image_subset_image (filter_subset_filter _ ?_)
          exact product_subset_product subset_rfl (subset_insert _ _)
        · intro l hl
          obtain ⟨u, hu, rfl⟩ := mem_image.1 hl
          rw [mem_filter] at hu
          exact mem_image.2 ⟨(u, v), mem_filter.2 ⟨mem_product.2 ⟨hu.1, mem_insert_self _ _⟩,
            hu.2.1⟩, rfl⟩
      · refine disjoint_left.2 fun l h1 h2 => ?_
        obtain ⟨u, hu, rfl⟩ := mem_image.1 h2
        exact (mem_filter.1 hu).2.2 h1
    calc (j + 1) * r = j * r + r := by ring
      _ ≤ 2 * k * D * #Λ + 2 * k * (D * #(({u ∈ U₀ | E u v ∧ f u v ∉ Λ} : Finset ι).image
          fun u => f u v)) := by
          refine add_le_add h5 (h7.trans ?_)
          gcongr
      _ = 2 * k * D * (#Λ + #(({u ∈ U₀ | E u v ∧ f u v ∉ Λ} : Finset ι).image
          fun u => f u v)) := by ring
      _ ≤ _ := by gcongr

end Arrays

end Erdos84CycleSets
