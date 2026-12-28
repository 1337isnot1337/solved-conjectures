import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness

/-!
# Transversals and small covers of an even Latin square

Let `t` be the number of transversals of a Latin square of positive even order `n`,
`q` the number of sets of `n + 1` entries meeting every row, column and symbol, and
`qmin` the number of those that are minimal under inclusion.  Then
`t ≡ 2 q ≡ 2 qmin (mod 4)` (`latinSquare_covers_congruence`).  This is Conjecture 1 of
Best, Marbach, Stones and Wanless, *Covers and partial transversals of Latin squares*.

The general form (`card_covers_modEq`) concerns a finite set of objects carrying one label
from each of `d ≥ 3` classes of the same positive even size, such that all line counts
have the same parity.  Different objects may carry the same labels.

The proof is self-contained: inclusion–exclusion over the missing labels, a pointwise
congruence modulo four, two complementation involutions, and the equality of the ranks
of a binary matrix and its transpose.

Covers are sets of cells (of objects); `covers lab k` collects those with `k` elements.
`card_covers_eq_card_transversals` identifies the covers of size `n` of a Latin square
with the usual transversals.  `latinHypercube_covers_congruence` applies the general
form to Latin hypercubes with at least two inputs.
-/

namespace BestMarbachStonesWanless

open Finset

/-! ## Covers -/

section Defs

variable {E ι : Type*} {V : ι → Type*}

/-- The set `S` of objects uses every label of the class with labelling `f`. -/
def Meets {α : Type*} (f : E → α) (S : Finset E) : Prop := ∀ v, ∃ e ∈ S, f e = v

/-- `S` meets every label of every class; `lab e i` is the label of `e` in class `i`. -/
def IsCover (lab : E → ∀ i, V i) (S : Finset E) : Prop := ∀ i, Meets (fun e => lab e i) S

/-- A cover no proper subset of which is a cover. -/
def IsMinimalCover (lab : E → ∀ i, V i) (S : Finset E) : Prop :=
  IsCover lab S ∧ ∀ T ⊂ S, ¬ IsCover lab T

open Classical in
/-- The covers consisting of exactly `k` objects. -/
noncomputable def covers [Fintype E] (lab : E → ∀ i, V i) (k : ℕ) : Finset (Finset E) :=
  (univ.powersetCard k).filter (IsCover lab)

open Classical in
/-- The minimal covers consisting of exactly `k` objects. -/
noncomputable def minimalCovers [Fintype E] (lab : E → ∀ i, V i) (k : ℕ) : Finset (Finset E) :=
  (univ.powersetCard k).filter (IsMinimalCover lab)

lemma mem_covers [Fintype E] {lab : E → ∀ i, V i} {k : ℕ} {S : Finset E} :
    S ∈ covers lab k ↔ S.card = k ∧ IsCover lab S := by
  simp [covers, mem_powersetCard]

lemma mem_minimalCovers [Fintype E] {lab : E → ∀ i, V i} {k : ℕ} {S : Finset E} :
    S ∈ minimalCovers lab k ↔ S.card = k ∧ IsMinimalCover lab S := by
  simp [minimalCovers, mem_powersetCard]

end Defs

/-! ## Inclusion–exclusion -/

section Sieve

variable {E α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

open Classical in
lemma sieve (f : E → α) (S : Finset E) :
    (∑ X : Finset α, (-1 : R) ^ Xᶜ.card * (if ∀ e ∈ S, f e ∈ X then 1 else 0))
      = if Meets f S then 1 else 0 := by
  have h1 : (∑ X : Finset α, (-1 : R) ^ Xᶜ.card * (if ∀ e ∈ S, f e ∈ X then 1 else 0))
      = ∑ Z ∈ (S.image f)ᶜ.powerset, (-1 : R) ^ Z.card := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_nbij' compl compl ?_ ?_ (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
      (fun _ _ => rfl)
    · intro X hX
      rw [mem_filter] at hX
      rw [mem_powerset, compl_subset_compl, image_subset_iff]
      exact hX.2
    · intro Z hZ
      rw [mem_powerset] at hZ
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have : S.image f ⊆ Zᶜ := subset_compl_comm.mp hZ
      exact image_subset_iff.mp this
  have h2 : (S.image f)ᶜ = ∅ ↔ Meets f S := by
    rw [compl_eq_empty_iff, eq_univ_iff_forall]
    simp only [mem_image, Meets]
  have h3 := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := (S.image f)ᶜ))
  push_cast at h3
  rw [h1, h3]
  simp only [h2]

end Sieve

/-! ## Counting choices that meet one class -/

section Fiber

variable {E C : Type*} [DecidableEq E] [Fintype C] [DecidableEq C]

open Classical in
lemma card_meets_eq_pi (V : Finset E) (c : E → C) (k : ℕ) :
    ((V.powersetCard k).filter (Meets c)).card
      = ((Fintype.piFinset fun z => (V.filter (c · = z)).powerset.filter (·.Nonempty)).filter
          fun g => ∑ z, (g z).card = k).card := by
  have key : ∀ g ∈ Fintype.piFinset (fun z => (V.filter (c · = z)).powerset.filter (·.Nonempty)),
      (∀ z, (univ.biUnion g).filter (c · = z) = g z) ∧
      (univ.biUnion g).card = ∑ z, (g z).card := by
    intro g hg
    simp only [Fintype.mem_piFinset, mem_filter, mem_powerset] at hg
    have hc : ∀ z, ∀ e ∈ g z, c e = z := fun z e he => (mem_filter.mp ((hg z).1 he)).2
    refine ⟨fun z => ?_, card_biUnion fun x _ y _ hxy => ?_⟩
    · ext e
      simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨w, hw⟩, rfl⟩
        rwa [hc w e hw]
      · exact fun he => ⟨⟨z, he⟩, hc z e he⟩
    · exact disjoint_left.mpr fun e hx hy => hxy ((hc x e hx).symm.trans (hc y e hy))
  have hS : ∀ S : Finset E, univ.biUnion (fun z => S.filter (c · = z)) = S := by
    intro S; ext e; simp
  refine card_nbij' (fun S z => S.filter (c · = z)) (fun g => univ.biUnion g) ?_ ?_
    (fun S _ => hS S) ?_
  · intro S h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at h
    obtain ⟨⟨hSV, hk⟩, hm⟩ := h
    have hg : (fun z => S.filter (c · = z)) ∈
        Fintype.piFinset (fun z => (V.filter (c · = z)).powerset.filter (·.Nonempty)) := by
      simp only [Fintype.mem_piFinset, mem_filter, mem_powerset]
      intro z
      refine ⟨filter_subset_filter _ hSV, ?_⟩
      obtain ⟨e, he, hez⟩ := hm z
      exact ⟨e, mem_filter.mpr ⟨he, hez⟩⟩
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨hg, ?_⟩
    have := (key _ hg).2
    rw [hS] at this
    omega
  · intro g h
    simp only [coe_filter, Set.mem_ofPred_eq] at h
    obtain ⟨hg, hk⟩ := h
    have hg' := hg
    simp only [Fintype.mem_piFinset, mem_filter, mem_powerset] at hg'
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
    refine ⟨⟨?_, (key g hg).2.trans hk⟩, fun z => ?_⟩
    · exact biUnion_subset.mpr fun z _ => (hg' z).1.trans (filter_subset _ _)
    · obtain ⟨e, he⟩ := (hg' z).2
      exact ⟨e, mem_biUnion.mpr ⟨z, mem_univ _, he⟩, (mem_filter.mp ((hg' z).1 he)).2⟩
  · intro g h
    simp only [coe_filter, Set.mem_ofPred_eq] at h
    exact funext (key g h.1).1

open Classical in
/-- Choosing exactly as many objects as there are labels, with every label used. -/
lemma card_meets_exact (V : Finset E) (c : E → C) :
    ((V.powersetCard (Fintype.card C)).filter (Meets c)).card
      = ∏ z, (V.filter (c · = z)).card := by
  rw [card_meets_eq_pi]
  have : ((Fintype.piFinset fun z => (V.filter (c · = z)).powerset.filter (·.Nonempty)).filter
        fun g => ∑ z, (g z).card = Fintype.card C)
      = Fintype.piFinset fun z => (V.filter (c · = z)).powersetCard 1 := by
    ext g
    simp only [mem_filter, Fintype.mem_piFinset, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨hg, hsum⟩ z
      refine ⟨(hg z).1, ?_⟩
      have h1 : ∀ w ∈ (univ : Finset C), 1 ≤ (g w).card := fun w _ => card_pos.mpr (hg w).2
      have := (sum_eq_sum_iff_of_le h1).mp (by rw [hsum]; simp)
      exact (this z (mem_univ _)).symm
    · intro hg
      refine ⟨fun z => ⟨(hg z).1, card_pos.mp (by rw [(hg z).2]; omega)⟩, ?_⟩
      simp [(hg _).2]
  rw [this, Fintype.card_piFinset]
  simp

open Classical in
/-- Choosing one object more than there are labels, with every label used. -/
lemma card_meets_succ (V : Finset E) (c : E → C) :
    ((V.powersetCard (Fintype.card C + 1)).filter (Meets c)).card
      = ∑ z, (V.filter (c · = z)).card.choose 2
          * ∏ w ∈ univ.erase z, (V.filter (c · = w)).card := by
  rw [card_meets_eq_pi]
  set F : C → Finset E := fun z => V.filter (c · = z) with hF
  set G : C → C → Finset (Finset E) :=
    fun z => Function.update (fun w => (F w).powersetCard 1) z ((F z).powersetCard 2) with hG
  have hmemG : ∀ z g, g ∈ Fintype.piFinset (G z) ↔
      (∀ w, g w ⊆ F w) ∧ (g z).card = 2 ∧ ∀ w, w ≠ z → (g w).card = 1 := by
    intro z g
    rw [Fintype.mem_piFinset]
    constructor
    · intro h
      have hz := h z
      rw [hG] at hz
      simp only [Function.update_self, mem_powersetCard] at hz
      have hw : ∀ w, w ≠ z → g w ⊆ F w ∧ (g w).card = 1 := by
        intro w hwz
        have := h w
        rw [hG] at this
        simpa only [Function.update_of_ne hwz, mem_powersetCard] using this
      refine ⟨fun w => ?_, hz.2, fun w hwz => (hw w hwz).2⟩
      rcases eq_or_ne w z with rfl | hwz
      exacts [hz.1, (hw w hwz).1]
    · rintro ⟨h1, h2, h3⟩ w
      rcases eq_or_ne w z with rfl | hwz
      · simp only [hG, Function.update_self, mem_powersetCard]
        exact ⟨h1 w, h2⟩
      · simp only [hG, Function.update_of_ne hwz, mem_powersetCard]
        exact ⟨h1 w, h3 w hwz⟩
  have hsum2 : ∀ (g : C → Finset E) (z : C), (g z).card = 2 → (∀ w, w ≠ z → (g w).card = 1) →
      ∑ w, (g w).card = Fintype.card C + 1 := by
    intro g z h2 h1
    rw [← add_sum_erase _ _ (mem_univ z), h2,
      sum_congr rfl (g := fun _ => 1) (fun w hw => h1 w (ne_of_mem_erase hw))]
    have : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨z⟩
    rw [sum_const, card_erase_of_mem (mem_univ z), card_univ, smul_eq_mul]
    omega
  have : ((Fintype.piFinset fun z => (F z).powerset.filter (·.Nonempty)).filter
        fun g => ∑ z, (g z).card = Fintype.card C + 1)
      = univ.biUnion fun z => Fintype.piFinset (G z) := by
    ext g
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, hmemG]
    simp only [Fintype.mem_piFinset, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hg, hsum⟩
      have h1 : ∀ w, 1 ≤ (g w).card := fun w => card_pos.mpr (hg w).2
      have hex : ∃ z, 2 ≤ (g z).card := by
        by_contra h
        push Not at h
        have : ∑ w, (g w).card = ∑ _w : C, 1 :=
          sum_congr rfl fun w _ => by have := h w; have := h1 w; omega
        simp at this
        omega
      obtain ⟨z, hz⟩ := hex
      have hsplit := add_sum_erase univ (fun w => (g w).card) (mem_univ z)
      have hle : ∀ w ∈ univ.erase z, 1 ≤ (g w).card := fun w _ => h1 w
      have hlow := sum_le_sum hle
      have hc : ∑ _w ∈ univ.erase z, 1 = Fintype.card C - 1 := by
        simp [card_erase_of_mem]
      have : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨z⟩
      have hz2 : (g z).card = 2 := by omega
      have heq : ∑ _w ∈ univ.erase z, 1 = ∑ w ∈ univ.erase z, (g w).card := by omega
      refine ⟨z, fun w => (hg w).1, hz2, fun w hwz => ?_⟩
      exact ((sum_eq_sum_iff_of_le hle).mp heq w (mem_erase.mpr ⟨hwz, mem_univ _⟩)).symm
    · rintro ⟨z, hsub, h2, h1⟩
      refine ⟨fun w => ⟨hsub w, card_pos.mp ?_⟩, hsum2 g z h2 h1⟩
      rcases eq_or_ne w z with rfl | hwz
      · omega
      · rw [h1 w hwz]; omega
  rw [this, card_biUnion]
  · refine sum_congr rfl fun z _ => ?_
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ z)]
    congr 1
    · simp [hG, card_powersetCard, hF]
    · refine prod_congr rfl fun w hw => ?_
      simp only [hG, Function.update_of_ne (ne_of_mem_erase hw), card_powersetCard,
        Nat.choose_one_right, hF]
  · intro x _ y _ hxy
    refine disjoint_left.mpr fun g hx hy => ?_
    rw [hmemG] at hx hy
    have := hx.2.1
    rw [hy.2.2 x hxy] at this
    omega

end Fiber

/-! ## The pointwise congruence -/

section Pointwise

variable {C : Type*} [DecidableEq C]

lemma two_mul_succ_count (s : Finset C) (a : C → ℕ) :
    2 * ∑ z ∈ s, ((a z).choose 2 : ZMod 4) * ∏ w ∈ s.erase z, (a w : ZMod 4)
      = (∏ z ∈ s, (a z : ZMod 4)) * ∑ z ∈ s, ((a z : ZMod 4) - 1) := by
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have h : ∀ n : ℕ, 2 * (n.choose 2 : ZMod 4) = (n : ZMod 4) * ((n : ZMod 4) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      linear_combination ih
  rw [← mul_prod_erase s (fun w => (a w : ZMod 4)) hz]
  linear_combination (∏ w ∈ s.erase z, (a w : ZMod 4)) * h (a z)

/-- `P - 2 Q` is `1` modulo four if every count is odd, and `0` otherwise. -/
lemma pointwise (s : Finset C) (a : C → ℕ) :
    (∏ z ∈ s, (a z : ZMod 4)) - (∏ z ∈ s, (a z : ZMod 4)) * ∑ z ∈ s, ((a z : ZMod 4) - 1)
      = if ∀ z ∈ s, (a z : ZMod 2) = 1 then 1 else 0 := by
  have cast4 : ∀ n : ℕ, (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) :=
    fun n => (ZMod.natCast_mod n 4).symm
  have cast2 : ∀ n : ℕ, (n : ZMod 2) = ((n % 4 : ℕ) : ZMod 2) := fun n => by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4)]
  -- the invariant: `(P, S)` with `S = ∑ (a - 1)`
  have main : ∀ s : Finset C,
      ((∀ z ∈ s, (a z : ZMod 2) = 1) →
        (∏ z ∈ s, (a z : ZMod 4)) = 1 + ∑ z ∈ s, ((a z : ZMod 4) - 1) ∧
        2 * ∑ z ∈ s, ((a z : ZMod 4) - 1) = 0 ∧
        (∑ z ∈ s, ((a z : ZMod 4) - 1)) ^ 2 = 0) ∧
      (¬ (∀ z ∈ s, (a z : ZMod 2) = 1) →
        (∏ z ∈ s, (a z : ZMod 4)) * (1 - ∑ z ∈ s, ((a z : ZMod 4) - 1)) = 0 ∧
        2 * (∏ z ∈ s, (a z : ZMod 4)) = 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      simp only [prod_insert hx, sum_insert hx, forall_mem_insert]
      obtain ⟨ih1, ih2⟩ := ih
      have hr : a x % 4 < 4 := Nat.mod_lt _ (by norm_num)
      rw [cast4 (a x), cast2 (a x)]
      generalize a x % 4 = r at hr ⊢
      generalize hP : (∏ z ∈ s, (a z : ZMod 4)) = P at ih1 ih2 ⊢
      generalize hS : (∑ z ∈ s, ((a z : ZMod 4) - 1)) = S at ih1 ih2 ⊢
      by_cases hall : ∀ z ∈ s, (a z : ZMod 2) = 1
      · obtain ⟨h1, h2, h3⟩ := ih1 hall
        subst h1
        clear ih1 ih2 hP hS
        have hS4 : S = 0 ∨ S = 2 := by revert h2 h3; revert S; decide
        constructor
        · intro h
          have hr' : r = 1 ∨ r = 3 := by
            have h' := h.1
            interval_cases r <;> revert h' <;> decide
          rcases hr' with rfl | rfl <;> rcases hS4 with rfl | rfl <;> decide
        · intro h
          have hr' : r = 0 ∨ r = 2 := by
            interval_cases r
            · simp
            · exact absurd ⟨by decide, hall⟩ h
            · simp
            · exact absurd ⟨by decide, hall⟩ h
          rcases hr' with rfl | rfl <;> rcases hS4 with rfl | rfl <;> decide
      · obtain ⟨h1, h2⟩ := ih2 hall
        refine ⟨fun h => absurd h.2 hall, fun _ => ?_⟩
        clear ih1 ih2 hP hS
        have : ∀ (r : Fin 4) (P S : ZMod 4), P * (1 - S) = 0 → 2 * P = 0 →
            ((r.val : ℕ) : ZMod 4) * P * (1 - (((r.val : ℕ) : ZMod 4) - 1 + S)) = 0 ∧
            2 * (((r.val : ℕ) : ZMod 4) * P) = 0 := by decide
        exact this ⟨r, hr⟩ P S h1 h2
  obtain ⟨m1, m2⟩ := main s
  split_ifs with h
  · obtain ⟨h1, -, h3⟩ := m1 h
    rw [h1]
    linear_combination (-1 : ZMod 4) * h3
  · linear_combination (m2 h).1

end Pointwise

/-! ## Complementation involutions -/

lemma sum_eq_two_mul_filter {β R : Type*} [CommSemiring R] (T : Finset β) (f : β → β)
    (p : β → Prop) [DecidablePred p] (w : β → R) (hmem : ∀ t ∈ T, f t ∈ T)
    (hff : ∀ t, f (f t) = t) (hp : ∀ t ∈ T, (p (f t) ↔ ¬ p t))
    (hw : ∀ t ∈ T, w (f t) = w t) :
    ∑ t ∈ T, w t = 2 * ∑ t ∈ T.filter p, w t := by
  have h : ∑ t ∈ T.filter (fun t => ¬ p t), w t = ∑ t ∈ T.filter p, w t := by
    refine sum_nbij' f f ?_ ?_ (fun t _ => hff t) (fun t _ => hff t) ?_
    · intro t ht
      rw [mem_filter] at ht ⊢
      exact ⟨hmem t ht.1, (hp t ht.1).mpr ht.2⟩
    · intro t ht
      rw [mem_filter] at ht ⊢
      exact ⟨hmem t ht.1, fun h => (hp t ht.1).mp h ht.2⟩
    · intro t ht
      exact (hw t (mem_filter.mp ht).1).symm
  rw [← sum_filter_add_sum_filter_not T p, h, two_mul]

lemma neg_one_pow_card_compl {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (h : Even (Fintype.card α)) (X : Finset α) :
    (-1 : R) ^ Xᶜ.card = (-1) ^ X.card := by
  have hc := card_add_card_compl X
  apply neg_one_pow_congr
  rw [← hc, Nat.even_add] at h
  exact h.symm

lemma even_card_compl_iff {α : Type*} [Fintype α] [DecidableEq α]
    (h : Even (Fintype.card α)) (X : Finset α) : Even Xᶜ.card ↔ Even X.card := by
  rw [← card_add_card_compl X, Nat.even_add] at h
  exact h.symm

/-! ## Binary tensors with constant line sums -/

section Tensor

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
  [DecidableEq C]

/-- Pairs `(X, Y)` for which every third label is met an odd number of times. -/
def adm (m : A → B → C → ZMod 2) : Finset (Finset A × Finset B) :=
  univ.filter fun p => ∀ z, ∑ x ∈ p.1, ∑ y ∈ p.2, m x y z = 1

/-- The number of admissible pairs whose first set has odd size. -/
def oddCount (m : A → B → C → ZMod 2) : ℕ := ((adm m).filter fun p => Odd p.1.card).card

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
lemma mem_adm {m : A → B → C → ZMod 2} {p : Finset A × Finset B} :
    p ∈ adm m ↔ ∀ z, ∑ x ∈ p.1, ∑ y ∈ p.2, m x y z = 1 := by simp [adm]

omit [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] in
lemma sum_compl_left {m : A → B → C → ZMod 2} {π : ZMod 2} (h1 : ∀ y z, ∑ x, m x y z = π)
    (X : Finset A) (Y : Finset B) (z : C) :
    ∑ x ∈ Xᶜ, ∑ y ∈ Y, m x y z = Y.card * π - ∑ x ∈ X, ∑ y ∈ Y, m x y z := by
  rw [eq_sub_iff_add_eq, sum_compl_add_sum, sum_comm]
  simp [h1]

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] in
lemma sum_compl_right {m : A → B → C → ZMod 2} {π : ZMod 2} (h2 : ∀ x z, ∑ y, m x y z = π)
    (X : Finset A) (Y : Finset B) (z : C) :
    ∑ x ∈ X, ∑ y ∈ Yᶜ, m x y z = X.card * π - ∑ x ∈ X, ∑ y ∈ Y, m x y z := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib]
  simp [sum_compl_add_sum, h2]

/-- A set of admissible pairs closed under both complements has signed size `0` mod 4. -/
lemma signed_sum_eq_zero (hA : Even (Fintype.card A)) (hB : Even (Fintype.card B))
    [Nonempty A] [Nonempty B] (T : Finset (Finset A × Finset B))
    (hl : ∀ p ∈ T, (p.1ᶜ, p.2) ∈ T) (hr : ∀ p ∈ T, (p.1, p.2ᶜ) ∈ T) :
    ∑ p ∈ T, (-1 : ZMod 4) ^ (p.1.card + p.2.card) = 0 := by
  obtain ⟨x0⟩ := ‹Nonempty A›
  obtain ⟨y0⟩ := ‹Nonempty B›
  rw [sum_eq_two_mul_filter T (fun p => (p.1ᶜ, p.2)) (fun p => x0 ∈ p.1) _ hl
    (fun p => by simp) (fun p _ => by simp)
    (fun p _ => by simp only [pow_add, neg_one_pow_card_compl hA])]
  rw [sum_eq_two_mul_filter (T.filter fun p => x0 ∈ p.1) (fun p => (p.1, p.2ᶜ))
    (fun p => y0 ∈ p.2) _
    (fun p hp => by
      rw [mem_filter] at hp ⊢
      exact ⟨hr p hp.1, hp.2⟩)
    (fun p => by simp) (fun p _ => by simp)
    (fun p _ => by simp only [pow_add, neg_one_pow_card_compl hB])]
  rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]

omit [DecidableEq B] [DecidableEq C] in
lemma even_oddCount (hA : Even (Fintype.card A)) [Nonempty A] {m : A → B → C → ZMod 2}
    {π : ZMod 2} (h1 : ∀ y z, ∑ x, m x y z = π)
    (hY : ∀ p ∈ adm m, Odd p.1.card → (p.2.card : ZMod 2) * π = 0) :
    Even (oddCount m) := by
  obtain ⟨x0⟩ := ‹Nonempty A›
  have key := sum_eq_two_mul_filter (R := ℕ) ((adm m).filter fun p => Odd p.1.card)
    (fun p => (p.1ᶜ, p.2)) (fun p => x0 ∈ p.1) (fun _ => 1)
    (fun p hp => by
      rw [mem_filter, mem_adm] at hp ⊢
      refine ⟨fun z => ?_, ?_⟩
      · rw [sum_compl_left h1, hY p (mem_adm.mpr hp.1) hp.2, hp.1 z]
        decide
      · have := card_add_card_compl p.1
        rw [← this, Nat.even_add] at hA
        rw [← Nat.not_even_iff_odd, ← hA, Nat.not_even_iff_odd]
        exact hp.2)
    (fun p => by simp) (fun p _ => by simp) (fun p _ => rfl)
  simp only [sum_const, smul_eq_mul, mul_one] at key
  exact ⟨_, key.trans (two_mul _)⟩

lemma card_solutions_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n (ZMod 2)) (h1 : M.mulVec 1 = 1) :
    Fintype.card {v : n → ZMod 2 // M.mulVec v = 1}
      = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
  have e : {v : n → ZMod 2 // M.mulVec v = 1} ≃ LinearMap.ker M.mulVecLin :=
    (Equiv.subRight (1 : n → ZMod 2)).subtypeEquiv fun v => by
      simp [Matrix.mulVec_sub, h1, sub_eq_zero]
  have : Fintype (LinearMap.ker M.mulVecLin) := Fintype.ofFinite _
  rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

/-- A binary matrix and its transpose have equally large kernels when both index sets
have the same size. -/
lemma card_solutions_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (h : Fintype.card m = Fintype.card n) (M : Matrix m n (ZMod 2))
    (hrow : M.mulVec 1 = 1) (hcol : M.transpose.mulVec 1 = 1) :
    Fintype.card {v : n → ZMod 2 // M.mulVec v = 1}
      = Fintype.card {v : m → ZMod 2 // M.transpose.mulVec v = 1} := by
  rw [card_solutions_eq M hrow, card_solutions_eq M.transpose hcol]
  congr 1
  have r1 := M.mulVecLin.finrank_range_add_finrank_ker
  have r2 := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  have r3 := M.rank_transpose
  unfold Matrix.rank at r3
  rw [Module.finrank_fintype_fun_eq_card] at r1 r2
  omega

/-- Finite sets as their binary indicator vectors. -/
def indicatorEquiv (α : Type*) [Fintype α] [DecidableEq α] : Finset α ≃ (α → ZMod 2) where
  toFun s x := if x ∈ s then 1 else 0
  invFun v := univ.filter fun x => v x = 1
  left_inv s := by ext x; simp
  right_inv v := by
    funext x
    have : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
    simpa using this (v x)

omit [DecidableEq A] [DecidableEq C] in
lemma oddCount_eq_sum (m : A → B → C → ZMod 2) :
    oddCount m = ∑ X ∈ univ.filter (fun X : Finset A => Odd X.card),
      Fintype.card {v : B → ZMod 2 //
        (Matrix.of fun z y => ∑ x ∈ X, m x y z).mulVec v = 1} := by
  have h1 : oddCount m = ∑ X ∈ univ.filter (fun X : Finset A => Odd X.card),
      (univ.filter fun Y : Finset B => ∀ z, ∑ x ∈ X, ∑ y ∈ Y, m x y z = 1).card := by
    unfold oddCount adm
    rw [filter_filter, card_filter, Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun X _ => ?_
    split_ifs with h <;> simp [h]
  rw [h1]
  refine sum_congr rfl fun X _ => ?_
  rw [Fintype.card_subtype]
  refine card_equiv (indicatorEquiv B) fun Y => ?_
  simp only [mem_filter, mem_univ, true_and, funext_iff]
  refine forall_congr' fun z => ?_
  have : (Matrix.of fun z y => ∑ x ∈ X, m x y z).mulVec (indicatorEquiv B Y) z
      = ∑ x ∈ X, ∑ y ∈ Y, m x y z := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, indicatorEquiv, Equiv.coe_fn_mk,
      mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter, sum_comm]
  rw [this, Pi.one_apply]

omit [DecidableEq A] in
/-- Exchanging the last two classes preserves the number of admissible pairs with an odd
first set. -/
lemma oddCount_swap (hBC : Fintype.card B = Fintype.card C) {m : A → B → C → ZMod 2}
    (h2 : ∀ x z, ∑ y, m x y z = 1) (h3 : ∀ x y, ∑ z, m x y z = 1) :
    oddCount m = oddCount fun x z y => m x y z := by
  rw [oddCount_eq_sum, oddCount_eq_sum]
  refine sum_congr rfl fun X hX => ?_
  have hX1 : (X.card : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr (mem_filter.mp hX).2
  refine card_solutions_transpose hBC.symm _ ?_ ?_
  · funext z
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one]
    rw [sum_comm]
    simp [h2, hX1]
  · funext y
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Pi.one_apply, mul_one]
    rw [sum_comm]
    simp [h3, hX1]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
/-- In an admissible pair, `|X| |Y| π` vanishes, the third class having even size. -/
lemma card_mul_eq_zero (hC : Even (Fintype.card C)) {m : A → B → C → ZMod 2} {π : ZMod 2}
    (h3 : ∀ x y, ∑ z, m x y z = π) {p : Finset A × Finset B} (hp : p ∈ adm m) :
    (p.1.card : ZMod 2) * p.2.card * π = 0 := by
  rw [mem_adm] at hp
  have : ∑ z, ∑ x ∈ p.1, ∑ y ∈ p.2, m x y z = (p.1.card : ZMod 2) * p.2.card * π := by
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset C)), h3]
    simp [mul_assoc]
  rw [← this]
  simp_rw [hp]
  simpa using (ZMod.natCast_eq_zero_iff_even.mpr hC)

omit [DecidableEq C] in
/-- Line parity zero: the signed number of admissible pairs vanishes. -/
lemma signed_adm_of_even (hA : Even (Fintype.card A)) (hB : Even (Fintype.card B))
    [Nonempty A] [Nonempty B] {m : A → B → C → ZMod 2}
    (h1 : ∀ y z, ∑ x, m x y z = 0) (h2 : ∀ x z, ∑ y, m x y z = 0) :
    ∑ p ∈ adm m, (-1 : ZMod 4) ^ (p.1.card + p.2.card) = 0 := by
  have neg : ∀ a : ZMod 2, a = 1 → -a = 1 := by decide
  refine signed_sum_eq_zero hA hB _ (fun p hp => ?_) (fun p hp => ?_)
  · rw [mem_adm] at hp ⊢
    intro z
    rw [sum_compl_left h1, mul_zero, zero_sub]
    exact neg _ (hp z)
  · rw [mem_adm] at hp ⊢
    intro z
    rw [sum_compl_right h2, mul_zero, zero_sub]
    exact neg _ (hp z)

omit [DecidableEq C] in
/-- Line parity one: only the pairs with exactly one odd side survive. -/
lemma signed_adm_of_odd (hA : Even (Fintype.card A)) (hB : Even (Fintype.card B))
    (hC : Even (Fintype.card C)) [Nonempty A] [Nonempty B] {m : A → B → C → ZMod 2}
    (h1 : ∀ y z, ∑ x, m x y z = 1) (h2 : ∀ x z, ∑ y, m x y z = 1)
    (h3 : ∀ x y, ∑ z, m x y z = 1) :
    ∑ p ∈ adm m, (-1 : ZMod 4) ^ (p.1.card + p.2.card)
      = -(oddCount m : ZMod 4) - (oddCount fun y x z => m x y z : ℕ) := by
  have neg : ∀ a : ZMod 2, a = 1 → -a = 1 := by decide
  have ev : ∀ n : ℕ, Even n → (n : ZMod 2) = 0 := fun n h => ZMod.natCast_eq_zero_iff_even.mpr h
  have hodd : ∀ p ∈ adm m, Odd p.1.card → Even p.2.card := by
    intro p hp h
    have := card_mul_eq_zero hC h3 hp
    rw [ZMod.natCast_eq_one_iff_odd.mpr h, one_mul, mul_one] at this
    exact ZMod.natCast_eq_zero_iff_even.mp this
  rw [← sum_filter_add_sum_filter_not (adm m) (fun p => Odd p.1.card)]
  have S1 : ∑ p ∈ (adm m).filter (fun p => Odd p.1.card), (-1 : ZMod 4) ^ (p.1.card + p.2.card)
      = -(oddCount m : ZMod 4) := by
    rw [sum_congr rfl (g := fun _ => (-1 : ZMod 4))]
    · simp [oddCount]
    · intro p hp
      rw [mem_filter] at hp
      exact Odd.neg_one_pow (hp.2.add_even (hodd p hp.1 hp.2))
  rw [S1, ← sum_filter_add_sum_filter_not
    ((adm m).filter fun p => ¬ Odd p.1.card) (fun p => Odd p.2.card)]
  have S2 : ∑ p ∈ ((adm m).filter fun p => ¬ Odd p.1.card).filter (fun p => Odd p.2.card),
      (-1 : ZMod 4) ^ (p.1.card + p.2.card) = -(oddCount fun y x z => m x y z : ℕ) := by
    rw [sum_congr rfl (g := fun _ => (-1 : ZMod 4))]
    · have : (((adm m).filter fun p => ¬ Odd p.1.card).filter (fun p => Odd p.2.card)).card
          = oddCount fun y x z => m x y z := by
        unfold oddCount
        refine card_equiv (Equiv.prodComm _ _) fun p => ?_
        simp only [mem_filter, mem_adm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        constructor
        · rintro ⟨⟨hp, -⟩, hy⟩
          exact ⟨fun z => by rw [sum_comm]; exact hp z, hy⟩
        · rintro ⟨hp, hy⟩
          have hp' : ∀ z, ∑ x ∈ p.1, ∑ y ∈ p.2, m x y z = 1 :=
            fun z => by rw [sum_comm]; exact hp z
          refine ⟨⟨hp', fun hx => ?_⟩, hy⟩
          exact Nat.not_even_iff_odd.mpr hy (hodd p (mem_adm.mpr hp') hx)
      rw [sum_const, this]
      simp
    · intro p hp
      simp only [mem_filter, Nat.not_odd_iff_even] at hp
      exact Odd.neg_one_pow (hp.1.2.add_odd hp.2)
  have S3 : ∑ p ∈ ((adm m).filter fun p => ¬ Odd p.1.card).filter (fun p => ¬ Odd p.2.card),
      (-1 : ZMod 4) ^ (p.1.card + p.2.card) = 0 := by
    refine signed_sum_eq_zero hA hB _ (fun p hp => ?_) (fun p hp => ?_)
    all_goals
      simp only [mem_filter, Nat.not_odd_iff_even, mem_adm] at hp ⊢
      obtain ⟨⟨hp, hx⟩, hy⟩ := hp
    · refine ⟨⟨fun z => ?_, (even_card_compl_iff hA _).mpr hx⟩, hy⟩
      rw [sum_compl_left h1, ev _ hy, zero_mul, zero_sub]
      exact neg _ (hp z)
    · refine ⟨⟨fun z => ?_, hx⟩, (even_card_compl_iff hB _).mpr hy⟩
      rw [sum_compl_right h2, ev _ hx, zero_mul, zero_sub]
      exact neg _ (hp z)
  rw [S2, S3, add_zero, sub_eq_add_neg]

end Tensor

/-! ## Three classes -/

section Three

variable {E A B C : Type*} [DecidableEq E] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

open Classical in
/-- Sets of `k` objects from `U` meeting every label of three classes. -/
noncomputable def covers3 (U : Finset E) (a : E → A) (b : E → B) (c : E → C) (k : ℕ) :
    Finset (Finset E) :=
  (U.powersetCard k).filter fun S => Meets a S ∧ Meets b S ∧ Meets c S

/-- The parity of the number of objects with a given label triple. -/
def tensor (U : Finset E) (a : E → A) (b : E → B) (c : E → C) : A → B → C → ZMod 2 :=
  fun x y z => (U.filter fun e => a e = x ∧ b e = y ∧ c e = z).card

omit [DecidableEq E] in
lemma subset_filter_and {P Q : E → Prop} [DecidablePred P] [DecidablePred Q] {S U : Finset E} :
    S ⊆ U.filter (fun e => P e ∧ Q e) ↔ S ⊆ U ∧ (∀ e ∈ S, P e) ∧ ∀ e ∈ S, Q e := by
  simp only [subset_iff, mem_filter]
  exact ⟨fun h => ⟨fun e he => (h he).1, fun e he => (h he).2.1, fun e he => (h he).2.2⟩,
    fun h e he => ⟨h.1 he, h.2.1 e he, h.2.2 e he⟩⟩

omit [DecidableEq E] [Fintype C] [DecidableEq C] in
open Classical in
lemma card_covers3_sieve (U : Finset E) (a : E → A) (b : E → B) (c : E → C) (k : ℕ) :
    ((covers3 U a b c k).card : ZMod 4)
      = ∑ p : Finset A × Finset B, (-1) ^ p.1ᶜ.card * (-1) ^ p.2ᶜ.card *
          ((((U.filter fun e => a e ∈ p.1 ∧ b e ∈ p.2).powersetCard k).filter (Meets c)).card
            : ZMod 4) := by
  set W := (U.powersetCard k).filter (Meets c) with hW
  have hsub : ∀ p : Finset A × Finset B,
      ((U.filter fun e => a e ∈ p.1 ∧ b e ∈ p.2).powersetCard k).filter (Meets c)
        = W.filter fun S => (∀ e ∈ S, a e ∈ p.1) ∧ ∀ e ∈ S, b e ∈ p.2 := by
    intro p
    ext S
    simp only [hW, mem_filter, mem_powersetCard, subset_filter_and]
    tauto
  have hl : covers3 U a b c k = W.filter fun S => Meets a S ∧ Meets b S := by
    unfold covers3
    rw [hW, filter_filter]
    exact filter_congr fun S _ => by tauto
  rw [hl]
  simp_rw [hsub, ← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have := congrArg₂ (· * ·) (sieve (R := ZMod 4) a S) (sieve (R := ZMod 4) b S)
  simp only [sum_mul_sum] at this
  rw [Fintype.sum_prod_type]
  simp only [ite_and]
  refine Eq.trans ?_ (this.symm.trans ?_)
  · split_ifs <;> simp
  · refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
    split_ifs <;> simp

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] [DecidableEq E] in
lemma count_parity [DecidableEq C] (U : Finset E) (a : E → A) (b : E → B) (c : E → C) (X : Finset A)
    (Y : Finset B) (z : C) :
    (((U.filter fun e => a e ∈ X ∧ b e ∈ Y).filter (c · = z)).card : ZMod 2)
      = ∑ x ∈ X, ∑ y ∈ Y, tensor U a b c x y z := by
  rw [filter_filter, ← sum_product' X Y fun x y => tensor U a b c x y z]
  unfold tensor
  rw [← Nat.cast_sum]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun e => (a e, b e)) (t := X ×ˢ Y)]
  · refine sum_congr rfl fun p hp => ?_
    rw [mem_product] at hp
    congr 1
    ext e
    simp only [mem_filter, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hU, -, hz⟩, h1, h2⟩
      exact ⟨hU, h1, h2, hz⟩
    · rintro ⟨hU, h1, h2, hz⟩
      exact ⟨⟨hU, ⟨h1 ▸ hp.1, h2 ▸ hp.2⟩, hz⟩, h1, h2⟩
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq] at he
    exact mem_product.mpr he.2.1

/-- The sieve identity: `t - 2 q` is the signed number of admissible pairs. -/
lemma sub_eq_signed_adm (U : Finset E) (a : E → A) (b : E → B) (c : E → C) {n : ℕ}
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) (hC : Fintype.card C = n)
    (hn : Even n) :
    ((covers3 U a b c n).card : ZMod 4) - 2 * (covers3 U a b c (n + 1)).card
      = ∑ p ∈ adm (tensor U a b c), (-1 : ZMod 4) ^ (p.1.card + p.2.card) := by
  classical
  rw [card_covers3_sieve, card_covers3_sieve, mul_sum, ← sum_sub_distrib]
  unfold adm
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [neg_one_pow_card_compl (hA ▸ hn), neg_one_pow_card_compl (hB ▸ hn), ← pow_add]
  set V := U.filter fun e => a e ∈ p.1 ∧ b e ∈ p.2 with hV
  have h0 := card_meets_exact V c
  have h1 := card_meets_succ V c
  rw [hC] at h0 h1
  rw [h0, h1]
  push_cast
  have key := pointwise univ (fun z => (V.filter (c · = z)).card)
  rw [← two_mul_succ_count univ (fun z => (V.filter (c · = z)).card)] at key
  have hiff : (∀ z ∈ univ, (((V.filter (c · = z)).card : ℕ) : ZMod 2) = 1)
      ↔ ∀ z, ∑ x ∈ p.1, ∑ y ∈ p.2, tensor U a b c x y z = 1 := by
    simp only [mem_univ, forall_const, hV, count_parity]
  simp only [hiff] at key
  rw [show ∀ s P Q : ZMod 4, s * P - 2 * (s * Q) = s * (P - 2 * Q) by intros; ring, key,
    mul_ite, mul_one, mul_zero]

omit [DecidableEq E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
open Classical in
lemma covers3_swap_right (U : Finset E) (a : E → A) (b : E → B) (c : E → C) (k : ℕ) :
    covers3 U a c b k = covers3 U a b c k := by
  unfold covers3
  exact filter_congr fun S _ => by tauto

omit [DecidableEq E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
open Classical in
lemma covers3_rotate (U : Finset E) (a : E → A) (b : E → B) (c : E → C) (k : ℕ) :
    covers3 U b c a k = covers3 U a b c k := by
  unfold covers3
  exact filter_congr fun S _ => by tauto

omit [DecidableEq E] [Fintype B] [Fintype C] in
lemma sum_tensor_left (U : Finset E) (a : E → A) (b : E → B) (c : E → C) (y : B) (z : C) :
    ∑ x, tensor U a b c x y z = ((U.filter fun e => b e = y ∧ c e = z).card : ZMod 2) := by
  unfold tensor
  rw [← Nat.cast_sum]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := a) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_filter]
  exact congrArg _ (filter_congr fun e _ => by tauto)

omit [DecidableEq E] [Fintype A] [Fintype B] [Fintype C] in
lemma tensor_swap_left (U : Finset E) (a : E → A) (b : E → B) (c : E → C) :
    tensor U b a c = fun y x z => tensor U a b c x y z := by
  funext y x z
  unfold tensor
  exact congrArg _ (congrArg _ (filter_congr fun e _ => by tauto))

omit [DecidableEq E] [Fintype A] [Fintype B] [Fintype C] in
lemma tensor_swap_right (U : Finset E) (a : E → A) (b : E → B) (c : E → C) :
    tensor U a c b = fun x z y => tensor U a b c x y z := by
  funext x z y
  unfold tensor
  exact congrArg _ (congrArg _ (filter_congr fun e _ => by tauto))

/-- The theorem for three classes: objects in `U` with labels `a`, `b`, `c`, all line
counts having parity `π`. -/
theorem three_classes (U : Finset E) (a : E → A) (b : E → B) (c : E → C) {n : ℕ}
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) (hC : Fintype.card C = n)
    (hpos : 0 < n) (hn : Even n) (π : ZMod 2)
    (hab : ∀ x y, ((U.filter fun e => a e = x ∧ b e = y).card : ZMod 2) = π)
    (hac : ∀ x z, ((U.filter fun e => a e = x ∧ c e = z).card : ZMod 2) = π)
    (hbc : ∀ y z, ((U.filter fun e => b e = y ∧ c e = z).card : ZMod 2) = π) :
    ((covers3 U a b c n).card : ZMod 4) = 2 * (covers3 U a b c (n + 1)).card := by
  have : Nonempty A := Fintype.card_pos_iff.mp (hA ▸ hpos)
  have : Nonempty B := Fintype.card_pos_iff.mp (hB ▸ hpos)
  have : Nonempty C := Fintype.card_pos_iff.mp (hC ▸ hpos)
  have eA : Even (Fintype.card A) := hA ▸ hn
  have eB : Even (Fintype.card B) := hB ▸ hn
  have eC : Even (Fintype.card C) := hC ▸ hn
  -- line sums of the six rearrangements of the tensor
  have l1 : ∀ y z, ∑ x, tensor U a b c x y z = π := fun y z => by rw [sum_tensor_left, hbc]
  have l2 : ∀ x z, ∑ y, tensor U a b c x y z = π := fun x z => by
    have := sum_tensor_left U b a c x z
    rw [tensor_swap_left U a b c] at this
    rw [this, hac]
  have l3 : ∀ x y, ∑ z, tensor U a b c x y z = π := fun x y => by
    have := sum_tensor_left U c a b x y
    rw [tensor_swap_left U a c b, tensor_swap_right U a b c] at this
    rw [this, hab]
  rw [← sub_eq_zero]
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain rfl | rfl := h01 π
  · rw [sub_eq_signed_adm U a b c hA hB hC hn]
    exact signed_adm_of_even eA eB l1 l2
  set m := tensor U a b c with hm
  set T : ZMod 4 := (covers3 U a b c n).card - 2 * (covers3 U a b c (n + 1)).card with hT
  set NA := oddCount m
  set NB := oddCount fun y x z => m x y z
  set NC := oddCount fun z x y => m x y z
  -- the three choices of the class counted pointwise
  have e1 : T = -(NA : ZMod 4) - NB := by
    rw [hT, sub_eq_signed_adm U a b c hA hB hC hn]
    exact signed_adm_of_odd eA eB eC l1 l2 l3
  have s1 : NA = oddCount fun x z y => m x y z := oddCount_swap (hB.trans hC.symm) l2 l3
  have s2 : NB = oddCount fun y z x => m x y z :=
    oddCount_swap (m := fun y x z => m x y z) (hA.trans hC.symm) l1 (fun y x => l3 x y)
  have s3 : NC = oddCount fun z y x => m x y z :=
    oddCount_swap (m := fun z x y => m x y z) (hA.trans hB.symm)
      (fun z y => l1 y z) (fun z x => l2 x z)
  have e2 : T = -(NA : ZMod 4) - NC := by
    rw [hT, ← covers3_swap_right U a b c, ← covers3_swap_right U a b c,
      sub_eq_signed_adm U a c b hA hC hB hn, tensor_swap_right U a b c, ← hm, s1]
    exact signed_adm_of_odd (m := fun x z y => m x y z) eA eC eB
      (fun z y => l1 y z) l3 l2
  have e3 : T = -(NB : ZMod 4) - NC := by
    have t : tensor U b c a = fun y z x => m x y z := by
      rw [tensor_swap_right U b a c, tensor_swap_left U a b c]
    rw [hT, ← covers3_rotate U a b c, ← covers3_rotate U a b c,
      sub_eq_signed_adm U b c a hB hC hA hn, t, s2, s3]
    exact signed_adm_of_odd (m := fun y z x => m x y z) eB eC eA
      (fun z x => l2 x z) (fun y x => l3 x y) l1
  have hNA : Even NA := even_oddCount eA l1 fun p hp h => by
    have := card_mul_eq_zero eC l3 hp
    rwa [ZMod.natCast_eq_one_iff_odd.mpr h, one_mul] at this
  obtain ⟨k, hk⟩ := hNA
  have hBC : (NB : ZMod 4) = NC := by linear_combination e1 - e2
  have hAB : (NA : ZMod 4) = NB := by linear_combination e2 - e3
  have four : (4 : ZMod 4) = 0 := by decide
  rw [e1, ← hAB, hk]
  push_cast
  linear_combination (-(k : ZMod 4)) * four

end Three

/-! ## Arrays with constant line parity -/

section General

variable {E ι : Type*} [Fintype E] [Fintype ι] {V : ι → Type*}
  [∀ i, Fintype (V i)]

open Classical in
/-- All lines have parity `π`: leave the class `i` free and fix the label `v j` in every
other class `j`; the number of objects with those labels is congruent to `π` mod 2. -/
def LineParity (lab : E → ∀ i, V i) (π : ZMod 2) : Prop :=
  ∀ (i : ι) (v : ∀ j, V j),
    ((univ.filter fun e => ∀ j, j ≠ i → lab e j = v j).card : ZMod 2) = π

open Classical in
/-- **Theorem 2**, first congruence: `t ≡ 2 q (mod 4)` for at least three classes of the
same positive even size and constant line parity. -/
theorem card_covers_modEq {n : ℕ} (hd : 3 ≤ Fintype.card ι) (hpos : 0 < n) (hn : Even n)
    (hV : ∀ i, Fintype.card (V i) = n) (lab : E → ∀ i, V i) (π : ZMod 2)
    (hpar : LineParity lab π) :
    (covers lab n).card ≡ 2 * (covers lab (n + 1)).card [MOD 4] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  obtain ⟨i1, i2, i3, h12, h13, h23⟩ := Fintype.two_lt_card_iff.mp hd
  -- the other classes
  let J := {i : ι // i ≠ i1 ∧ i ≠ i2 ∧ i ≠ i3}
  let U : (∀ j : J, Finset (V j.1)) → Finset E :=
    fun X => univ.filter fun e => ∀ j : J, lab e j.1 ∈ X j
  -- inclusion-exclusion over the other classes
  have sieveJ : ∀ k, ((covers lab k).card : ZMod 4)
      = ∑ X : ∀ j : J, Finset (V j.1), (∏ j, (-1 : ZMod 4) ^ (X j)ᶜ.card) *
          ((covers3 (U X) (lab · i1) (lab · i2) (lab · i3) k).card : ZMod 4) := by
    intro k
    set W := covers3 univ (lab · i1) (lab · i2) (lab · i3) k with hW
    have hl : covers lab k = W.filter fun S => ∀ j : J, Meets (lab · j.1) S := by
      ext S
      simp only [hW, mem_covers, covers3, mem_filter, mem_powersetCard, subset_univ, true_and,
        IsCover]
      constructor
      · rintro ⟨hk, h⟩
        exact ⟨⟨hk, h i1, h i2, h i3⟩, fun j => h j.1⟩
      · rintro ⟨⟨hk, m1, m2, m3⟩, h⟩
        refine ⟨hk, fun i => ?_⟩
        by_cases e1 : i = i1
        · exact e1 ▸ m1
        by_cases e2 : i = i2
        · exact e2 ▸ m2
        by_cases e3 : i = i3
        · exact e3 ▸ m3
        exact h ⟨i, e1, e2, e3⟩
    have hr : ∀ X : ∀ j : J, Finset (V j.1),
        covers3 (U X) (lab · i1) (lab · i2) (lab · i3) k
          = W.filter fun S => ∀ j : J, ∀ e ∈ S, lab e j.1 ∈ X j := by
      intro X
      ext S
      have : S ⊆ U X ↔ ∀ j : J, ∀ e ∈ S, lab e j.1 ∈ X j := by
        simp only [U, subset_iff, mem_filter, mem_univ, true_and]
        exact ⟨fun h j e he => h he j, fun h e he j => h j e he⟩
      simp only [hW, covers3, mem_filter, mem_powersetCard, this, subset_univ, true_and]
      tauto
    rw [hl]
    simp_rw [hr, ← sum_boole, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    have h := Fintype.prod_sum (fun (j : J) (X : Finset (V j.1)) =>
      (-1 : ZMod 4) ^ Xᶜ.card * if ∀ e ∈ S, lab e j.1 ∈ X then 1 else 0)
    have hs : ∀ j : J, (∑ X : Finset (V j.1),
        (-1 : ZMod 4) ^ Xᶜ.card * if ∀ e ∈ S, lab e j.1 ∈ X then 1 else 0)
          = if Meets (fun e => lab e j.1) S then 1 else 0 := fun j => by
      convert sieve (R := ZMod 4) (fun e => lab e j.1) S
    rw [prod_congr rfl fun j _ => hs j] at h
    simp only [prod_mul_distrib, Fintype.prod_boole] at h
    convert h
  rw [sieveJ, sieveJ, mul_sum]
  refine sum_congr rfl fun X _ => ?_
  -- the projected objects again have constant line parity
  have line : ∀ (f : ι) (i k : ι), i ≠ k → i ≠ f → k ≠ f →
      (∀ j : J, j.1 ≠ f) → (∀ j, j ≠ f → j = i ∨ j = k ∨ (j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3)) →
      (∀ j : J, j.1 ≠ i ∧ j.1 ≠ k) → ∀ (x : V i) (y : V k),
      (((U X).filter fun e => lab e i = x ∧ lab e k = y).card : ZMod 2)
        = (Fintype.piFinset X).card * π := by
    intro f i k hik hif hkf hJf hcases hJ x y
    have hne : ∀ j, Nonempty (V j) := fun j => Fintype.card_pos_iff.mp (by rw [hV]; exact hpos)
    rw [card_eq_sum_card_fiberwise (f := fun e (j : J) => lab e j.1) (t := Fintype.piFinset X)]
    · push_cast
      rw [sum_congr rfl (g := fun _ => π), sum_const, nsmul_eq_mul]
      intro w hw
      rw [Fintype.mem_piFinset] at hw
      let v : ∀ j, V j := fun j =>
        if h : j = i then h ▸ x else if h' : j = k then h' ▸ y
        else if h'' : j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3 then w ⟨j, h''⟩ else Classical.choice (hne j)
      have vi : v i = x := by simp [v]
      have vk : v k = y := by simp [v, hik.symm]
      have vJ : ∀ j : J, v j.1 = w j := by
        intro j
        simp only [v, dite_eq_right (hJ j).1, dite_eq_right (hJ j).2, dite_eq_left j.2]
        rfl
      rw [← hpar f v]
      refine congrArg _ (congrArg _ ?_)
      ext e
      simp only [U, mem_filter, mem_univ, true_and, funext_iff]
      constructor
      · rintro ⟨⟨-, hx, hy⟩, hw'⟩ j hj
        rcases hcases j hj with rfl | rfl | h
        · rw [vi, hx]
        · rw [vk, hy]
        · rw [vJ ⟨j, h⟩]; exact hw' ⟨j, h⟩
      · intro h
        have hw' : ∀ j : J, lab e j.1 = w j := fun j => (h j.1 (hJf j)).trans (vJ j)
        exact ⟨⟨fun j => hw' j ▸ hw j, (h i hif).trans vi, (h k hkf).trans vk⟩, hw'⟩
    · intro e he
      simp only [U, mem_coe, mem_filter, mem_univ, true_and] at he
      exact Fintype.mem_piFinset.mpr he.1
  have trip : ∀ j, j = i1 ∨ j = i2 ∨ j = i3 ∨ (j ≠ i1 ∧ j ≠ i2 ∧ j ≠ i3) := by
    intro j; tauto
  have core := three_classes (U X) (lab · i1) (lab · i2) (lab · i3) (hV i1) (hV i2) (hV i3)
    hpos hn ((Fintype.piFinset X).card * π)
    (line i3 i1 i2 h12 h13 h23 (fun j => j.2.2.2)
      (fun j hj => by have := trip j; tauto) (fun j => ⟨j.2.1, j.2.2.1⟩))
    (line i2 i1 i3 h13 h12 h23.symm (fun j => j.2.2.1)
      (fun j hj => by have := trip j; tauto) (fun j => ⟨j.2.1, j.2.2.2⟩))
    (line i1 i2 i3 h23 h12.symm h13.symm (fun j => j.2.1)
      (fun j hj => by have := trip j; tauto) (fun j => ⟨j.2.2.1, j.2.2.2⟩))
  rw [core]
  ring

/-! ### Minimality -/

omit [Fintype E] [Fintype ι] in
/-- A cover has at least as many objects as each class has labels. -/
lemma le_card_of_isCover {n : ℕ} [Nonempty ι] (hV : ∀ i, Fintype.card (V i) = n)
    {lab : E → ∀ i, V i} {S : Finset E} (h : IsCover lab S) : n ≤ S.card := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : (univ : Finset (V i)) ⊆ S.image (lab · i) := fun v _ => mem_image.mpr (h i v)
  have := (card_le_card this).trans card_image_le
  rwa [card_univ, hV] at this

omit [Fintype E] [Fintype ι] [∀ i, Fintype (V i)] in
lemma IsCover.mono {lab : E → ∀ i, V i} {S T : Finset E} (h : IsCover lab S) (hST : S ⊆ T) :
    IsCover lab T := fun i v => by
  obtain ⟨e, he, hev⟩ := h i v
  exact ⟨e, hST he, hev⟩

omit [Fintype E] [Fintype ι] in
/-- A cover of size `n + 1` contains at most one cover of size `n`, if distinct objects
have distinct label tuples. -/
lemma subcover_unique [DecidableEq E] {n : ℕ} [Nonempty ι] (hV : ∀ i, Fintype.card (V i) = n)
    {lab : E → ∀ i, V i} (hinj : Function.Injective lab) {S : Finset E} (hS : S.card = n + 1)
    {f g : E} (hf : f ∈ S) (hg : g ∈ S) (cf : IsCover lab (S.erase f))
    (cg : IsCover lab (S.erase g)) : f = g := by
  classical
  by_contra hfg
  apply hfg
  apply hinj
  funext i
  -- on a cover with exactly `n` objects the labels are distinct
  have inj : ∀ x ∈ S, IsCover lab (S.erase x) → Set.InjOn (lab · i) (S.erase x) := by
    intro x hx hc
    apply card_image_iff.mp
    have : (S.erase x).image (lab · i) = univ :=
      eq_univ_of_forall fun v => mem_image.mpr (hc i v)
    rw [this, card_univ, hV, card_erase_of_mem hx, hS, Nat.add_sub_cancel]
  -- the label of `f` in class `i` is used again in `S.erase f`
  obtain ⟨f', hf', hff⟩ := cf i (lab f i)
  obtain ⟨g', hg', hgg⟩ := cg i (lab g i)
  rw [mem_erase] at hf' hg'
  by_cases h1 : f' = g
  · rw [h1] at hff; exact hff.symm
  by_cases h2 : g' = f
  · rw [h2] at hgg; exact hgg
  -- otherwise `f'` repeats the label of `f` inside `S.erase g`, and symmetrically
  exact absurd (inj g hg cg (mem_erase.mpr ⟨h1, hf'.2⟩) (mem_erase.mpr ⟨hfg, hf⟩) hff)
    hf'.1

omit [Fintype ι] in
/-- The nonminimal covers of size `n + 1` are counted by a cover of size `n` together with
one further object: `q = qmin + (m - n) t`. -/
lemma card_covers_eq {n : ℕ} [Nonempty ι] (hV : ∀ i, Fintype.card (V i) = n)
    {lab : E → ∀ i, V i} (hinj : Function.Injective lab) :
    (covers lab (n + 1)).card
      = (minimalCovers lab (n + 1)).card + (Fintype.card E - n) * (covers lab n).card := by
  classical
  have hmin : minimalCovers lab (n + 1) = (covers lab (n + 1)).filter (IsMinimalCover lab) := by
    ext S
    simp only [mem_minimalCovers, mem_filter, mem_covers]
    exact ⟨fun ⟨h, h'⟩ => ⟨⟨h, h'.1⟩, h'⟩, fun ⟨⟨h, _⟩, h'⟩ => ⟨h, h'⟩⟩
  have key : ((covers lab n).sigma fun T => Tᶜ).card
      = ((covers lab (n + 1)).filter fun S => ¬ IsMinimalCover lab S).card := by
    refine card_bij (fun x _ => insert x.2 x.1) ?_ ?_ ?_
    · rintro ⟨T, e⟩ h
      simp only [mem_sigma, mem_covers, mem_compl] at h
      obtain ⟨⟨hk, hc⟩, he⟩ := h
      simp only [mem_filter, mem_covers]
      refine ⟨⟨by rw [card_insert_of_notMem he, hk], hc.mono (subset_insert _ _)⟩, fun hm => ?_⟩
      exact hm.2 T (ssubset_insert he) hc
    · rintro ⟨T, e⟩ h ⟨T', e'⟩ h' heq
      simp only [mem_sigma, mem_covers, mem_compl] at h h' heq
      have hS : (insert e T).card = n + 1 := by rw [card_insert_of_notMem h.2, h.1.1]
      have : e = e' := by
        refine subcover_unique hV hinj hS (mem_insert_self _ _)
          (heq ▸ mem_insert_self _ _) ?_ ?_
        · rw [erase_insert h.2]; exact h.1.2
        · rw [heq, erase_insert h'.2]; exact h'.1.2
      subst this
      have : T = T' := by
        have := congrArg (fun s => s.erase e) heq
        simpa only [erase_insert h.2, erase_insert h'.2] using this
      subst this
      rfl
    · intro S hS
      simp only [mem_filter, mem_covers] at hS
      obtain ⟨⟨hk, hc⟩, hm⟩ := hS
      have : ∃ T ⊂ S, IsCover lab T := by
        by_contra h
        exact hm ⟨hc, fun T hT hcT => h ⟨T, hT, hcT⟩⟩
      obtain ⟨T, hT, hcT⟩ := this
      have h1 := le_card_of_isCover hV hcT
      have h2 := card_lt_card hT
      have hTn : T.card = n := by omega
      obtain ⟨e, he, rfl⟩ : ∃ e ∉ T, S = insert e T := by
        obtain ⟨e, he⟩ := card_eq_one.mp
          (show (S \ T).card = 1 by rw [card_sdiff_of_subset hT.subset]; omega)
        have heS : e ∈ S \ T := he ▸ mem_singleton_self e
        refine ⟨e, (mem_sdiff.mp heS).2, ?_⟩
        rw [insert_eq, ← he, sdiff_union_of_subset hT.subset]
      refine ⟨⟨T, e⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_covers, mem_compl]
      exact ⟨⟨hTn, hcT⟩, he⟩
  have hcard : ((covers lab n).sigma fun T => Tᶜ).card
      = (Fintype.card E - n) * (covers lab n).card := by
    rw [card_sigma, sum_congr rfl (g := fun _ => Fintype.card E - n), sum_const, smul_eq_mul,
      mul_comm]
    intro T hT
    rw [card_compl, (mem_covers.mp hT).1]
  rw [hmin, ← hcard, key, card_filter_add_card_filter_not]

/-- **Theorem 2**: `t ≡ 2 q (mod 4)`, and if distinct objects have distinct label tuples,
also `2 q ≡ 2 qmin (mod 4)`. -/
theorem card_covers_congruence {n : ℕ} (hd : 3 ≤ Fintype.card ι) (hpos : 0 < n) (hn : Even n)
    (hV : ∀ i, Fintype.card (V i) = n) (lab : E → ∀ i, V i) (π : ZMod 2)
    (hpar : LineParity lab π) (hinj : Function.Injective lab) :
    (covers lab n).card ≡ 2 * (covers lab (n + 1)).card [MOD 4] ∧
      2 * (covers lab (n + 1)).card ≡ 2 * (minimalCovers lab (n + 1)).card [MOD 4] := by
  have h1 := card_covers_modEq hd hpos hn hV lab π hpar
  refine ⟨h1, ?_⟩
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have h2 : 2 ∣ (covers lab n).card := by
    have := h1.of_dvd (show 2 ∣ 4 by norm_num)
    exact Nat.modEq_zero_iff_dvd.mp (this.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  rw [card_covers_eq hV hinj, mul_add]
  have h3 : 4 ∣ 2 * ((Fintype.card E - n) * (covers lab n).card) :=
    mul_dvd_mul (dvd_refl 2) (h2.mul_left _)
  simpa using (Nat.ModEq.refl (2 * (minimalCovers lab (n + 1)).card)).add
    (Nat.modEq_zero_iff_dvd.mpr h3)

end General

/-! ## Latin squares -/

section Latin

variable {α : Type*}

/-- A Latin square on the symbol set `α`: rows and columns are indexed by `α`, and no
symbol is repeated in a row or in a column. -/
structure IsLatinSquare (L : α → α → α) : Prop where
  row : ∀ r, Function.Injective (L r)
  col : ∀ c, Function.Injective fun r => L r c

/-- The addition table of the integers modulo `n` is a Latin square, so the hypotheses on
Latin squares below are satisfiable in every positive order. -/
lemma isLatinSquare_add (n : ℕ) : IsLatinSquare (fun r c : ZMod n => r + c) :=
  ⟨fun r => add_right_injective r, fun c => add_left_injective c⟩

/-- The labels of the entry in cell `p`: its row, column and symbol. -/
def entry (L : α → α → α) (p : α × α) : Fin 3 → α := ![p.1, p.2, L p.1 p.2]

lemma entry_injective (L : α → α → α) : Function.Injective (entry L) := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- A cover of a Latin square is a set of cells meeting every row, column and symbol. -/
lemma isCover_entry_iff (L : α → α → α) (S : Finset (α × α)) :
    IsCover (entry L) S ↔ (∀ r, ∃ p ∈ S, p.1 = r) ∧ (∀ c, ∃ p ∈ S, p.2 = c) ∧
      ∀ z, ∃ p ∈ S, L p.1 p.2 = z := by
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    exacts [h0, h1, h2]

variable [Fintype α] [DecidableEq α]

lemma lineParity_entry {L : α → α → α} (hL : IsLatinSquare L) : LineParity (entry L) 1 := by
  intro i v
  have bij : ∀ f : α → α, Function.Injective f → Function.Bijective f := fun _ h =>
    Finite.injective_iff_bijective.mp h
  have : ∃! p : α × α, ∀ j, j ≠ i → entry L p j = v j := by
    fin_cases i
    · obtain ⟨r, hr⟩ := (bij _ (hL.col (v 1))).surjective (v 2)
      refine ⟨(r, v 1), fun j hj => ?_, fun p hp => ?_⟩
      · fin_cases j <;> simp_all [entry]
      · have h1 : p.2 = v 1 := hp 1 (by decide)
        have h2 : L p.1 p.2 = v 2 := hp 2 (by decide)
        rw [h1] at h2
        exact Prod.ext (hL.col (v 1) (h2.trans hr.symm)) h1
    · obtain ⟨c, hc⟩ := (bij _ (hL.row (v 0))).surjective (v 2)
      refine ⟨(v 0, c), fun j hj => ?_, fun p hp => ?_⟩
      · fin_cases j <;> simp_all [entry]
      · have h1 : p.1 = v 0 := hp 0 (by decide)
        have h2 : L p.1 p.2 = v 2 := hp 2 (by decide)
        rw [h1] at h2
        exact Prod.ext h1 (hL.row (v 0) (h2.trans hc.symm))
    · refine ⟨(v 0, v 1), fun j hj => ?_, fun p hp => ?_⟩
      · fin_cases j <;> simp_all [entry]
      · exact Prod.ext (hp 0 (by decide)) (hp 1 (by decide))
  obtain ⟨p, hp, huniq⟩ := this
  refine (congrArg (fun s : Finset _ => (s.card : ZMod 2)) (?_ : _ = {p})).trans (by simp)
  · ext q
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨huniq q, fun h => h ▸ hp⟩

open Classical in
/-- The number of covers with `n` cells is the number of transversals, a transversal being
given by the permutation `σ` sending each row to its chosen column, with all chosen symbols
distinct. -/
theorem card_covers_eq_card_transversals (L : α → α → α) :
    (covers (entry L) (Fintype.card α)).card
      = (univ.filter fun σ : Equiv.Perm α => Function.Injective fun r => L r (σ r)).card := by
  symm
  refine card_bij (fun σ _ => univ.image fun r => (r, σ r)) ?_ ?_ ?_
  · intro σ hσ
    have hσ' := Finite.injective_iff_surjective.mp (mem_filter.mp hσ).2
    rw [mem_covers, isCover_entry_iff]
    refine ⟨?_, fun r => ⟨(r, σ r), mem_image_of_mem _ (mem_univ _), rfl⟩, fun c => ?_,
      fun z => ?_⟩
    · rw [card_image_of_injective _ fun x y h => congrArg Prod.fst h, card_univ]
    · exact ⟨(σ.symm c, c), mem_image.mpr ⟨σ.symm c, mem_univ _, by simp⟩, rfl⟩
    · obtain ⟨r, hr⟩ := hσ' z
      exact ⟨(r, σ r), mem_image_of_mem _ (mem_univ _), hr⟩
  · intro σ _ τ _ h
    ext r
    have : (r, σ r) ∈ univ.image fun r => (r, τ r) := h ▸ mem_image_of_mem _ (mem_univ _)
    obtain ⟨r', -, hr'⟩ := mem_image.mp this
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp hr'
    exact h2.symm
  · intro S hS
    rw [mem_covers, isCover_entry_iff] at hS
    obtain ⟨hk, hr, hc, hz⟩ := hS
    have img : ∀ f : α × α → α, (∀ v, ∃ p ∈ S, f p = v) → Set.InjOn f S := by
      intro f hf
      apply card_image_iff.mp
      have : S.image f = univ := eq_univ_of_forall fun v => mem_image.mpr (hf v)
      rw [this, card_univ, hk]
    have i1 := img _ hr
    have i2 := img _ hc
    have i3 := img _ hz
    choose p hpS hp using hr
    let s : α → α := fun r => (p r).2
    have hpr : ∀ r, p r = (r, s r) := fun r => Prod.ext (hp r) rfl
    have hsS : ∀ r, (r, s r) ∈ S := fun r => hpr r ▸ hpS r
    have sinj : Function.Injective s := fun x y h =>
      congrArg Prod.fst (i2 (hsS x) (hsS y) h)
    let σ : Equiv.Perm α := Equiv.ofBijective s (Finite.injective_iff_bijective.mp sinj)
    have hσ : Function.Injective fun r => L r (σ r) := fun x y h =>
      congrArg Prod.fst (i3 (hsS x) (hsS y) h)
    refine ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩, ?_⟩
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun r _ => hsS r) ?_
    rw [hk, card_image_of_injective _ fun x y h => congrArg Prod.fst h, card_univ]

omit [DecidableEq α] in
/-- `q = qmin + n (n - 1) t`. -/
theorem latinSquare_card_covers_eq [Nonempty α] (L : α → α → α) :
    let n := Fintype.card α
    (covers (entry L) (n + 1)).card
      = (minimalCovers (entry L) (n + 1)).card + n * (n - 1) * (covers (entry L) n).card := by
  intro n
  rw [card_covers_eq (n := n) (fun _ => rfl) (entry_injective L), Fintype.card_prod,
    Nat.mul_sub_one]

/-- **Theorem 1** (Conjecture 1 of Best, Marbach, Stones and Wanless). For a Latin square
of positive even order `n`, with `t` transversals (covers with `n` entries), `q` covers
with `n + 1` entries and `qmin` minimal covers with `n + 1` entries,
`t ≡ 2 q ≡ 2 qmin (mod 4)`. -/
theorem latinSquare_covers_congruence {L : α → α → α} (hL : IsLatinSquare L)
    (hpos : 0 < Fintype.card α) (heven : Even (Fintype.card α)) :
    let n := Fintype.card α
    let t := (covers (entry L) n).card
    let q := (covers (entry L) (n + 1)).card
    let qmin := (minimalCovers (entry L) (n + 1)).card
    t ≡ 2 * q [MOD 4] ∧ 2 * q ≡ 2 * qmin [MOD 4] :=
  card_covers_congruence (by simp) hpos heven (fun _ => rfl) (entry L) 1
    (lineParity_entry hL) (entry_injective L)

/-- If the number of covers with `n + 1` entries is odd, there is a transversal; in fact the
number of transversals is `2` modulo `4`. -/
theorem latinSquare_transversals_of_odd {L : α → α → α} (hL : IsLatinSquare L)
    (hpos : 0 < Fintype.card α) (heven : Even (Fintype.card α))
    (hq : Odd (covers (entry L) (Fintype.card α + 1)).card) :
    (covers (entry L) (Fintype.card α)).card % 4 = 2 := by
  have h := (latinSquare_covers_congruence hL hpos heven).1
  obtain ⟨k, hk⟩ := hq
  unfold Nat.ModEq at h
  omega

/-- A Latin square of even order without transversals has an even number of covers, and of
minimal covers, with `n + 1` entries. -/
theorem latinSquare_even_of_no_transversal {L : α → α → α} (hL : IsLatinSquare L)
    (hpos : 0 < Fintype.card α) (heven : Even (Fintype.card α))
    (ht : covers (entry L) (Fintype.card α) = ∅) :
    Even (covers (entry L) (Fintype.card α + 1)).card ∧
      Even (minimalCovers (entry L) (Fintype.card α + 1)).card := by
  have h := latinSquare_covers_congruence hL hpos heven
  simp only [ht, card_empty] at h
  obtain ⟨h1, h2⟩ := h
  unfold Nat.ModEq at h1 h2
  rw [Nat.even_iff, Nat.even_iff]
  omega

end Latin

/-! ## Latin hypercubes -/

section Hypercube

variable {α κ : Type*} [DecidableEq κ]

/-- A Latin hypercube with input coordinates `κ`: changing one input changes the output. -/
def IsLatinHypercube (L : (κ → α) → α) : Prop :=
  ∀ x i, Function.Injective fun v => L (Function.update x i v)

/-- The labels of a point of the graph of `L`: the output (class `none`) and the inputs. -/
def graphLabel (L : (κ → α) → α) (x : κ → α) : Option κ → α
  | none => L x
  | some i => x i

omit [DecidableEq κ] in
lemma graphLabel_injective (L : (κ → α) → α) : Function.Injective (graphLabel L) :=
  fun _ _ h => funext fun i => congrFun h (some i)

variable [Fintype α] [Fintype κ]

lemma lineParity_graph [DecidableEq α] {L : (κ → α) → α} (hL : IsLatinHypercube L)
    [Nonempty α] : LineParity (graphLabel L) 1 := by
  intro i v
  have : ∃! x : κ → α, ∀ j, j ≠ i → graphLabel L x j = v j := by
    cases i with
    | none =>
      refine ⟨fun k => v (some k), fun j hj => ?_, fun x hx => ?_⟩
      · cases j with
        | none => exact absurd rfl hj
        | some k => rfl
      · exact funext fun k => hx (some k) (by simp)
    | some i =>
      let y : κ → α := fun k => v (some k)
      obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp (hL y i)) (v none)
      refine ⟨Function.update y i a, fun j hj => ?_, fun x hx => ?_⟩
      · cases j with
        | none => exact ha
        | some k =>
          have : k ≠ i := fun h => hj (h ▸ rfl)
          simp [graphLabel, Function.update_of_ne this, y]
      · have hxy : x = Function.update y i (x i) := by
          funext k
          rcases eq_or_ne k i with rfl | hk
          · simp
          · rw [Function.update_of_ne hk]
            exact hx (some k) (by simpa using hk)
        have h0 : L x = v none := hx none (by simp)
        rw [hxy] at h0 ⊢
        rw [hL y i (h0.trans ha.symm)]
  obtain ⟨p, hp, huniq⟩ := this
  refine (congrArg (fun s : Finset _ => (s.card : ZMod 2)) (?_ : _ = {p})).trans (by simp)
  · ext q
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨huniq q, fun h => h ▸ hp⟩

/-- The congruences for the graph of a Latin hypercube of positive even order and input
dimension at least two. -/
theorem latinHypercube_covers_congruence [DecidableEq α] {L : (κ → α) → α}
    (hL : IsLatinHypercube L) (hd : 2 ≤ Fintype.card κ) (hpos : 0 < Fintype.card α)
    (heven : Even (Fintype.card α)) :
    let n := Fintype.card α
    let t := (covers (graphLabel L) n).card
    let q := (covers (graphLabel L) (n + 1)).card
    let qmin := (minimalCovers (graphLabel L) (n + 1)).card
    t ≡ 2 * q [MOD 4] ∧ 2 * q ≡ 2 * qmin [MOD 4] := by
  have : Nonempty α := Fintype.card_pos_iff.mp hpos
  exact card_covers_congruence (V := fun _ : Option κ => α) (by rw [Fintype.card_option]; omega)
    hpos heven (fun _ => rfl) (graphLabel L) 1 (lineParity_graph hL) (graphLabel_injective L)

end Hypercube

/-! ### Further statements from the source paper -/

section Further

/-- The source's definition of minimality (removing any one object destroys the cover)
agrees with `IsMinimalCover` (no proper subset is a cover). -/
theorem isMinimalCover_iff_erase {E ι : Type*} {V : ι → Type*} [DecidableEq E]
    (lab : E → ∀ i, V i) (S : Finset E) :
    IsMinimalCover lab S ↔ IsCover lab S ∧ ∀ e ∈ S, ¬ IsCover lab (S.erase e) := by
  refine and_congr_right fun _ => ⟨fun h e he => h _ (erase_ssubset he), fun h T hT hc => ?_⟩
  obtain ⟨e, he, heT⟩ := exists_of_ssubset hT
  exact h e he (hc.mono fun x hx =>
    mem_erase.mpr ⟨fun hxe => heT (hxe ▸ hx), hT.subset hx⟩)

/-- `2 q ≡ 2 qmin (mod 4)` for every order, without the Latin condition (the source's
remark following Conjecture 1). -/
theorem two_mul_card_covers_modEq_minimal {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (L : α → α → α) :
    2 * (covers (entry L) (Fintype.card α + 1)).card
      ≡ 2 * (minimalCovers (entry L) (Fintype.card α + 1)).card [MOD 4] := by
  rw [latinSquare_card_covers_eq L, mul_add]
  have h : 4 ∣ 2 * (Fintype.card α * (Fintype.card α - 1)
      * (covers (entry L) (Fintype.card α)).card) :=
    mul_dvd_mul (dvd_refl 2) ((Nat.even_mul_pred_self _).two_dvd.mul_right _)
  simpa using (Nat.ModEq.refl (2 * (minimalCovers (entry L) (Fintype.card α + 1)).card)).add
    (Nat.modEq_zero_iff_dvd.mpr h)

/-- An odd number of minimal covers with `n + 1` entries also forces `t ≡ 2 (mod 4)`. -/
theorem latinSquare_transversals_of_odd_minimal {α : Type*} [Fintype α] [DecidableEq α]
    {L : α → α → α} (hL : IsLatinSquare L)
    (hpos : 0 < Fintype.card α) (heven : Even (Fintype.card α))
    (hq : Odd (minimalCovers (entry L) (Fintype.card α + 1)).card) :
    (covers (entry L) (Fintype.card α)).card % 4 = 2 := by
  obtain ⟨h1, h2⟩ := latinSquare_covers_congruence hL hpos heven
  obtain ⟨k, hk⟩ := hq
  unfold Nat.ModEq at h1 h2
  omega

/-- The addition table in any number of variables is a Latin hypercube, so the hypotheses of
`latinHypercube_covers_congruence` are satisfiable in every order and dimension. -/
theorem isLatinHypercube_sum (n : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    IsLatinHypercube (fun x : κ → ZMod n => ∑ i, x i) := by
  intro x i a b h
  simp only [sum_update_of_mem (mem_univ i)] at h
  exact add_right_cancel h

end Further

end BestMarbachStonesWanless
