import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Counting tools for the coloring in Erdős problem 187

`Bd S e` says that the set `S` is contained in a finite set with at most `2 ^ e` elements.
-/

namespace Erdos187Cohen

open Finset

/-- `S` is covered by a finite set of size at most `2 ^ e`. -/
def Bd {α : Type*} (S : Set α) (e : ℕ) : Prop :=
  ∃ F : Finset α, (∀ x ∈ S, x ∈ F) ∧ F.card ≤ 2 ^ e

namespace Bd

variable {α β γ : Type*}

theorem mono {S T : Set α} {e f : ℕ} (h : Bd T f) (hST : S ⊆ T) (hef : f ≤ e) : Bd S e := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, fun x hx => h1 x (hST hx), h2.trans (Nat.pow_le_pow_right (by norm_num) hef)⟩

/-- Dependent coding: `x` is determined by a code and a second piece of data. -/
theorem bind {S : Set α} {C : Set β} {G : β → Set α} {e f : ℕ} (hC : Bd C e)
    (hG : ∀ c ∈ C, Bd (G c) f) (h : ∀ x ∈ S, ∃ c ∈ C, x ∈ G c) : Bd S (e + f) := by
  classical
  obtain ⟨F, h1, h2⟩ := hC
  choose! H hH1 hH2 using hG
  refine ⟨(F.filter (· ∈ C)).biUnion H, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := h x hx
    rw [mem_biUnion]
    exact ⟨c, by simp [h1 c hc, hc], hH1 c hc x hxc⟩
  · calc _ ≤ ∑ c ∈ F.filter (· ∈ C), (H c).card := card_biUnion_le
      _ ≤ ∑ c ∈ F.filter (· ∈ C), 2 ^ f := by
          apply sum_le_sum
          intro c hc
          exact hH2 c (by simpa using (mem_filter.1 hc).2)
      _ = (F.filter (· ∈ C)).card * 2 ^ f := by simp
      _ ≤ 2 ^ e * 2 ^ f := by gcongr; exact (card_filter_le _ _).trans h2
      _ = _ := by rw [pow_add]

theorem code {S : Set α} {C : Set β} {e : ℕ} (hC : Bd C e) (g : β → α)
    (h : ∀ x ∈ S, ∃ c ∈ C, x = g c) : Bd S e := by
  classical
  obtain ⟨F, h1, h2⟩ := hC
  refine ⟨F.image g, ?_, card_image_le.trans h2⟩
  intro x hx
  obtain ⟨c, hc, rfl⟩ := h x hx
  exact mem_image_of_mem _ (h1 c hc)

theorem injOn {S : Set α} {C : Set β} {e : ℕ} (hC : Bd C e) (g : α → β)
    (hg : ∀ x ∈ S, g x ∈ C) (hi : Set.InjOn g S) : Bd S e := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨∅, by simp, by simp⟩
  have : Nonempty α := ⟨x0⟩
  refine hC.code (Function.invFunOn g S) ?_
  intro x hx
  exact ⟨g x, hg x hx, (hi.leftInvOn_invFunOn hx).symm⟩

theorem prod {S : Set α} {T : Set β} {e f : ℕ} (hS : Bd S e) (hT : Bd T f) :
    Bd {p : α × β | p.1 ∈ S ∧ p.2 ∈ T} (e + f) := by
  obtain ⟨F, h1, h2⟩ := hS
  obtain ⟨G, h3, h4⟩ := hT
  refine ⟨F ×ˢ G, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact mem_product.2 ⟨h1 x hx, h3 y hy⟩
  · rw [card_product, pow_add]; gcongr

theorem of_finset (F : Finset α) {e : ℕ} (h : F.card ≤ 2 ^ e) : Bd {x | x ∈ F} e :=
  ⟨F, fun _ hx => hx, h⟩

theorem single (a : α) : Bd {x | x = a} 0 := ⟨{a}, by simp, by simp⟩

theorem univ_of_card [Fintype α] {e : ℕ} (h : Fintype.card α ≤ 2 ^ e) (S : Set α) : Bd S e :=
  ⟨Finset.univ, by simp, by simpa using h⟩

theorem nat_lt {n e : ℕ} (h : n ≤ 2 ^ e) : Bd {t : ℕ | t < n} e :=
  ⟨Finset.range n, by simp, by simpa using h⟩

/-- A family indexed by a finite set, constant elsewhere. -/
theorem pi {ι : Type*} [DecidableEq ι] (I : Finset ι) (S : ι → Set α) (e : ι → ℕ) (d : ι → α)
    (h : ∀ i ∈ I, Bd (S i) (e i)) :
    Bd {w : ι → α | (∀ i ∈ I, w i ∈ S i) ∧ ∀ i ∉ I, w i = d i} (∑ i ∈ I, e i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine (single d).mono ?_ le_rfl
    intro w hw
    exact funext fun i => hw.2 i (by simp)
  | insert a I ha ih =>
    rw [sum_insert ha]
    refine ((h a (mem_insert_self _ _)).prod
      (ih fun i hi => h i (mem_insert_of_mem hi))).code
        (fun p => Function.update p.2 a p.1) ?_
    intro w hw
    refine ⟨(w a, Function.update w a (d a)), ⟨hw.1 a (mem_insert_self _ _), ?_, ?_⟩, ?_⟩
    · intro i hi
      have : i ≠ a := by rintro rfl; exact ha hi
      simpa [this] using hw.1 i (mem_insert_of_mem hi)
    · intro i hi
      by_cases hia : i = a
      · subst hia; simp
      · simpa [hia] using hw.2 i (by simp [hia, hi])
    · simp

end Bd

/-! ### Sign patterns of linear functions -/

theorem sum_choose_le (n b : ℕ) : ∑ i ∈ Finset.Iic b, n.choose i ≤ (n + 1) ^ b := by
  have : Finset.Iic b = Finset.range (b + 1) := by ext; simp
  rw [this]
  clear this
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using ih
    have h1 : n.choose (b + 1) ≤ n * (n + 1) ^ b := by
      calc _ ≤ n ^ (b + 1) := Nat.choose_le_pow _ _
        _ = n * n ^ b := by ring
        _ ≤ _ := by gcongr; omega
    calc _ ≤ (n + 1) ^ b + n * (n + 1) ^ b := by gcongr
      _ = _ := by ring

theorem not_shatters {X : Type*} [DecidableEq X] {b : ℕ} (g : X → Fin b → ℝ)
    (𝒜 : Finset (Finset X))
    (h𝒜 : ∀ S ∈ 𝒜, ∃ p : Fin b → ℝ, ∀ x, x ∈ S ↔ 0 ≤ ∑ i, p i * g x i)
    {s : Finset X} (hs : 𝒜.Shatters s) : s.card ≤ b := by
  by_contra hcon
  push Not at hcon
  have hnl : ¬ LinearIndependent ℝ (fun x : s => g x) := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hnl
  obtain ⟨c, hc0, x0, hx0⟩ := hnl
  wlog hneg : c x0 < 0 generalizing c
  · apply this (fun x => - c x)
    · simp only [neg_smul, sum_neg_distrib, hc0, neg_zero]
    · simpa using hx0
    · have : 0 < c x0 := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hx0)
      linarith
  obtain ⟨S, hS, hSs⟩ := hs (t := s.attach.filter (fun x => 0 ≤ c x) |>.image Subtype.val)
    (by intro x hx; simp at hx; exact hx.1)
  obtain ⟨p, hp⟩ := h𝒜 S hS
  have hmem : ∀ x : s, (0 ≤ ∑ i, p i * g x i) ↔ 0 ≤ c x := by
    intro x
    rw [← hp x]
    have : (x : X) ∈ s ∩ S ↔ (x : X) ∈ (s.attach.filter (fun x => 0 ≤ c x) |>.image Subtype.val) := by
      rw [hSs]
    simpa using this
  have hzero : ∑ x : s, c x * ∑ i, p i * g x i = 0 := by
    have h2 : ∀ i, ∑ x : s, c x * g x i = 0 := by
      intro i
      have := congrFun hc0 i
      simpa using this
    calc _ = ∑ i, p i * ∑ x : s, c x * g x i := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
      _ = 0 := by simp only [h2, mul_zero, sum_const_zero]
  have hnn : ∀ x : s, 0 ≤ c x * ∑ i, p i * g x i := by
    intro x
    by_cases h : 0 ≤ c x
    · exact mul_nonneg h ((hmem x).2 h)
    · have h' : ¬ 0 ≤ ∑ i, p i * g x i := fun h' => h ((hmem x).1 h')
      push Not at h h'
      exact (mul_pos_of_neg_of_neg h h').le
  have hpos : 0 < c x0 * ∑ i, p i * g x0 i := by
    have h' : ¬ 0 ≤ ∑ i, p i * g x0 i := fun h' => absurd ((hmem x0).1 h') (not_le.2 hneg)
    push Not at h'
    exact mul_pos_of_neg_of_neg hneg h'
  have := (sum_pos' (fun x _ => hnn x) ⟨x0, mem_univ _, hpos⟩)
  rw [hzero] at this
  exact lt_irrefl _ this

theorem signs_card {X : Type*} [Fintype X] [DecidableEq X] {b : ℕ} (g : X → Fin b → ℝ)
    (𝒜 : Finset (Finset X))
    (h𝒜 : ∀ S ∈ 𝒜, ∃ p : Fin b → ℝ, ∀ x, x ∈ S ↔ 0 ≤ ∑ i, p i * g x i) :
    𝒜.card ≤ (Fintype.card X + 1) ^ b := by
  have hv : 𝒜.vcDim ≤ b := by
    unfold Finset.vcDim
    apply Finset.sup_le
    intro s hs
    exact not_shatters g 𝒜 h𝒜 (mem_shatterer.1 hs)
  calc _ ≤ 𝒜.shatterer.card := card_le_card_shatterer _
    _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card X).choose k := card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic b, (Fintype.card X).choose k :=
        sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 hv)
    _ ≤ _ := sum_choose_le _ _

theorem signs_bd {X : Type*} [Fintype X] [DecidableEq X] {b e : ℕ} (g : X → Fin b → ℝ)
    (h : Fintype.card X + 1 ≤ 2 ^ e) :
    Bd {S : Finset X | ∃ p : Fin b → ℝ, ∀ x, x ∈ S ↔ 0 ≤ ∑ i, p i * g x i} (e * b) := by
  classical
  refine ⟨Finset.univ.filter fun S => ∃ p : Fin b → ℝ, ∀ x, x ∈ S ↔ 0 ≤ ∑ i, p i * g x i,
    fun S hS => by simpa using hS, ?_⟩
  calc _ ≤ (Fintype.card X + 1) ^ b := signs_card g _ (by intro S hS; simpa using hS)
    _ ≤ (2 ^ e) ^ b := by gcongr
    _ = _ := by rw [pow_mul]

/-- Words of floors of an affine family with bounded varying part. -/
theorem floor_words {T : Type*} [Fintype T] {b Z e : ℕ} (κ : T → ℝ) (g : T → Fin b → ℝ)
    (h : Fintype.card T * (2 * Z + 3) + 1 ≤ 2 ^ e) :
    Bd {w : T → ℤ | ∃ p : Fin b → ℝ, (∀ t, |∑ i, p i * g t i| ≤ Z) ∧
      ∀ t, w t = ⌊κ t + ∑ i, p i * g t i⌋} (e * (b + 1)) := by
  classical
  let X := T × Fin (2 * Z + 3)
  let G : X → Fin (b + 1) → ℝ := fun x =>
    Fin.cons (Int.fract (κ x.1) - ((x.2 : ℕ) : ℝ) + Z + 1) (g x.1)
  have hX : Fintype.card X + 1 ≤ 2 ^ e := by simpa [X] using h
  refine (signs_bd G hX).injOn (fun w => Finset.univ.filter
    fun x : X => ⌊κ x.1⌋ + ((x.2 : ℕ) : ℤ) - Z - 1 ≤ w x.1) ?_ ?_
  · rintro w ⟨p, hp, hw⟩
    refine ⟨Fin.cons 1 p, ?_⟩
    rintro ⟨t, c⟩
    simp only [mem_filter, mem_univ, true_and, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, G]
    rw [hw, Int.le_floor]
    have := Int.self_sub_floor (κ t)
    push_cast
    constructor <;> intro h <;> linarith
  · rintro w ⟨p, hp, hw⟩ w' ⟨p', hp', hw'⟩ hww
    have key : ∀ (w : T → ℤ) (p : Fin b → ℝ), (∀ t, |∑ i, p i * g t i| ≤ Z) →
        (∀ t, w t = ⌊κ t + ∑ i, p i * g t i⌋) → ∀ t, ∃ c : Fin (2 * Z + 3),
          w t = ⌊κ t⌋ + ((c : ℕ) : ℤ) - Z - 1 := by
      intro w p hp hw t
      have h1 := abs_le.1 (hp t)
      have h2 : ⌊κ t⌋ - Z ≤ w t := by
        rw [hw, Int.le_floor]; push_cast
        have := Int.floor_le (κ t); linarith
      have h3 : w t < ⌊κ t⌋ + Z + 2 := by
        rw [hw, Int.floor_lt]; push_cast
        have := Int.lt_floor_add_one (κ t); linarith
      refine ⟨⟨(w t - ⌊κ t⌋ + Z + 1).toNat, by omega⟩, ?_⟩
      simp only
      omega
    funext t
    obtain ⟨c, hc⟩ := key w p hp hw t
    obtain ⟨c', hc'⟩ := key w' p' hp' hw' t
    have e1 := Finset.ext_iff.1 hww (t, c)
    have e2 := Finset.ext_iff.1 hww (t, c')
    simp only [mem_filter, mem_univ, true_and] at e1 e2
    apply le_antisymm
    · have := e1.1 (by omega); omega
    · have := e2.2 (by omega); omega

/-! ### Small subsets and words with few changes -/

theorem small_subsets {T : Type*} [Fintype T] {n s g u : ℕ} (hn : Fintype.card T ≤ n)
    (h : 2 * n ≤ 2 ^ g * u) : Bd {S : Finset T | S.card ≤ s} (g * s + u) := by
  classical
  refine ⟨Finset.univ.filter fun S => S.card ≤ s, by intro S hS; simpa using hS, ?_⟩
  have h1 : ((1 : ℝ) + (2 ^ g : ℝ)⁻¹) ^ Fintype.card T ≤ 2 ^ u := by
    have hx : (0:ℝ) < 2 ^ g := by positivity
    calc ((1 : ℝ) + (2 ^ g : ℝ)⁻¹) ^ Fintype.card T
        ≤ (1 + (2 ^ g : ℝ)⁻¹) ^ n := by
          apply pow_le_pow_right₀ _ hn
          have : (0:ℝ) < (2 ^ g : ℝ)⁻¹ := by positivity
          linarith
      _ ≤ (Real.exp ((2 ^ g : ℝ)⁻¹)) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          have := Real.add_one_le_exp ((2 ^ g : ℝ)⁻¹); linarith
      _ = Real.exp (n * (2 ^ g : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log 2 * u) := by
          apply Real.exp_le_exp.2
          have h2 : (2 * n : ℝ) ≤ 2 ^ g * u := by exact_mod_cast h
          have h3 : (n : ℝ) * (2 ^ g : ℝ)⁻¹ ≤ u / 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hx]; linarith
          have h4 := Real.log_two_gt_d9
          have h5 : (0:ℝ) ≤ u := by positivity
          nlinarith
      _ = 2 ^ u := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h2 : ((Finset.univ.filter fun S : Finset T => S.card ≤ s).card : ℝ) ≤
      2 ^ (g * s) * (1 + (2 ^ g : ℝ)⁻¹) ^ Fintype.card T := by
    have h3 : (1 + (2 ^ g : ℝ)⁻¹) ^ Fintype.card T = ∑ S : Finset T, ((2 ^ g : ℝ)⁻¹) ^ S.card := by
      have := Finset.sum_pow_mul_eq_add_pow ((2 ^ g : ℝ)⁻¹) 1 (Finset.univ : Finset T)
      simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ] at this
      rw [this, add_comm]
    rw [h3, mul_sum]
    calc _ = ∑ S ∈ (Finset.univ.filter fun S : Finset T => S.card ≤ s), (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ (Finset.univ.filter fun S : Finset T => S.card ≤ s),
            2 ^ (g * s) * ((2 ^ g : ℝ)⁻¹) ^ S.card := by
          apply sum_le_sum
          intro S hS
          have hS' : S.card ≤ s := by simpa using hS
          rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity), ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hS')
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intros; positivity
  have h4 : ((Finset.univ.filter fun S : Finset T => S.card ≤ s).card : ℝ) ≤ 2 ^ (g * s + u) := by
    rw [pow_add]
    exact h2.trans (by gcongr)
  exact_mod_cast h4

/-- Positions where a word differs from the previous position in the same class. -/
noncomputable def changes {C D : Type*} {n : ℕ} (β : Fin n → C) (d : D) (S : Fin n → D) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun t =>
    (S t ≠ d ∧ ∀ u < t, β u ≠ β t) ∨
    (∃ p < t, β p = β t ∧ (∀ u, p < u → u < t → β u ≠ β t) ∧ S p ≠ S t)

theorem mem_changes {C D : Type*} {n : ℕ} {β : Fin n → C} {d : D} {S : Fin n → D} {t : Fin n} :
    t ∈ changes β d S ↔ (S t ≠ d ∧ ∀ u < t, β u ≠ β t) ∨
    (∃ p < t, β p = β t ∧ (∀ u, p < u → u < t → β u ≠ β t) ∧ S p ≠ S t) := by
  simp [changes]

theorem exists_prev {C : Type*} {n : ℕ} (β : Fin n → C) (t : Fin n) :
    (∀ u < t, β u ≠ β t) ∨ ∃ p < t, β p = β t ∧ ∀ u, p < u → u < t → β u ≠ β t := by
  classical
  by_cases h : ∀ u < t, β u ≠ β t
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨u0, hu0, hβ⟩ := h
    let F := Finset.univ.filter fun u => u < t ∧ β u = β t
    have hF : F.Nonempty := ⟨u0, by simp [F, hu0, hβ]⟩
    refine ⟨F.max' hF, ?_, ?_, ?_⟩
    · exact (mem_filter.1 (F.max'_mem hF)).2.1
    · exact (mem_filter.1 (F.max'_mem hF)).2.2
    · intro u hu hut hb
      exact absurd (F.le_max' u (by simp [F, hut, hb])) (not_le.2 hu)

theorem changes_injective {C : Type*} {n : ℕ} (β : Fin n → C) :
    Function.Injective (changes β (0 : ZMod 2)) := by
  intro S S' h
  have two : ∀ a b c : ZMod 2, a ≠ b → c ≠ b → a = c := by decide
  funext t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have ht := Finset.ext_iff.1 h t
    rw [mem_changes, mem_changes] at ht
    rcases exists_prev β t with hp | ⟨p, hp, hβ, hu⟩
    · have h1 : ∀ S : Fin n → ZMod 2, ((S t ≠ 0 ∧ ∀ u < t, β u ≠ β t) ∨
          (∃ p < t, β p = β t ∧ (∀ u, p < u → u < t → β u ≠ β t) ∧ S p ≠ S t)) ↔ S t ≠ 0 := by
        intro S
        constructor
        · rintro (h | ⟨p, hpt, hb, -⟩)
          · exact h.1
          · exact absurd hb (hp p hpt)
        · intro h; exact Or.inl ⟨h, hp⟩
      rw [h1, h1] at ht
      by_cases h0 : S t = 0
      · have : ¬ S' t ≠ 0 := fun h' => (ht.2 h') h0
        rw [h0]; exact (not_not.1 this).symm
      · exact two _ _ _ h0 (ht.1 h0)
    · have h1 : ∀ S : Fin n → ZMod 2, ((S t ≠ 0 ∧ ∀ u < t, β u ≠ β t) ∨
          (∃ p < t, β p = β t ∧ (∀ u, p < u → u < t → β u ≠ β t) ∧ S p ≠ S t)) ↔ S t ≠ S p := by
        intro S
        constructor
        · rintro (h | ⟨p', hpt, hb, hu', hS⟩)
          · exact absurd hβ (h.2 p hp)
          · rcases lt_trichotomy p p' with h | h | h
            · exact absurd hb (hu p' h hpt)
            · subst h; exact hS.symm
            · exact absurd hβ (hu' p h hp)
        · intro h; exact Or.inr ⟨p, hp, hβ, hu, h.symm⟩
      rw [h1, h1, ← ih p hp] at ht
      by_cases h0 : S t = S p
      · have : ¬ S' t ≠ S p := fun h' => (ht.2 h') h0
        rw [h0]; exact (not_not.1 this).symm
      · exact two _ _ _ h0 (ht.1 h0)

/-- Given the class word, words with few changes are few. -/
theorem changes_bd {C : Type*} {n s g u : ℕ} (β : Fin n → C) (h : 2 * n ≤ 2 ^ g * u) :
    Bd {S : Fin n → ZMod 2 | (changes β 0 S).card ≤ s} (g * s + u) :=
  (small_subsets (T := Fin n) (n := n) (by simp) h).injOn (changes β 0) (fun _ hx => hx)
    (changes_injective β).injOn

end Erdos187Cohen
