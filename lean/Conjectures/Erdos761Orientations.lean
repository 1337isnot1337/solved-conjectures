import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Orientations of high-chromatic graphs: partial results for Erdős problem 761

Finite simple graphs are Mathlib `SimpleGraph`s with Mathlib's `chromaticNumber`. This module
proves lower bounds on the number of classes forced by a suitable orientation, for graphs with
integral or fractional local biclique covers, for covers by bipartite pieces of bounded induced
matching number, and for all set-defined graphs. It also proves that a graph on `n` vertices whose
orientations all have dichromatic number at most a fixed `q ≥ 2` has chromatic number
`O_q(ln n / L_q(n))`. All probabilistic steps are finite counts and no external theorem is assumed.

These are partial results. The Erdős–Neumann-Lara conjecture itself remains open.
-/

open Finset
open scoped Classical

namespace Erdos761Orientations

/-! ## Finite counting -/

/-- Fixing the values of a random Boolean function along an injection. -/
lemma card_pullback_mul {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A → B)
    (he : Function.Injective e) (S : Finset (A → Bool)) :
    #{σ : B → Bool | σ ∘ e ∈ S} * 2 ^ Fintype.card A ≤ #S * 2 ^ Fintype.card B := by
  have h : #(({σ : B → Bool | σ ∘ e ∈ S} : Finset _) ×ˢ (univ : Finset (A → Bool))) ≤
      #(S ×ˢ (univ : Finset (B → Bool))) := by
    refine card_le_card_of_injOn (fun p => (p.1 ∘ e, Function.extend e p.2 p.1)) ?_ ?_
    · intro p hp
      rw [mem_coe, mem_product] at hp ⊢
      exact ⟨(mem_filter.1 hp.1).2, mem_univ _⟩
    · rintro ⟨σ, τ⟩ - ⟨σ', τ'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hτ : τ = τ' := by
        funext a
        have := congrFun h2 (e a)
        rwa [he.extend_apply, he.extend_apply] at this
      have hσ : σ = σ' := by
        funext b
        by_cases hb : ∃ a, e a = b
        · obtain ⟨a, rfl⟩ := hb
          exact congrFun h1 a
        · have := congrFun h2 b
          rwa [Function.extend_apply' _ _ _ hb, Function.extend_apply' _ _ _ hb] at this
      rw [hτ, hσ]
  simpa [card_product] using h

/-- A Boolean matrix with no alternating directed four-cycle has nested rows. -/
def Nested {t : ℕ} (M : Fin t → Fin t → Bool) : Prop :=
  ∀ p₁ p₂ q₁ q₂, ¬ (M p₁ q₁ = true ∧ M p₂ q₁ = false ∧ M p₂ q₂ = true ∧ M p₁ q₂ = false)

/-- Row and column sums determine a nested matrix. -/
lemma nested_ext {t : ℕ} {M N : Fin t → Fin t → Bool} (hM : Nested M) (hN : Nested N)
    (hr : ∀ p, #{q | M p q = true} = #{q | N p q = true})
    (hc : ∀ q, #{p | M p q = true} = #{p | N p q = true}) : M = N := by
  have key : ∀ (M : Fin t → Fin t → Bool), Nested M → ∀ p q, M p q = true ↔
      #{p' | #{q | M p q = true} ≤ #{q | M p' q = true}} ≤ #{p' | M p' q = true} := by
    intro M hM p q
    constructor
    · intro h
      apply card_le_card
      intro p' hp'
      simp only [mem_filter, mem_univ, true_and] at hp' ⊢
      by_contra hne
      have hss : ({q | M p' q = true} : Finset (Fin t)) ⊂ ({q | M p q = true} : Finset _) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨q, by simpa using h, by simpa using hne⟩
        · intro q' hq'
          simp only [mem_filter, mem_univ, true_and] at hq' ⊢
          by_contra hq
          exact hM p p' q q' ⟨h, by simpa using hne, hq', by simpa using hq⟩
      exact absurd (card_lt_card hss) (not_lt.2 hp')
    · intro h
      by_contra hne
      refine absurd h (not_le.2 (card_lt_card ?_))
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨p, by simp, by simpa using hne⟩
      · intro p' hp'
        simp only [mem_filter, mem_univ, true_and] at hp' ⊢
        apply card_le_card
        intro q' hq'
        simp only [mem_filter, mem_univ, true_and] at hq' ⊢
        by_contra hq
        exact hM p p' q' q ⟨hq', by simpa using hq, hp', by simpa using hne⟩
  funext p q
  have h1 := key M hM p q
  have h2 := key N hN p q
  simp only [hr, hc] at h1
  exact Bool.eq_iff_iff.2 (h1.trans h2.symm)

/-- The orientation of the pair `a, b` read off from fair coins. -/
def coinArc {s : ℕ} (σ : Fin s × Fin s → Bool) (a b : Fin s) : Bool :=
  if a < b then σ (a, b) else !σ (b, a)

lemma coinArc_swap {s : ℕ} (σ : Fin s × Fin s → Bool) {a b : Fin s} (h : a ≠ b) :
    coinArc σ b a = !coinArc σ a b := by
  unfold coinArc
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

lemma card_nested_coins {s t : ℕ} (P Q : Fin t → Fin s) (hP : Function.Injective P)
    (hQ : Function.Injective Q) (hPQ : ∀ i j, P i ≠ Q j) :
    #{σ : Fin s × Fin s → Bool | Nested fun i j => coinArc σ (P i) (Q j)} * 2 ^ (t * t) ≤
      (t + 1) ^ (2 * t) * 2 ^ (s * s) := by
  let e : Fin t × Fin t → Fin s × Fin s := fun x =>
    if P x.1 < Q x.2 then (P x.1, Q x.2) else (Q x.2, P x.1)
  let fl : (Fin t × Fin t → Bool) → Fin t → Fin t → Bool := fun τ i j =>
    if P i < Q j then τ (i, j) else !τ (i, j)
  have he : Function.Injective e := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [e] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h
    · rw [hP h.1, hQ h.2]
    · exact absurd h.1 (hPQ _ _)
    · exact absurd h.2 (hPQ _ _)
    · rw [hP h.2, hQ h.1]
  have hfl : Function.Injective fl := by
    intro τ τ' h
    funext ⟨i, j⟩
    have := congrFun (congrFun h i) j
    simp only [fl] at this
    split_ifs at this
    · exact this
    · simpa using this
  have hco : ∀ σ, (fun i j => coinArc σ (P i) (Q j)) = fl (σ ∘ e) := by
    intro σ
    funext i j
    simp only [coinArc, fl, e, Function.comp]
    split_ifs <;> rfl
  have h := card_pullback_mul e he {τ | Nested (fl τ)}
  have hS : #{τ : Fin t × Fin t → Bool | Nested (fl τ)} ≤ (t + 1) ^ (2 * t) := by
    have : #{τ : Fin t × Fin t → Bool | Nested (fl τ)} ≤
        #(univ : Finset ((Fin t → Fin (t + 1)) × (Fin t → Fin (t + 1)))) := by
      have bd : ∀ S : Finset (Fin t), #S < t + 1 := fun S =>
        Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
      refine card_le_card_of_injOn (fun τ => (fun p => ⟨#{q | fl τ p q = true}, bd _⟩,
        fun q => ⟨#{p | fl τ p q = true}, bd _⟩)) (fun _ _ => by simp) ?_
      intro τ hτ τ' hτ' h
      simp only [Prod.mk.injEq] at h
      apply hfl
      refine nested_ext (by simpa using hτ) (by simpa using hτ') (fun p => ?_) (fun q => ?_)
      · simpa using congrFun h.1 p
      · simpa using congrFun h.2 q
    refine this.trans (le_of_eq ?_)
    simp [two_mul, pow_add]
  simp only [mem_filter, mem_univ, true_and, Fintype.card_prod, Fintype.card_fin] at h
  simp only [hco]
  exact h.trans (Nat.mul_le_mul_right _ hS)

/-- The size `t = ⌈8 log₂ (2 s)⌉` used in the tournament lemma. -/
noncomputable def tsize (s : ℕ) : ℕ := ⌈8 * Real.logb 2 (2 * s)⌉₊

lemma two_mul_pow_le {s : ℕ} (hs : 1 ≤ s) : (2 * s) ^ 8 ≤ 2 ^ tsize s := by
  have h : (8 : ℝ) * Real.logb 2 (2 * s) ≤ tsize s := Nat.le_ceil _
  have hp : (0 : ℝ) < 2 * s := by positivity
  have : ((2 * s : ℝ)) ^ (8 : ℕ) ≤ 2 ^ (tsize s : ℕ) := by
    rw [← Real.rpow_natCast 2 (tsize s)]
    calc (2 * s : ℝ) ^ (8 : ℕ) = (2 : ℝ) ^ (8 * Real.logb 2 (2 * s)) := by
          rw [mul_comm (8 : ℝ), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hp]
          norm_cast
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  exact_mod_cast this

lemma tsize_pos {s : ℕ} (hs : 2 ≤ s) : 1 ≤ tsize s := by
  by_contra h
  have h0 : tsize s = 0 := by omega
  have := two_mul_pow_le (s := s) (by omega)
  rw [h0] at this
  have h2 : 2 ^ 8 ≤ (2 * s) ^ 8 := Nat.pow_le_pow_left (by omega) 8
  omega

/-- **Tournament lemma.** Some tournament on `s` labels has an alternating directed four-cycle
between any two disjoint sets of `t = ⌈8 log₂ (2 s)⌉` labels. -/
theorem exists_tournament {s : ℕ} (hs : 2 ≤ s) :
    ∃ T : Fin s → Fin s → Prop, (∀ a b, a ≠ b → (T b a ↔ ¬ T a b)) ∧
      ∀ P Q : Finset (Fin s), Disjoint P Q → tsize s ≤ #P → tsize s ≤ #Q →
        ∃ p₁ ∈ P, ∃ q₁ ∈ Q, ∃ p₂ ∈ P, ∃ q₂ ∈ Q, T p₁ q₁ ∧ T q₁ p₂ ∧ T p₂ q₂ ∧ T q₂ p₁ := by
  set t := tsize s with ht
  have ht1 : 1 ≤ t := tsize_pos hs
  suffices h : ∃ σ : Fin s × Fin s → Bool, ∀ P Q : Fin t → Fin s, Function.Injective P →
      Function.Injective Q → (∀ i j, P i ≠ Q j) → ¬ Nested fun i j => coinArc σ (P i) (Q j) by
    obtain ⟨σ, hσ⟩ := h
    refine ⟨fun a b => coinArc σ a b = true, fun a b hab => by simp [coinArc_swap σ hab], ?_⟩
    intro P Q hPQ hP hQ
    obtain ⟨P', hP', hPc⟩ := exists_subset_card_eq hP
    obtain ⟨Q', hQ', hQc⟩ := exists_subset_card_eq hQ
    let f := P'.orderEmbOfFin hPc
    let g := Q'.orderEmbOfFin hQc
    have hf : ∀ i, f i ∈ P := fun i => hP' (P'.orderEmbOfFin_mem hPc i)
    have hg : ∀ i, g i ∈ Q := fun i => hQ' (Q'.orderEmbOfFin_mem hQc i)
    have hfg : ∀ i j, f i ≠ g j := fun i j h => (disjoint_left.1 hPQ) (hf i) (h ▸ hg j)
    have := hσ f g f.injective g.injective hfg
    unfold Nested at this
    push Not at this
    obtain ⟨p₁, p₂, q₁, q₂, h1, h2, h3, h4⟩ := this
    refine ⟨f p₁, hf _, g q₁, hg _, f p₂, hf _, g q₂, hg _, h1, ?_, h3, ?_⟩
    · simp only [coinArc_swap σ (hfg p₂ q₁), h2, Bool.not_false]
    · simp only [coinArc_swap σ (hfg p₁ q₂), Bool.not_eq_true']
      simpa using h4
  by_contra hcon
  push Not at hcon
  by_cases hts : s < t
  · obtain ⟨P, -, hP, -⟩ := hcon fun _ => true
    have := Fintype.card_le_of_injective P hP
    simp at this
    omega
  push Not at hts
  let I : Finset ((Fin t → Fin s) × (Fin t → Fin s)) :=
    {x | Function.Injective x.1 ∧ Function.Injective x.2 ∧ ∀ i j, x.1 i ≠ x.2 j}
  have hcov : (univ : Finset (Fin s × Fin s → Bool)) ⊆
      I.biUnion fun x => {σ | Nested fun i j => coinArc σ (x.1 i) (x.2 j)} := by
    intro σ _
    obtain ⟨P, Q, hP, hQ, hPQ, hN⟩ := hcon σ
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, I]
    exact ⟨(P, Q), ⟨hP, hQ, hPQ⟩, hN⟩
  have h1 := (card_le_card hcov).trans card_biUnion_le
  have h2 : 2 ^ (s * s) * 2 ^ (t * t) ≤ s ^ (2 * t) * ((t + 1) ^ (2 * t) * 2 ^ (s * s)) := by
    calc 2 ^ (s * s) * 2 ^ (t * t) = #(univ : Finset (Fin s × Fin s → Bool)) * 2 ^ (t * t) := by
          simp
      _ ≤ (∑ x ∈ I, #{σ : Fin s × Fin s → Bool | Nested fun i j => coinArc σ (x.1 i) (x.2 j)})
            * 2 ^ (t * t) := Nat.mul_le_mul_right _ h1
      _ = ∑ x ∈ I, #{σ : Fin s × Fin s → Bool | Nested fun i j => coinArc σ (x.1 i) (x.2 j)}
            * 2 ^ (t * t) := by rw [sum_mul]
      _ ≤ ∑ _x ∈ I, (t + 1) ^ (2 * t) * 2 ^ (s * s) := by
          refine sum_le_sum fun x hx => ?_
          simp only [mem_filter, mem_univ, true_and, I] at hx
          exact card_nested_coins _ _ hx.1 hx.2.1 hx.2.2
      _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ((card_le_univ _).trans (le_of_eq ?_))
          simp [two_mul, pow_add]
  have h3 : 2 ^ (t * t) ≤ s ^ (2 * t) * (t + 1) ^ (2 * t) := by
    refine Nat.le_of_mul_le_mul_left (c := 2 ^ (s * s)) ?_ (by positivity)
    calc _ ≤ _ := h2
      _ = _ := by ring
  have h4 : (2 * s) ^ (8 * t) ≤ 2 ^ (t * t) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (two_mul_pow_le (by omega)) t
  have h5 : s ^ (2 * t) * (t + 1) ^ (2 * t) ≤ (2 * s) ^ (4 * t) := by
    calc _ ≤ (2 * s) ^ (2 * t) * (2 * s) ^ (2 * t) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [← pow_add]; congr 1; ring
  have h6 : (2 * s) ^ (4 * t) < (2 * s) ^ (8 * t) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-! ## Separating sets -/

/-- The palette size `L(s,b) = ⌈e (b+1) ((b+1) ln (2s) + 1)⌉`. -/
noncomputable def L (s b : ℕ) : ℕ :=
  ⌈Real.exp 1 * (b + 1) * ((b + 1) * Real.log (2 * s) + 1)⌉₊

lemma exp_neg_one_le (b : ℕ) : Real.exp (-1) * (b + 1 : ℝ) ^ b ≤ (b : ℝ) ^ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (b + 1 : ℝ) ≤ b * Real.exp (1 / b) := by
    have := Real.add_one_le_exp (1 / (b : ℝ))
    calc (b + 1 : ℝ) = b * (1 / b + 1) := by field_simp; ring
      _ ≤ _ := by gcongr
  have h2 : (b + 1 : ℝ) ^ b ≤ b ^ b * Real.exp 1 := by
    calc (b + 1 : ℝ) ^ b ≤ (b * Real.exp (1 / b)) ^ b := by gcongr
      _ = b ^ b * Real.exp 1 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          field_simp
  calc _ ≤ Real.exp (-1) * (b ^ b * Real.exp 1) := by gcongr
    _ = (b : ℝ) ^ b := by
        rw [mul_left_comm, ← Real.exp_add]; simp

/-- The number of `(b+1)`-valued labellings that select `a` and avoid `B`. -/
lemma card_serving {s b : ℕ} (a : Fin s) (B : Finset (Fin s)) (ha : a ∉ B) (hB : #B ≤ b) :
    (b + 1 : ℝ) ^ s * (Real.exp (-1) / (b + 1)) ≤
      #{g : Fin s → Fin (b + 1) | g a = 0 ∧ ∀ x ∈ B, g x ≠ 0} := by
  have heq : ({g : Fin s → Fin (b + 1) | g a = 0 ∧ ∀ x ∈ B, g x ≠ 0} : Finset _) =
      Fintype.piFinset fun x => if x = a then {0} else if x ∈ B then {0}ᶜ else univ := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ x
      split_ifs with hx hx'
      · simp [hx, h1]
      · simpa using h2 x hx'
      · simp
    · intro h
      refine ⟨by simpa using h a, fun x hx => ?_⟩
      have := h x
      have hxa : x ≠ a := fun hxa => ha (hxa ▸ hx)
      simp only [hxa, hx, ite_true, ite_false] at this
      simpa using this
  rw [heq, Fintype.card_piFinset]
  have hprod : (∏ x : Fin s, #(if x = a then ({0} : Finset (Fin (b + 1))) else
      if x ∈ B then {0}ᶜ else univ)) = b ^ #B * (b + 1) ^ (s - 1 - #B) := by
    have : ∀ x : Fin s, #(if x = a then ({0} : Finset (Fin (b + 1))) else
        if x ∈ B then {0}ᶜ else univ) = if x = a then 1 else if x ∈ B then b else b + 1 := by
      intro x
      split_ifs <;> simp [card_compl]
    simp only [this]
    rw [← mul_prod_erase univ _ (mem_univ a), ite_eq_left rfl, one_mul]
    rw [prod_congr rfl (g := fun x => if x ∈ B then b else b + 1)
      (fun x hx => ite_eq_right (ne_of_mem_erase hx)), prod_ite]
    simp only [prod_const]
    have h1 : (univ.erase a).filter (· ∈ B) = B := by
      ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun hxa => ha (hxa ▸ h), h⟩⟩
    have h2 : #((univ.erase a).filter (· ∉ B)) = s - 1 - #B := by
      have := card_filter_add_card_filter_not (s := univ.erase a) (· ∈ B)
      rw [h1, card_erase_of_mem (mem_univ a)] at this
      simp only [card_univ, Fintype.card_fin] at this
      omega
    rw [h1, h2]
  rw [hprod]
  have hs : #B + 1 ≤ s := by
    have := card_le_univ (insert a B)
    rw [card_insert_of_notMem ha] at this
    simpa using this
  push_cast
  have hb0 : (0 : ℝ) < b + 1 := by positivity
  have key : Real.exp (-1) * (b + 1 : ℝ) ^ #B ≤ (b : ℝ) ^ #B := by
    have h := exp_neg_one_le b
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hB
    by_cases hb : b = 0
    · subst hb
      have : #B = 0 := by omega
      simp [this]
    have hbm : (b : ℝ) ^ m ≤ (b + 1 : ℝ) ^ m := by gcongr; linarith
    have hp : (0 : ℝ) < (b + 1 : ℝ) ^ m := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    calc Real.exp (-1) * (b + 1 : ℝ) ^ #B * (b + 1) ^ m = Real.exp (-1) * (b + 1) ^ (#B + m) := by
          rw [pow_add]; ring
      _ ≤ (b : ℝ) ^ (#B + m) := by rw [← hm]; exact h
      _ = b ^ #B * b ^ m := pow_add _ _ _
      _ ≤ _ := by gcongr
  have hsp : (b + 1 : ℝ) ^ s = (b + 1) ^ #B * (b + 1) ^ (s - 1 - #B) * (b + 1) := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  calc (b + 1 : ℝ) ^ s * (Real.exp (-1) / (b + 1))
      = Real.exp (-1) * (b + 1) ^ #B * (b + 1) ^ (s - 1 - #B) := by rw [hsp]; field_simp
    _ ≤ _ := by gcongr

/-- **Separating-sets lemma.** At most `L(s,b)` subsets of the labels suffice to contain any
label while avoiding any `b` others. -/
theorem exists_separating {s : ℕ} (hs : 1 ≤ s) (b : ℕ) :
    ∃ F : Fin (L s b) → Finset (Fin s), ∀ (a : Fin s) (B : Finset (Fin s)), a ∉ B → #B ≤ b →
      ∃ k, a ∈ F k ∧ Disjoint (F k) B := by
  set m := L s b with hm
  suffices h : ∃ G : Fin m → Fin s → Fin (b + 1), ∀ (a : Fin s) (f : Fin b → Fin s),
      ∃ k, G k a = 0 ∧ ∀ x ∈ (univ.image f).erase a, G k x ≠ 0 by
    obtain ⟨G, hG⟩ := h
    refine ⟨fun k => {x | G k x = 0}, fun a B ha hB => ?_⟩
    have : ∃ f : Fin b → Fin s, B ⊆ univ.image f := by
      rcases B.eq_empty_or_nonempty with rfl | ⟨x0, -⟩
      · exact ⟨fun _ => a, by simp⟩
      · refine ⟨fun i => if h : (i : ℕ) < #B then B.equivFin.symm ⟨i, h⟩ else x0, fun x hx => ?_⟩
        simp only [mem_image, mem_univ, true_and]
        refine ⟨⟨B.equivFin ⟨x, hx⟩, (B.equivFin ⟨x, hx⟩).2.trans_le hB⟩, ?_⟩
        simp
    obtain ⟨f, hf⟩ := this
    obtain ⟨k, hk, hk'⟩ := hG a f
    refine ⟨k, by simpa using hk, ?_⟩
    rw [disjoint_left]
    intro x hx hxB
    simp only [mem_filter, mem_univ, true_and] at hx
    exact hk' x (mem_erase.2 ⟨fun h => ha (h ▸ hxB), hf hxB⟩) hx
  by_contra hcon
  push Not at hcon
  let Bad : Fin s × (Fin b → Fin s) → Finset (Fin s → Fin (b + 1)) := fun r =>
    {g | ¬ (g r.1 = 0 ∧ ∀ x ∈ (univ.image r.2).erase r.1, g x ≠ 0)}
  have hcov : (univ : Finset (Fin m → Fin s → Fin (b + 1))) ⊆
      univ.biUnion fun r => Fintype.piFinset fun _ : Fin m => Bad r := by
    intro G _
    obtain ⟨a, f, h⟩ := hcon G
    simp only [mem_biUnion, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨(a, f), fun k => ?_⟩
    simp only [Bad, mem_filter, mem_univ, true_and, not_and]
    intro h0 h1
    obtain ⟨x, hx, hx'⟩ := h k h0
    exact h1 x hx hx'
  have h1 := (card_le_card hcov).trans card_biUnion_le
  have hb0 : (0 : ℝ) < b + 1 := by positivity
  set δ : ℝ := Real.exp (-1) / (b + 1) with hδ
  have hbad : ∀ r, (#(Bad r) : ℝ) ≤ (b + 1 : ℝ) ^ s * Real.exp (-δ) := by
    intro r
    have h := card_serving (b := b) r.1 ((univ.image r.2).erase r.1) (notMem_erase _ _)
      ((card_le_card (erase_subset _ _)).trans (card_image_le.trans (by simp)))
    have h' := card_filter_add_card_filter_not (s := (univ : Finset (Fin s → Fin (b + 1))))
      (fun g => g r.1 = 0 ∧ ∀ x ∈ (univ.image r.2).erase r.1, g x ≠ 0)
    have h'' : (#{g : Fin s → Fin (b + 1) | g r.1 = 0 ∧ ∀ x ∈ (univ.image r.2).erase r.1, g x ≠ 0}
        : ℝ) + #(Bad r) = (b + 1 : ℝ) ^ s := by
      have hc : #(univ : Finset (Fin s → Fin (b + 1))) = (b + 1) ^ s := by simp
      rw [hc] at h'
      exact_mod_cast h'
    have h3 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    calc (#(Bad r) : ℝ) ≤ (b + 1 : ℝ) ^ s * (1 - δ) := by rw [mul_sub, mul_one]; linarith
      _ ≤ _ := by gcongr
  have h2 : ((b + 1 : ℝ) ^ s) ^ m ≤ (s : ℝ) ^ (b + 1) * ((b + 1 : ℝ) ^ s * Real.exp (-δ)) ^ m := by
    have h1' : (((b + 1) ^ s) ^ m : ℕ) ≤ ∑ r, #(Bad r) ^ m := by simpa using h1
    calc ((b + 1 : ℝ) ^ s) ^ m ≤ ∑ r, (#(Bad r) : ℝ) ^ m := by exact_mod_cast h1'
      _ ≤ ∑ _r : Fin s × (Fin b → Fin s), ((b + 1 : ℝ) ^ s * Real.exp (-δ)) ^ m := by
          gcongr with r; exact hbad r
      _ = _ := by simp [pow_succ']
  have h3 : 1 ≤ (s : ℝ) ^ (b + 1) * Real.exp (-δ) ^ m := by
    have hp : (0 : ℝ) < ((b + 1 : ℝ) ^ s) ^ m := by positivity
    refine le_of_mul_le_mul_left ?_ hp
    calc _ ≤ _ := by simpa using h2
      _ = _ := by rw [mul_pow]; ring
  have hs0 : (0 : ℝ) < 2 * s := by positivity
  have hmL : Real.exp 1 * (b + 1) * ((b + 1) * Real.log (2 * s) + 1) ≤ m := Nat.le_ceil _
  have h4 : (b + 1) * Real.log (2 * s) + 1 ≤ m * δ := by
    calc (b + 1) * Real.log (2 * s) + 1
        = Real.exp 1 * (b + 1) * ((b + 1) * Real.log (2 * s) + 1) * δ := by
          rw [hδ, Real.exp_neg]; field_simp
      _ ≤ _ := by gcongr
  have h5 : Real.exp (-δ) ^ m ≤ Real.exp (-1) * ((2 * s : ℝ) ^ (b + 1))⁻¹ := by
    rw [← Real.exp_nat_mul]
    calc Real.exp (m * -δ) ≤ Real.exp (-1 + -((b + 1 : ℕ) * Real.log (2 * s))) := by
          apply Real.exp_le_exp.2; push_cast; linarith
      _ = _ := by rw [Real.exp_add, Real.exp_neg (_ * _), Real.exp_nat_mul, Real.exp_log hs0]
  have h6 : (s : ℝ) ^ (b + 1) * Real.exp (-δ) ^ m ≤ Real.exp (-1) := by
    calc _ ≤ (2 * s : ℝ) ^ (b + 1) * (Real.exp (-1) * ((2 * s : ℝ) ^ (b + 1))⁻¹) := by
          gcongr; linarith
      _ = _ := by field_simp
  have h7 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  linarith

/-! ## Orientations and monochromatic directed four-cycles -/

/-- An orientation of a simple graph chooses exactly one direction on every edge. -/
structure Orientation {V : Type*} (G : SimpleGraph V) where
  /-- `arc u v` says that the edge `uv` is directed from `u` to `v`. -/
  arc : V → V → Prop
  adj_of_arc : ∀ {u v}, arc u v → G.Adj u v
  arc_or_arc : ∀ {u v}, G.Adj u v → arc u v ∨ arc v u
  asymm : ∀ {u v}, arc u v → ¬ arc v u

/-- No four distinct vertices of one colour form a directed four-cycle. -/
def Orientation.AvoidsMonoC4 {V κ : Type*} {G : SimpleGraph V} (O : Orientation G)
    (f : V → κ) : Prop :=
  ¬ ∃ a b c d : V, [a, b, c, d].Nodup ∧ O.arc a b ∧ O.arc b c ∧ O.arc c d ∧ O.arc d a ∧
    f a = f b ∧ f b = f c ∧ f c = f d

/-- Orient every edge by a tournament on the labels of a proper colouring. -/
def orientBy {V : Type*} {G : SimpleGraph V} {s : ℕ} (C : G.Coloring (Fin s))
    (T : Fin s → Fin s → Prop) (hT : ∀ a b, a ≠ b → (T b a ↔ ¬ T a b)) : Orientation G where
  arc u v := G.Adj u v ∧ T (C u) (C v)
  adj_of_arc h := h.1
  arc_or_arc {u v} h := by
    by_cases h' : T (C u) (C v)
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h.symm, (hT _ _ (C.valid h)).2 h'⟩
  asymm {u v} h h' := (hT _ _ (C.valid h.1)).1 h'.2 h.2

/-- The labels occurring on a vertex set. -/
noncomputable def lab {V : Type*} {s : ℕ} (C : V → Fin s) (X : Set V) : Finset (Fin s) :=
  {l | ∃ v ∈ X, C v = l}

lemma mem_lab {V : Type*} {s : ℕ} {C : V → Fin s} {X : Set V} {l : Fin s} :
    l ∈ lab C X ↔ ∃ v ∈ X, C v = l := by simp [lab]

/-- The tournament property used below. -/
def GoodTournament {s : ℕ} (T : Fin s → Fin s → Prop) : Prop :=
  ∀ P Q : Finset (Fin s), Disjoint P Q → tsize s ≤ #P → tsize s ≤ #Q →
    ∃ p₁ ∈ P, ∃ q₁ ∈ Q, ∃ p₂ ∈ P, ∃ q₂ ∈ Q, T p₁ q₁ ∧ T q₁ p₂ ∧ T p₂ q₂ ∧ T q₂ p₁

/-- In a class without a directed four-cycle, a complete pair has few labels on one side. -/
lemma few_labels {V κ : Type*} {G : SimpleGraph V} {s : ℕ} (C : G.Coloring (Fin s))
    {T : Fin s → Fin s → Prop} (hT : ∀ a b, a ≠ b → (T b a ↔ ¬ T a b)) (hgood : GoodTournament T)
    {f : V → κ} (hf : (orientBy C T hT).AvoidsMonoC4 f) {j : κ} {X Y : Set V}
    (hX : ∀ x ∈ X, f x = j) (hY : ∀ y ∈ Y, f y = j) (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    #(lab C X) < tsize s ∨ #(lab C Y) < tsize s := by
  by_contra hcon
  push Not at hcon
  have hdis : Disjoint (lab C X) (lab C Y) := by
    rw [disjoint_left]
    intro l h1 h2
    obtain ⟨x, hx, rfl⟩ := mem_lab.1 h1
    obtain ⟨y, hy, hxy⟩ := mem_lab.1 h2
    exact C.valid (hXY x hx y hy) hxy.symm
  obtain ⟨p₁, hp₁, q₁, hq₁, p₂, hp₂, q₂, hq₂, h1, h2, h3, h4⟩ := hgood _ _ hdis hcon.1 hcon.2
  obtain ⟨a, ha, rfl⟩ := mem_lab.1 hp₁
  obtain ⟨b, hb, rfl⟩ := mem_lab.1 hq₁
  obtain ⟨c, hc, rfl⟩ := mem_lab.1 hp₂
  obtain ⟨d, hd, rfl⟩ := mem_lab.1 hq₂
  have hab := hXY a ha b hb
  have hcb := hXY c hc b hb
  have hcd := hXY c hc d hd
  have had := hXY a ha d hd
  refine hf ⟨a, b, c, d, ?_, ⟨hab, h1⟩, ⟨hcb.symm, h2⟩, ⟨hcd, h3⟩, ⟨had.symm, h4⟩,
    by rw [hX a ha, hY b hb], by rw [hX c hc, hY b hb], by rw [hX c hc, hY d hd]⟩
  have hac : a ≠ c := by
    rintro rfl
    exact (hT _ _ (C.valid hab)).1 h2 h1
  have hbd : b ≠ d := by
    rintro rfl
    exact (hT _ _ (C.valid hcb)).1 h2 h3
  simp [hab.ne, hac, had.ne, hcb.ne.symm, hbd, hcd.ne]

/-! ## Recolouring from an auxiliary orientation -/

/-- If the auxiliary out-neighbours of every vertex have few labels inside each class, then
disjoint palettes on the classes give an ordinary colouring. -/
lemma le_mul_L {V : Type*} {G : SimpleGraph V} {s : ℕ} (hχ : G.chromaticNumber = s) (hs : 1 ≤ s)
    (C : G.Coloring (Fin s)) {q : ℕ} (f : V → Fin q) (R : V → V → Prop)
    (hR : ∀ u v, G.Adj u v → f u = f v → R u v ∨ R v u) (S : V → Finset (Fin s)) (b : ℕ)
    (hS : ∀ u, #(S u) ≤ b) (hRS : ∀ u v, G.Adj u v → f u = f v → R u v → C v ∈ S u) :
    s ≤ q * L s b := by
  obtain ⟨F, hF⟩ := exists_separating hs b
  choose g hg hg' using fun u => hF (C u) ((S u).erase (C u)) (notMem_erase _ _)
    ((card_le_card (erase_subset _ _)).trans (hS u))
  have key : ∀ u v, G.Adj u v → f u = f v → R u v → g u ≠ g v := by
    intro u v huv hfuv hRuv h
    refine disjoint_left.1 (hg' u) (h ▸ hg v) (mem_erase.2 ⟨(C.valid huv).symm, ?_⟩)
    exact hRS u v huv hfuv hRuv
  have hcol : G.Colorable (Fintype.card (Fin q × Fin (L s b))) := by
    refine SimpleGraph.Coloring.colorable (SimpleGraph.Coloring.mk (fun v => (f v, g v)) ?_)
    intro u v huv h
    simp only [Prod.mk.injEq] at h
    rcases hR u v huv h.1 with h' | h'
    · exact key u v huv h.1 h' h.2
    · exact key v u huv.symm h.1.symm h' h.2.symm
  have := hcol.chromaticNumber_le
  rw [hχ] at this
  simpa using (Nat.cast_le.1 this)

/-- Fractional marking. -/
lemma le_of_marks {V : Type*} {G : SimpleGraph V} {s : ℕ} (hχ : G.chromaticNumber = s)
    (hs : 1 ≤ s) (C : G.Coloring (Fin s)) {q : ℕ} (f : V → Fin q)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (inc : ι → V → Prop) (cov : ι → V → V → Prop) (hsymm : ∀ i u v, cov i u v → cov i v u)
    (hinc : ∀ i u v, cov i u v → inc i u)
    (hcov : ∀ u v, G.Adj u v → 1 ≤ ∑ i with cov i u v, w i)
    {D : ℝ} (hload : ∀ v, ∑ i with inc i v, w i ≤ D)
    (mark : ι → Fin q → Finset (Fin s)) (K : ℕ) (hK : ∀ i j, #(mark i j) ≤ K)
    (hmark : ∀ i u v, G.Adj u v → f u = f v → cov i u v →
      C u ∈ mark i (f u) ∨ C v ∈ mark i (f u)) :
    s ≤ q * L s ⌈2 * D * K⌉₊ := by
  let R : V → V → Prop := fun u v => 1 / 2 ≤ ∑ i with cov i u v ∧ C v ∈ mark i (f u), w i
  refine le_mul_L hχ hs C f R ?_
    (fun u => {l | 1 / 2 ≤ ∑ i with inc i u ∧ l ∈ mark i (f u), w i}) _ ?_ ?_
  · intro u v huv hf
    by_contra hcon
    simp only [R, not_or, not_le] at hcon
    have h1 := hcov u v huv
    have h2 : ∑ i with cov i u v, w i ≤
        ∑ i with cov i u v ∧ C v ∈ mark i (f u), w i +
          ∑ i with cov i v u ∧ C u ∈ mark i (f v), w i := by
      simp only [sum_filter]
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hc : cov i u v
      · have hc' := hsymm i u v hc
        rcases hmark i u v huv hf hc with h | h
        · simp only [hc, hc', ← hf, h, and_true, ite_true, true_and]
          split_ifs <;> linarith [hw i]
        · simp only [hc, hc', ← hf, h, and_true, ite_true, true_and]
          split_ifs <;> linarith [hw i]
      · simp only [hc, ite_false, false_and, zero_add]
        split_ifs <;> linarith [hw i]
    linarith
  · intro u
    set S : Finset (Fin s) := {l | 1 / 2 ≤ ∑ i with inc i u ∧ l ∈ mark i (f u), w i} with hS
    have h1 : (#S : ℝ) * (1 / 2) ≤ D * K := by
      calc (#S : ℝ) * (1 / 2) = ∑ _l ∈ S, (1 / 2 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ l ∈ S, ∑ i with inc i u ∧ l ∈ mark i (f u), w i :=
            sum_le_sum fun l hl => (mem_filter.1 hl).2
        _ ≤ ∑ l, ∑ i with inc i u ∧ l ∈ mark i (f u), w i :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun _ _ _ => sum_nonneg fun i _ => hw i
        _ = ∑ i with inc i u, ∑ l, if l ∈ mark i (f u) then w i else 0 := by
            rw [sum_comm]
            refine sum_congr rfl fun l _ => ?_
            rw [← sum_filter, filter_filter]
        _ = ∑ i with inc i u, w i * #(mark i (f u)) := by
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
            simp
        _ ≤ ∑ i with inc i u, w i * K := by
            refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
            exact_mod_cast hK i (f u)
        _ = (∑ i with inc i u, w i) * K := by rw [sum_mul]
        _ ≤ _ := by gcongr; exact hload u
    have h2 : (#S : ℝ) ≤ ⌈2 * D * K⌉₊ := by
      refine le_trans ?_ (Nat.le_ceil _)
      linarith
    exact_mod_cast h2
  · intro u v _ _ hRuv
    simp only [mem_filter, mem_univ, true_and]
    refine le_trans hRuv (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hw i)
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hinc i u v hi.1, hi.2⟩

/-- Integral marking. -/
lemma le_of_marks_integral {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hχ : G.chromaticNumber = s) (hs : 1 ≤ s) (C : G.Coloring (Fin s)) {q : ℕ} (f : V → Fin q)
    {ι : Type*} [Fintype ι] (inc : ι → V → Prop) (cov : ι → V → V → Prop)
    (hsymm : ∀ i u v, cov i u v → cov i v u) (hinc : ∀ i u v, cov i u v → inc i u)
    (hcov : ∀ u v, G.Adj u v → ∃ i, cov i u v)
    {d : ℕ} (hload : ∀ v, #{i | inc i v} ≤ d)
    (mark : ι → Fin q → Finset (Fin s)) (K : ℕ) (hK : ∀ i j, #(mark i j) ≤ K)
    (hmark : ∀ i u v, G.Adj u v → f u = f v → cov i u v →
      C u ∈ mark i (f u) ∨ C v ∈ mark i (f u)) :
    s ≤ q * L s (d * K) := by
  refine le_mul_L hχ hs C f (fun u v => ∃ i, cov i u v ∧ C v ∈ mark i (f u)) ?_
    (fun u => (univ.filter fun i => inc i u).biUnion fun i => mark i (f u)) _ ?_ ?_
  · intro u v huv hf
    obtain ⟨i, hi⟩ := hcov u v huv
    rcases hmark i u v huv hf hi with h | h
    · exact Or.inr ⟨i, hsymm _ _ _ hi, hf ▸ h⟩
    · exact Or.inl ⟨i, hi, h⟩
  · intro u
    exact (card_biUnion_le_card_mul _ _ K fun i _ => hK i _).trans
      (Nat.mul_le_mul_right _ (hload u))
  · rintro u v - - ⟨i, hi, h⟩
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨i, hinc i u v hi, h⟩

/-! ## Biclique covers -/

/-- The biclique with sides `A` and `B` covers the pair `u, v`. -/
def Covers {V : Type*} (A B : Set V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)

/-- The vertex `v` belongs to the biclique with sides `A` and `B`. -/
def InBiclique {V : Type*} (A B : Set V) (v : V) : Prop := v ∈ A ∨ v ∈ B

/-- A finite weighted family of complete bipartite subgraphs of `G`, with total weight at least
one on each edge and at most `D` at each vertex. The sides need not be independent in `G`. -/
structure IsFractionalBicliqueCover {V ι : Type*} [Fintype ι] (G : SimpleGraph V)
    (A B : ι → Set V) (w : ι → ℝ) (D : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  complete : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, G.Adj a b
  one_le_edge : ∀ u v, G.Adj u v → 1 ≤ ∑ i with Covers (A i) (B i) u v, w i
  vertex_le : ∀ v, ∑ i with InBiclique (A i) (B i) v, w i ≤ D

/-- A finite family of complete bipartite subgraphs that covers every edge of `G` and uses
each vertex at most `d` times. -/
structure IsLocalBicliqueCover {V ι : Type*} [Fintype ι] (G : SimpleGraph V)
    (A B : ι → Set V) (d : ℕ) : Prop where
  complete : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, G.Adj a b
  covers_edge : ∀ u v, G.Adj u v → ∃ i, Covers (A i) (B i) u v
  vertex_le : ∀ v, #{i | InBiclique (A i) (B i) v} ≤ d

lemma exists_biclique_marks {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (C : G.Coloring (Fin s))
    {T : Fin s → Fin s → Prop} (hT : ∀ a b, a ≠ b → (T b a ↔ ¬ T a b)) (hgood : GoodTournament T)
    {q : ℕ} {f : V → Fin q} (hf : (orientBy C T hT).AvoidsMonoC4 f) {ι : Type*} (A B : ι → Set V)
    (hAB : ∀ i, ∀ a ∈ A i, ∀ b ∈ B i, G.Adj a b) :
    ∃ mark : ι → Fin q → Finset (Fin s), (∀ i j, #(mark i j) ≤ tsize s - 1) ∧
      ∀ i u v, G.Adj u v → f u = f v → Covers (A i) (B i) u v →
        C u ∈ mark i (f u) ∨ C v ∈ mark i (f u) := by
  have key : ∀ i j, ∃ S : Finset (Fin s), #S ≤ tsize s - 1 ∧
      ((∀ v ∈ A i, f v = j → C v ∈ S) ∨ ∀ v ∈ B i, f v = j → C v ∈ S) := by
    intro i j
    rcases few_labels C hT hgood hf (j := j) (X := {v | v ∈ A i ∧ f v = j})
      (Y := {v | v ∈ B i ∧ f v = j}) (fun _ h => h.2) (fun _ h => h.2)
      (fun a ha b hb => hAB i a ha.1 b hb.1) with h | h
    · exact ⟨_, Nat.le_sub_one_of_lt h, Or.inl fun v hv hj => mem_lab.2 ⟨v, ⟨hv, hj⟩, rfl⟩⟩
    · exact ⟨_, Nat.le_sub_one_of_lt h, Or.inr fun v hv hj => mem_lab.2 ⟨v, ⟨hv, hj⟩, rfl⟩⟩
  choose mark h1 h2 using key
  refine ⟨mark, h1, ?_⟩
  rintro i u v - hfuv (⟨hu, hv⟩ | ⟨hv, hu⟩)
  · rcases h2 i (f u) with h | h
    · exact Or.inl (h u hu rfl)
    · exact Or.inr (h v hv hfuv.symm)
  · rcases h2 i (f u) with h | h
    · exact Or.inr (h v hv hfuv.symm)
    · exact Or.inl (h u hu rfl)

lemma Covers.symm {V : Type*} {A B : Set V} {u v : V} (h : Covers A B u v) : Covers A B v u :=
  Or.symm h

lemma Covers.mem {V : Type*} {A B : Set V} {u v : V} (h : Covers A B u v) :
    InBiclique A B u :=
  h.elim (fun h => Or.inl h.1) fun h => Or.inr h.2

lemma one_le_L {s : ℕ} (hs : 1 ≤ s) (b : ℕ) : 1 ≤ L s b := by
  have : (0 : ℝ) ≤ Real.log (2 * s) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith)
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

lemma div_L_le {s q b : ℕ} (hs : 1 ≤ s) (h : s ≤ q * L s b) : (s : ℝ) / L s b ≤ q := by
  have : (0 : ℝ) < L s b := by exact_mod_cast one_le_L hs b
  rw [div_le_iff₀ this]
  exact_mod_cast h

lemma exists_coloring {V : Type*} {G : SimpleGraph V} {s : ℕ} (hχ : G.chromaticNumber = s) :
    Nonempty (G.Coloring (Fin s)) :=
  SimpleGraph.chromaticNumber_le_iff_colorable.1 hχ.le

/-- **The bound from integral local biclique covers.** -/
theorem local_biclique_cover_bound {V : Type*} (G : SimpleGraph V) {s : ℕ}
    (hχ : G.chromaticNumber = s) (hs : 2 ≤ s) {ι : Type*} [Fintype ι] (A B : ι → Set V) (d : ℕ)
    (hcover : IsLocalBicliqueCover G A B d) :
    ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
      (s : ℝ) / L s (d * (tsize s - 1)) ≤ q := by
  obtain ⟨C⟩ := exists_coloring hχ
  obtain ⟨T, hT, hgood⟩ := exists_tournament hs
  refine ⟨orientBy C T hT, fun q f hf => div_L_le (by omega) ?_⟩
  obtain ⟨mark, hm, hm'⟩ := exists_biclique_marks C hT hgood hf A B hcover.complete
  exact le_of_marks_integral hχ (by omega) C f (fun i => InBiclique (A i) (B i))
    (fun i => Covers (A i) (B i)) (fun _ _ _ h => h.symm) (fun _ _ _ h => h.mem)
    hcover.covers_edge hcover.vertex_le mark _ hm hm'

lemma fractional_core {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hχ : G.chromaticNumber = s) (hs : 2 ≤ s) (C : G.Coloring (Fin s))
    {T : Fin s → Fin s → Prop} (hT : ∀ a b, a ≠ b → (T b a ↔ ¬ T a b)) (hgood : GoodTournament T)
    {ι : Type*} [Fintype ι] {A B : ι → Set V} {w : ι → ℝ}
    {D : ℝ} (hcover : IsFractionalBicliqueCover G A B w D)
    {q : ℕ} {f : V → Fin q} (hf : (orientBy C T hT).AvoidsMonoC4 f) :
    (s : ℝ) / L s ⌈2 * D * (tsize s - 1)⌉₊ ≤ q := by
  obtain ⟨mark, hm, hm'⟩ := exists_biclique_marks C hT hgood hf A B hcover.complete
  have := le_of_marks hχ (by omega) C f w hcover.nonneg (fun i => InBiclique (A i) (B i))
    (fun i => Covers (A i) (B i)) (fun _ _ _ h => h.symm) (fun _ _ _ h => h.mem)
    hcover.one_le_edge hcover.vertex_le mark _ hm hm'
  rw [Nat.cast_sub (tsize_pos hs), Nat.cast_one] at this
  exact div_L_le (by omega) this

/-- **Theorem 1 of `recursive/covers.md`**, for fractional local biclique covers. -/
theorem fractional_biclique_cover_bound {V : Type*} (G : SimpleGraph V) {s : ℕ}
    (hχ : G.chromaticNumber = s) (hs : 2 ≤ s) {ι : Type*} [Fintype ι] (A B : ι → Set V)
    (w : ι → ℝ) (D : ℝ) (hcover : IsFractionalBicliqueCover G A B w D) :
    ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
      (s : ℝ) / L s ⌈2 * D * (tsize s - 1)⌉₊ ≤ q := by
  obtain ⟨C⟩ := exists_coloring hχ
  obtain ⟨T, hT, hgood⟩ := exists_tournament hs
  exact ⟨orientBy C T hT, fun q f hf => fractional_core hχ hs C hT hgood hcover hf⟩

/-! ## Pieces of bounded induced matching number -/

/-- The bipartite relation `E` has an induced matching with `k` edges. -/
def HasInducedMatching {P Q : Type*} (E : P → Q → Prop) (k : ℕ) : Prop :=
  ∃ (l : Fin k → P) (m : Fin k → Q), ∀ i j, E (l i) (m j) ↔ i = j

/-- The bound `B = 4rt ∑_{i ≤ r} C(4rt, i)`. -/
def matchingBound (r t : ℕ) : ℕ := 4 * r * t * ∑ i ∈ Iic r, (4 * r * t).choose i

/-- Some `k` of the `a` columns carry at least the average share of a sum. -/
lemma exists_heavy_subset {α : Type*} (S : Finset α) (g : α → ℕ) (k : ℕ) (hk : k ≤ #S) :
    ∃ U ⊆ S, #U = k ∧ k * ∑ x ∈ S, g x ≤ #S * ∑ x ∈ U, g x := by
  induction h : #S - k generalizing S with
  | zero => exact ⟨S, Subset.rfl, by omega, by rw [show k = #S by omega]⟩
  | succ n ih =>
    have hne : S.Nonempty := card_pos.1 (by omega)
    obtain ⟨x, hx, hmin⟩ := exists_min_image S g hne
    have hc : #(S.erase x) + 1 = #S := card_erase_add_one hx
    obtain ⟨U, hU, hUk, hUs⟩ := ih (S.erase x) (by omega) (by omega)
    refine ⟨U, hU.trans (erase_subset _ _), hUk, ?_⟩
    have h1 : #(S.erase x) * g x ≤ ∑ y ∈ S.erase x, g y := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun y hy => hmin y (mem_of_mem_erase hy)
    have h2 : g x + ∑ y ∈ S.erase x, g y = ∑ y ∈ S, g y := add_sum_erase _ _ hx
    set A := #(S.erase x)
    set X := ∑ y ∈ S.erase x, g y
    set Y := ∑ x ∈ U, g x
    rw [← h2, ← hc]
    rcases Nat.eq_zero_or_pos A with hA | hA
    · have : k = 0 := by omega
      simp [this]
    · refine Nat.le_of_mul_le_mul_left (c := A) ?_ hA
      calc A * (k * (g x + X)) = k * (A * g x) + k * A * X := by ring
        _ ≤ k * X + k * A * X := by gcongr
        _ = (A + 1) * (k * X) := by ring
        _ ≤ (A + 1) * (A * Y) := by gcongr
        _ = _ := by ring

/-- A relation containing the diagonal, without an induced matching of `r + 1` edges, is dense. -/
lemma dense_of_no_induced {r a : ℕ} (hr : 1 ≤ r) (E : Fin a → Fin a → Prop) (hE : ∀ i, E i i)
    (hind : ¬ HasInducedMatching E (r + 1)) :
    a ^ 2 ≤ 2 * r * ∑ j, #{i | E i j} := by
  let H : SimpleGraph (Fin a) :=
    { Adj := fun i j => i ≠ j ∧ ¬ E i j ∧ ¬ E j i
      symm := ⟨fun i j h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have hfree : H.CliqueFree (r + 1) := by
    intro S hS
    apply hind
    rw [SimpleGraph.isNClique_iff] at hS
    refine ⟨S.orderEmbOfFin hS.2, S.orderEmbOfFin hS.2, fun i j => ⟨fun h => ?_, ?_⟩⟩
    · by_contra hij
      have := hS.1 (S.orderEmbOfFin_mem hS.2 i) (S.orderEmbOfFin_mem hS.2 j)
        (fun h => hij ((S.orderEmbOfFin hS.2).injective h))
      exact this.2.1 h
    · rintro rfl
      exact hE _
  have h1 := hfree.card_edgeFinset_le
  have h2 := SimpleGraph.mul_turanNumber_le (r := r) (n := a)
  rw [Fintype.card_fin] at h1
  have h3 : 2 * r * #H.edgeFinset ≤ (r - 1) * a ^ 2 := (Nat.mul_le_mul_left _ h1).trans h2
  have h4 : 2 * #H.edgeFinset = ∑ j, #{i | H.Adj i j} := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun j _ => ?_
    rw [← H.card_neighborFinset_eq_degree]
    congr 1
    ext i
    simp [H.adj_comm]
  have h5 : a ^ 2 ≤ ∑ j, #{i | H.Adj i j} + 2 * ∑ j, #{i | E i j} := by
    have e1 : ∑ j, #{i | E i j} = ∑ j, ∑ i, if E i j then 1 else 0 := by
      simp only [card_filter]
    have e2 : ∑ j, #{i | E i j} = ∑ j, ∑ i, if E j i then 1 else 0 := by
      rw [e1, sum_comm]
    have e3 : ∑ j, #{i | H.Adj i j} = ∑ j, ∑ i, if H.Adj i j then 1 else 0 :=
      sum_congr rfl fun j _ => card_filter _ _
    have e4 : a ^ 2 = ∑ _j : Fin a, ∑ _i : Fin a, 1 := by simp [sq]
    rw [two_mul, e4]
    nth_rewrite 1 [e1]
    rw [e2, e3, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases h1 : E i j
    · simp only [h1, ite_true]; omega
    by_cases h2 : E j i
    · simp only [h2, ite_true]; omega
    have : H.Adj i j := ⟨fun h => h1 (h ▸ hE i), h1, h2⟩
    simp only [this, ite_true]; omega
  rw [← h4] at h5
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [Nat.add_sub_cancel_left] at h3
  nlinarith

/-- **Counting lemma.** A bipartite relation with a perfect matching on `a` pairs, no complete
`t` by `t` pair and no induced matching with `r + 1` edges has `a ≤ B`. -/
theorem matching_le_bound {r t a : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (E : Fin a → Fin a → Prop)
    (hE : ∀ i, E i i) (hind : ¬ HasInducedMatching E (r + 1))
    (hK : ¬ ∃ P Q : Finset (Fin a), t ≤ #P ∧ t ≤ #Q ∧ ∀ p ∈ P, ∀ q ∈ Q, E p q) :
    a ≤ matchingBound r t := by
  have hsum : 1 ≤ ∑ i ∈ Iic r, (4 * r * t).choose i := by
    calc 1 = (4 * r * t).choose 0 := by simp
      _ ≤ _ := single_le_sum (f := fun i => (4 * r * t).choose i) (fun _ _ => Nat.zero_le _)
          (mem_Iic.2 (Nat.zero_le r))
  rcases lt_or_ge a (4 * r * t) with hlt | hge
  · exact hlt.le.trans (Nat.le_mul_of_pos_right _ hsum)
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hge
  have hdense := dense_of_no_induced hr E hE hind
  obtain ⟨U, -, hU, hUs⟩ := exists_heavy_subset (univ : Finset (Fin a)) (fun j => #{i | E i j})
    (4 * r * t) (by simpa using hge)
  rw [card_univ, Fintype.card_fin] at hUs
  have h1 : 2 * t * a ≤ ∑ j ∈ U, #{i | E i j} := by
    refine Nat.le_of_mul_le_mul_left (c := a) ?_ ha
    calc a * (2 * t * a) = 2 * t * a ^ 2 := by ring
      _ ≤ 2 * t * (2 * r * ∑ j, #{i | E i j}) := by gcongr
      _ = 4 * r * t * ∑ j, #{i | E i j} := by ring
      _ ≤ _ := hUs
  let N : Fin a → Finset U := fun i => {j | E i j}
  have h2 : ∑ j ∈ U, #{i | E i j} = ∑ i, #(N i) := by
    simp only [N, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    exact (sum_coe_sort U fun j => if E i j then 1 else 0).symm
  let W : Finset (Fin a) := {i | t ≤ #(N i)}
  have hN : ∀ i, #(N i) ≤ 4 * r * t := fun i => (card_le_univ _).trans (by simp [hU])
  have h3 : ∑ i, #(N i) ≤ a * t + #W * (4 * r * t) := by
    calc ∑ i, #(N i) ≤ ∑ i, (t + if i ∈ W then 4 * r * t else 0) := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with h
          · exact (hN i).trans (Nat.le_add_left _ _)
          · simp only [W, mem_filter, mem_univ, true_and] at h; omega
      _ = _ := by rw [sum_add_distrib]; simp
  have h4 : a ≤ #W * (4 * r) := by
    refine Nat.le_of_mul_le_mul_left (c := t) ?_ ht
    nlinarith
  let 𝒜 : Finset (Finset U) := W.image N
  have h5 : #W ≤ t * #𝒜 := by
    refine card_le_mul_card_image _ _ fun S hS => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi0, rfl⟩ := mem_image.1 hS
    refine hK ⟨W.filter fun i => N i = N i0, (N i0).map ⟨Subtype.val, Subtype.val_injective⟩,
      hcon.le, by simpa using (mem_filter.1 hi0).2, ?_⟩
    intro p hp q' hq
    obtain ⟨q, hq2, rfl⟩ := mem_map.1 hq
    rw [← (mem_filter.1 hp).2] at hq2
    exact (mem_filter.1 hq2).2
  have hvc : 𝒜.vcDim ≤ r := by
    refine Finset.sup_le fun S hS => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨S', hS', hc⟩ := exists_subset_card_eq (show r + 1 ≤ #S by omega)
    have hsh : 𝒜.Shatters S' := (mem_shatterer.1 hS).mono_right hS'
    let m := S'.equivFinOfCardEq hc
    have : ∀ i : Fin (r + 1), ∃ p : Fin a, ∀ j, E p (m.symm j).1.1 ↔ i = j := by
      intro i
      obtain ⟨X, hX, hXS⟩ := hsh (show {(m.symm i).1} ⊆ S' by simp)
      obtain ⟨p, -, rfl⟩ := mem_image.1 hX
      refine ⟨p, fun j => ?_⟩
      have := Finset.ext_iff.1 hXS (m.symm j).1
      simp only [mem_inter, (m.symm j).2, true_and, mem_singleton, N, mem_filter, mem_univ] at this
      rw [this]
      constructor
      · intro h
        exact (m.symm.injective (Subtype.ext h)).symm
      · rintro rfl; rfl
    choose l hl using this
    exact hind ⟨l, fun j => (m.symm j).1.1, hl⟩
  have h6 : #𝒜 ≤ ∑ i ∈ Iic r, (4 * r * t).choose i := by
    refine (card_le_card_shatterer 𝒜).trans (card_shatterer_le_sum_vcDim.trans ?_)
    rw [show Fintype.card U = 4 * r * t by simp [hU]]
    exact sum_le_sum_of_subset (Iic_subset_Iic.2 hvc)
  calc a ≤ #W * (4 * r) := h4
    _ ≤ t * (∑ i ∈ Iic r, (4 * r * t).choose i) * (4 * r) := by gcongr; exact h5.trans (by gcongr)
    _ = _ := by unfold matchingBound; ring

/-- The homomorphic piece `(E, h)` covers the pair `u, v`. -/
def PieceCovers {V P Q : Type*} (E : P → Q → Prop) (h : P ⊕ Q → V) (u v : V) : Prop :=
  ∃ p q, E p q ∧ ((h (.inl p) = u ∧ h (.inr q) = v) ∨ (h (.inl p) = v ∧ h (.inr q) = u))

/-- The vertex `v` lies in the image of the piece. -/
def InPiece {V P Q : Type*} (h : P ⊕ Q → V) (v : V) : Prop := ∃ x, h x = v

/-- A finite weighted family of bipartite graphs, with parts `P i`, `Q i` and edge relation `E i`,
mapped into `G` by homomorphisms `h i`. The image edges have total weight at least one at each
edge of `G`; a piece is counted once at each vertex of its image and these loads are at most `D`.
The induced matching number of each domain is at most `r`. -/
structure IsFractionalPieceCover {V ι : Type*} [Fintype ι] (G : SimpleGraph V)
    {P Q : ι → Type*} (E : ∀ i, P i → Q i → Prop) (h : ∀ i, P i ⊕ Q i → V) (w : ι → ℝ) (D : ℝ)
    (r : ℕ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  hom : ∀ i p q, E i p q → G.Adj (h i (.inl p)) (h i (.inr q))
  one_le_edge : ∀ u v, G.Adj u v → 1 ≤ ∑ i with PieceCovers (E i) (h i) u v, w i
  vertex_le : ∀ v, ∑ i with InPiece (h i) v, w i ≤ D
  induced_le : ∀ i, ¬ HasInducedMatching (E i) (r + 1)



/-- In a class avoiding directed four-cycles, a matching with distinct labels is short. -/
lemma labelled_matching_le {V κ : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 2 ≤ s)
    (C : G.Coloring (Fin s))
    {T : Fin s → Fin s → Prop} (hT : ∀ a b, a ≠ b → (T b a ↔ ¬ T a b)) (hgood : GoodTournament T)
    {f : V → κ} (hf : (orientBy C T hT).AvoidsMonoC4 f) {P Q : Type*} (E : P → Q → Prop)
    (h : P ⊕ Q → V) (hom : ∀ p q, E p q → G.Adj (h (.inl p)) (h (.inr q))) {r : ℕ} (hr : 1 ≤ r)
    (hind : ¬ HasInducedMatching E (r + 1)) (j : κ) {k : ℕ} (l : Fin k → P) (m : Fin k → Q)
    (hE : ∀ i, E (l i) (m i)) (hl : ∀ i, f (h (.inl (l i))) = j)
    (hm : ∀ i, f (h (.inr (m i))) = j)
    (hli : Function.Injective fun i => C (h (.inl (l i))))
    (hmi : Function.Injective fun i => C (h (.inr (m i)))) :
    k ≤ matchingBound r (tsize s) := by
  refine matching_le_bound hr (tsize_pos hs) (fun i i' => E (l i) (m i')) hE ?_ ?_
  · rintro ⟨l', m', h'⟩
    exact hind ⟨l ∘ l', m ∘ m', h'⟩
  · rintro ⟨P', Q', hP, hQ, hPQ⟩
    have e1 : #P' ≤ #(lab C {v | ∃ i ∈ P', h (.inl (l i)) = v}) := by
      refine card_le_card_of_injOn _ (fun i hi => ?_) (hli.injOn)
      exact mem_coe.2 (mem_lab.2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    have e2 : #Q' ≤ #(lab C {v | ∃ i ∈ Q', h (.inr (m i)) = v}) := by
      refine card_le_card_of_injOn _ (fun i hi => ?_) (hmi.injOn)
      exact mem_coe.2 (mem_lab.2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    rcases few_labels C hT hgood hf (j := j) (X := {v | ∃ i ∈ P', h (.inl (l i)) = v})
      (Y := {v | ∃ i ∈ Q', h (.inr (m i)) = v}) (by rintro _ ⟨i, -, rfl⟩; exact hl i)
      (by rintro _ ⟨i, -, rfl⟩; exact hm i)
      (by rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩; exact hom _ _ (hPQ i hi i' hi')) with h | h
    · omega
    · omega

lemma exists_piece_marks {V : Type*} {G : SimpleGraph V} {s : ℕ} (hs : 2 ≤ s)
    (C : G.Coloring (Fin s))
    {T : Fin s → Fin s → Prop} (hT : ∀ a b, a ≠ b → (T b a ↔ ¬ T a b)) (hgood : GoodTournament T)
    {q : ℕ} {f : V → Fin q} (hf : (orientBy C T hT).AvoidsMonoC4 f) {ι : Type*}
    {P Q : ι → Type*} (E : ∀ i, P i → Q i → Prop) (h : ∀ i, P i ⊕ Q i → V)
    (hom : ∀ i p q, E i p q → G.Adj (h i (.inl p)) (h i (.inr q))) {r : ℕ} (hr : 1 ≤ r)
    (hind : ∀ i, ¬ HasInducedMatching (E i) (r + 1)) :
    ∃ mark : ι → Fin q → Finset (Fin s),
      (∀ i j, #(mark i j) ≤ 2 * matchingBound r (tsize s)) ∧
      ∀ i u v, G.Adj u v → f u = f v → PieceCovers (E i) (h i) u v →
        C u ∈ mark i (f u) ∨ C v ∈ mark i (f u) := by
  have key : ∀ i j, ∃ S : Finset (Fin s), #S ≤ 2 * matchingBound r (tsize s) ∧
      ∀ p q, E i p q → f (h i (.inl p)) = j → f (h i (.inr q)) = j →
        C (h i (.inl p)) ∈ S ∨ C (h i (.inr q)) ∈ S := by
    intro i j
    let good : ℕ → Prop := fun k => ∃ (l : Fin k → P i) (m : Fin k → Q i),
      (∀ a, E i (l a) (m a)) ∧ (∀ a, f (h i (.inl (l a))) = j) ∧
      (∀ a, f (h i (.inr (m a))) = j) ∧ (Function.Injective fun a => C (h i (.inl (l a)))) ∧
      (Function.Injective fun a => C (h i (.inr (m a)))) ∧
      ∀ a b, C (h i (.inl (l a))) ≠ C (h i (.inr (m b)))
    have h0 : good 0 := ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
    have hbd : ∀ k, good k → k ≤ matchingBound r (tsize s) := by
      rintro k ⟨l, m, h1, h2, h3, h4, h5, -⟩
      exact labelled_matching_le hs C hT hgood hf (E i) (h i) (hom i) hr (hind i) j l m h1 h2 h3 h4
        h5
    obtain ⟨k, hk, hmax⟩ : ∃ k, good k ∧ ¬ good (k + 1) := by
      by_contra hcon
      push Not at hcon
      have : ∀ k, good k := fun k => Nat.rec h0 (fun n hn => hcon n hn) k
      have := hbd _ (this (matchingBound r (tsize s) + 1))
      omega
    have hkB := hbd k hk
    obtain ⟨l, m, h1, h2, h3, h4, h5, h6⟩ := hk
    refine ⟨(univ.image fun a => C (h i (.inl (l a)))) ∪ univ.image fun a => C (h i (.inr (m a))),
      ?_, ?_⟩
    · refine (card_union_le _ _).trans ?_
      have e1 : #(univ.image fun a => C (h i (.inl (l a)))) ≤ k := card_image_le.trans (by simp)
      have e2 : #(univ.image fun a => C (h i (.inr (m a)))) ≤ k := card_image_le.trans (by simp)
      omega
    · intro p q hpq hp hq
      by_contra hcon
      simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at hcon
      obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hcon
      apply hmax
      refine ⟨Fin.cons p l, Fin.cons q m, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a; refine Fin.cases ?_ (fun a => ?_) a
        · simpa using hpq
        · simpa using h1 a
      · intro a; refine Fin.cases ?_ (fun a => ?_) a
        · simpa using hp
        · simpa using h2 a
      · intro a; refine Fin.cases ?_ (fun a => ?_) a
        · simpa using hq
        · simpa using h3 a
      · intro a b
        refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
        · simp
        · intro hh; exact absurd (by simpa using hh.symm) (c1 b)
        · intro hh; exact absurd (by simpa using hh) (c1 a)
        · intro hh; exact congrArg Fin.succ (h4 (by simpa using hh))
      · intro a b
        refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
        · simp
        · intro hh; exact absurd (by simpa using hh.symm) (c4 b)
        · intro hh; exact absurd (by simpa using hh) (c4 a)
        · intro hh; exact congrArg Fin.succ (h5 (by simpa using hh))
      · intro a b
        refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
        · simpa using C.valid (hom i p q hpq)
        · intro hh; exact absurd (by simpa using hh.symm) (c2 b)
        · intro hh; exact absurd (by simpa using hh) (c3 a)
        · simpa using h6 a b
  choose mark h1 h2 using key
  refine ⟨mark, h1, ?_⟩
  rintro i u v - hfuv ⟨p, q, hpq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h2 i _ p q hpq rfl hfuv.symm
  · exact (h2 i _ p q hpq hfuv.symm rfl).symm

lemma pieces_core {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hχ : G.chromaticNumber = s) (hs : 2 ≤ s) (C : G.Coloring (Fin s))
    {T : Fin s → Fin s → Prop} (hT : ∀ a b, a ≠ b → (T b a ↔ ¬ T a b)) (hgood : GoodTournament T)
    {ι : Type*} [Fintype ι] {P Q : ι → Type*} {E : ∀ i, P i → Q i → Prop}
    {h : ∀ i, P i ⊕ Q i → V} {w : ι → ℝ} {D : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hcover : IsFractionalPieceCover G E h w D r)
    {q : ℕ} {f : V → Fin q} (hf : (orientBy C T hT).AvoidsMonoC4 f) :
    (s : ℝ) / L s ⌈4 * D * matchingBound r (tsize s)⌉₊ ≤ q := by
  obtain ⟨mark, hm, hm'⟩ := exists_piece_marks hs C hT hgood hf E h hcover.hom hr
    hcover.induced_le
  have := le_of_marks hχ (by omega) C f w hcover.nonneg (fun i => InPiece (h i))
    (fun i => PieceCovers (E i) (h i)) (fun _ _ _ ⟨p, q, h, h'⟩ => ⟨p, q, h, h'.symm⟩)
    (fun _ _ _ ⟨_, _, _, h'⟩ => h'.elim (fun h => ⟨_, h.1⟩) fun h => ⟨_, h.2⟩)
    hcover.one_le_edge hcover.vertex_le mark _ hm hm'
  rw [show 2 * D * ((2 * matchingBound r (tsize s) : ℕ) : ℝ) =
    4 * D * matchingBound r (tsize s) by push_cast; ring] at this
  exact div_L_le (by omega) this

/-- **Theorem 2 of `recursive/covers.md`**, for homomorphic images of bipartite graphs of bounded
induced matching number. -/
theorem bounded_induced_matching_cover_bound {V : Type*} (G : SimpleGraph V) {s : ℕ}
    (hχ : G.chromaticNumber = s) (hs : 2 ≤ s) {ι : Type*} [Fintype ι] {P Q : ι → Type*}
    (E : ∀ i, P i → Q i → Prop) (h : ∀ i, P i ⊕ Q i → V) (w : ι → ℝ) (D : ℝ) (r : ℕ)
    (hr : 1 ≤ r) (hcover : IsFractionalPieceCover G E h w D r) :
    ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
      (s : ℝ) / L s ⌈4 * D * matchingBound r (tsize s)⌉₊ ≤ q := by
  obtain ⟨C⟩ := exists_coloring hχ
  obtain ⟨T, hT, hgood⟩ := exists_tournament hs
  exact ⟨orientBy C T hT, fun q f hf => pieces_core hχ hs C hT hgood hr hcover hf⟩

/-- **Theorem 2 for bipartite subgraphs.** The pieces are bipartite subgraphs with sides `A i`,
`B i` and edge relation `E i`, each of induced matching number at most `r`. -/
theorem bipartite_subgraph_cover_bound {V : Type*} (G : SimpleGraph V) {s : ℕ}
    (hχ : G.chromaticNumber = s) (hs : 2 ≤ s) {ι : Type*} [Fintype ι] (A B : ι → Set V)
    (E : ∀ i, A i → B i → Prop) (w : ι → ℝ) (D : ℝ) (r : ℕ) (hr : 1 ≤ r) (hw : ∀ i, 0 ≤ w i)
    (hE : ∀ i a b, E i a b → G.Adj a b)
    (hedge : ∀ u v, G.Adj u v → 1 ≤ ∑ i with ∃ a b, E i a b ∧
      ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)), w i)
    (hload : ∀ v, ∑ i with InBiclique (A i) (B i) v, w i ≤ D)
    (hind : ∀ i, ¬ HasInducedMatching (E i) (r + 1)) :
    ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
      (s : ℝ) / L s ⌈4 * D * matchingBound r (tsize s)⌉₊ ≤ q := by
  refine bounded_induced_matching_cover_bound G hχ hs E
    (fun i => Sum.elim Subtype.val Subtype.val) w D r hr ⟨hw, hE, hedge, fun v => ?_, hind⟩
  refine le_trans (le_of_eq (sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl)) (hload v)
  constructor
  · rintro ⟨a | b, rfl⟩
    · exact Or.inl a.2
    · exact Or.inr b.2
  · rintro (h | h)
    · exact ⟨.inl ⟨v, h⟩, rfl⟩
    · exact ⟨.inr ⟨v, h⟩, rfl⟩

/-- One orientation, chosen before any cover, satisfies both cover theorems. -/
theorem exists_uniform_orientation.{u, v, a, b, c} {V : Type u} (G : SimpleGraph V) {s : ℕ}
    (hχ : G.chromaticNumber = s) (hs : 2 ≤ s) :
    ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
      (∀ (ι : Type v) [Fintype ι] (A B : ι → Set V) (w : ι → ℝ) (D : ℝ),
        IsFractionalBicliqueCover G A B w D →
        (s : ℝ) / L s ⌈2 * D * (tsize s - 1)⌉₊ ≤ q) ∧
      (∀ (ι : Type a) [Fintype ι] (P : ι → Type b) (Q : ι → Type c)
        (E : ∀ i, P i → Q i → Prop) (h : ∀ i, P i ⊕ Q i → V) (w : ι → ℝ) (D : ℝ) (r : ℕ), 1 ≤ r →
        IsFractionalPieceCover G E h w D r →
        (s : ℝ) / L s ⌈4 * D * matchingBound r (tsize s)⌉₊ ≤ q) := by
  obtain ⟨C⟩ := exists_coloring hχ
  obtain ⟨T, hT, hgood⟩ := exists_tournament hs
  exact ⟨orientBy C T hT, fun q f hf => ⟨fun ι _ A B w D hc => fractional_core hχ hs C hT hgood hc
    hf, fun ι _ P Q E h w D r hr hc => pieces_core hχ hs C hT hgood hr hc hf⟩⟩

/-- The nonzero pattern of a matrix of rank at most `r` has no induced matching with `r + 1`
edges. -/
theorem not_hasInducedMatching_of_rank_le {K P Q : Type*} [Field K] [Fintype Q]
    (M : Matrix P Q K) {r : ℕ} (hM : M.rank ≤ r) :
    ¬ HasInducedMatching (fun p q => M p q ≠ 0) (r + 1) := by
  rintro ⟨l, m, h⟩
  have h1 : M.submatrix l m = Matrix.diagonal fun i => M (l i) (m i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.submatrix_apply]
      by_contra hne
      exact hij ((h i j).1 hne)
  have h2 := M.rank_submatrix_le l m
  have h3 : (M.submatrix l m).rank = r + 1 := by
    rw [Matrix.rank_of_isUnit, Fintype.card_fin]
    rw [h1, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.2 fun i _ => (h i i).2 rfl
  omega

/-- **Theorem 2 for matrices of rank at most `r`.** The edges of each piece are the nonzero
entries of a matrix of rank at most `r` over a field. -/
theorem low_rank_cover_bound {V : Type*} (G : SimpleGraph V) {s : ℕ}
    (hχ : G.chromaticNumber = s) (hs : 2 ≤ s) {ι : Type*} [Fintype ι] {P Q : ι → Type*}
    [∀ i, Fintype (Q i)] {K : ι → Type*} [∀ i, Field (K i)] (M : ∀ i, Matrix (P i) (Q i) (K i))
    (h : ∀ i, P i ⊕ Q i → V) (w : ι → ℝ) (D : ℝ) (r : ℕ) (hr : 1 ≤ r) (hw : ∀ i, 0 ≤ w i)
    (hrank : ∀ i, (M i).rank ≤ r)
    (hom : ∀ i p q, M i p q ≠ 0 → G.Adj (h i (.inl p)) (h i (.inr q)))
    (hedge : ∀ u v, G.Adj u v →
      1 ≤ ∑ i with PieceCovers (fun p q => M i p q ≠ 0) (h i) u v, w i)
    (hload : ∀ v, ∑ i with InPiece (h i) v, w i ≤ D) :
    ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
      (s : ℝ) / L s ⌈4 * D * matchingBound r (tsize s)⌉₊ ≤ q :=
  bounded_induced_matching_cover_bound G hχ hs (fun i p q => M i p q ≠ 0) h w D r hr
    ⟨hw, hom, hedge, hload, fun i => not_hasInducedMatching_of_rank_le (M i) (hrank i)⟩

/-! ## Asymptotic forms -/

lemma one_le_log {s : ℕ} (hs : 2 ≤ s) : 1 ≤ Real.log (2 * s) := by
  have h2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h : Real.log 4 ≤ Real.log (2 * s) := Real.log_le_log (by norm_num) (by linarith)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9]

lemma tsize_le {s : ℕ} (hs : 2 ≤ s) : (tsize s : ℝ) ≤ 13 * Real.log (2 * s) := by
  have hx := one_le_log hs
  have hl := Real.log_two_gt_d9
  have h1 : Real.logb 2 (2 * s) ≤ 3 / 2 * Real.log (2 * s) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have h0 : 0 ≤ Real.logb 2 (2 * s) := by
    rw [Real.logb]; exact div_nonneg (by linarith) (by linarith)
  have := Nat.ceil_lt_add_one (show 0 ≤ 8 * Real.logb 2 (2 * s) by linarith)
  unfold tsize
  linarith

lemma L_le {s b : ℕ} (hs : 2 ≤ s) {Y : ℝ} (hY : 1 ≤ Y) (hb : (b + 1 : ℝ) ≤ Y) :
    (L s b : ℝ) ≤ 7 * Y ^ 2 * Real.log (2 * s) := by
  have hx := one_le_log hs
  set x := Real.log (2 * s)
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hb0 : (0 : ℝ) < b + 1 := by positivity
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ Real.exp 1 * (b + 1) * ((b + 1) * x + 1) by positivity)
  have h2 : Real.exp 1 * (b + 1) * ((b + 1) * x + 1) ≤ 3 * Y * (Y * x + 1) := by gcongr
  have h3 : 1 ≤ Y * x := by nlinarith
  have h4 : 3 * Y * (Y * x + 1) ≤ 3 * Y * (Y * x + Y * x) := by gcongr
  have h5 : 1 ≤ Y ^ 2 * x := by nlinarith
  unfold L
  nlinarith

lemma div_le_div_L {s b : ℕ} (hs : 2 ≤ s) {Z : ℝ} (hZ : (L s b : ℝ) ≤ Z) :
    (s : ℝ) / Z ≤ s / L s b := by
  have : (0 : ℝ) < L s b := by exact_mod_cast one_le_L (by omega) b
  gcongr

lemma fractional_asymptotic {s : ℕ} (hs : 2 ≤ s) {D : ℝ} (hD : 1 ≤ D) :
    1 / 4732 * s / (D ^ 2 * Real.log (2 * s) ^ 3) ≤ s / L s ⌈2 * D * (tsize s - 1)⌉₊ := by
  have hx := one_le_log hs
  have ht := tsize_le hs
  have ht1 : (1 : ℝ) ≤ tsize s := by exact_mod_cast tsize_pos hs
  set x := Real.log (2 * s)
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * D * ((tsize s : ℝ) - 1) by
    have : 0 ≤ (tsize s : ℝ) - 1 := by linarith
    positivity)
  have h2 : ((⌈2 * D * ((tsize s : ℝ) - 1)⌉₊ : ℝ) + 1) ≤ 26 * D * x := by nlinarith
  have h3 : _ ≤ 7 * _ * x := L_le hs (by nlinarith) h2
  refine le_trans (le_of_eq ?_) (div_le_div_L hs h3)
  have : x ≠ 0 := by linarith
  have : D ≠ 0 := by linarith
  field_simp
  ring

/-- **Theorem 1, displayed consequence**: `c s / (D² (ln 2s)³)` with an absolute constant. -/
theorem fractional_biclique_cover_bound_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} (G : SimpleGraph V) {s : ℕ}, G.chromaticNumber = s → 2 ≤ s →
      ∀ {ι : Type*} [Fintype ι] (A B : ι → Set V) (w : ι → ℝ) (D : ℝ), 1 ≤ D →
        IsFractionalBicliqueCover G A B w D →
        ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
          c * s / (D ^ 2 * Real.log (2 * s) ^ 3) ≤ q := by
  refine ⟨1 / 4732, by norm_num, fun G s hχ hs ι _ A B w D hD hc => ?_⟩
  obtain ⟨O, hO⟩ := fractional_biclique_cover_bound G hχ hs A B w D hc
  exact ⟨O, fun q f hf => (fractional_asymptotic hs hD).trans (hO q f hf)⟩

/-- **Integral covers, displayed consequence**: `c s / (d² (ln 2s)³)`. -/
theorem local_biclique_cover_bound_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} (G : SimpleGraph V) {s : ℕ}, G.chromaticNumber = s → 2 ≤ s →
      ∀ {ι : Type*} [Fintype ι] (A B : ι → Set V) (d : ℕ), 1 ≤ d →
        IsLocalBicliqueCover G A B d →
        ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
          c * s / ((d : ℝ) ^ 2 * Real.log (2 * s) ^ 3) ≤ q := by
  refine ⟨1 / 1183, by norm_num, fun G s hχ hs ι _ A B d hd hc => ?_⟩
  obtain ⟨O, hO⟩ := local_biclique_cover_bound G hχ hs A B d hc
  refine ⟨O, fun q f hf => le_trans ?_ (hO q f hf)⟩
  have hx := one_le_log hs
  have ht := tsize_le hs
  have ht1 := tsize_pos hs
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set x := Real.log (2 * s)
  have h1 : d * (tsize s - 1) + 1 ≤ d * tsize s := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ht1
    rw [ht, Nat.add_sub_cancel_left]; nlinarith
  have h2 : (((d * (tsize s - 1) : ℕ) : ℝ) + 1) ≤ 13 * d * x := by
    calc (((d * (tsize s - 1) : ℕ) : ℝ) + 1) ≤ d * tsize s := by exact_mod_cast h1
      _ ≤ _ := by nlinarith
  have h3 : _ ≤ 7 * _ * x := L_le hs (by nlinarith) h2
  refine le_trans (le_of_eq ?_) (div_le_div_L hs h3)
  have : x ≠ 0 := by linarith
  have : (d : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma matchingBound_le (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    matchingBound r t ≤ (r + 1) * (4 * r * t) ^ (r + 1) := by
  have hn : 1 ≤ 4 * r * t := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold matchingBound
  calc 4 * r * t * ∑ i ∈ Iic r, (4 * r * t).choose i
      ≤ 4 * r * t * ∑ _i ∈ Iic r, (4 * r * t) ^ r := by
        gcongr with i hi
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn (mem_Iic.1 hi))
    _ = _ := by rw [sum_const, Nat.card_Iic, smul_eq_mul]; ring

lemma one_le_matchingBound {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) : 1 ≤ matchingBound r t := by
  unfold matchingBound
  have : 1 ≤ ∑ i ∈ Iic r, (4 * r * t).choose i := by
    calc 1 = (4 * r * t).choose 0 := by simp
      _ ≤ _ := single_le_sum (f := fun i => (4 * r * t).choose i) (fun _ _ => Nat.zero_le _)
          (mem_Iic.2 (Nat.zero_le r))
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- **Theorem 2, displayed consequence**: for fixed `D` and `r` the bound is at least a positive
constant times `s / (ln 2s)^(2r+3)`. -/
theorem bounded_induced_matching_cover_bound_asymptotic (D : ℝ) (hD : 1 ≤ D) (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} (G : SimpleGraph V) {s : ℕ}, G.chromaticNumber = s → 2 ≤ s →
      ∀ {ι : Type*} [Fintype ι] {P Q : ι → Type*} (E : ∀ i, P i → Q i → Prop)
        (h : ∀ i, P i ⊕ Q i → V) (w : ι → ℝ), IsFractionalPieceCover G E h w D r →
        ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
          c * s / Real.log (2 * s) ^ (2 * r + 3) ≤ q := by
  set a : ℝ := 6 * D * ((r + 1) * (4 * r * 13) ^ (r + 1)) with ha
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) ≤ (4 * r * 13) ^ (r + 1) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ ((r : ℝ) + 1) * (4 * r * 13) ^ (r + 1) := by nlinarith
    nlinarith
  refine ⟨1 / (7 * a ^ 2), by positivity, fun G s hχ hs ι _ P Q E h w hc => ?_⟩
  obtain ⟨O, hO⟩ := bounded_induced_matching_cover_bound G hχ hs E h w D r hr hc
  refine ⟨O, fun q f hf => le_trans ?_ (hO q f hf)⟩
  have hx := one_le_log hs
  have ht := tsize_le hs
  have hB : (matchingBound r (tsize s) : ℝ) ≤ (r + 1) * (4 * r * tsize s) ^ (r + 1) := by
    exact_mod_cast matchingBound_le r (tsize s) hr (tsize_pos hs)
  have hB1 : (1 : ℝ) ≤ matchingBound r (tsize s) := by
    exact_mod_cast one_le_matchingBound hr (tsize_pos hs)
  set x := Real.log (2 * s)
  set B : ℝ := ((matchingBound r (tsize s) : ℕ) : ℝ)
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * D * B by positivity)
  have h2 : ((⌈4 * D * B⌉₊ : ℝ) + 1) ≤ a * x ^ (r + 1) := by
    calc ((⌈4 * D * B⌉₊ : ℝ) + 1) ≤ 6 * D * B := by nlinarith
      _ ≤ 6 * D * ((r + 1) * (4 * r * (13 * x)) ^ (r + 1)) := by
          gcongr
          exact hB.trans (by gcongr)
      _ = _ := by rw [ha, show 4 * (r : ℝ) * (13 * x) = 4 * r * 13 * x by ring, mul_pow]; ring
  have hx1 : 1 ≤ x ^ (r + 1) := one_le_pow₀ hx
  have h3 := L_le hs (by nlinarith) h2
  refine le_trans (le_of_eq ?_) (div_le_div_L hs h3)
  rw [show 7 * (a * x ^ (r + 1)) ^ 2 * Real.log (2 * s) = 7 * a ^ 2 * x ^ (2 * r + 3) by ring]
  have : x ≠ 0 := by linarith
  have : a ≠ 0 := by linarith
  field_simp

/-! ## Set-defined graphs -/

section SetDefined

variable {d : ℕ} {A V : Type*} (x : V → Fin d → A) (G : SimpleGraph V)

/-- The specification `l` of the participating left coordinates comes from an adjacent pair with
cross-equality pattern `π`. -/
def Realised (π : Fin d → Fin d → Prop) (l : Fin d → Option A) : Prop :=
  ∃ u v, G.Adj u v ∧ (∀ i j, π i j ↔ x u i = x v j) ∧
    ∀ i, l i = if ∃ j, π i j then some (x u i) else none

/-- Index of a piece: a pattern, a specification and a red/blue split of the values. -/
abbrev PieceIndex (d : ℕ) (A : Type*) : Type _ :=
  (Fin d → Fin d → Prop) × (Fin d → Option A) × (A → Bool)

noncomputable instance pieceIndexFintype [Fintype A] : Fintype (PieceIndex d A) :=
  inferInstance

/-- Left side of a piece. -/
def leftSide (c : PieceIndex d A) : Set V :=
  {u | Realised x G c.1 c.2.1 ∧ ∀ i, ((∃ j, c.1 i j) → c.2.1 i = some (x u i)) ∧
    ((¬ ∃ j, c.1 i j) → (∀ k, c.2.1 k ≠ some (x u i)) ∧ c.2.2 (x u i) = true)}

/-- Right side of a piece. -/
def rightSide (c : PieceIndex d A) : Set V :=
  {v | Realised x G c.1 c.2.1 ∧ ∀ j, (∀ i, c.1 i j → c.2.1 i = some (x v j)) ∧
    ((¬ ∃ i, c.1 i j) → (∀ k, c.2.1 k ≠ some (x v j)) ∧ c.2.2 (x v j) = false)}

/-- The vertex load `2^(d²+1) 4^d`. -/
def setDefinedLoad (d : ℕ) : ℝ := 2 ^ (d ^ 2 + 1) * 4 ^ d

variable {x G}

lemma sides_complete {φ : (Fin d → Fin d → Prop) → Prop} (hx : Function.Injective x)
    (hG : ∀ u v, u ≠ v → (G.Adj u v ↔ φ fun i j => x u i = x v j)) (c : PieceIndex d A)
    {u v : V} (hu : u ∈ leftSide x G c) (hv : v ∈ rightSide x G c) : G.Adj u v := by
  obtain ⟨⟨u₀, v₀, hadj, hπ, hl⟩, hu⟩ := hu
  obtain ⟨-, hv⟩ := hv
  have key : ∀ i j, c.1 i j ↔ x u i = x v j := by
    intro i j
    constructor
    · intro h
      have h1 := (hu i).1 ⟨j, h⟩
      have h2 := (hv j).1 i h
      exact Option.some_injective _ (h1.symm.trans h2)
    · intro h
      by_cases hi : ∃ j', c.1 i j'
      · by_cases hj : ∃ i', c.1 i' j
        · obtain ⟨i', hi'⟩ := hj
          have h1 := (hu i).1 hi
          have h2 := (hv j).1 i' hi'
          rw [hl, ite_eq_left hi] at h1
          rw [hl, ite_eq_left ⟨j, hi'⟩] at h2
          have h3 : x u₀ i = x u₀ i' := by
            rw [Option.some_injective _ h1, h, Option.some_injective _ h2]
          rw [hπ, h3]
          exact (hπ _ _).1 hi'
        · exact absurd (((hu i).1 hi).trans (congrArg some h)) (((hv j).2 hj).1 i)
      · by_cases hj : ∃ i', c.1 i' j
        · obtain ⟨i', hi'⟩ := hj
          exact absurd (((hv j).1 i' hi').trans (congrArg some h.symm)) (((hu i).2 hi).1 i')
        · have h1 := ((hu i).2 hi).2
          have h2 := ((hv j).2 hj).2
          rw [h, h2] at h1
          exact absurd h1 (by simp)
  have hpat : (fun i j => x u i = x v j) = fun i j => x u₀ i = x v₀ j := by
    funext i j
    exact propext ((key i j).symm.trans (hπ i j))
  have hne : u ≠ v := by
    rintro rfl
    apply hadj.ne
    apply hx
    funext i
    exact (iff_of_eq (congrFun (congrFun hpat i) i)).1 rfl
  rw [hG u v hne, hpat]
  exact (hG u₀ v₀ hadj.ne).1 hadj

lemma left_unique {c c' : PieceIndex d A} {u : V} (h : u ∈ leftSide x G c)
    (h' : u ∈ leftSide x G c') (h1 : c.1 = c'.1) : c.2.1 = c'.2.1 := by
  obtain ⟨⟨_, _, _, _, hl⟩, hu⟩ := h
  obtain ⟨⟨_, _, _, _, hl'⟩, hu'⟩ := h'
  funext i
  by_cases hi : ∃ j, c.1 i j
  · rw [(hu i).1 hi, (hu' i).1 (h1 ▸ hi)]
  · rw [hl, hl', ite_eq_right hi, ite_eq_right (h1 ▸ hi)]

lemma right_unique {c c' : PieceIndex d A} {u : V} (h : u ∈ rightSide x G c)
    (h' : u ∈ rightSide x G c') (h1 : c.1 = c'.1) : c.2.1 = c'.2.1 := by
  obtain ⟨⟨_, _, _, _, hl⟩, hu⟩ := h
  obtain ⟨⟨_, _, _, _, hl'⟩, hu'⟩ := h'
  funext i
  by_cases hi : ∃ j, c.1 i j
  · obtain ⟨j, hj⟩ := hi
    rw [(hu j).1 i hj, (hu' j).1 i (h1 ▸ hj)]
  · rw [hl, hl', ite_eq_right hi, ite_eq_right (h1 ▸ hi)]

variable [Fintype A]

lemma card_side_le (S : Set (PieceIndex d A))
    (hS : ∀ c ∈ S, ∀ c' ∈ S, c.1 = c'.1 → c.2.1 = c'.2.1) :
    #{c | c ∈ S} ≤ 2 ^ d ^ 2 * 2 ^ Fintype.card A := by
  have : #{c | c ∈ S} ≤ #(univ : Finset ((Fin d → Fin d → Prop) × (A → Bool))) := by
    refine card_le_card_of_injOn (fun c => (c.1, c.2.2)) (fun _ _ => by simp) ?_
    intro c hc c' hc' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (hS c (by simpa using hc) c' (by simpa using hc') h.1) h.2)
  refine this.trans (le_of_eq ?_)
  simp [← pow_mul, sq]

/-- Colour splits separating the values of two tuples outside a set of common values. -/
lemma card_splits (a b : Fin d → A) (I J : Fin d → Prop)
    (hab : ∀ i j, ¬ I i → ¬ J j → a i ≠ b j) :
    2 ^ Fintype.card A ≤ 4 ^ d * #{ε : A → Bool | (∀ i, ¬ I i → ε (a i) = true) ∧
      ∀ j, ¬ J j → ε (b j) = false} := by
  set S : Finset (A → Bool) := {ε | (∀ i, ¬ I i → ε (a i) = true) ∧ ∀ j, ¬ J j → ε (b j) = false}
    with hS
  have : #(univ : Finset (A → Bool)) ≤
      #((univ : Finset ((Fin d → Bool) × (Fin d → Bool))) ×ˢ S) := by
    refine card_le_card_of_injOn (fun ε => ((ε ∘ a, ε ∘ b), fun y =>
      if ∃ i, ¬ I i ∧ a i = y then true else if ∃ j, ¬ J j ∧ b j = y then false else ε y)) ?_ ?_
    · intro ε _
      rw [mem_coe, mem_product]
      refine ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, fun i hi => ?_, fun j hj => ?_⟩⟩
      · exact ite_eq_left ⟨i, hi, rfl⟩
      · dsimp only
        rw [ite_eq_right (by rintro ⟨i, hi, h⟩; exact hab i j hi hj h), ite_eq_left ⟨j, hj, rfl⟩]
    · intro ε _ ε' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      funext y
      by_cases ha : ∃ i, ¬ I i ∧ a i = y
      · obtain ⟨i, -, rfl⟩ := ha
        exact congrFun h1 i
      by_cases hb : ∃ j, ¬ J j ∧ b j = y
      · obtain ⟨j, -, rfl⟩ := hb
        exact congrFun h2 j
      · simpa [ha, hb] using congrFun h3 y
  rw [card_product] at this
  refine le_trans (le_of_eq (by simp)) (this.trans (le_of_eq ?_))
  congr 1
  simp [← mul_pow]

/-- The fractional local biclique cover of a set-defined graph. -/
theorem setDefined_cover {φ : (Fin d → Fin d → Prop) → Prop} (hx : Function.Injective x)
    (hG : ∀ u v, u ≠ v → (G.Adj u v ↔ φ fun i j => x u i = x v j)) :
    IsFractionalBicliqueCover G (leftSide x G) (rightSide x G)
      (fun _ => 4 ^ d / 2 ^ Fintype.card A) (setDefinedLoad d) where
  nonneg _ := by positivity
  complete c u hu v hv := sides_complete hx hG c hu hv
  one_le_edge u v huv := by
    let π : Fin d → Fin d → Prop := fun i j => x u i = x v j
    let l : Fin d → Option A := fun i => if ∃ j, π i j then some (x u i) else none
    have hreal : Realised x G π l := ⟨u, v, huv, fun _ _ => Iff.rfl, fun _ => rfl⟩
    have h1 := card_splits (x u) (x v) (fun i => ∃ j, π i j) (fun j => ∃ i, π i j)
      (fun i j hi _ h => hi ⟨j, h⟩)
    have h2 : #{ε : A → Bool | (∀ i, (¬ ∃ j, π i j) → ε (x u i) = true) ∧
        ∀ j, (¬ ∃ i, π i j) → ε (x v j) = false} ≤
        #{c : PieceIndex d A | Covers (leftSide x G c) (rightSide x G c) u v} := by
      refine card_le_card_of_injOn (fun ε => (π, l, ε)) ?_ (fun ε _ ε' _ h => by simpa using h)
      intro ε hε
      replace hε := (mem_filter.1 (mem_coe.1 hε)).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, Or.inl ⟨⟨hreal, fun i =>
        ⟨fun hi => ite_eq_left hi, fun hi => ⟨fun k hk => ?_, hε.1 i hi⟩⟩⟩,
        ⟨hreal, fun j => ⟨fun i hi => ?_, fun hj => ⟨fun k hk => ?_, hε.2 j hj⟩⟩⟩⟩⟩)
      · simp only [l] at hk
        split_ifs at hk with h
        obtain ⟨j, hj⟩ := h
        exact hi ⟨j, (Option.some_injective _ hk).symm.trans hj⟩
      · exact (ite_eq_left ⟨j, hi⟩).trans (congrArg some hi)
      · simp only [l] at hk
        split_ifs at hk with h
        exact hj ⟨k, Option.some_injective _ hk⟩
    rw [sum_const, nsmul_eq_mul, mul_div_assoc', le_div_iff₀ (by positivity), one_mul, mul_comm]
    have h3 := (h1.trans (le_of_eq (by congr!))).trans (Nat.mul_le_mul_left (4 ^ d) h2)
    have h4 : (2 : ℝ) ^ Fintype.card A ≤ 4 ^ d *
        #{c : PieceIndex d A | Covers (leftSide x G c) (rightSide x G c) u v} := by
      exact_mod_cast h3
    convert h4
  vertex_le v := by
    have h1 := card_side_le {c : PieceIndex d A | v ∈ leftSide x G c}
      (fun c hc c' hc' h => left_unique hc hc' h)
    have h2 := card_side_le {c : PieceIndex d A | v ∈ rightSide x G c}
      (fun c hc c' hc' h => right_unique hc hc' h)
    have h3 : #{c : PieceIndex d A | InBiclique (leftSide x G c) (rightSide x G c) v} ≤
        2 * (2 ^ d ^ 2 * 2 ^ Fintype.card A) := by
      calc _ ≤ #(({c | c ∈ {c : PieceIndex d A | v ∈ leftSide x G c}} : Finset _) ∪
            ({c | c ∈ {c : PieceIndex d A | v ∈ rightSide x G c}} : Finset _)) := by
            refine card_le_card fun c hc => ?_
            rcases (mem_filter.1 hc).2 with h | h
            · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
            · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
        _ ≤ _ := (card_union_le _ _).trans (by omega)
    rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    calc _ ≤ ((2 * (2 ^ d ^ 2 * 2 ^ Fintype.card A) : ℕ) : ℝ) * 4 ^ d := by
          gcongr
      _ = _ := by unfold setDefinedLoad; push_cast; ring

end SetDefined

/-- **Set-defined graphs.** Fix the dimension `d`. For some `c_d > 0`, every finite graph whose
vertices carry distinct `d`-tuples and whose adjacency is a Boolean test `φ` of the `d²`
cross-equalities `x_i = y_j` has an orientation in which every partition without a monochromatic
directed four-cycle has at least `c_d s / (ln 2s)³` classes, where `s = χ(G) ≥ 2`. -/
theorem set_defined_orientation_bound (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : (Fin d → Fin d → Prop) → Prop) {A V : Type*} [Fintype V]
      (x : V → Fin d → A), Function.Injective x →
      ∀ G : SimpleGraph V, (∀ u v, u ≠ v → (G.Adj u v ↔ φ fun i j => x u i = x v j)) →
      ∀ s : ℕ, G.chromaticNumber = s → 2 ≤ s →
        ∃ O : Orientation G, ∀ (q : ℕ) (f : V → Fin q), O.AvoidsMonoC4 f →
          c * s / Real.log (2 * s) ^ 3 ≤ q := by
  have hD : 1 ≤ setDefinedLoad d := by
    have h1 : (1 : ℝ) ≤ 2 ^ (d ^ 2 + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    unfold setDefinedLoad
    nlinarith
  refine ⟨1 / 4732 / setDefinedLoad d ^ 2, by positivity, ?_⟩
  intro φ A V _ x hx G hG s hχ hs
  let rep : A → Option (V × Fin d) := fun a =>
    if h : ∃ p : V × Fin d, x p.1 p.2 = a then some h.choose else none
  have hrep : ∀ u v i j, rep (x u i) = rep (x v j) ↔ x u i = x v j := by
    intro u v i j
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h1 : ∃ p : V × Fin d, x p.1 p.2 = x u i := ⟨(u, i), rfl⟩
    have h2 : ∃ p : V × Fin d, x p.1 p.2 = x v j := ⟨(v, j), rfl⟩
    simp only [rep, h1, h2, dite_true] at h
    rw [← h1.choose_spec, ← h2.choose_spec, Option.some_injective _ h]
  have hx' : Function.Injective fun v i => rep (x v i) := by
    intro u v h
    apply hx
    funext i
    exact (hrep _ _ _ _).1 (congrFun h i)
  have hG' : ∀ u v, u ≠ v → (G.Adj u v ↔ φ fun i j => rep (x u i) = rep (x v j)) := by
    intro u v huv
    simp only [hrep]
    exact hG u v huv
  obtain ⟨O, hO⟩ := fractional_biclique_cover_bound G hχ hs _ _ _ _ (setDefined_cover hx' hG')
  refine ⟨O, fun q f hf => le_trans (le_of_eq ?_) ((fractional_asymptotic hs hD).trans (hO q f hf))⟩
  have : setDefinedLoad d ≠ 0 := by linarith
  field_simp

/-! ## Dichromatic numbers -/

/-- A colouring whose colour classes induce no directed cycle. -/
def Orientation.IsDicolouring {V κ : Type*} {G : SimpleGraph V} (O : Orientation G)
    (f : V → κ) : Prop :=
  ∀ v, ¬ Relation.TransGen (fun a b => O.arc a b ∧ f a = f b) v v

lemma Orientation.IsDicolouring.avoidsMonoC4 {V κ : Type*} {G : SimpleGraph V}
    {O : Orientation G} {f : V → κ} (h : O.IsDicolouring f) : O.AvoidsMonoC4 f := by
  rintro ⟨a, b, c, d, -, hab, hbc, hcd, hda, h1, h2, h3⟩
  exact h a ((((Relation.TransGen.single ⟨hab, h1⟩).tail ⟨hbc, h2⟩).tail ⟨hcd, h3⟩).tail
    ⟨hda, (h1.trans (h2.trans h3)).symm⟩)

/-- The dichromatic number of an orientation. -/
noncomputable def Orientation.dichromaticNumber {V : Type*} {G : SimpleGraph V}
    (O : Orientation G) : ℕ :=
  sInf {q | ∃ f : V → Fin q, O.IsDicolouring f}

/-- The maximum dichromatic number `δ(G)` over all orientations of a finite graph. -/
noncomputable def maxDichromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup (Set.range fun O : Orientation G => O.dichromaticNumber)

lemma Orientation.isDicolouring_of_injective {V κ : Type*} {G : SimpleGraph V}
    (O : Orientation G) {f : V → κ} (hf : Function.Injective f) : O.IsDicolouring f := by
  intro v h
  obtain ⟨w, hw, -⟩ := Relation.TransGen.head'_iff.1 h
  exact (O.adj_of_arc hw.1).ne (hf hw.2)

lemma Orientation.exists_dicolouring {V : Type*} [Fintype V] {G : SimpleGraph V}
    (O : Orientation G) : ∃ f : V → Fin O.dichromaticNumber, O.IsDicolouring f :=
  Nat.sInf_mem (s := {q | ∃ f : V → Fin q, O.IsDicolouring f})
    ⟨Fintype.card V, _, O.isDicolouring_of_injective (Fintype.equivFin V).injective⟩

lemma Orientation.dichromaticNumber_le_max {V : Type*} [Fintype V] {G : SimpleGraph V}
    (O : Orientation G) : O.dichromaticNumber ≤ maxDichromaticNumber G := by
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨O, rfl⟩
  rintro _ ⟨O', rfl⟩
  exact Nat.sInf_le ⟨_, O'.isDicolouring_of_injective (Fintype.equivFin V).injective⟩

/-- The set-defined bound for the maximum dichromatic number over orientations. -/
theorem set_defined_maxDichromaticNumber_bound (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (φ : (Fin d → Fin d → Prop) → Prop) {A V : Type*} [Fintype V]
      (x : V → Fin d → A), Function.Injective x →
      ∀ G : SimpleGraph V, (∀ u v, u ≠ v → (G.Adj u v ↔ φ fun i j => x u i = x v j)) →
      ∀ s : ℕ, G.chromaticNumber = s → 2 ≤ s →
        c * s / Real.log (2 * s) ^ 3 ≤ maxDichromaticNumber G := by
  obtain ⟨c, hc, h⟩ := set_defined_orientation_bound d
  refine ⟨c, hc, fun φ {A V} _ x hx G hG s hχ hs => ?_⟩
  obtain ⟨O, hO⟩ := h φ x hx G hG s hχ hs
  obtain ⟨f, hf⟩ := O.exists_dicolouring
  exact (hO _ f hf.avoidsMonoC4).trans (by exact_mod_cast O.dichromaticNumber_le_max)

/-! ## Uniform random orientations by finite counting -/

/-- No directed cycle. -/
def Acyc {V : Type*} (r : V → V → Prop) : Prop := ∀ v, ¬ Relation.TransGen r v v

lemma Acyc.mono {V : Type*} {r r' : V → V → Prop} (h : ∀ a b, r a b → r' a b) (hr : Acyc r') :
    Acyc r := fun v hv => hr v (Relation.TransGen.mono h v v hv)

/-- The arcs of `F` under the coin assignment `σ`. -/
def oarc {n : ℕ} (F : SimpleGraph (Fin n)) (σ : Fin n × Fin n → Bool) (a b : Fin n) : Prop :=
  F.Adj a b ∧ coinArc σ a b = true

lemma oarc_total {n : ℕ} {F : SimpleGraph (Fin n)} {σ : Fin n × Fin n → Bool} {a b : Fin n}
    (h : F.Adj a b) : oarc F σ b a ↔ ¬ oarc F σ a b := by
  simp only [oarc, h, h.symm, true_and, coinArc_swap σ h.ne]
  simp

/-- An acyclic orientation is determined by its indegrees. -/
lemma oarc_ext_of_indegree {n : ℕ} {F : SimpleGraph (Fin n)} {σ σ' : Fin n × Fin n → Bool}
    (hσ : Acyc (oarc F σ)) (hd : ∀ x, #{y | oarc F σ y x} = #{y | oarc F σ' y x}) (a b : Fin n) :
    oarc F σ a b ↔ oarc F σ' a b := by
  have step : ∀ a b, oarc F σ a b → ¬ oarc F σ' a b → ∃ c, oarc F σ b c ∧ ¬ oarc F σ' b c := by
    intro a b h h'
    have h1 := card_sdiff_comm (hd b)
    have h2 : 0 < #(({y | oarc F σ y b} : Finset (Fin n)) \
        ({y | oarc F σ' y b} : Finset (Fin n))) := card_pos.2 ⟨a, by simp [h, h']⟩
    rw [h1] at h2
    obtain ⟨c, hc⟩ := card_pos.1 h2
    simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hc
    have hadj : F.Adj c b := hc.1.1
    exact ⟨c, (oarc_total hadj).2 hc.2, fun h => (oarc_total hadj).1 h hc.1⟩
  have none : ∀ a b, oarc F σ a b → oarc F σ' a b := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, b, h, h'⟩ := hcon
    let r : Fin n → Fin n → Prop := fun x y => Relation.TransGen (oarc F σ) y x
    have : IsTrans (Fin n) r := ⟨fun x y z h1 h2 => h2.trans h1⟩
    have : Std.Irrefl r := ⟨fun x hx => hσ x hx⟩
    have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
    obtain ⟨x, ⟨y, hxy, hxy'⟩, hmin⟩ := wf.has_min {x | ∃ y, oarc F σ x y ∧ ¬ oarc F σ' x y}
      ⟨a, b, h, h'⟩
    exact hmin y (step x y hxy hxy') (Relation.TransGen.single hxy)
  refine ⟨none a b, fun h => ?_⟩
  by_contra hne
  exact (oarc_total h.1).1 (none b a ((oarc_total h.1).2 hne)) h

/-- The edges of `F`, listed as increasing pairs. -/
abbrev EdgePair {n : ℕ} (F : SimpleGraph (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ F.Adj p.1 p.2}

/-- The number of edges of `F`. -/
noncomputable def ecount {n : ℕ} (F : SimpleGraph (Fin n)) : ℕ := Fintype.card (EdgePair F)

/-- The degree of `x` in `F`. -/
noncomputable def deg {n : ℕ} (F : SimpleGraph (Fin n)) (x : Fin n) : ℕ := #{y | F.Adj y x}

lemma sum_deg {n : ℕ} (F : SimpleGraph (Fin n)) : ∑ x, deg F x = 2 * ecount F := by
  have h1 : ∑ x, deg F x = ∑ x, ∑ y, if F.Adj y x then 1 else 0 :=
    sum_congr rfl fun x _ => card_filter _ _
  have h2 : ecount F = ∑ x, ∑ y, if y < x ∧ F.Adj y x then 1 else 0 := by
    rw [ecount, Fintype.card_subtype, card_filter, ← univ_product_univ, sum_product, sum_comm]
  have h3 : ecount F = ∑ x, ∑ y, if x < y ∧ F.Adj y x then 1 else 0 := by
    rw [h2, sum_comm]
    simp only [F.adj_comm]
  rw [two_mul, h1]
  nth_rewrite 1 [h2]
  rw [h3, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : F.Adj y x
  · rcases lt_or_gt_of_ne h.ne with h' | h'
    · simp [h, h', h'.not_gt]
    · simp [h, h', h'.not_gt]
  · simp [h]

/-- Indegrees bound the number of acyclic orientations. -/
lemma card_acyc_mul {n : ℕ} (F : SimpleGraph (Fin n)) :
    #{σ | Acyc (oarc F σ)} * 2 ^ ecount F ≤ (∏ x, (1 + deg F x)) * 2 ^ (n * n) := by
  let e : EdgePair F → Fin n × Fin n := Subtype.val
  let ex : (EdgePair F → Bool) → Fin n × Fin n → Bool := fun τ => Function.extend e τ fun _ => false
  have he : Function.Injective e := Subtype.val_injective
  have hex : ∀ σ a b, oarc F (ex (σ ∘ e)) a b ↔ oarc F σ a b := by
    intro σ a b
    refine and_congr_right fun h => ?_
    have hval : ∀ a b, a < b → F.Adj a b → ex (σ ∘ e) (a, b) = σ (a, b) := fun a b h1 h2 =>
      he.extend_apply (σ ∘ e) _ (⟨(a, b), h1, h2⟩ : EdgePair F)
    unfold coinArc
    split_ifs with hab
    · rw [hval a b hab h]
    · rw [hval b a (lt_of_le_of_ne (not_lt.1 hab) h.ne.symm) h.symm]
  have h := card_pullback_mul e he {τ | Acyc (oarc F (ex τ))}
  have hS : #{τ : EdgePair F → Bool | Acyc (oarc F (ex τ))} ≤ ∏ x, (1 + deg F x) := by
    have : #{τ : EdgePair F → Bool | Acyc (oarc F (ex τ))} ≤
        #(Fintype.piFinset fun x => range (1 + deg F x)) := by
      refine card_le_card_of_injOn (fun τ x => #{y | oarc F (ex τ) y x}) ?_ ?_
      · intro τ _
        refine mem_coe.2 (Fintype.mem_piFinset.2 fun x => mem_range.2 ?_)
        have : #{y | oarc F (ex τ) y x} ≤ deg F x :=
          card_le_card fun y hy => by
            simp only [mem_filter, mem_univ, true_and] at hy ⊢
            exact hy.1
        exact lt_of_le_of_lt this (by omega)
      · intro τ hτ τ' _ h
        have h1 := oarc_ext_of_indegree (mem_filter.1 (mem_coe.1 hτ)).2 (fun x => congrFun h x)
        funext p
        have h2 := h1 p.1.1 p.1.2
        have hv : ∀ τ, ex τ p.1 = τ p := fun τ => he.extend_apply τ _ p
        simp only [oarc, p.2.2, true_and, coinArc, p.2.1, ite_true] at h2
        rw [show (p.1.1, p.1.2) = p.1 from rfl, hv, hv] at h2
        exact Bool.eq_iff_iff.2 h2
    simpa [Fintype.card_piFinset] using this
  have hset : ({σ | Acyc (oarc F σ)} : Finset (Fin n × Fin n → Bool)) =
      ({σ | σ ∘ e ∈ ({τ | Acyc (oarc F (ex τ))} : Finset (EdgePair F → Bool))} :
        Finset (Fin n × Fin n → Bool)) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    rw [show oarc F (ex (σ ∘ e)) = oarc F σ from funext₂ fun a b => propext (hex σ a b)]
  rw [hset]
  calc _ ≤ _ := h
    _ ≤ _ := by
      rw [show Fintype.card (Fin n × Fin n) = n * n by simp]
      exact Nat.mul_le_mul_right _ hS

/-- The coin assignments in an event. -/
noncomputable def evs {n : ℕ} (E : (Fin n × Fin n → Bool) → Prop) :
    Finset (Fin n × Fin n → Bool) := {σ | E σ}

lemma mem_evs {n : ℕ} {E : (Fin n × Fin n → Bool) → Prop} {σ : Fin n × Fin n → Bool} :
    σ ∈ evs E ↔ E σ := by simp [evs]

/-- The probability of an event for a uniform orientation. -/
noncomputable def pr {n : ℕ} (E : (Fin n × Fin n → Bool) → Prop) : ℝ :=
  #(evs E) / 2 ^ (n * n)

lemma pr_nonneg {n : ℕ} (E : (Fin n × Fin n → Bool) → Prop) : 0 ≤ pr E := by
  unfold pr; positivity

lemma pr_mono {n : ℕ} {E E' : (Fin n × Fin n → Bool) → Prop} (h : ∀ σ, E σ → E' σ) :
    pr E ≤ pr E' := by
  unfold pr
  have : #(evs E) ≤ #(evs E') := card_le_card fun σ hσ => mem_evs.2 (h σ (mem_evs.1 hσ))
  gcongr

lemma pr_eq_one {n : ℕ} {E : (Fin n × Fin n → Bool) → Prop} (h : ∀ σ, E σ) : pr E = 1 := by
  unfold pr evs
  rw [filter_true_of_mem fun σ _ => h σ]
  simp

lemma pr_le_one {n : ℕ} (E : (Fin n × Fin n → Bool) → Prop) : pr E ≤ 1 :=
  (pr_mono (E' := fun _ => True) fun _ _ => trivial).trans (pr_eq_one fun _ => trivial).le

lemma pr_pos {n : ℕ} {E : (Fin n × Fin n → Bool) → Prop} (σ : Fin n × Fin n → Bool) (h : E σ) :
    0 < pr E := by
  unfold pr
  have : 0 < #(evs E) := card_pos.2 ⟨σ, mem_evs.2 h⟩
  positivity

lemma pr_or {n : ℕ} (E E' : (Fin n × Fin n → Bool) → Prop) :
    pr (fun σ => E σ ∨ E' σ) ≤ pr E + pr E' := by
  unfold pr
  rw [← add_div]
  have : #(evs fun σ => E σ ∨ E' σ) ≤ #(evs E) + #(evs E') := by
    refine le_trans (card_le_card fun σ hσ => ?_) (card_union_le _ _)
    rw [mem_union, mem_evs, mem_evs]
    exact mem_evs.1 hσ
  gcongr
  exact_mod_cast this

lemma pr_exists {n : ℕ} {ι : Type*} (I : Finset ι) (E : ι → (Fin n × Fin n → Bool) → Prop) :
    pr (fun σ => ∃ i ∈ I, E i σ) ≤ ∑ i ∈ I, pr (E i) := by
  unfold pr
  rw [← sum_div]
  have : #(evs fun σ => ∃ i ∈ I, E i σ) ≤ ∑ i ∈ I, #(evs (E i)) := by
    refine le_trans (card_le_card fun σ hσ => ?_) card_biUnion_le
    simp only [mem_biUnion, mem_evs] at hσ ⊢
    exact hσ
  gcongr
  exact_mod_cast this

/-- The event depends only on the coins in `X`. -/
def DependsOnCoins {n : ℕ} (E : (Fin n × Fin n → Bool) → Prop) (X : Set (Fin n × Fin n)) : Prop :=
  ∀ σ σ', (∀ z ∈ X, σ z = σ' z) → E σ → E σ'

/-- Events on disjoint sets of coins are independent (the inequality needed here). -/
lemma pr_and_le {n : ℕ} {E E' : (Fin n × Fin n → Bool) → Prop} {X Y : Set (Fin n × Fin n)}
    (hE : DependsOnCoins E X) (hE' : DependsOnCoins E' Y) (hXY : Disjoint X Y) :
    pr (fun σ => E σ ∧ E' σ) ≤ pr E * pr E' := by
  have h : #((evs fun σ => E σ ∧ E' σ) ×ˢ (univ : Finset (Fin n × Fin n → Bool))) ≤
      #(evs E ×ˢ evs E') := by
    refine card_le_card_of_injOn (fun p => (fun z => if z ∈ X then p.1 z else p.2 z,
      fun z => if z ∈ X then p.2 z else p.1 z)) ?_ ?_
    · rintro ⟨σ, τ⟩ hp
      rw [mem_coe, mem_product, mem_evs] at hp
      rw [mem_coe, mem_product, mem_evs, mem_evs]
      exact ⟨hE σ _ (fun z hz => (ite_eq_left hz).symm) hp.1.1,
        hE' σ _ (fun z hz => (ite_eq_right fun h => Set.disjoint_left.1 hXY h hz).symm) hp.1.2⟩
    · rintro ⟨σ, τ⟩ - ⟨σ', τ'⟩ - h
      simp only [Prod.mk.injEq] at h ⊢
      constructor <;> funext z
      · have h1 := congrFun h.1 z
        have h2 := congrFun h.2 z
        by_cases hz : z ∈ X
        · simpa [hz] using h1
        · simpa [hz] using h2
      · have h1 := congrFun h.1 z
        have h2 := congrFun h.2 z
        by_cases hz : z ∈ X
        · simpa [hz] using h2
        · simpa [hz] using h1
  rw [card_product, card_product] at h
  have h' : (#(evs fun σ => E σ ∧ E' σ) : ℝ) * 2 ^ (n * n) ≤ #(evs E) * #(evs E') := by
    have : #(univ : Finset (Fin n × Fin n → Bool)) = 2 ^ (n * n) := by simp
    rw [this] at h
    exact_mod_cast h
  unfold pr
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < 2 ^ (n * n) by positivity]

lemma pr_forall_le {n : ℕ} {ι : Type*} (I : Finset ι) (E : ι → (Fin n × Fin n → Bool) → Prop)
    (X : ι → Set (Fin n × Fin n)) (hE : ∀ i, DependsOnCoins (E i) (X i))
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    pr (fun σ => ∀ i ∈ I, E i σ) ≤ ∏ i ∈ I, pr (E i) := by
  induction I using Finset.induction_on with
  | empty => simpa using pr_le_one _
  | insert a I ha ih =>
    rw [prod_insert ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (pr_nonneg _))
    refine le_trans (pr_mono fun σ h => ?_) (pr_and_le (hE a) (Y := ⋃ i ∈ I, X i) ?_ ?_)
    · exact ⟨h a (mem_insert_self _ _), fun i hi => h i (mem_insert_of_mem hi)⟩
    · intro σ σ' h1 h2 i hi
      exact hE i σ σ' (fun z hz => h1 z (Set.mem_biUnion hi hz)) (h2 i hi)
    · rw [Set.disjoint_iUnion₂_right]
      exact fun i hi => hX a i fun h => ha (h ▸ hi)

/-! ## Dicolourings of induced subgraphs -/

/-- The monochromatic subgraph of `G[S]`. -/
def monoG {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (f : Fin n → Fin q) :
    SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S ∧ f x = f y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The orientation `σ` of `G[S]` has a dicolouring with `q` colours. -/
def DicolOn {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (S : Finset (Fin n))
    (σ : Fin n × Fin n → Bool) : Prop :=
  ∃ f : Fin n → Fin q, Acyc (oarc (monoG G S f) σ)

lemma DicolOn.mono {n q : ℕ} {G : SimpleGraph (Fin n)} {S S' : Finset (Fin n)} (h : S ⊆ S')
    {σ : Fin n × Fin n → Bool} (hσ : DicolOn G q S' σ) : DicolOn G q S σ := by
  obtain ⟨f, hf⟩ := hσ
  exact ⟨f, hf.mono fun a b hab => ⟨⟨hab.1.1, h hab.1.2.1, h hab.1.2.2.1, hab.1.2.2.2⟩, hab.2⟩⟩

lemma dicolOn_depends {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (S : Finset (Fin n)) :
    DependsOnCoins (DicolOn G q S) {z | z.1 ∈ S ∧ z.2 ∈ S} := by
  rintro σ σ' h ⟨f, hf⟩
  refine ⟨f, hf.mono fun a b hab => ⟨hab.1, ?_⟩⟩
  have h1 := h (a, b) ⟨hab.1.2.1, hab.1.2.2.1⟩
  have h2 := h (b, a) ⟨hab.1.2.2.1, hab.1.2.1⟩
  have h3 := hab.2
  unfold coinArc at h3 ⊢
  rwa [h1, h2]

/-- The success probability `p_q(G[S])`. -/
noncomputable def psucc {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (S : Finset (Fin n)) : ℝ :=
  pr (DicolOn G q S)

/-- The cost `u_q(G[S]) = -ln p_q(G[S])`. -/
noncomputable def cost {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (S : Finset (Fin n)) : ℝ :=
  -Real.log (psucc G q S)

lemma psucc_pos {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    0 < psucc G q S := by
  refine pr_pos (fun _ => true) ⟨fun _ => ⟨0, hq⟩, fun v hv => ?_⟩
  have key : ∀ a b, Relation.TransGen (oarc (monoG G S fun _ => (⟨0, hq⟩ : Fin q))
      fun _ => true) a b → a < b := by
    intro a b h
    have one : ∀ a b, oarc (monoG G S fun _ => (⟨0, hq⟩ : Fin q)) (fun _ => true) a b → a < b := by
      intro a b h
      by_contra hab
      have := h.2
      simp [coinArc, hab] at this
    induction h with
    | single h => exact one _ _ h
    | tail _ h ih => exact ih.trans (one _ _ h)
  exact (key v v hv).false

lemma cost_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (S : Finset (Fin n)) :
    0 ≤ cost G q S := by
  unfold cost psucc
  linarith [Real.log_nonpos (pr_nonneg (DicolOn G q S)) (pr_le_one _)]

lemma cost_mono {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n)) {S S' : Finset (Fin n)}
    (h : S ⊆ S') : cost G q S ≤ cost G q S' := by
  unfold cost
  have : psucc G q S' ≤ psucc G q S := pr_mono fun σ => DicolOn.mono h
  linarith [Real.log_le_log (psucc_pos hq G S') this]

lemma four_pow_aux (d : ℕ) : (1 + d) ^ 4 ≤ 81 * 2 ^ d := by
  have h : ∀ d : ℕ, (1 + (d + 8)) ^ 4 ≤ 81 * 2 ^ (d + 8) := by
    intro d
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [show d + 1 + 8 = (d + 8) + 1 by ring, pow_succ 2]
      nlinarith [sq_nonneg d, Nat.zero_le (d ^ 4), Nat.zero_le (d ^ 3)]
  rcases lt_or_ge d 8 with hd | hd
  · interval_cases d <;> norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [add_comm 8 k]
    exact h k

/-- A graph on `P` with at least `2 b |P|` edges is rarely acyclic. -/
lemma pr_acyc_le {n : ℕ} (F : SimpleGraph (Fin n)) (P : Finset (Fin n))
    (hP : ∀ x y, F.Adj y x → x ∈ P) (b : ℕ) (hb : 2 * b * #P ≤ ecount F) :
    pr (fun σ => Acyc (oarc F σ)) ≤ (3 / 2 ^ b) ^ #P := by
  set N := ∏ x, (1 + deg F x) with hN
  set m := ecount F
  have h1 : N ^ 4 ≤ 81 ^ #P * 2 ^ (2 * m) := by
    have e1 : N = ∏ x ∈ P, (1 + deg F x) := by
      refine (prod_subset (subset_univ P) fun x _ hx => ?_).symm
      have : deg F x = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun y _ h => hx (hP x y h))
      rw [this, add_zero]
    have e2 : ∑ x ∈ P, deg F x = 2 * m := by
      rw [← sum_deg F]
      refine sum_subset (subset_univ P) fun x _ hx => ?_
      exact card_eq_zero.2 (filter_eq_empty_iff.2 fun y _ h => hx (hP x y h))
    calc N ^ 4 = ∏ x ∈ P, (1 + deg F x) ^ 4 := by rw [e1, prod_pow]
      _ ≤ ∏ x ∈ P, 81 * 2 ^ deg F x := prod_le_prod fun x _ => four_pow_aux _
      _ = _ := by rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, e2]
  have h2 : pr (fun σ => Acyc (oarc F σ)) ≤ N / 2 ^ m := by
    unfold pr evs
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast card_acyc_mul F
  have h3 : ((N : ℝ) / 2 ^ m) ^ 4 ≤ ((3 / 2 ^ b) ^ #P) ^ 4 := by
    have h1' : (N : ℝ) ^ 4 ≤ 81 ^ #P * 2 ^ (2 * m) := by exact_mod_cast h1
    have h4 : (2 : ℝ) ^ (4 * (b * #P)) ≤ 2 ^ (2 * m) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    calc ((N : ℝ) / 2 ^ m) ^ 4 = N ^ 4 / 2 ^ (4 * m) := by rw [div_pow, ← pow_mul, mul_comm m]
      _ ≤ 81 ^ #P * 2 ^ (2 * m) / 2 ^ (4 * m) := by gcongr
      _ = 81 ^ #P / 2 ^ (2 * m) := by
          rw [show 4 * m = 2 * m + 2 * m by ring, pow_add]; field_simp
      _ ≤ 81 ^ #P / 2 ^ (4 * (b * #P)) := by gcongr
      _ = _ := by
          rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, show (81 : ℝ) = 3 ^ 4 by norm_num,
            ← pow_mul]
          congr 2 <;> ring
  exact h2.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h3)

/-- Dicolourings with many monochromatic edges are rare. -/
lemma pr_dense_le {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (b : ℕ)
    (hb : 24 * q ≤ 2 ^ b) :
    pr (fun σ => ∃ f : Fin n → Fin q, Acyc (oarc (monoG G P f) σ) ∧
      2 * b * #P ≤ ecount (monoG G P f)) ≤ Real.exp (-2 * #P) := by
  let ex : (P → Fin q) → Fin n → Fin q := fun g x => if h : x ∈ P then g ⟨x, h⟩ else ⟨0, hq⟩
  have hex : ∀ f : Fin n → Fin q, monoG G P (ex fun x => f x) = monoG G P f := by
    intro f
    ext x y
    simp only [monoG]
    refine and_congr_right fun _ => and_congr_right fun hx => and_congr_right fun hy => ?_
    simp [ex, hx, hy]
  let I : Finset (P → Fin q) := {g | 2 * b * #P ≤ ecount (monoG G P (ex g))}
  have h1 := pr_exists I fun g σ => Acyc (oarc (monoG G P (ex g)) σ)
  refine le_trans (pr_mono fun σ h => ?_) (h1.trans ?_)
  · obtain ⟨f, hf, hfe⟩ := h
    refine ⟨fun x => f x, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · rwa [hex]
    · rwa [hex]
  have hsmall : (q : ℝ) * (3 / 2 ^ b) ≤ Real.exp (-2) := by
    have hb' : (24 : ℝ) * q ≤ 2 ^ b := by exact_mod_cast hb
    have he : Real.exp 2 ≤ 8 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    calc (q : ℝ) * (3 / 2 ^ b) = 24 * q / 2 ^ b / 8 := by ring
      _ ≤ 1 / 8 := by
          have : 24 * (q : ℝ) / 2 ^ b ≤ 1 := by rw [div_le_one (by positivity)]; exact hb'
          linarith
      _ ≤ 1 / Real.exp 2 := one_div_le_one_div_of_le (Real.exp_pos 2) he
      _ = _ := by rw [Real.exp_neg, one_div]
  calc ∑ g ∈ I, pr (fun σ => Acyc (oarc (monoG G P (ex g)) σ))
      ≤ ∑ _g ∈ I, ((3 : ℝ) / 2 ^ b) ^ #P := by
        refine sum_le_sum fun g hg => pr_acyc_le (monoG G P (ex g)) P (fun x y h => h.2.2.1) b
          (mem_filter.1 hg).2
    _ ≤ ∑ _g : P → Fin q, ((3 : ℝ) / 2 ^ b) ^ #P :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ((q : ℝ) * (3 / 2 ^ b)) ^ #P := by simp [mul_pow]
    _ ≤ Real.exp (-2) ^ #P := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-! ## Sampling a small set and its colours -/

lemma card_avoid {n m : ℕ} (hm : 1 ≤ m) (N : Finset (Fin n)) :
    (#{g : Fin n → Fin m | ∀ x ∈ N, g x ≠ ⟨0, hm⟩} : ℝ) = (m : ℝ) ^ n * (1 - 1 / m) ^ #N := by
  have heq : ({g : Fin n → Fin m | ∀ x ∈ N, g x ≠ ⟨0, hm⟩} : Finset _) =
      Fintype.piFinset fun x => if x ∈ N then {⟨0, hm⟩}ᶜ else univ := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun x => ?_
    split_ifs with hx <;> simp [hx]
  rw [heq, Fintype.card_piFinset]
  have h1 : ∀ x : Fin n, ((#(if x ∈ N then ({⟨0, hm⟩}ᶜ : Finset (Fin m)) else univ) : ℕ) : ℝ) =
      m * if x ∈ N then (1 - 1 / m : ℝ) else 1 := by
    intro x
    have : (m : ℝ) ≠ 0 := by positivity
    split_ifs
    · rw [card_compl]
      simp only [Fintype.card_fin, card_singleton]
      rw [Nat.cast_sub hm]
      field_simp
      simp
    · simp
  push_cast
  rw [prod_congr rfl fun x _ => h1 x, prod_mul_distrib]
  simp

/-- A small sampled set `S` with a small exceptional set `X`. -/
lemma exists_sample {n q : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) {D : ℕ}
    (hD : ∀ y ∈ P, D ≤ #{x ∈ P | G.Adj x y}) (f : Fin n → Fin q) {b : ℕ}
    (hf : ecount (monoG G P f) ≤ 2 * b * #P) {m : ℕ} (hm : 1 ≤ m) :
    ∃ S ⊆ P, ∃ X ⊆ P, (#S + #X : ℝ) ≤ #P * ((1 + 4 * b) / m + Real.exp (-(D / m))) ∧
      ∀ y ∈ P, y ∉ X → (∃ x ∈ S, G.Adj x y) ∧ ∀ x ∈ S, G.Adj x y → f x ≠ f y := by
  let z : Fin m := ⟨0, hm⟩
  let S : (Fin n → Fin m) → Finset (Fin n) := fun g => {x ∈ P | g x = z}
  let X : (Fin n → Fin m) → Finset (Fin n) := fun g =>
    {y ∈ P | (∀ x ∈ S g, ¬ G.Adj x y) ∨ ∃ x ∈ S g, G.Adj x y ∧ f x = f y}
  set ε : ℝ := (1 + 4 * b) / m + Real.exp (-(D / m)) with hε
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) ≤ 1 - 1 / m := by
    rw [sub_nonneg, div_le_one hm0]; exact_mod_cast hm
  have hone : ∀ x : Fin n, (∑ g : Fin n → Fin m, if g x = z then (1 : ℝ) else 0) =
      (m : ℝ) ^ n * (1 / m) := by
    intro x
    have h1 := card_avoid hm ({x} : Finset (Fin n))
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin m)))
      (fun g => g x = z)
    have h3 : (#{g : Fin n → Fin m | g x = z} : ℝ) + #{g : Fin n → Fin m | ¬ g x = z} =
        (m : ℝ) ^ n := by
      have : #(univ : Finset (Fin n → Fin m)) = m ^ n := by simp
      rw [this] at h2
      exact_mod_cast h2
    simp only [mem_singleton, forall_eq, card_singleton, pow_one] at h1
    rw [sum_boole]
    have h1' : (#{g : Fin n → Fin m | ¬ g x = z} : ℝ) = (m : ℝ) ^ n * (1 - 1 / m) := h1
    linarith
  suffices h : ∃ g, (#(S g) + #(X g) : ℝ) ≤ #P * ε by
    obtain ⟨g, hg⟩ := h
    refine ⟨S g, filter_subset _ _, X g, filter_subset _ _, hg, fun y hy hyX => ?_⟩
    simp only [X, mem_filter, hy, true_and, not_or] at hyX
    push Not at hyX
    exact hyX
  by_contra hcon
  push Not at hcon
  have hne : Nonempty (Fin n → Fin m) := ⟨fun _ => z⟩
  have hlow : (m : ℝ) ^ n * (#P * ε) < ∑ g : Fin n → Fin m, (#(S g) + #(X g) : ℝ) := by
    calc (m : ℝ) ^ n * (#P * ε) = ∑ _g : Fin n → Fin m, (#P * ε) := by simp
      _ < _ := sum_lt_sum_of_nonempty univ_nonempty fun g _ => hcon g
  have hS : ∑ g : Fin n → Fin m, (#(S g) : ℝ) = #P * ((m : ℝ) ^ n * (1 / m)) := by
    have : ∀ g, (#(S g) : ℝ) = ∑ x ∈ P, if g x = z then (1 : ℝ) else 0 := by
      intro g; simp [S]
    simp only [this]
    rw [sum_comm, sum_congr rfl fun x _ => hone x, sum_const, nsmul_eq_mul]
  have hX : ∑ g : Fin n → Fin m, (#(X g) : ℝ) ≤
      #P * ((m : ℝ) ^ n * Real.exp (-(D / m))) + 2 * (2 * b * #P) * ((m : ℝ) ^ n * (1 / m)) := by
    have e1 : ∀ g, (#(X g) : ℝ) ≤ ∑ y ∈ P,
        ((if ∀ x ∈ ({x ∈ P | G.Adj x y} : Finset _), g x ≠ z then (1 : ℝ) else 0) +
          ∑ x, if (monoG G P f).Adj x y then (if g x = z then (1 : ℝ) else 0) else 0) := by
      intro g
      have : (#(X g) : ℝ) = ∑ y ∈ P, if ((∀ x ∈ S g, ¬ G.Adj x y) ∨ ∃ x ∈ S g, G.Adj x y ∧
          f x = f y) then (1 : ℝ) else 0 := by simp [X]
      rw [this]
      refine sum_le_sum fun y hy => ?_
      have hnn : ∀ x, (0 : ℝ) ≤ if (monoG G P f).Adj x y then (if g x = z then (1 : ℝ) else 0)
          else 0 := by intro x; split_ifs <;> norm_num
      have hs := sum_nonneg fun x (_ : x ∈ (univ : Finset (Fin n))) => hnn x
      split_ifs with h1 h2 h2
      · linarith
      · rcases h1 with h1 | ⟨x, hx, hxy, hfxy⟩
        · refine absurd (fun x hx hgx => ?_) h2
          simp only [mem_filter] at hx
          exact h1 x (mem_filter.2 ⟨hx.1, hgx⟩) hx.2
        · have h3 := single_le_sum (fun x _ => hnn x) (mem_univ x)
          have hx' := mem_filter.1 hx
          have hadj : (monoG G P f).Adj x y := ⟨hxy, hx'.1, hy, hfxy⟩
          rw [ite_eq_left hadj, ite_eq_left hx'.2] at h3
          linarith
      · linarith
      · linarith
    refine (sum_le_sum fun g _ => e1 g).trans ?_
    rw [sum_comm]
    simp only [sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun y hy => ?_
      rw [sum_boole]
      have h1 := card_avoid hm ({x ∈ P | G.Adj x y} : Finset _)
      refine h1.le.trans ?_
      have hc : (D : ℝ) ≤ #{x ∈ P | G.Adj x y} := by exact_mod_cast hD y hy
      gcongr
      calc (1 - 1 / (m : ℝ)) ^ #{x ∈ P | G.Adj x y}
          ≤ Real.exp (-(1 / m)) ^ #{x ∈ P | G.Adj x y} := by
            gcongr; linarith [Real.add_one_le_exp (-(1 / (m : ℝ)))]
        _ = Real.exp (-(#{x ∈ P | G.Adj x y} / m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            have : (D : ℝ) / m ≤ #{x ∈ P | G.Adj x y} / m := by gcongr
            linarith
    · have h1 : ∀ y, ∑ g : Fin n → Fin m, ∑ x, (if (monoG G P f).Adj x y then
          (if g x = z then (1 : ℝ) else 0) else 0) =
            deg (monoG G P f) y * ((m : ℝ) ^ n * (1 / m)) := by
        intro y
        rw [sum_comm]
        have : ∀ x, ∑ g : Fin n → Fin m, (if (monoG G P f).Adj x y then
            (if g x = z then (1 : ℝ) else 0) else 0) =
            if (monoG G P f).Adj x y then ((m : ℝ) ^ n * (1 / m)) else 0 := by
          intro x
          split_ifs
          · exact hone x
          · simp
        simp only [this]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        rfl
      simp only [h1]
      rw [← sum_mul]
      have h2 : ∑ y ∈ P, (deg (monoG G P f) y : ℝ) ≤ 2 * (2 * b * #P) := by
        have : ∑ y ∈ P, deg (monoG G P f) y ≤ 2 * (2 * b * #P) :=
          (sum_le_sum_of_subset (subset_univ _)).trans ((sum_deg _).le.trans (by omega))
        exact_mod_cast this
      gcongr
  rw [sum_add_distrib, hS] at hlow
  have : (m : ℝ) ^ n * (#P * ε) = #P * ((m : ℝ) ^ n * (1 / m)) +
      (#P * ((m : ℝ) ^ n * Real.exp (-(D / m))) + 2 * (2 * b * #P) * ((m : ℝ) ^ n * (1 / m))) := by
    rw [hε]; ring
  linarith

/-! ## Records of one forbidden colour at each vertex -/

/-- A record stores a sampled set with its colours, and an exceptional set. -/
abbrev Rec {n : ℕ} (P : Finset (Fin n)) (q : ℕ) : Type := P → Option (Fin q) × Bool

/-- Weight of one entry of a record. -/
def entrySize {q : ℕ} (c : Option (Fin q) × Bool) : ℕ :=
  (if c.1.isSome then 1 else 0) + if c.2 then 1 else 0

/-- Total size of the sampled and exceptional sets. -/
def recSize {n q : ℕ} {P : Finset (Fin n)} (ρ : Rec P q) : ℕ := ∑ x, entrySize (ρ x)

lemma card_rec_le {n q : ℕ} (P : Finset (Fin n)) (z : ℝ) {D : ℝ} (hD : 1 ≤ D) :
    (#{ρ : Rec P q | (recSize ρ : ℝ) ≤ z} : ℝ) ≤
      Real.exp (z * Real.log D + (q + 1) * #P / D) := by
  have hD0 : 0 < D := by linarith
  have hl : 0 ≤ Real.log D := Real.log_nonneg hD
  have h1 : ∑ ρ : Rec P q, (1 / D) ^ recSize ρ = ((1 + q / D) * (1 + 1 / D)) ^ #P := by
    have e1 : ∀ ρ : Rec P q, (1 / D) ^ recSize ρ = ∏ x, (1 / D) ^ entrySize (ρ x) := by
      intro ρ; rw [recSize, prod_pow_eq_pow_sum]
    have e2 := (Finset.prod_univ_sum (fun _ : P => (univ : Finset (Option (Fin q) × Bool)))
      fun _ c => (1 / D) ^ entrySize c)
    simp only [Fintype.piFinset_univ] at e2
    simp only [e1]
    rw [← e2, prod_const, card_univ, Fintype.card_coe]
    congr 1
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, entrySize]
    simp
    ring
  calc (#{ρ : Rec P q | (recSize ρ : ℝ) ≤ z} : ℝ)
      = ∑ ρ : Rec P q with (recSize ρ : ℝ) ≤ z, (1 : ℝ) := by simp
    _ ≤ ∑ ρ : Rec P q with (recSize ρ : ℝ) ≤ z,
          Real.exp (z * Real.log D) * (1 / D) ^ recSize ρ := by
        refine sum_le_sum fun ρ hρ => ?_
        have hρ := (mem_filter.1 hρ).2
        have : (1 / D) ^ recSize ρ = Real.exp (-(recSize ρ * Real.log D)) := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hD0, one_div, inv_pow]
        rw [this, ← Real.exp_add]
        apply Real.one_le_exp
        nlinarith
    _ ≤ ∑ ρ : Rec P q, Real.exp (z * Real.log D) * (1 / D) ^ recSize ρ :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = Real.exp (z * Real.log D) * ((1 + q / D) * (1 + 1 / D)) ^ #P := by rw [← mul_sum, h1]
    _ ≤ Real.exp (z * Real.log D) * (Real.exp (q / D) * Real.exp (1 / D)) ^ #P := by
        gcongr
        · linarith [Real.add_one_le_exp ((q : ℝ) / D)]
        · linarith [Real.add_one_le_exp (1 / D)]
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring

/-- The recorded colour of a chosen sampled neighbour. -/
noncomputable def firstCol {n q : ℕ} (G : SimpleGraph (Fin n)) {P : Finset (Fin n)} (ρ : Rec P q)
    (y : Fin n) : Option (Fin q) :=
  if h : ∃ x : P, (ρ x).1.isSome ∧ G.Adj x y then (ρ h.choose).1 else none

/-- The group of vertices for which the record forbids colour `j`. -/
noncomputable def grp {n q : ℕ} (G : SimpleGraph (Fin n)) {P : Finset (Fin n)} (ρ : Rec P q)
    (j : Fin q) : Finset (Fin n) :=
  {y ∈ P | (∃ h : y ∈ P, (ρ ⟨y, h⟩).2 = false) ∧ firstCol G ρ y = some j}

lemma grp_disjoint {n q : ℕ} (G : SimpleGraph (Fin n)) {P : Finset (Fin n)} (ρ : Rec P q)
    {i j : Fin q} (hij : i ≠ j) : Disjoint (grp G ρ i) (grp G ρ j) := by
  rw [disjoint_left]
  intro y h1 h2
  have h1 := (mem_filter.1 h1).2.2
  have h2 := (mem_filter.1 h2).2.2
  exact hij (Option.some_injective _ (h1.symm.trans h2))

/-- A class which avoids one colour is dicolourable with one colour fewer. -/
lemma dicolOn_of_avoid {n q : ℕ} (hq : 1 ≤ q) {G : SimpleGraph (Fin n)} {P S : Finset (Fin n)}
    (hS : S ⊆ P) {f : Fin n → Fin (q + 1)} {j : Fin (q + 1)} (hj : ∀ y ∈ S, f y ≠ j)
    {σ : Fin n × Fin n → Bool} (hf : Acyc (oarc (monoG G P f) σ)) : DicolOn G q S σ := by
  let g : Fin n → Fin q := fun y =>
    if h : f y ≠ j then (Fin.exists_succAbove_eq h).choose else ⟨0, hq⟩
  have hg : ∀ y ∈ S, j.succAbove (g y) = f y := by
    intro y hy
    simp only [g, hj y hy, ne_eq, not_false_iff, dite_true]
    exact (Fin.exists_succAbove_eq (hj y hy)).choose_spec
  refine ⟨g, hf.mono fun a b hab => ⟨⟨hab.1.1, hS hab.1.2.1, hS hab.1.2.2.1, ?_⟩, hab.2⟩⟩
  rw [← hg a hab.1.2.1, ← hg b hab.1.2.2.1, hab.1.2.2.2]

/-- A sparse dicolouring yields a small record whose groups need one colour fewer. -/
lemma exists_record_of_dicol {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (P : Finset (Fin n)) {D : ℕ} (hD : ∀ y ∈ P, D ≤ #{x ∈ P | G.Adj x y})
    {b m : ℕ} (hm : 1 ≤ m) {f : Fin n → Fin (q + 1)} (hf : ecount (monoG G P f) ≤ 2 * b * #P)
    {σ : Fin n × Fin n → Bool} (hσ : Acyc (oarc (monoG G P f) σ)) {z : ℝ}
    (hz : #P * ((1 + 4 * b) / m + Real.exp (-(D / m))) ≤ z) :
    ∃ ρ : Rec P (q + 1), (recSize ρ : ℝ) ≤ z ∧ (#(P \ univ.biUnion (grp G ρ)) : ℝ) ≤ z ∧
      ∀ j, DicolOn G q (grp G ρ j) σ := by
  obtain ⟨S, hS, X, hX, hc, h⟩ := exists_sample G P hD f hf hm
  let ρ : Rec P (q + 1) := fun x => (if x.1 ∈ S then some (f x) else none, decide (x.1 ∈ X))
  have hfirst : ∀ y ∈ P, y ∉ X → ∃ j, firstCol G ρ y = some j ∧ f y ≠ j := by
    intro y hy hyX
    obtain ⟨⟨x, hxS, hxy⟩, h2⟩ := h y hy hyX
    have hex : ∃ x : P, (ρ x).1.isSome ∧ G.Adj x y := ⟨⟨x, hS hxS⟩, by simp [ρ, hxS], hxy⟩
    have hs := hex.choose_spec
    have hsS : hex.choose.1 ∈ S := by
      by_contra hne
      have := hs.1
      simp only [ρ] at this
      rw [ite_eq_right hne] at this
      simp at this
    refine ⟨f hex.choose, ?_, (h2 _ hsS hs.2).symm⟩
    rw [firstCol, dite_eq_left hex]
    simp only [ρ, hsS, ite_true]
  have hsize : recSize ρ = #S + #X := by
    have e : ∀ T ⊆ P, ∑ x : P, (if x.1 ∈ T then 1 else 0) = #T := by
      intro T hT
      rw [sum_coe_sort P fun x => if x ∈ T then 1 else 0, ← card_filter, filter_mem_eq_inter,
        inter_eq_right.2 hT]
    rw [← e S hS, ← e X hX, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [entrySize, ρ, decide_eq_true_eq]
    congr 1
    split_ifs <;> simp_all
  refine ⟨ρ, ?_, ?_, fun j => ?_⟩
  · rw [hsize]; push_cast; linarith
  · have : #(P \ univ.biUnion (grp G ρ)) ≤ #X := by
      refine card_le_card fun y hy => ?_
      rw [mem_sdiff] at hy
      by_contra hyX
      obtain ⟨j, hj, -⟩ := hfirst y hy.1 hyX
      exact hy.2 (mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨hy.1, ⟨hy.1, by simp [ρ, hyX]⟩, hj⟩⟩)
    have h1 : (#(P \ univ.biUnion (grp G ρ)) : ℝ) ≤ #X := by exact_mod_cast this
    have h2 : (0 : ℝ) ≤ #S := by positivity
    linarith
  · refine dicolOn_of_avoid hq (filter_subset _ _) (j := j) (fun y hy => ?_) hσ
    obtain ⟨hyP, ⟨_, hyX'⟩, hj⟩ := mem_filter.1 hy
    have hyX : y ∉ X := by simpa [ρ] using hyX'
    obtain ⟨j', hj', hne⟩ := hfirst y hyP hyX
    rw [hj] at hj'
    exact Option.some_injective _ hj' ▸ hne

/-- **One fixed record.** Either the cost is at least the number of vertices, or one fixed small
record splits almost all of `P` into groups whose costs with one colour fewer add up to little more
than the cost of `P`. -/
lemma exists_fixed_record {n q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n)) (P : Finset (Fin n))
    (hP : P.Nonempty) {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ y ∈ P, D ≤ #{x ∈ P | G.Adj x y}) {b m : ℕ}
    (hb : 24 * (q + 1) ≤ 2 ^ b) (hm : 1 ≤ m) {z : ℝ}
    (hz : #P * ((1 + 4 * b) / m + Real.exp (-(D / m))) ≤ z) :
    (#P : ℝ) ≤ cost G (q + 1) P ∨ ∃ J : Fin (q + 1) → Finset (Fin n), (∀ j, J j ⊆ P) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ (#(P \ univ.biUnion J) : ℝ) ≤ z ∧
      ∑ j, cost G q (J j) ≤ cost G (q + 1) P + Real.log 2 +
        (z * Real.log D + (q + 2) * #P / D) := by
  have hv : (1 : ℝ) ≤ #P := by exact_mod_cast hP.card_pos
  have hp0 : 0 < psucc G (q + 1) P := psucc_pos (by omega) G P
  rcases le_or_gt (psucc G (q + 1) P) (2 * Real.exp (-2 * #P)) with hp | hp
  · left
    have h1 := Real.log_le_log hp0 hp
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    unfold cost
    linarith [Real.log_two_lt_d9]
  right
  let I : Finset (Rec P (q + 1)) :=
    {ρ | (recSize ρ : ℝ) ≤ z ∧ (#(P \ univ.biUnion (grp G ρ)) : ℝ) ≤ z}
  set R : ℝ := Real.exp (z * Real.log D + (q + 2) * #P / D) with hR
  have hIR : (#I : ℝ) ≤ R := by
    have h1 := card_rec_le (q := q + 1) P z (D := D) (by exact_mod_cast hD1)
    have h2 : #I ≤ #{ρ : Rec P (q + 1) | (recSize ρ : ℝ) ≤ z} := card_le_card fun ρ hρ =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρ).2.1⟩
    calc (#I : ℝ) ≤ #{ρ : Rec P (q + 1) | (recSize ρ : ℝ) ≤ z} := by exact_mod_cast h2
      _ ≤ _ := h1
      _ = R := by rw [hR]; push_cast; ring_nf
  have hsplit : psucc G (q + 1) P ≤ Real.exp (-2 * #P) +
      ∑ ρ ∈ I, ∏ j, psucc G q (grp G ρ j) := by
    refine le_trans (pr_mono (E' := fun σ => (∃ f : Fin n → Fin (q + 1),
      Acyc (oarc (monoG G P f) σ) ∧ 2 * b * #P ≤ ecount (monoG G P f)) ∨
      ∃ ρ ∈ I, ∀ j ∈ univ, DicolOn G q (grp G ρ j) σ) ?_) ((pr_or _ _).trans (add_le_add ?_ ?_))
    · rintro σ ⟨f, hf⟩
      rcases le_total (2 * b * #P) (ecount (monoG G P f)) with h | h
      · exact Or.inl ⟨f, hf, h⟩
      · obtain ⟨ρ, h1, h2, h3⟩ := exists_record_of_dicol hq G P hD hm h hf hz
        exact Or.inr ⟨ρ, mem_filter.2 ⟨mem_univ _, h1, h2⟩, fun j _ => h3 j⟩
    · exact pr_dense_le (by omega) G P b hb
    · refine (pr_exists I fun ρ σ => ∀ j ∈ univ, DicolOn G q (grp G ρ j) σ).trans
        (sum_le_sum fun ρ _ => ?_)
      refine pr_forall_le univ (fun j => DicolOn G q (grp G ρ j)) _
        (fun j => dicolOn_depends G q (grp G ρ j)) fun i j hij => ?_
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      exact disjoint_left.1 (grp_disjoint G ρ hij) h1.1 h2.1
  have hR0 : 0 < R := Real.exp_pos _
  obtain ⟨ρ, hρ, hprod⟩ : ∃ ρ ∈ I, psucc G (q + 1) P / (2 * R) ≤ ∏ j, psucc G q (grp G ρ j) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ ρ ∈ I, ∏ j, psucc G q (grp G ρ j) ≤ #I * (psucc G (q + 1) P / (2 * R)) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun ρ hρ => (hcon ρ hρ).le
    have h2 : #I * (psucc G (q + 1) P / (2 * R)) ≤ R * (psucc G (q + 1) P / (2 * R)) := by gcongr
    have h3 : R * (psucc G (q + 1) P / (2 * R)) = psucc G (q + 1) P / 2 := by field_simp
    linarith
  refine ⟨grp G ρ, fun j => filter_subset _ _, fun i j => grp_disjoint G ρ,
    (mem_filter.1 hρ).2.2, ?_⟩
  have h1 := Real.log_le_log (by positivity) hprod
  rw [Real.log_div hp0.ne' (by positivity), Real.log_mul (by norm_num) hR0.ne', hR, Real.log_exp,
    Real.log_prod fun j _ => (psucc_pos hq G _).ne'] at h1
  simp only [cost, sum_neg_distrib]
  linarith

/-! ## Ordinary palettes and peeling -/

/-- `G[S]` has a proper colouring with `k` colours. -/
def Col {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ c : Fin n → ℕ, (∀ u ∈ S, c u < k) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

lemma Col.mono {n k : ℕ} {G : SimpleGraph (Fin n)} {S S' : Finset (Fin n)} (h : S ⊆ S')
    (hS : Col G k S') : Col G k S := by
  obtain ⟨c, h1, h2⟩ := hS
  exact ⟨c, fun u hu => h1 u (h hu), fun u hu v hv => h2 u (h hu) v (h hv)⟩

lemma col_empty {n k : ℕ} (G : SimpleGraph (Fin n)) : Col G k ∅ :=
  ⟨fun _ => 0, by simp, by simp⟩

lemma Col.union {n a b : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} (hS : Col G a S)
    (hT : Col G b T) : Col G (a + b) (S ∪ T) := by
  obtain ⟨c, h1, h2⟩ := hS
  obtain ⟨c', h1', h2'⟩ := hT
  refine ⟨fun u => if u ∈ S then c u else a + c' u, fun u hu => ?_, fun u hu v hv huv => ?_⟩
  · beta_reduce
    split_ifs with h
    · have := h1 u h; omega
    · have := h1' u ((mem_union.1 hu).resolve_left h); omega
  · beta_reduce
    split_ifs with h h' h'
    · exact h2 u h v h' huv
    · have := h1 u h; omega
    · have := h1 v h'; omega
    · have := h2' u ((mem_union.1 hu).resolve_left h) v ((mem_union.1 hv).resolve_left h') huv
      omega

lemma col_biUnion {n k a : ℕ} {G : SimpleGraph (Fin n)} {J : Fin a → Finset (Fin n)}
    (h : ∀ j, Col G k (J j)) : Col G (a * k) (univ.biUnion J) := by
  choose c h1 h2 using h
  let idx : Fin n → ℕ := fun u => if h : ∃ j, u ∈ J j then h.choose.1 else 0
  let col : Fin n → ℕ := fun u => if h : ∃ j, u ∈ J j then c h.choose u else 0
  have key : ∀ u ∈ univ.biUnion J, ∃ j : Fin a, u ∈ J j ∧ idx u = j ∧ col u = c j u := by
    intro u hu
    have hex : ∃ j, u ∈ J j := by simpa using hu
    exact ⟨hex.choose, hex.choose_spec, dite_eq_left hex, dite_eq_left hex⟩
  refine ⟨fun u => idx u * k + col u, fun u hu => ?_, fun u hu v hv huv heq => ?_⟩
  · obtain ⟨j, hj, e1, e2⟩ := key u hu
    have := h1 j u hj
    beta_reduce
    rw [e1, e2]
    calc j.1 * k + c j u < (j.1 + 1) * k := by rw [add_mul, one_mul]; omega
      _ ≤ a * k := Nat.mul_le_mul_right _ j.2
  · obtain ⟨j, hj, e1, e2⟩ := key u hu
    obtain ⟨i, hi, e3, e4⟩ := key v hv
    beta_reduce at heq
    rw [e1, e2, e3, e4] at heq
    have hu' := h1 j u hj
    have hv' := h1 i v hi
    have hk : 0 < k := by omega
    have hij : j.1 = i.1 := by
      have := congrArg (· / k) heq
      simpa [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hu', Nat.div_eq_of_lt hv']
        using this
    have hij := Fin.ext hij
    subst hij
    exact h2 j u hj v hi huv (by omega)

/-- Peeling to the `D`-core preserves `D`-colourability after deletions in the core. -/
lemma exists_core {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) (S : Finset (Fin n)) :
    ∃ P ⊆ S, (∀ y ∈ P, D ≤ #{x ∈ P | G.Adj x y}) ∧
      ∀ W ⊆ P, Col G D (P \ W) → Col G D (S \ W) := by
  induction h : #S generalizing S with
  | zero =>
    rw [card_eq_zero] at h
    subst h
    exact ⟨∅, Subset.rfl, by simp, fun _ _ h => h⟩
  | succ k ih =>
    by_cases hall : ∀ y ∈ S, D ≤ #{x ∈ S | G.Adj x y}
    · exact ⟨S, Subset.rfl, hall, fun _ _ h => h⟩
    push Not at hall
    obtain ⟨y, hy, hdeg⟩ := hall
    obtain ⟨P, hP, h1, h2⟩ := ih (S.erase y) (by rw [card_erase_of_mem hy]; omega)
    refine ⟨P, hP.trans (erase_subset _ _), h1, fun W hW hcol => ?_⟩
    obtain ⟨c, hc1, hc2⟩ := h2 W hW hcol
    obtain ⟨a, ha, hane⟩ : ∃ a ∈ range D, a ∉ image c {x ∈ S | G.Adj x y} := by
      by_contra hcon
      push Not at hcon
      have := (card_le_card hcon).trans card_image_le
      rw [card_range] at this
      omega
    have hmem : ∀ u ∈ S \ W, u ≠ y → u ∈ S.erase y \ W := fun u hu huy =>
      mem_sdiff.2 ⟨mem_erase.2 ⟨huy, (mem_sdiff.1 hu).1⟩, (mem_sdiff.1 hu).2⟩
    have hav : ∀ u ∈ S, G.Adj u y → c u ≠ a := fun u hu huy h =>
      hane (mem_image.2 ⟨u, mem_filter.2 ⟨hu, huy⟩, h⟩)
    refine ⟨fun u => if u = y then a else c u, fun u hu => ?_, fun u hu v hv huv => ?_⟩
    · beta_reduce
      split_ifs with huy
      · exact mem_range.1 ha
      · exact hc1 u (hmem u hu huy)
    · beta_reduce
      split_ifs with huy hvy hvy
      · exact absurd (huy.trans hvy.symm) huv.ne
      · subst huy; exact (hav v (mem_sdiff.1 hv).1 huv.symm).symm
      · subst hvy; exact hav u (mem_sdiff.1 hu).1 huv
      · exact hc2 u (hmem u hu huy) v (hmem v hv hvy) huv

/-- The deletion estimate: deleting at most `η |S| + B u_q(S)` vertices leaves a `k`-colourable
graph. -/
def DeletionBound (q k : ℕ) (η B : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
    ∃ W ⊆ S, Col G k (S \ W) ∧ (#W : ℝ) ≤ η * #S + B * cost G q S

lemma DeletionBound.mono {q k : ℕ} {η η' B : ℝ} (h : DeletionBound q k η B) (hη : η ≤ η') :
    DeletionBound q k η' B := by
  intro n G S
  obtain ⟨W, h1, h2, h3⟩ := h n G S
  exact ⟨W, h1, h2, h3.trans (by gcongr)⟩

/-- One dicolour: peel to minimum degree sixteen. -/
lemma deletionBound_one : DeletionBound 1 16 0 1 := by
  intro n G S
  obtain ⟨P, hP, hdeg, hcol⟩ := exists_core G 16 S
  refine ⟨P, hP, hcol P Subset.rfl (by rw [sdiff_self]; exact col_empty G), ?_⟩
  rw [zero_mul, zero_add, one_mul]
  refine le_trans ?_ (cost_mono le_rfl G hP)
  let f₀ : Fin n → Fin 1 := fun _ => 0
  have h1 : psucc G 1 P ≤ pr fun σ => Acyc (oarc (monoG G P f₀) σ) := by
    refine pr_mono ?_
    rintro σ ⟨f, hf⟩
    rwa [show f = f₀ from Subsingleton.elim _ _] at hf
  have h2 : 2 * 4 * #P ≤ ecount (monoG G P f₀) := by
    have h3 := sum_deg (monoG G P f₀)
    have h4 : #P * 16 ≤ ∑ x ∈ P, deg (monoG G P f₀) x := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => (hdeg x hx).trans (card_le_card fun y hy => ?_)
      have hy := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_univ _, hy.2, hy.1, hx, rfl⟩
    have h5 : ∑ x ∈ P, deg (monoG G P f₀) x ≤ ∑ x, deg (monoG G P f₀) x :=
      sum_le_sum_of_subset (subset_univ _)
    omega
  have h3 := h1.trans (pr_acyc_le (monoG G P f₀) P (fun x y h => h.2.2.1) 4 h2)
  have h4 : ((3 : ℝ) / 2 ^ 4) ^ #P ≤ Real.exp (-#P) := by
    have : (3 : ℝ) / 2 ^ 4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
      nlinarith [Real.exp_one_lt_d9]
    calc _ ≤ Real.exp (-1) ^ #P := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h5 := Real.log_le_log (psucc_pos le_rfl G P) (h3.trans h4)
  rw [Real.log_exp] at h5
  unfold cost
  linarith

/-- One reduction of the palette on a graph of minimum degree at least `D`. -/
lemma one_step {q : ℕ} (hq : 1 ≤ q) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {k : ℕ} {η B : ℝ}, 0 ≤ η → 0 ≤ B →
    DeletionBound q k η B → ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (D : ℕ),
      3 ≤ D → (∀ y ∈ P, D ≤ #{x ∈ P | G.Adj x y}) →
      ∃ W ⊆ P, Col G ((q + 1) * k) (P \ W) ∧
        (#W : ℝ) ≤ (η + A * (1 + B) * (Real.log D ^ 2 / D)) * #P + max 1 B * cost G (q + 1) P := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 24 * (q + 1) ≤ 2 ^ b := ⟨24 * (q + 1), Nat.lt_two_pow_self.le⟩
  set E : ℝ := 4 * (1 + 4 * b) + 1 with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨E + q + 3, by positivity, ?_⟩
  intro k η B hη hB hdel n G P D hD hdeg
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hcost := cost_nonneg G (q + 1) P
  set x := Real.log D with hx
  have hx1 : 1 ≤ x := by
    rw [hx, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hratio : 0 ≤ x ^ 2 / D := by positivity
  rcases P.eq_empty_or_nonempty with rfl | hP
  · refine ⟨∅, Subset.rfl, col_empty G, ?_⟩
    have : 0 ≤ max 1 B * cost G (q + 1) ∅ := mul_nonneg (le_trans hB (le_max_right _ _)) hcost
    simpa using this
  have hPD : (D : ℝ) ≤ #P := by
    obtain ⟨y, hy⟩ := hP
    exact_mod_cast (hdeg y hy).trans (card_le_card (filter_subset _ _))
  set y : ℝ := D / (2 * x) with hy
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ (by linarith), one_mul]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D / 2 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    linarith [Real.log_two_lt_d9]
  set m := ⌊y⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_floor_iff y |>.2 hy1
  have hmy : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hmy' : y < m + 1 := Nat.lt_floor_add_one y
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hinv : 1 / (m : ℝ) ≤ 4 * x / D := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : (D : ℝ) = y * (2 * x) := by rw [hy]; field_simp
    nlinarith
  have hexp : Real.exp (-(D / m)) ≤ x / D := by
    have h1 : 2 * x ≤ D / m := by
      rw [le_div_iff₀ (by linarith)]
      calc 2 * x * m ≤ 2 * x * y := by gcongr
        _ = D := by rw [hy]; field_simp
    calc Real.exp (-(D / m)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / D := by rw [Real.exp_neg, hx, Real.exp_log (by linarith), one_div]
      _ ≤ _ := by gcongr
  have hz : #P * ((1 + 4 * b) / m + Real.exp (-(D / m))) ≤ #P * (E * (x / D)) := by
    gcongr
    calc (1 + 4 * (b : ℝ)) / m + Real.exp (-(D / m))
        = (1 + 4 * b) * (1 / m) + Real.exp (-(D / m)) := by ring
      _ ≤ (1 + 4 * b) * (4 * x / D) + x / D := by gcongr
      _ = _ := by rw [hE]; ring
  have hxx : x / D ≤ x ^ 2 / D := by gcongr; nlinarith
  have hoD : 1 / (D : ℝ) ≤ x ^ 2 / D := by gcongr; nlinarith
  rcases exists_fixed_record hq G P hP (by omega) hdeg hb hm1 hz with hbig | ⟨J, hJ, hJd, hJc, hJs⟩
  · refine ⟨P, Subset.rfl, by rw [sdiff_self]; exact col_empty G, ?_⟩
    have h1 : cost G (q + 1) P ≤ max 1 B * cost G (q + 1) P := by
      nlinarith [le_max_left 1 B]
    have h2 : 0 ≤ (η + (E + q + 3) * (1 + B) * (x ^ 2 / D)) * #P := by positivity
    linarith
  choose W hW hWc hWs using fun j => hdel n G (J j)
  refine ⟨(P \ univ.biUnion J) ∪ univ.biUnion W, ?_, ?_, ?_⟩
  · refine union_subset sdiff_subset (biUnion_subset.2 fun j _ => (hW j).trans (hJ j))
  · refine (col_biUnion hWc).mono fun u hu => ?_
    obtain ⟨huP, huW⟩ := mem_sdiff.1 hu
    rw [mem_union, not_or] at huW
    have hJu : u ∈ univ.biUnion J := by
      by_contra h
      exact huW.1 (mem_sdiff.2 ⟨huP, h⟩)
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hJu
    exact mem_biUnion.2 ⟨j, mem_univ _, mem_sdiff.2 ⟨hj, fun h =>
      huW.2 (mem_biUnion.2 ⟨j, mem_univ _, h⟩)⟩⟩
  · have h1 : (#((P \ univ.biUnion J) ∪ univ.biUnion W) : ℝ) ≤
        #(P \ univ.biUnion J) + ∑ j, (#(W j) : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have h2 : ∑ j, (#(J j) : ℝ) ≤ #P := by
      have : ∑ j, #(J j) ≤ #P := by
        rw [← card_biUnion fun i _ j _ hij => hJd i j hij]
        exact card_le_card (biUnion_subset.2 fun j _ => hJ j)
      exact_mod_cast this
    have h3 : ∑ j, (#(W j) : ℝ) ≤ η * #P + B * ∑ j, cost G q (J j) := by
      calc _ ≤ ∑ j, (η * #(J j) + B * cost G q (J j)) := sum_le_sum fun j _ => hWs j
        _ = η * ∑ j, (#(J j) : ℝ) + B * ∑ j, cost G q (J j) := by
            rw [sum_add_distrib, mul_sum, mul_sum]
        _ ≤ _ := by gcongr
    have hP0 : (0 : ℝ) ≤ #P := by positivity
    have h4 : Real.log 2 ≤ #P * (x ^ 2 / D) := by
      have : 1 ≤ #P * (x ^ 2 / D) := by
        calc (1 : ℝ) ≤ D * (1 / D) := by field_simp; exact le_rfl
          _ ≤ _ := by gcongr
      linarith [Real.log_two_lt_d9]
    have h5 : ∑ j, cost G q (J j) ≤ cost G (q + 1) P + (E + q + 3) * (#P * (x ^ 2 / D)) := by
      refine hJs.trans ?_
      have e1 : #P * (E * (x / D)) * Real.log D = E * (#P * (x ^ 2 / D)) := by rw [← hx]; ring
      have e2 : ((q : ℝ) + 2) * #P / D = (q + 2) * (#P * (1 / D)) := by ring
      have e3 : ((q : ℝ) + 2) * (#P * (1 / D)) ≤ (q + 2) * (#P * (x ^ 2 / D)) := by gcongr
      rw [e1, e2]
      linarith
    have h6 : B * ∑ j, cost G q (J j) ≤ max 1 B * cost G (q + 1) P +
        B * ((E + q + 3) * (#P * (x ^ 2 / D))) := by
      calc _ ≤ B * (cost G (q + 1) P + (E + q + 3) * (#P * (x ^ 2 / D))) := by gcongr
        _ = B * cost G (q + 1) P + B * ((E + q + 3) * (#P * (x ^ 2 / D))) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    have h7 : (#(P \ univ.biUnion J) : ℝ) ≤ (E + q + 3) * (#P * (x ^ 2 / D)) := by
      refine hJc.trans ?_
      calc #P * (E * (x / D)) = E * (#P * (x / D)) := by ring
        _ ≤ (E + q + 3) * (#P * (x ^ 2 / D)) := by gcongr; linarith
    calc _ ≤ _ := h1
      _ ≤ (E + q + 3) * (#P * (x ^ 2 / D)) + (η * #P + (max 1 B * cost G (q + 1) P +
          B * ((E + q + 3) * (#P * (x ^ 2 / D))))) := by linarith
      _ = _ := by ring

/-- Repeating the reduction inside the deleted set. -/
lemma iterate_step {n : ℕ} (G : SimpleGraph (Fin n)) {q k' Dmin Dmax : ℕ} {ρ b' : ℝ}
    (hρ : 0 ≤ ρ) (hb' : 0 ≤ b')
    (hstep : ∀ D, Dmin ≤ D → D ≤ Dmax → ∀ P : Finset (Fin n),
      (∀ y ∈ P, D ≤ #{x ∈ P | G.Adj x y}) → ∃ W ⊆ P, Col G k' (P \ W) ∧
        (#W : ℝ) ≤ ρ * #P + b' * cost G (q + 1) P) (m : ℕ) :
    ∀ K, K ≤ Dmax → Dmin + m * k' ≤ K → ∀ S : Finset (Fin n), ∃ W ⊆ S, Col G K (S \ W) ∧
      (#W : ℝ) ≤ ρ ^ m * #S + b' * (∑ i ∈ range m, ρ ^ i) * cost G (q + 1) S := by
  induction m with
  | zero =>
    intro K _ _ S
    exact ⟨S, Subset.rfl, by rw [sdiff_self]; exact col_empty G, by simp⟩
  | succ m ih =>
    intro K hK1 hK2 S
    have hK2' : Dmin + m * k' + k' ≤ K := by
      rw [add_mul, one_mul] at hK2; omega
    obtain ⟨P, hP, hdeg, hcol⟩ := exists_core G K S
    obtain ⟨W₁, hW₁, hc₁, hs₁⟩ := hstep K (by omega) hK1 P hdeg
    obtain ⟨W, hW, hc, hs⟩ := ih (K - k') (by omega) (by omega) W₁
    refine ⟨W, hW.trans (hW₁.trans hP), hcol W (hW.trans hW₁) ?_, ?_⟩
    · have h1 := hc₁.union hc
      rw [show k' + (K - k') = K by omega] at h1
      refine h1.mono fun u hu => ?_
      rw [mem_sdiff] at hu
      rw [mem_union, mem_sdiff, mem_sdiff]
      by_cases h : u ∈ W₁
      · exact Or.inr ⟨h, hu.2⟩
      · exact Or.inl ⟨hu.1, h⟩
    · have hq : 1 ≤ q + 1 := by omega
      have e1 : cost G (q + 1) W₁ ≤ cost G (q + 1) S := cost_mono hq G (hW₁.trans hP)
      have e2 : cost G (q + 1) P ≤ cost G (q + 1) S := cost_mono hq G hP
      have e3 : (#P : ℝ) ≤ #S := by exact_mod_cast card_le_card hP
      have hsum : 0 ≤ ∑ i ∈ range m, ρ ^ i := sum_nonneg fun _ _ => by positivity
      calc (#W : ℝ) ≤ ρ ^ m * #W₁ + b' * (∑ i ∈ range m, ρ ^ i) * cost G (q + 1) W₁ := hs
        _ ≤ ρ ^ m * (ρ * #S + b' * cost G (q + 1) S) +
            b' * (∑ i ∈ range m, ρ ^ i) * cost G (q + 1) S := by
          gcongr
          exact hs₁.trans (by gcongr)
        _ = _ := by rw [sum_range_succ, pow_succ]; ring

open Filter

/-! ## Iterated logarithms -/

lemma tendsto_iter_log (j : ℕ) : Tendsto (Real.log^[j]) atTop atTop := by
  induction j with
  | zero => exact tendsto_id
  | succ j ih => rw [Function.iterate_succ]; exact ih.comp Real.tendsto_log_atTop

lemma iter_log_mono (j : ℕ) : ∀ᶠ a in atTop, ∀ b, a ≤ b → Real.log^[j] a ≤ Real.log^[j] b := by
  induction j with
  | zero => exact Eventually.of_forall fun a b h => h
  | succ j ih =>
    filter_upwards [Real.tendsto_log_atTop.eventually ih, eventually_gt_atTop 0] with a ha h0 b hab
    simp only [Function.iterate_succ, Function.comp]
    exact ha _ (Real.log_le_log h0 hab)

lemma iter_log_le_self (j : ℕ) : ∀ᶠ a in atTop, Real.log^[j] a ≤ a := by
  induction j with
  | zero => exact Eventually.of_forall fun a => le_rfl
  | succ j ih =>
    filter_upwards [Real.tendsto_log_atTop.eventually ih, eventually_gt_atTop 0] with a ha h0
    simp only [Function.iterate_succ, Function.comp]
    linarith [Real.log_le_sub_one_of_pos h0]

lemma iter_log_sqrt (j : ℕ) : ∀ᶠ y in atTop, ∀ z, √y ≤ z →
    1 / 2 * Real.log^[j + 1] y ≤ Real.log^[j + 1] z := by
  induction j with
  | zero =>
    filter_upwards [eventually_gt_atTop 0] with y hy z hz
    have h1 := Real.log_le_log (Real.sqrt_pos.2 hy) hz
    rw [Real.log_sqrt hy.le] at h1
    simp only [zero_add, Function.iterate_one]
    linarith
  | succ j ih =>
    filter_upwards [Real.tendsto_log_atTop.eventually ih, eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually_ge_atTop 4] with y hy h0 h4 z hz
    have h1 := Real.log_le_log (Real.sqrt_pos.2 h0) hz
    rw [Real.log_sqrt h0.le] at h1
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine hy _ (le_trans ?_ h1)
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith

/-- The palette `k = ⌈A ln x / L_{j+1}(x)⌉` used at each level. -/
lemma palette_choice {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log^[j + 1] x ∧ ∃ k : ℕ, M ≤ k ∧ 1 ≤ k ∧
      2 * Real.log x ≤ c * (k * Real.log^[j] k) ∧
      (k : ℝ) * Real.log^[j + 1] x ≤ (A + 1) * Real.log x := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  refine ⟨4 / c, by positivity, ?_⟩
  set A := 4 / c with hA
  have hA0 : 0 < A := by positivity
  have hsq : Tendsto (fun y : ℝ => √y) atTop atTop := Real.tendsto_sqrt_atTop
  have hlog : ∀ᶠ y : ℝ in atTop, Real.log y ≤ A * √y := by
    have := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound hA0
    filter_upwards [this, eventually_ge_atTop 1] with y hy h1
    rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (by positivity),
      ← Real.sqrt_eq_rpow] at hy
    exact hy
  have main : ∀ᶠ y : ℝ in atTop, 1 ≤ Real.log^[i + 1] y ∧ ∃ k : ℕ, M ≤ k ∧ 1 ≤ k ∧
      2 * y ≤ c * (k * Real.log^[i + 1] k) ∧ (k : ℝ) * Real.log^[i + 1] y ≤ (A + 1) * y := by
    filter_upwards [(tendsto_iter_log (i + 1)).eventually_ge_atTop 1, iter_log_sqrt i,
      Real.tendsto_log_atTop.eventually (iter_log_le_self i), hlog,
      hsq.eventually_ge_atTop (M + 1 : ℝ), eventually_ge_atTop 1] with y h1 h2 h3 h4 h5 h6
    refine ⟨h1, ?_⟩
    set l := Real.log^[i + 1] y with hl
    have hly : l ≤ Real.log y := by rw [hl, Function.iterate_succ_apply]; exact h3
    have hl0 : 0 < l := by linarith
    have hsqrt : √y ≤ A * y / l := by
      rw [le_div_iff₀ hl0]
      calc √y * l ≤ √y * (A * √y) := by gcongr; exact hly.trans h4
        _ = A * (√y * √y) := by ring
        _ = A * y := by rw [Real.mul_self_sqrt (by linarith)]
    have hk := Nat.le_ceil (A * y / l)
    have hk' := Nat.ceil_lt_add_one (show 0 ≤ A * y / l by positivity)
    set k := ⌈A * y / l⌉₊
    have hkM : (M : ℝ) + 1 ≤ k := by linarith
    refine ⟨k, ?_, ?_, ?_, ?_⟩
    · have : ((M + 1 : ℕ) : ℝ) ≤ k := by push_cast; exact hkM
      have := Nat.cast_le.1 this
      omega
    · have : ((M + 1 : ℕ) : ℝ) ≤ k := by push_cast; exact hkM
      have := Nat.cast_le.1 this
      omega
    · have h7 := h2 k (hsqrt.trans hk)
      calc 2 * y = c * (A * y / l * (1 / 2 * l)) := by rw [hA]; field_simp; norm_num
        _ ≤ _ := by gcongr
    · have h7 : (A * y / l + 1) * l = A * y + l := by field_simp
      have h8 : l ≤ y :=
        hly.trans (by linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith)])
      nlinarith
  filter_upwards [Real.tendsto_log_atTop.eventually main] with x hx
  rw [Function.iterate_succ_apply]
  exact hx

/-- The one-step coefficient is eventually at most `K^(-1/2)`. -/
lemma coefficient_small (C : ℝ) : ∀ᶠ K : ℝ in atTop,
    1 / K + C * (Real.log K ^ 2 / K) ≤ Real.exp (-(Real.log K / 2)) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y ^ 2 / (1 * y + 0)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h2 : Tendsto (fun y : ℝ => 1 / y + 4 * C * (Real.log y ^ 2 / (1 * y + 0))) atTop
      (nhds (0 + 4 * C * 0)) := by
    refine Tendsto.add ?_ (h1.const_mul _)
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).congr fun y => (one_div y).symm
  have hlt : 0 + 4 * C * 0 < 1 := by norm_num
  have h3 : ∀ᶠ y : ℝ in atTop, 1 / y + 4 * C * (Real.log y ^ 2 / (1 * y + 0)) < 1 :=
    h2.eventually_lt_const hlt
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h3, eventually_gt_atTop 0] with K hK h0
  have hs : 0 < √K := Real.sqrt_pos.2 h0
  have hsK : √K * √K = K := Real.mul_self_sqrt h0.le
  have he : Real.exp (-(Real.log K / 2)) = 1 / √K := by
    rw [Real.exp_neg, ← Real.log_sqrt h0.le, Real.exp_log hs, one_div]
  rw [he, le_div_iff₀ hs]
  rw [Real.log_sqrt h0.le] at hK
  have alg : ∀ r l : ℝ, 0 < r → (1 / (r * r) + C * (l ^ 2 / (r * r))) * r =
      1 / r + 4 * C * ((l / 2) ^ 2 / (1 * r + 0)) := by
    intro r l hr
    field_simp
    ring
  have h4 := alg (√K) (Real.log K) hs
  rw [hsK] at h4
  calc (1 / K + C * (Real.log K ^ 2 / K)) * √K
      = 1 / √K + 4 * C * ((Real.log K / 2) ^ 2 / (1 * √K + 0)) := h4
    _ ≤ 1 := hK.le

/-- Passing from palettes for `q` dicolours to palettes for `q + 1` dicolours. -/
lemma deletionBound_succ {q : ℕ} (hq : 1 ≤ q) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ k : ℕ, 1 ≤ k → 4 * ((q + 1) * k) ≤ K →
      DeletionBound q k (1 / K) B →
      DeletionBound (q + 1) K (Real.exp (-(K * Real.log K / (8 * ((q + 1) * k)))))
        (2 * max 1 B) := by
  obtain ⟨A, hA, hstep⟩ := one_step hq
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (coefficient_small (2 * (A * (1 + B))))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 h1
  refine ⟨max K₀ 6, fun K hK k hk hkK hdel => ?_⟩
  have hK6 : 6 ≤ K := (le_max_right _ _).trans hK
  have hcoef := hK₀ K ((le_max_left _ _).trans hK)
  have hK6' : (6 : ℝ) ≤ K := by exact_mod_cast hK6
  set k' := (q + 1) * k with hk'
  have hk'1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.2 (by positivity)
  set m := K / (2 * k') with hm
  have hmK : 2 * (m * k') ≤ K := by
    have := Nat.div_mul_le_self K (2 * k')
    rw [← hm] at this
    calc 2 * (m * k') = m * (2 * k') := by ring
      _ ≤ K := this
  have hmK' : (K : ℝ) ≤ 4 * k' * m := by
    have h2 := Nat.lt_div_mul_add (a := K) (show 0 < 2 * k' by omega)
    rw [← hm] at h2
    have h3 : K ≤ 4 * k' * m := by nlinarith
    exact_mod_cast h3
  set x := Real.log K with hx
  have hx1 : 1 ≤ x := by
    rw [hx, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set ρ := Real.exp (-(x / 2)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ2 : ρ ≤ 1 / 2 := by
    have h2 : ρ ^ 2 = 1 / K := by
      rw [hρ, ← Real.exp_nat_mul]
      rw [show ((2 : ℕ) : ℝ) * -(x / 2) = -x by push_cast; ring, Real.exp_neg, hx,
        Real.exp_log (by linarith), one_div]
    have h3 : 1 / (K : ℝ) ≤ (1 / 2) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact (pow_le_pow_iff_left₀ hρ0.le (by norm_num) two_ne_zero).1 (h2.le.trans h3)
  intro n G S
  have hit := iterate_step G (q := q) (k' := k') (Dmin := K - m * k') (Dmax := K) hρ0.le
    (b' := max 1 B) (by positivity) ?_ m K le_rfl (by omega) S
  · obtain ⟨W, hW, hc, hs⟩ := hit
    refine ⟨W, hW, hc, hs.trans ?_⟩
    have hgeom : ∑ i ∈ range m, ρ ^ i ≤ 2 := by
      calc ∑ i ∈ range m, ρ ^ i ≤ ∑ i ∈ range m, (1 / 2 : ℝ) ^ i := by gcongr
        _ ≤ 2 := sum_geometric_two_le m
    have hpow : ρ ^ m ≤ Real.exp (-(K * x / (8 * ((q + 1) * k)))) := by
      rw [hρ, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have hkr : ((q : ℝ) + 1) * k = k' := by rw [hk']; push_cast; ring
      have hk0 : (0 : ℝ) < k' := by exact_mod_cast hk'1
      rw [hkr]
      have : K * x / (8 * k') ≤ m * (x / 2) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hcost := cost_nonneg G (q + 1) S
    calc _ ≤ Real.exp (-(K * x / (8 * ((q + 1) * k)))) * #S +
          max 1 B * 2 * cost G (q + 1) S := by gcongr
      _ = _ := by ring
  · intro D hD1 hD2 P hdeg
    have hD3 : K ≤ 2 * D := by omega
    obtain ⟨W, hW, hc, hs⟩ := hstep (by positivity) hB hdel G P D (by omega) hdeg
    refine ⟨W, hW, hc, hs.trans ?_⟩
    gcongr
    refine le_trans ?_ hcoef
    have hD0 : (0 : ℝ) < D := by
      have : 0 < D := by omega
      exact_mod_cast this
    have hD1' : (1 : ℝ) ≤ D := by
      have : 1 ≤ D := by omega
      exact_mod_cast this
    have hD2' : (D : ℝ) ≤ K := by exact_mod_cast hD2
    have hD3' : (K : ℝ) ≤ 2 * D := by exact_mod_cast hD3
    have hl0 : 0 ≤ Real.log D := Real.log_nonneg hD1'
    have hl1 : Real.log D ≤ x := Real.log_le_log hD0 hD2'
    have h5 : Real.log D ^ 2 / D ≤ 2 * (x ^ 2 / K) := by
      calc Real.log D ^ 2 / D ≤ x ^ 2 / D := by gcongr
        _ ≤ _ := by
          rw [mul_div_assoc', div_le_div_iff₀ hD0 (by linarith)]
          nlinarith [sq_nonneg x]
    calc 1 / (K : ℝ) + A * (1 + B) * (Real.log D ^ 2 / D)
        ≤ 1 / K + A * (1 + B) * (2 * (x ^ 2 / K)) := by gcongr
      _ = _ := by ring

/-- **The deletion estimate for every fixed palette.** For `q = j + 1 ≥ 2` there are `c, B > 0`
such that for all large `K`, deleting at most `n exp(-c K L_{q-1}(K)) + B u_q` vertices leaves an
ordinarily `K`-colourable graph. -/
theorem deletion_estimate (j : ℕ) (hj : 1 ≤ j) : ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ K₀ : ℕ,
    ∀ K : ℕ, K₀ ≤ K → DeletionBound (j + 1) K (Real.exp (-(c * (K * Real.log^[j] K)))) B := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨K₀, hK₀⟩ := deletionBound_succ (q := 1) le_rfl (B := 1) zero_le_one
    refine ⟨1 / 256, 2 * max 1 1, by norm_num, by norm_num, max K₀ 128, fun K hK => ?_⟩
    have hK2 : 128 ≤ K := (le_max_right _ _).trans hK
    refine (hK₀ K ((le_max_left _ _).trans hK) 16 (by norm_num) (by omega)
      (deletionBound_one.mono (by positivity))).mono (le_of_eq ?_)
    congr 1
    rw [Function.iterate_one]
    push_cast
    ring
  | succ j hj ih =>
    obtain ⟨c, B, hc, hB, K₁, hK₁⟩ := ih
    obtain ⟨A, hA, hpal⟩ := palette_choice hj hc K₁
    obtain ⟨K₂, hK₂⟩ := deletionBound_succ (q := j + 1) (by omega) hB.le
    have hsmall : ∀ᶠ x : ℝ in atTop, 4 * ((j : ℝ) + 2) * ((A + 1) * Real.log x) ≤ x := by
      have := (Real.isLittleO_log_id_atTop).bound
        (show 0 < 1 / (4 * ((j : ℝ) + 2) * (A + 1)) by positivity)
      filter_upwards [this, eventually_ge_atTop 1] with x hx h1
      rw [Real.norm_of_nonneg (Real.log_nonneg h1), id, Real.norm_of_nonneg (by linarith)] at hx
      calc _ = 4 * ((j : ℝ) + 2) * (A + 1) * Real.log x := by ring
        _ ≤ 4 * ((j : ℝ) + 2) * (A + 1) * (1 / (4 * ((j : ℝ) + 2) * (A + 1)) * x) := by gcongr
        _ = x := by field_simp
    obtain ⟨K₃, hK₃⟩ := eventually_atTop.1
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hpal.and hsmall))
    refine ⟨1 / (8 * ((j + 2) * (A + 1))), 2 * max 1 B, by positivity, by positivity,
      max (max K₂ K₃) 1, fun K hK => ?_⟩
    have hK1 : 1 ≤ K := (le_max_right _ _).trans hK
    have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    obtain ⟨⟨hl1, k, hkK₁, hk1, hka, hkb⟩, hs⟩ :=
      hK₃ K ((le_max_right _ _).trans ((le_max_left _ _).trans hK))
    set l := Real.log^[j + 1] (K : ℝ)
    set x := Real.log (K : ℝ)
    have hx0 : 0 ≤ x := Real.log_nonneg hK1'
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkl : (k : ℝ) ≤ (A + 1) * x := by nlinarith
    have hdel : DeletionBound (j + 1) k (1 / K) B := by
      refine (hK₁ k hkK₁).mono ?_
      rw [one_div, ← Real.exp_log (show (0 : ℝ) < K by linarith), ← Real.exp_neg]
      apply Real.exp_le_exp.2
      linarith
    have h4 : 4 * ((j + 1 + 1) * k) ≤ K := by
      have : (4 : ℝ) * ((j + 1 + 1) * k) ≤ K := by
        calc (4 : ℝ) * ((j + 1 + 1) * k) = 4 * (j + 2) * k := by ring
          _ ≤ 4 * (j + 2) * ((A + 1) * x) := by gcongr
          _ ≤ K := hs
      exact_mod_cast this
    refine (hK₂ K ((le_max_left _ _).trans ((le_max_left _ _).trans hK)) k hk1 h4 hdel).mono ?_
    apply Real.exp_le_exp.2
    have hk0 : (0 : ℝ) < k := by linarith
    have : 1 / (8 * ((j + 2) * (A + 1))) * (K * l) ≤ K * x / (8 * (((j + 1 : ℕ) + 1) * k)) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      calc (K : ℝ) * l * (8 * ((j + 1 + 1) * k)) = 8 * (j + 2) * K * (k * l) := by ring
        _ ≤ 8 * (j + 2) * K * ((A + 1) * x) := by gcongr
        _ = _ := by ring
    linarith

/-! ## Graphs whose orientations are all dicolourable -/

lemma dicolOn_univ_of_max {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (hG : maxDichromaticNumber G ≤ q) {n : ℕ} (e : V ≃ Fin n) (σ : Fin n × Fin n → Bool) :
    DicolOn (G.comap e.symm) q univ σ := by
  let O : Orientation G :=
    { arc := fun u v => oarc (G.comap e.symm) σ (e u) (e v)
      adj_of_arc := fun h => by simpa using h.1
      arc_or_arc := fun {u v} h => by
        have h' : (G.comap e.symm).Adj (e u) (e v) := by simpa using h
        by_cases h1 : oarc (G.comap e.symm) σ (e u) (e v)
        · exact Or.inl h1
        · exact Or.inr ((oarc_total h').2 h1)
      asymm := fun h h' => (oarc_total h.1).1 h' h }
  obtain ⟨f, hf⟩ := O.exists_dicolouring
  refine ⟨fun x => Fin.castLE (O.dichromaticNumber_le_max.trans hG) (f (e.symm x)), ?_⟩
  intro v hv
  refine hf (e.symm v) (Relation.TransGen.lift e.symm (fun a b hab => ⟨?_, ?_⟩) v v hv)
  · change oarc (G.comap e.symm) σ (e (e.symm a)) (e (e.symm b))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact ⟨hab.1.1, hab.2⟩
  · exact Fin.castLE_injective _ hab.1.2.2.2

lemma colorable_of_deletionBound {V : Type*} [Fintype V] {G : SimpleGraph V} {q K : ℕ}
    (hG : maxDichromaticNumber G ≤ q) {η B : ℝ} (h : DeletionBound q K η B)
    (hη : η * Fintype.card V < 1) : G.Colorable K := by
  let e := Fintype.equivFin V
  obtain ⟨W, -, ⟨c, hc1, hc2⟩, hs⟩ := h _ (G.comap e.symm) univ
  have h0 : cost (G.comap e.symm) q univ = 0 := by
    rw [cost, psucc, pr_eq_one fun σ => dicolOn_univ_of_max hG e σ]
    simp
  rw [h0, mul_zero, add_zero, card_univ, Fintype.card_fin] at hs
  have hW : W = ∅ := by
    rw [← card_eq_zero]
    have : (#W : ℝ) < 1 := lt_of_le_of_lt hs hη
    have : #W < 1 := by exact_mod_cast this
    omega
  subst hW
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c (e v), hc1 _ (by simp)⟩) ?_⟩
  intro u v huv heq
  exact hc2 (e u) (by simp) (e v) (by simp) (by simpa using huv) (congrArg Fin.val heq)

/-- **Order bound for a fixed dichromatic number** (`fixed-palette-order-bound.md`). For fixed
`q ≥ 2` there is `C_q` such that every sufficiently large `n`-vertex graph with `δ(G) ≤ q` has
`χ(G) ≤ C_q ln n / L_q(n)`, where `L_q` is the `q`-fold natural logarithm. -/
theorem fixed_palette_order_bound (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → maxDichromaticNumber G ≤ q →
      ∀ s : ℕ, G.chromaticNumber = s →
        0 < Real.log^[q] (Fintype.card V) ∧
        (s : ℝ) ≤ C * Real.log (Fintype.card V) / Real.log^[q] (Fintype.card V) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
  have hj : 1 ≤ j := by omega
  obtain ⟨c, B, hc, hB, K₀, hK₀⟩ := deletion_estimate j hj
  obtain ⟨A, hA, hpal⟩ := palette_choice hj hc K₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hpal)
  refine ⟨A + 1, by linarith, max N 2, fun {V} _ G hn hG s hs => ?_⟩
  obtain ⟨hl, k, hk, -, hka, hkb⟩ := hN _ ((le_max_left _ _).trans hn)
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ)
  refine ⟨by linarith, ?_⟩
  have hcol : G.Colorable k := by
    refine colorable_of_deletionBound hG (hK₀ k hk) ?_
    calc Real.exp (-(c * (k * Real.log^[j] k))) * n ≤ Real.exp (-(2 * Real.log n)) * n := by
          gcongr
      _ = 1 / n := by
          rw [two_mul, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith)]
          field_simp
      _ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hsk : s ≤ k := by
    have := hcol.chromaticNumber_le
    rw [hs] at this
    exact_mod_cast this
  rw [le_div_iff₀ (by linarith)]
  calc (s : ℝ) * _ ≤ k * _ := by gcongr
    _ ≤ _ := hkb

/-- The equivalent exponential form `n ≥ exp(c_q (s-1) L_{q-1}(s-1))` for large `s = χ(G)`. -/
theorem fixed_palette_exponential_bound (q : ℕ) (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      maxDichromaticNumber G ≤ q → ∀ s : ℕ, s₀ ≤ s → G.chromaticNumber = s →
        Real.exp (c * (((s - 1 : ℕ) : ℝ) * Real.log^[q - 1] ((s - 1 : ℕ) : ℝ))) ≤
          Fintype.card V := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
  obtain ⟨c, B, hc, hB, K₀, hK₀⟩ := deletion_estimate j (by omega)
  refine ⟨c, hc, K₀ + 1, fun {V} _ G hG s hs hχ => ?_⟩
  rw [Nat.add_sub_cancel]
  by_contra hlt
  push Not at hlt
  have hcol : G.Colorable (s - 1) := by
    refine colorable_of_deletionBound hG (hK₀ (s - 1) (by omega)) ?_
    rw [Real.exp_neg, inv_mul_lt_one₀ (Real.exp_pos _)]
    exact hlt
  have := hcol.chromaticNumber_le
  rw [hχ] at this
  have : s ≤ s - 1 := by exact_mod_cast this
  omega

/-- Along graphs with `χ(G) ≥ ε ln n` and `n → ∞`, the maximum dichromatic number tends to
infinity: it exceeds every fixed `q` once `n` is large. -/
theorem maxDichromaticNumber_unbounded_of_log_chromatic (ε : ℝ) (hε : 0 < ε) (q : ℕ) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
      ∀ s : ℕ, G.chromaticNumber = s → ε * Real.log (Fintype.card V) ≤ s →
        q < maxDichromaticNumber G := by
  obtain ⟨C, hC, N, hN⟩ := fixed_palette_order_bound (q + 2) (by omega)
  obtain ⟨N', hN'⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_iter_log (q + 2)).eventually_gt_atTop (C / ε)))
  refine ⟨max (max N N') 2, fun {V} _ G hn s hs hlow => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨hl, hup⟩ := hN G ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) (by omega) s hs
  have h1 := hN' _ ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
  have hlog : 0 < Real.log (Fintype.card V) := Real.log_pos (by linarith)
  have h2 := hlow.trans hup
  rw [le_div_iff₀ hl] at h2
  rw [div_lt_iff₀ hε] at h1
  nlinarith

end Erdos761Orientations
