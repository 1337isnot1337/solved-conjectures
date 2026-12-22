import Conjectures.Erdos554OddCycleRatios.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Interval

/-!
# The five-cycle upper bound

The exponential clocks of the written proof are replaced by an induction which chooses the first
element of an ordering by weighted averaging (`exists_order`), and the random halving of the vertex
set by a sum over all subsets.
-/

namespace Erdos554OddCycleRatios

open Finset

set_option linter.unusedSectionVars false

section Graph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- No five distinct vertices span a cycle of length five. -/
def NoC5 (G : SimpleGraph V) : Prop :=
  ∀ a b c d e, a ≠ c → a ≠ d → b ≠ d → b ≠ e → c ≠ e →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → False

open Classical in
/-- A set with no path on four vertices is three-colourable. -/
lemma three_colour (G : SimpleGraph V) (A : Finset V)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ c → a ≠ d → b ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d → False) :
    ∃ f : V → Fin 3, ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
    · exact ⟨fun _ => 0, by simp⟩
    have hdeg : ∃ v ∈ A, #{y ∈ A | G.Adj v y} ≤ 2 := by
      by_contra hc
      push Not at hc
      have pick : ∀ v ∈ A, ∀ p q : V, ∃ y ∈ A, G.Adj v y ∧ y ≠ p ∧ y ≠ q := by
        intro v hv p q
        have h1 : #({p, q} : Finset V) < #{y ∈ A | G.Adj v y} :=
          lt_of_le_of_lt (card_le_two) (hc v hv)
        obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card h1
        simp only [mem_filter] at hy
        simp only [mem_insert, mem_singleton, not_or] at hy'
        exact ⟨y, hy.1, hy.2, hy'.1, hy'.2⟩
      obtain ⟨v1, h1, a1, -, -⟩ := pick v0 hv0 v0 v0
      obtain ⟨v2, h2, a2, n2, -⟩ := pick v1 h1 v0 v0
      obtain ⟨v3, h3, a3, n3, n3'⟩ := pick v2 h2 v0 v1
      exact h v0 hv0 v1 h1 v2 h2 v3 h3 n2.symm n3.symm n3'.symm a1 a2 a3
    obtain ⟨v, hv, hd⟩ := hdeg
    obtain ⟨f, hf⟩ := ih (A.erase v) (erase_ssubset hv) (fun a ha b hb c hc d hd =>
      h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc) d
        (mem_of_mem_erase hd))
    obtain ⟨col, hcol⟩ : ∃ col : Fin 3, col ∉ ({y ∈ A | G.Adj v y}).image f := by
      by_contra hc
      push Not at hc
      have : (univ : Finset (Fin 3)) ⊆ ({y ∈ A | G.Adj v y}).image f := fun x _ => hc x
      have h1 := (card_le_card this).trans card_image_le
      simp at h1
      omega
    have hcol' : ∀ y ∈ A, G.Adj v y → f y ≠ col := fun y hy hvy e =>
      hcol (mem_image.mpr ⟨y, by simp [hy, hvy], e⟩)
    refine ⟨Function.update f v col, fun x hx y hy hxy => ?_⟩
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self, Function.update_of_ne hxy.ne']
      exact (hcol' y hy hxy).symm
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self, Function.update_of_ne hxv]
        exact hcol' x hx hxy.symm
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hf x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy

/-- The ball of radius two. -/
def InBall (G : SimpleGraph V) (v y : V) : Prop :=
  y = v ∨ G.Adj v y ∨ ∃ p, G.Adj v p ∧ G.Adj p y

open Classical in
lemma nbhd_three_colour {G : SimpleGraph V} (h5 : NoC5 G) (v : V) :
    ∃ f : V → Fin 3, ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → f x ≠ f y := by
  obtain ⟨f, hf⟩ := three_colour G {y | G.Adj v y} (by
    simp only [mem_filter, mem_univ, true_and]
    intro a ha b hb c hc d hd hac had hbd hab hbc hcd
    exact h5 v a b c d hb.ne hc.ne hac had hbd ha hab hbc hcd hd.symm)
  exact ⟨f, fun x y hx hy => hf x (by simpa using hx) y (by simpa using hy)⟩

open Classical in
/-- A ball of radius two in a graph without five-cycles is six-colourable. -/
lemma ball_six_colour {G : SimpleGraph V} (h5 : NoC5 G) (v : V) :
    ∃ f : V → Fin 3 × Bool, ∀ x y, InBall G v x → InBall G v y → G.Adj x y → f x ≠ f y := by
  choose g hg using nbhd_three_colour h5
  have hp : ∀ y, ∃ p, (∃ p, G.Adj v p ∧ G.Adj p y) → G.Adj v p ∧ G.Adj p y := by
    intro y
    by_cases h : ∃ p, G.Adj v p ∧ G.Adj p y
    · obtain ⟨p, hp⟩ := h; exact ⟨p, fun _ => hp⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose par hpar using hp
  refine ⟨fun y => if G.Adj v y then (g v y, true) else
    if y = v then (0, false) else (g (par y) y, false), ?_⟩
  intro x y hx hy hxy
  by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y
  · simp only [h1, h2, ite_true]
    intro e
    exact hg v x y h1 h2 hxy (by simpa using e)
  · simp only [h1, h2, ite_true, ite_false]
    split_ifs <;> simp
  · simp only [h1, h2, ite_true, ite_false]
    split_ifs <;> simp
  · have hxv : x ≠ v := fun e => h2 (e ▸ hxy)
    have hyv : y ≠ v := fun e => h1 (e ▸ hxy.symm)
    simp only [h1, h2, hxv, hyv, ite_false]
    have px := hpar x (by
      rcases hx with h | h | h
      · exact absurd h hxv
      · exact absurd h h1
      · exact h)
    have py := hpar y (by
      rcases hy with h | h | h
      · exact absurd h hyv
      · exact absurd h h2
      · exact h)
    by_cases hpp : par x = par y
    · rw [hpp] at px ⊢
      intro e
      exact hg (par y) x y px.2 py.2 hxy (by simpa using e)
    · exfalso
      refine h5 v (par x) x y (par y) hxv.symm hyv.symm ?_ hpp ?_ px.1 px.2 hxy py.2.symm
        py.1.symm
      · intro e; exact h2 (e ▸ px.1)
      · intro e; exact h1 (e ▸ py.1)

open Classical in
/-- Weighted ordering. The first element is chosen by averaging with respect to the weights `ν`. -/
lemma exists_order (ν : V → ℝ) (hν : ∀ v, 0 < ν v) (a : V → ℝ) (ha : ∀ v, 0 ≤ a v)
    (S T : V → Finset V) (n : ℕ) : ∀ Y J : Finset V, #Y = n →
      (∀ x ∈ J, S x ⊆ Y ∧ T x ⊆ Y ∧ Disjoint (S x) (T x)) →
      ∃ r : V → ℕ, ∑ x ∈ J, a x * ((∑ s ∈ S x, ν s) / (∑ s ∈ S x, ν s + ∑ s ∈ T x, ν s)) ≤
        ∑ x ∈ J, if ∃ s ∈ S x, ∀ u ∈ T x, r s < r u then a x else 0 := by
  induction n with
  | zero =>
    intro Y J hY hJ
    rw [card_eq_zero] at hY
    refine ⟨fun _ => 0, ?_⟩
    apply Finset.sum_le_sum
    intro x hx
    have : S x = ∅ := subset_empty.mp (hY ▸ (hJ x hx).1)
    simp [this]
  | succ n ih =>
    intro Y J hY hJ
    set p : V → ℝ := fun x => (∑ s ∈ S x, ν s) / (∑ s ∈ S x, ν s + ∑ s ∈ T x, ν s) with hp
    let g : V → V → ℝ := fun y x => if y ∈ S x then 1 else if y ∈ T x then 0 else p x
    have hYne : Y.Nonempty := card_pos.mp (by omega)
    have havg : ∑ y ∈ Y, ν y * ∑ x ∈ J, a x * p x ≤ ∑ y ∈ Y, ν y * ∑ x ∈ J, a x * g y x := by
      apply le_of_eq
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := Y)]
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hS, hT, hd⟩ := hJ x hx
      have key : ∑ y ∈ Y, ν y * p x = ∑ y ∈ Y, ν y * g y x := by
        have e1 : ∀ y ∈ Y, ν y * g y x = ν y * p x + ((if y ∈ S x then ν y * (1 - p x) else 0)
            + (if y ∈ T x then ν y * (- p x) else 0)) := by
          intro y _
          simp only [g]
          by_cases h1 : y ∈ S x
          · have h2 : y ∉ T x := Finset.disjoint_left.mp hd h1
            simp only [h1, h2, ite_true, ite_false]; ring
          · by_cases h2 : y ∈ T x <;> simp [h1, h2]
        rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_mem, Finset.sum_ite_mem, inter_eq_right.mpr hS, inter_eq_right.mpr hT,
          ← Finset.sum_mul, ← Finset.sum_mul (s := S x), ← Finset.sum_mul (s := T x)]
        have hs : 0 ≤ ∑ s ∈ S x, ν s := Finset.sum_nonneg fun s _ => (hν s).le
        have ht : 0 ≤ ∑ s ∈ T x, ν s := Finset.sum_nonneg fun s _ => (hν s).le
        rcases (add_nonneg hs ht).eq_or_lt with h0 | h0
        · have h1 : ∑ s ∈ S x, ν s = 0 := by linarith
          have h2 : ∑ s ∈ T x, ν s = 0 := by linarith
          simp [h1, h2]
        · have : p x * (∑ s ∈ S x, ν s + ∑ s ∈ T x, ν s) = ∑ s ∈ S x, ν s :=
            div_mul_cancel₀ _ h0.ne'
          linarith
      calc ∑ y ∈ Y, ν y * (a x * p x) = a x * ∑ y ∈ Y, ν y * p x := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = a x * ∑ y ∈ Y, ν y * g y x := by rw [key]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨y, hyY, hy⟩ := Finset.exists_le_of_sum_le hYne havg
    have hy := le_of_mul_le_mul_left hy (hν y)
    obtain ⟨r, hr⟩ := ih (Y.erase y) {x ∈ J | y ∉ S x ∧ y ∉ T x}
      (by rw [card_erase_of_mem hyY]; omega) (by
        intro x hx
        simp only [mem_filter] at hx
        obtain ⟨hS, hT, hd⟩ := hJ x hx.1
        exact ⟨subset_erase.mpr ⟨hS, hx.2.1⟩, subset_erase.mpr ⟨hT, hx.2.2⟩, hd⟩)
    refine ⟨fun v => if v = y then 0 else r v + 1, hy.trans ?_⟩
    rw [Finset.sum_filter, Finset.sum_filter] at hr
    have e1 : ∑ x ∈ J, a x * g y x = ∑ x ∈ J, (if y ∈ S x then a x else 0)
        + ∑ x ∈ J, if y ∉ S x ∧ y ∉ T x then a x * p x else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [g]
      by_cases h1 : y ∈ S x <;> by_cases h2 : y ∈ T x <;> simp [h1, h2]
    rw [e1]
    refine (add_le_add_right hr _).trans ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨hS, hT, hd⟩ := hJ x hx
    by_cases h1 : y ∈ S x
    · have hsel : ∃ s ∈ S x, ∀ u ∈ T x, (if s = y then 0 else r s + 1) <
          (if u = y then 0 else r u + 1) := by
        refine ⟨y, h1, fun u hu => ?_⟩
        have : u ≠ y := fun e => Finset.disjoint_left.mp hd h1 (e ▸ hu)
        simp [this]
      rw [ite_eq_left hsel]
      simp [h1]
    · by_cases h2 : y ∈ T x
      · simp only [h1, h2, ite_false, not_true, and_false, add_zero]
        split_ifs
        exacts [ha x, le_rfl]
      · simp only [h1, h2, ite_false, not_false_eq_true, and_self, ite_true, zero_add]
        by_cases h3 : ∃ s ∈ S x, ∀ u ∈ T x, r s < r u
        · obtain ⟨s, hs, hs'⟩ := h3
          have hsel : ∃ s ∈ S x, ∀ u ∈ T x, (if s = y then 0 else r s + 1) <
              (if u = y then 0 else r u + 1) := by
            refine ⟨s, hs, fun u hu => ?_⟩
            have h4 : u ≠ y := fun e => h2 (e ▸ hu)
            have h5 : s ≠ y := fun e => h1 (e ▸ hs)
            simpa [h4, h5] using hs' u hu
          rw [ite_eq_left hsel, ite_eq_left ⟨s, hs, hs'⟩]
        · rw [ite_eq_right h3]
          split_ifs
          exacts [ha x, le_rfl]

open Classical in
lemma sum_ite_le_of_unique (ν : V → ℝ) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : ∀ v, ν v ≤ τ) (P : V → Prop) [DecidablePred P]
    (hP : ∀ x y, P x → P y → x = y) : (∑ x, if P x then ν x else 0) ≤ τ := by
  by_cases h : ∃ x, P x
  · obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single x]
    · simp [hx, hτ x]
    · intro y _ hy
      rw [ite_eq_right]
      exact fun h' => hy (hP y x h' hx)
    · simp
  · push Not at h
    simp [h, hτ0]

open Classical in
/-- The weighted edge bound for relations without a four-cycle. -/
lemma c4_weight (ν : V → ℝ) (hν : ∀ v, 0 < ν v) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : ∀ v, ν v ≤ τ)
    (K : V → V → Prop)
    [∀ x y, Decidable (K x y)]
    (hK : ∀ x x' y y', x ≠ x' → y ≠ y' → K x y → K x y' → K x' y → K x' y' → False) :
    (∑ x, ∑ y, if K x y then ν x * ν y else 0) ≤ √(2 * τ * (∑ x, ν x) ^ 3) := by
  set W := ∑ x, ν x with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => (hν x).le
  set a : V → ℝ := fun x => ∑ y, if K x y then ν y else 0 with ha
  have e1 : (∑ x, ∑ y, if K x y then ν x * ν y else 0) = ∑ x, ν x * a x := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [ha, Finset.mul_sum, mul_ite, mul_zero]
  have e2 : ∑ x, ν x * a x ^ 2 ≤ 2 * τ * W ^ 2 := by
    have e3 : ∑ x, ν x * a x ^ 2 =
        ∑ y, ∑ y', ν y * ν y' * ∑ x, if K x y ∧ K x y' then ν x else 0 := by
      simp_rw [ha, sq, Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y' _
      apply Finset.sum_congr rfl; intro x _
      by_cases h1 : K x y <;> by_cases h2 : K x y' <;> simp [h1, h2]
      ring
    rw [e3]
    have e4 : ∀ y y', ν y * ν y' * (∑ x, if K x y ∧ K x y' then ν x else 0) ≤
        ν y * ν y' * τ + if y = y' then ν y * (τ * W) else 0 := by
      intro y y'
      by_cases h : y = y'
      · subst h
        have h1 : (∑ x, if K x y ∧ K x y then ν x else 0) ≤ W := by
          apply Finset.sum_le_sum
          intro x _
          split_ifs
          exacts [le_rfl, (hν x).le]
        have h2 : ν y * ν y * (∑ x, if K x y ∧ K x y then ν x else 0) ≤ ν y * ν y * W :=
          mul_le_mul_of_nonneg_left h1 (mul_pos (hν y) (hν y)).le
        have h3 : ν y * (ν y * W) ≤ ν y * (τ * W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hτ y) hW0) (hν y).le
        have h4 : 0 ≤ ν y * ν y * τ := mul_nonneg (mul_pos (hν y) (hν y)).le hτ0
        rw [ite_eq_left rfl]
        linarith
      · rw [ite_eq_right h, add_zero]
        apply mul_le_mul_of_nonneg_left _ (mul_pos (hν y) (hν y')).le
        apply sum_ite_le_of_unique ν τ hτ0 hτ
        intro x x' hx hx'
        by_contra hne
        exact hK x x' y y' hne h hx.1 hx.2 hx'.1 hx'.2
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => e4 y y').trans ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
    have h1 : ∑ y, ∑ y', ν y * ν y' * τ = W * W * τ := by
      rw [hW, Finset.sum_mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_mul]
    have h2 : ∑ y, ν y * (τ * W) = W * (τ * W) := by rw [hW, Finset.sum_mul]
    rw [h1, h2]
    linarith
  rw [e1]
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun x => ν x * a x) (f := ν)
    (g := fun x => ν x * a x ^ 2) (fun x _ => (hν x).le)
    (fun x _ => mul_nonneg (hν x).le (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  refine this.trans ?_
  calc W * _ ≤ W * (2 * τ * W ^ 2) := mul_le_mul_of_nonneg_left e2 hW0
    _ = _ := by ring

open Classical in
lemma card_half (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    #{R : Finset V | x ∈ R ∧ y ∈ R ∧ z ∉ R} * 8 = 2 ^ Fintype.card V := by
  have e : ({R : Finset V | x ∈ R ∧ y ∈ R ∧ z ∉ R} : Finset (Finset V)) =
      Finset.Icc {x, y} (univ.erase z) := by
    ext R
    simp only [mem_filter, mem_univ, true_and, mem_Icc,
      insert_subset_iff, singleton_subset_iff, subset_erase, subset_univ, and_assoc]
  have hsub : ({x, y} : Finset V) ⊆ univ.erase z := by
    simp [insert_subset_iff, hxz, hyz]
  rw [e, card_Icc_finset hsub, card_erase_of_mem (mem_univ z), card_pair hxy, card_univ]
  have h3 : 3 ≤ Fintype.card V := by
    rw [← card_univ, ← show #({x, y, z} : Finset V) = 3 from card_eq_three.mpr
      ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
    exact card_le_card (subset_univ _)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h3
  rw [hn, show 3 + n - 1 - 2 = n by omega]
  ring

/-- The edge `xy` lies in a triangle (for adjacent `x` and `y`). -/
def InTri (G : SimpleGraph V) (x y : V) : Prop := ∃ z, G.Adj x z ∧ G.Adj z y

open Classical in
/-- The weight of the edges in triangles, by averaging over all vertex subsets. -/
lemma triangle_edges_weight {G : SimpleGraph V} (h5 : NoC5 G) (ν : V → ℝ) (hν : ∀ v, 0 < ν v)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : ∀ v, ν v ≤ τ) :
    (∑ x, ∑ y, if G.Adj x y ∧ InTri G x y then ν x * ν y else 0) ≤
      8 * √(2 * τ * (∑ x, ν x) ^ 3) := by
  have hw : ∀ x y, ∃ z, InTri G x y → G.Adj x z ∧ G.Adj z y := by
    intro x y
    by_cases h : InTri G x y
    · obtain ⟨z, hz⟩ := h; exact ⟨z, fun _ => hz⟩
    · exact ⟨x, fun h' => absurd h' h⟩
  choose w hw using hw
  set B := √(2 * τ * (∑ x, ν x) ^ 3)
  let E : V → V → Prop := fun x y => G.Adj x y ∧ InTri G x y
  have h1 : ∀ R : Finset V, (∑ x, ∑ y,
      if E x y ∧ (x ∈ R ∧ y ∈ R ∧ w x y ∉ R) then ν x * ν y else 0) ≤ B := by
    intro R
    apply c4_weight ν hν τ hτ0 hτ
    rintro x x' y y' hx hy ⟨⟨a1, t1⟩, r1, r2, r3⟩ ⟨⟨a2, -⟩, -, r4, -⟩ ⟨⟨a3, -⟩, r5, -, -⟩
      ⟨⟨a4, -⟩, -⟩
    obtain ⟨z1, z2⟩ := hw x y t1
    -- the cycle x, w, y, x', y'
    refine h5 x (w x y) y x' y' a1.ne hx ?_ ?_ hy z1 z2 a3.symm a4 a2.symm
    · rintro e; exact r3 (e ▸ r5)
    · rintro e; exact r3 (e ▸ r4)
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Finset V))) fun R _ => h1 R
  rw [Finset.sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Finset.sum_comm] at h2
  have h3 : ∀ x y, (∑ R : Finset V, if E x y ∧ (x ∈ R ∧ y ∈ R ∧ w x y ∉ R) then ν x * ν y else 0)
      * 8 = 2 ^ Fintype.card V * if E x y then ν x * ν y else 0 := by
    intro x y
    by_cases hE : E x y
    · obtain ⟨z1, z2⟩ := hw x y hE.2
      have := card_half x y (w x y) hE.1.ne z1.ne z2.ne'
      simp only [hE, true_and, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h4 : (#{R : Finset V | x ∈ R ∧ y ∈ R ∧ w x y ∉ R} : ℝ) * 8 = 2 ^ Fintype.card V := by
        exact_mod_cast this
      rw [← h4]; ring
    · simp [hE]
  have h4 : (∑ x, ∑ R : Finset V, ∑ y,
      if E x y ∧ (x ∈ R ∧ y ∈ R ∧ w x y ∉ R) then ν x * ν y else 0) * 8 =
      2 ^ Fintype.card V * ∑ x, ∑ y, if E x y then ν x * ν y else 0 := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => h3 x y
  have hpos : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  push_cast at h2
  refine le_of_mul_le_mul_left ?_ hpos
  change 2 ^ Fintype.card V * (∑ x, ∑ y, if E x y then ν x * ν y else 0) ≤ _
  rw [← h4]
  linarith

open Classical in
/-- Everything the palette argument needs about one colour class. -/
lemma graph_main {G : SimpleGraph V} (h5 : NoC5 G) (μ ν : V → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (hν : ∀ v, 0 < ν v) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : ∀ v, ν v ≤ τ)
    (H1 : ∀ S : Finset V, (∀ x ∈ S, ∃ y, G.Adj x y) → (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      ∑ x ∈ S, ν x ≤ ∑ x with (x ∈ S ∨ ∃ y ∈ S, G.Adj y x), μ x)
    (m : ℝ) (hm : m = ∑ x with (∃ y, G.Adj x y), μ x) :
    ∃ H : Finset V, (∀ x ∈ H, ∃ y, G.Adj x y) ∧ ∑ x ∈ H, ν x ≤ 6 * m ∧
      (∑ x, ∑ y, if G.Adj x y then ν x * ν y else 0) ≤
        m ^ 2 + m * ∑ x ∈ H, μ x + 8 * √(2 * τ * (∑ x, ν x) ^ 3) := by
  set A : Finset V := {x | ∃ y, G.Adj x y} with hA
  have memA : ∀ x, x ∈ A ↔ ∃ y, G.Adj x y := by intro x; simp [hA]
  have H1m : ∀ S : Finset V, (∀ x ∈ S, ∃ y, G.Adj x y) → (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) →
      ∑ x ∈ S, ν x ≤ m := by
    intro S hS hS'
    rw [hm]
    refine (H1 S hS hS').trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hμ _)
    intro x hx
    rw [memA]
    simp only [mem_filter, mem_univ, true_and] at hx
    rcases hx with h | ⟨y, _, h⟩
    · exact hS x h
    · exact ⟨y, h.symm⟩
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · have hno : ∀ x y, ¬ G.Adj x y := by
      intro x y h
      have : x ∈ A := (memA x).mpr ⟨y, h⟩
      rw [hAe] at this
      simp at this
    refine ⟨∅, by simp, ?_, ?_⟩
    · have := H1m ∅ (by simp) (by simp)
      simp at this ⊢; exact this
    · simp only [hno, ite_false, Finset.sum_const_zero, Finset.sum_empty, mul_zero, add_zero]
      positivity
  let ball : V → Finset V := fun v => {y | InBall G v y}
  have memB : ∀ v y, y ∈ ball v ↔ InBall G v y := by intro v y; simp [ball]
  obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A (fun v => ∑ x ∈ ball v, μ x) hAne
  have hvA' : ∃ y, G.Adj v y := (memA v).mp hvA
  have hballA : ∀ x ∈ ball v, ∃ y, G.Adj x y := by
    intro x hx
    rw [memB] at hx
    rcases hx with rfl | h | ⟨p, _, h⟩
    · exact hvA'
    · exact ⟨v, h.symm⟩
    · exact ⟨p, h.symm⟩
  refine ⟨ball v, hballA, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := ball_six_colour h5 v
    rw [← Finset.sum_fiberwise (ball v) f ν]
    have : ∀ i ∈ (univ : Finset (Fin 3 × Bool)), ∑ x ∈ ball v with f x = i, ν x ≤ m := by
      intro i _
      apply H1m
      · intro x hx; exact hballA x (mem_filter.mp hx).1
      · intro x hx y hy hxy
        simp only [mem_filter, memB] at hx hy
        exact hf x y hx.1 hy.1 hxy (hx.2.trans hy.2.symm)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp
  set h := ∑ x ∈ ball v, μ x with hh
  let S : V → Finset V := fun x => {y | G.Adj x y ∧ ¬ InTri G x y}
  let T : V → Finset V := fun x => {y | ∃ z, G.Adj x z ∧ G.Adj z y ∧ ¬ InTri G z y}
  have memS : ∀ x y, y ∈ S x ↔ G.Adj x y ∧ ¬ InTri G x y := by intro x y; simp [S]
  have memT : ∀ x y, y ∈ T x ↔ ∃ z, G.Adj x z ∧ G.Adj z y ∧ ¬ InTri G z y := by
    intro x y; simp [T]
  have noNT : ∀ x a, a ∈ T x → ¬ G.Adj x a := by
    intro x a ha hxa
    obtain ⟨z, h1, h2, h3⟩ := (memT x a).mp ha
    exact h3 ⟨x, h1.symm, hxa⟩
  have hST : ∀ x, Disjoint (S x) (T x) := by
    intro x
    rw [Finset.disjoint_left]
    intro a ha hb
    exact noNT x a hb ((memS x a).mp ha).1
  have hSind : ∀ x, ∀ a ∈ S x, ∀ b ∈ S x, ¬ G.Adj a b := by
    intro x a ha b hb hab
    exact ((memS x a).mp ha).2 ⟨b, ((memS x b).mp hb).1, hab.symm⟩
  have hTind : ∀ x, ∀ a ∈ T x, ∀ b ∈ T x, ¬ G.Adj a b := by
    intro x a ha b hb hab
    have na := noNT x a ha
    have nb := noNT x b hb
    obtain ⟨z, h1, h2, h3⟩ := (memT x a).mp ha
    obtain ⟨w, k1, k2, k3⟩ := (memT x b).mp hb
    by_cases hzw : z = w
    · subst hzw
      exact h3 ⟨b, k2, hab.symm⟩
    · refine h5 x z a b w ?_ ?_ ?_ hzw ?_ h1 h2 hab k2.symm k1.symm
      · rintro rfl; exact nb hab
      · rintro rfl; exact na hab.symm
      · rintro rfl; exact nb h1
      · rintro rfl; exact na k1
  have hSv : ∀ x ∈ A, ∑ y ∈ S x, ν y ≤ h := by
    intro x hx
    refine (H1 (S x) (fun y hy => ⟨x, ((memS x y).mp hy).1.symm⟩) (hSind x)).trans ?_
    refine le_trans ?_ (hvmax x hx)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => hμ _
    intro y hy
    rw [memB]
    simp only [mem_filter, mem_univ, true_and] at hy
    rcases hy with hy | ⟨z, hz, hzy⟩
    · exact Or.inr (Or.inl ((memS x y).mp hy).1)
    · exact Or.inr (Or.inr ⟨z, ((memS x z).mp hz).1, hzy⟩)
  have hTv : ∀ x, ∑ y ∈ T x, ν y ≤ m := by
    intro x
    apply H1m _ _ (hTind x)
    intro y hy
    obtain ⟨z, h1, h2, h3⟩ := (memT x y).mp hy
    exact ⟨z, h2.symm⟩
  obtain ⟨r, hr⟩ := exists_order ν hν ν (fun v => (hν v).le) S T _ univ A rfl
    (fun x _ => ⟨subset_univ _, subset_univ _, hST x⟩)
  have hsel : (∑ x ∈ A, if ∃ s ∈ S x, ∀ u ∈ T x, r s < r u then ν x else 0) ≤ m := by
    rw [← Finset.sum_filter]
    apply H1m
    · intro x hx
      exact (memA x).mp (mem_filter.mp hx).1
    · intro x hx y hy hxy
      obtain ⟨s, hs, hs'⟩ := (mem_filter.mp hx).2
      obtain ⟨t, ht, ht'⟩ := (mem_filter.mp hy).2
      have h1 : s ∈ T y := (memT y s).mpr ⟨x, hxy.symm, (memS x s).mp hs⟩
      have h2 : t ∈ T x := (memT x t).mpr ⟨y, hxy, (memS y t).mp ht⟩
      exact lt_asymm (hs' t h2) (ht' s h1)
  have hh0 : 0 ≤ h := Finset.sum_nonneg fun _ _ => hμ _
  have hm0 : 0 ≤ m := by rw [hm]; exact Finset.sum_nonneg fun _ _ => hμ _
  have hmain : ∑ x ∈ A, ν x * ∑ y ∈ S x, ν y ≤ m ^ 2 + m * h := by
    have : ∑ x ∈ A, ν x * ∑ y ∈ S x, ν y ≤ ∑ x ∈ A, ν x * ((∑ s ∈ S x, ν s) /
        (∑ s ∈ S x, ν s + ∑ s ∈ T x, ν s)) * (m + h) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hν x).le
      have h1 := hSv x hx
      have h2 := hTv x
      have h3 : 0 ≤ ∑ s ∈ S x, ν s := Finset.sum_nonneg fun s _ => (hν s).le
      have h4 : 0 ≤ ∑ s ∈ T x, ν s := Finset.sum_nonneg fun s _ => (hν s).le
      rcases (add_nonneg h3 h4).eq_or_lt with h0 | h0
      · have : ∑ s ∈ S x, ν s = 0 := by linarith
        simp [this]
      · calc ∑ s ∈ S x, ν s = (∑ s ∈ S x, ν s) / (∑ s ∈ S x, ν s + ∑ s ∈ T x, ν s) *
              (∑ s ∈ S x, ν s + ∑ s ∈ T x, ν s) := (div_mul_cancel₀ _ h0.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg h3 h0.le)
    refine this.trans ?_
    rw [← Finset.sum_mul]
    calc _ ≤ m * (m + h) := mul_le_mul_of_nonneg_right (hr.trans hsel) (by linarith)
      _ = _ := by ring
  have hsplit : (∑ x, ∑ y, if G.Adj x y then ν x * ν y else 0) =
      ∑ x ∈ A, ν x * ∑ y ∈ S x, ν y +
        ∑ x, ∑ y, if G.Adj x y ∧ InTri G x y then ν x * ν y else 0 := by
    have e1 : ∑ x ∈ A, ν x * ∑ y ∈ S x, ν y =
        ∑ x, ∑ y, if G.Adj x y ∧ ¬ InTri G x y then ν x * ν y else 0 := by
      rw [← Finset.sum_subset (subset_univ A)]
      · apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum, Finset.sum_filter]
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro y _
        rw [ite_eq_right]
        rintro ⟨h1, -⟩
        exact hx ((memA x).mpr ⟨y, h1⟩)
    rw [e1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    by_cases h1 : G.Adj x y <;> by_cases h2 : InTri G x y <;> simp [h1, h2]
  rw [hsplit]
  exact add_le_add hmain (triangle_edges_weight h5 ν hν τ hτ0 hτ)

end Graph

/-! ### Palettes -/

section Palette

/-- The graph of one colour class of a function on ordered pairs. -/
def colG {V : Type} {k : ℕ} (χ : V → V → Fin k) (c : Fin k) : SimpleGraph V where
  Adj x y := x ≠ y ∧ χ x y = c ∧ χ y x = c
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The factor `√j + 6`. -/
noncomputable def bfac (j : ℕ) : ℝ := √j + 6

/-- The product of the first `d` factors. -/
noncomputable def Fprod (d : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 d, (√j + 6)

lemma bfac_pos (j : ℕ) : 0 < bfac j := by unfold bfac; positivity

lemma one_le_bfac (j : ℕ) : 1 ≤ bfac j := by
  unfold bfac; have := Real.sqrt_nonneg (j : ℝ); linarith

lemma Fprod_succ (d : ℕ) : Fprod (d + 1) = Fprod d * bfac (d + 1) := by
  unfold Fprod bfac
  rw [Finset.prod_Icc_succ_top (by omega)]

lemma Fprod_pos (d : ℕ) : 0 < Fprod d := by
  unfold Fprod; exact Finset.prod_pos fun _ _ => by positivity

lemma Fprod_mono : Monotone Fprod := by
  apply monotone_nat_of_le_succ
  intro d
  rw [Fprod_succ]
  exact le_mul_of_one_le_right (Fprod_pos d).le (one_le_bfac _)

lemma one_le_Fprod (d : ℕ) : 1 ≤ Fprod d := by
  have := Fprod_mono (Nat.zero_le d)
  simpa [Fprod] using this

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

open Classical in
/-- The averaged neighbourhood estimate of Section 3. -/
lemma palette_arith (P : V → Finset (Fin k)) (μ : V → ℝ) (hμ : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hd : ∀ x, 1 ≤ #(P x)) (H : Fin k → Finset V) (hH : ∀ c, ∀ x ∈ H c, c ∈ P x)
    (h6 : ∀ c, ∑ x ∈ H c, bfac #(P x) * μ x ≤ 6 * ∑ x with c ∈ P x, μ x) :
    ∑ c, ((∑ x with c ∈ P x, μ x) ^ 2 + (∑ x with c ∈ P x, μ x) * ∑ x ∈ H c, μ x) ≤
      (∑ x, √(#(P x) : ℝ) * μ x) ^ 2 + 12 * ∑ x, √(#(P x) : ℝ) * μ x := by
  set m : Fin k → ℝ := fun c => ∑ x with c ∈ P x, μ x with hm
  set Q := ∑ x, √(#(P x) : ℝ) * μ x with hQ
  have hm1 : ∀ c, m c ≤ 1 := by
    intro c
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hμ _
  have hr : ∀ x y, (#(P x ∩ P y) : ℝ) ≤ √(#(P x) : ℝ) * √(#(P y) : ℝ) := by
    intro x y
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    have h1 : (#(P x ∩ P y) : ℝ) ≤ #(P x) := by exact_mod_cast card_le_card inter_subset_left
    have h2 : (#(P x ∩ P y) : ℝ) ≤ #(P y) := by exact_mod_cast card_le_card inter_subset_right
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have e1 : ∑ c, m c ^ 2 = ∑ y, μ y * ∑ x, μ x * #(P x ∩ P y) := by
    have : ∀ c, m c ^ 2 = ∑ y, ∑ x, if c ∈ P x ∩ P y then μ y * μ x else 0 := by
      intro c
      simp only [hm]
      rw [Finset.sum_filter, sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro x _
      by_cases h1 : c ∈ P x <;> by_cases h2 : c ∈ P y <;> simp [h1, h2]
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_ite_mem, univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have e2 : Q ^ 2 = ∑ y, μ y * ∑ x, μ x * (√(#(P x) : ℝ) * √(#(P y) : ℝ)) := by
    rw [sq, hQ, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    ring
  have e3 : ∑ c, m c * ∑ x ∈ H c, μ x = ∑ y, μ y * ∑ c ∈ P y, ∑ x ∈ H c, μ x := by
    simp only [hm]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext c; simp
    · intro c _; rfl
  have key : ∀ y, ∑ c ∈ P y, ∑ x ∈ H c, μ x ≤ 12 * √(#(P y) : ℝ) +
      ∑ x, μ x * (√(#(P x) : ℝ) * √(#(P y) : ℝ) - #(P x ∩ P y)) := by
    intro y
    set s := √(#(P y) : ℝ) with hs
    have hs1 : 1 ≤ s := by
      rw [hs]; exact Real.one_le_sqrt.mpr (by exact_mod_cast hd y)
    have hss : s * s = #(P y) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have k1 : ∀ c ∈ P y, ∑ x ∈ H c, μ x ≤ 12 / s +
        ∑ x ∈ H c, if 4 * #(P x) < #(P y) then μ x else 0 := by
      intro c _
      have k2 : ∑ x ∈ H c, μ x ≤ ∑ x ∈ H c, (2 / s * (bfac #(P x) * μ x) +
          if 4 * #(P x) < #(P y) then μ x else 0) := by
        apply Finset.sum_le_sum
        intro x _
        have hb : 0 ≤ 2 / s * (bfac #(P x) * μ x) :=
          mul_nonneg (by positivity) (mul_nonneg (bfac_pos _).le (hμ x))
        by_cases h : 4 * #(P x) < #(P y)
        · rw [ite_eq_left h]; linarith
        · rw [ite_eq_right h, add_zero]
          have h' : (#(P y) : ℝ) ≤ 4 * #(P x) := by exact_mod_cast not_lt.mp h
          have h2 : s ≤ 2 * √(#(P x) : ℝ) := by
            rw [hs]
            calc √(#(P y) : ℝ) ≤ √(4 * #(P x)) := Real.sqrt_le_sqrt h'
              _ = _ := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
          have h3 : s ≤ 2 * bfac #(P x) := by unfold bfac; linarith
          have h4 : 1 ≤ 2 / s * bfac #(P x) := by
            rw [div_mul_eq_mul_div, one_le_div (by linarith)]; exact h3
          calc μ x = 1 * μ x := (one_mul _).symm
            _ ≤ 2 / s * bfac #(P x) * μ x := mul_le_mul_of_nonneg_right h4 (hμ x)
            _ = _ := by ring
      refine k2.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add_left
      calc 2 / s * _ ≤ 2 / s * (6 * 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (h6 c).trans (mul_le_mul_of_nonneg_left (hm1 c) (by norm_num))
        _ = _ := by ring
    refine (Finset.sum_le_sum k1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    apply add_le_add
    · apply le_of_eq
      rw [← hss]; field_simp
    · have k3 : ∑ c ∈ P y, ∑ x ∈ H c, (if 4 * #(P x) < #(P y) then μ x else 0) ≤
          ∑ c ∈ P y, ∑ x, if c ∈ P x then (if 4 * #(P x) < #(P y) then μ x else 0) else 0 := by
        apply Finset.sum_le_sum
        intro c _
        rw [← Finset.sum_filter (fun x => c ∈ P x)]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx; simp [hH c x hx]
        · intro x _ _; split_ifs; exacts [hμ x, le_rfl]
      refine k3.trans ?_
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, inter_comm]
      by_cases h : 4 * #(P x) < #(P y)
      · rw [ite_eq_left h, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (hμ x)
        have h2 : (#(P x ∩ P y) : ℝ) ≤ #(P x) := by exact_mod_cast card_le_card inter_subset_left
        have h3 : 2 * √(#(P x) : ℝ) ≤ s := by
          rw [hs]
          calc _ = √(4 * #(P x)) := by
                rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
            _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast h.le)
        have h4 : √(#(P x) : ℝ) * (2 * √(#(P x) : ℝ)) ≤ √(#(P x) : ℝ) * s :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        have h5 : √(#(P x) : ℝ) * √(#(P x) : ℝ) = #(P x) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        linarith
      · rw [ite_eq_right h, mul_zero]
        exact mul_nonneg (hμ x) (by have := hr x y; linarith)
  rw [Finset.sum_add_distrib, e3]
  have e4 : ∑ y, μ y * ∑ c ∈ P y, ∑ x ∈ H c, μ x ≤ ∑ y, μ y * (12 * √(#(P y) : ℝ) +
      ∑ x, μ x * (√(#(P x) : ℝ) * √(#(P y) : ℝ) - #(P x ∩ P y))) :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (key y) (hμ y)
  have e5 : ∑ y, μ y * (12 * √(#(P y) : ℝ) +
      ∑ x, μ x * (√(#(P x) : ℝ) * √(#(P y) : ℝ) - #(P x ∩ P y))) =
      12 * Q + (Q ^ 2 - ∑ c, m c ^ 2) := by
    rw [e1, e2, ← Finset.sum_sub_distrib, hQ, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  linarith

open Classical in
/-- The colours occurring at a vertex. -/
noncomputable def pal (χ : V → V → Fin k) (x : V) : Finset (Fin k) := {c | ∃ y, y ≠ x ∧ χ x y = c}

lemma mem_pal {χ : V → V → Fin k} {x : V} {c : Fin k} : c ∈ pal χ x ↔ ∃ y, y ≠ x ∧ χ x y = c := by
  simp [pal]

lemma mem_pal_iff_adj {χ : V → V → Fin k} (hχ : ∀ x y, χ x y = χ y x) {x : V} {c : Fin k} :
    c ∈ pal χ x ↔ ∃ y, (colG χ c).Adj x y := by
  rw [mem_pal]
  constructor
  · rintro ⟨y, h1, h2⟩; exact ⟨y, h1.symm, h2, by rw [hχ]; exact h2⟩
  · rintro ⟨y, h1, h2, _⟩; exact ⟨y, h1.symm, h2⟩

open Classical in
/-- Minimality: deleting the neighbourhood of an independent set. -/
lemma deletion {A : ℝ} (χ : V → V → Fin k) (hχ : ∀ x y, χ x y = χ y x)
    (h5 : ∀ c, NoC5 (colG χ c))
    (ih : ∀ (V' : Type) [Fintype V'] [DecidableEq V'], Fintype.card V' < Fintype.card V →
      ∀ χ' : V' → V' → Fin k, (∀ x y, χ' x y = χ' y x) → (∀ c, NoC5 (colG χ' c)) →
        ∑ x, 1 / Fprod #(pal χ' x) ≤ A)
    (hbig : A < ∑ x, 1 / Fprod #(pal χ x)) (c : Fin k) (S : Finset V)
    (hS : ∀ x ∈ S, ∃ y, (colG χ c).Adj x y) (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ (colG χ c).Adj x y) :
    ∑ x ∈ S, bfac #(pal χ x) * (1 / Fprod #(pal χ x)) ≤
      ∑ x with (x ∈ S ∨ ∃ y ∈ S, (colG χ c).Adj y x), 1 / Fprod #(pal χ x) := by
  have hw : ∀ d, (0 : ℝ) < 1 / Fprod d := fun d => one_div_pos.mpr (Fprod_pos d)
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  set D : Finset V := {x | ∃ y ∈ S, (colG χ c).Adj y x} with hD
  have memD : ∀ x, x ∈ D ↔ ∃ y ∈ S, (colG χ c).Adj y x := by intro x; simp [hD]
  obtain ⟨t, ht⟩ := hS s hs
  have htD : t ∈ D := (memD t).mpr ⟨s, hs, ht⟩
  have hSD : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := (memD x).mp hx'
    exact hind y hy x hx hyx
  have hlt : Fintype.card {x // x ∉ D} < Fintype.card V := Fintype.card_subtype_lt (x := t) (by simpa)
  let χ' : {x // x ∉ D} → {x // x ∉ D} → Fin k := fun x y => χ x y
  have h2 := ih {x // x ∉ D} hlt χ' (fun x y => hχ _ _) (by
    intro c a b c' d e h1 h2 h3 h4 h5' a1 a2 a3 a4 a5
    have lift : ∀ x y : {x // x ∉ D}, (colG χ' c).Adj x y → (colG χ c).Adj x y :=
      fun x y h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩
    have ne : ∀ x y : {x // x ∉ D}, x ≠ y → (x : V) ≠ y := fun x y h e => h (Subtype.ext e)
    exact h5 c a b c' d e (ne _ _ h1) (ne _ _ h2) (ne _ _ h3) (ne _ _ h4) (ne _ _ h5')
      (lift _ _ a1) (lift _ _ a2) (lift _ _ a3) (lift _ _ a4) (lift _ _ a5))
  have hpal : ∀ x : {x // x ∉ D}, pal χ' x ⊆ pal χ x := by
    intro x c' hc'
    obtain ⟨y, h1, h2⟩ := mem_pal.mp hc'
    exact mem_pal.mpr ⟨y, fun e => h1 (Subtype.ext e), h2⟩
  let g : V → ℝ := fun x => if x ∈ S then bfac #(pal χ x) * (1 / Fprod #(pal χ x)) else
    1 / Fprod #(pal χ x)
  have h3 : ∀ x : {x // x ∉ D}, g x ≤ 1 / Fprod #(pal χ' x) := by
    intro x
    by_cases hx : (x : V) ∈ S
    · simp only [g, hx, ite_true]
      have hc : c ∈ pal χ x := (mem_pal_iff_adj hχ).mpr (hS x hx)
      have hc' : c ∉ pal χ' x := by
        intro hc'
        obtain ⟨y, h1, h2⟩ := mem_pal.mp hc'
        apply y.2
        rw [memD]
        exact ⟨x, hx, fun e => h1 (Subtype.ext e.symm), h2, by rw [hχ]; exact h2⟩
      have h4 : #(pal χ' x) < #(pal χ x) :=
        card_lt_card ⟨hpal x, fun h => hc' (h hc)⟩
      obtain ⟨d, hd⟩ : ∃ d, #(pal χ x) = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      rw [hd, Fprod_succ]
      have h6 : bfac (d + 1) * (1 / (Fprod d * bfac (d + 1))) = 1 / Fprod d := by
        have := (bfac_pos (d + 1)).ne'
        have := (Fprod_pos d).ne'
        field_simp
      rw [h6]
      exact one_div_le_one_div_of_le (Fprod_pos _) (Fprod_mono (by omega))
    · simp only [g, hx, ite_false]
      exact one_div_le_one_div_of_le (Fprod_pos _) (Fprod_mono (card_le_card (hpal x)))
  have h4 : ∑ x with x ∉ D, g x ≤ A := by
    rw [Finset.sum_subtype (p := fun x => x ∉ D) _ (by simp) g]
    exact (Finset.sum_le_sum fun x _ => h3 x).trans h2
  have h6 : ∑ x with x ∉ D, g x = ∑ x ∈ S, bfac #(pal χ x) * (1 / Fprod #(pal χ x)) +
      ∑ x with ¬ (x ∈ S ∨ x ∈ D), 1 / Fprod #(pal χ x) := by
    have : ({x | x ∉ D} : Finset V) = S ∪ univ.filter (fun x => ¬ (x ∈ S ∨ x ∈ D)) := by
      ext x
      have := fun h : x ∈ S => Finset.disjoint_left.mp hSD h
      simp only [mem_filter, mem_univ, true_and, mem_union]
      tauto
    rw [this, Finset.sum_union]
    · congr 1
      · exact Finset.sum_congr rfl fun x hx => by simp [g, hx]
      · apply Finset.sum_congr rfl
        intro x hx
        simp only [mem_filter, mem_univ, true_and, not_or] at hx
        simp [g, hx.1]
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_filter, mem_univ, true_and, not_or] at hx'
      exact hx'.1 hx
  have h7 := Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ S ∨ x ∈ D)
    fun x => 1 / Fprod #(pal χ x)
  simp only [memD] at h4 h6 h7
  linarith

open Classical in
/-- The weighted form of the five-cycle bound. -/
theorem five_weight (hk : 1 ≤ k) (n : ℕ) : ∀ (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ χ : V → V → Fin k, (∀ x y, χ x y = χ y x) →
      (∀ c, NoC5 (colG χ c)) → ∑ x, 1 / Fprod #(pal χ x) ≤ 10 ^ 6 * (k : ℝ) ^ 4 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ hV χ hχ h5
  by_contra hbig
  push Not at hbig
  set A : ℝ := 10 ^ 6 * (k : ℝ) ^ 4 with hA
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    rw [hA]; linarith
  set w : V → ℝ := fun x => 1 / Fprod #(pal χ x) with hw
  have hw0 : ∀ x, 0 < w x := fun x => one_div_pos.mpr (Fprod_pos _)
  have hw1 : ∀ x, w x ≤ 1 := fun x => (div_le_one (Fprod_pos _)).mpr (one_le_Fprod _)
  set Z := ∑ x, w x with hZ
  have hZ0 : 0 < Z := by linarith
  have hd : ∀ x, 1 ≤ #(pal χ x) := by
    intro x
    by_contra h
    have h0 : #(pal χ x) = 0 := by omega
    rw [card_eq_zero] at h0
    have hall : ∀ y, y = x := by
      intro y
      by_contra hy
      have : χ x y ∈ pal χ x := mem_pal.mpr ⟨y, hy, rfl⟩
      rw [h0] at this
      simp at this
    have : Z = w x := by
      rw [hZ]; exact Finset.sum_eq_single x (fun y _ h => absurd (hall y) h) (by simp)
    have := hw1 x
    linarith
  have hdk : ∀ x, (#(pal χ x) : ℝ) ≤ k := by
    intro x
    have := card_le_univ (pal χ x)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  let μ : V → ℝ := fun x => w x / Z
  let ν : V → ℝ := fun x => bfac #(pal χ x) * μ x
  have hμ : ∀ x, 0 < μ x := fun x => div_pos (hw0 x) hZ0
  have hν : ∀ x, 0 < ν x := fun x => mul_pos (bfac_pos _) (hμ x)
  have hμ1 : ∑ x, μ x = 1 := by
    simp only [μ]; rw [← Finset.sum_div]; exact div_self hZ0.ne'
  have hsk : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.mpr hk1
  have hsd : ∀ x, √(#(pal χ x) : ℝ) ≤ √k := fun x => Real.sqrt_le_sqrt (hdk x)
  set τ : ℝ := 7 * √k / A with hτd
  have hτ0 : 0 ≤ τ := by positivity
  have hτ : ∀ x, ν x ≤ τ := by
    intro x
    have h1 : μ x ≤ 1 / A := div_le_div₀ zero_le_one (hw1 x) (by linarith) hbig.le
    have h2 : bfac #(pal χ x) ≤ 7 * √k := by unfold bfac; have := hsd x; linarith
    calc ν x ≤ 7 * √k * (1 / A) := mul_le_mul h2 h1 (hμ x).le (by positivity)
      _ = τ := by rw [hτd]; ring
  have H1 : ∀ c, ∀ S : Finset V, (∀ x ∈ S, ∃ y, (colG χ c).Adj x y) →
      (∀ x ∈ S, ∀ y ∈ S, ¬ (colG χ c).Adj x y) →
      ∑ x ∈ S, ν x ≤ ∑ x with (x ∈ S ∨ ∃ y ∈ S, (colG χ c).Adj y x), μ x := by
    intro c S hS hS'
    have := deletion (A := A) χ hχ h5 (fun V' _ _ hc χ' h1 h2 =>
      ih _ (hV ▸ hc) V' rfl χ' h1 h2) hbig c S hS hS'
    have h1 : ∑ x ∈ S, ν x = (∑ x ∈ S, bfac #(pal χ x) * (1 / Fprod #(pal χ x))) / Z := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by simp only [ν, μ, hw]; ring
    simp only [μ]
    rw [h1, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right this hZ0.le
  choose H hHA hH6 hHm using fun c => graph_main (h5 c) μ ν (fun x => (hμ x).le) hν τ hτ0 hτ (H1 c)
    (∑ x with (∃ y, (colG χ c).Adj x y), μ x) rfl
  simp only [← mem_pal_iff_adj hχ] at hHA hH6 hHm
  set Q := ∑ x, √(#(pal χ x) : ℝ) * μ x with hQ
  have hpa := palette_arith (pal χ) μ (fun x => (hμ x).le) hμ1 hd H hHA hH6
  rw [← hQ] at hpa
  set W := ∑ x, ν x with hW
  have hWQ : W = Q + 6 := by
    rw [hW, hQ]
    have : ∀ x, ν x = √(#(pal χ x) : ℝ) * μ x + 6 * μ x := fun x => by
      simp only [ν, bfac]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ1, mul_one]
  have hQk : Q ≤ √k := by
    calc Q ≤ ∑ x, √k * μ x := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hsd x) (hμ x).le
      _ = √k := by rw [← Finset.mul_sum, hμ1, mul_one]
  have hW7 : W ≤ 7 * √k := by linarith
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => (hν x).le
  have hcover : W ^ 2 ≤ (∑ c, ∑ x, ∑ y, if (colG χ c).Adj x y then ν x * ν y else 0) + τ * W := by
    have e1 : (∑ c, ∑ x, ∑ y, if (colG χ c).Adj x y then ν x * ν y else 0) =
        ∑ x, ∑ y, if x ≠ y then ν x * ν y else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [Finset.sum_eq_single (χ x y)]
        · rw [ite_eq_left (show (colG χ (χ x y)).Adj x y from ⟨hxy, rfl, hχ y x⟩), ite_eq_left hxy]
        · intro c _ hc
          rw [ite_eq_right]
          rintro ⟨-, h, -⟩
          exact hc h.symm
        · simp
    have e2 : W ^ 2 = (∑ x, ∑ y, if x ≠ y then ν x * ν y else 0) + ∑ x, ν x * ν x := by
      rw [sq, hW, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      have : ∀ y, ν x * ν y = (if x ≠ y then ν x * ν y else 0) + if x = y then ν x * ν y else 0 := by
        intro y; by_cases h : x = y <;> simp [h]
      rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    rw [e1, e2]
    apply add_le_add_right
    rw [hW, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hτ x) (hν x).le
  have hsum := Finset.sum_le_sum (s := univ) fun c _ => hHm c
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkk : √(k : ℝ) * √k = k := Real.mul_self_sqrt (by linarith)
  have hk0 : (0 : ℝ) < k := by linarith
  have hroot : √(2 * τ * W ^ 3) ≤ 7 / 100 / k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h1 : 2 * τ * W ^ 3 ≤ 2 * τ * (7 * √k) ^ 3 := by gcongr
    refine h1.trans ?_
    have h2 : 2 * τ * (7 * √k) ^ 3 = 4802 * (√k * √k) * (√k * √k) / A := by rw [hτd]; ring
    rw [h2, hkk, hA, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
    nlinarith
  have hτW : τ * W ≤ 1 := by
    have h1 : τ * W ≤ τ * (7 * √k) := mul_le_mul_of_nonneg_left hW7 hτ0
    refine h1.trans ?_
    have h2 : τ * (7 * √k) = 49 * (√k * √k) / A := by rw [hτd]; ring
    rw [h2, hkk, div_le_one (by linarith), hA]
    have : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1 (by norm_num)
    linarith
  have h8 : (k : ℝ) * (8 * √(2 * τ * W ^ 3)) ≤ 1 := by
    calc (k : ℝ) * (8 * √(2 * τ * W ^ 3)) ≤ k * (8 * (7 / 100 / k)) := by gcongr
      _ = 56 / 100 := by field_simp; norm_num
      _ ≤ 1 := by norm_num
  have : W ^ 2 = Q ^ 2 + 12 * Q + 36 := by rw [hWQ]; ring
  linarith

/-- The product is at most `√(k!) exp(12 √k)`. -/
lemma Fprod_le (k : ℕ) : Fprod k ≤ √(k.factorial : ℝ) * Real.exp (12 * √k) := by
  induction k with
  | zero => simp [Fprod]
  | succ d ih =>
    rw [Fprod_succ, Nat.factorial_succ]
    push_cast
    have hp : (0 : ℝ) < √((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have h1 : bfac (d + 1) ≤ √((d : ℝ) + 1) * Real.exp (12 * (√((d : ℝ) + 1) - √d)) := by
      have h2 : 1 / (2 * √((d : ℝ) + 1)) ≤ √((d : ℝ) + 1) - √d := by
        have h3 : √(d : ℝ) ≤ √((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
        have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
        have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ (d : ℝ) by positivity)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (√((d : ℝ) + 1) - √d)]
      have h6 := Real.add_one_le_exp (12 * (√((d : ℝ) + 1) - √d))
      have h7 : √((d : ℝ) + 1) * (1 + 6 / √((d : ℝ) + 1)) = bfac (d + 1) := by
        unfold bfac; push_cast; field_simp
      rw [← h7]
      apply mul_le_mul_of_nonneg_left _ hp.le
      have h8 : 6 / √((d : ℝ) + 1) = 12 * (1 / (2 * √((d : ℝ) + 1))) := by field_simp; norm_num
      rw [h8]
      linarith
    calc Fprod d * bfac (d + 1) ≤ (√(d.factorial : ℝ) * Real.exp (12 * √d)) *
          (√((d : ℝ) + 1) * Real.exp (12 * (√((d : ℝ) + 1) - √d))) :=
          mul_le_mul ih h1 (bfac_pos _).le (by positivity)
      _ = _ := by
          rw [Real.sqrt_mul (by positivity), show 12 * √((d : ℝ) + 1) =
            12 * √d + 12 * (√((d : ℝ) + 1) - √d) by ring, Real.exp_add]
          ring

open SimpleGraph in
/-- **The five-cycle upper bound**, product form:
`R_k(C_5) ≤ 1 + 10^6 k^4 ∏_{j=1}^k (√j + 6)` for every positive `k`. -/
theorem multicolorRamsey_five_le_prod (k : ℕ) (hk : 1 ≤ k) :
    (multicolorRamsey k (cycleGraph 5) : ℝ) ≤
      1 + 10 ^ 6 * (k : ℝ) ^ 4 * ∏ j ∈ Finset.Icc 1 k, (√(j : ℝ) + 6) := by
  classical
  change _ ≤ 1 + 10 ^ 6 * (k : ℝ) ^ 4 * Fprod k
  set M := 10 ^ 6 * (k : ℝ) ^ 4 * Fprod k with hM
  have hM0 : 0 ≤ M := by have := Fprod_pos k; positivity
  have hle : multicolorRamsey k (cycleGraph 5) ≤ ⌊M⌋₊ + 1 := by
    apply multicolorRamsey_le_of_fun (by omega)
    intro χ hχ
    by_contra hno
    push Not at hno
    have h5 : ∀ c, NoC5 (colG χ c) := by
      intro c a b c' d e h1 h2 h3 h4 h6 a1 a2 a3 a4 a5
      obtain ⟨u, v, huv, hne⟩ := hno c ![a, b, c', d, e] (by
        intro i j hij
        have := a1.1; have := a2.1; have := a3.1; have := a4.1; have := a5.1
        fin_cases i <;> fin_cases j <;> simp_all)
      apply hne
      rw [cycleGraph_adj] at huv
      fin_cases u <;> fin_cases v <;>
        first
        | exact a1.2.1 | exact a1.2.2 | exact a2.2.1 | exact a2.2.2 | exact a3.2.1
        | exact a3.2.2 | exact a4.2.1 | exact a4.2.2 | exact a5.2.1 | exact a5.2.2
        | (exfalso; revert huv; decide)
    have h6 := five_weight hk _ (Fin (⌊M⌋₊ + 1)) rfl χ hχ h5
    have h7 : ∑ x : Fin (⌊M⌋₊ + 1), 1 / Fprod k ≤ ∑ x, 1 / Fprod #(pal χ x) := by
      apply Finset.sum_le_sum
      intro x _
      apply one_div_le_one_div_of_le (Fprod_pos _) (Fprod_mono _)
      simpa using card_le_univ (pal χ x)
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at h7
    have h8 := h7.trans h6
    rw [div_le_iff₀ (Fprod_pos k), ← hM] at h8
    have h9 := Nat.lt_floor_add_one M
    push_cast at h8
    linarith
  calc (multicolorRamsey k (cycleGraph 5) : ℝ) ≤ ((⌊M⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hle
    _ ≤ 1 + M := by push_cast; have := Nat.floor_le hM0; linarith

open SimpleGraph in
/-- **The five-cycle upper bound**, factorial form:
`R_k(C_5) ≤ 1 + 10^6 k^4 √(k!) exp(12 √k)` for every positive `k`. -/
theorem multicolorRamsey_five_le_factorial (k : ℕ) (hk : 1 ≤ k) :
    (multicolorRamsey k (cycleGraph 5) : ℝ) ≤
      1 + 10 ^ 6 * (k : ℝ) ^ 4 * √(k.factorial : ℝ) * Real.exp (12 * √k) := by
  refine (multicolorRamsey_five_le_prod k hk).trans ?_
  have h1 : 10 ^ 6 * (k : ℝ) ^ 4 * Fprod k ≤
      10 ^ 6 * (k : ℝ) ^ 4 * (√(k.factorial : ℝ) * Real.exp (12 * √k)) :=
    mul_le_mul_of_nonneg_left (Fprod_le k) (by positivity)
  rw [← mul_assoc] at h1
  exact add_le_add_right h1 1

end Palette

end Erdos554OddCycleRatios
