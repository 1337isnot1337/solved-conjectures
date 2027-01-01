/-
A discrepancy bound for nonlinear images of Sidon sets, after
`results/erdos-153-sidon-gaps/TRANSFER.md`.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SidonTransfer

open Finset ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ### Fibres of finite maps -/

/-- The number of collisions of a map is the sum of the squares of its fibre sizes. -/
theorem card_collisions {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (T : Finset β)
    (h : ∀ x ∈ S, f x ∈ T) :
    ((S ×ˢ S).filter fun p => f p.1 = f p.2).card = ∑ t ∈ T, (S.filter fun x => f x = t).card ^ 2
    := by
  rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := T)
    (fun p hp => h _ (mem_product.1 (mem_filter.1 hp).1).1)]
  refine sum_congr rfl fun t _ => ?_
  rw [sq, ← card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, e⟩, rfl⟩
    exact ⟨⟨hx, rfl⟩, hy, e.symm⟩
  · rintro ⟨⟨hx, rfl⟩, hy, e⟩
    exact ⟨⟨⟨hx, hy⟩, e.symm⟩, rfl⟩

/-- A translate of a fibre count is at most the number of collisions. -/
theorem card_shift {α : Type*} (S : Finset α) (f : α → ℤ) (y : ℤ) :
    ((S ×ˢ S).filter fun p => f p.1 - f p.2 = y).card
      ≤ ((S ×ˢ S).filter fun p => f p.1 = f p.2).card := by
  classical
  set T := S.image f ∪ S.image (fun x => f x - y) with hT
  set c : ℤ → ℕ := fun t => (S.filter fun x => f x = t).card with hc
  have m : ∀ x ∈ S, f x ∈ T := fun x hx => mem_union_left _ (mem_image_of_mem _ hx)
  have left : ((S ×ˢ S).filter fun p => f p.1 - f p.2 = y).card = ∑ t ∈ T, c (t + y) * c t := by
    rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.2) (t := T)
      (fun p hp => m _ (mem_product.1 (mem_filter.1 hp).1).2)]
    refine sum_congr rfl fun t _ => ?_
    rw [hc, ← card_product]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, e⟩, rfl⟩
      exact ⟨⟨ha, by omega⟩, hb, rfl⟩
    · rintro ⟨⟨ha, e⟩, hb, rfl⟩
      exact ⟨⟨⟨ha, hb⟩, by omega⟩, rfl⟩
  have coll := card_collisions S f T m
  have shift : ∑ t ∈ T, c (t + y) ^ 2 ≤ ∑ t ∈ T, c t ^ 2 := by
    rw [show ∑ t ∈ T, c (t + y) ^ 2 = ∑ t ∈ T.image (· + y), c t ^ 2 by
      rw [sum_image (by simp)]]
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_subset fun t ht => ?_
    have ne := (mem_filter.1 ht).2
    have : c t ≠ 0 := fun z => ne (by rw [z]; rfl)
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero this)
    obtain ⟨hx, e⟩ := mem_filter.1 hx
    exact e ▸ m x hx
  rw [left, coll]
  have two : 2 * ∑ t ∈ T, c (t + y) * c t ≤ ∑ t ∈ T, c (t + y) ^ 2 + ∑ t ∈ T, c t ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_assoc]
    exact two_mul_le_add_sq _ _
  change _ ≤ ∑ t ∈ T, c t ^ 2
  omega

/-! ### The triangular weight -/

/-- The triangular weight: the proportion, scaled by `L`, of pairs below `L` with difference
`y`. -/
noncomputable def weight (L : ℕ) (y : ℤ) : ℝ :=
  (((range L ×ˢ range L).filter fun p => (p.1 : ℤ) - p.2 = y).card : ℝ) / L

theorem weight_nonneg (L : ℕ) (y : ℤ) : 0 ≤ weight L y := by
  unfold weight
  positivity

theorem weight_le_one (L : ℕ) (y : ℤ) : weight L y ≤ 1 := by
  unfold weight
  rcases Nat.eq_zero_or_pos L with h | h
  · simp [h]
  rw [div_le_one (by exact_mod_cast h)]
  have : ((range L ×ˢ range L).filter fun p => (p.1 : ℤ) - p.2 = y).card ≤ (range L).card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1)
      fun p hp q hq e => ?_
    have a := (mem_filter.1 hp).2
    have b := (mem_filter.1 hq).2
    exact Prod.ext e (by omega)
  rw [card_range] at this
  exact_mod_cast this

theorem half_le_weight {m : ℕ} (m0 : 0 < m) {y : ℤ} (h : |y| ≤ m) : 1 / 2 ≤ weight (2 * m) y := by
  unfold weight
  have : m ≤ ((range (2 * m) ×ˢ range (2 * m)).filter fun p => (p.1 : ℤ) - p.2 = y).card := by
    have le := abs_le.1 h
    calc m = (range m).card := (card_range m).symm
      _ ≤ _ := by
        refine card_le_card_of_injOn (fun i => (i + y.toNat, i + (-y).toNat)) (fun i hi => ?_)
          fun i _ j _ e => by
            have := congrArg Prod.fst e
            simpa using this
        rw [coe_range, Set.mem_Iio] at hi
        rw [coe_filter, Set.mem_ofPred_eq, mem_product, mem_range, mem_range]
        have a : y.toNat ≤ m := by omega
        have b : (-y).toNat ≤ m := by omega
        dsimp only
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        push_cast
        omega
  rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < 2 * m))]
  have c : (m : ℝ) ≤ (((range (2 * m) ×ˢ range (2 * m)).filter
      fun p => (p.1 : ℤ) - p.2 = y).card : ℝ) := by exact_mod_cast this
  push_cast
  linarith

/-- The total weight over any finite set of integers is at most `L`. -/
theorem sum_weight_le (L : ℕ) (T : Finset ℤ) : ∑ y ∈ T, weight L y ≤ L := by
  unfold weight
  rw [← sum_div]
  rcases Nat.eq_zero_or_pos L with h | h
  · simp [h]
  rw [div_le_iff₀ (by exact_mod_cast h)]
  have : ∑ y ∈ T, ((range L ×ˢ range L).filter fun p => (p.1 : ℤ) - p.2 = y).card ≤ L * L := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans_eq (by rw [card_product, card_range])
  exact_mod_cast this

/-! ### Characters and the positive quadruple sums -/

omit [DecidableEq G] in
theorem conj_char (χ : AddChar G ℂ) (g : G) : conj (χ g) = χ (-g) :=
  (AddChar.map_neg_eq_conj χ g).symm

/-- A sum over colliding pairs is a sum of squared norms. -/
theorem sum_collisions_nonneg {α : Type*} (P : Finset α) (κ : α → ℤ) (φ : α → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∑ x ∈ (P ×ˢ P).filter (fun p => κ p.1 = κ p.2), φ x.1 * conj (φ x.2) = r := by
  refine ⟨∑ t ∈ P.image κ, Complex.normSq (∑ x ∈ P.filter fun x => κ x = t, φ x),
    sum_nonneg fun _ _ => Complex.normSq_nonneg _, ?_⟩
  rw [← sum_fiberwise_of_maps_to (g := fun p : α × α => κ p.1) (t := P.image κ)
    (fun p hp => mem_image_of_mem _ (mem_product.1 (mem_filter.1 hp).1).1)]
  push_cast
  refine sum_congr rfl fun t _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, mul_comm, map_sum, sum_mul_sum, ← sum_product']
  refine sum_congr ?_ fun _ _ => rfl
  ext ⟨x, y⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, e⟩, rfl⟩
    exact ⟨⟨hx, rfl⟩, hy, e.symm⟩
  · rintro ⟨⟨hx, rfl⟩, hy, e⟩
    exact ⟨⟨⟨hx, hy⟩, e.symm⟩, rfl⟩

/-- The difference of the two pair sums of a quadruple, in the group. -/
def gap (q : (G × G) × (G × G)) : G := q.1.1 + q.1.2 - (q.2.1 + q.2.2)

/-- The same difference for the integer labels. -/
def lab (a : G → ℤ) (q : (G × G) × (G × G)) : ℤ := a q.1.1 + a q.1.2 - (a q.2.1 + a q.2.2)

/-- All ordered quadruples from `X`. -/
abbrev quads (X : Finset G) : Finset ((G × G) × (G × G)) := (X ×ˢ X) ×ˢ (X ×ˢ X)

/-- The weighted character sum over quadruples. -/
noncomputable def quadSum (X : Finset G) (a : G → ℤ) (L : ℕ) (χ : AddChar G ℂ) : ℂ :=
  ∑ q ∈ quads X, (weight L (lab a q) : ℂ) * χ (-gap q)

omit [DecidableEq G] in
theorem quadSum_nonneg (X : Finset G) (a : G → ℤ) (L : ℕ) (χ : AddChar G ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ quadSum X a L χ = r := by
  set P := (X ×ˢ X) ×ˢ range L with hP
  set κ : (G × G) × ℕ → ℤ := fun x => a x.1.1 + a x.1.2 - x.2 with hκ
  set φ : (G × G) × ℕ → ℂ := fun x => χ (-(x.1.1 + x.1.2)) with hφ
  obtain ⟨r, r0, hr⟩ := sum_collisions_nonneg P κ φ
  refine ⟨r / L, div_nonneg r0 (Nat.cast_nonneg _), ?_⟩
  push_cast
  rw [← hr]
  have term : ∀ q : (G × G) × (G × G), (weight L (lab a q) : ℂ) * χ (-gap q)
      = (∑ y ∈ range L ×ˢ range L, if (y.1 : ℤ) - y.2 = lab a q then χ (-gap q) else 0) / L := by
    intro q
    rw [← sum_filter, sum_const, nsmul_eq_mul, weight]
    push_cast
    ring
  rw [quadSum, sum_congr rfl fun q _ => term q, ← sum_div, ← sum_product', ← sum_filter]
  congr 1
  refine sum_nbij' (fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro z hz
    obtain ⟨hz, e⟩ := mem_filter.1 hz
    obtain ⟨hp, hr⟩ := mem_product.1 hz
    obtain ⟨h₁, h₂⟩ := mem_product.1 hp
    obtain ⟨hi, hj⟩ := mem_product.1 hr
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨h₁, hi⟩, mem_product.2 ⟨h₂, hj⟩⟩, ?_⟩
    simp only [hκ, lab] at e ⊢
    omega
  · intro w hw
    obtain ⟨hw, e⟩ := mem_filter.1 hw
    obtain ⟨hp, hr⟩ := mem_product.1 hw
    obtain ⟨h₁, hi⟩ := mem_product.1 hp
    obtain ⟨h₂, hj⟩ := mem_product.1 hr
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨h₁, h₂⟩, mem_product.2 ⟨hi, hj⟩⟩, ?_⟩
    simp only [hκ, lab] at e ⊢
    omega
  · rintro ⟨⟨p, p'⟩, i, j⟩ _
    simp only [hφ, conj_char]
    rw [← AddChar.map_add_eq_mul, gap]
    congr 1
    abel

/-- The number of additive quadruples of `X` in the group. -/
def energy (X : Finset G) : ℕ := ((quads X).filter fun q => gap q = 0).card

/-- The number of additive quadruples among the labels. -/
def labelEnergy (X : Finset G) (a : G → ℤ) : ℕ := ((quads X).filter fun q => lab a q = 0).card

theorem sum_quadSum_le (X : Finset G) (a : G → ℤ) (L : ℕ) :
    ∑ χ : AddChar G ℂ, (quadSum X a L χ).re ≤ Fintype.card G * energy X := by
  have e : ∑ χ : AddChar G ℂ, quadSum X a L χ
      = ∑ q ∈ quads X, if gap q = 0 then (Fintype.card G : ℂ) * weight L (lab a q) else 0 := by
    unfold quadSum
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, AddChar.sum_apply_eq_ite]
    simp only [neg_eq_zero]
    split_ifs
    · ring
    · ring
  rw [← Complex.re_sum, e, ← sum_filter, Complex.re_sum, energy]
  calc _ ≤ ∑ _q ∈ (quads X).filter (fun q => gap q = 0), (Fintype.card G : ℝ) := by
        refine sum_le_sum fun q _ => ?_
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (weight_le_one _ _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem sum_weight_quads_le (X : Finset G) (a : G → ℤ) (L : ℕ) :
    ∑ q ∈ quads X, weight L (lab a q) ≤ labelEnergy X a * L := by
  rw [← sum_fiberwise_of_maps_to (g := lab a) (t := (quads X).image (lab a))
    (fun q hq => mem_image_of_mem _ hq)]
  have : ∀ y ∈ (quads X).image (lab a),
      ∑ q ∈ (quads X).filter (fun q => lab a q = y), weight L (lab a q)
        ≤ labelEnergy X a * weight L y := by
    intro y _
    rw [sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _)
    have := card_shift (X ×ˢ X) (fun p => a p.1 + a p.2) y
    have same : ((quads X).filter fun q => lab a q = 0)
        = (quads X).filter fun q => a q.1.1 + a q.1.2 = a q.2.1 + a q.2.2 :=
      filter_congr fun q _ => sub_eq_zero
    rw [labelEnergy, same]
    exact_mod_cast this
  refine (sum_le_sum this).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_weight_le _ _) (Nat.cast_nonneg _)

/-! ### The discrepancy bound -/

/-- The hypotheses on the labels and on the majorant `ν`. -/
structure Host (X : Finset G) (a : G → ℤ) (ν : G → ℝ) (K J ρ η : ℝ) : Prop where
  nonempty : X.Nonempty
  inj : Set.InjOn a X
  labels : (labelEnergy X a : ℝ) ≤ J * X.card ^ 2
  nonneg : ∀ g, 0 ≤ ν g
  mass : ∑ g, ν g ≤ K * X.card
  cover : ((X.filter fun x => ν x < 1).card : ℝ) ≤ ρ * X.card
  eta_nonneg : 0 ≤ η
  fourier : ∀ χ : AddChar G ℂ, χ ≠ 1 → ‖∑ g, (ν g : ℂ) * χ g‖ ≤ η * X.card

/-- The ordered sextuples which satisfy the group relation but not the label relation. -/
def bad (X : Finset G) (a : G → ℤ) (Δ : ℕ) : ℕ :=
  ((((X ×ˢ X) ×ˢ X) ×ˢ ((X ×ˢ X) ×ˢ X)).filter fun s =>
    s.1.1.1 + s.1.1.2 + s.1.2 = s.2.1.1 + s.2.1.2 + s.2.2 ∧
      (Δ : ℤ) < |a s.1.1.1 + a s.1.1.2 + a s.1.2 - (a s.2.1.1 + a s.2.1.2 + a s.2.2)|).card

/-- `Λ = |G| E / n⁴`. -/
noncomputable def lam (X : Finset G) : ℝ := Fintype.card G * energy X / X.card ^ 4

/-- `β = |G| B / n⁶`. -/
noncomputable def beta (X : Finset G) (a : G → ℤ) (Δ : ℕ) : ℝ :=
  Fintype.card G * bad X a Δ / X.card ^ 6

theorem fourier_inversion (ν : G → ℝ) (g : G) :
    (ν g : ℂ) = (∑ χ : AddChar G ℂ, (∑ h, (ν h : ℂ) * χ h) * χ (-g)) / Fintype.card G := by
  have M0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [eq_div_iff M0]
  have : ∀ χ : AddChar G ℂ, (∑ h, (ν h : ℂ) * χ h) * χ (-g)
      = ∑ h, (ν h : ℂ) * χ (h - g) := by
    intro χ
    rw [sum_mul]
    refine sum_congr rfl fun h _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_assoc]
  rw [sum_congr rfl fun χ _ => this χ, sum_comm]
  simp only [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true]

/-- **The discrepancy bound.** Few labels of a set with a pseudorandom majorant lie in a short
interval, when the labels respect most relations between three-term sums. -/
theorem discrepancy {X : Finset G} {a : G → ℤ} {ν : G → ℝ} {K J ρ η : ℝ}
    (H : Host X a ν K J ρ η) (Δ : ℕ) (c : ℤ) {h : ℕ} (h1 : 1 ≤ h) :
    ((X.filter fun x => a x ∈ Icc c (c + h)).card : ℝ) / X.card
      ≤ ρ + 4 * K * J * (h + Δ) / X.card ^ 2 + 2 * η * lam X + √(beta X a Δ) := by
  set n := X.card with hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast H.nonempty.card_pos
  set M := Fintype.card G with hM
  have M0 : (0 : ℝ) < M := by exact_mod_cast Fintype.card_pos
  set Y := X.filter fun x => a x ∈ Icc c (c + h) ∧ 1 ≤ ν x with hY
  set m := Y.card with hm
  set N := h + Δ with hN
  set L := 2 * N with hL
  -- the weighted count
  set P : ℝ := ∑ b ∈ Y, ∑ q ∈ quads X, ν (b + gap q) * weight L (lab a q) with hP
  -- lower bound: keep the terms where the shifted point is again in `Y`
  set Z := (Y ×ˢ quads X).filter fun z => z.1 + gap z.2 ∈ Y with hZ
  have many : (m : ℝ) ^ 2 * n ^ 4 / M ≤ (Z.card : ℝ) := by
    set S := Y ×ˢ (X ×ˢ X) with hS
    set f : G × (G × G) → G := fun z => z.1 + (z.2.1 + z.2.2) with hf
    have coll := card_collisions S f univ fun _ _ => mem_univ _
    have cs : (∑ t : G, ((S.filter fun x => f x = t).card : ℝ)) ^ 2
        ≤ M * ∑ t : G, ((S.filter fun x => f x = t).card : ℝ) ^ 2 := by
      rw [hM, ← card_univ]
      exact sq_sum_le_card_mul_sum_sq
    have tot : ∑ t : G, ((S.filter fun x => f x = t).card : ℝ) = (m : ℝ) * n ^ 2 := by
      have := card_eq_sum_card_fiberwise (f := f) (s := S) (t := univ) fun _ _ => mem_univ _
      rw [← Nat.cast_sum, ← this, hS, card_product, card_product, ← hm, ← hn]
      push_cast
      ring
    have inj : ((S ×ˢ S).filter fun p => f p.1 = f p.2).card ≤ Z.card := by
      refine card_le_card_of_injOn (fun p => (p.1.1, (p.1.2, p.2.2))) (fun p hp => ?_) ?_
      · obtain ⟨hp, e⟩ := mem_filter.1 hp
        obtain ⟨h₁, h₂⟩ := mem_product.1 hp
        obtain ⟨b1, u1⟩ := mem_product.1 h₁
        obtain ⟨b2, u2⟩ := mem_product.1 h₂
        have shift : p.1.1 + gap (p.1.2, p.2.2) = p.2.1 := by
          simp only [hf] at e
          rw [gap, ← add_sub_assoc, e, add_sub_cancel_right]
        exact mem_filter.2 ⟨mem_product.2 ⟨b1, mem_product.2 ⟨u1, u2⟩⟩, by
          change p.1.1 + gap (p.1.2, p.2.2) ∈ Y
          rw [shift]
          exact b2⟩
      · intro p hp p' hp' e
        have e1 := (mem_filter.1 hp).2
        have e2 := (mem_filter.1 hp').2
        simp only [Prod.mk.injEq] at e
        obtain ⟨x1, x2, x3⟩ := e
        have first : p.1 = p'.1 := Prod.ext x1 x2
        refine Prod.ext first (Prod.ext ?_ x3)
        simp only [hf] at e1 e2
        rw [x1, x2, x3] at e1
        exact add_right_cancel (e1.symm.trans e2)
    rw [div_le_iff₀ M0, mul_comm (Z.card : ℝ)]
    have e : (m : ℝ) ^ 2 * n ^ 4 = ((m : ℝ) * n ^ 2) ^ 2 := by ring
    rw [e, ← tot]
    refine cs.trans (mul_le_mul_of_nonneg_left ?_ M0.le)
    rw [coll] at inj
    exact_mod_cast inj
  set good := Z.filter fun z => |lab a z.2| ≤ (N : ℤ) with hgood
  have most : (Z.card : ℝ) - bad X a Δ ≤ good.card := by
    have split := card_filter_add_card_filter_not (s := Z) fun z => |lab a z.2| ≤ (N : ℤ)
    have few : (Z.filter fun z => ¬|lab a z.2| ≤ (N : ℤ)).card ≤ bad X a Δ := by
      refine card_le_card_of_injOn
        (fun z => ((z.2.1, z.1), (z.2.2, z.1 + gap z.2))) (fun z hz => ?_) ?_
      · obtain ⟨hz, far⟩ := mem_filter.1 hz
        obtain ⟨hz, xY⟩ := mem_filter.1 hz
        obtain ⟨bY, hq⟩ := mem_product.1 hz
        obtain ⟨hu, hw⟩ := mem_product.1 hq
        have b' := mem_filter.1 bY
        have x' := mem_filter.1 xY
        refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨hu, b'.1⟩,
          mem_product.2 ⟨hw, x'.1⟩⟩, ?_, ?_⟩
        · simp only [gap]
          abel
        · have i1 := mem_Icc.1 b'.2.1
          have i2 := mem_Icc.1 x'.2.1
          simp only [lab, abs_le, hN, Nat.cast_add] at far
          dsimp only
          rw [lt_abs]
          omega
      · intro z _ z' _ e
        simp only [Prod.mk.injEq] at e
        obtain ⟨⟨x1, x2⟩, x3, _⟩ := e
        exact Prod.ext x2 (Prod.ext x1 x3)
    rw [sub_le_iff_le_add]
    exact_mod_cast (show Z.card ≤ good.card + bad X a Δ by rw [hgood]; omega)
  have lower : (good.card : ℝ) / 2 ≤ P := by
    have each : ∀ z ∈ good, (1 : ℝ) / 2 ≤ ν (z.1 + gap z.2) * weight L (lab a z.2) := by
      intro z hz
      obtain ⟨hz, near⟩ := mem_filter.1 hz
      have v1 := (mem_filter.1 (mem_filter.1 hz).2).2.2
      have w := half_le_weight (m := N) (by omega) near
      exact w.trans (le_mul_of_one_le_left (weight_nonneg _ _) v1)
    calc (good.card : ℝ) / 2 = ∑ _z ∈ good, (1 : ℝ) / 2 := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ z ∈ good, ν (z.1 + gap z.2) * weight L (lab a z.2) := sum_le_sum each
      _ ≤ ∑ z ∈ Y ×ˢ quads X, ν (z.1 + gap z.2) * weight L (lab a z.2) :=
          sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
            fun _ _ _ => mul_nonneg (H.nonneg _) (weight_nonneg _ _)
      _ = P := by rw [hP, sum_product]
  -- upper bound: expand the majorant into characters
  set νh : AddChar G ℂ → ℂ := fun χ => ∑ g, (ν g : ℂ) * χ g with hνh
  set F : AddChar G ℂ → ℂ := fun χ => ∑ b ∈ Y, χ (-b) with hF
  have expand : (P : ℂ) = (∑ χ, νh χ * F χ * quadSum X a L χ) / M := by
    have one : ∀ b, ∀ q : (G × G) × (G × G), ((ν (b + gap q) * weight L (lab a q) : ℝ) : ℂ)
        = (∑ χ, νh χ * (χ (-b) * ((weight L (lab a q) : ℂ) * χ (-gap q)))) / M := by
      intro b q
      rw [Complex.ofReal_mul, fourier_inversion ν, div_mul_eq_mul_div, sum_mul]
      congr 1
      refine sum_congr rfl fun χ _ => ?_
      rw [neg_add, AddChar.map_add_eq_mul]
      ring
    rw [hP]
    push_cast [Complex.ofReal_sum]
    simp only [← Complex.ofReal_mul, one, ← sum_div]
    congr 1
    rw [sum_congr rfl fun b _ => sum_comm, sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [mul_assoc, hF, quadSum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
  have Fle : ∀ χ, ‖F χ‖ ≤ m := by
    intro χ
    refine (norm_sum_le _ _).trans_eq ?_
    simp [AddChar.norm_apply, hm]
  have J0 : 0 ≤ J := by
    have := (Nat.cast_nonneg (α := ℝ) (labelEnergy X a)).trans H.labels
    rw [← hn] at this
    exact nonneg_of_mul_nonneg_left this (pow_pos n0 2)
  have K0 : 0 ≤ K := by
    have := (sum_nonneg fun g _ => H.nonneg g).trans H.mass
    rw [← hn] at this
    exact nonneg_of_mul_nonneg_left this n0
  have term : ∀ χ, ‖νh χ * F χ * quadSum X a L χ‖
      ≤ (if χ = 1 then K * n * m * (J * n ^ 2 * L) else 0)
        + η * n * m * (quadSum X a L χ).re := by
    intro χ
    obtain ⟨r, r0, hr⟩ := quadSum_nonneg X a L χ
    rw [norm_mul, norm_mul, hr, Complex.norm_real, Real.norm_of_nonneg r0, Complex.ofReal_re]
    have η0 := H.eta_nonneg
    split_ifs with c1
    · refine le_add_of_le_of_nonneg (mul_le_mul (mul_le_mul ?_ (Fle χ) (norm_nonneg _)
        (mul_nonneg K0 n0.le)) ?_ r0 (mul_nonneg (mul_nonneg K0 n0.le) (Nat.cast_nonneg _)))
        (mul_nonneg (mul_nonneg (mul_nonneg η0 n0.le) (Nat.cast_nonneg _)) r0)
      · subst c1
        have e : νh 1 = ((∑ g, ν g : ℝ) : ℂ) := by simp [hνh]
        rw [e, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun g _ => H.nonneg g)]
        exact H.mass
      · have e : r = ∑ q ∈ quads X, weight L (lab a q) := by
          apply Complex.ofReal_injective
          rw [← hr, quadSum]
          push_cast
          refine sum_congr rfl fun q _ => ?_
          rw [c1, AddChar.one_apply, mul_one]
        rw [e]
        refine (sum_weight_quads_le X a L).trans (mul_le_mul_of_nonneg_right ?_
          (Nat.cast_nonneg _))
        exact H.labels
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (H.fourier χ c1) (Fle χ) (norm_nonneg _) (mul_nonneg η0 n0.le)) r0
  have upper : P ≤ (K * n * m * (J * n ^ 2 * L) + η * n * m * (M * energy X)) / M := by
    have P0 : 0 ≤ P :=
      sum_nonneg fun b _ => sum_nonneg fun q _ => mul_nonneg (H.nonneg _) (weight_nonneg _ _)
    have : ‖(P : ℂ)‖ ≤ (∑ χ, ‖νh χ * F χ * quadSum X a L χ‖) / M := by
      rw [expand, norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) M0.le
    rw [Complex.norm_real, Real.norm_of_nonneg P0] at this
    refine this.trans (div_le_div_of_nonneg_right ?_ M0.le)
    refine (sum_le_sum fun χ _ => term χ).trans ?_
    rw [sum_add_distrib, sum_ite_eq' univ (1 : AddChar G ℂ), ite_eq_left (mem_univ _), ← mul_sum]
    exact (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left (sum_quadSum_le X a L)
      (mul_nonneg (mul_nonneg H.eta_nonneg n0.le) (Nat.cast_nonneg _)))
  -- combine
  set δ : ℝ := m / n with hδ
  set Q : ℝ := K * J * L / n ^ 2 + η * lam X with hQ
  have Q0 : 0 ≤ Q := by
    have l0 : 0 ≤ lam X := by
      unfold lam
      positivity
    exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg K0 J0) (Nat.cast_nonneg _))
      (sq_nonneg _)) (mul_nonneg H.eta_nonneg l0)
  have β0 : 0 ≤ beta X a Δ := by
    unfold beta
    positivity
  have quad : δ ^ 2 - beta X a Δ ≤ 2 * δ * Q := by
    have chain : ((m : ℝ) ^ 2 * n ^ 4 / M - bad X a Δ) / 2
        ≤ (K * n * m * (J * n ^ 2 * L) + η * n * m * (M * energy X)) / M :=
      le_trans (by linarith) (lower.trans upper)
    have e1 : δ ^ 2 - beta X a Δ
        = (2 * M / n ^ 6) * (((m : ℝ) ^ 2 * n ^ 4 / M - bad X a Δ) / 2) := by
      rw [hδ, beta, ← hM, ← hn]
      field_simp
    have e2 : 2 * δ * Q = (2 * M / n ^ 6)
        * ((K * n * m * (J * n ^ 2 * L) + η * n * m * (M * energy X)) / M) := by
      rw [hδ, hQ, lam, ← hM, ← hn]
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left chain (by positivity)
  have root : δ ≤ 2 * Q + √(beta X a Δ) := by
    have s0 := Real.sqrt_nonneg (beta X a Δ)
    have s2 := Real.sq_sqrt β0
    by_contra c1
    push Not at c1
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : √(beta X a Δ) ≤ δ) s0,
      mul_nonneg Q0 s0]
  -- the points not covered by the majorant
  have count : (X.filter fun x => a x ∈ Icc c (c + h)).card
      ≤ m + (X.filter fun x => ν x < 1).card := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    obtain ⟨xX, xI⟩ := mem_filter.1 hx
    rcases le_or_gt 1 (ν x) with c1 | c1
    · exact mem_union_left _ (mem_filter.2 ⟨xX, xI, c1⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨xX, c1⟩)
  have final : ((X.filter fun x => a x ∈ Icc c (c + h)).card : ℝ) / n ≤ δ + ρ := by
    have cov := H.cover
    rw [← hn] at cov
    rw [hδ, div_add' _ _ _ n0.ne']
    refine div_le_div_of_nonneg_right ?_ n0.le
    have : ((X.filter fun x => a x ∈ Icc c (c + h)).card : ℝ)
        ≤ m + (X.filter fun x => ν x < 1).card := by exact_mod_cast count
    linarith
  have e : 2 * Q = 4 * K * J * (h + Δ) / n ^ 2 + 2 * η * lam X := by
    rw [hQ, hL, hN]
    push_cast
    ring
  linarith

/-! ### From concentration to gaps -/

/-- The `i`-th smallest element of `S`. -/
noncomputable def nth (S : Finset ℤ) (i : ℕ) : ℤ :=
  if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 0

/-- The sum of the squares of the gaps of `S`. -/
noncomputable def gapCost (S : Finset ℤ) : ℤ :=
  ∑ i ∈ range (S.card - 1), (nth S (i + 1) - nth S i) ^ 2

theorem gapCost_nonneg (S : Finset ℤ) : 0 ≤ gapCost S :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- All unordered sums, including doubles. -/
def sumset (A : Finset ℤ) : Finset ℤ := (A ×ˢ A).image fun p => p.1 + p.2

/-- The mean square gap of the sumset. -/
noncomputable def meanSq (A : Finset ℤ) : ℝ := (gapCost (sumset A) : ℝ) / (sumset A).card

theorem nth_mem (S : Finset ℤ) {i : ℕ} (h : i < S.card) : nth S i ∈ S := by
  rw [nth, dite_eq_left h]
  exact orderEmbOfFin_mem _ _ _

theorem nth_lt (S : Finset ℤ) {i j : ℕ} (hij : i < j) (h : j < S.card) : nth S i < nth S j := by
  rw [nth, nth, dite_eq_left h, dite_eq_left (hij.trans h)]
  exact (S.orderEmbOfFin rfl).strictMono hij

theorem exists_nth (S : Finset ℤ) {x : ℤ} (hx : x ∈ S) : ∃ i < S.card, nth S i = x := by
  have : x ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hx
  obtain ⟨⟨i, h⟩, e⟩ := this
  exact ⟨i, h, by rw [nth, dite_eq_left h, e]⟩

/-- The part of the segment from `p` to `q` inside the window `[D, 2 D]`. -/
def piece (D p q : ℤ) : ℤ := (min q (2 * D) - min q D) - (min p (2 * D) - min p D)

theorem piece_nonneg {D p q : ℤ} (D0 : 0 ≤ D) (pq : p ≤ q) : 0 ≤ piece D p q := by
  unfold piece
  omega

/-- The windows at distinct powers of two do not overlap. -/
theorem sum_piece_le {p q : ℤ} (pq : p ≤ q) (u v : ℕ) (uv : u ≤ v) :
    ∑ j ∈ Ico u v, piece (2 ^ j) p q ≤ q - p := by
  have tel : ∀ x : ℤ, ∑ j ∈ Ico u v, (min x (2 * 2 ^ j) - min x (2 ^ j))
      = min x (2 ^ v) - min x (2 ^ u) := by
    intro x
    rw [← sum_Ico_sub (fun j => min x (2 ^ j : ℤ)) uv]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ']
  have le : (2 : ℤ) ^ u ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) uv
  unfold piece
  rw [sum_sub_distrib, tel, tel]
  omega

/-- The gaps meeting one window cost at least the square of its length divided by their
number. -/
theorem window_cost (S : Finset ℤ) (D : ℤ) (D0 : 0 ≤ D) (S1 : 0 < S.card)
    (low : nth S 0 ≤ D) (high : ∃ x ∈ S, 2 * D ≤ x) :
    D ^ 2 ≤ ((S.filter fun x => D ≤ x ∧ x ≤ 2 * D).card + 1 : ℕ)
      * ∑ i ∈ range (S.card - 1), piece D (nth S i) (nth S (i + 1)) ^ 2 := by
  set f := fun i => piece D (nth S i) (nth S (i + 1)) with hf
  have total : ∑ i ∈ range (S.card - 1), f i = D := by
    have : ∑ i ∈ range (S.card - 1), f i
        = (min (nth S (S.card - 1)) (2 * D) - min (nth S (S.card - 1)) D)
          - (min (nth S 0) (2 * D) - min (nth S 0) D) :=
      sum_range_sub (fun i => min (nth S i) (2 * D) - min (nth S i) D) _
    obtain ⟨x, hx, xD⟩ := high
    obtain ⟨i, hi, e⟩ := exists_nth S hx
    have top : x ≤ nth S (S.card - 1) := by
      rcases Nat.lt_or_ge i (S.card - 1) with c | c
      · exact e ▸ (nth_lt S c (by omega)).le
      · exact e ▸ le_of_eq (by rw [show i = S.card - 1 by omega])
    rw [this]
    omega
  set T := (range (S.card - 1)).filter fun i => f i ≠ 0 with hT
  have few : T.card ≤ (S.filter fun x => D ≤ x ∧ x ≤ 2 * D).card + 1 := by
    have meet : ∀ i ∈ T, D < nth S (i + 1) ∧ nth S i < 2 * D := by
      intro i hi
      obtain ⟨hi, ne⟩ := mem_filter.1 hi
      rw [mem_range] at hi
      have lt : nth S i < nth S (i + 1) := nth_lt S (Nat.lt_succ_self i) (by omega)
      simp only [hf, piece] at ne
      omega
    set U := T.filter fun i => nth S (i + 1) ≤ 2 * D with hU
    set V := T.filter fun i => ¬nth S (i + 1) ≤ 2 * D with hV
    have split : U.card + V.card = T.card := card_filter_add_card_filter_not _
    have cU : U.card ≤ (S.filter fun x => D ≤ x ∧ x ≤ 2 * D).card := by
      refine card_le_card_of_injOn (fun i => nth S (i + 1)) (fun i hi => ?_) ?_
      · obtain ⟨hi, le⟩ := mem_filter.1 hi
        have := mem_range.1 (mem_filter.1 hi).1
        exact mem_filter.2 ⟨nth_mem S (by omega), (meet i hi).1.le, le⟩
      · intro i hi j hj e
        have bi := mem_range.1 (mem_filter.1 (mem_filter.1 hi).1).1
        have bj := mem_range.1 (mem_filter.1 (mem_filter.1 hj).1).1
        rcases lt_trichotomy i j with c | c | c
        · exact absurd e (nth_lt S (by omega : i + 1 < j + 1) (by omega)).ne
        · exact c
        · exact absurd e (nth_lt S (by omega : j + 1 < i + 1) (by omega)).ne'
    have cV : V.card ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => ?_
      obtain ⟨hi, oi⟩ := mem_filter.1 hi
      obtain ⟨hj, oj⟩ := mem_filter.1 hj
      have bi := mem_range.1 (mem_filter.1 hi).1
      have bj := mem_range.1 (mem_filter.1 hj).1
      have key : ∀ i j, i < j → j < S.card - 1 → ¬nth S (i + 1) ≤ 2 * D →
          nth S j < 2 * D → False := by
        intro i j c bj o l
        rcases Nat.lt_or_ge (i + 1) j with c' | c'
        · have := nth_lt S c' (by omega : j < S.card)
          omega
        · rw [show i + 1 = j by omega] at o
          omega
      rcases lt_trichotomy i j with c | c | c
      · exact (key i j c bj oi (meet j hj).2).elim
      · exact c
      · exact (key j i c bi oj (meet i hi).2).elim
    omega
  have restrict : ∀ g : ℕ → ℤ, (∀ i, f i = 0 → g i = 0) →
      ∑ i ∈ T, g i = ∑ i ∈ range (S.card - 1), g i := by
    intro g hg
    refine sum_subset (filter_subset _ _) fun i hi c => hg i ?_
    by_contra ne
    exact c (mem_filter.2 ⟨hi, ne⟩)
  have cs : (∑ i ∈ T, f i) ^ 2 ≤ T.card * ∑ i ∈ T, f i ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [restrict f fun _ h => h, restrict (fun i => f i ^ 2) fun _ h => by simp [h], total] at cs
  refine cs.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact_mod_cast few

/-- **Dyadic windows.** The gap cost is at least the sum over disjoint windows. -/
theorem windows_le_gapCost (S : Finset ℤ) (u v : ℕ) (uv : u ≤ v) :
    ∑ j ∈ Ico u v, ∑ i ∈ range (S.card - 1), piece (2 ^ j) (nth S i) (nth S (i + 1)) ^ 2
      ≤ gapCost S := by
  rw [sum_comm, gapCost]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.1 hi
  have pq := (nth_lt S (Nat.lt_succ_self i) (by omega : i + 1 < S.card)).le
  have nn : ∀ j ∈ Ico u v, 0 ≤ piece (2 ^ j) (nth S i) (nth S (i + 1)) :=
    fun j _ => piece_nonneg (by positivity) pq
  exact (sum_sq_le_sq_sum_of_nonneg nn).trans
    (pow_le_pow_left₀ (sum_nonneg nn) (sum_piece_le pq u v uv) 2)

/-- The number of integers `j` with `x ≤ 2 ^ j ≤ y` is at least `log₂ (y / x) - 1`. -/
theorem exists_powers {x y : ℝ} (x1 : 1 ≤ x) (xy : 2 * x ≤ y) :
    ∃ u v : ℕ, u ≤ v ∧ Real.logb 2 (y / (2 * x)) ≤ (v - u : ℕ) ∧
      ∀ j ∈ Ico u v, x ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ y := by
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have two : (1 : ℝ) < 2 := one_lt_two
  set u := ⌈Real.logb 2 x⌉₊ with hu
  set w := ⌊Real.logb 2 y⌋₊ with hw
  have lx : 0 ≤ Real.logb 2 x := Real.logb_nonneg two x1
  have ly : Real.logb 2 x + 1 ≤ Real.logb 2 y := by
    have := Real.logb_le_logb_of_le two (by positivity) xy
    rw [Real.logb_mul two_ne_zero x0.ne', Real.logb_self_eq_one two] at this
    linarith
  have hu1 : Real.logb 2 x ≤ u := Nat.le_ceil _
  have hu2 : (u : ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one lx
  have hw1 : (w : ℝ) ≤ Real.logb 2 y := Nat.floor_le (by linarith)
  have hw2 : Real.logb 2 y < w + 1 := Nat.lt_floor_add_one _
  have uw : u ≤ w + 1 := by
    have : (u : ℝ) < (w : ℝ) + 1 := by linarith
    exact le_of_lt (by exact_mod_cast this)
  refine ⟨u, w + 1, uw, ?_, fun j hj => ?_⟩
  · rw [Real.logb_div y0.ne' (by positivity), Real.logb_mul two_ne_zero x0.ne',
      Real.logb_self_eq_one two, Nat.cast_sub uw]
    push_cast
    linarith
  · obtain ⟨j1, j2⟩ := mem_Ico.1 hj
    have a : Real.logb 2 x ≤ j := hu1.trans (by exact_mod_cast j1)
    have b : (j : ℝ) ≤ Real.logb 2 y :=
      le_trans (by exact_mod_cast (by omega : j ≤ w)) hw1
    rw [Real.logb_le_iff_le_rpow two x0, Real.rpow_natCast] at a
    rw [Real.le_logb_iff_rpow_le two y0, Real.rpow_natCast] at b
    exact ⟨a, b⟩

/-- Every Sidon set. -/
def IsSidon {α : Type*} [Add α] (A : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∧ b = d ∨ a = d ∧ b = c

/-- A Sidon set of integers has diameter at least `n (n - 1) / 2`. -/
theorem sidon_diameter {A : Finset ℤ} (hA : IsSidon A) (ne : A.Nonempty) :
    (A.card : ℤ) * (A.card - 1) ≤ 2 * (A.max' ne - A.min' ne) := by
  set up := A.offDiag.filter fun p => p.1 < p.2 with hup
  set down := A.offDiag.filter fun p => ¬p.1 < p.2 with hdown
  have split : up.card + down.card = A.offDiag.card := card_filter_add_card_filter_not _
  have swap : down.card ≤ up.card := by
    refine card_le_card_of_injOn Prod.swap (fun p hp => ?_) Prod.swap_injective.injOn
    obtain ⟨hp, c⟩ := mem_filter.1 hp
    obtain ⟨h₁, h₂, ne⟩ := mem_offDiag.1 hp
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨h₂, h₁, ne.symm⟩,
      lt_of_le_of_ne (not_lt.1 c) ne.symm⟩
  have le : up.card ≤ (Ioc 0 (A.max' ne - A.min' ne)).card := by
    refine card_le_card_of_injOn (fun p => p.2 - p.1) (fun p hp => ?_) ?_
    · obtain ⟨hp, c⟩ := mem_filter.1 hp
      obtain ⟨h₁, h₂, _⟩ := mem_offDiag.1 hp
      have a := A.min'_le _ h₁
      have b := A.le_max' _ h₂
      rw [coe_Ioc, Set.mem_Ioc]
      dsimp only
      omega
    · intro p hp q hq e
      obtain ⟨hp, c⟩ := mem_filter.1 hp
      obtain ⟨hq, c'⟩ := mem_filter.1 hq
      obtain ⟨h₁, h₂, _⟩ := mem_offDiag.1 hp
      obtain ⟨k₁, k₂, _⟩ := mem_offDiag.1 hq
      dsimp only at e
      rcases hA _ h₂ _ k₁ _ k₂ _ h₁ (by omega) with ⟨x, y⟩ | ⟨x, y⟩
      · exact Prod.ext y.symm x
      · omega
  have d0 : 0 ≤ A.max' ne - A.min' ne := by
    have := A.min'_le _ (A.max'_mem ne)
    omega
  rw [Int.card_Ioc, sub_zero] at le
  have off := A.offDiag_card
  have n1 : 1 ≤ A.card := ne.card_pos
  have sq : A.card ≤ A.card * A.card := Nat.le_mul_self _
  have : A.card * A.card - A.card ≤ 2 * (A.max' ne - A.min' ne).toNat := by omega
  have z : ((A.card * A.card - A.card : ℕ) : ℤ)
      ≤ ((2 * (A.max' ne - A.min' ne).toNat : ℕ) : ℤ) := by exact_mod_cast this
  rw [Nat.cast_sub sq] at z
  push_cast at z
  rw [Int.toNat_of_nonneg d0] at z
  linarith

/-- The error term of the gap bound. -/
noncomputable def errorTerm (X : Finset G) (a : G → ℤ) (K J ρ η : ℝ) (Δ : ℕ) : ℝ :=
  1 / X.card + ρ + 4 * K * J * Δ / X.card ^ 2 + 2 * η * lam X + √(beta X a Δ)

/-- **Mean square gaps.** A Sidon image with a small error term has large mean square gaps. -/
theorem le_meanSq {X : Finset G} {a : G → ℤ} {ν : G → ℝ} {K J ρ η : ℝ}
    (H : Host X a ν K J ρ η) (Δ : ℕ) (hA : IsSidon (X.image a)) (n2 : 2 ≤ X.card)
    (K1 : 1 ≤ K) :
    max 0 (Real.logb 2 (1 / (32 * errorTerm X a K J ρ η Δ))) / (82 * (K * J) ^ 2)
      ≤ meanSq (X.image a) := by
  set n := X.card with hn
  set A := X.image a with hAdef
  have An : A.card = n := card_image_of_injOn H.inj
  have Ane : A.Nonempty := H.nonempty.image _
  set S := sumset A with hS
  have nr : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have n0 : (0 : ℝ) < n := by linarith
  have J1 : 1 ≤ J := by
    have le : n ^ 2 ≤ labelEnergy X a := by
      have : (X ×ˢ X).card ≤ labelEnergy X a := by
        refine card_le_card_of_injOn (fun p => (p, p)) (fun p hp => ?_)
          fun _ _ _ _ e => (Prod.mk.inj e).1
        exact mem_filter.2 ⟨mem_product.2 ⟨hp, hp⟩, by simp [lab]⟩
      rw [card_product] at this
      rw [sq]
      exact this
    have := (show (n : ℝ) ^ 2 ≤ labelEnergy X a by exact_mod_cast le).trans H.labels
    rw [← hn] at this
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (pow_pos n0 2)
  have KJ : 1 ≤ K * J := one_le_mul_of_one_le_of_one_le K1 J1
  have Q0 : 0 ≤ meanSq A := by
    unfold meanSq
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    exact_mod_cast gapCost_nonneg _
  have den : 0 < 82 * (K * J) ^ 2 := by
    have : 0 < K * J := by linarith
    positivity
  rw [div_le_iff₀ den]
  refine max_le (mul_nonneg Q0 den.le) ?_
  set U := errorTerm X a K J ρ η Δ with hU
  have ρ0 : 0 ≤ ρ := by
    have := (Nat.cast_nonneg (α := ℝ) _).trans H.cover
    rw [← hn] at this
    exact nonneg_of_mul_nonneg_left this n0
  have l0 : 0 ≤ lam X := by
    unfold lam
    positivity
  have rest0 : 0 ≤ ρ + 4 * K * J * Δ / (n : ℝ) ^ 2 + 2 * η * lam X + √(beta X a Δ) := by
    have e0 := H.eta_nonneg
    have k0 : 0 ≤ K := by linarith
    have j0 : 0 ≤ J := by linarith
    positivity
  have Ue : U = 1 / n + (ρ + 4 * K * J * Δ / (n : ℝ) ^ 2 + 2 * η * lam X + √(beta X a Δ)) := by
    rw [hU, errorTerm, ← hn]
    ring
  have Un : 1 / (n : ℝ) ≤ U := by
    rw [Ue]
    linarith
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) Un
  -- nothing to prove unless the logarithm is positive
  rcases le_or_gt (1 / (32 * U)) 1 with small | big
  · exact (Real.logb_nonpos one_lt_two (by positivity) small).trans (mul_nonneg Q0 den.le)
  have U32 : 32 * U < 1 := by
    rwa [lt_div_iff₀ (by positivity), one_mul] at big
  have nU : (n : ℝ) ≤ n ^ 2 * U := by
    have := mul_le_mul_of_nonneg_left Un (sq_nonneg (n : ℝ))
    rwa [show (n : ℝ) ^ 2 * (1 / n) = n by field_simp] at this
  obtain ⟨u, v, uv, count, win⟩ := exists_powers (x := (n : ℝ) ^ 2 * U) (y := (n : ℝ) ^ 2 / 16)
    (by linarith) (by nlinarith [sq_nonneg (n : ℝ)])
  rw [show (n : ℝ) ^ 2 / 16 / (2 * ((n : ℝ) ^ 2 * U)) = 1 / (32 * U) by
    field_simp
    ring] at count
  refine count.trans ?_
  set μ := A.min' Ane with hμ
  set top := A.max' Ane with htop
  have diam : (n : ℝ) ^ 2 / 4 ≤ (top : ℝ) - μ := by
    have := sidon_diameter hA Ane
    rw [An, ← hμ, ← htop] at this
    have c : (n : ℝ) * (n - 1) ≤ 2 * ((top : ℝ) - μ) := by exact_mod_cast this
    nlinarith
  -- translate the sumset so that it starts at zero
  set T := S.image (fun x => x - 2 * μ) with hT
  have inj : Set.InjOn (fun x : ℤ => x - 2 * μ) S := fun x _ y _ e => by
    dsimp only at e
    omega
  have Tcard : T.card = S.card := card_image_of_injOn inj
  have mem_T : ∀ x ∈ T, ∃ p ∈ A, ∃ q ∈ A, (p - μ) + (q - μ) = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hy
    obtain ⟨hp, hq⟩ := mem_product.1 hpq
    exact ⟨p, hp, q, hq, by ring⟩
  have sum_T : ∀ p ∈ A, ∀ q ∈ A, p + q - 2 * μ ∈ T := fun p hp q hq =>
    mem_image.2 ⟨p + q, mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, rfl⟩, rfl⟩
  have zero_T : (0 : ℤ) ∈ T := by
    have := sum_T μ (A.min'_mem Ane) μ (A.min'_mem Ane)
    rwa [show μ + μ - 2 * μ = 0 by ring] at this
  have T0 : 0 < T.card := card_pos.2 ⟨0, zero_T⟩
  have first : nth T 0 ≤ 0 := by
    obtain ⟨i, hi, e⟩ := exists_nth T zero_T
    rcases Nat.eq_zero_or_pos i with c | c
    · rw [c] at e
      omega
    · exact e ▸ (nth_lt T c hi).le
  have Sn : S.card ≤ n ^ 2 := by
    refine card_image_le.trans_eq ?_
    rw [card_product, An, sq]
  -- each window costs a fixed multiple of `n²`
  have each : ∀ j ∈ Ico u v, (n : ℝ) ^ 2 / (82 * (K * J) ^ 2)
      ≤ ∑ i ∈ range (T.card - 1), ((piece (2 ^ j) (nth T i) (nth T (i + 1)) : ℤ) : ℝ) ^ 2 := by
    intro j hj
    obtain ⟨lo, hi⟩ := win j hj
    set D : ℤ := 2 ^ j with hD
    have Dr : ((D : ℤ) : ℝ) = (2 : ℝ) ^ j := by
      rw [hD]
      push_cast
      rfl
    rw [← Dr] at lo hi
    have D0 : 0 ≤ D := by positivity
    have Dn : (n : ℝ) ≤ D := nU.trans lo
    have Dpos : (0 : ℝ) < D := lt_of_lt_of_le n0 Dn
    -- the labels which can enter the window
    have few : ((X.filter fun x => a x ∈ Icc μ (μ + (2 * D.toNat : ℕ))).card : ℝ)
        ≤ 9 * (K * J) * D / n := by
      have h1 : 1 ≤ 2 * D.toNat := by
        have : (0 : ℤ) < D := by exact_mod_cast Dpos
        omega
      have disc := discrepancy H Δ μ h1
      rw [← hn, div_le_iff₀ n0] at disc
      refine disc.trans ?_
      have Dnat : ((2 * D.toNat : ℕ) : ℝ) = 2 * (D : ℝ) := by
        have : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg D0
        have c : ((D.toNat : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast this
        push_cast [c]
        ring
      have e : (ρ + 4 * K * J * (((2 * D.toNat : ℕ) : ℝ) + Δ) / (n : ℝ) ^ 2
            + 2 * η * lam X + √(beta X a Δ)) * n
          = (U - 1 / n) * n + 8 * (K * J) * D / n := by
        rw [Dnat, Ue]
        field_simp
        ring
      rw [e]
      have a1 : (U - 1 / (n : ℝ)) * n ≤ U * n :=
        mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 1 / (n : ℝ) by positivity]) n0.le
      have a2 : U * n ≤ D / n := by
        rw [le_div_iff₀ n0]
        nlinarith
      have a3 : (D : ℝ) / n ≤ K * J * D / n :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left Dpos.le KJ) n0.le
      have e2 : 9 * (K * J) * (D : ℝ) / n = K * J * D / n + 8 * (K * J) * D / n := by ring
      rw [e2]
      linarith
    set I := X.filter fun x => a x ∈ Icc μ (μ + (2 * D.toNat : ℕ)) with hI
    set k := I.card with hk
    have inside : (T.filter fun x => D ≤ x ∧ x ≤ 2 * D).card ≤ (sumset (I.image a)).card := by
      refine card_le_card_of_injOn (fun x => x + 2 * μ) (fun x hx => ?_)
        fun x _ y _ e => add_right_cancel e
      obtain ⟨xT, _, x2⟩ := mem_filter.1 hx
      obtain ⟨p, hp, q, hq, e⟩ := mem_T x xT
      have mp := A.min'_le _ hp
      have mq := A.min'_le _ hq
      rw [← hμ] at mp mq
      have back : ∀ r ∈ A, μ ≤ r → r - μ ≤ 2 * D → r ∈ I.image a := by
        intro r hr r1 r2
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hr
        exact mem_image.2 ⟨y, mem_filter.2 ⟨hy, mem_Icc.2 ⟨r1, by omega⟩⟩, rfl⟩
      exact mem_image.2 ⟨(p, q), mem_product.2 ⟨back p hp mp (by omega),
        back q hq mq (by omega)⟩, by dsimp only; omega⟩
    have pairs : (sumset (I.image a)).card * 2 ≤ k * (k + 1) := by
      have : (sumset (I.image a)).card ≤ ((I.image a).sym2).card := by
        refine card_le_card_of_surjOn
          (Sym2.lift ⟨fun x y : ℤ => x + y, fun x y => add_comm x y⟩) fun z hz => ?_
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hz
        obtain ⟨hp, hq⟩ := mem_product.1 hpq
        exact ⟨s(p, q), mk_mem_sym2_iff.2 ⟨hp, hq⟩, rfl⟩
      rw [card_sym2, Nat.choose_two_right] at this
      have le : (I.image a).card ≤ k := card_image_le
      have mono : ((I.image a).card + 1) * (I.image a).card ≤ (k + 1) * k :=
        Nat.mul_le_mul (by omega) le
      have even := Nat.div_mul_le_self (((I.image a).card + 1) * ((I.image a).card + 1 - 1)) 2
      rw [Nat.add_sub_cancel] at this even
      rw [mul_comm k]
      omega
    have pieces : ((((T.filter fun x => D ≤ x ∧ x ≤ 2 * D).card + 1 : ℕ)) : ℝ)
        ≤ 82 * (K * J) ^ 2 * (D : ℝ) ^ 2 / n ^ 2 := by
      set c : ℝ := K * J * D / n with hc
      have c1 : 1 ≤ c := by
        rw [hc, le_div_iff₀ n0, one_mul]
        exact Dn.trans (le_mul_of_one_le_left Dpos.le KJ)
      have kc : (k : ℝ) ≤ 9 * c := by
        refine few.trans_eq ?_
        rw [hc]
        ring
      have two : (((T.filter fun x => D ≤ x ∧ x ≤ 2 * D).card : ℕ) : ℝ) * 2
          ≤ (k : ℝ) * (k + 1) := by
        exact_mod_cast (Nat.mul_le_mul_right 2 inside).trans pairs
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have e : 82 * (K * J) ^ 2 * (D : ℝ) ^ 2 / n ^ 2 = 82 * c ^ 2 := by
        rw [hc]
        field_simp
      rw [e, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_le_mul kc (by linarith : (k : ℝ) + 1 ≤ 9 * c + 1) (by linarith)
        (by linarith)]
    have cost := window_cost T D D0 T0 (first.trans D0) (by
      refine ⟨top + top - 2 * μ, sum_T _ (A.max'_mem Ane) _ (A.max'_mem Ane), ?_⟩
      have : 2 * (D : ℝ) ≤ (top : ℝ) + top - 2 * μ := by
        nlinarith [sq_nonneg (n : ℝ)]
      exact_mod_cast this)
    have costr : (D : ℝ) ^ 2
        ≤ ((((T.filter fun x => D ≤ x ∧ x ≤ 2 * D).card + 1 : ℕ)) : ℝ)
          * ∑ i ∈ range (T.card - 1), ((piece D (nth T i) (nth T (i + 1)) : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast cost
    have nn : 0 ≤ ∑ i ∈ range (T.card - 1), ((piece D (nth T i) (nth T (i + 1)) : ℤ) : ℝ) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have := costr.trans (mul_le_mul_of_nonneg_right pieces nn)
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos n0 2)] at this
    rw [div_le_iff₀ den]
    refine le_of_mul_le_mul_left ?_ (pow_pos Dpos 2)
    linear_combination this
  -- add up the windows
  have all : ((v - u : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (82 * (K * J) ^ 2)) ≤ gapCost T := by
    have le : ∑ j ∈ Ico u v, ∑ i ∈ range (T.card - 1),
        ((piece (2 ^ j) (nth T i) (nth T (i + 1)) : ℤ) : ℝ) ^ 2 ≤ gapCost T := by
      exact_mod_cast windows_le_gapCost T u v uv
    refine le_trans ?_ le
    rw [← Nat.card_Ico, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum each
  -- translation does not change the gaps
  have same : gapCost T = gapCost S := by
    have nth_T : ∀ i < S.card, nth T i = nth S i - 2 * μ := by
      intro i hi
      have hi' : i < T.card := Tcard ▸ hi
      have e : (fun j : Fin T.card => nth S j - 2 * μ) = T.orderEmbOfFin rfl := by
        refine orderEmbOfFin_unique rfl (fun j => ?_) fun j k jk => ?_
        · exact mem_image_of_mem _ (nth_mem S (Tcard ▸ j.isLt))
        · have := nth_lt S (show (j : ℕ) < k from jk) (Tcard ▸ k.isLt)
          change nth S j - 2 * μ < nth S k - 2 * μ
          omega
      rw [nth, dite_eq_left hi']
      exact (congrFun e ⟨i, hi'⟩).symm
    rw [gapCost, gapCost, Tcard]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [nth_T i (by omega), nth_T (i + 1) (by omega)]
    ring
  rw [same] at all
  have S0 : (0 : ℝ) < S.card := by
    rw [← Tcard]
    exact_mod_cast T0
  have Snr : (S.card : ℝ) ≤ n ^ 2 := by exact_mod_cast Sn
  rw [meanSq, ← hS, div_mul_eq_mul_div, le_div_iff₀ S0]
  refine le_of_mul_le_mul_right ?_ (pow_pos n0 2)
  have w0 : (0 : ℝ) ≤ (v - u : ℕ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right all den.le
  rw [show ((v - u : ℕ) : ℝ) * ((n : ℝ) ^ 2 / (82 * (K * J) ^ 2)) * (82 * (K * J) ^ 2)
    = ((v - u : ℕ) : ℝ) * n ^ 2 by
      have : K * J ≠ 0 := by
        intro h
        linarith
      field_simp] at this
  calc ((v - u : ℕ) : ℝ) * S.card * n ^ 2 = (((v - u : ℕ) : ℝ) * n ^ 2) * S.card := by ring
    _ ≤ ((gapCost S : ℝ) * (82 * (K * J) ^ 2)) * S.card :=
        mul_le_mul_of_nonneg_right this S0.le
    _ ≤ ((gapCost S : ℝ) * (82 * (K * J) ^ 2)) * n ^ 2 := by
        refine mul_le_mul_of_nonneg_left Snr (mul_nonneg ?_ den.le)
        exact_mod_cast gapCost_nonneg _

/-- The character sums of a Sidon set of nearly maximal size are small. -/
theorem sidon_char_bound {C : Finset G} (hC : IsSidon C) (ne : C.Nonempty)
    (χ : AddChar G ℂ) (χ1 : χ ≠ 1) :
    ‖∑ x ∈ C, χ x‖ ^ 2 ≤ Fintype.card G - 1 - C.card * (C.card - 1) + (C.card - 1) := by
  set D := C.offDiag.image fun p => p.1 - p.2 with hD
  have inj : Set.InjOn (fun p : G × G => p.1 - p.2) C.offDiag := by
    rintro ⟨x, y⟩ h ⟨z, w⟩ h' e
    obtain ⟨hx, hy, ne⟩ := mem_offDiag.1 h
    obtain ⟨hz, hw, _⟩ := mem_offDiag.1 h'
    have : x + w = z + y := by
      have := sub_eq_sub_iff_add_eq_add.1 e
      simpa using this
    rcases hC x hx w hw z hz y hy this with ⟨a, b⟩ | ⟨a, _⟩
    · exact Prod.ext a b.symm
    · exact absurd a ne
  have Dcard : (D.card : ℝ) = C.card * (C.card - 1) := by
    rw [hD, card_image_of_injOn inj, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  have D0 : (0 : G) ∉ D := by
    intro h
    obtain ⟨p, hp, e⟩ := mem_image.1 h
    exact (mem_offDiag.1 hp).2.2 (sub_eq_zero.1 e)
  set E := (univ.erase (0 : G)) \ D with hE
  have Ecard : (E.card : ℝ) = Fintype.card G - 1 - C.card * (C.card - 1) := by
    have sub : D ⊆ univ.erase (0 : G) := fun d hd =>
      mem_erase.2 ⟨fun h => D0 (h ▸ hd), mem_univ _⟩
    rw [hE, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), Dcard,
      card_erase_of_mem (mem_univ _), card_univ, Nat.cast_pred Fintype.card_pos]
  have whole : ∑ g, χ g = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 χ1
  have rest : ∑ d ∈ D, χ d = -1 - ∑ d ∈ E, χ d := by
    have sub : D ⊆ univ.erase (0 : G) := fun d hd =>
      mem_erase.2 ⟨fun h => D0 (h ▸ hd), mem_univ _⟩
    have a := sum_sdiff (f := fun g => χ g) sub
    have b := sum_erase_add univ (fun g => χ g) (mem_univ (0 : G))
    rw [whole, AddChar.map_zero_eq_one] at b
    rw [← hE] at a
    linear_combination a + b
  have square : (∑ x ∈ C, χ x) * conj (∑ x ∈ C, χ x) = C.card + ∑ d ∈ D, χ d := by
    rw [map_sum, sum_mul_sum, ← sum_product', ← diag_union_offDiag,
      sum_union (disjoint_diag_offDiag _), hD, sum_image inj]
    congr 1
    · rw [sum_congr rfl fun p hp => by
        rw [conj_char, ← AddChar.map_add_eq_mul, (mem_diag.1 hp).2, add_neg_cancel,
          AddChar.map_zero_eq_one]]
      simp
    · refine sum_congr rfl fun p _ => ?_
      rw [conj_char, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  have norm : ((‖∑ x ∈ C, χ x‖ ^ 2 : ℝ) : ℂ) = ((C.card : ℂ) - 1) - ∑ d ∈ E, χ d := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', square, rest]
    ring
  have le : ‖((C.card : ℂ) - 1) - ∑ d ∈ E, χ d‖ ≤ ‖(C.card : ℂ) - 1‖ + E.card := by
    refine (norm_sub_le _ _).trans ((add_le_add_iff_left _).2 ?_)
    refine (norm_sum_le _ _).trans_eq ?_
    simp [AddChar.norm_apply]
  rw [← norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Ecard] at le
  have c1 : (1 : ℝ) ≤ C.card := by exact_mod_cast ne.card_pos
  rw [show (C.card : ℂ) - 1 = (((C.card : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)] at le
  linarith

/-- A set carried to a Sidon set by an injection has at most `2 n²` additive quadruples. -/
theorem quadruples_le {α β : Type*} [DecidableEq α] [Add β] [DecidableEq β] (X : Finset α)
    (f : α → β) (inj : Set.InjOn f X) (hf : IsSidon (X.image f)) :
    (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter fun q => f q.1.1 + f q.1.2 = f q.2.1 + f q.2.2).card
      ≤ 2 * X.card ^ 2 := by
  have sub : (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter fun q => f q.1.1 + f q.1.2 = f q.2.1 + f q.2.2)
      ⊆ (X ×ˢ X).image (fun p => (p, p)) ∪ (X ×ˢ X).image (fun p => (p, p.swap)) := by
    rintro ⟨⟨u, v⟩, w, z⟩ h
    obtain ⟨h, e⟩ := mem_filter.1 h
    obtain ⟨h₁, h₂⟩ := mem_product.1 h
    obtain ⟨hu, hv⟩ := mem_product.1 h₁
    obtain ⟨hw, hz⟩ := mem_product.1 h₂
    have m : ∀ x ∈ X, f x ∈ X.image f := fun x hx => mem_image_of_mem _ hx
    rcases hf _ (m u hu) _ (m v hv) _ (m w hw) _ (m z hz) e with ⟨a, b⟩ | ⟨a, b⟩
    · have e1 : u = w := inj hu hw a
      have e2 : v = z := inj hv hz b
      exact mem_union_left _ (mem_image.2 ⟨(u, v), h₁, by rw [← e1, ← e2]⟩)
    · have e1 : u = z := inj hu hz a
      have e2 : v = w := inj hv hw b
      exact mem_union_right _ (mem_image.2 ⟨(u, v), h₁, by rw [← e1, ← e2]; rfl⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have a : ((X ×ˢ X).image fun p => (p, p)).card ≤ X.card ^ 2 :=
    card_image_le.trans_eq (by rw [card_product, sq])
  have b : ((X ×ˢ X).image fun p => (p, p.swap)).card ≤ X.card ^ 2 :=
    card_image_le.trans_eq (by rw [card_product, sq])
  omega

/-- **Images of large Sidon sets.** Take a subset `X` of a Sidon set `C` in a finite abelian
group and map it injectively to an integer Sidon set, respecting equalities of three-term sums.
The mean square gap of the image is bounded below, with `r = |G| - 1 - k (k - 1)` counting the
missing differences. -/
theorem sidon_image {C X : Finset G} {a : G → ℤ} (hC : IsSidon C) (sub : X ⊆ C)
    (inj : Set.InjOn a X) (hA : IsSidon (X.image a)) (n2 : 2 ≤ X.card)
    (triple : ∀ u ∈ X, ∀ v ∈ X, ∀ b ∈ X, ∀ w ∈ X, ∀ z ∈ X, ∀ x ∈ X,
      u + v + b = w + z + x → a u + a v + a b = a w + a z + a x) :
    Real.logb 2 (1 / (32 * (1 / X.card
        + 4 * √(Fintype.card G - 1 - C.card * (C.card - 1) + (C.card - 1))
          * Fintype.card G / X.card ^ 3))) / (82 * (2 * (C.card / X.card)) ^ 2)
      ≤ meanSq (X.image a) := by
  classical
  set n := X.card with hn
  set k := C.card with hk
  set s : ℝ := Fintype.card G - 1 - k * (k - 1) + (k - 1) with hs
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have nk : n ≤ k := card_le_card sub
  have Xne : X.Nonempty := card_pos.1 (by omega)
  set ν : G → ℝ := fun g => if g ∈ C then 1 else 0 with hν
  have host : Host X a ν (k / n) 2 0 (√s / n) := by
    refine ⟨Xne, inj, ?_, fun g => ?_, ?_, ?_, by positivity, fun χ χ1 => ?_⟩
    · have e : ((quads X).filter fun q => lab a q = 0)
          = (quads X).filter fun q => a q.1.1 + a q.1.2 = a q.2.1 + a q.2.2 :=
        filter_congr fun q _ => sub_eq_zero
      rw [labelEnergy, e, ← hn]
      exact_mod_cast quadruples_le X a inj hA
    · simp only [hν]
      split_ifs <;> norm_num
    · rw [← hn, div_mul_cancel₀ _ n0.ne']
      simp [hν, hk]
    · rw [zero_mul, filter_eq_empty_iff.2, card_empty, Nat.cast_zero]
      intro x hx
      simp [hν, sub hx]
    · have e : ∑ g, (ν g : ℂ) * χ g = ∑ x ∈ C, χ x := by
        simp only [hν, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
          ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
      rw [e, ← hn, div_mul_cancel₀ _ n0.ne']
      exact Real.le_sqrt_of_sq_le
        (sidon_char_bound hC (card_pos.1 (by omega)) χ χ1)
  have K1 : (1 : ℝ) ≤ k / n := by
    rw [le_div_iff₀ n0, one_mul]
    exact_mod_cast nk
  have main := le_meanSq host 0 hA n2 K1
  have nobad : bad X a 0 = 0 := by
    rw [bad, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨⟨⟨u, v⟩, b⟩, ⟨w, z⟩, x⟩ h ⟨e, far⟩
    simp only [mem_product] at h
    obtain ⟨⟨⟨hu, hv⟩, hb⟩, ⟨hw, hz⟩, hx⟩ := h
    have := triple u hu v hv b hb w hw z hz x hx e
    dsimp only at far
    rw [this, sub_self, abs_zero] at far
    exact lt_irrefl _ far
  have energyC : (energy X : ℝ) ≤ 2 * n ^ 2 := by
    have sid : IsSidon (X.image id) := by
      rw [image_id]
      exact fun a ha b hb c hc d hd e => hC a (sub ha) b (sub hb) c (sub hc) d (sub hd) e
    have e : ((quads X).filter fun q => gap q = 0)
        = (quads X).filter fun q => id q.1.1 + id q.1.2 = id q.2.1 + id q.2.2 :=
      filter_congr fun q _ => sub_eq_zero
    rw [energy, e]
    exact_mod_cast quadruples_le X id Function.injective_id.injOn sid
  set U := errorTerm X a (k / n) 2 0 (√s / n) 0 with hU
  set V : ℝ := 1 / n + 4 * √s * Fintype.card G / n ^ 3 with hV
  have Ue : U = 1 / n + 2 * (√s / n) * lam X := by
    rw [hU, errorTerm, ← hn, beta, nobad]
    simp
  have UV : U ≤ V := by
    rw [Ue, hV, lam, ← hn]
    refine (add_le_add_iff_left _).2 ?_
    have : (Fintype.card G : ℝ) * energy X / n ^ 4 ≤ Fintype.card G * (2 * n ^ 2) / n ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left energyC (Nat.cast_nonneg _))
        (by positivity)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    field_simp
    ring
  have U0 : 0 < U := by
    have l0 : 0 ≤ lam X := by
      unfold lam
      positivity
    rw [Ue]
    have : 0 < 1 / (n : ℝ) := by positivity
    exact add_pos_of_pos_of_nonneg this (by positivity)
  have mono : Real.logb 2 (1 / (32 * V)) ≤ Real.logb 2 (1 / (32 * U)) := by
    have V0 : 0 < V := U0.trans_le UV
    exact Real.logb_le_logb_of_le one_lt_two (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [show (2 : ℝ) * (k / n) = k / n * 2 by ring]
  exact (div_le_div_of_nonneg_right (mono.trans (le_max_right _ _)) (by positivity)).trans main

end SidonTransfer
