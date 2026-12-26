import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The elementary Kloosterman bound with exponent `3/4` (joins.md, "The equidistribution estimate")

For a prime `b` and `e_b = ZMod.stdAddChar`, the Kloosterman sum is
`kl b u v = ∑_{x ≠ 0} e_b(u x + v / x)`.

* `parseval_pairs`: for any finite family of pairs of frequencies `(σ p, τ p)`,
  `∑_{u,v} |∑_p e_b(u σ_p + v τ_p)|² = b² · #{(p, p') : σ_p = σ_{p'}, τ_p = τ_{p'}}`.
* `card_quadruples_le`: the number of quadruples of nonzero elements with equal pair sums and
  equal pair sums of inverses is at most `3 (b-1)²`.
* `kloosterman_fourth_moment`: `∑_{u,v} |kl b u v|⁴ ≤ 3 b² (b-1)²`.
* `kl_eq_kl_one_mul`: `kl b u v = kl b 1 (u v)` for `u ≠ 0`.
* `kloosterman_bound`: `|kl b u v|⁴ ≤ 3 b³` for `u ≠ 0`, which contains the bound `O(b^{3/4})`
  for `u v ≠ 0` of joins.md.
* `kl_zero_right`, `kl_zero_left`: with just one nonzero frequency the sum is `-1`.

This follows joins.md. The equidistribution of inverses in intervals is deduced from this bound
in `Equidistribution` (`card_inv_interval_le`).
-/

open Finset ComplexConjugate

namespace CillerueloQuasiSidon

variable {b : ℕ} [hb : Fact b.Prime]

/-- The standard additive character of `ZMod b`. -/
noncomputable abbrev eb : AddChar (ZMod b) ℂ := ZMod.stdAddChar

/-- The Kloosterman sum `∑_{x ≠ 0} e_b(u x + v x⁻¹)`. -/
noncomputable def kl (b : ℕ) [Fact b.Prime] (u v : ZMod b) : ℂ :=
  ∑ x ∈ (univ : Finset (ZMod b)).erase 0, eb (u * x + v * x⁻¹)

lemma eb_conj (t : ZMod b) : conj (eb t) = eb (-t) := by
  have hR : 0 < ringChar (ZMod b) := by rw [ZMod.ringChar_zmod_n]; exact hb.out.pos
  rw [AddChar.starComp_apply hR, AddChar.inv_apply]

lemma sum_eb_mul (c : ZMod b) : ∑ u : ZMod b, eb (u * c) = if c = 0 then (b : ℂ) else 0 := by
  rw [AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar b), ZMod.card]
  split_ifs <;> simp

/-- **Parseval for two frequencies.** -/
theorem parseval_pairs {ι : Type*} [DecidableEq ι] (P : Finset ι) (σ τ : ι → ZMod b) :
    ∑ u : ZMod b, ∑ v : ZMod b, ‖∑ p ∈ P, eb (u * σ p + v * τ p)‖ ^ 2 =
      (b : ℝ) ^ 2 * ((P ×ˢ P).filter fun q => σ q.1 = σ q.2 ∧ τ q.1 = τ q.2).card := by
  apply Complex.ofReal_injective
  push_cast
  have key : ∀ u v : ZMod b, ((‖∑ p ∈ P, eb (u * σ p + v * τ p)‖ : ℂ)) ^ 2 =
      ∑ q ∈ P ×ˢ P, eb (u * (σ q.1 - σ q.2)) * eb (v * (τ q.1 - τ q.2)) := by
    intro u v
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [eb_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [key]
  calc ∑ u : ZMod b, ∑ v : ZMod b, ∑ q ∈ P ×ˢ P,
        eb (u * (σ q.1 - σ q.2)) * eb (v * (τ q.1 - τ q.2))
      = ∑ u : ZMod b, ∑ q ∈ P ×ˢ P, ∑ v : ZMod b,
        eb (u * (σ q.1 - σ q.2)) * eb (v * (τ q.1 - τ q.2)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ q ∈ P ×ˢ P, ∑ u : ZMod b, ∑ v : ZMod b,
        eb (u * (σ q.1 - σ q.2)) * eb (v * (τ q.1 - τ q.2)) := Finset.sum_comm
    _ = ∑ q ∈ P ×ˢ P, (∑ u : ZMod b, eb (u * (σ q.1 - σ q.2))) *
        (∑ v : ZMod b, eb (v * (τ q.1 - τ q.2))) :=
        Finset.sum_congr rfl fun q _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = _ := by
      simp_rw [sum_eb_mul, sub_eq_zero]
      rw [Finset.card_filter]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp_all [sq]

lemma inv_sum_eq {x₁ x₂ y₁ y₂ : ZMod b} (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (k₁ : y₁ ≠ 0) (k₂ : y₂ ≠ 0)
    (hs : x₁ + x₂ ≠ 0) (e₁ : y₁ + y₂ = x₁ + x₂) (e₂ : y₁⁻¹ + y₂⁻¹ = x₁⁻¹ + x₂⁻¹) :
    (y₁ = x₁ ∧ y₂ = x₂) ∨ (y₁ = x₂ ∧ y₂ = x₁) := by
  have e3 : (y₁ + y₂) * (x₁ * x₂) = (x₁ + x₂) * (y₁ * y₂) := by
    field_simp at e₂; linear_combination e₂
  have e4 : y₁ * y₂ = x₁ * x₂ := by
    have : (x₁ + x₂) * (x₁ * x₂ - y₁ * y₂) = 0 := by rw [e₁] at e3; linear_combination e3
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hs)).symm
  have e5 : (y₁ - x₁) * (y₁ - x₂) = 0 := by linear_combination y₁ * e₁ - e4
  rcases mul_eq_zero.1 e5 with h | h
  · left; constructor
    · linear_combination h
    · linear_combination e₁ - h
  · right; constructor
    · linear_combination h
    · linear_combination e₁ - h

/-- The pairs of nonzero elements. -/
abbrev pairsNZ (b : ℕ) [Fact b.Prime] : Finset (ZMod b × ZMod b) :=
  ((univ : Finset (ZMod b)).erase 0) ×ˢ ((univ : Finset (ZMod b)).erase 0)

/-- **Counting quadruples.** -/
theorem card_quadruples_le :
    ((pairsNZ b ×ˢ pairsNZ b).filter fun q : (ZMod b × ZMod b) × (ZMod b × ZMod b) =>
      q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ q.1.1⁻¹ + q.1.2⁻¹ = q.2.1⁻¹ + q.2.2⁻¹).card ≤
      3 * (b - 1) ^ 2 := by
  have hcard : ((univ : Finset (ZMod b)).erase 0).card = b - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rw [Finset.card_filter, Finset.sum_product]
  simp_rw [← Finset.card_filter]
  -- the fibre over each pair
  have fib : ∀ p ∈ pairsNZ b, ((pairsNZ b).filter fun p' : ZMod b × ZMod b =>
      p.1 + p.2 = p'.1 + p'.2 ∧ p.1⁻¹ + p.2⁻¹ = p'.1⁻¹ + p'.2⁻¹).card ≤
      2 + if p.1 + p.2 = 0 then b - 1 else 0 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    have hx₁ := (mem_erase.1 hp1).1
    have hx₂ := (mem_erase.1 hp2).1
    split_ifs with hs
    · refine le_trans ?_ (Nat.le_add_left _ _)
      rw [← hcard]
      refine card_le_card_of_injOn Prod.fst (fun p' hp' => ?_) (fun p' hp' p'' hp'' h => ?_)
      · exact (mem_product.1 (mem_filter.1 hp').1).1
      · have a1 := (mem_filter.1 hp').2.1
        have a2 := (mem_filter.1 hp'').2.1
        have : p'.2 = p''.2 := by
          rw [hs] at a1 a2
          linear_combination a2 - a1 - h
        exact Prod.ext h this
    · refine le_trans (card_le_card (t := {(p.1, p.2), (p.2, p.1)}) ?_) (by
        simp only [add_zero]; exact card_insert_le _ _ |>.trans (by simp))
      intro p' hp'
      obtain ⟨hm, e₁, e₂⟩ := mem_filter.1 hp'
      obtain ⟨hq1, hq2⟩ := mem_product.1 hm
      rcases inv_sum_eq hx₁ hx₂ (mem_erase.1 hq1).1 (mem_erase.1 hq2).1 hs e₁.symm e₂.symm with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, h1, h2]
      · simp [Prod.ext_iff, h1, h2]
  have hzero : ((pairsNZ b).filter fun p : ZMod b × ZMod b => p.1 + p.2 = 0).card ≤ b - 1 := by
    rw [← hcard]
    refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1)
      (fun p hp p' hp' h => ?_)
    have a1 := (mem_filter.1 hp).2
    have a2 := (mem_filter.1 hp').2
    exact Prod.ext h (by linear_combination a1 - a2 - h)
  calc ∑ p ∈ pairsNZ b, _ ≤ ∑ p ∈ pairsNZ b, (2 + if p.1 + p.2 = 0 then b - 1 else 0) :=
        sum_le_sum fun p hp => fib p hp
    _ = 2 * (b - 1) ^ 2 + (b - 1) *
          ((pairsNZ b).filter fun p : ZMod b × ZMod b => p.1 + p.2 = 0).card := by
        rw [sum_add_distrib, sum_const, card_product, hcard, smul_eq_mul, ← sum_filter,
          sum_const, smul_eq_mul]; ring
    _ ≤ 2 * (b - 1) ^ 2 + (b - 1) * (b - 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hzero) _
    _ = 3 * (b - 1) ^ 2 := by ring

lemma kl_sq (u v : ZMod b) :
    kl b u v ^ 2 = ∑ p ∈ pairsNZ b, eb (u * (p.1 + p.2) + v * (p.1⁻¹ + p.2⁻¹)) := by
  rw [kl, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← AddChar.map_add_eq_mul]; congr 1; ring

/-- **The fourth moment** (joins.md). -/
theorem kloosterman_fourth_moment :
    ∑ u : ZMod b, ∑ v : ZMod b, ‖kl b u v‖ ^ 4 ≤ 3 * (b : ℝ) ^ 2 * ((b : ℝ) - 1) ^ 2 := by
  have h := parseval_pairs (b := b) (pairsNZ b) (fun p => p.1 + p.2) (fun p => p.1⁻¹ + p.2⁻¹)
  have e : ∀ u v : ZMod b, ‖kl b u v‖ ^ 4 =
      ‖∑ p ∈ pairsNZ b, eb (u * (p.1 + p.2) + v * (p.1⁻¹ + p.2⁻¹))‖ ^ 2 := by
    intro u v; rw [← kl_sq, norm_pow]; ring
  simp_rw [e, h]
  have hc := card_quadruples_le (b := b)
  have hb1 : 1 ≤ b := hb.out.one_lt.le
  have hc' : (((pairsNZ b ×ˢ pairsNZ b).filter fun q : (ZMod b × ZMod b) × (ZMod b × ZMod b) =>
      q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ q.1.1⁻¹ + q.1.2⁻¹ = q.2.1⁻¹ + q.2.2⁻¹).card : ℝ) ≤
      3 * ((b : ℝ) - 1) ^ 2 := by
    have : ((3 * (b - 1) ^ 2 : ℕ) : ℝ) = 3 * ((b : ℝ) - 1) ^ 2 := by
      push_cast [Nat.cast_sub hb1]; ring
    rw [← this]; exact_mod_cast hc
  have hb2 : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Scaling.** For `u ≠ 0`, `kl b u v = kl b 1 (u v)`. -/
theorem kl_eq_kl_one_mul {u : ZMod b} (hu : u ≠ 0) (v : ZMod b) : kl b u v = kl b 1 (u * v) := by
  unfold kl
  refine Finset.sum_nbij' (fun x => u * x) (fun y => u⁻¹ * y) (fun x hx => ?_) (fun y hy => ?_)
    (fun x _ => ?_) (fun y _ => ?_) (fun x hx => ?_)
  · rw [mem_erase] at hx ⊢; exact ⟨mul_ne_zero hu hx.1, mem_univ _⟩
  · rw [mem_erase] at hy ⊢; exact ⟨mul_ne_zero (inv_ne_zero hu) hy.1, mem_univ _⟩
  · rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  · rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  · have hx0 := (mem_erase.1 hx).1
    congr 1
    field_simp

/-- **The Kloosterman bound with exponent `3/4`** (joins.md): `|kl b u v|⁴ ≤ 3 b³` for
`u ≠ 0` (joins.md uses it for `u v ≠ 0`). -/
theorem kloosterman_bound {u : ZMod b} (hu : u ≠ 0) (v : ZMod b) :
    ‖kl b u v‖ ^ 4 ≤ 3 * (b : ℝ) ^ 3 := by
  set c := u * v
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb.out.one_lt
  have hlow : ((b : ℝ) - 1) * ‖kl b 1 c‖ ^ 4 ≤
      ∑ u : ZMod b, ∑ v : ZMod b, ‖kl b u v‖ ^ 4 := by
    calc ((b : ℝ) - 1) * ‖kl b 1 c‖ ^ 4
        = ∑ w ∈ (univ : Finset (ZMod b)).erase 0, ‖kl b w (w⁻¹ * c)‖ ^ 4 := by
          rw [sum_congr rfl fun w hw => by
            rw [kl_eq_kl_one_mul (mem_erase.1 hw).1, ← mul_assoc,
              mul_inv_cancel₀ (mem_erase.1 hw).1, one_mul]]
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
            Nat.cast_sub hb.out.one_lt.le]; simp
      _ ≤ ∑ w : ZMod b, ‖kl b w (w⁻¹ * c)‖ ^ 4 :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
      _ ≤ ∑ w : ZMod b, ∑ v : ZMod b, ‖kl b w v‖ ^ 4 :=
          sum_le_sum fun w _ => single_le_sum (f := fun v => ‖kl b w v‖ ^ 4)
            (fun _ _ => by positivity) (mem_univ _)
  have hm := kloosterman_fourth_moment (b := b)
  have e : kl b u v = kl b 1 c := kl_eq_kl_one_mul hu v
  rw [e]
  have h1 : ((b : ℝ) - 1) * ‖kl b 1 c‖ ^ 4 ≤ ((b : ℝ) - 1) * (3 * (b : ℝ) ^ 2 * ((b : ℝ) - 1)) := by
    nlinarith
  have h2 : ‖kl b 1 c‖ ^ 4 ≤ 3 * (b : ℝ) ^ 2 * ((b : ℝ) - 1) :=
    le_of_mul_le_mul_left h1 (by linarith)
  nlinarith

/-- With only the first frequency nonzero the sum is `-1`. -/
theorem kl_zero_right {u : ZMod b} (hu : u ≠ 0) : kl b u 0 = -1 := by
  unfold kl
  have h := sum_eb_mul (b := b) u
  simp only [hu, ↓reduceIte] at h
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod b))] at h
  simp only [zero_mul, AddChar.map_zero_eq_one] at h
  simp only [zero_mul, add_zero, mul_comm u]
  linear_combination h

/-- With only the second frequency nonzero the sum is `-1`. -/
theorem kl_zero_left {v : ZMod b} (hv : v ≠ 0) : kl b 0 v = -1 := by
  have e : kl b 0 v = kl b v 0 := by
    unfold kl
    refine Finset.sum_nbij' (fun x => x⁻¹) (fun y => y⁻¹) (fun x hx => ?_) (fun y hy => ?_)
      (fun x _ => inv_inv x) (fun y _ => inv_inv y) (fun x _ => ?_)
    · rw [mem_erase] at hx ⊢; exact ⟨inv_ne_zero hx.1, mem_univ _⟩
    · rw [mem_erase] at hy ⊢; exact ⟨inv_ne_zero hy.1, mem_univ _⟩
    · simp
  rw [e, kl_zero_right hv]

end CillerueloQuasiSidon
