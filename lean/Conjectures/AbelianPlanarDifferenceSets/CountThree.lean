import Conjectures.AbelianPlanarDifferenceSets.Fibers
import Conjectures.AbelianPlanarDifferenceSets.CountOriented

/-!
# The count of orders with noncyclic Sylow 3-subgroup

An exponent `θ` for the counting function is improved to `2 θ / (2 + θ)`, up to an arbitrarily
small loss, until only the contribution of the oriented triples matters. The result is
`O(X ^ (1/3) log X)`.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

/-- The number of elements of `A` up to `X`. -/
noncomputable def countUpTo (A : Set ℕ) (X : ℕ) : ℕ := #((range (X + 1)).filter (fun n => n ∈ A))

theorem countUpTo_le (A : Set ℕ) (X : ℕ) : countUpTo A X ≤ X + 1 :=
  (card_filter_le _ _).trans (card_range _).le

theorem card_le_fibers {α β : Type*} [DecidableEq β] (S : Finset α) (K : Finset β) (f : α → β)
    (hf : ∀ n ∈ S, f n ∈ K) {B : ℝ}
    (hB : ∀ k ∈ K, ((#(S.filter (fun n => f n = k)) : ℕ) : ℝ) ≤ B) : (#S : ℝ) ≤ #K * B := by
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum]
  refine (sum_le_sum hB).trans ?_
  rw [sum_const, nsmul_eq_mul]

theorem weighted_bound {θ C P Q W Y : ℝ} {x : ℕ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 1 ≤ C)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hW : 1 ≤ W) (hY : P * Q * W ≤ Y)
    (h1 : (x : ℝ) ≤ C * P ^ θ * (C * Q ^ θ)) (h2 : (x : ℝ) ≤ C * P ^ θ * W)
    (h3 : (x : ℝ) ≤ C * Q ^ θ * W) : (x : ℝ) ≤ C ^ 2 * Y ^ (2 * θ / (2 + θ)) := by
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Nat.cast_zero]; positivity
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hc : 0 ≤ Real.log C := Real.log_nonneg hC
  have l1 := Real.log_le_log hx0 h1
  have l2 := Real.log_le_log hx0 h2
  have l3 := Real.log_le_log hx0 h3
  have l4 := Real.log_le_log (by positivity) hY
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity)] at l1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity)] at l2 l3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    at l4
  rw [← Real.log_le_log_iff hx0 (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hY0, Real.log_pow]
  have hθ2 : 0 < 2 + θ := by linarith
  have e : ((2 : ℕ) : ℝ) * Real.log C + 2 * θ / (2 + θ) * Real.log Y =
      (2 * (2 + θ) * Real.log C + 2 * θ * Real.log Y) / (2 + θ) := by
    push_cast; field_simp
  rw [e, le_div_iff₀ hθ2]
  have m1 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 2 - θ by linarith)
  have m2 := mul_le_mul_of_nonneg_left l2 hθ.le
  have m3 := mul_le_mul_of_nonneg_left l3 hθ.le
  have m4 := mul_le_mul_of_nonneg_left l4 (show 0 ≤ 2 * θ by linarith)
  have m5 := mul_nonneg hθ.le hc
  nlinarith

/-- The contribution of one axis that is not cyclic at three. -/
theorem one_axis_count {θ C T : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (h : ∀ X : ℕ, 1 ≤ X → (countUpTo ordersNoncyclicThree X : ℝ) ≤ C * (X : ℝ) ^ θ) (hC : 1 ≤ C)
    {X : ℕ} (hX : 1 ≤ X) (hT1 : 1 ≤ T)
    (hT : ∀ R : ℕ, R ≠ 0 → R ≤ 100 * X ^ 4 → (#R.divisors : ℝ) ≤ T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ X ∧ ∃ g t b c ft fb fc, AxisData n g t b c ft fb fc ∧
      t ∈ ordersNoncyclicThree ∧ Orient n b ∧ Orient n c) :
    (#S : ℝ) ≤ 384 * C * T ^ 3 * (X : ℝ) ^ (2 * θ / (2 + θ)) := by
  have hex : ∀ n, ∃ k : ℕ × ℕ, n ∈ S → ∃ b c ft fb fc, AxisData n k.1 k.2 b c ft fb fc ∧
      k.2 ∈ ordersNoncyclicThree ∧ Orient n b ∧ Orient n c := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨-, g, t, b, c, ft, fb, fc, h⟩ := hS n hn
      exact ⟨(g, t), fun _ => ⟨b, c, ft, fb, fc, h⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hn⟩
  choose k hk using hex
  have hsq : 1 ≤ Nat.sqrt X := Nat.sqrt_pos.2 hX
  have h1 := card_le_fibers S (({1, 3} : Finset ℕ) ×ˢ
    ((range (Nat.sqrt X + 1)).filter (fun n => n ∈ ordersNoncyclicThree))) k (fun n hn => by
      obtain ⟨b, c, ft, fb, fc, h1, h2, -⟩ := hk n hn
      refine mem_product.2 ⟨by simpa using h1.hg, mem_filter.2 ⟨mem_range.2 ?_, h2⟩⟩
      exact Nat.lt_succ_of_le (Nat.le_sqrt'.2 (h1.an.trans (hS n hn).1))) (B := 192 * T ^ 3)
      (fun q hq => by
        have h3 := mem_range.1 (mem_filter.1 (mem_product.1 hq).2).1
        refine two_oriented_count (g := q.1) (t := q.2) (X := X)
          (Nat.le_sqrt'.1 (Nat.le_of_lt_succ h3)) hT1 hT _ fun n hn => ?_
        obtain ⟨hn, he⟩ := mem_filter.1 hn
        obtain ⟨b, c, ft, fb, fc, h1, -, h2⟩ := hk n hn
        rw [he] at h1
        exact ⟨b, c, ft, fb, fc, h1, h2⟩)
  rw [card_product] at h1
  have h2 := h _ hsq
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have h3 : ((Nat.sqrt X : ℕ) : ℝ) ^ θ ≤ (X : ℝ) ^ (2 * θ / (2 + θ)) := by
    have h4 : ((Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
    refine (Real.rpow_le_rpow (by positivity) h4 hθ.le).trans ?_
    rw [← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  unfold countUpTo at h2
  have h5 : #({1, 3} : Finset ℕ) = 2 := rfl
  rw [h5] at h1
  push_cast at h1
  calc (#S : ℝ) ≤ _ := h1
    _ ≤ 2 * (C * (X : ℝ) ^ (2 * θ / (2 + θ))) * (192 * T ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    _ = _ := by ring

theorem lt_two_mul_two_pow_log {p : ℕ} : p < 2 * 2 ^ Nat.log 2 p := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p
  rwa [pow_succ, mul_comm] at this

/-- The contribution of two axes that are not cyclic at three. -/
theorem two_axes_count {θ C T : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (h : ∀ X : ℕ, 1 ≤ X → (countUpTo ordersNoncyclicThree X : ℝ) ≤ C * (X : ℝ) ^ θ) (hC : 1 ≤ C)
    {X : ℕ} (hX : 1 ≤ X) (hT1 : 1 ≤ T)
    (hT : ∀ R : ℕ, R ≠ 0 → R ≤ 100 * X ^ 4 → (#R.divisors : ℝ) ≤ T)
    (hL : (Nat.log 2 (100 * X ^ 4) : ℝ) + 1 ≤ T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ X ∧ ∃ g p q w fp fq fw, AxisData n g p q w fp fq fw ∧
      p ∈ ordersNoncyclicThree ∧ q ∈ ordersNoncyclicThree) :
    (#S : ℝ) ≤ 480 * C ^ 2 * T ^ 6 * (X : ℝ) ^ (2 * θ / (2 + θ)) := by
  have hex : ∀ n, ∃ g p q w : ℕ, n ∈ S → ∃ fp fq fw, AxisData n g p q w fp fq fw ∧
      p ∈ ordersNoncyclicThree ∧ q ∈ ordersNoncyclicThree := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨-, g, p, q, w, h⟩ := hS n hn
      exact ⟨g, p, q, w, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hn⟩
  choose g p q w hg using hex
  set L := Nat.log 2 X + 1 with hLdef
  have hX4 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  have hLT : (L : ℝ) ≤ T := by
    refine le_trans ?_ hL
    have : Nat.log 2 X ≤ Nat.log 2 (100 * X ^ 4) := Nat.log_mono_right (by omega)
    rw [hLdef]; push_cast
    have : (Nat.log 2 X : ℝ) ≤ Nat.log 2 (100 * X ^ 4) := by exact_mod_cast this
    linarith
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hle : ∀ n ∈ S, ∀ y : ℕ, y ^ 2 ≤ n → Nat.log 2 y ∈ range L := by
    intro n hn y hy
    have h1 : y ≤ X := (Nat.le_self_pow (by norm_num) y).trans (hy.trans (hS n hn).1)
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right h1))
  have h1 := card_le_fibers S ((range L ×ˢ range L ×ˢ range L) ×ˢ ({1, 3} : Finset ℕ))
    (fun n => ((Nat.log 2 (p n), Nat.log 2 (q n), Nat.log 2 (w n)), g n)) (fun n hn => by
      obtain ⟨fp, fq, fw, h1, -, -⟩ := hg n hn
      refine mem_product.2 ⟨mem_product.2 ⟨hle n hn _ h1.an, mem_product.2
        ⟨hle n hn _ h1.bn, hle n hn _ h1.cn⟩⟩, by simpa using h1.hg⟩)
      (B := 5 * T ^ 3 * (C ^ 2 * (48 * X : ℝ) ^ (2 * θ / (2 + θ)))) (by
        rintro ⟨⟨i, j, k⟩, g0⟩ -
        set S' := S.filter (fun n => ((Nat.log 2 (p n), Nat.log 2 (q n), Nat.log 2 (w n)), g n) =
          ((i, j, k), g0))
        have hS' : ∀ n ∈ S', n ≤ X ∧ p n < 2 * 2 ^ i ∧ q n < 2 * 2 ^ j ∧ w n < 2 * 2 ^ k ∧
            2 ^ i ≤ p n ∧ 2 ^ j ≤ q n ∧ 2 ^ k ≤ w n ∧
            ∃ fp fq fw, AxisData n g0 (p n) (q n) (w n) fp fq fw ∧
              p n ∈ ordersNoncyclicThree ∧ q n ∈ ordersNoncyclicThree := by
          intro n hn
          obtain ⟨hn, he⟩ := mem_filter.1 hn
          simp only [Prod.mk.injEq] at he
          obtain ⟨⟨h1, h2, h3⟩, h4⟩ := he
          obtain ⟨fp, fq, fw, h5, h6⟩ := hg n hn
          rw [h4] at h5
          have a2 := h5.a2
          have b2 := h5.b2
          have c2 := h5.c2
          refine ⟨(hS n hn).1, ?_, ?_, ?_, ?_, ?_, ?_, fp, fq, fw, h5, h6⟩
          · rw [← h1]; exact lt_two_mul_two_pow_log
          · rw [← h2]; exact lt_two_mul_two_pow_log
          · rw [← h3]; exact lt_two_mul_two_pow_log
          · rw [← h1]; exact Nat.pow_log_le_self 2 (by omega)
          · rw [← h2]; exact Nat.pow_log_le_self 2 (by omega)
          · rw [← h3]; exact Nat.pow_log_le_self 2 (by omega)
        rcases S'.eq_empty_or_nonempty with he | ⟨n0, hn0⟩
        · rw [he, card_empty, Nat.cast_zero]; positivity
        have hprod : ((2 * 2 ^ i : ℕ) : ℝ) * ((2 * 2 ^ j : ℕ) : ℝ) * ((2 * 2 ^ k : ℕ) : ℝ) ≤
            48 * X := by
          obtain ⟨h1, -, -, -, h2, h3, h4, fp, fq, fw, h5, -⟩ := hS' n0 hn0
          have h6 := h5.prod_le
          have h7 : 2 ^ i * 2 ^ j * 2 ^ k ≤ p n0 * q n0 * w n0 :=
            Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4
          have h8 : (2 * 2 ^ i) * (2 * 2 ^ j) * (2 * 2 ^ k) ≤ 48 * X := by
            have : (2 * 2 ^ i) * (2 * 2 ^ j) * (2 * 2 ^ k) = 8 * (2 ^ i * 2 ^ j * 2 ^ k) := by ring
            omega
          exact_mod_cast h8
        have hpow : ∀ i : ℕ, 1 ≤ 2 * 2 ^ i := fun i => by have := Nat.one_le_two_pow (n := i); omega
        have hpow' : ∀ i : ℕ, (1 : ℝ) ≤ ((2 * 2 ^ i : ℕ) : ℝ) := fun i => by exact_mod_cast hpow i
        have hA : ∀ i : ℕ, ((#((range (2 * 2 ^ i + 1)).filter
            (fun n => n ∈ ordersNoncyclicThree)) : ℕ) : ℝ) ≤ C * ((2 * 2 ^ i : ℕ) : ℝ) ^ θ :=
          fun i => h _ (hpow i)
        have hT3 : 0 < 5 * T ^ 3 := by positivity
        have m1 : (#(S'.image (fun n => (p n, q n))) : ℝ) ≤
            C * ((2 * 2 ^ i : ℕ) : ℝ) ^ θ * (C * ((2 * 2 ^ j : ℕ) : ℝ) ^ θ) := by
          have h2 : S'.image (fun n => (p n, q n)) ⊆
              ((range (2 * 2 ^ i + 1)).filter (fun n => n ∈ ordersNoncyclicThree)) ×ˢ
              ((range (2 * 2 ^ j + 1)).filter (fun n => n ∈ ordersNoncyclicThree)) := by
            intro x hx
            obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
            obtain ⟨-, a1, a2, -, -, -, -, fp, fq, fw, -, a3, a4⟩ := hS' n hn
            exact mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), a3⟩,
              mem_filter.2 ⟨mem_range.2 (by omega), a4⟩⟩
          have h3 := card_le_card h2
          rw [card_product] at h3
          have h4 : (#(S'.image (fun n => (p n, q n))) : ℝ) ≤ _ := Nat.cast_le.2 h3
          rw [Nat.cast_mul] at h4
          exact h4.trans (mul_le_mul (hA i) (hA j) (by positivity) (by positivity))
        have m2 : ∀ (f : ℕ → ℕ) (i : ℕ), (∀ n ∈ S', f n < 2 * 2 ^ i ∧
            f n ∈ ordersNoncyclicThree) → (#(S'.image (fun n => (f n, w n))) : ℝ) ≤
            C * ((2 * 2 ^ i : ℕ) : ℝ) ^ θ * ((2 * 2 ^ k : ℕ) : ℝ) := by
          intro f i hf
          have h2 : S'.image (fun n => (f n, w n)) ⊆
              ((range (2 * 2 ^ i + 1)).filter (fun n => n ∈ ordersNoncyclicThree)) ×ˢ
              (range (2 * 2 ^ k)) := by
            intro x hx
            obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
            obtain ⟨-, -, -, a1, -⟩ := hS' n hn
            exact mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 (by have := (hf n hn).1; omega),
              (hf n hn).2⟩, mem_range.2 a1⟩
          have h3 := card_le_card h2
          rw [card_product, card_range] at h3
          have h4 : (#(S'.image (fun n => (f n, w n))) : ℝ) ≤ _ := Nat.cast_le.2 h3
          rw [Nat.cast_mul] at h4
          exact h4.trans (mul_le_mul_of_nonneg_right (hA i) (by positivity))
        have fib : ∀ f : ℕ → ℕ × ℕ, (∀ n ∈ S', ∃ w fp fq fw,
            AxisData n g0 (f n).1 (f n).2 w fp fq fw) →
            (#S' : ℝ) ≤ #(S'.image f) * (5 * T ^ 3) := by
          intro f hf
          refine card_le_fibers S' _ f (fun n hn => mem_image_of_mem _ hn) fun y _ => ?_
          refine two_fixed_count (g := g0) (p := y.1) (q := y.2) hX hT hL _ fun n hn => ?_
          obtain ⟨hn, he⟩ := mem_filter.1 hn
          rw [← he]
          exact ⟨(hS' n hn).1, hf n hn⟩
        have f1 := fib (fun n => (p n, q n)) fun n hn => by
          obtain ⟨-, -, -, -, -, -, -, fp, fq, fw, h5, -⟩ := hS' n hn
          exact ⟨_, _, _, _, h5⟩
        have f2 := fib (fun n => (p n, w n)) fun n hn => by
          obtain ⟨-, -, -, -, -, -, -, fp, fq, fw, h5, -⟩ := hS' n hn
          exact ⟨_, _, _, _, h5.swap.rot⟩
        have f3 := fib (fun n => (q n, w n)) fun n hn => by
          obtain ⟨-, -, -, -, -, -, -, fp, fq, fw, h5, -⟩ := hS' n hn
          exact ⟨_, _, _, _, h5.rot⟩
        have g2 := m2 p i fun n hn => by
          obtain ⟨-, a1, -, -, -, -, -, -, -, -, -, a2, -⟩ := hS' n hn
          exact ⟨a1, a2⟩
        have g3 := m2 q j fun n hn => by
          obtain ⟨-, -, a1, -, -, -, -, -, -, -, -, -, a2⟩ := hS' n hn
          exact ⟨a1, a2⟩
        set x := min #(S'.image (fun n => (p n, q n)))
          (min #(S'.image (fun n => (p n, w n))) #(S'.image (fun n => (q n, w n)))) with hx
        have x1 : (x : ℝ) ≤ #(S'.image (fun n => (p n, q n))) := Nat.cast_le.2 (min_le_left _ _)
        have x2 : (x : ℝ) ≤ #(S'.image (fun n => (p n, w n))) :=
          Nat.cast_le.2 ((min_le_right _ _).trans (min_le_left _ _))
        have x3 : (x : ℝ) ≤ #(S'.image (fun n => (q n, w n))) :=
          Nat.cast_le.2 ((min_le_right _ _).trans (min_le_right _ _))
        have hxb := weighted_bound hθ hθ1 hC (hpow' i) (hpow' j) (hpow' k) hprod
          (x1.trans m1) (x2.trans g2) (x3.trans g3)
        have hfin : (#S' : ℝ) ≤ x * (5 * T ^ 3) := by
          have : x = #(S'.image (fun n => (p n, q n))) ∨ x = #(S'.image (fun n => (p n, w n))) ∨
              x = #(S'.image (fun n => (q n, w n))) := by omega
          rcases this with h | h | h <;> rw [h] <;> assumption
        calc (#S' : ℝ) ≤ x * (5 * T ^ 3) := hfin
          _ ≤ (C ^ 2 * (48 * X : ℝ) ^ (2 * θ / (2 + θ))) * (5 * T ^ 3) :=
              mul_le_mul_of_nonneg_right hxb hT3.le
          _ = _ := by ring)
  rw [card_product, card_product, card_product, card_range] at h1
  have h5 : #({1, 3} : Finset ℕ) = 2 := rfl
  rw [h5] at h1
  push_cast at h1
  have h6 : (48 * X : ℝ) ^ (2 * θ / (2 + θ)) ≤ 48 * (X : ℝ) ^ (2 * θ / (2 + θ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (48 : ℝ) ^ (2 * θ / (2 + θ)) ≤ (48 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [div_le_one (by linarith)]; linarith
      _ = 48 := Real.rpow_one _
  calc (#S : ℝ) ≤ _ := h1
    _ ≤ T * (T * T) * 2 * (5 * T ^ 3 * (C ^ 2 * (48 * (X : ℝ) ^ (2 * θ / (2 + θ))))) := by gcongr
    _ = _ := by ring

/-- One improvement of the exponent. -/
theorem count_step {θ C η : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 1 ≤ C)
    (h : ∀ X : ℕ, 1 ≤ X → (countUpTo ordersNoncyclicThree X : ℝ) ≤ C * (X : ℝ) ^ θ)
    (hη : 2 * θ / (2 + θ) < η) : ∃ D : ℝ, 1 ≤ D ∧ ∀ X : ℕ, 1 ≤ X →
      (countUpTo ordersNoncyclicThree X : ℝ) ≤
        56 * (3 * X : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log (3 * X)) + D * (X : ℝ) ^ η := by
  set ε := (η - 2 * θ / (2 + θ)) / 6 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨B, hB, hT⟩ := sub_bound hε0
  refine ⟨384 * C * B ^ 3 + 480 * C ^ 2 * B ^ 6, ?_, fun X hX => ?_⟩
  · have h1 : 1 ≤ C * B ^ 3 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hB)
    have h2 : 0 ≤ 480 * C ^ 2 * B ^ 6 := by positivity
    linarith
  obtain ⟨hT1, hT2⟩ := hT X hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set T := B * (X : ℝ) ^ ε with hTdef
  have hT0 : 1 ≤ T := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hX1 hε0.le)
  set N := (range (X + 1)).filter (fun n => n ∈ ordersNoncyclicThree) with hN
  have hNX : ∀ n ∈ N, n ≤ X := fun n hn =>
    Nat.le_of_lt_succ (mem_range.1 (mem_filter.1 hn).1)
  let PA : ℕ → Prop := fun n => ∃ g a b c fa fb fc, AxisData n g a b c fa fb fc ∧
    Oriented n g a b c
  let PB : ℕ → Prop := fun n => ∃ g t b c ft fb fc, AxisData n g t b c ft fb fc ∧
    t ∈ ordersNoncyclicThree ∧ Orient n b ∧ Orient n c
  let PC : ℕ → Prop := fun n => ∃ g p q w fp fq fw, AxisData n g p q w fp fq fw ∧
    p ∈ ordersNoncyclicThree ∧ q ∈ ordersNoncyclicThree
  have hsub : N ⊆ N.filter PA ∪ (N.filter PB ∪ N.filter PC) := by
    intro n hn
    rcases three_cases (mem_filter.1 hn).2 with h1 | h1 | h1
    · exact mem_union_left _ (mem_filter.2 ⟨hn, h1⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hn, h1⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hn, h1⟩))
  have hcard : (#N : ℝ) ≤ #(N.filter PA) + (#(N.filter PB) + #(N.filter PC)) := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (N.filter PB) (N.filter PC)
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  have cA := oriented_count hX (N.filter PA) fun n hn => by
    obtain ⟨hn, g, a, b, c, fa, fb, fc, h1, h2⟩ := mem_filter.1 hn
    exact ⟨hNX n hn, g, a, b, c, h1.hg, h1.a2, h1.b2, h1.c2, h2⟩
  have cB := one_axis_count hθ hθ1 h hC hX hT0 hT1 (N.filter PB) fun n hn =>
    ⟨hNX n (mem_filter.1 hn).1, (mem_filter.1 hn).2⟩
  have cC := two_axes_count hθ hθ1 h hC hX hT0 hT1 hT2 (N.filter PC) fun n hn =>
    ⟨hNX n (mem_filter.1 hn).1, (mem_filter.1 hn).2⟩
  have hp : ∀ k : ℕ, k ≤ 6 → T ^ k * (X : ℝ) ^ (2 * θ / (2 + θ)) ≤ B ^ k * (X : ℝ) ^ η := by
    intro k hk
    have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    rw [hTdef, mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    have : ε * k ≤ ε * 6 := mul_le_mul_of_nonneg_left hk' hε0.le
    have : ε * 6 = η - 2 * θ / (2 + θ) := by rw [hε]; ring
    linarith
  have p3 := mul_le_mul_of_nonneg_left (hp 3 (by norm_num)) (show 0 ≤ 384 * C by linarith)
  have p6 := mul_le_mul_of_nonneg_left (hp 6 le_rfl) (show 0 ≤ 480 * C ^ 2 by positivity)
  have hcount : countUpTo ordersNoncyclicThree X = #N := rfl
  rw [hcount]
  linarith

/-- A power bound for the counting function. -/
def PowerBound (θ : ℝ) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
  (countUpTo ordersNoncyclicThree X : ℝ) ≤ C * (X : ℝ) ^ θ

theorem PowerBound.step {θ η : ℝ} (h : PowerBound θ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hη : 2 * θ / (2 + θ) < η) (hη3 : 1 / 3 < η) : PowerBound η := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h⟩ := count_step hθ hθ1 hC h hη
  set δ := η - 1 / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨56 * (1 + 1 / δ) * (3 : ℝ) ^ η + D, ?_, fun X hX => (h X hX).trans ?_⟩
  · have : 0 ≤ 56 * (1 + 1 / δ) * (3 : ℝ) ^ η := by positivity
    linarith
  rw [add_mul]
  apply add_le_add_left
  have h3X : (1 : ℝ) ≤ 3 * X := by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have h1 : 1 + Real.log (3 * X) ≤ (1 + 1 / δ) * (3 * X : ℝ) ^ δ := by
    have h2 := Real.log_le_rpow_div (show (0 : ℝ) ≤ 3 * X by linarith) hδ0
    have h3 := Real.one_le_rpow h3X hδ0.le
    have h4 : (1 + 1 / δ) * (3 * X : ℝ) ^ δ = (3 * X : ℝ) ^ δ + (3 * X : ℝ) ^ δ / δ := by ring
    linarith
  calc 56 * (3 * X : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log (3 * X)) ≤
        56 * (3 * X : ℝ) ^ (1 / 3 : ℝ) * ((1 + 1 / δ) * (3 * X : ℝ) ^ δ) := by gcongr
    _ = 56 * (1 + 1 / δ) * ((3 * X : ℝ) ^ (1 / 3 : ℝ) * (3 * X : ℝ) ^ δ) := by ring
    _ = 56 * (1 + 1 / δ) * (3 : ℝ) ^ η * (X : ℝ) ^ η := by
        rw [← Real.rpow_add (by linarith), show 1 / 3 + δ = η by rw [hδ]; ring,
          Real.mul_rpow (by norm_num) (by positivity)]
        ring

theorem powerBound_one : PowerBound 1 := by
  refine ⟨2, by norm_num, fun X hX => ?_⟩
  rw [Real.rpow_one]
  have h1 : (countUpTo ordersNoncyclicThree X : ℝ) ≤ X + 1 := by
    exact_mod_cast countUpTo_le _ X
  have : (1 : ℝ) ≤ X := by exact_mod_cast hX
  linarith

theorem powerBound_near : PowerBound (7 / 20) :=
  (((powerBound_one.step (η := 7 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).step
    (η := 13 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).step
    (η := 21 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).step
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem powerBound_of_gt {η : ℝ} (hη : 1 / 3 < η) : PowerBound η :=
  powerBound_near.step (by norm_num) (by norm_num) (lt_of_le_of_lt (by norm_num) hη) hη

/-- At most `C X ^ (1/3) log X` orders up to `X` have a noncyclic Sylow 3-subgroup. -/
theorem countUpTo_three_le : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    (countUpTo ordersNoncyclicThree X : ℝ) ≤ C * ((X : ℝ) ^ (1 / 3 : ℝ) * Real.log X) := by
  obtain ⟨C, hC, h⟩ := powerBound_near
  obtain ⟨D, hD, h⟩ := count_step (η := 1 / 3) (by norm_num) (by norm_num) hC h (by norm_num)
  refine ⟨56 * 3 * 5 + 2 * D, by positivity, fun X hX => (h X (by omega)).trans ?_⟩
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hl2 : (1 / 2 : ℝ) ≤ Real.log X := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this
    have := Real.log_le_log (by norm_num) hX2
    linarith
  have hl3 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hl2' := Real.log_le_log (by norm_num) hX2
  have h1 : 1 + Real.log (3 * X) ≤ 5 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity)]; linarith
  have h2 : (3 * X : ℝ) ^ (1 / 3 : ℝ) ≤ 3 * (X : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (3 : ℝ) ^ (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 3 := Real.rpow_one _
  have h3 : 0 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h4 : 56 * (3 * X : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log (3 * X)) ≤
      56 * (3 * (X : ℝ) ^ (1 / 3 : ℝ)) * (5 * Real.log X) := by
    have : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by linarith)
    gcongr
  have h5 : D * (X : ℝ) ^ (1 / 3 : ℝ) * 1 ≤ D * (X : ℝ) ^ (1 / 3 : ℝ) * (2 * Real.log X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end AbelianPlanarDifferenceSets
