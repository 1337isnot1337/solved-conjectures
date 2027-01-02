import Conjectures.AbelianPlanarDifferenceSets.LargeFibers

/-!
# The count of orders with a noncyclic numerical multiplier group

At most `O(X ^ (3/5 + ε))` orders up to `X` have a noncyclic numerical multiplier group.
-/

namespace AbelianPlanarDifferenceSets

open Finset Eis
open scoped Classical

/-- Orders `n` in `[X, 2 X)` for which `v n` is a multiple of `K`. -/
theorem multiples_count {X K : ℕ} (hK : 0 < K) (S : Finset ℕ)
    (hS : ∀ n ∈ S, X ≤ n ∧ n < 2 * X ∧ K ∣ v n) {T : ℝ} (hT : (#K.divisors : ℝ) ≤ T) :
    (#S : ℝ) ≤ T * (3 * X * (K : ℝ)⁻¹ + 1) := by
  have h1 := v_roots_interval hK (X : ℤ) X S fun n hn => by
    obtain ⟨h1, h2, h3⟩ := hS n hn
    exact ⟨by exact_mod_cast h1, by omega, h3⟩
  have h2 : (#S : ℝ) ≤ #K.divisors * (((3 * X / K : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have h3 : ((3 * X / K : ℕ) : ℝ) ≤ 3 * X * (K : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (Nat.cast_div_le).trans (by push_cast; exact le_rfl)
  have hT0 : 0 ≤ T := (Nat.cast_nonneg _).trans hT
  exact h2.trans (mul_le_mul hT (by linarith) (by positivity) hT0)

/-- Orders with a divisor in the middle range. -/
theorem middle_count {σ A Y T : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hA1 : 1 ≤ A)
    (hA : ∀ S : Finset (ℕ × ℕ), (∀ q ∈ S, IsSubproduct q.1 q.2) →
      ∑ q ∈ S, (q.2 : ℝ) ^ (-σ) ≤ A) {X : ℕ} (hY5 : Y ^ 5 = X) (hY : 10 ≤ Y)
    (hT : ∀ R : ℕ, R ≠ 0 → R ≤ 100 * X ^ 4 → (#R.divisors : ℝ) ≤ T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, X ≤ n ∧ n < 2 * X ∧ ∃ d K, IsSubproduct d K ∧ Y ^ 4 ≤ K ∧
      (K : ℝ) ≤ 10 * Y ^ 6 ∧ K ∣ v n) : (#S : ℝ) ≤ 13 * T * A * Y ^ (6 * σ) := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by rw [← hY5]; exact one_le_pow₀ hY1
    exact_mod_cast this
  have hT1 : 1 ≤ T := by
    have := hT 1 one_ne_zero (by have := Nat.one_le_pow 4 X hX1; omega)
    simpa using this
  have hex : ∀ n, ∃ q : ℕ × ℕ, n ∈ S → IsSubproduct q.1 q.2 ∧ Y ^ 4 ≤ q.2 ∧
      (q.2 : ℝ) ≤ 10 * Y ^ 6 ∧ q.2 ∣ v n := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨-, -, d, K, h⟩ := hS n hn
      exact ⟨(d, K), fun _ => h⟩
    · exact ⟨(0, 0), fun h => absurd h hn⟩
  choose q hq using hex
  have hsub : ∀ k ∈ S.image q, IsSubproduct k.1 k.2 := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hk
    exact (hq n hn).1
  rw [card_eq_sum_card_image q S, Nat.cast_sum]
  have hfib : ∀ k ∈ S.image q, ((#(S.filter (fun n => q n = k)) : ℕ) : ℝ) ≤
      T * (3 * X * ((k.2 : ℝ) ^ (-σ) * (Y ^ 4) ^ (σ - 1)) + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hk
    obtain ⟨h1, h2, h3, h4⟩ := hq n hn
    have hK0 := isSubproduct_pos h1
    have hKr : (0 : ℝ) < (q n).2 := by exact_mod_cast hK0
    have h5 : (q n).2 ≤ 100 * X ^ 4 := by
      have h6 := Nat.le_of_dvd (v_pos n) h4
      have h7 : v n ≤ 4 * X ^ 2 := by
        have : (n + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left (hS n hn).2.1 2
        unfold v; nlinarith
      have h8 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
      omega
    refine (multiples_count (X := X) hK0 _ (fun m hm => ?_) (hT _ hK0.ne' h5)).trans ?_
    · obtain ⟨hm, he⟩ := mem_filter.1 hm
      exact ⟨(hS m hm).1, (hS m hm).2.1, by rw [← he]; exact (hq m hm).2.2.2⟩
    · have h6 : ((q n).2 : ℝ)⁻¹ ≤ ((q n).2 : ℝ) ^ (-σ) * (Y ^ 4) ^ (σ - 1) := by
        rw [← Real.rpow_neg_one, show (-1 : ℝ) = -σ + (σ - 1) by ring, Real.rpow_add hKr]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)) (by positivity)
      gcongr
  refine (sum_le_sum hfib).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, mul_one]
  have h1 := hA _ hsub
  have h2 := subproduct_count hσ hA (T := 10 * Y ^ 6) (by positivity) (S.image q) fun k hk => by
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hk
    exact ⟨(hq n hn).1, (hq n hn).2.2.1⟩
  have h3 : (10 * Y ^ 6) ^ σ ≤ 10 * Y ^ (6 * σ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast Y 6,
      ← Real.rpow_mul hY0.le]
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (10 : ℝ) ^ σ ≤ (10 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ1.le
      _ = 10 := Real.rpow_one _
  have h4 : (X : ℝ) * (Y ^ 4) ^ (σ - 1) ≤ Y ^ (6 * σ) := by
    rw [← hY5, ← Real.rpow_natCast Y 5, ← Real.rpow_natCast Y 4, ← Real.rpow_mul hY0.le,
      ← Real.rpow_add hY0]
    apply Real.rpow_le_rpow_of_exponent_le hY1
    push_cast; linarith
  have h5 : 3 * (X : ℝ) * ((∑ k ∈ S.image q, (k.2 : ℝ) ^ (-σ)) * (Y ^ 4) ^ (σ - 1)) ≤
      3 * A * Y ^ (6 * σ) := by
    calc _ ≤ 3 * (X : ℝ) * (A * (Y ^ 4) ^ (σ - 1)) := by gcongr
      _ = 3 * A * (X * (Y ^ 4) ^ (σ - 1)) := by ring
      _ ≤ _ := by gcongr
  have h6 : A * (10 * Y ^ 6) ^ σ ≤ A * (10 * Y ^ (6 * σ)) := by gcongr
  calc _ ≤ T * (3 * A * Y ^ (6 * σ) + A * (10 * Y ^ (6 * σ))) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = _ := by ring

/-- Orders in `[X, 2 X)` whose two large axes have given data. -/
theorem large_count {σ A Y T F θ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) (hA1 : 1 ≤ A)
    (hA : ∀ S : Finset (ℕ × ℕ), (∀ q ∈ S, IsSubproduct q.1 q.2) →
      ∑ q ∈ S, (q.2 : ℝ) ^ (-σ) ≤ A) (hF1 : 1 ≤ F) (hθ : 0 < θ)
    (hF : ∀ X : ℕ, 1 ≤ X → (countUpTo ordersNoncyclicThree X : ℝ) ≤ F * (X : ℝ) ^ θ)
    {X : ℕ} (hY5 : Y ^ 5 = X) (hY : 10 ≤ Y)
    (hT : ∀ R : ℕ, R ≠ 0 → R ≤ 100 * X ^ 4 → (#R.divisors : ℝ) ≤ T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, X ≤ n ∧ n < 2 * X ∧ ∃ d K h₁ h₂ m₁ m₂, TwoLarge n Y d K h₁ h₂ m₁ m₂) :
    (#S : ℝ) ≤ 4 * F * T * Y ^ (2 + 2 * θ) + 192 * A * F * T ^ 2 * Y ^ (4 * σ + 2 * θ) +
      768 * A * T ^ 3 * Y ^ (4 * σ) := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ X := by rw [← hY5]; exact one_le_pow₀ hY1
    exact_mod_cast this
  have hXX : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hT1 : 1 ≤ T := by
    have := hT 1 one_ne_zero (by have := Nat.one_le_pow 4 X hX1; omega)
    simpa using this
  have hvn : ∀ n ∈ S, v n ≤ 4 * X ^ 2 := by
    intro n hn
    have : (n + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left (hS n hn).2.1 2
    unfold v; nlinarith
  have hex : ∀ n, ∃ d K h₁ h₂ m₁ m₂ : ℕ, n ∈ S → TwoLarge n Y d K h₁ h₂ m₁ m₂ := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨-, -, d, K, h₁, h₂, m₁, m₂, h⟩ := hS n hn
      exact ⟨d, K, h₁, h₂, m₁, m₂, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, 0, 0, fun h => absurd h hn⟩
  choose d K h₁ h₂ m₁ m₂ ht using hex
  set M := ⌊Y ^ 2⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; exact one_le_pow₀ hY1)
  set NT := (range (M + 1)).filter (fun n => n ∈ ordersNoncyclicThree) with hNT
  have hNTc : (#NT : ℝ) ≤ F * Y ^ (2 * θ) := by
    refine (hF M hM1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    calc (M : ℝ) ^ θ ≤ (Y ^ 2) ^ θ :=
          Real.rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) hθ.le
      _ = _ := by rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY0.le]; push_cast; rfl
  have hmM : ∀ m : ℕ, (m : ℝ) < Y ^ 2 → m ∈ range (M + 1) := fun m hm =>
    mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hm.le))
  have hdK : ∀ n ∈ S, v (d n) ∣ K n := fun n hn => by
    obtain ⟨I, -, h⟩ := (ht n hn).sub
    exact ⟨_, h⟩
  have hv₁ : ∀ n ∈ S, v n = v (m₁ n) * (K n / v (d n) * h₂ n) := by
    intro n hn
    obtain ⟨k, hk⟩ := hdK n hn
    rw [(ht n hn).eq, (ht n hn).e₁, hk, Nat.mul_div_cancel_left _ (v_pos _)]; ring
  have hpairs : ∀ S' ⊆ S, (#(S'.image (fun n => (d n, K n))) : ℝ) ≤ 4 * A * Y ^ (4 * σ) := by
    intro S' hS'
    have h1 := subproduct_count hσ hA (T := 4 * Y ^ 4) (by positivity)
      (S'.image (fun n => (d n, K n))) fun q hq => by
        obtain ⟨n, hn, rfl⟩ := mem_image.1 hq
        exact ⟨(ht n (hS' hn)).sub, (ht n (hS' hn)).lt.le⟩
    refine h1.trans ?_
    have h2 : (4 * Y ^ 4) ^ σ ≤ 4 * Y ^ (4 * σ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast Y 4,
        ← Real.rpow_mul hY0.le]
      push_cast
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (4 : ℝ) ^ σ ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ1.le
        _ = 4 := Real.rpow_one _
    calc A * (4 * Y ^ 4) ^ σ ≤ A * (4 * Y ^ (4 * σ)) := by gcongr
      _ = _ := by ring
  have hm3 : ∀ n ∈ S, 3 ≤ m₁ n ∧ 3 ≤ m₂ n := by
    intro n hn
    have key : ∀ m h : ℕ, v m = v (d n) * h → Y ^ 2 < (h : ℝ) → 3 ≤ m := by
      intro m h hm h1
      by_contra h2
      have h3 := v_strictMono.monotone (show m ≤ 2 by omega)
      have h4 : h ≤ v m := by rw [hm]; exact Nat.le_mul_of_pos_left h (v_pos _)
      have e : v 2 = 7 := rfl
      have h5 : (h : ℝ) ≤ 7 := by exact_mod_cast h4.trans (h3.trans e.le)
      nlinarith
    have hY23 : Y ^ 2 ≤ Y ^ 3 := pow_le_pow_right₀ hY1 (by norm_num)
    exact ⟨key _ _ (ht n hn).e₁ (hY23.trans_lt (ht n hn).l₁), key _ _ (ht n hn).e₂ (ht n hn).l₂⟩
  let S₁ := S.filter (fun n => m₁ n ∈ ordersNoncyclicThree)
  let S₂ := S.filter (fun n => Orient n (m₁ n) ∧ m₂ n ∈ ordersNoncyclicThree)
  let S₃ := S.filter (fun n => Orient n (m₁ n) ∧ Orient n (m₂ n))
  have hsub : S ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro n hn
    rcases (ht n hn).o₁ with h1 | h1
    · exact mem_union_left _ (mem_filter.2 ⟨hn, h1⟩)
    · rcases (ht n hn).o₂ with h2 | h2
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hn, h1, h2⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hn, h1, h2⟩))
  have hcard : (#S : ℝ) ≤ #S₁ + (#S₂ + #S₃) := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    exact_mod_cast h1.trans (Nat.add_le_add_left (card_union_le _ _) _)
  have c₁ : (#S₁ : ℝ) ≤ 4 * F * T * Y ^ (2 + 2 * θ) := by
    have h1 := card_le_fibers S₁ NT m₁ (fun n hn => by
      obtain ⟨hn, h1⟩ := mem_filter.1 hn
      exact mem_filter.2 ⟨hmM _ (ht n hn).u₁, h1⟩) (B := T * (4 * Y ^ 2)) (by
        intro m _
        rcases (S₁.filter (fun n => m₁ n = m)).eq_empty_or_nonempty with he | ⟨n0, hn0⟩
        · rw [he, card_empty, Nat.cast_zero]; positivity
        obtain ⟨hn0, he0⟩ := mem_filter.1 hn0
        have hn0 := (mem_filter.1 hn0).1
        have h2 : v m ≤ 100 * X ^ 4 := by
          have h3 := Nat.le_of_dvd (v_pos n0) ⟨_, hv₁ n0 hn0⟩
          have h4 := hvn n0 hn0
          rw [he0] at h3
          omega
        refine (multiples_count (X := X) (v_pos m) _ (fun n hn => ?_)
          (hT _ (v_pos m).ne' h2)).trans ?_
        · obtain ⟨hn, he⟩ := mem_filter.1 hn
          have hn := (mem_filter.1 hn).1
          exact ⟨(hS n hn).1, (hS n hn).2.1, by rw [← he]; exact ⟨_, hv₁ n hn⟩⟩
        · apply mul_le_mul_of_nonneg_left _ (by linarith)
          have h3 : Y ^ 3 ≤ (v m : ℝ) := by
            refine (ht n0 hn0).l₁.le.trans ?_
            have h4 := (ht n0 hn0).e₁
            rw [he0] at h4
            rw [h4]
            exact_mod_cast Nat.le_mul_of_pos_left _ (v_pos _)
          have h4 : 3 * (X : ℝ) * (v m : ℝ)⁻¹ ≤ 3 * Y ^ 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast v_pos m), ← hY5]
            calc 3 * Y ^ 5 = 3 * Y ^ 2 * Y ^ 3 := by ring
              _ ≤ _ := by gcongr
          have h5 : 1 ≤ Y ^ 2 := one_le_pow₀ hY1
          linarith)
    calc (#S₁ : ℝ) ≤ #NT * (T * (4 * Y ^ 2)) := h1
      _ ≤ F * Y ^ (2 * θ) * (T * (4 * Y ^ 2)) := by gcongr
      _ = _ := by rw [Real.rpow_add hY0, Real.rpow_two]; ring
  have c₂ : (#S₂ : ℝ) ≤ 192 * A * F * T ^ 2 * Y ^ (4 * σ + 2 * θ) := by
    have hfac : ∀ n, ∃ i : Bool, n ∈ S₂ → fac (m₁ n) i ∣ fac n false := by
      intro n
      by_cases hn : n ∈ S₂
      · obtain ⟨i, hi⟩ := exists_fac_dvd (mem_filter.1 hn).2.1
        exact ⟨i, fun _ => hi⟩
      · exact ⟨false, fun h => absurd h hn⟩
    choose i hi using hfac
    have h1 := card_le_fibers S₂ ((S₂.image (fun n => (d n, K n)) ×ˢ NT) ×ˢ (univ : Finset Bool))
      (fun n => (((d n, K n), m₂ n), i n)) (fun n hn => by
        obtain ⟨hnS, -, h2⟩ := mem_filter.1 hn
        exact mem_product.2 ⟨mem_product.2 ⟨mem_image_of_mem _ hn,
          mem_filter.2 ⟨hmM _ (ht n hnS).u₂, h2⟩⟩, mem_univ _⟩) (B := 24 * T ^ 2) (by
        rintro ⟨⟨⟨d0, K0⟩, m0⟩, i0⟩ -
        set S' := S₂.filter (fun n => (((d n, K n), m₂ n), i n) = (((d0, K0), m0), i0)) with hS'
        rcases S'.eq_empty_or_nonempty with he | ⟨n0, hn0⟩
        · rw [he, card_empty, Nat.cast_zero]; positivity
        have hdata : ∀ n ∈ S', n ∈ S ∧ d n = d0 ∧ K n = K0 ∧ m₂ n = m0 ∧
            fac (m₁ n) i0 ∣ fac n false := by
          intro n hn
          obtain ⟨hn, he⟩ := mem_filter.1 hn
          simp only [Prod.mk.injEq] at he
          refine ⟨(mem_filter.1 hn).1, he.1.1.1, he.1.1.2, he.1.2, ?_⟩
          rw [← he.2]; exact hi n hn
        have hh : ∀ n ∈ S', h₂ n = h₂ n0 := by
          intro n hn
          obtain ⟨a1, a2, -, a4, -⟩ := hdata n hn
          obtain ⟨b1, b2, -, b4, -⟩ := hdata n0 hn0
          have h3 := (ht n a1).e₂
          have h4 := (ht n0 b1).e₂
          rw [a4, a2] at h3
          rw [b4, b2, h3] at h4
          exact Nat.eq_of_mul_eq_mul_left (v_pos d0) h4
        obtain ⟨b1, b2, b3, -, -⟩ := hdata n0 hn0
        have hN := hv₁ n0 b1
        rw [b2, b3] at hN
        have hpos : 0 < K0 / v d0 * h₂ n0 := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hN
          exact (v_pos n0).ne' hN
        have hh2 : 1 < h₂ n0 := by
          have h3 := (ht n0 b1).l₂
          have h4 : (1 : ℝ) < h₂ n0 := by nlinarith
          exact_mod_cast h4
        have hpos' : 0 < K0 / v d0 := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_mul] at hpos; omega
        refine one_axis_fiber (N := K0 / v d0 * h₂ n0) (by nlinarith) i0 (hT _ hpos.ne' ?_) S'
          fun n hn => ?_
        · have h3 := hvn n0 b1
          have h4 : K0 / v d0 * h₂ n0 ≤ v n0 := by
            rw [hN]; exact Nat.le_mul_of_pos_left _ (v_pos _)
          omega
        · obtain ⟨a1, a2, a3, -, z, hz⟩ := hdata n hn
          refine ⟨m₁ n, z, hz.symm, ?_⟩
          have h3 := congrArg nrm hz
          rw [nrm_mul, nrm_fac, nrm_fac, hv₁ n a1, a2, a3, hh n hn] at h3
          push_cast at h3 ⊢
          exact (mul_left_cancel₀ (by exact_mod_cast (v_pos (m₁ n)).ne') h3).symm)
    rw [card_product, card_product, card_univ, Fintype.card_bool] at h1
    push_cast at h1
    have h2 := hpairs S₂ (filter_subset _ _)
    calc (#S₂ : ℝ) ≤ _ := h1
      _ ≤ (4 * A * Y ^ (4 * σ)) * (F * Y ^ (2 * θ)) * 2 * (24 * T ^ 2) := by gcongr
      _ = _ := by rw [Real.rpow_add hY0]; ring
  have c₃ : (#S₃ : ℝ) ≤ 768 * A * T ^ 3 * Y ^ (4 * σ) := by
    have hfac : ∀ n, ∃ i j : Bool, n ∈ S₃ → fac (m₁ n) i ∣ fac n false ∧
        fac (m₂ n) j ∣ fac n false := by
      intro n
      by_cases hn : n ∈ S₃
      · obtain ⟨i, hi⟩ := exists_fac_dvd (mem_filter.1 hn).2.1
        obtain ⟨j, hj⟩ := exists_fac_dvd (mem_filter.1 hn).2.2
        exact ⟨i, j, fun _ => ⟨hi, hj⟩⟩
      · exact ⟨false, false, fun h => absurd h hn⟩
    choose i j hij using hfac
    have h1 := card_le_fibers S₃ ((S₃.image (fun n => (d n, K n))) ×ˢ
      (univ : Finset (Bool × Bool))) (fun n => ((d n, K n), (i n, j n))) (fun n hn =>
        mem_product.2 ⟨mem_image_of_mem _ hn, mem_univ _⟩) (B := 48 * T ^ 3) (by
        rintro ⟨⟨d0, K0⟩, i0, j0⟩ -
        set S' := S₃.filter (fun n => ((d n, K n), (i n, j n)) = ((d0, K0), (i0, j0))) with hS'
        rcases S'.eq_empty_or_nonempty with he | ⟨n0, hn0⟩
        · rw [he, card_empty, Nat.cast_zero]; positivity
        have hdata : ∀ n ∈ S', n ∈ S ∧ d n = d0 ∧ K n = K0 ∧
            fac (m₁ n) i0 ∣ fac n false ∧ fac (m₂ n) j0 ∣ fac n false := by
          intro n hn
          obtain ⟨hn, he⟩ := mem_filter.1 hn
          simp only [Prod.mk.injEq] at he
          refine ⟨(mem_filter.1 hn).1, he.1.1, he.1.2, ?_⟩
          rw [← he.2.1, ← he.2.2]; exact hij n hn
        obtain ⟨b1, b2, b3, -⟩ := hdata n0 hn0
        have h0 := ht n0 b1
        have hsub0 := h0.sub
        have hnd := h0.nd
        have hle := h0.le
        have hlt := h0.lt
        rw [b2, b3] at hnd hle
        rw [b2, b3] at hsub0
        rw [b3] at hlt
        refine two_axes_fiber (b := v d0) (K := K0) (X := X) (v_pos d0) (isSubproduct_pos hsub0)
          hnd hle ?_ i0 j0 hT S' fun n hn => ?_
        · have h2 : (K0 : ℝ) ≤ 4 * X := by
            rw [← hY5]
            have : Y ^ 4 ≤ Y ^ 5 := pow_le_pow_right₀ hY1 (by norm_num)
            linarith
          exact_mod_cast h2
        · obtain ⟨a1, a2, a3, a4, a5⟩ := hdata n hn
          have hn' := ht n a1
          obtain ⟨z, hz1, hz2⟩ := two_factor (b := v d0) (h₁ := h₁ n) (h₂ := h₂ n)
            (by exact_mod_cast (v_pos d0).ne') a4 a5
            (by rw [nrm_fac, hn'.e₁, a2]; push_cast; rfl)
            (by rw [nrm_fac, hn'.e₂, a2]; push_cast; rfl) (Nat.isCoprime_iff_coprime.2 hn'.co)
          refine ⟨m₁ n, m₂ n, z, hz1, ?_, hm3 n a1⟩
          rw [nrm_fac, hn'.eq, a3] at hz2
          have hne : (h₁ n : ℤ) * h₂ n ≠ 0 := by
            intro h3
            have h4 : h₁ n * h₂ n = 0 := by exact_mod_cast h3
            have h5 := hn'.eq
            rw [h4, mul_zero] at h5
            exact (v_pos n).ne' h5
          apply mul_left_cancel₀ hne
          rw [hz2]; push_cast; ring)
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_bool] at h1
    norm_num at h1
    have h2 := hpairs S₃ (filter_subset _ _)
    calc (#S₃ : ℝ) ≤ _ := h1
      _ ≤ (4 * A * Y ^ (4 * σ)) * 4 * (48 * T ^ 3) := by gcongr
      _ = _ := by ring
  linarith

end AbelianPlanarDifferenceSets
