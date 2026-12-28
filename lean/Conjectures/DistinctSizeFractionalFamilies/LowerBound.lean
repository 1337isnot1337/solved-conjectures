import Conjectures.DistinctSizeFractionalFamilies.Blocks
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The lower bound (Section 6.5)
-/

namespace DistinctSizeFractionalFamilies

open Finset

/-- All conditions of Section 6.4 are satisfied below a double exponential of `D t`. -/
theorem size_bound (a K : ℕ) : ∃ D : ℕ, 0 < D ∧ ∀ t H L R : ℕ, 2 ≤ t →
    R = 3 * t * (t + 1).factorial → L ≤ H → 2 * t * H ≤ (2 * t * R) ^ 2 ^ (t - 1) →
    4 * K * (a * (2 * R * H + 1) * (t + 1) * L * (t * H)) ^ 2 ≤ 2 ^ 2 ^ (D * t) := by
  refine ⟨4 * K + 2 * a + 19, by omega, ?_⟩
  intro t H L R ht hR hLH hH
  have p2 : ∀ k : ℕ, k ≤ 2 ^ k := fun k => Nat.lt_two_pow_self.le
  have e0 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have e1 : (t + 1).factorial ≤ 2 ^ (t * (t + 1)) := by
    calc (t + 1).factorial ≤ (t + 1) ^ (t + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ t) ^ (t + 1) := Nat.pow_le_pow_left e0 _
      _ = _ := by rw [← pow_mul]
  have e2 : 2 * t * R ≤ 2 ^ (3 + t + t + t * (t + 1)) := by
    calc 2 * t * R = 6 * t * t * (t + 1).factorial := by rw [hR]; ring
      _ ≤ 2 ^ 3 * 2 ^ t * 2 ^ t * 2 ^ (t * (t + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (p2 t)) (p2 t)) e1
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
  have e3 : 3 + t + t + t * (t + 1) ≤ 2 ^ (4 * t) := by
    have h1 : 2 ^ (4 * t) = (2 ^ t) ^ 4 := by rw [← pow_mul, mul_comm]
    rw [h1]
    have h2 := p2 t
    set X := 2 ^ t
    have h3 : 2 ≤ X := ht.trans h2
    have h4 : 3 + t + t + t * (t + 1) ≤ X * X + 3 * X + 3 := by nlinarith
    have h5 : 4 ≤ X := by
      have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
      exact this
    have h6 : 4 * 4 ≤ X * X := Nat.mul_le_mul h5 h5
    have h7 : X ^ 4 = (X * X) * (X * X) := by ring
    rw [h7]
    nlinarith
  have e4 : 2 * t * R ≤ 2 ^ 2 ^ (4 * t) := e2.trans (Nat.pow_le_pow_right (by norm_num) e3)
  set Y := 2 ^ (5 * t) with hY
  have e5 : 2 ^ (4 * t) ≤ Y := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRY : R ≤ 2 ^ Y :=
    (Nat.le_mul_of_pos_left R (by omega)).trans (e4.trans (Nat.pow_le_pow_right (by norm_num) e5))
  have e6 : 2 * t * H ≤ 2 ^ Y := by
    refine hH.trans ((Nat.pow_le_pow_left e4 _).trans ?_)
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hHY : H ≤ 2 ^ Y := (Nat.le_mul_of_pos_left H (by omega)).trans e6
  have htH : t * H ≤ 2 ^ Y := le_trans (by nlinarith [Nat.zero_le (t * H)]) e6
  have htY : t + 1 ≤ 2 ^ Y := by
    refine e0.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact (p2 t).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e7 : 2 * R * H + 1 ≤ 2 ^ (2 + Y + Y) := by
    have h1 : R * H ≤ 2 ^ Y * 2 ^ Y := Nat.mul_le_mul hRY hHY
    have h2 : 1 ≤ 2 ^ Y * 2 ^ Y := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    rw [pow_add, pow_add]
    nlinarith
  have e8 : a * (2 * R * H + 1) * (t + 1) * L * (t * H) ≤ 2 ^ (a + (2 + Y + Y) + Y + Y + Y) := by
    calc _ ≤ 2 ^ a * 2 ^ (2 + Y + Y) * 2 ^ Y * 2 ^ Y * 2 ^ Y :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (p2 a) e7) htY)
            (hLH.trans hHY)) htH
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have hY1 : 1 ≤ Y := Nat.one_le_two_pow
  calc 4 * K * (a * (2 * R * H + 1) * (t + 1) * L * (t * H)) ^ 2
      ≤ 2 ^ (4 * K) * (2 ^ (a + (2 + Y + Y) + Y + Y + Y)) ^ 2 :=
        Nat.mul_le_mul (p2 _) (Nat.pow_le_pow_left e8 2)
    _ = 2 ^ (4 * K + (a + (2 + Y + Y) + Y + Y + Y) * 2) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((4 * K + 2 * a + 14) * Y) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    _ ≤ 2 ^ 2 ^ ((4 * K + 2 * a + 19) * t) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc (4 * K + 2 * a + 14) * Y ≤ 2 ^ (4 * K + 2 * a + 14) * 2 ^ (5 * t) :=
              Nat.mul_le_mul_right _ (p2 _)
          _ = 2 ^ (4 * K + 2 * a + 14 + 5 * t) := by rw [← pow_add]
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- A family on a type with at most `n` points can be moved to `Fin n`. -/
theorem transport {Ω : Type} [Fintype Ω] [DecidableEq Ω] {θ : ℚ} {n : ℕ}
    (hn : Fintype.card Ω ≤ n) (F : Finset (Finset Ω)) (hd : DistinctSizes F)
    (hF : ∀ r, IsClosedIntersecting θ r F) :
    ∃ F' : Finset (Finset (Fin n)), F'.card = F.card ∧ DistinctSizes F' ∧
      ∀ r, IsClosedIntersecting θ r F' := by
  classical
  obtain ⟨e⟩ : Nonempty (Ω ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have hinj : Function.Injective (Finset.map e) := Finset.map_injective e
  refine ⟨F.image (Finset.map e), card_image_of_injective _ hinj, ?_, ?_⟩
  · intro P hP Q hQ h
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hP
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hQ
    rw [card_map, card_map] at h
    rw [hd A hA B hB h]
  · intro r S hS h2 hr
    obtain ⟨S', hS', rfl⟩ := subset_image_iff.1 hS
    rw [card_image_of_injective _ hinj] at h2 hr
    obtain ⟨A, hA, h⟩ := hF r S' hS' h2 hr
    refine ⟨_, mem_image_of_mem _ hA, ?_⟩
    have e1 : (S'.image (Finset.map e)).inf id = (S'.inf id).map e := by
      ext y
      simp only [Finset.mem_inf, mem_image, forall_exists_index, and_imp, id, mem_map]
      constructor
      · intro hy
        obtain ⟨x, -, rfl⟩ := mem_map.1 (hy _ A hA rfl)
        refine ⟨x, fun B hB => ?_, rfl⟩
        exact (mem_map' e).1 (hy _ B hB rfl)
      · rintro ⟨x, hx, rfl⟩ _ B hB rfl
        exact (mem_map' e).2 (hx B hB)
    rw [e1, card_map, card_map, h]

/-- The choice of the height: `t` is of order `log log n`. -/
theorem exists_height (D : ℕ) (hD : 0 < D) (n : ℕ) (hn : 2 ^ 2 ^ (D * 2) ≤ n) :
    ∃ t : ℕ, 2 ≤ t ∧ 2 ^ 2 ^ (D * t) ≤ n ∧ Real.log (Real.log n) ≤ 2 * D * t := by
  have hn0 : n ≠ 0 := by have := Nat.two_pow_pos (2 ^ (D * 2)); omega
  set u := Nat.log 2 n with hu
  have h1 : 2 ^ (D * 2) ≤ u := (Nat.le_log_iff_pow_le (by norm_num) hn0).2 hn
  have hu0 : u ≠ 0 := by have := Nat.two_pow_pos (D * 2); omega
  set w := Nat.log 2 u with hw
  have h2 : D * 2 ≤ w := (Nat.le_log_iff_pow_le (by norm_num) hu0).2 h1
  refine ⟨w / D, (Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; exact h2), ?_, ?_⟩
  · calc 2 ^ 2 ^ (D * (w / D)) ≤ 2 ^ 2 ^ w := Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le w D))
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (Nat.pow_log_le_self 2 hu0)
      _ ≤ n := Nat.pow_log_le_self 2 hn0
  · have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have k1 : Real.log n ≤ (u : ℝ) + 1 := by
      have : (n : ℝ) ≤ 2 ^ (u + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
      have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) this
      rw [Real.log_pow] at this
      push_cast at this
      nlinarith [Nat.cast_nonneg (α := ℝ) u]
    have k2 : (u : ℝ) + 1 ≤ 2 ^ (w + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) u
    have hn2 : 1 < n := by
      refine lt_of_lt_of_le ?_ hn
      exact Nat.one_lt_two_pow (Nat.two_pow_pos _).ne'
    have k3 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have k4 := Real.log_le_log k3 (k1.trans k2)
    rw [Real.log_pow] at k4
    push_cast at k4
    have k5 : w + 1 ≤ D * (w / D + 1) := Nat.lt_mul_div_succ w hD
    have k6 : 1 ≤ w / D := (Nat.le_div_iff_mul_le hD).2 (by omega)
    have k7 : w + 1 ≤ 2 * D * (w / D) := by nlinarith
    have k8 : (w : ℝ) + 1 ≤ 2 * D * ((w / D : ℕ) : ℝ) := by exact_mod_cast k7
    nlinarith [Nat.cast_nonneg (α := ℝ) w]

/-- **Lower bound of Theorem 1.** One family is closed for every `r` at once. -/
theorem lower_bound {θ : ℚ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ F : Finset (Finset (Fin n)),
      DistinctSizes F ∧ (∀ r, IsClosedIntersecting θ r F) ∧
      c * √(n * Real.log (Real.log n)) ≤ F.card := by
  obtain ⟨a, g, ha, hg, hag⟩ : ∃ a g : ℕ, 0 < a ∧ 0 < g ∧ θ = (a : ℚ) / ((a + g : ℕ) : ℚ) := by
    have h1 : 0 < θ.num := Rat.num_pos.2 hθ
    have h2 : θ.num < θ.den := Rat.num_lt_denom_iff.2 hθ1
    refine ⟨θ.num.toNat, θ.den - θ.num.toNat, by omega, by omega, ?_⟩
    rw [show θ.num.toNat + (θ.den - θ.num.toNat) = θ.den by omega]
    have h3 : ((θ.num.toNat : ℕ) : ℚ) = (θ.num : ℚ) := by
      have : ((θ.num.toNat : ℕ) : ℤ) = θ.num := Int.toNat_of_nonneg h1.le
      exact_mod_cast this
    rw [h3, Rat.num_div_den]
  set K := 5 * g + 4 * g ^ 2 + 1 + a * (2 + 4 * g) with hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by positivity : 0 < K)
  obtain ⟨D, hD, hsize⟩ := size_bound a K
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨√(1 / (2 * D * K)) / 2, by positivity, 2 ^ 2 ^ (D * 2), fun n hn => ?_⟩
  obtain ⟨t, ht, htn, htl⟩ := exists_height D hD n hn
  set R := 3 * t * (t + 1).factorial with hR
  have hR1 : 1 ≤ R := by have : 0 < R := by positivity
                         exact this
  obtain ⟨T, h1, h2, h3, h4, -, h6, h7⟩ :
      ∃ T : Tower t, R ≤ Fintype.card T.V ∧ 1 ≤ T.L ∧ T.L ≤ Fintype.card T.V ∧
        2 * t * Fintype.card T.V ≤ (2 * t * R) ^ 2 ^ (t - 1) ∧ (t - 1 = 0 → T.L = 1) ∧
        (1 ≤ t - 1 → T.G 1 = 1 ∧ T.G (t - 1) ∣ T.L ∧ R * T.G (t - 1) ≤ T.L) ∧
        ∀ i, 1 ≤ i → i < t - 1 → T.G i ∣ T.G (i + 1) ∧ R * T.G i ≤ T.G (i + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact exists_tower R (2 * (k + 1)) hR1 k le_rfl
  obtain ⟨h6a, -, h6c⟩ := h6 (by omega)
  have hG : ∀ i, 1 ≤ i → i + 1 < t → R * T.G i ≤ T.G (i + 1) := fun i hi hit =>
    (h7 i hi (by omega)).2
  have hG1 : ∀ i, 1 ≤ i → i < t → 1 ≤ T.G i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rw [h6a]
    | succ i hi ih =>
      intro hit
      exact (Nat.mul_pos hR1 (ih (by omega))).trans_le (hG i hi hit)
  have hbound := (hsize t (Fintype.card T.V) T.L R ht hR h3 h4).trans htn
  have hH1 : 1 ≤ Fintype.card T.V := hR1.trans h1
  set M₀ := a * (2 * R * Fintype.card T.V + 1) * (t + 1) * T.L with hM₀
  set h := t * Fintype.card T.V with hh
  have hhpos : 0 < h := Nat.mul_pos (by omega) hH1
  have hM₀1 : 1 ≤ M₀ := by
    have : 0 < M₀ := by have := h2; positivity
    exact this
  have hhR : (0 : ℝ) < h := by exact_mod_cast hhpos
  have hM₀R : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀1
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x := √((n : ℝ) * t / K) with hx
  have hxsq : x ^ 2 = (n : ℝ) * t / K := Real.sq_sqrt (by positivity)
  have hxlow : 2 * ((M₀ : ℝ) * h) ≤ x := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hKpos]
    have hb : 4 * (K : ℝ) * ((M₀ : ℝ) * h) ^ 2 ≤ n := by exact_mod_cast hbound
    have : (n : ℝ) ≤ n * t := le_mul_of_one_le_right hn0 htR
    linarith
  set y := x / h with hy
  have hy2 : 2 * (M₀ : ℝ) ≤ y := by
    rw [hy, le_div_iff₀ hhR]; linarith
  set m := ⌊y⌋₊ with hm
  have hmy : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hym : y < m + 1 := Nat.lt_floor_add_one y
  have hmM : M₀ ≤ m := Nat.le_floor (by linarith)
  have hmx : (m : ℝ) * h ≤ x := (le_div_iff₀ hhR).1 hmy
  have hxm : x / 2 ≤ m * h := by
    have : y / 2 ≤ m := by linarith
    have e : x = y * h := by rw [hy, div_mul_cancel₀ _ hhR.ne']
    rw [e]
    nlinarith
  obtain ⟨Ω, i1, i2, F, hF1, hF2, hF3, hF4⟩ :=
    tower_family (T := T) (a := a) (g := g) (m := m) ha hg ht hR h2 hG1 hG h6c hmM hH1
  have hΩ : Fintype.card Ω ≤ n := by
    have k1 : (t : ℝ) * Fintype.card Ω ≤ K * ((m : ℝ) * h) ^ 2 := by exact_mod_cast hF4
    have k2 : ((m : ℝ) * h) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hmx 2
    have k3 : (t : ℝ) * Fintype.card Ω ≤ t * n := by
      calc _ ≤ K * ((m : ℝ) * h) ^ 2 := k1
        _ ≤ K * ((n : ℝ) * t / K) := by rw [← hxsq]; exact mul_le_mul_of_nonneg_left k2 hKpos.le
        _ = t * n := by field_simp
    exact_mod_cast le_of_mul_le_mul_left k3 (by linarith)
  obtain ⟨F', hF1', hF2', hF3'⟩ := transport hΩ F hF2 hF3
  refine ⟨F', hF2', by rw [hag]; exact hF3', ?_⟩
  have hcard : (F'.card : ℝ) = m * h := by rw [hF1', hF1, ← hh, Nat.cast_mul]
  rw [hcard]
  refine le_trans ?_ hxm
  rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hKpos]
  calc (n : ℝ) * Real.log (Real.log n) * K ≤ n * (2 * D * t) * K := by gcongr
    _ = _ := by ring

end DistinctSizeFractionalFamilies
