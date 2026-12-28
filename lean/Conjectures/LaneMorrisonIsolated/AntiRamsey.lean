import Conjectures.LaneMorrisonIsolated.Defs
import Conjectures.LaneMorrisonIsolated.GreedyRun
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rainbow cliques in proper colourings of complete graphs

Every proper colouring of a complete graph on `n` vertices contains a rainbow clique of order `k`
when `20000 k ^ 3 / log k ≤ n` and `k` is large.  This is the upper bound of Alon, Lefmann and
Rödl.  The proof here uses the weighted random greedy choice of `GreedyRun`.
-/

namespace LaneMorrisonIsolated

open Finset Real Filter

/-- The conflicts of a proper colouring of a complete graph. -/
def colorConflict {V : Type*} [Fintype V] (c : Sym2 V → ℕ)
    (hc : IsProper (⊤ : SimpleGraph V) c) : Conflict V where
  Q a b x y := (a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) ∧
    (c s(a, b) = c s(x, y) ∨ c s(a, x) = c s(b, y) ∨ c s(a, y) = c s(b, x))
  swap12 := by
    rintro a b x y ⟨⟨h1, h2, h3, h4, h5, h6⟩, h⟩
    refine ⟨⟨h1.symm, h4, h5, h2, h3, h6⟩, ?_⟩
    rw [Sym2.eq_swap (a := b) (b := a)]
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h.symm)
  swap23 := by
    rintro a b x y ⟨⟨h1, h2, h3, h4, h5, h6⟩, h⟩
    refine ⟨⟨h2, h1, h3, h4.symm, h6, h5⟩, ?_⟩
    rw [Sym2.eq_swap (a := x) (b := b)]
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  swap34 := by
    rintro a b x y ⟨⟨h1, h2, h3, h4, h5, h6⟩, h⟩
    refine ⟨⟨h1, h3, h2, h5, h4, h6.symm⟩, ?_⟩
    rw [Sym2.eq_swap (a := y) (b := x)]
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  ne h := h.1.1
  card_le a b x := by
    have key : ∀ (z : V) (m : ℕ), ({y | z ≠ y ∧ c s(z, y) = m} : Set V).ncard ≤ 1 := by
      intro z m
      refine (Set.ncard_le_one (Set.toFinite _)).2 fun y hy y' hy' => ?_
      by_contra hne
      exact hc z y y' hy.1 hy'.1 hne (hy.2.trans hy'.2.symm)
    have hsub : {y | (a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y) ∧
        (c s(a, b) = c s(x, y) ∨ c s(a, x) = c s(b, y) ∨ c s(a, y) = c s(b, x))} ⊆
        ({y | x ≠ y ∧ c s(x, y) = c s(a, b)} ∪ {y | b ≠ y ∧ c s(b, y) = c s(a, x)}) ∪
          {y | a ≠ y ∧ c s(a, y) = c s(b, x)} := by
      rintro y ⟨⟨-, -, h3, -, h5, h6⟩, h | h | h⟩
      · exact Or.inl (Or.inl ⟨h6, h.symm⟩)
      · exact Or.inl (Or.inr ⟨h5, h.symm⟩)
      · exact Or.inr ⟨h3, h⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    have h1 := Set.ncard_union_le ({y | x ≠ y ∧ c s(x, y) = c s(a, b)} ∪
      {y | b ≠ y ∧ c s(b, y) = c s(a, x)}) {y | a ≠ y ∧ c s(a, y) = c s(b, x)}
    have h2 := Set.ncard_union_le {y | x ≠ y ∧ c s(x, y) = c s(a, b)}
      {y | b ≠ y ∧ c s(b, y) = c s(a, x)}
    have := key x (c s(a, b))
    have := key b (c s(a, x))
    have := key a (c s(b, x))
    omega

/-- A set without conflicts spans a rainbow clique. -/
lemma isRainbowCopy_of_free {V : Type*} [Fintype V] {c : Sym2 V → ℕ}
    (hc : IsProper (⊤ : SimpleGraph V) c) {R : Finset V}
    (hR : ∀ a ∈ R, ∀ b ∈ R, ∀ x ∈ R, ∀ y ∈ R, ¬ (colorConflict c hc).Q a b x y) {k : ℕ}
    (hk : #R = k) : ∃ φ : Fin k → V, IsRainbowCopy ⊤ c (⊤ : SimpleGraph (Fin k)) φ := by
  let e : Fin k ≃ R := (Fintype.equivFinOfCardEq (by simpa using hk)).symm
  have hinj : Function.Injective fun i => (e i : V) := Subtype.val_injective.comp e.injective
  have key : ∀ a ∈ R, ∀ b ∈ R, ∀ x ∈ R, ∀ y ∈ R, a ≠ b → x ≠ y → c s(a, b) = c s(x, y) →
      s(a, b) = s(x, y) := by
    have hp : ∀ a b y, a ≠ b → a ≠ y → c s(a, b) = c s(a, y) → b = y := fun a b y h1 h2 h3 => by
      by_contra hne
      exact hc a b y h1 h2 hne h3
    intro a ha b hb x hx y hy hab hxy h
    by_cases h1 : a = x
    · subst h1
      rw [hp a b y hab hxy h]
    by_cases h2 : a = y
    · subst h2
      rw [Sym2.eq_swap (a := x)] at h ⊢
      rw [hp a b x hab hxy.symm h]
    by_cases h3 : b = x
    · subst h3
      rw [Sym2.eq_swap (a := a)] at h ⊢
      rw [hp b a y hab.symm hxy h]
    by_cases h4 : b = y
    · subst h4
      rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := x)] at h ⊢
      rw [hp b a x hab.symm hxy.symm h]
    exact absurd ⟨⟨hab, h1, h2, h3, h4, hxy⟩, Or.inl h⟩ (hR a ha b hb x hx y hy)
  refine ⟨fun i => e i, isRainbowCopy_top.2 ⟨hinj, fun a b hab => hinj.ne hab,
    fun a b a' b' hab hab' h => ?_⟩⟩
  have := key _ (e a).2 _ (e b).2 _ (e a').2 _ (e b').2 (hinj.ne hab) (hinj.ne hab') h
  exact Sym2.map.injective hinj (by simpa only [Sym2.map_mk] using this)

/-! ### The numerical conditions -/

section Numbers

variable {y s : ℝ}

private lemma small_num (hy : 1 ≤ y) (hs0 : 0 ≤ s) (hs : s ≤ y ^ 34) {C : ℝ} (hC : C ≤ y)
    {a b m : ℕ} (h : a + 34 * b + 1 ≤ m) : C * y ^ a * s ^ b / y ^ m ≤ 1 := by
  rw [div_le_one (by positivity)]
  calc C * y ^ a * s ^ b ≤ y * y ^ a * (y ^ 34) ^ b := by gcongr
    _ = y ^ (a + 34 * b + 1) := by rw [← pow_mul]; ring
    _ ≤ y ^ m := pow_le_pow_right₀ hy h

private lemma small_den (hy : 1 ≤ y) (hs : y ^ 33 ≤ s) {C : ℝ} (hC : C ≤ y)
    {a b : ℕ} (h : a + 1 ≤ 33 * b) : C * y ^ a / s ^ b ≤ 1 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [div_le_one (by positivity)]
  calc C * y ^ a ≤ y * y ^ a := by gcongr
    _ = y ^ (a + 1) := by ring
    _ ≤ y ^ (33 * b) := pow_le_pow_right₀ hy h
    _ = (y ^ 33) ^ b := by rw [← pow_mul]
    _ ≤ s ^ b := by gcongr

lemma params_of_large (hy : 10 ^ 13 ≤ y) (h33 : y ^ 33 ≤ s) (h34 : s ≤ y ^ 34) :
    Params (y ^ 100) s y (1 / y ^ 10) (1 / y ^ 10) y := by
  have hy1 : 1 ≤ y := le_trans (by norm_num) hy
  have hy0 : 0 < y := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) h33
  have hs1 : 1 ≤ s := (one_le_pow₀ hy1).trans h33
  have N : ∀ (C : ℝ) (a b m : ℕ), C ≤ 10 ^ 13 → a + 34 * b + 1 ≤ m →
      C * y ^ a * s ^ b / y ^ m ≤ 1 := fun C a b m h1 h2 =>
    small_num hy1 hs0.le h34 (h1.trans hy) h2
  have D : ∀ (C : ℝ) (a b : ℕ), C ≤ 10 ^ 13 → a + 1 ≤ 33 * b →
      C * y ^ a / s ^ b ≤ 1 := fun C a b h1 h2 => small_den hy1 h33 (h1.trans hy) h2
  refine ⟨hy1, ?_, ?_, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : y ^ 1 ≤ y ^ 33 := pow_le_pow_right₀ hy1 (by norm_num)
    nlinarith
  · have := N 1200 0 2 100 (by norm_num) (by norm_num)
    rw [div_le_one (by positivity)] at this
    linarith
  · have := N 120 1 2 90 (by norm_num) (by norm_num)
    rw [div_le_one (by positivity)] at this
    have h1 : 1 / y ^ 10 * y ^ 100 = y ^ 90 := by field_simp
    rw [h1]
    linarith
  · refine le_trans (le_of_eq ?_) (N 16000000 4 5 200 (by norm_num) (by norm_num))
    ring
  · refine le_trans (le_of_eq ?_) (N 36433296 8 5 200 (by norm_num) (by norm_num))
    ring
  · refine le_trans (le_of_eq ?_) (N 864 3 5 200 (by norm_num) (by norm_num))
    ring
  · have h1 := N (3 * 17624 ^ 2) 6 5 200 (by norm_num) (by norm_num)
    have h2 := D 27 6 1 (by norm_num) (by norm_num)
    have h3 : y ^ 2 * (y ^ 2 * (17624 * s ^ 3 + 3 * y ^ 100) / (y ^ 100 * s)) ^ 2 * s =
        17624 ^ 2 * y ^ 6 * s ^ 5 / y ^ 200 + 2 * 17624 * 3 * y ^ 6 * s ^ 2 / y ^ 100 +
          9 * y ^ 6 / s ^ 1 := by
      field_simp
      ring
    have h4 := N (3 * 2 * 17624 * 3) 6 2 100 (by norm_num) (by norm_num)
    rw [h3]
    have e1 : 3 * 17624 ^ 2 * y ^ 6 * s ^ 5 / y ^ 200 =
        3 * (17624 ^ 2 * y ^ 6 * s ^ 5 / y ^ 200) := by ring
    have e2 : 27 * y ^ 6 / s ^ 1 = 3 * (9 * y ^ 6 / s ^ 1) := by ring
    have e3 : 3 * 2 * 17624 * 3 * y ^ 6 * s ^ 2 / y ^ 100 =
        3 * (2 * 17624 * 3 * y ^ 6 * s ^ 2 / y ^ 100) := by ring
    linarith
  · have h1 := N 16 0 3 107 (by norm_num) (by norm_num)
    have h3 : s * ((20 * y ^ 100 + 16 * y ^ 3 * (1 / y ^ 10) * s ^ 3) / (y ^ 100 * s)) =
        20 + 16 * y ^ 0 * s ^ 3 / y ^ 107 := by
      field_simp
    linarith
  · have h1 := N (4 * 3 * 36000 ^ 2) 2 5 200 (by norm_num) (by norm_num)
    have h2 := D (4 * 27) 4 1 (by norm_num) (by norm_num)
    have h3 := D (4 * 6) 4 3 (by norm_num) (by norm_num)
    have h4 := N (4 * 24) 0 3 105 (by norm_num) (by norm_num)
    have h5 : y ^ 2 * (3 * ((180 * (200 * s ^ 2 / y ^ 100) * s ^ 2) ^ 2 + (3 * y * s) ^ 2 +
        2 * y ^ 2 + 8 * y ^ 3 * (1 / y ^ 10) * s ^ 6 / y ^ 100) / s ^ 4) * s =
        (4 * 3 * 36000 ^ 2 * y ^ 2 * s ^ 5 / y ^ 200 + 4 * 27 * y ^ 4 / s ^ 1 +
          4 * 6 * y ^ 4 / s ^ 3 + 4 * 24 * y ^ 0 * s ^ 3 / y ^ 105) / 4 := by
      field_simp
      ring
    rw [h5]
    linarith
  · have h1 := N (2 * 648) 11 2 100 (by norm_num) (by norm_num)
    have h2 := D (2 * 297) 10 1 (by norm_num) (by norm_num)
    have h5 : s * ((324 * (2 * y / y ^ 100) * s ^ 7 + 297 * s ^ 4) / (1 / y ^ 10 * s ^ 6)) =
        (2 * 648 * y ^ 11 * s ^ 2 / y ^ 100 + 2 * 297 * y ^ 10 / s ^ 1) / 2 := by
      field_simp
      ring
    rw [h5]
    linarith
  · refine le_trans (le_of_eq ?_) (D 162 11 1 (by norm_num) (by norm_num))
    field_simp
  · have h1 := N (2 * 162 * 648) 23 1 100 (by norm_num) (by norm_num)
    have h2 := D (2 * 162 * 297) 22 2 (by norm_num) (by norm_num)
    have h5 : y ^ 2 * (162 * s ^ 5 / (1 / y ^ 10 * s ^ 6) *
        ((324 * (2 * y / y ^ 100) * s ^ 7 + 297 * s ^ 4) / (1 / y ^ 10 * s ^ 6))) * s =
        (2 * 162 * 648 * y ^ 23 * s ^ 1 / y ^ 100 + 2 * 162 * 297 * y ^ 22 / s ^ 2) / 2 := by
      field_simp
      ring
    rw [h5]
    linarith

end Numbers

/-- Facts about large `k` used in the upper bound. -/
lemma eventually_logs : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ 1 ≤ log k ∧ (10 ^ 13 : ℝ) ^ 100 ≤ k ∧
    40000 ≤ log k ∧ log k ≤ (k : ℝ) ^ (1 / 100 : ℝ) ∧
    (∀ N : ℝ, (k : ℝ) ≤ N → log (4 * N + 1) + 1 ≤ N ^ (1 / 100 : ℝ)) := by
  have hc : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop := tendsto_log_atTop.comp hc
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : ∀ᶠ x : ℝ in atTop, log x ≤ 1 / 4 * x ^ (1 / 100 : ℝ) := by
    filter_upwards [h1, eventually_ge_atTop 1] with x hx hx1
    rwa [norm_of_nonneg (log_nonneg hx1), norm_of_nonneg (by positivity)] at hx
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop (0 : ℝ)))
  filter_upwards [eventually_ge_atTop 5, hl.eventually_ge_atTop 40000,
    hc.eventually_ge_atTop ((10 ^ 13 : ℝ) ^ 100), hc.eventually_ge_atTop X] with k h5 h6 h7 h8
  have key : ∀ N : ℝ, (k : ℝ) ≤ N → log N ≤ 1 / 4 * N ^ (1 / 100 : ℝ) := fun N hN =>
    (hX N (h8.trans hN)).1
  have h5' : (5 : ℝ) ≤ k := by exact_mod_cast h5
  refine ⟨by omega, by linarith, h7, h6, ?_, fun N hN => ?_⟩
  · have := key k le_rfl
    have h9 : 0 ≤ (k : ℝ) ^ (1 / 100 : ℝ) := by positivity
    linarith
  · have h9 := key N hN
    have h10 : log (4 * N + 1) ≤ 2 * log N := by
      rw [← log_rpow (by linarith), rpow_two]
      exact log_le_log (by linarith) (by nlinarith)
    have h11 : 40000 ≤ log N := h6.trans (log_le_log (by linarith) hN)
    linarith

/-- Proper colourings of complete graphs on `20000 k ^ 3 / log k` vertices contain a rainbow
clique of order `k`, for large `k`. -/
theorem exists_forces_top : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 20000 * (k : ℝ) ^ 3 / log k ≤ n →
    Forces (⊤ : SimpleGraph (Fin n)) (⊤ : SimpleGraph (Fin k)) := by
  filter_upwards [eventually_logs] with k ⟨hk2, hl1, hk, hl, hlk, hlam⟩
  -- it is enough to treat the least such `n`
  suffices h : Forces (⊤ : SimpleGraph (Fin ⌈20000 * (k : ℝ) ^ 3 / log k⌉₊))
      (⊤ : SimpleGraph (Fin k)) by
    intro n hn
    have hle := Nat.ceil_le.2 hn
    exact h.of_embedding (Fin.castLE hle) (Fin.castLE_injective hle)
      fun a b hab => (Fin.castLE_injective hle).ne hab
  set n := ⌈20000 * (k : ℝ) ^ 3 / log k⌉₊ with hn
  have hk0 : (1 : ℝ) < k := by exact_mod_cast hk2
  have hl0 : 0 < log k := by linarith
  have hn1 : 20000 * (k : ℝ) ^ 3 / log k ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ k ^ 3 := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have h1 : 20000 * (k : ℝ) ^ 3 / log k ≤ 1 / 2 * k ^ 3 := by
      rw [div_le_iff₀ hl0]
      nlinarith [pow_pos (by linarith : (0 : ℝ) < k) 3]
    have h2 : (2 : ℝ) ≤ k ^ 3 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      nlinarith [pow_le_pow_left₀ (by norm_num) this 3]
    linarith
  have hn3 : (k : ℝ) ^ (299 / 100 : ℝ) ≤ n := by
    refine le_trans ?_ hn1
    rw [le_div_iff₀ hl0]
    calc (k : ℝ) ^ (299 / 100 : ℝ) * log k ≤ k ^ (299 / 100 : ℝ) * k ^ (1 / 100 : ℝ) := by gcongr
      _ = k ^ 3 := by
        rw [← rpow_add (by linarith), ← rpow_natCast]
        norm_num
      _ ≤ 20000 * k ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < k) 3]
  have hkn : (k : ℝ) ≤ n := by
    refine le_trans ?_ hn3
    calc (k : ℝ) = k ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hk0.le (by norm_num)
  have hn0 : (0 : ℝ) < n := by linarith
  set y := (n : ℝ) ^ (1 / 100 : ℝ) with hy
  have hyp : ∀ m : ℕ, y ^ m = (n : ℝ) ^ ((m : ℝ) / 100) := fun m => by
    rw [hy, ← rpow_natCast, ← rpow_mul hn0.le]
    congr 1
    ring
  have hy100 : y ^ 100 = n := by rw [hyp]; norm_num
  have hy0 : 0 ≤ y := by positivity
  have hylarge : 10 ^ 13 ≤ y :=
    le_of_pow_le_pow_left₀ (n := 100) (by norm_num) hy0 (by rw [hy100]; exact hk.trans hkn)
  have h33 : y ^ 33 ≤ k := by
    rw [hyp]
    calc (n : ℝ) ^ (((33 : ℕ) : ℝ) / 100) ≤ ((k : ℝ) ^ 3) ^ (((33 : ℕ) : ℝ) / 100) := by gcongr
      _ = k ^ (99 / 100 : ℝ) := by
        rw [← rpow_natCast (k : ℝ) 3, ← rpow_mul (by linarith)]
        norm_num
      _ ≤ k ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hk0.le (by norm_num)
      _ = k := rpow_one _
  have h34 : (k : ℝ) ≤ y ^ 34 := by
    rw [hyp]
    calc (k : ℝ) = k ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ k ^ (299 / 100 * (34 / 100) : ℝ) := rpow_le_rpow_of_exponent_le hk0.le (by norm_num)
      _ = ((k : ℝ) ^ (299 / 100 : ℝ)) ^ (34 / 100 : ℝ) := rpow_mul (by linarith) _ _
      _ ≤ (n : ℝ) ^ (34 / 100 : ℝ) := by gcongr
      _ = _ := by norm_num
  have hP := params_of_large hylarge h33 h34
  rw [hy100] at hP
  have hκ : (1 + 2 * Conflict.haz (Fin n) k) ^ k ≤ y := by
    have h0 := Conflict.haz_nonneg (V := Fin n) k
    calc (1 + 2 * Conflict.haz (Fin n) k) ^ k ≤ exp (2 * Conflict.haz (Fin n) k) ^ k := by
          gcongr
          linarith [add_one_le_exp (2 * Conflict.haz (Fin n) k)]
      _ = exp (400 * k ^ 3 / n) := by
          rw [← exp_nat_mul]
          congr 1
          unfold Conflict.haz
          rw [Fintype.card_fin]
          ring
      _ ≤ exp (log n * (1 / 100)) := by
          apply exp_le_exp.2
          rw [div_le_iff₀ hn0]
          rw [div_le_iff₀ hl0] at hn1
          have h2 : log k ≤ log n := log_le_log (by linarith) hkn
          have h3 := mul_le_mul_of_nonneg_left h2 hn0.le
          -- `n log n ≥ 2 n log k` because `k ^ 2 ≤ n`
          have h4 : 2 * log k ≤ log n := by
            rw [← log_rpow (by linarith)]
            refine log_le_log (by positivity) (le_trans ?_ hn3)
            exact rpow_le_rpow_of_exponent_le hk0.le (by norm_num)
          have h5 := mul_le_mul_of_nonneg_left h4 hn0.le
          linarith
      _ = y := by rw [hy, rpow_def_of_pos hn0]
  intro c hc
  obtain ⟨R, hR, hfree⟩ := (colorConflict c hc).exists_free (s := k) (lam := y) (by omega)
    (by rw [Fintype.card_fin]; exact hP) hκ (by rw [Fintype.card_fin]; exact hlam n hkn)
  exact isRainbowCopy_of_free hc hfree hR

end LaneMorrisonIsolated
