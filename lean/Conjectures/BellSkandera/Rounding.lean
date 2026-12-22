import Conjectures.BellSkandera.Complex

/-!
# Bell–Skandera: rounding a fractional simplex

The rounding lemma, inequality (4) of the written proof, for families on `N` vertices:
for `p ≥ 2`, `N ≥ p + 2` and `n ≤ C(N, p+1)` there is a family of `n` sets of size `p+1` inside
`range N` whose shadow `m` satisfies `m / C(N,p) - n / C(N,p+1) ≤ 1/3`.  It is stated without
division as `3 C(N,p+1) m ≤ 3 n C(N,p) + C(N,p) C(N,p+1)` (`rounding_on`).

Filling with disjoint copies of complete families gives the same bound for `minShadow` and every
`n` (`rounding`), and the case `N = p + 1` gives `minShadow (p+1) n ≤ (p+1) n`.
-/

namespace BellSkandera

open Finset
open scoped FinsetFamily

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

lemma minShadowOn_le_choose {N h n : ℕ} (hn : n ≤ N.choose (h + 1)) :
    minShadowOn N (h + 1) n ≤ N.choose h := by
  obtain ⟨A, hA, rfl, h2⟩ := exists_minShadowOn hn
  rw [← h2]
  refine (card_le_card ((shadow_monotone hA).trans (shadow_powersetCard_subset h _))).trans ?_
  rw [card_powersetCard, card_range]

/-- `n` facets of a simplex on `p + 1` vertices have at most `n p - C(n, 2)` ridges. -/
lemma minShadowOn_facets (p : ℕ) :
    ∀ n ≤ p + 1, minShadowOn (p + 1) p n + n * (n - 1) / 2 ≤ n * p := by
  induction p with
  | zero =>
    intro n hn
    interval_cases n
    · simp only [zero_mul, Nat.zero_div, add_zero, nonpos_iff_eq_zero]
      have := minShadowOn_le (N := 1) (h := 0) (A := ∅) (empty_subset _)
      simpa using this
    · simp only [zero_add, Nat.sub_self, mul_zero, Nat.zero_div, add_zero, mul_zero,
        nonpos_iff_eq_zero]
      have := minShadowOn_le (N := 1) (h := 0) (A := {∅}) (by simp)
      simpa using this
  | succ p ih =>
    intro n hn
    rcases n with _ | n
    · simp only [zero_mul, Nat.zero_div, add_zero, nonpos_iff_eq_zero]
      have := minShadowOn_le (N := p + 2) (h := p + 1) (A := ∅) (empty_subset _)
      simpa using this
    · have hn' : n ≤ (p + 1).choose p := by rw [Nat.choose_succ_self_right]; omega
      have hcone := minShadowOn_cone (N := p + 1) (h := p) hn'
      rw [Nat.choose_self, Nat.choose_succ_self_right] at hcone
      have hih := ih n (by omega)
      rw [add_comm 1 n] at hcone
      have h2 : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
        rcases n with _ | n
        · simp
        · have : (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * (n + 1 - 1) + 2 * (n + 1) := by
            simp only [Nat.add_sub_cancel]; ring
          rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
      rw [h2]
      have : n * p + (p + 1) + n ≤ (n + 1) * (p + 1) := by ring_nf; omega
      omega

/-- The rounding lemma on `N` vertices (inequality (4) of the written proof). -/
theorem rounding_on : ∀ N p, 2 ≤ p → p + 2 ≤ N → ∀ n ≤ N.choose (p + 1),
    3 * N.choose (p + 1) * minShadowOn N (p + 1) n ≤
      3 * n * N.choose p + N.choose p * N.choose (p + 1) := by
  intro N
  induction N with
  | zero => intro p hp hN; omega
  | succ N ih =>
    intro p hp hN n hn
    by_cases hk : N + 1 = p + 2
    · -- `k = 2`: facets of a simplex on `p + 2` vertices
      have hNp : N = p + 1 := by omega
      subst hNp
      have hn' : n ≤ p + 2 := by rwa [Nat.choose_succ_self_right] at hn
      have hf := minShadowOn_facets (p + 1) n hn'
      rw [Nat.choose_succ_self_right]
      have hU : 2 * (p + 1 + 1).choose p = (p + 2) * (p + 1) := by
        rw [Nat.choose_symm_of_eq_add (show p + 1 + 1 = p + 2 by ring), two_mul_choose_two,
          show p + 1 + 1 - 1 = p + 1 by omega]
      set m := minShadowOn (p + 1 + 1) (p + 1) n
      set U := (p + 1 + 1).choose p
      have h2c : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        apply Nat.mul_div_cancel'
        rcases n with _ | n
        · simp
        · rw [show n + 1 - 1 = n by omega]
          exact (Nat.even_mul_succ_self n).two_dvd |>.trans (by rw [mul_comm])
      -- 2m ≤ 2 n (p+1) - n (n-1)
      have hm2 : 2 * m + n * (n - 1) ≤ 2 * (n * (p + 1)) := by omega
      have hkey : 3 * (p + 2) * (2 * m) ≤ 3 * n * (2 * U) + 2 * U * (p + 2) := by
        rw [hU]
        rcases n with _ | n
        · simp at hm2; rw [hm2]; positivity
        · rw [show n + 1 - 1 = n by omega] at hm2
          have : 3 * (p + 2) * (2 * m) ≤ 3 * (p + 2) * (2 * ((n + 1) * (p + 1)) - (n + 1) * n) := by
            apply Nat.mul_le_mul_left; omega
          refine this.trans ?_
          have hle : (n + 1) * n ≤ 2 * ((n + 1) * (p + 1)) := by nlinarith
          zify [hle]
          nlinarith [sq_nonneg ((2 : ℤ) * (n + 1) - (p + 2)), hn']
      nlinarith
    · -- `k ≥ 3`
      have hNp : p + 2 ≤ N := by omega
      by_cases hsmall : n ≤ N.choose (p + 1)
      · -- the family fits on `N` vertices
        have h1 := minShadowOn_le_of_le (Nat.le_succ N) hsmall
        have h2 := ih p hp hNp n hsmall
        have h3 := minShadowOn_le_choose hsmall
        set m' := minShadowOn N (p + 1) n
        set U' := N.choose p
        set V' := N.choose (p + 1)
        obtain ⟨kk, hkk⟩ : ∃ kk, N - p = kk + 1 := ⟨N - p - 1, by omega⟩
        -- binomial relations
        have hU : (N + 1).choose p * (kk + 2) = U' * (N + 1) := by
          have := Nat.choose_mul_succ_eq N p
          rw [show N + 1 - p = kk + 2 by omega] at this; rw [← this]
        have hV : (N + 1).choose (p + 1) * (kk + 1) = V' * (N + 1) := by
          have := Nat.choose_mul_succ_eq N (p + 1)
          rw [show N + 1 - (p + 1) = kk + 1 by omega] at this; rw [← this]
        have key : 3 * (kk + 2) * V' * m' ≤ 3 * (kk + 1) * n * U' + (N + 1) * U' * V' := by
          have h4 : 3 * V' * m' ≤ 3 * V' * U' := Nat.mul_le_mul_left _ h3
          have h5 : kk + 4 ≤ N + 1 := by omega
          have h6 := Nat.mul_le_mul_right (U' * V') h5
          calc 3 * (kk + 2) * V' * m' = (kk + 1) * (3 * V' * m') + 3 * V' * m' := by ring
            _ ≤ (kk + 1) * (3 * n * U' + U' * V') + 3 * V' * U' :=
                add_le_add (Nat.mul_le_mul_left _ h2) h4
            _ = 3 * (kk + 1) * n * U' + (kk + 4) * (U' * V') := by ring
            _ ≤ 3 * (kk + 1) * n * U' + (N + 1) * (U' * V') := Nat.add_le_add_left h6 _
            _ = _ := by ring
        have hmono : minShadowOn (N + 1) (p + 1) n ≤ m' := h1
        set U := (N + 1).choose p
        set V := (N + 1).choose (p + 1)
        have hpos : 0 < (kk + 2) * (kk + 1) * (N + 1) := by positivity
        have : 3 * V * m' * ((kk + 2) * (kk + 1) * (N + 1)) ≤
            (3 * n * U + U * V) * ((kk + 2) * (kk + 1) * (N + 1)) := by
          have e1 : 3 * V * m' * ((kk + 2) * (kk + 1) * (N + 1)) =
              (3 * (kk + 2) * V' * m') * ((N + 1) * (N + 1)) := by
            rw [show 3 * V * m' * ((kk + 2) * (kk + 1) * (N + 1)) =
              3 * (V * (kk + 1)) * m' * (kk + 2) * (N + 1) by ring, hV]; ring
          have e2 : (3 * n * U + U * V) * ((kk + 2) * (kk + 1) * (N + 1)) =
              (3 * (kk + 1) * n * U' + (N + 1) * U' * V') * ((N + 1) * (N + 1)) := by
            rw [show (3 * n * U + U * V) * ((kk + 2) * (kk + 1) * (N + 1)) =
              (3 * n * (U * (kk + 2)) * (kk + 1) + (U * (kk + 2)) * (V * (kk + 1))) * (N + 1)
              by ring, hU, hV]; ring
          rw [e1, e2]; exact Nat.mul_le_mul_right _ key
        have := Nat.le_of_mul_le_mul_right this hpos
        calc 3 * V * minShadowOn (N + 1) (p + 1) n ≤ 3 * V * m' := Nat.mul_le_mul_left _ hmono
          _ ≤ _ := this
      · -- cone over a family of `p`-sets
        push Not at hsmall
        set m := n - N.choose (p + 1)
        have hm : m ≤ N.choose p := by
          have := Nat.choose_succ_succ' N p; omega
        have hm1 : 1 ≤ m := by omega
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have hcone := minShadowOn_cone (N := N) (h := q + 1) hm
        rw [show N.choose (q + 1 + 1) + m = n by omega] at hcone
        set g := minShadowOn N (q + 1) m
        set U' := N.choose (q + 1)
        set V' := N.choose (q + 1 + 1)
        set W := N.choose q
        set U := (N + 1).choose (q + 1)
        set V := (N + 1).choose (q + 1 + 1)
        obtain ⟨kk, hkk⟩ : ∃ kk, N - (q + 1) = kk + 1 := ⟨N - (q + 1) - 1, by omega⟩
        have hUk : U * (kk + 2) = U' * (N + 1) := by
          have := Nat.choose_mul_succ_eq N (q + 1)
          rw [show N + 1 - (q + 1) = kk + 2 by omega] at this; rw [← this]
        have hUp : U * (q + 1) = W * (N + 1) := by
          have := Nat.add_one_mul_choose_eq N q; rw [mul_comm] at this; rw [← this]
        have hVk : V * (kk + 1) = V' * (N + 1) := by
          have := Nat.choose_mul_succ_eq N (q + 1 + 1)
          rw [show N + 1 - (q + 1 + 1) = kk + 1 by omega] at this; rw [← this]
        have hVp : V * (q + 2) = U' * (N + 1) := by
          have := Nat.add_one_mul_choose_eq N (q + 1); rw [← this]; ring
        have hU'pos : 0 < U' := Nat.choose_pos (by omega)
        have hWpos : 0 < W := Nat.choose_pos (by omega)
        -- the normalized inequality `3 + 3 p y - 3 (p+1) x ≤ N + 1` with `x = m/U'`, `y = g/W`
        have hnorm : (3 : ℝ) * W * U' + 3 * (q + 1) * g * U' ≤
            3 * (q + 2) * m * W + (N + 1) * W * U' := by
          rcases Nat.lt_or_ge 1 q with hq | hq
          · -- `p ≥ 3`: induction at rank `p - 1`
            have hih := ih q (by omega) (by omega) m hm
            have hih' : (3 : ℝ) * U' * g ≤ 3 * m * W + W * U' := by exact_mod_cast hih
            have hN3 : (q : ℝ) + 4 ≤ N + 1 := by
              have : q + 4 ≤ N + 1 := by omega
              exact_mod_cast this
            have hm0 : (0 : ℝ) ≤ m := by positivity
            have hW0 : (0 : ℝ) < W := by exact_mod_cast hWpos
            have hU0 : (0 : ℝ) < U' := by exact_mod_cast hU'pos
            have h1 : (3 : ℝ) * (q + 1) * g * U' ≤ (q + 1) * (3 * m * W + W * U') := by
              have := mul_le_mul_of_nonneg_left hih' (show (0 : ℝ) ≤ q + 1 by positivity)
              linarith
            have h2 : ((q : ℝ) + 4) * (W * U') ≤ (N + 1) * (W * U') :=
              mul_le_mul_of_nonneg_right hN3 (by positivity)
            nlinarith [mul_nonneg hm0 hW0.le]
          · -- `p = 2`: graphs, the shadow is the vertex set
            have hq0 : q = 1 := by omega
            subst hq0
            -- least `h` with `m ≤ C(h, 2)`
            have hex : ∃ h : ℕ, m ≤ h.choose 2 := ⟨N, by simpa using hm⟩
            set h := Nat.find hex with hh
            have hmh : m ≤ h.choose 2 := Nat.find_spec hex
            have hhN : h ≤ N := Nat.find_min' hex (by simpa using hm)
            have hh2 : 2 ≤ h := by
              by_contra hcon
              push Not at hcon
              interval_cases h <;> simp at hmh <;> omega
            have hmlow : (h - 1).choose 2 < m := by
              have := Nat.find_min hex (show h - 1 < h by omega)
              omega
            have hgh : g ≤ h := by
              have h1 := minShadowOn_le_of_le hhN (h := 1 + 1) hmh
              have h2 := minShadowOn_le_choose (N := h) (h := 1) hmh
              simp only [Nat.choose_one_right] at h2
              exact h1.trans h2
            have hWN : W = N := by simp [W]
            have hU'N : 2 * U' = N * (N - 1) := two_mul_choose_two N
            have hml : 2 * (h - 1).choose 2 = (h - 1) * (h - 1 - 1) := two_mul_choose_two (h - 1)
            clear_value h
            obtain ⟨t, rfl⟩ : ∃ t, h = t + 2 := ⟨h - 2, by omega⟩
            obtain ⟨M, rfl⟩ : ∃ M, N = M + 4 := ⟨N - 4, by omega⟩
            rw [show t + 2 - 1 - 1 = t by omega, show t + 2 - 1 = t + 1 by omega] at hml
            rw [show t + 2 - 1 = t + 1 by omega] at hmlow
            rw [show M + 4 - 1 = M + 3 by omega] at hU'N
            rw [hWN]
            have hml' : (2 : ℝ) * m ≥ (t + 1) * t + 2 := by
              have : 2 * m ≥ (t + 1) * t + 2 := by linarith
              exact_mod_cast this
            have hU'' : (2 : ℝ) * U' = (M + 4) * (M + 3) := by exact_mod_cast hU'N
            have hg' : (g : ℝ) ≤ t + 2 := by exact_mod_cast hgh
            have htN : (t : ℝ) + 2 ≤ M + 4 := by exact_mod_cast hhN
            have hU0 : (0 : ℝ) ≤ U' := by positivity
            have hM0 : (0 : ℝ) ≤ M := by positivity
            have ht0 : (0 : ℝ) ≤ t := by positivity
            have hgU : (g : ℝ) * U' ≤ (t + 2) * U' := mul_le_mul_of_nonneg_right hg' hU0
            have hpoly : 6 * ((t : ℝ) + 2) * (M + 3) ≤
                9 * ((t + 1) * t) + 18 + (M + 2) * (M + 4) * (M + 3) := by
              nlinarith [sq_nonneg ((6 : ℝ) * (M + 4) + 21 - 18 * (t + 2)), mul_nonneg hM0 ht0,
                sq_nonneg (M : ℝ), mul_nonneg hM0 (sq_nonneg (M : ℝ))]
            push_cast
            -- multiply out with `2 U' = N (N - 1)`
            have e1 : (3 : ℝ) * (M + 4) * U' + 3 * (1 + 1) * g * U' ≤
                3 * (M + 4) * U' + 6 * (t + 2) * U' := by linarith
            have e2 : (3 : ℝ) * (M + 4) * U' + 6 * (t + 2) * U' =
                ((M + 4) * (M + 3)) * (3 * (M + 4) + 6 * (t + 2)) / 2 := by
              rw [← hU'']; ring
            have e3 : (3 : ℝ) * (1 + 2) * m * (M + 4) + (M + 4 + 1) * (M + 4) * U' =
                9 * m * (M + 4) + (M + 4 + 1) * (M + 4) * ((M + 4) * (M + 3)) / 2 := by
              rw [← hU'']; ring
            rw [e3]
            refine e1.trans (e2 ▸ ?_)
            nlinarith [mul_le_mul_of_nonneg_left hml' (show (0 : ℝ) ≤ M + 4 by positivity),
              mul_le_mul_of_nonneg_left hpoly (show (0 : ℝ) ≤ M + 4 by positivity)]
        -- translate back
        have hUk' : (U : ℝ) * (kk + 2) = U' * (N + 1) := by exact_mod_cast hUk
        have hUp' : (U : ℝ) * (q + 1) = W * (N + 1) := by exact_mod_cast hUp
        have hVk' : (V : ℝ) * (kk + 1) = V' * (N + 1) := by exact_mod_cast hVk
        have hVp' : (V : ℝ) * (q + 2) = U' * (N + 1) := by exact_mod_cast hVp
        have hkkN : (kk : ℝ) + 2 + (q + 1) = N + 1 := by
          have : kk + 2 + (q + 1) = N + 1 := by omega
          exact_mod_cast this
        have hUpos : (0 : ℝ) < U := by exact_mod_cast (Nat.choose_pos (by omega) : 0 < U)
        have hVpos : (0 : ℝ) < V := by exact_mod_cast (Nat.choose_pos (by omega) : 0 < V)
        have hW0 : (0 : ℝ) < W := by exact_mod_cast hWpos
        have hU0 : (0 : ℝ) < U' := by exact_mod_cast hU'pos
        have hnm : (n : ℝ) = V' + m := by
          have : n = V' + m := by omega
          exact_mod_cast this
        -- target in normalized form
        have target : (3 : ℝ) * V * (U' + g) ≤ 3 * n * U + U * V := by
          -- multiply by `(N+1) W U'`
          have hfac : (0 : ℝ) < (N + 1) * W * U' := by positivity
          have expand : ((3 : ℝ) * n * U + U * V - 3 * V * (U' + g)) * ((N + 1) * W * U') =
              U * V * (3 * (q + 2) * m * W + (N + 1) * W * U' - 3 * W * U' -
                3 * (q + 1) * g * U') := by
            rw [hnm]
            linear_combination (3 * V * W * U') * hUk' + (3 * V * g * U') * hUp' -
              (3 * U * W * U') * hVk' - (3 * m * U * W) * hVp'
          have : 0 ≤ ((3 : ℝ) * n * U + U * V - 3 * V * (U' + g)) * ((N + 1) * W * U') := by
            rw [expand]; apply mul_nonneg (by positivity); linarith
          have := nonneg_of_mul_nonneg_left this hfac
          linarith
        have target' : 3 * V * (U' + g) ≤ 3 * n * U + U * V := by exact_mod_cast target
        calc 3 * V * minShadowOn (N + 1) (q + 1 + 1) n ≤ 3 * V * (U' + g) :=
              Nat.mul_le_mul_left _ hcone
          _ ≤ _ := target'

/-- The rounding lemma for arbitrary family sizes: fill with disjoint complete families on `N`
vertices and round the remainder with `rounding_on`. -/
theorem rounding {N p : ℕ} (hp : 2 ≤ p) (hN : p + 2 ≤ N) (n : ℕ) :
    3 * N.choose (p + 1) * minShadow (p + 1) n ≤
      3 * n * N.choose p + N.choose p * N.choose (p + 1) := by
  set V := N.choose (p + 1)
  set U := N.choose p
  have hV : 0 < V := Nat.choose_pos (by omega)
  have hdiv := Nat.div_add_mod n V
  set t := n / V
  set r := n % V
  have hr : r < V := Nat.mod_lt _ hV
  have h1 : minShadow (p + 1) n ≤ t * U + minShadowOn N (p + 1) r := by
    calc minShadow (p + 1) n = minShadow (p + 1) (t * V + r) := by rw [mul_comm, hdiv]
      _ ≤ minShadow (p + 1) (t * V) + minShadow (p + 1) r := minShadow_add (by omega) _ _
      _ ≤ t * minShadow (p + 1) V + minShadowOn N (p + 1) r := by
          gcongr
          · exact minShadow_mul (by omega) t V
          · exact minShadow_le_minShadowOn hr.le
      _ ≤ t * U + minShadowOn N (p + 1) r := by
          gcongr
          exact (minShadow_le_minShadowOn le_rfl).trans (minShadowOn_complete N p)
  have h2 := rounding_on N p hp hN r hr.le
  calc 3 * V * minShadow (p + 1) n ≤ 3 * V * (t * U + minShadowOn N (p + 1) r) :=
        Nat.mul_le_mul_left _ h1
    _ = 3 * V * t * U + 3 * V * minShadowOn N (p + 1) r := by ring
    _ ≤ 3 * V * t * U + (3 * r * U + U * V) := Nat.add_le_add_left h2 _
    _ = 3 * (V * t + r) * U + U * V := by ring
    _ = 3 * n * U + U * V := by rw [hdiv]

/-- Disjoint simplices: `minShadow (p+1) n ≤ (p+1) n`. -/
theorem minShadow_le_mul (p n : ℕ) : minShadow (p + 1) n ≤ (p + 1) * n := by
  have h1 : minShadow (p + 1) 1 ≤ p + 1 := by
    have := (minShadow_le_minShadowOn (N := p + 1) (h := p + 1) (n := 1) (by simp)).trans
      (by simpa using minShadowOn_complete (p + 1) p)
    simpa using this
  have := minShadow_mul (h := p + 1) (by omega) n 1
  rw [mul_one] at this
  calc minShadow (p + 1) n ≤ n * minShadow (p + 1) 1 := this
    _ ≤ n * (p + 1) := Nat.mul_le_mul_left _ h1
    _ = (p + 1) * n := by ring

end BellSkandera
