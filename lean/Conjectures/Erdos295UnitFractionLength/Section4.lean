import Conjectures.Erdos295UnitFractionLength.Reduction

/-!
# Section 4: the first two lengths

* `dyadic_short_bound`: assuming `Theorem2`, `Bound9` and `Bound10`, for `θ₀ < θ < 1/2` the
  starts `N ∈ [X, 2X)` with `k(N) ≤ h(N) + 1` number `O(X^θ)`.
* `theorem1_of_bounds`: `Theorem2 → Bound9 → Bound10 → Theorem1`.
-/

namespace Erdos295UnitFractionLength

open Finset Real Filter Asymptotics

/-- A chosen representing set of size `k(N)`. -/
noncomputable def repOf (N : ℕ) : Finset ℕ :=
  if hN : 1 ≤ N then Classical.choose (k_spec hN) else ∅

lemma repOf_spec {N : ℕ} (hN : 1 ≤ N) : IsRep N (repOf N) ∧ (repOf N).card = k N := by
  simp only [repOf, hN, ↓reduceDIte]; exact Classical.choose_spec (k_spec hN)

lemma shortRep_of_short {X : ℝ} (hX : Real.exp 2 ≤ X) {N : ℕ} (hN : 1 ≤ N)
    (hk : k N ≤ h N + 1) : ShortRep 1 X N (repOf N) := by
  obtain ⟨hR, hc⟩ := repOf_spec hN
  refine ⟨hR, ?_⟩
  have hlog : 2 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 2) hX)]; exact hX
  have hu := h_upper hN
  have : ((repOf N).card : ℝ) ≤ h N + 1 := by rw [hc]; exact_mod_cast hk
  linarith

/-- A representing set with at most one term above `N²` and `H(s(B)) ≥ γX > 0` has exactly one
tail term `y`, with `s(B) = 1 - 1/y` and `1/y ≤ e^{-γX}`. -/
lemma one_tail_small {γ X : ℝ} {N : ℕ} {D : Finset ℕ} (hD : IsRep N D)
    (htail : (tail N D).card ≤ 1) (h9 : γ * X ≤ logDen (recip (core N D))) (hγX : 0 < γ * X) :
    ∃ y : ℕ, 0 < y ∧ recip (core N D) = 1 - 1 / y ∧ (1 : ℝ) / y ≤ Real.exp (-(γ * X)) := by
  have hsum := recip_core_add_tail N D
  rw [hD.2] at hsum
  rcases Nat.lt_or_ge (tail N D).card 1 with h0 | h1
  · have : tail N D = ∅ := card_eq_zero.1 (by omega)
    have he : recip (∅ : Finset ℕ) = 0 := by simp [recip]
    rw [this, he, add_zero] at hsum
    have : recip (core N D) = 1 := hsum
    rw [this] at h9
    have h0 : logDen 1 = 0 := by simp [logDen]
    linarith
  · obtain ⟨y, hy⟩ := card_eq_one.1 (le_antisymm htail h1)
    have hymem : y ∈ tail N D := by rw [hy]; exact mem_singleton_self y
    simp only [tail, mem_filter] at hymem
    have hy0 : 0 < y := lt_of_le_of_lt (Nat.zero_le _) hymem.2
    have hrt : recip (tail N D) = 1 / (y : ℚ) := by rw [hy]; simp [recip]
    have hcore : recip (core N D) = 1 - 1 / y := by linarith
    refine ⟨y, hy0, hcore, ?_⟩
    rw [hcore, logDen_one_sub, logDen, one_div, Rat.inv_natCast_den_of_pos hy0] at h9
    have hyR : (0 : ℝ) < y := by exact_mod_cast hy0
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (Real.exp_pos _)
    calc Real.exp (γ * X) ≤ Real.exp (Real.log y) := Real.exp_le_exp.2 h9
      _ = y := Real.exp_log hyR

/-- **Section 4, dyadic form.** Assume Theorem 2, (9) and (10). For `θ₀ < θ < 1/2` there are
`C, X₀` with `#{N ∈ [X, 2X) : k(N) ≤ h(N) + 1} ≤ C X^θ` for `X ≥ X₀`. -/
theorem dyadic_short_bound (h2 : Theorem2) (h9 : Bound9) (h10 : Bound10) {θ : ℝ}
    (hθ0 : theta0 < θ) (hθ1 : θ < 1 / 2) :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (({N ∈ dyadic X | k N ≤ h N + 1}).card : ℝ) ≤ C * X ^ θ := by
  have hθpos : 0 < θ := lt_trans (by have := theta0_gt; linarith) hθ0
  obtain ⟨γ, hγ, h9'⟩ := h9
  obtain ⟨X9, hX9⟩ := h9' 1 one_pos
  obtain ⟨C0, X10, hX10⟩ := h10 1 one_pos
  obtain ⟨c, δ, hc, hδ, X2, hX2⟩ := h2 1 one_pos θ hθ0 hθ1
  obtain ⟨ce, hce, hce'⟩ := e_approx_lower
  set C1 := max C0 1 with hC1def
  have hC1 : 0 < C1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC0C1 : C0 ≤ C1 := le_max_left _ _
  set u := min 1 (γ / (9 * C1)) with hudef
  have hu : 0 < u := lt_min one_pos (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : u ≤ γ / (9 * C1) := min_le_right _ _
  set δ' := min δ (u ^ 2) with hδ'def
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'u : δ' ≤ u ^ 2 := min_le_right _ _
  have hsq : Real.sqrt δ' ≤ u := by
    have := Real.sqrt_le_sqrt hδ'u; rwa [Real.sqrt_sq hu.le] at this
  have hkey : C1 * (δ' + 2 * Real.sqrt δ') ≤ γ / 3 := by
    have huu : u ^ 2 ≤ u := by nlinarith
    have h1 : δ' + 2 * Real.sqrt δ' ≤ 3 * u := by linarith
    have h2 : C1 * (3 * u) ≤ γ / 3 := by
      have := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ 3 * C1)
      have e : 3 * C1 * (γ / (9 * C1)) = γ / 3 := by field_simp; ring
      have e2 : C1 * (3 * u) = 3 * C1 * u := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 hC1.le
    linarith
  have hlo := isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨XH, hXH⟩ := eventually_atTop.1 (hlo.bound (show 0 < γ / (3 * C1) by positivity))
  set J : ℕ := ⌊1 / δ'⌋₊ + 1 with hJ
  set X₀ := max (max X9 X10) (max X2 (max XH (Real.exp 2))) with hX₀def
  have he2 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
  refine ⟨72 / (ce * θ) + 1 + 2 * J, X₀, by positivity, ?_, ?_⟩
  · have : Real.exp 2 ≤ X₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))
    linarith
  intro X hX
  have hX9' : X9 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX10' : X10 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX2' : X2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXH' : XH ≤ X := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hXe : Real.exp 2 ≤ X := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX3 : (3 : ℝ) ≤ X := le_trans he2 hXe
  have hX0 : (0 : ℝ) < X := by linarith
  -- `H_* ≤ γX/(3 C₁)`
  have hHs : Real.sqrt X * Real.log X ^ (3 / 2 : ℝ) ≤ γ / (3 * C1) * X := by
    have h := hXH X hXH'
    have hl0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h
    have hs : Real.sqrt X * X ^ (1 / 2 : ℝ) = X := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0]; norm_num
    have := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg X)
    calc Real.sqrt X * Real.log X ^ (3 / 2 : ℝ) ≤ Real.sqrt X * (γ / (3 * C1) * X ^ (1 / 2 : ℝ)) :=
          this
      _ = γ / (3 * C1) * (Real.sqrt X * X ^ (1 / 2 : ℝ)) := by ring
      _ = γ / (3 * C1) * X := by rw [hs]
  have hHs0 : 0 ≤ Real.sqrt X * Real.log X ^ (3 / 2 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hXθ1 : (1 : ℝ) ≤ X ^ θ := Real.one_le_rpow (by linarith) hθpos.le
  set T := {N ∈ dyadic X | k N ≤ h N + 1} with hT
  have hTmem : ∀ N ∈ T, X ≤ N ∧ (N : ℝ) < 2 * X ∧ 1 ≤ N ∧ k N ≤ h N + 1 := by
    intro N hN
    rw [hT, mem_filter, mem_dyadic] at hN
    refine ⟨hN.1.1, hN.1.2, ?_, hN.2⟩
    have : (1 : ℝ) ≤ N := by linarith [hN.1.1]
    exact_mod_cast this
  have hSR : ∀ N ∈ T, ShortRep 1 X N (repOf N) := fun N hN =>
    shortRep_of_short hXe (hTmem N hN).2.2.1 (hTmem N hN).2.2.2
  set SA := {N ∈ T | 2 ≤ (tail N (repOf N)).card} with hSA
  set SB := {N ∈ T | ¬ 2 ≤ (tail N (repOf N)).card} with hSB
  have hsplit : T.card = SA.card + SB.card := (card_filter_add_card_filter_not _).symm
  /- The starts with two tail terms are spaced by `≫ X / log X`. -/
  have hl2X : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  set s := ce * X / (36 * Real.log (2 * X)) with hs
  have hspos : 0 < s := by positivity
  have hnear : ∀ N ∈ SA, |(2 * ((N + h N : ℕ) : ℝ) - 3) - Real.exp 1 * (2 * N - 1)| ≤ 36 / X := by
    intro N hN
    rw [hSA, mem_filter] at hN
    obtain ⟨hX1, -, hN1, hk⟩ := hTmem N hN.1
    have hN2 : 2 ≤ N := by
      have : (2 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    obtain ⟨hR, hc⟩ := repOf_spec hN1
    have := near_e_of_two_tails hN2 hR (by rw [hc]; exact hk) hN.2
    refine this.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hX0 hX1
  have hspaced : ∀ a ∈ SA, ∀ b ∈ SA, a < b → s ≤ (b : ℝ) - a := by
    intro a ha b hb hab
    have hna := hnear a ha
    have hnb := hnear b hb
    have hamem := hTmem a (mem_filter.1 ha).1
    have hbmem := hTmem b (mem_filter.1 hb).1
    set d := b - a with hd
    have hd1 : 1 ≤ d := by omega
    have hdR : (d : ℝ) = b - a := by rw [hd, Nat.cast_sub hab.le]
    set P : ℤ := ((b + h b : ℕ) : ℤ) - ((a + h a : ℕ) : ℤ) with hP
    have hdiff : |(d : ℝ) * Real.exp 1 - P| ≤ 36 / X := by
      have e : (d : ℝ) * Real.exp 1 - P =
          (((2 * ((a + h a : ℕ) : ℝ) - 3) - Real.exp 1 * (2 * a - 1)) -
            ((2 * ((b + h b : ℕ) : ℝ) - 3) - Real.exp 1 * (2 * b - 1))) / 2 := by
        rw [hdR, hP]; push_cast; ring
      rw [e, abs_div, abs_two]
      have := abs_sub _ _ |>.trans (add_le_add hna hnb)
      linarith
    have he := hce' d hd1 P
    have hdX : (d : ℝ) ≤ X := by rw [hdR]; linarith [hamem.1, hbmem.2.1]
    have hl2d : Real.log (2 * d) ≤ Real.log (2 * X) :=
      Real.log_le_log (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
                          linarith) (by linarith)
    have hl2d0 : 0 < Real.log (2 * d) := Real.log_pos (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
                                                          linarith)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have h1 : ce / (d * Real.log (2 * d)) ≤ 36 / X := he.trans hdiff
    rw [div_le_div_iff₀ (by positivity) hX0] at h1
    rw [← hdR, hs, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hl2d hdpos.le
    linarith
  have hSAcard : (SA.card : ℝ) ≤ (72 / (ce * θ) + 1) * X ^ θ := by
    have h := card_mul_le_of_spaced hspos SA X (2 * X) (by linarith) hspaced
      (fun N hN => (hTmem N (mem_filter.1 hN).1).1)
      (fun N hN => (hTmem N (mem_filter.1 hN).1).2.1.le)
    have h1 : (SA.card : ℝ) ≤ 36 * Real.log (2 * X) / ce + 1 := by
      have : (SA.card : ℝ) * s ≤ (36 * Real.log (2 * X) / ce + 1) * s := by
        have e : (36 * Real.log (2 * X) / ce + 1) * s = X + s := by
          rw [hs]; field_simp
        rw [e]; linarith
      exact le_of_mul_le_mul_right this hspos
    have h2 : Real.log (2 * X) ≤ 2 * X ^ θ / θ := by
      have := Real.log_le_rpow_div (x := 2 * X) (by linarith) hθpos
      have h3 : (2 * X) ^ θ ≤ 2 * X ^ θ := by
        rw [Real.mul_rpow (by norm_num) hX0.le]
        have : (2 : ℝ) ^ θ ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show θ ≤ 1 by linarith)
          simpa using this
        have := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hX0.le θ)
        linarith
      calc Real.log (2 * X) ≤ (2 * X) ^ θ / θ := this
        _ ≤ 2 * X ^ θ / θ := div_le_div_of_nonneg_right h3 hθpos.le
    have h4 : 36 * Real.log (2 * X) / ce ≤ 72 / (ce * θ) * X ^ θ := by
      rw [div_le_iff₀ hce]
      have e : 72 / (ce * θ) * X ^ θ * ce = 36 * (2 * X ^ θ / θ) := by field_simp; ring
      rw [e]; linarith
    have e5 : (72 / (ce * θ) + 1) * X ^ θ = 72 / (ce * θ) * X ^ θ + X ^ θ := by ring
    linarith
  /- The starts with one tail term: two of them at distance at most `δ'X` are closer
  than `X^θ`. -/
  have hone : ∀ N ∈ SB, ∃ y : ℕ, 0 < y ∧ recip (core N (repOf N)) = 1 - 1 / y ∧
      (1 : ℝ) / y ≤ Real.exp (-(γ * X)) := by
    intro N hN
    rw [hSB, mem_filter] at hN
    obtain ⟨hX1, hX2N, hN1, hk⟩ := hTmem N hN.1
    exact one_tail_small (repOf_spec hN1).1 (by omega)
      (hX9 X hX9' N hX1 hX2N _ (hSR N hN.1)) (by positivity)
  have hpair : ∀ a ∈ SB, ∀ b ∈ SB, a < b → (b : ℝ) - a < δ' * X → (b : ℝ) - a < X ^ θ := by
    intro a ha b hb hab hclose
    have haT := (mem_filter.1 ha).1
    have hbT := (mem_filter.1 hb).1
    obtain ⟨ya, hya, hca, hya'⟩ := hone a ha
    obtain ⟨yb, hyb, hcb, hyb'⟩ := hone b hb
    set d := b - a with hd
    have hdR : (d : ℝ) = b - a := by rw [hd, Nat.cast_sub hab.le]
    have hbd : a + d = b := by omega
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hdpos : (0 : ℝ) < d := by rw [hdR]; linarith
    have hdX : (d : ℝ) ≤ X := by
      rw [hdR]; linarith [(hTmem a haT).1, (hTmem b hbT).2.1]
    have hsrb : ShortRep 1 X (a + d) (repOf (a + d)) := by rw [hbd]; exact hSR b hbT
    set q := recip (core a (repOf a)) - recip (core (a + d) (repOf (a + d))) with hq
    have hq' : q = 1 / (yb : ℚ) - 1 / ya := by rw [hq, hbd, hca, hcb]; ring
    -- `|q| ≤ e^{-γX}`
    have hqabs : |(q : ℝ)| ≤ Real.exp (-(γ * X)) := by
      rw [hq']; push_cast
      have h0a : (0 : ℝ) ≤ 1 / (ya : ℝ) := by positivity
      have h0b : (0 : ℝ) ≤ 1 / (yb : ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith
    -- the height bound (10)
    have h10b := hX10 X hX10' a d (hTmem a haT).1 (by rw [hbd]; exact (hTmem b hbT).2.1)
      (repOf a) (repOf (a + d)) (hSR a haT) hsrb
    have hF0 : 0 < F X d := F_pos hdpos hdX
    have hFle : F X d ≤ (δ' + 2 * Real.sqrt δ') * X := by
      have h1 := F_le hdpos hdX
      have h2 : Real.sqrt (d * X) ≤ Real.sqrt δ' * X := by
        rw [show Real.sqrt δ' * X = Real.sqrt (δ' * (X * X)) by
          rw [Real.sqrt_mul hδ'.le, Real.sqrt_mul_self hX0.le]]
        have hdδ : (d : ℝ) ≤ δ' * X := by rw [hdR]; linarith
        apply Real.sqrt_le_sqrt
        have := mul_le_mul_of_nonneg_right hdδ hX0.le
        linarith [show δ' * X * X = δ' * (X * X) by ring]
      have hdδ : (d : ℝ) ≤ δ' * X := by rw [hdR]; linarith
      have e : (δ' + 2 * Real.sqrt δ') * X = δ' * X + 2 * (Real.sqrt δ' * X) := by ring
      linarith
    have hH : logDen q ≤ 2 * γ * X / 3 := by
      refine h10b.trans ?_
      have h1 : C0 * (F X d + Real.sqrt X * Real.log X ^ (3 / 2 : ℝ)) ≤
          C1 * (F X d + Real.sqrt X * Real.log X ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hC0C1 (by linarith)
      have h2 : C1 * F X d ≤ γ / 3 * X := by
        calc C1 * F X d ≤ C1 * ((δ' + 2 * Real.sqrt δ') * X) :=
              mul_le_mul_of_nonneg_left hFle hC1.le
          _ = C1 * (δ' + 2 * Real.sqrt δ') * X := by ring
          _ ≤ γ / 3 * X := mul_le_mul_of_nonneg_right hkey hX0.le
      have h3 : C1 * (Real.sqrt X * Real.log X ^ (3 / 2 : ℝ)) ≤ γ / 3 * X := by
        calc C1 * (Real.sqrt X * Real.log X ^ (3 / 2 : ℝ)) ≤ C1 * (γ / (3 * C1) * X) :=
              mul_le_mul_of_nonneg_left hHs hC1.le
          _ = γ / 3 * X := by field_simp
      have e : C1 * (F X d + Real.sqrt X * Real.log X ^ (3 / 2 : ℝ)) =
          C1 * F X d + C1 * (Real.sqrt X * Real.log X ^ (3 / 2 : ℝ)) := by ring
      linarith
    have hq0 : q = 0 := by
      apply eq_zero_of_logDen_le hH
      refine lt_of_le_of_lt hqabs (Real.exp_lt_exp.2 ?_)
      have : 0 < γ * X := by positivity
      linarith
    by_contra hfar
    push Not at hfar
    have h2b := hX2 X hX2' a d (hTmem a haT).1 (by rw [hbd]; exact (hTmem b hbT).2.1)
      (by rw [hdR]; exact hfar) (by
        rw [hdR]; have := mul_le_mul_of_nonneg_right hδ'δ hX0.le; linarith) (repOf a) (repOf (a + d)) (hSR a haT)
      hsrb
    rw [← hq, hq0] at h2b
    have h0 : logDen 0 = 0 := by simp [logDen]
    rw [h0] at h2b
    have := mul_pos hc hF0
    linarith
  have hSBcard : (SB.card : ℝ) ≤ 2 * J * X ^ θ := by
    set ℓ := δ' * X with hℓ
    have hℓ0 : 0 < ℓ := by positivity
    let j : ℕ → ℕ := fun N => ⌊((N : ℝ) - X) / ℓ⌋₊
    have hmaps : (SB : Set ℕ).MapsTo j (range J) := by
      intro N hN
      have hN' := hTmem N (mem_filter.1 hN).1
      simp only [coe_range, Set.mem_Iio, j, hJ]
      have h1 : ((N : ℝ) - X) / ℓ ≤ 1 / δ' := by
        rw [div_le_div_iff₀ hℓ0 hδ', hℓ]; nlinarith [hN'.2.1]
      have := Nat.floor_le_floor h1
      omega
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    have hfib : ∀ i ∈ range J, (({N ∈ SB | j N = i}).card : ℝ) ≤ X ^ θ + 1 := by
      intro i _
      apply card_le_of_close (by positivity)
      intro a ha b hb hab
      rw [mem_filter] at ha hb
      have haX := (hTmem a (mem_filter.1 ha.1).1).1
      have hbX := (hTmem b (mem_filter.1 hb.1).1).1
      have hxa : 0 ≤ ((a : ℝ) - X) / ℓ := div_nonneg (by linarith) hℓ0.le
      have hxb : 0 ≤ ((b : ℝ) - X) / ℓ := div_nonneg (by linarith) hℓ0.le
      have hfa := (Nat.floor_eq_iff hxa).1 ha.2
      have hfb := (Nat.floor_eq_iff hxb).1 hb.2
      have hlt : ((b : ℝ) - X) / ℓ - ((a : ℝ) - X) / ℓ < 1 := by linarith [hfa.1, hfb.2]
      have hclose : (b : ℝ) - a < δ' * X := by
        rw [← sub_div, div_lt_one hℓ0] at hlt; linarith
      exact hpair a ha.1 b hb.1 hab hclose
    calc ∑ i ∈ range J, (({N ∈ SB | j N = i}).card : ℝ) ≤ ∑ i ∈ range J, (X ^ θ + 1) :=
          sum_le_sum hfib
      _ = J * (X ^ θ + 1) := by simp; ring
      _ ≤ 2 * J * X ^ θ := by
        have := mul_le_mul_of_nonneg_left hXθ1 (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
        linarith
  have : (T.card : ℝ) = SA.card + SB.card := by exact_mod_cast hsplit
  rw [this]
  have e : (72 / (ce * θ) + 1 + 2 * J) * X ^ θ = (72 / (ce * θ) + 1) * X ^ θ + 2 * J * X ^ θ := by
    ring
  linarith

/-- **Theorem 1, conditional.** Theorem 2 and the bounds (9) and (10) imply Theorem 1:
for every `θ > θ₀`, `#{N ≤ X : k(N) ≤ h(N) + 1} ≪_θ X^θ`. -/
theorem theorem1_of_bounds (h2 : Theorem2) (h9 : Bound9) (h10 : Bound10) : Theorem1 := by
  intro θ hθ
  have ht0 := theta0_gt
  set θ' := (theta0 + min θ (1 / 2)) / 2 with hθ'
  have hmin1 : theta0 < min θ (1 / 2) := lt_min hθ (by
    have h7 : (5 / 2 : ℝ) < Real.sqrt 7 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold theta0; linarith)
  have h1 : theta0 < θ' := by rw [hθ']; linarith
  have h2' : θ' < 1 / 2 := by rw [hθ']; linarith [min_le_right θ (1 / 2)]
  have h3 : θ' ≤ θ := by rw [hθ']; linarith [min_le_left θ (1 / 2)]
  have hpos : 0 < θ' := by linarith
  obtain ⟨C, X₀, hC, hX₀, hb⟩ := dyadic_short_bound h2 h9 h10 h1 h2'
  obtain ⟨K, hK, hK'⟩ := count_of_dyadic (P := fun N => k N ≤ h N + 1) hpos hX₀ hC hb
  refine ⟨K, fun X hX => ?_⟩
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  refine (hK' X hX).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXR h3) hK

end Erdos295UnitFractionLength
