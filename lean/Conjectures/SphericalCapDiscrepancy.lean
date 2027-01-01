import Conjectures.SphericalCapDiscrepancy.Area
import Conjectures.SphericalCapDiscrepancy.Identities
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Sharp cap discrepancy for near-minimisers of the spherical distance product

For `n` points on the unit sphere of `ℝ³` let `P(X)` be the largest product of the
distances from a variable point to them and `A_n` the smallest value of `P(X)`.
The supremum `𝒟_n(b)` of the cap discrepancy over tuples with `P(X) ≤ e^b A_n` is
`(3 b n² / 2)^{1/3} + O(√n)`, uniformly for bounded `b ≥ 0`.

This file holds the upper bounds (21), (22), the matching configurations, the theorem
and its consequences.  The definitions are in `SphericalCapDiscrepancy/Basic.lean`,
the proof that the closed cap `|y - u|² ≤ 4x` has normalised area `x` is in
`SphericalCapDiscrepancy/Area.lean`, and further displays of the written proof are in
`SphericalCapDiscrepancy/Identities.lean`.  Numbers in parentheses are those of the
written proof.
-/

namespace SphericalCapDiscrepancy

open Real Set MeasureTheory intervalIntegral Filter Topology

variable {n : ℕ}

/-! ### Caps -/

/-- The signed excess of the number of points in the cap of area `x` about `u`. -/
noncomputable def excess (X : Fin n → S2) (u : S2) (x : ℝ) : ℝ := capCount X u x - n * x

lemma capCount_le (X : Fin n → S2) (u : S2) (x : ℝ) : capCount X u x ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

lemma abs_excess_le (X : Fin n → S2) (u : S2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |excess X u x| ≤ n := by
  have a : (capCount X u x : ℝ) ≤ n := by exact_mod_cast capCount_le X u x
  have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) hx.2
  have c := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.1
  have d := Nat.cast_nonneg (α := ℝ) (capCount X u x)
  unfold excess
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma bddAbove_disc (X : Fin n → S2) : BddAbove {d | ∃ u : S2, ∃ x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧
    d = |(capCount X u x : ℝ) - n * x|} := by
  refine ⟨n, ?_⟩
  rintro d ⟨u, x, hx, rfl⟩
  exact abs_excess_le X u hx

lemma abs_excess_le_disc (X : Fin n → S2) (u : S2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |excess X u x| ≤ disc X :=
  le_csSup (bddAbove_disc X) ⟨u, x, hx, rfl⟩

lemma disc_le {X : Fin n → S2} {E : ℝ}
    (h : ∀ u : S2, ∀ x ∈ Icc (0 : ℝ) 1, |excess X u x| ≤ E) : disc X ≤ E := by
  refine csSup_le ⟨_, south, 0, left_mem_Icc.2 zero_le_one, rfl⟩ ?_
  rintro d ⟨u, x, hx, rfl⟩
  exact h u x hx

/-- A deficit of a closed cap is at most the excess of a closed cap about the antipode. -/
lemma neg_excess_le {X : Fin n → S2} {E : ℝ} (E0 : 0 ≤ E)
    (h : ∀ u : S2, ∀ x ∈ Icc (0 : ℝ) 1, excess X u x ≤ E) (u : S2) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : -excess X u x ≤ E := by
  rcases hx.2.eq_or_lt with x1 | x1
  · have all : capCount X u x = n := by
      rw [capCount_eq, Finset.filter_true_of_mem (fun i _ => by rw [x1]; exact height_le_one _ _),
        Finset.card_fin]
    unfold excess
    rw [all, x1]
    linarith
  set v : S2 := ⟨-(u : E3), by simp⟩ with hv
  have anti : ∀ y : S2, height u y + height v y = 1 := by
    intro y
    have a := parallelogram_law_with_norm ℝ (y : E3) (u : E3)
    have ny : ‖(y : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have nu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    unfold height
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hv]
    simp only [sub_neg_eq_add]
    rw [ny, nu] at a
    linear_combination a / 4
  -- the points outside the cap stay away from its boundary
  obtain ⟨ε, ε0, εx, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 - x ∧
      ∀ i, x < height u (X i) → x + ε ≤ height u (X i) := by
    set s := (Finset.univ.image fun i => height u (X i) - x).filter (fun d => 0 < d) with hs
    set t := insert (1 - x) s with ht
    have tne : t.Nonempty := Finset.insert_nonempty _ _
    refine ⟨t.min' tne, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun i hi => ?_⟩
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · linarith
      · exact (Finset.mem_filter.1 hy).2
    · have : height u (X i) - x ∈ t := Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), by linarith⟩)
      linarith [Finset.min'_le _ _ this]
  have y1 : 1 - x - ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
  have count : n ≤ capCount X u x + capCount X v (1 - x - ε) := by
    rw [capCount_eq, capCount_eq]
    refine le_trans ?_ (Finset.card_union_le _ _)
    rw [← Finset.filter_or, Finset.filter_true_of_mem, Finset.card_fin]
    intro i _
    rcases le_or_gt (height u (X i)) x with a | a
    · exact Or.inl a
    · right
      linarith [hε i a, anti (X i)]
  have countR : (n : ℝ) ≤ capCount X u x + capCount X v (1 - x - ε) := by exact_mod_cast count
  have := h v _ y1
  have ne := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ε0.le
  unfold excess at this ⊢
  linarith

lemma disc_le_of_excess_le {X : Fin n → S2} {E : ℝ} (E0 : 0 ≤ E)
    (h : ∀ u : S2, ∀ x ∈ Icc (0 : ℝ) 1, excess X u x ≤ E) : disc X ≤ E :=
  disc_le fun u x hx => abs_le.2 ⟨by linarith [neg_excess_le E0 h u hx], h u x hx⟩

/-- The discrepancy is already the supremum of the signed excess. -/
theorem disc_eq_sSup_excess (X : Fin n → S2) :
    disc X = sSup {d | ∃ u : S2, ∃ x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ d = excess X u x} := by
  have bdd : BddAbove {d | ∃ u : S2, ∃ x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ d = excess X u x} := by
    refine ⟨n, ?_⟩
    rintro d ⟨u, x, hx, rfl⟩
    exact (le_abs_self _).trans (abs_excess_le X u hx)
  have mem : ∀ u : S2, ∀ x ∈ Icc (0 : ℝ) 1, excess X u x
      ≤ sSup {d | ∃ u : S2, ∃ x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ d = excess X u x} :=
    fun u x hx => le_csSup bdd ⟨u, x, hx, rfl⟩
  refine le_antisymm (disc_le_of_excess_le ?_ mem) (csSup_le
    ⟨_, south, 0, left_mem_Icc.2 zero_le_one, rfl⟩ ?_)
  · refine le_trans ?_ (mem south 0 (left_mem_Icc.2 zero_le_one))
    unfold excess
    simp
  · rintro d ⟨u, x, hx, rfl⟩
    exact (le_abs_self _).trans (abs_excess_le_disc X u hx)

/-! ### The upper bounds -/

/-- Estimate (7) together with (9): the basic facts about a cap of positive excess. -/
lemma cap_data (X : Fin n → S2) (u : S2) {x : ℝ} (_hx : x ∈ Icc (0 : ℝ) 1) {b : ℝ}
    (hb : log (Pmax X) - log (Amin n) ≤ b) :
    ∃ (τ : Fin n → ℝ) (c : ℝ) (p : Polynomial ℂ), (∀ i, τ i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Hf τ c t) ∧
      (capCount X u x : ℝ) = (Finset.univ.filter fun i => τ i ≤ x).card ∧
      p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1) ∧
      (∫ t in (0 : ℝ)..1, Hp n p t) - Mn n ≤ b ∧
      ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1,
        ∫ t in α..β, Hp n p t = ∫ t in α..β, Hf τ c t := by
  set e := act (frame u) with he
  set Y : Fin n → S2 := fun i => e.symm (X i) with hY
  have eY : (fun i => act (frame u) (Y i)) = X := funext fun i => e.apply_symm_apply _
  have PY : Pmax Y = Pmax X := by
    rw [← Pmax_act (frame u) Y, eY]
  have count : capCount X u x = capCount Y south x := by
    unfold capCount
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    have a := dist_act (frame u) (Y i) south
    rw [act_south, ← he, hY] at a
    simp only [Equiv.apply_symm_apply] at a
    rw [a]
  obtain ⟨p, pdeg, p0, hp1', hJ⟩ := exists_poly_of_tuple Y
  refine ⟨fun i => height south (Y i), log (Pmax Y) - n * log 2, p,
    fun i => ⟨height_nonneg _ _, height_le_one _ _⟩, ?_, ?_, p0, pdeg, hp1', ?_,
    fun α hα β hβ => integral_Hp_of_tuple hJ hα hβ⟩
  · intro t ht
    have a := Hp_nonneg hp1' (Ioo_subset_Icc_self ht)
    rwa [Hp, hJ t ht, neg_neg] at a
  · rw [count, capCount_eq]
  · rw [integral_Hp_total hJ, PY, Mn]
    linarith

/-- Estimate (21) and, for small relative excess, estimate (22). -/
theorem excess_estimates : ∃ C K : ℝ, 0 ≤ C ∧ 100 ≤ K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ X : Fin n → S2, ∀ b : ℝ, log (Pmax X) - log (Amin n) ≤ b →
    ∀ u : S2, ∀ x ∈ Icc (0 : ℝ) 1, K * √n ≤ excess X u x →
      excess X u x ^ 3 / n ^ 2 ≤ 6 * (b + C * (excess X u x / n)) ∧
      (excess X u x ≤ n / 1000 →
        2 * excess X u x ^ 3 / (3 * n ^ 2)
          ≤ b + C * (excess X u x ^ 4 / n ^ 3 + excess X u x / n)) := by
  obtain ⟨C0, K0, C00, K100, L⟩ := local_comparison
  refine ⟨100 + 3 * C0, K0, by linarith, K100, fun n hn X b hb u x hx hK => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  obtain ⟨τ, c, p, hτ, hH, hN, p0, pdeg, hp1', hB, hI⟩ := cap_data X u hx hb
  set D := excess X u x with hD
  have D0 : 0 < D := lt_of_lt_of_le (mul_pos (by linarith) sn) hK
  have Dn : D ≤ n := (le_abs_self _).trans (abs_excess_le X u hx)
  set d : ℝ := D / n with hd
  have d0 : 0 < d := div_pos D0 hn'
  have xd : x + d = capCount X u x / n := by
    rw [hd, hD, excess]; field_simp; ring
  have xd1 : x + d ≤ 1 := by
    rw [xd, div_le_one hn']; exact_mod_cast capCount_le X u x
  have hcount : (n : ℝ) * (x + d) ≤ ((Finset.univ.filter fun i => τ i ≤ x).card : ℝ) := by
    rw [xd, ← hN]; exact le_of_eq (by field_simp)
  have nd : (n : ℝ) * d = D := by rw [hd]; field_simp
  have cube : D ^ 3 / n ^ 2 = n * d ^ 3 := by rw [hd]; field_simp
  have b0 : 0 ≤ (∫ t in (0 : ℝ)..1, Hp n p t) - Mn n := by
    obtain ⟨small, loc⟩ := L n hn p p0 pdeg hp1' D hK Dn
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    -- the minimum is the minimum
    have e : (∫ t in (0 : ℝ)..1, Hp n p t) = -∫ t in (0 : ℝ)..1, Jt n p t := by
      unfold Hp; rw [intervalIntegral.integral_neg]
    have := Mn_le_of_poly p0 pdeg hp1'
    linarith
  have bb : 0 ≤ b := b0.trans hB
  -- (9) applied to the interval carrying the cap
  have key : ∀ w α β : ℝ, K0 * √n ≤ w → w ≤ n → 0 ≤ α → α ≤ β → β ≤ 1 → β - α ≤ w / n →
      (1 - C0 * (n / w ^ 2)) * ∫ t in α..β, Hf τ c t ≤ b + C0 * w / n ∧
        C0 * (n / w ^ 2) ≤ 1 / 2 ∧ 0 ≤ ∫ t in α..β, Hf τ c t := by
    intro w α β h1 h2 ha hab hb1 hl
    have αI : α ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb1⟩
    have βI : β ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb1⟩
    obtain ⟨small, loc⟩ := L n hn p p0 pdeg hp1' w h1 h2
    have a := loc α αI β βI hab hl
    rw [hI α αI β βI] at a
    refine ⟨by linarith, small, ?_⟩
    rw [← hI α αI β βI]
    exact integral_nonneg hab fun t ht => Hp_nonneg hp1' ⟨ha.trans ht.1, ht.2.trans hb1⟩
  have first : D ^ 3 / n ^ 2 ≤ 6 * (b + C0 * d) := by
    have i7 := integral_Hf_ge hτ hH hx.1 d0 xd1 hcount (V := 1 / 2)
      (fun y _ => by nlinarith [sq_nonneg (y - 1 / 2)])
    obtain ⟨a, s, i0⟩ := key D x (x + d) hK Dn hx.1 (by linarith) xd1
      (by rw [add_sub_cancel_left])
    have m := mul_le_mul_of_nonneg_right
      (show 1 / 2 ≤ 1 - C0 * ((n : ℝ) / D ^ 2) by linarith) i0
    have e : C0 * D / n = C0 * d := by rw [hd]; ring
    have e2 : (n : ℝ) * d ^ 3 / (6 * (1 / 2)) = n * d ^ 3 / 3 := by ring
    rw [cube]
    linarith
  have Cd : 0 ≤ C0 * d := mul_nonneg C00 d0.le
  refine ⟨?_, fun small => ?_⟩
  · have : C0 * d ≤ (100 + 3 * C0) * d := mul_le_mul_of_nonneg_right (by linarith) d0.le
    linarith
  have d1000 : d ≤ 1 / 1000 := by
    rw [hd, div_le_iff₀ hn']; linarith
  obtain ⟨α, β, ha, hab, hb1, hl, i8⟩ := exists_interval_Hf hτ hH hx.1 d0 d1000 xd1 hcount
  have w2 : 2 * D ≤ n := by linarith
  obtain ⟨a, s, i0⟩ := key (2 * D) α β (by linarith) w2 ha hab hb1
    (by refine hl.trans_eq ?_; rw [hd]; ring)
  set y : ℝ := C0 * (n / (2 * D) ^ 2) with hy
  have y0 : 0 ≤ y := by rw [hy]; exact mul_nonneg C00 (by positivity)
  have yv : y * ((2 / 3) * (n * d ^ 3)) = C0 * d / 6 := by
    rw [hy, hd]; field_simp; ring
  have m := mul_le_mul_of_nonneg_left i8 (show 0 ≤ 1 - y by linarith)
  have e : C0 * (2 * D) / n = 2 * (C0 * d) := by rw [hd]; ring
  have nd3 : 0 ≤ (n : ℝ) * d ^ 3 := by positivity
  have nd4 : 0 ≤ (n : ℝ) * d ^ 4 := by positivity
  have z : y * ((2 / 3 - 100 * d) * n * d ^ 3) ≤ C0 * d / 6 := by
    rw [← yv]
    refine mul_le_mul_of_nonneg_left ?_ y0
    have := mul_nonneg d0.le nd3
    linarith
  have main : (2 / 3 - 100 * d) * n * d ^ 3 ≤ b + 2 * (C0 * d) + C0 * d / 6 := by
    linarith
  have e1 : 2 * D ^ 3 / (3 * (n : ℝ) ^ 2) = (2 / 3) * (n * d ^ 3) := by rw [← cube]; ring
  have e2 : D ^ 4 / (n : ℝ) ^ 3 = n * d ^ 4 := by rw [hd]; field_simp
  rw [e1, e2]
  have p1 := mul_nonneg C00 nd4
  linarith

/-! ### Facts about the leading term -/

lemma Ulead_nonneg (n : ℕ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ Ulead n b := rpow_nonneg (by positivity) _

lemma Ulead_cube (n : ℕ) {b : ℝ} (hb : 0 ≤ b) : Ulead n b ^ 3 = 3 * b * n ^ 2 / 2 := by
  unfold Ulead
  rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    rpow_inv_natCast_pow (by positivity) (by norm_num)]

lemma le_of_cube_le {a b : ℝ} (_hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b :=
  (Odd.pow_le_pow (by decide : Odd 3)).1 h

lemma log_ratio_of_le {X : Fin n → S2} {b : ℝ} (h : Pmax X ≤ exp b * Amin n) :
    log (Pmax X) - log (Amin n) ≤ b := by
  have a := log_le_log (Pmax_pos X) h
  rw [log_mul (exp_pos _).ne' (Amin_pos n).ne', log_exp] at a
  linarith

/-- The upper bound of the theorem: it holds for every admissible tuple. -/
theorem excess_upper (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ b ∈ Icc (0 : ℝ) B, ∀ X : Fin n → S2, Pmax X ≤ exp b * Amin n →
    ∀ u : S2, ∀ x ∈ Icc (0 : ℝ) 1, excess X u x ≤ Ulead n b + C * √n := by
  obtain ⟨C, K, C0, K100, E⟩ := excess_estimates
  set N : ℝ := 6 * (B + C) * 1000 ^ 3 with hN
  have N0 : 0 ≤ N := by rw [hN]; positivity
  set C2 : ℝ := 3 / 2 * C * (6 * (B + C) + 1) with hC2
  have C20 : 0 ≤ C2 := by
    have : 0 ≤ B + C := by linarith
    rw [hC2]; positivity
  refine ⟨K + √N + √C2, by positivity, fun n hn b hb X hX u x hx => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  have U0 := Ulead_nonneg n hb.1
  have p1 : 0 ≤ K * √n := mul_nonneg (by linarith) sn.le
  have p2 : 0 ≤ √N * √n := by positivity
  have p3 : 0 ≤ √C2 * √n := by positivity
  set D := excess X u x with hD
  have goal : D ≤ K * √n ∨ D ≤ √N * √n ∨ D ≤ Ulead n b + √C2 * √n := by
    rcases le_total D (K * √n) with hK | hK
    · exact Or.inl hK
    have Dn : D ≤ n := (le_abs_self _).trans (abs_excess_le X u hx)
    rcases le_total (n : ℝ) N with hnN | hnN
    · refine Or.inr (Or.inl (Dn.trans ?_))
      rw [← sqrt_mul N0]
      exact le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_right hnN hn'.le)
    refine Or.inr (Or.inr ?_)
    obtain ⟨e21, e22⟩ := E n hn X b (log_ratio_of_le hX) u x hx hK
    have D0 : 0 < D := lt_of_lt_of_le (mul_pos (by linarith) sn) hK
    set d : ℝ := D / n with hd
    have d0 : 0 < d := div_pos D0 hn'
    have d1 : d ≤ 1 := by rw [hd, div_le_one hn']; exact Dn
    have cube : D ^ 3 / n ^ 2 = n * d ^ 3 := by rw [hd]; field_simp
    have nd3 : (n : ℝ) * d ^ 3 ≤ 6 * (B + C) := by
      rw [← cube]
      refine e21.trans (mul_le_mul_of_nonneg_left (add_le_add hb.2 ?_) (by norm_num))
      exact mul_le_of_le_one_right C0 d1
    have small : D ≤ n / 1000 := by
      have a : d ^ 3 ≤ (1 / 1000) ^ 3 := by
        have : (n : ℝ) * d ^ 3 ≤ n * (1 / 1000) ^ 3 := by
          refine nd3.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hnN (by positivity)))
          rw [hN]; ring
        exact le_of_mul_le_mul_left this hn'
      have b' := le_of_cube_le (by norm_num) a
      rw [hd, div_le_iff₀ hn'] at b'
      linarith
    have a := e22 small
    have e4 : D ^ 4 / (n : ℝ) ^ 3 = d * (n * d ^ 3) := by rw [hd]; field_simp
    rw [e4] at a
    have q : C * (d * (n * d ^ 3) + D / n) ≤ C * ((6 * (B + C) + 1) * d) := by
      refine mul_le_mul_of_nonneg_left ?_ C0
      rw [← hd]
      have := mul_le_mul_of_nonneg_left nd3 d0.le
      linarith
    have cubeU : D ^ 3 ≤ Ulead n b ^ 3 + C2 * D * n := by
      rw [Ulead_cube n hb.1]
      have c := a.trans (add_le_add le_rfl q)
      have e : 2 * D ^ 3 / (3 * (n : ℝ) ^ 2) = 2 / (3 * n ^ 2) * D ^ 3 := by ring
      rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at c
      have e2 : C2 * D * n = 3 / 2 * (C * ((6 * (B + C) + 1) * d)) * n ^ 2 := by
        rw [hC2, hd]; field_simp
      rw [e2]
      linarith
    rcases le_total D (Ulead n b) with h | h
    · linarith
    have s : (D - Ulead n b) ^ 2 ≤ C2 * n := by
      have a1 : (D - Ulead n b) * D ^ 2 ≤ D ^ 3 - Ulead n b ^ 3 := by
        have e : D ^ 3 - Ulead n b ^ 3
            = (D - Ulead n b) * D ^ 2 + (D - Ulead n b) * (D * Ulead n b + Ulead n b ^ 2) := by
          ring
        have := mul_nonneg (sub_nonneg.2 h)
          (add_nonneg (mul_nonneg D0.le U0) (sq_nonneg (Ulead n b)))
        linarith
      have a2 : (D - Ulead n b) * D ≤ C2 * n := by
        refine le_of_mul_le_mul_right ?_ D0
        have e : (D - Ulead n b) * D * D = (D - Ulead n b) * D ^ 2 := by ring
        have e' : C2 * n * D = C2 * D * n := by ring
        linarith
      refine le_trans ?_ a2
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h)
    have t := le_sqrt_of_sq_le s
    rw [sqrt_mul C20] at t
    linarith
  have e : (K + √N + √C2) * √n = K * √n + √N * √n + √C2 * √n := by ring
  rcases goal with h | h | h <;> linarith

/-- The upper bound for the discrepancy of every admissible tuple. -/
theorem disc_upper (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ b ∈ Icc (0 : ℝ) B, ∀ X : Fin n → S2, Pmax X ≤ exp b * Amin n →
    disc X ≤ Ulead n b + C * √n := by
  obtain ⟨C, C0, h⟩ := excess_upper B hB
  refine ⟨C, C0, fun n hn b hb X hX => ?_⟩
  exact disc_le_of_excess_le (add_nonneg (Ulead_nonneg n hb.1) (mul_nonneg C0 (sqrt_nonneg _)))
    (h n hn b hb X hX)

/-- The bound `D ≪ n^{2/3} (1 + b)^{1/3}` for all `b`, here without Wagner's theorems. -/
theorem disc_cube_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ b : ℝ, 0 ≤ b →
    ∀ X : Fin n → S2, Pmax X ≤ exp b * Amin n → disc X ^ 3 ≤ C * (1 + b) * n ^ 2 := by
  obtain ⟨C, K, C0, K100, E⟩ := excess_estimates
  set C' : ℝ := 6 * (1 + C) + K ^ 3 with hC'
  have K0 : 0 ≤ K := by linarith
  have C'0 : 0 ≤ C' := by rw [hC']; positivity
  refine ⟨C', C'0, fun n hn b hb X hX => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  set R : ℝ := C' * (1 + b) * n ^ 2 with hR
  have R0 : 0 ≤ R := by rw [hR]; positivity
  set r : ℝ := R ^ ((1 : ℝ) / 3) with hr
  have r0 : 0 ≤ r := rpow_nonneg R0 _
  have r3 : r ^ 3 = R := by
    rw [hr, show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      rpow_inv_natCast_pow R0 (by norm_num)]
  have main : disc X ≤ r := by
    refine disc_le_of_excess_le r0 fun u x hx => le_of_cube_le r0 ?_
    rw [r3, hR]
    set D := excess X u x with hD
    have pos : 0 ≤ C' * (1 + b) * (n : ℝ) ^ 2 := hR ▸ R0
    rcases le_total D 0 with h0 | h0
    · exact le_trans (Odd.pow_nonpos (by decide) h0) pos
    rcases le_total D (K * √n) with hK | hK
    · have a := pow_le_pow_left₀ h0 hK 3
      have s3 : √(n : ℝ) ^ 3 ≤ n ^ 2 := by
        have s2 : √(n : ℝ) ^ 2 = n := sq_sqrt hn'.le
        have s1 : √(n : ℝ) ≤ n := by
          have : 1 ≤ √(n : ℝ) := one_le_sqrt.2 hn1
          nlinarith
        rw [pow_succ, s2, sq]
        exact mul_le_mul_of_nonneg_left s1 hn'.le
      rw [mul_pow] at a
      refine a.trans (mul_le_mul ?_ s3 (by positivity) (by positivity))
      have : K ^ 3 ≤ C' := by rw [hC']; linarith
      exact this.trans (le_mul_of_one_le_right C'0 (by linarith))
    have Dn : D ≤ n := (le_abs_self _).trans (abs_excess_le X u hx)
    have a := (E n hn X b (log_ratio_of_le hX) u x hx hK).1
    rw [div_le_iff₀ (by positivity)] at a
    refine a.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have d1 : C * (D / n) ≤ C := mul_le_of_le_one_right C0 ((div_le_one hn').2 Dn)
    have K3 : 0 ≤ K ^ 3 * (1 + b) := by positivity
    have Cb := mul_nonneg C0 hb
    rw [← hD, hC']
    linarith
  calc disc X ^ 3 ≤ r ^ 3 := by
        refine pow_le_pow_left₀ ?_ main 3
        exact (abs_nonneg _).trans (abs_excess_le_disc X south (left_mem_Icc.2 zero_le_one))
    _ = R := r3

/-! ### The matching configurations -/

lemma dense_injective : Dense {X : Fin n → S2 | Function.Injective X} := by
  have conn : ConnectedSpace S2 := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : 1 < 3)
  have ne : ∀ i j : Fin n, i ≠ j → Dense {X : Fin n → S2 | X i ≠ X j} := by
    intro i j hij X
    by_cases h : X i = X j
    swap
    · exact subset_closure h
    have c : Continuous fun y : S2 => Function.update X j y :=
      continuous_const.update j continuous_id
    have t : Tendsto (fun y : S2 => Function.update X j y) (𝓝[≠] (X j)) (𝓝 X) := by
      have := (c.tendsto (X j)).mono_left (nhdsWithin_le_nhds (s := {X j}ᶜ))
      rwa [Function.update_eq_self] at this
    refine mem_closure_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    show Function.update X j y i ≠ Function.update X j y j
    rw [Function.update_of_ne hij, Function.update_self, h]
    exact fun e => hy e.symm
  have all : ∀ s : Finset (Fin n × Fin n), (∀ q ∈ s, q.1 ≠ q.2) →
      Dense {X : Fin n → S2 | ∀ q ∈ s, X q.1 ≠ X q.2} ∧
        IsOpen {X : Fin n → S2 | ∀ q ∈ s, X q.1 ≠ X q.2} := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      intro h
      obtain ⟨d, o⟩ := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
      have h1 := h a (Finset.mem_insert_self _ _)
      have o1 : IsOpen {X : Fin n → S2 | X a.1 ≠ X a.2} :=
        isOpen_ne_fun (continuous_apply _) (continuous_apply _)
      have e : {X : Fin n → S2 | ∀ q ∈ insert a s, X q.1 ≠ X q.2}
          = {X | X a.1 ≠ X a.2} ∩ {X | ∀ q ∈ s, X q.1 ≠ X q.2} := by
        ext X; simp
      rw [e]
      exact ⟨(ne _ _ h1).inter_of_isOpen_left d o1, o1.inter o⟩
  refine (all (Finset.univ.filter fun q => q.1 ≠ q.2)
    fun q hq => (Finset.mem_filter.1 hq).2).1.mono fun X hX i j hij => ?_
  by_contra h
  exact hX (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) hij

/-- A tuple with `P(X) < M` can be moved to a tuple of distinct points, enlarging the
area of a cap arbitrarily little. -/
lemma exists_injective_near (X : Fin n → S2) {M x η : ℝ} (hX : Pmax X < M) (hη : 0 < η) :
    ∃ Y : Fin n → S2, Function.Injective Y ∧ Pmax Y ≤ M ∧
      capCount X south x ≤ capCount Y south (x + η) := by
  have o : IsOpen ({Y : Fin n → S2 | Pmax Y < M}
      ∩ ⋂ i, {Y : Fin n → S2 | height south (Y i) < height south (X i) + η}) := by
    refine (isOpen_lt continuous_Pmax continuous_const).inter (isOpen_iInter_of_finite fun i => ?_)
    refine isOpen_lt ?_ continuous_const
    unfold height
    fun_prop
  obtain ⟨Y, ⟨h1, h2⟩, hY⟩ := dense_injective.inter_open_nonempty _ o
    ⟨X, hX, mem_iInter.2 fun i => by
      show height south (X i) < height south (X i) + η
      linarith⟩
  refine ⟨Y, hY, h1.le, ?_⟩
  rw [capCount_eq, capCount_eq]
  refine Finset.card_le_card fun i hi => ?_
  have a := (Finset.mem_filter.1 hi).2
  have b : height south (Y i) < height south (X i) + η := mem_iInter.1 h2 i
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩

/-- A tuple with no more than the allowed product whose whole-sphere cap has excess
zero; distinct points when `b > 0`. -/
lemma exists_zero_excess (n : ℕ) {b : ℝ} (hb : 0 ≤ b) : ∃ X : Fin n → S2,
    Pmax X ≤ exp b * Amin n ∧ (0 < b → Function.Injective X) ∧ excess X south 1 = 0 := by
  have full : ∀ X : Fin n → S2, excess X south 1 = 0 := by
    intro X
    have all : capCount X south 1 = n := by
      rw [capCount_eq, Finset.filter_true_of_mem (fun i _ => height_le_one _ _), Finset.card_fin]
    unfold excess
    rw [all]; ring
  obtain ⟨X0, h0⟩ := exists_Pmax_eq_Amin n
  rcases hb.eq_or_lt with h | h
  · refine ⟨X0, ?_, fun c => absurd c (by rw [← h]; exact lt_irrefl _), full _⟩
    rw [← h, exp_zero, one_mul, h0]
  have lt : Pmax X0 < exp b * Amin n := by
    rw [h0]
    exact lt_mul_of_one_lt_left (Amin_pos n) (one_lt_exp_iff.2 h)
  obtain ⟨Y, hY, hP, -⟩ := exists_injective_near X0 (x := 0) lt one_pos
  exact ⟨Y, hP, fun _ => hY, full _⟩

/-- The construction with a strict margin in the product, hence with distinct points. -/
lemma exists_of_construction {K : ℝ} {n w q : ℕ} {b E : ℝ} (hn : 1 ≤ n)
    (con : ∃ X : Fin n → S2, log (Pmax X) - log (Amin n) ≤ E ∧
      n / 2 + q ≤ capCount X south ((((n / 2 : ℕ) : ℝ) + w) / n))
    (hE : E < b) (_hw : K * √n ≤ w) (_hK : 0 ≤ K) (h4 : 4 * (q + 6 * w) ≤ n) (w1 : 1 ≤ w) :
    ∃ X : Fin n → S2, Pmax X ≤ exp b * Amin n ∧ Function.Injective X ∧
      ∃ x ∈ Icc (0 : ℝ) 1, (q : ℝ) - w - 1 ≤ excess X south x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨X, hP, hc⟩ := con
  have lt : Pmax X < exp b * Amin n := by
    have a : log (Pmax X) < log (exp b * Amin n) := by
      rw [log_mul (exp_pos _).ne' (Amin_pos n).ne', log_exp]; linarith
    exact (log_lt_log_iff (Pmax_pos X) (mul_pos (exp_pos _) (Amin_pos n))).1 a
  obtain ⟨Y, hY, hPY, hcY⟩ := exists_injective_near X
    (x := (((n / 2 : ℕ) : ℝ) + w) / n) (η := 1 / n) lt (by positivity)
  have e : (((n / 2 : ℕ) : ℝ) + w) / n + 1 / n = (((n / 2 : ℕ) : ℝ) + w + 1) / n := by ring
  rw [e] at hcY
  have xI : (((n / 2 : ℕ) : ℝ) + w + 1) / n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hn').2 ?_⟩
    exact_mod_cast (show n / 2 + w + 1 ≤ n by omega)
  refine ⟨Y, hPY, hY, _, xI, ?_⟩
  have a : ((n / 2 : ℕ) : ℝ) + q ≤ capCount Y south ((((n / 2 : ℕ) : ℝ) + w + 1) / n) := by
    exact_mod_cast hc.trans hcY
  have m : (n : ℝ) * ((((n / 2 : ℕ) : ℝ) + w + 1) / n) = ((n / 2 : ℕ) : ℝ) + w + 1 := by
    field_simp
  unfold excess
  rw [m]
  linarith

/-- The lower bound of the theorem. -/
theorem excess_lower (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ b ∈ Icc (0 : ℝ) B, ∃ X : Fin n → S2, Pmax X ≤ exp b * Amin n ∧
      (0 < b → Function.Injective X) ∧
      ∃ u : S2, ∃ x ∈ Icc (0 : ℝ) 1, Ulead n b - C * √n ≤ excess X u x := by
  obtain ⟨C, K, C0, K100, con⟩ := construction
  set E : ℝ := C * (1 + 3 * B / 2) with hE
  have E0 : 0 ≤ E := by rw [hE]; positivity
  set L : ℝ := E + 1 with hL
  have L0 : 0 ≤ L := by linarith
  set N : ℝ := max ((8 : ℝ) ^ 3 * (3 * B / 2)) (100 * K) ^ 2 + (8 : ℝ) ^ 3 * (3 * B / 2) with hN
  set CN : ℝ := (3 * B / 2) ^ ((1 : ℝ) / 3) * N ^ ((2 : ℝ) / 3) with hCN
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have CN0 : 0 ≤ CN := by rw [hCN]; positivity
  refine ⟨L + 4 * K + 3 + CN, by linarith, fun n hn b hb => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  have s1 : 1 ≤ √(n : ℝ) := one_le_sqrt.2 hn1
  have ssq : √(n : ℝ) ^ 2 = n := sq_sqrt hn'.le
  set U := Ulead n b with hU
  have U0 : 0 ≤ U := Ulead_nonneg n hb.1
  have U3 : U ^ 3 = 3 * b * n ^ 2 / 2 := Ulead_cube n hb.1
  set w : ℕ := ⌈K * √n⌉₊ with hw
  have Kn : 100 ≤ K * √n := le_trans K100 (le_mul_of_one_le_right (by linarith) s1)
  have wlo : K * √n ≤ w := Nat.le_ceil _
  have whi : (w : ℝ) ≤ K * √n + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have w2 : (w : ℝ) ≤ 2 * K * √n := by linarith
  have w1 : 1 ≤ w := by exact_mod_cast (show (1 : ℝ) ≤ w by linarith)
  -- the case where the leading term is within the error
  have fallback : U ≤ (L + 4 * K + 3 + CN) * √n → ∃ X : Fin n → S2,
      Pmax X ≤ exp b * Amin n ∧ (0 < b → Function.Injective X) ∧
      ∃ u : S2, ∃ x ∈ Icc (0 : ℝ) 1, U - (L + 4 * K + 3 + CN) * √n ≤ excess X u x := by
    intro h
    obtain ⟨X, h1, h2, h3⟩ := exists_zero_excess n hb.1
    exact ⟨X, h1, h2, south, 1, right_mem_Icc.2 zero_le_one, by rw [h3]; linarith⟩
  have tail : 0 ≤ (L + 3) * √n := mul_nonneg (by linarith) sn.le
  have CNs : CN ≤ CN * √n := le_mul_of_one_le_right CN0 s1
  have K4 : 0 ≤ 4 * K * √n := mul_nonneg (by linarith) sn.le
  have split : (L + 4 * K + 3 + CN) * √n = (L + 3) * √n + 4 * K * √n + CN * √n := by ring
  rcases le_total (n : ℝ) N with hnN | hnN
  · refine fallback (le_trans ?_ (show CN ≤ _ by linarith))
    have a : U = (3 * b / 2) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hU, Ulead, show 3 * b * (n : ℝ) ^ 2 / 2 = (3 * b / 2) * (n : ℝ) ^ 2 by ring,
        mul_rpow (by linarith [hb.1]) (sq_nonneg _), ← rpow_natCast_mul hn'.le]
      norm_num
    rw [a, hCN]
    refine mul_le_mul (rpow_le_rpow (by linarith [hb.1]) (by linarith [hb.2]) (by norm_num))
      (rpow_le_rpow hn'.le hnN (by norm_num)) (by positivity) (by positivity)
  set q : ℕ := ⌊U - L * √n⌋₊ with hq
  have qlt : U - L * √n < q + 1 := Nat.lt_floor_add_one _
  rcases lt_or_ge q (2 * w) with h | h
  · have a : (q : ℝ) + 1 ≤ 2 * w := by exact_mod_cast h
    exact fallback (by linarith)
  have wR : (1 : ℝ) ≤ w := by exact_mod_cast w1
  have qR : 2 * (w : ℝ) ≤ q := by exact_mod_cast h
  have qle : (q : ℝ) ≤ U - L * √n := by
    refine Nat.floor_le ?_
    by_contra c
    have : q = 0 := Nat.floor_of_nonpos (le_of_not_ge c)
    omega
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have qU : (q : ℝ) ≤ U := by
    have := mul_nonneg L0 sn.le
    linarith
  -- sizes for large `n`
  have NA : (8 : ℝ) ^ 3 * (3 * B / 2) ≤ n :=
    le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hN ▸ hnN)
  have NK : (100 * K) ^ 2 ≤ (n : ℝ) := by
    have a := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 100 * K)
      (le_max_right ((8 : ℝ) ^ 3 * (3 * B / 2)) (100 * K)) 2
    have b' : 0 ≤ (8 : ℝ) ^ 3 * (3 * B / 2) := by positivity
    linarith
  have Un : U ≤ n / 8 := by
    refine le_of_cube_le (by positivity) ?_
    rw [U3]
    have a : 3 * b * (n : ℝ) ^ 2 / 2 ≤ (3 * B / 2) * n ^ 2 := by
      have := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg (n : ℝ))
      linarith
    have c := mul_le_mul_of_nonneg_right NA (sq_nonneg (n : ℝ))
    have e : ((n : ℝ) / 8) ^ 3 = n * n ^ 2 / 8 ^ 3 := by ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have sK : 100 * K ≤ √n := le_sqrt_of_sq_le NK
  have Ksn : 100 * (K * √n) ≤ n := by
    have := mul_le_mul_of_nonneg_right sK sn.le
    rw [← sq, ssq] at this
    linarith
  have h4 : 4 * (q + 6 * w) ≤ n := by
    exact_mod_cast (show 4 * ((q : ℝ) + 6 * w) ≤ n by linarith)
  have con' := con n hn w q wlo w2 h h4
  -- the strict margin
  have q3 : (q : ℝ) ^ 3 ≤ 3 * B / 2 * n ^ 2 := by
    refine (pow_le_pow_left₀ q0 qU 3).trans ?_
    rw [U3]
    have := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg (n : ℝ))
    linarith
  have qn : (q : ℝ) / n ≤ 1 := by
    rw [div_le_one hn']; linarith
  have err : C * ((q : ℝ) / n + (q : ℝ) ^ 5 / n ^ 4) ≤ E * (q / n) := by
    have a : (q : ℝ) ^ 5 / n ^ 4 ≤ 3 * B / 2 * (q / n) := by
      have e : (q : ℝ) ^ 5 / n ^ 4 = (q ^ 3 / n ^ 2) * (q / n) * (q / n) := by field_simp
      have c : (q : ℝ) ^ 3 / n ^ 2 ≤ 3 * B / 2 := by
        rw [div_le_iff₀ (by positivity)]; exact q3
      have u0 : 0 ≤ (q : ℝ) / n := by positivity
      rw [e]
      refine le_trans (mul_le_of_le_one_right (mul_nonneg (by positivity) u0) qn) ?_
      exact mul_le_mul_of_nonneg_right c u0
    have := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((q : ℝ) / n)) a) C0
    refine this.trans_eq ?_
    rw [hE]; ring
  have qpos : 0 < (q : ℝ) := by linarith
  have margin : 2 * (q : ℝ) ^ 3 / (3 * n ^ 2) + E * (q / n) < b := by
    have gap : L * √n ≤ U - q := by linarith
    have a : L * √n * q ^ 2 ≤ U ^ 3 - q ^ 3 := by
      have c : (U - q) * q ^ 2 ≤ U ^ 3 - q ^ 3 := by
        have e : U ^ 3 - (q : ℝ) ^ 3 = (U - q) * q ^ 2 + (U - q) * (U * q + U ^ 2) + 0 := by ring
        have := mul_nonneg (sub_nonneg.2 qU)
          (add_nonneg (mul_nonneg U0 q0) (sq_nonneg U))
        have e2 : (U - q) * (q : ℝ) ^ 2 ≤ (U - q) * U ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 qU 2) (sub_nonneg.2 qU)
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right gap (sq_nonneg _)) c
    have big : 2 * K * n ≤ √n * q := by
      have c : 2 * (K * √n) ≤ q := by linarith
      have := mul_le_mul_of_nonneg_left c sn.le
      have e : √(n : ℝ) * (2 * (K * √n)) = 2 * K * √n ^ 2 := by ring
      rw [e, ssq] at this
      exact this
    have a2 : L * (2 * K * n) * q ≤ U ^ 3 - q ^ 3 := by
      refine le_trans ?_ a
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big L0) q0
      refine this.trans_eq ?_
      ring
    have a3 : 3 / 2 * E * q * n < U ^ 3 - q ^ 3 := by
      refine lt_of_lt_of_le ?_ a2
      have c : 3 / 2 * E < L * (2 * K) := by
        have := mul_le_mul_of_nonneg_left (show (200 : ℝ) ≤ 2 * K by linarith) L0
        linarith
      have := mul_lt_mul_of_pos_right c (mul_pos qpos hn')
      linarith
    have eb : b = 2 * U ^ 3 / (3 * n ^ 2) := by
      rw [U3]; field_simp
    have e : 2 * (q : ℝ) ^ 3 / (3 * n ^ 2) + E * (q / n)
        = 2 * (q ^ 3 + 3 / 2 * E * q * n) / (3 * n ^ 2) := by field_simp
    rw [e, eb]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    linarith
  obtain ⟨X, h1, h2, x, hx, h3⟩ := exists_of_construction (K := K) (b := b) hn con'
    (lt_of_le_of_lt (add_le_add le_rfl err) margin) wlo (by linarith) h4 w1
  refine ⟨X, h1, fun _ => h2, south, x, hx, le_trans ?_ h3⟩
  have a : K * √n + 3 ≤ (K + 3) * √n := by
    have : (3 : ℝ) ≤ 3 * √n := by linarith
    have e : (K + 3) * √n = K * √n + 3 * √n := by ring
    linarith
  have e2 : (L + 4 * K + 3 + CN) * √n = L * √n + (K + 3) * √n + 3 * K * √n + CN * √n := by ring
  have K3 : 0 ≤ 3 * K * √n := mul_nonneg (by linarith) sn.le
  linarith

/-! ### The theorem -/

lemma Dsup_nonempty (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    {d | ∃ X : Fin n → S2, Pmax X ≤ exp b * Amin n ∧ d = disc X}.Nonempty := by
  obtain ⟨X, h, -, -⟩ := exists_zero_excess n hb
  exact ⟨_, X, h, rfl⟩

lemma bddAbove_Dsup (n : ℕ) (b : ℝ) :
    BddAbove {d | ∃ X : Fin n → S2, Pmax X ≤ exp b * Amin n ∧ d = disc X} := by
  refine ⟨n, ?_⟩
  rintro d ⟨X, -, rfl⟩
  exact disc_le fun u x hx => abs_excess_le X u hx

/-- `𝒟_n(b)` restricted to tuples of distinct points. -/
noncomputable def DsupInj (n : ℕ) (b : ℝ) : ℝ :=
  sSup {d | ∃ X : Fin n → S2, Function.Injective X ∧ Pmax X ≤ exp b * Amin n ∧ d = disc X}

lemma DsupInj_le_Dsup (n : ℕ) {b : ℝ} (hb : 0 < b) : DsupInj n b ≤ Dsup n b := by
  obtain ⟨X, h1, h2, -⟩ := exists_zero_excess n hb.le
  refine csSup_le_csSup (bddAbove_Dsup n b) ⟨_, X, h2 hb, h1, rfl⟩ ?_
  rintro d ⟨Y, -, h, rfl⟩
  exact ⟨Y, h, rfl⟩

lemma le_DsupInj {n : ℕ} {b : ℝ} {X : Fin n → S2} (h1 : Function.Injective X)
    (h2 : Pmax X ≤ exp b * Amin n) : disc X ≤ DsupInj n b := by
  refine le_csSup ((bddAbove_Dsup n b).mono ?_) ⟨X, h1, h2, rfl⟩
  rintro d ⟨Y, -, h, rfl⟩
  exact ⟨Y, h, rfl⟩

/-- **Theorem.** `|𝒟_n(b) - (3 b n² / 2)^{1/3}| ≤ C_B √n` for `n ≥ 1`, `0 ≤ b ≤ B`. -/
theorem spherical_cap_discrepancy (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ b ∈ Icc (0 : ℝ) B, |Dsup n b - Ulead n b| ≤ C * √n := by
  obtain ⟨C1, C10, up⟩ := disc_upper B hB
  obtain ⟨C2, C20, low⟩ := excess_lower B hB
  refine ⟨C1 + C2, add_nonneg C10 C20, fun n hn b hb => ?_⟩
  have sn := sqrt_nonneg (n : ℝ)
  have a : Dsup n b ≤ Ulead n b + C1 * √n := by
    refine csSup_le (Dsup_nonempty n hb.1) ?_
    rintro d ⟨X, hX, rfl⟩
    exact up n hn b hb X hX
  have c : Ulead n b - C2 * √n ≤ Dsup n b := by
    obtain ⟨X, hX, -, u, x, hx, h⟩ := low n hn b hb
    refine h.trans (le_trans ((le_abs_self _).trans (abs_excess_le_disc X u hx)) ?_)
    exact le_csSup (bddAbove_Dsup n b) ⟨X, hX, rfl⟩
  have p1 := mul_nonneg C10 sn
  have p2 := mul_nonneg C20 sn
  rw [abs_le, add_mul]
  exact ⟨by linarith, by linarith⟩

/-- The theorem for distinct points, when `b > 0`. -/
theorem spherical_cap_discrepancy_injective (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ b ∈ Ioc (0 : ℝ) B, |DsupInj n b - Ulead n b| ≤ C * √n := by
  obtain ⟨C1, C10, up⟩ := disc_upper B hB
  obtain ⟨C2, C20, low⟩ := excess_lower B hB
  refine ⟨C1 + C2, add_nonneg C10 C20, fun n hn b hb => ?_⟩
  have sn := sqrt_nonneg (n : ℝ)
  have bI : b ∈ Icc (0 : ℝ) B := Ioc_subset_Icc_self hb
  obtain ⟨X, hX, hi, u, x, hx, h⟩ := low n hn b bI
  have a : DsupInj n b ≤ Ulead n b + C1 * √n := by
    refine csSup_le ⟨_, X, hi hb.1, hX, rfl⟩ ?_
    rintro d ⟨Y, -, hY, rfl⟩
    exact up n hn b bI Y hY
  have c : Ulead n b - C2 * √n ≤ DsupInj n b :=
    h.trans (le_trans ((le_abs_self _).trans (abs_excess_le_disc X u hx))
      (le_DsupInj (hi hb.1) hX))
  have p1 := mul_nonneg C10 sn
  have p2 := mul_nonneg C20 sn
  rw [abs_le, add_mul]
  exact ⟨by linarith, by linarith⟩

/-! ### Consequences -/

lemma Ulead_log (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    Ulead n (log R) = (3 * log R / 2) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have h := log_nonneg hR
  rw [Ulead, show 3 * log R * (n : ℝ) ^ 2 / 2 = (3 * log R / 2) * (n : ℝ) ^ 2 by ring,
    mul_rpow (by positivity) (sq_nonneg _), ← rpow_natCast_mul (Nat.cast_nonneg n)]
  norm_num

/-- At a fixed ratio `R > 1` the coefficient of `n^{2/3}` is `(3 log R / 2)^{1/3}`. -/
theorem fixed_ratio (R : ℝ) (hR : 1 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    |sSup {d | ∃ X : Fin n → S2, Pmax X ≤ R * Amin n ∧ d = disc X}
      - (3 * log R / 2) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)| ≤ C * √n := by
  obtain ⟨C, C0, h⟩ := spherical_cap_discrepancy (log R) (log_pos hR)
  refine ⟨C, C0, fun n hn => ?_⟩
  have a := h n hn (log R) (right_mem_Icc.2 (log_nonneg hR.le))
  rwa [Ulead_log n hR.le, Dsup, exp_log (by linarith)] at a

/-- Every tuple attaining `A_n` has discrepancy `O(√n)`. -/
theorem disc_minimizer : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ X : Fin n → S2,
    Pmax X = Amin n → disc X ≤ C * √n := by
  obtain ⟨C, C0, up⟩ := disc_upper 1 one_pos
  refine ⟨C, C0, fun n hn X hX => ?_⟩
  have a := up n hn 0 (left_mem_Icc.2 zero_le_one) X (by rw [exp_zero, one_mul, hX])
  have z : Ulead n 0 = 0 := by
    unfold Ulead
    simp
  rwa [z, zero_add] at a

/-- Erdős's first question: minimisers have discrepancy `o(n)`. -/
theorem minimizer_isLittleO (X : (n : ℕ) → Fin n → S2) (hX : ∀ n, Pmax (X n) = Amin n) :
    (fun n => disc (X n)) =o[atTop] fun n => (n : ℝ) := by
  obtain ⟨C, C0, h⟩ := disc_minimizer
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have t : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop (C / c), eventually_ge_atTop 1] with n hn h1
  have d0 : 0 ≤ disc (X n) :=
    (abs_nonneg _).trans (abs_excess_le_disc (X n) south (left_mem_Icc.2 zero_le_one))
  rw [Real.norm_of_nonneg d0, Real.norm_natCast]
  refine (h n h1 (X n) (hX n)).trans ?_
  rw [div_le_iff₀ hc] at hn
  have := mul_le_mul_of_nonneg_right hn (sqrt_nonneg (n : ℝ))
  rw [mul_right_comm, mul_self_sqrt (Nat.cast_nonneg n)] at this
  linarith

/-- The infimum of `P` over tuples of distinct points is still `A_n`. -/
theorem iInf_Pmax_injective (n : ℕ) :
    (⨅ X : {X : Fin n → S2 // Function.Injective X}, Pmax X.1) = Amin n := by
  obtain ⟨X0, h0⟩ := exists_Pmax_eq_Amin n
  obtain ⟨Y, hY, -, -⟩ := exists_injective_near X0 (x := 0) (η := 1)
    (lt_add_one (Pmax X0)) one_pos
  have ne : Nonempty {X : Fin n → S2 // Function.Injective X} := ⟨⟨Y, hY⟩⟩
  have bdd : BddBelow (range fun X : {X : Fin n → S2 // Function.Injective X} => Pmax X.1) :=
    ⟨0, by rintro _ ⟨X, rfl⟩; exact (Pmax_pos X.1).le⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_ciInf fun X => Amin_le X.1)
  obtain ⟨Z, hZ, hP, -⟩ := exists_injective_near X0 (x := 0) (η := 1)
    (show Pmax X0 < Amin n + ε by rw [h0]; linarith) one_pos
  exact (ciInf_le bdd ⟨Z, hZ⟩).trans hP

/-! ### The range `b = o(n)`, `b √n → ∞` -/

section Asymptotic

variable {b : ℕ → ℝ}

lemma tendsto_Ulead_div_sqrt (b0 : ∀ n, 0 ≤ b n)
    (hb : Tendsto (fun n => b n * √n) atTop atTop) :
    Tendsto (fun n : ℕ => Ulead n (b n) / √n) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [hb.eventually_ge_atTop (2 * (max M 0) ^ 3 / 3), eventually_ge_atTop 1]
    with n h hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  have ssq : √(n : ℝ) ^ 2 = n := sq_sqrt hn'.le
  refine (le_max_left M 0).trans ?_
  rw [le_div_iff₀ sn]
  refine le_of_cube_le (Ulead_nonneg n (b0 n)) ?_
  rw [Ulead_cube n (b0 n), mul_pow]
  have m := mul_le_mul_of_nonneg_right h (pow_nonneg sn.le 3)
  have e : b n * √n * √n ^ 3 = b n * (√n ^ 2) ^ 2 := by ring
  rw [e, ssq] at m
  linarith

lemma tendsto_Ulead_div (b0 : ∀ n, 0 ≤ b n) (hb : Tendsto (fun n => b n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Ulead n (b n) / n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hb (2 * ε ^ 3 / 3) (by positivity)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn)
  have h := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (b0 n) hn'.le), div_lt_iff₀ hn'] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Ulead_nonneg n (b0 n)) hn'.le),
    div_lt_iff₀ hn']
  refine (Odd.pow_lt_pow (by decide : Odd 3)).1 ?_
  rw [Ulead_cube n (b0 n)]
  have := mul_lt_mul_of_pos_right h (pow_pos hn' 2)
  have e : (ε * (n : ℝ)) ^ 3 = ε ^ 3 * n * n ^ 2 := by ring
  linarith

/-- The upper half of the equivalence: uniformly over admissible tuples. -/
lemma eventually_disc_le (b0 : ∀ n, 0 ≤ b n) (ho : Tendsto (fun n => b n / n) atTop (𝓝 0))
    (hs : Tendsto (fun n => b n * √n) atTop atTop) {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → S2, Pmax X ≤ exp (b n) * Amin n →
      disc X ≤ (1 + η) * Ulead n (b n) := by
  obtain ⟨C, K, C0, K100, E⟩ := excess_estimates
  have C1 : (0 : ℝ) < C + 1 := by linarith
  -- a threshold for the relative excess
  set δ : ℝ := min (1 / 1000) (η / (6 * (C + 1))) with hδ
  have δ0 : 0 < δ := lt_min (by norm_num) (div_pos η0 (by positivity))
  have t := tendsto_Ulead_div_sqrt b0 hs
  have bsmall : ∀ᶠ n : ℕ in atTop, b n / n < δ ^ 3 / 12 :=
    (tendsto_order.1 ho).2 _ (by positivity)
  have large : ∀ᶠ n : ℕ in atTop, 12 * C / δ ^ 3 < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [t.eventually_ge_atTop (K / η + 6 * (C + 1) / η + 1), bsmall, large,
    eventually_ge_atTop 1] with n ht hbn hlarge hn
  intro X hX
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  have ssq : √(n : ℝ) ^ 2 = n := sq_sqrt hn'.le
  set U := Ulead n (b n) with hU
  have U0 : 0 ≤ U := Ulead_nonneg n (b0 n)
  rw [le_div_iff₀ sn] at ht
  have q1 : 0 ≤ K / η := div_nonneg (by linarith) η0.le
  have q2 : 0 ≤ 6 * (C + 1) / η := div_nonneg (by linarith) η0.le
  have KU : K * √n ≤ η * U := by
    have a : K / η * √n ≤ U := le_trans (mul_le_mul_of_nonneg_right (by linarith) sn.le) ht
    have := mul_le_mul_of_nonneg_left a η0.le
    have e : η * (K / η * √n) = K * √n := by field_simp
    linarith
  have sU : √n ≤ U := le_trans (le_mul_of_one_le_left sn.le (by linarith)) ht
  have Cn : 6 * (C + 1) * n ≤ η * U ^ 2 := by
    have a : 6 * (C + 1) / η * √n ≤ U :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) sn.le) ht
    have c := mul_le_mul a sU sn.le U0
    have e : 6 * (C + 1) / η * √n * √n = 6 * (C + 1) * n / η := by
      rw [mul_assoc, ← sq, ssq]; ring
    rw [e, div_le_iff₀ η0, ← sq] at c
    linarith
  refine disc_le_of_excess_le (mul_nonneg (by linarith) U0) fun u x hx => ?_
  set D := excess X u x with hD
  rcases le_total D U with h | h
  · exact h.trans (le_mul_of_one_le_left U0 (by linarith))
  have UK : K * √n ≤ D := KU.trans ((mul_le_of_le_one_left U0 η1).trans h)
  obtain ⟨e21, e22⟩ := E n hn X (b n) (log_ratio_of_le hX) u x hx UK
  have D0 : 0 < D := lt_of_lt_of_le (mul_pos (by linarith) sn) UK
  have Dn : D ≤ n := (le_abs_self _).trans (abs_excess_le X u hx)
  set d : ℝ := D / n with hd
  have d0 : 0 < d := div_pos D0 hn'
  have d1 : d ≤ 1 := by rw [hd, div_le_one hn']; exact Dn
  have cube : D ^ 3 / n ^ 2 = n * d ^ 3 := by rw [hd]; field_simp
  have dδ : d < δ := by
    have a : (n : ℝ) * d ^ 3 ≤ 6 * (b n + C) := by
      rw [← cube]
      exact e21.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_of_le_one_right C0 d1)) (by norm_num))
    have c1 : 6 * b n < n * δ ^ 3 / 2 := by
      rw [div_lt_iff₀ hn'] at hbn
      linarith
    have c2 : 6 * C < n * δ ^ 3 / 2 := by
      rw [div_lt_iff₀ (pow_pos δ0 3)] at hlarge
      linarith
    have : (n : ℝ) * d ^ 3 < n * δ ^ 3 := by linarith
    exact (Odd.pow_lt_pow (by decide : Odd 3)).1 (lt_of_mul_lt_mul_left this hn'.le)
  have d1000 : d ≤ 1 / 1000 := dδ.le.trans (min_le_left _ _)
  have small : D ≤ n / 1000 := by
    rw [hd, div_le_iff₀ hn'] at d1000; linarith
  have a := e22 small
  have e4 : D ^ 4 / (n : ℝ) ^ 3 = d * (n * d ^ 3) := by rw [hd]; field_simp
  rw [e4] at a
  -- both errors are small compared with `n d³`
  have E1 : C * (d * (n * d ^ 3)) ≤ η / 6 * (n * d ^ 3) := by
    have c : C * d ≤ η / 6 := by
      have c1 := mul_le_mul_of_nonneg_left (dδ.le.trans (min_le_right _ _)) C1.le
      have e : (C + 1) * (η / (6 * (C + 1))) = η / 6 := by field_simp
      have c2 : C * d ≤ (C + 1) * d := mul_le_mul_of_nonneg_right (by linarith) d0.le
      linarith
    have := mul_le_mul_of_nonneg_right c (show 0 ≤ (n : ℝ) * d ^ 3 by positivity)
    linarith
  have E2 : C * d ≤ η / 6 * (n * d ^ 3) := by
    have D2 : 6 * (C + 1) * n ≤ η * D ^ 2 :=
      Cn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ U0 h 2) η0.le)
    have c := mul_le_mul_of_nonneg_right D2 d0.le
    have e : η * D ^ 2 * d = η * (n * d ^ 3) * n := by rw [hd]; field_simp
    have c' : 6 * (C + 1) * d ≤ η * (n * d ^ 3) := by
      refine le_of_mul_le_mul_right ?_ hn'
      linarith
    linarith
  have main : (2 / 3 - η / 3) * (n * d ^ 3) ≤ b n := by
    have e : 2 * D ^ 3 / (3 * (n : ℝ) ^ 2) = 2 / 3 * (n * d ^ 3) := by rw [← cube]; ring
    rw [e, mul_add] at a
    linarith
  have D3 : D ^ 3 ≤ ((1 + η) * U) ^ 3 := by
    have eD : D ^ 3 = (n * d ^ 3) * n ^ 2 := by rw [← cube]; field_simp
    have nd0 : 0 ≤ (n : ℝ) * d ^ 3 := by positivity
    have c : n * d ^ 3 ≤ (1 + η) ^ 3 * (3 / 2 * b n) := by
      have k : 1 ≤ (1 + η) ^ 3 * (1 - η / 2) := by
        have a1 : 1 + 3 * η ≤ (1 + η) ^ 3 := by
          have := pow_nonneg η0.le 3
          nlinarith [sq_nonneg η]
        have a2 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ 1 - η / 2 by linarith)
        have a3 := mul_le_mul_of_nonneg_left η1 η0.le
        linarith
      have m1 := mul_le_mul_of_nonneg_right k nd0
      have m2 := mul_le_mul_of_nonneg_left
        (show (1 - η / 2) * (n * d ^ 3) ≤ 3 / 2 * b n by linarith)
        (pow_nonneg (show 0 ≤ 1 + η by linarith) 3)
      linarith
    rw [eD, mul_pow, hU, Ulead_cube n (b0 n)]
    refine (mul_le_mul_of_nonneg_right c (sq_nonneg (n : ℝ))).trans_eq ?_
    ring
  exact le_of_cube_le (mul_nonneg (by linarith) U0) D3

/-- The lower half of the equivalence, with distinct points. -/
lemma eventually_le_disc (b0 : ∀ n, 0 ≤ b n) (ho : Tendsto (fun n => b n / n) atTop (𝓝 0))
    (hs : Tendsto (fun n => b n * √n) atTop atTop) {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop, ∃ X : Fin n → S2, Function.Injective X ∧
      Pmax X ≤ exp (b n) * Amin n ∧ (1 - 2 * η) * Ulead n (b n) ≤ disc X := by
  obtain ⟨C, K, C0, K100, con⟩ := construction
  have C1 : (0 : ℝ) < C + 1 := by linarith
  have t := tendsto_Ulead_div_sqrt b0 hs
  have o := tendsto_Ulead_div b0 ho
  set δ : ℝ := min (1 / 100) (η / (10 * (C + 1))) with hδ
  have δ0 : 0 < δ := lt_min (by norm_num) (div_pos η0 (by positivity))
  set M : ℝ := (4 * K + 8) / η + 10 * (C + 1) / η + 4 * K + 8 with hM
  have osmall : ∀ᶠ n : ℕ in atTop, Ulead n (b n) / n < δ := (tendsto_order.1 o).2 _ δ0
  have nK : ∀ᶠ n : ℕ in atTop, 100 * K ≤ √(n : ℝ) :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [t.eventually_ge_atTop M, osmall, nK, eventually_ge_atTop 1] with n ht ho' hK hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have sn := sqrt_n_pos hn
  have s1 : 1 ≤ √(n : ℝ) := one_le_sqrt.2 hn1
  have ssq : √(n : ℝ) ^ 2 = n := sq_sqrt hn'.le
  set U := Ulead n (b n) with hU
  have U0 : 0 ≤ U := Ulead_nonneg n (b0 n)
  have U3 : U ^ 3 = 3 * b n * n ^ 2 / 2 := Ulead_cube n (b0 n)
  rw [le_div_iff₀ sn] at ht
  rw [div_lt_iff₀ hn'] at ho'
  have K0 : 0 ≤ K := by linarith
  have q1 : 0 ≤ (4 * K + 8) / η := div_nonneg (by linarith) η0.le
  have q2 : 0 ≤ 10 * (C + 1) / η := div_nonneg (by linarith) η0.le
  have U1 : (4 * K + 8) * √n ≤ η * U := by
    have a : (4 * K + 8) / η * √n ≤ U :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) sn.le) ht
    have := mul_le_mul_of_nonneg_left a η0.le
    have e : η * ((4 * K + 8) / η * √n) = (4 * K + 8) * √n := by field_simp
    linarith
  have U2 : (4 * K + 8) * √n ≤ U := U1.trans (mul_le_of_le_one_left U0 (by linarith))
  have U4 : 10 * (C + 1) * n ≤ η * U ^ 2 := by
    have a : 10 * (C + 1) / η * √n ≤ U :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) sn.le) ht
    have s : √n ≤ U := le_trans (le_mul_of_one_le_left sn.le (by linarith)) ht
    have c := mul_le_mul a s sn.le U0
    have e : 10 * (C + 1) / η * √n * √n = 10 * (C + 1) * n / η := by
      rw [mul_assoc, ← sq, ssq]; ring
    rw [e, div_le_iff₀ η0, ← sq] at c
    linarith
  have Upos : 0 < U := lt_of_lt_of_le (mul_pos (by linarith) sn) U2
  have bpos : 0 < b n := by
    have := pow_pos Upos 3
    rw [U3] at this
    have := pow_pos hn' 2
    nlinarith
  set w : ℕ := ⌈K * √n⌉₊ with hw
  have Kn : 100 ≤ K * √n := le_trans K100 (le_mul_of_one_le_right K0 s1)
  have wlo : K * √n ≤ w := Nat.le_ceil _
  have whi : (w : ℝ) ≤ K * √n + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have w2 : (w : ℝ) ≤ 2 * K * √n := by linarith
  have w1 : 1 ≤ w := by exact_mod_cast (show (1 : ℝ) ≤ w by linarith)
  set q : ℕ := ⌊(1 - η) * U⌋₊ with hq
  have qle : (q : ℝ) ≤ (1 - η) * U := Nat.floor_le (mul_nonneg (by linarith) U0)
  have qlt : (1 - η) * U < q + 1 := Nat.lt_floor_add_one _
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have qU : (q : ℝ) ≤ U := qle.trans (mul_le_of_le_one_left U0 (by linarith))
  have h2w : 2 * w ≤ q := by
    have a : (1 : ℝ) / 2 * U ≤ (1 - η) * U := mul_le_mul_of_nonneg_right (by linarith) U0
    have c : 2 * (w : ℝ) ≤ q := by
      have e : (4 * K + 8) * √n = 4 * (K * √n) + 8 * √n := by ring
      linarith
    exact_mod_cast c
  have δ100 : δ ≤ 1 / 100 := min_le_left _ _
  have U100 : U ≤ n / 100 := by
    have := mul_le_mul_of_nonneg_right δ100 hn'.le
    linarith
  have Ksn : 100 * (K * √n) ≤ n := by
    have := mul_le_mul_of_nonneg_right hK sn.le
    rw [← sq, ssq] at this
    linarith
  have h4 : 4 * (q + 6 * w) ≤ n := by
    exact_mod_cast (show 4 * ((q : ℝ) + 6 * w) ≤ n by linarith)
  have con' := con n hn w q wlo w2 h2w h4
  -- the strict margin
  have margin : 2 * (q : ℝ) ^ 3 / (3 * n ^ 2) + C * ((q : ℝ) / n + (q : ℝ) ^ 5 / n ^ 4)
      < b n := by
    have eb : b n = 2 * U ^ 3 / (3 * n ^ 2) := by rw [U3]; field_simp
    set v : ℝ := (q : ℝ) / n with hv
    have v0 : 0 ≤ v := div_nonneg q0 hn'.le
    have vU : v ≤ U / n := div_le_div_of_nonneg_right qU hn'.le
    have vδ : v ≤ δ := vU.trans (by rw [div_le_iff₀ hn']; linarith)
    have main : 2 * (q : ℝ) ^ 3 / (3 * n ^ 2) ≤ (1 - η) * b n := by
      have a := pow_le_pow_left₀ q0 qle 3
      have c : (1 - η) ^ 3 ≤ 1 - η := by
        have h1 : 0 ≤ 1 - η := by linarith
        have h2 : 1 - η ≤ 1 := by linarith
        have := pow_le_pow_of_le_one h1 h2 (show 1 ≤ 3 by norm_num)
        rwa [pow_one] at this
      rw [mul_pow] at a
      have d := a.trans (mul_le_mul_of_nonneg_right c (pow_nonneg U0 3))
      have e : (1 - η) * b n = 2 * ((1 - η) * U ^ 3) / (3 * n ^ 2) := by rw [eb]; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have err1 : C * v < η * b n / 2 := by
      have a : C * v ≤ C * (U / n) := mul_le_mul_of_nonneg_left vU C0
      have c : C * (U / n) < η * b n / 2 := by
        rw [eb]
        have key : 3 * C * n < 2 * (η * U ^ 2) / 2 := by
          have := mul_le_mul_of_nonneg_right (show 3 * C ≤ 3 * (C + 1) by linarith) hn'.le
          have := mul_pos C1 hn'
          linarith
        have m := mul_lt_mul_of_pos_right key Upos
        rw [show η * (2 * U ^ 3 / (3 * (n : ℝ) ^ 2)) / 2 = η * U ^ 3 / (3 * n ^ 2) by ring,
          show C * (U / n) = C * U / n by ring, div_lt_div_iff₀ hn' (by positivity)]
        have m' := mul_lt_mul_of_pos_right m hn'
        linarith
      exact lt_of_le_of_lt a c
    have err2 : C * ((q : ℝ) ^ 5 / n ^ 4) ≤ η * b n / 2 := by
      have e : (q : ℝ) ^ 5 / n ^ 4 = (q ^ 3 / n ^ 2) * v ^ 2 := by rw [hv]; field_simp
      have a : (q : ℝ) ^ 3 / n ^ 2 ≤ 3 / 2 * b n := by
        rw [div_le_iff₀ (by positivity)]
        refine (pow_le_pow_left₀ q0 qU 3).trans_eq ?_
        rw [U3]; ring
      have c : C * v ^ 2 ≤ η / 10 := by
        have c1 : v ≤ η / (10 * (C + 1)) := vδ.trans (min_le_right _ _)
        have c2 : v ≤ 1 := vδ.trans (δ100.trans (by norm_num))
        have c3 : v ^ 2 ≤ v := by
          have := mul_le_of_le_one_left v0 c2
          rwa [← sq] at this
        have c4 := mul_le_mul_of_nonneg_left c1 C1.le
        have e4 : (C + 1) * (η / (10 * (C + 1))) = η / 10 := by field_simp
        have c5 := mul_le_mul (show C ≤ C + 1 by linarith) c3 (sq_nonneg v) C1.le
        linarith
      rw [e]
      have m := mul_le_mul a c (mul_nonneg C0 (sq_nonneg v)) (by linarith)
      have pos := mul_pos η0 bpos
      linarith
    rw [mul_add]
    linarith
  obtain ⟨X, h1, h2, x, hx, h3⟩ := exists_of_construction (K := K) (b := b n) hn con' margin wlo
    K0 h4 w1
  refine ⟨X, h2, h1, ?_⟩
  refine le_trans ?_ (h3.trans ((le_abs_self _).trans (abs_excess_le_disc X south hx)))
  have e : (4 * K + 8) * √n = 4 * (K * √n) + 8 * √n := by ring
  linarith

/-- **Equivalence (2).** If `b_n = o(n)` and `b_n √n → ∞` then `𝒟_n(b_n) ∼ U_n(b_n)`,
also with the supremum restricted to distinct points. -/
theorem spherical_cap_discrepancy_asymptotic (b : ℕ → ℝ) (b0 : ∀ n, 0 ≤ b n)
    (ho : b =o[atTop] fun n => (n : ℝ)) (hs : Tendsto (fun n => b n * √n) atTop atTop) :
    Tendsto (fun n => Dsup n (b n) / Ulead n (b n)) atTop (𝓝 1) ∧
      Tendsto (fun n => DsupInj n (b n) / Ulead n (b n)) atTop (𝓝 1) := by
  have ho' : Tendsto (fun n => b n / n) atTop (𝓝 0) := ho.tendsto_div_nhds_zero
  have both : ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ᶠ n : ℕ in atTop,
      0 < Ulead n (b n) ∧ (1 - 2 * η) * Ulead n (b n) ≤ DsupInj n (b n) ∧
        DsupInj n (b n) ≤ Dsup n (b n) ∧ Dsup n (b n) ≤ (1 + η) * Ulead n (b n) := by
    intro η η0 η1
    filter_upwards [eventually_disc_le b0 ho' hs η0 (by linarith),
      eventually_le_disc b0 ho' hs η0 η1,
      (tendsto_Ulead_div_sqrt b0 hs).eventually_gt_atTop 0, eventually_ge_atTop 1]
      with n up low pos hn
    have sn := sqrt_n_pos hn
    have Upos : 0 < Ulead n (b n) := (div_pos_iff_of_pos_right sn).1 pos
    have bpos : 0 < b n := by
      rcases (b0 n).eq_or_lt with h | h
      · rw [← h] at Upos
        simp [Ulead] at Upos
      · exact h
    obtain ⟨X, h1, h2, h3⟩ := low
    refine ⟨Upos, h3.trans (le_DsupInj h1 h2), DsupInj_le_Dsup n bpos, ?_⟩
    refine csSup_le (Dsup_nonempty n (b0 n)) ?_
    rintro d ⟨Y, hY, rfl⟩
    exact up Y hY
  have squeeze : ∀ f : ℕ → ℝ, (∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ᶠ n : ℕ in atTop,
        0 < Ulead n (b n) ∧ (1 - 2 * η) * Ulead n (b n) ≤ f n ∧
          f n ≤ (1 + η) * Ulead n (b n)) →
      Tendsto (fun n => f n / Ulead n (b n)) atTop (𝓝 1) := by
    intro f h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set η : ℝ := min (ε / 4) (1 / 4) with hη
    have η0 : 0 < η := lt_min (by positivity) (by norm_num)
    have ηε : η ≤ ε / 4 := min_le_left _ _
    filter_upwards [h η η0 (min_le_right _ _)] with n ⟨pos, l, u⟩
    have a : 1 - 2 * η ≤ f n / Ulead n (b n) := (le_div_iff₀ pos).2 l
    have c : f n / Ulead n (b n) ≤ 1 + η := (div_le_iff₀ pos).2 u
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  constructor
  · refine squeeze _ fun η η0 η1 => ?_
    filter_upwards [both η η0 η1] with n ⟨p, a, c, d⟩
    exact ⟨p, a.trans c, d⟩
  · refine squeeze _ fun η η0 η1 => ?_
    filter_upwards [both η η0 η1] with n ⟨p, a, c, d⟩
    exact ⟨p, a, c.trans d⟩

end Asymptotic

end SphericalCapDiscrepancy

namespace SphericalCapDiscrepancy

open Real Set MeasureTheory Filter Topology

variable {n : ℕ}

/-- The cap `|y - u|² ≤ 4x` has mass `x` for the normalised surface measure. -/
theorem toSphere_cap_div (u : S2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (volume : Measure E3).toSphere {y : S2 | dist y u ^ 2 ≤ 4 * x}
        / (volume : Measure E3).toSphere univ = ENNReal.ofReal x := by
  have h0 : (volume : Measure E3).toSphere univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero, Measure.toSphere_eq_zero_iff]
    exact not_subsingleton E3
  rw [toSphere_cap u hx, ENNReal.mul_div_cancel_right h0 (measure_ne_top _ _)]

/-- For `b = o(n)` the supremum `𝒟_n(b_n)` is `o(n)`; no condition on `b_n √n`. -/
theorem Dsup_isLittleO (b : ℕ → ℝ) (b0 : ∀ n, 0 ≤ b n) (ho : b =o[atTop] fun n => (n : ℝ)) :
    Tendsto (fun n => Dsup n (b n) / n) atTop (𝓝 0) := by
  obtain ⟨C, C0, h⟩ := disc_cube_le
  have d0 : ∀ n, 0 ≤ Dsup n (b n) := by
    intro n
    obtain ⟨d, X, hX, rfl⟩ := Dsup_nonempty n (b0 n)
    exact le_trans ((abs_nonneg _).trans (abs_excess_le_disc X south (left_mem_Icc.2 zero_le_one)))
      (le_csSup (bddAbove_Dsup n (b n)) ⟨X, hX, rfl⟩)
  have lim : Tendsto (fun n : ℕ => C * (1 / (n : ℝ) + b n / n)) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      ho.tendsto_div_nhds_zero).const_mul C
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [lim.eventually_lt_const (show (0 : ℝ) < (ε / 2) ^ 3 by positivity),
    eventually_ge_atTop 1] with n hn h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast h1
  have R0 : 0 ≤ C * (1 + b n) * (n : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg C0 (by linarith [b0 n])) (sq_nonneg _)
  have le : Dsup n (b n) ≤ ε / 2 * n := by
    refine csSup_le (Dsup_nonempty n (b0 n)) ?_
    rintro d ⟨X, hX, rfl⟩
    refine le_of_cube_le (by positivity) ((h n h1 (b n) (b0 n) X hX).trans ?_)
    have e : C * (1 + b n) * (n : ℝ) ^ 2 = C * (1 / (n : ℝ) + b n / n) * n ^ 3 := by
      field_simp
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_right hn.le (by positivity)
  have a : Dsup n (b n) / n ≤ ε / 2 := (div_le_iff₀ hn').2 le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (d0 n) hn'.le)]
  linarith

/-! ### Small cases -/

/-- A closed cap of area zero about a point of the tuple has excess at least one. -/
theorem one_le_disc (hn : 1 ≤ n) (X : Fin n → S2) : 1 ≤ disc X := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h : 1 ≤ capCount X (X ⟨0, hn⟩) 0 := by
    refine Finset.card_pos.2 ⟨⟨0, hn⟩, ?_⟩
    simp
  have a := abs_excess_le_disc X (X ⟨0, hn⟩) z
  unfold excess at a
  rw [mul_zero, sub_zero, Nat.abs_cast] at a
  exact le_trans (by exact_mod_cast h) a

theorem disc_one (X : Fin 1 → S2) : disc X = 1 :=
  le_antisymm (by
    have h := disc_le (X := X) (E := ((1 : ℕ) : ℝ)) fun u x hx => abs_excess_le X u hx
    simpa using h) (one_le_disc le_rfl X)

theorem Dsup_one {b : ℝ} (hb : 0 ≤ b) : Dsup 1 b = 1 := by
  obtain ⟨d, X, hX, rfl⟩ := Dsup_nonempty 1 hb
  refine le_antisymm (csSup_le ⟨_, X, hX, rfl⟩ ?_)
    (le_csSup_of_le (bddAbove_Dsup 1 b) ⟨X, hX, rfl⟩ (disc_one X).ge)
  rintro d ⟨Y, -, rfl⟩
  exact (disc_one Y).le

/-- One point: the largest distance to it is the diameter. -/
theorem Amin_one : Amin 1 = 2 := by
  have h : ∀ X : Fin 1 → S2, Pmax X = 2 := by
    intro X
    have n1 : ‖(X 0 : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 (X 0).2
    refine le_antisymm (Pmax_le fun y => ?_) ?_
    · have ny : ‖(y : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      rw [prodDist, Fin.prod_univ_one, Subtype.dist_eq, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by rw [n1, ny]; norm_num)
    · refine le_trans (le_of_eq ?_) (prodDist_le_Pmax X ⟨-(X 0 : E3), by simp⟩)
      rw [prodDist, Fin.prod_univ_one, Subtype.dist_eq, dist_eq_norm,
        show -(X 0 : E3) - (X 0 : E3) = -((2 : ℝ) • (X 0 : E3)) by rw [two_smul]; abel,
        norm_neg, norm_smul, n1]
      norm_num
  obtain ⟨X, hX⟩ := exists_Pmax_eq_Amin 1
  rw [← hX, h]

/-! ### The statement of `integrations/prove2me` -/

namespace Prove2Me

abbrev SpherePoint := {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}

noncomputable def distanceProduct {n : ℕ} (X : Fin n → SpherePoint) (w : SpherePoint) : ℝ :=
  ∏ i : Fin n, ‖w.val - (X i).val‖

def IsProductMinimum (n : ℕ) (a : ℝ) : Prop :=
  IsLeast {m : ℝ | ∃ X : Fin n → SpherePoint, IsGreatest (Set.range (distanceProduct X)) m} a

def MeetsBudget {n : ℕ} (X : Fin n → SpherePoint) (a b : ℝ) : Prop :=
  ∀ w : SpherePoint, distanceProduct X w ≤ Real.exp b * a

noncomputable def capExcess {n : ℕ} (X : Fin n → SpherePoint) (p : SpherePoint) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin n => ‖(X i).val - p.val‖ ^ 2 ≤ 4 * t)).card : ℝ) -
    (n : ℝ) * t

noncomputable def leadingTerm (n : ℕ) (b : ℝ) : ℝ :=
  (3 * b * (n : ℝ) ^ 2 / 2) ^ (1 / 3 : ℝ)

def toS2 (x : SpherePoint) : S2 := ⟨x.1, mem_sphere_zero_iff_norm.2 x.2⟩

def ofS2 (x : S2) : SpherePoint := ⟨x.1, mem_sphere_zero_iff_norm.1 x.2⟩

lemma distanceProduct_eq (X : Fin n → SpherePoint) (w : SpherePoint) :
    distanceProduct X w = prodDist (fun i => toS2 (X i)) (toS2 w) := by
  unfold distanceProduct prodDist
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Subtype.dist_eq, dist_eq_norm]
  rfl

lemma capExcess_eq (X : Fin n → SpherePoint) (p : SpherePoint) (t : ℝ) :
    capExcess X p t = excess (fun i => toS2 (X i)) (toS2 p) t := by
  unfold capExcess excess capCount
  congr 3

lemma meetsBudget_iff (X : Fin n → SpherePoint) (b : ℝ) :
    MeetsBudget X (Amin n) b ↔ Pmax (fun i => toS2 (X i)) ≤ exp b * Amin n := by
  refine ⟨fun h => Pmax_le fun y => ?_, fun h w => ?_⟩
  · have a := h (ofS2 y)
    rwa [distanceProduct_eq] at a
  · rw [distanceProduct_eq]
    exact (prodDist_le_Pmax _ _).trans h

lemma exists_isGreatest (X : Fin n → SpherePoint) :
    IsGreatest (Set.range (distanceProduct X)) (Pmax fun i => toS2 (X i)) := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := S2))
    (continuous_prodDist.comp
      (Continuous.prodMk_right fun i => toS2 (X i))).continuousOn
  refine ⟨⟨ofS2 y, ?_⟩, ?_⟩
  · rw [distanceProduct_eq]
    exact le_antisymm (prodDist_le_Pmax _ _) (Pmax_le fun z => hy (mem_univ z))
  · rintro _ ⟨w, rfl⟩
    rw [distanceProduct_eq]
    exact prodDist_le_Pmax _ _

lemma isProductMinimum_Amin (n : ℕ) : IsProductMinimum n (Amin n) := by
  constructor
  · obtain ⟨X, hX⟩ := exists_Pmax_eq_Amin n
    refine ⟨fun i => ofS2 (X i), ?_⟩
    rw [← hX]
    exact exists_isGreatest fun i => ofS2 (X i)
  · rintro m ⟨X, hX⟩
    rw [hX.unique (exists_isGreatest X)]
    exact Amin_le _

theorem sharp_uniform_discrepancy :
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∃ a : ℝ, 0 < a ∧ IsProductMinimum n a ∧
        ∀ b : ℝ, b ∈ Set.Icc 0 B →
          (∀ X : Fin n → SpherePoint, MeetsBudget X a b →
            ∀ p : SpherePoint, ∀ t : ℝ, t ∈ Set.Icc 0 1 →
              |capExcess X p t| ≤ leadingTerm n b + C * Real.sqrt n) ∧
          (∃ X : Fin n → SpherePoint, MeetsBudget X a b ∧
            (0 < b → Function.Injective X) ∧
            ∃ p : SpherePoint, ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧
              leadingTerm n b - C * Real.sqrt n ≤ capExcess X p t) := by
  intro B hB
  obtain ⟨C1, C10, up⟩ := disc_upper B hB
  obtain ⟨C2, C20, low⟩ := excess_lower B hB
  refine ⟨C1 + C2 + 1, by linarith, fun n hn => ⟨Amin n, Amin_pos n,
    isProductMinimum_Amin n, fun b hb => ⟨fun X hX p t ht => ?_, ?_⟩⟩⟩
  · have a := (abs_excess_le_disc _ (toS2 p) ht).trans
      (up n hn b hb _ ((meetsBudget_iff X b).1 hX))
    rw [capExcess_eq]
    refine a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)))
  · obtain ⟨X, hX, hi, u, x, hx, h⟩ := low n hn b hb
    refine ⟨fun i => ofS2 (X i), (meetsBudget_iff _ b).2 hX, fun h0 i j e => hi h0 ?_,
      ofS2 u, x, hx, ?_⟩
    · exact Subtype.ext (congrArg (fun v : SpherePoint => v.1) e)
    · rw [capExcess_eq]
      refine le_trans (sub_le_sub_left ?_ _) h
      exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)

end Prove2Me

/-! ### The bound after (17), with the constant of the written proof -/

/-- `2 (r - t)² ≤ I(r, t)`. -/
theorem two_mul_sq_le_Ient {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    2 * (r - t) ^ 2 ≤ Ient r t := by
  have open_case : ∀ y ∈ Ioo (0 : ℝ) 1, 2 * (y - t) ^ 2 ≤ Ient y t := by
    intro y hy
    have sub : Icc (min y t) (max y t) ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
      ⟨lt_of_lt_of_le (lt_min hy.1 ht.1) hz.1, lt_of_le_of_lt hz.2 (max_lt hy.2 ht.2)⟩
    have h := min_at_of_deriv2 (a := min y t) (b := max y t) (t := t) (x := y)
      (f := fun y => Ient y t - 2 * (y - t) ^ 2)
      (f' := fun y => (log y - log t - log (1 - y) + log (1 - t)) - 4 * (y - t))
      (f'' := fun y => 1 / (y * (1 - y)) - 4) ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩
      (fun z hz => by
        have a := (((hasDerivAt_id z).sub_const t).pow 2).const_mul (2 : ℝ)
        refine ((hasDerivAt_Ient (t := t) (sub hz)).sub a).congr_deriv ?_
        simp only [id_eq]; push_cast; ring)
      (fun z hz => by
        have a := ((hasDerivAt_id z).sub_const t).const_mul (4 : ℝ)
        refine ((hasDerivAt_Ient' (t := t) (sub hz)).sub a).congr_deriv ?_
        ring)
      (by ring) (fun z hz => by
        have z0 := (sub hz).1
        have z1 : 0 < 1 - z := by linarith [(sub hz).2]
        have : 4 ≤ 1 / (z * (1 - z)) := by
          rw [le_div_iff₀ (mul_pos z0 z1)]
          nlinarith [sq_nonneg (z - 1 / 2)]
        linarith)
    have t0 : Ient t t = 0 := by unfold Ient; ring
    simp only [t0, sub_self] at h
    linarith
  have c1 : Continuous fun y : ℝ => 2 * (y - t) ^ 2 := by fun_prop
  have c2 : Continuous fun y => Ient y t := by
    have a : Continuous fun y : ℝ => y * log y := continuous_mul_log
    have b : Continuous fun y : ℝ => (1 - y) * log (1 - y) :=
      continuous_mul_log.comp (continuous_const.sub continuous_id)
    have c : Continuous fun y : ℝ =>
        y * log y - y * log t + (1 - y) * log (1 - y) - (1 - y) * log (1 - t) :=
      ((a.sub (continuous_id.mul continuous_const)).add b).sub
        ((continuous_const.sub continuous_id).mul continuous_const)
    exact c
  have key := le_on_closure (s := Ioo (0 : ℝ) 1) (f := fun y => 2 * (y - t) ^ 2)
    (g := fun y => Ient y t) open_case c1.continuousOn c2.continuousOn
  rw [closure_Ioo zero_ne_one] at key
  exact key hr

/-- `e_k(t) ≤ exp (-(k - n t)² / n)`, as stated after (17). -/
theorem em_le_gauss_sharp {k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    em n k t ≤ exp (-(((k : ℝ) - n * t) ^ 2 / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have open_case : ∀ s ∈ Ioo (0 : ℝ) 1, em n k s ≤ exp (-(((k : ℝ) - n * s) ^ 2 / n)) := by
    intro s hs
    rw [em_eq_exp hn hk hs, exp_le_exp, neg_le_neg_iff]
    have h := mul_le_mul_of_nonneg_left (two_mul_sq_le_Ient (frac_mem hk) hs)
      (show (0 : ℝ) ≤ n / 2 by positivity)
    refine le_trans (le_of_eq ?_) h
    field_simp
  have c1 : Continuous fun s => em n k s := by unfold em; fun_prop
  have c2 : Continuous fun s : ℝ => exp (-(((k : ℝ) - n * s) ^ 2 / n)) := by fun_prop
  have key := le_on_closure (s := Ioo (0 : ℝ) 1) open_case c1.continuousOn c2.continuousOn
  rw [closure_Ioo zero_ne_one] at key
  exact key ht

end SphericalCapDiscrepancy
