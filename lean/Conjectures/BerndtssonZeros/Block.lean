import Conjectures.BerndtssonZeros.Grid
import Conjectures.BerndtssonZeros.Vanish

/-!
# The counterexample in a cone: zeros, real points and mass in one block
-/

open MeasureTheory Set Filter Topology

namespace BerndtssonZeros

variable {n : ℕ} {K K' : Set (Fin n → ℝ)}

/-- The `i`-th coordinate of the complexification of `A`. -/
noncomputable def row (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (i : Fin n) (z : Fin n → ℂ) : ℂ :=
  ∑ k, ((A (Pi.single k 1) i : ℝ) : ℂ) * z k

lemma map_eq_sum (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) (i : Fin n) :
    A x i = ∑ k, A (Pi.single k 1) i * x k := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma row_re (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (i : Fin n) (z : Fin n → ℂ) :
    (row A i z).re = A (reV z) i := by
  rw [map_eq_sum, row, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul]; rfl

lemma row_im (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (i : Fin n) (z : Fin n → ℂ) :
    (row A i z).im = A (imV z) i := by
  rw [map_eq_sum, row, Complex.im_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Complex.im_ofReal_mul]; rfl

/-- The linear coordinates adapted to the cones. -/
structure Geo (K K' : Set (Fin n → ℝ)) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (r C : ℝ) : Prop where
  pos : ∀ x ∈ K, ∀ i, 0 < A x i
  r_pos : 0 < r
  r_le : r ≤ 1 / 2
  near : ∀ x, ∀ s > 0, (∀ i, |A x i - s| ≤ r * s) → x ∈ K' ∧ x ∈ K
  C_ge : 1 ≤ C
  le₁ : ∀ x, euc (A x) ≤ C * euc x
  le₂ : ∀ x, euc x ≤ C * euc (A x)

/-- The counterexample, normalised so that `|F| ≤ 1`. -/
noncomputable def FF (q : Par) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (i₀ i₁ : Fin n)
    (z : Fin n → ℂ) : ℂ := (((‖q.L‖ + 1)⁻¹ : ℝ) : ℂ) * q.G (row A i₀ z) (row A i₁ z)

lemma FF_eq_zero {q : Par} {A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {i₀ i₁ : Fin n} {z : Fin n → ℂ} :
    FF q A i₀ i₁ z = 0 ↔ q.G (row A i₀ z) (row A i₁ z) = 0 := by
  have : 0 < (‖q.L‖ + 1)⁻¹ := by positivity
  rw [FF, mul_eq_zero, or_iff_right (by exact_mod_cast this.ne')]

/-- The point with given images under `A`. -/
noncomputable def pull (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (w : Fin n → ℂ) : Fin n → ℂ :=
  cpx (A.symm (reV w)) (A.symm (imV w))

lemma row_pull (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (i : Fin n) (w : Fin n → ℂ) :
    row A i (pull A w) = w i :=
  Complex.ext (by rw [row_re, pull, reV_cpx, A.apply_symm_apply]; rfl)
    (by rw [row_im, pull, imV_cpx, A.apply_symm_apply]; rfl)

variable {A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {r C : ℝ} {q : Par} {i₀ i₁ : Fin n}

lemma Geo.diff (h : Geo K K' A r C) : DifferentiableOn ℂ (FF q A i₀ i₁) (Tube K) := by
  refine DifferentiableOn.const_mul (differentiableOn_transform q.L (Differentiable.differentiableOn ?_)
    (Differentiable.differentiableOn ?_) (fun z hz => ?_) (fun z hz => ?_)) _
  · unfold row; fun_prop
  · unfold row; fun_prop
  · rw [row_re]; exact h.pos _ hz _
  · rw [row_re]; exact h.pos _ hz _

lemma norm_FF_le (z : Fin n → ℂ) : ‖FF q A i₀ i₁ z‖ ≤ 1 := by
  have h : ‖q.G (row A i₀ z) (row A i₁ z)‖ ≤ ‖q.L‖ :=
    (q.L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_mn_le _ _))
  have h1 : 0 < ‖q.L‖ + 1 := by positivity
  rw [FF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ h1]
  linarith

lemma row_cpx (i : Fin n) (x : Fin n → ℝ) : row A i (cpx x 0) = ((A x i : ℝ) : ℂ) :=
  Complex.ext (by rw [row_re, reV_cpx, Complex.ofReal_re])
    (by rw [row_im, imV_cpx, map_zero, Complex.ofReal_im]; rfl)

lemma Geo.real (h : Geo K K' A r C) {x : Fin n → ℝ} (hx : x ∈ K) : (FF q A i₀ i₁ (cpx x 0)).im = 0 := by
  rw [FF, row_cpx, row_cpx, Complex.im_ofReal_mul, Par.G_real (h.pos _ hx _) (h.pos _ hx _),
    mul_zero]

/-- The transform does not vanish at some real point. -/
lemma Par.exists_ne (q : Par) :
    ∃ v : ℝ, |v - 1| ≤ q.η ∧ q.G (q.R 0 : ℝ) ((q.R 0 * v : ℝ) : ℂ) ≠ 0 := by
  have hη := q.η_pos
  obtain ⟨h1, h2⟩ := v0_props q 0 zero_lt_one (by
    have := q.ξ_big 0
    rw [div_le_iff₀ hη] at this
    have e : q.κ 0 * q.R 0 = q.ξ 0 := rfl
    rw [e] at this
    push_cast; nlinarith [Real.pi_pos])
  have hd := Par.dl_pos (q := q) 0; have hd2 := Par.dl_le (q := q) 0
  have hz : q.PosZ 0 (q.R 0 : ℝ) := ⟨by simp, by simp; linarith [q.R_pos 0], by simp⟩
  have a := Par.nonzero hz h1 h2 (v := ((v0 q 0 0 + q.dl 0 : ℝ) : ℂ)) (by
    rw [← Complex.ofReal_sub, Complex.norm_real, add_sub_cancel_left, Real.norm_of_nonneg hd.le])
  refine ⟨v0 q 0 0 + q.dl 0, ?_, fun h0 => ?_⟩
  · have b := abs_le.1 h1
    rw [abs_le]; constructor <;> linarith [b.1, b.2]
  · rw [← Complex.ofReal_mul, h0, mul_zero, norm_zero] at a
    norm_num at a

lemma Geo.ne_zero (h : Geo K K' A r C) (h01 : i₀ ≠ i₁) (hq : 6 * q.η ≤ r) :
    ∃ z ∈ Tube K, FF q A i₀ i₁ z ≠ 0 := by
  have hR := q.R_pos 0; have hη := q.η_pos
  obtain ⟨v, hv, hne⟩ := q.exists_ne
  set w : Fin n → ℝ := fun i => if i = i₁ then q.R 0 * v else q.R 0 with hw
  refine ⟨cpx (A.symm w) 0, ?_, fun h0 => ?_⟩
  · change reV _ ∈ K
    rw [reV_cpx]
    refine (h.near _ (q.R 0) hR fun i => ?_).2
    rw [A.apply_symm_apply, hw]
    dsimp only
    split_ifs
    · rw [show (q.R 0 : ℝ) * v - q.R 0 = (v - 1) * q.R 0 by ring, abs_mul, abs_of_pos hR]
      gcongr; linarith
    · rw [sub_self, abs_zero]; have := h.r_pos; positivity
  · rw [FF_eq_zero, row_cpx, row_cpx, A.apply_symm_apply] at h0
    have e0 : w i₀ = q.R 0 := ite_eq_right h01
    have e1 : w i₁ = q.R 0 * v := ite_eq_left rfl
    rw [e0, e1] at h0
    exact hne h0

lemma euc_le_of_abs {x : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) : euc x ≤ √n * c := by
  refine (euc_le x).trans ?_
  gcongr
  exact (pi_norm_le_iff_of_nonneg hc).2 h

lemma abs_le_euc (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ euc x := (norm_le_pi_norm x i).trans (norm_le_euc x)

/-- The points of one block, and their neighbourhoods. -/
lemma Geo.block (h : Geo K K' A r C) (hn : 0 < n) {s : ℝ} (hs : 0 < s) {x : Fin n → ℝ}
    (hx : ∀ i, |A x i - s| ≤ r * s) :
    x ∈ K' ∧ x ∈ K ∧ s / (2 * C) ≤ euc x ∧ euc x ≤ 2 * C * √n * s := by
  have hC : 0 < C := one_pos.trans_le h.C_ge
  have hr : r * s ≤ 1 / 2 * s := by have := h.r_le; gcongr
  have b := fun i => abs_le.1 ((hx i).trans hr)
  refine ⟨(h.near x s hs hx).1, (h.near x s hs hx).2, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have a1 := (le_abs_self _).trans (abs_le_euc (A x) ⟨0, hn⟩)
    have a2 := h.le₁ x
    have a3 := (b ⟨0, hn⟩).1
    nlinarith
  · have a1 : euc (A x) ≤ √n * (2 * s) := euc_le_of_abs (by positivity) fun i => by
      rw [abs_le]; constructor <;> linarith [(b i).1, (b i).2]
    have a2 := h.le₂ x
    nlinarith

lemma sq_le_pull (h : Geo K K' A r C) (w w' : Fin n → ℂ) :
    sq (w - w') ≤ C ^ 2 * sq (pull A w - pull A w') := by
  have hC : 0 < C := one_pos.trans_le h.C_ge
  have e : ∀ x y : Fin n → ℝ, euc (x - y) ^ 2 ≤ C ^ 2 * euc (A.symm x - A.symm y) ^ 2 := fun x y => by
    have := h.le₁ (A.symm x - A.symm y)
    rw [map_sub, A.apply_symm_apply, A.apply_symm_apply] at this
    rw [← mul_pow]
    exact pow_le_pow_left₀ (euc_nonneg _) this 2
  rw [sq_eq_euc, sq_eq_euc, reV_sub, imV_sub, reV_sub, imV_sub]
  simp only [pull, reV_cpx, imV_cpx]
  linarith [e (reV w) (reV w'), e (imV w) (imV w')]

/-- The number of zero lines. -/
lemma exists_M (q : Par) (j : ℕ) : ∃ M : ℕ, (M + 1 / 2) * Real.pi ≤ q.η * q.ξ j ∧
    q.η * (q.κ j * q.R j) / (4 * Real.pi) ≤ M := by
  have hpi := Real.pi_pos
  have h1 := q.ξ_big j
  rw [div_le_iff₀ q.η_pos] at h1
  have e : q.κ j * q.R j = q.ξ j := rfl
  rw [e] at h1 ⊢
  set x := q.η * q.ξ j / (2 * Real.pi) with hx
  have hx1 : x * (2 * Real.pi) = q.η * q.ξ j := by rw [hx]; field_simp
  have hx4 : 4 ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
  refine ⟨⌊x⌋₊, ?_, ?_⟩
  · have := Nat.floor_le (by linarith : 0 ≤ x)
    rw [← hx1]; nlinarith
  · have := Nat.lt_floor_add_one x
    have e2 : q.η * q.ξ j / (4 * Real.pi) = x / 2 := by rw [hx]; field_simp; norm_num
    rw [e2]; linarith

/-- The number of grid steps. -/
lemma exists_steps {g a : ℝ} (hg : 0 < g) (ha : 0 ≤ a) :
    ∃ P : ℕ, (∀ p < P, g * p ≤ a) ∧ a ≤ g * P := by
  refine ⟨⌊a / g⌋₊ + 1, fun p hp => ?_, ?_⟩
  · have h1 : (p : ℝ) ≤ a / g := (Nat.cast_le.2 (by omega)).trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ hg] at h1; linarith
  · have := (Nat.lt_floor_add_one (a / g)).le
    rw [div_le_iff₀ hg] at this; push_cast; linarith

/-- **The mass of one block.** -/
theorem Geo.mass (h : Geo K K' A r C) (hK : IsOpenConvexCone K) (hn : 0 < n) (h01 : i₀ ≠ i₁) (η : ℝ)
    (hη : 0 < η) (hr : 6 * η ≤ r) : ∃ c > 0, ∀ q : Par, q.η = η → ∀ μ,
      IsRieszMeasure (logAbs (FF q A i₀ i₁)) (Tube K) μ → ∀ j ε, 0 < ε → ε ≤ r / 2 * q.R j →
      ENNReal.ofReal (c * q.κ j * q.R j ^ n * ε ^ (n - 1)) ≤
        μ {z | reV z ∈ K' ∧ q.R j / (2 * C) ≤ euc (reV z) ∧ euc (reV z) ≤ 2 * C * √n * q.R j ∧
          euc (imV z) < ε} := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c₀, hc₀, hpack⟩ := packing (p + 1)
  have hC : 0 < C := one_pos.trans_le h.C_ge
  have hpi := Real.pi_pos
  set sn := √((p + 1 : ℕ) : ℝ) with hsn
  have hsn1 : 1 ≤ sn := Real.one_le_sqrt.2 (by push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)])
  set c₁ := 1 / (6 * C * sn) with hc₁
  have hc1 : 0 < c₁ := by positivity
  have hCs : 1 ≤ C * sn := one_le_mul_of_one_le_of_one_le h.C_ge hsn1
  have hc16 : c₁ ≤ 1 / 6 := by rw [hc₁]; gcongr; linarith
  have hr1 := h.r_le; have hr0 := h.r_pos
  refine ⟨c₀ * (η / (4 * Real.pi)) * (η * c₁ / (5 * C) ^ 2) ^ p, by positivity, ?_⟩
  rintro q rfl μ hμ j ε hε hεR
  have hκ := q.κ_pos j; have hR := q.R_pos j
  set e := c₁ * ε with he
  have he0 : 0 < e := by positivity
  have heε : e ≤ ε / 6 := by rw [he]; nlinarith
  have heR : e ≤ q.R j := by nlinarith
  set g := min e (1 / q.κ j) with hg
  have hg0 : 0 < g := by positivity
  have hge : g ≤ e := min_le_left _ _
  obtain ⟨M, hM1, hM2⟩ := exists_M q j
  obtain ⟨P, hP1, hP2⟩ := exists_steps hg0 (by positivity : 0 ≤ q.η * q.R j)
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ : ∃ Q : ℕ, (∀ p < Q, g * p ≤ e) ∧ (Q = 1 ∨ 1 / q.κ j ≤ e) ∧ e ≤ g * Q := by
    rcases le_total (1 / q.κ j) e with h' | h'
    · obtain ⟨Q, a, b⟩ := exists_steps hg0 he0.le
      exact ⟨Q, a, Or.inr h', b⟩
    · refine ⟨1, fun p hp => ?_, Or.inl rfl, ?_⟩
      · rw [Nat.lt_one_iff.1 hp]; simpa using he0.le
      · rw [hg, min_eq_left h']; simp
  obtain ⟨W, hW, hsep⟩ := grid q j h01 hg0 (min_le_right _ _) he0.le heR hP1 hQ1 hQ2 hM1
  set I := idx i₁ P Q M with hI
  set ρ := g / (5 * C) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hCρ : C * (2 * ρ) = 2 / 5 * g := by rw [hρ]; field_simp
  have h2ρ : 2 * ρ ≤ 2 / 5 * g := by
    rw [← hCρ]; exact le_mul_of_one_le_left (by positivity) h.C_ge
  have sep2 : ∀ t ∈ I, ∀ t' ∈ I, t ≠ t' → (4 * ρ) ^ 2 < sq (pull A (W t) - pull A (W t')) := by
    intro t ht t' ht' hne
    have a1 := (hsep t ht t' ht' hne).trans (sq_le_pull h _ _)
    have a2 : C ^ 2 * (4 * ρ) ^ 2 = 16 / 25 * g ^ 2 := by rw [hρ]; field_simp; norm_num
    refine lt_of_mul_lt_mul_left (a := C ^ 2) ?_ (by positivity)
    rw [a2]; nlinarith [pow_pos hg0 2]
  have inj : Set.InjOn (fun t => pull A (W t)) I := fun t ht t' ht' hh => by
    by_contra hne
    have := sep2 t ht t' ht' hne
    dsimp only at hh
    rw [hh, sub_self] at this
    have h0 : sq (0 : Fin (p + 1) → ℂ) = 0 := by simp [sq]
    rw [h0] at this; exact absurd this (not_lt.2 (sq_nonneg _))
  -- neighbourhoods
  have nb : ∀ t ∈ I, ∀ z ∈ eball (pull A (W t)) (2 * ρ), (∀ i, |A (reV z) i - q.R j| ≤ r * q.R j) ∧
      euc (imV z) < ε := by
    intro t ht z hz
    obtain ⟨b1, b2⟩ := eball_re (by positivity) hz
    simp only [pull, reV_cpx, imV_cpx] at b1 b2
    have G := hW t ht
    constructor
    · intro i
      have a1 := (abs_le_euc (A (reV z - A.symm (reV (W t)))) i).trans (h.le₁ _)
      rw [map_sub, A.apply_symm_apply, Pi.sub_apply] at a1
      have a2 : C * euc (reV z - A.symm (reV (W t))) ≤ C * (2 * ρ) := by gcongr
      have a3 : |reV (W t) i - q.R j| ≤ 3 * q.η * q.R j := G.re i
      have a4 := abs_sub_le (A (reV z) i) (reV (W t) i) (q.R j)
      have a5 : 3 * q.η * q.R j ≤ r / 2 * q.R j := by gcongr; linarith
      linarith
    · have a1 : euc (imV (W t)) ≤ sn * (3 * e) := euc_le_of_abs (by positivity) G.im
      have a2 := h.le₂ (A.symm (imV (W t)))
      rw [A.apply_symm_apply] at a2
      have a3 := euc_add_le (imV z - A.symm (imV (W t))) (A.symm (imV (W t)))
      rw [sub_add_cancel] at a3
      have a4 : C * (sn * (3 * e)) = ε / 2 := by rw [he, hc₁]; field_simp; norm_num
      have a5 : C * euc (imV (W t)) ≤ C * (sn * (3 * e)) := by gcongr
      linarith
  have hTo := isOpen_tube hK.isOpen
  have hTp := (convex_tube hK.convex).isPreconnected
  have main := hpack (FF q A i₀ i₁) (Tube K) (μ := μ) (S := I.image fun t => pull A (W t)) (ρ := ρ) hTo hTp h.diff
    (h.ne_zero h01 hr) hμ hρ0 ?_ (D := {z | reV z ∈ K' ∧ q.R j / (2 * C) ≤ euc (reV z) ∧
      euc (reV z) ≤ 2 * C * sn * q.R j ∧ euc (imV z) < ε}) ?_ ?_ ?_
  rotate_left
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    rw [FF_eq_zero, row_pull, row_pull]; exact (hW t ht).zero
  · intro z hz w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨b1, b2⟩ := nb t ht w hw
    obtain ⟨d1, d2, d3, d4⟩ := h.block hn hR b1
    exact ⟨d1, d3, d4, b2⟩
  · intro z hz w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    exact (h.block hn hR (nb t ht w hw).1).2.1
  · intro z hz w hw hne
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hw
    exact sep2 t ht t' ht' fun h' => hne (by rw [h'])
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) main
  rw [Finset.card_image_of_injOn inj, hI, card_idx, add_tsub_cancel_right]
  have e1 : ρ ^ (2 * (p + 1)) / ρ ^ 2 = (g * g / (5 * C) ^ 2) ^ p := by
    rw [show 2 * (p + 1) = 2 * p + 2 by ring, pow_add, mul_div_assoc, div_self (by positivity),
      mul_one, pow_mul, hρ, div_pow, pow_two g]
  rw [mul_div_assoc c₀ (ρ ^ (2 * (p + 1))), e1]
  push_cast
  calc c₀ * (q.η / (4 * Real.pi)) * (q.η * c₁ / (5 * C) ^ 2) ^ p * q.κ j * q.R j ^ (p + 1) * ε ^ p
      = (q.η * (q.κ j * q.R j) / (4 * Real.pi)) * (c₀ * (q.η * q.R j * e / (5 * C) ^ 2) ^ p) := by
        rw [he, pow_succ (q.R j : ℝ), show q.η * q.R j * (c₁ * ε) / (5 * C) ^ 2 =
          (q.η * c₁ / (5 * C) ^ 2) * q.R j * ε by ring, mul_pow, mul_pow]; ring
    _ ≤ M * (c₀ * ((g * P) * (g * Q) / (5 * C) ^ 2) ^ p) := by gcongr
    _ = _ := by
        rw [show g * P * (g * Q) / (5 * C) ^ 2 = (P * Q) * (g * g / (5 * C) ^ 2) by ring, mul_pow]
        ring

/-- **The real zeros.** -/
theorem Geo.points (h : Geo K K' A r C) (hn : 0 < n) (h01 : i₀ ≠ i₁) (q : Par)
    (hr : 6 * q.η ≤ r) (hR4 : ∀ j, 4 * q.R j ≤ q.R (j + 1)) :
    ∃ S : ℕ → Finset (Fin n → ℝ),
      (∀ j, ∀ a ∈ S j, a ∈ K' ∧ a ∈ K ∧ FF q A i₀ i₁ (cpx a 0) = 0 ∧
        (∀ i, i ≠ i₁ → ∃ m : ℤ, A a i = m) ∧ (∀ i, 4 ≤ A a i) ∧
        q.R j / (2 * C) ≤ euc a ∧ euc a ≤ 2 * C * √n * q.R j) ∧
      (∀ j, q.η ^ n / (4 * Real.pi) * q.κ j * q.R j ^ n ≤ (S j).card) ∧
      ∀ j k, ∀ a ∈ S j, ∀ b ∈ S k, a ≠ b → 1 ≤ euc (A a - A b) := by
  classical
  have hη := q.η_pos; have hη1 := q.η_le; have hpi := Real.pi_pos
  have data : ∀ j, ∃ S : Finset (Fin n → ℝ), q.η ^ n / (4 * Real.pi) * q.κ j * q.R j ^ n ≤ S.card ∧
      (∀ a ∈ S, FF q A i₀ i₁ (cpx a 0) = 0 ∧ (∀ i, |A a i - q.R j| ≤ r * q.R j) ∧
        (q.R j ≤ A a i₀ ∧ A a i₀ ≤ (1 + q.η) * q.R j) ∧ ∀ i, i ≠ i₁ → ∃ m : ℤ, A a i = m) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ euc (A a - A b) := by
    intro j
    have hκ := q.κ_pos j; have hR := q.R_pos j
    have hκ1 : q.κ j ≤ 1 := (q.κ_le j).trans (by linarith)
    obtain ⟨M, hM1, hM2⟩ := exists_M q j
    obtain ⟨P, hP1, hP2⟩ := exists_steps one_pos (by positivity : 0 ≤ q.η * q.R j)
    obtain ⟨W, hW, hsep⟩ := grid q j h01 one_pos (by rw [le_div_iff₀ hκ]; linarith) le_rfl hR.le hP1
      (Q := 1) (fun p hp => by rw [Nat.lt_one_iff.1 hp]; simp) (Or.inl rfl) hM1
    have sepA : ∀ t ∈ idx i₁ P 1 M, ∀ t' ∈ idx i₁ P 1 M, t ≠ t' →
        1 ≤ euc (reV (W t) - reV (W t')) := by
      intro t ht t' ht' hne
      have a1 := hsep t ht t' ht' hne
      have a2 : imV (W t - W t') = 0 := by
        rw [imV_sub]; ext i
        change (W t i).im - (W t' i).im = 0
        rw [(hW t ht).real rfl, (hW t' ht').real rfl, sub_zero]
      have a3 : euc (0 : Fin n → ℝ) = 0 := by simp [euc]
      rw [sq_eq_euc, a2, a3, reV_sub] at a1
      refine le_of_sq_le_sq ?_ (euc_nonneg _)
      linarith
    refine ⟨(idx i₁ P 1 M).image fun t => A.symm (reV (W t)), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, card_idx, mul_one]
      · push_cast
        rw [one_mul] at hP2
        obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
        rw [add_tsub_cancel_right]
        calc _ = q.η * (q.κ j * q.R j) / (4 * Real.pi) * (q.η * q.R j) ^ p := by
              rw [pow_succ, pow_succ, mul_pow]; ring
          _ ≤ _ := by gcongr
      · intro t ht t' ht' hh
        by_contra hne
        have := sepA t ht t' ht' hne
        have a3 : euc (0 : Fin n → ℝ) = 0 := by simp [euc]
        rw [A.symm.injective hh, sub_self, a3] at this
        norm_num at this
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
      have G := hW t ht
      have hwi : ∀ i, ((reV (W t) i : ℝ) : ℂ) = W t i := fun i =>
        Complex.ext rfl (by rw [Complex.ofReal_im, G.real rfl])
      refine ⟨?_, fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [FF_eq_zero, row_cpx, row_cpx, A.apply_symm_apply, hwi, hwi]; exact G.zero
      · rw [A.apply_symm_apply]; refine (G.re i).trans ?_
        gcongr; linarith
      · rw [A.apply_symm_apply]; exact G.re₀
      · obtain ⟨m, hm⟩ := G.int i hi
        refine ⟨q.R j + m, ?_⟩
        rw [A.apply_symm_apply]; change (W t i).re = _
        rw [hm]; push_cast; ring
    · intro a ha b hb hab
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hb
      rw [A.apply_symm_apply, A.apply_symm_apply]
      exact sepA t ht t' ht' fun h' => hab (by rw [h'])
  choose S hcard hS hSsep using data
  have big : ∀ j k, j < k → ∀ a ∈ S j, ∀ b ∈ S k, 1 ≤ euc (A a - A b) := by
    intro j k hjk a ha b hb
    have h1 : 4 * q.R j ≤ q.R k := by
      have mono : Monotone q.R := monotone_nat_of_le_succ fun j => by have := hR4 j; omega
      exact (hR4 j).trans (mono hjk)
    have h1' : 4 * (q.R j : ℝ) ≤ q.R k := by exact_mod_cast h1
    have h2 := (hS j a ha).2.2.1.2
    have h3 := (hS k b hb).2.2.1.1
    have h4 := abs_le_euc (A a - A b) i₀
    rw [Pi.sub_apply, abs_sub_comm] at h4
    have h5 := (le_abs_self _).trans h4
    have hR := q.R_pos j
    have h6 : (1:ℝ) ≤ q.R j := by exact_mod_cast (by exact_mod_cast hR : 0 < q.R j)
    nlinarith
  refine ⟨S, fun j a ha => ?_, hcard, fun j k a hj b hk hab => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := h.block hn (q.R_pos j) (hS j a ha).2.1
    refine ⟨b1, b2, (hS j a ha).1, (hS j a ha).2.2.2, fun i => ?_, b3⟩
    have c1 := (abs_le.1 ((hS j a ha).2.1 i)).1
    have c2 : r * q.R j ≤ 1 / 2 * q.R j := by have := h.r_le; gcongr
    have c3 : 96 ≤ (q.R j : ℝ) := (q.ξ_ge j).trans (mul_le_of_le_one_left (q.R_pos j).le
      ((q.κ_le j).trans (by linarith)))
    linarith
  · rcases lt_trichotomy j k with h' | h' | h'
    · exact big j k h' a hj b hk
    · subst h'; exact hSsep j a hj b hk hab
    · rw [euc_sub_comm]; exact big k j h' b hk a hj

end BerndtssonZeros
