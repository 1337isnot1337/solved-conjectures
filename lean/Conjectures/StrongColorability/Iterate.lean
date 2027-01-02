import Conjectures.StrongColorability.Packing

/-!
# The packing theorem for parts of equal size

The constants are chosen and the batches are repeated. The theorem colors all but a small proportion of
every part and of every neighborhood.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

/-- The error after `t` batches. -/
def err (θ τ a : ℝ) (t : ℕ) : ℝ := θ * τ ^ 2 * ((1 + a / τ ^ 2) ^ t - 1)

lemma err_succ {θ τ a : ℝ} (hτ : 0 < τ) (t : ℕ) :
    err θ τ a (t + 1) = err θ τ a t + a * (θ + err θ τ a t / τ ^ 2) := by
  have h : τ ^ 2 ≠ 0 := by positivity
  have e1 : a / τ ^ 2 * τ ^ 2 = a := div_mul_cancel₀ _ h
  have e2 : err θ τ a t / τ ^ 2 = θ * ((1 + a / τ ^ 2) ^ t - 1) := by
    unfold err; rw [mul_right_comm, mul_div_cancel_right₀ _ h]
  rw [e2]
  unfold err
  rw [pow_succ]
  linear_combination θ * (1 + a / τ ^ 2) ^ t * e1

lemma err_nonneg {θ τ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a) (t : ℕ) : 0 ≤ err θ τ a t := by
  have : (1 : ℝ) ≤ (1 + a / τ ^ 2) ^ t := one_le_pow₀ (by
    have : 0 ≤ a / τ ^ 2 := by positivity
    linarith)
  exact mul_nonneg (by positivity) (sub_nonneg.2 this)

lemma err_le {θ τ a : ℝ} (hθ : 0 ≤ θ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ha : 0 ≤ a) {t : ℕ}
    (ht : t * a ≤ 1) : err θ τ a t ≤ θ * Real.exp (1 / τ ^ 2) := by
  have h1 : (1 + a / τ ^ 2) ^ t ≤ Real.exp (1 / τ ^ 2) := by
    have h2 : 1 + a / τ ^ 2 ≤ Real.exp (a / τ ^ 2) := by
      linarith [Real.add_one_le_exp (a / τ ^ 2)]
    refine (pow_le_pow_left₀ (by positivity) h2 t).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ht (by positivity)
  have h3 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
  have h4 := Real.exp_pos (1 / τ ^ 2)
  unfold err
  calc θ * τ ^ 2 * ((1 + a / τ ^ 2) ^ t - 1) ≤ θ * τ ^ 2 * Real.exp (1 / τ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ θ * 1 * Real.exp (1 / τ ^ 2) := by gcongr
    _ = _ := by rw [mul_one]

/-- The constants of the packing argument. -/
lemma constants {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ E δ α : ℝ, 0 < E ∧ E ≤ τ ∧ 1 / (2 + ε) + E / τ ≤ 1 / (2 + ε / 2) ∧ 0 < δ ∧ δ < 1 ∧
      0 < α ∧ α ≤ τ ∧ (δ / τ + α / (2 * τ ^ 2) + 2 * δ) * Real.exp (1 / τ ^ 2) ≤ E := by
  have g0 : 0 < 1 / (2 + ε / 2) - 1 / (2 + ε) :=
    sub_pos.2 (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  have g1 : 1 / (2 + ε / 2) - 1 / (2 + ε) ≤ 1 := by
    have h1 : 1 / (2 + ε / 2) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 : 0 < 1 / (2 + ε) := by positivity
    linarith
  set E := τ * (1 / (2 + ε / 2) - 1 / (2 + ε)) with hE
  have E0 : 0 < E := mul_pos hτ g0
  have E1 : E ≤ τ := mul_le_of_le_one_right hτ.le g1
  set X := Real.exp (1 / τ ^ 2) with hX
  have X1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have X0 : 0 < X := by linarith
  set γ := E / X with hγ
  have γ0 : 0 < γ := div_pos E0 X0
  have γ1 : γ ≤ τ := (div_le_self E0.le X1).trans E1
  have t2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1.le
  have t2' : 0 < τ ^ 2 := by positivity
  have t3 : γ * τ ^ 2 ≤ γ := mul_le_of_le_one_right γ0.le t2
  refine ⟨E, γ * τ ^ 2 / 8, γ * τ ^ 2, E0, E1, le_of_eq ?_, by positivity, by linarith,
    by positivity, by linarith, ?_⟩
  · rw [hE, mul_div_cancel_left₀ _ hτ.ne']; ring
  · rw [← le_div_iff₀ X0, ← hγ]
    have e1 : γ * τ ^ 2 / 8 / τ = γ / 8 * τ := by field_simp
    have e2 : γ * τ ^ 2 / (2 * τ ^ 2) = γ / 2 := by field_simp
    have e3 : γ / 8 * τ ≤ γ / 8 := mul_le_of_le_one_right (by positivity) hτ1.le
    rw [e1, e2]
    linarith

/-- The arithmetic of the degree bound in a batch. -/
lemma deg_num {D d k u e E τ ε : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (k0 : 0 < k) (u0 : 0 < u)
    (hD : D ≤ d * u / k + e * k) (hd : (2 + ε) * d ≤ k) (E0 : 0 ≤ E) (eE : e ≤ E) (uτ : τ * k ≤ u)
    (hE : 1 / (2 + ε) + E / τ ≤ 1 / (2 + ε / 2)) : D ≤ u / (2 + ε / 2) := by
  have h3 : d * u / k ≤ u * (1 / (2 + ε)) := by
    rw [mul_one_div, div_le_div_iff₀ k0 (by linarith)]
    have := mul_le_mul_of_nonneg_right hd u0.le
    linarith
  have h4 : e * k ≤ u * (E / τ) := by
    rw [← mul_div_assoc, le_div_iff₀ hτ]
    have h1 := mul_le_mul_of_nonneg_right eE (mul_pos hτ k0).le
    have h2 := mul_le_mul_of_nonneg_left uτ E0
    linarith
  have h5 := mul_le_mul_of_nonneg_left hE u0.le
  rw [← mul_one_div]
  linarith

/-- **The packing theorem** for parts of size exactly `k`, with colors given by numbers. -/
theorem packing_equal {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ d : ℕ, (2 + ε) * d ≤ k → ∀ (V ι : Type) [Fintype V] [Fintype ι]
      (G : SimpleGraph V) (part : V → ι), (∀ v, (univ.filter (G.Adj v)).card ≤ d) →
      (∀ i, (piece part univ i).card = k) →
      ∃ (N : ℕ) (U : Finset V) (c : V → ℕ), (N : ℝ) ≤ (1 - η / 4) * k ∧ (∀ v ∉ U, c v < N) ∧
        (∀ v ∉ U, ∀ w ∉ U, v ≠ w → (G.Adj v w ∨ part v = part w) → c v ≠ c w) ∧
        ∀ x, ((tst G part U x).card : ℝ) ≤ η * k := by
  set τ := η / 4 with hτdef
  have hτ : 0 < τ := by positivity
  have hτ1 : τ < 1 := by linarith
  obtain ⟨E, δ, α, E0, Eτ, hE, δ0, δ1, α0, ατ, small⟩ := constants hε hτ hτ1
  set θ := δ / τ + α / (2 * τ ^ 2) + 2 * δ with hθ
  have θ0 : 0 ≤ θ := by positivity
  obtain ⟨s, R, M, hs, hM, H⟩ := batch (ε := ε / 2) (by positivity) δ0 δ1
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge ((s / τ) ^ 2 / δ)
  set B := B₀ + 1 with hBdef
  have hB : 0 < B := Nat.succ_pos _
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hQ : (s / τ : ℝ) ^ 2 ≤ δ * B := by
    rw [div_le_iff₀ δ0] at hB₀
    rw [hBdef]; push_cast; nlinarith
  obtain ⟨k₁, hk₁⟩ := poly_exp (c := δ ^ 2 * (α / 2) / (4 * B ^ 2)) (by positivity) (2 * R + 2)
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge (2 * M / α)
  refine ⟨max (max k₁ k₂) 1, fun k hk d hd V ι _ _ G part hdeg hpart => ?_⟩
  have k1 : k₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have k2 : k₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have k0 : 0 < k := (le_max_right _ _).trans hk
  have k0' : (0 : ℝ) < k := Nat.cast_pos.2 k0
  have kM : 2 * M ≤ α * k := by
    have := hk₂.trans (Nat.cast_le.2 k2)
    rwa [div_le_iff₀ α0, mul_comm (k : ℝ)] at this
  have hpiece : ∀ i, (piece part univ i).card ≤ k := fun i => (hpart i).le
  have dk : d ≤ k := by
    have : (d : ℝ) ≤ k := by
      have := mul_nonneg hε.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      linarith
    exact_mod_cast this
  have hG : ∀ v, (univ.filter (G.Adj v)).card ≤ k := fun v => (hdeg v).trans dk
  set n := ⌊α * k / M⌋₊ with hn
  set q := M * n with hq
  have q1 : (q : ℝ) ≤ α * k := by
    have h := Nat.floor_le (show 0 ≤ α * k / M by positivity)
    rw [← hn, le_div_iff₀ hM'] at h
    rw [hq]; push_cast; linarith
  have q2 : α / 2 * k ≤ q := by
    have h := Nat.lt_floor_add_one (α * k / M)
    rw [← hn, div_lt_iff₀ hM'] at h
    rw [hq]; push_cast; linarith
  have q0 : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) q2
  set a : ℝ := q / k with ha
  have a0 : 0 ≤ a := by positivity
  have run : ∀ t : ℕ, ((t * q : ℕ) : ℝ) ≤ (1 - τ) * k →
      ∃ A c, Stg G part k (t * q) (k - t * q) (err θ τ a t) A c := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨univ, fun _ => 0, ⟨fun v hv => absurd (mem_univ v) hv,
        fun v hv => absurd (mem_univ v) hv, fun i => ?_, fun x => ?_⟩⟩
      · rw [hpart i, Nat.zero_mul, Nat.sub_zero]
      · have : err θ τ a 0 = 0 := by simp [err]
        rw [this, Nat.zero_mul, Nat.sub_zero, mul_div_cancel_right₀ _ k0'.ne', zero_mul, add_zero]
    | succ t ih =>
      intro ht
      have ht' : ((t * q : ℕ) : ℝ) + q ≤ (1 - τ) * k := by
        have : (((t + 1) * q : ℕ) : ℝ) = ((t * q : ℕ) : ℝ) + q := by push_cast; ring
        rwa [this] at ht
      obtain ⟨A, c, st⟩ := ih (by linarith)
      have τk : 0 < τ * k := by positivity
      have tk : t * q ≤ k := by
        have : ((t * q : ℕ) : ℝ) ≤ k := by linarith [mul_pos hτ k0']
        exact_mod_cast this
      set u := k - t * q with hu
      have ur : (u : ℝ) = k - (t * q : ℕ) := by rw [hu, Nat.cast_sub tk]
      have uq : τ * k + q ≤ u := by rw [ur]; linarith
      have uτ : τ * k ≤ u := by linarith
      have u0 : (0 : ℝ) < u := by linarith
      set e := err θ τ a t with he
      have e0 : 0 ≤ e := err_nonneg θ0 a0 t
      have ta : t * a ≤ 1 := by
        rw [ha, ← mul_div_assoc, div_le_one k0']
        have : ((t * q : ℕ) : ℝ) ≤ k := Nat.cast_le.2 tk
        push_cast at this; exact this
      have eE : e ≤ E := (err_le θ0 hτ hτ1.le a0 ta).trans small
      have full : ∀ i, ((piece part A i).card : ℝ) ≤ u + e * k := fun i => by
        have h := st.high (Sum.inl i)
        have h2 : (tst G part univ (Sum.inl i)).card = k := hpart i
        rw [h2, mul_div_cancel_left₀ _ k0'.ne'] at h
        exact h
      have hε2 : 0 < 2 + ε / 2 := by linarith
      obtain ⟨T, pit, hT⟩ := H V ι G part A u k ⌊(u : ℝ) / (2 + ε / 2)⌋₊ n B (u + e * k)
        (Nat.cast_pos.1 u0) st.low full hpiece hG
        (by
          have h := Nat.floor_le (show 0 ≤ (u : ℝ) / (2 + ε / 2) by positivity)
          rw [le_div_iff₀ hε2] at h
          linarith)
        (fun v => by
          refine Nat.le_floor (deg_num hε hτ k0' u0 (st.high (Sum.inr v)) ?_ E0.le eE uτ hE)
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) hd
          exact Nat.cast_le.2 (hdeg v))
        hB
        (by
          refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hQ
          rw [← mul_div_assoc, div_le_div_iff₀ u0 hτ]
          have := mul_le_mul_of_nonneg_left uτ (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
          linarith)
        (by
          refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
            (by positivity)) (hk₁ k k1)
          rw [div_mul_eq_mul_div, mul_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q2 (by positivity))
            (by positivity))
      obtain ⟨A', c', st'⟩ := st.next k0 hτ uτ e0 δ0.le α0.le hpiece hG
        (by have : (q : ℝ) ≤ u := by linarith
            exact_mod_cast this) q1 (K := Fin M × Fin n) (by simp [hq]) T pit hT
      refine ⟨A', c', ?_⟩
      rw [err_succ hτ, Nat.succ_mul, Nat.sub_add_eq]
      exact st'
  set t := ⌊(1 - τ) * k / q⌋₊ with ht
  have t1 : ((t * q : ℕ) : ℝ) ≤ (1 - τ) * k := by
    have h := Nat.floor_le (show 0 ≤ (1 - τ) * k / q from
      div_nonneg (mul_nonneg (by linarith) k0'.le) q0.le)
    rw [← ht, le_div_iff₀ q0] at h
    push_cast; exact h
  have t2 : (1 - τ) * k < (t * q : ℕ) + q := by
    have h := Nat.lt_floor_add_one ((1 - τ) * k / q)
    rw [← ht, div_lt_iff₀ q0] at h
    push_cast; linarith
  obtain ⟨A, c, st⟩ := run t t1
  have tk : t * q ≤ k := by
    have : ((t * q : ℕ) : ℝ) ≤ k := by linarith [mul_pos hτ k0']
    exact_mod_cast this
  refine ⟨t * q, A, c, t1, st.few, st.proper, fun x => (st.high x).trans ?_⟩
  have h1 : ((tst G part univ x).card : ℝ) ≤ k := Nat.cast_le.2 (tst_card hpiece hG x)
  have h2 : ((tst G part univ x).card : ℝ) * (k - t * q : ℕ) / k ≤ (k - t * q : ℕ) := by
    rw [div_le_iff₀ k0', mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have ta : t * a ≤ 1 := by
    rw [ha, ← mul_div_assoc, div_le_one k0']
    have : ((t * q : ℕ) : ℝ) ≤ k := Nat.cast_le.2 tk
    push_cast at this; exact this
  have h3 := mul_le_mul_of_nonneg_right ((err_le θ0 hτ hτ1.le a0 ta).trans small) k0'.le
  rw [Nat.cast_sub tk] at h2 ⊢
  have h4 : η * k = 4 * (τ * k) := by rw [hτdef]; ring
  have h5 := mul_le_mul_of_nonneg_right Eτ k0'.le
  have h6 := mul_le_mul_of_nonneg_right ατ k0'.le
  rw [h4]
  linarith

end
end StrongColorability
