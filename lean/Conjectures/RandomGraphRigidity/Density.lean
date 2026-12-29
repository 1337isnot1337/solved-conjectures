import Conjectures.RandomGraphRigidity.Copies
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Proposition 7

The normalized expected rank `beta κ q M` of a random `M × M` pattern of density `q`, with vectors
in dimension `⌊κ M⌋`, tends to `min q (κ ^ 2)`.
-/

open Finset Filter Topology

namespace RandomGraphRigidity

/-- The limit in Lemma 6: a bounded sequence with the block property tends to its supremum. -/
theorem tendsto_iSup_of_block {b : ℕ → ℝ} (h0 : ∀ M, 0 ≤ b M) (hb : BddAbove (Set.range b))
    (h : ∀ m M M' : ℕ, m * M ≤ M' → ((m * M : ℕ) : ℝ) ^ 2 * b M ≤ (M' : ℝ) ^ 2 * b M')
    (hz : b 0 = 0) : Tendsto b atTop (𝓝 (⨆ M, b M)) := by
  have hβ0 : 0 ≤ ⨆ M, b M := Real.iSup_nonneg h0
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun M => (le_ciSup hb M).trans_lt ha⟩
  obtain ⟨M, hM⟩ := exists_lt_of_lt_ciSup ha
  rcases Nat.eq_zero_or_pos M with rfl | hMp
  · rw [hz] at hM
    exact Eventually.of_forall fun M' => hM.trans_le (h0 M')
  have h1 : Tendsto (fun M' : ℕ => (1 - (M : ℝ) / M') ^ 2 * b M) atTop (𝓝 ((1 - 0) ^ 2 * b M)) :=
    ((tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)).pow 2).mul_const _
  rw [sub_zero, one_pow, one_mul] at h1
  filter_upwards [(tendsto_order.1 h1).1 a hM, eventually_ge_atTop M] with M' h2 h3
  refine h2.trans_le ?_
  have hM' : (0 : ℝ) < M' := Nat.cast_pos.2 (hMp.trans_le h3)
  have h4 := h (M' / M) M M' (Nat.div_mul_le_self _ _)
  have h5 : (M' : ℝ) - M ≤ ((M' / M * M : ℕ) : ℝ) := by
    have h6 := Nat.div_add_mod' M' M
    have h7 := Nat.mod_lt M' hMp
    have : M' ≤ M' / M * M + M := by omega
    have : (M' : ℝ) ≤ ((M' / M * M + M : ℕ) : ℝ) := Nat.cast_le.2 this
    push_cast at this ⊢
    linarith
  have h8 : 0 ≤ (M' : ℝ) - M := sub_nonneg.2 (Nat.cast_le.2 h3)
  have h9 : ((M' : ℝ) - M) ^ 2 * b M ≤ (M' : ℝ) ^ 2 * b M' :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h8 h5 2) (h0 M)).trans h4
  have h10 : (1 - (M : ℝ) / M') ^ 2 * b M = (((M' : ℝ) - M) ^ 2 * b M) / (M' : ℝ) ^ 2 := by
    field_simp
  rw [h10, div_le_iff₀ (by positivity)]
  linarith

/-- The normalized expected rank of a random pattern, `β_M(q)` in the text. -/
noncomputable def beta (κ q : ℝ) (M : ℕ) : ℝ := mean (Fin M) (Fin M) ⌊κ * M⌋₊ q / (M : ℝ) ^ 2

variable {κ q : ℝ}

theorem s_mono_dim {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {k k' : ℕ} (h : k' ≤ k) (E : Finset (R × C)) : s k' E ≤ s k E := by
  have h1 := sum_blk_le (R := R) (C := C) (m := 1) (k := k) (k' := k') (by simpa using h)
    (E.image (pos 0))
  have h2 : blk (0, 0) (E.image (pos (0 : Fin 1))) = E := by
    ext e
    simp only [blk, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨x, hx, hxe⟩
      rwa [← pos_injective 0 (a₁ := x) (a₂ := e) hxe]
    · exact fun he => ⟨e, he, rfl⟩
  rw [Fintype.sum_eq_single (0, 0) (fun x hx => absurd (Subsingleton.elim x _) hx), h2] at h1
  refine h1.trans_eq ?_
  exact s_image (σ := fun r : R => ((0 : Fin 1), r)) (τ := fun c : C => ((0 : Fin 1), c))
    (fun a b h => (Prod.mk.inj h).2) (fun a b h => (Prod.mk.inj h).2) E

/-- The expected rank grows with the pattern and with the dimension. -/
theorem mean_mono {R C R' C' : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    [Fintype R'] [DecidableEq R'] [Fintype C'] [DecidableEq C'] {k k' : ℕ} (h0 : 0 ≤ q)
    (h1 : q ≤ 1) (h : k' ≤ k) {σ : R' → R} {τ : C' → C} (hσ : Function.Injective σ)
    (hτ : Function.Injective τ) : mean R' C' k' q ≤ mean R C k q := by
  unfold mean
  rw [← Ex_preimage q (hσ.prodMap hτ) fun F => (s k' F : ℝ)]
  refine Ex_mono h0 h1 fun F => Nat.cast_le.2 ?_
  refine (s_mono_dim h _).trans ?_
  rw [← s_image hσ hτ]
  refine s_mono fun e he => ?_
  obtain ⟨b, hb, rfl⟩ := mem_image.1 he
  exact (mem_filter.1 hb).2

theorem mean_nonneg {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {k : ℕ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ mean R C k q :=
  Ex_nonneg h0 h1 fun _ => Nat.cast_nonneg _

theorem Ex_card {α : Type*} [Fintype α] [DecidableEq α] (q : ℝ) :
    Ex q (fun F : Finset α => (#F : ℝ)) = q * Fintype.card α := by
  have h1 : ∀ F : Finset α, (#F : ℝ) = ∑ e, ind (e ∈ F) * 1 := fun F => by
    rw [← Finset.sum_subset (subset_univ F) fun e _ he => by rw [ind_false he, zero_mul],
      Finset.sum_congr rfl fun e he => by rw [ind_true he, one_mul]]
    simp
  simp only [h1]
  rw [Ex_sum]
  simp only [Ex_mem q _ fun _ => 1, Ex_const]
  simp [mul_comm]

theorem mean_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {k : ℕ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : mean R C k q ≤ q * (Fintype.card R * Fintype.card C) := by
  have h := Ex_card (α := R × C) q
  rw [Fintype.card_prod, Nat.cast_mul] at h
  rw [← h]
  exact Ex_mono h0 h1 fun F => Nat.cast_le.2 (s_le_card F)

/-- The blocks of a random pattern. -/
theorem mul_mean_le {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {k k' m : ℕ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hk : m * k' ≤ k) :
    (m * m : ℝ) * mean R C k' q ≤ mean (Fin m × R) (Fin m × C) k q := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using mean_nonneg h0 h1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (blk_cl_le (R := R) (C := C) h0 h1 hk ⟨0, hm⟩)
  unfold mean
  rw [← Ex_preimage q (pos_injective (⟨0, hm⟩ : Fin m)) fun F => (s k' F : ℝ)]
  refine Ex_mono h0 h1 fun F => Nat.cast_le.2 (s_mono fun e he => ?_)
  simp only [mem_filter, mem_univ, true_and, blk] at he ⊢
  exact subset_cl F he

theorem beta_nonneg (h0 : 0 ≤ q) (h1 : q ≤ 1) (M : ℕ) : 0 ≤ beta κ q M :=
  div_nonneg (mean_nonneg h0 h1) (sq_nonneg _)

theorem beta_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (hκ : 0 ≤ κ) (M : ℕ) : beta κ q M ≤ min q (κ ^ 2) := by
  refine le_min (div_le_of_le_mul₀ (sq_nonneg _) h0 ?_)
    (div_le_of_le_mul₀ (sq_nonneg _) (sq_nonneg _) ?_)
  · refine (mean_le h0 h1).trans_eq ?_
    rw [Fintype.card_fin, sq]
  · have h : ∀ F : Finset (Fin M × Fin M), (s ⌊κ * M⌋₊ F : ℝ) ≤ κ ^ 2 * (M : ℝ) ^ 2 := by
      intro F
      have h2 : (s ⌊κ * M⌋₊ F : ℝ) ≤ ((⌊κ * M⌋₊ * ⌊κ * M⌋₊ : ℕ) : ℝ) := Nat.cast_le.2 (s_le_sq F)
      have h3 : (⌊κ * M⌋₊ : ℝ) ≤ κ * M := Nat.floor_le (by positivity)
      push_cast at h2
      have h4 : (0 : ℝ) ≤ (⌊κ * M⌋₊ : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (Ex_mono h0 h1 h).trans_eq (Ex_const q _)

theorem floor_mul_le (hκ : 0 ≤ κ) (m M M' : ℕ) (h : m * M ≤ M') :
    m * ⌊κ * M⌋₊ ≤ ⌊κ * M'⌋₊ := by
  refine Nat.le_floor ?_
  have h1 : (⌊κ * M⌋₊ : ℝ) ≤ κ * M := Nat.floor_le (by positivity)
  have h2 : ((m * M : ℕ) : ℝ) ≤ M' := Nat.cast_le.2 h
  push_cast at h2 ⊢
  calc (m : ℝ) * ⌊κ * M⌋₊ ≤ m * (κ * M) := by gcongr
    _ = κ * (m * M) := by ring
    _ ≤ κ * M' := by gcongr

/-- The block property of `beta`. -/
theorem beta_block (h0 : 0 ≤ q) (h1 : q ≤ 1) (hκ : 0 ≤ κ) (m M M' : ℕ) (h : m * M ≤ M') :
    ((m * M : ℕ) : ℝ) ^ 2 * beta κ q M ≤ (M' : ℝ) ^ 2 * beta κ q M' := by
  have h2 := mul_mean_le (R := Fin M) (C := Fin M) h0 h1 (floor_mul_le hκ m M M' h)
  have hi : Function.Injective fun x : Fin m × Fin M => Fin.castLE h (finProdFinEquiv x) :=
    (Fin.castLE_injective h).comp finProdFinEquiv.injective
  have h3 := h2.trans (mean_mono h0 h1 le_rfl hi hi)
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using mul_nonneg (sq_nonneg (M' : ℝ)) (beta_nonneg h0 h1 M')
  rcases Nat.eq_zero_or_pos M' with rfl | hM'
  · have : m * M = 0 := by omega
    simp [this]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hM0' : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM'.ne'
  unfold beta
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hM0')]
  refine le_trans (le_of_eq ?_) h3
  push_cast
  field_simp

theorem beta_bdd (h0 : 0 ≤ q) (h1 : q ≤ 1) (hκ : 0 ≤ κ) : BddAbove (Set.range (beta κ q)) :=
  ⟨min q (κ ^ 2), by rintro _ ⟨M, rfl⟩; exact beta_le h0 h1 hκ M⟩

/-- **Lemma 6** (the limit exists and is the supremum), for constant densities. -/
theorem beta_tendsto_iSup (h0 : 0 ≤ q) (h1 : q ≤ 1) (hκ : 0 ≤ κ) :
    Tendsto (beta κ q) atTop (𝓝 (⨆ M, beta κ q M)) :=
  tendsto_iSup_of_block (beta_nonneg h0 h1) (beta_bdd h0 h1 hκ) (beta_block h0 h1 hκ)
    (by simp [beta])

theorem floor_div_tendsto (hκ : 0 ≤ κ) :
    Tendsto (fun M : ℕ => (⌊κ * M⌋₊ : ℝ) / M) atTop (𝓝 κ) :=
  (tendsto_nat_floor_mul_div_atTop hκ).comp tendsto_natCast_atTop_atTop

theorem le_iSup_beta (h0 : 0 < q) (h1 : q < 1) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    min q (κ ^ 2) ≤ ⨆ M, beta κ q M := by
  set β := ⨆ M, beta κ q M with hβ
  have hle : ∀ M, beta κ q M ≤ β := le_ciSup (beta_bdd h0.le h1.le hκ0.le)
  have hβ0 : 0 ≤ β := (beta_nonneg h0.le h1.le 0).trans (hle 0)
  by_contra hcon
  have hβq : β < q := lt_of_not_ge fun h => hcon ((min_le_left _ _).trans h)
  apply hcon
  refine (min_le_right _ _).trans ?_
  set θ := 1 - β / q with hθ
  have hθ0 : 0 < θ := by rw [hθ, sub_pos, div_lt_one h0]; exact hβq
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [div_nonneg hβ0 h0.le]
  -- one block size
  have key : ∀ M J : ℕ, 0 < M → ((⌊κ * M⌋₊ : ℝ) / M) ^ 2 - (1 - θ / 2) ^ J ≤
      beta κ q M + J * (β - beta κ q M) := by
    intro M J hM
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
    set p := (1 - q) ^ (Fintype.card (Fin M) * Fintype.card (Fin M) - 1) with hp
    have hp0 : 0 < p := pow_pos (by linarith) _
    obtain ⟨m, hm⟩ := exists_nat_gt (4 / (p * θ ^ 2))
    have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    have hmn : 0 < m := Nat.cast_pos.1 hm0
    set k := ⌊κ * ((m * M : ℕ) : ℝ)⌋₊ with hk
    have hkM : m * ⌊κ * M⌋₊ ≤ k := floor_mul_le hκ0.le m M (m * M) le_rfl
    have hmean : mean (Fin m × Fin M) (Fin m × Fin M) k q ≤ β * (m * M) ^ 2 := by
      have h2 := mean_mono (R := Fin (m * M)) (C := Fin (m * M)) h0.le h1.le (le_refl k)
        (finProdFinEquiv (m := m) (n := M)).injective (finProdFinEquiv (m := m) (n := M)).injective
      have h3 := hle (m * M)
      unfold beta at h3
      rw [div_le_iff₀ (by push_cast; positivity)] at h3
      push_cast at h3
      refine h2.trans (le_trans (le_of_eq ?_) h3)
      rw [hk]; push_cast; rfl
    let o : Fin m := ⟨0, hmn⟩
    have hφ : ∀ e : Fin M × Fin M, θ / 2 ≤ Ex q fun F => ind (pos o e ∈ cl k
        (F \ block (Fin M) (Fin M) o)) := by
      intro e
      set ψ := Ex q fun F => ind (pos o e ∈ cl k (F \ block (Fin M) (Fin M) o)) with hψ
      have h2 := psi_ge (k := k) h0.le h1.le o e
      set χ := Ex q (fun F => ind (pos o e ∈ cl k (F \ {pos o e}))) with hχ
      have h3 := coloop_le (k := k) h0.le h1.le (pos o e)
      simp only [ind_not] at h3
      rw [Ex_sub, Ex_const, ← hχ] at h3
      simp only [Fintype.card_prod, Fintype.card_fin] at h3
      have h4 : θ ≤ χ := by
        have h5 := h3.trans hmean
        push_cast at h5
        have h6 : q * (1 - χ) * (m * M) ^ 2 ≤ β * (m * M) ^ 2 := by linarith
        have h7 := le_of_mul_le_mul_right h6 (by positivity)
        rw [hθ, sub_le_comm, le_div_iff₀ h0]
        linarith
      by_contra hc
      push Not at hc
      have h5 : (θ / 2) ^ 2 < (χ - ψ) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
      rw [div_lt_iff₀ (by positivity)] at hm
      have h6 : 0 < (m : ℝ) * p := by positivity
      have h7 := mul_lt_mul_of_pos_left h5 h6
      nlinarith
    have hkR : ⌊κ * M⌋₊ ≤ Fintype.card (Fin M) := by
      rw [Fintype.card_fin]
      refine Nat.floor_le_of_le ?_
      nlinarith
    have hc := core h0.le h1.le hkM hkR hkR o (by linarith) hφ J
    simp only [Fintype.card_fin] at hc
    have h8 : mean (Fin m × Fin M) (Fin m × Fin M) k q / (m * m) ≤ β * M ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hb : mean (Fin M) (Fin M) ⌊κ * M⌋₊ q = beta κ q M * M ^ 2 := by
      unfold beta; field_simp
    rw [hb] at hc
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h9 := mul_le_mul_of_nonneg_left (sub_le_sub_right h8 (beta κ q M * M ^ 2)) hJ
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < M ^ 2 by positivity)
    have h10 : ((⌊κ * M⌋₊ : ℝ) / M) ^ 2 * M ^ 2 = ⌊κ * M⌋₊ * ⌊κ * M⌋₊ := by
      field_simp
    rw [sub_mul, h10]
    linarith
  have hlim : ∀ J : ℕ, κ ^ 2 - (1 - θ / 2) ^ J ≤ β := by
    intro J
    have h2 := beta_tendsto_iSup h0.le h1.le hκ0.le
    rw [← hβ] at h2
    have h3 : Tendsto (fun M => beta κ q M + J * (β - beta κ q M)) atTop
        (𝓝 (β + J * (β - β))) := h2.add ((tendsto_const_nhds.sub h2).const_mul _)
    rw [sub_self, mul_zero, add_zero] at h3
    have h4 := ((floor_div_tendsto hκ0.le).pow 2).sub_const ((1 - θ / 2) ^ J)
    refine le_of_tendsto_of_tendsto h4 h3 ?_
    filter_upwards [eventually_gt_atTop 0] with M hM using key M J hM
  have h5 : Tendsto (fun J : ℕ => κ ^ 2 - (1 - θ / 2) ^ J) atTop (𝓝 (κ ^ 2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
  rw [sub_zero] at h5
  exact le_of_tendsto' h5 hlim

/-- **Proposition 7.** -/
theorem beta_tendsto (h0 : 0 ≤ q) (h1 : q ≤ 1) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    Tendsto (beta κ q) atTop (𝓝 (min q (κ ^ 2))) := by
  have h2 := beta_tendsto_iSup h0 h1 hκ0.le
  have h3 : ⨆ M, beta κ q M = min q (κ ^ 2) := by
    refine le_antisymm (ciSup_le (beta_le h0 h1 hκ0.le)) ?_
    rcases h0.eq_or_lt with rfl | h0'
    · exact (min_le_left _ _).trans (Real.iSup_nonneg (beta_nonneg le_rfl h1))
    refine le_of_forall_lt fun c hc => ?_
    have hcq : max c 0 < min q (κ ^ 2) := max_lt hc (lt_min h0' (by positivity))
    obtain ⟨q', h4, h5⟩ := exists_between (hcq.trans_le (min_le_left _ _))
    have h6 : 0 < q' := (le_max_right _ _).trans_lt h4
    have h7 := le_iSup_beta h6 (h5.trans_le h1) hκ0 hκ1
    refine lt_of_lt_of_le (lt_min ((le_max_left c 0).trans_lt h4) (hc.trans_le (min_le_right _ _)))
      (h7.trans (ciSup_mono (beta_bdd h0 h1 hκ0.le) fun M => ?_))
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact Ex_mono_param h6.le h5.le h1 fun F G hFG => Nat.cast_le.2 (s_mono hFG)
  rwa [h3] at h2

end RandomGraphRigidity
