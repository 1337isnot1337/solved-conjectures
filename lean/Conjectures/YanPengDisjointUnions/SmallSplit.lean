import Conjectures.YanPengDisjointUnions.Small
import Mathlib.Data.Nat.Choose.Cast

/-!
# Very unequal orders: choosing the small set
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

theorem Dp_anti (k : ℕ) {δ δ' : ℝ} (h0 : 0 ≤ δ) (h : δ ≤ δ') (h1 : k * δ' ≤ 1) :
    Dp k δ' ≤ Dp k δ := by
  induction k with
  | zero => simp [Dp]
  | succ k ih =>
    push_cast at h1
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : k * δ ≤ k * δ' := by gcongr
    have h3 : 0 ≤ δ' := h0.trans h
    have := (Dp_bounds k h0 (by linarith)).1
    rw [Dp_succ, Dp_succ]
    exact mul_le_mul (ih (by linarith)) (by linarith) (by linarith) this

theorem Dp_ge_pow (k : ℕ) {δ β : ℝ} (h0 : 0 ≤ δ) (hβ : 0 ≤ β) (h : β ≤ 1 - k * δ) :
    β ^ k ≤ Dp k δ := by
  induction k with
  | zero => simp [Dp]
  | succ k ih =>
    push_cast at h
    rw [Dp_succ, pow_succ]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact mul_le_mul (ih (by linarith)) (by linarith) hβ
      ((by positivity : (0 : ℝ) ≤ β ^ k).trans (ih (by linarith)))

/-- The gap between consecutive clique values. -/
theorem Dp_gap {r : ℕ} (hr : 3 ≤ r) {a : ℝ} (ha : r ≤ a) :
    (1 / r : ℝ) ^ r / a ^ 2 ≤ Dp r (1 / a) - Dp r (1 / (a - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  push_cast at ha ⊢
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hd : 1 / a ≤ 1 / (a - 1) := by gcongr; linarith
  have hk1 : k * (1 / (a - 1)) ≤ 1 := by rw [mul_one_div, div_le_one ha1]; linarith
  have h1 := Dp_anti k (by positivity : 0 ≤ 1 / a) hd hk1
  have h2 : (1 / (k + 1) : ℝ) ^ k ≤ Dp k (1 / a) := by
    apply Dp_ge_pow k (by positivity) (by positivity)
    have : k * (1 / a) ≤ k * (1 / (k + 1)) := by gcongr
    have e : (k : ℝ) * (1 / (k + 1)) = 1 - 1 / (k + 1) := by field_simp; ring
    linarith
  rw [Dp_succ, Dp_succ]
  have h3 : 0 ≤ 1 - k * (1 / (a - 1)) := by linarith
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  have h5 : Dp k (1 / a) * (1 - k * (1 / a)) - Dp k (1 / a) * (1 - k * (1 / (a - 1))) =
      Dp k (1 / a) * (k / (a * (a - 1))) := by field_simp; ring
  have h6 : 1 / a ^ 2 ≤ k / (a * (a - 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h7 : (1 / (k + 1) : ℝ) ^ (k + 1) / a ^ 2 ≤ Dp k (1 / a) * (k / (a * (a - 1))) := by
    have e1 : (1 / (k + 1) : ℝ) ^ (k + 1) ≤ (1 / (k + 1) : ℝ) ^ k :=
      pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        (Nat.le_succ k)
    calc _ = (1 / (k + 1) : ℝ) ^ (k + 1) * (1 / a ^ 2) := by ring
      _ ≤ Dp k (1 / a) * (k / (a * (a - 1))) := by 
          have := e1.trans h2
          have : 0 ≤ Dp k (1 / a) := le_trans (by positivity) this
          gcongr
  linarith

/-- A set with few missing edges is dense with uniform weights. -/
theorem dense_uniform {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 3 ≤ r)
    (E : Finset (Finset V)) (A : Finset V) (hA : r ≤ A.card)
    (h : r.factorial * ((E.filter (fun e => e ⊆ A)).card : ℝ) <
      (1 / r : ℝ) ^ r * (A.card : ℝ) ^ (r - 2)) : Dense r E A (A.card - 1) := by
  obtain ⟨c, -, hEx, -⟩ := Ex_bounds (zero_le_one : (0 : ℝ) ≤ 1) hr
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  have hs : ss A (fun _ => (1 : ℝ)) = A.card := by unfold ss; simp
  have hC := CC_ge hr
  refine ⟨fun _ => 1, fun _ => zero_le_one, by rw [hs]; exact hA0, ?_⟩
  have hU : UU A (fun _ => (1 : ℝ)) = 0 := by unfold UU mm; simp
  have hM : MM A (fun _ => (1 : ℝ)) = 0 := by unfold MM mm; simp
  have h1 := hEx A (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (by rw [hs]; exact_mod_cast (by omega : 1 ≤ A.card))
  rw [hU, zero_div, mul_zero] at h1
  have h2 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
  unfold Ex at h2
  rw [hM, hs, sub_zero, div_eq_zero_iff, mul_eq_zero] at h2
  have h3 : II r A (fun _ => (1 : ℝ)) / (A.card : ℝ) ^ r = Dp r (1 / A.card) := by
    rcases h2 with (h2 | h2) | h2
    · exact absurd h2 (by positivity)
    · linarith
    · linarith
  have h4 := Dp_gap hr (a := A.card) (by exact_mod_cast hA)
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one]
  rw [hs, sub_div, h3]
  have h5 : r.factorial * ((E.filter (fun e => e ⊆ A)).card : ℝ) / (A.card : ℝ) ^ r <
      (1 / r : ℝ) ^ r / (A.card : ℝ) ^ 2 := by
    have : (A.card : ℝ) ^ r = (A.card : ℝ) ^ (r - 2) * (A.card : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [this, div_lt_div_iff₀ (by positivity) (by positivity)]
    have := mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < (A.card : ℝ) ^ 2)
    linarith
  linarith

/-- Missing edges together with a weighted point. -/
def KK {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) (κ : V → ℝ)
    (z : V → ℝ) : ℝ :=
  pol (E ×ˢ (univ : Finset V)) (fun x => insert x.2 x.1) (fun x => κ x.2) z

theorem KK_ind {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) (κ : V → ℝ)
    (A : Finset V) : KK E κ (ind A) =
      ((E.filter (fun e => e ⊆ A)).card : ℝ) * ∑ i ∈ A, κ i := by
  unfold KK pol
  rw [sum_product, card_filter]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_ind κ A, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_ind]
  unfold ind
  by_cases h1 : i ∈ A <;> by_cases h2 : e ⊆ A <;> simp [insert_subset_iff, h1, h2]

/-- Bounding the expected number of missing edges together with a weighted point. -/
theorem KK_le {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (E : Finset (Finset V))
    (hE : ∀ e ∈ E, e.card = r) {κ w z : V → ℝ} (hκ : ∀ i, 0 ≤ κ i) {q S T : ℝ} (hq : 0 ≤ q)
    (hz0 : ∀ i, 0 ≤ z i) (hz : ∀ i, z i ≤ q * w i)
    (hS : ∑ e ∈ E, ∏ i ∈ e, w i ≤ S)
    (hT : ∀ i, 0 < w i → ∑ e ∈ E.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, w k ≤ T) :
    KK E κ z ≤ (∑ i, κ i * z i) * (q ^ r * S + q ^ (r - 1) * T) := by
  unfold KK pol
  rw [sum_product, sum_comm, sum_mul]
  refine sum_le_sum fun i _ => ?_
  dsimp only
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hκ i)
  rcases (hz0 i).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    refine le_of_eq (sum_eq_zero fun e _ => prod_eq_zero (mem_insert_self i e) h0.symm)
  have hw0 : ∀ k, 0 ≤ q * w k := fun k => (hz0 k).trans (hz k)
  have hwi : 0 < w i := by
    have := lt_of_lt_of_le h0 (hz i)
    exact pos_of_mul_pos_right this hq
  have hprod : ∀ s : Finset V, ∏ k ∈ s, z k ≤ q ^ s.card * ∏ k ∈ s, w k := by
    intro s
    calc ∏ k ∈ s, z k ≤ ∏ k ∈ s, (q * w k) := prod_le_prod₀ (fun k _ => hz0 k) (fun k _ => hz k)
      _ = _ := by rw [prod_mul_distrib, prod_const]
  have hterm : ∀ e ∈ E, ∏ k ∈ insert i e, z k ≤ z i * (q ^ r * ∏ k ∈ e, w k) +
      (if i ∈ e then z i * (q ^ (r - 1) * ∏ k ∈ e.erase i, w k) else 0) := by
    intro e he
    have hpe : 0 ≤ q ^ r * ∏ k ∈ e, w k := by
      rw [← hE e he, ← prod_const, ← prod_mul_distrib]; exact prod_nonneg fun k _ => hw0 k
    by_cases hi : i ∈ e
    · simp only [hi, ite_true, insert_eq_of_mem hi]
      rw [← mul_prod_erase e z hi]
      have h1 := hprod (e.erase i)
      rw [card_erase_of_mem hi, hE e he] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h0.le
      have := mul_nonneg h0.le hpe
      linarith
    · simp only [hi, ite_false, add_zero]
      rw [prod_insert hi]
      have h1 := hprod e
      rw [hE e he] at h1
      exact mul_le_mul_of_nonneg_left h1 h0.le
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have := hT i hwi
  gcongr

set_option maxHeartbeats 1000000 in
/-- Splitting when the smaller order is a small proportion and the gain is bounded. -/
theorem split_small {r : ℕ} (hr : 3 ≤ r) {K c₀ : ℝ} (hK : 0 ≤ K) (hc₀ : 1 ≤ c₀) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (N P : ℝ) (w : V → ℝ)
      (E : Finset (Finset V)) (a : ℕ) (p : ℝ), Cfg r N P w E → Est c₀ r N P w E → r ≤ a →
      (a : ℝ) = p * N → p ≤ p₀ → p * MM univ w ≤ K →
      ∃ A B : Finset V, Disjoint A B ∧ Dense r E A (p * N - 1) ∧ Dense r E B ((1 - p) * N) := by
  obtain ⟨c, p1, hc, hp1, hgain⟩ := gain_compl hr hc₀
  have hC := CC_ge hr
  set C := CC r
  have hC0 : 0 < C := by linarith
  set cg : ℝ := (1 / r : ℝ) ^ r with hcg
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hcg0 : 0 < cg := by positivity
  set c8 : ℝ := 2 * (1 + C) * c₀ * (C / cg * 2 ^ r * (2 * K + c₀)) with hc8
  have hc80 : 0 ≤ c8 := by positivity
  set c9 : ℝ := 2 * C + 3 * c * c₀ + c8 + c + 1 with hc9
  have hc90 : 0 < c9 := by positivity
  refine ⟨min (min p1 1) (1 / (2 * c9)), by positivity, ?_⟩
  intro V _ _ N P w E a p h hE ha hap hp hpK
  have hpp1 : p ≤ p1 := hp.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hpp2 : p ≤ 1 := hp.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hpp3 : p * c9 ≤ 1 / 2 := by
    have := hp.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set M := MM univ w with hM
  have hM0 : 0 < M := hE.M0
  have hMN : M ≤ N := by
    rw [← h.sum]
    refine sum_le_sum fun i _ => ?_
    unfold mm; nlinarith [mul_nonneg (h.w0 i) (h.w0 i)]
  have hN0 : 0 < N := by linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hpN : 1 ≤ p * N := by linarith
  have hp0 : 0 < p := pos_of_mul_pos_left (by linarith) hN0.le
  have hiN : 1 / N ≤ p := by rw [div_le_iff₀ hN0]; exact hpN
  have hell : ∀ e, 0 ≤ ell r N w e := fun e => ell_nonneg hr hN0 h.w0 e
  -- sampling fractions
  set v : V → ℝ := fun i => max 0 (w i * (2 - w i)) with hv
  have hv0 : ∀ i, 0 ≤ v i := fun i => le_max_left _ _
  have hv1 : ∀ i, v i ≤ 1 := fun i => max_le zero_le_one (by nlinarith [sq_nonneg (w i - 1)])
  have hv2 : ∀ i, v i ≤ 2 * w i := fun i =>
    max_le (by linarith [h.w0 i]) (by nlinarith [h.w0 i, sq_nonneg (w i)])
  have hv3 : ∀ i, w i + mm w i ≤ v i := fun i => by
    have := le_max_right 0 (w i * (2 - w i)); unfold mm; simp only [hv]; linarith
  set Z := ∑ i, v i with hZ
  have hZ1 : N ≤ Z := by
    have : ∑ i, (w i + mm w i) ≤ Z := sum_le_sum fun i _ => hv3 i
    rw [sum_add_distrib] at this
    have e1 : ∑ i, w i = N := h.sum
    have e2 : ∑ i, mm w i = M := rfl
    linarith
  have hZ2 : Z ≤ 2 * N := by
    rw [← h.sum]; unfold ss; rw [mul_sum]; exact sum_le_sum fun i _ => hv2 i
  have hZ0 : 0 < Z := by linarith
  set z : V → ℝ := fun i => a / Z * v i with hz
  have haZ : a / Z ≤ p := by
    rw [div_le_iff₀ hZ0, hap]; gcongr
  have haZ0 : 0 ≤ a / Z := by positivity
  have hz0 : ∀ i, 0 ≤ z i := fun i => mul_nonneg haZ0 (hv0 i)
  have hzp : ∀ i, z i ≤ p := fun i => by
    calc z i ≤ p * 1 := mul_le_mul haZ (hv1 i) (hv0 i) hp0.le
      _ = p := mul_one p
  have hzw : ∀ i, z i ≤ 2 * p * w i := fun i => by
    calc z i ≤ p * (2 * w i) := mul_le_mul haZ (hv2 i) (hv0 i) hp0.le
      _ = _ := by ring
  have hzs : ∑ i, 1 * z i = a := by
    simp only [one_mul, hz]; rw [← mul_sum, ← hZ]; field_simp
  have hcube : Cube z := fun i => ⟨hz0 i, (hzp i).trans hpp2⟩
  set Y : V → ℝ := fun i => 1 - w i ^ 2 with hY
  set τ : ℝ := cg * (a : ℝ) ^ (r - 2) / r.factorial with hτ
  have hτ0 : 0 < τ := by positivity
  set lin : V → ℝ := fun i => c / N * (|mm w i| + |1 - w i|) - Y i with hlin
  have hsup : Super (fun x => (∑ i, lin i * x i + RR r N w E x) +
      1 / τ * KK E (fun i => |Y i|) x) :=
    ((Super.linear lin).add (Super.pol fun x _ => hell x.1)).add
      ((Super.pol fun x _ => abs_nonneg _).smul (by positivity))
  obtain ⟨A, hA1, hA2⟩ := round_exists hsup (c := fun _ => 1) (fun _ => zero_le_one) one_pos
    (fun _ => le_rfl) _ z rfl hcube
  have hAc : A.card = a := by
    rw [hzs, sum_const, nsmul_eq_mul, mul_one] at hA2
    have h1 := abs_lt.1 hA2
    have h2 : (A.card : ℤ) - a < 1 := by exact_mod_cast h1.2
    have h3 : (-1 : ℤ) < (A.card : ℤ) - a := by exact_mod_cast h1.1
    omega
  have hAcR : (A.card : ℝ) = a := by exact_mod_cast hAc
  -- the initial value
  have hmmz : ∀ i, z i * |1 - w i| ≤ 2 * p * |mm w i| := fun i => by
    calc _ ≤ 2 * p * w i * |1 - w i| := mul_le_mul_of_nonneg_right (hzw i) (abs_nonneg _)
      _ = _ := by unfold mm; rw [abs_mul, abs_of_nonneg (h.w0 i)]; ring
  have hU0 : 0 ≤ UU univ w := UU_nonneg _ _
  have i1 : p * M ≤ ∑ i, Y i * z i := by
    have e1 : ∀ i, 2 * mm w i ≤ v i * Y i := by
      intro i
      simp only [hv, hY]; unfold mm
      have h0 := h.w0 i
      rcases le_total (w i) 2 with h1 | h1
      · rw [max_eq_right (mul_nonneg h0 (by linarith))]
        have : w i * (2 - w i) * (1 - w i ^ 2) =
          2 * (w i * (1 - w i)) + (w i * (1 - w i)) ^ 2 := by ring
        rw [this]; linarith [sq_nonneg (w i * (1 - w i))]
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)), zero_mul]
        nlinarith
    have e2 : ∑ i, Y i * z i = a / Z * ∑ i, v i * Y i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [hz]; ring
    have e3 : 2 * M ≤ ∑ i, v i * Y i := by
      rw [hM]; unfold MM; rw [mul_sum]; exact sum_le_sum fun i _ => e1 i
    have e4 : a / (2 * N) ≤ a / Z := by gcongr
    have e5 : p * M = a / (2 * N) * (2 * M) := by rw [hap]; field_simp
    rw [e2, e5]; gcongr
  have i2 : ∑ i, c / N * (|mm w i| + |1 - w i|) * z i ≤ 3 * c * c₀ * (p ^ 2 * M) := by
    have e1 : ∀ i, c / N * (|mm w i| + |1 - w i|) * z i ≤ c / N * (3 * p) * |mm w i| := by
      intro i
      have q1 := mul_le_mul_of_nonneg_left (hzp i) (abs_nonneg (mm w i))
      have q2 := hmmz i
      have q3 : (|mm w i| + |1 - w i|) * z i ≤ 3 * p * |mm w i| := by linarith
      have := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ c / N)
      linarith
    calc _ ≤ ∑ i, c / N * (3 * p) * |mm w i| := sum_le_sum fun i _ => e1 i
      _ = c * (1 / N) * (3 * p) * UU univ w := by unfold UU; rw [← mul_sum]; ring
      _ ≤ c * p * (3 * p) * (c₀ * M) := by gcongr; exact hE.U
      _ = _ := by ring
  have i3 : RR r N w E z ≤ 2 * C * (p ^ 2 * M) := by
    unfold RR pol
    rw [sum_sigma]
    have e1 : ∀ e ∈ E, ∑ f ∈ powersetCard 2 e, ell r N w e * ∏ l ∈ f, z l ≤
        C * p ^ 2 * ell r N w e := by
      intro e he
      calc _ ≤ ∑ _f ∈ powersetCard 2 e, ell r N w e * p ^ 2 := by
            refine sum_le_sum fun f hf => mul_le_mul_of_nonneg_left ?_ (hell e)
            rw [← (mem_powersetCard.1 hf).2, ← prod_const]
            exact prod_le_prod₀ (fun l _ => hz0 l) (fun l _ => hzp l)
        _ = _ := by
            rw [sum_const, card_powersetCard, h.card e he, nsmul_eq_mul, Nat.cast_choose_two]
            simp only [C]; unfold CC; ring
    calc _ ≤ ∑ e ∈ E, C * p ^ 2 * ell r N w e := sum_le_sum e1
      _ = C * p ^ 2 * QQ r N w E univ := by
          unfold QQ; rw [pol_ind, filter_true_of_mem (fun e _ => subset_univ _), mul_sum]
      _ ≤ C * p ^ 2 * (2 * M) := by gcongr; exact hE.q
      _ = _ := by ring
  have hNr0 : 0 < N ^ (r - 2) := by positivity
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have i4 : 1 / τ * KK E (fun i => |Y i|) z ≤ c8 * p * (p * M) := by
    have k1 := KK_le E h.card (κ := fun i => |Y i|) (w := w) (z := z)
      (fun i => abs_nonneg _) (q := 2 * p) (S := C * N ^ (r - 2) * (2 * M) / r.factorial)
      (T := C * N ^ (r - 2) * c₀ / r.factorial) (by positivity) hz0 hzw ?_ ?_
    · have k2 : ∑ i, |Y i| * z i ≤ 2 * p * (1 + C) * (c₀ * M) := by
        have e1 : ∀ i, |Y i| * z i ≤ 2 * p * (1 + C) * |mm w i| := by
          intro i
          have q1 : |Y i| = |1 - w i| * (1 + w i) := by
            simp only [hY]
            rw [show 1 - w i ^ 2 = (1 - w i) * (1 + w i) by ring, abs_mul,
              abs_of_nonneg (by linarith [h.w0 i] : 0 ≤ 1 + w i)]
          have q2 := mul_le_mul (hmmz i) (by linarith [h.wW i] : 1 + w i ≤ 1 + C)
            (by linarith [h.w0 i]) (by positivity)
          rw [q1]; linarith
        calc _ ≤ ∑ i, 2 * p * (1 + C) * |mm w i| := sum_le_sum fun i _ => e1 i
          _ = 2 * p * (1 + C) * UU univ w := by unfold UU; rw [← mul_sum]
          _ ≤ _ := by gcongr; exact hE.U
      have k3 : (2 * p) ^ r * (C * N ^ (r - 2) * (2 * M) / r.factorial) +
          (2 * p) ^ (r - 1) * (C * N ^ (r - 2) * c₀ / r.factorial) ≤
          τ * (C / cg * 2 ^ r * (2 * K + c₀) * p) := by
        have e1 : (2 * p) ^ r = 2 ^ r * (p ^ (r - 2) * p ^ 2) := by
          rw [mul_pow, ← pow_add]; congr 2; omega
        have e2 : (2 * p) ^ (r - 1) ≤ 2 ^ r * (p ^ (r - 2) * p) := by
          rw [mul_pow]
          have : p ^ (r - 1) = p ^ (r - 2) * p := by rw [← pow_succ]; congr 1; omega
          rw [this]; gcongr
          · exact one_le_two
          · omega
        have e3 : (a : ℝ) ^ (r - 2) = p ^ (r - 2) * N ^ (r - 2) := by rw [hap, mul_pow]
        calc _ ≤ 2 ^ r * (p ^ (r - 2) * p ^ 2) * (C * N ^ (r - 2) * (2 * M) / r.factorial) +
              2 ^ r * (p ^ (r - 2) * p) * (C * N ^ (r - 2) * c₀ / r.factorial) := by
              rw [e1]; gcongr
          _ = τ * (C / cg * 2 ^ r * (2 * (p * M) + c₀) * p) := by
              rw [hτ, e3]; field_simp
          _ ≤ _ := by gcongr
      have k4 : 0 ≤ C / cg * 2 ^ r * (2 * K + c₀) * p := by positivity
      calc _ ≤ 1 / τ * ((2 * p * (1 + C) * (c₀ * M)) *
            (τ * (C / cg * 2 ^ r * (2 * K + c₀) * p))) := by
            gcongr
            refine k1.trans (mul_le_mul k2 k3 (by positivity) (by positivity))
        _ = _ := by rw [hc8]; field_simp
    · have := hE.q
      rw [QQ_eq, filter_true_of_mem (fun e _ => subset_univ _), div_le_iff₀ (by positivity)] at this
      rw [le_div_iff₀ hfac]; linarith
    · intro i hi
      have q1 : DD r N w E i = r.factorial * w i *
          (∑ e ∈ E.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, w k) / (C * N ^ (r - 2)) := by
        unfold DD coefAt
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun e he => ?_
        unfold ell; rw [← mul_prod_erase e w (mem_filter.1 he).2]
        ring
      have q2 := hE.d1 i
      rw [q1, div_le_iff₀ (by positivity)] at q2
      rw [le_div_iff₀ hfac]
      have q3 : w i * ((∑ e ∈ E.filter (fun e => i ∈ e), ∏ k ∈ e.erase i, w k) * r.factorial) ≤
        w i * (C * N ^ (r - 2) * c₀) := by linarith
      exact le_of_mul_le_mul_left q3 hi
  have hpM : 0 < p * M := by positivity
  have hstart : (∑ i, lin i * z i + RR r N w E z) + 1 / τ * KK E (fun i => |Y i|) z <
      -(c * (p ^ 2 * M)) := by
    have e1 : ∑ i, lin i * z i =
        ∑ i, c / N * (|mm w i| + |1 - w i|) * z i - ∑ i, Y i * z i := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by simp only [hlin]; ring
    have e2 := mul_le_mul_of_nonneg_right hpp3 hpM.le
    have e3 : p * c9 * (p * M) = 2 * C * (p ^ 2 * M) + 3 * c * c₀ * (p ^ 2 * M) +
      c8 * p * (p * M) + c * (p ^ 2 * M) + p ^ 2 * M := by rw [hc9]; ring
    have e4 : 0 < p ^ 2 * M := by positivity
    rw [e1]; linarith
  have hend := lt_of_le_of_lt hA1 hstart
  have hlinA : ∑ i, lin i * ind A i =
      c * ((∑ i ∈ A, (|mm w i| + |1 - w i|)) / N) - ∑ i ∈ A, Y i := by
    rw [sum_ind, hlin, sum_sub_distrib, ← mul_sum]; ring
  rw [hlinA, KK_ind] at hend
  have hRR0 : 0 ≤ RR r N w E (ind A) :=
    pol_nonneg (fun x _ => hell x.1) (fun i => by unfold ind; split_ifs <;> norm_num)
  have hsn : 0 ≤ c * ((∑ i ∈ A, (|mm w i| + |1 - w i|)) / N) :=
    mul_nonneg hc (div_nonneg (sum_nonneg fun i _ => by positivity) hN0.le)
  have hcp : 0 ≤ c * (p ^ 2 * M) := by positivity
  have hY0 : 0 ≤ ∑ i ∈ A, |Y i| := sum_nonneg fun i _ => abs_nonneg _
  have hYY : ∑ i ∈ A, Y i ≤ ∑ i ∈ A, |Y i| := sum_le_sum fun i _ => le_abs_self _
  set n : ℝ := ((E.filter (fun e => e ⊆ A)).card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨A, Aᶜ, disjoint_compl_right, ?_, ?_⟩
  · rw [← hap, ← hAcR]
    apply dense_uniform hr E A (by omega)
    rw [hAcR, ← hcg, ← hn]
    by_contra hcon
    push Not at hcon
    have h1 : 1 ≤ 1 / τ * n := by
      rw [one_div_mul_eq_div, le_div_iff₀ hτ0, one_mul, hτ, div_le_iff₀ hfac]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hY0
    linarith
  · refine hgain N P w E A p h hE (hAcR.trans hap) (by omega) hpp1 ?_
    have h1 : 0 ≤ 1 / τ * (n * ∑ i ∈ A, |Y i|) := by positivity
    rw [mul_add]
    simp only [hY] at hend
    linarith

end YanPengDisjointUnions
