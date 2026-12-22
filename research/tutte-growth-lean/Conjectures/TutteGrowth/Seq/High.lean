import Conjectures.TutteGrowth.Seq.TwoClass
import Conjectures.TutteGrowth.Seq.Low

/-!
# The growth rate for `(x - 1) (y - 1) ≥ 2`

On a regular graph the sum over vertex subsets is a sum with equal edge weights inside and outside.
That sum is the case `c = 1` of the random-cluster sum at a constant weight, whose limit is known.
-/

namespace TutteGrowth

open Finset Filter Topology RandomClusterRegular

open scoped Classical

universe u

variable {V : Type u} [Fintype V] {E F : Finset (Sym2 V)} {S X P : Finset V} {x y v : V}
  {w c a b z : ℝ} {d K : ℕ}

/-- Degrees count the edges inside and outside a vertex set. -/
theorem two_mul_ins (hl : ∀ x, s(x, x) ∉ E) (hdeg : ∀ x, deg E x = d) (S : Finset V) :
    2 * (ins E S).card + d * Sᶜ.card = 2 * (ins E Sᶜ).card + d * S.card := by
  have h₁ : ∀ S : Finset V, d * S.card = ∑ e ∈ E, (S.filter (· ∈ e)).card := fun S => by
    calc d * S.card = ∑ x ∈ S, deg E x := by
          rw [Finset.sum_congr rfl fun x _ => hdeg x, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          fun (x : V) (e : Sym2 V) => x ∈ e
  have h₂ : ∀ S : Finset V, 2 * (ins E S).card = ∑ e ∈ E, if ∀ v ∈ e, v ∈ S then 2 else 0 :=
    fun S => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, ins]
  rw [h₁, h₁, h₂, h₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e with
  | h x y =>
    have hxy : x ≠ y := fun h => hl x (by rw [← h] at he; exact he)
    have h₃ : ∀ S : Finset V, (S.filter (· ∈ s(x, y))).card =
        (if x ∈ S then 1 else 0) + if y ∈ S then 1 else 0 := fun S => by
      have : S.filter (· ∈ s(x, y)) = (if x ∈ S then {x} else ∅) ∪ if y ∈ S then {y} else ∅ := by
        ext z
        rw [Finset.mem_filter, Finset.mem_union, Sym2.mem_iff]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · exact .inl (by simp [hz])
          · exact .inr (by simp [hz])
        · rintro (hz | hz) <;> split_ifs at hz with h <;> simp at hz <;> subst hz
          · exact ⟨h, .inl rfl⟩
          · exact ⟨h, .inr rfl⟩
      rw [this, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp [hxy]
    rw [h₃, h₃]
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_compl]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

/-- **Reduction to equal edge weights.** -/
theorem Tw_pow (hl : ∀ x, s(x, x) ∉ E) (hdeg : ∀ x, deg E x = d) (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    Tw E z (a ^ 4) (b ^ 4) = (a / b) ^ (d * Fintype.card V) *
      Tw E (z * (b / a) ^ (2 * d)) ((a * b) ^ 2) ((a * b) ^ 2) := by
  rw [Tw, Tw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h₁ := two_mul_ins hl hdeg S
  have h₂ : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  set i := (ins E S).card
  set j := (ins E Sᶜ).card
  set s := S.card
  set t := Sᶜ.card
  have h₃ : a ^ (4 * j) * b ^ (4 * i) * (b ^ (d * (s + t)) * a ^ (2 * d * s)) =
      a ^ (d * (s + t)) * b ^ (2 * d * s) * (a * b) ^ (2 * (i + j)) := by
    rw [mul_pow]
    have e₁ : a ^ (4 * j) * a ^ (2 * d * s) = a ^ (d * (s + t)) * a ^ (2 * (i + j)) := by
      rw [← pow_add, ← pow_add]; congr 1; nlinarith
    have e₂ : b ^ (4 * i) * b ^ (d * (s + t)) = b ^ (2 * d * s) * b ^ (2 * (i + j)) := by
      rw [← pow_add, ← pow_add]; congr 1; nlinarith
    calc _ = (a ^ (4 * j) * a ^ (2 * d * s)) * (b ^ (4 * i) * b ^ (d * (s + t))) := by ring
      _ = _ := by rw [e₁, e₂]; ring
  have h₄ : a ^ (4 * j) * b ^ (4 * i) = a ^ (d * (s + t)) * b ^ (2 * d * s) *
      (a * b) ^ (2 * (i + j)) / (b ^ (d * (s + t)) * a ^ (2 * d * s)) := by
    rw [eq_div_iff (by positivity)]; exact h₃
  have h₅ : ((b / a) ^ (2 * d)) ^ s = b ^ (2 * d * s) / a ^ (2 * d * s) := by
    rw [← pow_mul, div_pow]
  have h₆ : ((a * b) ^ 2) ^ j * ((a * b) ^ 2) ^ i = (a * b) ^ (2 * (i + j)) := by
    rw [← pow_add, ← pow_mul, add_comm j i]
  rw [← h₂, ← pow_mul, ← pow_mul, h₄, div_pow, mul_pow z, h₅, h₆]
  field_simp

theorem Tw_compl (hz : z ≠ 0) (a : ℝ) : Tw E z a a = z ^ Fintype.card V * Tw E z⁻¹ a a := by
  rw [Tw, Tw, Finset.mul_sum]
  refine Fintype.sum_bijective (fun S : Finset V => Sᶜ) compl_involutive.bijective _ _ fun S => ?_
  rw [compl_compl, ← Finset.card_add_card_compl S, pow_add, inv_pow]
  field_simp

/-- The case `c = 1` at constant weight. -/
theorem Z_const (E : Finset (Sym2 V)) (w z : ℝ) :
    Z w 1 ⊥ E (fun _ => z) = Tw E z (1 + w) (1 + w) := by
  have h := sum_eq_Tw E w z 1
  rw [mul_one] at h
  rw [← h, Z, cs]
  refine Finset.sum_congr rfl fun F _ => ?_
  simp only [full, fac, mono, Finset.prod_const, one_pow, mul_one, one_mul]

/-- The effect of the pins at `c = 1`. -/
theorem Z_const_pins (hw : 0 ≤ w) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hP : Separated E P) :
    Z w 1 ⊥ E (pw z P) ≤ Z w 1 ⊥ E (fun _ => z) ∧
      Z w 1 ⊥ E (fun _ => z) ≤ 2 ^ P.card * Z w 1 ⊥ E (pw z P) := by
  have hm : ∀ X, mono (fun _ : V => z) X = z ^ X.card := fun X => Finset.prod_const _
  have hf : ∀ X, 0 ≤ fac 1 (pw z P) X := fun X => by
    rw [fac, mono_pw]; split_ifs <;> positivity
  constructor
  · refine Finset.sum_le_sum fun F _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw _)
    refine Finset.prod_le_prod₀ (fun X _ => hf X) fun X _ => ?_
    rw [fac, fac, hm, mono_pw]
    split_ifs
    · exact le_rfl
    · have := pow_nonneg hz X.card; linarith
  · rw [Z, Z, cs, cs, Finset.mul_sum]
    refine Finset.sum_le_sum fun F hF => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw _)
    have h₁ : full 1 (fun _ => z) (join ⊥ F) ≤ ∏ X ∈ classes (join ⊥ F),
        ((if ¬ Disjoint X P then 2 else 1) * fac 1 (pw z P) X) := by
      refine Finset.prod_le_prod₀ (fun X _ => by rw [fac, hm]; positivity) fun X _ => ?_
      rw [fac, fac, hm, mono_pw]
      by_cases h : Disjoint X P
      · simp [h]
      · have := pow_le_one₀ (n := X.card) hz hz1
        simp only [h, not_false_eq_true, ↓reduceIte]
        linarith
    refine h₁.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      hP.card_filter (Finset.mem_powerset.1 hF), full]

namespace RegularSeq

/-- The limit at `c = 1` for weights in `(0, 1]`. -/
theorem exists_limit_const (hd : 3 ≤ d) (hw : 0 < w) (hz : 0 < z) (hz1 : z ≤ 1) :
    ∃ L : ℝ, ∀ S : RegularSeq.{u} d, Tendsto (fun n =>
      Real.log (Z w 1 ⊥ (S.G n).edgeFinset fun _ => z) / S.N n) atTop (𝓝 L) := by
  have hc : -1 - w < 1 := by linarith
  have hk : 1 ≤ d - 1 := by omega
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ S : RegularSeq.{u} d, Tendsto (fun n =>
      Real.log (Z w 1 ⊥ (S.toGSeq.E n) (pw z (S.toGSeq.P n))) / S.toGSeq.N n) atTop (𝓝 L) := by
    rcases hz1.eq_or_lt with rfl | hz1
    · obtain ⟨r, hr⟩ := exists_isRoot hw hc hk
      exact ⟨_, fun S => S.toGSeq.tendsto_log_Z_one hw hc one_ne_zero le_rfl hd hr⟩
    · obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one (continuousOn_zf hw hc hk)
        (show z ∈ Set.Icc _ _ from ⟨by rw [zf_zero]; exact hz.le, by rw [zf_one hc]; exact hz1.le⟩)
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
        rw [h, zf_one hc] at he; exact hz1.ne he.symm
      refine ⟨phi w 1 (d - 1) t, fun S => ?_⟩
      have := S.toGSeq.tendsto_log_Z hw hc one_ne_zero le_rfl hd ht.1 ht1 (he.trans_lt hz1)
      rwa [he] at this
  refine ⟨L, fun S => ?_⟩
  have h₁ := hL S
  have h₂ := (S.toGSeq.pins_tendsto hd).mul_const (Real.log 2)
  rw [zero_mul] at h₂
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  have hb : ∀ n, Z w 1 ⊥ (S.toGSeq.E n) (pw z (S.toGSeq.P n)) ≤
      Z w 1 ⊥ (S.toGSeq.E n) (fun _ => z) ∧ Z w 1 ⊥ (S.toGSeq.E n) (fun _ => z) ≤
        2 ^ (S.toGSeq.P n).card * Z w 1 ⊥ (S.toGSeq.E n) (pw z (S.toGSeq.P n)) := fun n =>
    Z_const_pins hw.le hz.le hz1 (S.toGSeq.one n)
  have hp : ∀ n, 0 < Z w 1 ⊥ (S.toGSeq.E n) (pw z (S.toGSeq.P n)) := fun n =>
    (box_pw hz.le hz1 (S.toGSeq.pinned n)).Z_pos hw hc one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₃ (fun n => ?_) fun n => ?_
  · exact div_le_div_of_nonneg_right (Real.log_le_log (hp n) (hb n).1) (S.N_nonneg n)
  · have h₄ := Real.log_le_log ((hp n).trans_le (hb n).1) (hb n).2
    rw [Real.log_mul (by positivity) (hp n).ne', Real.log_pow] at h₄
    dsimp only
    rw [div_mul_eq_mul_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (S.N_nonneg n)
    exact h₄.trans_eq (add_comm _ _)

/-- The limit of the sums with equal edge weights. -/
theorem exists_limit_Tw (hd : 3 ≤ d) (hw : 0 < w) (hz : 0 < z) :
    ∃ L : ℝ, ∀ S : RegularSeq.{u} d, Tendsto (fun n =>
      Real.log (Tw (S.G n).edgeFinset z (1 + w) (1 + w)) / S.N n) atTop (𝓝 L) := by
  rcases le_total z 1 with hz1 | hz1
  · obtain ⟨L, hL⟩ := exists_limit_const.{u} hd hw hz hz1
    exact ⟨L, fun S => (hL S).congr fun n => by rw [Z_const]⟩
  · obtain ⟨L, hL⟩ := exists_limit_const.{u} hd hw (inv_pos.2 hz) (inv_le_one_of_one_le₀ hz1)
    refine ⟨Real.log z + L, fun S => (tendsto_const_nhds.add (hL S)).congr' ?_⟩
    filter_upwards [S.eventually_N] with n hn
    have hT : 0 < Tw (S.G n).edgeFinset z⁻¹ (1 + w) (1 + w) :=
      Finset.sum_pos (fun T _ => by positivity) Finset.univ_nonempty
    rw [Z_const, Tw_compl hz.ne', Real.log_mul (by positivity) hT.ne', Real.log_pow,
      show (Fintype.card (S.V n) : ℝ) = S.N n from rfl]
    field_simp

/-- The limit of the sums over vertex subsets. -/
theorem exists_limit_two (hd : 3 ≤ d) {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (hz : 0 < z) :
    ∃ L : ℝ, ∀ S : RegularSeq.{u} d, Tendsto (fun n =>
      Real.log (Tw (S.G n).edgeFinset z α β) / S.N n) atTop (𝓝 L) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 1 < a ∧ a ^ 4 = α :=
    ⟨α ^ ((1 : ℝ) / 4), Real.one_lt_rpow hα (by norm_num), by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 1 < b ∧ b ^ 4 = β :=
    ⟨β ^ ((1 : ℝ) / 4), Real.one_lt_rpow hβ (by norm_num), by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : 1 < a * b := one_lt_mul_of_lt_of_le ha hb.le
  obtain ⟨L, hL⟩ := exists_limit_Tw.{u} hd (w := (a * b) ^ 2 - 1)
    (z := z * (b / a) ^ (2 * d)) (by nlinarith) (by positivity)
  refine ⟨d * Real.log (a / b) + L, fun S => (tendsto_const_nhds.add (hL S)).congr' ?_⟩
  filter_upwards [S.eventually_N] with n hn
  have hT : 0 < Tw (S.G n).edgeFinset (z * (b / a) ^ (2 * d)) ((a * b) ^ 2) ((a * b) ^ 2) :=
    Finset.sum_pos (fun T _ => by positivity) Finset.univ_nonempty
  have hpow : Tw (S.G n).edgeFinset z (a ^ 4) (b ^ 4) = (a / b) ^ (d * Fintype.card (S.V n)) *
      Tw (S.G n).edgeFinset (z * (b / a) ^ (2 * d)) ((a * b) ^ 2) ((a * b) ^ 2) :=
    Tw_pow (S.toGSeq.loopless n) (S.deg_eq n) ha0 hb0 z
  rw [add_sub_cancel, hpow,
    Real.log_mul (by positivity) hT.ne', Real.log_pow, Nat.cast_mul,
    show (Fintype.card (S.V n) : ℝ) = S.N n from rfl]
  field_simp

/-- **The rate for `(x - 1) w ≥ 2`.** -/
theorem exists_lg_high {x : ℝ} (hd : 3 ≤ d) (hw : 0 < w) (hq : 2 ≤ (x - 1) * w) :
    ∃ L : ℝ, ∀ S : RegularSeq.{u} d, Tendsto (S.lg x (1 + w)) atTop (𝓝 L) := by
  set c := (x - 1) * w - 1 with hcdef
  have hc : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hx1 : 0 < x - 1 := pos_of_mul_pos_left (by linarith) hw.le
  obtain ⟨L, hL⟩ := exists_limit_two.{u} (z := c) hd (show 1 < 1 + w by linarith)
    (show 1 < 1 + w * c⁻¹ by have := mul_pos hw (inv_pos.2 hc0); linarith) hc0
  refine ⟨L - Real.log w, fun S => ?_⟩
  -- the random-cluster sum
  have hTpos : ∀ n, 0 < Tw (S.G n).edgeFinset c (1 + w) (1 + w * c⁻¹) := fun n =>
    Finset.sum_pos (fun T _ => by positivity) Finset.univ_nonempty
  have hZ : Tendsto (fun n => Real.log (Z w c ⊥ (S.G n).edgeFinset fun _ => 1) / S.N n) atTop
      (𝓝 L) := by
    refine tendsto_of_approx (fun ε hε => ⟨_, L, hL S, by linarith, .of_forall fun n =>
      div_le_div_of_nonneg_right (Real.log_le_log (hTpos n) (Tw_le_Z hw.le hc _))
        (S.N_nonneg n)⟩) fun ε hε => ?_
    have hlq : 0 < Real.log (1 + c) := Real.log_pos (by linarith)
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.log (1 + c) / ε)
    have hK0 : (0 : ℝ) < K := (by positivity : 0 < Real.log (1 + c) / ε).trans hK
    have hK1 : Real.log (1 + c) / K ≤ ε := by
      rw [div_lt_iff₀ hε] at hK
      rw [div_le_iff₀ hK0]
      linarith
    have h₁ := ((S.cycles (K + 1)).mul_const ((K : ℝ) + 1)).const_add (1 / (K : ℝ))
    have h₂ := (hL S).add (h₁.mul_const (Real.log (1 + c)))
    rw [zero_mul, add_zero, one_div_mul_eq_div] at h₂
    refine ⟨_, _, h₂, by linarith, ?_⟩
    filter_upwards [S.eventually_N] with n hn
    obtain ⟨F₀, hF₀, hmax⟩ := Finset.exists_max_image (S.G n).edgeFinset.powerset
      (fun F => (cyc F).card) ⟨∅, Finset.empty_mem_powerset _⟩
    have h₃ := Z_le_Tw hw.le hc (S.G n).edgeFinset (m := (cyc F₀).card) fun F hF =>
      hmax F (Finset.mem_powerset.2 hF)
    have h₄ : (K : ℝ) * (cyc F₀).card ≤ S.N n +
        K * ((shortCycles (S.G n) (K + 1)).ncard * (K + 1)) := by
      rw [N]; exact_mod_cast card_cyc_le (S.G n) (Finset.mem_powerset.1 hF₀) K
    have h₅ := Real.log_le_log ((hTpos n).trans_le (Tw_le_Z hw.le hc _)) h₃
    rw [Real.log_mul (by positivity) (hTpos n).ne', Real.log_pow] at h₅
    have h₆ : ((cyc F₀).card : ℝ) ≤ (1 / K + (shortCycles (S.G n) (K + 1)).ncard /
        (Fintype.card (S.V n) : ℝ) * (K + 1)) * S.N n := by
      rw [show (Fintype.card (S.V n) : ℝ) = S.N n from rfl]
      refine le_of_mul_le_mul_left (h₄.trans_eq ?_) hK0
      field_simp
    have h₇ := mul_le_mul_of_nonneg_right h₆ hlq.le
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
    linarith
  -- the Tutte polynomial
  have h₁ := ((S.toGSeq.pins_tendsto hd).mul_const (Real.log (x - 1)))
  rw [zero_mul] at h₁
  have h₂ := (hZ.sub_const (Real.log w)).sub h₁
  rw [sub_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [S.eventually_N] with n hn
  have hκ : (S.toGSeq.P n).card = numComponents (S.V n) (S.G n).edgeFinset :=
    card_pins (S.toGSeq.pinned n) (S.toGSeq.one n)
  have hT := S.T_pos n (show 0 < x by linarith) (show 0 ≤ 1 + w by linarith)
  have h₃ : Z w c ⊥ (S.G n).edgeFinset (fun _ => 1) =
      (x - 1) ^ (S.toGSeq.P n).card * w ^ Fintype.card (S.V n) * tuttePoly (S.G n) x (1 + w) := by
    rw [hκ, tutte_mul_eq_randomCluster, Z_one]
    congr 1
    rw [hcdef]; ring
  rw [h₃, Real.log_mul (by positivity) hT.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, lg, show (Fintype.card (S.V n) : ℝ) = S.N n from rfl,
    show S.toGSeq.N n = S.N n from rfl]
  field_simp
  ring

end RegularSeq

end TutteGrowth
