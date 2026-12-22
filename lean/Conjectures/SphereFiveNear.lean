import Conjectures.SphereFiveThreeA
import Conjectures.SphereFiveThreeB
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.CompactOpen

/-!
# At most two colours near any point
-/

open MeasureTheory Set Topology Filter
open scoped Quaternion ENNReal

namespace SphereFive

variable {m : ℝ} {A : Fin 4 → Set ℍ[ℝ]}

theorem three (hc : Col m A) (hm : 0 < m) (hm3 : m^2 ≤ 3) (hm1 : m ≠ 1) {g : ℍ[ℝ]}
    (hg : g ≠ 0) {i j : Fin 4} (hij : i ≠ j) : ∀ᵐ t : ℝ, ¬ ∀ᵐ s, g*W m t s ∈ A i ∪ A j := by
  rcases hm3.lt_or_eq with h | h
  · exact three_general hc hm h hm1 hg hij
  · exact three_tangent hc h hg hij

theorem other_two (x y : Fin 4) (h : x ≠ y) :
    ∃ u v : Fin 4, u ≠ v ∧ ∀ c, c = x ∨ c = y ∨ c = u ∨ c = v := by
  revert x y; decide

theorem fourth (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ d : Fin 4, ∀ c, c = i ∨ c = j ∨ c = k ∨ c = d := by
  revert i j k; decide

/-- The set has positive measure in every ball around the point. -/
def Near (S : Set ℍ[ℝ]) (g : ℍ[ℝ]) : Prop := ∀ r > 0, volume (Metric.ball g r ∩ S) ≠ 0

/-- Left multiplication by a unit quaternion. -/
noncomputable def lmul (a : ℍ[ℝ]) (ha : ‖a‖ = 1) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  LinearIsometryEquiv.ofSurjective ⟨LinearMap.mulLeft ℝ a, fun x => by simp [ha]⟩ fun y =>
    ⟨a⁻¹*y, mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)) y⟩

/-- Right multiplication by a unit quaternion. -/
noncomputable def rmul (a : ℍ[ℝ]) (ha : ‖a‖ = 1) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  LinearIsometryEquiv.ofSurjective ⟨LinearMap.mulRight ℝ a, fun x => by simp [ha]⟩ fun y =>
    ⟨y*a⁻¹, inv_mul_cancel_right₀ (norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)) y⟩

theorem mp_lmul {a : ℍ[ℝ]} (ha : ‖a‖ = 1) :
    MeasurePreserving (fun x => a*x) (volume : Measure ℍ[ℝ]) volume :=
  (lmul a ha).measurePreserving

theorem mp_rmul {a : ℍ[ℝ]} (ha : ‖a‖ = 1) :
    MeasurePreserving (fun x => x*a) (volume : Measure ℍ[ℝ]) volume :=
  (rmul a ha).measurePreserving

theorem Inv.real_smul {S : Set ℍ[ℝ]} (h : Inv S) {r : ℝ} (hr : r ≠ 0) (g : ℍ[ℝ]) :
    r • g ∈ S ↔ g ∈ S := by
  have e : r • g = g*((r : ℂ) : ℍ[ℝ]) := by
    rw [Quaternion.coeComplex_coe, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
  rw [e]; exact h.mul_iff (by exact_mod_cast hr)

/-- The points of a ball that change colour under a small change of the left factor have small
measure. -/
theorem tendsto_change {S : Set ℍ[ℝ]} (hS : MeasurableSet S) (hi : Inv S) {g₀ : ℍ[ℝ]}
    (hg : g₀ ≠ 0) (R : ℝ) : Tendsto (fun g : ℍ[ℝ] =>
      volume {q | q ∈ Metric.closedBall 0 R ∧ ¬ (g*q ∈ S ↔ g₀*q ∈ S)}) (𝓝 g₀) (𝓝 0) := by
  let F : ℍ[ℝ] → C(ℍ[ℝ], ℍ[ℝ]) :=
    ContinuousMap.curry ⟨fun p : ℍ[ℝ] × ℍ[ℝ] => p.1*p.2, continuous_mul⟩
  have hF : Continuous F := ContinuousMap.continuous _
  let c : ℍ[ℝ] → ℍ[ℝ] := fun g => ‖g‖⁻¹ • g
  have hcc : ContinuousAt c g₀ :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hg)).smul continuousAt_id
  have hc1 {g : ℍ[ℝ]} (h : g ≠ 0) : ‖c g‖ = 1 := by
    simp only [c, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  have hcS {g : ℍ[ℝ]} (h : g ≠ 0) (q : ℍ[ℝ]) : c g*q ∈ S ↔ g*q ∈ S := by
    simp only [c, smul_mul_assoc]
    exact hi.real_smul (inv_ne_zero (norm_ne_zero_iff.mpr h)) _
  have ev : ∀ᶠ g in 𝓝 g₀, g ≠ 0 := eventually_ne_nhds hg
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (μ := (volume : Measure ℍ[ℝ]))
    (ν := (volume : Measure ℍ[ℝ])) (f := fun g => F (c g)) (g := F (c g₀))
    (s := S ∩ Metric.closedBall 0 R) (hF.continuousAt.tendsto.comp hcc)
    (ev.mono fun g h => mp_lmul (hc1 h)) (mp_lmul (hc1 hg))
    (hS.inter Metric.isClosed_closedBall.measurableSet).nullMeasurableSet
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) (ev.mono fun g hg' => measure_mono ?_)
  rintro q ⟨hq, h2⟩
  have hb {x : ℍ[ℝ]} (hx : x ≠ 0) : c x*q ∈ Metric.closedBall (0:ℍ[ℝ]) R := by
    rw [mem_closedBall_zero_iff, norm_mul, hc1 hx, one_mul]
    exact mem_closedBall_zero_iff.mp hq
  by_cases h3 : g*q ∈ S
  · have h4 : g₀*q ∉ S := fun h4 => h2 ⟨fun _ => h4, fun _ => h3⟩
    exact Or.inl ⟨⟨(hcS hg' q).mpr h3, hb hg'⟩, fun h5 => h4 ((hcS hg q).mp h5.1)⟩
  · have h4 : g₀*q ∈ S := by_contra fun h4 => h2 ⟨fun h => absurd h h3, fun h => absurd h h4⟩
    exact Or.inr ⟨⟨(hcS hg q).mpr h4, hb hg⟩, fun h5 => h3 ((hcS hg' q).mp h5.1)⟩

theorem mul_right_null {b : ℍ[ℝ]} (hb : b ≠ 0) {N : Set ℍ[ℝ]} (hN : volume N = 0) :
    volume ((fun x => x*b) ⁻¹' N) = 0 := by
  let L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (LinearMap.mulRight ℝ b).toContinuousLinearMap
  exact null_preimage_endo volume (f := fun x => L x) (f' := fun _ => L) isOpen_univ (by simp)
    L.continuous.measurable (fun x _ => L.hasStrictFDerivAt)
    (fun _ _ x y h => mul_right_cancel₀ hb h) hN

/-- Almost every point has almost all of its forbidden circle in a given set of full measure. -/
theorem ae_circle (m : ℝ) {S : Set ℍ[ℝ]} (hS : MeasurableSet S) (h0 : volume Sᶜ = 0) :
    ∀ᵐ g : ℍ[ℝ], ∀ᵐ t : ℝ, g*(K t*B m) ∈ S := by
  have hc : Continuous fun p : ℍ[ℝ] × ℝ => p.1*(K p.2*B m) :=
    continuous_fst.mul ((continuous_K.comp continuous_snd).mul continuous_const)
  refine (Measure.ae_ae_comm (p := fun (g : ℍ[ℝ]) (t : ℝ) => g*(K t*B m) ∈ S)
    (hc.measurable hS)).mpr ?_
  refine Eventually.of_forall fun t => ?_
  exact mul_right_null (mul_ne_zero (coe_ne (K_ne t)) (B_ne m)) h0

/-- A point near a colour is a limit of points of that colour along which the colours of the
points at two steps converge. -/
theorem near_seq (hc : Col m A) (hm : m ≠ 0) {g₀ : ℍ[ℝ]} (hg : g₀ ≠ 0) {i : Fin 4}
    (hn : Near (A i) g₀) : ∃ g : ℕ → ℍ[ℝ], (∀ n, g n ∈ A i) ∧
      (∀ᵐ t : ℝ, ∀ n, g n*(K t*B m) ∈ ⋃ l, A l) ∧
      ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, ∀ l, ∀ᶠ n in atTop, (g n*W m t s ∈ A l ↔ g₀*W m t s ∈ A l) := by
  let D (g : ℍ[ℝ]) (n : ℕ) (l : Fin 4) : Set ℍ[ℝ] :=
    {q | q ∈ Metric.closedBall 0 (n:ℝ) ∧ ¬ (g*q ∈ A l ↔ g₀*q ∈ A l)}
  obtain ⟨δ, δ0, δs⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero (ℕ × Fin 4)
  have mU : MeasurableSet (⋃ l, A l) := MeasurableSet.iUnion hc.meas
  have pick (n : ℕ) : ∃ g ∈ A i, (∀ᵐ t : ℝ, g*(K t*B m) ∈ ⋃ l, A l) ∧
      ∀ l, volume (D g n l) < δ (n, l) := by
    have h1 : ∀ᶠ g in 𝓝 g₀, ∀ l, volume (D g n l) < δ (n, l) :=
      eventually_all.mpr fun l =>
        (tendsto_change (hc.meas l) (hc.inv l) hg n).eventually_lt_const (δ0 (n, l))
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.mp h1
    have h3 := ae_circle m mU hc.cover
    by_contra hcon
    push Not at hcon
    refine hn r hr (measure_mono_null (fun g hg => ?_) (ae_iff.mp h3))
    intro h4
    obtain ⟨l, hl⟩ := hcon g hg.2 h4
    exact absurd (h2 g hg.1 l) (not_lt.mpr hl)
  choose g gA gU gD using pick
  refine ⟨g, gA, ae_all_iff.mpr gU, ?_⟩
  let S : Set ℍ[ℝ] := {q | ∀ l, ∀ᶠ n in atTop, (g n*q ∈ A l ↔ g₀*q ∈ A l)}
  have hS : volume Sᶜ = 0 := by
    have h1 (l : Fin 4) : ∀ᵐ q : ℍ[ℝ], ∀ᶠ n in atTop, q ∉ D (g n) n l := by
      refine ae_eventually_notMem (ne_of_lt ?_)
      calc ∑' n, volume (D (g n) n l) ≤ ∑' n, δ (n, l) :=
            ENNReal.tsum_le_tsum fun n => (gD n l).le
        _ ≤ ∑' x, δ x := ENNReal.tsum_comp_le_tsum_of_injective
            (f := fun n : ℕ => (n, l)) (fun a b h => (Prod.mk.inj h).1) δ
        _ < 1 := δs
        _ < ∞ := ENNReal.one_lt_top
    have h2 : ∀ᵐ q : ℍ[ℝ], q ∈ S := by
      filter_upwards [ae_all_iff.mpr h1] with q hq l
      filter_upwards [hq l, eventually_ge_atTop ⌈‖q‖⌉₊] with n h3 h4
      by_contra h5
      exact h3 ⟨mem_closedBall_zero_iff.mpr ((Nat.le_ceil _).trans (by exact_mod_cast h4)), h5⟩
    exact ae_iff.mp h2
  have hSi : Inv S := by
    intro q hq z hz l
    filter_upwards [hq l] with n hn
    rw [← mul_assoc, ← mul_assoc, (hc.inv l).mul_iff hz, (hc.inv l).mul_iff hz]
    exact hn
  have h := ae_ae_W hm one_ne_zero hS hSi
  filter_upwards [h] with t ht
  filter_upwards [ht] with s hs
  rw [one_mul] at hs
  exact hs

/-- The colour that is missing from the circles around the points of a forbidden circle. -/
theorem near_missing (hc : Col m A) (hm : 0 < m) (hm3 : m^2 ≤ 3) (hm1 : m ≠ 1) {g₀ : ℍ[ℝ]}
    (hg : g₀ ≠ 0) {i : Fin 4} (hn : Near (A i) g₀) :
    ∃ g : ℕ → ℍ[ℝ], ∀ᵐ t : ℝ, ∃ l, l ≠ i ∧ (∀ᵐ s : ℝ, g₀*W m t s ∉ A l) ∧
      ∀ᶠ n in atTop, g n*(K t*B m) ∈ A l := by
  obtain ⟨g, gA, h1, h2⟩ := near_seq hc hm.ne' hg hn
  refine ⟨g, ?_⟩
  have h3 : ∀ᵐ t : ℝ, ∀ a b : Fin 4, a ≠ b → ¬ ∀ᵐ s, g₀*W m t s ∈ A a ∪ A b := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => absurd hab h
    · filter_upwards [three hc hm hm3 hm1 hg hab] with t ht _ using ht
  have mU : MeasurableSet (⋃ l, A l) := MeasurableSet.iUnion hc.meas
  filter_upwards [h1, h2, h3, ae_ae_W hm.ne' hg hc.cover (Inv.iUnion hc.inv)] with t t1 t2 t3 t4
  have miss (l : Fin 4) (hl : ∃ᶠ n in atTop, g n*(K t*B m) ∈ A l) :
      ∀ᵐ s : ℝ, g₀*W m t s ∉ A l := by
    filter_upwards [t2] with s hs h5
    obtain ⟨n, h6, h7⟩ := (hl.and_eventually (hs l)).exists
    have h8 := h7.mpr h5
    refine hc.indep l _ h6 _ h8 ?_
    have : g n*W m t s = g n*(K t*B m)*K s*B m := by unfold W; simp only [mul_assoc]
    rw [this]; exact forb_circle _
  have hfr : ∃ᶠ n in atTop, ∃ l, g n*(K t*B m) ∈ A l :=
    (Eventually.of_forall fun n => mem_iUnion.mp (t1 n)).frequently
  obtain ⟨l, hl⟩ := frequently_exists.mp hfr
  have uniq (l' : Fin 4) (h : ∃ᶠ n in atTop, g n*(K t*B m) ∈ A l') : l' = l := by
    by_contra hne
    obtain ⟨a, b, hab, hall⟩ := other_two l l' (Ne.symm hne)
    refine t3 a b hab ?_
    filter_upwards [miss l hl, miss l' h, t4] with s s1 s2 s3
    obtain ⟨c, hcc⟩ := mem_iUnion.mp s3
    rcases hall c with rfl | rfl | rfl | rfl
    · exact absurd hcc s1
    · exact absurd hcc s2
    · exact Or.inl hcc
    · exact Or.inr hcc
  refine ⟨l, ?_, miss l hl, ?_⟩
  · rintro rfl
    obtain ⟨n, hn⟩ := hl.exists
    refine hc.indep l _ (gA n) _ hn ?_
    rw [← mul_assoc]; exact forb_circle _
  · have h5 : ∀ᶠ n in atTop, ∀ l', l' ≠ l → g n*(K t*B m) ∉ A l' :=
      eventually_all.mpr fun l' => by
        by_cases h6 : l' = l
        · exact Eventually.of_forall fun _ h => absurd h6 h
        · exact (not_frequently.mp fun h => h6 (uniq l' h)).mono fun _ h _ => h
    filter_upwards [h5] with n hn
    obtain ⟨c, hcc⟩ := mem_iUnion.mp (t1 n)
    by_cases h6 : c = l
    · rwa [h6] at hcc
    · exact absurd hcc (hn c h6)

/-- At most two of the four sets are near a given point. -/
theorem not_three_near (hc : Col m A) (hm : 0 < m) (hm3 : m^2 ≤ 3) (hm1 : m ≠ 1) {g₀ : ℍ[ℝ]}
    (hg : g₀ ≠ 0) {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : Near (A i) g₀) (hj : Near (A j) g₀) (hk : Near (A k) g₀) : False := by
  obtain ⟨g, h1⟩ := near_missing hc hm hm3 hm1 hg hi
  obtain ⟨_, h2⟩ := near_missing hc hm hm3 hm1 hg hj
  obtain ⟨_, h3⟩ := near_missing hc hm hm3 hm1 hg hk
  obtain ⟨d, hd⟩ := fourth i j k hij hik hjk
  have h4 : ∀ᵐ t : ℝ, ∀ a b : Fin 4, a ≠ b → ¬ ∀ᵐ s, g₀*W m t s ∈ A a ∪ A b := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => absurd hab h
    · filter_upwards [three hc hm hm3 hm1 hg hab] with t ht _ using ht
  have h5 : ∀ᵐ t : ℝ, ∀ᶠ n in atTop, g n*(K t*B m) ∈ A d := by
    filter_upwards [h1, h2, h3, h4, ae_ae_W hm.ne' hg hc.cover (Inv.iUnion hc.inv)]
      with t t1 t2 t3 t4 t5
    obtain ⟨a, a1, a2, a3⟩ := t1
    obtain ⟨b, b1, b2⟩ := t2
    obtain ⟨c, c1, c2⟩ := t3
    have same (x y : Fin 4) (hx : ∀ᵐ s : ℝ, g₀*W m t s ∉ A x)
        (hy : ∀ᵐ s : ℝ, g₀*W m t s ∉ A y) : x = y := by
      by_contra hne
      obtain ⟨u, v, huv, hall⟩ := other_two x y hne
      refine t4 u v huv ?_
      filter_upwards [hx, hy, t5] with s s1 s2 s3
      obtain ⟨c, hcc⟩ := mem_iUnion.mp s3
      rcases hall c with rfl | rfl | rfl | rfl
      · exact absurd hcc s1
      · exact absurd hcc s2
      · exact Or.inl hcc
      · exact Or.inr hcc
    have e1 := same a b a2 b2.1
    have e2 := same a c a2 c2.1
    subst e1; subst e2
    rcases hd a with h | h | h | h
    · exact absurd h a1
    · exact absurd h b1
    · exact absurd h c1
    · rwa [h] at a3
  have h6 : ∀ᵐ x : ℝ, ∀ᶠ n in atTop, g n*(R x*B m) ∈ A d := by
    filter_upwards [ae_tan h5, ae_cos] with x hx hx2
    filter_upwards [hx] with n hn
    have e : g n*(R x*B m) = g n*(K (Real.tan x)*B m)*((Real.cos x : ℂ) : ℍ[ℝ]) := by
      rw [R_eq_K hx2, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe]
      calc _ = g n*↑(K (Real.tan x))*(((Real.cos x : ℝ) : ℍ[ℝ])*B m) := by simp only [mul_assoc]
        _ = _ := by rw [Quaternion.coe_commutes]; simp only [mul_assoc]
    rw [e]
    exact hc.inv d _ hn _ (by exact_mod_cast hx2)
  obtain ⟨x, hx1, hx2⟩ := (h6.and (ae_shift (Real.arccos ((1-m^2)/2)/2) h6)).exists
  obtain ⟨n, n1, n2⟩ := (hx1.and hx2).exists
  refine hc.indep d _ n2 _ n1 ?_
  have h7 := forb_neighbour (e := 0) (y := x) hm (Z₁_zero_ne m x) (Z₂_zero_ne hm x)
    (by rw [cosw_zero hm, abs_le]; constructor <;> nlinarith [sq_nonneg m]) (σ := 1) (Or.inl rfl)
  rw [mid_zero hm, wid, cosw_zero hm, one_mul, neg_zero] at h7
  have k0 : ((K 0 : ℂ) : ℍ[ℝ]) = 1 := by
    have : K 0 = 1 := by apply Complex.ext <;> simp [K]
    rw [this, Quaternion.coeComplex_one]
  rw [k0, one_mul, mul_assoc, mul_assoc, forb_mul_left (B_ne m)] at h7
  have h8 : Forb m (g n*(R (x+Real.arccos ((1-m^2)/2)/2)*B m)) (g n*(R x*B m)) := by
    by_cases h0 : g n = 0
    · simp [h0, Forb, N₁, N₂]
    · exact (forb_mul_left h0).mpr h7
  exact h8

end SphereFive
