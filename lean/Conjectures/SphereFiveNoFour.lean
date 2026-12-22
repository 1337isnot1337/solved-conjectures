import Conjectures.SphereFiveNear
import Conjectures.SphereFiveLift
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Four independent measurable sets cannot cover almost all of the sphere
-/

open MeasureTheory Set Topology Filter Metric Module
open scoped Quaternion ENNReal Pointwise

namespace SphereFive

variable {m : ℝ} {A : Fin 4 → Set ℍ[ℝ]}

/-- The volume of the part of a set in a closed ball. -/
noncomputable def dens (S : Set ℍ[ℝ]) (g : ℍ[ℝ]) (h : ℝ) : ℝ := volume.real (S ∩ closedBall g h)

/-- The volume of a ball. -/
noncomputable def vol (h : ℝ) : ℝ := h^4*volume.real (ball (0:ℍ[ℝ]) 1)

theorem fin_ball (S : Set ℍ[ℝ]) (g : ℍ[ℝ]) (h : ℝ) : volume (S ∩ closedBall g h) ≠ ∞ :=
  ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne

theorem vol_eq (g : ℍ[ℝ]) {h : ℝ} (hh : 0 ≤ h) : volume.real (closedBall g h) = vol h := by
  rw [Measure.addHaar_real_closedBall volume g hh, Quaternion.finrank_eq_four]; rfl

theorem vol_pos {h : ℝ} (hh : 0 < h) : 0 < vol h := by
  have : 0 < volume.real (ball (0:ℍ[ℝ]) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  unfold vol; positivity

theorem dens_close (S : Set ℍ[ℝ]) {g₀ g : ℍ[ℝ]} {h : ℝ} (hh : 0 < h) (hd : dist g g₀ ≤ h/100) :
    dens S g₀ h ≤ dens S g h+vol h/25 := by
  have h0 : (0:ℝ) ≤ 99/100*h := by positivity
  have hsub : S ∩ closedBall g₀ h ⊆
      (S ∩ closedBall g h) ∪ (closedBall g₀ h \ closedBall g₀ (99/100*h)) := by
    rintro x ⟨h1, h2⟩
    by_cases h3 : x ∈ closedBall g₀ (99/100*h)
    · refine Or.inl ⟨h1, ?_⟩
      rw [mem_closedBall] at h3 ⊢
      calc dist x g ≤ dist x g₀+dist g₀ g := dist_triangle _ _ _
        _ ≤ 99/100*h+h/100 := add_le_add h3 (by rwa [dist_comm])
        _ = h := by ring
    · exact Or.inr ⟨h2, h3⟩
  have h1 : dens S g₀ h ≤ dens S g h+(vol h-vol (99/100*h)) := by
    refine (measureReal_mono hsub ?_).trans ((measureReal_union_le _ _).trans_eq ?_)
    · exact (measure_union_lt_top (fin_ball S g h).lt_top
        ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top)).ne
    · rw [measureReal_sdiff (closedBall_subset_closedBall (by linarith))
        isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne, vol_eq _ hh.le, vol_eq _ h0]
      rfl
  have h2 : vol (99/100*h) = (99/100)^4*vol h := by unfold vol; ring
  have h3 := vol_pos hh
  rw [h2] at h1
  norm_num at h1
  linarith

theorem dens_near {S : Set ℍ[ℝ]} {g₀ g : ℍ[ℝ]} {h : ℝ} (hh : 0 < h) (hd : dist g g₀ ≤ h/100)
    (h4 : vol h/4 ≤ dens S g₀ h) : vol h/8 ≤ dens S g h := by
  linarith [dens_close S hh hd, vol_pos hh]

theorem dens_unit {S : Set ℍ[ℝ]} (hS : MeasurableSet S) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : ℝ) :
    volume.real {q : ℍ[ℝ] | q ∈ closedBall 1 h ∧ q*x ∈ S} = dens S x h := by
  have e : {q : ℍ[ℝ] | q ∈ closedBall 1 h ∧ q*x ∈ S} = (fun q => q*x) ⁻¹' (S ∩ closedBall x h) := by
    ext q
    have : dist (q*x) x = dist q 1 := by
      rw [dist_eq_norm, dist_eq_norm, show q*x-x = (q-1)*x by rw [sub_mul, one_mul], norm_mul, hx,
        mul_one]
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_closedBall, this, and_comm]
  rw [e, dens, measureReal_def, measureReal_def, (mp_rmul hx).measure_preimage
    (hS.inter isClosed_closedBall.measurableSet).nullMeasurableSet]

theorem dens_scale {S : Set ℍ[ℝ]} (hS : Inv S) (g : ℍ[ℝ]) {r : ℝ} (hr : 0 < r) (h : ℝ) :
    dens S (r • g) (r*h) = r^4*dens S g h := by
  have e : S ∩ closedBall (r • g) (r*h) = r • (S ∩ closedBall g h) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_inter_iff, mem_inter_iff,
      hS.real_smul (inv_ne_zero hr.ne')]
    refine and_congr_right fun _ => ?_
    rw [mem_closedBall, mem_closedBall]
    have : dist x (r • g) = r*dist (r⁻¹ • x) g := by
      nth_rewrite 1 [← smul_inv_smul₀ hr.ne' x]
      rw [dist_smul₀, Real.norm_of_nonneg hr.le]
    rw [this]; exact mul_le_mul_iff_right₀ hr
  rw [dens, e, dens, measureReal_def, Measure.addHaar_smul, Quaternion.finrank_eq_four,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
  rfl

/-- Positive measure in small balls around points that converge gives nearness of the limit. -/
theorem near_of_seq {S : Set ℍ[ℝ]} {x : ℕ → ℍ[ℝ]} {h : ℕ → ℝ} {g : ℍ[ℝ]}
    (hx : Tendsto x atTop (𝓝 g)) (hh : Tendsto h atTop (𝓝 0)) (hp : ∀ n, 0 < dens S (x n) (h n)) :
    Near S g := by
  intro r hr h0
  obtain ⟨n, h1, h2⟩ := ((hx.eventually (ball_mem_nhds g (half_pos hr))).and
    (hh.eventually (gt_mem_nhds (half_pos hr)))).exists
  have h3 : S ∩ closedBall (x n) (h n) ⊆ ball g r ∩ S := by
    rintro y ⟨y1, y2⟩
    refine ⟨?_, y1⟩
    rw [mem_ball]
    rw [mem_closedBall] at y2
    linarith [dist_triangle y (x n) g]
  have h4 := measure_mono_null h3 h0
  have h5 := hp n
  rw [dens, measureReal_def, h4] at h5
  simp at h5

theorem exists_quarter (hc : Col m A) (g : ℍ[ℝ]) {h : ℝ} (hh : 0 < h) :
    ∃ i, vol h/4 ≤ dens (A i) g h := by
  by_contra hcon
  push Not at hcon
  have h1 : closedBall g h ⊆ (⋃ i, A i ∩ closedBall g h) ∪ (⋃ i, A i)ᶜ := by
    intro x hx
    by_cases h2 : x ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h2
      exact Or.inl (mem_iUnion.mpr ⟨i, hi, hx⟩)
    · exact Or.inr h2
  have hfin : volume (⋃ i, A i ∩ closedBall g h) < ∞ :=
    (measure_mono (iUnion_subset fun i => inter_subset_right)).trans_lt
      (measure_closedBall_lt_top (x := g) (r := h))
  have h2 : vol h ≤ ∑ i, dens (A i) g h := by
    rw [← vol_eq g hh.le]
    refine (measureReal_mono h1 (measure_union_lt_top hfin
      (by rw [hc.cover]; exact ENNReal.zero_lt_top)).ne).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    rw [show volume.real (⋃ i, A i)ᶜ = 0 by rw [measureReal_def, hc.cover]; rfl, add_zero]
    exact measureReal_iUnion_fintype_le _
  have h3 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 4)))
    Finset.univ_nonempty fun i _ => hcon i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

/-- The signed defect of the forbidden relation. -/
def defect (m : ℝ) (g h : ℍ[ℝ]) : ℝ := N₂ (star g*h)-m^2*N₁ (star g*h)

theorem continuous_defect (m : ℝ) : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => defect m p.1 p.2 := by
  have h : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => star p.1*p.2 :=
    (continuous_star.comp continuous_fst).mul continuous_snd
  unfold defect N₁ N₂
  exact (((Quaternion.continuous_imJ.comp h).pow 2).add
    ((Quaternion.continuous_imK.comp h).pow 2)).sub
    (continuous_const.mul
      (((Quaternion.continuous_re.comp h).pow 2).add ((Quaternion.continuous_imI.comp h).pow 2)))

/-- The quaternion `j`. -/
def J : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

theorem norm_J : ‖J‖ = 1 := by
  have h := N_add J
  have h2 : ‖J‖^2 = 1 := by rw [← h]; simp [N₁, N₂, J]
  have h3 := norm_nonneg J
  nlinarith

/-- The step to the antipodal point. -/
noncomputable def anti (g : sphere (0:ℍ[ℝ]) 1) : sphere (0:ℍ[ℝ]) 1 :=
  ⟨g*J, by rw [mem_sphere_zero_iff_norm, norm_mul, norm_J, mul_one]
           exact mem_sphere_zero_iff_norm.mp g.2⟩

theorem defect_self {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : defect m u u = -m^2 := by
  have : star u*u = 1 := by rw [star_mul_self, hu]; simp
  rw [defect, this]; simp [N₁, N₂]

theorem defect_anti {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : defect m u (u*J) = 1 := by
  have : star u*(u*J) = J := by rw [← mul_assoc, star_mul_self, hu]; simp
  rw [defect, this]; simp [N₁, N₂, J]

theorem continuous_defect_anti (m : ℝ) :
    Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => defect m p.1 (p.2*J) := by
  have h : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => p.2*J := continuous_snd.mul_const J
  have h2 : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => (p.1, p.2*J) := continuous_fst.prodMk h
  have h3 := (continuous_defect m).comp h2
  simp only [Function.comp_def] at h3
  exact h3

/-- The scales. -/
noncomputable def η (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem η0 (n : ℕ) : 0 < η n := by unfold η; positivity

theorem ηt : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem unit (g : sphere (0:ℍ[ℝ]) 1) : ‖(g:ℍ[ℝ])‖ = 1 := by simp

theorem ne0 (g : sphere (0:ℍ[ℝ]) 1) : (g:ℍ[ℝ]) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)

/-- At every small scale some label contains a connected set with a pair of antipodal points.
Along a sequence the label is fixed and the points converge. -/
theorem exists_components (hc : Col m A) (hm : 0 < m) (hm3 : m^2 ≤ 3) (hm1 : m ≠ 1) :
    ∃ (i : Fin 4) (u : sphere (0:ℍ[ℝ]) 1) (φ : ℕ → ℕ) (K : ℕ → Set (sphere (0:ℍ[ℝ]) 1))
      (x : ℕ → sphere (0:ℍ[ℝ]) 1), Tendsto φ atTop atTop ∧ Tendsto x atTop (𝓝 u) ∧
      Near (A i) u ∧ ∀ n, (∀ w ∈ K n, vol (η (φ n))/8 ≤ dens (A i) w (η (φ n))) ∧
        IsPreconnected (K n) ∧ x n ∈ K n ∧ anti (x n) ∈ K n := by
  have hfr : 2 < finrank ℝ ℍ[ℝ] := by rw [Quaternion.finrank_eq_four]; norm_num
  have hfact : Fact (finrank ℝ ℍ[ℝ] = 3+1) := ⟨Quaternion.finrank_eq_four⟩
  have hlc : LocallyConnectedSpace (sphere (0:ℍ[ℝ]) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hconn : ConnectedSpace (sphere (0:ℍ[ℝ]) 1) := by
    refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ _ zero_le_one)
    rw [← finrank_eq_rank, Quaternion.finrank_eq_four]; norm_num
  have hanti : Continuous anti :=
    Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
  let F : ℕ → Fin 4 → Set (sphere (0:ℍ[ℝ]) 1) := fun n i => {g | vol (η n)/4 ≤ dens (A i) g (η n)}
  let F' : ℕ → Fin 4 → Set (sphere (0:ℍ[ℝ]) 1) := fun n i => {g | vol (η n)/8 ≤ dens (A i) g (η n)}
  have hFF (n : ℕ) (i : Fin 4) : F n i ⊆ interior (F' n i) := by
    intro g hg
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [closedBall_mem_nhds g (by have := η0 n; positivity : 0 < η n/100)] with x hx
    exact dens_near (η0 n) hx hg
  -- a limit point of the labels is near the colour
  have lim {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : ℕ → sphere (0:ℍ[ℝ]) 1} {g : sphere (0:ℍ[ℝ]) 1}
      (hx : Tendsto x atTop (𝓝 g)) {i : Fin 4} (hi : ∀ n, x n ∈ F' (φ n) i) : Near (A i) g := by
    refine near_of_seq ((continuous_subtype_val.tendsto g).comp hx) (ηt.comp hφ.tendsto_atTop)
      fun n => ?_
    have h1 : vol (η (φ n))/8 ≤ dens (A i) (x n) (η (φ n)) := hi n
    have h2 := vol_pos (η0 (φ n))
    simp only [Function.comp_apply]
    linarith
  -- no triple points at small scales
  have triple : ∀ᶠ n in atTop, ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∀ x, x ∈ F' n i → x ∈ F' n j → x ∉ F' n k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_contra hcon
    have h1 : ∃ᶠ n in atTop, (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
        ∃ x, x ∈ F' n i ∧ x ∈ F' n j ∧ x ∈ F' n k := by
      refine (not_eventually.mp hcon).mono fun n hn => ?_
      push Not at hn
      obtain ⟨a, b, c, x, h1, h2, h3⟩ := hn
      exact ⟨⟨a, b, c⟩, x, h1, h2, h3⟩
    obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop h1
    choose hne x hx using h2
    obtain ⟨g, -, ψ, hψ, hg⟩ := isCompact_univ.tendsto_subseq (x := x) fun n => mem_univ _
    obtain ⟨a, b, c⟩ := hne 0
    exact not_three_near hc hm hm3 hm1 (ne0 g) a b c
      (lim (hφ.comp hψ) hg fun n => (hx (ψ n)).1) (lim (hφ.comp hψ) hg fun n => (hx (ψ n)).2.1)
      (lim (hφ.comp hψ) hg fun n => (hx (ψ n)).2.2)
  -- a component with a pair of antipodal points
  have comp : ∀ᶠ n in atTop, ∃ i, ∃ K ⊆ F' n i, IsPreconnected K ∧ ∃ x ∈ K, anti x ∈ K := by
    filter_upwards [triple] with n hn
    exact exists_component (lifts_sphere hfr) (hFF n)
      (fun x => exists_quarter hc x (η0 n)) (fun x i j k a b c => hn i j k a b c x) hanti
  obtain ⟨i, hi⟩ := frequently_exists.mp comp.frequently
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop hi
  choose K hKF hKc x hxK hxa using h2
  obtain ⟨u, -, ψ, hψ, hu⟩ := isCompact_univ.tendsto_subseq (x := x) fun n => mem_univ _
  exact ⟨i, u, φ ∘ ψ, K ∘ ψ, x ∘ ψ, (hφ.comp hψ).tendsto_atTop, hu,
    lim (hφ.comp hψ) hu fun n => hKF (ψ n) (hxK (ψ n)),
    fun n => ⟨fun w hw => hKF (ψ n) hw, hKc (ψ n), hxK (ψ n), hxa (ψ n)⟩⟩

/-- Every colour that is near a point contains almost all of small balls around nearby unit
quaternions. -/
theorem exists_dense {S : Set ℍ[ℝ]} (hS : MeasurableSet S) (hi : Inv S)
    {u : sphere (0:ℍ[ℝ]) 1} (hnear : Near S u) {U : Set ℍ[ℝ]} (hU : U ∈ 𝓝 (u:ℍ[ℝ])) :
    ∃ y ∈ U, ‖y‖ = 1 ∧ ∀ᶠ n in atTop, 7/8*vol (η n) < dens S y (η n) := by
  have hnorm : Tendsto (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) (𝓝 (u:ℍ[ℝ])) (𝓝 (u:ℍ[ℝ])) := by
    have h1 : ContinuousAt (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) (u:ℍ[ℝ]) :=
      (continuousAt_id.norm.inv₀ (by simp [unit u])).smul continuousAt_id
    have h3 := h1.tendsto
    simpa [unit u] using h3
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hnorm hU) (isOpen_ne.mem_nhds (ne0 u) : {z : ℍ[ℝ] | z ≠ 0} ∈ 𝓝 (u:ℍ[ℝ])))
  obtain ⟨z, hz1, hz2⟩ : ∃ z ∈ ball (u:ℍ[ℝ]) r ∩ S, Tendsto (fun r =>
      volume (S ∩ closedBall z r)/volume (closedBall z r)) (𝓝[>] 0) (𝓝 1) := by
    by_contra hcon
    push Not at hcon
    have h1 := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℍ[ℝ]) S
    rw [ae_restrict_iff' hS, ae_iff] at h1
    refine hnear r hr (measure_mono_null ?_ h1)
    intro z hz h3
    exact hcon z hz (h3 hz.2)
  have hz0 : z ≠ 0 := (hrU hz1.1).2
  have hzU : ‖z‖⁻¹ • z ∈ U := (hrU hz1.1).1
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set y := ‖z‖⁻¹ • z
  have hy : ‖y‖ = 1 := by
    simp only [y, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ nz.ne'
  have hyz : z = ‖z‖ • y := (smul_inv_smul₀ nz.ne' z).symm
  refine ⟨y, hzU, hy, ?_⟩
  have hdens : ∀ᶠ n in atTop, 7/8*vol (η n) < dens S y (η n) := by
    have h1 : Tendsto (fun n => ‖z‖*η n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using ηt.const_mul ‖z‖,
        Eventually.of_forall fun n => mul_pos nz (η0 n)⟩
    have h3 := (hz2.comp h1).eventually (lt_mem_nhds (show ENNReal.ofReal (7/8) < 1 by
      rw [ENNReal.ofReal_lt_one]; norm_num))
    filter_upwards [h3] with n hn
    have p := mul_pos nz (η0 n)
    have h4 : 7/8*vol (‖z‖*η n) < dens S z (‖z‖*η n) := by
      have b0 : volume (closedBall z (‖z‖*η n)) ≠ 0 := (measure_closedBall_pos volume z p).ne'
      have b1 : volume (closedBall z (‖z‖*η n)) ≠ ∞ := measure_closedBall_lt_top.ne
      simp only [Function.comp_apply] at hn
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl b0) (Or.inl b1)] at hn
      have h5 := ENNReal.toReal_strict_mono (fin_ball S z _) hn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h5
      rw [← vol_eq z p.le]; exact h5
    have h5 := dens_scale hi y nz (η n)
    rw [← hyz] at h5
    rw [h5, show vol (‖z‖*η n) = ‖z‖^4*vol (η n) by unfold vol; ring] at h4
    have h6 : 0 < ‖z‖^4 := by positivity
    exact lt_of_mul_lt_mul_left (by linarith) h6.le
  exact hdens

/-- Four measurable sets without forbidden pairs do not cover almost every point. -/
theorem no_four (hc : Col m A) (hm : 0 < m) (hm3 : m^2 ≤ 3) (hm1 : m ≠ 1) : False := by
  obtain ⟨i, u, φ, K, x, hφ, hu, hnear, hK⟩ := exists_components hc hm hm3 hm1
  -- a density point of the colour close to the limit
  have hneg : ∀ᶠ p in 𝓝 ((u:ℍ[ℝ]), (u:ℍ[ℝ])), defect m p.1 p.2 < 0 := by
    refine (continuous_defect m).continuousAt.eventually_lt_const ?_
    change defect m u u < 0
    rw [defect_self (unit u)]; nlinarith [pow_pos hm 2]
  have hpos : ∀ᶠ p in 𝓝 ((u:ℍ[ℝ]), (u:ℍ[ℝ])), 0 < defect m p.1 (p.2*J) := by
    refine (continuous_defect_anti m).continuousAt.eventually_const_lt ?_
    change 0 < defect m u (u*J)
    rw [defect_anti (unit u)]; exact one_pos
  obtain ⟨U, hU, U', hU', hUU⟩ := mem_nhds_prod_iff.mp (hneg.and hpos)
  obtain ⟨y, hyU, hy, hdens⟩ := exists_dense (hc.meas i) (hc.inv i) hnear hU
  -- the component crosses the forbidden circle of the density point
  have hev := (hφ.eventually hdens).and
    (((continuous_subtype_val.tendsto u).comp hu).eventually hU')
  obtain ⟨n, h7, h8⟩ := hev.exists
  obtain ⟨k1, k2, k3, k4⟩ := hK n
  have h9 := hUU (mk_mem_prod hyU h8)
  obtain ⟨w, hw, hw0⟩ := k2.intermediate_value k3 k4
    (f := fun g : sphere (0:ℍ[ℝ]) 1 => defect m y g)
    ((continuous_defect m).comp (continuous_const.prodMk continuous_subtype_val)).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h9.1.le, h9.2.le⟩)
  have hforb : Forb m y w := by unfold Forb; unfold defect at hw0; linarith
  have h10 := k1 w hw
  set h := η (φ n)
  have hh : 0 < h := η0 _
  -- a common left factor moves both points into the colour
  have hex : ∃ q, (q ∈ closedBall (1:ℍ[ℝ]) h ∧ q*(w:ℍ[ℝ]) ∈ A i) ∧
      (q ∈ closedBall (1:ℍ[ℝ]) h ∧ q*y ∈ A i) := by
    by_contra hcon
    push Not at hcon
    have hd : Disjoint {q : ℍ[ℝ] | q ∈ closedBall 1 h ∧ q*(w:ℍ[ℝ]) ∈ A i}
        {q : ℍ[ℝ] | q ∈ closedBall 1 h ∧ q*y ∈ A i} :=
      disjoint_left.mpr fun q h1 h3 => hcon q h1 h3.1 h3.2
    have hms : MeasurableSet {q : ℍ[ℝ] | q ∈ closedBall 1 h ∧ q*y ∈ A i} :=
      isClosed_closedBall.measurableSet.inter
        ((continuous_id.mul continuous_const).measurable (hc.meas i))
    have f1 {S : Set ℍ[ℝ]} (hS : S ⊆ closedBall 1 h) : volume S ≠ ∞ :=
      ((measure_mono hS).trans_lt measure_closedBall_lt_top).ne
    have h11 := measureReal_union (μ := volume) hd hms (f1 fun q h => h.1) (f1 fun q h => h.1)
    rw [dens_unit (hc.meas i) (unit w), dens_unit (hc.meas i) hy] at h11
    have h12 : volume.real ({q : ℍ[ℝ] | q ∈ closedBall 1 h ∧ q*(w:ℍ[ℝ]) ∈ A i} ∪
        {q : ℍ[ℝ] | q ∈ closedBall 1 h ∧ q*y ∈ A i}) ≤ vol h := by
      rw [← vol_eq 1 hh.le]
      exact measureReal_mono (union_subset (fun q h => h.1) fun q h => h.1)
        measure_closedBall_lt_top.ne
    linarith
  obtain ⟨q, ⟨-, q1⟩, -, q2⟩ := hex
  refine hc.indep i _ q2 _ q1 ?_
  by_cases hq : q = 0
  · simp [hq, Forb, N₁, N₂]
  · exact (forb_mul_left hq).mpr hforb

end SphereFive
