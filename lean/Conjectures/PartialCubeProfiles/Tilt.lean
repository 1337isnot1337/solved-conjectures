import Conjectures.PartialCubeProfiles.Ground

/-! # The tilting function of a box -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The ground state of a box. -/
noncomputable def psi (a : ℝ) (x : Eu d) : ℝ := ∏ j, Real.cos (a * x j)

/-- The other factors. -/
noncomputable def psiQ (a : ℝ) (i : Fin d) (x : Eu d) : ℝ := ∏ j ∈ Finset.univ.erase i, Real.cos (a * x j)

lemma psi_smooth (a : ℝ) : Smooth (psi (d := d) a) := by unfold psi Smooth; fun_prop

lemma psi_line (a : ℝ) (i : Fin d) (x : Eu d) (t : ℝ) : psi a (x + t • ev i) = Real.cos (a * (x i + t)) * psiQ a i x := by
  rw [psi, psiQ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [ev_apply]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [ev_apply, Finset.ne_of_mem_erase hj]

lemma psi_split (a : ℝ) (i : Fin d) (x : Eu d) : psi a x = Real.cos (a * x i) * psiQ a i x := by
  simpa using psi_line a i x 0

lemma psiQ_line (a : ℝ) (i : Fin d) (x : Eu d) (t : ℝ) : psiQ a i (x + t • ev i) = psiQ a i x := by
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [ev_apply, Finset.ne_of_mem_erase hj]

lemma pd_line {f : Eu d → ℝ} (h : Smooth f) (i : Fin d) (x : Eu d) {f' : ℝ} (hd : HasDerivAt (fun t : ℝ => f (x + t • ev i)) f' 0) :
    pd i f x = f' := by
  have := line_deriv h x i 0
  rw [zero_smul, add_zero] at this
  exact this.unique hd

lemma psi_lap (a : ℝ) (x : Eu d) : lap (psi a) x = -(d * a ^ 2) * psi a x := by
  have h1 : ∀ (i : Fin d) (x : Eu d), pd i (psi a) x = -a * Real.sin (a * x i) * psiQ a i x := fun i x => by
    refine pd_line (psi_smooth a) i x ?_
    simp only [psi_line]
    have h := (((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul a).cos.mul_const (psiQ a i x)
    refine h.congr_deriv ?_
    simp only [id, add_zero, mul_one]; ring
  have h2 : ∀ (i : Fin d) (x : Eu d), pd i (pd i (psi a)) x = -a ^ 2 * psi a x := fun i x => by
    refine pd_line (pd_smooth (psi_smooth a) i) i x ?_
    simp only [h1, psiQ_line]
    have h := ((((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul a).sin.const_mul (-a)).mul_const (psiQ a i x)
    have e : (fun t : ℝ => -a * Real.sin (a * (x + t • ev i) i) * psiQ a i x) = fun t => -a * Real.sin (a * (x i + id t)) * psiQ a i x := by
      funext t; simp [ev_apply]
    rw [e]
    refine h.congr_deriv ?_
    rw [psi_split a i]; simp; ring
  simp only [lap, h2]; simp; ring

/-- The mean over the neighbours. -/
lemma psi_avg [NeZero d] (a η : ℝ) (y : Eu d) :
    avg (fun e => psi a (y + (η * sgn e) • ev e.1)) = Real.cos (a * η) * psi a y := by
  have h1 : (fun e : Dir d => psi a (y + (η * sgn e) • ev e.1)) =
      fun e => Real.cos (a * η) * psi a y - sgn e * (Real.sin (a * η) * (Real.sin (a * y e.1) * psiQ a e.1 y)) := by
    funext e
    rw [psi_line, psi_split a e.1 y, mul_add, Real.cos_add]
    unfold sgn; split_ifs
    · rw [mul_one]; ring
    · rw [show a * (η * -1) = -(a * η) by ring, Real.cos_neg, Real.sin_neg]; ring
  rw [h1, avg_sub, avg_const, avg_sgn fun i => Real.sin (a * η) * (Real.sin (a * y i) * psiQ a i y), sub_zero]

/-- The mean of a smooth function over the neighbours. -/
lemma avg_taylor [NeZero d] {g : Eu d → ℝ} (h : Smooth g) (hc : HasCompactSupport g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ y,
    |avg (fun e => g (y + (η * sgn e) • ev e.1)) - g y - η ^ 2 * lap g y / (2 * d)| ≤ C * η ^ 3 := by
  have hd := d_pos (d := d)
  have hL : ∀ i, ∃ L : NNReal, LipschitzWith L (pd i (pd i g)) := fun i =>
    (pd_smooth (pd_smooth h i) i).lipschitzWith_of_hasCompactSupport (pd_supp (pd_supp hc i) i) (by simp)
  choose L0 h3 using hL
  set L : ℝ := ∑ i, (L0 i : ℝ)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => (L0 i).2
  have hLi : ∀ i, (L0 i : ℝ) ≤ L := fun i =>
    Finset.single_le_sum (f := fun i => (L0 i : ℝ)) (fun i _ => (L0 i).2) (Finset.mem_univ i)
  refine ⟨L, hL0, fun η hη y => ?_⟩
  set rem : Dir d → ℝ := fun e => g (y + (η * sgn e) • ev e.1) - g y - η * sgn e * pd e.1 g y - η ^ 2 * pd e.1 (pd e.1 g) y / 2
  have hrem : ∀ e, |rem e| ≤ L * η ^ 3 := fun e => by
    have hab : |η * sgn e| = η := by rw [abs_mul, sgn_abs, mul_one, abs_of_pos hη]
    have e1 := expand (g := fun t : ℝ => g (y + t • ev e.1)) (g₁ := fun t : ℝ => pd e.1 g (y + t • ev e.1))
      (g₂ := fun t : ℝ => pd e.1 (pd e.1 g) (y + t • ev e.1)) (line_deriv h y e.1) (line_deriv (pd_smooth h e.1) y e.1) hL0
      (fun t => by
        have h4 := (h3 e.1).dist_le_mul (y + t • ev e.1) (y + (0 : ℝ) • ev e.1)
        rw [Real.dist_eq, dist_eq_norm, zero_smul, add_zero, add_sub_cancel_left, norm_smul, norm_ev,
          mul_one, Real.norm_eq_abs] at h4
        rw [zero_smul, add_zero]
        exact h4.trans (mul_le_mul_of_nonneg_right (hLi e.1) (abs_nonneg _))) (η * sgn e)
    simp only [zero_smul, add_zero] at e1
    rwa [hab, mul_pow, sgn_sq, mul_one] at e1
  have e2 : (fun e : Dir d => g (y + (η * sgn e) • ev e.1)) =
      fun e => ((g y + sgn e * (η * pd e.1 g y)) + η ^ 2 * pd e.1 (pd e.1 g) y / 2) + rem e := by
    funext e; simp only [rem]; ring
  rw [e2, avg_add, avg_add, avg_add, avg_const, avg_sgn fun i => η * pd i g y, avg_fst fun i => η ^ 2 * pd i (pd i g) y / 2]
  have e3 : (∑ i, η ^ 2 * pd i (pd i g) y / 2) / d = η ^ 2 * lap g y / (2 * d) := by
    rw [lap, ← Finset.sum_div, ← Finset.mul_sum, div_div]
  rw [e3, show g y + 0 + η ^ 2 * lap g y / (2 * d) + avg rem - g y - η ^ 2 * lap g y / (2 * d) = avg rem by ring, abs_le]
  constructor
  · rw [← avg_const (d := d) (-(L * η ^ 3))]; exact avg_mono fun e => (abs_le.1 (hrem e)).1
  · rw [← avg_const (d := d) (L * η ^ 3)]; exact avg_mono fun e => (abs_le.1 (hrem e)).2

/-- The data of a tilt: a nonnegative smooth function supported inside a box, and a multiple of the ground state. -/
structure TD (d : ℕ) where
  L : ℕ
  L' : ℝ
  hL' : 0 < L'
  hLL : L' < L
  g : Eu d → ℝ
  smooth : Smooth g
  supp : tsupport g ⊆ bxD d L'
  nonneg : ∀ x, 0 ≤ g x
  ε : ℝ
  hε : 0 < ε

namespace TD

variable (T : TD d)

lemma Lpos : (0 : ℝ) < T.L := T.hL'.trans T.hLL

/-- The frequency. -/
noncomputable def a : ℝ := Real.pi / (2 * T.L)

lemma a_pos : 0 < T.a := div_pos Real.pi_pos (by have := T.Lpos; positivity)

/-- The tilting function. -/
noncomputable def f (x : Eu d) : ℝ := T.g x + T.ε * psi T.a x

/-- The potential `-Δf/f`. -/
noncomputable def κ (x : Eu d) : ℝ := d * T.a ^ 2 + (-lap T.g x - d * T.a ^ 2 * T.g x) / T.f x

lemma cpt : HasCompactSupport T.g :=
  (isCompact_closedBall (0 : Eu d) (d * T.L' + 1)).of_isClosed_subset (isClosed_tsupport _)
    (T.supp.trans ((bxD_ball T.hL'.le).trans Metric.ball_subset_closedBall))

lemma f_smooth : Smooth T.f := T.smooth.add (contDiff_const.mul (psi_smooth _))

lemma supp_sub : tsupport T.g ⊆ bxD d T.L := T.supp.trans (bxD_mono T.hLL.le)

lemma cos_pos {x : Eu d} (hx : x ∈ bxD d T.L) (i : Fin d) : 0 < Real.cos (T.a * x i) := by
  have h1 := abs_lt.1 (hx i)
  have h2 := T.Lpos
  have h3 : T.a * T.L = Real.pi / 2 := by rw [a]; field_simp
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [T.a_pos]

lemma psi_pos {x : Eu d} (hx : x ∈ bxD d T.L) : 0 < psi T.a x := Finset.prod_pos fun i _ => T.cos_pos hx i

lemma psi_le_f (x : Eu d) : T.ε * psi T.a x ≤ T.f x := by have := T.nonneg x; rw [f]; linarith

lemma f_pos {x : Eu d} (hx : x ∈ bxD d T.L) : 0 < T.f x :=
  (mul_pos T.hε (T.psi_pos hx)).trans_le (T.psi_le_f x)

lemma lap_add {u v : Eu d → ℝ} (hu : Smooth u) (hv : Smooth v) (c : ℝ) (x : Eu d) :
    lap (fun x => u x + c * v x) x = lap u x + c * lap v x := by
  have h1 : ∀ {u v : Eu d → ℝ}, Smooth u → Smooth v → ∀ i x, pd i (fun x => u x + c * v x) x = pd i u x + c * pd i v x := by
    intro u v hu hv i x
    have := ((hu.diff x).hasFDerivAt.add ((hv.diff x).hasFDerivAt.const_mul c)).fderiv
    have e : pd i (fun x => u x + c * v x) x = fderiv ℝ (u + fun x => c * v x) x (ev i) := rfl
    rw [e, this]; simp [pd]
  simp only [lap]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show pd i (fun x => u x + c * v x) = fun x => pd i u x + c * pd i v x from funext (h1 hu hv i),
    h1 (pd_smooth hu i) (pd_smooth hv i)]

lemma f_lap (x : Eu d) : lap T.f x = lap T.g x - T.ε * (d * T.a ^ 2) * psi T.a x := by
  rw [show T.f = fun x => T.g x + T.ε * psi T.a x from rfl, lap_add T.smooth (psi_smooth _), psi_lap]; ring

lemma κ_eq {x : Eu d} (hx : x ∈ bxD d T.L) : T.κ x * T.f x = -lap T.f x := by
  have := (T.f_pos hx).ne'
  rw [f_lap, κ, add_mul, div_mul_cancel₀ _ this]
  simp only [f]; ring

lemma num_zero {x : Eu d} (hx : x ∉ tsupport T.g) : -lap T.g x - d * T.a ^ 2 * T.g x = 0 := by
  have h2 : ∀ i, pd i (pd i T.g) x = 0 := fun i =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (tsupport_pd T.g i (tsupport_pd _ i h'))
  simp [lap, h2, image_eq_zero_of_notMem_tsupport hx]

lemma lap_cont : Continuous (lap T.g) := by
  have h2 : ∀ i, Continuous (pd i (pd i T.g)) := fun i => (pd_smooth (pd_smooth T.smooth i) i).continuous
  unfold lap; fun_prop

lemma κ_cont : Continuous T.κ := by
  refine continuous_const.add (continuous_iff_continuousAt.2 fun x => ?_)
  by_cases hx : x ∈ tsupport T.g
  · exact (T.lap_cont.neg.sub (continuous_const.mul T.smooth.continuous)).continuousAt.div
      T.f_smooth.continuous.continuousAt (T.f_pos (T.supp_sub hx)).ne'
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_tsupport T.g).isOpen_compl.mem_nhds hx] with y hy
    rw [T.num_zero hy, zero_div]

lemma κ_bdd : ∃ M, 0 ≤ M ∧ ∀ x, |T.κ x| ≤ M := by
  have h1 : Continuous fun x => T.κ x - d * T.a ^ 2 := T.κ_cont.sub continuous_const
  have h2 : HasCompactSupport fun x => T.κ x - d * T.a ^ 2 := by
    refine T.cpt.mono' fun x hx => ?_
    by_contra h
    exact hx (by simp only [κ, T.num_zero h, zero_div, add_zero, sub_self])
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp h1 h2
  refine ⟨M + |d * T.a ^ 2|, by positivity, fun x => ?_⟩
  have := abs_add_le (T.κ x - d * T.a ^ 2) (d * T.a ^ 2)
  rw [sub_add_cancel] at this
  exact this.trans (add_le_add_left (hM x) _)

/-- The weight of a site. -/
noncomputable def F (k : ℕ) (x : Site d) : ℝ :=
  open Classical in if (k : ℝ)⁻¹ • emb x ∈ bxD d T.L then T.f ((k : ℝ)⁻¹ • emb x) else 0

/-- The mean weight of the neighbours. -/
noncomputable def A (k : ℕ) (x : Site d) : ℝ := avg fun e => T.F k (x + vec e)

lemma F_nonneg (k : ℕ) (x : Site d) : 0 ≤ T.F k x := by
  unfold F; split_ifs with h
  · exact (T.f_pos h).le
  · exact le_rfl

/-- At a neighbour of an interior site the weight is given by the same formula. -/
lemma F_nbr {k : ℕ} (hk : 0 < k) {x : Site d} (hx : (k : ℝ)⁻¹ • emb x ∈ bxD d T.L) (e : Dir d) :
    T.F k (x + vec e) = T.f ((k : ℝ)⁻¹ • emb x + ((k : ℝ)⁻¹ * sgn e) • ev e.1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : (k : ℝ)⁻¹ • emb (x + vec e) = (k : ℝ)⁻¹ • emb x + ((k : ℝ)⁻¹ * sgn e) • ev e.1 := by
    rw [emb_add, emb_vec, smul_add, smul_smul]
  rw [← e1, F]
  split_ifs with h
  · rfl
  have hc : ∀ (y : Site d) i, ((k : ℝ)⁻¹ • emb y) i = y i / k := fun y i => by simp [emb]; ring
  simp only [bxD, mem_ofPred_eq, not_forall, not_lt, hc] at h
  obtain ⟨i, hi⟩ := h
  have hx1 := hx i
  rw [hc, abs_div, abs_of_pos hk0, div_lt_iff₀ hk0] at hx1
  rw [abs_div, abs_of_pos hk0, le_div_iff₀ hk0] at hi
  have hx2 : |x i| < T.L * k := Int.cast_lt (R := ℝ).1 (by push_cast; exact hx1)
  have hi2 : (T.L * k : ℤ) ≤ |(x + vec e) i| := by exact_mod_cast hi
  have hv : |vec e i| ≤ 1 := by
    simp only [vec, Pi.single_apply]; split_ifs <;> simp
  have h3 : |(x + vec e) i| = T.L * k := by
    refine le_antisymm ?_ hi2
    rw [Pi.add_apply]; have := abs_add_le (x i) (vec e i); omega
  have h4 : |(((x + vec e) i : ℤ) : ℝ)| = T.L * k := by exact_mod_cast h3
  symm
  have hL := T.Lpos
  have h5 : (k : ℝ)⁻¹ • emb (x + vec e) ∉ tsupport T.g := fun h => by
    have := T.supp_sub h i
    rw [hc, abs_div, abs_of_pos hk0, h4, mul_div_assoc, div_self hk0.ne', mul_one] at this
    exact lt_irrefl _ this
  have h6 : Real.cos (T.a * ((k : ℝ)⁻¹ • emb (x + vec e)) i) = 0 := by
    rw [hc, ← Real.cos_abs, abs_mul, abs_of_pos T.a_pos, abs_div, abs_of_pos hk0, h4, mul_div_assoc, div_self hk0.ne', mul_one,
      show T.a * T.L = Real.pi / 2 by rw [a]; field_simp, Real.cos_pi_div_two]
  rw [f, image_eq_zero_of_notMem_tsupport h5, psi, Finset.prod_eq_zero (Finset.mem_univ i) h6]; simp

end TD

end PartialCubeProfiles
