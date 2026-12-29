module

public import Conjectures.DisjointConvexTilings.EllOne

/-!
# Remark 1, second part: a disjoint tiling of `ℓ₁(Γ)` by bounded rotund bodies

De Bernardi and Veselý constructed such a tiling with locally uniformly rotund bodies. Here the
bodies are translates of the sets `{y | (2 ‖y - y_β e_β‖ + |y_β|)² + (∑ y_γ²) / 8 ≤ 9 / 8}`, which
are rotund. This suffices to show that Corollary 4 fails for `ℓ₁(Γ)`.
-/

@[expose] public section

namespace DisjointConvexTilings

open Set Metric Topology Pointwise Filter Cardinal

universe u

variable {Γ : Type u}

namespace Ell1

/-- The square of the `ℓ₂` norm. -/
noncomputable def sq (x : Ell1 Γ) : ℝ := ∑' γ, x γ ^ 2

lemma summable_sq (x : Ell1 Γ) : Summable fun γ => x γ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun γ => sq_nonneg _) (fun γ => ?_)
    ((hasSum_norm x).summable.mul_left ‖x‖)
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right (abs_le x γ) (abs_nonneg _)

lemma sq_add_le (x w : Ell1 Γ) : sq (x + w) ≤ sq x + (2 * ‖x‖ + ‖w‖) * ‖w‖ := by
  have h := (summable_sq x).hasSum.add ((hasSum_norm w).mul_left (2 * ‖x‖ + ‖w‖))
  refine hasSum_le (fun γ => ?_) (summable_sq (x + w)).hasSum h
  have h1 := abs_le x γ
  have h2 := abs_le w γ
  have h3 : (x + w) γ = x γ + w γ := rfl
  rw [h3]
  have h4 : 2 * (x γ * w γ) ≤ 2 * (|x γ| * |w γ|) := by
    rw [← abs_mul]; linarith [le_abs_self (x γ * w γ)]
  have h5 : w γ ^ 2 = |w γ| * |w γ| := by rw [← abs_mul, abs_mul_self]; ring
  have h6 : |x γ| * |w γ| ≤ ‖x‖ * |w γ| := by gcongr
  have h7 : |w γ| * |w γ| ≤ ‖w‖ * |w γ| := by gcongr
  nlinarith

lemma sq_split (x : Ell1 Γ) (γ : Γ) : sq x = sq (x - vec γ (x γ)) + x γ ^ 2 := by
  classical
  have h1 := (summable_sq (x - vec γ (x γ))).hasSum.add (hasSum_ite_eq γ (x γ ^ 2))
  refine (summable_sq x).hasSum.unique (h1.congr_fun fun δ => ?_)
  have h3 : (x - vec γ (x γ)) δ = x δ - vec γ (x γ) δ := rfl
  rw [h3, vec_apply]
  split_ifs with h
  · subst h; ring
  · ring

lemma sq_nonneg' (x : Ell1 Γ) : 0 ≤ sq x := tsum_nonneg fun _ => sq_nonneg _

lemma sq_pos {x : Ell1 Γ} (hx : x ≠ 0) : 0 < sq x := by
  obtain ⟨γ, hγ⟩ : ∃ γ, x γ ≠ 0 := by
    by_contra! h
    exact hx (lp.ext (funext h))
  exact (summable_sq x).tsum_pos (fun _ => sq_nonneg _) γ (by positivity)

lemma sq_convex (x y : Ell1 Γ) {α β : ℝ} (h : α + β = 1) :
    sq (α • x + β • y) = α * sq x + β * sq y - α * β * sq (x - y) := by
  have h1 := (((summable_sq x).hasSum.mul_left α).add ((summable_sq y).hasSum.mul_left β)).sub
    ((summable_sq (x - y)).hasSum.mul_left (α * β))
  refine (summable_sq _).hasSum.unique (h1.congr_fun fun δ => ?_)
  have h2 : (α • x + β • y) δ = α * x δ + β * y δ := rfl
  have h3 : (x - y) δ = x δ - y δ := rfl
  rw [h2, h3]
  obtain rfl : β = 1 - α := by linarith
  ring

lemma continuous_sq : Continuous (sq : Ell1 Γ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun y : Ell1 Γ => (2 * (‖x‖ + ‖y‖) + ‖y - x‖) * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y : Ell1 Γ => (2 * (‖x‖ + ‖y‖) + ‖y - x‖) * ‖y - x‖ := by fun_prop
    simpa using this.tendsto x
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hlim
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := sq_add_le x (y - x)
  have h2 := sq_add_le y (x - y)
  rw [add_sub_cancel] at h1 h2
  rw [norm_sub_rev x y] at h2
  have := mul_nonneg (norm_nonneg x) (norm_nonneg (y - x))
  have := mul_nonneg (norm_nonneg y) (norm_nonneg (y - x))
  constructor <;> nlinarith

/-- The norm `2 ‖y - y_β e_β‖ + |y_β|`. -/
noncomputable def wt (β : Γ) (y : Ell1 Γ) : ℝ := 2 * ‖y - vec β (y β)‖ + |y β|

lemma vec_add (β : Γ) (s t : ℝ) : vec β (s + t) = vec β s + vec β t := by
  classical
  exact lp.single_add (E := fun _ : Γ => ℝ) 1 β s t

lemma vec_smul (β : Γ) (c s : ℝ) : vec β (c * s) = c • vec β s := by
  classical
  exact lp.single_smul (E := fun _ : Γ => ℝ) 1 β c s

lemma norm_le_wt (β : Γ) (y : Ell1 Γ) : ‖y‖ ≤ wt β y := by
  rw [norm_split y β, wt]
  linarith [norm_nonneg (y - vec β (y β))]

lemma wt_le (β : Γ) (y : Ell1 Γ) : wt β y ≤ 2 * ‖y‖ := by
  rw [norm_split y β, wt]
  linarith [abs_nonneg (y β)]

lemma wt_nonneg (β : Γ) (y : Ell1 Γ) : 0 ≤ wt β y := by unfold wt; positivity

lemma wt_add_le (β : Γ) (x y : Ell1 Γ) : wt β (x + y) ≤ wt β x + wt β y := by
  have h : (x + y) β = x β + y β := rfl
  unfold wt
  rw [h, vec_add, show x + y - (vec β (x β) + vec β (y β)) =
    (x - vec β (x β)) + (y - vec β (y β)) by abel]
  linarith [norm_add_le (x - vec β (x β)) (y - vec β (y β)), abs_add_le (x β) (y β)]

lemma wt_smul (β : Γ) (c : ℝ) (x : Ell1 Γ) : wt β (c • x) = |c| * wt β x := by
  have h : (c • x) β = c * x β := rfl
  unfold wt
  rw [h, vec_smul, ← smul_sub, norm_smul, abs_mul, Real.norm_eq_abs]
  ring

lemma continuous_wt (β : Γ) : Continuous (wt β : Ell1 Γ → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y => ?_).continuous
  have h1 := wt_add_le β (x - y) y
  have h2 := wt_add_le β (y - x) x
  rw [sub_add_cancel] at h1 h2
  have h3 := wt_le β (x - y)
  have h4 := wt_le β (y - x)
  rw [norm_sub_rev] at h4
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  constructor <;> simp only [NNReal.coe_ofNat] <;> linarith

/-- The function whose sublevel sets are the tiles. -/
noncomputable def gfun (β : Γ) (y : Ell1 Γ) : ℝ := wt β y ^ 2 + sq y / 8

lemma continuous_gfun (β : Γ) : Continuous (gfun β : Ell1 Γ → ℝ) :=
  ((continuous_wt β).pow 2).add (continuous_sq.div_const 8)

lemma gfun_convex (β : Γ) (x y : Ell1 Γ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    gfun β (a • x + b • y) ≤ a * gfun β x + b * gfun β y - a * b * sq (x - y) / 8 := by
  have h1 : wt β (a • x + b • y) ≤ a * wt β x + b * wt β y := by
    refine (wt_add_le _ _ _).trans ?_
    rw [wt_smul, wt_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : wt β (a • x + b • y) ^ 2 ≤ (a * wt β x + b * wt β y) ^ 2 :=
    pow_le_pow_left₀ (wt_nonneg _ _) h1 2
  have h3 : (a * wt β x + b * wt β y) ^ 2 ≤ a * wt β x ^ 2 + b * wt β y ^ 2 := by
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (wt β x - wt β y))]
  unfold gfun
  rw [sq_convex x y h]
  linarith

/-- The tiles: `rot (γ, x)` has `x` on its boundary and lies in a narrow cone around the direction
of the unit vector at `γ`. -/
def rot (p : Γ × Ell1 Γ) : Set (Ell1 Γ) := {y | gfun p.1 (y - (p.2 + vec p.1 1)) ≤ 9 / 8}

lemma gfun_vec (β : Γ) (s : ℝ) : gfun β (vec β s) = 9 / 8 * s ^ 2 := by
  have h : sq (vec β s) = s ^ 2 := by
    rw [sq_split _ β, vec_self, sub_self]
    simp [sq]
  unfold gfun wt
  rw [h, vec_self, sub_self, norm_zero, ← sq_abs s]
  ring

lemma isClosed_rot (p : Γ × Ell1 Γ) : IsClosed (rot p) :=
  isClosed_le ((continuous_gfun p.1).comp (continuous_id.sub continuous_const)) continuous_const

lemma lt_subset_interior (p : Γ × Ell1 Γ) {y : Ell1 Γ}
    (hy : gfun p.1 (y - (p.2 + vec p.1 1)) < 9 / 8) : y ∈ interior (rot p) :=
  interior_maximal (fun _ h => le_of_lt h)
    (isOpen_lt ((continuous_gfun p.1).comp (continuous_id.sub continuous_const))
      continuous_const) hy

lemma isConvexBody_rot (p : Γ × Ell1 Γ) : IsConvexBody (rot p) := by
  refine ⟨fun x hx y hy a b ha hb hab => ?_, isClosed_rot p, p.2 + vec p.1 1,
    lt_subset_interior p ?_⟩
  · have h1 := gfun_convex p.1 (x - (p.2 + vec p.1 1)) (y - (p.2 + vec p.1 1)) ha hb hab
    have h2 : a • (x - (p.2 + vec p.1 1)) + b • (y - (p.2 + vec p.1 1)) =
        a • x + b • y - (p.2 + vec p.1 1) := by
      obtain rfl : b = 1 - a := by linarith
      module
    rw [h2] at h1
    have h3 := mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg' (x - (p.2 + vec p.1 1) - (y - (p.2 + vec p.1 1))))
    have h4 := mul_le_mul_of_nonneg_left (show gfun _ _ ≤ _ from hx) ha
    have h5 := mul_le_mul_of_nonneg_left (show gfun _ _ ≤ _ from hy) hb
    change gfun _ _ ≤ _
    have h6 : a * (9 / 8) + b * (9 / 8) = 9 / 8 := by rw [← add_mul, hab, one_mul]
    linarith
  · have := gfun_vec p.1 0
    have h0 : vec p.1 0 = 0 := by simpa using vec_smul p.1 0 0
    rw [h0] at this
    rw [sub_self, this]
    norm_num

lemma isRotund_rot (p : Γ × Ell1 Γ) : IsRotund (rot p) := by
  refine ⟨isConvexBody_rot p, fun x y hseg => ?_⟩
  by_contra hne
  have hx : gfun _ _ ≤ _ := (isClosed_rot p).frontier_subset (hseg (left_mem_segment ℝ x y))
  have hy : gfun _ _ ≤ _ := (isClosed_rot p).frontier_subset (hseg (right_mem_segment ℝ x y))
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ frontier (rot p) :=
    hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  refine disjoint_interior_frontier.le_bot ⟨lt_subset_interior p ?_, hm⟩
  have h1 := gfun_convex p.1 (x - (p.2 + vec p.1 1)) (y - (p.2 + vec p.1 1))
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (x - (p.2 + vec p.1 1)) + (1 / 2 : ℝ) • (y - (p.2 + vec p.1 1)) =
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - (p.2 + vec p.1 1) by module,
    sub_sub_sub_cancel_right] at h1
  have h2 := sq_pos (sub_ne_zero.2 hne)
  linarith

lemma isBounded_rot (p : Γ × Ell1 Γ) : Bornology.IsBounded (rot p) := by
  refine (Metric.isBounded_iff_subset_closedBall (p.2 + vec p.1 1)).2 ⟨2, fun y hy => ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  have h1 : gfun _ _ ≤ _ := hy
  have h2 := norm_le_wt p.1 (y - (p.2 + vec p.1 1))
  have h3 := sq_nonneg' (y - (p.2 + vec p.1 1))
  unfold gfun at h1
  nlinarith [norm_nonneg (y - (p.2 + vec p.1 1))]

/-- The numerical core of the disjointness proof. -/
lemma rot_arith {p s A n Q : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A) (hnA : n ≤ A)
    (h1 : (2 * p + |s - 1|) ^ 2 + (s - 1) ^ 2 / 8 ≤ 9 / 8)
    (h2 : (A + 2 * |s|) ^ 2 + (Q + s ^ 2) / 8 ≤ 9 / 8) :
    (A + 2 * p) ^ 2 + (Q + (2 * n + p) * p) / 8 ≤ 9 / 8 := by
  have hs : 2 * p ≤ 9 / 8 * s := by
    set m := |s - 1| with hm
    have hm0 : 0 ≤ m := abs_nonneg _
    rw [← sq_abs (s - 1), ← hm] at h1
    have hm1 : m ≤ 1 := by nlinarith [mul_nonneg hp hm0, sq_nonneg p]
    have hms : 1 - m ≤ s := by linarith [neg_abs_le (s - 1)]
    have : 2 * p ≤ 9 / 8 * (1 - m) := by
      by_contra! h
      nlinarith [mul_nonneg hm0 (sub_nonneg.2 hm1)]
    linarith
  have hs0 : 0 ≤ s := by linarith
  rw [abs_of_nonneg hs0] at h2
  have e1 : (A + 2 * p) ^ 2 ≤ (A + 9 / 8 * s) ^ 2 := by gcongr
  have e2 : (2 * n + p) * p ≤ (2 * A + 9 / 16 * s) * (9 / 16 * s) := by
    have : p ≤ 9 / 16 * s := by linarith
    gcongr
  nlinarith [mul_nonneg hA hs0, sq_nonneg s]

lemma rot_disjoint (β : Γ) (a : Ell1 Γ) (γ : Γ) (x : Ell1 Γ) (ha : a γ = 0) (hne : γ ≠ β)
    (hx : x γ = 0) (hxN : x ∉ rot (β, a)) : Disjoint (rot (β, a)) (rot (γ, x)) := by
  refine disjoint_left.2 fun y hy hy' => hxN ?_
  set s := y γ with hs
  set u := y - x - vec γ s with hu
  set v := y - (a + vec β 1) - vec γ s with hv
  have hvγ : (y - (a + vec β 1)) γ = s := by
    have : (y - (a + vec β 1)) γ = y γ - (a γ + vec β 1 γ) := rfl
    rw [this, ha, vec_ne hne]; ring
  have huγ : (y - (x + vec γ 1)) γ = s - 1 := by
    have : (y - (x + vec γ 1)) γ = y γ - (x γ + vec γ 1 γ) := rfl
    rw [this, hx, vec_self]; ring
  have h1 : (2 * ‖u‖ + |s - 1|) ^ 2 + (s - 1) ^ 2 / 8 ≤ 9 / 8 := by
    have h : gfun _ _ ≤ _ := hy'
    dsimp only at h
    unfold gfun wt at h
    rw [sq_split _ γ, huγ] at h
    have e : y - (x + vec γ 1) - vec γ (s - 1) = u := by
      have := vec_add γ (s - 1) 1
      rw [sub_add_cancel] at this
      rw [hu, this]; abel
    rw [e] at h
    linarith [sq_nonneg' u]
  have hsub : ∀ w : Ell1 Γ, w γ = 0 → wt β (w + vec γ s) = wt β w + 2 * |s| := by
    intro w hw
    have e1 : (w + vec γ s) β = w β := by
      have : (w + vec γ s) β = w β + vec γ s β := rfl
      rw [this, vec_ne hne.symm, add_zero]
    have e2 : (w + vec γ s - vec β (w β)) γ = s := by
      have : (w + vec γ s - vec β (w β)) γ = w γ + vec γ s γ - vec β (w β) γ := rfl
      rw [this, hw, vec_self, vec_ne hne]; ring
    unfold wt
    rw [e1, norm_split _ γ, e2, show w + vec γ s - vec β (w β) - vec γ s = w - vec β (w β) by abel]
    ring
  have hv0 : v γ = 0 := by
    have : v γ = (y - (a + vec β 1)) γ - vec γ s γ := rfl
    rw [this, hvγ, vec_self, sub_self]
  have h2 : (wt β v + 2 * |s|) ^ 2 + (sq v + s ^ 2) / 8 ≤ 9 / 8 := by
    have h : gfun _ _ ≤ _ := hy
    dsimp only at h
    unfold gfun at h
    rw [sq_split _ γ, hvγ] at h
    have e : y - (a + vec β 1) = v + vec γ s := by rw [hv]; abel
    rw [← hsub v hv0, ← e]
    exact h
  have h3 := rot_arith (norm_nonneg u) (wt_nonneg β v) (norm_le_wt β v) h1 h2
  change gfun β (x - (a + vec β 1)) ≤ 9 / 8
  have e : x - (a + vec β 1) = v + -u := by rw [hu, hv]; abel
  have h4 := wt_add_le β v (-u)
  have h5 := wt_le β (-u)
  have h6 := sq_add_le v (-u)
  rw [norm_neg] at h5 h6
  rw [e]
  unfold gfun
  have h7 : wt β (v + -u) ^ 2 ≤ (wt β v + 2 * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (wt_nonneg _ _) (by linarith) 2
  linarith

end Ell1

/-- **Remark 1, second part.** If `Γ` is infinite and `|Γ| ^ ℵ₀ = |Γ|`, then `ℓ₁(Γ)` has a
disjoint tiling by bounded rotund bodies. In particular Corollary 4 fails for `ℓ₁(Γ)`. -/
theorem ell1_disjointTiling_rotund [Infinite Γ] (hΓ : #Γ ^ ℵ₀ = #Γ) :
    ∃ T : Set (Set (Ell1 Γ)), IsDisjointTiling T ∧
      ∀ C ∈ T, IsRotund C ∧ Bornology.IsBounded C := by
  obtain ⟨T, hT, h⟩ := Ell1.exists_tiling hΓ Ell1.rot Ell1.isConvexBody_rot
    (fun p h => by
      have : p.2 + Ell1.vec p.1 1 + Ell1.vec p.1 2 ∈ Ell1.rot p := h ▸ mem_univ _
      have : Ell1.gfun _ _ ≤ _ := this
      rw [add_sub_cancel_left, Ell1.gfun_vec] at this
      norm_num at this)
    (fun γ x => by
      change Ell1.gfun γ (x - (x + Ell1.vec γ 1)) ≤ 9 / 8
      have : x - (x + Ell1.vec γ 1) = Ell1.vec γ (-1) := by
        have := Ell1.vec_smul γ (-1) 1
        rw [mul_one, neg_one_smul] at this
        rw [this]; abel
      rw [this, Ell1.gfun_vec]
      norm_num) Ell1.rot_disjoint
  refine ⟨T, hT, fun C hC => ?_⟩
  obtain ⟨p, rfl⟩ := h C hC
  exact ⟨Ell1.isRotund_rot p, Ell1.isBounded_rot p⟩

lemma Ell1.one_lt_rank [Infinite Γ] : 1 < Module.rank ℝ (Ell1 Γ) := by
  obtain ⟨γ, δ, hne⟩ := exists_pair_ne Γ
  have hli : LinearIndependent ℝ ![Ell1.vec γ 1, Ell1.vec δ 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrArg (fun z : Ell1 Γ => z γ) h
    have h2 := congrArg (fun z : Ell1 Γ => z δ) h
    change s * Ell1.vec γ 1 γ + t * Ell1.vec δ 1 γ = 0 at h1
    change s * Ell1.vec γ 1 δ + t * Ell1.vec δ 1 δ = 0 at h2
    rw [Ell1.vec_self, Ell1.vec_ne hne] at h1
    rw [Ell1.vec_self, Ell1.vec_ne hne.symm] at h2
    exact ⟨by linarith, by linarith⟩
  have h : (2 : Cardinal.{u}) ≤ Module.rank ℝ (Ell1 Γ) := by
    simpa using hli.cardinal_lift_le_rank
  exact Cardinal.one_lt_two.trans_le h

/-- **Remark 1.** If `Γ` is infinite and `|Γ| ^ ℵ₀ = |Γ|`, then the conclusions of Theorem 1 and
of Corollaries 2, 3 and 4 all fail for `ℓ₁(Γ)`, for one and the same tiling. -/
theorem ell1_conclusions_fail [Infinite Γ] (hΓ : #Γ ^ ℵ₀ = #Γ) :
    1 < Module.rank ℝ (Ell1 Γ) ∧ ∃ T : Set (Set (Ell1 Γ)), IsDisjointTiling T ∧
      (∀ C ∈ T, IsRotund C) ∧ ¬ boundarySet T ⊆ closure {x | IsRegularPoint T x} ∧
      ¬ ∃ G ⊆ boundarySet T, boundarySet T ⊆ closure G ∧
        (∃ O, IsOpen O ∧ G = boundarySet T ∩ O) ∧ ∀ x ∈ G, IsFlatPoint T x := by
  obtain ⟨T, hT, h⟩ := ell1_disjointTiling_rotund hΓ
  exact ⟨Ell1.one_lt_rank, T, hT, fun C hC => (h C hC).1, hT.not_regularPoints_dense,
    hT.not_flatPoints_dense⟩

/-- The real numbers satisfy the hypothesis on `Γ`, so Remark 1 applies to `ℓ₁(ℝ)`. -/
theorem mk_real_power : #ℝ ^ ℵ₀ = #ℝ := by
  rw [Cardinal.mk_real, Cardinal.continuum_power_aleph0]

end DisjointConvexTilings
