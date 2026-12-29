import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Counting saddles in the unit disc

Let `w` be a continuous function on the unit disc that tends to infinity at the boundary and has no
local maximum. Then the number of saddles with `w < h` is smaller than the number of local minima
with `w < h`, when there is a saddle. The sublevel sets have no holes, so the paths from
the saddles down to the minima form a graph without cycles. The absence of cycles is proved with
branches of the logarithm of `(z - b') / (z - b)`.
-/

open Filter Topology Set Metric
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

/-! ### A counting lemma for graphs without cycles -/

/-- Suppose every nonempty set of edges `p` with end points `a p`, `b p` has a member whose end
points are separated by a function that is constant along the other edges of the set. Then there are
fewer edges than vertices. -/
theorem card_edges_lt {ι V : Type*} (S : Finset ι) (M : Finset V) (hM : M.Nonempty)
    (a b : ι → V) (ha : ∀ p ∈ S, a p ∈ M) (hb : ∀ p ∈ S, b p ∈ M)
    (h : ∀ S' ⊆ S, S'.Nonempty → ∃ p ∈ S', ∃ κ : V → Prop,
      (∀ q ∈ S', q ≠ p → (κ (a q) ↔ κ (b q))) ∧ κ (a p) ∧ ¬ κ (b p)) :
    S.card + 1 ≤ M.card := by
  classical
  obtain ⟨v₀, hv₀⟩ := hM
  let e : Option S → (M → ℚ) := fun o => match o with
    | none => Pi.single ⟨v₀, hv₀⟩ 1
    | some p => Pi.single ⟨a p, ha p p.2⟩ 1 - Pi.single ⟨b p, hb p p.2⟩ 1
  have hli : LinearIndependent ℚ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ φ : M → ℚ, g none * φ ⟨v₀, hv₀⟩ +
        ∑ p : S, g (some p) * (φ ⟨a p, ha p p.2⟩ - φ ⟨b p, hb p p.2⟩) = 0 := by
      intro φ
      have h1 := congrArg (fun x : M → ℚ => ∑ m, x m * φ m) hg
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, Fintype.sum_option, add_mul, Finset.sum_mul,
        Finset.sum_add_distrib] at h1
      rw [Finset.sum_comm] at h1
      rw [← h1]
      congr 1
      · simp [e, Pi.single_apply]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp [e, Pi.single_apply, mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h0 : g none = 0 := by simpa using key fun _ => 1
    have hall : ∀ p : S, g (some p) = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨p₀, hp₀⟩ := hne
      let S' : Finset ι := S.filter fun p => ∃ hp : p ∈ S, g (some ⟨p, hp⟩) ≠ 0
      obtain ⟨p, hp, κ, h1, h2, h3⟩ := h S' (Finset.filter_subset _ _)
        ⟨p₀, Finset.mem_filter.2 ⟨p₀.2, p₀.2, hp₀⟩⟩
      obtain ⟨hpS, _, hgp⟩ := Finset.mem_filter.1 hp
      have h4 := key fun m => if κ m then 1 else 0
      rw [h0, zero_mul, zero_add, Finset.sum_eq_single ⟨p, hpS⟩] at h4
      · simp [h2, h3] at h4; exact hgp h4
      · intro q _ hq
        by_cases hgq : g (some q) = 0
        · simp [hgq]
        · have := h1 q (Finset.mem_filter.2 ⟨q.2, q.2, hgq⟩) fun e => hq (Subtype.ext e)
          simp [this]
      · simp
    intro o
    cases o with
    | none => exact h0
    | some p => exact hall p
  have := hli.fintype_card_le_finrank
  simpa using this

/-! ### Branches of the logarithm -/

/-- `(z - b') / (z - b)` has a continuous logarithm on `Y`. -/
def HasLog (Y : Set ℂ) (b b' : ℂ) : Prop :=
  ∃ L : ℂ → ℂ, ContinuousOn L Y ∧ ∀ z ∈ Y, Complex.exp (L z) * (z - b) = z - b'

private lemma hasLog_of_near {Y : Set ℂ} {b b' : ℂ} {δ : ℝ} (hδ : ∀ z ∈ Y, δ ≤ ‖z - b‖)
    (hb : ‖b - b'‖ < δ) : HasLog Y b b' := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (norm_nonneg _) hb
  have hne : ∀ z ∈ Y, z - b ≠ 0 := fun z hz => norm_pos_iff.1 (hδ0.trans_le (hδ z hz))
  have hslit : ∀ z ∈ Y, 1 + (b - b') / (z - b) ∈ Complex.slitPlane := by
    intro z hz
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (hδ0.trans_le (hδ z hz))]
    exact hb.trans_le (hδ z hz)
  refine ⟨fun z => Complex.log (1 + (b - b') / (z - b)), ?_, fun z hz => ?_⟩
  · refine ContinuousOn.clog ?_ hslit
    exact continuousOn_const.add (continuousOn_const.div (by fun_prop) hne)
  · rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]
    have := hne z hz
    field_simp
    ring

private lemma HasLog.symm {Y : Set ℂ} {b b' : ℂ} (h : HasLog Y b b') : HasLog Y b' b := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨fun z => -L z, h1.neg, fun z hz => ?_⟩
  rw [← h2 z hz, ← mul_assoc, ← Complex.exp_add]
  simp

private lemma HasLog.trans {Y : Set ℂ} {a b c : ℂ} (h : HasLog Y a b) (h' : HasLog Y b c) :
    HasLog Y a c := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨L', h1', h2'⟩ := h'
  refine ⟨fun z => L' z + L z, h1'.add h1, fun z hz => ?_⟩
  rw [Complex.exp_add, mul_assoc, h2 z hz, h2' z hz]

private lemma hasLog_of_connected {E Y : Set ℂ} (hE : IsPreconnected E) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ b ∈ E, ∀ z ∈ Y, δ ≤ ‖z - b‖) {b b' : ℂ} (hb : b ∈ E) (hb' : b' ∈ E) :
    HasLog Y b b' := by
  refine hE.induction₂ (HasLog Y) (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => h.symm) hb hb'
  refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (ball_mem_nhds x hδ0) ?_)
  intro y hy
  refine hasLog_of_near (hδ x hx) ?_
  rwa [← dist_eq_norm, dist_comm]

/-- Two points of an open connected set `H` give a logarithm on each compact set outside `H`. -/
lemma hasLog_of_disjoint {Y H : Set ℂ} (hY : IsCompact Y) (hH : IsOpen H) (hHc : IsPreconnected H)
    (hd : Disjoint Y H) {b b' : ℂ} (hb : b ∈ H) (hb' : b' ∈ H) : HasLog Y b b' := by
  have hpc : IsPathConnected H := hH.isConnected_iff_isPathConnected.1 ⟨⟨b, hb⟩, hHc⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn b hb b' hb'
  have hE : IsCompact (range γ) := isCompact_range γ.continuous
  have hEc : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hEH : range γ ⊆ H := by rintro _ ⟨t, rfl⟩; exact hγ t
  obtain ⟨δ, hδ, h⟩ := (hd.mono_right hEH).exists_thickenings hY hE.isClosed
  refine hasLog_of_connected hEc hδ (fun e he z hz => ?_) ⟨0, by simp⟩ ⟨1, by simp⟩
  by_contra hlt
  push Not at hlt
  refine disjoint_left.1 h (mem_thickening_iff.2 ⟨z, hz, ?_⟩) (self_subset_thickening hδ _ he)
  rwa [dist_comm, dist_eq_norm]

/-- Two continuous logarithms of the same function differ by a constant on a connected set. -/
lemma eq_of_exp_eq_one {Z : Set ℂ} (hZ : IsPreconnected Z) {f : ℂ → ℂ} (hf : ContinuousOn f Z)
    (h : ∀ z ∈ Z, Complex.exp (f z) = 1) {x y : ℂ} (hx : x ∈ Z) (hy : y ∈ Z) :
    (f x).im = (f y).im := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  let g : ℂ → ℝ := fun z => (f z).im / (2 * Real.pi)
  have hg : ContinuousOn g Z := (Complex.continuous_im.comp_continuousOn hf).div_const _
  have hint : ∀ z ∈ Z, ∃ n : ℤ, g z = n := by
    intro z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h z hz)
    refine ⟨n, ?_⟩
    simp only [g, hn]
    field_simp
    simp
    ring
  have hord := (hZ.image g hg).ordConnected
  have aux : ∀ x ∈ Z, ∀ y ∈ Z, g x ≤ g y := by
    intro x hx y hy
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := hint x hx
    obtain ⟨m, hm⟩ := hint y hy
    rw [hn, hm] at hlt
    have hmn : m + 1 ≤ n := by exact_mod_cast hlt
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    obtain ⟨z, hz, hgz⟩ := hord.out (mem_image_of_mem g hy) (mem_image_of_mem g hx)
      (show (m : ℝ) + 1 / 2 ∈ Icc (g y) (g x) by rw [hn, hm]; constructor <;> linarith)
    obtain ⟨k, hk⟩ := hint z hz
    rw [hk] at hgz
    have h1 : (2 * k : ℝ) = 2 * m + 1 := by linarith
    have h2 : 2 * k = 2 * m + 1 := by exact_mod_cast h1
    omega
  have := le_antisymm (aux x hx y hy) (aux y hy x hx)
  simp only [g] at this
  field_simp at this
  exact this

/-- **Separation at a saddle.** -/
theorem separation {Y H : Set ℂ} (hY : IsCompact Y) (hH : IsOpen H) (hHc : IsPreconnected H)
    (hd : Disjoint Y H) {p v u : ℂ} {ε : ℝ} (hε : 0 < ε) (hvu : (v * conj u).im ≠ 0)
    (hv : ∀ t : ℝ, |t| ≤ ε → p + t * v ∈ Y) (hu : ∀ t : ℝ, t ≠ 0 → |t| ≤ ε → p + t * u ∈ H)
    {Z : Set ℂ} (hZ : IsPreconnected Z) (hZY : Z ⊆ Y) (hpZ : p ∉ Z)
    (h1 : p + (ε : ℝ) * v ∈ Z) (h2 : p + (-ε : ℝ) * v ∈ Z) : False := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hvu
  have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨L, hL, hLe⟩ := hasLog_of_disjoint hY hH hHc hd (hu ε hε.ne' (abs_of_pos hε).le)
    (hu (-ε) (by linarith) (by rw [abs_neg, abs_of_pos hε]))
  set b : ℂ := p + (ε : ℝ) * u with hb
  set b' : ℂ := p + (-ε : ℝ) * u with hb'
  have hbY : ∀ z ∈ Y, z - b ≠ 0 := fun z hz h => disjoint_left.1 hd hz
    (sub_eq_zero.1 h ▸ hu ε hε.ne' (abs_of_pos hε).le)
  let q : ℂ → ℂ := fun z => (z - b') / (z - b)
  have hq : ContinuousOn q Y := ContinuousOn.div (by fun_prop) (by fun_prop) hbY
  have hqL : ∀ z ∈ Y, Complex.exp (L z) = q z := fun z hz => by
    rw [eq_div_iff (hbY z hz), hLe z hz]
  have hq0 : ∀ z ∈ Y, q z ≠ 0 := fun z hz => hqL z hz ▸ Complex.exp_ne_zero _
  -- the principal branch on `Z`
  have hsZ : ∀ z ∈ Z, q z ∈ Complex.slitPlane := by
    intro z hz
    by_contra hns
    rw [Complex.mem_slitPlane_iff, not_or] at hns
    push Not at hns
    obtain ⟨hre, him⟩ := hns
    set r : ℝ := -(q z).re with hr
    have hr0 : 0 ≤ r := by linarith
    have hqr : q z = -(r : ℂ) := by apply Complex.ext <;> simp [hr, him]
    have h3 : z - b' = -(r : ℂ) * (z - b) := by
      rw [← hqr]; exact (div_mul_cancel₀ _ (hbY z (hZY hz))).symm
    have h1r : (1 + r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + r : ℝ) ≠ 0)
    have h1r' : (0 : ℝ) < 1 + r := by linarith
    set t : ℝ := ε * (r - 1) / (1 + r) with ht
    have hzt : z = p + t * u := by
      have h4 : z * (1 + r) = b' + r * b := by linear_combination h3
      have h5 : (t : ℂ) * (1 + r) = ε * (r - 1) := by
        rw [ht]; push_cast; field_simp
      have h6 : z * (1 + r) = (p + t * u) * (1 + r) := by
        rw [h4, hb, hb', add_mul, mul_right_comm, h5]; push_cast; ring
      exact mul_right_cancel₀ h1r h6
    have hte : |t| ≤ ε := by
      rw [ht, abs_le]
      constructor
      · rw [le_div_iff₀ h1r']; nlinarith
      · rw [div_le_iff₀ h1r']; nlinarith
    by_cases ht0 : t = 0
    · exact hpZ (by simpa [hzt, ht0] using hz)
    · exact disjoint_left.1 hd (hZY hz) (hzt ▸ hu t ht0 hte)
  -- the other branch on the segment
  let T : Set ℂ := (fun t : ℝ => p + t * v) '' Icc (-ε) ε
  have hTY : T ⊆ Y := by
    rintro _ ⟨t, ht, rfl⟩; exact hv t (abs_le.2 ht)
  have hT : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
  have hsT : ∀ z ∈ T, -q z ∈ Complex.slitPlane := by
    intro z hz
    by_contra hns
    rw [Complex.mem_slitPlane_iff, not_or] at hns
    push Not at hns
    obtain ⟨hre, him⟩ := hns
    set r : ℝ := (q z).re with hr
    have hr0 : 0 ≤ r := by simpa using hre
    have hqr : q z = (r : ℂ) := by apply Complex.ext <;> simp [hr] ; simpa using him
    have h3 : z - b' = (r : ℂ) * (z - b) := by
      rw [← hqr]; exact (div_mul_cancel₀ _ (hbY z (hTY hz))).symm
    obtain ⟨t, _, rfl⟩ := hz
    have h4 : (((1 - r) * t : ℝ) : ℂ) * (v * conj u) = ((-(1 + r) * ε : ℝ) : ℂ) * (u * conj u) := by
      rw [hb, hb'] at h3
      push_cast at h3 ⊢
      linear_combination (conj u) * h3
    have h5 := congrArg Complex.im h4
    rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_conj, Complex.ofReal_im,
      mul_zero] at h5
    have h6 := congrArg Complex.re h4
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, (mul_eq_zero.1 h5).resolve_right hvu,
      Complex.mul_conj, Complex.ofReal_re, zero_mul] at h6
    have h7 := Complex.normSq_pos.2 hu0
    have : 0 < (1 + r) * ε * Complex.normSq u := by positivity
    linarith
  have hpT : p + (ε : ℝ) * v ∈ T := ⟨ε, ⟨by linarith, le_rfl⟩, rfl⟩
  have hmT : p + (-ε : ℝ) * v ∈ T := ⟨-ε, ⟨le_rfl, by linarith⟩, rfl⟩
  have e1 := eq_of_exp_eq_one hZ (f := fun z => L z - Complex.log (q z))
    ((hL.mono hZY).sub ((hq.mono hZY).clog hsZ))
    (fun z hz => by
      rw [Complex.exp_sub, hqL z (hZY hz), Complex.exp_log (hq0 z (hZY hz)),
        div_self (hq0 z (hZY hz))]) h1 h2
  have e2 := eq_of_exp_eq_one hT (f := fun z => L z - Real.pi * Complex.I - Complex.log (-q z))
    (((hL.mono hTY).sub continuousOn_const).sub ((hq.mono hTY).neg.clog hsT))
    (fun z hz => by
      have h0 := hq0 z (hTY hz)
      rw [Complex.exp_sub, Complex.exp_sub, hqL z (hTY hz), Complex.exp_log (neg_ne_zero.2 h0),
        Complex.exp_pi_mul_I]
      field_simp) hpT hmT
  simp only [Complex.sub_im, Complex.log_im] at e1 e2
  have him : ∀ t : ℝ, |t| = ε → 0 < -t * (v * conj u).im * (q (p + t * v)).im := by
    intro t ht
    have hz : p + t * v ∈ Y := hv t ht.le
    have hzb := hbY _ hz
    have h3 : (q (p + t * v)).im =
        (-2 * t * ε * (v * conj u).im) / Complex.normSq (p + t * v - b) := by
      have : q (p + t * v) = (p + t * v - b') * conj (p + t * v - b) *
          ((Complex.normSq (p + t * v - b))⁻¹ : ℝ) := by
        simp only [q, div_eq_mul_inv, Complex.inv_def]
        push_cast; ring
      rw [this, Complex.im_mul_ofReal, ← div_eq_mul_inv]
      congr 1
      simp [hb, hb']
      ring
    rw [h3]
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
    have h4 := Complex.normSq_pos.2 hzb
    have h5 : 0 < 2 * ε * (t * (v * conj u).im) ^ 2 := by positivity
    rw [mul_div_assoc']
    apply div_pos _ h4
    linarith
  have i1 := him ε (abs_of_pos hε)
  have i2 := him (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hvu with hneg | hpos
  · have j1 : 0 < (q (p + (ε : ℝ) * v)).im :=
      pos_of_mul_pos_right i1 (by nlinarith)
    have j2 : (q (p + (-ε : ℝ) * v)).im < 0 := by
      by_contra hcon; push Not at hcon
      nlinarith [mul_nonneg (mul_nonneg hε.le (neg_nonneg.2 hneg.le)) hcon]
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos j1, Complex.arg_neg_eq_arg_add_pi_of_im_neg j2]
      at e2
    linarith
  · have j2 : 0 < (q (p + (-ε : ℝ) * v)).im :=
      pos_of_mul_pos_right i2 (by nlinarith)
    have j1 : (q (p + (ε : ℝ) * v)).im < 0 := by
      by_contra hcon; push Not at hcon
      nlinarith [mul_nonneg (mul_nonneg hε.le hpos.le) hcon]
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos j2, Complex.arg_neg_eq_arg_add_pi_of_im_neg j1]
      at e2
    linarith

/-! ### Sublevel sets in the disc -/

section disc

variable {w : ℂ → ℝ}

private lemma isOpen_high (hw : ContinuousOn w (ball 0 1)) (c : ℝ) :
    IsOpen {z ∈ ball (0 : ℂ) 1 | c < w z} := by
  simpa [inter_def] using hw.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := c))

private lemma isOpen_low (hw : ContinuousOn w (ball 0 1)) (c : ℝ) :
    IsOpen {z ∈ ball (0 : ℂ) 1 | w z < c} := by
  simpa [inter_def] using hw.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := c))

/-- A component of an open set is relatively closed. -/
private lemma mem_component {H : Set ℂ} (hH : IsOpen H) {b z : ℂ} (hz : z ∈ H)
    (hzc : z ∈ closure (connectedComponentIn H b)) : z ∈ connectedComponentIn H b := by
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hzc _ hH.connectedComponentIn
    (mem_connectedComponentIn hz)
  rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
  exact mem_connectedComponentIn hz

private lemma isPreconnected_annulus {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  have : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo r 1 ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖z‖, z.arg), ⟨⟨h1, h2⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨s, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have : ‖(s : ℂ) * Complex.exp (θ * Complex.I)‖ = s := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hr.trans h1.le)]
      simp only [mem_ofPred_eq, this]
      exact ⟨h1, h2⟩
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- Without local maxima the sets where `w` is large are connected. -/
lemma isPreconnected_high (hw : ContinuousOn w (ball 0 1))
    (hK : ∀ M, IsCompact {z ∈ ball (0 : ℂ) 1 | w z ≤ M})
    (hmax : ∀ z ∈ ball (0 : ℂ) 1, ¬ IsLocalMax w z) (c : ℝ) :
    IsPreconnected {z ∈ ball (0 : ℂ) 1 | c < w z} := by
  set H := {z ∈ ball (0 : ℂ) 1 | c < w z} with hHdef
  have hH : IsOpen H := isOpen_high hw c
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, w z ≤ c → ‖z‖ ≤ r := by
    rcases {z ∈ ball (0 : ℂ) 1 | w z ≤ c}.eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, one_pos, fun z hz hzc => ?_⟩
      exact absurd (show z ∈ {z ∈ ball (0 : ℂ) 1 | w z ≤ c} from ⟨hz, hzc⟩)
        (by rw [he]; exact notMem_empty z)
    · obtain ⟨x, hx, hxm⟩ := (hK c).exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖x‖, norm_nonneg _, by simpa using hx.1, fun z hz hzc => hxm ⟨hz, hzc⟩⟩
  have hA := isPreconnected_annulus hr0
  set A := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} with hAdef
  have hAH : A ⊆ H := by
    rintro z ⟨h1, h2⟩
    have hz : z ∈ ball (0 : ℂ) 1 := by simpa using h2
    refine ⟨hz, ?_⟩
    by_contra h
    exact absurd (hr z hz (not_lt.1 h)) (not_le.2 h1)
  have hx₀ : (((r + 1) / 2 : ℝ) : ℂ) ∈ A := by
    have : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    simp only [hAdef, mem_ofPred_eq, this]
    constructor <;> linarith
  refine isPreconnected_of_forall (((r + 1) / 2 : ℝ) : ℂ) fun b hb => ?_
  set R := connectedComponentIn H b with hR
  have hbR : b ∈ R := mem_connectedComponentIn hb
  have hRo : IsOpen R := hH.connectedComponentIn
  have hRH : R ⊆ H := connectedComponentIn_subset _ _
  by_cases hmeet : (R ∩ A).Nonempty
  · obtain ⟨y, hy1, hy2⟩ := hmeet
    exact ⟨R ∪ A, union_subset hRH hAH, Or.inr hx₀, Or.inl hbR,
      isPreconnected_connectedComponentIn.union y hy1 hy2 hA⟩
  · exfalso
    have hRr : R ⊆ closedBall 0 r := by
      intro z hz
      by_contra h
      have h1 : r < ‖z‖ := by simpa using h
      exact hmeet ⟨z, hz, h1, by simpa using (hRH hz).1⟩
    have hclr : closure R ⊆ closedBall 0 r := closure_minimal hRr isClosed_closedBall
    have hclb : closure R ⊆ ball 0 1 := hclr.trans (closedBall_subset_ball hr1)
    obtain ⟨x, hx, hxm⟩ := ((isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
      hclr).exists_isMaxOn ⟨b, subset_closure hbR⟩ (hw.mono hclb)
    have hxH : x ∈ H := ⟨hclb hx, hb.2.trans_le (hxm (subset_closure hbR))⟩
    have hxR : x ∈ R := mem_component hH hxH hx
    exact hmax x (hclb hx) (mem_of_superset (hRo.mem_nhds hxR) fun y hy => hxm (subset_closure hy))

/-- Each component of a set `w < c` has a local minimum. -/
private lemma exists_localMin (hw : ContinuousOn w (ball 0 1))
    (hK : ∀ M, IsCompact {z ∈ ball (0 : ℂ) 1 | w z ≤ M}) {c : ℝ} {x : ℂ}
    (hx : x ∈ {z ∈ ball (0 : ℂ) 1 | w z < c}) :
    ∃ m ∈ connectedComponentIn {z ∈ ball (0 : ℂ) 1 | w z < c} x, IsLocalMin w m := by
  set O := {z ∈ ball (0 : ℂ) 1 | w z < c}
  have hO : IsOpen O := isOpen_low hw c
  set R := connectedComponentIn O x
  have hxR : x ∈ R := mem_connectedComponentIn hx
  have hRO : R ⊆ O := connectedComponentIn_subset _ _
  have hcl : closure R ⊆ {z ∈ ball (0 : ℂ) 1 | w z ≤ c} :=
    closure_minimal (fun z hz => ⟨(hRO hz).1, (hRO hz).2.le⟩) (hK c).isClosed
  obtain ⟨m, hm, hmin⟩ := ((hK c).of_isClosed_subset isClosed_closure hcl).exists_isMinOn
    ⟨x, subset_closure hxR⟩ (hw.mono fun z hz => (hcl hz).1)
  have hmO : m ∈ O := ⟨(hcl hm).1, lt_of_le_of_lt (hmin (subset_closure hxR)) hx.2⟩
  have hmR : m ∈ R := mem_component hO hmO hm
  exact ⟨m, hmR, mem_of_superset (hO.connectedComponentIn.mem_nhds hmR)
    fun y hy => hmin (subset_closure hy)⟩

/-- At `p` the function `w` has a strict local maximum along one line and a strict local minimum
along another line. -/
def IsSaddle (w : ℂ → ℝ) (p : ℂ) : Prop :=
  ∃ v u : ℂ, (v * conj u).im ≠ 0 ∧ (∀ᶠ t : ℝ in 𝓝[≠] 0, w (p + t * v) < w p) ∧
    ∀ᶠ t : ℝ in 𝓝[≠] 0, w p < w (p + t * u)

/-- **The saddle count.** -/
theorem card_saddles_lt (hw : ContinuousOn w (ball 0 1))
    (hK : ∀ M, IsCompact {z ∈ ball (0 : ℂ) 1 | w z ≤ M})
    (hmax : ∀ z ∈ ball (0 : ℂ) 1, ¬ IsLocalMax w z) {h : ℝ} {S M : Finset ℂ}
    (hS : ∀ p ∈ S, p ∈ ball (0 : ℂ) 1 ∧ w p < h ∧ IsSaddle w p)
    (hM : ∀ z ∈ ball (0 : ℂ) 1, w z < h → IsLocalMin w z → z ∈ M) (hne : S.Nonempty) :
    S.card + 1 ≤ M.card := by
  -- local data at a saddle
  have hloc : ∀ p ∈ S, ∃ v u : ℂ, ∃ ε : ℝ, 0 < ε ∧ (v * conj u).im ≠ 0 ∧
      (∀ t : ℝ, |t| ≤ ε → p + t * v ∈ ball (0 : ℂ) 1 ∧ p + t * u ∈ ball (0 : ℂ) 1) ∧
      (∀ t : ℝ, t ≠ 0 → |t| ≤ ε → w (p + t * v) < w p) ∧
      ∀ t : ℝ, t ≠ 0 → |t| ≤ ε → w p < w (p + t * u) := by
    intro p hp
    obtain ⟨hpb, -, v, u, hvu, h1, h2⟩ := hS p hp
    have hin : ∀ v : ℂ, ∀ᶠ t : ℝ in 𝓝 0, p + t * v ∈ ball (0 : ℂ) 1 := by
      intro v
      have hc : ContinuousAt (fun t : ℝ => p + t * v) 0 := by fun_prop
      exact hc.eventually_mem (isOpen_ball.mem_nhds (by simpa using hpb))
    rw [eventually_nhdsWithin_iff] at h1 h2
    obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff_ball.1
      (((hin v).and (hin u)).and (h1.and h2))
    refine ⟨v, u, ε / 2, by positivity, hvu, fun t ht => ?_, fun t ht0 ht => ?_, fun t ht0 ht => ?_⟩
    all_goals
      have := hall t (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)
    · exact this.1
    · exact this.2.1 ht0
    · exact this.2.2 ht0
  choose! v u ε hε hvu hb hlow hhigh using hloc
  let O : ℂ → Set ℂ := fun p => {z ∈ ball (0 : ℂ) 1 | w z < w p}
  have hxO : ∀ p ∈ S, ∀ t : ℝ, t ≠ 0 → |t| ≤ ε p → p + t * v p ∈ O p := fun p hp t h0 ht =>
    ⟨(hb p hp t ht).1, hlow p hp t h0 ht⟩
  have hx1 : ∀ p ∈ S, p + (ε p : ℝ) * v p ∈ O p := fun p hp =>
    hxO p hp _ (hε p hp).ne' (abs_of_pos (hε p hp)).le
  have hx2 : ∀ p ∈ S, p + (-ε p : ℝ) * v p ∈ O p := fun p hp =>
    hxO p hp _ (neg_ne_zero.2 (hε p hp).ne') (by rw [abs_neg, abs_of_pos (hε p hp)])
  have hm1 : ∀ p ∈ S, ∃ m ∈ connectedComponentIn (O p) (p + (ε p : ℝ) * v p), IsLocalMin w m :=
    fun p hp => exists_localMin hw hK (hx1 p hp)
  have hm2 : ∀ p ∈ S, ∃ m ∈ connectedComponentIn (O p) (p + (-ε p : ℝ) * v p), IsLocalMin w m :=
    fun p hp => exists_localMin hw hK (hx2 p hp)
  choose! a ha ha' using hm1
  choose! b hb1 hb' using hm2
  have hsub : ∀ p x, connectedComponentIn (O p) x ⊆ O p := fun p x => connectedComponentIn_subset _ _
  have haM : ∀ p ∈ S, a p ∈ M := fun p hp => hM _ (hsub _ _ (ha p hp)).1
    ((hsub _ _ (ha p hp)).2.trans (hS p hp).2.1) (ha' p hp)
  have hbM : ∀ p ∈ S, b p ∈ M := fun p hp => hM _ (hsub _ _ (hb1 p hp)).1
    ((hsub _ _ (hb1 p hp)).2.trans (hS p hp).2.1) (hb' p hp)
  obtain ⟨p₀, hp₀⟩ := hne
  refine card_edges_lt S M ⟨a p₀, haM p₀ hp₀⟩ a b haM hbM fun S' hS' hne' => ?_
  obtain ⟨p, hp, hpmax⟩ := S'.exists_max_image w hne'
  have hpS := hS' hp
  set Y := {z ∈ ball (0 : ℂ) 1 | w z ≤ w p} with hY
  have hpY : p ∈ Y := ⟨(hS p hpS).1, le_rfl⟩
  refine ⟨p, hp, fun z => z ∈ connectedComponentIn (Y \ {p}) (a p), fun q hq hqp => ?_, ?_, ?_⟩
  · -- the path through another saddle avoids `p`
    have hqS := hS' hq
    let I : Set ℂ := (fun t : ℝ => q + t * v q) '' Icc (-ε q) (ε q)
    have hI : IsPreconnected I := isPreconnected_Icc.image _ (by fun_prop)
    have hOq : O q ⊆ Y \ {p} := fun z hz => ⟨⟨hz.1, hz.2.le.trans (hpmax q hq)⟩, by
      rintro rfl; exact absurd hz.2 (not_lt.2 (hpmax q hq))⟩
    have hIY : I ⊆ Y \ {p} := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases ht0 : t = 0
      · simp only [ht0, Complex.ofReal_zero, zero_mul, add_zero]
        exact ⟨⟨(hS q hqS).1, hpmax q hq⟩, hqp⟩
      · exact hOq (hxO q hqS t ht0 (abs_le.2 ht))
    have hpos := hε q hqS
    have c1 := (isPreconnected_connectedComponentIn (F := O q)
      (x := q + (ε q : ℝ) * v q)).union _ (mem_connectedComponentIn (hx1 q hqS))
      (show q + (ε q : ℝ) * v q ∈ I from ⟨ε q, ⟨by linarith, le_rfl⟩, rfl⟩) hI
    have c2 := c1.union' ⟨q + (-ε q : ℝ) * v q, Or.inr ⟨-ε q, ⟨le_rfl, by linarith⟩, rfl⟩,
      mem_connectedComponentIn (hx2 q hqS)⟩ isPreconnected_connectedComponentIn
    have hsubY := union_subset (union_subset ((hsub q (q + (ε q : ℝ) * v q)).trans hOq) hIY)
      ((hsub q (q + (-ε q : ℝ) * v q)).trans hOq)
    constructor
    · intro h1
      rw [connectedComponentIn_eq h1]
      exact c2.subset_connectedComponentIn (Or.inl (Or.inl (ha q hqS))) hsubY (Or.inr (hb1 q hqS))
    · intro h1
      rw [connectedComponentIn_eq h1]
      exact c2.subset_connectedComponentIn (Or.inr (hb1 q hqS)) hsubY (Or.inl (Or.inl (ha q hqS)))
  · have h1 := hsub _ _ (ha p hpS)
    exact mem_connectedComponentIn ⟨⟨h1.1, h1.2.le⟩, by
      intro h2; rw [mem_singleton_iff] at h2; exact absurd h1.2 (by rw [h2]; exact lt_irrefl _)⟩
  · intro hcon
    have hOp : O p ⊆ Y \ {p} := fun z hz => ⟨⟨hz.1, hz.2.le⟩, by
      rintro rfl; exact absurd hz.2 (lt_irrefl _)⟩
    have c1 := (isPreconnected_connectedComponentIn (F := O p)
      (x := p + (ε p : ℝ) * v p)).union _ (ha p hpS)
      (mem_connectedComponentIn (hOp (hsub _ _ (ha p hpS)))) isPreconnected_connectedComponentIn
      (t := connectedComponentIn (Y \ {p}) (a p))
    have c2 := c1.union' ⟨b p, Or.inr hcon, hb1 p hpS⟩ isPreconnected_connectedComponentIn
    have hsubY := union_subset (union_subset ((hsub p (p + (ε p : ℝ) * v p)).trans hOp)
      (connectedComponentIn_subset (Y \ {p}) (a p))) ((hsub p (p + (-ε p : ℝ) * v p)).trans hOp)
    refine separation (H := {z ∈ ball (0 : ℂ) 1 | w p < w z}) (hK (w p)) (isOpen_high hw _)
      (isPreconnected_high hw hK hmax _) ?_ (hε p hpS) (hvu p hpS) (fun t ht => ?_)
      (fun t h0 ht => ⟨(hb p hpS t ht).2, hhigh p hpS t h0 ht⟩) c2
      (hsubY.trans sdiff_subset) (fun h => (hsubY h).2 rfl)
      (Or.inl (Or.inl (mem_connectedComponentIn (hx1 p hpS))))
      (Or.inr (mem_connectedComponentIn (hx2 p hpS)))
    · exact disjoint_left.2 fun z h1 h2 => absurd h1.2 (not_le.2 h2.2)
    · by_cases ht0 : t = 0
      · simp only [ht0, Complex.ofReal_zero, zero_mul, add_zero]; exact hpY
      · exact (hOp (hxO p hpS t ht0 ht)).1

end disc

end ErdosContinuumLemniscateArea
