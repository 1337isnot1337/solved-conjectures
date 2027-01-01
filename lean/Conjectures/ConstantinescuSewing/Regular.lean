import Conjectures.ConstantinescuSewing.Sewing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Regular points of the sewing function

At all points that do not correspond to a vertex of the zigzag the boundary values of the map `g`
extend analytically with nonzero derivative. So the sewing function is real analytic with positive
derivative outside a locally finite set.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

open Data

local notation "π" => Real.pi

/-- `f` is analytic at `z` with nonzero derivative. -/
def Bih (f : ℂ → ℂ) (z : ℂ) : Prop := AnalyticAt ℂ f z ∧ deriv f z ≠ 0

lemma Bih.comp {f h : ℂ → ℂ} {z : ℂ} (hf : Bih f (h z)) (hh : Bih h z) : Bih (f ∘ h) z :=
  ⟨hf.1.comp hh.1, by
    rw [deriv_comp _ hf.1.differentiableAt hh.1.differentiableAt]; exact mul_ne_zero hf.2 hh.2⟩

lemma Bih.inv {f : ℂ → ℂ} {z : ℂ} (hf : Bih f z) :
    ∃ h, Bih h (f z) ∧ h (f z) = z ∧ (∀ᶠ w in 𝓝 z, h (f w) = w) ∧ ∀ᶠ w in 𝓝 (f z), f (h w) = w := by
  have hs := hf.1.hasStrictDerivAt
  refine ⟨hs.localInverse _ _ _ hf.2, ⟨hf.1.analyticAt_localInverse hf.2, ?_⟩,
    (hs.eventually_left_inverse hf.2).self_of_nhds, hs.eventually_left_inverse hf.2,
    hs.eventually_right_inverse hf.2⟩
  rw [(hs.to_localInverse hf.2).hasDerivAt.deriv]
  exact inv_ne_zero hf.2

lemma Bih.congr {f h : ℂ → ℂ} {z : ℂ} (hf : Bih f z) (e : f =ᶠ[𝓝 z] h) : Bih h z :=
  ⟨hf.1.congr e, by rw [← e.deriv_eq]; exact hf.2⟩

variable {D : Set ℂ} {σ : ℝ → ℂ} {Q : Set ℝ} {z₀ : ℂ} {Φ F : ℂ → ℂ} {X : ℝ → ℝ} {a : ℝ}
  {g : ℂ → ℂ} {T : ℝ → ℝ}

lemma Norm.exists_reg (h : Norm D σ X a g T) (hX : HMap D σ Q z₀ Φ F X) {z : ℂ} {r : ℝ}
    (hr : ch z = r) (hz : Bih ch z) (hQ : T r ∉ Q) :
    ∃ ζ, Bih ζ z ∧ ∀ᶠ w in 𝓝 z, ∀ s : ℝ, ch w = s → ζ w = σ (T s) := by
  obtain ⟨δ, hδ, χ, P, h1, h2, h3, -, -, h4, -, h5⟩ := hX.reg _ hQ
  have hl := lam_pos hX.X_mono a
  have hb : ball (T r : ℂ) δ ∈ 𝓝 (T r : ℂ) := ball_mem_nhds _ hδ
  have hm := mem_ball_self (x := (T r : ℂ)) hδ
  have bχ : Bih χ (T r) := ⟨h1.analyticAt hb, deriv_ne_zero_of_injOn isOpen_ball h1 h2 hm⟩
  obtain ⟨e1, e, he, h6⟩ := h5 _ hm
  have bP : Bih P (T r) := ⟨h4.analyticAt hb, by rw [h6.deriv]; exact_mod_cast he.ne'⟩
  obtain ⟨i, bi, i1, i2, -⟩ := bP.inv
  set k : ℂ → ℂ := fun z => X 0 + (ch z - 1) * lam X a with hk
  have hkr : ∀ w, ∀ s : ℝ, ch w = s → k w = X (T s) := fun w s e => by
    simp only [hk]; rw [e, h.T_eq]; push_cast; ring
  have bk : Bih k z := by
    have hd : HasDerivAt k (deriv ch z * lam X a) z :=
      ((hz.1.differentiableAt.hasDerivAt.sub_const 1).mul_const _).const_add _
    refine ⟨?_, ?_⟩
    · have := hz.1; fun_prop
    · rw [hd.deriv]; exact mul_ne_zero hz.2 (by exact_mod_cast hl.ne')
  have hkz : k z = P (T r) := by rw [hkr z r hr, e1]
  have b1 : Bih (i ∘ k) z := Bih.comp (by rw [hkz]; exact bi) bk
  have hik : (i ∘ k) z = T r := by rw [Function.comp, hkz, i1]
  refine ⟨χ ∘ (i ∘ k), Bih.comp (by rw [hik]; exact bχ) b1, ?_⟩
  have hc : Tendsto (fun w => ((T (ch w).re : ℝ) : ℂ)) (𝓝 z) (𝓝 (T r)) := by
    have : Continuous fun w => ((T (ch w).re : ℝ) : ℂ) :=
      continuous_ofReal.comp (h.T_cont.comp (continuous_re.comp ch_cont))
    have h7 := this.tendsto z
    rwa [hr, ofReal_re] at h7
  filter_upwards [hc.eventually hb, hc.eventually i2] with w hw hw' s hs
  rw [hs, ofReal_re] at hw hw'
  rw [Function.comp, Function.comp, hkr w s hs, ← (h5 _ hw).1, hw', h3 _ hw]

lemma ch_bih {z : ℂ} (h : (ch z).im = 0) (h1 : 0 < z.re) (h2 : z.im = 0 ∨ z.im = 1) :
    Bih ch z := by
  refine ⟨ch_diff.analyticAt z, ?_⟩
  have hd : HasDerivAt ch (sinh (π * z) * (π * 1)) z := ((hasDerivAt_id z).const_mul _).ccosh
  rw [hd.deriv]
  refine mul_ne_zero (fun h0 => ?_) (by simp [Real.pi_ne_zero])
  have h3 : ch z ^ 2 = 1 := by rw [ch, cosh_sq, h0]; ring
  have h4 : ch z = ((ch z).re : ℂ) := Complex.ext rfl (by simp [h])
  rw [h4] at h3
  have h5 : (ch z).re ^ 2 = 1 := by exact_mod_cast h3
  have h6 : 1 < Real.cosh (π * z.re) := Real.one_lt_cosh.2 (by positivity)
  rcases h2 with h2 | h2
  · rw [ch_lower h2] at h5; nlinarith
  · rw [ch_upper h2] at h5; nlinarith

/-- The boundary values of `g` on the lower side extend analytically at `x`. -/
def RegLo (g : ℂ → ℂ) (x : ℝ) : Prop := ∃ ζ, Bih ζ x ∧ ∀ᶠ x' : ℝ in 𝓝 x, ζ x' = g x'

lemma Norm.reg_lower (h : Norm D σ X a g T) (hX : HMap D σ Q z₀ Φ F X) {x : ℝ} (hx : 0 < x)
    (hQ : T (Real.cosh (π * x)) ∉ Q) : RegLo g x := by
  have hr : ∀ x : ℝ, ch x = (Real.cosh (π * x) : ℝ) := fun x => by simp [ch]
  obtain ⟨ζ, h1, h2⟩ := h.exists_reg hX (hr x) (ch_bih (by rw [hr, ofReal_im])
    (by simpa) (Or.inl (by simp))) hQ
  refine ⟨ζ, h1, ?_⟩
  filter_upwards [(continuous_ofReal.tendsto x).eventually h2, lt_mem_nhds hx] with x' h3 h4
  rw [h3 _ (hr x'), h.lower x' h4]

lemma Norm.reg_upper (h : Norm D σ X a g T) (hX : HMap D σ Q z₀ Φ F X) (ha : 0 ≤ a) {y : ℝ}
    (hy : a < y) (hQ : T (-Real.cosh (π * y)) ∉ Q) :
    ∃ ζ, Bih ζ (y + I) ∧ ∀ᶠ y' : ℝ in 𝓝 y, ζ (y' + I) = g (y' + I) := by
  have hr : ∀ y : ℝ, ch (y + I) = (-Real.cosh (π * y) : ℝ) := fun x => by
    have : (π : ℂ) * (x + I) = π * x + π * I := by ring
    rw [ch, this, cosh_add, cosh_mul_I, sinh_mul_I]; simp
  obtain ⟨ζ, h1, h2⟩ := h.exists_reg hX (hr y) (ch_bih (by rw [hr, ofReal_im])
    (by simpa using ha.trans_lt hy) (Or.inr (by simp))) hQ
  refine ⟨ζ, h1, ?_⟩
  have hc : Continuous fun y : ℝ => (y + I : ℂ) := by fun_prop
  filter_upwards [(hc.tendsto y).eventually h2, lt_mem_nhds hy] with x' h3 h4
  rw [h3 _ (hr x'), h.upper ha x' h4]

/-- The sewing function is real analytic with positive derivative at regular points. -/
lemma Weld.analytic {c : ℝ} {β : ℝ → ℝ} (h : Weld c a g β) (hm : StrictMonoOn β (Ioi 0)) {x : ℝ}
    (hx : 0 < x) (h1 : RegLo g x)
    (h2 : ∃ ζ, Bih ζ (β x + I) ∧ ∀ᶠ y' : ℝ in 𝓝 (β x), ζ (y' + I) = g (y' + I)) :
    AnalyticAt ℝ β x ∧ 0 < deriv β x := by
  obtain ⟨ζ, b1, e1⟩ := h1
  obtain ⟨ξ, b2, e2⟩ := h2
  obtain ⟨i, b3, i1, i2, -⟩ := b2.inv
  have hc := h.continuousAt hx
  have hsh : Bih (fun z => ζ z + 2 * π * I) x := ⟨b1.1.add analyticAt_const, by
    rw [(b1.1.differentiableAt.hasDerivAt.add_const _).deriv]; exact b1.2⟩
  have hv : ζ x + 2 * π * I = ξ (β x + I) := by
    rw [e1.self_of_nhds, e2.self_of_nhds, h.glue x hx]
  have b4 : Bih (i ∘ fun z => ζ z + 2 * π * I) x := Bih.comp (by rw [hv]; exact b3) hsh
  set B : ℂ → ℂ := fun z => (i ∘ fun z => ζ z + 2 * π * I) z - I
  have hB : AnalyticAt ℂ B x := b4.1.sub analyticAt_const
  have hB' : deriv B x ≠ 0 := by
    rw [(b4.1.differentiableAt.hasDerivAt.sub_const _).deriv]; exact b4.2
  have hc' : Tendsto (fun x : ℝ => (β x + I : ℂ)) (𝓝 x) (𝓝 (β x + I)) :=
    ((continuous_ofReal.tendsto _).comp hc).add_const _
  have e3 : ∀ᶠ x' : ℝ in 𝓝 x, B x' = β x' := by
    filter_upwards [e1, hc.eventually e2, hc'.eventually i2, lt_mem_nhds hx] with x' h3 h4 h5 h6
    simp only [B, Function.comp]
    rw [h3, ← h.glue x' h6, ← h4, h5, add_sub_cancel_right]
  have e4 : (fun x : ℝ => (B x).re) =ᶠ[𝓝 x] β := e3.mono fun x' hx' => by simp [hx']
  have h3 : AnalyticAt ℝ β x := hB.re_ofReal.congr e4
  refine ⟨h3, lt_of_le_of_ne ?_ fun h0 => hB' ?_⟩
  · have hd := h3.differentiableAt.hasDerivAt
    refine ge_of_tendsto hd.tendsto_slope ?_
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hx), self_mem_nhdsWithin] with x' h4 h5
    rw [slope_def_field]
    rcases lt_or_gt_of_ne h5 with h6 | h6
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hm h4 hx h6).le) (sub_nonpos.2 h6.le)
    · exact div_nonneg (sub_nonneg.2 (hm hx h4 h6).le) (sub_nonneg.2 h6.le)
  · have d1 : HasDerivAt (fun x : ℝ => (β x : ℂ)) ((deriv β x : ℝ) : ℂ) x :=
      h3.differentiableAt.hasDerivAt.ofReal_comp
    have d2 : HasDerivAt (fun x : ℝ => B x) (deriv B x) x :=
      hB.differentiableAt.hasDerivAt.comp_ofReal
    rw [(d2.congr_of_eventuallyEq (e3.mono fun _ h => h.symm)).unique d1, ← h0]; simp

lemma Vx_finite {p : ℤ → ℝ} (hp : Exh p) {m M : ℝ} (hm : 0 < m) : (Vx p ∩ Icc m M).Finite := by
  obtain ⟨A, hA⟩ := (hp.bot.eventually (gt_mem_nhds hm)).exists_forall_of_atBot
  obtain ⟨B, hB⟩ := (hp.top.eventually_gt_atTop M).exists_forall_of_atTop
  refine ((Set.finite_Icc (-(A.natAbs : ℤ) - 1) B.natAbs).biUnion fun k _ => toFinite
    ({p (2 * k), p (2 * k + 1), p (2 * k) + (p (2 * k + 1) - p (2 * k)) * (1 / 3),
      p (2 * k) + (p (2 * k + 1) - p (2 * k)) * (2 / 3)} : Set ℝ)).subset ?_
  rintro x ⟨hx, hx1, hx2⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  have h1 : p (2 * k) ≤ x ∧ x ≤ p (2 * k + 1) := by
    have := hp.mono (by omega : 2 * k < 2 * k + 1)
    simp only [mem_insert_iff, mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  refine mem_biUnion (x := k) ⟨?_, ?_⟩ hk
  · by_contra hc
    have := hA (2 * k + 1) (by omega)
    linarith
  · by_contra hc
    have := hB (2 * k) (by omega)
    linarith

end ConstantinescuSewing
