import Conjectures.ConstantinescuSewing.Comb
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sewing functions and fine grids

We define sewing functions and find, for a sewing function `α` and a positive continuous function
`ε`, points `x j` that exhaust `(0, ∞)` such that `α` varies by less than `ε` on any five
consecutive intervals of the grid.
-/

open Set Filter Topology

namespace ConstantinescuSewing

/-- An increasing homeomorphism `β` of `(0, ∞)` onto `(β(0), ∞)` with `β(0) ≥ 0`. We write `start`
for `β(0)`. The values of `toFun` at other points than those of `(0, ∞)` have no meaning. -/
structure SewingFunction where
  /-- The function. -/
  toFun : ℝ → ℝ
  /-- The value `β(0)`. -/
  start : ℝ
  start_nonneg : 0 ≤ start
  strictMonoOn : StrictMonoOn toFun (Ioi 0)
  continuousOn : ContinuousOn toFun (Ioi 0)
  image_eq : toFun '' Ioi 0 = Ioi start

instance : CoeFun SewingFunction fun _ => ℝ → ℝ := ⟨SewingFunction.toFun⟩

lemma SewingFunction.lt (α : SewingFunction) {x : ℝ} (hx : 0 < x) : α.start < α x := by
  have : α x ∈ α.toFun '' Ioi 0 := mem_image_of_mem _ hx
  rwa [α.image_eq] at this

/-- A homeomorphism of the line that stretches as much as a given function demands. -/
lemma exists_stretch {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ u, 0 < φ u) :
    ∃ w : ℤ → ℝ, StrictMono w ∧ Tendsto w atBot atBot ∧ Tendsto w atTop atTop ∧
      ∀ j, ∀ u ∈ Icc (w j) (w (j + 5)),
        w (j + 5) - w j < 1 ∧ (w (j + 5) - w j) * φ u < 1 := by
  set M : ℝ → ℝ := fun r => 6 + 6 * sSup ((fun s => φ (s * (r + 1))) '' Icc (-1) 1) with hM
  have hc : Continuous M := by
    have : Continuous fun r => sSup ((fun s => φ (s * (r + 1))) '' Icc (-1) 1) :=
      isCompact_Icc.continuous_sSup (f := fun r s => φ (s * (r + 1))) (by fun_prop)
    fun_prop
  have bdd : ∀ r, BddAbove ((fun s => φ (s * (r + 1))) '' Icc (-1 : ℝ) 1) := fun r =>
    (isCompact_Icc.image (by fun_prop)).bddAbove
  have hφM : ∀ r, 0 ≤ r → ∀ u, |u| ≤ r + 1 → 6 * φ u ≤ M r := by
    intro r hr u hu
    have h1 : 0 < r + 1 := by linarith
    have : φ u ≤ sSup ((fun s => φ (s * (r + 1))) '' Icc (-1) 1) := by
      refine le_csSup (bdd r) ⟨u / (r + 1), ?_, by simp only; rw [div_mul_cancel₀ _ h1.ne']⟩
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos h1, div_le_one h1]; exact hu
    simp only [hM]; linarith
  have h6 : ∀ r, 0 ≤ r → 6 ≤ M r := fun r hr => by
    have h1 := hφM r hr 0 (by rw [abs_zero]; linarith)
    have : 0 ≤ sSup ((fun s => φ (s * (r + 1))) '' Icc (-1) 1) :=
      (h0 _).le.trans (le_csSup (bdd r) ⟨0, by simp, rfl⟩)
    simp only [hM]; linarith
  have hmono : ∀ r r', 0 ≤ r → r ≤ r' → M r ≤ M r' := by
    intro r r' hr hr'
    have : sSup ((fun s => φ (s * (r + 1))) '' Icc (-1) 1) ≤
        sSup ((fun s => φ (s * (r' + 1))) '' Icc (-1) 1) := by
      refine csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have h1 : 0 < r' + 1 := by linarith
      refine le_csSup (bdd r') ⟨s * (r + 1) / (r' + 1), ?_, by
        simp only; rw [div_mul_cancel₀ _ h1.ne']⟩
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos h1, div_le_one h1, abs_mul,
        abs_of_pos (by linarith : 0 < r + 1)]
      have := abs_le.2 hs
      nlinarith
    simp only [hM]; linarith
  set G : ℝ → ℝ := fun u => u * M |u| with hG
  have key : ∀ x y, x ≤ y → ∃ r, 0 ≤ r ∧ (y - x) * M r ≤ G y - G x ∧
      (0 ≤ x → r = x) ∧ (y ≤ 0 → r = -y) ∧ (x < 0 → 0 < y → r = 0) := by
    intro x y hxy
    rcases le_or_gt 0 x with hx | hx
    · refine ⟨x, hx, ?_, fun _ => rfl, fun h => by linarith, fun h => absurd hx (not_le.2 h)⟩
      simp only [hG, abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
      nlinarith [hmono x y hx hxy]
    rcases le_or_gt y 0 with hy | hy
    · refine ⟨-y, by linarith, ?_, fun h => absurd h (not_le.2 hx), fun _ => rfl,
        fun _ h => absurd hy (not_le.2 h)⟩
      simp only [hG, abs_of_neg hx, abs_of_nonpos hy]
      nlinarith [hmono (-y) (-x) (by linarith) (by linarith)]
    · refine ⟨0, le_rfl, ?_, fun h => absurd h (not_le.2 hx), fun h => absurd h (not_le.2 hy),
        fun _ _ => rfl⟩
      simp only [hG, abs_of_neg hx, abs_of_pos hy]
      nlinarith [hmono 0 y le_rfl hy.le, hmono 0 (-x) le_rfl (by linarith)]
  have Gm : StrictMono G := by
    intro x y hxy
    obtain ⟨r, hr, h1, -⟩ := key x y hxy.le
    nlinarith [h6 r hr]
  have Gc : Continuous G := by fun_prop
  have Gt : Tendsto G atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with u hu
    have := h6 |u| (abs_nonneg u)
    simp only [hG, id]; nlinarith
  have Gb : Tendsto G atBot atBot := by
    refine tendsto_atBot_mono' _ ?_ tendsto_id
    filter_upwards [eventually_le_atBot 0] with u hu
    have := h6 |u| (abs_nonneg u)
    simp only [hG, id]; nlinarith
  set e := Gm.orderIsoOfSurjective G (Gc.surjective Gt Gb)
  have he : ∀ y, G (e.symm y) = y := fun y => e.apply_symm_apply y
  have hw : StrictMono fun j : ℤ => e.symm (j : ℝ) := e.symm.strictMono.comp Int.cast_strictMono
  refine ⟨fun j => e.symm j, hw, e.symm.tendsto_atBot.comp
    (tendsto_intCast_atBot_iff.2 tendsto_id),
    e.symm.tendsto_atTop.comp tendsto_intCast_atTop_atTop, fun j u hu => ?_⟩
  simp only at hu ⊢
  have hle := (hw (by omega : j < j + 5)).le
  simp only at hle
  obtain ⟨r, hr, h1, c1, c2, c3⟩ := key _ _ hle
  rw [he, he] at h1
  push_cast at h1 hle hu c1 c2 c3 ⊢
  set x := e.symm (j : ℝ)
  set y := e.symm ((j : ℝ) + 5)
  have h2 := h6 r hr
  have h3 : y - x < 1 := by nlinarith
  have h4 : |u| ≤ r + 1 := by
    rw [abs_le]
    rcases le_or_gt 0 x with hx | hx
    · rw [c1 hx]; constructor <;> linarith [hu.1, hu.2]
    rcases le_or_gt y 0 with hy | hy
    · rw [c2 hy]; constructor <;> linarith [hu.1, hu.2]
    · rw [c3 hx hy]; constructor <;> linarith [hu.1, hu.2]
  have h5 := hφM r hr u h4
  refine ⟨h3, ?_⟩
  nlinarith [h0 u]

lemma SewingFunction.exists_grid (α : SewingFunction) {ε : ℝ → ℝ} (hc : ContinuousOn ε (Ioi 0))
    (hp : ∀ x, 0 < x → 0 < ε x) : ∃ x : ℤ → ℝ, Exh x ∧
      ∀ j, ∀ t ∈ Icc (x j) (x (j + 5)), α (x (j + 5)) - α (x j) < ε t := by
  have h1 : ∀ u : ℝ, ∃ x, 0 < x ∧ α x = α.start + Real.exp u := fun u => by
    have : α.start + Real.exp u ∈ α.toFun '' Ioi 0 := by
      rw [α.image_eq, mem_Ioi]; linarith [Real.exp_pos u]
    obtain ⟨x, hx, e⟩ := this
    exact ⟨x, hx, e⟩
  choose i ip ie using h1
  have im : StrictMono i := fun u v huv => by
    by_contra hn
    have := α.strictMonoOn.monotoneOn (ip v) (ip u) (not_lt.1 hn)
    rw [ie, ie] at this
    linarith [Real.exp_lt_exp.2 huv]
  have is : ∀ x, 0 < x → ∃ u, i u = x := fun x hx => by
    refine ⟨Real.log (α x - α.start), α.strictMonoOn.injOn (ip _) hx ?_⟩
    rw [ie, Real.exp_log (by linarith [α.lt hx])]; ring
  have ic : Continuous i := by
    refine (im.isEmbedding_of_ordConnected ?_).continuous
    have : range i = Ioi 0 := Subset.antisymm (range_subset_iff.2 ip) fun x hx => is x hx
    rw [this]; exact ordConnected_Ioi
  have εc : Continuous fun u => ε (i u) := hc.comp_continuous ic ip
  obtain ⟨w, w1, w2, w3, w4⟩ := exists_stretch (φ := fun u => Real.exp (u + 1) / ε (i u))
    ((by fun_prop : Continuous fun u => Real.exp (u + 1)).div₀ εc fun u => (hp _ (ip u)).ne')
    fun u => div_pos (Real.exp_pos _) (hp _ (ip u))
  refine ⟨fun j => i (w j), ⟨im.comp w1, ?_, ?_⟩, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun b hb => Eventually.of_forall fun j => hb.trans (ip _), fun b hb => ?_⟩
    obtain ⟨u, rfl⟩ := is b hb
    filter_upwards [w2.eventually_lt_atBot u] with j hj using im hj
  · rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨u, hu⟩ := is (max b 1) (lt_max_of_lt_right one_pos)
    filter_upwards [w3.eventually_ge_atTop u] with j hj
    exact (le_max_left _ _).trans (hu ▸ im.monotone hj)
  · intro j t ht
    obtain ⟨u, rfl⟩ := is t ((ip _).trans_le ht.1)
    have hu : u ∈ Icc (w j) (w (j + 5)) := ⟨im.le_iff_le.1 ht.1, im.le_iff_le.1 ht.2⟩
    obtain ⟨h2, h3⟩ := w4 j u hu
    have h4 := hp _ (ip u)
    rw [← mul_div_assoc, div_lt_one h4] at h3
    simp only [ie]
    refine lt_of_le_of_lt ?_ h3
    have h5 : Real.exp (w (j + 5)) * (w j - w (j + 5) + 1) ≤ Real.exp (w j) := by
      have := Real.add_one_le_exp (w j - w (j + 5))
      calc _ ≤ Real.exp (w (j + 5)) * Real.exp (w j - w (j + 5)) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have h6 : Real.exp (w (j + 5)) ≤ Real.exp (u + 1) := Real.exp_le_exp.2 (by linarith [hu.1])
    have h7 : 0 ≤ w (j + 5) - w j := sub_nonneg.2 (hu.1.trans hu.2)
    nlinarith

end ConstantinescuSewing
