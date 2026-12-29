import Conjectures.QueffelecContinuedFractionNormal.Defs
import Conjectures.QueffelecContinuedFractionNormal.Words
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The continued fraction map and its cylinders

Prefixes of partial quotients, the branch maps, the change of variables along a branch, and the
disjoint family of first-entry cylinders of a property of prefixes.
-/

namespace QueffelecContinuedFractionNormal

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The irrational points of the unit interval. -/
def Irr : Set ℝ := {x | 0 < x ∧ x < 1 ∧ Irrational x}

/-- The partial quotient at index `n` of a point of the unit interval. -/
noncomputable def cf (x : ℝ) (n : ℕ) : ℕ := ⌊(gauss^[n] x)⁻¹⌋₊

/-- The first `n` partial quotients. -/
noncomputable def pre (x : ℝ) (n : ℕ) : List ℕ := (List.range n).map (cf x)

@[simp] theorem length_pre (x : ℝ) (n : ℕ) : (pre x n).length = n := by simp [pre]

theorem cf_add (x : ℝ) (m n : ℕ) : cf x (m + n) = cf (gauss^[m] x) n := by
  rw [cf, cf, add_comm, Function.iterate_add_apply]

theorem pre_succ (x : ℝ) (n : ℕ) : pre x (n + 1) = cf x 0 :: pre (gauss x) n := by
  rw [pre, List.range_succ_eq_map, List.map_cons, List.map_map, pre]
  congr 1

theorem pre_add (x : ℝ) (m n : ℕ) : pre x (m + n) = pre x m ++ pre (gauss^[m] x) n := by
  rw [pre, List.range_add, List.map_append, List.map_map, pre, pre]
  congr 1
  exact List.map_congr_left fun i _ => cf_add x m i

theorem take_pre (x : ℝ) {m n : ℕ} (h : m ≤ n) : (pre x n).take m = pre x m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add, List.take_left' (length_pre x m)]

theorem irr_gauss {x : ℝ} (hx : x ∈ Irr) : gauss x ∈ Irr := by
  have h : Irrational (gauss x) := by
    have := hx.2.2.inv.sub_intCast ⌊x⁻¹⌋
    exact this
  exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun e => h.ne_zero e.symm, Int.fract_lt_one _, h⟩

theorem irr_iterate {x : ℝ} (hx : x ∈ Irr) (n : ℕ) : gauss^[n] x ∈ Irr := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact irr_gauss ih

theorem inv_eq {x : ℝ} (hx : x ∈ Irr) : x⁻¹ = cf x 0 + gauss x := by
  have h : (0 : ℝ) ≤ x⁻¹ := (inv_pos.2 hx.1).le
  rw [cf, Function.iterate_zero_apply, gauss, natCast_floor_eq_intCast_floor h]
  exact (Int.floor_add_fract _).symm

theorem cf_pos {x : ℝ} (hx : x ∈ Irr) (n : ℕ) : 0 < cf x n := by
  have h := irr_iterate hx n
  exact Nat.floor_pos.2 ((one_le_inv₀ h.1).2 h.2.1.le)

theorem pos_pre {x : ℝ} (hx : x ∈ Irr) (n : ℕ) : Pos (pre x n) := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
  exact cf_pos hx i

theorem ev_pre {x : ℝ} (hx : x ∈ Irr) (n : ℕ) : ev (pre x n) (gauss^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pre_succ, ev_cons, Function.iterate_succ_apply, ih (irr_gauss hx), ← inv_eq hx, inv_inv]

theorem ev_single_irr {a : ℕ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Irr) :
    ev [a] t ∈ Irr ∧ cf (ev [a] t) 0 = a ∧ gauss (ev [a] t) = t := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h0 : (0 : ℝ) < a + t := by linarith [ht.1]
  have hi : Irrational ((a : ℝ) + t) := by exact_mod_cast ht.2.2.natCast_add a
  have hf : ⌊(a : ℝ) + t⌋ = a := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [ht.1, ht.2.1]
  simp only [ev_cons, ev_nil]
  refine ⟨⟨inv_pos.2 h0, inv_lt_one_of_one_lt₀ (by linarith [ht.1]), hi.inv⟩, ?_, ?_⟩
  · rw [cf, Function.iterate_zero_apply, inv_inv, Nat.floor_eq_iff h0.le]
    constructor <;> linarith [ht.1, ht.2.1]
  · rw [gauss, inv_inv, Int.fract, hf]; push_cast; ring

theorem ev_irr {W : List ℕ} (hW : Pos W) {t : ℝ} (ht : t ∈ Irr) :
    ev W t ∈ Irr ∧ pre (ev W t) W.length = W ∧ gauss^[W.length] (ev W t) = t := by
  induction W with
  | nil => exact ⟨ht, rfl, rfl⟩
  | cons a W ih =>
    obtain ⟨h1, h2, h3⟩ := ih hW.tail
    obtain ⟨k1, k2, k3⟩ := ev_single_irr hW.head h1
    have e : ev (a :: W) t = ev [a] (ev W t) := rfl
    rw [← e] at k1 k2 k3
    refine ⟨k1, ?_, ?_⟩
    · rw [List.length_cons, pre_succ, k2, k3, h2]
    · rw [List.length_cons, Function.iterate_succ_apply, k3, h3]

/-- The irrational points whose expansion begins with `W`. -/
def cyl (W : List ℕ) : Set ℝ := {x | x ∈ Irr ∧ pre x W.length = W}

theorem mem_cyl_pre {x : ℝ} (hx : x ∈ Irr) (n : ℕ) : x ∈ cyl (pre x n) := by
  refine ⟨hx, by rw [length_pre]⟩

theorem cyl_eq {W : List ℕ} (hW : Pos W) : cyl W = ev W '' Irr := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨gauss^[W.length] x, irr_iterate hx _, by conv_lhs => rw [← h, length_pre, ev_pre hx]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(ev_irr hW ht).1, (ev_irr hW ht).2.1⟩

theorem measurable_gauss : Measurable gauss := measurable_fract.comp measurable_inv

theorem measurableSet_Irr : MeasurableSet Irr := by
  have : Irr = Ioo 0 1 ∩ {x | Irrational x} := by ext; simp [Irr, and_assoc]
  rw [this]
  exact measurableSet_Ioo.inter (countable_range _).measurableSet.compl

theorem measurable_cf (n : ℕ) : Measurable fun x => cf x n :=
  Nat.measurable_floor.comp (measurable_gauss.iterate n).inv

theorem measurable_pre (n : ℕ) : Measurable[_, ⊤] fun x => pre x n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let : MeasurableSpace (List ℕ) := ⊤
    refine measurable_to_countable' fun W => ?_
    cases W with
    | nil => convert MeasurableSet.empty; ext x; simp [pre_succ]
    | cons a W =>
      have : (fun x => pre x (n + 1)) ⁻¹' {a :: W} =
          (fun x => cf x 0) ⁻¹' {a} ∩ gauss ⁻¹' ((fun x => pre x n) ⁻¹' {W}) := by
        ext x; simp [pre_succ]
      rw [this]
      exact ((measurable_cf 0) (measurableSet_singleton a)).inter
        (measurable_gauss (ih trivial))

theorem measurableSet_pre (n : ℕ) (P : List ℕ → Prop) : MeasurableSet {x | P (pre x n)} :=
  measurable_pre n (t := {W | P W}) trivial

theorem measurableSet_cyl (W : List ℕ) : MeasurableSet (cyl W) :=
  measurableSet_Irr.inter (measurableSet_pre W.length fun V => V = W)

theorem ae_irr : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), x ∈ Irr := by
  have h : ∀ᵐ x : ℝ, Irrational x := (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h] with x h1 h2
  exact ⟨h1.1, h1.2, h2⟩

theorem volume_Irr : volume Irr = 1 := by
  have h1 : volume Irr ≤ 1 := by
    have h : Irr ⊆ Ioo 0 1 := fun x hx => ⟨hx.1, hx.2.1⟩
    refine (measure_mono h).trans ?_
    rw [Real.volume_Ioo]; simp
  have h2 : volume (Ioo (0 : ℝ) 1) ≤ volume Irr := by
    have h3 := measure_mono_ae (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := univ) (t := Irr) (by
      filter_upwards [ae_irr] with x hx _ using hx)
    rw [Measure.restrict_apply_univ] at h3
    exact h3.trans (Measure.restrict_apply_le _ _)
  exact le_antisymm h1 (by simpa using h2)

/-! ### Change of variables -/

theorem lintegral_ev {W : List ℕ} (hW : Pos W) {B : Set ℝ} (hB : MeasurableSet B) (hBI : B ⊆ Irr)
    (f : ℝ → ℝ≥0∞) : ∫⁻ x in ev W '' B, f x =
      ∫⁻ t in B, ENNReal.ofReal (1 / (den W + den' W * t) ^ 2) * f (ev W t) := by
  have hd : (0 : ℝ) < den W := by exact_mod_cast den_pos hW
  have hpos : ∀ t ∈ B, (0 : ℝ) < den W + den' W * t := fun t ht => by
    have := (hBI ht).1; positivity
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hB
    (f' := fun t => (-1) ^ W.length / (den W + den' W * t) ^ 2) ?_ ?_]
  · refine setLIntegral_congr_fun hB fun t ht => ?_
    have := hpos t ht
    simp only [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos this]
  · intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (num W + num' W * t) / (den W + den' W * t))
        ((-1) ^ W.length / (den W + den' W * t) ^ 2) t := by
      have a1 : HasDerivAt (fun t : ℝ => (num W : ℝ) + num' W * t) (num' W) t := by
        simpa using ((hasDerivAt_id t).const_mul (num' W : ℝ)).const_add (num W : ℝ)
      have a2 : HasDerivAt (fun t : ℝ => (den W : ℝ) + den' W * t) (den' W) t := by
        simpa using ((hasDerivAt_id t).const_mul (den' W : ℝ)).const_add (den W : ℝ)
      convert a1.div a2 (hpos t ht).ne' using 1
      have hdet : (den W : ℝ) * num' W - den' W * num W = (-1) ^ W.length := by
        exact_mod_cast det_eq W
      rw [← hdet]; ring
    exact h1.hasDerivWithinAt.congr (fun s hs => ev_eq hW (hBI hs).1.le) (ev_eq hW (hBI ht).1.le)
  · intro s hs t ht h
    have := congrArg (gauss^[W.length]) h
    rwa [(ev_irr hW (hBI hs)).2.2, (ev_irr hW (hBI ht)).2.2] at this

theorem measurableSet_ev {W : List ℕ} (hW : Pos W) {B : Set ℝ} (hB : MeasurableSet B)
    (hBI : B ⊆ Irr) : MeasurableSet (ev W '' B) := by
  have : ev W '' B = cyl W ∩ gauss^[W.length] ⁻¹' B := by
    rw [cyl_eq hW]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, hBI ht, rfl⟩, by rw [mem_preimage, (ev_irr hW (hBI ht)).2.2]; exact ht⟩
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      rw [mem_preimage, (ev_irr hW ht).2.2] at h
      exact ⟨t, h, rfl⟩
  rw [this]
  exact (measurableSet_cyl W).inter ((measurable_gauss.iterate _) hB)

theorem cyl_subset_uIcc {W : List ℕ} (hW : Pos W) : cyl W ⊆ uIcc (ev W 0) (ev W 1) := by
  rw [cyl_eq hW]
  rintro _ ⟨t, ht, rfl⟩
  have h1 := ev_sub hW le_rfl ht.1.le
  have h2 := ev_sub hW ht.1.le zero_le_one
  have hd : (0 : ℝ) < den W := by exact_mod_cast den_pos hW
  have := ht.1
  have p1 : 0 ≤ (t - 0) / ((den W + den' W * t) * (den W + den' W * 0) : ℝ) := by
    rw [sub_zero]; positivity
  have p2 : 0 ≤ (1 - t) / ((den W + den' W * 1) * (den W + den' W * t) : ℝ) :=
    div_nonneg (by linarith [ht.2.1]) (by positivity)
  rw [mul_div_assoc] at h1 h2
  rcases neg_one_pow_eq_or ℝ W.length with e | e <;> rw [e] at h1 h2
  · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
  · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)

theorem volume_cyl_le {W : List ℕ} (hW : Pos W) : volume (cyl W) ≤ ENNReal.ofReal (clen W) := by
  rw [← abs_ev_one_sub_zero hW, ← Real.volume_interval]
  exact measure_mono (cyl_subset_uIcc hW)

theorem abs_sub_le_clen {W : List ℕ} (hW : Pos W) {x y : ℝ} (hx : x ∈ cyl W) (hy : y ∈ cyl W) :
    |x - y| ≤ clen W := by
  rw [← abs_ev_one_sub_zero hW]
  exact abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc (cyl_subset_uIcc hW hy)
    (cyl_subset_uIcc hW hx))

/-- The half-density bound for a branch. -/
theorem half_le_volume_ev {W : List ℕ} (hW : Pos W) {B : Set ℝ} (hB : MeasurableSet B)
    (hBI : B ⊆ Irr) :
    ENNReal.ofReal (clen W / 2) * volume B ≤ volume (ev W '' B) := by
  have h := lintegral_ev hW hB hBI 1
  simp only [Pi.one_apply, mul_one, lintegral_one, Measure.restrict_apply_univ] at h
  rw [h, ← setLIntegral_const]
  refine setLIntegral_mono' hB fun t ht => ENNReal.ofReal_le_ofReal ?_
  have hd : (0 : ℝ) < den W := by exact_mod_cast den_pos hW
  have hd' : (den' W : ℝ) ≤ den W := by exact_mod_cast den'_le_den hW
  have h0 := (hBI ht).1
  have h1 := (hBI ht).2.1
  have hd0 : (0 : ℝ) ≤ den' W := by positivity
  rw [clen, div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : (den W + den' W * t : ℝ) ≤ den W + den' W := by nlinarith
  calc (den W + den' W * t : ℝ) ^ 2 ≤ ((den W + den' W : ℝ)) ^ 2 := by gcongr
    _ ≤ (den W : ℝ) * (den W + den' W) * 2 := by nlinarith

/-! ### First-entry words -/

/-- The words satisfying `P` with no proper prefix satisfying `P`. -/
def firsts (P : List ℕ → Prop) : Set (List ℕ) :=
  {W | Pos W ∧ P W ∧ ∀ n < W.length, ¬ P (W.take n)}

theorem firsts_disjoint (P : List ℕ → Prop) : (firsts P).PairwiseDisjoint cyl := by
  have key : ∀ {U V : List ℕ}, U ∈ firsts P → V ∈ firsts P → ∀ {x}, x ∈ cyl U → x ∈ cyl V →
      U.length ≤ V.length → U = V := by
    intro U V hU hV x hx hy hl
    rcases hl.lt_or_eq with h | h
    · exfalso
      refine hV.2.2 _ h ?_
      rw [← hy.2, take_pre x h.le, hx.2]
      exact hU.2.1
    · rw [← hx.2, ← hy.2, h]
  intro U hU V hV hne
  refine Set.disjoint_left.2 fun x hx hy => hne ?_
  rcases le_total U.length V.length with h | h
  · exact key hU hV hx hy h
  · exact (key hV hU hy hx h).symm

theorem iUnion_firsts (P : List ℕ → Prop) :
    ⋃ W ∈ firsts P, cyl W = {x | x ∈ Irr ∧ ∃ n, P (pre x n)} := by
  classical
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨W, hW, hx⟩
    exact ⟨hx.1, W.length, by rw [hx.2]; exact hW.2.1⟩
  · rintro ⟨hx, h⟩
    refine ⟨pre x (Nat.find h), ⟨pos_pre hx _, Nat.find_spec h, fun n hn => ?_⟩, mem_cyl_pre hx _⟩
    rw [length_pre] at hn
    rw [take_pre x hn.le]
    exact Nat.find_min h hn

/-! ### Small cylinders -/

theorem clen_le {W : List ℕ} (hW : Pos W) : clen W ≤ (1 / 2) ^ (W.length / 2) := by
  have hd : (2 : ℝ) ^ (W.length / 2) ≤ den W := by exact_mod_cast two_pow_le_den hW
  have h1 : (1 : ℝ) ≤ den W := by exact_mod_cast den_pos hW
  have h2 : (0 : ℝ) ≤ den' W := by positivity
  rw [clen, one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) (hd.trans ?_)
  nlinarith

theorem exists_cyl_subset {O : Set ℝ} (hO : IsOpen O) {x : ℝ} (hx : x ∈ Irr) (hxO : x ∈ O) :
    ∃ n, cyl (pre x n) ⊆ O := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO x hxO
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨2 * k, fun y hy => h ?_⟩
  have hp := pos_pre hx (2 * k)
  rw [Metric.mem_ball, Real.dist_eq]
  refine ((abs_sub_le_clen hp hy (mem_cyl_pre hx _)).trans (clen_le hp)).trans_lt ?_
  simpa using hk

end QueffelecContinuedFractionNormal
