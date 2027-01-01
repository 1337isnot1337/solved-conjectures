import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The field `K = 𝔽_p((t))` and the powers of `u = 1 + t`

The topology of `K` is the valued topology of Mathlib.  The ring `𝔽_p[[t]]` is the set of all `x`
with `Valued.v x ≤ 1`.
-/

namespace StickySubgroups

open Filter Topology WithZero

variable (p : ℕ) [Fact p.Prime]

/-- The field `K = 𝔽_p((t))`. -/
abbrev KK : Type := LaurentSeries (ZMod p)

variable {p}

/-- The valuation of `K`. -/
noncomputable abbrev vv (x : KK p) : ℤᵐ⁰ := Valued.v x

/-- The monomial `t ^ k`. -/
noncomputable def tt (k : ℤ) : KK p := HahnSeries.single k 1

theorem vv_tt (k : ℤ) : vv (tt k : KK p) = exp (-k) := LaurentSeries.valuation_single_zpow _ _

theorem tt_zero : (tt 0 : KK p) = 1 := rfl

theorem tt_add (k l : ℤ) : (tt (k + l) : KK p) = tt k * tt l := by
  rw [tt, tt, tt, HahnSeries.single_mul_single, mul_one]

theorem tt_ne_zero (k : ℤ) : (tt k : KK p) ≠ 0 := fun h => by
  have := vv_tt (p := p) k
  rw [h, vv, map_zero] at this
  exact exp_ne_zero this.symm

theorem tt_mul_neg (k : ℤ) : (tt k : KK p) * tt (-k) = 1 := by
  rw [← tt_add, add_neg_cancel, tt_zero]

theorem vv_tt_mul (k : ℤ) (x : KK p) {m : ℤ} :
    vv (tt k * x) ≤ exp (-m) ↔ vv x ≤ exp (-(m - k)) := by
  have h : vv (tt k * x) = exp (-k) * vv x := by
    rw [← vv_tt (p := p)]; exact map_mul _ _ _
  have e : exp (-m) = exp (-k) * exp (-(m - k)) := by rw [← exp_add]; congr 1; ring
  rw [h, e]
  exact mul_le_mul_iff_right₀ (zero_lt_iff.2 exp_ne_zero)

theorem eq_zero_of_vv {x : KK p} (h : ∀ n : ℕ, vv x ≤ exp (-(n : ℤ))) : x = 0 := by
  refine HahnSeries.ext (funext fun n => ?_)
  refine (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero _).1 (h (n + 1).toNat) n (by omega)

/-- The balls `t ^ n 𝔽_p[[t]]` are a basis of neighbourhoods. -/
theorem nhds_KK (x : KK p) : (𝓝 x).HasBasis (fun _ : ℕ => True)
    fun n => {y | vv (y - x) ≤ exp (-(n : ℤ))} := by
  refine ⟨fun s => ?_⟩
  rw [Valued.mem_nhds]
  constructor
  · rintro ⟨γ, hγ⟩
    have hg : ∃ d : ℤ, ∀ y : KK p, vv y < exp d → Valued.v.restrict y < γ.1 := by
      have h0 := (map_ne_zero MonoidWithZeroHom.ValueGroup₀.embedding).2 γ.ne_zero
      refine ⟨log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1), fun y hy => ?_⟩
      rw [exp_log h0] at hy
      exact (Valuation.restrict_lt_iff_lt_embedding _).2 hy
    obtain ⟨d, hd⟩ := hg
    refine ⟨(-d + 1).toNat, trivial, fun y hy => hγ (hd _ (lt_of_le_of_lt hy ?_))⟩
    rw [exp_lt_exp]; omega
  · rintro ⟨n, -, hn⟩
    have ho : {y : KK p | vv y ≤ exp (-(n : ℤ))} ∈ 𝓝 (0 : KK p) := by
      have hc : Continuous fun y : KK p => tt (-(n : ℤ)) * y := continuous_const.mul continuous_id
      have h1 : IsOpen {y : KK p | vv y ≤ 1} := Valued.isOpen_integer (R := KK p)
      have h2 := (h1.preimage hc).mem_nhds (x := 0) (by simp)
      refine mem_of_superset h2 fun y hy => ?_
      have h3 : vv (tt (-(n : ℤ)) * y) ≤ exp (-(0 : ℤ)) := hy
      rw [vv_tt_mul] at h3
      simpa using h3
    have hc : Continuous fun y : KK p => y - x := continuous_id.sub continuous_const
    have h2 := hc.continuousAt.preimage_mem_nhds (x := x) (by simpa using ho)
    exact Valued.mem_nhds.1 (mem_of_superset h2 hn)

theorem isOpen_ball (k : ℤ) : IsOpen {y : KK p | vv y ≤ exp (-k)} := by
  have hc : Continuous fun y : KK p => tt (-k) * y := continuous_const.mul continuous_id
  have h1 : IsOpen {y : KK p | vv y ≤ 1} := Valued.isOpen_integer (R := KK p)
  have h2 := h1.preimage hc
  convert h2 using 1
  ext y
  have := vv_tt_mul (p := p) (-k) y (m := 0)
  simpa using this.symm

/-! ### The compact ring `𝔽_p[[t]]` -/

/-- The Laurent series with the coefficients `f`. -/
noncomputable def ofCoeff (f : ℕ → ZMod p) : KK p :=
  HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.mk f)

theorem vv_ofCoeff (f : ℕ → ZMod p) : vv (ofCoeff f) ≤ 1 :=
  (LaurentSeries.val_le_one_iff_eq_coe _ _).2 ⟨_, rfl⟩

theorem continuous_ofCoeff : Continuous (ofCoeff : (ℕ → ZMod p) → KK p) := by
  refine continuous_iff_continuousAt.2 fun f => ?_
  refine (nhds_KK _).tendsto_right_iff.2 fun n _ => ?_
  have h : ∀ᶠ g in 𝓝 f, ∀ i ∈ Finset.range n, g i = f i :=
    (eventually_all_finset _).2 fun i _ =>
      (continuous_apply i).continuousAt.preimage_mem_nhds ((isOpen_discrete {f i}).mem_nhds rfl)
  refine h.mono fun g hg => ?_
  change vv (ofCoeff g - ofCoeff f) ≤ _
  rw [ofCoeff, ofCoeff, ← map_sub]
  refine (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero _ _).2 fun i hi => ?_
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hg i (Finset.mem_range.2 hi), sub_self]

theorem isCompact_integers : IsCompact {x : KK p | vv x ≤ 1} := by
  have e : {x : KK p | vv x ≤ 1} = Set.range (ofCoeff : (ℕ → ZMod p) → KK p) := by
    ext x
    constructor
    · intro h
      obtain ⟨F, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe _ _).1 h
      exact ⟨fun n => PowerSeries.coeff n F, by rw [ofCoeff]; congr 1; ext; simp⟩
    · rintro ⟨f, rfl⟩
      exact vv_ofCoeff f
  rw [e]
  exact isCompact_range continuous_ofCoeff

/-! ### The powers of `u = 1 + t` -/

/-- The power series `(1 + t) ^ a` for a `p`-adic integer `a`. -/
noncomputable def uPS (a : ℤ_[p]) : PowerSeries (ZMod p) :=
  PowerSeries.map PadicInt.toZMod (PowerSeries.binomialSeries ℤ_[p] a)

theorem uPS_add (a b : ℤ_[p]) : uPS (a + b) = uPS a * uPS b := by
  rw [uPS, PowerSeries.binomialSeries_add, map_mul]; rfl

theorem uPS_natCast (n : ℕ) : uPS (n : ℤ_[p]) = (1 + PowerSeries.X) ^ n := by
  rw [uPS, PowerSeries.binomialSeries_nat, map_pow, map_add, map_one, PowerSeries.map_X]

theorem coeff_uPS (a : ℤ_[p]) (n : ℕ) :
    PowerSeries.coeff n (uPS a) = PadicInt.toZMod (Ring.choose a n) := by
  rw [uPS, PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]

/-- The element `u ^ a` of `K`. -/
noncomputable def uu (a : ℤ_[p]) : KK p := HahnSeries.ofPowerSeries ℤ (ZMod p) (uPS a)

theorem uu_add (a b : ℤ_[p]) : uu (a + b) = uu a * uu b := by rw [uu, uPS_add, map_mul]; rfl

/-- `u = 1 + t`. -/
theorem uu_one : uu (1 : ℤ_[p]) = 1 + tt 1 := by
  have h := uPS_natCast (p := p) 1
  rw [Nat.cast_one, pow_one] at h
  rw [uu, h, map_add, map_one, HahnSeries.ofPowerSeries_X]; rfl

theorem uu_natCast (n : ℕ) : uu (n : ℤ_[p]) = (1 + tt 1) ^ n := by
  rw [← uu_one, uu, uu, ← map_pow, uPS_natCast]
  have h := uPS_natCast (p := p) 1
  rw [Nat.cast_one, pow_one] at h
  rw [h]

theorem uu_zero : uu (0 : ℤ_[p]) = 1 := by
  have := uu_natCast (p := p) 0
  simpa using this

theorem uu_mul_neg (a : ℤ_[p]) : uu a * uu (-a) = 1 := by rw [← uu_add, add_neg_cancel, uu_zero]

theorem uu_ne_zero (a : ℤ_[p]) : uu a ≠ 0 := left_ne_zero_of_mul_eq_one (uu_mul_neg a)

theorem vv_uu (a : ℤ_[p]) : vv (uu a) = 1 := by
  have h : ∀ b : ℤ_[p], vv (uu b) ≤ 1 := fun b =>
    (LaurentSeries.val_le_one_iff_eq_coe _ _).2 ⟨_, rfl⟩
  refine le_antisymm (h a) ?_
  have h1 : vv (uu a) * vv (uu (-a)) = 1 := by rw [vv, vv, ← map_mul, uu_mul_neg, map_one]
  calc (1 : ℤᵐ⁰) = vv (uu a) * vv (uu (-a)) := h1.symm
    _ ≤ vv (uu a) * 1 := by gcongr; exact h _
    _ = _ := mul_one _

theorem vv_uu_mul (a : ℤ_[p]) (x : KK p) : vv (uu a * x) = vv x := by
  have h : vv (uu a * x) = vv (uu a) * vv x := map_mul _ _ _
  rw [h, vv_uu, one_mul]

theorem continuous_toZMod : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  refine ((IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_).continuous
  refine mem_of_superset (Metric.ball_mem_nhds a one_pos) fun b hb => ?_
  have h : b - a ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits,
      ← dist_eq_norm]
    exact hb
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans h)

/-- The map `a ↦ u ^ a` is continuous. -/
theorem continuous_uu : Continuous (uu : ℤ_[p] → KK p) := by
  have h : Continuous fun a : ℤ_[p] => fun n : ℕ => PadicInt.toZMod (Ring.choose a n) :=
    continuous_pi fun n => continuous_toZMod.comp (PadicInt.continuous_choose n)
  convert continuous_ofCoeff.comp h using 1
  funext a
  rw [Function.comp_apply, ofCoeff, uu]
  congr 1
  ext n
  rw [coeff_uPS, PowerSeries.coeff_mk]

/-- The map `a ↦ u ^ a` is injective. -/
theorem eq_zero_of_uu {a : ℤ_[p]} (h : uu a = 1) : a = 0 := by
  by_contra ha
  have h1 : uPS a = 1 := HahnSeries.ofPowerSeries_injective (h.trans (map_one _).symm)
  set c : ℤ_[p] := (PadicInt.unitCoeff ha : ℤ_[p])
  set n := a.valuation
  have h2 : a = ((p ^ n : ℕ) : ℤ_[p]) * c := by
    conv_lhs => rw [PadicInt.unitCoeff_spec ha]
    rw [mul_comm]; push_cast; rfl
  have hpow : ∀ (m : ℕ) (b : ℤ_[p]), uPS ((m : ℤ_[p]) * b) = uPS b ^ m := by
    intro m b
    induction m with
    | zero => simpa using uPS_natCast (p := p) 0
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, uPS_add, ih, pow_succ]
  rw [h2, hpow] at h1
  have h3 : uPS c = 1 := by
    have hchar : CharP (PowerSeries (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (PowerSeries (ZMod p))).injective p
    have : ExpChar (PowerSeries (ZMod p)) p := ExpChar.prime Fact.out
    have h4 := sub_pow_expChar_pow (p := p) (n := n) (uPS c) 1
    rw [h1, one_pow, sub_self] at h4
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 h4)
  have h4 := coeff_uPS c 1
  rw [h3, PowerSeries.coeff_one, ite_eq_right one_ne_zero, Ring.choose_one_right] at h4
  have h5 : c ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := h4.symm
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal] at h5
  exact h5 (PadicInt.unitCoeff ha).isUnit

theorem uu_injective : Function.Injective (uu : ℤ_[p] → KK p) := fun a b h => by
  have : uu (a - b) = 1 := by rw [sub_eq_add_neg, uu_add, h, uu_mul_neg]
  exact sub_eq_zero.1 (eq_zero_of_uu this)

/-! ### A countable dense subset -/

/-- The elements `t ^ (-m) q` with a polynomial `q`. -/
noncomputable def dd (q : ℤ × Polynomial (ZMod p)) : KK p :=
  tt q.1 * HahnSeries.ofPowerSeries ℤ (ZMod p) q.2

theorem exists_dd (x : KK p) (n : ℤ) : ∃ q : ℤ × Polynomial (ZMod p), vv (x - dd q) ≤ exp (-n) := by
  set F := LaurentSeries.powerSeriesPart x with hF
  have hx : tt x.order * HahnSeries.ofPowerSeries ℤ (ZMod p) F = x :=
    LaurentSeries.single_order_mul_powerSeriesPart x
  refine ⟨(x.order, PowerSeries.trunc (n - x.order).toNat F), ?_⟩
  have e : x - dd (x.order, PowerSeries.trunc (n - x.order).toNat F) =
      tt x.order * HahnSeries.ofPowerSeries ℤ (ZMod p)
        (F - (PowerSeries.trunc (n - x.order).toNat F : PowerSeries (ZMod p))) := by
    rw [dd, map_sub, mul_sub, hx]
  rw [e, vv_tt_mul]
  have h1 := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero (ZMod p)
    (d := (n - x.order).toNat)
    (F - (PowerSeries.trunc (n - x.order).toNat F : PowerSeries (ZMod p)))).2 fun i hi => by
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hi, sub_self]
  refine h1.trans ?_
  rw [exp_le_exp]; omega

instance : Countable (ℤ × Polynomial (ZMod p)) := by
  have : Countable (Polynomial (ZMod p)) :=
    (AddMonoidAlgebra.coeff_injective.comp (Polynomial.toFinsuppIso (ZMod p)).injective).countable
  infer_instance

end StickySubgroups
