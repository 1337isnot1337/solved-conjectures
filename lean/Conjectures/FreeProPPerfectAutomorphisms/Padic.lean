import Conjectures.FreeProPPerfectAutomorphisms.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# The p-adic integers and p-adic powers

`Multiplicative ℤ_[p]` is a free pro-`p` group on one generator.  This gives powers `u ^ z` with
`z : ℤ_[p]` in every pro-`p` group, written `ppow hU u z`.
-/

namespace FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]

theorem isOpen_ker_toZModPow (n : ℕ) :
    IsOpen {x : ℤ_[p] | PadicInt.toZModPow n x = 0} := by
  have : {x : ℤ_[p] | PadicInt.toZModPow n x = 0} = Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
    ext x
    rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall 0
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero))

theorem isOpen_ker_toZMod : IsOpen {x : ℤ_[p] | PadicInt.toZMod x = 0} := by
  have : {x : ℤ_[p] | PadicInt.toZMod x = 0} = Metric.ball 0 1 := by
    ext x
    rw [Set.mem_ofPred_eq, mem_ball_zero_iff, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  rw [this]
  exact Metric.isOpen_ball

theorem continuous_toZMod : Continuous (PadicInt.toZMod : ℤ_[p] →+* ZMod p) :=
  continuous_of_ker_open (G := Multiplicative ℤ_[p]) (H := Multiplicative (ZMod p))
    (χ := AddMonoidHom.toMultiplicative (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toAddMonoidHom)
    isOpen_ker_toZMod

instance : Profin (Multiplicative ℤ_[p]) :=
  { toCompactSpace := inferInstanceAs (CompactSpace ℤ_[p])
    toT2Space := inferInstanceAs (T2Space ℤ_[p])
    toTotallyDisconnectedSpace := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p]) }

theorem proP_padic : ProP p (Multiplicative ℤ_[p]) := by
  refine ProP.of_basis fun W hW h1 => ?_
  obtain ⟨ε, hε, hW⟩ := Metric.isOpen_iff.1
    (show IsOpen {x : ℤ_[p] | Multiplicative.ofAdd x ∈ W} from hW) (0 : ℤ_[p]) h1
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨(AddMonoidHom.toMultiplicative
    (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)).toAddMonoidHom).ker, fun x hx => ?_,
    fun x => ⟨n, ?_⟩⟩
  · refine hW (show x.toAdd ∈ Metric.ball 0 ε from ?_)
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ?_ hn
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
    exact hx
  · rw [MonoidHom.mem_ker, map_pow]
    change ((p ^ n) • (PadicInt.toZModPow n x.toAdd) : ZMod (p ^ n)) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem isFreeProP_padic :
    IsFreeProP p (fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p])) := by
  refine IsFreeProP.of_finite proP_padic (fun T hT h1 => ?_) fun P _ _ _ _ hP f => ?_
  · rw [eq_top_iff]
    intro z _
    have h2 : Set.range (Int.cast : ℤ → ℤ_[p]) ⊆ (T : Set (Multiplicative ℤ_[p])) := by
      rintro _ ⟨n, rfl⟩
      have := T.zpow_mem (h1 ()) n
      rwa [← ofAdd_zsmul, zsmul_eq_mul, mul_one] at this
    exact (closure_minimal h2 hT) (PadicInt.denseRange_intCast z)
  · obtain ⟨n, hn⟩ := hP (f ())
    let g : { f : ℤ →+ Additive P // f (p ^ n : ℕ) = 0 } :=
      ⟨zmultiplesHom (Additive P) (Additive.ofMul (f ())), by
        rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hn, ofMul_one]⟩
    let χ : Multiplicative ℤ_[p] →* P := AddMonoidHom.toMultiplicativeLeft
      ((ZMod.lift (p ^ n) g).comp (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)).toAddMonoidHom)
    refine ⟨⟨χ, continuous_of_ker_open ?_⟩, fun i => ?_⟩
    · refine Subgroup.isOpen_mono (H₁ := (AddMonoidHom.toMultiplicative
        (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)).toAddMonoidHom).ker) (fun x hx => ?_)
        (isOpen_ker_toZModPow n)
      have hx' : PadicInt.toZModPow n x.toAdd = 0 := hx
      change ZMod.lift (p ^ n) g (PadicInt.toZModPow n x.toAdd) = 0
      rw [hx', map_zero]
    · change (ZMod.lift (p ^ n) g (PadicInt.toZModPow n (1 : ℤ_[p]))) = f ()
      rw [map_one, ← Int.cast_one, ZMod.lift_coe]
      exact one_zsmul _

variable {U W : Type} [Group U] [TopologicalSpace U] [Group W] [TopologicalSpace W]

/-- The homomorphism `ℤ_p → U`, `z ↦ u ^ z`. -/
noncomputable def ppowHom (hU : ProP p U) (u : U) : Multiplicative ℤ_[p] →ₜ* U :=
  (isFreeProP_padic.lift U hU fun _ => u).choose

/-- The `p`-adic power `u ^ z` in a pro-`p` group. -/
noncomputable def ppow (hU : ProP p U) (u : U) (z : ℤ_[p]) : U :=
  ppowHom hU u (Multiplicative.ofAdd z)

theorem ppow_one (hU : ProP p U) (u : U) : ppow hU u 1 = u :=
  (isFreeProP_padic.lift U hU fun _ => u).choose_spec.1 ()

theorem ppow_add (hU : ProP p U) (u : U) (a b : ℤ_[p]) :
    ppow hU u (a + b) = ppow hU u a * ppow hU u b := by
  rw [ppow, ofAdd_add, map_mul]; rfl

theorem ppow_zero (hU : ProP p U) (u : U) : ppow hU u 0 = 1 := map_one (ppowHom hU u)

theorem ppow_hom_eq (hU : ProP p U) (u : U) (φ : Multiplicative ℤ_[p] →ₜ* U)
    (h : φ (Multiplicative.ofAdd 1) = u) (z : ℤ_[p]) : φ (Multiplicative.ofAdd z) = ppow hU u z := by
  have := hU.toProfin
  have : φ = ppowHom hU u := isFreeProP_padic.generates.hom_ext fun _ => by
    rw [h]; exact (ppow_one hU u).symm
  rw [this]; rfl

theorem map_ppow (hU : ProP p U) (hW : ProP p W) (φ : U →ₜ* W) (u : U) (z : ℤ_[p]) :
    φ (ppow hU u z) = ppow hW (φ u) z :=
  ppow_hom_eq hW (φ u) (φ.comp (ppowHom hU u)) (congrArg φ (ppow_one hU u)) z

theorem ppow_natCast (hU : ProP p U) (u : U) (n : ℕ) : ppow hU u n = u ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, ppow_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, ppow_add, ih, ppow_one, pow_succ]

theorem ppow_mul (hU : ProP p U) (u : U) (a b : ℤ_[p]) :
    ppow hU u (a * b) = ppow hU (ppow hU u a) b := by
  let m : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] :=
    { AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft a) with
      continuous_toFun := (continuous_const_mul a : Continuous fun b : ℤ_[p] => a * b) }
  refine ppow_hom_eq hU _ ((ppowHom hU u).comp m) ?_ b
  change ppow hU u (a * 1) = _
  rw [mul_one]

/-- A subgroup with the closed-subgroup property contains the `p`-adic powers of its elements. -/
theorem ppow_mem (hU : ProP p U) {T : Subgroup U} (hT : IsClosed (T : Set U)) {u : U} (hu : u ∈ T)
    (z : ℤ_[p]) : ppow hU u z ∈ T := by
  have := isFreeProP_padic.generates (T.comap (ppowHom hU u).toMonoidHom)
    (hT.preimage (ppowHom hU u).continuous_toFun) fun _ => by
      change ppow hU u 1 ∈ T
      rwa [ppow_one]
  have h : Multiplicative.ofAdd z ∈ T.comap (ppowHom hU u).toMonoidHom := this ▸ Subgroup.mem_top _
  exact h

/-! ### Coefficient rings -/

/-- The coefficient rings `ℤ_[p]` and `ℤ/p`: topological rings with pro-`p` additive group and a
continuous homomorphism from `ℤ_[p]`. -/
class Coef (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [TopologicalSpace k] where
  /-- the homomorphism from the `p`-adic integers -/
  red : ℤ_[p] →+* k
  continuous_red : Continuous red
  proP : ProP p (Multiplicative k)

noncomputable instance : Coef p ℤ_[p] := ⟨RingHom.id _, continuous_id, proP_padic⟩

noncomputable instance : Coef p (ZMod p) := ⟨PadicInt.toZMod, continuous_toZMod, proP_zmod⟩

theorem ppow_coef {k : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] [Coef p k]
    (c : k) (z : ℤ_[p]) : ppow (Coef.proP (p := p) (k := k)) (Multiplicative.ofAdd c) z =
      Multiplicative.ofAdd (Coef.red z * c) := by
  let m : Multiplicative ℤ_[p] →ₜ* Multiplicative k :=
    { AddMonoidHom.toMultiplicative
        ((AddMonoidHom.mulRight c).comp (Coef.red : ℤ_[p] →+* k).toAddMonoidHom) with
      continuous_toFun := (Coef.continuous_red.mul continuous_const :
        Continuous fun b : ℤ_[p] => (Coef.red b : k) * c) }
  refine (ppow_hom_eq _ _ m ?_ z).symm
  change (Coef.red (1 : ℤ_[p]) : k) * c = c
  rw [map_one, one_mul]

end FreeProPPerfectAutomorphisms
