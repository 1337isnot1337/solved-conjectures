import Conjectures.FreeProPPerfectAutomorphisms.Cover
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Determinants modulo p (Lemma 1)

Let `V` be a subgroup of index `p` in a free pro-`p` group `U` of rank `m + 1`, let `α` be an
automorphism of `U` that preserves `V`, and let `β` be its restriction.  Then there is a sign `s`
with `det β = det α * s ^ m` for the determinants modulo `p` (`detHom_restr`).  In the proof `s` is
the sign of multiplication by `a` on `ℤ/p`, if `α` acts on `U / V` as multiplication by `a`.
Lemma 1 of the written proof follows (`lemma1`, `lemma1_odd`).
-/

namespace FreeProPPerfectAutomorphisms

open Module

variable {p : ℕ} [hp : Fact p.Prime]
variable {U V : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]

namespace Ext

variable {k : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] {j : V →ₜ* U}
variable [IsTopologicalGroup U] [hN : j.toMonoidHom.range.Normal]

variable (k j) in
/-- The action of an element `t` of `U` on `Ext`, a deck transformation. -/
def shift (t : U) : Ext k j →ₗ[k] Ext k j where
  toFun φ := ⟨fun u => φ.1 (t * u) - φ.1 t,
    (φ.2.1.comp (continuous_const.mul continuous_id)).sub continuous_const, fun v u => by
      obtain ⟨w, hw⟩ := hN.conj_mem _ ⟨v, rfl⟩ t
      have hw' : j w = t * j v * t⁻¹ := hw
      have h1 : t * (j v * u) = j w * (t * u) := by rw [hw']; group
      have h2 : t * j v = j w * t := by rw [hw']; group
      change φ.1 (t * (j v * u)) - φ.1 t = (φ.1 (t * j v) - φ.1 t) + (φ.1 (t * u) - φ.1 t)
      rw [h1, h2, φ.2.2, φ.2.2]
      ring⟩
  map_add' φ ψ := ext fun u => by
    change (φ.1 _ + ψ.1 _) - (φ.1 _ + ψ.1 _) = (φ.1 _ - φ.1 _) + (ψ.1 _ - ψ.1 _)
    ring
  map_smul' c φ := ext fun u => by
    change c * φ.1 _ - c * φ.1 _ = c * (φ.1 _ - φ.1 _)
    ring

theorem shift_apply (t : U) (φ : Ext k j) (u : U) : (shift k j t φ).1 u = φ.1 (t * u) - φ.1 t := rfl

theorem shift_pow (t : U) (n : ℕ) : shift k j t ^ n = shift k j (t ^ n) := by
  induction n with
  | zero =>
    refine LinearMap.ext fun φ => ext fun u => ?_
    rw [pow_zero, pow_zero, shift_apply, one_mul, map_one, sub_zero]
    rfl
  | succ n ih =>
    refine LinearMap.ext fun φ => ext fun u => ?_
    rw [pow_succ, Module.End.mul_apply, ih, shift_apply, shift_apply, shift_apply, shift_apply,
      ← mul_assoc, ← pow_succ']
    ring

theorem shift_of_mem (v : V) : shift k j (j v) = 1 := by
  refine LinearMap.ext fun φ => ext fun u => ?_
  rw [shift_apply, φ.2.2, add_sub_cancel_left]
  rfl

theorem shift_comm {α : U ≃ₜ* U} {β : V ≃ₜ* V} (h : IsRestr j j α β)
    (ha : ∀ u, ((α u : U) : U ⧸ j.toMonoidHom.range) = u) (t : U) :
    shift k j t ∘ₗ pull k h = pull k h ∘ₗ shift k j t := by
  refine LinearMap.ext fun φ => ext fun u => ?_
  change φ.1 (α (t * u)) - φ.1 (α t) = φ.1 (t * α u) - φ.1 t
  rw [map_mul]
  exact incr_eq φ (α u) (ha t)

variable (k j) in
/-- The homomorphisms on `U`, as elements of `Ext`. -/
def ofCHom : CHom U k →ₗ[k] Ext k j where
  toFun f := ⟨f.1, f.2.1, fun _ _ => f.2.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup U] hN in
theorem ofCHom_injective : Function.Injective (ofCHom k j) := fun _ _ h =>
  CHom.ext fun u => congrFun (congrArg Subtype.val h) u

theorem range_ofCHom [T2Space k] (hj : Topology.IsOpenEmbedding j) {ι : Type} {x : Option ι → U}
    (hx : Generates x) (hV : ∀ i, x (some i) ∈ j.toMonoidHom.range) :
    LinearMap.range (ofCHom k j) = LinearMap.ker (shift k j (x none) - 1) := by
  ext φ
  constructor
  · rintro ⟨f, rfl⟩
    refine ext fun u => ?_
    change f.1 (x none * u) - f.1 (x none) - f.1 u = 0
    rw [CHom.map_mul]; ring
  · intro h
    have h1 : ∀ u, φ.1 (x none * u) = φ.1 (x none) + φ.1 u := fun u => by
      have h2 : φ.1 (x none * u) - φ.1 (x none) - φ.1 u = 0 :=
        congrFun (congrArg Subtype.val h) u
      linear_combination h2
    let T : Subgroup U :=
      { carrier := {g | ∀ u, φ.1 (g * u) = φ.1 g + φ.1 u}
        one_mem' := fun u => by rw [one_mul, map_one, zero_add]
        mul_mem' := fun {a b} ha hb u => by
          rw [mul_assoc, ha, hb, ha]; ring
        inv_mem' := fun {a} ha u => by
          have h3 := ha (a⁻¹ * u)
          have h4 := ha a⁻¹
          rw [mul_inv_cancel_left] at h3
          rw [mul_inv_cancel, map_one] at h4
          linear_combination h4 - h3 }
    have hle : j.toMonoidHom.range ≤ T := by rintro _ ⟨v, rfl⟩ u; exact φ.2.2 v u
    have hTo : IsOpen (T : Set U) := Subgroup.isOpen_mono hle hj.isOpen_range
    have hT := hx T (T.isClosed_of_isOpen hTo) (Option.rec h1 fun i => hle (hV i))
    exact ⟨⟨φ.1, φ.2.1, fun a b => (hT ▸ Subgroup.mem_top a : a ∈ T) b⟩, rfl⟩

end Ext

/-- An automorphism that acts trivially on `U / V` has the same determinant modulo `p` on `U` and
on `V`. -/
theorem detHom_restr_of_trivial {m : ℕ} {x : Option (Fin m) → U} (hx : IsFreeProP p x)
    {j : V →ₜ* U} (hj : IsIndexP p j) (hV : ∀ i, x (some i) ∈ j.toMonoidHom.range)
    {α : U ≃ₜ* U} {β : V ≃ₜ* V} (h : IsRestr j j α β)
    (ha : ∀ u, u⁻¹ * α u ∈ j.toMonoidHom.range) :
    detHom V (ZMod p) β = detHom U (ZMod p) α := by
  have hU := hx.proP
  have := hU.toProfin
  have hN : j.toMonoidHom.range.Normal := hU.normal_of_index hj.emb.isOpen_range hj.index
  have ha' : ∀ u, ((α u : U) : U ⧸ j.toMonoidHom.range) = u := fun u =>
    (QuotientGroup.eq.2 (ha u)).symm
  have hx' := hx.reindex (finSuccEquiv m)
  obtain ⟨h1, h2⟩ := Ext.finite_free (k := ZMod p) hx' hj.emb
  obtain ⟨h3, h4⟩ := Ext.free_chom (k := ZMod p) hx
  have hdet := Ext.det_pull (k := ZMod p) hx' hj.emb h
  rw [Ext.det_ker_eq_one (ZMod p) h ha', one_mul] at hdet
  refine Units.ext ?_
  rw [← hdet, detHom_apply]
  let N := Ext.shift (ZMod p) j (x none) - 1
  have hnil : N ^ p = 0 := by
    have : CharP (Module.End (ZMod p) (Ext (ZMod p) j)) p := by
      have : Nontrivial (Ext (ZMod p) j) := by
        have h5 : 0 < finrank (ZMod p) (CHom U (ZMod p)) := by
          rw [Ext.finrank_chom hx]; simp
        have h6 := finrank_pos_iff.1 h5
        exact (Ext.ofCHom_injective (k := ZMod p) (j := j)).nontrivial
      exact charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
    obtain ⟨v, hv⟩ := hj.pow_mem hU (x none)
    change (Ext.shift (ZMod p) j (x none) - 1) ^ p = 0
    have h7 := sub_pow_char_of_commute (R := Module.End (ZMod p) (Ext (ZMod p) j)) p
      (Commute.one_right (Ext.shift (ZMod p) j (x none)))
    refine h7.trans ?_
    rw [one_pow, Ext.shift_pow, ← hv]
    exact sub_eq_zero.2 (Ext.shift_of_mem v)
  rw [det_eq_pow_of_nilpotent (CHom.pull (ZMod p) (α : U →ₜ* U)) p N (Ext.pull (ZMod p) h)
    (Ext.ofCHom (ZMod p) j) Ext.ofCHom_injective (Ext.range_ofCHom hj.emb hx.generates hV) ?_ rfl
    hnil ?_, ZMod.pow_card]
  · have h5 := Ext.shift_comm (k := ZMod p) h ha' (x none)
    change (Ext.shift (ZMod p) j (x none) - 1) ∘ₗ _ = _ ∘ₗ (Ext.shift (ZMod p) j (x none) - 1)
    rw [LinearMap.sub_comp, LinearMap.comp_sub, h5]
    rfl
  · have := Subgroup.quotient_finite_of_isOpen j.toMonoidHom.range hj.emb.isOpen_range
    have := Fintype.ofFinite (U ⧸ j.toMonoidHom.range)
    rw [Ext.finrank_eq hx' hj.emb, Ext.finrank_chom hx, finrank_fintype_fun_eq_card,
      Fintype.card_prod, ← Nat.card_eq_fintype_card (α := U ⧸ j.toMonoidHom.range)]
    change j.toMonoidHom.range.index * _ = _
    rw [hj.index]
    simp

theorem residue_surjective : Function.Surjective (residue (p := p)) := by
  intro a
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[p], PadicInt.toZMod z = a.1 := ⟨(a.1.val : ℤ_[p]), by
    rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hu : IsUnit z := by
    by_contra h
    have h1 : z ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [PadicInt.ker_toZMod]; exact h
    rw [RingHom.mem_ker, hz] at h1
    exact a.ne_zero h1
  exact ⟨hu.unit, Units.ext hz⟩

/-- The sign `±1` as a unit modulo `p`. -/
def signUnit : ℤˣ →* (ZMod p)ˣ := Units.map (Int.castRingHom (ZMod p))

theorem signUnit_coe (s : ℤˣ) : ((signUnit s : (ZMod p)ˣ) : ZMod p) = ((s : ℤ) : ZMod p) := rfl

/-- **Lemma 1, sharper form.** Suppose that `U` has rank `m + 1` and that `α` preserves `V`.  Then
there is a sign `s` such that the determinant on `V` is `det α * s ^ m` modulo `p`. -/
theorem detHom_restr {m : ℕ} {x : Option (Fin m) → U} (hx : IsFreeProP p x)
    {j : V →ₜ* U} (hj : IsIndexP p j) {α : U ≃ₜ* U} {β : V ≃ₜ* V} (h : IsRestr j j α β) :
    ∃ s : ℤˣ, detHom V (ZMod p) β = detHom U (ZMod p) α * signUnit s ^ m := by
  obtain ⟨y, hy, hyV⟩ := exists_adapted hx hj
  have hU := hx.proP
  obtain ⟨f, hf0, hf⟩ := hj.exists_chom hU
  have ht : f.1 (y none) ≠ 0 := fun h0 => hj.notMem hy hyV ((hf _).1 h0)
  have hαV : ∀ u, α u ∈ j.toMonoidHom.range ↔ u ∈ j.toMonoidHom.range := by
    intro u
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨β.symm v, ?_⟩
      have h1 := h.symm v
      rw [show j v = α u from hv, α.symm_apply_apply] at h1
      exact h1
    · rintro ⟨v, rfl⟩; exact ⟨β v, h v⟩
  have hαt : f.1 (α (y none)) ≠ 0 := fun h0 => ht ((hf _).2 ((hαV _).1 ((hf _).1 h0)))
  obtain ⟨l, hl⟩ := residue_surjective (Units.mk0 _ (div_ne_zero hαt ht))
  have hl' : (Coef.red (l : ℤ_[p]) : ZMod p) = f.1 (α (y none)) / f.1 (y none) :=
    congrArg Units.val hl
  -- the automorphism `t ↦ t ^ λ` with the same action on `U / V`
  obtain ⟨γ, hγ1, hγ2⟩ := hy.exists_scale none l
  obtain ⟨δ, hδ⟩ := exists_isRestr_of_basis hj hj hy hyV γ fun i => by
    rw [hγ2 _ (by simp)]; exact hyV i
  have hfα : ∀ u, f.1 (α u) = Coef.red (l : ℤ_[p]) * f.1 u := by
    have : CHom.pull (ZMod p) (α : U →ₜ* U) f = (Coef.red (l : ℤ_[p]) : ZMod p) • f := by
      refine hy.chom_ext (Option.rec ?_ fun i => ?_)
      · change f.1 (α (y none)) = Coef.red (l : ℤ_[p]) * f.1 (y none)
        rw [hl', div_mul_cancel₀ _ ht]
      · change f.1 (α (y (some i))) = Coef.red (l : ℤ_[p]) * f.1 (y (some i))
        rw [(hf _).2 ((hαV _).2 (hyV i)), (hf _).2 (hyV i), mul_zero]
    exact fun u => congrFun (congrArg Subtype.val this) u
  have hfγ : ∀ u, f.1 (γ u) = Coef.red (l : ℤ_[p]) * f.1 u := by
    have : CHom.pull (ZMod p) (γ : U →ₜ* U) f = (Coef.red (l : ℤ_[p]) : ZMod p) • f := by
      refine hy.chom_ext (Option.rec ?_ fun i => ?_)
      · change f.1 (γ (y none)) = Coef.red (l : ℤ_[p]) * f.1 (y none)
        rw [hγ1, CHom.map_ppow]
      · change f.1 (γ (y (some i))) = Coef.red (l : ℤ_[p]) * f.1 (y (some i))
        rw [hγ2 _ (by simp), (hf _).2 (hyV i), mul_zero]
    exact fun u => congrFun (congrArg Subtype.val this) u
  have hrestr : IsRestr j j (γ⁻¹ * α) (δ⁻¹ * β) := fun v => by
    rw [aut_mul_apply, aut_mul_apply, aut_inv_apply, aut_inv_apply, hδ.symm, h]
  have htriv : ∀ u, u⁻¹ * (γ⁻¹ * α) u ∈ j.toMonoidHom.range := fun u => by
    rw [← hf, CHom.map_mul, CHom.map_inv, aut_mul_apply, aut_inv_apply]
    have h1 := hfγ (γ.symm (α u))
    rw [γ.apply_symm_apply, hfα] at h1
    rw [← mul_left_cancel₀ (isUnit_red l).ne_zero h1, neg_add_cancel]
  have h1 := detHom_restr_of_trivial hy hj hyV hrestr htriv
  rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_iff_eq_mul] at h1
  have h2 : detHom U (ZMod p) γ = residue l := Units.ext (hy.detHom_scale hγ1 hγ2)
  have h3 : detHom V (ZMod p) δ = residue l * signUnit (mulSign (residue l)) ^ m := by
    refine Units.ext ?_
    rw [detHom_restr_scale_none hy hj hyV hδ hγ1 fun i => hγ2 _ (by simp), Units.val_mul,
      ← map_pow signUnit, signUnit_coe, Fintype.card_fin]
    rfl
  refine ⟨mulSign (residue l), ?_⟩
  rw [h1, h2, h3]
  rw [mul_right_comm, mul_inv_cancel_left, mul_comm]

/-- **Lemma 1.** The determinants modulo `p` on `U` and on `V` agree up to sign. -/
theorem lemma1 {m : ℕ} {x : Fin (m + 1) → U} (hx : IsFreeProP p x) {j : V →ₜ* U}
    (hj : IsIndexP p j) {α : U ≃ₜ* U} {β : V ≃ₜ* V} (h : IsRestr j j α β) :
    detHom V (ZMod p) β = detHom U (ZMod p) α ∨ detHom V (ZMod p) β = -detHom U (ZMod p) α := by
  obtain ⟨s, hs⟩ := detHom_restr (hx.reindex (finSuccEquiv m).symm) hj h
  rw [hs, ← map_pow]
  rcases Int.units_eq_one_or (s ^ m) with h1 | h1
  · left; rw [h1, map_one, mul_one]
  · right
    rw [h1]
    refine Units.ext ?_
    rw [Units.val_mul, signUnit_coe]
    simp

/-- **Lemma 1, odd rank.** If the rank `m + 1` of `U` is odd, the determinants modulo `p` on `U`
and on `V` are equal. -/
theorem lemma1_odd {m : ℕ} (hm : Odd (m + 1)) {x : Fin (m + 1) → U} (hx : IsFreeProP p x)
    {j : V →ₜ* U} (hj : IsIndexP p j) {α : U ≃ₜ* U} {β : V ≃ₜ* V} (h : IsRestr j j α β) :
    detHom V (ZMod p) β = detHom U (ZMod p) α := by
  obtain ⟨s, hs⟩ := detHom_restr (hx.reindex (finSuccEquiv m).symm) hj h
  have hm' : Even m := by
    rcases Nat.even_or_odd m with h1 | h1
    · exact h1
    · exact absurd hm (Nat.not_odd_iff_even.2 h1.add_one)
  rw [hs, ← map_pow, Int.units_pow_eq_pow_mod_two, Nat.even_iff.1 hm', pow_zero, map_one, mul_one]

end FreeProPPerfectAutomorphisms
