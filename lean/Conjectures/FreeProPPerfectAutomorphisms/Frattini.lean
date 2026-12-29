import Conjectures.FreeProPPerfectAutomorphisms.Automorphism
import Conjectures.FreeProPPerfectAutomorphisms.Cover
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Theorem A

Let `F` be a free pro-`p` group of finite rank `d ≥ 2` with basis `x_0, …, x_{d-1}`, and let
`α` be the automorphism `x_0 ↦ x_0 * (x_1 * x_0⁻¹ * x_1⁻¹ * x_0) ^ p` that fixes the other `x_i`.
It has determinant 1 on the abelianization of `F`, and we compute its determinant on the
abelianization of the Frattini subgroup.
-/

namespace FreeProPPerfectAutomorphisms

open Module

variable {p : ℕ} [hp : Fact p.Prime]
variable {U : Type} [Group U] [TopologicalSpace U]

/-- The quotient by the Frattini subgroup is elementary abelian of rank the rank of `U`. -/
theorem IsFreeProP.phi {κ : Type} [Fintype κ] {x : κ → U} (hx : IsFreeProP p x) :
    IsOpen (Phi U : Set U) ∧ (Phi U).Normal ∧ (Phi U).index = p ^ Fintype.card κ := by
  classical
  let P := κ → Multiplicative (ZMod p)
  have hP : IsPGroup p P := fun g => ⟨1, by
    ext i
    change ((p ^ 1) • (g i).toAdd : ZMod p) = 0
    rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  obtain ⟨ρ, hρ, -⟩ := hx.lift P (ProP.of_finite hP) fun i => Pi.mulSingle i (Multiplicative.ofAdd 1)
  have hcomp : ∀ i u, (ρ u i).toAdd = (hx.coord.symm (Pi.single i (1 : ZMod p))).1 u := by
    intro i
    let g : CHom U (ZMod p) := ⟨fun u => (ρ u i).toAdd,
      (continuous_apply i).comp ρ.continuous_toFun, fun u v => by
        change (ρ (u * v) i).toAdd = _
        rw [map_mul]; rfl⟩
    have : g = hx.coord.symm (Pi.single i (1 : ZMod p)) := by
      refine hx.chom_ext fun l => ?_
      rw [hx.coord_symm_apply]
      change (ρ (x l) i).toAdd = _
      rw [hρ]
      by_cases h : l = i
      · subst h; simp
      · simp [Pi.mulSingle_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne h]
    exact fun u => congrFun (congrArg Subtype.val this) u
  have hker : Phi U = ρ.toMonoidHom.ker := by
    ext u
    rw [hx.proP.mem_Phi_iff, MonoidHom.mem_ker]
    constructor
    · intro h
      refine funext fun i => ?_
      exact (hcomp i u).trans (h _)
    · intro h f
      have h0 : ∀ i, (hx.coord.symm (Pi.single i (1 : ZMod p))).1 u = 0 := fun i => by
        rw [← hcomp]
        exact congrFun h i
      have h1 : f = ∑ i, f.1 (x i) • hx.coord.symm (Pi.single i (1 : ZMod p)) := by
        refine hx.coord.injective ?_
        ext l
        simp [hx.coord_symm_apply, Pi.single_apply]
      have h2 : f.1 u = ∑ i, f.1 (x i) * (hx.coord.symm (Pi.single i (1 : ZMod p))).1 u := by
        conv_lhs => rw [h1]
        simp [Finset.sum_apply]
      rw [h2]
      simp [h0]
  have hsurj : Function.Surjective ρ := by
    refine (MonoidHom.range_eq_top (f := ρ.toMonoidHom)).1 (eq_top_iff.2 fun g _ => ?_)
    refine Subgroup.pi_mem_of_mulSingle_mem g fun i => ⟨x i ^ (g i).toAdd.val, ?_⟩
    change ρ (x i ^ (g i).toAdd.val) = _
    rw [map_pow, hρ, ← Pi.mulSingle_pow]
    congr 1
    change ((g i).toAdd.val • (1 : ZMod p)) = (g i).toAdd
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  refine ⟨?_, ?_, ?_⟩
  · rw [hker]; exact (kerOpen ρ).isOpen'
  · rw [hker]; infer_instance
  · rw [hker, Subgroup.index_ker, (MonoidHom.range_eq_top (f := ρ.toMonoidHom)).2 hsurj,
      Subgroup.card_top, Nat.card_pi]
    simp only [Finset.prod_const, Finset.card_univ]
    rw [show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p]

theorem ProP.phi_eq_iff (hU : ProP p U) [(Phi U).Normal] {a b : U} :
    (a : U ⧸ Phi U) = b ↔ ∀ f : CHom U (ZMod p), f.1 a = f.1 b := by
  rw [QuotientGroup.eq, hU.mem_Phi_iff]
  refine forall_congr' fun f => ?_
  rw [CHom.map_mul, CHom.map_inv, neg_add_eq_zero]

variable {m : ℕ} {x : Fin (m + 2) → U}

/-- The word `x_1 * x_0⁻¹ * x_1⁻¹ * x_0`. -/
def comm01 (x : Fin (m + 2) → U) : U := x 1 * (x 0)⁻¹ * (x 1)⁻¹ * x 0

theorem CHom.comm01_eq_zero {k : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]
    (f : CHom U k) : f.1 (comm01 x) = 0 := by
  rw [comm01, CHom.map_mul, CHom.map_mul, CHom.map_mul, CHom.map_inv, CHom.map_inv]
  ring

/-- The conditions that define the automorphism `α` of Theorem A. -/
def IsAlpha (p : ℕ) (x : Fin (m + 2) → U) (α : U ≃ₜ* U) : Prop :=
  α (x 0) = x 0 * comm01 x ^ p ∧ ∀ i, i ≠ 0 → α (x i) = x i

theorem IsAlpha.chom_eq {k : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]
    [Coef p k] (hx : IsFreeProP p x) {α : U ≃ₜ* U} (hα : IsAlpha p x α) (f : CHom U k) (u : U) :
    f.1 (α u) = f.1 u := by
  have : CHom.pull k (α : U →ₜ* U) f = f := by
    refine hx.chom_ext fun i => ?_
    change f.1 (α (x i)) = f.1 (x i)
    by_cases hi : i = 0
    · rw [hi, hα.1, CHom.map_mul, CHom.map_pow, CHom.comm01_eq_zero, mul_zero, add_zero]
    · rw [hα.2 i hi]
  exact congrFun (congrArg Subtype.val this) u

/-- The automorphism of Theorem A exists. -/
theorem exists_isAlpha (hx : IsFreeProP p x) : ∃ α : U ≃ₜ* U, IsAlpha p x α := by
  obtain ⟨α, hα⟩ := hx.exists_aut (y := fun i => if i = 0 then x 0 * comm01 x ^ p else x i)
    fun f hf => hx.chom_ext fun i => by
      have h := hf i
      by_cases hi : i = 0
      · simp only [hi, ite_true] at h
        rw [CHom.map_mul, CHom.map_pow, CHom.comm01_eq_zero, mul_zero, add_zero] at h
        rw [hi]; exact h
      · simpa [hi] using h
  exact ⟨α, by rw [hα]; simp, fun i hi => by rw [hα]; simp [hi]⟩

theorem IsAlpha.mem_SAut (hx : IsFreeProP p x) {α : U ≃ₜ* U} (hα : IsAlpha p x α) :
    α ∈ SAut U p := by
  refine Units.ext ?_
  rw [detHom_apply]
  have : CHom.pull ℤ_[p] (α : U →ₜ* U) = LinearMap.id :=
    LinearMap.ext fun f => CHom.ext fun u => hα.chom_eq hx f u
  rw [this, LinearMap.det_id]
  rfl

/-! ### The operator on the edges -/

section Edge

variable {Q : Type} [Group Q] {k : Type} [CommRing k]

/-- The action of `α` on the increments. -/
def edgeOp (p : ℕ) (m : ℕ) (g h : Q) :
    (Q × Fin (m + 2) → k) →ₗ[k] (Q × Fin (m + 2) → k) where
  toFun c q := if q.2 = 0 then (1 + p) * c (q.1, 0) - p * c (q.1 * h, 0) +
    p * (c (q.1 * g, 1) - c (q.1, 1)) else c q
  map_add' c d := by
    ext q
    by_cases hq : q.2 = 0
    · simp only [hq, ite_true, Pi.add_apply]; ring
    · simp only [hq, ite_false, Pi.add_apply]
  map_smul' a c := by
    ext q
    by_cases hq : q.2 = 0
    · simp only [hq, ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [hq, ite_false, Pi.smul_apply, RingHom.id_apply]

omit hp in
theorem edgeOp_zero (g h : Q) (c : Q × Fin (m + 2) → k) (w : Q) :
    edgeOp p m g h c (w, 0) = (1 + p) * c (w, 0) - p * c (w * h, 0) +
      p * (c (w * g, 1) - c (w, 1)) := by
  simp [edgeOp]

theorem det_edgeOp [IsDomain k] [IsPrincipalIdealRing k] [Finite Q] (g : Q) {h : Q}
    (hh : orderOf h = p) : LinearMap.det (edgeOp (k := k) p m g h) =
      ((1 + p) ^ p - (p : k) ^ p) ^ (Nat.card Q / p) := by
  classical
  have := Fintype.ofFinite Q
  let r : (Q × Fin (m + 2) → k) →ₗ[k] (Q × Fin (m + 1) → k) :=
    LinearMap.funLeft k k fun q => (q.1, q.2.succ)
  have hr : Function.Surjective r := LinearMap.funLeft_surjective_of_injective _ _ _
    fun a b hab => Prod.ext (Prod.ext_iff.1 hab).1 (Fin.succ_injective _ (Prod.ext_iff.1 hab).2)
  have hrS : ∀ c, r (edgeOp p m g h c) = r c := fun c => by
    ext q
    change edgeOp p m g h c (q.1, q.2.succ) = c (q.1, q.2.succ)
    simp [edgeOp, Fin.succ_ne_zero]
  let W := LinearMap.ker r
  have hW : W ≤ W.comap (edgeOp p m g h) := fun c hc => by
    change r (edgeOp p m g h c) = 0
    rw [hrS]; exact hc
  let e := r.quotKerEquivOfSurjective hr
  have hfr : Module.Free k ((Q × Fin (m + 2) → k) ⧸ W) := Module.Free.of_equiv e.symm
  have hq : W.mapQ W (edgeOp p m g h) hW = LinearMap.id := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective W c
    refine (Submodule.Quotient.eq W).2 ?_
    change r (edgeOp p m g h c - c) = 0
    rw [map_sub, hrS, sub_self]
  rw [LinearMap.det_eq_det_mul_det W _ hW, hq, LinearMap.det_id, mul_one]
  -- the subspace of functions on the edges with label 0
  have hWc : ∀ c ∈ W, ∀ w i, i ≠ 0 → c (w, i) = 0 := fun c hc w i hi => by
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hi
    exact congrFun hc (w, l)
  let e0 : W ≃ₗ[k] (Q → k) :=
    { toFun := fun c w => c.1 (w, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun q => if q.2 = 0 then f q.1 else 0, by
        ext q
        simp [r, LinearMap.funLeft_apply, Fin.succ_ne_zero]⟩
      left_inv := fun c => by
        refine Subtype.ext (funext fun q => ?_)
        by_cases hq : q.2 = 0
        · change (if q.2 = 0 then c.1 (q.1, 0) else 0) = c.1 q
          rw [ite_eq_left hq, ← hq]
        · change (if q.2 = 0 then c.1 (q.1, 0) else 0) = c.1 q
          rw [ite_eq_right hq]
          exact (hWc c.1 c.2 q.1 q.2 hq).symm
      right_inv := fun f => funext fun w => by simp }
  rw [← LinearMap.det_conj _ e0]
  refine det_shift hh _ _ _ fun f w => ?_
  have h1 : ∀ w, (e0.symm f).1 (w, 0) = f w := fun w => congrFun (e0.apply_symm_apply f) w
  change edgeOp p m g h (e0.symm f).1 (w, 0) = _
  rw [edgeOp_zero, h1, h1, hWc _ (e0.symm f).2 _ 1 (by simp), hWc _ (e0.symm f).2 _ 1 (by simp)]
  ring

end Edge

/-- **The determinant in Theorem A.**  The determinant of `α` on the abelianization of the
Frattini subgroup is `((1 + p) ^ p - p ^ p) ^ (p ^ (d - 1))`, where `d = m + 2` is the rank. -/
theorem IsAlpha.detHom_resPhi (hx : IsFreeProP p x) {α : U ≃ₜ* U} (hα : IsAlpha p x α) :
    (detHom (Phi U) ℤ_[p] (resPhi α) : ℤ_[p]) =
      ((1 + p) ^ p - (p : ℤ_[p]) ^ p) ^ p ^ (m + 1) := by
  classical
  have hU := hx.proP
  have := hU.toProfin
  obtain ⟨ho, hn, hidx⟩ := hx.phi
  let j := incl (Phi U)
  have hjr : j.toMonoidHom.range = Phi U := (Phi U).range_subtype
  have hj : Topology.IsOpenEmbedding j := ho.isOpenEmbedding_subtypeVal
  have hN : j.toMonoidHom.range.Normal := by rw [hjr]; exact hn
  have hfin := Subgroup.quotient_finite_of_isOpen j.toMonoidHom.range hj.isOpen_range
  have hres : IsRestr j j α (resPhi α) := fun v => rfl
  have hmk : ∀ {a b : U}, (∀ f : CHom U (ZMod p), f.1 a = f.1 b) →
      (a : U ⧸ j.toMonoidHom.range) = b := by
    intro a b h
    rw [QuotientGroup.eq, hjr]
    exact QuotientGroup.eq.1 (hU.phi_eq_iff.2 h)
  have hαmk : ∀ u, ((α u : U) : U ⧸ j.toMonoidHom.range) = u := fun u =>
    hmk fun f => hα.chom_eq hx f u
  let g : U ⧸ j.toMonoidHom.range := (x 0 : U)
  let h : U ⧸ j.toMonoidHom.range := (x 1 : U)
  have hh : orderOf h = p := by
    refine orderOf_eq_prime ?_ ?_
    · change ((x 1 ^ p : U) : U ⧸ j.toMonoidHom.range) = ((1 : U) : U ⧸ j.toMonoidHom.range)
      refine hmk fun f => ?_
      rw [CHom.map_pow, ZMod.natCast_self, zero_mul, CHom.map_one]
    · intro h1
      have h2 : x 1 ∈ Phi U := by
        rw [← hjr]; exact (QuotientGroup.eq_one_iff _).1 h1
      have h3 := hU.mem_Phi_iff.1 h2 (hx.coord.symm fun _ => 1)
      rw [hx.coord_symm_apply] at h3
      exact one_ne_zero h3
  have hdet := Ext.det_pull (k := ℤ_[p]) hx hj hres
  rw [Ext.det_ker_eq_one ℤ_[p] hres hαmk, one_mul] at hdet
  rw [← hdet, Ext.det_pull_eq hx hj hres (edgeOp p m g h), det_edgeOp g hh]
  · congr 1
    have h1 : Nat.card (U ⧸ j.toMonoidHom.range) = p ^ (m + 2) := by
      change j.toMonoidHom.range.index = _
      rw [hjr, hidx, Fintype.card_fin]
    rw [h1, pow_succ, Nat.mul_div_cancel _ hp.1.pos]
  · intro φ
    refine funext fun q => ?_
    obtain ⟨q, i⟩ := q
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Ext.incr_apply, Ext.pull_apply, Ext.pull_apply, map_mul,
      Ext.incr_eq φ (α (x i)) (hαmk w)]
    by_cases hi : i = 0
    · subst hi
      set C := Ext.incr ℤ_[p] j x φ with hC
      let c0 := comm01 x
      have hc0 : ∀ (w : U) (n : ℕ), ((w * c0 ^ n : U) : U ⧸ j.toMonoidHom.range) = w :=
        fun w n => hmk fun f => by
          rw [CHom.map_mul, CHom.map_pow, CHom.comm01_eq_zero, mul_zero, add_zero]
      have hpow : ∀ (w : U) (n : ℕ), φ.1 (w * c0 ^ n) = φ.1 w + n * (φ.1 (w * c0) - φ.1 w) := by
        intro w n
        induction n with
        | zero => rw [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
        | succ n ih =>
          have h1 := Ext.incr_eq φ c0 (hc0 w n)
          rw [mul_assoc, ← pow_succ] at h1
          rw [Nat.cast_succ]
          linear_combination h1 + ih
      have hstep : φ.1 (w * x 0 * c0) = φ.1 (w * x 0) + C (((w : U) : U ⧸ _) * g, 1) -
          C (((w : U) : U ⧸ _) * h, 0) - C ((w : U), 1) + C ((w : U), 0) := by
        have e1 : w * x 0 * c0 = w * x 0 * x 1 * (x 0)⁻¹ * (x 1)⁻¹ * x 0 := by
          change w * x 0 * (x 1 * (x 0)⁻¹ * (x 1)⁻¹ * x 0) = _
          group
        have q1 : ((w * x 0 * x 1 * (x 0)⁻¹ : U) : U ⧸ j.toMonoidHom.range) = (w * x 1 : U) :=
          hmk fun f => by simp only [CHom.map_mul, CHom.map_inv]; ring
        have q2 : ((w * x 0 * x 1 * (x 0)⁻¹ * (x 1)⁻¹ : U) : U ⧸ j.toMonoidHom.range) = w :=
          hmk fun f => by simp only [CHom.map_mul, CHom.map_inv]; ring
        rw [e1, Ext.apply_mul x φ _ 0, Ext.apply_mul_inv x φ _ 1, Ext.apply_mul_inv x φ _ 0,
          Ext.apply_mul x φ _ 1, q1, q2]
        rfl
      have h2 : C ((w : U), 0) = φ.1 (w * x 0) - φ.1 w := Ext.incr_apply x φ w 0
      rw [hα.1, ← mul_assoc, hpow, hstep]
      rw [edgeOp_zero]
      linear_combination -h2
    · rw [hα.2 i hi, ← Ext.incr_apply x φ w i]
      simp [edgeOp, hi]

/-! ### Theorem A -/

/-- The determinant of the action of `SAut(U)` on the abelianization of the Frattini subgroup. -/
noncomputable def delta (U : Type) [Group U] [TopologicalSpace U] (p : ℕ) [Fact p.Prime] :
    SAut U p →* ℤ_[p]ˣ :=
  ((detHom (Phi U) ℤ_[p]).comp resPhi).comp (SAut U p).subtype

theorem one_lt_base : p ^ p + 1 < (1 + p) ^ p := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.1.two_le; omega⟩
  have h1 : p ^ (n + 1) ≤ (1 + p) ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : p ≤ p ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) p
  have h3 := hp.1.two_le
  have h4 : p ^ p = p ^ (n + 1) * p := by rw [← pow_succ]; congr 1
  have h5 : (1 + p) ^ p = (1 + p) ^ (n + 1) * (1 + p) := by rw [← pow_succ]; congr 1
  rw [h4, h5]
  nlinarith

/-- The value of `δ` on `α` has infinite order. -/
theorem alpha_pow_ne_one {n : ℕ} (hn : n ≠ 0) (N : ℕ) :
    (((1 + p) ^ p - (p : ℤ_[p]) ^ p) ^ p ^ N) ^ n ≠ 1 := by
  have h1 := one_lt_base (p := p)
  have h2 : (1 + p) ^ p - (p : ℤ_[p]) ^ p = (((1 + p) ^ p - p ^ p : ℕ) : ℤ_[p]) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h2, ← pow_mul]
  intro h
  have h3 : ((1 + p) ^ p - p ^ p) ^ (p ^ N * n) = 1 := by exact_mod_cast h
  have h4 : 1 < (1 + p) ^ p - p ^ p := by omega
  exact (Nat.one_lt_pow (mul_ne_zero (pow_ne_zero _ hp.1.ne_zero) hn) h4).ne' h3

/-- The Frattini subgroup of a free pro-`p` group of finite rank is free pro-`p` of finite rank. -/
theorem IsFreeProP.exists_basis_phi {n : ℕ} {x : Fin (n + 1) → U} (hx : IsFreeProP p x) :
    ∃ z : Fin (p ^ (n + 1) * n + 1) → Phi U, IsFreeProP p z := by
  obtain ⟨ho, -, hidx⟩ := hx.phi
  refine exists_basis_of_isOpenEmbedding _ hx (j := incl (Phi U)) ho.isOpenEmbedding_subtypeVal ?_
  rw [Fintype.card_fin] at hidx
  rw [← hidx]
  congr 1
  exact (Phi U).range_subtype

/-- **Theorem A.**  Let `F` be a free pro-`p` group of finite rank `d ≥ 2`.  The determinant of the
action on the abelianization of the Frattini subgroup is a continuous homomorphism from `SAut(F)` to
the `p`-adic units with infinite image.  So `SAut(F)` is not perfect, and its commutator subgroup is
not dense. -/
theorem theoremA {d : ℕ} (hd : 2 ≤ d) {x : Fin d → U} (hx : IsFreeProP p x) :
    Continuous (delta U p) ∧ (Set.range (delta U p)).Infinite ∧
      commutator (SAut U p) ≠ ⊤ ∧ ¬ Dense (commutator (SAut U p) : Set (SAut U p)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have := hx.proP.toProfin
  obtain ⟨z, hz⟩ := hx.exists_basis_phi
  have hcont : Continuous (delta U p) :=
    (continuous_detHom_comp hz ℤ_[p] resPhi fun u =>
      (continuous_aut_apply (u : U)).subtype_mk _).comp continuous_subtype_val
  obtain ⟨α, hα⟩ := exists_isAlpha hx
  let a : SAut U p := ⟨α, hα.mem_SAut hx⟩
  have hne : ∀ n : ℕ, n ≠ 0 → delta U p a ^ n ≠ 1 := fun n hn h => by
    have h1 := congrArg (Units.val) h
    rw [Units.val_pow_eq_pow_val] at h1
    change (detHom (Phi U) ℤ_[p] (resPhi α) : ℤ_[p]) ^ n = 1 at h1
    rw [hα.detHom_resPhi hx] at h1
    exact alpha_pow_ne_one hn _ h1
  have hker : ¬ Dense (commutator (SAut U p) : Set (SAut U p)) := by
    intro h
    have h1 : (commutator (SAut U p) : Set (SAut U p)) ⊆ (delta U p).ker :=
      Abelianization.commutator_subset_ker _
    have h2 : IsClosed ((delta U p).ker : Set (SAut U p)) := isClosed_singleton.preimage hcont
    have h3 : a ∈ ((delta U p).ker : Set (SAut U p)) := h2.closure_subset_iff.2 h1 (h a)
    exact hne 1 one_ne_zero (by rw [pow_one]; exact h3)
  refine ⟨hcont, ?_, fun h => hker ?_, hker⟩
  · refine (Set.infinite_range_of_injective (f := fun n : ℕ => delta U p (a ^ n))
      fun n l hnl => ?_).mono ?_
    · simp only [map_pow] at hnl
      by_contra hne'
      have hinj : ¬ IsOfFinOrder (delta U p a) := fun h => by
        obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
        exact hne n hn.ne' h1
      exact hne' (injective_pow_iff_not_isOfFinOrder.2 hinj hnl)
    · rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩
  · rw [h]; exact dense_univ

/-- For the open characteristic subgroup `Φ(F)`, the group `SAut(F)` does not restrict into
`SAut(Φ(F))`. -/
theorem exists_mem_SAut_resPhi_notMem {d : ℕ} (hd : 2 ≤ d) {x : Fin d → U} (hx : IsFreeProP p x) :
    ∃ α ∈ SAut U p, resPhi α ∉ SAut (Phi U) p := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨α, hα⟩ := exists_isAlpha hx
  refine ⟨α, hα.mem_SAut hx, fun h => ?_⟩
  have h1 := congrArg Units.val (mem_SAut.1 h)
  rw [hα.detHom_resPhi hx] at h1
  exact alpha_pow_ne_one one_ne_zero (m + 1) (by rw [pow_one]; exact h1)

end FreeProPPerfectAutomorphisms
