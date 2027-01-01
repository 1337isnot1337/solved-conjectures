import Conjectures.InnerAutomorphismsNotClosed.LemmaThree
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Lemma 4

Let `Γ_k = Γ / ZΓ(k)`.  The homomorphism `del k : J → W ⋊ Γ_k` is the homomorphism `δ` of the written
proof, where the module `𝔽_p[Γ_k] ⊗ I` is regarded as a submodule of the module `W` of all functions
`Γ_k → 𝔽_p`.

`lemma4_dual` is Lemma 4 in terms of homomorphisms to `ℤ/p`: for both signs there are arbitrarily many
homomorphisms in the eigenspace of the involution `ρ` that are linearly independent on `Y₀`.
`lemma4` is the statement about the spaces `V₀⁺` and `V⁻`.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology Polynomial
open FreeProPPerfectAutomorphisms

variable (p : ℕ) [hp : Fact p.Prime]

/-- The finite group `Γ_k = Γ / ZΓ(k)`. -/
abbrev GamK (k : ℕ) : Type := GamL p ⧸ (Zc p ⊔ cong p k)

instance (k : ℕ) : Finite (GamK p k) := by
  have : (cong p k).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (Zc p ⊔ cong p k).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  infer_instance

/-- The group `W ⋊ Γ_k`, where `W` is the group of all functions from `Γ_k` to `𝔽_p`. -/
noncomputable abbrev WG (k : ℕ) : Type :=
  (GamK p k → Multiplicative (ZMod p)) ⋊[mulAutArrow (G := GamK p k) (A := GamK p k)
    (M := Multiplicative (ZMod p))] GamK p k

instance (k : ℕ) : Finite (WG p k) := Finite.of_equiv _ SemidirectProduct.equivProd.symm

variable {p}

open Classical in
/-- The function `δ_d`. -/
noncomputable def dl {k : ℕ} (d : GamK p k) : GamK p k → Multiplicative (ZMod p) :=
  Pi.mulSingle d (Multiplicative.ofAdd 1)

theorem act_dl {k : ℕ} (g d : GamK p k) :
    mulAutArrow (G := GamK p k) (A := GamK p k) (M := Multiplicative (ZMod p)) g (dl d) =
      dl (g * d) := by
  classical
  funext a
  change dl d (g⁻¹ * a) = dl (g * d) a
  simp only [dl, Pi.mulSingle_apply, inv_mul_eq_iff_eq_mul]

theorem act_apply {k : ℕ} (g a : GamK p k) (f : GamK p k → Multiplicative (ZMod p)) :
    mulAutArrow (G := GamK p k) (A := GamK p k) (M := Multiplicative (ZMod p)) g f a = f (g⁻¹ * a) :=
  rfl

/-- The map `Γ → Γ_k`. -/
noncomputable abbrev qk (k : ℕ) : GamL p →* GamK p k := QuotientGroup.mk' _

/-- The homomorphism `δ`. -/
noncomputable def del (k : ℕ) : JJ p →* WG p k :=
  Monoid.CoprodI.lift fun i => (MulAut.conj (if i = 1 then
      (SemidirectProduct.inl (dl 1)⁻¹ : WG p k) else 1)).toMonoidHom.comp
    (SemidirectProduct.inr.comp ((qk k).comp ((al p).comp (io i))))

theorem del_io (k : ℕ) (i : Ix p) (u : HH p) : del k (io i u) =
    (if i = 1 then (SemidirectProduct.inl (dl 1)⁻¹ : WG p k) else 1) *
      SemidirectProduct.inr (qk k (al p (io i u))) *
      (if i = 1 then (SemidirectProduct.inl (dl 1)⁻¹ : WG p k) else 1)⁻¹ :=
  Monoid.CoprodI.lift_of _ _

/-- The composition of `δ` with the projection to `Γ_k` is induced by `α`. -/
theorem del_right (k : ℕ) (g : JJ p) : (del k g).right = qk k (al p g) := by
  have h : SemidirectProduct.rightHom.comp (del k) = (qk k).comp (al p) := by
    refine Monoid.CoprodI.ext_hom _ _ fun i => MonoidHom.ext fun u => ?_
    change SemidirectProduct.rightHom (del k (io i u)) = qk k (al p (io i u))
    rw [del_io]
    split_ifs <;> rw [map_mul, map_mul, map_inv, SemidirectProduct.rightHom_inr]
    · rw [map_inv, SemidirectProduct.rightHom_inl, inv_one, one_mul, map_inv, map_inv,
        SemidirectProduct.rightHom_inl, inv_one, inv_one, mul_one]
    · rw [map_one, one_mul, inv_one, mul_one]
  exact DFunLike.congr_fun h g

theorem zk_le {k : ℕ} (hk : 1 ≤ k) : Zc p ⊔ cong p k ≤ cong p 1 := sup_le zc_le (cong_anti hk)

theorem ofAdd_pow_p (f : ZMod p) : Multiplicative.ofAdd f ^ p = 1 := by
  rw [← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, ofAdd_zero]

/-- By (3.1), `δ` extends to `E`. -/
theorem exists_del_extension {k : ℕ} (hk : 1 ≤ k) [TopologicalSpace (WG p k)] :
    ∃ b : EE p →ₜ* WG p k, ∀ g, b (je p g) = del k g := by
  refine exists_extension_hom _ (fun g hg => ?_) fun g hg => ?_
  · have h1 : qk k (al p g) = 1 := by rw [← del_right, show del k g = 1 from hg]; rfl
    exact zk_le hk ((QuotientGroup.eq_one_iff _).1 h1)
  · refine ⟨k + 1, ?_⟩
    have h1 : (del k g ^ p ^ k).right = 1 := by
      rw [← map_pow, del_right, map_pow]
      exact (QuotientGroup.eq_one_iff _).2
        ((le_sup_right : cong p k ≤ Zc p ⊔ cong p k) (cong_one_pow hg k))
    have h2 : del k g ^ p ^ k = SemidirectProduct.inl (del k g ^ p ^ k).left :=
      SemidirectProduct.ext rfl h1
    rw [pow_succ, pow_mul, h2, ← map_pow]
    have h3 : (del k g ^ p ^ k).left ^ p = 1 := funext fun a => ofAdd_pow_p _
    rw [h3, map_one]

/-- The conjugation by an element of `E` on `Y`. -/
noncomputable def conjY (e : EE p) : YY p →ₜ* YY p where
  toFun y := ⟨e * y * e⁻¹, (inferInstance : (YY p).Normal).conj_mem _ y.2 e⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

@[simp] theorem conjY_coe (e : EE p) (y : YY p) : (conjY e y : EE p) = e * y * e⁻¹ := rfl

section Char

variable {k : ℕ} [TopologicalSpace (WG p k)] [DiscreteTopology (WG p k)] {b : EE p →ₜ* WG p k}

theorem right_eq_one (hb : ∀ g, b (je p g) = del k g) (y : YY p) : (b y).right = 1 := by
  obtain ⟨g, hg, h1⟩ := exists_mem_eq b y.2
  rw [← h1, hb, del_right]
  exact (QuotientGroup.eq_one_iff _).2 ((le_sup_left : Zc p ≤ Zc p ⊔ cong p k) hg)

/-- The coefficient of `d ∈ Γ_k` in `δ`, as a homomorphism on `Y`. -/
noncomputable def coefY (hb : ∀ g, b (je p g) = del k g) (d : GamK p k) : CHom (YY p) (ZMod p) :=
  ⟨fun y => ((b y).left d).toAdd,
    (continuous_of_discreteTopology (f := fun w : WG p k => (w.left d).toAdd)).comp
      (b.continuous_toFun.comp continuous_subtype_val), fun y z => by
    change ((b ((y : EE p) * z)).left d).toAdd = _
    rw [map_mul, SemidirectProduct.mul_left, right_eq_one hb, map_one]; rfl⟩

theorem coefY_apply (hb : ∀ g, b (je p g) = del k g) (d : GamK p k) (y : YY p) :
    (coefY hb d).1 y = ((b y).left d).toAdd := rfl

theorem left_conj (hb : ∀ g, b (je p g) = del k g) (e : EE p) (y : YY p) :
    (b (e * y * e⁻¹)).left = mulAutArrow (b e).right (b y).left := by
  rw [map_mul, map_mul, map_inv, SemidirectProduct.mul_left, SemidirectProduct.mul_left,
    SemidirectProduct.mul_right, right_eq_one hb, mul_one, SemidirectProduct.inv_left,
    ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply,
    mul_comm (b e).left, mul_inv_cancel_right]

theorem coefY_conj (hb : ∀ g, b (je p g) = del k g) (d : GamK p k) (g : JJ p) (y : YY p) :
    (coefY hb d).1 (conjY (je p g) y) = (coefY hb ((qk k (al p g))⁻¹ * d)).1 y := by
  rw [coefY_apply, conjY_coe, left_conj hb, hb, del_right, act_apply]; rfl

end Char

/-- The element `ι₀(u) ι₁(u)⁻¹` of `N₀`. -/
noncomputable def nu (u : HH p) : JJ p := io 0 u * (io 1 u)⁻¹

theorem al_io_zero (u : HH p) : al p (io 0 u) = jH p u := by
  rw [al_io, gg_zero, one_mul, inv_one, mul_one]
theorem al_io_one (u : HH p) : al p (io 1 u) = jH p u := by
  rw [al_io, gg_one, one_mul, inv_one, mul_one]

theorem nu_mem (u : HH p) : nu u ∈ N0J p := by
  change al p _ = 1
  rw [nu, map_mul, map_inv, al_io_zero, al_io_one, mul_inv_cancel]

theorem del_io_zero (k : ℕ) (u : HH p) :
    del k (io 0 u) = SemidirectProduct.inr (qk k (jH p u)) := by
  rw [del_io, ite_eq_right Fin.zero_ne_one, al_io_zero, one_mul, inv_one, mul_one]

theorem del_io_one (k : ℕ) (u : HH p) : del k (io 1 u) =
    SemidirectProduct.inl ((dl 1)⁻¹ * dl (qk k (jH p u))) *
      SemidirectProduct.inr (qk k (jH p u)) := by
  rw [del_io, ite_eq_left rfl, al_io_one]
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      map_one, mul_one, one_mul, ← map_inv, inv_inv, act_dl]
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, ← map_inv,
      SemidirectProduct.right_inr, mul_one, one_mul]

theorem del_nu (k : ℕ) (u : HH p) :
    del k (nu u) = SemidirectProduct.inl (dl 1 * (dl (qk k (jH p u)))⁻¹) := by
  rw [nu, map_mul, map_inv, del_io_zero, del_io_one, mul_inv_rev, mul_inv_cancel_left, ← map_inv]
  congr 1
  rw [mul_inv, inv_inv, mul_comm]

/-- The involution `ρ_* = diag(-1, -1, 1)` of `H`. -/
def rhoH : HH p := ⟨Matrix.diagonal ![-1, -1, 1], by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩

theorem rhoH_mul_self : (rhoH : HH p) * rhoH = 1 := by
  refine Subtype.ext ?_
  change Matrix.diagonal _ * Matrix.diagonal _ = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp

theorem rhoH_ne_one (h2 : p ≠ 2) : (rhoH : HH p) ≠ 1 := fun h => by
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  have h3 : (-1 : ZMod p) = 1 := by simpa [rhoH] using h1
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.1.two_le h2.symm⟩
  exact ZMod.neg_one_ne_one h3

theorem x3_zero_one : (x3 (R := ZMod p)).1 0 1 = 1 :=
  (xm_apply (i := 1) (j := 2) (by decide) (1 : ZMod p) 1 2).trans (by simp)

theorem x3_ne_one : (x3 : HH p) ≠ 1 := fun h => by
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  rw [x3_zero_one] at h1
  exact one_ne_zero (h1.trans (Matrix.one_apply_ne (by decide)))

theorem x3_ne_rhoH : (x3 : HH p) ≠ rhoH := fun h => by
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  rw [x3_zero_one] at h1
  exact one_ne_zero (h1.trans (Matrix.diagonal_apply_ne _ (by decide)))

/-- The involution `ρ = ι₀(ρ_*)`. -/
noncomputable def rhoJ : JJ p := io 0 rhoH

/-- The elements `x₁₃(t^{i+1})` of `Γ`. -/
noncomputable def da (i : ℕ) : GamL p := xg 1 3 (by decide) (by decide) (X ^ (i + 1))

theorem da_mem (i : ℕ) : (da i : GamL p) ∈ cong p 1 := by
  rw [mem_cong]
  intro a b
  rw [da, show (xg 1 3 (by decide) (by decide) (X ^ (i + 1)) : GamL p).1 a b = _ from
    xm_apply (i := 1) (j := 3) (by decide) _ a b, Matrix.one_apply, add_sub_cancel_left]
  split_ifs
  · exact pow_dvd_pow _ (Nat.le_add_left 1 i)
  · exact dvd_zero _

/-- Different cosets, seen modulo `Γ(1)`. -/
theorem ne_of_jH {k : ℕ} (hk : 1 ≤ k) {u v : HH p} (huv : u ≠ v) {d d' : GamL p} (hd : d ∈ cong p 1)
    (hd' : d' ∈ cong p 1) : qk k (d * jH p u) ≠ qk k (d' * jH p v) := fun h => by
  have h1 : (d * jH p u)⁻¹ * (d' * jH p v) ∈ cong p 1 := zk_le hk (QuotientGroup.eq.1 h)
  have h3 : (QuotientGroup.mk' (cong p 1)) (d * jH p u) = QuotientGroup.mk' (cong p 1) (d' * jH p v) :=
    QuotientGroup.eq.2 h1
  have h4 : QuotientGroup.mk' (cong p 1) d = 1 := (QuotientGroup.eq_one_iff d).2 hd
  have h5 : QuotientGroup.mk' (cong p 1) d' = 1 := (QuotientGroup.eq_one_iff d').2 hd'
  rw [map_mul, map_mul, h4, h5, one_mul, one_mul] at h3
  have h2 : jH p (u⁻¹ * v) ∈ cong p 1 := by
    rw [map_mul, map_inv]; exact QuotientGroup.eq.1 h3
  exact huv (inv_mul_eq_one.1 (eq_one_of_jH_mem h2))

theorem xg13_apply (c : (ZMod p)[X]) :
    (xg 1 3 (by decide) (by decide) c : GamL p).1 1 3 = c := by
  have h := xm_apply (i := 1) (j := 3) (by decide) c 1 3
  rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, zero_add] at h
  exact h

theorem xg13_inv_mul (c d : (ZMod p)[X]) : (xg 1 3 (by decide) (by decide) c : GamL p)⁻¹ *
    xg 1 3 (by decide) (by decide) d = xg 1 3 (by decide) (by decide) (-c + d) :=
  Subtype.ext (by
    change (xm 1 3 c)⁻¹ * xm 1 3 d = xm 1 3 (-c + d)
    rw [xm_add, xm_neg])

theorem da_inj {k i j : ℕ} (hi : i + 1 < k) (h : (da i : GamL p)⁻¹ * da j ∈ Zc p ⊔ cong p k) :
    i = j := by
  rw [da, da, xg13_inv_mul] at h
  obtain ⟨c, -, hc⟩ := exists_of_mem_sup h
  have h2 := hc 1 3
  rw [xg13_apply, Matrix.one_apply, ite_eq_right (by decide), ite_eq_right (by decide), add_zero,
    sub_zero] at h2
  by_contra hij
  have h3 := (X_pow_dvd_iff.1 h2) (i + 1) hi
  rw [coeff_add, coeff_neg, coeff_X_pow, coeff_X_pow, ite_eq_left rfl,
    ite_eq_right (fun h => hij (Nat.succ_injective h)), add_zero] at h3
  exact one_ne_zero (neg_eq_zero.1 h3)

/-- The value of `δ_d` at `a`. -/
noncomputable def ind {k : ℕ} (d a : GamK p k) : ZMod p := (dl d a).toAdd

theorem ind_self {k : ℕ} (d : GamK p k) : ind d d = 1 := by
  classical
  rw [ind, dl, Pi.mulSingle_eq_same]; rfl

theorem ind_ne {k : ℕ} {d a : GamK p k} (h : a ≠ d) : ind d a = 0 := by
  classical
  rw [ind, dl, Pi.mulSingle_eq_of_ne h]; rfl

theorem ind_mul {k : ℕ} (g d a : GamK p k) : ind d (g⁻¹ * a) = ind (g * d) a := by
  exact congrArg Multiplicative.toAdd (congrFun (act_dl g d) a)

theorem coefY_nu {k : ℕ} [TopologicalSpace (WG p k)] [DiscreteTopology (WG p k)]
    {b : EE p →ₜ* WG p k} (hb : ∀ g, b (je p g) = del k g) (d : GamK p k) (g : JJ p) (u : HH p)
    (n : YY p) (hn : (n : EE p) = je p (nu u)) :
    (coefY hb d).1 (conjY (je p g) n) =
      ind (qk k (al p g)) d - ind (qk k (al p g * jH p u)) d := by
  rw [coefY_conj, coefY_apply, hn, hb, del_nu, SemidirectProduct.left_inl, Pi.mul_apply,
    Pi.inv_apply, toAdd_mul, toAdd_inv, ← sub_eq_add_neg]
  change ind _ _ - ind _ _ = _
  rw [ind_mul, ind_mul, mul_one, map_mul]

/-- The eigenvector `χ_d + ε χ_{ρd}`. -/
theorem coefY_eigen {k : ℕ} [TopologicalSpace (WG p k)] [DiscreteTopology (WG p k)]
    {b : EE p →ₜ* WG p k} (hb : ∀ g, b (je p g) = del k g) {ε : ZMod p} (hε : ε * ε = 1)
    (d : GamK p k) (z : YY p) :
    (coefY hb d + ε • coefY hb (qk k (jH p rhoH) * d)).1 (conjY (je p rhoJ) z) =
      ε * (coefY hb d + ε • coefY hb (qk k (jH p rhoH) * d)).1 z := by
  have hr : qk k (jH p rhoH) * qk k (jH p rhoH) = (1 : GamK p k) := by
    rw [← map_mul, ← map_mul, rhoH_mul_self, map_one, map_one]
  have hri := inv_eq_of_mul_eq_one_right hr
  have h1 : ∀ w, (coefY hb d + ε • coefY hb (qk k (jH p rhoH) * d)).1 w =
      (coefY hb d).1 w + ε * (coefY hb (qk k (jH p rhoH) * d)).1 w := fun _ => rfl
  rw [h1, h1, coefY_conj, coefY_conj, rhoJ, al_io_zero, hri, ← mul_assoc (qk k _), hr, one_mul,
    mul_add, ← mul_assoc, hε, one_mul, add_comm]

/-- The evaluation of the eigenvectors. -/
theorem coefY_eval {k : ℕ} (hk : 1 ≤ k) (h2 : p ≠ 2) [TopologicalSpace (WG p k)]
    [DiscreteTopology (WG p k)] {b : EE p →ₜ* WG p k} (hb : ∀ g, b (je p g) = del k g) (ε : ZMod p)
    {a : GamL p} (ha : a ∈ cong p 1) {g : JJ p} (hg : al p g ∈ cong p 1) (n : YY p)
    (hn : (n : EE p) = je p (nu x3)) :
    (coefY hb (qk k a) + ε • coefY hb (qk k (jH p rhoH) * qk k a)).1 (conjY (je p g) n) =
      ind (qk k (al p g)) (qk k a) := by
  have e1 : (qk k a : GamK p k) ≠ qk k (al p g * jH p x3) := by
    have := ne_of_jH (k := k) hk (Ne.symm x3_ne_one) ha hg
    rwa [map_one, mul_one] at this
  have hrd : qk k (jH p rhoH) * qk k a = qk k ((jH p rhoH * a * (jH p rhoH)⁻¹) * jH p rhoH) := by
    rw [inv_mul_cancel_right, map_mul]
  have hc : jH p rhoH * a * (jH p rhoH)⁻¹ ∈ cong p 1 :=
    (inferInstance : (cong p 1).Normal).conj_mem _ ha _
  have e2 : qk k (jH p rhoH) * qk k a ≠ (qk k (al p g) : GamK p k) := by
    have := ne_of_jH (k := k) hk (rhoH_ne_one h2) hc hg
    rw [map_one, mul_one] at this; rwa [hrd]
  have e3 : qk k (jH p rhoH) * qk k a ≠ (qk k (al p g * jH p x3) : GamK p k) := by
    rw [hrd]; exact ne_of_jH (k := k) hk (Ne.symm x3_ne_rhoH) hc hg
  have h1 : ∀ w, (coefY hb (qk k a) + ε • coefY hb (qk k (jH p rhoH) * qk k a)).1 w =
      (coefY hb (qk k a)).1 w + ε * (coefY hb (qk k (jH p rhoH) * qk k a)).1 w := fun _ => rfl
  rw [h1, coefY_nu hb _ _ x3 n hn, coefY_nu hb _ _ x3 n hn, ind_ne e1, ind_ne e2, ind_ne e3,
    sub_zero, sub_zero, mul_zero, add_zero]

theorem exists_coe_eq {g : JJ p} (hg : g ∈ N0J p) : ∃ n : YY p, (n : EE p) = je p g :=
  ⟨⟨je p g, Y0_le p (je_mem_Y0 hg)⟩, rfl⟩

theorem exists_eigenvectors {k : ℕ} (hk : 1 ≤ k) (h2 : p ≠ 2) [TopologicalSpace (WG p k)]
    [DiscreteTopology (WG p k)] {ε : ZMod p} (hε : ε * ε = 1) {M : ℕ}
    (a : Fin M → GamL p) (ha : ∀ i, a i ∈ cong p 1)
    (hinj : ∀ i j, (qk k (a i) : GamK p k) = qk k (a j) → i = j) :
    ∃ (χ : Fin M → CHom (YY p) (ZMod p)) (y : Fin M → YY p), (∀ j, (y j : EE p) ∈ Y0 p) ∧
      (∀ i z, (χ i).1 (conjY (je p rhoJ) z) = ε * (χ i).1 z) ∧
      ∀ i j, (χ i).1 (y j) = if i = j then 1 else 0 := by
  obtain ⟨b, hb⟩ := exists_del_extension (p := p) hk
  choose g hg using fun i => al_surjective (p := p) (a i)
  obtain ⟨n, hn⟩ := exists_coe_eq (nu_mem (p := p) x3)
  refine ⟨fun i => coefY hb (qk k (a i)) + ε • coefY hb (qk k (jH p rhoH) * qk k (a i)),
    fun i => conjY (je p (g i)) n, fun j => ?_,
    fun i z => coefY_eigen hb hε (qk k (a i)) z, fun i j => ?_⟩
  · rw [conjY_coe, hn]
    exact (inferInstance : (Y0 p).Normal).conj_mem _ (je_mem_Y0 (nu_mem (p := p) x3)) _
  · have h1 : al p (g j) ∈ cong p 1 := by rw [hg j]; exact ha j
    refine (coefY_eval hk h2 hb ε (ha i) h1 n hn).trans ?_
    rw [hg j]
    by_cases hij : i = j
    · rw [hij, ite_eq_left rfl, ind_self]
    · rw [ite_eq_right hij, ind_ne fun h => hij (hinj i j h)]

/-- **Lemma 4** for the dual spaces: for `ε = ±1` there are arbitrarily many homomorphisms
`χ : Y → ℤ/p` with `χ(ρ y ρ⁻¹) = ε χ(y)` that are linearly independent on `Y₀`. -/
theorem lemma4_dual (h2 : p ≠ 2) {ε : ZMod p} (hε : ε * ε = 1) (M : ℕ) :
    ∃ (χ : Fin M → CHom (YY p) (ZMod p)) (y : Fin M → YY p), (∀ j, (y j : EE p) ∈ Y0 p) ∧
      (∀ i z, (χ i).1 (conjY (je p rhoJ) z) = ε * (χ i).1 z) ∧
      ∀ i j, (χ i).1 (y j) = if i = j then 1 else 0 :=
  let _ : TopologicalSpace (WG p (M + 2)) := ⊥
  have : DiscreteTopology (WG p (M + 2)) := ⟨rfl⟩
  exists_eigenvectors (k := M + 2) (Nat.le_add_left 1 (M + 1)) h2 hε (fun i => da i)
    (fun i => da_mem i) fun i _ h => Fin.ext (da_inj (k := M + 2)
      (Nat.add_lt_add_right (i.2.trans (Nat.lt_succ_self M)) 1) (QuotientGroup.eq.1 h))

/-! ### The spaces `V₀⁺` and `V⁻` -/

variable (p)

/-- The Frattini subgroup `Φ(Y)`: the closed subgroup generated by all `p`-th powers and
commutators. -/
noncomputable def PhiY : Subgroup (YY p) :=
  (Subgroup.closure ({z | ∃ y : YY p, z = y ^ p} ∪ {z | ∃ a b : YY p, z = a * b * a⁻¹ * b⁻¹})).topologicalClosure

instance : (PhiY p).Normal := by
  have h1 : (Subgroup.closure ({z | ∃ y : YY p, z = y ^ p} ∪
      {z | ∃ a b : YY p, z = a * b * a⁻¹ * b⁻¹})).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have h2 := (Subgroup.closure ({z | ∃ y : YY p, z = y ^ p} ∪
      {z | ∃ a b : YY p, z = a * b * a⁻¹ * b⁻¹})).mul_mem (Subgroup.subset_closure
        (Or.inr ⟨g, n, rfl⟩)) hn
    rwa [inv_mul_cancel_right] at h2
  exact Subgroup.is_normal_topologicalClosure _

/-- The group `V = Y / Φ(Y)`, written multiplicatively. -/
abbrev VV : Type := YY p ⧸ PhiY p

variable {p}

theorem chom_eq_zero (χ : CHom (YY p) (ZMod p)) {y : YY p} (hy : y ∈ PhiY p) : χ.1 y = 0 := by
  have h1 : PhiY p ≤ (CHom.toHom χ).toMonoidHom.ker := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      ((isClosed_discrete ({1} : Set (Multiplicative (ZMod p)))).preimage
        (CHom.toHom χ).continuous_toFun)
    rintro _ (⟨z, rfl⟩ | ⟨a, b, rfl⟩)
    · change CHom.toHom χ (z ^ p) = 1
      rw [map_pow]; exact ofAdd_pow_p _
    · change CHom.toHom χ (a * b * a⁻¹ * b⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm, mul_inv_cancel_right,
        mul_inv_cancel]
  exact congrArg Multiplicative.toAdd (h1 hy)

/-- The action of `ρ` on `V`. -/
noncomputable def rhoV : VV p →* VV p :=
  QuotientGroup.map _ _ (conjY (je p rhoJ)).toMonoidHom (by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      ((Subgroup.isClosed_topologicalClosure _).preimage (conjY (je p rhoJ)).continuous_toFun)
    rintro _ (⟨z, rfl⟩ | ⟨a, b, rfl⟩)
    · refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inl ⟨conjY (je p rhoJ) z, ?_⟩))
      exact map_pow (conjY (je p rhoJ)) z p
    · refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
        (Or.inr ⟨conjY (je p rhoJ) a, conjY (je p rhoJ) b, ?_⟩))
      simp only [map_mul, map_inv]; rfl)

/-- The set `V₀^ε` of all images `v` in `V` of elements of `Y₀` with `ρ v ρ⁻¹ = v^ε`. -/
def V0eig (p : ℕ) [Fact p.Prime] (ε : ℤ) : Set (VV p) :=
  {v | (∃ y : YY p, (y : EE p) ∈ Y0 p ∧ (y : VV p) = v) ∧ rhoV v = v ^ ε}

/-- The set `V⁻`. -/
def Vminus (p : ℕ) [Fact p.Prime] : Set (VV p) := {v | rhoV v = v⁻¹}

theorem rhoJ_mul_self : (rhoJ : JJ p) * rhoJ = 1 := by
  rw [rhoJ, ← map_mul, rhoH_mul_self, map_one]

theorem conjY_rho_rho (y : YY p) : conjY (je p rhoJ) (conjY (je p rhoJ) y) = y := by
  have h1 : je p rhoJ * je p rhoJ = 1 := by rw [← map_mul, rhoJ_mul_self, map_one]
  have h2 := inv_eq_of_mul_eq_one_right h1
  refine Subtype.ext ?_
  rw [conjY_coe, conjY_coe, h2, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]

theorem vv_comm (a b : VV p) : a * b = b * a := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective b
  rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_one]
  exact (QuotientGroup.eq_one_iff _).2
    (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr ⟨y, z, rfl⟩)))

theorem infinite_V0eig (h2 : p ≠ 2) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : (V0eig p ε).Infinite := by
  have hε' : ((ε : ℤ) : ZMod p) * (ε : ZMod p) = 1 := by rcases hε with rfl | rfl <;> simp
  have hε2 : (2 : ZMod p) ≠ 0 := by
    have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.1.two_le h2.symm⟩
    exact fun h => ZMod.neg_one_ne_one (n := p) (by linear_combination -h)
  intro hfin
  have := hfin.to_subtype
  obtain ⟨χ, y, hy, h3, h4⟩ := lemma4_dual (p := p) h2 hε' (Nat.card (V0eig p ε) + 1)
  let z : Fin (Nat.card (V0eig p ε) + 1) → YY p := fun j => y j * conjY (je p rhoJ) (y j) ^ ε
  have hz0 : ∀ j, (z j : EE p) ∈ Y0 p := fun j =>
    mul_mem (hy j) (zpow_mem ((inferInstance : (Y0 p).Normal).conj_mem _ (hy j) _) _)
  have hz : ∀ j, (z j : VV p) ∈ V0eig p ε := fun j => by
    refine ⟨⟨z j, hz0 j, rfl⟩, ?_⟩
    have h5 : rhoV (z j : VV p) = ((conjY (je p rhoJ) (y j) * y j ^ ε : YY p) : VV p) := by
      change ((conjY (je p rhoJ) (z j) : YY p) : VV p) = _
      simp only [z, map_mul, map_zpow, conjY_rho_rho]
    rw [h5]
    rcases hε with rfl | rfl
    · simp only [z, zpow_one, QuotientGroup.mk_mul]; exact vv_comm _ _
    · simp only [z, zpow_neg_one, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev, inv_inv]
  have hval : ∀ i j, (χ i).1 (z j) = if i = j then 2 else 0 := fun i j => by
    have h6 : ∀ w : YY p, (χ i).1 (w ^ ε) = ε * (χ i).1 w := fun w => by
      rcases hε with rfl | rfl
      · simp
      · rw [zpow_neg_one, CHom.map_inv]; simp
    rw [CHom.map_mul, h6, h3, h4, ← mul_assoc, hε', one_mul]
    split_ifs
    · norm_num
    · rw [add_zero]
  have hinj : Function.Injective fun j => (⟨(z j : VV p), hz j⟩ : V0eig p ε) := fun i j h => by
    by_contra hij
    have h7 : (z i : VV p) = z j := congrArg Subtype.val h
    have h8 := chom_eq_zero (χ i) (QuotientGroup.eq.1 h7)
    rw [CHom.map_mul, CHom.map_inv, hval, hval, ite_eq_left rfl, ite_eq_right hij, add_zero,
      neg_eq_zero] at h8
    exact hε2 h8
  have h9 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at h9
  exact absurd h9 (Nat.not_succ_le_self _)

/-- **Lemma 4.** The groups `V₀⁺` and `V⁻` are infinite. -/
theorem lemma4 (h2 : p ≠ 2) : (V0eig p 1).Infinite ∧ (Vminus p).Infinite :=
  ⟨infinite_V0eig h2 (Or.inl rfl), (infinite_V0eig h2 (Or.inr rfl)).mono fun v hv => by
    have := hv.2; rwa [zpow_neg_one] at this⟩

end InnerAutomorphismsNotClosed
