import Conjectures.MinimalSpanningForests.Group
import Mathlib.GroupTheory.PushoutI

/-!
# The amalgam

The group `Gam B` is the amalgam of `A = F₂ × ⟨z⟩ × B` and the modular group `Λ` in which `z` is
identified with `γ`.
-/

namespace MinimalSpanningForests

open Monoid

variable {B : Type} [Group B]

/-- The group `A = F₂ × ⟨z⟩ × B`. -/
abbrev AA (B : Type) [Group B] := F2 × Multiplicative ℤ × B

/-- The generator `z`, as an element of `A`. -/
def zA : AA B := (1, Multiplicative.ofAdd 1, 1)

section Lift

variable {K : Type*} [Group K] (f : AA B →* K) (h : Lam →* K) (hfh : f zA = h gm)

include hfh

lemma commute_zpow (g : F2) (b : B) (k : ℤ) : Commute (h (gm ^ k)) (f (g, 1, b)) := by
  rw [map_zpow, ← hfh]
  refine Commute.zpow_left ?_ k
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul]
  congr 1
  simp [zA]

lemma conj_eq {x y : Lam} (hxy : cu x = cu y) (g : F2) (b : B) :
    h x * f (g, 1, b) * (h x)⁻¹ = h y * f (g, 1, b) * (h y)⁻¹ := by
  obtain ⟨k, rfl⟩ := cu_eq.1 hxy
  have := commute_zpow f h hfh g b k
  rw [map_mul, mul_assoc (h x) (h (gm ^ k)), this.eq]; group

omit hfh in
/-- The homomorphism on the free product of the conjugates of `F₂ × B`. -/
noncomputable def liftN : Nor B →* K := CoprodI.lift fun y : Cusp ↦
  ((MulAut.conj (h y.out)).toMonoidHom.comp f).comp
    ((MonoidHom.id F2).prodMap (MonoidHom.inr (Multiplicative ℤ) B))

lemma liftN_ltr (x : Lam) (g : F2) (b : B) :
    liftN f h (ltr (cu x) (g, b)) = h x * f (g, 1, b) * (h x)⁻¹ := by
  rw [liftN]
  rw [show ltr (cu x) (g, b) = CoprodI.of (M := fun _ : Cusp ↦ F2 × B) (i := cu x) (g, b) from rfl,
    CoprodI.lift_of]
  change h (cu x).out * f (g, 1, b) * (h (cu x).out)⁻¹ = _
  exact conj_eq f h hfh (Quotient.out_eq' (cu x)) g b

/-- **The universal property of the amalgam.** Homomorphisms on `A` and on `Λ` that agree on
`z = γ` extend to a unique homomorphism on `Γ`. -/
theorem existsUnique_lift : ∃! F : Gam B →* K,
    (∀ g n b, F (av g n b) = f (g, Multiplicative.ofAdd n, b)) ∧
      ∀ x, F (SemidirectProduct.inr x) = h x := by
  have hact : ∀ x, (liftN f h).comp (act B x).toMonoidHom =
      (MulAut.conj (h x)).toMonoidHom.comp (liftN f h) := by
    intro x
    refine CoprodI.ext_hom _ _ fun y ↦ MonoidHom.ext fun ⟨g, b⟩ ↦ ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
    change liftN f h (act B x (ltr (cu u) (g, b))) = h x * liftN f h (ltr (cu u) (g, b)) * (h x)⁻¹
    rw [act_ltr, smul_cu, liftN_ltr f h hfh, liftN_ltr f h hfh, map_mul]; group
  refine ⟨SemidirectProduct.lift (liftN f h) h hact, ⟨fun g n b ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · change liftN f h (ltr (cu 1) (g, b)) * h (gm ^ n) = _
    rw [liftN_ltr f h hfh, map_one, one_mul, inv_one, mul_one, map_zpow, ← hfh, ← map_zpow,
      ← map_mul]
    congr 1
    refine Prod.ext (by simp [zA]) (Prod.ext ?_ (by simp [zA]))
    change 1 * (Multiplicative.ofAdd (1 : ℤ)) ^ n = _
    rw [one_mul, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  · exact SemidirectProduct.lift_inr _ _ _ x
  · rintro F ⟨h1, h2⟩
    refine SemidirectProduct.hom_ext ?_ (MonoidHom.ext fun x ↦ (h2 x).trans
      (SemidirectProduct.lift_inr (liftN f h) h hact x).symm)
    refine CoprodI.ext_hom _ _ fun y ↦ MonoidHom.ext fun ⟨g, b⟩ ↦ ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
    have e : (SemidirectProduct.inl (ltr (cu u) (g, b)) : Gam B) =
        SemidirectProduct.inr u * av g 0 b * (SemidirectProduct.inr u)⁻¹ := by
      rw [← map_inv]
      refine SemidirectProduct.ext ?_ ?_
      · rw [SemidirectProduct.mul_left, SemidirectProduct.left_inr, map_one, mul_one, mul_av_left,
          SemidirectProduct.left_inr, one_mul]; rfl
      · change 1 = u * gm ^ (0 : ℤ) * u⁻¹
        rw [zpow_zero, mul_one, mul_inv_cancel]
    change F (SemidirectProduct.inl (ltr (cu u) (g, b))) =
      SemidirectProduct.lift _ _ hact (SemidirectProduct.inl (ltr (cu u) (g, b)))
    rw [SemidirectProduct.lift_inl, liftN_ltr f h hfh, e, map_mul, map_mul, map_inv, h1, h2]; rfl

end Lift

/-! ## The isomorphism with the amalgam -/

/-- The factors of the amalgam: `A` (for `false`) and `Λ` (for `true`). -/
abbrev Fct (B : Type) [Group B] : Bool → Type
  | false => AA B
  | true => Lam

instance : ∀ i, Group (Fct B i)
  | false => inferInstanceAs (Group (AA B))
  | true => inferInstanceAs (Group Lam)

/-- The inclusions of the infinite cyclic group `C` with the images `⟨z⟩` and `⟨γ⟩`. -/
def incl (B : Type) [Group B] : ∀ i, Multiplicative ℤ →* Fct B i
  | false => zpowersHom (AA B) zA
  | true => zpowersHom Lam gm

/-- The homomorphism from the amalgam to `Γ`. -/
noncomputable def ofAmalgam (B : Type) [Group B] : PushoutI (incl B) →* Gam B :=
  PushoutI.lift (fun
    | false => aHom B
    | true => SemidirectProduct.inr) (zpowersHom (Gam B) (SemidirectProduct.inr gm)) (by
    rintro (_ | _) <;> refine MonoidHom.ext_mint ?_
    · change aHom B (zpowersHom (AA B) zA (Multiplicative.ofAdd 1)) = _
      rw [zpowersHom_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, zpow_one]
      change av 1 1 1 = SemidirectProduct.inr gm
      refine SemidirectProduct.ext ?_ (zpow_one _)
      change ltr (cu 1) 1 = _
      rw [map_one]; rfl
    · change SemidirectProduct.inr (zpowersHom Lam gm (Multiplicative.ofAdd 1)) = _
      rw [zpowersHom_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, zpow_one])

/-- **The group `Γ` is the amalgam** of `A` and `Λ` in which `z` is identified with `γ`. -/
theorem ofAmalgam_bijective (B : Type) [Group B] : Function.Bijective (ofAmalgam B) := by
  let f : AA B →* PushoutI (incl B) := PushoutI.of (G := Fct B) false
  let h : Lam →* PushoutI (incl B) := PushoutI.of (G := Fct B) true
  have hfh : f zA = h gm := by
    have h1 := PushoutI.of_apply_eq_base (incl B) false (Multiplicative.ofAdd 1)
    have h2 := PushoutI.of_apply_eq_base (incl B) true (Multiplicative.ofAdd 1)
    have e1 : incl B false (Multiplicative.ofAdd 1) = (zA : AA B) := zpow_one _
    have e2 : incl B true (Multiplicative.ofAdd 1) = gm := (zpow_one gm : gm ^ (1 : ℤ) = gm)
    rw [e1] at h1
    rw [e2] at h2
    exact h1.trans h2.symm
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := existsUnique_lift f h hfh
  have e1 : F.comp (ofAmalgam B) = MonoidHom.id _ := by
    refine PushoutI.hom_ext_nonempty ?_
    rintro (_ | _) <;> refine MonoidHom.ext fun a ↦ ?_
    · refine (congrArg F (PushoutI.lift_of _ _ _ _)).trans ?_
      exact h1 a.1 (Multiplicative.toAdd a.2.1) a.2.2
    · refine (congrArg F (PushoutI.lift_of _ _ _ _)).trans ?_
      exact h2 a
  have e2 : (ofAmalgam B).comp F = MonoidHom.id _ := by
    obtain ⟨G, -, hG⟩ := existsUnique_lift (aHom B) (SemidirectProduct.inr : Lam →* Gam B) (by
      refine SemidirectProduct.ext ?_ (zpow_one _)
      change ltr (cu 1) 1 = _
      rw [map_one]; rfl)
    refine (hG _ ⟨fun g n b ↦ ?_, fun x ↦ ?_⟩).trans (hG _ ⟨fun g n b ↦ rfl, fun x ↦ rfl⟩).symm
    · refine (congrArg (ofAmalgam B) (h1 g n b)).trans ?_
      exact PushoutI.lift_of _ _ _ _
    · refine (congrArg (ofAmalgam B) (h2 x)).trans ?_
      exact PushoutI.lift_of _ _ _ _
  exact ⟨fun a b hab ↦ by
    have := congrArg F hab
    rwa [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, e1] at this, fun a ↦
    ⟨F a, DFunLike.congr_fun e2 a⟩⟩

end MinimalSpanningForests
