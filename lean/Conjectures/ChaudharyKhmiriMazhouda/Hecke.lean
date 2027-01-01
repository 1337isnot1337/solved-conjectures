import Conjectures.ChaudharyKhmiriMazhouda.Ideles
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The twist as a unitary character of the idele class group

A unitary Hecke character of `ℚ` is a continuous homomorphism from the idele class group to the
circle. These are the automorphic representations of `GL₁` in the class of the conjecture. The
homomorphism `ideleHom` is continuous, so it defines such a character, `twistCharacter`. Its
components at the places of `ℚ` are the local characters of `LocalCharacters.lean`.
-/

namespace ChaudharyKhmiriMazhouda

open NumberField IsDedekindDomain Filter Topology Rat.HeightOneSpectrum

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- Unitary Hecke characters of `ℚ`: unitary characters of the idele class group. -/
abbrev HeckeCharacter := ContinuousMonoidHom (IdeleClassGroup (𝓞 ℚ) ℚ) Circle

/-- The component at `p` of a Hecke character. -/
noncomputable def HeckeCharacter.padicComponent (ψ : HeckeCharacter) (p : Nat.Primes) :
    ℚ_[p]ˣ →* Circle :=
  (ψ : IdeleClassGroup (𝓞 ℚ) ℚ →* Circle).comp ((QuotientGroup.mk' _).comp (padicIdele p))

/-- The component at infinity of a Hecke character. -/
noncomputable def HeckeCharacter.realComponent (ψ : HeckeCharacter) : ℝˣ →* Circle :=
  (ψ : IdeleClassGroup (𝓞 ℚ) ℚ →* Circle).comp ((QuotientGroup.mk' _).comp realIdele)

/-! ### Continuity -/

lemma continuous_coord (p : Nat.Primes) : Continuous fun x : Ideles => (coordHom p x : ℚ_[p]) := by
  have h1 : Continuous fun x : AdeleRing (𝓞 ℚ) ℚ => x.2 (place p) :=
    (RestrictedProduct.continuous_eval (place p)).comp continuous_snd
  exact (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.continuous.comp (h1.comp Units.continuous_val)

lemma continuous_realCoord : Continuous realCoord := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  all_goals
    have h1 : Continuous fun x : AdeleRing (𝓞 ℚ) ℚ =>
        InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
          (x.1 Rat.infinitePlace) :=
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
        Rat.isReal_infinitePlace).continuous.comp ((continuous_apply _).comp continuous_fst)
  · exact h1.comp Units.continuous_val
  · exact (h1.comp Units.continuous_val).comp continuous_inv

lemma isOpen_integral :
    IsOpen {x : AdeleRing (𝓞 ℚ) ℚ | ∀ v, x.2 v ∈ v.adicCompletionIntegers ℚ} := by
  have h := RestrictedProduct.isOpen_forall_mem
    (R := fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ)
    (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))
    (fun v => Valued.isOpen_valuationSubring _)
  exact h.preimage continuous_snd

lemma continuous_ideleHom : Continuous ideleHom := by
  refine continuous_of_continuousAt_one _ ?_
  have h1 : ContinuousAt (fun x => realPart (realCoord x)) 1 :=
    (continuous_realPart.comp continuous_realCoord).continuousAt
  refine h1.congr ?_
  have h2 : ∀ᶠ x : Ideles in 𝓝 1, ∀ v, (x : AdeleRing (𝓞 ℚ) ℚ).2 v ∈
      v.adicCompletionIntegers ℚ :=
    (isOpen_integral.preimage Units.continuous_val).mem_nhds fun v => one_mem _
  have h3 : ∀ᶠ x : Ideles in 𝓝 1, ∀ v, ((x⁻¹ : Ideles) : AdeleRing (𝓞 ℚ) ℚ).2 v ∈
      v.adicCompletionIntegers ℚ := by
    have := (continuous_inv (G := Ideles)).tendsto 1
    rw [inv_one] at this
    exact this.eventually h2
  have h4 : ∀ᶠ x : Ideles in 𝓝 1, ‖(coordHom three x : ℚ_[three]) - 1‖ < 1 := by
    have h5 : Continuous fun x : Ideles => ‖(coordHom three x : ℚ_[three]) - 1‖ :=
      ((continuous_coord three).sub continuous_const).norm
    exact h5.continuousAt.eventually_lt_const (by simp)
  filter_upwards [h2, h3, h4] with x hx hx' hx3
  rw [ideleHom_apply, finprod_eq_one_of_forall_eq_one, mul_one]
  intro p
  by_cases hp : p = three
  · subst hp; exact localPart_near hx3
  · exact localPart_unit (fun h => hp (Subtype.ext h)) (norm_coordHom (hx _) (hx' _))

/-- The unitary Hecke character `π₈`, the twist of the quadratic character modulo three by the
idele norm to the power `8i`. -/
noncomputable def twistCharacter : HeckeCharacter where
  toMonoidHom := QuotientGroup.lift _ ideleHom (by
    rintro _ ⟨x, rfl⟩; exact ideleHom_principal x)
  continuous_toFun := continuous_ideleHom.quotient_lift _

/-! ### Local components -/

lemma coordHom_padicIdele (p : Nat.Primes) (x : ℚ_[p]ˣ) : coordHom p (padicIdele p x) = x := by
  apply Units.ext
  rw [coordHom_apply]
  have h : ((padicIdele p x : AdeleRing (𝓞 ℚ) ℚ).2 (place p)) =
      Padic.adicCompletionEquiv (𝓞 ℚ) p (x : ℚ_[p]) := by
    classical exact RestrictedProduct.mulSingle_eq_same _ _ _
  rw [h, ContinuousAlgEquiv.symm_apply_apply]

lemma coordHom_padicIdele_ne {p q : Nat.Primes} (h : q ≠ p) (x : ℚ_[p]ˣ) :
    coordHom q (padicIdele p x) = 1 := by
  apply Units.ext
  rw [coordHom_apply]
  have h1 : ((padicIdele p x : AdeleRing (𝓞 ℚ) ℚ).2 (place q)) = 1 := by
    classical
    exact RestrictedProduct.mulSingle_eq_of_ne _ _ ((primesEquiv (R := 𝓞 ℚ)).symm.injective.ne h)
  rw [h1, map_one]; rfl

/-- The component of `π₈` at a prime. -/
theorem twist_padicComponent (p : Nat.Primes) :
    twistCharacter.padicComponent p = localPart p := by
  ext1 x
  change ideleHom (padicIdele p x) = _
  have h1 : realCoord (padicIdele p x) = 1 := Units.ext (by
    rw [realCoord_apply]
    exact map_one (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace))
  rw [ideleHom_apply, h1, map_one, one_mul, finprod_eq_single _ p, coordHom_padicIdele]
  intro q hq
  rw [coordHom_padicIdele_ne hq, map_one]

/-- The component of `π₈` at infinity. -/
theorem twist_realComponent : twistCharacter.realComponent = realPart := by
  ext1 x
  change ideleHom (realIdele x) = _
  have h1 : realCoord (realIdele x) = x := by
    apply Units.ext
    have h2 : ((realIdele x : AdeleRing (𝓞 ℚ) ℚ).1 Rat.infinitePlace) =
        (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm x := by
      exact @Pi.mulSingle_eq_same _ _ _ (Classical.decEq _) _ _
    rw [realCoord_apply, h2]
    exact (InfinitePlace.Completion.ringEquivRealOfIsReal
      Rat.isReal_infinitePlace).apply_symm_apply x
  have h3 : ∀ p, coordHom p (realIdele x) = 1 := fun p => Units.ext (by
    rw [coordHom_apply]; exact map_one _)
  rw [ideleHom_apply, h1]
  simp [h3]

end ChaudharyKhmiriMazhouda
