import Conjectures.ChaudharyKhmiriMazhouda.LocalCharacters
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# A homomorphism on the ideles of `ℚ`

The product of the local characters of `LocalCharacters.lean` is a homomorphism `ideleHom` on the
ideles of `ℚ`. It is trivial on the principal ideles.
-/

namespace ChaudharyKhmiriMazhouda

open NumberField IsDedekindDomain Filter Topology Rat.HeightOneSpectrum

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- The ideles of `ℚ`. -/
abbrev Ideles := IdeleGroup (𝓞 ℚ) ℚ

/-- The finite place of `ℚ` belonging to the prime `p`. -/
noncomputable abbrev place (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  (primesEquiv (R := 𝓞 ℚ)).symm p

/-- The inclusion of `ℚ_pˣ` into the ideles. -/
noncomputable def padicIdele (p : Nat.Primes) : ℚ_[p]ˣ →* Ideles :=
  (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ (place p)).comp
    (Units.map (Padic.adicCompletionEquiv (𝓞 ℚ) p : ℚ_[p] →* (place p).adicCompletion ℚ))

/-- The inclusion of `ℝˣ` into the ideles. -/
noncomputable def realIdele : ℝˣ →* Ideles :=
  (IdeleGroup.ofCompletion (𝓞 ℚ) ℚ Rat.infinitePlace).comp
    (Units.map ((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm :
      ℝ →* Rat.infinitePlace.Completion))

/-! ### Coordinates of an idele -/

/-- The coordinate at `p`. -/
noncomputable def coordHom (p : Nat.Primes) : Ideles →* ℚ_[p]ˣ :=
  Units.map (((Padic.adicCompletionEquiv (𝓞 ℚ) p).symm : (place p).adicCompletion ℚ →* ℚ_[p]).comp
    { toFun := fun x : AdeleRing (𝓞 ℚ) ℚ => x.2 (place p)
      map_one' := rfl
      map_mul' := fun _ _ => rfl })

lemma coordHom_apply (p : Nat.Primes) (x : Ideles) : (coordHom p x : ℚ_[p]) =
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm ((x : AdeleRing (𝓞 ℚ) ℚ).2 (place p)) := rfl

/-- The coordinate at infinity. -/
noncomputable def realCoord : Ideles →* ℝˣ :=
  Units.map (((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace) :
    Rat.infinitePlace.Completion →* ℝ).comp
    { toFun := fun x : AdeleRing (𝓞 ℚ) ℚ => x.1 Rat.infinitePlace
      map_one' := rfl
      map_mul' := fun _ _ => rfl })

lemma realCoord_apply (x : Ideles) : (realCoord x : ℝ) =
    InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
      ((x : AdeleRing (𝓞 ℚ) ℚ).1 Rat.infinitePlace) := rfl

lemma norm_coord_le {p : Nat.Primes} {y : (place p).adicCompletion ℚ}
    (hy : y ∈ (place p).adicCompletionIntegers ℚ) :
    ‖(Padic.adicCompletionEquiv (𝓞 ℚ) p).symm y‖ ≤ 1 := by
  have h := PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) p ⟨y, hy⟩
  rw [← h]
  exact PadicInt.norm_le_one _

lemma norm_coordHom {p : Nat.Primes} {x : Ideles}
    (h : ((x : AdeleRing (𝓞 ℚ) ℚ).2 (place p)) ∈ (place p).adicCompletionIntegers ℚ)
    (h' : (((x⁻¹ : Ideles) : AdeleRing (𝓞 ℚ) ℚ).2 (place p)) ∈
      (place p).adicCompletionIntegers ℚ) : ‖(coordHom p x : ℚ_[p])‖ = 1 := by
  have h1 : ‖(coordHom p x : ℚ_[p])‖ ≤ 1 := by
    rw [coordHom_apply]; exact norm_coord_le h
  have h2 : ‖(coordHom p x⁻¹ : ℚ_[p])‖ ≤ 1 := by
    rw [coordHom_apply]; exact norm_coord_le h'
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h2
  have h3 : 0 < ‖(coordHom p x : ℚ_[p])‖ := norm_pos_iff.2 (Units.ne_zero _)
  exact le_antisymm h1 ((inv_le_one₀ h3).1 h2)

/-- The three-adic prime. -/
def three : Nat.Primes := ⟨3, Nat.prime_three⟩

lemma finite_support (x : Ideles) :
    (fun p : Nat.Primes => localPart p (coordHom p x)).HasFiniteMulSupport := by
  have h1 := ((x : AdeleRing (𝓞 ℚ) ℚ).2).cofinite_mem_adicCompletionIntegers
  have h2 := (((x⁻¹ : Ideles) : AdeleRing (𝓞 ℚ) ℚ).2).cofinite_mem_adicCompletionIntegers
  have h3 := ((primesEquiv (R := 𝓞 ℚ)).symm.injective.tendsto_cofinite.eventually (h1.and h2)).and
    (eventually_cofinite_ne three)
  refine Filter.eventually_cofinite.1 (h3.mono fun p hp => ?_)
  refine localPart_unit (fun h => hp.2 (Subtype.ext h)) (norm_coordHom hp.1.1 hp.1.2)

/-- The character on the ideles, as the product of its local components. -/
noncomputable def ideleHom : Ideles →* Circle where
  toFun x := realPart (realCoord x) * ∏ᶠ p : Nat.Primes, localPart p (coordHom p x)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    rw [finprod_mul_distrib (finite_support x) (finite_support y), mul_mul_mul_comm]

lemma ideleHom_apply (x : Ideles) : ideleHom x =
    realPart (realCoord x) * ∏ᶠ p : Nat.Primes, localPart p (coordHom p x) := rfl

/-! ### Triviality on the principal ideles -/

/-- A homomorphism on `ℚˣ` is trivial if it is trivial at `-1` and at the primes. -/
lemma hom_trivial (f : ℚˣ →* Circle) (h1 : f (-1) = 1)
    (hp : ∀ p : Nat.Primes, ∀ x : ℚˣ, (x : ℚ) = p → f x = 1) (x : ℚˣ) : f x = 1 := by
  have hn : ∀ n : ℕ, n ≠ 0 → ∀ x : ℚˣ, (x : ℚ) = n → f x = 1 := by
    intro n
    induction n using induction_on_primes with
    | zero => intro h; exact absurd rfl h
    | one => intro _ x hx; rw [show x = 1 from Units.ext (by simpa using hx), map_one]
    | prime_mul p a hpp ih =>
      intro h x hx
      have ha : a ≠ 0 := right_ne_zero_of_mul h
      have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hx' : x = Units.mk0 (p : ℚ) hp' * Units.mk0 (a : ℚ) ha' :=
        Units.ext (by rw [hx]; push_cast; rfl)
      rw [hx', map_mul, hp ⟨p, hpp⟩ _ rfl, ih ha _ rfl, mul_one]
  have hpos : ∀ x : ℚˣ, 0 < (x : ℚ) → f x = 1 := by
    intro x hx
    have hnum : 0 < (x : ℚ).num := Rat.num_pos.2 hx
    have h2 : ((x : ℚ).num.natAbs : ℚ) ≠ 0 := by
      exact_mod_cast Int.natAbs_ne_zero.2 hnum.ne'
    have h3 : ((x : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (x : ℚ).den_ne_zero
    have hx' : x = Units.mk0 _ h2 / Units.mk0 _ h3 := by
      apply Units.ext
      rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0]
      conv_lhs => rw [← Rat.num_div_den (x : ℚ)]
      congr 1
      rw [Nat.cast_natAbs, abs_of_pos hnum]
    rw [hx', map_div, hn _ (by exact_mod_cast h2) _ rfl, hn _ (by exact_mod_cast h3) _ rfl, div_one]
  rcases lt_or_gt_of_ne x.ne_zero with h | h
  · have h2 := hpos (-x) (by simpa using h)
    rw [show -x = -1 * x by simp, map_mul, h1, one_mul] at h2
    exact h2
  · exact hpos x h

/-- The principal ideles. -/
noncomputable abbrev principal : ℚˣ →* Ideles := IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ

lemma coordHom_principal (p : Nat.Primes) (x : ℚˣ) :
    (coordHom p (principal x) : ℚ_[p]) = ((x : ℚ) : ℚ_[p]) := by
  rw [coordHom_apply]
  exact (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.commutes (x : ℚ)

lemma realCoord_principal (x : ℚˣ) : (realCoord (principal x) : ℝ) = ((x : ℚ) : ℝ) := by
  exact eq_ratCast ((InfinitePlace.Completion.extensionEmbeddingOfIsReal
    Rat.isReal_infinitePlace).comp (algebraMap ℚ Rat.infinitePlace.Completion)) (x : ℚ)

lemma ideleHom_neg_one : ideleHom (principal (-1)) = 1 := by
  have h1 : realPart (realCoord (principal (-1))) = -1 := by
    rw [realPart_apply, realCoord_principal]; norm_num
  have h2 : ∀ p : Nat.Primes, p ≠ three → localPart p (coordHom p (principal (-1))) = 1 := by
    intro p hp
    refine localPart_unit (fun h => hp (Subtype.ext h)) ?_
    rw [coordHom_principal]; simp
  rw [ideleHom_apply, h1, finprod_eq_single _ three h2]
  have h3 := localPart_three_int (n := -1) (x := coordHom three (principal (-1)))
    (by rw [coordHom_principal]; simp; rfl) (by decide)
  rw [show localPart (three : ℕ) (coordHom three (principal (-1))) = _ from h3]
  simp

lemma ideleHom_prime (q : Nat.Primes) (x : ℚˣ) (hx : (x : ℚ) = q) :
    ideleHom (principal x) = 1 := by
  have hq0 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have h1 : realPart (realCoord (principal x)) = Circle.exp (8 * Real.log (q : ℕ)) := by
    rw [realPart_apply, realCoord_principal, hx, Rat.cast_natCast, ite_eq_right hq0.not_gt,
      abs_of_pos hq0, one_mul]
  have hc : ∀ p : Nat.Primes, (coordHom p (principal x) : ℚ_[p]) = ((q : ℕ) : ℚ_[p]) := by
    intro p; rw [coordHom_principal, hx, Rat.cast_natCast]
  have h2 : ∀ p : Nat.Primes, p ≠ q → p ≠ three →
      localPart p (coordHom p (principal x)) = 1 := by
    intro p hp hp3
    refine localPart_unit (fun h => hp3 (Subtype.ext h)) ?_
    rw [hc, Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes p.2 q.2).2 fun h => hp (Subtype.ext h)
  have h3 : localPart q (coordHom q (principal x)) = weight q := by
    rw [← localPart_p (p := (q : ℕ))]
    exact congrArg _ (Units.ext (hc q))
  have h4 : Circle.exp (8 * Real.log (q : ℕ)) * weight q = signAt q := by
    rw [weight, mul_left_comm, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, mul_one]
  rw [ideleHom_apply, h1]
  by_cases hq : q = three
  · subst hq
    rw [finprod_eq_single _ three fun p hp => h2 p hp hp, h3, h4]
    simp [signAt, three]
  · have h5 : ∏ᶠ p : Nat.Primes, localPart p (coordHom p (principal x)) =
        ∏ p ∈ {q, three}, localPart p (coordHom p (principal x)) := by
      refine finprod_eq_prod_of_mulSupport_subset _ fun p hp => ?_
      by_contra hc
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hc
      exact hp (h2 p hc.1 hc.2)
    have h6 : ¬(3 : ℤ) ∣ ((q : ℕ) : ℤ) := by
      intro h
      exact hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq Nat.prime_three q.2).1
        (by exact_mod_cast h)).symm)
    have h7 := localPart_three_int (n := (q : ℕ)) (x := coordHom three (principal x))
      (by rw [hc]; simp; rfl) h6
    rw [h5, Finset.prod_pair hq, h3, ← mul_assoc, h4,
      show localPart (three : ℕ) (coordHom three (principal x)) = _ from h7]
    have h8 : (((q : ℕ) : ℤ) % 3 = 2) ↔ (q : ℕ) % 3 = 2 := by omega
    simp only [h8]
    exact signAt_mul_self q

lemma ideleHom_principal (x : ℚˣ) : ideleHom (principal x) = 1 :=
  hom_trivial (ideleHom.comp principal) ideleHom_neg_one ideleHom_prime x

end ChaudharyKhmiriMazhouda
