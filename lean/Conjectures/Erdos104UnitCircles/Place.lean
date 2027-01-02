import Conjectures.Erdos104UnitCircles.Extend
import Conjectures.Erdos104UnitCircles.Antipode
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Places of a field above a point of a plane curve
-/

open Polynomial

namespace Erdos104UnitCircles

universe v

/-- A place of the field `N` with values in the field `κ`. -/
structure Place (𝕜 N κ : Type*) [Field 𝕜] [Field N] [Algebra 𝕜 N] [Field κ] [Algebra 𝕜 κ] where
  ring : Subalgebra 𝕜 N
  res : ring →ₐ[𝕜] κ
  inv : ∀ x : N, x ∉ ring → ∃ h : x⁻¹ ∈ ring, res ⟨x⁻¹, h⟩ = 0

namespace Place

variable {𝕜 N κ : Type*} [Field 𝕜] [Field N] [Algebra 𝕜 N] [Field κ] [Algebra 𝕜 κ]
  (θ : Place 𝕜 N κ)

/-- The element `x` is finite with value `r`. -/
def At (x : N) (r : κ) : Prop := ∃ h : x ∈ θ.ring, θ.res ⟨x, h⟩ = r

variable {θ} {x y : N} {r s : κ}

lemma At.add (h : θ.At x r) (h' : θ.At y s) : θ.At (x + y) (r + s) := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := h'
  exact ⟨add_mem hx hy, map_add θ.res ⟨x, hx⟩ ⟨y, hy⟩⟩

lemma At.mul (h : θ.At x r) (h' : θ.At y s) : θ.At (x * y) (r * s) := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := h'
  exact ⟨mul_mem hx hy, map_mul θ.res ⟨x, hx⟩ ⟨y, hy⟩⟩

lemma At.sub (h : θ.At x r) (h' : θ.At y s) : θ.At (x - y) (r - s) := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := h'
  exact ⟨sub_mem hx hy, map_sub θ.res ⟨x, hx⟩ ⟨y, hy⟩⟩

lemma at_algebraMap (θ : Place 𝕜 N κ) (c : 𝕜) : θ.At (algebraMap 𝕜 N c) (algebraMap 𝕜 κ c) :=
  ⟨θ.ring.algebraMap_mem c, θ.res.commutes c⟩

lemma at_one (θ : Place 𝕜 N κ) : θ.At 1 1 := ⟨one_mem _, map_one θ.res⟩

lemma at_zero (θ : Place 𝕜 N κ) : θ.At 0 0 := ⟨zero_mem _, map_zero θ.res⟩

lemma At.pow (h : θ.At x r) (n : ℕ) : θ.At (x ^ n) (r ^ n) := by
  obtain ⟨hx, rfl⟩ := h
  exact ⟨pow_mem hx n, map_pow θ.res ⟨x, hx⟩ n⟩

lemma At.unique (h : θ.At x r) (h' : θ.At x s) : r = s := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

lemma At.inv (h : θ.At x r) (hr : r ≠ 0) : θ.At x⁻¹ r⁻¹ := by
  obtain ⟨hx, rfl⟩ := h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hr (map_zero θ.res)
  have h1 : x⁻¹ ∈ θ.ring := by
    by_contra hcon
    obtain ⟨h2, h3⟩ := θ.inv _ hcon
    refine hr ?_
    rw [← h3]; congr 1; exact Subtype.ext (inv_inv x).symm
  refine ⟨h1, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← map_mul, ← map_one θ.res]
  congr 1; exact Subtype.ext (inv_mul_cancel₀ hx0)

lemma At.div (h : θ.At x r) (h' : θ.At y s) (hs : s ≠ 0) : θ.At (x / y) (r / s) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul (h'.inv hs)

lemma At.eval {R : Type*} [CommRing R] {φ : R →+* N} {ψ : R →+* κ} (h : ∀ c, θ.At (φ c) (ψ c))
    (hx : θ.At x r) (p : R[X]) : θ.At (eval₂ φ x p) (eval₂ ψ r p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, eval₂_add]; exact hp.add hq
  | monomial n c => rw [eval₂_monomial, eval₂_monomial]; exact (h c).mul (hx.pow n)

lemma At.ev (hx : θ.At x r) (hy : θ.At y s) (f : 𝕜[X][X]) :
    θ.At (ev (algebraMap 𝕜 N) x y f) (Erdos104UnitCircles.ev (algebraMap 𝕜 κ) r s f) :=
  At.eval (fun p => At.eval (at_algebraMap θ) hx p) hy f

/-- A place can be composed with a homomorphism of fields. -/
def comp {κ' : Type*} [Field κ'] [Algebra 𝕜 κ'] (θ : Place 𝕜 N κ) (g : κ →ₐ[𝕜] κ') : Place 𝕜 N κ' where
  ring := θ.ring
  res := g.comp θ.res
  inv x hx := by
    obtain ⟨h, h0⟩ := θ.inv x hx
    exact ⟨h, by rw [AlgHom.comp_apply, h0, map_zero]⟩

lemma At.comp {κ' : Type*} [Field κ'] [Algebra 𝕜 κ'] (h : θ.At x r) (g : κ →ₐ[𝕜] κ') :
    (θ.comp g).At x (g r) := by
  obtain ⟨hx, rfl⟩ := h
  exact ⟨hx, rfl⟩

/-- A root of a quadratic polynomial whose leading coefficient is a unit is finite. -/
lemma exists_of_quadratic {p q u : N} {P Q U : κ} (hp : θ.At p P) (hq : θ.At q Q) (hu : θ.At u U)
    (hP : P ≠ 0) (h : p * x ^ 2 + q * x + u = 0) : ∃ r, θ.At x r ∧ P * r ^ 2 + Q * r + U = 0 := by
  by_cases h0 : x ∈ θ.ring
  · have hx : θ.At x (θ.res ⟨x, h0⟩) := ⟨h0, rfl⟩
    have h1 := ((hp.mul (hx.pow 2)).add (hq.mul hx)).add hu
    rw [h] at h1
    exact ⟨_, hx, h1.unique (at_zero θ)⟩
  · obtain ⟨h1, h2⟩ := θ.inv x h0
    have hx0 : x ≠ 0 := by rintro rfl; exact h0 (zero_mem _)
    have h3 : θ.At x⁻¹ 0 := ⟨h1, h2⟩
    have h4 := (hp.add (hq.mul h3)).add (hu.mul (h3.pow 2))
    have h5 : p + q * x⁻¹ + u * x⁻¹ ^ 2 = 0 := by
      have := congrArg (· * x⁻¹ ^ 2) h
      simp only [zero_mul] at this
      have e : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
      linear_combination this - (p * (x * x⁻¹ + 1) + q * x⁻¹) * e
    rw [h5] at h4
    have h6 := h4.unique (at_zero θ)
    exact absurd (by linear_combination h6) hP

/-- A root of a polynomial with finite coefficients and a unit as leading coefficient is finite. -/
lemma exists_of_root {P : N[X]} {Q : κ[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    (h : ∀ i, θ.At (P.coeff i) (Q.coeff i)) (hn : Q.coeff n ≠ 0) (hx : P.eval x = 0) :
    ∃ r, θ.At x r := by
  by_contra hcon
  have h0 : x ∉ θ.ring := fun h => hcon ⟨_, h, rfl⟩
  obtain ⟨h1, h2⟩ := θ.inv x h0
  have hx0 : x ≠ 0 := by rintro rfl; exact h0 (zero_mem _)
  have h3 : θ.At x⁻¹ 0 := ⟨h1, h2⟩
  have hp : ∀ m : ℕ, x ^ m * x⁻¹ ^ m = 1 := fun m => by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range_succ] at hx
  have h4 : ∀ m ≤ n, θ.At ((∑ i ∈ Finset.range m, P.coeff i * x ^ i) * (x⁻¹) ^ m) 0 := by
    intro m hm
    induction m with
    | zero => simpa using at_zero θ
    | succ m ih =>
      have h5 := ((ih (by omega)).add (h m)).mul h3
      rw [mul_zero] at h5
      convert h5 using 1
      rw [Finset.sum_range_succ, pow_succ]
      linear_combination P.coeff m * x⁻¹ * hp m
  have h5 := (h4 n le_rfl).add (h n)
  have h6 : (∑ i ∈ Finset.range n, P.coeff i * x ^ i) * (x⁻¹) ^ n + P.coeff n = 0 := by
    have := congrArg (· * (x⁻¹) ^ n) hx
    simp only [zero_mul] at this
    linear_combination this - P.coeff n * hp n
  rw [h6, zero_add] at h5
  exact hn (h5.unique (at_zero θ))

end Place

/-- A specialization of a subring of a field is centered at a valuation ring. -/
lemma exists_valuation {B N L : Type*} [CommRing B] [Field N] [Field L] (φ : B →+* N) (ψ : B →+* L)
    (hker : ∀ g, φ g = 0 → ψ g = 0) :
    ∃ V : ValuationSubring N, (∀ g, φ g ∈ V) ∧ ∀ g, ψ g = 0 → φ g ∈ V.nonunits := by
  let I : Ideal φ.range := Ideal.map φ.rangeRestrict (RingHom.ker ψ)
  have hI : ∀ g, φ.rangeRestrict g ∈ I → ψ g = 0 := by
    intro g hg
    obtain ⟨g', hg', he⟩ := (Ideal.mem_map_iff_of_surjective _ φ.rangeRestrict_surjective).mp hg
    have h1 : φ (g - g') = 0 := by
      rw [map_sub, sub_eq_zero]; exact (congrArg Subtype.val he).symm
    have h2 := hker _ h1
    rw [map_sub, (RingHom.mem_ker).mp hg', sub_zero] at h2
    exact h2
  have hI' : I ≠ ⊤ := by
    intro htop
    have h1 := hI 1 (by rw [htop]; trivial)
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI'
  exact ⟨V, fun g => hAV ⟨g, rfl⟩, fun g hg =>
    hIV ⟨φ.rangeRestrict g, Ideal.mem_map_of_mem _ hg, rfl⟩⟩

lemma residue_eq_zero {N : Type*} [Field N] {V : ValuationSubring N} {x : N} (hx : x ∈ V)
    (h : x ∈ V.nonunits) : IsLocalRing.residue V ⟨x, hx⟩ = 0 :=
  (IsLocalRing.residue_eq_zero_iff _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp h)

/-- The place of a valuation ring that contains a subfield. -/
lemma exists_place_of_valuation {𝕜 : Type*} {N : Type v} [Field 𝕜] [Field N] [Algebra 𝕜 N]
    {Λ : IntermediateField 𝕜 N} (V : ValuationSubring N) (hΛ : ∀ r : Λ, (r : N) ∈ V) :
    ∃ (κ : Type v) (_ : Field κ) (_ : Algebra 𝕜 κ) (ι : Λ →ₐ[𝕜] κ) (θ : Place 𝕜 N κ),
      (∀ r : Λ, θ.At (r : N) (ι r)) ∧ ∀ (x : N) (r : Λ), x ∈ V → x - r ∈ V.nonunits → θ.At x (ι r) := by
  let κ := IsLocalRing.ResidueField V
  let j : Λ →+* V := (algebraMap Λ N).codRestrict V.toSubring hΛ
  let ι₀ : Λ →+* κ := (IsLocalRing.residue V).comp j
  let _ : Algebra 𝕜 κ := (ι₀.comp (algebraMap 𝕜 Λ)).toAlgebra
  let ι : Λ →ₐ[𝕜] κ := { ι₀ with commutes' := fun r => rfl }
  let R : Subalgebra 𝕜 N := { V.toSubring with algebraMap_mem' := fun r => hΛ (algebraMap 𝕜 Λ r) }
  let res : R →ₐ[𝕜] κ :=
    { toFun := fun x => IsLocalRing.residue V ⟨x.1, x.2⟩
      map_one' := map_one _
      map_mul' := fun x y => map_mul (IsLocalRing.residue V) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_zero' := map_zero _
      map_add' := fun x y => map_add (IsLocalRing.residue V) ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      commutes' := fun r => rfl }
  let θ : Place 𝕜 N κ :=
    { ring := R
      res := res
      inv := fun x hx => by
        have hx' : x ∉ V := hx
        have h1 : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hx'
        exact ⟨h1, residue_eq_zero h1 (V.inv_mem_nonunits_iff.mpr (Or.inr hx'))⟩ }
  refine ⟨κ, inferInstance, inferInstance, ι, θ, fun r => ⟨hΛ r, rfl⟩, fun x r hx h => ⟨hx, ?_⟩⟩
  have h1 : (⟨x - r, sub_mem hx (hΛ r)⟩ : V) = ⟨x, hx⟩ - j r := rfl
  have h2 := residue_eq_zero (sub_mem hx (hΛ r)) h
  rw [h1, map_sub, sub_eq_zero] at h2
  exact h2

/-- Over a subfield there is a place that sends a generic point of a curve to a prescribed point. -/
theorem exists_place {𝕜 : Type*} {N : Type v} [Field 𝕜] [Field N] [Algebra 𝕜 N]
    {Λ : IntermediateField 𝕜 N} {f : Λ[X][X]} (hf : Irreducible f) {c d : N} (hc : c ∉ acl Λ (∅ : Set N))
    (h : ev (algebraMap Λ N) c d f = 0) {c₀ d₀ : Λ} (h₀ : ev (RingHom.id Λ) c₀ d₀ f = 0) :
    ∃ (κ : Type v) (_ : Field κ) (_ : IsAlgClosed κ) (_ : Algebra 𝕜 κ) (ι : Λ →ₐ[𝕜] κ) (θ : Place 𝕜 N κ),
      (∀ r : Λ, θ.At (r : N) (ι r)) ∧ θ.At c (ι c₀) ∧ θ.At d (ι d₀) := by
  obtain ⟨V, hV, hV'⟩ := exists_valuation (B := Λ[X][X]) (L := Λ)
    (eval₂RingHom (eval₂RingHom (algebraMap Λ N) c) d)
    (eval₂RingHom (eval₂RingHom (RingHom.id Λ) c₀) d₀) (fun g hg => by
      obtain ⟨k, rfl⟩ := dvd_of_generic_fst hf hc h hg
      rw [map_mul]; exact mul_eq_zero_of_left h₀ _)
  have e1 : ∀ r : Λ, eval₂RingHom (eval₂RingHom (algebraMap Λ N) c) d (C (C r)) = r := fun r => by
    simp only [coe_eval₂RingHom, eval₂_C]; rfl
  have e2 : eval₂RingHom (eval₂RingHom (algebraMap Λ N) c) d (C X) = c := by simp
  have e3 : eval₂RingHom (eval₂RingHom (algebraMap Λ N) c) d X = d := by simp
  obtain ⟨κ, i1, i2, ι, θ, h1, h2⟩ := exists_place_of_valuation V (Λ := Λ) fun r => by
    have := hV (C (C r)); rwa [e1] at this
  let G : κ →ₐ[𝕜] AlgebraicClosure κ := IsScalarTower.toAlgHom 𝕜 κ (AlgebraicClosure κ)
  refine ⟨AlgebraicClosure κ, inferInstance, inferInstance, inferInstance, G.comp ι, θ.comp G,
    fun r => (h1 r).comp G, (h2 c c₀ ?_ ?_).comp G, (h2 d d₀ ?_ ?_).comp G⟩
  · have := hV (C X); rwa [e2] at this
  · have := hV' (C X - C (C c₀)) (by simp)
    simp only [coe_eval₂RingHom, eval₂_sub, eval₂_C, eval₂_X] at this
    exact this
  · have := hV X; rwa [e3] at this
  · have := hV' (X - C (C d₀)) (by simp)
    simp only [coe_eval₂RingHom, eval₂_sub, eval₂_C, eval₂_X] at this
    exact this

end Erdos104UnitCircles
