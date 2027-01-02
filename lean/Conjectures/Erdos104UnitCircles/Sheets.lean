import Conjectures.Erdos104UnitCircles.Closure
import Conjectures.Erdos104UnitCircles.Series
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Sites on a curve at unit distance from a generic center

In isotropic coordinates a site `(a, b)` is at unit distance from the center `(z, w)` when
`(z - a) * (w - b) = 1`. Embeddings of the ground field extension that fix a generic center act
transitively on the sites of an irreducible curve, and transitively on ordered pairs of different
sites when the curve has degree at least two in each isotropic coordinate.
-/

open Polynomial IntermediateField

namespace Erdos104UnitCircles

/-- The value of a polynomial in two variables at a point. -/
noncomputable abbrev ev {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (a b : L)
    (f : K[X][X]) : L := eval₂ (eval₂RingHom φ a) b f

section ev

variable {K L M : Type*} [CommRing K] [CommRing L] [CommRing M]

lemma ev_bmap (φ : K →+* L) (ψ : L →+* M) (a b : M) (f : K[X][X]) :
    ev ψ a b (bmap φ f) = ev (ψ.comp φ) a b f := by
  rw [ev, ev, bmap, eval₂_map]
  congr 1
  ext r <;> simp

lemma map_ev (φ : K →+* L) (g : L →+* M) (a b : L) (f : K[X][X]) :
    g (ev φ a b f) = ev (g.comp φ) (g a) (g b) f := by
  rw [ev, ev, hom_eval₂]
  congr 1
  ext r <;> simp

lemma ev_swap (φ : K →+* L) (a b : L) (f : K[X][X]) :
    ev φ b a (Bivariate.swap f) = ev φ a b f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, ev, eval₂_add] at hp hq ⊢; rw [hp, hq]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Bivariate.swap_C, Bivariate.swap_Y]
    simp only [ev, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eval₂_map, coe_eval₂RingHom]
    congr 2
    ext r; simp

end ev

/-- An irreducible plane curve with the same degree `e` in both isotropic coordinates, `e ≥ 1`. -/
structure IsCurve {𝕜 : Type*} [Field 𝕜] (f : 𝕜[X][X]) (e : ℕ) : Prop where
  irr : Irreducible f
  degB : f.natDegree = e
  degA : (Bivariate.swap f).natDegree = e
  pos : 0 < e

lemma IsCurve.swap {𝕜 : Type*} [Field 𝕜] {f : 𝕜[X][X]} {e : ℕ} (h : IsCurve f e) :
    IsCurve (Bivariate.swap f) e :=
  ⟨(MulEquiv.irreducible_iff (Bivariate.swap (R := 𝕜))).mpr h.irr, h.degA,
    by rw [Bivariate.swap_swap_apply]; exact h.degB, h.pos⟩

variable {𝕜 Ω : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Field Ω] [Algebra 𝕜 Ω]

lemma exists_of_mem_acl_empty {x : Ω} (h : x ∈ acl 𝕜 (∅ : Set Ω)) : ∃ r : 𝕜, algebraMap 𝕜 Ω r = x := by
  obtain ⟨p, hp, hpx⟩ := mem_acl.mp h
  have h1 : IsAlgebraic 𝕜 x := by
    have : Algebra.IsAlgebraic 𝕜 (adjoin 𝕜 (∅ : Set Ω)) := by
      refine ⟨fun t => ?_⟩
      obtain ⟨r, hr⟩ := mem_bot.mp ((adjoin_empty 𝕜 Ω).le t.2)
      have : t = algebraMap 𝕜 _ r := Subtype.ext hr.symm
      rw [this]; exact isAlgebraic_algebraMap r
    exact IsAlgebraic.restrictScalars 𝕜 ⟨p, hp, hpx⟩
  have h2 := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := 𝕜)
    (K := algebraicClosure 𝕜 Ω)).2 ⟨x, mem_algebraicClosure_iff.mpr h1⟩
  obtain ⟨r, hr⟩ := h2
  exact ⟨r, congrArg Subtype.val hr⟩

lemma not_mem_empty_iff {x : Ω} : x ∉ acl 𝕜 (∅ : Set Ω) ↔ ∀ r : 𝕜, algebraMap 𝕜 Ω r ≠ x := by
  constructor
  · rintro h r rfl; exact h (algebraMap_mem_acl _ r)
  · intro h h1; obtain ⟨r, hr⟩ := exists_of_mem_acl_empty h1; exact h r hr

omit [IsAlgClosed 𝕜] in
lemma transc_pt {x : Ω} (hx : x ∉ acl 𝕜 (∅ : Set Ω)) (p : 𝕜[X]) (h : eval₂ (algebraMap 𝕜 Ω) x p = 0) :
    p = 0 := transc_of_not_mem _ (fun r => algebraMap_mem_acl _ r) hx p h

omit [IsAlgClosed 𝕜] in
lemma poly_mem_acl {S : Set Ω} {x : Ω} (hx : x ∈ acl 𝕜 S) (p : 𝕜[X]) :
    eval₂ (algebraMap 𝕜 Ω) x p ∈ acl 𝕜 S := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (algebraMap_mem_acl _ _) (pow_mem hx _)

/-- The second coordinate of a site on a curve is algebraic over the first. -/
lemma IsCurve.mem_acl {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {a b : Ω}
    (h : ev (algebraMap 𝕜 Ω) a b f = 0) : b ∈ acl 𝕜 {a} := by
  by_cases h0 : f.map (eval₂RingHom (algebraMap 𝕜 Ω) a) = 0
  · exfalso
    have hc : ∀ i, eval₂ (algebraMap 𝕜 Ω) a (f.coeff i) = 0 := by
      intro i
      have := congrArg (fun q => q.coeff i) h0
      simpa using this
    have ha : a ∈ acl 𝕜 (∅ : Set Ω) := by
      by_contra ha
      exact hf.irr.ne_zero (Polynomial.ext fun i => by rw [transc_pt ha _ (hc i), coeff_zero])
    obtain ⟨r, rfl⟩ := exists_of_mem_acl_empty ha
    have h1 : C (X - C r) ∣ f := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      rw [dvd_iff_isRoot]
      have := hc i
      rw [eval₂_hom] at this
      exact (map_eq_zero _).mp this
    obtain ⟨g, hg⟩ := h1
    rcases hf.irr.isUnit_or_isUnit hg with hu | hu
    · rw [Polynomial.isUnit_C] at hu
      exact not_isUnit_X_sub_C r hu
    · obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp hu
      have := hf.degB
      rw [hg, ← hc, ← C_mul, natDegree_C] at this
      have := hf.pos; omega
  · refine mem_acl_of_root _ h0 (fun i => ?_) (by rw [eval_map]; exact h)
    rw [coeff_map]
    exact poly_mem_acl (mem_acl_self a) _

lemma IsCurve.mem_acl' {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {a b : Ω}
    (h : ev (algebraMap 𝕜 Ω) a b f = 0) : a ∈ acl 𝕜 {b} :=
  hf.swap.mem_acl (by rw [ev_swap]; exact h)

lemma center_snd {a b z w : Ω} (hs : (z - a) * (w - b) = 1) : w = b + (z - a)⁻¹ := by
  have h0 : z - a ≠ 0 := left_ne_zero_of_mul (by rw [hs]; exact one_ne_zero)
  field_simp
  linear_combination hs

/-- A site at unit distance from a generic center is a generic point of its curve, and the center is
generic over the site. -/
lemma IsCurve.sheet_generic {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {z w a b : Ω}
    (hz : z ∉ acl 𝕜 (∅ : Set Ω)) (hw : w ∉ acl 𝕜 {z})
    (h : ev (algebraMap 𝕜 Ω) a b f = 0) (hs : (z - a) * (w - b) = 1) :
    a ∉ acl 𝕜 (∅ : Set Ω) ∧ z ∉ acl 𝕜 {a} := by
  have hb := hf.mem_acl h
  have hw' := center_snd hs
  have key : z ∉ acl 𝕜 {a} := by
    intro h1
    refine not_both_mem hz hw ⟨h1, ?_⟩
    rw [hw']
    exact add_mem hb (inv_mem (sub_mem h1 (mem_acl_self a)))
  refine ⟨fun h0 => ?_, key⟩
  have ha : a ∈ acl 𝕜 {z} := acl_le (Set.empty_subset _) h0
  have hb1 : b ∈ acl 𝕜 {z} := acl_le (Set.singleton_subset_iff.mpr ha) hb
  apply hw
  rw [hw']
  exact add_mem hb1 (inv_mem (sub_mem (mem_acl_self z) ha))

section move

variable {N : Type*} [Field N] [IsAlgClosed N] [Algebra 𝕜 N]

/-- Moving a generic point of a curve, on the closure generated by the point. -/
lemma IsCurve.move_closure {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {a b : Ω}
    (ha : a ∉ acl 𝕜 (∅ : Set Ω)) (h : ev (algebraMap 𝕜 Ω) a b f = 0) {a' b' : N}
    (ha' : a' ∉ acl 𝕜 (∅ : Set N)) (h' : ev (algebraMap 𝕜 N) a' b' f = 0) :
    ∃ φ : acl 𝕜 {a} →+* N, φ.comp (algebraMap 𝕜 (acl 𝕜 {a})) = algebraMap 𝕜 N ∧
      φ ⟨a, mem_acl_self a⟩ = a' ∧ φ ⟨b, hf.mem_acl h⟩ = b' ∧ ∀ r, φ r ∈ acl 𝕜 {a'} := by
  have hb : ev (algebraMap 𝕜 (acl 𝕜 {a})) ⟨a, mem_acl_self a⟩ ⟨b, hf.mem_acl h⟩ f = 0 := by
    apply (algebraMap (acl 𝕜 {a}) Ω).injective
    rw [map_ev, map_zero]; exact h
  obtain ⟨φ, h1, h2, h3⟩ := exists_hom (algebraMap 𝕜 (acl 𝕜 {a})) (algebraMap 𝕜 N) hf.irr
    (by rw [hf.degB]; exact hf.pos.ne') (gen_acl ha) (fun p hp => transc_pt ha' p hp) hb h'
  refine ⟨φ, h1, h2, h3, fun r => ?_⟩
  obtain ⟨P, hP, hPr⟩ := exists_poly_of_mem_acl r.2
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hinj : Function.Injective (eval₂RingHom (algebraMap 𝕜 N) a') :=
    (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt ha' p hp
  refine mem_acl_of_root (P.map (eval₂RingHom (algebraMap 𝕜 N) a'))
    ((Polynomial.map_ne_zero_iff hinj).mpr hP0) (fun i => ?_) ?_
  · rw [coeff_map]; exact poly_mem_acl (mem_acl_self a') _
  · rw [eval_map]
    have h4 : ev (algebraMap 𝕜 (acl 𝕜 {a})) ⟨a, mem_acl_self a⟩ r P = 0 := by
      apply (algebraMap (acl 𝕜 {a}) Ω).injective
      rw [map_ev, map_zero]; exact hPr
    have h5 := congrArg φ h4
    rw [map_ev, map_zero, h1, h2] at h5
    exact h5

/-- Embeddings move a site over a generic center to any other generic site and center. -/
theorem IsCurve.move_sheet {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {z w a b : Ω}
    (hp : IsPlane 𝕜 z w) (h : ev (algebraMap 𝕜 Ω) a b f = 0) (hs : (z - a) * (w - b) = 1)
    {z' w' a' b' : N} (h' : ev (algebraMap 𝕜 N) a' b' f = 0) (hs' : (z' - a') * (w' - b') = 1)
    (ha' : a' ∉ acl 𝕜 (∅ : Set N)) (hz' : z' ∉ acl 𝕜 {a'}) :
    ∃ Φ : Ω →ₐ[𝕜] N, Φ a = a' ∧ Φ b = b' ∧ Φ z = z' ∧ Φ w = w' := by
  obtain ⟨ha, hza⟩ := hf.sheet_generic hp.fst hp.snd h hs
  obtain ⟨φ, h1, h2, h3, h4⟩ := hf.move_closure ha h ha' h'
  have hx : z - a ∉ acl 𝕜 {a} := fun h0 => hza (by
    have := add_mem h0 (mem_acl_self (𝕜 := 𝕜) a); rwa [sub_add_cancel] at this)
  have hx' : z' - a' ∉ acl 𝕜 {a'} := fun h0 => hz' (by
    have := add_mem h0 (mem_acl_self (𝕜 := 𝕜) a'); rwa [sub_add_cancel] at this)
  obtain ⟨Φ, k1, k2, -⟩ := exists_hom (algebraMap (acl 𝕜 {a}) Ω) φ (f := X) irreducible_X (by simp)
    (x := z - a) (b := 0) (x' := z' - a') (b' := 0) (hp.change ha hx).gen
    (transc_of_not_mem φ h4 hx') (by simp) (by simp)
  have k3 : ∀ r : acl 𝕜 {a}, Φ r = φ r := fun r => congrArg (fun g : acl 𝕜 {a} →+* N => g r) k1
  have ka : Φ a = a' := (k3 ⟨a, mem_acl_self a⟩).trans h2
  have kb : Φ b = b' := (k3 ⟨b, hf.mem_acl h⟩).trans h3
  refine ⟨⟨Φ, fun r => ?_⟩, ka, kb, ?_, ?_⟩
  · exact (k3 (algebraMap 𝕜 _ r)).trans (congrArg (fun g : 𝕜 →+* N => g r) h1)
  · change Φ z = z'
    rw [map_sub, ka] at k2; exact sub_left_injective k2
  · change Φ w = w'
    rw [center_snd hs, map_add, map_inv₀, k2, kb, ← center_snd hs']

end move

end Erdos104UnitCircles
