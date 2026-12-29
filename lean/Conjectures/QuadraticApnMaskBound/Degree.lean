import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Algebraic degree of binary functions and the minimum weight bound

A function `f : W → 𝔽₂` on a binary vector space has *degree at most `j`* when all its
`(j+1)`-fold discrete derivatives vanish.  We define this recursively: degree at most `0` means
constant, and degree at most `j+1` means that every derivative `x ↦ f (x + e) + f x` has degree at
most `j`.  On `𝔽₂^s` this is equivalent to the usual notion (the algebraic normal form has degree
at most `j`); that equivalence is not needed and not formalized.

We prove the closure properties used in the proof (sums, scalar multiples, translates,
restriction to affine subspaces, products with affine functions, products of linear functions)
and the *minimum weight bound*: a nonzero function of degree at most `j` on a space with `2^s`
elements takes the value one at least `2^(s-j)` times.
-/

namespace QuadraticApnMaskBound

open Finset

section Degree

variable {W : Type*} [AddCommGroup W]

/-- The discrete derivative of a binary function in direction `e`. -/
def deriv (f : W → ZMod 2) (e : W) : W → ZMod 2 := fun x => f (x + e) + f x

/-- `DegLE j f`: the binary function `f` has algebraic degree at most `j`, defined by vanishing of
all `(j+1)`-fold derivatives (degree `≤ 0` means constant). -/
def DegLE : ℕ → (W → ZMod 2) → Prop
  | 0, f => ∀ x y, f x = f y
  | j + 1, f => ∀ e, DegLE j (deriv f e)

lemma degLE_zero_iff (f : W → ZMod 2) : DegLE 0 f ↔ ∀ x y, f x = f y := Iff.rfl

lemma degLE_succ_iff (j : ℕ) (f : W → ZMod 2) : DegLE (j + 1) f ↔ ∀ e, DegLE j (deriv f e) :=
  Iff.rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma degLE_congr {j : ℕ} {f g : W → ZMod 2} (h : ∀ x, f x = g x) (hf : DegLE j f) :
    DegLE j g := by
  have : f = g := funext h
  exact this ▸ hf

lemma degLE_const (j : ℕ) (c : ZMod 2) : DegLE j (fun _ : W => c) := by
  induction j generalizing c with
  | zero => intro x y; rfl
  | succ j ih =>
    intro e
    have : deriv (fun _ : W => c) e = fun _ => 0 := by
      funext x; simp [deriv, zmod2_add_self]
    rw [this]; exact ih 0

lemma degLE_add {j : ℕ} {f g : W → ZMod 2} (hf : DegLE j f) (hg : DegLE j g) :
    DegLE j (fun x => f x + g x) := by
  induction j generalizing f g with
  | zero => intro x y; simp only [hf x y, hg x y]
  | succ j ih =>
    intro e
    have : deriv (fun x => f x + g x) e = fun x => deriv f e x + deriv g e x := by
      funext x; simp only [deriv]; ring
    rw [this]; exact ih (hf e) (hg e)

lemma degLE_mul_const {j : ℕ} {f : W → ZMod 2} (hf : DegLE j f) (c : ZMod 2) :
    DegLE j (fun x => c * f x) := by
  induction j generalizing f with
  | zero => intro x y; simp only [hf x y]
  | succ j ih =>
    intro e
    have : deriv (fun x => c * f x) e = fun x => c * deriv f e x := by
      funext x; simp only [deriv]; ring
    rw [this]; exact ih (hf e)

lemma degLE_mono {j : ℕ} {f : W → ZMod 2} (hf : DegLE j f) : DegLE (j + 1) f := by
  induction j generalizing f with
  | zero =>
    intro e
    have : deriv f e = fun _ => 0 := by
      funext x; simp only [deriv, hf (x + e) x, zmod2_add_self]
    rw [this]; exact degLE_const 0 0
  | succ j ih => intro e; exact ih (hf e)

lemma degLE_of_le {i j : ℕ} (hij : i ≤ j) {f : W → ZMod 2} (hf : DegLE i f) : DegLE j f := by
  induction hij with
  | refl => exact hf
  | step _ ih => exact degLE_mono ih

/-- Composition with an affine map `h ↦ φ h + t` does not increase the degree. -/
lemma degLE_comp_affine {U : Type*} [AddCommGroup U] (φ : U →+ W) (t : W) {j : ℕ}
    {f : W → ZMod 2} (hf : DegLE j f) : DegLE j (fun h => f (φ h + t)) := by
  induction j generalizing f with
  | zero => intro x y; exact hf _ _
  | succ j ih =>
    intro e
    have : deriv (fun h => f (φ h + t)) e = fun h => deriv f (φ e) (φ h + t) := by
      funext h; simp only [deriv, map_add]; congr 2; abel
    rw [this]; exact ih (hf (φ e))

lemma degLE_translate {j : ℕ} {f : W → ZMod 2} (hf : DegLE j f) (t : W) :
    DegLE j (fun x => f (x + t)) :=
  degLE_comp_affine (AddMonoidHom.id W) t hf

/-- An additive function has degree at most one. -/
lemma degLE_one_of_add {ℓ : W → ZMod 2} (h : ∀ x y, ℓ (x + y) = ℓ x + ℓ y) : DegLE 1 ℓ := by
  intro e x y
  simp only [deriv, h]
  generalize ℓ x = a; generalize ℓ y = b; generalize ℓ e = c
  revert a b c; decide

lemma mul_rule (fe f le l : ZMod 2) :
    fe * le + f * l = (fe + f) * le + (le + l) * f := by
  revert fe f le l; decide

/-- The product of a function of degree at most `j` with a function of degree at most one has
degree at most `j + 1`. -/
lemma degLE_mul_affine {j : ℕ} {f ℓ : W → ZMod 2} (hf : DegLE j f) (hℓ : DegLE 1 ℓ) :
    DegLE (j + 1) (fun x => f x * ℓ x) := by
  induction j generalizing f ℓ with
  | zero =>
    intro e
    have hc := hℓ e
    intro x y
    have h2 := hc x y
    simp only [deriv] at h2 ⊢
    rw [hf (x + e) 0, hf x 0, hf (y + e) 0, hf y 0, ← mul_add, ← mul_add, h2]
  | succ j ih =>
    intro e
    have hc : ∀ x, deriv ℓ e x = deriv ℓ e 0 := fun x => hℓ e x 0
    have : deriv (fun x => f x * ℓ x) e =
        fun x => deriv f e x * ℓ (x + e) + deriv ℓ e 0 * f x := by
      funext x
      have h2 := hc x
      simp only [deriv] at h2 ⊢
      rw [mul_rule, h2]
    rw [this]
    exact degLE_add (ih (hf e) (degLE_translate hℓ e)) (degLE_mul_const hf _)

/-- A product of `|s|` functions of degree at most one has degree at most `|s|`. -/
lemma degLE_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (ℓ : ι → W → ZMod 2)
    (hℓ : ∀ i ∈ s, DegLE 1 (ℓ i)) : DegLE s.card (fun x => ∏ i ∈ s, ℓ i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using degLE_const 0 (1 : ZMod 2)
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    have h1 := ih (fun i hi => hℓ i (Finset.mem_insert_of_mem hi))
    refine degLE_congr (fun x => ?_) (degLE_mul_affine h1 (hℓ a (Finset.mem_insert_self a s)))
    rw [Finset.prod_insert ha, mul_comm]

end Degree

section Weight

/-- The number of points where a binary function takes the value one. -/
def wt {W : Type*} [Fintype W] (f : W → ZMod 2) : ℕ := (univ.filter fun x => f x ≠ 0).card

lemma zmod2_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

/-- Splitting a binary space along the kernel of a functional with `φ e = 1`. -/
lemma wt_split (φ : W →ₗ[ZMod 2] ZMod 2) (e : W) (he : φ e = 1) (f : W → ZMod 2)
    [Fintype (LinearMap.ker φ)] :
    wt f = wt (fun h : LinearMap.ker φ => f h) + wt (fun h : LinearMap.ker φ => f (h + e)) := by
  classical
  unfold wt
  simp only [Finset.card_filter]
  have key : ∀ x : W, φ x ≠ 0 → φ (x + e) = 0 := by
    intro x hx; rw [map_add, he, zmod2_eq_one hx]; decide
  let eqv : W ≃ (LinearMap.ker φ) ⊕ (LinearMap.ker φ) :=
    { toFun := fun x => if hx : φ x = 0 then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x + e, key x hx⟩
      invFun := fun s => Sum.elim (fun h : LinearMap.ker φ => (h : W))
        (fun h : LinearMap.ker φ => (h : W) + e) s
      left_inv := by
        intro x
        by_cases hx : φ x = 0
        · simp [hx]
        · simp only [hx, dite_false, Sum.elim_inr]
          rw [add_assoc, ZModModule.add_self, add_zero]
      right_inv := by
        intro s
        rcases s with ⟨h, hh⟩ | ⟨h, hh⟩
        · simp [LinearMap.mem_ker.1 hh]
        · have hne : φ (h + e) ≠ 0 := by
            rw [map_add, LinearMap.mem_ker.1 hh, he]; decide
          simp only [Sum.elim_inr, hne, ↓reduceDIte]
          simp [add_assoc, ZModModule.add_self] }
  rw [← Fintype.sum_equiv eqv.symm _ _ (fun _ => rfl), Fintype.sum_sum_type]
  rfl

/-- The minimum weight bound: a nonzero binary function of degree at most `j` on a binary space
with `2^s` elements takes the value one at least `2^(s-j)` times. -/
theorem min_weight (s : ℕ) :
    ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W],
    Fintype.card W = 2 ^ s → ∀ (j : ℕ) (f : W → ZMod 2), DegLE j f → (∃ x, f x ≠ 0) →
    2 ^ (s - j) ≤ wt f := by
  induction s with
  | zero =>
    intro W _ _ _ _ _ j f _ ⟨x, hx⟩
    simp only [Nat.zero_sub, pow_zero]
    exact Finset.card_pos.2 ⟨x, by simpa using hx⟩
  | succ s ih =>
    intro W _ _ _ _ hW j f hf ⟨x0, hx0⟩
    classical
    rcases j with _ | j
    · -- a nonzero constant function
      have : (univ.filter fun x => f x ≠ 0) = univ :=
        Finset.filter_true_of_mem fun x _ => by rw [hf x x0]; exact hx0
      rw [wt, this, Finset.card_univ, hW, Nat.sub_zero]
    · -- choose a hyperplane
      have hnt : ∃ e : W, e ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have : Fintype.card W ≤ 1 := Fintype.card_le_one_iff.2 fun a b => by rw [hcon a, hcon b]
        rw [hW] at this
        have : 2 ≤ 2 ^ (s + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨e, he⟩ := hnt
      obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ZMod 2) W, φ e ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have : Module.Free (ZMod 2) W := Module.Free.of_divisionRing (ZMod 2) W
        exact he ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) e).1 hcon)
      have hφe : φ e = 1 := zmod2_eq_one hφ
      let H := LinearMap.ker φ
      have hsplit : ∀ g : W → ZMod 2,
          wt g = wt (fun h : H => g h) + wt (fun h : H => g (h + e)) :=
        fun g => wt_split φ e hφe g
      have hcardW : Fintype.card W = 2 * Fintype.card H := by
        have h1 := hsplit (fun _ => 1)
        simp [wt] at h1
        omega
      have hH : Fintype.card H = 2 ^ s := by
        rw [hW, pow_succ] at hcardW; omega
      have hdeg0 : DegLE (j + 1) (fun h : H => f h) := by
        simpa using degLE_comp_affine H.subtype.toAddMonoidHom 0 hf
      have hdeg1 : DegLE (j + 1) (fun h : H => f (h + e)) :=
        degLE_comp_affine H.subtype.toAddMonoidHom e hf
      have hderiv : DegLE j (fun h : H => f (h + e) + f h) := by
        have := degLE_comp_affine H.subtype.toAddMonoidHom 0 (hf e)
        simpa [deriv] using this
      have hpow : 2 ^ (s + 1 - (j + 1)) ≤ 2 * 2 ^ (s - (j + 1)) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have heq : s + 1 - (j + 1) = s - j := by omega
      rw [hsplit f]
      by_cases h0 : ∃ h : H, f h ≠ 0
      · by_cases h1 : ∃ h : H, f (h + e) ≠ 0
        · have a := ih H hH (j + 1) _ hdeg0 h0
          have b := ih H hH (j + 1) _ hdeg1 h1
          omega
        · push Not at h1
          have c := ih H hH j _ hderiv (by
            obtain ⟨h, hh⟩ := h0; exact ⟨h, by rw [h1 h, zero_add]; exact hh⟩)
          have : wt (fun h : H => f (h + e) + f h) = wt (fun h : H => f h) := by
            simp only [wt, h1, zero_add]
          rw [heq]; omega
      · push Not at h0
        have h1 : ∃ h : H, f (h + e) ≠ 0 := by
          by_cases hx : φ x0 = 0
          · exact absurd (h0 ⟨x0, hx⟩) hx0
          · refine ⟨⟨x0 + e, ?_⟩, ?_⟩
            · show φ (x0 + e) = 0
              rw [map_add, hφe, zmod2_eq_one hx]; decide
            · simp only; rw [add_assoc, ZModModule.add_self, add_zero]; exact hx0
        have c := ih H hH j _ hderiv (by
          obtain ⟨h, hh⟩ := h1; exact ⟨h, by rw [h0 h, add_zero]; exact hh⟩)
        have : wt (fun h : H => f (h + e) + f h) = wt (fun h : H => f (h + e)) := by
          simp only [wt, h0, add_zero]
        rw [heq]; omega

end Weight

end QuadraticApnMaskBound
