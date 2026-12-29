import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Determinant lemmas

* `det_eq_of_injective`: an injective map between free modules of equal rank preserves the
  determinant of commuting endomorphisms.
* `det_eq_pow_of_nilpotent`: if `N ^ n = 0` and all the graded pieces of the filtration by the
  kernels of powers of `N` have the dimension of `ker N`, then an operator that commutes with `N`
  has determinant the `n`-th power of its determinant on `ker N`.
* `det_perm`: the determinant of a permutation of coordinates.
* `det_shift`: the determinant of `c ↦ (w ↦ a * c w - b * c (w * g))` on the functions on a finite
  group, for an element `g` of prime order.
-/

namespace FreeProPPerfectAutomorphisms

open Module

section Domain

variable {R M N : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]

omit [Module.Finite R M] in
theorem det_ne_zero_of_injective {f : M →ₗ[R] M} (hf : Function.Injective f) :
    LinearMap.det f ≠ 0 := by
  intro h
  have := LinearMap.bot_lt_ker_of_det_eq_zero h
  rw [LinearMap.ker_eq_bot.2 hf] at this
  exact lt_irrefl _ this

theorem det_eq_of_injective (J : M →ₗ[R] N) (hJ : Function.Injective J)
    (hr : finrank R M = finrank R N) (T : M →ₗ[R] M) (S : N →ₗ[R] N) (h : J ∘ₗ T = S ∘ₗ J) :
    LinearMap.det T = LinearMap.det S := by
  let e : M ≃ₗ[R] N := LinearEquiv.ofFinrankEq M N hr
  have h1 : (J ∘ₗ e.symm.toLinearMap) ∘ₗ (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) =
      S ∘ₗ (J ∘ₗ e.symm.toLinearMap) := by
    ext v
    have := LinearMap.congr_fun h (e.symm v)
    simpa using this
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_comp, mul_comm] at h2
  have h3 := mul_right_cancel₀ (det_ne_zero_of_injective (f := J ∘ₗ e.symm.toLinearMap)
    (hJ.comp e.symm.injective)) h2
  rw [← h3]
  exact (LinearMap.det_conj T e).symm

end Domain

section Field

variable {K : Type} [Field K]

/-- The restriction of an operator to its range. -/
def onRange {E : Type} [AddCommGroup E] [Module K E] (N : E →ₗ[K] E) :
    LinearMap.range N →ₗ[K] LinearMap.range N :=
  N.restrict fun x _ => ⟨x, rfl⟩

theorem onRange_pow {E : Type} [AddCommGroup E] [Module K E] (N : E →ₗ[K] E) {n : ℕ}
    (h : N ^ (n + 1) = 0) : onRange N ^ n = 0 := by
  have h1 : ∀ (m : ℕ) (y : LinearMap.range N), ((onRange N ^ m) y : E) = (N ^ m) y := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih => intro y; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
  ext ⟨y, x, rfl⟩
  rw [h1]
  have := LinearMap.congr_fun h x
  rw [pow_succ] at this
  exact this

theorem finrank_le_mul_ker (n : ℕ) : ∀ {E : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (N : E →ₗ[K] E), N ^ n = 0 →
    finrank K E ≤ n * finrank K (LinearMap.ker N) := by
  induction n with
  | zero =>
    intro E _ _ _ N h
    have : Subsingleton E := ⟨fun x y => by
      have h1 := LinearMap.congr_fun h x
      have h2 := LinearMap.congr_fun h y
      rw [pow_zero] at h1 h2
      exact h1.trans h2.symm⟩
    rw [finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  | succ n ih =>
    intro E _ _ _ N h
    have h1 := ih (onRange N) (onRange_pow N h)
    have h2 : finrank K (LinearMap.ker (onRange N)) ≤ finrank K (LinearMap.ker N) := by
      refine LinearMap.finrank_le_finrank_of_injective
        (f := ((LinearMap.range N).subtype.restrict (p := LinearMap.ker (onRange N))
          (q := LinearMap.ker N) fun x hx => congrArg Subtype.val hx)) fun x y hxy => ?_
      have h5 : ((x : LinearMap.range N) : E) = (y : LinearMap.range N) :=
        congrArg (LinearMap.ker N).subtype hxy
      exact Subtype.ext (Subtype.ext h5)
    have h3 := LinearMap.finrank_range_add_finrank_ker N
    have h4 := Nat.mul_le_mul_left n h2
    rw [Nat.succ_mul]
    omega

/-- Determinants of operators commuting with a nilpotent operator with full kernel filtration. -/
theorem det_eq_pow_of_nilpotent {A : Type} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (S : A →ₗ[K] A) (n : ℕ) : ∀ {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (N T : E →ₗ[K] E) (i : A →ₗ[K] E), Function.Injective i → LinearMap.range i = LinearMap.ker N →
    N ∘ₗ T = T ∘ₗ N → i ∘ₗ S = T ∘ₗ i → N ^ n = 0 → finrank K E = n * finrank K A →
    LinearMap.det T = LinearMap.det S ^ n := by
  induction n with
  | zero =>
    intro E _ _ _ N T i _ _ _ _ _ hr
    rw [pow_zero]
    exact LinearMap.det_eq_one_of_finrank_eq_zero (hr.trans (Nat.zero_mul _)) T
  | succ n ih =>
    intro E _ _ _ N T i hi hker hNT hiS hN hr
    have hA : finrank K (LinearMap.ker N) = finrank K A := by
      rw [← hker, LinearMap.finrank_range_of_inj hi]
    have h3 := LinearMap.finrank_range_add_finrank_ker N
    have hrR : finrank K (LinearMap.range N) = n * finrank K A := by
      rw [hA, hr, Nat.succ_mul] at h3; omega
    let W := LinearMap.ker N
    have hW : W ≤ W.comap T := fun x hx => by
      have := LinearMap.congr_fun hNT x
      change N (T x) = 0
      rw [show N (T x) = T (N x) from this, show N x = 0 from hx, map_zero]
    have hTR : ∀ x ∈ LinearMap.range N, T x ∈ LinearMap.range N := by
      rintro _ ⟨x, rfl⟩
      exact ⟨T x, LinearMap.congr_fun hNT x⟩
    let TR := T.restrict hTR
    rw [LinearMap.det_eq_det_mul_det W T hW, pow_succ, mul_comm]
    congr 1
    · -- the quotient is the range
      have h4 : LinearMap.det (W.mapQ W T hW) = LinearMap.det TR := by
        rw [← LinearMap.det_conj (W.mapQ W T hW) N.quotKerEquivRange]
        congr 1
        ext ⟨y, x, rfl⟩
        have h5 : N.quotKerEquivRange.symm ⟨N x, x, rfl⟩ = W.mkQ x := by
          rw [LinearEquiv.symm_apply_eq]; rfl
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [h5]
        exact LinearMap.congr_fun hNT x
      rw [h4]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [pow_zero]
        exact LinearMap.det_eq_one_of_finrank_eq_zero (hrR.trans (Nat.zero_mul _)) _
      -- the kernel is contained in the range
      have hle : LinearMap.ker N ≤ LinearMap.range N := by
        have h5 := finrank_le_mul_ker n (onRange N) (onRange_pow N hN)
        rw [hrR] at h5
        have h6 := Nat.le_of_mul_le_mul_left h5 hn
        let X := (LinearMap.ker (onRange N)).map (LinearMap.range N).subtype
        have h7 : finrank K X = finrank K (LinearMap.ker (onRange N)) :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ Subtype.val_injective _).symm
        have h8 : X ≤ LinearMap.ker N := by
          rintro _ ⟨y, hy, rfl⟩
          exact congrArg Subtype.val hy
        have h9 : X = LinearMap.ker N := Submodule.eq_of_le_of_finrank_le h8 (by rw [h7, hA]; exact h6)
        rw [← h9]
        rintro _ ⟨y, _, rfl⟩
        exact y.2
      have hir : ∀ a, i a ∈ LinearMap.range N := fun a => hle (hker ▸ ⟨a, rfl⟩)
      refine ih (onRange N) TR (i.codRestrict _ hir) ?_ ?_ ?_ ?_ (onRange_pow N hN) hrR
      · exact fun a b hab => hi (congrArg Subtype.val hab)
      · ext ⟨y, hy⟩
        constructor
        · rintro ⟨a, ha⟩
          have h10 : i a = y := congrArg Subtype.val ha
          have h11 : y ∈ LinearMap.ker N := hker ▸ ⟨a, h10⟩
          exact Subtype.ext h11
        · intro h
          have h11 : y ∈ LinearMap.ker N := congrArg Subtype.val h
          rw [← hker] at h11
          obtain ⟨a, ha⟩ := h11
          exact ⟨a, Subtype.ext ha⟩
      · ext y; exact LinearMap.congr_fun hNT y
      · ext a; exact LinearMap.congr_fun hiS a
    · -- the kernel is `A`
      let e : A ≃ₗ[K] W := (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hker)
      rw [← LinearMap.det_conj S e]
      congr 1
      ext ⟨y, hy⟩
      obtain ⟨a, ha⟩ : ∃ a, i a = y := by
        have hy' : y ∈ LinearMap.ker N := hy
        rw [← hker] at hy'; exact hy'
      have h5 : e.symm ⟨y, hy⟩ = a := by
        rw [LinearEquiv.symm_apply_eq]; exact Subtype.ext ha.symm
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [h5]
      change T y = i (S a)
      rw [← ha]
      exact (LinearMap.congr_fun hiS a).symm

end Field

section Perm

variable {R X : Type} [CommRing R] [Fintype X] [DecidableEq X]

theorem det_perm (π : Equiv.Perm X) :
    LinearMap.det (LinearMap.funLeft R R π) = ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  rw [← Matrix.det_permutation, ← LinearMap.det_toLin']
  congr 1
  ext f i
  simp [LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, eq_comm]

end Perm

section Shift

variable {R : Type} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

/-- The matrix `a - b * P` for the cyclic shift `P`. -/
def shiftMatrix (p : ℕ) (a b : R) : Matrix (ZMod p) (ZMod p) R :=
  Matrix.of fun r c => if r = c then a else if r = c + 1 then -b else 0

theorem det_shiftMatrix (a b : R) : (shiftMatrix p a b).det = a ^ p - b ^ p := by
  classical
  let s : Equiv.Perm (ZMod p) := Equiv.addRight 1
  have hs : s ≠ 1 := fun h => by
    have : (0 : ZMod p) + 1 = 0 := congrArg (fun e : Equiv.Perm (ZMod p) => e 0) h
    rw [zero_add] at this
    exact one_ne_zero this
  rw [Matrix.det_apply, Finset.sum_eq_add (1 : Equiv.Perm (ZMod p)) s hs.symm]
  · have h1 : Equiv.Perm.sign s = (-1) ^ (p - 1) := by
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.1.pos; omega⟩
      have : s = finRotate (n + 1) := by
        ext i
        change i + 1 = finRotate (n + 1) i
        exact (finRotate_apply i).symm
      rw [this]
      exact sign_finRotate (n + 1)
    have h2 : ∀ i : ZMod p, shiftMatrix p a b (s i) i = -b := fun i => by
      have : i + 1 ≠ i := fun h => one_ne_zero (add_eq_left.1 h)
      simp [shiftMatrix, s, this]
    have h3 : ∀ i : ZMod p, shiftMatrix p a b ((1 : Equiv.Perm (ZMod p)) i) i = a := fun i => by
      simp [shiftMatrix]
    simp only [h2, h3, Finset.prod_const, Finset.card_univ, ZMod.card, Equiv.Perm.sign_one,
      one_smul, h1]
    have h4 : (-1 : R) ^ (p - 1) * (-1) ^ p = -1 := by
      obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.1.pos; omega⟩
      rw [hn, Nat.add_sub_cancel, ← pow_add, ← add_assoc, pow_succ, ← two_mul, pow_mul]
      simp
    rw [Units.smul_def, zsmul_eq_mul, neg_pow b]
    push_cast
    linear_combination b ^ p * h4
  · intro σ _ hσ
    by_contra hne0
    have hne : ∀ i ∈ Finset.univ, shiftMatrix p a b (σ i) i ≠ 0 := fun i hi h =>
      hne0 (by
        have h5 : ∏ i, shiftMatrix p a b (σ i) i = 0 := Finset.prod_eq_zero hi h
        rw [h5, smul_zero])
    have h1 : ∀ i, σ i = i ∨ σ i = i + 1 := fun i => by
      by_contra h
      push Not at h
      exact hne i (Finset.mem_univ i) (by simp [shiftMatrix, h.1, h.2])
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hσ.1 (Equiv.ext h)
    have h2 : ∀ n : ℕ, σ (i + n) = i + n + 1 := by
      intro n
      induction n with
      | zero => simpa using (h1 i).resolve_left hi
      | succ n ih =>
        refine (h1 _).resolve_left fun h => ?_
        have h3 : σ (i + (n + 1 : ℕ)) = σ (i + n) := by rw [h, ih]; push_cast; ring
        have h4 := σ.injective h3
        push_cast at h4
        exact one_ne_zero (add_eq_left.1 (add_left_cancel h4))
    refine hσ.2 (Equiv.ext fun y => ?_)
    have h3 := h2 (y - i).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h3
    exact h3
  · simp
  · simp

/-- The determinant of `c ↦ (w ↦ a * c w - b * c (w * g))` for an element `g` of order `p`. -/
theorem det_shift {Q : Type} [Group Q] [Finite Q] {g : Q} (hg : orderOf g = p) (a b : R)
    (T : (Q → R) →ₗ[R] (Q → R)) (hT : ∀ c w, T c w = a * c w - b * c (w * g)) :
    LinearMap.det T = (a ^ p - b ^ p) ^ (Nat.card Q / p) := by
  classical
  let H := Subgroup.zpowers g
  have := Fintype.ofFinite (Q ⧸ H)
  let E : ZMod p × (Q ⧸ H) → Q := fun q => q.2.out * g ^ q.1.val
  have hmk : ∀ q, ((E q : Q) : Q ⧸ H) = q.2 := fun q => by
    rw [QuotientGroup.mk_mul_of_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _)]
    exact q.2.out_eq'
  have hE : Function.Bijective E := by
    constructor
    · intro q q' h
      have h1 : q.2 = q'.2 := by rw [← hmk, ← hmk, h]
      have h2 : g ^ q.1.val = g ^ q'.1.val := by
        have : q.2.out * g ^ q.1.val = q'.2.out * g ^ q'.1.val := h
        rw [h1] at this
        exact mul_left_cancel this
      have h3 := pow_injOn_Iio_orderOf (x := g) (by simpa [hg] using ZMod.val_lt q.1)
        (by simpa [hg] using ZMod.val_lt q'.1) h2
      exact Prod.ext (ZMod.val_injective p h3) h1
    · intro w
      have h1 : (w : Q ⧸ H).out⁻¹ * w ∈ Subgroup.zpowers g :=
        QuotientGroup.eq.1 (w : Q ⧸ H).out_eq'
      obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 h1
      refine ⟨((n : ZMod p), (w : Q ⧸ H)), ?_⟩
      change (w : Q ⧸ H).out * g ^ (n : ZMod p).val = w
      rw [ZMod.val_natCast, ← hg, pow_mod_orderOf]
      change (w : Q ⧸ H).out * (fun x => g ^ x) n = w
      rw [hn, mul_inv_cancel_left]
  have hshift : ∀ c q, E (c + 1, q) = E (c, q) * g := fun c q => by
    change q.out * g ^ (c + 1).val = q.out * g ^ c.val * g
    have h1 := pow_mod_orderOf g (c.val + 1)
    rw [hg] at h1
    rw [mul_assoc, ← pow_succ, ZMod.val_add, ZMod.val_one, h1]
  let e : (Q → R) ≃ₗ[R] (ZMod p × (Q ⧸ H) → R) :=
    LinearEquiv.funCongrLeft R R (Equiv.ofBijective E hE)
  have key : e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (Matrix.blockDiagonal fun _ : Q ⧸ H => (shiftMatrix p a b).transpose) := by
    refine LinearMap.ext fun f => funext fun ⟨c, q⟩ => ?_
    have h1 : ∀ r, e.symm f (E r) = f r := fun r => congrFun (e.apply_symm_apply f) r
    have h2 : (e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap) f (c, q) = T (e.symm f) (E (c, q)) := rfl
    rw [h2, hT, ← hshift, h1, h1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type]
    simp only [Matrix.blockDiagonal_apply, Matrix.transpose_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h3 : c + 1 ≠ c := fun h => one_ne_zero (add_eq_left.1 h)
    rw [Finset.sum_eq_add c (c + 1) h3.symm]
    · simp [shiftMatrix, sub_eq_add_neg]
    · intro d _ hd
      simp [shiftMatrix, hd.1, hd.2]
    · simp
    · simp
  rw [← LinearMap.det_conj T e, key, LinearMap.det_toLin', Matrix.det_blockDiagonal]
  simp only [Matrix.det_transpose, det_shiftMatrix, Finset.prod_const, Finset.card_univ]
  congr 1
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [Nat.card_zpowers, hg] at h1
  rw [h1, Nat.mul_div_cancel _ hp.1.pos, Nat.card_eq_fintype_card]

end Shift

end FreeProPPerfectAutomorphisms
