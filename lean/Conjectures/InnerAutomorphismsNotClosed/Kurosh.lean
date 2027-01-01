import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finset.Union
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# Subgroups of free products that are free groups

`isFreeGroup_of_coprodI`: a subgroup of a free product that meets all conjugates of the factors
trivially is a free group.  This is the special case of the Kurosh subgroup theorem that the written
proof uses.

Proof.  Let `K` be the subgroup of `J` and `P` the free group on the set `K`, with the projection
`π : P → K`.  Every factor acts freely on `J / K`, so there are equivariant sections `J / K → J` for
the single factors.  They give actions of the factors on `J / K × P`, and so an action of `J`.  The
stabiliser `K` of the base point acts on the fibre `P` by left translations, and we obtain an
injective homomorphism from `K` to the free group `P`.
-/

namespace InnerAutomorphismsNotClosed

open Monoid

/-- An equivariant section of `J → J / K` for a group `A` that acts freely on `J / K`. -/
theorem exists_equivariant_section {J A : Type} [Group J] [Group A] (f : A →* J) (K : Subgroup J)
    (hf : ∀ (a : A) (g : J), g⁻¹ * f a * g ∈ K → a = 1) :
    ∃ y : J ⧸ K → J, (∀ x, (y x : J ⧸ K) = x) ∧ ∀ a x, y (f a • x) = f a * y x := by
  classical
  let _ : MulAction A (J ⧸ K) := MulAction.compHom _ f
  have hsm : ∀ (a : A) (x : J ⧸ K), a • x = f a • x := fun _ _ => rfl
  have hfree : ∀ (a b : A) (x : J ⧸ K), a • x = b • x → a = b := by
    intro a b x h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : ((f a * g : J) : J ⧸ K) = ((f b * g : J) : J ⧸ K) := h
    have h2 := hf (a⁻¹ * b) g (by
      have := QuotientGroup.eq.1 h1
      simpa [mul_assoc] using this)
    exact inv_mul_eq_one.1 h2
  let t : J ⧸ K → J ⧸ K := fun x =>
    (Quotient.mk (MulAction.orbitRel A (J ⧸ K)) x).out
  have ht : ∀ x, ∃ a : A, a • t x = x := fun x =>
    (MulAction.orbitRel_apply (G := A)).1
      (Quotient.exact (s := MulAction.orbitRel A (J ⧸ K)) (Quotient.out_eq
        (Quotient.mk (MulAction.orbitRel A (J ⧸ K)) x)).symm)
  have ht' : ∀ (a : A) x, t (a • x) = t x := fun a x =>
    congrArg Quotient.out (Quotient.sound (s := MulAction.orbitRel A (J ⧸ K))
      (MulAction.orbitRel_apply.2 ⟨a, rfl⟩))
  choose c hc using ht
  refine ⟨fun x => f (c x) * (t x).out, fun x => ?_, fun a x => ?_⟩
  · have h1 : ((f (c x) * (t x).out : J) : J ⧸ K) = f (c x) • (((t x).out : J) : J ⧸ K) := rfl
    rw [h1, QuotientGroup.out_eq', ← hsm, hc]
  · have h1 : c (a • x) = a * c x := by
      apply hfree _ _ (t x)
      rw [mul_smul, hc, ← ht' a x, hc]
    change f (c (a • x)) * (t (a • x)).out = _
    rw [h1, ht', map_mul, mul_assoc]

section

variable {ι : Type} {H : ι → Type} [∀ i, Group (H i)] (K : Subgroup (CoprodI H))

/-- The action of the free product on `J / K × P` that is trivial on `P`. -/
def trivAct (P : Type) : CoprodI H →* Equiv.Perm ((CoprodI H ⧸ K) × P) where
  toFun g := (MulAction.toPerm g).prodCongr (Equiv.refl P)
  map_one' := by ext ⟨x, a⟩ <;> simp
  map_mul' g h := by ext ⟨x, a⟩ <;> simp [mul_smul]

theorem isFreeGroup_of_coprodI
    (hK : ∀ (i : ι) (h : H i) (g : CoprodI H), g⁻¹ * CoprodI.of h * g ∈ K → h = 1) :
    IsFreeGroup K := by
  classical
  choose y hy1 hy2 using fun i => exists_equivariant_section (CoprodI.of (i := i)) K (hK i)
  let s : CoprodI H ⧸ K → CoprodI H := Quotient.out
  have hs : ∀ x, (s x : CoprodI H ⧸ K) = x := fun x => QuotientGroup.out_eq' x
  let P := FreeGroup K
  let π : P →* K := FreeGroup.lift id
  let b : ι → CoprodI H ⧸ K → P := fun i x =>
    FreeGroup.of ⟨(s x)⁻¹ * y i x, QuotientGroup.eq.1 ((hs x).trans (hy1 i x).symm)⟩
  have hb : ∀ i x, s x * (π (b i x) : CoprodI H) = y i x := fun i x => by
    change s x * ((FreeGroup.lift id (FreeGroup.of _) : K) : CoprodI H) = _
    rw [FreeGroup.lift_apply_of]; simp
  let B : ι → Equiv.Perm ((CoprodI H ⧸ K) × P) := fun i =>
    { toFun := fun q => (q.1, b i q.1 * q.2)
      invFun := fun q => (q.1, (b i q.1)⁻¹ * q.2)
      left_inv := fun _ => Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv := fun _ => Prod.ext rfl (mul_inv_cancel_left _ _) }
  let Φ : CoprodI H →* Equiv.Perm ((CoprodI H ⧸ K) × P) :=
    CoprodI.lift fun i => (MulAut.conj (B i)).toMonoidHom.comp ((trivAct K P).comp CoprodI.of)
  have hΦof : ∀ i (h : H i) x a, Φ (CoprodI.of h) (x, a) =
      (CoprodI.of h • x, b i (CoprodI.of h • x) * ((b i x)⁻¹ * a)) := fun i h x a => by
    simp only [Φ, CoprodI.lift_of]; rfl
  have h1 : ∀ g x a, (Φ g (x, a)).1 = g • x ∧ (Φ g (x, a)).2 = (Φ g (x, 1)).2 * a ∧
      s (g • x) * (π (Φ g (x, a)).2 : CoprodI H) = g * (s x * π a) := by
    intro g
    induction g using CoprodI.induction_on with
    | one => intro x a; simp
    | of i h =>
      intro x a
      rw [hΦof, hΦof]
      refine ⟨rfl, by simp [mul_assoc], ?_⟩
      change s (CoprodI.of h • x) * ((π (b i (CoprodI.of h • x) * ((b i x)⁻¹ * a)) : K) : _) = _
      rw [map_mul π, map_mul π, map_inv π (b i x), Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        ← mul_assoc, hb, hy2, ← hb i x]
      group
    | mul g g' ih ih' =>
      intro x a
      obtain ⟨e1, e2, e3⟩ := ih' x a
      obtain ⟨f1, f2, f3⟩ := ih (g' • x) (Φ g' (x, a)).2
      have hp : ∀ a', Φ (g * g') (x, a') = Φ g (g' • x, (Φ g' (x, a')).2) := fun a' => by
        rw [map_mul, Equiv.Perm.mul_apply, ← (ih' x a').1]
      refine ⟨by rw [hp, f1, mul_smul], ?_, ?_⟩
      · rw [hp, hp, f2, e2, (ih (g' • x) (Φ g' (x, 1)).2).2.1, mul_assoc]
      · rw [hp, mul_smul, f3, e3, mul_assoc]
  let pt : CoprodI H ⧸ K := ((1 : CoprodI H) : CoprodI H ⧸ K)
  have hpt : ∀ k : K, (k : CoprodI H) • pt = pt := fun k => by
    change (((k : CoprodI H) * 1 : CoprodI H) : CoprodI H ⧸ K) = _
    exact QuotientGroup.eq.2 (by simp)
  let φ : K →* P := MonoidHom.mk' (fun k => (Φ k (pt, 1)).2) fun k k' => by
    have e : Φ (k' : CoprodI H) (pt, 1) = (pt, (Φ k' (pt, 1)).2) :=
      Prod.ext ((h1 _ _ _).1.trans (hpt k')) rfl
    change (Φ ((k : CoprodI H) * k') (pt, 1)).2 = _
    rw [map_mul, Equiv.Perm.mul_apply, e, (h1 _ _ _).2.1]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro k hk
    have h2 := (h1 k pt 1).2.2
    rw [hpt] at h2
    have h3 : (Φ k (pt, 1)).2 = 1 := hk
    rw [h3] at h2
    simpa using h2
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hφ).symm

end

/-- The basis of a finitely generated free group is finite. -/
theorem finite_generators (G : Type) [Group G] [IsFreeGroup G] [Group.FG G] :
    Finite (IsFreeGroup.Generators G) := by
  classical
  obtain ⟨-, S, -, hS⟩ := Group.fg_iff'.1 (inferInstance : Group.FG G)
  let X := IsFreeGroup.Generators G
  let ψ : G →* Multiplicative (X →₀ ℤ) :=
    IsFreeGroup.lift fun x => Multiplicative.ofAdd (Finsupp.single x 1)
  let T : Finset X := S.biUnion fun g => (ψ g).toAdd.support
  have h1 : ∀ g, ((ψ g).toAdd).support ⊆ T := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact Finset.subset_biUnion_of_mem (fun g => (ψ g).toAdd.support) hg
    | one => simp
    | mul a b _ _ ha hb =>
      rw [map_mul, toAdd_mul]
      exact Finsupp.support_add.trans (Finset.union_subset ha hb)
    | inv a _ ha => rw [map_inv, toAdd_inv, Finsupp.support_neg]; exact ha
  refine Finite.of_injective (fun x : X => (⟨x, h1 (IsFreeGroup.of x) ?_⟩ : T)) fun x y h =>
    congrArg Subtype.val h
  simp [ψ]

end InnerAutomorphismsNotClosed
