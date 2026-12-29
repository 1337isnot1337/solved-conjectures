import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Group

/-!
# Permutational wreath products

`Wr X S P` is the group `S ^ X ⋊ P` for a group `P` that acts on `X`.  If `S` is a nonabelian
simple group, a subgroup normalized by `S ^ X` contains the factor with index `y` as soon as it has
an element that moves `y`, or an element of `S ^ X` with a nontrivial `y`-coordinate.
-/

namespace JustInfiniteCommensuratorTypes

/-- The wreath product `S ^ X ⋊ P`, where `P` permutes the coordinates. -/
abbrev Wr (X S P : Type) [Group S] [Group P] [MulAction P X] : Type :=
  (X → S) ⋊[(mulAutArrow : P →* MulAut (X → S))] P

/-- `u` lies in the factor of `S ^ X` with index `y`. -/
def Supp {X S : Type} [One S] (y : X) (u : X → S) : Prop := ∀ z, z ≠ y → u z = 1

theorem supp_mulSingle {X S : Type} [One S] [DecidableEq X] (y : X) (s : S) :
    Supp y (Pi.mulSingle y s : X → S) := fun _ hz => by simp [Pi.mulSingle_eq_of_ne hz]

theorem Supp.eq_mulSingle {X S : Type} [One S] [DecidableEq X] {y : X} {u : X → S}
    (h : Supp y u) : u = Pi.mulSingle y (u y) := by
  ext z
  by_cases hz : z = y
  · subst hz; simp
  · rw [h z hz, Pi.mulSingle_eq_of_ne hz]

namespace Wr

open SemidirectProduct

variable {X S P : Type} [Group S] [Group P] [MulAction P X]

theorem mul_left_apply (e f : Wr X S P) (y : X) :
    (e * f).left y = e.left y * f.left (e.right⁻¹ • y) := rfl

theorem inv_left_apply (e : Wr X S P) (y : X) : (e⁻¹).left y = (e.left (e.right • y))⁻¹ := by
  rw [SemidirectProduct.inv_left]
  change (e.left⁻¹) (e.right⁻¹⁻¹ • y) = _
  rw [inv_inv]; rfl

theorem eq_inl {e : Wr X S P} (h : e.right = 1) : e = inl e.left :=
  SemidirectProduct.ext rfl h

theorem conj_inl (e : Wr X S P) (u : X → S) : e * inl u * e⁻¹ =
    inl fun y => e.left y * u (e.right⁻¹ • y) * (e.left y)⁻¹ := by
  refine SemidirectProduct.ext (funext fun y => ?_) (by simp)
  rw [mul_left_apply, mul_left_apply, inv_left_apply]
  simp

theorem conj_supp (e : Wr X S P) {u : X → S} {y : X} (hu : Supp y u) :
    ∃ v, Supp (e.right • y) v ∧ e * inl u * e⁻¹ = inl v :=
  ⟨_, fun z hz => by rw [hu _ fun h => hz (by rw [← h, smul_inv_smul])]; simp, conj_inl e u⟩

theorem inv_conj_inl (e : Wr X S P) (u : X → S) : e⁻¹ * inl u * e =
    inl fun y => (e.left (e.right • y))⁻¹ * u (e.right • y) * e.left (e.right • y) := by
  have := conj_inl e⁻¹ u
  rw [inv_inv] at this
  rw [this]
  congr 1
  funext y
  rw [inv_left_apply]
  simp

variable [IsSimpleGroup S] {N : Subgroup (Wr X S P)}

/-- The elements of `S` whose image in the factor with index `y` lies in `N`. -/
theorem single_mem_of_ne [DecidableEq X] (hN : ∀ t, ∀ n ∈ N, inl t * n * (inl t)⁻¹ ∈ N) {y : X}
    {s : S} (hs : s ≠ 1) (h : inl (Pi.mulSingle y s) ∈ N) (s' : S) :
    inl (Pi.mulSingle y s') ∈ N := by
  let K : Subgroup S := N.comap (inl.comp (MonoidHom.mulSingle (fun _ : X => S) y))
  have hK : K.Normal := ⟨fun a ha b => by
    change inl (Pi.mulSingle y (b * a * b⁻¹)) ∈ N
    have := hN (Pi.mulSingle y b) _ ha
    change inl (Pi.mulSingle y b) * inl (Pi.mulSingle y a) * _ ∈ N at this
    rwa [← map_inv, ← map_mul, ← map_mul, ← Pi.mulSingle_inv, ← Pi.mulSingle_mul,
      ← Pi.mulSingle_mul] at this⟩
  have hK1 : K = ⊤ := hK.eq_bot_or_eq_top.resolve_left fun hb => hs (by
    have : s ∈ K := h
    rwa [hb, Subgroup.mem_bot] at this)
  exact (hK1 ▸ Subgroup.mem_top s' : s' ∈ K)

variable (hS : ∃ a b : S, a * b ≠ b * a)

include hS

theorem exists_not_commute {s : S} (hs : s ≠ 1) : ∃ a : S, a * s * a⁻¹ * s⁻¹ ≠ 1 := by
  by_contra! h
  have hZ : Subgroup.center S = ⊤ :=
    (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top.resolve_left fun hb => hs (by
      have : s ∈ Subgroup.center S := Subgroup.mem_center_iff.2 fun g =>
        mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 (h g))
      rwa [hb, Subgroup.mem_bot] at this)
  obtain ⟨a, b, hab⟩ := hS
  exact hab (Subgroup.mem_center_iff.1 (hZ ▸ Subgroup.mem_top b) a)

theorem mem_of_inl_mem (hN : ∀ t, ∀ n ∈ N, inl t * n * (inl t)⁻¹ ∈ N) {u : X → S} {y : X}
    (hu : u y ≠ 1) (h : inl u ∈ N) {v : X → S} (hv : Supp y v) : inl v ∈ N := by
  classical
  obtain ⟨a, ha⟩ := exists_not_commute hS hu
  rw [hv.eq_mulSingle]
  refine single_mem_of_ne hN ha ?_ _
  have h1 := N.mul_mem (hN (Pi.mulSingle y a) _ h) (N.inv_mem h)
  rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul] at h1
  convert h1 using 2
  funext z
  by_cases hz : z = y
  · subst hz; simp
  · simp [Pi.mulSingle_eq_of_ne hz]

theorem mem_of_moved (hN : ∀ t, ∀ n ∈ N, inl t * n * (inl t)⁻¹ ∈ N) {e : Wr X S P} (he : e ∈ N)
    {y : X} (hy : e.right • y ≠ y) {v : X → S} (hv : Supp y v) : inl v ∈ N := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (1 : S)
  -- the commutator of `a` in the factor `y` with `e`
  have h1 := N.mul_mem (hN (Pi.mulSingle y a) _ he) (N.inv_mem he)
  have h2 : inl (Pi.mulSingle y a) * e * (inl (Pi.mulSingle y a))⁻¹ * e⁻¹ =
      inl (Pi.mulSingle y a) * (e * inl (Pi.mulSingle y a)⁻¹ * e⁻¹) := by
    rw [map_inv]; group
  rw [h2, conj_inl, ← map_mul] at h1
  refine mem_of_inl_mem hS hN (y := y) ?_ h1 hv
  have h3 : e.right⁻¹ • y ≠ y := fun h => hy (by rw [← h, smul_inv_smul, h])
  simpa [Pi.mulSingle_eq_of_ne h3] using ha

omit hS [IsSimpleGroup S] in
theorem inl_mem [Finite X] (h : ∀ y v, Supp y v → inl v ∈ N) (u : X → S) : inl u ∈ N := by
  classical
  have : u ∈ N.comap (inl : (X → S) →* Wr X S P) :=
    Subgroup.pi_mem_of_mulSingle_mem u fun y => h y _ (supp_mulSingle y _)
  exact this

end Wr

end JustInfiniteCommensuratorTypes
