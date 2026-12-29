import Conjectures.QuadraticApnMaskBound.Degree
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Quadratic APN maps: Walsh coefficients, radicals and the two mask constraints

This file covers Section 1 of `PROOF.md`, except for the degree bound on the mask set (proved in
`QuadraticApnMaskBound.Pfaffian`).

`V` and `Y` are binary vector spaces.  For `F : V → Y` and a mask `b ∈ Y^∨` the alternating form is
`A_b(x,z) = b(F(x+z) + F(x) + F(z) + F(0))`, with radical `K_b`.  We prove

* the Walsh square formula `W_{b∘F}(a)^2 = |V| ∑_{x ∈ K_b} (-1)^{b(F x + F 0) + a x}`;
* for `|V| = 2^(2m)`: `b ∘ F` is bent iff `K_b = 0`; hence the non-bent masks are exactly the
  nonzero members of `E = {b : d_b > 0}`;
* for APN `F` with `|V| = |Y|`: each nonzero `x` lies in exactly one `K_b` with `b ≠ 0`, the
  radicals of distinct nonzero masks meet only in `0`, and `∑_{b ∈ E∖0} (2^{d_b} - 1) = |V| - 1`
  (equation (1)).
-/

set_option linter.unusedSectionVars false

namespace QuadraticApnMaskBound

open Finset Classical

variable {V Y : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup Y] [Module (ZMod 2) Y]

/-- The symmetric map `(x, z) ↦ F(x+z) + F(x) + F(z) + F(0)`. -/
def polarMap (F : V → Y) (x z : V) : Y := F (x + z) + F x + F z + F 0

/-- `F` is quadratic (algebraic degree at most two): its polar map is additive in the first
argument (it is then biadditive by symmetry). -/
def IsQuadratic (F : V → Y) : Prop :=
  ∀ x y z, polarMap F (x + y) z = polarMap F x z + polarMap F y z

/-- `F` is almost perfect nonlinear: for each `x ≠ 0` every value of `F(z+x) + F(z)` occurs at
most twice. -/
def IsAPN [Fintype V] (F : V → Y) : Prop :=
  ∀ x : V, x ≠ 0 → ∀ y : Y, (univ.filter fun z => F (z + x) + F z = y).card ≤ 2

/-- The alternating form `A_b(x,z) = b(F(x+z)+F(x)+F(z)+F(0))`. -/
def form (F : V → Y) (b : Module.Dual (ZMod 2) Y) (x z : V) : ZMod 2 := b (polarMap F x z)

/-- The radical `K_b` of `A_b`. -/
noncomputable def rad [Fintype V] (F : V → Y) (b : Module.Dual (ZMod 2) Y) : Finset V :=
  univ.filter fun x => ∀ z, form F b x z = 0

lemma mem_rad [Fintype V] {F : V → Y} {b : Module.Dual (ZMod 2) Y} {x : V} :
    x ∈ rad F b ↔ ∀ z, form F b x z = 0 := by
  simp [rad]

noncomputable instance instFintypeDual [Fintype Y] : Fintype (Module.Dual (ZMod 2) Y) :=
  Fintype.ofInjective (fun b : Module.Dual (ZMod 2) Y => (b : Y → ZMod 2)) DFunLike.coe_injective

/-- The mask set `E = {b ∈ Y^∨ : d_b > 0}` (it contains `0`). -/
noncomputable def maskSet [Fintype V] [Fintype Y] (F : V → Y) : Finset (Module.Dual (ZMod 2) Y) :=
  univ.filter fun b => rad F b ≠ {0}

/-- The sign `(-1)^c` of a binary value. -/
def sgn (c : ZMod 2) : ℤ := (-1) ^ c.val

/-- The unnormalized Walsh coefficient `∑_x (-1)^{f(x) + a(x)}`. -/
def walsh [Fintype V] (f : V → ZMod 2) (a : Module.Dual (ZMod 2) V) : ℤ := ∑ x, sgn (f x + a x)

/-- A Boolean function on a space of dimension `2m` is bent when all its Walsh coefficients have
absolute value `2^m`. -/
def IsBent [Fintype V] (m : ℕ) (f : V → ZMod 2) : Prop :=
  ∀ a : Module.Dual (ZMod 2) V, |walsh f a| = 2 ^ m

/-- The nonzero masks `b` whose component `b ∘ F` is not bent: the set `N_F`. -/
noncomputable def nonBent [Fintype V] [Fintype Y] (m : ℕ) (F : V → Y) :
    Finset (Module.Dual (ZMod 2) Y) :=
  univ.filter fun b => b ≠ 0 ∧ ¬ IsBent m (fun x => b (F x))

lemma sgn_add (c d : ZMod 2) : sgn (c + d) = sgn c * sgn d := by
  fin_cases c <;> fin_cases d <;> decide

@[simp] lemma sgn_zero : sgn 0 = 1 := rfl

lemma sgn_self (c : ZMod 2) : sgn (c + c) = 1 := by rw [zmod2_add_self]; rfl

lemma add_self_Y (y : Y) : y + y = 0 := ZModModule.add_self y

lemma polarMap_comm (F : V → Y) (x z : V) : polarMap F x z = polarMap F z x := by
  unfold polarMap; rw [add_comm x z]; abel

lemma F_add (F : V → Y) (x z : V) : F (x + z) = polarMap F x z + F x + F z + F 0 := by
  unfold polarMap
  have : F (x + z) + F x + F z + F 0 + F x + F z + F 0 =
      F (x + z) + (F x + F x) + (F z + F z) + (F 0 + F 0) := by abel
  rw [this]; simp [add_self_Y]

lemma polarMap_self (F : V → Y) (x : V) : polarMap F x x = 0 := by
  unfold polarMap
  rw [ZModModule.add_self x]
  have : F 0 + F x + F x + F 0 = (F 0 + F 0) + (F x + F x) := by abel
  rw [this]; simp [add_self_Y]

lemma polarMap_zero_left (F : V → Y) (z : V) : polarMap F 0 z = 0 := by
  unfold polarMap
  have : F (0 + z) + F 0 + F z + F 0 = (F z + F z) + (F 0 + F 0) := by rw [zero_add]; abel
  rw [this]; simp [add_self_Y]

/-- The sum of signs of an additive binary function. -/
lemma sum_sgn_additive [Fintype V] (ψ : V → ZMod 2) (hψ : ∀ x y, ψ (x + y) = ψ x + ψ y) :
    ∑ x, sgn (ψ x) = if ∀ x, ψ x = 0 then (Fintype.card V : ℤ) else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨x0, hx0⟩ := h
    have h1 : ∑ x, sgn (ψ (x + x0)) = ∑ x, sgn (ψ x) :=
      Fintype.sum_equiv (Equiv.addRight x0) _ _ (fun _ => rfl)
    have h2 : ∑ x, sgn (ψ (x + x0)) = -∑ x, sgn (ψ x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hψ, sgn_add, zmod2_eq_one hx0]
      rw [show sgn 1 = -1 from rfl]; ring
    linarith

section Quadratic

variable {F : V → Y} (hq : IsQuadratic F)
include hq

lemma polarMap_add_right (x y z : V) :
    polarMap F x (y + z) = polarMap F x y + polarMap F x z := by
  rw [polarMap_comm, hq, polarMap_comm F y, polarMap_comm F z]

lemma form_add_left (b : Module.Dual (ZMod 2) Y) (x y z : V) :
    form F b (x + y) z = form F b x z + form F b y z := by
  simp [form, hq x y z]

lemma form_add_right (b : Module.Dual (ZMod 2) Y) (x y z : V) :
    form F b x (y + z) = form F b x y + form F b x z := by
  simp [form, polarMap_add_right hq]

lemma form_comm (b : Module.Dual (ZMod 2) Y) (x z : V) : form F b x z = form F b z x := by
  simp [form, polarMap_comm]

variable [Fintype V]

lemma zero_mem_rad (b : Module.Dual (ZMod 2) Y) : (0 : V) ∈ rad F b := by
  simp only [rad, Finset.mem_filter, Finset.mem_univ, true_and]
  intro z; simp [form, polarMap_zero_left]

lemma add_mem_rad {b : Module.Dual (ZMod 2) Y} {x y : V} (hx : x ∈ rad F b) (hy : y ∈ rad F b) :
    x + y ∈ rad F b := by
  simp only [rad, mem_filter, mem_univ, true_and] at *
  intro z; rw [form_add_left hq, hx z, hy z, add_zero]

/-- The Walsh square formula of Section 1. -/
theorem walsh_sq (b : Module.Dual (ZMod 2) Y) (a : Module.Dual (ZMod 2) V) :
    walsh (fun x => b (F x)) a ^ 2 =
      (Fintype.card V : ℤ) * ∑ x ∈ rad F b, sgn (b (F x + F 0) + a x) := by
  have h1 : walsh (fun x => b (F x)) a ^ 2 =
      ∑ z, ∑ x, sgn (b (F x) + a x) * sgn (b (F (x + z)) + a (x + z)) := by
    rw [walsh, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset V)) (t := (univ : Finset V))
      (f := fun z x => sgn (b (F x) + a x) * sgn (b (F (x + z)) + a (x + z)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Fintype.sum_equiv (Equiv.addLeft x)
      (fun z => sgn (b (F x) + a x) * sgn (b (F (x + z)) + a (x + z)))
      (fun y => sgn (b (F x) + a x) * sgn (b (F y) + a y)) (fun _ => rfl)).symm
  have h2 : ∀ x z, sgn (b (F x) + a x) * sgn (b (F (x + z)) + a (x + z)) =
      sgn (b (F z + F 0) + a z) * sgn (form F b x z) := by
    intro x z
    rw [← sgn_add, ← sgn_add, F_add F x z]
    simp only [map_add, form]
    congr 1
    generalize b (polarMap F x z) = p
    generalize b (F x) = u; generalize b (F z) = v; generalize b (F 0) = w
    generalize a x = s; generalize a z = t
    revert p u v w s t; decide
  rw [h1]
  simp_rw [h2, ← Finset.mul_sum]
  rw [rad, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sum_sgn_additive (fun x => form F b x z) (fun x y => form_add_left hq b x y z)]
  have : (∀ x, form F b x z = 0) ↔ ∀ x, form F b z x = 0 := by
    simp only [form_comm hq b _ z]
  simp only [this]
  split_ifs <;> ring

/-- The radical as a subspace. -/
noncomputable def radSub (b : Module.Dual (ZMod 2) Y) : Submodule (ZMod 2) V where
  carrier := {x | x ∈ rad F b}
  zero_mem' := zero_mem_rad hq b
  add_mem' := add_mem_rad hq
  smul_mem' := by
    intro c x hx
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> first | (left; rfl) | (right; rfl)
    rcases hc with rfl | rfl
    · rw [zero_smul]; exact zero_mem_rad hq b
    · rw [one_smul]; exact hx

/-- For `|V| = 2^(2m)`, the component `b ∘ F` is bent iff `K_b = 0`. -/
theorem isBent_iff (m : ℕ) (hV : Fintype.card V = 2 ^ (2 * m)) (b : Module.Dual (ZMod 2) Y) :
    IsBent m (fun x => b (F x)) ↔ rad F b = {0} := by
  constructor
  · intro hb
    by_contra hne
    obtain ⟨x0, hx0, hx0ne⟩ : ∃ x ∈ rad F b, x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.eq_singleton_iff_unique_mem.2 ⟨zero_mem_rad hq b, hcon⟩)
    -- the linear functional `x ↦ b(F x + F 0)` on the radical
    let ψ0 : radSub hq b →+ ZMod 2 :=
      AddMonoidHom.mk' (fun x => b (F x + F 0)) (by
        intro x y
        have hx := x.2
        change (x : V) ∈ rad F b at hx
        rw [mem_rad] at hx
        simp only [form] at hx
        show b (F ((x : V) + (y : V)) + F 0) = b (F x + F 0) + b (F y + F 0)
        rw [F_add F (x : V) y]
        simp only [map_add, hx y]
        generalize b (F x) = u; generalize b (F y) = v; generalize b (F 0) = w
        clear hx
        revert u v w; decide)
    obtain ⟨a, ha⟩ := LinearMap.exists_extend (AddMonoidHom.toZModLinearMap 2 ψ0)
    have haK : ∀ x ∈ rad F b, a x = b (F x + F 0) := by
      intro x hx
      have := congrArg (fun g => g (⟨x, hx⟩ : radSub hq b)) ha
      simpa [ψ0] using this
    have hW := walsh_sq hq b a
    have hsum : ∑ x ∈ rad F b, sgn (b (F x + F 0) + a x) = (rad F b).card := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun x hx => by rw [haK x hx, sgn_self])]
      simp
    rw [hsum] at hW
    have hcard : 2 ≤ (rad F b).card := by
      have : ({0, x0} : Finset V) ⊆ rad F b := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact zero_mem_rad hq b
        · exact hx0
      have h2 := Finset.card_le_card this
      rwa [Finset.card_pair (Ne.symm hx0ne)] at h2
    have hb' := hb a
    have : walsh (fun x => b (F x)) a ^ 2 = (2 : ℤ) ^ (2 * m) := by
      rw [← sq_abs, hb', ← pow_mul, mul_comm]
    rw [this, hV] at hW
    have hpos : (0 : ℤ) < 2 ^ (2 * m) := by positivity
    push_cast at hW
    nlinarith
  · intro h a
    have hW := walsh_sq hq b a
    rw [h, Finset.sum_singleton, hV, add_self_Y, map_zero, map_zero, add_zero, sgn_zero,
      mul_one] at hW
    have hsq : |walsh (fun x => b (F x)) a| ^ 2 = ((2 : ℤ) ^ m) ^ 2 := by
      rw [sq_abs, hW, ← pow_mul, mul_comm]; push_cast; ring
    exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 hsq

/-- The non-bent masks are the nonzero members of `E`. -/
theorem nonBent_eq [Fintype Y] (m : ℕ) (hV : Fintype.card V = 2 ^ (2 * m)) :
    nonBent m F = (maskSet F).erase 0 := by
  ext b
  simp only [nonBent, maskSet, mem_filter, mem_univ, true_and, mem_erase, isBent_iff hq m hV]

end Quadratic

/-- A nonzero functional vanishes on exactly half of the space. -/
lemma two_mul_card_ker [Fintype Y] {b : Module.Dual (ZMod 2) Y} (hb : b ≠ 0) :
    2 * (univ.filter fun y => b y = 0).card = Fintype.card Y := by
  obtain ⟨y1, hy1⟩ : ∃ y, b y ≠ 0 := by
    by_contra h; push Not at h; exact hb (LinearMap.ext h)
  have hy1' : b y1 = 1 := zmod2_eq_one hy1
  have htr : (univ.filter fun y => b y = 1).card = (univ.filter fun y => b y = 0).card := by
    refine Finset.card_bij (fun y _ => y + y1) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [map_add, hy, hy1']; decide
    · intro y _ z _ h; simpa using h
    · intro z hz
      refine ⟨z + y1, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hz ⊢
        rw [map_add, hz, hy1']; decide
      · rw [add_assoc, add_self_Y, add_zero]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset Y)) (fun y => b y = 0)
  have hne : (univ.filter fun y => ¬ b y = 0) = univ.filter fun y => b y = 1 := by
    ext y; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact zmod2_eq_one
    · intro h; rw [h]; decide
  rw [hne, htr, card_univ] at hsplit
  omega

section APN

variable [Fintype V] [Fintype Y] {F : V → Y} (hq : IsQuadratic F) (hapn : IsAPN F)
include hq hapn

/-- For `x ≠ 0`, `F(x+z)+F(x)+F(z)+F(0) = 0` exactly for `z ∈ {0, x}`. -/
lemma polarMap_eq_zero_iff {x : V} (hx : x ≠ 0) (z : V) :
    polarMap F x z = 0 ↔ z = 0 ∨ z = x := by
  set T := univ.filter fun z => F (z + x) + F z = F x + F 0 with hT
  have hsub : ({0, x} : Finset V) ⊆ T := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    simp only [hT, mem_filter, mem_univ, true_and]
    rcases hy with rfl | rfl
    · rw [zero_add]
    · rw [ZModModule.add_self, add_comm]
  have heq : T = {0, x} := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair (Ne.symm hx)]; exact hapn x hx _
  have hiff : polarMap F x z = 0 ↔ z ∈ T := by
    simp only [hT, mem_filter, mem_univ, true_and, polarMap, add_comm z x]
    constructor
    · intro h
      have : F (x + z) + F z = (F (x + z) + F x + F z + F 0) + F x + F 0 := by
        have : F (x + z) + F x + F z + F 0 + F x + F 0 =
            F (x + z) + F z + (F x + F x) + (F 0 + F 0) := by abel
        rw [this]; simp [add_self_Y]
      rw [this, h, zero_add]
    · intro h
      have : F (x + z) + F x + F z + F 0 = (F (x + z) + F z) + (F x + F 0) := by abel
      rw [this, h, add_self_Y]
  rw [hiff, heq]; simp

/-- The derivative image `{F(x+z)+F(x)+F(z)+F(0) : z ∈ V}` has exactly `|V|/2` elements. -/
lemma two_mul_card_image {x : V} (hx : x ≠ 0) :
    2 * (univ.image (polarMap F x)).card = Fintype.card V := by
  rw [← card_univ, Finset.card_eq_sum_card_image (polarMap F x) univ]
  rw [Finset.sum_congr rfl (g := fun _ => 2) ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  intro u hu
  obtain ⟨z0, -, rfl⟩ := Finset.mem_image.1 hu
  have : (univ.filter fun z => polarMap F x z = polarMap F x z0) = {z0, z0 + x} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    have : polarMap F x z = polarMap F x z0 ↔ polarMap F x (z + z0) = 0 := by
      rw [polarMap_add_right hq]
      constructor
      · intro h; rw [h, add_self_Y]
      · intro h
        have := congrArg (· + polarMap F x z0) h
        simpa [add_assoc, add_self_Y] using this
    rw [this, polarMap_eq_zero_iff hq hapn hx]
    constructor
    · rintro (h | h)
      · left; have := congrArg (· + z0) h; simpa [add_assoc, ZModModule.add_self] using this
      · right; have := congrArg (· + z0) h
        simpa [add_assoc, ZModModule.add_self, add_comm x z0] using this
    · rintro (rfl | rfl)
      · left; exact ZModModule.add_self _
      · right; rw [add_comm z0 x, add_assoc, ZModModule.add_self, add_zero]
  rw [this, Finset.card_pair]
  intro h
  apply hx
  have := congrArg (z0 + ·) h
  exact (by simpa [← add_assoc, ZModModule.add_self] using this : (0 : V) = x).symm

/-- The derivative `z ↦ F(x+z)+F(x)+F(z)+F(0)` as a linear map. -/
noncomputable def derivLin (x : V) : V →ₗ[ZMod 2] Y :=
  AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' (polarMap F x) (polarMap_add_right hq x))

omit hapn in
lemma mem_rad_iff_range (x : V) (b : Module.Dual (ZMod 2) Y) :
    x ∈ rad F b ↔ ∀ y ∈ LinearMap.range (derivLin hq x), b y = 0 := by
  rw [mem_rad]
  simp only [form, LinearMap.mem_range]
  constructor
  · rintro h y ⟨z, rfl⟩; exact h z
  · intro h z; exact h _ ⟨z, rfl⟩

omit hapn in
lemma mem_range_iff (x : V) (y : Y) :
    y ∈ LinearMap.range (derivLin hq x) ↔ y ∈ univ.image (polarMap F x) := by
  simp only [LinearMap.mem_range, mem_image, mem_univ, true_and]; rfl

/-- A nonzero mask whose radical contains `x ≠ 0` vanishes exactly on the derivative image. -/
lemma ker_eq_range (hVY : Fintype.card V = Fintype.card Y) {x : V} (hx : x ≠ 0) {b : Module.Dual (ZMod 2) Y} (hb : b ≠ 0)
    (hxb : x ∈ rad F b) (y : Y) : b y = 0 ↔ y ∈ LinearMap.range (derivLin hq x) := by
  have hvan := (mem_rad_iff_range hq x b).1 hxb
  have hcardR := two_mul_card_image hq hapn hx
  have hsub : univ.image (polarMap F x) ⊆ univ.filter fun y => b y = 0 := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and]
    exact hvan y ((mem_range_iff hq x y).2 hy)
  have hcard := two_mul_card_ker hb
  have hle : (univ.filter fun y => b y = 0).card ≤ (univ.image (polarMap F x)).card := by
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  rw [mem_range_iff, heq]; simp

/-- Uniqueness: two nonzero masks whose radicals share a nonzero vector are equal. -/
theorem mask_eq_of_mem_rad (hVY : Fintype.card V = Fintype.card Y) {x : V} (hx : x ≠ 0) {b b' : Module.Dual (ZMod 2) Y} (hb : b ≠ 0)
    (hxb : x ∈ rad F b) (hb' : b' ≠ 0) (hxb' : x ∈ rad F b') : b = b' := by
  apply LinearMap.ext
  intro y
  have h1 := ker_eq_range hq hapn hVY hx hb hxb y
  have h2 := ker_eq_range hq hapn hVY hx hb' hxb' y
  by_cases hy : y ∈ LinearMap.range (derivLin hq x)
  · rw [h1.2 hy, h2.2 hy]
  · have e1 : b y ≠ 0 := fun h => hy (h1.1 h)
    have e2 : b' y ≠ 0 := fun h => hy (h2.1 h)
    rw [zmod2_eq_one e1, zmod2_eq_one e2]

/-- Existence: each nonzero `x` lies in the radical of some nonzero mask. -/
theorem exists_mask_of_ne_zero (hVY : Fintype.card V = Fintype.card Y) {x : V} (hx : x ≠ 0) :
    ∃ b : Module.Dual (ZMod 2) Y, b ≠ 0 ∧ x ∈ rad F b := by
  have hcardR := two_mul_card_image hq hapn hx
  have hnt : ∃ y, y ∉ LinearMap.range (derivLin hq x) := by
    by_contra h
    push Not at h
    have : univ.image (polarMap F x) = univ := by
      ext y; simp only [mem_univ, iff_true]; exact (mem_range_iff hq x y).1 (h y)
    rw [this, card_univ, ← hVY] at hcardR
    have : 0 < Fintype.card V := Fintype.card_pos
    omega
  obtain ⟨y0, hy0⟩ := hnt
  obtain ⟨b, hb, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy0 inferInstance
  refine ⟨b, fun h => hb (by rw [h]; rfl), ?_⟩
  rw [mem_rad_iff_range hq]
  intro y hy
  have : b y ∈ (LinearMap.range (derivLin hq x)).map b := Submodule.mem_map_of_mem hy
  rw [hmap] at this
  exact this

/-- Each nonzero `x` lies in the radical of exactly one nonzero mask. -/
theorem existsUnique_rad (hVY : Fintype.card V = Fintype.card Y) {x : V} (hx : x ≠ 0) :
    ∃! b : Module.Dual (ZMod 2) Y, b ≠ 0 ∧ x ∈ rad F b := by
  obtain ⟨b, hb, hxb⟩ := exists_mask_of_ne_zero hq hapn hVY hx
  exact ⟨b, ⟨hb, hxb⟩, fun b' ⟨hb', hxb'⟩ => mask_eq_of_mem_rad hq hapn hVY hx hb' hxb' hb hxb⟩

/-- Radicals of distinct nonzero masks meet only in `0` (first half of equation (1)). -/
theorem rad_disjoint (hVY : Fintype.card V = Fintype.card Y) {b b' : Module.Dual (ZMod 2) Y} (hb : b ≠ 0) (hb' : b' ≠ 0) (hne : b ≠ b')
    {x : V} (hxb : x ∈ rad F b) (hxb' : x ∈ rad F b') : x = 0 := by
  by_contra hx
  exact hne (mask_eq_of_mem_rad hq hapn hVY hx hb hxb hb' hxb')

/-- The covering identity `∑_{b ∈ E ∖ 0} (|K_b| - 1) = |V| - 1` (second half of equation (1)). -/
theorem sum_rad_card (hVY : Fintype.card V = Fintype.card Y) :
    ∑ b ∈ (maskSet F).erase 0, ((rad F b).card - 1) = Fintype.card V - 1 := by
  have hcard1 : ∀ b, (rad F b).card - 1 = ((rad F b).erase 0).card := by
    intro b; rw [Finset.card_erase_of_mem (zero_mem_rad hq b)]
  simp_rw [hcard1]
  have hsub : (maskSet F).erase 0 ⊆ univ.erase 0 := fun b hb => by
    simp only [mem_erase, mem_univ, and_true] at hb ⊢; exact hb.1
  rw [Finset.sum_subset hsub (fun b hb hbn => by
    simp only [mem_erase, maskSet, mem_filter, mem_univ, true_and, not_and, not_not,
      and_true] at hb hbn
    rw [hbn hb]; simp)]
  have h2 : ∀ b ∈ (univ.erase (0 : Module.Dual (ZMod 2) Y)), ((rad F b).erase 0).card =
      ∑ x ∈ univ.erase (0 : V), if x ∈ rad F b then 1 else 0 := by
    intro b _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext x; simp [and_comm]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  have h3 : ∀ x ∈ univ.erase (0 : V),
      (∑ b ∈ (univ.erase (0 : Module.Dual (ZMod 2) Y)), if x ∈ rad F b then 1 else 0) = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_erase.1 hx).1
    rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
    obtain ⟨b, ⟨hb, hxb⟩, huniq⟩ := existsUnique_rad hq hapn hVY hx0
    refine ⟨b, ?_⟩
    ext b'
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_singleton]
    constructor
    · rintro ⟨hb', hxb'⟩; exact huniq b' ⟨hb', hxb'⟩
    · rintro rfl; exact ⟨hb, hxb⟩
  rw [Finset.sum_congr rfl h3]
  simp [Finset.card_erase_of_mem]

end APN

end QuadraticApnMaskBound
