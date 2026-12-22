import Conjectures.PermExpandersAccounting
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wreath Products, Maróti's Classification, and Johnson Clique Recovery (`primitive.md`)

Formalizes the group-theoretic and combinatorial core of `results/permutation-group-expanders/primitive.md`:
1. Wreath product `WreathProd r t = Sym(r) ≀ Sym(t)` and its product action `wreathProdHom r t k`
   on `Fin t → {s : Finset (Fin r) // s.card = k}`.
2. Sign-wreath quotient `signWreathHom r t : WreathProd r t →* C2Wreath t` whose kernel is
   EXACTLY the base alternating subgroup `(altBaseHom r t).range = Alt(r)^t`, with
   `|C2Wreath t| = t! * 2^t`.
3. Normal subgroup dichotomy (`normal_subgroup_wreath_dichotomy`, `primitive.md` §3):
   for `r ≥ 5` and `Alt(r)^t ≤ H ≤ WreathProd r t` acting transitively on `Fin t`,
   every normal subgroup `N ◁ H` satisfies `N = ⊥ ∨ Alt(r)^t ≤ N`!
4. Primitivity definition `IsPrimitivePerm` and explicit statement of Maróti's Theorem 1.1
   (`MarotiPrimitiveClassification`, `primitive.md` §1), plus derivation of `r > 63 * t * k`
   (hence `r ≥ 64 ≥ 5`) from the large-block order threshold `|H| > 2 ^ (64 * (clog 2 m)^2)`.
5. Johnson graph common-neighbor clique recovery (`johnson_common_neighbors_cliques`, `primitive.md` §2).
-/

namespace PermExpanders

open scoped BigOperators

/-- Type of `k`-element subsets of `Fin r`. -/
abbrev KSub (r k : ℕ) := {s : Finset (Fin r) // s.card = k}

section WreathProduct

/-- Wreath product `Sym(r) ≀ Sym(t)` represented as pairs `(π, σ)` with
`(π₁, σ₁) * (π₂, σ₂) = (π₁ * π₂, fun i => σ₁ i * σ₂ (π₁⁻¹ i))`. -/
@[ext]
structure WreathProd (r t : ℕ) where
  coord : Equiv.Perm (Fin t)
  fiber : Fin t → Equiv.Perm (Fin r)

instance (r t : ℕ) : Group (WreathProd r t) where
  mul a b := ⟨a.coord * b.coord, fun i => a.fiber i * b.fiber (a.coord⁻¹ i)⟩
  one := ⟨1, fun _ => 1⟩
  inv a := ⟨a.coord⁻¹, fun i => (a.fiber (a.coord i))⁻¹⟩
  mul_assoc a b c := by
    apply WreathProd.ext
    · exact mul_assoc a.coord b.coord c.coord
    · funext i
      change (a.fiber i * b.fiber (a.coord⁻¹ i)) * c.fiber ((a.coord * b.coord)⁻¹ i) =
        a.fiber i * (b.fiber (a.coord⁻¹ i) * c.fiber (b.coord⁻¹ (a.coord⁻¹ i)))
      rw [mul_inv_rev, Equiv.Perm.mul_apply, mul_assoc]
  one_mul a := by
    apply WreathProd.ext
    · exact one_mul a.coord
    · funext i
      change 1 * a.fiber ((1 : Equiv.Perm (Fin t))⁻¹ i) = a.fiber i
      simp
  mul_one a := by
    apply WreathProd.ext
    · exact mul_one a.coord
    · funext i
      change a.fiber i * 1 = a.fiber i
      exact mul_one _
  inv_mul_cancel a := by
    apply WreathProd.ext
    · exact inv_mul_cancel a.coord
    · funext i
      change (a.fiber (a.coord i))⁻¹ * a.fiber (a.coord⁻¹⁻¹ i) = 1
      rw [inv_inv, inv_mul_cancel]

@[simp] lemma WreathProd.mul_coord {r t : ℕ} (a b : WreathProd r t) :
    (a * b).coord = a.coord * b.coord := rfl
@[simp] lemma WreathProd.mul_fiber {r t : ℕ} (a b : WreathProd r t) (i : Fin t) :
    (a * b).fiber i = a.fiber i * b.fiber (a.coord⁻¹ i) := rfl
@[simp] lemma WreathProd.one_coord {r t : ℕ} : (1 : WreathProd r t).coord = 1 := rfl
@[simp] lemma WreathProd.one_fiber {r t : ℕ} (i : Fin t) : (1 : WreathProd r t).fiber i = 1 := rfl
@[simp] lemma WreathProd.inv_coord {r t : ℕ} (a : WreathProd r t) :
    a⁻¹.coord = a.coord⁻¹ := rfl
@[simp] lemma WreathProd.inv_fiber {r t : ℕ} (a : WreathProd r t) (i : Fin t) :
    a⁻¹.fiber i = (a.fiber (a.coord i))⁻¹ := rfl

instance (r t : ℕ) : Fintype (WreathProd r t) :=
  Fintype.ofEquiv (Equiv.Perm (Fin t) × (Fin t → Equiv.Perm (Fin r)))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun w => (w.coord, w.fiber)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma card_wreathProd (r t : ℕ) :
    Fintype.card (WreathProd r t) = t.factorial * (r.factorial) ^ t := by
  have h1 : Fintype.card (WreathProd r t) =
      Fintype.card (Equiv.Perm (Fin t) × (Fin t → Equiv.Perm (Fin r))) :=
    Fintype.card_congr
      { toFun := fun w => (w.coord, w.fiber)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
  simp [Fintype.card_perm, Fintype.card_fin]

/-- Product action of `WreathProd r t` on `Fin t → KSub r k` (`primitive.md` §1). -/
def wreathProdHom (r t k : ℕ) : WreathProd r t →* Equiv.Perm (Fin t → KSub r k) where
  toFun w :=
    { toFun := fun f i => ⟨(f (w.coord⁻¹ i)).1.image (w.fiber i), by
        rw [Finset.card_image_of_injective _ (w.fiber i).injective, (f (w.coord⁻¹ i)).2]⟩
      invFun := fun f i => ⟨(f (w.coord i)).1.image (w.fiber (w.coord i)).symm, by
        rw [Finset.card_image_of_injective _ (w.fiber (w.coord i)).symm.injective, (f (w.coord i)).2]⟩
      left_inv := fun f => by
        funext i; apply Subtype.ext; ext x
        simp [Finset.mem_image]
      right_inv := fun f => by
        funext i; apply Subtype.ext; ext x
        simp [Finset.mem_image] }
  map_one' := by
    apply Equiv.ext; intro f; funext i; apply Subtype.ext; ext x
    simp
  map_mul' a b := by
    apply Equiv.ext; intro f; funext i; apply Subtype.ext; ext x
    change x ∈ ((f ((a.coord * b.coord)⁻¹ i)).1.image (a.fiber i * b.fiber (a.coord⁻¹ i))) ↔
      x ∈ ((f (b.coord⁻¹ (a.coord⁻¹ i))).1.image (b.fiber (a.coord⁻¹ i))).image (a.fiber i)
    rw [Finset.image_image]
    simp [mul_inv_rev, Function.comp_def, Equiv.Perm.mul_apply]

/-- For `1 ≤ k` and `2 * k < r`, the product action `wreathProdHom r t k` is injective. -/
theorem wreathProdHom_injective {r t k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < r) :
    Function.Injective (wreathProdHom r t k) := by
  classical
  rw [injective_iff_map_eq_one]
  intro w hw
  have hact : ∀ (f : Fin t → KSub r k) (i : Fin t),
      (f (w.coord⁻¹ i)).1.image (w.fiber i) = (f i).1 := fun f i => by
    have := congrArg (fun p : Equiv.Perm (Fin t → KSub r k) => (p f i).1) hw
    exact this
  -- There exist two distinct `k`-subsets of `Fin r` (since `1 ≤ k < r`).
  have hex_two : ∃ S₁ S₂ : KSub r k, S₁ ≠ S₂ := by
    have hk_le : k ≤ (Finset.univ : Finset (Fin r)).card := by simp; omega
    obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq hk_le
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxA⟩ := hAne
    have hex_y : ∃ y : Fin r, y ∉ A := by
      have hlt : A.card < Fintype.card (Fin r) := by simp; omega
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨y, hy⟩
    obtain ⟨y, hyA⟩ := hex_y
    let B := insert y (A.erase x)
    have hBcard : B.card = k := by
      have hy_not : y ∉ A.erase x := fun h => hyA (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hxA, hAcard]
      omega
    refine ⟨⟨A, hAcard⟩, ⟨B, hBcard⟩, fun heq => hyA ?_⟩
    have hAB : A = B := congrArg Subtype.val heq
    rw [hAB]; exact Finset.mem_insert_self y _
  obtain ⟨S₁, S₂, hS12⟩ := hex_two
  -- Step 1: `w.coord = 1`.
  have hcoord1 : w.coord = 1 := by
    refine Equiv.ext fun i => ?_
    by_contra hne
    have hinv_ne : w.coord⁻¹ i ≠ i := fun h => hne (by simpa using congrArg w.coord h.symm)
    let f₁ : Fin t → KSub r k := fun j => if j = i then S₂ else S₁
    let f₂ : Fin t → KSub r k := fun _ => S₁
    have h1 := hact f₁ i
    have h2 := hact f₂ i
    simp only [f₁, f₂, hinv_ne, ↓reduceIte] at h1 h2
    exact hS12 (Subtype.ext (h2.symm.trans h1))
  -- Step 2: `w.fiber i = 1` for every `i : Fin t`.
  have hfib1 : ∀ i : Fin t, w.fiber i = 1 := by
    intro i
    refine Equiv.ext fun x => ?_
    by_contra hne
    -- Pick a `(k - 1)`-subset `T` disjoint from `{x, w.fiber i x}` (possible since `r - 2 ≥ k - 1`).
    let avoid : Finset (Fin r) := {x, w.fiber i x}
    have hcard_rest : k - 1 ≤ (Finset.univ \ avoid).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ avoid), Finset.card_univ, Fintype.card_fin]
      have h2 : avoid.card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_rest
    have hx_not_T : x ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_self _ _)
    have hfx_not_T : w.fiber i x ∉ T := fun h =>
      (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let S : KSub r k := ⟨insert x T, by
      rw [Finset.card_insert_of_notMem hx_not_T, hTcard]; omega⟩
    have hfix := hact (fun _ => S) i
    have hmem : w.fiber i x ∈ S.1 := by
      rw [← hfix]
      exact Finset.mem_image_of_mem (w.fiber i) (Finset.mem_insert_self x T)
    rcases Finset.mem_insert.mp hmem with hEq | hT
    · exact hne hEq
    · exact hfx_not_T hT
  exact WreathProd.ext hcoord1 (funext hfib1)

/-- Base alternating embedding `Alt(r)^t →* WreathProd r t`. -/
def altBaseHom (r t : ℕ) : (Fin t → alternatingGroup (Fin r)) →* WreathProd r t where
  toFun α := ⟨1, fun i => (α i).1⟩
  map_one' := rfl
  map_mul' α β := by
    apply WreathProd.ext
    · simp
    · funext i; simp

lemma altBaseHom_injective (r t : ℕ) : Function.Injective (altBaseHom r t) := by
  intro α β h
  funext i
  apply Subtype.ext
  exact congrArg (fun w : WreathProd r t => w.fiber i) h

/-- Base alternating subgroup `M = Alt(r)^t ≤ WreathProd r t`. -/
def altBase (r t : ℕ) : Subgroup (WreathProd r t) := (altBaseHom r t).range

instance altBase_normal (r t : ℕ) : (altBase r t).Normal where
  conj_mem a ha g := by
    rcases ha with ⟨α, rfl⟩
    refine ⟨fun i => ⟨g.fiber i * (α (g.coord⁻¹ i)).1 * (g.fiber i)⁻¹, ?_⟩, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
        Equiv.Perm.mem_alternatingGroup.mp (α (g.coord⁻¹ i)).2, mul_one, mul_inv_cancel]
    · apply WreathProd.ext
      · simp [altBaseHom]
      · funext i
        simp [altBaseHom, mul_assoc]

/-- Sign-wreath group `C₂ ≀ Sym(t) = Sym(t) ⋉ (ℤˣ)^t` (`primitive.md` §3). -/
@[ext]
structure C2Wreath (t : ℕ) where
  coord : Equiv.Perm (Fin t)
  sgn : Fin t → Units ℤ

instance (t : ℕ) : Group (C2Wreath t) where
  mul a b := ⟨a.coord * b.coord, fun i => a.sgn i * b.sgn (a.coord⁻¹ i)⟩
  one := ⟨1, fun _ => 1⟩
  inv a := ⟨a.coord⁻¹, fun i => (a.sgn (a.coord i))⁻¹⟩
  mul_assoc a b c := by
    apply C2Wreath.ext
    · exact mul_assoc a.coord b.coord c.coord
    · funext i
      change (a.sgn i * b.sgn (a.coord⁻¹ i)) * c.sgn ((a.coord * b.coord)⁻¹ i) =
        a.sgn i * (b.sgn (a.coord⁻¹ i) * c.sgn (b.coord⁻¹ (a.coord⁻¹ i)))
      rw [mul_inv_rev, Equiv.Perm.mul_apply, mul_assoc]
  one_mul a := by
    apply C2Wreath.ext
    · exact one_mul a.coord
    · funext i
      change 1 * a.sgn ((1 : Equiv.Perm (Fin t))⁻¹ i) = a.sgn i
      simp
  mul_one a := by
    apply C2Wreath.ext
    · exact mul_one a.coord
    · funext i
      change a.sgn i * 1 = a.sgn i
      exact mul_one _
  inv_mul_cancel a := by
    apply C2Wreath.ext
    · exact inv_mul_cancel a.coord
    · funext i
      change (a.sgn (a.coord i))⁻¹ * a.sgn (a.coord⁻¹⁻¹ i) = 1
      rw [inv_inv, inv_mul_cancel]

@[simp] lemma C2Wreath.mul_coord {t : ℕ} (a b : C2Wreath t) :
    (a * b).coord = a.coord * b.coord := rfl
@[simp] lemma C2Wreath.mul_sgn {t : ℕ} (a b : C2Wreath t) (i : Fin t) :
    (a * b).sgn i = a.sgn i * b.sgn (a.coord⁻¹ i) := rfl
@[simp] lemma C2Wreath.one_coord {t : ℕ} : (1 : C2Wreath t).coord = 1 := rfl
@[simp] lemma C2Wreath.one_sgn {t : ℕ} (i : Fin t) : (1 : C2Wreath t).sgn i = 1 := rfl

instance (t : ℕ) : Fintype (C2Wreath t) :=
  Fintype.ofEquiv (Equiv.Perm (Fin t) × (Fin t → Units ℤ))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun w => (w.coord, w.sgn)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma card_c2Wreath (t : ℕ) : Fintype.card (C2Wreath t) = t.factorial * 2 ^ t := by
  have h1 : Fintype.card (C2Wreath t) =
      Fintype.card (Equiv.Perm (Fin t) × (Fin t → Units ℤ)) :=
    Fintype.card_congr
      { toFun := fun w => (w.coord, w.sgn)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcard_u : Fintype.card (Units ℤ) = 2 := by decide
  rw [h1, Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
  simp [hcard_u]

/-- Sign-wreath homomorphism `Sym(r) ≀ Sym(t) →* C₂ ≀ Sym(t)` (`primitive.md` §3). -/
def signWreathHom (r t : ℕ) : WreathProd r t →* C2Wreath t where
  toFun w := ⟨w.coord, fun i => Equiv.Perm.sign (w.fiber i)⟩
  map_one' := by
    apply C2Wreath.ext
    · rfl
    · funext i; simp
  map_mul' a b := by
    apply C2Wreath.ext
    · rfl
    · funext i
      exact map_mul Equiv.Perm.sign _ _

/-- The kernel of `signWreathHom r t` is EXACTLY `altBase r t = Alt(r)^t` (`primitive.md` §3). -/
theorem ker_signWreathHom (r t : ℕ) : (signWreathHom r t).ker = altBase r t := by
  ext w
  simp only [MonoidHom.mem_ker, altBase, MonoidHom.mem_range]
  constructor
  · intro hw
    have hcoord : w.coord = 1 := congrArg C2Wreath.coord hw
    have hsgn : ∀ i : Fin t, Equiv.Perm.sign (w.fiber i) = 1 :=
      fun i => congrFun (congrArg C2Wreath.sgn hw) i
    refine ⟨fun i => ⟨w.fiber i, Equiv.Perm.mem_alternatingGroup.mpr (hsgn i)⟩, ?_⟩
    exact WreathProd.ext hcoord.symm rfl
  · rintro ⟨α, rfl⟩
    apply C2Wreath.ext
    · rfl
    · funext i; exact Equiv.Perm.mem_alternatingGroup.mp (α i).2

/-- The centralizer of `Alt(r)` inside `Sym(r)` is trivial for `r ≥ 4` (`primitive.md` §3). -/
theorem centralizer_alt_in_sym_eq_one {r : ℕ} (hr : 4 ≤ r)
    (τ : Equiv.Perm (Fin r))
    (hcomm : ∀ α : alternatingGroup (Fin r), τ * α.1 = α.1 * τ) :
    τ = 1 := by
  classical
  refine Equiv.ext fun x => ?_
  by_contra hne
  -- Pick `y ∉ {x, τ x}` and `z ∉ {x, τ x, y}` (exists since `r ≥ 4`).
  have hex_y : ∃ y : Fin r, y ≠ x ∧ y ≠ τ x := by
    have hlt : ({x, τ x} : Finset (Fin r)).card < Fintype.card (Fin r) := by
      have h1 : ({x, τ x} : Finset (Fin r)).card ≤ 2 := Finset.card_le_two
      simp only [Fintype.card_fin]; omega
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨y, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy; exact hy⟩
  obtain ⟨y, hyx, hyτx⟩ := hex_y
  have hex_z : ∃ z : Fin r, z ≠ x ∧ z ≠ τ x ∧ z ≠ y := by
    have hlt : ({x, τ x, y} : Finset (Fin r)).card < Fintype.card (Fin r) := by
      have h1 : ({x, τ x, y} : Finset (Fin r)).card ≤ 3 := by
        calc ({x, τ x, y} : Finset (Fin r)).card
            ≤ ({x} : Finset (Fin r)).card + ({τ x, y} : Finset (Fin r)).card := by
              rw [show ({x, τ x, y} : Finset (Fin r)) = {x} ∪ {τ x, y} by ext a; simp; tauto]
              exact Finset.card_union_le _ _
          _ ≤ 1 + 2 := Nat.add_le_add (by simp) Finset.card_le_two
      simp only [Fintype.card_fin]; omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact ⟨z, hz.1, hz.2.1, hz.2.2⟩
  obtain ⟨z, hzx, hzτx, hzy⟩ := hex_z
  -- 3-cycle `α = (swap x y) * (swap y z) ∈ Alt(r)` maps `x ↦ y`, `y ↦ z`, `z ↦ x`, and fixes `τ x`!
  let α : alternatingGroup (Fin r) :=
    ⟨Equiv.swap x y * Equiv.swap y z,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
        ⟨x, y, hyx.symm, rfl⟩ ⟨y, z, hzy.symm, rfl⟩⟩
  have hα_x : α.1 x = y := by
    change Equiv.swap x y (Equiv.swap y z x) = y
    rw [Equiv.swap_apply_of_ne_of_ne hyx.symm hzx.symm, Equiv.swap_apply_left]
  have hα_τx : α.1 (τ x) = τ x := by
    have hne' : τ x ≠ x := hne
    change Equiv.swap x y (Equiv.swap y z (τ x)) = τ x
    rw [Equiv.swap_apply_of_ne_of_ne hyτx.symm hzτx.symm,
      Equiv.swap_apply_of_ne_of_ne hne' hyτx.symm]
  have hpt := congrArg (fun p : Equiv.Perm (Fin r) => p x) (hcomm α)
  simp only [Equiv.Perm.mul_apply, hα_x, hα_τx] at hpt
  exact hyx (τ.injective hpt)

/-- **Normal Subgroup Dichotomy in Wreath Products (`primitive.md` §3):**
Let `r ≥ 5`, `H ≤ WreathProd r t` contain `altBase r t` and act transitively on `Fin t`
via `WreathProd.coord`. Then EVERY normal subgroup `N` of `H` satisfies EITHER
`N = ⊥` OR `(altBase r t).subgroupOf H ≤ N`! -/
theorem normal_subgroup_wreath_dichotomy {r t : ℕ} (hr : 5 ≤ r)
    (H : Subgroup (WreathProd r t))
    (halt : altBase r t ≤ H)
    (htrans : ∀ i j : Fin t, ∃ h ∈ H, h.coord i = j)
    (N : Subgroup H) [N.Normal] :
    N = ⊥ ∨ (altBase r t).subgroupOf H ≤ N := by
  classical
  have : IsSimpleGroup (alternatingGroup (Fin r)) :=
    alternatingGroup.isSimpleGroup (by simpa using hr)
  have hcenter : Subgroup.center (alternatingGroup (Fin r)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simp; omega)
  let M : Subgroup H := (altBase r t).subgroupOf H
  have hM_norm : M.Normal := (altBase_normal r t).comap H.subtype
  by_cases hNM : N ⊓ M = ⊥
  · -- Case 1: `N ⊓ M = ⊥`, so `N` centralizes `M = Alt(r)^t`, hence `N = ⊥`!
    left
    ext x
    rcases x with ⟨n, hn⟩
    simp only [Subgroup.mem_bot]
    constructor
    · intro hnN
      have hcomm_M : ∀ a : M, n * a.1.1 = a.1.1 * n := by
        intro a
        have hcomm_in : (⟨n, hn⟩ : H) * a.1 * (⟨n, hn⟩ : H)⁻¹ * a.1⁻¹ ∈ N ⊓ M := by
          refine ⟨?_, ?_⟩
          · have h1 : a.1 * (⟨n, hn⟩ : H)⁻¹ * a.1⁻¹ ∈ N :=
              (inferInstance : N.Normal).conj_mem _ (N.inv_mem hnN) a.1
            simpa [mul_assoc] using N.mul_mem hnN h1
          · have h1 : (⟨n, hn⟩ : H) * a.1 * (⟨n, hn⟩ : H)⁻¹ ∈ M :=
              hM_norm.conj_mem _ a.2 ⟨n, hn⟩
            exact M.mul_mem h1 (M.inv_mem a.2)
        rw [hNM, Subgroup.mem_bot] at hcomm_in
        have hval := congrArg Subtype.val hcomm_in
        change n * a.1.1 * n⁻¹ * a.1.1⁻¹ = 1 at hval
        calc
          n * a.1.1 = (n * a.1.1 * n⁻¹ * a.1.1⁻¹) * (a.1.1 * n) := by group
          _ = a.1.1 * n := by rw [hval, one_mul]
      -- First show `n.coord = 1`!
      have hcoord1 : n.coord = 1 := by
        refine Equiv.ext fun i => ?_
        by_contra hne
        have hne' : n.coord i ≠ i := hne
        have : Nontrivial (alternatingGroup (Fin r)) :=
          alternatingGroup.nontrivial_of_three_le_card (by simp; omega)
        obtain ⟨α₀, hα₀⟩ := exists_ne (1 : alternatingGroup (Fin r))
        let aW : WreathProd r t := altBaseHom r t (Pi.mulSingle i α₀)
        have haW : aW ∈ altBase r t := ⟨Pi.mulSingle i α₀, rfl⟩
        have hcm := hcomm_M ⟨⟨aW, halt haW⟩, haW⟩
        have hfib := congrArg (fun w : WreathProd r t => w.fiber (n.coord i)) hcm
        have hinv_n : n.coord⁻¹ (n.coord i) = i := n.coord.symm_apply_apply i
        simp only [WreathProd.mul_fiber, hinv_n, aW, altBaseHom,
          MonoidHom.coe_mk, OneHom.coe_mk, inv_one, Equiv.Perm.coe_one, id_eq,
          Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne'] at hfib
        have h1 : α₀.1 = 1 := by
          have : n.fiber (n.coord i) * α₀.1 = n.fiber (n.coord i) * 1 := by
            simpa [OneMemClass.coe_one] using hfib
          exact mul_left_cancel this
        exact hα₀ (Subtype.ext h1)
      -- Now with `n.coord = 1`, each `n.fiber i` commutes with all of `Alt(r)`, hence `n.fiber i = 1`!
      have hfib1 : ∀ i : Fin t, n.fiber i = 1 := by
        intro i
        refine centralizer_alt_in_sym_eq_one (by omega) (n.fiber i) fun α => ?_
        let aW : WreathProd r t := altBaseHom r t (Pi.mulSingle i α)
        have haW : aW ∈ altBase r t := ⟨Pi.mulSingle i α, rfl⟩
        have hcm := hcomm_M ⟨⟨aW, halt haW⟩, haW⟩
        have hfib := congrArg (fun w : WreathProd r t => w.fiber i) hcm
        have h1inv : (1 : Equiv.Perm (Fin t))⁻¹ i = i := rfl
        simp only [WreathProd.mul_fiber, hcoord1, h1inv, aW, altBaseHom, MonoidHom.coe_mk,
          OneHom.coe_mk, Pi.mulSingle_eq_same] at hfib
        exact hfib
      exact Subtype.ext (WreathProd.ext hcoord1 (funext hfib1))
    · intro h1; rw [h1]; exact N.one_mem
  · -- Case 2: `N ⊓ M ≠ ⊥`, so some coordinate has a nontrivial commutator inside `N ⊓ M`,
    -- simplicity of `Alt(r)` fills that coordinate, and transitivity fills ALL coordinates!
    right
    obtain ⟨x, hxNM, hx1⟩ : ∃ x ∈ N ⊓ M, x ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hNM
      ext x
      simp only [Subgroup.mem_bot]
      exact ⟨fun hx => hall x hx, fun h => h ▸ (N ⊓ M).one_mem⟩
    rcases hxNM.2 with ⟨α, hαeq⟩
    have hαeq' : altBaseHom r t α = x.1 := hαeq
    -- Find coordinate `i₀` where `α i₀ ≠ 1`.
    have hex_i : ∃ i₀ : Fin t, α i₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hx1
      apply Subtype.ext
      rw [← hαeq']
      have hα1 : α = 1 := funext hall
      rw [hα1, map_one]; rfl
    obtain ⟨i₀, hi₀⟩ := hex_i
    -- Since `Z(Alt(r)) = ⊥`, pick `β ∈ Alt(r)` not commuting with `α i₀`!
    have hex_β : ∃ β : alternatingGroup (Fin r), α i₀ * β * (α i₀)⁻¹ * β⁻¹ ≠ 1 := by
      by_contra hall
      push Not at hall
      have hmemZ : α i₀ ∈ Subgroup.center (alternatingGroup (Fin r)) := by
        rw [Subgroup.mem_center_iff]
        intro β
        have h1 := hall β
        calc
          β * α i₀ = (α i₀ * β * (α i₀)⁻¹ * β⁻¹)⁻¹ * (α i₀ * β) := by group
          _ = α i₀ * β := by rw [h1, inv_one, one_mul]
      rw [hcenter, Subgroup.mem_bot] at hmemZ
      exact hi₀ hmemZ
    obtain ⟨β, hβ⟩ := hex_β
    -- Coordinate embedding `ι_i : Alt(r) →* H`.
    let ι : Fin t → alternatingGroup (Fin r) →* H := fun i =>
      { toFun := fun g => ⟨altBaseHom r t (Pi.mulSingle i g), halt ⟨Pi.mulSingle i g, rfl⟩⟩
        map_one' := by apply Subtype.ext; simp [Pi.mulSingle_one]
        map_mul' := fun g₁ g₂ => by apply Subtype.ext; simp [Pi.mulSingle_mul] }
    -- Show `N.comap (ι i₀) = ⊤` via simplicity of `Alt(r)`!
    have hi₀_top : N.comap (ι i₀) = ⊤ := by
      have hnorm_comap : (N.comap (ι i₀)).Normal := (inferInstance : N.Normal).comap (ι i₀)
      have hne_bot : N.comap (ι i₀) ≠ ⊥ := by
        intro hbot
        have hcomm_mem : x * ι i₀ β * x⁻¹ * (ι i₀ β)⁻¹ ∈ N := by
          have h1 : ι i₀ β * x⁻¹ * (ι i₀ β)⁻¹ ∈ N :=
            (inferInstance : N.Normal).conj_mem _ (N.inv_mem hxNM.1) (ι i₀ β)
          simpa [mul_assoc] using N.mul_mem hxNM.1 h1
        have hcomm_eq : x * ι i₀ β * x⁻¹ * (ι i₀ β)⁻¹ = ι i₀ (α i₀ * β * (α i₀)⁻¹ * β⁻¹) := by
          apply Subtype.ext
          change x.1 * (altBaseHom r t (Pi.mulSingle i₀ β)) * x.1⁻¹ *
              (altBaseHom r t (Pi.mulSingle i₀ β))⁻¹ =
            altBaseHom r t (Pi.mulSingle i₀ (α i₀ * β * (α i₀)⁻¹ * β⁻¹))
          rw [← hαeq', ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
          congr 1
          ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [Pi.mulSingle_eq_of_ne hj]
        have hmem_comap : α i₀ * β * (α i₀)⁻¹ * β⁻¹ ∈ N.comap (ι i₀) := by
          change ι i₀ (α i₀ * β * (α i₀)⁻¹ * β⁻¹) ∈ N
          rw [← hcomm_eq]
          exact hcomm_mem
        rw [hbot, Subgroup.mem_bot] at hmem_comap
        exact hβ hmem_comap
      have : (N.comap (ι i₀)).Normal := hnorm_comap
      exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left hne_bot
    -- Transport from `i₀` to EVERY coordinate `j : Fin t` using transitivity of `H` on `Fin t`!
    have hall_coords : ∀ (j : Fin t) (g : alternatingGroup (Fin r)), ι j g ∈ N := by
      intro j g
      obtain ⟨h, hhH, hhcoord⟩ := htrans i₀ j
      let g₀ : alternatingGroup (Fin r) :=
        ⟨(h.fiber j)⁻¹ * g.1 * h.fiber j, by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
            Equiv.Perm.mem_alternatingGroup.mp g.2, mul_one, inv_mul_cancel]⟩
      have hg₀_mem : ι i₀ g₀ ∈ N := by
        have : g₀ ∈ N.comap (ι i₀) := by rw [hi₀_top]; trivial
        exact this
      have hconj_mem : (⟨h, hhH⟩ : H) * ι i₀ g₀ * (⟨h, hhH⟩ : H)⁻¹ ∈ N :=
        (inferInstance : N.Normal).conj_mem _ hg₀_mem ⟨h, hhH⟩
      have hconj_eq : (⟨h, hhH⟩ : H) * ι i₀ g₀ * (⟨h, hhH⟩ : H)⁻¹ = ι j g := by
        apply Subtype.ext
        apply WreathProd.ext
        · simp [ι, altBaseHom]
        · funext k
          have happ : h.coord (h.coord⁻¹ k) = k := h.coord.apply_symm_apply k
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, WreathProd.mul_fiber,
            WreathProd.mul_coord, WreathProd.inv_fiber, happ,
            ι, altBaseHom, MonoidHom.coe_mk, OneHom.coe_mk, mul_one]
          by_cases hk : k = j
          · subst hk
            have hinv : h.coord⁻¹ (h.coord i₀) = i₀ := h.coord.symm_apply_apply i₀
            rw [← hhcoord, hinv, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, hhcoord]
            simp [g₀, mul_assoc]
          · have hne : h.coord⁻¹ k ≠ i₀ := fun heq => hk (by rw [← hhcoord, ← heq, happ])
            rw [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hk]
            simp
      rwa [← hconj_eq]
    -- Every element of `M` is a finite list product of `ι j (γ j)` over `j ∈ Finset.univ.toList`!
    intro a ha
    rcases ha with ⟨γ, hγeq⟩
    have hγeq' : altBaseHom r t γ = a.1 := hγeq
    have hprod_eq : ∀ (L : List (Fin t)), L.Nodup →
        ((L.map fun j => ι j (γ j)).prod : H).1 =
          altBaseHom r t (fun j => if j ∈ L then γ j else 1) := by
      intro L
      induction L with
      | nil =>
        intro _
        simp only [List.map_nil, List.prod_nil, OneMemClass.coe_one, List.not_mem_nil, ↓reduceIte]
        exact (map_one (altBaseHom r t)).symm
      | cons k tl ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
        rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih hnd']
        change altBaseHom r t (Pi.mulSingle k (γ k)) *
            altBaseHom r t (fun j => if j ∈ tl then γ j else 1) = _
        rw [← map_mul]
        congr 1
        funext j
        by_cases hjk : j = k
        · subst hjk; simp [hnot]
        · simp [hjk]
    let allCoords : List (Fin t) := (Finset.univ : Finset (Fin t)).toList
    have ha_eq : a = (allCoords.map fun j => ι j (γ j)).prod := by
      apply Subtype.ext
      rw [hprod_eq allCoords (Finset.nodup_toList _), ← hγeq']
      congr 1; funext j; simp [allCoords]
    rw [ha_eq]
    exact N.list_prod_mem fun x hx => by
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact hall_coords j (γ j)

/-- Conjugation isomorphism `Equiv.Perm α ≃* Equiv.Perm β` induced by `e : α ≃ β`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' f g := by
    apply Equiv.ext; intro y
    simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]

end WreathProduct

section MarotiAndJohnson

/-- A subgroup `H ≤ Equiv.Perm B` is primitive if it is transitive and has no nontrivial proper
block `C ⊆ B` (`2 ≤ |C| < |B|`) (`primitive.md` §1). -/
def IsPrimitivePerm {B : Type*} [Fintype B] [DecidableEq B] (H : Subgroup (Equiv.Perm B)) : Prop :=
  (∀ x y : B, ∃ h ∈ H, h x = y) ∧
  (∀ C : Finset B, 2 ≤ C.card → C.card < Fintype.card B →
    ∃ h ∈ H, (C.image h) ≠ C ∧ ¬ Disjoint (C.image h) C)

/-- Published external input (`primitive.md` §1, Maróti, *On the Orders of Primitive Groups*,
J. Algebra 2002, Theorem 1.1):
every primitive permutation group `H ≤ Equiv.Perm B` of degree `m = |B| ≥ 2` EITHER satisfies
the small order bound `|H| ≤ 2 ^ (64 * (Nat.clog 2 m)^2)` (covering Maróti parts (ii) and (iii)),
OR is embedded in `Sym(r) ≀ Sym(t)` in product action on `t` coordinates of `k`-subsets of `Fin r`
(`1 ≤ t`, `1 ≤ k`, `2 * k ≤ r`) containing `Alt(r)^t` and acting transitively on the `t` coordinates! -/
def MarotiPrimitiveClassification : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (H : Subgroup (Equiv.Perm B)),
    2 ≤ Fintype.card B →
    IsPrimitivePerm H →
    Nat.card H ≤ 2 ^ (64 * (Nat.clog 2 (Fintype.card B)) ^ 2) ∨
    ∃ (r t k : ℕ) (e : B ≃ (Fin t → KSub r k)) (H' : Subgroup (WreathProd r t)),
      1 ≤ t ∧ 1 ≤ k ∧ 2 * k ≤ r ∧
      altBase r t ≤ H' ∧
      (∀ i j : Fin t, ∃ h ∈ H', h.coord i = j) ∧
      (H.map (permCongrMulEquiv e).toMonoidHom = H'.map (wreathProdHom r t k))

/-- **Derivation of `r > 63 * t * k` (hence `r ≥ 64 ≥ 5`) from the large-block order threshold
(`primitive.md` §1):** uses our unconditional `maroti_r_gt_63tk`! -/
theorem maroti_large_block_r_gt_63tk {r t k : ℕ} {B : Type} [Fintype B]
    (H : Subgroup (Equiv.Perm B))
    (e : B ≃ (Fin t → KSub r k)) (H' : Subgroup (WreathProd r t))
    (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ r)
    (heq : H.map (permCongrMulEquiv e).toMonoidHom = H'.map (wreathProdHom r t k))
    (hlarge : 2 ^ (64 * (Nat.clog 2 (Fintype.card B)) ^ 2) < Nat.card H) :
    63 * t * k < r := by
  classical
  -- Step 1: `m := |B| = C(r, k)^t`.
  have hm_eq : Fintype.card B = (Nat.choose r k) ^ t := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter (fun s : Finset (Fin r) => s.card = k)) =
        Finset.powersetCard k (Finset.univ : Finset (Fin r)) := by
      ext s; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Step 2: `|H| ≤ |WreathProd r t| = t! * (r!)^t ≤ t^t * r^(t * r)`.
  have hH_le : Nat.card H ≤ t.factorial * (r.factorial) ^ t := by
    have h1 : Nat.card H = Nat.card (H.map (permCongrMulEquiv e).toMonoidHom) :=
      Nat.card_congr (H.equivMapOfInjective (permCongrMulEquiv e).toMonoidHom
        (permCongrMulEquiv e).injective).toEquiv
    have h2 : Nat.card (H'.map (wreathProdHom r t k)) ≤ Nat.card H' := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_surjective
        (fun x : H' => (⟨wreathProdHom r t k x.1, ⟨x.1, x.2, rfl⟩⟩ : H'.map (wreathProdHom r t k)))
        (fun ⟨_, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩)
    have h3 : Nat.card H' ≤ Fintype.card (WreathProd r t) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [h1, heq, ← card_wreathProd]
    exact h2.trans h3
  -- Step 3: `2^k ≤ C(r, k)` and `r ≤ C(r, k)` for `1 ≤ k`, `2 * k ≤ r`!
  have hr2 : 2 ≤ r := by omega
  have hchoose_ge_r : r ≤ Nat.choose r k := by
    have h1 : Nat.choose r 1 ≤ Nat.choose r k := choose_le_choose_of_le_half hk (by omega)
    simpa using h1
  have hchoose_ge_pow2 : 2 ^ k ≤ Nat.choose r k := by
    have h2k_choose : ∀ j : ℕ, 2 ^ j ≤ Nat.choose (2 * j) j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hsym : Nat.choose (2 * j + 1) (j + 1) = Nat.choose (2 * j + 1) j := by
          have h := Nat.choose_symm (n := 2 * j + 1) (k := j) (by omega)
          simpa [show 2 * j + 1 - j = j + 1 by omega] using h
        have hstep : Nat.choose (2 * (j + 1)) (j + 1) = 2 * Nat.choose (2 * j + 1) j := by
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
          ring
        have hmono : Nat.choose (2 * j) j ≤ Nat.choose (2 * j + 1) j :=
          Nat.choose_le_choose j (by omega)
        calc
          2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
          _ ≤ 2 * Nat.choose (2 * j) j := Nat.mul_le_mul_left 2 ih
          _ ≤ 2 * Nat.choose (2 * j + 1) j := Nat.mul_le_mul_left 2 hmono
          _ = Nat.choose (2 * (j + 1)) (j + 1) := hstep.symm
    exact (h2k_choose k).trans (Nat.choose_le_choose k h2k)
  -- Step 4: Apply `maroti_r_gt_63tk` with `l = (Nat.clog 2 m : ℝ)`, `logr = Real.logb 2 r`, `logt = Real.logb 2 t`!
  let m := Fintype.card B
  let l : ℝ := (Nat.clog 2 m : ℝ)
  let logr : ℝ := Real.logb 2 (r : ℝ)
  let logt : ℝ := Real.logb 2 (t : ℝ)
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [hm_eq]; exact pow_pos (Nat.choose_pos (by omega)) t
  have hlogr_pos : 0 < logr := Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < r))
  have hl_ge_logm : Real.logb 2 (m : ℝ) ≤ l := by
    have h1 : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 m) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) m
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hm_pos)]
    simpa [l] using h1
  have hl1 : (t : ℝ) * logr ≤ l := by
    have hpow : (r : ℝ) ^ t ≤ (m : ℝ) := by
      rw [show (m : ℝ) = ((Nat.choose r k : ℝ)) ^ t by exact_mod_cast hm_eq]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hchoose_ge_r) t
    have hlog : Real.logb 2 ((r : ℝ) ^ t) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    rw [Real.logb_pow] at hlog
    exact hlog.trans hl_ge_logm
  have hl2 : (t : ℝ) * (k : ℝ) ≤ l := by
    have hpow : ((2 : ℝ) ^ k) ^ t ≤ (m : ℝ) := by
      rw [show (m : ℝ) = ((Nat.choose r k : ℝ)) ^ t by exact_mod_cast hm_eq]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hchoose_ge_pow2) t
    have hpow2 : (2 : ℝ) ^ (t * k) ≤ (m : ℝ) := by
      simpa [← pow_mul, mul_comm] using hpow
    have hlog : Real.logb 2 ((2 : ℝ) ^ (t * k)) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul] at hlog
    exact hlog.trans hl_ge_logm
  have hlogt_le : (t : ℝ) * logt ≤ l ^ 2 := by
    have ht_le_l : (t : ℝ) ≤ l := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [hl2]
    have hlt_t : logt ≤ (t : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < t))]
      have h1 : t ≤ 2 ^ t := (Nat.lt_two_pow_self (n := t)).le
      have h1R : (t : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast h1
      simpa using h1R
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith
  have hord : 64 * l ^ 2 < (t : ℝ) * (r : ℝ) * logr + (t : ℝ) * logt := by
    have hfac_le : ∀ n : ℕ, n.factorial ≤ n ^ n := Nat.factorial_le_pow
    have hH_pow : 2 ^ (64 * (Nat.clog 2 m) ^ 2) < t ^ t * (r ^ r) ^ t := by
      have h1 : 2 ^ (64 * (Nat.clog 2 m) ^ 2) < t.factorial * (r.factorial) ^ t :=
        hlarge.trans_le hH_le
      have h2 : t.factorial * (r.factorial) ^ t ≤ t ^ t * (r ^ r) ^ t :=
        Nat.mul_le_mul (hfac_le t) (Nat.pow_le_pow_left (hfac_le r) t)
      exact lt_of_lt_of_le h1 h2
    have hH_powR : (2 : ℝ) ^ (64 * (Nat.clog 2 m) ^ 2) < (t : ℝ) ^ t * ((r : ℝ) ^ r) ^ t := by
      exact_mod_cast hH_pow
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hH_powR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog
    push_cast at hlog
    dsimp only [l, logr, logt]
    linarith
  exact maroti_r_gt_63tk ht hk hlogr_pos hl1 hl2 hlogt_le hord

/-- **Johnson Graph Common-Neighbor Clique Decomposition (`primitive.md` §2):**
In the Johnson graph `J(r, k)` (`1 ≤ k`, `2 * k < r`), two adjacent `k`-subsets `X, Y`
(i.e. `(X ∩ Y).card = k - 1`) have common neighbors partitioning into TWO disjoint cliques:
- `C_sup = {Z | X ∩ Y ⊆ Z, Z ≠ X, Z ≠ Y}` of size `r - k - 1` (larger clique since `2k < r`),
- `C_sub = {Z | Z ⊆ X ∪ Y, Z ≠ X, Z ≠ Y}` of size `k - 1` (smaller clique),
with NO edges between `C_sup` and `C_sub`! -/
theorem johnson_common_neighbors_cliques {r k : ℕ} (hk : 1 ≤ k) (_h2k : 2 * k < r)
    (X Y : KSub r k) (hadj : (X.1 ∩ Y.1).card = k - 1) :
    let common := Finset.univ.filter fun Z : KSub r k =>
      (Z.1 ∩ X.1).card = k - 1 ∧ (Z.1 ∩ Y.1).card = k - 1
    let C_sup := common.filter fun Z : KSub r k => X.1 ∩ Y.1 ⊆ Z.1
    let C_sub := common.filter fun Z : KSub r k => Z.1 ⊆ X.1 ∪ Y.1
    Disjoint C_sup C_sub ∧
    C_sup ∪ C_sub = common ∧
    (∀ Z₁ ∈ C_sup, ∀ Z₂ ∈ C_sup, Z₁ ≠ Z₂ → (Z₁.1 ∩ Z₂.1).card = k - 1) ∧
    (∀ Z₁ ∈ C_sub, ∀ Z₂ ∈ C_sub, Z₁ ≠ Z₂ → (Z₁.1 ∩ Z₂.1).card = k - 1) ∧
    (∀ Z₁ ∈ C_sup, ∀ Z₂ ∈ C_sub, (Z₁.1 ∩ Z₂.1).card ≠ k - 1) := by
  classical
  intro common C_sup C_sub
  have hXY_union : (X.1 ∪ Y.1).card = k + 1 := by
    have h := Finset.card_union_add_card_inter X.1 Y.1
    rw [X.2, Y.2, hadj] at h
    omega
  -- Key characterization of `Z ∈ common`:
  -- `|(X ∩ Y) ∩ Z|` is either `k - 1` (iff `X ∩ Y ⊆ Z`, and `Z = (X ∩ Y) ∪ {w}` with `w ∉ X ∪ Y`)
  -- or `k - 2` (iff `Z ⊆ X ∪ Y`, since `Z` must contain both `X \ Y` and `Y \ X`!).
  have hmem_char : ∀ Z ∈ common,
      (X.1 ∩ Y.1 ⊆ Z.1 ∧ ¬ Z.1 ⊆ X.1 ∪ Y.1) ∨ (¬ X.1 ∩ Y.1 ⊆ Z.1 ∧ Z.1 ⊆ X.1 ∪ Y.1) := by
    intro Z hZ
    have hZX : (Z.1 ∩ X.1).card = k - 1 := (Finset.mem_filter.mp hZ).2.1
    have hZY : (Z.1 ∩ Y.1).card = k - 1 := (Finset.mem_filter.mp hZ).2.2
    have hZneX : Z ≠ X := by
      rintro rfl; rw [Finset.inter_self, Z.2] at hZX; omega
    have hZneY : Z ≠ Y := by
      rintro rfl; rw [Finset.inter_self, Z.2] at hZY; omega
    by_cases hsub : X.1 ∩ Y.1 ⊆ Z.1
    · left
      refine ⟨hsub, fun hU => ?_⟩
      -- If `X ∩ Y ⊆ Z ⊆ X ∪ Y` with `|Z| = k`, then `Z \ (X ∩ Y)` has size 1 inside `(X ∪ Y) \ (X ∩ Y)`
      -- which has size 2 (`{a, b}` with `a ∈ X \ Y, b ∈ Y \ X`), forcing `Z = X` or `Z = Y`!
      have hsub_inter : X.1 ∩ Y.1 ⊆ Z.1 ∩ X.1 := Finset.subset_inter hsub Finset.inter_subset_left
      have heq_ZX : X.1 ∩ Y.1 = Z.1 ∩ X.1 :=
        Finset.eq_of_subset_of_card_le hsub_inter (by omega)
      have hsub_interY : X.1 ∩ Y.1 ⊆ Z.1 ∩ Y.1 := Finset.subset_inter hsub Finset.inter_subset_right
      have heq_ZY : X.1 ∩ Y.1 = Z.1 ∩ Y.1 :=
        Finset.eq_of_subset_of_card_le hsub_interY (by omega)
      -- Then `Z = Z ∩ (X ∪ Y) = (Z ∩ X) ∪ (Z ∩ Y) = X ∩ Y`, contradicting `|Z| = k > k - 1`!
      have hZ_eq : Z.1 = X.1 ∩ Y.1 := by
        calc
          Z.1 = Z.1 ∩ (X.1 ∪ Y.1) := (Finset.inter_eq_left.mpr hU).symm
          _ = (Z.1 ∩ X.1) ∪ (Z.1 ∩ Y.1) := Finset.inter_union_distrib_left _ _ _
          _ = (X.1 ∩ Y.1) ∪ (X.1 ∩ Y.1) := by rw [← heq_ZX, ← heq_ZY]
          _ = X.1 ∩ Y.1 := Finset.union_idempotent _
      have := congrArg Finset.card hZ_eq
      rw [Z.2, hadj] at this
      omega
    · right
      refine ⟨hsub, ?_⟩
      -- Since `X ∩ Y ⊄ Z`, `(Z ∩ X) ∩ (Z ∩ Y) = Z ∩ (X ∩ Y)` has card `≤ k - 2`!
      have hlt : (Z.1 ∩ (X.1 ∩ Y.1)).card < (X.1 ∩ Y.1).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_right, fun heq => hsub ?_⟩
        rw [← heq]; exact Finset.inter_subset_left
      have hcap : ((Z.1 ∩ X.1) ∩ (Z.1 ∩ Y.1)).card ≤ k - 2 := by
        have : (Z.1 ∩ X.1) ∩ (Z.1 ∩ Y.1) = Z.1 ∩ (X.1 ∩ Y.1) := by ext w; simp; tauto
        rw [this]; omega
      have hunion_card : ((Z.1 ∩ X.1) ∪ (Z.1 ∩ Y.1)).card ≥ k := by
        have h := Finset.card_union_add_card_inter (Z.1 ∩ X.1) (Z.1 ∩ Y.1)
        omega
      have hsub_Z : (Z.1 ∩ X.1) ∪ (Z.1 ∩ Y.1) ⊆ Z.1 :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have heq_Z : (Z.1 ∩ X.1) ∪ (Z.1 ∩ Y.1) = Z.1 :=
        Finset.eq_of_subset_of_card_le hsub_Z (by omega)
      rw [← heq_Z]
      exact Finset.union_subset
        (Finset.inter_subset_right.trans Finset.subset_union_left)
        (Finset.inter_subset_right.trans Finset.subset_union_right)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro Z h1 h2
    have hZ := (Finset.mem_filter.mp h1).1
    have hs1 := (Finset.mem_filter.mp h1).2
    have hs2 := (Finset.mem_filter.mp h2).2
    rcases hmem_char Z hZ with ⟨_, hnot⟩ | ⟨hnot, _⟩
    · exact hnot hs2
    · exact hnot hs1
  · ext Z
    simp only [C_sup, C_sub, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hZ
      rcases hmem_char Z hZ with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨hZ, h1⟩
      · exact Or.inr ⟨hZ, h2⟩
  · intro Z₁ h1 Z₂ h2 hne
    have hs1 : X.1 ∩ Y.1 ⊆ Z₁.1 := (Finset.mem_filter.mp h1).2
    have hs2 : X.1 ∩ Y.1 ⊆ Z₂.1 := (Finset.mem_filter.mp h2).2
    have hsub : X.1 ∩ Y.1 ⊆ Z₁.1 ∩ Z₂.1 := Finset.subset_inter hs1 hs2
    have hge : k - 1 ≤ (Z₁.1 ∩ Z₂.1).card := hadj ▸ Finset.card_le_card hsub
    have hlt : (Z₁.1 ∩ Z₂.1).card < k := by
      by_contra hge_k
      have heq1 : Z₁.1 ∩ Z₂.1 = Z₁.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [Z₁.2]; omega)
      have heq2 : Z₁.1 ∩ Z₂.1 = Z₂.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Z₂.2]; omega)
      exact hne (Subtype.ext (heq1.symm.trans heq2))
    omega
  · intro Z₁ h1 Z₂ h2 hne
    have hs1 : Z₁.1 ⊆ X.1 ∪ Y.1 := (Finset.mem_filter.mp h1).2
    have hs2 : Z₂.1 ⊆ X.1 ∪ Y.1 := (Finset.mem_filter.mp h2).2
    have hunion_le : (Z₁.1 ∪ Z₂.1).card ≤ k + 1 :=
      (Finset.card_le_card (Finset.union_subset hs1 hs2)).trans_eq hXY_union
    have hcard := Finset.card_union_add_card_inter Z₁.1 Z₂.1
    have hlt : (Z₁.1 ∩ Z₂.1).card < k := by
      by_contra hge_k
      have heq1 : Z₁.1 ∩ Z₂.1 = Z₁.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [Z₁.2]; omega)
      have heq2 : Z₁.1 ∩ Z₂.1 = Z₂.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Z₂.2]; omega)
      exact hne (Subtype.ext (heq1.symm.trans heq2))
    rw [Z₁.2, Z₂.2] at hcard
    omega
  · intro Z₁ h1 Z₂ h2 heq
    have hZ₁ := (Finset.mem_filter.mp h1).1
    have hZ₂ := (Finset.mem_filter.mp h2).1
    have hs1 : X.1 ∩ Y.1 ⊆ Z₁.1 := (Finset.mem_filter.mp h1).2
    have hs2 : Z₂.1 ⊆ X.1 ∪ Y.1 := (Finset.mem_filter.mp h2).2
    have hnot1 : ¬ Z₁.1 ⊆ X.1 ∪ Y.1 := (hmem_char Z₁ hZ₁).resolve_right (fun h => h.1 hs1) |>.2
    have hnot2 : ¬ X.1 ∩ Y.1 ⊆ Z₂.1 := (hmem_char Z₂ hZ₂).resolve_left (fun h => h.2 hs2) |>.1
    -- `Z₁` has `k - 1` elements in `X ∩ Y` and 1 element `w ∉ X ∪ Y`!
    -- Since `Z₂ ⊆ X ∪ Y`, `w ∉ Z₂`, so `Z₁ ∩ Z₂ ⊆ (X ∩ Y) ∩ Z₂ ⊂ X ∩ Y`, giving `|Z₁ ∩ Z₂| ≤ k - 2`!
    obtain ⟨w, hwZ₁, hwU⟩ : ∃ w ∈ Z₁.1, w ∉ X.1 ∪ Y.1 := by
      by_contra hall; push Not at hall; exact hnot1 hall
    have hZ₁_sub : Z₁.1 \ {w} = X.1 ∩ Y.1 := by
      have hsub : X.1 ∩ Y.1 ⊆ Z₁.1 \ {w} := by
        intro u hu
        refine Finset.mem_sdiff.mpr ⟨hs1 hu, ?_⟩
        rw [Finset.mem_singleton]
        rintro rfl
        exact hwU (Finset.subset_union_left (Finset.inter_subset_left hu))
      have hcard_sdiff : (Z₁.1 \ {w}).card = k - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hwZ₁), Z₁.2,
          Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hcap_sub : Z₁.1 ∩ Z₂.1 ⊆ X.1 ∩ Y.1 := by
      rw [← hZ₁_sub]
      intro u hu
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1, ?_⟩
      rw [Finset.mem_singleton]
      rintro rfl
      exact hwU (hs2 (Finset.mem_inter.mp hu).2)
    have hcap_lt : (Z₁.1 ∩ Z₂.1).card < (X.1 ∩ Y.1).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hcap_sub, fun hEq => hnot2 ?_⟩
      rw [← hEq]; exact Finset.inter_subset_right
    omega

end MarotiAndJohnson

end PermExpanders
