import Mathlib.Tactic
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Conjectures.HolroydTalbotDoublePartitions.Efron
import Conjectures.HolroydTalbotDoublePartitions.Hodge

/-!
# An allocation theorem for intersecting families, from exterior powers

Generic random columns in `ℝ^{2R}` turn an intersecting family into an isotropic subspace of the
`R`-th exterior power. The difference of its projection and the projection onto the dual image
has mean zero, and the product-space allocation then gives weights on the ground set.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset InnerProductSpace

section Generic

/-- Signed coordinate permutations of `ℝⁿ`. -/
abbrev Sgn (n : ℕ) := (Fin n → ℤˣ) × Equiv.Perm (Fin n)

/-- The action of a signed permutation on vectors. -/
def act {n : ℕ} (g : Sgn n) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := ((g.1 i : ℤ) : ℝ) * v (g.2 i)
  invFun v i := ((g.1 (g.2.symm i) : ℤ) : ℝ) * v (g.2.symm i)
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring
  left_inv v := by
    ext i
    rcases Int.units_eq_one_or (g.1 (g.2.symm i)) with h | h <;> simp [h]
  right_inv v := by
    ext i
    rcases Int.units_eq_one_or (g.1 i) with h | h <;> simp [h]

theorem exists_generic {n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] :
    ∃ u : Y → Fin n → ℝ, ∀ g : Y → Sgn n, ∀ S : Finset Y, S.card ≤ n →
      LinearIndepOn ℝ (fun y => act (g y) (u y)) (S : Set Y) := by
  classical
  suffices h : ∀ F : Finset Y, ∃ u : Y → Fin n → ℝ, ∀ g : Y → Sgn n, ∀ S ⊆ F, S.card ≤ n →
      LinearIndepOn ℝ (fun y => act (g y) (u y)) (S : Set Y) by
    obtain ⟨u, hu⟩ := h univ
    exact ⟨u, fun g S hS => hu g S (subset_univ S) hS⟩
  intro F
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0, fun g S hS _ => ?_⟩
    rw [subset_empty.1 hS]; simp
  | insert a F ha ih =>
    obtain ⟨u, hu⟩ := ih
    let bad : (Y → Sgn n) × Finset Y → Submodule ℝ (Fin n → ℝ) := fun q =>
      (Submodule.span ℝ ((fun y => act (q.1 y) (u y)) '' (q.2 : Set Y))).comap
        (act (q.1 a)).toLinearMap
    let B : Finset (Submodule ℝ (Fin n → ℝ)) :=
      (univ.filter fun q : (Y → Sgn n) × Finset Y => q.2.card < n).image bad
    have htop : ⊤ ∉ B := by
      intro h
      obtain ⟨q, hq, hq2⟩ := mem_image.1 h
      have hq1 : q.2.card < n := by simpa using hq
      have h2 : Submodule.span ℝ ((fun y => act (q.1 y) (u y)) '' (q.2 : Set Y)) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have : (act (q.1 a)).symm v ∈ bad q := by rw [hq2]; trivial
        simpa [bad] using this
      have h3 := finrank_span_finset_le_card (R := ℝ)
        (q.2.image fun y => act (q.1 y) (u y))
      rw [coe_image] at h3
      unfold Set.finrank at h3
      rw [h2, finrank_top, Module.finrank_fin_fun] at h3
      exact absurd (h3.trans card_image_le) (not_le.2 hq1)
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1
      (Subspace.biUnion_ne_univ_of_top_notMem htop)
    refine ⟨Function.update u a x, fun g S hS hc => ?_⟩
    by_cases haS : a ∈ S
    · have hE : S.erase a ⊆ F := by
        rw [← subset_insert_iff]; exact hS
      have hcE : (S.erase a).card < n := by
        rw [card_erase_of_mem haS]
        have := card_pos.2 ⟨a, haS⟩
        omega
      have hne : ∀ y ∈ S.erase a, (fun y => act (g y) (u y)) y =
          (fun y => act (g y) (Function.update u a x y)) y := by
        intro y hy
        simp [Function.update_of_ne (ne_of_mem_erase hy)]
      have h1 := (hu g _ hE hcE.le).congr hne
      rw [← insert_erase haS, coe_insert]
      refine h1.insert fun hmem => hx ?_
      refine Set.mem_biUnion (x := bad (g, S.erase a)) (mem_coe.2 (mem_image.2 ⟨_, by simpa using hcE, rfl⟩)) ?_
      change act (g a) x ∈ Submodule.span ℝ _
      rw [Set.image_congr hne]
      simpa using hmem
    · have hE : S ⊆ F := fun y hy => (mem_insert.1 (hS hy)).resolve_left fun h => haS (h ▸ hy)
      refine (hu g S hE hc).congr fun y hy => ?_
      have : y ≠ a := fun h => haS (h ▸ hy)
      simp [Function.update_of_ne this]

end Generic

section Plucker

variable {R : ℕ}

/-- The `R`-subsets of the `2R` coordinates. -/
abbrev Ix (R : ℕ) := Set.powersetCard (Fin (2 * R)) R

/-- Increasing enumeration of an `R`-set. -/
noncomputable def en (I : Ix R) : Fin R → Fin (2 * R) := Set.powersetCard.ofFinEmbEquiv.symm I

theorem en_injective (I : Ix R) : Function.Injective (en I) :=
  (Set.powersetCard.ofFinEmbEquiv.symm I).injective

theorem mem_range_en (I : Ix R) (i : Fin (2 * R)) : i ∈ Set.range (en I) ↔ i ∈ I.val :=
  Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I i

/-- The vector of maximal minors of `R` vectors. -/
noncomputable def pl (v : Fin R → Fin (2 * R) → ℝ) : Eu (Ix R) :=
  WithLp.toLp 2 fun I => (Matrix.of fun i j => v i (en I j)).det

/-- The standard basis of the exterior power. -/
noncomputable def extB (R : ℕ) :
    Module.Basis (Ix R) ℝ (⋀[ℝ]^R (Fin (2 * R) → ℝ)) :=
  (Pi.basisFun ℝ (Fin (2 * R))).exteriorPower R

theorem extB_repr (v : Fin R → Fin (2 * R) → ℝ) (I : Ix R) :
    (extB R).repr (exteriorPower.ιMulti ℝ R v) I = pl v I := by
  unfold extB
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

theorem hcomplR : R + R = Fintype.card (Fin (2 * R)) := by simp; omega

/-- Complementation of `R`-sets. -/
def cmp (R : ℕ) : Equiv.Perm (Ix R) := Set.powersetCard.compl hcomplR

theorem cmp_val (I : Ix R) : (cmp R I).val = (I.val)ᶜ := rfl

/-- The sign in the wedge pairing of complementary coordinates. -/
noncomputable def wsign (I : Ix R) : ℤˣ := Set.powersetCard.sign I

theorem isotropic (v w : Fin R → Fin (2 * R) → ℝ) (i j : Fin R) (h : v i = w j) :
    ⟪pl v, sp wsign (cmp R) (pl w)⟫_ℝ = 0 := by
  classical
  let b := Pi.basisFun ℝ (Fin (2 * R))
  have h0 : exteriorPower.wedge ℝ (Fin (2 * R) → ℝ) R R (exteriorPower.ιMulti ℝ R v)
      (exteriorPower.ιMulti ℝ R w) = 0 := by
    ext
    simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti, ZeroMemClass.coe_zero]
    apply AlternatingMap.map_eq_zero_of_eq (i := Fin.castAdd R i) (j := Fin.natAdd R j)
    · rw [Fin.append_left, Fin.append_right, h]
    · apply ne_of_lt
      apply lt_of_lt_of_le (b := R) <;> simp
  rw [← (extB R).sum_repr (exteriorPower.ιMulti ℝ R v),
    ← (extB R).sum_repr (exteriorPower.ιMulti ℝ R w)] at h0
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, extB_repr] at h0
  have h1 := congrArg (fun z : ⋀[ℝ]^(R + R) (Fin (2 * R) → ℝ) =>
    b.ExteriorAlgebra.repr (z : ExteriorAlgebra ℝ (Fin (2 * R) → ℝ)) univ) h0
  have h2 : ∀ I K : Ix R, b.ExteriorAlgebra.repr
      ((exteriorPower.wedge ℝ (Fin (2 * R) → ℝ) R R (extB R I) (extB R K) :
        ⋀[ℝ]^(R + R) (Fin (2 * R) → ℝ)) : ExteriorAlgebra ℝ (Fin (2 * R) → ℝ)) univ =
      if I = cmp R K then ((wsign I : ℤ) : ℝ) else 0 := by
    intro I K
    by_cases hd : Disjoint I.val K.val
    · have hIK : I = cmp R K := (Set.powersetCard.disjoint_iff_eq_compl hcomplR).1 hd
      have hu : I.val ∪ K.val = univ := by
        rw [hIK, cmp_val, union_comm, union_compl]
      unfold extB
      rw [exteriorPower.wedge_apply_of_disjoint _ hcomplR hd, hu, ite_eq_left hIK,
        Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, map_smul]
      simp [b, wsign]
    · have hIK : I ≠ cmp R K := fun h => hd ((Set.powersetCard.disjoint_iff_eq_compl hcomplR).2 h)
      unfold extB
      rw [exteriorPower.wedge_apply_of_not_disjoint _ hd, ite_eq_right hIK]
      simp
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, h2, smul_eq_mul, mul_ite, mul_zero,
    ZeroMemClass.coe_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [PiLp.inner_apply, ← h1, ← Equiv.sum_comp (cmp R)]
  refine sum_congr rfl fun c _ => ?_
  have hcc : cmp R (cmp R c) = c := Subtype.ext (compl_compl c.val)
  rw [sum_ite_eq', sp_apply, hcc]
  simp
  ring

theorem pl_act_flip (ε : Fin (2 * R) → ℤˣ) (v : Fin R → Fin (2 * R) → ℝ) (I : Ix R) :
    pl (fun i => act (ε, 1) (v i)) I = (((∏ i ∈ I.val, ε i : ℤˣ) : ℤ) : ℝ) * pl v I := by
  change (Matrix.of fun i j => ((ε (en I j) : ℤ) : ℝ) * v i (en I j)).det = _
  have h := Matrix.det_mul_row (fun j => ((ε (en I j) : ℤ) : ℝ))
    (Matrix.of fun i j => v i (en I j))
  simp only [Matrix.of_apply] at h
  rw [h]
  have himg : I.val = univ.image (en I) := by
    ext i; rw [← mem_range_en]; simp
  have : (((∏ i ∈ I.val, ε i : ℤˣ) : ℤ) : ℝ) = ∏ j, ((ε (en I j) : ℤ) : ℝ) := by
    conv_lhs => rw [himg]
    rw [prod_image fun a _ b _ hab => en_injective I hab]
    push_cast
    rfl
  rw [this]
  rfl

/-- Image of an `R`-set under a coordinate permutation. -/
def mapIx (σ : Equiv.Perm (Fin (2 * R))) : Equiv.Perm (Ix R) where
  toFun I := ⟨I.val.map σ.toEmbedding, by
    have := I.2; rw [Set.powersetCard.mem_iff] at this ⊢; rw [card_map, this]⟩
  invFun I := ⟨I.val.map σ.symm.toEmbedding, by
    have := I.2; rw [Set.powersetCard.mem_iff] at this ⊢; rw [card_map, this]⟩
  left_inv I := by ext; simp
  right_inv I := by ext; simp

theorem pl_act_perm (σ : Equiv.Perm (Fin (2 * R))) (I : Ix R) :
    ∃ s : ℤˣ, ∀ v : Fin R → Fin (2 * R) → ℝ,
      pl (fun i => act (1, σ) (v i)) I = ((s : ℤ) : ℝ) * pl v (mapIx σ I) := by
  have hr : Set.range (fun j => σ (en I j)) = Set.range (en (mapIx σ I)) := by
    ext i
    rw [mem_range_en]
    simp only [mapIx, Equiv.coe_fn_mk, mem_map_equiv, ← mem_range_en]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, by simp⟩
    · rintro ⟨j, hj⟩; exact ⟨j, by simp [hj]⟩
  have hi1 : Function.Injective (fun j => σ (en I j)) := σ.injective.comp (en_injective I)
  have hq : ∀ j, ∃ k, en (mapIx σ I) k = σ (en I j) := fun j => by
    have : σ (en I j) ∈ Set.range (en (mapIx σ I)) := hr ▸ ⟨j, rfl⟩
    exact this
  choose q hq using hq
  have hqi : Function.Injective q := fun a b hab => hi1 (by simp only [← hq, hab])
  let p : Equiv.Perm (Fin R) := Equiv.ofBijective q (Finite.injective_iff_bijective.1 hqi)
  have hp : ∀ j, en (mapIx σ I) (p j) = σ (en I j) := hq
  refine ⟨Equiv.Perm.sign p, fun v => ?_⟩
  change (Matrix.of fun i j => (((1 : ℤˣ) : ℤ) : ℝ) * v i (σ (en I j))).det = _
  have h := Matrix.det_permute' p (Matrix.of fun i j => v i (en (mapIx σ I) j))
  have h2 : (Matrix.of fun i j => (((1 : ℤˣ) : ℤ) : ℝ) * v i (σ (en I j))) =
      (Matrix.of fun i j => v i (en (mapIx σ I) j)).submatrix id p := by
    ext i j; simp [hp]
  rw [h2, h]
  rfl

end Plucker

section Alloc

variable {R : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

/-- The column of `x` for the sample `w`. -/
def col (u : X → Fin (2 * R) → ℝ) (w : X → Sgn (2 * R)) (x : X) : Fin (2 * R) → ℝ :=
  act (w x) (u x)

/-- Decomposable vectors having a member of the family among their factors. -/
def gens (A : Finset X → Prop) (u : X → Fin (2 * R) → ℝ) (S : Finset X)
    (w : X → Sgn (2 * R)) : Set (Eu (Ix R)) :=
  {y | ∃ v, pl v = y ∧ ∃ T, A T ∧ T ⊆ S ∧ ∀ t ∈ T, ∃ k, v k = col u w t}

/-- The span of these vectors. -/
noncomputable def wsp (A : Finset X → Prop) (u : X → Fin (2 * R) → ℝ) (S : Finset X)
    (w : X → Sgn (2 * R)) : Submodule ℝ (Eu (Ix R)) := Submodule.span ℝ (gens A u S w)

theorem wsp_mono (A : Finset X → Prop) (u : X → Fin (2 * R) → ℝ) {S S' : Finset X}
    (h : S ⊆ S') (w : X → Sgn (2 * R)) : wsp A u S w ≤ wsp A u S' w := by
  refine Submodule.span_mono ?_
  rintro y ⟨v, hv, T, hT, hTS, h'⟩
  exact ⟨v, hv, T, hT, hTS.trans h, h'⟩

theorem wsp_isotropic {A : Finset X → Prop} (hA : ∀ T T', A T → A T' → (T ∩ T').Nonempty)
    (u : X → Fin (2 * R) → ℝ) (S : Finset X) (w : X → Sgn (2 * R)) :
    ∀ a ∈ wsp A u S w, ∀ b ∈ wsp A u S w, ⟪a, sp wsign (cmp R) b⟫_ℝ = 0 := by
  intro a ha b hb
  refine Submodule.span_induction (p := fun a _ => ⟪a, sp wsign (cmp R) b⟫_ℝ = 0)
    ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
    (fun c x _ hx => by rw [real_inner_smul_left, hx, mul_zero]) ha
  rintro _ ⟨v, rfl, T, hT, -, hv⟩
  refine Submodule.span_induction (p := fun b _ => ⟪pl v, sp wsign (cmp R) b⟫_ℝ = 0)
    ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add, inner_add_right, hx, hy, add_zero])
    (fun c x _ hx => by rw [map_smul, real_inner_smul_right, hx, mul_zero]) hb
  rintro _ ⟨v', rfl, T', hT', -, hv'⟩
  obtain ⟨t, ht⟩ := hA T T' hT hT'
  obtain ⟨i, hi⟩ := hv t (mem_inter.1 ht).1
  obtain ⟨j, hj⟩ := hv' t (mem_inter.1 ht).2
  exact isotropic v v' i j (hi.trans hj.symm)

/-- Composition of signed permutations. -/
def sgnMul {n : ℕ} (h g : Sgn n) : Sgn n := (fun i => h.1 i * g.1 (h.2 i), h.2.trans g.2)

theorem act_sgnMul {n : ℕ} (h g : Sgn n) (v : Fin n → ℝ) :
    act (sgnMul h g) v = act h (act g v) := by
  ext i
  change (((h.1 i * g.1 (h.2 i) : ℤˣ) : ℤ) : ℝ) * v (g.2 (h.2 i)) =
    ((h.1 i : ℤ) : ℝ) * (((g.1 (h.2 i) : ℤ) : ℝ) * v (g.2 (h.2 i)))
  push_cast; ring

theorem sgnMul_injective {n : ℕ} (h : Sgn n) : Function.Injective (sgnMul h) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ hab
  simp only [sgnMul, Prod.mk.injEq] at hab
  refine Prod.ext (funext fun i => ?_) ?_
  · have := congrFun hab.1 (h.2.symm i)
    simpa using this
  · ext i
    have := congrArg (fun e : Equiv.Perm (Fin n) => e (h.2.symm i)) hab.2
    simpa using congrArg Fin.val this

/-- Multiply every column by the same signed permutation. -/
noncomputable def shift (h : Sgn (2 * R)) : (X → Sgn (2 * R)) ≃ (X → Sgn (2 * R)) :=
  Equiv.piCongrRight fun _ =>
    Equiv.ofBijective (sgnMul h) (Finite.injective_iff_bijective.1 (sgnMul_injective h))

theorem col_shift (u : X → Fin (2 * R) → ℝ) (h : Sgn (2 * R)) (w : X → Sgn (2 * R)) (x : X) :
    col u (shift h w) x = act h (col u w x) := act_sgnMul _ _ _

theorem wsp_shift (A : Finset X → Prop) (u : X → Fin (2 * R) → ℝ) (S : Finset X)
    (h : Sgn (2 * R)) (ε : Ix R → ℤˣ) (τ : Equiv.Perm (Ix R))
    (hh : ∀ v I, pl (fun i => act h (v i)) I = ((ε I : ℤ) : ℝ) * pl v (τ I))
    (w : X → Sgn (2 * R)) :
    wsp A u S (shift h w) =
      (wsp A u S w).map ((sp ε τ).toLinearEquiv : Eu (Ix R) →ₗ[ℝ] Eu (Ix R)) := by
  have hh' : ∀ v, pl (fun i => act h (v i)) = sp ε τ (pl v) := fun v => by
    ext I; rw [hh, sp_apply]
  unfold wsp
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨v, rfl, T, hT, hTS, hv⟩
    refine ⟨pl fun i => (act h).symm (v i), ⟨_, rfl, T, hT, hTS, fun t ht => ?_⟩, ?_⟩
    · obtain ⟨k, hk⟩ := hv t ht
      exact ⟨k, by rw [hk, col_shift, LinearEquiv.symm_apply_apply]⟩
    · change sp ε τ _ = _
      rw [← hh']; simp
  · rintro ⟨_, ⟨v, rfl, T, hT, hTS, hv⟩, rfl⟩
    refine ⟨fun i => act h (v i), hh' v, T, hT, hTS, fun t ht => ?_⟩
    obtain ⟨k, hk⟩ := hv t ht
    exact ⟨k, by rw [col_shift, ← hk]⟩

theorem avg_entry_shift (A : Finset X → Prop) (u : X → Fin (2 * R) → ℝ) (S : Finset X)
    (h : Sgn (2 * R)) (ε : Ix R → ℤˣ) (τ : Equiv.Perm (Ix R))
    (hh : ∀ v I, pl (fun i => act h (v i)) I = ((ε I : ℤ) : ℝ) * pl v (τ I)) (i k : Ix R) :
    avg (fun w => entry (wsp A u S w) i k) =
      ((ε i : ℤ) : ℝ) * ((ε k : ℤ) : ℝ) * avg (fun w => entry (wsp A u S w) (τ i) (τ k)) := by
  rw [← avg_equiv (shift h), ← avg_mul_left]
  congr 1
  funext w
  rw [wsp_shift A u S h ε τ hh, entry_map_sp]

theorem avg_entry_off (A : Finset X → Prop) (u : X → Fin (2 * R) → ℝ) (S : Finset X)
    {i k : Ix R} (hik : i ≠ k) : avg (fun w => entry (wsp A u S w) i k) = 0 := by
  obtain ⟨c, hci, hck⟩ : ∃ c ∈ i.val, c ∉ k.val := by
    by_contra hcon
    push Not at hcon
    refine hik (Subtype.ext (eq_of_subset_of_card_le hcon ?_))
    rw [Set.powersetCard.mem_iff.1 i.2, Set.powersetCard.mem_iff.1 k.2]
  let e : Fin (2 * R) → ℤˣ := Function.update 1 c (-1)
  have h := avg_entry_shift A u S (e, 1) (fun I => ∏ i ∈ I.val, e i) 1
    (fun v I => pl_act_flip e v I) i k
  have h1 : ∏ j ∈ i.val, e j = -1 := by
    rw [prod_eq_single c]
    · simp [e]
    · intro b _ hb; simp [e, Function.update_of_ne hb]
    · intro h'; exact absurd hci h'
  have h2 : ∏ j ∈ k.val, e j = 1 := prod_eq_one fun j hj => by
    have : j ≠ c := fun h' => hck (h' ▸ hj)
    simp [e, Function.update_of_ne this]
  rw [h1, h2] at h
  simp only [Equiv.Perm.coe_one, id_eq] at h
  push_cast at h
  linarith

theorem avg_entry_diag (A : Finset X → Prop) (u : X → Fin (2 * R) → ℝ) (S : Finset X)
    (i : Ix R) : avg (fun w => entry (wsp A u S w) i i) =
      avg (fun w => entry (wsp A u S w) (cmp R i) (cmp R i)) := by
  have hc : i.val.card = (cmp R i).val.card := by
    rw [Set.powersetCard.mem_iff.1 i.2, Set.powersetCard.mem_iff.1 (cmp R i).2]
  let e : {x // x ∈ i.val} ≃ {x // x ∈ (cmp R i).val} := Finset.equivOfCardEq hc
  let σ : Equiv.Perm (Fin (2 * R)) := e.extendSubtype
  have hσ : mapIx σ i = cmp R i := by
    refine Subtype.ext (eq_of_subset_of_card_le ?_ ?_)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact e.extendSubtype_mem x hx
    · change _ ≤ (i.val.map _).card
      rw [card_map, hc]
  choose s hs using fun I => pl_act_perm σ I
  have h := avg_entry_shift A u S (1, σ) s (mapIx σ) (fun v I => hs I v) i i
  rw [h, hσ, unit_mul_self_real, one_mul]

theorem avg_zent (A : Finset X → Prop) (u : X → Fin (2 * R) → ℝ) (S : Finset X)
    (q : Ix R × Ix R) : avg (fun w => zent wsign (cmp R) (wsp A u S w) q) = 0 := by
  unfold zent
  rw [avg_sub, avg_mul_left]
  by_cases h : q.1 = q.2
  · rw [h, unit_mul_self_real, one_mul, avg_entry_diag, sub_self]
  · rw [avg_entry_off A u S h, avg_entry_off A u S fun h' => h ((cmp R).injective h')]
    simp

/-- The number of `R`-subsets of `E` containing a member of the family. -/
noncomputable def cnt (R : ℕ) (A : Finset X → Prop) (E : Finset (X ⊕ Fin (2 * R))) : ℕ := by
  classical
  exact (E.powersetCard R |>.filter fun K => ∃ T, A T ∧ T.map Function.Embedding.inl ⊆ K).card

theorem cnt_le_finrank (A : Finset X → Prop) (u : X ⊕ Fin (2 * R) → Fin (2 * R) → ℝ)
    (hu : ∀ g : X ⊕ Fin (2 * R) → Sgn (2 * R), ∀ S : Finset (X ⊕ Fin (2 * R)), S.card ≤ 2 * R →
      LinearIndepOn ℝ (fun y => act (g y) (u y)) (S : Set (X ⊕ Fin (2 * R))))
    (E : Finset (X ⊕ Fin (2 * R))) (hE : E.card ≤ 2 * R) (S : Finset X)
    (hS : ∀ x, Sum.inl x ∈ E → x ∈ S) (w : X → Sgn (2 * R)) :
    cnt R A E ≤ Module.finrank ℝ (wsp A (fun x => u (Sum.inl x)) S w) := by
  classical
  let Y := X ⊕ Fin (2 * R)
  let g : Y → Sgn (2 * R) := Sum.elim w fun _ => 1
  let _ : LinearOrder {y // y ∈ E} := LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  let c : {y // y ∈ E} → Fin (2 * R) → ℝ := fun y => act (g y) (u y)
  have hc : LinearIndependent ℝ c := hu g E hE
  let Q := {K // K ∈ (E.powersetCard R).filter
    fun K => ∃ T, A T ∧ T.map Function.Embedding.inl ⊆ K}
  have hQ : ∀ K : Q, K.1 ⊆ E ∧ K.1.card = R := fun K =>
    mem_powersetCard.1 (mem_filter.1 K.2).1
  let j : Q → Set.powersetCard {y // y ∈ E} R := fun K =>
    ⟨K.1.subtype (· ∈ E), by
      rw [Set.powersetCard.mem_iff, card_subtype, filter_true_of_mem (fun x hx => (hQ K).1 hx),
        (hQ K).2]⟩
  have hj : Function.Injective j := by
    intro K K' h
    have h' : K.1.subtype (· ∈ E) = K'.1.subtype (· ∈ E) := congrArg Subtype.val h
    refine Subtype.ext ?_
    have h2 := congrArg (fun F => F.map (Function.Embedding.subtype (· ∈ E))) h'
    simp only [subtype_map] at h2
    rwa [filter_true_of_mem fun x hx => (hQ K).1 hx,
      filter_true_of_mem fun x hx => (hQ K').1 hx] at h2
  have h1 := (exteriorPower.ιMulti_family_linearIndependent_field R hc).comp j hj
  let Φ : ⋀[ℝ]^R (Fin (2 * R) → ℝ) ≃ₗ[ℝ] Eu (Ix R) :=
    (extB R).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  have h2 := h1.map' Φ.toLinearMap (LinearEquiv.ker Φ)
  have h3 : ∀ K : Q, (Φ.toLinearMap ∘ exteriorPower.ιMulti_family ℝ R c ∘ j) K ∈
      gens A (fun x => u (Sum.inl x)) S w := by
    intro K
    refine ⟨c ∘ Set.powersetCard.ofFinEmbEquiv.symm (j K), ?_, ?_⟩
    · ext I
      exact (extB_repr _ I).symm
    · obtain ⟨T, hT, hTK⟩ := (mem_filter.1 K.2).2
      refine ⟨T, hT, fun t ht => hS t ((hQ K).1 (hTK (mem_map_of_mem _ ht))), fun t ht => ?_⟩
      have hm : (Sum.inl t : Y) ∈ K.1 := hTK (mem_map_of_mem _ ht)
      have hm' : (⟨Sum.inl t, (hQ K).1 hm⟩ : {y // y ∈ E}) ∈ j K := by
        change _ ∈ K.1.subtype (· ∈ E)
        rw [mem_subtype]; exact hm
      obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ _).2 hm'
      exact ⟨k, by rw [Function.comp_apply, hk]; rfl⟩
  have h4 := finrank_span_eq_card h2
  have h5 : cnt R A E = Fintype.card Q := by
    unfold cnt; rw [Fintype.card_coe]
  rw [h5, ← h4]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨K, rfl⟩
  exact h3 K

/-- **Allocation theorem.** An intersecting family on `X` admits nonnegative weights of total at
most one such that, inside any `2R` points (of `X` and extra dummy points), the number of
`R`-sets containing a member of the family is at most half of all `R`-sets of `2R` points times
the weight of the points of `X` involved. -/
theorem allocation (R : ℕ) (A : Finset X → Prop)
    (hA : ∀ T T', A T → A T' → (T ∩ T').Nonempty) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x ≤ 1 ∧
      ∀ (E : Finset (X ⊕ Fin (2 * R))) (S : Finset X), E.card ≤ 2 * R →
        (∀ x, Sum.inl x ∈ E → x ∈ S) →
        2 * (cnt R A E : ℝ) ≤ ((2 * R).choose R : ℝ) * ∑ x ∈ S, p x := by
  classical
  obtain ⟨u', hu⟩ := exists_generic (n := 2 * R) (Y := X ⊕ Fin (2 * R))
  let u : X → Fin (2 * R) → ℝ := fun x => u' (Sum.inl x)
  have hcard : Fintype.card (Ix R) = (2 * R).choose R := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hN : (0 : ℝ) < ((2 * R).choose R : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  let f : Ix R × Ix R → (X → Sgn (2 * R)) → ℝ := fun q w => zent wsign (cmp R) (wsp A u univ w) q
  obtain ⟨p, hp0, hp1, hp2⟩ := exists_allocation univ f fun q _ => avg_zent A u univ q
  refine ⟨fun x => p x / ((2 * R).choose R : ℝ), fun x => div_nonneg (hp0 x) hN.le, ?_, ?_⟩
  · rw [← sum_div, div_le_one hN, hp1, ← avg_sum, ← avg_const (X := X) (G := Sgn (2 * R))
      ((2 * R).choose R : ℝ)]
    refine avg_mono fun w => ?_
    rw [sum_zent_mul le_rfl (wsp_isotropic hA u univ w), ← hcard]
    exact_mod_cast two_finrank_le (wsp_isotropic hA u univ w)
  · intro E S hE hS
    rw [← sum_div, mul_div_cancel₀ _ hN.ne']
    refine le_trans ?_ (hp2 S)
    have h := le_energy_of_witness univ f
      (fun q w => zent wsign (cmp R) (wsp A u S w) q) S
      (fun w => 2 * (Module.finrank ℝ (wsp A u S w) : ℝ)) ?_ ?_ ?_
    · refine le_trans ?_ h
      rw [← avg_const (X := X) (G := Sgn (2 * R)) (2 * (cnt R A E : ℝ))]
      refine avg_mono fun w => ?_
      have := cnt_le_finrank A u' hu E hE S hS w
      have h' : (cnt R A E : ℝ) ≤ Module.finrank ℝ (wsp A u S w) := by exact_mod_cast this
      linarith
    · intro q _
      refine cond_eq_self S _ fun w w' hww => ?_
      have : gens A u S w = gens A u S w' := by
        unfold gens
        ext y
        refine exists_congr fun v => and_congr Iff.rfl (exists_congr fun T => and_congr Iff.rfl ?_)
        refine and_congr_right fun hTS => forall₂_congr fun t ht => ?_
        unfold col
        rw [hww t (hTS ht)]
      unfold wsp
      rw [this]
    · intro w
      exact sum_zent_mul (wsp_mono A u (subset_univ S) w) (wsp_isotropic hA u univ w)
    · intro w
      exact sum_zent_mul le_rfl (wsp_isotropic hA u S w)

end Alloc

end HolroydTalbotDoublePartitions
