import Conjectures.BoundedDegreeComplementRigidity.Varieties
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Proposition 10 is sharp

`bip q D` is the disjoint union of `q` copies of `K_{D,D}`.  The matrices in `L_F` that have rank
`r` in each of the `q` blocks form a set of dimension `q (2 D r - r ^ 2)`, and this is the bound of
Proposition 10 for `ρ = 2 r q`.
-/

open Finset Module Matrix MvPolynomial

namespace BoundedDegreeComplementRigidity

variable {q D r : ℕ}

/-- The vertices of `q` disjoint copies of `K_{D,D}`. -/
abbrev Vert (q D : ℕ) := Fin q × (Fin D ⊕ Fin D)

/-- The disjoint union of `q` copies of `K_{D,D}`. -/
def bip (q D : ℕ) : SimpleGraph (Vert q D) where
  Adj x y := x.1 = y.1 ∧ x.2.isLeft ≠ y.2.isLeft
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem bip_adj {x y : Vert q D} : (bip q D).Adj x y ↔ x.1 = y.1 ∧ x.2.isLeft ≠ y.2.isLeft :=
  Iff.rfl

instance : DecidableRel (bip q D).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2.isLeft ≠ y.2.isLeft))

theorem bip_degree (x : Vert q D) : (bip q D).degree x = D := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  obtain ⟨s, a | a⟩ := x
  · have : (bip q D).neighborFinset (s, .inl a) =
        (univ : Finset (Fin D)).image fun b => (s, .inr b) := by
      ext ⟨t, b | b⟩ <;> rw [SimpleGraph.mem_neighborFinset, bip_adj] <;> simp
    rw [this, card_image_of_injective _ fun b b' h => by simpa using h, card_univ, Fintype.card_fin]
  · have : (bip q D).neighborFinset (s, .inr a) =
        (univ : Finset (Fin D)).image fun b => (s, .inl b) := by
      ext ⟨t, b | b⟩ <;> rw [SimpleGraph.mem_neighborFinset, bip_adj] <;> simp
    rw [this, card_image_of_injective _ fun b b' h => by simpa using h, card_univ, Fintype.card_fin]

/-- The block with index `s` of a matrix. -/
def blk {A : Type*} (W : Matrix (Vert q D) (Vert q D) A) (s : Fin q) : Matrix (Fin D) (Fin D) A :=
  W.submatrix (fun a => (s, .inl a)) fun b => (s, .inr b)

/-- The matrices in `L_F` that have rank `r` in each block. -/
def blockSet (q D r : ℕ) : Set (Vert q D × Vert q D → ℂ) :=
  {w | mat w ∈ symSpace ℂ (bip q D) ∧ ∀ s, (blk (mat w) s).rank = r}

theorem mulVec_bip {W : Matrix (Vert q D) (Vert q D) ℂ} (hW : W ∈ symSpace ℂ (bip q D))
    (x : Vert q D → ℂ) (s : Fin q) :
    (∀ a, (W *ᵥ x) (s, .inl a) = (blk W s *ᵥ fun b => x (s, .inr b)) a) ∧
      ∀ b, (W *ᵥ x) (s, .inr b) = ((blk W s)ᵀ *ᵥ fun a => x (s, .inl a)) b := by
  have h0 : ∀ i : Vert q D, ∀ g : Fin D → Vert q D, Function.Injective g →
      (∀ y, y ∉ Set.range g → W i y = 0) → (W *ᵥ x) i = ∑ b, W i (g b) * x (g b) := by
    intro i g hg h
    symm
    exact Fintype.sum_of_injective g hg _ (fun y => W i y * x y)
      (fun y hy => by rw [h y hy, zero_mul]) fun _ => rfl
  constructor
  · intro a
    refine h0 _ (fun b => (s, .inr b)) (fun b b' h => by simpa using h) fun y hy => hW.2 _ _ ?_
    rintro ⟨h1, h2⟩
    obtain ⟨t, c | c⟩ := y
    · exact h2 rfl
    · exact hy ⟨c, by simpa using h1⟩
  · intro b
    refine (h0 _ (fun a => (s, .inl a)) (fun b b' h => by simpa using h) fun y hy =>
      hW.2 _ _ ?_).trans (sum_congr rfl fun a _ => ?_)
    · rintro ⟨h1, h2⟩
      obtain ⟨t, c | c⟩ := y
      · exact hy ⟨c, by simpa using h1⟩
      · exact h2 rfl
    · rw [hW.1.apply]; rfl

/-- The rank is the sum of the ranks of all blocks and their transposes. -/
theorem blockSet_subset : blockSet q D r ⊆ Xset (bip q D) (2 * r * q) := by
  rintro w ⟨hW, hr⟩
  refine ⟨hW, ?_⟩
  set W := mat w
  let e : Ker W ≃ₗ[ℂ] ∀ s, Ker (blk W s)ᵀ × Ker (blk W s) :=
    { toFun := fun x s => (⟨fun a => x.1 (s, .inl a), mem_Ker.2 (funext fun b => by
        rw [← (mulVec_bip hW x.1 s).2, mem_Ker.1 x.2]; rfl)⟩,
        ⟨fun b => x.1 (s, .inr b), mem_Ker.2 (funext fun a => by
          rw [← (mulVec_bip hW x.1 s).1, mem_Ker.1 x.2]; rfl)⟩)
      invFun := fun z => ⟨fun i => i.2.elim (z i.1).1.1 (z i.1).2.1, mem_Ker.2 (by
        funext ⟨s, i⟩
        rcases i with a | b
        · rw [(mulVec_bip hW _ s).1]; exact congrFun (mem_Ker.1 (z s).2.2) a
        · rw [(mulVec_bip hW _ s).2]; exact congrFun (mem_Ker.1 (z s).1.2) b)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (funext fun ⟨s, i⟩ => by rcases i with a | b <;> rfl)
      right_inv := fun z => rfl }
  have h1 := e.finrank_eq
  rw [Module.finrank_pi_fintype] at h1
  have h2 : ∀ s, finrank ℂ (Ker (blk W s)ᵀ × Ker (blk W s)) + 2 * r = 2 * D := fun s => by
    have h3 := finrank_Ker (blk W s)
    have h4 := finrank_Ker (blk W s)ᵀ
    rw [rank_transpose, hr s, Fintype.card_fin] at h4
    rw [hr s, Fintype.card_fin] at h3
    rw [Module.finrank_prod]; omega
  have h3 : finrank ℂ (Ker W) + 2 * r * q = 2 * D * q := by
    have h4 := Finset.sum_congr rfl fun s (_ : s ∈ (univ : Finset (Fin q))) => h2 s
    rw [sum_add_distrib, ← h1, sum_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      smul_eq_mul] at h4
    linarith
  have h4 := finrank_Ker W
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h4
  have h5 : q * (D + D) = 2 * D * q := by ring
  omega

/-! ## A generic point -/

/-- The free entries of the matrices. -/
abbrev Free (q D r : ℕ) := Fin q × {x : Fin D × Fin D // (x.1 : ℕ) < r ∨ (x.2 : ℕ) < r}

theorem card_Free (hr : r ≤ D) : Fintype.card (Free q D r) + q * r ^ 2 = q * (2 * D * r) := by
  have h1 : (univ.filter fun x : Fin D × Fin D => ¬ ((x.1 : ℕ) < r ∨ (x.2 : ℕ) < r)) =
      (univ.filter fun a : Fin D => ¬ (a : ℕ) < r) ×ˢ
        univ.filter fun a : Fin D => ¬ (a : ℕ) < r := by
    ext ⟨a, b⟩; simp
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin D × Fin D)))
    fun x => (x.1 : ℕ) < r ∨ (x.2 : ℕ) < r
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin D))) fun a => (a : ℕ) < r
  rw [Fin.card_filter_val_lt, min_eq_right hr, card_univ, Fintype.card_fin] at h3
  rw [h1, card_product, card_univ, Fintype.card_prod, Fintype.card_fin] at h2
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, ← mul_add]
  congr 1
  set m := #(univ.filter fun a : Fin D => ¬ (a : ℕ) < r)
  rw [← h3] at h2 ⊢
  nlinarith

section Point

variable {K : Type} [Field K] (hr : r ≤ D) (y : Free q D r → K)

/-- The top left part of a block. -/
def ptP (s : Fin q) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => y (s, ⟨(Fin.castLE hr i, Fin.castLE hr j), Or.inl i.2⟩)

/-- The left part of a block. -/
def ptA (s : Fin q) : Matrix (Fin D) (Fin r) K :=
  Matrix.of fun a j => y (s, ⟨(a, Fin.castLE hr j), Or.inr j.2⟩)

/-- The top part of a block. -/
def ptC (s : Fin q) : Matrix (Fin r) (Fin D) K :=
  Matrix.of fun i b => y (s, ⟨(Fin.castLE hr i, b), Or.inl i.2⟩)

/-- The block of rank `r` with the given free entries. -/
noncomputable def ptM (s : Fin q) : Matrix (Fin D) (Fin D) K :=
  ptA hr y s * (ptP hr y s)⁻¹ * ptC hr y s

/-- The matrix with these blocks. -/
noncomputable def ptW : Vert q D × Vert q D → K
  | ((s, .inl a), (t, .inr b)) => if s = t then ptM hr y s a b else 0
  | ((s, .inr b), (t, .inl a)) => if s = t then ptM hr y s a b else 0
  | _ => 0

theorem ptW_mem : mat (ptW hr y) ∈ symSpace K (bip q D) := by
  refine ⟨Matrix.IsSymm.ext ?_, ?_⟩
  · rintro ⟨s, a | a⟩ ⟨t, b | b⟩ <;> simp only [mat_apply, ptW]
    · by_cases h : t = s
      · subst h; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    · by_cases h : t = s
      · subst h; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · rintro ⟨s, a | a⟩ ⟨t, b | b⟩ h <;> simp only [mat_apply, ptW]
    · exact ite_eq_right fun h' => h ⟨h', by simp⟩
    · exact ite_eq_right fun h' => h ⟨h', by simp⟩

theorem blk_ptW (s : Fin q) : blk (mat (ptW hr y)) s = ptM hr y s := by
  ext a b
  simp only [blk, submatrix_apply, mat_apply, ptW, ite_true]

variable {hr y}

theorem ptM_apply {s : Fin q} (hP : (ptP hr y s).det ≠ 0) (a b : Fin D)
    (h : (a : ℕ) < r ∨ (b : ℕ) < r) : ptM hr y s a b = y (s, ⟨(a, b), h⟩) := by
  have hU := isUnit_iff_ne_zero.2 hP
  rcases h with h | h
  · have h1 : ∀ i, (ptA hr y s * (ptP hr y s)⁻¹) a i = (1 : Matrix (Fin r) (Fin r) K) ⟨a, h⟩ i :=
      fun i => by rw [← mul_nonsing_inv _ hU]; rfl
    rw [ptM, Matrix.mul_apply]
    simp only [h1, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rfl
  · have h1 : ∀ i, ((ptP hr y s)⁻¹ * ptC hr y s) i b = (1 : Matrix (Fin r) (Fin r) K) i ⟨b, h⟩ :=
      fun i => by rw [← nonsing_inv_mul _ hU]; rfl
    rw [ptM, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [h1, Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rfl

theorem minor_ptM {s : Fin q} (hP : (ptP hr y s).det ≠ 0) :
    (ptM hr y s).submatrix (Fin.castLE hr) (Fin.castLE hr) = ptP hr y s := by
  ext i j
  exact ptM_apply hP _ _ (Or.inl i.2)

theorem rank_ptM_le (s : Fin q) : (ptM hr y s).rank ≤ r := by
  refine (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans ?_)
  rw [Fintype.card_fin]

theorem det_ptP_ne_zero [Algebra ℂ K] (hy : AlgebraicIndependent ℂ y) (s : Fin q) :
    (ptP hr y s).det ≠ 0 := by
  let ι : Fin r × Fin r → Free q D r := fun x =>
    (s, ⟨(Fin.castLE hr x.1, Fin.castLE hr x.2), Or.inl x.1.2⟩)
  have hι : Function.Injective ι := fun x x' h => by
    have h1 := congrArg (fun z : Free q D r => z.2.1) h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact Prod.ext (Fin.castLE_injective hr h2) (Fin.castLE_injective hr h3)
  have h1 : (ptP hr y s).det = aeval (y ∘ ι) (mvPolynomialX (Fin r) (Fin r) ℂ).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [ptP, ι]
  rw [h1]
  exact fun h => det_mvPolynomialX_ne_zero (Fin r) ℂ
    ((injective_iff_map_eq_zero _).1 (hy.comp ι hι) _ h)

/-- The generic point of the set of matrices of rank `r` in each block. -/
theorem vanish_blockSet [Algebra ℂ K] (hy : AlgebraicIndependent ℂ y) :
    (blockSet q D r).Nonempty ∧
      ∀ p ∈ vanishingIdeal ℂ (blockSet q D r), aeval (ptW hr y) p = 0 := by
  let e : Fin q → Fin r → Vert q D := fun s i => (s, .inl (Fin.castLE hr i))
  let f : Fin q → Fin r → Vert q D := fun s i => (s, .inr (Fin.castLE hr i))
  have hδ : ∀ {L : Type} [Field L] [Algebra ℂ L] (x : Vert q D × Vert q D → L),
      aeval x (∏ s, ((mat X).submatrix (e s) (f s)).det : MvPolynomial (Vert q D × Vert q D) ℂ) =
        ∏ s, ((blk (mat x) s).submatrix (Fin.castLE hr) (Fin.castLE hr)).det := fun x => by
    rw [map_prod]
    exact prod_congr rfl fun s _ => aeval_minor x _ _
  refine vanish_of_specialization (δ := ∏ s, ((mat X).submatrix (e s) (f s)).det) ?_
    fun w hw h0 => ⟨symSpace_specialization _ hw (ptW_mem hr y), fun s => le_antisymm ?_ ?_⟩
  · rw [hδ, prod_ne_zero_iff]
    intro s _
    rw [blk_ptW, minor_ptM (det_ptP_ne_zero hy s)]
    exact det_ptP_ne_zero hy s
  · let ι : Fin D × Fin D → Vert q D × Vert q D := fun x => ((s, .inl x.1), (s, .inr x.2))
    have h1 := rank_specialization (x := ptW hr y ∘ ι) (w := w ∘ ι) fun p hp => by
      rw [← aeval_rename] at hp ⊢
      exact hw _ hp
    refine h1.trans ?_
    have h2 : mat (ptW hr y ∘ ι) = blk (mat (ptW hr y)) s := rfl
    rw [h2, blk_ptW]
    exact rank_ptM_le s
  · rw [hδ w, prod_ne_zero_iff] at h0
    exact (le_rank_iff _).2 ⟨_, _, h0 s (mem_univ s)⟩

theorem card_Free_le_dimVar (hr : r ≤ D) :
    ((Fintype.card (Free q D r) : ℕ) : WithBot ℕ∞) ≤ dimVar (blockSet q D r) := by
  let S := MvPolynomial (Free q D r) ℂ
  let y : Free q D r → FractionRing S := fun o => algebraMap S (FractionRing S) (X o)
  have hy : AlgebraicIndependent ℂ y := (algebraicIndependent_X _ ℂ).map'
    (f := IsScalarTower.toAlgHom ℂ S (FractionRing S)) (IsFractionRing.injective S _)
  let ε := (Fintype.equivFin (Free q D r)).symm
  refine le_dim (aeval (R := ℂ) (ptW hr y)) (vanish_blockSet hy).2 (z := fun i => y (ε i))
    (fun i => ?_) (hy.comp ε ε.injective)
  obtain ⟨s, ⟨⟨a, b⟩, h⟩⟩ := ε i
  refine ⟨X ((s, .inl a), (s, .inr b)), ?_⟩
  change aeval (ptW hr y) (X _) = _
  rw [aeval_X]
  exact (congrFun (congrFun (blk_ptW hr y s) a) b).trans (ptM_apply (det_ptP_ne_zero hy s) a b h)

end Point

/-- **Proposition 10 is sharp.**  Let `F` consist of `q` disjoint copies of `K_{D,D}`, so
`n = 2 D q`, and let `ρ = 2 r q` with `r ≤ D`.  The matrices in `L_F` that have rank `r` in each of
the `q` blocks have rank `ρ`.  They form a set of dimension `q (2 D r - r ^ 2)`, which is equal to
`D ρ (1 - ρ / (2 n))`.  So this is also the dimension of `X_ρ`. -/
theorem dimVar_blockSet (hq : 1 ≤ q) (hD : 1 ≤ D) (hr : r ≤ D) :
    blockSet q D r ⊆ Xset (bip q D) (2 * r * q) ∧
    dimVar (blockSet q D r) = (q * (2 * D * r - r ^ 2) : ℕ) ∧
    dimVar (Xset (bip q D) (2 * r * q)) = (q * (2 * D * r - r ^ 2) : ℕ) ∧
    ((q * (2 * D * r - r ^ 2) : ℕ) : ℝ) = D * (2 * r * q : ℕ) *
      (1 - (2 * r * q : ℕ) / (2 * Fintype.card (Vert q D))) := by
  have hcard : Fintype.card (Free q D r) = q * (2 * D * r - r ^ 2) := by
    rw [Nat.mul_sub, ← card_Free hr, Nat.add_sub_cancel]
  have hle : r ^ 2 ≤ 2 * D * r := by nlinarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have heq : ((q * (2 * D * r - r ^ 2) : ℕ) : ℝ) = D * (2 * r * q : ℕ) *
      (1 - (2 * r * q : ℕ) / (2 * Fintype.card (Vert q D))) := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    push_cast [Nat.cast_sub hle]
    field_simp
    ring
  have h1 := card_Free_le_dimVar (q := q) hr
  rw [hcard] at h1
  have h2 := dimVar_mono (blockSet_subset (q := q) (D := D) (r := r))
  have hne : (Xset (bip q D) (2 * r * q)).Nonempty := by
    let S := MvPolynomial (Free q D r) ℂ
    have hy : AlgebraicIndependent ℂ fun o : Free q D r =>
        algebraMap S (FractionRing S) (X o) := (algebraicIndependent_X _ ℂ).map'
      (f := IsScalarTower.toAlgHom ℂ S (FractionRing S)) (IsFractionRing.injective S _)
    exact (vanish_blockSet (hr := hr) hy).1.mono blockSet_subset
  obtain ⟨t, h3, h4⟩ := dimVar_Xset_le (bip q D) (fun i => (bip_degree i).le) hne
  rw [← heq] at h4
  have h5 : dimVar (Xset (bip q D) (2 * r * q)) ≤ (q * (2 * D * r - r ^ 2) : ℕ) := by
    rw [h3]; exact_mod_cast (Nat.cast_le (α := ℝ)).1 h4
  exact ⟨blockSet_subset, le_antisymm (h2.trans h5) h1, le_antisymm h5 (h1.trans h2), heq⟩

end BoundedDegreeComplementRigidity
