import Conjectures.RandomGraphRigidity.LinRank
import Conjectures.RandomGraphRigidity.Rand
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The rank of patterns of products

For generic vectors `a r`, `b c` in `ℝ^k` the number `s k E` is the rank of the products
`a r ⊗ b c` with `(r, c) ∈ E`.  This file proves the block inequality (Lemma 6 of the text),
the symmetry of `s`, and the properties of the closure `cl k E`.
-/

open Finset Module Submodule

namespace RandomGraphRigidity

set_option linter.unusedSectionVars false

variable {R C R' C' : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  [Fintype R'] [DecidableEq R'] [Fintype C'] [DecidableEq C'] {k : ℕ}

/-- The product `a r ⊗ b c`, as a matrix. -/
def ten (a : R → Fin k → ℝ) (b : C → Fin k → ℝ) (e : R × C) : Fin k × Fin k → ℝ :=
  fun x => a e.1 x.1 * b e.2 x.2

/-- A generic family of vectors for the rows and the columns. -/
def GenPair (a : R → Fin k → ℝ) (b : C → Fin k → ℝ) : Prop :=
  AlgebraicIndependent ℚ fun x : (R ⊕ C) × Fin k => Sum.elim a b x.1 x.2

theorem exists_genPair (R C : Type*) [Fintype R] [Fintype C] (k : ℕ) :
    ∃ x : (R → Fin k → ℝ) × (C → Fin k → ℝ), GenPair x.1 x.2 := by
  obtain ⟨x, hx, -⟩ := BukhIndependentDistances.exists_algIndep (ι := (R ⊕ C) × Fin k)
    (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨(fun r i => x (.inl r, i), fun c i => x (.inr c, i)), ?_⟩
  unfold GenPair
  convert hx using 1
  funext ⟨y, i⟩
  cases y <;> rfl

/-- The rank of generic products in the positions `E`. -/
noncomputable def s (k : ℕ) (E : Finset (R × C)) : ℕ :=
  vr (ten (exists_genPair R C k).choose.1 (exists_genPair R C k).choose.2) (E : Set (R × C))

theorem vr_ten_le {a : R → Fin k → ℝ} {b : C → Fin k → ℝ} (h : GenPair a b)
    (a' : R → Fin k → ℝ) (b' : C → Fin k → ℝ) (E : Finset (R × C)) :
    vr (ten a' b') (E : Set (R × C)) ≤ vr (ten a b) (E : Set (R × C)) := by
  have h1 := vr_generic (fun (e : R × C) (x : Fin k × Fin k) =>
    (MvPolynomial.X (Sum.inl e.1, x.1) * MvPolynomial.X (Sum.inr e.2, x.2) :
      MvPolynomial ((R ⊕ C) × Fin k) ℚ)) (fun x => Sum.elim a' b' x.1 x.2) h E
  simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr] at h1
  exact h1

/-- `s` is the rank at every generic family. -/
theorem s_eq {a : R → Fin k → ℝ} {b : C → Fin k → ℝ} (h : GenPair a b) (E : Finset (R × C)) :
    s k E = vr (ten a b) (E : Set (R × C)) :=
  le_antisymm (vr_ten_le h _ _ E) (vr_ten_le (exists_genPair R C k).choose_spec _ _ E)

/-- `s` is at least the rank at every family. -/
theorem le_s (a : R → Fin k → ℝ) (b : C → Fin k → ℝ) (E : Finset (R × C)) :
    vr (ten a b) (E : Set (R × C)) ≤ s k E :=
  vr_ten_le (exists_genPair R C k).choose_spec _ _ E

theorem s_mono {E F : Finset (R × C)} (h : E ⊆ F) : s k E ≤ s k F :=
  vr_mono _ (coe_subset.2 h)

theorem s_le_card (E : Finset (R × C)) : s k E ≤ #E := vr_card_le _ E

theorem s_le_sq (E : Finset (R × C)) : s k E ≤ k * k := by
  have h := vr_le_finrank (ten (exists_genPair R C k).choose.1 (exists_genPair R C k).choose.2)
    (E : Set (R × C))
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h

theorem s_gain {E F : Finset (R × C)} (h : E ⊆ F) (X : Finset (R × C)) :
    s k (F ∪ X) + s k E ≤ s k (E ∪ X) + s k F := by
  have := vr_gain (ten (exists_genPair R C k).choose.1 (exists_genPair R C k).choose.2)
    (coe_subset.2 h) (X : Set (R × C))
  unfold s
  rwa [coe_union, coe_union]

theorem s_univ (hR : k ≤ Fintype.card R) (hC : k ≤ Fintype.card C) :
    s k (univ : Finset (R × C)) = k * k := by
  refine le_antisymm (s_le_sq _) ?_
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := R) (by simpa using hR)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := C) (by simpa using hC)
  refine le_trans ?_ (le_s (fun r i => if f i = r then 1 else 0)
    (fun c i => if g i = c then 1 else 0) univ)
  have h1 : span ℝ (ten (fun r i => if f i = r then (1 : ℝ) else 0)
      (fun c i => if g i = c then (1 : ℝ) else 0) '' ((univ : Finset (R × C)) : Set (R × C))) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin k × Fin k)).span_eq, span_le]
    rintro _ ⟨x, rfl⟩
    refine subset_span ⟨(f x.1, g x.2), by simp, ?_⟩
    funext y
    simp only [ten, Pi.basisFun_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq,
      Prod.ext_iff]
    by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = x.2 <;> simp [h1, h2]
  rw [vr, h1, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]

theorem le_s_add_card (hR : k ≤ Fintype.card R) (hC : k ≤ Fintype.card C) (E : Finset (R × C)) :
    k * k ≤ s k E + #(univ \ E) := by
  have h := vr_union_card (ten (exists_genPair R C k).choose.1 (exists_genPair R C k).choose.2)
    (E : Set (R × C)) (univ \ E)
  rw [← s_univ hR hC]
  unfold s
  rwa [← coe_union, Finset.union_sdiff_of_subset (subset_univ E)] at h

/-! ## Symmetry -/

/-- The rank does not change when the rows and the columns are renamed or enlarged. -/
theorem s_image {σ : R' → R} {τ : C' → C} (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (E : Finset (R' × C')) : s k (E.image (Prod.map σ τ)) = s k E := by
  have key : ∀ (a : R → Fin k → ℝ) (b : C → Fin k → ℝ),
      vr (ten a b) ((E.image (Prod.map σ τ) : Finset (R × C)) : Set (R × C)) =
        vr (ten (a ∘ σ) (b ∘ τ)) (E : Set (R' × C')) := by
    intro a b
    unfold vr
    rw [coe_image, Set.image_image]
    rfl
  refine le_antisymm ?_ ?_
  · rw [s, key]; exact le_s _ _ _
  · obtain ⟨⟨a, b⟩, h⟩ := exists_genPair R' C' k
    rw [s_eq h]
    have h1 := key (Function.extend σ a 0) (Function.extend τ b 0)
    rw [Function.extend_comp hσ, Function.extend_comp hτ] at h1
    rw [← h1]
    exact le_s _ _ _

/-! ## The closure -/

/-- The closure of a pattern. -/
noncomputable def cl (k : ℕ) (E : Finset (R × C)) : Finset (R × C) :=
  univ.filter fun e => s k (insert e E) = s k E

theorem mem_cl {E : Finset (R × C)} {e : R × C} : e ∈ cl k E ↔ s k (insert e E) = s k E := by
  simp [cl]

theorem mem_cl_iff {a : R → Fin k → ℝ} {b : C → Fin k → ℝ} (h : GenPair a b)
    {E : Finset (R × C)} {e : R × C} :
    e ∈ cl k E ↔ ten a b e ∈ span ℝ (ten a b '' (E : Set (R × C))) := by
  rw [mem_cl, s_eq h, s_eq h, mem_span_iff_vr, coe_insert]

theorem subset_cl (E : Finset (R × C)) : E ⊆ cl k E := fun e he => by
  rw [mem_cl, insert_eq_of_mem he]

theorem cl_mono {E F : Finset (R × C)} (h : E ⊆ F) : cl k E ⊆ cl k F := by
  obtain ⟨⟨a, b⟩, hab⟩ := exists_genPair R C k
  intro e he
  rw [mem_cl_iff hab] at he ⊢
  exact span_mono (Set.image_mono (coe_subset.2 h)) he

theorem s_cl (E : Finset (R × C)) : s k (cl k E) = s k E := by
  obtain ⟨⟨a, b⟩, hab⟩ := exists_genPair R C k
  rw [s_eq hab, s_eq hab, ← vr_closure (ten a b) (E : Set (R × C))]
  congr 1
  ext e
  rw [mem_coe, mem_cl_iff hab]
  rfl

theorem mem_cl_image {σ : R' → R} {τ : C' → C} (hσ : Function.Injective σ)
    (hτ : Function.Injective τ) (E : Finset (R' × C')) (e : R' × C') :
    Prod.map σ τ e ∈ cl k (E.image (Prod.map σ τ)) ↔ e ∈ cl k E := by
  rw [mem_cl, mem_cl, ← image_insert, s_image hσ hτ, s_image hσ hτ]

/-- The elements of `F` that are not spanned by the others are independent. -/
theorem card_coloops_le (F : Finset (R × C)) :
    #(F.filter fun e => e ∉ cl k (F \ {e})) ≤ s k F := by
  obtain ⟨⟨a, b⟩, hab⟩ := exists_genPair R C k
  rw [s_eq hab]
  refine card_le_vr_of_coloops _ _ _ (coe_subset.2 (filter_subset _ _)) fun e he => ?_
  have := (mem_filter.1 he).2
  rw [mem_cl_iff hab, coe_sdiff, coe_singleton] at this
  exact this

/-! ## Blocks -/

/-- The part of a pattern in the block of the row class `x.1` and the column class `x.2`. -/
def blk {m : ℕ} (x : Fin m × Fin m) (E : Finset ((Fin m × R) × (Fin m × C))) : Finset (R × C) :=
  univ.filter fun e => ((x.1, e.1), (x.2, e.2)) ∈ E

/-- The vector `w`, placed in the summand number `a`. -/
noncomputable def place {m k k' : ℕ} (h : m * k' ≤ k) (a : Fin m) (w : Fin k' → ℝ) : Fin k → ℝ :=
  Function.extend (fun x : Fin m × Fin k' => Fin.castLE h (finProdFinEquiv x))
    (fun x => if x.1 = a then w x.2 else 0) 0

theorem place_apply {m k k' : ℕ} (h : m * k' ≤ k) (a : Fin m) (w : Fin k' → ℝ)
    (x : Fin m × Fin k') :
    place h a w (Fin.castLE h (finProdFinEquiv x)) = if x.1 = a then w x.2 else 0 := by
  unfold place
  exact ((Fin.castLE_injective h).comp finProdFinEquiv.injective).extend_apply _ _ x

/-- **Lemma 6** (the block inequality). -/
theorem sum_blk_le {m k' : ℕ} (h : m * k' ≤ k) (E : Finset ((Fin m × R) × (Fin m × C))) :
    ∑ x : Fin m × Fin m, s k' (blk x E) ≤ s k E := by
  obtain ⟨⟨a, b⟩, hab⟩ := exists_genPair R C k'
  let A : Fin m × R → Fin k → ℝ := fun r => place h r.1 (a r.2)
  let B : Fin m × C → Fin k → ℝ := fun c => place h c.1 (b c.2)
  let j : Fin m × Fin m → R × C → (Fin m × R) × (Fin m × C) :=
    fun x e => ((x.1, e.1), (x.2, e.2))
  let L : Fin m × Fin m → (Fin k × Fin k → ℝ) →ₗ[ℝ] (Fin k' × Fin k' → ℝ) := fun x =>
    LinearMap.funLeft ℝ ℝ fun y : Fin k' × Fin k' =>
      (Fin.castLE h (finProdFinEquiv (x.1, y.1)), Fin.castLE h (finProdFinEquiv (x.2, y.2)))
  have h1 := sum_vr_le (ten A B) (fun _ => ten a b) j L (by
    intro x y e
    funext z
    simp only [L, LinearMap.funLeft_apply, ten, A, B, j, place_apply]
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2, Prod.ext_iff, ten])
    (E : Set _)
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (h1.trans (le_s A B E))
  rw [s_eq hab]
  refine vr_mono _ fun e he => ?_
  simpa [blk] using he

end RandomGraphRigidity
