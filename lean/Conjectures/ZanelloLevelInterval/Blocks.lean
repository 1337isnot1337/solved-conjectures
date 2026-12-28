import Conjectures.ZanelloLevelInterval.ChangeVars

/-!
# Forms with a common space of derivatives

Forms `F i` of degree `e` in separate blocks of variables `X i` have a block structure if
contracting `F i` by the variables of its own block always gives the same space `C`. The dimensions
of the contractions of such forms are computed from those of `C`.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ ι : Type*}

/-- Forms `F i` with blocks of linear forms `X i`, all of whose contractions span `C`. The base has
dimension `k`. -/
structure Blocks (F : ι → Fun σ K) (C : Submodule K (Fun σ K))
    (X : ι → Submodule K (MvPolynomial σ K)) (e k : ℕ) : Prop where
  form : ∀ i, F i ∈ Form σ K e
  le_pol : ∀ i, X i ≤ Pol σ K 1
  kill : ∀ i l, i ≠ l → ∀ x ∈ X i, con x (F l) = 0
  map_eq : ∀ i, (X i).map (con.flip (F i)) = C
  kill_C : ∀ i, ∀ x ∈ X i, ∀ c ∈ C, con x c = 0
  finrank_add : finrank K ↥(⨆ i, X i) + k = finrank K (Pol σ K 1)

/-- Functionals annihilated by every block. -/
noncomputable def basePart (X : ι → Submodule K (MvPolynomial σ K)) : Submodule K (Fun σ K) :=
  ⨅ i, ⨅ x : X i, LinearMap.ker (con x.1)

theorem mem_basePart {X : ι → Submodule K (MvPolynomial σ K)} {G : Fun σ K} :
    G ∈ basePart X ↔ ∀ i, ∀ x ∈ X i, con x G = 0 := by
  simp [basePart]

theorem finrank_submodule_pi {K ι : Type*} [Field K] [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (p : ∀ i, Submodule K (V i))
    [∀ i, FiniteDimensional K (p i)] :
    finrank K (Submodule.pi Set.univ p) = ∑ i, finrank K (p i) := by
  let f : (∀ i, p i) →ₗ[K] (∀ i, V i) :=
    LinearMap.pi fun i => (p i).subtype ∘ₗ LinearMap.proj i
  have hf : LinearMap.range f = Submodule.pi Set.univ p := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩ i _
      exact (w i).2
    · intro hv
      exact ⟨fun i => ⟨v i, hv i trivial⟩, rfl⟩
  have hi : Function.Injective f := fun v w h => funext fun i => Subtype.ext (congrFun h i)
  rw [← hf, LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype]

theorem finrank_map_add_ker {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V') (D : Submodule K V) [FiniteDimensional K D] :
    finrank K (D.map f) + finrank K ↥(D ⊓ LinearMap.ker f) = finrank K D := by
  have h1 := (f.domRestrict D).finrank_range_add_finrank_ker
  have h2 : (LinearMap.ker (f.domRestrict D)).map D.subtype = D ⊓ LinearMap.ker f := by
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  rwa [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq, h2] at h1

/-- Restriction of the contraction action to one block of variables. -/
noncomputable def blockMap (X : Submodule K (MvPolynomial σ K)) :
    Fun σ K →ₗ[K] (X → Fun σ K) :=
  LinearMap.pi fun x => con x.1

@[simp] theorem blockMap_apply (X : Submodule K (MvPolynomial σ K)) (G : Fun σ K) (x : X) :
    blockMap X G x = con x.1 G := rfl

namespace Blocks

variable {F : ι → Fun σ K} {C : Submodule K (Fun σ K)}
  {X : ι → Submodule K (MvPolynomial σ K)} {e k : ℕ}

theorem span_le (h : Blocks F C X e k) : Submodule.span K (Set.range F) ≤ Form σ K e := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h.form i

theorem C_le [Nonempty ι] (h : Blocks F C X (e + 1) k) : C ≤ Form σ K e := by
  rw [← h.map_eq (Classical.arbitrary ι), Submodule.map_le_iff_le_comap]
  exact fun x hx => con_mem (h.form _) (h.le_pol _ hx) (add_comm 1 e)

theorem der_C_le [Nonempty ι] (h : Blocks F C X e k) (m : ℕ) :
    Der m C ≤ Der (m + 1) (Submodule.span K (Set.range F)) ⊓ basePart X := by
  refine der_le.2 fun g hg c hc => ⟨?_, ?_⟩
  · have i := Classical.arbitrary ι
    rw [← h.map_eq i] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [LinearMap.flip_apply, ← con_mul]
    exact con_mem_der (IsHomogeneous.mul hg (h.le_pol i hx)) (Submodule.subset_span ⟨i, rfl⟩)
  · refine mem_basePart.2 fun i x hx => ?_
    rw [con_comm, h.kill_C i x hx c hc, map_zero]

/-- The base part of the contractions is a space of forms in `k` variables. -/
theorem finrank_base_le [Finite σ] (h : Blocks F C X e k) {m j : ℕ} (hj : m + j = e) :
    finrank K ↥(Der m (Submodule.span K (Set.range F)) ⊓ basePart X) ≤ Nat.multichoose k j := by
  refine finrank_le_multichoose (L := ⨆ i, X i) (iSup_le h.le_pol) h.finrank_add ?_
    (inf_le_left.trans (der_le_form h.span_le hj))
  intro G hG l hl
  have : ⨆ i, X i ≤ LinearMap.ker (con.flip G) :=
    iSup_le fun i x hx => mem_basePart.1 hG.2 i x hx
  exact this hl

theorem blockMap_eq_zero (h : Blocks F C X e k) (g : MvPolynomial σ K) {i l : ι} (hil : i ≠ l) :
    blockMap (X l) (con g (F i)) = 0 := by
  funext x
  rw [blockMap_apply, con_comm, h.kill l i hil.symm x.1 x.2, map_zero]
  rfl

/-- The contractions of `F i` of a given degree, seen by the block `i`. -/
noncomputable def blockImage (F : ι → Fun σ K) (X : ι → Submodule K (MvPolynomial σ K)) (m : ℕ)
    (i : ι) : Submodule K (X i → Fun σ K) :=
  (Pol σ K m).map (blockMap (X i) ∘ₗ con.flip (F i))

theorem finrank_blockImage [Finite σ] [Nonempty ι] (h : Blocks F C X (e + 1) k) {m j : ℕ}
    (hj : m + j = e) (i : ι) : finrank K (blockImage F X m i) = finrank K (Der j C) := by
  let f := (blockMap (X i) ∘ₗ con.flip (F i)).domRestrict (Pol σ K m)
  have h1 : finrank K (LinearMap.range f) + finrank K (LinearMap.ker f) =
    finrank K (Pol σ K m) := LinearMap.finrank_range_add_finrank_ker f
  have h2 : LinearMap.range f = blockImage F X m i := LinearMap.range_domRestrict _ _
  have h3 : (LinearMap.ker f).map (Pol σ K m).subtype =
      Pol σ K m ⊓ (ann C).restrictScalars K := by
    ext g
    have : blockMap (X i) (con g (F i)) = 0 ↔ g ∈ ann C := by
      rw [mem_ann, ← h.map_eq i]
      constructor
      · rintro hg _ ⟨x, hx, rfl⟩
        rw [LinearMap.flip_apply, con_comm]
        exact congrFun hg ⟨x, hx⟩
      · intro hg
        funext x
        rw [blockMap_apply, con_comm]
        exact hg _ ⟨x.1, x.2, rfl⟩
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right, Submodule.mem_inf, Submodule.restrictScalars_mem,
      ← this]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩
  have h4 := finrank_der_add_ann h.C_le ((add_comm j m).trans hj)
  rw [← h3, Submodule.finrank_map_subtype_eq] at h4
  rw [h2] at h1
  omega

/-- All block restrictions together. -/
noncomputable def allBlocks (X : ι → Submodule K (MvPolynomial σ K)) :
    Fun σ K →ₗ[K] (∀ i, X i → Fun σ K) := LinearMap.pi fun i => blockMap (X i)

theorem ker_allBlocks : LinearMap.ker (allBlocks X) = basePart X := by
  ext G
  rw [LinearMap.mem_ker, mem_basePart]
  constructor
  · exact fun hG i x hx => congrFun (congrFun hG i) ⟨x, hx⟩
  · exact fun hG => funext fun i => funext fun x => hG i x.1 x.2

theorem map_allBlocks [Fintype ι] (h : Blocks F C X e k) (m : ℕ) :
    (Der m (Submodule.span K (Set.range F))).map (allBlocks X) =
      Submodule.pi Set.univ (blockImage F X m) := by
  classical
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, der_le]
    intro g hg G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨i, rfl⟩ := hG
      intro l _
      by_cases hil : i = l
      · subst hil; exact ⟨g, hg, rfl⟩
      · change blockMap (X l) (con g (F i)) ∈ blockImage F X m l
        rw [h.blockMap_eq_zero g hil]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add G G' _ _ hG hG' => rw [map_add]; exact add_mem hG hG'
    | smul c G _ hG => rw [map_smul]; exact Submodule.smul_mem _ c hG
  · intro v hv
    choose g hg hgv using fun i => hv i trivial
    refine ⟨∑ i, con (g i) (F i), Submodule.sum_mem _ fun i _ =>
      con_mem_der (hg i) (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
    funext l
    change blockMap (X l) (∑ i, con (g i) (F i)) = v l
    rw [map_sum, Finset.sum_eq_single l (fun i _ hi => h.blockMap_eq_zero _ hi)
      (fun h => absurd (Finset.mem_univ l) h)]
    exact hgv l

theorem finrank_blocks [Finite σ] [Fintype ι] [Nonempty ι] (h : Blocks F C X (e + 1) k)
    {m j : ℕ} (hj : m + j = e) : finrank K (Submodule.pi Set.univ (blockImage F X m)) =
      Fintype.card ι * finrank K (Der j C) := by
  have : ∀ i, FiniteDimensional K (blockImage F X m i) := fun i => Module.Finite.map _ _
  rw [finrank_submodule_pi, Finset.sum_congr rfl fun i _ => h.finrank_blockImage hj i,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The dimension of the contractions of degree `j + 1`. -/
theorem finrank_der [Finite σ] [Fintype ι] [Nonempty ι] (h : Blocks F C X (e + 1) k) {m j : ℕ}
    (hj : m + j = e) :
    finrank K (Der m (Submodule.span K (Set.range F))) =
      Fintype.card ι * finrank K (Der j C) +
        finrank K ↥(Der m (Submodule.span K (Set.range F)) ⊓ basePart X) := by
  have hfin : FiniteDimensional K (Der m (Submodule.span K (Set.range F))) :=
    finite_of_le_form (der_le_form h.span_le (by omega : m + (j + 1) = e + 1))
  have h1 := finrank_map_add_ker (allBlocks X) (Der m (Submodule.span K (Set.range F)))
  rw [ker_allBlocks, h.map_allBlocks m] at h1
  rw [← h1, h.finrank_blocks hj]

end Blocks

end ZanelloLevelInterval
