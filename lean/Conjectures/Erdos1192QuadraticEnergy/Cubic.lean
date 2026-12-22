import Conjectures.Erdos1192QuadraticEnergy.Upper
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Section 3 of the proof, cubic count: `V₃ ≪ p^(rd)` when `d ≥ 2r - 4`

Pairs of `r`-tuples agreeing on all monomials of degree at most three are counted by the
frame argument of `PROOF.md`, Section 3.
-/

namespace Erdos1192QuadraticEnergy

open Finset MvPolynomial Module

section Words

variable {F : Type*} [Field F] {r d : ℕ}

lemma exists_word : ∀ k : ℕ, ∀ m : Fin d →₀ ℕ, m.degree = k →
    ∃ g : Fin k → Fin d, ∀ v : Fin d → F, eval v (monomial m (1 : F)) = ∏ t, v (g t) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    rw [Finsupp.degree_eq_zero_iff] at hm
    subst hm
    exact ⟨Fin.elim0, fun v => by simp⟩
  | succ k ih =>
    intro m hm
    have h0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    obtain ⟨a, m', rfl, hdeg⟩ := exists_split_of_ne_zero m h0
    obtain ⟨g', hg'⟩ := ih m' (by omega)
    refine ⟨Fin.snoc g' a, fun v => ?_⟩
    rw [eval_monomial_add_single, hg', Fin.prod_univ_castSucc]
    simp

/-- Agreement of all word moments of degree at most `s` gives agreement of the sums of every
polynomial of total degree at most `s`. -/
lemma sum_eval_eq_of_momentsAgree {s : ℕ} {x y : Fin r → Fin d → F} (h : MomentsAgree s x y)
    (P : MvPolynomial (Fin d) F) (hP : P.totalDegree ≤ s) :
    ∑ i, eval (x i) P = ∑ i, eval (y i) P := by
  have e : ∀ v, eval v P = ∑ m ∈ P.support, P.coeff m * eval v (monomial m 1) :=
    fun v => eval_eq_sum_monomial v P
  rw [Finset.sum_congr rfl fun i _ => e (x i), Finset.sum_congr rfl fun i _ => e (y i)]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have hdeg : m.degree ≤ s := by
    have := le_totalDegree hm
    have h2 : m.degree = m.sum fun _ e => e := rfl
    omega
  obtain ⟨g, hg⟩ := exists_word (F := F) m.degree m rfl
  simp only [hg]
  exact h _ hdeg g

end Words

section Columns

variable {F : Type*} [Field F] {r d : ℕ}

/-- The augmented column `(1, v)`. -/
def aug (v : Fin d → F) : Option (Fin d) → F := fun o => o.elim 1 v

/-- Signs: `+1` on the first tuple, `-1` on the second. -/
def sgn : Fin r ⊕ Fin r → F := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The `2r` augmented columns of a pair of tuples. -/
def cols (x y : Fin r → Fin d → F) : Fin r ⊕ Fin r → (Option (Fin d) → F) :=
  Sum.elim (fun i => aug (x i)) (fun i => aug (y i))

lemma cols_none (x y : Fin r → Fin d → F) (i : Fin r ⊕ Fin r) : cols x y i none = 1 := by
  rcases i with i | i <;> rfl

lemma sgn_ne_zero (i : Fin r ⊕ Fin r) : (sgn i : F) ≠ 0 := by
  rcases i with i | i <;> simp [sgn]

/-- A linear functional on augmented columns, as a polynomial of degree at most one. -/
noncomputable def linPoly (f : Dual F (Option (Fin d) → F)) : MvPolynomial (Fin d) F :=
  C (f fun j => if none = j then 1 else 0) +
    ∑ a, C (f fun j => if some a = j then 1 else 0) * X a

lemma eval_linPoly (f : Dual F (Option (Fin d) → F)) (v : Fin d → F) :
    eval v (linPoly f) = f (aug v) := by
  conv_rhs => rw [pi_eq_sum_univ (aug v), map_sum]
  simp only [map_smul, smul_eq_mul, Fintype.sum_option]
  simp [linPoly, aug, map_sum, mul_comm]

lemma totalDegree_linPoly (f : Dual F (Option (Fin d) → F)) : (linPoly f).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finsetSum_le fun a _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_X]

lemma sum_cols (x y : Fin r → Fin d → F) (φ : (Option (Fin d) → F) → F) :
    ∑ i, sgn i * φ (cols x y i) = ∑ i, φ (aug (x i)) - ∑ i, φ (aug (y i)) := by
  simp [Fintype.sum_sum_type, sgn, cols, sub_eq_add_neg]

lemma M2 {x y : Fin r → Fin d → F} (h : MomentsAgree 3 x y) (f g : Dual F (Option (Fin d) → F)) :
    ∑ i, sgn i * (f (cols x y i) * g (cols x y i)) = 0 := by
  rw [sum_cols x y fun u => f u * g u, sub_eq_zero]
  have := sum_eval_eq_of_momentsAgree h (linPoly f * linPoly g)
    ((totalDegree_mul _ _).trans (by
      have := totalDegree_linPoly f; have := totalDegree_linPoly g; omega))
  simpa [eval_linPoly] using this

lemma M3 {x y : Fin r → Fin d → F} (h : MomentsAgree 3 x y)
    (f g k : Dual F (Option (Fin d) → F)) :
    ∑ i, sgn i * (f (cols x y i) * g (cols x y i) * k (cols x y i)) = 0 := by
  rw [sum_cols x y fun u => f u * g u * k u, sub_eq_zero]
  have := sum_eval_eq_of_momentsAgree h (linPoly f * linPoly g * linPoly k)
    ((totalDegree_mul _ _).trans (by
      have := totalDegree_linPoly f; have := totalDegree_linPoly g
      have := totalDegree_linPoly k
      have := totalDegree_mul (linPoly f) (linPoly g); omega))
  simpa [eval_linPoly] using this

/-- Separating functional. -/
lemma exists_sep {V : Type*} [AddCommGroup V] [Module F V] {p : Submodule F V} {v : V}
    (hv : v ∉ p) : ∃ f : Dual F V, f v ≠ 0 ∧ ∀ w ∈ p, f w = 0 := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  refine ⟨f, hf, fun w hw => ?_⟩
  have : f w ∈ p.map f := Submodule.mem_map_of_mem hw
  rw [hmap, Submodule.mem_bot] at this
  exact this

/-- Vectors agreeing under all coordinate projections are equal. -/
lemma vec_eq_of_proj {u u' : Option (Fin d) → F}
    (h : ∀ o, (LinearMap.proj o : (Option (Fin d) → F) →ₗ[F] F) u =
      (LinearMap.proj o : (Option (Fin d) → F) →ₗ[F] F) u') : u = u' :=
  funext fun o => h o

end Columns

section Perm

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
lemma exists_coord {u : κ → V} (hu : LinearIndependent F u) (c : κ) :
    ∃ φ : Dual F V, ∀ k, φ (u k) = if k = c then 1 else 0 := by
  have hc : u c ∉ Submodule.span F (u '' {k | k ≠ c}) :=
    hu.notMem_span_image (s := {k | k ≠ c}) (x := c) (by simp)
  obtain ⟨f, hf, hf0⟩ := exists_sep hc
  refine ⟨(f (u c))⁻¹ • f, fun k => ?_⟩
  by_cases hk : k = c
  · subst hk; simp [hf]
  · have : f (u k) = 0 := hf0 _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    simp [this, hk]

lemma expand_of_coord {v : κ → V} {ψ : κ → Dual F V}
    (hψ : ∀ k l, ψ k (v l) = if l = k then 1 else 0) {w : V}
    (hw : w ∈ Submodule.span F (Set.range v)) : w = ∑ k, ψ k w • v k := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hw
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp [map_sum, hψ]

/-- **Frame rigidity.** Two linearly independent families with equal signed cubic moments,
spanning the same space and with all values of `e₀` equal to one, are rearrangements of each
other. -/
lemma perm_of_cubic (u v : κ → V) (s : κ → F) (hs : ∀ k, s k ≠ 0)
    (hu : LinearIndependent F u) (hv : LinearIndependent F v)
    (huv : ∀ c, u c ∈ Submodule.span F (Set.range v)) (e0 : Dual F V)
    (he0u : ∀ c, e0 (u c) = 1) (he0v : ∀ k, e0 (v k) = 1)
    (h3 : ∀ f g ℓ : Dual F V, ∑ k, s k * (f (u k) * g (u k) * ℓ (u k)) =
      ∑ k, s k * (f (v k) * g (v k) * ℓ (v k))) :
    ∃ τ : κ ≃ κ, ∀ c, u c = v (τ c) := by
  choose φ hφ using exists_coord hu
  choose ψ hψ using exists_coord hv
  have hψ' : ∀ k l, ψ k (v l) = if l = k then 1 else 0 := fun k l => hψ k l
  have hexp : ∀ c, u c = ∑ k, ψ k (u c) • v k := fun c => expand_of_coord hψ' (huv c)
  -- the key identity
  have key : ∀ c k l, k ≠ l → ψ k (u c) * ψ l (u c) = 0 := by
    intro c k l hkl
    have := h3 (ψ k) (ψ l) (φ c)
    simp only [hφ, hψ] at this
    rw [Finset.sum_eq_single c (fun m _ hm => by simp [hm]) (by simp)] at this
    rw [Finset.sum_eq_single k (fun m _ hm => by simp [hm]) (by simp)] at this
    simp only [hkl, ite_false, mul_zero, zero_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hs c)
    · simpa using h
  have hne : ∀ c, ∃ k, ψ k (u c) ≠ 0 := by
    intro c
    by_contra h
    push Not at h
    have h0 : u c = 0 := by rw [hexp c]; simp [h]
    have := he0u c
    rw [h0, map_zero] at this
    exact zero_ne_one this
  choose τ hτ using hne
  have hu' : ∀ c, u c = ψ (τ c) (u c) • v (τ c) := by
    intro c
    have e := hexp c
    rwa [Finset.sum_eq_single (τ c) (fun l _ hl => by
      have := key c (τ c) l (Ne.symm hl)
      rw [mul_eq_zero] at this
      rcases this with h | h
      · exact absurd h (hτ c)
      · rw [h, zero_smul]) (by simp)] at e
  have hcoef : ∀ c, ψ (τ c) (u c) = 1 := by
    intro c
    have := he0u c
    rw [hu' c, map_smul, he0v, smul_eq_mul, mul_one] at this
    exact this
  have hu'' : ∀ c, u c = v (τ c) := fun c => by
    have h := hu' c
    rw [hcoef c, one_smul] at h
    exact h
  have hinj : Function.Injective τ := by
    intro a b hab
    apply hu.injective
    rw [hu'' a, hu'' b, hab]
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), hu''⟩

end Perm

section Frames

variable {F : Type*} [Field F] {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first coordinate of an augmented column. -/
def e0 : Dual F (Option (Fin d) → F) := LinearMap.proj none

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma e0_aug (v : Fin d → F) : e0 (aug v) = 1 := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma aug_injective : Function.Injective (aug : (Fin d → F) → Option (Fin d) → F) :=
  fun _ _ h => funext fun a => congrFun h (some a)

/-- Signed cubic moments of the augmented columns vanish. -/
def Cub (sg : ι → F) (z : ι → Fin d → F) : Prop :=
  ∀ f g ℓ : Dual F (Option (Fin d) → F),
    ∑ i, sg i * (f (aug (z i)) * g (aug (z i)) * ℓ (aug (z i))) = 0

/-- Two frames: independent columns on `I` and on `J`, each spanning all columns. -/
def Frame (I J : Finset ι) (z : ι → Fin d → F) : Prop :=
  LinearIndepOn F (fun i => aug (z i)) (I : Set ι) ∧
  LinearIndepOn F (fun i => aug (z i)) (J : Set ι) ∧
  ∀ i, aug (z i) ∈ Submodule.span F ((fun i => aug (z i)) '' (I : Set ι)) ∧
    aug (z i) ∈ Submodule.span F ((fun i => aug (z i)) '' (J : Set ι))

omit [Fintype ι] in
lemma exists_max_indep {V : Type*} [AddCommGroup V] [Module F V] (col : ι → V) (K : Finset ι) :
    ∃ I ⊆ K, LinearIndepOn F col (I : Set ι) ∧
      ∀ i ∈ K, col i ∈ Submodule.span F (col '' (I : Set ι)) := by
  classical
  set 𝓘 := K.powerset.filter fun I : Finset ι => LinearIndepOn F col (I : Set ι)
  have h0 : ∅ ∈ 𝓘 := by simp [𝓘, linearIndepOn_empty]
  obtain ⟨I, hI, hmax⟩ := exists_max_image 𝓘 card ⟨∅, h0⟩
  simp only [𝓘, mem_filter, mem_powerset] at hI
  refine ⟨I, hI.1, hI.2, fun i hi => ?_⟩
  by_contra hni
  have hiI : i ∉ I := fun h => hni (Submodule.subset_span ⟨i, h, rfl⟩)
  have hins : insert i I ∈ 𝓘 := by
    simp only [𝓘, mem_filter, mem_powerset, coe_insert]
    refine ⟨insert_subset hi hI.1, ?_⟩
    rw [linearIndepOn_insert (by simpa using hiI)]
    exact ⟨hI.2, hni⟩
  have := hmax _ hins
  rw [card_insert_of_notMem hiI] at this
  omega

omit [Fintype ι] [DecidableEq ι] in
lemma finrank_span_indep {V : Type*} [AddCommGroup V] [Module F V] {col : ι → V} {I : Finset ι}
    (h : LinearIndepOn F col (I : Set ι)) :
    Module.finrank F (Submodule.span F (col '' (I : Set ι))) = #I := by
  rw [Set.image_eq_range, finrank_span_eq_card h]
  simp

/-- The columns outside an independent set span all columns. -/
lemma span_compl_of_cub {sg : ι → F} (hsg : ∀ i, sg i ≠ 0) {z : ι → Fin d → F} (hz : Cub sg z)
    {I : Finset ι} (hI : LinearIndepOn F (fun i => aug (z i)) (I : Set ι)) (i0 : ι) :
    aug (z i0) ∈ Submodule.span F ((fun i => aug (z i)) '' ((Iᶜ : Finset ι) : Set ι)) := by
  by_contra hni
  obtain ⟨f, hf, hf0⟩ := exists_sep hni
  have hi0 : i0 ∈ I := by
    by_contra h
    exact hni (Submodule.subset_span ⟨i0, by simpa using h, rfl⟩)
  obtain ⟨g, hg, hg0⟩ := exists_sep (hI.notMem_span (by simpa using hi0))
  have := hz f g e0
  rw [Finset.sum_eq_single i0] at this
  · simp only [e0_aug, mul_one] at this
    exact mul_ne_zero (hsg i0) (mul_ne_zero hf hg) this
  · intro b _ hb
    by_cases hbI : b ∈ I
    · rw [hg0 _ (Submodule.subset_span ⟨b, by simp [hbI, hb], rfl⟩)]
      simp
    · rw [hf0 _ (Submodule.subset_span ⟨b, by simpa using hbI, rfl⟩)]
      simp
  · simp

lemma exists_frame {sg : ι → F} (hsg : ∀ i, sg i ≠ 0) {z : ι → Fin d → F} (hz : Cub sg z) :
    ∃ I J : Finset ι, Disjoint I J ∧ #J = #I ∧ Frame I J z := by
  set col := fun i => aug (z i) with hcol
  obtain ⟨I, -, hI, hIspan⟩ := exists_max_indep (F := F) col univ
  obtain ⟨J, hJsub, hJ, hJspan⟩ := exists_max_indep (F := F) col Iᶜ
  have hJall : ∀ i, col i ∈ Submodule.span F (col '' (J : Set ι)) := by
    intro i
    refine Submodule.span_le.2 ?_ (span_compl_of_cub hsg hz hI i)
    rintro _ ⟨k, hk, rfl⟩
    exact hJspan k (by simpa using hk)
  have heq : Submodule.span F (col '' (I : Set ι)) = Submodule.span F (col '' (J : Set ι)) := by
    apply le_antisymm
    · exact Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact hJall k)
    · exact Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact hIspan k (mem_univ _))
  refine ⟨I, J, ?_, ?_, hI, hJ, fun i => ⟨hIspan i (mem_univ _), hJall i⟩⟩
  · rw [disjoint_comm]
    exact disjoint_of_subset_left hJsub disjoint_compl_left
  · rw [← finrank_span_indep hI, ← finrank_span_indep hJ, heq]

/-- Fibres of the masking map: two frame-configurations agreeing off `J` are rearrangements. -/
lemma fibre_perm {sg : ι → F} (hsg : ∀ i, sg i ≠ 0) {I J : Finset ι} (hIJ : Disjoint I J)
    {z z' : ι → Fin d → F} (hz : Cub sg z ∧ Frame I J z) (hz' : Cub sg z' ∧ Frame I J z')
    (hzz : ∀ i ∉ J, z i = z' i) : ∃ σ : Equiv.Perm ι, z' = z ∘ σ := by
  classical
  set col := fun i => aug (z i) with hcol
  set col' := fun i => aug (z' i) with hcol'
  have hIc : ∀ i ∈ I, z i = z' i := fun i hi => hzz i (disjoint_left.1 hIJ hi)
  have himI : col '' (I : Set ι) = col' '' (I : Set ι) :=
    Set.image_congr fun i hi => by simp [hcol, hcol', hIc i hi]
  let u : ↥(J : Set ι) → Option (Fin d) → F := fun k => col k
  let v : ↥(J : Set ι) → Option (Fin d) → F := fun k => col' k
  have huv : ∀ c, u c ∈ Submodule.span F (Set.range v) := by
    intro c
    have h1 := (hz.2.2.2 c).1
    rw [himI] at h1
    have hle : Submodule.span F (col' '' (I : Set ι)) ≤ Submodule.span F (Set.range v) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, -, rfl⟩
      have := (hz'.2.2.2 k).2
      rwa [Set.image_eq_range] at this
    exact hle h1
  have h3 : ∀ f g ℓ : Dual F (Option (Fin d) → F),
      ∑ k : ↥(J : Set ι), sg k * (f (u k) * g (u k) * ℓ (u k)) =
        ∑ k : ↥(J : Set ι), sg k * (f (v k) * g (v k) * ℓ (v k)) := by
    intro f g ℓ
    have e1 := hz.1 f g ℓ
    have e2 := hz'.1 f g ℓ
    rw [← Finset.sum_add_sum_compl J] at e1 e2
    have hc : ∑ i ∈ Jᶜ, sg i * (f (aug (z i)) * g (aug (z i)) * ℓ (aug (z i))) =
        ∑ i ∈ Jᶜ, sg i * (f (aug (z' i)) * g (aug (z' i)) * ℓ (aug (z' i))) :=
      Finset.sum_congr rfl fun i hi => by rw [hzz i (by simpa using hi)]
    have : ∑ i ∈ J, sg i * (f (aug (z i)) * g (aug (z i)) * ℓ (aug (z i))) =
        ∑ i ∈ J, sg i * (f (aug (z' i)) * g (aug (z' i)) * ℓ (aug (z' i))) := by
      rw [hc] at e1
      exact add_right_cancel (e1.trans e2.symm)
    rw [← Finset.sum_coe_sort J, ← Finset.sum_coe_sort J] at this
    exact this
  obtain ⟨τ, hτ⟩ := perm_of_cubic u v (fun k => sg k) (fun k => hsg k) hz.2.2.1 hz'.2.2.1
    huv e0 (fun c => e0_aug _) (fun c => e0_aug _) h3
  refine ⟨Equiv.Perm.ofSubtype τ.symm, funext fun k => ?_⟩
  by_cases hk : k ∈ (J : Set ι)
  · rw [Function.comp_apply, Equiv.Perm.ofSubtype_apply_of_mem _ hk]
    have := hτ (τ.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at this
    exact (aug_injective this).symm
  · rw [Function.comp_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ hk]
    exact (hzz k (by simpa using hk)).symm

end Frames

section Count

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
omit [DecidableEq F] in
lemma card_aug_mem_le (W : Submodule F (Option (Fin d) → F)) :
    #{v : Fin d → F | aug v ∈ W} ≤ Fintype.card F ^ (Module.finrank F W - 1) := by
  classical
  by_cases hne : ∃ v0 : Fin d → F, aug v0 ∈ W
  · obtain ⟨v0, hv0⟩ := hne
    set W' := W ⊓ LinearMap.ker (e0 : Dual F (Option (Fin d) → F)) with hW'
    have hlt : W' < W := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have : aug v0 ∈ W' := h ▸ hv0
      simp [hW', LinearMap.mem_ker] at this
    have hfr := Submodule.finrank_lt_finrank_of_lt hlt
    have h1 : #{v : Fin d → F | aug v ∈ W} ≤ #{w : Option (Fin d) → F | w ∈ W'} := by
      refine card_le_card_of_injOn (fun v => aug v - aug v0) (fun v hv => ?_) ?_
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
        refine ⟨W.sub_mem hv hv0, ?_⟩
        simp [LinearMap.mem_ker]
      · intro a _ b _ hab
        exact aug_injective (sub_left_injective hab)
    have h2 : #{w : Option (Fin d) → F | w ∈ W'} = Fintype.card F ^ Module.finrank F W' := by
      rw [← Module.card_eq_pow_finrank (K := F) (V := W'), Fintype.card_subtype]
    rw [h2] at h1
    refine h1.trans (Nat.pow_le_pow_right Fintype.card_pos ?_)
    omega
  · push Not at hne
    rw [filter_false_of_mem (fun v _ => hne v)]
    simp

lemma prod_ite_one (K : Finset ι) (Q : ℕ) :
    ∏ i, (if i ∈ K then 1 else Q) = Q ^ #Kᶜ := by
  rw [← Finset.prod_mul_prod_compl K]
  rw [Finset.prod_congr rfl (g := fun _ => 1) (fun i hi => by simp [hi]), Finset.prod_const_one,
    one_mul]
  rw [Finset.prod_congr rfl (g := fun _ => Q) (fun i hi => by simp [show i ∉ K by simpa using hi]),
    Finset.prod_const]

open scoped Classical in
/-- The count for a fixed pair of frame index sets. -/
theorem card_frame_le {sg : ι → F} (hsg : ∀ i, sg i ≠ 0) (I J : Finset ι) (hIJ : Disjoint I J)
    (hcard : #J = #I) :
    #{z : ι → Fin d → F | Cub sg z ∧ Frame I J z} ≤
      (Fintype.card ι).factorial * ((Fintype.card F ^ (#I - 1)) ^ (Fintype.card ι - 2 * #I) *
        (Fintype.card F ^ d) ^ #I) := by
  set S := univ.filter fun z : ι → Fin d → F => Cub sg z ∧ Frame I J z with hS
  set ρ : (ι → Fin d → F) → (ι → Fin d → F) := fun z i => if i ∈ J then 0 else z i with hρ
  set ρI : (ι → Fin d → F) → (ι → Fin d → F) := fun z i => if i ∈ I then z i else 0 with hρI
  have hIJ' : ∀ i ∈ I, i ∉ J := fun i hi => disjoint_left.1 hIJ hi
  -- step 1: fibres of `ρ`
  have h1 : #S ≤ (Fintype.card ι).factorial * #(S.image ρ) := by
    refine card_le_mul_card_image S _ fun w hw => ?_
    obtain ⟨z0, hz0, rfl⟩ := mem_image.1 hw
    have hsub : S.filter (fun z => ρ z = ρ z0) ⊆
        (univ : Finset (Equiv.Perm ι)).image fun σ : Equiv.Perm ι => z0 ∘ ⇑σ := by
      intro z hz
      simp only [mem_filter, hS, mem_univ, true_and] at hz hz0
      obtain ⟨σ, hσ⟩ := fibre_perm hsg hIJ hz0 hz.1 fun i hi => by
        have := congrFun hz.2 i
        simp only [hρ, hi, ite_false] at this
        exact this.symm
      exact mem_image.2 ⟨σ, mem_univ _, hσ.symm⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_univ, Fintype.card_perm]
  -- step 2: fibres of `ρI`
  have h2 : #(S.image ρ) ≤ (Fintype.card F ^ (#I - 1)) ^ (Fintype.card ι - 2 * #I) *
      #((S.image ρ).image ρI) := by
    refine card_le_mul_card_image _ _ fun w hw => ?_
    obtain ⟨w0, hw0, rfl⟩ := mem_image.1 hw
    obtain ⟨z0, hz0, rfl⟩ := mem_image.1 hw0
    simp only [mem_filter, hS, mem_univ, true_and] at hz0
    set W0 := Submodule.span F ((fun i => aug (z0 i)) '' (I : Set ι))
    have hsub : (S.image ρ).filter (fun w => ρI w = ρI (ρ z0)) ⊆ Fintype.piFinset fun i =>
        if i ∈ I then {z0 i} else if i ∈ J then {0} else
          univ.filter fun v : Fin d → F => aug v ∈ W0 := by
      intro w hw
      simp only [mem_filter, mem_image] at hw
      obtain ⟨⟨z, hz, rfl⟩, hzz⟩ := hw
      simp only [hS, mem_filter, mem_univ, true_and] at hz
      have hzI : ∀ i ∈ I, z i = z0 i := by
        intro i hi
        have := congrFun hzz i
        simpa [hρI, hρ, hi, hIJ' i hi] using this
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ I
      · simp [hi, hρ, hIJ' i hi, hzI i hi]
      · by_cases hj : i ∈ J
        · simp [hi, hj, hρ]
        · simp only [hi, hj, ite_false, hρ, mem_filter, mem_univ, true_and]
          have := (hz.2.2.2 i).1
          rwa [show (fun i => aug (z i)) '' (I : Set ι) = (fun i => aug (z0 i)) '' (I : Set ι) from
            Set.image_congr fun k hk => by simp [hzI k (by simpa using hk)]] at this
    refine (card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset]
    have hW0 : Module.finrank F W0 = #I := finrank_span_indep hz0.2.1
    have hW := card_aug_mem_le (d := d) W0
    rw [hW0] at hW
    calc ∏ i, #(if i ∈ I then ({z0 i} : Finset (Fin d → F)) else if i ∈ J then {0} else
          univ.filter fun v : Fin d → F => aug v ∈ W0)
        ≤ ∏ i, (if i ∈ I ∪ J then 1 else Fintype.card F ^ (#I - 1)) := by
          refine Finset.prod_le_prod fun i _ => ?_
          by_cases hi : i ∈ I
          · simp [hi]
          · by_cases hj : i ∈ J
            · simp [hi, hj]
            · simp only [hi, hj, ite_false, mem_union, or_self]
              convert hW
      _ = _ := by
          rw [prod_ite_one, card_compl, card_union_of_disjoint hIJ, hcard]
          congr 1
          omega
  -- step 3: count of the masked images
  have h3 : #((S.image ρ).image ρI) ≤ (Fintype.card F ^ d) ^ #I := by
    have hsub : (S.image ρ).image ρI ⊆ Fintype.piFinset fun i =>
        if i ∈ I then (univ : Finset (Fin d → F)) else {0} := by
      intro w hw
      obtain ⟨w', -, rfl⟩ := mem_image.1 hw
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ I <;> simp [hi, hρI]
    refine (card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset]
    have : ∏ i, #(if i ∈ I then (univ : Finset (Fin d → F)) else {0}) =
        ∏ i, (if i ∈ I then Fintype.card F ^ d else 1) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I <;> simp [hi]
    rw [this, ← Finset.prod_mul_prod_compl I]
    rw [Finset.prod_congr rfl (g := fun _ => Fintype.card F ^ d) (fun i hi => by simp [hi]),
      Finset.prod_const,
      Finset.prod_congr rfl (g := fun _ => 1) (fun i hi => by simp [show i ∉ I by simpa using hi]),
      Finset.prod_const_one, mul_one]
  calc #S ≤ (Fintype.card ι).factorial * #(S.image ρ) := h1
    _ ≤ _ := Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3))

open scoped Classical in
/-- Union over all frame index sets. -/
theorem card_cub_le {sg : ι → F} (hsg : ∀ i, sg i ≠ 0) (N : ℕ)
    (hexp : ∀ j, 2 * j ≤ Fintype.card ι → (j - 1) * (Fintype.card ι - 2 * j) + d * j ≤ N) :
    #{z : ι → Fin d → F | Cub sg z} ≤
      (2 ^ Fintype.card ι) ^ 2 * ((Fintype.card ι).factorial * Fintype.card F ^ N) := by
  set P := ((univ : Finset (Finset ι)) ×ˢ (univ : Finset (Finset ι))).filter
    fun IJ => Disjoint IJ.1 IJ.2 ∧ #IJ.2 = #IJ.1
  have hsub : (univ.filter fun z : ι → Fin d → F => Cub sg z) ⊆
      P.biUnion fun IJ => univ.filter fun z => Cub sg z ∧ Frame IJ.1 IJ.2 z := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨I, J, hd, hc, hf⟩ := exists_frame hsg hz
    simp only [mem_biUnion, P, mem_filter, mem_product, mem_univ, true_and]
    exact ⟨(I, J), ⟨hd, hc⟩, hz, hf⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hbound : ∀ IJ ∈ P, #(univ.filter fun z : ι → Fin d → F => Cub sg z ∧ Frame IJ.1 IJ.2 z) ≤
      (Fintype.card ι).factorial * Fintype.card F ^ N := by
    intro IJ hIJ
    simp only [P, mem_filter, mem_product, mem_univ, true_and] at hIJ
    refine (card_frame_le hsg IJ.1 IJ.2 hIJ.1 hIJ.2).trans (Nat.mul_le_mul_left _ ?_)
    rw [← pow_mul, ← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right hq (hexp _ ?_)
    have := card_union_of_disjoint hIJ.1
    have h2 := card_le_univ (IJ.1 ∪ IJ.2)
    omega
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_univ, Fintype.card_finset, sq]

end Count

section V3

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r d : ℕ}

omit [Fintype F] [DecidableEq F] in
lemma cub_of_momentsAgree {x y : Fin r → Fin d → F} (h : MomentsAgree 3 x y) :
    Cub (sgn : Fin r ⊕ Fin r → F) (Sum.elim x y) := by
  intro f g ℓ
  have := M3 h f g ℓ
  have hc : cols x y = fun i => aug (Sum.elim x y i) := by
    funext i
    rcases i with i | i <;> rfl
  rw [hc] at this
  exact this

open scoped Classical in
/-- **The cubic count (2) of `PROOF.md`.** If `d ≥ 2r - 4`, the number of pairs of `r`-tuples
in `F^d` agreeing on every monomial of degree at most three is at most
`16^r (2r)! |F|^(rd)`. -/
theorem card_momentsAgree_three_le (hd : 2 * r ≤ d + 4) :
    #{xy : (Fin r → Fin d → F) × (Fin r → Fin d → F) | MomentsAgree 3 xy.1 xy.2} ≤
      16 ^ r * ((2 * r).factorial * Fintype.card F ^ (r * d)) := by
  classical
  have hcard : Fintype.card (Fin r ⊕ Fin r) = 2 * r := by simp; ring
  have h1 : #{xy : (Fin r → Fin d → F) × (Fin r → Fin d → F) | MomentsAgree 3 xy.1 xy.2} ≤
      #{z : Fin r ⊕ Fin r → Fin d → F | Cub (sgn : Fin r ⊕ Fin r → F) z} := by
    refine card_le_card_of_injOn (fun xy => Sum.elim xy.1 xy.2) (fun xy hxy => ?_) ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hxy ⊢
      exact cub_of_momentsAgree hxy
    · intro a _ b _ hab
      have h1 := congrArg (fun z => z ∘ Sum.inl) hab
      have h2 := congrArg (fun z => z ∘ Sum.inr) hab
      exact Prod.ext h1 h2
  have h2 := card_cub_le (F := F) (d := d) (sg := (sgn : Fin r ⊕ Fin r → F)) sgn_ne_zero (r * d)
    (by
      intro j hj
      rw [hcard] at hj ⊢
      obtain ⟨t, rfl⟩ : ∃ t, r = j + t := ⟨r - j, by omega⟩
      have e : 2 * (j + t) - 2 * j = 2 * t := by omega
      rw [e]
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht; simp [mul_comm]
      · have : 2 * (j - 1) ≤ d := by omega
        calc (j - 1) * (2 * t) + d * j = t * (2 * (j - 1)) + d * j := by ring
          _ ≤ t * d + d * j := Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _
          _ = (j + t) * d := by ring)
  rw [hcard] at h2
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [← pow_mul, show 2 * r * 2 = 4 * r by ring, pow_mul]
  norm_num

end V3

section CubicGraph

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- Matching graphs with cubic nonquadratic coordinates (natural-number form). -/
theorem exists_graph_cubic_nat {n : ℕ} (hk : ((n + 1 : ℕ) : F) ≠ 0)
    (h2 : (2 : F) ≠ 0) (hd : 2 * (n + 1) ≤ d + 4) (b h : ℕ) :
    ∃ (A : Fin b → Fin d × Fin d → F) (c : Fin h → Mon 3 d → F),
      energy (n + 1) (univ.image (graphMap A c)) * Fintype.card F ^ (b + h) ≤
        Fintype.card F ^ ((n + 1) * d) * Fintype.card F ^ (n * d) +
        Fintype.card F ^ b * ((d + 1) * 4 ^ d *
          Fintype.card F ^ ((n + 1) * d + delta (n + 1) d)) +
        Fintype.card F ^ (b + h) * (16 ^ (n + 1) * ((2 * (n + 1)).factorial *
          Fintype.card F ^ ((n + 1) * d))) := by
  obtain ⟨A, c, hAc⟩ := exists_good_graph (F := F) (r := n + 1) (d := d) (b := b) (h := h) 3
  refine ⟨A, c, hAc.trans ?_⟩
  have e1 := card_P1_le (F := F) (d := d) n
  have e2 := card_V2_le (F := F) (d := d) hk h2
  have e3 := card_momentsAgree_three_le (F := F) (r := n + 1) (d := d) hd
  refine Nat.add_le_add (Nat.add_le_add e1 (Nat.mul_le_mul_left _ ?_))
    (Nat.mul_le_mul_left _ ?_)
  · convert e2
  · convert e3

end CubicGraph

end Erdos1192QuadraticEnergy
