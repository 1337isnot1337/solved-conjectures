import Conjectures.GorensteinHilbertMinima.NcRank
import Conjectures.GorensteinHilbertMinima.MacaulayBound
import Mathlib.Algebra.Order.Group.PiLex

/-!
# Order ideals of standard monomials

A graded module over a polynomial ring in `r` variables with one generator is given by the
dimensions `d l` of its components and by the matrices `T l a` of the multiplication by the
variables. If multiplication by the span of the variables does not lower the dimension of any
subspace of the components of degree at most `L`, then there is an order ideal of monomials with
`d l - d (l - 1)` elements in each degree `l ≤ L + 1`. It consists of the monomials that are
standard for the quotient by a general linear form over a division ring.
-/

namespace GorensteinHilbertMinima

open Module Submodule

universe u

section Count

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [LinearOrder ι]

open Classical in
/-- The members of a family that are not in the span of `X` and the earlier members
count the dimension of the span of the family modulo `X`. -/
lemma card_standard (X : Submodule K V) (f : ι → V) (S : Finset ι) :
    (S.filter fun i ↦ f i ∉ X ⊔ span K (f '' {j | j ∈ S ∧ j < i})).card + finrank K X
      = finrank K (X ⊔ span K (f '' S) : Submodule K V) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h : X ⊔ span K (f '' (∅ : Finset ι)) = X := by simp
    rw [h, Finset.filter_empty, Finset.card_empty, zero_add]
  | insert a S hlt ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl _ (hlt a h)
    have h1 : ∀ i ∈ S, {j | j ∈ insert a S ∧ j < i} = {j | j ∈ S ∧ j < i} := by
      intro i hi
      ext j
      simp only [Set.mem_ofPred_eq, Finset.mem_insert]
      refine ⟨fun h ↦ ⟨h.1.resolve_left ?_, h.2⟩, fun h ↦ ⟨Or.inr h.1, h.2⟩⟩
      rintro rfl
      exact lt_asymm h.2 (hlt i hi)
    have h2 : {j | j ∈ insert a S ∧ j < a} = (S : Set ι) := by
      ext j
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_coe]
      refine ⟨fun h ↦ h.1.resolve_left h.2.ne, fun h ↦ ⟨Or.inr h, hlt j h⟩⟩
    have h3 : X ⊔ span K (f '' (insert a S : Finset ι))
        = (X ⊔ span K (f '' S)) ⊔ K ∙ f a := by
      rw [Finset.coe_insert, Set.image_insert_eq, span_insert, sup_comm (K ∙ f a), sup_assoc]
    have h4 : S.filter (fun i ↦ f i ∉ X ⊔ span K (f '' {j | j ∈ insert a S ∧ j < i}))
        = S.filter fun i ↦ f i ∉ X ⊔ span K (f '' {j | j ∈ S ∧ j < i}) :=
      Finset.filter_congr fun i hi ↦ by rw [h1 i hi]
    rw [Finset.filter_insert, h2, h4, h3]
    split_ifs with h
    · rw [ih, sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 h)]
    · rw [Finset.card_insert_of_notMem fun h' ↦ haS (Finset.mem_filter.1 h').1,
        finrank_sup_span_singleton h, ← ih]
      ring

end Count

variable {k : Type u} [Field k] {r : ℕ} {d : ℕ → ℕ}
  (T : ∀ l, ℕ → Fin (d l) → Fin (d (l + 1)) → k) (g : Fin (d 0) → k)

/-- Multiplication of a row vector by a matrix over `k`. -/
def stepMap {P Q : Type} [Fintype P] (N : P → Q → k) : (P → k) →ₗ[k] (Q → k) where
  toFun u j := ∑ i, u i * N i j
  map_add' u v := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' e u := by funext j; simp [mul_assoc, Finset.mul_sum]

open Classical in
/-- The image of a monomial of degree `l` in the component of degree `l`. -/
noncomputable def monVec : (l : ℕ) → (Fin r → ℕ) → Fin (d l) → k
  | 0, _ => g
  | l + 1, m => if h : ∃ a, 1 ≤ m a then
      stepMap (T l h.choose) (monVec l (dec m h.choose)) else 0

lemma monVec_succ {l : ℕ} {m : Fin r → ℕ} (h : ∃ a, 1 ≤ m a) : monVec T g (l + 1) m =
    stepMap (T l h.choose) (monVec T g l (dec m h.choose)) := by
  rw [monVec, dite_eq_left h]

/-- The multiplications by the variables commute. -/
def Commuting : Prop :=
  ∀ l a a' u, stepMap (T (l + 1) a') (stepMap (T l a) u) = stepMap (T (l + 1) a) (stepMap (T l a') u)

lemma dec_apply_of_ne (m : Fin r → ℕ) {a a' : Fin r} (h : a' ≠ a) : dec m a a' = m a' := by
  simp [dec, h]

variable {T}

lemma monVec_step (hT : Commuting T) (l : ℕ) (m : Fin r → ℕ) (hm : deg m = l + 1) (a : Fin r)
    (ha : 1 ≤ m a) : monVec T g (l + 1) m = stepMap (T l a) (monVec T g l (dec m a)) := by
  induction l generalizing m a with
  | zero =>
    have h : ∃ a, 1 ≤ m a := ⟨a, ha⟩
    have h1 : h.choose = a := by
      by_contra hne
      have h2 := deg_dec h.choose_spec
      have h3 := deg_dec (m := dec m h.choose) (j := a)
        (by rwa [dec_apply_of_ne m (Ne.symm hne)])
      omega
    rw [monVec_succ T g h, h1]
  | succ l ih =>
    have h : ∃ a, 1 ≤ m a := ⟨a, ha⟩
    rw [monVec_succ T g h]
    by_cases hne : h.choose = a
    · rw [hne]
    · have h1 := deg_dec h.choose_spec
      have h2 := deg_dec ha
      have h3 : 1 ≤ dec m h.choose a := by rwa [dec_apply_of_ne m (Ne.symm hne)]
      have h4 : 1 ≤ dec m a h.choose := by rw [dec_apply_of_ne m hne]; exact h.choose_spec
      rw [ih _ (by omega) a h3, ih _ (by omega) h.choose h4, hT, dec_comm]

/-- The components are spanned by the products of the generator with the variables. -/
def Generated (T : ∀ l, ℕ → Fin (d l) → Fin (d (l + 1)) → k) (g : Fin (d 0) → k) (r : ℕ) : Prop :=
  span k {g} = ⊤ ∧ ∀ l, ⨆ a : Fin r, LinearMap.range (stepMap (T l a)) = ⊤

lemma span_monVec (hT : Commuting T) (hg : Generated T g r) (l : ℕ) :
    span k ((monVec T g l) '' {m : Fin r → ℕ | deg m = l}) = ⊤ := by
  induction l with
  | zero =>
    rw [← hg.1]
    congr 1
    ext x
    constructor
    · rintro ⟨m, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨0, by simp [deg], rfl⟩
  | succ l ih =>
    rw [eq_top_iff, ← hg.2 l, iSup_le_iff]
    intro a
    rw [LinearMap.range_eq_map, ← ih, map_span, span_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    have h1 : dec (Function.update m a (m a + 1)) a = m := by simp [dec]
    have h2 := deg_update m a (m a + 1)
    have hm' : deg m = l := hm
    have h3 := monVec_step g hT l (Function.update m a (m a + 1)) (by omega) a (by simp)
    rw [h1] at h3
    rw [← h3]
    exact subset_span ⟨_, by rw [Set.mem_ofPred_eq]; omega, rfl⟩

section Scalars

variable {P Q : Type} [Fintype P]

/-- A vector over `k` as a vector over `E k`. -/
noncomputable def ext (u : P → k) : P → E k := fun i ↦ algebraMap k (E k) (u i)

/-- Multiplication of a row vector over `E k` by a matrix over `k`. -/
noncomputable def stepMapE (N : P → Q → k) : (P → E k) →ₗ[E k] (Q → E k) where
  toFun u j := ∑ i, u i * algebraMap k (E k) (N i j)
  map_add' u v := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' e u := by funext j; simp [mul_assoc, Finset.mul_sum]

lemma stepMapE_ext (N : P → Q → k) (u : P → k) : stepMapE N (ext u) = ext (stepMap N u) := by
  funext j
  simp [stepMapE, stepMap, ext]

lemma span_ext {S : Set (P → k)} (hS : span k S = ⊤) : span (E k) (ext '' S) = ⊤ := by
  classical
  rw [eq_top_iff]
  have h1 : ∀ u : P → k, ext u ∈ span (E k) (ext '' S) := by
    intro u
    have hu : u ∈ span k S := by rw [hS]; exact mem_top
    induction hu using span_induction with
    | mem x h => exact subset_span ⟨x, h, rfl⟩
    | zero =>
      have : ext (0 : P → k) = (0 : P → E k) := by funext i; simp [ext]
      rw [this]; exact zero_mem _
    | add x y _ _ hx hy =>
      have : ext (x + y) = ext x + ext y := by funext i; simp [ext]
      rw [this]; exact add_mem hx hy
    | smul c x _ hx =>
      have : ext (c • x) = algebraMap k (E k) c • ext x := by funext i; simp [ext]
      rw [this]; exact smul_mem _ _ hx
  intro w _
  have h2 : w = ∑ i, w i • ext (Pi.single i 1) := by
    funext j
    simp [ext, Finset.sum_apply, Pi.single_apply, apply_ite]
  rw [h2]
  exact sum_mem fun i _ ↦ smul_mem _ _ (h1 _)

end Scalars

lemma sum_rotate {α β γ V : Type*} [AddCommMonoid V] (A : Finset α) (B : Finset β) (C : Finset γ)
    (f : α → β → γ → V) :
    ∑ i ∈ A, ∑ a ∈ B, ∑ x ∈ C, f i a x = ∑ x ∈ C, ∑ a ∈ B, ∑ i ∈ A, f i a x := by
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm

lemma act_comm (hT : Commuting T) (l : ℕ) (a : ℕ) (z : ℕ → E k) (u : Fin (d l) → E k) :
    stepMapE (T (l + 1) a) (act r (T l) z u) = act r (T (l + 1)) z (stepMapE (T l a) u) := by
  have h : ∀ i a' j, ∑ x, T l a' i x * T (l + 1) a x j = ∑ x, T l a i x * T (l + 1) a' x j := by
    classical
    intro i a' j
    have := congrFun (hT l a' a (Pi.single i 1)) j
    simpa [stepMap, Pi.single_apply] using this
  funext j
  simp only [stepMapE, act_apply, LinearMap.coe_mk, AddHom.coe_mk]
  calc _ = ∑ i, ∑ a' ∈ Finset.range r, u i * (z a' *
        algebraMap k (E k) (∑ x, T l a' i x * T (l + 1) a x j)) := by
        simp only [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = _ := by
        simp only [h, Finset.sum_mul, map_sum, map_mul, Finset.mul_sum, mul_assoc]
        rw [sum_rotate]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a' _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc (z a'), ← mul_assoc _ (z a'), Algebra.commutes (T l a i x) (z a')]

/-- The multiples of the linear form with coefficients `z` in degree `l`. -/
noncomputable def linRange (T : ∀ l, ℕ → Fin (d l) → Fin (d (l + 1)) → k) (r : ℕ) (z : ℕ → E k) :
    (l : ℕ) → Submodule (E k) (Fin (d l) → E k)
  | 0 => ⊥
  | l + 1 => LinearMap.range (act r (T l) z)

lemma linRange_succ (z : ℕ → E k) (l : ℕ) :
    linRange T r z (l + 1) = LinearMap.range (act r (T l) z) := by rw [linRange]

lemma finrank_linRange_zero (z : ℕ → E k) : finrank (E k) (linRange T r z 0) = 0 := by
  rw [linRange]
  exact finrank_bot _ _

lemma linRange_step (hT : Commuting T) (z : ℕ → E k) (l a : ℕ) :
    (linRange T r z l).map (stepMapE (T l a)) ≤ linRange T r z (l + 1) := by
  cases l with
  | zero => simp only [linRange, Submodule.map_bot, bot_le]
  | succ l =>
    rw [linRange_succ, linRange_succ]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [act_comm hT l a z u]
    exact LinearMap.mem_range_self _ _

variable (T)

/-- The monomials that are not congruent to combinations of smaller monomials. -/
def Standard (z : ℕ → E k) (m : Fin r → ℕ) : Prop :=
  ext (monVec T g (deg m) m) ∉ linRange T r z (deg m) ⊔
    span (E k) ((fun m' ↦ ext (monVec T g (deg m) m')) '' {m' | deg m' = deg m ∧ toLex m' < toLex m})

variable {T}

lemma standard_dec (hT : Commuting T) (z : ℕ → E k) {m : Fin r → ℕ} (hm : Standard T g z m)
    {a : Fin r} (ha : 1 ≤ m a) : Standard T g z (dec m a) := by
  intro h
  have hd := deg_dec ha
  obtain ⟨l, hl⟩ : ∃ l, deg m = l + 1 := ⟨deg (dec m a), hd.symm⟩
  have hl' : deg (dec m a) = l := by omega
  rw [hl'] at h
  apply hm
  rw [hl, monVec_step g hT l m hl a ha, ← stepMapE_ext]
  have h1 := mem_map_of_mem (f := stepMapE (T l a)) h
  rw [Submodule.map_sup, map_span, ← Set.image_comp] at h1
  refine (sup_le_sup (linRange_step hT z l a) (span_le.2 ?_)) h1
  rintro _ ⟨m', ⟨h2, h3⟩, rfl⟩
  have h4 : dec (Function.update m' a (m' a + 1)) a = m' := by simp [dec]
  have h5 := deg_update m' a (m' a + 1)
  have h6 := monVec_step g hT l (Function.update m' a (m' a + 1)) (by omega) a (by simp)
  rw [h4] at h6
  refine subset_span ⟨Function.update m' a (m' a + 1), ⟨by omega, ?_⟩, ?_⟩
  · obtain ⟨i, h7, h8⟩ := h3
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · have := h7 j hj
      simp only [Pi.toLex_apply] at this ⊢
      by_cases hja : j = a
      · subst hja
        simp only [dec, Function.update_self] at this ⊢
        omega
      · simpa [dec, hja] using this
    · simp only [Pi.toLex_apply] at h8 ⊢
      by_cases hia : i = a
      · subst hia
        simp only [dec, Function.update_self] at h8 ⊢
        omega
      · simpa [dec, hia] using h8
  · simp only [Function.comp_apply]
    rw [h6, stepMapE_ext]

open Classical in
/-- The standard monomials of degree at most `D`. -/
noncomputable def stdSet (T : ∀ l, ℕ → Fin (d l) → Fin (d (l + 1)) → k) (g : Fin (d 0) → k)
    (z : ℕ → E k) (D : ℕ) : Finset (Fin r → ℕ) :=
  {m ∈ Fintype.piFinset fun _ ↦ Finset.range (D + 1) | deg m ≤ D ∧ Standard T g z m}

lemma mem_stdSet {z : ℕ → E k} {D : ℕ} {m : Fin r → ℕ} :
    m ∈ stdSet T g z D ↔ deg m ≤ D ∧ Standard T g z m := by
  classical
  simp only [stdSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h i ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_lt (Nat.lt_succ_of_le h.1)

lemma stdSet_isLowerSet (hT : Commuting T) (z : ℕ → E k) (D : ℕ) :
    IsLowerSet (stdSet (r := r) T g z D : Set (Fin r → ℕ)) := by
  refine isLowerSet_of_dec fun m hm a ha ↦ ?_
  rw [mem_stdSet] at hm ⊢
  have := deg_dec ha
  exact ⟨by omega, standard_dec g hT z hm.2 ha⟩

lemma cnt_stdSet (hT : Commuting T) (hg : Generated T g r) (z : ℕ → E k) {D l : ℕ} (hl : l ≤ D) :
    cnt (stdSet (r := r) T g z D) l + finrank (E k) (linRange T r z l) = d l := by
  classical
  let S : Finset (Lex (Fin r → ℕ)) :=
    ((Fintype.piFinset fun _ : Fin r ↦ Finset.range (l + 1)).filter fun m ↦ deg m = l).map toLex.toEmbedding
  have hS : ∀ m, m ∈ S ↔ deg (ofLex m) = l := by
    intro m
    simp only [S, Finset.mem_map_equiv, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine and_iff_right_iff_imp.2 fun h i ↦ ?_
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_lt (Nat.lt_succ_of_le h.le)
  have h1 := card_standard (linRange T r z l)
    (fun m : Lex (Fin r → ℕ) ↦ ext (monVec T g l (ofLex m))) S
  have h2 : (fun m : Lex (Fin r → ℕ) ↦ ext (monVec T g l (ofLex m))) '' S
      = ext '' ((monVec T g l) '' {m : Fin r → ℕ | deg m = l}) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, hS]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨_, ⟨_, hm, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨toLex m, hm, rfl⟩
  rw [h2, span_ext (span_monVec g hT hg l), sup_top_eq, finrank_top, finrank_fin_fun] at h1
  refine Eq.trans ?_ h1
  congr 1
  refine Finset.card_equiv toLex fun m ↦ ?_
  simp only [Finset.mem_filter, mem_stdSet, hS, ofLex_toLex]
  constructor
  · rintro ⟨⟨-, h3⟩, rfl⟩
    refine ⟨rfl, fun h4 ↦ h3 ?_⟩
    refine IsConcreteLE.le_iff.1 (sup_le_sup_left (span_mono ?_) _) h4
    rintro _ ⟨m', ⟨h5, h6⟩, rfl⟩
    exact ⟨ofLex m', ⟨h5, h6⟩, rfl⟩
  · rintro ⟨rfl, h3⟩
    refine ⟨⟨hl, fun h4 ↦ h3 ?_⟩, rfl⟩
    refine IsConcreteLE.le_iff.1 (sup_le_sup_left (span_mono ?_) _) h4
    rintro _ ⟨m', ⟨h5, h6⟩, rfl⟩
    exact ⟨toLex m', ⟨h5, h6⟩, rfl⟩

section Blocks

lemma finrank_map_add_inf {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] [Module.Finite k V] (U : Submodule k V) (f : V →ₗ[k] V') :
    finrank k (U.map f) + finrank k (U ⊓ LinearMap.ker f : Submodule k V) = finrank k U := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← finrank_map_subtype_eq U, map_comap_subtype]

variable (T) in
/-- The block matrix with blocks `T l a` for `l ≤ L`. -/
def blockT (L a : ℕ) (p : Σ l : Fin (L + 1), Fin (d l)) (q : Σ l : Fin (L + 1), Fin (d (l + 1))) :
    k := if h : q.1 = p.1 then T p.1 a p.2 (h ▸ q.2) else 0

/-- The component in the block `l`. -/
def blk {n : ℕ} (e : Fin n → ℕ) (l : Fin n) : ((Σ l : Fin n, Fin (e l)) → k) →ₗ[k] Fin (e l) → k :=
  LinearMap.funLeft k k fun i ↦ ⟨l, i⟩

lemma blk_step (L a : ℕ) (l : Fin (L + 1)) (u : (Σ l : Fin (L + 1), Fin (d l)) → k) :
    blk (fun l ↦ d (l + 1)) l (stepMap (blockT T L a) u) = stepMap (T l a) (blk (fun l ↦ d l) l u) := by
  funext j
  change ∑ p, u p * blockT T L a p ⟨l, j⟩ = ∑ i, u ⟨l, i⟩ * T l a i j
  rw [Fintype.sum_sigma, Finset.sum_eq_single l]
  · simp [blockT]
  · intro l' _ hl
    simp [blockT, hl.symm]
  · simp

lemma hall_blocks (r L : ℕ) (hall : ∀ l ≤ L, ∀ U : Submodule k (Fin (d l) → k),
      finrank k U ≤ finrank k (⨆ a : Fin r, U.map (stepMap (T l a)) : Submodule k _))
    (n : ℕ) : ∀ U : Submodule k ((Σ l : Fin (L + 1), Fin (d l)) → k),
      (∀ u ∈ U, ∀ l : Fin (L + 1), n ≤ l → blk (fun l ↦ d l) l u = 0) →
      finrank k U ≤ finrank k (⨆ a : Fin r, U.map (stepMap (blockT T L a)) : Submodule k _) := by
  induction n with
  | zero =>
    intro U hU
    have : U = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rw [mem_bot]
      funext p
      exact congrFun (hU u hu p.1 (Nat.zero_le _)) p.2
    rw [this, finrank_bot]
    exact Nat.zero_le _
  | succ n ih =>
    intro U hU
    by_cases hn : n < L + 1
    · let l : Fin (L + 1) := ⟨n, hn⟩
      let U' := U ⊓ LinearMap.ker (blk (k := k) (fun l ↦ d l) l)
      have h1 := ih U' (by
        intro u hu l' hl'
        rcases hl'.eq_or_lt with h | h
        · have : l' = l := Fin.ext h.symm
          subst this
          exact hu.2
        · exact hU u hu.1 l' h)
      have h2 := hall l (by have := l.2; omega) (U.map (blk (fun l ↦ d l) l))
      rw [← finrank_map_add_inf U (blk (k := k) (fun l ↦ d l) l),
        ← finrank_map_add_inf (⨆ a : Fin r, U.map (stepMap (blockT T L a)))
          (blk (k := k) (fun l ↦ d (l + 1)) l)]
      refine Nat.add_le_add (h2.trans (finrank_mono ?_)) (h1.trans (finrank_mono ?_))
      · refine iSup_le fun a ↦ ?_
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rw [← blk_step]
        exact mem_map_of_mem (mem_iSup_of_mem a (mem_map_of_mem hu))
      · refine iSup_le fun a ↦ ?_
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨mem_iSup_of_mem a (mem_map_of_mem hu.1), ?_⟩
        have h3 : blk (k := k) (fun l ↦ d l) l u = 0 := hu.2
        rw [SetLike.mem_coe, LinearMap.mem_ker, blk_step, h3, map_zero]
    · exact ih U fun u hu l hl ↦ absurd l.2 (by omega)

variable (T) in
lemma exists_injective_all (r L : ℕ) (hall : ∀ l ≤ L, ∀ U : Submodule k (Fin (d l) → k),
      finrank k U ≤ finrank k (⨆ a : Fin r, U.map (stepMap (T l a)) : Submodule k _)) :
    ∃ z : ℕ → E k, ∀ l ≤ L, Function.Injective (act r (T l) z) := by
  obtain ⟨z, hz⟩ := exists_injective_act r (blockT T L) fun U ↦ by
    refine (hall_blocks r L hall (L + 1) U fun u _ l hl ↦ absurd l.2 (by omega)).trans
      (finrank_mono (iSup_le fun a ↦ ?_))
    rintro _ ⟨u, hu, rfl⟩
    exact subset_span ⟨u, hu, a, a.2, rfl⟩
  refine ⟨z, fun l hl ↦ (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_⟩
  let l' : Fin (L + 1) := ⟨l, by omega⟩
  let u' : (Σ l : Fin (L + 1), Fin (d l)) → E k := fun p ↦
    if h : p.1 = l' then u (Fin.cast (by rw [h]) p.2) else 0
  have h1 : u' = 0 := by
    refine (injective_iff_map_eq_zero _).1 hz _ ?_
    funext ⟨l₁, j⟩
    rw [act_apply, Fintype.sum_sigma, Finset.sum_eq_single l₁]
    · by_cases h : l₁ = l'
      · subst h
        refine Eq.trans ?_ (congrFun hu j)
        simp [act_apply, u', blockT, l']
      · simp [u', h]
    · intro l₂ _ h
      simp [blockT, h.symm]
    · simp
  funext i
  have := congrFun h1 ⟨l', i⟩
  simpa [u'] using this

end Blocks

/-- **Macaulay's theorem** for the dimensions of a cyclic module. -/
theorem shad_dim_le (hT : Commuting T) (hg : Generated T g r) (l : ℕ) :
    shad l (d (l + 1)) ≤ d l := by
  have h : ∀ l, linRange T r (0 : ℕ → E k) l = ⊥ := by
    intro l
    cases l with
    | zero => rw [linRange]
    | succ l =>
      rw [linRange_succ, LinearMap.range_eq_bot]
      ext u j
      simp [act_apply]
  have h1 : ∀ m ≤ l + 1, cnt (stdSet (r := r) T g (0 : ℕ → E k) (l + 1)) m = d m := by
    intro m hm
    have h2 := cnt_stdSet g hT hg (0 : ℕ → E k) hm
    have h3 : finrank (E k) (linRange T r (0 : ℕ → E k) m) = 0 := by
      rw [h]
      exact finrank_bot _ _
    omega
  have := shad_cnt_le r _ (stdSet_isLowerSet (r := r) g hT (0 : ℕ → E k) (l + 1)) l
  rwa [h1 l (by omega), h1 (l + 1) le_rfl] at this

/-- **Order ideals from cyclic modules.** The function `x` counts the standard monomials. -/
theorem exists_orderIdeal (hT : Commuting T) (hg : Generated T g r) (L D : ℕ) (hL : L < D)
    (hall : ∀ l ≤ L, ∀ U : Submodule k (Fin (d l) → k),
      finrank k U ≤ finrank k (⨆ a : Fin r, U.map (stepMap (T l a)) : Submodule k _)) :
    ∃ x : ℕ → ℕ, (∀ l, shad l (x (l + 1)) ≤ x l) ∧
      (∀ l ≤ L + 1, ∑ j ∈ Finset.range (l + 1), x j = d l) ∧
      ∀ l ≤ D, d l ≤ ∑ j ∈ Finset.range (l + 1), x j := by
  obtain ⟨z, hz⟩ := exists_injective_all T r L hall
  refine ⟨cnt (stdSet (r := r) T g z D), shad_cnt_le r _ (stdSet_isLowerSet g hT z D),
    fun l hl ↦ ?_, fun l hl ↦ ?_⟩
  · induction l with
    | zero =>
      have := cnt_stdSet g hT hg z (Nat.zero_le D)
      simpa [finrank_linRange_zero] using this
    | succ l ih =>
      have h1 := cnt_stdSet g hT hg z (show l + 1 ≤ D by omega)
      rw [linRange, LinearMap.finrank_range_of_inj (hz l (by omega)), finrank_fin_fun] at h1
      rw [Finset.sum_range_succ, ih (by omega)]
      omega
  · induction l with
    | zero =>
      have := cnt_stdSet g hT hg z (Nat.zero_le D)
      rw [finrank_linRange_zero] at this
      simp [this.symm]
    | succ l ih =>
      have h1 := cnt_stdSet g hT hg z hl
      have h2 := LinearMap.finrank_range_le (act r (T l) z)
      rw [finrank_fin_fun] at h2
      rw [linRange] at h1
      have := ih (by omega)
      rw [Finset.sum_range_succ]
      omega

end GorensteinHilbertMinima
