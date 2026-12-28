import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The weighted graph of perpendicular directions

An abstract form of the density argument.  Indices of weight `w` are spherical (`s i`) or not, and
`adj` is the perpendicularity relation.  An identity with apex `i` and bases `j, k` requires `j, k`
spherical and adjacent to `i`.  The Motzkin–Straus inequality bounds the volume of the triples
admitting an identity, and near equality leaves only small defects.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} {w : ι → ℝ} {adj : ι → ι → Prop}

/-- A set of pairwise adjacent indices. -/
def IsCl (adj : ι → ι → Prop) (K : Finset ι) : Prop := ∀ i ∈ K, ∀ j ∈ K, i ≠ j → adj i j

/-- The weight of the nonneighbours of `i` in `A`. -/
noncomputable def nonw (w : ι → ℝ) (adj : ι → ι → Prop) (A : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ A with ¬ adj i j, w j

/-- The weight of the neighbours of `i` in `A`. -/
noncomputable def nbw (w : ι → ℝ) (adj : ι → ι → Prop) (A : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ A with adj i j, w j

lemma nbw_add_nonw (A : Finset ι) (i : ι) : nbw w adj A i + nonw w adj A i = ∑ j ∈ A, w j :=
  sum_filter_add_sum_filter_not _ _ _

lemma nonw_nonneg (hw : ∀ i, 0 ≤ w i) (A : Finset ι) (i : ι) : 0 ≤ nonw w adj A i :=
  sum_nonneg fun _ _ => hw _

lemma nbw_nonneg (hw : ∀ i, 0 ≤ w i) (A : Finset ι) (i : ι) : 0 ≤ nbw w adj A i :=
  sum_nonneg fun _ _ => hw _

lemma nonw_mono (hw : ∀ i, 0 ≤ w i) {A A' : Finset ι} (h : A ⊆ A') (i : ι) :
    nonw w adj A i ≤ nonw w adj A' i :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun _ _ _ => hw _

/-- The Motzkin–Straus inequality in complementary form. -/
theorem motzkin_straus (hw : ∀ i, 0 ≤ w i) (hsym : ∀ i j, adj i j → adj j i) (p : ℕ) :
    ∀ A : Finset ι, (∀ i ∈ A, ¬ adj i i) → (∀ K ⊆ A, IsCl adj K → #K ≤ p) →
      (∑ i ∈ A, w i) ^ 2 ≤ p * ∑ i ∈ A, w i * nonw w adj A i := by
  induction p with
  | zero =>
    intro A _ hK
    have : A = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hne
      have := hK {i} (singleton_subset_iff.2 hi) (by
        intro a ha b hb hab
        rw [mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab)
      simp at this
    simp [this]
  | succ p ih =>
    intro A hirr hK
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨v, hv, hmax⟩ := exists_max_image A (nbw w adj A) hne
    set M := {j ∈ A | adj v j} with hM
    have hMA : M ⊆ A := filter_subset _ _
    have hvM : v ∉ M := fun h => hirr v hv (mem_filter.1 h).2
    have h1 := ih M (fun i hi => hirr i (hMA hi)) (by
      intro K hKM hcl
      have hvK : v ∉ K := fun h => hvM (hKM h)
      have := hK (insert v K) (insert_subset hv (hKM.trans hMA)) (by
        intro a ha b hb hab
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · exact absurd (ha'.trans hb'.symm) hab
        · rw [ha']; exact (mem_filter.1 (hKM hb')).2
        · rw [hb']; exact hsym _ _ (mem_filter.1 (hKM ha')).2
        · exact hcl a ha' b hb' hab)
      rw [card_insert_of_notMem hvK] at this
      omega)
    set a := ∑ i ∈ A, w i
    have hD : ∑ i ∈ M, w i = nbw w adj A v := rfl
    rw [hD] at h1
    set Dv := nbw w adj A v
    set SM := ∑ i ∈ M, w i * nonw w adj M i
    have hSM : 0 ≤ SM := sum_nonneg fun i _ => mul_nonneg (hw i) (nonw_nonneg hw _ _)
    have hsd : ∑ i ∈ A \ M, w i = a - Dv := by
      have := sum_sdiff (f := w) hMA
      linarith
    have hS : SM + (a - Dv) ^ 2 ≤ ∑ i ∈ A, w i * nonw w adj A i := by
      rw [← sum_sdiff hMA, add_comm]
      refine add_le_add ?_ (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (nonw_mono hw hMA i) (hw i))
      calc (a - Dv) ^ 2 = ∑ i ∈ A \ M, w i * (a - Dv) := by rw [← sum_mul, hsd]; ring
        _ ≤ _ := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i)
          have h2 := hmax i (mem_sdiff.1 hi).1
          have h3 := nbw_add_nonw (w := w) (adj := adj) A i
          linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (by positivity))
    push_cast
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have : Dv = 0 := by
        have : Dv ^ 2 ≤ 0 := by simpa using h1
        nlinarith
      rw [this]; simp; exact hSM
    · have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have h4 : 0 ≤ SM + p * (a - Dv) ^ 2 - 2 * Dv * (a - Dv) := by
        by_contra hneg
        push Not at hneg
        have := mul_neg_of_pos_of_neg hp' hneg
        nlinarith [sq_nonneg (Dv - p * (a - Dv))]
      nlinarith

/-- The variance form: the weighted deviation of the nonneighbour weights from `a / p`. -/
lemma variance_le (hw : ∀ i, 0 ≤ w i) (hsym : ∀ i j, adj i j → adj j i) {p : ℕ} (hp : 0 < p)
    {A : Finset ι} (hirr : ∀ i ∈ A, ¬ adj i i) (hK : ∀ K ⊆ A, IsCl adj K → #K ≤ p) :
    ∑ i ∈ A, w i * (nonw w adj A i - (∑ i ∈ A, w i) / p) ^ 2 ≤
      ∑ i ∈ A, w i * nonw w adj A i ^ 2 - (∑ i ∈ A, w i) ^ 3 / p ^ 2 := by
  have h := motzkin_straus hw hsym p A hirr hK
  set a := ∑ i ∈ A, w i
  have ha : 0 ≤ a := sum_nonneg fun i _ => hw i
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have e : ∑ i ∈ A, w i * (nonw w adj A i - a / p) ^ 2 =
      ∑ i ∈ A, w i * nonw w adj A i ^ 2 - 2 * (a / p) * ∑ i ∈ A, w i * nonw w adj A i +
        (a / p) ^ 2 * a := by
    rw [mul_sum, show (a / p) ^ 2 * a = ∑ i ∈ A, (a / p) ^ 2 * w i by rw [← mul_sum],
      ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  have h2 : a ^ 2 / p ≤ ∑ i ∈ A, w i * nonw w adj A i := by
    rw [div_le_iff₀ hp']; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (a / p))
  have h4 : 2 * (a / p) * (a ^ 2 / p) = 2 * (a ^ 3 / p ^ 2) := by field_simp
  have h5 : (a / p) ^ 2 * a = a ^ 3 / p ^ 2 := by field_simp
  linarith

/-- The volume of a set of index triples. -/
noncomputable def vol (w : ι → ℝ) (F : Finset (ι × ι × ι)) : ℝ :=
  ∑ t ∈ F, w t.1 * w t.2.1 * w t.2.2

lemma vol_mono (hw : ∀ i, 0 ≤ w i) {F G : Finset (ι × ι × ι)} (h : F ⊆ G) :
    vol w F ≤ vol w G :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)

lemma vol_union_le (hw : ∀ i, 0 ≤ w i) (F G : Finset (ι × ι × ι)) :
    vol w (F ∪ G) ≤ vol w F + vol w G := by
  have h := sum_union_inter (s₁ := F) (s₂ := G) (f := fun t => w t.1 * w t.2.1 * w t.2.2)
  have : 0 ≤ ∑ t ∈ F ∩ G, w t.1 * w t.2.1 * w t.2.2 :=
    sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)
  unfold vol
  linarith

/-- The triples of indices for which adjacency does not exclude an identity. -/
def Pot (s : ι → Prop) (adj : ι → ι → Prop) (t : ι × ι × ι) : Prop :=
  (s t.1 ∧ s t.2.1 ∧ s t.2.2 ∧ (adj t.1 t.2.1 ∨ adj t.1 t.2.2)) ∨
  (¬ s t.1 ∧ s t.2.1 ∧ s t.2.2 ∧ adj t.1 t.2.1 ∧ adj t.1 t.2.2) ∨
  (¬ s t.2.1 ∧ s t.1 ∧ s t.2.2 ∧ adj t.2.1 t.1 ∧ adj t.2.1 t.2.2) ∨
  (¬ s t.2.2 ∧ s t.1 ∧ s t.2.1 ∧ adj t.2.2 t.1 ∧ adj t.2.2 t.2.1)

lemma sum_sq_filter (X : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ j ∈ X, ∑ k ∈ X, (if P j ∧ P k then w j * w k else 0) = (∑ j ∈ X with P j, w j) ^ 2 := by
  rw [sq, sum_mul_sum, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · simp only [hj, true_and, ite_true, sum_filter]
  · simp [hj]

lemma vol_pot_le (hw : ∀ i, 0 ≤ w i) (Q : Finset ι) (s : ι → Prop) :
    vol w {t ∈ Q ×ˢ Q ×ˢ Q | Pot s adj t} ≤
      (∑ i ∈ Q with s i, w i) ^ 3 - ∑ i ∈ Q with s i, w i * nonw w adj {i ∈ Q | s i} i ^ 2 +
        3 * ∑ j ∈ Q with ¬ s j, w j * nbw w adj {i ∈ Q | s i} j ^ 2 := by
  set A := {i ∈ Q | s i} with hA
  set N := {i ∈ Q | ¬ s i} with hN
  have hsub : {t ∈ Q ×ˢ Q ×ˢ Q | Pot s adj t} ⊆
      {t ∈ A ×ˢ A ×ˢ A | adj t.1 t.2.1 ∨ adj t.1 t.2.2} ∪
      ({t ∈ N ×ˢ A ×ˢ A | adj t.1 t.2.1 ∧ adj t.1 t.2.2} ∪
      ({t ∈ A ×ˢ N ×ˢ A | adj t.2.1 t.1 ∧ adj t.2.1 t.2.2} ∪
      {t ∈ A ×ˢ A ×ˢ N | adj t.2.2 t.1 ∧ adj t.2.2 t.2.1})) := by
    rintro ⟨i, j, k⟩ ht
    obtain ⟨hq, hp⟩ := mem_filter.1 ht
    obtain ⟨hi, hjk⟩ := mem_product.1 hq
    obtain ⟨hj, hk⟩ := mem_product.1 hjk
    have hmA : ∀ x ∈ Q, s x → x ∈ A := fun x hx hs => mem_filter.2 ⟨hx, hs⟩
    have hmN : ∀ x ∈ Q, ¬ s x → x ∈ N := fun x hx hs => mem_filter.2 ⟨hx, hs⟩
    rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨hmA i hi h1,
        mem_product.2 ⟨hmA j hj h2, hmA k hk h3⟩⟩, h4⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨hmN i hi h1,
        mem_product.2 ⟨hmA j hj h2, hmA k hk h3⟩⟩, h4⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.2
        ⟨mem_product.2 ⟨hmA i hi h2, mem_product.2 ⟨hmN j hj h1, hmA k hk h3⟩⟩, h4⟩)))
    · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.2
        ⟨mem_product.2 ⟨hmA i hi h2, mem_product.2 ⟨hmA j hj h3, hmN k hk h1⟩⟩, h4⟩)))
  refine (vol_mono hw hsub).trans ?_
  refine (vol_union_le hw _ _).trans ?_
  have e1 : vol w {t ∈ A ×ˢ A ×ˢ A | adj t.1 t.2.1 ∨ adj t.1 t.2.2} =
      (∑ i ∈ A, w i) ^ 3 - ∑ i ∈ A, w i * nonw w adj A i ^ 2 := by
    rw [vol, sum_filter, sum_product]
    simp_rw [sum_product]
    have : (∑ i ∈ A, w i) ^ 3 = ∑ i ∈ A, w i * ∑ j ∈ A, ∑ k ∈ A, w j * w k := by
      rw [← sum_mul, ← sum_mul_sum]; ring
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [nonw, ← sum_sq_filter, ← mul_sub, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases h1 : adj i j <;> by_cases h2 : adj i k <;> simp [h1, h2, mul_assoc]
  have e2 : vol w {t ∈ N ×ˢ A ×ˢ A | adj t.1 t.2.1 ∧ adj t.1 t.2.2} =
      ∑ j ∈ N, w j * nbw w adj A j ^ 2 := by
    rw [vol, sum_filter, sum_product]
    simp_rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [nbw, ← sum_sq_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases h1 : adj i j <;> by_cases h2 : adj i k <;> simp [h1, h2, mul_assoc]
  have e3 : vol w {t ∈ A ×ˢ N ×ˢ A | adj t.2.1 t.1 ∧ adj t.2.1 t.2.2} =
      ∑ j ∈ N, w j * nbw w adj A j ^ 2 := by
    rw [vol, sum_filter, sum_product]
    simp_rw [sum_product]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [nbw, ← sum_sq_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases h1 : adj i j <;> by_cases h2 : adj i k <;> simp [h1, h2]
    ring
  have e4 : vol w {t ∈ A ×ˢ A ×ˢ N | adj t.2.2 t.1 ∧ adj t.2.2 t.2.1} =
      ∑ j ∈ N, w j * nbw w adj A j ^ 2 := by
    rw [vol, sum_filter, sum_product]
    simp_rw [sum_product]
    have : ∀ i ∈ A, ∑ j ∈ A, ∑ k ∈ N, (if adj k i ∧ adj k j then w i * w j * w k else 0) =
        ∑ k ∈ N, ∑ j ∈ A, (if adj k i ∧ adj k j then w i * w j * w k else 0) :=
      fun i _ => sum_comm
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [nbw, ← sum_sq_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases h1 : adj i j <;> by_cases h2 : adj i k <;> simp [h1, h2]
    ring
  have a1 := vol_union_le hw {t ∈ N ×ˢ A ×ˢ A | adj t.1 t.2.1 ∧ adj t.1 t.2.2}
      ({t ∈ A ×ˢ N ×ˢ A | adj t.2.1 t.1 ∧ adj t.2.1 t.2.2} ∪
      {t ∈ A ×ˢ A ×ˢ N | adj t.2.2 t.1 ∧ adj t.2.2 t.2.1})
  have a2 := vol_union_le hw {t ∈ A ×ˢ N ×ˢ A | adj t.2.1 t.1 ∧ adj t.2.1 t.2.2}
      {t ∈ A ×ˢ A ×ˢ N | adj t.2.2 t.1 ∧ adj t.2.2 t.2.1}
  linarith

/-- If the identity triples lie among the potential ones, any set of potential triples without
identity has volume at most the difference. -/
lemma vol_defect (hw : ∀ i, 0 ≤ w i) {Id P : ι × ι × ι → Prop} (h : ∀ t, Id t → P t)
    {U F : Finset (ι × ι × ι)} (hF : ∀ t ∈ F, t ∈ U ∧ P t ∧ ¬ Id t) :
    vol w {t ∈ U | Id t} + vol w F ≤ vol w {t ∈ U | P t} := by
  have hd : Disjoint {t ∈ U | Id t} F := by
    rw [disjoint_left]
    intro t ht ht'
    exact (hF t ht').2.2 (mem_filter.1 ht).2
  unfold vol
  rw [← sum_union hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
    mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)
  intro t ht
  rcases mem_union.1 ht with ht | ht
  · exact mem_filter.2 ⟨(mem_filter.1 ht).1, h t (mem_filter.1 ht).2⟩
  · exact mem_filter.2 ⟨(hF t ht).1, (hF t ht).2.1⟩

lemma sum_nbw_sq_le (hw : ∀ i, 0 ≤ w i) (A N : Finset ι) :
    ∑ j ∈ N, w j * nbw w adj A j ^ 2 ≤ (∑ i ∈ A, w i) ^ 2 * ∑ j ∈ N, w j := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hw j)
  have h1 := nbw_add_nonw (w := w) (adj := adj) A j
  have h2 := nonw_nonneg (adj := adj) hw A j
  have h3 := nbw_nonneg (adj := adj) hw A j
  exact pow_le_pow_left₀ h3 (by linarith) 2

/-- The limiting fraction of spherical weight in odd dimension. -/
noncomputable def alpha (p : ℕ) : ℝ := 2 * (p : ℝ) ^ 2 / (2 * (p : ℝ) ^ 2 + 1)

/-- Near equality in odd dimension. -/
theorem odd_core (hw : ∀ i, 0 ≤ w i) (hsym : ∀ i j, adj i j → adj j i) {p : ℕ} (hp : 0 < p)
    {Q : Finset ι} {s : ι → Prop} (h1 : ∑ i ∈ Q, w i = 1)
    (hirr : ∀ i ∈ Q, s i → ¬ adj i i) (hK : ∀ K ⊆ {i ∈ Q | s i}, IsCl adj K → #K ≤ p)
    {Id : ι × ι × ι → Prop} (hId : ∀ t, Id t → Pot s adj t) {η : ℝ}
    (hη : alpha p ^ 2 - η ≤ vol w {t ∈ Q ×ˢ Q ×ˢ Q | Id t}) :
    (∑ i ∈ Q with s i, w i - alpha p) ^ 2 ≤ η ∧
    ∑ i ∈ Q with s i, w i * (nonw w adj {i ∈ Q | s i} i - (∑ i ∈ Q with s i, w i) / p) ^ 2 ≤ η ∧
    3 * ((∑ i ∈ Q with s i, w i) ^ 2 * ∑ j ∈ Q with ¬ s j, w j -
      ∑ j ∈ Q with ¬ s j, w j * nbw w adj {i ∈ Q | s i} j ^ 2) ≤ η ∧
    ∀ F : Finset (ι × ι × ι), (∀ t ∈ F, t ∈ Q ×ˢ Q ×ˢ Q ∧ Pot s adj t ∧ ¬ Id t) →
      vol w F ≤ η := by
  have hpot := vol_pot_le (adj := adj) hw Q s
  have hvar := variance_le hw hsym hp (A := {i ∈ Q | s i})
    (fun i hi => hirr i (mem_filter.1 hi).1 (mem_filter.1 hi).2) hK
  have hE := sum_nbw_sq_le (adj := adj) hw {i ∈ Q | s i} {i ∈ Q | ¬ s i}
  have hst := sum_filter_add_sum_filter_not Q s w
  rw [h1] at hst
  have ha0 : 0 ≤ ∑ i ∈ Q with s i, w i := sum_nonneg fun i _ => hw i
  set a := ∑ i ∈ Q with s i, w i
  set t := ∑ i ∈ Q with ¬ s i, w i
  set E := ∑ j ∈ Q with ¬ s j, w j * nbw w adj {i ∈ Q | s i} j ^ 2
  set V := ∑ i ∈ Q with s i, w i * nonw w adj {i ∈ Q | s i} i ^ 2
  set V2 := ∑ i ∈ Q with s i, w i * (nonw w adj {i ∈ Q | s i} i - a / p) ^ 2
  have hV2 : 0 ≤ V2 := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have key : (a - alpha p) ^ 2 ≤ alpha p ^ 2 - (a ^ 3 - a ^ 3 / p ^ 2 + 3 * (a ^ 2 * t)) := by
    have ht : t = 1 - a := by linarith
    have e : alpha p ^ 2 - (a ^ 3 - a ^ 3 / p ^ 2 + 3 * (a ^ 2 * t)) - (a - alpha p) ^ 2 =
        (a - alpha p) ^ 2 * ((2 + 1 / (p : ℝ) ^ 2) * a) := by
      rw [ht]; unfold alpha; field_simp; ring
    have : 0 ≤ (a - alpha p) ^ 2 * ((2 + 1 / (p : ℝ) ^ 2) * a) := by positivity
    linarith
  have hF : ∀ F : Finset (ι × ι × ι), (∀ t ∈ F, t ∈ Q ×ˢ Q ×ˢ Q ∧ Pot s adj t ∧ ¬ Id t) →
      (a - alpha p) ^ 2 + V2 + 3 * (a ^ 2 * t - E) + vol w F ≤ η := fun F hF => by
    have := vol_defect hw hId hF
    linarith
  have h0 := hF ∅ (by simp)
  have hv0 : vol w (∅ : Finset (ι × ι × ι)) = 0 := by simp [vol]
  rw [hv0] at h0
  have := sq_nonneg (a - alpha p)
  refine ⟨by linarith, by linarith, by linarith, fun F hF' => ?_⟩
  have := hF F hF'
  linarith

/-- The value `K = (p+1)² / p⁴` bounding the obstruction from inside a neighbourhood. -/
noncomputable def KK (p : ℕ) : ℝ := ((p : ℝ) + 1) ^ 2 / (p : ℝ) ^ 4

/-- The gap separating the second case in even dimension. -/
noncomputable def gapE (p : ℕ) : ℝ := 1 - 1 / (p : ℝ) ^ 2 - 4 / (2 + KK p) ^ 2

lemma gapE_pos {p : ℕ} (hp : 2 ≤ p) : 0 < gapE p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0 : ℝ) < p := by linarith
  have hK : 0 < KK p := by unfold KK; positivity
  have h1 : 1 < KK p * ((p : ℝ) ^ 2 - 1) := by
    have e : KK p * ((p : ℝ) ^ 2 - 1) - 1 = (2 * (p : ℝ) ^ 3 - 2 * p - 1) / (p : ℝ) ^ 4 := by
      unfold KK; field_simp; ring
    have : 0 < (2 * (p : ℝ) ^ 3 - 2 * p - 1) / (p : ℝ) ^ 4 := by
      apply div_pos _ (by positivity)
      nlinarith [mul_pos h0 h0]
    linarith
  unfold gapE
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  have h2 : (p : ℝ) ^ 2 * ((1 - 1 / (p : ℝ) ^ 2) * (2 + KK p) ^ 2) =
      ((p : ℝ) ^ 2 - 1) * (2 + KK p) ^ 2 := by field_simp
  have h3 : (p : ℝ) ^ 2 * 4 < ((p : ℝ) ^ 2 - 1) * (2 + KK p) ^ 2 := by nlinarith
  rw [← h2] at h3
  exact lt_of_mul_lt_mul_left h3 (by positivity)

/-- Near equality in even dimension. -/
theorem even_core (hw : ∀ i, 0 ≤ w i) (hsym : ∀ i j, adj i j → adj j i) {p : ℕ} (hp : 2 ≤ p)
    {Q : Finset ι} {s : ι → Prop} (h1 : ∑ i ∈ Q, w i = 1)
    (hirr : ∀ i ∈ Q, s i → ¬ adj i i) (hK : ∀ K ⊆ {i ∈ Q | s i}, IsCl adj K → #K ≤ p)
    (hK' : ∀ j ∈ Q, ¬ s j → ∀ K ⊆ {i ∈ {i ∈ Q | s i} | adj j i}, IsCl adj K → #K ≤ p - 1)
    {Id : ι × ι × ι → Prop} (hId : ∀ t, Id t → Pot s adj t) {η : ℝ} (hgap : η < gapE p)
    (hη : 1 - 1 / (p : ℝ) ^ 2 - η ≤ vol w {t ∈ Q ×ˢ Q ×ˢ Q | Id t}) :
    (∑ i ∈ Q with ¬ s i, w i) ^ 2 ≤ 2 * η ∧
    ∑ i ∈ Q with s i, w i * (nonw w adj {i ∈ Q | s i} i - (∑ i ∈ Q with s i, w i) / p) ^ 2 ≤
      η + 3 * ∑ i ∈ Q with ¬ s i, w i ∧
    ∀ F : Finset (ι × ι × ι), (∀ t ∈ F, t ∈ Q ×ˢ Q ×ˢ Q ∧ Pot s adj t ∧ ¬ Id t) →
      vol w F ≤ η + 3 * ∑ i ∈ Q with ¬ s i, w i := by
  have hpot := vol_pot_le (adj := adj) hw Q s
  have hvar := variance_le hw hsym (by omega : 0 < p) (A := {i ∈ Q | s i})
    (fun i hi => hirr i (mem_filter.1 hi).1 (mem_filter.1 hi).2) hK
  have hE := sum_nbw_sq_le (adj := adj) hw {i ∈ Q | s i} {i ∈ Q | ¬ s i}
  have hst := sum_filter_add_sum_filter_not Q s w
  rw [h1] at hst
  have hsub : vol w {t ∈ Q ×ˢ Q ×ˢ Q | Id t} ≤ vol w {t ∈ Q ×ˢ Q ×ˢ Q | Pot s adj t} := by
    have := vol_defect hw hId (U := Q ×ˢ Q ×ˢ Q) (F := ∅) (by simp)
    simpa [vol] using this
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have ha0 : 0 ≤ ∑ i ∈ Q with s i, w i := sum_nonneg fun i _ => hw i
  have ht0 : 0 ≤ ∑ i ∈ Q with ¬ s i, w i := sum_nonneg fun i _ => hw i
  set A := {i ∈ Q | s i} with hA
  set a := ∑ i ∈ A, w i with haa
  set t := ∑ i ∈ Q with ¬ s i, w i
  set E := ∑ j ∈ Q with ¬ s j, w j * nbw w adj A j ^ 2 with hEE
  set V := ∑ i ∈ A, w i * nonw w adj A i ^ 2
  set V2 := ∑ i ∈ A, w i * (nonw w adj A i - a / p) ^ 2
  have hV2 : 0 ≤ V2 := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  set r : ℝ := 1 / (p : ℝ) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hr4 : r ≤ 1 / 4 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hdr : a ^ 3 / (p : ℝ) ^ 2 = r * a ^ 3 := by rw [hr]; ring
  rw [hdr] at hvar
  have hat : a = 1 - t := by linarith
  have hsmall : ∀ j ∈ {j ∈ Q | ¬ s j}, nbw w adj A j ^ 2 ≤ (1 - r) * a ^ 2 := by
    intro j hj
    by_contra hbig
    push Not at hbig
    rw [mem_filter] at hj
    set M := {i ∈ A | adj j i} with hM
    set e := nbw w adj A j with he
    have he0 : 0 ≤ e := nbw_nonneg hw _ _
    have hea : e ≤ a := by
      have h1 := nbw_add_nonw (w := w) (adj := adj) A j
      have h2 := nonw_nonneg (adj := adj) hw A j
      linarith
    have hMA : M ⊆ A := filter_subset _ _
    have hms := motzkin_straus hw hsym (p - 1) M
      (fun i hi => hirr i (mem_filter.1 (hMA hi)).1 (mem_filter.1 (hMA hi)).2)
      (hK' j hj.1 hj.2)
    have hMe : ∑ i ∈ M, w i = e := rfl
    rw [hMe, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hms
    set S1 := ∑ i ∈ M, w i * nonw w adj M i
    set S2 := ∑ i ∈ M, w i * nonw w adj M i ^ 2
    have hcs : S1 ^ 2 ≤ e * S2 := by
      have := sum_sq_le_sum_mul_sum_of_sq_le_mul M (r := fun i => w i * nonw w adj M i)
        (f := w) (g := fun i => w i * nonw w adj M i ^ 2) (fun i _ => hw i)
        (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))
      exact this
    have hS2V : S2 ≤ V := by
      refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (nonw_nonneg hw _ _) (nonw_mono hw hMA i) 2) (hw i)) ?_
      exact sum_le_sum_of_subset_of_nonneg hMA fun i _ _ => mul_nonneg (hw i) (sq_nonneg _)
    have hS1 : 0 ≤ S1 := sum_nonneg fun i _ => mul_nonneg (hw i) (nonw_nonneg hw _ _)
    have hKV : KK p * a ^ 3 ≤ V := by
      rcases ha0.eq_or_lt with ha | ha
      · rw [← ha]
        have : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
        simpa using this
      have h3 : (1 - r) * a ≤ e := by
        have : (1 - r) * a * a ≤ e * a := by nlinarith
        exact le_of_mul_le_mul_right this ha
      have hepos : 0 < e := lt_of_lt_of_le (mul_pos (by linarith) ha) h3
      have h4 : e ^ 4 ≤ ((p : ℝ) - 1) ^ 2 * (e * S2) := by
        calc e ^ 4 = (e ^ 2) ^ 2 := by ring
          _ ≤ (((p : ℝ) - 1) * S1) ^ 2 := pow_le_pow_left₀ (by positivity) hms 2
          _ = ((p : ℝ) - 1) ^ 2 * S1 ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      have h5 : e ^ 3 ≤ ((p : ℝ) - 1) ^ 2 * S2 := by
        refine le_of_mul_le_mul_right ?_ hepos
        calc e ^ 3 * e = e ^ 4 := by ring
          _ ≤ _ := h4
          _ = _ := by ring
      have h6 : (1 - r) ^ 2 * a ^ 3 ≤ e ^ 3 := by
        calc (1 - r) ^ 2 * a ^ 3 = ((1 - r) * a) * ((1 - r) * a ^ 2) := by ring
          _ ≤ e * e ^ 2 := mul_le_mul h3 hbig.le
              (mul_nonneg (by linarith) (by positivity)) he0
          _ = e ^ 3 := by ring
      have h7 : KK p * a ^ 3 * ((p : ℝ) - 1) ^ 2 = (1 - r) ^ 2 * a ^ 3 := by
        rw [hr]; unfold KK; field_simp; ring
      refine le_trans ?_ hS2V
      have h8 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      refine le_of_mul_le_mul_right ?_ h8
      rw [h7]; linarith
    have hK0 : 0 < KK p := by unfold KK; positivity
    have h9 : 3 * a ^ 2 - (2 + KK p) * a ^ 3 ≤ 4 / (2 + KK p) ^ 2 := by
      have e9 : 4 / (2 + KK p) ^ 2 - (3 * a ^ 2 - (2 + KK p) * a ^ 3) =
          (a - 2 / (2 + KK p)) ^ 2 * ((2 + KK p) * a + 1) := by
        field_simp; ring
      have : 0 ≤ (a - 2 / (2 + KK p)) ^ 2 * ((2 + KK p) * a + 1) := by positivity
      linarith
    unfold gapE at hgap
    rw [← hr] at hgap
    have : t = 1 - a := by linarith
    rw [this] at hE
    nlinarith
  have hE' : E ≤ (1 - r) * a ^ 2 * t := by
    rw [hEE, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hsmall j hj) (hw j)
  have ht1 : t ≤ 1 := by linarith
  refine ⟨?_, ?_, fun F hF => ?_⟩
  · have h2 : (1 - r) * (3 * a * t ^ 2 + t ^ 3) ≤ η := by
      have : (1 - r) * (3 * a * t ^ 2 + t ^ 3) =
          (1 - r) - (a ^ 3 - r * a ^ 3 + 3 * ((1 - r) * a ^ 2 * t)) := by rw [hat]; ring
      rw [this]
      linarith
    have h3 : t ^ 2 ≤ 3 * a * t ^ 2 + t ^ 3 := by
      have : 3 * a * t ^ 2 + t ^ 3 - t ^ 2 = 2 * a * t ^ 2 := by rw [hat]; ring
      have : 0 ≤ 2 * a * t ^ 2 := by positivity
      linarith
    nlinarith [sq_nonneg t]
  all_goals
    have hb : a ^ 3 - r * a ^ 3 + 3 * E ≤ 1 - r + 3 * t := by
      have h2 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 (by linarith)
      have h3 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right h3 ht0]
  · linarith
  · have := vol_defect hw hId hF
    linarith

end ErdosPurdyIsoscelesTriangles
