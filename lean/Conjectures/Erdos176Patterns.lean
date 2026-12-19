import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Ring

/-!
A quantitative word-counting lemma for the paired scales construction.
Threshold tests of linear functionals shatter only linearly independent
subfamilies. A dummy scalar accounts for all affine offsets. We count
strict signs, including equality on the nonpositive side of each test.
-/

namespace E176
open Finset Module
open scoped Classical
noncomputable section

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [Fintype ι] [FiniteDimensional ℝ V] in
private theorem independent (l : ι → Dual ℝ V)
    (A : Finset (Finset ι)) (h : ∀ T ∈ A, ∃ v, ∀ i, i ∈ T ↔ 0 < l i v)
    {s : Finset ι} (hs : A.Shatters s) :
    LinearIndependent ℝ (fun i : s => l i.val) := by
  have nonpos (g : s → ℝ) (hg : ∑ i : s, g i • l i.val = 0) (j : s) : g j ≤ 0 := by
    by_contra! hj
    let t := s.filter fun a => ∃ ha : a ∈ s, 0 < g ⟨a, ha⟩
    obtain ⟨T, hT, ht⟩ := hs (show t ⊆ s from filter_subset _ _)
    obtain ⟨v, hv⟩ := h T hT
    have hsign (i : s) : 0 < l i.val v ↔ 0 < g i := by
      have e : i.val ∈ T ↔ i.val ∈ s ∩ T := by simp [i.property]
      rw [← hv, e, ht]
      exact ⟨fun h => by obtain ⟨_, hp⟩ := (mem_filter.mp h).2; exact hp,
        fun hp => mem_filter.mpr ⟨i.property, i.property, hp⟩⟩
    have hzero := congrArg (fun f : Dual ℝ V => f v) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at hzero
    have hpos : 0 < ∑ i : s, g i * l i.val v := by
      refine sum_pos' (fun i _ => ?_) ⟨j, mem_univ _, mul_pos hj ((hsign j).mpr hj)⟩
      by_cases hi : 0 < g i
      · exact (mul_pos hi ((hsign i).mpr hi)).le
      exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hi)
        (not_lt.mp (fun hf => hi ((hsign i).mp hf)))
    exact hpos.ne' hzero
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hneg := nonpos (fun i => -g i) (by
    ext v
    have he := congrArg (fun f : Dual ℝ V => f v) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply, neg_mul, sum_neg_distrib] at he ⊢
    exact neg_eq_zero.mpr he) i
  exact le_antisymm (nonpos g hg i) (neg_nonpos.mp hneg)

/-- The empty slot in a list of at most d indices is encoded by none. -/
private theorem few (A : Finset (Finset ι)) (d : ℕ) (h : ∀ s ∈ A, s.card ≤ d) :
    A.card ≤ (Fintype.card ι + 1)^d := by
  let decode := fun f : Fin d → Option ι => univ.filter fun i => ∃ j, f j = some i
  have sub : A ⊆ univ.image decode := by
    intro s hs
    obtain ⟨e⟩ : Nonempty (s ↪ Fin d) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h s hs)
    let f := fun j => if hj : ∃ i, e i = j then some hj.choose.val else none
    refine mem_image.mpr ⟨f, mem_univ _, ?_⟩
    ext a
    rw [show decode f = _ from rfl, mem_filter]
    constructor
    · rintro ⟨_, j, hj⟩
      unfold f at hj
      split at hj
      · exact Option.some.inj hj ▸ Subtype.property _
      contradiction
    intro ha
    let i : s := ⟨a, ha⟩
    have he : ∃ b, e b = e i := ⟨i, rfl⟩
    refine ⟨mem_univ _, e i, ?_⟩
    simp only [f, dite_eq_left he, e.injective he.choose_spec, i]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp

theorem patterns (l : ι → Dual ℝ V)
    (A : Finset (Finset ι)) (h : ∀ T ∈ A, ∃ v, ∀ i, i ∈ T ↔ 0 < l i v) :
    A.card ≤ (Fintype.card ι + 1)^(finrank ℝ V) := by
  refine (card_le_card_shatterer A).trans (few _ _ ?_)
  intro s hs
  have hi := independent l A h (mem_shatterer.mp hs)
  simpa using hi.fintype_card_le_finrank

/-- For any number of samples, count the arrays of floors of linear
measurements that fall in the given box. -/
theorem floors (l : ι → Dual ℝ V) (T : ℕ) :
    ∃ W : Finset (ι → ℤ),
      W.card ≤ (Fintype.card ι * (2*T+1)+1)^(finrank ℝ V+1) ∧
      ∀ v, (∀ i, |l i v| ≤ (T:ℝ)) → (fun i => ⌊l i v⌋) ∈ W := by
  let J := ↥(Icc (-(T:ℤ)) T)
  let a : ι × J → Dual ℝ (V × ℝ) := fun p =>
    (p.2.val : ℝ) • LinearMap.snd ℝ V ℝ - (l p.1).comp (LinearMap.fst ℝ V ℝ)
  let code := fun v : V => (univ : Finset (ι × J)).filter fun p => l p.1 v < (p.2.val:ℝ)
  let valid := fun v : V => ∀ i, |l i v| ≤ (T:ℝ)
  let P := univ.filter (fun s => ∃ v, valid v ∧ code v = s)
  have hp : P.card ≤ (Fintype.card ι * (2*T+1)+1)^(finrank ℝ V+1) := by
    have hJ : Fintype.card J = 2*T+1 := by
      unfold J
      rw [Fintype.card_coe, Int.card_Icc]
      omega
    have hh := patterns a P (by
      intro s hs
      obtain ⟨v, _, rfl⟩ := (mem_filter.mp hs).2
      exact ⟨(v, 1), fun p => by simp [code, a, sub_pos]⟩)
    simpa only [Fintype.card_prod, hJ, finrank_prod, finrank_self] using hh
  have hw : ∀ s : P, ∃ v, valid v ∧ code v = s.val := fun s => (mem_filter.mp s.property).2
  choose v hv he using hw
  let result := fun s => fun i => ⌊l i (v s)⌋
  refine ⟨univ.image result, card_image_le.trans (by simpa using hp), ?_⟩
  intro x hx
  let s : P := ⟨code x, mem_filter.mpr ⟨mem_univ _, x, hx, rfl⟩⟩
  refine mem_image.mpr ⟨s, mem_univ _, ?_⟩
  funext i
  have handle (x y : V) (hy : valid y) (heq : code x = code y) : ⌊l i y⌋ ≤ ⌊l i x⌋ := by
    by_contra! hlt
    have hj : ⌊l i y⌋ ∈ Icc (-(T:ℤ)) T := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hy i)
      exact mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; exact hlo),
        (Int.floor_mono hhi).trans (by simp)⟩
    let j : J := ⟨_, hj⟩
    have hm : (i, j) ∈ code x := mem_filter.mpr ⟨mem_univ _, Int.floor_lt.mp hlt⟩
    rw [heq] at hm
    exact (Int.floor_le (l i y)).not_gt (mem_filter.mp hm).2
  exact le_antisymm (handle x (v s) (hv s) (he s).symm) (handle (v s) x hx (he s))

end
end E176
