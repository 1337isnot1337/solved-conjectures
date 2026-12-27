import Conjectures.KVWXColorability.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Tools for passing from approximate to exact moments

Characters of sign vectors, the endpoint count for symmetric differences, a Schur test for
symmetric matrices and a finite dimensional Hahn-Banach lemma for `L¹` norms. They are used by
`correction` in `Moments.lean`.
-/

open Finset
open scoped symmDiff

namespace KVWXColorability

section Signs

variable {Ω ι : Type*} [DecidableEq ι]

/-- The character `χ_A` of the sign vectors `x`. -/
def chi (x : Ω → ι → ℝ) (A : Finset ι) (ω : Ω) : ℝ := ∏ e ∈ A, x ω e

omit [DecidableEq ι] in
@[simp] lemma chi_empty (x : Ω → ι → ℝ) (ω : Ω) : chi x ∅ ω = 1 := prod_empty

lemma chi_mul (x : Ω → ι → ℝ) (hx : ∀ ω e, x ω e = 1 ∨ x ω e = -1) (A B : Finset ι) (ω : Ω) :
    chi x A ω * chi x B ω = chi x (A ∆ B) ω := by
  have h1 : (∏ e ∈ A ∩ B, x ω e) * (∏ e ∈ A ∩ B, x ω e) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun e _ => by rcases hx ω e with h | h <;> simp [h]
  have h2 : (∏ e ∈ A ∪ B, x ω e) = (∏ e ∈ A ∆ B, x ω e) * ∏ e ∈ A ∩ B, x ω e := by
    have hd : Disjoint (A ∆ B) (A ∩ B) := disjoint_symmDiff_inf A B
    rw [← prod_union hd]
    congr 1
    exact (symmDiff_sup_inf A B).symm
  unfold chi
  rw [← prod_union_inter, h2, mul_assoc, h1, mul_one]

omit [DecidableEq ι] in
lemma abs_chi (x : Ω → ι → ℝ) (hx : ∀ ω e, x ω e = 1 ∨ x ω e = -1) (A : Finset ι) (ω : Ω) :
    |chi x A ω| = 1 := by
  unfold chi
  rw [abs_prod]
  exact prod_eq_one fun e _ => by rcases hx ω e with h | h <;> simp [h]

/-- The symmetric difference of a list of edge sets: the elements lying in an odd number. -/
def oddSet {κ : Type*} [Fintype κ] [Fintype ι] (f : κ → Finset ι) : Finset ι :=
  univ.filter (fun e => Odd (univ.filter (fun i => e ∈ f i)).card)

lemma prod_chi {κ : Type*} [Fintype κ] [Fintype ι] (x : Ω → ι → ℝ)
    (hx : ∀ ω e, x ω e = 1 ∨ x ω e = -1) (f : κ → Finset ι) (ω : Ω) :
    ∏ i, chi x (f i) ω = chi x (oddSet f) ω := by
  unfold chi oddSet
  have : ∀ i, ∏ e ∈ f i, x ω e = ∏ e, if e ∈ f i then x ω e else 1 := fun i => by
    rw [prod_ite_mem, univ_inter]
  simp_rw [this]
  rw [prod_comm, prod_filter]
  refine prod_congr rfl fun e _ => ?_
  rw [← prod_filter, prod_const]
  rcases hx ω e with h | h
  · simp [h]
  · rw [h]
    split
    · next ho => exact ho.neg_one_pow
    · next ho => exact (Nat.not_odd_iff_even.1 ho).neg_one_pow

lemma mem_oddSet_of_unique {κ : Type*} [Fintype κ] [Fintype ι] {f : κ → Finset ι} {e : ι} {i : κ}
    (hi : e ∈ f i) (h : ∀ j, e ∈ f j → j = i) : e ∈ oddSet f := by
  classical
  have : univ.filter (fun i => e ∈ f i) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨h j, fun hj => hj ▸ hi⟩
  simp [oddSet, this]

lemma oddSet_subset {κ : Type*} [Fintype κ] [Fintype ι] (f : κ → Finset ι) :
    oddSet f ⊆ univ.biUnion f := by
  intro e he
  have := (mem_filter.1 he).2
  obtain ⟨i, hi⟩ := card_pos.1 this.pos
  exact mem_biUnion.2 ⟨i, mem_univ _, (mem_filter.1 hi).2⟩

end Signs

/-- A vertex occurring in only one of the endpoint sets survives in the symmetric difference. -/
lemma two_mul_card_biUnion_le {V κ : Type*} [DecidableEq V] [Fintype V] [Fintype κ]
    (f : κ → Finset (Sym2 V)) :
    2 * (univ.biUnion (fun i => verts (f i))).card
      ≤ (∑ i, (verts (f i)).card) + (verts (oddSet f)).card := by
  classical
  have hsum : ∑ i, (verts (f i)).card
      = ∑ v ∈ univ.biUnion (fun i => verts (f i)),
          (univ.filter (fun i => v ∈ verts (f i))).card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset κ)) (t := univ.biUnion (fun i => verts (f i)))
      (fun i v => v ∈ verts (f i))
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h
    congr 1
    ext v
    simp only [bipartiteAbove, mem_filter, mem_biUnion, mem_univ, true_and]
    exact ⟨fun hv => ⟨⟨i, hv⟩, hv⟩, fun hv => hv.2⟩
  have hodd : (verts (oddSet f)).card = ∑ v ∈ univ.biUnion (fun i => verts (f i)),
      if v ∈ verts (oddSet f) then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2]
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_verts.1 hv
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 (oddSet_subset f he)
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_verts.2 ⟨e, hi, hve⟩⟩
  rw [hsum, hodd, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨i, _, hi⟩ := mem_biUnion.1 hv
  have hpos : 0 < (univ.filter (fun i => v ∈ verts (f i))).card :=
    card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  rcases (Nat.succ_le_of_lt hpos).eq_or_lt with h1 | h1
  · obtain ⟨j, hj⟩ := card_eq_one.1 h1.symm
    have hjv : v ∈ verts (f j) := by
      have : j ∈ univ.filter (fun i => v ∈ verts (f i)) := by rw [hj]; exact mem_singleton_self _
      exact (mem_filter.1 this).2
    obtain ⟨e, he, hve⟩ := mem_verts.1 hjv
    have : v ∈ verts (oddSet f) := by
      refine mem_verts.2 ⟨e, mem_oddSet_of_unique he (fun k hk => ?_), hve⟩
      have : k ∈ univ.filter (fun i => v ∈ verts (f i)) :=
        mem_filter.2 ⟨mem_univ _, mem_verts.2 ⟨e, hk, hve⟩⟩
      rwa [hj, mem_singleton] at this
    rw [ite_eq_left this]; omega
  · omega

/-- A symmetric matrix whose rows are small in a weighted sup norm has a small quadratic form. -/
lemma schur_test {I : Type*} [Fintype I] (M : I → I → ℝ) (w : I → ℝ) (lam : ℝ)
    (hM : ∀ a b, M a b = M b a) (hw : ∀ a, 0 < w a)
    (hrow : ∀ a, ∑ b, |M a b| * w b ≤ lam * w a) (z : I → ℝ) :
    |∑ a, ∑ b, z a * M a b * z b| ≤ lam * ∑ a, z a ^ 2 := by
  have hterm : ∀ a b, |z a * M a b * z b|
      ≤ (z a ^ 2 * (|M a b| * w b / w a) + z b ^ 2 * (|M b a| * w a / w b)) / 2 := by
    intro a b
    have ha := hw a
    have hb := hw b
    have h : |z a| * |z b| ≤ (z a ^ 2 * (w b / w a) + z b ^ 2 * (w a / w b)) / 2 := by
      have key : 0 ≤ (|z a| * w b - |z b| * w a) ^ 2 / (w a * w b) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have : (|z a| * w b - |z b| * w a) ^ 2 / (w a * w b)
          = z a ^ 2 * (w b / w a) + z b ^ 2 * (w a / w b) - 2 * (|z a| * |z b|) := by
        rw [← sq_abs (z a), ← sq_abs (z b)]
        field_simp
        ring
      linarith
    rw [abs_mul, abs_mul, hM b a]
    calc |z a| * |M a b| * |z b| = |M a b| * (|z a| * |z b|) := by ring
      _ ≤ |M a b| * ((z a ^ 2 * (w b / w a) + z b ^ 2 * (w a / w b)) / 2) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  have hS : ∑ a, ∑ b, z a ^ 2 * (|M a b| * w b / w a) ≤ lam * ∑ a, z a ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sum, ← sum_div, mul_comm lam]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [div_le_iff₀ (hw a)]
    exact hrow a
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun b _ => hterm a b)).trans ?_
  have hswap : ∑ a, ∑ b, z b ^ 2 * (|M b a| * w a / w b)
      = ∑ a, ∑ b, z a ^ 2 * (|M a b| * w b / w a) := sum_comm
  simp_rw [← sum_div, sum_add_distrib]
  rw [hswap]
  linarith

/-- Finite dimensional Hahn–Banach: a functional bounded by `c` times the `L¹(P)` norm on a
subspace is given there by a density bounded by `c`. -/
lemma exists_density {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (c : ℝ)
    (hc : 0 ≤ c) (U : Submodule ℝ (Ω → ℝ)) (Λ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hΛ : ∀ f ∈ U, Λ f ≤ c * ∑ ω, P ω * |f ω|) :
    ∃ r : Ω → ℝ, (∀ ω, |r ω| ≤ c) ∧ ∀ f ∈ U, ∑ ω, P ω * r ω * f ω = Λ f := by
  classical
  let N : (Ω → ℝ) → ℝ := fun f => c * ∑ ω, P ω * |f ω|
  have hsmul : ∀ a : ℝ, 0 < a → ∀ f, N (a • f) = a * N f := by
    intro a ha f
    simp only [N, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha, mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  have hadd : ∀ f g, N (f + g) ≤ N f + N g := by
    intro f g
    simp only [N, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => ?_) hc
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hP ω)
  obtain ⟨g, hg, hgN⟩ := exists_extension_of_le_sublinear ⟨U, Λ.domRestrict U⟩ N hsmul hadd
    (fun f => hΛ f f.2)
  have hone : ∀ ω, |g (Pi.single ω 1)| ≤ c * P ω := by
    intro ω
    have hN : N (Pi.single ω 1) = c * P ω := by
      simp only [N]
      rw [sum_eq_single ω (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have hN' : N (-Pi.single ω 1) = c * P ω := by
      rw [← hN]; simp [N]
    refine abs_le.2 ⟨?_, hN ▸ hgN _⟩
    have := hgN (-Pi.single ω 1)
    rw [map_neg, hN'] at this
    linarith
  have hr : ∀ ω, P ω * (g (Pi.single ω 1) / P ω) = g (Pi.single ω 1) := by
    intro ω
    rcases eq_or_ne (P ω) 0 with h | h
    · have := hone ω
      rw [h, mul_zero] at this
      rw [h, zero_mul]
      exact (abs_nonpos_iff.1 this).symm
    · field_simp
  refine ⟨fun ω => g (Pi.single ω 1) / P ω, fun ω => ?_, fun f hf => ?_⟩
  · rw [abs_div, abs_of_nonneg (hP ω)]
    rcases (hP ω).eq_or_lt with h | h
    · rw [← h, div_zero]; exact hc
    · rw [div_le_iff₀ h]; exact hone ω
  · have h1 : g f = Λ f := hg ⟨f, hf⟩
    rw [← h1]
    conv_rhs => rw [pi_eq_sum_univ' f]
    rw [map_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [map_smul, smul_eq_mul, hr, mul_comm]

end KVWXColorability
