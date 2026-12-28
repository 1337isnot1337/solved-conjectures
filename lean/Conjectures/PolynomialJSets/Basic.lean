import Mathlib.Combinatorics.Hindman
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tools for polynomial J-sets

* `hindman_blocks`: the finite unions theorem, for ordered blocks, derived from Mathlib's theorem on
  finite products in a semigroup;
* `persistence`: a polynomial that vanishes at all finite sums of a tail of a sequence of vectors
  vanishes on the stable span of the tails (Lemma 2 of `PROOF.md`);
* `exists_greedy`: a sequence may be chosen one term at a time.
-/

namespace PolynomialJSets

/-! ### Finite unions -/

/-- Finite sets of natural numbers, with an extra value for an undefined product. -/
inductive Blk : Type
  | bot : Blk
  | of : Finset ℕ → Blk

namespace Blk

/-- `s` comes before `t`, and both are nonempty. -/
def Before (s t : Finset ℕ) : Prop := s.Nonempty ∧ t.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ t, x < y

open Classical in
/-- The union of two consecutive blocks. -/
noncomputable def mul : Blk → Blk → Blk
  | of s, of t => if Before s t then of (s ∪ t) else bot
  | _, _ => bot

theorem before_union_left {s t r : Finset ℕ} (h : Before s t) :
    Before (s ∪ t) r ↔ Before t r := by
  constructor
  · rintro ⟨-, h2, h3⟩
    exact ⟨h.2.1, h2, fun x hx y hy => h3 x (Finset.mem_union_right _ hx) y hy⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1.mono Finset.subset_union_right, h2, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨z, hz⟩ := h1
      exact (h.2.2 x hx z hz).trans (h3 z hz y hy)
    · exact h3 x hx y hy

theorem before_union_right {s t r : Finset ℕ} (h : Before t r) :
    Before s (t ∪ r) ↔ Before s t := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h.1, fun x hx y hy => h3 x hx y (Finset.mem_union_left _ hy)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2.mono Finset.subset_union_left, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · exact h3 x hx y hy
    · obtain ⟨z, hz⟩ := h2
      exact (h3 x hx z hz).trans (h.2.2 z hz y hy)

noncomputable instance : Semigroup Blk where
  mul := mul
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    rcases a with _ | s <;> rcases b with _ | t <;> rcases c with _ | r <;> try rfl
    · by_cases h : Before s t <;> simp [mul, h]
    · by_cases h1 : Before s t <;> by_cases h2 : Before t r <;>
        simp [mul, h1, h2, before_union_left, before_union_right, Finset.union_assoc]

theorem mul_eq_of {s t u : Finset ℕ} (h : of s * of t = of u) :
    Before s t ∧ u = s ∪ t := by
  change mul (of s) (of t) = of u at h
  by_cases h1 : Before s t
  · simp only [mul, h1, ite_true] at h
    exact ⟨h1, (Blk.of.inj h).symm⟩
  · simp [mul, h1] at h

theorem fp_singletons (a : Stream' Blk) (m : Blk) (h : Hindman.FP a m) :
    ∀ k, (∀ i, a.get i = Blk.of {k + i}) →
      ∃ s : Finset ℕ, m = Blk.of s ∧ s.Nonempty ∧ ∀ x ∈ s, k ≤ x := by
  induction h with
  | head a =>
    intro k hk
    exact ⟨{k}, hk 0, by simp, by simp⟩
  | of_tail a m _ ih =>
    intro k hk
    obtain ⟨s, h1, h2, h3⟩ := ih (k + 1) (fun i => by
      rw [Stream'.get_tail, hk]; congr 2; omega)
    exact ⟨s, h1, h2, fun x hx => by have := h3 x hx; omega⟩
  | cons a m _ ih =>
    intro k hk
    obtain ⟨s, h1, h2, h3⟩ := ih (k + 1) (fun i => by
      rw [Stream'.get_tail, hk]; congr 2; omega)
    have hb : Before {k} s := ⟨by simp, h2, by
      intro x hx y hy
      have := h3 y hy
      rw [Finset.mem_singleton] at hx
      omega⟩
    refine ⟨{k} ∪ s, ?_, by simp, ?_⟩
    · have h0 : a.head = Blk.of {k} := hk 0
      rw [h0, h1]
      change mul _ _ = _
      simp [mul, hb]
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · simp_all
      · have := h3 x hx; omega

end Blk

/-- The **finite unions theorem**: a finite coloring of the nonempty finite sets of natural numbers
is constant on all finite unions of some infinite sequence of successive nonempty blocks. -/
theorem hindman_blocks {κ : Type*} [Finite κ] (c : Finset ℕ → κ) :
    ∃ B : ℕ → Finset ℕ, (∀ i, (B i).Nonempty) ∧ (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) ∧
      ∃ k, ∀ H : Finset ℕ, H.Nonempty → c (H.biUnion B) = k := by
  classical
  let cls : κ → Set Blk := fun k => {m | ∃ s : Finset ℕ, m = Blk.of s ∧ s.Nonempty ∧ c s = k}
  obtain ⟨C, ⟨k, rfl⟩, b, hb⟩ := Hindman.FP_partition_regular
    (fun i => (Blk.of {0 + i})) (Set.range cls) (Set.finite_range _) (by
      intro m hm
      obtain ⟨s, h1, h2, -⟩ := Blk.fp_singletons _ m hm 0 (fun i => rfl)
      exact ⟨cls (c s), ⟨_, rfl⟩, s, h1, h2, rfl⟩)
  have h1 : ∀ i, ∃ s : Finset ℕ, b.get i = Blk.of s ∧ s.Nonempty ∧ c s = k :=
    fun i => hb _ (Hindman.FP.singleton b i)
  choose B hB1 hB2 hB3 using h1
  refine ⟨B, hB2, ?_, k, ?_⟩
  · intro i j hij
    obtain ⟨s, hs, -⟩ := hb _ (Hindman.FP.mul_two b i j hij)
    rw [hB1, hB1] at hs
    exact (Blk.mul_eq_of hs).1.2.2
  · have key : ∀ H : Finset ℕ, H.Nonempty → ∀ k, (∀ x ∈ H, k ≤ x) →
        Hindman.FP (b.drop k) (Blk.of (H.biUnion B)) := by
      intro H
      induction H using Finset.induction_on_min with
      | empty => intro h; simp at h
      | insert a s ha ih =>
        intro _ k hk
        have hka : k ≤ a := hk a (Finset.mem_insert_self _ _)
        have hdrop : ∀ m, Hindman.FP (b.drop a) m → Hindman.FP (b.drop k) m := by
          intro m hm
          apply Hindman.FP_drop_subset_FP (b.drop k) (a - k)
          rw [Stream'.drop_drop, Nat.add_sub_cancel' hka]
          exact hm
        have hhead : (b.drop a).head = Blk.of (B a) := by
          rw [Stream'.head_drop, hB1]
        apply hdrop
        rcases s.eq_empty_or_nonempty with rfl | hs
        · have := Hindman.FP.head (b.drop a)
          rw [hhead] at this
          simpa using this
        · have h2 := ih hs (a + 1) (fun x hx => ha x hx)
          have h3 := Hindman.FP.cons (b.drop a) (Blk.of (s.biUnion B)) (by
            rw [Stream'.tail_drop']; exact h2)
          obtain ⟨u, hu, -⟩ := hb _ (Hindman.FP_drop_subset_FP b a h3)
          have h4 := hu
          rw [hhead] at h4 h3
          rw [← hhead, hu, (Blk.mul_eq_of h4).2, ← Finset.biUnion_insert] at h3
          exact h3
    intro H hH
    obtain ⟨s, hs, -, h⟩ := hb _ (Hindman.FP_drop_subset_FP b 0 (key H hH 0 (by simp)))
    rw [← h, Blk.of.inj hs]

theorem sum_blocks {M : Type*} [AddCommMonoid M] {B : ℕ → Finset ℕ}
    (hB : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) (f : ℕ → M) (H : Finset ℕ) :
    ∑ h ∈ H.biUnion B, f h = ∑ i ∈ H, ∑ h ∈ B i, f h := by
  apply Finset.sum_biUnion
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h | h
  · exact lt_irrefl _ (hB i j h x hx x hy)
  · exact lt_irrefl _ (hB j i h x hy x hx)

/-! ### Translating polynomials -/

section Shift

variable {σ R : Type*} [CommRing R]

open MvPolynomial

/-- The polynomial `F(X + v)`. -/
noncomputable def shift (v : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval (fun i => X i + C (v i))

theorem eval_shift (v w : σ → R) (F : MvPolynomial σ R) :
    eval w (shift v F) = eval (w + v) F := by
  have : (eval w).comp (shift v).toRingHom = eval (w + v) := by
    ext i <;> simp [shift]
  exact congrArg (fun g => g F) this

theorem eval_uni (w : σ → R) (i : σ) (P : Polynomial R) :
    eval w (Polynomial.aeval (X i : MvPolynomial σ R) P) = P.eval (w i) := by
  induction P using Polynomial.induction_on' with
  | add p r hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

/-- A polynomial restricted to a line is a polynomial in one variable. -/
theorem exists_line (w u : σ → R) (F : MvPolynomial σ R) :
    ∃ p : Polynomial R, ∀ s, p.eval s = eval (w + s • u) F := by
  refine ⟨aeval (fun i => Polynomial.C (w i) + Polynomial.C (u i) * Polynomial.X) F, fun s => ?_⟩
  have : (Polynomial.evalRingHom s).comp (aeval (R := R)
      (fun i => Polynomial.C (w i) + Polynomial.C (u i) * Polynomial.X)).toRingHom =
      eval (w + s • u) := by
    ext i
    · simp
    · simp; ring
  exact congrArg (fun g => g F) this

theorem shift_monomial_sub (v : σ → R) (s : σ →₀ ℕ) :
    (s.sum fun _ e => e) = 0 ∧ shift v (monomial s 1) - monomial s 1 = 0 ∨
      0 < (s.sum fun _ e => e) ∧
        (shift v (monomial s 1) - monomial s 1).totalDegree + 1 ≤ s.sum fun _ e => e := by
  classical
  have hdeg : ∀ s : σ →₀ ℕ, (monomial s (1 : R)).totalDegree ≤ s.sum fun _ e => e :=
    fun s => totalDegree_monomial_le _ _
  induction s using Finsupp.induction_linear with
  | zero => left; simp
  | add s t hs ht =>
    have e : shift v (monomial (s + t) (1 : R)) - monomial (s + t) 1 =
        (shift v (monomial s 1) - monomial s 1) * (shift v (monomial t 1) - monomial t 1) +
        (shift v (monomial s 1) - monomial s 1) * monomial t 1 +
        monomial s 1 * (shift v (monomial t 1) - monomial t 1) := by
      rw [show monomial (s + t) (1 : R) = monomial s 1 * monomial t 1 by
        rw [monomial_mul_monomial, one_mul], map_mul]
      ring
    have hst : ((s + t).sum fun _ e => e) = (s.sum fun _ e => e) + t.sum fun _ e => e :=
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [e, hst]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; exact ⟨by omega, by rw [h2, h4]; ring⟩
    · right
      refine ⟨by omega, ?_⟩
      rw [h2]
      simp only [zero_mul, zero_add]
      have := totalDegree_mul (monomial s (1 : R)) (shift v (monomial t 1) - monomial t 1)
      have := hdeg s
      omega
    · right
      refine ⟨by omega, ?_⟩
      rw [h4]
      simp only [mul_zero, zero_add, add_zero]
      have := totalDegree_mul (shift v (monomial s 1) - monomial s 1) (monomial t (1 : R))
      have := hdeg t
      omega
    · right
      refine ⟨by omega, ?_⟩
      have a1 := totalDegree_mul (shift v (monomial s 1) - monomial s 1) (monomial t (1 : R))
      have a2 := totalDegree_mul (monomial s (1 : R)) (shift v (monomial t 1) - monomial t 1)
      have a3 := totalDegree_mul (shift v (monomial s 1) - monomial s 1)
        (shift v (monomial t 1) - monomial t 1)
      have a4 := hdeg t
      have a5 := hdeg s
      have a6 := totalDegree_add ((shift v (monomial s 1) - monomial s 1) *
        (shift v (monomial t 1) - monomial t 1) +
        (shift v (monomial s 1) - monomial s 1) * monomial t 1)
        (monomial s 1 * (shift v (monomial t 1) - monomial t 1))
      have a7 := totalDegree_add ((shift v (monomial s 1) - monomial s 1) *
        (shift v (monomial t 1) - monomial t 1))
        ((shift v (monomial s 1) - monomial s 1) * monomial t 1)
      omega
  | single i n =>
    induction n with
    | zero => left; simp
    | succ n ih =>
      right
      rw [Finsupp.sum_single_index rfl]
      refine ⟨by omega, ?_⟩
      have e : shift v (monomial (Finsupp.single i (n + 1)) (1 : R)) -
          monomial (Finsupp.single i (n + 1)) 1 =
          (shift v (monomial (Finsupp.single i n) 1) - monomial (Finsupp.single i n) 1) * X i +
          C (v i) * (shift v (monomial (Finsupp.single i n) 1) - monomial (Finsupp.single i n) 1) +
          C (v i) * monomial (Finsupp.single i n) 1 := by
        rw [Finsupp.single_add, show monomial (Finsupp.single i n + Finsupp.single i 1) (1 : R) =
          monomial (Finsupp.single i n) 1 * X i by rw [X, monomial_mul_monomial, one_mul], map_mul]
        have : shift v (X i : MvPolynomial σ R) = X i + C (v i) := by simp [shift]
        rw [this]
        ring
      have a4 := hdeg (Finsupp.single i n)
      rw [Finsupp.sum_single_index rfl] at a4 ih
      rw [e]
      set δ := shift v (monomial (Finsupp.single i n) (1 : R)) - monomial (Finsupp.single i n) 1
      have hX : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
        have := hdeg (Finsupp.single i 1)
        rwa [Finsupp.sum_single_index rfl] at this
      have a1 := totalDegree_mul δ (X i)
      have a2 := totalDegree_mul (C (v i)) δ
      have a3 := totalDegree_mul (C (v i)) (monomial (Finsupp.single i n) (1 : R))
      rw [totalDegree_C] at a2 a3
      have a6 := totalDegree_add (δ * X i + C (v i) * δ) (C (v i) * monomial (Finsupp.single i n) 1)
      have a7 := totalDegree_add (δ * X i) (C (v i) * δ)
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at a6 ⊢
        simp only [zero_mul, mul_zero, zero_add] at a6 ⊢
        omega
      · omega

/-- Translation changes a polynomial by one of smaller degree. -/
theorem totalDegree_shift_sub (v : σ → R) (F : MvPolynomial σ R) (h : 0 < F.totalDegree) :
    (shift v F - F).totalDegree < F.totalDegree := by
  classical
  have e : shift v F - F =
      ∑ s ∈ F.support, C (F.coeff s) * (shift v (monomial s 1) - monomial s 1) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show monomial s (F.coeff s) = C (F.coeff s) * monomial s 1 by rw [C_mul_monomial, mul_one],
      map_mul, mul_sub]
    congr 2
    simp [shift]
  rw [e]
  refine lt_of_le_of_lt (totalDegree_finsetSum_le (d := F.totalDegree - 1) fun s hs => ?_) (by omega)
  have h1 := le_totalDegree hs
  have h2 := totalDegree_mul (C (F.coeff s)) (shift v (monomial s (1 : R)) - monomial s 1)
  rw [totalDegree_C] at h2
  rcases shift_monomial_sub v s with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h4]; simp
  · omega

end Shift

/-! ### The stable span -/

section Persistence

open MvPolynomial

variable {σ K : Type*} [Field K] [CharZero K]

theorem vanish_on_span (v : ℕ → σ → K) (W : Submodule K (σ → K))
    (hW : ∀ n, Submodule.span K (v '' Set.Ici n) = W) :
    ∀ d : ℕ, ∀ F : MvPolynomial σ K, F.totalDegree ≤ d → ∀ n0,
      (∀ H : Finset ℕ, H.Nonempty → (∀ h ∈ H, n0 ≤ h) → eval (∑ h ∈ H, v h) F = 0) →
      ∀ w ∈ W, eval w F = 0 := by
  intro d
  induction d with
  | zero =>
    intro F hF n0 h w _
    have := h {n0} (by simp) (by simp)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hF)] at this ⊢
    simpa using this
  | succ d ih =>
    intro F hF n0 h w hw
    have hmem : ∀ n, v n ∈ W := fun n => by
      rw [← hW n]; exact Submodule.subset_span ⟨n, Set.mem_Ici.2 le_rfl, rfl⟩
    have h1 : ∀ m, n0 ≤ m → ∀ w ∈ W, eval (w + v m) F = eval w F := by
      intro m hm w hw
      by_cases hd : F.totalDegree = 0
      · rw [totalDegree_eq_zero_iff_eq_C.1 hd]; simp
      have h2 := ih (shift (v m) F - F)
        (by have := totalDegree_shift_sub (v m) F (Nat.pos_of_ne_zero hd); omega) (m + 1) (by
          intro H hH hHm
          have hmH : m ∉ H := fun hh => by have := hHm m hh; omega
          rw [map_sub, eval_shift, h H hH (fun x hx => by have := hHm x hx; omega), sub_zero,
            add_comm, ← Finset.sum_insert hmH]
          exact h _ (by simp) (by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hm
            · have := hHm x hx; omega)) w hw
      rw [map_sub, eval_shift] at h2
      exact sub_eq_zero.1 h2
    have h2 : ∀ m, n0 ≤ m → ∀ s : K, ∀ w ∈ W, eval (w + s • v m) F = eval w F := by
      intro m hm s w hw
      obtain ⟨q, hq⟩ := exists_line w (v m) F
      let p : Polynomial K := q - Polynomial.C (eval w F)
      have hp : ∀ s, p.eval s = eval (w + s • v m) F - eval w F := by
        intro s
        rw [Polynomial.eval_sub, Polynomial.eval_C, hq]
      have hn : ∀ n : ℕ, eval (w + (n : K) • v m) F = eval w F := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc,
            h1 m hm _ (W.add_mem hw (W.smul_mem _ (hmem m))), ihn]
      have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
        ((Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono (by
          rintro _ ⟨n, rfl⟩
          simp [Polynomial.IsRoot, hp, hn]))
      have := hp s
      rw [hp0, Polynomial.eval_zero] at this
      exact (sub_eq_zero.1 this.symm)
    have h3 : ∀ u ∈ Submodule.span K (v '' Set.Ici n0), ∀ w ∈ W, eval (w + u) F = eval w F := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, hm, rfl⟩ := hx
        exact h1 m hm
      | zero => simp
      | add x y hx hy hx' hy' =>
        intro w hw
        rw [← add_assoc, hy' _ (W.add_mem hw (hW n0 ▸ hx)), hx' w hw]
      | smul a x hx hx' =>
        intro w hw
        rw [hW n0] at hx
        -- the invariance group is closed under scalars by the previous step
        have : ∀ y ∈ Submodule.span K (v '' Set.Ici n0), ∀ a : K, ∀ w ∈ W,
            eval (w + a • y) F = eval w F := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨m, hm, rfl⟩ := hx
            exact h2 m hm
          | zero => simp
          | add x y hx hy hx' hy' =>
            intro a w hw
            rw [smul_add, ← add_assoc,
              hy' _ _ (W.add_mem hw (W.smul_mem _ (hW n0 ▸ hx))), hx' _ w hw]
          | smul b x hx hx' =>
            intro a w hw
            rw [smul_smul]; exact hx' _ w hw
        exact this x (by rw [hW n0]; exact hx) a w hw
    have h4 := h3 (v n0 - w) (by rw [hW n0]; exact W.sub_mem (hmem n0) hw) w hw
    rw [add_sub_cancel] at h4
    rw [← h4]
    simpa using h {n0} (by simp) (by simp)

/-- **Lemma 2 of `PROOF.md`.** From some index on, the vectors `v n` lie in one subspace `W`, and any
polynomial vanishing at all finite sums of distinct terms of some tail vanishes on `W`. -/
theorem persistence [Finite σ] (v : ℕ → σ → K) :
    ∃ (W : Submodule K (σ → K)) (N : ℕ), (∀ n, N ≤ n → v n ∈ W) ∧
      ∀ (F : MvPolynomial σ K) (n0 : ℕ),
        (∀ H : Finset ℕ, H.Nonempty → (∀ h ∈ H, n0 ≤ h) → eval (∑ h ∈ H, v h) F = 0) →
        ∀ w ∈ W, eval w F = 0 := by
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes
    (⟨fun n => OrderDual.toDual (Submodule.span K (v '' Set.Ici n)), fun a b hab =>
      OrderDual.toDual_le_toDual.2 (Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.2 hab)))⟩ :
      ℕ →o (Submodule K (σ → K))ᵒᵈ)
  have hN' : ∀ n, N ≤ n → Submodule.span K (v '' Set.Ici n) = Submodule.span K (v '' Set.Ici N) :=
    fun n hn => (OrderDual.toDual.injective (hN n hn)).symm
  refine ⟨Submodule.span K (v '' Set.Ici N), N, fun n hn => Submodule.subset_span ⟨n, hn, rfl⟩, ?_⟩
  intro F n0 h
  refine vanish_on_span (fun n => v (N + n)) _ ?_ _ F le_rfl n0 ?_
  · intro n
    rw [← hN' (N + n) (by omega)]
    congr 1
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨N + m, Set.mem_Ici.2 (by have := Set.mem_Ici.1 hm; omega), rfl⟩
    · rintro ⟨m, hm, rfl⟩
      have := Set.mem_Ici.1 hm
      exact ⟨m - N, Set.mem_Ici.2 (by omega), by simp only; congr 1; omega⟩
  · intro H hH hHn
    have := h (H.map (addLeftEmbedding N)) (by simpa using hH) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      have := hHn y hy
      simp only [addLeftEmbedding_apply]; omega)
    simpa [Finset.sum_map] using this

/-- Finitely many polynomials that do not vanish on `W` are nonzero at a common point of `W`. -/
theorem exists_common_ne (W : Submodule K (σ → K)) {γ : Type*} (F : γ → MvPolynomial σ K)
    (h : ∀ g, ∃ w ∈ W, eval w (F g) ≠ 0) (S : Finset γ) :
    ∃ w ∈ W, ∀ g ∈ S, eval w (F g) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | insert a S _ ih =>
    obtain ⟨w, hw, h1⟩ := ih
    obtain ⟨u, hu, h2⟩ := h a
    choose p hp using fun g => exists_line w (u - w) (F g)
    have hne : p a * ∏ g ∈ S, p g ≠ 0 := by
      refine mul_ne_zero (fun h0 => h2 ?_) (Finset.prod_ne_zero_iff.2 fun g hg h0 => h1 g hg ?_)
      · have := hp a 1
        rw [h0, Polynomial.eval_zero, one_smul, add_sub_cancel] at this
        exact this.symm
      · have := hp g 0
        rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
        exact this.symm
    obtain ⟨s, hs⟩ : ∃ s, (p a * ∏ g ∈ S, p g).eval s ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Polynomial.funext fun s => by rw [hall s, Polynomial.eval_zero])
    rw [Polynomial.eval_mul, Polynomial.eval_prod] at hs
    refine ⟨w + s • (u - w), W.add_mem hw (W.smul_mem _ (W.sub_mem hu hw)), fun g hg => ?_⟩
    rw [← hp]
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact left_ne_zero_of_mul hs
    · exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hs) g hg

omit [CharZero K] in
/-- Two coordinates are either separated by a vector of `W` or proportional on `W`. -/
theorem separated_or_proportional (W : Submodule K (σ → K)) (i j : σ) :
    (∃ w ∈ W, w i = 1 ∧ w j = 0) ∨ ∃ a : K, ∀ w ∈ W, w i = a * w j := by
  by_cases h : ∃ w ∈ W, w i ≠ 0 ∧ w j = 0
  · obtain ⟨w, hw, h1, h2⟩ := h
    exact Or.inl ⟨(w i)⁻¹ • w, W.smul_mem _ hw, by simp [h1], by simp [h2]⟩
  · right
    have h' : ∀ w ∈ W, w j = 0 → w i = 0 := fun w hw hj => by
      by_contra hi
      exact h ⟨w, hw, hi, hj⟩
    by_cases h2 : ∃ w0 ∈ W, w0 j ≠ 0
    · obtain ⟨w0, hw0, h3⟩ := h2
      refine ⟨w0 i / w0 j, fun w hw => ?_⟩
      have := h' (w - (w j / w0 j) • w0) (W.sub_mem hw (W.smul_mem _ hw0)) (by simp [h3])
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      field_simp at this ⊢
      linear_combination this
    · refine ⟨0, fun w hw => ?_⟩
      rw [zero_mul]
      exact h' w hw (by by_contra h3; exact h2 ⟨w, hw, h3⟩)

end Persistence

/-! ### Choosing sequences term by term -/

/-- A sequence can be chosen one term at a time if each requirement on a term depends only on the
earlier terms and can be met whatever those are. -/
theorem exists_greedy {α : Type*} [Nonempty α] (P : ℕ → (ℕ → α) → α → Prop)
    (hloc : ∀ n g g', (∀ m < n, g m = g' m) → ∀ x, P n g x → P n g' x)
    (h : ∀ n g, ∃ x, P n g x) : ∃ g : ℕ → α, ∀ n, P n g (g n) := by
  classical
  choose F hF using h
  let d : α := Classical.arbitrary α
  let g : ℕ → α := fun n => Nat.strongRecOn n fun n ih =>
    F n (fun m => if hm : m < n then ih m hm else d)
  have hg : ∀ n, g n = F n (fun m => if m < n then g m else d) := by
    intro n
    simp only [g]
    rw [Nat.strongRecOn_eq]
    congr 1
  refine ⟨g, fun n => ?_⟩
  refine hloc n (fun m => if m < n then g m else d) g (fun m hm => by simp [hm]) _ ?_
  rw [hg n]
  exact hF n (fun m => if m < n then g m else d)

end PolynomialJSets
