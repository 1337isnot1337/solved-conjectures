import Conjectures.PolynomialJSets.Forms
import Conjectures.PolynomialJSets.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Ring.Int.Parity

/-!
# A polynomial J-set that splits into two J-sets failing the polynomial condition

This module formalizes `PROOF.md`. `exists_good` is Section 4 of that proof: among the values of any
`J_p` test some nonempty finite `H` gives a set with a two-coloring in which the first two points of
every triple `b, b + t, b + t ^ 2` with `t ∈ E` get different colors.
-/

namespace PolynomialJSets

open Polynomial

/-- The value at the label `i` of a test for the index set `H`. -/
def val {ι : Type*} (P : ι → ℤ[X]) (x : ι → ℕ → ℤ) (H : Finset ℕ) (i : ι) : ℤ :=
  (P i).eval (∑ h ∈ H, x i h)

/-- The rational version of a test polynomial. -/
noncomputable def ratPoly (P : ℤ[X]) : ℚ[X] := P.map (Int.castRingHom ℚ)

theorem ratPoly_eval (P : ℤ[X]) (z : ℤ) : (ratPoly P).eval (z : ℚ) = ((P.eval z : ℤ) : ℚ) := by
  rw [ratPoly, eval_intCast_map]; simp

theorem ratPoly_eval_zero {P : ℤ[X]} (h : P.eval 0 = 0) : (ratPoly P).eval 0 = 0 := by
  have := ratPoly_eval P 0
  rw [h] at this
  simpa using this

/-- The data of a test after passing to blocks on whose finite unions a given finite coloring is
constant: successive blocks `B`, block sums `y`, a space `W` and an index `N` as in `persistence`. -/
theorem exists_reblocking {ι κ : Type*} [Finite ι] [Finite κ] (x : ι → ℕ → ℤ)
    (hx : ∀ i n, 0 < x i n) (c : Finset ℕ → κ) :
    ∃ (B : ℕ → Finset ℕ) (y : ι → ℕ → ℤ) (W : Submodule ℚ (ι → ℚ)) (N : ℕ) (k : κ),
      (∀ H : Finset ℕ, H.Nonempty → (H.biUnion B).Nonempty ∧ c (H.biUnion B) = k) ∧
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y) ∧
      (∀ i n, 0 < y i n) ∧
      (∀ H i, ∑ h ∈ H.biUnion B, x i h = ∑ n ∈ H, y i n) ∧
      (∀ H : Finset ℕ, (∀ h ∈ H, N ≤ h) → (fun i => ((∑ n ∈ H, y i n : ℤ) : ℚ)) ∈ W) ∧
      ∀ (F : MvPolynomial ι ℚ) (n0 : ℕ),
        (∀ H : Finset ℕ, H.Nonempty → (∀ h ∈ H, n0 ≤ h) →
          MvPolynomial.eval (fun i => ((∑ n ∈ H, y i n : ℤ) : ℚ)) F = 0) →
        ∀ w ∈ W, MvPolynomial.eval w F = 0 := by
  classical
  obtain ⟨B, hB1, hB2, k, hk⟩ := hindman_blocks c
  let y : ι → ℕ → ℤ := fun i n => ∑ h ∈ B n, x i h
  obtain ⟨W, N, hW, hF⟩ := persistence (K := ℚ) (fun n i => (y i n : ℚ))
  have e : ∀ H : Finset ℕ, (fun i => ((∑ n ∈ H, y i n : ℤ) : ℚ)) =
      ∑ n ∈ H, fun i => (y i n : ℚ) := by
    intro H; funext i; simp
  refine ⟨B, y, W, N, k, fun H hH => ⟨?_, hk H hH⟩, hB2, fun i n => ?_, fun H i => ?_, fun H hH => ?_,
    fun F n0 h => ?_⟩
  · obtain ⟨n, hn⟩ := hH
    obtain ⟨m, hm⟩ := hB1 n
    exact ⟨m, Finset.mem_biUnion.2 ⟨n, hn, hm⟩⟩
  · exact Finset.sum_pos (fun h _ => hx i h) (hB1 n)
  · exact sum_blocks hB2 (x i) H
  · rw [e]
    exact W.sum_mem fun n hn => hW n (hH n hn)
  · refine hF F n0 fun H hH hHn => ?_
    rw [← e]
    exact h H hH hHn

theorem card_le_sum {y : ℕ → ℤ} (hy : ∀ n, 0 < y n) (H : Finset ℕ) :
    (H.card : ℤ) ≤ ∑ n ∈ H, y n := by
  rw [← nsmul_one, ← Finset.sum_const]
  exact Finset.sum_le_sum fun n _ => hy n

/-- Two polynomials in one positive integer form that both take values in `E` on the retained finite
sums are equal. -/
theorem unique_step {y : ℕ → ℤ} (hy : ∀ n, 0 < y n) (N0 : ℕ) (q r : ℚ[X]) (hq : q.eval 0 = 0)
    (hr : r.eval 0 = 0)
    (h : ∀ H : Finset ℕ, H.Nonempty → (∀ h ∈ H, N0 ≤ h) →
      (∃ s ∈ E, q.eval ((∑ n ∈ H, y n : ℤ) : ℚ) = s) ∧
      ∃ s ∈ E, r.eval ((∑ n ∈ H, y n : ℤ) : ℚ) = s) : q = r := by
  refine sparse_unique q r hq hr fun N => ?_
  let H := Finset.Ico N0 (N0 + N + 1)
  have hc := card_le_sum hy H
  have hcard : H.card = N + 1 := by simp [H]; omega
  refine ⟨(∑ n ∈ H, y n).toNat, by omega, ?_⟩
  have e : (((∑ n ∈ H, y n).toNat : ℕ) : ℚ) = ((∑ n ∈ H, y n : ℤ) : ℚ) := by
    have : (((∑ n ∈ H, y n).toNat : ℕ) : ℤ) = ∑ n ∈ H, y n := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) this
  rw [e]
  exact h H ⟨N0, by simp [H]⟩ fun h hh => (Finset.mem_Ico.1 hh).1

section Test

variable {ι : Type*} (P : ι → ℤ[X]) (x : ι → ℕ → ℤ)

/-- The labels `i, j, k` carry a triple `b, b + t, b + t ^ 2` at `H`. -/
def TripleAt (H : Finset ℕ) (i j k : ι) (t : ℕ) : Prop :=
  t ∈ E ∧ val P x H j = val P x H i + t ∧ val P x H k = val P x H i + (t : ℤ) ^ 2

/-- The colors used for index sets: which labels have equal values, and which carry triples. -/
def pattern (H : Finset ℕ) : (ι × ι → Prop) × (ι × ι × ι → Prop) :=
  (fun p => val P x H p.1 = val P x H p.2, fun p => ∃ t, TripleAt P x H p.1 p.2.1 p.2.2 t)

/-- **Section 4 of `PROOF.md`.** Some nonempty `H` gives a pattern with a coloring that separates the
first two points of every triple. -/
theorem exists_good [Finite ι] (hP : ∀ i, (P i).eval 0 = 0) (hx : ∀ i n, 0 < x i n) :
    ∃ H : Finset ℕ, H.Nonempty ∧ ∃ c : ℤ → Prop, ∀ i j k t, TripleAt P x H i j k t →
      ¬ (c (val P x H i) ↔ c (val P x H j)) := by
  classical
  obtain ⟨B, y, W, N, col, hB, -, hy, hsum, hW, hF⟩ := exists_reblocking x hx (pattern P x)
  let p : ι → ℚ[X] := fun i => ratPoly (P i)
  have hp0 : ∀ i, (p i).eval 0 = 0 := fun i => ratPoly_eval_zero (hP i)
  let w : Finset ℕ → ι → ℚ := fun H i => ((∑ n ∈ H, y i n : ℤ) : ℚ)
  have hval : ∀ H i, (p i).eval (w H i) = ((val P x (H.biUnion B) i : ℤ) : ℚ) := by
    intro H i
    rw [ratPoly_eval, val, hsum]
  let H0 : Finset ℕ := {N}
  have hH0 : H0.Nonempty := ⟨N, by simp [H0]⟩
  have hw0 : w H0 ∈ W := hW H0 (by simp [H0])
  have hne : ∀ i, ∃ w ∈ W, w i ≠ 0 := fun i => ⟨w H0, hw0, by
    have := hy i N
    simp only [w, H0, Finset.sum_singleton]
    exact_mod_cast this.ne'⟩
  have hcol : ∀ H H' : Finset ℕ, H.Nonempty → H'.Nonempty →
      pattern P x (H.biUnion B) = pattern P x (H'.biUnion B) := fun H H' h h' => by
    rw [(hB H h).2, (hB H' h').2]
  -- a triple at `H0` persists
  have persist : ∀ i j k t, TripleAt P x (H0.biUnion B) i j k t → ∀ H : Finset ℕ, H.Nonempty →
      ∃ t, TripleAt P x (H.biUnion B) i j k t := by
    intro i j k t h H hH
    have := congrArg (fun q => q.2 (i, j, k)) (hcol H0 H hH0 hH)
    exact (iff_of_eq this).1 ⟨t, h⟩
  have persistEq : ∀ i j, val P x (H0.biUnion B) i = val P x (H0.biUnion B) j →
      ∀ H : Finset ℕ, H.Nonempty → val P x (H.biUnion B) i = val P x (H.biUnion B) j := by
    intro i j h H hH
    have := congrArg (fun q => q.1 (i, j)) (hcol H0 H hH0 hH)
    exact (iff_of_eq this).1 h
  have ident : ∀ i j k t, TripleAt P x (H0.biUnion B) i j k t → ∀ w ∈ W, (p k).eval (w k) =
      (p i).eval (w i) + ((p j).eval (w j) - (p i).eval (w i)) ^ 2 := by
    intro i j k t h u hu
    have := hF (aeval (MvPolynomial.X k) (p k) - (aeval (MvPolynomial.X i) (p i) +
      (aeval (MvPolynomial.X j) (p j) - aeval (MvPolynomial.X i) (p i)) ^ 2)) 0 (by
        intro H hH _
        obtain ⟨t, -, h1, h2⟩ := persist i j k t h H hH
        simp only [map_sub, map_add, map_pow, eval_uni]
        have a1 := hval H i
        have a2 := hval H j
        have a3 := hval H k
        simp only [w] at a1 a2 a3
        rw [a1, a2, a3, h1, h2]
        push_cast; ring) u hu
    simp only [map_sub, map_add, map_pow, eval_uni] at this
    exact sub_eq_zero.1 this
  -- two triples sharing a nonzero value among their first two have the same step
  have uniq : ∀ i j k t i' j' k' t' m m', TripleAt P x (H0.biUnion B) i j k t →
      TripleAt P x (H0.biUnion B) i' j' k' t' → (m = i ∨ m = j) → (m' = i' ∨ m' = j') →
      val P x (H0.biUnion B) m = val P x (H0.biUnion B) m' → val P x (H0.biUnion B) m ≠ 0 →
      t = t' := by
    intro i j k t i' j' k' t' m m' h h' hm hm' hv hv0
    have pne : ∀ m, val P x (H0.biUnion B) m ≠ 0 → p m ≠ 0 := by
      intro m hm h0
      have := hval H0 m
      rw [h0, eval_zero] at this
      exact hm (by exact_mod_cast this.symm)
    have hpm := pne m hv0
    have hpm' := pne m' (hv ▸ hv0)
    obtain ⟨f, g, hf0, hg0, hfg⟩ := step_poly W p hp0 hne hm hpm (ident i j k t h)
    obtain ⟨f', g', hf0', hg0', hfg'⟩ := step_poly W p hp0 hne hm' hpm' (ident i' j' k' t' h')
    have heq : ∀ w ∈ W, (p m').eval (w m') = (p m).eval (w m) := by
      intro u hu
      have := hF (aeval (MvPolynomial.X m') (p m') - aeval (MvPolynomial.X m) (p m)) 0 (by
        intro H hH _
        simp only [map_sub, eval_uni]
        have a1 := hval H m
        have a2 := hval H m'
        simp only [w] at a1 a2
        rw [a1, a2, persistEq m m' hv H hH, sub_self]) u hu
      simp only [map_sub, eval_uni] at this
      exact sub_eq_zero.1 this
    obtain ⟨a, ha⟩ := proportional_of_eq W hpm' (hp0 m) heq
    have hstep : ∀ i j k, ∀ H, ∀ t, TripleAt P x (H.biUnion B) i j k t →
        (p j).eval (w H j) - (p i).eval (w H i) = t := by
      intro i j k H t h
      rw [hval, hval, h.2.1]; push_cast; ring
    have hqr : g - f = (g' - f').comp (C a * X) := by
      refine unique_step (hy m) N _ _ (by simp [hf0, hg0]) (by simp [eval_comp, hf0', hg0'])
        fun H hH hHN => ⟨?_, ?_⟩
      · obtain ⟨s, hs⟩ := persist i j k t h H hH
        refine ⟨s, hs.1, ?_⟩
        rw [← hstep i j k H s hs, eval_sub]
        rw [(hfg (w H) (hW H hHN)).1, (hfg (w H) (hW H hHN)).2]
      · obtain ⟨s, hs⟩ := persist i' j' k' t' h' H hH
        refine ⟨s, hs.1, ?_⟩
        rw [← hstep i' j' k' H s hs, eval_comp, eval_sub]
        rw [(hfg' (w H) (hW H hHN)).1, (hfg' (w H) (hW H hHN)).2, ha (w H) (hW H hHN)]
        simp [w]
    have e1 := hstep i j k H0 t h
    have e2 := hstep i' j' k' H0 t' h'
    rw [(hfg _ hw0).1, (hfg _ hw0).2, ← eval_sub, hqr] at e1
    rw [(hfg' _ hw0).1, (hfg' _ hw0).2, ha _ hw0] at e2
    rw [eval_comp, eval_mul, eval_C, eval_X, eval_sub, e2] at e1
    exact_mod_cast e1.symm
  -- the coloring by parity of the quotient by the step
  let T : ℤ → ℕ → Prop := fun v t => ∃ i j k, TripleAt P x (H0.biUnion B) i j k t ∧
    (v = val P x (H0.biUnion B) i ∨ v = val P x (H0.biUnion B) j)
  let c : ℤ → Prop := fun v => ∀ t, T v t → Even (v / t)
  have hc : ∀ v t, T v t → (c v ↔ Even (v / t)) := by
    intro v t hT
    refine ⟨fun h => h t hT, fun h t' hT' => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨i, j, k, h1, h2⟩ := hT
      obtain ⟨i', j', k', h1', h2'⟩ := hT'
      obtain ⟨m, hm, hvm⟩ : ∃ m, (m = i ∨ m = j) ∧ v = val P x (H0.biUnion B) m := by
        rcases h2 with h2 | h2
        exacts [⟨i, Or.inl rfl, h2⟩, ⟨j, Or.inr rfl, h2⟩]
      obtain ⟨m', hm', hvm'⟩ : ∃ m, (m = i' ∨ m = j') ∧ v = val P x (H0.biUnion B) m := by
        rcases h2' with h2 | h2
        exacts [⟨i', Or.inl rfl, h2⟩, ⟨j', Or.inr rfl, h2⟩]
      rw [← uniq i j k t i' j' k' t' m m' h1 h1' hm hm' (hvm ▸ hvm') (hvm ▸ hv)]
      exact h
  refine ⟨H0.biUnion B, (hB H0 hH0).1, c, fun i j k t h => ?_⟩
  rw [hc _ t ⟨i, j, k, h, Or.inl rfl⟩, hc _ t ⟨i, j, k, h, Or.inr rfl⟩, h.2.1]
  have ht : (t : ℤ) ≠ 0 := by exact_mod_cast (FSum_pos h.1).ne'
  rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self ht, Int.even_add_one]
  tauto

/-- For the ordinary J-set tests some `H` gives values without any triple. -/
theorem exists_free [Finite ι] (hx : ∀ i n, 0 < x i n) :
    ∃ H : Finset ℕ, H.Nonempty ∧ ∀ i j k t, ¬ TripleAt (fun _ => X) x H i j k t := by
  classical
  obtain ⟨B, y, W, N, col, hB, -, hy, hsum, hW, hF⟩ :=
    exists_reblocking x hx (pattern (fun _ : ι => (X : ℤ[X])) x)
  refine ⟨({N} : Finset ℕ).biUnion B, (hB {N} (by simp)).1, fun i j k t h => ?_⟩
  have ident : ∀ w ∈ W, w k = w i + (w j - w i) ^ 2 := by
    intro w hw
    have := hF (MvPolynomial.X k - (MvPolynomial.X i +
      (MvPolynomial.X j - MvPolynomial.X i) ^ 2)) 0 (by
        intro H hH _
        have e := congrArg (fun q => q.2 (i, j, k))
          ((hB {N} (by simp)).2.trans (hB H hH).2.symm)
        obtain ⟨s, -, h1, h2⟩ := (iff_of_eq e).1 ⟨t, h⟩
        simp only [val, eval_X, hsum] at h1 h2
        simp only [map_sub, map_add, map_pow, MvPolynomial.eval_X, h1, h2]
        push_cast; ring) w hw
    simp only [map_sub, map_add, map_pow, MvPolynomial.eval_X] at this
    exact sub_eq_zero.1 this
  have hw0 := hW {N} (by simp)
  have e1 := ident _ hw0
  have e2 := ident _ (W.smul_mem 2 hw0)
  simp only [Pi.smul_apply, smul_eq_mul] at e2
  rw [e1] at e2
  have h1 := h.2.1
  simp only [val, eval_X, hsum] at h1
  rw [h1] at e2
  have ht := FSum_pos h.1
  have : (0 : ℚ) < (t : ℚ) ^ 2 := by positivity
  push_cast at e2
  nlinarith

end Test

end PolynomialJSets
