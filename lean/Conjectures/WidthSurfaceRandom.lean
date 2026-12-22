import Conjectures.WidthSurfaceBernoulli
import Conjectures.WidthSurfaceChain
import Conjectures.WidthSurfaceMain
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A graph of large girth and given chromatic number

The deletion argument of Erdős, with explicit bounds on the order and on the maximum degree.
-/

namespace WidthSurface

open Finset SimpleGraph

open Classical in
/-- The labeled cycles of length `m` whose edges lie in `A`. -/
noncomputable def cyc (m n : ℕ) (A : Finset (Sym2 (Fin n))) : Finset (Fin m ↪ Fin n) :=
  {f | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}

open Classical in
/-- One vertex from each cycle: at most half as many vertices as labeled cycles. -/
theorem transversal {m n : ℕ} (hm : 3 ≤ m) (A : Finset (Sym2 (Fin n))) :
    ∃ U : Finset (Fin n), 2 * #U ≤ #(cyc m n A) ∧ ∀ q : ℕ → Fin n, q m = q 0 →
      (∀ i < m, (edgeSampleGraph A).Adj (q i) (q (i + 1))) →
      (∀ i < m, ∀ j < m, q i = q j → i = j) → q 0 ∈ U := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 3 := ⟨m - 3, by omega⟩
  have mem : ∀ f : Fin (l + 3) ↪ Fin n, f ∈ cyc (l + 3) n A ↔
      ∀ u : Fin (l + 3), s(f u, f (u + 1)) ∈ A := by
    intro f
    simp only [cyc, mem_filter, mem_univ, true_and, image_subset_iff]
    constructor
    · intro h u
      have : s(u, u + 1) ∈ (cycleGraph (l + 3)).edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet, cycleGraph_adj]
        exact .inr (add_sub_cancel_left u 1)
      exact h _ this
    · rintro h ⟨u, v⟩ he
      rw [mem_edgeFinset] at he
      change (cycleGraph (l + 3)).Adj u v at he
      rw [cycleGraph_adj] at he
      change s(f u, f v) ∈ A
      rcases he with he | he
      · rw [show u = v + 1 by rw [← he]; abel, Sym2.eq_swap]; exact h v
      · rw [show v = u + 1 by rw [← he]; abel]; exact h u
  let rev : (Fin (l + 3) ↪ Fin n) → (Fin (l + 3) ↪ Fin n) := fun f =>
    (Equiv.neg (Fin (l + 3))).toEmbedding.trans f
  have rv : ∀ f u, rev f u = f (-u) := fun _ _ => rfl
  have rm : ∀ f ∈ cyc (l + 3) n A, rev f ∈ cyc (l + 3) n A := by
    intro f hf
    rw [mem] at hf ⊢
    intro u
    have := hf (-(u + 1))
    rw [show -(u + 1) + 1 = -u by abel, Sym2.eq_swap] at this
    exact this
  let S := (cyc (l + 3) n A).filter fun f => f 1 < f (-1)
  refine ⟨S.image fun f => f 0, ?_, ?_⟩
  · have h1 : #(S.image rev) = #S := by
      refine card_image_of_injective _ fun f g h => ?_
      ext u
      have := congrArg (fun k : Fin (l + 3) ↪ Fin n => k (-u)) h
      simp only [rv, neg_neg] at this
      rw [this]
    have h2 : Disjoint S (S.image rev) := by
      rw [Finset.disjoint_left]
      intro f hf hf'
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hf'
      have a := (mem_filter.1 hf).2
      have b := (mem_filter.1 hg).2
      rw [rv, rv, neg_neg] at a
      exact absurd a (lt_asymm b)
    have h3 : S ∪ S.image rev ⊆ cyc (l + 3) n A := by
      refine union_subset (filter_subset _ _) fun f hf => ?_
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
      exact rm g (mem_filter.1 hg).1
    have h4 := card_le_card h3
    rw [card_union_of_disjoint h2, h1] at h4
    have h5 : #(S.image fun f => f 0) ≤ #S := card_image_le
    omega
  · intro q q0 qa qi
    let f : Fin (l + 3) ↪ Fin n := ⟨fun i => q i, fun i j h => Fin.ext (qi i i.2 j j.2 h)⟩
    have hf : f ∈ cyc (l + 3) n A := by
      rw [mem]
      intro u
      have h1 : f (u + 1) = q (u + 1) := by
        change q ((u + 1 : Fin (l + 3)) : ℕ) = _
        rw [Fin.val_add_one]
        split_ifs with h
        · rw [h, Fin.val_last, q0]
        · rfl
      rw [h1]
      exact (edgeSampleGraph_adj.1 (qa u u.2)).1
    have hne : f 1 ≠ f (-1) := by
      intro h
      have h := congrArg Fin.val (f.injective h)
      rw [Fin.val_one, Fin.coe_neg_one] at h
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_image.2 ⟨f, mem_filter.2 ⟨hf, h⟩, rfl⟩
    · refine mem_image.2 ⟨rev f, mem_filter.2 ⟨rm f hf, ?_⟩, ?_⟩
      · rw [rv, rv, neg_neg]; exact h
      · rw [rv, neg_zero]; rfl

/-- A graph that needs more than `k` colors has a subgraph that needs exactly `k`. -/
theorem exists_exact {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) (h : ¬ G.Colorable k) :
    ∃ G' ≤ G, G'.chromaticNumber = k := by
  classical
  have hex : ∃ K, G.Colorable K := ⟨_, G.colorable_of_fintype⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨C⟩ := hK ▸ Nat.find_spec hex
  have hkK : k < K := by
    by_contra hc
    exact h (SimpleGraph.Colorable.mono (by omega) ⟨C⟩)
  have hmin : ¬ G.Colorable (K - 1) := by
    refine Nat.find_min hex ?_
    omega
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun a b => G.Adj a b ∧ (C a : ℕ) < k ∧ (C b : ℕ) < k
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨G', fun a b h => h.1, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have c1 : G'.Colorable (j + 1) := by
    refine ⟨SimpleGraph.Coloring.mk (fun a => if h : (C a : ℕ) < j + 1 then ⟨C a, h⟩ else 0) ?_⟩
    intro a b hab
    rw [dite_eq_left hab.2.1, dite_eq_left hab.2.2]
    intro e
    have e := congrArg Fin.val e
    exact C.valid hab.1 (Fin.ext e)
  have c2 : ¬ G'.Colorable j := by
    rintro ⟨c⟩
    refine hmin ⟨SimpleGraph.Coloring.mk (fun a => if h : (C a : ℕ) < j + 1 then
      ⟨c a, by have := (c a).2; omega⟩ else ⟨C a - 1, by have := (C a).2; omega⟩) ?_⟩
    intro a b hab
    by_cases ha : (C a : ℕ) < j + 1 <;> by_cases hb : (C b : ℕ) < j + 1
    · rw [dite_eq_left ha, dite_eq_left hb]
      intro e
      have e := congrArg Fin.val e
      exact c.valid (show G'.Adj a b from ⟨hab, ha, hb⟩) (Fin.ext e)
    · rw [dite_eq_left ha, dite_eq_right hb]
      intro e
      have := congrArg Fin.val e
      simp only at this
      have := (c a).2
      omega
    · rw [dite_eq_right ha, dite_eq_left hb]
      intro e
      have := congrArg Fin.val e
      simp only at this
      have := (c b).2
      omega
    · rw [dite_eq_right ha, dite_eq_right hb]
      intro e
      have := congrArg Fin.val e
      simp only at this
      exact C.valid hab (Fin.ext (by omega))
  exact_mod_cast SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.2 ⟨c1, c2⟩

/-! ### Numerical bounds -/

theorem log_base {k : ℕ} (hk : 5 ≤ k) : 1 ≤ Real.log (2 * Real.exp 1 * k) := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  rw [show 2 * Real.exp 1 * (k : ℝ) = Real.exp 1 * (2 * k) by ring,
    Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * k by linarith)
  linarith

/-- The expected number of independent sets of size `s` is small. -/
theorem indep_small {k N d s : ℕ} (hk : 5 ≤ k)
    (hd : 16 * (k : ℝ) * Real.log (2 * Real.exp 1 * k) ≤ d) (hdN : d ≤ N) (hN : 4 * k ≤ N)
    (h1 : N ≤ 2 * k * s) : (N.choose s : ℝ) * (1 - (d : ℝ) / N) ^ (s.choose 2) ≤ 1 / 10 := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : 4 * (k : ℝ) ≤ N := by exact_mod_cast hN
  have h1' : (N : ℝ) ≤ 2 * k * s := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < N := by linarith
  have hdN' : (d : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hdN)
  have hl := log_base hk
  set B : ℝ := 2 * Real.exp 1 * k with hB
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hB0 : 0 < B := by positivity
  have hB10 : 10 ≤ B := by rw [hB]; nlinarith
  have hs2 : (2 : ℝ) ≤ s := by
    by_contra hc
    push Not at hc
    have : 2 * (k : ℝ) * s < 2 * k * 2 := by
      apply mul_lt_mul_of_pos_left hc; positivity
    linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have a1 : (N.choose s : ℝ) ≤ B ^ s := by
    have e1 : (N.choose s : ℝ) ≤ (N : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s N
    have e2 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp _ hs0.le s
    have e3 : (N : ℝ) ^ s / s.factorial ≤ (2 * k) ^ s * ((s : ℝ) ^ s / s.factorial) := by
      rw [← mul_div_assoc, ← mul_pow]
      gcongr
    calc (N.choose s : ℝ) ≤ (2 * k) ^ s * ((s : ℝ) ^ s / s.factorial) := e1.trans e3
      _ ≤ (2 * k) ^ s * Real.exp s := by gcongr
      _ = B ^ s := by
        rw [← mul_one (s : ℝ), Real.exp_nat_mul, ← mul_pow, hB]; ring
  have a2 : (1 - (d : ℝ) / N) ^ (s.choose 2) ≤ (B ^ s)⁻¹ * (B ^ s)⁻¹ := by
    have e1 : (1 - (d : ℝ) / N) ≤ Real.exp (-((d : ℝ) / N)) := by
      have := Real.add_one_le_exp (-((d : ℝ) / N)); linarith
    have e2 : (s.choose 2 : ℝ) = s * (s - 1) / 2 := Nat.cast_choose_two ℝ s
    have e3 : (B ^ s)⁻¹ * (B ^ s)⁻¹ = Real.exp (-(2 * (s * Real.log B))) := by
      rw [← Real.exp_log hB0, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, Real.log_exp]
      ring_nf
    rw [e3]
    calc (1 - (d : ℝ) / N) ^ (s.choose 2) ≤ Real.exp (-((d : ℝ) / N)) ^ (s.choose 2) :=
          pow_le_pow_left₀ (by linarith) e1 _
      _ = Real.exp (s.choose 2 * -((d : ℝ) / N)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        rw [Real.exp_le_exp, e2]
        have f1 : 4 * (k : ℝ) * (s - 1) ≥ N := by nlinarith
        have f2 : 4 * Real.log B ≤ (d : ℝ) / N * (s - 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
          have g1 : 4 * Real.log B * N ≤ 4 * Real.log B * (4 * k * (s - 1)) := by
            apply mul_le_mul_of_nonneg_left f1; linarith
          have g2 : 16 * (k : ℝ) * Real.log B * (s - 1) ≤ d * (s - 1) := by
            apply mul_le_mul_of_nonneg_right hd; linarith
          nlinarith
        have f3 : s * (4 * Real.log B) ≤ s * ((d : ℝ) / N * (s - 1)) := by gcongr
        nlinarith
  have hBs : 0 < B ^ s := by positivity
  have a3 : 10 ≤ B ^ s := by
    have hs1 : s ≠ 0 := by rintro rfl; simp at hs0
    calc (10 : ℝ) ≤ B := hB10
      _ ≤ B ^ s := le_self_pow₀ (by linarith) hs1
  calc (N.choose s : ℝ) * (1 - (d : ℝ) / N) ^ (s.choose 2)
      ≤ B ^ s * ((B ^ s)⁻¹ * (B ^ s)⁻¹) := by
        apply mul_le_mul a1 a2 (pow_nonneg (by linarith) _) hBs.le
    _ = (B ^ s)⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hBs.ne', one_mul]
    _ ≤ 1 / 10 := by rw [one_div]; exact inv_anti₀ (by norm_num) a3

end WidthSurface
