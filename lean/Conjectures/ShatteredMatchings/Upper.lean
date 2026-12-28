import Conjectures.ShatteredMatchings.Columns
import Conjectures.ShatteredMatchings.Selection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Columns for the main upper bound

For suitable parameters, columns can be assigned to the `r`-systems of size `k` such that the sets
of elements that are not smallest in their blocks pairwise intersect.
-/

namespace ShatteredMatchings

open Finset

variable {X : Type*} [Fintype X] [LinearOrder X] {r k N : ℕ}

/-- The elements of `C` with one of the `a` largest values. -/
def top (a : ℕ) (C : Finset X) (w : X → Fin N) : Finset X := {x ∈ C | N - a ≤ (w x : ℕ)}

omit [Fintype X] [LinearOrder X] in
lemma mem_top {a : ℕ} {C : Finset X} {w : X → Fin N} {x : X} :
    x ∈ top a C w ↔ x ∈ C ∧ N - a ≤ (w x : ℕ) := by simp [top]

lemma card_mins_inter_le (l : Lab X r k) (w : X → Fin N) (C : Finset X)
    (p : Fin k → Prop) [DecidablePred p]
    (hp : ∀ i, ∀ x ∈ l.block i, x ∈ C → IsMin l w x → p i) :
    #{x ∈ mins l w | x ∈ C} ≤ #{i | p i} := by
  classical
  have hsome : ∀ x ∈ ({x ∈ mins l w | x ∈ C} : Finset X), ∃ i, x ∈ l.block i := fun x hx =>
    Lab.mem_supp.1 (mem_mins.1 (mem_filter.1 hx).1).1
  rcases ({x ∈ mins l w | x ∈ C} : Finset X).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have : Nonempty (Fin k) := ⟨(hsome _ h0.choose_spec).choose⟩
  choose! f hf using hsome
  refine card_le_card_of_injOn f (fun x hx => ?_) fun x hx y hy hxy => ?_
  · have hx' := mem_filter.1 (mem_coe.1 hx)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hp _ x (hf x hx) hx'.2 (mem_mins.1 hx'.1).2⟩)
  · have hx' := mem_filter.1 (mem_coe.1 hx)
    have hy' := mem_filter.1 (mem_coe.1 hy)
    refine (mem_mins.1 hx'.1).2.unique (mem_mins.1 hy'.1).2 ?_
    rw [Lab.mem_block.1 (hf x hx), Lab.mem_block.1 (hf y hy), hxy]

lemma card_top_split (a : ℕ) (l : Lab X r k) (w w' : X → Fin N) :
    #(top a l.supp w') = #(top a (rest l w) w') + #{x ∈ mins l w | x ∈ top a l.supp w'} := by
  classical
  have h := card_filter_add_card_filter_not (s := top a l.supp w') (fun x => IsMin l w x)
  rw [← h, add_comm]
  congr 2
  · ext x; simp only [mem_filter, mem_top, mem_rest]; tauto
  · ext x; simp only [mem_filter, mem_top, mem_mins]; tauto

/-- The bad columns for a labelled system. -/
def ZBad (a : ℕ) (δ lam : ℝ) (l : Lab X r k) (w : X → Fin N) : Prop :=
  ((#(top a l.supp w) : ℝ) ≤ (r * k : ℕ) * lam - δ * lam * Fintype.card X) ∨
  (lam * Fintype.card X + lam * Fintype.card X ≤ #(top a l.supp w)) ∨
  (δ * lam * Fintype.card X + δ * lam * Fintype.card X ≤
    #{i | ∀ x ∈ l.block i, N - a ≤ (w x : ℕ)}) ∨
  (lam * Fintype.card X + δ * lam * Fintype.card X ≤ #(top a univ w))

/-- The conflicts between columns for a labelled system. -/
def EBad (a : ℕ) (δ lam : ℝ) (l : Lab X r k) (y j : X → Fin N) : Prop :=
  ¬ ZBad a δ lam l j ∧ (#(top a (rest l y) j) : ℝ) ≤
    (((r : ℝ) - 1) * k - 4 * δ * Fintype.card X) * lam

section Estimates

variable [NeZero N] {a : ℕ} {δ lam : ℝ}

omit [Fintype X] [LinearOrder X] in
lemma pr_top (ha : a ≤ N) (hlam : lam = a / N) :
    pr (fun v : Fin N => N - a ≤ (v : ℕ)) = lam := by
  rw [pr_ge (Nat.sub_le _ _), Nat.cast_sub ha, hlam]; congr 1; ring

lemma pr_zBad_le [Nonempty X] (hr : 1 ≤ r) (ha0 : 0 < a) (ha : a ≤ N) (hlam : lam = a / N)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hlr : lam ^ (r - 1) ≤ δ) (l : Lab X r k) :
    pr (ZBad (N := N) a δ lam l) ≤ 4 * Real.exp (-(δ ^ 2 * lam * Fintype.card X / 4)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hl0 : 0 < lam := by rw [hlam]; positivity
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card X : ℝ) with hn_def
  have hrk : ((r * k : ℕ) : ℝ) ≤ n := by
    rw [hn_def, ← l.card_supp]; exact_mod_cast card_le_univ _
  have hkn : (k : ℝ) ≤ n := le_trans (by exact_mod_cast Nat.le_mul_of_pos_left k hr) hrk
  have hln : 0 < lam * n := by positivity
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hp := pr_top ha hlam
  have b1 : pr (fun w : X → Fin N => (#(top a l.supp w) : ℝ) ≤
      (r * k : ℕ) * lam - δ * lam * n) ≤ Real.exp (-(δ ^ 2 * lam * n / 4)) := by
    refine (count_lower (M := lam * n) l.supp (fun v : Fin N => N - a ≤ (v : ℕ))
      (by rw [hp, l.card_supp]) (by rw [hp, l.card_supp]; nlinarith) hln (by positivity)).trans ?_
    apply Real.exp_le_exp.2
    have : (δ * lam * n) ^ 2 / (2 * (lam * n)) = δ ^ 2 * lam * n / 2 := by field_simp
    rw [this]
    have : 0 ≤ δ ^ 2 * lam * n := by positivity
    linarith
  have b2 : pr (fun w : X → Fin N => lam * n + lam * n ≤ #(top a l.supp w)) ≤
      Real.exp (-(δ ^ 2 * lam * n / 4)) := by
    refine (count_upper (M := lam * n) l.supp (fun v : Fin N => N - a ≤ (v : ℕ))
      (by rw [hp, l.card_supp]; nlinarith) le_rfl hln hln.le (by linarith)).trans ?_
    apply Real.exp_le_exp.2
    have : (lam * n) ^ 2 / (4 * (lam * n)) = lam * n / 4 := by field_simp
    rw [this]
    nlinarith
  have b3 : pr (fun w : X → Fin N => δ * lam * n + δ * lam * n ≤
      #{i | ∀ x ∈ l.block i, N - a ≤ (w x : ℕ)}) ≤ Real.exp (-(δ ^ 2 * lam * n / 4)) := by
    refine (blocks_upper (M := δ * lam * n) l
      (fun i (w : X → Fin N) => ∀ x ∈ l.block i, N - a ≤ (w x : ℕ))
      (fun i u v h => propext (forall₂_congr fun x hx => by rw [h x hx])) ?_ le_rfl
      (by positivity) (by positivity) (by nlinarith)).trans ?_
    · have h1 : ∀ i, pr (fun w : X → Fin N => ∀ x ∈ l.block i, N - a ≤ (w x : ℕ)) = lam ^ r := by
        intro i
        rw [pr_forall_coord (l.block i) (fun _ (v : Fin N) => N - a ≤ (v : ℕ)), prod_const, hp,
          l.card_block]
      simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hlr
      calc (k : ℝ) * lam ^ (q + 1) = lam ^ q * lam * k := by ring
        _ ≤ δ * lam * n := by gcongr
    · apply Real.exp_le_exp.2
      have : (δ * lam * n) ^ 2 / (4 * (δ * lam * n)) = δ * (lam * n) / 4 := by field_simp
      rw [this]
      nlinarith
  have b4 : pr (fun w : X → Fin N => lam * n + δ * lam * n ≤ #(top a univ w)) ≤
      Real.exp (-(δ ^ 2 * lam * n / 4)) := by
    refine (count_upper (M := lam * n) univ (fun v : Fin N => N - a ≤ (v : ℕ))
      (by rw [hp, card_univ, mul_comm]) le_rfl hln (by positivity) (by nlinarith)).trans ?_
    apply Real.exp_le_exp.2
    have : (δ * lam * n) ^ 2 / (4 * (lam * n)) = δ ^ 2 * lam * n / 4 := by field_simp
    rw [this]
  refine (pr_or _ _).trans ?_
  have h2 := pr_or (fun w : X → Fin N => lam * n + lam * n ≤ #(top a l.supp w))
    (fun w => (δ * lam * n + δ * lam * n ≤ #{i | ∀ x ∈ l.block i, N - a ≤ (w x : ℕ)}) ∨
      (lam * n + δ * lam * n ≤ #(top a univ w)))
  have h3 := pr_or (fun w : X → Fin N => δ * lam * n + δ * lam * n ≤
      #{i | ∀ x ∈ l.block i, N - a ≤ (w x : ℕ)})
    (fun w => lam * n + δ * lam * n ≤ #(top a univ w))
  linarith

lemma pr_eBad_le [Nonempty X] (hr : 2 ≤ r) (ha0 : 0 < a) (hlam : lam = a / N)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN2 : 2 / N ≤ δ) (l : Lab X r k) (j : X → Fin N) :
    pr (fun y => EBad a δ lam l y j) ≤ Real.exp (-(δ ^ 2 * lam * Fintype.card X / 8)) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hl0 : 0 < lam := by rw [hlam]; positivity
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  by_cases hj : ZBad a δ lam l j
  · rw [pr_false fun y h => h.1 hj]; positivity
  have hj' := hj
  simp only [ZBad, not_or, not_le] at hj'
  obtain ⟨h1, h2, -, -⟩ := hj'
  set n : ℝ := (Fintype.card X : ℝ) with hn_def
  set C := top a l.supp j with hC
  have hCs : C ⊆ l.supp := filter_subset _ _
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hinv : (1 : ℝ) / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2
  have hNinv : (1 : ℝ) / N ≤ 1 / 2 := by
    have : (1 : ℝ) / N = 2 / N / 2 := by ring
    rw [this]; linarith
  let p : Fin k → (X → Fin N) → Prop := fun i y => ∃ x ∈ l.block i, x ∈ C ∧ IsMin l y x
  have hsum : ∑ i, pr (p i) ≤ #C * (1 / r + 1 / N : ℝ) := by
    have h3 : ∀ i, pr (p i) ≤ ∑ x ∈ l.block i with x ∈ C, (1 / r + 1 / N : ℝ) := fun i => by
      refine (pr_mono (q := fun y => ∃ x ∈ ({x ∈ l.block i | x ∈ C} : Finset X), IsMin l y x)
        fun y ⟨x, hx, hxC, hm⟩ => ⟨x, mem_filter.2 ⟨hx, hxC⟩, hm⟩).trans
        ((pr_exists_mem _ _).trans (sum_le_sum fun x hx => ?_))
      exact pr_isMin_le (by omega) l (mem_filter.1 hx).1
    refine (sum_le_sum fun i _ => h3 i).trans ?_
    rw [l.sum_block C hCs, sum_const, nsmul_eq_mul]
  have key := blocks_upper (M := 2 * lam * n) (t := δ * lam * n) l p
    (fun i u v h => by
      refine propext (exists_congr fun x => and_congr_right fun hx => ?_)
      exact and_congr_right fun _ => iff_of_eq (dependsOn_isMin l hx h)) hsum
    (by
      have : (#C : ℝ) * (1 / r + 1 / N) ≤ #C * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith)
    (by positivity) (by positivity) (by nlinarith [mul_pos hl0 hn])
  refine (pr_mono fun y hy => ?_).trans (key.trans (Real.exp_le_exp.2 (le_of_eq ?_)))
  · have h4 := card_top_split a l y j
    have h5 := card_mins_inter_le l y C (fun i => p i y) fun i x hx hxC hm => ⟨x, hx, hxC, hm⟩
    have h6 : (#C : ℝ) ≤ #(top a (rest l y) j) + #{i | p i y} := by
      rw [← hC] at h4
      exact_mod_cast (by omega : #C ≤ #(top a (rest l y) j) + #{i | p i y})
    have h7 := hy.2
    rw [← hn_def] at h7
    push_cast at h1
    have h8 : (#C : ℝ) * (1 / N) ≤ δ * lam * n := by
      calc (#C : ℝ) * (1 / N) ≤ (lam * n + lam * n) * (1 / N) := by gcongr
        _ = 2 / N * (lam * n) := by ring
        _ ≤ δ * (lam * n) := by gcongr
        _ = _ := by ring
    have h9 : (r * k * lam - δ * lam * n) * (1 - 1 / r) ≤ #C * (1 - 1 / r : ℝ) :=
      mul_le_mul_of_nonneg_right h1.le (by linarith)
    have h10 : (r * k * lam - δ * lam * n) * (1 - 1 / r) =
        (r - 1) * k * lam - δ * lam * n * (1 - 1 / r) := by field_simp
    have h11 : 0 ≤ δ * lam * n * (1 / r) := by positivity
    nlinarith
  · field_simp; ring

end Estimates

/-- If the parameters satisfy the stated inequalities, there are columns for all labelled systems
such that the sets of elements that are not smallest in their blocks pairwise intersect. -/
theorem exists_crossing_columns [NeZero N] [Nonempty X] {a m : ℕ} {δ lam : ℝ} (hr : 2 ≤ r)
    (ha0 : 0 < a) (ha : a ≤ N) (hlam : lam = a / N) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlr : lam ^ (r - 1) ≤ δ) (hN2 : 2 / N ≤ δ)
    (hk : (Fintype.card X : ℝ) + 3 * (2 * r - 1) * δ * Fintype.card X ≤ (2 * r - 1) * k)
    (hm : 3 ≤ m)
    (hg : Fintype.card X * Real.log (Fintype.card X) + 12 * (m : ℝ) ^ 2 + 1 ≤
      (δ ^ 2 * lam * Fintype.card X / 8 - 2) * m) :
    ∃ c : Lab X r k → X → Fin N, ∀ l l', ¬ Disjoint (rest l (c l)) (rest l' (c l')) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hl0 : 0 < lam := by rw [hlam]; positivity
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hcard : (Fintype.card (Lab X r k) : ℝ) ≤
      Real.exp (Fintype.card X * Real.log (Fintype.card X)) := by
    refine (Nat.cast_le.2 (card_lab_le hr)).trans (le_of_eq ?_)
    rw [Real.exp_nat_mul, Real.exp_log hn]; push_cast; rfl
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hγ : 0 ≤ δ ^ 2 * lam * Fintype.card X := by positivity
  obtain ⟨c, hc1, hc2⟩ := selection (ZBad (X := X) (N := N) (r := r) (k := k) a δ lam)
    (EBad a δ lam) hm (g := δ ^ 2 * lam * Fintype.card X / 8 - 2) hcard
    (fun l => (pr_zBad_le (by omega) ha0 ha hlam hδ hδ1 hlr l).trans (by
      refine (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)))
    (fun l j => (pr_eBad_le hr ha0 hlam hδ hδ1 hN2 l j).trans
      (Real.exp_le_exp.2 (by linarith))) hg
  refine ⟨c, ?_⟩
  set n : ℝ := (Fintype.card X : ℝ) with hn_def
  have hln : 0 < lam * n := by positivity
  -- inequality (6.1)
  have h61 : ∀ l, (r * k - 3 * δ * n) * lam ≤ #(top a (rest l (c l)) (c l)) := by
    intro l
    have h := hc1 l
    simp only [ZBad, not_or, not_le] at h
    obtain ⟨h1, -, h3, -⟩ := h
    have h5 := card_top_split a l (c l) (c l)
    have h6 := card_mins_inter_le l (c l) (top a l.supp (c l))
      (fun i => ∀ x ∈ l.block i, N - a ≤ (c l x : ℕ)) fun i x hx hxC hmin x' hx' => by
        by_cases hne : x' = x
        · rw [hne]; exact (mem_top.1 hxC).2
        · refine (mem_top.1 hxC).2.trans ?_
          rcases hmin x' ((Lab.mem_block.1 hx').trans (Lab.mem_block.1 hx).symm) hne with h | h
          · exact Fin.le_def.1 h.le
          · exact Fin.le_def.1 h.1.le
    have h7 : (#(top a l.supp (c l)) : ℝ) ≤ #(top a (rest l (c l)) (c l)) +
        #{i | ∀ x ∈ l.block i, N - a ≤ (c l x : ℕ)} := by
      exact_mod_cast (by omega : #(top a l.supp (c l)) ≤ _)
    push_cast at h1
    nlinarith
  -- two disjoint sets of large values are small together
  have hdisj : ∀ (A B : Finset X) (j : X → Fin N), Disjoint A B →
      (#(top a A j) : ℝ) + #(top a B j) ≤ #(top a univ j) := by
    intro A B j hAB
    have : Disjoint (top a A j) (top a B j) := disjoint_of_subset_left (filter_subset _ _)
      (disjoint_of_subset_right (filter_subset _ _) hAB)
    rw [← Nat.cast_add, ← card_union_of_disjoint this]
    exact_mod_cast card_le_card fun x hx => by
      rcases mem_union.1 hx with hx | hx <;>
        exact mem_top.2 ⟨mem_univ _, (mem_top.1 hx).2⟩
  have hU : ∀ l, (#(top a univ (c l)) : ℝ) < (n + δ * n) * lam := fun l => by
    have h := hc1 l
    simp only [ZBad, not_or, not_le] at h
    calc _ < _ := h.2.2.2
      _ = _ := by ring
  -- different columns
  have hdiff : ∀ l l', ¬ ZBad a δ lam l' (c l) → ¬ EBad a δ lam l' (c l') (c l) →
      ¬ Disjoint (rest l (c l)) (rest l' (c l')) := by
    intro l l' hZ hE hd
    have h1 : ((r - 1) * k - 4 * δ * n) * lam < #(top a (rest l' (c l')) (c l)) := by
      by_contra hcon
      exact hE ⟨hZ, not_lt.1 hcon⟩
    have h2 := hdisj _ _ (c l) hd
    have h3 := h61 l
    have h4 := hU l
    have h5 : (n + δ * n) * lam ≤ ((2 * r - 1) * k - 7 * δ * n) * lam := by
      refine mul_le_mul_of_nonneg_right ?_ hl0.le
      nlinarith [mul_pos hδ hn]
    nlinarith
  intro l l'
  by_cases hll : c l = c l'
  · intro hd
    have h1 := h61 l
    have h2 := h61 l'
    rw [← hll] at h2 hd
    have h3 := hdisj _ _ (c l) hd
    have h4 := hU l
    have h5 : (n + δ * n) * lam ≤ (2 * (r * k - 3 * δ * n)) * lam := by
      refine mul_le_mul_of_nonneg_right ?_ hl0.le
      have : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_pos hδ hn]
    nlinarith
  · obtain ⟨h1, h2, h3 | h3⟩ := hc2 l l' hll
    · rw [disjoint_comm]; exact hdiff l' l h3 h1
    · exact hdiff l l' h3 h2

end ShatteredMatchings
