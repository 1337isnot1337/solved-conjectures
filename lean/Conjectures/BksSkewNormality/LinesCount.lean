import Conjectures.BksSkewNormality.Relax
import Conjectures.BksSkewNormality.Words

/-!
# Counting tableaux with long increasing subsequences

A standard tableau is determined by the pattern of its selected rows and by its restriction to the
other rows.  Tableaux whose random shape is much larger than the rows of the diagram have an
exceptional pattern or an exceptional restriction.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

/-! ## The cost of the separation -/

/-- The weight of the pattern: the product of the frequencies. -/
noncomputable def pw (n m : ℕ) (X : Finset ℕ) (r : ℕ → ℕ) : ℝ :=
  ((m : ℝ) / n) ^ m * ∏ i ∈ X, ((r i : ℝ) / n) ^ r i

theorem factorial_upper' (r : ℕ) : (r.factorial : ℝ) ≤ r ^ r * (r + 1) ^ 2 / Real.exp r := by
  rw [le_div_iff₀ (Real.exp_pos _)]; exact factorial_upper r

theorem cost {n m b : ℕ} {X : Finset ℕ} {r u : ℕ → ℕ} (hb : 0 < b) (hbn : b ≤ n)
    (hn : m + ∑ i ∈ X, r i = n) (hr : ∀ i ∈ X, b < r i)
    (hu : ∀ i ∈ X, u i ≤ r i ∧ r i ≤ u i + 2 * b) :
    (m.factorial : ℝ) * ∏ i ∈ X, ((u i).factorial : ℝ) ≤ (m + ∑ i ∈ X, u i).factorial *
      (pw n m X r * (Real.exp 1 * n / b) ^ (2 * b * X.card) * ((n : ℝ) + 1) ^ (2 * (X.card + 1))) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hb.trans_le hbn
  set B := ∑ i ∈ X, (r i - u i) with hB
  have hB1 : B ≤ 2 * b * X.card := by
    rw [hB, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => by have := hu i hi; omega
  have hB2 : m + ∑ i ∈ X, u i + B = n := by
    rw [← hn, add_assoc, hB, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun i hi => by have := hu i hi; omega
  -- the single factorials
  have h1 : ∀ i ∈ X, ((u i).factorial : ℝ) ≤
      (Real.exp 1 / b) ^ (r i - u i) * ((r i : ℝ) ^ r i * (n + 1) ^ 2 / Real.exp (r i)) := by
    intro i hi
    have h2 := hu i hi
    have h3 := factorial_drop (u i) (r i - u i)
    rw [show u i + (r i - u i) = r i by omega] at h3
    have h4 : (b : ℝ) ≤ r i := by exact_mod_cast (hr i hi).le
    have h5 : ((u i).factorial : ℝ) * (b : ℝ) ^ (r i - u i) ≤
        Real.exp 1 ^ (r i - u i) * (r i).factorial := le_trans (by gcongr) h3
    rw [← le_div_iff₀ (by positivity)] at h5
    have h6 : (r i : ℝ) ≤ n := by
      have : r i ≤ ∑ i ∈ X, r i := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hi
      exact_mod_cast (show r i ≤ n by omega)
    calc _ ≤ _ := h5
      _ = (Real.exp 1 / b) ^ (r i - u i) * (r i).factorial := by rw [div_pow]; ring
      _ ≤ (Real.exp 1 / b) ^ (r i - u i) * ((r i : ℝ) ^ r i * (r i + 1) ^ 2 / Real.exp (r i)) := by
          gcongr; exact factorial_upper' _
      _ ≤ _ := by gcongr
  have h2 : (m.factorial : ℝ) ≤ m ^ m * (n + 1) ^ 2 / Real.exp m := by
    refine (factorial_upper' m).trans ?_
    have : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    gcongr
  -- the large factorial
  have h3 : (n : ℝ) ^ n / Real.exp n ≤ (m + ∑ i ∈ X, u i).factorial * (n : ℝ) ^ B := by
    have h4 := Real.pow_div_factorial_le_exp (n : ℝ) hn0.le n
    have h5 : (0 : ℝ) < n.factorial := by positivity
    rw [div_le_iff₀ h5] at h4
    rw [div_le_iff₀ (Real.exp_pos _)]
    have h6 : n.factorial ≤ (m + ∑ i ∈ X, u i).factorial * n ^ B := by
      rw [← Nat.factorial_mul_descFactorial (show B ≤ n by omega),
        show n - B = m + ∑ i ∈ X, u i by omega]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    have h7 : (n.factorial : ℝ) ≤ (m + ∑ i ∈ X, u i).factorial * (n : ℝ) ^ B := by exact_mod_cast h6
    calc _ ≤ _ := h4
      _ = n.factorial * Real.exp n := mul_comm _ _
      _ ≤ _ := by gcongr
  have h4 : (1 : ℝ) ≤ Real.exp 1 * n / b := by
    rw [le_div_iff₀ hb', one_mul]
    have : (b : ℝ) ≤ n := by exact_mod_cast hbn
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have e1 : ∏ i ∈ X, (Real.exp 1 / b) ^ (r i - u i) = (Real.exp 1 / b) ^ B := prod_pow_eq_pow_sum _ _ _
  have e2 : Real.exp m * ∏ i ∈ X, Real.exp (r i) = Real.exp n := by
    rw [← Real.exp_sum, ← Real.exp_add, ← hn]; push_cast; rfl
  have e3 : pw n m X r = (m ^ m * ∏ i ∈ X, (r i : ℝ) ^ r i) / n ^ n := by
    rw [pw]; simp only [div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, div_mul_div_comm, ← pow_add, hn]
  have h5 : (m.factorial : ℝ) * ∏ i ∈ X, ((u i).factorial : ℝ) ≤
      (m ^ m * (n + 1) ^ 2 / Real.exp m) * ∏ i ∈ X, ((Real.exp 1 / b) ^ (r i - u i) *
        ((r i : ℝ) ^ r i * (n + 1) ^ 2 / Real.exp (r i))) := by
    refine mul_le_mul h2 (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1)
      (prod_nonneg fun _ _ => by positivity) (by positivity)
  refine h5.trans ?_
  rw [prod_mul_distrib, e1, prod_div_distrib, prod_mul_distrib, prod_const]
  have e4 : (m ^ m * ((n : ℝ) + 1) ^ 2 / Real.exp m) * ((Real.exp 1 / b) ^ B *
      ((∏ i ∈ X, (r i : ℝ) ^ r i) * (((n : ℝ) + 1) ^ 2) ^ X.card / ∏ i ∈ X, Real.exp (r i))) =
      ((n : ℝ) ^ n / Real.exp n) * pw n m X r * (Real.exp 1 / b) ^ B * (n + 1) ^ (2 * (X.card + 1)) := by
    rw [e3, ← e2, ← pow_mul, show 2 * (X.card + 1) = 2 * X.card + 2 by ring]
    have : ∏ i ∈ X, Real.exp (r i) ≠ 0 := prod_ne_zero_iff.2 fun _ _ => (Real.exp_pos _).ne'
    field_simp
    ring
  rw [e4]
  have hpw : 0 ≤ pw n m X r := mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  calc _ ≤ ((m + ∑ i ∈ X, u i).factorial * (n : ℝ) ^ B) * pw n m X r * (Real.exp 1 / b) ^ B *
          (n + 1) ^ (2 * (X.card + 1)) := by gcongr
    _ = (m + ∑ i ∈ X, u i).factorial * (pw n m X r * (Real.exp 1 * n / b) ^ B *
          (n + 1) ^ (2 * (X.card + 1))) := by
        rw [show Real.exp 1 * n / b = n * (Real.exp 1 / b) by ring, mul_pow]; ring
    _ ≤ _ := by gcongr

/-! ## Pattern and restriction -/

variable {s : Diagram}

theorem card_cells (f : Filling s) (q : ℕ × ℕ → Prop) [DecidablePred q] :
    (univ.filter fun t => q (f t).val).card = (s.filter q).card := by
  refine card_bij (fun t _ => (f t).val) (fun t ht => ?_) (fun a _ b _ h => ?_) fun p hp => ?_
  · exact mem_filter.2 ⟨(f t).2, (mem_filter.1 ht).2⟩
  · exact f.injective (Subtype.ext h)
  · obtain ⟨h4, h5⟩ := mem_filter.1 hp
    exact ⟨f.symm ⟨p, h4⟩, by simp [h5], by simp⟩

/-- The pattern of the selected rows. -/
noncomputable def pat (X : Finset ℕ) (f : Filling s) : Fin s.card → Option ↥X := fun t =>
  if h : (f t).val.1 ∈ X then some ⟨_, h⟩ else none

/-- The restriction to the other rows. -/
noncomputable def res (X : Finset ℕ) (f : Filling s) : List (ℕ × ℕ) :=
  (cells f).filter fun p => decide (p.1 ∉ X)

/-- The multiplicities of the pattern. -/
def pr (X : Finset ℕ) (m : ℕ) (r : ℕ → ℕ) (o : Option ↥X) : ℕ := o.elim m fun i => r i

theorem sum_pr (s : Diagram) (X : Finset ℕ) :
    ∑ o, pr X (s.filter fun p => p.1 ∉ X).card (rowSize s) o = s.card := by
  rw [Fintype.sum_option]
  simp only [pr, Option.elim]
  rw [sum_coe_sort X fun i => rowSize s i, sum_rowSize, add_comm,
    card_filter_add_card_filter_not]

theorem prod_pr (n m : ℕ) (X : Finset ℕ) (r : ℕ → ℕ) :
    ∏ o, ((pr X m r o : ℝ) / n) ^ pr X m r o = pw n m X r := by
  rw [Fintype.prod_option, pw]
  simp only [pr, Option.elim]
  rw [prod_coe_sort X fun i => ((r i : ℝ) / n) ^ r i]

theorem pat_mem (X : Finset ℕ) (f : Filling s) :
    pat X f ∈ Wd' s.card (pr X (s.filter fun p => p.1 ∉ X).card (rowSize s)) := by
  have h1 : ∀ t, pat X f t = none ↔ (f t).val.1 ∉ X := fun t => by simp [pat]
  have h2 : ∀ t i, pat X f t = some i ↔ (f t).val.1 = i.val := fun t i => by
    unfold pat
    constructor
    · intro h; split_ifs at h; exact congrArg Subtype.val (Option.some.inj h)
    · intro h; have hi := i.2; rw [← h] at hi; rw [dite_eq_left hi]
      exact congrArg some (Subtype.ext h)
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rintro (_ | i)
  · simp only [h1]
    exact card_cells f fun p => p.1 ∉ X
  · simp only [h2]
    exact card_cells f fun p => p.1 = i.val

theorem res_mem (X : Finset ℕ) {f : Filling s} (hf : f ∈ tabs s) :
    res X f ∈ LX (s.filter fun p => p.1 ∉ X) := by
  obtain ⟨h1, h2⟩ := mem_LX.1 (mem_image_of_mem cells hf)
  refine mem_LX.2 ⟨?_, h2.filter _⟩
  rw [res, List.toFinset_filter, h1]; ext; simp

theorem merge_inj (X : Finset ℕ) : ∀ w w' : List ℕ,
    (w.map fun i => if i ∈ X then some i else none) = (w'.map fun i => if i ∈ X then some i else none) →
    (w.filter fun i => decide (i ∉ X)) = w'.filter (fun i => decide (i ∉ X)) → w = w'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: w, b :: w', h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1
    obtain ⟨h3, h4⟩ := h1
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
    · simp only [ha, hb, ite_true, Option.some.injEq] at h3
      subst h3
      rw [List.filter_cons_of_neg (by simpa using ha), List.filter_cons_of_neg (by simpa using ha)] at h2
      rw [merge_inj X w w' h4 h2]
    · simp [ha, hb] at h3
    · simp [ha, hb] at h3
    · rw [List.filter_cons_of_pos (by simpa using ha), List.filter_cons_of_pos (by simpa using hb)] at h2
      obtain ⟨rfl, h5⟩ := List.cons.inj h2
      rw [merge_inj X w w' h4 h5]

theorem pat_res_inj (hs : skew s) (X : Finset ℕ) {f f' : Filling s} (hf : f ∈ tabs s)
    (hf' : f' ∈ tabs s) (h1 : pat X f = pat X f') (h2 : res X f = res X f') : f = f' := by
  obtain ⟨m, l, hp⟩ := hs.exists_prof
  refine cells_injective (hp.rows_injOn (mem_coe.2 (mem_image_of_mem cells hf))
    (mem_coe.2 (mem_image_of_mem cells hf')) (merge_inj X _ _ ?_ ?_))
  · simp only [rows, cells, List.map_ofFn]
    congr 1; funext t
    have h3 := congrArg (Option.map Subtype.val) (congrFun h1 t)
    simp only [pat] at h3
    simp only [Function.comp]
    split_ifs at h3 ⊢ <;> simp_all
  · have := congrArg rows h2
    simpa only [res, rows, List.filter_map, Function.comp_def] using this

/-! ## The colouring of a tableau with a large shape -/

/-- The letters used at time `t` by a family of intervals. -/
noncomputable def Jt {X : Finset ℕ} {k n : ℕ} (a b : ↥X × Fin k → Fin (n + 1)) (t : Fin n) :
    Finset (Option ↥X) :=
  (univ.filter fun i : ↥X => ∃ c, (a (i, c)).val ≤ t.val ∧ t.val ≤ (b (i, c)).val).image some

/-- In each colour the intervals of different rows are disjoint. -/
def Good {X : Finset ℕ} {k n : ℕ} (a b : ↥X × Fin k → Fin (n + 1)) : Prop :=
  ∀ (t : Fin n) (c : Fin k) (i i' : ↥X), (a (i, c)).val ≤ t.val → t.val ≤ (b (i, c)).val →
    (a (i', c)).val ≤ t.val → t.val ≤ (b (i', c)).val → i = i'

theorem topSum_one (ν : Diagram) : topSum ν 1 = rowSize ν 0 := by simp [topSum]

theorem res_color (X : Finset ℕ) (f : Filling s) {k : ℕ} {φ : Fin s.card → Option (Fin k)}
    (hφ : Col f k φ) (c : Fin k) :
    (univ.filter fun t => φ t = some c ∧ (f t).val.1 ∉ X).card ≤
      rowSize (shp (rows (res X f))) 0 := by
  rw [← topSum_one, topSum_shp]
  let g : Fin s.card → ℕ × Option (Fin 1) := fun t =>
    ((f t).val.1, if φ t = some c then some 0 else none)
  refine (greene (insRS (rows (res X f))) 1).2
    ⟨((List.ofFn g).filter fun p => decide (p.1 ∉ X)).reverse, ?_, ?_, ?_⟩
  · rw [List.map_reverse]
    refine congrArg List.reverse ?_
    have e1 : (List.ofFn fun t => (f t).val).map Prod.fst = (List.ofFn g).map Prod.fst := by
      simp only [List.map_ofFn]; rfl
    have e2 := congrArg (List.filter fun i => decide (i ∉ X)) e1
    rw [List.filter_map, List.filter_map] at e2
    exact e2.symm
  · rw [Mono, List.pairwise_reverse]
    refine List.Pairwise.filter _ (List.pairwise_ofFn.2 fun i j hij c' h1 h2 => ?_)
    simp only [g] at h1 h2 ⊢
    split_ifs at h1 h2 with h3 h4
    exact hφ i j hij c h4 h3
  · rw [size, List.countP_reverse, List.countP_filter, countP_ofFn']
    congr 1; ext t
    simp only [mem_filter, mem_univ, true_and, g]
    split_ifs with h <;> simp [h]

/-- A colouring is controlled by intervals and by the restriction. -/
theorem exists_family (X : Finset ℕ) (f : Filling s) (k : ℕ) :
    ∃ a b : ↥X × Fin k → Fin (s.card + 1), Good a b ∧
      topSum (V f) k ≤ k * rowSize (shp (rows (res X f))) 0 +
        (univ.filter fun t => pat X f t ∈ Jt a b t).card := by
  obtain ⟨φ, hφ, hc⟩ := exists_col f k
  have hab : ∀ x : ↥X × Fin k, ∃ a b : Fin (s.card + 1),
      (∀ t, φ t = some x.2 → (f t).val.1 = x.1 → a.val ≤ t.val ∧ t.val ≤ b.val) ∧
      ∀ t : Fin s.card, a.val ≤ t.val → t.val ≤ b.val →
        (∃ t₁, t₁ ≤ t ∧ φ t₁ = some x.2 ∧ (f t₁).val.1 = x.1) ∧
          ∃ t₂, t ≤ t₂ ∧ φ t₂ = some x.2 ∧ (f t₂).val.1 = x.1 := by
    rintro ⟨i, c⟩
    rcases (univ.filter fun t => φ t = some c ∧ (f t).val.1 = i.val).eq_empty_or_nonempty with h | h
    · refine ⟨Fin.last _, 0, fun t h1 h2 => ?_, fun t h1 _ => ?_⟩
      · exact absurd (mem_filter.2 ⟨mem_univ t, h1, h2⟩) (h ▸ notMem_empty t)
      · have := t.2; simp only [Fin.val_last] at h1; omega
    · obtain ⟨t₁, h1, h2⟩ := exists_min_image _ id h
      obtain ⟨t₂, h3, h4⟩ := exists_max_image _ id h
      refine ⟨t₁.castSucc, t₂.castSucc, fun t h5 h6 => ⟨h2 t (mem_filter.2 ⟨mem_univ t, h5, h6⟩),
        h4 t (mem_filter.2 ⟨mem_univ t, h5, h6⟩)⟩, fun t h5 h6 => ⟨⟨t₁, h5, (mem_filter.1 h1).2⟩,
        t₂, h6, (mem_filter.1 h3).2⟩⟩
  choose a b hab using hab
  refine ⟨a, b, ?_, ?_⟩
  · intro t c i i' h1 h2 h3 h4
    have key : ∀ i i' : ↥X, (a (i, c)).val ≤ t.val → t.val ≤ (b (i, c)).val →
        (a (i', c)).val ≤ t.val → t.val ≤ (b (i', c)).val → ¬ i.val < i'.val := by
      intro i i' h1 h2 h3 h4 hlt
      obtain ⟨⟨t₁, e1, e2, e3⟩, _⟩ := (hab (i, c)).2 t h1 h2
      obtain ⟨_, ⟨t₂, e4, e5, e6⟩⟩ := (hab (i', c)).2 t h3 h4
      have hne : t₁ ≠ t₂ := by rintro rfl; simp only at e3 e6; omega
      have := hφ t₁ t₂ (lt_of_le_of_ne (e1.trans e4) hne) c e2 e5
      simp only at e3 e6; omega
    have := key i i' h1 h2 h3 h4; have := key i' i h3 h4 h1 h2
    exact Subtype.ext (by omega)
  · rw [← hc]
    have h1 : (univ.filter fun t => (φ t).isSome = true) ⊆
        (univ.biUnion fun c => univ.filter fun t => φ t = some c ∧ (f t).val.1 ∉ X) ∪
          univ.filter fun t => pat X f t ∈ Jt a b t := by
      intro t ht
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_filter.1 ht).2
      by_cases hX : (f t).val.1 ∈ X
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [pat, dite_eq_left hX]
        exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, c, (hab (⟨_, hX⟩, c)).1 t hc rfl⟩)
      · exact mem_union_left _ (mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨mem_univ _, hc, hX⟩⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    refine card_biUnion_le.trans ((sum_le_sum fun c _ => res_color X f hφ c).trans ?_)
    simp

theorem Good.sum_le {X : Finset ℕ} {k : ℕ} {a b : ↥X × Fin k → Fin (s.card + 1)} (h : Good a b)
    (m : ℕ) (t : Fin s.card) : ∑ o ∈ Jt a b t, pr X m (rowSize s) o ≤ rowTop s k := by
  rw [Jt, sum_image fun _ _ _ _ h => Option.some.inj h]
  simp only [pr, Option.elim]
  set S := univ.filter fun i : ↥X => ∃ c, (a (i, c)).val ≤ t.val ∧ t.val ≤ (b (i, c)).val
  have h1 : S.card ≤ k := by
    have h2 : S ⊆ univ.biUnion fun c : Fin k => univ.filter fun i : ↥X =>
        (a (i, c)).val ≤ t.val ∧ t.val ≤ (b (i, c)).val := fun i hi => by
      obtain ⟨c, hc⟩ := (mem_filter.1 hi).2
      exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨mem_univ _, hc⟩⟩
    refine (card_le_card h2).trans (card_biUnion_le.trans ((sum_le_sum fun c _ =>
      card_le_one.2 fun i hi i' hi' => ?_).trans (by simp)))
    have e1 := (mem_filter.1 hi).2; have e2 := (mem_filter.1 hi').2
    exact h t c i i' e1.1 e1.2 e2.1 e2.2
  have h2 := le_rowTop s (A := S.image Subtype.val) (k := k) (card_image_le.trans h1)
  rwa [sum_image fun _ _ _ _ h => Subtype.ext h] at h2

theorem rowTop_le_card (s : Diagram) (k : ℕ) : rowTop s k ≤ s.card := by
  obtain ⟨A, _, h⟩ := exists_rowTop s k
  rw [h, sum_rowSize]; exact card_le_card (filter_subset _ _)

/-- The number of tableaux whose random shape has much longer rows than the diagram. -/
theorem bad_count (hs : skew s) (X : Finset ℕ) {k u : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hu : (k : ℝ) * (u - 1) ≤ ε / 2 * s.card) (hn : 0 < s.card) :
    (((tabs s).filter fun f => (rowTop s k : ℝ) + ε * s.card ≤ topSum (V f) k).card : ℝ) *
        pw s.card (s.filter fun p => p.1 ∉ X).card X (rowSize s) ≤
      ((LX (s.filter fun p => p.1 ∉ X)).filter fun L => u ≤ rowSize (shp (rows L)) 0).card +
        ((s.card : ℝ) + 1) ^ (2 * (X.card * k)) * Real.exp (-((ε / 2) ^ 2 / 4) * s.card) *
          nx (s.filter fun p => p.1 ∉ X) := by
  set Y := s.filter fun p => p.1 ∉ X with hY
  set r := pr X Y.card (rowSize s)
  set Bd := (tabs s).filter fun f => (rowTop s k : ℝ) + ε * s.card ≤ topSum (V f) k
  set LB := (LX Y).filter fun L => u ≤ rowSize (shp (rows L)) 0
  let T : ((↥X × Fin k → Fin (s.card + 1)) × (↥X × Fin k → Fin (s.card + 1))) →
      Finset (Fin s.card → Option ↥X) := fun ab =>
        Tl s.card r (Jt ab.1 ab.2) (((rowTop s k : ℝ) / s.card + ε / 2) * s.card)
  let fam := (univ : Finset ((↥X × Fin k → Fin (s.card + 1)) × (↥X × Fin k → Fin (s.card + 1)))).filter
    fun ab => Good ab.1 ab.2
  have hn' : (0 : ℝ) < s.card := by exact_mod_cast hn
  have h1 : Bd.card ≤ (Wd' s.card r).card * LB.card + ∑ ab ∈ fam, (T ab).card * nx Y := by
    have h2 : Bd.card ≤ ((Wd' s.card r) ×ˢ LB ∪ fam.biUnion fun ab => T ab ×ˢ LX Y).card := by
      refine card_le_card_of_injOn (fun f => (pat X f, res X f)) ?_ ?_
      · intro f hf
        obtain ⟨hf, hb⟩ := mem_filter.1 (mem_coe.1 hf)
        refine mem_coe.2 (mem_union.2 ?_)
        by_cases hV : u ≤ rowSize (shp (rows (res X f))) 0
        · exact Or.inl (mem_product.2 ⟨pat_mem X f, mem_filter.2 ⟨res_mem X hf, hV⟩⟩)
        · right
          obtain ⟨a, b, hg, hab⟩ := exists_family X f k
          refine mem_biUnion.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hg⟩, mem_product.2
            ⟨mem_filter.2 ⟨pat_mem X f, ?_⟩, res_mem X hf⟩⟩
          have h3 : (topSum (V f) k : ℝ) ≤ k * rowSize (shp (rows (res X f))) 0 +
              (univ.filter fun t => pat X f t ∈ Jt a b t).card := by exact_mod_cast hab
          have h4 : (rowSize (shp (rows (res X f))) 0 : ℝ) ≤ u - 1 := by
            have : rowSize (shp (rows (res X f))) 0 + 1 ≤ u := by omega
            have : ((rowSize (shp (rows (res X f))) 0 + 1 : ℕ) : ℝ) ≤ u := by exact_mod_cast this
            push_cast at this; linarith
          have h5 := (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg k)).trans hu
          rw [add_mul, div_mul_cancel₀ _ hn'.ne']
          have h6 : (topSum (V f) k : ℝ) - ε / 2 * s.card ≤
              (univ.filter fun t => pat X f t ∈ Jt a b t).card := by linarith
          refine le_trans (by linarith) (h6.trans (le_of_eq ?_))
          congr!
      · intro f hf f' hf' e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact pat_res_inj hs X (mem_filter.1 (mem_coe.1 hf)).1 (mem_filter.1 (mem_coe.1 hf')).1 e1 e2
    refine h2.trans ((card_union_le _ _).trans (Nat.add_le_add (card_product _ _).le ?_))
    refine card_biUnion_le.trans (sum_le_sum fun ab _ => ?_)
    rw [card_product, nx_eq]
  have hpw : 0 ≤ pw s.card Y.card X (rowSize s) :=
    mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  have hr : ∑ o, r o = s.card := sum_pr s X
  have h2 : ((Wd' s.card r).card : ℝ) * pw s.card Y.card X (rowSize s) ≤ 1 := by
    rw [← prod_pr]; exact words_le hr
  have h3 : ∀ ab ∈ fam, ((T ab).card : ℝ) * pw s.card Y.card X (rowSize s) ≤
      Real.exp (-((ε / 2) ^ 2 / 4) * s.card) := fun ab hab => by
    rw [← prod_pr]
    refine word_tail hr (fun t => Jt ab.1 ab.2 t) (by positivity) (by linarith) ?_ (by positivity)
      fun t => ?_
    · rw [div_le_one hn']; exact_mod_cast rowTop_le_card s k
    · rw [div_mul_cancel₀ _ hn'.ne']
      exact_mod_cast (mem_filter.1 hab).2.sum_le Y.card t
  have h4 : (fam.card : ℝ) ≤ ((s.card : ℝ) + 1) ^ (2 * (X.card * k)) := by
    have : fam.card ≤ (s.card + 1) ^ (2 * (X.card * k)) := by
      refine (card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_coe, two_mul, pow_add]
    exact_mod_cast this
  have h5 : (Bd.card : ℝ) ≤ (Wd' s.card r).card * LB.card + ∑ ab ∈ fam, (T ab).card * (nx Y : ℝ) := by
    exact_mod_cast h1
  calc _ ≤ ((Wd' s.card r).card * LB.card + ∑ ab ∈ fam, (T ab).card * (nx Y : ℝ)) *
          pw s.card Y.card X (rowSize s) := mul_le_mul_of_nonneg_right h5 hpw
    _ = ((Wd' s.card r).card * pw s.card Y.card X (rowSize s)) * LB.card +
          ∑ ab ∈ fam, ((T ab).card * pw s.card Y.card X (rowSize s)) * (nx Y : ℝ) := by
        rw [add_mul, sum_mul]; congr 1
        · ring
        · exact sum_congr rfl fun _ _ => by ring
    _ ≤ 1 * LB.card + ∑ _ab ∈ fam, Real.exp (-((ε / 2) ^ 2 / 4) * s.card) * (nx Y : ℝ) := by
        gcongr with ab hab
        exact h3 ab hab
    _ ≤ _ := by
        rw [one_mul, sum_const, nsmul_eq_mul, ← mul_assoc]
        gcongr

end BksSkewNormality
