/-
Adapted from pmaster's Lean proof of the Lassalle refinement (Apache-2.0).
https://github.com/lefttosolve2/open-math-agents/blob/7d1633914c8c93173906c5541d67d887a6c3c6d7/proofs/arxiv-1809.01340.lean
See lean/LICENSE-formalpedia for the Apache 2.0 terms.
Ported to Lean 4.35. Uses the existing catalogue definitions and certificates.
The Bernstein stencil, box coverage and finite-row framework are due to
Cinna Davis, solved-conjectures #466 (MIT).
-/

import Mathlib.Tactic
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Data.List.Count

-- Module: StackSortSplit
namespace LassalleCombBridge

/-- Exact upstream West stack-sorting map. -/
def stackSort : List ℕ → List ℕ → List ℕ
  | [], st => st
  | x :: xs, st => st.takeWhile (· < x) ++ stackSort xs (x :: st.dropWhile (· < x))

lemma takeWhile_all_lt (m : ℕ) : ∀ (st : List ℕ), (∀ y ∈ st, y < m) →
    st.takeWhile (· < m) = st
  | [], _ => rfl
  | y :: ys, h => by
    have hy : decide (y < m) = true := decide_eq_true (h y List.mem_cons_self)
    simp [List.takeWhile, hy, takeWhile_all_lt m ys (fun z hz => h z (List.mem_cons_of_mem _ hz))]

lemma dropWhile_all_lt (m : ℕ) : ∀ (st : List ℕ), (∀ y ∈ st, y < m) →
    st.dropWhile (· < m) = []
  | [], _ => rfl
  | y :: ys, h => by
    have hy : decide (y < m) = true := decide_eq_true (h y List.mem_cons_self)
    simp [List.dropWhile, hy, dropWhile_all_lt m ys (fun z hz => h z (List.mem_cons_of_mem _ hz))]

lemma mem_dropWhile_imp {p : ℕ → Bool} {z : ℕ} : ∀ {st : List ℕ}, z ∈ st.dropWhile p → z ∈ st
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [List.dropWhile] at h
    split at h
    · exact List.mem_cons_of_mem y (mem_dropWhile_imp h)
    · exact h

lemma takeWhile_append_ge {x m : ℕ} (hxm : x ≤ m) : ∀ (st : List ℕ),
    (st ++ [m]).takeWhile (· < x) = st.takeWhile (· < x)
  | [] => by
    have hm : decide (m < x) = false := decide_eq_false (by omega)
    simp [List.takeWhile, hm]
  | y :: ys => by
    by_cases hy : y < x
    · simp [List.takeWhile, decide_eq_true hy, takeWhile_append_ge hxm ys]
    · simp [List.takeWhile, decide_eq_false hy]

lemma dropWhile_append_ge {x m : ℕ} (hxm : x ≤ m) : ∀ (st : List ℕ),
    (st ++ [m]).dropWhile (· < x) = st.dropWhile (· < x) ++ [m]
  | [] => by
    have hm : decide (m < x) = false := decide_eq_false (by omega)
    simp [List.dropWhile, hm]
  | y :: ys => by
    by_cases hy : y < x
    · simp [List.dropWhile, decide_eq_true hy, dropWhile_append_ge hxm ys]
    · simp [List.dropWhile, decide_eq_false hy]

lemma stackSort_append_cons_max {m : ℕ} :
    ∀ (L R st : List ℕ), (∀ x ∈ L, x < m) → (∀ y ∈ st, y < m) →
      stackSort (L ++ m :: R) st = stackSort L st ++ stackSort R [m]
  | [], R, st, _, hst => by
    simp only [List.nil_append, stackSort, takeWhile_all_lt m st hst, dropWhile_all_lt m st hst]
  | x :: xs, R, st, hL, hst => by
    have hx : x < m := hL x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z < m := fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hst' : ∀ z ∈ x :: st.dropWhile (· < x), z < m := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact hst z (mem_dropWhile_imp hz')
    rw [List.cons_append, stackSort, stackSort, stackSort_append_cons_max xs R _ hxs hst', List.append_assoc]

lemma stackSort_bottom_max {m : ℕ} :
    ∀ (R st : List ℕ), (∀ x ∈ R, x < m) → (∀ y ∈ st, y < m) →
      stackSort R (st ++ [m]) = stackSort R st ++ [m]
  | [], st, _, _ => rfl
  | x :: xs, st, hR, hst => by
    have hx : x < m := hR x List.mem_cons_self
    have hxs : ∀ z ∈ xs, z < m := fun z hz => hR z (List.mem_cons_of_mem _ hz)
    have hst' : ∀ z ∈ x :: st.dropWhile (· < x), z < m := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact hst z (mem_dropWhile_imp hz')
    rw [stackSort, takeWhile_append_ge hx.le, dropWhile_append_ge hx.le, ← List.cons_append,
        stackSort_bottom_max xs _ hxs hst', stackSort, List.append_assoc]

/-- Fundamental West splitting theorem: splitting at the strict maximum `m` yields
    `stackSort (L ++ m :: R) [] = stackSort L [] ++ stackSort R [] ++ [m]`. -/
theorem stackSort_split_max {m : ℕ} (L R : List ℕ)
    (hL : ∀ x ∈ L, x < m) (hR : ∀ x ∈ R, x < m) :
    stackSort (L ++ m :: R) [] = stackSort L [] ++ stackSort R [] ++ [m] := by
  have h1 := stackSort_append_cons_max L R [] hL (by intro _ h; nomatch h)
  have h2 := stackSort_bottom_max R [] hR (by intro _ h; nomatch h)
  simp only [List.nil_append] at h2
  rw [h1, h2, List.append_assoc]

/-- Stack-sorting preserves multiset / permutation equivalence (`List.Perm`). -/
theorem stackSort_perm : ∀ (xs st : List ℕ), (stackSort xs st).Perm (xs ++ st)
  | [], st => by simp [stackSort]
  | x :: xs, st => by
    simp only [stackSort]
    let t := st.takeWhile (· < x)
    let d := st.dropWhile (· < x)
    have ih : (stackSort xs (x :: d)).Perm (xs ++ (x :: d)) := stackSort_perm xs (x :: d)
    have h1 : (t ++ stackSort xs (x :: d)).Perm (t ++ (xs ++ (x :: d))) := ih.append_left t
    have h2 : (xs ++ (x :: d)).Perm (x :: (xs ++ d)) := List.perm_middle
    have h3 : (t ++ (x :: (xs ++ d))).Perm (x :: (t ++ (xs ++ d))) := List.perm_middle
    have h4 : (t ++ (xs ++ d)).Perm (xs ++ (t ++ d)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right d
    have h5 : t ++ d = st := List.takeWhile_append_dropWhile
    refine h1.trans ((h2.append_left t).trans (h3.trans (List.Perm.cons x ?_)))
    simpa [t, d, h5] using h4


end LassalleCombBridge

-- Module: StackSortCount
namespace LassalleCombBridge

private lemma headI_mem_of_ne_nil {xs : List ℕ} (h : xs ≠ []) : xs.headI ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons x _ => exact List.mem_cons_self

private lemma getLast_mem_drop :
    ∀ (xs : List ℕ) (h : xs ≠ []) (j : ℕ), j < xs.length → xs.getLast h ∈ xs.drop j
  | [], h, _, _ => absurd rfl h
  | [x], _, j, hj => by
    have hj0 : j = 0 := by simp at hj; exact hj
    subst hj0; simp
  | x :: y :: ys, _, 0, _ => by
    simp only [List.drop_zero]
    exact List.getLast_mem (List.cons_ne_nil _ _)
  | x :: y :: ys, _, j + 1, hj => by
    simp only [List.drop_succ_cons, List.getLast_cons (List.cons_ne_nil y ys)]
    exact getLast_mem_drop (y :: ys) (List.cons_ne_nil y ys) j (by simp only [List.length_cons] at hj ⊢; omega)

private lemma nat_single_le_sum (f : ℕ → ℕ) :
    ∀ (n j : ℕ), j < n → f j ≤ ∑ i ∈ Finset.range n, f i
  | 0, _, hj => nomatch hj
  | n + 1, j, hj => by
    rw [Finset.sum_range_succ]
    by_cases hjn : j = n
    · subst hjn; omega
    · have := nat_single_le_sum f n j (by omega)
      omega

private lemma nat_add_le_sum (f : ℕ → ℕ) :
    ∀ (n i j : ℕ), i < n → j < n → i ≠ j → f i + f j ≤ ∑ k ∈ Finset.range n, f k
  | 0, _, _, hi, _, _ => nomatch hi
  | n + 1, i, j, hi, hj, hne => by
    rw [Finset.sum_range_succ]
    by_cases hin : i = n
    · rw [hin]
      have := nat_single_le_sum f n j (by omega)
      omega
    · by_cases hjn : j = n
      · rw [hjn]
        have := nat_single_le_sum f n i (by omega)
        omega
      · have := nat_add_le_sum f n i j (by omega) (by omega) hne
        omega

private lemma nat_mul_eq_one {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  match a, b with
  | 0, _ => simp at h
  | _, 0 => simp at h
  | 1, 1 => exact ⟨rfl, rfl⟩
  | 1, b + 2 => simp at h
  | a + 2, 1 => simp at h
  | a + 2, b + 2 =>
    have : 2 * 2 ≤ (a + 2) * (b + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- Recursive preimage count (West fertility) on distinct-label words. -/
def fertility (xs : List ℕ) : ℕ :=
  if h : xs = [] then 1
  else
    let body := xs.dropLast
    let m := xs.getLast h
    if body.all (fun z => decide (z < m)) then
      ((List.range (body.length + 1)).attach.map fun ⟨i, _⟩ =>
        have _ : (body.take i).length < xs.length := by
          rw [List.length_take]
          simp only [body, List.length_dropLast]
          have := List.length_pos_of_ne_nil h
          omega
        have _ : (body.drop i).length < xs.length := by
          rw [List.length_drop]
          simp only [body, List.length_dropLast]
          have := List.length_pos_of_ne_nil h
          omega
        fertility (body.take i) * fertility (body.drop i)).sum
    else 0
termination_by xs.length

theorem fertility_nil : fertility [] = 1 := by
  rw [fertility, dite_eq_left rfl]

private theorem list_range_map_sum_nat (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

theorem fertility_snoc_of_lt (body : List ℕ) (m : ℕ) (hlt : ∀ z ∈ body, z < m) :
    fertility (body ++ [m]) =
      ∑ i ∈ Finset.range (body.length + 1), fertility (body.take i) * fertility (body.drop i) := by
  have hne : body ++ [m] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  rw [fertility, dite_eq_right hne]
  dsimp only
  have hall : ((body ++ [m]).dropLast.all fun z => decide (z < (body ++ [m]).getLast hne)) = true := by
    simp only [List.dropLast_concat, List.getLast_concat]
    exact List.all_eq_true.mpr fun z hz => decide_eq_true (hlt z hz)
  rw [ite_eq_left hall]
  have hmap : ∀ (l : List ℕ) (f : ℕ → ℕ), (l.attach.map fun x => f x.val) = l.map f := by
    intro l f; simp
  rw [hmap _ (fun i => fertility ((body ++ [m]).dropLast.take i) * fertility ((body ++ [m]).dropLast.drop i))]
  simp only [List.dropLast_concat]
  exact list_range_map_sum_nat (fun i => fertility (body.take i) * fertility (body.drop i))
    (body.length + 1)

theorem fertility_snoc_of_not_lt (body : List ℕ) (m : ℕ) (hnlt : ¬ ∀ z ∈ body, z < m) :
    fertility (body ++ [m]) = 0 := by
  have hne : body ++ [m] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  rw [fertility, dite_eq_right hne]
  dsimp only
  simp only [List.dropLast_concat, List.getLast_concat]
  have hall : ¬ (body.all fun z => decide (z < m)) = true := by
    intro h
    apply hnlt
    intro z hz
    exact of_decide_eq_true (List.all_eq_true.mp h z hz)
  rw [ite_eq_right hall]

theorem fertility_single (x : ℕ) : fertility [x] = 1 := by
  have h := fertility_snoc_of_lt [] x (by intro _ hz; nomatch hz)
  simpa [fertility_nil] using h

/-- Inductive lonely-tree decomposition of uniquely sorted words. -/
inductive IsLonely : List ℕ → Prop
  | single (x : ℕ) : IsLonely [x]
  | node {τ μ : List ℕ} {m : ℕ} :
      IsLonely τ → IsLonely μ →
      (∀ z ∈ τ ++ μ, z < m) →
      (∃ x ∈ τ, μ.headI < x) →
      IsLonely (τ ++ μ ++ [m])

theorem IsLonely.ne_nil {xs : List ℕ} (h : IsLonely xs) : xs ≠ [] := by
  cases h <;> simp

theorem IsLonely.length_odd {xs : List ℕ} (h : IsLonely xs) : xs.length % 2 = 1 := by
  induction h with
  | single _ => rfl
  | node _ _ _ _ ih1 ih2 =>
    simp only [List.length_append, List.length_singleton]
    omega

theorem IsLonely.last_gt_of_mem {xs : List ℕ} (h : IsLonely xs) :
    ∀ {y : ℕ}, (∃ x ∈ xs, y < x) → y < xs.getLast h.ne_nil := by
  induction h with
  | single x =>
    intro y ⟨z, hz, hyz⟩
    simp only [List.mem_singleton] at hz
    subst hz; simpa using hyz
  | @node τ μ m _ _ hlt _ _ _ =>
    intro y ⟨z, hz, hyz⟩
    have hlast : (τ ++ μ ++ [m]).getLast (by simp) = m := List.getLast_concat
    rw [hlast]
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with (h1 | h2) | rfl
    · exact lt_trans hyz (hlt z (List.mem_append_left _ h1))
    · exact lt_trans hyz (hlt z (List.mem_append_right _ h2))
    · exact hyz

/-- Universal prefix-annihilation lemma: appending any nonempty prefix of a lonely word `μ`
    after a nonempty word `sig` with `max(sig) > head(μ)` yields zero fertility. -/
theorem fertility_append_take_eq_zero {μ : List ℕ} (hμ : IsLonely μ) :
    ∀ (sig : List ℕ) (k : ℕ), sig ≠ [] → 1 ≤ k → k ≤ μ.length →
      (∃ x ∈ sig, μ.headI < x) → fertility (sig ++ μ.take k) = 0 := by
  induction hμ with
  | single y =>
    intro sig k _ hk1 hk2 ⟨x, hx, hyx⟩
    have hk : k = 1 := by simp at hk2; omega
    subst hk
    have htk : ([y] : List ℕ).take 1 = [y] := rfl
    rw [htk]
    apply fertility_snoc_of_not_lt sig y
    intro hall
    have hy : y < x := by simpa using hyx
    exact Nat.lt_irrefl x (lt_trans (hall x hx) hy)
  | @node τ ν m hτ hν hlt hgt ihτ ihν =>
    intro sig k hsig hk1 hk2 hmax
    have hτne := hτ.ne_nil
    have hhead : (τ ++ ν ++ [m]).headI = τ.headI := by
      cases τ with
      | nil => contradiction
      | cons a as => rfl
    rw [hhead] at hmax
    by_cases hk_τ : k ≤ τ.length
    · have htake : (τ ++ ν ++ [m]).take k = τ.take k := by
        rw [List.append_assoc, List.take_append_of_le_length hk_τ]
      rw [htake]
      exact ihτ sig k hsig hk1 hk_τ hmax
    · by_cases hk_τν : k ≤ (τ ++ ν).length
      · have htake : (τ ++ ν ++ [m]).take k = τ ++ ν.take (k - τ.length) := by
          rw [List.take_append_of_le_length hk_τν, List.take_append,
              List.take_of_length_le (by omega)]
        rw [htake, ← List.append_assoc]
        apply ihν (sig ++ τ) (k - τ.length) (List.append_ne_nil_of_left_ne_nil hsig _) (by omega)
          (by simp at hk_τν; omega)
        obtain ⟨x, hx, hνx⟩ := hgt
        exact ⟨x, List.mem_append_right _ hx, hνx⟩
      · have hk_all : k = (τ ++ ν ++ [m]).length := by simp at hk_τν hk2 ⊢; omega
        rw [hk_all, List.take_length]
        have hassoc : sig ++ (τ ++ ν ++ [m]) = (sig ++ (τ ++ ν)) ++ [m] := by simp [List.append_assoc]
        rw [hassoc]
        by_cases hsig_lt : ∀ z ∈ sig ++ (τ ++ ν), z < m
        · rw [fertility_snoc_of_lt _ m hsig_lt]
          apply Finset.sum_eq_zero
          intro j hj
          have hj' := Finset.mem_range.mp hj
          by_cases hj_left : j < (sig ++ τ).length
          · have hdrop : (sig ++ (τ ++ ν)).drop j = ((sig ++ τ).drop j) ++ ν := by
              rw [← List.append_assoc, List.drop_append_of_le_length hj_left.le]
            rw [hdrop]
            have hne_sub : (sig ++ τ).drop j ≠ [] := by
              intro hemp
              have := List.drop_eq_nil_iff.mp hemp
              omega
            have hgl : (sig ++ τ).getLast (List.append_ne_nil_of_right_ne_nil _ hτne) = τ.getLast hτne :=
              List.getLast_append_of_ne_nil _ hτne
            have hlast_mem : τ.getLast hτne ∈ (sig ++ τ).drop j := by
              rw [← hgl]
              exact getLast_mem_drop (sig ++ τ) _ j hj_left
            have hlast_gt : ν.headI < τ.getLast hτne := hτ.last_gt_of_mem hgt
            have hz := ihν ((sig ++ τ).drop j) ν.length hne_sub
              (List.length_pos_of_ne_nil hν.ne_nil) le_rfl
              ⟨τ.getLast hτne, hlast_mem, hlast_gt⟩
            rw [List.take_length] at hz
            rw [hz, mul_zero]
          · have hle_sig : sig.length ≤ j := by simp at hj_left; omega
            have htake : (sig ++ (τ ++ ν)).take j = sig ++ (τ ++ ν).take (j - sig.length) := by
              rw [List.take_append, List.take_of_length_le hle_sig]
            rw [htake]
            by_cases hj_τν : j - sig.length ≤ τ.length
            · have heq_τ : j - sig.length = τ.length := by simp at hj_left; omega
              rw [heq_τ, List.take_append_of_le_length le_rfl, List.take_length]
              have hz := ihτ sig τ.length hsig
                (List.length_pos_of_ne_nil hτne) le_rfl hmax
              rw [List.take_length] at hz
              rw [hz, zero_mul]
            · have htake2 : (τ ++ ν).take (j - sig.length) = τ ++ ν.take (j - sig.length - τ.length) := by
                rw [List.take_append, List.take_of_length_le (by omega)]
              rw [htake2, ← List.append_assoc]
              have hz := ihν (sig ++ τ) (j - sig.length - τ.length)
                (List.append_ne_nil_of_left_ne_nil hsig _) (by omega)
                (by simp at hj'; omega)
                (let ⟨x, hx, hνx⟩ := hgt; ⟨x, List.mem_append_right _ hx, hνx⟩)
              rw [hz, zero_mul]
        · exact fertility_snoc_of_not_lt _ m hsig_lt

/-- Every lonely word has fertility 1 (every cut except `j = |τ|` vanishes!). -/
theorem IsLonely.fertility_eq_one {xs : List ℕ} (h : IsLonely xs) : fertility xs = 1 := by
  induction h with
  | single x => exact fertility_single x
  | @node τ μ m hτ hμ hlt hgt ihτ ihμ =>
    rw [fertility_snoc_of_lt (τ ++ μ) m hlt]
    rw [Finset.sum_eq_single τ.length]
    · simp [ihτ, ihμ]
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      by_cases hj_lt : j < τ.length
      · have hdrop : (τ ++ μ).drop j = (τ.drop j) ++ μ := List.drop_append_of_le_length hj_lt.le
        rw [hdrop]
        have hne_sub : τ.drop j ≠ [] := by
          intro hemp
          have := List.drop_eq_nil_iff.mp hemp
          omega
        have hlast_mem : τ.getLast hτ.ne_nil ∈ τ.drop j :=
          getLast_mem_drop τ hτ.ne_nil j hj_lt
        have hlast_gt : μ.headI < τ.getLast hτ.ne_nil := hτ.last_gt_of_mem hgt
        have hz := fertility_append_take_eq_zero hμ (τ.drop j) μ.length hne_sub
          (List.length_pos_of_ne_nil hμ.ne_nil) le_rfl ⟨τ.getLast hτ.ne_nil, hlast_mem, hlast_gt⟩
        rw [List.take_length] at hz
        rw [hz, mul_zero]
      · have hj_gt : τ.length < j := by omega
        have htake : (τ ++ μ).take j = τ ++ μ.take (j - τ.length) := by
          rw [List.take_append, List.take_of_length_le hj_gt.le]
        rw [htake]
        have hz := fertility_append_take_eq_zero hμ τ (j - τ.length) hτ.ne_nil (by omega)
          (by simp at hj'; omega) hgt
        rw [hz, zero_mul]
    · intro hmem
      exfalso; apply hmem; simp

/-- Complementary lower-bound lemma: if `∀ x ∈ τ, x < head(μ)`, then `fertility (τ ++ μ) ≥ 1`. -/
theorem fertility_append_pos_of_lt {μ : List ℕ} (hμ : IsLonely μ) :
    ∀ (τ : List ℕ), 1 ≤ fertility τ → (∀ x ∈ τ, x < μ.headI) → 1 ≤ fertility (τ ++ μ) := by
  induction hμ with
  | single y =>
    intro τ hτ hlt
    have hy : ∀ z ∈ τ, z < y := fun z hz => by simpa using hlt z hz
    rw [fertility_snoc_of_lt τ y hy]
    have hterm := nat_single_le_sum (fun i => fertility (τ.take i) * fertility (τ.drop i))
      (τ.length + 1) τ.length (by omega)
    simp only [List.take_length, List.drop_length, fertility_nil, mul_one] at hterm
    exact le_trans hτ hterm
  | @node α β m hα hβ hlt_m _ ihα _ =>
    intro τ hτ hlt
    have hαne := hα.ne_nil
    have hhead : (α ++ β ++ [m]).headI = α.headI := by
      cases α with
      | nil => contradiction
      | cons a as => rfl
    rw [hhead] at hlt
    have hhead_mem : α.headI ∈ α := headI_mem_of_ne_nil hαne
    have hhead_lt_m : α.headI < m := hlt_m _ (List.mem_append_left _ hhead_mem)
    have hall_m : ∀ z ∈ τ ++ (α ++ β), z < m := by
      intro z hz
      rcases List.mem_append.mp hz with hzτ | hzαβ
      · exact lt_trans (hlt z hzτ) hhead_lt_m
      · exact hlt_m z hzαβ
    have hassoc : τ ++ (α ++ β ++ [m]) = (τ ++ (α ++ β)) ++ [m] := by simp [List.append_assoc]
    rw [hassoc, fertility_snoc_of_lt _ m hall_m]
    let idx := (τ ++ α).length
    have hterm := nat_single_le_sum
      (fun i => fertility ((τ ++ (α ++ β)).take i) * fertility ((τ ++ (α ++ β)).drop i))
      ((τ ++ (α ++ β)).length + 1) idx (by simp [idx])
    have htake : (τ ++ (α ++ β)).take idx = τ ++ α := by
      simp [idx, ← List.append_assoc]
    have hdrop : (τ ++ (α ++ β)).drop idx = β := by
      simp [idx, ← List.append_assoc]
    rw [htake, hdrop, hβ.fertility_eq_one, mul_one] at hterm
    exact le_trans (ihα τ hτ hlt) hterm

/-- Exact characterization of `fertility xs = 1` on nonempty distinct-label words:
    even-length words never have fertility 1, and odd-length words have fertility 1 iff `IsLonely`. -/
theorem isLonely_of_fertility_eq_one :
    ∀ (n : ℕ) (xs : List ℕ), xs.length = n → xs.Nodup → xs ≠ [] → fertility xs = 1 → IsLonely xs := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hlen hnd hne hf1
    have hsnoc : xs.dropLast ++ [xs.getLast hne] = xs := List.dropLast_append_getLast hne
    set body := xs.dropLast
    set m := xs.getLast hne
    rw [← hsnoc] at hf1 hnd hlen ⊢
    by_cases hbody : body = []
    · rw [hbody, List.nil_append]
      exact IsLonely.single m
    · by_cases hlt : ∀ z ∈ body, z < m
      · rw [fertility_snoc_of_lt body m hlt] at hf1
        have hsum_ne : ∑ i ∈ Finset.range (body.length + 1),
            fertility (body.take i) * fertility (body.drop i) ≠ 0 := by
          rw [hf1]; decide
        obtain ⟨j, hj_mem, hj_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have hj_lt_bound := Finset.mem_range.mp hj_mem
        have hall_zero : ∀ i < body.length + 1, i ≠ j →
            fertility (body.take i) * fertility (body.drop i) = 0 := by
          intro i hi hne_ij
          have hpair := nat_add_le_sum (fun k => fertility (body.take k) * fertility (body.drop k))
            (body.length + 1) i j hi hj_lt_bound hne_ij
          omega
        have hj_eq1 : fertility (body.take j) * fertility (body.drop j) = 1 := by
          have hle := nat_single_le_sum (fun k => fertility (body.take k) * fertility (body.drop k))
            (body.length + 1) j hj_lt_bound
          omega
        have htake1 : fertility (body.take j) = 1 := (nat_mul_eq_one hj_eq1).1
        have hdrop1 : fertility (body.drop j) = 1 := (nat_mul_eq_one hj_eq1).2
        have hj_ne_zero : j ≠ 0 := by
          intro hj0; subst hj0
          simp only [List.drop_zero] at hdrop1
          have hz := hall_zero body.length (by omega)
            (Nat.ne_of_gt (List.length_pos_of_ne_nil hbody))
          simp [List.take_length, List.drop_length, fertility_nil, hdrop1] at hz
        have hj_ne_len : j ≠ body.length := by
          intro hjl; subst hjl
          simp only [List.take_length] at htake1
          have hz := hall_zero 0 (by omega)
            (Nat.ne_of_lt (List.length_pos_of_ne_nil hbody))
          simp [List.take_zero, List.drop_zero, fertility_nil, htake1] at hz
        have hnd_body : body.Nodup := (List.nodup_append.mp hnd).1
        have hτ_ne : body.take j ≠ [] := by
          intro hemp
          have := List.take_eq_nil_iff.mp hemp
          rcases this with h0 | hb0 <;> contradiction
        have hμ_ne : body.drop j ≠ [] := by
          intro hemp
          have := List.drop_eq_nil_iff.mp hemp
          omega
        have hτ_lonely : IsLonely (body.take j) :=
          ih (body.take j).length (by simp at hlen ⊢; omega) (body.take j) rfl
            (hnd_body.sublist (List.take_sublist _ _)) hτ_ne htake1
        have hμ_lonely : IsLonely (body.drop j) :=
          ih (body.drop j).length (by simp at hlen ⊢; omega) (body.drop j) rfl
            (hnd_body.sublist (List.drop_sublist _ _)) hμ_ne hdrop1
        have hgt : ∃ x ∈ body.take j, (body.drop j).headI < x := by
          by_contra hnot_gt
          have hstrict : ∀ x ∈ body.take j, x < (body.drop j).headI := by
            intro x hx
            have hle : x ≤ (body.drop j).headI := Nat.le_of_not_lt fun hlt' => hnot_gt ⟨x, hx, hlt'⟩
            have hmem_h : (body.drop j).headI ∈ body.drop j := headI_mem_of_ne_nil hμ_ne
            have hdisj : x ≠ (body.drop j).headI := by
              have hsplit_nd : (body.take j ++ body.drop j).Nodup := by
                simpa [List.take_append_drop] using hnd_body
              exact (List.nodup_append.mp hsplit_nd).2.2 x hx _ hmem_h
            omega
          have hb_pos : 1 ≤ fertility (body.take j ++ body.drop j) :=
            fertility_append_pos_of_lt hμ_lonely (body.take j) (by omega) hstrict
          rw [List.take_append_drop] at hb_pos
          have hz0 := hall_zero 0 (by omega) hj_ne_zero.symm
          simp only [List.take_zero, List.drop_zero, fertility_nil, one_mul] at hz0
          omega
        have hcat : body = body.take j ++ body.drop j := (List.take_append_drop j body).symm
        rw [hcat]
        exact IsLonely.node hτ_lonely hμ_lonely (by rwa [← hcat]) hgt
      · rw [fertility_snoc_of_not_lt body m hlt] at hf1
        omega

/-- Main lonely-tree biconditional: on any nonempty distinct-label word,
    West fertility is 1 if and only if the word belongs to `IsLonely`. -/
theorem fertility_eq_one_iff_isLonely {xs : List ℕ} (hnd : xs.Nodup) (hne : xs ≠ []) :
    fertility xs = 1 ↔ IsLonely xs :=
  ⟨isLonely_of_fertility_eq_one xs.length xs rfl hnd hne, IsLonely.fertility_eq_one⟩

/-- Unique-split corollary for `IsLonely`: if `τ ++ μ ++ [m]` is lonely (`IsLonely τ`, `IsLonely μ`),
    no other split of `τ ++ μ` into two lonely words exists. -/
theorem lonely_split_unique {τ₁ μ₁ τ₂ μ₂ : List ℕ}
    (hτ₁ : IsLonely τ₁) (hμ₁ : IsLonely μ₁) (hgt₁ : ∃ x ∈ τ₁, μ₁.headI < x)
    (hτ₂ : IsLonely τ₂) (hμ₂ : IsLonely μ₂)
    (heq : τ₁ ++ μ₁ = τ₂ ++ μ₂) : τ₁ = τ₂ ∧ μ₁ = μ₂ := by
  have hlen : τ₁.length = τ₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- τ₁.length < τ₂.length: τ₂ = (τ₁ ++ μ₁).take τ₂.length = τ₁ ++ μ₁.take (τ₂.length - τ₁.length)
      have htk : (τ₁ ++ μ₁).take τ₂.length = τ₂ := by
        rw [heq, List.take_append_of_le_length le_rfl, List.take_length]
      rw [List.take_append, List.take_of_length_le hlt.le] at htk
      have hz := fertility_append_take_eq_zero hμ₁ τ₁ (τ₂.length - τ₁.length) hτ₁.ne_nil
        (by omega) (by have := congrArg List.length heq; simp at this; omega) hgt₁
      rw [htk, hτ₂.fertility_eq_one] at hz
      exact one_ne_zero hz
    · -- τ₂.length < τ₁.length: μ₂ = (τ₁.drop τ₂.length) ++ μ₁
      have hdr : (τ₁ ++ μ₁).drop τ₂.length = μ₂ := by
        rw [heq, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
      rw [List.drop_append_of_le_length hgt.le] at hdr
      have hne_sub : τ₁.drop τ₂.length ≠ [] := by
        intro hemp; have := List.drop_eq_nil_iff.mp hemp; omega
      have hlast_mem : τ₁.getLast hτ₁.ne_nil ∈ τ₁.drop τ₂.length :=
        getLast_mem_drop τ₁ hτ₁.ne_nil τ₂.length hgt
      have hlast_gt : μ₁.headI < τ₁.getLast hτ₁.ne_nil := hτ₁.last_gt_of_mem hgt₁
      have hz := fertility_append_take_eq_zero hμ₁ (τ₁.drop τ₂.length) μ₁.length hne_sub
        (List.length_pos_of_ne_nil hμ₁.ne_nil) le_rfl ⟨τ₁.getLast hτ₁.ne_nil, hlast_mem, hlast_gt⟩
      rw [List.take_length, hdr, hμ₂.fertility_eq_one] at hz
      exact one_ne_zero hz
  exact List.append_inj heq hlen

end LassalleCombBridge

-- Module: StackSortPermsBridge
namespace LassalleCombBridge

private lemma append_cons_inj_of_not_mem {m : ℕ} :
    ∀ {L₁ R₁ L₂ R₂ : List ℕ}, m ∉ L₁ → m ∉ L₂ →
      L₁ ++ m :: R₁ = L₂ ++ m :: R₂ → L₁ = L₂ ∧ R₁ = R₂
  | [], R₁, [], R₂, _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.2⟩
  | [], _, y :: ys, _, _, hm₂, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hm₂
  | x :: xs, _, [], _, hm₁, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd (h.1.symm ▸ List.mem_cons_self) hm₁
  | x :: xs, R₁, y :: ys, R₂, hm₁, hm₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨rfl, rfl⟩ := append_cons_inj_of_not_mem
      (fun hm => hm₁ (List.mem_cons_of_mem _ hm))
      (fun hm => hm₂ (List.mem_cons_of_mem _ hm)) hrest
    exact ⟨rfl, rfl⟩

private lemma exists_max_of_ne_nil :
    ∀ (xs : List ℕ), xs ≠ [] → ∃ M ∈ xs, ∀ z ∈ xs, z ≤ M
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun z hz => by simp at hz; omega⟩
  | x :: y :: ys, _ => by
    obtain ⟨M, hM_mem, hM_ge⟩ := exists_max_of_ne_nil (y :: ys) (List.cons_ne_nil _ _)
    by_cases hx : M ≤ x
    · exact ⟨x, List.mem_cons_self, fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_rfl
        · exact le_trans (hM_ge z hz') hx⟩
    · exact ⟨M, List.mem_cons_of_mem _ hM_mem, fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact hM_ge z hz'⟩

private lemma stackSort_eq_snoc_imp_lt {σ body : List ℕ} {m : ℕ}
    (hnd : (body ++ [m]).Nodup) (hperm : σ.Perm (body ++ [m]))
    (hsort : stackSort σ [] = body ++ [m]) : ∀ z ∈ body, z < m := by
  have hne_bm : body ++ [m] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hσ_ne : σ ≠ [] := by
    intro h0; subst h0; exact hne_bm hperm.symm.eq_nil
  have hσ_nd : σ.Nodup := hperm.nodup_iff.mpr hnd
  obtain ⟨M, hM_mem, hM_ge⟩ := exists_max_of_ne_nil σ hσ_ne
  obtain ⟨L, R, rfl⟩ := List.append_of_mem hM_mem
  have hnd_L_MR := List.nodup_append.mp hσ_nd
  have hnd_MR := List.nodup_cons.mp hnd_L_MR.2.1
  have hL_lt : ∀ x ∈ L, x < M := by
    intro x hx
    have hle := hM_ge x (List.mem_append_left _ hx)
    have hne : x ≠ M := hnd_L_MR.2.2 x hx M List.mem_cons_self
    omega
  have hR_lt : ∀ x ∈ R, x < M := by
    intro x hx
    have hle := hM_ge x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hne : x ≠ M := fun heq => hnd_MR.1 (heq ▸ hx)
    omega
  have hsp := stackSort_split_max L R hL_lt hR_lt
  rw [hsort] at hsp
  have hlast_eq : (body ++ [m]).getLast hne_bm =
      (stackSort L [] ++ stackSort R [] ++ [M]).getLast
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
    simp only [hsp]
  rw [List.getLast_concat, List.getLast_concat] at hlast_eq
  subst hlast_eq
  have hbm_nd := List.nodup_append.mp hnd
  intro z hz
  have hz_σ : z ∈ L ++ m :: R := hperm.symm.subset (List.mem_append_left _ hz)
  have hle := hM_ge z hz_σ
  have hne : z ≠ m := hbm_nd.2.2 z hz m List.mem_cons_self
  omega

/-- Finset of permutations of `π` whose stack-sort image is `π`. -/
def preimageSet (π : List ℕ) : Finset (List ℕ) :=
  π.permutations.toFinset.filter (fun σ => stackSort σ [] = π)

private lemma filter_permutations_length_eq_card (π : List ℕ) (hnd : π.Nodup) :
    (π.permutations.filter (fun σ => stackSort σ [] = π)).length = (preimageSet π).card := by
  have hnd_f : (π.permutations.filter (fun σ => stackSort σ [] = π)).Nodup :=
    (List.nodup_permutations π hnd).filter _
  rw [← List.toFinset_card_of_nodup hnd_f]
  congr 1
  ext σ
  simp [preimageSet]

private theorem preimageSet_card_eq_fertility_aux :
    ∀ (n : ℕ) (π : List ℕ), π.length = n → π.Nodup → (preimageSet π).card = fertility π := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro π hlen hnd
    by_cases hne : π = []
    · subst hne
      rw [fertility_nil]
      have heq : preimageSet [] = {[]} := by
        ext σ
        simp only [preimageSet, List.permutations_nil, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_filter, Finset.mem_singleton, insert_empty_eq]
        exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
      rw [heq, Finset.card_singleton]
    · have hsnoc : π.dropLast ++ [π.getLast hne] = π := List.dropLast_append_getLast hne
      set body := π.dropLast
      set m := π.getLast hne
      rw [← hsnoc] at hnd hlen ⊢
      by_cases hlt : ∀ z ∈ body, z < m
      · rw [fertility_snoc_of_lt body m hlt]
        have hbody_nd : body.Nodup := (List.nodup_append.mp hnd).1
        let S := (Finset.range (body.length + 1)).sigma fun i =>
          preimageSet (body.take i) ×ˢ preimageSet (body.drop i)
        have hcard_bij : S.card = (preimageSet (body ++ [m])).card := by
          refine Finset.card_bij (fun x _ => x.2.1 ++ m :: x.2.2) ?_ ?_ ?_
          · rintro ⟨i, L, R⟩ hx
            simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
              preimageSet, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hx ⊢
            obtain ⟨hi, ⟨hL_perm, hL_sort⟩, ⟨hR_perm, hR_sort⟩⟩ := hx
            have hL_lt : ∀ z ∈ L, z < m := fun z hz =>
              hlt z (List.take_sublist i body |>.subset (hL_perm.subset hz))
            have hR_lt : ∀ z ∈ R, z < m := fun z hz =>
              hlt z (List.drop_sublist i body |>.subset (hR_perm.subset hz))
            refine ⟨?_, ?_⟩
            · have hp1 : (L ++ m :: R).Perm (body.take i ++ m :: body.drop i) :=
                hL_perm.append (List.Perm.cons m hR_perm)
              have hp2 : (body.take i ++ m :: body.drop i).Perm
                  (body.take i ++ (body.drop i ++ [m])) :=
                List.Perm.append_left (body.take i)
                  (List.perm_append_singleton m (body.drop i)).symm
              refine hp1.trans ?_
              simpa [← List.append_assoc, List.take_append_drop] using hp2
            · rw [stackSort_split_max L R hL_lt hR_lt, hL_sort, hR_sort, List.take_append_drop]
          · rintro ⟨i₁, L₁, R₁⟩ hx₁ ⟨i₂, L₂, R₂⟩ hx₂ heq
            dsimp only at heq
            simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
              preimageSet, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hx₁ hx₂
            have hm₁ : m ∉ L₁ := fun hm =>
              Nat.lt_irrefl m (hlt m (List.take_sublist i₁ body |>.subset (hx₁.2.1.1.subset hm)))
            have hm₂ : m ∉ L₂ := fun hm =>
              Nat.lt_irrefl m (hlt m (List.take_sublist i₂ body |>.subset (hx₂.2.1.1.subset hm)))
            obtain ⟨rfl, rfl⟩ := append_cons_inj_of_not_mem hm₁ hm₂ heq
            have hlen₁ : L₁.length = i₁ := by
              rw [hx₁.2.1.1.length_eq, List.length_take_of_le (by omega)]
            have hlen₂ : L₁.length = i₂ := by
              rw [hx₂.2.1.1.length_eq, List.length_take_of_le (by omega)]
            have hi_eq : i₁ = i₂ := hlen₁.symm.trans hlen₂
            subst hi_eq
            rfl
          · intro σ hσ
            simp only [preimageSet, Finset.mem_filter, List.mem_toFinset,
              List.mem_permutations] at hσ
            obtain ⟨hσ_perm, hσ_sort⟩ := hσ
            have hm_mem : m ∈ σ := hσ_perm.symm.subset (List.mem_append_right _ List.mem_cons_self)
            obtain ⟨L, R, rfl⟩ := List.append_of_mem hm_mem
            have hσ_nd : (L ++ m :: R).Nodup := hσ_perm.nodup_iff.mpr hnd
            have hnd_L_MR := List.nodup_append.mp hσ_nd
            have hnd_MR := List.nodup_cons.mp hnd_L_MR.2.1
            have hL_lt : ∀ x ∈ L, x < m := by
              intro x hx
              have hx_bm : x ∈ body ++ [m] := hσ_perm.subset (List.mem_append_left _ hx)
              rcases List.mem_append.mp hx_bm with hxb | hxm
              · exact hlt x hxb
              · simp only [List.mem_singleton] at hxm
                exact absurd hxm (hnd_L_MR.2.2 x hx m List.mem_cons_self)
            have hR_lt : ∀ x ∈ R, x < m := by
              intro x hx
              have hx_bm : x ∈ body ++ [m] :=
                hσ_perm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
              rcases List.mem_append.mp hx_bm with hxb | hxm
              · exact hlt x hxb
              · simp only [List.mem_singleton] at hxm
                exact absurd (hxm ▸ hx) hnd_MR.1
            rw [stackSort_split_max L R hL_lt hR_lt] at hσ_sort
            have hbody_eq : stackSort L [] ++ stackSort R [] = body :=
              (List.append_inj_left' hσ_sort rfl)
            have hL_sperm : (stackSort L []).Perm L := by
              simpa using stackSort_perm L []
            have hR_sperm : (stackSort R []).Perm R := by
              simpa using stackSort_perm R []
            let i := L.length
            have hsL_len : (stackSort L []).length = i := hL_sperm.length_eq
            have hi_le : i ≤ body.length := by
              rw [← hbody_eq, List.length_append, hsL_len]; omega
            have hL_eq : stackSort L [] = body.take i := by
              rw [← hbody_eq, List.take_append_of_le_length (by omega),
                  ← hsL_len, List.take_length]
            have hR_eq : stackSort R [] = body.drop i := by
              rw [← hbody_eq, List.drop_append_of_le_length (by omega),
                  ← hsL_len, List.drop_length, List.nil_append]
            refine ⟨⟨i, L, R⟩, ?_, rfl⟩
            simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
              preimageSet, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
            refine ⟨by omega, ⟨?_, hL_eq⟩, ⟨?_, hR_eq⟩⟩
            · exact hL_sperm.symm.trans (hL_eq ▸ List.Perm.refl _)
            · exact hR_sperm.symm.trans (hR_eq ▸ List.Perm.refl _)
        rw [← hcard_bij]
        simp only [S, Finset.card_sigma, Finset.card_product]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hc1 := ih (body.take i).length (by simp at hlen ⊢; omega) (body.take i) rfl
          (hbody_nd.sublist (List.take_sublist _ _))
        have hc2 := ih (body.drop i).length (by simp at hlen ⊢; omega) (body.drop i) rfl
          (hbody_nd.sublist (List.drop_sublist _ _))
        rw [hc1, hc2]
      · rw [fertility_snoc_of_not_lt body m hlt]
        suffices h_emp : preimageSet (body ++ [m]) = ∅ by rw [h_emp, Finset.card_empty]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        simp only [preimageSet, Finset.mem_filter, List.mem_toFinset,
          List.mem_permutations] at hσ
        exact hlt (stackSort_eq_snoc_imp_lt hnd hσ.1 hσ.2)

/-- For any distinct-label word `π`, the number of permutations of `π` sorting to `π` is `fertility π`. -/
theorem permutations_preimage_count_eq_fertility {π : List ℕ} (hnd : π.Nodup) :
    (π.permutations.filter (fun σ => stackSort σ [] = π)).length = fertility π := by
  rw [filter_permutations_length_eq_card π hnd]
  exact preimageSet_card_eq_fertility_aux π.length π rfl hnd

/-- Exact upstream `perms` definition. -/
def perms (n : ℕ) : List (List ℕ) := (List.range' 1 n).permutations

/-- Bridge #1: For every `π ∈ perms n`, the upstream filter count equals `fertility π`. -/
theorem perms_preimage_count_eq_fertility {n : ℕ} {π : List ℕ} (hπ : π ∈ perms n) :
    ((perms n).filter (fun σ => stackSort σ [] = π)).length = fertility π := by
  have hperm : π.Perm (List.range' 1 n) := List.mem_permutations.mp hπ
  have hnd_r : (List.range' 1 n).Nodup := List.nodup_range'
  have hnd_π : π.Nodup := hperm.nodup_iff.mpr hnd_r
  have hp_list : (perms n).Perm π.permutations := hperm.symm.permutations
  rw [(hp_list.filter (fun σ => stackSort σ [] = π)).length_eq]
  exact permutations_preimage_count_eq_fertility hnd_π

end LassalleCombBridge

-- Module: LonelyOrderIso
namespace LassalleCombBridge

open Classical

private lemma map_eq_self {f : ℕ → ℕ} : ∀ {xs : List ℕ}, (∀ a ∈ xs, f a = a) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x List.mem_cons_self,
        map_eq_self fun a ha => h a (List.mem_cons_of_mem _ ha)]

/-- Exact upstream `A` definition inside `LassalleCombBridge`. -/
def combA (k ℓ : ℕ) : ℕ :=
  ((perms (2 * k + 1)).filter (fun π => π.head? = some ℓ ∧
    ((perms (2 * k + 1)).filter (fun σ => stackSort σ [] = π)).length = 1)).length

/-- Lonely permutations of `1 .. 2k+1` starting with `a + 1`. -/
noncomputable def lonelyStartSet (k a : ℕ) : Finset (List ℕ) :=
  (perms (2 * k + 1)).toFinset.filter (fun π => π.head? = some (a + 1) ∧ IsLonely π)

/-- All lonely permutations of `1 .. 2j+1`. -/
noncomputable def lonelyAllSet (j : ℕ) : Finset (List ℕ) :=
  (perms (2 * j + 1)).toFinset.filter (fun π => IsLonely π)

theorem combA_eq_lonelyStartSet_card (k a : ℕ) :
    combA k (a + 1) = (lonelyStartSet k a).card := by
  unfold combA lonelyStartSet
  have hnd : (perms (2 * k + 1)).Nodup := List.nodup_permutations _ List.nodup_range'
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext π
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
  constructor
  · rintro ⟨hπ, hhead, hf1⟩
    have hperm : π.Perm (List.range' 1 (2 * k + 1)) := List.mem_permutations.mp hπ
    have hπ_nd : π.Nodup := hperm.nodup_iff.mpr List.nodup_range'
    have hπ_ne : π ≠ [] := by
      intro h0; have := hperm.length_eq; simp [h0] at this
    rw [perms_preimage_count_eq_fertility hπ] at hf1
    exact ⟨hπ, hhead, (fertility_eq_one_iff_isLonely hπ_nd hπ_ne).mp hf1⟩
  · rintro ⟨hπ, hhead, hlon⟩
    rw [perms_preimage_count_eq_fertility hπ]
    exact ⟨hπ, hhead, hlon.fertility_eq_one⟩

theorem lonelyAllSet_card_eq_sum (j : ℕ) :
    (lonelyAllSet j).card = ∑ t ∈ Finset.range (2 * j + 1), (lonelyStartSet j t).card := by
  let S := (Finset.range (2 * j + 1)).sigma fun t => lonelyStartSet j t
  have hbij : S.card = (lonelyAllSet j).card := by
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · rintro ⟨t, π⟩ hx
      simp only [S, Finset.mem_sigma, lonelyStartSet, lonelyAllSet, Finset.mem_filter] at hx ⊢
      exact ⟨hx.2.1, hx.2.2.2⟩
    · rintro ⟨t₁, π₁⟩ hx₁ ⟨t₂, π₂⟩ hx₂ heq
      dsimp only at heq; subst heq
      simp only [S, Finset.mem_sigma, lonelyStartSet, Finset.mem_filter] at hx₁ hx₂
      have h12 : some (t₁ + 1) = some (t₂ + 1) := hx₁.2.2.1.symm.trans hx₂.2.2.1
      simp only [Option.some.injEq] at h12
      have ht : t₁ = t₂ := by omega
      subst ht; rfl
    · intro π hπ
      simp only [lonelyAllSet, Finset.mem_filter, List.mem_toFinset, perms,
        List.mem_permutations] at hπ
      obtain ⟨hperm, hlon⟩ := hπ
      cases π with
      | nil => exact absurd rfl hlon.ne_nil
      | cons x xs =>
        have hx_mem : x ∈ List.range' 1 (2 * j + 1) := hperm.subset List.mem_cons_self
        simp only [List.mem_range'_1] at hx_mem
        refine ⟨⟨x - 1, x :: xs⟩, ?_, rfl⟩
        simp only [S, Finset.mem_sigma, Finset.mem_range, lonelyStartSet, Finset.mem_filter,
          List.mem_toFinset, perms, List.mem_permutations]
        exact ⟨by omega, hperm, by simp [show x - 1 + 1 = x by omega], hlon⟩
  rw [← hbij, Finset.card_sigma]

/-- `IsLonely` is preserved by any map strictly monotone on the word's elements. -/
theorem IsLonely.map_of_strictMonoOn {xs : List ℕ} (h : IsLonely xs) {f : ℕ → ℕ}
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, a < b ↔ f a < f b) : IsLonely (xs.map f) := by
  induction h with
  | single x => exact IsLonely.single (f x)
  | @node τ μ m hτ hμ hlt hgt ihτ ihμ =>
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine IsLonely.node
      (ihτ fun a ha b hb => hf a (by simp [ha]) b (by simp [hb]))
      (ihμ fun a ha b hb => hf a (by simp [ha]) b (by simp [hb])) ?_ ?_
    · rw [← List.map_append]
      intro z' hz'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
      exact (hf z (List.mem_append_left _ hz) m (by simp)).mp (hlt z hz)
    · obtain ⟨x, hx, hμx⟩ := hgt
      have hμ_ne := hμ.ne_nil
      have hhead : (μ.map f).headI = f μ.headI := by
        cases μ with
        | nil => contradiction
        | cons y ys => rfl
      have hμ_mem : μ.headI ∈ μ := by
        cases μ with
        | nil => contradiction
        | cons y ys => exact List.mem_cons_self
      rw [hhead]
      exact ⟨f x, List.mem_map_of_mem hx,
        (hf μ.headI (by simp [hμ_mem]) x (by simp [hx])).mp hμx⟩

/-- 1-based rank of `y` inside a finite set `S`. -/
def rankIn (S : Finset ℕ) (y : ℕ) : ℕ := (S.filter (· < y)).card + 1

theorem rankIn_strictMonoOn (S : Finset ℕ) {a b : ℕ} (ha : a ∈ S) (_hb : b ∈ S) :
    a < b ↔ rankIn S a < rankIn S b := by
  constructor
  · intro hab
    have hsub : S.filter (· < a) ⊂ S.filter (· < b) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hab⟩
      · have ha_in : a ∈ S.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
        rw [← heq, Finset.mem_filter] at ha_in
        exact Nat.lt_irrefl a ha_in.2
    have hlt := Finset.card_lt_card hsub
    unfold rankIn; omega
  · intro hr
    by_contra hnot
    have hba : b ≤ a := by omega
    have hsub : S.filter (· < b) ⊆ S.filter (· < a) := fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 hba⟩
    have hle := Finset.card_le_card hsub
    unfold rankIn at hr; omega

theorem rankIn_injOn (S : Finset ℕ) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (heq : rankIn S a = rankIn S b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd ((rankIn_strictMonoOn S ha hb).mp h) (by omega)
  · exact h
  · exact absurd ((rankIn_strictMonoOn S hb ha).mp h) (by omega)

theorem image_rankIn_eq (S : Finset ℕ) {n : ℕ} (hc : S.card = n) :
    S.image (rankIn S) = (List.range' 1 n).toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have hsub : S.filter (· < a) ⊆ S.erase a := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
      exact ⟨by omega, hx.1⟩
    have hle : (S.filter (· < a)).card ≤ S.card - 1 :=
      (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem ha])
    have hpos : 0 < n := by rw [← hc]; exact Finset.card_pos.mpr ⟨a, ha⟩
    simp only [List.mem_toFinset, List.mem_range'_1, rankIn]; omega
  · rw [List.toFinset_card_of_nodup List.nodup_range', List.length_range',
        Finset.card_image_of_injOn, hc]
    intro a ha b hb heq
    exact rankIn_injOn S ha hb heq

/-- Inverse of `rankIn S` on `1 .. S.card`. -/
noncomputable def unrankIn (S : Finset ℕ) (z : ℕ) : ℕ :=
  if hz : z ∈ S.image (rankIn S) then Classical.choose (Finset.mem_image.mp hz) else 0

theorem unrankIn_mem_and_eq (S : Finset ℕ) {n : ℕ} (hc : S.card = n) {z : ℕ}
    (hz : z ∈ List.range' 1 n) : unrankIn S z ∈ S ∧ rankIn S (unrankIn S z) = z := by
  have hz' : z ∈ S.image (rankIn S) := by
    rw [image_rankIn_eq S hc]; exact List.mem_toFinset.mpr hz
  unfold unrankIn
  rw [dite_eq_left hz']
  exact Classical.choose_spec (Finset.mem_image.mp hz')

theorem unrankIn_rankIn (S : Finset ℕ) {a : ℕ} (ha : a ∈ S) :
    unrankIn S (rankIn S a) = a := by
  have hz : rankIn S a ∈ S.image (rankIn S) := Finset.mem_image_of_mem _ ha
  have hspec : unrankIn S (rankIn S a) ∈ S ∧ rankIn S (unrankIn S (rankIn S a)) = rankIn S a := by
    unfold unrankIn; rw [dite_eq_left hz]; exact Classical.choose_spec (Finset.mem_image.mp hz)
  exact rankIn_injOn S hspec.1 ha hspec.2

/-- Lonely permutations of an arbitrary finite label set `S` starting with `x₀`. -/
noncomputable def lonelyStartOn (S : Finset ℕ) (x₀ : ℕ) : Finset (List ℕ) :=
  S.toList.permutations.toFinset.filter (fun π => π.head? = some x₀ ∧ IsLonely π)

/-- All lonely permutations of an arbitrary finite label set `S`. -/
noncomputable def lonelyAllOn (S : Finset ℕ) : Finset (List ℕ) :=
  S.toList.permutations.toFinset.filter (fun π => IsLonely π)

theorem mem_toList_permutations_iff {S : Finset ℕ} {π : List ℕ} :
    π ∈ S.toList.permutations.toFinset ↔ π.Nodup ∧ ∀ x, x ∈ π ↔ x ∈ S := by
  simp only [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hp
    exact ⟨hp.nodup_iff.mpr (Finset.nodup_toList S),
      fun x => hp.mem_iff.trans (Finset.mem_toList)⟩
  · rintro ⟨hnd, hmem⟩
    rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList S)]
    intro x; exact (hmem x).trans (Finset.mem_toList).symm

/-- Order-isomorphism invariance of total lonely count on any `(2j + 1)`-element set `S`. -/
theorem lonelyAllOn_card {S : Finset ℕ} {j : ℕ} (hc : S.card = 2 * j + 1) :
    (lonelyAllOn S).card = (lonelyAllSet j).card := by
  refine Finset.card_bij' (fun π _ => π.map (rankIn S)) (fun π₀ _ => π₀.map (unrankIn S))
    ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [lonelyAllOn, Finset.mem_filter, mem_toList_permutations_iff] at hπ
    obtain ⟨⟨hnd, hmem⟩, hlon⟩ := hπ
    simp only [lonelyAllSet, Finset.mem_filter, List.mem_toFinset, perms, List.mem_permutations]
    have hmap_nd : (π.map (rankIn S)).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd]
      intro a ha b hb heq
      exact rankIn_injOn S ((hmem a).mp ha) ((hmem b).mp hb) heq
    have hperm : (π.map (rankIn S)).Perm (List.range' 1 (2 * j + 1)) := by
      rw [List.perm_ext_iff_of_nodup hmap_nd List.nodup_range']
      intro z
      rw [← List.mem_toFinset (l := List.range' 1 (2 * j + 1)), ← image_rankIn_eq S hc]
      simp [hmem]
    refine ⟨hperm, hlon.map_of_strictMonoOn fun a ha b hb =>
      rankIn_strictMonoOn S ((hmem a).mp ha) ((hmem b).mp hb)⟩
  · intro π₀ hπ₀
    simp only [lonelyAllSet, Finset.mem_filter, List.mem_toFinset, perms,
      List.mem_permutations] at hπ₀
    obtain ⟨hperm, hlon⟩ := hπ₀
    have hnd₀ : π₀.Nodup := hperm.nodup_iff.mpr List.nodup_range'
    simp only [lonelyAllOn, Finset.mem_filter, mem_toList_permutations_iff]
    have hmap_nd : (π₀.map (unrankIn S)).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd₀]
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := unrankIn_mem_and_eq S hc (hperm.subset hz₁)
      have h2 := unrankIn_mem_and_eq S hc (hperm.subset hz₂)
      rw [← h1.2, ← h2.2, heq]
    have hsub : (π₀.map (unrankIn S)).toFinset ⊆ S := by
      intro a ha
      simp only [List.mem_toFinset, List.mem_map] at ha
      obtain ⟨z, hz, rfl⟩ := ha
      exact (unrankIn_mem_and_eq S hc (hperm.subset hz)).1
    have heq_set : (π₀.map (unrankIn S)).toFinset = S := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [List.toFinset_card_of_nodup hmap_nd, List.length_map, hperm.length_eq,
          List.length_range', hc]
    refine ⟨⟨hmap_nd, fun x => by rw [← List.mem_toFinset, heq_set]⟩,
      hlon.map_of_strictMonoOn fun z₁ hz₁ z₂ hz₂ => ?_⟩
    have h1 := unrankIn_mem_and_eq S hc (hperm.subset hz₁)
    have h2 := unrankIn_mem_and_eq S hc (hperm.subset hz₂)
    rw [rankIn_strictMonoOn S h1.1 h2.1, h1.2, h2.2]
  · intro π hπ
    simp only [lonelyAllOn, Finset.mem_filter, mem_toList_permutations_iff] at hπ
    rw [List.map_map]
    exact map_eq_self fun a ha => unrankIn_rankIn S (hπ.1.2 a |>.mp ha)
  · intro π₀ hπ₀
    simp only [lonelyAllSet, Finset.mem_filter, List.mem_toFinset, perms,
      List.mem_permutations] at hπ₀
    rw [List.map_map]
    exact map_eq_self fun z hz => (unrankIn_mem_and_eq S hc (hπ₀.1.subset hz)).2

/-- Order-isomorphism invariance of first-entry lonely count on any `(2i + 1)`-element set `S`. -/
theorem lonelyStartOn_card {S : Finset ℕ} {i x₀ : ℕ} (hc : S.card = 2 * i + 1) (hx₀ : x₀ ∈ S) :
    (lonelyStartOn S x₀).card = (lonelyStartSet i ((S.filter (· < x₀)).card)).card := by
  set p := (S.filter (· < x₀)).card
  have hr₀ : rankIn S x₀ = p + 1 := rfl
  refine Finset.card_bij' (fun π _ => π.map (rankIn S)) (fun π₀ _ => π₀.map (unrankIn S))
    ?_ ?_ ?_ ?_
  · intro π hπ
    have hall : π ∈ lonelyAllOn S := by
      simp only [lonelyStartOn, lonelyAllOn, Finset.mem_filter] at hπ ⊢
      exact ⟨hπ.1, hπ.2.2⟩
    simp only [lonelyStartOn, Finset.mem_filter, mem_toList_permutations_iff] at hπ
    obtain ⟨⟨hnd, hmem⟩, hhead, hlon⟩ := hπ
    simp only [lonelyStartSet, Finset.mem_filter, List.mem_toFinset, perms, List.mem_permutations]
    have hmap_nd : (π.map (rankIn S)).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd]
      intro a ha b hb heq
      exact rankIn_injOn S ((hmem a).mp ha) ((hmem b).mp hb) heq
    have hperm : (π.map (rankIn S)).Perm (List.range' 1 (2 * i + 1)) := by
      rw [List.perm_ext_iff_of_nodup hmap_nd List.nodup_range']
      intro z
      rw [← List.mem_toFinset (l := List.range' 1 (2 * i + 1)), ← image_rankIn_eq S hc]
      simp [hmem]
    have hh : (π.map (rankIn S)).head? = some (p + 1) := by
      rw [List.head?_map, hhead, Option.map_some, hr₀]
    exact ⟨hperm, hh, hlon.map_of_strictMonoOn fun a ha b hb =>
      rankIn_strictMonoOn S ((hmem a).mp ha) ((hmem b).mp hb)⟩
  · intro π₀ hπ₀
    simp only [lonelyStartSet, Finset.mem_filter, List.mem_toFinset, perms,
      List.mem_permutations] at hπ₀
    obtain ⟨hperm, hhead, hlon⟩ := hπ₀
    have hnd₀ : π₀.Nodup := hperm.nodup_iff.mpr List.nodup_range'
    simp only [lonelyStartOn, Finset.mem_filter, mem_toList_permutations_iff]
    have hmap_nd : (π₀.map (unrankIn S)).Nodup := by
      rw [List.nodup_map_iff_inj_on hnd₀]
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := unrankIn_mem_and_eq S hc (hperm.subset hz₁)
      have h2 := unrankIn_mem_and_eq S hc (hperm.subset hz₂)
      rw [← h1.2, ← h2.2, heq]
    have hsub : (π₀.map (unrankIn S)).toFinset ⊆ S := by
      intro a ha
      simp only [List.mem_toFinset, List.mem_map] at ha
      obtain ⟨z, hz, rfl⟩ := ha
      exact (unrankIn_mem_and_eq S hc (hperm.subset hz)).1
    have heq_set : (π₀.map (unrankIn S)).toFinset = S := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [List.toFinset_card_of_nodup hmap_nd, List.length_map, hperm.length_eq,
          List.length_range', hc]
    have hh : (π₀.map (unrankIn S)).head? = some x₀ := by
      rw [List.head?_map, hhead, Option.map_some, ← hr₀, unrankIn_rankIn S hx₀]
    refine ⟨⟨hmap_nd, fun x => by rw [← List.mem_toFinset, heq_set]⟩, hh,
      hlon.map_of_strictMonoOn fun z₁ hz₁ z₂ hz₂ => ?_⟩
    have h1 := unrankIn_mem_and_eq S hc (hperm.subset hz₁)
    have h2 := unrankIn_mem_and_eq S hc (hperm.subset hz₂)
    rw [rankIn_strictMonoOn S h1.1 h2.1, h1.2, h2.2]
  · intro π hπ
    simp only [lonelyStartOn, Finset.mem_filter, mem_toList_permutations_iff] at hπ
    rw [List.map_map]
    exact map_eq_self fun a ha => unrankIn_rankIn S (hπ.1.2 a |>.mp ha)
  · intro π₀ hπ₀
    simp only [lonelyStartSet, Finset.mem_filter, List.mem_toFinset, perms,
      List.mem_permutations] at hπ₀
    rw [List.map_map]
    exact map_eq_self fun z hz => (unrankIn_mem_and_eq S hc (hπ₀.1.subset hz)).2

end LassalleCombBridge
