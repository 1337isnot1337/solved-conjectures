import Definitions.Def_Prove2MeDukesSigned

set_option maxHeartbeats 4000000


/-!
# Signed involutions: definitions and the two-step recurrence

The definitions are those of the mission goal for Dukes, Conjecture 4.1(iv),(v).
`gf n p x` is the sum of `x ^ lenD w` over the signed involutions of rank `n` whose
number of negative entries is congruent to `p` modulo two.  `gf_rec` is the
recurrence obtained by looking at the image of the last letter.
-/

namespace DukesSignedInvolutions

open Finset

/-- A permutation with a set of negative positions. -/
abbrev Window (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- The window squares to the identity. -/
def invol {n : ℕ} (w : Window n) : Prop :=
  ∀ i, w.1 (w.1 i) = i ∧ w.2 (w.1 i) = w.2 i

/-- The signed entry in position `i`. -/
def entry {n : ℕ} (w : Window n) (i : Fin n) : ℤ :=
  let v : ℤ := ((w.1 i).val : ℤ) + 1
  if w.2 i then -v else v

/-- The number of negative entries. -/
def negatives {n : ℕ} (w : Window n) : ℕ :=
  (univ.filter fun i => w.2 i = true).card

/-- Inversions plus pairs with negative sum. -/
def lenD {n : ℕ} (w : Window n) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ entry w p.2 < entry w p.1).card +
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ entry w p.1 + entry w p.2 < 0).card

/-- Weak unimodality. -/
def oneMode (a : ℕ → ℕ) : Prop :=
  ∃ m, (∀ j < m, a j ≤ a (j+1)) ∧ ∀ j ≥ m, a (j+1) ≤ a j

open Classical in
/-- The number of signed involutions with sign parity `p` and length `k`. -/
noncomputable def freq (n p k : ℕ) : ℕ :=
  (univ.filter fun w : Window n =>
    invol w ∧ negatives w % 2 = p ∧ lenD w = k).card

open Classical in
/-- The signed involutions whose number of negative entries is `p` modulo two. -/
noncomputable def sect (n p : ℕ) : Finset (Window n) :=
  univ.filter fun w => invol w ∧ negatives w % 2 = p

lemma mem_sect {n p : ℕ} {w : Window n} :
    w ∈ sect n p ↔ invol w ∧ negatives w % 2 = p := by
  simp [sect]

/-- Generating function of one sign sector. -/
noncomputable def gf {R : Type*} [CommSemiring R] (n p : ℕ) (x : R) : R :=
  ∑ w ∈ sect n p, x ^ lenD w

/-! ### The length as a sum over pairs -/

/-- Contribution of the pair of positions `i < j`. -/
def pairW {n : ℕ} (w : Window n) (i j : Fin n) : ℕ :=
  if i < j then (if w.1 j < w.1 i then 1 else if w.2 j then 2 else 0) else 0

lemma lenD_eq_sum {n : ℕ} (w : Window n) : lenD w = ∑ i, ∑ j, pairW w i j := by
  unfold lenD
  rw [card_filter, card_filter, ← sum_add_distrib, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold pairW
  by_cases hij : i < j
  swap
  · simp [hij]
  have hne : (w.1 i).val ≠ (w.1 j).val := fun h =>
    hij.ne (w.1.injective (Fin.ext h))
  simp only [hij, true_and, ite_true, entry, Fin.lt_def]
  generalize (w.1 i).val = A at hne ⊢
  generalize (w.1 j).val = B at hne ⊢
  rcases lt_or_gt_of_ne hne with h | h <;> cases w.2 i <;> cases w.2 j <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> omega

/-! ### Extending by a fixed last letter -/

def fixFun {n : ℕ} (f : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun i => (f i).castSucc)

def fixSign {n : ℕ} (s : Fin n → Bool) (b : Bool) : Fin (n+1) → Bool :=
  Fin.lastCases b s

@[simp] lemma fixFun_last {n : ℕ} (f : Fin n → Fin n) : fixFun f (Fin.last n) = Fin.last n := by
  simp [fixFun]
@[simp] lemma fixFun_cast {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    fixFun f i.castSucc = (f i).castSucc := by simp [fixFun]
@[simp] lemma fixSign_last {n : ℕ} (s : Fin n → Bool) (b) : fixSign s b (Fin.last n) = b := by
  simp [fixSign]
@[simp] lemma fixSign_cast {n : ℕ} (s : Fin n → Bool) (b) (i : Fin n) :
    fixSign s b i.castSucc = s i := by simp [fixSign]

lemma fixFun_invol {n : ℕ} {f : Fin n → Fin n} (hf : Function.Involutive f) :
    Function.Involutive (fixFun f) := by
  intro i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [hf i]

/-! ### Extending by a transposition with the last letter -/

def swapFun {n : ℕ} (r : Fin (n+1)) (f : Fin n → Fin n) : Fin (n+2) → Fin (n+2) :=
  Fin.lastCases r.castSucc
    (Fin.succAboveCases r (Fin.last (n+1)) (fun i => (r.succAbove (f i)).castSucc))

def swapSign {n : ℕ} (r : Fin (n+1)) (s : Fin n → Bool) (b : Bool) : Fin (n+2) → Bool :=
  Fin.lastCases b (Fin.succAboveCases r b s)

@[simp] lemma swapFun_last {n : ℕ} (r : Fin (n+1)) (f : Fin n → Fin n) :
    swapFun r f (Fin.last (n+1)) = r.castSucc := by simp [swapFun]
@[simp] lemma swapFun_r {n : ℕ} (r : Fin (n+1)) (f : Fin n → Fin n) :
    swapFun r f r.castSucc = Fin.last (n+1) := by simp [swapFun]
@[simp] lemma swapFun_other {n : ℕ} (r : Fin (n+1)) (f : Fin n → Fin n) (i : Fin n) :
    swapFun r f (r.succAbove i).castSucc = (r.succAbove (f i)).castSucc := by simp [swapFun]
@[simp] lemma swapSign_last {n : ℕ} (r : Fin (n+1)) (s : Fin n → Bool) (b) :
    swapSign r s b (Fin.last (n+1)) = b := by simp [swapSign]
@[simp] lemma swapSign_r {n : ℕ} (r : Fin (n+1)) (s : Fin n → Bool) (b) :
    swapSign r s b r.castSucc = b := by simp [swapSign]
@[simp] lemma swapSign_other {n : ℕ} (r : Fin (n+1)) (s : Fin n → Bool) (b) (i : Fin n) :
    swapSign r s b (r.succAbove i).castSucc = s i := by simp [swapSign]

/-- Every letter of rank `n+2` is the last one, the partner `r`, or one of the others. -/
lemma cases3 {n : ℕ} (r : Fin (n+1)) {P : Fin (n+2) → Prop} (hl : P (Fin.last (n+1)))
    (hr : P r.castSucc) (ho : ∀ i : Fin n, P (r.succAbove i).castSucc) : ∀ x, P x := by
  intro x
  induction x using Fin.lastCases with
  | last => exact hl
  | cast x =>
    induction x using Fin.succAboveCases r with
    | x => exact hr
    | p i => exact ho i

lemma sum3 {n : ℕ} (r : Fin (n+1)) (g : Fin (n+2) → ℕ) :
    ∑ x, g x = g (Fin.last (n+1)) + g r.castSucc + ∑ i : Fin n, g (r.succAbove i).castSucc := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succAbove _ r]; ring

lemma swapFun_invol {n : ℕ} (r : Fin (n+1)) {f : Fin n → Fin n} (hf : Function.Involutive f) :
    Function.Involutive (swapFun r f) := by
  intro x
  induction x using cases3 r with
  | hl => simp
  | hr => simp
  | ho i => simp [hf i]

/-! ### Windows built from involutive maps -/

def fixW {n : ℕ} (w : Window n) (h : invol w) (b : Bool) : Window (n+1) :=
  (Function.Involutive.toPerm (fixFun w.1) (fixFun_invol fun i => (h i).1), fixSign w.2 b)

def swapW {n : ℕ} (r : Fin (n+1)) (b : Bool) (w : Window n) (h : invol w) : Window (n+2) :=
  (Function.Involutive.toPerm (swapFun r w.1) (swapFun_invol r fun i => (h i).1),
    swapSign r w.2 b)

@[simp] lemma fixW_perm {n : ℕ} (w : Window n) (h b i) : (fixW w h b).1 i = fixFun w.1 i := rfl
@[simp] lemma fixW_sign {n : ℕ} (w : Window n) (h b) : (fixW w h b).2 = fixSign w.2 b := rfl
@[simp] lemma swapW_perm {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h i) :
    (swapW r b w h).1 i = swapFun r w.1 i := rfl
@[simp] lemma swapW_sign {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h) :
    (swapW r b w h).2 = swapSign r w.2 b := rfl

lemma fixW_invol {n : ℕ} (w : Window n) (h : invol w) (b) : invol (fixW w h b) := by
  intro i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [h i]

lemma swapW_invol {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h : invol w) :
    invol (swapW r b w h) := by
  intro x
  induction x using cases3 r with
  | hl => simp
  | hr => simp
  | ho i => simp [h i]

lemma negatives_eq_sum {n : ℕ} (w : Window n) :
    negatives w = ∑ i, if w.2 i then 1 else 0 := by
  rw [negatives, card_filter]

lemma negatives_fixW {n : ℕ} (w : Window n) (h b) :
    negatives (fixW w h b) = negatives w + if b then 1 else 0 := by
  simp [negatives_eq_sum, Fin.sum_univ_castSucc]

lemma negatives_swapW {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h) :
    negatives (swapW r b w h) = negatives w + if b then 2 else 0 := by
  simp only [negatives_eq_sum, sum3 r, swapW_sign, swapSign_last, swapSign_r, swapSign_other]
  cases b <;> simp; omega

lemma lenD_fixW {n : ℕ} (w : Window n) (h b) :
    lenD (fixW w h b) = lenD w + if b then 2 * n else 0 := by
  have key : ∀ i j : Fin n, pairW (fixW w h b) i.castSucc j.castSucc = pairW w i j := by
    intro i j
    simp [pairW]
  have hl : ∀ j : Fin (n+1), pairW (fixW w h b) (Fin.last n) j = 0 := by
    intro j
    simp [pairW, not_lt.mpr (Fin.le_last j)]
  have hr : ∀ i : Fin n, pairW (fixW w h b) i.castSucc (Fin.last n) = if b then 2 else 0 := by
    intro i
    simp [pairW, Fin.castSucc_lt_last, not_lt.mpr (Fin.le_last _)]
  rw [lenD_eq_sum, lenD_eq_sum]
  simp only [Fin.sum_univ_castSucc (n := n), hl, key, hr, sum_const_zero, add_zero,
    sum_add_distrib]
  cases b <;> simp [mul_comm]

lemma card_below {n : ℕ} (r : Fin (n+1)) :
    (∑ i : Fin n, if i.castSucc < r then 1 else 0) = r.val := by
  rw [← card_filter]
  have : (univ.filter fun i : Fin n => i.castSucc < r).map Fin.valEmbedding = range r.val := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range,
      Fin.lt_def, Fin.val_castSucc]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by have := r.isLt; omega⟩, hx, rfl⟩
  simpa using congrArg card this

lemma lenD_swapW {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h : invol w) :
    lenD (swapW r b w h) =
      lenD w + (2 * (n - r.val) + 1 + if b then 4 * r.val else 0) := by
  set v := swapW r b w h with hv
  set c : ℕ := if b then 2 else 0 with hc
  have key : ∀ i j : Fin n,
      pairW v (r.succAbove i).castSucc (r.succAbove j).castSucc = pairW w i j := by
    intro i j
    simp [hv, pairW, Fin.succAbove_lt_succAbove_iff]
  have hll : ∀ x, pairW v (Fin.last (n+1)) x = 0 := by
    intro x; simp [pairW, not_lt.mpr (Fin.le_last x)]
  have hrr : pairW v r.castSucc r.castSucc = 0 := by simp [pairW]
  have hrl : pairW v r.castSucc (Fin.last (n+1)) = 1 := by
    simp [hv, pairW, Fin.castSucc_lt_last]
  have hro : ∀ j : Fin n, pairW v r.castSucc (r.succAbove j).castSucc =
      if j.castSucc < r then 0 else 1 := by
    intro j
    rcases lt_or_ge j.castSucc r with hj | hj
    · have : ¬ r < j.castSucc := not_lt.mpr hj.le
      simp [pairW, Fin.succAbove_of_castSucc_lt _ _ hj, hj, this]
    · have h2 : r.castSucc < (r.succAbove j).castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succAbove_of_le_castSucc _ _ hj]
        exact lt_of_le_of_lt hj Fin.castSucc_lt_succ
      simp only [pairW, h2, ite_true, hv, swapW_perm, swapFun_r, swapFun_other,
        Fin.castSucc_lt_last, if_neg (not_lt.mpr hj)]
  have hor : ∀ i : Fin n, pairW v (r.succAbove i).castSucc r.castSucc =
      if i.castSucc < r then c else 0 := by
    intro i
    rcases lt_or_ge i.castSucc r with hi | hi
    · have : ¬ Fin.last (n+1) < (r.succAbove (w.1 i)).castSucc := not_lt.mpr (Fin.le_last _)
      have h2 : (r.succAbove i).castSucc < r.castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succAbove_of_castSucc_lt _ _ hi]; exact hi
      simp only [pairW, h2, ite_true, hv, swapW_perm, swapFun_r, swapFun_other, swapW_sign,
        swapSign_r, this, ite_false, hi, hc]
    · have h2 : ¬ (r.succAbove i).castSucc < r.castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succAbove_of_le_castSucc _ _ hi, not_lt]
        exact (lt_of_le_of_lt hi Fin.castSucc_lt_succ).le
      simp only [pairW, h2, ite_false, if_neg (not_lt.mpr hi)]
  have hol : ∀ i : Fin n, pairW v (r.succAbove i).castSucc (Fin.last (n+1)) =
      if (w.1 i).castSucc < r then c else 1 := by
    intro i
    have h0 : (r.succAbove i).castSucc < Fin.last (n+1) := Fin.castSucc_lt_last _
    have hiff : r.castSucc < (r.succAbove (w.1 i)).castSucc ↔ ¬ (w.1 i).castSucc < r := by
      rw [Fin.castSucc_lt_castSucc_iff]
      rcases lt_or_ge (w.1 i).castSucc r with hi | hi
      · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
        exact ⟨fun h => absurd (h.trans hi) (lt_irrefl _), fun h => absurd hi h⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ hi]
        exact ⟨fun _ => not_lt.mpr hi, fun _ => lt_of_le_of_lt hi Fin.castSucc_lt_succ⟩
    simp only [pairW, h0, ite_true, hv, swapW_perm, swapFun_last, swapFun_other, swapW_sign,
      swapSign_last, hiff, hc]
    by_cases hi : (w.1 i).castSucc < r <;> simp [hi]
  have hperm : (∑ i : Fin n, if (w.1 i).castSucc < r then c else 1) =
      ∑ i : Fin n, if i.castSucc < r then c else 1 :=
    Equiv.sum_comp w.1 (fun i : Fin n => if i.castSucc < r then c else 1)
  have htot : (∑ i : Fin n, if i.castSucc < r then c else 0) +
      (∑ i : Fin n, if i.castSucc < r then 0 else 1) +
      (∑ i : Fin n, if i.castSucc < r then c else 1) = 2 * (n - r.val) + 2 * c * r.val := by
    have hr : r.val ≤ n := by have := r.isLt; omega
    have e : ∀ a d : ℕ, (∑ i : Fin n, if i.castSucc < r then a else d) =
        a * r.val + d * (n - r.val) := by
      intro a d
      have h1 : ∀ i : Fin n, (if i.castSucc < r then a else d) =
          a * (if i.castSucc < r then 1 else 0) + d * (if i.castSucc < r then 0 else 1) := by
        intro i; split_ifs <;> simp
      have h2 : (∑ i : Fin n, if i.castSucc < r then 0 else 1) = n - r.val := by
        have : (∑ i : Fin n, if i.castSucc < r then 1 else 0) +
            (∑ i : Fin n, if i.castSucc < r then 0 else 1) = n := by
          rw [← sum_add_distrib]
          have : ∀ i : Fin n, ((if i.castSucc < r then 1 else 0) +
              (if i.castSucc < r then 0 else 1) : ℕ) = 1 := by
            intro i; split_ifs <;> rfl
          simp [this]
        rw [card_below] at this
        omega
      simp only [h1, sum_add_distrib, ← mul_sum, card_below, h2]
    rw [e, e, e]; ring
  have inner_o : ∀ i : Fin n, ∑ x, pairW v (r.succAbove i).castSucc x =
      (if (w.1 i).castSucc < r then c else 1) + (if i.castSucc < r then c else 0) +
        ∑ j, pairW w i j := by
    intro i
    rw [sum3 r, hol, hor]
    simp only [key]
  have inner_r : ∑ x, pairW v r.castSucc x = 1 + ∑ j : Fin n, if j.castSucc < r then 0 else 1 := by
    rw [sum3 r, hrl, hrr]
    simp only [hro, add_zero]
  rw [lenD_eq_sum, lenD_eq_sum, sum3 r]
  simp only [hll, sum_const_zero, zero_add, inner_r, inner_o, sum_add_distrib, hperm]
  have : (if b then 4 * r.val else 0) = 2 * c * r.val := by
    cases b <;> simp [hc]
  rw [this]
  omega

/-! ### The decomposition is a bijection -/

lemma invol_fun {n : ℕ} {w : Window n} (h : invol w) : Function.Involutive w.1 :=
  fun i => (h i).1

lemma window_ext {n : ℕ} {v w : Window n} (h1 : ∀ i, v.1 i = w.1 i) (h2 : ∀ i, v.2 i = w.2 i) :
    v = w :=
  Prod.ext (Equiv.ext h1) (funext h2)

lemma fixW_inj {n : ℕ} {w w' : Window n} {h h' b b'} (e : fixW w h b = fixW w' h' b') :
    w = w' ∧ b = b' := by
  have e1 : ∀ i, fixFun w.1 i = fixFun w'.1 i := fun i => by
    rw [← fixW_perm w h b, ← fixW_perm w' h' b', e]
  have e2 : fixSign w.2 b = fixSign w'.2 b' := by
    rw [← fixW_sign w h b, ← fixW_sign w' h' b', e]
  refine ⟨window_ext (fun i => ?_) (fun i => ?_), ?_⟩
  · simpa using e1 i.castSucc
  · simpa using congrFun e2 i.castSucc
  · simpa using congrFun e2 (Fin.last n)

lemma swapW_inj {n : ℕ} {r r' : Fin (n+1)} {b b'} {w w' : Window n} {h h'}
    (e : swapW r b w h = swapW r' b' w' h') : r = r' ∧ b = b' ∧ w = w' := by
  have e1 : ∀ i, swapFun r w.1 i = swapFun r' w'.1 i := fun i => by
    rw [← swapW_perm r b w h, ← swapW_perm r' b' w' h', e]
  have e2 : swapSign r w.2 b = swapSign r' w'.2 b' := by
    rw [← swapW_sign r b w h, ← swapW_sign r' b' w' h', e]
  have hr : r = r' := by
    have := e1 (Fin.last (n+1))
    simpa using this
  subst hr
  refine ⟨rfl, ?_, window_ext (fun i => ?_) (fun i => ?_)⟩
  · simpa using congrFun e2 (Fin.last (n+1))
  · have := e1 (r.succAbove i).castSucc
    simp only [swapFun_other, Fin.castSucc_inj] at this
    exact Fin.succAbove_right_injective this
  · simpa using congrFun e2 (r.succAbove i).castSucc

lemma fix_surj {n : ℕ} (v : Window (n+1)) (hv : invol v) (hl : v.1 (Fin.last n) = Fin.last n) :
    ∃ (w : Window n) (h : invol w) (b : Bool), fixW w h b = v := by
  have hne : ∀ i : Fin n, v.1 i.castSucc ≠ Fin.last n := by
    intro i hi
    have := v.1.injective (hi.trans hl.symm)
    exact (Fin.castSucc_lt_last i).ne this
  let f : Fin n → Fin n := fun i => (v.1 i.castSucc).castPred (hne i)
  have hf : ∀ i, (f i).castSucc = v.1 i.castSucc := fun i => Fin.castSucc_castPred _ _
  have hinv : Function.Involutive f := by
    intro i
    apply Fin.castSucc_injective
    rw [hf, hf]
    exact (hv _).1
  let w : Window n := (hinv.toPerm f, fun i => v.2 i.castSucc)
  have hw : invol w := by
    intro i
    refine ⟨hinv i, ?_⟩
    change v.2 (f i).castSucc = v.2 i.castSucc
    rw [hf]
    exact (hv _).2
  refine ⟨w, hw, v.2 (Fin.last n), window_ext (fun i => ?_) (fun i => ?_)⟩
  · induction i using Fin.lastCases with
    | last => simp [hl]
    | cast i => simpa [w] using hf i
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [w]

lemma swap_surj {n : ℕ} (v : Window (n+2)) (hv : invol v) (r : Fin (n+1))
    (hl : v.1 (Fin.last (n+1)) = r.castSucc) :
    ∃ (b : Bool) (w : Window n) (h : invol w), swapW r b w h = v := by
  have hr : v.1 r.castSucc = Fin.last (n+1) := by rw [← hl]; exact (hv _).1
  have hne : ∀ i : Fin n, ∃ k : Fin n, (r.succAbove k).castSucc = v.1 (r.succAbove i).castSucc := by
    intro i
    have key : ∀ x, x = v.1 (r.succAbove i).castSucc → ∃ k : Fin n, (r.succAbove k).castSucc = x := by
      intro x
      induction x using cases3 r with
      | hl =>
        intro hx
        have := v.1.injective (hr.trans hx)
        rw [Fin.castSucc_inj] at this
        exact absurd this.symm (Fin.succAbove_ne r i)
      | hr =>
        intro hx
        have := v.1.injective (hl.trans hx)
        exact absurd this (Fin.castSucc_lt_last _).ne'
      | ho k => exact fun _ => ⟨k, rfl⟩
    exact key _ rfl
  choose f hf using hne
  have hinv : Function.Involutive f := by
    intro i
    apply Fin.succAbove_right_injective (p := r)
    apply Fin.castSucc_injective
    rw [hf, hf]
    exact (hv _).1
  let w : Window n := (hinv.toPerm f, fun i => v.2 (r.succAbove i).castSucc)
  have hw : invol w := by
    intro i
    refine ⟨hinv i, ?_⟩
    change v.2 (r.succAbove (f i)).castSucc = v.2 (r.succAbove i).castSucc
    rw [hf]
    exact (hv _).2
  have hs : v.2 r.castSucc = v.2 (Fin.last (n+1)) := by
    rw [← hl]; exact (hv _).2
  refine ⟨v.2 (Fin.last (n+1)), w, hw, window_ext (fun x => ?_) (fun x => ?_)⟩
  · induction x using cases3 r with
    | hl => simp [hl]
    | hr => simp [hr]
    | ho i => simpa [w] using hf i
  · induction x using cases3 r with
    | hl => simp
    | hr => simp [hs]
    | ho i => simp [w]

/-! ### The recurrence -/

lemma parity_add_one {a p : ℕ} (hp : p < 2) : (a + 1) % 2 = p ↔ a % 2 = 1 - p := by omega

open Classical in
lemma gf_rec {R : Type*} [CommSemiring R] (n p : ℕ) (hp : p < 2) (x : R) :
    gf (n+2) p x = gf (n+1) p x + x ^ (2*n+2) * gf (n+1) (1-p) x +
      (∑ r : Fin (n+1), (x ^ (2*(n - r.val)+1) + x ^ (2*(n - r.val)+1 + 4*r.val))) * gf n p x := by
  have hsplit : gf (n+2) p x =
      (∑ w ∈ (sect (n+2) p).filter (fun v => v.1 (Fin.last (n+1)) = Fin.last (n+1)), x ^ lenD w) +
      ∑ r : Fin (n+1),
        ∑ w ∈ (sect (n+2) p).filter (fun v => v.1 (Fin.last (n+1)) = r.castSucc), x ^ lenD w := by
    unfold gf
    rw [← sum_fiberwise (sect (n+2) p) (fun v => v.1 (Fin.last (n+1))), Fin.sum_univ_castSucc,
      add_comm]
  have hfix : ∀ (b : Bool) (q : ℕ), (∀ a, (a + if b then 1 else 0) % 2 = p ↔ a % 2 = q) →
      (∑ w ∈ (sect (n+2) p).filter (fun v => v.1 (Fin.last (n+1)) = Fin.last (n+1) ∧
          v.2 (Fin.last (n+1)) = b), x ^ lenD w) =
        x ^ (if b then 2*n+2 else 0) * gf (n+1) q x := by
    intro b q hq
    rw [gf, mul_sum]
    symm
    refine sum_bij (fun w hw => fixW w (mem_sect.mp hw).1 b) ?_ ?_ ?_ ?_
    · intro w hw
      have h := mem_sect.mp hw
      simp only [mem_filter, mem_sect]
      refine ⟨⟨fixW_invol _ _ _, ?_⟩, by simp, by simp⟩
      rw [negatives_fixW, hq]; exact h.2
    · intro w hw w' hw' e
      exact (fixW_inj e).1
    · intro v hv
      simp only [mem_filter, mem_sect] at hv
      obtain ⟨⟨hv, hpar⟩, hl, hs⟩ := hv
      obtain ⟨w, h, b', rfl⟩ := fix_surj v hv hl
      have : b' = b := by simpa using hs
      subst this
      refine ⟨w, mem_sect.mpr ⟨h, ?_⟩, rfl⟩
      rw [negatives_fixW, hq] at hpar; exact hpar
    · intro w hw
      rw [lenD_fixW, ← pow_add, add_comm]
      cases b <;> simp [mul_add]
  have hswap : ∀ (r : Fin (n+1)) (b : Bool),
      (∑ w ∈ (sect (n+2) p).filter (fun v => v.1 (Fin.last (n+1)) = r.castSucc ∧
          v.2 (Fin.last (n+1)) = b), x ^ lenD w) =
        x ^ (2*(n - r.val)+1 + if b then 4*r.val else 0) * gf n p x := by
    intro r b
    have hq : ∀ a, (a + if b then 2 else 0) % 2 = a % 2 := by
      intro a; cases b <;> simp
    rw [gf, mul_sum]
    symm
    refine sum_bij (fun w hw => swapW r b w (mem_sect.mp hw).1) ?_ ?_ ?_ ?_
    · intro w hw
      have h := mem_sect.mp hw
      simp only [mem_filter, mem_sect]
      refine ⟨⟨swapW_invol _ _ _ _, ?_⟩, by simp, by simp⟩
      rw [negatives_swapW, hq]; exact h.2
    · intro w hw w' hw' e
      exact (swapW_inj e).2.2
    · intro v hv
      simp only [mem_filter, mem_sect] at hv
      obtain ⟨⟨hv, hpar⟩, hl, hs⟩ := hv
      obtain ⟨b', w, h, rfl⟩ := swap_surj v hv r hl
      have : b' = b := by simpa using hs
      subst this
      refine ⟨w, mem_sect.mpr ⟨h, ?_⟩, rfl⟩
      rw [negatives_swapW, hq] at hpar; exact hpar
    · intro w hw
      rw [lenD_swapW, ← pow_add, add_comm]
  have hb : ∀ (S : Finset (Window (n+2))) (P : Window (n+2) → Prop) [DecidablePred P],
      ∑ w ∈ S.filter P, x ^ lenD w =
        (∑ w ∈ S.filter (fun v => P v ∧ v.2 (Fin.last (n+1)) = false), x ^ lenD w) +
        ∑ w ∈ S.filter (fun v => P v ∧ v.2 (Fin.last (n+1)) = true), x ^ lenD w := by
    intro S P _
    rw [← sum_filter_add_sum_filter_not (S.filter P) (fun v => v.2 (Fin.last (n+1)) = false),
      filter_filter, filter_filter]
    simp only [Bool.not_eq_false]
  rw [hsplit, hb, hfix false p (by simp), hfix true (1-p) (fun a => by
    simpa using parity_add_one hp), sum_mul]
  congr 1
  · simp
  · refine sum_congr rfl fun r _ => ?_
    rw [hb, hswap, hswap, add_mul]
    simp

/-! ### Initial ranks -/

lemma sect_zero_one : sect 0 1 = ∅ := by
  ext w; simp [mem_sect, negatives]

lemma gf_zero {R : Type*} [CommSemiring R] (p : ℕ) (hp : p < 2) (x : R) :
    gf 0 p x = if p = 0 then 1 else 0 := by
  interval_cases p
  · have : sect 0 0 = univ := by
      ext w; simp [mem_sect, negatives, invol]
    simp [gf, this, lenD]
  · simp [gf, sect_zero_one]

lemma gf_one {R : Type*} [CommSemiring R] (p : ℕ) (hp : p < 2) (x : R) : gf 1 p x = 1 := by
  have hi : ∀ w : Window 1, invol w := by
    intro w i
    refine ⟨Subsingleton.elim _ _, ?_⟩
    rw [Subsingleton.elim (w.1 i) i]
  have hs : sect 1 p = {(1, fun _ => decide (p = 1))} := by
    ext w
    have hw1 : w.1 = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
    have hn : negatives w = if w.2 0 then 1 else 0 := by
      rw [negatives_eq_sum, Fin.sum_univ_one]
    rw [mem_sect, mem_singleton, Prod.ext_iff]
    simp only [hi w, true_and, hw1, hn]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      cases h0 : w.2 0 <;> simp [h0] at h ⊢ <;> omega
    · intro h
      rw [h]; interval_cases p <;> simp
  have hl : ∀ w : Window 1, lenD w = 0 := by
    intro w
    rw [lenD_eq_sum]; simp [pairW]
  simp [gf, hs, hl]

end DukesSignedInvolutions


/-!
# Coefficients, their recurrence, and the centering induction

`coef n p i` is the number of signed involutions of rank `n`, sign parity `p` and
length `i`, extended by zero to negative `i`.  `centered_step` propagates the
sign condition on the differences `coef n p (i+2) - coef n p i` from two consecutive
ranks, given the inequalities in the window `|2(i+1) - n(n-1)| ≤ 4n`.
-/

namespace DukesSignedInvolutions

open Finset Polynomial

noncomputable def coef (n p : ℕ) (i : ℤ) : ℕ := if i < 0 then 0 else freq n p i.toNat

lemma coef_natCast (n p k : ℕ) : coef n p (k : ℤ) = freq n p k := by
  simp [coef]

/-! ### Generating functions and coefficients -/

lemma lenD_le {n : ℕ} (w : Window n) : lenD w ≤ n * (n-1) := by
  rw [lenD_eq_sum]
  have h1 : ∀ i j, pairW w i j + pairW w j i ≤ if i = j then 0 else 2 := by
    intro i j
    unfold pairW
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, ite_true, if_neg (not_lt.mpr h.le), if_neg h.ne]
      split_ifs <;> omega
    · subst h; simp
    · simp only [h, ite_true, if_neg (not_lt.mpr h.le), if_neg h.ne']
      split_ifs <;> omega
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else 2) = 2 * (n * (n-1)) := by
    have : ∀ i : Fin n, ∑ j : Fin n, (if i = j then 0 else 2) = 2 * (n - 1) := by
      intro i
      rw [sum_ite, sum_const_zero, zero_add, sum_const, filter_ne, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h3 : (∑ i, ∑ j, pairW w i j) + (∑ i, ∑ j, pairW w j i) ≤ 2 * (n * (n-1)) := by
    rw [← h2, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => h1 i j
  rw [sum_comm (f := fun i j => pairW w j i)] at h3
  omega

open Classical in
lemma freq_eq_card (n p k : ℕ) : freq n p k = ((sect n p).filter fun w => lenD w = k).card := by
  unfold freq sect
  rw [filter_filter]
  exact congrArg card (filter_congr fun w _ => by rw [and_assoc])

open Classical in
lemma gf_eq_sum {R : Type*} [CommSemiring R] (n p : ℕ) (x : R) :
    gf n p x = ∑ k ∈ range (n*(n-1)+1), (freq n p k : R) * x ^ k := by
  unfold gf
  rw [← sum_fiberwise_of_maps_to (g := lenD) (t := range (n*(n-1)+1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [freq_eq_card, sum_congr rfl (g := fun _ => x ^ k)
      (fun w hw => by rw [(mem_filter.mp hw).2]), sum_const, nsmul_eq_mul]
  · intro w _
    have := lenD_le w
    exact mem_range.mpr (by omega)

lemma freq_eq_zero {n p k : ℕ} (h : n*(n-1) < k) : freq n p k = 0 := by
  rw [freq_eq_card, card_eq_zero, filter_eq_empty_iff]
  intro w _ e
  have := lenD_le w
  omega

open Classical in
lemma coeff_gf (n p k : ℕ) : (gf n p (X : ℕ[X])).coeff k = freq n p k := by
  unfold gf
  rw [finsetSum_coeff, freq_eq_card, card_filter]
  exact sum_congr rfl fun w _ => by rw [coeff_X_pow]; simp only [eq_comm]

lemma coeff_X_pow_mul_gf (n p s k : ℕ) :
    (X ^ s * gf n p (X : ℕ[X])).coeff k = coef n p ((k:ℤ) - s) := by
  rw [coeff_X_pow_mul']
  unfold coef
  by_cases h : s ≤ k
  · rw [if_pos h, if_neg (by omega), coeff_gf]
    congr 1
    omega
  · rw [if_neg h, if_pos (by omega)]

lemma coef_rec (n p : ℕ) (hp : p < 2) (i : ℤ) :
    coef (n+2) p i = coef (n+1) p i + coef (n+1) (1-p) (i - (2*n+2 : ℕ)) +
      ∑ r : Fin (n+1), (coef n p (i - (2*(n - r.val)+1 : ℕ)) +
        coef n p (i - (2*(n - r.val)+1 + 4*r.val : ℕ))) := by
  by_cases hi : i < 0
  · have h : ∀ (m q : ℕ) (s : ℕ), coef m q (i - s) = 0 := fun m q s => by
      unfold coef; rw [if_pos (by omega)]
    have h0 : ∀ m q : ℕ, coef m q i = 0 := fun m q => by unfold coef; rw [if_pos hi]
    simp only [h, h0, sum_const_zero, add_zero]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  rw [coef_natCast, coef_natCast, ← coeff_gf, gf_rec n p hp, coeff_add, coeff_add, coeff_gf,
    coeff_X_pow_mul_gf, sum_mul, finsetSum_coeff]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [add_mul, coeff_add, coeff_X_pow_mul_gf, coeff_X_pow_mul_gf]

/-! ### The centering induction -/

/-- The differences in steps of two have the sign of the distance to the centre. -/
def Centered (n : ℕ) : Prop :=
  ∀ p < 2, ∀ i : ℤ,
    (2*(i+1) < (n:ℤ)*(n-1) → coef n p i ≤ coef n p (i+2)) ∧
    ((n:ℤ)*(n-1) < 2*(i+1) → coef n p (i+2) ≤ coef n p i)

/-- The inequalities that the induction does not give, at rank `n`. -/
def WindowIneq (n : ℕ) : Prop :=
  ∀ p < 2, ∀ i : ℤ, |2*(i+1) - (n:ℤ)*(n-1)| ≤ 4*n →
    (2*(i+1) < (n:ℤ)*(n-1) → coef n p i ≤ coef n p (i+2)) ∧
    ((n:ℤ)*(n-1) < 2*(i+1) → coef n p (i+2) ≤ coef n p i)

lemma centered_step {n : ℕ} (h0 : Centered n) (h1 : Centered (n+1)) (hw : WindowIneq (n+2)) :
    Centered (n+2) := by
  intro p hp i
  by_cases hi : |2*(i+1) - ((n+2 : ℕ):ℤ)*((n+2 : ℕ)-1)| ≤ 4*(n+2 : ℕ)
  · exact hw p hp i hi
  rw [not_le, lt_abs] at hi
  have hn : (0:ℤ) ≤ n := Int.natCast_nonneg n
  push_cast at hi ⊢
  have shift : ∀ s : ℕ, ∀ j : ℤ, j + 2 - s = (j - s) + 2 := fun s j => by ring
  constructor
  · intro hlt
    have hlo : 2*(i+1) - ((n:ℤ)+2)*((n:ℤ)+2-1) < -(4*((n:ℤ)+2)) := by
      rcases hi with hi | hi <;> nlinarith
    rw [coef_rec n p hp i, coef_rec n p hp (i+2)]
    refine add_le_add (add_le_add ?_ ?_) (sum_le_sum fun r _ => add_le_add ?_ ?_)
    · exact (h1 p hp i).1 (by push_cast; nlinarith)
    · rw [shift]; exact (h1 (1-p) (by omega) _).1 (by push_cast; nlinarith)
    · rw [shift]; exact (h0 p hp _).1 (by
        have : (0:ℤ) ≤ (2*(n - r.val)+1 : ℕ) := Int.natCast_nonneg _
        nlinarith)
    · rw [shift]; exact (h0 p hp _).1 (by
        have : (0:ℤ) ≤ (2*(n - r.val)+1 + 4*r.val : ℕ) := Int.natCast_nonneg _
        nlinarith)
  · intro hlt
    have hhi : 4*((n:ℤ)+2) < 2*(i+1) - ((n:ℤ)+2)*((n:ℤ)+2-1) := by
      rcases hi with hi | hi <;> nlinarith
    have hs : ∀ r : Fin (n+1), ((2*(n - r.val)+1 : ℕ) : ℤ) ≤ 4*n+1 ∧
        ((2*(n - r.val)+1 + 4*r.val : ℕ) : ℤ) ≤ 4*n+1 := by
      intro r; have := r.isLt; omega
    rw [coef_rec n p hp i, coef_rec n p hp (i+2)]
    refine add_le_add (add_le_add ?_ ?_) (sum_le_sum fun r _ => add_le_add ?_ ?_)
    · exact (h1 p hp i).2 (by push_cast; nlinarith)
    · rw [shift]; exact (h1 (1-p) (by omega) _).2 (by push_cast; nlinarith)
    · rw [shift]; exact (h0 p hp _).2 (by have := (hs r).1; nlinarith)
    · rw [shift]; exact (h0 p hp _).2 (by have := (hs r).2; nlinarith)

/-- A centred profile is unimodal. -/
lemma oneMode_of_centered {n p q : ℕ} (h : Centered n) (hp : p < 2) :
    oneMode (fun j => freq n p (2*j+q)) := by
  have key : ∀ j : ℕ,
      (4*j+2*q+2 < n*(n-1) → freq n p (2*j+q) ≤ freq n p (2*(j+1)+q)) ∧
      (n*(n-1) < 4*j+2*q+2 → freq n p (2*(j+1)+q) ≤ freq n p (2*j+q)) := by
    intro j
    have e1 : ((2*j+q : ℕ) : ℤ) + 2 = ((2*(j+1)+q : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((n*(n-1) : ℕ) : ℤ) = (n:ℤ)*(n-1) := by
      rcases n with _ | n
      · simp
      · push_cast; ring
    have h' := h p hp ((2*j+q : ℕ) : ℤ)
    rw [e1, coef_natCast, coef_natCast, ← e2] at h'
    exact ⟨fun hj => h'.1 (by omega), fun hj => h'.2 (by omega)⟩
  have hex : ∃ m, n*(n-1) ≤ 4*m+2*q+2 := ⟨n*(n-1), by omega⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, 4*j+2*q+2 < n*(n-1) := fun j hj =>
    not_le.mp (Nat.find_min hex hj)
  generalize Nat.find hex = m at hspec hmin
  have hafter : ∀ j, m < j → freq n p (2*(j+1)+q) ≤ freq n p (2*j+q) := fun j hj =>
    (key j).2 (by omega)
  by_cases hm : freq n p (2*m+q) ≤ freq n p (2*(m+1)+q)
  · refine ⟨m+1, fun j hj => ?_, fun j hj => hafter j (by omega)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (key j).1 (hmin j hj)
    · exact hm
  · refine ⟨m, fun j hj => (key j).1 (hmin j hj), fun j hj => ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hj
    · exact (not_le.mp hm).le
    · exact hafter j hj

/-- The goal follows from a finite check and the window inequalities from rank `N₀` on. -/
theorem both_parities_of_window (N₀ : ℕ) (hN : 16 ≤ N₀)
    (hsmall : ∀ n p q, 4 ≤ n → n < 14 → p < 2 → q < 2 → oneMode (fun j => freq n p (2*j+q)))
    (hfin : ∀ n, 14 ≤ n → n < N₀ → Centered n)
    (hwin : ∀ n, N₀ ≤ n → WindowIneq n)
    (n p q : ℕ) (hn : 4 ≤ n) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) := by
  rcases lt_or_ge n 14 with h14 | h14
  · exact hsmall n p q hn h14 hp hq
  have hc : ∀ m, 14 ≤ m → Centered m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases lt_or_ge m N₀ with h | h
      · exact hfin m hm h
      obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
      exact centered_step (ih k (by omega) (by omega)) (ih (k+1) (by omega) (by omega)) (hwin _ h)
  exact oneMode_of_centered (hc n h14) hp

end DukesSignedInvolutions


/-!
# A packed-integer checker for the initial ranks

A row is the pair of numbers `gf n 0 (2^W)`, `gf n 1 (2^W)`.  When the coefficients are
below `2^(W-1)`, the sign conditions on their differences are read from single bits of
one subtraction of packed numbers.  `scan_sound` turns a successful run of the checker
(evaluated by the kernel) into `Centered n` for a whole range of ranks.
-/

namespace DukesSignedInvolutions

open Finset

/-! ### Base `2^W` digits -/

lemma digit_sum (x : ℕ) (hx : 0 < x) (k : ℕ) : ∀ (d : ℕ → ℕ) (m : ℕ), (∀ i, d i < x) → k < m →
    (∑ i ∈ range m, d i * x^i) / x^k % x = d k := by
  have step : ∀ (d : ℕ → ℕ) (m : ℕ), ∑ i ∈ range (m+1), d i * x^i =
      d 0 + x * ∑ i ∈ range m, d (i+1) * x^i := by
    intro d m
    rw [sum_range_succ', mul_sum, add_comm]
    simp only [pow_zero, mul_one, pow_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  induction k with
  | zero =>
    intro d m hd hm
    obtain ⟨m, rfl⟩ : ∃ l, m = l+1 := ⟨m-1, by omega⟩
    rw [step, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)]
  | succ k ih =>
    intro d m hd hm
    obtain ⟨m, rfl⟩ : ∃ l, m = l+1 := ⟨m-1, by omega⟩
    rw [step, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hx,
      Nat.div_eq_of_lt (hd 0), zero_add]
    exact ih (fun i => d (i+1)) m (fun i => hd _) (by omega)

lemma testBit_packed (W : ℕ) (d : ℕ → ℕ) (m k : ℕ) (hW : 0 < W) (hd : ∀ i, d i < 2^W)
    (hk : k < m) :
    (∑ i ∈ range m, d i * (2^W)^i).testBit (W*k + (W-1)) = (d k).testBit (W-1) := by
  have h := digit_sum (2^W) (by positivity) k d m hd hk
  have h2 := congrArg (fun z => z.testBit (W-1)) h
  simp only [Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow] at h2
  rw [add_comm, ← pow_mul] at *
  simpa [show W - 1 < W by omega, pow_mul, add_comm] using h2

/-- If the guard bits of `D` at positions `[a, b)` are set, the digits there are large. -/
lemma digits_of_land (W : ℕ) (d : ℕ → ℕ) (m a b : ℕ) (hW : 0 < W) (hd : ∀ i, d i < 2^W)
    (hb : b ≤ m) (G : ℕ)
    (hG : G = ∑ i ∈ range m, (if a ≤ i ∧ i < b then 2^(W-1) else 0) * (2^W)^i)
    (h : (∑ i ∈ range m, d i * (2^W)^i) &&& G = G) (k : ℕ) (ha : a ≤ k) (hk : k < b) :
    2^(W-1) ≤ d k := by
  have hg : ∀ i, (if a ≤ i ∧ i < b then 2^(W-1) else 0) < 2^W := by
    intro i
    split_ifs
    · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · positivity
  have h1 := congrArg (fun z => z.testBit (W*k + (W-1))) h
  simp only [Nat.testBit_and] at h1
  rw [hG, testBit_packed W d m k hW hd (by omega),
    testBit_packed W _ m k hW hg (by omega), if_pos ⟨ha, hk⟩, Nat.testBit_two_pow_self,
    Bool.and_true] at h1
  exact Nat.ge_two_pow_of_testBit h1

/-! ### The checker -/

/-- `∑ i < m, y^i` for `y = 2^s`. -/
def rep (s m : ℕ) : ℕ := ((1 <<< (s*m)) - 1) / ((1 <<< s) - 1)

lemma rep_eq (s m : ℕ) (hs : 0 < s) : rep s m = ∑ i ∈ range m, (2^s)^i := by
  have h2 : 2 ≤ 2^s := Nat.le_self_pow hs.ne' 2
  rw [rep, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, Nat.geomSum_eq h2]

/-- Guard bits at the digit positions `[a, b)`. -/
def guard (W a b : ℕ) : ℕ := (rep W (b - a)) <<< (W*a + (W-1))

lemma guard_eq (W a b m : ℕ) (hW : 0 < W) (hbm : b ≤ m) :
    guard W a b = ∑ i ∈ range m, (if a ≤ i ∧ i < b then 2^(W-1) else 0) * (2^W)^i := by
  have h1 : ∑ i ∈ range m, (if a ≤ i ∧ i < b then 2^(W-1) else 0) * (2^W)^i =
      ∑ i ∈ Ico a b, 2^(W-1) * (2^W)^i := by
    simp only [ite_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h1, sum_Ico_eq_sum_range, guard, rep_eq _ _ hW, Nat.shiftLeft_eq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_add, pow_mul]
  ring

/-- The row of rank `n+2` from the rows of ranks `n` and `n+1`. -/
def nextRow (W n : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  let g := rep (2*W) (n+1)
  let q := (g <<< W) + (g <<< (W*(2*n+1)))
  (b.1 + (b.2 <<< (W*(2*n+2))) + q * a.1, b.2 + (b.1 <<< (W*(2*n+2))) + q * a.2)

/-- The row of rank `n`. -/
noncomputable def row (W n : ℕ) : ℕ × ℕ := (gf n 0 (2^W), gf n 1 (2^W))

lemma sum_pow_split {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (∑ r : Fin (n+1), (x ^ (2*(n - r.val)+1) + x ^ (2*(n - r.val)+1 + 4*r.val))) =
      (x + x^(2*n+1)) * ∑ i ∈ range (n+1), (x^2)^i := by
  rw [Fin.sum_univ_eq_sum_range (fun r => x ^ (2*(n - r)+1) + x ^ (2*(n - r)+1 + 4*r)),
    sum_add_distrib, add_mul, mul_sum, mul_sum]
  congr 1
  · rw [← sum_range_reflect (fun i => x * (x^2)^i)]
    refine sum_congr rfl fun i hi => ?_
    have : n + 1 - 1 - i = n - i := by omega
    rw [this, pow_add, pow_one, pow_mul, mul_comm]
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [← pow_mul, ← pow_add]
    congr 1
    omega

lemma row_next (W n : ℕ) (hW : 0 < W) : nextRow W n (row W n) (row W (n+1)) = row W (n+2) := by
  have h0 := gf_rec (R := ℕ) n 0 (by norm_num) (2^W)
  have h1 := gf_rec (R := ℕ) n 1 (by norm_num) (2^W)
  rw [sum_pow_split] at h0 h1
  have e2 : (2^W : ℕ)^2 = 2^(2*W) := by rw [← pow_mul, mul_comm]
  have eq : (rep (2*W) (n+1) <<< W) + (rep (2*W) (n+1) <<< (W*(2*n+1))) =
      (2^W + (2^W)^(2*n+1)) * ∑ i ∈ range (n+1), ((2^W)^2)^i := by
    rw [rep_eq _ _ (by omega), e2, Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← pow_mul]
    ring
  unfold nextRow row
  have e3 : (2 : ℕ)^(W*(2*n+2)) = (2^W)^(2*n+2) := pow_mul _ _ _
  dsimp only
  rw [eq]
  simp only [Nat.shiftLeft_eq _ (W*(2*n+2)), e3]
  rw [h0, h1]
  simp only [Prod.mk.injEq, Nat.sub_zero, Nat.sub_self]
  constructor <;> ring

lemma row_zero (W : ℕ) : row W 0 = (1, 0) := by
  unfold row
  rw [gf_zero 0 (by norm_num), gf_zero 1 (by norm_num)]
  simp

lemma row_one (W : ℕ) : row W 1 = (1, 1) := by
  unfold row
  rw [gf_one 0 (by norm_num), gf_one 1 (by norm_num)]

/-! ### Bounds on the coefficients -/

/-- The number of signed involutions of rank `n`. -/
def total : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => 2 * total (n+1) + 2*(n+1) * total n

lemma gf_total (n : ℕ) : gf n 0 (1:ℕ) + gf n 1 (1:ℕ) = total n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [gf_zero 0 (by norm_num), gf_zero 1 (by norm_num)]; rfl
    | 1, _ => rw [gf_one 0 (by norm_num), gf_one 1 (by norm_num)]; rfl
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      rw [gf_rec n 0 (by norm_num), gf_rec n 1 (by norm_num), total, ← h0, ← h1]
      simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.sub_zero, Nat.sub_self]
      ring

lemma freq_le_total (n p k : ℕ) (hp : p < 2) : freq n p k ≤ total n := by
  have h : freq n p k ≤ gf n p (1:ℕ) := by
    rw [freq_eq_card]
    unfold gf
    simp only [one_pow, sum_const, smul_eq_mul, mul_one]
    exact card_filter_le _ _
  rw [← gf_total]
  interval_cases p <;> omega

/-! ### Reading a row -/

/-- The coefficient of rank `n` shifted by two places. -/
noncomputable def coefL (n p i : ℕ) : ℕ := coef n p ((i:ℤ) - 2)

lemma gf_digits (W n p m : ℕ) (hm : n*(n-1) < m) :
    gf n p (2^W : ℕ) = ∑ i ∈ range m, freq n p i * (2^W)^i := by
  rw [gf_eq_sum]
  refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
  have : n*(n-1) < i := by rw [mem_range] at hi; omega
  rw [freq_eq_zero this]
  simp

lemma gf_digits_shift (W n p m : ℕ) (hm : n*(n-1) + 2 < m) :
    gf n p (2^W : ℕ) <<< (2*W) = ∑ i ∈ range m, coefL n p i * (2^W)^i := by
  obtain ⟨m, rfl⟩ : ∃ l, m = l+2 := ⟨m-2, by omega⟩
  have hz : coefL n p 0 = 0 ∧ coefL n p 1 = 0 := by
    constructor <;> simp [coefL, coef]
  have hs : ∀ i, coefL n p (i+2) = freq n p i := by
    intro i
    unfold coefL
    rw [show ((i+2 : ℕ):ℤ) - 2 = i by push_cast; ring, coef_natCast]
  rw [sum_range_succ', sum_range_succ']
  simp only [zero_add, hz.1, hz.2, zero_mul, add_zero, hs]
  rw [gf_digits W n p m (by omega), Nat.shiftLeft_eq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2*W = W*2 by ring, pow_mul, show i+1+1 = i+2 from rfl, pow_add]
  ring

/-- Guard-bit test that `coefL ≤ coef` at digits `[a, b)` and `coef ≤ coefL` at `[c, d)`. -/
def checkSec (W m P a b c d : ℕ) : Bool :=
  let G := guard W 0 m
  let S := P <<< (2*W)
  (((P + G - S) &&& guard W a b) == guard W a b) &&
  (((S + G - P) &&& guard W c d) == guard W c d)

lemma checkSec_sound (W n p m a b c d : ℕ) (hW : 0 < W) (hp : p < 2)
    (hT : total n < 2^(W-1)) (hm : n*(n-1) + 2 < m)
    (hbm : b ≤ m) (hdm : d ≤ m)
    (h : checkSec W m (gf n p (2^W)) a b c d = true) :
    (∀ i, a ≤ i → i < b → coefL n p i ≤ freq n p i) ∧
    (∀ i, c ≤ i → i < d → freq n p i ≤ coefL n p i) := by
  have hf : ∀ i, freq n p i < 2^(W-1) := fun i => lt_of_le_of_lt (freq_le_total _ _ _ hp) hT
  have hl : ∀ i, coefL n p i < 2^(W-1) := by
    intro i
    unfold coefL coef
    split_ifs
    · positivity
    · exact hf _
  have h2 : 2^W = 2^(W-1) + 2^(W-1) := by
    conv_lhs => rw [show W = (W-1)+1 by omega, pow_succ]
    omega
  simp only [checkSec, Bool.and_eq_true, beq_iff_eq] at h
  have hG : guard W 0 m = ∑ i ∈ range m, 2^(W-1) * (2^W)^i := by
    rw [guard_eq W 0 m m hW le_rfl]
    refine sum_congr rfl fun i hi => ?_
    rw [if_pos ⟨Nat.zero_le _, mem_range.mp hi⟩]
  have hP := gf_digits W n p m (by omega)
  have hS := gf_digits_shift W n p m hm
  have sub : ∀ u v : ℕ → ℕ, (∀ i, v i < 2^(W-1)) →
      (∑ i ∈ range m, u i * (2^W)^i) + (∑ i ∈ range m, 2^(W-1) * (2^W)^i) -
        (∑ i ∈ range m, v i * (2^W)^i) = ∑ i ∈ range m, (u i + 2^(W-1) - v i) * (2^W)^i := by
    intro u v hv
    have : (∑ i ∈ range m, u i * (2^W)^i) + (∑ i ∈ range m, 2^(W-1) * (2^W)^i) =
        (∑ i ∈ range m, (u i + 2^(W-1) - v i) * (2^W)^i) + ∑ i ∈ range m, v i * (2^W)^i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_mul, ← add_mul]
      congr 1
      have := hv i
      omega
    omega
  rw [hS, hG, hP, sub _ _ hl, sub _ _ hf] at h
  constructor
  · intro i hai hib
    have := digits_of_land W _ m a b hW
      (fun i => by have := hf i; have := hl i; omega) hbm _
      (guard_eq W a b m hW hbm) h.1 i hai hib
    have := hl i
    omega
  · intro i hci hid
    have := digits_of_land W _ m c d hW
      (fun i => by have := hf i; have := hl i; omega) hdm _
      (guard_eq W c d m hW hdm) h.2 i hci hid
    have := hf i
    omega

/-- Centering test of one rank. -/
def checkRow (W n : ℕ) (a : ℕ × ℕ) : Bool :=
  let h := n*(n-1)/2
  let m := n*(n-1) + 3
  checkSec W m a.1 0 (h+1) (h+2) m && checkSec W m a.2 0 (h+1) (h+2) m

lemma two_half (n : ℕ) : n*(n-1)/2*2 = n*(n-1) := by
  refine Nat.div_mul_cancel ?_
  rcases n with _ | n
  · simp
  · exact even_iff_two_dvd.mp (by simpa [mul_comm] using Nat.even_mul_succ_self n)

lemma cast_N (n : ℕ) : ((n*(n-1) : ℕ) : ℤ) = (n:ℤ)*(n-1) := by
  rcases n with _ | n
  · simp
  · push_cast; ring

lemma checkRow_sound (W n : ℕ) (hW : 0 < W) (hn : 2 ≤ n) (hT : total n < 2^(W-1))
    (h : checkRow W n (row W n) = true) : Centered n := by
  intro p hp i
  have hN := two_half n
  have h2N : 2 ≤ n*(n-1) := le_trans (by norm_num) (Nat.mul_le_mul hn (by omega : 1 ≤ n-1))
  rw [← cast_N]
  by_cases hi : i < 0
  · have : coef n p i = 0 := by unfold coef; rw [if_pos hi]
    refine ⟨fun _ => by rw [this]; exact Nat.zero_le _, fun h => ?_⟩
    omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  simp only [checkRow, row, Bool.and_eq_true] at h
  have hs : checkSec W (n*(n-1)+3) (gf n p (2^W)) 0 (n*(n-1)/2+1) (n*(n-1)/2+2) (n*(n-1)+3)
      = true := by
    interval_cases p
    · exact h.1
    · exact h.2
  have H := checkSec_sound W n p _ _ _ _ _ hW hp hT (by omega) (by omega) le_rfl hs
  have e1 : coefL n p (k+2) = coef n p (k:ℤ) := by
    unfold coefL; rw [show ((k+2 : ℕ):ℤ) - 2 = k by push_cast; ring]
  have e2 : (freq n p (k+2) : ℕ) = coef n p ((k:ℤ)+2) := by
    rw [show (k:ℤ)+2 = ((k+2 : ℕ):ℤ) by push_cast; ring, coef_natCast]
  rw [← e1, ← e2]
  constructor
  · intro hk
    exact H.1 (k+2) (Nat.zero_le _) (by omega)
  · intro hk
    by_cases hb : k+2 < n*(n-1)+3
    · exact H.2 (k+2) (by omega) hb
    · rw [freq_eq_zero (by omega)]; exact Nat.zero_le _

/-! ### Scanning a range of ranks -/

/-- Forces the evaluation of a number before it is passed on. -/
def force (x : ℕ) (k : ℕ → Bool) : Bool :=
  match x with
  | 0 => k 0
  | y+1 => k (y+1)

lemma force_eq (x : ℕ) (k : ℕ → Bool) : force x k = k x := by
  cases x <;> rfl

/-- Test the ranks of `[n, n+fuel)` that are at least `lo`, from the rows of `n` and `n+1`. -/
def scan (W lo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | fuel+1, n, a0, a1, b0, b1 =>
    (if n < lo then true else checkRow W n (a0, a1)) &&
      force (nextRow W n (a0, a1) (b0, b1)).1 fun c0 =>
        force (nextRow W n (a0, a1) (b0, b1)).2 fun c1 => scan W lo fuel (n+1) b0 b1 c0 c1

lemma scan_sound (W lo : ℕ) (hW : 0 < W) (hlo : 2 ≤ lo) (fuel : ℕ) : ∀ (n : ℕ),
    scan W lo fuel n (row W n).1 (row W n).2 (row W (n+1)).1 (row W (n+1)).2 = true →
    ∀ m, n ≤ m → m < n + fuel → lo ≤ m → total m < 2^(W-1) → Centered m := by
  induction fuel with
  | zero => intro n _ m h1 h2; omega
  | succ fuel ih =>
    intro n h m h1 h2 h14 hT
    simp only [scan, force_eq, Bool.and_eq_true, Prod.mk.eta, row_next W n hW] at h
    rcases eq_or_lt_of_le h1 with rfl | h1
    · rw [if_neg (by omega : ¬ n < lo)] at h
      exact checkRow_sound W n hW (by omega) hT h.1
    · exact ih (n+1) h.2 m h1 (by omega) h14 hT

lemma total_mono : Monotone total := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases n with _ | n
  · decide
  · rw [total]; omega

/-- A successful scan from rank zero certifies the ranks `lo, …, K`. -/
theorem centered_of_scan (W lo K : ℕ) (hW : 0 < W) (hlo : 2 ≤ lo) (hT : total K < 2^(W-1))
    (h : scan W lo (K+1) 0 1 0 1 1 = true) (m : ℕ) (h1 : lo ≤ m) (hm : m ≤ K) : Centered m := by
  have h' : scan W lo (K+1) 0 (row W 0).1 (row W 0).2 (row W 1).1 (row W 1).2 = true := by
    simpa [row_zero, row_one] using h
  exact scan_sound W lo hW hlo (K+1) 0 h' m (Nat.zero_le _) (by omega) h1
    (lt_of_le_of_lt (total_mono hm) hT)

/-! ### Direct test of the ranks below fourteen -/

/-- The coefficient of `2^(W*k)` in a packed row. -/
def digit (W P k : ℕ) : ℕ := (P >>> (W*k)) % 2^W

lemma freq_eq_digit (W n p k : ℕ) (hp : p < 2) (hT : total n < 2^W) :
    freq n p k = digit W (gf n p (2^W)) k := by
  have hf : ∀ i, freq n p i < 2^W := fun i => lt_of_le_of_lt (freq_le_total _ _ _ hp) hT
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, pow_mul,
    gf_digits W n p (n*(n-1)+k+1) (by omega),
    digit_sum (2^W) (by positivity) k _ _ hf (by omega)]

/-- Test unimodality of `j ↦ c (2j+q)` with mode `m`, for a profile supported below `N`. -/
def modeAt (c : ℕ → ℕ) (N q m : ℕ) : Bool :=
  (List.range (N+1)).all fun j =>
    if j < m then decide (c (2*j+q) ≤ c (2*(j+1)+q)) else decide (c (2*(j+1)+q) ≤ c (2*j+q))

lemma oneMode_of_modeAt {c : ℕ → ℕ} {N q m : ℕ} (hc : ∀ k, N < k → c k = 0) (hm : m ≤ N+1)
    (h : modeAt c N q m = true) : oneMode (fun j => c (2*j+q)) := by
  unfold modeAt at h
  rw [List.all_eq_true] at h
  refine ⟨m, fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hN : j < N+1
    · have := h j (List.mem_range.mpr hN)
      rw [if_pos hj] at this
      exact of_decide_eq_true this
    · omega
  · by_cases hN : j < N+1
    · have := h j (List.mem_range.mpr hN)
      rw [if_neg (not_lt.mpr hj)] at this
      exact of_decide_eq_true this
    · dsimp only
      rw [hc (2*(j+1)+q) (by omega)]
      exact Nat.zero_le _

/-- The row of rank `n`, by the recurrence. -/
def rowC (W : ℕ) : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((1, 0), (1, 1))
  | n+1 => ((rowC W n).2, nextRow W n (rowC W n).1 (rowC W n).2)

lemma rowC_eq (W n : ℕ) (hW : 0 < W) : rowC W n = (row W n, row W (n+1)) := by
  induction n with
  | zero => rw [rowC, row_zero, row_one]
  | succ n ih => rw [rowC, ih]; simp only [row_next W n hW]

/-- Some mode exists for every parity profile of every rank in `[4, 14)`. -/
def smallCheck (W : ℕ) : Bool :=
  (List.range' 4 10).all fun n =>
    [0, 1].all fun p => [0, 1].all fun q =>
      let P := if p = 0 then (rowC W n).1.1 else (rowC W n).1.2
      (List.range (n*(n-1)+2)).any fun m => modeAt (digit W P) (n*(n-1)) q m

theorem oneMode_of_smallCheck (W : ℕ) (hW : 0 < W) (hT : total 13 < 2^W)
    (h : smallCheck W = true) (n p q : ℕ) (hn : 4 ≤ n) (hn' : n < 14) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) := by
  unfold smallCheck at h
  rw [List.all_eq_true] at h
  have h1 := h n (List.mem_range'_1.mpr ⟨hn, hn'⟩)
  rw [List.all_eq_true] at h1
  have h2 := h1 p (by simp; omega)
  rw [List.all_eq_true] at h2
  have h3 := h2 q (by simp; omega)
  rw [List.any_eq_true] at h3
  obtain ⟨m, hm, h4⟩ := h3
  have hP : (if p = 0 then (rowC W n).1.1 else (rowC W n).1.2) = gf n p (2^W) := by
    rw [rowC_eq W n hW]
    interval_cases p <;> rfl
  have hc : digit W (gf n p (2^W)) = fun k => freq n p k := funext fun k =>
    (freq_eq_digit W n p k hp (lt_of_le_of_lt (total_mono (by omega : n ≤ 13)) hT)).symm
  rw [hP, hc] at h4
  have := List.mem_range.mp hm
  exact oneMode_of_modeAt (c := fun k => freq n p k) (fun k hk => freq_eq_zero hk) (by omega) h4

end DukesSignedInvolutions


/-!
# The one-step inequality for the singleton majorant

`core` is the two-variable inequality behind the induction for the alternating-sign sum
near zero.  It is checked on fifteen intervals in `u`, each giving a one-variable
polynomial inequality.
-/

namespace DukesSignedInvolutions

open Real

/-- Cubic Taylor upper bound for the exponential on `[-1, 1]`. -/
noncomputable def expU (x : ℝ) : ℝ := 1 + x + x^2/2 + |x|^3 * (2/9)

lemma exp_le_expU (x : ℝ) (h : |x| ≤ 1) : exp x ≤ expU x := by
  have := Real.exp_bound h (n := 3) (by norm_num)
  have h2 := (abs_le.mp this).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  unfold expU
  linarith

/-- One interval `a ≤ u ≤ b` of `core`. -/
lemma core_box (a b S t u p x y z : ℝ) (ht0 : 0 < t) (ht : t ≤ 1/2) (hau : a ≤ u)
    (hub : u ≤ b) (ha : 0 ≤ a) (hb : b ≤ 3/2) (hS : sin u ≤ S) (hS0 : 0 ≤ S)
    (hx : x ≤ (3/5 - 9*u/10)*t + u^2/4) (hy : y ≤ (1211/1000 - 173*u/100)*t)
    (hz : z = 3/5 - 9*a/10)
    (hzt : |z| * (1/2) ≤ 1) (hyt : |1211/1000 - 173*a/100| * (1/2) ≤ 1)
    (hp0 : 2*t/(1415/1000 + 138/100*t) ≤ p) (hp1 : p ≤ 2*t/(1414/1000 + t))
    (h0 : (1415/1000 + 138/100*t - 2*t) * expU ((1211/1000 - 173*a/100)*t)
      + 2*t * (S * expU (b^2/4) * expU (z*t)) ≤ 1415/1000 + 138/100*t)
    (h1 : (1414/1000 + t - 2*t) * expU ((1211/1000 - 173*a/100)*t)
      + 2*t * (S * expU (b^2/4) * expU (z*t)) ≤ 1414/1000 + t) :
    p * sin u * exp x + (1-p) * exp y ≤ 1 := by
  have hu0 : 0 ≤ u := ha.trans hau
  have hsin : 0 ≤ sin u :=
    sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [pi_gt_three])
  set H := expU ((1211/1000 - 173*a/100)*t) with hH
  set G := S * expU (b^2/4) * expU (z*t) with hG
  have hzt' : |z*t| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht0]
    exact le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) hzt
  have hyt' : |(1211/1000 - 173*a/100)*t| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht0]
    exact le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) hyt
  have hbb : |b^2/4| ≤ 1 := by
    have hb0 : 0 ≤ b := hu0.trans hub
    have : b^2 ≤ (3/2)^2 := pow_le_pow_left₀ hb0 hb 2
    rw [abs_of_nonneg (by positivity)]; linarith
  have eH : exp y ≤ H := by
    refine le_trans (exp_le_exp.mpr (hy.trans ?_)) (exp_le_expU _ hyt')
    exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have eG : sin u * exp x ≤ G := by
    have h2 : u^2 ≤ b^2 := pow_le_pow_left₀ hu0 hub 2
    have h3 : (3/5 - 9*u/10)*t ≤ z*t := by
      rw [hz]; exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
    have hx' : x ≤ b^2/4 + z*t := by linarith
    have h4 : exp x ≤ expU (b^2/4) * expU (z*t) := by
      refine (exp_le_exp.mpr hx').trans ?_
      rw [exp_add]
      exact mul_le_mul (exp_le_expU _ hbb) (exp_le_expU _ hzt') (exp_nonneg _)
        (le_trans (exp_nonneg _) (exp_le_expU _ hbb))
    rw [hG, mul_assoc]
    exact mul_le_mul hS h4 (exp_nonneg _) hS0
  have d0 : (0:ℝ) < 1415/1000 + 138/100*t := by positivity
  have d1 : (0:ℝ) < 1414/1000 + t := by positivity
  have hp2 : 0 ≤ p := le_trans (by positivity) hp0
  have hp3 : p ≤ 1 := by
    refine hp1.trans ?_
    rw [div_le_one d1]; linarith
  have key : p * G + (1-p) * H ≤ 1 := by
    have e0 : 2*t/(1415/1000 + 138/100*t) * G + (1 - 2*t/(1415/1000 + 138/100*t)) * H ≤ 1 := by
      have : 2*t/(1415/1000 + 138/100*t) * G + (1 - 2*t/(1415/1000 + 138/100*t)) * H =
          ((1415/1000 + 138/100*t - 2*t) * H + 2*t*G) / (1415/1000 + 138/100*t) := by
        field_simp
        ring
      rw [this, div_le_one d0]; exact h0
    have e1 : 2*t/(1414/1000 + t) * G + (1 - 2*t/(1414/1000 + t)) * H ≤ 1 := by
      have : 2*t/(1414/1000 + t) * G + (1 - 2*t/(1414/1000 + t)) * H =
          ((1414/1000 + t - 2*t) * H + 2*t*G) / (1414/1000 + t) := by
        field_simp
        ring
      rw [this, div_le_one d1]; exact h1
    rcases le_total H G with h | h
    · nlinarith only [e1, mul_le_mul_of_nonneg_right hp1 (sub_nonneg.mpr h)]
    · nlinarith only [e0, mul_le_mul_of_nonneg_right hp0 (sub_nonneg.mpr h)]
  have h5 := mul_le_mul_of_nonneg_left eG hp2
  have h6 := mul_le_mul_of_nonneg_left eH (sub_nonneg.mpr hp3)
  rw [← mul_assoc] at h5
  linarith

/-- `sin b` bounded by its Taylor polynomial, for `u ≤ b ≤ 1`. -/
lemma sin_le_taylor {u b : ℝ} (hu : 0 ≤ u) (h : u ≤ b) (hb : b ≤ 1) :
    sin u ≤ b - b^3/6 + b^5 * (1/100) := by
  have hb0 : 0 ≤ b := hu.trans h
  have h1 : sin u ≤ sin b :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three]) h
  have h2 := Real.sin_bound (x := b) (by rwa [abs_of_nonneg hb0])
  rw [abs_of_nonneg hb0] at h2
  have := (abs_le.mp h2).2
  linarith

lemma core (t u p x y : ℝ) (ht0 : 0 < t) (ht : t ≤ 1/2) (hu0 : 0 ≤ u) (hu : u ≤ 3/2)
    (hx : x ≤ (3/5 - 9*u/10)*t + u^2/4) (hy : y ≤ (1211/1000 - 173*u/100)*t)
    (hp0 : 2*t/(1415/1000 + 138/100*t) ≤ p) (hp1 : p ≤ 2*t/(1414/1000 + t)) :
    p * sin u * exp x + (1-p) * exp y ≤ 1 := by
  have h2 : 0 ≤ t * (1/2 - t) := mul_nonneg ht0.le (by linarith)
  have h3 : 0 ≤ t^2 * (1/2 - t) := mul_nonneg (sq_nonneg t) (by linarith)
  have h4 : 0 ≤ t^3 * (1/2 - t) := mul_nonneg (pow_nonneg ht0.le 3) (by linarith)
  have go : ∀ a b : ℝ, 0 ≤ a → a ≤ u → u ≤ b → b ≤ 3/2 → ∀ S : ℝ, sin u ≤ S → 0 ≤ S →
      |3/5 - 9*a/10| * (1/2) ≤ 1 → |1211/1000 - 173*a/100| * (1/2) ≤ 1 →
      ((1415/1000 + 138/100*t - 2*t) * expU ((1211/1000 - 173*a/100)*t)
        + 2*t * (S * expU (b^2/4) * expU ((3/5 - 9*a/10)*t)) ≤ 1415/1000 + 138/100*t) →
      ((1414/1000 + t - 2*t) * expU ((1211/1000 - 173*a/100)*t)
        + 2*t * (S * expU (b^2/4) * expU ((3/5 - 9*a/10)*t)) ≤ 1414/1000 + t) →
      p * sin u * exp x + (1-p) * exp y ≤ 1 :=
    fun a b ha hau hub hb S hS hS0 hz hy' h0 h1 =>
      core_box a b S t u p x y _ ht0 ht hau hub ha hb hS hS0 hx hy rfl hz hy' hp0 hp1 h0 h1
  have h0 : (0:ℝ) ≤ u := hu0
  rcases le_total u (19/500) with h | h38
  · refine go (0) (19/500) (by norm_num) h0 h (by norm_num)
      ((19/500) - (19/500)^3/6 + (19/500)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(3/5)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/5))]; norm_num
    · rw [show |(_:ℝ)| = |(1211/1000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1211/1000))]; norm_num
    · have ey : (1211/1000 - 173*(0)/100 : ℝ) = (1211/1000) := by norm_num
      have ez : (3/5 - 9*(0)/10 : ℝ) = (3/5) := by norm_num
      have eb : ((19/500)^2/4 : ℝ) = (361/1000000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1211/1000)) t, abs_mul ((3/5)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1211/1000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/5)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (361/1000000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(0)/100 : ℝ) = (1211/1000) := by norm_num
      have ez : (3/5 - 9*(0)/10 : ℝ) = (3/5) := by norm_num
      have eb : ((19/500)^2/4 : ℝ) = (361/1000000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1211/1000)) t, abs_mul ((3/5)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1211/1000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/5)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (361/1000000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (11/125) with h | h88
  · refine go (19/500) (11/125) (by norm_num) h38 h (by norm_num)
      ((11/125) - (11/125)^3/6 + (11/125)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(2829/5000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2829/5000))]; norm_num
    · rw [show |(_:ℝ)| = |(57263/50000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (57263/50000))]; norm_num
    · have ey : (1211/1000 - 173*(19/500)/100 : ℝ) = (57263/50000) := by norm_num
      have ez : (3/5 - 9*(19/500)/10 : ℝ) = (2829/5000) := by norm_num
      have eb : ((11/125)^2/4 : ℝ) = (121/62500) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((57263/50000)) t, abs_mul ((2829/5000)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (57263/50000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2829/5000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (121/62500))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(19/500)/100 : ℝ) = (57263/50000) := by norm_num
      have ez : (3/5 - 9*(19/500)/10 : ℝ) = (2829/5000) := by norm_num
      have eb : ((11/125)^2/4 : ℝ) = (121/62500) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((57263/50000)) t, abs_mul ((2829/5000)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (57263/50000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2829/5000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (121/62500))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (153/1000) with h | h153
  · refine go (11/125) (153/1000) (by norm_num) h88 h (by norm_num)
      ((153/1000) - (153/1000)^3/6 + (153/1000)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(651/1250)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (651/1250))]; norm_num
    · rw [show |(_:ℝ)| = |(26469/25000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (26469/25000))]; norm_num
    · have ey : (1211/1000 - 173*(11/125)/100 : ℝ) = (26469/25000) := by norm_num
      have ez : (3/5 - 9*(11/125)/10 : ℝ) = (651/1250) := by norm_num
      have eb : ((153/1000)^2/4 : ℝ) = (23409/4000000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((26469/25000)) t, abs_mul ((651/1250)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (26469/25000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (651/1250)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (23409/4000000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(11/125)/100 : ℝ) = (26469/25000) := by norm_num
      have ez : (3/5 - 9*(11/125)/10 : ℝ) = (651/1250) := by norm_num
      have eb : ((153/1000)^2/4 : ℝ) = (23409/4000000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((26469/25000)) t, abs_mul ((651/1250)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (26469/25000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (651/1250)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (23409/4000000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (59/250) with h | h236
  · refine go (153/1000) (59/250) (by norm_num) h153 h (by norm_num)
      ((59/250) - (59/250)^3/6 + (59/250)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(4623/10000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4623/10000))]; norm_num
    · rw [show |(_:ℝ)| = |(94631/100000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (94631/100000))]; norm_num
    · have ey : (1211/1000 - 173*(153/1000)/100 : ℝ) = (94631/100000) := by norm_num
      have ez : (3/5 - 9*(153/1000)/10 : ℝ) = (4623/10000) := by norm_num
      have eb : ((59/250)^2/4 : ℝ) = (3481/250000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((94631/100000)) t, abs_mul ((4623/10000)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (94631/100000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4623/10000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3481/250000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(153/1000)/100 : ℝ) = (94631/100000) := by norm_num
      have ez : (3/5 - 9*(153/1000)/10 : ℝ) = (4623/10000) := by norm_num
      have eb : ((59/250)^2/4 : ℝ) = (3481/250000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((94631/100000)) t, abs_mul ((4623/10000)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (94631/100000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4623/10000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3481/250000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (17/50) with h | h340
  · refine go (59/250) (17/50) (by norm_num) h236 h (by norm_num)
      ((17/50) - (17/50)^3/6 + (17/50)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(969/2500)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (969/2500))]; norm_num
    · rw [show |(_:ℝ)| = |(5017/6250)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (5017/6250))]; norm_num
    · have ey : (1211/1000 - 173*(59/250)/100 : ℝ) = (5017/6250) := by norm_num
      have ez : (3/5 - 9*(59/250)/10 : ℝ) = (969/2500) := by norm_num
      have eb : ((17/50)^2/4 : ℝ) = (289/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((5017/6250)) t, abs_mul ((969/2500)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (5017/6250)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (969/2500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (289/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(59/250)/100 : ℝ) = (5017/6250) := by norm_num
      have ez : (3/5 - 9*(59/250)/10 : ℝ) = (969/2500) := by norm_num
      have eb : ((17/50)^2/4 : ℝ) = (289/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((5017/6250)) t, abs_mul ((969/2500)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (5017/6250)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (969/2500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (289/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (19/40) with h | h475
  · refine go (17/50) (19/40) (by norm_num) h340 h (by norm_num)
      ((19/40) - (19/40)^3/6 + (19/40)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(147/500)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (147/500))]; norm_num
    · rw [show |(_:ℝ)| = |(1557/2500)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/2500))]; norm_num
    · have ey : (1211/1000 - 173*(17/50)/100 : ℝ) = (1557/2500) := by norm_num
      have ez : (3/5 - 9*(17/50)/10 : ℝ) = (147/500) := by norm_num
      have eb : ((19/40)^2/4 : ℝ) = (361/6400) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1557/2500)) t, abs_mul ((147/500)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/2500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (147/500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (361/6400))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(17/50)/100 : ℝ) = (1557/2500) := by norm_num
      have ez : (3/5 - 9*(17/50)/10 : ℝ) = (147/500) := by norm_num
      have eb : ((19/40)^2/4 : ℝ) = (361/6400) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1557/2500)) t, abs_mul ((147/500)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/2500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (147/500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (361/6400))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (16/25) with h | h640
  · refine go (19/40) (16/25) (by norm_num) h475 h (by norm_num)
      ((16/25) - (16/25)^3/6 + (16/25)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(69/400)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (69/400))]; norm_num
    · rw [show |(_:ℝ)| = |(1557/4000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/4000))]; norm_num
    · have ey : (1211/1000 - 173*(19/40)/100 : ℝ) = (1557/4000) := by norm_num
      have ez : (3/5 - 9*(19/40)/10 : ℝ) = (69/400) := by norm_num
      have eb : ((16/25)^2/4 : ℝ) = (64/625) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1557/4000)) t, abs_mul ((69/400)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/4000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (69/400)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (64/625))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(19/40)/100 : ℝ) = (1557/4000) := by norm_num
      have ez : (3/5 - 9*(19/40)/10 : ℝ) = (69/400) := by norm_num
      have eb : ((16/25)^2/4 : ℝ) = (64/625) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1557/4000)) t, abs_mul ((69/400)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/4000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (69/400)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (64/625))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (81/100) with h | h810
  · refine go (16/25) (81/100) (by norm_num) h640 h (by norm_num)
      ((81/100) - (81/100)^3/6 + (81/100)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(3/125)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/125))]; norm_num
    · rw [show |(_:ℝ)| = |(519/5000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (519/5000))]; norm_num
    · have ey : (1211/1000 - 173*(16/25)/100 : ℝ) = (519/5000) := by norm_num
      have ez : (3/5 - 9*(16/25)/10 : ℝ) = (3/125) := by norm_num
      have eb : ((81/100)^2/4 : ℝ) = (6561/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((519/5000)) t, abs_mul ((3/125)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (519/5000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/125)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (6561/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(16/25)/100 : ℝ) = (519/5000) := by norm_num
      have ez : (3/5 - 9*(16/25)/10 : ℝ) = (3/125) := by norm_num
      have eb : ((81/100)^2/4 : ℝ) = (6561/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((519/5000)) t, abs_mul ((3/125)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (519/5000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/125)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (6561/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (49/50) with h | h980
  · refine go (81/100) (49/50) (by norm_num) h810 h (by norm_num)
      ((49/50) - (49/50)^3/6 + (49/50)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-129/1000)| by norm_num, abs_of_nonpos (by norm_num : (-129/1000) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-1903/10000)| by norm_num, abs_of_nonpos (by norm_num : (-1903/10000) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(81/100)/100 : ℝ) = (-1903/10000) := by norm_num
      have ez : (3/5 - 9*(81/100)/10 : ℝ) = (-129/1000) := by norm_num
      have eb : ((49/50)^2/4 : ℝ) = (2401/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-1903/10000)) t, abs_mul ((-129/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-1903/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-129/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2401/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(81/100)/100 : ℝ) = (-1903/10000) := by norm_num
      have ez : (3/5 - 9*(81/100)/10 : ℝ) = (-129/1000) := by norm_num
      have eb : ((49/50)^2/4 : ℝ) = (2401/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-1903/10000)) t, abs_mul ((-129/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-1903/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-129/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2401/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (1) with h | h1000
  · refine go (49/50) (1) (by norm_num) h980 h (by norm_num)
      ((1) - (1)^3/6 + (1)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-141/500)| by norm_num, abs_of_nonpos (by norm_num : (-141/500) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-1211/2500)| by norm_num, abs_of_nonpos (by norm_num : (-1211/2500) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(49/50)/100 : ℝ) = (-1211/2500) := by norm_num
      have ez : (3/5 - 9*(49/50)/10 : ℝ) = (-141/500) := by norm_num
      have eb : ((1)^2/4 : ℝ) = (1/4) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-1211/2500)) t, abs_mul ((-141/500)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-1211/2500) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-141/500) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/4))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(49/50)/100 : ℝ) = (-1211/2500) := by norm_num
      have ez : (3/5 - 9*(49/50)/10 : ℝ) = (-141/500) := by norm_num
      have eb : ((1)^2/4 : ℝ) = (1/4) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-1211/2500)) t, abs_mul ((-141/500)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-1211/2500) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-141/500) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/4))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (107/100) with h | h1070
  · refine go (1) (107/100) (by norm_num) h1000 h (by norm_num)
      1 (sin_le_one u)
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-3/10)| by norm_num, abs_of_nonpos (by norm_num : (-3/10) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-519/1000)| by norm_num, abs_of_nonpos (by norm_num : (-519/1000) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(1)/100 : ℝ) = (-519/1000) := by norm_num
      have ez : (3/5 - 9*(1)/10 : ℝ) = (-3/10) := by norm_num
      have eb : ((107/100)^2/4 : ℝ) = (11449/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-519/1000)) t, abs_mul ((-3/10)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-519/1000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-3/10) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (11449/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(1)/100 : ℝ) = (-519/1000) := by norm_num
      have ez : (3/5 - 9*(1)/10 : ℝ) = (-3/10) := by norm_num
      have eb : ((107/100)^2/4 : ℝ) = (11449/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-519/1000)) t, abs_mul ((-3/10)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-519/1000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-3/10) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (11449/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (119/100) with h | h1190
  · refine go (107/100) (119/100) (by norm_num) h1070 h (by norm_num)
      1 (sin_le_one u)
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-363/1000)| by norm_num, abs_of_nonpos (by norm_num : (-363/1000) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-6401/10000)| by norm_num, abs_of_nonpos (by norm_num : (-6401/10000) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(107/100)/100 : ℝ) = (-6401/10000) := by norm_num
      have ez : (3/5 - 9*(107/100)/10 : ℝ) = (-363/1000) := by norm_num
      have eb : ((119/100)^2/4 : ℝ) = (14161/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-6401/10000)) t, abs_mul ((-363/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-6401/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-363/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (14161/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(107/100)/100 : ℝ) = (-6401/10000) := by norm_num
      have ez : (3/5 - 9*(107/100)/10 : ℝ) = (-363/1000) := by norm_num
      have eb : ((119/100)^2/4 : ℝ) = (14161/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-6401/10000)) t, abs_mul ((-363/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-6401/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-363/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (14161/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (67/50) with h | h1340
  · refine go (119/100) (67/50) (by norm_num) h1190 h (by norm_num)
      1 (sin_le_one u)
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-471/1000)| by norm_num, abs_of_nonpos (by norm_num : (-471/1000) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-8477/10000)| by norm_num, abs_of_nonpos (by norm_num : (-8477/10000) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(119/100)/100 : ℝ) = (-8477/10000) := by norm_num
      have ez : (3/5 - 9*(119/100)/10 : ℝ) = (-471/1000) := by norm_num
      have eb : ((67/50)^2/4 : ℝ) = (4489/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-8477/10000)) t, abs_mul ((-471/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-8477/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-471/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4489/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(119/100)/100 : ℝ) = (-8477/10000) := by norm_num
      have ez : (3/5 - 9*(119/100)/10 : ℝ) = (-471/1000) := by norm_num
      have eb : ((67/50)^2/4 : ℝ) = (4489/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-8477/10000)) t, abs_mul ((-471/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-8477/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-471/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4489/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (37/25) with h | h1480
  · refine go (67/50) (37/25) (by norm_num) h1340 h (by norm_num)
      1 (sin_le_one u)
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-303/500)| by norm_num, abs_of_nonpos (by norm_num : (-303/500) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-692/625)| by norm_num, abs_of_nonpos (by norm_num : (-692/625) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(67/50)/100 : ℝ) = (-692/625) := by norm_num
      have ez : (3/5 - 9*(67/50)/10 : ℝ) = (-303/500) := by norm_num
      have eb : ((37/25)^2/4 : ℝ) = (1369/2500) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-692/625)) t, abs_mul ((-303/500)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-692/625) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-303/500) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1369/2500))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(67/50)/100 : ℝ) = (-692/625) := by norm_num
      have ez : (3/5 - 9*(67/50)/10 : ℝ) = (-303/500) := by norm_num
      have eb : ((37/25)^2/4 : ℝ) = (1369/2500) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-692/625)) t, abs_mul ((-303/500)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-692/625) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-303/500) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1369/2500))]
      nlinarith only [ht0, ht, h2, h3, h4]
  have h : u ≤ (3/2) := by linarith
  refine go (37/25) (3/2) (by norm_num) h1480 h (by norm_num)
    1 (sin_le_one u)
    (by norm_num) ?_ ?_ ?_ ?_
  · rw [show |(_:ℝ)| = |(-183/250)| by norm_num, abs_of_nonpos (by norm_num : (-183/250) ≤ (0:ℝ))]; norm_num
  · rw [show |(_:ℝ)| = |(-6747/5000)| by norm_num, abs_of_nonpos (by norm_num : (-6747/5000) ≤ (0:ℝ))]; norm_num
  · have ey : (1211/1000 - 173*(37/25)/100 : ℝ) = (-6747/5000) := by norm_num
    have ez : (3/5 - 9*(37/25)/10 : ℝ) = (-183/250) := by norm_num
    have eb : ((3/2)^2/4 : ℝ) = (9/16) := by norm_num
    rw [ey, ez, eb]
    unfold expU
    rw [abs_mul ((-6747/5000)) t, abs_mul ((-183/250)) t, abs_of_pos ht0,
      abs_of_nonpos (by norm_num : (-6747/5000) ≤ (0:ℝ)),
      abs_of_nonpos (by norm_num : (-183/250) ≤ (0:ℝ)),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ (9/16))]
    nlinarith only [ht0, ht, h2, h3, h4]
  · have ey : (1211/1000 - 173*(37/25)/100 : ℝ) = (-6747/5000) := by norm_num
    have ez : (3/5 - 9*(37/25)/10 : ℝ) = (-183/250) := by norm_num
    have eb : ((3/2)^2/4 : ℝ) = (9/16) := by norm_num
    rw [ey, ez, eb]
    unfold expU
    rw [abs_mul ((-6747/5000)) t, abs_mul ((-183/250)) t, abs_of_pos ht0,
      abs_of_nonpos (by norm_num : (-6747/5000) ≤ (0:ℝ)),
      abs_of_nonpos (by norm_num : (-183/250) ≤ (0:ℝ)),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ (9/16))]
    nlinarith only [ht0, ht, h2, h3, h4]

end DukesSignedInvolutions


/-!
# The Fourier form of the window inequality

At `t = exp (θ i)` the two sums `gf n 0 t ± gf n 1 t`, divided by `t^(n(n-1)/2)`, satisfy
real trigonometric recurrences (`gf_add`, `gf_sub`).  Extracting coefficients, the
difference `coef n p (i+2) - coef n p i` is an integral of a main term, which is bounded
below near zero, and two error terms.  `windowIneq_of_errorBound` shows that
`WindowIneq n` follows from the single analytic inequality `ErrorBound n` when `n ≥ 161`.
`ErrorBound` is proved in `ErrorBound.lean`.
-/

namespace DukesSignedInvolutions

open Finset Real intervalIntegral

/-- `sin (L θ) / sin θ` as a sum of cosines. -/
noncomputable def dir (L : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ range L, cos (((L:ℝ) - 1 - 2*j) * θ)

/-- The transposition factor in the step from rank `n` to rank `n+2`. -/
noncomputable def domF (n : ℕ) (θ : ℝ) : ℝ := 2 * cos (n*θ) * dir (n+1) θ

/-- The unrestricted-sign sum, split by the parity of the number of transpositions. -/
noncomputable def evenOdd (θ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (2, 0)
  | n+2 => (2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).1 + domF n θ * (evenOdd θ n).2,
      2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).2 + domF n θ * (evenOdd θ n).1)

/-- The alternating-sign sum. -/
noncomputable def altF (θ : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | n+2 => -2 * Complex.I * (sin ((n+1)*θ) : ℂ) * altF θ (n+1) + (domF n θ : ℂ) * altF θ n

/-- Majorant of the alternating-sign sum. -/
noncomputable def altM (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => 2 * |sin ((n+1)*θ)| * altM θ (n+1) + |domF n θ| * altM θ n

/-- Majorant of the unrestricted-sign sum. -/
noncomputable def allM (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | n+2 => 2 * |cos ((n+1)*θ)| * allM θ (n+1) + |domF n θ| * allM θ n

/-- The centre `n(n-1)/2`. -/
def mid : ℕ → ℕ
  | 0 => 0
  | n+1 => mid n + n

lemma two_mid (n : ℕ) : 2 * (mid n : ℤ) = (n:ℤ)*(n-1) := by
  induction n with
  | zero => simp [mid]
  | succ n ih =>
    have : (mid (n+1) : ℤ) = mid n + n := by simp [mid]
    rw [this]; push_cast; linear_combination ih

/-! ### The generating functions on the unit circle -/

noncomputable def cis (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

lemma cis_pow (x : ℝ) (k : ℕ) : cis x ^ k = cis (k*x) := by
  unfold cis; rw [← Complex.exp_nat_mul]; push_cast; ring_nf

lemma cis_eq (x : ℝ) : cis x = (cos x : ℂ) + (sin x : ℂ) * Complex.I := by
  unfold cis
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma cis_add_neg (x : ℝ) : cis (-x) + cis x = 2 * (cos x : ℂ) := by
  rw [cis_eq, cis_eq, cos_neg, sin_neg]; push_cast; ring

lemma cis_neg_sub (x : ℝ) : cis (-x) - cis x = -2 * Complex.I * (sin x : ℂ) := by
  rw [cis_eq, cis_eq, cos_neg, sin_neg]; push_cast; ring

/-- `1 + t^2 + ⋯ + t^(2L-2)` on the circle. -/
lemma sum_cis (L : ℕ) (θ : ℝ) :
    ∑ j ∈ range L, (cis θ ^ 2) ^ j = cis (((L:ℝ)-1)*θ) * (dir L θ : ℂ) := by
  set S : ℂ := ∑ j ∈ range L, cis ((2*(j:ℝ) - ((L:ℝ)-1))*θ) with hS
  have h1 : ∑ j ∈ range L, (cis θ ^ 2) ^ j = cis (((L:ℝ)-1)*θ) * S := by
    rw [hS, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← pow_mul, cis_pow, ← cis_add]
    congr 1
    push_cast; ring
  have h2 : S = ∑ j ∈ range L, cis (-((2*(j:ℝ) - ((L:ℝ)-1))*θ)) := by
    rw [hS, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    have e : ((L - 1 - j : ℕ) : ℝ) = (L:ℝ) - 1 - j := by
      rw [show L - 1 - j = L - (1+j) by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    congr 1
    rw [e]; ring
  have h3 : S = (dir L θ : ℂ) := by
    have h4 : S + S = 2 * (dir L θ : ℂ) := by
      conv_lhs => arg 2; rw [h2]
      rw [hS, ← sum_add_distrib, dir]
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [add_comm, cis_add_neg]
      push_cast
      rw [← Complex.cos_neg]
      ring_nf
    linear_combination h4 / 2
  rw [h1, h3]

lemma cis_factor (n : ℕ) (θ : ℝ) :
    (∑ r : Fin (n+1), (cis θ ^ (2*(n - r.val)+1) + cis θ ^ (2*(n - r.val)+1 + 4*r.val))) =
      cis ((2*(n:ℝ)+1)*θ) * (domF n θ : ℂ) := by
  have h : cis θ + cis θ ^ (2*n+1) = cis (((n:ℝ)+1)*θ) * (2 * (cos (n*θ) : ℂ)) := by
    rw [← cis_add_neg, mul_add, ← cis_add, ← cis_add, cis_pow]
    congr 1
    · congr 1; ring
    · congr 1; push_cast; ring
  rw [sum_pow_split, sum_cis, h, domF]
  have : cis ((2*(n:ℝ)+1)*θ) = cis (((n:ℝ)+1)*θ) * cis ((((n+1 : ℕ):ℝ)-1)*θ) := by
    rw [← cis_add]; congr 1; push_cast; ring
  rw [this]; push_cast; ring

lemma mid_two (n : ℕ) (θ : ℝ) :
    cis ((mid (n+2) : ℝ)*θ) = cis (((n:ℝ)+1)*θ) * cis ((mid (n+1) : ℝ)*θ) ∧
    cis ((mid (n+2) : ℝ)*θ) = cis ((2*(n:ℝ)+1)*θ) * cis ((mid n : ℝ)*θ) := by
  have e1 : (mid (n+2) : ℝ) = mid (n+1) + (n+1) := by
    change (((mid (n+1) + (n+1) : ℕ)) : ℝ) = _
    push_cast; ring
  have e2 : (mid (n+1) : ℝ) = mid n + n := by
    change (((mid n + n : ℕ)) : ℝ) = _
    push_cast; ring
  constructor <;> rw [← cis_add] <;> congr 1
  · rw [e1]; ring
  · rw [e1, e2]; ring

lemma gf_add (θ : ℝ) (n : ℕ) : gf n 0 (cis θ) + gf n 1 (cis θ) =
    cis ((mid n : ℝ)*θ) * (((evenOdd θ n).1 + (evenOdd θ n).2 : ℝ) : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      rw [gf_zero 0 (by norm_num), gf_zero 1 (by norm_num)]
      simp [mid, evenOdd, cis]
    | 1, _ =>
      rw [gf_one 0 (by norm_num), gf_one 1 (by norm_num)]
      simp [mid, evenOdd, cis]
      norm_num
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have hz : cis θ ^ (2*n+2) = cis (((n:ℝ)+1)*θ) * cis (((n:ℝ)+1)*θ) := by
        rw [cis_pow, ← cis_add]; congr 1; push_cast; ring
      have hc : 1 + cis θ ^ (2*n+2) = cis (((n:ℝ)+1)*θ) * (2 * (cos ((n+1)*θ) : ℂ)) := by
        rw [hz, ← cis_add_neg, mul_add, ← cis_add (((n:ℝ)+1)*θ) (-(((n:ℝ)+1)*θ)), add_neg_cancel]
        simp [cis]
      have key : gf (n+2) 0 (cis θ) + gf (n+2) 1 (cis θ) =
          (1 + cis θ ^ (2*n+2)) * (gf (n+1) 0 (cis θ) + gf (n+1) 1 (cis θ)) +
          (∑ r : Fin (n+1), (cis θ ^ (2*(n - r.val)+1) + cis θ ^ (2*(n - r.val)+1 + 4*r.val))) *
            (gf n 0 (cis θ) + gf n 1 (cis θ)) := by
        rw [gf_rec n 0 (by norm_num), gf_rec n 1 (by norm_num), Nat.sub_zero, Nat.sub_self]
        ring
      rw [key, h0, h1, cis_factor, hc]
      obtain ⟨m1, m2⟩ := mid_two n θ
      simp only [evenOdd]
      push_cast
      linear_combination (-(2 * Complex.cos (((n:ℂ)+1)*θ) *
          (((evenOdd θ (n+1)).1 : ℂ) + (evenOdd θ (n+1)).2))) * m1 -
        ((domF n θ : ℂ) * (((evenOdd θ n).1 : ℂ) + (evenOdd θ n).2)) * m2

lemma gf_sub (θ : ℝ) (n : ℕ) :
    gf n 0 (cis θ) - gf n 1 (cis θ) = cis ((mid n : ℝ)*θ) * altF θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      rw [gf_zero 0 (by norm_num), gf_zero 1 (by norm_num)]
      simp [mid, altF, cis]
    | 1, _ =>
      rw [gf_one 0 (by norm_num), gf_one 1 (by norm_num)]
      simp [altF]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have hz : cis θ ^ (2*n+2) = cis (((n:ℝ)+1)*θ) * cis (((n:ℝ)+1)*θ) := by
        rw [cis_pow, ← cis_add]; congr 1; push_cast; ring
      have hc : 1 - cis θ ^ (2*n+2) =
          cis (((n:ℝ)+1)*θ) * (-2 * Complex.I * (sin ((n+1)*θ) : ℂ)) := by
        rw [hz, ← cis_neg_sub, mul_sub, ← cis_add (((n:ℝ)+1)*θ) (-(((n:ℝ)+1)*θ)), add_neg_cancel]
        simp [cis]
      have key : gf (n+2) 0 (cis θ) - gf (n+2) 1 (cis θ) =
          (1 - cis θ ^ (2*n+2)) * (gf (n+1) 0 (cis θ) - gf (n+1) 1 (cis θ)) +
          (∑ r : Fin (n+1), (cis θ ^ (2*(n - r.val)+1) + cis θ ^ (2*(n - r.val)+1 + 4*r.val))) *
            (gf n 0 (cis θ) - gf n 1 (cis θ)) := by
        rw [gf_rec n 0 (by norm_num), gf_rec n 1 (by norm_num), Nat.sub_zero, Nat.sub_self]
        ring
      rw [key, h0, h1, cis_factor, hc]
      obtain ⟨m1, m2⟩ := mid_two n θ
      simp only [altF]
      linear_combination (-(-2 * Complex.I * (sin ((n+1)*θ) : ℂ) * altF θ (n+1))) * m1 -
        ((domF n θ : ℂ) * altF θ n) * m2

/-! ### Symmetries -/

lemma dir_neg (L : ℕ) (θ : ℝ) : dir L (-θ) = dir L θ := by
  unfold dir; simp [mul_neg]

lemma domF_neg (n : ℕ) (θ : ℝ) : domF n (-θ) = domF n θ := by
  unfold domF; rw [dir_neg]; simp [mul_neg]

lemma cos_nat_reflect (m : ℤ) (θ : ℝ) : cos (m*(π-θ)) = (-1)^m * cos (m*θ) := by
  rw [mul_sub, cos_int_mul_pi_sub]

lemma domF_reflect (n : ℕ) (θ : ℝ) : domF n (π-θ) = domF n θ := by
  have h : dir (n+1) (π-θ) = (-1)^n * dir (n+1) θ := by
    unfold dir
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have e : (((n+1 : ℕ):ℝ) - 1 - 2*j) = (((n:ℤ) - 2*j : ℤ) : ℝ) := by push_cast; ring
    rw [e, cos_nat_reflect]
    congr 1
    rw [zpow_sub₀ (by norm_num), zpow_mul]
    norm_num
  have h' : cos (n*(π-θ)) = (-1)^n * cos (n*θ) := by
    simpa using cos_nat_reflect (n:ℤ) θ
  unfold domF
  rw [h, h']
  have : ((-1:ℝ)^n) * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (2 * cos (n*θ) * dir (n+1) θ) * this

lemma altM_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ altM θ n ∧ 0 ≤ altM θ (n+1) := by
  induction n with
  | zero => simp [altM]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := ih.1; have := ih.2
    rw [altM]; positivity

lemma allM_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ allM θ n ∧ 0 ≤ allM θ (n+1) := by
  induction n with
  | zero => simp [allM]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := ih.1; have := ih.2
    rw [allM]; positivity

lemma altF_le (θ : ℝ) (n : ℕ) : ‖altF θ n‖ ≤ altM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [altF, altM]
    | 1, _ => simp [altF, altM]
    | n+2, ih =>
      rw [altF, altM]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_mul]
        simp only [norm_neg, RCLike.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ih (n+1) (by omega)) (by positivity)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ih n (by omega)) (abs_nonneg _)

lemma evenOdd_le (θ : ℝ) (n : ℕ) : |(evenOdd θ n).1| + |(evenOdd θ n).2| ≤ allM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [evenOdd, allM]
    | 1, _ => simp [evenOdd, allM]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have key : ∀ a b c d : ℝ, |2 * cos ((n+1)*θ) * a + domF n θ * b| +
          |2 * cos ((n+1)*θ) * c + domF n θ * d| ≤
          2 * |cos ((n+1)*θ)| * (|a| + |c|) + |domF n θ| * (|d| + |b|) := by
        intro a b c d
        have := abs_add_le (2 * cos ((n+1)*θ) * a) (domF n θ * b)
        have := abs_add_le (2 * cos ((n+1)*θ) * c) (domF n θ * d)
        simp only [abs_mul, Nat.abs_ofNat] at *
        linarith
      rw [allM]
      simp only [evenOdd]
      refine (key _ _ _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)

lemma altM_neg (θ : ℝ) (n : ℕ) : altM (-θ) n = altM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n+2, ih =>
      rw [altM, altM, ih n (by omega), ih (n+1) (by omega), domF_neg, mul_neg, sin_neg, abs_neg]

lemma altM_reflect (θ : ℝ) (n : ℕ) : altM (π-θ) n = altM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n+2, ih =>
      have h : |sin ((n+1)*(π-θ))| = |sin ((n+1)*θ)| := by
        have e : ((n:ℝ)+1)*(π-θ) = ((n+1 : ℕ):ℝ)*π - (n+1)*θ := by push_cast; ring
        rw [e, sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_neg_one_pow, one_mul]
      rw [altM, altM, ih n (by omega), ih (n+1) (by omega), domF_reflect, h]

lemma evenOdd_neg (θ : ℝ) (n : ℕ) : evenOdd (-θ) n = evenOdd θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n+2, ih =>
      rw [evenOdd, evenOdd, ih n (by omega), ih (n+1) (by omega), domF_neg, mul_neg, cos_neg]

lemma evenOdd_reflect (θ : ℝ) (n : ℕ) :
    (evenOdd (π-θ) n).1 = (-1)^(mid n) * (evenOdd θ n).1 ∧
    (evenOdd (π-θ) n).2 = -((-1)^(mid n) * (evenOdd θ n).2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [evenOdd, mid]
    | 1, _ => simp [evenOdd, mid]
    | n+2, ih =>
      obtain ⟨a0, b0⟩ := ih n (by omega)
      obtain ⟨a1, b1⟩ := ih (n+1) (by omega)
      have h : cos ((n+1)*(π-θ)) = (-1)^(n+1) * cos ((n+1)*θ) := by
        have := cos_nat_reflect ((n+1 : ℕ) : ℤ) θ
        rw [zpow_natCast] at this
        simpa using this
      have s1 : (-1:ℝ)^(mid (n+2)) = (-1)^(n+1) * (-1)^(mid (n+1)) := by
        rw [← pow_add]; congr 1; change mid (n+1) + (n+1) = _; omega
      have s2 : (-1:ℝ)^(mid (n+2)) = -(-1)^(mid n) := by
        have : mid (n+2) = mid n + (2*n+1) := by
          change mid n + n + (n+1) = _; omega
        rw [this, pow_add, pow_succ, pow_mul]; simp
      simp only [evenOdd, a0, b0, a1, b1, h, domF_reflect]
      constructor
      · linear_combination (-(2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).1)) * s1 -
          (domF n θ * (evenOdd θ n).2) * s2
      · linear_combination (2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).2) * s1 +
          (domF n θ * (evenOdd θ n).1) * s2

lemma continuous_dir (L : ℕ) : Continuous (dir L) := by unfold dir; fun_prop

lemma continuous_domF (n : ℕ) : Continuous (domF n) := by
  have := continuous_dir (n+1); unfold domF; fun_prop

lemma continuous_evenOdd (n : ℕ) :
    Continuous (fun θ => (evenOdd θ n).1) ∧ Continuous (fun θ => (evenOdd θ n).2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [evenOdd, continuous_const]
    | 1, _ => simp [evenOdd, continuous_const]
    | n+2, ih =>
      obtain ⟨a0, b0⟩ := ih n (by omega)
      obtain ⟨a1, b1⟩ := ih (n+1) (by omega)
      have := continuous_domF n
      simp only [evenOdd]
      exact ⟨by fun_prop, by fun_prop⟩

lemma continuous_altF (n : ℕ) : Continuous (fun θ => altF θ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [altF, continuous_const]
    | 1, _ => simp [altF, continuous_const]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have := continuous_domF n
      simp only [altF]
      fun_prop

lemma continuous_altM (n : ℕ) : Continuous (fun θ => altM θ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [altM, continuous_const]
    | 1, _ => simp [altM, continuous_const]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have := continuous_domF n
      simp only [altM]
      fun_prop

lemma continuous_allM (n : ℕ) : Continuous (fun θ => allM θ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [allM, continuous_const]
    | 1, _ => simp [allM, continuous_const]
    | n+2, ih =>
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have := continuous_domF n
      simp only [allM]
      fun_prop

/-! ### Coefficient extraction -/

lemma integral_cis (m : ℤ) : ∫ θ in (-π)..π, cis (m*θ) = if m = 0 then 2*(π:ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [cis, two_mul]
  · have hm : (m:ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : (fun θ : ℝ => cis (m*θ)) = fun θ : ℝ => Complex.exp (((m:ℂ)*Complex.I) * θ) := by
      funext θ; unfold cis; push_cast; ring_nf
    rw [e, integral_exp_mul_complex hm]
    have : Complex.exp ((m:ℂ)*Complex.I*(π:ℝ)) = Complex.exp ((m:ℂ)*Complex.I*((-π : ℝ))) := by
      have : (m:ℂ)*Complex.I*(π:ℝ) =
          (m:ℂ)*Complex.I*((-π : ℝ)) + m * (2*π*Complex.I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

lemma integral_coeff (n p k : ℕ) :
    ∫ θ in (-π)..π, cis (-(k:ℝ)*θ) * gf n p (cis θ) = 2*(π:ℂ) * freq n p k := by
  have e : ∀ θ : ℝ, cis (-(k:ℝ)*θ) * gf n p (cis θ) =
      ∑ j ∈ range (n*(n-1)+1+k), (freq n p j : ℂ) * cis ((((j:ℤ)-k : ℤ) : ℝ)*θ) := by
    intro θ
    have : gf n p (cis θ) = ∑ j ∈ range (n*(n-1)+1+k), (freq n p j : ℂ) * cis θ ^ j := by
      rw [gf_eq_sum]
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      have : n*(n-1) < j := by rw [mem_range] at hj; omega
      rw [freq_eq_zero this]; simp
    rw [this, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : cis ((((j:ℤ)-k : ℤ) : ℝ)*θ) = cis (-(k:ℝ)*θ) * cis θ ^ j := by
      rw [cis_pow, ← cis_add]; congr 1; push_cast; ring
    rw [this]; ring
  simp only [e]
  rw [integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_cis]
    rw [sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hj
      rw [if_neg (by omega), mul_zero]
    · intro hk
      have : n*(n-1) < k := by rw [mem_range] at hk; omega
      rw [freq_eq_zero this]; simp
  · intro j _
    apply Continuous.intervalIntegrable
    unfold cis; fun_prop

/-- The part of `evenOdd` selected by the parity of the length `i`. -/
noncomputable def sel (i n : ℕ) (θ : ℝ) : ℝ :=
  if Even i then (evenOdd θ n).1 else (evenOdd θ n).2

lemma continuous_sel (i n : ℕ) : Continuous (sel i n) := by
  unfold sel
  split_ifs
  · exact (continuous_evenOdd n).1
  · exact (continuous_evenOdd n).2

lemma abs_sel_le (i n : ℕ) (θ : ℝ) : |sel i n θ| ≤ allM θ n := by
  have := evenOdd_le θ n
  unfold sel
  split_ifs
  · linarith [abs_nonneg (evenOdd θ n).2]
  · linarith [abs_nonneg (evenOdd θ n).1]

lemma integral_symm_half (f : ℝ → ℝ) (hf : Continuous f) (he : ∀ θ, f (-θ) = f θ) :
    ∫ θ in (-π)..π, f θ = 2 * ∫ θ in (0:ℝ)..(π/2), (f θ + f (π-θ)) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf.intervalIntegrable a b
  have h1 : ∫ θ in (-π)..0, f θ = ∫ θ in (0:ℝ)..π, f θ := by
    have := integral_comp_neg (a := 0) (b := π) f
    rw [neg_zero] at this
    rw [← this]
    simp only [he]
  have h2 : ∫ θ in (π/2)..π, f θ = ∫ θ in (0:ℝ)..(π/2), f (π-θ) := by
    rw [integral_comp_sub_left, sub_zero]
    congr 1
    ring
  have h3 : IntervalIntegrable (fun θ => f (π-θ)) MeasureTheory.volume 0 (π/2) :=
    (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π), h1, integral_add (hi _ _) h3,
    ← h2, integral_add_adjacent_intervals (hi _ _) (hi _ _), two_mul]

/-- The difference of two coefficients as a main integral and an error. -/
theorem coef_diff (n p i : ℕ) (hp : p < 2) :
    |π/2 * ((freq n p (i+2) : ℝ) - freq n p i) +
      ∫ θ in (0:ℝ)..(π/2), sin θ * sin ((((i:ℤ)+1-mid n : ℤ) : ℝ)*θ) * sel i n θ|
      ≤ ∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n := by
  set x : ℤ := (i:ℤ)+1-mid n with hx
  set ε : ℝ := (-1)^p with hε
  set M : ℝ → ℝ := fun θ => sin θ * sin (x*θ) * ((evenOdd θ n).1 + (evenOdd θ n).2) with hM
  set E : ℝ → ℝ := fun θ => sin θ * (ε * (-Complex.I * cis (-(x:ℝ)*θ) * altF θ n).re) with hE
  have hcF := continuous_altF n
  have hc1 := (continuous_evenOdd n).1
  have hc2 := (continuous_evenOdd n).2
  have hcM : Continuous M := by rw [hM]; fun_prop
  have hcE : Continuous E := by
    rw [hE]; unfold cis; fun_prop
  -- the pointwise identity
  have hpt : ∀ θ : ℝ, ((cis (-((i+2 : ℕ):ℝ)*θ) * gf n p (cis θ) -
      cis (-(i:ℝ)*θ) * gf n p (cis θ))).re = -M θ + E θ := by
    intro θ
    have hg : gf n p (cis θ) = cis ((mid n : ℝ)*θ) *
        ((((evenOdd θ n).1 + (evenOdd θ n).2 : ℝ) : ℂ) + (ε:ℂ) * altF θ n) / 2 := by
      have a := gf_add θ n
      have s := gf_sub θ n
      rw [hε]
      interval_cases p
      · push_cast at a s ⊢; linear_combination (a + s) / 2
      · push_cast at a s ⊢; linear_combination (a - s) / 2
    have hc : cis (-((i+2 : ℕ):ℝ)*θ) * cis ((mid n : ℝ)*θ) - cis (-(i:ℝ)*θ) * cis ((mid n : ℝ)*θ)
        = -2 * Complex.I * (sin θ : ℂ) * cis (-(x:ℝ)*θ) := by
      have e1 : cis (-((i+2 : ℕ):ℝ)*θ) * cis ((mid n : ℝ)*θ) = cis (-(x:ℝ)*θ) * cis (-θ) := by
        rw [← cis_add, ← cis_add]; congr 1; rw [hx]; push_cast; ring
      have e2 : cis (-(i:ℝ)*θ) * cis ((mid n : ℝ)*θ) = cis (-(x:ℝ)*θ) * cis θ := by
        rw [← cis_add, ← cis_add]; congr 1; rw [hx]; push_cast; ring
      rw [e1, e2, ← mul_sub, cis_neg_sub]; ring
    have h : cis (-((i+2 : ℕ):ℝ)*θ) * gf n p (cis θ) - cis (-(i:ℝ)*θ) * gf n p (cis θ) =
        (sin θ : ℂ) * ((-Complex.I * cis (-(x:ℝ)*θ)) *
          ((((evenOdd θ n).1 + (evenOdd θ n).2 : ℝ) : ℂ)) +
          (ε:ℂ) * (-Complex.I * cis (-(x:ℝ)*θ) * altF θ n)) := by
      rw [hg]
      linear_combination (((((evenOdd θ n).1 + (evenOdd θ n).2 : ℝ) : ℂ) +
        (ε:ℂ) * altF θ n) / 2) * hc
    have hre : (-Complex.I * cis (-(x:ℝ)*θ)).re = -sin (x*θ) := by
      have : -Complex.I * cis (-(x:ℝ)*θ) =
          ((-sin (x*θ) : ℝ) : ℂ) + ((-cos (x*θ) : ℝ) : ℂ) * Complex.I := by
        rw [cis_eq, neg_mul (x:ℝ) θ, cos_neg, sin_neg]
        push_cast
        linear_combination (Complex.sin ((x:ℂ)*θ)) * Complex.I_sq
      rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero]
    rw [h, Complex.re_ofReal_mul, Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul, hre,
      hM, hE]
    ring
  have hint : ∀ k : ℕ, IntervalIntegrable (fun θ => cis (-(k:ℝ)*θ) * gf n p (cis θ))
      MeasureTheory.volume (-π) π := by
    intro k
    apply Continuous.intervalIntegrable
    unfold gf cis; fun_prop
  have htot : 2*π * ((freq n p (i+2) : ℝ) - freq n p i) = ∫ θ in (-π)..π, (-M θ + E θ) := by
    have h := congrArg Complex.re (congrArg₂ (· - ·) (integral_coeff n p (i+2))
      (integral_coeff n p i))
    rw [← integral_sub (hint (i+2)) (hint i)] at h
    have hr := Complex.reCLM.intervalIntegral_comp_comm ((hint (i+2)).sub (hint i))
    simp only [Complex.reCLM_apply, hpt] at hr
    rw [hr, h]
    simp [Complex.mul_re]
    ring
  -- the main part
  have hMeven : ∀ θ, M (-θ) = M θ := by
    intro θ
    simp only [hM, evenOdd_neg, mul_neg, sin_neg]
    ring
  have hMhalf : ∀ θ, M θ + M (π-θ) = 2 * (sin θ * sin (x*θ) * sel i n θ) := by
    intro θ
    obtain ⟨r1, r2⟩ := evenOdd_reflect θ n
    have hs : sin (x*(π-θ)) = -((-1:ℝ)^x * sin (x*θ)) := by
      rw [mul_sub, sin_int_mul_pi_sub]
    have hsign : (-1:ℝ)^x * (-1)^(mid n) = if Even i then -1 else 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
        show x + (mid n : ℤ) = ((i+1 : ℕ):ℤ) by rw [hx]; push_cast; ring, zpow_natCast, pow_succ]
      split_ifs with h
      · rw [h.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring
    simp only [hM, sin_pi_sub, hs, r1, r2, sel]
    split_ifs at hsign ⊢
    · linear_combination (-(sin θ * sin (x*θ) * ((evenOdd θ n).1 - (evenOdd θ n).2))) * hsign
    · linear_combination (-(sin θ * sin (x*θ) * ((evenOdd θ n).1 - (evenOdd θ n).2))) * hsign
  have hMint : ∫ θ in (-π)..π, M θ =
      4 * ∫ θ in (0:ℝ)..(π/2), sin θ * sin (x*θ) * sel i n θ := by
    rw [integral_symm_half M hcM hMeven]
    simp only [hMhalf]
    rw [intervalIntegral.integral_const_mul]
    ring
  -- the error part
  have hEbound : |∫ θ in (-π)..π, E θ| ≤ 4 * ∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n := by
    set N : ℝ → ℝ := fun θ => |sin θ| * altM θ n with hN
    have hcN : Continuous N := by
      have := continuous_altM n
      rw [hN]; fun_prop
    have h1 : |∫ θ in (-π)..π, E θ| ≤ ∫ θ in (-π)..π, N θ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (by linarith [pi_pos]) (Filter.Eventually.of_forall
        fun θ _ => ?_) (hcN.intervalIntegrable _ _)
      rw [Real.norm_eq_abs, hE, hN]
      simp only [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hε1 : |ε| = 1 := by rw [hε, abs_neg_one_pow]
      rw [hε1, one_mul]
      refine (Complex.abs_re_le_norm _).trans ?_
      have : ‖cis (-(x:ℝ)*θ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, this, one_mul]
      exact altF_le θ n
    have h2 : ∫ θ in (-π)..π, N θ = 4 * ∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n := by
      rw [integral_symm_half N hcN (fun θ => by simp only [hN, altM_neg, sin_neg, abs_neg])]
      have : ∫ θ in (0:ℝ)..(π/2), (N θ + N (π-θ)) =
          ∫ θ in (0:ℝ)..(π/2), 2 * (sin θ * altM θ n) := by
        refine integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by positivity)] at hθ
        have : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
        simp only [hN, sin_pi_sub, altM_reflect, abs_of_nonneg this]
        ring
      rw [this, intervalIntegral.integral_const_mul]
      ring
    exact h1.trans h2.le
  have hsum : ∫ θ in (-π)..π, (-M θ + E θ) =
      -(∫ θ in (-π)..π, M θ) + ∫ θ in (-π)..π, E θ := by
    rw [integral_add (f := fun θ => -M θ) (g := E) (hcM.neg.intervalIntegrable _ _)
      (hcE.intervalIntegrable _ _),
      intervalIntegral.integral_neg]
  have h := htot
  rw [hsum, hMint] at h
  have : π/2 * ((freq n p (i+2) : ℝ) - freq n p i) +
      ∫ θ in (0:ℝ)..(π/2), sin θ * sin (x*θ) * sel i n θ = (∫ θ in (-π)..π, E θ) / 4 := by
    linarith
  rw [this, abs_div, Nat.abs_ofNat]
  linarith

/-! ### The main term near zero -/

lemma mul_lower {X Y a b : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : 1 - a ≤ X) (h2 : 1 - b ≤ Y) : 1 - (a+b) ≤ X*Y := by
  rcases le_total a 1 with h | h
  swap
  · nlinarith [mul_nonneg hX hY]
  rcases le_total b 1 with h' | h'
  swap
  · nlinarith [mul_nonneg hX hY]
  nlinarith [mul_le_mul h1 h2 (by linarith) hX, mul_nonneg ha hb]

lemma sum_sq_offsets (m : ℕ) :
    ∑ j ∈ range (m+1), ((m:ℝ) - 2*j)^2 = (m:ℝ)*(m+1)*(m+2)/3 := by
  have h1 : ∀ k : ℕ, ∑ j ∈ range k, (j:ℝ) = k*(k-1)/2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ k : ℕ, ∑ j ∈ range k, (j:ℝ)^2 = k*(k-1)*(2*k-1)/6 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  have e : ∀ j : ℕ, ((m:ℝ) - 2*j)^2 = (m:ℝ)^2 - 4*m*j + 4*(j:ℝ)^2 := fun j => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, h1, h2]
  push_cast; ring

lemma dir_lower (m : ℕ) (θ : ℝ) :
    ((m:ℝ)+1) * (1 - θ^2 * (m*(m+2)/6)) ≤ dir (m+1) θ := by
  have h : ∑ j ∈ range (m+1), (1 - (((m:ℝ) - 2*j)*θ)^2/2) ≤ dir (m+1) θ := by
    unfold dir
    refine sum_le_sum fun j _ => ?_
    have e : (((m+1 : ℕ):ℝ) - 1 - 2*j) = (m:ℝ) - 2*j := by push_cast; ring
    rw [e]
    exact one_sub_sq_div_two_le_cos
  have e : ∑ j ∈ range (m+1), (1 - (((m:ℝ) - 2*j)*θ)^2/2) =
      (m+1) - θ^2/2 * ∑ j ∈ range (m+1), ((m:ℝ) - 2*j)^2 := by
    rw [mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [e, sum_sq_offsets] at h
  linear_combination h

lemma dir_nonneg (m : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h : (m:ℝ)*θ ≤ π/2) : 0 ≤ dir (m+1) θ := by
  unfold dir
  refine sum_nonneg fun j hj => ?_
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e : (((m+1 : ℕ):ℝ) - 1 - 2*j) = (m:ℝ) - 2*j := by push_cast; ring
  rw [e]
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : -(m:ℝ)*θ ≤ ((m:ℝ) - 2*j)*θ := mul_le_mul_of_nonneg_right (by linarith) h0
  have h2 : ((m:ℝ) - 2*j)*θ ≤ (m:ℝ)*θ := mul_le_mul_of_nonneg_right (by linarith) h0
  exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

/-- Near zero each part is nonnegative and at least a fixed share of its value at zero. -/
lemma evenOdd_lower (θ : ℝ) (h0 : 0 ≤ θ) (N : ℕ) (hN : (N:ℝ)*θ ≤ π/2) (n : ℕ) (hn : n ≤ N) :
    (0 ≤ (evenOdd θ n).1 ∧ (evenOdd 0 n).1 * (1 - θ^2*(n:ℝ)^3/6) ≤ (evenOdd θ n).1) ∧
    (0 ≤ (evenOdd θ n).2 ∧ (evenOdd 0 n).2 * (1 - θ^2*(n:ℝ)^3/6) ≤ (evenOdd θ n).2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih, hn with
    | 0, _, _ => simp [evenOdd]
    | 1, _, _ =>
      simp only [evenOdd]
      refine ⟨⟨by norm_num, ?_⟩, le_rfl, by simp⟩
      push_cast
      nlinarith [sq_nonneg θ]
    | n+2, ih, hn =>
      have H0 := ih n (by omega) (by omega)
      have H1 := ih (n+1) (by omega) (by omega)
      have hn1 : ((n:ℝ)+1)*θ ≤ π/2 := le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : n+1 ≤ N)) h0) hN
      have hn0 : (n:ℝ)*θ ≤ π/2 := le_trans (mul_le_mul_of_nonneg_right
        (by linarith) h0) hn1
      have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
      have hc1 : 0 ≤ cos ((n+1)*θ) :=
        cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [pi_pos]) (mul_nonneg (by linarith) h0), hn1⟩
      have hc0 : 0 ≤ cos (n*θ) :=
        cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [pi_pos]) (mul_nonneg hn' h0), hn0⟩
      have hd := dir_nonneg n θ h0 hn0
      have hD : 0 ≤ domF n θ := by unfold domF; positivity
      have hD0 : domF n 0 = 2*((n:ℝ)+1) := by
        unfold domF dir
        simp
      have hC0 : cos (((n:ℝ)+1)*0) = 1 := by simp
      -- relative lower bounds for the two factors
      set L : ℕ → ℝ := fun k => 1 - θ^2*(k:ℝ)^3/6 with hL
      have single : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u * L (n+1) ≤ v →
          (2*u) * L (n+2) ≤ 2 * cos ((n+1)*θ) * v := by
        intro u v hu hv h
        have a := @one_sub_sq_div_two_le_cos (((n:ℝ)+1)*θ)
        have key : L (n+2) ≤ cos ((n+1)*θ) * max (L (n+1)) 0 := by
          have := mul_lower (X := cos ((n+1)*θ)) (Y := max (L (n+1)) 0)
            (a := (((n:ℝ)+1)*θ)^2/2) (b := θ^2*((n+1 : ℕ):ℝ)^3/6) hc1 (le_max_right _ _)
            (by positivity) (by positivity) a (le_max_left _ _)
          refine le_trans ?_ this
          rw [hL]; push_cast
          nlinarith [mul_nonneg (sq_nonneg θ) hn', mul_nonneg (sq_nonneg θ) (mul_nonneg hn' hn'),
            sq_nonneg θ]
        have hm : u * max (L (n+1)) 0 ≤ v := by
          rw [mul_max_of_nonneg _ _ hu, mul_zero]; exact max_le h hv
        have := mul_le_mul_of_nonneg_left hm hc1
        nlinarith [mul_le_mul_of_nonneg_left key hu]
      have double : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u * L n ≤ v →
          (2*((n:ℝ)+1) * u) * L (n+2) ≤ domF n θ * v := by
        intro u v hu hv h
        have a := @one_sub_sq_div_two_le_cos ((n:ℝ)*θ)
        have b := dir_lower n θ
        have hd' : 1 - θ^2 * (n*(n+2)/6) ≤ dir (n+1) θ / (n+1) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hd0 : 0 ≤ dir (n+1) θ / (n+1) := by positivity
        have h1 := mul_lower hc0 hd0 (by positivity) (by positivity) a hd'
        have key : L (n+2) ≤ (cos (n*θ) * (dir (n+1) θ / (n+1))) * max (L n) 0 := by
          have := mul_lower (X := cos (n*θ) * (dir (n+1) θ / (n+1))) (Y := max (L n) 0)
            (a := ((n:ℝ)*θ)^2/2 + θ^2 * (n*(n+2)/6)) (b := θ^2*(n:ℝ)^3/6)
            (mul_nonneg hc0 hd0) (le_max_right _ _)
            (by positivity) (by positivity) h1 (le_max_left _ _)
          refine le_trans ?_ this
          rw [hL]; push_cast
          nlinarith [mul_nonneg (sq_nonneg θ) hn', mul_nonneg (sq_nonneg θ) (mul_nonneg hn' hn'),
            sq_nonneg θ]
        have hm : u * max (L n) 0 ≤ v := by
          rw [mul_max_of_nonneg _ _ hu, mul_zero]; exact max_le h hv
        have e : domF n θ = 2*((n:ℝ)+1) * (cos (n*θ) * (dir (n+1) θ / (n+1))) := by
          unfold domF
          have : ((n:ℝ)+1) ≠ 0 := by positivity
          field_simp
        rw [e]
        have h3 := mul_le_mul_of_nonneg_left key (show 0 ≤ 2*((n:ℝ)+1)*u by positivity)
        have h4 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*((n:ℝ)+1) *
          (cos (n*θ) * (dir (n+1) θ / (n+1))) by positivity)
        nlinarith [h3, h4]
      have nz : ∀ k, (0 ≤ (evenOdd 0 k).1 ∧ 0 ≤ (evenOdd 0 k).2) := by
        intro k
        have : ∀ k, (0 ≤ (evenOdd 0 k).1 ∧ 0 ≤ (evenOdd 0 k).2) ∧
            (0 ≤ (evenOdd 0 (k+1)).1 ∧ 0 ≤ (evenOdd 0 (k+1)).2) := by
          intro k
          induction k with
          | zero => simp [evenOdd]
          | succ k ih =>
            refine ⟨ih.2, ?_⟩
            have hD : 0 ≤ domF k 0 := by
              unfold domF dir; simp; positivity
            obtain ⟨⟨a, b⟩, c, d⟩ := ih
            simp only [evenOdd, mul_zero, cos_zero, mul_one]
            exact ⟨by positivity, by positivity⟩
        exact (this k).1
      obtain ⟨⟨a0, a0'⟩, b0, b0'⟩ := H0
      obtain ⟨⟨a1, a1'⟩, b1, b1'⟩ := H1
      have z0 := nz n
      have z1 := nz (n+1)
      have e1 : (evenOdd 0 (n+2)).1 = 2 * (evenOdd 0 (n+1)).1 +
          2*((n:ℝ)+1) * (evenOdd 0 n).2 := by
        simp only [evenOdd, hC0, hD0, mul_one]
      have e2 : (evenOdd 0 (n+2)).2 = 2 * (evenOdd 0 (n+1)).2 +
          2*((n:ℝ)+1) * (evenOdd 0 n).1 := by
        simp only [evenOdd, hC0, hD0, mul_one]
      have r1 : (evenOdd θ (n+2)).1 = 2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).1 +
          domF n θ * (evenOdd θ n).2 := by simp only [evenOdd]
      have r2 : (evenOdd θ (n+2)).2 = 2 * cos ((n+1)*θ) * (evenOdd θ (n+1)).2 +
          domF n θ * (evenOdd θ n).1 := by simp only [evenOdd]
      refine ⟨⟨by rw [r1]; positivity, ?_⟩, by rw [r2]; positivity, ?_⟩
      · rw [e1, r1, add_mul]
        exact add_le_add (single _ _ z1.1 a1 a1') (double _ _ z0.2 b0 b0')
      · rw [e2, r2, add_mul]
        exact add_le_add (single _ _ z1.2 b1 b1') (double _ _ z0.1 a0 a0')

/-- From rank 5 on each parity of the number of transpositions has a share of `2/5`. -/
lemma share (n : ℕ) (hn : 5 ≤ n) :
    2/5 * (total n : ℝ) ≤ (evenOdd 0 n).1 ∧ 2/5 * (total n : ℝ) ≤ (evenOdd 0 n).2 := by
  have hD : ∀ k : ℕ, domF k 0 = 2*((k:ℝ)+1) := fun k => by unfold domF dir; simp
  have r : ∀ k, evenOdd 0 (k+2) =
      (2 * (evenOdd 0 (k+1)).1 + 2*((k:ℝ)+1) * (evenOdd 0 k).2,
       2 * (evenOdd 0 (k+1)).2 + 2*((k:ℝ)+1) * (evenOdd 0 k).1) := by
    intro k
    simp only [evenOdd, hD, mul_zero, cos_zero, mul_one]
  have key : ∀ k, 5 ≤ k →
      (2/5 * (total k : ℝ) ≤ (evenOdd 0 k).1 ∧ 2/5 * (total k : ℝ) ≤ (evenOdd 0 k).2) ∧
      (2/5 * (total (k+1) : ℝ) ≤ (evenOdd 0 (k+1)).1 ∧
        2/5 * (total (k+1) : ℝ) ≤ (evenOdd 0 (k+1)).2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [r, total]
      norm_num [evenOdd]
    | succ k hk ih =>
      refine ⟨ih.2, ?_⟩
      have ht : (total (k+2) : ℝ) = 2 * total (k+1) + 2*((k:ℝ)+1) * total k := by
        rw [total]; push_cast; ring
      obtain ⟨⟨a, b⟩, c, d⟩ := ih
      have hk' : (0:ℝ) ≤ 2*((k:ℝ)+1) := by positivity
      rw [show k+1+1 = k+2 from rfl, r, ht]
      constructor <;> dsimp only <;>
        nlinarith [mul_le_mul_of_nonneg_left a hk', mul_le_mul_of_nonneg_left b hk']
  exact (key n hn).1

/-! ### Reduction of the window inequality to one estimate -/

/-- The analytic estimate to which the window inequality reduces: the two error integrals are
smaller than the guaranteed size of the main integral. It is proved in `ErrorBound.lean`
(`errorBound`). -/
def ErrorBound (n : ℕ) : Prop :=
  (∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n) +
    (∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n)
  < 3/4 * total n / ((n:ℝ)^4 * √n)

lemma main_lower (n i : ℕ) (hn : 161 ≤ n) (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 2*n) :
    3/4 * (total n : ℝ) / ((n:ℝ)^4 * √n) - (∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n) ≤
      ∫ θ in (0:ℝ)..(π/2), sin θ * sin (x*θ) * sel i n θ := by
  have hnr : (161:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set s : ℝ := √n with hs
  have hs2 : s^2 = n := by rw [hs, sq_sqrt hn0.le]
  have hs12 : (25/2 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hn0.le]; linarith
  have hs0 : 0 < s := by linarith
  set w : ℝ := √6 with hw
  have hw2 : w^2 = 6 := by rw [hw, sq_sqrt (by norm_num)]
  have hw1 : (2449/1000 : ℝ) ≤ w := by
    rw [hw, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hw3 : w ≤ 245/100 := by
    rw [hw, Real.sqrt_le_left (by norm_num)]; norm_num
  set a : ℝ := w / (n*s) with ha
  set φ : ℝ := π/(2*n) with hφ
  have ha0 : 0 ≤ a := by positivity
  have hns : (2000:ℝ) ≤ n*s := by
    have := mul_le_mul hnr hs12 (by norm_num) hn0.le
    linarith only [this]
  have haa : a ≤ 245/200000 := by
    rw [ha, div_le_iff₀ (by positivity)]; linarith
  have haφ : a ≤ φ := by
    rw [ha, hφ, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := pi_gt_three
    have : w * 2 ≤ π * s := by nlinarith only [mul_le_mul h3.le hs12 (by norm_num) pi_pos.le, hw3]
    nlinarith only [mul_le_mul_of_nonneg_left this hn0.le]
  have hφ2 : φ ≤ π/2 := by
    rw [hφ, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) pi_pos.le
  have hxa : x*a ≤ 2*w/s := by
    have h1 : x*a ≤ (2*n)*a := mul_le_mul_of_nonneg_right hx2 ha0
    have h2 : (2*(n:ℝ))*a = 2*w/s := by rw [ha]; field_simp
    linarith
  have hxa2 : x*a ≤ 2/5 := by
    refine hxa.trans ?_
    rw [div_le_iff₀ hs0]; linarith
  set f : ℝ → ℝ := fun θ => sin θ * sin (x*θ) * sel i n θ with hf
  have hcs := continuous_sel i n
  have hcf : Continuous f := by rw [hf]; fun_prop
  have hfi : ∀ u v : ℝ, IntervalIntegrable f MeasureTheory.volume u v :=
    fun u v => hcf.intervalIntegrable u v
  have hsplit : ∫ θ in (0:ℝ)..(π/2), f θ =
      (∫ θ in (0:ℝ)..a, f θ) + (∫ θ in a..φ, f θ) + ∫ θ in φ..(π/2), f θ := by
    rw [integral_add_adjacent_intervals (hfi _ _) (hfi _ _),
      integral_add_adjacent_intervals (hfi _ _) (hfi _ _)]
  have hsel : ∀ θ, 0 ≤ θ → θ ≤ φ → 0 ≤ sel i n θ ∧
      2/5 * (total n : ℝ) * (1 - θ^2*(n:ℝ)^3/6) ≤ sel i n θ := by
    intro θ h0 h
    have hN : (n:ℝ)*θ ≤ π/2 := by
      have := mul_le_mul_of_nonneg_left h hn0.le
      have e : (n:ℝ)*φ = π/2 := by rw [hφ]; field_simp
      linarith
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := evenOdd_lower θ h0 n hN n le_rfl
    obtain ⟨s1, s2⟩ := share n (by omega)
    have ht : (0:ℝ) ≤ 2/5 * total n := by positivity
    have go : ∀ v z : ℝ, 0 ≤ v → z * (1 - θ^2*(n:ℝ)^3/6) ≤ v → 2/5 * (total n : ℝ) ≤ z →
        2/5 * (total n : ℝ) * (1 - θ^2*(n:ℝ)^3/6) ≤ v := by
      intro v z hv h1 h2
      rcases le_total 0 (1 - θ^2*(n:ℝ)^3/6) with h3 | h3
      · exact (mul_le_mul_of_nonneg_right h2 h3).trans h1
      · exact (mul_nonpos_of_nonneg_of_nonpos ht h3).trans hv
    unfold sel
    split_ifs
    · exact ⟨a1, go _ _ a1 a2 s1⟩
    · exact ⟨b1, go _ _ b1 b2 s2⟩
  have hmid : 0 ≤ ∫ θ in a..φ, f θ := by
    refine integral_nonneg haφ fun θ hθ => ?_
    have h0 : 0 ≤ θ := ha0.trans hθ.1
    have hθ2 : θ ≤ π/2 := hθ.2.trans hφ2
    have h1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
    have h2 : 0 ≤ sin (x*θ) := by
      refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) h0) ?_
      have h3 : x*θ ≤ (2*n)*φ := mul_le_mul hx2 hθ.2 h0 (by positivity)
      have e : (2*(n:ℝ))*φ = π := by rw [hφ]; field_simp
      linarith
    exact mul_nonneg (mul_nonneg h1 h2) (hsel θ h0 hθ.2).1
  have htail : -(∫ θ in φ..(π/2), sin θ * allM θ n) ≤ ∫ θ in φ..(π/2), f θ := by
    have hc := continuous_allM n
    rw [← intervalIntegral.integral_neg]
    refine integral_mono_on hφ2 ((by fun_prop : Continuous fun θ => -(sin θ * allM θ n))
      |>.intervalIntegrable _ _) (hfi _ _) fun θ hθ => ?_
    have h0 : 0 ≤ θ := (ha0.trans haφ).trans hθ.1
    have h1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hθ.2, pi_pos])
    have h2 : |sin (x*θ) * sel i n θ| ≤ allM θ n := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sel_le _ _ _)
    have h3 := mul_le_mul_of_nonneg_left (abs_le.mp h2).1 h1
    simp only [hf]
    linarith
  have hnear : 3/4 * (total n : ℝ) / ((n:ℝ)^4 * s) ≤ ∫ θ in (0:ℝ)..a, f θ := by
    set c : ℝ := 24/25 * x * (2/5 * total n) with hc
    set g : ℝ → ℝ := fun θ => c * (θ^2 - (n:ℝ)^3/6 * θ^4) with hg
    have hg' : ∫ θ in (0:ℝ)..a, g θ = c * (a^3/3 - (n:ℝ)^3/6 * (a^5/5)) := by
      simp only [hg]
      rw [intervalIntegral.integral_const_mul, integral_sub, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow]
      · norm_num
      · exact (by fun_prop : Continuous fun θ : ℝ => θ^2).intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun θ : ℝ => (n:ℝ)^3/6 * θ^4).intervalIntegrable _ _
    have ha2 : (n:ℝ)^3/6 * a^2 = 1 := by
      rw [ha, div_pow, mul_pow, hs2, hw2]; field_simp
    have hval : c * (a^3/3 - (n:ℝ)^3/6 * (a^5/5)) = c * (2*a^3/15) := by
      have : (n:ℝ)^3/6 * (a^5/5) = a^3/5 := by
        linear_combination (a^3/5) * ha2
      rw [this]; ring
    have ha3 : a^3 = 6*w / ((n:ℝ)^4 * s) := by
      have e : (n*s)^3 = (n:ℝ)^4 * s := by
        rw [mul_pow, show s^3 = s^2 * s by ring, hs2]; ring
      rw [ha, div_pow, e, show w^3 = w^2 * w by ring, hw2]
    have hfinal : 3/4 * (total n : ℝ) / ((n:ℝ)^4 * s) ≤ c * (2*a^3/15) := by
      rw [ha3, hc]
      have e : 24/25 * x * (2/5 * (total n : ℝ)) * (2 * (6 * w / ((n:ℝ)^4 * s)) / 15) =
          (192/625 * x * w) * total n / ((n:ℝ)^4 * s) := by ring
      rw [e]
      gcongr
      have := mul_le_mul hx1 hw1 (by norm_num) (by linarith : (0:ℝ) ≤ x)
      linarith only [this]
    refine hfinal.trans ?_
    rw [← hval, ← hg']
    refine integral_mono_on ha0 ((by rw [hg]; fun_prop : Continuous g).intervalIntegrable _ _)
      (hfi _ _) fun θ hθ => ?_
    obtain ⟨h0, h1⟩ := hθ
    have hsθ := hsel θ h0 (h1.trans haφ)
    have hθa : θ ≤ 245/200000 := h1.trans haa
    have hxθ : x*θ ≤ 2/5 := (mul_le_mul_of_nonneg_left h1 (by linarith)).trans hxa2
    have hxθ0 : 0 ≤ x*θ := mul_nonneg (by linarith) h0
    have sin_low : ∀ y : ℝ, 0 ≤ y → y ≤ 2/5 → 97/100 * y ≤ sin y := by
      intro y hy0 hy1
      have h := Real.sin_ge_sub_cube hy0
      have h2 : y^2 ≤ (2/5)^2 := pow_le_pow_left₀ hy0 hy1 2
      have h3 := mul_le_mul_of_nonneg_left h2 hy0
      rw [show y^3 = y*y^2 by ring] at h
      linarith only [h, h3, hy0]
    have s1 : 99/100 * θ ≤ sin θ := by
      have h := Real.sin_ge_sub_cube h0
      have h2 : θ^2 ≤ (245/200000)^2 := pow_le_pow_left₀ h0 hθa 2
      have h3 := mul_le_mul_of_nonneg_left h2 h0
      rw [show θ^3 = θ*θ^2 by ring] at h
      linarith only [h, h3, h0]
    have s2 := sin_low (x*θ) hxθ0 hxθ
    have hL : 0 ≤ 1 - θ^2*(n:ℝ)^3/6 := by
      have h2 : θ^2 ≤ a^2 := pow_le_pow_left₀ h0 h1 2
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (n:ℝ)^3/6 by positivity)
      rw [ha2] at h3
      linarith
    have hprod : 24/25 * x * θ^2 ≤ sin θ * sin (x*θ) := by
      have h := mul_le_mul s1 s2 (by positivity) (le_trans (by positivity) s1)
      have : 0 ≤ x * θ^2 := mul_nonneg (by linarith) (sq_nonneg _)
      linear_combination h + (3/10000 : ℝ) * this
    have h := mul_le_mul hprod hsθ.2 (mul_nonneg (by positivity) hL)
      (le_trans (mul_nonneg (by positivity) (sq_nonneg θ)) hprod)
    simp only [hg, hf, hc]
    linear_combination h
  rw [hsplit]
  linarith

/-- The window inequality at rank `n ≥ 161` follows from the analytic estimate. -/
theorem windowIneq_of_errorBound (n : ℕ) (hn : 161 ≤ n) (h : ErrorBound n) : WindowIneq n := by
  intro p hp i hi
  unfold ErrorBound at h
  have hm := two_mid n
  by_cases hi0 : i < 0
  · have hc : coef n p i = 0 := by unfold coef; rw [if_pos hi0]
    refine ⟨fun _ => by rw [hc]; exact Nat.zero_le _, fun h' => ?_⟩
    have : (0:ℤ) ≤ (n:ℤ)*(n-1) := by
      have : (1:ℤ) ≤ n := by omega
      exact mul_nonneg (by omega) (by omega)
    omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi0)
  rw [show (k:ℤ)+2 = ((k+2 : ℕ):ℤ) by push_cast; ring, coef_natCast, coef_natCast]
  rw [← hm] at hi ⊢
  have hd := coef_diff n p k hp
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  set x : ℤ := (k:ℤ)+1-mid n with hx
  have hxa : |x| ≤ 2*n := by
    have : 2*((k:ℤ)+1) - 2*(mid n : ℤ) = 2*x := by rw [hx]; ring
    rw [this, abs_mul, abs_two] at hi
    omega
  obtain ⟨hx1, hx2⟩ := abs_le.mp hxa
  have hpi := pi_pos
  have half : ∀ y : ℤ, 1 ≤ y → y ≤ 2*n →
      (∫ θ in (0:ℝ)..(π/2), sin θ * altM θ n) <
        ∫ θ in (0:ℝ)..(π/2), sin θ * sin ((y:ℝ)*θ) * sel k n θ := by
    intro y y1 y2
    have := main_lower n k hn y (by exact_mod_cast y1) (by exact_mod_cast y2)
    linarith
  constructor
  · intro hlt
    have hneg : 1 ≤ -x := by omega
    have H := half (-x) hneg (by omega)
    have e : ∫ θ in (0:ℝ)..(π/2), sin θ * sin (((-x : ℤ):ℝ)*θ) * sel k n θ =
        -∫ θ in (0:ℝ)..(π/2), sin θ * sin ((x:ℝ)*θ) * sel k n θ := by
      rw [← intervalIntegral.integral_neg]
      refine integral_congr fun θ _ => ?_
      simp only [Int.cast_neg, neg_mul, sin_neg, mul_neg]
    rw [e] at H
    have : (0:ℝ) < π/2 * ((freq n p (k+2) : ℝ) - freq n p k) := by linarith
    have h3 := pos_of_mul_pos_right this (by positivity)
    exact_mod_cast (by linarith : (freq n p k : ℝ) ≤ freq n p (k+2))
  · intro hlt
    have hpos : 1 ≤ x := by omega
    have H := half x hpos hx2
    have h3 : π/2 * ((freq n p (k+2) : ℝ) - freq n p k) < 0 := by linarith
    have h4 : (freq n p (k+2) : ℝ) - freq n p k < 0 := by
      by_contra hc
      exact absurd h3 (not_lt.mpr (mul_nonneg (by positivity) (not_lt.mp hc)))
    exact_mod_cast (by linarith : (freq n p (k+2) : ℝ) ≤ freq n p k)

end DukesSignedInvolutions


/-!
# The two error integrals

`errorBound` proves `ErrorBound n` for every `n ≥ 161`.  Near zero the alternating-sign
majorant is bounded by induction with a Gaussian factor (`altM_le`); away from zero both
majorants are bounded by `uM`, which loses a fixed factor at every large rank (`uM_le`).
-/

namespace DukesSignedInvolutions

open Finset Real intervalIntegral

/-! ### The ratio of consecutive totals -/

lemma total_pos (n : ℕ) : (0:ℝ) < total n := by
  have : ∀ n, 0 < total n ∧ 0 < total (n+1) := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [total]; omega
  exact_mod_cast (this n).1

lemma total_cast (k : ℕ) :
    (total (k+2) : ℝ) = 2 * total (k+1) + 2*((k:ℝ)+1) * total k := by
  rw [total]; push_cast; ring

/-- `total (k+1) / total k` lies between `1 + √(2k+1)` and `1 + √(2k+3)`. -/
lemma ratio_bounds (k : ℕ) :
    (1 + √(2*(k:ℝ)+1)) * total k ≤ total (k+1) ∧
    (total (k+1) : ℝ) ≤ (1 + √(2*(k:ℝ)+3)) * total k := by
  induction k with
  | zero =>
    have h : (1:ℝ) ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
    simp [total]
    constructor <;> linarith
  | succ k ih =>
    have hT := total_pos k
    have hT1 := total_pos (k+1)
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
    rw [show k+1+1 = k+2 from rfl, total_cast, Nat.cast_add, Nat.cast_one,
      show 2*((k:ℝ)+1)+1 = 2*k+3 by ring, show 2*((k:ℝ)+1)+3 = 2*k+5 by ring]
    set a := √(2*(k:ℝ)+1) with ha
    set c := √(2*(k:ℝ)+3) with hc
    set d := √(2*(k:ℝ)+5) with hd
    have ha2 : a^2 = 2*k+1 := sq_sqrt (by positivity)
    have hc2 : c^2 = 2*k+3 := sq_sqrt (by positivity)
    have ha0 : 0 ≤ a := sqrt_nonneg _
    have hc0 : 0 ≤ c := sqrt_nonneg _
    obtain ⟨lo, hi⟩ := ih
    constructor
    · have h1 : (c-1) * total (k+1) ≤ 2*((k:ℝ)+1) * total k := by
        have h2 : (0:ℝ) ≤ c - 1 := by
          have : 1 ≤ c := by
            rw [hc, Real.le_sqrt (by norm_num) (by positivity)]; linarith
          linarith
        have := mul_le_mul_of_nonneg_left hi h2
        have e : (c-1) * ((1+c) * total k) = 2*((k:ℝ)+1) * total k := by
          linear_combination (total k : ℝ) * hc2
        linarith
      linarith
    · have h3 : 2*((k:ℝ)+1) ≤ (d-1) * (1+a) := by
        have h4 : a + 2/(a+1) ≤ d := by
          rw [hd, Real.le_sqrt (by positivity) (by positivity)]
          have : a+1 ≠ 0 := by positivity
          have e : (2*(k:ℝ)+5) - (a + 2/(a+1))^2 = 4*a/(a+1)^2 := by
            rw [show 2*(k:ℝ)+5 = a^2+4 by rw [ha2]; ring]
            field_simp
            ring
          have : 0 ≤ 4*a/(a+1)^2 := by positivity
          linarith
        have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1+a by positivity)
        have e : (a + 2/(a+1)) * (1+a) = a^2 + a + 2 := by
          have : a+1 ≠ 0 := by positivity
          field_simp
          ring
        nlinarith only [h5, e, ha2]
      have h6 : 2*((k:ℝ)+1) * total k ≤ (d-1) * total (k+1) := by
        have h7 : 0 ≤ d - 1 := by
          have : 1 ≤ d := by
            rw [hd, Real.le_sqrt (by norm_num) (by positivity)]; linarith
          linarith
        have h8 := mul_le_mul_of_nonneg_right h3 hT.le
        have h9 := mul_le_mul_of_nonneg_left lo h7
        rw [mul_assoc (d-1)] at h8
        exact h8.trans h9
      linarith

/-! ### The majorant of the alternating-sign sum near zero -/

lemma cos_le_exp_half_sq (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ π/2) : cos x ≤ exp (-x^2/2) := by
  have key : AntitoneOn (fun y => cos y * exp (y^2/2)) (Set.Icc 0 (π/2)) := by
    have hd : ∀ y : ℝ, HasDerivAt (fun y => cos y * exp (y^2/2))
        (-sin y * exp (y^2/2) + cos y * (exp (y^2/2) * y)) y := by
      intro y
      have h2 : HasDerivAt (fun y : ℝ => y^2/2) y y := by
        refine ((hasDerivAt_pow 2 y).div_const 2).congr_deriv ?_
        push_cast; ring
      exact (hasDerivAt_cos y).mul h2.exp
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    obtain ⟨y0, y1⟩ := hy
    have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], y1⟩
    have ht := le_tan y0.le y1
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    rw [(hd y).deriv]
    have := mul_le_mul_of_nonneg_right ht (exp_pos (y^2/2)).le
    linarith
  have h := key (Set.left_mem_Icc.mpr (by positivity)) ⟨h0, h1⟩ h0
  simp only [cos_zero, one_mul] at h
  have e : exp (-x^2/2) = 1 / exp (x^2/2) := by
    rw [one_div, ← exp_neg]; ring_nf
  rw [e, le_div_iff₀ (exp_pos _)]
  simpa using h

/-- The quadratic decay rate. -/
noncomputable def sg (k : ℕ) : ℝ := ((k - 5 : ℕ) : ℝ)^3 / 12

/-- The exponent in the bound for `altM`. -/
noncomputable def ex (θ : ℝ) (k : ℕ) : ℝ := 6/5 * (√k - θ * (k * √k) / 2) + θ^2 * sg k

lemma sg_diff1 (k : ℕ) (hk : 1 ≤ k) : sg (k+1) - sg k ≤ (k:ℝ)^2/4 := by
  unfold sg
  rcases lt_or_ge k 5 with h | h
  · rw [show k + 1 - 5 = 0 by omega, show k - 5 = 0 by omega]; simp; positivity
  · obtain ⟨j, rfl⟩ : ∃ j, k = j+5 := ⟨k-5, by omega⟩
    rw [show j+5+1-5 = j+1 by omega, show j+5-5 = j by omega]
    have : (0:ℝ) ≤ j := Nat.cast_nonneg _
    push_cast
    nlinarith

lemma sg_diff2 (k : ℕ) : sg (k+2) - sg k ≤ (k:ℝ)^2/2 := by
  unfold sg
  rcases lt_or_ge k 5 with h | h
  · rw [show k - 5 = 0 by omega]
    interval_cases k <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j+5 := ⟨k-5, by omega⟩
    rw [show j+5+2-5 = j+2 by omega, show j+5-5 = j by omega]
    have : (0:ℝ) ≤ j := Nat.cast_nonneg _
    push_cast
    nlinarith

/-- The induction step from ranks `k`, `k+1` to rank `k+2`, for `k ≥ 3`. -/
lemma step_alt (θ : ℝ) (k : ℕ) (hk : 3 ≤ k) (h0 : 0 ≤ θ) (hθ : ((k:ℝ)+1) * θ ≤ 3/2) :
    2*(total (k+1) : ℝ) * sin (((k:ℝ)+1)*θ) * exp (ex θ (k+2) - ex θ (k+1)) +
      2*((k:ℝ)+1) * total k * exp (ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2) ≤ total (k+2) := by
  have hkr : (3:ℝ) ≤ k := by exact_mod_cast hk
  set m : ℝ := √((k:ℝ)+1) with hm
  have hm2 : m^2 = k+1 := sq_sqrt (by positivity)
  have hm1 : (2 : ℝ) ≤ m := by
    rw [hm, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hm0 : 0 < m := by linarith
  set t : ℝ := 1/m with ht
  set u : ℝ := ((k:ℝ)+1)*θ with hu
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1/2 := by
    rw [ht, div_le_iff₀ hm0]; linarith
  have hu0 : 0 ≤ u := by positivity
  have hmt : m * t = 1 := by rw [ht]; field_simp
  set p : ℝ := 2*(total (k+1) : ℝ) / total (k+2) with hp
  have hT := total_pos (k+2)
  have hT1 := total_pos (k+1)
  have hT0 := total_pos k
  -- bounds for p
  have lo := (ratio_bounds (k+1)).1
  rw [show k+1+1 = k+2 from rfl] at lo
  have elo : 2*(((k+1 : ℕ)):ℝ)+1 = 2*m^2+1 := by rw [hm2]; push_cast; ring
  rw [elo] at lo
  have s1 : m * (1414/1000) ≤ √(2*m^2+1) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith only [sq_nonneg m]
  have hup : (total (k+2) : ℝ) ≤ (1415/1000*m + 138/100) * total (k+1) := by
    have lok := (ratio_bounds k).1
    set c : ℝ := √(2*(k:ℝ)+1) with hc
    have hc2 : c^2 = 2*m^2 - 1 := by
      rw [hc, sq_sqrt (by positivity), hm2]; ring
    have hc0 : 0 ≤ c := sqrt_nonneg _
    have c1 : c ≤ 1415/1000*m := by
      have : c^2 ≤ (1415/1000*m)^2 := by nlinarith only [hc2, sq_nonneg m]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
    have c2 : 132/100*m ≤ c := by
      have : (132/100*m)^2 ≤ c^2 := by nlinarith only [hc2, hm1]
      exact le_of_pow_le_pow_left₀ two_ne_zero hc0 this
    have key : 2 + 2*c + 2*m^2 ≤ (1415/1000*m + 138/100) * (1 + c) := by
      have w : 1 ≤ (1415/1000*m - c) * (283/100*m) := by
        have h1 : (1415/1000*m - c) * (1415/1000*m + c) = (1415/1000*m)^2 - c^2 := by ring
        have h2 : (1415/1000*m - c) * (1415/1000*m + c) ≤
            (1415/1000*m - c) * (283/100*m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith only [h1, h2, hc2, sq_nonneg m]
      have w0 : 0 ≤ 1415/1000*m - c := by linarith
      have h3 : 132/100*m + 62/100 ≤ (1415/1000*m - c) * (283/100*m) * (c + 62/100) := by
        have h8 := mul_le_mul_of_nonneg_right w (show 0 ≤ c + 62/100 by linarith)
        linarith only [h8, c2]
      have h9 : 0 ≤ (283/100*m) * ((1415/1000*m - c) * (c + 62/100) +
          (1415/1000 - 62/100*(1415/1000))*m - 162/100) := by
        have h10 : 0 ≤ (m - 2) * (15/10*m - 2/10) := mul_nonneg (by linarith) (by linarith)
        nlinarith only [h3, h10, hm1]
      have h11 := nonneg_of_mul_nonneg_right h9 (show 0 < 283/100*m by positivity)
      nlinarith only [h11, hc2]
    have h4 : (total k : ℝ) * (1 + c) ≤ total (k+1) := by linarith only [lok]
    have h5 : (total (k+2) : ℝ) * (1+c) ≤ (2 + 2*c + 2*m^2) * total (k+1) := by
      have := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 2*((k:ℝ)+1) by positivity)
      rw [total_cast]
      rw [show 2*m^2 = 2*((k:ℝ)+1) by rw [hm2]]
      linear_combination this
    have h6 := h5.trans (mul_le_mul_of_nonneg_right key hT1.le)
    have h7 : (total (k+2) : ℝ) * (1+c) ≤
        ((1415/1000*m + 138/100) * total (k+1)) * (1+c) := h6.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_right h7 (by positivity)
  have hp0 : 2*t/(1415/1000 + 138/100*t) ≤ p := by
    have e : 2*t/(1415/1000 + 138/100*t) = 2/(1415/1000*m + 138/100) := by
      rw [ht]; field_simp
    rw [e, hp, div_le_div_iff₀ (by positivity) hT]
    linarith only [hup]
  have hp1 : p ≤ 2*t/(1414/1000 + t) := by
    have e : 2*t/(1414/1000 + t) = 2/(1414/1000*m + 1) := by
      rw [ht]; field_simp
    rw [e, hp, div_le_div_iff₀ hT (by positivity)]
    have : (1414/1000*m + 1) * total (k+1) ≤ (total (k+2):ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hT1.le) lo
    linarith
  -- square roots of the neighbouring ranks
  set r2 : ℝ := √((k:ℝ)+2) with hr2
  set r0 : ℝ := √(k:ℝ) with hr0
  have hr22 : r2^2 = k+2 := sq_sqrt (by positivity)
  have hr02 : r0^2 = k := sq_sqrt (by positivity)
  have hr20 : 0 ≤ r2 := sqrt_nonneg _
  have hr00 : 0 ≤ r0 := sqrt_nonneg _
  have hmr2 : m ≤ r2 := sqrt_le_sqrt (by linarith)
  have hr0m : r0 ≤ m := sqrt_le_sqrt (by linarith)
  have d1 : r2 - m ≤ t/2 := by
    have h : (r2 - m) * (r2 + m) = 1 := by linear_combination hr22 - hm2
    have h2 : (r2 - m) * (2*m) ≤ 1 := by
      rw [← h]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [ht, div_div, le_div_iff₀ (by positivity)]
    linarith
  have d2 : 3/2 * m ≤ (k+2)*r2 - (k+1)*m := by
    have e1 : ((k:ℝ)+2)*r2 = r2^3 := by rw [← hr22]; ring
    have e2 : ((k:ℝ)+1)*m = m^3 := by rw [← hm2]; ring
    rw [e1, e2]
    have h : (r2 - m) * (r2 + m) = 1 := by linear_combination hr22 - hm2
    have h2 : 0 ≤ (r2 - m)^2 * (2*r2 + m) := mul_nonneg (sq_nonneg _) (by linarith)
    have e3 : 2*(r2^3 - m^3) - 3*m = (r2 - m)^2 * (2*r2 + m) := by
      linear_combination (3*m) * h
    have := mul_nonneg (sq_nonneg (r2-m)) (show 0 ≤ 2*r2+m by linarith)
    linarith
  have hs : r2 + r0 ≤ 2*m := by
    nlinarith only [hr22, hr02, hm2, sq_nonneg (r2 - r0), hr20, hr00, hm0]
  have hs' : 1983/1000 * m ≤ r2 + r0 := by
    have h1 : (1983/1000 * m)^2 ≤ (r2 + r0)^2 := by
      have h3 : 9662/10000 * m^2 ≤ r2 * r0 := by
        have h4 : (9662/10000 * m^2)^2 ≤ (r2 * r0)^2 := by
          rw [mul_pow r2, hr22, hr02, hm2]
          nlinarith only [hkr]
        exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hr20 hr00) h4
      nlinarith only [h3, hr22, hr02, hm2, sq_nonneg m]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) h1
  have d3 : (r2 - r0) * (r2 + r0) = 2 := by linear_combination hr22 - hr02
  have d4 : 3/2 * (r2 + r0) ≤ (k+2)*r2 - k*r0 := by
    have e1 : ((k:ℝ)+2)*r2 = r2^3 := by rw [← hr22]; ring
    have e2 : (k:ℝ)*r0 = r0^3 := by rw [← hr02]; ring
    rw [e1, e2]
    have e3 : 2*(r2^3 - r0^3) - 3*(r2+r0) = (r2 - r0)^2 * ((r2 - r0)/2) := by
      linear_combination (3/2*(r2+r0)) * d3
    have := mul_nonneg (sq_nonneg (r2-r0)) (show 0 ≤ (r2-r0)/2 by linarith)
    linarith
  have htu : θ * m = u * t := by
    have : u = m^2 * θ := by rw [hu, hm2]
    rw [this]; linear_combination (-(θ*m)) * hmt
  have hθ2 : θ^2 * ((k:ℝ)+1)^2 = u^2 := by rw [hu]; ring
  have en2 : (((k+2 : ℕ)):ℝ) = k+2 := by push_cast; ring
  have en1 : (((k+1 : ℕ)):ℝ) = k+1 := by push_cast; ring
  have X1 : ex θ (k+2) - ex θ (k+1) ≤ (3/5 - 9*u/10)*t + u^2/4 := by
    have hS := sg_diff1 (k+1) (by omega)
    rw [show k+1+1 = k+2 from rfl, en1] at hS
    have h1 := mul_le_mul_of_nonneg_left hS (sq_nonneg θ)
    have h2 := mul_le_mul_of_nonneg_left d2 h0
    have e : ex θ (k+2) - ex θ (k+1) = 6/5*(r2 - m) - 3/5*(θ*((k+2)*r2 - (k+1)*m)) +
        θ^2 * (sg (k+2) - sg (k+1)) := by
      unfold ex; rw [en2, en1]; ring
    rw [e]
    linear_combination (6/5 : ℝ)*d1 + (3/5 : ℝ)*h2 + h1 + (1/4 : ℝ)*hθ2 - (9/10 : ℝ)*htu
  have X2 : ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2 ≤ (1211/1000 - 173*u/100)*t := by
    have h1 := mul_le_mul_of_nonneg_left (sg_diff2 k) (sq_nonneg θ)
    have h2 := mul_le_mul_of_nonneg_left d4 h0
    have h3 : r2 - r0 ≤ 2/(1983/1000 * m) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : (r2 - r0) * (1983/1000 * m) ≤ (r2 - r0) * (r2 + r0) :=
        mul_le_mul_of_nonneg_left hs' (by linarith)
      linarith
    have h5 : 2/(1983/1000 * m) = 2000/1983 * t := by rw [ht]; field_simp; ring
    have h6 : θ * (1983/1000 * m) ≤ θ * (r2 + r0) := mul_le_mul_of_nonneg_left hs' h0
    have e : ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2 = 6/5*(r2 - r0) -
        3/5*(θ*((k+2)*r2 - k*r0)) + (θ^2 * (sg (k+2) - sg k) - (k:ℝ)^2*θ^2/2) := by
      unfold ex; rw [en2]; ring
    rw [e]
    have h7 : 0 ≤ u*t := mul_nonneg hu0 ht0.le
    have key : 6/5*(r2 - r0) - 3/5*(θ*((k+2)*r2 - k*r0)) ≤
        6/5*(2000/1983*t) - 9/10*(θ*(1983/1000 * m)) := by
      rw [← h5]; linarith only [h2, h3, h6]
    have e9 : θ*(1983/1000 * m) = 1983/1000 * (u*t) := by linear_combination (1983/1000 : ℝ) * htu
    rw [e9] at key
    linarith only [key, h1, h7, ht0]
  have hcore := core t u p _ _ ht0 ht1 hu0 hθ X1 X2 hp0 hp1
  have h := mul_le_mul_of_nonneg_left hcore hT.le
  have ep : (total (k+2) : ℝ) * p = 2 * total (k+1) := by rw [hp]; field_simp
  have eq : (1-p) * (total (k+2) : ℝ) = 2*((k:ℝ)+1) * total k := by
    linear_combination total_cast k - ep
  rw [mul_one, mul_add] at h
  have a1 : (total (k+2) : ℝ) * (p * sin u * exp (ex θ (k+2) - ex θ (k+1))) =
      2*(total (k+1) : ℝ) * sin u * exp (ex θ (k+2) - ex θ (k+1)) := by
    linear_combination (sin u * exp (ex θ (k+2) - ex θ (k+1))) * ep
  have a2 : (total (k+2) : ℝ) * ((1-p) * exp (ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2)) =
      2*((k:ℝ)+1) * total k * exp (ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2) := by
    linear_combination (exp (ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2)) * eq
  rwa [a1, a2] at h

lemma dir_abs_le (L : ℕ) (θ : ℝ) : |dir L θ| ≤ L := by
  unfold dir
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun j _ => abs_cos_le_one _).trans ?_
  simp

lemma altM_le (n : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (hθ : (n:ℝ)*θ ≤ 3/2) (hθ1 : θ ≤ 1/100)
    (k : ℕ) (hk : k ≤ n) : altM θ k ≤ total k * exp (7/10 - ex θ k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hs0 : ∀ j : ℕ, j ≤ 5 → sg j = 0 := fun j hj => by
      unfold sg; rw [show j - 5 = 0 by omega]; simp
    have low : ∀ j : ℕ, j ≤ 5 → ∀ c : ℝ, √j ≤ c → ex θ j ≤ 6/5 * c := by
      intro j hj c hc
      unfold ex
      rw [hs0 j hj]
      have : 0 ≤ θ * (j * √j) := mul_nonneg h0 (mul_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _))
      linarith
    match k, ih, hk with
    | 0, _, _ =>
      have : ex θ 0 = 0 := by unfold ex; rw [hs0 0 (by norm_num)]; simp
      rw [this]; simp only [altM, total, Nat.cast_one, one_mul, sub_zero]
      exact one_le_exp (by norm_num)
    | 1, _, _ =>
      simp only [altM]; positivity
    | 2, _, _ =>
      have h2 : √((2:ℕ):ℝ) ≤ 1415/1000 := by
        rw [sqrt_le_left (by norm_num)]; norm_num
      have he := low 2 (by norm_num) _ h2
      have e : altM θ 2 = 2 := by
        simp [altM, domF, dir]
      have ht : (total 2 : ℝ) = 6 := by norm_num [total]
      rw [e, ht]
      have h3 : (-1 : ℝ) ≤ 7/10 - ex θ 2 := by linarith
      have h4 : (1/3 : ℝ) ≤ exp (-1) := by
        rw [exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (exp_pos _) (by
          have := Real.exp_one_lt_d9; linarith)
      have h5 := le_trans h4 (exp_le_exp.mpr h3)
      linarith
    | 3, _, _ =>
      have h2 : √((3:ℕ):ℝ) ≤ 1733/1000 := by
        rw [sqrt_le_left (by norm_num)]; norm_num
      have he := low 3 (by norm_num) _ h2
      have e : altM θ 3 ≤ 4 * (2*θ) := by
        have : altM θ 3 = 2 * |sin (2*θ)| * 2 := by
          have e2 : altM θ 2 = 2 := by simp [altM, domF, dir]
          rw [altM, e2]
          norm_num [altM]
        rw [this]
        have := abs_sin_le_abs (x := 2*θ)
        rw [abs_of_nonneg (show 0 ≤ 2*θ by linarith)] at this
        linarith
      have ht : (total 3 : ℝ) = 20 := by norm_num [total]
      rw [ht]
      have h3 : (-2 : ℝ) ≤ 7/10 - ex θ 3 := by linarith
      have h4 : (1/9 : ℝ) ≤ exp (-2) := by
        rw [exp_neg, ← one_div]
        refine one_div_le_one_div_of_le (exp_pos _) ?_
        have h6 := Real.exp_one_lt_d9
        have h7 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        nlinarith only [h6, h7, exp_pos 1]
      have h5 := le_trans h4 (exp_le_exp.mpr h3)
      linarith
    | 4, _, _ =>
      have he := low 4 (by norm_num) 2 (by
        rw [show ((4:ℕ):ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)])
      have e2 : altM θ 2 = 2 := by simp [altM, domF, dir]
      have e3 : altM θ 3 ≤ 8/100 := by
        have : altM θ 3 = 2 * |sin (2*θ)| * 2 := by
          rw [altM, e2]
          norm_num [altM]
        rw [this]
        have := abs_sin_le_abs (x := 2*θ)
        rw [abs_of_nonneg (show 0 ≤ 2*θ by linarith)] at this
        linarith
      have ed : |domF 2 θ| ≤ 6 := by
        unfold domF
        have hd := dir_abs_le 3 θ
        rw [abs_mul, abs_mul, Nat.abs_ofNat]
        have := mul_le_mul (abs_cos_le_one (((2:ℕ):ℝ)*θ)) hd (abs_nonneg _) zero_le_one
        norm_num at this ⊢
        linarith
      have e4 : altM θ 4 ≤ 13 := by
        have e : altM θ 4 = 2 * |sin (3*θ)| * altM θ 3 + |domF 2 θ| * altM θ 2 := by
          rw [show (4:ℕ) = 2+2 from rfl, altM]; norm_num
        have h1 := mul_le_mul (abs_sin_le_one (3*θ)) e3 (altM_nonneg θ 3).1 zero_le_one
        rw [e, e2]
        linarith only [h1, ed]
      have ht : (total 4 : ℝ) = 76 := by norm_num [total]
      rw [ht]
      have h3 : (-(17/10) : ℝ) ≤ 7/10 - ex θ 4 := by linarith only [he]
      have h4 : (18/100 : ℝ) ≤ exp (-(17/10)) := by
        rw [exp_neg, show (18/100:ℝ) = (100/18)⁻¹ by norm_num]
        refine inv_anti₀ (exp_pos _) ?_
        have h6 := Real.exp_one_lt_d9
        have h7 : exp (7/10) ≤ 2022/1000 := by
          refine (exp_le_expU _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
          unfold expU
          rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10)]; norm_num
        rw [show (17/10:ℝ) = 1 + 7/10 by norm_num, exp_add]
        have := mul_le_mul h6.le h7 (exp_pos _).le (by norm_num)
        linarith only [this]
      have h5 := le_trans h4 (exp_le_exp.mpr h3)
      linarith only [h5, e4]
    | j+5, ih, hk =>
      have h1 := ih (j+3) (by omega) (by omega)
      have h2 := ih (j+4) (by omega) (by omega)
      have hjn : ((j:ℝ)+3+1)*θ ≤ 3/2 := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ h0) hθ
        have : ((j+5 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
        push_cast at this; linarith
      have hstep := step_alt θ (j+3) (by omega) h0 (by push_cast; linarith)
      rw [show j+3+2 = j+5 from rfl, show j+3+1 = j+4 from rfl,
        show ((j+3 : ℕ):ℝ) = j+3 by push_cast; ring] at hstep
      have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
      have hang : 0 ≤ ((j:ℝ)+3+1)*θ := mul_nonneg (by linarith) h0
      have hsin : 0 ≤ sin (((j:ℝ)+3+1)*θ) :=
        sin_nonneg_of_nonneg_of_le_pi hang (by linarith [pi_gt_three])
      have hy : |((j:ℝ)+3)*θ| ≤ π/2 := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) h0)]
        have := pi_gt_three
        linarith [mul_le_mul_of_nonneg_right (show (j:ℝ)+3 ≤ j+3+1 by linarith) h0]
      have hdom : |domF (j+3) θ| ≤ 2*((j:ℝ)+3+1) * exp (-((j:ℝ)+3)^2*θ^2/2) := by
        unfold domF
        have hc : |cos (((j+3 : ℕ):ℝ)*θ)| ≤ exp (-((j:ℝ)+3)^2*θ^2/2) := by
          rw [show ((j+3 : ℕ):ℝ) = j+3 by push_cast; ring]
          have h3 := abs_le.mp hy
          rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨h3.1, h3.2⟩)]
          have h4 := cos_le_exp_half_sq (((j:ℝ)+3)*θ) (mul_nonneg (by linarith) h0)
            (le_trans (le_abs_self _) hy)
          refine h4.trans (le_of_eq ?_)
          congr 1; ring
        have hd := dir_abs_le (j+3+1) θ
        rw [show ((j+3+1 : ℕ):ℝ) = j+3+1 by push_cast; ring] at hd
        rw [abs_mul, abs_mul, Nat.abs_ofNat]
        have := mul_le_mul hc hd (abs_nonneg _) (exp_pos _).le
        nlinarith only [this]
      have e : altM θ (j+5) = 2 * |sin (((j:ℝ)+3+1)*θ)| * altM θ (j+4) +
          |domF (j+3) θ| * altM θ (j+3) := by
        rw [show j+5 = (j+3)+2 from rfl, altM]
        push_cast; rfl
      rw [e, abs_of_nonneg hsin]
      set C := exp (7/10 - ex θ (j+5)) with hC
      have c1 : exp (7/10 - ex θ (j+4)) = C * exp (ex θ (j+5) - ex θ (j+4)) := by
        rw [hC, ← exp_add]; ring_nf
      have c2 : exp (-((j:ℝ)+3)^2*θ^2/2) * exp (7/10 - ex θ (j+3)) =
          C * exp (ex θ (j+5) - ex θ (j+3) - ((j:ℝ)+3)^2*θ^2/2) := by
        rw [hC, ← exp_add, ← exp_add]; ring_nf
      have t1 : 2 * sin (((j:ℝ)+3+1)*θ) * altM θ (j+4) ≤
          C * (2*(total (j+4) : ℝ) * sin (((j:ℝ)+3+1)*θ) * exp (ex θ (j+5) - ex θ (j+4))) := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * sin (((j:ℝ)+3+1)*θ) by linarith)
        rw [c1] at this
        refine this.trans (le_of_eq ?_)
        ring
      have t2 : |domF (j+3) θ| * altM θ (j+3) ≤ C * (2*((j:ℝ)+3+1) * total (j+3) *
          exp (ex θ (j+5) - ex θ (j+3) - ((j:ℝ)+3)^2*θ^2/2)) := by
        have := mul_le_mul hdom h1 (altM_nonneg θ (j+3)).1 (by positivity)
        refine this.trans (le_of_eq ?_)
        linear_combination (2*((j:ℝ)+3+1) * total (j+3)) * c2
      have := mul_le_mul_of_nonneg_left hstep (exp_pos (7/10 - ex θ (j+5))).le
      rw [← hC] at this
      linarith only [this, t1, t2]

/-! ### Both majorants away from zero -/

/-- Common majorant: every singleton factor is replaced by its largest value. -/
noncomputable def uM (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | n+2 => 2 * uM θ (n+1) + |domF n θ| * uM θ n

lemma uM_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ uM θ n ∧ 0 ≤ uM θ (n+1) := by
  induction n with
  | zero => simp [uM]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := ih.1; have := ih.2
    rw [uM]; positivity

lemma major_le_uM (θ : ℝ) (n : ℕ) : altM θ n ≤ uM θ n ∧ allM θ n ≤ uM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [altM, allM, uM]
    | 1, _ => simp [altM, allM, uM]
    | n+2, ih =>
      obtain ⟨a0, b0⟩ := ih n (by omega)
      obtain ⟨a1, b1⟩ := ih (n+1) (by omega)
      rw [altM, allM, uM]
      have hu := (uM_nonneg θ n).2
      constructor
      · refine add_le_add (mul_le_mul (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))
          a1 (altM_nonneg _ _).2 (by norm_num)) (mul_le_mul_of_nonneg_left a0 (abs_nonneg _))
      · refine add_le_add (mul_le_mul (mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _))
          b1 (allM_nonneg _ _).2 (by norm_num)) (mul_le_mul_of_nonneg_left b0 (abs_nonneg _))

lemma dir_sin (L : ℕ) (θ : ℝ) : dir L θ * sin θ = sin (L*θ) := by
  have h : ∀ j : ℕ, 2 * (cos (((L:ℝ) - 1 - 2*j) * θ) * sin θ) =
      sin (((L:ℝ) - 2*j)*θ) - sin (((L:ℝ) - 2*(j+1 : ℕ))*θ) := by
    intro j
    rw [sin_sub_sin]
    push_cast
    have e1 : (((L:ℝ) - 2*j)*θ - ((L:ℝ) - 2*(j+1))*θ)/2 = θ := by ring
    have e2 : (((L:ℝ) - 2*j)*θ + ((L:ℝ) - 2*(j+1))*θ)/2 = ((L:ℝ) - 1 - 2*j)*θ := by ring
    rw [e1, e2]; ring
  have h2 : 2 * (dir L θ * sin θ) = 2 * sin (L*θ) := by
    unfold dir
    rw [sum_mul, mul_sum]
    simp only [h]
    rw [sum_range_sub' (fun j : ℕ => sin (((L:ℝ) - 2*j)*θ))]
    have : ((L:ℝ) - 2*L)*θ = -(L*θ) := by ring
    rw [this, sin_neg]
    simp [two_mul]
  linarith

/-- The transposition factor away from zero. -/
lemma domF_le (k : ℕ) (θ s : ℝ) (hs : 0 < s) (h : s ≤ sin θ) : |domF k θ| ≤ 1/s + 1 := by
  have hsin : 0 < sin θ := lt_of_lt_of_le hs h
  have e : domF k θ * sin θ = sin ((2*(k:ℝ)+1)*θ) + sin θ := by
    have h1 := dir_sin (k+1) θ
    have : domF k θ * sin θ = 2 * cos (k*θ) * sin (((k+1 : ℕ):ℝ)*θ) := by
      unfold domF; rw [← h1]; ring
    rw [this]
    have h2 : sin ((2*(k:ℝ)+1)*θ) + sin θ =
        2 * sin (((k+1 : ℕ):ℝ)*θ) * cos (k*θ) := by
      rw [sin_add_sin]
      congr 2
      · congr 1; push_cast; ring
      · ring
    rw [h2]; ring
  have h3 : |domF k θ| * sin θ ≤ 1 + sin θ := by
    rw [← abs_of_pos hsin, ← abs_mul, e, abs_of_pos hsin]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hsin]
    linarith [abs_sin_le_one ((2*(k:ℝ)+1)*θ)]
  have h4 : |domF k θ| ≤ 1/sin θ + 1 := by
    rw [show 1/sin θ + 1 = (1 + sin θ)/sin θ by field_simp, le_div_iff₀ hsin]
    exact h3
  exact h4.trans (by
    have := one_div_le_one_div_of_le hs h
    linarith)

/-- `uM θ k ≤ total k * exp (-G k)` when, at every step to rank `k+2 ≤ n`, either the
exponent `G` does not grow, or its growth `h` and the size `ρ` of the transposition factor
satisfy the displayed one-step inequality. -/
lemma uM_le (θ : ℝ) (n : ℕ) (G : ℕ → ℝ) (G0 : G 0 = 0) (G1 : G 1 = 0)
    (hstep : ∀ k, k+2 ≤ n → ∃ h ρ : ℝ, 0 ≤ h ∧ G (k+2) - G (k+1) ≤ h ∧ G (k+2) - G k ≤ 2*h ∧
      |domF k θ| ≤ 2*((k:ℝ)+1) * ρ ∧
      ((h = 0 ∧ ρ = 1) ∨
        (40 ≤ k+1 ∧ 0 ≤ ρ ∧ ρ * exp h ≤ 1 ∧ 1/5 * exp h + 4/5 * ρ * exp (2*h) ≤ 1)))
    (k : ℕ) (hk : k ≤ n) : uM θ k ≤ total k * exp (-(G k)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih, hk with
    | 0, _, _ => simp [uM, total, G0]
    | 1, _, _ => simp [uM, total, G1]
    | j+2, ih, hk =>
      have h0 := ih j (by omega) (by omega)
      have h1 := ih (j+1) (by omega) (by omega)
      have hT0 := total_pos j
      have hT1 := total_pos (j+1)
      obtain ⟨h, ρ, hh, g1, g0, hd, hcase⟩ := hstep j hk
      have hρ : 0 ≤ ρ := by
        rcases hcase with ⟨_, hρ⟩ | ⟨_, hρ, _⟩
        · rw [hρ]; norm_num
        · exact hρ
      set C := exp (-(G (j+2))) with hC
      set e := exp h with he
      have he0 : 0 < e := exp_pos _
      have hf0 : exp (2*h) = e * e := by rw [he, ← exp_add]; ring_nf
      have c1 : exp (-(G (j+1))) ≤ C * e := by
        rw [hC, he, ← exp_add, exp_le_exp]; linarith
      have c0 : exp (-(G j)) ≤ C * (e*e) := by
        rw [hC, ← hf0, ← exp_add, exp_le_exp]; linarith
      have h1' : uM θ (j+1) ≤ total (j+1) * (C * e) :=
        h1.trans (mul_le_mul_of_nonneg_left c1 hT1.le)
      have h0' : uM θ j ≤ total j * (C * (e*e)) :=
        h0.trans (mul_le_mul_of_nonneg_left c0 hT0.le)
      have hB : 2*((j:ℝ)+1) * total j = total (j+2) - 2 * total (j+1) := by
        rw [total_cast]; ring
      set A : ℝ := 2 * (total (j+1) : ℝ) with hA
      set T : ℝ := (total (j+2) : ℝ) with hT
      have hsum : A * e + (T - A) * (ρ * (e*e)) ≤ T := by
        have hT0' : 0 ≤ T := by rw [hT]; positivity
        rcases hcase with ⟨h00, hρ1⟩ | ⟨hj, _, hρ1, hmain⟩
        · have : e = 1 := by rw [he, h00, exp_zero]
          rw [this, hρ1]; linarith
        · have hp : A ≤ 1/5 * T := by
            have lo := (ratio_bounds (j+1)).1
            rw [show j+1+1 = j+2 from rfl] at lo
            have h9 : (8:ℝ) ≤ √(2*(((j+1 : ℕ)):ℝ)+1) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]
              have : (40:ℝ) ≤ ((j+1 : ℕ):ℝ) := by exact_mod_cast hj
              linarith
            have h10 : (9:ℝ) ≤ √(2*(((j+1 : ℕ)):ℝ)+1) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]
              have : (40:ℝ) ≤ ((j+1 : ℕ):ℝ) := by exact_mod_cast hj
              linarith
            have := mul_le_mul_of_nonneg_right
              (show (10:ℝ) ≤ 1 + √(2*(((j+1 : ℕ)):ℝ)+1) by linarith) hT1.le
            rw [hA, hT]
            linarith
          have h2 : ρ * (e*e) ≤ e := by
            rw [← mul_assoc]; exact mul_le_of_le_one_left he0.le hρ1
          have h3 := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h2)
          rw [hf0] at hmain
          have h4 := mul_le_mul_of_nonneg_left hmain hT0'
          linear_combination h3 + h4
      have t1 : 2 * uM θ (j+1) ≤ C * (A * e) := by
        have := mul_le_mul_of_nonneg_left h1' (show (0:ℝ) ≤ 2 by norm_num)
        refine this.trans (le_of_eq ?_)
        rw [hA]; ring
      have t2 : |domF j θ| * uM θ j ≤ C * ((T - A) * (ρ * (e*e))) := by
        have := mul_le_mul hd h0' (uM_nonneg θ j).1 (by positivity)
        refine this.trans (le_of_eq ?_)
        rw [← hB]; ring
      have := mul_le_mul_of_nonneg_left hsum (exp_pos (-(G (j+2)))).le
      rw [← hC, mul_add] at this
      rw [uM]
      linarith only [this, t1, t2]

/-! ### The integrals -/

/-- `x^m e^(-cx)` decreases from `x₀` on when `m ≤ c x₀`. -/
lemma pow_exp_le (x0 x c : ℝ) (m : ℕ) (h0 : 0 < x0) (h : x0 ≤ x) (hm : (m:ℝ) ≤ c * x0) :
    x^m * exp (-(c*x)) ≤ x0^m * exp (-(c*x0)) := by
  have hc : 0 ≤ c := by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_left (this.trans hm) h0
  have h1 : x ≤ x0 * exp ((x - x0)/x0) := by
    have := add_one_le_exp ((x - x0)/x0)
    have h2 := mul_le_mul_of_nonneg_left this h0.le
    have e : x0 * ((x - x0)/x0 + 1) = x := by field_simp; ring
    linarith
  have h3 : x^m ≤ x0^m * exp (c*(x - x0)) := by
    refine (pow_le_pow_left₀ (le_trans h0.le h) h1 m).trans ?_
    rw [mul_pow, ← exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg h0.le _)
    rw [mul_div_assoc', div_le_iff₀ h0]
    have := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)
    linear_combination this
  refine (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← exp_add]
  ring_nf

lemma exp_neg_le (x b : ℝ) (hb : 0 < b) (h : b ≤ exp x) : exp (-x) ≤ 1/b := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hb h

lemma integral_gauss (S a : ℝ) (hS : 0 < S) :
    ∫ θ in (0:ℝ)..a, θ * exp (-(S*θ^2/2)) ≤ 1/S := by
  have h : ∫ θ in (0:ℝ)..a, θ * exp (-(S*θ^2/2)) =
      (-exp (-(S*a^2/2))/S) - (-exp (-(S*0^2/2))/S) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun θ => -exp (-(S*θ^2/2))/S) (fun θ _ => ?_)
      ((by fun_prop : Continuous fun θ => θ * exp (-(S*θ^2/2))).intervalIntegrable _ _)
    have h1 : HasDerivAt (fun θ : ℝ => -(S*θ^2/2)) (-(S*θ)) θ := by
      have := (((hasDerivAt_pow 2 θ).const_mul S).div_const 2).neg
      refine this.congr_deriv ?_
      push_cast; ring
    have h2 := (h1.exp.neg).div_const S
    refine h2.congr_deriv ?_
    field_simp
  rw [h]
  have e : exp (-(S*0^2/2)) = 1 := by simp
  rw [e]
  have : 0 ≤ exp (-(S*a^2/2))/S := by positivity
  have e2 : -exp (-(S*a^2/2))/S - -1/S = 1/S - exp (-(S*a^2/2))/S := by ring
  rw [e2]; linarith

lemma integral_tail (f : ℝ → ℝ) (hf : Continuous f) (a b C : ℝ) (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ C * θ) (hC : 0 ≤ C) :
    ∫ θ in a..b, f θ ≤ C * (b^2/2) := by
  have h1 : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, C * θ :=
    integral_mono_on hab (hf.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _) h
  rw [intervalIntegral.integral_const_mul, integral_id] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have := sq_nonneg a
  linarith

lemma sin_low (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/40) : 999/1000 * θ ≤ sin θ := by
  have h := Real.sin_ge_sub_cube h0
  have h2 : θ^2 ≤ (1/40)^2 := pow_le_pow_left₀ h0 h1 2
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  rw [show θ^3 = θ*θ^2 by ring] at h
  linarith only [h, h3, h0]

set_option maxHeartbeats 1000000 in
/-- The analytic estimate of `ErrorBound` holds from rank 161 on. -/
theorem errorBound (n : ℕ) (hn : 161 ≤ n) : ErrorBound n := by
  unfold ErrorBound
  have hnr : (161:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hT := total_pos n
  set a : ℝ := 3/(2*n) with ha
  set b : ℝ := 4/n with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by
    rw [ha, hb, div_le_div_iff₀ (by positivity) hn0]; linarith
  have hbv : b ≤ 1/40 := by
    rw [hb, div_le_iff₀ hn0]; linarith
  have hbπ : b ≤ π/2 := by linarith [pi_gt_three]
  have haπ : π/(2*n) ≥ a := by
    rw [ha]
    exact div_le_div_of_nonneg_right (by linarith [pi_gt_three]) (by positivity)
  have haπ2 : π/(2*n) ≤ π/2 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have hcA := continuous_altM n
  have hcM := continuous_allM n
  have hcU : Continuous (fun θ => uM θ n) := by
    have : ∀ k, Continuous (fun θ => uM θ k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k, ih with
        | 0, _ => simp [uM, continuous_const]
        | 1, _ => simp [uM, continuous_const]
        | k+2, ih =>
          have h0 := ih k (by omega)
          have h1 := ih (k+1) (by omega)
          have := continuous_domF k
          simp only [uM]
          fun_prop
    exact this n
  set f : ℝ → ℝ := fun θ => sin θ * altM θ n with hf
  set g : ℝ → ℝ := fun θ => sin θ * uM θ n with hg
  have hcf : Continuous f := by rw [hf]; fun_prop
  have hcg : Continuous g := by rw [hg]; fun_prop
  have hfi : ∀ u v : ℝ, IntervalIntegrable f MeasureTheory.volume u v :=
    fun u v => hcf.intervalIntegrable u v
  have hgi : ∀ u v : ℝ, IntervalIntegrable g MeasureTheory.volume u v :=
    fun u v => hcg.intervalIntegrable u v
  have hsin : ∀ θ : ℝ, 0 ≤ θ → θ ≤ π/2 → 0 ≤ sin θ := fun θ h0 h1 =>
    sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hfg : ∀ θ : ℝ, 0 ≤ θ → θ ≤ π/2 → f θ ≤ g θ := fun θ h0 h1 =>
    mul_le_mul_of_nonneg_left (major_le_uM θ n).1 (hsin θ h0 h1)
  -- split the two integrals
  have hA : ∫ θ in (0:ℝ)..(π/2), f θ ≤ (∫ θ in (0:ℝ)..a, f θ) + (∫ θ in a..b, g θ) +
      ∫ θ in b..(π/2), g θ := by
    rw [← integral_add_adjacent_intervals (hfi 0 b) (hfi b (π/2)),
      ← integral_add_adjacent_intervals (hfi 0 a) (hfi a b)]
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact integral_mono_on hab (hfi _ _) (hgi _ _) fun θ hθ =>
        hfg θ (ha0.le.trans hθ.1) (hθ.2.trans hbπ)
    · exact integral_mono_on hbπ (hfi _ _) (hgi _ _) fun θ hθ =>
        hfg θ ((ha0.le.trans hab).trans hθ.1) hθ.2
  have hB : ∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n ≤
      (∫ θ in a..b, g θ) + ∫ θ in b..(π/2), g θ := by
    rw [integral_add_adjacent_intervals (hgi _ _) (hgi _ _)]
    have h1 : ∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n ≤ ∫ θ in (π/(2*n))..(π/2), g θ := by
      refine integral_mono_on haπ2 ((by fun_prop : Continuous fun θ => sin θ * allM θ n)
        |>.intervalIntegrable _ _) (hgi _ _) fun θ hθ => ?_
      exact mul_le_mul_of_nonneg_left (major_le_uM θ n).2
        (hsin θ ((ha0.le.trans haπ).trans hθ.1) hθ.2)
    refine h1.trans (integral_mono_interval haπ haπ2 le_rfl ?_ (hgi _ _))
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun θ hθ => ?_)
    exact mul_nonneg (hsin θ (le_of_lt (lt_trans ha0 hθ.1)) hθ.2) (uM_nonneg θ n).1
  -- the piece near zero
  set s : ℝ := √n with hs
  have hs2 : s^2 = n := sq_sqrt hn0.le
  have hs1 : (1268/100 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hn0.le]; linarith
  set S : ℝ := sg n with hS
  have hSlow : 3/40 * (n:ℝ)^3 ≤ S := by
    rw [hS]; unfold sg
    have e : (((n-5 : ℕ)):ℝ) = n - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [e]
    have h1 : 156/161 * (n:ℝ) ≤ n - 5 := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 3
    rw [mul_pow] at h2
    have h3 : (0:ℝ) ≤ n^3 := by positivity
    linarith only [h2, h3]
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hSlow
  have T1 : ∫ θ in (0:ℝ)..a, f θ ≤
      total n * exp (31/10 - 6/5*s) * (40/(3*(n:ℝ)^3)) := by
    set C : ℝ := total n * exp (31/10 - 6/5*s) with hC
    have h1 : ∫ θ in (0:ℝ)..a, f θ ≤ ∫ θ in (0:ℝ)..a, C * (θ * exp (-(S*θ^2/2))) := by
      refine integral_mono_on ha0.le (hfi _ _) ((by fun_prop : Continuous fun θ =>
        C * (θ * exp (-(S*θ^2/2)))).intervalIntegrable _ _) fun θ hθ => ?_
      obtain ⟨h0, h1⟩ := hθ
      have hnθ : (n:ℝ)*θ ≤ 3/2 := by
        have := mul_le_mul_of_nonneg_left h1 hn0.le
        have e : (n:ℝ)*a = 3/2 := by rw [ha]; field_simp
        linarith
      have h100 : θ ≤ 1/100 := by
        refine h1.trans ?_
        rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hM := altM_le n θ h0 hnθ h100 n le_rfl
      have hex : 7/10 - ex θ n ≤ 31/10 - 6/5*s + -(S*θ^2/2) := by
        have e : ex θ n = 6/5*(s - θ*(n*s)/2) + θ^2 * S := rfl
        rw [e]
        have h2 : (3/5 : ℝ)*(θ*(n*s)) ≤ 12/5 + S*θ^2/2 := by
          have h3 := sq_nonneg (S*θ - 3/5*(n*s))
          have h4 : (3/5*((n:ℝ)*s))^2 ≤ 2*S*(12/5) := by
            have e4 : (3/5*((n:ℝ)*s))^2 = 9/25 * (n:ℝ)^3 := by
              rw [mul_pow, mul_pow, hs2]; ring
            rw [e4]; linarith
          have h5 : S * ((3/5 : ℝ)*(θ*(n*s))) ≤ S * (12/5 + S*θ^2/2) := by
            linear_combination (1/2 : ℝ) * h3 + (1/2 : ℝ) * h4
          exact le_of_mul_le_mul_left h5 hS0
        linarith
      have h6 := hM.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) hT.le)
      rw [exp_add, ← mul_assoc, ← hC] at h6
      have hsθ : sin θ ≤ θ := sin_le h0
      have h7 := mul_le_mul hsθ h6 (altM_nonneg θ n).1 h0
      refine le_trans h7 (le_of_eq ?_)
      ring
    rw [intervalIntegral.integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (integral_gauss S a hS0).trans ?_
    rw [div_le_div_iff₀ hS0 (by positivity)]
    linarith
  -- the two pieces away from zero
  have T2 : ∫ θ in a..b, g θ ≤ total n * exp (1/4 - 13*n/120) * (b^2/2) := by
    refine integral_tail g hcg a b _ hab (fun θ hθ => ?_) (by positivity)
    obtain ⟨h0, h1⟩ := hθ
    have hθ0 : 0 ≤ θ := ha0.le.trans h0
    have hθπ : θ ≤ π/2 := h1.trans hbπ
    have hsa : 999/1000 * a ≤ sin θ := by
      refine (sin_low a ha0.le (hab.trans hbv)).trans ?_
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθπ h0
    have hsa0 : (0:ℝ) < 999/1000 * a := by positivity
    have hinv : 1/(999/1000 * a) ≤ 668/1000 * n := by
      rw [div_le_iff₀ hsa0, ha]
      have e : 668/1000 * (n:ℝ) * (999/1000 * (3/(2*n))) = 668/1000*999/1000*3/2 := by
        field_simp
      rw [e]; norm_num
    have hdom : ∀ (ρ : ℝ) (K : ℕ), (∀ k : ℕ, K ≤ k+1 → k+2 ≤ n →
        668/1000 * (n:ℝ) + 1 ≤ 2*((k:ℝ)+1) * ρ) →
        ∀ k, K ≤ k+1 → k+2 ≤ n → |domF k θ| ≤ 2*((k:ℝ)+1) * ρ := by
      intro ρ K hyp k h1 h2
      have := domF_le k θ _ hsa0 hsa
      exact this.trans (le_trans (by linarith) (hyp k h1 h2))
    have eb : ∀ x : ℝ, |x| ≤ 1 → exp x ≤ 1 + x + x^2/2 + |x|^3 * (2/9) :=
      fun x hx => exp_le_expU x hx
    have e1 : exp (3/20 : ℝ) ≤ 1162/1000 := by
      refine (eb _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/20)]; norm_num
    have e2 : exp (1/4 : ℝ) ≤ 1285/1000 := by
      refine (eb _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]; norm_num
    have dbl : ∀ x : ℝ, exp (2*x) = exp x * exp x := fun x => by rw [← exp_add, two_mul]
    have d1 := hdom (7/10) (n/2+1) (fun k h1 h2 => by
      have : (n:ℝ) ≤ 2*k+1 := by exact_mod_cast (by omega : n ≤ 2*k+1)
      linarith)
    have d2 := hdom (53/100) (2*n/3+1) (fun k h1 h2 => by
      have : 2*(n:ℝ) ≤ 3*k+2 := by exact_mod_cast (by omega : 2*n ≤ 3*k+2)
      linarith)
    set G : ℕ → ℝ := fun k => 3/20 * (((k - (n/2+1) : ℕ)) : ℝ) +
      1/10 * (((k - (2*n/3+1) : ℕ)) : ℝ) with hG
    have step : ∀ (K j : ℕ), K ≤ j+1 →
        (((j+2 - K : ℕ)) : ℝ) - ((j+1 - K : ℕ) : ℝ) ≤ 1 ∧
        (((j+2 - K : ℕ)) : ℝ) - ((j - K : ℕ) : ℝ) ≤ 2 := by
      intro K j _
      have h1 : j+2-K ≤ (j+1-K) + 1 := by omega
      have h2 : j+2-K ≤ (j-K) + 2 := by omega
      have h1' : (((j+2 - K : ℕ)) : ℝ) ≤ ((j+1 - K : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have h2' : (((j+2 - K : ℕ)) : ℝ) ≤ ((j - K : ℕ) : ℝ) + 2 := by exact_mod_cast h2
      constructor <;> linarith
    have zero : ∀ (K j : ℕ), j+2 ≤ K →
        (((j+2 - K : ℕ)) : ℝ) = 0 ∧ (((j+1 - K : ℕ)) : ℝ) = 0 ∧ (((j - K : ℕ)) : ℝ) = 0 := by
      intro K j h
      rw [show j+2-K = 0 by omega, show j+1-K = 0 by omega, show j-K = 0 by omega]
      simp
    have U := uM_le θ n G
      (by simp only [hG]; rw [show 0 - (n/2+1) = 0 by omega, show 0 - (2*n/3+1) = 0 by omega]; simp)
      (by simp only [hG]; rw [show 1 - (n/2+1) = 0 by omega, show 1 - (2*n/3+1) = 0 by omega]; simp)
      (fun j hj => by
        rcases le_or_gt (j+2) (n/2+1) with c1 | c1
        · obtain ⟨z1, z2, z3⟩ := zero _ _ c1
          obtain ⟨y1, y2, y3⟩ := zero (2*n/3+1) j (by omega)
          refine ⟨0, 1, le_rfl, ?_, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
          · simp only [hG, z1, z2, y1, y2]; norm_num
          · simp only [hG, z1, z3, y1, y3]; norm_num
          · unfold domF
            have hd := dir_abs_le (j+1) θ
            rw [show ((j+1 : ℕ):ℝ) = j+1 by push_cast; ring] at hd
            rw [abs_mul, abs_mul, Nat.abs_ofNat]
            have := mul_le_mul (abs_cos_le_one ((j:ℝ)*θ)) hd (abs_nonneg _) zero_le_one
            linarith
        obtain ⟨s1, s2⟩ := step (n/2+1) j (by omega)
        rcases le_or_gt (j+2) (2*n/3+1) with c2 | c2
        · obtain ⟨y1, y2, y3⟩ := zero _ _ c2
          refine ⟨3/20, 7/10, by norm_num, ?_, ?_, d1 j (by omega) hj,
            Or.inr ⟨by omega, by norm_num, by linarith, ?_⟩⟩
          · simp only [hG, y1, y2]; linarith
          · simp only [hG, y1, y3]; linarith
          · rw [dbl]
            have := mul_le_mul e1 e1 (exp_pos _).le (by norm_num)
            linarith
        · obtain ⟨u1, u2⟩ := step (2*n/3+1) j (by omega)
          refine ⟨1/4, 53/100, by norm_num, ?_, ?_, d2 j (by omega) hj,
            Or.inr ⟨by omega, by norm_num, by linarith, ?_⟩⟩
          · simp only [hG]; linarith
          · simp only [hG]; linarith
          · rw [dbl]
            have := mul_le_mul e2 e2 (exp_pos _).le (by norm_num)
            linarith)
      n le_rfl
    have hU : uM θ n ≤ total n * exp (1/4 - 13*n/120) := by
      have g1 : (n:ℝ) - 2 ≤ 2 * (((n - (n/2+1) : ℕ)) : ℝ) := by
        have : n ≤ 2*(n - (n/2+1)) + 2 := by omega
        have : (n:ℝ) ≤ 2 * (((n - (n/2+1) : ℕ)) : ℝ) + 2 := by exact_mod_cast this
        linarith
      have g2 : (n:ℝ) - 3 ≤ 3 * (((n - (2*n/3+1) : ℕ)) : ℝ) := by
        have : n ≤ 3*(n - (2*n/3+1)) + 3 := by omega
        have : (n:ℝ) ≤ 3 * (((n - (2*n/3+1) : ℕ)) : ℝ) + 3 := by exact_mod_cast this
        linarith
      refine U.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hT.le)
      simp only [hG]
      linarith
    have h2 := mul_le_mul (sin_le hθ0) hU (uM_nonneg θ n).1 hθ0
    refine le_trans h2 (le_of_eq ?_)
    ring
  have T3 : ∫ θ in b..(π/2), g θ ≤ total n * exp (1/4 - 3*n/16) * ((π/2)^2/2) := by
    refine integral_tail g hcg b (π/2) _ hbπ (fun θ hθ => ?_) (by positivity)
    obtain ⟨h0, h1⟩ := hθ
    have hθ0 : 0 ≤ θ := (ha0.le.trans hab).trans h0
    have hb0 : 0 < b := by positivity
    have hsb : 999/1000 * b ≤ sin θ := by
      refine (sin_low b hb0.le hbv).trans ?_
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 h0
    have hsb0 : (0:ℝ) < 999/1000 * b := by positivity
    have hinv : 1/(999/1000 * b) ≤ 2503/10000 * n := by
      rw [div_le_iff₀ hsb0, hb]
      have e : 2503/10000 * (n:ℝ) * (999/1000 * (4/n)) = 2503/10000*999/1000*4 := by
        field_simp
      rw [e]; norm_num
    have e2 : exp (1/4 : ℝ) ≤ 1285/1000 := by
      refine (exp_le_expU _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
      unfold expU
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]; norm_num
    have U := uM_le θ n (fun k => 1/4 * (((k - (n/4+1) : ℕ)) : ℝ))
      (by rw [show 0 - (n/4+1) = 0 by omega]; simp)
      (by rw [show 1 - (n/4+1) = 0 by omega]; simp)
      (fun j hj => by
        rcases le_or_gt (j+2) (n/4+1) with c | c
        · rw [show j+2 - (n/4+1) = 0 by omega, show j+1 - (n/4+1) = 0 by omega,
            show j - (n/4+1) = 0 by omega]
          refine ⟨0, 1, le_rfl, by simp, by simp, ?_, Or.inl ⟨rfl, rfl⟩⟩
          unfold domF
          have hd := dir_abs_le (j+1) θ
          rw [show ((j+1 : ℕ):ℝ) = j+1 by push_cast; ring] at hd
          rw [abs_mul, abs_mul, Nat.abs_ofNat]
          have := mul_le_mul (abs_cos_le_one ((j:ℝ)*θ)) hd (abs_nonneg _) zero_le_one
          linarith
        · have h1 : j+2-(n/4+1) ≤ (j+1-(n/4+1)) + 1 := by omega
          have h2 : j+2-(n/4+1) ≤ (j-(n/4+1)) + 2 := by omega
          have h1' : (((j+2 - (n/4+1) : ℕ)) : ℝ) ≤ ((j+1 - (n/4+1) : ℕ) : ℝ) + 1 := by
            exact_mod_cast h1
          have h2' : (((j+2 - (n/4+1) : ℕ)) : ℝ) ≤ ((j - (n/4+1) : ℕ) : ℝ) + 2 := by
            exact_mod_cast h2
          refine ⟨1/4, 53/100, by norm_num, by linarith, by linarith, ?_,
            Or.inr ⟨by omega, by norm_num, by linarith, ?_⟩⟩
          · have := domF_le j θ _ hsb0 hsb
            refine this.trans (le_trans (add_le_add hinv le_rfl) ?_)
            have : (n:ℝ) ≤ 4*j+3 := by exact_mod_cast (by omega : n ≤ 4*j+3)
            linarith
          · rw [show (2:ℝ)*(1/4) = 1/4 + 1/4 by norm_num, exp_add]
            have := mul_le_mul e2 e2 (exp_pos _).le (by norm_num)
            linarith)
      n le_rfl
    have hU : uM θ n ≤ total n * exp (1/4 - 3*n/16) := by
      refine U.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hT.le)
      have : 3*n ≤ 4*(n - (n/4+1)) + 4 := by omega
      have : 3*(n:ℝ) ≤ 4 * (((n - (n/4+1) : ℕ)) : ℝ) + 4 := by exact_mod_cast this
      linarith
    have h2 := mul_le_mul (sin_le hθ0) hU (uM_nonneg θ n).1 hθ0
    refine le_trans h2 (le_of_eq ?_)
    ring
  -- assembly
  have tot : (∫ θ in (0:ℝ)..(π/2), f θ) + (∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n) ≤
      total n * exp (31/10 - 6/5*s) * (40/(3*(n:ℝ)^3)) +
      2 * (total n * exp (1/4 - 13*n/120) * (b^2/2)) +
      2 * (total n * exp (1/4 - 3*n/16) * ((π/2)^2/2)) := by
    linarith only [hA, hB, T1, T2, T3]
  refine lt_of_le_of_lt tot ?_
  have e14 : exp (1/4 : ℝ) ≤ 1285/1000 := by
    refine (exp_le_expU _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
    unfold expU
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]; norm_num
  have e1 : (27182818/10000000 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have epow : ∀ k : ℕ, (27182818/10000000 : ℝ)^k ≤ exp k := by
    intro k
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) e1 k
  -- the piece near zero
  have PA : s^3 * exp (31/10 - 6/5*s) ≤ 2040/181000 := by
    have h1 := pow_exp_le (1268/100) s (6/5) 3 (by norm_num) hs1 (by norm_num)
    have h2 : exp (31/10 - 6/5*s) = exp (31/10) * exp (-(6/5*s)) := by
      rw [← exp_add]; ring_nf
    have h3 : exp (31/10 : ℝ) * exp (-(6/5*(1268/100))) = exp (-(12116/1000)) := by
      rw [← exp_add]; norm_num
    have h4 : (181000 : ℝ) ≤ exp (12116/1000) := by
      rw [show (12116/1000 : ℝ) = ((12:ℕ):ℝ) + 116/1000 by norm_num, exp_add]
      have h5 : (1116/1000 : ℝ) ≤ exp (116/1000) := by
        have := add_one_le_exp (116/1000 : ℝ); linarith
      have := mul_le_mul (epow 12) h5 (by norm_num) (exp_pos _).le
      refine le_trans ?_ this
      norm_num
    have h6 := exp_neg_le (12116/1000) 181000 (by norm_num) h4
    have h7 := mul_le_mul_of_nonneg_left h1 (exp_pos (31/10 : ℝ)).le
    calc s^3 * exp (31/10 - 6/5*s) = exp (31/10) * (s^3 * exp (-(6/5*s))) := by rw [h2]; ring
      _ ≤ exp (31/10) * ((1268/100)^3 * exp (-(6/5*(1268/100)))) := h7
      _ = (1268/100)^3 * exp (-(12116/1000)) := by rw [← h3]; ring
      _ ≤ (1268/100)^3 * (1/181000) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ 2040/181000 := by norm_num
  have PB : (n:ℝ)^3 * exp (-(13/120*n)) ≤ 4174000/37000000 := by
    have h1 := pow_exp_le 161 n (13/120) 3 (by norm_num) hnr (by norm_num)
    have h4 : (37000000 : ℝ) ≤ exp (13/120*161) := by
      rw [show (13/120*161 : ℝ) = ((17:ℕ):ℝ) + 53/120 by norm_num, exp_add]
      have h5 : (1538/1000 : ℝ) ≤ exp (53/120) := by
        have := quadratic_le_exp_of_nonneg (x := (53/120 : ℝ)) (by norm_num)
        refine le_trans ?_ this
        norm_num
      have := mul_le_mul (epow 17) h5 (by norm_num) (exp_pos _).le
      refine le_trans ?_ this
      norm_num
    have h6 := exp_neg_le (13/120*161) 37000000 (by norm_num) h4
    calc (n:ℝ)^3 * exp (-(13/120*n)) ≤ 161^3 * exp (-(13/120*161)) := h1
      _ ≤ 161^3 * (1/37000000) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ 4174000/37000000 := by norm_num
  have PC : (n:ℝ)^5 * exp (-(3/16*n)) ≤ 1/90 := by
    have h1 := pow_exp_le 161 n (3/16) 5 (by norm_num) hnr (by norm_num)
    have h4 : (10000000000000 : ℝ) ≤ exp (3/16*161) := by
      refine le_trans ?_ (exp_le_exp.mpr (show ((30:ℕ):ℝ) ≤ 3/16*161 by norm_num))
      refine le_trans ?_ (epow 30)
      norm_num
    have h6 := exp_neg_le (3/16*161) 10000000000000 (by norm_num) h4
    calc (n:ℝ)^5 * exp (-(3/16*n)) ≤ 161^5 * exp (-(3/16*161)) := h1
      _ ≤ 161^5 * (1/10000000000000) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ 1/90 := by norm_num
  have hsn : s ≤ n/(1268/100) := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hs1 (sqrt_nonneg (n:ℝ))
    rw [← hs] at this
    have e : s * s = n := by rw [← sq, hs2]
    linarith only [this, e]
  have eB : exp (1/4 - 13*n/120) = exp (1/4) * exp (-(13/120*n)) := by
    rw [← exp_add]; ring_nf
  have eC : exp (1/4 - 3*n/16) = exp (1/4) * exp (-(3/16*n)) := by
    rw [← exp_add]; ring_nf
  have hs0 : 0 ≤ s := by linarith
  have QB : (n:ℝ)^2 * s * exp (1/4 - 13*n/120) ≤ 1285/1000 * (4174000/37000000) / (1268/100) := by
    have h1 : (n:ℝ)^2 * s ≤ (n:ℝ)^3 / (1268/100) := by
      have := mul_le_mul_of_nonneg_left hsn (sq_nonneg (n:ℝ))
      refine this.trans (le_of_eq ?_)
      ring
    rw [eB]
    calc (n:ℝ)^2 * s * (exp (1/4) * exp (-(13/120*n)))
        ≤ (n:ℝ)^3 / (1268/100) * (exp (1/4) * exp (-(13/120*n))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = exp (1/4) * ((n:ℝ)^3 * exp (-(13/120*n))) / (1268/100) := by ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul e14 PB (by positivity) (by norm_num)
  have QC : (n:ℝ)^4 * s * exp (1/4 - 3*n/16) ≤ 1285/1000 * (1/90) / (1268/100) := by
    have h1 : (n:ℝ)^4 * s ≤ (n:ℝ)^5 / (1268/100) := by
      have := mul_le_mul_of_nonneg_left hsn (pow_nonneg hn0.le 4)
      refine this.trans (le_of_eq ?_)
      ring
    rw [eC]
    calc (n:ℝ)^4 * s * (exp (1/4) * exp (-(3/16*n)))
        ≤ (n:ℝ)^5 / (1268/100) * (exp (1/4) * exp (-(3/16*n))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = exp (1/4) * ((n:ℝ)^5 * exp (-(3/16*n))) / (1268/100) := by ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul e14 PC (by positivity) (by norm_num)
  have hπ : π^2 ≤ 10 := by
    have h1 := pi_lt_d2
    nlinarith only [h1, pi_pos]
  have QC' : π^2 * ((n:ℝ)^4 * s * exp (1/4 - 3*n/16)) ≤
      10 * (1285/1000 * (1/90) / (1268/100)) :=
    mul_le_mul hπ QC (by positivity) (by norm_num)
  have en : (n:ℝ)^4 * s * (40/(3*(n:ℝ)^3)) = 40/3 * s^3 := by
    rw [show s^3 = s^2 * s by ring, hs2]; field_simp
  have eb : (n:ℝ)^4 * s * (b^2/2) = 8 * ((n:ℝ)^2 * s) := by
    rw [hb]; field_simp; ring
  rw [lt_div_iff₀ (by positivity)]
  have e : (total n * exp (31/10 - 6/5*s) * (40/(3*(n:ℝ)^3)) +
        2 * (total n * exp (1/4 - 13*n/120) * (b^2/2)) +
        2 * (total n * exp (1/4 - 3*n/16) * ((π/2)^2/2))) * ((n:ℝ)^4 * s) =
      total n * (40/3 * (s^3 * exp (31/10 - 6/5*s)) +
        16 * ((n:ℝ)^2 * s * exp (1/4 - 13*n/120)) +
        1/4 * (π^2 * ((n:ℝ)^4 * s * exp (1/4 - 3*n/16)))) := by
    linear_combination (total n * exp (31/10 - 6/5*s)) * en +
      (2 * total n * exp (1/4 - 13*n/120)) * eb
  rw [e, mul_comm (3/4 : ℝ)]
  refine mul_lt_mul_of_pos_left ?_ hT
  linarith only [PA, QB, QC']

end DukesSignedInvolutions


/-!
# Kernel evaluation of the checker for the ranks 14 to 128

Kept in its own module to bound the memory used by the kernel.
-/

namespace DukesSignedInvolutions

lemma total_128 : total 128 < 2^(450-1) := by decide +kernel

lemma scan_128 : scan 450 14 (128+1) 0 1 0 1 1 = true := by decide +kernel

/-- The difference signs hold at every rank from 14 to 128. -/
theorem centered_14_128 (n : ℕ) (h : 14 ≤ n) (h' : n ≤ 128) : Centered n :=
  centered_of_scan 450 14 128 (by norm_num) (by norm_num) total_128 scan_128 n h h'

end DukesSignedInvolutions


/-!
# Kernel evaluation of the checker for the ranks 129 to 160

Kept in its own module to bound the memory used by the kernel.
-/

namespace DukesSignedInvolutions

lemma total_160 : total 160 < 2^(600-1) := by decide +kernel

lemma scan_160 : scan 600 129 (160+1) 0 1 0 1 1 = true := by decide +kernel

/-- The difference signs hold at every rank from 129 to 160. -/
theorem centered_129_160 (n : ℕ) (h : 129 ≤ n) (h' : n ≤ 160) : Centered n :=
  centered_of_scan 600 129 160 (by norm_num) (by norm_num) total_160 scan_160 n h h'

end DukesSignedInvolutions


/-!
# Signed involutions: unimodality in both parities

Dukes, *Permutation statistics on involutions*, Conjecture 4.1(iv),(v):
for `n ≥ 4`, each sign parity `p` and each length parity `q`, the sequence
`j ↦ freq n p (2j+q)` is unimodal (`both_parities`).

The ranks `4 ≤ n ≤ 160` are evaluated by the kernel (`both_parities_le_160`).  From rank
161 on, `errorBound` gives the window inequalities through `windowIneq_of_errorBound`, and
the difference signs propagate outside the window.

The type B statements about ordinary length are not covered.
-/

namespace DukesSignedInvolutions

lemma small_ranks : smallCheck 64 = true := by decide +kernel

/-- The difference signs hold at every rank from 14 to 160. -/
theorem centered_le_160 (n : ℕ) (h : 14 ≤ n) (h' : n ≤ 160) : Centered n := by
  rcases le_or_gt n 128 with h1 | h1
  · exact centered_14_128 n h h1
  · exact centered_129_160 n h1 h'

lemma small (n p q : ℕ) (hn : 4 ≤ n) (hn' : n < 14) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) :=
  oneMode_of_smallCheck 64 (by norm_num) (by decide +kernel) small_ranks n p q hn hn' hp hq

/-- The conjectured unimodality for the ranks `4 ≤ n ≤ 160`. -/
theorem both_parities_le_160 (n p q : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 160) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) := by
  rcases lt_or_ge n 14 with h | h
  · exact small n p q hn h hp hq
  · exact oneMode_of_centered (centered_le_160 n h hn') hp

/-- The conjectured unimodality for every `n ≥ 4`, assuming the window inequalities from
rank 161 on. -/
theorem both_parities_of_window_from_161 (hwin : ∀ n, 161 ≤ n → WindowIneq n)
    (n p q : ℕ) (hn : 4 ≤ n) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) :=
  both_parities_of_window 161 (by norm_num) small
    (fun m h h' => centered_le_160 m h (by omega)) hwin n p q hn hp hq

/-- Dukes, Conjecture 4.1(iv),(v): for every `n ≥ 4`, sign parity `p` and length parity `q`,
the sequence `j ↦ freq n p (2j+q)` is unimodal. -/
theorem both_parities (n p q : ℕ) (hn : 4 ≤ n) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q)) :=
  both_parities_of_window_from_161
    (fun m hm => windowIneq_of_errorBound m hm (errorBound m hm)) n p q hn hp hq

end DukesSignedInvolutions


namespace Prove2MeDukesSigned

lemma invol_iff_eq {n : ℕ} (w : Window n) :
    Prove2MeDukesSigned.invol w ↔ DukesSignedInvolutions.invol w := by
  simp only [Prove2MeDukesSigned.invol, DukesSignedInvolutions.invol]

lemma entry_eq {n : ℕ} (w : Window n) (i : Fin n) :
    Prove2MeDukesSigned.entry w i = DukesSignedInvolutions.entry w i := by
  simp only [Prove2MeDukesSigned.entry, DukesSignedInvolutions.entry]

lemma negatives_eq {n : ℕ} (w : Window n) :
    Prove2MeDukesSigned.negatives w = DukesSignedInvolutions.negatives w := by
  simp only [Prove2MeDukesSigned.negatives, DukesSignedInvolutions.negatives]

lemma lenD_eq {n : ℕ} (w : Window n) :
    Prove2MeDukesSigned.lenD w = DukesSignedInvolutions.lenD w := by
  simp only [Prove2MeDukesSigned.lenD, DukesSignedInvolutions.lenD,
    entry_eq]

lemma oneMode_iff (a : ℕ → ℕ) :
    Prove2MeDukesSigned.oneMode a ↔ DukesSignedInvolutions.oneMode a := by
  simp only [Prove2MeDukesSigned.oneMode, DukesSignedInvolutions.oneMode]

lemma freq_eq (n p k : ℕ) :
    Prove2MeDukesSigned.freq n p k = DukesSignedInvolutions.freq n p k := by
  unfold Prove2MeDukesSigned.freq DukesSignedInvolutions.freq
  congr 1

end Prove2MeDukesSigned

theorem solution (n p q : ℕ) (hn : 4 ≤ n) (hp : p < 2) (hq : q < 2) :
    Prove2MeDukesSigned.oneMode (fun j => Prove2MeDukesSigned.freq n p (2*j+q)) := by
  have h := DukesSignedInvolutions.both_parities n p q hn hp hq
  refine (Prove2MeDukesSigned.oneMode_iff _).2 ?_
  have hf : (fun j => Prove2MeDukesSigned.freq n p (2*j+q)) =
      (fun j => DukesSignedInvolutions.freq n p (2*j+q)) := by
    funext j
    exact Prove2MeDukesSigned.freq_eq n p (2*j+q)
  rw [hf]
  exact h
