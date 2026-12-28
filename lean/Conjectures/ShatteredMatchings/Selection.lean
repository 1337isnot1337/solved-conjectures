import Conjectures.ShatteredMatchings.Prob
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Lemmas
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-!
# Selection of columns

A tournament in which every small set of vertices is beaten by some vertex (Erdős), a bound for
the probability that many columns are bad, and the resulting selection theorem: if badness of
columns and of pairs of columns is unlikely, then columns can be assigned to a large index set
without conflicts.
-/

namespace ShatteredMatchings

open Finset

section Tournament

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The orientation of the pair `a, b` in the tournament coded by `f`. -/
def Beats (f : J × J → Bool) (a b : J) : Prop :=
  (a < b ∧ f (a, b) = true) ∨ (b < a ∧ f (b, a) = false)

omit [Fintype J] in
lemma Beats.asymm {f : J × J → Bool} {a b : J} (h : Beats f a b) : ¬ Beats f b a := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact lt_asymm h1 h3
  · simp [h2] at h4
  · simp [h2] at h4
  · exact lt_asymm h1 h3

lemma pr_bool (b : Bool) : pr (fun v : Bool => v = b) = 1 / 2 := by
  rw [pr_eq_card, filter_eq', ite_eq_left (mem_univ b)]; simp

lemma pr_beats {a b : J} (h : a ≠ b) : pr (fun f : J × J → Bool => Beats f a b) = 1 / 2 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [← pr_bool true, ← pr_coord (a, b) (fun v => v = true)]
    exact pr_congr fun f => by simp [Beats, h, h.not_gt]
  · rw [← pr_bool false, ← pr_coord (b, a) (fun v => v = false)]
    exact pr_congr fun f => by simp [Beats, h, h.not_gt]

omit [Fintype J] in
lemma dependsOn_beats (a b : J) :
    DependsOn (fun f : J × J → Bool => Beats f a b) {e | e = (a, b) ∨ e = (b, a)} := by
  intro f g h
  simp only [Beats, h (a, b) (Or.inl rfl), h (b, a) (Or.inr rfl)]

lemma pr_beats_all {Q : Finset J} {v : J} (hv : v ∉ Q) :
    pr (fun f : J × J → Bool => ∀ q ∈ Q, Beats f v q) = (1 / 2) ^ #Q := by
  rw [pr_forall_of_dependsOn Q (fun q _ => dependsOn_beats v q)]
  · rw [← prod_const]
    exact prod_congr rfl fun q hq => pr_beats fun h => hv (h ▸ hq)
  · intro q hq q' hq' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at h1 h2
    have : v ≠ q := fun h => hv (h ▸ hq)
    grind

lemma pr_no_dominator (Q : Finset J) :
    pr (fun f : J × J → Bool => ∀ v ∈ Qᶜ, ¬ ∀ q ∈ Q, Beats f v q) =
      (1 - (1 / 2) ^ #Q) ^ (#Qᶜ) := by
  rw [pr_forall_of_dependsOn Qᶜ
    (S := fun v => {e | ∃ q ∈ Q, e = (v, q) ∨ e = (q, v)})]
  · rw [← prod_const]
    refine prod_congr rfl fun v hv => ?_
    rw [pr_not, pr_beats_all (mem_compl.1 hv)]
  · intro v _ f g h
    have : (∀ q ∈ Q, Beats f v q) = (∀ q ∈ Q, Beats g v q) :=
      propext (forall₂_congr fun q hq => iff_of_eq
        (dependsOn_beats v q fun e he => h e ⟨q, hq, he⟩))
    simp only [this]
  · intro v hv v' hv' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨q, hq, h1⟩ ⟨q', hq', h2⟩
    simp only [Prod.mk.injEq] at h1 h2
    simp only [coe_compl, Set.mem_compl_iff, mem_coe] at hv hv'
    grind

lemma two_mul_sq_lt_two_pow {s : ℕ} (hs : 7 ≤ s) : 2 * s ^ 2 + 1 < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih => rw [pow_succ 2 s]; nlinarith

/-- Erdős: some tournament on `4 ^ s` vertices has a dominator for every set of at most `s`
vertices. -/
theorem exists_tournament {s : ℕ} (hs : 7 ≤ s) :
    ∃ beats : Fin (4 ^ s) → Fin (4 ^ s) → Prop, (∀ a b, beats a b → ¬ beats b a) ∧
      ∀ Q : Finset (Fin (4 ^ s)), #Q ≤ s → ∃ v, ∀ q ∈ Q, beats v q := by
  classical
  let bad : (Fin s → Fin (4 ^ s)) → (Fin (4 ^ s) × Fin (4 ^ s) → Bool) → Prop := fun g f =>
    ∀ v ∈ (univ.image g)ᶜ, ¬ ∀ q ∈ univ.image g, Beats f v q
  have h1 : ∀ g, pr (bad g) ≤ Real.exp (-((2 : ℝ) ^ s - 1)) := by
    intro g
    have hc : #(univ.image g) ≤ s := by simpa using card_image_le (s := univ) (f := g)
    set Q := univ.image g
    rw [pr_no_dominator, card_compl, Fintype.card_fin]
    have h2 : ((1 : ℝ) / 2) ^ s ≤ (1 / 2) ^ #Q :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
    have h3 : ((1 : ℝ) / 2) ^ #Q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : 1 - ((1 : ℝ) / 2) ^ #Q ≤ Real.exp (-(1 / 2) ^ s) := by
      linarith [Real.add_one_le_exp (-((1 : ℝ) / 2) ^ s)]
    refine (pow_le_pow_left₀ (by linarith) h4 _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hs4 : s ≤ 4 ^ s := (Nat.lt_pow_self (by norm_num)).le
    rw [Nat.cast_sub (hc.trans hs4)]
    push_cast
    have e1 : (4 : ℝ) ^ s * (1 / 2) ^ s = 2 ^ s := by rw [← mul_pow]; norm_num
    have e2 : (s : ℝ) * (1 / 2) ^ s ≤ 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast (Nat.lt_two_pow_self).le
    have e3 : ((#Q : ℕ) : ℝ) * (1 / 2) ^ s ≤ s * (1 / 2) ^ s :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    nlinarith
  have h5 : pr (fun f => ∃ g, bad g f) < 1 := by
    refine (pr_exists_le bad h1).trans_lt ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h6 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have h7 : (((4 ^ s) ^ s : ℕ) : ℝ) ≤ Real.exp (2 * s ^ 2) := by
      push_cast
      rw [← pow_mul]
      refine (pow_le_pow_left₀ (by norm_num) h6 _).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans_lt ?_
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    have : (2 * s ^ 2 + 1 : ℝ) < 2 ^ s := by exact_mod_cast two_mul_sq_lt_two_pow hs
    linarith
  obtain ⟨f, hf⟩ := exists_not_of_pr_lt_one h5
  push Not at hf
  refine ⟨Beats f, fun a b h => h.asymm, fun Q hQ => ?_⟩
  obtain ⟨Q', hQQ', hQ'⟩ := exists_superset_card_eq hQ
    (by simpa using (Nat.lt_pow_self (n := s) (by norm_num : 1 < 4)).le)
  let e := Q'.equivFinOfCardEq hQ'
  have him : univ.image (fun i => (e.symm i : Fin (4 ^ s))) = Q' := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
  have := hf fun i => (e.symm i : Fin (4 ^ s))
  simp only [bad, him] at this
  push Not at this
  obtain ⟨v, _, hv⟩ := this
  exact ⟨v, fun q hq => hv q (hQQ' hq)⟩

end Tournament

section Reveal

variable {J W : Type*} [DecidableEq J]

/-- A list of pairs in which the first entry of each pair differs from the second entry and from
both entries of all later pairs. The columns can be revealed from the end of the list. -/
def Fresh : List (J × J) → Prop
  | [] => True
  | e :: l => e.1 ≠ e.2 ∧ (∀ e' ∈ l, e.1 ≠ e'.1 ∧ e.1 ≠ e'.2) ∧ Fresh l

lemma pr_fresh [Fintype J] [Fintype W] [Nonempty W] {S : W → W → Prop} {q : ℝ} (hq : 0 ≤ q)
    (hS : ∀ b, pr (fun a => S a b) ≤ q) (l : List (J × J)) (hl : Fresh l) :
    pr (fun w : J → W => ∀ e ∈ l, S (w e.1) (w e.2)) ≤ q ^ l.length := by
  classical
  induction l with
  | nil => simpa using pr_le_one _
  | cons e l ih =>
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨R, hR⟩ : ∃ R : (J → W) → Prop, R = fun w => ∀ e' ∈ l, S (w e'.1) (w e'.2) := ⟨_, rfl⟩
    have ih' : pr R ≤ q ^ l.length := hR ▸ ih h3
    have h4 : pr (fun w : J → W => ∀ e' ∈ e :: l, S (w e'.1) (w e'.2)) ≤
        avg (fun w : J → W => q * if R w then 1 else 0) := by
      rw [pr, avg_resample e.1]
      refine avg_mono fun w => ?_
      have h5 : ∀ a, (∀ e' ∈ e :: l, S (Function.update w e.1 a e'.1)
          (Function.update w e.1 a e'.2)) → S a (w e.2) ∧ R w := by
        intro a h
        rw [hR]
        refine ⟨by simpa [Function.update_of_ne h1.symm] using h e (by simp), fun e' he' => ?_⟩
        have := h e' (by simp [he'])
        rwa [Function.update_of_ne (h2 e' he').1.symm,
          Function.update_of_ne (h2 e' he').2.symm] at this
      change pr (fun a => ∀ e' ∈ e :: l, S (Function.update w e.1 a e'.1)
          (Function.update w e.1 a e'.2)) ≤ _
      by_cases h6 : R w
      · rw [ite_eq_left h6, mul_one]
        exact (pr_mono fun a h => (h5 a h).1).trans (hS _)
      · rw [ite_eq_right h6, mul_zero]
        exact (pr_false fun a h => h6 (h5 a h).2).le
    refine h4.trans ?_
    rw [avg_mul_left, List.length_cons, pow_succ']
    exact mul_le_mul_of_nonneg_left ih' hq

/-- If at least `2 * m` elements have a partner, then `m` of the pairs form a fresh list. -/
lemma exists_fresh {S : J → J → Prop} {Y : Finset J} (hY : ∀ y ∈ Y, ∃ j, y ≠ j ∧ S y j) (m : ℕ)
    (hm : 2 * m ≤ #Y) : ∃ l : List (J × J), l.length = m ∧ Fresh l ∧ ∀ e ∈ l, S e.1 e.2 := by
  suffices h : ∀ i ≤ m, ∃ (l : List (J × J)) (R : Finset J), l.length = i ∧ Fresh l ∧
      (∀ e ∈ l, S e.1 e.2) ∧ (∀ e ∈ l, e.1 ∈ R ∧ e.2 ∈ R) ∧ #R ≤ 2 * i by
    obtain ⟨l, _, h1, h2, h3, _⟩ := h m le_rfl
    exact ⟨l, h1, h2, h3⟩
  intro i
  induction i with
  | zero => exact fun _ => ⟨[], ∅, rfl, trivial, by simp, by simp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨l, R, h1, h2, h3, h4, h5⟩ := ih (by omega)
    obtain ⟨y, hy, hyR⟩ := exists_mem_notMem_of_card_lt_card (show #R < #Y by omega)
    obtain ⟨j, hj, hS⟩ := hY y hy
    refine ⟨(y, j) :: l, insert y (insert j R), by simp [h1], ⟨hj, fun e he => ?_, h2⟩, ?_, ?_, ?_⟩
    · exact ⟨fun h => hyR (by rw [show y = e.1 from h]; exact (h4 e he).1),
        fun h => hyR (by rw [show y = e.2 from h]; exact (h4 e he).2)⟩
    · simpa [hS] using fun a b => h3 (a, b)
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · simp
      · simp [h4 e he]
    · have := card_insert_le y (insert j R)
      have := card_insert_le j R
      omega

end Reveal

/-- Selection of columns. For each index `i` a column can be bad (`Z i`) and a pair of columns can
be in conflict (`E i`). If both are unlikely, then every index gets a column that is not bad and
such that for two indices with different columns there is no conflict in either direction, and one
of the two columns is not bad for the other index. -/
theorem selection {ι W : Type*} [Fintype ι] [Fintype W] [Nonempty W] (Z : ι → W → Prop)
    (E : ι → W → W → Prop) {m : ℕ} (hm : 3 ≤ m) {g Λ : ℝ} (hι : (Fintype.card ι : ℝ) ≤ Real.exp Λ)
    (hZ : ∀ i, pr (Z i) ≤ Real.exp (-g)) (hE : ∀ i b, pr (fun a => E i a b) ≤ Real.exp (-g))
    (hg : Λ + 12 * (m : ℝ) ^ 2 + 1 ≤ g * m) :
    ∃ c : ι → W, (∀ i, ¬ Z i (c i)) ∧ ∀ i i', c i ≠ c i' →
      ¬ E i (c i) (c i') ∧ ¬ E i' (c i') (c i) ∧ (¬ Z i (c i') ∨ ¬ Z i' (c i)) := by
  classical
  have htour := exists_tournament (s := 3 * m) (by omega)
  obtain ⟨D, hD⟩ : ∃ D, D = 4 ^ (3 * m) := ⟨_, rfl⟩
  rw [← hD] at htour
  obtain ⟨beats, hasymm, hdom⟩ := htour
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hDexp : (D : ℝ) ≤ Real.exp (6 * m) := by
    rw [hD]; push_cast
    refine (pow_le_pow_left₀ (by norm_num) h4 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hD]; push_cast; exact one_le_pow₀ (by norm_num)
  -- many bad columns
  let P1 : ι × {T : Finset (Fin D) // #T = m} → (Fin D → W) → Prop := fun q w =>
    ∀ j ∈ q.2.1, Z q.1 (w j)
  have hP1 : ∀ q, pr (P1 q) ≤ Real.exp (-g) ^ m := by
    rintro ⟨i, T, hT⟩
    rw [pr_forall_coord T (fun _ => Z i), prod_const, hT]
    exact pow_le_pow_left₀ (pr_nonneg _) (hZ i) m
  -- many conflicts
  let P2 : ι × List.Vector (Fin D × Fin D) m → (Fin D → W) → Prop := fun q w =>
    Fresh q.2.1 ∧ ∀ e ∈ q.2.1, E q.1 (w e.1) (w e.2)
  have hP2 : ∀ q, pr (P2 q) ≤ Real.exp (-g) ^ m := by
    rintro ⟨i, l, hl⟩
    by_cases hf : Fresh l
    · refine (pr_mono fun w h => h.2).trans ?_
      have := pr_fresh (J := Fin D) (Real.exp_pos (-g)).le (hE i) l hf
      rwa [hl] at this
    · rw [pr_false fun w h => hf h.1]; positivity
  have hc1 : (Fintype.card (ι × {T : Finset (Fin D) // #T = m}) : ℝ) ≤
      Real.exp Λ * Real.exp (6 * m) ^ (2 * m) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    refine mul_le_mul hι ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le
    rw [Fintype.card_finset_len, Fintype.card_fin]
    calc ((D.choose m : ℕ) : ℝ) ≤ (D : ℝ) ^ m := by exact_mod_cast Nat.choose_le_pow D m
      _ ≤ (D : ℝ) ^ (2 * m) := pow_le_pow_right₀ hD1 (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hDexp _
  have hc2 : (Fintype.card (ι × List.Vector (Fin D × Fin D) m) : ℝ) ≤
      Real.exp Λ * Real.exp (6 * m) ^ (2 * m) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    refine mul_le_mul hι ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le
    rw [card_vector, Fintype.card_prod, Fintype.card_fin, ← pow_two, ← pow_mul]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hDexp _
  have hfin : Real.exp Λ * Real.exp (6 * m) ^ (2 * m) * Real.exp (-g) ^ m ≤ Real.exp (-1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  have htot : pr (fun w => (∃ q, P1 q w) ∨ ∃ q, P2 q w) < 1 := by
    have h1 := (pr_exists_le P1 hP1).trans
      ((mul_le_mul_of_nonneg_right hc1 (by positivity)).trans hfin)
    have h2 := (pr_exists_le P2 hP2).trans
      ((mul_le_mul_of_nonneg_right hc2 (by positivity)).trans hfin)
    have h3 : Real.exp (-1) < 1 / 2 := by
      have := Real.exp_neg_one_lt_d9; linarith
    exact (pr_or _ _).trans_lt (by linarith)
  obtain ⟨w, hw⟩ := exists_not_of_pr_lt_one htot
  push Not at hw
  obtain ⟨hw1, hw2⟩ := hw
  -- the bad sets of columns
  let ZM : ι → Finset (Fin D) := fun i => {j | Z i (w j)}
  let YM : ι → Finset (Fin D) := fun i => {y | ∃ j, y ≠ j ∧ E i (w y) (w j)}
  have hZM : ∀ i, #(ZM i) < m := by
    intro i
    by_contra hcon
    obtain ⟨T, hT, hTm⟩ := exists_subset_card_eq (not_lt.1 hcon)
    exact hw1 (i, ⟨T, hTm⟩) fun j hj => (mem_filter.1 (hT hj)).2
  have hYM : ∀ i, #(YM i) < 2 * m := by
    intro i
    by_contra hcon
    obtain ⟨l, h1, h2, h3⟩ := exists_fresh (S := fun y j => E i (w y) (w j)) (Y := YM i)
      (fun y hy => (mem_filter.1 hy).2) m (not_lt.1 hcon)
    exact hw2 (i, ⟨l, h1⟩) ⟨h2, h3⟩
  have hj : ∀ i, ∃ v, ∀ q ∈ ZM i ∪ YM i, beats v q := fun i => hdom (ZM i ∪ YM i) (by
    have := card_union_le (ZM i) (YM i)
    have := hZM i
    have := hYM i
    omega)
  choose v hv using hj
  have hvZ : ∀ i, v i ∉ ZM i := fun i h => by
    have := hv i _ (mem_union_left _ h)
    exact hasymm _ _ this this
  have hvY : ∀ i, v i ∉ YM i := fun i h => by
    have := hv i _ (mem_union_right _ h)
    exact hasymm _ _ this this
  refine ⟨fun i => w (v i), fun i h => hvZ i (mem_filter.2 ⟨mem_univ _, h⟩), fun i i' hne => ?_⟩
  have hvne : v i ≠ v i' := fun h => hne (by simp only [h])
  refine ⟨fun h => hvY i (mem_filter.2 ⟨mem_univ _, _, hvne, h⟩),
    fun h => hvY i' (mem_filter.2 ⟨mem_univ _, _, hvne.symm, h⟩), ?_⟩
  by_contra hcon
  push Not at hcon
  exact hasymm _ _ (hv i _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hcon.1⟩)))
    (hv i' _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hcon.2⟩)))

end ShatteredMatchings
