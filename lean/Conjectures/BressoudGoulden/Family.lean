import Conjectures.BressoudGoulden.Counterexample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# The family `a = (1,1,1,1,m)` (Proposition 4 of the note)

Same tournament `T5`; `c_k` is the coefficient of `q^k` in `∑_{W ∈ M(a)} q^{INV_T(W)}`.

* A word is `5^{x₀} w₀ 5^{x₁} w₁ 5^{x₂} w₂ 5^{x₃} w₃ 5^{x₄}` (`mk`), with `w` a permutation of `1234`
  (`P24`) and `x₀ + ⋯ + x₄ = m` (`Xs m`); this is a bijection (`words_eq`, `mk_injOn`).
* `INV_T(W) = d(w) + ∑ e_t(w) x_t` (`inv_mk`), with `e₀ = e₄ = 2`.
* Each coefficient is a sum of counts `Q m P` of vectors `x` (`coeff_Q`), and for `k = 2m+2, 2m+3, 2m+4`
  these counts are the numbers `V`, `W`, `Z` of the note (`coeff_2`, `coeff_3`, `coeff_4`), with closed
  forms `V_eq`, `W_eq` and the telescoping `G_step`.
* Results: `family_coeff_symm` (`c_k = c_{4m+6-k}`), `family_coeff_diff`
  (`2 (c_{2m+2} − c_{2m+3}) = m² − m − 8` for `m ≥ 4`) and `family_not_unimodal`.
-/

namespace BressoudGoulden.Family

open Polynomial Finset

/-- The multiplicities `a = (1,1,1,1,m)`. -/
def a (m : ℕ) : Fin 5 → ℕ := ![1, 1, 1, 1, m]

/-- A block of `k` letters `5` (the letter `4 : Fin 5`). -/
abbrev R (k : ℕ) : List (Fin 5) := List.replicate k 4

theorem countP_R_append (p : Fin 5 → Bool) (k : ℕ) (L : List (Fin 5)) :
    (R k ++ L).countP p = (if p 4 then k else 0) + L.countP p := by
  simp [List.countP_append, List.countP_replicate]

theorem invPair_R_append (k : ℕ) (L : List (Fin 5)) :
    invPair T5 (R k ++ L) = k * L.countP (fun z => T5.beats z 4) + invPair T5 L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [R, List.replicate_succ, List.cons_append, invPair, ← R, ih, countP_R_append]
    have : T5.beats 4 4 = false := by decide
    simp [this]; ring

theorem pair_count : ∀ y z : Fin 5,
    (∑ p ∈ (univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 < p.2),
      if (y = p.1 ∨ y = p.2) ∧ (z = p.1 ∨ z = p.2) ∧ T5.beats z y = true then 1 else 0)
      = if T5.beats z y = true then 1 else 0 := by
  decide

/-- For the tournament `T5`, `INV_T(W)` counts the pairs of positions `k < l` with `W_l` beating `W_k`. -/
theorem inv_eq_invPair (L : List (Fin 5)) : inv T5 L = invPair T5 L := by
  induction L with
  | nil => simp [inv, invPair]
  | cons y L ih =>
    have key : ∀ M : List (Fin 5),
        (∑ p ∈ (univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 < p.2),
          if (y = p.1 ∨ y = p.2) then
            (M.filter (fun x => x = p.1 ∨ x = p.2)).countP (fun z => T5.beats z y) else 0)
        = M.countP (fun z => T5.beats z y) := by
      intro M
      induction M with
      | nil => simp
      | cons z M ihM =>
        have hz := pair_count y z
        rw [List.countP_cons, ← ihM, ← hz, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        by_cases h1 : y = p.1 ∨ y = p.2 <;> by_cases h2 : z = p.1 ∨ z = p.2 <;>
          by_cases h3 : T5.beats z y = true <;> simp [h1, h2, h3]
    rw [invPair, ← ih, ← key L, inv, inv, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h1 : y = p.1 ∨ y = p.2 <;> simp [h1, invPair]


/-! ### The words `W(w, x)` -/

/-- The word `5^{x₀} w₀ 5^{x₁} w₁ 5^{x₂} w₂ 5^{x₃} w₃ 5^{x₄}`. The vector `x` is stored in the order
`(x₁, x₃, x₂, x₀, x₄)`. -/
def mk : (Fin 5 × Fin 5 × Fin 5 × Fin 5) → (ℕ × ℕ × ℕ × ℕ × ℕ) → List (Fin 5)
  | (y0, y1, y2, y3), (x1, x3, x2, x0, x4) =>
      R x0 ++ y0 :: (R x1 ++ y1 :: (R x2 ++ y2 :: (R x3 ++ y3 :: R x4)))

/-- `β z = 1` if `z` beats the letter `5`. -/
def β (z : Fin 5) : ℕ := if T5.beats z 4 then 1 else 0
/-- `γ z = 1` if the letter `5` beats `z`. -/
def γ (z : Fin 5) : ℕ := if T5.beats 4 z then 1 else 0

/-- `d(w)`. -/
def d (y : Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℕ := invPair T5 [y.1, y.2.1, y.2.2.1, y.2.2.2]

/-- The costs `e_t(w)` of a letter `5` in the gap `t`. -/
def e (y : Fin 5 × Fin 5 × Fin 5 × Fin 5) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (β y.1 + β y.2.1 + β y.2.2.1 + β y.2.2.2,
   γ y.1 + β y.2.1 + β y.2.2.1 + β y.2.2.2,
   γ y.1 + γ y.2.1 + β y.2.2.1 + β y.2.2.2,
   γ y.1 + γ y.2.1 + γ y.2.2.1 + β y.2.2.2,
   γ y.1 + γ y.2.1 + γ y.2.2.1 + γ y.2.2.2)

theorem B_cons (z : Fin 5) (L : List (Fin 5)) :
    (z :: L).countP (fun w => T5.beats w 4) = β z + L.countP (fun w => T5.beats w 4) := by
  rw [List.countP_cons, β]; split_ifs <;> omega

theorem B_R (k : ℕ) (L : List (Fin 5)) :
    (R k ++ L).countP (fun w => T5.beats w 4) = L.countP (fun w => T5.beats w 4) := by
  rw [countP_R_append]; simp [show T5.beats 4 4 = false by decide]

theorem C_R (y : Fin 5) (k : ℕ) (L : List (Fin 5)) :
    (R k ++ L).countP (fun w => T5.beats w y) = k * γ y + L.countP (fun w => T5.beats w y) := by
  rw [countP_R_append, γ]; split_ifs <;> simp

theorem C_R_nil (y : Fin 5) (k : ℕ) :
    (R k).countP (fun w => T5.beats w y) = k * γ y := by
  simpa using C_R y k []

theorem invPair_R (k : ℕ) : invPair T5 (R k) = 0 := by
  simpa [invPair] using invPair_R_append k []

theorem inv_mk (y : Fin 5 × Fin 5 × Fin 5 × Fin 5) (x1 x3 x2 x0 x4 : ℕ) :
    inv T5 (mk y (x1, x3, x2, x0, x4)) = d y + (e y).1 * x0 + (e y).2.1 * x1
      + (e y).2.2.1 * x2 + (e y).2.2.2.1 * x3 + (e y).2.2.2.2 * x4 := by
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [inv_eq_invPair, mk, invPair_R_append, invPair, List.countP_cons, B_R, C_R, C_R_nil,
    invPair_R, List.countP_nil, d, e]
  simp only [β, γ, show T5.beats 4 4 = false by decide, Bool.false_eq_true, ↓reduceIte]
  ring

/-- The list `[w₀, w₁, w₂, w₃]`. -/
def lw (y : Fin 5 × Fin 5 × Fin 5 × Fin 5) : List (Fin 5) := [y.1, y.2.1, y.2.2.1, y.2.2.2]

/-- The permutations `w` of `1234` (letters `0, …, 3 : Fin 5`). -/
def P24 : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  univ.filter fun y => ∀ i : Fin 5, (lw y).count i = if i = 4 then 0 else 1

/-- The vectors `x = (x₁, x₃, x₂, x₀, x₄)` with `x₀ + ⋯ + x₄ = m`. -/
def Xs (m : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ((range (m+1)) ×ˢ (range (m+1)) ×ˢ (range (m+1)) ×ˢ (range (m+1)) ×ˢ (range (m+1))).filter
    fun x => x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 = m

theorem mem_words (m : ℕ) (W : List (Fin 5)) :
    W ∈ words (a m) ↔ ∀ i, W.count i = a m i := by
  rw [words, List.mem_toFinset, List.mem_permutations, List.perm_iff_count]
  refine forall_congr' fun i => ?_
  fin_cases i <;> simp [a, List.finRange_succ, List.count_replicate]

theorem count_mk (y : Fin 5 × Fin 5 × Fin 5 × Fin 5) (x1 x3 x2 x0 x4 : ℕ) (i : Fin 5) :
    (mk y (x1, x3, x2, x0, x4)).count i
      = (if i = 4 then x0 + x1 + x2 + x3 + x4 else 0) + (lw y).count i := by
  obtain ⟨y0, y1, y2, y3⟩ := y
  by_cases h : i = 4
  · subst h; simp [mk, lw, List.count_append, List.count_cons]; ring
  · simp [mk, lw, List.count_append, List.count_cons, List.count_replicate, Ne.symm h, h]

theorem ne4_of_P24 {y : Fin 5 × Fin 5 × Fin 5 × Fin 5} (hy : y ∈ P24) :
    y.1 ≠ 4 ∧ y.2.1 ≠ 4 ∧ y.2.2.1 ≠ 4 ∧ y.2.2.2 ≠ 4 := by
  simp only [P24, mem_filter, mem_univ, true_and] at hy
  have := hy 4
  simp only [↓reduceIte, List.count_eq_zero, lw] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  exact ⟨Ne.symm this.1, Ne.symm this.2.1, Ne.symm this.2.2.1, Ne.symm this.2.2.2⟩

theorem mk_mem_words (m : ℕ) {y} (hy : y ∈ P24) {x} (hx : x ∈ Xs m) : mk y x ∈ words (a m) := by
  obtain ⟨x1, x3, x2, x0, x4⟩ := x
  simp only [Xs, mem_filter] at hx
  simp only [P24, mem_filter, mem_univ, true_and] at hy
  rw [mem_words]
  intro i
  rw [count_mk, hy i]
  fin_cases i <;> simp [a]
  all_goals omega

theorem R_cons_inj {k k' : ℕ} {z z' : Fin 5} {t t' : List (Fin 5)} (hz : z ≠ 4) (hz' : z' ≠ 4)
    (h : R k ++ z :: t = R k' ++ z' :: t') : k = k' ∧ z = z' ∧ t = t' := by
  induction k generalizing k' with
  | zero =>
    cases k' with
    | zero => simpa using h
    | succ k' => simp [List.replicate_succ] at h; exact absurd h.1 hz
  | succ k ih =>
    cases k' with
    | zero => simp [List.replicate_succ] at h; exact absurd h.1.symm hz'
    | succ k' =>
      simp only [R, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, h2, h3⟩

theorem mk_injOn (m : ℕ) :
    Set.InjOn (fun p : (Fin 5 × Fin 5 × Fin 5 × Fin 5) × (ℕ × ℕ × ℕ × ℕ × ℕ) => mk p.1 p.2)
      (P24 ×ˢ Xs m : Finset _) := by
  rintro ⟨⟨y0, y1, y2, y3⟩, ⟨x1, x3, x2, x0, x4⟩⟩ hp ⟨⟨z0, z1, z2, z3⟩, ⟨u1, u3, u2, u0, u4⟩⟩ hq h
  simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
  obtain ⟨a0, a1, a2, a3⟩ := ne4_of_P24 hp.1
  obtain ⟨b0, b1, b2, b3⟩ := ne4_of_P24 hq.1
  simp only [mk] at h a0 a1 a2 a3 b0 b1 b2 b3
  obtain ⟨r0, r1, h⟩ := R_cons_inj a0 b0 h
  obtain ⟨r2, r3, h⟩ := R_cons_inj a1 b1 h
  obtain ⟨r4, r5, h⟩ := R_cons_inj a2 b2 h
  obtain ⟨r6, r7, h⟩ := R_cons_inj a3 b3 h
  have r8 : x4 = u4 := by simpa using congrArg List.length h
  subst r0 r1 r2 r3 r4 r5 r6 r7 r8
  rfl

theorem split4 (L : List (Fin 5)) : ∃ k L', L = R k ++ L' ∧ ∀ z t, L' = z :: t → z ≠ 4 := by
  induction L with
  | nil => exact ⟨0, [], by simp, by simp⟩
  | cons z t ih =>
    by_cases hz : z = 4
    · obtain ⟨k, L', h1, h2⟩ := ih
      exact ⟨k + 1, L', by simp [h1, hz, List.replicate_succ], h2⟩
    · exact ⟨0, z :: t, by simp, by rintro _ _ ⟨⟩; exact hz⟩

/-- The number of letters different from `5`. -/
abbrev N (L : List (Fin 5)) : ℕ := L.countP (fun z => z ≠ 4)

theorem peel (L : List (Fin 5)) (j : ℕ) (h : N L = j + 1) :
    ∃ k z t, L = R k ++ z :: t ∧ z ≠ 4 ∧ N t = j := by
  obtain ⟨k, L', rfl, h2⟩ := split4 L
  cases L' with
  | nil => simp [N, List.countP_replicate] at h
  | cons z t =>
    have hz := h2 z t rfl
    refine ⟨k, z, t, rfl, hz, ?_⟩
    simp [N, List.countP_append, List.countP_replicate, hz] at h
    simpa [N] using h

theorem eq_R_of_N (L : List (Fin 5)) (h : N L = 0) : L = R L.length := by
  rw [R, List.eq_replicate_iff]
  refine ⟨rfl, fun b hb => ?_⟩
  by_contra hb'
  have : 0 < N L := List.countP_pos_iff.2 ⟨b, hb, by simpa using hb'⟩
  omega

theorem words_eq (m : ℕ) :
    words (a m) = (P24 ×ˢ Xs m).image (fun p => mk p.1 p.2) := by
  ext W
  rw [mem_image]
  constructor
  · intro hW
    have hc := (mem_words m W).1 hW
    have hN : N W = 4 := by
      rw [words, List.mem_toFinset, List.mem_permutations] at hW
      rw [N, hW.countP_eq]
      simp [a, List.finRange_succ, List.countP_replicate]
    obtain ⟨k0, z0, t0, rfl, hz0, h0⟩ := peel W 3 hN
    obtain ⟨k1, z1, t1, rfl, hz1, h1⟩ := peel t0 2 h0
    obtain ⟨k2, z2, t2, rfl, hz2, h2⟩ := peel t1 1 h1
    obtain ⟨k3, z3, t3, rfl, hz3, h3⟩ := peel t2 0 h2
    have ht3 := eq_R_of_N t3 h3
    set k4 := t3.length
    rw [ht3] at hc
    have hmk : R k0 ++ z0 :: (R k1 ++ z1 :: (R k2 ++ z2 :: (R k3 ++ z3 :: R k4)))
        = mk (z0, z1, z2, z3) (k1, k3, k2, k0, k4) := rfl
    rw [hmk] at hc
    refine ⟨((z0, z1, z2, z3), (k1, k3, k2, k0, k4)), ?_, by rw [ht3]; rfl⟩
    have hc' := fun i => (count_mk (z0, z1, z2, z3) k1 k3 k2 k0 k4 i).symm.trans (hc i)
    have h4 := hc' 4
    simp [lw, hz0, hz1, hz2, hz3, a] at h4
    simp only [mem_product, P24, Xs, mem_filter, mem_univ, true_and, mem_range]
    refine ⟨fun i => ?_, ⟨by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
    have := hc' i
    by_cases hi : i = 4
    · subst hi; simp [lw, hz0, hz1, hz2, hz3]
    · fin_cases i <;> simp_all [a]
  · rintro ⟨p, hp, rfl⟩
    rw [mem_product] at hp
    exact mk_mem_words m hp.1 hp.2


/-! ### Reduction to sums over `(x₁, x₃, x₂)` -/

/-- `∑_{x₁,x₃,x₂} [x₁+x₃+x₂ ≤ m ∧ P] (m+1-x₁-x₃-x₂)`: the number of vectors `x` with
`x₀ + ⋯ + x₄ = m` and `P x₁ x₃ x₂` (the pair `(x₀, x₄)` is free). -/
def Q (m : ℕ) (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] : ℕ :=
  ∑ x1 ∈ range (m+1), ∑ x3 ∈ range (m+1), ∑ x2 ∈ range (m+1),
    if x1 + x3 + x2 ≤ m ∧ P x1 x3 x2 then m + 1 - (x1 + x3 + x2) else 0

theorem sum_pair (m n : ℕ) (hn : n ≤ m) :
    ∑ x0 ∈ range (m+1), ∑ x4 ∈ range (m+1), (if x0 + x4 = n then 1 else 0) = n + 1 := by
  have h1 : ∀ x0 ∈ range (m+1), ∑ x4 ∈ range (m+1), (if x0 + x4 = n then 1 else 0)
      = if x0 ≤ n then 1 else 0 := by
    intro x0 _
    rw [sum_eq_single (n - x0)]
    · by_cases h : x0 ≤ n <;> simp [h]
      all_goals omega
    · intro b _ hb; simp; omega
    · intro hb; simp at hb; simp; omega
  rw [sum_congr rfl h1, sum_boole]
  have : (range (m+1)).filter (fun x0 => x0 ≤ n) = range (n+1) := by
    ext x; simp; omega
  simp [this]

theorem card_Xs (m : ℕ) (P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred P]
    (P' : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P' a b c)]
    (hP : ∀ x1 x3 x2 x0 x4, x1 + x3 + x2 + x0 + x4 = m → (P (x1, x3, x2, x0, x4) ↔ P' x1 x3 x2)) :
    ((Xs m).filter P).card = Q m P' := by
  rw [Xs, filter_filter, card_eq_sum_ones, sum_filter, Q]
  simp only [sum_product]
  refine sum_congr rfl fun x1 _ => sum_congr rfl fun x3 _ => sum_congr rfl fun x2 _ => ?_
  by_cases h : x1 + x3 + x2 ≤ m ∧ P' x1 x3 x2
  · rw [ite_eq_left h, show m + 1 - (x1 + x3 + x2) = (m - (x1 + x3 + x2)) + 1 by omega,
      ← sum_pair m (m - (x1 + x3 + x2)) (by omega)]
    refine sum_congr rfl fun x0 _ => sum_congr rfl fun x4 _ => ?_
    by_cases h' : x1 + x3 + x2 + x0 + x4 = m
    · simp [h', (hP _ _ _ _ _ h').2 h.2]; omega
    · simp [h']; omega
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    refine sum_eq_zero fun x0 _ => sum_eq_zero fun x4 _ => ?_
    by_cases h' : x1 + x3 + x2 + x0 + x4 = m
    · have : ¬ P' x1 x3 x2 := fun hp => h ⟨by omega, hp⟩
      simp [h', (hP _ _ _ _ _ h'), this]
    · simp [h']

theorem Q_congr (m : ℕ) (P P' : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)]
    [∀ a b c, Decidable (P' a b c)]
    (h : ∀ x1 x3 x2, x1 + x3 + x2 ≤ m → (P x1 x3 x2 ↔ P' x1 x3 x2)) : Q m P = Q m P' := by
  refine sum_congr rfl fun x1 _ => sum_congr rfl fun x3 _ => sum_congr rfl fun x2 _ => ?_
  by_cases hs : x1 + x3 + x2 ≤ m
  · simp [hs, h _ _ _ hs]
  · simp [hs]

theorem coeff_eq (m k : ℕ) :
    (genPoly (a m) (inv T5)).coeff k
      = ∑ y ∈ P24, ((Xs m).filter (fun x => inv T5 (mk y x) = k)).card := by
  rw [genPoly, words_eq, sum_image (mk_injOn m), finsetSum_coeff, sum_product]
  refine sum_congr rfl fun y _ => ?_
  simp only [coeff_X_pow, card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun x _ => by split_ifs <;> simp_all [eq_comm]

/-- The `24` permutations, explicitly. -/
def L24 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0), (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0), (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

theorem P24_eq : P24 = L24.toFinset := by decide +kernel

theorem L24_nodup : L24.Nodup := by decide

theorem e_P24 : ∀ y ∈ P24, (e y).1 = 2 ∧ (e y).2.2.2.2 = 2 := by
  rw [P24_eq]; decide +kernel

theorem card_y (m k : ℕ) (y : Fin 5 × Fin 5 × Fin 5 × Fin 5) (hy : y ∈ P24) :
    ((Xs m).filter (fun x => inv T5 (mk y x) = k)).card
      = Q m (fun x1 x3 x2 => d y + 2 * (m - (x1 + x3 + x2)) + (e y).2.1 * x1 + (e y).2.2.1 * x2
          + (e y).2.2.2.1 * x3 = k) := by
  apply card_Xs
  intro x1 x3 x2 x0 x4 hs
  rw [inv_mk, (e_P24 y hy).1, (e_P24 y hy).2]
  generalize (e y).2.1 * x1 = A
  generalize (e y).2.2.1 * x2 = B
  generalize (e y).2.2.2.1 * x3 = C
  omega


/-- The values `(d(w), e₁(w), e₂(w), e₃(w))` for the permutations `w` of `L24`, in order. -/
def Ltab : List (ℕ × ℕ × ℕ × ℕ) :=
  [(4, 1, 0, 1), (3, 1, 0, 1), (3, 1, 2, 1), (2, 1, 2, 3), (2, 1, 2, 1), (1, 1, 2, 3), (5, 1, 0, 1),
   (4, 1, 0, 1), (6, 1, 2, 1), (5, 1, 2, 3), (3, 1, 2, 1), (4, 1, 2, 3), (4, 3, 2, 1), (3, 3, 2, 3),
   (5, 3, 2, 1), (4, 3, 2, 3), (2, 3, 4, 3), (3, 3, 4, 3), (1, 3, 2, 1), (0, 3, 2, 3), (2, 3, 2, 1),
   (3, 3, 2, 3), (1, 3, 4, 3), (2, 3, 4, 3)]

theorem Ltab_eq : L24.map (fun y => (d y, (e y).2.1, (e y).2.2.1, (e y).2.2.2.1)) = Ltab := by
  decide +kernel

theorem coeff_Q (m k : ℕ) :
    (genPoly (a m) (inv T5)).coeff k = (Ltab.map fun t => Q m (fun x1 x3 x2 =>
      t.1 + 2 * (m - (x1 + x3 + x2)) + t.2.1 * x1 + t.2.2.1 * x2 + t.2.2.2 * x3 = k)).sum := by
  rw [coeff_eq, P24_eq, List.sum_toFinset _ L24_nodup, ← Ltab_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun y hy => ?_
  exact card_y m k y (by rw [P24_eq]; exact List.mem_toFinset.2 hy)

/-- Pattern `IIOO`/`OOII`: `x₁ + 2x₂ + x₃ = j`. -/
def V (m j : ℕ) : ℕ := Q m (fun x1 x3 x2 => x1 + 2 * x2 + x3 = j)
/-- Pattern `IOIO`/`OIOI`: `x₁ + x₃ = j`. -/
def W (m j : ℕ) : ℕ := Q m (fun x1 x3 _ => x1 + x3 = j)
/-- Pattern `IOOI`/`OIIO`: `x₃ = x₁ + σ`. -/
def Z (m σ : ℕ) : ℕ := Q m (fun x1 x3 _ => x3 = x1 + σ)
/-- Pattern `IOOI`/`OIIO`: `x₁ = x₃ + σ`. -/
def Z' (m σ : ℕ) : ℕ := Q m (fun x1 x3 _ => x1 = x3 + σ)
/-- An empty condition. -/
def Q0 (m : ℕ) : ℕ := Q m (fun _ _ _ => False)

theorem coeff_2 (m : ℕ) : (genPoly (a m) (inv T5)).coeff (2 * m + 2) =
    [V m 2, V m 1, W m 1, Z' m 0, W m 0, Z m 1, V m 3, V m 2, W m 4, Z' m 3, W m 1, Z' m 2,
     Z m 2, Q0 m, Z m 3, Q0 m, V m 0, Q0 m, Z' m 1, W m 2, Z' m 0, Q0 m, V m 1, V m 0].sum := by
  rw [coeff_Q]
  congr 1
  simp only [Ltab, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals refine Q_congr _ _ _ fun x1 x3 x2 h => ?_
  all_goals constructor <;> intro h' <;> (try simp only at h' ⊢) <;> omega

theorem coeff_3 (m : ℕ) : (genPoly (a m) (inv T5)).coeff (2 * m + 3) =
    [V m 1, V m 0, W m 0, Z m 1, Q0 m, Z m 2, V m 2, V m 1, W m 3, Z' m 2, W m 0, Z' m 1,
     Z m 1, W m 0, Z m 2, Q0 m, V m 1, V m 0, Z' m 2, W m 3, Z' m 1, W m 0, V m 2, V m 1].sum := by
  rw [coeff_Q]
  congr 1
  simp only [Ltab, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals refine Q_congr _ _ _ fun x1 x3 x2 h => ?_
  all_goals constructor <;> intro h' <;> (try simp only at h' ⊢) <;> omega

theorem coeff_4 (m : ℕ) : (genPoly (a m) (inv T5)).coeff (2 * m + 4) =
    [V m 0, Q0 m, Q0 m, Z m 2, Q0 m, Z m 3, V m 1, V m 0, W m 2, Z' m 1, Q0 m, Z' m 0,
     Z' m 0, W m 1, Z m 1, W m 0, V m 2, V m 1, Z' m 3, W m 4, Z' m 2, W m 1, V m 3, V m 2].sum := by
  rw [coeff_Q]
  congr 1
  simp only [Ltab, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals refine Q_congr _ _ _ fun x1 x3 x2 h => ?_
  all_goals constructor <;> intro h' <;> (try simp only at h' ⊢) <;> omega


/-! ### Closed forms -/

/-- `T n = 1 + 2 + ⋯ + (n+1) = binom(n+2, 2)`. -/
def Tr (n : ℕ) : ℕ := ∑ i ∈ range (n+1), (i + 1)

theorem two_mul_Tr (n : ℕ) : 2 * Tr n = (n + 1) * (n + 2) := by
  induction n with
  | zero => simp [Tr]
  | succ n ih => rw [Tr, sum_range_succ, ← Tr, mul_add, ih]; ring

theorem Q0_eq (m : ℕ) : Q0 m = 0 := by simp [Q0, Q]

theorem sum_x2 (m s : ℕ) (hs : s ≤ m) :
    ∑ x2 ∈ range (m+1), (if s + x2 ≤ m then m + 1 - (s + x2) else 0) = Tr (m - s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [show s + n - s = n by omega, show s + n + 1 = (n + 1) + s by ring, sum_range_add, Tr, ← sum_range_reflect]
  rw [sum_eq_zero (s := range s) fun i _ => by simp; omega, add_zero]
  refine sum_congr rfl fun i hi => ?_
  simp at hi
  rw [ite_eq_left (by omega)]; omega

theorem Q_indep (m : ℕ) (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    Q m (fun x1 x3 _ => P x1 x3) = ∑ x1 ∈ range (m+1), ∑ x3 ∈ range (m+1),
      if x1 + x3 ≤ m ∧ P x1 x3 then Tr (m - (x1 + x3)) else 0 := by
  refine sum_congr rfl fun x1 _ => sum_congr rfl fun x3 _ => ?_
  by_cases h : x1 + x3 ≤ m ∧ P x1 x3
  · rw [ite_eq_left h, ← sum_x2 m (x1 + x3) h.1]
    refine sum_congr rfl fun x2 _ => ?_
    by_cases h' : x1 + x3 + x2 ≤ m <;> simp [h', h.2]
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    refine sum_eq_zero fun x2 _ => ?_
    rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; exact absurd ⟨by omega, h2⟩ h

theorem sum_le_const (m j c : ℕ) (hj : j ≤ m) :
    ∑ x ∈ range (m+1), (if x ≤ j then c else 0) = (j + 1) * c := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  have : (range (m+1)).filter (fun x => x ≤ j) = range (j+1) := by ext x; simp; omega
  rw [this, card_range]

theorem W_eq (m j : ℕ) (hj : j ≤ m) : W m j = (j + 1) * Tr (m - j) := by
  rw [W, Q_indep, ← sum_le_const m j _ hj]
  refine sum_congr rfl fun x1 _ => ?_
  rw [sum_eq_single (j - x1)]
  · by_cases h : x1 ≤ j
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h, show x1 + (j - x1) = j by omega]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  · intro b _ hb; rw [ite_eq_right (by omega)]
  · intro hb; simp at hb; rw [ite_eq_right (by omega)]

/-- `G m σ = ∑_{x₁} [2x₁ + σ ≤ m] T(m - 2x₁ - σ)`. -/
def G (m σ : ℕ) : ℕ := ∑ x1 ∈ range (m+1), if 2 * x1 + σ ≤ m then Tr (m - (2 * x1 + σ)) else 0

theorem Z_eq (m σ : ℕ) : Z m σ = G m σ := by
  rw [Z, Q_indep]
  refine sum_congr rfl fun x1 _ => ?_
  by_cases h : 2 * x1 + σ ≤ m
  · rw [sum_eq_single (x1 + σ), ite_eq_left ⟨by omega, rfl⟩, ite_eq_left h,
      show x1 + (x1 + σ) = 2 * x1 + σ by ring]
    · intro b _ hb; rw [ite_eq_right (by omega)]
    · intro hb; simp at hb; omega
  · rw [ite_eq_right h]
    exact sum_eq_zero fun x3 _ => by rw [ite_eq_right (by omega)]

theorem Z'_eq (m σ : ℕ) : Z' m σ = Z m σ := by
  rw [Z', Z, Q_indep, Q_indep, sum_comm]
  refine sum_congr rfl fun x3 _ => sum_congr rfl fun x1 _ => ?_
  rw [add_comm x1 x3]

theorem G_step (m σ : ℕ) (hσ : σ ≤ m) : G m σ = Tr (m - σ) + G m (σ + 2) := by
  rw [G, sum_range_succ', G, sum_range_succ, ite_eq_right (show ¬ 2 * m + (σ + 2) ≤ m by omega),
    add_zero, ite_eq_left (by omega), add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    rw [show 2 * (i + 1) + σ = 2 * i + (σ + 2) by ring]

theorem Q_small (m K : ℕ) (hK : K ≤ m + 1) (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)]
    (hP : ∀ x1 x3 x2, P x1 x3 x2 → x1 < K ∧ x3 < K ∧ x2 < K) :
    Q m P = ∑ x1 ∈ range K, ∑ x3 ∈ range K, ∑ x2 ∈ range K,
      if x1 + x3 + x2 ≤ m ∧ P x1 x3 x2 then m + 1 - (x1 + x3 + x2) else 0 := by
  have hs : range K ⊆ range (m+1) := range_mono hK
  rw [Q, ← sum_subset hs]
  · refine sum_congr rfl fun x1 h1 => ?_
    rw [← sum_subset hs]
    · refine sum_congr rfl fun x3 h3 => ?_
      rw [← sum_subset hs]
      intro x2 _ h2; simp at h2
      rw [ite_eq_right]; rintro ⟨-, hp⟩; have := hP _ _ _ hp; omega
    · intro x3 _ h3; simp at h3
      exact sum_eq_zero fun x2 _ => by
        rw [ite_eq_right]; rintro ⟨-, hp⟩; have := hP _ _ _ hp; omega
  · intro x1 _ h1; simp at h1
    exact sum_eq_zero fun x3 _ => sum_eq_zero fun x2 _ => by
      rw [ite_eq_right]; rintro ⟨-, hp⟩; have := hP _ _ _ hp; omega

theorem V_eq (m : ℕ) (hm : 3 ≤ m) :
    V m 0 = m + 1 ∧ V m 1 = 2 * m ∧ V m 2 = 4 * m - 3 ∧ V m 3 = 6 * m - 10 := by
  have h1 : 1 ≤ m := by omega
  have h2 : 2 ≤ m := by omega
  have h0' : 0 < m := by omega
  have h1' : 1 < m := by omega
  have h2' : 2 < m := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [V, Q_small m 4 (by omega) _ (fun x1 x3 x2 h => by omega)]
    simp [sum_range_succ, h1, h2, hm, h0', h1', h2']
    all_goals omega


/-! ### The dip -/

theorem coeff_4_eq_coeff_2 (m : ℕ) :
    (genPoly (a m) (inv T5)).coeff (2 * m + 4) = (genPoly (a m) (inv T5)).coeff (2 * m + 2) := by
  rw [coeff_4, coeff_2]
  simp only [List.sum_cons, List.sum_nil, Z'_eq]
  omega

theorem coeff_diff (m : ℕ) (hm : 4 ≤ m) :
    2 * (((genPoly (a m) (inv T5)).coeff (2 * m + 2) : ℤ) - (genPoly (a m) (inv T5)).coeff (2 * m + 3))
      = (m : ℤ) ^ 2 - m - 8 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  rw [coeff_2, coeff_3]
  simp only [List.sum_cons, List.sum_nil, Z'_eq, Q0_eq]
  obtain ⟨v0, v1, v2, v3⟩ := V_eq (n + 4) (by omega)
  have w0 := W_eq (n + 4) 0 (by omega)
  have w1 := W_eq (n + 4) 1 (by omega)
  have w2 := W_eq (n + 4) 2 (by omega)
  have w3 := W_eq (n + 4) 3 (by omega)
  have w4 := W_eq (n + 4) 4 (by omega)
  have z0 : Z (n + 4) 0 = Tr (n + 4) + Z (n + 4) 2 := by rw [Z_eq, Z_eq, G_step _ _ (by omega)]; rfl
  have z1 : Z (n + 4) 1 = Tr (n + 3) + Z (n + 4) 3 := by rw [Z_eq, Z_eq, G_step _ _ (by omega)]; rfl
  simp only [show n + 4 - 0 = n + 4 by omega, show n + 4 - 1 = n + 3 by omega,
    show n + 4 - 2 = n + 2 by omega, show n + 4 - 3 = n + 1 by omega,
    show n + 4 - 4 = n by omega] at w0 w1 w2 w3 w4
  have v2' : V (n + 4) 2 = 4 * n + 13 := by omega
  have v3' : V (n + 4) 3 = 6 * n + 14 := by omega
  rw [v0, v1, v2', v3', w0, w1, w2, w3, w4, z0, z1]
  have t0 : (2 : ℤ) * Tr n = (n + 1) * (n + 2) := by exact_mod_cast two_mul_Tr n
  have t1 : (2 : ℤ) * Tr (n + 1) = (n + 2) * (n + 3) := by
    have := two_mul_Tr (n + 1); linarith
  have t2 : (2 : ℤ) * Tr (n + 2) = (n + 3) * (n + 4) := by
    have := two_mul_Tr (n + 2); linarith
  have t3 : (2 : ℤ) * Tr (n + 3) = (n + 4) * (n + 5) := by
    have := two_mul_Tr (n + 3); linarith
  have t4 : (2 : ℤ) * Tr (n + 4) = (n + 5) * (n + 6) := by
    have := two_mul_Tr (n + 4); linarith
  push_cast
  linear_combination (-1 : ℤ) * t4 + 2 * t3 + 3 * t2 - 8 * t1 + 5 * t0

/-! ### Symmetry (reversal) -/

/-- Reversal of `w`. -/
def rv (y : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  (y.2.2.2, y.2.2.1, y.2.1, y.1)

/-- Reversal of `x = (x₁, x₃, x₂, x₀, x₄)`. -/
def rx (x : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (x.2.1, x.1, x.2.2.1, x.2.2.2.2, x.2.2.2.1)

theorem rv_P24 : ∀ y ∈ P24, rv y ∈ P24 ∧ d (rv y) + d y = 6 ∧
    (e (rv y)).1 + (e y).2.2.2.2 = 4 ∧ (e (rv y)).2.1 + (e y).2.2.2.1 = 4 ∧
    (e (rv y)).2.2.1 + (e y).2.2.1 = 4 ∧ (e (rv y)).2.2.2.1 + (e y).2.1 = 4 ∧
    (e (rv y)).2.2.2.2 + (e y).1 = 4 := by
  rw [P24_eq]; decide +kernel

theorem inv_rev (m : ℕ) (y) (hy : y ∈ P24) (x) (hx : x ∈ Xs m) :
    inv T5 (mk (rv y) (rx x)) + inv T5 (mk y x) = 4 * m + 6 := by
  obtain ⟨x1, x3, x2, x0, x4⟩ := x
  simp only [Xs, mem_filter] at hx
  obtain ⟨-, hd, h0, h1, h2, h3, h4⟩ := rv_P24 y hy
  simp only [rx, inv_mk]
  zify at hd h0 h1 h2 h3 h4 hx ⊢
  linear_combination hd + (x4 : ℤ) * h0 + (x3 : ℤ) * h1 + (x2 : ℤ) * h2 + (x1 : ℤ) * h3
    + (x0 : ℤ) * h4 + 4 * hx.2

theorem rx_mem (m : ℕ) (x) (hx : x ∈ Xs m) : rx x ∈ Xs m := by
  obtain ⟨x1, x3, x2, x0, x4⟩ := x
  simp only [Xs, mem_filter, mem_product, mem_range, rx] at hx ⊢
  omega

theorem coeff_symm (m k : ℕ) (hk : k ≤ 4 * m + 6) :
    (genPoly (a m) (inv T5)).coeff k = (genPoly (a m) (inv T5)).coeff (4 * m + 6 - k) := by
  rw [coeff_eq, coeff_eq]
  refine sum_nbij' rv rv (fun y hy => (rv_P24 y hy).1) (fun y hy => (rv_P24 y hy).1)
    (fun y _ => rfl) (fun y _ => rfl) fun y hy => ?_
  refine card_nbij' rx rx ?_ ?_ (fun x _ => rfl) (fun x _ => rfl)
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨rx_mem m x hx.1, ?_⟩
    have := inv_rev m y hy x hx.1
    omega
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨rx_mem m x hx.1, ?_⟩
    have := inv_rev m (rv y) (rv_P24 y hy).1 (rx x) (rx_mem m x hx.1)
    have h2 := inv_rev m y hy (rx x) (rx_mem m x hx.1)
    rw [show rx (rx x) = x from rfl] at h2
    omega

end BressoudGoulden.Family

namespace BressoudGoulden

open Polynomial

/-- A unimodal polynomial cannot have `coeff i > coeff (i+1) < coeff (i+2)`. -/
theorem not_unimodal_of_dip' {p : ℕ[X]} (i : ℕ) (h₁ : p.coeff (i + 1) < p.coeff i)
    (h₂ : p.coeff (i + 1) < p.coeff (i + 2)) : ¬ Unimodal p := by
  rintro ⟨c, hup, hdown⟩
  by_cases hc : i + 1 ≤ c
  · exact absurd (hup i (i + 1) (by omega) hc) (by omega)
  · exact absurd (hdown (i + 1) (i + 2) (by omega) (by omega)) (by omega)

/-- Proposition 4 of the note: for `a = (1,1,1,1,m)` and the tournament `T5`,
`c_{2m+2} - c_{2m+3} = (m² - m - 8)/2`. -/
theorem family_coeff_diff (m : ℕ) (hm : 4 ≤ m) :
    2 * (((genPoly (Family.a m) (inv T5)).coeff (2 * m + 2) : ℤ)
      - (genPoly (Family.a m) (inv T5)).coeff (2 * m + 3)) = (m : ℤ) ^ 2 - m - 8 :=
  Family.coeff_diff m hm

/-- Proposition 4 of the note, symmetry: `c_k = c_{4m+6-k}`. -/
theorem family_coeff_symm (m k : ℕ) (hk : k ≤ 4 * m + 6) :
    (genPoly (Family.a m) (inv T5)).coeff k = (genPoly (Family.a m) (inv T5)).coeff (4 * m + 6 - k) :=
  Family.coeff_symm m k hk

/-- Proposition 4 of the note: for every `m ≥ 4`, `c_{2m+2} > c_{2m+3} < c_{2m+4}`, so the generating
polynomial of `INV_T` over the words with multiplicities `(1,1,1,1,m)` is not unimodal. -/
theorem family_not_unimodal (m : ℕ) (hm : 4 ≤ m) : ¬ Unimodal (genPoly (Family.a m) (inv T5)) := by
  have hd := Family.coeff_diff m hm
  have hpos : (0 : ℤ) < (m : ℤ) ^ 2 - m - 8 := by
    have : (4 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hlt : (genPoly (Family.a m) (inv T5)).coeff (2 * m + 3)
      < (genPoly (Family.a m) (inv T5)).coeff (2 * m + 2) := by
    have : ((genPoly (Family.a m) (inv T5)).coeff (2 * m + 3) : ℤ)
        < (genPoly (Family.a m) (inv T5)).coeff (2 * m + 2) := by linarith
    exact_mod_cast this
  apply not_unimodal_of_dip' (2 * m + 2)
  · exact hlt
  · rw [show 2 * m + 2 + 2 = 2 * m + 4 by ring, Family.coeff_4_eq_coeff_2]
    exact hlt

end BressoudGoulden
