import Conjectures.PolynomialRemovalThresholdsDense.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Vega graphs

Section 1 of the second text: the triangle-free graphs `Υ_i` for `i ≥ 2`, their weights, and
homomorphisms from their product with a triangle.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph PolynomialRemovalThresholdsDense

/-- The `3 i + 7` vertices of `Υ_i`. The vertex `inl j` is the vertex `j + 1` of the Andrásfai part;
`inr (inl (inl t))` is one of `a, b, c`, `inr (inl (inr t))` is one of `u, v, w`, and
`inr (inr false)` and `inr (inr true)` are `x` and `y`. -/
abbrev VegaVertex (i : ℕ) : Type := Fin (3 * i - 1) ⊕ (Fin 3 ⊕ Fin 3) ⊕ Bool

/-- The index `t` of the set `B_{t+1}` that contains the vertex `j + 1`. -/
def block (i j : ℕ) : Fin 3 := if j < i then 0 else if j < 2 * i then 1 else 2

/-- The adjacency of `Υ_i`. -/
def vegaAdj (i : ℕ) : VegaVertex i → VegaVertex i → Prop
  | .inl j, .inl k => (j.1 + i ≤ k.1 ∧ k.1 < j.1 + 2 * i) ∨ (k.1 + i ≤ j.1 ∧ j.1 < k.1 + 2 * i)
  | .inl j, .inr (.inl s) => block i j = s.elim id id
  | .inr (.inl s), .inl j => block i j = s.elim id id
  | .inr (.inl (.inl s)), .inr (.inl (.inr t)) => s ≠ t
  | .inr (.inl (.inr s)), .inr (.inl (.inl t)) => s ≠ t
  | .inr (.inl (.inl _)), .inr (.inr b) => b = false
  | .inr (.inl (.inr _)), .inr (.inr b) => b = true
  | .inr (.inr b), .inr (.inl (.inl _)) => b = false
  | .inr (.inr b), .inr (.inl (.inr _)) => b = true
  | .inr (.inr b), .inr (.inr b') => b ≠ b'
  | _, _ => False

/-- The Vega graph `Υ_i`. -/
def vega (i : ℕ) : SimpleGraph (VegaVertex i) where
  Adj := vegaAdj i
  symm := ⟨by
    rintro (j | (s | s) | b) (k | (t | t) | b') h <;>
      first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (j | (s | s) | b) h
    · simp only [vegaAdj] at h
      omega
    · exact h
    · exact h
    · exact h rfl⟩

section

variable {i : ℕ} {j k : Fin (3 * i - 1)} {s t : Fin 3} {b b' : Bool} {r : Fin 3 ⊕ Fin 3}

@[simp] theorem vega_gg : (vega i).Adj (.inl j) (.inl k) ↔
    (j.1 + i ≤ k.1 ∧ k.1 < j.1 + 2 * i) ∨ (k.1 + i ≤ j.1 ∧ j.1 < k.1 + 2 * i) := Iff.rfl
@[simp] theorem vega_gs : (vega i).Adj (.inl j) (.inr (.inl r)) ↔ block i j = r.elim id id := Iff.rfl
@[simp] theorem vega_sg : (vega i).Adj (.inr (.inl r)) (.inl j) ↔ block i j = r.elim id id := Iff.rfl
@[simp] theorem vega_gb : ¬ (vega i).Adj (.inl j) (.inr (.inr b)) := id
@[simp] theorem vega_bg : ¬ (vega i).Adj (.inr (.inr b)) (.inl j) := id
@[simp] theorem vega_aa : ¬ (vega i).Adj (.inr (.inl (.inl s))) (.inr (.inl (.inl t))) := id
@[simp] theorem vega_uu : ¬ (vega i).Adj (.inr (.inl (.inr s))) (.inr (.inl (.inr t))) := id
@[simp] theorem vega_au : (vega i).Adj (.inr (.inl (.inl s))) (.inr (.inl (.inr t))) ↔ s ≠ t := Iff.rfl
@[simp] theorem vega_ua : (vega i).Adj (.inr (.inl (.inr s))) (.inr (.inl (.inl t))) ↔ s ≠ t := Iff.rfl
@[simp] theorem vega_ab : (vega i).Adj (.inr (.inl (.inl s))) (.inr (.inr b)) ↔ b = false := Iff.rfl
@[simp] theorem vega_ub : (vega i).Adj (.inr (.inl (.inr s))) (.inr (.inr b)) ↔ b = true := Iff.rfl
@[simp] theorem vega_ba : (vega i).Adj (.inr (.inr b)) (.inr (.inl (.inl s))) ↔ b = false := Iff.rfl
@[simp] theorem vega_bu : (vega i).Adj (.inr (.inr b)) (.inr (.inl (.inr s))) ↔ b = true := Iff.rfl
@[simp] theorem vega_bb : (vega i).Adj (.inr (.inr b)) (.inr (.inr b')) ↔ b ≠ b' := Iff.rfl

theorem block_cases (i j : ℕ) : (j < i ∧ block i j = 0) ∨ (i ≤ j ∧ j < 2 * i ∧ block i j = 1) ∨
    (2 * i ≤ j ∧ i ≤ j ∧ block i j = 2) := by
  unfold block
  split_ifs with h1 h2 <;> simp <;> omega

theorem not_adj_of_block (h : block i j = block i k) : ¬ (vega i).Adj (.inl j) (.inl k) := by
  rw [vega_gg]
  have hj := j.2
  have hk := k.2
  rcases block_cases i j with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, h2, e1⟩ <;>
    rcases block_cases i k with ⟨h3, e2⟩ | ⟨h3, h4, e2⟩ | ⟨h3, h4, e2⟩ <;>
      omega

theorem exists_block (hi : 2 ≤ i) (t : Fin 3) : ∃ j : Fin (3 * i - 1), block i j = t := by
  fin_cases t
  · exact ⟨⟨0, by omega⟩, by simp [block]; omega⟩
  · exact ⟨⟨i, by omega⟩, by simp [block]; omega⟩
  · exact ⟨⟨2 * i, by omega⟩, by simp [block]; omega⟩

end

variable {i : ℕ}

/-- **Lemma 2**, first part. -/
theorem vega_cliqueFree (i : ℕ) : (vega i).CliqueFree 3 := by
  intro S hS
  obtain ⟨p, q, r, h1, h2, h3, -⟩ := is3Clique_iff.1 hS
  clear hS
  rcases p with j | (s | s) | b <;> rcases q with k | (t | t) | b' <;>
    rcases r with l | (o | o) | b'' <;>
    first
      | exact False.elim h1
      | exact False.elim h2
      | exact False.elim h3
      | exact absurd h1 (not_adj_of_block (Eq.trans h2 (Eq.symm h3)))
      | exact absurd h2 (not_adj_of_block (Eq.trans h1 (Eq.symm h3)))
      | exact absurd h3 (not_adj_of_block (Eq.trans h1 (Eq.symm h2)))
      | (simp only [vega_gg] at h1 h2 h3; omega)
      | (cases b <;> cases b' <;> cases b'' <;> simp_all)
      | simp_all

/-- **Lemma 2**, second part: two nonadjacent vertices, equal or not, have a common neighbour. -/
theorem vega_common (hi : 2 ≤ i) (p q : VegaVertex i) (h : ¬ (vega i).Adj p q) :
    ∃ s, (vega i).Adj p s ∧ (vega i).Adj q s := by
  have hgg : ∀ j k : Fin (3 * i - 1), j.1 ≤ k.1 → ¬ (vega i).Adj (.inl j) (.inl k) →
      ∃ s, (vega i).Adj (.inl j) s ∧ (vega i).Adj (.inl k) s := by
    intro j k hjk h
    have hj := j.2
    have hk := k.2
    rw [vega_gg] at h
    by_cases h1 : k.1 < j.1 + i
    · by_cases h2 : k.1 + i < 3 * i - 1
      · refine ⟨.inl ⟨k.1 + i, h2⟩, ?_, ?_⟩ <;> simp only [vega_gg] <;> omega
      · refine ⟨.inl ⟨k.1 - (2 * i - 1), by omega⟩, ?_, ?_⟩ <;> simp only [vega_gg] <;> omega
    · refine ⟨.inl ⟨j.1 + i, by omega⟩, ?_, ?_⟩ <;> simp only [vega_gg] <;> omega
  have hother : ∀ s : Fin 3, ∃ t, t ≠ s := by decide
  rcases p with j | (s | s) | b <;> rcases q with k | (t | t) | b'
  · rcases le_total j.1 k.1 with h1 | h1
    · exact hgg j k h1 h
    · obtain ⟨s, h2, h3⟩ := hgg k j h1 fun h' => h h'.symm
      exact ⟨s, h3, h2⟩
  · exact ⟨.inr (.inl (.inr (block i j))), rfl, fun h' => h h'.symm⟩
  · exact ⟨.inr (.inl (.inl (block i j))), rfl, fun h' => h h'.symm⟩
  · cases b'
    · exact ⟨.inr (.inl (.inl (block i j))), rfl, rfl⟩
    · exact ⟨.inr (.inl (.inr (block i j))), rfl, rfl⟩
  · exact ⟨.inr (.inl (.inr (block i k))), fun h' => h h'.symm, rfl⟩
  · exact ⟨.inr (.inr false), rfl, rfl⟩
  · obtain ⟨j, hj⟩ := exists_block hi s
    have hst : s = t := not_not.1 h
    exact ⟨.inl j, hj, hj.trans hst⟩
  · cases b'
    · exact absurd rfl h
    · obtain ⟨t, ht⟩ := hother s
      exact ⟨.inr (.inl (.inr t)), ht.symm, rfl⟩
  · exact ⟨.inr (.inl (.inl (block i k))), fun h' => h h'.symm, rfl⟩
  · obtain ⟨j, hj⟩ := exists_block hi s
    have hst : s = t := not_not.1 h
    exact ⟨.inl j, hj, hj.trans hst⟩
  · exact ⟨.inr (.inr true), rfl, rfl⟩
  · cases b'
    · obtain ⟨t, ht⟩ := hother s
      exact ⟨.inr (.inl (.inl t)), ht.symm, rfl⟩
    · exact absurd rfl h
  · cases b
    · exact ⟨.inr (.inl (.inl (block i k))), rfl, rfl⟩
    · exact ⟨.inr (.inl (.inr (block i k))), rfl, rfl⟩
  · cases b
    · exact absurd rfl h
    · obtain ⟨s, hs⟩ := hother t
      exact ⟨.inr (.inl (.inr s)), rfl, hs.symm⟩
  · cases b
    · obtain ⟨s, hs⟩ := hother t
      exact ⟨.inr (.inl (.inl s)), rfl, hs.symm⟩
    · exact absurd rfl h
  · obtain rfl : b = b' := not_not.1 h
    cases b
    · exact ⟨.inr (.inl (.inl 0)), rfl, rfl⟩
    · exact ⟨.inr (.inl (.inr 0)), rfl, rfl⟩

/-- **Lemma 2**, third part: different vertices have different neighbourhoods. -/
theorem vega_twinFree (hi : 2 ≤ i) (p q : VegaVertex i)
    (h : ∀ s, (vega i).Adj p s ↔ (vega i).Adj q s) : p = q := by
  have hgg : ∀ j k : Fin (3 * i - 1), j.1 < k.1 →
      ¬ ∀ s, (vega i).Adj (.inl j) s ↔ (vega i).Adj (.inl k) s := by
    intro j k hjk h
    have hj := j.2
    have hk := k.2
    by_cases h1 : k.1 < j.1 + i
    · by_cases h2 : i ≤ k.1
      · have := h (.inl ⟨k.1 - i, by omega⟩)
        simp only [vega_gg] at this
        omega
      · have := h (.inl ⟨k.1 + (2 * i - 1), by omega⟩)
        simp only [vega_gg] at this
        omega
    · by_cases h2 : k.1 < j.1 + 2 * i
      · have := h (.inl j)
        simp only [vega_gg] at this
        omega
      · have := h (.inl ⟨j.1 + (2 * i - 1), by omega⟩)
        simp only [vega_gg] at this
        omega
  have hF := h (.inr (.inr false))
  have hT := h (.inr (.inr true))
  rcases p with j | (s | s) | b <;> rcases q with k | (t | t) | b'
  · rcases lt_trichotomy j.1 k.1 with h1 | h1 | h1
    · exact absurd h (hgg j k h1)
    · rw [Fin.ext h1]
    · exact absurd (fun s => (h s).symm) (hgg k j h1)
  · simp at hF
  · simp at hT
  · have h1 := h (.inr (.inl (.inl (block i j))))
    have h2 := h (.inr (.inl (.inr (block i j))))
    cases b' <;> simp at h1 h2
  · simp at hF
  · have := h (.inr (.inl (.inr s)))
    rw [vega_au, vega_au] at this
    have h1 : t = s := by simpa using this
    rw [h1]
  · simp at hF
  · cases b' <;> simp at hF hT
    have := h (.inr (.inl (.inr s)))
    simp at this
  · simp at hT
  · simp at hF
  · have := h (.inr (.inl (.inl s)))
    rw [vega_ua, vega_ua] at this
    have h1 : t = s := by simpa using this
    rw [h1]
  · cases b' <;> simp at hF hT
    have := h (.inr (.inl (.inl s)))
    simp at this
  · have h1 := h (.inr (.inl (.inl (block i k))))
    have h2 := h (.inr (.inl (.inr (block i k))))
    cases b <;> simp at h1 h2
  · cases b <;> simp at hF hT
    have := h (.inr (.inl (.inr t)))
    simp at this
  · cases b <;> simp at hF hT
    have := h (.inr (.inl (.inl t)))
    simp at this
  · cases b <;> cases b' <;> simp at hF hT ⊢

/-- **Lemma 2**, fourth part. -/
theorem vega_connected (hi : 2 ≤ i) : (vega i).Connected := by
  have : Nonempty (VegaVertex i) := ⟨.inr (.inr true)⟩
  refine ⟨fun p q => ?_⟩
  by_cases h : (vega i).Adj p q
  · exact h.reachable
  · obtain ⟨s, h1, h2⟩ := vega_common hi p q h
    exact h1.reachable.trans h2.symm.reachable

/-- **Lemma 2**, fifth part: the vertices `a, v, c, u, 1` form a five-cycle. -/
theorem vega_five (hi : 2 ≤ i) : cycleGraph 5 ⊑ vega i := by
  let g : Fin (3 * i - 1) := ⟨0, by omega⟩
  have hg : block i g = 0 := by simp [g, block]; omega
  let f : Fin 5 → VegaVertex i :=
    ![.inr (.inl (.inl 0)), .inr (.inl (.inr 1)), .inr (.inl (.inl 2)), .inr (.inl (.inr 0)), .inl g]
  have h01 : (vega i).Adj (f 0) (f 1) := show (0 : Fin 3) ≠ 1 by decide
  have h12 : (vega i).Adj (f 1) (f 2) := show (1 : Fin 3) ≠ 2 by decide
  have h23 : (vega i).Adj (f 2) (f 3) := show (2 : Fin 3) ≠ 0 by decide
  have h34 : (vega i).Adj (f 3) (f 4) := hg
  refine ⟨⟨⟨f, fun {u v} h => ?_⟩, fun u v h => ?_⟩⟩
  · rw [cycleGraph_adj] at h
    fin_cases u <;> fin_cases v <;>
      first
        | exact absurd h (by decide)
        | exact h01
        | exact h12
        | exact h23
        | exact h34
        | exact h01.symm
        | exact h12.symm
        | exact h23.symm
  · change f u = f v at h
    fin_cases u <;> fin_cases v <;> simp [f] at h ⊢

/-- The edges of the Andrásfai part are the pairs `j, j + d` modulo `3 i - 1` with
`i ≤ d ≤ 2 i - 1`. -/
theorem vega_gg_iff_modEq {j k : Fin (3 * i - 1)} : (vega i).Adj (.inl j) (.inl k) ↔
    ∃ d, i ≤ d ∧ d ≤ 2 * i - 1 ∧ k.1 ≡ j.1 + d [MOD 3 * i - 1] := by
  have hj := j.2
  have hk := k.2
  rw [vega_gg]
  constructor
  · rintro (h | h)
    · exact ⟨k.1 - j.1, by omega, by omega, by rw [Nat.add_sub_cancel' (by omega)]⟩
    · refine ⟨k.1 + (3 * i - 1) - j.1, by omega, by omega, ?_⟩
      rw [Nat.add_sub_cancel' (by omega)]
      exact (Nat.add_modEq_right).symm
  · rintro ⟨d, h1, h2, h3⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk] at h3
    by_cases h4 : j.1 + d < 3 * i - 1
    · rw [Nat.mod_eq_of_lt h4] at h3
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      omega

/-- The weights of the vertices of the Andrásfai part. -/
def gammaWeight (i j : ℕ) : ℕ := if j = 0 ∨ j = 2 * i - 1 then 1 else 3

/-- The weights of Lemma 3. -/
def vegaWeight (i : ℕ) : VegaVertex i → ℕ
  | .inl j => gammaWeight i j
  | .inr (.inl (.inl s)) => ![3 * i - 2, 3 * i - 2, 3 * i - 3] s
  | .inr (.inl (.inr s)) => ![3 * i - 1, 3 * i - 1, 3 * i - 2] s
  | .inr (.inr false) => 0
  | .inr (.inr true) => 2

theorem sum_gammaWeight (hi : 2 ≤ i) (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Ico a b, gammaWeight i j + (if a = 0 ∧ 0 < b then 2 else 0) +
      (if a ≤ 2 * i - 1 ∧ 2 * i - 1 < b then 2 else 0) = 3 * (b - a) := by
  have h : ∀ j, gammaWeight i j + (if j = 0 then 2 else 0) +
      (if j = 2 * i - 1 then 2 else 0) = 3 := by
    intro j
    unfold gammaWeight
    split_ifs <;> omega
  have h1 := sum_congr rfl fun j (_ : j ∈ Ico a b) => h j
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_const, Nat.card_Ico,
    smul_eq_mul] at h1
  simp only [mem_Ico] at h1
  split_ifs at h1 ⊢ <;> omega

theorem sum_gammaWeight_fin (P : ℕ → Prop) [DecidablePred P] :
    ∑ j : Fin (3 * i - 1), (if P j then gammaWeight i j else 0) =
      ∑ j ∈ range (3 * i - 1) with P j, gammaWeight i j := by
  rw [sum_filter, ← Fin.sum_univ_eq_sum_range fun j => if P j then gammaWeight i j else 0]

theorem sum_block (hi : 2 ≤ i) (s : Fin 3) :
    ∑ j : Fin (3 * i - 1), (if block i j = s then gammaWeight i j else 0) =
      ![3 * i - 2, 3 * i - 2, 3 * i - 3] s := by
  rw [sum_gammaWeight_fin fun j => block i j = s]
  have h : ∀ a b, a ≤ b → (∀ j, j < 3 * i - 1 ∧ block i j = s ↔ a ≤ j ∧ j < b) →
      ∑ j ∈ range (3 * i - 1) with block i j = s, gammaWeight i j =
        ∑ j ∈ Ico a b, gammaWeight i j := fun a b _ h =>
    sum_congr (by ext j; rw [mem_filter, mem_range, mem_Ico]; exact h j) fun _ _ => rfl
  fin_cases s
  · rw [h 0 i (by omega) fun j => by simp only [block]; split_ifs <;> simp <;> omega]
    have := sum_gammaWeight hi 0 i (by omega)
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    split_ifs at this <;> omega
  · rw [h i (2 * i) (by omega) fun j => by simp only [block]; split_ifs <;> simp <;> omega]
    have := sum_gammaWeight hi i (2 * i) (by omega)
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs at this <;> omega
  · rw [h (2 * i) (3 * i - 1) (by omega) fun j => by
      simp only [block]; split_ifs <;> simp <;> omega]
    have := sum_gammaWeight hi (2 * i) (3 * i - 1) (by omega)
    simp only [Fin.reduceFinMk, Matrix.cons_val]
    split_ifs at this <;> omega

open Classical in
/-- The weight of the neighbours of a vertex inside the Andrásfai part. -/
theorem sum_gamma_nbr (hi : 2 ≤ i) (j : Fin (3 * i - 1)) :
    ∑ k : Fin (3 * i - 1), (if (vega i).Adj (.inl j) (.inl k) then gammaWeight i k else 0) =
      if j.1 < 2 * i then 3 * i - 2 else 3 * i := by
  have hj := j.2
  simp only [vega_gg]
  rw [sum_gammaWeight_fin fun k => (j.1 + i ≤ k ∧ k < j.1 + 2 * i) ∨ (k + i ≤ j.1 ∧ j.1 < k + 2 * i)]
  have h : (range (3 * i - 1)).filter (fun k => (j.1 + i ≤ k ∧ k < j.1 + 2 * i) ∨
      (k + i ≤ j.1 ∧ j.1 < k + 2 * i)) = Ico (j.1 + i) (max (j.1 + i) (min (j.1 + 2 * i) (3 * i - 1))) ∪
        Ico (j.1 + 1 - 2 * i) (j.1 + 1 - i) := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    omega
  rw [h, sum_union (disjoint_left.2 fun k => by simp only [mem_Ico]; omega)]
  have h1 := sum_gammaWeight hi (j.1 + i) (max (j.1 + i) (min (j.1 + 2 * i) (3 * i - 1))) (by omega)
  have h2 := sum_gammaWeight hi (j.1 + 1 - 2 * i) (j.1 + 1 - i) (by omega)
  split_ifs at h1 h2 ⊢ <;> omega

/-- **Lemma 3**, the total weight. -/
theorem sum_vegaWeight (hi : 2 ≤ i) : ∑ v, vegaWeight i v = 27 * i - 16 := by
  have h : ∑ j : Fin (3 * i - 1), gammaWeight i j = 9 * i - 7 := by
    rw [Fin.sum_univ_eq_sum_range (gammaWeight i), range_eq_Ico]
    have := sum_gammaWeight hi 0 (3 * i - 1) (by omega)
    split_ifs at this <;> omega
  simp only [Fintype.sum_sum_type, vegaWeight, h, Fin.sum_univ_three, Fintype.sum_bool,
    Matrix.cons_val]
  omega

open Classical in
/-- **Lemma 3**, the weights of the neighbourhoods. -/
theorem le_sum_vegaWeight (hi : 2 ≤ i) (v : VegaVertex i) :
    9 * i - 5 ≤ ∑ w with (vega i).Adj v w, vegaWeight i w := by
  have hb := sum_block hi
  rw [sum_filter]
  rcases v with j | (s | s) | b
  · have h1 := sum_gamma_nbr hi j
    simp only [Fintype.sum_sum_type, vegaWeight, Fin.sum_univ_three, Fintype.sum_bool,
      Matrix.cons_val, h1, vega_gs, vega_gb, Sum.elim_inl, Sum.elim_inr, id]
    have hj := j.2
    rcases block_cases i j with ⟨h1, e1⟩ | ⟨h1, h2, e1⟩ | ⟨h1, h2, e1⟩ <;> simp [e1] <;>
      split_ifs <;> omega
  · simp only [Fintype.sum_sum_type, vegaWeight, Fin.sum_univ_three, Fintype.sum_bool,
      Matrix.cons_val, vega_sg, vega_aa, vega_au, vega_ab, Sum.elim_inl, id]
    have h1 := hb s
    fin_cases s <;> simp at h1 ⊢ <;> omega
  · simp only [Fintype.sum_sum_type, vegaWeight, Fin.sum_univ_three, Fintype.sum_bool,
      Matrix.cons_val, vega_sg, vega_uu, vega_ua, vega_ub, Sum.elim_inr, id]
    have h1 := hb s
    fin_cases s <;> simp at h1 ⊢ <;> omega
  · simp only [Fintype.sum_sum_type, vegaWeight, Fin.sum_univ_three, Fintype.sum_bool,
      Matrix.cons_val, vega_bg, vega_ba, vega_bu, vega_bb]
    cases b <;> simp <;> omega

/-- **Lemma 3**, the last claim. -/
theorem third_lt_ratio (hi : 2 ≤ i) : (1 : ℝ) / 3 < (9 * i - 5) / (27 * i - 16) := by
  have : (2 : ℝ) ≤ i := by exact_mod_cast hi
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- **Lemma 4** of the second text. -/
theorem card_le_of_catProd_hom {F T : Type*} [Fintype F] [Fintype T] {A : SimpleGraph F}
    {Q : SimpleGraph T} (hiso : ∀ p, ∃ q, A.Adj p q)
    (hcommon : ∀ p q, p ≠ q → ¬ A.Adj p q → ∃ s, A.Adj p s ∧ A.Adj q s)
    (htwin : ∀ p q, (∀ s, A.Adj p s ↔ A.Adj q s) → p = q) (hQ : Q.CliqueFree 3)
    (ψ : catProd A (completeGraph (Fin 3)) →g Q) : Fintype.card F ≤ Fintype.card T := by
  have hψ : ∀ {p q : F} {c d : Fin 3}, A.Adj p q → c ≠ d → Q.Adj (ψ (p, c)) (ψ (q, d)) :=
    fun h1 h2 => ψ.map_adj ⟨h1, h2⟩
  have key : ∀ p q, A.Adj p q ↔ Q.Adj (ψ (p, 0)) (ψ (q, 1)) := by
    refine fun p q => ⟨fun h => hψ h (by decide), fun h => ?_⟩
    by_contra hpq
    obtain ⟨s, h1, h2⟩ : ∃ s, A.Adj p s ∧ A.Adj q s := by
      rcases eq_or_ne p q with rfl | hne
      · obtain ⟨s, hs⟩ := hiso p
        exact ⟨s, hs, hs⟩
      · exact hcommon p q hne hpq
    classical
    exact hQ _ (is3Clique_triple_iff.2 ⟨h, hψ h1 (by decide : (0 : Fin 3) ≠ 2),
      hψ h2 (by decide : (1 : Fin 3) ≠ 2)⟩)
  refine Fintype.card_le_of_injective (fun p => ψ (p, 0)) fun p q h => htwin p q fun s => ?_
  rw [key, key]
  exact iff_of_eq (congrArg (Q.Adj · _) h)

theorem card_vegaVertex (hi : 2 ≤ i) : Fintype.card (VegaVertex i) = 3 * i + 7 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

end FoxWigdersonRemovalThresholds
