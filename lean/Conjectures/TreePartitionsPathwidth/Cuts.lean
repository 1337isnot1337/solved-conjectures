import Conjectures.TreePartitionsPathwidth.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Cutting a path-decomposition in few places

A path-decomposition is given by an interval `[lo v, hi v]` for every vertex `v`.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical

/-- The numbers `t₀ = 1`, `t₁ = 2`, `t₂ = 4`, `t₃ = 8` and `t_{s+1} = 2 ^ (t_s / 2)` for `s ≥ 3`. -/
def t : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | s + 4 => 2 ^ (t (s + 3) / 2)

lemma t_succ {s : ℕ} (hs : 3 ≤ s) : t (s + 1) = 2 ^ (t s / 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rfl

lemma two_mul_le_two_pow {n : ℕ} (hn : 4 ≤ n) : 4 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma t_prop (s : ℕ) : 8 ≤ t (s + 3) ∧ Even (t (s + 3)) ∧ 2 ^ (s + 3) ≤ t (s + 3) := by
  induction s with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ s ih =>
    obtain ⟨h1, ⟨a, ha⟩, h3⟩ := ih
    rw [show s + 1 + 3 = s + 3 + 1 by ring, t_succ (by omega), ha, ← two_mul,
      Nat.mul_div_cancel_left _ (by norm_num)]
    have h4 := two_mul_le_two_pow (n := a) (by omega)
    refine ⟨by omega, ?_, by rw [pow_succ]; omega⟩
    exact (Nat.even_pow.2 ⟨even_two, by omega⟩)

lemma t_sq {s : ℕ} (hs : 3 ≤ s) : 2 ^ t s = t (s + 1) * t (s + 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨-, ⟨a, ha⟩, -⟩ := t_prop s
  rw [t_succ hs, ← pow_add]
  congr 1
  omega

lemma t_pos (s : ℕ) : 0 < t s := by
  rcases Nat.lt_or_ge s 3 with h | h
  · interval_cases s <;> decide
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := (t_prop s).1
    omega

lemma le_t (s : ℕ) : 2 ^ s ≤ t s := by
  rcases Nat.lt_or_ge s 3 with h | h
  · interval_cases s <;> decide
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact (t_prop s).2.2

/-- A bound for the number of cuts that `exists_side` makes for the sets `W s` with `s < b`. -/
lemma sum_cuts_le (d b : ℕ) :
    ∑ s ∈ range b, 4 * d * t (s + 1) / 2 ^ t s ≤ 11 * d := by
  have h3 : ∀ c, (∑ s ∈ range (c + 3), 4 * d * t (s + 1) / 2 ^ t s : ℕ) + (d : ℝ) / 2 ^ c
      ≤ 11 * (d : ℝ) := by
    intro c
    induction c with
    | zero =>
      have h1 : 4 * d * t 1 / 2 ^ t 0 = 4 * d := by
        rw [show t 1 = 2 from rfl, show t 0 = 1 from rfl]; omega
      have h2 : 4 * d * t 2 / 2 ^ t 1 = 4 * d := by
        rw [show t 2 = 4 from rfl, show t 1 = 2 from rfl]; omega
      have h3 : 4 * d * t 3 / 2 ^ t 2 = 2 * d := by
        rw [show t 3 = 8 from rfl, show t 2 = 4 from rfl]; omega
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, h1, h2, h3]
      push_cast
      simp only [pow_zero, div_one]
      linarith
    | succ c ih =>
      rw [show c + 1 + 3 = c + 3 + 1 by ring, sum_range_succ, Nat.cast_add]
      have h4 : ((4 * d * t (c + 3 + 1) / 2 ^ t (c + 3) : ℕ) : ℝ) ≤ (d : ℝ) / 2 ^ (c + 1) := by
        refine le_trans Nat.cast_div_le ?_
        rw [t_sq (by omega)]
        have h5 : (0 : ℝ) < t (c + 3 + 1) := by exact_mod_cast t_pos _
        have h6 : (2 : ℝ) ^ (c + 3 + 1) ≤ t (c + 3 + 1) := by exact_mod_cast le_t _
        push_cast
        rw [mul_div_mul_right _ _ h5.ne', div_le_div_iff₀ h5 (by positivity)]
        have h7 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        have h8 : (2 : ℝ) ^ (c + 3 + 1) = 2 ^ (c + 1) * 8 := by ring
        have h9 : (0 : ℝ) ≤ 2 ^ (c + 1) := by positivity
        nlinarith
      have h5 : (d : ℝ) / 2 ^ c = d / 2 ^ (c + 1) + d / 2 ^ (c + 1) := by
        field_simp; ring
      linarith
  have h4 := h3 b
  have h5 : (0 : ℝ) ≤ (d : ℝ) / 2 ^ b := by positivity
  have h6 : (∑ s ∈ range (b + 3), 4 * d * t (s + 1) / 2 ^ t s : ℕ) ≤ 11 * d := by
    have : ((∑ s ∈ range (b + 3), 4 * d * t (s + 1) / 2 ^ t s : ℕ) : ℝ) ≤ ((11 * d : ℕ) : ℝ) := by
      push_cast at h4 ⊢; linarith
    exact_mod_cast this
  exact (sum_le_sum_of_subset (range_mono (by omega))).trans h6

section Cuts

variable {V : Type*} (lo hi : V → ℕ)

lemma exists_cuts_aux (h : ∀ v, lo v ≤ hi v) (S : Finset V) (c q : ℕ) :
    ∀ n p, q - p ≤ n → p < q → ∃ Y : Finset ℕ, (∀ y ∈ Y, p < y ∧ y < q) ∧
      Y.card * (c + 1) ≤ (S.filter fun v => p < lo v ∧ hi v < q).card ∧
      ∀ x y, p ≤ x → y ≤ q → (∀ z ∈ Y, ¬ (x < z ∧ z < y)) →
        (S.filter fun v => x < lo v ∧ hi v < y).card ≤ c := by
  intro n
  induction n with
  | zero => intro p h1 h2; omega
  | succ n ih =>
    intro p hn hpq
    let P : ℕ → Prop := fun x => (S.filter fun v => p < lo v ∧ hi v < x).card ≤ c
    have h0 : P (p + 1) := by
      have : (S.filter fun v => p < lo v ∧ hi v < p + 1) = ∅ :=
        filter_eq_empty_iff.2 fun v _ hv => by have := h v; omega
      simp only [P, this, card_empty, zero_le]
    let x₁ := Nat.findGreatest P q
    have hx₁ : P x₁ := Nat.findGreatest_spec (m := p + 1) hpq h0
    have hx₁' : p + 1 ≤ x₁ := Nat.le_findGreatest hpq h0
    have hx₁q : x₁ ≤ q := Nat.findGreatest_le q
    have hsub : ∀ x y, p ≤ x → y ≤ x₁ →
        (S.filter fun v => x < lo v ∧ hi v < y).card ≤ c := fun x y hx hy =>
      (card_le_card fun v hv => by simp only [mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩).trans hx₁
    rcases hx₁q.eq_or_lt with he | hlt
    · exact ⟨∅, by simp, by simp, fun x y hx hy _ => hsub x y hx (by omega)⟩
    · obtain ⟨Y, h1, h2, h3⟩ := ih x₁ (by omega) hlt
      have h4 : ¬ P (x₁ + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt
      refine ⟨insert x₁ Y, ?_, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact ⟨by omega, hlt⟩
        · have := h1 y hy; omega
      · refine (Nat.mul_le_mul_right _ (card_insert_le _ _)).trans ?_
        rw [Nat.add_mul, one_mul]
        simp only [P, not_le] at h4
        refine (Nat.add_le_add h2 h4).trans ?_
        rw [← card_union_of_disjoint]
        · refine card_le_card fun v hv => ?_
          simp only [mem_union, mem_filter] at hv ⊢
          have := h v
          rcases hv with hv | hv <;> exact ⟨hv.1, by omega⟩
        · rw [disjoint_left]
          intro v hv hv'
          simp only [mem_filter] at hv hv'
          have := h v
          omega
      · intro x y hx hy hY
        by_cases hx' : x₁ ≤ x
        · exact h3 x y hx' hy fun z hz => hY z (mem_insert_of_mem hz)
        · refine hsub x y hx ?_
          have := hY x₁ (mem_insert_self _ _)
          omega

/-- **Lemma 4.** A set of vertices can be cut by fewer than `N` positions so that at most an `N`-th
part of it lies strictly between consecutive cuts. -/
lemma exists_cuts (h : ∀ v, lo v ≤ hi v) (S : Finset V) {N p q : ℕ} (hN : 0 < N) (hpq : p < q) :
    ∃ Y : Finset ℕ, (∀ y ∈ Y, p < y ∧ y < q) ∧ Y.card < N ∧
      ∀ x y, p ≤ x → y ≤ q → (∀ z ∈ Y, ¬ (x < z ∧ z < y)) →
        N * (S.filter fun v => x < lo v ∧ hi v < y).card ≤ S.card := by
  obtain ⟨Y, h1, h2, h3⟩ := exists_cuts_aux lo hi h S (S.card / N) q (q - p) p le_rfl hpq
  refine ⟨Y, h1, ?_, fun x y hx hy hY => ?_⟩
  · have h4 : S.card < N * (S.card / N + 1) := Nat.lt_mul_div_succ _ hN
    exact Nat.lt_of_mul_lt_mul_right ((h2.trans (card_filter_le _ _)).trans_lt h4)
  · exact (Nat.mul_le_mul_left _ (h3 x y hx hy hY)).trans (Nat.mul_div_le _ _)

/-- `Ξ` separates the positions with `a i < τ` from the others. -/
def Separates (a : ℕ → ℕ) (p q τ : ℕ) (Ξ : Finset ℕ) : Prop :=
  (∀ z ∈ Ξ, p < z ∧ z < q) ∧ Ξ.card ≤ 1 ∧
    ∀ x y, p ≤ x → y ≤ q → (∀ z ∈ Ξ, ¬ (x < z ∧ z < y)) →
      (∀ i, x < i → i < y → a i < τ) ∨ ∀ i, x < i → i < y → τ ≤ a i

lemma exists_separates_anti {a : ℕ → ℕ} {p q : ℕ}
    (ha : ∀ i j, p < i → i ≤ j → j < q → a j ≤ a i) (τ : ℕ) : ∃ Ξ, Separates a p q τ Ξ := by
  by_cases hex : ∃ i, p < i ∧ i < q ∧ a i < τ
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    have hmin : ∀ i, i < Nat.find hex → ¬ (p < i ∧ i < q ∧ a i < τ) := fun i => Nat.find_min hex
    generalize Nat.find hex = ξ at *
    refine ⟨{ξ}, by simpa using ⟨h1, h2⟩, by simp, fun x y hx hy hz => ?_⟩
    have hz := hz ξ (mem_singleton_self _)
    by_cases hxξ : ξ ≤ x
    · exact Or.inl fun i hi hi' => (ha ξ i h1 (by omega) (by omega)).trans_lt h3
    · refine Or.inr fun i hi hi' => ?_
      by_contra hc
      exact hmin i (by omega) ⟨by omega, by omega, by omega⟩
  · push Not at hex
    exact ⟨∅, by simp, by simp, fun x y hx hy _ => Or.inr fun i h1 h2 => hex i (by omega) (by omega)⟩

lemma exists_separates_mono {a : ℕ → ℕ} {p q : ℕ}
    (ha : ∀ i j, p < i → i ≤ j → j < q → a i ≤ a j) (τ : ℕ) : ∃ Ξ, Separates a p q τ Ξ := by
  by_cases hex : ∃ i, p < i ∧ i < q ∧ τ ≤ a i
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    have hmin : ∀ i, i < Nat.find hex → ¬ (p < i ∧ i < q ∧ τ ≤ a i) := fun i => Nat.find_min hex
    generalize Nat.find hex = ξ at *
    by_cases hp : ξ = p + 1
    · exact ⟨∅, by simp, by simp, fun x y hx hy _ => Or.inr fun i h4 h5 =>
        h3.trans (ha ξ i h1 (by omega) (by omega))⟩
    refine ⟨{ξ - 1}, by simp; omega, by simp, fun x y hx hy hz => ?_⟩
    have hz := hz (ξ - 1) (mem_singleton_self _)
    by_cases hxξ : ξ - 1 ≤ x
    · exact Or.inr fun i hi hi' => h3.trans (ha ξ i h1 (by omega) (by omega))
    · refine Or.inl fun i hi hi' => ?_
      by_contra hc
      exact hmin i (by omega) ⟨by omega, by omega, by omega⟩
  · push Not at hex
    exact ⟨∅, by simp, by simp, fun x y hx hy _ => Or.inl fun i h1 h2 => hex i (by omega) (by omega)⟩

/-- The vertices of `U` in the bag `i`. -/
noncomputable def bag (U : Finset V) (i : ℕ) : Finset V := U.filter fun v => lo v ≤ i ∧ i ≤ hi v

variable {lo hi}

lemma mem_bag {U : Finset V} {i : ℕ} {v : V} :
    v ∈ bag lo hi U i ↔ v ∈ U ∧ lo v ≤ i ∧ i ≤ hi v := by simp [bag]

variable [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The set of all vertices with a neighbour in `A`. -/
noncomputable def nb (G : SimpleGraph V) (A : Finset V) : Finset V := univ.filter fun v => ∃ u ∈ A, G.Adj u v

omit lo hi in
lemma mem_nb {A : Finset V} {v : V} : v ∈ nb G A ↔ ∃ u ∈ A, G.Adj u v := by simp [nb]

omit lo hi in
lemma card_nb_le (hdeg : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ d) (A : Finset V) :
    (nb G A).card ≤ d * A.card := by
  have : nb G A = A.biUnion fun u => univ.filter fun v => G.Adj u v := by
    ext v; simp [mem_nb]
  rw [this, mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun u _ => hdeg u

/-- The cuts for one end of the path-decomposition. Here `T` is the set of vertices in the bag at this
end, and `S` is a set of vertices that are in neither end. Between two cuts, either no bag meets `T`, or
all bags contain at least `τ` vertices of `T` and few vertices of `S` have a neighbour in `T`, or all
bags contain at least `t b` vertices of `T`. -/
lemma exists_side (h : ∀ v, lo v ≤ hi v) (hadj : ∀ u v, G.Adj u v → lo u ≤ hi v)
    (hdeg : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ d) (hd : 0 < d) {p q : ℕ} (hpq : p < q)
    (b : ℕ) (T S : Finset V) (hS : ∀ v ∈ S, p < lo v ∧ hi v < q)
    (hchain : ∀ i j, p < i → i < q → p < j → j < q →
      bag lo hi T i ⊆ bag lo hi T j ∨ bag lo hi T j ⊆ bag lo hi T i)
    (hsep : ∀ τ, ∃ Ξ, Separates (fun i => (bag lo hi T i).card) p q τ Ξ) :
    ∃ Y : Finset ℕ, (∀ z ∈ Y, p < z ∧ z < q) ∧ Y.card ≤ b + 1 + 11 * d ∧
      ∀ x y, p ≤ x → y ≤ q → (∀ z ∈ Y, ¬ (x < z ∧ z < y)) →
        ((∀ i, x < i → i < y → bag lo hi T i = ∅) ∧
          ((S ∩ nb G T).filter fun v => x < lo v ∧ hi v < y).card = 0) ∨
        (∃ τ, 1 ≤ τ ∧ (∀ i, x < i → i < y → τ ≤ (bag lo hi T i).card) ∧
          4 * ((S ∩ nb G T).filter fun v => x < lo v ∧ hi v < y).card < 2 ^ τ) ∨
        ∀ i, x < i → i < y → t b ≤ (bag lo hi T i).card := by
  choose Ξ hΞ using hsep
  -- a common position of adjacent vertices
  have hcom : ∀ u v, G.Adj u v → u ∈ T → v ∈ S →
      ∃ i, lo v ≤ i ∧ i ≤ hi v ∧ u ∈ bag lo hi T i := by
    intro u v huv hu _
    have h1 := hadj u v huv
    have h2 := hadj v u huv.symm
    have h3 := h u
    have h4 := h v
    exact ⟨max (lo u) (lo v), by omega, by omega, mem_bag.2 ⟨hu, by omega, by omega⟩⟩
  let W : ℕ → Finset V := fun s => (S ∩ nb G T).filter fun v =>
    ∀ i, lo v ≤ i → i ≤ hi v → (bag lo hi T i).card < t (s + 1)
  have hW : ∀ s, (W s).card < d * t (s + 1) := by
    intro s
    let I := (Ioo p q).filter fun i => (bag lo hi T i).card < t (s + 1)
    rcases I.eq_empty_or_nonempty with hI | hI
    · have : W s = ∅ := by
        rw [filter_eq_empty_iff]
        intro v hv hv'
        have h1 := hS v (mem_inter.1 hv).1
        have h2 := h v
        have : lo v ∈ I := mem_filter.2 ⟨by rw [mem_Ioo]; omega, hv' _ le_rfl h2⟩
        rw [hI] at this
        simp at this
      rw [this, card_empty]
      exact Nat.mul_pos hd (t_pos _)
    · obtain ⟨j, hj, hmax⟩ := exists_max_image I (fun i => (bag lo hi T i).card) hI
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      rw [mem_Ioo] at hj1
      have hsub : W s ⊆ nb G (bag lo hi T j) := by
        intro v hv
        obtain ⟨hv, hv'⟩ := mem_filter.1 hv
        obtain ⟨hvS, hvT⟩ := mem_inter.1 hv
        obtain ⟨u, hu, huv⟩ := mem_nb.1 hvT
        obtain ⟨i, hi1, hi2, hui⟩ := hcom u v huv hu hvS
        have hvb := hS v hvS
        have hiI : i ∈ I := mem_filter.2 ⟨by rw [mem_Ioo]; omega, hv' i hi1 hi2⟩
        refine mem_nb.2 ⟨u, ?_, huv⟩
        rcases hchain i j (by omega) (by omega) hj1.1 hj1.2 with hc | hc
        · exact hc hui
        · rwa [eq_of_subset_of_card_le hc (hmax i hiI)]
      refine ((card_le_card hsub).trans (card_nb_le hdeg _)).trans_lt ?_
      exact Nat.mul_lt_mul_of_pos_left hj2 hd
  choose C hC1 hC2 hC3 using fun s => exists_cuts lo hi h (W s)
    (N := 4 * d * t (s + 1) / 2 ^ t s + 1) (Nat.succ_pos _) hpq
  refine ⟨((range (b + 1)).biUnion fun s => Ξ (t s)) ∪ (range b).biUnion C, ?_, ?_, ?_⟩
  · intro z hz
    simp only [mem_union, mem_biUnion] at hz
    rcases hz with ⟨s, -, hz⟩ | ⟨s, -, hz⟩
    · exact (hΞ _).1 z hz
    · exact hC1 s z hz
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (card_biUnion_le_card_mul _ _ 1 fun s _ => (hΞ _).2.1).trans ?_
      simp
    · refine card_biUnion_le.trans (le_trans (sum_le_sum fun s _ => ?_) (sum_cuts_le d b))
      exact Nat.lt_succ_iff.1 (hC2 s)
  · intro x y hx hy hz
    have hz1 : ∀ s ≤ b, (∀ i, x < i → i < y → (bag lo hi T i).card < t s) ∨
        ∀ i, x < i → i < y → t s ≤ (bag lo hi T i).card := fun s hs =>
      (hΞ (t s)).2.2 x y hx hy fun z hz' => hz z (mem_union_left _
        (mem_biUnion.2 ⟨s, by rw [mem_range]; omega, hz'⟩))
    have key : ∀ s ≤ b, (∀ i, x < i → i < y → (bag lo hi T i).card < t s) → 
        ((∀ i, x < i → i < y → bag lo hi T i = ∅) ∧
          ((S ∩ nb G T).filter fun v => x < lo v ∧ hi v < y).card = 0) ∨
        (∃ τ, 1 ≤ τ ∧ (∀ i, x < i → i < y → τ ≤ (bag lo hi T i).card) ∧
          4 * ((S ∩ nb G T).filter fun v => x < lo v ∧ hi v < y).card < 2 ^ τ) := by
      intro s
      induction s with
      | zero =>
        intro _ h0
        have h1 : ∀ i, x < i → i < y → bag lo hi T i = ∅ := fun i h1 h2 => by
          have := h0 i h1 h2
          rw [show t 0 = 1 from rfl, Nat.lt_one_iff] at this
          exact card_eq_zero.1 this
        refine Or.inl ⟨h1, card_eq_zero.2 (filter_eq_empty_iff.2 ?_)⟩
        intro v hv hv'
        obtain ⟨hvS, hvT⟩ := mem_inter.1 hv
        obtain ⟨u, hu, huv⟩ := mem_nb.1 hvT
        obtain ⟨i, hi1, hi2, hui⟩ := hcom u v huv hu hvS
        rw [h1 i (by omega) (by omega)] at hui
        simp at hui
      | succ s ih =>
        intro hsb hs
        rcases hz1 s (by omega) with h1 | h1
        · exact ih (by omega) h1
        · refine Or.inr ⟨t s, t_pos s, h1, ?_⟩
          have h2 := hC3 s x y hx hy fun z hz' => hz z (mem_union_right _
            (mem_biUnion.2 ⟨s, by rw [mem_range]; omega, hz'⟩))
          have h3 : ((S ∩ nb G T).filter fun v => x < lo v ∧ hi v < y) ⊆
              (W s).filter fun v => x < lo v ∧ hi v < y := by
            intro v hv
            obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
            exact mem_filter.2 ⟨mem_filter.2 ⟨hv1, fun i hi1 hi2 =>
              hs i (by omega) (by omega)⟩, hv2⟩
          have h4 := card_le_card h3
          generalize ((S ∩ nb G T).filter fun v => x < lo v ∧ hi v < y).card = c at h4 ⊢
          generalize ((W s).filter fun v => x < lo v ∧ hi v < y).card = c' at h4 h2
          have h5 := hW s
          have h6 := Nat.lt_mul_div_succ (4 * d * t (s + 1)) (Nat.two_pow_pos (t s))
          generalize 4 * d * t (s + 1) / 2 ^ t s + 1 = N at h2 h6
          have h7 : N * (4 * c') < N * 2 ^ t s := by nlinarith
          have := Nat.lt_of_mul_lt_mul_left h7
          omega
    rcases hz1 b le_rfl with h1 | h1
    · exact (key b le_rfl h1).imp id Or.inl
    · exact Or.inr (Or.inr h1)

end Cuts

end TreePartitionsPathwidth
