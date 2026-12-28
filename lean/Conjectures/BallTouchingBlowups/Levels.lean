import Conjectures.BallTouchingBlowups.Tree

/-!
# From one round to the next

* `Par.Valid.nu_eq`: the measure of a region as a sum over the rounds.
* `Par.Valid.nu_start_le`: the measure at the beginning of a round, estimate (6) of the written proof.
* `level`: all regions of round `i`.
-/

namespace BallTouchingBlowups

open Real
open scoped Classical

variable {V : Type*}

/-- The number of edges between a region and its front. -/
noncomputable def Region.edges (R : Region V) (G : SimpleGraph V) : ℝ :=
  ∑ v ∈ R.U, ((R.F.filter fun u => G.Adj v u).card : ℝ)

lemma Region.front_nonneg (R : Region V) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (j : ℕ) :
    0 ≤ R.front f j := Finset.sum_nonneg fun v _ => hf v

lemma Region.front_start_le (R : Region V) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (i j : ℕ) :
    (R.start i).front f j ≤ R.front f j :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) fun v _ _ => hf v

lemma Region.touch_card_le (R : Region V) (G : SimpleGraph V) :
    ((R.touch G).card : ℝ) ≤ R.edges G := by
  rw [Region.touch, card_eq_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h
  · obtain ⟨u, hu, huv⟩ := h
    exact_mod_cast Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, huv⟩⟩
  · exact Nat.cast_nonneg _

lemma lowDeg_nonneg (ε : ℝ) (d : V → ℕ) (U : Finset V) (τ : ℕ) : 0 ≤ lowDeg ε d U τ :=
  Finset.sum_nonneg fun v _ => by positivity

lemma lowDeg_mono (ε : ℝ) (d : V → ℕ) {U U' : Finset V} (hU : U ⊆ U') (τ : ℕ) :
    lowDeg ε d U τ ≤ lowDeg ε d U' τ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hU)
    fun v _ _ => by positivity

namespace Par.Valid

variable {P : Par V} {G : SimpleGraph V} (h : P.Valid G)
include h

/-- The measure as a sum over the rounds. -/
lemma nu_eq (i : ℕ) (R : Region V) : P.nu G i R =
    ∑ j ∈ Finset.Icc i P.s, P.lam i j *
      (P.D j * R.U.card / P.n + lowDeg P.ε P.d R.U (P.τ j) / P.n) + R.edges G / P.m +
    ∑ j ∈ Finset.Ioc i P.s, (P.lam i j * (R.front (fun v => P.d v) j / P.m) +
      4 * (1 / 4) ^ (j - i) * (R.front 1 j / P.m)) := by
  have hm := h.m_pos
  unfold Par.nu Par.wt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Region.edges,
    ← Finset.sum_div]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, lowDeg_eq, ← Finset.sum_div]
    simp only [Finset.sum_const, nsmul_eq_mul, Par.low]
    congr 2
    · ring
    · exact (Finset.sum_div _ _ _).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Region.front, Region.front]
    congr 1
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring

/-- The terms with the fronts are nonnegative. -/
lemma front_term_nonneg (i j : ℕ) (R : Region V) :
    0 ≤ P.lam i j * (R.front (fun v => P.d v) j / P.m) ∧
      0 ≤ 4 * (1 / 4 : ℝ) ^ (j - i) * (R.front 1 j / P.m) := by
  have hm := h.m_pos
  have := h.lam_pos i j
  have h1 := R.front_nonneg (f := fun v => (P.d v : ℝ)) (fun v => Nat.cast_nonneg _) j
  have h2 := R.front_nonneg (f := 1) (fun v => zero_le_one) j
  constructor <;> positivity

lemma size_term_nonneg (i j : ℕ) (R : Region V) : 0 ≤ P.lam i j *
    (P.D j * R.U.card / P.n + lowDeg P.ε P.d R.U (P.τ j) / P.n) := by
  have hn := h.n_pos
  have := h.lam_pos i j
  have := h.D_pos j
  have := lowDeg_nonneg P.ε P.d R.U (P.τ j)
  positivity

lemma edges_nonneg (R : Region V) : 0 ≤ R.edges G / P.m :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) h.m_pos.le

/-- The number of edges to the front is controlled by the measure. -/
lemma edges_le (i : ℕ) (R : Region V) : R.edges G ≤ P.nu G i R * P.m := by
  rw [← div_le_iff₀ h.m_pos, h.nu_eq]
  have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Icc i P.s) => h.size_term_nonneg i j R
  have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ioc i P.s) =>
    add_nonneg (h.front_term_nonneg i j R).1 (h.front_term_nonneg i j R).2
  linarith

/-- The size of the next front is controlled by the measure. -/
lemma front_le {i : ℕ} (hi : i < P.s) (R : Region V) :
    R.front 1 (i + 1) ≤ P.nu G i R * P.m := by
  rw [← div_le_iff₀ h.m_pos, h.nu_eq]
  have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Icc i P.s) => h.size_term_nonneg i j R
  have h2 : ∀ j ∈ Finset.Ioc i P.s, 0 ≤ P.lam i j * (R.front (fun v => P.d v) j / P.m) +
      4 * (1 / 4) ^ (j - i) * (R.front 1 j / P.m) := fun j _ =>
    add_nonneg (h.front_term_nonneg i j R).1 (h.front_term_nonneg i j R).2
  replace h2 := Finset.single_le_sum h2 (Finset.mem_Ioc.2 ⟨Nat.lt_succ_self i, hi⟩)
  have h3 := (h.front_term_nonneg i (i + 1) R).1
  have h4 := h.edges_nonneg R
  have e : 4 * (1 / 4 : ℝ) ^ (i + 1 - i) * (R.front 1 (i + 1) / P.m) =
      R.front 1 (i + 1) / P.m := by rw [Nat.add_sub_cancel_left]; ring
  simp only [Nat.succ_eq_add_one, e] at h2
  linarith

/-- The measure at the beginning of a round in terms of the sizes and the fronts. -/
lemma nu_start_le {i : ℕ} (hi : i < P.s) (R : Region V) : P.nu G (i + 1) (R.start i) ≤
    ∑ j ∈ Finset.Icc (i + 1) P.s, (P.lam (i + 1) j *
      (P.D j * R.U.card / P.n + lowDeg P.ε P.d R.U (P.τ j) / P.n) +
      (P.lam (i + 1) j * (R.front (fun v => P.d v) j / P.m) +
      4 * (1 / 4) ^ (j - (i + 1)) * (R.front 1 j / P.m))) := by
  have hm := h.m_pos
  have hn := h.n_pos
  have hsub : (R.start i).U ⊆ R.U := Finset.filter_subset _ _
  rw [h.nu_eq]
  refine (le_of_eq (add_assoc _ _ _)).trans
    (le_trans ?_ (le_of_eq Finset.sum_add_distrib.symm))
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
  · have := h.lam_pos (i + 1) j
    have := h.D_pos j
    have := lowDeg_mono P.ε P.d hsub (P.τ j)
    have : ((R.start i).U.card : ℝ) ≤ R.U.card := by exact_mod_cast Finset.card_le_card hsub
    gcongr
  · have hE : (R.start i).edges G ≤ R.front (fun v => P.d v) (i + 1) := by
      have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (R.start i).U) (t := (R.start i).F) G.Adj
      have h4 : ∑ v ∈ (R.start i).U, ((R.start i).F.filter fun u => G.Adj v u).card ≤
          ∑ u ∈ (R.start i).F, P.d u := by
        refine (le_of_eq h3).trans (Finset.sum_le_sum fun u _ => ?_)
        refine le_trans (Finset.card_le_card fun v hv => ?_) (h.deg u (R.start i).U)
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨h5, G.adj_symm h6⟩
      have h5 := Nat.cast_le (α := ℝ).2 h4
      push_cast at h5
      exact h5
    have e : Finset.Icc (i + 1) P.s = insert (i + 1) (Finset.Ioc (i + 1) P.s) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [e, Finset.sum_insert (by simp)]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
    · have h1 := (h.front_term_nonneg (i + 1) (i + 1) R).2
      rw [h.lam_self, one_mul]
      have := div_le_div_of_nonneg_right hE hm.le
      linarith
    · have := h.lam_pos (i + 1) j
      have h1 := R.front_start_le (f := fun v => (P.d v : ℝ)) (fun v => Nat.cast_nonneg _) i j
      have h2 := R.front_start_le (f := 1) (fun v => zero_le_one) i j
      gcongr

/-- Estimate (6) of the written proof. -/
lemma nu_start_le_mul {i : ℕ} (hi : i < P.s) (R : Region V) : P.nu G (i + 1) (R.start i) ≤
    4 * (P.D (i + 1) / P.D i) * P.nu G i R := by
  have hDi := h.D_pos i
  have hDi' := h.D_pos (i + 1)
  have e : Finset.Icc (i + 1) P.s = Finset.Ioc i P.s := Finset.Icc_add_one_left_eq_Ioc _ _
  refine (h.nu_start_le hi R).trans ?_
  rw [h.nu_eq i R, e]
  have hq : 1 ≤ P.D (i + 1) / P.D i :=
    (one_le_div hDi).2 (h.D_mono (Nat.le_succ i))
  have h1 : ∑ j ∈ Finset.Ioc i P.s, (P.lam i j *
      (P.D j * R.U.card / P.n + lowDeg P.ε P.d R.U (P.τ j) / P.n)) ≤
      ∑ j ∈ Finset.Icc i P.s, (P.lam i j *
      (P.D j * R.U.card / P.n + lowDeg P.ε P.d R.U (P.τ j) / P.n)) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.Ioc_subset_Icc_self
      fun j _ _ => h.size_term_nonneg i j R
  have h2 := h.edges_nonneg R
  have h3 : ∑ j ∈ Finset.Ioc i P.s, (P.lam (i + 1) j *
      (P.D j * R.U.card / P.n + lowDeg P.ε P.d R.U (P.τ j) / P.n) +
      (P.lam (i + 1) j * (R.front (fun v => P.d v) j / P.m) +
      4 * (1 / 4) ^ (j - (i + 1)) * (R.front 1 j / P.m))) ≤ 4 * (P.D (i + 1) / P.D i) *
      (∑ j ∈ Finset.Ioc i P.s, (P.lam i j *
        (P.D j * R.U.card / P.n + lowDeg P.ε P.d R.U (P.τ j) / P.n)) +
      ∑ j ∈ Finset.Ioc i P.s, (P.lam i j * (R.front (fun v => P.d v) j / P.m) +
        4 * (1 / 4) ^ (j - i) * (R.front 1 j / P.m))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hij := (Finset.mem_Ioc.1 hj).1
    have hDj := h.D_pos j
    have e1 : (1 / 4 : ℝ) ^ (j - i) = 1 / 4 * (1 / 4) ^ (j - (i + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have e2 : P.lam (i + 1) j = 4 * (P.D (i + 1) / P.D i) * P.lam i j := by
      unfold Par.lam; rw [e1]; field_simp
    have h4 := (h.front_term_nonneg i j R).2
    have h5 := mul_le_mul_of_nonneg_right hq h4
    have e3 : 4 * (1 / 4 : ℝ) ^ (j - (i + 1)) * (R.front 1 j / P.m) =
        4 * (4 * (1 / 4) ^ (j - i) * (R.front 1 j / P.m)) := by rw [e1]; ring
    rw [e2, e3]
    linarith
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

end Par.Valid

/-! ## Levels -/

/-- All regions of round `i`. The function `step` gives the new regions inside a region. -/
def level (step : ℕ → Region V → List (Region V) × Finset V × Finset V) (R₀ : Region V) :
    ℕ → List (Region V)
  | 0 => [R₀]
  | i + 1 => (level step R₀ i).flatMap fun R => (step i R).1

/-- A sum over the regions of the next round. -/
lemma sum_level_succ (step : ℕ → Region V → List (Region V) × Finset V × Finset V) (R₀ : Region V)
    (i : ℕ) (f : Region V → ℝ) : ((level step R₀ (i + 1)).map f).sum =
      ((level step R₀ i).map fun R => ((step i R).1.map f).sum).sum := by
  rw [level]
  generalize level step R₀ i = l
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- Sums over disjoint regions. -/
lemma sum_disjoint_le {L : List (Region V)} (hL : L.Pairwise fun Q Q' => Disjoint Q.U Q'.U)
    {W : Finset V} (hW : ∀ Q ∈ L, Q.U ⊆ W) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    (L.map fun Q => ∑ v ∈ Q.U, f v).sum ≤ ∑ v ∈ W, f v := by
  induction L generalizing W with
  | nil => simpa using Finset.sum_nonneg fun v _ => hf v
  | cons Q L ih =>
    rw [List.pairwise_cons] at hL
    have hQ := hW Q (by simp)
    have h1 := ih hL.2 (W := W \ Q.U) fun Q' hQ' => Finset.subset_sdiff.2
      ⟨hW Q' (by simp [hQ']), (hL.1 Q' hQ').symm⟩
    rw [List.map_cons, List.sum_cons]
    linarith [Finset.sum_sdiff (f := f) hQ]

end BallTouchingBlowups
