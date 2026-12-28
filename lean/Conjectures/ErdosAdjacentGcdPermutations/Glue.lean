import Conjectures.ErdosAdjacentGcdPermutations.Scale

/-!
# Changing a partition and passing to the limit

Two operations used in Appendix B.4: replacing the blocks in a union of whole blocks by those of
another partition, and the limit of a sequence of partitions that changes only at higher and higher
labels.
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology

namespace Part

/-- The two partitions have the same data at `n`. -/
def Same (P Q : Part) (n : ℕ) : Prop := P.nxt n = Q.nxt n ∧ P.lab n = Q.lab n ∧ P.rk n = Q.rk n

lemma Same.trans {P Q R : Part} {n : ℕ} (h : P.Same Q n) (h' : Q.Same R n) : P.Same R n :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

open Classical in
/-- Use the blocks of `Q` on `E` and those of `P` elsewhere. -/
noncomputable def glue (P Q : Part) (E : ℕ → Prop) (h0 : ¬ E 0)
    (hP : ∀ n, P.nxt n ≠ 0 → (E (P.nxt n) ↔ E n)) (hQ : ∀ n, Q.nxt n ≠ 0 → (E (Q.nxt n) ↔ E n)) :
    Part where
  nxt n := if E n then Q.nxt n else P.nxt n
  lab n := if E n then Q.lab n else P.lab n
  rk n := if E n then Q.rk n else P.rk n
  zero := by rw [ite_eq_right h0, P.zero]
  inj m n h1 h2 := by
    by_cases hm : E m <;> by_cases hn : E n
    · rw [ite_eq_left hm] at h1 h2
      rw [ite_eq_left hn] at h2
      exact Q.inj m n h1 h2
    · rw [ite_eq_left hm] at h1 h2
      rw [ite_eq_right hn] at h2
      exact absurd ((hP n (h2 ▸ h1)).1 (h2 ▸ (hQ m h1).2 hm)) hn
    · rw [ite_eq_right hm] at h1 h2
      rw [ite_eq_left hn] at h2
      exact absurd ((hP m h1).1 (h2.symm ▸ (hQ n (h2 ▸ h1)).2 hn)) hm
    · rw [ite_eq_right hm] at h1 h2
      rw [ite_eq_right hn] at h2
      exact P.inj m n h1 h2
  rk_nxt n h := by
    by_cases hn : E n
    · rw [ite_eq_left hn] at h
      rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left ((hQ n h).2 hn), Q.rk_nxt n h]
    · rw [ite_eq_right hn] at h
      rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right (fun h' => hn ((hP n h).1 h')),
        P.rk_nxt n h]
  lab_nxt n h := by
    by_cases hn : E n
    · rw [ite_eq_left hn] at h
      rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left ((hQ n h).2 hn), Q.lab_nxt n h]
    · rw [ite_eq_right hn] at h
      rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right (fun h' => hn ((hP n h).1 h')),
        P.lab_nxt n h]
  gcd_ge n h0 h := by
    by_cases hn : E n
    · rw [ite_eq_left hn] at h
      rw [ite_eq_left hn, ite_eq_left hn]
      exact Q.gcd_ge n h0 h
    · rw [ite_eq_right hn] at h
      rw [ite_eq_right hn, ite_eq_right hn]
      exact P.gcd_ge n h0 h
  lab_le n h0 := by
    by_cases hn : E n
    · rw [ite_eq_left hn]
      exact Q.lab_le n h0
    · rw [ite_eq_right hn]
      exact P.lab_le n h0
  fin u := by
    refine ((P.fin u).union (Q.fin u)).subset fun n hn => ?_
    obtain ⟨h0, h1⟩ := hn
    by_cases hn : E n
    · rw [ite_eq_left hn] at h1
      exact Or.inr ⟨h0, h1⟩
    · rw [ite_eq_right hn] at h1
      exact Or.inl ⟨h0, h1⟩

/-- Costs only depend on the data at the entries counted. -/
lemma cst_congr {P Q : Part} {E : ℕ → Prop}
    (h : ∀ n, 0 < n → E n → P.nxt n = Q.nxt n ∧ P.lab n = Q.lab n) (u : ℕ) :
    P.cst E u = Q.cst E u := by
  classical
  unfold cst
  refine Finset.sum_congr ?_ fun n hn => ?_
  · ext n
    simp only [mem_filter, mem_low]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨⟨h0, (h n h0 h2).2 ▸ h1⟩, h2⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨⟨h0, (h n h0 h2).2.symm ▸ h1⟩, h2⟩
  · simp only [mem_filter, mem_low] at hn
    simp only [w, (h n hn.1.1 hn.2).1]

lemma cst_add_not (P : Part) (E : ℕ → Prop) (u : ℕ) :
    P.cst E u + P.cst (fun n => ¬ E n) u = P.H u := by
  classical
  unfold cst H
  convert Finset.sum_filter_add_sum_filter_not (P.low u) E P.w

lemma cst_mono (P : Part) {E F : ℕ → Prop} (h : ∀ n, E n → F n) (u : ℕ) :
    P.cst E u ≤ P.cst F u := by
  classical
  unfold cst
  refine Finset.sum_le_sum_of_subset fun n hn => ?_
  rw [mem_filter] at hn ⊢
  exact ⟨hn.1, h n hn.2⟩

section

variable {P Q : Part} {E : ℕ → Prop} {h0 : ¬ E 0}
  {hP : ∀ n, P.nxt n ≠ 0 → (E (P.nxt n) ↔ E n)} {hQ : ∀ n, Q.nxt n ≠ 0 → (E (Q.nxt n) ↔ E n)}

lemma glue_on {n : ℕ} (hn : E n) : (glue P Q E h0 hP hQ).Same Q n :=
  ⟨ite_eq_left hn, ite_eq_left hn, ite_eq_left hn⟩

lemma glue_off {n : ℕ} (hn : ¬ E n) : (glue P Q E h0 hP hQ).Same P n :=
  ⟨ite_eq_right hn, ite_eq_right hn, ite_eq_right hn⟩

lemma glue_H (u : ℕ) : (glue P Q E h0 hP hQ).H u + P.cst E u = P.H u + Q.cst E u := by
  have h1 := cst_add_not (glue P Q E h0 hP hQ) E u
  have h2 := cst_add_not P E u
  rw [cst_congr (Q := Q) (fun n _ hn => ⟨(glue_on hn).1, (glue_on hn).2.1⟩) u,
    cst_congr (Q := P) (fun n _ hn => ⟨(glue_off hn).1, (glue_off hn).2.1⟩) u] at h1
  omega

end

/-! ### Limits -/

/-- A sequence of partitions in which step `k` only changes numbers whose old and new labels are at
least `T (k + 1)`. -/
structure Chain (P : ℕ → Part) (T : ℕ → ℕ) : Prop where
  mono : StrictMono T
  step : ∀ k n, 0 < n → (P k).Same (P (k + 1)) n ∨
    (T (k + 1) ≤ (P k).lab n ∧ T (k + 1) ≤ (P (k + 1)).lab n)

variable {P : ℕ → Part} {T : ℕ → ℕ}

/-- From step `k` on, labels below `T (k + 1)` are frozen. -/
lemma Chain.frozen (h : Chain P T) {u k : ℕ} (hu : u < T (k + 1)) {n : ℕ} (hn : 0 < n) :
    ∀ l, k ≤ l → (P k).Same (P l) n ∨ (u < (P k).lab n ∧ u < (P l).lab n) := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => exact Or.inl ⟨rfl, rfl, rfl⟩
  | succ l hl ih =>
    have hT : u < T (l + 1) := hu.trans_le (h.mono.monotone (by omega))
    rcases ih with ih | ih <;> rcases h.step l n hn with h1 | h1
    · exact Or.inl (ih.trans h1)
    · exact Or.inr ⟨by rw [ih.2.1]; omega, by omega⟩
    · exact Or.inr ⟨ih.1, h1.2.1 ▸ ih.2⟩
    · exact Or.inr ⟨ih.1, by omega⟩

/-- The data at `n` are frozen from step `n` on. -/
lemma Chain.stable (h : Chain P T) {n : ℕ} (hn : 0 < n) {l : ℕ} (hl : n ≤ l) :
    (P n).Same (P l) n := by
  have h1 := h.mono.id_le (n + 1)
  rcases h.frozen (u := n) (by simp only [id] at h1; omega) hn l hl with h2 | h2
  · exact h2
  · have := (P n).lab_le n hn
    omega

/-- The limiting partition. -/
noncomputable def Chain.lim (h : Chain P T) : Part := by
  have hz : ∀ k, (P k).nxt 0 = 0 := fun k => (P k).zero
  have hpos : ∀ n, (P n).nxt n ≠ 0 → 0 < n := fun n hn =>
    Nat.pos_of_ne_zero fun h0 => hn (by rw [h0, hz])
  -- read the data of `n` and of its successor at a common step
  have hs : ∀ n, 0 < n → ∀ l, n ≤ l → (P n).Same (P l) n := fun n hn l hl => h.stable hn hl
  exact
  { nxt := fun n => (P n).nxt n
    lab := fun n => (P n).lab n
    rk := fun n => (P n).rk n
    zero := hz 0
    inj := by
      intro m n h1 h2
      have hm := hs m (hpos m h1) (max m n) (le_max_left _ _)
      have hn := hs n (hpos n (h2 ▸ h1)) (max m n) (le_max_right _ _)
      rw [hm.1] at h1 h2
      rw [hn.1] at h2
      exact (P (max m n)).inj m n h1 h2
    rk_nxt := by
      intro n h1
      have hn := hs n (hpos n h1) (max n ((P n).nxt n)) (le_max_left _ _)
      have hm := hs ((P n).nxt n) (by omega) (max n ((P n).nxt n)) (le_max_right _ _)
      rw [hm.2.2, hn.2.2]
      generalize max n ((P n).nxt n) = l at *
      rw [hn.1] at h1 ⊢
      exact (P l).rk_nxt n h1
    lab_nxt := by
      intro n h1
      have hn := hs n (hpos n h1) (max n ((P n).nxt n)) (le_max_left _ _)
      have hm := hs ((P n).nxt n) (by omega) (max n ((P n).nxt n)) (le_max_right _ _)
      rw [hm.2.1, hn.2.1]
      generalize max n ((P n).nxt n) = l at *
      rw [hn.1] at h1 ⊢
      exact (P l).lab_nxt n h1
    gcd_ge := fun n => (P n).gcd_ge n
    lab_le := fun n => (P n).lab_le n
    fin := by
      intro u
      have h1 := h.mono.id_le (u + 1)
      refine ((P u).fin u).subset fun n hn => ?_
      obtain ⟨h2, h3⟩ := hn
      refine ⟨h2, ?_⟩
      have h4 := hs n h2 (max n u) (le_max_left _ _)
      rcases h.frozen (u := u) (k := u) (by simp only [id] at h1; omega) h2 (max n u)
        (le_max_right _ _) with h5 | h5
      · rw [h5.2.1, ← h4.2.1]
        exact h3
      · rw [← h4.2.1] at h5
        omega }

/-- The cost of the limit through `u` is the cost at any step after which labels up to `u` are
frozen. -/
lemma Chain.lim_H (h : Chain P T) {u k : ℕ} (hu : u < T (k + 1)) : h.lim.H u = (P k).H u := by
  have key : ∀ n, 0 < n → ((P k).nxt n = h.lim.nxt n ∧ (P k).lab n = h.lim.lab n) ∨
      (u < (P k).lab n ∧ u < h.lim.lab n) := by
    intro n hn
    have h4 := h.stable hn (le_max_left n k)
    rcases h.frozen hu hn (max n k) (le_max_right _ _) with h5 | h5
    · exact Or.inl ⟨h5.1.trans h4.1.symm, h5.2.1.trans h4.2.1.symm⟩
    · exact Or.inr ⟨h5.1, h4.2.1.symm ▸ h5.2⟩
  unfold H
  refine Finset.sum_congr ?_ fun n hn => ?_
  · ext n
    simp only [mem_low]
    constructor
    · rintro ⟨h0, h1⟩
      rcases key n h0 with h2 | h2
      · exact ⟨h0, h2.2.symm ▸ h1⟩
      · omega
    · rintro ⟨h0, h1⟩
      rcases key n h0 with h2 | h2
      · exact ⟨h0, h2.2 ▸ h1⟩
      · omega
  · obtain ⟨h0, h1⟩ := (P k).mem_low.1 hn
    rcases key n h0 with h2 | h2
    · simp only [w, h2.1]
    · omega

/-- Cost bounds on the intervals between thresholds bound the cost of the limit. -/
lemma Chain.lim_bound (h : Chain P T) {D : ℝ} {d : ℕ → ℝ}
    (hd : ∀ D' > D, ∃ K, ∀ k, K ≤ k → d k ≤ D')
    (hH : ∀ k u, T (k + 1) ≤ u → ((P (k + 1)).H u : ℝ) ≤ d k * u) :
    ∀ D' > D, ∀ᶠ u : ℕ in atTop, (h.lim.H u : ℝ) ≤ D' * u := by
  intro D' hD'
  obtain ⟨K, hK⟩ := hd D' hD'
  filter_upwards [eventually_ge_atTop (T (K + 1))] with u hu
  have hex : ∃ k, u < T k := ⟨u + 1, by have := h.mono.id_le (u + 1); simp only [id] at this; omega⟩
  classical
  have h1 := Nat.find_spec hex
  set k := Nat.find hex with hk
  have h2 : K + 1 < k := by
    by_contra hlt
    have := h.mono.monotone (not_lt.1 hlt)
    omega
  obtain ⟨l, hl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  have h3 : T (l + 1) ≤ u := by
    have := Nat.find_min hex (m := l + 1) (by omega)
    omega
  rw [hl] at h1
  rw [h.lim_H (k := l + 1) h1]
  refine (hH l u h3).trans ?_
  gcongr
  exact hK l (by omega)

end Part

end ErdosAdjacentGcdPermutations
