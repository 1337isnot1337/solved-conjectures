import Conjectures.MatroidBasisMatching.Endpoints
import Conjectures.MatroidBasisMatching.Certificate

/-!
# The endpoint theorem and the matroid extremal numbers

`F_le_emcBound`: for `p ≥ 2`, `r ≥ 1` and `n ≥ p * r - 1` every threshold count is at most the
larger of the star and clique counts.  `F_lt_emcBound` makes this strict for interior thresholds
when `p ≥ 3`.  The matroid statements `ordinary_matroid_max`, `rainbow_matroid_max`,
`ordinary_extremal` and `capacity_bound` follow with the union certificate.
-/

namespace MatroidBasisMatching

open Finset

section Numbers

/-- Tangent-line bound for binomial coefficients. -/
lemma choose_tangent (M k x : ℕ) :
    (M.choose (k + 1) : ℤ) + ((x : ℤ) - M) * M.choose k ≤ x.choose (k + 1) := by
  rcases le_total M x with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction e with
    | zero => simp
    | succ e ih =>
      have h1 : (M.choose k : ℤ) ≤ (M + e).choose k := by
        exact_mod_cast Nat.choose_le_choose k (Nat.le_add_right M e)
      rw [← add_assoc, Nat.choose_succ_succ]
      push_cast at ih ⊢; linarith
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction e with
    | zero => simp
    | succ e ih =>
      have h1 : (x + e).choose (k + 1) + (x + e).choose k = (x + e + 1).choose (k + 1) := by
        rw [Nat.choose_succ_succ, add_comm]
      have h2 : ((x + e).choose k : ℤ) ≤ (x + e + 1).choose k := by
        exact_mod_cast Nat.choose_le_choose k (Nat.le_succ _)
      have h1' : ((x + e).choose (k + 1) : ℤ) + (x + e).choose k = (x + e + 1).choose (k + 1) := by
        exact_mod_cast h1
      have h3 : (e : ℤ) * (x + e).choose k ≤ e * (x + e + 1).choose k := by gcongr
      rw [← add_assoc]
      push_cast at ih ⊢; nlinarith

/-- The star is at least the clique from `n = p * r - 1 + ⌈p / 2⌉` on. -/
theorem clique_le_star {p r n : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r)
    (hn : 2 * (p * r) + p ≤ 2 * n + 2) : F p r r n ≤ F p r 1 n := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hpr : p ≤ p * (k + 2) := Nat.le_mul_of_pos_right p (by omega)
  rw [F_self, F_one hp (by omega) (by omega)]
  set M := p * (k + 2) - 1 with hM
  have hM1 : M + 1 = p * (k + 2) := by omega
  have key : ∀ q, q + 1 ≤ p → ((n + 1 - p).choose (k + 2) : ℤ) +
      ∑ i ∈ range q, ((M.choose (k + 1) : ℤ) + (((n + 1 - p + i : ℕ) : ℤ) - M) * M.choose k) ≤
        (n + 1 - p + q).choose (k + 2) := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      have h1 := choose_tangent M k (n + 1 - p + q)
      have h2 := ih (by omega)
      rw [sum_range_succ, ← add_assoc (n + 1 - p), Nat.choose_succ_succ]
      push_cast at *; linarith
  have h := key (p - 1) (by omega)
  rw [show n + 1 - p + (p - 1) = n by omega] at h
  have hsum : ∑ i ∈ range (p - 1), ((M.choose (k + 1) : ℤ) +
      (((n + 1 - p + i : ℕ) : ℤ) - M) * M.choose k) ≥ (p - 1 : ℕ) * (M.choose (k + 1) : ℤ) := by
    have e : ∀ q : ℕ, 2 * ∑ i ∈ range q, ((M.choose (k + 1) : ℤ) +
        (((n + 1 - p + i : ℕ) : ℤ) - M) * M.choose k) =
        2 * (q * (M.choose (k + 1) : ℤ)) +
          q * (2 * ((n + 1 - p : ℕ) : ℤ) + q - 1 - 2 * M) * M.choose k := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
    have e1 := e (p - 1)
    have h0 : (0 : ℤ) ≤ 2 * ((n + 1 - p : ℕ) : ℤ) + (p - 1 : ℕ) - 1 - 2 * M := by omega
    have : (0 : ℤ) ≤ (p - 1 : ℕ) * (2 * ((n + 1 - p : ℕ) : ℤ) + (p - 1 : ℕ) - 1 - 2 * M) *
      M.choose k := by positivity
    linarith
  have hid : M.choose (k + 2) = (p - 1) * M.choose (k + 1) := by
    have h1 := Nat.choose_succ_right_eq M (k + 1)
    have h2 : M - (k + 1) = (p - 1) * (k + 2) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have : (q + 1) * (k + 2) = q * (k + 2) + (k + 2) := by ring
      simp only [Nat.add_sub_cancel]; omega
    rw [h2] at h1
    have h3 : M.choose (k + 1 + 1) * (k + 2) = ((p - 1) * M.choose (k + 1)) * (k + 2) := by
      rw [h1]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) h3
  have : (M.choose (k + 2) : ℤ) + (n + 1 - p).choose (k + 2) ≤ n.choose (k + 2) := by
    rw [hid]; push_cast at *; linarith
  have : M.choose (k + 2) + (n + 1 - p).choose (k + 2) ≤ n.choose (k + 2) := by exact_mod_cast this
  omega

lemma F_core_le {p r t n : ℕ} (htr : t ≤ r) (hn : p * r ≤ n + 1) : p * t - 1 ≤ n := by
  have := Nat.mul_le_mul_left p htr
  omega

/-- At `n = p * r - 1` the clique contains every set and an interior threshold misses some. -/
lemma F_lt_choose {p r t n : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) (htr : t < r) (hn : n + 1 = p * r) :
    F p r t n < n.choose r := by
  have hm := F_core_le (p := p) htr.le hn.ge
  have hv := vandermonde_range (p * t - 1) (n - (p * t - 1)) r
  rw [Nat.add_sub_cancel' hm] at hv
  rw [hv, F, thrCount_eq_range]
  have e : p * t + p * (r - t) = p * r := by rw [← Nat.mul_add, Nat.add_sub_cancel' htr.le]
  have h1 : 2 * (r - t) ≤ p * (r - t) := Nat.mul_le_mul_right _ hp
  have h2 : 2 * t ≤ p * t := Nat.mul_le_mul_right _ hp
  refine sum_lt_sum (fun j _ => by split_ifs <;> simp) ⟨t - 1, by rw [mem_range]; omega, ?_⟩
  rw [ite_eq_right (by omega)]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- **Strict endpoint comparison** for `p ≥ 3`. -/
theorem F_lt_emcBound {p r t n : ℕ} (hp : 3 ≤ p) (ht : 1 < t) (htr : t < r)
    (hn : p * r ≤ n + 1) : F p r t n < emcBound n r p := by
  rw [emcBound_eq (by omega) (by omega) (by omega)]
  have mid : ∀ h n, 1 ≤ h → h ≤ p - 2 → 2 * h ≤ p + 1 → n + 1 = p * r + h →
      F p r t n < max (F p r r n) (F p r 1 n) := by
    intro h n hh hhp hh2 hn
    rw [lt_max_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    obtain ⟨j, hj1, hjt, hj⟩ : ∃ j, 1 ≤ j ∧ j < t ∧ F p r j n ≤ F p r (j + 1) n := by
      by_contra hno
      push Not at hno
      have : ∀ j, 1 ≤ j → j ≤ t → 1 < j → F p r j n < F p r 1 n := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => intro _ h; omega
        | succ j hj ih =>
          intro h1 _
          have := hno j hj (by omega)
          rcases Nat.eq_or_lt_of_le hj with rfl | h'
          · exact this
          · exact this.trans (ih (by omega) h')
      exact absurd (this t (by omega) le_rfl ht) (not_lt.2 c2)
    have up : ∀ k, j ≤ k → k < r → F p r k n ≤ F p r (k + 1) n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => hj
      | succ k hk ih =>
        intro hkr
        exact (sign_change hp (by omega) hkr hh hhp hh2 hn (ih (by omega))).le
    have up' : ∀ k, t + 1 ≤ k → k ≤ r → F p r t n < F p r k n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro _
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        exact sign_change hp (by omega) htr hh hhp hh2 hn (up t' (by omega) (by omega))
      | succ k hk ih =>
        intro hkr
        exact (ih (by omega)).trans_le (up k (by omega) (by omega))
    exact absurd (up' r htr le_rfl) (not_lt.2 c1)
  obtain ⟨h, hh⟩ : ∃ h, n + 1 = p * r + h := ⟨n + 1 - p * r, by omega⟩
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · refine lt_max_of_lt_left ?_
    rw [F_self, show p * r - 1 = n by omega]
    exact F_lt_choose (by omega) (by omega) htr (by omega)
  rcases Nat.lt_or_ge (p - 2) h with h1 | h1
  · refine lt_max_of_lt_right ?_
    exact (F_antitone (by omega) (by omega) (by omega) ht htr.le).trans_lt
      (F_succ_lt (by omega) le_rfl (by omega) (by omega) (Or.inr ⟨rfl, hp⟩))
  rcases Nat.lt_or_ge (p + 1) (2 * h) with h2 | h2
  swap
  · exact mid h n h0 h1 h2 hh
  refine lt_max_of_lt_right ?_
  have hpr : p ≤ p * r := Nat.le_mul_of_pos_right p (by omega)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ + 1 = p * r + (p + 1) / 2 := ⟨p * r + (p + 1) / 2 - 1, by omega⟩
  have hm := mid ((p + 1) / 2) n₀ (by omega) (by omega) (by omega) hn₀
  rw [max_eq_right (clique_le_star (by omega) (by omega) (by omega))] at hm
  have hc := single_crossing (p := p) (r := r) (t := t) (n := n₀) (n' := n) (by omega) (by omega)
    htr.le (F_core_le htr.le (by omega)) (by omega)
  have hpos : ∀ k, p * r ≤ k + 1 → 0 < (k - (p * t - 1)).choose (r - t + 1) := by
    intro k hk
    have e : p * t + p * (r - t) = p * r := by rw [← Nat.mul_add, Nat.add_sub_cancel' htr.le]
    have h1 : 3 * (r - t) ≤ p * (r - t) := Nat.mul_le_mul_right _ hp
    have h2 : 3 * t ≤ p * t := Nat.mul_le_mul_right _ hp
    exact Nat.choose_pos (by omega)
  have h3 : (0 : ℤ) < ((F p r 1 n₀ : ℤ) - F p r t n₀) * (n - (p * t - 1)).choose (r - t + 1) := by
    have : (F p r t n₀ : ℤ) < F p r 1 n₀ := by exact_mod_cast hm
    have h4 : (0 : ℤ) < (n - (p * t - 1)).choose (r - t + 1) := by exact_mod_cast hpos n hn
    exact mul_pos (by linarith) h4
  have h5 := pos_of_mul_pos_left (h3.trans_le hc) (by positivity)
  have : (F p r t n : ℤ) < F p r 1 n := by linarith
  exact_mod_cast this

/-- **The endpoint theorem** for threshold counts, in the full range `n ≥ p * r - 1`. -/
theorem F_le_emcBound {p r t n : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) (htr : t ≤ r)
    (hn : p * r ≤ n + 1) : F p r t n ≤ emcBound n r p := by
  have hb := emcBound_eq (n := n) (by omega : 1 ≤ p) (ht.trans htr) (by omega)
  rcases Nat.eq_or_lt_of_le ht with rfl | h1
  · rw [hb]; exact le_max_right _ _
  rcases Nat.eq_or_lt_of_le htr with rfl | h2
  · rw [hb]; exact le_max_left _ _
  rcases Nat.eq_or_lt_of_le hp with rfl | h3
  · rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [hb]; refine le_max_of_le_left ?_
      rw [F_self, show 2 * r - 1 = n by omega]
      exact (F_lt_choose le_rfl ht h2 h.symm).le
    · rw [hb]; exact le_max_of_le_right (F_antitone le_rfl (by omega) le_rfl ht htr)
  · exact (F_lt_emcBound h3 h1 h2 hn).le

/-- For `p = 2` and `n = 2 * r` every threshold attains the bound. -/
theorem F_eq_emcBound_two {r t : ℕ} (ht : 1 ≤ t) (htr : t ≤ r) :
    F 2 r t (2 * r) = emcBound (2 * r) r 2 := by
  have h : ∀ k, 1 ≤ k → k ≤ r → F 2 r k (2 * r) = F 2 r 1 (2 * r) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k hk ih => intro hkr; rw [F_tie hk hkr]; exact ih (by omega)
  rw [emcBound_eq (by omega) (ht.trans htr) (by omega), h t ht htr,
    h r (ht.trans htr) le_rfl, max_self]

/-- For `p = 2` and `n > 2 * r` the star is strictly larger than every other threshold family. -/
theorem F_lt_star_two {r t n : ℕ} (ht : 1 < t) (htr : t ≤ r) (hn : 2 * r < n) :
    F 2 r t n < F 2 r 1 n :=
  (F_antitone le_rfl (by omega) (by omega) ht htr).trans_lt
    (F_succ_lt le_rfl le_rfl (by omega) (by omega) (Or.inl (by omega)))

/-- **Two sizes suffice.**  If `n₀` is the first size `≥ p * r - 1` at which the star is at least
the clique, then `F_t` is dominated by the endpoints at every size exactly when this holds at
`n₀ - 1` (if `n₀ - 1 ≥ p * r - 1`) and at `n₀`.  The proof uses only single crossing. -/
theorem two_sizes_suffice {p r t n₀ : ℕ} (hp : 2 ≤ p) (ht : 1 < t) (htr : t < r)
    (h₀ : p * r - 1 ≤ n₀) (hstar : F p r r n₀ ≤ F p r 1 n₀)
    (hfirst : ∀ n, p * r - 1 ≤ n → n < n₀ → F p r 1 n < F p r r n) :
    (∀ n, p * r - 1 ≤ n → F p r t n ≤ max (F p r 1 n) (F p r r n)) ↔
      (p * r - 1 < n₀ → F p r t (n₀ - 1) ≤ F p r r (n₀ - 1)) ∧ F p r t n₀ ≤ F p r 1 n₀ := by
  constructor
  · intro h
    refine ⟨fun hlt => ?_, ?_⟩
    · have h1 := h (n₀ - 1) (by omega)
      rwa [max_eq_right (hfirst (n₀ - 1) (by omega) (by omega)).le] at h1
    · have h1 := h n₀ h₀
      rwa [max_eq_left hstar] at h1
  · rintro ⟨h1, h2⟩ n hn
    rcases Nat.lt_or_ge n n₀ with hlt | hge
    · refine le_max_of_le_right ?_
      refine (F_mono (by omega : n ≤ n₀ - 1)).trans ((h1 (by omega)).trans ?_)
      rw [F_self, F_self]
    · refine le_max_of_le_left ?_
      have hc := single_crossing (p := p) (r := r) (t := t) (by omega) (by omega) htr.le
        (F_core_le htr.le (by omega)) hge
      have hpos : 0 < (n₀ - (p * t - 1)).choose (r - t + 1) := by
        have e : p * t + p * (r - t) = p * r := by rw [← Nat.mul_add, Nat.add_sub_cancel' htr.le]
        have h1 : 2 * (r - t) ≤ p * (r - t) := Nat.mul_le_mul_right _ hp
        have h2 : 2 * t ≤ p * t := Nat.mul_le_mul_right _ hp
        exact Nat.choose_pos (by omega)
      have hpos' : (0 : ℤ) < (n₀ - (p * t - 1)).choose (r - t + 1) := by exact_mod_cast hpos
      have h3 : (F p r t n₀ : ℤ) ≤ F p r 1 n₀ := by exact_mod_cast h2
      have h4 : (0 : ℤ) ≤ ((F p r 1 n₀ : ℤ) - F p r t n₀) *
        (n - (p * t - 1)).choose (r - t + 1) := mul_nonneg (by linarith) (by positivity)
      have h5 := nonneg_of_mul_nonneg_left (h4.trans hc) hpos'
      have : (F p r t n : ℤ) ≤ F p r 1 n := by linarith
      exact_mod_cast this

/-- The crossover size of `two_sizes_suffice` exists for `r ≥ 2`. -/
theorem exists_crossover {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) :
    ∃ n₀, p * r - 1 ≤ n₀ ∧ F p r r n₀ ≤ F p r 1 n₀ ∧
      ∀ n, p * r - 1 ≤ n → n < n₀ → F p r 1 n < F p r r n := by
  classical
  have hex : ∃ n, p * r - 1 ≤ n ∧ F p r r n ≤ F p r 1 n :=
    ⟨p * r + p, by omega, clique_le_star hp hr (by omega)⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun n h1 h2 => ?_⟩
  have := Nat.find_min hex h2
  exact not_le.1 fun h => this ⟨h1, h⟩

end Numbers

section Matroids

variable {V : Type*} [Fintype V]

/-- The feasible threshold of size `p * t - 1` is realized by a rank-`r` matroid without `p`
disjoint bases. -/
theorem exists_matroid_F {p r t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) (htr : t ≤ r)
    (hn : p * r ≤ Fintype.card V + 1) :
    ∃ M : Matroid V, M.E = Set.univ ∧ M.eRank = r ∧
      ¬ HasRainbow (fun _ : Fin p => basisFamily M) ∧
      #(basisFamily M) = F p r t (Fintype.card V) := by
  classical
  have e : p * t + p * (r - t) = p * r := by rw [← Nat.mul_add, Nat.add_sub_cancel' htr]
  have h1 : 2 * (r - t) ≤ p * (r - t) := Nat.mul_le_mul_right _ hp
  have h2 : 2 * t ≤ p * t := Nat.mul_le_mul_right _ hp
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := p * t - 1)
    (by rw [card_univ]; omega)
  obtain ⟨M, hE, hR, hB⟩ := exists_threshold_matroid U r t htr (by omega) (by omega)
  refine ⟨M, hE, hR, ?_, by rw [hB, card_Thr, hU, F]⟩
  rw [hB]
  intro h
  have := HasRainbow.sum_le (ι := Fin p) (r := fun _ => r) (t := fun _ => t) h
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- A matroid without `p` disjoint bases has at most `max_t F_t(n)` bases. -/
theorem ordinary_le_F (M : Matroid V) {p r : ℕ} (hr : M.eRank = r)
    (hn : p * r ≤ Fintype.card V + 1) (hno : ¬ HasMatching (basisFamily M) p) :
    ∃ t, 1 ≤ t ∧ t ≤ r ∧ #(basisFamily M) ≤ F p r t (Fintype.card V) := by
  classical
  obtain ⟨U, t, h1, h2, h3, -, h4⟩ := ordinary_certificate M hr hn hno
  exact ⟨t, h1, h2, by rw [F, ← h3, ← card_Thr]; exact card_le_card h4⟩

/-- Among `p` rank-`r` matroids without disjoint representatives, one has at most `F_t(n)` bases
for the largest certificate threshold `t`. -/
theorem rainbow_le_F {p r : ℕ} (M : Fin p → Matroid V) (hr : ∀ i, (M i).eRank = r)
    (hn : p * r ≤ Fintype.card V + 1) (hno : ¬ HasRainbow fun i => basisFamily (M i)) :
    ∃ t, 1 ≤ t ∧ t ≤ r ∧ ∃ i, #(basisFamily (M i)) ≤ F p r t (Fintype.card V) := by
  classical
  obtain ⟨U, t, h1, h2, h3, h4⟩ := rainbow_certificate M (fun _ => r) hr
    (by simpa using hn) hno
  have hne : (univ : Finset (Fin p)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h] at h3; simp at h3
  obtain ⟨i, -, hi⟩ := exists_max_image univ t hne
  have hsum : ∑ j, t j ≤ p * t i := by
    have := sum_le_card_nsmul univ t (t i) hi
    simpa using this
  have hti : 1 ≤ t i := by
    by_contra h
    rw [show t i = 0 by omega] at hsum; omega
  refine ⟨t i, hti, h1 i, i, (card_le_card (h4 i)).trans ?_⟩
  rw [card_Thr, F]
  exact thrCount_mono_core (by omega) (F_core_le (h1 i) hn)

/-- **Ordinary matroid optimum as a list of threshold counts**: an upper bound `b` holds for all
rank-`r` matroids on `V` without `p` disjoint bases exactly when it holds for `F_1, …, F_r`. -/
theorem ordinary_bound_iff {p r : ℕ} (hp : 2 ≤ p) (hn : p * r ≤ Fintype.card V + 1) (b : ℕ) :
    (∀ M : Matroid V, M.E = Set.univ → M.eRank = r → ¬ HasMatching (basisFamily M) p →
      #(basisFamily M) ≤ b) ↔ ∀ t, 1 ≤ t → t ≤ r → F p r t (Fintype.card V) ≤ b := by
  constructor
  · intro h t ht htr
    obtain ⟨M, hE, hR, hno, hc⟩ := exists_matroid_F (V := V) hp ht htr hn
    rw [← hc]; exact h M hE hR hno
  · intro h M _ hR hno
    obtain ⟨t, h1, h2, h3⟩ := ordinary_le_F M hR hn hno
    exact h3.trans (h t h1 h2)

/-- **Rainbow matroid optimum as a list of threshold counts.** -/
theorem rainbow_bound_iff {p r : ℕ} (hp : 2 ≤ p) (hn : p * r ≤ Fintype.card V + 1) (b : ℕ) :
    (∀ M : Fin p → Matroid V, (∀ i, (M i).E = Set.univ ∧ (M i).eRank = r) →
      (¬ HasRainbow fun i => basisFamily (M i)) → ∃ i, #(basisFamily (M i)) ≤ b) ↔
      ∀ t, 1 ≤ t → t ≤ r → F p r t (Fintype.card V) ≤ b := by
  constructor
  · intro h t ht htr
    obtain ⟨M, hE, hR, hno, hc⟩ := exists_matroid_F (V := V) hp ht htr hn
    obtain ⟨_, hi⟩ := h (fun _ => M) (fun _ => ⟨hE, hR⟩) hno
    rw [← hc]; exact hi
  · intro h M hM hno
    obtain ⟨t, h1, h2, i, h3⟩ := rainbow_le_F M (fun i => (hM i).2) hn hno
    exact ⟨i, h3.trans (h t h1 h2)⟩

lemma exists_endpoint {p r n : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hn : p * r ≤ n + 1) :
    ∃ t, 1 ≤ t ∧ t ≤ r ∧ F p r t n = emcBound n r p := by
  rw [emcBound_eq (by omega) hr (by omega)]
  rcases le_total (F p r r n) (F p r 1 n) with h | h
  · exact ⟨1, le_rfl, hr, (max_eq_right h).symm⟩
  · exact ⟨r, hr, le_rfl, (max_eq_left h).symm⟩

/-- **The Erdős matching bound for matroid bases.**  For `p ≥ 2`, `r ≥ 1`, `n ≥ p * r - 1`, the
maximum number of bases of a rank-`r` matroid on `n` elements without `p` disjoint bases is
`max (C(p r - 1, r)) (C(n, r) - C(n - p + 1, r))`. -/
theorem ordinary_matroid_max {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hn : p * r - 1 ≤ Fintype.card V) :
    IsGreatest {b | ∃ M : Matroid V, M.E = Set.univ ∧ M.eRank = r ∧
      ¬ HasMatching (basisFamily M) p ∧ b = #(basisFamily M)}
      (emcBound (Fintype.card V) r p) := by
  have hn' : p * r ≤ Fintype.card V + 1 := by omega
  constructor
  · obtain ⟨t, h1, h2, h3⟩ := exists_endpoint hp hr hn'
    obtain ⟨M, hE, hR, hno, hc⟩ := exists_matroid_F (V := V) hp h1 h2 hn'
    exact ⟨M, hE, hR, hno, by rw [hc, h3]⟩
  · rintro b ⟨M, hE, hR, hno, rfl⟩
    exact (ordinary_bound_iff hp hn' _).2 (fun t h1 h2 => F_le_emcBound hp h1 h2 hn') M hE hR hno

/-- **The rainbow version.**  The same number is the largest possible minimum number of bases of
`p` rank-`r` matroids on `V` having no system of disjoint representatives. -/
theorem rainbow_matroid_max {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hn : p * r - 1 ≤ Fintype.card V) :
    IsGreatest {b | ∃ M : Fin p → Matroid V, (∀ i, (M i).E = Set.univ ∧ (M i).eRank = r) ∧
      (¬ HasRainbow fun i => basisFamily (M i)) ∧
      IsLeast (Set.range fun i => #(basisFamily (M i))) b}
      (emcBound (Fintype.card V) r p) := by
  have hn' : p * r ≤ Fintype.card V + 1 := by omega
  constructor
  · obtain ⟨t, h1, h2, h3⟩ := exists_endpoint hp hr hn'
    obtain ⟨M, hE, hR, hno, hc⟩ := exists_matroid_F (V := V) hp h1 h2 hn'
    refine ⟨fun _ => M, fun _ => ⟨hE, hR⟩, hno, ⟨⟨0, by omega⟩, by rw [← h3, ← hc]⟩, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact (h3.symm.trans hc.symm).le
  · rintro b ⟨M, hM, hno, -, hb⟩
    obtain ⟨i, hi⟩ := (rainbow_bound_iff hp hn' _).2
      (fun t h1 h2 => F_le_emcBound hp h1 h2 hn') M hM hno
    exact (hb ⟨i, rfl⟩).trans hi

variable [DecidableEq V]

/-- **Ordinary extremal families are threshold families**: a basis family of maximum size equals a
maximizing threshold family with core size `p * t - 1`. -/
theorem ordinary_extremal_threshold (M : Matroid V) {p r : ℕ} (hp : 2 ≤ p)
    (hR : M.eRank = r) (hn : p * r - 1 ≤ Fintype.card V)
    (hno : ¬ HasMatching (basisFamily M) p)
    (hmax : #(basisFamily M) = emcBound (Fintype.card V) r p) :
    ∃ (U : Finset V) (t : ℕ), 1 ≤ t ∧ t ≤ r ∧ #U = p * t - 1 ∧ basisFamily M = Thr r t U ∧
      F p r t (Fintype.card V) = emcBound (Fintype.card V) r p := by
  have hn' : p * r ≤ Fintype.card V + 1 := by omega
  obtain ⟨U, t, h1, h2, h3, -, h4⟩ := ordinary_certificate M hR hn' hno
  have hc : #(Thr r t U) = F p r t (Fintype.card V) := by rw [card_Thr, h3, F]
  have hle := F_le_emcBound hp h1 h2 hn'
  have hle' := card_le_card h4
  exact ⟨U, t, h1, h2, h3, eq_of_subset_of_card_le h4 (by omega), by omega⟩

/-- **Ordinary extremizers for `p ≥ 3`** are the two Erdős families: all `r`-sets inside a fixed
`(p * r - 1)`-set, or all `r`-sets meeting a fixed `(p - 1)`-set. -/
theorem ordinary_extremal (M : Matroid V) {p r : ℕ} (hp : 3 ≤ p) (hR : M.eRank = r)
    (hn : p * r - 1 ≤ Fintype.card V) (hno : ¬ HasMatching (basisFamily M) p)
    (hmax : #(basisFamily M) = emcBound (Fintype.card V) r p) :
    (∃ U : Finset V, #U = p * r - 1 ∧ basisFamily M = powersetCard r U) ∨
      ∃ U : Finset V, #U = p - 1 ∧
        basisFamily M = {B ∈ powersetCard r (univ : Finset V) | (B ∩ U).Nonempty} := by
  have hn' : p * r ≤ Fintype.card V + 1 := by omega
  obtain ⟨U, t, h1, h2, h3, h4, h5⟩ :=
    ordinary_extremal_threshold M (by omega) hR hn hno hmax
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
  · right
    refine ⟨U, by rw [h3, mul_one], ?_⟩
    rw [h4]; ext B
    simp [Thr, Nat.one_le_iff_ne_zero, nonempty_iff_ne_empty]
  rcases Nat.eq_or_lt_of_le h2 with rfl | h2'
  · left
    refine ⟨U, h3, ?_⟩
    rw [h4]; ext B
    rw [mem_Thr, mem_powersetCard]
    constructor
    · rintro ⟨hB, hi⟩
      have : B ∩ U = B := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact ⟨inter_eq_left.1 this, hB⟩
    · rintro ⟨hs, hB⟩
      exact ⟨hB, by rw [inter_eq_left.2 hs, hB]⟩
  · exact absurd h5 (F_lt_emcBound hp h1' h2' hn').ne

/-- **Capacity form of the upper bound.**  It applies to every family of `r`-sets for which some
set `U` satisfies `p * #(B ∩ U) > #U` for all members `B`. -/
theorem capacity_bound (G : Finset (Finset V)) (U : Finset V) {p r : ℕ} (hp : 2 ≤ p)
    (hn : p * r - 1 ≤ Fintype.card V) (hG : ∀ B ∈ G, #B = r)
    (hU : ∀ B ∈ G, #U < p * #(B ∩ U)) : #G ≤ emcBound (Fintype.card V) r p := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
  · simp
  have hn' : p * r ≤ Fintype.card V + 1 := by omega
  have hp0 : 0 < p := by omega
  have hmem : ∀ B ∈ G, #U / p + 1 ≤ #(B ∩ U) := fun B hB =>
    (Nat.div_lt_iff_lt_mul hp0).2 (by rw [mul_comm]; exact hU B hB)
  have htr : #U / p + 1 ≤ r :=
    (hmem B₀ hB₀).trans ((card_le_card inter_subset_left).trans (hG B₀ hB₀).le)
  have hsub : G ⊆ Thr r (#U / p + 1) U := fun B hB => mem_Thr.2 ⟨hG B hB, hmem B hB⟩
  refine (card_le_card hsub).trans (le_trans ?_ (F_le_emcBound hp (Nat.le_add_left 1 _) htr hn'))
  rw [card_Thr, F]
  refine thrCount_mono_core ?_ (F_core_le htr hn')
  have := Nat.lt_mul_div_succ #U hp0
  omega

end Matroids

end MatroidBasisMatching
