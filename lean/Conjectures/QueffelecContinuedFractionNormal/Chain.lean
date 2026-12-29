import Conjectures.QueffelecContinuedFractionNormal.Blocks
import Conjectures.QueffelecContinuedFractionNormal.Digits
import Conjectures.QueffelecContinuedFractionNormal.Limits
import Conjectures.QueffelecContinuedFractionNormal.Normal
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-!
# The number given by an infinite chain of steps

A chain consists of words `W j` with denominator `b ^ m j`. Passing from stage `j` to stage `j + 1`
adds the four ones of display (7), at the positions `f j`, `f j + r d`, `f j + s d` and
`f j + (r + s) d = m (j + 1) - 1`. This file proves all properties of the resulting number.
-/

namespace QueffelecContinuedFractionNormal

open BugeaudDigitFrequencies Finset

/-- The size required of the parameters at stage `j`. -/
def need (K I : ℕ → ℕ) (j : ℕ) (W : List ℕ) (m : ℕ) : ℕ :=
  (j + 1) * (W.length + K j + K (j + 1) + j + 1) + (j + 3) * m + 3 + I j

/-- An infinite chain of steps. -/
structure Chain (b : ℕ) (K I : ℕ → ℕ) (θ : ℝ) (W : ℕ → List ℕ) (m d r s v : ℕ → ℕ) : Prop where
  hb : 2 ≤ b
  m0 : m 0 = 1
  n0 : num (W 0) = 1
  pos : ∀ j, Pos (W j)
  even : ∀ j, (W j).length % 2 = 0
  hden : ∀ j, den (W j) = b ^ m j
  hr : ∀ j, Odd (r j)
  hs : ∀ j, Odd (s j)
  hrs : ∀ j, r j < s j
  ratio : ∀ j : ℕ, |2 + ((s j : ℝ) - r j) / (2 * s j - r j) - θ| < 1 / (j + 1)
  hd : ∀ j, need K I j (W j) (m j) ≤ d j
  hv : ∀ j, need K I j (W j) (m j) ≤ v j
  next : ∀ j, m (j + 1) = 2 * m j + 2 * (r j * s j) * d j * v j
  hnum : ∀ j, num (W (j + 1)) = num (W j) * b ^ (m j + 2 * (r j * s j) * d j * v j) +
    (b ^ (d j * r j) + 1) * (b ^ (d j * s j) + 1)
  word : ∀ j, ∃ B, W (j + 1) = W j ++ B ∧ Ctl (tests j) (1 / (j + 1)) (K j) B ∧
    need K I j (W j) (m j) ≤ B.length

/-- The first position of the group of ones added at stage `j`. -/
def fpos (m d r s : ℕ → ℕ) (j : ℕ) : ℕ := m (j + 1) - d j * r j - d j * s j - 1

/-- The positions of the ones added at stage `j`. -/
def grp (m d r s : ℕ → ℕ) (j i : ℕ) : Prop :=
  i = fpos m d r s j ∨ i = fpos m d r s j + d j * r j ∨ i = fpos m d r s j + d j * s j ∨
    i = fpos m d r s j + d j * r j + d j * s j

open scoped Classical in
/-- The digits of the number. -/
noncomputable def dig (m d r s : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 ∨ ∃ j, grp m d r s j i then 1 else 0

theorem dig_le (m d r s : ℕ → ℕ) (i : ℕ) : dig m d r s i ≤ 1 := by
  unfold dig; split_ifs <;> omega

theorem dig_eq_one {m d r s : ℕ → ℕ} {i : ℕ} :
    dig m d r s i = 1 ↔ i = 0 ∨ ∃ j, grp m d r s j i := by
  unfold dig; split_ifs with h <;> simp [h]

/-- The digits as elements of `Fin b`. -/
noncomputable def digF {b : ℕ} (hb : 2 ≤ b) (m d r s : ℕ → ℕ) (i : ℕ) : Fin b :=
  ⟨dig m d r s i, (dig_le m d r s i).trans_lt hb⟩

/-- The number. -/
noncomputable def xval {b : ℕ} (hb : 2 ≤ b) (m d r s : ℕ → ℕ) : ℝ := Real.ofDigits (digF hb m d r s)

namespace Chain

variable {b : ℕ} {K I : ℕ → ℕ} {θ : ℝ} {W : ℕ → List ℕ} {m d r s v : ℕ → ℕ}

theorem need_facts (j : ℕ) (U : List ℕ) (M : ℕ) : (j + 3) * M + 3 ≤ need K I j U M ∧
    I j ≤ need K I j U M ∧ j + 4 ≤ need K I j U M ∧
    (j + 1) * (U.length + K j + K (j + 1) + j + 1) ≤ need K I j U M := by
  unfold need
  have : j + 1 ≤ (j + 1) * (U.length + K j + K (j + 1) + j + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The linear relations between the positions at one stage. -/
theorem facts (C : Chain b K I θ W m d r s v) (j : ℕ) :
    j + 4 ≤ d j ∧ (j + 3) * m j + 3 ≤ d j ∧ I j ≤ d j ∧ d j ≤ d j * r j ∧
    d j * r j + 2 * d j ≤ d j * s j ∧ d j * s j ≠ 2 * (d j * r j) ∧
    2 * m j + 6 * (d j * s j) ≤ m (j + 1) ∧ fpos m d r s j + d j * r j + d j * s j + 1 = m (j + 1) ∧
    m j + 4 * (d j * s j) ≤ fpos m d r s j ∧ v j ≤ fpos m d r s j := by
  obtain ⟨h1, h2, h3, -⟩ := need_facts (K := K) (I := I) j (W j) (m j)
  have hd := C.hd j
  have hv := C.hv j
  have hr := (C.hr j).pos
  have hrs := C.hrs j
  have e1 : d j ≤ d j * r j := Nat.le_mul_of_pos_right _ hr
  have e2 : r j + 2 ≤ s j := by
    obtain ⟨u, hu⟩ := C.hr j; obtain ⟨w, hw⟩ := C.hs j; omega
  have e3 : d j * r j + 2 * d j ≤ d j * s j := by
    calc d j * r j + 2 * d j = d j * (r j + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ e2
  have e4 : d j * s j ≠ 2 * (d j * r j) := by
    intro h
    have : d j * s j = d j * (2 * r j) := by rw [h]; ring
    have := Nat.eq_of_mul_eq_mul_left (by omega) this
    obtain ⟨w, hw⟩ := C.hs j; omega
  have e5 : 2 * (d j * s j) * v j ≤ 2 * (r j * s j) * d j * v j := by
    refine Nat.mul_le_mul_right _ ?_
    calc 2 * (d j * s j) = 2 * (1 * s j) * d j := by ring
      _ ≤ _ := by gcongr; exact hr
  have e6 : 2 * (d j * s j) * 4 ≤ 2 * (d j * s j) * v j := Nat.mul_le_mul_left _ (by omega)
  have e7 : 2 * (d j * s j) + v j ≤ 2 * (d j * s j) * v j := by
    have a1 : 1 ≤ d j * s j := by omega
    have a2 : 4 ≤ v j := by omega
    nlinarith
  have e8 := C.next j
  have e9 : fpos m d r s j = m (j + 1) - d j * r j - d j * s j - 1 := rfl
  refine ⟨by omega, by omega, by omega, e1, e3, e4, by omega, by omega, by omega, by omega⟩

theorem m_pos (C : Chain b K I θ W m d r s v) (j : ℕ) : 0 < m j := by
  cases j with
  | zero => rw [C.m0]; exact one_pos
  | succ j => have := C.facts j; omega

theorem m_mono (C : Chain b K I θ W m d r s v) : Monotone m :=
  monotone_nat_of_le_succ fun j => by have := C.facts j; omega

theorem f_mono (C : Chain b K I θ W m d r s v) : Monotone (fpos m d r s) :=
  monotone_nat_of_le_succ fun j => by have := C.facts j; have := C.facts (j + 1); omega

theorem grp_range (C : Chain b K I θ W m d r s v) {j i : ℕ} (h : grp m d r s j i) :
    fpos m d r s j ≤ i ∧ i < m (j + 1) := by
  have := C.facts j; unfold grp at h; omega

/-- Between stage `j` and the first new one of stage `j + 1`, the ones are the group of stage `j`. -/
theorem ones (C : Chain b K I θ W m d r s v) {j i : ℕ} (h1 : m j ≤ i)
    (h2 : i < fpos m d r s (j + 1)) : dig m d r s i = 1 ↔ grp m d r s j i := by
  rw [dig_eq_one]
  constructor
  · rintro (rfl | ⟨k, hk⟩)
    · have := C.m_pos j; omega
    · have hk' := C.grp_range hk
      rcases lt_trichotomy k j with h | rfl | h
      · have := C.m_mono (by omega : k + 1 ≤ j); omega
      · exact hk
      · have := C.f_mono (by omega : j + 1 ≤ k); omega
  · exact fun h => Or.inr ⟨j, h⟩

theorem dig_f (m d r s : ℕ → ℕ) (j : ℕ) : dig m d r s (fpos m d r s j) = 1 :=
  dig_eq_one.2 (Or.inr ⟨j, Or.inl rfl⟩)

/-- A one at position `m j` or later belongs to a group of stage at least `j`. -/
theorem stage_of_one {j i : ℕ} (h0 : 0 < m j) (hm : Monotone m)
    (hg : ∀ {j i}, grp m d r s j i → fpos m d r s j ≤ i ∧ i < m (j + 1)) (h1 : m j ≤ i)
    (h2 : dig m d r s i = 1) : ∃ k, j ≤ k ∧ grp m d r s k i := by
  rcases dig_eq_one.1 h2 with rfl | ⟨k, hk⟩
  · omega
  · refine ⟨k, ?_, hk⟩
    by_contra h
    have := hg hk
    have := hm (by omega : k + 1 ≤ j)
    omega

/-- Ones after position `m j` are at least `d j` apart. -/
theorem gap (C : Chain b K I θ W m d r s v) {j i i' : ℕ} (h1 : m j ≤ i) (h2 : i < i')
    (h3 : dig m d r s i = 1) (h4 : dig m d r s i' = 1) : i + d j ≤ i' := by
  obtain ⟨k, hk, hg⟩ := stage_of_one (C.m_pos j) C.m_mono C.grp_range h1 h3
  obtain ⟨k', hk', hg'⟩ := stage_of_one (C.m_pos j) C.m_mono C.grp_range (h1.trans h2.le) h4
  have r1 := C.grp_range hg
  have r2 := C.grp_range hg'
  have F := C.facts
  have hdm : d j ≤ d k := by
    refine monotone_nat_of_le_succ (fun l => ?_) hk
    have := F l; have := F (l + 1)
    have : m (l + 1) ≤ (l + 1 + 3) * m (l + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rcases lt_trichotomy k k' with h | rfl | h
  · have a1 := C.f_mono (by omega : k + 1 ≤ k')
    have := F k; have := F (k + 1)
    have : m (k + 1) ≤ (k + 1 + 3) * m (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have := F k; unfold grp at hg hg'; omega
  · have := C.m_mono (by omega : k' + 1 ≤ k)
    have := F k; omega

theorem group (C : Chain b K I θ W m d r s v) (j : ℕ) {n : ℕ} (hn : n ≤ d (j + 1)) :
    Group (dig m d r s) (m j) (fpos m d r s j) (d j * r j) (d j * s j - d j * r j)
      (fpos m d r s (j + 1)) n := by
  have F := C.facts j
  have F' := C.facts (j + 1)
  refine ⟨dig_le m d r s, by omega, by omega, by omega, by omega, fun i h1 h2 => ?_, by omega,
    fun i i' h1 h2 h3 h4 => ?_⟩
  · rw [C.ones h1 h2, grp]; omega
  · have := C.gap (j := j + 1) (by omega) h2 h3 h4; omega

theorem stages (C : Chain b K I θ W m d r s v) : Stages (bc (dig m d r s)) d m
    (fun j => d j * r j) (fun j => d j * s j - d j * r j) θ := by
  have F := C.facts
  have hM : ∀ j, m (j + 1) ≤ (j + 1 + 3) * m (j + 1) := fun j =>
    Nat.le_mul_of_pos_left _ (by omega)
  have low : ∀ j n, n ≤ d j * r j + 2 * (d j * s j - d j * r j) →
      n + 1 + (n - (d j * s j - d j * r j)) + min (n - d j * r j) (2 * (d j * s j - d j * r j)) ≤
        bc (dig m d r s) n := fun j n hn => by
    have := F j; have := F (j + 1); have := hM j
    exact (C.group j (by omega)).lower (by omega) (dig_f m d r s _)
  refine ⟨fun n => ?_, fun j n _ h => (C.group j h).upper, fun j n _ h => low j n h, C.m_pos, ?_, ?_,
    ?_, ?_, ?_⟩
  · have := F n
    have := low n n (by omega)
    omega
  · intro j; have := F j
    have : (j + 1) * m j ≤ (j + 3) * m j := Nat.mul_le_mul_right _ (by omega)
    omega
  · intro j; have := F j; exact this.2.2.2.1
  · intro j; have := F j; show d j ≤ d j * s j - d j * r j; omega
  · intro j; have := F j; have := F (j + 1); have := hM j
    show d j * r j + 2 * (d j * s j - d j * r j) ≤ d (j + 1); omega
  · intro j
    have h := C.ratio j
    have f := F j
    have hd : (0 : ℝ) < d j := by exact_mod_cast (by omega : 0 < d j)
    have hrs : (r j : ℝ) < s j := by exact_mod_cast C.hrs j
    have hr : (0 : ℝ) < r j := by exact_mod_cast (C.hr j).pos
    have e : ((d j * s j - d j * r j : ℕ) : ℝ) = d j * s j - d j * r j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : ((d j * s j - d j * r j : ℕ) : ℝ) /
        ((d j * r j : ℕ) + 2 * ((d j * s j - d j * r j : ℕ) : ℝ)) =
          ((s j : ℝ) - r j) / (2 * s j - r j) := by
      rw [e]
      push_cast
      have h1 : (2 * s j - r j : ℝ) ≠ 0 := by linarith
      have h2 : (d j * r j + 2 * (d j * s j - d j * r j) : ℝ) = d j * (2 * s j - r j) := by ring
      rw [h2, ← mul_sub, mul_div_mul_left _ _ hd.ne']
    show |2 + ((d j * s j - d j * r j : ℕ) : ℝ) /
        ((d j * r j : ℕ) + 2 * ((d j * s j - d j * r j : ℕ) : ℝ)) - θ| < _
    rw [e2]; exact h

/-- The number of ones before the first new one of stage `j + 1`. -/
theorem card_ones (C : Chain b K I θ W m d r s v) (j : ℕ) :
    #((range (fpos m d r s (j + 1))).filter fun i => dig m d r s i = 1) ≤ 4 * j + 5 := by
  classical
  have key : ∀ j, #((range (m j)).filter fun i => dig m d r s i = 1) ≤ 4 * j + 1 ∧
      #((range (fpos m d r s (j + 1))).filter fun i => dig m d r s i = 1) ≤
        #((range (m j)).filter fun i => dig m d r s i = 1) + 4 := by
    have second : ∀ j, #((range (fpos m d r s (j + 1))).filter fun i => dig m d r s i = 1) ≤
        #((range (m j)).filter fun i => dig m d r s i = 1) + 4 := by
      intro j
      have hsub : ((range (fpos m d r s (j + 1))).filter fun i => dig m d r s i = 1) ⊆
          ((range (m j)).filter fun i => dig m d r s i = 1) ∪
            {fpos m d r s j, fpos m d r s j + d j * r j, fpos m d r s j + d j * s j,
              fpos m d r s j + d j * r j + d j * s j} := by
        intro i hi
        rw [mem_filter, mem_range] at hi
        rw [mem_union, mem_filter, mem_range]
        rcases lt_or_ge i (m j) with h | h
        · exact Or.inl ⟨h, hi.2⟩
        · have := (C.ones h hi.1).1 hi.2
          right
          simpa only [mem_insert, mem_singleton, grp] using this
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_le_four _))
    intro j
    refine ⟨?_, second j⟩
    induction j with
    | zero =>
      rw [C.m0]
      exact (card_filter_le _ _).trans (by simp)
    | succ j ih =>
      have F := C.facts (j + 1)
      have : ((range (m (j + 1))).filter fun i => dig m d r s i = 1) ⊆
          (range (fpos m d r s (j + 1))).filter fun i => dig m d r s i = 1 :=
        filter_subset_filter _ (range_subset_range.2 (by omega))
      have := card_le_card this
      have := second j
      omega
  have := key j; omega

/-- The first `m j` digits give the numerator of the word `W j`. -/
theorem pref_eq (C : Chain b K I θ W m d r s v) (j : ℕ) :
    pref (digF C.hb m d r s) (m j) = num (W j) := by
  induction j with
  | zero =>
    rw [C.m0, C.n0]
    simp [pref, digF, dig]
  | succ j ih =>
    have F := C.facts j
    have F' := C.facts (j + 1)
    set P := 2 * (r j * s j) * d j * v j with hP
    have e0 : m (j + 1) = m j + (m j + P) := by rw [C.next j]; ring
    rw [e0, pref_add, ih, C.hnum j, pref_eq_sum]
    congr 1
    set f := fpos m d r s j
    set R := d j * r j
    set Q := d j * s j
    have e1 : ∑ i ∈ range (m j + P), (digF C.hb m d r s (m j + i) : ℕ) * b ^ (m j + P - 1 - i) =
        ∑ i ∈ ({f - m j, f + R - m j, f + Q - m j, f + R + Q - m j} : Finset ℕ),
          b ^ (m j + P - 1 - i) := by
      have : ∀ i ∈ range (m j + P), (digF C.hb m d r s (m j + i) : ℕ) * b ^ (m j + P - 1 - i) =
          if i ∈ ({f - m j, f + R - m j, f + Q - m j, f + R + Q - m j} : Finset ℕ) then
            b ^ (m j + P - 1 - i) else 0 := by
        intro i hi
        have hi := mem_range.1 hi
        have h1 := C.ones (j := j) (i := m j + i) (by omega) (by omega)
        have h2 := dig_le m d r s (m j + i)
        have h3 : i ∈ ({f - m j, f + R - m j, f + Q - m j, f + R + Q - m j} : Finset ℕ) ↔
            grp m d r s j (m j + i) := by
          simp only [mem_insert, mem_singleton, grp]; omega
        show dig m d r s (m j + i) * _ = _
        split_ifs with h
        · rw [h1.2 (h3.1 h), one_mul]
        · have : dig m d r s (m j + i) = 0 := by
            have := mt h1.1 (mt h3.2 h); omega
          rw [this, zero_mul]
      rw [sum_congr rfl this, ← sum_filter]
      congr 1
      ext i
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      omega
    rw [e1, sum_insert, sum_insert, sum_insert, sum_singleton]
    · rw [show m j + P - 1 - (f - m j) = R + Q by omega,
        show m j + P - 1 - (f + R - m j) = Q by omega,
        show m j + P - 1 - (f + Q - m j) = R by omega,
        show m j + P - 1 - (f + R + Q - m j) = 0 by omega, pow_add]
      ring
    all_goals simp only [mem_insert, mem_singleton]; omega

theorem ofDigits_pos {b : ℕ} (hb : 2 ≤ b) (g : ℕ → Fin b) {n : ℕ} (hn : (g n : ℕ) = 1) :
    0 < Real.ofDigits g := by
  have h1 := (ofDigits_mem_box hb g (n + 1)).1
  have h2 : (1 : ℝ) ≤ pref g (n + 1) := by
    have : 1 ≤ pref g (n + 1) := by rw [pref, hn]; omega
    exact_mod_cast this
  have h3 : (0 : ℝ) < (b : ℝ) ^ (n + 1) := by positivity
  by_contra h
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) h3.le]

/-- The distance to the convergent of stage `j`. -/
theorem approx (C : Chain b K I θ W m d r s v) (j : ℕ) :
    0 < xval C.hb m d r s - num (W j) / (b : ℝ) ^ m j ∧
      xval C.hb m d r s - num (W j) / (b : ℝ) ^ m j ≤ 1 / (b : ℝ) ^ fpos m d r s j := by
  have F := C.facts j
  have hb0 : (0 : ℝ) < b := by have := C.hb; positivity
  set g := digF C.hb m d r s with hg
  set f := fpos m d r s j with hf
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (by omega : m j ≤ f)
  have h1 := ofDigits_mul_pow C.hb g (m j)
  rw [C.pref_eq j] at h1
  set T := Real.ofDigits fun i => g (i + m j) with hT
  have e : xval C.hb m d r s - num (W j) / (b : ℝ) ^ m j = T / (b : ℝ) ^ m j := by
    rw [xval, ← hg, eq_div_iff (by positivity), sub_mul, h1]
    field_simp; ring
  have hT0 : 0 < T := ofDigits_pos C.hb _ (n := t) (by
    show dig m d r s (t + m j) = 1
    rw [add_comm, ← ht]; exact dig_f m d r s j)
  have hT1 : T * (b : ℝ) ^ t ≤ 1 := by
    have h2 := (ofDigits_mem_box C.hb (fun i => g (i + m j)) t).2
    have h3 : pref (fun i => g (i + m j)) t = 0 := by
      rw [pref_eq_sum]
      refine sum_eq_zero fun i hi => ?_
      have hi := mem_range.1 hi
      have : dig m d r s (i + m j) = 0 := by
        have h4 := dig_le m d r s (i + m j)
        have h5 : dig m d r s (i + m j) ≠ 1 := by
          have := C.facts (j + 1)
          rw [Ne, C.ones (j := j) (by omega) (by omega), grp]; omega
        omega
      show dig m d r s (i + m j) * _ = 0
      rw [this, zero_mul]
    rw [h3] at h2
    simpa using h2
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [ht, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  calc T * ((b : ℝ) ^ m j * (b : ℝ) ^ t) = (T * (b : ℝ) ^ t) * (b : ℝ) ^ m j := by ring
    _ ≤ 1 * (b : ℝ) ^ m j := by gcongr

theorem f_big (C : Chain b K I θ W m d r s v) (j : ℕ) : (j + 3) * m j + 3 ≤ fpos m d r s j := by
  have := C.facts j; omega

theorem liouville (C : Chain b K I θ W m d r s v) : Liouville (xval C.hb m d r s) := by
  intro n
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by have := C.hb; omega : 1 < b)
  obtain ⟨h1, h2⟩ := C.approx n
  refine ⟨num (W n), (b : ℤ) ^ m n, ?_, ?_, ?_⟩
  · exact one_lt_pow₀ (by exact_mod_cast (by have := C.hb; omega : 1 < b)) (C.m_pos n).ne'
  · push_cast
    exact fun h => h1.ne' (sub_eq_zero.2 h)
  · push_cast
    rw [abs_of_pos h1]
    refine h2.trans_lt ?_
    rw [← pow_mul]
    refine one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ hb1 ?_)
    have := C.f_big n
    have : m n * n ≤ (n + 3) * m n := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem mem_cyl (C : Chain b K I θ W m d r s v) (j : ℕ) : xval C.hb m d r s ∈ cyl (W j) := by
  have hi : Irrational (xval C.hb m d r s) := C.liouville.irrational
  obtain ⟨h1, h2⟩ := C.approx j
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by have := C.hb; omega : 1 < b)
  have hden : (den (W j) : ℝ) = (b : ℝ) ^ m j := by rw [C.hden j]; push_cast; rfl
  have e0 : ev (W j) 0 = num (W j) / (b : ℝ) ^ m j := by rw [ev_zero (C.pos j), hden]
  refine mem_cyl_of_Icc (C.pos j) hi ⟨by rw [e0]; linarith, ?_⟩
  have e1 := ev_sub (C.pos j) le_rfl zero_le_one
  have e2 : (-1 : ℝ) ^ (W j).length = 1 := (Nat.even_iff.2 (C.even j)).neg_one_pow
  rw [e2, e0, hden] at e1
  have h3 : (den' (W j) : ℝ) ≤ (b : ℝ) ^ m j := by
    rw [← hden]; exact_mod_cast den'_le_den (C.pos j)
  have hbm : (0 : ℝ) < (b : ℝ) ^ m j := by positivity
  have h4 : 1 / (b : ℝ) ^ fpos m d r s j ≤
      1 * (1 - 0) / (((b : ℝ) ^ m j + den' (W j) * 1) * ((b : ℝ) ^ m j + den' (W j) * 0)) := by
    rw [sub_zero, one_mul]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h5 : (b : ℝ) ^ (1 + 2 * m j) ≤ (b : ℝ) ^ fpos m d r s j := by
      refine pow_le_pow_right₀ hb1.le ?_
      have := C.f_big j
      have : 2 * m j ≤ (j + 3) * m j := Nat.mul_le_mul_right _ (by omega)
      omega
    refine le_trans ?_ h5
    have h6 : (2 : ℝ) ≤ b := by exact_mod_cast C.hb
    rw [pow_add, pow_one, two_mul, pow_add, mul_zero, add_zero, mul_one]
    calc ((b : ℝ) ^ m j + den' (W j)) * (b : ℝ) ^ m j ≤ (2 * (b : ℝ) ^ m j) * (b : ℝ) ^ m j := by
          gcongr; linarith
      _ ≤ _ := by rw [mul_assoc]; gcongr
  linarith

theorem normal (C : Chain b K I θ W m d r s v) : NormalCF (xval C.hb m d r s) := by
  choose B hB1 hB2 hB3 using C.word
  exact normal_of_ctl (C.mem_cyl 0).1 (fun j => (C.mem_cyl j).2) hB1 hB2 fun j =>
    (need_facts j (W j) (m j)).2.2.2.trans (hB3 j)

theorem digit_eq (C : Chain b K I θ W m d r s v) (i : ℕ) :
    digit b (xval C.hb m d r s) i = dig m d r s i := by
  rw [xval, digit_ofDigits C.hb]
  · rfl
  · intro n
    have F := C.facts n
    have F' := C.facts (n + 1)
    have hb := C.hb
    refine ⟨m (n + 1), ?_, ?_⟩
    · omega
    · show dig m d r s (m (n + 1)) ≠ b - 1
      have h1 := dig_le m d r s (m (n + 1))
      have h2 : dig m d r s (m (n + 1)) ≠ 1 := by
        have := C.facts (n + 1 + 1)
        rw [Ne, C.ones le_rfl (by omega), grp]; omega
      omega

end Chain

end QueffelecContinuedFractionNormal
