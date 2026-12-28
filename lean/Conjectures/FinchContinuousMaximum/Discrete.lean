import Conjectures.FinchContinuousMaximum.Contact

/-!
# The discrete sequence and the common supporting lines

`discrete` is Finch's sequence `a₁ = 1`, `a_m = max_{1 ≤ j < m} (j + 1) (m - a_j)`. A triple
`(k, v, s)` is `Shared` when both functions have value `v` at `k` and the line of slope `s`
through that point lies below both. The successor map `next` preserves this property.
-/

open Set

namespace FinchContinuousMaximum

/-- Finch's discrete sequence. The value at 0 is not used. -/
def discrete (m : ℕ) : ℤ :=
  if h : 2 ≤ m then
    (Finset.Ico 1 m).attach.sup'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Ico.mpr (by lia)))
      fun j => ((j.1 : ℤ) + 1) * (m - discrete j.1)
  else 1
termination_by m
decreasing_by exact (Finset.mem_Ico.mp j.2).2

lemma discrete_one : discrete 1 = 1 := by
  rw [discrete]; simp

/-- The recursive maximum of the discrete sequence. -/
theorem discrete_isGreatest {m : ℕ} (hm : 2 ≤ m) :
    IsGreatest ((fun j : ℕ => ((j : ℤ) + 1) * (m - discrete j)) '' Ico 1 m) (discrete m) := by
  have hne : (Finset.Ico 1 m).attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr (Finset.nonempty_Ico.mpr (by lia))
  have hval : discrete m = (Finset.Ico 1 m).attach.sup' hne
      fun j => ((j.1 : ℤ) + 1) * (m - discrete j.1) := by
    rw [discrete, dite_eq_left hm]
  rw [hval]
  constructor
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne
      fun j => ((j.1 : ℤ) + 1) * (m - discrete j.1)
    exact ⟨j.1, Finset.mem_Ico.mp j.2, hj.symm⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact Finset.le_sup' (fun j : {x // x ∈ Finset.Ico 1 m} =>
      ((j.1 : ℤ) + 1) * (m - discrete j.1)) (Finset.mem_attach _ ⟨j, Finset.mem_Ico.mpr hj⟩)

lemma discrete_two_mul_le {m : ℕ} (hm : 1 ≤ m) : 2 * ((m : ℤ) - 1) ≤ discrete m := by
  rcases hm.eq_or_lt with rfl | h
  · simp [discrete_one]
  · have := (discrete_isGreatest h).2 ⟨1, ⟨le_rfl, h⟩, rfl⟩
    simp only [discrete_one] at this
    push_cast at this
    linarith

lemma discrete_self_le {m : ℕ} (hm : 1 ≤ m) : (m : ℤ) ≤ discrete m := by
  rcases hm.eq_or_lt with rfl | h
  · simp [discrete_one]
  · have := discrete_two_mul_le hm
    lia

/-- Every constraint line lies below the discrete sequence at every index. -/
lemma discrete_line_le {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) :
    ((j : ℤ) + 1) * (m - discrete j) ≤ discrete m := by
  rcases lt_or_ge j m with h | h
  · exact (discrete_isGreatest (by lia)).2 ⟨j, ⟨hj, h⟩, rfl⟩
  · have h1 := discrete_self_le hj
    have h2 := discrete_self_le hm
    have : ((j : ℤ) + 1) * (m - discrete j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by lia) (by lia)
    lia

lemma discrete_line_le_real {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) :
    ((j : ℝ) + 1) * (m - (discrete j : ℝ)) ≤ (discrete m : ℝ) := by
  exact_mod_cast discrete_line_le hm hj

/-- The successor `(k, v, s) ↦ (v + (k + 1) s, (k + 1)² s, k + 1)`. -/
def next (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (t.2.1 + (t.1 + 1) * t.2.2, (t.1 + 1) ^ 2 * t.2.2, t.1 + 1)

/-- The three starting triples. -/
def starts : Set (ℕ × ℕ × ℕ) := {(1, 1, 1), (2, 2, 1), (2, 2, 2)}

/-- Both functions have value `v` at `k`, and the line of slope `s` there lies below both. -/
structure Shared (a : ℝ → ℝ) (t : ℕ × ℕ × ℕ) : Prop where
  one_le : 1 ≤ t.1
  slope_pos : 1 ≤ t.2.2
  value : a t.1 = t.2.1
  value_discrete : discrete t.1 = t.2.1
  support : ∀ x : ℝ, 1 ≤ x → (t.2.1 : ℝ) + t.2.2 * (x - t.1) ≤ a x
  support_discrete : ∀ m : ℕ, 1 ≤ m → (t.2.1 : ℝ) + t.2.2 * (m - t.1) ≤ discrete m

namespace Shared

variable {a : ℝ → ℝ} {t : ℕ × ℕ × ℕ}

lemma lt_next (ht : Shared a t) : t.1 < (next t).1 := by
  have := ht.slope_pos
  simp only [next]
  nlinarith

lemma contact_next (h : IsFinch a) (ht : Shared a t) :
    contact a (next t).1 = t.1 ∧ a (next t).1 = (next t).2.1 := by
  have h1 : (1 : ℝ) ≤ t.1 := by exact_mod_cast ht.one_le
  have hx : 2 ≤ (next t).1 := by have := ht.lt_next; have := ht.one_le; lia
  have := h.of_support (x := (next t).1) (y := t.1) (s := t.2.2) (by exact_mod_cast hx) h1
    (by positivity) (fun x hx => by rw [ht.value]; exact ht.support x hx)
    (by rw [ht.value]; simp [next])
  exact ⟨this.1, by rw [this.2]; simp [next]⟩

lemma discrete_next (ht : Shared a t) : discrete (next t).1 = (next t).2.1 := by
  have hlt := ht.lt_next
  have hx : 2 ≤ (next t).1 := by have := ht.one_le; lia
  have hval : ((t.1 : ℤ) + 1) * (((next t).1 : ℕ) - discrete t.1) = (next t).2.1 := by
    rw [ht.value_discrete]; simp only [next]; push_cast; ring
  apply le_antisymm
  · obtain ⟨j, hj, hjx⟩ := (discrete_isGreatest hx).1
    rw [← hjx]
    have := constraint_le_of_support (k := t.1) (v := t.2.1) (s := t.2.2) (u := j)
      (w := discrete j) (by positivity) (by positivity) (ht.support_discrete j hj.1)
    simp only [next]
    push_cast
    exact_mod_cast this
  · rw [← hval]
    exact discrete_line_le (by lia) ht.one_le

lemma next (h : IsFinch a) (ht : Shared a t) : Shared a (next t) := by
  have hv := (ht.contact_next h).2
  have hd := ht.discrete_next
  have hlt := ht.lt_next
  have h1 : (1 : ℝ) ≤ t.1 := by exact_mod_cast ht.one_le
  refine ⟨by lia, by simp [FinchContinuousMaximum.next], hv, hd, fun x hx => ?_, fun m hm => ?_⟩
  · have := h.line_le hx h1
    rw [ht.value] at this
    simp only [FinchContinuousMaximum.next]
    push_cast
    linarith
  · have := discrete_line_le_real hm ht.one_le
    rw [ht.value_discrete] at this
    simp only [FinchContinuousMaximum.next]
    push_cast at this ⊢
    linarith

lemma iterate (h : IsFinch a) (ht : Shared a t) (n : ℕ) :
    Shared a (FinchContinuousMaximum.next^[n] t) := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next h

end Shared

lemma discrete_two : discrete 2 = 2 := by
  apply le_antisymm
  · obtain ⟨j, hj, hjx⟩ := (discrete_isGreatest le_rfl).1
    obtain rfl : j = 1 := by have := hj.1; have := hj.2; lia
    rw [← hjx]; simp [discrete_one]
  · have := discrete_self_le (m := 2) (by norm_num)
    exact_mod_cast this

lemma shared_of_mem_starts {a : ℝ → ℝ} (h : IsFinch a) {t : ℕ × ℕ × ℕ} (ht : t ∈ starts) :
    Shared a t := by
  have hd : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ discrete m := fun m hm => by
    exact_mod_cast discrete_self_le hm
  have hd2 : ∀ m : ℕ, 1 ≤ m → 2 * ((m : ℝ) - 1) ≤ discrete m := fun m hm => by
    exact_mod_cast discrete_two_mul_le hm
  rcases ht with rfl | rfl | rfl
  · refine ⟨le_rfl, le_rfl, by simpa using h.one, by simpa using discrete_one,
      fun x hx => ?_, fun m hm => ?_⟩
    · push_cast; linarith [h.self_le hx]
    · push_cast; linarith [hd m hm]
  · refine ⟨by norm_num, le_rfl, by simpa using h.two, by simpa using discrete_two,
      fun x hx => ?_, fun m hm => ?_⟩
    · push_cast; linarith [h.self_le hx]
    · push_cast; linarith [hd m hm]
  · refine ⟨by norm_num, by norm_num, by simpa using h.two, by simpa using discrete_two,
      fun x hx => ?_, fun m hm => ?_⟩
    · push_cast; linarith [h.two_mul_le hx]
    · push_cast; linarith [hd2 m hm]

/-- Coincidence at every triple obtained from the three starting ones. -/
theorem IsFinch.coincidence {a : ℝ → ℝ} (h : IsFinch a) {t : ℕ × ℕ × ℕ} (ht : t ∈ starts)
    (n : ℕ) : a (next^[n] t).1 = (next^[n] t).2.1 ∧
      discrete (next^[n] t).1 = (next^[n] t).2.1 :=
  have := (shared_of_mem_starts h ht).iterate h n
  ⟨this.value, this.value_discrete⟩

/-- Finch's conjecture: the two functions agree at infinitely many positive integers. -/
theorem IsFinch.infinite_coincidences {a : ℝ → ℝ} (h : IsFinch a) :
    {k : ℕ | 1 ≤ k ∧ a k = discrete k}.Infinite := by
  have hs : ((1, 1, 1) : ℕ × ℕ × ℕ) ∈ starts := by simp [starts]
  have hsh := fun n => (shared_of_mem_starts h hs).iterate h n
  refine infinite_of_injective_forall_mem (f := fun n => (next^[n] (1, 1, 1)).1)
    (strictMono_nat_of_lt_succ fun n => ?_).injective fun n => ⟨(hsh n).one_le, ?_⟩
  · rw [Function.iterate_succ_apply']
    exact (hsh n).lt_next
  · rw [(hsh n).value, (hsh n).value_discrete]; simp

/-- A coincidence inside a linear piece: both functions have value 12 at 6. -/
theorem IsFinch.six {a : ℝ → ℝ} (h : IsFinch a) : a 6 = 12 ∧ discrete 6 = 12 := by
  refine ⟨by rw [(h.piece_five_eight (by norm_num) (by norm_num)).2]; norm_num, ?_⟩
  apply le_antisymm
  · obtain ⟨j, hj, hjx⟩ := (discrete_isGreatest (m := 6) (by norm_num)).1
    rw [← hjx]
    simp only
    rcases hj.1.eq_or_lt with rfl | h2
    · rw [discrete_one]; norm_num
    · have h1 := discrete_two_mul_le hj.1
      have h2 : (2 : ℤ) ≤ j := by exact_mod_cast h2
      push_cast
      nlinarith
  · have := discrete_line_le (m := 6) (j := 2) (by norm_num) (by norm_num)
    rw [discrete_two] at this
    norm_num at this
    exact this

end FinchContinuousMaximum
