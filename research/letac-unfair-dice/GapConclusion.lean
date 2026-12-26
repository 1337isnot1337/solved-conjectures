import GapAdvance
import GapMatrix

/-!
# Restrictions on one lighter label from normalized convolution

The statements here assume only the normalized data of Setup. In particular,
neither the earlier-unit step nor the translated matrix is an extra hypothesis.
There is no restriction on the multiplicity of representations of a sum.
-/

namespace LetacGapExcess.Setup

open Finset

variable (S : Setup)

/-- Any label of the first die, including its lighter label. -/
def Label (x : ℕ) : Prop := x = S.t ∨ ∃ i ≤ S.m, S.u i = x

/-- A gap between two successive units on the first die. -/
def Gap (g : ℕ) : Prop := ∃ i < S.m, S.u (i + 1) = S.u i + g

/-- A distance realized by nonconsecutive units on the first die. -/
def Nonconsecutive (z : ℕ) : Prop :=
  ∃ i k : ℕ, k + 1 < i ∧ i ≤ S.m ∧ S.u i = S.u k + z

/-- Units on the partner cannot differ by a length from the initial run. -/
theorem separated (j : ℕ) (hu : S.IsUnit j)
    (i k : ℕ) (hk : 0 < k) (hkp : k ≤ S.p) (h : i + k * S.r = j) : ¬ S.IsUnit i := by
  have hz := S.overfill j hu 0 k (Nat.zero_le _) (hkp.trans S.hpm) hk.ne
  rw [S.u_zero, S.hrun k hkp, show (j : ℤ) + ↑(0 : ℕ) - ↑(k * S.r) = i by omega] at hz
  intro hi
  exact zero_ne_one (hz.symm.trans hi)

/-- Joint induction for the unit step and the translated matrix. -/
theorem normalized_induction (j : ℕ) (hj : j < (S.p + 1) * S.r) :
    Step S.D S.IsUnit j ∧ (S.IsUnit j → S.Anchor j) :=
  induction_steps S.advance (fun n _ => S.separated n) S.matrix j hj

/-- All sums of gap excesses below the cutoff are partner units. -/
theorem forced (j : ℕ) (hj : S.W j) : S.IsUnit j := by
  have h0 : S.IsUnit 0 := by simpa [IsUnit] using S.hzero
  simpa using propagate (fun n hn => (S.normalized_induction n hn).1) h0 hj.2
    (by simpa using hj.1)

/-- The matrix identities hold at every forced partner unit. -/
theorem translated (j : ℕ) (hj : S.W j) : S.Anchor j :=
  (S.normalized_induction j hj.1).2 (S.forced j hj)

private theorem unit_pair (x y i j : ℕ)
    (hx : ∃ k ≤ S.m, S.u k = x) (hy : S.Label y)
    (hi : S.IsUnit i) (hj : S.IsUnit j) (heq : x + i = y + j) : x = y := by
  obtain ⟨k, hk, rfl⟩ := hx
  rcases hy with rfl | ⟨l, hl, rfl⟩
  · have hz := S.light_zero i hi k hk
    rw [show (i : ℤ) + S.u k - S.t = j by omega] at hz
    exact (zero_ne_one (hz.symm.trans hj)).elim
  · by_cases h : k = l
    · rw [h]
    have hz := S.overfill i hi k l hk hl h
    rw [show (i : ℤ) + S.u k - S.u l = j by omega] at hz
    exact (zero_ne_one (hz.symm.trans hj)).elim

/-- The sum map is injective on first-die labels times partner units. -/
theorem sum_unique (x y i j : ℕ) (hx : S.Label x) (hy : S.Label y)
    (hi : S.IsUnit i) (hj : S.IsUnit j) (heq : x + i = y + j) : x = y ∧ i = j := by
  suffices x = y by omega
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · rfl
    exact (S.unit_pair y _ j i hy (Or.inl rfl) hj hi heq.symm).symm
  exact S.unit_pair x y i j hx hy hi hj heq

/-- No positive difference between forced labels is a distance between
two first-die labels, including the lighter one. -/
theorem difference (x y i j : ℕ) (hx : S.Label x) (hy : S.Label y)
    (hi : S.W i) (hj : S.W j) (hxy : x < y) : x + i ≠ y + j := by
  intro heq
  exact hxy.ne (S.sum_unique x y i j hx hy (S.forced i hi) (S.forced j hj) heq).1

theorem gap_weight (j g : ℕ) (hj : S.W j) (hg : S.Gap g) :
    S.b (S.t + (j : ℤ) + g) = S.a := by
  obtain ⟨k, hk, h⟩ := hg
  have hw := (S.translated j hj).2 (k + 1) k (by omega) hk
  rw [ite_eq_left rfl, show (S.t : ℤ) + j + S.u (k + 1) - S.u k = S.t + (j : ℤ) + g by omega]
    at hw
  exact hw

/-- The forced translates of consecutive and nonconsecutive distances
are disjoint. -/
theorem translated_disjoint (w v g z : ℕ) (hw : S.W w) (hv : S.W v)
    (hg : S.Gap g) (hz : S.Nonconsecutive z) : w + g ≠ v + z := by
  intro heq
  obtain ⟨i, k, hki, him, h⟩ := hz
  have hzero := (S.translated v hv).2 i k (by omega) him
  rw [ite_eq_right (by omega), show (S.t : ℤ) + v + S.u i - S.u k = S.t + (w : ℤ) + g
    by omega, S.gap_weight w g hw hg] at hzero
  exact S.ha.ne' hzero

/-- Neither the forced diagonal nor its next row can meet a forced partner
unit translated by a signed difference of first-die units. -/
theorem placement (w v g i k : ℕ) (hw : S.W w) (hv : S.W v)
    (hg : g = 0 ∨ S.Gap g) (hi : i ≤ S.m) (hk : k ≤ S.m) :
    S.t + w + g + S.u k ≠ v + S.u i := by
  intro heq
  have hx : 0 < S.b (S.t + (w : ℤ) + g) ∧ S.b (S.t + (w : ℤ) + g) < 1 := by
    rcases hg with rfl | hg
    · rw [Nat.cast_zero, add_zero, (S.translated w hw).1]
      constructor <;> linarith [S.ha, S.ha']
    rw [S.gap_weight w g hw hg]
    exact ⟨S.ha, S.ha'⟩
  by_cases h : i = k
  · subst i
    rw [show (S.t : ℤ) + w + g = v by omega] at hx
    exact hx.2.ne (S.forced v hv)
  have hz := S.overfill v (S.forced v hv) i k hi hk h
  rw [show (v : ℤ) + S.u i - S.u k = S.t + (w : ℤ) + g by omega] at hz
  exact hx.1.ne' hz

/-- Distinct first-die labels in a short interval have distinct residues
modulo every positive gap excess. -/
theorem residues (e x y : ℕ) (he : e ∈ S.D) (hx : S.Label x) (hy : S.Label y)
    (hxy : x < y) (hlen : y - x < (S.p + 1) * S.r) : x % e ≠ y % e := by
  have h0 : S.IsUnit 0 := by simpa [IsUnit] using S.hzero
  apply short_interval h0 (fun n hn => (S.normalized_induction n hn).1) he hxy hlen
  intro hu
  exact hxy.ne (S.sum_unique x y (y - x) 0 hx hy hu h0 (by omega)).1

/-- The cardinality form of the short interval restriction. -/
theorem interval_bound (e : ℕ) (he : e ∈ S.D) (he' : 0 < e) (I : Finset ℕ)
    (hI : ∀ x ∈ I, S.Label x)
    (hlen : ∀ x ∈ I, ∀ y ∈ I, y - x < (S.p + 1) * S.r) : I.card ≤ e := by
  rw [← card_range e]
  apply card_le_card_of_injOn (fun x => x % e)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ he')
  · intro x hx y hy heq
    rcases lt_trichotomy x y with h | h | h
    · exact (S.residues e x y he (hI x hx) (hI y hy) h (hlen x hx y hy) heq).elim
    · exact h
    exact (S.residues e y x he (hI y hy) (hI x hx) h (hlen y hy x hx) heq.symm).elim

/-- Every positive excess has reduced numerator greater than the run length. -/
theorem gcd_bound (e : ℕ) (he : e ∈ S.D) (he' : 0 < e) :
    S.p < e / Nat.gcd e S.r := by
  have h0 : S.IsUnit 0 := by simpa [IsUnit] using S.hzero
  apply gap_bound S.hr h0 (fun n hn => (S.normalized_induction n hn).1) _ he he'
  intro k hk hkp hu
  exact S.separated _ hu 0 k hk hkp (by omega) h0

theorem excess_of_gap (e : ℕ) (hg : S.Gap (S.r + e)) : e ∈ S.D := by
  obtain ⟨i, hi, h⟩ := hg
  exact ⟨i, hi, by omega⟩

/-- No gap can exceed the minimum by exactly one. -/
theorem no_successor_gap : ¬ S.Gap (S.r + 1) := by
  intro hg
  have := S.gcd_bound 1 (S.excess_of_gap 1 hg) (by decide)
  have := Nat.div_le_self 1 (Nat.gcd 1 S.r)
  have := S.hp
  omega

/-- A gap of excess two forces any two labels bracketing the lighter
label to be at least the cutoff apart. -/
theorem excess_two (hg : S.Gap (S.r + 2)) (x y : ℕ)
    (hx : S.Label x) (hy : S.Label y) (hxt : x < S.t) (hty : S.t < y) :
    (S.p + 1) * S.r ≤ y - x := by
  by_contra! h
  have he := S.excess_of_gap 2 hg
  have ht : S.Label S.t := Or.inl rfl
  have := S.residues 2 x y he hx hy (by omega) h
  have := S.residues 2 x S.t he hx ht hxt (by omega)
  have := S.residues 2 S.t y he ht hy hty (by omega)
  omega

private theorem ordered (i k : ℕ) (hik : i < k) (hk : k ≤ S.m) : S.u i < S.u k := by
  obtain ⟨z, _, h⟩ := S.gap_sum i k hik hk
  have := Nat.mul_pos (Nat.sub_pos_of_lt hik) S.hr
  omega

/-- A gap of excess p+1 forces any p-gap block containing the lighter
label to have span at least (p+1)r. -/
theorem block_bound (hg : S.Gap (S.r + (S.p + 1))) (i : ℕ) (hi : i + S.p ≤ S.m)
    (hleft : S.u i < S.t) (hright : S.t < S.u (i + S.p)) :
    (S.p + 1) * S.r ≤ S.u (i + S.p) - S.u i := by
  by_contra! h
  let A := (range (S.p + 1)).image (fun j => S.u (i + j))
  have hcard : A.card = S.p + 1 := by
    unfold A
    rw [card_image_iff.mpr, card_range]
    intro x hx y hy hxy
    have hx := mem_range.mp hx
    have hy := mem_range.mp hy
    change S.u (i + x) = S.u (i + y) at hxy
    rcases lt_trichotomy x y with h | h | h
    · exact ((S.ordered (i + x) (i + y) (by omega) (by omega)).ne hxy).elim
    · exact h
    exact ((S.ordered (i + y) (i + x) (by omega) (by omega)).ne hxy.symm).elim
  have hnot : S.t ∉ A := by
    intro ht
    obtain ⟨j, hj, heq⟩ := mem_image.mp ht
    rw [mem_range] at hj
    have hzero := S.light_zero 0 S.hzero (i + j) (by omega)
    rw [heq, zero_add, sub_self, S.hzero] at hzero
    exact one_ne_zero hzero
  have hdata : ∀ x ∈ insert S.t A,
      S.Label x ∧ S.u i ≤ x ∧ x ≤ S.u (i + S.p) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨Or.inl rfl, hleft.le, hright.le⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hj
    refine ⟨Or.inr ⟨i+j, by omega, rfl⟩, ?_, ?_⟩
    · by_cases hj0 : j = 0
      · simp [hj0]
      exact (S.ordered _ _ (by omega) (by omega)).le
    by_cases hjp : j = S.p
    · simp [hjp]
    exact (S.ordered _ _ (by omega) hi).le
  have hc := S.interval_bound _ (S.excess_of_gap _ hg) (Nat.succ_pos _) (insert S.t A)
    (fun x hx => (hdata x hx).1) (fun x hx y hy => by
      have := (hdata x hx).2.1
      have := (hdata y hy).2.2
      omega)
  rw [card_insert_of_notMem hnot, hcard] at hc
  omega

end LetacGapExcess.Setup
