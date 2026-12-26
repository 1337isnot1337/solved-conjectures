import Conjectures.CillerueloQuasiSidon.Options

/-!
# The arithmetic of a transition (joins.md)

At a change of stage the observation, after the new word and its shift are removed, is
`C_w + a x + r` modulo `Q`, where `a` is the old step, `x < R` the old progression index, and `r`
lies in a finite set `S` of integers (a line packed into integers, or `{0}`).

The separation condition `‖a⁻¹ d‖_Q > 2A` for `0 ≠ d ∈ D - D`, `D = S - S`, is stated here in
the equivalent form: no element `d` of `D - D` that is nonzero modulo `Q` is congruent to `a k`
with `|k| ≤ 2A` (`Separated`).

* `transition_same_word`: for a step invertible modulo `Q` and a fixed word, equal observations
  give equal indices and equal `r`.
* `transition_one_conflict`: for such a step, a fixed input `(w, x)` and any word `v`, at most one
  index of `v` can give the same observation.
* `steps_coprime`: the steps `1 + L(z+i)`, `1 ≤ i ≤ n`, are pairwise coprime when `L` is
  divisible by `1, …, n`.

The choice of the steps and shifts that achieves the separation condition is not treated here.
-/

namespace CillerueloQuasiSidon

/-- The separation condition of joins.md, `‖a⁻¹ d‖_Q > 2A` for `0 ≠ d ∈ E`. -/
def Separated (Q a A : ℕ) (E : Finset ℤ) : Prop :=
  ∀ d ∈ E, (d : ZMod Q) ≠ 0 → ∀ k : ℤ, |k| ≤ 2 * A → (a : ZMod Q) * k ≠ d

lemma diffSet_subset_diffSet_diffSet {S : Finset ℤ} {r : ℤ} (hr : r ∈ S) :
    diffSet S ⊆ diffSet (diffSet S) := fun d hd =>
  mem_diffSet.2 ⟨d, hd, 0, mem_diffSet.2 ⟨r, hr, r, hr, by ring⟩, by ring⟩

lemma eq_of_cast_eq {Q : ℕ} {u v : ℤ} (hu : 0 ≤ u ∧ u < Q) (hv : 0 ≤ v ∧ v < Q)
    (h : (u : ZMod Q) = v) : u = v := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  rwa [Int.emod_eq_of_lt hu.1 hu.2, Int.emod_eq_of_lt hv.1 hv.2] at h

lemma int_cast_ne_zero_of_lt {Q : ℕ} {k : ℤ} (hk : k ≠ 0) (h : |k| < Q) : (k : ZMod Q) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rintro ⟨m, rfl⟩
  have hm : m ≠ 0 := by rintro rfl; simp at hk
  have : (Q : ℤ) ≤ |(Q : ℤ) * m| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ Q)]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hm)
  omega

/-- **Same word.** For a step `a` invertible modulo `Q`, equal observations
`C + a x + r ≡ C + a x' + r'` with `x, x' < R ≤ A`, `R ≤ Q` and `r, r' ∈ S ⊆ [0, Q)` give `x = x'`
and `r = r'`. -/
theorem transition_same_word {Q a A R : ℕ} {S : Finset ℤ}
    (hsep : Separated Q a A (diffSet (diffSet S))) (ha : IsUnit (a : ZMod Q))
    (hRA : R ≤ A) (hRQ : R ≤ Q) (hS : ∀ r ∈ S, 0 ≤ r ∧ r < Q) (C : ZMod Q) {x x' : ℕ} (hx : x < R)
    (hx' : x' < R) {r r' : ℤ} (hr : r ∈ S) (hr' : r' ∈ S)
    (h : C + (a : ZMod Q) * x + r = C + (a : ZMod Q) * x' + r') : x = x' ∧ r = r' := by
  have hrr : r = r' := by
    by_contra hne
    have hd : r' - r ∈ diffSet (diffSet S) :=
      diffSet_subset_diffSet_diffSet hr (mem_diffSet.2 ⟨r', hr', r, hr, rfl⟩)
    have hd0 : ((r' - r : ℤ) : ZMod Q) ≠ 0 := by
      intro h0
      rw [Int.cast_sub, sub_eq_zero] at h0
      exact hne (eq_of_cast_eq (hS r hr) (hS r' hr') h0.symm)
    refine hsep _ hd hd0 ((x : ℤ) - x') ?_ ?_
    · rw [abs_le]; constructor <;> omega
    · push_cast; linear_combination h
  subst hrr
  refine ⟨?_, rfl⟩
  by_contra hne
  have hxne : (((x : ℤ) - x' : ℤ) : ZMod Q) ≠ 0 :=
    int_cast_ne_zero_of_lt (by omega) (by rw [abs_lt]; constructor <;> omega)
  have key : (a : ZMod Q) * (((x : ℤ) - x' : ℤ) : ZMod Q) = 0 := by
    push_cast; linear_combination h
  exact hxne ((ha.mul_right_eq_zero).1 key)

/-- **At most one conflict per word.** For a step `a` invertible modulo `Q`, a fixed input
`(C, x)` and any word `C'`, two
indices `y₁, y₂ < R ≤ A`, `R ≤ Q`, whose observations agree with that of the input are equal. -/
theorem transition_one_conflict {Q a A R : ℕ} {S : Finset ℤ}
    (hsep : Separated Q a A (diffSet (diffSet S))) (ha : IsUnit (a : ZMod Q))
    (hRA : R ≤ A) (hRQ : R ≤ Q) (C C' : ZMod Q) (x : ℕ) {y₁ y₂ : ℕ} (hy₁ : y₁ < R) (hy₂ : y₂ < R)
    {r₁ r₂ s₁ s₂ : ℤ} (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S) (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    (h₁ : C + (a : ZMod Q) * x + r₁ = C' + (a : ZMod Q) * y₁ + s₁)
    (h₂ : C + (a : ZMod Q) * x + r₂ = C' + (a : ZMod Q) * y₂ + s₂) : y₁ = y₂ := by
  by_contra hne
  have hyne : (((y₁ : ℤ) - y₂ : ℤ) : ZMod Q) ≠ 0 :=
    int_cast_ne_zero_of_lt (by omega) (by rw [abs_lt]; constructor <;> omega)
  have hd : (r₁ - r₂) - (s₁ - s₂) ∈ diffSet (diffSet S) :=
    mem_diffSet.2 ⟨r₁ - r₂, mem_diffSet.2 ⟨r₁, hr₁, r₂, hr₂, rfl⟩, s₁ - s₂,
      mem_diffSet.2 ⟨s₁, hs₁, s₂, hs₂, rfl⟩, rfl⟩
  have heq : (a : ZMod Q) * (((y₁ : ℤ) - y₂ : ℤ) : ZMod Q) = (((r₁ - r₂) - (s₁ - s₂) : ℤ) : ZMod Q) := by
    push_cast; linear_combination h₂ - h₁
  have hd0 : (((r₁ - r₂) - (s₁ - s₂) : ℤ) : ZMod Q) ≠ 0 := by
    rw [← heq]; exact fun h0 => hyne ((ha.mul_right_eq_zero).1 h0)
  exact hsep _ hd hd0 ((y₁ : ℤ) - y₂) (by rw [abs_le]; constructor <;> omega) heq

/-- **Pairwise coprime steps** (joins.md): if every `1 ≤ k ≤ n` divides `L`, the numbers
`1 + L (z + i)` for `1 ≤ i ≤ n` are pairwise coprime. -/
theorem steps_coprime {L z n i j : ℕ} (hL : ∀ k, 1 ≤ k → k ≤ n → k ∣ L) (hi : 1 ≤ i) (hin : i ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) (hij : i ≠ j) :
    Nat.Coprime (1 + L * (z + i)) (1 + L * (z + j)) := by
  wlog hlt : i < j generalizing i j
  · exact (this hj hjn hi hin (Ne.symm hij) (by omega)).symm
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  have hpL : ¬ p ∣ L := fun hL' => by
    have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hL' (z + i))).1 (by rwa [add_comm] at h1)
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hdiff : p ∣ L * (j - i) := by
    have e : 1 + L * (z + j) = (1 + L * (z + i)) + L * (j - i) := by
      rw [show z + j = (z + i) + (j - i) by omega, mul_add]; ring
    rw [e] at h2
    exact (Nat.dvd_add_right h1).1 h2
  rcases (Nat.Prime.dvd_mul hp).1 hdiff with h | h
  · exact hpL h
  · have hle : p ≤ j - i := Nat.le_of_dvd (by omega) h
    exact hpL (hL p hp.one_lt.le (by omega))

end CillerueloQuasiSidon
