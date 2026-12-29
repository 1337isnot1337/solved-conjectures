import Conjectures.BugeaudCantorSelfNormal.Orbit
import Conjectures.BugeaudCantorSelfNormal.Gap
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The number of digit words on a parameter interval

`brn β ξ n J` is the number of different words of the first `n` digits for parameters in `J`. On
an interval each word is realized on an order-convex set, which begins at its entry point.
-/

open Set PisotRajchmanNormality

namespace BugeaudCantorSelfNormal

/-- The number of words of length `n` realized on `J`. -/
noncomputable def brn (β ξ : ℝ → ℝ) (n : ℕ) (J : Set ℝ) : ℕ := (word β ξ n '' J).ncard

/-- The entry point of the parameters in `J` with the word `w`. -/
noncomputable def entry (β ξ : ℝ → ℝ) (n : ℕ) (J : Set ℝ) (w : List ℕ) : ℝ :=
  sInf {y ∈ J | word β ξ n y = w}

/-- The words realized on `J` whose entry point lies in `J'`. -/
def entering (β ξ : ℝ → ℝ) (n : ℕ) (J J' : Set ℝ) : Set (List ℕ) :=
  {w ∈ word β ξ n '' J | entry β ξ n J w ∈ J'}

/-- A finite set in a linear order without three increasing elements has at most two elements. -/
lemma ncard_le_two {α : Type*} [LinearOrder α] {S : Set α} (hS : S.Finite)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → False) : S.ncard ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (two_lt_ncard hS).1 (not_le.1 hc)
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · exact h a ha b hb c hc h1 h2
  · exact h a ha b hb c hc h1 h2
  · exact h a ha c hc b hb h3 h2
  · exact h c hc a ha b hb h3 h1
  · exact h b hb a ha c hc h1 h3
  · exact h b hb c hc a ha h2 h3
  · exact h c hc b hb a ha h2 h1
  · exact h c hc b hb a ha h2 h1

lemma lt_of_append_lt {v w x : List ℕ} (h : v ++ w < v ++ x) : w < x := by
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h1 | h1
  · exact lt_asymm h (List.append_left_lt h1)
  · exact absurd h (h1 ▸ lt_irrefl _)

lemma card_allWords (a n : ℕ) : (allWords a n).card ≤ (a + 1) ^ n := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    refine (Finset.card_image₂_le _ _ _).trans ?_
    rw [Finset.card_range, pow_succ, mul_comm]
    gcongr

namespace Family

variable {β ξ β' ξ' : ℝ → ℝ} {A B D κ : ℝ} (F : Family β ξ β' ξ' A B D κ)
include F

lemma image_subset {J : Set ℝ} (hJ : J ⊆ Icc 0 1) (n : ℕ) :
    word β ξ n '' J ⊆ allWords ⌊B⌋₊ n := by
  rintro _ ⟨y, hy, rfl⟩
  exact digs_mem_allWords (by linarith [F.one_lt_base (hJ hy)]) (F.base y (hJ hy)).2 n
    (F.start y (hJ hy))

lemma image_finite {J : Set ℝ} (hJ : J ⊆ Icc 0 1) (n : ℕ) : (word β ξ n '' J).Finite :=
  (Finset.finite_toSet _).subset (F.image_subset hJ n)

lemma brn_le_pow {J : Set ℝ} (hJ : J ⊆ Icc 0 1) (n : ℕ) : brn β ξ n J ≤ (⌊B⌋₊ + 1) ^ n := by
  refine (ncard_le_ncard (F.image_subset hJ n) (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  exact card_allWords _ _

lemma entering_ncard_le {J : Set ℝ} (hJ : J ⊆ Icc 0 1) (n : ℕ) (J' : Set ℝ) :
    (entering β ξ n J J').ncard ≤ brn β ξ n J :=
  ncard_le_ncard (sep_subset _ _) (F.image_finite hJ n)

/-- Words on a smaller interval: at most one of them has its entry point outside. -/
lemma brn_le_entering {J : Set ℝ} (hJ : J ⊆ Icc 0 1) {c c' : ℝ} (hJ' : Icc c c' ⊆ J) (n : ℕ) :
    brn β ξ n (Icc c c') ≤ 1 + (entering β ξ n J (Icc c c')).ncard := by
  have hfin : (entering β ξ n J (Icc c c')).Finite := (F.image_finite hJ n).subset (sep_subset _ _)
  have h : word β ξ n '' Icc c c' ⊆ {word β ξ n c} ∪ entering β ξ n J (Icc c c') := by
    rintro _ ⟨y, hy, rfl⟩
    have hcI : c ∈ Icc c c' := ⟨le_rfl, hy.1.trans hy.2⟩
    by_cases h1 : word β ξ n y = word β ξ n c
    · exact Or.inl h1
    · refine Or.inr ⟨mem_image_of_mem _ (hJ' hy), ?_, ?_⟩
      · refine le_csInf ⟨y, hJ' hy, rfl⟩ ?_
        rintro z ⟨hz, hzw⟩
        by_contra hc
        have h2 := F.word_mono n (hJ hz) (hJ (hJ' hcI)) (not_le.1 hc).le
        rw [hzw] at h2
        exact h1 (le_antisymm h2 (F.word_mono n (hJ (hJ' hcI)) (hJ (hJ' hy)) hy.1))
      · have hmem : y ∈ {z ∈ J | word β ξ n z = word β ξ n y} := ⟨hJ' hy, rfl⟩
        refine (csInf_le ⟨0, ?_⟩ hmem).trans hy.2
        rintro z ⟨hz, -⟩; exact (hJ hz).1
  refine (ncard_le_ncard h ((finite_singleton _).union hfin)).trans ((ncard_union_le _ _).trans ?_)
  rw [ncard_singleton]

lemma word_eq_of_brn_le_one {J : Set ℝ} (hJ : J ⊆ Icc 0 1) {n : ℕ} (h : brn β ξ n J ≤ 1) {y s : ℝ}
    (hy : y ∈ J) (hs : s ∈ J) : word β ξ n y = word β ξ n s :=
  (ncard_le_one (F.image_finite hJ n)).1 h _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hs)

/-- At most two continuations by `L` digits if the orbit points vary by less than the gap. -/
lemma brn_add_le {J : Set ℝ} (hJ : J ⊆ Icc 0 1) {n L : ℕ} (hn : 1 ≤ n) {γ : ℝ}
    (hg : Gap L γ (β '' Icc 0 1))
    (hosc : ∀ y ∈ J, ∀ s ∈ J, word β ξ n y = word β ξ n s → |orb β ξ n y - orb β ξ n s| < γ) :
    brn β ξ (n + L) J ≤ 2 * brn β ξ n J := by
  classical
  have hf1 := F.image_finite hJ (n + L)
  have hf2 := F.image_finite hJ n
  rw [brn, brn, ncard_eq_toFinset_card _ hf1, ncard_eq_toFinset_card _ hf2]
  refine Finset.card_le_mul_card_image_of_maps_to (f := List.take n) ?_ 2 ?_
  · intro w hw
    obtain ⟨y, hy, rfl⟩ := hf1.mem_toFinset.1 hw
    rw [word_add, List.take_left' (by simp [word])]
    exact hf2.mem_toFinset.2 ⟨y, hy, rfl⟩
  · intro v _
    rw [← ncard_coe_finset]
    refine ncard_le_two (Finset.finite_toSet _) fun a ha b hb c hc hab hbc => ?_
    simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq] at ha hb hc
    obtain ⟨⟨y₁, h₁, rfl⟩, e₁⟩ := ha
    obtain ⟨⟨y₂, h₂, rfl⟩, e₂⟩ := hb
    obtain ⟨⟨y₃, h₃, rfl⟩, e₃⟩ := hc
    rw [word_add, List.take_left' (by simp [word])] at e₁ e₂ e₃
    simp only [word_add, e₁, e₂, e₃] at hab hbc
    have h4 := hg _ (mem_image_of_mem _ (hJ h₁)) _ (mem_image_of_mem _ (hJ h₂)) _
      (mem_image_of_mem _ (hJ h₃)) _ (orb_mem' hn) _ (orb_mem' hn) _ (orb_mem' hn)
      (lt_of_append_lt hab) (lt_of_append_lt hbc)
    have h5 := hosc y₃ h₃ y₁ h₁ (e₃.trans e₁.symm)
    linarith [(abs_lt.1 h5).2]

end Family

end BugeaudCantorSelfNormal
