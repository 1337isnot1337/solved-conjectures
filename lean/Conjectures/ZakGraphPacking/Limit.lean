import Conjectures.ZakGraphPacking.Prescribe
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Profiles along a sequence of graphs

The limits of the written proof are taken along an ultrafilter on the index set. A profile is the
set of indices, in the order of decreasing degree, of the neighbours of a vertex among the first
`L` vertices. A finite set is *supported* when it is the profile of a positive fraction of the
vertices at every level `L`.
-/

open Finset Filter

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-- The vertex with index `i` exists and is adjacent to `v`. -/
def AdjN {n : ℕ} (F : SimpleGraph (Fin n)) (i : ℕ) (v : Fin n) : Prop :=
  ∃ h : i < n, F.Adj ⟨i, h⟩ v

/-- The degree of the vertex with index `i`, and zero when there is none. -/
def degN {n : ℕ} (F : SimpleGraph (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then F.degree ⟨i, h⟩ else 0

/-- The profile of `v` on the first `L` vertices. -/
def prof {n : ℕ} (F : SimpleGraph (Fin n)) (L : ℕ) (v : Fin n) : Finset ℕ :=
  (range L).filter fun i => AdjN F i v

lemma card_adjN {n : ℕ} (F : SimpleGraph (Fin n)) (i : ℕ) :
    (univ.filter fun v => AdjN F i v).card = degN F i := by
  unfold degN
  split_ifs with h
  · rw [← card_neighborFinset_eq_degree]
    congr 1; ext v
    simp only [mem_filter, mem_univ, true_and, mem_neighborFinset]
    exact ⟨fun ⟨_, e⟩ => e, fun e => ⟨h, e⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun v _ ⟨h', _⟩ => h h'

lemma sum_degN_le {n : ℕ} (F : SimpleGraph (Fin n)) (s : Finset ℕ) :
    ∑ i ∈ s, degN F i ≤ ∑ v, F.degree v := by
  have h1 : ∑ i ∈ s, degN F i = ∑ i ∈ s.filter (· < n), degN F i := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact dite_eq_right h
  have h2 : ∑ v, F.degree v = ∑ i ∈ range n, degN F i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun v _ => ?_
    unfold degN; rw [dite_eq_left v.2]
  rw [h1, h2]
  exact sum_le_sum_of_subset fun i hi => mem_range.mpr (mem_filter.mp hi).2

/-- A sequence of graphs of unbounded order, with vertices ordered by decreasing degree and at
most three times as many edges as vertices. -/
structure Good (U : Ultrafilter ℕ) (n : ℕ → ℕ) (F : ∀ k, SimpleGraph (Fin (n k))) : Prop where
  big : ∀ N, ∀ᶠ k in U, N ≤ n k
  anti : ∀ k (i j : Fin (n k)), i ≤ j → (F k).degree j ≤ (F k).degree i
  sum : ∀ᶠ k in U, ∑ v, (F k).degree v ≤ 6 * n k

/-- The vertices of `X` with the profile `I` at level `L`. -/
def cls {n : ℕ} (F : SimpleGraph (Fin n)) (X : Finset (Fin n)) (L : ℕ) (I : Finset ℕ) :
    Finset (Fin n) := X.filter fun v => prof F L v = I.filter (· < L)

/-- The set `I` is the profile of a positive fraction of the vertices. -/
def Supp (U : Ultrafilter ℕ) (n : ℕ → ℕ) (F : ∀ k, SimpleGraph (Fin (n k))) (I : Finset ℕ) :
    Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ L, ∀ᶠ k in U, ρ * n k ≤ (cls (F k) univ L I).card

variable {U : Ultrafilter ℕ} {n : ℕ → ℕ} {F : ∀ k, SimpleGraph (Fin (n k))}

lemma prof_mono {m : ℕ} {F : SimpleGraph (Fin m)} {L L' : ℕ} (h : L ≤ L') {v : Fin m}
    {I : Finset ℕ} (hv : prof F L' v = I.filter (· < L')) : prof F L v = I.filter (· < L) := by
  ext i
  have := Finset.ext_iff.mp hv i
  simp only [prof, mem_filter, mem_range] at this ⊢
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(this.mp ⟨by omega, h2⟩).1, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (this.mpr ⟨h1, by omega⟩).2⟩

lemma Good.tail (h : Good U n F) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ L, ∀ᶠ k in U, (∑ i ∈ Ico R L, degN (F k) i : ℝ) ≤ ε * n k := by
  by_contra hc
  push Not at hc
  have key : ∀ m : ℕ, ∃ R, ∀ᶠ k in U, m * (ε * n k) ≤ (∑ i ∈ range R, degN (F k) i : ℝ) := by
    intro m
    induction m with
    | zero => exact ⟨0, Eventually.of_forall fun k => by simp⟩
    | succ m ih =>
      obtain ⟨R, hR⟩ := ih
      obtain ⟨L, hL⟩ := hc R
      refine ⟨max R L, ?_⟩
      filter_upwards [hR, hL] with k h1 h2
      have h3 : (∑ i ∈ range R, degN (F k) i : ℝ) + ∑ i ∈ Ico R (max R L), (degN (F k) i : ℝ) =
          ∑ i ∈ range (max R L), (degN (F k) i : ℝ) := by
        rw [range_eq_Ico, range_eq_Ico]
        exact sum_Ico_consecutive _ (Nat.zero_le _) (le_max_left _ _)
      have h4 : ∑ i ∈ Ico R L, (degN (F k) i : ℝ) ≤ ∑ i ∈ Ico R (max R L), (degN (F k) i : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (le_max_right _ _))
          fun _ _ _ => Nat.cast_nonneg _
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / ε)
  rw [div_lt_iff₀ hε] at hm
  obtain ⟨R, hR⟩ := key m
  obtain ⟨k, h1, h2, h3⟩ := (hR.and ((h.big 1).and h.sum)).exists
  have h4 : (∑ i ∈ range R, degN (F k) i : ℝ) ≤ 6 * n k := by
    exact_mod_cast (sum_degN_le (F k) (range R)).trans h3
  have h5 : (1 : ℝ) ≤ n k := by exact_mod_cast h2
  nlinarith

lemma Good.decay (h : Good U n F) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ L, R ≤ L → ∀ᶠ k in U, ∀ v : Fin (n k), L ≤ v.val →
      (L * (F k).degree v : ℝ) ≤ ε * n k := by
  obtain ⟨R, hR⟩ := h.tail (half_pos hε)
  refine ⟨2 * R, fun L hL => ?_⟩
  filter_upwards [hR L] with k hk v hv
  have h1 : ((Ico R L).card • (F k).degree v : ℕ) ≤ ∑ i ∈ Ico R L, degN (F k) i := by
    refine card_nsmul_le_sum _ _ _ fun i hi => ?_
    have hi' := (mem_Ico.mp hi).2
    unfold degN
    rw [dite_eq_left (by omega : i < n k)]
    exact h.anti k _ _ (Fin.le_def.mpr (by simp only; omega))
  rw [Nat.card_Ico, smul_eq_mul] at h1
  have h2 := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast [Nat.cast_sub (by omega : R ≤ L)] at h2
  have h3 : (2 * R : ℝ) ≤ L := by exact_mod_cast hL
  have h4 : (0 : ℝ) ≤ (F k).degree v := Nat.cast_nonneg _
  nlinarith

/-- Every linear family of vertices contains a linear family with a common profile. -/
lemma Good.exists_supp (h : Good U n F) (X : ℕ → ∀ k, Finset (Fin (n k)))
    (hX : ∀ k L L', L ≤ L' → X L' k ⊆ X L k) {c : ℝ} (hc : 0 < c)
    (hl : ∀ L, ∀ᶠ k in U, c * n k ≤ (X L k).card) :
    ∃ I, ∃ ρ : ℝ, 0 < ρ ∧ ∀ L, ∀ᶠ k in U, ρ * n k ≤ (cls (F k) (X L k) L I).card := by
  obtain ⟨R, hR⟩ := h.tail (half_pos hc)
  by_contra hcon
  push Not at hcon
  have hρ : 0 < c / 2 / 2 ^ R := by positivity
  have hch : ∀ I, ∃ L, ∀ᶠ k in U,
      ((cls (F k) (X L k) L I).card : ℝ) < c / 2 / 2 ^ R * n k := fun I => by
    obtain ⟨L, hL⟩ := hcon I _ hρ
    exact ⟨L, hL⟩
  choose l hl' using hch
  set M := max R ((range R).powerset.sup l) with hM
  have h1 : ∀ᶠ k in U, ∀ I ∈ (range R).powerset,
      ((cls (F k) (X (l I) k) (l I) I).card : ℝ) < c / 2 / 2 ^ R * n k :=
    (eventually_all_finset _).mpr fun I _ => hl' I
  obtain ⟨k, h1, h2, h3⟩ := (h1.and ((hl M).and (hR M))).exists
  have hsub : X M k ⊆ ((Ico R M).biUnion fun i => univ.filter fun v => AdjN (F k) i v) ∪
      (range R).powerset.biUnion fun I => cls (F k) (X M k) M I := by
    intro v hv
    rw [mem_union]
    by_cases hv' : ∃ i ∈ Ico R M, AdjN (F k) i v
    · obtain ⟨i, hi, hi'⟩ := hv'
      exact Or.inl (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hi'⟩⟩)
    · push Not at hv'
      refine Or.inr (mem_biUnion.mpr ⟨prof (F k) M v, ?_, mem_filter.mpr ⟨hv, ?_⟩⟩)
      · rw [mem_powerset]
        intro i hi
        obtain ⟨h4, h5⟩ := mem_filter.mp hi
        by_contra h6
        rw [mem_range] at h4 h6
        exact hv' i (mem_Ico.mpr ⟨by omega, h4⟩) h5
      · ext i; simp only [prof, mem_filter, mem_range]; tauto
  have h4 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le))
  simp only [card_adjN] at h4
  have h5 : ∀ I ∈ (range R).powerset, ((cls (F k) (X M k) M I).card : ℝ) ≤
      c / 2 / 2 ^ R * n k := by
    intro I hI
    refine le_trans ?_ (h1 I hI).le
    have hle : l I ≤ M := (le_sup (f := l) hI).trans (le_max_right _ _)
    refine Nat.cast_le.mpr (card_le_card fun v hv => ?_)
    obtain ⟨h6, h7⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hX k _ _ hle h6, prof_mono hle h7⟩
  have h6 := (Nat.cast_le (α := ℝ)).mpr h4
  push_cast at h6
  have h7 := sum_le_card_nsmul _ _ _ h5
  have h8 : ∃ I ∈ (range R).powerset, ((cls (F k) (X M k) M I).card : ℝ) <
      c / 2 / 2 ^ R * n k := by
    refine ⟨∅, by simp, lt_of_le_of_lt ?_ (h1 ∅ (by simp))⟩
    have hle : l ∅ ≤ M := (le_sup (f := l) (by simp)).trans (le_max_right _ _)
    refine Nat.cast_le.mpr (card_le_card fun v hv => ?_)
    obtain ⟨h6, h7⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hX k _ _ hle h6, prof_mono hle h7⟩
  have h7' := sum_lt_sum h5 h8
  rw [sum_const, card_powerset, card_range, nsmul_eq_mul] at h7'
  push_cast at h7'
  have h9 : (2 : ℝ) ^ R * (c / 2 / 2 ^ R * n k) = c / 2 * n k := by field_simp
  rw [h9] at h7'
  linarith

/-- The first `L` vertices. -/
def ctr (n L : ℕ) : Finset (Fin n) := univ.filter fun v => v.val < L

lemma card_ctr_le (n L : ℕ) : (ctr n L).card ≤ L := by
  have : (ctr n L).card ≤ (range L).card :=
    card_le_card_of_injOn (fun v => v.val) (fun v hv => by
      simpa using (mem_filter.mp hv).2) fun v _ w _ e => Fin.ext e
  simpa using this

/-- **Packing by prescribed profiles.** -/
lemma packs_of_profiles {G H : ∀ k, SimpleGraph (Fin (n k))} (hG : Good U n G) (hH : Good U n H)
    {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1)
    (dG : ∀ᶠ k in U, ∀ x, ((G k).degree x : ℝ) ≤ (1 - γ) * n k)
    (dH : ∀ᶠ k in U, ∀ x, ((H k).degree x : ℝ) ≤ (1 - γ) * n k)
    (φ ψ : ℕ → Finset ℕ) (Φ Ψ : Finset (Finset ℕ)) (hφ : ∀ i, φ i ∈ Φ) (hψ : ∀ i, ψ i ∈ Ψ)
    (sφ : ∀ I ∈ Φ, Supp U n H I) (sψ : ∀ I ∈ Ψ, Supp U n G I)
    (hc : ∀ i j, i ∈ ψ j → j ∉ φ i) : ∀ᶠ k in U, Packs (G k) (H k) := by
  have low : ∀ (F : ∀ k, SimpleGraph (Fin (n k))) (A : Finset (Finset ℕ)),
      (∀ I ∈ A, Supp U n F I) → ∃ ρ : ℝ, 0 < ρ ∧ ∀ I ∈ A, ∀ L, ∀ᶠ k in U,
        ρ * n k ≤ (cls (F k) univ L I).card := by
    intro F A
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_pos, by simp⟩
    | insert I A _ ih =>
      intro hA
      obtain ⟨ρ, r1, r2⟩ := ih fun J hJ => hA J (mem_insert_of_mem hJ)
      obtain ⟨ρ', r3, r4⟩ := hA I (mem_insert_self _ _)
      refine ⟨min ρ ρ', lt_min r1 r3, fun J hJ L => ?_⟩
      rcases mem_insert.mp hJ with rfl | hJ
      · filter_upwards [r4 L] with k hk
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans hk
      · filter_upwards [r2 J hJ L] with k hk
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hk
  obtain ⟨ρ, r1, r2⟩ := low H Φ sφ
  obtain ⟨ρ', r3, r4⟩ := low G Ψ sψ
  obtain ⟨κ, κ0, hκ⟩ := prescribe.{0, 0} h0 h1 (lt_min r1 r3)
  obtain ⟨R, hR⟩ := hG.decay κ0
  obtain ⟨R', hR'⟩ := hH.decay κ0
  set L := max 1 (max R R')
  obtain ⟨N, hN⟩ := hκ L (le_max_left _ _)
  have e1 : ∀ᶠ k in U, ∀ I ∈ Φ, ρ * n k ≤ (cls (H k) univ L I).card :=
    (eventually_all_finset _).mpr fun I hI => r2 I hI L
  have e2 : ∀ᶠ k in U, ∀ I ∈ Ψ, ρ' * n k ≤ (cls (G k) univ L I).card :=
    (eventually_all_finset _).mpr fun I hI => r4 I hI L
  filter_upwards [e1, e2, hR L ((le_max_left _ _).trans (le_max_right _ _)),
    hR' L ((le_max_right _ _).trans (le_max_right _ _)), hG.big N, hG.sum, hH.sum, dG, dH]
    with k e1 e2 e3 e4 e5 e6 e7 e8 e9
  obtain ⟨f, hf, -⟩ := hN (Fin (n k)) (Fin (n k)) (G k) (H k) (n k) e5 (Fintype.card_fin _)
    (Fintype.card_fin _) e6 e7 e8 e9 (ctr (n k) L) (ctr (n k) L) (card_ctr_le _ _)
    (card_ctr_le _ _)
    (fun x hx => e3 x (by
      by_contra h; exact hx (mem_filter.mpr ⟨mem_univ _, by omega⟩)))
    (fun x hx => e4 x (by
      by_contra h; exact hx (mem_filter.mpr ⟨mem_univ _, by omega⟩)))
    (fun c => cls (H k) univ L (φ c)) (fun c => cls (G k) univ L (ψ c))
    (fun c _ => (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
      (e1 _ (hφ c)))
    (fun c _ => (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans
      (e2 _ (hψ c)))
    (fun c hc' b hb d hd a ha hca hbd => by
      have a1 := Finset.ext_iff.mp (mem_filter.mp ha).2 c
      have a2 := Finset.ext_iff.mp (mem_filter.mp hb).2 d
      simp only [prof, mem_filter, mem_range] at a1 a2
      exact hc c d (a1.mp ⟨(mem_filter.mp hc').2, c.2, hca⟩).1
        (a2.mp ⟨(mem_filter.mp hd).2, d.2, hbd.symm⟩).1)
    ∅ ∅ (by simp; positivity) (by simp; exact mul_nonneg (by linarith) (Nat.cast_nonneg _))
    (by simp) (by simp)
  exact ⟨f, hf⟩

end

end ZakGraphPacking
