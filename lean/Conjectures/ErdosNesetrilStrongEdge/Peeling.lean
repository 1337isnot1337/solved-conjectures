import Conjectures.ErdosNesetrilStrongEdge.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Two ways to finish a colouring, and peeling

`PROOF.md`, section "An integral lemma for an arbitrary conflict graph", after the clique lemma,
and section "Limits of the size argument".

For a finite graph `F = J[C]` and a real `c`, `StrictAt J C c` says that every `c - 1 - d(x)`
is positive and `∑_{x ∈ Q} 1/(c - 1 - d(x)) < 1` for every nonempty clique `Q`; here `d` is the
degree in `J[C]`.
-/

open Finset

namespace ErdosNesetrilStrongEdge

open SimpleGraph GeneralPositionNordhausGaddum

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {J : SimpleGraph V}

/-- `J[C]` satisfies the strict reciprocal clique inequality at `c`. -/
def StrictAt (J : SimpleGraph V) (C : Finset V) (c : ℝ) : Prop :=
  (∀ x ∈ C, (degIn J C x : ℝ) + 1 < c) ∧
    ∀ Q ⊆ C, Q.Nonempty → J.IsClique (Q : Set V) →
      ∑ x ∈ Q, 1 / (c - 1 - (degIn J C x : ℝ)) < 1

/-- The strict inequality passes to `J[T]` at `c - b` when every vertex of `T` has lost at least
`b` neighbours. -/
lemma StrictAt.of_subset {C T : Finset V} {c : ℝ} (hF : StrictAt J C c) (hT : T ⊆ C) (b : ℕ)
    (hb : ∀ x ∈ T, degIn J T x + b ≤ degIn J C x) : StrictAt J T (c - b) := by
  refine ⟨fun x hx => ?_, fun Q hQT hQ hcl => ?_⟩
  · have h1 := hF.1 x (hT hx)
    have h2 : (degIn J T x : ℝ) + b ≤ degIn J C x := by exact_mod_cast hb x hx
    linarith
  · refine lt_of_le_of_lt ?_ (hF.2 Q (hQT.trans hT) hQ hcl)
    apply sum_le_sum
    intro x hx
    have h1 := hF.1 x (hT (hQT hx))
    have h2 : (degIn J T x : ℝ) + b ≤ degIn J C x := by exact_mod_cast hb x (hQT hx)
    apply one_div_le_one_div_of_le (by linarith)
    linarith

/-- The strict inequality is inherited by induced subgraphs. -/
lemma StrictAt.mono {C T : Finset V} {c : ℝ} (hF : StrictAt J C c) (hT : T ⊆ C) :
    StrictAt J T c := by
  have := hF.of_subset hT 0 (fun x _ => by simpa using degIn_mono hT x)
  simpa using this

/-- If a deleted set `S` meets the neighbourhood of each surviving vertex at least `b` times,
the remaining graph satisfies the strict inequality at `c - b`. -/
lemma StrictAt.sdiff {C S : Finset V} {c : ℝ} (hF : StrictAt J C c) (hS : S ⊆ C) (b : ℕ)
    (hb : ∀ x ∈ C \ S, b ≤ degIn J S x) : StrictAt J (C \ S) (c - b) :=
  hF.of_subset sdiff_subset b fun x hx => by
    have := degIn_sdiff_add (J := J) hS x
    have := hb x hx
    omega

/-- **Finishing, part 1.** If `J[C]` satisfies the strict inequality at `c`, `|C| ≤ 2p` and
`c ≤ 2p + 2`, then `χ(J[C]) ≤ p`. -/
theorem chiOn_le_of_strict_of_card_le [Fintype V] {C : Finset V} {c : ℝ} (hF : StrictAt J C c)
    (p : ℕ) (hm : C.card ≤ 2 * p) (hc : c ≤ 2 * p + 2) : chiOn J C ≤ p := by
  set h : ℝ := 2 * p + 2 - C.card with hh_def
  have hm' : (C.card : ℝ) ≤ 2 * p := by exact_mod_cast hm
  have hh : 2 ≤ h := by rw [hh_def]; linarith
  obtain ⟨Q, hQC, hQ, hsum⟩ := cliqueLemma J C h hh
  have hS : ∑ x ∈ Q, 1 / (h + (nd J C x : ℝ)) < 1 := by
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · simp
    · refine lt_of_le_of_lt ?_ (hF.2 Q hQC hne hQ)
      apply sum_le_sum
      intro x hx
      have hxC := hQC hx
      have h1 := hF.1 x hxC
      rw [nd_add_degIn hxC]
      apply one_div_le_one_div_of_le (by linarith)
      rw [hh_def]; linarith
  have hlt : (2 * (chiOn J C : ℝ) - C.card) / h < 1 := by
    have := lt_of_le_of_lt hsum hS
    by_contra hcon
    push Not at hcon
    rw [min_eq_left hcon] at this
    exact lt_irrefl _ this
  rw [div_lt_one (by linarith), hh_def] at hlt
  have : (chiOn J C : ℝ) < p + 1 := by linarith
  have : chiOn J C < p + 1 := by exact_mod_cast this
  omega

/-- **Finishing, part 2.** If `J[C]` satisfies the strict inequality at `c`, has no independent
set of size three, and `c ≤ 2p + 1`, then `χ(J[C]) ≤ p`, without any size hypothesis. -/
theorem chiOn_le_of_strict_of_noIndepTriple [Fintype V] {C : Finset V} {c : ℝ}
    (hF : StrictAt J C c) (htri : ∀ S ⊆ C, S.card = 3 → ¬ Indep J S) (p : ℕ)
    (hc : c ≤ 2 * p + 1) : chiOn J C ≤ p := by
  by_cases hm : C.card ≤ 2 * p
  · exact chiOn_le_of_strict_of_card_le hF p hm (by linarith)
  push Not at hm
  exfalso
  have hCne : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx, hmax⟩ := exists_max_image C (nd J C) hCne
  set a := nd J C x with ha
  have hm' : (2 * p + 1 : ℝ) ≤ C.card := by exact_mod_cast hm
  have hden : ∀ y ∈ C, c - 1 - (degIn J C y : ℝ) = c - C.card + nd J C y := by
    intro y hy; rw [nd_add_degIn hy]; ring
  have hxpos : 0 < c - C.card + a := by
    have := hF.1 x hx; rw [← hden x hx]; linarith
  have hapos : (0 : ℝ) < a := by linarith
  set N := (C.erase x).filter (fun y => ¬ J.Adj x y) with hN
  have hNcard : N.card = a := card_nonnbrs hx
  have hNC : N ⊆ C := (filter_subset _ _).trans (erase_subset _ _)
  have hNne : N.Nonempty := card_pos.mp (by
    have : 0 < a := by exact_mod_cast hapos
    omega)
  have hlt := hF.2 N hNC hNne (nonnbrs_isClique htri hx)
  apply absurd hlt
  push Not
  calc (1 : ℝ) = ∑ _y ∈ N, 1 / (a : ℝ) := by
        rw [sum_const, nsmul_eq_mul, hNcard]; field_simp
    _ ≤ ∑ y ∈ N, 1 / (c - 1 - (degIn J C y : ℝ)) := by
        apply sum_le_sum
        intro y hy
        have hyC := hNC hy
        have h1 := hF.1 y hyC
        apply one_div_le_one_div_of_le (by linarith)
        rw [hden y hyC]
        have : (nd J C y : ℝ) ≤ a := by exact_mod_cast hmax y hyC
        linarith

/-- **Peeling.** Let `k ≥ 0` be an integer, `c` real, and `R = ⌊2k + 2 - c⌋ ≥ 0`. If `J[C]`
satisfies the strict inequality at `c` and `|C| ≤ 2k + R`, then `χ(J[C]) ≤ k`. -/
theorem chiOn_le_of_strict_peeling [Fintype V] : ∀ (k : ℕ) (C : Finset V) (c : ℝ),
    StrictAt J C c → 0 ≤ ⌊(2 * k + 2 : ℝ) - c⌋ →
      (C.card : ℤ) ≤ 2 * k + ⌊(2 * k + 2 : ℝ) - c⌋ → chiOn J C ≤ k := by
  intro k
  induction k with
  | zero =>
    intro C c hF hR _
    have hc : c ≤ 2 := by
      have := Int.floor_nonneg.mp hR; push_cast at this; linarith
    rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [chiOn_empty]
    · exfalso
      have h1 := hF.1 x hx
      have h2 := hF.2 {x} (singleton_subset_iff.mpr hx) (singleton_nonempty x) (by simp)
      rw [sum_singleton, div_lt_one (by linarith)] at h2
      have : (0 : ℝ) ≤ degIn J C x := Nat.cast_nonneg _
      linarith
  | succ k ih =>
    intro C c hF hR hcard
    have hR0 := Int.floor_nonneg.mp hR
    push_cast at hR0 hcard hR ⊢
    by_cases hm : C.card ≤ 2 * (k + 1)
    · exact chiOn_le_of_strict_of_card_le hF (k + 1) hm (by push_cast; linarith)
    push Not at hm
    have hR1 : (1 : ℤ) ≤ ⌊(2 * ((k : ℝ) + 1) + 2 : ℝ) - c⌋ := by omega
    have hc1 : c ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by
      have := Int.le_floor.mp hR1; push_cast at this ⊢; linarith
    by_cases htri : ∃ S ⊆ C, S.card = 3 ∧ Indep J S
    · obtain ⟨S, hSC, hS3, hSi⟩ := htri
      obtain ⟨T, hST, hTC, hTi, hTmax⟩ := exists_maximal_indep hSC hSi
      have ht : 3 ≤ T.card := hS3 ▸ card_le_card hST
      have hF' : StrictAt J (C \ T) (c - 1) := by
        have := hF.sdiff hTC 1 hTmax; simpa using this
      have hfl : ⌊(2 * (k : ℝ) + 2 : ℝ) - (c - 1)⌋ = ⌊(2 * ((k : ℝ) + 1) + 2 : ℝ) - c⌋ - 1 := by
        rw [← Int.floor_sub_one]; congr 1; ring
      have hcard' : (C \ T).card + T.card = C.card := card_sdiff_add_card_eq_card hTC
      have hχ' := ih (C \ T) (c - 1) hF' (by rw [hfl]; omega) (by rw [hfl]; omega)
      have := chiOn_union_le (J := J) (C \ T) T
      rw [sdiff_union_of_subset hTC] at this
      have := chiOn_le_one_of_indep hTi
      omega
    · push Not at htri
      exact chiOn_le_of_strict_of_noIndepTriple hF htri (k + 1) hc1

/-- **Limits of the size argument, first form.** Suppose `J[C]` satisfies the strict inequality
at `c`, a subset `S ⊆ C` uses at most `r ≤ K` colours, and every remaining vertex has at least
`b` neighbours in `S`. Then `K` colours suffice if `c - b ≤ 2(K - r) + 2` and
`|C \ S| ≤ 2(K - r)`. -/
theorem chiOn_le_of_partial_card [Fintype V] {C S : Finset V} {c : ℝ} (hF : StrictAt J C c)
    (hSC : S ⊆ C) {r K b : ℕ} (hr : chiOn J S ≤ r) (hrK : r ≤ K)
    (hb : ∀ x ∈ C \ S, b ≤ degIn J S x) (hc : c - b ≤ 2 * ((K - r : ℕ) : ℝ) + 2)
    (hm : (C \ S).card ≤ 2 * (K - r)) : chiOn J C ≤ K := by
  have h1 := chiOn_le_of_strict_of_card_le (hF.sdiff hSC b hb) (K - r) hm hc
  have h2 := chiOn_union_le (J := J) (C \ S) S
  rw [sdiff_union_of_subset hSC] at h2
  omega

/-- **Limits of the size argument, second form.** As `chiOn_le_of_partial_card`, with
`c - b ≤ 2(K - r) + 1` and no independent triple among the remaining vertices instead. -/
theorem chiOn_le_of_partial_noIndepTriple [Fintype V] {C S : Finset V} {c : ℝ}
    (hF : StrictAt J C c) (hSC : S ⊆ C) {r K b : ℕ} (hr : chiOn J S ≤ r) (hrK : r ≤ K)
    (hb : ∀ x ∈ C \ S, b ≤ degIn J S x) (hc : c - b ≤ 2 * ((K - r : ℕ) : ℝ) + 1)
    (htri : ∀ T ⊆ C \ S, T.card = 3 → ¬ Indep J T) : chiOn J C ≤ K := by
  have h1 := chiOn_le_of_strict_of_noIndepTriple (hF.sdiff hSC b hb) htri (K - r) hc
  have h2 := chiOn_union_le (J := J) (C \ S) S
  rw [sdiff_union_of_subset hSC] at h2
  omega

end

end ErdosNesetrilStrongEdge
