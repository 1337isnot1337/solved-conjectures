import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleBipartite
import Conjectures.RainbowSevenCycleQualStab
import Conjectures.RainbowSevenCycleStabCorePaths
import Conjectures.RainbowSevenCycleStabPaths
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core edge accounting, omitted-edge bound, and charging inequality (`PROOF.md` §§3–5)
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section CoreAccounting

/-- Partition of `G.edgeFinset` across a 3-way vertex partition `(A, B, R)` where `R = (A ∪ B)ᶜ`. -/
private lemma card_edgeFinset_three_way {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    let R := (A ∪ B)ᶜ
    G.edgeFinset.card =
      (inducedEdgeFinset G A).card + (inducedEdgeFinset G B).card +
      (crossEdgeFinset G A B).card +
      (crossEdgeFinset G R A).card + (crossEdgeFinset G R B).card +
      (inducedEdgeFinset G R).card := by
  intro R
  have hRA : Disjoint R A := disjoint_compl_left.mono_right Finset.subset_union_left
  have hRB : Disjoint R B := disjoint_compl_left.mono_right Finset.subset_union_right
  -- First split `G.edgeFinset` across `A ∪ B` and `R = (A ∪ B)ᶜ`
  have h1 := card_edgeFinset_cut_partition G (A ∪ B)
  -- Split `inducedEdgeFinset G (A ∪ B)` across `A` and `B`
  have hAB_ind : (inducedEdgeFinset G (A ∪ B)).card =
      (inducedEdgeFinset G A).card + (inducedEdgeFinset G B).card +
      (crossEdgeFinset G A B).card := by
    have heq : inducedEdgeFinset G (A ∪ B) =
        (inducedEdgeFinset G A ∪ inducedEdgeFinset G B) ∪ crossEdgeFinset G A B := by
      ext e
      simp only [inducedEdgeFinset, crossEdgeFinset, Finset.mem_union, Finset.mem_filter]
      induction e using Sym2.ind with
      | _ u v =>
          constructor
          · rintro ⟨heG, hall⟩
            have hu := hall u (Sym2.mem_mk_left _ _)
            have hv := hall v (Sym2.mem_mk_right _ _)
            rcases hu with huA | huB <;> rcases hv with hvA | hvB
            · exact Or.inl (Or.inl ⟨heG, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩)
            · exact Or.inr ⟨heG, u, huA, v, hvB, rfl⟩
            · exact Or.inr ⟨heG, v, hvA, u, huB, Sym2.eq_swap⟩
            · exact Or.inl (Or.inr ⟨heG, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩)
          · rintro ((⟨heG, h⟩ | ⟨heG, h⟩) | ⟨heG, a, ha, b, hb, heq⟩)
            · exact ⟨heG, fun w hw => Or.inl (h w hw)⟩
            · exact ⟨heG, fun w hw => Or.inr (h w hw)⟩
            · rw [heq] at heG ⊢; exact ⟨heG, fun w hw => by
                rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact Or.inl ha
                · exact Or.inr hb⟩
    have hd1 : Disjoint (inducedEdgeFinset G A) (inducedEdgeFinset G B) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [inducedEdgeFinset, Finset.mem_filter] at h1 h2
      induction e using Sym2.ind with
      | _ u v => exact Finset.disjoint_left.mp hAB (h1.2 u (Sym2.mem_mk_left _ _)) (h2.2 u (Sym2.mem_mk_left _ _))
    have hd2 : Disjoint (inducedEdgeFinset G A ∪ inducedEdgeFinset G B) (crossEdgeFinset G A B) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [crossEdgeFinset, Finset.mem_filter] at h2
      rcases h2.2 with ⟨a, ha, b, hb, rfl⟩
      rw [Finset.mem_union] at h1
      rcases h1 with hA | hB
      · simp only [inducedEdgeFinset, Finset.mem_filter] at hA
        exact Finset.disjoint_left.mp hAB (hA.2 b (Sym2.mem_mk_right _ _)) hb
      · simp only [inducedEdgeFinset, Finset.mem_filter] at hB
        exact Finset.disjoint_left.mp hAB ha (hB.2 a (Sym2.mem_mk_left _ _))
    rw [heq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  -- Split `crossEdgeFinset G (A ∪ B) R` into `crossEdgeFinset G R A` and `crossEdgeFinset G R B`
  have hAB_R : (crossEdgeFinset G (A ∪ B) R).card =
      (crossEdgeFinset G R A).card + (crossEdgeFinset G R B).card := by
    have heq : crossEdgeFinset G (A ∪ B) R = crossEdgeFinset G R A ∪ crossEdgeFinset G R B := by
      ext e
      simp only [crossEdgeFinset, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨heG, u, huAB, x, hxR, rfl⟩
        rcases huAB with huA | huB
        · exact Or.inl ⟨heG, x, hxR, u, huA, Sym2.eq_swap⟩
        · exact Or.inr ⟨heG, x, hxR, u, huB, Sym2.eq_swap⟩
      · rintro (⟨heG, x, hxR, a, haA, rfl⟩ | ⟨heG, x, hxR, b, hbB, rfl⟩)
        · exact ⟨heG, a, Or.inl haA, x, hxR, Sym2.eq_swap⟩
        · exact ⟨heG, b, Or.inr hbB, x, hxR, Sym2.eq_swap⟩
    have hd : Disjoint (crossEdgeFinset G R A) (crossEdgeFinset G R B) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [crossEdgeFinset, Finset.mem_filter] at h1 h2
      rcases h1.2 with ⟨x₁, hx₁R, a, haA, rfl⟩
      rcases h2.2 with ⟨x₂, hx₂R, b, hbB, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp hAB haA hbB
      · exact Finset.disjoint_left.mp hRB hx₁R hbB
    rw [heq, Finset.card_union_of_disjoint hd]
  dsimp only [R] at hAB_R ⊢
  omega

/-- Edge-count inequality (`PROOF.md` §3):
with `H = (|A|.choose 2 - e(A)) + (|B|.choose 2 - e(B))`, `X = e(A, B)`,
clipped fractions `a_x = min (1/2) (deg_A(x)/n)` and `b_x = min (1/2) (deg_B(x)/n)`,
and core imbalance `|(|A| - n/2)|, |(|B| - n/2)| ≤ d + r`, we have
`H + n * ∑_{x ∈ R} (1/2 - a_x - b_x) ≤ X + 3 d² + 6 r² + r`. -/
theorem core_edge_count_ineq {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hedge : G.edgeFinset.card = n ^ 2 / 4 + 1)
    {d : ℝ} (hd : 0 ≤ d)
    (hA_bal : |(A.card : ℝ) - (n : ℝ) / 2| ≤ d + ((A ∪ B)ᶜ.card : ℝ))
    (hB_bal : |(B.card : ℝ) - (n : ℝ) / 2| ≤ d + ((A ∪ B)ᶜ.card : ℝ)) :
    let R := (A ∪ B)ᶜ
    let H : ℝ := ((A.card.choose 2 - (inducedEdgeFinset G A).card : ℕ) : ℝ) +
      ((B.card.choose 2 - (inducedEdgeFinset G B).card : ℕ) : ℝ)
    let X : ℝ := ((crossEdgeFinset G A B).card : ℝ)
    let ax : Fin n → ℝ := fun x => min (1 / 2) (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    let bx : Fin n → ℝ := fun x => min (1 / 2) (((B.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    H + (n : ℝ) * ∑ x ∈ R, (1 / 2 - ax x - bx x) ≤
      X + 3 * d ^ 2 + 6 * (R.card : ℝ) ^ 2 + (R.card : ℝ) := by
  intro R H X ax bx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hRA : Disjoint R A := disjoint_compl_left.mono_right Finset.subset_union_left
  have hRB : Disjoint R B := disjoint_compl_left.mono_right Finset.subset_union_right
  have h3 := card_edgeFinset_three_way G hAB
  -- Express `crossEdgeFinset G R A` and `crossEdgeFinset G R B` as sums of degrees in `A` and `B`
  have hdegA_eq : ∀ x : Fin n, (G.neighborFinset x ∩ A).card = (A.filter (G.Adj x)).card := fun x => by
    congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hdegB_eq : ∀ x : Fin n, (G.neighborFinset x ∩ B).card = (B.filter (G.Adj x)).card := fun x => by
    congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hcrossRA : (crossEdgeFinset G R A).card = ∑ x ∈ R, (A.filter (G.Adj x)).card := by
    rw [card_crossEdgeFinset G hRA]
    exact Finset.sum_congr rfl fun x _ => hdegA_eq x
  have hcrossRB : (crossEdgeFinset G R B).card = ∑ x ∈ R, (B.filter (G.Adj x)).card := by
    rw [card_crossEdgeFinset G hRB]
    exact Finset.sum_congr rfl fun x _ => hdegB_eq x
  -- Bound `deg_A(x) ≤ n * ax x + (d + r)` and `deg_B(x) ≤ n * bx x + (d + r)`
  have hclipA : ∀ x : Fin n, ((A.filter (G.Adj x)).card : ℝ) ≤ (n : ℝ) * ax x + (d + (R.card : ℝ)) := by
    intro x
    dsimp only [ax]
    rcases le_total (1 / 2 : ℝ) (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ)) with hle | hge
    · rw [min_eq_left hle]
      have hcard_le : (A.filter (G.Adj x)).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hcr : ((A.filter (G.Adj x)).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard_le
      have hA_hi := (abs_le.mp hA_bal).2
      linarith
    · rw [min_eq_right hge]
      rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)]
      linarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hclipB : ∀ x : Fin n, ((B.filter (G.Adj x)).card : ℝ) ≤ (n : ℝ) * bx x + (d + (R.card : ℝ)) := by
    intro x
    dsimp only [bx]
    rcases le_total (1 / 2 : ℝ) (((B.filter (G.Adj x)).card : ℝ) / (n : ℝ)) with hle | hge
    · rw [min_eq_left hle]
      have hcard_le : (B.filter (G.Adj x)).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hcr : ((B.filter (G.Adj x)).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard_le
      have hB_hi := (abs_le.mp hB_bal).2
      linarith
    · rw [min_eq_right hge]
      rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)]
      linarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hcross_r : ((crossEdgeFinset G R A).card : ℝ) + ((crossEdgeFinset G R B).card : ℝ) ≤
      (n : ℝ) * (∑ x ∈ R, (ax x + bx x)) + 2 * (R.card : ℝ) * (d + (R.card : ℝ)) := by
    rw [hcrossRA, hcrossRB]
    push_cast
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    calc
      ∑ x ∈ R, (((A.filter (G.Adj x)).card : ℝ) + ((B.filter (G.Adj x)).card : ℝ))
          ≤ ∑ x ∈ R, ((n : ℝ) * (ax x + bx x) + 2 * (d + (R.card : ℝ))) :=
        Finset.sum_le_sum fun x _ => by linarith [hclipA x, hclipB x]
      _ = (∑ x ∈ R, (n : ℝ) * (ax x + bx x)) + ∑ _x ∈ R, (2 * (d + (R.card : ℝ))) :=
        Finset.sum_add_distrib
      _ = (∑ x ∈ R, (n : ℝ) * (ax x + bx x)) + 2 * (R.card : ℝ) * (d + (R.card : ℝ)) := by
        simp; ring
  have heR_le : ((inducedEdgeFinset G R).card : ℝ) ≤ (R.card : ℝ) ^ 2 / 2 := by
    have h1 := card_inducedEdgeFinset_le_choose G R
    have h1r : ((inducedEdgeFinset G R).card : ℝ) ≤ ((R.card.choose 2 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [choose_two_cast] at h1r
    nlinarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hG_gt : (n : ℝ) ^ 2 / 4 < (G.edgeFinset.card : ℝ) := by
    rw [hedge]
    have hnat : n ^ 2 < 4 * (n ^ 2 / 4 + 1) := by omega
    have hr : ((n ^ 2 : ℕ) : ℝ) < ((4 * (n ^ 2 / 4 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hr ⊢; linarith
  have h3r : (G.edgeFinset.card : ℝ) =
      (((A.card.choose 2 : ℕ) : ℝ) + ((B.card.choose 2 : ℕ) : ℝ) - H) + X +
      (((crossEdgeFinset G R A).card : ℝ) + ((crossEdgeFinset G R B).card : ℝ)) +
      ((inducedEdgeFinset G R).card : ℝ) := by
    have hleA := card_inducedEdgeFinset_le_choose G A
    have hleB := card_inducedEdgeFinset_le_choose G B
    have hnat : (G.edgeFinset.card : ℝ) =
        ((inducedEdgeFinset G A).card : ℝ) + ((inducedEdgeFinset G B).card : ℝ) +
        X + ((crossEdgeFinset G R A).card : ℝ) + ((crossEdgeFinset G R B).card : ℝ) +
        ((inducedEdgeFinset G R).card : ℝ) := by
      have : (G.edgeFinset.card : ℝ) =
          (((inducedEdgeFinset G A).card + (inducedEdgeFinset G B).card +
            (crossEdgeFinset G A B).card +
            (crossEdgeFinset G R A).card + (crossEdgeFinset G R B).card +
            (inducedEdgeFinset G R).card : ℕ) : ℝ) := by exact_mod_cast h3
      simpa [X, R] using this
    dsimp only [H]
    rw [Nat.cast_sub hleA, Nat.cast_sub hleB]
    linarith
  -- Compute `|A|.choose 2 + |B|.choose 2` via `sA = |A| - n/2`, `sB = |B| - n/2` (`sA + sB = -r`)
  have hsum_AB : (A.card : ℝ) + (B.card : ℝ) + (R.card : ℝ) = (n : ℝ) := by
    have h1 : (A ∪ B).card + R.card = n := by
      dsimp only [R]
      rw [← Finset.card_union_of_disjoint disjoint_compl_right, Finset.union_compl]
      simp
    rw [Finset.card_union_of_disjoint hAB] at h1
    exact_mod_cast h1
  let sA : ℝ := (A.card : ℝ) - (n : ℝ) / 2
  let sB : ℝ := (B.card : ℝ) - (n : ℝ) / 2
  have hs_sum : sA + sB = -(R.card : ℝ) := by dsimp only [sA, sB]; linarith
  have hch_id : ((A.card.choose 2 : ℕ) : ℝ) + ((B.card.choose 2 : ℕ) : ℝ) =
      (n : ℝ) ^ 2 / 4 - (n : ℝ) * (R.card : ℝ) / 2 - (n : ℝ) / 2 + (R.card : ℝ) / 2 +
      (sA ^ 2 + sB ^ 2) / 2 := by
    rw [choose_two_cast, choose_two_cast]
    have hA_eq : (A.card : ℝ) = (n : ℝ) / 2 + sA := by dsimp only [sA]; ring
    have hB_eq : (B.card : ℝ) = (n : ℝ) / 2 + sB := by dsimp only [sB]; ring
    rw [hA_eq, hB_eq]
    nlinarith [hs_sum]
  have hdR_nn : 0 ≤ d + (R.card : ℝ) := add_nonneg hd (Nat.cast_nonneg _)
  have hsA_sq : sA ^ 2 ≤ (d + (R.card : ℝ)) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg hdR_nn]
    exact hA_bal
  have hsB_sq : sB ^ 2 ≤ (d + (R.card : ℝ)) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg hdR_nn]
    exact hB_bal
  have hsum_rewrite : (n : ℝ) * ∑ x ∈ R, (1 / 2 - ax x - bx x) =
      (n : ℝ) * (R.card : ℝ) / 2 - (n : ℝ) * ∑ x ∈ R, (ax x + bx x) := by
    have hpt : ∀ x ∈ R, (1 / 2 - ax x - bx x) = 1 / 2 - (ax x + bx x) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_rewrite]
  have hr_nn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  nlinarith [sq_nonneg (d - (R.card : ℝ))]

/-- Pairwise disjointness of `FA`, `FB`, and `T`, and omitted-edge bound (`PROOF.md` §4):
`G.edgeFinset.card - (FA.card + FB.card + T.card) ≤ r² + 2 r S_min + 20 n`,
and `(crossEdgeFinset G A B).card ≤ T.card + 10 n`. -/
theorem retained_disjoint_and_omitted {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hAB : Disjoint A B) (S_min : ℕ) :
    let R := (A ∪ B)ᶜ
    let FA := retainedSide G A B S_min
    let FB := retainedSide G B A S_min
    let T := retainedCross G A B
    Disjoint FA FB ∧ Disjoint FA T ∧ Disjoint FB T ∧
    (crossEdgeFinset G A B).card ≤ T.card + 10 * n ∧
    G.edgeFinset.card ≤ FA.card + FB.card + T.card + R.card ^ 2 + 2 * R.card * S_min + 20 * n := by
  intro R FA FB T
  have hRA : Disjoint R A := disjoint_compl_left.mono_right Finset.subset_union_left
  have hRB : Disjoint R B := disjoint_compl_left.mono_right Finset.subset_union_right
  have hAB_n : A.card + B.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hAB]; simpa using Finset.card_le_univ (A ∪ B)
  -- Helper: endpoint location of edges in `FA`, `FB`, `T`
  have hFA_end : ∀ e ∈ FA, ∀ u ∈ e, u ∈ A ∨ u ∈ R := by
    intro e he u hu
    simp only [FA, retainedSide, Finset.mem_union] at he
    rcases he with hin | hcr
    · simp only [inducedEdgeFinset, Finset.mem_filter] at hin
      exact Or.inl (hin.2 u hu)
    · simp only [Finset.mem_filter] at hcr
      rcases hcr.2 with ⟨x, hxR, a, haA, rfl, _, _⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact Or.inr hxR
      · exact Or.inl haA
  have hFA_hasA : ∀ e ∈ FA, ∃ a ∈ A, a ∈ e := by
    intro e he
    simp only [FA, retainedSide, Finset.mem_union] at he
    rcases he with hin | hcr
    · simp only [inducedEdgeFinset, Finset.mem_filter] at hin
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, hin.2 u (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
    · simp only [Finset.mem_filter] at hcr
      rcases hcr.2 with ⟨x, _, a, haA, rfl, _, _⟩
      exact ⟨a, haA, Sym2.mem_mk_right _ _⟩
  have hFB_end : ∀ e ∈ FB, ∀ u ∈ e, u ∈ B ∨ u ∈ R := by
    intro e he u hu
    simp only [FB, retainedSide, Finset.mem_union] at he
    rcases he with hin | hcr
    · simp only [inducedEdgeFinset, Finset.mem_filter] at hin
      exact Or.inl (hin.2 u hu)
    · simp only [Finset.mem_filter] at hcr
      rcases hcr.2 with ⟨x, hxR, b, hbB, rfl, _, _⟩
      rw [Finset.union_comm] at hxR
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact Or.inr hxR
      · exact Or.inl hbB
  have hFB_hasB : ∀ e ∈ FB, ∃ b ∈ B, b ∈ e := by
    intro e he
    simp only [FB, retainedSide, Finset.mem_union] at he
    rcases he with hin | hcr
    · simp only [inducedEdgeFinset, Finset.mem_filter] at hin
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, hin.2 u (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
    · simp only [Finset.mem_filter] at hcr
      rcases hcr.2 with ⟨x, _, b, hbB, rfl, _, _⟩
      exact ⟨b, hbB, Sym2.mem_mk_right _ _⟩
  have hdisj_FA_FB : Disjoint FA FB := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨a, haA, hae⟩ := hFA_hasA e h1
    rcases hFB_end e h2 a hae with haB | haR
    · exact Finset.disjoint_left.mp hAB haA haB
    · exact Finset.disjoint_left.mp hRA haR haA
  have hdisj_FA_T : Disjoint FA T := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [T, retainedCross, Finset.mem_filter] at h2
    rcases h2.2 with ⟨u, _, v, hvB, rfl, _, _⟩
    rcases hFA_end s(u, v) h1 v (Sym2.mem_mk_right _ _) with hvA | hvR
    · exact Finset.disjoint_left.mp hAB hvA hvB
    · exact Finset.disjoint_left.mp hRB hvR hvB
  have hdisj_FB_T : Disjoint FB T := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [T, retainedCross, Finset.mem_filter] at h2
    rcases h2.2 with ⟨u, huA, v, _, rfl, _, _⟩
    rcases hFB_end s(u, v) h1 u (Sym2.mem_mk_left _ _) with huB | huR
    · exact Finset.disjoint_left.mp hAB huA huB
    · exact Finset.disjoint_left.mp hRA huR huA
  -- Bound omitted edges in `crossEdgeFinset G A B \ T`
  have hcross_om : (crossEdgeFinset G A B \ T).card ≤ 10 * (A.card + B.card) := by
    let A_low := A.filter (fun u => (B.filter (G.Adj u)).card < 10)
    let B_low := B.filter (fun v => (A.filter (G.Adj v)).card < 10)
    have hsub : crossEdgeFinset G A B \ T ⊆
        crossEdgeFinset G A_low B ∪ crossEdgeFinset G A B_low := by
      intro e he
      rw [Finset.mem_sdiff] at he
      rcases he with ⟨heAB, heT⟩
      have heAB' := heAB
      simp only [crossEdgeFinset, Finset.mem_filter] at heAB'
      rcases heAB'.2 with ⟨u, huA, v, hvB, rfl⟩
      simp only [Finset.mem_union, crossEdgeFinset, Finset.mem_filter]
      by_cases h1 : (B.filter (G.Adj u)).card < 10
      · exact Or.inl ⟨heAB'.1, u, Finset.mem_filter.mpr ⟨huA, h1⟩, v, hvB, rfl⟩
      · by_cases h2 : (A.filter (G.Adj v)).card < 10
        · exact Or.inr ⟨heAB'.1, u, huA, v, Finset.mem_filter.mpr ⟨hvB, h2⟩, rfl⟩
        · exfalso
          apply heT
          simp only [T, retainedCross, Finset.mem_filter]
          exact ⟨heAB, u, huA, v, hvB, rfl, by omega, by omega⟩
    have hdisj1 : Disjoint A_low B := hAB.mono_left (Finset.filter_subset _ _)
    have hdisj2 : Disjoint A B_low := hAB.mono_right (Finset.filter_subset _ _)
    have hc1 : (crossEdgeFinset G A_low B).card ≤ 10 * A.card := by
      rw [card_crossEdgeFinset G hdisj1]
      calc
        ∑ u ∈ A_low, (G.neighborFinset u ∩ B).card
            ≤ ∑ _u ∈ A_low, 10 := Finset.sum_le_sum fun u hu => by
              have hlt := (Finset.mem_filter.mp hu).2
              have heq : (G.neighborFinset u ∩ B).card = (B.filter (G.Adj u)).card := by
                congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
              omega
        _ = 10 * A_low.card := by simp [mul_comm]
        _ ≤ 10 * A.card := Nat.mul_le_mul_left 10 (Finset.card_le_card (Finset.filter_subset _ _))
    have hc2 : (crossEdgeFinset G A B_low).card ≤ 10 * B.card := by
      rw [crossEdgeFinset_comm, card_crossEdgeFinset G hdisj2.symm]
      calc
        ∑ v ∈ B_low, (G.neighborFinset v ∩ A).card
            ≤ ∑ _v ∈ B_low, 10 := Finset.sum_le_sum fun v hv => by
              have hlt := (Finset.mem_filter.mp hv).2
              have heq : (G.neighborFinset v ∩ A).card = (A.filter (G.Adj v)).card := by
                congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
              omega
        _ = 10 * B_low.card := by simp [mul_comm]
        _ ≤ 10 * B.card := Nat.mul_le_mul_left 10 (Finset.card_le_card (Finset.filter_subset _ _))
    calc
      (crossEdgeFinset G A B \ T).card
          ≤ (crossEdgeFinset G A_low B ∪ crossEdgeFinset G A B_low).card := Finset.card_le_card hsub
      _ ≤ (crossEdgeFinset G A_low B).card + (crossEdgeFinset G A B_low).card := Finset.card_union_le _ _
      _ ≤ 10 * (A.card + B.card) := by omega
  have hT_sub : T ⊆ crossEdgeFinset G A B := fun e he => by
    simp only [T, retainedCross, Finset.mem_filter] at he; exact he.1
  have hX_le : (crossEdgeFinset G A B).card ≤ T.card + 10 * n := by
    rw [Finset.card_sdiff_of_subset hT_sub] at hcross_om
    have := Finset.card_le_card hT_sub; omega
  -- Helper: bound omitted edges in `crossEdgeFinset G R A \ FA` (and symmetrically `B`)
  have hside_om : ∀ (X Y : Finset (Fin n)), Disjoint X Y →
      (inducedEdgeFinset G X).card + (crossEdgeFinset G (X ∪ Y)ᶜ X).card ≤
        (retainedSide G X Y S_min).card + (X ∪ Y)ᶜ.card * S_min + 10 * X.card := by
    intro X Y hXY
    let L := strongBothSet G X Y S_min
    let RX := (X ∪ Y)ᶜ
    have hRX_X : Disjoint RX X := disjoint_compl_left.mono_right Finset.subset_union_left
    let FA_cr := (crossEdgeFinset G RX X).filter (fun e =>
      ∃ x ∈ RX, ∃ a ∈ X, e = s(x, a) ∧
        S_min ≤ (X.filter (G.Adj x)).card ∧
        (x ∈ L → 10 ≤ (L.filter (G.Adj a)).card))
    have hd_in_cr : Disjoint (inducedEdgeFinset G X) FA_cr := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [inducedEdgeFinset, FA_cr, Finset.mem_filter] at h1 h2
      rcases h2.2 with ⟨x, hxR, a, _, rfl, _, _⟩
      exact Finset.disjoint_left.mp hRX_X hxR (h1.2 x (Sym2.mem_mk_left _ _))
    have hret_eq : retainedSide G X Y S_min = inducedEdgeFinset G X ∪ FA_cr := by
      ext e; simp only [retainedSide, FA_cr, Finset.mem_union, Finset.mem_filter]; rfl
    have hret_card : (retainedSide G X Y S_min).card = (inducedEdgeFinset G X).card + FA_cr.card := by
      rw [hret_eq, Finset.card_union_of_disjoint hd_in_cr]
    let RX_weak := RX.filter (fun x => (X.filter (G.Adj x)).card < S_min)
    let X_low := X.filter (fun a => (L.filter (G.Adj a)).card < 10)
    have hsub : crossEdgeFinset G RX X \ FA_cr ⊆
        crossEdgeFinset G RX_weak X ∪ crossEdgeFinset G L X_low := by
      intro e he
      rw [Finset.mem_sdiff] at he
      rcases he with ⟨heRX, heNot⟩
      have heRX' := heRX
      simp only [crossEdgeFinset, Finset.mem_filter] at heRX'
      rcases heRX'.2 with ⟨x, hxR, a, haX, rfl⟩
      simp only [Finset.mem_union, crossEdgeFinset, Finset.mem_filter]
      by_cases hstr : (X.filter (G.Adj x)).card < S_min
      · exact Or.inl ⟨heRX'.1, x, Finset.mem_filter.mpr ⟨hxR, hstr⟩, a, haX, rfl⟩
      · by_cases hxL : x ∈ L
        · by_cases haL : (L.filter (G.Adj a)).card < 10
          · exact Or.inr ⟨heRX'.1, x, hxL, a, Finset.mem_filter.mpr ⟨haX, haL⟩, rfl⟩
          · exfalso
            apply heNot; simp only [FA_cr, Finset.mem_filter]
            exact ⟨heRX, x, hxR, a, haX, rfl, by omega, fun _ => by omega⟩
        · exfalso
          apply heNot; simp only [FA_cr, Finset.mem_filter]
          exact ⟨heRX, x, hxR, a, haX, rfl, by omega, fun h => absurd h hxL⟩
    have hd1 : Disjoint RX_weak X := hRX_X.mono_left (Finset.filter_subset _ _)
    have hd2 : Disjoint L X_low := hRX_X.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hc1 : (crossEdgeFinset G RX_weak X).card ≤ RX.card * S_min := by
      rw [card_crossEdgeFinset G hd1]
      calc
        ∑ x ∈ RX_weak, (G.neighborFinset x ∩ X).card
            ≤ ∑ _x ∈ RX_weak, S_min := Finset.sum_le_sum fun x hx => by
              have hlt := (Finset.mem_filter.mp hx).2
              have heq : (G.neighborFinset x ∩ X).card = (X.filter (G.Adj x)).card := by
                congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, and_comm]
              omega
        _ = RX_weak.card * S_min := by simp
        _ ≤ RX.card * S_min := Nat.mul_le_mul_right S_min (Finset.card_le_card (Finset.filter_subset _ _))
    have hc2 : (crossEdgeFinset G L X_low).card ≤ 10 * X.card := by
      rw [crossEdgeFinset_comm, card_crossEdgeFinset G hd2.symm]
      calc
        ∑ a ∈ X_low, (G.neighborFinset a ∩ L).card
            ≤ ∑ _a ∈ X_low, 10 := Finset.sum_le_sum fun a ha => by
              have hlt := (Finset.mem_filter.mp ha).2
              have heq : (G.neighborFinset a ∩ L).card = (L.filter (G.Adj a)).card := by
                congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
              omega
        _ = 10 * X_low.card := by simp [mul_comm]
        _ ≤ 10 * X.card := Nat.mul_le_mul_left 10 (Finset.card_le_card (Finset.filter_subset _ _))
    have hFA_cr_sub : FA_cr ⊆ crossEdgeFinset G RX X := fun e he => (Finset.mem_filter.mp he).1
    have hdiff := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset hFA_cr_sub] at hdiff
    have hle := Finset.card_le_card hFA_cr_sub
    dsimp only [RX] at hdiff hc1 hle
    omega
  have hA_om := hside_om A B hAB
  have hB_om := hside_om B A hAB.symm
  rw [Finset.union_comm B A] at hB_om
  have heR_sq : (inducedEdgeFinset G R).card ≤ R.card ^ 2 := by
    calc
      (inducedEdgeFinset G R).card ≤ R.card.choose 2 := card_inducedEdgeFinset_le_choose G R
      _ ≤ R.card * R.card := by
          rw [Nat.choose_two_right]
          exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = R.card ^ 2 := by ring
  have h3 := card_edgeFinset_three_way G hAB
  refine ⟨hdisj_FA_FB, hdisj_FA_T, hdisj_FB_T, hX_le, ?_⟩
  change (inducedEdgeFinset G A).card + (crossEdgeFinset G R A).card ≤ FA.card + R.card * S_min + 10 * A.card at hA_om
  change (inducedEdgeFinset G B).card + (crossEdgeFinset G R B).card ≤ FB.card + R.card * S_min + 10 * B.card at hB_om
  change G.edgeFinset.card =
    (inducedEdgeFinset G A).card + (inducedEdgeFinset G B).card +
    (crossEdgeFinset G A B).card + (crossEdgeFinset G R A).card + (crossEdgeFinset G R B).card +
    (inducedEdgeFinset G R).card at h3
  have h2rS : 2 * R.card * S_min = R.card * S_min + R.card * S_min := by ring
  omega

end CoreAccounting

/-! ## 2. Charging bound on `L` and `P` (`PROOF.md` §§4–5) -/

section ChargingBound

/-- Charge `2 * w x` on edges `s(x, a)` (`x ∈ L, a ∈ A`), and `0` on all other edges. -/
private noncomputable def sideCharge {n : ℕ} (A L : Finset (Fin n)) (w : Fin n → ℝ)
    (e : Sym2 (Fin n)) : ℝ :=
  if h : ∃ x ∈ L, ∃ a ∈ A, e = s(x, a) then 2 * w h.choose else 0

private lemma sideCharge_nonneg {n : ℕ} {A L : Finset (Fin n)} {w : Fin n → ℝ}
    (hw : ∀ x, 0 ≤ w x) (e : Sym2 (Fin n)) : 0 ≤ sideCharge A L w e := by
  unfold sideCharge; split_ifs with h
  · linarith [hw h.choose]
  · exact le_rfl

private lemma sideCharge_le_one {n : ℕ} {A L : Finset (Fin n)} {w : Fin n → ℝ}
    (hw : ∀ x, w x ≤ 1 / 2) (e : Sym2 (Fin n)) : sideCharge A L w e ≤ 1 := by
  unfold sideCharge; split_ifs with h
  · linarith [hw h.choose]
  · norm_num

private lemma sideCharge_eq_of_mem {n : ℕ} {A L : Finset (Fin n)} (hLA : Disjoint L A)
    {w : Fin n → ℝ} {x a : Fin n} (hxL : x ∈ L) (haA : a ∈ A) :
    sideCharge A L w s(x, a) = 2 * w x := by
  have hex : ∃ y ∈ L, ∃ a' ∈ A, s(x, a) = s(y, a') := ⟨x, hxL, a, haA, rfl⟩
  simp only [sideCharge, hex, ↓reduceDIte]
  rcases hex.choose_spec with ⟨hyL, a', ha'A, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩
  · rw [← hx_eq]
  · exfalso; exact Finset.disjoint_left.mp hLA hxL (hx_eq ▸ ha'A)

/-- Lower bound on the sum of `sideCharge` over `FA = retainedSide G A B S_min`:
`2 * n * ∑_{x ∈ L} a_x * b_x - 10 * A.card ≤ ∑ e ∈ FA, sideCharge A L bx e`. -/
private lemma sum_sideCharge_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    {A B : Finset (Fin n)} (_hAB : Disjoint A B) (S_min : ℕ) :
    let L := strongBothSet G A B S_min
    let FA := retainedSide G A B S_min
    let ax : Fin n → ℝ := fun x => min (1 / 2) (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    let bx : Fin n → ℝ := fun x => min (1 / 2) (((B.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    2 * (n : ℝ) * ∑ x ∈ L, ax x * bx x - 10 * (A.card : ℝ) ≤
      ∑ e ∈ FA, sideCharge A L bx e := by
  intro L FA ax bx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hLA : Disjoint L A :=
    (disjoint_compl_left.mono_right Finset.subset_union_left).mono_left (Finset.filter_subset _ _)
  have hbx_nn : ∀ x, 0 ≤ bx x := fun x => le_min (by norm_num) (by positivity)
  have hbx_le : ∀ x, bx x ≤ 1 / 2 := fun x => min_le_left _ _
  -- Partition `L`-to-`A` edges in `FA` by `x ∈ L`
  let FA_at : Fin n → Finset (Sym2 (Fin n)) := fun x =>
    (A.filter (fun a => s(x, a) ∈ FA)).image (fun a => s(x, a))
  have hsub_FA : L.biUnion FA_at ⊆ FA := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨x, _, he'⟩
    rcases Finset.mem_image.mp he' with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2
  have hpw : (L : Set (Fin n)).PairwiseDisjoint FA_at := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨hx2a1, _⟩
    · exact hne rfl
    · exact Finset.disjoint_left.mp hLA hx₂ (hx2a1 ▸ (Finset.mem_filter.mp ha₁).1)
  have hsum_ge : ∑ x ∈ L, (2 * bx x) * ((A.filter (fun a => s(x, a) ∈ FA)).card : ℝ) ≤
      ∑ e ∈ FA, sideCharge A L bx e := by
    calc
      ∑ x ∈ L, (2 * bx x) * ((A.filter (fun a => s(x, a) ∈ FA)).card : ℝ)
          = ∑ x ∈ L, ∑ e ∈ FA_at x, sideCharge A L bx e := by
            apply Finset.sum_congr rfl; intro x hxL
            have hinj : Set.InjOn (fun a => s(x, a)) (A.filter (fun a => s(x, a) ∈ FA) : Set (Fin n)) := by
              intro a₁ h1 a₂ h2 heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨hxa, _⟩
              · rfl
              · exact absurd hxL (Finset.disjoint_right.mp hLA (hxa ▸ (Finset.mem_filter.mp h2).1))
            rw [Finset.sum_image hinj]
            have hpt : ∀ a ∈ A.filter (fun a => s(x, a) ∈ FA), sideCharge A L bx s(x, a) = 2 * bx x :=
              fun a ha => sideCharge_eq_of_mem hLA hxL (Finset.mem_filter.mp ha).1
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ e ∈ L.biUnion FA_at, sideCharge A L bx e := (Finset.sum_biUnion hpw).symm
      _ ≤ ∑ e ∈ FA, sideCharge A L bx e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_FA fun e _ _ => sideCharge_nonneg hbx_nn e
  -- Compare `(A.filter (fun a => s(x, a) ∈ FA)).card` with `(A.filter (G.Adj x)).card`
  let A_low := A.filter (fun a => (L.filter (G.Adj a)).card < 10)
  have hmiss : ∀ x ∈ L, (A.filter (G.Adj x)).card ≤
      (A.filter (fun a => s(x, a) ∈ FA)).card + (A_low.filter (G.Adj x)).card := by
    intro x hxL
    have hsub : A.filter (G.Adj x) ⊆
        A.filter (fun a => s(x, a) ∈ FA) ∪ A_low.filter (G.Adj x) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_union]
      by_cases hlow : (L.filter (G.Adj a)).card < 10
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha.1, hlow⟩, ha.2⟩)
      · refine Or.inl (Finset.mem_filter.mpr ⟨ha.1, ?_⟩)
        simp only [FA, retainedSide, crossEdgeFinset, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨⟨SimpleGraph.mem_edgeFinset.mpr ha.2, x, (Finset.mem_filter.mp hxL).1, a, ha.1, rfl⟩,
          x, (Finset.mem_filter.mp hxL).1, a, ha.1, rfl, (Finset.mem_filter.mp hxL).2.1,
          fun _ => by change 10 ≤ (L.filter (G.Adj a)).card; omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum_low : ∑ x ∈ L, (A_low.filter (G.Adj x)).card ≤ 10 * A.card := by
    have hswap : ∑ x ∈ L, (A_low.filter (G.Adj x)).card = ∑ a ∈ A_low, (L.filter (G.Adj a)).card := by
      have h1 : ∀ x, (A_low.filter (G.Adj x)).card = ∑ a ∈ A_low, if G.Adj x a then 1 else 0 :=
        fun x => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : ∀ a, (L.filter (G.Adj a)).card = ∑ x ∈ L, if G.Adj a x then 1 else 0 :=
        fun a => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro x _
      simp [SimpleGraph.adj_comm]
    rw [hswap]
    calc
      ∑ a ∈ A_low, (L.filter (G.Adj a)).card
          ≤ ∑ _a ∈ A_low, 10 := Finset.sum_le_sum fun a ha => le_of_lt (Finset.mem_filter.mp ha).2
      _ = 10 * A_low.card := by simp [mul_comm]
      _ ≤ 10 * A.card := Nat.mul_le_mul_left 10 (Finset.card_le_card (Finset.filter_subset _ _))
  have hstep : 2 * (n : ℝ) * ∑ x ∈ L, ax x * bx x - ((∑ x ∈ L, (A_low.filter (G.Adj x)).card : ℕ) : ℝ) ≤
      ∑ x ∈ L, (2 * bx x) * ((A.filter (fun a => s(x, a) ∈ FA)).card : ℝ) := by
    rw [Finset.mul_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro x hxL
    have hax_le : (n : ℝ) * ax x ≤ ((A.filter (G.Adj x)).card : ℝ) := by
      dsimp only [ax]
      calc
        (n : ℝ) * min (1 / 2) (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ))
            ≤ (n : ℝ) * (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn_pos)
        _ = ((A.filter (G.Adj x)).card : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    have hmr : ((A.filter (G.Adj x)).card : ℝ) ≤
        ((A.filter (fun a => s(x, a) ∈ FA)).card : ℝ) + ((A_low.filter (G.Adj x)).card : ℝ) := by
      exact_mod_cast hmiss x hxL
    have hb1 : 0 ≤ 2 * bx x := by linarith [hbx_nn x]
    have hb2 : 2 * bx x ≤ 1 := by linarith [hbx_le x]
    nlinarith [Nat.cast_nonneg (α := ℝ) (A_low.filter (G.Adj x)).card]
  have hlow_r : ((∑ x ∈ L, (A_low.filter (G.Adj x)).card : ℕ) : ℝ) ≤ 10 * (A.card : ℝ) := by
    exact_mod_cast hsum_low
  linarith

/-- One-sided upper bound on matched charges from `L`-to-`A` edges (`PROOF.md` §5):
every matched `L`-to-`A` edge `p.1` has its mate `p.2` at a unique `y ∈ P_B`
(strong towards `B`, weak towards `A`), charging at most `1 - 2 b_y + 2(d + r + 1)/n` per mate edge. -/
private lemma matched_sideCharge_upper {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) (Δ S_min : ℕ)
    (hℓ7 : 7 ≤ ℓ)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1)
    (hSmin : Δ + 25 ≤ S_min)
    (hAsize : 2 * Δ + ℓ + 25 < A.card) (hBsize : 2 * Δ + ℓ + 25 < B.card)
    {d : ℝ} (hd : 0 ≤ d)
    (hB_bal : |(B.card : ℝ) - (n : ℝ) / 2| ≤ d + ((A ∪ B)ᶜ.card : ℝ))
    {M : Finset (Sym2 (Fin n) × Sym2 (Fin n))}
    (hM : IsBipartiteMatching (retainedSide G A B S_min) (retainedSide G B A S_min)
      (fun e₁ e₂ => ¬ Compatible G ℓ e₁ e₂) M) :
    let R := (A ∪ B)ᶜ
    let L := strongBothSet G A B S_min
    let P_B := (R \ L).filter (fun y => S_min ≤ (B.filter (G.Adj y)).card)
    let ax : Fin n → ℝ := fun x => min (1 / 2) (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    let bx : Fin n → ℝ := fun x => min (1 / 2) (((B.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    ∑ p ∈ M, sideCharge A L bx p.1 ≤
      (n : ℝ) * ∑ y ∈ P_B, (1 / 2 - ax y - bx y) +
      (P_B.card : ℝ) * ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2) := by
  intro R L P_B ax bx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hRA : Disjoint R A := disjoint_compl_left.mono_right Finset.subset_union_left
  have hRB : Disjoint R B := disjoint_compl_left.mono_right Finset.subset_union_right
  have hLA : Disjoint L A := hRA.mono_left (Finset.filter_subset _ _)
  let MA := M.filter (fun p => ∃ x ∈ L, ∃ a ∈ A, p.1 = s(x, a))
  have hsum_MA : ∑ p ∈ M, sideCharge A L bx p.1 = ∑ p ∈ MA, sideCharge A L bx p.1 := by
    have hMA_sub : MA ⊆ M := fun p hp => (Finset.mem_filter.mp hp).1
    rw [← Finset.sum_subset hMA_sub]
    intro p hp hpMA
    rw [Finset.mem_filter] at hpMA
    have hnot : ¬ ∃ x ∈ L, ∃ a ∈ A, p.1 = s(x, a) := fun h => hpMA ⟨hp, h⟩
    simp [sideCharge, hnot]
  rw [hsum_MA]
  -- Every `p = (eA, eB) ∈ MA` has `eB = s(y, b)` for a unique `y ∈ P_B, b ∈ B`,
  -- with `sideCharge A L bx p.1 ≤ 1 - 2 * bx y + 2 * (d + r + 1) / n`!
  have hmate_prop : ∀ p ∈ MA, ∃ y ∈ P_B, ∃ b ∈ B, p.2 = s(y, b) ∧ G.Adj y b ∧
      sideCharge A L bx p.1 ≤ 1 - 2 * bx y + 2 * (d + (R.card : ℝ) + 1) / (n : ℝ) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpM, x, hxL, a, haA, hp1_eq⟩
    obtain ⟨h1FA, h2FB, hnc⟩ := hM.1 p hpM
    rw [hp1_eq] at h1FA hnc
    -- Extract `haL : 10 ≤ (L.filter (G.Adj a)).card` and `hxa : G.Adj x a` from `s(x, a) ∈ FA`!
    have hxa : G.Adj x a := by
      have hsub : retainedSide G A B S_min ⊆ G.edgeFinset := by
        intro e he
        simp only [retainedSide, inducedEdgeFinset, crossEdgeFinset, Finset.mem_union, Finset.mem_filter] at he
        rcases he with h | h
        · exact h.1
        · exact h.1.1
      exact SimpleGraph.mem_edgeFinset.mp (hsub h1FA)
    have haL : 10 ≤ (L.filter (G.Adj a)).card := by
      rw [retainedSide, Finset.mem_union] at h1FA
      rcases h1FA with hin | hcr
      · exfalso
        simp only [inducedEdgeFinset, Finset.mem_filter] at hin
        exact Finset.disjoint_left.mp hLA hxL (hin.2 x (Sym2.mem_mk_left _ _))
      · simp only [Finset.mem_filter] at hcr
        rcases hcr.2 with ⟨x', hx'R, a', ha'A, heq, _, hLcond⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hLcond hxL
        · exfalso; exact Finset.disjoint_left.mp hLA hxL ha'A
    -- Analyze `p.2 ∈ FB = retainedSide G B A S_min`!
    rw [retainedSide, Finset.mem_union] at h2FB
    rcases h2FB with hinB | hcrB
    · exfalso
      simp only [inducedEdgeFinset, Finset.mem_filter] at hinB
      induction hp2 : p.2 using Sym2.ind with
      | _ b c =>
          rw [hp2] at hinB hnc
          exact hnc (compatible_L_side_internal_opp G A B Δ S_min ℓ hAB hℓ7 hdenseB hSmin hBsize
            hxL haA hxa haL (hinB.2 b (Sym2.mem_mk_left _ _)) (hinB.2 c (Sym2.mem_mk_right _ _))
            (SimpleGraph.mem_edgeFinset.mp hinB.1))
    · simp only [crossEdgeFinset, Finset.mem_filter] at hcrB
      rcases hcrB.2 with ⟨y, hyR', b, hbB, hp2_eq, hySB, _⟩
      have hyR : y ∈ R := by rwa [Finset.union_comm] at hyR'
      have hyb : G.Adj y b := SimpleGraph.mem_edgeFinset.mp (hp2_eq ▸ hcrB.1.1)
      rw [hp2_eq] at hnc
      have hy_not_L : y ∉ L := fun hyL =>
        hnc (compatible_L_side_L_opp G A B Δ S_min ℓ hAB hℓ7 hdenseA hdenseB hSmin hAsize hBsize
          hxL haA hxa haL hyL hbB hyb)
      have hxy : x ≠ y := fun h => hy_not_L (h ▸ hxL)
      have hcommon := common_neighbors_le_one_of_incompat G A B Δ S_min ℓ hAB hℓ7 hdenseB hSmin hBsize
        hxL haA hxa haL hyR hbB hyb hxy hnc
      -- `deg_B(x) + deg_B(y) ≤ B.card + 1`!
      have hdeg_sum : (B.filter (G.Adj x)).card + (B.filter (G.Adj y)).card ≤ B.card + 1 := by
        have hUI := Finset.card_union_add_card_inter (B.filter (G.Adj x)) (B.filter (G.Adj y))
        have hU : (B.filter (G.Adj x) ∪ B.filter (G.Adj y)).card ≤ B.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hI : B.filter (G.Adj x) ∩ B.filter (G.Adj y) = B.filter (fun t => G.Adj x t ∧ G.Adj y t) := by
          ext t; simp [and_assoc, and_left_comm]
        rw [hI] at hUI; omega
      have hch_le : sideCharge A L bx p.1 ≤ 1 - 2 * bx y + 2 * (d + (R.card : ℝ) + 1) / (n : ℝ) := by
        rw [hp1_eq, sideCharge_eq_of_mem hLA hxL haA]
        have hbx_le : bx x ≤ ((B.filter (G.Adj x)).card : ℝ) / (n : ℝ) := min_le_right _ _
        have hby_le : bx y ≤ ((B.filter (G.Adj y)).card : ℝ) / (n : ℝ) := min_le_right _ _
        have hsr : ((B.filter (G.Adj x)).card : ℝ) + ((B.filter (G.Adj y)).card : ℝ) ≤ (B.card : ℝ) + 1 := by
          exact_mod_cast hdeg_sum
        have hB_hi := (abs_le.mp hB_bal).2
        have hdiv : bx x + bx y ≤ ((n : ℝ) / 2 + d + (R.card : ℝ) + 1) / (n : ℝ) := by
          calc
            bx x + bx y ≤ (((B.filter (G.Adj x)).card : ℝ) + ((B.filter (G.Adj y)).card : ℝ)) / (n : ℝ) := by
              rw [add_div]; linarith
            _ ≤ ((n : ℝ) / 2 + d + (R.card : ℝ) + 1) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_pos)
        have hrew : ((n : ℝ) / 2 + d + (R.card : ℝ) + 1) / (n : ℝ) =
            1 / 2 + (d + (R.card : ℝ) + 1) / (n : ℝ) := by
          rw [add_assoc ((n : ℝ) / 2), add_assoc ((n : ℝ) / 2), add_div, div_div,
            mul_comm (2 : ℝ), ← div_div, div_self (ne_of_gt hn_pos)]
        rw [mul_div_assoc]
        linarith
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyR, hy_not_L⟩, hySB⟩,
        b, hbB, hp2_eq, hyb, hch_le⟩
  -- Group `MA` by `y ∈ P_B` via `MA_at y := MA.filter (fun p => y ∈ p.2)`!
  let MA_at : Fin n → Finset (Sym2 (Fin n) × Sym2 (Fin n)) := fun y => MA.filter (fun p => y ∈ p.2)
  have hMA_eq : MA = P_B.biUnion MA_at := by
    ext p; simp only [Finset.mem_biUnion, MA_at, Finset.mem_filter]
    constructor
    · intro hp
      obtain ⟨y, hyPB, b, _, hp2, _, _⟩ := hmate_prop p hp
      exact ⟨y, hyPB, hp, hp2 ▸ Sym2.mem_mk_left _ _⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hpw : (P_B : Set (Fin n)).PairwiseDisjoint MA_at := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨y, _, b, hbB, hp2, _, _⟩ := hmate_prop p h1.1
    rw [hp2] at h1 h2
    have hy1R : y₁ ∈ R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₁).1).1
    have hy2R : y₂ ∈ R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy₂).1).1
    rcases Sym2.mem_iff.mp h1.2 with rfl | rfl
    · rcases Sym2.mem_iff.mp h2.2 with rfl | rfl
      · exact hne rfl
      · exact Finset.disjoint_left.mp hRB hy2R hbB
    · exact Finset.disjoint_left.mp hRB hy1R hbB
  rw [hMA_eq, Finset.sum_biUnion hpw, Finset.mul_sum]
  have hadd_sum : (∑ y ∈ P_B, (n : ℝ) * (1 / 2 - ax y - bx y)) +
      (P_B.card : ℝ) * ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2) =
      ∑ y ∈ P_B, ((n : ℝ) * (1 / 2 - ax y - bx y) + ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hadd_sum]
  apply Finset.sum_le_sum; intro y hyPB
  have hyR : y ∈ R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyPB).1).1
  have hy_not_L : y ∉ L := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyPB).1).2
  have hySB : S_min ≤ (B.filter (G.Adj y)).card := (Finset.mem_filter.mp hyPB).2
  have hy_weakA : (A.filter (G.Adj y)).card < S_min := by
    by_contra hge; push Not at hge
    exact hy_not_L (Finset.mem_filter.mpr ⟨hyR, hge, hySB⟩)
  -- Bound `(MA_at y).card ≤ (B.filter (G.Adj y)).card` using injectivity of `Prod.snd` on `M`!
  have hcard_y : (MA_at y).card ≤ (B.filter (G.Adj y)).card := by
    have hinj : Set.InjOn Prod.snd (MA_at y : Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
      hM.2.2.mono fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hsub : (MA_at y).image Prod.snd ⊆ (B.filter (G.Adj y)).image (fun b => s(y, b)) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      obtain ⟨y', hy'PB, b, hbB, hp2, hy'b, _⟩ := hmate_prop p hp.1
      rw [hp2] at hp
      have hy_eq : y = y' := by
        rcases Sym2.mem_iff.mp hp.2 with rfl | rfl
        · rfl
        · exfalso; exact Finset.disjoint_left.mp hRB hyR hbB
      subst hy_eq
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hy'b⟩, hp2.symm⟩
    calc
      (MA_at y).card = ((MA_at y).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((B.filter (G.Adj y)).image (fun b => s(y, b))).card := Finset.card_le_card hsub
      _ ≤ (B.filter (G.Adj y)).card := Finset.card_image_le
  -- Bound each `p ∈ MA_at y` by `1 - 2 * bx y + 2 * (d + r + 1) / n`!
  have hpt : ∀ p ∈ MA_at y, sideCharge A L bx p.1 ≤ 1 - 2 * bx y + 2 * (d + (R.card : ℝ) + 1) / (n : ℝ) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨y', _, b, hbB, hp2, _, hle⟩ := hmate_prop p hp.1
    rw [hp2] at hp
    have hy_eq : y = y' := by
      rcases Sym2.mem_iff.mp hp.2 with rfl | rfl
      · rfl
      · exfalso; exact Finset.disjoint_left.mp hRB hyR hbB
    rwa [hy_eq]
  have hfac_nn : 0 ≤ 1 - 2 * bx y + 2 * (d + (R.card : ℝ) + 1) / (n : ℝ) := by
    have h1 : bx y ≤ 1 / 2 := min_le_left _ _
    have h2 : 0 ≤ 2 * (d + (R.card : ℝ) + 1) / (n : ℝ) :=
      div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R.card]) (le_of_lt hn_pos)
    linarith
  have hdegB_le : ((B.filter (G.Adj y)).card : ℝ) ≤ (n : ℝ) * bx y + (d + (R.card : ℝ)) := by
    dsimp only [bx]
    rcases le_total (1 / 2 : ℝ) (((B.filter (G.Adj y)).card : ℝ) / (n : ℝ)) with hle | hge
    · rw [min_eq_left hle]
      have h1 : (B.filter (G.Adj y)).card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h1r : ((B.filter (G.Adj y)).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast h1
      linarith [(abs_le.mp hB_bal).2]
    · rw [min_eq_right hge, mul_div_cancel₀ _ (ne_of_gt hn_pos)]
      linarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hdegB_n : ((B.filter (G.Adj y)).card : ℝ) ≤ (n : ℝ) := by
    have h1 : (B.filter (G.Adj y)).card ≤ n := by
      calc
        (B.filter (G.Adj y)).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast h1
  have hna_le : (n : ℝ) * ax y ≤ (S_min : ℝ) := by
    have h1 : (n : ℝ) * ax y ≤ ((A.filter (G.Adj y)).card : ℝ) := by
      dsimp only [ax]
      calc
        (n : ℝ) * min (1 / 2) (((A.filter (G.Adj y)).card : ℝ) / (n : ℝ))
            ≤ (n : ℝ) * (((A.filter (G.Adj y)).card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn_pos)
        _ = ((A.filter (G.Adj y)).card : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    have h2 : ((A.filter (G.Adj y)).card : ℝ) ≤ (S_min : ℝ) := by exact_mod_cast le_of_lt hy_weakA
    linarith
  have hweak := weak_charge_identity (bx y)
  have hby0 : 0 ≤ bx y := le_min (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos))
  have hby1 : bx y ≤ 1 / 2 := min_le_left _ _
  have hcard_r : ((MA_at y).card : ℝ) ≤ ((B.filter (G.Adj y)).card : ℝ) := by exact_mod_cast hcard_y
  have hcancel_n : (n : ℝ) * (2 * (d + (R.card : ℝ) + 1) / (n : ℝ)) = 2 * (d + (R.card : ℝ) + 1) := by
    rw [mul_div_cancel₀ _ (ne_of_gt hn_pos)]
  have h2d_nn : 0 ≤ 2 * (d + (R.card : ℝ) + 1) / (n : ℝ) :=
    div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R.card]) (le_of_lt hn_pos)
  calc
    ∑ p ∈ MA_at y, sideCharge A L bx p.1
        ≤ ∑ _p ∈ MA_at y, (1 - 2 * bx y + 2 * (d + (R.card : ℝ) + 1) / (n : ℝ)) := Finset.sum_le_sum hpt
    _ = ((MA_at y).card : ℝ) * (1 - 2 * bx y + 2 * (d + (R.card : ℝ) + 1) / (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((B.filter (G.Adj y)).card : ℝ) * (1 - 2 * bx y + 2 * (d + (R.card : ℝ) + 1) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_r hfac_nn
    _ = ((B.filter (G.Adj y)).card : ℝ) * (1 - 2 * bx y) +
          ((B.filter (G.Adj y)).card : ℝ) * (2 * (d + (R.card : ℝ) + 1) / (n : ℝ)) := by ring
    _ ≤ ((n : ℝ) * bx y + (d + (R.card : ℝ))) * (1 - 2 * bx y) +
          (n : ℝ) * (2 * (d + (R.card : ℝ) + 1) / (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right hdegB_le (by linarith : 0 ≤ 1 - 2 * bx y)
          have h2 := mul_le_mul_of_nonneg_right hdegB_n h2d_nn
          linarith
    _ = (n : ℝ) * (bx y * (1 - 2 * bx y)) + (d + (R.card : ℝ)) * (1 - 2 * bx y) +
          2 * (d + (R.card : ℝ) + 1) := by rw [hcancel_n]; ring
    _ ≤ (n : ℝ) * (1 / 2 - ax y - bx y) + ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2) := by
          have hq : bx y * (1 - 2 * bx y) ≤ 1 / 2 - bx y := by
            have hsq : 0 ≤ (1 / 2 - bx y) ^ 2 := sq_nonneg _
            linarith only [hweak, hsq]
          have h1 : (n : ℝ) * (bx y * (1 - 2 * bx y)) ≤ (n : ℝ) * (1 / 2 - bx y) :=
            mul_le_mul_of_nonneg_left hq (le_of_lt hn_pos)
          have h2 : (d + (R.card : ℝ)) * (1 - 2 * bx y) ≤ d + (R.card : ℝ) := by
            have hdR_nn : 0 ≤ d + (R.card : ℝ) := add_nonneg hd (Nat.cast_nonneg _)
            nlinarith only [hdR_nn, hby0]
          linarith only [h1, h2, hna_le]

/-- Full two-sided charging inequality (`PROOF.md` §5):
`4 * n * ∑_{x ∈ L} a_x * b_x ≤ n * ∑_{y ∈ P} (1/2 - a_y - b_y) + s + r * S_min + 3 * r * (d + r) + 20 * n + 2 * r`,
where `s = FA.card + FB.card + T.card - 2 * M.card`. -/
theorem full_charging_ineq {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (hn : 1 ≤ n)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) (Δ S_min : ℕ)
    (hℓ7 : 7 ≤ ℓ)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1)
    (hSmin : Δ + 25 ≤ S_min) (hSmin_small : 4 * S_min ≤ n)
    (hAsize : 2 * Δ + ℓ + 25 < A.card) (hBsize : 2 * Δ + ℓ + 25 < B.card)
    {d : ℝ} (hd : 0 ≤ d)
    (hA_bal : |(A.card : ℝ) - (n : ℝ) / 2| ≤ d + ((A ∪ B)ᶜ.card : ℝ))
    (hB_bal : |(B.card : ℝ) - (n : ℝ) / 2| ≤ d + ((A ∪ B)ᶜ.card : ℝ))
    {M : Finset (Sym2 (Fin n) × Sym2 (Fin n))}
    (hM : IsBipartiteMatching (retainedSide G A B S_min) (retainedSide G B A S_min)
      (fun e₁ e₂ => ¬ Compatible G ℓ e₁ e₂) M) :
    let R := (A ∪ B)ᶜ
    let L := strongBothSet G A B S_min
    let P := R \ L
    let FA := retainedSide G A B S_min
    let FB := retainedSide G B A S_min
    let T := retainedCross G A B
    let ax : Fin n → ℝ := fun x => min (1 / 2) (((A.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    let bx : Fin n → ℝ := fun x => min (1 / 2) (((B.filter (G.Adj x)).card : ℝ) / (n : ℝ))
    4 * (n : ℝ) * ∑ x ∈ L, ax x * bx x ≤
      (n : ℝ) * ∑ y ∈ P, (1 / 2 - ax y - bx y) +
      ((FA.card : ℝ) + (FB.card : ℝ) + (T.card : ℝ) - 2 * (M.card : ℝ)) +
      (R.card : ℝ) * ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2) + 10 * (n : ℝ) := by
  intro R L P FA FB T ax bx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hax_le : ∀ x, ax x ≤ 1 / 2 := fun x => min_le_left _ _
  have hbx_le : ∀ x, bx x ≤ 1 / 2 := fun x => min_le_left _ _
  -- Lower bound on total charge over `FA` and `FB`
  have hloA : 2 * (n : ℝ) * ∑ x ∈ L, ax x * bx x - 10 * (A.card : ℝ) ≤
      ∑ e ∈ FA, sideCharge A L bx e := sum_sideCharge_ge G hn hAB S_min
  have hloB : 2 * (n : ℝ) * ∑ x ∈ strongBothSet G B A S_min, bx x * ax x - 10 * (B.card : ℝ) ≤
      ∑ e ∈ FB, sideCharge B (strongBothSet G B A S_min) ax e := sum_sideCharge_ge G hn hAB.symm S_min
  have hL_comm : strongBothSet G B A S_min = L := strongBothSet_comm G B A S_min
  have hAB_n : (A.card : ℝ) + (B.card : ℝ) ≤ (n : ℝ) := by
    have : A.card + B.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hAB]; simpa using Finset.card_le_univ (A ∪ B)
    exact_mod_cast this
  have hlo_tot : 4 * (n : ℝ) * ∑ x ∈ L, ax x * bx x - 10 * (n : ℝ) ≤
      (∑ e ∈ FA, sideCharge A L bx e) + (∑ e ∈ FB, sideCharge B L ax e) := by
    rw [hL_comm] at hloB
    have hmul_comm : ∑ x ∈ L, bx x * ax x = ∑ x ∈ L, ax x * bx x :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hmul_comm] at hloB
    linarith
  -- Split `FA` and `FB` into matched (`MA_im`, `MB_im`) and unmatched edges
  let MA_im := M.image Prod.fst
  let MB_im := M.image Prod.snd
  have hMA_sub : MA_im ⊆ FA := fun e he => by
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩; exact (hM.1 p hp).1
  have hMB_sub : MB_im ⊆ FB := fun e he => by
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩; exact (hM.1 p hp).2.1
  have hMA_card : MA_im.card = M.card := Finset.card_image_of_injOn hM.2.1
  have hMB_card : MB_im.card = M.card := Finset.card_image_of_injOn hM.2.2
  have hFA_split : ∑ e ∈ FA, sideCharge A L bx e ≤
      (∑ p ∈ M, sideCharge A L bx p.1) + ((FA.card : ℝ) - (M.card : ℝ)) := by
    rw [← Finset.sum_sdiff hMA_sub, Finset.sum_image hM.2.1]
    have hrem : ∑ e ∈ FA \ MA_im, sideCharge A L bx e ≤ ((FA \ MA_im).card : ℝ) := by
      calc
        ∑ e ∈ FA \ MA_im, sideCharge A L bx e ≤ ∑ _e ∈ FA \ MA_im, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ => sideCharge_le_one hbx_le e
        _ = ((FA \ MA_im).card : ℝ) := by simp
    have hsd : ((FA \ MA_im).card : ℝ) = (FA.card : ℝ) - (M.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hMA_sub, Nat.cast_sub (Finset.card_le_card hMA_sub), hMA_card]
    linarith
  have hFB_split : ∑ e ∈ FB, sideCharge B L ax e ≤
      (∑ p ∈ M, sideCharge B L ax p.2) + ((FB.card : ℝ) - (M.card : ℝ)) := by
    rw [← Finset.sum_sdiff hMB_sub, Finset.sum_image hM.2.2]
    have hrem : ∑ e ∈ FB \ MB_im, sideCharge B L ax e ≤ ((FB \ MB_im).card : ℝ) := by
      calc
        ∑ e ∈ FB \ MB_im, sideCharge B L ax e ≤ ∑ _e ∈ FB \ MB_im, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ => sideCharge_le_one hax_le e
        _ = ((FB \ MB_im).card : ℝ) := by simp
    have hsd : ((FB \ MB_im).card : ℝ) = (FB.card : ℝ) - (M.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hMB_sub, Nat.cast_sub (Finset.card_le_card hMB_sub), hMB_card]
    linarith
  -- Apply `matched_sideCharge_upper` to both sides!
  let P_B := P.filter (fun y => S_min ≤ (B.filter (G.Adj y)).card)
  let P_A := P.filter (fun y => S_min ≤ (A.filter (G.Adj y)).card)
  have hupA : ∑ p ∈ M, sideCharge A L bx p.1 ≤
      (n : ℝ) * ∑ y ∈ P_B, (1 / 2 - ax y - bx y) +
      (P_B.card : ℝ) * ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2) :=
    matched_sideCharge_upper G hn hAB Δ S_min hℓ7 hdenseA hdenseB hSmin hAsize hBsize hd hB_bal hM
  -- Swap `M` for side `B`!
  let M_swap := M.image Prod.swap
  have hM_swap : IsBipartiteMatching FB FA (fun e₁ e₂ => ¬ Compatible G ℓ e₁ e₂) M_swap := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      obtain ⟨h1, h2, hnc⟩ := hM.1 q hq
      exact ⟨h2, h1, fun hc => hnc hc.symm⟩
    · intro p₁ h1 p₂ h2 hfst
      rcases Finset.mem_image.mp h1 with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q₂, hq₂, rfl⟩
      exact congrArg Prod.swap (hM.2.2 hq₁ hq₂ hfst)
    · intro p₁ h1 p₂ h2 hsnd
      rcases Finset.mem_image.mp h1 with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q₂, hq₂, rfl⟩
      exact congrArg Prod.swap (hM.2.1 hq₁ hq₂ hsnd)
  have hA_bal' : |(A.card : ℝ) - (n : ℝ) / 2| ≤ d + ((B ∪ A)ᶜ.card : ℝ) := by
    rwa [Finset.union_comm B A]
  have hupB : ∑ p ∈ M_swap, sideCharge B (strongBothSet G B A S_min) ax p.1 ≤
      (n : ℝ) * ∑ y ∈ ((B ∪ A)ᶜ \ strongBothSet G B A S_min).filter (fun y => S_min ≤ (A.filter (G.Adj y)).card),
        (1 / 2 - bx y - ax y) +
      ((((B ∪ A)ᶜ \ strongBothSet G B A S_min).filter (fun y => S_min ≤ (A.filter (G.Adj y)).card)).card : ℝ) *
        ((S_min : ℝ) + 3 * (d + ((B ∪ A)ᶜ.card : ℝ)) + 2) :=
    matched_sideCharge_upper G hn hAB.symm Δ S_min hℓ7 hdenseB hdenseA hSmin hBsize hAsize hd hA_bal' hM_swap
  have hsum_swap : ∑ p ∈ M_swap, sideCharge B (strongBothSet G B A S_min) ax p.1 =
      ∑ p ∈ M, sideCharge B L ax p.2 := by
    rw [hL_comm, Finset.sum_image (fun p₁ _ p₂ _ h => Prod.swap_injective h)]
    rfl
  rw [hsum_swap, Finset.union_comm B A, hL_comm] at hupB
  -- Combine `P_B`, `P_A`, and `P_0 = P \ (P_B ∪ P_A)`!
  have hdisj_PA_PB : Disjoint P_B P_A := by
    rw [Finset.disjoint_left]; intro y h1 h2
    rw [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
    exact h1.1.2 (Finset.mem_filter.mpr ⟨h1.1.1, h2.2, h1.2⟩)
  have hcard_PAPB : P_B.card + P_A.card ≤ R.card := by
    rw [← Finset.card_union_of_disjoint hdisj_PA_PB]
    exact Finset.card_le_card ((Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)).trans Finset.sdiff_subset)
  have hP0_nn : ∀ y ∈ P \ (P_B ∪ P_A), 0 ≤ (n : ℝ) * (1 / 2 - ax y - bx y) := by
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
    have hltB : (B.filter (G.Adj y)).card < S_min := by
      by_contra hge; push Not at hge
      exact hy.2.1 (Finset.mem_filter.mpr ⟨hy.1, hge⟩)
    have hltA : (A.filter (G.Adj y)).card < S_min := by
      by_contra hge; push Not at hge
      exact hy.2.2 (Finset.mem_filter.mpr ⟨hy.1, hge⟩)
    have h1 : (n : ℝ) * ax y ≤ (S_min : ℝ) := by
      calc
        (n : ℝ) * ax y ≤ (n : ℝ) * (((A.filter (G.Adj y)).card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn_pos)
        _ = ((A.filter (G.Adj y)).card : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
        _ ≤ (S_min : ℝ) := by exact_mod_cast le_of_lt hltA
    have h2 : (n : ℝ) * bx y ≤ (S_min : ℝ) := by
      calc
        (n : ℝ) * bx y ≤ (n : ℝ) * (((B.filter (G.Adj y)).card : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn_pos)
        _ = ((B.filter (G.Adj y)).card : ℝ) := mul_div_cancel₀ _ (ne_of_gt hn_pos)
        _ ≤ (S_min : ℝ) := by exact_mod_cast le_of_lt hltB
    have h4S : 4 * (S_min : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSmin_small
    linarith
  have hsum_P : (n : ℝ) * ∑ y ∈ P_B, (1 / 2 - ax y - bx y) +
      (n : ℝ) * ∑ y ∈ P_A, (1 / 2 - bx y - ax y) ≤
      (n : ℝ) * ∑ y ∈ P, (1 / 2 - ax y - bx y) := by
    have hrew : ∑ y ∈ P_A, (1 / 2 - bx y - ax y) = ∑ y ∈ P_A, (1 / 2 - ax y - bx y) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, ← mul_add, ← Finset.sum_union hdisj_PA_PB, Finset.mul_sum, Finset.mul_sum]
    have hsub : P_B ∪ P_A ⊆ P := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_sdiff hsub]
    linarith [Finset.sum_nonneg hP0_nn]
  have hcard_r : (P_B.card : ℝ) + (P_A.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hcard_PAPB
  have herr_nn : 0 ≤ (S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2 := by positivity
  have hmul_card : ((P_B.card : ℝ) + (P_A.card : ℝ)) * ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2) ≤
      (R.card : ℝ) * ((S_min : ℝ) + 3 * (d + (R.card : ℝ)) + 2) :=
    mul_le_mul_of_nonneg_right hcard_r herr_nn
  have hT_nn : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  linarith

end ChargingBound

end RainbowSevenCycle
