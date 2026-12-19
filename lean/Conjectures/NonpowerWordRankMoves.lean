import Conjectures.NonpowerWordRankEdits

/-! On ranked sequences the two possible moves require only finitely
many deletions and insertions. Express each outcome directly in the
original coordinates, without naming a representative for equal parts. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x : ℕ → ℝ} {p : ℝ → ℝ} {i j : ℕ}

def rankMerge (i j : ℕ) (x : ℕ → ℝ) :=
  rankInsert (x i + x j) (rankDelete (min i j) (rankDelete (max i j) x))

def rankSplit (i : ℕ) (x : ℕ → ℝ) (u : ℝ) :=
  rankInsert (u * x i) (rankInsert (x i - u * x i) (rankDelete i x))

theorem insert_nonneg (h : ∀ k, 0 ≤ x k) (a : ℝ) : ∀ k, 0 ≤ rankInsert a x k
  | 0 => (h 0).trans (le_max_left _ _)
  | k+1 => (h (k+1)).trans (le_max_left _ _)

theorem merge_read (h : RankView x p) (hn : ∀ k, 0 ≤ x k) (hij : i ≠ j) :
    readRanks (mergeProfile reaches (x i) (x j) p) = rankMerge i j x := by
  have hl : min i j < max i j := by omega
  have he : rankDelete (max i j) x (min i j) = x (min i j) := by
    rw [rankDelete,ite_eq_left hl]
  have hv := (((h.delete (max i j)).delete (min i j)).insert (x i + x j)).read
    (insert_nonneg (fun _ => hn _) _)
  refine Eq.trans (congrArg readRanks ?_) hv
  funext t
  rw [mergeProfile,he]
  rcases le_total i j with hle|hle
  · rw [max_eq_right hle,min_eq_left hle]
    ring
  · rw [max_eq_left hle,min_eq_right hle]
    ring

theorem split_read (h : RankView x p) (hn : ∀ k, 0 ≤ x k)
    {N l d : ℕ} (hd : d < l) (hi : x i = l / ((N : ℝ)+1)) :
    readRanks (splitProfile reaches N l d p) = rankSplit i x ((d : ℝ) / l) := by
  have hv := (((h.delete i).insert (x i - d / (l : ℝ) * x i)).insert
    (d / (l : ℝ) * x i)).read (insert_nonneg (insert_nonneg (fun _ => hn _) _) _)
  have hl : (l : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hd).ne'
  have he : d / (l : ℝ) * x i = d / ((N : ℝ)+1) := by
    rw [hi,div_mul_div_cancel₀ hl]
  unfold rankSplit
  have hav : ∀ t : ℝ, 0 < t → splitProfile reaches N l d p t =
      p t - reaches t (x i) + reaches t (x i - d / (l : ℝ) * x i) +
        reaches t (d / (l : ℝ) * x i) := by
    intro t ht
    rw [splitProfile,he,hi]
    by_cases hz : d = 0
    · subst d
      simp [reaches,ht.not_ge]
    rw [ite_eq_right hz,Nat.cast_sub hd.le,sub_div]
    ring
  refine Eq.trans ?_ hv
  funext k
  unfold readRanks
  apply congrArg sSup
  ext t
  exact or_congr Iff.rfl (and_congr_right fun ht => by rw [hav _ ht])

end
end FerayNonpower
