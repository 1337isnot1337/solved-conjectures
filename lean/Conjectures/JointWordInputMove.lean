import Conjectures.JointWordGridTags

/-! One pair of marked slots gives the same test as sorting the lengths
first and recomputing all the marks. A zero directed offset is allowed. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m N n i j : ℕ} {x : RankSpace} {H : SlotTest ℕ (ZMod m)}

theorem SymmetricSlots.merge (h : SymmetricSlots H) (hg : OnGrid N x)
    (hn : ∀ k, 0 ≤ x k) (hs : Antitone x) (hz : ∀ k ≥ n, x k = 0)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) (u : ℝ) (a : ZMod m) :
    H (play insertFront (i,j) (gridTags m N x) u a) =
      H (gridTags m N (rankMerge i j x)) := by
  have hv (k) : 0 ≤ pool i j x k := by
    unfold pool
    split
    · exact add_nonneg (hn _) (hn _)
    split
    · exact le_rfl
    exact hn _
  have h0 (k) (hk : n ≤ k) : pool i j x k = 0 := by
    simp [pool,(hi.trans_le hk).ne',(hj.trans_le hk).ne',hz k hk]
  rw [merged_tags hg hij,h.sort hv h0 N,ordered_pool hn hs hz hi hj hij]

theorem SymmetricSlots.split (h : SymmetricSlots H) (hg : OnGrid N x)
    (hn : ∀ k, 0 ≤ x k) (hs : Antitone x) (hz : ∀ k ≥ n, x k = 0)
    (hi : i < n) {d : ℕ} (hd : d < gridParts N (x i)) :
    H (play insertFront (i,i) (gridTags m N x) (d / (gridParts N (x i) : ℝ)) (d : ZMod m)) =
      H (gridTags m N (rankSplit i x (d / (gridParts N (x i) : ℝ)))) := by
  let u := d / (gridParts N (x i) : ℝ)
  have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold u; positivity,div_le_one_of_le₀ (Nat.cast_le.mpr hd.le) (by positivity)⟩
  have hv (k) : 0 ≤ rawSplit i x u k := by
    cases k with
    | zero => exact mul_nonneg hu.1 (hn i)
    | succ k =>
      rw [rawSplit_succ]
      by_cases hki : k = i
      · rw [hki,spike,ite_eq_left rfl]
        exact sub_nonneg.mpr (mul_le_of_le_one_left (hn i) hu.2)
      simpa [spike,hki] using hn k
  have h0 (k) (hk : n+1 ≤ k) : rawSplit i x u k = 0 := by
    obtain _|k := k
    · omega
    have hnk : n ≤ k := Nat.le_of_succ_le_succ hk
    simp only [rawSplit_succ,spike,ite_eq_right (hi.trans_le hnk).ne',hz k hnk,sub_zero]
  rw [split_tags hg hd,h.sort hv h0 N,ordered_rawSplit hn hs hz hi]

theorem SymmetricSlots.discrete (h : SymmetricSlots H) (hg : OnGrid N x)
    (hn : ∀ k, 0 ≤ x k) (hs : Antitone x) (hz : ∀ k ≥ n, x k = 0)
    (hi : i < n) (hj : j < n) (hp : 0 < x i) :
    offsetPlay insertFront (i,j) (N+1) H (gridTags m N x) =
      discreteMove N (fun y => H (gridTags m N y)) x i j := by
  let l := gridParts N (x i)
  have hl : 0 < l := by
    by_contra! hh
    have he := hg i
    rw [show gridParts N (x i) = 0 from Nat.eq_zero_of_le_zero hh,Nat.cast_zero,zero_div] at he
    exact hp.ne' he
  have hq : lastOffset (N+1) (x i) = l - 1 := by
    rw [lastOffset,Nat.cast_succ,mul_comm]
    rfl
  have he (d : ℕ) : mesh (l-1) d = d / (gridParts N (x i) : ℝ) := by
    rw [mesh,← Nat.cast_succ,show (l-1).succ = gridParts N (x i) from Nat.sub_add_cancel hl]
  unfold offsetPlay markedGrid
  simp only [gridTags,hq,add_zero,Nat.sub_add_cancel hl,he]
  by_cases hij : i = j
  · subst j
    rw [discreteMove,ite_eq_left rfl,offsetMean,offsetMean]
    exact congrArg (· / (l : ℝ)) (sum_congr rfl fun d hd =>
      h.split hg hn hs hz hi (mem_range.mp hd))
  rw [discreteMove,ite_eq_right hij,offsetMean]
  have hh (d : ℕ) (_ : d ∈ range l) := h.merge hg hn hs hz hi hj hij
    (d / (gridParts N (x i) : ℝ)) (d : ZMod m)
  unfold gridTags at hh
  rw [sum_congr rfl hh,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

end
end FerayNonpower.Joint
