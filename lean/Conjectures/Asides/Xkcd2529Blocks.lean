import Conjectures.Asides.Xkcd2529Window

/-! # Disjoint blocks centred at all marks except the endpoint -/

namespace MarbleWalk.Blocks
open Finset Slots
open scoped Classical
noncomputable section

def start (N u : ℕ) := N - N/2 + N*u

theorem center_start (N u : ℕ) : center N (start N u) = N*(u+1) := by
  unfold center start
  rw [Nat.mul_succ]
  omega

theorem end_le {N u k : ℕ} (hu : u < k-1) : start N u + N ≤ N*k := by
  have h := Nat.mul_le_mul_left N (show u+2 ≤ k by omega)
  rw [Nat.mul_add,Nat.mul_two] at h
  unfold start
  omega

theorem apart {N u j : ℕ} (hu : u < j) : start N u + N ≤ start N j := by
  have h := Nat.mul_le_mul_left N hu
  rw [Nat.mul_succ] at h
  unfold start
  omega

variable {N h p k u j a b : ℕ} {D α η : ℝ} {w v : Path}

theorem good_same (hs : Scale N h D)
    (eq : piece w p N = piece v p N) :
    Good N h D α p w ↔ Good N h D α p v := by
  have lg := hs.large
  have sm := hs.small
  have common {t l : ℕ} (ht : t+l ≤ N) : piece w (p+t) l = piece v (p+t) l := by
    rw [← piece_piece w ht, ← piece_piece v ht,eq]
  have left : scan w false p (margin N) = scan v false p (margin N) := by
    refine sum_congr rfl fun i hi => congrArg bit (propext (occurs_same (common ?_)))
    have := mem_range.mp hi
    change i+16 ≤ N
    unfold margin at *
    omega
  have right : scan w true (p+far N) (margin N) = scan v true (p+far N) (margin N) := by
    refine sum_congr rfl fun i hi => ?_
    rw [add_assoc]
    apply congrArg bit
    apply propext
    apply occurs_same
    apply common
    have := mem_range.mp hi
    change far N + i + 18 ≤ N
    unfold far
    unfold margin at *
    omega
  have hc : center N p - 2*h = p+(N/2-2*h) := by
    unfold center
    unfold margin at *
    omega
  unfold Good tight
  rw [left,right,hc,common (by unfold margin at *; omega)]

theorem outside (mv : Move p (p+far N) (margin N) w v)
    (lg : 20 ≤ margin N) {i l : ℕ} (hout : i+l ≤ p ∨ p+N ≤ i) :
    piece w i l = piece v i l := by
  obtain ⟨a,_,b,hb,e⟩ := mv
  rcases hout with e'|e'
  · exact e.before (by omega)
  · have := mem_range.mp hb
    apply e.after
    unfold far
    unfold margin at *
    omega

theorem other_mark (hs : Scale N h D)
    (mv : Move (start N u) (start N u+far N) (margin N) w v) (hj : j ≠ u+1) :
    site w (N*j) = site v (N*j) := by
  apply piece_site
  apply outside mv hs.large
  have lg := hs.large
  unfold margin at lg
  unfold start
  rcases (show j ≤ u ∨ u+2 ≤ j by omega) with hj|hj
  · have := Nat.mul_le_mul_left N hj
    omega
  · have := Nat.mul_le_mul_left N hj
    rw [Nat.mul_add,Nat.mul_two] at this
    omega

theorem other_good (hs : Scale N h D)
    (mv : Move (start N u) (start N u+far N) (margin N) w v) (hj : j ≠ u) :
    Good N h D α (start N j) w ↔ Good N h D α (start N j) v := by
  apply good_same hs
  apply outside mv hs.large
  exact hj.lt_or_gt.imp apart apart

def mark (N a : ℕ) (w : Path) := site w (N*a)

def through (p q : Point) := (exists_line p q).choose

def line (N a b : ℕ) (w : Path) := through (mark N a w) (mark N b w)

def free (k a b : ℕ) := (range (k-1)).filter fun u => a ≠ u+1 ∧ b ≠ u+1

def hit (N h : ℕ) (D α : ℝ) (a b u : ℕ) (w : Path) :=
  Good N h D α (start N u) w ∧ (line N a b w).On (mark N (u+1) w)

theorem fixed_line (hs : Scale N h D)
    (mv : Move (start N u) (start N u+far N) (margin N) w v) (hu : u ∈ free k a b) :
    line N a b w = line N a b v := by
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hu
  unfold line mark
  rw [other_mark hs mv ha,other_mark hs mv hb]

def allHit (N k h : ℕ) (D α : ℝ) (a b : ℕ) (S : Finset ℕ) :=
  (space (N*k)).filter fun w => ∀ j ∈ S, hit N h D α a b j w

private theorem stable_hit (hs : Scale N h D) (hu : u ∈ free k a b) {S : Finset ℕ}
    (hu' : u ∉ S) :
    Stable (N*k) (start N u) (start N u+far N) (margin N) (allHit N k h D α a b S) := by
  refine ⟨fun _ hw => mem_space.mp (mem_filter.mp hw).1,?_⟩
  intro w v hw hv mv
  have e (j) (hj : j ∈ S) : hit N h D α a b j w ↔ hit N h D α a b j v := by
    have he : j ≠ u := fun e => hu' (e ▸ hj)
    rw [hit,hit,other_good hs mv he,fixed_line hs mv hu,mark,mark,other_mark hs mv (by omega)]
  simp only [allHit,mem_filter,mem_space,hw,hv,true_and]
  exact forall_congr' fun j => forall_congr' (e j)

/-- Each additional prescribed good centre on the same line costs a factor η.
This estimate does not require independent blocks. -/
theorem joint_hits (hs : Scale N h D) (ha : 0 < α) (he : 1003 ≤ D * α^2 * η)
    (hη : 0 < η) {S : Finset ℕ} (hS : S ⊆ free k a b) :
    ((allHit N k h D α a b S).card : ℝ) ≤ η^S.card * (space (N*k)).card := by
  induction S using Finset.induction_on with
  | empty => simp [allHit]
  | @insert u S hu ih =>
    have hu' := hS (mem_insert_self u S)
    have hend := end_le (N := N) (mem_range.mp (mem_filter.mp hu').1)
    have e : allHit N k h D α a b (insert u S) =
        (allHit N k h D α a b S).filter (fun w =>
          Good N h D α (start N u) w ∧ (line N a b w).On (site w (N*(u+1)))) := by
      ext w
      simp only [allHit,mem_filter,forall_mem_insert]
      unfold hit mark
      tauto
    have h₁ := block_line hs ha he hend (stable_hit (α := α) hs hu' hu) (line N a b)
      (fun _ _ _ _ mv => fixed_line hs mv hu')
    rw [center_start] at h₁
    rw [e,card_insert_of_notMem hu,pow_succ',mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (ih (Subset.trans (subset_insert _ _) hS)) hη.le)

end
end MarbleWalk.Blocks
