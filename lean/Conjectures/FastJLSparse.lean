import Conjectures.FastJLSigns

/-! Sparse unit balls and restrictions, with a threshold form of trimming. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} {s t : Finset I} {x y : V I} {k r : ℕ}

def On (s : Finset I) (x : V I) := ∀ i, i ∉ s → x i = 0
def Sparse (k : ℕ) (x : V I) := ∃ s, s.card ≤ k ∧ On s x
def part (s : Finset I) (x : V I) : V I := fun i => if i ∈ s then x i else 0

theorem On.sub (hx : On s x) (hy : On s y) : On s (x-y) := by
  intro i hi
  simp [hx i hi,hy i hi]
theorem On.of_zero (hx : On s x) (hy : ∀ i, x i = 0 → y i = 0) : On s y :=
  fun i hi => hy i (hx i hi)
theorem On.mono (hx : On s x) (h : s ⊆ t) : On t x := fun i hi => hx i (mt (@h i) hi)
theorem Sparse.mono (hx : Sparse k x) (h : k ≤ r) : Sparse r x := by
  obtain ⟨s,hc,hs⟩ := hx
  exact ⟨s,hc.trans h,hs⟩
theorem Sparse.of_zero (hx : Sparse k x) (hy : ∀ i, x i = 0 → y i = 0) : Sparse k y := by
  obtain ⟨s,hc,hs⟩ := hx
  exact ⟨s,hc,hs.of_zero hy⟩
theorem Sparse.zero (hx : Sparse 0 x) : x = 0 := by
  obtain ⟨s,hc,hs⟩ := hx
  have he : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  subst s
  exact funext fun i => hs i (by simp)
theorem part_on (s : Finset I) (x : V I) : On s (part s x) :=
  fun _ hi => ite_eq_right hi
theorem part_sparse (hs : s.card ≤ k) (x : V I) : Sparse k (part s x) :=
  ⟨s,hs,part_on _ _⟩
theorem part_abs (s : Finset I) (x : V I) (i : I) : |part s x i| ≤ |x i| := by
  by_cases h : i ∈ s <;> simp [part,h]
theorem part_of_mem (x : V I) {i : I} (hi : i ∈ s) : part s x i = x i := ite_eq_left hi
theorem part_union (h : Disjoint s t) (x : V I) :
    part (s ∪ t) x = part s x + part t x := by
  funext i
  by_cases hi : i ∈ s
  · simp [part,hi,disjoint_left.mp h hi]
  simp [part,hi]

variable [Fintype I]
theorem part_pair (s : Finset I) (x : V I) : part s x + part sᶜ x = x := by
  funext i
  by_cases h : i ∈ s <;> simp [part,h]
theorem part_en (s : Finset I) (x : V I) : en (part s x) = ∑ i ∈ s, x i^2 := by
  simp [en,part,ite_pow]
theorem part_en_le (s : Finset I) (x : V I) : en (part s x) ≤ en x := by
  rw [part_en]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
theorem part_len (s : Finset I) (x : V I) : len (part s x) ≤ len x :=
  len_mono (part_en_le _ _)
theorem part_l1 (s : Finset I) (x : V I) : l1 (part s x) ≤ l1 x :=
  sum_le_sum fun i _ => part_abs _ _ i

theorem ip_part (s : Finset I) (x y : V I) : ip (part s x) y = ip x (part s y) := by
  unfold ip
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [part,hi]
theorem On.ip_part (h : On s x) (y : V I) : ip x (part s y) = ip x y := by
  rw [← FastJL.ip_part]
  have he : part s x = x := by
    funext i
    by_cases hi : i ∈ s <;> simp [part,hi,h i]
  rw [he]
omit [Fintype I] in
theorem On.part (h : On s x) : FastJL.part s x = x := by
  funext i
  by_cases hi : i ∈ s <;> simp [FastJL.part,hi,h i]
theorem l1_sparse (hx : Sparse k x) : l1 x ≤ √(k:ℝ) * len x := by
  obtain ⟨s,hc,hs⟩ := hx
  let u : V I := fun i => |x i|
  have hu : On s u := by intro i hi; simp [u,hs i hi]
  have t := cs (part s (fun _ => 1)) u
  rw [ip_part,hu.part] at t
  have h₁ : len u = len x := by simp [u,len,en]
  have h₂ : len (part s (fun _ => 1)) ≤ √(k:ℝ) := by
    rw [len,part_en]
    simp [hc]
  rw [h₁] at t
  have ht := (le_abs_self (ip (fun _ => 1) u)).trans
    (t.trans (mul_le_mul_of_nonneg_right h₂ (len_nn x)))
  simpa [u,ip,l1] using ht

end
end FastJL
