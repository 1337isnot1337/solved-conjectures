import Conjectures.MetschPlaneBlockers.Excess

/-!
# The last case of Lemma 1: all excesses nonnegative

If all point excesses are nonnegative, every line `k ∉ B` has `s_k ≥ 2`, and
some line `l ∉ B` has `s_l = 2`, then `E ≥ 2 + 2q(θ₃ - 2)` (for `q ≥ 3`).
-/

namespace MetschPlaneBlockers

open Module

section Plane

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
  [FiniteDimensional K V]

variable (B : Finset (Submodule K V))

omit [Fintype K] in
open Classical in
/-- A member `m ≠ l` of the family contains at most one point of the line `l`. -/
theorem card_points_on_both (hS : IsLineFamily B) {l m : Submodule K V} (hl : finrank K l = 2)
    (hm : m ∈ B) (hlB : l ∉ B) :
    ((ptSet l).filter fun x => x.submodule ≤ m).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, mem_ptSet] at ha hb
  by_contra hab
  have h2 := finrank_sup_two_points hab
  have hle : a.submodule ⊔ b.submodule ≤ m ⊓ l := sup_le (le_inf ha.2 ha.1) (le_inf hb.2 hb.1)
  have e1 := Submodule.eq_of_le_of_finrank_eq (hle.trans inf_le_left) (by rw [h2, hS m hm])
  have e2 := Submodule.eq_of_le_of_finrank_eq (hle.trans inf_le_right) (by rw [h2, hl])
  exact hlB (e2 ▸ e1 ▸ hm)

omit [FiniteDimensional K V] in
/-- In a plane `A ⊃ l` with exactly one member of `B`, the points of `A` have
total excess at least `2(q + 1)`. -/
theorem plane_sum_ge (hS : IsLineFamily B) (hq : 3 ≤ Fintype.card K)
    (hnn : ∀ y, 0 ≤ hval B y)
    (hall : ∀ k : Submodule K V, finrank K k = 2 → k ∉ B → 2 ≤ sLine B k)
    {l : Submodule K V} (hl : finrank K l = 2) (hlB : l ∉ B) (hs : sLine B l = 2)
    {A : Submodule K V} (hA : finrank K A = 3) (hlA : l ≤ A) (hc : chosenIn B A = 1) :
    2 * ((Fintype.card K : ℤ) + 1) ≤ ∑ y ∈ ptSet A, hval B y := by
  classical
  unfold chosenIn at hc
  obtain ⟨m, hmeq⟩ := Finset.card_eq_one.mp hc
  have hmB : m ∈ B := (Finset.mem_filter.mp (hmeq ▸ Finset.mem_singleton_self m)).1
  -- the points of `l` with nonzero excess: at most two
  have hpos : ((ptSet l).filter fun x => ¬ hval B x = 0).card ≤ 2 := by
    have h1 : (((ptSet l).filter fun x => ¬ hval B x = 0).card : ℤ) ≤
        ∑ x ∈ (ptSet l).filter (fun x => ¬ hval B x = 0), hval B x := by
      have := Finset.card_nsmul_le_sum ((ptSet l).filter fun x => ¬ hval B x = 0) (hval B) 1
        (by
          intro x hx
          have := (Finset.mem_filter.mp hx).2
          have := hnn x
          omega)
      simpa using this
    have h2 : ∑ x ∈ (ptSet l).filter (fun x => ¬ hval B x = 0), hval B x ≤ sLine B l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => hnn x)
    omega
  have hzero : (Fintype.card K) - 1 ≤ ((ptSet l).filter fun x => hval B x = 0).card := by
    have := Finset.card_filter_add_card_filter_not (s := ptSet l)
      (fun x => hval B x = 0)
    rw [card_ptSet_line hl] at this
    omega
  have hx' : ∃ x' ∈ ptSet l, hval B x' = 0 ∧ ¬ x'.submodule ≤ m := by
    by_contra hcon
    push Not at hcon
    have hsub : (ptSet l).filter (fun x => hval B x = 0) ⊆
        (ptSet l).filter (fun x => x.submodule ≤ m) := by
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h1, hcon x h1 h2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := card_points_on_both B hS hl hmB hlB
    omega
  obtain ⟨x', hx'l, hx'0, hx'm⟩ := hx'
  have hx'A : x'.submodule ≤ A := (mem_ptSet.mp hx'l).trans hlA
  have hsum := sum_supersets x'.finrank_submodule hx'A (hval B)
  rw [ptSet_point, Finset.sum_singleton, hx'0, mul_zero, add_zero] at hsum
  rw [← hsum]
  have hcard := card_lines_through_point_plane hA hx'A
  have hge := Finset.card_nsmul_le_sum (supersets x'.submodule A 1)
    (fun k => ∑ y ∈ ptSet k, hval B y) 2 (by
      intro k hk
      obtain ⟨hk2, hxk, hkA⟩ := mem_supersets.mp hk
      refine hall k hk2 (fun hkB => hx'm ?_)
      have : k ∈ B.filter (fun m => m ≤ A) := Finset.mem_filter.mpr ⟨hkB, hkA⟩
      rw [hmeq, Finset.mem_singleton] at this
      exact this ▸ hxk)
  rw [hcard, nsmul_eq_mul] at hge
  push_cast at hge
  linarith

/-- The plane argument of Lemma 1 (case `δ = 0`, `q ≥ 3`). -/
theorem plane_argument (hV : finrank K V = 6) (hS : IsLineFamily B) (hB : BlocksPlanes B)
    (hq : 3 ≤ Fintype.card K) (hnn : ∀ y, 0 ≤ hval B y)
    (hall : ∀ k : Submodule K V, finrank K k = 2 → k ∉ B → 2 ≤ sLine B k)
    {l : Submodule K V} (hl : finrank K l = 2) (hlB : l ∉ B) (hs : sLine B l = 2) :
    2 + 2 * (Fintype.card K : ℤ) * ((Fintype.card K : ℤ) ^ 3 + (Fintype.card K : ℤ) ^ 2 +
      Fintype.card K - 1) ≤ excess B := by
  set q : ℤ := (Fintype.card K : ℤ) with hqdef
  set N := supersets l ⊤ 2 with hN
  have hNc : (N.card : ℤ) = q ^ 3 + q ^ 2 + q + 1 := by
    rw [hN, card_planes_through_line hV hl]; push_cast; ring
  have hsum := sum_supersets hl (le_top : l ≤ ⊤) (hval B)
  rw [ptSet_top] at hsum
  have hsl := sLine_eq B hV hS hl hlB
  rw [hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsl
  have hterm : ∀ π ∈ N, 2 * q * (2 - (chosenIn B π : ℤ)) ≤
      (∑ y ∈ ptSet π, hval B y) - sLine B l := by
    intro π hπ
    obtain ⟨hπ3, hlπ, -⟩ := mem_supersets.mp hπ
    have hc1 := chosenIn_pos B hB hπ3
    have hsub : sLine B l ≤ ∑ y ∈ ptSet π, hval B y :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => mem_ptSet.mpr ((mem_ptSet.mp hx).trans hlπ)) (fun x _ _ => hnn x)
    rcases Nat.lt_or_ge (chosenIn B π) 2 with h | h
    · have hc : chosenIn B π = 1 := by omega
      have := plane_sum_ge B hS hq hnn hall hl hlB hs hπ3 hlπ hc
      rw [hc, hs]; push_cast; linarith
    · have : (2 : ℤ) ≤ chosenIn B π := by exact_mod_cast h
      have hq0 : (0 : ℤ) ≤ q := by positivity
      nlinarith
  have htot := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← sLine, hNc] at htot
  have hE : excess B = ∑ y, hval B y := rfl
  rw [hNc] at hsl
  rw [hE]
  nlinarith

end Plane

end MetschPlaneBlockers
