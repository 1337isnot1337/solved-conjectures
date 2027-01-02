import Conjectures.MetschPlaneBlockers.Plane

/-!
# Lemma 1 of the note

Let `B` be a family of at most `F(q) - 1` lines of `PG(5,q)` such that every plane
contains a member.  Then there is a line `l ∉ B` such that `h_x ≥ -2` on `l` and
`s_l = 0`, or `h_x ≥ -1` on `l` and `s_l = 1`.
-/

namespace MetschPlaneBlockers

open Module

section Arith

variable {q E a T u : ℤ}

theorem arith_pos (hq : 2 ≤ q) (hE : E ≤ 2 * q ^ 4 + 2 * q ^ 3 + q ^ 2 - q - 2)
    (h : (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * 1 ≤ E) : False := by
  have hq0 : (0 : ℤ) ≤ q := by linarith
  have h5 : 2 * q ^ 4 ≤ q ^ 5 := by nlinarith [pow_nonneg hq0 4]
  have h4 : q ^ 3 ≤ q ^ 4 := by nlinarith [pow_nonneg hq0 3]
  nlinarith

theorem arith_d3 (hq : 2 ≤ q) (hE : E ≤ 2 * q ^ 4 + 2 * q ^ 3 + q ^ 2 - q - 2) (ha : a ≤ -3)
    (hT0 : 0 ≤ T) (hT : T ≤ E + (q ^ 4 - 1) * a - (q + 1) * a ^ 2) : False := by
  have hq4 : (16 : ℤ) ≤ q ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) hq 4; norm_num at this; linarith
  have hA1 : (q ^ 4 - 1) * a ≤ -3 * (q ^ 4 - 1) := by nlinarith
  have hA2 : (9 : ℤ) ≤ a ^ 2 := by nlinarith
  have hA3 : (q + 1) * 9 ≤ (q + 1) * a ^ 2 := by nlinarith
  have hpoly : 0 < q ^ 4 - 2 * q ^ 3 - q ^ 2 + 10 * q + 8 := by
    have ht : (0 : ℤ) ≤ q - 2 := by linarith
    have e : q ^ 4 - 2 * q ^ 3 - q ^ 2 + 10 * q + 8 = (q - 2) ^ 4 + 6 * (q - 2) ^ 3 +
        11 * (q - 2) ^ 2 + 14 * (q - 2) + 24 := by ring
    rw [e]; positivity
  nlinarith

theorem arith_d2 (hq : 2 ≤ q) (hE : E ≤ 2 * q ^ 4 + 2 * q ^ 3 + q ^ 2 - q - 2) (ha : a = -2)
    (hu : u = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 - (a + q ^ 2 + 1)) (hlow : 1 * u ≤ T)
    (hT : T ≤ E + (q ^ 4 - 1) * a - (q + 1) * a ^ 2) : False := by
  subst ha hu
  have hq0 : (0 : ℤ) ≤ q := by linarith
  have h4 : 2 * q ^ 3 ≤ q ^ 4 := by nlinarith [pow_nonneg hq0 3]
  have h3 : q ^ 2 ≤ q ^ 3 := by nlinarith [pow_nonneg hq0 2]
  nlinarith

theorem arith_d1 (hq : 2 ≤ q) (hE : E ≤ 2 * q ^ 4 + 2 * q ^ 3 + q ^ 2 - q - 2) (ha : a = -1)
    (hu : u = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 - (a + q ^ 2 + 1)) (hlow : 2 * u ≤ T)
    (hT : T ≤ E + (q ^ 4 - 1) * a - (q + 1) * a ^ 2) : False := by
  subst ha hu
  have hq0 : (0 : ℤ) ≤ q := by linarith
  have h4 : q ^ 2 ≤ q ^ 4 := by nlinarith [pow_nonneg hq0 2, pow_nonneg hq0 3]
  nlinarith

theorem arith_d0_two (hq : q = 2) (hE : E ≤ 2 * q ^ 4 + 2 * q ^ 3 + q ^ 2 - q - 2) (ha : a = 0)
    (hu : u = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 - (a + q ^ 2 + 1)) (hlow : 2 * u ≤ T)
    (hT : T ≤ E + (q ^ 4 - 1) * a - (q + 1) * a ^ 2) : False := by
  subst hq ha hu
  norm_num at hE hlow hT
  linarith

theorem arith_d0_three (hq : 3 ≤ q) (hE : E ≤ 2 * q ^ 4 + 2 * q ^ 3 + q ^ 2 - q - 2)
    (ha : a = 0) (hu : u = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 - (a + q ^ 2 + 1)) (hlow : 3 * u ≤ T)
    (hT : T ≤ E + (q ^ 4 - 1) * a - (q + 1) * a ^ 2) : False := by
  subst ha hu
  have hq0 : (0 : ℤ) ≤ q := by linarith
  nlinarith [pow_nonneg hq0 4, pow_nonneg hq0 3, pow_nonneg hq0 2]

theorem arith_plane (hq : 3 ≤ q) (hE : E ≤ 2 * q ^ 4 + 2 * q ^ 3 + q ^ 2 - q - 2)
    (h : 2 + 2 * q * (q ^ 3 + q ^ 2 + q - 1) ≤ E) : False := by
  nlinarith

end Arith

section Lemma1

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
  [FiniteDimensional K V]

variable (B : Finset (Submodule K V))

/-- The conclusion of Lemma 1 for a line `l`. -/
def Lemma1Line (l : Submodule K V) : Prop :=
  finrank K l = 2 ∧ l ∉ B ∧
    (((∀ x ∈ ptSet l, -2 ≤ hval B x) ∧ sLine B l = 0) ∨
      ((∀ x ∈ ptSet l, -1 ≤ hval B x) ∧ sLine B l = 1))

/-- **Lemma 1.** -/
theorem lemma1 (hV : finrank K V = 6) (hS : IsLineFamily B) (hB : BlocksPlanes B)
    (hcard : B.card + 1 ≤ metschF (Fintype.card K)) :
    ∃ l : Submodule K V, Lemma1Line B l := by
  classical
  by_contra hno
  have hfail : ∀ l : Submodule K V, finrank K l = 2 → l ∉ B →
      ¬ ((((∀ x ∈ ptSet l, -2 ≤ hval B x) ∧ sLine B l = 0) ∨
        ((∀ x ∈ ptSet l, -1 ≤ hval B x) ∧ sLine B l = 1))) :=
    fun l h1 h2 h3 => hno ⟨l, h1, h2, h3⟩
  have hEle := excess_le B hV hS hcard
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  set q : ℤ := (Fintype.card K : ℤ) with hqdef
  have hq2' : (2 : ℤ) ≤ q := by rw [hqdef]; exact_mod_cast hq2
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨x0, -, hmin⟩ := Finset.exists_min_image Finset.univ (hval B) Finset.univ_nonempty
  set a := hval B x0 with ha
  have hmin' : ∀ y, a ≤ hval B y := fun y => hmin y (Finset.mem_univ y)
  -- line excesses are at least `(q + 1) a`
  have hline : ∀ l : Submodule K V, finrank K l = 2 → (q + 1) * a ≤ sLine B l := by
    intro l hl
    have := Finset.card_nsmul_le_sum (ptSet l) (hval B) a (fun y _ => hmin' y)
    rw [card_ptSet_line hl, nsmul_eq_mul] at this
    push_cast at this
    exact this
  -- `a ≤ 0`
  have ha0 : a ≤ 0 := by
    by_contra h
    have h1 : (1 : ℤ) ≤ a := by omega
    have := Finset.card_nsmul_le_sum Finset.univ (hval B) 1 (fun y _ => h1.trans (hmin' y))
    rw [card_univ_points hV, nsmul_eq_mul] at this
    push_cast at this
    rw [← hqdef] at this
    exact arith_pos hq2' hEle this
  -- splitting the lines through `x0`
  have hsum := sum_sLine_point B hV x0
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun l => l ∈ B)] at hsum
  set C := (supersets x0.submodule ⊤ 1).filter (fun l => l ∈ B) with hC
  set U := (supersets x0.submodule ⊤ 1).filter (fun l => l ∉ B) with hU
  have hCcard : C.card = deg B x0 := by
    unfold deg
    congr 1
    ext m
    simp only [hC, Finset.mem_filter, mem_supersets]
    constructor
    · rintro ⟨⟨-, hx, -⟩, hm⟩; exact ⟨hm, hx⟩
    · rintro ⟨hm, hx⟩; exact ⟨⟨hS m hm, hx, le_top⟩, hm⟩
  have hdeg : (deg B x0 : ℤ) = a + q ^ 2 + 1 := by rw [ha, hval]; ring
  have hUcard : (U.card : ℤ) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 - (a + q ^ 2 + 1) := by
    have h := Finset.card_filter_add_card_filter_not (s := supersets x0.submodule ⊤ 1)
      (fun l => l ∈ B)
    rw [card_lines_through_point hV] at h
    have h' : (C.card : ℤ) + U.card = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
      rw [hqdef]; exact_mod_cast h
    rw [hCcard, hdeg] at h'
    linarith
  have hCsum : (deg B x0 : ℤ) * ((q + 1) * a) ≤ ∑ l ∈ C, sLine B l := by
    have := Finset.card_nsmul_le_sum C (sLine B) ((q + 1) * a) (fun l hl =>
      hline l (mem_supersets.mp (Finset.mem_filter.mp hl).1).1)
    rw [nsmul_eq_mul, hCcard] at this
    exact this
  -- every unchosen line has `s ≥ 0`
  have hUmem : ∀ l ∈ U, finrank K l = 2 ∧ l ∉ B := fun l hl =>
    ⟨(mem_supersets.mp (Finset.mem_filter.mp hl).1).1, (Finset.mem_filter.mp hl).2⟩
  have hnonneg : ∀ l : Submodule K V, finrank K l = 2 → l ∉ B → 0 ≤ sLine B l :=
    fun l hl hlB => sLine_nonneg B hV hS hB hl hlB
  set T := ∑ l ∈ U, sLine B l with hT
  have hTle : T ≤ excess B + (q ^ 4 - 1) * a - (q + 1) * a ^ 2 := by
    rw [hdeg] at hCsum
    have : ∑ l ∈ C, sLine B l + T = excess B + (q ^ 4 + q ^ 3 + q ^ 2 + q) * a := hsum
    nlinarith
  -- lower bounds for the unchosen lines
  have hlow : ∀ β : ℤ, (∀ l ∈ U, β ≤ sLine B l) → β * U.card ≤ T := by
    intro β hβ
    have := Finset.card_nsmul_le_sum U (sLine B) β hβ
    rw [nsmul_eq_mul] at this
    linarith
  rcases (show a ≤ -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 by omega) with h3 | h2 | h1 | h0
  · -- `δ ≥ 3`
    have := hlow 0 (fun l hl => hnonneg l (hUmem l hl).1 (hUmem l hl).2)
    simp only [zero_mul] at this
    exact arith_d3 hq2' hEle h3 this hTle
  · -- `δ = 2`
    have := hlow 1 (fun l hl => by
      obtain ⟨hl2, hlB⟩ := hUmem l hl
      have h0 := hnonneg l hl2 hlB
      by_contra hlt
      exact hfail l hl2 hlB (Or.inl ⟨fun x _ => h2 ▸ hmin' x, by omega⟩))
    exact arith_d2 hq2' hEle h2 hUcard this hTle
  · -- `δ = 1`
    have := hlow 2 (fun l hl => by
      obtain ⟨hl2, hlB⟩ := hUmem l hl
      have h0 := hnonneg l hl2 hlB
      by_contra hlt
      rcases (show sLine B l = 0 ∨ sLine B l = 1 by omega) with hs | hs
      · exact hfail l hl2 hlB (Or.inl ⟨fun x _ => by have := hmin' x; omega, hs⟩)
      · exact hfail l hl2 hlB (Or.inr ⟨fun x _ => h1 ▸ hmin' x, hs⟩))
    exact arith_d1 hq2' hEle h1 hUcard this hTle
  · -- `δ = 0`
    have hnn : ∀ y, 0 ≤ hval B y := fun y => h0 ▸ hmin' y
    have hall : ∀ k : Submodule K V, finrank K k = 2 → k ∉ B → 2 ≤ sLine B k := by
      intro k hk hkB
      have h0' := hnonneg k hk hkB
      by_contra hlt
      rcases (show sLine B k = 0 ∨ sLine B k = 1 by omega) with hs | hs
      · exact hfail k hk hkB (Or.inl ⟨fun x _ => by have := hnn x; omega, hs⟩)
      · exact hfail k hk hkB (Or.inr ⟨fun x _ => by have := hnn x; omega, hs⟩)
    have h2U := hlow 2 (fun l hl => hall l (hUmem l hl).1 (hUmem l hl).2)
    rcases (show Fintype.card K = 2 ∨ 3 ≤ Fintype.card K by omega) with hq | hq
    · have : q = 2 := by rw [hqdef, hq]; rfl
      exact arith_d0_two this hEle h0 hUcard h2U hTle
    · -- some unchosen line through `x0` has `s = 2`
      have hex : ∃ l ∈ U, sLine B l ≤ 2 := by
        by_contra hcon
        push Not at hcon
        have := hlow 3 (fun l hl => by have := hcon l hl; omega)
        exact arith_d0_three (by rw [hqdef]; exact_mod_cast hq) hEle h0 hUcard this hTle
      obtain ⟨l, hlU, hl2⟩ := hex
      obtain ⟨hlr, hlB⟩ := hUmem l hlU
      have hs : sLine B l = 2 := le_antisymm hl2 (hall l hlr hlB)
      exact arith_plane (by rw [hqdef]; exact_mod_cast hq) hEle
        (plane_argument B hV hS hB hq hnn hall hlr hlB hs)

end Lemma1

end MetschPlaneBlockers
