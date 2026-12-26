import Conjectures.CillerueloQuasiSidon.ConsolidationDecode
import Mathlib.Tactic

/-!
# The lower positions at the consolidation of the last stage of a generation

`Stage.consolidation_dec_leave`: the older stage `s` has six lower positions, the three lowest of
radices `r₀, r₁, r₂` (a line over `𝔽_p`, a line of a plane over `𝔽_Q` and an option, in the
layout `optSwapRad`, or the same three digits in another order), the active plane at `3`, the
principal label point of `𝔽_L²` at `4` and a trivial position `5`. The younger stage `u` has four
lower positions: the consolidated position `0` of radix `r₀ r₁ r₂`, the plane at `1`, its label
point of `𝔽_L²` at `2` and a trivial position `3`.

If the packed old triple `V = d₀ + r₀ d₁ + r₀ r₁ d₂` of a label lies in a set `Bs (i % k)` (periodic
in the label) and every old triple and every new option are decodable from their sum, then equal
sums of the lower values of two retained pairs give the two labels, the three old digits, the new
choice and the sum of the plane points.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

set_option maxHeartbeats 4000000 in
/-- **The lower positions at the consolidation of the last stage.** See the module docstring. -/
theorem consolidation_dec_leave (s u : Stage) (L n m cs cn k q' R' r₀ r₁ r₂ : ℕ) [Fact L.Prime]
    [Fact q'.Prime] (hL3 : 3 ≤ L) (hk : 0 < k) (hcs : cs + n ≤ cn) (hcn : cn + m ≤ L)
    (lam' : ZMod q') (o' : ℕ → ℕ) (Bs : ℕ → Finset ℤ)
    (hdec : ∀ i < k, ∀ j < k, ∀ x < R', ∀ x' < R', ∀ b ∈ Bs i, ∀ b' ∈ Bs i,
      (optDigit q' lam' (o' j) x : ℤ) + b = optDigit q' lam' (o' j) x' + b' → x = x' ∧ b = b')
    (sn : s.n = n) (un : u.n = m) (hPeq : u.P = s.P) (sT : s.T = 6) (uT : u.T = 4)
    (sjL : s.jL = 4) (sjA : s.jA = 3) (_sjS : s.jS = 5) (ujL : u.jL = 2) (ujA : u.jA = 1)
    (ujS : u.jS = 3)
    (slab : ∀ i, s.labDig i = ptPack L (labelPt (((cs + i : ℕ)) : ZMod L)))
    (ulab : ∀ i, u.labDig i = ptPack L (labelPt (((cn + i : ℕ)) : ZMod L)))
    (srad0 : s.rad 0 = r₀) (srad1 : s.rad 1 = r₁) (srad2 : s.rad 2 = r₂)
    (srad3 : s.rad 3 = 4 * s.P ^ 2) (srad4 : s.rad 4 = 4 * L ^ 2) (srad5 : s.rad 5 = 1)
    (urad0 : u.rad 0 = r₀ * r₁ * r₂) (urad1 : u.rad 1 = 4 * s.P ^ 2) (urad2 : u.rad 2 = 4 * L ^ 2)
    (urad3 : u.rad 3 = 1)
    (hV : ∀ μ : s.Mk, s.Valid μ →
      ((s.digit μ 0 + r₀ * s.digit μ 1 + r₀ * r₁ * s.digit μ 2 : ℕ) : ℤ) ∈ Bs (μ.1.1 % k))
    (ub0 : ∀ ν : u.Mk, u.Valid ν → ν.2.2.2.2 ⟨0, by omega⟩ < R')
    (udg : ∀ i c, u.dg 0 i c = optDigit q' lam' (o' (i % k)) c)
    (μ μ' : s.Mk) (ν ν' : u.Mk) (hc : Crs s u μ ν) (hc' : Crs s u μ' ν')
    (hlow : s.lower μ + u.lower ν = s.lower μ' + u.lower ν') :
    μ.1.1 = μ'.1.1 ∧ ν.1.1 = ν'.1.1 ∧
      (s.digit μ 0 = s.digit μ' 0 ∧ s.digit μ 1 = s.digit μ' 1 ∧ s.digit μ 2 = s.digit μ' 2) ∧
      ν.2.2.2.2 ⟨0, by omega⟩ = ν'.2.2.2.2 ⟨0, by omega⟩ ∧
      s.pt μ + castPt hPeq (u.pt ν) = s.pt μ' + castPt hPeq (u.pt ν') := by
  classical
  have : Fact s.P.Prime := ⟨s.hP⟩
  have : Fact u.P.Prime := ⟨u.hP⟩
  have : NeZero L := ⟨(Fact.out : L.Prime).ne_zero⟩
  set B : ℕ := r₀ * r₁ * r₂ with hB
  set rr4 : ℕ → ℕ := fun j => if j = 0 then B else if j = 1 then 4 * s.P ^ 2
    else if j = 2 then 4 * L ^ 2 else 1 with hrr4
  set da : s.Mk → ℕ → ℕ := fun μ j => if j = 0 then s.digit μ 0 + r₀ * s.digit μ 1 +
    r₀ * r₁ * s.digit μ 2 else s.digit μ (j + 2) with hda
  have lowa : ∀ μ : s.Mk, s.lower μ = pack rr4 (da μ) 4 := by
    intro μ
    unfold Stage.lower
    rw [sT]
    simp only [pack, Finset.prod_range_succ, Finset.prod_range_zero, srad0, srad1, srad2, srad3,
      srad4, hrr4, hda, hB]
    simp
  have lowb : ∀ ν : u.Mk, u.lower ν = pack rr4 (u.digit ν) 4 := by
    intro ν
    unfold Stage.lower
    rw [uT]
    simp only [pack, Finset.prod_range_succ, Finset.prod_range_zero, urad0, urad1, urad2,
      hrr4, hB]
    simp
  have v1 := Stage.crs_valid hc
  have v2 := Stage.crs_valid hc'
  have bnda : ∀ (μ : s.Mk), s.Valid μ → ∀ j < 4, 2 * da μ j < rr4 j := by
    intro μ hμ j hj
    have h0 := s.digit_double_lt hμ 0 (by omega)
    have h1 := s.digit_double_lt hμ 1 (by omega)
    have h2 := s.digit_double_lt hμ 2 (by omega)
    have h3 := s.digit_double_lt hμ 3 (by omega)
    have h4 := s.digit_double_lt hμ 4 (by omega)
    have h5 := s.digit_double_lt hμ 5 (by omega)
    rw [srad0] at h0
    rw [srad1] at h1
    rw [srad2] at h2
    rw [srad3] at h3
    rw [srad4] at h4
    rw [srad5] at h5
    interval_cases j
    · show 2 * (s.digit μ 0 + r₀ * s.digit μ 1 + r₀ * r₁ * s.digit μ 2) < B
      have a1 : 2 * s.digit μ 1 + 1 ≤ r₁ := by omega
      have a2 : 2 * s.digit μ 2 + 1 ≤ r₂ := by omega
      have m1 := Nat.mul_le_mul_left r₀ a1
      have m2 := Nat.mul_le_mul_left (r₀ * r₁) a2
      simp only [hB]
      nlinarith
    · show 2 * s.digit μ 3 < 4 * s.P ^ 2
      exact h3
    · show 2 * s.digit μ 4 < 4 * L ^ 2
      exact h4
    · show 2 * s.digit μ 5 < 1
      exact h5
  have bndb : ∀ (ν : u.Mk), u.Valid ν → ∀ j < 4, 2 * u.digit ν j < rr4 j := by
    intro ν hν j hj
    have h := u.digit_double_lt hν j (by omega)
    interval_cases j
    · rw [urad0] at h; exact h
    · rw [urad1] at h; exact h
    · rw [urad2] at h; exact h
    · rw [urad3] at h; exact h
  have sm : ∀ (μ : s.Mk) (ν : u.Mk), s.Valid μ → u.Valid ν → ∀ j < 4,
      da μ j + u.digit ν j < rr4 j := by
    intro μ ν hμ hν j hj
    have h1 := bnda μ hμ j hj
    have h2 := bndb ν hν j hj
    omega
  have hd := pack_add_digits rr4 (da μ) (u.digit ν) (da μ') (u.digit ν') 4
    (sm μ ν v1.1 v1.2) (sm μ' ν' v2.1 v2.2)
    (by rw [← lowa, ← lowb, ← lowa, ← lowb]; exact hlow)
  have lab : ∀ (μ : s.Mk) (ν : u.Mk), s.Valid μ → u.Valid ν → μ.1.1 < n ∧ ν.1.1 < m := by
    rintro μ ν ⟨α, -, h1⟩ ⟨β, -, h2⟩
    exact ⟨sn ▸ (s.mem_marks.1 h1).1, un ▸ (u.mem_marks.1 h2).1⟩
  have hi := (lab μ ν v1.1 v1.2).1
  have hj := (lab μ ν v1.1 v1.2).2
  have hi' := (lab μ' ν' v2.1 v2.2).1
  have hj' := (lab μ' ν' v2.1 v2.2).2
  -- the labels: position 2 of the consolidated layout
  have h2p : (2 : ZMod L) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod L) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hinjL : Set.InjOn (fun g : ℕ => (g : ZMod L)) (Set.Ico cs (cs + n) ∪ Set.Ico cn (cn + m)) := by
    have hlt : ∀ x ∈ Set.Ico cs (cs + n) ∪ Set.Ico cn (cn + m), x < L := by
      intro x hx
      rcases hx with hx | hx <;> simp only [Set.mem_Ico] at hx <;> omega
    intro x hx y hy hxy
    have := (ZMod.natCast_eq_natCast_iff' x y L).1 hxy
    rwa [Nat.mod_eq_of_lt (hlt x hx), Nat.mod_eq_of_lt (hlt y hy)] at this
  have hdisj : Disjoint (Set.Ico cs (cs + n)) (Set.Ico cn (cn + m)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ico] at h1 h2
    omega
  have h2' := hd 2 (by norm_num)
  have a2 : ∀ μ : s.Mk, da μ 2 = ptPack L (labelPt (((cs + μ.1.1 : ℕ)) : ZMod L)) := by
    intro μ
    show s.digit μ (2 + 2) = _
    rw [show (2 + 2 : ℕ) = s.jL by omega, s.digit_jL, slab]
  have b2 : ∀ ν : u.Mk, u.digit ν 2 = ptPack L (labelPt (((cn + ν.1.1 : ℕ)) : ZMod L)) := by
    intro ν
    have := u.digit_jL ν
    rwa [ujL, ulab] at this
  rw [a2, b2, a2, b2] at h2'
  have mem1 : ∀ i < n, cs + i ∈ Set.Ico cs (cs + n) ∪ Set.Ico cn (cn + m) :=
    fun i hi => Or.inl (by simp only [Set.mem_Ico]; omega)
  have mem2 : ∀ j < m, cn + j ∈ Set.Ico cs (cs + n) ∪ Set.Ico cn (cn + m) :=
    fun j hj => Or.inr (by simp only [Set.mem_Ico]; omega)
  have l0 := labelPt_decode h2p (fun g : ℕ => (g : ZMod L)) _ hinjL (mem1 _ hi) (mem2 _ hj)
    (mem1 _ hi') (mem2 _ hj') (ptPack_add_decode h2')
  obtain ⟨c1, c2⟩ := classes_of_unordered _ _ hdisj (by simp only [Set.mem_Ico]; omega)
    (by simp only [Set.mem_Ico]; omega) (by simp only [Set.mem_Ico]; omega)
    (by simp only [Set.mem_Ico]; omega) l0
  have hii : μ.1.1 = μ'.1.1 := by omega
  have hjj : ν.1.1 = ν'.1.1 := by omega
  -- position 0: the old triple and the new option
  have h0 := hd 0 (by norm_num)
  have a0 : ∀ μ : s.Mk, da μ 0 = s.digit μ 0 + r₀ * s.digit μ 1 + r₀ * r₁ * s.digit μ 2 := by
    intro μ; simp [hda]
  have b0 : ∀ ν : u.Mk, u.digit ν 0 = optDigit q' lam' (o' (ν.1.1 % k)) (ν.2.2.2.2 ⟨0, by omega⟩) := by
    intro ν
    rw [u.digit_other ν (by omega) (by omega) (by omega) (by omega), udg]
  rw [a0, a0, b0, b0, ← hjj] at h0
  have hmodk : ∀ i, i % k < k := fun i => Nat.mod_lt _ hk
  have key := hdec (μ.1.1 % k) (hmodk _) (ν.1.1 % k) (hmodk _)
    (ν.2.2.2.2 ⟨0, by omega⟩) (ub0 ν v1.2) (ν'.2.2.2.2 ⟨0, by omega⟩) (ub0 ν' v2.2)
    _ (hV μ v1.1) _ (by rw [hii]; exact hV μ' v2.1)
    (by
      have h3' : optDigit q' lam' (o' (ν.1.1 % k)) (ν.2.2.2.2 ⟨0, by omega⟩) +
          (s.digit μ 0 + r₀ * s.digit μ 1 + r₀ * r₁ * s.digit μ 2) =
          optDigit q' lam' (o' (ν.1.1 % k)) (ν'.2.2.2.2 ⟨0, by omega⟩) +
          (s.digit μ' 0 + r₀ * s.digit μ' 1 + r₀ * r₁ * s.digit μ' 2) := by omega
      exact_mod_cast h3')
  have hVV : s.digit μ 0 + r₀ * s.digit μ 1 + r₀ * r₁ * s.digit μ 2 =
      s.digit μ' 0 + r₀ * s.digit μ' 1 + r₀ * r₁ * s.digit μ' 2 := by exact_mod_cast key.2
  -- the triple splits into its digits
  set M3 : ℕ → ℕ := fun j => if j = 0 then r₀ else if j = 1 then r₁ else r₂ with hM3
  have pk : ∀ μ'' : s.Mk, pack M3 (fun j => s.digit μ'' j) 3 =
      s.digit μ'' 0 + r₀ * s.digit μ'' 1 + r₀ * r₁ * s.digit μ'' 2 := by
    intro μ''
    rw [pack_three]
    simp [hM3]
  have lt3 : ∀ μ'' : s.Mk, s.Valid μ'' → ∀ j < 3, s.digit μ'' j < M3 j := by
    intro μ'' hv j hj
    have h0 := s.digit_double_lt hv 0 (by omega)
    have h1 := s.digit_double_lt hv 1 (by omega)
    have h2 := s.digit_double_lt hv 2 (by omega)
    rw [srad0] at h0
    rw [srad1] at h1
    rw [srad2] at h2
    interval_cases j
    · show s.digit μ'' 0 < r₀
      omega
    · show s.digit μ'' 1 < r₁
      omega
    · show s.digit μ'' 2 < r₂
      omega
  have dg := pack_inj M3 _ _ 3 (lt3 μ v1.1) (lt3 μ' v2.1) (by rw [pk, pk]; exact hVV)
  -- position 1: the sum of the plane points
  have h1 := hd 1 (by norm_num)
  have a1 : ∀ μ : s.Mk, da μ 1 = ptPack s.P (s.pt μ) := by
    intro μ
    show s.digit μ (1 + 2) = _
    rw [show (1 + 2 : ℕ) = s.jA by omega, s.digit_jA]
  have b1 : ∀ ν : u.Mk, u.digit ν 1 = ptPack u.P (u.pt ν) := by
    intro ν
    have := u.digit_jA ν
    rwa [ujA] at this
  rw [a1, b1, a1, b1, ptPack_castPt hPeq (u.pt ν), ptPack_castPt hPeq (u.pt ν')] at h1
  exact ⟨hii, hjj, ⟨dg 0 (by norm_num), dg 1 (by norm_num), dg 2 (by norm_num)⟩, key.1,
    ptPack_add_decode h1⟩

end Stage

end CillerueloQuasiSidon
