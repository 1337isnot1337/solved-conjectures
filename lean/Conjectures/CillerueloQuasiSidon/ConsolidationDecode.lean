import Conjectures.CillerueloQuasiSidon.PackedLayout
import Conjectures.CillerueloQuasiSidon.StageTwoLeave
import Conjectures.CillerueloQuasiSidon.PackedTriples
import Mathlib.Tactic

/-!
# The lower positions at the boundary of a consolidation

`Stage.consolidation_dec`: the older stage `s` has six lower positions (label, plane, a position of
radix `1`, an option of radix `2 q`, two lines), label `i` carrying the option `o (i % k)` and the
lines of slopes `t₂ (i % k)`, `t₃ (i % k)`; the younger stage `u` has four, position `3` having the
radix `B` of the three old ones and label `j` carrying the option `o' (j % k)`. If every old triple
and every new option are decodable from their sum, then the sum of the lower values of two marks
determines both labels, the three old choices, the new choice and the sum of the plane points.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

set_option maxHeartbeats 2000000 in
/-- **The lower positions at the boundary of a consolidation.** See the module docstring. -/
theorem consolidation_dec (s u : Stage) (p n m k q q' R R' L₂ L₃ B : ℕ) [Fact p.Prime]
    [Fact q.Prime] [Fact L₂.Prime] [Fact L₃.Prime] (hp3 : 3 ≤ p) (hk : 0 < k)
    (hnm : n + m ≤ p) (lam : ZMod q) (hlam : lam ≠ 0) (lam' : ZMod q') (hRq : R ≤ q)
    (o o' t₂ t₃ : ℕ → ℕ) (hou : ∀ r < k, (o r : ZMod q) ≠ 0)
    (hdec : ∀ i < k, ∀ j < k, ∀ x < R', ∀ x' < R',
      ∀ b ∈ packTriple ((2 * q : ℕ) : ℤ) ((4 * L₂ ^ 2 : ℕ) : ℤ)
        ((range R).image fun x => (optDigit q lam (o i) x : ℤ))
        (lineSet L₂ ((t₂ i : ℕ) : ZMod L₂)) (lineSet L₃ ((t₃ i : ℕ) : ZMod L₃)),
      ∀ b' ∈ packTriple ((2 * q : ℕ) : ℤ) ((4 * L₂ ^ 2 : ℕ) : ℤ)
        ((range R).image fun x => (optDigit q lam (o i) x : ℤ))
        (lineSet L₂ ((t₂ i : ℕ) : ZMod L₂)) (lineSet L₃ ((t₃ i : ℕ) : ZMod L₃)),
      (optDigit q' lam' (o' j) x : ℤ) + b = optDigit q' lam' (o' j) x' + b' → x = x' ∧ b = b')
    (hB : B = 2 * q * (4 * L₂ ^ 2) * (4 * L₃ ^ 2))
    (sn : s.n = n) (un : u.n = m) (hPeq : u.P = s.P) (sT : s.T = 6) (uT : u.T = 4)
    (sjL : s.jL = 0) (sjA : s.jA = 1) (sjS : s.jS = 2) (ujL : u.jL = 0) (ujA : u.jA = 1)
    (ujS : u.jS = 2)
    (slab : ∀ i, s.labDig i = ptPack p (labelPt (((i : ℕ)) : ZMod p)))
    (ulab : ∀ i, u.labDig i = ptPack p (labelPt (((n + i : ℕ)) : ZMod p)))
    (srad0 : s.rad 0 = 4 * p ^ 2) (srad1 : s.rad 1 = 4 * s.P ^ 2) (srad2 : s.rad 2 = 1)
    (srad3 : s.rad 3 = 2 * q) (srad4 : s.rad 4 = 4 * L₂ ^ 2) (srad5 : s.rad 5 = 4 * L₃ ^ 2)
    (urad : ∀ j < 4, u.rad j = if j = 3 then B else secRad p s.P 2 1 j)
    (sb3 : s.b 3 = R) (sb4 : s.b 4 = L₂) (sb5 : s.b 5 = L₃)
    (ub : ∀ j, u.b j = if j = 3 then R' else 1)
    (sdg3 : ∀ i c, s.dg 3 i c = optDigit q lam (o (i % k)) c)
    (sdg4 : ∀ i c, s.dg 4 i c = Stage.lineDigit L₂ (t₂ (i % k)) c)
    (sdg5 : ∀ i c, s.dg 5 i c = Stage.lineDigit L₃ (t₃ (i % k)) c)
    (udg : ∀ i c, u.dg 3 i c = optDigit q' lam' (o' (i % k)) c)
    (μ μ' : s.Mk) (ν ν' : u.Mk) (hc : Crs s u μ ν) (hc' : Crs s u μ' ν')
    (hlow : s.lower μ + u.lower ν = s.lower μ' + u.lower ν') :
    μ.1.1 = μ'.1.1 ∧ ν.1.1 = ν'.1.1 ∧
      (μ.2.2.2.2 ⟨3, by omega⟩ = μ'.2.2.2.2 ⟨3, by omega⟩ ∧
        μ.2.2.2.2 ⟨4, by omega⟩ = μ'.2.2.2.2 ⟨4, by omega⟩ ∧
        μ.2.2.2.2 ⟨5, by omega⟩ = μ'.2.2.2.2 ⟨5, by omega⟩) ∧
      ν.2.2.2.2 ⟨3, by omega⟩ = ν'.2.2.2.2 ⟨3, by omega⟩ ∧
      s.pt μ + castPt hPeq (u.pt ν) = s.pt μ' + castPt hPeq (u.pt ν') := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hqpos := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hqpos.ne'⟩
  have : NeZero L₂ := ⟨(Fact.out : L₂.Prime).ne_zero⟩
  have : NeZero L₃ := ⟨(Fact.out : L₃.Prime).ne_zero⟩
  have : Fact s.P.Prime := ⟨s.hP⟩
  have : Fact u.P.Prime := ⟨u.hP⟩
  -- the lower positions as four positions
  set rr4 : ℕ → ℕ := fun j => if j = 3 then B else secRad p s.P 2 1 j with hrr4
  set V : s.Mk → ℕ := fun μ => s.digit μ 3 + s.rad 3 * s.digit μ 4 +
    s.rad 3 * s.rad 4 * s.digit μ 5 with hV
  set da : s.Mk → ℕ → ℕ := fun μ j => if j = 3 then V μ else s.digit μ j with hda
  have e0 : rr4 0 = 4 * p ^ 2 := by simp [hrr4, secRad]
  have e1 : rr4 1 = 4 * s.P ^ 2 := by simp [hrr4, secRad]
  have e2 : rr4 2 = 1 := by simp [hrr4, secRad]
  have e3 : rr4 3 = B := by simp [hrr4]
  have p4 : ∀ (M' u' : ℕ → ℕ), pack M' u' 4 = pack M' u' 3 + M' 0 * M' 1 * M' 2 * u' 3 := by
    intro M' u'
    show pack M' u' 3 + (∏ j ∈ range 3, M' j) * u' 3 = _
    simp [Finset.prod_range_succ]
  have lowa : ∀ μ : s.Mk, s.lower μ = pack rr4 (da μ) 4 := by
    intro μ
    rw [s.lower_triple sT, p4, pack_three, pack_three, e0, e1,
      show (∏ j ∈ range 3, s.rad j) = 4 * p ^ 2 * (4 * s.P ^ 2) * 1 by
        simp [Finset.prod_range_succ, srad0, srad1, srad2]]
    have d : ∀ j, j ≠ 3 → da μ j = s.digit μ j := fun j hj => by
      simp only [hda, ite_eq_right hj]
    have d3 : da μ 3 = V μ := by simp [hda]
    rw [d 0 (by norm_num), d 1 (by norm_num), d 2 (by norm_num), d3, srad0, srad1, e2]
  have lowb : ∀ ν : u.Mk, u.lower ν = pack rr4 (u.digit ν) 4 := by
    intro ν
    unfold Stage.lower
    rw [uT, p4, p4, pack_three, pack_three, urad 0 (by norm_num), urad 1 (by norm_num),
      urad 2 (by norm_num)]
  -- the digit sets
  have hd3 : ∀ μ : s.Mk, s.digit μ 3 = optDigit q lam (o (μ.1.1 % k))
      (μ.2.2.2.2 ⟨3, by omega⟩) := by
    intro μ
    rw [s.digit_other μ (by omega) (by omega) (by omega) (by omega), sdg3]
  have hd4 : ∀ μ : s.Mk, s.digit μ 4 = Stage.lineDigit L₂ (t₂ (μ.1.1 % k))
      (μ.2.2.2.2 ⟨4, by omega⟩) := by
    intro μ
    rw [s.digit_other μ (by omega) (by omega) (by omega) (by omega), sdg4]
  have hd5 : ∀ μ : s.Mk, s.digit μ 5 = Stage.lineDigit L₃ (t₃ (μ.1.1 % k))
      (μ.2.2.2.2 ⟨5, by omega⟩) := by
    intro μ
    rw [s.digit_other μ (by omega) (by omega) (by omega) (by omega), sdg5]
  have hb3 : ∀ ν : u.Mk, u.digit ν 3 = optDigit q' lam' (o' (ν.1.1 % k))
      (ν.2.2.2.2 ⟨3, by omega⟩) := by
    intro ν
    rw [u.digit_other ν (by omega) (by omega) (by omega) (by omega), udg]
  have ch : ∀ (μ : s.Mk), s.Valid μ → μ.2.2.2.2 ⟨3, by omega⟩ < R ∧
      μ.2.2.2.2 ⟨4, by omega⟩ < L₂ ∧ μ.2.2.2.2 ⟨5, by omega⟩ < L₃ := by
    rintro μ ⟨α, -, hμ⟩
    have q := (s.mem_marks.1 hμ).2.2.2.2.2
    have q3 := q ⟨3, by omega⟩
    have q4 := q ⟨4, by omega⟩
    have q5 := q ⟨5, by omega⟩
    rw [sb3] at q3
    rw [sb4] at q4
    rw [sb5] at q5
    exact ⟨q3, q4, q5⟩
  have chb : ∀ (ν : u.Mk), u.Valid ν → ν.2.2.2.2 ⟨3, by omega⟩ < R' := by
    rintro ν ⟨α, -, hν⟩
    have q := (u.mem_marks.1 hν).2.2.2.2.2 ⟨3, by omega⟩
    rw [ub, ite_eq_left rfl] at q
    exact q
  -- digit bounds in the four positions
  have bnda : ∀ (μ : s.Mk), s.Valid μ → ∀ j < 4, 2 * da μ j < rr4 j := by
    intro μ hμ j hj
    have h3 := s.digit_double_lt hμ 3 (by omega)
    have h4 := s.digit_double_lt hμ 4 (by omega)
    have h5 := s.digit_double_lt hμ 5 (by omega)
    rw [srad3] at h3
    rw [srad4] at h4
    rw [srad5] at h5
    by_cases hj3 : j = 3
    · subst hj3
      rw [e3]
      show 2 * (if 3 = 3 then V μ else s.digit μ 3) < B
      rw [ite_eq_left rfl]
      simp only [hV, srad3, srad4, hB]
      have a3 : s.digit μ 3 + 1 ≤ q := by omega
      have a4 : s.digit μ 4 + 1 ≤ 2 * L₂ ^ 2 := by omega
      have a5 : s.digit μ 5 + 1 ≤ 2 * L₃ ^ 2 := by omega
      have m4 := Nat.mul_le_mul_left (2 * q) a4
      have m5 := Nat.mul_le_mul_left (2 * q * (4 * L₂ ^ 2)) a5
      ring_nf at m4 m5 ⊢
      omega
    · have h := s.digit_double_lt hμ j (by omega)
      have ej : s.rad j = rr4 j := by
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rw [srad0, e0]
        · rw [srad1, e1]
        · rw [srad2, e2]
      show 2 * (if j = 3 then V μ else s.digit μ j) < rr4 j
      rw [ite_eq_right hj3, ← ej]
      exact h
  have bndb : ∀ (ν : u.Mk), u.Valid ν → ∀ j < 4, 2 * u.digit ν j < rr4 j := by
    intro ν hν j hj
    have h := u.digit_double_lt hν j (by omega)
    rwa [urad j hj] at h
  -- decoding of the lower positions
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hinjp : Set.InjOn (fun g : ℕ => (g : ZMod p)) (Set.Ico 0 n ∪ Set.Ico n (n + m)) := by
    have hlt : ∀ x ∈ Set.Ico 0 n ∪ Set.Ico n (n + m), x < p := by
      intro x hx
      rcases hx with hx | hx <;> simp only [Set.mem_Ico] at hx <;> omega
    intro x hx y hy hxy
    have := (ZMod.natCast_eq_natCast_iff' x y p).1 hxy
    rwa [Nat.mod_eq_of_lt (hlt x hx), Nat.mod_eq_of_lt (hlt y hy)] at this
  have hdisj : Disjoint (Set.Ico 0 n) (Set.Ico n (n + m)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ico] at h1 h2
    omega
  have hmodk : ∀ i, i % k < k := fun i => Nat.mod_lt _ hk
  have v1 := Stage.crs_valid hc
  have v2 := Stage.crs_valid hc'
  have lab : ∀ (μ : s.Mk) (ν : u.Mk), s.Valid μ → u.Valid ν → μ.1.1 < n ∧ ν.1.1 < m := by
    rintro μ ν ⟨α, -, h1⟩ ⟨β, -, h2⟩
    exact ⟨sn ▸ (s.mem_marks.1 h1).1, un ▸ (u.mem_marks.1 h2).1⟩
  have hi := (lab μ ν v1.1 v1.2).1
  have hj := (lab μ ν v1.1 v1.2).2
  have hi' := (lab μ' ν' v2.1 v2.2).1
  have hj' := (lab μ' ν' v2.1 v2.2).2
  have sm : ∀ (μ : s.Mk) (ν : u.Mk), s.Valid μ → u.Valid ν → ∀ j < 4,
      da μ j + u.digit ν j < rr4 j := by
    intro μ ν hμ hν j hj
    have h1 := bnda μ hμ j hj
    have h2 := bndb ν hν j hj
    omega
  have hd := pack_add_digits rr4 (da μ) (u.digit ν) (da μ') (u.digit ν') 4
    (sm μ ν v1.1 v1.2) (sm μ' ν' v2.1 v2.2)
    (by rw [← lowa, ← lowb, ← lowa, ← lowb]; exact hlow)
  -- position 0: the two labels
  have h0 := hd 0 (by norm_num)
  have a0 : ∀ μ : s.Mk, da μ 0 = ptPack p (labelPt ((μ.1.1 : ℕ) : ZMod p)) := by
    intro μ
    show (if 0 = 3 then V μ else s.digit μ 0) = _
    rw [ite_eq_right (by norm_num), ← sjL, s.digit_jL, slab]
  have b0 : ∀ ν : u.Mk, u.digit ν 0 = ptPack p (labelPt (((n + ν.1.1 : ℕ)) : ZMod p)) := by
    intro ν
    have := u.digit_jL ν
    rwa [ujL, ulab] at this
  rw [a0, b0, a0, b0] at h0
  have mem1 : ∀ i < n, i ∈ Set.Ico 0 n ∪ Set.Ico n (n + m) :=
    fun i hi => Or.inl (by simp only [Set.mem_Ico]; omega)
  have mem2 : ∀ j < m, n + j ∈ Set.Ico 0 n ∪ Set.Ico n (n + m) :=
    fun j hj => Or.inr (by simp only [Set.mem_Ico]; omega)
  have l0 := labelPt_decode h2p (fun g : ℕ => (g : ZMod p)) _ hinjp (mem1 _ hi) (mem2 _ hj)
    (mem1 _ hi') (mem2 _ hj') (ptPack_add_decode h0)
  obtain ⟨c1, c2⟩ := classes_of_unordered _ _ hdisj (by simp only [Set.mem_Ico]; omega)
    (by simp only [Set.mem_Ico]; omega) (by simp only [Set.mem_Ico]; omega)
    (by simp only [Set.mem_Ico]; omega) l0
  have hii : μ.1.1 = μ'.1.1 := c1
  have hjj : ν.1.1 = ν'.1.1 := by omega
  -- position 3: the old triple and the new option
  have h3 := hd 3 (by norm_num)
  have a3 : ∀ μ : s.Mk, da μ 3 = V μ := fun μ => by simp [hda]
  rw [a3, a3, hb3, hb3, ← hjj] at h3
  have mem : ∀ μ'' : s.Mk, s.Valid μ'' → μ''.1.1 = μ.1.1 → (V μ'' : ℤ) ∈
      packTriple ((2 * q : ℕ) : ℤ) ((4 * L₂ ^ 2 : ℕ) : ℤ)
        ((range R).image fun x => (optDigit q lam (o (μ.1.1 % k)) x : ℤ))
        (lineSet L₂ ((t₂ (μ.1.1 % k) : ℕ) : ZMod L₂))
        (lineSet L₃ ((t₃ (μ.1.1 % k) : ℕ) : ZMod L₃)) := by
    intro μ'' hv e
    have := triple_mem_packTriple q L₂ L₃ lam (o (μ.1.1 % k))
      (μ''.2.2.2.2 ⟨3, by omega⟩) R (ch μ'' hv).1 (t₂ (μ.1.1 % k))
      (μ''.2.2.2.2 ⟨4, by omega⟩) (t₃ (μ.1.1 % k)) (μ''.2.2.2.2 ⟨5, by omega⟩) (2 * q)
      (4 * L₂ ^ 2) (ch μ'' hv).2.1 (ch μ'' hv).2.2
    have eV : V μ'' = optDigit q lam (o (μ.1.1 % k)) (μ''.2.2.2.2 ⟨3, by omega⟩) +
        2 * q * Stage.lineDigit L₂ (t₂ (μ.1.1 % k)) (μ''.2.2.2.2 ⟨4, by omega⟩) +
        2 * q * (4 * L₂ ^ 2) *
          Stage.lineDigit L₃ (t₃ (μ.1.1 % k)) (μ''.2.2.2.2 ⟨5, by omega⟩) := by
      simp only [hV, hd3, hd4, hd5, srad3, srad4, e]
    rw [eV]
    exact this
  have key := hdec (μ.1.1 % k) (hmodk _) (ν.1.1 % k) (hmodk _)
    (ν.2.2.2.2 ⟨3, by omega⟩) (chb ν v1.2) (ν'.2.2.2.2 ⟨3, by omega⟩) (chb ν' v2.2)
    (V μ) (mem μ v1.1 rfl) (V μ') (mem μ' v2.1 hii.symm)
    (by
      have h3' : optDigit q' lam' (o' (ν.1.1 % k)) (ν.2.2.2.2 ⟨3, by omega⟩) + V μ =
          optDigit q' lam' (o' (ν.1.1 % k)) (ν'.2.2.2.2 ⟨3, by omega⟩) + V μ' := by
        omega
      exact_mod_cast h3')
  have hVV : V μ = V μ' := by exact_mod_cast key.2
  -- the triple splits into its digits
  set M3 : ℕ → ℕ := fun j => if j = 0 then 2 * q else if j = 1 then 4 * L₂ ^ 2 else 4 * L₃ ^ 2
    with hM3
  have pk : ∀ μ'' : s.Mk, pack M3 (fun j => s.digit μ'' (3 + j)) 3 = V μ'' := by
    intro μ''
    rw [pack_three]
    simp [hM3, hV, srad3, srad4]
  have lt3 : ∀ μ'' : s.Mk, s.Valid μ'' → ∀ j < 3, s.digit μ'' (3 + j) < M3 j := by
    intro μ'' hv j hj
    have h3 := s.digit_double_lt hv 3 (by omega)
    have h4 := s.digit_double_lt hv 4 (by omega)
    have h5 := s.digit_double_lt hv 5 (by omega)
    rw [srad3] at h3
    rw [srad4] at h4
    rw [srad5] at h5
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    · show s.digit μ'' 3 < 2 * q
      omega
    · show s.digit μ'' 4 < 4 * L₂ ^ 2
      omega
    · show s.digit μ'' 5 < 4 * L₃ ^ 2
      omega
  have dg := pack_inj M3 _ _ 3 (lt3 μ v1.1) (lt3 μ' v2.1) (by rw [pk, pk]; exact hVV)
  have g3 : s.digit μ 3 = s.digit μ' 3 := dg 0 (by norm_num)
  have g4 : s.digit μ 4 = s.digit μ' 4 := dg 1 (by norm_num)
  have g5 : s.digit μ 5 = s.digit μ' 5 := dg 2 (by norm_num)
  have hau : (o (μ.1.1 % k) : ZMod q) ≠ 0 := hou _ (hmodk _)
  rw [hd3, hd3, ← hii] at g3
  rw [hd4, hd4, ← hii] at g4
  rw [hd5, hd5, ← hii] at g5
  have c3 := optDigit_inj q hlam hau hRq (ch μ v1.1).1 (ch μ' v2.1).1 g3
  have c4 := Stage.lineDigit_inj (ch μ v1.1).2.1 (ch μ' v2.1).2.1 g4
  have c5 := Stage.lineDigit_inj (ch μ v1.1).2.2 (ch μ' v2.1).2.2 g5
  -- position 1: the sum of the plane points
  have h1 := hd 1 (by norm_num)
  have a1 : ∀ μ : s.Mk, da μ 1 = ptPack s.P (s.pt μ) := by
    intro μ
    show (if 1 = 3 then V μ else s.digit μ 1) = _
    rw [ite_eq_right (by norm_num), ← sjA, s.digit_jA]
  have b1 : ∀ ν : u.Mk, u.digit ν 1 = ptPack u.P (u.pt ν) := by
    intro ν
    have := u.digit_jA ν
    rwa [ujA] at this
  rw [a1, b1, a1, b1, ptPack_castPt hPeq (u.pt ν), ptPack_castPt hPeq (u.pt ν')] at h1
  exact ⟨hii, hjj, ⟨c3, c4, c5⟩, key.1, ptPack_add_decode h1⟩

end Stage

end CillerueloQuasiSidon
