/-!
# Kernel checks of the sixteen explicit halves

The data and checks for Theorem 2 of `results/squco-chromatic-number/PROOF.md`; see
`Conjectures/SqucoChromaticNumber.lean`, which proves them sound. This file imports nothing, to
keep the memory use of the kernel computations small.

The point `(s : t)` over `ZMod q` is coded by the number `s q + t`, and a set of vectors by the
natural number whose binary digits mark these codes.
-/

set_option autoImplicit false

namespace SqucoChromaticNumber


/-- The code of a vector. -/
def idx (q : Nat) (a : Nat × Nat) : Nat := a.1 * q + a.2
/-- `g` on residues. -/
def gNat (q : Nat) (a : Nat × Nat) : Nat × Nat := ((a.1 + q - a.2) % q, (a.1 + a.2) % q)
/-- Scalar multiplication on residues. -/
def mulNat (q m : Nat) (a : Nat × Nat) : Nat × Nat := (m * a.1 % q, m * a.2 % q)
/-- All nonzero multiples of the listed vectors. -/
def multiples (q : Nat) (L : List (Nat × Nat)) : List (Nat × Nat) :=
  L.flatMap fun a => (List.range' 1 (q - 1)).map fun m => mulNat q m a
/-- The set of codes, as a bit mask. -/
def mask (q : Nat) (l : List (Nat × Nat)) : Nat := l.foldl (fun M a => M ||| 1 <<< idx q a) 0

/-- One step of `halfList`: treat the orbit of `(1, t)` if it is new. The state is the list of
points of the orbits seen so far, the number of those orbits, and the half chosen in them. -/
def halfStep (q number : Nat) (s : List (Nat × Nat) × Nat × List (Nat × Nat)) (t : Nat) :
    List (Nat × Nat) × Nat × List (Nat × Nat) :=
  bif s.1.any (fun p => p.2 == t * p.1 % q) then s else
    let p0 := (1, t); let p1 := gNat q p0; let p2 := gNat q p1; let p3 := gNat q p2
    (p0 :: p1 :: p2 :: p3 :: s.1, s.2.1 + 1,
      bif number.testBit s.2.1 then p1 :: p3 :: s.2.2 else p0 :: p2 :: s.2.2)

/-- Representatives of the half given by `number`: orbits are numbered by their
least element `t`, and
bit `i` of `number` says whether orbit `i` contributes `{t, g² t}` or `{g t, g³ t}`. -/
def halfList (q number : Nat) : List (Nat × Nat) :=
  ((List.range q).foldl (halfStep q number) ([], 0, [])).2.2

/-- Checks that the listed points form a half. -/
def checkHalf (q : Nat) (L : List (Nat × Nat)) (M : Nat) : Bool :=
  L.all (fun a => decide (a.1 < q) && decide (a.2 < q) && !(a.1 == 0 && a.2 == 0)) &&
  ((0, 1) :: (List.range q).map (fun t => (1, t))).all fun p =>
    (M.testBit (idx q (gNat q (gNat q p))) == M.testBit (idx q p)) &&
    (M.testBit (idx q (gNat q p)) != M.testBit (idx q p))

/-- Looks for a listed `a` such that `ι_Q a` is in the set and is not `a`, where `Q = (x, y, z)`. -/
def goodAt (q : Nat) (L : List (Nat × Nat)) (M x y z : Nat) : Bool :=
  L.any fun a =>
    let u := (y * a.1 + (q - x) * a.2) % q
    let v := (z * a.1 + (q - y) * a.2) % q
    M.testBit (u * q + v) && (a.1 * v % q != a.2 * u % q)

/-- `goodAt` for all `Q = (1, y, z)` off the conic with `lo ≤ y < lo + len`. -/
def checkRows (q : Nat) (L : List (Nat × Nat)) (M lo len : Nat) : Bool :=
  (List.range' lo len).all fun y => (List.range q).all fun z =>
    z == y * y % q || goodAt q L M 1 y z

/-- `goodAt` for all `Q = (0, 1, z)`. -/
def checkInf (q : Nat) (L : List (Nat × Nat)) (M : Nat) : Bool :=
  (List.range q).all fun z => goodAt q L M 0 1 z

/-- The first `n` rows of `checkRows` pass. -/
def RowsBelow (q : Nat) (L : List (Nat × Nat)) (M n : Nat) : Prop :=
  ∀ y < n, checkRows q L M y 1 = true

theorem rowsBelow_zero (q : Nat) (L : List (Nat × Nat)) (M : Nat) : RowsBelow q L M 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem RowsBelow.extend {q : Nat} {L : List (Nat × Nat)} {M n len : Nat} (h : RowsBelow q L M n)
    (h' : checkRows q L M n len = true) : RowsBelow q L M (n + len) := by
  intro y hy
  by_cases hn : y < n
  · exact h y hn
  rw [checkRows, List.all_eq_true] at h'
  simp only [checkRows, List.range'_one, List.all_cons, List.all_nil, Bool.and_true]
  exact h' y (by rw [List.mem_range'_1]; omega)

/-- The table of Section 4 of the written proof. -/
def halfNumber : Nat → Nat
  | 43 => 0x676
  | 47 => 0x4a0
  | 59 => 0x3d8
  | 67 => 0x13e66
  | 71 => 0x34ee6
  | 79 => 0x35c32
  | 83 => 0x1f42fe
  | 103 => 0x107739c
  | 107 => 0x634762
  | 127 => 0x65aec90a
  | 131 => 0xc09a8be4
  | 139 => 0x1487cee80
  | 151 => 0x5fa457684
  | 163 => 0x2ec4e0e14
  | 167 => 0x217fcaa1116
  | 179 => 0x1dd7fc326544
  | _ => 0

/-- The half listed for `q`. -/
def tableList (q : Nat) : List (Nat × Nat) := halfList q (halfNumber q)

/-- The bit mask of the half listed for `q`. -/
def tableMask (q : Nat) : Nat := mask q (multiples q (tableList q))

/-- All checks for the listed half of `q` pass. -/
def TableOK (q : Nat) : Prop :=
  checkHalf q (tableList q) (tableMask q) = true ∧ RowsBelow q (tableList q) (tableMask q) q ∧
    checkInf q (tableList q) (tableMask q) = true

/-! The kernel checks, run one at a time to bound the memory use. -/

section Tables

set_option Elab.async false

theorem half_43 : checkHalf 43 (tableList 43) (tableMask 43) = true := by
  decide +kernel

theorem rows_43_0 : checkRows 43 (tableList 43) (tableMask 43) 0 43 = true := by
  decide +kernel

theorem inf_43 : checkInf 43 (tableList 43) (tableMask 43) = true := by
  decide +kernel

theorem tableOK_43 : TableOK 43 :=
  ⟨half_43, (rowsBelow_zero _ _ _)
    |>.extend rows_43_0,
    inf_43⟩

theorem half_47 : checkHalf 47 (tableList 47) (tableMask 47) = true := by
  decide +kernel

theorem rows_47_0 : checkRows 47 (tableList 47) (tableMask 47) 0 47 = true := by
  decide +kernel

theorem inf_47 : checkInf 47 (tableList 47) (tableMask 47) = true := by
  decide +kernel

theorem tableOK_47 : TableOK 47 :=
  ⟨half_47, (rowsBelow_zero _ _ _)
    |>.extend rows_47_0,
    inf_47⟩

theorem half_59 : checkHalf 59 (tableList 59) (tableMask 59) = true := by
  decide +kernel

theorem rows_59_0 : checkRows 59 (tableList 59) (tableMask 59) 0 59 = true := by
  decide +kernel

theorem inf_59 : checkInf 59 (tableList 59) (tableMask 59) = true := by
  decide +kernel

theorem tableOK_59 : TableOK 59 :=
  ⟨half_59, (rowsBelow_zero _ _ _)
    |>.extend rows_59_0,
    inf_59⟩

theorem half_67 : checkHalf 67 (tableList 67) (tableMask 67) = true := by
  decide +kernel

theorem rows_67_0 : checkRows 67 (tableList 67) (tableMask 67) 0 53 = true := by
  decide +kernel

theorem rows_67_53 : checkRows 67 (tableList 67) (tableMask 67) 53 14 = true := by
  decide +kernel

theorem inf_67 : checkInf 67 (tableList 67) (tableMask 67) = true := by
  decide +kernel

theorem tableOK_67 : TableOK 67 :=
  ⟨half_67, (rowsBelow_zero _ _ _)
    |>.extend rows_67_0
    |>.extend rows_67_53,
    inf_67⟩

theorem half_71 : checkHalf 71 (tableList 71) (tableMask 71) = true := by
  decide +kernel

theorem rows_71_0 : checkRows 71 (tableList 71) (tableMask 71) 0 50 = true := by
  decide +kernel

theorem rows_71_50 : checkRows 71 (tableList 71) (tableMask 71) 50 21 = true := by
  decide +kernel

theorem inf_71 : checkInf 71 (tableList 71) (tableMask 71) = true := by
  decide +kernel

theorem tableOK_71 : TableOK 71 :=
  ⟨half_71, (rowsBelow_zero _ _ _)
    |>.extend rows_71_0
    |>.extend rows_71_50,
    inf_71⟩

theorem half_79 : checkHalf 79 (tableList 79) (tableMask 79) = true := by
  decide +kernel

theorem rows_79_0 : checkRows 79 (tableList 79) (tableMask 79) 0 45 = true := by
  decide +kernel

theorem rows_79_45 : checkRows 79 (tableList 79) (tableMask 79) 45 34 = true := by
  decide +kernel

theorem inf_79 : checkInf 79 (tableList 79) (tableMask 79) = true := by
  decide +kernel

theorem tableOK_79 : TableOK 79 :=
  ⟨half_79, (rowsBelow_zero _ _ _)
    |>.extend rows_79_0
    |>.extend rows_79_45,
    inf_79⟩

theorem half_83 : checkHalf 83 (tableList 83) (tableMask 83) = true := by
  decide +kernel

theorem rows_83_0 : checkRows 83 (tableList 83) (tableMask 83) 0 43 = true := by
  decide +kernel

theorem rows_83_43 : checkRows 83 (tableList 83) (tableMask 83) 43 40 = true := by
  decide +kernel

theorem inf_83 : checkInf 83 (tableList 83) (tableMask 83) = true := by
  decide +kernel

theorem tableOK_83 : TableOK 83 :=
  ⟨half_83, (rowsBelow_zero _ _ _)
    |>.extend rows_83_0
    |>.extend rows_83_43,
    inf_83⟩

theorem half_103 : checkHalf 103 (tableList 103) (tableMask 103) = true := by
  decide +kernel

theorem rows_103_0 : checkRows 103 (tableList 103) (tableMask 103) 0 34 = true := by
  decide +kernel

theorem rows_103_34 : checkRows 103 (tableList 103) (tableMask 103) 34 34 = true := by
  decide +kernel

theorem rows_103_68 : checkRows 103 (tableList 103) (tableMask 103) 68 34 = true := by
  decide +kernel

theorem rows_103_102 : checkRows 103 (tableList 103) (tableMask 103) 102 1 = true := by
  decide +kernel

theorem inf_103 : checkInf 103 (tableList 103) (tableMask 103) = true := by
  decide +kernel

theorem tableOK_103 : TableOK 103 :=
  ⟨half_103, (rowsBelow_zero _ _ _)
    |>.extend rows_103_0
    |>.extend rows_103_34
    |>.extend rows_103_68
    |>.extend rows_103_102,
    inf_103⟩

theorem half_107 : checkHalf 107 (tableList 107) (tableMask 107) = true := by
  decide +kernel

theorem rows_107_0 : checkRows 107 (tableList 107) (tableMask 107) 0 33 = true := by
  decide +kernel

theorem rows_107_33 : checkRows 107 (tableList 107) (tableMask 107) 33 33 = true := by
  decide +kernel

theorem rows_107_66 : checkRows 107 (tableList 107) (tableMask 107) 66 33 = true := by
  decide +kernel

theorem rows_107_99 : checkRows 107 (tableList 107) (tableMask 107) 99 8 = true := by
  decide +kernel

theorem inf_107 : checkInf 107 (tableList 107) (tableMask 107) = true := by
  decide +kernel

theorem tableOK_107 : TableOK 107 :=
  ⟨half_107, (rowsBelow_zero _ _ _)
    |>.extend rows_107_0
    |>.extend rows_107_33
    |>.extend rows_107_66
    |>.extend rows_107_99,
    inf_107⟩

theorem half_127 : checkHalf 127 (tableList 127) (tableMask 127) = true := by
  decide +kernel

theorem rows_127_0 : checkRows 127 (tableList 127) (tableMask 127) 0 28 = true := by
  decide +kernel

theorem rows_127_28 : checkRows 127 (tableList 127) (tableMask 127) 28 28 = true := by
  decide +kernel

theorem rows_127_56 : checkRows 127 (tableList 127) (tableMask 127) 56 28 = true := by
  decide +kernel

theorem rows_127_84 : checkRows 127 (tableList 127) (tableMask 127) 84 28 = true := by
  decide +kernel

theorem rows_127_112 : checkRows 127 (tableList 127) (tableMask 127) 112 15 = true := by
  decide +kernel

theorem inf_127 : checkInf 127 (tableList 127) (tableMask 127) = true := by
  decide +kernel

theorem tableOK_127 : TableOK 127 :=
  ⟨half_127, (rowsBelow_zero _ _ _)
    |>.extend rows_127_0
    |>.extend rows_127_28
    |>.extend rows_127_56
    |>.extend rows_127_84
    |>.extend rows_127_112,
    inf_127⟩

theorem half_131 : checkHalf 131 (tableList 131) (tableMask 131) = true := by
  decide +kernel

theorem rows_131_0 : checkRows 131 (tableList 131) (tableMask 131) 0 27 = true := by
  decide +kernel

theorem rows_131_27 : checkRows 131 (tableList 131) (tableMask 131) 27 27 = true := by
  decide +kernel

theorem rows_131_54 : checkRows 131 (tableList 131) (tableMask 131) 54 27 = true := by
  decide +kernel

theorem rows_131_81 : checkRows 131 (tableList 131) (tableMask 131) 81 27 = true := by
  decide +kernel

theorem rows_131_108 : checkRows 131 (tableList 131) (tableMask 131) 108 23 = true := by
  decide +kernel

theorem inf_131 : checkInf 131 (tableList 131) (tableMask 131) = true := by
  decide +kernel

theorem tableOK_131 : TableOK 131 :=
  ⟨half_131, (rowsBelow_zero _ _ _)
    |>.extend rows_131_0
    |>.extend rows_131_27
    |>.extend rows_131_54
    |>.extend rows_131_81
    |>.extend rows_131_108,
    inf_131⟩

theorem half_139 : checkHalf 139 (tableList 139) (tableMask 139) = true := by
  decide +kernel

theorem rows_139_0 : checkRows 139 (tableList 139) (tableMask 139) 0 25 = true := by
  decide +kernel

theorem rows_139_25 : checkRows 139 (tableList 139) (tableMask 139) 25 25 = true := by
  decide +kernel

theorem rows_139_50 : checkRows 139 (tableList 139) (tableMask 139) 50 25 = true := by
  decide +kernel

theorem rows_139_75 : checkRows 139 (tableList 139) (tableMask 139) 75 25 = true := by
  decide +kernel

theorem rows_139_100 : checkRows 139 (tableList 139) (tableMask 139) 100 25 = true := by
  decide +kernel

theorem rows_139_125 : checkRows 139 (tableList 139) (tableMask 139) 125 14 = true := by
  decide +kernel

theorem inf_139 : checkInf 139 (tableList 139) (tableMask 139) = true := by
  decide +kernel

theorem tableOK_139 : TableOK 139 :=
  ⟨half_139, (rowsBelow_zero _ _ _)
    |>.extend rows_139_0
    |>.extend rows_139_25
    |>.extend rows_139_50
    |>.extend rows_139_75
    |>.extend rows_139_100
    |>.extend rows_139_125,
    inf_139⟩

theorem half_151 : checkHalf 151 (tableList 151) (tableMask 151) = true := by
  decide +kernel

theorem rows_151_0 : checkRows 151 (tableList 151) (tableMask 151) 0 23 = true := by
  decide +kernel

theorem rows_151_23 : checkRows 151 (tableList 151) (tableMask 151) 23 23 = true := by
  decide +kernel

theorem rows_151_46 : checkRows 151 (tableList 151) (tableMask 151) 46 23 = true := by
  decide +kernel

theorem rows_151_69 : checkRows 151 (tableList 151) (tableMask 151) 69 23 = true := by
  decide +kernel

theorem rows_151_92 : checkRows 151 (tableList 151) (tableMask 151) 92 23 = true := by
  decide +kernel

theorem rows_151_115 : checkRows 151 (tableList 151) (tableMask 151) 115 23 = true := by
  decide +kernel

theorem rows_151_138 : checkRows 151 (tableList 151) (tableMask 151) 138 13 = true := by
  decide +kernel

theorem inf_151 : checkInf 151 (tableList 151) (tableMask 151) = true := by
  decide +kernel

theorem tableOK_151 : TableOK 151 :=
  ⟨half_151, (rowsBelow_zero _ _ _)
    |>.extend rows_151_0
    |>.extend rows_151_23
    |>.extend rows_151_46
    |>.extend rows_151_69
    |>.extend rows_151_92
    |>.extend rows_151_115
    |>.extend rows_151_138,
    inf_151⟩

theorem half_163 : checkHalf 163 (tableList 163) (tableMask 163) = true := by
  decide +kernel

theorem rows_163_0 : checkRows 163 (tableList 163) (tableMask 163) 0 22 = true := by
  decide +kernel

theorem rows_163_22 : checkRows 163 (tableList 163) (tableMask 163) 22 22 = true := by
  decide +kernel

theorem rows_163_44 : checkRows 163 (tableList 163) (tableMask 163) 44 22 = true := by
  decide +kernel

theorem rows_163_66 : checkRows 163 (tableList 163) (tableMask 163) 66 22 = true := by
  decide +kernel

theorem rows_163_88 : checkRows 163 (tableList 163) (tableMask 163) 88 22 = true := by
  decide +kernel

theorem rows_163_110 : checkRows 163 (tableList 163) (tableMask 163) 110 22 = true := by
  decide +kernel

theorem rows_163_132 : checkRows 163 (tableList 163) (tableMask 163) 132 22 = true := by
  decide +kernel

theorem rows_163_154 : checkRows 163 (tableList 163) (tableMask 163) 154 9 = true := by
  decide +kernel

theorem inf_163 : checkInf 163 (tableList 163) (tableMask 163) = true := by
  decide +kernel

theorem tableOK_163 : TableOK 163 :=
  ⟨half_163, (rowsBelow_zero _ _ _)
    |>.extend rows_163_0
    |>.extend rows_163_22
    |>.extend rows_163_44
    |>.extend rows_163_66
    |>.extend rows_163_88
    |>.extend rows_163_110
    |>.extend rows_163_132
    |>.extend rows_163_154,
    inf_163⟩

theorem half_167 : checkHalf 167 (tableList 167) (tableMask 167) = true := by
  decide +kernel

theorem rows_167_0 : checkRows 167 (tableList 167) (tableMask 167) 0 21 = true := by
  decide +kernel

theorem rows_167_21 : checkRows 167 (tableList 167) (tableMask 167) 21 21 = true := by
  decide +kernel

theorem rows_167_42 : checkRows 167 (tableList 167) (tableMask 167) 42 21 = true := by
  decide +kernel

theorem rows_167_63 : checkRows 167 (tableList 167) (tableMask 167) 63 21 = true := by
  decide +kernel

theorem rows_167_84 : checkRows 167 (tableList 167) (tableMask 167) 84 21 = true := by
  decide +kernel

theorem rows_167_105 : checkRows 167 (tableList 167) (tableMask 167) 105 21 = true := by
  decide +kernel

theorem rows_167_126 : checkRows 167 (tableList 167) (tableMask 167) 126 21 = true := by
  decide +kernel

theorem rows_167_147 : checkRows 167 (tableList 167) (tableMask 167) 147 20 = true := by
  decide +kernel

theorem inf_167 : checkInf 167 (tableList 167) (tableMask 167) = true := by
  decide +kernel

theorem tableOK_167 : TableOK 167 :=
  ⟨half_167, (rowsBelow_zero _ _ _)
    |>.extend rows_167_0
    |>.extend rows_167_21
    |>.extend rows_167_42
    |>.extend rows_167_63
    |>.extend rows_167_84
    |>.extend rows_167_105
    |>.extend rows_167_126
    |>.extend rows_167_147,
    inf_167⟩

theorem half_179 : checkHalf 179 (tableList 179) (tableMask 179) = true := by
  decide +kernel

theorem rows_179_0 : checkRows 179 (tableList 179) (tableMask 179) 0 20 = true := by
  decide +kernel

theorem rows_179_20 : checkRows 179 (tableList 179) (tableMask 179) 20 20 = true := by
  decide +kernel

theorem rows_179_40 : checkRows 179 (tableList 179) (tableMask 179) 40 20 = true := by
  decide +kernel

theorem rows_179_60 : checkRows 179 (tableList 179) (tableMask 179) 60 20 = true := by
  decide +kernel

theorem rows_179_80 : checkRows 179 (tableList 179) (tableMask 179) 80 20 = true := by
  decide +kernel

theorem rows_179_100 : checkRows 179 (tableList 179) (tableMask 179) 100 20 = true := by
  decide +kernel

theorem rows_179_120 : checkRows 179 (tableList 179) (tableMask 179) 120 20 = true := by
  decide +kernel

theorem rows_179_140 : checkRows 179 (tableList 179) (tableMask 179) 140 20 = true := by
  decide +kernel

theorem rows_179_160 : checkRows 179 (tableList 179) (tableMask 179) 160 19 = true := by
  decide +kernel

theorem inf_179 : checkInf 179 (tableList 179) (tableMask 179) = true := by
  decide +kernel

theorem tableOK_179 : TableOK 179 :=
  ⟨half_179, (rowsBelow_zero _ _ _)
    |>.extend rows_179_0
    |>.extend rows_179_20
    |>.extend rows_179_40
    |>.extend rows_179_60
    |>.extend rows_179_80
    |>.extend rows_179_100
    |>.extend rows_179_120
    |>.extend rows_179_140
    |>.extend rows_179_160,
    inf_179⟩

end Tables

end SqucoChromaticNumber
