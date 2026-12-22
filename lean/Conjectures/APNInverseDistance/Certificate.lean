import Conjectures.APNInverseDistance.Model

/-! # Boolean certificate checkers for the small dimensions

`Data.certCheck` (dimensions five and nine) and `Data.gapCheck` (dimensions three and seven) are
Boolean functions of a concrete model.  If one of them evaluates to `true`, then for **every**
field `F` of characteristic two with `2^n` elements and every APN map `G ≠ I` on `F`,
`d(I, G) ≥ ℓ + 2`.
-/

set_option linter.unusedSectionVars false

namespace APNInverseDistance

open Finset

namespace Data

variable (D : Data)

/-- A concrete triple of `𝒯(1, g)`. -/
def okTriple (g : ℕ) : List ℕ → Bool
  | [a, b, c] => a < D.Q && b < D.Q && c < D.Q && a != b && a != c && b != c &&
      (a ^^^ b ^^^ c) == 1 && (D.cinv a ^^^ D.cinv b ^^^ D.cinv c) == g
  | _ => false

/-- The forced-pair obstruction of `PROOF.md`. -/
def okCert (Hl A B : List ℕ) : Bool :=
  A.all (fun z => z == 0 || Hl.all (fun h => !D.memC 1 h (D.cinv z) ||
    B.all (fun b => b != z && !D.memC 1 h (D.cmul (D.cinv z) b))))

/-- The row condition at `h`: above the gap, or at it and listed in `Hl`. -/
def rowCert (m : ℕ) (Hl : List ℕ) (h : ℕ) : Bool :=
  h == 1 || 3 * m < D.cnt 1 h || (D.cnt 1 h == 3 * m && Hl.contains h)

def rowsCert (m : ℕ) (Hl : List ℕ) : Bool := (List.range D.Q).all (D.rowCert m Hl)

def certCheck (m : ℕ) (Hl : List ℕ) (h0 : ℕ) (certs : List (ℕ × List ℕ × List ℕ)) : Bool :=
  D.valid && D.rowsCert m Hl && 3 * m < D.cnt 0 1 && h0 != 1 && h0 < D.Q &&
    D.cnt 1 h0 == 3 * m &&
    Hl.all (fun g => g < D.Q && g != 1 && certs.any (fun c => c.1 == g &&
      D.okTriple g c.2.1 && D.okTriple g c.2.2 && D.okCert Hl c.2.1 c.2.2))

def rowsGap (m : ℕ) : Bool := (List.range D.Q).all (fun h => h == 1 || 3 * m ≤ D.cnt 1 h)

def gapCheck (m v0 : ℕ) : Bool :=
  D.valid && D.rowsGap m && 3 * m ≤ D.cnt 0 1 && v0 != 0 && v0 < D.Q &&
    decide ((D.Q : ℤ) - 5 - 6 * ((m : ℤ) - 1) ≤ |D.klC v0|)

end Data

/-- A Boolean check over `range (c * k)` splits into `c` checks over blocks of length `k`
(used to keep each kernel evaluation within the memory limit). -/
theorem all_range_of_chunks (f : ℕ → Bool) (k c : ℕ)
    (h : ∀ i < c, (List.range' (i * k) k).all f = true) :
    (List.range (c * k)).all f = true := by
  simp only [List.all_eq_true, List.mem_range, List.mem_range'_1] at h ⊢
  intro x hx
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  refine h (x / k) ((Nat.div_lt_iff_lt_mul hk).mpr hx) x ⟨Nat.div_mul_le_self x k, ?_⟩
  exact Nat.lt_div_mul_add hk

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {D : Data}
  {φ : ℕ → F}

theorem IsModel.one_lt (hM : IsModel D φ) : 1 < D.Q := by have := hM.Qpos; omega

theorem IsModel.ne_one_iff (hM : IsModel D φ) {h : ℕ} (hh : h < D.Q) : φ h ≠ 1 ↔ h ≠ 1 := by
  constructor
  · rintro h1 rfl; exact h1 hM.one
  · intro h1 h2; exact h1 (hM.inj h 1 hh hM.one_lt (h2.trans hM.one.symm))

theorem IsModel.card_T_one (hM : IsModel D φ) (hgood : D.checkGood = true)
    (hcard : Fintype.card F = 2 ^ D.n) (hn : Odd D.n) {h : ℕ} (hh : h < D.Q) (h1 : h ≠ 1) :
    3 * (T 1 (φ h)).card = D.cnt 1 h := by
  have hoff : φ h ≠ (φ 1)⁻¹ := by
    rw [hM.one, inv_one]; exact (hM.ne_one_iff hh).mpr h1
  rw [← card_E hcard hn, ← hM.card_E_eq hgood hcard hn hM.one_lt hh hoff, hM.one]

theorem IsModel.card_T_zero (hM : IsModel D φ) (hgood : D.checkGood = true)
    (hcard : Fintype.card F = 2 ^ D.n) (hn : Odd D.n) :
    3 * (T (0 : F) 1).card = D.cnt 0 1 := by
  have hQ0 : 0 < D.Q := by have := hM.Qpos; omega
  have hoff : φ 1 ≠ (φ 0)⁻¹ := by rw [hM.one, hM.zero, inv_zero]; exact one_ne_zero
  rw [← card_E hcard hn, ← hM.card_E_eq hgood hcard hn hQ0 hM.one_lt hoff, hM.one, hM.zero]

theorem IsModel.okTriple_mem (hM : IsModel D φ) {g : ℕ} {A : List ℕ}
    (hA : D.okTriple g A = true) :
    ∃ a b c, A = [a, b, c] ∧ a < D.Q ∧ b < D.Q ∧ c < D.Q ∧
      ({φ a, φ b, φ c} : Finset F) ∈ T 1 (φ g) := by
  match A, hA with
  | [a, b, c], hA =>
    simp only [Data.okTriple, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      beq_iff_eq] at hA
    obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩, hsum⟩, hinv⟩ := hA
    refine ⟨a, b, c, rfl, ha, hb, hc, mem_T_iff.mpr ⟨φ a, φ b, φ c, ?_, ?_, ?_, rfl, ?_, ?_⟩⟩
    · exact fun e => hab (hM.inj a b ha hb e)
    · exact fun e => hac (hM.inj a c ha hc e)
    · exact fun e => hbc (hM.inj b c hb hc e)
    · rw [← hM.xor, ← hM.xor, hsum, hM.one]
    · rw [← hM.inv a ha, ← hM.inv b hb, ← hM.inv c hc, ← hM.xor, ← hM.xor, hinv]

/-- **Certificate theorem.** -/
theorem ell_add_two_le_of_certCheck {m : ℕ} {Hl : List ℕ} {h0 : ℕ}
    {certs : List (ℕ × List ℕ × List ℕ)} (hchk : D.certCheck m Hl h0 certs = true)
    (hcard : Fintype.card F = 2 ^ D.n) (hn : Odd D.n) {G : F → F} (hG : IsAPN G)
    (hne : G ≠ fun x => x⁻¹) :
    ell F D.n + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) := by
  simp only [Data.certCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq, List.all_eq_true, List.any_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hv, hrows⟩, hzero⟩, hh01⟩, hh0Q⟩, hh0⟩, hHl⟩ := hchk
  have hcard' : Fintype.card F = D.Q := hcard
  obtain ⟨φ, hM⟩ := exists_model D hcard' hv
  have hgood := (D.valid_spec hv).2.2.1
  have hQ0 : 0 < D.Q := by have := hM.Qpos; omega
  simp only [Data.rowsCert, Data.rowCert, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq,
    decide_eq_true_eq, Bool.and_eq_true, List.contains_iff_mem] at hrows
  set H : Finset F := (Hl.map φ).toFinset with hH
  refine ell_add_two_le_of_certificate (m := m) hcard hn ?_ ?_ ?_ H ?_ ?_ hG hne
  · intro h h1
    obtain ⟨hc, hc', rfl⟩ := hM.surj h
    have hc1 := (hM.ne_one_iff hc').mp h1
    have := hM.card_T_one hgood hcard hn hc' hc1
    rcases hrows hc hc' with (h | h) | ⟨h, -⟩
    · exact absurd h hc1
    · omega
    · omega
  · have := hM.card_T_zero hgood hcard hn; omega
  · refine ⟨φ h0, (hM.ne_one_iff hh0Q).mpr hh01, ?_⟩
    have := hM.card_T_one hgood hcard hn hh0Q hh01; omega
  · intro h h1 hm
    obtain ⟨hc, hc', rfl⟩ := hM.surj h
    have hc1 := (hM.ne_one_iff hc').mp h1
    have := hM.card_T_one hgood hcard hn hc' hc1
    rcases hrows hc hc' with (h | h) | ⟨-, h⟩
    · exact absurd h hc1
    · omega
    · rw [hH, List.mem_toFinset, List.mem_map]; exact ⟨hc, h, rfl⟩
  · intro g hg
    rw [hH, List.mem_toFinset, List.mem_map] at hg
    obtain ⟨gc, hgc, rfl⟩ := hg
    obtain ⟨⟨hgQ, hg1⟩, c, hcmem, ⟨⟨hcg, hA⟩, hB⟩, hcert⟩ := hHl gc hgc
    obtain ⟨a1, a2, a3, hAeq, ha1, ha2, ha3, hAT⟩ := hM.okTriple_mem hA
    obtain ⟨b1, b2, b3, hBeq, hb1, hb2, hb3, hBT⟩ := hM.okTriple_mem hB
    refine ⟨_, hAT, _, hBT, ?_⟩
    simp only [Data.okCert, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      Bool.and_eq_true, bne_iff_ne, ne_eq] at hcert
    intro z hz hz0 h hh hzE b hb
    -- decode `z`, `h`, `b`
    have hzA : ∃ zc ∈ c.2.1, zc < D.Q ∧ φ zc = z := by
      simp only [mem_insert, mem_singleton] at hz
      rw [hAeq]
      rcases hz with rfl | rfl | rfl
      · exact ⟨a1, by simp, ha1, rfl⟩
      · exact ⟨a2, by simp, ha2, rfl⟩
      · exact ⟨a3, by simp, ha3, rfl⟩
    have hbB : ∃ bc ∈ c.2.2, bc < D.Q ∧ φ bc = b := by
      simp only [mem_insert, mem_singleton] at hb
      rw [hBeq]
      rcases hb with rfl | rfl | rfl
      · exact ⟨b1, by simp, hb1, rfl⟩
      · exact ⟨b2, by simp, hb2, rfl⟩
      · exact ⟨b3, by simp, hb3, rfl⟩
    obtain ⟨zc, hzc, hzcQ, rfl⟩ := hzA
    obtain ⟨bc, hbc, hbcQ, rfl⟩ := hbB
    rw [hH, List.mem_toFinset, List.mem_map] at hh
    obtain ⟨hc, hhc, rfl⟩ := hh
    obtain ⟨hcQ, hc1⟩ := (hHl hc hhc).1
    have hzc0 : zc ≠ 0 := by rintro rfl; exact hz0 hM.zero
    have hoff : φ hc ≠ (φ 1)⁻¹ := by
      rw [hM.one, inv_one]; exact (hM.ne_one_iff hcQ).mpr hc1
    have hmem1 : D.memC 1 hc (D.cinv zc) = true := by
      rw [hM.memC_iff hgood hcard hn hM.one_lt hcQ (D.cinv_lt hQ0 zc) hoff, hM.inv zc hzcQ,
        hM.one]
      exact hzE
    rcases hcert zc hzc with h0 | h0
    · exact absurd h0 hzc0
    rcases h0 hc hhc with h1 | h1
    · rw [hmem1] at h1; exact absurd h1 (by decide)
    obtain ⟨hne', hnm⟩ := h1 bc hbc
    refine ⟨fun e => hne' (hM.inj bc zc hbcQ hzcQ e), ?_⟩
    intro hmem
    have : D.memC 1 hc (D.cmul (D.cinv zc) bc) = true := by
      rw [hM.memC_iff hgood hcard hn hM.one_lt hcQ (D.cmul_lt hQ0 _ _) hoff,
        hM.mul _ _ (D.cinv_lt hQ0 zc) hbcQ, hM.inv zc hzcQ, hM.one]
      exact hmem
    rw [this] at hnm; exact absurd hnm (by decide)

/-- **Gap theorem.** -/
theorem ell_add_two_le_of_gapCheck {m v0 : ℕ} (hchk : D.gapCheck m v0 = true)
    (hcard : Fintype.card F = 2 ^ D.n) (hn : Odd D.n) {G : F → F} (hG : IsAPN G)
    (hne : G ≠ fun x => x⁻¹) :
    ell F D.n + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) := by
  simp only [Data.gapCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hv, hrows⟩, hzero⟩, hv0⟩, hv0Q⟩, hkl⟩ := hchk
  have hcard' : Fintype.card F = D.Q := hcard
  obtain ⟨φ, hM⟩ := exists_model D hcard' hv
  have hgood := (D.valid_spec hv).2.2.1
  have hQ0 : 0 < D.Q := by have := hM.Qpos; omega
  simp only [Data.rowsGap, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hrows
  refine ell_add_two_le_of_gap (m := m) hcard hn ?_ ?_ ?_ hG hne
  · intro h h1
    obtain ⟨hc, hc', rfl⟩ := hM.surj h
    have hc1 := (hM.ne_one_iff hc').mp h1
    have := hM.card_T_one hgood hcard hn hc' hc1
    rcases hrows hc hc' with h | h
    · exact absurd h hc1
    · omega
  · have := hM.card_T_zero hgood hcard hn; omega
  · -- `ℓ < m` from one Kloosterman sum
    have hφv : φ v0 ≠ 0 := fun h => hv0 (hM.inj v0 0 hv0Q hQ0 (h.trans hM.zero.symm))
    have hK := abs_kloosterman_le (n := D.n) hφv
    rw [hM.kloosterman_eq hv0Q] at hK
    unfold ell
    rw [Int.ceil_lt_iff]
    have hQ : (Fintype.card F : ℤ) = D.Q := by exact_mod_cast hcard'
    have : (Fintype.card F : ℤ) - 5 - (Mmax F D.n : ℤ) ≤ 6 * ((m : ℤ) - 1) := by
      rw [hQ]; linarith
    have h' : ((Fintype.card F : ℚ) - 5 - Mmax F D.n) ≤ 6 * ((m : ℚ) - 1) := by
      exact_mod_cast this
    push_cast
    linarith

end APNInverseDistance
