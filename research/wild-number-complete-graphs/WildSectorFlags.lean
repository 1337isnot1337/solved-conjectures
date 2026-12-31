import WildColumnLayout

/-!
# Testing a schedule of triangular prisms

As in WildExchangeCuts, use one bit per cut. Here we orient the
cut away from the root. A nontrivial side has an index between
1 and 2047. We only need to encode cuts without a crossing edge.
-/

set_option exponentiation.threshold 4096

namespace WildExchange.Sectors
open Finset Cyclic WildFour

def width : ℕ := 2^2048 - 1

def panel : Option Block → ℕ
  | none => 0
  | some i =>
    let r := 2^(2^i.val)
    width/(r+1)*r

theorem width_bit (i : ℕ) : width.testBit i = decide (i < 2048) :=
  Nat.testBit_two_pow_sub_one 2048 i

private def names (j : Fin 2048) :=
  univ.filter fun i : Block => j.val.testBit i.val

private theorem onto : Function.Surjective names := by
  suffices Function.Bijective names from this.2
  apply (Fintype.bijective_iff_injective_and_card names).mpr
  refine ⟨?_,by simp [Block,Fintype.card_finset]⟩
  intro a b e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 11
  · have k : (⟨i,h⟩ : Block) ∈ names a ↔ (⟨i,h⟩ : Block) ∈ names b := by rw [e]
    apply Bool.eq_iff_iff.mpr
    simpa [names] using k
  have w : 2048 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 11 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (a.isLt.trans_le w),Nat.testBit_lt_two_pow (b.isLt.trans_le w)]

private theorem panel_bit (i : Block) (j : Fin 2048) :
    (panel (some i)).testBit j.val = j.val.testBit i.val := by
  have flip : ∀ k : Block, panel (some k) =
      (width ^^^ panel (some k)) <<< (2^k.val) := by decide +kernel
  suffices ∀ n < 2048, (panel (some i)).testBit n = n.testBit i.val from this _ j.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [flip i,Nat.testBit_shiftLeft]
    by_cases ge : n ≥ 2^i.val
    · have lt : n - 2^i.val < n := Nat.sub_lt
        (lt_of_lt_of_le (Nat.two_pow_pos _) ge) (Nat.two_pow_pos _)
      rw [decide_eq_true ge,Bool.true_and,Nat.testBit_xor,width_bit,
        decide_eq_true (lt_trans lt hn),Bool.true_xor,ih _ lt (lt_trans lt hn)]
      exact (Nat.testBit_two_pow_add_eq (n - 2^i.val) i.val).symm.trans
        (by rw [Nat.add_sub_of_le ge])
    rw [decide_eq_false ge,Bool.false_and,Nat.testBit_lt_two_pow (lt_of_not_ge ge)]

private theorem encode (U : Finset (Option Block)) (ne : U ≠ ∅) (out : none ∉ U) :
    ∃ j : Fin 2048, j.val ≠ 0 ∧
      ∀ i : Option Block, (panel i).testBit j.val = true ↔ i ∈ U := by
  obtain ⟨j,h⟩ := onto (univ.filter fun i => some i ∈ U)
  have p (i : Option Block) : (panel i).testBit j.val = true ↔ i ∈ U := by
    cases i with
    | none => simp [panel,out]
    | some k =>
      have e := Finset.ext_iff.mp h k
      simpa [names,panel_bit] using e
  refine ⟨j,?_,p⟩
  intro z
  apply ne
  apply eq_empty_iff_forall_notMem.mpr
  intro i
  cases i with
  | none => exact out
  | some i => rw [← p,panel_bit,z]; simp

def flags (P : Line) (x : Point) := panel ((P.symm x).map Prod.fst)

theorem witness {C : Type*} (F : Factorization Point C) (c : C) (P : Line)
    (h : Fails F P c) :
    ∃ j : Fin 2048, j.val ≠ 0 ∧
      ∀ x, (flags P x).testBit j.val = (flags P (F.mate c x)).testBit j.val := by
  obtain ⟨S,ne,nt,closed⟩ := h
  let f := fun x => (P.symm x).map Prod.fst
  have fwd (x) (hx : f x ∈ S) : f (F.mate c x) ∈ S := by
    simpa only [f,Equiv.apply_symm_apply] using closed (P.symm x) hx
  let U := if none ∈ S then Sᶜ else S
  have non : U ≠ ∅ := by
    unfold U
    split
    · simpa using nt
    exact ne.ne_empty
  have out : none ∉ U := by
    unfold U
    split
    · exact fun g => (mem_compl.mp g) ‹none ∈ S›
    exact ‹none ∉ S›
  obtain ⟨j,nj,r⟩ := encode U non out
  refine ⟨j,nj,fun x => Bool.eq_iff_iff.mpr ?_⟩
  have e : f x ∈ S ↔ f (F.mate c x) ∈ S :=
    ⟨fwd _,fun g => by simpa only [F.invol] using fwd _ g⟩
  change (panel (f x)).testBit _ = true ↔ (panel (f (F.mate c x))).testBit _ = true
  rw [r,r]
  unfold U
  split
  · simp only [mem_compl,e]
  exact e

end WildExchange.Sectors
