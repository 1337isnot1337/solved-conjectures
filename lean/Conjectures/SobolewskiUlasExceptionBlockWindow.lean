module

public import Conjectures.SobolewskiUlasExceptionBlockDefs

@[expose] public section
namespace SobolewskiUlasException

/-- Equal gap blocks give equal offsets, and each offset dominates its index. -/
private theorem gap_window_offsets (a b q : ℕ)
    (he : ∀ i : ℕ, i < q → gapWord (q*a+i) = gapWord (q*b+i))
    (j : ℕ) (hj : j ≤ q) :
    gapStart a q + j ≤ nthException (q*a+j+1) ∧
    nthException (q*a+j+1) + gapStart b q =
      nthException (q*b+j+1) + gapStart a q := by
  induction j with
  | zero =>
    unfold gapStart
    exact ⟨le_rfl, Nat.add_comm _ _⟩
  | succ j ih =>
    obtain ⟨hlo, hoff⟩ := ih (by omega)
    have hg := he j (by omega)
    unfold gapWord at hg
    have hlt : nthException (q*a+j+1) < nthException (q*a+j+2) :=
      nthException_strictMono (Nat.lt_succ_self (q*a+j+1))
    change gapStart a q + (j+1) ≤ nthException (q*a+j+2) ∧
      nthException (q*a+j+2) + gapStart b q =
        nthException (q*b+j+2) + gapStart a q
    constructor <;> omega

/-- Transfer an exception at a bounded offset across equal gap blocks. -/
private theorem gap_window_mem (a b q : ℕ)
    (he : ∀ i : ℕ, i < q → gapWord (q*a+i) = gapWord (q*b+i))
    (i : ℕ) (hi : i ≤ q) (h : inScaled (gapStart a q+i)) :
    inScaled (gapStart b q+i) := by
  obtain ⟨n, _, hn⟩ := (inScaled_eq_enumeration _).mp h
  have hfirst : q*a+1 ≤ n := by
    apply nthException_strictMono.le_iff_le.mp
    rw [hn]
    exact Nat.le_add_right (gapStart a q) i
  have hlast : n ≤ q*a+q+1 := by
    apply nthException_strictMono.le_iff_le.mp
    rw [hn]
    exact le_trans (Nat.add_le_add_left hi (gapStart a q))
      (gap_window_offsets a b q he q le_rfl).1
  let j := n - (q*a+1)
  have hj : j ≤ q := by unfold j; omega
  have hn' : q*a+j+1 = n := by unfold j; omega
  have hoff := (gap_window_offsets a b q he j hj).2
  rw [hn', hn] at hoff
  apply (inScaled_eq_enumeration _).mpr
  exact ⟨q*b+j+1, Nat.succ_pos _, by omega⟩

/-- Equal blocks of `q` gaps give identical exception indicators through offset `q`. -/
theorem equal_gap_windows (a b q : ℕ)
    (he : ∀ i : ℕ, i < q → gapWord (q*a+i) = gapWord (q*b+i)) :
    ∀ i : ℕ, i ≤ q → (inScaled (gapStart a q+i) ↔ inScaled (gapStart b q+i)) := by
  intro i hi
  exact ⟨gap_window_mem a b q he i hi,
    gap_window_mem b a q (fun j hj => (he j hj).symm) i hi⟩

end SobolewskiUlasException
