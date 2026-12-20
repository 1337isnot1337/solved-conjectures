import Conjectures.UlamOddAlignHit

namespace Ulam.Odd.Align
open Finset Function PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {A R : System V} {S : Finset V}
    {e : Finset V} {d i : ℕ} {B : ℝ} {f : V → V}

def tally (A R : System V) (S : Finset V) (f : V → V) :=
  A.filter fun e => hit R S e f

def H (A R : System V) (S : Finset V) (f : V → V) := (tally A R S f).card

def available (A R : System V) (S : Finset V) (f : V → V) :=
  Duo.avoid A (Duo.supp (tally A R S f))

theorem available_half (a : Uniform d A) (bound : ∀ x, (degree A x:ℝ) ≤ B)
    (small : d*(i:ℝ)*B ≤ A.card/2) (h : H A R S f = i) :
    (A.card:ℝ)/2 ≤ (available A R S f).card := by
  let U := Duo.supp (tally A R S f)
  have c : U.card ≤ d*i := by
    rw [mul_comm,← h]
    exact Duo.support_bound (fun x m => a x (mem_filter.mp m).1)
  have t := Nat.cast_le (α:=ℝ) |>.mpr (Duo.avoid_loss A U)
  rw [Nat.cast_add,Nat.cast_sum] at t
  have g := sum_le_sum (s:=U) (fun x _ => bound x)
  rw [sum_const,nsmul_eq_mul] at g
  have k : (U.card:ℝ) * B ≤ A.card/2 := by
    by_cases pos : 0 ≤ B
    · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast c) pos) small
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge pos)).trans (by positivity)
  change (A.card:ℝ)/2 ≤ (Duo.avoid A U).card
  linarith only [t,g,k]

theorem switch_gain (a : Uniform d A) (hd : 0 < d) (m : e ∈ available A R S f)
    (h : H A R S f = i) (g : V → V) (hg : hit R S e g) :
    i+1 ≤ H A R S (mix e f g) ∧ e ∈ tally A R S (mix e f g) := by
  obtain ⟨he,sep⟩ := Duo.mem_avoid.mp m
  have new : e ∈ tally A R S (mix e f g) :=
    mem_filter.mpr ⟨he,(hit.read _ _ _ _ _ (fun x hx => by simp [mix,hx])).mpr hg⟩
  have out : e ∉ tally A R S f := by
    intro u
    obtain ⟨x,hx⟩ := card_pos.mp (hd.trans_eq (a _ he).symm)
    exact disjoint_left.mp sep hx (Duo.cover u hx)
  have sub : insert e (tally A R S f) ⊆ tally A R S (mix e f g) := by
    apply insert_subset new
    intro b hb
    refine mem_filter.mpr ⟨(mem_filter.mp hb).1,(hit.read R S b _ f ?_).mpr (mem_filter.mp hb).2⟩
    intro x hx
    have ne : x ∉ e := fun v => disjoint_left.mp sep v (Duo.cover hb hx)
    simp [mix,ne]
  have q := card_le_card sub
  rw [card_insert_of_notMem out] at q
  exact ⟨by rw [← h]; exact q,new⟩

end
end Ulam.Odd.Align
