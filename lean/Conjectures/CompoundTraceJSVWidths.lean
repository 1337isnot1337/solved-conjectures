import Conjectures.CompoundTraceJSVSimulation

/-!
# Rational widths at a temperature update

The estimates need only linearly many additional bits per round.
The bounds hold on every tape, including one with no visits to a class.
-/

namespace CompoundTrace.RandomTape.JSV
open Finset

def Width (q : ℚ) (b : ℕ) := q.num.natAbs.size ≤ b ∧ q.den.size ≤ b

namespace Width

variable {p q : ℚ} {b c : ℕ}

theorem mono (h : Width p b) (e : b ≤ c) : Width p c := ⟨h.1.trans e,h.2.trans e⟩

theorem nat (a : ℕ) (h : a ≤ 2^b) : Width a (b+1) := by
  have e := (Nat.size_le_size h).trans_eq Nat.size_pow
  simpa [Width] using e

theorem zero : Width 0 1 := by unfold Width; decide
theorem one : Width 1 1 := by unfold Width; decide
theorem two : Width 2 2 := by unfold Width; decide

private theorem raw {a d : ℕ} (ha : a.size ≤ b) (hd : d.size ≤ c) :
    a*d < 2^(b+c) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp ha) (Nat.size_le.mp hd)

theorem mul (hp : Width p b) (hq : Width q c) : Width (p*q) (b+c) := by
  unfold Width
  rw [Rat.num_mul,Rat.den_mul,Nat.size_le,Nat.size_le]
  refine ⟨lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ?_,
    lt_of_le_of_lt (Nat.div_le_self _ _) (raw hp.2 hq.2)⟩
  rw [Int.natAbs_mul]
  exact raw hp.1 hq.1

theorem inv (hp : Width p b) : Width p⁻¹ b := by
  unfold Width
  rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_sign,Rat.den_inv]
  split
  · exact ⟨by simp,(Nat.size_le_size p.den_pos).trans hp.2⟩
  exact ⟨by simpa using hp.2,hp.1⟩

theorem div (hp : Width p b) (hq : Width q c) : Width (p/q) (b+c) := by
  rw [div_eq_mul_inv]
  exact hp.mul hq.inv

theorem add (hp : Width p b) (hq : Width q c) : Width (p+q) (b+c+1) := by
  unfold Width
  rw [Rat.num_add,Rat.den_add,Nat.size_le,Nat.size_le,pow_succ]
  refine ⟨lt_of_le_of_lt ((Int.natAbs_ediv_le_natAbs _ _).trans (Int.natAbs_add_le _ _)) ?_,
    lt_of_le_of_lt (Nat.div_le_self _ _) ?_⟩
  · simp only [Int.natAbs_mul,Int.natAbs_natCast]
    have a := raw hp.1 hq.2
    have d := raw hq.1 hp.2
    rw [add_comm c b] at d
    omega
  have := raw hp.2 hq.2
  omega

theorem sum {I : Type} (f : I → ℚ) (hf : ∀ i, Width (f i) b) (s : Finset I) :
    Width (∑ i ∈ s, f i) (1 + s.card*(b+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact ((hf i).add ih).mono (by omega)

end Width

def obsBits (n h : ℕ) := 2*n*h+4
def meanBits (n h N : ℕ) := 1+N*(obsBits n h+1)+(N+1)
def extraBits (n h N : ℕ) := 2+2*meanBits n h N

variable {n N h : ℕ} {M M' : Input n}

def Estimate.Fits (x : Estimate n) (b : ℕ) :=
  Width x.P b ∧ ∀ i v, Width (x.H i v) b

theorem observe_width (hu : ∀ i j, M i j ≤ 2^h) (hv : ∀ i j, M' i j ≤ 2^h)
    (i : Test n) (s : State n) : Width (observe M M' i s) (obsBits n h) := by
  have high : 1 ≤ obsBits n h := by unfold obsBits; omega
  rcases i with _|(_|⟨i,v⟩)
  · simp only [observe]
    split
    · exact Width.one.mono high
    exact Width.zero.mono high
  · simp only [observe]
    split
    · refine ((Width.nat _ (fullNat_le hv _)).div
        (Width.two.mul (Width.nat _ (fullNat_le hu _)))).mono ?_
      unfold obsBits
      rw [mul_assoc 2 n h]
      omega
    exact Width.zero.mono high
  simp only [observe]
  split
  · exact Width.one.mono high
  exact Width.zero.mono high

theorem empirical_width (hu : ∀ i j, M i j ≤ 2^h) (hv : ∀ i j, M' i j ≤ 2^h)
    (v : Fin N → State n) (i : Test n) : Width (empirical M M' v i) (meanBits n h N) := by
  have hw := Width.sum (fun j => observe M M' i (v j))
    (fun j => observe_width hu hv i (v j)) univ
  rw [card_univ,Fintype.card_fin] at hw
  exact hw.div (Width.nat N Nat.lt_two_pow_self.le)

theorem Estimate.Fits.advance {x : Estimate n} {b : ℕ} (hx : x.Fits b)
    (hu : ∀ i j, M i j ≤ 2^h) (hv : ∀ i j, M' i j ≤ 2^h) (v : Fin N → State n) :
    (x.advance M M' v).Fits (b+extraBits n h N) := by
  have w := empirical_width hu hv v
  constructor
  · exact (hx.1.mul ((Width.two.mul (w (some none))).div (w none))).mono
      (by unfold extraBits; omega)
  intro i u
  exact (((hx.2 i u).mul (w none)).div (w (some (some (i,u))))).mono
    (by unfold extraBits; omega)

def stateBits (n h t : ℕ) :=
  (n+1)^2 + 1 + t * extraBits n h (draws n (rounds n h))

theorem first_fits (n h : ℕ) : (first n).Fits (stateBits n h 0) := by
  have e : n.factorial ≤ 2^(n*(n+0)) := by
    have h0 := total_le (M:=unitInput n) (h:=0) (fun i j => le_rfl)
    rw [unit_total] at h0
    exact_mod_cast h0
  constructor
  · exact (Width.nat _ e).mono (by unfold stateBits; nlinarith)
  exact fun _ _ => (Width.nat _ Nat.lt_two_pow_self.le).mono (by unfold stateBits; nlinarith)

theorem run_fits (M : Input n) (h t : ℕ) (u : Fin t → Bits (batchBits n h)) :
    (Adaptive.run (stage M h) (first n) t u).Fits (stateBits n h t) := by
  induction t with
  | zero => exact first_fits n h
  | succ t ih =>
    rw [Adaptive.run,stage]
    have e : stateBits n h (t+1) = stateBits n h t + extraBits n h (draws n (rounds n h)) := by
      unfold stateBits; rw [Nat.succ_mul]; omega
    rw [e]
    exact (ih _).advance (atTime_le _ _ _) (atTime_le _ _ _) _

theorem simulate_fits (M : Input n) (h : ℕ) (u : Bits (tapeBits n h)) :
    (simulate M h u).Fits (stateBits n h (rounds n h)) :=
  run_fits _ _ _ _

end CompoundTrace.RandomTape.JSV
