import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The 15-move planar game, its nonperiodic ray and nonsemilinearity

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of CentralParity.lean, CompactBoard.lean, CompactGates.lean, CompactRay.lean, RaySemilinear.lean, PlaneGeometry.lean to Lean 4.35.
-/

namespace NHLocal

namespace AperiodicGame

/-- Binary doubling for Pascal's triangle, directly from the Pascal identity. -/
private theorem double_row (n k : ℕ) :
    (2*n).choose (2*k)%2 = n.choose k%2 ∧ (2*n).choose (2*k+1)%2 = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 0 < 2*(k+1) by omega), Nat.choose]
  | succ n ih =>
    rcases k with _|k
    · simp [Nat.choose_one_right]
    · have a := ih k
      have b := ih (k+1)
      rw [show 2*(k+1)=2*k+1+1 by omega] at b ⊢
      rw [show 2*(n+1)=2*n+1+1 by omega]
      simp only [Nat.choose_succ_succ,Nat.succ_eq_add_one] at *
      simp only [show 2*k+2=2*k+1+1 by omega] at *
      omega

private theorem odd_row (n k : ℕ) :
    (2*n+1).choose (2*k)%2=n.choose k%2 ∧ (2*n+1).choose (2*k+1)%2=n.choose k%2 := by
  have h := double_row n k
  constructor
  · cases k with
    | zero => simp
    | succ k =>
      have o := (double_row n k).2
      rw [show 2*(k+1)=2*k+1+1 by omega, Nat.choose_succ_succ]
      rw [show 2*(k+1)=2*k+1+1 by omega] at h
      simp only [Nat.succ_eq_add_one] at *
      omega
  · rw [Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one] at *
    omega

private theorem even_center (n : ℕ) (hn : 0<n) : (2*n).choose n%2=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [show 2*(j+1)=(2*j+1)+1 by omega,Nat.choose_succ_succ]
  have h := Nat.choose_symm (n := 2*j+1) (k := j) (by omega)
  rw [show 2*j+1-j=j+1 by omega] at h
  simp only [Nat.succ_eq_add_one] at *
  omega

theorem central_parity (i : ℕ) (hi : 0<i) :
    (2*i-1).choose i % 2 = 1 ↔ ∃ t : ℕ, i=2^t := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h1 : i=1
    · subst i; exact ⟨fun _ => ⟨0,rfl⟩,fun _ => by decide⟩
    let m := i/2
    have hm : 0<m := by dsimp [m]; omega
    by_cases he : i%2=0
    · have ie : i=2*m := by dsimp [m]; omega
      have h0 := (odd_row (2*m-1) m).1
      rw [show 2*(2*m-1)+1=2*i-1 by omega, ← ie] at h0
      rw [h0, show i-1=2*m-1 by omega, ih m (by omega) hm]
      constructor
      · rintro ⟨t,ht⟩
        exact ⟨t+1, by rw [pow_succ,← ht]; omega⟩
      · rintro ⟨t,ht⟩
        cases t with
        | zero => exact False.elim (h1 (by simpa only [pow_zero] using ht))
        | succ t => exact ⟨t,by rw [pow_succ] at ht; omega⟩
    · have ie : i=2*m+1 := by dsimp [m]; omega
      have h0 := (odd_row (2*m) m).2
      rw [show 2*(2*m)+1 = 2*i-1 by omega, ← ie] at h0
      rw [h0,even_center m hm]
      constructor
      · intro q; omega
      · rintro ⟨t,ht⟩
        cases t with
        | zero => exact False.elim (h1 (by simpa only [pow_zero] using ht))
        | succ t => rw [pow_succ] at ht; omega

theorem powers_not_periodic :
    ¬ ∃ N T : ℕ, 0<T ∧ ∀ i ≥ N, (∃ j : ℕ, i=2^j) ↔ ∃ j : ℕ, i+T=2^j := by
  rintro ⟨N,T,hT,h⟩
  let k := N+T
  have hk : k < 2^k := Nat.lt_two_pow_self
  obtain ⟨j,hj⟩ := (h (2^k) (by dsimp [k] at *; omega)).1 ⟨k,rfl⟩
  by_cases hle : j≤k
  · have he : (2:ℕ)^j ≤ 2^k := Nat.pow_le_pow_right (by decide) hle
    omega
  · have he : (2:ℕ)^(k+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at he
    dsimp [k] at *
    omega

end AperiodicGame

namespace CompactGame

abbrev Step := ℕ × ℕ

/-- The clock guard subtractions, used in every row of the board. -/
def guards : List ℕ := [6,12,20,38,49,57,63]

/-- A fixed list of genuine vector subtractions, applying at every position. -/
def moves : List Step := guards.map (fun d => (d,0)) ++
  [(33,0),(33,1),(41,0),(8,0),(62,1),(29,0),(28,0),(7,0)]

theorem moves_count : moves.length = 15 ∧ moves.Nodup := by decide
theorem moves_ok : ∀ m ∈ moves, 0 < m.1 ∧ m.1 ≤ 138 := by decide

/-- The genuine normal-play P-position predicate on the nonnegative quadrant. -/
def losing (x y : ℕ) : Prop :=
  ∀ (m : Step) (_ : m ∈ moves) (_ : m.1 ≤ x) (_ : m.2 ≤ y),
    ¬ losing (x-m.1) (y-m.2)
termination_by x
decreasing_by
  have := (moves_ok _ ‹_ ∈ moves›).1
  omega

def clock (r : ℕ) : Bool := [0,1,2,3,4,5,18].contains r
def active (r : ℕ) : Bool := [0,1,2,3,4,5,18,19,27,48,55].contains r
def taps (r : ℕ) : List Step := moves.filter fun m => active ((r+138-m.1)%69)
def wanted (r : ℕ) : List Step :=
  match r with
  | 19 => [(33,0),(33,1)]
  | 27 => [(41,0),(8,0)]
  | 48 => [(62,1),(29,0)]
  | 55 => [(28,0),(7,0)]
  | _ => []

theorem finite_taps (r : Fin 69) :
    active r.val = true → taps r.val = wanted r.val := by
  revert r
  decide +kernel

theorem finite_kill (r : Fin 69) :
    active r.val = false → ∃ m ∈ moves, m.2 = 0 ∧ m.1 ≤ r.val ∧ clock (r.val-m.1) = true := by
  revert r
  decide +kernel

/-- The target Pascal signal and the two signals feeding its XOR gate. -/
def output : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => !(xor (output n y) (if y = 0 then false else output n (y-1)))

def up (n y : ℕ) := if n=0 then false else output (n-1) y
def down (n y : ℕ) := if n=0 ∨ y=0 then false else output (n-1) (y-1)

def gate (n r y : ℕ) : Bool :=
  let a := up n y
  let b := down n y
  let p := !(a || b)
  let q := !(a || p)
  let t := !(b || p)
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 18 => true
  | 19 => p
  | 27 => q
  | 48 => t
  | 55 => output n y
  | _ => false

def model (x y : ℕ) := gate (x/69) (x%69) y

theorem off_gate (n r y : ℕ) (h : active r = false) : gate n r y = false := by
  simp [active] at h
  unfold gate
  split <;> simp_all

theorem clock_gate (n r y : ℕ) (h : clock r = true) : gate n r y = true := by
  simp [clock] at h
  rcases h with h|h|h|h|h|h|h <;> subst r <;> rfl

theorem reply_res {x d : ℕ} (hd : d≤x) (hd' : d≤138) :
    (x-d)%69 = (x%69+138-d)%69 := by omega

def safeAt (x y : ℕ) (m : Step) : Prop :=
  m.1 ≤ x → m.2 ≤ y → model (x-m.1) (y-m.2) = false

theorem reduce_to_taps (x y : ℕ) :
    (∀ m ∈ moves, safeAt x y m) ↔ (∀ m ∈ taps (x%69), safeAt x y m) := by
  constructor
  · intro h m hm
    exact h m (List.mem_filter.1 hm).1
  · intro h m hm
    by_cases ha : active ((x%69+138-m.1)%69)
    · exact h m (List.mem_filter.2 ⟨hm,ha⟩)
    · intro hx _
      apply off_gate
      rw [reply_res hx (moves_ok _ hm).2]
      simpa using ha

theorem killed (x y : ℕ) (ha : active (x%69) = false) :
    ¬ ∀ m ∈ moves, safeAt x y m := by
  obtain ⟨⟨d,e⟩,hd,he,hx,hc⟩ := finite_kill ⟨x%69,Nat.mod_lt _ (by decide)⟩ ha
  change e=0 at he
  subst e
  change d ≤ x%69 at hx
  change clock (x%69-d) = true at hc
  intro h
  have hm := hd
  have hfalse := h (d,0) hm (show d ≤ x by omega) (Nat.zero_le y)
  change gate _ ((x-d)%69) _ = false at hfalse
  have hr : (x-d)%69 = x%69-d := by omega
  rw [hr,clock_gate _ _ _ hc] at hfalse
  contradiction


end CompactGame

namespace CompactGame

private theorem output_succ (k y : ℕ) : output (k+1) y = !(xor (output k y) (if y=0 then false else output k (y-1))) := rfl
private theorem output_zero (y : ℕ) : output 0 y = true := rfl
private theorem local0 (n y : ℕ) :
    gate n 0 y = true ↔ ∀ m ∈ wanted 0, safeAt (69*n+0) y m := by
  simp [gate,wanted]

private theorem local1 (n y : ℕ) :
    gate n 1 y = true ↔ ∀ m ∈ wanted 1, safeAt (69*n+1) y m := by
  simp [gate,wanted]

private theorem local2 (n y : ℕ) :
    gate n 2 y = true ↔ ∀ m ∈ wanted 2, safeAt (69*n+2) y m := by
  simp [gate,wanted]

private theorem local3 (n y : ℕ) :
    gate n 3 y = true ↔ ∀ m ∈ wanted 3, safeAt (69*n+3) y m := by
  simp [gate,wanted]

private theorem local4 (n y : ℕ) :
    gate n 4 y = true ↔ ∀ m ∈ wanted 4, safeAt (69*n+4) y m := by
  simp [gate,wanted]

private theorem local5 (n y : ℕ) :
    gate n 5 y = true ↔ ∀ m ∈ wanted 5, safeAt (69*n+5) y m := by
  simp [gate,wanted]

private theorem local18 (n y : ℕ) :
    gate n 18 y = true ↔ ∀ m ∈ wanted 18, safeAt (69*n+18) y m := by
  simp [gate,wanted]

private theorem local19 (n y : ℕ) :
    gate n 19 y = true ↔ ∀ m ∈ wanted 19, safeAt (69*n+19) y m := by
  cases n with
  | zero =>
    cases y with
    | zero =>
      simp only [wanted, List.forall_mem_cons, safeAt, model]
      simp [gate,up,down]
    | succ l =>
      simp only [wanted, List.forall_mem_cons, safeAt, model]
      simp [gate,up,down]
  | succ k =>
    cases y with
    | zero =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 33 ≤ 69*(k+1)+19 by omega, show (69*(k+1)+19-33)/69=k by omega, show (69*(k+1)+19-33)%69=55 by omega]
      simp [gate,up,down]

    | succ l =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 33 ≤ 69*(k+1)+19 by omega, show (69*(k+1)+19-33)/69=k by omega, show (69*(k+1)+19-33)%69=55 by omega]
      simp [gate,up,down]


private theorem local27 (n y : ℕ) :
    gate n 27 y = true ↔ ∀ m ∈ wanted 27, safeAt (69*n+27) y m := by
  cases n with
  | zero =>
    cases y with
    | zero =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 8 ≤ 69*0+27 by omega, show (69*0+27-8)/69=0 by omega, show (69*0+27-8)%69=19 by omega]
      simp [gate,up,down]
    | succ l =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 8 ≤ 69*0+27 by omega, show (69*0+27-8)/69=0 by omega, show (69*0+27-8)%69=19 by omega]
      simp [gate,up,down]
  | succ k =>
    cases y with
    | zero =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 41 ≤ 69*(k+1)+27 by omega, show (69*(k+1)+27-41)/69=k by omega, show (69*(k+1)+27-41)%69=55 by omega, show 8 ≤ 69*(k+1)+27 by omega, show (69*(k+1)+27-8)/69=(k+1) by omega, show (69*(k+1)+27-8)%69=19 by omega]
      simp [gate,up,down]

    | succ l =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 41 ≤ 69*(k+1)+27 by omega, show (69*(k+1)+27-41)/69=k by omega, show (69*(k+1)+27-41)%69=55 by omega, show 8 ≤ 69*(k+1)+27 by omega, show (69*(k+1)+27-8)/69=(k+1) by omega, show (69*(k+1)+27-8)%69=19 by omega]
      simp [gate,up,down]
      all_goals cases h0 : output k (l+1) <;> cases h1 : output k l <;> simp_all

private theorem local48 (n y : ℕ) :
    gate n 48 y = true ↔ ∀ m ∈ wanted 48, safeAt (69*n+48) y m := by
  cases n with
  | zero =>
    cases y with
    | zero =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 29 ≤ 69*0+48 by omega, show (69*0+48-29)/69=0 by omega, show (69*0+48-29)%69=19 by omega]
      simp [gate,up,down]
    | succ l =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 29 ≤ 69*0+48 by omega, show (69*0+48-29)/69=0 by omega, show (69*0+48-29)%69=19 by omega]
      simp [gate,up,down]
  | succ k =>
    cases y with
    | zero =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 29 ≤ 69*(k+1)+48 by omega, show (69*(k+1)+48-29)/69=(k+1) by omega, show (69*(k+1)+48-29)%69=19 by omega]
      simp [gate,up,down]

    | succ l =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 62 ≤ 69*(k+1)+48 by omega, show (69*(k+1)+48-62)/69=k by omega, show (69*(k+1)+48-62)%69=55 by omega, show 29 ≤ 69*(k+1)+48 by omega, show (69*(k+1)+48-29)/69=(k+1) by omega, show (69*(k+1)+48-29)%69=19 by omega]
      simp [gate,up,down]
      all_goals cases h0 : output k (l+1) <;> cases h1 : output k l <;> simp_all

private theorem local55 (n y : ℕ) :
    gate n 55 y = true ↔ ∀ m ∈ wanted 55, safeAt (69*n+55) y m := by
  cases n with
  | zero =>
    cases y with
    | zero =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 28 ≤ 69*0+55 by omega, show (69*0+55-28)/69=0 by omega, show (69*0+55-28)%69=27 by omega, show 7 ≤ 69*0+55 by omega, show (69*0+55-7)%69=48 by omega]
      simp [gate,up,down,output_zero]
    | succ l =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 28 ≤ 69*0+55 by omega, show (69*0+55-28)/69=0 by omega, show (69*0+55-28)%69=27 by omega, show 7 ≤ 69*0+55 by omega, show (69*0+55-7)%69=48 by omega]
      simp [gate,up,down,output_zero]
  | succ k =>
    cases y with
    | zero =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 28 ≤ 69*(k+1)+55 by omega, show (69*(k+1)+55-28)/69=(k+1) by omega, show (69*(k+1)+55-28)%69=27 by omega, show 7 ≤ 69*(k+1)+55 by omega, show (69*(k+1)+55-7)/69=(k+1) by omega, show (69*(k+1)+55-7)%69=48 by omega]
      simp [gate,up,down,output_succ]

    | succ l =>
      simp only [wanted, List.forall_mem_cons, safeAt, model, show 28 ≤ 69*(k+1)+55 by omega, show (69*(k+1)+55-28)/69=(k+1) by omega, show (69*(k+1)+55-28)%69=27 by omega, show 7 ≤ 69*(k+1)+55 by omega, show (69*(k+1)+55-7)/69=(k+1) by omega, show (69*(k+1)+55-7)%69=48 by omega]
      simp [gate,up,down,output_succ]
      all_goals cases h0 : output k (l+1) <;> cases h1 : output k l <;> simp_all


private theorem active_rule (n r y : ℕ) (h : active r = true) :
    gate n r y = true ↔ ∀ m ∈ wanted r, safeAt (69*n+r) y m := by
  simp [active] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst r
  all_goals first | exact local0 .. | exact local1 .. | exact local2 .. | exact local3 .. | exact local4 .. | exact local5 .. | exact local18 .. | exact local19 .. | exact local27 .. | exact local48 .. | exact local55 ..

private theorem model_rule (x y : ℕ) :
    model x y = true ↔ ∀ m ∈ moves, safeAt x y m := by
  cases ha : active (x%69) with
  | false =>
    have h1 := off_gate (x/69) (x%69) y ha
    have h2 := killed x y ha
    apply iff_of_false _ h2
    simp only [model,h1,Bool.false_eq_true,not_false_eq_true]
  | true =>
    rw [reduce_to_taps,finite_taps ⟨x%69,Nat.mod_lt _ (by decide)⟩ ha]
    have h := active_rule (x/69) (x%69) y ha
    rwa [show 69*(x/69)+x%69=x by omega] at h

theorem model_correct (x y : ℕ) : losing x y ↔ model x y = true := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rw [losing,model_rule]
    constructor
    · intro h m hm hx hy
      have pos := (moves_ok m hm).1
      simpa [← Bool.not_eq_true] using
        fun hc => h m hm hx hy ((ih (x-m.1) (by omega) (y-m.2)).2 hc)
    · intro h m hm hx hy hh
      have pos := (moves_ok m hm).1
      have yes := (ih (x-m.1) (by omega) (y-m.2)).1 hh
      have no := h m hm hx hy
      simp [yes] at no

theorem signal_output (n y : ℕ) : losing (69*n+55) y ↔ output n y = true := by
  rw [model_correct]
  simp [model,gate, show (69*n+55)/69=n by omega, show (69*n+55)%69=55 by omega]

end CompactGame

namespace CompactGame

/-- At the output gate, all columns encode the parity of a shifted Pascal coefficient. -/
theorem output_pascal (n y : ℕ) : output n y = true ↔ n.choose (y+1) % 2 = 0 := by
  induction n generalizing y with
  | zero =>
    simp [output]
  | succ n ih =>
    cases y with
    | zero =>
      have h := ih 0
      simp only [Nat.zero_add,Nat.choose_one_right] at h ⊢
      change (!(xor (output n 0) false)) = true ↔ _
      cases e : output n 0 <;> simp_all <;> omega
    | succ y =>
      have h1 := ih (y+1)
      have h2 := ih y
      change (!(xor (output n (y+1)) (output n y))) = true ↔ _
      rw [Nat.choose_succ_succ]
      cases h : output n (y+1) <;> cases h' : output n y <;> simp_all <;> omega

theorem board_pascal (n y : ℕ) : losing (69*n+55) y ↔ n.choose (y+1) % 2 = 0 :=
  (signal_output _ _).trans (output_pascal _ _)

/-- On this lattice line the N-positions occur precisely at shifted powers of two. -/
theorem ray_power (i : ℕ) :
    ¬ losing (138*i+124) i ↔ ∃ t : ℕ, i+1=2^t := by
  have h := board_pascal (2*i+1) i
  rw [show 69*(2*i+1)+55=138*i+124 by omega] at h
  have k := AperiodicGame.central_parity (i+1) (by omega)
  rw [show 2*(i+1)-1=2*i+1 by omega] at k
  rw [← k,h]
  omega

theorem nonperiodic_ray :
    ¬ ∃ N T : ℕ, 0 < T ∧ ∀ i ≥ N,
       (losing (138*i+124) i ↔ losing (138*(i+T)+124) (i+T)) := by
  rintro ⟨N,T,hT,h⟩
  apply AperiodicGame.powers_not_periodic
  refine ⟨N+1,T,hT,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  rw [show j.succ+T=j+T+1 by omega,← ray_power,← ray_power]
  exact not_congr (h j (by omega))

/-- Horizontal-period wording of Definition 56: a candidate period preserves
all lattice points of the line x=138*y+124 and eventually preserves outcomes
there. Neither positive condition can be satisfied jointly by any threshold. -/
theorem no_horizontal_period :
    ¬ ∃ B T : ℕ, 0 < T ∧
      (∀ x y : ℕ, x=138*y+124 → ∃ z : ℕ, x+T=138*z+124) ∧
      (∀ x y z : ℕ, B≤x → x=138*y+124 → x+T=138*z+124 →
        (losing x y ↔ losing (x+T) z)) := by
  rintro ⟨B,T,hT,pres,per⟩
  obtain ⟨t,ht⟩ := pres 124 0 (by decide)
  apply nonperiodic_ray
  refine ⟨B,t,by omega,?_⟩
  intro i hi
  have e : 138*i+124+T=138*(i+t)+124 := by omega
  have claim := per (138*i+124) i (i+t) (by omega) rfl e
  rwa [e] at claim

end CompactGame

namespace RayGeometry

/-- An affine translate of a monoid generated by finitely many integer vectors. -/
structure LinearPiece where
  k : ℕ
  bx : ℤ
  byCoord : ℤ
  gx : Fin k → ℤ
  gy : Fin k → ℤ

def weight {k : ℕ} (g : Fin k → ℤ) (v : Fin k → ℕ) : ℤ := ∑ j, (v j : ℤ)*g j

def LinearPiece.Holds (p : LinearPiece) (x y : ℤ) :=
  ∃ v : Fin p.k → ℕ, x=p.bx+weight p.gx v ∧ y=p.byCoord+weight p.gy v

def PeriodicTail (P : ℕ → Prop) := ∃ B T : ℕ, 0<T ∧ ∀ n ≥ B, P n ↔ P (n+T)

private theorem forward_periodic {P : ℕ → Prop} {T : ℕ} (pos : 0<T)
    (up : ∀ n, P n → P (n+T)) : PeriodicTail P := by
  classical
  let good (r : Fin T) := ∃ n, P n ∧ n%T=r.val
  let first (r : Fin T) : ℕ := if h : good r then Nat.find h else 0
  let B := Finset.univ.sup first
  refine ⟨B,T,pos,fun n hn => ⟨up n,?_⟩⟩
  intro hnext
  let r : Fin T := ⟨n%T,Nat.mod_lt _ pos⟩
  have gr : good r := ⟨n+T,hnext,by simp [r]⟩
  have spec : P (first r) ∧ first r%T=r.val := by
    dsimp only [first]; rw [dite_eq_left gr]; exact Nat.find_spec gr
  have le : first r ≤ n := le_trans (Finset.le_sup (f:=first) (Finset.mem_univ r)) hn
  have div : T ∣ n-first r := (Nat.modEq_iff_dvd' le).mp spec.2
  obtain ⟨u,hu⟩ := div
  have extend (j : ℕ) : P (first r + T*j) := by
    induction j with
    | zero => simpa using spec.1
    | succ j ih => simpa [Nat.mul_succ,Nat.add_assoc] using up _ ih
  have e : n=first r+T*u := by omega
  rw [e]; exact extend _

private theorem add_difference {k : ℕ} (g : Fin k → ℤ) (v a b : Fin k → ℕ) (hle : a≤b) :
    weight g (fun j => v j+(b j-a j)) = weight g v + weight g b - weight g a := by
  unfold weight
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_add,Nat.cast_sub (hle j)]
  ring

/-- Restriction of a single linear set to any affine integral ray is ultimately periodic. -/
theorem linear_ray (p : LinearPiece) (ax ay dx dy : ℤ) :
    PeriodicTail (fun n => p.Holds (ax+dx*(n:ℤ)) (ay+dy*(n:ℤ))) := by
  classical
  let P (n : ℕ) := p.Holds (ax+dx*(n:ℤ)) (ay+dy*(n:ℤ))
  change PeriodicTail P
  by_cases h : ∀ b, ∃ i, b<i ∧ P i
  · choose next larger atNext using h
    let seq : ℕ → ℕ := fun i => next^[i+1] 0
    have recur (i : ℕ) : seq (i+1)=next (seq i) := Function.iterate_succ_apply' ..
    have increasing : StrictMono seq := strictMono_nat_of_lt_succ (fun i => (recur i).symm ▸ larger _)
    have inside (i : ℕ) : P (seq i) := by
      change P (next^[i+1] 0); rw [Function.iterate_succ_apply']; exact atNext _
    choose coef hx hy using inside
    obtain ⟨i,j,ij,le⟩ := wellQuasiOrdered_le coef
    have hlt := increasing ij
    apply forward_periodic (T:=seq j-seq i) (by omega)
    intro n hn
    obtain ⟨v,hxv,hyv⟩ := hn
    refine ⟨fun u => v u+(coef j u-coef i u),?_,?_⟩
    · rw [add_difference _ _ _ _ le,Nat.cast_add,Nat.cast_sub hlt.le]
      linarith only [hxv,hx i,hx j]
    · rw [add_difference _ _ _ _ le,Nat.cast_add,Nat.cast_sub hlt.le]
      linarith only [hyv,hy i,hy j]
  · push Not at h
    obtain ⟨B,none⟩ := h
    exact ⟨B+1,1,by decide,fun n hn => iff_of_false (none n (by omega)) (none _ (by omega))⟩

private theorem period_union {P Q : ℕ → Prop} (h : PeriodicTail P) (k : PeriodicTail Q) :
    PeriodicTail (fun n => P n ∨ Q n) := by
  obtain ⟨b,t,ht,hp⟩ := h
  obtain ⟨c,u,hu,hq⟩ := k
  have mult {R : ℕ → Prop} {z w : ℕ} (H : ∀ n ≥ z, R n ↔ R (n+w)) (f n : ℕ) (l : z≤n) :
      R n ↔ R (n+w*f) := by
    induction f with
    | zero => simp
    | succ f ih => simpa [Nat.mul_succ,Nat.add_assoc] using ih.trans (H _ (by omega))
  refine ⟨max b c,t*u,Nat.mul_pos ht hu,fun n hn => ?_⟩
  exact or_congr (mult hp u n (by omega)) (Nat.mul_comm u t ▸ mult hq t n (by omega))

/-- A semilinear subset of the integer plane is a finite union of linear pieces. -/
def Semilinear (S : ℕ → ℕ → Prop) :=
  ∃ pieces : List LinearPiece, ∀ x y : ℕ, S x y ↔ ∃ p ∈ pieces, p.Holds x y

theorem semilinear_ray {S : ℕ → ℕ → Prop} (h : Semilinear S) (ax ay dx dy : ℕ) :
    PeriodicTail (fun i => S (ax+dx*i) (ay+dy*i)) := by
  obtain ⟨L,hL⟩ := h
  simp_rw [hL]
  clear hL
  induction L with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons p L ih =>
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    have h := linear_ray p ax ay dx dy
    push_cast
    apply period_union h
    simpa only [Nat.cast_add,Nat.cast_mul,exists_prop] using ih

end RayGeometry

namespace CompactGame
open RayGeometry

/-- Neither outcome class of this two-dimensional subtraction game is semilinear. -/
theorem nonsemilinear :
    ¬Semilinear losing ∧ ¬Semilinear (fun x y => ¬losing x y) := by
  have ray {P : ℕ → ℕ → Prop} (h : Semilinear P) :
      PeriodicTail (fun i => P (138*i+124) i) := by
    simpa [Nat.add_comm] using semilinear_ray h 124 0 138 1
  constructor
  · intro h
    exact nonperiodic_ray (ray h)
  · intro h
    obtain ⟨B,T,hT,per⟩ := ray h
    apply nonperiodic_ray
    exact ⟨B,T,hT,fun i hi => (by have h := per i hi; tauto)⟩

end CompactGame

end NHLocal
