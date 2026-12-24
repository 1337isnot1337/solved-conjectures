import PebblingUpper

/-! Potentials for the two single-target obstructions. -/

open Finset
open scoped Classical

namespace StrongTarget
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {C D : V → ℕ} {x : V}
variable {P Q : Finset V} {r : V}

structure Potential (G : SimpleGraph V) (w : V → ℕ → ℕ) : Prop where
  zero : ∀ x, w x 0 = 0
  mono : ∀ x, Monotone (w x)
  move : ∀ x y, G.Adj x y → ∀ a b, w x a + w y (b+1) ≤ w x (a+2) + w y b

def nearWeight (r v : V) (n : ℕ) := if v = r then n else n / 2

theorem near_potential (G : SimpleGraph V) (r : V) : Potential G (nearWeight r) where
  zero := by intro i; simp [nearWeight]
  mono := by intro i a b h; unfold nearWeight; split <;> omega
  move := by intro i j _ a b; unfold nearWeight; split_ifs <;> omega

def cutWeight (P Q : Finset V) (r v : V) (n : ℕ) :=
  if v ∈ P then n / 2 else if v = r then 2 * n else if v ∈ Q then 2 * (n / 2) else n

theorem cut_potential (sep : Separated G P Q) (hr : r ∈ Q) :
    Potential G (cutWeight P Q r) where
  zero := by intro i; simp [cutWeight]
  mono := by intro i a b h; unfold cutWeight; split_ifs <;> omega
  move := by
    intro i j e a b
    by_cases hi : i ∈ P
    · have hj : j ∉ Q := fun h => (sep.2.2 i hi j h).2 e
      have ne : j ≠ r := fun k => hj (k.symm ▸ hr)
      simp only [cutWeight, hi, hj, ne, ite_true, ite_false]
      split <;> omega
    simp only [cutWeight, hi, ite_false]
    split_ifs <;> omega

variable [Fintype V] {w : V → ℕ → ℕ} {t : ℕ}

def value (w : V → ℕ → ℕ) (C : V → ℕ) := ∑ i, w i (C i)

theorem value_at (w : V → ℕ → ℕ) (A : V → ℕ) (x : V) (k : ℕ) :
    value w (A + stack x k) + w x (A x) = value w A + w x (A x + k) := by
  unfold value
  rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase univ (fun i => w i (A i)) (mem_univ x)]
  have eq : ∑ i ∈ univ.erase x, w i ((A + stack x k) i) = ∑ i ∈ univ.erase x, w i (A i) := by
    apply sum_congr rfl
    intro i hi
    simp [stack, (mem_erase.mp hi).1]
  rw [eq]
  simp only [Pi.add_apply, stack, ite_true]
  omega

theorem Potential.bound (hw : Potential G w) (s : Solves G C D) : value w D ≤ value w C := by
  induction s with
  | done le => exact sum_le_sum fun i _ => hw.mono i (le i)
  | @step A B i j adj _ ih =>
    have a := value_at w A i 2
    have b := value_at w A j 1
    have m := hw.move _ _ adj (A i) (A j)
    have e : stack i 2 = twice (unitAt i) := by ext v; simp [stack, unitAt, mul_ite]
    rw [e] at a
    change value w B ≤ value w (A + stack j 1) at ih
    omega

/-- Put one pebble at all vertices of U except the root, then enlarge one stack.
The resulting mass is one less than the claimed lower bound. -/
theorem obstruction (c : Common G) (hw : Potential G w) (U : Finset V)
    (hr : r ∈ U) (hx : x ∈ U) (ne : x ≠ r) (b : ℕ) (pos : 1 ≤ b * t)
    (root : ∀ a, w r a = b * a) (source : ∀ a, w x a = a / 2)
    (odd : ∀ v ∈ U, v ≠ r → w v 1 = 0) :
    2 * (b * t) + #U - 2 ≤ single G t := by
  let A : V → ℕ := fun i => if i ∈ U.erase r then 1 else 0
  let C := A + stack x (2 * (b * t) - 2)
  have size : mass A = #U - 1 := by
    unfold mass A
    rw [sum_boole, Nat.cast_id, ← card_erase_of_mem hr]
    congr 1
    ext
    simp
  have z : value w A = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases h : i ∈ U.erase r
    · obtain ⟨n, a⟩ := mem_erase.mp h
      simpa only [A, h, ite_true] using odd i a n
    simp only [A, h, ite_false, hw.zero]
  have ax : A x = 1 := by simp [A, hx, ne]
  have m := value_at w A x (2 * (b * t) - 2)
  rw [ax, z, source, source] at m
  have fail : ¬ Solves G C (stack r t) := by
    intro s
    have low : w r (stack r t r) ≤ value w (stack r t) :=
      single_le_sum (f := fun i => w i (stack r t i)) (fun _ _ => Nat.zero_le _) (mem_univ r)
    have h := low.trans (hw.bound s)
    rw [root, show stack r t r = t by simp [stack]] at h
    unfold C at h
    omega
  have un : target G (stack r t) ≤ single G t :=
    le_sup (f := fun v => target G (stack v t)) (mem_univ r)
  have lt : mass C < target G (stack r t) :=
    lt_of_not_ge (fun ge => fail (target_spec (upper c _) C ge))
  unfold C at lt
  rw [mass_add, mass_stack, size] at lt
  omega

end
end StrongTarget
