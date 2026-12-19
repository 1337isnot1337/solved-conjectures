import Conjectures.Asides.Xkcd2529Cover

/-! # Integer coefficient lists in increasing degree order -/

namespace MarbleWalk.Sweep
open PowerSeries
abbrev Poly := List ℤ

def atDeg : Poly → ℕ → ℤ
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, n+1 => atDeg xs n

def addP : Poly → Poly → Poly
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::addP xs ys

def delay : ℕ → Poly → Poly
  | 0, p => p
  | i+1, p => 0::delay i p

def sameP : Poly → Poly → Bool
  | [], ys => ys.all (· == 0)
  | x::xs, [] => (x::xs).all (· == 0)
  | x::xs, y::ys => x == y && sameP xs ys

theorem at_add (p q : Poly) (n : ℕ) :
    atDeg (addP p q) n = atDeg p n + atDeg q n := by
  induction p generalizing q n with
  | nil => simp [addP,atDeg]
  | cons x p ih =>
    cases q with
    | nil => simp [addP,atDeg]
    | cons y q => cases n <;> simp [atDeg,addP,ih]

theorem at_delay (p : Poly) (i n : ℕ) :
    atDeg (delay i p) n = if i ≤ n then atDeg p (n-i) else 0 := by
  induction i generalizing n with
  | zero => simp [delay]
  | succ i ih => cases n <;> simp [atDeg,delay,ih]

theorem at_empty {p : Poly} (h : p.all (· == 0)) (n : ℕ) : atDeg p n = 0 := by
  induction p generalizing n with
  | nil => rfl
  | cons x p ih =>
    rw [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    cases n with
    | zero => exact h.1
    | succ n => exact ih h.2 n

theorem sameP_sound {p q : Poly} (h : sameP p q) (n : ℕ) : atDeg p n = atDeg q n := by
  induction p generalizing q n with
  | nil => exact (at_empty h n).symm
  | cons x p ih =>
    cases q with
    | nil => exact at_empty h n
    | cons y q =>
      rw [sameP,Bool.and_eq_true,beq_iff_eq] at h
      cases n with
      | zero => exact h.1
      | succ n => exact ih h.2 n

def collect {α : Type} (f : α → Option Poly) : List α → Option Poly
  | [] => some []
  | a::xs => do
    let p ← f a
    let q ← collect f xs
    return addP p q

theorem collect_sound {α : Type} {f : α → Option Poly} {n : ℕ} (s : List α) (g : α → ℤ)
    (h : ∀ x ∈ s, ∀ p, f x = some p → atDeg p n = g x)
    (p : Poly) (hp : collect f s = some p) : atDeg p n = (s.map g).sum := by
  induction s generalizing p with
  | nil => simp [collect] at hp;rw [hp];simp [atDeg]
  | cons x s ih =>
    cases hx : f x with
    | none => simp [collect,hx] at hp
    | some a =>
      cases hy : collect f s with
      | none => simp [collect,hx,hy] at hp
      | some b =>
        simp [collect,hx,hy] at hp
        rw [← hp,at_add,h x (by simp) a hx,ih (fun y he => h y (List.mem_cons_of_mem _ he)) b hy,
          List.map_cons,List.sum_cons]

noncomputable def poly (p : Poly) := PowerSeries.mk (atDeg p)
theorem poly_at (p : Poly) (n : ℕ) : coeff n (poly p) = atDeg p n := coeff_mk _ _
theorem poly_nil : poly [] = 0 := PowerSeries.ext fun n => by rw [poly_at,map_zero,atDeg]
theorem poly_cons (x : ℤ) (p : Poly) : poly (x::p) = PowerSeries.C x + X * poly p := by
  apply PowerSeries.ext
  intro n
  rw [poly_at,map_add,coeff_C]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff,atDeg]
  | succ n => simp [coeff_succ_X_mul,poly_at,atDeg]

end MarbleWalk.Sweep
