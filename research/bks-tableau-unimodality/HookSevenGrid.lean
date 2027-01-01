import HookQuintic

/-!
# Homogeneous polynomial certificates on a moving interval

Use z for the excess over the starting row and u,v for the distances
from the two endpoints. A grid of degree n represents a sum of terms
pᵢ(z) u^(n-i) v^i. Each step multiplies by u·a(z)+v·b(z), for affine
a,b. All coefficients are integers. Nonnegative grids give a sign
check on the whole interval, including its endpoints.
-/

namespace HookAudit.Seven.Grid

abbrev Poly := List ℤ
abbrev Table := List Poly
abbrev Line := ℤ × ℤ
abbrev Edge := Line × Line

def atLine (z : ℤ) (l : Line) : ℤ := l.1 + z*l.2

def atEdge (z u v : ℤ) (l : Edge) : ℤ := u*atLine z l.1 + v*atLine z l.2

def poly (z : ℤ) : Poly → ℤ
  | [] => 0
  | a :: p => a + z * poly z p

def eval (z u v : ℤ) : ℕ → Table → ℤ
  | _, [] => 0
  | n, p :: g => poly z p * u^n + v * eval z u v (n-1) g

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

def scale (b : ℤ) (p : Poly) : Poly := p.map (fun a => b*a)

def times (l : Line) (p : Poly) : Poly := plus (scale l.1 p) (0 :: scale l.2 p)

def add : Table → Table → Table
  | [], h => h
  | g, [] => g
  | p :: g, q :: h => plus p q :: add g h

def step (l : Edge) (g : Table) : Table :=
  add (g.map (times l.1)) ([] :: g.map (times l.2))

def product (c : ℤ) : List Edge → Table
  | [] => [[c]]
  | l :: ls => step l (product c ls)

def positive (g : Table) : Prop := ∀ p ∈ g, ∀ a ∈ p, 0 ≤ a

instance (g : Table) : Decidable (positive g) := by unfold positive; infer_instance

variable (z u v : ℤ)

private theorem poly_plus (p q : Poly) :
    poly z (plus p q) = poly z p + poly z q := by
  induction p generalizing q with
  | nil => simp [plus,poly]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,poly]
    | cons b q => simp only [plus,poly,ih]; ring

private theorem poly_scale (b : ℤ) (p : Poly) :
    poly z (scale b p) = b * poly z p := by
  unfold scale
  induction p with
  | nil => simp [poly]
  | cons a p ih => simp only [List.map_cons,poly,ih]; ring

private theorem poly_times (l : Line) (p : Poly) :
    poly z (times l p) = atLine z l * poly z p := by
  rw [times,poly_plus,poly,poly_scale,poly_scale,atLine]
  ring

theorem eval_add (n : ℕ) (g h : Table) :
    eval z u v n (add g h) = eval z u v n g + eval z u v n h := by
  induction g generalizing n h with
  | nil => simp [eval,add]
  | cons p g ih =>
    cases h with
    | nil => simp [eval,add]
    | cons q h => simp only [eval,add,poly_plus,ih]; ring

private theorem length_add (g h : Table) :
    (add g h).length = max g.length h.length := by
  induction g generalizing h with
  | nil => simp [add]
  | cons p g ih =>
    cases h with
    | nil => simp [add]
    | cons q h => simp only [add,List.length_cons,ih]; omega

private theorem length_prod (c : ℤ) (ls : List Edge) :
    (product c ls).length = ls.length + 1 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [product,step,length_add,List.length_map,List.length_cons,ih]
    omega

private theorem eval_times (n : ℕ) (l : Line) (g : Table) :
    eval z u v n (g.map (times l)) = atLine z l * eval z u v n g := by
  induction g generalizing n with
  | nil => simp [eval]
  | cons p g ih => simp only [List.map_cons,eval,poly_times,ih]; ring

private theorem raise (n : ℕ) (g : Table) (h : g.length ≤ n+1) :
    eval z u v (n+1) g = u * eval z u v n g := by
  induction g generalizing n with
  | nil => simp [eval]
  | cons p g ih =>
    cases n with
    | zero =>
      have e : g = [] := by simpa using h
      simp [e,eval,mul_comm]
    | succ n =>
      simp only [eval,Nat.add_sub_cancel,ih n (by simp only [List.length_cons] at h; omega)]
      rw [pow_succ u (n+1)]
      ring

private theorem eval_step (n : ℕ) (l : Edge) (g : Table) (h : g.length ≤ n+1) :
    eval z u v (n+1) (step l g) = atEdge z u v l * eval z u v n g := by
  simp only [step,eval_add,eval,poly,Nat.add_sub_cancel,eval_times,raise z u v n g h,atEdge]
  ring

theorem eval_prod (c : ℤ) (ls : List Edge) :
    eval z u v ls.length (product c ls) = c * (ls.map (atEdge z u v)).prod := by
  induction ls with
  | nil => simp [product,eval,poly]
  | cons l ls ih =>
    rw [product,List.length_cons,eval_step z u v _ _ _ (length_prod _ _).le,
      ih,List.map_cons,List.prod_cons]
    ring

theorem nonneg {g : Table} (hg : positive g) (n : ℕ) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ eval z u v n g := by
  have good (p : Poly) (hp : ∀ a ∈ p, 0 ≤ a) : 0 ≤ poly z p := by
    induction p with
    | nil => exact le_rfl
    | cons a p ih =>
      rw [poly]
      exact add_nonneg (hp _ List.mem_cons_self)
        (mul_nonneg hz (ih fun x hx => hp x (List.mem_cons_of_mem a hx)))
  induction g generalizing n with
  | nil => exact le_rfl
  | cons p g ih =>
    rw [eval]
    exact add_nonneg (mul_nonneg (good p (hg p List.mem_cons_self)) (pow_nonneg hu _))
      (mul_nonneg hv (ih (fun q hq => hg q (List.mem_cons_of_mem p hq)) _))

end HookAudit.Seven.Grid
