import Conjectures.Asides.Xkcd2529Tiles

/-! # Walk series on an interval of possible marble sites

An edge carries its interior footprint. A visited site contributes one
power of X. The same recursion works for a free end, an end with a
prefix attached, or a prescribed terminal site.
-/

namespace MarbleWalk.Sweep
open Finset PowerSeries
noncomputable section

abbrev Series := PowerSeries Tile
abbrev co (k : ℕ) := coeff (R := Tile) k
abbrev liftT : Tile →+* Series := PowerSeries.C

structure Track where
  mark : ℕ → Tile
  edge : ℕ → ℕ → Tile
  square : ∀ i, mark i * mark i = 0
  symm : ∀ i j, edge i j = edge j i
  loop : ∀ i, edge i i = 0
  far : ∀ i j, i+3 < j → edge i j = 0
  skip1 : ∀ i, edge i (i+3) * mark (i+1) = 0
  skip2 : ∀ i, edge i (i+3) * mark (i+2) = 0

namespace Track
variable (g : Track) (s : Finset ℕ) (e : ℕ → Tile)

def steps : ℕ → ℕ → Tile
  | 0, _ => 0
  | k+1, i => g.mark i * ((if k = 0 then e i else 0) +
      ∑ j ∈ s, g.edge i j * steps k j)

def F (i : ℕ) : Series := PowerSeries.mk fun k => g.steps s e k i
def W (i : ℕ) : Series := X * liftT (g.mark i)
def E (i j : ℕ) : Series := liftT (g.edge i j)
def pin (j i : ℕ) : Tile := if i = j then 1 else 0
def B (i j : ℕ) : Series := g.F s (pin j) i

theorem feq (i k : ℕ) : co k (g.F s e i) = g.steps s e k i := coeff_mk _ _

theorem W_nil (i : ℕ) : g.W i * g.W i = 0 := by
  rw [W,mul_mul_mul_comm,← map_mul,square,map_zero,mul_zero]

theorem E_symm (i j : ℕ) : g.E i j = g.E j i := by rw [E,E,symm]
@[simp] theorem E_loop (i : ℕ) : g.E i i = 0 := by rw [E,loop,map_zero]
theorem E_far {i j : ℕ} (h : i+3 < j) : g.E i j = 0 := by rw [E,far _ _ _ h,map_zero]

theorem long₁ (i : ℕ) : g.E i (i+3) * g.W (i+1) = 0 := by
  rw [E,W,mul_left_comm,← map_mul,skip1,map_zero,mul_zero]

theorem long₂ (i : ℕ) : g.E i (i+3) * g.W (i+2) = 0 := by
  rw [E,W,mul_left_comm,← map_mul,skip2,map_zero,mul_zero]

@[simp] theorem cW (i : ℕ) (p : Series) : co 0 (g.W i * p) = 0 := by
  simp [W,co,coeff_zero_eq_constantCoeff]

theorem cW' (i k : ℕ) (p : Series) :
    co (k+1) (g.W i * p) = g.mark i * co k p := by
  rw [W,mul_assoc,co,coeff_succ_X_mul,liftT,coeff_C_mul]

theorem cE (i j k : ℕ) (p : Series) : co k (g.E i j * p) = g.edge i j * co k p :=
  coeff_C_mul _ _ _

theorem expand (i : ℕ) : g.F s e i =
    g.W i * (liftT (e i) + ∑ j ∈ s, g.E i j * g.F s e j) := by
  apply PowerSeries.ext
  intro n
  change co n _ = co n _
  rw [feq]
  cases n with
  | zero => rw [cW,steps]
  | succ k =>
    rw [steps,cW',map_add,map_sum]
    simp only [cE,feq]
    rw [liftT,co,coeff_C]

theorem starts (i : ℕ) {p : Series} (h : p * g.W i = 0) : p * g.F s e i = 0 := by
  rw [expand,← mul_assoc,h,zero_mul]

theorem next_steps (k i : ℕ) : g.steps s e (k+1+1) i =
    g.mark i * ∑ j ∈ s, g.edge i j * g.steps s e (k+1) j := by
  rw [steps,ite_eq_right (Nat.succ_ne_zero _),zero_add]

theorem dual (f : ℕ → Tile) :
    ∑ i ∈ s, liftT (f i) * g.F s e i = ∑ i ∈ s, liftT (e i) * g.F s f i := by
  have aux (k : ℕ) (a b : ℕ → Tile) :
      ∑ i ∈ s, b i * g.steps s a k i = ∑ i ∈ s, a i * g.steps s b k i := by
    induction k generalizing a b with
    | zero => simp [steps]
    | succ k ih =>
      cases k with
      | zero =>
        simp only [steps, mul_zero,sum_const_zero,add_zero,ite_true]
        exact sum_congr rfl fun _ _ => by ac_rfl
      | succ k =>
        let c := fun i => ∑ j ∈ s, b j * (g.mark j * g.edge j i)
        have t (i : ℕ) : g.steps s b (k+1+1) i = g.steps s c (k+1) i := by
          clear ih
          induction k generalizing i with
          | zero =>
            simp only [steps,zero_add,mul_zero,sum_const_zero,add_zero,ite_true,
              Nat.succ_ne_zero,ite_false,c]
            congr 1
            exact sum_congr rfl fun j _ => by rw [g.symm i j];ac_rfl
          | succ k ht =>
            rw [next_steps,next_steps (e := c)]
            congr 1
            exact sum_congr rfl fun j _ => congrArg _ (ht j)
        calc
          _ = ∑ i ∈ s, c i * g.steps s a (k+1) i := by
            simp only [c,next_steps (e := a) (k := k),mul_sum,sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
          _ = _ := by rw [ih a c];simp only [t]
  apply PowerSeries.ext
  intro k
  simp only [liftT,map_sum,coeff_C_mul,show ∀ i k d, coeff k (g.F s d i) = g.steps s d k i
    from fun _ _ _ => feq _ _ _ _ _,aux k e f]

theorem by_end (i : ℕ) (hi : i ∈ s) :
    ∑ j ∈ s, liftT (e j) * g.B s j i = g.F s e i := by
  unfold B
  rw [dual]
  simp [pin,apply_ite (⇑liftT),ite_mul,hi]

theorem reverse {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) : g.B s i j = g.B s j i := by
  simpa [B,pin,apply_ite (⇑liftT),ite_mul,hi] using g.by_end s (pin i) j hj

end Track
end
end MarbleWalk.Sweep
