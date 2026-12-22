import Conjectures.Asides.Xkcd2529Eliminate

/-! # Reducing a half-line to its first three possible successors -/

namespace MarbleWalk.Sweep.Track
open Finset
noncomputable section

variable (g : Track) (e f : ℕ → Tile) (r l : ℕ)

def A := g.F (Icc l r) e l
def J := g.F (Icc l r) e (l+1)
def L := g.B (Icc l r) l (l+1)
def D := g.A e r l * g.J f r l + g.A f r l * g.J e r l
def front := g.exitAt (Icc (l+1) r) e l
def root := g.W l * g.front e r l * g.front f r l

theorem trim {l r : ℕ} (h : l ≤ r) (i : ℕ) {p : Series} (hp : p * g.W l = 0) :
    p * g.F (Icc l r) e i = p * g.F (Icc (l+1) r) e i := by
  rw [← insert_Icc_add_one_left_eq_Icc h,raise g e (by simp) i hp]

theorem remove {l r : ℕ} (h : l ≤ r) :
    g.total (Icc l r) e f = g.root e f r l + g.total (Icc (l+1) r) e f := by
  rw [← insert_Icc_add_one_left_eq_Icc h,difference g e f (by simp)]
  rfl

theorem A_front {l r : ℕ} (h : l ≤ r) : g.A e r l = g.W l * g.front e r l := by
  rw [A,← insert_Icc_add_one_left_eq_Icc h,anchor g e (by simp)]
  rfl

theorem branch {l r : ℕ} (h : l+3 ≤ r) (v : ℕ → Series) :
    ∑ i ∈ Icc (l+1) r, g.E l i * v i =
    g.E l (l+1) * v (l+1) + g.E l (l+2) * v (l+2) + g.E l (l+3) * v (l+3) := by
  erw [← insert_Icc_add_one_left_eq_Icc (show l+1 ≤ r by omega),sum_insert (by simp),
    ← insert_Icc_add_one_left_eq_Icc (show l+2 ≤ r by omega),sum_insert (by simp),
    ← insert_Icc_add_one_left_eq_Icc h,sum_insert (by simp)]
  have t : ∑ i ∈ Icc (l+4) r, g.E l i * v i = 0 := sum_eq_zero fun i hi => by
    have := (mem_Icc.mp hi).1
    rw [E_far _ (by omega),zero_mul]
  erw [t,add_zero,add_assoc]

theorem front_eq {l r : ℕ} (h : l+3 ≤ r) :
    g.front e r l = liftT (e l) +
    (g.E l (l+1)*g.A e r (l+1) + g.E l (l+2)*g.J e r (l+1) +
    g.E l (l+3)*g.A e r (l+3)) := by
  rw [front,exitAt,branch g h,trim g e (by omega) _ (long₁ g l),
    trim g e (by omega) _ (long₂ g l)]
  rfl

theorem enter {l r : ℕ} (h : l+3 ≤ r) :
    g.F (Icc (l+1) r) (g.edge l) (l+1) =
    g.E l (l+1) * g.W (l+1) + g.E l (l+2)*g.L r (l+1) := by
  let s := Icc (l+1) r
  have m : l+1 ∈ s := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have n : l+2 ∈ s := mem_Icc.mpr ⟨by omega,by omega⟩
  rw [← by_end g s (g.edge l) _ m]
  change ∑ i ∈ Icc (l+1) r, g.E l i * g.B (Icc (l+1) r) i (l+1) = _
  rw [branch g h (fun i => g.B (Icc (l+1) r) i (l+1)),diag g m,reverse g _ n m,
    reverse g _ (show l+3 ∈ s from mem_Icc.mpr ⟨by omega,h⟩) m]
  rw [show g.E l (l+3) * g.B s (l+1) (l+3) = 0 from g.starts s _ _ (long₁ g l),
    add_zero]
  rfl

theorem link_eq {l r : ℕ} (h : l+3 ≤ r) :
    g.L r l = g.W l * (g.E l (l+1)*g.W (l+1) + g.E l (l+2)*g.L r (l+1)) := by
  change g.A (pin (l+1)) r l = _
  rw [A_front g _ (by omega),front_eq g _ h,pin,ite_eq_right (by omega),map_zero,zero_add]
  have m : l+1 ∈ Icc (l+1) r := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have n : l+2 ∈ Icc (l+1) r := mem_Icc.mpr ⟨by omega,by omega⟩
  have b : g.J (pin (l+1)) r (l+1) = g.L r (l+1) := g.reverse _ n m
  have a : g.A (pin (l+1)) r (l+1) = g.W (l+1) := g.diag m
  have c : g.A (pin (l+1)) r (l+3) = 0 := g.kill_pin (by simp)
    (show l+3 ∈ Icc (l+3) r from mem_Icc.mpr ⟨le_rfl,h⟩)
  rw [a,b,c,mul_zero,add_zero]

theorem jump {l r : ℕ} (h : l+3 ≤ r) :
    g.J e r l = g.A e r (l+1) + g.L r l * g.front e r l := by
  rw [J,← insert_Icc_add_one_left_eq_Icc (show l ≤ r by omega),
    eliminate g e (by simp),anchor g e (by simp),enter g h,link_eq g h]
  unfold A front
  ring

end
end MarbleWalk.Sweep.Track
