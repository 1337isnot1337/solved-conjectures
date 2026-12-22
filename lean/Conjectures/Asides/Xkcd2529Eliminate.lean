import Conjectures.Asides.Xkcd2529Resolvent

/-! # Eliminate the leftmost available marble site -/

namespace MarbleWalk.Sweep.Track
open Finset PowerSeries
noncomputable section
variable (g : Track) {s : Finset ℕ} (e f : ℕ → Tile) {l : ℕ}

def exitAt (t : Finset ℕ) (e : ℕ → Tile) (i : ℕ) : Series :=
  liftT (e i) + ∑ j ∈ t, g.E i j * g.F t e j

def total (t : Finset ℕ) (e f : ℕ → Tile) : Series :=
  ∑ i ∈ t, liftT (f i) * g.F t e i

theorem eliminate (h : l ∉ s) (i : ℕ) :
    g.F (insert l s) e i = g.F s e i + g.F s (g.edge l) i * g.F (insert l s) e l := by
  let a := g.F (insert l s) e l
  let b := fun j => g.F s e j + g.F s (g.edge l) j * a
  have eq (j : ℕ) : b j = g.W j * (liftT (e j) +
      (g.E j l * a + ∑ u ∈ s, g.E j u * b u)) := by
    unfold b
    rw [expand,expand _ _ (g.edge l),E_symm _ j l]
    simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,E]
    simp only [mul_assoc]
    ring
  suffices ∀ k j, co k (g.F (insert l s) e j) = co k (b j) from
    PowerSeries.ext (fun k => this k i)
  intro k
  induction k with
  | zero =>
    intro j
    rw [expand,eq,cW,cW]
  | succ k ih =>
    intro j
    rw [expand,sum_insert h,eq j,cW',cW']
    simp only [map_add,map_sum,cE]
    unfold a
    rw [show ∑ x ∈ s, g.edge j x * co k (g.F (insert l s) e x) =
        ∑ x ∈ s, g.edge j x * co k (b x) from
      sum_congr rfl (fun x _ => congrArg _ (ih x))]

theorem raise (h : l ∉ s) (i : ℕ) {p : Series} (hp : p * g.W l = 0) :
    p * g.F (insert l s) e i = p * g.F s e i := by
  rw [eliminate g e h,mul_add,mul_left_comm p _ (g.F (insert l s) e l),
    starts g _ e l hp,mul_zero,add_zero]

theorem anchor (h : l ∉ s) : g.F (insert l s) e l = g.W l * g.exitAt s e l := by
  rw [expand,exitAt,sum_insert h,E_loop,zero_mul,zero_add,mul_add,mul_add,mul_sum,mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by
    rw [mul_left_comm,raise g e h _ (W_nil g _),mul_left_comm]

/-- Both time orders through the extreme site are retained. -/
theorem difference (h : l ∉ s) :
    g.total (insert l s) e f = g.W l * g.exitAt s e l * g.exitAt s f l + g.total s e f := by
  unfold total
  rw [sum_insert h,anchor g e h]
  have d := g.dual s (g.edge l) f
  have step (j : ℕ) := g.eliminate e h j
  simp only [anchor g e h] at step
  simp only [step,mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  rw [d]
  unfold exitAt E
  ring

theorem kill_pin (h : l ∉ s) {i : ℕ} (hi : i ∈ s) : g.B s i l = 0 := by
  apply PowerSeries.ext
  intro k
  rw [map_zero]
  suffices ∀ j ∈ s, co k (g.F s (pin l) j) = 0 from this i hi
  induction k with
  | zero => intro j _;rw [expand,cW]
  | succ k ih =>
    intro j hj
    have hj' : j ≠ l := fun t => h (t ▸ hj)
    rw [expand,cW',pin,ite_eq_right hj',map_zero,zero_add,map_sum]
    simp only [cE]
    rw [sum_eq_zero (fun u hu => by rw [ih u hu,mul_zero]),mul_zero]

theorem diag (hi : l ∈ s) : g.B s l l = g.W l := by
  rw [B,expand,pin,ite_eq_left rfl,map_one,mul_add,mul_one,mul_sum]
  rw [sum_eq_zero,add_zero]
  intro j hj
  rw [mul_left_comm]
  have hb : g.F s (pin l) j = g.F s (pin j) l := g.reverse s hj hi
  rw [hb,starts g _ _ _ (W_nil g l),mul_zero]

end
end MarbleWalk.Sweep.Track
