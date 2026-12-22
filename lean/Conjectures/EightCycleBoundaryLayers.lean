import Conjectures.EightCycleBoundaryCard

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

theorem sum_layers {I : Type} (s : Finset I) (f g : I → ℕ) {n : ℕ}
    (h : ∀ i ∈ s, f i ≤ n) :
    ∑ i ∈ s, f i * g i = ∑ j ∈ range n, ∑ i ∈ s.filter (fun i => j < f i), g i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  have eq : (range n).filter (fun j => j < f i) = range (f i) := by
    ext j
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun e => lt_of_lt_of_le e (h _ hi)
  rw [← sum_filter,eq,sum_const,smul_eq_mul,card_range]

def level (R : A → B → Prop) (j : ℕ) := (active R).filter fun x => j < (links R x).card

theorem sum_levels (h : Degrees S t D) :
    ∑ i ∈ range (D*t^64), (level S i).card = (arcs S).card := by
  have e := sum_layers (active S) (fun x => (links S x).card) (fun _ => 1)
    (n:=D*t^64) (fun x _ => h x)
  simpa only [level,mul_one,sum_const,smul_eq_mul,sum_links] using e.symm

theorem level_rectangle (S : A → B → Prop) (i j : ℕ) :
    ((arcs S).filter (fun p => i < (links S p.1).card)).filter
        (fun p => j < (links (flip S) p.2).card) =
      rect S (level S i) (level (flip S) j) := by
  ext p
  simp only [level,mem_filter,arc_iff,mem_rect]
  exact ⟨fun h => ⟨⟨left_live h.1.1,h.1.2⟩,⟨right_live h.1.1,h.2⟩,h.1.1⟩,
    fun h => ⟨⟨h.2.2,h.1.2⟩,h.2.1.2⟩⟩

theorem weighted (d : Degrees S t D) (d' : Degrees (flip S) t D) :
    ∑ p ∈ arcs S, (links S p.1).card * (links (flip S) p.2).card =
      ∑ i ∈ range (D*t^64), ∑ j ∈ range (D*t^64),
        (rect S (level S i) (level (flip S) j)).card := by
  rw [sum_layers (arcs S) (fun p => (links S p.1).card)
    (fun p => (links (flip S) p.2).card) (n:=D*t^64) (fun p _ => d p.1)]
  refine sum_congr rfl (fun i _ => ?_)
  have e := sum_layers ((arcs S).filter (fun p => i < (links S p.1).card))
    (fun p => (links (flip S) p.2).card) (fun _ => 1)
    (n:=D*t^64) (fun p _ => d' p.2)
  simpa only [mul_one,sum_const,smul_eq_mul,level_rectangle] using e

end
end EightCycle.Boundary
