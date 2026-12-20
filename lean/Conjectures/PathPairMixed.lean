import Conjectures.PathPairResources

namespace PathPair.Main
open Finset Real PCF
open scoped Classical
noncomputable section

variable {d b : ℕ} {q : Fin d → ℕ}

def exchange (j : ℕ) (z : Port q b × Port q b) : Port q b × Port q b :=
  ((splice j z.1.1 z.2.1,z.1.2),(splice j z.2.1 z.1.1,z.2.2))

theorem exchange_twice (j : ℕ) : Function.Involutive (exchange (q:=q) (b:=b) j) := by
  rintro ⟨⟨x,a⟩,y,c⟩
  change ((splice j (splice j x y) (splice j y x),a),
    (splice j (splice j y x) (splice j x y),c)) = ((x,a),(y,c))
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;> funext k <;>
    by_cases h : k.val < j <;> simp [splice,h]

theorem first_law {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (f : X → Prop) :
    prob (fun z : X × Y => f z.1) = prob f := by
  rw [prob,avg_prod,prob]
  congr 1
  funext x
  exact avg_const (S:=Y) (if f x then 1 else 0)

theorem first_uniform {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] (x : X) :
    prob (fun z : X × Y => z.1 = x) = (Fintype.card X:ℝ)⁻¹ := by
  rw [first_law (fun z => z = x)]
  simp [prob,avg_eq]

theorem last_uniform {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] (y : Y) :
    prob (fun z : X × Y => z.2 = y) = (Fintype.card Y:ℝ)⁻¹ := by
  exact (prob_equiv (Equiv.prodComm X Y) (fun z => z.1 = y)).trans (first_uniform y)

/-- Swapping prefixes of equal length in a pair of words preserves the uniform law. -/
theorem mixed_uniform [Nonempty (Word q)] [NeZero b] (j : ℕ) (w : Word q) :
    prob (fun z : Port q b × Port q b => splice j z.1.1 z.2.1 = w) =
      (Fintype.card (Word q):ℝ)⁻¹ := by
  refine (prob_equiv (exchange_twice j).toPerm (fun z => z.1.1 = w)).trans ?_
  rw [first_law (fun z : Port q b => z.1 = w)]
  exact first_uniform (Y:=Fin b) w

end
end PathPair.Main
