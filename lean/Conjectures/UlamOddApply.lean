import Conjectures.UlamOddErrors
import Conjectures.UlamOddSmallSource
import Conjectures.UlamOddPatchDense
import Conjectures.UlamOddFinishFinal

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

open Align
variable {t : ℝ} (s : Window d n t) {T : Finset (Fin n)}
include s

theorem Window.small_case {A B : System (Fin n)} {x c : ℝ}
    (a : Uniform (arity d) A) (b : Uniform (arity d) B)
    (left : (n:ℝ)^d*t^(d+1) ≤ 2*A.card) (right : (n:ℝ)^d*t^(d+1) ≤ 2*B.card)
    (enough : rules (arity d) * n^d * (arity d*petals d n)^(d+1) < A.card)
    (stop : Stop (arity d) (petals d n) A B T)
    (lim : T.card ≤ arity d * height n t) (hh : h ≤ height n t)
    (cost : x*(1+2*(d:ℝ)^2) ≤ c*t*log n) (height : h = ⌈x/denom d n t⌉₊)
    (align : ∀ {z : ℝ}, 1 ≤ z → z ≤ (log n)^(budget d) →
      ∀ {Q R : System (Fin n)} {l : Finset (Fin n) → Finset (Fin n)},
      Source d (coeff d) t Q → Target d (budget d) (coeff d) t z R l →
        Embed.Found Q R l (c*t*log n/(denom d n t + 2*log z))) :
    Hit B A h := by
  have av : Available A d (petals d n) := by
    by_contra no
    exact enough.not_ge (balanced a (d := d) (by unfold arity; omega) le_rfl no)
  let Q := cores B T d (floorSize d n)
  have size : t^(d+1) ≤ 4*(Q.card:ℝ) := s.coresLarge b stop av lim right
  have uni : Uniform (d+1) Q := fun e he => (cores_mem.mp he).1.2
  have sub (e) (he : e ∈ Q) : e ⊆ T := (cores_mem.mp he).1.1
  have price0 : (0:ℝ) ≤ price d := by positivity
  have src := source (show 1 ≤ d by have := s.hd; omega) uni sub s.positive size
    (C := coeff d) (by unfold coeff; linarith only [price0,pow_nonneg (Nat.cast_nonneg (α:=ℝ) (arity d)) (d+1)]) lim
    (by unfold coeff; linarith only [price0])
  let bnd := (arity d*petals d n)^d
  have big (e) (he : e ∈ Q) : (d*bnd+arity d*h)*n^(d-1) < (outside B T e).card := by
    exact_mod_cast (s.dense hh).trans_le (cores_mem.mp he).2
  have tp := s.positive
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < Q.card by
    have : 0 < (Q.card:ℝ) := by linarith only [size,pow_pos tp (d+1)]
    exact_mod_cast this)
  have p : 0 < petals d n := lt_of_lt_of_le (by unfold arity; omega) s.pbig
  have le : petals d n ≤ bnd := by
    have l : petals d n ≤ arity d*petals d n :=
      Nat.le_mul_of_pos_left _ (by unfold arity; omega)
    exact l.trans (le_self_pow₀ (p.trans_le l) (by have := s.hd; omega))
  have raw : d*petals d n*n^(d-1) < (outside B T e).card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left d le).trans (Nat.le_add_right _ _))) (big _ he)
  exact finish s.hd a b (Nat.zero_le _ |>.trans_lt enough) left
    (cap a b stop p (uni e he) raw) s.light s.labels src sub big cost height
    (by intro z lo hi R l target; exact align lo hi src target)

end Low

end
end Ulam.Odd
