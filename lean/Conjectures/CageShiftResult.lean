import Conjectures.CageShiftCard
import Conjectures.CageShiftPath
import Conjectures.CageShiftSquare

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

theorem slide (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 3 ≤ d) (le : j+1 ≤ r)
    {k : ℕ} {w z : V} (t : G.Walk w x) (p : G.Walk x y) (q : G.Walk x z)
    (len : t.length+k = j) (lp : p.length = k) (lq : q.length = k)
    (rp : Walk.Reduced (t.append p)) (rq : Walk.Reduced (t.append q))
    (out : w ∉ around G (bad G r D j) k) : D w y = D w z := by
  induction k generalizing w y z with
  | zero =>
    rw [← SimpleGraph.Walk.eq_of_length_eq_zero lp,← SimpleGraph.Walk.eq_of_length_eq_zero lq]
  | succ k ih =>
    obtain ⟨u,p,e,rfl,lp'⟩ := cut lp
    obtain ⟨v,q,f,rfl,lq'⟩ := cut lq
    obtain ⟨a,edge,nep,neq⟩ := common hd reg w (t.append (p.concat e)).snd (t.append (q.concat f)).snd
    have out' := out_step out edge
    have good : a ∉ bad G r D j := fun h => out' (inner _ _ _ h)
    obtain ⟨left,rp'⟩ := pull hg le t p e (by omega) rp edge nep good
    obtain ⟨right,rq'⟩ := pull hg le t q f (by omega) rq edge neq good
    rw [left,right]
    exact ih (t.cons edge) p q (by rw [SimpleGraph.Walk.length_cons]; omega) lp' lq' rp' rq' out'

def Radial (G : SimpleGraph V) (D : Matrix V V ℝ) (j : ℕ) (x : V) : Prop :=
  ∀ y z, Segment G j x y → Segment G j x z → D x y = D x z

theorem radial (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 3 ≤ d)
    (le : j+1 ≤ r) (out : x ∉ excluded G r D j) : Radial G D j x := by
  rintro y z ⟨p,lp,rp⟩ ⟨q,lq,rq⟩
  exact slide hg reg hd le .nil p q (Nat.zero_add j) lp lq rp rq out

theorem few_nonradial (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 3 ≤ d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ) (integ : ∀ x y, ∃ n : ℤ, D x y = n)
    {M : ℝ} (rows : ∀ x, ∑ y, |D x y| ≤ M) (k : ℕ) (le : j+1+2*k ≤ r) :
    (↑(d-1:ℕ) : ℝ)^k * (univ.filter fun x => ¬ Radial G D j x).card ≤
      ((d:ℝ)+1)^j * (2 * d * Fintype.card V * M) := by
  have sub : (univ.filter fun x => ¬ Radial G D j x) ⊆ excluded G r D j := by
    intro x hx
    by_contra out
    exact (mem_filter.mp hx).2 (radial hg reg hd (by omega : j+1 ≤ r) out)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) (by positivity)).trans
    (excluded_bound hg reg comm integ rows k le)
end
end MooreGap.Cage.Shift
