import Conjectures.UlamOddHighSizes
import Conjectures.UlamOddHighCap
import Conjectures.UlamOddHighLinks
import Conjectures.UlamOddBasis
import Conjectures.UlamOddSpread

/-! A large vertex link requires many available sizes, including d. The size classification applies to the other system. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

theorem vertex_kernel (hd : 2 ≤ d) (b : Uniform (arity d) B) (x : Fin n) (p : 0 < h)
    (big : rules (2*d)*n^d*(arity d*h)^d < degree B x) :
    d ∈ sizes B (arity d) h := by
  have u : Uniform (2*d) (around B {x}) := by
    have a := b.around {x}
    simpa [arity] using a
  have good : Available (around B {x}) (d-1) h := by
    by_contra no
    have low := balanced (d:=d) u (by omega) (by omega) no
    rw [around_card,single,Nat.sub_add_cancel (by omega : 1 ≤ d)] at low
    exact big.not_ge (low.trans (by unfold arity; gcongr; omega))
  obtain ⟨T,len,M,sub,mat,cap⟩ := good
  have out : x ∉ T := by
    obtain ⟨e,he⟩ := card_pos.mp (p.trans_le cap)
    exact fun hit => disjoint_singleton_right.mp (mem_around.mp (mem_around.mp (sub he)).2).1 (mem_union_right e hit)
  refine mem_sizes.mpr ⟨by unfold arity; omega,insert x T,?_,M,?_,mat,cap⟩
  · rw [card_insert_of_notMem out,len]
    omega
  rwa [around_union (disjoint_singleton_left.mpr out),union_singleton] at sub

theorem classify (hd : 2 ≤ d) (a : Uniform (arity d) A) (b : Uniform (arity d) B)
    (no : ¬ Hit A B h) (ph : 0 < h) (room : arity d*h ≤ n)
    (zero : 0 ∈ sizes A (arity d) h)
    (big : rules (arity d)*n^(d-1)*(arity d*h)^(d+2) < A.card)
    (x : Fin n) (large : rules (2*d)*n^d*(arity d*h)^d < degree B x) :
    sizes A (arity d) h = range d ∧ ∀ i < d, i ∉ sizes B (arity d) h := by
  have cap := choices a b no
  have more : d < (sizes B (arity d) h).card := by
    refine dense_sizes b x h (by simpa using room) ?_
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt ?_ large
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (rules_pos _)
  have dB := vertex_kernel hd b x ph large
  have bound : (sizes A (arity d) h).card ≤ d := by
    change _ + _ ≤ 2*d+1 at cap
    omega
  have dn : d ∉ sizes A (arity d) h := fun mem => no (share a b mem dB)
  obtain ⟨cl,ex,mo,fi,closed,g⟩ := large_closure a hd big
  have r : Rules d (sizes A (arity d) h) cl := ⟨bound,dn,zero,ex,mo,fi,closed,g⟩
  have eq := r.sizes_eq hd (Fintype.card_fin _)
  exact ⟨eq,fun j lo miss => no (share a b (by rw [eq]; exact mem_range.mpr lo) miss)⟩

end
end Ulam.Odd.High
