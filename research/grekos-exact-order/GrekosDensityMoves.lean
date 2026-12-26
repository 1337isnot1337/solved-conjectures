import GrekosDensityReflect
import GrekosDensityPairs
import GrekosDensityCandidate
import GrekosDensityScale

/-! The operations on retained arrays, with the tuple sides fixed throughout. -/
namespace GrekosDensity
open GrekosOrderGrowth.Uniform GrekosGroupOrders

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ}
  {T A : Set H} {pool : Finset H} {S : Fin n → Finset H}

/-- Double reflection and one insertion with either sign by the pair count. -/
theorem moves_of_pool (hm : 2 ≤ m) (hn : 0 < n) (hyp : Hyp T A m pool)
    (sz : 2*m*G m ≤ pool.card) (hS : GoodSides T A m n (N m) S) :
    Moves pool A m S := by
  have hr := reflect_rows (α := Row H n) hm hyp sz (guardSet pool S)
  constructor
  · intro f hf
    let M : Row H n → Finset (Grid m) := fun _ => Finset.univ
    obtain ⟨y,U,hU,hu,hf'⟩ := hr (Fintype.piFinset S) M f
      (fun t ht w _ => hf t ht w)
    obtain ⟨z,V,hV,hv,hf''⟩ := hr U M (fun t w => y - f t w)
      (fun t ht w hw => (hf' t ht w hw).1)
    rw [hS.size] at hu
    refine ⟨z - y,V,M,hV.trans hU,start_density hm hu hv,?_,?_⟩
    · intro t _
      exact ⟨Finset.univ_nonempty, Nat.zero_le _⟩
    · intro t ht w hw
      dsimp only
      rw [show z - y + f t w = z - (y - f t w) by abel]
      exact hf'' t ht w hw
  · intro j loss loss' f I v hj hlo hhi hp hv hstep act
    obtain ⟨z,U,M,hU,hu,hM,hf⟩ := act
    have hp' : Positive I (fun t w => z + f t w) := by
      intro t w i hi c
      rw [add_assoc, hp t w i hi c, ← add_assoc]
    obtain ⟨c,V,M',hc,hV,hpairs,hM',hrep⟩ :=
      candidate hS hm (fiber_pairs hm hS.1) hlo hU hM hf hp' hstep (pair_ready hm hn hhi hj hu)
    obtain ⟨y,W,hW,hw,hgood⟩ := add_rows hm hyp sz (guardSet pool S) V M'
      (fun t w => z + f t w) v hc hrep (fun t ht w _ => hv t (hU (hV ht)) w)
    have good : Valid (guardSet pool S) A m W M' (fun t w => y + z + (f t w - v t w)) := by
      intro t ht w h
      dsimp only
      rw [show y + z + (f t w - v t w) = y + (z + f t w) - v t w by abel]
      exact hgood t ht w h
    constructor
    · exact ⟨y + z,W,M',hW.trans (hV.trans hU),pair_density hm hn hhi hu hpairs (by omega),
        fun t ht => hM' t (hW ht),good⟩
    obtain ⟨r,X,hX,hx,neg⟩ := hr W M' (fun t w => y + z + (f t w - v t w))
      (fun t ht w hw' => (good t ht w hw').1)
    refine ⟨r - (y + z),X,M',hX.trans (hW.trans (hV.trans hU)),
      pair_density hm hn hhi hu hpairs (by omega),fun t ht => hM' t (hW (hX ht)),?_⟩
    intro t ht w h
    dsimp only
    rw [show r - (y + z) + -(f t w - v t w) = r - (y + z + (f t w - v t w)) by abel]
    exact neg t ht w h

end GrekosDensity
