import Conjectures.UlamOddGain
import Conjectures.UlamOddLocalCap
import Conjectures.UlamOddUnion
import Conjectures.UlamOddAlignDefs

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {A B R Q : System (Fin n)} {T U W : Finset (Fin n)}
  {b z : ℕ} {l : Finset (Fin n) → Finset (Fin n)}

theorem local_hit {J H : System (Fin n)} (a : Uniform d J) (c : Uniform d H)
    (small : (d*(b-1))^d < H.card) (big : d*b*n^(d-1) < J.card) :
    Hit J H b := by
  obtain ⟨I,lt,M,s,mat,len⟩ := High.sunflower c small
  exact share a c (mem_sizes.mpr ⟨lt,dense_sizes a lt big⟩)
    (mem_sizes.mpr ⟨lt,I,rfl,M,s,mat,len.ge⟩)

theorem residual (bB : Uniform (arity d) B) (len : U.card = d+1)
    (big : (d*z + arity d*h)*n^(d-1) < (outside B T U).card)
    (D : Finset (Fin n)) (few : D.card ≤ arity d*h)
    (a : Uniform (arity d) A) (other : W.card = d+1)
    {L : Finset (Fin n)} (many : z ≤ ((around A W).filter (fun f => f ⊆ L)).card)
    (cap : b ≤ z) (min : (d*(b-1))^d < z) :
    Hit (avoid (outside B T U) D) ((around A W).filter (fun f => f ⊆ L)) b := by
  have x := out_uniform bB T U
  have y := a.around W
  rw [other,show arity d-(d+1) = d by unfold arity; omega] at y
  rw [len,show arity d-(d+1) = d by unfold arity; omega] at x
  apply local_hit (fun _ he => x _ (mem_avoid.mp he).1)
    (fun _ he => y _ (mem_filter.mp he).1) (min.trans_le many)
  have bd := big.trans_le (dense_avoid x D)
  rw [add_mul] at bd
  have t := Nat.mul_le_mul_right (n^(d-1)) few
  have k := Nat.mul_le_mul_right (n^(d-1)) (Nat.mul_le_mul_left d cap)
  omega

theorem lift {x y D : ℝ} (hd : 0 < d)
    (a : Uniform (arity d) A) (bB : Uniform (arity d) B)
    (q : Uniform (d+1) Q) (inside : ∀ e ∈ Q, e ⊆ T)
    (big : ∀ e ∈ Q, (d*z + arity d*h)*n^(d-1) < (outside B T e).card)
    (u : Uniform (d+1) R) (pz : 0 < z)
    (ok : ∀ e ∈ R, e ⊆ W ∧ Disjoint (l e) W ∧ (l e).card ≤ d*z ∧
      z ≤ ((around A e).filter (fun f => f ⊆ l e)).card)
    (one : 1 ≤ D) (cost : x*(1+2*(d:ℝ)^2) ≤ y)
    (height : h = ⌈x/D⌉₊) (found : Embed.Found Q R l (y/(D+2*log z))) :
    Hit B A h := by
  obtain ⟨F,f,g,good,dis,size⟩ := found
  obtain ⟨k,pos,cap,large,small⟩ := blossom hd pz
  have goal : h ≤ F.card*k := by rw [height]; exact earn hd pos pz large one cost size
  refine extend_all bB hd (fun e he => q _ (f he)) (fun e he => inside _ (f he))
    (g := g) (W := W) (L := fun e => l (e.map g.toEmbedding))
    (fun e he => (ok _ (good e he)).1) (fun e he => (ok _ (good e he)).2.1) dis ?_ goal
  intro e he D few
  exact residual bB (q _ (f he)) (big _ (f he)) D few a (u _ (good _ he))
    (ok _ (good _ he)).2.2.2 cap small

end Low

end
end Ulam.Odd
