import Conjectures.ABSSPartLabels
import Conjectures.ABSSSize

namespace ABSS
open ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : Board V} {B d q : ℝ}

def Board.relabel (G : Board V) (σ : Perm V) : Board V where
  g := G.g
  R := G.R
  L := fun x y => G.L (σ x) (σ y)
  rs := G.rs
  ls := fun h => G.ls h
  ri := G.ri
  li := fun x => G.li (σ x)
  tri := G.tri.imp_left fun e => e.imp_right fun h {_ _ _} a b c => h a b c

theorem initial_shape (G : Board V) {B d q : ℝ} (hn : 5 ≤ Fintype.card V)
    (hb : 0 ≤ B) (hd : 0 ≤ d) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (deg : ∀ x, ((univ.filter (G.R x)).card:ℝ) ≤ d)
    (size : ∀ A, ((G.group A).card:ℝ) ≤ 2*B)
    (large : ∀ x, B ≤ ((G.group (G.g x)).card:ℝ))
    (low : ∀ x, ((univ.filter (G.L x)).card:ℝ) ≤ q*Fintype.card V/10)
    (room : 8*(2*B+1)*((2*B+1)*(2*B*d))*risk q B ≤ 1) :
    ∃ σ : Perm V, Shape (G.relabel σ) B d (2*q*B) := by
  obtain ⟨σ,h⟩ := initial G hn hb hd hq hq' deg size large low room
  exact ⟨σ,by positivity,hd,deg,h,size,large⟩
end
end ABSS
