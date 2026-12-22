import Conjectures.ABSSPartNeighbors

namespace ABSS
open ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : Board V} {B d q : ℝ}

theorem initial_strong (G : Board V) {B d q : ℝ} (hn : 5 ≤ Fintype.card V)
    (hb : 0 ≤ B) (hd : 0 ≤ d) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (deg : ∀ x, ((univ.filter (G.R x)).card:ℝ) ≤ d)
    (size : ∀ A, ((G.group A).card:ℝ) ≤ 2*B)
    (large : ∀ x, B ≤ ((G.group (G.g x)).card:ℝ))
    (low : ∀ x, ((univ.filter (G.L x)).card:ℝ) ≤ q*Fintype.card V/10)
    (room : 8*(2*B+1)*((2*B+1)*(2*B*d))*risk q B ≤ 1) :
    ∃ σ : Perm V, ∀ i A, G.linked (G.g i) A →
      (((G.group A).filter (fun y => G.L (σ i) (σ y))).card:ℝ) ≤ q*(G.group A).card := by
  obtain ⟨σ,h⟩ := (trial_tests (G:=G) size large deg hb hd).simultaneous hn hq hq'
    (show cap G.L q from low) (by positivity) (by positivity) room
  exact ⟨σ,fun i A e => h (i,A) (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

theorem initial (G : Board V) {B d q : ℝ} (hn : 5 ≤ Fintype.card V)
    (hb : 0 ≤ B) (hd : 0 ≤ d) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (deg : ∀ x, ((univ.filter (G.R x)).card:ℝ) ≤ d)
    (size : ∀ A, ((G.group A).card:ℝ) ≤ 2*B)
    (large : ∀ x, B ≤ ((G.group (G.g x)).card:ℝ))
    (low : ∀ x, ((univ.filter (G.L x)).card:ℝ) ≤ q*Fintype.card V/10)
    (room : 8*(2*B+1)*((2*B+1)*(2*B*d))*risk q B ≤ 1) :
    ∃ σ : Perm V, ∀ i A, G.linked (G.g i) A →
      (((G.group A).filter (fun y => G.L (σ i) (σ y))).card:ℝ) ≤ 2*q*B := by
  obtain ⟨σ,h⟩ := initial_strong G hn hb hd hq hq' deg size large low room
  refine ⟨σ,fun i A e => (h i A e).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (size A) hq]
end
end ABSS
