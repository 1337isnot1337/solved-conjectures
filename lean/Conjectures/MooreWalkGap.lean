import Conjectures.MooreWalkBound
import Conjectures.MooreWalkPath

/-! Every graph close enough to a Moore bound is regular. -/

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ}

theorem volume_regular (reg : G.IsRegularOfDegree d) (k : ℕ) (u : V) :
    volume G k u = M d k := by
  have a := volume_max (G:=G) (d:=d) (fun v => (reg v).le) k u
  have b := volume_min (G:=G) (d:=d) (fun v => (reg v).ge) k u
  rw [reg u] at a b
  exact a.antisymm b

theorem volume_girth (girth : ↑(2*k+1:ℕ) ≤ G.egirth) (u : V) :
    volume G k u ≤ Fintype.card V := by
  simpa [volume] using sum_le_sum (s := univ) (fun v _ => girth_le_one girth u v)

theorem volume_diam (diam : G.ediam ≤ ↑k) (u : V) :
    Fintype.card V ≤ volume G k u := by
  simpa [volume] using sum_le_sum (s := univ) (fun v _ => diam_one_le diam u v)

private theorem series_le (d : ℕ) (hk : 2 ≤ k) :
    d - 2 ≤ ∑ j ∈ range k, (d-1)^j := by
  have one := single_le_sum (f := fun j => (d-1)^j) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show 1 < k from hk))
  rw [pow_one] at one
  omega

theorem regular_girth (hk : 2 ≤ k) (mind : ∀ v, d ≤ G.degree v)
    (girth : ↑(2*k+1:ℕ) ≤ G.egirth) (near : Fintype.card V < M d k + (d-2)) :
    G.IsRegularOfDegree d := by
  intro u
  by_contra ne
  have bigger : d+1 ≤ G.degree u := (mind u).lt_of_ne (Ne.symm ne)
  have low := ((Nat.add_le_add_left (Nat.mul_le_mul_right _ bigger) 1).trans
    (volume_min mind k u)).trans (volume_girth girth u)
  rw [add_mul,one_mul] at low
  unfold M at near
  have h := series_le d hk
  omega

theorem regular_diam (hk : 2 ≤ k) (maxd : ∀ v, G.degree v ≤ d)
    (diam : G.ediam ≤ ↑k) (near : M d k < Fintype.card V + (d-2)) :
    G.IsRegularOfDegree d := by
  intro u
  by_contra ne
  have smaller : G.degree u+1 ≤ d := (maxd u).lt_of_ne ne
  have low := (volume_diam diam u).trans (volume_max maxd k u)
  have extra := Nat.mul_le_mul_right (∑ j ∈ range k, (d-1)^j) smaller
  rw [add_mul,one_mul] at extra
  unfold M at near
  have h := series_le d hk
  omega

variable [Nonempty V]

theorem moore_girth (mind : ∀ v, d ≤ G.degree v) (girth : ↑(2*k+1:ℕ) ≤ G.egirth) :
    M d k ≤ Fintype.card V := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (mind u)) 1).trans
    (volume_min mind k u)).trans (volume_girth girth u)

theorem moore_diam (maxd : ∀ v, G.degree v ≤ d) (diam : G.ediam ≤ ↑k) :
    Fintype.card V ≤ M d k := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact ((volume_diam diam u).trans (volume_max maxd k u)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (maxd u)) 1)

end
end MooreGap.Walk
