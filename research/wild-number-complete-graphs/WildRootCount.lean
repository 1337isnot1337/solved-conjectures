import WildRootSums
import WildRootCharge
import WildRootOutside
import WildRootFull

/-! # At least seventy-one rainbow five-sets through any prescribed point -/

namespace WildFour.Factorization.Rooted
open Finset

private theorem finish {R P r N T F H B h C : ℕ}
    (pairs : 315 ≤ P + 6 * r) (moment : 3 * T + N = P + 6 * F)
    (one : 210 + 21 * r + N + B ≤ 3 * R + 4 * F)
    (both : 7 * P + 2 * F + 60 * r + 2 * N + 3 * H + 7 * B ≤ 9 * R + 6 * T + 1050)
    (groups : 12 * C ≤ 11 * h + 7 * B + 3 * H + F)
    (large : 6 * h ≤ N + 9 * r) (links : T ≤ 2 * C + 90)
    (leaves : 12 * C ≤ 2 * N + 3 * r + 3 * F + 9 * h) : 71 ≤ R := by
  by_contra! small
  let s := N + 9 * r - 6 * h
  let L := 2 * C + 90 - T
  let J := P + 6 * r - 315
  have hs : 6 * h + s = N + 9 * r := by omega
  have hl : T + L = 2 * C + 90 := by omega
  have hj : 315 + J = P + 6 * r := by omega
  have slack : 7 * J + F + h + 2 * s + 6 * L ≤ 15 := by omega
  have lower : 6 * h + 12 * r + s ≤ 4 * F := by omega
  have opposite : 90 + 9 * F + 6 * L + 21 * r + 2 * J ≤ 33 * h + 4 * s := by omega
  have left : 360 + 192 * r + 24 * L + 8 * J ≤ 78 * h + 7 * s := by omega
  have right : 10 * h + 9 * s + 12 * r + 24 * L + 28 * J ≤ 60 := by omega
  have zero : r = 0 ∧ L = 0 ∧ J = 0 ∧ s ≤ 1 := by omega
  have exactP : P = 315 := by omega
  have exactS : s = 0 := by omega
  omega

/-- Every point of a one-factorized complete graph on 16 vertices
belongs to at least 71 five-sets whose ten edges have distinct colours. -/
theorem rainbow_through {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) (nv : Fintype.card V = 16) :
    71 ≤ ((F.rainbowFives univ).filter fun W => z ∈ W).card := by
  classical
  rw [← clear_zero F z]
  obtain ⟨P,p,t,one,both⟩ := weighted F z nv
  apply finish p t one both (group_strong F z) (full_bound F z nv) (triangles_bound F z nv)
  have := leaf_bound F z
  have := outside_bound F z
  omega

end WildFour.Factorization.Rooted
