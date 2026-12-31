import WildThirdPlacement
import Mathlib.Algebra.BigOperators.Fin

/-!
# Charging a subset to all marked placements

The placements coming from good pairs need only inject into
the weighted list. No independence between colours is required.
-/

namespace WildExchange.Teams.Third
open Finset

variable {S : Type*} (G : Finset S)

structure Assigned (l : List (ℕ × Record)) (p : S → Record) where
  slot : S → Fin l.length
  values : ∀ s ∈ G, p s = (l.get (slot s)).2
  counts : ∀ i, (G.filter fun s => slot s = i).card ≤ (l.get i).1

private theorem total (l : List (ℕ × Record)) (z : ℕ) :
    over z (prices l) =
      ∑ i : Fin l.length, (l.get i).1 * ((l.get i).2.adjusted - z) := by
  let f := fun a : ℕ × Record => a.1 * (a.2.adjusted - z)
  have h : over z (prices l) = (l.map f).sum := by
    simp only [over,prices,List.map_map,Function.comp_def,f]
  rw [h,← Fin.sum_ofFn]
  have e : List.ofFn (fun i => f (l.get i)) = l.map f := by
    change List.ofFn (f ∘ l.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  exact congrArg List.sum e.symm

variable {G} {l : List (ℕ × Record)} {p : S → Record}

private theorem tail_cost (a : Assigned G l p) (z : ℕ) :
    ∑ s ∈ G, ((p s).adjusted - z) ≤ over z (prices l) := by
  rw [total,← sum_fiberwise G a.slot]
  apply sum_le_sum
  intro i _
  let f := (l.get i).2.adjusted-z
  have h : ∀ s ∈ G.filter (fun t => a.slot t = i), (p s).adjusted-z = f := by
    intro s hs
    obtain ⟨u,v⟩ := mem_filter.mp hs
    rw [a.values s u,v]
  rw [sum_congr rfl h,sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right f (a.counts i)

private theorem round (g : ℕ) (pos : 0 < g) (u : List (ℕ × ℕ)) :
    g * level g u + over (level g u) u ≤ g * ((bound g u + 64000)*fillings) := by
  let x := g * level g u + over (level g u) u
  let y := g * fillings
  have hy : 0 < y := Nat.mul_pos pos (by decide)
  let k := (x+(y-1))/y
  have h : x + (y-1) < (k+1)*y := by
    exact (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul] at h
  have b : k ≤ bound g u + 64000 := by
    change k ≤ k - 64000 + 64000
    omega
  calc
    x ≤ k*y := by omega
    _ ≤ (bound g u + 64000)*y := Nat.mul_le_mul_right _ b
    _ = _ := by unfold y; ring

private theorem grow {g n x e w : ℕ} (pos : 0 < g) (large : g ≤ n)
    (h : g*x+e ≤ g*w) : n*x+e ≤ n*w := by
  have a : x ≤ w := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) h) pos
  have b := Nat.mul_le_mul_left (n-g) a
  have := Nat.mul_le_mul_right w large
  rw [Nat.sub_mul,Nat.sub_mul] at b
  omega

theorem assigned_bound (a : Assigned G l p) {g : ℕ}
    (pos : 0 < g) (large : g ≤ G.card) :
    ∑ s ∈ G, (p s).adjusted ≤ G.card * ((bound g (prices l) + 64000)*fillings) := by
  let z := level g (prices l)
  have le : ∀ s ∈ G, (p s).adjusted ≤ z + ((p s).adjusted-z) := fun _ _ => by omega
  have h := sum_le_sum le
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h
  exact h.trans ((Nat.add_le_add_left (tail_cost a z) _).trans
    (grow pos large (round g pos (prices l))))

end WildExchange.Teams.Third
