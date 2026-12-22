import Definitions.Def_Prove2MeRosaHub

open scoped Classical
open Filter Topology

open Prove2MeRosaHub

theorem Prove2MeRosaHub.linear (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, p i ≤ 2*i)
    (m : ℕ) (hm : m = ((Finset.range n).filter fun i => p i ≠ 0).card)
    (hpos : 1 ≤ m) (hn : 50*m + 49 ≤ n) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ Set.InjOn f (Set.Iic (2*n)) ∧
      (∀ i ≤ 2*n, f i ≤ if n % 4 < 2 then 3*n else 3*n+1) ∧
      (edges p n).image (fun e => Nat.dist (f e.1) (f e.2)) = goalSet n := by sorry
