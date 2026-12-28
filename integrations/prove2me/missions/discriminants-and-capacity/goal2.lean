import Definitions.Def_Prove2MePlaneDiscriminant

open Prove2MePlaneDiscriminant

theorem Prove2MePlaneDiscriminant.connected_upper (E : Set ℂ) (hE : IsCompact E) (hc : IsConnected E) (n : ℕ) (hn : 2 ≤ n) :
    discriminant E n ≤ 16^n * (n : ℝ)^n * capacity E ^ (n*(n-1)) := by sorry
