import Definitions.Def_Prove2MeTypicalDeletion

open Prove2MeTypicalDeletion

theorem Prove2MeTypicalDeletion.sharp_order (G : Type*) [AddCommGroup G] [Infinite G] (h : ℕ) (hh : 2 ≤ h) :
    IsLeast {b : ℕ | typical G h b} (2 * h - 1) := by sorry
