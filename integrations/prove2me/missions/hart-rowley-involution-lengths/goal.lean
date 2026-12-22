import Definitions.Def_Prove2MeHartRowleySigned

open scoped Classical
open Filter Topology

open Prove2MeHartRowleySigned

theorem Prove2MeHartRowleySigned.class_profile (m a b : ℕ) :
    oneMode (fun j => count (2*m+a+b) a b (2*j + (m+b)%2)) := by sorry
