import Conjectures.CageGraphOrder
import Conjectures.CageGraphTrace
import Conjectures.CageGraphMatrix

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

open Filter

theorem of_girth {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ m : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, d ≤ G.degree v) →
      ↑(2*(m+1):ℕ) ≤ G.egirth → (Fintype.card V:ℝ) < 2*T d m + slack d m →
      Data G d m := by
  filter_upwards [eventually_ge_atTop 8] with m hm V _ _ _ G _ mind girth near
  have one : 1 ≤ d := by omega
  have reg := regular_of_girth hd hm mind girth near
  have ge : 2*(T d m:ℝ) ≤ Fintype.card V := by exact_mod_cast moore_girth one mind girth
  have sz : |(Fintype.card V:ℝ) - 2*T d m| ≤ slack d m := by
    rw [abs_of_nonneg (sub_nonneg.mpr ge)]
    linarith
  exact ⟨reg,sz,diag_girth one reg girth,
    fun u => row_error one reg sz u (Or.inl (le_girth one reg girth u))⟩

theorem of_diam {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ m : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d) →
      G.IsBipartite → G.ediam ≤ ↑(m+1:ℕ) → 2*(T d m:ℝ) < Fintype.card V + slack d m →
      Data G d m := by
  filter_upwards [eventually_ge_atTop 8] with m hm V _ _ _ G _ maxd bip diam near
  have one : 1 ≤ d := by omega
  have le : (Fintype.card V:ℝ) ≤ 2*T d m := by exact_mod_cast moore_diam one maxd bip diam
  obtain ⟨c⟩ := bip
  have reg := regular_of_diam hd hm maxd c diam near
  have sz : |(Fintype.card V:ℝ) - 2*T d m| ≤ slack d m := by
    rw [abs_of_nonpos (sub_nonpos.mpr le)]
    linarith
  exact ⟨reg,sz,diag_diam hd hm reg c diam near,
    fun u => row_error one reg sz u (Or.inr (ge_diam one reg c diam u))⟩

end
end MooreGap.Cage.Graph
