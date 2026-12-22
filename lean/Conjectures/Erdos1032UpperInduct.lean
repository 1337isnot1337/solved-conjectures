import Conjectures.Erdos1032UpperBranch
import Conjectures.Erdos1032UpperLevel

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}


/-- Divide the witness family at two conflicting preferred choices.
Each nonpreferred branch loses at least k units of potential. If a full
list has a singleton neighbor, two witnesses instead suffice to pay for
a reduction of one unit. -/
theorem witness_price {I : Finset (ID n)} (pn : 0 < n) (no : ¬G.Colorable 3) (pk : 0 < k)
    (deg : ∀ x, 2*k ≤ G.degree x) (e : Errors G I f) :
    I.card ≤ price n k (mass I f) := by
  have base := price_base n k (mass I f)
  by_cases small : I.card ≤ 3*(4*n+2)
  · omega
  by_cases stable : Stable G I f
  · obtain ⟨p,ok,h⟩ := preferred_exists stable (card_pos.mp (by omega)) deg
    have branch (U) (s : U ⊆ I) (step : mass U f + k ≤ mass I f) :
        U.card ≤ price n k (mass I f) / 9 :=
      (witness_price pn no pk deg (e.sub s)).trans (price_factor _ pk step)
    have bound := cover_bound e (lt_of_not_ge small) no ok h branch
    have size : 3 ≤ n := by
      by_contra! hn
      have c := card_le_univ I
      rw [show Fintype.card (ID n) = n*n by simp [ID]] at c
      have := Nat.mul_le_mul hn.le hn.le
      omega
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < I.card by omega)
    have low (x : Fin n) (_ : x ∈ univ) : 1 ≤ (palette I f x).card :=
      card_pos.mpr ⟨_,avail m f x⟩
    have lower : n ≤ mass I f := by
      simpa [mass] using sum_le_sum low
    have cost : 2*mass I f+24*n ≤ price n k (mass I f) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    omega
  obtain ⟨J,sub,lt,bound⟩ := reduce e stable
  exact bound.trans ((Nat.add_le_add (witness_price pn no pk deg (e.sub sub)) le_rfl).trans
    (price_strict _ _ lt))
termination_by mass I f
decreasing_by all_goals omega

theorem count (pn : 0 < n) (no : ¬G.Colorable 3) (pk : 0 < k)
    (deg : ∀ x, 2*k ≤ G.degree x) (e : Errors G I f) :
    I.card ≤ 30*n*9^(3*n/k) :=
  (witness_price pn no pk deg e).trans (price_upper _ _ _)
end
end Erdos1032.Upper
