import Conjectures.YanPengPlaceAssignments

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

namespace Place
variable {ι V : Type} [DecidableEq ι] {D S : Finset ι} {m r : ℕ} {x : ι}
  {A : D × Fin m → V} {f₀ f : ι → V}

variable [DecidableEq V]

/-- A union bound for failures witnessed on a set of prescribed indices.
The exponent k is the number of free indices, not the size of a witness. -/
theorem probability [Nonempty (Draw D m)] (ha : Function.Injective A)
    (hs : S ⊆ D) (hr : S.card ≤ r) (f₀ : ι → V)
    {n B δ : ℝ} (hn : 0 < n) (hb : 1 ≤ B) (scale : n ≤ B * (((D.card-r)*m:ℕ):ℝ))
    {M : Graph V} (ht : ∀ T ∈ M, T.card ≤ r) (pr : 1 ≤ r)
    (size : (M.card:ℝ) ≤ δ * n^S.card)
    {E : Draw D m → Prop} (witness : ∀ ω, E ω → ∃ T ∈ M, S.image (sample A f₀ ω) ⊆ T) :
    freq E ≤ δ * ((r:ℝ)^r * B^r) := by
  let H (T : Finset V) (ω : Draw D m) := S.image (sample A f₀ ω) ⊆ T
  have h := (freq_mono witness).trans (freq_union M H)
  refine h.trans ?_
  apply le_of_mul_le_mul_right _ (pow_pos hn S.card)
  rw [sum_mul]
  refine (sum_le_sum (fun T hT => freq_assign ha hs hr f₀ hn.le hb scale (ht T hT) pr)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have p : 0 ≤ B := by linarith
  convert mul_le_mul_of_nonneg_right size
    (show 0 ≤ (r:ℝ)^r * B^r by positivity) using 1
  ring

end Place

end
end YanPengSparsePerfection.Turan
