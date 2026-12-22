import Conjectures.MooreLimitBound

/-! Small gaps lead to limiting spectral weights that must be rational.
The first path weight excludes this possibility at the stated radii. -/

namespace MooreGap.Limit
open Filter Real Topology Roots Polynomial
noncomputable section

theorem impossible {k : ℕ} (hk : 4 ≤ k) (ne : k ≠ 5)
    {d : ℕ → ℕ} {r : ℕ → ℝ} {R : ℕ → Multiset ℝ}
    (grow : Tendsto d atTop atTop) (nn : ∀ n, 0 ≤ r n)
    (gap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n ≤ (d n:ℝ)^ε)
    (bound : ∀ n, ∀ x ∈ R n, |F ((d n:ℝ)-1) k x| ≤ r n)
    (size : ∀ᶠ n in atTop, (d n - 1)^(k-1) ≤ (R n).card)
    (tr : ∀ᶠ n in atTop, ∀ j < k, ((R n).map (P ((d n:ℝ)-1) j)).sum +
      P ((d n:ℝ)-1) j (d n) = (((R n).card:ℝ)+1)*(if Even j then 1 else 0))
    (split : ∀ n, ∃ A : Multiset (Finset ℝ), (∀ S ∈ A, Factor.Valid S) ∧
      R n = (A.map Finset.val).sum) : False := by
  obtain ⟨C,b,hC,all⟩ := assignment hk grow nn gap bound
  choose T valid eq using split
  have prop := proportions (sqrt_growth grow) (all.mono fun _ h => h.1)
    (moments hk grow size tr)
  have zero : Tendsto (fun n => C / scale (d n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (sqrt_growth grow)
  apply Factor.irrational hk ne
  refine rational (T:=T) (t:=fun n => scale (d n)) (L:=fun n => log (scale (d n)))
    alpha_rev (mass (by omega)) weight_rev zero (log_small hC nn grow gap) prop ?_
  filter_upwards [all] with n h
  refine ⟨eq n,fun S hs => ?_⟩
  have sub (x : ℝ) (hx : x ∈ S) : x ∈ R n := by
    rw [eq n]
    exact mem_roots _ S hs x hx
  exact ⟨valid n S hs,h.2.2 S sub,fun x hx => h.2.1 x (sub x hx)⟩

end
end MooreGap.Limit
