import Conjectures.MooreEvenBound
import Conjectures.MooreEvenWeights
import Conjectures.MooreApproxSquare
import Conjectures.MooreMomentResult
import Conjectures.MooreDoubleResult

/-! Simultaneous approximation and doubling rule out a subpower
error for the parity walk polynomial of degree at least six. -/

namespace MooreGap.Even
open Filter Real Topology Roots Polynomial
noncomputable section

theorem split {p : ℤ[X]} (hm : p.Monic) (sp : (p.map (Int.castRingHom ℝ)).Splits) :
    ∃ T : Multiset (Finset ℝ), (∀ S ∈ T, Factor.Valid S ∧ ∃ a : ℤ, ∑ x ∈ S, x^2 = (a:ℝ)) ∧
      (p.map (Int.castRingHom ℝ)).roots = (T.map Finset.val).sum := by
  obtain ⟨T,hT,_,roots⟩ := Factor.decompose hm sp
  refine ⟨T.map Prod.snd,?_,?_⟩
  · intro S hs
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hs
    exact ⟨(hT q hq).valid,(hT q hq).squares⟩
  · rw [Multiset.map_map]
    exact roots

theorem impossible {k : ℕ} (hk : 6 ≤ k)
    {d : ℕ → ℕ} {r : ℕ → ℝ} {R : ℕ → Multiset ℝ}
    (grow : Tendsto d atTop atTop) (nn : ∀ n, 0 ≤ r n)
    (gap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n ≤ (d n:ℝ)^ε)
    (bound : ∀ n, ∀ x ∈ R n, |P ((d n:ℝ)-1) k x| ≤ r n)
    (size : ∀ᶠ n in atTop, (d n - 1)^(k-1) ≤ (R n).card)
    (tr : ∀ᶠ n in atTop, ∀ j < k, ((R n).map (P ((d n:ℝ)-1) j)).sum +
      P ((d n:ℝ)-1) j (d n) + P ((d n:ℝ)-1) j (-(d n:ℝ)) =
      (((R n).card:ℝ)+2)*(if Even j then 1 else 0))
    (decomp : ∀ n, ∃ A : Multiset (Finset ℝ), (∀ S ∈ A, Factor.Valid S ∧
        ∃ a : ℤ, ∑ x ∈ S, x^2 = (a:ℝ)) ∧ R n = (A.map Finset.val).sum) : False := by
  obtain ⟨b,all⟩ := assignment hk grow nn gap bound
  choose T valid eq using decomp
  have prop := proportions (sqrt_growth grow) (all.mono fun _ h => h.1)
    (Moment.moments (by omega) grow size tr)
  have zero : Tendsto (fun n => 12 / Limit.scale (d n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (sqrt_growth grow)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have sub : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have zg : Tendsto (fun n => d n - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [grow.eventually_ge_atTop (a+1)] with n hn
    omega
  apply Double.impossible hk (zg.mono_left sub)
  apply Approx.good_alpha (V := observed (u : Filter ℕ) (fun n => d n - 1) k) _ (fun _ h => h)
  refine membership (u:=u) (T:=T) (L:=fun n => log (Limit.scale (d n)))
    (by omega) (zero.mono_left sub) ((Limit.log_small (C:=2) (by norm_num) nn grow gap).mono_left sub)
    (fun i => (prop i).mono_left sub) ?_
  filter_upwards [all.filter_mono sub] with n h
  refine ⟨eq n,fun S hs => ?_⟩
  have incl (x : ℝ) (hx : x ∈ S) : x ∈ R n := by
    rw [eq n]
    exact Limit.mem_roots _ S hs x hx
  exact ⟨(valid n S hs).1,h.2.2 S incl,(valid n S hs).2,fun x hx => h.2.1 x (incl x hx)⟩

end
end MooreGap.Even
