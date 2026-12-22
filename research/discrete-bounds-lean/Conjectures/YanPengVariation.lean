import Conjectures.YanPengCells
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First and second variations of the edge probability

The finite product calculation adapts YanPengSparsePerfection.Lagrange to an
indexed family. This lets us differentiate once more on the link of a vertex
without changing the index set or handling multiplicities separately.
-/

open Finset Filter Topology

namespace YanPengLinearPerfection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At a local maximum a differentiable derivative is nonincreasing to first order. -/
theorem second_derivative_nonpos {f g : ℝ → ℝ} {d : ℝ}
    (hm : IsLocalMax f 0) (hg : ∀ t, HasDerivAt f (g t) t)
    (hd : HasDerivAt g d 0) : d ≤ 0 := by
  by_contra! h
  have hg0 := hm.hasDerivAt_eq_zero (hg 0)
  have hx : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds h),
      self_mem_nhdsWithin] with t ht ht0
    have ht' : 0 < t := ht0
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_pos.mpr ht').le
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx
  have hm' : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0 :=
    (show ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 b := Ioo_mem_nhdsGT (show 0 < b from hb)
  obtain ⟨a, ha, ham⟩ := (hsmall.and hm').exists
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  obtain ⟨c, hc', hcval⟩ := exists_hasDerivAt_eq_slope f g ha.1 hc.continuousOn (fun t _ => hg t)
  have hcpos : 0 < g c := hb' ⟨hc'.1, hc'.2.trans ha.2⟩
  rw [hcval] at hcpos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ham)
    (sub_nonneg.mpr ha.1.le))) hcpos

/-- Differentiate the edge sum at any point of an affine line. -/
theorem edge_derivative {ι : Type*} {r : ℕ} (hr : 1 ≤ r)
    (E : Finset ι) (S : ι → Finset V) (x c : V → ℝ) (t : ℝ) :
    HasDerivAt (fun z : ℝ => (r.factorial : ℝ) * ∑ e ∈ E, ∏ k ∈ S e, (x k + z * c k))
      ((r : ℝ) * ∑ u, c u * (((r - 1).factorial : ℝ) *
        ∑ e ∈ E.filter (fun e => u ∈ S e), ∏ k ∈ (S e).erase u, (x k + t * c k))) t := by
  have hfac : (r.factorial : ℝ) = r * ((r - 1).factorial : ℝ) := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp [Nat.factorial_succ]
  have he : ∀ e ∈ E, HasDerivAt (fun z : ℝ => ∏ k ∈ S e, (x k + z * c k))
      (∑ k ∈ S e, (∏ l ∈ (S e).erase k, (x l + t * c l)) * c k) t := by
    intro e _
    have := HasDerivAt.finsetProd (u := S e) (f := fun k z => x k + z * c k) (f' := c)
      (x := t) (fun k _ => by simpa using ((hasDerivAt_id t).mul_const (c k)).const_add (x k))
    convert this using 1
    · ext z; simp [Finset.prod_apply]
  have hs := HasDerivAt.sum (u := E) (A := fun e z => ∏ k ∈ S e, (x k + z * c k)) he
  convert hs.const_mul (r.factorial : ℝ) using 1
  · ext z; simp [Finset.sum_apply]
  · have hswap : ∑ e ∈ E, ∑ k ∈ S e, (∏ l ∈ (S e).erase k, (x l + t * c l)) * c k =
        ∑ k, c k * ∑ e ∈ E.filter (fun e => k ∈ S e),
          ∏ l ∈ (S e).erase k, (x l + t * c l) := by
      simp_rw [mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun k _ => by ring
    rw [hfac, hswap, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => by ring

theorem link_derivative {r : ℕ} (hr : 2 ≤ r) (G : Finset (Finset V)) (v : V) (x c : V → ℝ) :
    HasDerivAt (fun z : ℝ => link r G v (fun k => x k + z * c k))
      (((r - 1 : ℕ) : ℝ) * ∑ u, c u * pairLink r G v u x) 0 := by
  have h := edge_derivative (r := r - 1) (by omega) (G.filter (fun e => v ∈ e))
    (fun e => e.erase v) x c 0
  simp only [zero_mul, add_zero, Nat.sub_sub] at h
  unfold link
  convert h using 1
  congr 1
  refine sum_congr rfl fun u _ => ?_
  unfold pairLink
  by_cases hv : v = u
  · subst u; simp
  · simp only [hv, ↓reduceIte, filter_filter, mem_erase, ne_eq, Ne.symm hv, not_false_eq_true, true_and]

/-- A homogeneous comparison removes the zero-sum constraint on the direction. -/
noncomputable def variation (r : ℕ) (G : Finset (Finset V)) (x c : V → ℝ) (z : ℝ) : ℝ :=
  lagPoly r G (fun k => x k + z * c k) -
    (1 + z * ∑ k, c k)^r * lagPoly r G x

noncomputable def firstVariation (r : ℕ) (G : Finset (Finset V)) (x c : V → ℝ)
    (t : ℝ) : ℝ :=
  (r : ℝ) * (∑ u, c u * link r G u (fun k => x k + t * c k)) -
    (r : ℝ) * (1 + t * ∑ k, c k)^(r - 1) * (∑ k, c k) * lagPoly r G x

theorem variation_derivative {r : ℕ} (hr : 1 ≤ r) (G : Finset (Finset V))
    (x c : V → ℝ) (t : ℝ) :
    HasDerivAt (variation r G x c) (firstVariation r G x c t) t := by
  have h₁ := edge_derivative hr G (fun e => e) x c t
  have h₂ : HasDerivAt (fun z => 1 + z * ∑ k, c k) (∑ k, c k) t := by
    simpa using ((hasDerivAt_id t).mul_const (∑ k, c k)).const_add 1
  exact h₁.sub ((h₂.pow r).mul_const (lagPoly r G x))

theorem second_variation {r : ℕ} (hr : 2 ≤ r) (G : Finset (Finset V)) (x c : V → ℝ) :
    HasDerivAt (firstVariation r G x c)
      ((r : ℝ) * ((r - 1 : ℕ) : ℝ) *
        (bilin (fun u v => pairLink r G u v x) c c - (∑ v, c v)^2 * lagPoly r G x)) 0 := by
  have h₁ := HasDerivAt.sum (u := univ)
    (A := fun u z => c u * link r G u (fun k => x k + z * c k))
    (fun u _ => (link_derivative hr G u x c).const_mul (c u))
  have h₂ : HasDerivAt (fun z => 1 + z * ∑ k, c k) (∑ k, c k) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ k, c k)).const_add 1
  have hd := (h₁.const_mul (r : ℝ)).sub
    ((((h₂.pow (r - 1)).const_mul (r : ℝ)).mul_const (∑ k, c k)).mul_const (lagPoly r G x))
  convert hd using 1
  · ext z
    simp [firstVariation, Finset.sum_apply]
  · simp only [zero_mul, add_zero, one_pow, mul_one]
    have hsum : (∑ u, c u * (((r - 1 : ℕ) : ℝ) * ∑ v, c v * pairLink r G u v x)) =
        ((r - 1 : ℕ) : ℝ) * bilin (fun u v => pairLink r G u v x) c c := by
      unfold bilin
      simp_rw [mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    rw [hsum]
    ring

end YanPengLinearPerfection
