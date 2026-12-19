import Conjectures.CliqueFreePackingCovariance
import Conjectures.CliqueFreePackingDrift

/-!
# Realizing a local adjustment on the whole graph

Use one independent flag per multiplier operation and one per vertex
for the combined drops there. The touching sets specify exactly which
flags a vertex needs to read. All means and pair bounds hold for the
same product law.
-/

namespace CliqueFreePacking.Drift.Adjustment
open Finset Sampling
open scoped Classical
noncomputable section

variable {I A : Type*}

def touching (J : I → Finset A) (i : I) := (J i).disjSum {i}

def probability (d : Adjustment I A) (τ : ℝ) : A ⊕ I → ℝ
  | .inl a => τ * d.rate a
  | .inr i => τ * d.drop i

variable [DecidableEq I]

def response (d : Adjustment I A) (i : I) : A ⊕ I → ℝ
  | .inl a => d.mult a i
  | .inr j => if j = i then 0 else 1

variable {d : Adjustment I A} {J : I → Finset A} {τ U L : ℝ}

private theorem outside (off : ∀ i a, a ∉ J i → d.mult a i = 1)
    (i : I) (u : A ⊕ I) (h : u ∉ touching J i) : d.response i u = 1 := by
  cases u with
  | inl a => exact off i a (by simpa [touching] using h)
  | inr j =>
    have hj : j ≠ i := by simpa [touching] using h
    exact ite_eq_right hj

omit [DecidableEq I] in
private theorem total (d : Adjustment I A) (J : I → Finset A) (τ : ℝ) (i : I) :
    ∑ u ∈ touching J i, d.probability τ u = τ*(d.drop i + ∑ a ∈ J i, d.rate a) := by
  rw [touching,sum_disjSum,sum_singleton]
  simp only [probability,← mul_sum,← mul_add,add_comm]

variable [Fintype I] [Fintype A]

private theorem fee_eq (off : ∀ i a, a ∉ J i → d.mult a i = 1) (τ : ℝ) (i : I) :
    ∑ u ∈ touching J i, d.probability τ u * charge (d.response i u) = τ*d.fee i := by
  refine (sum_subset (subset_univ (touching J i)) ?_).trans ?_
  · intro u _ hu
    simp [outside off i u hu,charge]
  have drop (j : I) : d.probability τ (.inr j) * charge (d.response i (.inr j)) =
      if j = i then τ*d.drop j else 0 := by
    by_cases h : j = i <;> simp [probability,response,h,charge]
  rw [Fintype.sum_sum_type]
  simp_rw [drop]
  simp [probability,response,fee,mul_add,mul_sum,mul_assoc,add_comm]

variable [DecidableEq A]

private theorem cross_eq (off : ∀ i a, a ∉ J i → d.mult a i = 1) (τ : ℝ)
    {i j : I} (hne : i ≠ j) :
    ∑ u ∈ touching J i ∩ touching J j, d.probability τ u *
      ((d.response i u - 1)*(d.response j u - 1)) = τ*d.cross i j := by
  refine (sum_subset (subset_univ _) ?_).trans ?_
  · intro u _ hu
    by_cases h : u ∈ touching J i
    · have h' : u ∉ touching J j := fun hj => hu (mem_inter.mpr ⟨h,hj⟩)
      simp [outside off j u h']
    simp [outside off i u h]
  have drop (l : I) : (d.response i (.inr l)-1)*(d.response j (.inr l)-1) = 0 := by
    by_cases h : l = i
    · have hn : l ≠ j := h ▸ hne
      simp [response,hn]
    simp [response,h]
  rw [Fintype.sum_sum_type]
  simp_rw [drop]
  simp [probability,response,cross,mul_sum,mul_assoc]

def realized (d : Adjustment I A) (J : I → Finset A) (b : I → ℝ) (i : I) :=
  flagValue (touching J i) (b i) (d.response i)

omit [Fintype I] [Fintype A] in
theorem realized_local (b : I → ℝ) (i : I) (ω ω' : A ⊕ I → Bool)
    (agree : ∀ u ∈ touching J i, ω u = ω' u) :
    d.realized J b i ω = d.realized J b i ω' := by
  have quiet_iff (S : Finset (A ⊕ I)) (hs : S ⊆ touching J i) : quiet S ω ↔ quiet S ω' := by
    exact forall_congr' fun u => forall_congr' fun hu => by rw [agree u (hs hu)]
  unfold realized flagValue
  rw [quiet_iff _ (Subset.refl _)]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  unfold sole
  rw [agree u hu,quiet_iff _ (erase_subset _ _)]

/-- Equations (3) and (4) of the adjustment argument. J i lists the
multiplier flags touching i, L bounds the total rate there, and U
bounds the multipliers. The drop probabilities are included separately
in the bound on total rate. -/
theorem realize (d : Adjustment I A) (J : I → Finset A)
    (off : ∀ i a, a ∉ J i → d.mult a i = 1)
    (covered : ∀ a, ∃ i, a ∈ J i)
    (rate : ∀ i, d.drop i + ∑ a ∈ J i, d.rate a ≤ L)
    (upper : ∀ a i, d.mult a i ≤ U)
    (hU : 1 ≤ U) (hτ : 0 ≤ τ) (small : 4*U*(τ*L) ≤ 1) :
    let w := law (d.probability τ)
    (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω = 1) ∧
    ∃ b : I → ℝ,
      (∀ i, |b i-1| ≤ 4*U*(τ*L)) ∧
      (∀ i ω, 0 ≤ d.realized J b i ω ∧ d.realized J b i ω ≤ 2*U) ∧
      (∀ i, mean w (d.realized J b i) = 1-τ*d.drop i) ∧
      (∀ i, mean w (fun ω => charge (d.realized J b i ω)) ≤
        τ*d.fee i + 17*U^2*(τ*L)^2) ∧
      (∀ i j, i ≠ j →
        |mean w (fun ω => d.realized J b i ω * d.realized J b j ω) -
          (1 + τ*(-d.drop i - d.drop j + d.cross i j))| ≤ 44*U^2*(τ*L)^2) := by
  intro w
  let q := d.probability τ
  have hq (u) : 0 ≤ q u := by
    cases u with
    | inl a => exact mul_nonneg hτ (d.rate_nonneg a)
    | inr i => exact mul_nonneg hτ (d.drop_nonneg i)
  have ht (i) : ∑ u ∈ touching J i, q u ≤ τ*L :=
    (total d J τ i).trans_le (mul_le_mul_of_nonneg_left (rate i) hτ)
  have hu (i u) (h : u ∈ touching J i) : q u ≤ τ*L :=
    (single_le_sum (fun a _ => hq a) h).trans (ht i)
  have hq' (u) : q u ≤ 1 := by
    obtain ⟨i,hi⟩ : ∃ i, u ∈ touching J i := by
      cases u with
      | inl a =>
        obtain ⟨i,hi⟩ := covered a
        exact ⟨i,inl_mem_disjSum.mpr hi⟩
      | inr i => exact ⟨i,inr_mem_disjSum.mpr (mem_singleton_self _)⟩
    have he := (hq u).trans (hu i u hi)
    linarith [hu i u hi,mul_le_mul_of_nonneg_right hU he]
  have lo (i u) (_ : u ∈ touching J i) : 0 ≤ d.response i u := by
    cases u with
    | inl a => exact d.mult_nonneg a i
    | inr j => simp only [response]; split <;> norm_num
  have hi (i u) (_ : u ∈ touching J i) : d.response i u ≤ U := by
    cases u with
    | inl a => exact upper a i
    | inr j => simp only [response]; split <;> linarith
  have pick (i) := choose_baseline hq hq' (ht i) (mul_nonneg hτ (d.drop_nonneg i))
    (hu i (.inr i) (inr_mem_disjSum.mpr (mem_singleton_self _))) (lo i) (hi i) hU small
  choose b hb hb' hclose hval hmean hcost using pick
  refine ⟨law_nonneg hq hq',law_sum _,b,hclose,hval,hmean,?_,?_⟩
  · intro i
    have h := hcost i
    rw [fee_eq off τ i] at h
    exact h
  intro i j hne
  have bounds (i) : FlagBounds (touching J i) (b i) (d.response i) U (τ*L) :=
    ⟨hb i,hb' i,hclose i,lo i,hi i⟩
  have h := product_moment hq hq' (ht i) (ht j) hU (bounds i) (bounds j) (hmean i) (hmean j)
  rw [cross_eq off τ hne,show 1-τ*d.drop i-τ*d.drop j + τ*d.cross i j =
    1+τ*(-d.drop i-d.drop j+d.cross i j) by ring] at h
  exact h

end
end CliqueFreePacking.Drift.Adjustment
