import Conjectures.CliqueFreePackingSharpGroupEnergy

/-! Center each capped contribution around its own mean. Distinct
coordinates have zero cross terms, including when two loads are equal. -/

namespace CliqueFreePacking.Sharp.Multiplier
open Finset Drift
noncomputable section

variable {S I : Type} [Fintype S] [DecidableEq I] {R p α β ε U g : ℝ}
    (D : Multiplier S R p α β ε U) {N : I → Finset I} {x : I → ℝ}
    {F : Finset (Finset I)} {i j : I}

def center (l : ℝ) (s : S) := l * (D.cap l s - mean D.prob (D.cap l))

def shock (N : I → Finset I) (x : I → ℝ) (F : Finset (Finset I)) (i : I) (σ : ↥F → S) :=
  ∑ a : ↥F, D.center (load N x i a.val) (σ a)

theorem center_mean (l : ℝ) : mean D.prob (D.center l) = 0 := by
  unfold center
  rw [expect_scale,expect_sub,expect_const _ D.total,sub_self,mul_zero]

theorem center_square (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ R) :
    mean D.prob (fun s => D.center l s ^ 2) ≤ 10*β*R*l*(α*D.psi l+ε) := by
  let m := mean D.prob (D.cap l)
  have e (s) : D.center l s ^ 2 =
      l^2 * (D.cap l s - 1)^2 + (2*l*(1-m)) * D.center l s - (l*(1-m))^2 := by
    unfold center m
    ring
  simp only [e,expect_sub,expect_plus,expect_scale,expect_const _ D.total,D.center_mean,
    mul_zero,add_zero]
  exact (sub_le_self _ (sq_nonneg _)).trans (D.spread l hl hu)

theorem shock_reads (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (i : I) (σ τ : ↥F → S) (hs : ∀ a : ↥F, i ∉ a.val → σ a = τ a) :
    D.shock N x F i σ = D.shock N x F i τ := by
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : i ∈ a.val
  · simp [h.self tri a.property ha,center]
  rw [hs a ha]

theorem shock_mean (N : I → Finset I) (x : I → ℝ) (F : Finset (Finset I)) (i : I) :
    mean (groupLaw D.prob) (D.shock N x F i) = 0 := by
  unfold shock
  rw [expect_sum _ univ (fun (a : ↥F) (σ : ↥F → S) => D.center (load N x i a.val) (σ a))]
  exact sum_eq_zero fun a _ => (groupLaw_at D.total a _).trans (D.center_mean _)

private theorem center_cross (l : ↥F → ℝ) (a b : ↥F) (hab : b ≠ a) :
    mean (groupLaw D.prob) (fun σ => D.center (l a) (σ a) * D.center (l b) (σ b)) = 0 := by
  rw [D.split_mean (fun c : ↥F => c = a) (fun σ => D.center (l a) (σ a))
    (fun σ => D.center (l b) (σ b))
    (fun σ τ hs => by rw [hs a rfl]) (fun σ τ hs => by rw [hs b hab]),
    groupLaw_at D.total,D.center_mean,zero_mul]

theorem shock_square (h : Groups N x p g F) (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, mass x (N i) ≤ R) (hb : 0 ≤ β) (he : 0 ≤ ε) (i : I) :
    mean (groupLaw D.prob) (fun σ => D.shock N x F i σ ^ 2) ≤
      10*α*R*D.payment N x F i + 10*β*ε*R^2 := by
  let l (a : ↥F) := load N x i a.val
  let u (a b : ↥F) (σ : ↥F → S) := D.center (l a) (σ a) * D.center (l b) (σ b)
  have e (σ : ↥F → S) : D.shock N x F i σ ^ 2 = ∑ a, ∑ b, u a b σ := by
    rw [shock,pow_two,sum_mul_sum]
  have hc (a : ↥F) :
      mean (groupLaw D.prob) (fun σ => ∑ b, u a b σ) ≤
        10*α*R*β*(l a * D.psi (l a)) + 10*β*ε*R*l a := by
    rw [expect_sum _ univ (u a),sum_eq_single a]
    · rw [show mean (groupLaw D.prob) (u a a) = mean D.prob (fun s => D.center (l a) s ^ 2) by
        simp only [pow_two]; exact groupLaw_at D.total a (fun s => D.center (l a) s * D.center (l a) s)]
      exact (D.center_square (l a) (load_nonneg hx _ _) ((load_le hx _ _).trans (hr i))).trans_eq
        (by ring)
    · exact fun b _ hab => D.center_cross l a b hab
    simp
  simp only [e]
  rw [expect_sum _ univ (fun a σ => ∑ b, u a b σ)]
  refine (sum_le_sum fun a _ => hc a).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,payment]
  have hR := (mass_nonneg hx _).trans (hr i)
  have ha : (∑ a, l a) ≤ R := loads_le h hx hr i
  have hd := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 10*β*ε*R)
  change _ ≤ 10*α*R*(β*∑ a, l a*D.psi (l a)) + 10*β*ε*R^2
  linarith only [hd]

end
end CliqueFreePacking.Sharp.Multiplier
