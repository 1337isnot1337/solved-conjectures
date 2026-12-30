import Conjectures.PeriodicDecompositionAbelianGroups.Hump
import Conjectures.PeriodicDecompositionAbelianGroups.CircleCase

/-!
# Propositions 13 and 14

`BC(X × ℤ²)` for `X = 𝕋` and `X = ℤ_p`, and `BC(ℝ × ℤ)`, do not have the `3`-decomposition property.
-/

open Filter Topology Set

namespace PeriodicDecompositionAbelianGroups

universe u

section Product

variable {X : Type u} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
  [T2Space X]

/-- The construction of Proposition 13 for a general pair `c`, `v`. -/
theorem not_dec_of_hump {c : X} {v : X → ℝ} (H : Hump c v) :
    ¬ DecompositionProperty 3 (X × ℤ × ℤ) := by
  intro hD
  choose F hF hFV using exists_approx H
  let f : X × ℤ × ℤ → ℝ := fun y =>
    F (y.2.1 + y.2.2) y.1 - F y.2.1 y.1 - F y.2.2 (y.1 + y.2.1 • c)
  have hf : BC f := by
    refine ⟨continuous_prod_of_discrete_right.2 fun q => ?_, 3, fun y => ?_⟩
    · show Continuous fun x => F (q.1 + q.2) x - F q.1 x - F q.2 (x + q.1 • c)
      have h1 := hF (q.1 + q.2)
      have h2 := hF q.1
      have h3 := hF q.2
      fun_prop
    · have h1 := abs_le.1 (hFV (y.2.1 + y.2.2) y.1)
      have h2 := abs_le.1 (hFV y.2.1 y.1)
      have h3 := abs_le.1 (hFV y.2.2 (y.1 + y.2.1 • c))
      have h4 := coc_add (v := v) (c := c) y.2.1 y.2.2 y.1
      simp only [f]
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hd : diffs [((0, 1, -1) : X × ℤ × ℤ), (0, 0, 1), (-c, 1, 0)] f = 0 := by
    let f₁ : X × ℤ × ℤ → ℝ := fun y => F (y.2.1 + y.2.2) y.1
    let f₂ : X × ℤ × ℤ → ℝ := fun y => F y.2.1 y.1
    let f₃ : X × ℤ × ℤ → ℝ := fun y => F y.2.2 (y.1 + y.2.1 • c)
    have h1 : Per ((0, 1, -1) : X × ℤ × ℤ) f₁ := fun y => by
      show F (y.2.1 + 1 + (y.2.2 + -1)) (y.1 + 0) = F (y.2.1 + y.2.2) y.1
      rw [add_zero]; congr 1; ring
    have h2 : Per ((0, 0, 1) : X × ℤ × ℤ) f₂ := fun y => by
      show F (y.2.1 + 0) (y.1 + 0) = F y.2.1 y.1
      rw [add_zero, add_zero]
    have h3 : Per ((-c, 1, 0) : X × ℤ × ℤ) f₃ := fun y => by
      show F (y.2.2 + 0) (y.1 + -c + (y.2.1 + 1) • c) = F y.2.2 (y.1 + y.2.1 • c)
      rw [add_zero, add_smul, one_smul]; congr 1; abel
    have h4 : f = f₁ - f₂ - f₃ := rfl
    rw [h4, diffs_sub, diffs_sub, diffs_eq_zero_of_per (by simp) h1,
      diffs_eq_zero_of_per (by simp) h2, diffs_eq_zero_of_per (by simp) h3]
    simp
  obtain ⟨f₁, hf₁, h1, f₂, -, h2, f₃, -, h3, h4⟩ := hD.dec rfl hf hd
  replace h4 : f - f₁ - f₂ - f₃ = 0 := h4
  have e1 : ∀ x (k l : ℤ), f₁ (x, k, l) = f₁ (x, k + l, 0) := fun x k l => by
    have := h1.zsmul l (x, k, l)
    rw [← this]; congr 1; ext <;> simp
  have e2 : ∀ x (k l : ℤ), f₂ (x, k, l) = f₂ (x, k, 0) := fun x k l => by
    have := h2.zsmul (-l) (x, k, l)
    rw [← this]; congr 1; ext <;> simp
  have e3 : ∀ x (k l : ℤ), f₃ (x, k, l) = f₃ (x + k • c, 0, l) := fun x k l => by
    have := h3.zsmul (-k) (x, k, l)
    rw [← this]; congr 1; ext <;> simp
  let F₁ : ℤ → X → ℝ := fun k x => F k x - f₁ (x, k, 0)
  let F₂ : ℤ → X → ℝ := fun k x => F k x + f₂ (x, k, 0)
  let F₃ : ℤ → X → ℝ := fun l x => F l x + f₃ (x, 0, l)
  have key : ∀ (k l : ℤ) x, F₁ (k + l) x = F₂ k x + F₃ l (x + k • c) := fun k l x => by
    have h5 : f (x, k, l) - f₁ (x, k, l) - f₂ (x, k, l) - f₃ (x, k, l) = 0 := congrFun h4 (x, k, l)
    rw [e1, e2, e3] at h5
    simp only [f] at h5
    simp only [F₁, F₂, F₃]; linarith
  let G : ℤ → X → ℝ := fun k x => F₁ k x - F₁ 0 x
  have hG : ∀ (k : ℤ) x, G (k + 1) x = G k x + G 1 (x + k • c) := fun k x => by
    have h5 := key k 1 x
    have h6 := key k 0 x
    have h7 := key 0 1 (x + k • c)
    have h8 := key 0 0 (x + k • c)
    simp only [add_zero, zero_add, zero_smul] at h6 h7 h8
    simp only [G]; linarith
  have hGs : ∀ (k : ℕ) x, G k x = ∑ s ∈ Finset.range k, G 1 (x + s • c) := by
    intro k x
    induction k with
    | zero => simp [G]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have := hG k x
      rw [natCast_zsmul] at this
      exact_mod_cast this
  have hw : Continuous (G 1) := by
    have h5 : ∀ k : ℤ, Continuous (F₁ k) := fun k =>
      (hF k).sub (hf₁.1.comp (Continuous.prodMk continuous_id continuous_const))
    exact (h5 1).sub (h5 0)
  obtain ⟨M, hM⟩ := hf₁.2
  refine lemma12 H hw (2 + 2 * M) fun k x => ?_
  have h5 : ∑ s ∈ Finset.range k, (v - G 1) (x + s • c) = coc v c k x - G k x := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]; rw [hGs, coc_nat]
  have h6 : coc v c 0 x = 0 := by simpa using coc_nat (v := v) (c := c) 0 x
  have h7 := abs_le.1 (hFV k x)
  have h8 := abs_le.1 (hFV 0 x)
  have h9 := abs_le.1 (hM (x, k, 0))
  have h10 := abs_le.1 (hM (x, 0, 0))
  rw [h5]
  simp only [G, F₁]
  rw [abs_le]
  constructor <;> linarith [h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2]

end Product

/-- **Proposition 13** for the circle. -/
theorem proposition13_circle : ¬ DecompositionProperty 3 (UnitAddCircle × ℤ × ℤ) := by
  obtain ⟨c, hc⟩ := exists_circle_infinite_order
  obtain ⟨v, H⟩ := hump_circle hc
  exact not_dec_of_hump H

/-- **Proposition 13** for the `p`-adic integers. -/
theorem proposition13_padic (p : ℕ) [Fact p.Prime] : ¬ DecompositionProperty 3 (ℤ_[p] × ℤ × ℤ) := by
  obtain ⟨v, H⟩ := hump_padic p
  exact not_dec_of_hump H

section Line

/-- The tent function. -/
noncomputable def tent (y : ℝ) : ℝ := max 0 (1 - |y|)

lemma tent_continuous : Continuous tent := by unfold tent; fun_prop

lemma tent_eq_zero {y : ℝ} (h : 1 ≤ |y|) : tent y = 0 := max_eq_left (by linarith)

/-- Continuous interpolation of a family of functions. -/
noncomputable def interp (g : ℤ → ℝ → ℝ) (x : ℝ) : ℝ := ∑ᶠ k : ℤ, tent (x - k) * g k x

lemma interp_eq (g : ℤ → ℝ → ℝ) (x : ℝ) :
    interp g x = (1 - Int.fract x) * g ⌊x⌋ x + Int.fract x * g (⌊x⌋ + 1) x := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h2 : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
  have hsupp : (Function.support fun k : ℤ => tent (x - k) * g k x) ⊆
      (({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ) : Set ℤ) := by
    intro k hk
    have h3 : ¬ 1 ≤ |x - k| := fun h => hk (by simp only [tent_eq_zero h, zero_mul])
    rw [not_le, abs_lt] at h3
    have h4 : (k : ℝ) < ⌊x⌋ + 2 := by linarith [h3.1]
    have h5 : (⌊x⌋ : ℝ) - 1 < k := by linarith [h3.2]
    have h6 : k < ⌊x⌋ + 2 := by exact_mod_cast h4
    have h7 : ⌊x⌋ - 1 < k := by exact_mod_cast h5
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    omega
  rw [interp, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by omega)]
  have h3 : tent (x - ⌊x⌋) = 1 - Int.fract x := by
    rw [tent, show x - ⌊x⌋ = Int.fract x from rfl, abs_of_nonneg h0, max_eq_right (by linarith)]
  have h4 : tent (x - ((⌊x⌋ + 1 : ℤ) : ℝ)) = Int.fract x := by
    have h5 : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = Int.fract x - 1 := by push_cast; linarith
    rw [tent, h5, abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
  rw [h3, h4]

lemma interp_continuous {g : ℤ → ℝ → ℝ} (hg : ∀ k, Continuous (g k)) : Continuous (interp g) := by
  refine continuous_finsum (fun k => (tent_continuous.comp (by fun_prop)).mul (hg k)) ?_
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 3)).subset ?_⟩
  rintro k ⟨y, hy, hyx⟩
  have h3 : ¬ 1 ≤ |y - k| := fun h => hy (by simp only [tent_eq_zero h, zero_mul])
  rw [not_le, abs_lt] at h3
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have h4 : (k : ℝ) < ⌊x⌋ + 3 := by linarith [h3.1, hyx.2]
  have h5 : (⌊x⌋ : ℝ) - 2 < k := by linarith [h3.2, hyx.1]
  have h6 : k < ⌊x⌋ + 3 := by exact_mod_cast h4
  have h7 : ⌊x⌋ - 2 < k := by exact_mod_cast h5
  exact ⟨by omega, by omega⟩

lemma interp_close {g : ℤ → ℝ → ℝ} {s M x : ℝ} (h0 : |g ⌊x⌋ x - s| ≤ M)
    (h1 : |g (⌊x⌋ + 1) x - s| ≤ M) : |interp g x - s| ≤ M := by
  have h2 := Int.fract_nonneg x
  have h3 := (Int.fract_lt_one x).le
  rw [abs_le] at h0 h1
  have h4 : interp g x - s =
      (1 - Int.fract x) * (g ⌊x⌋ x - s) + Int.fract x * (g (⌊x⌋ + 1) x - s) := by
    rw [interp_eq]; ring
  rw [h4, abs_le]
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- **Proposition 14.** The space `BC(ℝ × ℤ)` does not have the `3`-decomposition property. -/
theorem proposition14 : ¬ DecompositionProperty 3 (ℝ × ℤ) := by
  intro hD
  let α : ℝ := √2
  have hα : 0 < α := by positivity
  have : Fact (0 < α) := ⟨hα⟩
  let c : AddCircle α := ((1 : ℝ) : AddCircle α)
  have hc : ¬ IsOfFinAddOrder c := by
    intro h
    obtain ⟨q, hq⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.1 h
    refine irrational_sqrt_two.inv ⟨q, ?_⟩
    rw [hq, one_div]
  obtain ⟨v, H⟩ := hump_circle hc
  choose F hF hFV using exists_approx H
  have hmk : Continuous fun t : ℝ => (t : AddCircle α) := AddCircle.continuous_mk' α
  have hper : ∀ (n : ℤ) (x : ℝ), ((x + n * α : ℝ) : AddCircle α) = x := fun n x => by
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have hcz : ∀ (k : ℤ) (x : ℝ), ((x + k : ℝ) : AddCircle α) = x + k • c := fun k x => by
    rw [AddCircle.coe_add]; congr 1
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one]
  let V : ℤ → ℝ → ℝ := fun k x => coc v c k x
  let S₀ : ℝ → ℝ := fun x => V ⌊x⌋ (Int.fract x)
  -- equation (5)
  have h5 : ∀ x (l : ℤ), S₀ (x + l) - S₀ x = V l x := by
    intro x l
    simp only [S₀, V, Int.floor_add_intCast, Int.fract_add_intCast, coc_add]
    rw [← hcz, Int.fract_add_floor]; ring
  let S : ℝ → ℝ := interp fun k x => F k ((x - k : ℝ) : AddCircle α)
  have hS : Continuous S := interp_continuous fun k => (hF k).comp (hmk.comp (by fun_prop))
  have hSS : ∀ x, |S x - S₀ x| ≤ 2 := by
    intro x
    have h6 : x - ⌊x⌋ = Int.fract x := rfl
    refine interp_close ?_ ?_
    · have := hFV ⌊x⌋ ((x - ⌊x⌋ : ℝ) : AddCircle α)
      rw [h6] at this
      show |F ⌊x⌋ ((x - ⌊x⌋ : ℝ) : AddCircle α) - S₀ x| ≤ 2
      rw [h6]; exact this.trans (by norm_num)
    · have h7 := abs_le.1 (hFV (⌊x⌋ + 1) ((x - ((⌊x⌋ + 1 : ℤ) : ℝ) : ℝ) : AddCircle α))
      have h8 := coc_add (v := v) (c := c) 1 ⌊x⌋ ((x - ((⌊x⌋ + 1 : ℤ) : ℝ) : ℝ) : AddCircle α)
      have h9 : ((x - ((⌊x⌋ + 1 : ℤ) : ℝ) : ℝ) : AddCircle α) + (1 : ℤ) • c = (Int.fract x : ℝ) := by
        rw [← hcz]; congr 1; push_cast; rw [← h6]; ring
      have h10 : ∀ y : AddCircle α, coc v c 1 y = v y := fun y => by
        simpa using coc_nat (v := v) (c := c) 1 y
      rw [h9, h10, add_comm 1] at h8
      have h11 := H.bound ((x - ((⌊x⌋ + 1 : ℤ) : ℝ) : ℝ) : AddCircle α)
      show |F (⌊x⌋ + 1) ((x - ((⌊x⌋ + 1 : ℤ) : ℝ) : ℝ) : AddCircle α) - V ⌊x⌋ (Int.fract x)| ≤ 2
      simp only [V]
      rw [abs_le]; constructor <;> linarith [h7.1, h7.2, h11.1, h11.2]
  let d : ℤ → ℝ → ℝ := fun n x => S₀ (x + n * α) - S₀ x
  have hd1 : ∀ n x (k : ℤ), d n (x + k) = d n x := by
    intro n x k
    have h6 := h5 (x + n * α) k
    have h7 := h5 x k
    simp only [V, hper] at h6 h7
    simp only [d]
    rw [show x + k + n * α = x + n * α + k by ring]; linarith
  let Δ : ℤ → ℝ → ℝ := fun n x => S (x + n * α) - S x
  have hΔ : ∀ n, Continuous (Δ n) := fun n => by fun_prop
  have hΔd : ∀ n x, |Δ n x - d n x| ≤ 4 := fun n x => by
    have h6 := abs_le.1 (hSS (x + n * α))
    have h7 := abs_le.1 (hSS x)
    simp only [Δ, d]
    rw [abs_le]; constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  let p : ℤ → ℝ → ℝ := fun n => interp fun k x => Δ n (x - k)
  have hp : ∀ n, Continuous (p n) := fun n => interp_continuous fun k => (hΔ n).comp (by fun_prop)
  have hpd : ∀ n x, |p n x - d n x| ≤ 4 := by
    intro n x
    have h6 : ∀ k : ℤ, |Δ n (x - k) - d n x| ≤ 4 := fun k => by
      have h7 := hd1 n (x - k) k
      rw [sub_add_cancel] at h7
      rw [h7]; exact hΔd _ _
    exact interp_close (h6 _) (h6 _)
  have hp1 : ∀ n x, p n (x + 1) = p n x := by
    intro n x
    simp only [p, interp_eq, Int.floor_add_one, Int.fract_add_one]
    push_cast
    rw [show x + 1 - (⌊x⌋ + 1) = x - ⌊x⌋ by ring,
      show x + 1 - ((⌊x⌋ : ℝ) + 1 + 1) = x - (⌊x⌋ + 1) by ring]
  let f : ℝ × ℤ → ℝ := fun y => S (y.1 + y.2 * α) - S y.1 - p y.2 y.1
  have hf : BC f := by
    refine ⟨continuous_prod_of_discrete_right.2 fun n => ?_, 8, fun y => ?_⟩
    · show Continuous fun x => S (x + n * α) - S x - p n x
      have := hp n
      fun_prop
    · have h6 := abs_le.1 (hΔd y.2 y.1)
      have h7 := abs_le.1 (hpd y.2 y.1)
      show |Δ y.2 y.1 - p y.2 y.1| ≤ 8
      rw [abs_le]; constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  have hd : diffs [((-α, 1) : ℝ × ℤ), (0, 1), (1, 0)] f = 0 := by
    let f₁ : ℝ × ℤ → ℝ := fun y => S (y.1 + y.2 * α)
    let f₂ : ℝ × ℤ → ℝ := fun y => S y.1
    let f₃ : ℝ × ℤ → ℝ := fun y => p y.2 y.1
    have h1 : Per ((-α, 1) : ℝ × ℤ) f₁ := fun y => by
      show S (y.1 + -α + ((y.2 + 1 : ℤ) : ℝ) * α) = S (y.1 + y.2 * α)
      congr 1; push_cast; ring
    have h2 : Per ((0, 1) : ℝ × ℤ) f₂ := fun y => by
      show S (y.1 + 0) = S y.1
      rw [add_zero]
    have h3 : Per ((1, 0) : ℝ × ℤ) f₃ := fun y => by
      show p (y.2 + 0) (y.1 + 1) = p y.2 y.1
      rw [add_zero, hp1]
    have h4 : f = f₁ - f₂ - f₃ := rfl
    rw [h4, diffs_sub, diffs_sub, diffs_eq_zero_of_per (by simp) h1,
      diffs_eq_zero_of_per (by simp) h2, diffs_eq_zero_of_per (by simp) h3]
    simp
  obtain ⟨f₁, hf₁, h1, f₂, -, h2, f₃, -, h3, h4⟩ := hD.dec rfl hf hd
  replace h4 : f - f₁ - f₂ - f₃ = 0 := h4
  have e1 : ∀ x (n : ℤ), f₁ (x, n) = f₁ (x + n * α, 0) := fun x n => by
    have := h1.zsmul (-n) (x, n)
    rw [← this]; congr 1; ext <;> simp
  have e2 : ∀ x (n : ℤ), f₂ (x, n) = f₂ (x, 0) := fun x n => by
    have := h2.zsmul (-n) (x, n)
    rw [← this]; congr 1; ext <;> simp
  have e3 : ∀ x (n : ℤ), f₃ (x + 1, n) = f₃ (x, n) := fun x n => by
    have := h3 (x, n)
    rw [← this]; congr 1; ext <;> simp
  let S₁ : ℝ → ℝ := fun x => S x - f₁ (x, 0)
  have hS₁ : Continuous S₁ :=
    hS.sub (hf₁.1.comp (Continuous.prodMk continuous_id continuous_const))
  have key : ∀ x (n : ℤ), S₁ (x + n * α) = S x + f₂ (x, 0) + p n x + f₃ (x, n) := fun x n => by
    have h6 : f (x, n) - f₁ (x, n) - f₂ (x, n) - f₃ (x, n) = 0 := congrFun h4 (x, n)
    rw [e1, e2] at h6
    simp only [f] at h6
    simp only [S₁]; linarith
  let w : ℝ → ℝ := fun x => S₁ (x + 1) - S₁ x
  have hwc : Continuous w := by fun_prop
  have hwp : Function.Periodic w α := by
    intro x
    have h6 := key x 1
    have h7 := key (x + 1) 1
    have h8 := key x 0
    have h9 := key (x + 1) 0
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, hp1, e3] at h6 h7 h8 h9
    simp only [w]
    rw [add_right_comm]; linarith
  let W : AddCircle α → ℝ := hwp.lift
  have hW : Continuous W := hwc.quotient_lift _
  have hWw : ∀ x : ℝ, W x = w x := fun x => hwp.lift_coe x
  have hWs : ∀ (k : ℕ) (x : ℝ), ∑ s ∈ Finset.range k, W ((x : AddCircle α) + s • c) =
      S₁ (x + k) - S₁ x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      have h6 := hcz k x
      rw [natCast_zsmul] at h6
      rw [Finset.sum_range_succ, ih, ← h6, hWw]
      simp only [w, Int.cast_natCast]; push_cast
      rw [← add_assoc]; ring
  obtain ⟨M, hM⟩ := hf₁.2
  refine lemma12 H hW (4 + 2 * M) fun k y => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h6 : ∑ s ∈ Finset.range k, (v - W) ((x : AddCircle α) + s • c) =
      (S₀ (x + k) - S₀ x) - (S₁ (x + k) - S₁ x) := by
    have h7 := h5 x k
    rw [Int.cast_natCast] at h7
    rw [← hWs, h7]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, V, coc_nat]
  have h7 := abs_le.1 (hSS (x + k))
  have h8 := abs_le.1 (hSS x)
  have h9 := abs_le.1 (hM (x + k, 0))
  have h10 := abs_le.1 (hM (x, 0))
  show |∑ s ∈ Finset.range k, (v - W) ((x : AddCircle α) + s • c)| ≤ _
  rw [h6]
  simp only [S₁]
  rw [abs_le]
  constructor <;> linarith [h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2]

end Line

end PeriodicDecompositionAbelianGroups
