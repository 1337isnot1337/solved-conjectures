import Conjectures.SudakovDegenerateRamsey.CoreTail

/-!
# A core embedding with a reserve and a tuple estimate

The random clique gives the host sets, the random labels give the reserve, and the random greedy
process gives the distribution of embeddings.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

universe u v

variable {V : Type u} {ι : Type v} [Fintype V] [Fintype ι]

/-- Host sets in `U` for the graph `K`: each `A i` has at least `ξ #U` elements, every tuple of length
`r ≤ 12d` from the other sets has a common neighbour in `A i`, and the sum of the `192d`-th powers of
the defects of these tuples for the threshold `ξ² #U` is at most `ξ^b #U^r`. -/
def HostSets (K : SimpleGraph V) (U : Finset V) {q : ℕ} (A : Fin q → Finset V) (ξ : ℝ) (d b : ℕ) :
    Prop :=
  ∀ i, A i ⊆ U ∧ ξ * #U ≤ #(A i) ∧ ∀ r ≤ 12 * d,
        (∀ y : Fin r → V, (∀ k, y k ∈ others A i) → (com K (univ.image y) (A i)).Nonempty) ∧
        ∑ y ∈ Fintype.piFinset fun _ : Fin r => others A i,
          defect (ξ ^ 2 * #U) #(com K (univ.image y) (A i)) ^ (192 * d) ≤ ξ ^ b * (#U : ℝ) ^ r

/-- A finite distribution of embeddings of `H` in the graph `K` with reserves. A vertex of colour `i`
is embedded in `A i`. The reserves `R a i` are pairwise disjoint. The reserve `R a i` is
a subset of `A i` which the embedding does not use, and it contains at least the fraction `1/(4q)` of the common neighbours in `A i` of every tuple of
length at most `12d` from the other host sets. The mean of a nonnegative function of the images of
at most `4d` distinct vertices is at most `ξ^(-100d)` times its quadratic mean over all tuples of
`U`. -/
structure CoreLaw (K : SimpleGraph V) (H : SimpleGraph ι) {q : ℕ} (col : ι → Fin q) (U : Finset V)
    (A : Fin q → Finset V) (ξ : ℝ) (d : ℕ) where
  /-- the finite probability space -/
  Ω : Type (max u v)
  /-- finiteness of the probability space -/
  fintype : Fintype Ω
  /-- the probabilities -/
  μ : Ω → ℝ
  /-- the random embedding -/
  ψ : Ω → ι → V
  /-- the random reserves -/
  R : Ω → Fin q → Finset V
  μ_nonneg : ∀ a, 0 ≤ μ a
  μ_sum : ∑ a, μ a = 1
  inj : ∀ a, μ a ≠ 0 → Function.Injective (ψ a)
  mem : ∀ a, μ a ≠ 0 → ∀ x, ψ a x ∈ A (col x)
  adj : ∀ a, μ a ≠ 0 → ∀ x y, H.Adj x y → K.Adj (ψ a x) (ψ a y)
  R_sub : ∀ a i, R a i ⊆ A i
  R_disj : ∀ a i j, i ≠ j → Disjoint (R a i) (R a j)
  notMem_R : ∀ a, μ a ≠ 0 → ∀ x i, ψ a x ∉ R a i
  R_ge : ∀ a, μ a ≠ 0 → ∀ i, ∀ r ≤ 12 * d, ∀ y : Fin r → V, (∀ k, y k ∈ others A i) →
    (#(com K (univ.image y) (A i)) : ℝ) / (4 * q) ≤ #(com K (univ.image y) (R a i))
  test : ∀ r ≤ 4 * d, ∀ X : Fin r ↪ ι, ∀ f : (Fin r → V) → ℝ, (∀ y, 0 ≤ f y) →
    ∑ a, μ a * f (ψ a ∘ X) ≤ (ξ ^ (100 * d))⁻¹ *
      √((∑ y ∈ Fintype.piFinset fun _ : Fin r => U, f y ^ 2) / (#U : ℝ) ^ r)

lemma CoreLaw.mono {K : SimpleGraph V} {H : SimpleGraph ι} {q : ℕ} {col : ι → Fin q} {U : Finset V}
    {A : Fin q → Finset V} {ξ ξ' : ℝ} {d : ℕ} (hξ : 0 < ξ) (h : ξ ≤ ξ')
    (L : CoreLaw K H col U A ξ' d) : Nonempty (CoreLaw K H col U A ξ d) := by
  obtain ⟨Ω, hΩ, μ, ψ, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := L
  refine ⟨⟨Ω, hΩ, μ, ψ, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun r hr X f hf => ?_⟩⟩
  refine (h10 r hr X f hf).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  gcongr

/-- Optimization of the parameter in a comparison. -/
lemma le_sqrt_of_forall {T A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (h : ∀ κ : ℝ, 0 < κ → T ≤ κ * A + B / κ) : T ≤ 2 * √(A * B) := by
  rcases hA.eq_or_lt with rfl | hA
  · rw [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hT
    push Not at hT
    have h1 := h (2 * B / T) (by positivity)
    have h2 : B / (2 * B / T) = T / 2 := by field_simp
    rw [h2] at h1; linarith
  · have hs : 0 < √(A * B) := Real.sqrt_pos.mpr (mul_pos hA hB)
    have h1 := h (√(A * B) / A) (by positivity)
    have h2 : √(A * B) / A * A = √(A * B) := by field_simp
    have h3 : B / (√(A * B) / A) = √(A * B) := by
      rw [div_div_eq_mul_div, div_eq_iff hs.ne', Real.mul_self_sqrt (by positivity)]; ring
    rw [h2, h3] at h1; linarith

lemma two_mul_sqrt_le {x y c : ℝ} (hc : 0 ≤ c) (h : 4 * x ≤ c ^ 2 * y) : 2 * √x ≤ c * √y := by
  have h1 : 2 * √x = √(4 * x) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : c * √y = √(c ^ 2 * y) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  rw [h1, h2]; exact Real.sqrt_le_sqrt h

lemma defect_pow_mono {θ : ℝ} {n p s : ℕ} (hn : 0 < n) (hp : 1 ≤ p) (hps : p ≤ s) :
    defect θ n ^ p ≤ defect θ n ^ s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold defect; split_ifs with h
  · rw [zero_pow (by omega), zero_pow (by omega)]
  · exact pow_le_pow_right₀ ((one_le_div hn').mpr (not_le.mp h).le) hps

/-- A moment bound for the defects gives a lower bound for the numbers of common neighbours. -/
lemma pow_le_of_defect {θ n e : ℝ} {r d c : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hθ : 0 < θ) (he : e ≤ 1)
    (hr : r ≤ 12 * d) (hc : 0 < c) (h : defect θ c ^ (192 * d) ≤ e * n ^ r) :
    θ ^ 16 ≤ (c : ℝ) ^ 16 * n := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  unfold defect at h
  split_ifs at h with h1
  · calc θ ^ 16 ≤ (c : ℝ) ^ 16 := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hn
  · have h2 : ((θ / c) ^ 16) ^ (12 * d) ≤ n ^ (12 * d) := by
      rw [← pow_mul, show 16 * (12 * d) = 192 * d by ring]
      calc _ ≤ e * n ^ r := h
        _ ≤ 1 * n ^ (12 * d) := by
          have := pow_le_pow_right₀ hn hr
          gcongr
        _ = _ := one_mul _
    have h3 := le_of_pow_le_pow_left₀ (by omega) (by linarith) h2
    rw [div_pow, div_le_iff₀ (by positivity)] at h3
    linarith

/-- The numerical conditions on the relative size. -/
lemma core_numbers {d b : ℕ} (hd : 1 ≤ d) (hb : 192 * d ≤ b) {ξ : ℝ} (hξ : 0 < ξ)
    (hξ' : ξ ≤ 1 / 32) :
    (32 / ξ ^ 2) ^ (2 * (4 * d)) * (4 * d : ℕ) * ((2 / ξ) ^ (4 * d) * ξ ^ b) ≤ 1 ∧
      4 * ((2 / ξ) ^ (4 * d) * ((32 / ξ ^ 2) ^ (2 * (4 * d)) * (1 + (4 * d : ℕ) * 4))) ≤
        ((ξ ^ (100 * d))⁻¹) ^ 2 := by
  have hu : 32 ≤ ξ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hξ]; linarith
  have h1 : 32 / ξ ^ 2 ≤ ξ⁻¹ ^ 3 := by
    rw [div_eq_mul_inv, ← inv_pow, pow_succ' _ 2]; gcongr
  have h2 : 2 / ξ ≤ ξ⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, pow_two]; gcongr; linarith
  have h3 : (16 * d + 1 : ℝ) ≤ ξ⁻¹ ^ d := by
    have h4 : ∀ e : ℕ, 1 ≤ e → 16 * e + 1 ≤ 32 ^ e := by
      intro e he
      induction e, he using Nat.le_induction with
      | base => norm_num
      | succ e _ ih => rw [pow_succ]; omega
    calc (16 * d + 1 : ℝ) ≤ 32 ^ d := by exact_mod_cast h4 d hd
      _ ≤ _ := by gcongr
  have h4 : ((32 / ξ ^ 2) ^ (2 * (4 * d)) : ℝ) ≤ ξ⁻¹ ^ (24 * d) := by
    calc _ ≤ (ξ⁻¹ ^ 3) ^ (2 * (4 * d)) := by gcongr
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have h5 : ((2 / ξ) ^ (4 * d) : ℝ) ≤ ξ⁻¹ ^ (8 * d) := by
    calc _ ≤ (ξ⁻¹ ^ 2) ^ (4 * d) := by gcongr
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hu1 : 1 ≤ ξ⁻¹ := by linarith
  constructor
  · have h6 : ((4 * d : ℕ) : ℝ) ≤ ξ⁻¹ ^ d := by push_cast; linarith
    calc _ ≤ ξ⁻¹ ^ (24 * d) * ξ⁻¹ ^ d * (ξ⁻¹ ^ (8 * d) * ξ ^ b) := by gcongr
      _ = ξ⁻¹ ^ (33 * d) * ξ ^ b := by ring
      _ ≤ ξ⁻¹ ^ b * ξ ^ b := by gcongr ?_ * _; exact pow_le_pow_right₀ hu1 (by omega)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hξ.ne', one_pow]
  · have h6 : (1 : ℝ) + (4 * d : ℕ) * 4 ≤ ξ⁻¹ ^ d := by push_cast; linarith
    have h7 : (4 : ℝ) ≤ ξ⁻¹ ^ d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    calc _ ≤ ξ⁻¹ ^ d * (ξ⁻¹ ^ (8 * d) * (ξ⁻¹ ^ (24 * d) * ξ⁻¹ ^ d)) := by gcongr
      _ = ξ⁻¹ ^ (34 * d) := by ring
      _ ≤ ξ⁻¹ ^ (200 * d) := pow_le_pow_right₀ hu1 (by omega)
      _ = _ := by rw [← inv_pow, ← pow_mul]; congr 1; ring

/-- The distribution of a good core configuration. -/
theorem Core.Good.exists_law {q J d : ℕ} {c : Core V ι q J} (hc : c.Good) [Nonempty ι]
    (hm : c.m = 4 * d) (hD : c.D = 12 * d) (hnone : 1 / (2 * (q : ℝ)) ≤ c.pr none)
    (hnum : 4 * ((2 / c.ξ) ^ (4 * d) * ((32 / c.ξ ^ 2) ^ (2 * (4 * d)) * (1 + (4 * d : ℕ) * 4))) ≤
        ((c.ξ ^ (100 * d))⁻¹) ^ 2) :
    Nonempty (CoreLaw c.K c.H c.col c.U c.A c.ξ d) := by
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra h
    have h1 : c.n = 0 := by
      have := not_nonempty_iff.mp h
      unfold Core.n; rw [eq_empty_of_isEmpty c.U]; simp
    exact hc.n_pos.ne' h1
  obtain ⟨μ, h0, h1, h2, h3⟩ := hc.family_valid.exists_dist (fun _ => v₀)
    (fun l ψ => c.Embeds l.1 ψ) (hc.success _)
  refine ⟨⟨_, inferInstance, μ, fun a => a.2, fun a i => cls a.1.1 (i, none) (c.A i), h0, h1,
    fun a ha => (h2 a ha).1, fun a ha x => cls_subset _ _ _ ((h2 a ha).2.1 x),
    fun a ha => (h2 a ha).2.2, fun a i => cls_subset a.1.1 _ _,
    fun a i j hij => disjoint_left.mpr fun v hv hv' => hij (Prod.mk.inj
      ((mem_cls.mp hv).2.symm.trans (mem_cls.mp hv').2)).1, fun a ha x i hx => ?_,
    fun a _ i r hr y hy => ?_, fun r hr X f hf => ?_⟩⟩
  · have h4 := (mem_cls.mp ((h2 a ha).2.1 x)).2
    have h5 := (mem_cls.mp hx).2
    rw [h4] at h5; simp at h5
  · rw [Core.com_cls]
    refine le_trans ?_ ((a.1.2 i none).1 r (by omega) y hy)
    have h4 : (0 : ℝ) ≤ #(com c.K (univ.image y) (c.A i)) := Nat.cast_nonneg _
    calc _ = 1 / (2 * (q : ℝ)) / 2 * #(com c.K (univ.image y) (c.A i)) := by
          rw [div_div, one_div_mul_eq_div]; congr 1; ring
      _ ≤ _ := by
          gcongr
          · exact (half_pos (hc.pr_pos _)).le
          · exact Subset.rfl
  · have hξ := hc.ξ_pos
    have hn := hc.n_pos
    let S := ∑ y ∈ Fintype.piFinset fun _ : Fin r => c.U, f y ^ 2
    have hS : 0 ≤ S := sum_nonneg fun y _ => sq_nonneg _
    have h4 : ∑ a, μ a * f (a.2 ∘ X) =
        ∑ a, μ a * (if Inj (a.2 ∘ X) then f (a.2 ∘ X) else 0) := by
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : μ a = 0
      · simp [ha]
      · rw [ite_eq_left (show Inj (a.2 ∘ X) from (h2 a ha).1.comp X.injective)]
    have h5 := h3 (fun _ ψ => if Inj (ψ ∘ X) then f (ψ ∘ X) else 0)
      (fun _ ψ => by split_ifs; exacts [hf _, le_rfl])
    rw [h4]
    have h6 : ∑ a, μ a * (if Inj (a.2 ∘ X) then f (a.2 ∘ X) else 0) ≤
        2 * √((2 / (c.ξ * c.n)) ^ r * S * ((32 / c.ξ ^ 2) ^ (2 * (4 * d)) * (1 + (4 * d : ℕ) * 4))) := by
      refine le_sqrt_of_forall (by positivity) (by positivity) fun κ hκ => h5.trans ?_
      have h7 := hc.test_le (fun _ => v₀) (by omega) X hf hκ
      rw [hm] at h7
      linarith
    refine h6.trans ?_
    have h7 : 0 ≤ (c.ξ ^ (100 * d))⁻¹ := by positivity
    have h8 : (2 / (c.ξ * c.n)) ^ r = (2 / c.ξ) ^ r / c.n ^ r := by
      rw [← div_pow, div_div]
    have h9 : (2 / c.ξ) ^ r ≤ (2 / c.ξ) ^ (4 * d) := pow_le_pow_right₀ hc.two_div_ge hr
    refine two_mul_sqrt_le h7 ?_
    change _ ≤ _ * (S / c.n ^ r)
    have h10 : 0 ≤ S / c.n ^ r := by positivity
    calc _ = 4 * ((2 / c.ξ) ^ r * ((32 / c.ξ ^ 2) ^ (2 * (4 * d)) * (1 + (4 * d : ℕ) * 4))) *
          (S / c.n ^ r) := by rw [h8]; ring
      _ ≤ 4 * ((2 / c.ξ) ^ (4 * d) * ((32 / c.ξ ^ 2) ^ (2 * (4 * d)) * (1 + (4 * d : ℕ) * 4))) *
          (S / c.n ^ r) := by gcongr
      _ ≤ _ := by gcongr

/-- **Core embeddings in given host sets.** The host sets `A i` of size at least `ξ #U` are given, with
nonempty common neighbourhoods and small moments of the defects, and the target is small. Then there
is a distribution of embeddings with reserves. -/
theorem exists_core_law {K : SimpleGraph V} {d b q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hb : 192 * d ≤ b) {U : Finset V} {ξ : ℝ} (hξ : 0 < ξ) (hξ32 : ξ ≤ 1 / 32)
    (hU : 1 ≤ ξ ^ 32 * #U) (hU2 : 2 ^ (100 * (q + d)) ≤ #U) {A : Fin q → Finset V}
    (hA : HostSets K U A ξ d b)
    [Nonempty ι] {H : SimpleGraph ι} (hH : DegenerateLE H d) {col : ι → Fin q}
    (hcol : ∀ x y, H.Adj x y → col x ≠ col y) (hι : 8192 * q * (Fintype.card ι : ℝ) ≤ ξ ^ 2 * #U) :
    Nonempty (CoreLaw K H col U A ξ d) := by
  have hξ1 : ξ ≤ 1 := hξ32.trans (by norm_num)
  have hUpos : 0 < #U := lt_of_lt_of_le (by positivity) hU2
  set n : ℝ := ((#U : ℕ) : ℝ) with hn
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr hUpos
  have hn0 : 0 < n := by linarith
  set ℓ := Nat.log 2 #U
  have hℓ : 100 * (q + d) ≤ ℓ := (Nat.le_log_iff_pow_le (by norm_num) hUpos.ne').mpr hU2
  have hℓ1 : 2 ^ ℓ ≤ #U := Nat.pow_log_le_self 2 hUpos.ne'
  have hℓ2 : #U < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hℓn : (2 : ℝ) ^ ℓ ≤ n := by rw [hn]; exact_mod_cast hℓ1
  have hℓn' : n ≤ 2 ^ (ℓ + 1) := by rw [hn]; exact_mod_cast hℓ2.le
  have hqℓ : q ≤ ℓ := by omega
  have hDℓ : 12 * d ≤ ℓ := by omega
  obtain ⟨rd, hrd1, hrd2⟩ := exists_rounds hH hd
  have hιU : Fintype.card ι ≤ #U := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (Fintype.card ι : ℝ) ≤ n := by
      calc (Fintype.card ι : ℝ) ≤ 8192 * q * Fintype.card ι :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
        _ ≤ ξ ^ 2 * n := hι
        _ ≤ n := mul_le_of_le_one_left hn0.le (pow_le_one₀ hξ.le hξ1)
    exact Nat.cast_le.mp this
  have hrdJ : ∀ x, rd x < ℓ + 1 := fun x => by
    have h1 : 1 ≤ #{y | rd x ≤ rd y} := card_pos.mpr ⟨x, by simp⟩
    have h2 : 2 ^ rd x ≤ #U := by
      calc 2 ^ rd x = 2 ^ rd x * 1 := (mul_one _).symm
        _ ≤ 2 ^ rd x * #{y | rd x ≤ rd y} := Nat.mul_le_mul_left _ h1
        _ ≤ _ := (hrd2 (rd x)).trans hιU
    exact Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le (by norm_num) hUpos.ne').mpr h2)
  have hθ : 0 < ξ ^ 2 * n := by positivity
  let κ : Core V ι q (ℓ + 1) := {
    K := K, H := H, U := U, A := A, col := col, rd := fun x => ⟨rd x, hrdJ x⟩
    pr := labelPr q (ℓ + 1), ξ := ξ, η := 2 ^ (ℓ / 2), ζ := ξ ^ b, m := 4 * d, D := 12 * d }
  have hcn : ∀ i, ∀ r ≤ κ.D, ∀ y : Fin r → V, (∀ k, y k ∈ others κ.A i) →
      κ.η ≤ #(κ.cn i y) := by
    intro i r hr y hy
    have h1 := ((hA i).2.2 r hr).1 y hy
    have h2 : defect (ξ ^ 2 * n) #(κ.cn i y) ^ (192 * d) ≤ ξ ^ b * n ^ r :=
      le_trans (single_le_sum (f := fun y : Fin r → V =>
        defect (ξ ^ 2 * n) #(com (K) (univ.image y) (A i)) ^ (192 * d))
        (fun y _ => pow_nonneg (defect_nonneg hθ.le _) _) (Fintype.mem_piFinset.mpr hy))
        ((hA i).2.2 r hr).2
    have h3 := pow_le_of_defect hd hn1 hθ (pow_le_one₀ hξ.le hξ1) hr
      (card_pos.mpr h1) h2
    by_contra h4
    push Not at h4
    have h5 : (#(κ.cn i y) : ℝ) ^ 16 < n ^ 8 := by
      calc _ < ((2 : ℝ) ^ (ℓ / 2)) ^ 16 := pow_lt_pow_left₀ h4 (Nat.cast_nonneg _) (by norm_num)
        _ = 2 ^ (ℓ / 2 * 16) := by rw [← pow_mul]
        _ ≤ 2 ^ (ℓ * 8) := two_pow_mono (by omega)
        _ = ((2 : ℝ) ^ ℓ) ^ 8 := by rw [pow_mul]
        _ ≤ n ^ 8 := by gcongr
    have h6 : ξ ^ 32 * n ^ 16 < n ^ 9 := by
      calc ξ ^ 32 * n ^ 16 = (ξ ^ 2 * n) ^ 16 := by ring
        _ ≤ _ := h3
        _ < n ^ 8 * n := mul_lt_mul_of_pos_right h5 hn0
        _ = n ^ 9 := by ring
    have h8 : n ^ 9 ≤ ξ ^ 32 * n ^ 16 := by
      calc n ^ 9 ≤ n ^ 15 := pow_le_pow_right₀ hn1 (by norm_num)
        _ = 1 * n ^ 15 := (one_mul _).symm
        _ ≤ ξ ^ 32 * n * n ^ 15 := by gcongr
        _ = _ := by ring
    linarith
  have hηn : κ.η ≤ κ.n := by
    change (2 : ℝ) ^ (ℓ / 2) ≤ n
    exact (two_pow_mono (Nat.div_le_self _ _)).trans hℓn
  have hnum := core_numbers hd hb hξ hξ32
  have hprpos : ∀ o, 0 < κ.pr o := fun o =>
    lt_of_lt_of_le (by positivity) (labelPr_ge (by omega : 1 ≤ q) (ℓ + 1) o)
  have hsum : ∑ a, κ.p a = 1 := labelPr_sum (by omega) _
  have hgood : κ.Good := {
    pr_pos := hprpos
    pr_sum := hsum
    A_sub := fun i => (hA i).1
    A_card := fun i => (hA i).2.1
    ξ_pos := hξ
    ξ_le := hξ1
    n_pos := hn0
    η_pos := by change (0 : ℝ) < 2 ^ (ℓ / 2); positivity
    cn_ge := hcn
    moment := fun i r hr => by
      have hr' : r ≤ 12 * d := by change r ≤ 4 * d at hr; omega
      refine (sum_le_sum fun y hy => ?_).trans ((hA i).2.2 r hr').2
      exact defect_pow_mono (card_pos.mpr (((hA i).2.2 r hr').1 y (Fintype.mem_piFinset.mp hy)))
        (by change 1 ≤ 4 * (4 * d); omega) (by change 4 * (4 * d) ≤ _; omega)
    ζ_nonneg := by change 0 ≤ ξ ^ b; positivity
    m_pos := by change 1 ≤ 4 * d; omega
    m_le := by change 4 * d ≤ 12 * d; omega
    proper := hcol
    deg := hrd1
    sparse := by
      have h1 := sum_one_div_roundPr (q := q) hrd2
      change 128 * ∑ x, 1 / roundPr q (rd x) ≤ ξ ^ 2 * n
      calc 128 * ∑ x, 1 / roundPr q (rd x) ≤ 128 * (64 * q * Fintype.card ι) := by gcongr
        _ = 8192 * q * Fintype.card ι := by ring
        _ ≤ _ := hι
    small := hnum.1
    tail := by
      have h1 := κ.tail_le (fun a => (hprpos _).le) hsum (fun i => (hA i).1) hn1 hηn hcn
        (π := 1 / (2 * q * (((ℓ + 1 : ℕ) + 1) * ((ℓ + 1 : ℕ) + 2)))) (by positivity)
        (labelPr_ge (by omega : 1 ≤ q) (ℓ + 1)) (by change (0 : ℝ) ≤ 2 ^ (ℓ / 2); positivity)
      refine h1.trans (le_trans (le_of_eq ?_) (union_bound (by omega) hqℓ hDℓ (by omega) hn1
        hℓn'))
      change (q : ℝ) * (((ℓ + 1 : ℕ) : ℝ) + 1) * ((((12 * d : ℕ) : ℝ) + 1) * n ^ (12 * d) + 1) * _ = _
      congr 2
      push_cast; ring }
  exact hgood.exists_law rfl rfl (labelPr_none_ge (by omega) _) hnum.2

/-- **The core lemma.** Let `H` be a nonempty `d`-degenerate graph with a proper colouring by `q ≥ 2`
colours, let `b ≥ 192d`, and let `0 < ξ ≤ 2^(-20qb)`. If a host `U` has at least `ξ^(-198)`
vertices and `H` has at most `ξ^198 #U` vertices, then in every two-colouring some colour has host
sets `A i ⊆ U` of size at least `ξ #U` with small moments of the defects, and a distribution of
embeddings of `H` with reserves. -/
theorem core_lemma (G : SimpleGraph V) {d b q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) (hb : 192 * d ≤ b) {U : Finset V}
    {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ (1 / 2) ^ (20 * q * b)) (hU : 1 ≤ ξ ^ 198 * #U)
    [Nonempty ι] {H : SimpleGraph ι} (hH : DegenerateLE H d) {col : ι → Fin q}
    (hcol : ∀ x y, H.Adj x y → col x ≠ col y) (hι : (Fintype.card ι : ℝ) ≤ ξ ^ 198 * #U) :
    ∃ c, ∃ A : Fin q → Finset V,
      HostSets (hue G c) U A ξ d b ∧ Nonempty (CoreLaw (hue G c) H col U A ξ d) := by
  have hqb : 192 ≤ q * b := by
    calc 192 ≤ 1 * b := by omega
      _ ≤ q * b := Nat.mul_le_mul_right _ (by omega)
  have hξ1 : ξ ≤ 1 := hξ'.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hξ32 : ξ ≤ 1 / 32 := hξ'.trans ((half_le (show 5 ≤ 20 * q * b by nlinarith)).trans
    (by norm_num))
  have hU2 : 2 ^ (3960 * (q * b)) ≤ #U := by
    have h1 : (1 : ℝ) ≤ ((1 / 2) ^ (20 * q * b)) ^ 198 * #U := hU.trans (by gcongr)
    rw [← pow_mul, show 20 * q * b * 198 = 3960 * (q * b) by ring, one_div, inv_pow,
      inv_mul_eq_div, one_le_div (by positivity)] at h1
    exact_mod_cast h1
  have hUpos : 0 < #U := lt_of_lt_of_le (by positivity) hU2
  obtain ⟨c, A, hA⟩ := exists_clique_hosts G (q := q) (b := b) (s := 192 * d) (k := 12 * d)
    (by omega) (by omega) hb (by omega) ((Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans hU2)
    hξ hξ'
  have hq8 : (8192 * q : ℝ) ≤ ξ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hξ]
    refine hξ'.trans ?_
    rw [one_div, inv_pow]
    gcongr
    have h3 : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
    have h4 : 8192 * q ≤ 2 ^ (20 * q * b) := by
      calc 8192 * q ≤ 2 ^ 13 * 2 ^ q := Nat.mul_le_mul (by norm_num) h3
        _ = 2 ^ (13 + q) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact_mod_cast h4
  refine ⟨c, A, hA, exists_core_law hd (by omega) hb hξ hξ32 (hU.trans ?_)
    ((Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans hU2) hA hH hcol ?_⟩
  · gcongr ?_ * _; exact pow_le_pow_of_le_one hξ.le hξ1 (by norm_num)
  · calc 8192 * q * (Fintype.card ι : ℝ) ≤ ξ⁻¹ * (ξ ^ 198 * #U) := by gcongr
      _ = ξ ^ 197 * #U := by field_simp
      _ ≤ ξ ^ 2 * #U := by gcongr ?_ * _; exact pow_le_pow_of_le_one hξ.le hξ1 (by norm_num)

/-- The core lemma with the written parameters `ξ = 2^(-10¹⁶ d²)`, `q = d + 1`, `D = 12d` and
`s = 64d`, for every `d ≥ 1`. The moments have the exponent `2s = 128d`. -/
theorem core_lemma_explicit (G : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) {U : Finset V} {ξ : ℝ}
    (hξ : ξ = (1 / 2) ^ (10 ^ 16 * d ^ 2)) (hU : 1 ≤ ξ ^ 198 * #U) [Nonempty ι] {H : SimpleGraph ι}
    (hH : DegenerateLE H d) {col : ι → Fin (d + 1)} (hcol : ∀ x y, H.Adj x y → col x ≠ col y)
    (hι : (Fintype.card ι : ℝ) ≤ ξ ^ 198 * #U) :
    ∃ c, ∃ A : Fin (d + 1) → Finset V,
      (∀ i, A i ⊆ U ∧ ξ * #U ≤ #(A i) ∧ ∀ r ≤ 12 * d,
        (∀ y : Fin r → V, (∀ k, y k ∈ others A i) →
          (com (hue G c) (univ.image y) (A i)).Nonempty) ∧
        ∑ y ∈ Fintype.piFinset fun _ : Fin r => others A i,
          defect (ξ ^ 2 * #U) #(com (hue G c) (univ.image y) (A i)) ^ (128 * d) ≤
            ξ ^ (9000000 * d) * (#U : ℝ) ^ r) ∧
      Nonempty (CoreLaw (hue G c) H col U A ξ d) := by
  have hξ0 : 0 < ξ := by rw [hξ]; positivity
  obtain ⟨c, A, hA, hL⟩ := core_lemma G hd (q := d + 1) (by omega) (b := 9000000 * d) (by omega) hξ0
    (by
      rw [hξ]
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      calc 20 * (d + 1) * (9000000 * d) ≤ 20 * (2 * d) * (9000000 * d) := by gcongr; omega
        _ = 360000000 * d ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)) hU hH hcol hι
  refine ⟨c, A, fun i => ⟨(hA i).1, (hA i).2.1, fun r hr => ⟨((hA i).2.2 r hr).1, ?_⟩⟩, hL⟩
  refine (sum_le_sum fun y hy => ?_).trans ((hA i).2.2 r hr).2
  exact defect_pow_mono (card_pos.mpr (((hA i).2.2 r hr).1 y (Fintype.mem_piFinset.mp hy)))
    (by omega) (by omega)

/-- **The family case.** The sets of a clean family are host sets with a core law, if the target is
small compared to them. -/
theorem CleanFamily.exists_core_law {G : SimpleGraph V} {c : Bool} {U : Finset V} {d b h a : ℕ}
    {A : Fin (d + 1) → Finset V} (hA : CleanFamily G c U ((1 / 2) ^ (h + 8)) A) (hd : 1 ≤ d)
    (hdh : d + 1 ≤ 2 ^ h) (ha : 5 ≤ a) (hAU : ∀ i, (#U : ℝ) ≤ 2 ^ a * #(A i))
    (hU : 2 ^ (32 * a) ≤ #U) (hU2 : 2 ^ (100 * (d + 1 + d)) ≤ #U) [Nonempty ι]
    {H : SimpleGraph ι} (hH : DegenerateLE H d) {col : ι → Fin (d + 1)}
    (hcol : ∀ x y, H.Adj x y → col x ≠ col y)
    (hι : 8192 * 2 ^ h * (Fintype.card ι : ℝ) ≤ (1 / 2) ^ (2 * a) * #U) {ξ : ℝ} (hξ : 0 < ξ)
    (hξa : ξ ≤ (1 / 2) ^ a) :
    HostSets (hue G c) U A ξ d b ∧ Nonempty (CoreLaw (hue G c) H col U A ξ d) := by
  have hUpos : 0 < #U := lt_of_lt_of_le (by positivity) hU2
  have hn0 : (0 : ℝ) < #U := by exact_mod_cast hUpos
  have hcard : ∀ i, (1 / 2 : ℝ) ^ a * #U ≤ #(A i) := fun i => by
    calc _ ≤ (1 / 2 : ℝ) ^ a * (2 ^ a * #(A i)) := by gcongr; exact hAU i
      _ = _ := by rw [← mul_assoc, half_mul_two, one_mul]
  have hhost : ∀ b : ℕ, ∀ ξ : ℝ, 0 < ξ → ξ ≤ (1 / 2) ^ a → HostSets (hue G c) U A ξ d b := by
    intro b ξ hξ hξa i
    have hlow : ∀ r ≤ 12 * d, ∀ y : Fin r → V, (∀ k, y k ∈ others A i) →
        (#(A i) : ℝ) / 2 ≤ #(com (hue G c) (univ.image y) (A i)) := by
      intro r hr y hy
      have h1 := hA.com_ge i (univ.image y) fun x hx => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp hx
        exact mem_others.mp (hy k)
      have h2 : (#(univ.image y) : ℝ) * (1 / 2) ^ (h + 8) ≤ 1 / 2 := by
        have h3 : #(univ.image y) ≤ 2 ^ (h + 4) := by
          refine card_image_le.trans ?_
          rw [card_univ, Fintype.card_fin, pow_add]; omega
        calc _ ≤ (2 : ℝ) ^ (h + 4) * (1 / 2) ^ (h + 4 + 4) := by gcongr; exact_mod_cast h3
          _ = ((1 / 2) ^ (h + 4) * 2 ^ (h + 4)) * (1 / 2) ^ 4 := by rw [pow_add _ (h + 4) 4]; ring
          _ ≤ _ := by rw [half_mul_two]; norm_num
      have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) #(A i))
      linarith
    have hApos : (0 : ℝ) < #(A i) := lt_of_lt_of_le (by positivity) (hcard i)
    refine ⟨hA.sub i, le_trans (by gcongr) (hcard i), fun r hr => ⟨fun y hy => ?_, ?_⟩⟩
    · have h1 := hlow r hr y hy
      exact card_pos.mp (by exact_mod_cast (half_pos hApos).trans_le h1)
    · rw [sum_eq_zero fun y hy => ?_]
      · positivity
      · have h1 := hlow r hr y (Fintype.mem_piFinset.mp hy)
        have h2 : ξ ^ 2 * #U ≤ #(A i) / 2 := by
          have h3 : ξ ≤ 1 / 2 := hξa.trans ((half_le (by omega : 1 ≤ a)).trans (by norm_num))
          calc ξ ^ 2 * #U = ξ * (ξ * #U) := by ring
            _ ≤ 1 / 2 * ((1 / 2) ^ a * #U) := by gcongr
            _ ≤ 1 / 2 * #(A i) := by gcongr; exact hcard i
            _ = _ := by ring
        rw [defect, ite_eq_left (h2.trans h1), zero_pow (by omega)]
  refine ⟨hhost b ξ hξ hξa, ?_⟩
  have h32 : (1 / 2 : ℝ) ^ a ≤ 1 / 32 := (half_le ha).trans (by norm_num)
  have h1 : (1 : ℝ) ≤ ((1 / 2) ^ a) ^ 32 * #U := by
    rw [← pow_mul]
    have h1 : (2 : ℝ) ^ (a * 32) ≤ #U := by rw [mul_comm]; exact_mod_cast hU
    calc (1 : ℝ) = (1 / 2) ^ (a * 32) * 2 ^ (a * 32) := (half_mul_two _).symm
      _ ≤ _ := by gcongr
  have h2 : 8192 * ((d + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) ≤ ((1 / 2) ^ a) ^ 2 * #U := by
    rw [← pow_mul, mul_comm a 2]
    refine le_trans ?_ hι
    gcongr
    exact_mod_cast hdh
  obtain ⟨L⟩ := SudakovDegenerateRamsey.exists_core_law hd (by omega : 1 ≤ d + 1)
    (le_refl (192 * d)) (by positivity) h32 h1 hU2 (hhost (192 * d) _ (by positivity) le_rfl)
    hH hcol h2
  exact L.mono hξ hξa

end

end SudakovDegenerateRamsey
