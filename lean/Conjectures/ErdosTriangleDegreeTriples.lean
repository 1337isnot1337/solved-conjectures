import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational

/-!
# Sharp degree bounds on one triangle

Formalization of the theorems of `results/erdos-triangle-degree-triples`, which answer Problem 2 of
L. Caccetta, P. Erdős and K. Vijayan, *On graphs with adjacent vertices of large degree* (1989).

Degrees are always degrees in the whole graph.  `HasTriangleDegrees G d₁ d₂ d₃` says that some
triangle of `G` has degrees `d₁ ≥ d₂ ≥ d₃`.  For `n² < 4m` and `m ≤ n.choose 2`, with
`μ = 2m/n²`, the three sharp integers are `L₁ = ⌈nμ⌉`, `L₂ = ⌈n B(μ)⌉` and `L₃ = ⌈n C(μ)⌉`.

Main statements: `sharp_triangle_degrees` (exact bounds), `feasible_triples_iff` and
`fixed_order_iff` (Problem 2), `max_edges`, the `strict_threshold_*` theorems (edge density above
`t`) and `admissible_iff` with the `exact_density_*` theorems (edge count exactly `tn²/2`).

Attribution.  Caccetta, Erdős and Vijayan proved the bound for two vertices (1989, Theorem 2) and
the bound for the smallest degree (1988, Theorem 3 and Remark 1) separately.  For `μ ≥ 5/8` the
three bounds hold together by Faudree's greedy choice and the partition argument of Bollobás and
Nikiforov.  The simultaneous statement for all densities above `1/2` is that of the written
result.  The joins used for sharpness adapt constructions of Caccetta, Erdős and Vijayan.
-/

open Filter Topology Finset

namespace ErdosTriangleDegreeTriples

/-! ## Definitions -/

/-- The degree of a vertex. -/
noncomputable def deg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ := (G.neighborSet v).ncard

/-- `x`, `y`, `z` are pairwise adjacent. -/
def IsTriangle {V : Type*} (G : SimpleGraph V) (x y z : V) : Prop :=
  G.Adj x y ∧ G.Adj y z ∧ G.Adj z x

/-- The ambient degrees of the vertices of one triangle, in nonincreasing order. -/
def HasTriangleDegrees {n : ℕ} (G : SimpleGraph (Fin n)) (d₁ d₂ d₃ : ℕ) : Prop :=
  d₃ ≤ d₂ ∧ d₂ ≤ d₁ ∧
  ∃ x y z : Fin n, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    (G.neighborSet x).ncard = d₁ ∧
    (G.neighborSet y).ncard = d₂ ∧
    (G.neighborSet z).ncard = d₃

/-- One triangle of `G` has sorted degrees strictly above `a n`, `b n`, `c n`. -/
def Meets {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : ℝ) : Prop :=
  ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧
    a * (n : ℝ) < (d₁ : ℝ) ∧ b * (n : ℝ) < (d₂ : ℝ) ∧ c * (n : ℝ) < (d₃ : ℝ)

/-- The density `2m/n²`. -/
noncomputable def dens (n m : ℕ) : ℝ := 2 * (m : ℝ) / (n : ℝ) ^ 2

/-- The second endpoint. -/
noncomputable def B (t : ℝ) : ℝ := 2 * Real.sqrt t - 1

/-- The third endpoint. -/
noncomputable def C (t : ℝ) : ℝ :=
  if t ≤ 5 / 8 then (2 - Real.sqrt (4 - 6 * t)) / 3 else Real.sqrt (2 * t - 1)

/-- The inverse of `C`. -/
noncomputable def F (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 2 * x - 3 * x ^ 2 / 2 else (1 + x ^ 2) / 2

/-- The sharp bound on the largest degree. -/
noncomputable def L₁ (n m : ℕ) : ℕ := ⌈(n : ℝ) * dens n m⌉₊

/-- The sharp bound on the middle degree. -/
noncomputable def L₂ (n m : ℕ) : ℕ := ⌈(n : ℝ) * B (dens n m)⌉₊

/-- The sharp bound on the smallest degree. -/
noncomputable def L₃ (n m : ℕ) : ℕ := ⌈(n : ℝ) * C (dens n m)⌉₊

/-- Edge count attached to a largest-degree bound `k`. -/
def E₁ (n k : ℕ) : ℕ := n * k / 2

/-- Edge count attached to a middle-degree bound `k`. -/
def E₂ (n k : ℕ) : ℕ := (n + k) ^ 2 / 8

/-- Edge count attached to a smallest-degree bound `k`. -/
def E₃ (n k : ℕ) : ℕ := if 2 * k ≤ n then (4 * n * k - 3 * k ^ 2) / 4 else (n ^ 2 + k ^ 2) / 4

/-! ## The endpoint functions -/

lemma F_strictMonoOn : StrictMonoOn F (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  unfold F
  split_ifs with h1 h2 h2
  · nlinarith [mul_pos (sub_pos.2 hxy) (show 0 < 4 - 3 * (x + y) by linarith)]
  · have h3 : 2 * x - 3 * x ^ 2 / 2 ≤ 5 / 8 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 5 - 6 * x by linarith)]
    nlinarith
  · linarith
  · nlinarith

lemma C_spec {t : ℝ} (h1 : 1 / 2 < t) (h2 : t < 1) :
    1 / 3 < C t ∧ C t < 1 ∧
      ((t ≤ 5 / 8 ∧ C t ≤ 1 / 2 ∧ t = 2 * C t - 3 * C t ^ 2 / 2) ∨
        (5 / 8 < t ∧ 1 / 2 < C t ∧ t = (1 + C t ^ 2) / 2)) := by
  unfold C
  split_ifs with h
  · have h0 : 0 ≤ 4 - 6 * t := by linarith
    have hs := Real.sq_sqrt h0
    have hs0 := Real.sqrt_nonneg (4 - 6 * t)
    have hs1 : Real.sqrt (4 - 6 * t) < 1 := by nlinarith
    have hs2 : 1 / 2 ≤ Real.sqrt (4 - 6 * t) := by nlinarith
    refine ⟨by linarith, by linarith, Or.inl ⟨h, by linarith, by nlinarith⟩⟩
  · push Not at h
    have h0 : 0 ≤ 2 * t - 1 := by linarith
    have hs := Real.sq_sqrt h0
    have hs0 := Real.sqrt_nonneg (2 * t - 1)
    have hs1 : Real.sqrt (2 * t - 1) < 1 := by nlinarith
    have hs2 : 1 / 2 < Real.sqrt (2 * t - 1) := by nlinarith
    exact ⟨by linarith, hs1, Or.inr ⟨h, hs2, by linarith⟩⟩

lemma F_C {t : ℝ} (h1 : 1 / 2 < t) (h2 : t < 1) : F (C t) = t := by
  rcases (C_spec h1 h2).2.2 with ⟨_, h, e⟩ | ⟨_, h, e⟩
  · rw [F, ite_eq_left h]; exact e.symm
  · rw [F, ite_eq_right (not_le.2 h)]; exact e.symm

lemma F_half : F (1 / 3) = 1 / 2 := by rw [F, ite_eq_left (by norm_num)]; norm_num

lemma B_half : B (1 / 2) = Real.sqrt 2 - 1 := by
  have h : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination (-1 / 4 : ℝ) * this
  unfold B; rw [h]; ring

lemma C_half : C (1 / 2) = 1 / 3 := by
  unfold C; rw [ite_eq_left (by norm_num)]; norm_num

lemma B_strictMono {s t : ℝ} (hs : 0 ≤ s) (h : s < t) : B s < B t := by
  unfold B; linarith [Real.sqrt_lt_sqrt hs h]

lemma C_strictMono {s t : ℝ} (hs : 1 / 2 ≤ s) (h : s < t) (ht : t < 1) : C s < C t := by
  have ht' : 1 / 2 < t := lt_of_le_of_lt hs h
  have c := C_spec ht' ht
  rcases hs.eq_or_lt with e | hs'
  · rw [← e, C_half]; exact c.1
  have d := C_spec hs' (h.trans ht)
  refine (F_strictMonoOn.lt_iff_lt ?_ ?_).1 ?_
  · exact Set.mem_Ici.2 (by linarith [d.1])
  · exact Set.mem_Ici.2 (by linarith [c.1])
  · rw [F_C hs' (h.trans ht), F_C ht' ht]; exact h

lemma continuous_B : Continuous B := by unfold B; fun_prop

lemma continuous_C : Continuous C := by
  unfold C
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  subst hx
  have a : Real.sqrt (4 - 6 * (5 / 8)) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have b : Real.sqrt (2 * (5 / 8) - 1) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [a, b]; norm_num

lemma order_C_B {t : ℝ} (h1 : 1 / 2 < t) (h2 : t < 1) : C t < B t ∧ B t < t := by
  have hs := Real.sq_sqrt (show 0 ≤ t by linarith)
  have hs0 := Real.sqrt_nonneg t
  have c := C_spec h1 h2
  constructor
  · have key : (1 + C t) ^ 2 < 4 * t := by
      rcases c.2.2 with ⟨_, h, e⟩ | ⟨_, h, e⟩
      · nlinarith [mul_nonneg (show 0 ≤ C t - 1 / 3 by linarith [c.1]) (sub_nonneg.2 h)]
      · nlinarith [mul_pos (sub_pos.2 c.2.1) (sub_pos.2 c.2.1)]
    unfold B
    nlinarith [c.1]
  · have : Real.sqrt t ≠ 1 := fun h => by rw [h] at hs; linarith
    have : 0 < (1 - Real.sqrt t) ^ 2 := by
      have : (1 - Real.sqrt t) ≠ 0 := sub_ne_zero.2 (Ne.symm ‹_›)
      positivity
    unfold B
    nlinarith

/-! ## Finding the triangle -/

section Find

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma deg_eq_card (v : V) : deg G v = #(univ.filter (G.Adj v)) := by
  rw [deg, ← Set.ncard_coe_finset]; congr 1; ext; simp

set_option maxHeartbeats 1000000 in
-- one long counting argument
/-- Three real bounds hold on one triangle. -/
theorem exists_triangle [Nonempty V] (μ : ℝ) (h1 : 1 / 2 < μ) (h2 : μ < 1)
    (hsum : ∑ v, (deg G v : ℝ) = μ * (Fintype.card V : ℝ) ^ 2) :
    ∃ x y z : V, IsTriangle G x y z ∧ μ * Fintype.card V ≤ deg G x ∧
      B μ * Fintype.card V ≤ deg G y ∧ C μ * Fintype.card V ≤ deg G z := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card V : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  rw [← hN] at hsum ⊢
  obtain ⟨hC3, hC1, hcases⟩ := C_spec h1 h2
  obtain ⟨hCB, hBμ⟩ := order_C_B h1 h2
  have hs := Real.sq_sqrt (show 0 ≤ μ by linarith)
  have hsqrtμ : (1 + B μ) ^ 2 = 4 * μ := by unfold B; linear_combination 4 * hs
  have hB1 : B μ < 1 := hBμ.trans h2
  have hB3 : 1 / 3 < B μ := hC3.trans hCB
  -- normalised degrees
  set d : V → ℝ := fun x => (deg G x : ℝ) / N with hd
  have hdeg : ∀ x, (deg G x : ℝ) = d x * N := fun x => by
    simp only [hd]; exact (div_mul_cancel₀ _ hN0.ne').symm
  have hsumd : ∑ x, d x = μ * N := by
    simp only [hd]; rw [← sum_div, hsum]; field_simp
  set S : Finset V := univ.filter (fun x => C μ ≤ d x) with hS
  set Z : Finset V := univ.filter (fun x => ¬ C μ ≤ d x) with hZ
  set nb : V → Finset V := fun x => S.filter (G.Adj x) with hnb
  set r : V → ℝ := fun x => (#(nb x) : ℝ) / N with hr
  have hcardr : ∀ x, (#(nb x) : ℝ) = r x * N := fun x => by
    simp only [hr]; exact (div_mul_cancel₀ _ hN0.ne').symm
  have hSZ : (#S : ℝ) + #Z = N := by
    rw [hN]; exact_mod_cast card_filter_add_card_filter_not (s := univ) (fun x => C μ ≤ d x)
  have hsplit : ∀ x, deg G x = #(nb x) + #(Z.filter (G.Adj x)) := by
    intro x
    rw [deg_eq_card, ← card_filter_add_card_filter_not (s := univ.filter (G.Adj x))
      (fun y => C μ ≤ d y)]
    simp only [hnb, hS, hZ, filter_filter, and_comm]
  -- the chosen vertex
  set P : Finset V := univ.filter (fun x => μ ≤ d x) with hP
  have hPne : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : ∑ x, d x < ∑ _x : V, μ := by
      refine sum_lt_sum_of_nonempty univ_nonempty (fun x _ => ?_)
      by_contra hx
      have : x ∈ P := by simp [hP, not_lt.1 hx]
      rw [h] at this; simp at this
    rw [hsumd, sum_const, card_univ, nsmul_eq_mul, ← hN] at this
    linarith [mul_comm μ N]
  obtain ⟨v, hvP, hvmax⟩ := P.exists_max_image r hPne
  have hdv : μ ≤ d v := (mem_filter.1 hvP).2
  set U : Finset V := nb v with hU
  set W : Finset V := S \ U with hW
  have hUS : U ⊆ S := filter_subset _ _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (#U : ℝ) / N := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (#W : ℝ) / N := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (#Z : ℝ) / N := ⟨_, rfl⟩
  have hUq : (#U : ℝ) = q * N := by rw [hq]; exact (div_mul_cancel₀ _ hN0.ne').symm
  have hWw : (#W : ℝ) = w * N := by rw [hw]; exact (div_mul_cancel₀ _ hN0.ne').symm
  have hZz : (#Z : ℝ) = z * N := by rw [hz]; exact (div_mul_cancel₀ _ hN0.ne').symm
  have hq0 : 0 ≤ q := hq ▸ div_nonneg (Nat.cast_nonneg _) hN0.le
  have hw0 : 0 ≤ w := hw ▸ div_nonneg (Nat.cast_nonneg _) hN0.le
  have hz0 : 0 ≤ z := hz ▸ div_nonneg (Nat.cast_nonneg _) hN0.le
  have hWU : (#W : ℝ) + #U = #S := by exact_mod_cast card_sdiff_add_card_eq_card hUS
  have hqwz : q + w + z = 1 := by
    rw [hq, hw, hz]; field_simp; linarith
  have hrv : r v = q := by rw [hq]
  have hdr : ∀ x, d x ≤ r x + z := by
    intro x
    have h : (deg G x : ℝ) ≤ #(nb x) + #Z := by
      rw [hsplit x]; exact_mod_cast Nat.add_le_add_left (card_filter_le _ _) _
    rw [hdeg, hcardr, hZz] at h
    exact le_of_mul_le_mul_right (by linarith) hN0
  have hrd : ∀ x, r x ≤ d x := by
    intro x
    have h : (#(nb x) : ℝ) ≤ deg G x := by
      rw [hsplit x]; exact_mod_cast Nat.le_add_right _ _
    rw [hdeg, hcardr] at h
    exact le_of_mul_le_mul_right h hN0
  have hdmax : ∀ x, d x ≤ q + z := by
    intro x
    by_cases hx : μ ≤ d x
    · have := hvmax x (mem_filter.2 ⟨mem_univ _, hx⟩)
      linarith [hdr x]
    · linarith [hdr v]
  -- it suffices to find an edge inside `U`
  suffices h : ∃ x ∈ U, ∃ y ∈ U, G.Adj x y ∧ B μ ≤ d x by
    obtain ⟨x, hx, y, hy, hxy, hBx⟩ := h
    have hxv : G.Adj v x := (mem_filter.1 hx).2
    have hyv : G.Adj v y := (mem_filter.1 hy).2
    have hyC : C μ ≤ d y := (mem_filter.1 (hUS hy)).2
    refine ⟨v, x, y, ⟨hxv, hxy, hyv.symm⟩, ?_, ?_, ?_⟩
    · rw [hdeg]; exact mul_le_mul_of_nonneg_right hdv hN0.le
    · rw [hdeg]; exact mul_le_mul_of_nonneg_right hBx hN0.le
    · rw [hdeg]; exact mul_le_mul_of_nonneg_right hyC hN0.le
  by_contra hno
  push Not at hno
  have hUr : ∀ x ∈ U, B μ ≤ d x → r x ≤ w := by
    intro x hx hBx
    have hsub : nb x ⊆ W := by
      intro y hy
      obtain ⟨hyS, hxy⟩ := mem_filter.1 hy
      refine mem_sdiff.2 ⟨hyS, fun hyU => ?_⟩
      exact absurd hBx (not_le.2 (hno x hx y hyU hxy))
    have h : (#(nb x) : ℝ) ≤ #W := by exact_mod_cast card_le_card hsub
    rw [hcardr, hWw] at h
    exact le_of_mul_le_mul_right h hN0
  -- the degree sum, split into `W`, `U` and `Z`
  have htotal : μ * N = ∑ x ∈ W, d x + ∑ x ∈ U, d x + ∑ x ∈ Z, d x := by
    rw [hW, sum_sdiff hUS, ← hsumd]
    exact (sum_filter_add_sum_filter_not univ (fun x => C μ ≤ d x) d).symm
  have hbound : ∀ (s : Finset V) (c : ℝ), (∀ x ∈ s, d x ≤ c) → ∑ x ∈ s, d x ≤ #s * c := by
    intro s c h
    simpa [nsmul_eq_mul] using sum_le_card_nsmul s d c h
  have hWsum : ∑ x ∈ W, d x ≤ w * N * (q + z) := hWw ▸ hbound W _ (fun x _ => hdmax x)
  have hZd : ∀ x ∈ Z, d x < C μ := fun x hx => not_le.1 (mem_filter.1 hx).2
  have hZsum : ∑ x ∈ Z, d x ≤ z * N * C μ := hZz ▸ hbound Z _ (fun x hx => (hZd x hx).le)
  have hqz : q + z = 1 - w := by linarith
  -- `1 - q ≥ B`
  have hBq : B μ ≤ 1 - q := by
    by_contra hcon
    push Not at hcon
    have hUB : ∀ x ∈ U, d x < B μ := by
      intro x hx
      by_contra h
      push Not at h
      have := hUr x hx h
      linarith [hdr x]
    have hqpos : 0 < q := by linarith
    have hUne : U.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < #U := by rw [hUq]; positivity
      exact_mod_cast this
    have hUsum : ∑ x ∈ U, d x < q * N * B μ := by
      have := sum_lt_sum_of_nonempty hUne hUB
      rwa [sum_const, nsmul_eq_mul, hUq] at this
    have key : w * (1 - w) + q * B μ + z * C μ ≤ μ := by
      have a1 : z * C μ ≤ z * B μ := mul_le_mul_of_nonneg_left hCB.le hz0
      have a2 : (q + z) * B μ = (1 - w) * B μ := by rw [hqz]
      nlinarith [sq_nonneg (1 - w - (w + B μ))]
    have : μ * N < (w * (1 - w) + q * B μ + z * C μ) * N := by
      rw [hqz] at hWsum
      linarith
    exact absurd (lt_of_mul_lt_mul_right this hN0.le) (not_lt.2 key)
  have hUd : ∀ x ∈ U, d x ≤ 1 - q := by
    intro x hx
    by_cases h : B μ ≤ d x
    · have := hUr x hx h
      linarith [hdr x]
    · linarith
  have hUsum : ∑ x ∈ U, d x ≤ q * N * (1 - q) := hUq ▸ hbound U _ hUd
  -- `Z` is not empty
  have hzpos : 0 < z := by
    rcases hz0.eq_or_lt with h | h
    swap
    · exact h
    exfalso
    have hw' : w = 1 - q := by linarith
    have : μ * N ≤ (2 * q * (1 - q)) * N := by
      rw [← h] at hWsum hZsum
      rw [hw', add_zero] at hWsum
      linarith
    have := le_of_mul_le_mul_right this hN0
    nlinarith [sq_nonneg (2 * q - 1)]
  have hZne : Z.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #Z := by rw [hZz]; positivity
    exact_mod_cast this
  have hZlt : ∑ x ∈ Z, d x < z * N * C μ := by
    have := sum_lt_sum_of_nonempty hZne hZd
    rwa [sum_const, nsmul_eq_mul, hZz] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = q * (1 - q) + w * (1 - w) + C μ * z := ⟨_, rfl⟩
  have hμQ : μ < Q := by
    have : μ * N < Q * N := by
      rw [hqz] at hWsum
      rw [hQ]; linarith
    exact lt_of_mul_lt_mul_right this hN0.le
  have hQ2 : 2 * Q = 1 + C μ ^ 2 - (z - C μ) ^ 2 - (q - w) ^ 2 := by
    have : z = 1 - q - w := by linarith
    rw [hQ, this]; ring
  rcases hcases with ⟨_, hChalf, hμC⟩ | ⟨_, _, hμC⟩
  swap
  · linarith [sq_nonneg (z - C μ), sq_nonneg (q - w)]
  rcases hChalf.eq_or_lt with hCh | hChalf
  · rw [hCh] at hμC hQ2
    linarith [sq_nonneg (z - 1 / 2), sq_nonneg (q - w)]
  -- the lower density range
  obtain ⟨c, hc⟩ : ∃ c, c = C μ := ⟨_, rfl⟩
  rw [← hc] at hμC hQ2 hChalf hC3 hCB hQ hZlt
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * c - 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 - c - z := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = q - w := ⟨_, rfl⟩
  have hK0 : 0 < K := by linarith
  have hid : 2 * (Q - μ) = (z - K) * T - h ^ 2 := by
    rw [hK, hT, hh]; linear_combination hQ2 - 2 * hμC
  have hpos : 0 < (z - K) * T - h ^ 2 := by linarith
  have hT0 : 0 < T := by
    by_contra hcon
    push Not at hcon
    have : K ≤ z := by linarith
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 this) hcon, sq_nonneg h, hpos]
  have hTle : T ≤ 2 / 3 := by linarith
  have hKz : K < z := by
    by_contra hcon
    push Not at hcon
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcon) hT0.le, sq_nonneg h, hpos]
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (Q - μ) / (z * T) := ⟨_, rfl⟩
  have hzT : 0 < z * T := mul_pos hzpos hT0
  have hlam0 : 0 < lam := by rw [hlam]; exact div_pos (by linarith) hzT
  have hlamzT : lam * z * T = Q - μ := by rw [hlam]; field_simp
  have hlamz : 2 * lam * z = z - K - h ^ 2 / T := by
    have : 2 * lam * z * T = (z - K) * T - h ^ 2 := by rw [← hid, ← hlamzT]; ring
    field_simp
    linear_combination this
  have hz1 : z ≤ 1 := by linarith
  have hlamK : lam ≤ (1 - K) / 2 := by
    have h1' : 2 * lam * z ≤ z - K := by
      have : 0 ≤ h ^ 2 / T := by positivity
      linarith
    have h2' : z - K ≤ (1 - K) * z := by
      linarith only [mul_nonneg hK0.le (sub_nonneg.2 hz1)]
    have : lam * z ≤ (1 - K) / 2 * z := by linarith only [h1', h2']
    exact le_of_mul_le_mul_right this hzpos
  have hlam1 : lam ≤ 1 / 2 := by linarith
  have hlamC : (1 + lam) * c ≤ μ := by
    have : lam * c ≤ (2 - 3 * c) / 2 * c :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h3CB : 1 / 6 ≤ 3 * c - 2 * B μ := by
    have e : (3 * c + 11 / 6) ^ 2 - 16 * μ = 1 / 36 + (c - 1 / 3) + 33 * (c - 1 / 3) ^ 2 := by
      rw [hμC]; ring
    have : 4 * Real.sqrt μ ≤ 3 * c + 11 / 6 := by
      refine (sq_le_sq₀ (by positivity) (by linarith)).1 ?_
      nlinarith [sq_nonneg (c - 1 / 3)]
    unfold B; linarith
  have hsecond : B μ ≤ 1 - q - lam * z := by
    have e : 2 * (1 - q - lam * z - B μ) = (h - T / 2) ^ 2 / T + 3 * c - 2 * B μ - T / 4 := by
      have hq' : 2 * q = 1 - z + h := by linarith
      have e' : (h - T / 2) ^ 2 / T = h ^ 2 / T - h + T / 4 := by field_simp; ring
      rw [e']
      linear_combination (-1 : ℝ) * hq' - hlamz + hK
    have : 0 ≤ (h - T / 2) ^ 2 / T := by positivity
    linarith
  obtain ⟨f, hf⟩ : ∃ f : V → ℝ, f = fun x => (1 - lam) * d x + lam * r x := ⟨_, rfl⟩
  have hfle : ∀ x, f x ≤ r x + (1 - lam) * z := by
    intro x
    have := mul_le_mul_of_nonneg_left (hdr x) (show 0 ≤ 1 - lam by linarith)
    simp only [hf]; linarith
  have hcross : ∑ x ∈ S, (d x - r x) ≤ ∑ a ∈ Z, d a := by
    have hnat : ∑ x ∈ S, #(Z.filter (G.Adj x)) ≤ ∑ a ∈ Z, deg G a := by
      have e : ∑ x ∈ S, #(Z.filter (G.Adj x)) = ∑ a ∈ Z, #(S.filter (G.Adj a)) := by
        refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj).trans ?_
        refine sum_congr rfl fun a _ => ?_
        congr 1
        ext x
        simp [bipartiteBelow, G.adj_comm]
      rw [e]
      refine sum_le_sum fun a _ => ?_
      rw [deg_eq_card]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    have hcast : ∑ x ∈ S, (#(Z.filter (G.Adj x)) : ℝ) ≤ ∑ a ∈ Z, (deg G a : ℝ) := by
      exact_mod_cast hnat
    have e1 : ∑ x ∈ S, (#(Z.filter (G.Adj x)) : ℝ) = (∑ x ∈ S, (d x - r x)) * N := by
      rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      have : (deg G x : ℝ) = #(nb x) + #(Z.filter (G.Adj x)) := by exact_mod_cast hsplit x
      rw [hdeg, hcardr] at this
      linear_combination -this
    have e2 : ∑ a ∈ Z, (deg G a : ℝ) = (∑ a ∈ Z, d a) * N := by
      rw [sum_mul]; exact sum_congr rfl fun a _ => hdeg a
    rw [e1, e2] at hcast
    exact le_of_mul_le_mul_right hcast hN0
  have hSsum : ∑ x ∈ S, d x = μ * N - ∑ x ∈ Z, d x := by
    have : ∑ x ∈ S, d x = ∑ x ∈ W, d x + ∑ x ∈ U, d x := by rw [hW, sum_sdiff hUS]
    linarith
  have hfsum : ∑ x ∈ S, f x = ∑ x ∈ S, d x - lam * ∑ x ∈ S, (d x - r x) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [hf]; ring
  have hflow : (μ - (1 + lam) * c * z) * N < ∑ x ∈ S, f x := by
    have := mul_le_mul_of_nonneg_left (hcross.trans hZlt.le) hlam0.le
    rw [hfsum, hSsum]
    linarith
  have hex : ∃ x ∈ S, μ < f x := by
    by_contra hcon
    push Not at hcon
    have h1' : ∑ x ∈ S, f x ≤ #S * μ := by
      simpa [nsmul_eq_mul] using sum_le_card_nsmul S f μ hcon
    have hScard : (#S : ℝ) = (1 - z) * N := by linear_combination hSZ - hZz
    have h2' : μ * (1 - z) ≤ μ - (1 + lam) * c * z := by
      nlinarith [mul_le_mul_of_nonneg_right hlamC hz0]
    have h3' := mul_le_mul_of_nonneg_right h2' hN0.le
    rw [hScard] at h1'
    linarith
  have hfmax : ∀ x, f x ≤ 1 - w - lam * z := by
    obtain ⟨x₀, _, hx₀⟩ := hex
    have key : ∀ x, μ < f x → f x ≤ 1 - w - lam * z := by
      intro x hx
      have hfd : f x ≤ d x := by
        have := mul_le_mul_of_nonneg_left (hrd x) hlam0.le
        simp only [hf]; linarith
      have hrq : r x ≤ q := by
        have := hvmax x (mem_filter.2 ⟨mem_univ _, by linarith⟩)
        linarith
      have := hfle x
      linarith
    intro x
    rcases le_or_gt (f x) μ with h | h
    · linarith [key x₀ hx₀]
    · exact key x h
  have hfU : ∀ x ∈ U, f x ≤ 1 - q - lam * z := by
    intro x hx
    by_cases hb : B μ ≤ d x
    · have := hUr x hx hb
      have := hfle x
      linarith
    · have := mul_le_mul_of_nonneg_left (hrd x) hlam0.le
      have : f x ≤ d x := by simp only [hf]; linarith
      linarith
  have hfW : ∑ x ∈ W, f x ≤ w * N * (1 - w - lam * z) := by
    have := sum_le_card_nsmul W f _ (fun x _ => hfmax x)
    rwa [nsmul_eq_mul, hWw] at this
  have hfUs : ∑ x ∈ U, f x ≤ q * N * (1 - q - lam * z) := by
    have := sum_le_card_nsmul U f _ hfU
    rwa [nsmul_eq_mul, hUq] at this
  have hfS : ∑ x ∈ S, f x = ∑ x ∈ W, f x + ∑ x ∈ U, f x := by rw [hW, sum_sdiff hUS]
  have hfinal : μ * N < (w * (1 - w - lam * z) + q * (1 - q - lam * z) + (1 + lam) * c * z) * N := by
    linarith
  have hfinal' := lt_of_mul_lt_mul_right hfinal hN0.le
  have e : w * (1 - w - lam * z) + q * (1 - q - lam * z) + (1 + lam) * c * z
      = Q - lam * z * T := by
    have : q + w = 1 - z := by linarith
    rw [hQ, hT]
    linear_combination (-lam * z) * this
  linarith

end Find

/-! ## Graph constructions -/

section Constructions

variable {V W : Type*} [Fintype V] [Fintype W]

lemma sum_deg (G : SimpleGraph V) : ∑ v, deg G v = 2 * G.edgeSet.ncard := by
  classical
  simp only [deg, G.ncard_neighborSet]
  rw [G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
  rfl

lemma deg_mono {G H : SimpleGraph V} (h : H ≤ G) (v : V) : deg H v ≤ deg G v :=
  Set.ncard_le_ncard (fun _ hw => h hw) (Set.toFinite _)

omit [Fintype V] in
lemma exists_le_ncard_edgeSet (G : SimpleGraph V) {m : ℕ} (h : m ≤ G.edgeSet.ncard) :
    ∃ H ≤ G, H.edgeSet.ncard = m := by
  obtain ⟨s, hs, hc⟩ := Set.exists_subset_card_eq h
  refine ⟨SimpleGraph.fromEdgeSet s, ?_, ?_⟩
  · intro a b hab
    exact hs ((SimpleGraph.fromEdgeSet_adj _).1 hab).1
  · rw [SimpleGraph.edgeSet_fromEdgeSet, ← hc]
    congr 1
    refine sdiff_eq_left.2 (Set.disjoint_left.2 fun e he => ?_)
    exact G.not_isDiag_of_mem_edgeSet (hs he)

/-- The join of two graphs. -/
def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ completeBipartiteGraph V W

lemma deg_join_inl (G : SimpleGraph V) (H : SimpleGraph W) (a : V) :
    deg (join G H) (.inl a) = deg G a + Fintype.card W := by
  have : (join G H).neighborSet (.inl a)
      = Sum.inl '' G.neighborSet a ∪ Set.range Sum.inr := by
    ext (x | x) <;> simp [join]
  rw [deg, this, Set.ncard_union_eq (by
    rw [Set.disjoint_left]; rintro _ ⟨x, _, rfl⟩ ⟨y, hy⟩; simp at hy),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]
  rfl

lemma deg_join_inr (G : SimpleGraph V) (H : SimpleGraph W) (b : W) :
    deg (join G H) (.inr b) = deg H b + Fintype.card V := by
  have : (join G H).neighborSet (.inr b)
      = Sum.inr '' H.neighborSet b ∪ Set.range Sum.inl := by
    ext (x | x) <;> simp [join]
  rw [deg, this, Set.ncard_union_eq (by
    rw [Set.disjoint_left]; rintro _ ⟨x, _, rfl⟩ ⟨y, hy⟩; simp at hy),
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]
  rfl

lemma card_edges_join (G : SimpleGraph V) (H : SimpleGraph W) :
    (join G H).edgeSet.ncard
      = G.edgeSet.ncard + H.edgeSet.ncard + Fintype.card V * Fintype.card W := by
  have h := sum_deg (join G H)
  rw [Fintype.sum_sum_type] at h
  simp only [deg_join_inl, deg_join_inr, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, sum_deg] at h
  rw [Nat.mul_comm (Fintype.card W)] at h
  omega

/-- A graph with `⌊sr/2⌋` edges and maximum degree at most `r`. -/
lemma exists_bounded_degree (s r : ℕ) (h : r < s) :
    ∃ G : SimpleGraph (Fin s), G.edgeSet.ncard = s * r / 2 ∧ ∀ v, deg G v ≤ r := by
  classical
  have htop : s * r / 2 ≤ (⊤ : SimpleGraph (Fin s)).edgeSet.ncard := by
    have h2 := sum_deg (⊤ : SimpleGraph (Fin s))
    have h3 : ∀ v : Fin s, deg (⊤ : SimpleGraph (Fin s)) v = s - 1 := by
      intro v
      have : (⊤ : SimpleGraph (Fin s)).neighborSet v = {v}ᶜ := by
        ext x; simp [eq_comm]
      rw [deg, this, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    simp only [h3, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    have := Nat.mul_le_mul_left s (show r ≤ s - 1 by omega)
    omega
  obtain ⟨G₀, -, hG₀⟩ := exists_le_ncard_edgeSet _ htop
  obtain ⟨G, hG, hmin⟩ := (univ.filter fun G : SimpleGraph (Fin s) =>
    G.edgeSet.ncard = s * r / 2).exists_min_image (fun G => ∑ v, deg G v ^ 2)
    ⟨G₀, by simp [hG₀]⟩
  replace hG : G.edgeSet.ncard = s * r / 2 := (mem_filter.1 hG).2
  have balanced : ∀ x y, deg G x < deg G y + 2 := by
    intro x y
    by_contra hxy
    push Not at hxy
    have hne : x ≠ y := by rintro rfl; omega
    obtain ⟨u, hux, huy, huy'⟩ : ∃ u, G.Adj x u ∧ u ≠ y ∧ ¬ G.Adj y u := by
      by_contra hcon
      push Not at hcon
      have hsub : G.neighborSet x \ {y} ⊆ G.neighborSet y := fun u hu =>
        hcon u hu.1 (by simpa using hu.2)
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := Set.pred_ncard_le_ncard_sdiff_singleton (G.neighborSet x) y
      simp only [deg] at hxy
      omega
    have hxu : x ≠ u := hux.ne
    have hyu : y ≠ u := huy.symm
    set G' := G.deleteEdges {s(x, u)} ⊔ SimpleGraph.edge y u with hG'
    have adj' : ∀ a b, G'.Adj a b ↔
        (G.Adj a b ∧ s(a, b) ≠ s(x, u)) ∨ (s(y, u) = s(a, b) ∧ a ≠ b) := by
      intro a b
      simp only [hG', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
        SimpleGraph.edge_adj, Set.mem_singleton_iff]
      refine or_congr Iff.rfl (and_congr ?_ Iff.rfl)
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    have key : ∀ v, deg G' v + (if v = x then 1 else 0) = deg G v + (if v = y then 1 else 0) := by
      intro v
      by_cases hvx : v = x
      · subst v
        have e : G'.neighborSet x = G.neighborSet x \ {u} := by
          ext b
          simp only [SimpleGraph.mem_neighborSet, adj', Set.mem_sdiff, Set.mem_singleton_iff,
            Sym2.eq_iff]
          grind
        rw [deg, deg, e, ite_eq_left rfl, ite_eq_right hne, Set.ncard_sdiff_singleton_add_one
          (show u ∈ G.neighborSet x from hux) (Set.toFinite _)]
        rfl
      by_cases hvy : v = y
      · subst v
        have e : G'.neighborSet y = insert u (G.neighborSet y) := by
          ext b
          simp only [SimpleGraph.mem_neighborSet, adj', Set.mem_insert_iff, Sym2.eq_iff]
          grind
        rw [deg, deg, e, ite_eq_right hvx, ite_eq_left rfl,
          Set.ncard_insert_of_notMem (show u ∉ G.neighborSet y from huy') (Set.toFinite _)]
      rw [ite_eq_right hvx, ite_eq_right hvy]
      congr 1
      by_cases hvu : v = u
      · subst v
        have e : G'.neighborSet u = insert y (G.neighborSet u \ {x}) := by
          ext b
          simp only [SimpleGraph.mem_neighborSet, adj', Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff, Sym2.eq_iff]
          grind
        have hy' : y ∉ G.neighborSet u \ {x} := fun hy => huy' hy.1.symm
        rw [deg, deg, e, Set.ncard_insert_of_notMem hy' (Set.toFinite _),
          Set.ncard_sdiff_singleton_add_one
            (show x ∈ G.neighborSet u from hux.symm) (Set.toFinite _)]
      · have e : G'.neighborSet v = G.neighborSet v := by
          ext b
          simp only [SimpleGraph.mem_neighborSet, adj', Sym2.eq_iff]
          grind
        rw [deg, deg, e]
    have ind : ∀ w : Fin s, ∑ v : Fin s, (if v = w then 1 else 0) = (1 : ℕ) := by
      intro w; simp
    have hsum : ∑ v, deg G' v = ∑ v, deg G v := by
      have := sum_congr rfl (fun v (_ : v ∈ univ) => key v)
      rw [sum_add_distrib, sum_add_distrib, ind, ind] at this
      omega
    have hedges : G'.edgeSet.ncard = s * r / 2 := by
      rw [sum_deg, sum_deg] at hsum; omega
    have hle := hmin G' (by simp [hedges])
    have sq : ∀ v, deg G' v ^ 2 + (if v = x then 2 * deg G x - 1 else 0)
        = deg G v ^ 2 + (if v = y then 2 * deg G y + 1 else 0) := by
      intro v
      have k := key v
      by_cases hvx : v = x
      · subst v
        rw [ite_eq_left rfl, ite_eq_right hne] at k ⊢
        have e : deg G x = deg G' x + 1 := by omega
        rw [e]
        have : 2 * (deg G' x + 1) - 1 = 2 * deg G' x + 1 := by omega
        rw [this]; ring
      by_cases hvy : v = y
      · subst v
        rw [ite_eq_right hvx, ite_eq_left rfl] at k ⊢
        have e : deg G' y = deg G y + 1 := by omega
        rw [e]; ring
      rw [ite_eq_right hvx, ite_eq_right hvy] at k ⊢
      rw [show deg G' v = deg G v by omega]
    have := sum_congr rfl (fun v (_ : v ∈ univ) => sq v)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ x, sum_ite_eq' univ y,
      ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)] at this
    omega
  refine ⟨G, hG, fun v => ?_⟩
  by_contra hv
  push Not at hv
  have hall : ∀ w, r ≤ deg G w := fun w => by have := balanced v w; omega
  have hlt : ∑ _w : Fin s, r < ∑ w, deg G w :=
    sum_lt_sum (fun w _ => hall w) ⟨v, mem_univ _, hv⟩
  rw [sum_deg, hG, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

/-! ### Upper restrictions on every triangle -/

/-- Every triangle has largest degree at most `k`. -/
def Cap₁ (G : SimpleGraph V) (k : ℕ) : Prop := ∀ x y z, IsTriangle G x y z → deg G x ≤ k

/-- Every triangle has middle degree at most `k`. -/
def Cap₂ (G : SimpleGraph V) (k : ℕ) : Prop := ∀ x y z, IsTriangle G x y z →
  (deg G x ≤ k ∧ deg G y ≤ k) ∨ (deg G y ≤ k ∧ deg G z ≤ k) ∨ (deg G x ≤ k ∧ deg G z ≤ k)

/-- Every triangle has smallest degree at most `k`. -/
def Cap₃ (G : SimpleGraph V) (k : ℕ) : Prop := ∀ x y z, IsTriangle G x y z →
  deg G x ≤ k ∨ deg G y ≤ k ∨ deg G z ≤ k

omit [Fintype V] in
lemma IsTriangle.mono {G H : SimpleGraph V} (h : H ≤ G) {x y z : V} (t : IsTriangle H x y z) :
    IsTriangle G x y z := ⟨h t.1, h t.2.1, h t.2.2⟩

lemma Cap₁.mono {G H : SimpleGraph V} {k : ℕ} (c : Cap₁ G k) (h : H ≤ G) : Cap₁ H k :=
  fun x y z t => (deg_mono h x).trans (c x y z (t.mono h))

lemma Cap₂.mono {G H : SimpleGraph V} {k : ℕ} (c : Cap₂ G k) (h : H ≤ G) : Cap₂ H k := by
  intro x y z t
  have := c x y z (t.mono h)
  have := deg_mono h x
  have := deg_mono h y
  have := deg_mono h z
  omega

lemma Cap₃.mono {G H : SimpleGraph V} {k : ℕ} (c : Cap₃ G k) (h : H ≤ G) : Cap₃ H k := by
  intro x y z t
  have := c x y z (t.mono h)
  have := deg_mono h x
  have := deg_mono h y
  have := deg_mono h z
  omega

/-! ### Relabelling to `Fin n` -/

omit [Fintype V] [Fintype W] in
lemma deg_comap (e : W ≃ V) (G : SimpleGraph V) (w : W) : deg (G.comap e) w = deg G (e w) := by
  have : (G.comap e).neighborSet w = e ⁻¹' G.neighborSet (e w) := rfl
  rw [deg, deg, this]
  exact Set.ncard_preimage_of_injective_subset_range e.injective (by simp)

lemma relabel (G : SimpleGraph V) {n : ℕ} (hn : Fintype.card V = n) :
    ∃ H : SimpleGraph (Fin n), H.edgeSet.ncard = G.edgeSet.ncard ∧
      (∀ k, Cap₁ G k → Cap₁ H k) ∧ (∀ k, Cap₂ G k → Cap₂ H k) ∧
      (∀ k, Cap₃ G k → Cap₃ H k) ∧ (G.CliqueFree 3 → H.CliqueFree 3) := by
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  have tri : ∀ x y z, IsTriangle (G.comap e) x y z → IsTriangle G (e x) (e y) (e z) :=
    fun _ _ _ t => t
  refine ⟨G.comap e, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := sum_deg (G.comap e)
    simp only [deg_comap] at h1
    rw [Equiv.sum_comp e (fun v => deg G v), sum_deg] at h1
    omega
  · intro k c x y z t; rw [deg_comap]; exact c _ _ _ (tri _ _ _ t)
  · intro k c x y z t; simp only [deg_comap]; exact c _ _ _ (tri _ _ _ t)
  · intro k c x y z t; simp only [deg_comap]; exact c _ _ _ (tri _ _ _ t)
  · exact fun h => h.comap (SimpleGraph.Embedding.comap e.toEmbedding G).toCopy.isContained

lemma ncard_bot (V : Type*) : (⊥ : SimpleGraph V).edgeSet.ncard = 0 := by simp

lemma split_half (s : ℕ) : s / 2 * (s - s / 2) = s ^ 2 / 4 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
      show (2 * k) ^ 2 = k * k * 4 by ring]
    omega
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show (2 * k + 1) ^ 2 = k * (k + 1) * 4 + 1 by ring]
    omega

/-- A triangle-free graph of order `n` with any number `m ≤ n²/4` of edges. -/
theorem exists_triangle_free (n m : ℕ) (h : m ≤ n ^ 2 / 4) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ G.CliqueFree 3 := by
  set G := join (⊥ : SimpleGraph (Fin (n / 2))) (⊥ : SimpleGraph (Fin (n - n / 2))) with hG
  have hE : G.edgeSet.ncard = n ^ 2 / 4 := by
    rw [hG, card_edges_join, ncard_bot, ncard_bot]
    simp [split_half]
  have hfree : G.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp [hG, join] at hab hac hbc
  obtain ⟨H, hH, -, -, -, hfr⟩ := relabel G (n := n) (by simp; omega)
  obtain ⟨K, hK, hKm⟩ := exists_le_ncard_edgeSet H (m := m) (by omega)
  exact ⟨K, hKm, (hfr hfree).anti hK⟩

/-- Sharpness construction for the largest degree. -/
theorem exists_extremal₁ (n k : ℕ) (hk : k < n) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = E₁ n k ∧ Cap₁ G k := by
  obtain ⟨G, hG, hd⟩ := exists_bounded_degree n k hk
  exact ⟨G, hG, fun x _ _ _ => hd x⟩

/-- Sharpness construction for the middle degree. -/
theorem exists_extremal₂ (n k : ℕ) (hk : k < n) (h3 : n ≤ 3 * k) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = E₂ n k ∧ Cap₂ G k := by
  obtain ⟨s, hs⟩ : ∃ s, s = (n + k) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = k + s - n := ⟨_, rfl⟩
  obtain ⟨H, hH, hd⟩ := exists_bounded_degree s r (by omega)
  set G := join H (⊥ : SimpleGraph (Fin (n - s))) with hG
  have hsn : s ≤ n := by omega
  have hE : G.edgeSet.ncard = E₂ n k := by
    rw [hG, card_edges_join, ncard_bot, hH]
    simp only [Fintype.card_fin, add_zero]
    have h1 : s * r / 2 + s * (n - s) = s * (n + k - s) / 2 := by
      have : s * (n + k - s) = s * r + s * (n - s) * 2 := by
        have : n + k - s = r + (n - s) * 2 := by omega
        rw [this]; ring
      rw [this]; omega
    have h2 : s * (n + k - s) = (n + k) ^ 2 / 4 := by
      rw [← split_half, ← hs]
    rw [h1, h2, E₂, Nat.div_div_eq_div_mul]
  have cap : Cap₂ G k := by
    have hA : ∀ a : Fin s, deg G (.inl a) ≤ k := by
      intro a
      rw [hG, deg_join_inl, Fintype.card_fin]
      have := hd a
      omega
    have hZ : ∀ a b : Fin (n - s), ¬ G.Adj (.inr a) (.inr b) := by
      intro a b; simp [hG, join]
    rintro (x | x) (y | y) (z | z) ⟨hxy, hyz, hzx⟩
    · exact Or.inl ⟨hA _, hA _⟩
    · exact Or.inl ⟨hA _, hA _⟩
    · exact Or.inr (Or.inr ⟨hA _, hA _⟩)
    · exact absurd hyz (hZ _ _)
    · exact Or.inr (Or.inl ⟨hA _, hA _⟩)
    · exact absurd hzx (hZ _ _)
    · exact absurd hxy (hZ _ _)
    · exact absurd hxy (hZ _ _)
  obtain ⟨K, hK, -, h, -⟩ := relabel G (n := n) (by simp; omega)
  exact ⟨K, hK.trans hE, h k cap⟩

/-- A join with at least `E₃ n k` edges whose triangles all have a degree at most `k`. -/
lemma exists_extremal₃_ge (n k : ℕ) (hk : k < n) :
    ∃ G : SimpleGraph (Fin n), E₃ n k ≤ G.edgeSet.ncard ∧ Cap₃ G k := by
  obtain ⟨s, hs⟩ : ∃ s, s = min k (n - k) := ⟨_, rfl⟩
  obtain ⟨H, hH, hd⟩ := exists_bounded_degree (n - s) (k - s) (by omega)
  set P := join (⊥ : SimpleGraph (Fin (s / 2))) (⊥ : SimpleGraph (Fin (s - s / 2))) with hPdef
  set G := join P H with hG
  have hPc : Fintype.card (Fin (s / 2) ⊕ Fin (s - s / 2)) = s := by simp; omega
  have hE : G.edgeSet.ncard = s ^ 2 / 4 + (n - s) * (k - s) / 2 + s * (n - s) := by
    rw [hG, card_edges_join, hPdef, card_edges_join, ncard_bot, ncard_bot, hH, hPc]
    simp [split_half]
  have hle : E₃ n k ≤ G.edgeSet.ncard := by
    rw [hE, E₃]
    split_ifs with h
    · have e : s = k := by omega
      rw [e, Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.add_zero]
      have e1 : 4 * n * k - 3 * k ^ 2 = k ^ 2 + k * (n - k) * 4 := by
        have : n = (n - k) + k := by omega
        have e2 : 4 * n * k = 4 * ((n - k) + k) * k := by rw [← this]
        have e3 : 4 * ((n - k) + k) * k = k ^ 2 + k * (n - k) * 4 + 3 * k ^ 2 := by ring
        omega
      rw [e1]; omega
    · obtain ⟨j, hj⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
      have e : s = j := by omega
      obtain ⟨i, hi⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
      have e1 : n - s = k := by omega
      have e2 : k - s = i := by omega
      rw [e1, e2, e]
      have e3 : n ^ 2 + k ^ 2 = j ^ 2 + k * i * 2 + j * k * 4 := by
        rw [hj, hi]; ring
      have e4 : (n ^ 2 + k ^ 2) / 4 < j ^ 2 / 4 + k * i / 2 + j * k + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num), e3]
        have := Nat.lt_div_mul_add (a := j ^ 2) (b := 4) (by norm_num)
        have := Nat.lt_div_mul_add (a := k * i) (b := 2) (by norm_num)
        have e5 : j ^ 2 % 4 = 0 ∨ j ^ 2 % 4 = 1 := by
          obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
          · left; rw [show (2 * t) ^ 2 = t ^ 2 * 4 by ring]; omega
          · right; rw [show (2 * t + 1) ^ 2 = (t ^ 2 + t) * 4 + 1 by ring]; omega
        omega
      omega
  have cap : Cap₃ G k := by
    have hB : ∀ b : Fin (n - s), deg G (.inr b) ≤ k := by
      intro b
      rw [hG, deg_join_inr, hPc]
      have := hd b
      omega
    have hfree : ∀ a b c, ¬ (P.Adj a b ∧ P.Adj b c ∧ P.Adj c a) := by
      rintro (a | a) (b | b) (c | c) ⟨h1, h2, h3⟩ <;> simp [hPdef, join] at h1 h2 h3
    have hP : ∀ a b, G.Adj (.inl a) (.inl b) → P.Adj a b := by
      intro a b h
      simpa [hG, join] using h
    rintro (x | x) y z ⟨hxy, hyz, hzx⟩
    swap
    · exact Or.inl (hB x)
    rcases y with y | y
    swap
    · exact Or.inr (Or.inl (hB y))
    rcases z with z | z
    swap
    · exact Or.inr (Or.inr (hB z))
    exact absurd ⟨hP _ _ hxy, hP _ _ hyz, hP _ _ hzx⟩ (hfree x y z)
  obtain ⟨K, hK, -, -, h, -⟩ := relabel G (n := n) (by simp; omega)
  exact ⟨K, hK ▸ hle, h k cap⟩

/-- Sharpness construction for the smallest degree. -/
theorem exists_extremal₃ (n k : ℕ) (hk : k < n) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = E₃ n k ∧ Cap₃ G k := by
  obtain ⟨G, hle, cap⟩ := exists_extremal₃_ge n k hk
  obtain ⟨H, hH, hc⟩ := exists_le_ncard_edgeSet G hle
  exact ⟨H, hc, cap.mono hH⟩

end Constructions

/-! ## The exact bounds -/

lemma dens_range {n m : ℕ} (hlo : n ^ 2 < 4 * m) (hhi : m ≤ n.choose 2) :
    0 < n ∧ 1 / 2 < dens n m ∧ dens n m < 1 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hhi; omega
    · exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ 2 < 4 * m := by exact_mod_cast hlo
  have h2 : (m : ℝ) ≤ n * (n - 1) / 2 := by
    rw [← Nat.cast_choose_two]; exact_mod_cast hhi
  refine ⟨hn, ?_, ?_⟩
  · rw [dens, lt_div_iff₀ (by positivity)]; linarith
  · rw [dens, div_lt_one (by positivity)]; nlinarith

lemma card_mul_dens {n m : ℕ} (hn : 0 < n) : dens n m * (n : ℝ) ^ 2 = 2 * m := by
  have : (n : ℝ) ≠ 0 := by positivity
  unfold dens; field_simp

lemma L₁_le_iff {n m k : ℕ} (hn : 0 < n) : L₁ n m ≤ k ↔ m ≤ E₁ n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) * dens n m = 2 * m / n := by unfold dens; field_simp
  rw [L₁, Nat.ceil_le, e, div_le_iff₀ hn', E₁, Nat.le_div_iff_mul_le two_pos,
    mul_comm m 2, mul_comm n k]
  exact_mod_cast Iff.rfl

lemma mul_B_dens {n m : ℕ} (hn : 0 < n) :
    (n : ℝ) * B (dens n m) = Real.sqrt (8 * m) - n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (8 : ℝ) * m = (2 * n) ^ 2 * dens n m := by
    linear_combination (-4 : ℝ) * card_mul_dens (m := m) hn
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), B]
  ring

lemma L₂_le_iff {n m k : ℕ} (hn : 0 < n) : L₂ n m ≤ k ↔ m ≤ E₂ n k := by
  rw [L₂, Nat.ceil_le, mul_B_dens hn, E₂, Nat.le_div_iff_mul_le (by norm_num : 0 < 8),
    sub_le_iff_le_add, Real.sqrt_le_left (by positivity), mul_comm m 8, add_comm n k]
  exact_mod_cast Iff.rfl

lemma L₃_le_iff {n m k : ℕ} (hlo : n ^ 2 < 4 * m) (hhi : m ≤ n.choose 2) :
    L₃ n m ≤ k ↔ m ≤ E₃ n k := by
  obtain ⟨hn, h1, h2⟩ := dens_range hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have c := (C_spec h1 h2).1
  have hx : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  have step : L₃ n m ≤ k ↔ 2 * (m : ℝ) ≤ F ((k : ℝ) / n) * (n : ℝ) ^ 2 := by
    rw [L₃, Nat.ceil_le, ← le_div_iff₀' hn',
      ← F_strictMonoOn.le_iff_le (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 hx), F_C h1 h2,
      ← card_mul_dens (m := m) hn, mul_le_mul_iff_left₀ (by positivity)]
  have half : (k : ℝ) / n ≤ 1 / 2 ↔ 2 * k ≤ n := by
    rw [div_le_iff₀ hn']
    constructor
    · intro h
      have : (2 : ℝ) * k ≤ n := by linarith
      exact_mod_cast this
    · intro h
      have : (2 : ℝ) * k ≤ n := by exact_mod_cast h
      linarith
  rw [step, E₃, F]
  simp only [half]
  split_ifs with h
  · have hle : 3 * k ^ 2 ≤ 4 * n * k := by
      rw [pow_two, ← mul_assoc]
      exact Nat.mul_le_mul_right k (by omega)
    have e : (2 * ((k : ℝ) / n) - 3 * ((k : ℝ) / n) ^ 2 / 2) * (n : ℝ) ^ 2
        = 2 * n * k - 3 * k ^ 2 / 2 := by field_simp
    rw [e, Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    constructor
    · intro hm
      have : ((m * 4 : ℕ) : ℝ) ≤ ((4 * n * k - 3 * k ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; linarith
      exact_mod_cast this
    · intro hm
      have : ((m * 4 : ℕ) : ℝ) ≤ ((4 * n * k - 3 * k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hm
      rw [Nat.cast_sub hle] at this; push_cast at this; linarith
  · have e : (1 + ((k : ℝ) / n) ^ 2) / 2 * (n : ℝ) ^ 2 = ((n : ℝ) ^ 2 + k ^ 2) / 2 := by
      field_simp
    rw [e, Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    constructor
    · intro hm
      have : (m : ℝ) * 4 ≤ (n : ℝ) ^ 2 + k ^ 2 := by linarith
      exact_mod_cast this
    · intro hm
      have : (m : ℝ) * 4 ≤ (n : ℝ) ^ 2 + k ^ 2 := by exact_mod_cast hm
      linarith

lemma L_order {n m : ℕ} (hlo : n ^ 2 < 4 * m) (hhi : m ≤ n.choose 2) :
    L₃ n m ≤ L₂ n m ∧ L₂ n m ≤ L₁ n m ∧ L₁ n m < n := by
  obtain ⟨hn, h1, h2⟩ := dens_range hlo hhi
  obtain ⟨o1, o2⟩ := order_C_B h1 h2
  refine ⟨Nat.ceil_mono (by gcongr), Nat.ceil_mono (by gcongr), ?_⟩
  have : L₁ n m ≤ n - 1 := by
    rw [L₁_le_iff hn, E₁, ← Nat.choose_two_right]; exact hhi
  omega

/-- A triangle whose vertices, in some order, have degrees at least `p ≥ q ≥ r` has sorted
degrees at least `p`, `q`, `r`. -/
lemma sorted_triangle {n p q r : ℕ} {G : SimpleGraph (Fin n)} {x y z : Fin n}
    (t : IsTriangle G x y z) (hrq : r ≤ q) (hqp : q ≤ p) (hx : p ≤ deg G x) (hy : q ≤ deg G y)
    (hz : r ≤ deg G z) :
    ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧ p ≤ d₁ ∧ q ≤ d₂ ∧ r ≤ d₃ := by
  obtain ⟨hxy, hyz, hzx⟩ := t
  have perm : ∀ u v w : Fin n, G.Adj u v → G.Adj v w → G.Adj w u →
      deg G v ≤ deg G u → deg G w ≤ deg G v → p ≤ deg G u → q ≤ deg G v →
      r ≤ deg G w → ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧ p ≤ d₁ ∧ q ≤ d₂ ∧ r ≤ d₃ :=
    fun u v w huv hvw hwu hvu hwv a b c =>
      ⟨_, _, _, ⟨hwv, hvu, u, v, w, huv, hvw, hwu, rfl, rfl, rfl⟩, a, b, c⟩
  rcases le_total (deg G x) (deg G y) with a | a <;>
    rcases le_total (deg G y) (deg G z) with b | b <;>
    rcases le_total (deg G x) (deg G z) with c | c
  all_goals first
    | exact perm x y z hxy hyz hzx (by omega) (by omega) (by omega) (by omega) (by omega)
    | exact perm x z y hzx.symm hyz.symm hxy.symm (by omega) (by omega) (by omega) (by omega)
        (by omega)
    | exact perm y x z hxy.symm hzx.symm hyz.symm (by omega) (by omega) (by omega) (by omega)
        (by omega)
    | exact perm y z x hyz hzx hxy (by omega) (by omega) (by omega) (by omega) (by omega)
    | exact perm z x y hzx hxy hyz (by omega) (by omega) (by omega) (by omega) (by omega)
    | exact perm z y x hyz.symm hxy.symm hzx.symm (by omega) (by omega) (by omega) (by omega)
        (by omega)

/-- Every graph of order `n` and size `m` has a triangle meeting all three bounds. -/
theorem lower_bound {n m : ℕ} (hlo : n ^ 2 < 4 * m) (hhi : m ≤ n.choose 2)
    (G : SimpleGraph (Fin n)) (hG : G.edgeSet.ncard = m) :
    ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧
      L₁ n m ≤ d₁ ∧ L₂ n m ≤ d₂ ∧ L₃ n m ≤ d₃ := by
  classical
  obtain ⟨hn, h1, h2⟩ := dens_range hlo hhi
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum : ∑ v, (deg G v : ℝ) = dens n m * (Fintype.card (Fin n) : ℝ) ^ 2 := by
    rw [Fintype.card_fin, card_mul_dens hn, ← hG]
    exact_mod_cast sum_deg G
  obtain ⟨x, y, z, t, hx, hy, hz⟩ := exists_triangle G (dens n m) h1 h2 hsum
  rw [Fintype.card_fin, mul_comm] at hx hy hz
  obtain ⟨o1, o2, -⟩ := L_order hlo hhi
  exact sorted_triangle t o1 o2 (Nat.ceil_le.2 hx) (Nat.ceil_le.2 hy) (Nat.ceil_le.2 hz)

lemma cap₁_sorted {n k d₁ d₂ d₃ : ℕ} {G : SimpleGraph (Fin n)} (c : Cap₁ G k)
    (h : HasTriangleDegrees G d₁ d₂ d₃) : d₁ ≤ k := by
  obtain ⟨-, -, x, y, z, hxy, hyz, hzx, rfl, rfl, rfl⟩ := h
  exact c x y z ⟨hxy, hyz, hzx⟩

lemma cap₂_sorted {n k d₁ d₂ d₃ : ℕ} {G : SimpleGraph (Fin n)} (c : Cap₂ G k)
    (h : HasTriangleDegrees G d₁ d₂ d₃) : d₂ ≤ k := by
  obtain ⟨h32, h21, x, y, z, hxy, hyz, hzx, rfl, rfl, rfl⟩ := h
  have := c x y z ⟨hxy, hyz, hzx⟩
  simp only [deg] at this
  omega

lemma cap₃_sorted {n k d₁ d₂ d₃ : ℕ} {G : SimpleGraph (Fin n)} (c : Cap₃ G k)
    (h : HasTriangleDegrees G d₁ d₂ d₃) : d₃ ≤ k := by
  obtain ⟨h32, h21, x, y, z, hxy, hyz, hzx, rfl, rfl, rfl⟩ := h
  have := c x y z ⟨hxy, hyz, hzx⟩
  simp only [deg] at this
  omega

/-- Sharpness of `L₁`. -/
theorem sharp₁ {n m : ℕ} (hlo : n ^ 2 < 4 * m) (hhi : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₁ ≤ L₁ n m := by
  have hn := (dens_range hlo hhi).1
  obtain ⟨G, hG, cap⟩ := exists_extremal₁ n (L₁ n m) (L_order hlo hhi).2.2
  obtain ⟨H, hH, hc⟩ := exists_le_ncard_edgeSet G
    (show m ≤ G.edgeSet.ncard by rw [hG]; exact (L₁_le_iff hn).1 le_rfl)
  exact ⟨H, hc, fun _ _ _ h => cap₁_sorted (cap.mono hH) h⟩

/-- Sharpness of `L₂`. -/
theorem sharp₂ {n m : ℕ} (hlo : n ^ 2 < 4 * m) (hhi : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₂ ≤ L₂ n m := by
  obtain ⟨hn, h1, h2⟩ := dens_range hlo hhi
  obtain ⟨o1, o2, o3⟩ := L_order hlo hhi
  have h3 : n ≤ 3 * L₂ n m := by
    have a := (C_spec h1 h2).1.trans (order_C_B h1 h2).1
    have b : (n : ℝ) * B (dens n m) ≤ L₂ n m := Nat.le_ceil _
    have : (n : ℝ) ≤ 3 * L₂ n m := by
      nlinarith [mul_le_mul_of_nonneg_left a.le (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast this
  obtain ⟨G, hG, cap⟩ := exists_extremal₂ n (L₂ n m) (by omega) h3
  obtain ⟨H, hH, hc⟩ := exists_le_ncard_edgeSet G
    (show m ≤ G.edgeSet.ncard by rw [hG]; exact (L₂_le_iff hn).1 le_rfl)
  exact ⟨H, hc, fun _ _ _ h => cap₂_sorted (cap.mono hH) h⟩

/-- Sharpness of `L₃`. -/
theorem sharp₃ {n m : ℕ} (hlo : n ^ 2 < 4 * m) (hhi : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₃ ≤ L₃ n m := by
  obtain ⟨o1, o2, o3⟩ := L_order hlo hhi
  obtain ⟨G, hG, cap⟩ := exists_extremal₃ n (L₃ n m) (by omega)
  obtain ⟨H, hH, hc⟩ := exists_le_ncard_edgeSet G
    (show m ≤ G.edgeSet.ncard by rw [hG]; exact (L₃_le_iff hlo hhi).1 le_rfl)
  exact ⟨H, hc, fun _ _ _ h => cap₃_sorted (cap.mono hH) h⟩

/-- **The exact bounds** at every order and every edge count above `n²/4`. -/
theorem sharp_triangle_degrees (n m : ℕ) (hlo : n ^ 2 < 4 * m) (hhi : m ≤ Nat.choose n 2) :
    let μ : ℝ := 2 * (m : ℝ) / (n : ℝ) ^ 2
    let B : ℝ := 2 * Real.sqrt μ - 1
    let C : ℝ :=
      if μ ≤ 5 / 8 then (2 - Real.sqrt (4 - 6 * μ)) / 3 else Real.sqrt (2 * μ - 1)
    let D₁ := ⌈(n : ℝ) * μ⌉₊
    let D₂ := ⌈(n : ℝ) * B⌉₊
    let D₃ := ⌈(n : ℝ) * C⌉₊
    (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m →
      ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧ D₁ ≤ d₁ ∧ D₂ ≤ d₂ ∧ D₃ ≤ d₃) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₁ ≤ D₁) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₂ ≤ D₂) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₃ ≤ D₃) :=
  ⟨fun G hG => lower_bound hlo hhi G hG, sharp₁ hlo hhi, sharp₂ hlo hhi, sharp₃ hlo hhi⟩

/-- A triangle-free graph has no triangle degrees. -/
lemma no_degrees_of_cliqueFree {n d₁ d₂ d₃ : ℕ} {G : SimpleGraph (Fin n)} (h : G.CliqueFree 3) :
    ¬ HasTriangleDegrees G d₁ d₂ d₃ := by
  rintro ⟨-, -, x, y, z, hxy, hyz, hzx, -⟩
  exact h {x, y, z} (SimpleGraph.is3Clique_triple_iff.2 ⟨hxy, hzx.symm, hyz⟩)

/-- A triangle-free graph meets no demand. -/
lemma not_meets_of_cliqueFree {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.CliqueFree 3)
    (a b c : ℝ) : ¬ Meets G a b c := by
  rintro ⟨_, _, _, t, -⟩
  exact no_degrees_of_cliqueFree h t

/-- Feasibility at a fixed order and size, exactly `m` edges. -/
theorem feasible_iff {n m : ℕ} (hlo : n ^ 2 < 4 * m) (hhi : m ≤ n.choose 2) (a b c : ℝ) :
    (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m → Meets G a b c) ↔
      a * n < L₁ n m ∧ b * n < L₂ n m ∧ c * n < L₃ n m := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨G, hG, cap⟩ := sharp₁ hlo hhi
      obtain ⟨d₁, d₂, d₃, t, x, _, _⟩ := h G hG
      exact x.trans_le (by exact_mod_cast cap _ _ _ t)
    · obtain ⟨G, hG, cap⟩ := sharp₂ hlo hhi
      obtain ⟨d₁, d₂, d₃, t, _, x, _⟩ := h G hG
      exact x.trans_le (by exact_mod_cast cap _ _ _ t)
    · obtain ⟨G, hG, cap⟩ := sharp₃ hlo hhi
      obtain ⟨d₁, d₂, d₃, t, _, _, x⟩ := h G hG
      exact x.trans_le (by exact_mod_cast cap _ _ _ t)
  · rintro ⟨ha, hb, hc⟩ G hG
    obtain ⟨d₁, d₂, d₃, t, x, y, z⟩ := lower_bound hlo hhi G hG
    exact ⟨d₁, d₂, d₃, t, ha.trans_le (by exact_mod_cast x),
      hb.trans_le (by exact_mod_cast y), hc.trans_le (by exact_mod_cast z)⟩

lemma Meets.mono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : H ≤ G) {a b c : ℝ}
    (m : Meets H a b c) : Meets G a b c := by
  obtain ⟨_, _, _, ⟨h32, h21, x, y, z, hxy, hyz, hzx, rfl, rfl, rfl⟩, ha, hb, hc⟩ := m
  obtain ⟨d₁, d₂, d₃, t, x1, x2, x3⟩ := sorted_triangle (G := G) (x := x) (y := y) (z := z)
    ⟨h hxy, h hyz, h hzx⟩ h32 h21 (deg_mono h x) (deg_mono h y) (deg_mono h z)
  exact ⟨d₁, d₂, d₃, t, ha.trans_le (by exact_mod_cast x1),
    hb.trans_le (by exact_mod_cast x2), hc.trans_le (by exact_mod_cast x3)⟩

/-- The same answer holds for at least `m` edges. -/
theorem feasible_at_least_iff {n m : ℕ} (hlo : n ^ 2 < 4 * m) (hhi : m ≤ n.choose 2)
    (a b c : ℝ) :
    (∀ G : SimpleGraph (Fin n), m ≤ G.edgeSet.ncard → Meets G a b c) ↔
      a * n < L₁ n m ∧ b * n < L₂ n m ∧ c * n < L₃ n m := by
  rw [← feasible_iff hlo hhi]
  constructor
  · exact fun h G hG => h G hG.ge
  · intro h G hG
    obtain ⟨H, hH, hc⟩ := exists_le_ncard_edgeSet G hG
    exact (h H hc).mono hH

/-- At most `n²/4` edges: no demands `a, b, c` are feasible. -/
theorem infeasible_below (n m : ℕ) (h : m ≤ n ^ 2 / 4) (a b c : ℝ) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ G.CliqueFree 3 ∧ ¬ Meets G a b c := by
  obtain ⟨G, hG, hf⟩ := exists_triangle_free n m h
  exact ⟨G, hG, hf, not_meets_of_cliqueFree hf a b c⟩

/-- For `a ≥ b ≥ c`, labelling a triangle and comparing sorted degrees are the same. -/
theorem meets_iff_labelled {n : ℕ} (G : SimpleGraph (Fin n)) {a b c : ℝ}
    (hcb : c ≤ b) (hba : b ≤ a) :
    Meets G a b c ↔ ∃ x y z, IsTriangle G x y z ∧
      a * n < deg G x ∧ b * n < deg G y ∧ c * n < deg G z := by
  constructor
  · rintro ⟨_, _, _, ⟨-, -, x, y, z, hxy, hyz, hzx, rfl, rfl, rfl⟩, ha, hb, hc⟩
    exact ⟨x, y, z, ⟨hxy, hyz, hzx⟩, ha, hb, hc⟩
  · rintro ⟨x, y, z, t, ha, hb, hc⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have m1 : b * n ≤ a * n := mul_le_mul_of_nonneg_right hba hn
    have m2 : c * n ≤ b * n := mul_le_mul_of_nonneg_right hcb hn
    have hq : b * n < (min (deg G x) (deg G y) : ℕ) := by
      rw [Nat.cast_min]; exact lt_min (m1.trans_lt ha) hb
    have hr : c * n < (min (min (deg G x) (deg G y)) (deg G z) : ℕ) := by
      rw [Nat.cast_min]; exact lt_min (m2.trans_lt hq) hc
    obtain ⟨d₁, d₂, d₃, s, x1, x2, x3⟩ := sorted_triangle t (min_le_left _ _) (min_le_left _ _)
      le_rfl (min_le_right _ _) (min_le_right _ _)
    exact ⟨d₁, d₂, d₃, s, ha.trans_le (by exact_mod_cast x1),
      hq.trans_le (by exact_mod_cast x2), hr.trans_le (by exact_mod_cast x3)⟩

/-! ## Uniform constants and strict edge thresholds -/

lemma meets_of_strict {t : ℝ} (ht : 1 / 2 ≤ t) {a b c : ℝ} (ha : a ≤ t) (hb : b ≤ B t)
    (hc : c ≤ C t) (n : ℕ) (G : SimpleGraph (Fin n))
    (h : t * (n : ℝ) ^ 2 < 2 * G.edgeSet.ncard) : Meets G a b c := by
  obtain ⟨m, hm⟩ : ∃ m, m = G.edgeSet.ncard := ⟨_, rfl⟩
  rw [← hm] at h
  have hhi : m ≤ n.choose 2 := by
    classical
    rw [hm, Set.ncard_eq_toFinset_card']
    exact (G.card_edgeFinset_le_card_choose_two).trans (by rw [Fintype.card_fin])
  have hlo : n ^ 2 < 4 * m := by
    have : (n : ℝ) ^ 2 < 4 * m := by
      nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (n : ℝ))]
    exact_mod_cast this
  obtain ⟨hn, h1, h2⟩ := dens_range hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htμ : t < dens n m := by
    rw [dens, lt_div_iff₀ (by positivity)]; exact h
  refine (feasible_iff hlo hhi a b c).2 ⟨?_, ?_, ?_⟩ G hm.symm
  all_goals rw [mul_comm]
  · refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
    exact mul_lt_mul_of_pos_left (ha.trans_lt htμ) hn'
  · refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
    exact mul_lt_mul_of_pos_left (hb.trans_lt (B_strictMono (by linarith) htμ)) hn'
  · refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
    exact mul_lt_mul_of_pos_left (hc.trans_lt (C_strictMono ht htμ h2)) hn'

lemma degrees_pos {n d₁ d₂ d₃ : ℕ} {G : SimpleGraph (Fin n)}
    (h : HasTriangleDegrees G d₁ d₂ d₃) : 0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ := by
  obtain ⟨-, -, x, y, z, hxy, hyz, hzx, rfl, rfl, rfl⟩ := h
  exact ⟨(Set.ncard_pos (Set.toFinite _)).2 ⟨y, hxy⟩,
    (Set.ncard_pos (Set.toFinite _)).2 ⟨z, hyz⟩, (Set.ncard_pos (Set.toFinite _)).2 ⟨x, hzx⟩⟩

/-- A positive degree with cap `L`, where `L ≤ y` or `L = 0`, does not exceed `y`. -/
lemma not_lt_of_capped {L d : ℕ} {y : ℝ} (h : (L : ℝ) ≤ y ∨ (L : ℝ) = 0) (hd : d ≤ L)
    (hd0 : 0 < d) : ¬ y < d := by
  intro hlt
  have hdL : (d : ℝ) ≤ L := by exact_mod_cast hd
  have : (0 : ℝ) < d := by exact_mod_cast hd0
  rcases h with h | h <;> linarith

/-- If a demand exceeds its endpoint, every large order has a counterexample with exactly
`⌊tn²/2⌋ + 1` edges. -/
lemma eventually_fails {t : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t < 1) {a b c : ℝ}
    (h : ¬ (a ≤ t ∧ b ≤ B t ∧ c ≤ C t)) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      G.edgeSet.ncard = ⌊t * (n : ℝ) ^ 2 / 2⌋₊ + 1 ∧ ¬ Meets G a b c := by
  set m : ℕ → ℕ := fun n => ⌊t * (n : ℝ) ^ 2 / 2⌋₊ + 1 with hm
  have hmlo : ∀ n : ℕ, t * (n : ℝ) ^ 2 / 2 < m n := fun n => by
    simp only [hm]; push_cast; exact Nat.lt_floor_add_one _
  have hmhi : ∀ n, (m n : ℝ) ≤ t * (n : ℝ) ^ 2 / 2 + 1 := fun n => by
    simp only [hm]; push_cast
    linarith [Nat.floor_le (show 0 ≤ t * (n : ℝ) ^ 2 / 2 by
      have : 0 ≤ t := by linarith
      positivity)]
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hμ : Tendsto (fun n => dens n (m n)) atTop (𝓝 t) := by
    have up : Tendsto (fun n : ℕ => t + 2 * (1 / (n : ℝ)) ^ 2) atTop (𝓝 t) := by
      simpa using ((hinv.pow 2).const_mul 2).const_add t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [dens, le_div_iff₀ (by positivity)]; linarith [hmlo n]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [dens, div_le_iff₀ (by positivity)]
      have e : (t + 2 * (1 / (n : ℝ)) ^ 2) * (n : ℝ) ^ 2 = t * (n : ℝ) ^ 2 + 2 := by field_simp
      linarith [hmhi n]
  have range : ∀ᶠ n : ℕ in atTop, n ^ 2 < 4 * m n ∧ m n ≤ n.choose 2 := by
    have big : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [big.eventually_ge_atTop (3 / (1 - t))] with n hn
    have h1t : 0 < 1 - t := by linarith
    rw [div_le_iff₀ h1t] at hn
    have hn3 : (3 : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    constructor
    · have : (n : ℝ) ^ 2 < 4 * m n := by
        nlinarith [hmlo n, mul_le_mul_of_nonneg_right ht (sq_nonneg (n : ℝ))]
      exact_mod_cast this
    · have : (m n : ℝ) ≤ (n.choose 2 : ℕ) := by
        rw [Nat.cast_choose_two]
        nlinarith [hmhi n, mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]
      exact_mod_cast this
  -- the three ratios fall below any larger demand
  have small : ∀ (g : ℝ → ℝ), Continuous g → ∀ x, g t < x →
      ∀ᶠ n : ℕ in atTop, (⌈(n : ℝ) * g (dens n (m n))⌉₊ : ℝ) ≤ x * n ∨
        (⌈(n : ℝ) * g (dens n (m n))⌉₊ : ℝ) = 0 := by
    intro g hg x hx
    have lim : Tendsto (fun n : ℕ => g (dens n (m n)) + 1 / (n : ℝ)) atTop (𝓝 (g t)) := by
      simpa using ((hg.tendsto t).comp hμ).add hinv
    filter_upwards [lim.eventually_lt_const hx, eventually_gt_atTop 0] with n hlt hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rcases le_or_gt 0 ((n : ℝ) * g (dens n (m n))) with hpos | hneg
    · left
      have a1 := Nat.ceil_lt_add_one hpos
      have a2 := mul_lt_mul_of_pos_left hlt hn'
      have a3 : (n : ℝ) * (g (dens n (m n)) + 1 / n) = n * g (dens n (m n)) + 1 := by field_simp
      linarith [mul_comm x (n : ℝ)]
    · right
      rw [Nat.ceil_eq_zero.2 hneg.le, Nat.cast_zero]
  have cases : t < a ∨ B t < b ∨ C t < c := by
    by_contra hcon
    push Not at hcon
    exact h hcon
  rcases cases with hx | hx | hx
  · filter_upwards [range, small id continuous_id a hx] with n ⟨hlo, hhi⟩ hs
    obtain ⟨G, hG, cap⟩ := sharp₁ hlo hhi
    refine ⟨G, hG, ?_⟩
    rintro ⟨d₁, d₂, d₃, tr, x, _, _⟩
    exact not_lt_of_capped hs (cap _ _ _ tr) (degrees_pos tr).1 x
  · filter_upwards [range, small B continuous_B b hx] with n ⟨hlo, hhi⟩ hs
    obtain ⟨G, hG, cap⟩ := sharp₂ hlo hhi
    refine ⟨G, hG, ?_⟩
    rintro ⟨d₁, d₂, d₃, tr, _, x, _⟩
    exact not_lt_of_capped hs (cap _ _ _ tr) (degrees_pos tr).2.1 x
  · filter_upwards [range, small C continuous_C c hx] with n ⟨hlo, hhi⟩ hs
    obtain ⟨G, hG, cap⟩ := sharp₃ hlo hhi
    refine ⟨G, hG, ?_⟩
    rintro ⟨d₁, d₂, d₃, tr, _, _, x⟩
    exact not_lt_of_capped hs (cap _ _ _ tr) (degrees_pos tr).2.2 x

/-- **Strict edge threshold**, constants valid at every order. -/
theorem strict_threshold_all {t : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t < 1) (a b c : ℝ) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), t * (n : ℝ) ^ 2 < 2 * G.edgeSet.ncard →
      Meets G a b c) ↔ a ≤ t ∧ b ≤ B t ∧ c ≤ C t := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨n, G, hG, hn⟩ := (eventually_fails ht ht1 hcon).exists
    refine hn (h n G ?_)
    rw [hG]; push_cast
    linarith [Nat.lt_floor_add_one (t * (n : ℝ) ^ 2 / 2)]
  · rintro ⟨ha, hb, hc⟩ n G h
    exact meets_of_strict ht ha hb hc n G h

/-- **Strict edge threshold**, constants valid at every sufficiently large order. -/
theorem strict_threshold_eventually {t : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t < 1) (a b c : ℝ) :
    (∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), t * (n : ℝ) ^ 2 < 2 * G.edgeSet.ncard →
      Meets G a b c) ↔ a ≤ t ∧ b ≤ B t ∧ c ≤ C t := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨n, ⟨G, hG, hn⟩, h⟩ := ((eventually_fails ht ht1 hcon).and h).exists
    refine hn (h G ?_)
    rw [hG]; push_cast
    linarith [Nat.lt_floor_add_one (t * (n : ℝ) ^ 2 / 2)]
  · intro h
    exact Eventually.of_forall ((strict_threshold_all ht ht1 a b c).2 h)

/-- Below density `1/2`, the strict edge version fails for every demand at all large orders. -/
theorem strict_threshold_low {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / 2) (a b c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      t * (n : ℝ) ^ 2 < 2 * G.edgeSet.ncard ∧ ¬ Meets G a b c := by
  have big : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [big.eventually_gt_atTop (2 / (1 / 2 - t)), eventually_ge_atTop 2] with n hn h2
  obtain ⟨G, hG, hf⟩ := exists_triangle_free n (n ^ 2 / 4) le_rfl
  refine ⟨G, ?_, not_meets_of_cliqueFree hf a b c⟩
  have hd : (0 : ℝ) < 1 / 2 - t := by linarith
  rw [div_lt_iff₀ hd] at hn
  have h4 : n ^ 2 < 4 * (n ^ 2 / 4) + 4 := by omega
  have h4' : (n : ℝ) ^ 2 < 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast h4
  have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  rw [hG]
  nlinarith [mul_le_mul_of_nonneg_left h2' (show (0 : ℝ) ≤ n by positivity)]

/-- At `t ≥ 1` no graph satisfies the strict edge condition. -/
theorem strict_threshold_empty {t : ℝ} (ht : 1 ≤ t) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ¬ t * (n : ℝ) ^ 2 < 2 * G.edgeSet.ncard := by
  classical
  have h : G.edgeSet.ncard ≤ n.choose 2 := by
    rw [Set.ncard_eq_toFinset_card']
    exact (G.card_edgeFinset_le_card_choose_two).trans (by rw [Fintype.card_fin])
  have h' : (G.edgeSet.ncard : ℝ) ≤ n * (n - 1) / 2 := by
    rw [← Nat.cast_choose_two]; exact_mod_cast h
  intro hc
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (n : ℝ)), Nat.cast_nonneg (α := ℝ) n]

/-! ## Problem 2 -/

lemma floor_half (n : ℕ) : ⌊(1 / 2 : ℝ) * (n : ℝ) ^ 2 / 2⌋₊ = n ^ 2 / 4 := by
  have : (1 / 2 : ℝ) * (n : ℝ) ^ 2 / 2 = ((n ^ 2 : ℕ) : ℝ) / (4 : ℕ) := by push_cast; ring
  rw [this, Nat.floor_div_eq_div]

lemma meets_of_mantel_succ {a b c : ℝ} (ha : a ≤ 1 / 2) (hb : b ≤ Real.sqrt 2 - 1)
    (hc : c ≤ 1 / 3) (n : ℕ) (G : SimpleGraph (Fin n)) (hG : n ^ 2 < 4 * G.edgeSet.ncard) :
    Meets G a b c := by
  refine meets_of_strict le_rfl ha (B_half ▸ hb) (C_half ▸ hc) n G ?_
  have : (n : ℝ) ^ 2 < 4 * G.edgeSet.ncard := by exact_mod_cast hG
  linarith

/-- **The feasible triples**, with `⌊n²/4⌋ + 1` edges and every order.  The hypotheses
`0 ≤ c ≤ b ≤ a` of the question are not needed for the sorted-degree form. -/
theorem feasible_triples_iff' (a b c : ℝ) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = n ^ 2 / 4 + 1 → Meets G a b c) ↔
      a ≤ 1 / 2 ∧ b ≤ Real.sqrt 2 - 1 ∧ c ≤ 1 / 3 := by
  constructor
  · intro h
    by_contra hcon
    rw [← B_half, ← C_half] at hcon
    obtain ⟨n, G, hG, hn⟩ := (eventually_fails le_rfl (by norm_num) hcon).exists
    exact hn (h n G (by rw [hG, floor_half]))
  · rintro ⟨ha, hb, hc⟩ n G hG
    exact meets_of_mantel_succ ha hb hc n G (by omega)

/-- The mission statement of the feasible triples. -/
theorem feasible_triples_iff (a b c : ℝ)
    (_hc : 0 ≤ c) (_hcb : c ≤ b) (_hba : b ≤ a) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = n ^ 2 / 4 + 1 →
      ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧
        a * (n : ℝ) < (d₁ : ℝ) ∧ b * (n : ℝ) < (d₂ : ℝ) ∧ c * (n : ℝ) < (d₃ : ℝ)) ↔
    a ≤ 1 / 2 ∧ b ≤ Real.sqrt 2 - 1 ∧ c ≤ 1 / 3 :=
  feasible_triples_iff' a b c

/-- The same answer when the constants need only work at every sufficiently large order. -/
theorem feasible_triples_eventually_iff (a b c : ℝ) :
    (∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = n ^ 2 / 4 + 1 →
      Meets G a b c) ↔ a ≤ 1 / 2 ∧ b ≤ Real.sqrt 2 - 1 ∧ c ≤ 1 / 3 := by
  constructor
  · intro h
    by_contra hcon
    rw [← B_half, ← C_half] at hcon
    obtain ⟨n, ⟨G, hG, hn⟩, h⟩ := ((eventually_fails le_rfl (by norm_num) hcon).and h).exists
    exact hn (h G (by rw [hG, floor_half]))
  · intro h
    exact Eventually.of_forall ((feasible_triples_iff' a b c).2 h)

/-- **One fixed order** `n ≥ 3` with `m₀ = ⌊n²/4⌋ + 1` edges. -/
theorem fixed_order_iff (n : ℕ) (hn : 3 ≤ n) (a b c : ℝ) :
    (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = n ^ 2 / 4 + 1 → Meets G a b c) ↔
      a * n < ((n / 2 + 1 : ℕ) : ℝ) ∧
      b * n < (⌈Real.sqrt (8 * ((n ^ 2 / 4 + 1 : ℕ) : ℝ))⌉₊ : ℝ) - n ∧
      c * n < ((n / 3 + 1 : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, m = n ^ 2 / 4 + 1 := ⟨_, rfl⟩
  rw [← hm]
  have hn0 : 0 < n := by omega
  have hsq : ∀ j : ℕ, (2 * j) ^ 2 / 4 = j * j ∧ (2 * j + 1) ^ 2 / 4 = j * j + j := by
    intro j
    constructor
    · rw [show (2 * j) ^ 2 = j * j * 4 by ring]; omega
    · rw [show (2 * j + 1) ^ 2 = (j * j + j) * 4 + 1 by ring]; omega
  have hlo : n ^ 2 < 4 * m := by omega
  have hhi : m ≤ n.choose 2 := by
    rw [Nat.choose_two_right, hm, Nat.le_div_iff_mul_le two_pos]
    have h1 : n ^ 2 / 4 * 4 ≤ n ^ 2 := Nat.div_mul_le_self _ _
    have h2 : n * (n - 1) + n = n ^ 2 := by
      rw [Nat.mul_sub_one, pow_two]; exact Nat.sub_add_cancel (Nat.le_mul_self n)
    rcases hn.eq_or_lt with rfl | h4
    · norm_num
    have h3 : 4 * n ≤ n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right n h4
    omega
  have e1 : L₁ n m = n / 2 + 1 := by
    have up : ∀ k, L₁ n m ≤ k ↔ n / 2 + 1 ≤ k := by
      intro k
      rw [L₁_le_iff hn0, E₁, hm]
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [(hsq j).1, mul_assoc, Nat.mul_div_cancel_left _ two_pos,
          show 2 * j / 2 = j by omega, Nat.add_one_le_iff, Nat.add_one_le_iff]
        exact Nat.mul_lt_mul_left (by omega)
      · rw [(hsq j).2, show (2 * j + 1) / 2 = j by omega,
          Nat.le_div_iff_mul_le two_pos]
        constructor
        · intro h
          by_contra hk
          have : (2 * j + 1) * k ≤ (2 * j + 1) * j := Nat.mul_le_mul_left _ (by omega)
          nlinarith
        · intro h
          have : (2 * j + 1) * (j + 1) ≤ (2 * j + 1) * k := Nat.mul_le_mul_left _ h
          nlinarith
    exact le_antisymm ((up _).2 le_rfl) ((up _).1 le_rfl)
  have e2 : (L₂ n m : ℝ) = (⌈Real.sqrt (8 * (m : ℝ))⌉₊ : ℝ) - n := by
    have h : (n : ℝ) ≤ Real.sqrt (8 * m) := by
      apply Real.le_sqrt_of_sq_le
      have : (n : ℝ) ^ 2 < 4 * m := by exact_mod_cast hlo
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [L₂, mul_B_dens hn0, Nat.ceil_sub_natCast, Nat.cast_sub]
    exact_mod_cast h.trans (Nat.le_ceil _)
  have e3 : L₃ n m = n / 3 + 1 := by
    refine le_antisymm ?_ ?_
    · rw [L₃_le_iff hlo hhi, E₃, hm]
      by_cases h7 : 7 ≤ n
      · obtain ⟨k, hk⟩ : ∃ k, k = n / 3 + 1 := ⟨_, rfl⟩
        rw [← hk, ite_eq_left (by omega), Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
        obtain ⟨i, hi⟩ : ∃ i, 3 * k = n + 1 + i := ⟨3 * k - n - 1, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j, n = k + 4 + j := ⟨n - k - 4, by omega⟩
        have h1 : n ^ 2 / 4 * 4 ≤ n ^ 2 := Nat.div_mul_le_self _ _
        have h2 : n ^ 2 + 4 + 3 * k ^ 2 ≤ 4 * n * k := by
          have hi' : 2 * k = 5 + j + i := by omega
          nlinarith [Nat.zero_le (i * j), Nat.zero_le (i * k)]
        omega
      · interval_cases n <;> decide
    · have c := (C_spec (dens_range hlo hhi).2.1 (dens_range hlo hhi).2.2).1
      have h : ((n / 3 : ℕ) : ℝ) < (n : ℝ) * C (dens n m) := by
        have a1 : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by exact_mod_cast Nat.cast_div_le
        have a2 := mul_lt_mul_of_pos_left c (show (0 : ℝ) < n by exact_mod_cast hn0)
        linarith
      exact Nat.lt_ceil.2 h
  rw [feasible_iff hlo hhi, e1, e2, e3]

/-! ## The maximum number of edges -/

/-- The most edges of a graph of order `n` with no triangle whose sorted degrees exceed
`k₁`, `k₂`, `k₃` respectively.  The ordering `k₃ ≤ k₂ ≤ k₁` of the written statement is not
needed. -/
theorem max_edges (n k₁ k₂ k₃ : ℕ) (h1 : k₁ < n) (h2 : k₂ < n) (h3 : k₃ < n) :
    IsGreatest {m | ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
        ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₁ ≤ k₁ ∨ d₂ ≤ k₂ ∨ d₃ ≤ k₃}
      (max (n ^ 2 / 4) (max (E₁ n k₁) (max (E₂ n k₂) (E₃ n k₃)))) := by
  have hn : 0 < n := by omega
  constructor
  · obtain ⟨M, hM⟩ : ∃ M, M = max (n ^ 2 / 4) (max (E₁ n k₁) (max (E₂ n k₂) (E₃ n k₃))) :=
      ⟨_, rfl⟩
    rw [← hM]
    have : M = n ^ 2 / 4 ∨ M = E₁ n k₁ ∨ (M = E₂ n k₂ ∧ n ^ 2 / 4 < E₂ n k₂) ∨
        M = E₃ n k₃ := by omega
    rcases this with h | h | ⟨h, hbig⟩ | h
    · obtain ⟨G, hG, hf⟩ := exists_triangle_free n M h.le
      exact ⟨G, hG, fun _ _ _ t => absurd t (no_degrees_of_cliqueFree hf)⟩
    · obtain ⟨G, hG, cap⟩ := exists_extremal₁ n k₁ h1
      exact ⟨G, hG.trans h.symm, fun _ _ _ t => Or.inl (cap₁_sorted cap t)⟩
    · have h3k : n ≤ 3 * k₂ := by
        by_contra hcon
        have a : (n + k₂) * 3 ≤ 4 * n := by omega
        have b : (n + k₂) ^ 2 * 9 ≤ 16 * n ^ 2 := by
          have := Nat.pow_le_pow_left a 2
          rw [mul_pow, mul_pow] at this; simpa using this
        have c : E₂ n k₂ ≤ n ^ 2 / 4 := by
          rw [E₂, Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
          have := Nat.div_mul_le_self ((n + k₂) ^ 2) 8
          omega
        omega
      obtain ⟨G, hG, cap⟩ := exists_extremal₂ n k₂ h2 h3k
      exact ⟨G, hG.trans h.symm, fun _ _ _ t => Or.inr (Or.inl (cap₂_sorted cap t))⟩
    · obtain ⟨G, hG, cap⟩ := exists_extremal₃ n k₃ h3
      exact ⟨G, hG.trans h.symm, fun _ _ _ t => Or.inr (Or.inr (cap₃_sorted cap t))⟩
  · rintro m ⟨G, hG, hcap⟩
    by_contra hcon
    push Not at hcon
    have hhi : m ≤ n.choose 2 := by
      classical
      rw [← hG, Set.ncard_eq_toFinset_card']
      exact (G.card_edgeFinset_le_card_choose_two).trans (by rw [Fintype.card_fin])
    have hlo : n ^ 2 < 4 * m := by omega
    obtain ⟨d₁, d₂, d₃, t, x, y, z⟩ := lower_bound hlo hhi G hG
    have a1 : ¬ L₁ n m ≤ k₁ := fun h => by have := (L₁_le_iff hn).1 h; omega
    have a2 : ¬ L₂ n m ≤ k₂ := fun h => by have := (L₂_le_iff hn).1 h; omega
    have a3 : ¬ L₃ n m ≤ k₃ := fun h => by have := (L₃_le_iff hlo hhi).1 h; omega
    rcases hcap _ _ _ t with h | h | h <;> omega

/-! ## Exact densities -/

/-- `m = tn²/2` is an edge count of some graph on `n > 0` vertices. -/
theorem admissible_iff (t : ℝ) :
    (∃ n m : ℕ, 0 < n ∧ m ≤ n.choose 2 ∧ t = dens n m) ↔
      (∃ q : ℚ, (q : ℝ) = t) ∧ 0 ≤ t ∧ t < 1 := by
  constructor
  · rintro ⟨n, m, hn, hm, rfl⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨⟨2 * m / n ^ 2, by simp [dens]⟩, by unfold dens; positivity, ?_⟩
    have : (m : ℝ) ≤ n * (n - 1) / 2 := by
      rw [← Nat.cast_choose_two]; exact_mod_cast hm
    rw [dens, div_lt_one (by positivity)]; nlinarith
  · rintro ⟨⟨q, rfl⟩, h0, h1⟩
    have hq0 : 0 ≤ q := by exact_mod_cast h0
    have hq1 : q < 1 := by exact_mod_cast h1
    obtain ⟨p, hp⟩ : ∃ p : ℕ, q.num = p :=
      ⟨q.num.toNat, (Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0)).symm⟩
    have hqd : (q : ℝ) = p / q.den := by rw [Rat.cast_def, hp]; push_cast; ring
    have hd : 0 < q.den := q.den_pos
    have hpd : p < q.den := by
      have := Rat.num_lt_denom_iff.2 hq1
      omega
    refine ⟨2 * q.den, p * (2 * q.den), by omega, ?_, ?_⟩
    · rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
      have h1' : p * 2 ≤ 2 * q.den - 1 := by omega
      calc p * (2 * q.den) * 2 = (2 * q.den) * (p * 2) := by ring
        _ ≤ (2 * q.den) * (2 * q.den - 1) := Nat.mul_le_mul_left _ h1'
    · rw [hqd, dens]
      have : (q.den : ℝ) ≠ 0 := by positivity
      push_cast; field_simp

/-- A demand `x` against the endpoint `y`: equality only at an irrational endpoint. -/
def Endpt (x y : ℝ) : Prop := x ≤ y ∧ (x = y → Irrational y)

lemma lt_ceil_of_endpt {x y : ℝ} {n : ℕ} (hn : 0 < n) (h : Endpt x y) :
    x * n < ⌈(n : ℝ) * y⌉₊ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_comm]
  rcases h.1.lt_or_eq with hlt | heq
  · exact (mul_lt_mul_of_pos_left hlt hn').trans_le (Nat.le_ceil _)
  · subst heq
    have hirr : Irrational ((n : ℝ) * x) := (h.2 rfl).natCast_mul hn.ne'
    exact lt_of_le_of_ne (Nat.le_ceil _) (hirr.ne_nat _)

/-- A demand failing `Endpt` against `y ≥ 0` is missed by `⌈ny⌉` at all large multiples of
some `K`. -/
lemma ceil_le_of_not_endpt {x y : ℝ} (hy : 0 ≤ y) (h : ¬ Endpt x y) :
    ∃ K M : ℕ, 0 < K ∧ ∀ n : ℕ, M < n → K ∣ n → (⌈(n : ℝ) * y⌉₊ : ℝ) ≤ x * n := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd ⟨hlt.le, fun e => absurd e hlt.ne⟩ h
  · have hrat : ¬ Irrational y := fun hi => h ⟨heq.le, fun _ => hi⟩
    obtain ⟨s, hs⟩ := not_not.1 hrat
    refine ⟨s.den, 0, s.den_pos, ?_⟩
    rintro n - ⟨l, hl⟩
    have e : (n : ℝ) * y = ((s.num * l : ℤ) : ℝ) := by
      rw [← hs, hl, Rat.cast_def]
      have : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_pos.ne'
      push_cast; field_simp
    have h0 : (0 : ℤ) ≤ s.num * l := by
      have : (0 : ℝ) ≤ ((s.num * l : ℤ) : ℝ) := e ▸ by positivity
      exact_mod_cast this
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le h0
    rw [heq, mul_comm y, e, hu]; simp
  · obtain ⟨M, hM⟩ := exists_nat_gt (1 / (x - y))
    refine ⟨1, M, one_pos, fun n hn _ => ?_⟩
    have hMn : (M : ℝ) ≤ n := by exact_mod_cast hn.le
    have hbig : 1 < (n : ℝ) * (x - y) := by
      rw [div_lt_iff₀ (sub_pos.2 hgt)] at hM
      exact hM.trans_le (mul_le_mul_of_nonneg_right hMn (sub_pos.2 hgt).le)
    have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * y by positivity)
    linarith

/-- For rational `1/2 < q < 1` there are admissible orders which are arbitrarily large multiples
of any `K`. -/
lemma exists_admissible (q : ℚ) (h1 : 1 / 2 < (q : ℝ)) (h2 : (q : ℝ) < 1) (K M : ℕ)
    (hK : 0 < K) : ∃ n m : ℕ, M < n ∧ K ∣ n ∧ n ^ 2 < 4 * m ∧ m ≤ n.choose 2 ∧
      2 * (m : ℝ) = q * (n : ℝ) ^ 2 := by
  have hq0 : 0 ≤ q := by
    have : (0 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  have hq1 : q < 1 := by exact_mod_cast h2
  obtain ⟨p, hp⟩ : ∃ p : ℕ, q.num = p :=
    ⟨q.num.toNat, (Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0)).symm⟩
  have hqd : (q : ℝ) = p / q.den := by rw [Rat.cast_def, hp]; push_cast; ring
  have hd : 0 < q.den := q.den_pos
  have hpd : p < q.den := by
    have := Rat.num_lt_denom_iff.2 hq1
    omega
  obtain ⟨j, hj⟩ : ∃ j, j = K * (M + 1) := ⟨_, rfl⟩
  have hjM : M < j := by
    rw [hj]; exact lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_mul_of_pos_left _ hK)
  have hn : j ≤ 2 * q.den * j := Nat.le_mul_of_pos_left _ (by omega)
  have hm : 2 * ((p * q.den * j ^ 2 * 2 : ℕ) : ℝ) = q * ((2 * q.den * j : ℕ) : ℝ) ^ 2 := by
    rw [hqd]
    have : (q.den : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  refine ⟨2 * q.den * j, p * q.den * j ^ 2 * 2, by omega, ?_, ?_, ?_, hm⟩
  · exact (show K ∣ j from ⟨M + 1, hj⟩).mul_left _
  · have : ((2 * q.den * j : ℕ) : ℝ) ^ 2 < 4 * ((p * q.den * j ^ 2 * 2 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((2 * q.den * j : ℕ) : ℝ) ^ 2 := by
        have : 0 < 2 * q.den * j := by omega
        positivity
      nlinarith [mul_lt_mul_of_pos_right h1 hpos]
    exact_mod_cast this
  · rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
    have h1' : p * (2 * j) ≤ 2 * q.den * j - 1 := by
      have e : (p + 1) * (2 * j) ≤ q.den * (2 * j) := Nat.mul_le_mul_right _ hpd
      have e1 : (p + 1) * (2 * j) = p * (2 * j) + 2 * j := by ring
      have e2 : q.den * (2 * j) = 2 * q.den * j := by ring
      omega
    calc p * q.den * j ^ 2 * 2 * 2 = (2 * q.den * j) * (p * (2 * j)) := by ring
      _ ≤ (2 * q.den * j) * (2 * q.den * j - 1) := Nat.mul_le_mul_left _ h1'

lemma dens_eq_of {t : ℝ} {n m : ℕ} (hn : 0 < n) (h : 2 * (m : ℝ) = t * (n : ℝ) ^ 2) :
    dens n m = t := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [dens, h]; field_simp

/-- If one of the three demands fails `Endpt`, there are counterexamples at arbitrarily large
admissible orders. -/
lemma exact_fails (q : ℚ) (h1 : 1 / 2 < (q : ℝ)) (h2 : (q : ℝ) < 1) (a b c : ℝ)
    (h : ¬ (Endpt a q ∧ Endpt b (B q) ∧ Endpt c (C q))) (N : ℕ) :
    ∃ n, N < n ∧ ∃ G : SimpleGraph (Fin n),
      2 * (G.edgeSet.ncard : ℝ) = q * (n : ℝ) ^ 2 ∧ ¬ Meets G a b c := by
  have pick : ∀ x y : ℝ, 0 ≤ y → ¬ Endpt x y → ∃ n m : ℕ, N < n ∧ n ^ 2 < 4 * m ∧
      m ≤ n.choose 2 ∧ 2 * (m : ℝ) = q * (n : ℝ) ^ 2 ∧ (⌈(n : ℝ) * y⌉₊ : ℝ) ≤ x * n := by
    intro x y hy hxy
    obtain ⟨K, M, hK, hle⟩ := ceil_le_of_not_endpt hy hxy
    obtain ⟨n, m, hn, hdvd, hlo, hhi, hm⟩ := exists_admissible q h1 h2 K (max N M) hK
    exact ⟨n, m, by omega, hlo, hhi, hm, hle n (by omega) hdvd⟩
  obtain ⟨c3, -, -⟩ := C_spec h1 h2
  obtain ⟨o1, -⟩ := order_C_B h1 h2
  have cases : ¬ Endpt a q ∨ ¬ Endpt b (B q) ∨ ¬ Endpt c (C q) := by
    by_contra hcon
    push Not at hcon
    exact h hcon
  rcases cases with hx | hx | hx
  · obtain ⟨n, m, hN, hlo, hhi, hm, hle⟩ := pick a q (by linarith) hx
    have hμ := dens_eq_of (by omega) hm
    obtain ⟨G, hG, cap⟩ := sharp₁ hlo hhi
    refine ⟨n, hN, G, by rw [hG]; exact hm, ?_⟩
    rintro ⟨d₁, d₂, d₃, tr, x, _, _⟩
    rw [L₁, hμ] at cap
    exact not_lt_of_capped (Or.inl hle) (cap _ _ _ tr) (degrees_pos tr).1 x
  · obtain ⟨n, m, hN, hlo, hhi, hm, hle⟩ := pick b (B q) (by linarith) hx
    have hμ := dens_eq_of (by omega) hm
    obtain ⟨G, hG, cap⟩ := sharp₂ hlo hhi
    refine ⟨n, hN, G, by rw [hG]; exact hm, ?_⟩
    rintro ⟨d₁, d₂, d₃, tr, _, x, _⟩
    rw [L₂, hμ] at cap
    exact not_lt_of_capped (Or.inl hle) (cap _ _ _ tr) (degrees_pos tr).2.1 x
  · obtain ⟨n, m, hN, hlo, hhi, hm, hle⟩ := pick c (C q) (by linarith) hx
    have hμ := dens_eq_of (by omega) hm
    obtain ⟨G, hG, cap⟩ := sharp₃ hlo hhi
    refine ⟨n, hN, G, by rw [hG]; exact hm, ?_⟩
    rintro ⟨d₁, d₂, d₃, tr, _, _, x⟩
    rw [L₃, hμ] at cap
    exact not_lt_of_capped (Or.inl hle) (cap _ _ _ tr) (degrees_pos tr).2.2 x

lemma meets_of_endpt (q : ℚ) (h1 : 1 / 2 < (q : ℝ)) {a b c : ℝ}
    (h : Endpt a q ∧ Endpt b (B q) ∧ Endpt c (C q)) (n : ℕ) (G : SimpleGraph (Fin n))
    (hn : 0 < n) (hG : 2 * (G.edgeSet.ncard : ℝ) = q * (n : ℝ) ^ 2) : Meets G a b c := by
  obtain ⟨ha, hb, hc⟩ := h
  have hμ := dens_eq_of hn hG
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hhi : G.edgeSet.ncard ≤ n.choose 2 := by
    classical
    rw [Set.ncard_eq_toFinset_card']
    exact (G.card_edgeFinset_le_card_choose_two).trans (by rw [Fintype.card_fin])
  have hlo : n ^ 2 < 4 * G.edgeSet.ncard := by
    have : (n : ℝ) ^ 2 < 4 * G.edgeSet.ncard := by
      nlinarith [mul_lt_mul_of_pos_right h1 (show 0 < (n : ℝ) ^ 2 by positivity)]
    exact_mod_cast this
  refine (feasible_iff hlo hhi a b c).2 ⟨?_, ?_, ?_⟩ G rfl
  · rw [L₁, hμ]; exact lt_ceil_of_endpt hn ha
  · rw [L₂, hμ]; exact lt_ceil_of_endpt hn hb
  · rw [L₃, hμ]; exact lt_ceil_of_endpt hn hc

/-- **Exact density** `1/2 < q < 1`, rational: every admissible order. -/
theorem exact_density_all (q : ℚ) (h1 : 1 / 2 < (q : ℝ)) (h2 : (q : ℝ) < 1) (a b c : ℝ) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n → 2 * (G.edgeSet.ncard : ℝ) = q * (n : ℝ) ^ 2 →
      Meets G a b c) ↔ Endpt a q ∧ Endpt b (B q) ∧ Endpt c (C q) := by
  refine ⟨fun h => ?_, meets_of_endpt q h1⟩
  by_contra hcon
  obtain ⟨n, hn, G, hG, hfail⟩ := exact_fails q h1 h2 a b c hcon 0
  exact hfail (h n G (by omega) hG)

/-- **Exact density** `1/2 < q < 1`, rational: all sufficiently large admissible orders. -/
theorem exact_density_eventually (q : ℚ) (h1 : 1 / 2 < (q : ℝ)) (h2 : (q : ℝ) < 1)
    (a b c : ℝ) :
    (∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      2 * (G.edgeSet.ncard : ℝ) = q * (n : ℝ) ^ 2 → Meets G a b c) ↔
      Endpt a q ∧ Endpt b (B q) ∧ Endpt c (C q) := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    obtain ⟨n, hn, G, hG, hfail⟩ := exact_fails q h1 h2 a b c hcon N
    exact hfail (hN n hn.le G hG)
  · intro h
    filter_upwards [eventually_gt_atTop 0] with n hn G hG
    exact meets_of_endpt q h1 h n G hn hG

/-- **Exact density** `t ≤ 1/2`: every admissible order has a triangle-free graph. -/
theorem exact_density_low (t : ℝ) (ht : t ≤ 1 / 2) (n m : ℕ)
    (h : 2 * (m : ℝ) = t * (n : ℝ) ^ 2) (a b c : ℝ) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧ G.CliqueFree 3 ∧ ¬ Meets G a b c := by
  refine infeasible_below n m ?_ a b c
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
  have : (m : ℝ) * 4 ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (n : ℝ))]
  exact_mod_cast this

end ErdosTriangleDegreeTriples

