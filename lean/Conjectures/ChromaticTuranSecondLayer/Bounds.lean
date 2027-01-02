import Conjectures.ChromaticTuranSecondLayer.Frame

/-!
# Upper bounds with a penalty for defects

The edge count and the spectral radius are bounded in terms of the two costs, with a penalty for
unequal parts and for missing cross pairs.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

namespace Frame

variable {r : ℕ} {G : SimpleGraph V} (F : Frame r G)

/-- The number of regular vertices. -/
noncomputable def reg : ℝ := (Fintype.card V : ℝ) - #F.exc

/-- The deviation of a part size from its mean. -/
noncomputable def dev (i : Fin r) : ℝ := (#(F.part i) : ℝ) - F.reg / r

/-- The sum of the squared deviations. -/
noncomputable def devSq : ℝ := ∑ i, F.dev i ^ 2

/-- Twice the number of missing cross pairs. -/
noncomputable def missTwo : ℝ := ∑ v ∈ F.excᶜ, (#(F.mlist v) : ℝ)

lemma card_reg : (#F.excᶜ : ℝ) = F.reg := by
  rw [reg, card_compl, Nat.cast_sub (card_le_univ _)]

lemma wt_one (i : Fin r) : F.wt (fun _ => 1) i = F.reg / r + F.dev i := by
  simp [wt, dev]

lemma devSq_nonneg : 0 ≤ F.devSq := sum_nonneg fun _ _ => sq_nonneg _

lemma missTwo_nonneg : 0 ≤ F.missTwo := sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Splitting off the mean of values indexed by the parts. -/
lemma sum_mean_sq (hr : 0 < r) {N : ℝ} {D : Fin r → ℝ} (h : ∑ i, (N / r + D i) = N) :
    ∑ i, D i = 0 ∧ ∑ i, (N / r + D i) ^ 2 = N ^ 2 / r + ∑ i, D i ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have h0 : ∑ i, D i = 0 := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hr'] at h
    linarith
  refine ⟨h0, ?_⟩
  simp only [add_sq, sum_add_distrib, ← mul_sum, h0, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp; ring

lemma kdeg_cast (a : V) : (kdeg G F.c a : ℝ) = ∑ i, if G.Adj a (F.c i) then (1 : ℝ) else 0 := by
  simp [kdeg]

lemma costL_cast : (costL G F.c : ℝ) = ∑ a ∈ F.exc, ((r : ℝ) - 1 - kdeg G F.c a) := by
  rw [F.costL_eq]; push_cast
  refine sum_congr rfl fun a ha => ?_
  have := F.kdeg_exc ha
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp

lemma costW_cast : (costW G F.c : ℝ)
    = ∑ a ∈ F.exc, (((r : ℝ) - 1) ^ 2 - (kdeg G F.c a : ℝ) ^ 2) := by
  rw [F.costW_eq]; push_cast
  refine sum_congr rfl fun a ha => ?_
  have := F.kdeg_exc ha
  rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 2), Nat.cast_pow, Nat.cast_sub (by omega)]; simp

/-- The regular degree of an exceptional vertex. -/
lemma regSum_le (x : V → ℝ) {B N : ℝ} {D : Fin r → ℝ} (hx : ∀ v, 0 ≤ x v ∧ x v ≤ B)
    (hD : ∀ i, F.wt x i = N / r + D i) (a : V) :
    F.regSum x a ≤ kdeg G F.c a * (N / r) + ∑ i, |D i| + B * #F.sing := by
  have h1 := (abs_le.1 (F.abs_regSum_sub x hx a)).2
  have h2 : ∑ i, (if G.Adj a (F.c i) then F.wt x i else 0)
      ≤ kdeg G F.c a * (N / r) + ∑ i, |D i| := by
    rw [kdeg_cast, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := le_abs_self (D i)
    have := abs_nonneg (D i)
    split_ifs
    · rw [hD]; linarith
    · linarith
  linarith

lemma two_edges_split (hc : G.CliqueFree (r + 1)) (hr : 0 < r) :
    2 * (edges G : ℝ) ≤ dens r * F.reg ^ 2 - F.devSq - F.missTwo
      + 2 * ∑ a ∈ F.exc, F.regSum (fun _ => 1) a + (#F.exc : ℝ) ^ 2 := by
  have h1 := F.quad_split hc fun _ => 1
  rw [quad_one] at h1
  have h2 : ∑ i, (F.reg / r + F.dev i) = F.reg := by
    rw [← sum_congr rfl fun i _ => F.wt_one i, F.sum_wt_univ, ← F.card_reg]; simp
  obtain ⟨-, h3⟩ := sum_mean_sq hr h2
  have h4 : ∑ i, F.wt (fun _ => 1) i ^ 2 = F.reg ^ 2 / r + F.devSq := by
    rw [sum_congr rfl fun i _ => by rw [F.wt_one i], h3, devSq]
  have h5 : ∑ a ∈ F.exc, (1 : ℝ) * ∑ b ∈ F.exc, (if G.Adj a b then (1 : ℝ) else 0)
      ≤ (#F.exc : ℝ) ^ 2 := by
    have : ∀ a ∈ F.exc, (1 : ℝ) * ∑ b ∈ F.exc, (if G.Adj a b then (1 : ℝ) else 0) ≤ #F.exc := by
      intro a _
      rw [one_mul, sum_boole]; exact_mod_cast card_filter_le _ _
    refine (sum_le_sum this).trans ?_
    simp [sq]
  have h6 : dens r * F.reg ^ 2 = F.reg ^ 2 - F.reg ^ 2 / r := by
    have : (r : ℝ) ≠ 0 := by positivity
    unfold dens; field_simp
  rw [h1, h4, h6]
  have h7 : ∑ v ∈ F.excᶜ, (1 : ℝ) = F.reg := by rw [← F.card_reg]; simp
  have h8 : ∑ v ∈ F.excᶜ, (1 : ℝ) * ∑ w ∈ F.mlist v, (1 : ℝ) = F.missTwo := by
    simp [missTwo]
  rw [h7, h8]
  simp only [one_mul] at h5 ⊢
  linarith

lemma costL_expand (hr : 0 < r) : dens r * F.reg ^ 2
      + 2 * ∑ a ∈ F.exc, (kdeg G F.c a : ℝ) * (F.reg / r)
    ≤ dens r * (Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V / r) * costL G F.c
      + (#F.exc : ℝ) ^ 2 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [F.costL_cast]
  have hk : 0 ≤ ∑ a ∈ F.exc, (kdeg G F.c a : ℝ) := by positivity
  simp only [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, reg, dens]
  set f : ℝ := (#F.exc : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  set k : ℝ := ∑ a ∈ F.exc, (kdeg G F.c a : ℝ)
  have e : ((r : ℝ) - 1) / r * n ^ 2 - 2 * (n / r) * (f * r - f * 1 - k) + f ^ 2
      - (((r : ℝ) - 1) / r * (n - f) ^ 2 + 2 * (k * ((n - f) / r)))
      = f ^ 2 / r + 2 * k * f / r := by field_simp; ring
  have : 0 ≤ f ^ 2 / r + 2 * k * f / r := by positivity
  linarith

/-- **Edge bound with a penalty for defects.** -/
theorem edge_bound (hc : G.CliqueFree (r + 1)) (hr : 0 < r) :
    2 * (edges G : ℝ) ≤ dens r * (Fintype.card V : ℝ) ^ 2
      - 2 * (Fintype.card V / r) * costL G F.c - F.devSq / 2 - F.missTwo
      + 2 * #F.exc * #F.sing + (2 * r + 2) * (#F.exc : ℝ) ^ 2 := by
  have h1 := F.two_edges_split hc hr
  have h2 := F.costL_expand hr
  have h3 : ∑ a ∈ F.exc, F.regSum (fun _ => 1) a ≤ ∑ a ∈ F.exc, (kdeg G F.c a : ℝ) * (F.reg / r)
      + #F.exc * ∑ i, |F.dev i| + #F.exc * #F.sing := by
    have : ∀ a ∈ F.exc, F.regSum (fun _ => 1) a ≤ (kdeg G F.c a : ℝ) * (F.reg / r)
        + (∑ i, |F.dev i| + #F.sing) := fun a _ => by
      have := F.regSum_le (fun _ => 1) (B := 1) (fun _ => ⟨zero_le_one, le_rfl⟩) F.wt_one a
      linarith
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have h4 : 2 * (#F.exc : ℝ) * ∑ i, |F.dev i| ≤ F.devSq / 2 + 2 * r * (#F.exc : ℝ) ^ 2 := by
    have : ∀ i, 2 * (#F.exc : ℝ) * |F.dev i| ≤ F.dev i ^ 2 / 2 + 2 * (#F.exc : ℝ) ^ 2 := by
      intro i
      have := sq_nonneg (|F.dev i| - 2 * #F.exc)
      have h := sq_abs (F.dev i)
      nlinarith
    rw [mul_sum]
    refine (sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← sum_div, devSq]; simp; ring
  nlinarith

/-- **The exceptional set is bounded.** -/
theorem exc_bound (hc : G.CliqueFree (r + 1)) (hr : 0 < r) {A δ : ℝ}
    (hδ : δ * (2 * r ^ 2) ≤ 1)
    (he : dens r * (Fintype.card V : ℝ) ^ 2 / 2 - A * Fintype.card V ≤ edges G)
    (hcl : ∀ i, |(classCard G (F.c i) : ℝ) - Fintype.card V / r| ≤ δ * Fintype.card V)
    (hs : (#F.exc + #F.sing : ℝ) ≤ δ * Fintype.card V) (hn : 0 < Fintype.card V) :
    (#F.exc : ℝ) ≤ 2 * r * A := by
  have h1 := F.two_edges_split hc hr
  set n : ℝ := (Fintype.card V : ℝ) with hn'
  have hnpos : 0 < n := by rw [hn']; exact_mod_cast hn
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hδ0 : 0 ≤ δ * n := by
    have : (0 : ℝ) ≤ #F.exc + #F.sing := by positivity
    linarith
  have hreg : ∀ a ∈ F.exc, F.regSum (fun _ => 1) a
      ≤ ((r : ℝ) - 2) * (n / r + δ * n) + δ * n := by
    intro a ha
    have h2 : ∀ w ∈ F.excᶜ, (if G.Adj a w then (1 : ℝ) else 0)
        ≤ (if w ∈ F.sing then 1 else 0)
          + ∑ i, if G.Adj a (F.c i) ∧ Twin G w (F.c i) then (1 : ℝ) else 0 := by
      intro w hw
      have h0 : (0 : ℝ) ≤ ∑ i, if G.Adj a (F.c i) ∧ Twin G w (F.c i) then (1 : ℝ) else 0 :=
        sum_nonneg fun _ _ => by split_ifs <;> norm_num
      by_cases h3 : G.Adj a w
      · by_cases h4 : w ∈ F.sing
        · simp only [h3, h4, ite_true]; linarith
        · have h5 : Twin G w (F.c (F.root w)) := by
            simpa [sing, mem_compl.1 hw] using h4
          have h6 : G.Adj a (F.c (F.root w)) := by
            rw [G.adj_comm, ← h5, G.adj_comm]; exact h3
          have := single_le_sum (f := fun i => if G.Adj a (F.c i) ∧ Twin G w (F.c i)
            then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) (mem_univ (F.root w))
          simp only [h5, h6, and_self, ite_true] at this
          simp only [h3, h4, ite_true, ite_false]; linarith
      · simp only [h3, ite_false]
        have : (0 : ℝ) ≤ if w ∈ F.sing then 1 else 0 := by split_ifs <;> norm_num
        linarith
    refine (sum_le_sum h2).trans ?_
    rw [sum_add_distrib, sum_comm]
    have h3 : ∑ w ∈ F.excᶜ, (if w ∈ F.sing then (1 : ℝ) else 0) ≤ δ * n := by
      rw [sum_boole]
      have : (#(F.excᶜ.filter fun w => w ∈ F.sing) : ℝ) ≤ #F.sing := by
        exact_mod_cast card_le_card fun w hw => (mem_filter.1 hw).2
      have h0 : (0 : ℝ) ≤ #F.exc := by positivity
      linarith
    have h4 : ∀ i, (∑ w ∈ F.excᶜ, if G.Adj a (F.c i) ∧ Twin G w (F.c i) then (1 : ℝ) else 0)
        ≤ if G.Adj a (F.c i) then n / r + δ * n else 0 := by
      intro i
      by_cases h : G.Adj a (F.c i)
      · simp only [h, true_and, ite_true, sum_boole]
        have h5 : (#(F.excᶜ.filter fun w => Twin G w (F.c i)) : ℝ) ≤ classCard G (F.c i) := by
          exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
        linarith [(abs_le.1 (hcl i)).2]
      · simp [h]
    have h5 : ∑ i, (if G.Adj a (F.c i) then n / r + δ * n else 0)
        ≤ ((r : ℝ) - 2) * (n / r + δ * n) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ((kdeg G F.c a : ℝ) + 2) ≤ r := by exact_mod_cast F.kdeg_exc ha
      unfold kdeg at this; linarith
    linarith [sum_le_sum fun i (_ : i ∈ univ) => h4 i]
  have h6 : ∑ a ∈ F.exc, F.regSum (fun _ => 1) a
      ≤ #F.exc * (((r : ℝ) - 2) * (n / r + δ * n) + δ * n) := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hreg
  have h7 := F.devSq_nonneg
  have h8 := F.missTwo_nonneg
  set f : ℝ := (#F.exc : ℝ) with hf
  have hf0 : 0 ≤ f := by positivity
  have hfδ : f ≤ δ * n := by
    have : (0 : ℝ) ≤ #F.sing := by positivity
    linarith
  have hregeq : F.reg = n - f := rfl
  rw [hregeq] at h1
  have e1 : dens r * (n - f) ^ 2 + 2 * (f * (((r : ℝ) - 2) * (n / r + δ * n) + δ * n))
      = dens r * n ^ 2 - 2 * (f * n / r) + dens r * f ^ 2 + 2 * f * (δ * n) * (r - 1) := by
    unfold dens; field_simp; ring
  have hd1 : dens r ≤ 1 := by
    unfold dens; rw [div_le_one (by positivity)]; linarith
  have h9 : dens r * f ^ 2 + f ^ 2 ≤ 2 * f * (δ * n) := by nlinarith
  have h10 : 2 * f * (δ * n) * r ≤ f * n / r := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 * f * (δ * n) * r * r = f * n * (δ * (2 * r ^ 2)) := by ring
      _ ≤ f * n * 1 := by gcongr
      _ = _ := by ring
  have h11 : f * n / r ≤ 2 * A * n := by nlinarith
  rw [div_le_iff₀ (by positivity)] at h11
  nlinarith

/-- The quantities for a positive eigenvector used in the spectral bound. -/
lemma spec_coords (hc : G.CliqueFree (r + 1)) {x : V → ℝ} {lam : ℝ} (hx : ∀ v, 0 < x v)
    (he : ∀ v, nsum G x v = lam * x v) (hN : ∑ v ∈ F.excᶜ, x v = F.reg)
    (hN0 : 0 < F.reg) (hlam : F.reg / 3 + #F.exc ≤ lam) (hlam' : lam ≤ Fintype.card V)
    (hp : ∀ i, (#(F.part i) : ℝ) ≤ 3 * F.reg / 5) (hf : 100 * (#F.exc : ℝ) ≤ F.reg)
    (hm : 100 * (#F.sing : ℝ) ≤ F.reg) :
    (∀ v, x v ≤ 3) ∧ ∀ v ∉ F.exc, 1 / 10 ≤ x v := by
  have hf0 : (0 : ℝ) ≤ #F.exc := by positivity
  have hpos : 0 < lam := by linarith
  have hall : ∀ v, nsum G x v ≤ ∑ w, x w := fun v =>
    sum_le_sum fun w _ => by split_ifs <;> simp [(hx w).le]
  have hmax : ∀ v, x v ≤ 3 := by
    intro v
    have : (univ : Finset V).Nonempty := ⟨v, mem_univ v⟩
    obtain ⟨w, -, hw⟩ := exists_max_image univ x this
    have h1 : ∑ a, x a ≤ F.reg + #F.exc * x w := by
      rw [← sum_compl_add_sum F.exc, hN]
      have : ∑ a ∈ F.exc, x a ≤ #F.exc * x w := by
        simpa using sum_le_card_nsmul F.exc x (x w) fun a _ => hw a (mem_univ a)
      linarith
    have h2 := hall w
    rw [he] at h2
    have h3 : F.reg / 3 * x w ≤ F.reg / 3 * 3 := by nlinarith [hx w]
    exact (hw v (mem_univ v)).trans (le_of_mul_le_mul_left h3 (by positivity))
  refine ⟨hmax, fun v hv => ?_⟩
  have hsplit : ∀ u, nsum G x u = F.regSum x u + ∑ b ∈ F.exc, if G.Adj u b then x b else 0 := by
    intro u; rw [nsum, regSum, sum_compl_add_sum]
  have hexc : ∀ u, 0 ≤ ∑ b ∈ F.exc, (if G.Adj u b then x b else 0) ∧
      ∑ b ∈ F.exc, (if G.Adj u b then x b else 0) ≤ 3 * #F.exc := by
    intro u
    refine ⟨sum_nonneg fun b _ => by split_ifs <;> simp [(hx b).le], ?_⟩
    have := sum_le_card_nsmul F.exc (fun b => if G.Adj u b then x b else 0) 3 fun b _ => by
      split_ifs
      · exact hmax b
      · norm_num
    rw [nsmul_eq_mul] at this; linarith
  set i := F.root v with hi
  have hX0 : 0 ≤ F.wt x i := sum_nonneg fun w _ => (hx w).le
  have h1 : lam * F.wt x i ≤ #(F.part i) * (F.reg - F.wt x i + 3 * #F.exc) := by
    rw [wt, mul_sum, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u hu => ?_
    obtain ⟨-, hu1, hu2⟩ := mem_filter.1 hu
    rw [← he, hsplit, F.regSum_regular hc x hu1, hN, hu2]
    have : 0 ≤ ∑ w ∈ F.mlist u, x w := sum_nonneg fun w _ => (hx w).le
    have h3 := (hexc u).2
    simp only [wt] at *
    linarith
  have h2 : F.wt x i ≤ 3 * F.reg / 4 := by
    by_contra hcon
    push Not at hcon
    have hp0 : (0 : ℝ) ≤ #(F.part i) := by positivity
    have h3 : (lam + #(F.part i)) * F.wt x i ≤ #(F.part i) * (F.reg + 3 * #F.exc) := by linarith
    have h4 : (lam + #(F.part i)) * (3 * F.reg / 4) ≤ (lam + #(F.part i)) * F.wt x i := by gcongr
    have h5 : #(F.part i) * (F.reg + 3 * #F.exc) ≤ #(F.part i) * (F.reg * (103 / 100)) := by
      gcongr; linarith
    have h6 : (#(F.part i) : ℝ) * F.reg ≤ 3 * F.reg / 5 * F.reg := by gcongr; exact hp i
    have h7 : F.reg / 3 * F.reg ≤ lam * F.reg := by gcongr; linarith
    nlinarith
  have h3 : ∑ w ∈ F.mlist v, x w ≤ 3 * #F.sing := by
    have h4 := sum_le_card_nsmul (F.mlist v) x 3 fun w _ => hmax w
    have h5 : (#(F.mlist v) : ℝ) ≤ #F.sing := by exact_mod_cast card_le_card (F.mlist_subset hv)
    rw [nsmul_eq_mul] at h4; linarith
  have h4 := he v
  rw [hsplit, F.regSum_regular hc x hv, hN] at h4
  have h5 := (hexc v).1
  have h6 : F.reg * (22 / 100) ≤ lam * x v := by rw [← h4]; linarith
  have h7 : lam * x v ≤ F.reg * (101 / 100) * x v := by
    have : (Fintype.card V : ℝ) = F.reg + #F.exc := by unfold reg; ring
    gcongr
    · exact (hx v).le
    · linarith
  have h8 : F.reg * (22 / 100) ≤ F.reg * (101 / 100 * x v) := by linarith
  have := le_of_mul_le_mul_left h8 hN0
  linarith

/-- The contribution of one exceptional vertex. -/
lemma exc_term {r k N x S E m lam A f : ℝ} (hr : 2 ≤ r) (hN : 0 < N) (hx : 0 ≤ x) (hx3 : x ≤ 3)
    (hE : 0 ≤ E) (hm : 0 ≤ m) (hS : S ≤ k * (N / r) + E + 3 * m)
    (h1 : lam - (r - 1) / r * N ≤ f) (h2 : -A ≤ lam - (r - 1) / r * N) (hf : 0 ≤ f) :
    2 * (x * S) - lam * x ^ 2
      ≤ N * (k ^ 2 / (r * (r - 1))) + (6 * E + 18 * m + 9 * (A + f)) := by
  have h3 : x * S ≤ x * (k * (N / r)) + 3 * E + 9 * m := by
    have h4 : x * S ≤ x * (k * (N / r) + E + 3 * m) := mul_le_mul_of_nonneg_left hS hx
    have h5 : x * (E + 3 * m) ≤ 3 * (E + 3 * m) := by gcongr
    linarith
  have h6 : 2 * (x * (k * (N / r))) - (r - 1) / r * N * x ^ 2 ≤ N * (k ^ 2 / (r * (r - 1))) := by
    have h7 : N * (k ^ 2 / (r * (r - 1))) - (2 * (x * (k * (N / r))) - (r - 1) / r * N * x ^ 2)
        = N * (r - 1) / r * (x - k / (r - 1)) ^ 2 := by
      have h8 : r - 1 ≠ 0 := by linarith
      field_simp; ring
    have : 0 ≤ N * (r - 1) / r * (x - k / (r - 1)) ^ 2 := by
      have : 0 ≤ r - 1 := by linarith
      positivity
    linarith
  have h9 : -(lam - (r - 1) / r * N) * x ^ 2 ≤ 9 * (A + f) := by
    have h10 : x ^ 2 ≤ 9 := by nlinarith
    have h11 : 0 ≤ x ^ 2 := sq_nonneg _
    nlinarith
  linarith

lemma sum_abs_le (D : Fin r → ℝ) (f : ℝ) :
    f * (6 * ∑ i, |D i|) ≤ (∑ i, D i ^ 2) / 2 + 18 * r * f ^ 2 := by
  have h : ∀ i, |D i| * (6 * f) ≤ D i ^ 2 / 2 + 18 * f ^ 2 := fun i => by
    have := sq_nonneg (|D i| - 6 * f)
    have h := sq_abs (D i)
    nlinarith
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => h i
  rw [sum_add_distrib, ← sum_div, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  linarith

lemma missTwo_le {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hx1 : ∀ v ∉ F.exc, 1 / 10 ≤ x v) :
    F.missTwo / 100 ≤ ∑ v ∈ F.excᶜ, x v * ∑ w ∈ F.mlist v, x w := by
  rw [missTwo, sum_div]
  refine sum_le_sum fun v hv => ?_
  have h1 := hx1 v (mem_compl.1 hv)
  have h2 : (#(F.mlist v) : ℝ) * (1 / 10) ≤ ∑ w ∈ F.mlist v, x w := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw => hx1 w (mem_filter.1 hw).2.1
  have h3 := hx v
  calc (#(F.mlist v) : ℝ) / 100 = 1 / 10 * (#(F.mlist v) * (1 / 10)) := by ring
    _ ≤ x v * ∑ w ∈ F.mlist v, x w := by gcongr

lemma excQuad_le {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hx3 : ∀ v, x v ≤ 3) :
    ∑ a ∈ F.exc, x a * ∑ b ∈ F.exc, (if G.Adj a b then x b else 0) ≤ 9 * (#F.exc : ℝ) ^ 2 := by
  have h1 : ∀ a ∈ F.exc, x a * ∑ b ∈ F.exc, (if G.Adj a b then x b else 0)
      ≤ 3 * (#F.exc * 3) := by
    intro a _
    have h2 : ∑ b ∈ F.exc, (if G.Adj a b then x b else 0) ≤ #F.exc * 3 := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun b _ => ?_
      split_ifs
      · exact hx3 b
      · norm_num
    have h3 : 0 ≤ ∑ b ∈ F.exc, (if G.Adj a b then x b else 0) :=
      sum_nonneg fun b _ => by split_ifs <;> simp [hx b]
    exact mul_le_mul (hx3 a) h2 h3 (by norm_num)
  have := sum_le_card_nsmul _ _ _ h1
  rw [nsmul_eq_mul] at this; linarith

lemma devSq_le (x : V → ℝ) : F.devSq ≤ 2 * ∑ i, (F.wt x i - F.reg / r) ^ 2
    + 2 * F.reg * ∑ v ∈ F.excᶜ, (x v - 1) ^ 2 := by
  have h1 : ∀ i, F.dev i = (F.wt x i - F.reg / r) - ∑ v ∈ F.part i, (x v - 1) := by
    intro i
    simp only [dev, wt, sum_sub_distrib]; simp
  have h2 : ∀ i, (∑ v ∈ F.part i, (x v - 1)) ^ 2 ≤ F.reg * ∑ v ∈ F.part i, (x v - 1) ^ 2 := by
    intro i
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    gcongr
    rw [← F.card_reg]
    have h4 : F.part i ⊆ F.excᶜ := fun v hv => mem_compl.2 (mem_filter.1 hv).2.1
    exact_mod_cast card_le_card h4
  have h3 : ∑ i, ∑ v ∈ F.part i, (x v - 1) ^ 2 = ∑ v ∈ F.excᶜ, (x v - 1) ^ 2 :=
    F.sum_wt_univ fun v => (x v - 1) ^ 2
  rw [devSq, ← h3, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [h1]
  have := h2 i
  nlinarith [sq_nonneg ((F.wt x i - F.reg / r) + ∑ v ∈ F.part i, (x v - 1))]

lemma costW_expand (hr : 2 ≤ r) :
    (dens r * Fintype.card V - costW G F.c / (r * (r - 1))) * F.reg
      = F.reg ^ 2 - F.reg ^ 2 / r
        + F.reg * ((∑ a ∈ F.exc, (kdeg G F.c a : ℝ) ^ 2) / (r * (r - 1))) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hnN : (Fintype.card V : ℝ) = F.reg + #F.exc := by simp [reg]
  rw [F.costW_cast, hnN, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h8 : (r : ℝ) - 1 ≠ 0 := by linarith
  unfold dens; field_simp; ring

/-- **Spectral bound with a penalty for defects.** -/
theorem spec_bound (hc : G.CliqueFree (r + 1)) (hr : 2 ≤ r) {x : V → ℝ} {lam A : ℝ}
    (he : ∀ v, nsum G x v = lam * x v) (hN : ∑ v ∈ F.excᶜ, x v = F.reg)
    (hN0 : 0 < F.reg) (hlam : F.reg / 3 ≤ lam)
    (hl1 : dens r * Fintype.card V - A ≤ lam) (hl2 : lam ≤ dens r * Fintype.card V)
    (hx : ∀ v, 0 ≤ x v) (hx3 : ∀ v, x v ≤ 3) (hx1 : ∀ v ∉ F.exc, 1 / 10 ≤ x v) :
    lam * F.reg ≤ (dens r * Fintype.card V - costW G F.c / (r * (r - 1))) * F.reg
      - F.devSq / 6 - F.missTwo / 100 + 18 * #F.exc * #F.sing
      + 9 * #F.exc * (A + #F.exc) + 9 * (#F.exc : ℝ) ^ 2 + 18 * r * (#F.exc : ℝ) ^ 2 := by
  have hr0 : 0 < r := by omega
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hf0 : (0 : ℝ) ≤ #F.exc := by positivity
  have hnN : (Fintype.card V : ℝ) = F.reg + #F.exc := by simp [reg]
  have hDi : ∀ i, F.wt x i = F.reg / r + (F.wt x i - F.reg / r) := fun i => by ring
  obtain ⟨-, hDsq⟩ := sum_mean_sq hr0 (N := F.reg) (D := fun i => F.wt x i - F.reg / r)
    (by rw [← sum_congr rfl fun i _ => hDi i, F.sum_wt_univ, hN])
  have hZ0 : 0 ≤ ∑ v ∈ F.excᶜ, (x v - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : ∑ v, x v ^ 2
      = F.reg + ∑ v ∈ F.excᶜ, (x v - 1) ^ 2 + ∑ a ∈ F.exc, x a ^ 2 := by
    rw [← sum_compl_add_sum F.exc]
    congr 1
    have h1 : ∀ v, x v ^ 2 = (x v - 1) ^ 2 + 2 * x v - 1 := fun v => by ring
    rw [sum_congr rfl fun v _ => h1 v, sum_sub_distrib, sum_add_distrib, ← mul_sum, hN]
    simp only [sum_const, nsmul_eq_mul, mul_one, F.card_reg]
    ring
  have hquad := F.quad_split hc x
  have hwsq : ∑ i, F.wt x i ^ 2 = F.reg ^ 2 / r + ∑ i, (F.wt x i - F.reg / r) ^ 2 := by
    rw [← hDsq]; exact sum_congr rfl fun i _ => by rw [← hDi i]
  rw [quad_eq_of_eig G he, hnorm, hN, hwsq] at hquad
  have hmiss := F.missTwo_le hx hx1
  have hexq := F.excQuad_le hx hx3
  have hd1 : dens r ≤ 1 := by unfold dens; rw [div_le_one (by positivity)]; linarith
  have hd0 : 0 ≤ dens r := by unfold dens; apply div_nonneg <;> linarith
  have hlc1 : lam - dens r * F.reg ≤ #F.exc := by
    rw [hnN] at hl2
    have := mul_le_mul_of_nonneg_right hd1 hf0
    linarith
  have hlc2 : -A ≤ lam - dens r * F.reg := by
    rw [hnN] at hl1
    have := mul_nonneg hd0 hf0
    linarith
  have hE0 : 0 ≤ ∑ i, |F.wt x i - F.reg / r| := sum_nonneg fun _ _ => abs_nonneg _
  have hex : ∀ a ∈ F.exc, 2 * (x a * F.regSum x a) - lam * x a ^ 2
      ≤ F.reg * ((kdeg G F.c a : ℝ) ^ 2 / (r * (r - 1)))
        + (6 * ∑ i, |F.wt x i - F.reg / r| + 18 * #F.sing + 9 * (A + #F.exc)) := fun a _ =>
    exc_term hrR hN0 (hx a) (hx3 a) hE0 (Nat.cast_nonneg #F.sing)
      (F.regSum_le x (B := 3) (fun v => ⟨hx v, hx3 v⟩) hDi a) hlc1 hlc2 hf0
  have hexs := sum_le_sum hex
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_div, sum_const,
    nsmul_eq_mul] at hexs
  have hV := F.devSq_le x
  have hlZ : F.reg / 3 * ∑ v ∈ F.excᶜ, (x v - 1) ^ 2 ≤ lam * ∑ v ∈ F.excᶜ, (x v - 1) ^ 2 := by
    gcongr
  have hS := sum_abs_le (fun i => F.wt x i - F.reg / r) (#F.exc : ℝ)
  have hD0 : 0 ≤ ∑ i, (F.wt x i - F.reg / r) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [F.costW_expand hr]
  generalize ∑ i, (F.wt x i - F.reg / r) ^ 2 = D2 at *
  generalize ∑ v ∈ F.excᶜ, (x v - 1) ^ 2 = Z at *
  generalize ∑ i, |F.wt x i - F.reg / r| = E at *
  generalize ∑ a ∈ F.exc, x a * F.regSum x a = S at *
  generalize ∑ a ∈ F.exc, x a ^ 2 = Y at *
  generalize ∑ v ∈ F.excᶜ, x v * ∑ w ∈ F.mlist v, x w = M at *
  linarith

end Frame

end ChromaticTuranSecondLayer
