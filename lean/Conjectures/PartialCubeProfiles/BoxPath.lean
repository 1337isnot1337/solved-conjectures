import Conjectures.PartialCubeProfiles.BoxCore

/-! # Comparison along a path, with explicit parameters

The errors of the pieces and the centred terms are added up, and the exponential bounds are applied to
every choice of signs of the cells. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d] {w : Site d → ℝ} {K : Finset (Site d)}

/-- The rate accumulated by a cell after `j` pieces. -/
noncomputable def rate (w : Site d → ℝ) (K : Finset (Site d)) (s : ℝ) (ℓ : ℕ) (x : Site d) (ω : Steps d)
    (j : ℕ) (β : Site d) : ℝ :=
  ∑ i ∈ Finset.range j, capW w K * Lhat s ℓ (x + pos ω (i * ℓ)) β

/-- The stopped weight of a cell. -/
noncomputable def gw (w : Site d → ℝ) (K : Finset (Site d)) (s T : ℝ) (ℓ : ℕ) (x : Site d) (ω : Steps d)
    (j : ℕ) (β : Site d) : ℝ :=
  if rate w K s ℓ x ω (j + 1) β ≤ T then Real.exp (rate w K s ℓ x ω (j + 1) β) else 0

/-- The signed trace of a piece. -/
noncomputable def F1 (w : Site d → ℝ) (K : Finset (Site d)) (s T : ℝ) (ℓ : ℕ) (x : Site d)
    (B : Finset (Site d)) (σ : Site d → ℝ) (j : ℕ) (ω ω' : Steps d) : ℝ :=
  ∑ β ∈ B, -(σ β * gw w K s T ℓ x ω j β) *
    ∑ z ∈ cell s β, prodW w x ω (j * ℓ) z * (1 - prodW w (x + pos ω (j * ℓ)) ω' ℓ z)

/-- The signed number of visits of a piece. -/
noncomputable def F2 (s : ℝ) (ℓ : ℕ) (x : Site d) (B : Finset (Site d)) (σ : Site d → ℝ) (j : ℕ)
    (ω ω' : Steps d) : ℝ :=
  ∑ β ∈ B, σ β * vis s (x + pos ω (j * ℓ)) ω' ℓ β

lemma dep_rate (s : ℝ) (ℓ : ℕ) (x : Site d) {j k : ℕ} (hk : (j - 1) * ℓ ≤ k) (β : Site d) :
    Dep k fun ω => rate w K s ℓ x ω j β :=
  Dep.sum (f := fun i ω => capW w K * Lhat s ℓ (x + pos ω (i * ℓ)) β) fun i hi =>
    (dep_pos (le_trans (Nat.mul_le_mul_right ℓ (by have := Finset.mem_range.1 hi; omega)) hk)).comp
      fun y => capW w K * Lhat s ℓ (x + y) β

/-- The signs attached to a set of cells. -/
noncomputable def sg (S : Finset (Site d)) (β : Site d) : ℝ :=
  open Classical in if β ∈ S then 1 else -1

omit [NeZero d] in
lemma sg_abs (S : Finset (Site d)) (β : Site d) : |sg S β| = 1 := by
  unfold sg; split_ifs <;> simp

omit [NeZero d] in
lemma exists_sign (B : Finset (Site d)) (X : Site d → ℝ) : ∃ S ∈ B.powerset,
    ∑ β ∈ B, |X β| = ∑ β ∈ B, sg S β * X β := by
  classical
  refine ⟨B.filter fun β => 0 ≤ X β, Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
  refine Finset.sum_congr rfl fun β hβ => ?_
  unfold sg
  by_cases h : 0 ≤ X β
  · rw [ite_eq_left (Finset.mem_filter.2 ⟨hβ, h⟩), one_mul, abs_of_nonneg h]
  · have h2 : β ∉ B.filter fun β => 0 ≤ X β := fun h' => h (Finset.mem_filter.1 h').2
    rw [ite_eq_right h2, abs_of_neg (not_le.1 h)]; ring

omit [NeZero d] in
lemma vis_blocks (s : ℝ) (ℓ : ℕ) (x : Site d) (ω : Steps d) (M : ℕ) (β : Site d) : vis s x ω (M * ℓ) β =
    ∑ j ∈ Finset.range M, vis s (x + pos ω (j * ℓ)) (shift (j * ℓ) ω) ℓ β := by
  induction M with
  | zero => simp [vis]
  | succ M ih => rw [Finset.sum_range_succ, ← ih, add_mul, one_mul, vis_add]

/-- The deterministic comparison at the multiples of the length of a piece. -/
lemma IsPat.path_bound (h : IsPat w K) {r R s T η n₁ n₂ X : ℝ} {ℓ : ℕ} (hs : 2 ≤ s) (hT : 0 ≤ T)
    {B : Finset (Site d)} (hc : Cov r R s B K) (hu : capW w K * (ℓ / (s / 2) ^ d) ≤ 1) (x : Site d)
    (ω : Steps d) (M : ℕ)
    (herr : ∀ (A : Site d → ℝ), (∀ z, 0 ≤ A z) → (∀ z, A z ≤ 1) → ∀ y : Site d,
      ∑ β ∈ B, errB w K s ℓ A y β ≤ η * ℓ * U r y)
    (hsq : ∀ y : Site d, capW w K * (ℓ * Pr (Hit r R ℓ y)) * (capW w K * (ℓ / (s / 2) ^ d)) ≤ η * ℓ * U r y)
    (hX : ∑ j ∈ Finset.range M, ℓ * U r (x + pos ω (j * ℓ)) ≤ X) (hη : 0 ≤ η)
    (h1 : ∀ S ∈ B.powerset, ∑ j ∈ Finset.range M, (F1 w K s T ℓ x B (sg S) j ω (shift (j * ℓ) ω) -
      ∫ ω', F1 w K s T ℓ x B (sg S) j ω ω' ∂(W d)) ≤ n₁)
    (h2 : ∀ S ∈ B.powerset, ∑ j ∈ Finset.range M, (F2 s ℓ x B (sg S) j ω (shift (j * ℓ) ω) -
      ∫ ω', F2 s ℓ x B (sg S) j ω ω' ∂(W d)) ≤ n₂) :
    ∑ β ∈ B, |∑ z ∈ cell s β, prodW w x ω (M * ℓ) z -
      cnt s β * Real.exp (-(capW w K * (vis s x ω (M * ℓ) β / cnt s β)))| ≤
      (∑ β ∈ B, cnt s β) * Real.exp (-(T - 1)) + n₁ + Real.exp T * (2 * η * X) + capW w K * n₂ := by
  have hs0 : 0 < s := by linarith
  have hc0 := h.capW_nonneg
  let S : ℕ → Site d := fun j => x + pos ω (j * ℓ)
  let A : ℕ → Site d → ℝ := fun j z => prodW w x ω (j * ℓ) z
  have hA0 : ∀ j z, 0 ≤ A j z := fun j z => h.prodW_nonneg _ _ _ _
  have hA1 : ∀ j z, A j z ≤ 1 := fun j z => h.prodW_le_one _ _ _ _
  have hAs : ∀ j z, A (j + 1) z = A j z * prodW w (S j) (shift (j * ℓ) ω) ℓ z := fun j z => by
    simp only [A, S]; rw [show (j + 1) * ℓ = j * ℓ + ℓ by ring, prodW_add]
  let a : Site d → ℕ → ℝ := fun β j => ∑ z ∈ cell s β, A j z
  let tr : Site d → ℕ → Steps d → ℝ := fun β j ω' =>
    ∑ z ∈ cell s β, A j z * (1 - prodW w (S j) ω' ℓ z)
  let I : Site d → ℕ → ℝ := fun β j => ∫ ω', tr β j ω' ∂(W d)
  let D : Site d → ℕ → ℝ := fun β j => -(tr β j (shift (j * ℓ) ω) - I β j)
  let u : Site d → ℕ → ℝ := fun β j => capW w K * Lhat s ℓ (S j) β
  let e : Site d → ℕ → ℝ := fun β j => errB w K s ℓ (A j) (S j) β
  have hseq := fun β => seq_bound (a := a β) (D := D β) (u := u β) (e := e β) (C := cnt s β) hT
    (by simp [a, A, prodW, cnt])
    (fun j => Finset.sum_le_sum fun z _ => by
      rw [hAs]; exact mul_le_of_le_one_right (hA0 j z) (h.prodW_le_one _ _ _ _))
    (fun j => Finset.sum_nonneg fun z _ => hA0 j z)
    (fun j => mul_nonneg hc0 (Lhat_nonneg _ _ _ _))
    (fun j => (mul_le_mul_of_nonneg_left (Lhat_le hs ℓ (S j) β) hc0).trans hu)
    (fun j => by
      have e1 : a β (j + 1) - D β j - a β j * (1 - u β j) =
          -(I β j - capW w K * Lhat s ℓ (S j) β * a β j) := by
        have : a β (j + 1) = a β j - tr β j (shift (j * ℓ) ω) := by
          simp only [a, tr, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun z _ => by rw [hAs]; ring
        rw [this]; simp only [D, u]; ring
      rw [e1, abs_neg]; exact le_rfl) M
  -- the weighted centred terms
  have hY : ∑ β ∈ B, |∑ j ∈ Finset.range M, (if ∑ i ∈ Finset.range (j + 1), u β i ≤ T then
      Real.exp (∑ i ∈ Finset.range (j + 1), u β i) else 0) * D β j| ≤ n₁ := by
    obtain ⟨S', hS', hE⟩ := exists_sign B fun β => ∑ j ∈ Finset.range M,
      (if ∑ i ∈ Finset.range (j + 1), u β i ≤ T then
        Real.exp (∑ i ∈ Finset.range (j + 1), u β i) else 0) * D β j
    rw [hE]
    refine le_trans (le_of_eq ?_) (h1 S' hS')
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdt : ∀ β, Dep ℓ (tr β j) := fun β => dep_tr w (A j) (cell s β) (S j) ℓ
    have e2 : ∫ ω', F1 w K s T ℓ x B (sg S') j ω ω' ∂(W d) =
        ∑ β ∈ B, -(sg S' β * gw w K s T ℓ x ω j β) * I β j := by
      simp only [F1]
      rw [integral_finsetSum _ fun β _ => ((hdt β).comp fun a => -(sg S' β * gw w K s T ℓ x ω j β) * a).integrable]
      exact Finset.sum_congr rfl fun β _ => integral_const_mul _ _
    rw [e2, F1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    change _ = -(sg S' β * gw w K s T ℓ x ω j β) * tr β j (shift (j * ℓ) ω) - _
    have e3 : (if ∑ i ∈ Finset.range (j + 1), u β i ≤ T then
        Real.exp (∑ i ∈ Finset.range (j + 1), u β i) else 0) = gw w K s T ℓ x ω j β := rfl
    rw [e3]; simp only [D]; ring
  -- the errors of the pieces
  have hE : ∑ β ∈ B, ∑ j ∈ Finset.range M, (e β j + cnt s β * u β j ^ 2) ≤ 2 * η * X := by
    rw [Finset.sum_comm]
    have h3 : ∀ j ∈ Finset.range M, ∑ β ∈ B, (e β j + cnt s β * u β j ^ 2) ≤
        2 * η * (ℓ * U r (S j)) := fun j _ => by
      rw [Finset.sum_add_distrib]
      have b1 := herr (A j) (hA0 j) (hA1 j) (S j)
      have b2 : ∑ β ∈ B, cnt s β * u β j ^ 2 ≤ η * ℓ * U r (S j) := by
        refine le_trans ?_ (hsq (S j))
        calc _ ≤ ∑ β ∈ B, capW w K * (cnt s β * Lhat s ℓ (S j) β) * (capW w K * (ℓ / (s / 2) ^ d)) := by
              refine Finset.sum_le_sum fun β _ => ?_
              have c1 := Lhat_nonneg s ℓ (S j) β
              have c2 := Lhat_le hs ℓ (S j) β
              have c3 := (cnt_pos hs β).le
              calc _ = capW w K * (cnt s β * Lhat s ℓ (S j) β) * (capW w K * Lhat s ℓ (S j) β) := by
                    simp only [u]; ring
                _ ≤ _ := by gcongr
          _ = capW w K * (∑ β ∈ B, cnt s β * Lhat s ℓ (S j) β) * (capW w K * (ℓ / (s / 2) ^ d)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (sum_cnt_Lhat hs hc ℓ (S j)) hc0
      calc _ ≤ η * ℓ * U r (S j) + η * ℓ * U r (S j) := add_le_add b1 b2
        _ = _ := by ring
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hX (by positivity)
  -- the occupation of the cells
  have hV : ∑ β ∈ B, |vis s x ω (M * ℓ) β - ∑ j ∈ Finset.range M, cnt s β * Lhat s ℓ (S j) β| ≤ n₂ := by
    obtain ⟨S', hS', hE⟩ := exists_sign B fun β =>
      vis s x ω (M * ℓ) β - ∑ j ∈ Finset.range M, cnt s β * Lhat s ℓ (S j) β
    rw [hE]
    refine le_trans (le_of_eq ?_) (h2 S' hS')
    have e4 : ∀ β, vis s x ω (M * ℓ) β = ∑ j ∈ Finset.range M, vis s (S j) (shift (j * ℓ) ω) ℓ β :=
      vis_blocks s ℓ x ω M
    have e5 : ∀ j, ∫ ω', F2 s ℓ x B (sg S') j ω ω' ∂(W d) =
        ∑ β ∈ B, sg S' β * (cnt s β * Lhat s ℓ (S j) β) := fun j => by
      simp only [F2]
      rw [integral_finsetSum _ fun β _ =>
        ((dep_vis s (x + pos ω (j * ℓ)) β le_rfl).comp fun a => sg S' β * a).integrable]
      exact Finset.sum_congr rfl fun β _ => by rw [integral_const_mul, Lhat_eq hs]
    simp only [e4, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e5, F2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun β _ => by simp only [S]; ring
  have hfin : ∀ β ∈ B, |a β M - cnt s β * Real.exp (-(capW w K * (vis s x ω (M * ℓ) β / cnt s β)))| ≤
      (cnt s β * Real.exp (-(T - 1)) + |∑ j ∈ Finset.range M, (if ∑ i ∈ Finset.range (j + 1), u β i ≤ T then
        Real.exp (∑ i ∈ Finset.range (j + 1), u β i) else 0) * D β j| +
      Real.exp T * ∑ j ∈ Finset.range M, (e β j + cnt s β * u β j ^ 2)) +
      capW w K * |vis s x ω (M * ℓ) β - ∑ j ∈ Finset.range M, cnt s β * Lhat s ℓ (S j) β| := fun β _ => by
    refine (abs_sub_le _ (cnt s β * Real.exp (-∑ j ∈ Finset.range M, u β j)) _).trans
      (add_le_add (hseq β) ?_)
    have hcp := cnt_pos hs β
    rw [← mul_sub, abs_mul, abs_of_pos hcp]
    have hexp : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |Real.exp (-p) - Real.exp (-q)| ≤ |q - p| := by
      have aux : ∀ p q : ℝ, 0 ≤ p → p ≤ q → |Real.exp (-p) - Real.exp (-q)| ≤ |q - p| := fun p q hp hpq => by
        have g1 : Real.exp (-q) ≤ Real.exp (-p) := Real.exp_le_exp.2 (by linarith)
        rw [abs_of_nonneg (sub_nonneg.2 g1), abs_of_nonneg (sub_nonneg.2 hpq)]
        have g2 : Real.exp (-q) = Real.exp (-p) * Real.exp (p - q) := by rw [← Real.exp_add]; ring_nf
        have g3 := Real.add_one_le_exp (p - q)
        have g4 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have g5 := Real.exp_pos (-p)
        rw [g2]; nlinarith
      intro p q hp hq
      rcases le_total p q with h3 | h3
      · exact aux p q hp h3
      · rw [abs_sub_comm, abs_sub_comm q p]; exact aux q p hq h3
    have hS0 : 0 ≤ ∑ j ∈ Finset.range M, u β j :=
      Finset.sum_nonneg fun j _ => mul_nonneg hc0 (Lhat_nonneg _ _ _ _)
    have hv0 : 0 ≤ capW w K * (vis s x ω (M * ℓ) β / cnt s β) :=
      mul_nonneg hc0 (div_nonneg (vis_nonneg _ _ _ _ _) hcp.le)
    refine (mul_le_mul_of_nonneg_left (hexp _ _ hS0 hv0) hcp.le).trans (le_of_eq ?_)
    rw [← abs_of_pos hcp, ← abs_mul, abs_of_pos hcp, ← abs_of_nonneg hc0, ← abs_mul, abs_of_nonneg hc0]
    congr 1
    simp only [u, ← Finset.mul_sum]; field_simp
  refine (Finset.sum_le_sum hfin).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have g1 := mul_le_mul_of_nonneg_left hE (Real.exp_pos T).le
  have g2 := mul_le_mul_of_nonneg_left hV hc0
  linarith

/-- The exponential bound for the exceptional paths, with explicit parameters. -/
lemma IsPat.path_prob (h : IsPat w K) (hd : 3 ≤ d) {r R s T ε τ t : ℝ} {ℓ : ℕ} (hr : 20000 ≤ r)
    (hs : 2 ≤ s) (hT : 0 ≤ T) (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1) (hℓ1 : 1 ≤ ℓ)
    (hℓ : (ℓ : ℝ) ≤ ε * r ^ 2) {B : Finset (Site d)} (hc : Cov r R s B K) (hτ : 0 < τ)
    (hτb : 2 * τ * (Real.exp T * (K.card + 1) * ℓ) ≤ 1) (x : Site d) :
    Pr {ω | ∃ M : ℕ, ¬((∑ j ∈ Finset.range M, ℓ * U r (x + pos ω (j * ℓ)) ≤ 1920 * r ^ 2 * t) ∧
      (∀ S ∈ B.powerset, ∑ j ∈ Finset.range M, (F1 w K s T ℓ x B (sg S) j ω (shift (j * ℓ) ω) -
        ∫ ω', F1 w K s T ℓ x B (sg S) j ω ω' ∂(W d)) ≤
          t / τ + τ * (Real.exp T * (K.card + 1)) ^ 2 * ℓ * hitC d R * (1920 * r ^ 2 * t)) ∧
      (∀ S ∈ B.powerset, ∑ j ∈ Finset.range M, (F2 s ℓ x B (sg S) j ω (shift (j * ℓ) ω) -
        ∫ ω', F2 s ℓ x B (sg S) j ω ω' ∂(W d)) ≤
          t / τ + τ * (Real.exp T * (K.card + 1)) ^ 2 * ℓ * hitC d R * (1920 * r ^ 2 * t)))} ≤
      (2 + 2 * 2 ^ B.card) * Real.exp (-t) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  set b := Real.exp T * (K.card + 1) * ℓ with hb
  have hT1 : 1 ≤ Real.exp T := Real.one_le_exp hT
  have hbℓ : (ℓ : ℝ) ≤ b := by
    rw [hb]; refine le_mul_of_one_le_left hℓ0.le ?_
    have : (1 : ℝ) ≤ K.card + 1 := by simp
    nlinarith
  have hHd : ∀ y : Site d, Dep ℓ (· ∈ Hit r R ℓ y) := dep_Hit r R ℓ
  let E₀ : Set (Steps d) := {ω | ∃ M : ℕ, 96 * r ^ 2 * t ≤ ∑ k ∈ Finset.range M, V r ℓ (x + pos ω (k * ℓ))}
  let E : (ℕ → Steps d → Steps d → ℝ) → Set (Steps d) := fun F => {ω | ∃ M : ℕ, t ≤ τ * (∑ j ∈ Finset.range M,
    (F j ω (shift (j * ℓ) ω) - ∫ ω', F j ω ω' ∂(W d))) -
      τ ^ 2 * b ^ 2 * ∑ j ∈ Finset.range M, Pr (Hit r R ℓ (x + pos ω (j * ℓ)))}
  have hE₀ : Pr E₀ ≤ 2 * Real.exp (-t) := occ_block hd hr x ℓ t
  have hE1 : ∀ S ∈ B.powerset, Pr (E (F1 w K s T ℓ x B (sg S))) ≤ Real.exp (-t) := fun S _ => by
    refine noise (F := F1 w K s T ℓ x B (sg S)) (H := Hit r R ℓ) (b := b) hHd ?_ ?_ hτ.le hτb x ?_ t
    · intro j ω'
      refine Dep.sum (f := fun β ω => -(sg S β * gw w K s T ℓ x ω j β) * ∑ z ∈ cell s β,
        prodW w x ω (j * ℓ) z * (1 - prodW w (x + pos ω (j * ℓ)) ω' ℓ z)) fun β _ => ?_
      refine ((dep_rate s ℓ x (by simp) β).comp fun a => if a ≤ T then Real.exp a else 0).comp2
        (Dep.sum (f := fun z ω => prodW w x ω (j * ℓ) z * (1 - prodW w (x + pos ω (j * ℓ)) ω' ℓ z))
          fun z _ => (dep_prodW w x z le_rfl).comp2 (dep_pos le_rfl)
            fun a y => a * (1 - prodW w (x + y) ω' ℓ z)) fun g a => -(sg S β * g) * a
    · intro j ω
      exact Dep.sum fun β _ => (dep_tr w (prodW w x ω (j * ℓ)) (cell s β) (x + pos ω (j * ℓ)) ℓ).comp
        fun a => -(sg S β * gw w K s T ℓ x ω j β) * a
    · intro j ω ω'
      have hg0 : ∀ β, 0 ≤ gw w K s T ℓ x ω j β := fun β => by
        unfold gw; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
      have hg1 : ∀ β, gw w K s T ℓ x ω j β ≤ Real.exp T := fun β => by
        unfold gw; split_ifs with hh; exacts [Real.exp_le_exp.2 hh, (Real.exp_pos _).le]
      have hq0 : ∀ z, 0 ≤ 1 - prodW w (x + pos ω (j * ℓ)) ω' ℓ z := fun z =>
        sub_nonneg.2 (h.prodW_le_one _ _ _ _)
      constructor
      · rw [F1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h3 : ∀ β ∈ B, |-(sg S β * gw w K s T ℓ x ω j β) * ∑ z ∈ cell s β, prodW w x ω (j * ℓ) z *
            (1 - prodW w (x + pos ω (j * ℓ)) ω' ℓ z)| ≤
            Real.exp T * ∑ z ∈ cell s β, (1 - prodW w (x + pos ω (j * ℓ)) ω' ℓ z) := fun β _ => by
          rw [abs_mul, abs_neg, abs_mul, sg_abs, one_mul, abs_of_nonneg (hg0 β), abs_of_nonneg
            (Finset.sum_nonneg fun z _ => mul_nonneg (h.prodW_nonneg _ _ _ _) (hq0 z))]
          refine mul_le_mul (hg1 β) (Finset.sum_le_sum fun z _ =>
            mul_le_of_le_one_left (hq0 z) (h.prodW_le_one _ _ _ _)) (Finset.sum_nonneg fun z _ =>
              mul_nonneg (h.prodW_nonneg _ _ _ _) (hq0 z)) (Real.exp_pos _).le
        refine (Finset.sum_le_sum h3).trans ?_
        rw [← Finset.mul_sum, sum_cells hs0 B fun _ z => 1 - prodW w (x + pos ω (j * ℓ)) ω' ℓ z, hb,
          mul_assoc]
        refine mul_le_mul_of_nonneg_left ((h.trace_le _ _ _ _).trans ?_) (Real.exp_pos _).le
        nlinarith
      · intro hω
        refine Finset.sum_eq_zero fun β hβ => ?_
        rw [Finset.sum_eq_zero fun z hz => ?_, mul_zero]
        rw [h.prodW_miss hc (by rw [(mem_cell hs0).1 hz]; exact hβ) hω]; simp
  have hE2 : ∀ S ∈ B.powerset, Pr (E (F2 s ℓ x B (sg S))) ≤ Real.exp (-t) := fun S _ => by
    refine noise (F := F2 s ℓ x B (sg S)) (H := Hit r R ℓ) (b := b) hHd ?_ ?_ hτ.le hτb x ?_ t
    · intro j ω'
      exact (dep_pos le_rfl).comp fun y => ∑ β ∈ B, sg S β * vis s (x + y) ω' ℓ β
    · intro j ω
      exact Dep.sum fun β _ => (dep_vis s (x + pos ω (j * ℓ)) β le_rfl).comp fun a => sg S β * a
    · intro j ω ω'
      constructor
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hbℓ)
        refine le_trans (Finset.sum_le_sum fun β _ => ?_) (sum_vis_le s B (x + pos ω (j * ℓ)) ω' ℓ)
        rw [abs_mul, sg_abs, one_mul, abs_of_nonneg (vis_nonneg _ _ _ _ _)]
      · intro hω
        exact Finset.sum_eq_zero fun β hβ => by rw [vis_miss hc hβ hω, mul_zero]
  have hsub : ∀ ω, ω ∉ E₀ → ∀ M : ℕ, ∑ j ∈ Finset.range M, ℓ * U r (x + pos ω (j * ℓ)) ≤ 1920 * r ^ 2 * t := by
    intro ω hω M
    have h1 : ¬ 96 * r ^ 2 * t ≤ ∑ k ∈ Finset.range M, V r ℓ (x + pos ω (k * ℓ)) := fun h => hω ⟨M, h⟩
    have h2 : ∑ j ∈ Finset.range M, ℓ * U r (x + pos ω (j * ℓ)) ≤
        20 * ∑ k ∈ Finset.range M, V r ℓ (x + pos ω (k * ℓ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => V_ge hr0 (hℓ.trans (by nlinarith [pow_pos hr0 2])) _
    push Not at h1; linarith
  have hnoise : ∀ F, ∀ ω, ω ∉ E₀ → ω ∉ E F → ∀ M : ℕ, ∑ j ∈ Finset.range M, (F j ω (shift (j * ℓ) ω) -
      ∫ ω', F j ω ω' ∂(W d)) ≤
      t / τ + τ * (Real.exp T * (K.card + 1)) ^ 2 * ℓ * hitC d R * (1920 * r ^ 2 * t) := by
    intro F ω h0 h1 M
    have h2 : ¬ _ := fun h => h1 ⟨M, h⟩
    push Not at h2
    have h3 : ∑ j ∈ Finset.range M, ℓ * Pr (Hit r R ℓ (x + pos ω (j * ℓ))) ≤
        hitC d R * (1920 * r ^ 2 * t) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsub ω h0 M) (hitC_pos R).le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := hit_le hr0 hR hε hε1 hℓ1 hℓ (x + pos ω (j * ℓ))
      nlinarith
    rw [← Finset.mul_sum] at h3
    set q₁ := ∑ j ∈ Finset.range M, (F j ω (shift (j * ℓ) ω) - ∫ ω', F j ω ω' ∂(W d))
    set q₂ := ∑ j ∈ Finset.range M, Pr (Hit r R ℓ (x + pos ω (j * ℓ)))
    have h4 : q₁ ≤ t / τ + τ * b ^ 2 * q₂ := by
      have : τ * q₁ ≤ τ * (t / τ + τ * b ^ 2 * q₂) := by
        have : τ * (t / τ + τ * b ^ 2 * q₂) = t + τ ^ 2 * b ^ 2 * q₂ := by field_simp
        linarith
      exact le_of_mul_le_mul_left this hτ
    refine h4.trans (add_le_add_right ?_ _)
    calc τ * b ^ 2 * q₂ = τ * (Real.exp T * (K.card + 1)) ^ 2 * ℓ * (ℓ * q₂) := by rw [hb]; ring
      _ ≤ τ * (Real.exp T * (K.card + 1)) ^ 2 * ℓ * (hitC d R * (1920 * r ^ 2 * t)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  refine (Pr_mono (B := E₀ ∪ ((⋃ S ∈ B.powerset, E (F1 w K s T ℓ x B (sg S))) ∪
    ⋃ S ∈ B.powerset, E (F2 s ℓ x B (sg S)))) ?_).trans ?_
  · rintro ω ⟨M, hM⟩
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
    exact hM ⟨hsub ω hcon.1 M, fun S hS => hnoise _ ω hcon.1 (hcon.2.1 S hS) M,
      fun S hS => hnoise _ ω hcon.1 (hcon.2.2 S hS) M⟩
  · refine (Pr_union _ _).trans ?_
    have h1 := (Pr_biUnion B.powerset fun S => E (F1 w K s T ℓ x B (sg S))).trans (Finset.sum_le_sum hE1)
    have h2 := (Pr_biUnion B.powerset fun S => E (F2 s ℓ x B (sg S))).trans (Finset.sum_le_sum hE2)
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul] at h1 h2
    push_cast at h1 h2
    have h3 := Pr_union (⋃ S ∈ B.powerset, E (F1 w K s T ℓ x B (sg S)))
      (⋃ S ∈ B.powerset, E (F2 s ℓ x B (sg S)))
    linarith

end PartialCubeProfiles
