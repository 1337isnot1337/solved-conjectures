import Conjectures.RainbowSevenCycleJointClique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-clock loss bounds for the core cut problem (`WALKS.md` §2.1)

Formalizes the core cut problem quantities (`restrictWeight`, `internalEdgeWeight`,
`degInto`, `excessDeg`, `demand`, `minCliqueLoss`), the defect decomposition
`D = h - G_signed + b`, and the Section 2.1 exponential-clock bounds:
- `clock_price_bound`: if `h > 0` and positive prices `t_i` satisfy `t_i * t_j ≥ h / 4`
  on every competing pair in `Bᶜ`, then `minCliqueLoss G w B m ≤ ∑ i ∈ Bᶜ, w i * t i`.
- `clock_bounds`: `0 ≤ h`, `4 R² ≤ h u²`, and `R² ≤ h b`.

Proved unconditionally via finite discrete geometric clocks (`Fin (M + 1)`) and sending
`M → ∞` then `ε → 0⁺`, avoiding continuous probability measure theory completely.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section CoreClocks

variable {V : Type*} [Fintype V]

/-! ## 1. Core cut problem definitions and partition identities -/

/-- Restricted vertex weight vector supported on `A : Finset V`. -/
noncomputable def restrictWeight (w : V → ℝ) (A : Finset V) : V → ℝ :=
  fun i => if i ∈ A then w i else 0

/-- Internal edge weight `Q_A = edgeWeight G (restrictWeight w A)`. -/
noncomputable def internalEdgeWeight (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) : ℝ :=
  edgeWeight G (restrictWeight w A)

/-- Weighted degree of `i` into a subset `B`. -/
noncomputable def degInto (G : SimpleGraph V) (w : V → ℝ) (B : Finset V) (i : V) : ℝ :=
  ∑ j ∈ G.neighborFinset i ∩ B, w j

/-- Excess demand `g_i = max (d_B(i) - f) 0` where `f = w(B) - m`. -/
noncomputable def excessDeg (G : SimpleGraph V) (w : V → ℝ) (B : Finset V) (m : ℝ) (i : V) : ℝ :=
  max (degInto G w B i - (setWeight w B - m)) 0

/-- Vertex demand `p_i = w_i * g_i`. -/
noncomputable def demand (G : SimpleGraph V) (w : V → ℝ) (B : Finset V) (m : ℝ) (i : V) : ℝ :=
  w i * excessDeg G w B m i

/-- Minimum loss `R(G, w, B, m)` over all `Γ`-cliques `C ⊆ Bᶜ` (`∅` allowed). -/
noncomputable def minCliqueLoss (G : SimpleGraph V) (w : V → ℝ) (B : Finset V) (m : ℝ) : ℝ :=
  let clq := Bᶜ.powerset.filter (fun C : Finset V => (gammaGraph G).IsClique (C : Set V))
  clq.inf' ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    (fun C : Finset V => ∑ i ∈ Bᶜ \ C, demand G w B m i)

lemma minCliqueLoss_le (G : SimpleGraph V) (w : V → ℝ) (B : Finset V) (m : ℝ)
    {C : Finset V} (hCB : C ⊆ Bᶜ) (hC : (gammaGraph G).IsClique (C : Set V)) :
    minCliqueLoss G w B m ≤ ∑ i ∈ Bᶜ \ C, demand G w B m i := by
  unfold minCliqueLoss
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCB, hC⟩)

lemma exists_minCliqueLoss (G : SimpleGraph V) (w : V → ℝ) (B : Finset V) (m : ℝ) :
    ∃ C ⊆ Bᶜ, (gammaGraph G).IsClique (C : Set V) ∧
      ∑ i ∈ Bᶜ \ C, demand G w B m i = minCliqueLoss G w B m := by
  unfold minCliqueLoss
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_mem_eq_inf'
    (s := Bᶜ.powerset.filter (fun C : Finset V => (gammaGraph G).IsClique (C : Set V)))
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    (fun C : Finset V => ∑ i ∈ Bᶜ \ C, demand G w B m i)
  rw [Finset.mem_filter, Finset.mem_powerset] at hCmem
  exact ⟨C, hCmem.1, hCmem.2, hCmin.symm⟩

lemma minCliqueLoss_nonneg (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (B : Finset V) (m : ℝ) : 0 ≤ minCliqueLoss G w B m := by
  obtain ⟨C, _, _, hC⟩ := exists_minCliqueLoss G w B m
  rw [← hC]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _)

/-- Partition identity for edge weights: `Q = Q_B + Q_{Bᶜ} + ∑_{i ∈ Bᶜ} w_i d_B(i)`. -/
lemma edgeWeight_partition (G : SimpleGraph V) (w : V → ℝ) (B : Finset V) :
    edgeWeight G w =
      internalEdgeWeight G w B + internalEdgeWeight G w Bᶜ +
      ∑ i ∈ Bᶜ, w i * degInto G w B i := by
  have hsplit : ∀ A : Finset V,
      2 * internalEdgeWeight G w A = ∑ i ∈ A, ∑ j ∈ G.neighborFinset i ∩ A, w i * w j := by
    intro A
    unfold internalEdgeWeight edgeWeight restrictWeight
    have h1 : ∀ i : V, ∑ j ∈ G.neighborFinset i, (if i ∈ A then w i else 0) * (if j ∈ A then w j else 0) =
        if i ∈ A then ∑ j ∈ G.neighborFinset i ∩ A, w i * w j else 0 := by
      intro i
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceIte]
        have h2 : ∀ j : V, w i * (if j ∈ A then w j else 0) = if j ∈ A then w i * w j else 0 := by
          intro j; split_ifs <;> ring
        simp_rw [h2, ← Finset.sum_filter]
        rfl
      · simp only [hi, ↓reduceIte]; simp
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    ring
  have hcross_symm :
      ∑ i ∈ B, ∑ j ∈ G.neighborFinset i ∩ Bᶜ, w i * w j =
      ∑ i ∈ Bᶜ, ∑ j ∈ G.neighborFinset i ∩ B, w i * w j := by
    have hrew : ∀ (X Y : Finset V),
        ∑ i ∈ X, ∑ j ∈ G.neighborFinset i ∩ Y, w i * w j =
        ∑ i : V, ∑ j : V, if i ∈ X ∧ j ∈ Y ∧ G.Adj i j then w i * w j else 0 := by
      intro X Y
      have h1 : ∀ i : V, (if i ∈ X then ∑ j ∈ G.neighborFinset i ∩ Y, w i * w j else 0) =
          ∑ j : V, if i ∈ X ∧ j ∈ Y ∧ G.Adj i j then w i * w j else 0 := by
        intro i
        by_cases hi : i ∈ X
        · simp only [hi, ↓reduceIte]
          have hsub : G.neighborFinset i ∩ Y = Finset.univ.filter (fun j => j ∈ Y ∧ G.Adj i j) := by
            ext j; simp [SimpleGraph.mem_neighborFinset, and_comm]
          rw [hsub, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro j _; simp
        · simp only [hi, ↓reduceIte]; symm; apply Finset.sum_eq_zero; intro j _; simp
      calc
        ∑ i ∈ X, ∑ j ∈ G.neighborFinset i ∩ Y, w i * w j
            = ∑ i : V, if i ∈ X then ∑ j ∈ G.neighborFinset i ∩ Y, w i * w j else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ i : V, ∑ j : V, if i ∈ X ∧ j ∈ Y ∧ G.Adj i j then w i * w j else 0 := by
              simp_rw [h1]
    rw [hrew B Bᶜ, hrew Bᶜ B, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split_ifs with h1 h2 h2
    · ring
    · exact absurd ⟨h1.2.1, h1.1, h1.2.2.symm⟩ h2
    · exact absurd ⟨h2.2.1, h2.1, h2.2.2.symm⟩ h1
    · rfl
  have h2Q : 2 * edgeWeight G w =
      ∑ i ∈ B, ∑ j ∈ G.neighborFinset i ∩ B, w i * w j +
      ∑ i ∈ B, ∑ j ∈ G.neighborFinset i ∩ Bᶜ, w i * w j +
      ∑ i ∈ Bᶜ, ∑ j ∈ G.neighborFinset i ∩ B, w i * w j +
      ∑ i ∈ Bᶜ, ∑ j ∈ G.neighborFinset i ∩ Bᶜ, w i * w j := by
    have hsplit_nb : ∀ i : V,
        ∑ j ∈ G.neighborFinset i, w i * w j =
        ∑ j ∈ G.neighborFinset i ∩ B, w i * w j + ∑ j ∈ G.neighborFinset i ∩ Bᶜ, w i * w j := by
      intro i
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
        rw [Finset.mem_inter] at h1 h2; exact Finset.mem_compl.mp h2.2 h1.2)]
      congr 1; ext j
      by_cases hj : j ∈ B <;> simp [Finset.mem_inter, Finset.mem_union, hj]
    have h2 : 2 * edgeWeight G w = ∑ i : V, ∑ j ∈ G.neighborFinset i, w i * w j := by
      unfold edgeWeight; ring
    rw [h2]
    have hpart_univ : Finset.univ = B ∪ Bᶜ := (Finset.union_compl B).symm
    rw [hpart_univ, Finset.sum_union disjoint_compl_right]
    simp_rw [hsplit_nb, Finset.sum_add_distrib]
    ring
  have hcross_eq : ∑ i ∈ Bᶜ, ∑ j ∈ G.neighborFinset i ∩ B, w i * w j =
      ∑ i ∈ Bᶜ, w i * degInto G w B i := by
    apply Finset.sum_congr rfl; intro i _; unfold degInto; rw [Finset.mul_sum]
  linarith [hsplit B, hsplit Bᶜ, hcross_symm, h2Q, hcross_eq]

/-- Defect decomposition `D = h - G_signed + b` (`WALKS.md` §2). -/
lemma defect_decomposition (G : SimpleGraph V) (w : V → ℝ) (B : Finset V) (m : ℝ) :
    let f := setWeight w B - m
    let u := setWeight w Bᶜ
    let h := (m ^ 2 + f ^ 2) / 2 - internalEdgeWeight G w B
    let b := u ^ 2 / 2 - internalEdgeWeight G w Bᶜ
    let Gsigned := ∑ i ∈ Bᶜ, w i * (degInto G w B i - f)
    (m ^ 2 + (f + u) ^ 2) / 2 - edgeWeight G w = h - Gsigned + b := by
  intro f u h b Gsigned
  have hQ := edgeWeight_partition G w B
  have hGs : Gsigned = (∑ i ∈ Bᶜ, w i * degInto G w B i) - f * u := by
    dsimp only [Gsigned, u, setWeight]
    have hpt : ∀ i : V, w i * (degInto G w B i - f) = w i * degInto G w B i - f * w i := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only [h, b]
  linarith

/-! ## 2. Discrete geometric clocks race bound (`WALKS.md` §2.1) -/

private lemma sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact le_trans (sum_union_le hf) (add_le_add le_rfl ih)

/-- Limit ratio `(1 - exp (-a * ε)) / (1 - exp (-(a + c) * ε)) → a / (a + c)` as `ε → 0⁺`. -/
private lemma tendsto_exp_ratio {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Filter.Tendsto (fun ε : ℝ => (1 - Real.exp (-a * ε)) / (1 - Real.exp (-(a + c) * ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a / (a + c))) := by
  have hderiv : ∀ r : ℝ, Filter.Tendsto (fun ε : ℝ => (1 - Real.exp (-r * ε)) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds r) := by
    intro r
    have h1 : HasDerivAt (fun ε : ℝ => -r * ε) (-r) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-r)
    have h2 : HasDerivAt (fun ε : ℝ => Real.exp (-r * ε)) (-r) 0 := by
      simpa using h1.exp
    have hd : HasDerivAt (fun ε : ℝ => (1 : ℝ) - Real.exp (-r * ε)) r 0 := by
      simpa using h2.const_sub (1 : ℝ)
    have hlim := hd.tendsto_slope_zero_right
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [Real.exp_zero, div_eq_inv_mul]
  have h1 := hderiv a
  have h2 := hderiv (a + c)
  have hq := h1.div h2 (by linarith)
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := ne_of_gt hε
  simp only [Pi.div_apply]
  field_simp

/-- Single-coordinate truncated geometric PMF on `Fin (M + 1)`. -/
private noncomputable def geomClockPmf (rate ε : ℝ) (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  if k.val < M then Real.exp (-rate * k.val * ε) - Real.exp (-rate * (k.val + 1) * ε)
  else Real.exp (-rate * M * ε)

/-- Product probability on `ι → Fin (M + 1)` with independent rates `w : ι → ℝ`. -/
private noncomputable def geomClockProb {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (ε : ℝ) (M : ℕ) (ω : ι → Fin (M + 1)) : ℝ :=
  ∏ v : ι, geomClockPmf (w v) ε M (ω v)

/-- Minimum clock value across a finset `A`. -/
private def geomClockMin {ι : Type*} {M : ℕ} (A : Finset ι) (ω : ι → Fin (M + 1)) : ℕ :=
  if h : A.Nonempty then A.inf' h (fun v => (ω v).val) else 0

private lemma geomClockPmf_nonneg {rate ε : ℝ} (hr : 0 < rate) (hε : 0 < ε) (M : ℕ)
    (k : Fin (M + 1)) : 0 ≤ geomClockPmf rate ε M k := by
  unfold geomClockPmf; split_ifs
  · linarith [Real.exp_le_exp.mpr (show -rate * ((k.val : ℝ) + 1) * ε ≤ -rate * k.val * ε by nlinarith)]
  · exact le_of_lt (Real.exp_pos _)

private lemma geomClockProb_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ v, 0 < w v)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ) (ω : ι → Fin (M + 1)) : 0 ≤ geomClockProb w ε M ω :=
  Finset.prod_nonneg fun v _ => geomClockPmf_nonneg (hw v) hε M (ω v)

/-- Telescoping tail of a single discrete geometric clock on `Fin (M + 1)`. -/
private lemma geomClock_tail (rate ε : ℝ) (M s : ℕ) (hs : s ≤ M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) => s ≤ k.val), geomClockPmf rate ε M k =
      Real.exp (-rate * s * ε) := by
  obtain ⟨d, hd⟩ : ∃ d, s + d = M := ⟨M - s, by omega⟩
  induction d generalizing s with
  | zero =>
      have hsM : s = M := by omega
      rw [hsM]
      have hfilt : Finset.univ.filter (fun k : Fin (M + 1) => M ≤ k.val) = {Fin.last M} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Fin.ext (by simp; omega), fun h => by subst h; simp⟩
      rw [hfilt, Finset.sum_singleton]
      simp [geomClockPmf]
  | succ d ih =>
      have hlt : s < M := by omega
      let ks : Fin (M + 1) := ⟨s, by omega⟩
      have hfilt : Finset.univ.filter (fun k : Fin (M + 1) => s ≤ k.val) =
          insert ks (Finset.univ.filter (fun k : Fin (M + 1) => s + 1 ≤ k.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ks]
        constructor
        · intro h; by_cases heq : k.val = s; exact Or.inl (Fin.ext heq); exact Or.inr (by omega)
        · rintro (rfl | h); exact le_rfl; omega
      rw [hfilt, Finset.sum_insert (by simp [ks]), ih (s + 1) (by omega) (by omega)]
      simp only [geomClockPmf, ks, hlt, ↓reduceIte]
      push_cast; ring

private lemma geomClock_sum_one (rate ε : ℝ) (M : ℕ) :
    ∑ k : Fin (M + 1), geomClockPmf rate ε M k = 1 := by
  have h := geomClock_tail rate ε M 0 (Nat.zero_le M)
  have hfilt : Finset.univ.filter (fun k : Fin (M + 1) => 0 ≤ k.val) = Finset.univ := by
    ext k; simp
  rw [hfilt] at h; simpa using h

private lemma geomClockProb_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (ε : ℝ) (M : ℕ) :
    ∑ ω : ι → Fin (M + 1), geomClockProb w ε M ω = 1 := by
  unfold geomClockProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun v _ => geomClock_sum_one (w v) ε M

/-- Joint tail probability for two disjoint subsets `A₁, A₂` under `geomClockProb`. -/
private lemma discrete_clock_joint_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (ε : ℝ) (M : ℕ)
    {A₁ A₂ : Finset ι} (hdisj : Disjoint A₁ A₂)
    {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ M) (hs₂ : s₂ ≤ M) :
    ∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
        (∀ v ∈ A₁, s₁ ≤ (ω v).val) ∧ (∀ v ∈ A₂, s₂ ≤ (ω v).val)),
      geomClockProb w ε M ω =
    Real.exp (-(∑ v ∈ A₁, w v) * s₁ * ε) * Real.exp (-(∑ v ∈ A₂, w v) * s₂ * ε) := by
  let f : ι → Fin (M + 1) → ℝ := fun v k =>
    if v ∈ A₁ then (if s₁ ≤ k.val then geomClockPmf (w v) ε M k else 0)
    else if v ∈ A₂ then (if s₂ ≤ k.val then geomClockPmf (w v) ε M k else 0)
    else geomClockPmf (w v) ε M k
  have hprod_eq : ∀ ω : ι → Fin (M + 1),
      ∏ v : ι, f v (ω v) =
        if (∀ v ∈ A₁, s₁ ≤ (ω v).val) ∧ (∀ v ∈ A₂, s₂ ≤ (ω v).val) then
          geomClockProb w ε M ω
        else 0 := by
    intro ω
    split_ifs with hcond
    · unfold geomClockProb
      apply Finset.prod_congr rfl; intro v _
      dsimp only [f]
      split_ifs with h1 _ h2 _
      · rfl
      · exact absurd (hcond.1 v h1) (by assumption)
      · rfl
      · exact absurd (hcond.2 v h2) (by assumption)
      · rfl
    · push Not at hcond
      by_cases h1 : ∀ v ∈ A₁, s₁ ≤ (ω v).val
      · obtain ⟨v, hv2, hvnot⟩ := hcond h1
        have hv1 : v ∉ A₁ := Finset.disjoint_right.mp hdisj hv2
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        dsimp only [f]
        simp only [hv1, hv2, not_le.mpr hvnot, ↓reduceIte]
      · push Not at h1
        obtain ⟨v, hv1, hvnot⟩ := h1
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        dsimp only [f]
        simp only [hv1, not_le.mpr hvnot, ↓reduceIte]
  have hlhs : ∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
      (∀ v ∈ A₁, s₁ ≤ (ω v).val) ∧ (∀ v ∈ A₂, s₂ ≤ (ω v).val)), geomClockProb w ε M ω =
      ∏ v : ι, ∑ k : Fin (M + 1), f v k := by
    rw [Finset.sum_filter, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun ω _ => (hprod_eq ω).symm
  rw [hlhs]
  have hfactor : ∀ v : ι, ∑ k : Fin (M + 1), f v k =
      if v ∈ A₁ then Real.exp (-w v * s₁ * ε)
      else if v ∈ A₂ then Real.exp (-w v * s₂ * ε)
      else 1 := by
    intro v; dsimp only [f]
    by_cases hv1 : v ∈ A₁
    · simp only [hv1, ↓reduceIte, ← Finset.sum_filter]
      exact geomClock_tail (w v) ε M s₁ hs₁
    · simp only [hv1, ↓reduceIte]
      by_cases hv2 : v ∈ A₂
      · simp only [hv2, ↓reduceIte, ← Finset.sum_filter]
        exact geomClock_tail (w v) ε M s₂ hs₂
      · simp only [hv2, ↓reduceIte]
        exact geomClock_sum_one (w v) ε M
  simp_rw [hfactor]
  have hpart : (Finset.univ : Finset ι) = A₁ ∪ A₂ ∪ (A₁ ∪ A₂)ᶜ :=
    (Finset.union_compl (A₁ ∪ A₂)).symm
  rw [hpart, Finset.prod_union disjoint_compl_right, Finset.prod_union hdisj]
  have hp1 : ∏ v ∈ A₁, (if v ∈ A₁ then Real.exp (-w v * s₁ * ε)
      else if v ∈ A₂ then Real.exp (-w v * s₂ * ε) else 1) =
      Real.exp (-(∑ v ∈ A₁, w v) * s₁ * ε) := by
    calc
      _ = ∏ v ∈ A₁, Real.exp (-w v * s₁ * ε) :=
        Finset.prod_congr rfl fun v hv => by simp only [hv, ↓reduceIte]
      _ = Real.exp (∑ v ∈ A₁, -w v * s₁ * ε) := (Real.exp_sum A₁ _).symm
      _ = Real.exp (-(∑ v ∈ A₁, w v) * s₁ * ε) := by
        congr 1
        have : ∀ v ∈ A₁, -w v * (s₁ : ℝ) * ε = -(w v * ((s₁ : ℝ) * ε)) := fun _ _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  have hp2 : ∏ v ∈ A₂, (if v ∈ A₁ then Real.exp (-w v * s₁ * ε)
      else if v ∈ A₂ then Real.exp (-w v * s₂ * ε) else 1) =
      Real.exp (-(∑ v ∈ A₂, w v) * s₂ * ε) := by
    calc
      _ = ∏ v ∈ A₂, Real.exp (-w v * s₂ * ε) :=
        Finset.prod_congr rfl fun v hv => by
          simp only [Finset.disjoint_right.mp hdisj hv, hv, ↓reduceIte]
      _ = Real.exp (∑ v ∈ A₂, -w v * s₂ * ε) := (Real.exp_sum A₂ _).symm
      _ = Real.exp (-(∑ v ∈ A₂, w v) * s₂ * ε) := by
        congr 1
        have : ∀ v ∈ A₂, -w v * (s₂ : ℝ) * ε = -(w v * ((s₂ : ℝ) * ε)) := fun _ _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  have hp3 : ∏ v ∈ (A₁ ∪ A₂)ᶜ, (if v ∈ A₁ then Real.exp (-w v * s₁ * ε)
      else if v ∈ A₂ then Real.exp (-w v * s₂ * ε) else 1) = 1 := by
    apply Finset.prod_eq_one; intro v hv
    rw [Finset.mem_compl, Finset.mem_union, not_or] at hv
    simp only [hv.1, hv.2, ↓reduceIte]
  rw [hp1, hp2, hp3, mul_one]

/-- Finite discrete geometric-clock race inequality on disjoint subsets `A₁, A₂`. -/
private lemma discrete_clock_race_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ v, 0 < w v)
    (ε : ℝ) (hε : 0 < ε) (M : ℕ)
    (A₁ A₂ : Finset ι) (hdisj : Disjoint A₁ A₂) (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
        c₂ * (geomClockMin A₂ ω : ℝ) ≤ c₁ * (geomClockMin A₁ ω : ℝ)),
      geomClockProb w ε M ω ≤
      Real.exp (-(∑ v ∈ A₂, w v) * ((min (Nat.floor (c₁ / c₂ * M)) M : ℕ) : ℝ) * ε) +
      (1 - Real.exp (-(∑ v ∈ A₂, w v) * ε)) /
        (1 - Real.exp (-((∑ v ∈ A₂, w v) + (∑ v ∈ A₁, w v) * (c₂ / c₁)) * ε)) := by
  let α : ℝ := ∑ v ∈ A₂, w v
  let β : ℝ := (∑ v ∈ A₁, w v) * (c₂ / c₁)
  let M' : ℕ := min (Nat.floor (c₁ / c₂ * M)) M
  change ∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
        c₂ * (geomClockMin A₂ ω : ℝ) ≤ c₁ * (geomClockMin A₁ ω : ℝ)),
      geomClockProb w ε M ω ≤
      Real.exp (-α * M' * ε) + (1 - Real.exp (-α * ε)) / (1 - Real.exp (-(α + β) * ε))
  have hP_nn : ∀ ω : ι → Fin (M + 1), 0 ≤ geomClockProb w ε M ω :=
    geomClockProb_nonneg hw hε M
  have hmin_ge : ∀ (A : Finset ι) (hA : A.Nonempty) (ω : ι → Fin (M + 1)) (s : ℕ),
      s ≤ geomClockMin A ω ↔ ∀ v ∈ A, s ≤ (ω v).val := by
    intro A hA ω s; simp only [geomClockMin, hA, ↓reduceDIte, Finset.le_inf'_iff]
  have htail_A2 : ∀ s₂ : ℕ, s₂ ≤ M →
      ∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) => s₂ ≤ geomClockMin A₂ ω),
        geomClockProb w ε M ω = Real.exp (-α * s₂ * ε) := by
    intro s₂ hs₂
    have h0 := discrete_clock_joint_tail w ε M hdisj (Nat.zero_le M) hs₂
    have hfilt : Finset.univ.filter (fun ω : ι → Fin (M + 1) => s₂ ≤ geomClockMin A₂ ω) =
        Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
          (∀ v ∈ A₁, 0 ≤ (ω v).val) ∧ (∀ v ∈ A₂, s₂ ≤ (ω v).val)) := by
      ext ω; simp [hmin_ge A₂ hA₂]
    rw [hfilt, h0]; simp [α]
  have hM'_le_M : M' ≤ M := min_le_right _ _
  have hM'_le_M0 : M' ≤ Nat.floor (c₁ / c₂ * M) := min_le_left _ _
  have hα_pos : 0 < α := Finset.sum_pos (fun v _ => hw v) hA₂
  have hβ_pos : 0 < β := mul_pos (Finset.sum_pos (fun v _ => hw v) hA₁) (div_pos hc₂ hc₁)
  have hEv_split :
      ∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
          c₂ * (geomClockMin A₂ ω : ℝ) ≤ c₁ * (geomClockMin A₁ ω : ℝ)), geomClockProb w ε M ω ≤
        (∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) => M' ≤ geomClockMin A₂ ω),
          geomClockProb w ε M ω) +
        ∑ k ∈ Finset.range M',
          ∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
            Nat.ceil ((c₂ / c₁) * k) ≤ geomClockMin A₁ ω ∧ geomClockMin A₂ ω = k),
            geomClockProb w ε M ω := by
    let Ev := Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
      c₂ * (geomClockMin A₂ ω : ℝ) ≤ c₁ * (geomClockMin A₁ ω : ℝ))
    let EvHi := Finset.univ.filter (fun ω : ι → Fin (M + 1) => M' ≤ geomClockMin A₂ ω)
    let EvK : ℕ → Finset (ι → Fin (M + 1)) := fun k =>
      Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
        Nat.ceil ((c₂ / c₁) * k) ≤ geomClockMin A₁ ω ∧ geomClockMin A₂ ω = k)
    have hsub : Ev ⊆ EvHi ∪ (Finset.range M').biUnion EvK := by
      intro ω hω
      rw [Finset.mem_filter] at hω; rw [Finset.mem_union]
      by_cases hhi : M' ≤ geomClockMin A₂ ω
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩)
      · refine Or.inr (Finset.mem_biUnion.mpr ⟨geomClockMin A₂ ω, Finset.mem_range.mpr (by omega), ?_⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, rfl⟩
        rw [Nat.ceil_le, div_mul_eq_mul_div, div_le_iff₀ hc₁]; linarith
    calc
      ∑ ω ∈ Ev, geomClockProb w ε M ω
          ≤ ∑ ω ∈ EvHi ∪ (Finset.range M').biUnion EvK, geomClockProb w ε M ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hP_nn ω)
      _ ≤ (∑ ω ∈ EvHi, geomClockProb w ε M ω) +
            ∑ ω ∈ (Finset.range M').biUnion EvK, geomClockProb w ε M ω := sum_union_le hP_nn
      _ ≤ (∑ ω ∈ EvHi, geomClockProb w ε M ω) +
            ∑ k ∈ Finset.range M', ∑ ω ∈ EvK k, geomClockProb w ε M ω :=
        add_le_add le_rfl (sum_biUnion_le hP_nn)
  have hterm_k : ∀ k ∈ Finset.range M',
      ∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
          Nat.ceil ((c₂ / c₁) * k) ≤ geomClockMin A₁ ω ∧ geomClockMin A₂ ω = k),
          geomClockProb w ε M ω ≤
        (1 - Real.exp (-α * ε)) * (Real.exp (-(α + β) * ε)) ^ k := by
    intro k hk; rw [Finset.mem_range] at hk
    let sk := Nat.ceil ((c₂ / c₁) * k)
    have hk_le_M0 : (k : ℝ) ≤ (Nat.floor (c₁ / c₂ * M) : ℝ) := by
      exact_mod_cast (show k ≤ Nat.floor (c₁ / c₂ * M) by omega)
    have hsk_le_M : sk ≤ M := by
      dsimp only [sk]; rw [Nat.ceil_le]
      have hM0_le : (Nat.floor (c₁ / c₂ * M) : ℝ) ≤ c₁ / c₂ * M := Nat.floor_le (by positivity)
      have h1 : (c₂ / c₁) * (k : ℝ) ≤ (c₂ / c₁) * (c₁ / c₂ * M) :=
        mul_le_mul_of_nonneg_left (le_trans hk_le_M0 hM0_le) (by positivity)
      have h2 : (c₂ / c₁) * (c₁ / c₂ * M) = M := by field_simp
      linarith
    have hk1_le_M : k + 1 ≤ M := by omega
    let S1 := Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
      sk ≤ geomClockMin A₁ ω ∧ k ≤ geomClockMin A₂ ω)
    let S2 := Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
      sk ≤ geomClockMin A₁ ω ∧ k + 1 ≤ geomClockMin A₂ ω)
    have hS2_sub : S2 ⊆ S1 := by
      intro ω hω; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact ⟨hω.1, by omega⟩
    have hSdiff : Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
        sk ≤ geomClockMin A₁ ω ∧ geomClockMin A₂ ω = k) = S1 \ S2 := by
      ext ω; simp only [S1, S2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hsum_diff : ∑ ω ∈ S1 \ S2, geomClockProb w ε M ω =
        (∑ ω ∈ S1, geomClockProb w ε M ω) - ∑ ω ∈ S2, geomClockProb w ε M ω := by
      rw [eq_sub_iff_add_eq, Finset.sum_sdiff hS2_sub]
    have hS1_val : ∑ ω ∈ S1, geomClockProb w ε M ω =
        Real.exp (-(∑ v ∈ A₁, w v) * sk * ε) * Real.exp (-α * k * ε) := by
      have heq : S1 = Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
          (∀ v ∈ A₁, sk ≤ (ω v).val) ∧ (∀ v ∈ A₂, k ≤ (ω v).val)) := by
        ext ω; simp [S1, hmin_ge A₁ hA₁, hmin_ge A₂ hA₂]
      rw [heq]; exact discrete_clock_joint_tail w ε M hdisj hsk_le_M (by omega)
    have hS2_val : ∑ ω ∈ S2, geomClockProb w ε M ω =
        Real.exp (-(∑ v ∈ A₁, w v) * sk * ε) * Real.exp (-α * ((k + 1 : ℕ) : ℝ) * ε) := by
      have heq : S2 = Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
          (∀ v ∈ A₁, sk ≤ (ω v).val) ∧ (∀ v ∈ A₂, k + 1 ≤ (ω v).val)) := by
        ext ω; simp [S2, hmin_ge A₁ hA₁, hmin_ge A₂ hA₂]
      rw [heq]; exact discrete_clock_joint_tail w ε M hdisj hsk_le_M hk1_le_M
    rw [hSdiff, hsum_diff, hS1_val, hS2_val]
    have hceil_ge : (c₂ / c₁) * (k : ℝ) ≤ (sk : ℝ) := Nat.le_ceil _
    have hA1_pos : 0 < ∑ v ∈ A₁, w v := Finset.sum_pos (fun v _ => hw v) hA₁
    have hexp_le : Real.exp (-(∑ v ∈ A₁, w v) * (sk : ℝ) * ε) ≤ Real.exp (-β * k * ε) := by
      apply Real.exp_le_exp.mpr
      have hprod : (∑ v ∈ A₁, w v) * (c₂ / c₁ * (k : ℝ)) ≤ (∑ v ∈ A₁, w v) * (sk : ℝ) :=
        mul_le_mul_of_nonneg_left hceil_ge (le_of_lt hA1_pos)
      have hprodε := mul_le_mul_of_nonneg_right hprod (le_of_lt hε)
      dsimp only [β]; linarith
    have hfactor : Real.exp (-α * (k : ℝ) * ε) - Real.exp (-α * ((k + 1 : ℕ) : ℝ) * ε) =
        Real.exp (-α * k * ε) * (1 - Real.exp (-α * ε)) := by
      push_cast
      rw [show -α * ((k : ℝ) + 1) * ε = (-α * k * ε) + (-α * ε) by ring, Real.exp_add]; ring
    have hnn_fac : 0 ≤ 1 - Real.exp (-α * ε) := by
      have : Real.exp (-α * ε) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
      simpa using sub_nonneg.mpr this
    have hpow : Real.exp (-β * k * ε) * Real.exp (-α * k * ε) =
        (Real.exp (-(α + β) * ε)) ^ k := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    calc
      Real.exp (-(∑ v ∈ A₁, w v) * (sk : ℝ) * ε) * Real.exp (-α * k * ε) -
          Real.exp (-(∑ v ∈ A₁, w v) * (sk : ℝ) * ε) * Real.exp (-α * ((k + 1 : ℕ) : ℝ) * ε)
          = Real.exp (-(∑ v ∈ A₁, w v) * (sk : ℝ) * ε) *
              (Real.exp (-α * k * ε) * (1 - Real.exp (-α * ε))) := by rw [← hfactor]; ring
      _ ≤ Real.exp (-β * k * ε) * (Real.exp (-α * k * ε) * (1 - Real.exp (-α * ε))) :=
            mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (le_of_lt (Real.exp_pos _)) hnn_fac)
      _ = (1 - Real.exp (-α * ε)) * (Real.exp (-(α + β) * ε)) ^ k := by rw [← hpow]; ring
  have hgeom : ∑ k ∈ Finset.range M', (Real.exp (-(α + β) * ε)) ^ k ≤
      1 / (1 - Real.exp (-(α + β) * ε)) := by
    let r := Real.exp (-(α + β) * ε)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := by
      have : -(α + β) * ε < 0 := by nlinarith
      simpa [r] using Real.exp_lt_one_iff.mpr this
    have hsum := geom_sum_eq (ne_of_lt hr_lt1) M'
    have hrpow : 0 ≤ r ^ M' := pow_nonneg (le_of_lt hr_pos) M'
    have h1 : (r ^ M' - 1) / (r - 1) = (1 - r ^ M') / (1 - r) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [hsum, h1]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hnn_fac : 0 ≤ 1 - Real.exp (-α * ε) := by
    have : Real.exp (-α * ε) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    simpa using sub_nonneg.mpr this
  have hsum_k : ∑ k ∈ Finset.range M',
      ∑ ω ∈ Finset.univ.filter (fun ω : ι → Fin (M + 1) =>
        Nat.ceil ((c₂ / c₁) * k) ≤ geomClockMin A₁ ω ∧ geomClockMin A₂ ω = k),
        geomClockProb w ε M ω ≤
      (1 - Real.exp (-α * ε)) / (1 - Real.exp (-(α + β) * ε)) := by
    calc
      _ ≤ ∑ k ∈ Finset.range M', (1 - Real.exp (-α * ε)) * (Real.exp (-(α + β) * ε)) ^ k :=
        Finset.sum_le_sum hterm_k
      _ = (1 - Real.exp (-α * ε)) * ∑ k ∈ Finset.range M', (Real.exp (-(α + β) * ε)) ^ k := by
        rw [← Finset.mul_sum]
      _ ≤ (1 - Real.exp (-α * ε)) * (1 / (1 - Real.exp (-(α + β) * ε))) :=
        mul_le_mul_of_nonneg_left hgeom hnn_fac
      _ = (1 - Real.exp (-α * ε)) / (1 - Real.exp (-(α + β) * ε)) := by ring
  rw [htail_A2 M' hM'_le_M] at hEv_split
  linarith

/-! ## 3. Competitor union anticompleteness and price bound -/

/-- Competitor union anticompleteness (`WALKS.md` §2.1):
for any `i`, letting `X_i = N(i) ∩ B` and `Y_i = ⋃_{j comp i} (N(j) ∩ B)`,
we have `Disjoint X_i Y_i`, no edges between `X_i` and `Y_i`, and `g_i * max(w(Y_i) - f, 0) ≤ h`. -/
private lemma competitor_union_bound (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {B : Finset V} {m : ℝ} (hm : 0 < m) (hmB : m ≤ setWeight w B)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m) (i : V) :
    let f := setWeight w B - m
    let h := (m ^ 2 + f ^ 2) / 2 - internalEdgeWeight G w B
    let X_i := G.neighborFinset i ∩ B
    let Comp_i := Bᶜ.filter (fun j => j ≠ i ∧ 0 < excessDeg G w B m j ∧ ¬ (gammaGraph G).Adj i j)
    let Y_i := Comp_i.biUnion (fun j => G.neighborFinset j ∩ B)
    Disjoint X_i Y_i ∧
    (∀ x ∈ X_i, ∀ y ∈ Y_i, ¬ G.Adj x y) ∧
    excessDeg G w B m i * max (setWeight w Y_i - f) 0 ≤ h := by
  intro f h X_i Comp_i Y_i
  have hdisj : Disjoint X_i Y_i := by
    rw [Finset.disjoint_left]; intro x hxX hxY
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hxX
    rcases Finset.mem_biUnion.mp hxY with ⟨j, hjC, hxj⟩
    rw [Finset.mem_filter] at hjC
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hxj
    exact hjC.2.2.2 ⟨hjC.2.1.symm, Or.inl ⟨x, hxX.1, hxj.1.symm⟩⟩
  have hanti : ∀ x ∈ X_i, ∀ y ∈ Y_i, ¬ G.Adj x y := by
    intro x hxX y hyY hxy
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hxX
    rcases Finset.mem_biUnion.mp hyY with ⟨j, hjC, hyj⟩
    rw [Finset.mem_filter] at hjC
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hyj
    exact hjC.2.2.2 ⟨hjC.2.1.symm, Or.inr ⟨x, y, hxX.1, hxy, hyj.1.symm⟩⟩
  refine ⟨hdisj, hanti, ?_⟩
  let wB := restrictWeight w B
  have hwB_nn : ∀ v, 0 ≤ wB v := fun v => by
    dsimp only [wB, restrictWeight]; split_ifs; exact hw v; exact le_rfl
  have hsum_wB : ∑ v : V, wB v = setWeight w B := by
    dsimp only [wB, restrictWeight, setWeight]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcap_wB : ∀ K : Finset V, IsJointClique G K → setWeight wB K ≤ m := by
    intro K hK
    have hle : setWeight wB K ≤ setWeight w K :=
      Finset.sum_le_sum fun v _ => by
        dsimp only [wB, restrictWeight]; split_ifs; exact le_rfl; exact hw v
    exact le_trans hle (hcap K hK)
  have hlem := anticomplete_defect_lemma G hwB_nn hm (by linarith [hsum_wB]) hcap_wB hdisj hanti
  have hwB_X : setWeight wB X_i = degInto G w B i := by
    unfold setWeight degInto wB restrictWeight
    apply Finset.sum_congr rfl; intro v hv
    simp only [(Finset.mem_inter.mp hv).2, ↓reduceIte]
  have hwB_Y : setWeight wB Y_i = setWeight w Y_i := by
    unfold setWeight wB restrictWeight
    apply Finset.sum_congr rfl; intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    simp only [(Finset.mem_inter.mp hvj).2, ↓reduceIte]
  rw [hsum_wB, hwB_X, hwB_Y] at hlem
  have hgi_eq : max (degInto G w B i - (setWeight w B - m)) 0 = excessDeg G w B m i := rfl
  rw [hgi_eq] at hlem
  dsimp only [h, f, internalEdgeWeight] at hlem ⊢
  linarith

private lemma pos_nb_weight (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {B : Finset V} {m : ℝ} {i : V} (hgi : 0 < excessDeg G w B m i) :
    let Bpos := B.filter (fun v => 0 < w v)
    let A₁ : Finset {v : V // v ∈ Bpos} := Finset.univ.filter (fun v => G.Adj i v.1)
    ∑ v ∈ A₁, w v.1 = (setWeight w B - m) + excessDeg G w B m i := by
  intro Bpos A₁
  have hdeg : excessDeg G w B m i = degInto G w B i - (setWeight w B - m) := by
    unfold excessDeg at hgi ⊢
    have : 0 < degInto G w B i - (setWeight w B - m) := by
      by_contra hle; push Not at hle
      rw [max_eq_right hle] at hgi; exact lt_irrefl 0 hgi
    exact max_eq_left (le_of_lt this)
  have hsum : ∑ v ∈ A₁, w v.1 = degInto G w B i := by
    unfold degInto
    have hbi : A₁.image Subtype.val = (G.neighborFinset i ∩ B).filter (fun v => 0 < w v) := by
      ext v; simp only [A₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨x, hx⟩, hix, rfl⟩
        rw [Finset.mem_filter] at hx
        exact ⟨⟨hix, hx.1⟩, hx.2⟩
      · rintro ⟨⟨hix, hxB⟩, hxpos⟩
        exact ⟨⟨v, Finset.mem_filter.mpr ⟨hxB, hxpos⟩⟩, hix, rfl⟩
    rw [← Finset.sum_image (f := w) (g := Subtype.val) (fun a _ b _ hab => Subtype.ext hab), hbi]
    rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset i ∩ B) (fun v => 0 < w v) w]
    have h0 : ∑ v ∈ (G.neighborFinset i ∩ B).filter (fun v => ¬ 0 < w v), w v = 0 := by
      apply Finset.sum_eq_zero; intro v hv; linarith [hw v, (Finset.mem_filter.mp hv).2]
    linarith
  linarith

private lemma pos_comp_weight_le (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {B : Finset V} {m : ℝ} (hm : 0 < m) (hmB : m ≤ setWeight w B)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m)
    {i : V} (hgi : 0 < excessDeg G w B m i) :
    let f := setWeight w B - m
    let h := (m ^ 2 + f ^ 2) / 2 - internalEdgeWeight G w B
    let Bpos := B.filter (fun v => 0 < w v)
    let Comp_i := Bᶜ.filter (fun j => j ≠ i ∧ 0 < excessDeg G w B m j ∧ ¬ (gammaGraph G).Adj i j)
    let A₂ : Finset {v : V // v ∈ Bpos} :=
      Comp_i.biUnion (fun j => Finset.univ.filter (fun v => G.Adj j v.1))
    ∑ v ∈ A₂, w v.1 ≤ f + h / excessDeg G w B m i := by
  intro f h Bpos Comp_i A₂
  have hcb := competitor_union_bound G hw hm hmB hcap i
  let Y_i := Comp_i.biUnion (fun j => G.neighborFinset j ∩ B)
  have hsum_eq : ∑ v ∈ A₂, w v.1 = setWeight w Y_i := by
    unfold setWeight
    have hbi : A₂.image Subtype.val = Y_i.filter (fun v => 0 < w v) := by
      ext v; simp only [A₂, Y_i, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨j, hjC, hjx⟩, rfl⟩
        rw [Finset.mem_filter] at hx
        exact ⟨⟨j, hjC, hjx, hx.1⟩, hx.2⟩
      · rintro ⟨⟨j, hjC, hjx, hxB⟩, hxpos⟩
        exact ⟨⟨v, Finset.mem_filter.mpr ⟨hxB, hxpos⟩⟩, ⟨j, hjC, hjx⟩, rfl⟩
    rw [← Finset.sum_image (f := w) (g := Subtype.val) (fun a _ b _ hab => Subtype.ext hab), hbi]
    rw [← Finset.sum_filter_add_sum_filter_not Y_i (fun v => 0 < w v) w]
    have h0 : ∑ v ∈ Y_i.filter (fun v => ¬ 0 < w v), w v = 0 := by
      apply Finset.sum_eq_zero; intro v hv; linarith [hw v, (Finset.mem_filter.mp hv).2]
    linarith
  rw [hsum_eq]
  have hle : excessDeg G w B m i * max (setWeight w Y_i - f) 0 ≤ h := hcb.2.2
  have hdiv : max (setWeight w Y_i - f) 0 ≤ h / excessDeg G w B m i :=
    (le_div_iff₀ hgi).mpr (by linarith)
  linarith [le_max_left (setWeight w Y_i - f) 0]

/-- Finite-`M` step of the clock price bound. -/
private lemma clock_price_bound_forM (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {B : Finset V} {m : ℝ} (hm : 0 < m) (hmB : m ≤ setWeight w B)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m)
    (hh_pos : 0 < (m ^ 2 + (setWeight w B - m) ^ 2) / 2 - internalEdgeWeight G w B)
    (t : V → ℝ) (ht_pos : ∀ i ∈ Bᶜ, 0 < t i)
    (ht_prod : ∀ i ∈ Bᶜ, ∀ j ∈ Bᶜ,
      0 < excessDeg G w B m i → 0 < excessDeg G w B m j →
      i ≠ j → ¬ (gammaGraph G).Adj i j →
      ((m ^ 2 + (setWeight w B - m) ^ 2) / 2 - internalEdgeWeight G w B) / 4 ≤ t i * t j)
    (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    let f := setWeight w B - m
    let h := (m ^ 2 + f ^ 2) / 2 - internalEdgeWeight G w B
    let Bpos := B.filter (fun v => 0 < w v)
    let Fpos := Bᶜ.filter (fun i => 0 < excessDeg G w B m i)
    let Comp : V → Finset V := fun i =>
      Bᶜ.filter (fun j => j ≠ i ∧ 0 < excessDeg G w B m j ∧ ¬ (gammaGraph G).Adj i j)
    let A₁ : V → Finset {v : V // v ∈ Bpos} := fun i => Finset.univ.filter (fun v => G.Adj i v.1)
    let A₂ : V → Finset {v : V // v ∈ Bpos} := fun i => (Comp i).biUnion A₁
    let c1 : V → ℝ := fun i => t i * (f + excessDeg G w B m i) / excessDeg G w B m i
    let c2 : V → ℝ := fun i => (h + f * excessDeg G w B m i) / (4 * t i)
    minCliqueLoss G w B m ≤ ∑ i ∈ Fpos,
      if (Comp i).Nonempty then
        let α := ∑ v ∈ A₂ i, w v.1
        let β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
        let M' := min (Nat.floor (c1 i / c2 i * M)) M
        demand G w B m i * (Real.exp (-α * M' * ε) +
          (1 - Real.exp (-α * ε)) / (1 - Real.exp (-(α + β) * ε)))
      else 0 := by
  intro f h Bpos Fpos Comp A₁ A₂ c1 c2
  have hf_nn : 0 ≤ f := by dsimp only [f]; linarith
  have hh_pos' : 0 < h := hh_pos
  have hA1_ne : ∀ i ∈ Fpos, (A₁ i).Nonempty := by
    intro i hi
    have hgi : 0 < excessDeg G w B m i := (Finset.mem_filter.mp hi).2
    have hpos_sum : 0 < ∑ v ∈ A₁ i, w v.1 := by linarith [pos_nb_weight G hw hgi]
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [hemp] at hpos_sum; simp at hpos_sum
  let wSub : {v : V // v ∈ Bpos} → ℝ := fun v => w v.1
  have hwSub_pos : ∀ v : {v : V // v ∈ Bpos}, 0 < wSub v := fun v => (Finset.mem_filter.mp v.2).2
  have hP_nn : ∀ ω : {v : V // v ∈ Bpos} → Fin (M + 1), 0 ≤ geomClockProb wSub ε M ω :=
    geomClockProb_nonneg hwSub_pos hε M
  have hP_sum : ∑ ω : {v : V // v ∈ Bpos} → Fin (M + 1), geomClockProb wSub ε M ω = 1 :=
    geomClockProb_sum_one wSub ε M
  let score : V → ({v : V // v ∈ Bpos} → Fin (M + 1)) → ℝ := fun i ω =>
    c1 i * (geomClockMin (A₁ i) ω : ℝ)
  let C : ({v : V // v ∈ Bpos} → Fin (M + 1)) → Finset V := fun ω =>
    Fpos.filter (fun i => ∀ j ∈ Comp i, score i ω < score j ω)
  have hR_le_omega : ∀ ω,
      minCliqueLoss G w B m ≤
        ∑ i ∈ Fpos, if (∃ j ∈ Comp i, score j ω ≤ score i ω) then demand G w B m i else 0 := by
    intro ω
    have hCsub : C ω ⊆ Bᶜ := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hCclq : (gammaGraph G).IsClique (C ω : Set V) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_filter] at hi hj
      by_contra hnot
      have hjCi : j ∈ Comp i := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj.1).1, hij.symm, (Finset.mem_filter.mp hj.1).2, hnot⟩
      have hiCj : i ∈ Comp j := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi.1).1, hij, (Finset.mem_filter.mp hi.1).2, fun hadj => hnot hadj.symm⟩
      linarith [hi.2 j hjCi, hj.2 i hiCj]
    have hle := minCliqueLoss_le G w B m hCsub hCclq
    have hsum_eq : ∑ i ∈ Bᶜ \ C ω, demand G w B m i =
        ∑ i ∈ Fpos, if (∃ j ∈ Comp i, score j ω ≤ score i ω) then demand G w B m i else 0 := by
      rw [← Finset.sum_filter]
      have hzero : ∀ i ∈ Bᶜ \ C ω, i ∉ Fpos → demand G w B m i = 0 := by
        intro i hi hnotF
        have hiBc : i ∈ Bᶜ := (Finset.mem_sdiff.mp hi).1
        have hng : ¬ 0 < excessDeg G w B m i := fun hg => hnotF (Finset.mem_filter.mpr ⟨hiBc, hg⟩)
        have hg0 : excessDeg G w B m i = 0 := le_antisymm (not_lt.mp hng) (le_max_right _ _)
        simp [demand, hg0]
      rw [← Finset.sum_filter_add_sum_filter_not (Bᶜ \ C ω) (fun i => i ∈ Fpos)]
      have h0 : ∑ i ∈ (Bᶜ \ C ω).filter (fun i => i ∉ Fpos), demand G w B m i = 0 :=
        Finset.sum_eq_zero fun i hi => hzero i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
      rw [h0, add_zero]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, C]
      constructor
      · rintro ⟨⟨_, hnotC⟩, hiF⟩
        refine ⟨hiF, ?_⟩; by_contra hall; push Not at hall; exact hnotC ⟨hiF, hall⟩
      · rintro ⟨hiF, ⟨j, hjC, hsc⟩⟩
        exact ⟨⟨(Finset.mem_filter.mp hiF).1, fun h => by linarith [h.2 j hjC]⟩, hiF⟩
    linarith
  have havg : minCliqueLoss G w B m ≤
      ∑ i ∈ Fpos, demand G w B m i *
        ∑ ω ∈ Finset.univ.filter (fun ω => ∃ j ∈ Comp i, score j ω ≤ score i ω),
          geomClockProb wSub ε M ω := by
    have h1 : minCliqueLoss G w B m = ∑ ω, geomClockProb wSub ε M ω * minCliqueLoss G w B m := by
      rw [← Finset.sum_mul, hP_sum, one_mul]
    rw [h1]
    calc
      ∑ ω, geomClockProb wSub ε M ω * minCliqueLoss G w B m
          ≤ ∑ ω, geomClockProb wSub ε M ω * ∑ i ∈ Fpos,
              if (∃ j ∈ Comp i, score j ω ≤ score i ω) then demand G w B m i else 0 :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hR_le_omega ω) (hP_nn ω)
      _ = ∑ i ∈ Fpos, demand G w B m i *
            ∑ ω ∈ Finset.univ.filter (fun ω => ∃ j ∈ Comp i, score j ω ≤ score i ω),
              geomClockProb wSub ε M ω := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
  refine le_trans havg (Finset.sum_le_sum fun i hi => ?_)
  have hiF : i ∈ Bᶜ := (Finset.mem_filter.mp hi).1
  have hgi : 0 < excessDeg G w B m i := (Finset.mem_filter.mp hi).2
  have hp_nn : 0 ≤ demand G w B m i := mul_nonneg (hw i) (le_of_lt hgi)
  by_cases hCne : (Comp i).Nonempty
  · simp only [hCne, ↓reduceIte]
    apply mul_le_mul_of_nonneg_left _ hp_nn
    have hc1_pos : 0 < c1 i := div_pos (mul_pos (ht_pos i hiF) (by linarith)) hgi
    have hc2_pos : 0 < c2 i := div_pos (by nlinarith) (by linarith [ht_pos i hiF])
    have hsub_ev : Finset.univ.filter (fun ω => ∃ j ∈ Comp i, score j ω ≤ score i ω) ⊆
        Finset.univ.filter (fun ω => c2 i * (geomClockMin (A₂ i) ω : ℝ) ≤
          c1 i * (geomClockMin (A₁ i) ω : ℝ)) := by
      intro ω hω; rw [Finset.mem_filter] at hω ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨j, hjC, hsc⟩ := hω.2
      have hjCm := Finset.mem_filter.mp hjC
      have hjF : j ∈ Fpos := Finset.mem_filter.mpr ⟨hjCm.1, hjCm.2.2.1⟩
      have hgj : 0 < excessDeg G w B m j := hjCm.2.2.1
      have hgj_le : excessDeg G w B m j ≤ h / excessDeg G w B m i := by
        have hA2 : ∑ v ∈ A₂ i, w v.1 ≤ f + h / excessDeg G w B m i :=
          pos_comp_weight_le G hw hm hmB hcap hgi
        have hA1j : ∑ v ∈ A₁ j, w v.1 = f + excessDeg G w B m j := pos_nb_weight G hw hgj
        have hsubA : A₁ j ⊆ A₂ i := Finset.subset_biUnion_of_mem A₁ hjC
        have hsum_le : ∑ v ∈ A₁ j, w v.1 ≤ ∑ v ∈ A₂ i, w v.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubA (fun v _ _ => le_of_lt (Finset.mem_filter.mp v.2).2)
        linarith
      have htprod : h / 4 ≤ t i * t j := ht_prod i hiF j hjCm.1 hgi hgj hjCm.2.1.symm hjCm.2.2.2
      have hti : 0 < t i := ht_pos i hiF
      have htj : 0 < t j := ht_pos j hjCm.1
      have hc2_le_c1j : c2 i ≤ c1 j := by
        dsimp only [c2, c1]
        have h1 : h / (4 * t i) ≤ t j := (div_le_iff₀ (by positivity)).mpr (by linarith)
        have h2 : f * excessDeg G w B m i / h ≤ f / excessDeg G w B m j := by
          rw [div_le_div_iff₀ hh_pos' hgj]
          have hprod_le : excessDeg G w B m j * excessDeg G w B m i ≤ h := (le_div_iff₀ hgi).mp hgj_le
          nlinarith
        have hh_ne : h ≠ 0 := ne_of_gt hh_pos'
        have h3 : (h + f * excessDeg G w B m i) / (4 * t i) =
            (h / (4 * t i)) * (1 + f * excessDeg G w B m i / h) := by field_simp
        have h4 : t j * (f + excessDeg G w B m j) / excessDeg G w B m j =
            t j * (1 + f / excessDeg G w B m j) := by field_simp; ring
        rw [h3, h4]
        exact mul_le_mul h1 (by linarith) (by positivity) (le_of_lt htj)
      have hA1j_ne : (A₁ j).Nonempty := hA1_ne j hjF
      have hA2_ne : (A₂ i).Nonempty := hA1j_ne.mono (Finset.subset_biUnion_of_mem A₁ hjC)
      have hmin_le : geomClockMin (A₂ i) ω ≤ geomClockMin (A₁ j) ω := by
        simp only [geomClockMin, hA2_ne, hA1j_ne, ↓reduceDIte]
        rw [Finset.le_inf'_iff]
        intro v hv
        exact Finset.inf'_le (fun u : {v : V // v ∈ Bpos} => (ω u).val)
          (Finset.subset_biUnion_of_mem A₁ hjC hv)
      have hmin_leR : (geomClockMin (A₂ i) ω : ℝ) ≤ (geomClockMin (A₁ j) ω : ℝ) :=
        Nat.cast_le.mpr hmin_le
      calc
        c2 i * (geomClockMin (A₂ i) ω : ℝ) ≤ c2 i * (geomClockMin (A₁ j) ω : ℝ) :=
          mul_le_mul_of_nonneg_left hmin_leR (le_of_lt hc2_pos)
        _ ≤ c1 j * (geomClockMin (A₁ j) ω : ℝ) :=
          mul_le_mul_of_nonneg_right hc2_le_c1j (Nat.cast_nonneg _)
        _ = score j ω := rfl
        _ ≤ score i ω := hsc
    have hdisj_A : Disjoint (A₁ i) (A₂ i) := by
      have hcb := (competitor_union_bound G hw hm hmB hcap i).1
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rw [Finset.mem_filter] at hv1
      rcases Finset.mem_biUnion.mp hv2 with ⟨j, hjC, hvj⟩
      rw [Finset.mem_filter] at hvj
      have hvB : v.1 ∈ B := (Finset.mem_filter.mp v.2).1
      exact Finset.disjoint_left.mp hcb
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset i v.1).mpr hv1.2, hvB⟩)
        (Finset.mem_biUnion.mpr ⟨j, hjC, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset j v.1).mpr hvj.2, hvB⟩⟩)
    obtain ⟨j₀, hj₀C⟩ := hCne
    have hj₀F : j₀ ∈ Fpos := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hj₀C).1, (Finset.mem_filter.mp hj₀C).2.2.1⟩
    have hA2_ne : (A₂ i).Nonempty := (hA1_ne j₀ hj₀F).mono (Finset.subset_biUnion_of_mem A₁ hj₀C)
    have hrace := discrete_clock_race_bound wSub hwSub_pos ε hε M (A₁ i) (A₂ i) hdisj_A
      (hA1_ne i hi) hA2_ne (c1 i) (c2 i) hc1_pos hc2_pos
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_ev (fun ω _ _ => hP_nn ω)) hrace
  · simp only [hCne, ↓reduceIte]
    have hemp : Finset.univ.filter (fun ω : {v : V // v ∈ Bpos} → Fin (M + 1) =>
        ∃ j ∈ Comp i, score j ω ≤ score i ω) = ∅ := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨j, hj, _⟩; exact hCne ⟨j, hj⟩
    rw [hemp, Finset.sum_empty, mul_zero]

/-- `M → ∞` step of the clock price bound for fixed `ε > 0`. -/
private lemma clock_price_bound_eps (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {B : Finset V} {m : ℝ} (hm : 0 < m) (hmB : m ≤ setWeight w B)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m)
    (hh_pos : 0 < (m ^ 2 + (setWeight w B - m) ^ 2) / 2 - internalEdgeWeight G w B)
    (t : V → ℝ) (ht_pos : ∀ i ∈ Bᶜ, 0 < t i)
    (ht_prod : ∀ i ∈ Bᶜ, ∀ j ∈ Bᶜ,
      0 < excessDeg G w B m i → 0 < excessDeg G w B m j →
      i ≠ j → ¬ (gammaGraph G).Adj i j →
      ((m ^ 2 + (setWeight w B - m) ^ 2) / 2 - internalEdgeWeight G w B) / 4 ≤ t i * t j)
    (ε : ℝ) (hε : 0 < ε) :
    let f := setWeight w B - m
    let h := (m ^ 2 + f ^ 2) / 2 - internalEdgeWeight G w B
    let Bpos := B.filter (fun v => 0 < w v)
    let Fpos := Bᶜ.filter (fun i => 0 < excessDeg G w B m i)
    let Comp : V → Finset V := fun i =>
      Bᶜ.filter (fun j => j ≠ i ∧ 0 < excessDeg G w B m j ∧ ¬ (gammaGraph G).Adj i j)
    let A₁ : V → Finset {v : V // v ∈ Bpos} := fun i => Finset.univ.filter (fun v => G.Adj i v.1)
    let A₂ : V → Finset {v : V // v ∈ Bpos} := fun i => (Comp i).biUnion A₁
    let c1 : V → ℝ := fun i => t i * (f + excessDeg G w B m i) / excessDeg G w B m i
    let c2 : V → ℝ := fun i => (h + f * excessDeg G w B m i) / (4 * t i)
    minCliqueLoss G w B m ≤ ∑ i ∈ Fpos,
      if (Comp i).Nonempty then
        let α := ∑ v ∈ A₂ i, w v.1
        let β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
        demand G w B m i * ((1 - Real.exp (-α * ε)) / (1 - Real.exp (-(α + β) * ε)))
      else 0 := by
  intro f h Bpos Fpos Comp A₁ A₂ c1 c2
  have hf_nn : 0 ≤ f := by dsimp only [f]; linarith
  have hh_pos' : 0 < h := hh_pos
  have hA1_ne : ∀ i ∈ Fpos, (A₁ i).Nonempty := by
    intro i hi
    have hgi : 0 < excessDeg G w B m i := (Finset.mem_filter.mp hi).2
    have hpos_sum : 0 < ∑ v ∈ A₁ i, w v.1 := by linarith [pos_nb_weight G hw hgi]
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [hemp] at hpos_sum; simp at hpos_sum
  have hforM := fun M => clock_price_bound_forM G hw hm hmB hcap hh_pos t ht_pos ht_prod ε hε M
  have htend : Filter.Tendsto (fun M : ℕ => ∑ i ∈ Fpos,
      if (Comp i).Nonempty then
        let α := ∑ v ∈ A₂ i, w v.1
        let β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
        let M' := min (Nat.floor (c1 i / c2 i * M)) M
        demand G w B m i * (Real.exp (-α * M' * ε) +
          (1 - Real.exp (-α * ε)) / (1 - Real.exp (-(α + β) * ε)))
      else 0)
      Filter.atTop
      (nhds (∑ i ∈ Fpos,
        if (Comp i).Nonempty then
          let α := ∑ v ∈ A₂ i, w v.1
          let β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
          demand G w B m i * ((1 - Real.exp (-α * ε)) / (1 - Real.exp (-(α + β) * ε)))
        else 0)) := by
    apply tendsto_finsetSum Fpos; intro i hi
    by_cases hCne : (Comp i).Nonempty
    · simp only [hCne, ↓reduceIte]
      have hgi : 0 < excessDeg G w B m i := (Finset.mem_filter.mp hi).2
      have hiF : i ∈ Bᶜ := (Finset.mem_filter.mp hi).1
      obtain ⟨j₀, hj₀C⟩ := hCne
      have hj₀F : j₀ ∈ Fpos := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj₀C).1, (Finset.mem_filter.mp hj₀C).2.2.1⟩
      have hA2_ne : (A₂ i).Nonempty := (hA1_ne j₀ hj₀F).mono (Finset.subset_biUnion_of_mem A₁ hj₀C)
      have hα_pos : 0 < ∑ v ∈ A₂ i, w v.1 :=
        Finset.sum_pos (fun v _ => (Finset.mem_filter.mp v.2).2) hA2_ne
      have hc1_pos : 0 < c1 i := div_pos (mul_pos (ht_pos i hiF) (by linarith)) hgi
      have hc2_pos : 0 < c2 i := div_pos (by nlinarith) (by linarith [ht_pos i hiF])
      have hM'_top : Filter.Tendsto (fun M : ℕ => ((min (Nat.floor (c1 i / c2 i * M)) M : ℕ) : ℝ))
          Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]; intro b
        refine ⟨max (Nat.ceil b) (Nat.ceil ((max b 0 + 1) * (c2 i / c1 i))), fun M hM => ?_⟩
        have h1 : b ≤ (M : ℝ) := le_trans (Nat.le_ceil b)
          (Nat.cast_le.mpr (le_trans (le_max_left _ _) hM))
        have h2 : b ≤ (Nat.floor (c1 i / c2 i * M) : ℝ) := by
          have hM2 : (max b 0 + 1) * (c2 i / c1 i) ≤ (M : ℝ) :=
            le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hM))
          have h3 : max b 0 + 1 ≤ c1 i / c2 i * (M : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hM2 (le_of_lt (div_pos hc1_pos hc2_pos))
            have heq : c1 i / c2 i * ((max b 0 + 1) * (c2 i / c1 i)) = max b 0 + 1 := by field_simp
            linarith
          have hlt := Nat.lt_floor_add_one (c1 i / c2 i * (M : ℝ))
          linarith [le_max_left b 0]
        rw [Nat.cast_min]; exact le_min h2 h1
      have hexp_zero : Filter.Tendsto
          (fun M : ℕ => Real.exp (-(∑ v ∈ A₂ i, w v.1) *
            ((min (Nat.floor (c1 i / c2 i * M)) M : ℕ) : ℝ) * ε))
          Filter.atTop (nhds 0) := by
        have hmul : Filter.Tendsto
            (fun M : ℕ => -(∑ v ∈ A₂ i, w v.1) *
              ((min (Nat.floor (c1 i / c2 i * M)) M : ℕ) : ℝ) * ε)
            Filter.atTop Filter.atBot := by
          have hneg : Filter.Tendsto
              (fun x : ℝ => -((∑ v ∈ A₂ i, w v.1) * ε) * x)
              Filter.atTop Filter.atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith) Filter.tendsto_id
          exact (hneg.comp hM'_top).congr (fun M => by simp only [Function.comp_apply]; ring)
        exact Real.tendsto_exp_atBot.comp hmul
      simpa using (hexp_zero.add tendsto_const_nhds).const_mul (demand G w B m i)
    · simp only [hCne, ↓reduceIte]; exact tendsto_const_nhds
  exact ge_of_tendsto' htend hforM

/-- Price bound (`WALKS.md` §2.1): if `h > 0` and positive prices `t_i` satisfy `t_i * t_j ≥ h / 4`
on every competing pair in `Bᶜ`, then `minCliqueLoss G w B m ≤ ∑ i ∈ Bᶜ, w i * t i`. -/
theorem clock_price_bound (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {B : Finset V} {m : ℝ} (hm : 0 < m) (hmB : m ≤ setWeight w B)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m)
    (hh_pos : 0 < (m ^ 2 + (setWeight w B - m) ^ 2) / 2 - internalEdgeWeight G w B)
    (t : V → ℝ) (ht_pos : ∀ i ∈ Bᶜ, 0 < t i)
    (ht_prod : ∀ i ∈ Bᶜ, ∀ j ∈ Bᶜ,
      0 < excessDeg G w B m i → 0 < excessDeg G w B m j →
      i ≠ j → ¬ (gammaGraph G).Adj i j →
      ((m ^ 2 + (setWeight w B - m) ^ 2) / 2 - internalEdgeWeight G w B) / 4 ≤ t i * t j) :
    minCliqueLoss G w B m ≤ ∑ i ∈ Bᶜ, w i * t i := by
  let f := setWeight w B - m
  let h := (m ^ 2 + f ^ 2) / 2 - internalEdgeWeight G w B
  have hf_nn : 0 ≤ f := by dsimp only [f]; linarith
  have hh_pos' : 0 < h := hh_pos
  let Bpos : Finset V := B.filter (fun v => 0 < w v)
  let Fpos : Finset V := Bᶜ.filter (fun i => 0 < excessDeg G w B m i)
  let Comp : V → Finset V := fun i =>
    Bᶜ.filter (fun j => j ≠ i ∧ 0 < excessDeg G w B m j ∧ ¬ (gammaGraph G).Adj i j)
  let A₁ : V → Finset {v : V // v ∈ Bpos} := fun i => Finset.univ.filter (fun v => G.Adj i v.1)
  let A₂ : V → Finset {v : V // v ∈ Bpos} := fun i => (Comp i).biUnion A₁
  let c1 : V → ℝ := fun i => t i * (f + excessDeg G w B m i) / excessDeg G w B m i
  let c2 : V → ℝ := fun i => (h + f * excessDeg G w B m i) / (4 * t i)
  have hA1_ne : ∀ i ∈ Fpos, (A₁ i).Nonempty := by
    intro i hi
    have hgi : 0 < excessDeg G w B m i := (Finset.mem_filter.mp hi).2
    have hpos_sum : 0 < ∑ v ∈ A₁ i, w v.1 := by linarith [pos_nb_weight G hw hgi]
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [hemp] at hpos_sum; simp at hpos_sum
  have hlim_eps : Filter.Tendsto
      (fun ε : ℝ => ∑ i ∈ Fpos,
        if (Comp i).Nonempty then
          let α := ∑ v ∈ A₂ i, w v.1
          let β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
          demand G w B m i * ((1 - Real.exp (-α * ε)) / (1 - Real.exp (-(α + β) * ε)))
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i ∈ Fpos,
        if (Comp i).Nonempty then
          let α := ∑ v ∈ A₂ i, w v.1
          let β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
          demand G w B m i * (α / (α + β))
        else 0)) := by
    apply tendsto_finsetSum Fpos; intro i hi
    by_cases hCne : (Comp i).Nonempty
    · simp only [hCne, ↓reduceIte]
      have hgi : 0 < excessDeg G w B m i := (Finset.mem_filter.mp hi).2
      have hiF : i ∈ Bᶜ := (Finset.mem_filter.mp hi).1
      obtain ⟨j₀, hj₀C⟩ := hCne
      have hj₀F : j₀ ∈ Fpos := Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hj₀C).1, (Finset.mem_filter.mp hj₀C).2.2.1⟩
      have hA2_ne : (A₂ i).Nonempty := (hA1_ne j₀ hj₀F).mono (Finset.subset_biUnion_of_mem A₁ hj₀C)
      have hα_pos : 0 < ∑ v ∈ A₂ i, w v.1 :=
        Finset.sum_pos (fun v _ => (Finset.mem_filter.mp v.2).2) hA2_ne
      have hA1_pos : 0 < ∑ v ∈ A₁ i, w v.1 :=
        Finset.sum_pos (fun v _ => (Finset.mem_filter.mp v.2).2) (hA1_ne i hi)
      have hc1_pos : 0 < c1 i := div_pos (mul_pos (ht_pos i hiF) (by linarith)) hgi
      have hc2_pos : 0 < c2 i := div_pos (by nlinarith) (by linarith [ht_pos i hiF])
      have hβ_pos : 0 < (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i) := mul_pos hA1_pos (div_pos hc2_pos hc1_pos)
      exact (tendsto_exp_ratio hα_pos hβ_pos).const_mul (demand G w B m i)
    · simp only [hCne, ↓reduceIte]; exact tendsto_const_nhds
  have hlimit_le : minCliqueLoss G w B m ≤ ∑ i ∈ Fpos,
      if (Comp i).Nonempty then
        let α := ∑ v ∈ A₂ i, w v.1
        let β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
        demand G w B m i * (α / (α + β))
      else 0 := by
    apply ge_of_tendsto hlim_eps
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact clock_price_bound_eps G hw hm hmB hcap hh_pos t ht_pos ht_prod ε hε
  have hterm_le : ∀ i ∈ Fpos,
      (if (Comp i).Nonempty then
        let α := ∑ v ∈ A₂ i, w v.1
        let β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
        demand G w B m i * (α / (α + β))
      else 0) ≤ w i * t i := by
    intro i hi
    have hiF : i ∈ Bᶜ := (Finset.mem_filter.mp hi).1
    have hgi : 0 < excessDeg G w B m i := (Finset.mem_filter.mp hi).2
    have hti : 0 < t i := ht_pos i hiF
    by_cases hCne : (Comp i).Nonempty
    · simp only [hCne, ↓reduceIte]
      set α := ∑ v ∈ A₂ i, w v.1
      set β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
      have hα_nn : 0 ≤ α := Finset.sum_nonneg fun v _ => hw v.1
      have hc1_pos : 0 < c1 i := div_pos (mul_pos hti (by linarith)) hgi
      have hc2_pos : 0 < c2 i := div_pos (by nlinarith) (by linarith)
      have hA1_eq : ∑ v ∈ A₁ i, w v.1 = f + excessDeg G w B m i := pos_nb_weight G hw hgi
      have hA2_le : α ≤ f + h / excessDeg G w B m i := pos_comp_weight_le G hw hm hmB hcap hgi
      have hβ_val : β = (excessDeg G w B m i / t i) * c2 i := by
        dsimp only [β, c1]; rw [hA1_eq]
        have hfgi : f + excessDeg G w B m i ≠ 0 := ne_of_gt (by linarith)
        field_simp
      have hα_div : α / c2 i ≤ 4 * t i / excessDeg G w B m i := by
        rw [div_le_iff₀ hc2_pos]; dsimp only [c2]
        have h1 : 4 * t i / excessDeg G w B m i * ((h + f * excessDeg G w B m i) / (4 * t i)) =
            f + h / excessDeg G w B m i := by field_simp; ring
        linarith
      have hα_le : α ≤ (4 * t i / excessDeg G w B m i) * c2 i := (div_le_iff₀ hc2_pos).mp hα_div
      have hβ_pos : 0 < β := by rw [hβ_val]; positivity
      have hratio : α / (α + β) ≤ 4 * t i ^ 2 / (excessDeg G w B m i ^ 2 + 4 * t i ^ 2) := by
        have hden1 : 0 < α + β := by linarith
        have hden2 : 0 < excessDeg G w B m i ^ 2 + 4 * t i ^ 2 := by positivity
        rw [div_le_div_iff₀ hden1 hden2]
        have h1 : α * excessDeg G w B m i ^ 2 ≤ 4 * t i ^ 2 * β := by
          rw [hβ_val]
          have h2 := mul_le_mul_of_nonneg_right hα_le (sq_nonneg (excessDeg G w B m i))
          have heq : (4 * t i / excessDeg G w B m i) * c2 i * excessDeg G w B m i ^ 2 =
              4 * t i ^ 2 * ((excessDeg G w B m i / t i) * c2 i) := by field_simp
          linarith
        nlinarith
      have hamgm : excessDeg G w B m i * (4 * t i ^ 2 / (excessDeg G w B m i ^ 2 + 4 * t i ^ 2)) ≤ t i := by
        have hden : 0 < excessDeg G w B m i ^ 2 + 4 * t i ^ 2 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith [sq_nonneg (excessDeg G w B m i - 2 * t i)]
      unfold demand
      calc
        w i * excessDeg G w B m i * (α / (α + β))
            = w i * (excessDeg G w B m i * (α / (α + β))) := by ring
        _ ≤ w i * (excessDeg G w B m i * (4 * t i ^ 2 / (excessDeg G w B m i ^ 2 + 4 * t i ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (le_of_lt hgi)) (hw i)
        _ ≤ w i * t i := mul_le_mul_of_nonneg_left hamgm (hw i)
    · simp only [hCne, ↓reduceIte]
      exact mul_nonneg (hw i) (le_of_lt hti)
  calc
    minCliqueLoss G w B m
        ≤ ∑ i ∈ Fpos, (if (Comp i).Nonempty then
            let α := ∑ v ∈ A₂ i, w v.1
            let β := (∑ v ∈ A₁ i, w v.1) * (c2 i / c1 i)
            demand G w B m i * (α / (α + β)) else 0) := hlimit_le
    _ ≤ ∑ i ∈ Fpos, w i * t i := Finset.sum_le_sum hterm_le
    _ ≤ ∑ i ∈ Bᶜ, w i * t i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => mul_nonneg (hw i) (le_of_lt (ht_pos i hi)))

/-- **Section 2.1 Clock Bound (`WALKS.md` §2.1)**:
`0 ≤ h`, `4 R² ≤ h u²`, and `R² ≤ h b` (equivalently `R ≤ √h * min (u / 2) (√b)`). -/
theorem clock_bounds (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {B : Finset V} {m : ℝ} (hm : 0 < m) (hmB : m ≤ setWeight w B)
    (hcap : ∀ K : Finset V, IsJointClique G K → setWeight w K ≤ m) :
    let f := setWeight w B - m
    let u := setWeight w Bᶜ
    let h := (m ^ 2 + f ^ 2) / 2 - internalEdgeWeight G w B
    let b := u ^ 2 / 2 - internalEdgeWeight G w Bᶜ
    let R := minCliqueLoss G w B m
    0 ≤ h ∧ 4 * R ^ 2 ≤ h * u ^ 2 ∧ R ^ 2 ≤ h * b := by
  intro f u h b R
  have hh_nn : 0 ≤ h := by
    let wB := restrictWeight w B
    have hwB : ∀ i, 0 ≤ wB i := fun i => by dsimp only [wB, restrictWeight]; split_ifs; exact hw i; exact le_rfl
    have hsumB : ∑ i : V, wB i = setWeight w B := by
      dsimp only [wB, restrictWeight, setWeight]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcapB : ∀ K, IsJointClique G K → setWeight wB K ≤ m := fun K hK =>
      le_trans (Finset.sum_le_sum fun i _ => by dsimp only [wB, restrictWeight]; split_ifs; exact le_rfl; exact hw i)
        (hcap K hK)
    have hbound := joint_clique_edge_bound G hwB hm (by linarith [hsumB]) hcapB
    rw [hsumB] at hbound; dsimp only [h, f, internalEdgeWeight]; linarith
  have hb_nn : 0 ≤ b := by
    let wF := restrictWeight w Bᶜ
    have hwF : ∀ i, 0 ≤ wF i := fun i => by dsimp only [wF, restrictWeight]; split_ifs; exact hw i; exact le_rfl
    have hsumF : ∑ i : V, wF i = u := by
      dsimp only [wF, restrictWeight, u, setWeight]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2Q := two_mul_edgeWeight_le G hwF
    have hsq_nn : 0 ≤ ∑ i : V, (wF i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hsumF] at h2Q
    dsimp only [b, internalEdgeWeight]; linarith
  have hR_nn : 0 ≤ R := minCliqueLoss_nonneg G hw B m
  have hu_nn : 0 ≤ u := Finset.sum_nonneg fun i _ => hw i
  rcases eq_or_lt_of_le hh_nn with hh0 | hh_pos
  · have hR0 : R = 0 := by
      let Fpos := Bᶜ.filter (fun i => 0 < excessDeg G w B m i)
      have hclq : (gammaGraph G).IsClique (Fpos : Set V) := by
        intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_filter] at hi hj
        by_contra hnot
        have hcb := competitor_union_bound G hw hm hmB hcap i
        let Ci := Bᶜ.filter (fun k => k ≠ i ∧ 0 < excessDeg G w B m k ∧ ¬ (gammaGraph G).Adj i k)
        have hjComp : j ∈ Ci := Finset.mem_filter.mpr ⟨hj.1, hij.symm, hj.2, hnot⟩
        have hsub : G.neighborFinset j ∩ B ⊆ Ci.biUnion (fun k => G.neighborFinset k ∩ B) :=
          Finset.subset_biUnion_of_mem (fun k => G.neighborFinset k ∩ B) hjComp
        have hwle : degInto G w B j ≤ setWeight w (Ci.biUnion (fun k => G.neighborFinset k ∩ B)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)
        have hgj_pos : 0 < degInto G w B j - f := by
          have := hj.2; unfold excessDeg at this
          by_contra hle; push Not at hle; rw [max_eq_right hle] at this; exact lt_irrefl 0 this
        have hYpos : 0 < max (setWeight w (Ci.biUnion (fun k => G.neighborFinset k ∩ B)) - f) 0 :=
          lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hprod_pos : 0 < excessDeg G w B m i *
            max (setWeight w (Ci.biUnion (fun k => G.neighborFinset k ∩ B)) - f) 0 :=
          mul_pos hi.2 hYpos
        have hle_h : excessDeg G w B m i *
            max (setWeight w (Ci.biUnion (fun k => G.neighborFinset k ∩ B)) - f) 0 ≤ h := hcb.2.2
        linarith
      have hle := minCliqueLoss_le G w B m (Finset.filter_subset _ _) hclq
      have hsum0 : ∑ i ∈ Bᶜ \ Fpos, demand G w B m i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        rw [Finset.mem_sdiff] at hi
        have hng : ¬ 0 < excessDeg G w B m i := fun hg => hi.2 (Finset.mem_filter.mpr ⟨hi.1, hg⟩)
        have hg0 : excessDeg G w B m i = 0 := le_antisymm (not_lt.mp hng) (le_max_right _ _)
        simp [demand, hg0]
      linarith
    refine ⟨le_of_eq hh0, ?_, ?_⟩ <;> rw [hR0] <;> nlinarith
  · have hR1 : R ≤ Real.sqrt h / 2 * u := by
      have hcp := clock_price_bound G hw hm hmB hcap hh_pos (fun _ => Real.sqrt h / 2)
        (fun _ _ => by positivity)
        (fun _ _ _ _ _ _ _ _ => by
          have : Real.sqrt h / 2 * (Real.sqrt h / 2) = Real.sqrt h ^ 2 / 4 := by ring
          rw [this, Real.sq_sqrt (le_of_lt hh_pos)])
      have hsum : ∑ i ∈ Bᶜ, w i * (Real.sqrt h / 2) = Real.sqrt h / 2 * u := by
        rw [← Finset.sum_mul]; dsimp only [u, setWeight]; ring
      linarith
    have h4R2 : 4 * R ^ 2 ≤ h * u ^ 2 := by
      have hsq : R ^ 2 ≤ (Real.sqrt h / 2 * u) ^ 2 := pow_le_pow_left₀ hR_nn hR1 2
      have heq : (Real.sqrt h / 2 * u) ^ 2 = h * u ^ 2 / 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hh_pos)]; ring
      linarith
    have hR2 : R ^ 2 ≤ h * b := by
      by_cases hbu : u ^ 2 / 4 ≤ b
      · nlinarith
      · push Not at hbu
        let wF := restrictWeight w Bᶜ
        have hwF : ∀ i, 0 ≤ wF i := fun i => by dsimp only [wF, restrictWeight]; split_ifs; exact hw i; exact le_rfl
        have hsumF : ∑ i : V, wF i = u := by
          dsimp only [wF, restrictWeight, u, setWeight]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hQF_gt : (∑ i : V, wF i) ^ 2 / 4 < edgeWeight G wF := by
          rw [hsumF]; dsimp only [b, internalEdgeWeight] at hbu; linarith
        have hQF_gt_u : u ^ 2 / 4 < edgeWeight G wF := by rwa [hsumF] at hQF_gt
        obtain ⟨K, hKjc, hKmass⟩ := exists_large_joint_clique G hwF hQF_gt
        rw [hsumF] at hKmass
        let C : Finset V := K ∩ Bᶜ
        have hC_sub : C ⊆ Bᶜ := Finset.inter_subset_right
        have hC_clq : (gammaGraph G).IsClique (C : Set V) := by
          intro i hi j hj hij
          rw [Finset.mem_coe, Finset.mem_inter] at hi hj
          exact ⟨hij, Or.inl (hKjc i hi.1 j hj.1).1⟩
        have hC_mass : setWeight w C = setWeight wF K := by
          unfold setWeight wF restrictWeight
          rw [← Finset.sum_filter]
          rfl
        have hu_pos : 0 < u := by
          by_contra hle; push Not at hle
          have hu0 : u = 0 := le_antisymm hle hu_nn
          rw [hu0] at hbu; norm_num at hbu; linarith
        let p : ℝ := setWeight w C / u
        have hp_ge : 1 / 2 ≤ p := by
          dsimp only [p]; rw [le_div_iff₀ hu_pos]
          have := Real.sqrt_nonneg (edgeWeight G wF - u ^ 2 / 4)
          linarith
        have hp_le1 : p ≤ 1 := by
          dsimp only [p]; rw [div_le_one hu_pos]
          exact Finset.sum_le_sum_of_subset_of_nonneg hC_sub (fun i _ _ => hw i)
        rcases eq_or_lt_of_le hp_le1 with hp1 | hp_lt1
        · have hwC : setWeight w C = u := by
            dsimp only [p] at hp1; exact (div_eq_one_iff_eq (ne_of_gt hu_pos)).mp hp1
          have hsum_diff : ∑ i ∈ Bᶜ \ C, w i = 0 := by
            have := Finset.sum_sdiff hC_sub (f := w)
            dsimp only [setWeight, u] at hwC; linarith
          have hR0 : R = 0 := by
            have hle := minCliqueLoss_le G w B m hC_sub hC_clq
            have h0 : ∑ i ∈ Bᶜ \ C, demand G w B m i = 0 := by
              apply Finset.sum_eq_zero; intro i hi
              have hwi0 : w i = 0 := le_antisymm
                (by linarith [Finset.single_le_sum (fun j _ => hw j) hi]) (hw i)
              simp [demand, hwi0]
            linarith
          rw [hR0]; nlinarith
        · have hp_pos : 0 < p := by linarith
          have h1mp_pos : 0 < 1 - p := by linarith
          let tC : ℝ := Real.sqrt h / 2 * Real.sqrt ((1 - p) / p)
          let tO : ℝ := Real.sqrt h / 2 * Real.sqrt (p / (1 - p))
          let t : V → ℝ := fun i => if i ∈ C then tC else tO
          have hcp := clock_price_bound G hw hm hmB hcap hh_pos t
            (fun i _ => by dsimp only [t, tC, tO]; split_ifs <;> positivity)
            (fun i _ j _ _ _ hij hnot => by
              change h / 4 ≤ t i * t j
              dsimp only [t, tC, tO]
              by_cases hiC : i ∈ C <;> by_cases hjC : j ∈ C
              · exact absurd (hC_clq hiC hjC hij) hnot
              · simp only [hiC, hjC, ↓reduceIte]
                have hprod : Real.sqrt ((1 - p) / p) * Real.sqrt (p / (1 - p)) = 1 := by
                  rw [← Real.sqrt_mul (by positivity)]
                  have : (1 - p) / p * (p / (1 - p)) = 1 := by field_simp
                  rw [this, Real.sqrt_one]
                have h1 : Real.sqrt h / 2 * Real.sqrt ((1 - p) / p) *
                    (Real.sqrt h / 2 * Real.sqrt (p / (1 - p))) =
                    Real.sqrt h ^ 2 / 4 * (Real.sqrt ((1 - p) / p) * Real.sqrt (p / (1 - p))) := by ring
                rw [h1, hprod, Real.sq_sqrt (le_of_lt hh_pos)]; linarith
              · simp only [hiC, hjC, ↓reduceIte]
                have hprod : Real.sqrt (p / (1 - p)) * Real.sqrt ((1 - p) / p) = 1 := by
                  rw [← Real.sqrt_mul (by positivity)]
                  have : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp
                  rw [this, Real.sqrt_one]
                have h1 : Real.sqrt h / 2 * Real.sqrt (p / (1 - p)) *
                    (Real.sqrt h / 2 * Real.sqrt ((1 - p) / p)) =
                    Real.sqrt h ^ 2 / 4 * (Real.sqrt (p / (1 - p)) * Real.sqrt ((1 - p) / p)) := by ring
                rw [h1, hprod, Real.sq_sqrt (le_of_lt hh_pos)]; linarith
              · simp only [hiC, hjC, ↓reduceIte]
                have hge1 : 1 ≤ p / (1 - p) := (one_le_div h1mp_pos).mpr (by linarith)
                have h1 : Real.sqrt h / 2 * Real.sqrt (p / (1 - p)) *
                    (Real.sqrt h / 2 * Real.sqrt (p / (1 - p))) =
                    Real.sqrt h ^ 2 / 4 * Real.sqrt (p / (1 - p)) ^ 2 := by ring
                rw [h1, Real.sq_sqrt (le_of_lt hh_pos), Real.sq_sqrt (by positivity)]
                nlinarith)
          have hsum_t : ∑ i ∈ Bᶜ, w i * t i = u * Real.sqrt (h * (p * (1 - p))) := by
            have hpart : ∑ i ∈ Bᶜ, w i * t i =
                (∑ i ∈ C, w i * tC) + ∑ i ∈ Bᶜ \ C, w i * tO := by
              rw [← Finset.sum_sdiff hC_sub (f := fun i => w i * t i), add_comm]
              congr 1
              · apply Finset.sum_congr rfl; intro i hi; simp only [t, hi, ↓reduceIte]
              · apply Finset.sum_congr rfl; intro i hi
                simp only [t, (Finset.mem_sdiff.mp hi).2, ↓reduceIte]
            rw [hpart, ← Finset.sum_mul, ← Finset.sum_mul]
            have hwC : ∑ i ∈ C, w i = p * u := by dsimp only [p, setWeight]; field_simp
            have hwO : ∑ i ∈ Bᶜ \ C, w i = (1 - p) * u := by
              have hsd := Finset.sum_sdiff hC_sub (f := w)
              have hBc_u : ∑ x ∈ Bᶜ, w x = u := rfl
              linarith
            rw [hwC, hwO]; dsimp only [tC, tO]
            have h1 : p * Real.sqrt ((1 - p) / p) = Real.sqrt (p * (1 - p)) := by
              have hl : 0 ≤ p * Real.sqrt ((1 - p) / p) := by positivity
              rw [← Real.sqrt_sq hl, mul_pow, Real.sq_sqrt (by positivity)]
              congr 1; field_simp
            have h2 : (1 - p) * Real.sqrt (p / (1 - p)) = Real.sqrt (p * (1 - p)) := by
              have hl : 0 ≤ (1 - p) * Real.sqrt (p / (1 - p)) := by positivity
              rw [← Real.sqrt_sq hl, mul_pow, Real.sq_sqrt (by positivity)]
              congr 1; field_simp
            rw [Real.sqrt_mul (le_of_lt hh_pos)]
            calc
              p * u * (Real.sqrt h / 2 * Real.sqrt ((1 - p) / p)) +
                  (1 - p) * u * (Real.sqrt h / 2 * Real.sqrt (p / (1 - p)))
                  = u * Real.sqrt h / 2 * (p * Real.sqrt ((1 - p) / p) +
                      (1 - p) * Real.sqrt (p / (1 - p))) := by ring
              _ = u * (Real.sqrt h * Real.sqrt (p * (1 - p))) := by rw [h1, h2]; ring
          have hp_bound : u ^ 2 * (p * (1 - p)) ≤ b := by
            have hpu : u / 2 + Real.sqrt (edgeWeight G wF - u ^ 2 / 4) ≤ p * u := by
              have : p * u = setWeight w C := by dsimp only [p]; field_simp
              linarith
            have hsq : edgeWeight G wF - u ^ 2 / 4 ≤ (p * u - u / 2) ^ 2 := by
              have hsq' : Real.sqrt (edgeWeight G wF - u ^ 2 / 4) ^ 2 = edgeWeight G wF - u ^ 2 / 4 :=
                Real.sq_sqrt (le_of_lt (sub_pos.mpr hQF_gt_u))
              have hnn' : 0 ≤ Real.sqrt (edgeWeight G wF - u ^ 2 / 4) := Real.sqrt_nonneg _
              nlinarith
            have hid : u ^ 2 * (p * (1 - p)) = u ^ 2 / 4 - (p * u - u / 2) ^ 2 := by ring
            dsimp only [b, internalEdgeWeight]; linarith
          have hsqR : R ^ 2 ≤ (u * Real.sqrt (h * (p * (1 - p)))) ^ 2 :=
            pow_le_pow_left₀ hR_nn (by linarith) 2
          rw [mul_pow, Real.sq_sqrt (by positivity)] at hsqR
          have : u ^ 2 * (h * (p * (1 - p))) = h * (u ^ 2 * (p * (1 - p))) := by ring
          nlinarith
    exact ⟨le_of_lt hh_pos, h4R2, hR2⟩

end CoreClocks

end RainbowSevenCycle
