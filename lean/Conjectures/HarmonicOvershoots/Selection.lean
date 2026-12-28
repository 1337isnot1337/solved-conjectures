import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-!
# The choice of a fixed space of coefficients

A graded subspace of `(ℚⁿ)ᴷ` is a family of subspaces of `ℚⁿ`, one in each block. We assign weights
to a separating finite family of functionals and choose the graded subspace for which the quotient
of the dimension by the largest possible weight of a basis of functionals is maximal.
-/

namespace HarmonicOvershoots

open Module Filter Topology

/-- Every finite family of vectors contains an independent subfamily such that each vector is a
combination of members of the subfamily with at least the same weight. -/
lemma exists_greedy {Φ E : Type*} [Fintype Φ] [AddCommGroup E] [Module ℚ E]
    (v : Φ → E) (s : Φ → ℝ) : ∃ S : Finset Φ, LinearIndepOn ℚ v (S : Set Φ) ∧
      ∀ ψ, v ψ ∈ Submodule.span ℚ (v '' {φ | φ ∈ S ∧ s ψ ≤ s φ}) := by
  classical
  have key : ∀ T : Finset Φ, ∃ S : Finset Φ, S ⊆ T ∧ LinearIndepOn ℚ v (S : Set Φ) ∧
      ∀ ψ ∈ T, v ψ ∈ Submodule.span ℚ (v '' {φ | φ ∈ S ∧ s ψ ≤ s φ}) := by
    intro T
    induction T using Finset.induction_on_min_value s with
    | empty => exact ⟨∅, by simp, by simp, by simp⟩
    | insert a T haT hmin ih =>
      obtain ⟨S, hST, hS, hsp⟩ := ih
      by_cases ha : v a ∈ Submodule.span ℚ (v '' (S : Set Φ))
      · refine ⟨S, hST.trans (Finset.subset_insert _ _), hS, ?_⟩
        intro ψ hψ
        rcases Finset.mem_insert.1 hψ with rfl | hψ
        · convert ha using 3
          ext φ
          simp only [Set.mem_ofPred_eq, Finset.mem_coe]
          exact ⟨fun h => h.1, fun h => ⟨h, hmin φ (hST h)⟩⟩
        · exact hsp ψ hψ
      · refine ⟨insert a S, Finset.insert_subset_insert _ hST, ?_, ?_⟩
        · rw [Finset.coe_insert]
          exact hS.insert ha
        · intro ψ hψ
          rcases Finset.mem_insert.1 hψ with rfl | hψ
          · exact Submodule.subset_span ⟨ψ, ⟨Finset.mem_insert_self _ _, le_rfl⟩, rfl⟩
          · refine Submodule.span_mono (Set.image_mono ?_) (hsp ψ hψ)
            intro φ hφ
            exact ⟨Finset.mem_insert_of_mem hφ.1, hφ.2⟩
  obtain ⟨S, -, h1, h2⟩ := key Finset.univ
  exact ⟨S, h1, fun ψ => h2 ψ (Finset.mem_univ _)⟩

variable {K n : ℕ}

/-- A graded subspace, given by its blocks. -/
abbrev Graded (K n : ℕ) := Fin K → Submodule ℚ (Fin n → ℚ)

/-- The inclusion of a graded subspace in the full space. -/
def incl (W : Graded K n) : (∀ k, W k) →ₗ[ℚ] (Fin K → Fin n → ℚ) :=
  LinearMap.pi fun k => (W k).subtype ∘ₗ LinearMap.proj k

@[simp] lemma incl_apply (W : Graded K n) (y : ∀ k, W k) (k : Fin K) :
    incl W y k = (y k : Fin n → ℚ) := rfl

/-- The dimension of a graded subspace. -/
noncomputable def dimG (W : Graded K n) : ℕ := finrank ℚ (∀ k, W k)

lemma dimG_eq (W : Graded K n) : dimG W = ∑ k, finrank ℚ (W k) := finrank_pi_fintype ℚ

lemma dimG_le (W : Graded K n) : dimG W ≤ K * n := by
  rw [dimG_eq]
  refine (Finset.sum_le_card_nsmul _ _ n fun k _ => ?_).trans (by simp)
  simpa using (W k).finrank_le

lemma dimG_pos {W : Graded K n} (h : W ≠ ⊥) : 0 < dimG W := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  rw [dimG_eq]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ _, ?_⟩
  exact Nat.pos_of_ne_zero fun h => hk (Submodule.finrank_eq_zero.1 h)

lemma dimG_lt {W' W : Graded K n} (h : W' < W) : dimG W' < dimG W := by
  obtain ⟨h1, k, hk⟩ := Pi.lt_def.1 h
  rw [dimG_eq, dimG_eq]
  exact Finset.sum_lt_sum (fun k _ => Submodule.finrank_mono (h1 k))
    ⟨k, Finset.mem_univ _, Submodule.finrank_lt_finrank_of_lt hk⟩

variable {Φ : Type*} [Fintype Φ]

/-- The restriction of a functional to a graded subspace. -/
def res (b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ) (W : Graded K n) (φ : Φ) :
    Dual ℚ (∀ k, W k) := b φ ∘ₗ incl W

/-- A greedy basis for the restrictions to a graded subspace. -/
noncomputable def sel (b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ) (s : Φ → ℝ) (W : Graded K n) :
    Finset Φ := (exists_greedy (res b W) s).choose

lemma sel_indep (b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ) (s : Φ → ℝ) (W : Graded K n) :
    LinearIndepOn ℚ (res b W) (sel b s W : Set Φ) :=
  (exists_greedy (res b W) s).choose_spec.1

lemma sel_span (b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ) (s : Φ → ℝ) (W : Graded K n) (ψ : Φ) :
    res b W ψ ∈ Submodule.span ℚ (res b W '' {φ | φ ∈ sel b s W ∧ s ψ ≤ s φ}) :=
  (exists_greedy (res b W) s).choose_spec.2 ψ

/-- The family of functionals separates points. -/
def Separates (b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ) : Prop :=
  ∀ y, (∀ φ, b φ y = 0) → y = 0

lemma sel_span_top {b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ} (hb : Separates b) (s : Φ → ℝ)
    (W : Graded K n) : Submodule.span ℚ (res b W '' (sel b s W : Set Φ)) = ⊤ := by
  set U := Submodule.span ℚ (res b W '' (sel b s W : Set Φ)) with hU
  have h1 : ∀ ψ, res b W ψ ∈ U := fun ψ =>
    Submodule.span_mono (Set.image_mono fun φ hφ => hφ.1) (sel_span b s W ψ)
  have h2 : U.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_dualCoannihilator] at hy
    have : incl W y = 0 := hb _ fun φ => hy _ (h1 φ)
    rw [Submodule.mem_bot]
    funext k
    exact Subtype.ext (congrFun this k)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U), h2]
  simp

/-- The greedy basis of the dual space of a graded subspace. -/
noncomputable def selBasis {b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ} (hb : Separates b) (s : Φ → ℝ)
    (W : Graded K n) : Basis (sel b s W) ℚ (Dual ℚ (∀ k, W k)) :=
  Basis.mk (v := fun φ : sel b s W => res b W φ) (sel_indep b s W) (by
    rw [← sel_span_top hb s W, Set.image_eq_range]; rfl)

lemma sel_card {b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ} (hb : Separates b) (s : Φ → ℝ)
    (W : Graded K n) : (sel b s W).card = dimG W := by
  have h1 := finrank_eq_card_basis (selBasis hb s W)
  rw [Subspace.dual_finrank_eq, Fintype.card_coe] at h1
  exact h1.symm

/-- The weight of a graded subspace. -/
noncomputable def wt (b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ) (s : Φ → ℝ) (W : Graded K n) : ℝ :=
  ∑ φ ∈ sel b s W, s φ

lemma wt_pos {b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ} (hb : Separates b) {s : Φ → ℝ}
    (hs : ∀ φ, 0 < s φ) {W : Graded K n} (hW : W ≠ ⊥) : 0 < wt b s W := by
  refine Finset.sum_pos (fun φ _ => hs φ) ?_
  rw [← Finset.card_pos, sel_card hb]
  exact dimG_pos hW

/-- The choice of the graded subspace and of the scale `σ`. -/
theorem exists_selection {b : Φ → (Fin K → Fin n → ℚ) →ₗ[ℚ] ℚ} (hb : Separates b) {s τ : Φ → ℝ}
    (hs : ∀ φ, 0 < s φ) (hτ : ∀ φ, τ φ < s φ) (hsum : ∑ φ, s φ < K * n) :
    ∃ (W : Graded K n) (σ : ℝ), W ≠ ⊥ ∧ 0 < σ ∧ σ * wt b s W < dimG W ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ W' < W, W' ≠ ⊥ → (dimG W' : ℝ) + δ ≤ σ * wt b s W') ∧
      ∀ φ, τ φ < σ * s φ - (dimG W - σ * wt b s W) := by
  classical
  let q : Graded K n → ℝ := fun W => dimG W / wt b s W
  have hfin' : ∀ g : ℕ × Finset Φ → ℝ, (Set.range fun W => g (dimG W, sel b s W)).Finite := by
    intro g
    refine ((Set.finite_Iic (K * n)).prod (Set.finite_univ (α := Finset Φ)) |>.image g).subset ?_
    rintro _ ⟨W, rfl⟩
    exact ⟨(dimG W, sel b s W), ⟨dimG_le W, Set.mem_univ _⟩, rfl⟩
  have hfin : (Set.range q).Finite := hfin' fun x => (x.1 : ℝ) / ∑ φ ∈ x.2, s φ
  have hKn : 0 < K * n := by
    have : (0 : ℝ) < K * n := lt_of_le_of_lt (Finset.sum_nonneg fun φ _ => (hs φ).le) hsum
    exact_mod_cast this
  have htop : dimG (⊤ : Graded K n) = K * n := by
    rw [dimG_eq]; simp
  have htop0 : (⊤ : Graded K n) ≠ ⊥ := by
    intro h
    rw [h] at htop
    have : dimG (⊥ : Graded K n) = 0 := by rw [dimG_eq]; simp
    omega
  have hqtop : 1 < q ⊤ := by
    have h1 := wt_pos hb hs htop0
    rw [one_lt_div h1, htop]
    push_cast
    exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun φ _ _ => (hs φ).le) hsum
  obtain ⟨W0, hW0, hmax⟩ := Set.exists_max_image (q '' {W | W ≠ ⊥}) id
    (hfin.subset (Set.image_subset_range _ _)) ⟨_, ⊤, htop0, rfl⟩
  obtain ⟨W1, hW1, rfl⟩ := hW0
  obtain ⟨W, ⟨hW, hWq⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun W : Graded K n => W ≠ ⊥ ∧ q W = q W1) dimG ⟨W1, hW1, rfl⟩
  have hρ : 1 < q W := by
    rw [hWq]; exact lt_of_lt_of_le hqtop (hmax _ ⟨⊤, htop0, rfl⟩)
  have hprop : ∀ W' < W, W' ≠ ⊥ → q W' < q W := by
    intro W' hlt h0
    refine lt_of_le_of_ne (hWq ▸ hmax _ ⟨W', h0, rfl⟩) fun h => ?_
    have := hmin ⟨h0, h.trans hWq⟩ (dimG_lt hlt).le
    exact absurd (dimG_lt hlt) (not_lt.2 this)
  have hwt := wt_pos hb hs hW
  have ev1 : ∀ᶠ σ in 𝓝[<] (q W), ∀ x ∈ Set.range q, x < q W → x < σ := by
    rw [hfin.eventually_all]
    intro x _
    by_cases hx : x < q W
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)] with σ hσ _ using hσ
    · exact Eventually.of_forall fun σ h => absurd h hx
  have ev2 : ∀ᶠ σ in 𝓝[<] (q W), ∀ φ, τ φ < σ * s φ - (dimG W - σ * wt b s W) := by
    rw [eventually_all]
    intro φ
    apply mem_nhdsWithin_of_mem_nhds
    have hc : Continuous fun σ : ℝ => σ * s φ - (dimG W - σ * wt b s W) := by fun_prop
    apply hc.tendsto (q W) |>.eventually_const_lt
    have : q W * wt b s W = dimG W := div_mul_cancel₀ _ hwt.ne'
    rw [this]
    nlinarith [hs φ, hτ φ]
  have ev3 : ∀ᶠ σ in 𝓝[<] (q W), 1 < σ := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hρ)
  obtain ⟨σ, h1, h2, h3, h4⟩ :=
    (ev1.and (ev2.and (ev3.and (self_mem_nhdsWithin (s := Set.Iio (q W)))))).exists
  have h5 : ∀ W' < W, W' ≠ ⊥ → (dimG W' : ℝ) < σ * wt b s W' := fun W' hlt h0 =>
    (div_lt_iff₀ (wt_pos hb hs h0)).1 (h1 _ ⟨W', rfl⟩ (hprop W' hlt h0))
  have ev4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.range fun W => σ * wt b s W - dimG W,
      0 < x → δ < x := by
    have hf : (Set.range fun W => σ * wt b s W - dimG W).Finite :=
      hfin' fun x => σ * ∑ φ ∈ x.2, s φ - x.1
    rw [hf.eventually_all]
    intro x _
    by_cases hx : 0 < x
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with δ hδ _ using hδ
    · exact Eventually.of_forall fun δ h => absurd h hx
  obtain ⟨δ, h6, h7⟩ := (ev4.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  refine ⟨W, σ, hW, by linarith, (lt_div_iff₀ hwt).1 h4, ⟨δ, h7, ?_⟩, h2⟩
  intro W' hlt h0
  have := h6 _ ⟨W', rfl⟩ (sub_pos.2 (h5 W' hlt h0))
  simp only at this
  linarith

end HarmonicOvershoots
