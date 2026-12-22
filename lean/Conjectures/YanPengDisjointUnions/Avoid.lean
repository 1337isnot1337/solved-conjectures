import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Independent placements avoiding sparse local events

An elementary form of the local lemma for independent, identically distributed positions,
together with the resulting bounds on the distribution of a single position.
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

variable {α V ι : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- Expectation of `f` when all positions are placed independently with probabilities `y`. -/
def ex (y : V → ℝ) (f : (α → V) → ℝ) : ℝ := ∑ φ : α → V, (∏ s, y (φ s)) * f φ

/-- `f` depends on the positions in `S` only. -/
def DepOn (S : Finset α) (f : (α → V) → ℝ) : Prop :=
  ∀ φ ψ : α → V, (∀ s ∈ S, φ s = ψ s) → f φ = f ψ

variable {y : V → ℝ}

theorem ex_mono (hy : ∀ v, 0 ≤ y v) {f g : (α → V) → ℝ} (h : ∀ φ, f φ ≤ g φ) :
    ex y f ≤ ex y g :=
  sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left (h φ) (prod_nonneg fun _ _ => hy _)

theorem ex_nonneg (hy : ∀ v, 0 ≤ y v) {f : (α → V) → ℝ} (h : ∀ φ, 0 ≤ f φ) : 0 ≤ ex y f :=
  sum_nonneg fun φ _ => mul_nonneg (prod_nonneg fun _ _ => hy _) (h φ)

theorem ex_add (f g : (α → V) → ℝ) : ex y (fun φ => f φ + g φ) = ex y f + ex y g := by
  unfold ex; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem ex_sub (f g : (α → V) → ℝ) : ex y (fun φ => f φ - g φ) = ex y f - ex y g := by
  unfold ex; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem ex_smul (c : ℝ) (f : (α → V) → ℝ) : ex y (fun φ => c * f φ) = c * ex y f := by
  unfold ex; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem ex_sum {κ : Type*} (T : Finset κ) (f : κ → (α → V) → ℝ) :
    ex y (fun φ => ∑ k ∈ T, f k φ) = ∑ k ∈ T, ex y (f k) := by
  unfold ex; rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [mul_sum]

/-- Expectation of a product over positions. -/
theorem ex_prod (hs : ∑ v, y v = 1) (S : Finset α) (h : α → V → ℝ) :
    ex y (fun φ => ∏ s ∈ S, h s (φ s)) = ∏ s ∈ S, ∑ v, y v * h s v := by
  have h1 : ∀ φ : α → V, (∏ s, y (φ s)) * ∏ s ∈ S, h s (φ s) =
      ∏ s, (y (φ s) * if s ∈ S then h s (φ s) else 1) := by
    intro φ
    rw [prod_mul_distrib, prod_ite_mem, univ_inter]
  unfold ex
  rw [sum_congr rfl fun φ _ => h1 φ,
    ← Fintype.prod_sum (fun s v => y v * if s ∈ S then h s v else 1)]
  rw [← prod_subset (subset_univ S)]
  · exact prod_congr rfl fun s hs => by simp [hs]
  · intro s _ hsS; simp [hsS, hs]

theorem ex_one (hs : ∑ v, y v = 1) : ex (α := α) y (fun _ => 1) = 1 := by
  have := ex_prod (α := α) hs ∅ (fun _ _ => 1)
  simpa using this

/-- Independence of disjoint sets of positions. -/
theorem ex_mul (hs : ∑ v, y v = 1) {S : Finset α} {f g : (α → V) → ℝ} (hf : DepOn S f)
    (hg : DepOn Sᶜ g) : ex y (fun φ => f φ * g φ) = ex y f * ex y g := by
  set mix : (α → V) → (α → V) → (α → V) := fun φ ψ s => if s ∈ S then φ s else ψ s with hmix
  have mm1 : ∀ φ ψ, mix (mix φ ψ) (mix ψ φ) = φ := fun φ ψ => by
    funext s; simp only [hmix]; split_ifs <;> rfl
  have hw : ∀ φ ψ : α → V, (∏ s, y (mix φ ψ s)) * ∏ s, y (mix ψ φ s) =
      (∏ s, y (φ s)) * ∏ s, y (ψ s) := by
    intro φ ψ
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    simp only [hmix]; split_ifs <;> ring
  have e1 : ex y f * ex y g = ∑ q : (α → V) × (α → V),
      ((∏ s, y (q.1 s)) * ∏ s, y (q.2 s)) * (f q.1 * g q.2) := by
    unfold ex; rw [sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e2 : ex y (fun φ => f φ * g φ) = ∑ q : (α → V) × (α → V),
      ((∏ s, y (q.1 s)) * ∏ s, y (q.2 s)) * (f q.1 * g q.1) := by
    have : ex y (fun φ => f φ * g φ) = ex y (fun φ => f φ * g φ) * ex (α := α) y (fun _ => 1) := by
      rw [ex_one hs, mul_one]
    rw [this]; unfold ex; rw [sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e1, e2]
  refine sum_nbij' (fun q => (mix q.1 q.2, mix q.2 q.1)) (fun q => (mix q.1 q.2, mix q.2 q.1))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun q _ => ?_) (fun q _ => ?_) fun q _ => ?_
  · simp only [mm1]
  · simp only [mm1]
  · dsimp only
    rw [hw]
    congr 1
    congr 1
    · exact hf _ _ fun s hs => by simp [hmix, hs]
    · exact hg _ _ fun s hs => by simp [hmix, mem_compl.1 hs]

/-- Avoidance of a family of events. -/
def av (I : ι → (α → V) → ℝ) (T : Finset ι) (φ : α → V) : ℝ := ∏ b ∈ T, (1 - I b φ)

/-- Local events of small probability, few at each position. -/
structure Sparse (y : V → ℝ) (I : ι → (α → V) → ℝ) (supp : ι → Finset α) (F : Finset ι)
    (k : ℕ) (L ρ : ℝ) : Prop where
  y0 : ∀ v, 0 ≤ y v
  ysum : ∑ v, y v = 1
  I0 : ∀ b φ, 0 ≤ I b φ
  I1 : ∀ b φ, I b φ ≤ 1
  dep : ∀ b, DepOn (supp b) (I b)
  card : ∀ b ∈ F, (supp b).card ≤ k
  load : ∀ s, ((F.filter (fun b => s ∈ supp b)).card : ℝ) ≤ L
  prob : ∀ b ∈ F, ex y (I b) ≤ ρ
  ρ0 : 0 ≤ ρ
  ρ1 : ρ ≤ 1 / 4
  small : 4 * k * L * ρ ≤ 1

variable {I : ι → (α → V) → ℝ} {supp : ι → Finset α} {F : Finset ι} {k : ℕ} {L ρ : ℝ}

theorem one_sub_sum_le (T : Finset ι) (u : ι → ℝ) (h0 : ∀ i ∈ T, 0 ≤ u i) (h1 : ∀ i ∈ T, u i ≤ 1) :
    0 ≤ ∏ i ∈ T, (1 - u i) ∧ ∏ i ∈ T, (1 - u i) ≤ 1 ∧ 1 - ∑ i ∈ T, u i ≤ ∏ i ∈ T, (1 - u i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    obtain ⟨a1, a2, a3⟩ := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    rw [sum_insert hb, prod_insert hb]
    have b0 := h0 b (mem_insert_self b T)
    have b1 := h1 b (mem_insert_self b T)
    refine ⟨mul_nonneg (by linarith) a1, ?_, ?_⟩ <;> nlinarith

theorem Sparse.av0 (h : Sparse y I supp F k L ρ) (T : Finset ι) (φ : α → V) : 0 ≤ av I T φ :=
  (one_sub_sum_le T _ (fun i _ => h.I0 i φ) (fun i _ => h.I1 i φ)).1

theorem Sparse.av1 (h : Sparse y I supp F k L ρ) (T : Finset ι) (φ : α → V) : av I T φ ≤ 1 :=
  (one_sub_sum_le T _ (fun i _ => h.I0 i φ) (fun i _ => h.I1 i φ)).2.1

theorem av_dep (hdep : ∀ b, DepOn (supp b) (I b)) {T : Finset ι} {S : Finset α}
    (hT : ∀ b ∈ T, Disjoint (supp b) S) : DepOn Sᶜ (av I T) := by
  intro φ ψ hφ
  refine prod_congr rfl fun b hb => ?_
  rw [hdep b φ ψ fun s hs => hφ s (mem_compl.2 (disjoint_left.1 (hT b hb) hs))]

theorem av_union {T₁ T₂ : Finset ι} (h : Disjoint T₁ T₂) (φ : α → V) :
    av I (T₁ ∪ T₂) φ = av I T₁ φ * av I T₂ φ := prod_union h

/-- Lower bound after imposing further avoidance, given the conditional bounds. -/
theorem Sparse.lower (h : Sparse y I supp F k L ρ) {D : (α → V) → ℝ} (hD : ∀ φ, 0 ≤ D φ)
    {T₁ T₂ : Finset ι} (hd : Disjoint T₁ T₂) {x : ℝ}
    (hx : ∀ b ∈ T₂, ex y (fun φ => D φ * I b φ * av I T₁ φ) ≤ x) :
    ex y (fun φ => D φ * av I T₁ φ) - T₂.card * x ≤
      ex y (fun φ => D φ * av I (T₁ ∪ T₂) φ) := by
  have h1 : ex y (fun φ => D φ * av I T₁ φ - ∑ b ∈ T₂, D φ * I b φ * av I T₁ φ) ≤
      ex y (fun φ => D φ * av I (T₁ ∪ T₂) φ) := by
    refine ex_mono h.y0 fun φ => ?_
    rw [av_union hd]
    have := (one_sub_sum_le T₂ (fun b => I b φ) (fun i _ => h.I0 i φ) (fun i _ => h.I1 i φ)).2.2
    have h2 := mul_le_mul_of_nonneg_left this (mul_nonneg (hD φ) (h.av0 T₁ φ))
    have h3 : ∑ b ∈ T₂, D φ * I b φ * av I T₁ φ = D φ * av I T₁ φ * ∑ b ∈ T₂, I b φ := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [h3]
    unfold av at h2 ⊢
    linarith
  rw [ex_sub, ex_sum] at h1
  have h2 := sum_le_sum hx
  rw [sum_const, nsmul_eq_mul] at h2
  linarith

theorem Sparse.touch (h : Sparse y I supp F k L ρ) {T : Finset ι} (hT : T ⊆ F) (S : Finset α) :
    ((T.filter (fun b => ¬ Disjoint (supp b) S)).card : ℝ) ≤ S.card * L := by
  have h1 : T.filter (fun b => ¬ Disjoint (supp b) S) ⊆
      S.biUnion fun s => F.filter (fun b => s ∈ supp b) := by
    intro b hb
    rw [mem_filter] at hb
    obtain ⟨s, h1, h2⟩ := not_disjoint_iff.1 hb.2
    exact mem_biUnion.2 ⟨s, h2, mem_filter.2 ⟨hT hb.1, h1⟩⟩
  calc _ ≤ ((S.biUnion fun s => F.filter (fun b => s ∈ supp b)).card : ℝ) := by
        exact_mod_cast card_le_card h1
    _ ≤ ∑ s ∈ S, ((F.filter (fun b => s ∈ supp b)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _s ∈ S, L := sum_le_sum fun s _ => h.load s
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Conditioning on avoidance at most doubles the probability of a local prescription. -/
theorem Sparse.double (h : Sparse y I supp F k L ρ) : ∀ (n : ℕ) (T : Finset ι), T.card = n →
    T ⊆ F → ∀ (S : Finset α) (D : (α → V) → ℝ), S.card ≤ k → (∀ φ, 0 ≤ D φ) → DepOn S D →
      ex y (fun φ => D φ * av I T φ) ≤ 2 * ex y D * ex y (av I T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hT S D hS hD hdep
  set T₂ := T.filter (fun b => ¬ Disjoint (supp b) S) with hT₂
  set T₁ := T.filter (fun b => Disjoint (supp b) S) with hT₁
  have hun : T₁ ∪ T₂ = T := filter_union_filter_not_eq _ T
  have hdis : Disjoint T₁ T₂ := disjoint_filter_filter_not _ _ _
  have hD0 := ex_nonneg h.y0 hD
  have hind : ex y (fun φ => D φ * av I T₁ φ) = ex y D * ex y (av I T₁) :=
    ex_mul h.ysum hdep (av_dep h.dep fun b hb => (mem_filter.1 hb).2)
  have hA0 : 0 ≤ ex y (av I T₁) := ex_nonneg h.y0 (h.av0 T₁)
  rcases T₂.eq_empty_or_nonempty with he | hne
  · rw [he, union_empty] at hun
    rw [← hun, hind]
    have := mul_nonneg hD0 hA0
    linarith
  have hlt : T₁.card < n := by
    rw [← hn, ← hun, card_union_of_disjoint hdis]
    have := hne.card_pos; omega
  have h1 : ∀ b ∈ T₂, ex y (fun φ => 1 * I b φ * av I T₁ φ) ≤ 2 * ρ * ex y (av I T₁) := by
    intro b hb
    have hbF : b ∈ F := hT (mem_filter.1 hb).1
    have := ih _ hlt T₁ rfl ((filter_subset _ _).trans hT) (supp b) (I b) (h.card b hbF) (h.I0 b)
      (h.dep b)
    simp only [one_mul]
    refine this.trans ?_
    have := h.prob b hbF
    gcongr
  have h2 := h.lower (D := fun _ => 1) (fun _ => zero_le_one) hdis h1
  rw [hun] at h2
  simp only [one_mul] at h2
  have h3 : (T₂.card : ℝ) * (2 * ρ) ≤ 1 / 2 := by
    have h4 : (T₂.card : ℝ) ≤ S.card * L := h.touch hT S
    have h5 : (S.card : ℝ) ≤ k := by exact_mod_cast hS
    rcases (Nat.eq_zero_or_pos S.card) with h0 | h0
    · rw [h0] at h4
      rw [Nat.cast_zero, zero_mul] at h4
      nlinarith [h.ρ0]
    · have hL : 0 ≤ L := by
        obtain ⟨s, -⟩ := card_pos.1 h0
        exact (Nat.cast_nonneg _).trans (h.load s)
      have h6 : (T₂.card : ℝ) ≤ k * L := h4.trans (by gcongr)
      have h7 := mul_le_mul_of_nonneg_right h6 h.ρ0
      have := h.small
      linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hA0
  have h5 : ex y (av I T₁) ≤ 2 * ex y (av I T) := by
    change ex y (av I T₁) - _ ≤ ex y (av I T) at h2
    linarith
  calc ex y (fun φ => D φ * av I T φ) ≤ ex y (fun φ => D φ * av I T₁ φ) := by
        refine ex_mono h.y0 fun φ => mul_le_mul_of_nonneg_left ?_ (hD φ)
        rw [← hun, av_union hdis]
        exact mul_le_of_le_one_right (h.av0 T₁ φ) (h.av1 T₂ φ)
    _ = ex y D * ex y (av I T₁) := hind
    _ ≤ ex y D * (2 * ex y (av I T)) := by gcongr
    _ = _ := by ring

/-- All the events can be avoided simultaneously. -/
theorem Sparse.pos (h : Sparse y I supp F k L ρ) {T : Finset ι} (hT : T ⊆ F) :
    0 < ex y (av I T) := by
  induction T using Finset.induction_on with
  | empty =>
    have : av I ∅ = fun _ : α → V => 1 := by funext φ; simp [av]
    rw [this, ex_one h.ysum]; exact one_pos
  | insert b T hb ih =>
    have hbF := hT (mem_insert_self b T)
    have hTF : T ⊆ F := (subset_insert b T).trans hT
    have h0 := ih hTF
    have h1 := h.double _ T rfl hTF (supp b) (I b) (h.card b hbF) (h.I0 b) (h.dep b)
    have h2 := h.lower (D := fun _ => 1) (fun _ => zero_le_one) (T₁ := T) (T₂ := {b})
      (disjoint_singleton_right.2 hb) (x := 2 * ρ * ex y (av I T)) (fun c hc => by
        rw [mem_singleton.1 hc]; simp only [one_mul]
        refine h1.trans ?_
        have := h.prob b hbF
        gcongr)
    have e : T ∪ {b} = insert b T := by rw [union_comm]; rfl
    rw [e, card_singleton] at h2
    simp only [one_mul, Nat.cast_one] at h2
    change ex y (av I T) - _ ≤ ex y (av I (insert b T)) at h2
    have h3 := mul_le_mul_of_nonneg_right h.ρ1 h0.le
    linarith

/-- The distribution of one position is almost unchanged by avoidance. -/
theorem Sparse.marginal (h : Sparse y I supp F k L ρ) (hk : 1 ≤ k) (s : α) (v : V)
    (hv : ∀ b ∈ F, s ∈ supp b →
      ex y (fun φ => (if φ s = v then 1 else 0) * I b φ) ≤ ρ * y v) :
    |ex y (fun φ => (if φ s = v then 1 else 0) * av I F φ) - y v * ex y (av I F)| ≤
      4 * L * ρ * (y v * ex y (av I F)) := by
  set D : (α → V) → ℝ := fun φ => if φ s = v then 1 else 0 with hDdef
  have hD : ∀ φ, 0 ≤ D φ := fun φ => by simp only [hDdef]; split_ifs <;> norm_num
  have hdep : DepOn {s} D := fun φ ψ hφ => by
    simp only [hDdef]; rw [hφ s (mem_singleton_self s)]
  have hexD : ex y D = y v := by
    have := ex_prod h.ysum {s} (fun _ u => if u = v then (1 : ℝ) else 0)
    simp only [prod_singleton] at this
    simpa using this
  set T₂ := F.filter (fun b => s ∈ supp b) with hT₂
  set T₁ := F.filter (fun b => ¬ s ∈ supp b) with hT₁
  have hun : T₁ ∪ T₂ = F := by rw [union_comm]; exact filter_union_filter_not_eq _ F
  have hdis : Disjoint T₁ T₂ := (disjoint_filter_filter_not _ _ _).symm
  have hT₁F : T₁ ⊆ F := filter_subset _ _
  have hA0 : 0 < ex y (av I T₁) := h.pos hT₁F
  have hind : ex y (fun φ => D φ * av I T₁ φ) = y v * ex y (av I T₁) := by
    rw [ex_mul h.ysum hdep (av_dep h.dep fun b hb =>
      disjoint_singleton_right.2 (mem_filter.1 hb).2), hexD]
  have hyv := h.y0 v
  have hL : 0 ≤ L := (Nat.cast_nonneg _).trans (h.load s)
  have hLT : (T₂.card : ℝ) ≤ L := h.load s
  have hρ := h.ρ0
  have hsm : 4 * L * ρ ≤ 1 := by
    have h1 := h.small
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : 1 * (4 * L * ρ) ≤ k * (4 * L * ρ) := by gcongr
    linarith
  -- avoidance at the position
  have hup : (1 - 2 * L * ρ) * ex y (av I T₁) ≤ ex y (av I F) := by
    have h1 := h.lower (D := fun _ => 1) (fun _ => zero_le_one) hdis
      (x := 2 * ρ * ex y (av I T₁)) (fun b hb => by
        have hbF : b ∈ F := (mem_filter.1 hb).1
        have := h.double _ T₁ rfl hT₁F (supp b) (I b) (h.card b hbF) (h.I0 b) (h.dep b)
        simp only [one_mul]
        refine this.trans ?_
        have := h.prob b hbF
        gcongr)
    rw [hun] at h1
    simp only [one_mul] at h1
    change ex y (av I T₁) - _ ≤ ex y (av I F) at h1
    have h2 : (T₂.card : ℝ) * (2 * ρ * ex y (av I T₁)) ≤ L * (2 * ρ * ex y (av I T₁)) := by gcongr
    linarith
  have hdown : ex y (av I F) ≤ ex y (av I T₁) := by
    refine ex_mono h.y0 fun φ => ?_
    rw [← hun, av_union hdis]
    exact mul_le_of_le_one_right (h.av0 T₁ φ) (h.av1 T₂ φ)
  have hlow : (1 - 2 * L * ρ) * (y v * ex y (av I T₁)) ≤ ex y (fun φ => D φ * av I F φ) := by
    have h1 := h.lower hD hdis (x := 2 * (ρ * y v) * ex y (av I T₁)) (fun b hb => by
        have hbF : b ∈ F := (mem_filter.1 hb).1
        have hsb : s ∈ supp b := (mem_filter.1 hb).2
        have := h.double _ T₁ rfl hT₁F (supp b) (fun φ => D φ * I b φ) (h.card b hbF)
          (fun φ => mul_nonneg (hD φ) (h.I0 b φ)) (fun φ ψ hφ => by
            dsimp only
            rw [h.dep b φ ψ hφ, hdep φ ψ fun t ht => by rw [mem_singleton.1 ht]; exact hφ s hsb])
        refine this.trans ?_
        have := hv b hbF hsb
        gcongr)
    rw [hun, hind] at h1
    have h2 : (T₂.card : ℝ) * (2 * (ρ * y v) * ex y (av I T₁)) ≤
      L * (2 * (ρ * y v) * ex y (av I T₁)) := by gcongr
    linarith
  have hhigh : ex y (fun φ => D φ * av I F φ) ≤ y v * ex y (av I T₁) := by
    rw [← hind]
    refine ex_mono h.y0 fun φ => mul_le_mul_of_nonneg_left ?_ (hD φ)
    rw [← hun, av_union hdis]
    exact mul_le_of_le_one_right (h.av0 T₁ φ) (h.av1 T₂ φ)
  have hF0 := h.pos (Subset.refl F)
  set a₁ := ex y (av I T₁)
  set a₀ := ex y (av I F)
  set q := 2 * L * ρ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by linarith
  have e : 4 * L * ρ = 2 * q := by rw [hq]; ring
  rw [e, abs_le]
  have h5 : a₁ ≤ (1 + 2 * q) * a₀ := by
    have h6 : (1 + 2 * q) * ((1 - q) * a₁) ≤ (1 + 2 * q) * a₀ := by gcongr
    have h7 : 0 ≤ q * (1 - 2 * q) * a₁ := by
      have : 0 ≤ 1 - 2 * q := by linarith
      positivity
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hyv
  have h7 := mul_le_mul_of_nonneg_left hdown (mul_nonneg (by linarith : 0 ≤ 1 - q) hyv)
  have h8 : 0 ≤ q * (y v * a₀) := by positivity
  constructor <;> linarith

/-- Expectation of a function of one position under avoidance. -/
theorem Sparse.linear (h : Sparse y I supp F k L ρ) (hk : 1 ≤ k) (s : α)
    (hv : ∀ v, ∀ b ∈ F, s ∈ supp b →
      ex y (fun φ => (if φ s = v then 1 else 0) * I b φ) ≤ ρ * y v) (f : V → ℝ) :
    |ex y (fun φ => f (φ s) * av I F φ) - (∑ v, y v * f v) * ex y (av I F)| ≤
      4 * L * ρ * ((∑ v, y v * |f v|) * ex y (av I F)) := by
  have e1 : ex y (fun φ => f (φ s) * av I F φ) =
      ∑ v, f v * ex y (fun φ => (if φ s = v then 1 else 0) * av I F φ) := by
    have : ∀ φ : α → V, f (φ s) * av I F φ =
        ∑ v, f v * ((if φ s = v then 1 else 0) * av I F φ) := fun φ => by simp
    rw [show (fun φ : α → V => f (φ s) * av I F φ) =
      fun φ => ∑ v, f v * ((if φ s = v then 1 else 0) * av I F φ) from funext this, ex_sum]
    exact sum_congr rfl fun v _ => ex_smul _ _
  rw [e1, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun v _ => ?_
  have h1 := h.marginal hk s v (hv v)
  have e2 : f v * ex y (fun φ => (if φ s = v then 1 else 0) * av I F φ) -
      y v * f v * ex y (av I F) = f v *
        (ex y (fun φ => (if φ s = v then 1 else 0) * av I F φ) - y v * ex y (av I F)) := by ring
  rw [e2, abs_mul]
  calc _ ≤ |f v| * (4 * L * ρ * (y v * ex y (av I F))) := by gcongr
    _ = _ := by ring

end YanPengDisjointUnions
