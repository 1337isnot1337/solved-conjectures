import Conjectures.SudakovDegenerateRamsey.LabelGreedy

/-!
# The distribution of core embeddings

The greedy embedding in the random partition succeeds with probability at least `1/2`. Conditioned on
success it gives a finite distribution of embeddings, each with a reserve.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V ι : Type*} [Fintype V] [Fintype ι]

section General

variable {Λ : Type*} [Fintype Λ] {Q : Family V ι Λ}

/-- Conditioning a family of processes on an event of probability at least `1/2`. -/
lemma Family.Valid.exists_dist (hQ : Q.Valid) (φ : ι → V) (S : Λ → (ι → V) → Prop)
    (hS : 1 / 2 ≤ Q.tot ∅ φ (fun l ψ => if S l ψ then 1 else 0)) :
    ∃ μ : Λ × (ι → V) → ℝ, (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1 ∧ (∀ a, μ a ≠ 0 → S a.1 a.2) ∧
      ∀ F : Λ → (ι → V) → ℝ, (∀ l ψ, 0 ≤ F l ψ) →
        ∑ a, μ a * F a.1 a.2 ≤ 2 * Q.tot ∅ φ F := by
  let ν : Λ × (ι → V) → ℝ := fun a => if S a.1 a.2 then
    Q.w a.1 * (Q.P a.1).mean ∅ φ (fun ψ => if ψ = a.2 then 1 else 0) else 0
  have hmean : ∀ l (ψ : ι → V), 0 ≤ (Q.P l).mean ∅ φ (fun ψ' => if ψ' = ψ then (1 : ℝ) else 0) :=
    fun l ψ => Rules.run_nonneg fun _ _ => by split_ifs <;> norm_num
  have hν : ∀ a, 0 ≤ ν a := fun a => by
    simp only [ν]; split_ifs
    · exact mul_nonneg (hQ.w_nonneg _) (hmean _ _)
    · exact le_rfl
  have hsum : ∀ F : Λ → (ι → V) → ℝ,
      ∑ a, ν a * F a.1 a.2 = Q.tot ∅ φ (fun l ψ => if S l ψ then F l ψ else 0) := by
    intro F
    rw [Fintype.sum_prod_type, Family.tot]
    refine sum_congr rfl fun l _ => ?_
    have h1 : (Q.P l).mean ∅ φ (fun ψ => if S l ψ then F l ψ else 0) =
        ∑ ψ, (if S l ψ then F l ψ else 0) *
          (Q.P l).mean ∅ φ (fun ψ' => if ψ' = ψ then 1 else 0) := by
      unfold Rules.mean
      simp only [← Rules.run_mul_left]
      rw [← Rules.run_sum]
      congr 1; ext ψ'; simp
    rw [h1, mul_sum]
    refine sum_congr rfl fun ψ _ => ?_
    simp only [ν]; split_ifs <;> ring
  set Z := Q.tot ∅ φ (fun l ψ => if S l ψ then 1 else 0)
  have hZ : 0 < Z := by linarith
  have hZsum : ∑ a, ν a = Z := by simpa using hsum fun _ _ => 1
  refine ⟨fun a => ν a / Z, fun a => div_nonneg (hν a) hZ.le, ?_, fun a ha => ?_, fun F hF => ?_⟩
  · rw [← sum_div, hZsum, div_self hZ.ne']
  · by_contra h
    exact ha (by simp [ν, h])
  · have h1 : ∑ a, ν a / Z * F a.1 a.2 = (∑ a, ν a * F a.1 a.2) / Z := by
      rw [sum_div]; exact sum_congr rfl fun a _ => by ring
    have h2 : Q.tot ∅ φ (fun l ψ => if S l ψ then F l ψ else 0) ≤ Q.tot ∅ φ F :=
      hQ.tot_mono fun l ψ _ => by
        split_ifs
        · exact le_rfl
        · exact hF l ψ
    have h3 : 0 ≤ Q.tot ∅ φ F := sum_nonneg fun l _ => mul_nonneg (hQ.w_nonneg l)
      (Rules.run_nonneg fun ψ _ => hF l ψ)
    rw [h1, hsum, div_le_iff₀ hZ]
    nlinarith

end General

namespace Core

variable {q J : ℕ} {c : Core V ι q J}

variable (c) in
/-- The processes for the good labellings. -/
def family [Nonempty ι] : Family V ι {l : V → Fin q × Option (Fin J) // c.GoodLab l} where
  w l := lpr c.p l.1
  P l := (c.greedy l.1).rules c.K c.H (32 / c.ξ ^ 2)
  ω l := (c.greedy l.1).ω c.K c.H
  N x := {w | c.H.Adj x w ∧ (finProdFinEquiv (Fin.rev (c.rd w), c.col w) : ℕ) <
    finProdFinEquiv (Fin.rev (c.rd x), c.col x)}
  Γ := 32 / c.ξ ^ 2
  m := c.m

lemma sum_good (F : (V → Fin q × Option (Fin J)) → ℝ) :
    ∑ l : {l : V → Fin q × Option (Fin J) // c.GoodLab l}, lpr c.p l.1 * F l.1 =
      ∑ l, (if c.GoodLab l then lpr c.p l else 0) * F l := by
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  exact (sum_subtype (univ.filter c.GoodLab) (by simp) fun l => lpr c.p l * F l).symm

lemma Good.sum_w (hc : c.Good) [Nonempty ι] :
    3 / 4 ≤ ∑ l, c.family.w l ∧ ∑ l, c.family.w l ≤ 1 := by
  have h1 := sum_good (c := c) fun _ => 1
  simp only [mul_one] at h1
  have h2 : ∑ l, (if c.GoodLab l then lpr c.p l else 0) +
      ∑ l, (if c.GoodLab l then 0 else lpr c.p l) = 1 := by
    rw [← sum_add_distrib, ← sum_lpr (V := V) hc.pr_sum]
    exact sum_congr rfl fun l _ => by split_ifs <;> simp
  have h3 := hc.tail
  have h4 : 0 ≤ ∑ l, (if c.GoodLab l then 0 else lpr c.p l) := sum_nonneg fun l _ => by
    have := lpr_nonneg (p_nonneg hc) l
    split_ifs <;> positivity
  have h5 : ∑ l, c.family.w l = ∑ l : {l : V → Fin q × Option (Fin J) // c.GoodLab l},
    lpr c.p l.1 := rfl
  rw [h5, h1]
  constructor <;> linarith

lemma Good.family_valid (hc : c.Good) [Nonempty ι] : c.family.Valid where
  w_nonneg l := lpr_nonneg (p_nonneg hc) _
  w_sum := hc.sum_w.2
  P_valid l := (hc.greedy_good l.2).valid
  ω_nonneg l x φ := Greedy.ω_nonneg ((hc.greedy_good l.2).θ_pos x).le φ
  ω_dep l x φ ψ h := Greedy.ω_congr h
  ρ_eq l x φ := rfl
  N_card x := by
    refine (card_le_card fun w hw => ?_).trans (hc.deg x)
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hw
    have l : V → Fin q × Option (Fin J) := fun _ => (c.col x, none)
    exact mem_filter.mpr ⟨mem_univ _, h1, rd_le_of_part_lt (l := l) h2⟩
  m_pos := hc.m_pos
  Γ_ge := by
    change 1 ≤ 32 / c.ξ ^ 2
    rw [le_div_iff₀ (pow_pos hc.ξ_pos 2)]
    have := pow_le_one₀ hc.ξ_pos.le hc.ξ_le (n := 2)
    linarith

lemma Good.two_div_ge (hc : c.Good) : 1 ≤ 2 / c.ξ := by
  rw [le_div_iff₀ hc.ξ_pos]; linarith [hc.ξ_le]

/-- The moments of the defects for independent uniform values. -/
lemma Good.moment_le (hc : c.Good) [Nonempty ι] (x : ι) :
    ∑ l, c.family.w l * pavg (c.family.P l).T (fun ψ => c.family.ω l x ψ ^ (4 * c.family.m)) ≤
      (2 / c.ξ) ^ c.m * c.ζ := by
  by_cases hΛ : Nonempty {l : V → Fin q × Option (Fin J) // c.GoodLab l}
  swap
  · have := not_nonempty_iff.mp hΛ
    rw [univ_eq_empty, sum_empty]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hc.two_div_ge) _) hc.ζ_nonneg
  obtain ⟨l₀⟩ := hΛ
  obtain ⟨r, hr, X, hX⟩ := exists_enum (l := l₀.1) hc x
  let f : (Fin r → V) → ℝ := fun y => defect c.θ #(c.cn (c.col x) y) ^ (4 * c.m)
  have hf : ∀ y, 0 ≤ f y := fun y => pow_nonneg (defect_nonneg hc.θ_pos.le _) _
  have h1 := hc.sum_pavg_le X hf
  rw [← sum_good (c := c)] at h1
  refine le_trans (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_
    (lpr_nonneg (p_nonneg hc) l.1)) (h1.trans ?_)
  · refine pavg_mono fun ψ _ => ?_
    by_cases hok : (c.greedy l.1).Ok c.H ψ x
    · have hinj : Inj (ψ ∘ X) := by
        intro a b hab
        refine X.injective (hok.2 ?_ ?_ hab) <;>
        · rw [mem_coe, N_eq l.1 l₀.1, ← hX]; exact mem_image_of_mem _ (mem_univ _)
      rw [ite_eq_left hinj]
      exact pow_le_pow_left₀ (Greedy.ω_nonneg ((hc.greedy_good l.2).θ_pos x).le _)
        (hc.ω_le l.2 (hr.trans hc.m_le) hX hok) _
    · have : c.family.ω l x ψ = 0 := ite_eq_right hok
      rw [this, zero_pow (by have := hc.m_pos; change 4 * c.m ≠ 0; omega)]
      split_ifs
      · exact hf _
      · exact le_rfl
  · have hξ := hc.ξ_pos
    have hn := hc.n_pos
    have h2 : ∑ y ∈ Fintype.piFinset fun k => c.A (c.col (X k)), f y ≤ c.ζ * c.n ^ r := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hf y)
        (hc.moment (c.col x) r hr)
      rw [Fintype.mem_piFinset] at hy ⊢
      exact hc.mem_others hX hy
    calc _ ≤ (2 / (c.ξ * c.n)) ^ r * (c.ζ * c.n ^ r) := by gcongr
      _ = (2 / c.ξ) ^ r * c.ζ := by rw [div_pow, div_pow, mul_pow]; field_simp
      _ ≤ _ := by
        have := hc.ζ_nonneg
        gcongr
        exact hc.two_div_ge

/-- The moments of the defects in the process. -/
lemma Good.tot_big_le (hc : c.Good) [Nonempty ι] (φ : ι → V) (I : Finset ι) (x : ι) :
    c.family.tot I φ (c.family.big x) ≤ 4 :=
  hc.family_valid.tot_big_le φ hc.moment_le hc.small I x

/-- The results that embed the target. -/
def Embeds (c : Core V ι q J) (l : V → Fin q × Option (Fin J)) (ψ : ι → V) : Prop :=
  Function.Injective ψ ∧ (∀ x, ψ x ∈ cls l (c.col x, some (c.rd x)) (c.A (c.col x))) ∧
    ∀ x y, c.H.Adj x y → c.K.Adj (ψ x) (ψ y)

/-- The process succeeds with probability at least `1/2`. -/
theorem Good.success (hc : c.Good) [Nonempty ι] (φ : ι → V) :
    1 / 2 ≤ c.family.tot ∅ φ (fun l ψ => if c.Embeds l.1 ψ then 1 else 0) := by
  have hθ := hc.θ_pos
  let t : ι → ℝ := fun x => 8 / (c.pr (some (c.rd x)) * c.θ)
  have ht : ∀ x, 0 < t x := fun x => div_pos (by norm_num) (mul_pos (hc.pr_pos _) hθ)
  let Φ : {l : V → Fin q × Option (Fin J) // c.GoodLab l} → (ι → V) → ℝ := fun l ψ =>
    ∑ x, t x * c.family.ω l x ψ ^ (2 * c.m)
  have hω : ∀ l x ψ, 0 ≤ c.family.ω l x ψ := hc.family_valid.ω_nonneg
  have h1 : c.family.tot ∅ φ Φ ≤ 1 / 4 := by
    rw [Family.tot_sum]
    calc _ ≤ ∑ x, t x * 4 := by
          refine sum_le_sum fun x _ => ?_
          rw [Family.tot_mul_left]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (hc.tot_big_le φ ∅ x)) (ht x).le
          exact hc.family_valid.tot_mono fun l ψ _ =>
            pow_le_pow_left₀ (hω l x ψ) (le_max_right _ _) _
      _ = 32 * (∑ x, 1 / c.pr (some (c.rd x))) / c.θ := by
          rw [mul_sum, sum_div]
          refine sum_congr rfl fun x _ => ?_
          have := (hc.pr_pos (some (c.rd x))).ne'
          simp only [t]; field_simp; norm_num
      _ ≤ _ := by rw [div_le_iff₀ hθ]; linarith [hc.sparse]
  have h2 : c.family.tot ∅ φ (fun _ _ => 1) = ∑ l, c.family.w l :=
    sum_congr rfl fun l _ => by
      rw [Rules.mean, (hc.family_valid.P_valid l).run_const, mul_one]
  have h3 : c.family.tot ∅ φ (fun _ _ => 1) ≤ c.family.tot ∅ φ
      (fun l ψ => (if c.Embeds l.1 ψ then 1 else 0) + Φ l ψ) := by
    refine hc.family_valid.tot_mono fun l ψ hr => ?_
    have hΦ : 0 ≤ Φ l ψ := sum_nonneg fun x _ => mul_nonneg (ht x).le (pow_nonneg (hω l x ψ) _)
    by_cases h : Φ l ψ ≤ 1
    · rw [ite_eq_left ?_]; · linarith
      have hsp : ∀ x, 128 * (#{w | c.rd w = c.rd x} : ℝ) ≤ c.pr (some (c.rd x)) * c.θ := by
        intro x
        have hpr := hc.pr_pos (some (c.rd x))
        have h4 : (#{w | c.rd w = c.rd x} : ℝ) * (1 / c.pr (some (c.rd x))) ≤
            ∑ x, 1 / c.pr (some (c.rd x)) := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine (sum_le_sum fun w hw => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (filter_subset _ _) fun w _ _ => (one_div_pos.mpr (hc.pr_pos _)).le)
          rw [(mem_filter.mp hw).2]
        have h5 := hc.sparse
        rw [mul_one_div] at h4
        have h6 : 128 * ((#{w | c.rd w = c.rd x} : ℝ) / c.pr (some (c.rd x))) ≤ c.θ := by linarith
        rw [← mul_div_assoc, div_le_iff₀ hpr] at h6
        linarith
      have hsame : ∀ x w, ¬ Disjoint ((c.greedy l.1).T w) ((c.greedy l.1).T x) →
          c.rd w = c.rd x ∧ c.col w = c.col x := by
        intro x w hd
        obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp hd
        have h4 := (mem_cls.mp hv).2.symm.trans (mem_cls.mp hv').2
        simp only [Prod.mk.injEq, Option.some.injEq] at h4
        exact ⟨h4.2, h4.1⟩
      refine (hc.greedy_good l.2).embeds (e := 2 * c.m) (by have := hc.m_pos; omega) (fun x => ?_)
        (fun φ x w hne hd => absurd (part_eq_iff.mpr (hsame x w hd)) hne) hr fun x => ?_
      · have h4 : (#{w | ¬ Disjoint ((c.greedy l.1).T w) ((c.greedy l.1).T x)} : ℝ) ≤
            #{w | c.rd w = c.rd x} := by
          exact_mod_cast card_le_card fun w hw =>
            mem_filter.mpr ⟨mem_univ _, (hsame x w (mem_filter.mp hw).2).1⟩
        have h5 := hsp x
        have h6 : 0 < c.pr (some (c.rd x)) * c.θ := mul_pos (hc.pr_pos _) hθ
        change _ ≤ c.pr (some (c.rd x)) * c.θ / 4 / 2
        linarith
      · have h4 : t x * ∑ w with (c.greedy l.1).part w = (c.greedy l.1).part x,
            c.family.ω l w ψ ^ (2 * c.m) ≤ 1 := by
          refine le_trans ?_ h
          rw [mul_sum]
          refine (sum_le_sum fun w hw => ?_).trans (sum_le_sum_of_subset_of_nonneg
            (filter_subset _ _) fun w _ _ => mul_nonneg (ht w).le (pow_nonneg (hω l w ψ) _))
          have h5 := (part_eq_iff.mp (mem_filter.mp hw).2).1
          simp only [t]; rw [h5]
        have h6 : 0 < c.pr (some (c.rd x)) * c.θ := mul_pos (hc.pr_pos _) hθ
        simp only [t] at h4
        rw [div_mul_eq_mul_div, div_le_one h6] at h4
        change 2 * ∑ w with (c.greedy l.1).part w = (c.greedy l.1).part x,
          c.family.ω l w ψ ^ (2 * c.m) ≤ c.pr (some (c.rd x)) * c.θ / 4
        linarith
    · have h4 : (0 : ℝ) ≤ if c.Embeds l.1 ψ then 1 else 0 := by split_ifs <;> norm_num
      linarith
  rw [Family.tot_add, h2] at h3
  linarith [hc.sum_w.1]

/-- Tests of few images in the process. -/
theorem Good.test_le (hc : c.Good) [Nonempty ι] (φ : ι → V) {r : ℕ} (hr : r ≤ c.m)
    (X : Fin r ↪ ι) {f : (Fin r → V) → ℝ} (hf : ∀ y, 0 ≤ f y) {κ : ℝ} (hκ : 0 < κ) :
    c.family.tot ∅ φ (fun _ ψ => if Inj (ψ ∘ X) then f (ψ ∘ X) else 0) ≤
      (κ * ((2 / (c.ξ * c.n)) ^ r * ∑ y ∈ Fintype.piFinset fun _ : Fin r => c.U, f y ^ 2) +
        (32 / c.ξ ^ 2) ^ (2 * c.m) * (1 + c.m * 4) / κ) / 2 := by
  have h1 := hc.family_valid.tot_le (v := 4) (by norm_num) (hc.tot_big_le φ) ∅
    (J := univ.image X) (F := fun _ ψ => if Inj (ψ ∘ X) then f (ψ ∘ X) else 0)
    (card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact hr))
    (fun _ ψ => by split_ifs; exacts [hf _, le_rfl])
    (fun _ y z h => by
      have : y ∘ X = z ∘ X := funext fun k => h _ (mem_image_of_mem _ (mem_univ k))
      rw [this]) hκ
  refine h1.trans ?_
  have hξ := hc.ξ_pos
  have hn := hc.n_pos
  have h2 := hc.sum_pavg_le X (f := fun y => f y ^ 2) fun y => sq_nonneg _
  rw [← sum_good (c := c)] at h2
  have h3 : ∑ l, c.family.w l * pavg (c.family.P l).T
      (fun ψ => (if Inj (ψ ∘ X) then f (ψ ∘ X) else 0) ^ 2) ≤
      (2 / (c.ξ * c.n)) ^ r * ∑ y ∈ Fintype.piFinset fun _ : Fin r => c.U, f y ^ 2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) (h2.trans ?_)
    · congr 2; ext ψ; split_ifs <;> simp
    · gcongr
      exact Fintype.piFinset_subset _ _ fun k => hc.A_sub _
  have h4 : c.family.Γ = 32 / c.ξ ^ 2 := rfl
  have h5 : c.family.m = c.m := rfl
  rw [h4, h5]
  gcongr

end Core

end

end SudakovDegenerateRamsey
