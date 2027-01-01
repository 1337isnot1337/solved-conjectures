import Conjectures.MinimalSpanningForests.Cluster

/-!
# Two-sided paths in sets of bridges

A set `S` of bridges of a sheet is a set of edges of the dual tree. If it contains no two-sided
infinite path, then its edges can be directed so that at most one edge leaves each triangle: an edge
is directed to the side with the longer paths. This replaces the mass transport to the end of a tree
in Step 1 of the proof of Proposition 5.
-/

open Set

namespace MinimalSpanningForests

/-- There is a path in `S` that starts with the directed edge `μ` and has `n` further edges. -/
def Ln (S : Set Lam) : ℕ → Lam → Prop
  | 0, μ => μ ∈ S
  | n + 1, μ => μ ∈ S ∧ ∃ d, Ln S n (μ * cc d)

variable {S : Set Lam}

lemma Ln.mem {n : ℕ} {μ : Lam} (h : Ln S n μ) : μ ∈ S := by
  cases n
  exacts [h, h.1]

lemma Ln.anti {m n : ℕ} (hmn : m ≤ n) {μ : Lam} (h : Ln S n μ) : Ln S m μ := by
  induction m generalizing n μ with
  | zero => exact h.mem
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨h1, d, h2⟩ := h
    exact ⟨h1, d, ih (by omega) h2⟩

lemma Ln.exists_child {μ : Lam} (h : ∀ n, Ln S n μ) : ∃ d, ∀ n, Ln S n (μ * cc d) := by
  by_contra hcon
  push Not at hcon
  choose N hN using hcon
  obtain ⟨-, d, hd⟩ := h (max (N true) (N false) + 1)
  refine hN d (hd.anti ?_)
  cases d
  exacts [le_max_right _ _, le_max_left _ _]

lemma Ln.exists_path {μ : Lam} (h : ∀ n, Ln S n μ) : ∃ f : ℕ → Bool, ∀ n, μ * wd f n ∈ S := by
  have hstep : ∀ ν : Lam, ∃ d, (∀ n, Ln S n ν) → ∀ n, Ln S n (ν * cc d) := by
    intro ν
    by_cases hν : ∀ n, Ln S n ν
    · obtain ⟨d, hd⟩ := Ln.exists_child hν; exact ⟨d, fun _ ↦ hd⟩
    · exact ⟨true, fun h ↦ (hν h).elim⟩
  choose D hD using hstep
  let g : ℕ → Lam := fun n ↦ Nat.rec μ (fun _ ν ↦ ν * cc (D ν)) n
  have hg : ∀ n, ∀ k, Ln S k (g n) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact hD _ ih
  refine ⟨fun n ↦ D (g n), fun n ↦ ?_⟩
  have e : μ * wd (fun n ↦ D (g n)) n = g n := by
    induction n with
    | zero => exact mul_one _
    | succ n ih => rw [wd, ← mul_assoc, ih]
  rw [e]; exact (hg n 0).mem

/-- The set `S` contains a two-sided infinite path. -/
def TwoSided (S : Set Lam) : Prop := ∃ π : ℤ → Lam, IsPathZ π ∧ ∀ n, π n ∈ S

/-- Infinite paths in both directions form a two-sided path. -/
lemma twoSided_of_Ln (hS : ∀ μ, μ * sg ∈ S ↔ μ ∈ S) {μ : Lam} (h1 : ∀ n, Ln S n μ)
    (h2 : ∀ n, Ln S n (μ * sg)) : TwoSided S := by
  obtain ⟨f, hf⟩ := Ln.exists_path h1
  obtain ⟨g, hg⟩ := Ln.exists_path h2
  let π : ℤ → Lam := fun n ↦ Int.casesOn n (fun n ↦ μ * wd f n) fun n ↦ μ * sg * wd g (n + 1) * sg
  have hstep : ∀ n, ∃ d, π (n + 1) = π n * cc d := by
    have hback : ∀ n, μ * sg * wd g (n + 1) * sg * cc (!(g n)) = μ * sg * wd g n * sg := by
      intro n
      have c : cc (g n) * (sg * cc (!(g n))) = sg := by rw [← mul_assoc]; exact cc_sg_not _
      rw [wd]; simp only [mul_assoc, c]
    rintro (n | n)
    · exact ⟨f n, (mul_assoc μ (wd f n) (cc (f n))).symm⟩
    · refine ⟨!(g n), ?_⟩
      refine Eq.trans ?_ (hback n).symm
      cases n with
      | zero =>
        change μ * wd f 0 = μ * sg * wd g 0 * sg
        rw [wd, wd, mul_one, mul_one, mul_assoc, sg_mul_sg, mul_one]
      | succ n => rfl
  refine ⟨π, fun n ↦ ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hstep n
    cases d
    exacts [Or.inr hd, Or.inl hd]
  · rintro (n | n)
    · exact hf n
    · exact (hS _).2 (hg (n + 1))

/-- The directed edge `μ` of `S` points to the side with the longer paths. -/
def Out (S : Set Lam) (μ : Lam) : Prop := μ ∈ S ∧ ∀ n, Ln S n (μ * sg) → Ln S n μ

lemma out_or (hS : ∀ μ, μ * sg ∈ S ↔ μ ∈ S) {μ : Lam} (h : μ ∈ S) : Out S μ ∨ Out S (μ * sg) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  unfold Out at h1 h2
  push Not at h1 h2
  obtain ⟨m, h3, h4⟩ := h1 h
  obtain ⟨n, h5, h6⟩ := h2 ((hS μ).2 h)
  rw [mul_assoc, sg_mul_sg, mul_one] at h5
  rcases le_total m n with hmn | hmn
  exacts [h4 (h5.anti hmn), h6 (h3.anti hmn)]

/-- If `S` contains no two-sided infinite path then at most one edge leaves a triangle. -/
lemma out_unique (hS : ∀ μ, μ * sg ∈ S ↔ μ ∈ S) (hT : ¬ TwoSided S) (μ : Lam) {i j : Fin 3}
    (hij : i ≠ j) (h1 : Out S (μ * Tr i * sg)) (h2 : Out S (μ * Tr j * sg)) : False := by
  have hnext : ∀ i j : Fin 3, i ≠ j → μ * Tr i ∈ S → ∀ n, Ln S n (μ * Tr j * sg) →
      Ln S (n + 1) (μ * Tr i) := by
    intro i j hij hi n hn
    obtain ⟨d, hd⟩ : ∃ d, Tr (j - i) * sg = cc d := by
      have : ∀ i j : Fin 3, i ≠ j → j - i = 1 ∨ j - i = 2 := by decide
      rcases this i j hij with h | h <;> rw [h]
      · exact ⟨false, ta_mul_sg⟩
      · exact ⟨true, ta_sq_mul_sg⟩
    refine ⟨hi, d, ?_⟩
    rw [← hd, ← Tr_inv_mul, mul_assoc μ, mul_assoc, mul_inv_cancel_left, ← mul_assoc]; exact hn
  have e : ∀ i, μ * Tr i * sg * sg = μ * Tr i := fun i ↦ by rw [mul_assoc _ sg, sg_mul_sg, mul_one]
  have hi : μ * Tr i ∈ S := (hS _).1 h1.1
  have hj : μ * Tr j ∈ S := (hS _).1 h2.1
  have step : ∀ n, Ln S n (μ * Tr j * sg) → Ln S (n + 1) (μ * Tr j * sg) := fun n hn ↦ by
    have h3 := hnext i j hij hi n hn
    have h4 := h1.2 (n + 1) (by rw [e]; exact h3)
    have h5 := hnext j i hij.symm hj _ h4
    exact (h2.2 _ (by rw [e]; exact h5)).anti (by omega)
  have hall : ∀ n, Ln S n (μ * Tr j * sg) := by
    intro n
    induction n with
    | zero => exact h2.1
    | succ n ih => exact step n ih
  have h6 : ∀ n, Ln S n (μ * Tr i) := fun n ↦ (hnext i j hij hi n (hall n)).anti (by omega)
  exact hT (twoSided_of_Ln hS h6 fun n ↦ h1.2 n (by rw [e]; exact h6 n))

/-! ## Translations and measurability -/

lemma Ln_left (ν : Lam) (n : ℕ) (μ : Lam) : Ln {μ | ν * μ ∈ S} n μ ↔ Ln S n (ν * μ) := by
  induction n generalizing μ with
  | zero => rfl
  | succ n ih =>
    refine and_congr .rfl (exists_congr fun d ↦ ?_)
    rw [ih, mul_assoc]

lemma Out_left (ν μ : Lam) : Out {μ | ν * μ ∈ S} μ ↔ Out S (ν * μ) := by
  refine and_congr .rfl (forall_congr' fun n ↦ ?_)
  rw [Ln_left, Ln_left, mul_assoc]

lemma measurableSet_Out {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Set Lam}
    (h : ∀ μ, MeasurableSet {ω | μ ∈ S ω}) (μ : Lam) : MeasurableSet {ω | Out (S ω) μ} := by
  have hL : ∀ n μ, MeasurableSet {ω | Ln (S ω) n μ} := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro μ
      have : {ω | Ln (S ω) (n + 1) μ} = {ω | μ ∈ S ω} ∩ ⋃ d, {ω | Ln (S ω) n (μ * cc d)} := by
        ext ω; rw [mem_inter_iff, mem_iUnion]; rfl
      rw [this]; exact (h μ).inter (.iUnion fun d ↦ ih _)
  have : {ω | Out (S ω) μ} =
      {ω | μ ∈ S ω} ∩ ⋂ n, ({ω | Ln (S ω) n (μ * sg)}ᶜ ∪ {ω | Ln (S ω) n μ}) := by
    ext ω
    rw [mem_inter_iff, mem_iInter]
    exact and_congr .rfl (forall_congr' fun n ↦ imp_iff_not_or)
  rw [this]
  exact (h μ).inter (.iInter fun n ↦ (hL n (μ * sg)).compl.union (hL n μ))

end MinimalSpanningForests
