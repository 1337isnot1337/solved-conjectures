import Conjectures.MinimalSpanningForests.ClosedPaths

/-!
# The lower bound for the uniqueness threshold

For `p < 1 / 2` the closed bridges of a sheet contain two-sided infinite paths of the dual tree, and
they separate vertices of the sheet that are far apart with probability close to one. So there is
no `p < 1 / 2` for which there is almost surely exactly one infinite cluster. This is the lower
bound in Lemma 4 (d). The argument works for each `p < 1 / 2` directly and does not use the
monotonicity of uniqueness.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

/-! ## The corridor -/

/-- Two steps along the corridor. -/
def co2 : Lam := c₁ * c₂

/-- The bridges of the separating path at the beginning of the corridor. -/
def Qp : Set Lam := {μ | μ = c₁ ∨ μ = c₁ * sg} ∪ ((c₂ * ·) '' {ν | Cl ν} ∪ (c₁ * c₁ * ·) '' {ν | Cl ν})

lemma co2_mul_mem {μ : Lam} (h : Cl μ) : co2 * μ ∈ Bd := by
  rw [co2, mul_assoc]; exact c₁_mul_mem (.of_mem (c₂_mul_mem h))

lemma co2_pow_cl (k : ℕ) {μ : Lam} (h : Cl μ) : Cl (co2 ^ k * μ) := by
  induction k with
  | zero => rwa [pow_zero, one_mul]
  | succ k ih => rw [pow_succ', mul_assoc]; exact .of_mem (co2_mul_mem ih)

lemma Qp_sub {μ : Lam} (h : μ ∈ Qp) : μ ∈ Bd := by
  rcases h with (rfl | rfl) | ⟨ν, hν, rfl⟩ | ⟨ν, hν, rfl⟩
  · have := c₁_mul_mem cl_one; rwa [mul_one] at this
  · exact c₁_mul_mem cl_sg
  · exact c₂_mul_mem hν
  · dsimp only; rw [mul_assoc]; exact c₁_mul_mem (.of_mem (c₁_mul_mem hν))

lemma Qp_mul_sg {μ : Lam} (h : μ ∈ Qp) : μ * sg ∈ Qp := by
  rcases h with (rfl | rfl) | ⟨ν, hν, rfl⟩ | ⟨ν, hν, rfl⟩
  · exact Or.inl (Or.inr rfl)
  · rw [mul_assoc, sg_mul_sg, mul_one]; exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inl ⟨_, Cl.mul_sg hν, (mul_assoc _ _ _).symm⟩)
  · exact Or.inr (Or.inr ⟨_, Cl.mul_sg hν, (mul_assoc _ _ _).symm⟩)

/-- The bridges beyond the next two steps of the corridor do not belong to the path. -/
lemma co2_ne_Qp {μ ν : Lam} (hμ : Cl μ) (hν : ν ∈ Qp) : co2 * μ ≠ ν := by
  rintro rfl
  rcases hν with (h | h) | ⟨ν, hν, h⟩ | ⟨ν, hν, h⟩
  · rw [co2, mul_assoc, mul_eq_left] at h
    have := c₂_mul_mem hμ; rw [h] at this; exact one_notMem_Bd this
  · rw [co2, mul_assoc] at h
    have h := mul_left_cancel h
    have := c₂_mul_mem hμ; rw [h] at this; exact sg_notMem_Bd this
  · dsimp only at h
    rw [co2, mul_assoc] at h
    exact c₁_ne_c₂ (.of_mem (c₂_mul_mem hμ)) hν h.symm
  · dsimp only at h
    rw [co2, mul_assoc, mul_assoc] at h
    exact c₁_ne_c₂ hν hμ (mul_left_cancel h)

/-- The bridge that is crossed between two steps does not belong to the path further along. -/
lemma S_ne (k : ℕ) {ν : Lam} (hν : ν ∈ Qp) : c₁ * c₁ ≠ co2 ^ (k + 1) * ν := by
  intro h
  rw [pow_succ', co2, mul_assoc, mul_assoc, mul_right_inj] at h
  exact c₁_ne_c₂ cl_one (co2_pow_cl k (.of_mem (Qp_sub hν))) (by rw [mul_one]; exact h)

/-! ## The separating path -/

lemma cc_sg_cc (d : Bool) : cc (!d) * sg * cc (!d) = cc d := by
  have h3 : ta * ta * ta = 1 := ta_cube
  cases d
  · change c₁ * sg * c₁ = c₂
    rw [← ta_sq_mul_sg, ← ta_mul_sg, mul_assoc (ta * ta), sg_mul_sg, mul_one]
    calc ta * ta * (ta * ta * sg) = ta * ta * ta * ta * sg := by group
      _ = _ := by rw [h3, one_mul]
  · change c₂ * sg * c₂ = c₁
    rw [← ta_sq_mul_sg, ← ta_mul_sg, mul_assoc ta, sg_mul_sg, mul_one, mul_assoc]

lemma cc_sg_not (d : Bool) : cc d * sg * cc (!d) = sg := by
  cases d
  · change c₂ * sg * c₁ = sg
    rw [← ta_sq_mul_sg, ← ta_mul_sg, mul_assoc ta, sg_mul_sg, mul_one, ← mul_assoc, ← mul_assoc,
      ta_cube, one_mul]
  · change c₁ * sg * c₂ = sg
    rw [← ta_sq_mul_sg, ← ta_mul_sg, mul_assoc (ta * ta), sg_mul_sg, mul_one, ← mul_assoc,
      ta_cube, one_mul]

/-- The two-sided path that enters along `f'`, crosses the corridor after `e` and leaves along
`f`. -/
def pth (e : Lam) (f f' : ℕ → Bool) : ℤ → Lam
  | .ofNat n => e * (c₂ * wd f n)
  | .negSucc 0 => e * (c₁ * sg)
  | .negSucc (k + 1) => e * (c₁ * c₁ * (wd f' k * sg))

lemma pth_isPath (e : Lam) (f f' : ℕ → Bool) : IsPathZ (pth e f f') := by
  have hcc : ∀ d μ, μ * cc d = μ * c₁ ∨ μ * cc d = μ * c₂ := fun d μ ↦ by
    cases d
    exacts [Or.inr rfl, Or.inl rfl]
  intro n
  match n with
  | .ofNat n =>
    have e1 : pth e f f' (Int.ofNat n + 1) = pth e f f' (.ofNat n) * cc (f n) := by
      change e * (c₂ * (wd f n * cc (f n))) = e * (c₂ * wd f n) * cc (f n)
      simp only [mul_assoc]
    rw [e1]; exact hcc _ _
  | .negSucc 0 =>
    left
    change e * (c₂ * 1) = e * (c₁ * sg) * c₁
    have : c₁ * sg * c₁ = c₂ := cc_sg_cc false
    rw [mul_one, mul_assoc, this]
  | .negSucc 1 =>
    right
    change e * (c₁ * sg) = e * (c₁ * c₁ * (1 * sg)) * c₂
    have : c₁ * sg * c₂ = sg := cc_sg_not true
    rw [one_mul]
    calc e * (c₁ * sg) = e * c₁ * (c₁ * sg * c₂) := by rw [this, mul_assoc]
      _ = _ := by simp only [mul_assoc]
  | .negSucc (k + 2) =>
    have e1 : pth e f f' (Int.negSucc (k + 2) + 1) = pth e f f' (.negSucc (k + 2)) * cc (!f' k) := by
      change e * (c₁ * c₁ * (wd f' k * sg)) = e * (c₁ * c₁ * (wd f' k * cc (f' k) * sg)) * cc (!f' k)
      calc e * (c₁ * c₁ * (wd f' k * sg)) =
            e * (c₁ * c₁ * (wd f' k * (cc (f' k) * sg * cc (!f' k)))) := by rw [cc_sg_not]
        _ = _ := by simp only [mul_assoc]
    rw [e1]; exact hcc _ _

lemma wd_cl' (f : ℕ → Bool) (n : ℕ) : Cl (wd f n) := by
  have := wd_cl f n cl_one; rwa [mul_one] at this

lemma pth_mem (e : Lam) (f f' : ℕ → Bool) (n : ℤ) : ∃ ν ∈ Qp, pth e f f' n = e * ν := by
  match n with
  | .ofNat n => exact ⟨_, Or.inr (Or.inl ⟨_, wd_cl' f n, rfl⟩), rfl⟩
  | .negSucc 0 => exact ⟨_, Or.inl (Or.inr rfl), rfl⟩
  | .negSucc (k + 1) => exact ⟨_, Or.inr (Or.inr ⟨_, Cl.mul_sg (wd_cl' f' k), rfl⟩), rfl⟩

lemma pathEdges_pth {e : Lam} {f f' : ℕ → Bool} {μ : Lam} (h : μ ∈ pathEdges (pth e f f')) :
    ∃ ν ∈ Qp, μ = e * ν := by
  obtain ⟨n, h⟩ := h
  obtain ⟨ν, hν, h'⟩ := pth_mem e f f' n
  rcases h with rfl | rfl
  · exact ⟨ν, hν, h'⟩
  · exact ⟨_, Qp_mul_sg hν, by rw [h', mul_assoc]⟩

variable {B : Type} [Group B] {p : ℝ}

/-- The bridge after the `i`-th step of the corridor is closed, and infinite paths of closed bridges
leave on both sides of it. -/
def Zc (B : Type) [Group B] (p : ℝ) (i : ℕ) : Set (Om B) :=
  {ω | p < (ω (bE (mv 1 (co2 ^ i * c₁))) : ℝ)} ∩
    (SI p (mv 1 (co2 ^ i * c₂)) ∩ SI p (mv 1 (co2 ^ i * (c₁ * c₁))))

lemma bE_mul_sg (x : Gam B) (μ : Lam) : (bE (mv x (μ * sg)) : (Gr B).edgeSet) = bE (mv x μ) := by
  refine Subtype.ext ?_
  change s(mv x (μ * sg), mv x (μ * sg) * brg) = s(mv x μ, mv x μ * brg)
  rw [mul_brg_eq, mul_brg_eq, mv_mv, mv_mv, mul_assoc, sg_mul_sg, mul_one]
  exact Sym2.eq_swap

/-- The vertices of the corridor. -/
noncomputable def vc (B : Type) [Group B] (i : ℕ) : Gam B := mv 1 (co2 ^ i)

/-- On `Zc B p i` the corridor is cut after the step `i`. -/
theorem not_reachable_of_Zc {ω : Om B} {i m n : ℕ} (h : ω ∈ Zc B p i) (h1 : m ≤ i) (h2 : i < n) :
    ¬ (openGraph ω p).Reachable (vc B m) (vc B n) := by
  obtain ⟨z1, ⟨z2, z3⟩, z4, z5⟩ := h
  obtain ⟨f, hf⟩ := Surv.exists_path z3
  obtain ⟨f', hf'⟩ := Surv.exists_path z5
  have hf0 : ∀ n, p < (ω (bE (mv 1 (co2 ^ i * (c₂ * wd f n)))) : ℝ) := by
    intro n
    rw [← mul_assoc]
    cases n with
    | zero => rw [wd, mul_one]; exact z2
    | succ n => have := hf n; rwa [mv_mv] at this
  have hf0' : ∀ n, p < (ω (bE (mv 1 (co2 ^ i * (c₁ * c₁ * wd f' n)))) : ℝ) := by
    intro n
    rw [← mul_assoc]
    cases n with
    | zero => rw [wd, mul_one]; exact z4
    | succ n => have := hf' n; rwa [mv_mv] at this
  obtain ⟨side, s1, s2⟩ := (pth_isPath (co2 ^ i) f f').exists_cut
  have hcl : ∀ μ, ¬ (side (μ * sg) ↔ side μ) → p < (ω (bE (mv (1 : Gam B) μ)) : ℝ) := by
    intro μ hμ
    rw [s2, not_not] at hμ
    have hn : ∀ n, p < (ω (bE (mv (1 : Gam B) (pth (co2 ^ i) f f' n))) : ℝ) := by
      intro n
      match n with
      | .ofNat n => exact hf0 n
      | .negSucc 0 =>
        change p < (ω (bE (mv (1 : Gam B) (co2 ^ i * (c₁ * sg)))) : ℝ)
        rw [← mul_assoc, bE_mul_sg]; exact z1
      | .negSucc (k + 1) =>
        change p < (ω (bE (mv (1 : Gam B) (co2 ^ i * (c₁ * c₁ * (wd f' k * sg))))) : ℝ)
        rw [← mul_assoc, ← mul_assoc, bE_mul_sg, mul_assoc]; exact hf0' k
    obtain ⟨n, rfl | rfl⟩ := hμ
    · exact hn n
    · rw [bE_mul_sg]; exact hn n
  -- the side changes between two steps exactly if the crossed bridge is on the path
  have hstep : ∀ j, (side (co2 ^ (j + 1)) ↔ side (co2 ^ j)) ↔
      co2 ^ j * (c₁ * c₁) ∉ pathEdges (pth (co2 ^ i) f f') := by
    intro j
    rw [← s2]
    have e1 : side (co2 ^ j * (c₁ * c₁)) ↔ side (co2 ^ j) := by
      refine side_congr s1 (cu_eq.2 ⟨2, ?_⟩)
      rw [mul_assoc, c₁]; group
    have e2 : side (co2 ^ j * (c₁ * c₁) * sg) ↔ side (co2 ^ (j + 1)) := by
      refine side_congr s1 (cu_eq.2 ⟨-1, ?_⟩)
      have : c₁ * sg * c₁ = c₂ := cc_sg_cc false
      rw [zpow_neg_one, pow_succ, co2, ← this, c₁]; simp only [mul_assoc]
    rw [e1, e2]
  have hsd : ¬ (side (co2 ^ m) ↔ side (co2 ^ n)) := by
    have a1 : side (co2 ^ i) ↔ side (co2 ^ m) := by
      have : ∀ k, m + k ≤ i → (side (co2 ^ (m + k)) ↔ side (co2 ^ m)) := by
        intro k
        induction k with
        | zero => exact fun _ ↦ .rfl
        | succ k ih =>
          intro hk
          refine ((hstep (m + k)).2 fun hmem ↦ ?_).trans (ih (by omega))
          obtain ⟨ν, hν, e⟩ := pathEdges_pth hmem
          obtain ⟨r, rfl⟩ : ∃ r, i = m + k + (r + 1) := ⟨i - (m + k) - 1, by omega⟩
          rw [pow_add _ (m + k), mul_assoc, mul_right_inj] at e
          exact S_ne r hν e
      have := this (i - m) (by omega)
      rwa [Nat.add_sub_cancel' h1] at this
    have a2 : side (co2 ^ n) ↔ side (co2 ^ (i + 1)) := by
      have : ∀ k, (side (co2 ^ (i + 1 + k)) ↔ side (co2 ^ (i + 1))) := by
        intro k
        induction k with
        | zero => exact .rfl
        | succ k ih =>
          refine ((hstep (i + 1 + k)).2 fun hmem ↦ ?_).trans ih
          obtain ⟨ν, hν, e⟩ := pathEdges_pth hmem
          rw [add_assoc, pow_add _ i, mul_assoc, mul_right_inj, pow_add, pow_one, mul_assoc] at e
          have hcl : Cl (c₁ * c₁) := by
            have := c₁_mul_mem (.of_mem (c₁_mul_mem cl_one)); rw [mul_one] at this
            exact .of_mem this
          exact co2_ne_Qp (co2_pow_cl k hcl) hν e
      have := this (n - (i + 1))
      rwa [Nat.add_sub_cancel' h2] at this
    have a3 : ¬ (side (co2 ^ (i + 1)) ↔ side (co2 ^ i)) := by
      rw [hstep, not_not]
      refine ⟨Int.negSucc 1, Or.inr ?_⟩
      change _ = co2 ^ i * (c₁ * c₁ * (1 * sg)) * sg
      rw [one_mul, mul_assoc, mul_assoc (c₁ * c₁), sg_mul_sg, mul_one]
    rw [← a1, a2]; exact fun h ↦ a3 h.symm
  intro hr
  have := sd_reachable (1 : Gam B) s1 hcl hr
  rw [vc, vc, sd_mv 1 s1, sd_mv 1 s1] at this
  exact hsd this

/-! ## Independence along the corridor -/

lemma Zc_dependsOn (i : ℕ) : DependsOn (· ∈ Zc B p i) (bs (1 : Gam B) ((co2 ^ i * ·) '' Qp)) := by
  intro ω ω' h
  refine propext (and_congr ?_ (and_congr ?_ ?_))
  · refine (closed_dependsOn (mv 1 (co2 ^ i * c₁)) fun e he ↦ h e ?_).to_iff
    rw [mem_singleton_iff.1 he]; exact ⟨_, ⟨_, Or.inl (Or.inl rfl), rfl⟩, rfl⟩
  · refine (SI_dependsOn (mv 1 (co2 ^ i * c₂)) fun e he ↦ h e ?_).to_iff
    rw [bs_mv] at he
    refine image_mono ?_ he
    rintro _ ⟨ν, hν, rfl⟩
    exact ⟨_, Or.inr (Or.inl ⟨ν, hν, rfl⟩), (mul_assoc _ _ _).symm⟩
  · refine (SI_dependsOn (mv 1 (co2 ^ i * (c₁ * c₁))) fun e he ↦ h e ?_).to_iff
    rw [bs_mv] at he
    refine image_mono ?_ he
    rintro _ ⟨ν, hν, rfl⟩
    exact ⟨_, Or.inr (Or.inr ⟨ν, hν, rfl⟩), (mul_assoc _ _ _).symm⟩

lemma Qp_translate_ne {i j : ℕ} (h : i < j) {μ ν : Lam} (hμ : μ ∈ Qp) (hν : ν ∈ Qp) :
    co2 ^ i * μ ≠ co2 ^ j * ν := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
  rw [pow_add, mul_assoc, Ne, mul_right_inj, pow_succ', mul_assoc]
  exact fun e ↦ co2_ne_Qp (co2_pow_cl k (.of_mem (Qp_sub hν))) hμ e.symm

variable [Finite B]

lemma measurableSet_Zc (i : ℕ) : MeasurableSet (Zc B p i) :=
  (measurableSet_closed _).inter ((measurableSet_SI _).inter (measurableSet_SI _))

/-- The bound for the probability of a cut. -/
noncomputable def zet (p : ℝ) : ℝ := (1 - p) * ((1 - p) * surv p) ^ 2

lemma Zc_real_ge (h0 : 0 ≤ p) (h1 : p < 1 / 2) (i : ℕ) :
    zet p ≤ (law (Gr B)).real (Zc B p i) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hs : 0 ≤ surv p := div_nonneg (by linarith) (by positivity)
  have hclsg : ∀ ν, Cl ν → Cl (ν * sg) := fun _ ↦ Cl.mul_sg
  have d1 : Disjoint (bs (mv (1 : Gam B) (co2 ^ i * c₂)) {ν | Cl ν})
      (bs (mv (1 : Gam B) (co2 ^ i * (c₁ * c₁))) {ν | Cl ν}) := by
    rw [bs_mv, bs_mv]
    refine bs_disjoint _ ?_ ?_
    · rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ h
      simp only [mul_assoc, mul_right_inj] at h
      exact c₁_ne_c₂ (.of_mem (c₁_mul_mem hν)) hμ h.symm
    · rintro _ ⟨ν, hν, rfl⟩; exact ⟨_, hclsg ν hν, (mul_assoc _ _ _).symm⟩
  have d2 : Disjoint {(bE (mv (1 : Gam B) (co2 ^ i * c₁)) : (Gr B).edgeSet)}
      (bs (mv (1 : Gam B) (co2 ^ i * c₂)) {ν | Cl ν} ∪
        bs (mv (1 : Gam B) (co2 ^ i * (c₁ * c₁))) {ν | Cl ν}) := by
    rw [disjoint_singleton_left, bs_mv, bs_mv]
    rintro (⟨_, ⟨μ, hμ, rfl⟩, h⟩ | ⟨_, ⟨μ, hμ, rfl⟩, h⟩)
    · rcases bE_mv_inj h with h | h
      · simp only [mul_assoc, mul_right_inj] at h
        exact c₁_ne_c₂ cl_one hμ (by rw [mul_one]; exact h.symm)
      · simp only [mul_assoc, mul_right_inj] at h
        exact c₁_ne_c₂ cl_sg hμ h.symm
    · have hb := c₁_mul_mem hμ
      rcases bE_mv_inj h with h | h
      · simp only [mul_assoc, mul_right_inj, mul_eq_left] at h
        rw [h] at hb; exact one_notMem_Bd hb
      · simp only [mul_assoc, mul_right_inj] at h
        rw [h] at hb; exact sg_notMem_Bd hb
  rw [Zc, real_inter d2 (measurableSet_closed _) ((measurableSet_SI _).inter (measurableSet_SI _))
    (closed_dependsOn _) ?_, real_inter d1 (measurableSet_SI _) (measurableSet_SI _)
    (SI_dependsOn _) (SI_dependsOn _), real_closed h0 (by linarith), zet, pow_two]
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (SI_real_ge h0 h1 _) (SI_real_ge h0 h1 _)
      (by positivity) measureReal_nonneg) hq
  · intro ω ω' h
    exact propext (and_congr (SI_dependsOn _ fun e he ↦ h e (Or.inl he)).to_iff
      (SI_dependsOn _ fun e he ↦ h e (Or.inr he)).to_iff)

/-- There is no cut in `n` consecutive steps with probability at most `(1 - ζ) ^ n`. -/
lemma no_cut_le (h0 : 0 ≤ p) (h1 : p < 1 / 2) (m n : ℕ) :
    (law (Gr B)).real {ω | ∀ i, m ≤ i → i < m + n → ω ∉ Zc B p i} ≤ (1 - zet p) ^ n := by
  have hz : zet p ≤ 1 := (Zc_real_ge (B := B) h0 h1 0).trans measureReal_le_one
  have hm : ∀ n, MeasurableSet {ω | ∀ i, m ≤ i → i < m + n → ω ∉ Zc B p i} := fun n ↦ by
    have : {ω | ∀ i, m ≤ i → i < m + n → ω ∉ Zc B p i} =
        ⋂ i, ⋂ (_ : m ≤ i), ⋂ (_ : i < m + n), (Zc B p i)ᶜ := by ext; simp
    rw [this]
    exact .iInter fun i ↦ .iInter fun _ ↦ .iInter fun _ ↦ (measurableSet_Zc i).compl
  induction n with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ n ih =>
    have e : {ω | ∀ i, m ≤ i → i < m + (n + 1) → ω ∉ Zc B p i} =
        {ω | ∀ i, m ≤ i → i < m + n → ω ∉ Zc B p i} ∩ (Zc B p (m + n))ᶜ := by
      ext ω
      refine ⟨fun h ↦ ⟨fun i h1 h2 ↦ h i h1 (by omega), h _ (by omega) (by omega)⟩,
        fun h i h1 h2 ↦ ?_⟩
      rcases Nat.lt_or_ge i (m + n) with h3 | h3
      · exact h.1 i h1 h3
      · obtain rfl : i = m + n := by omega
        exact h.2
    have hdis : Disjoint (bs (1 : Gam B) (⋃ i ∈ {i | i < m + n}, (co2 ^ i * ·) '' Qp))
        (bs (1 : Gam B) ((co2 ^ (m + n) * ·) '' Qp)) := by
      refine bs_disjoint _ ?_ ?_
      · intro μ hμ
        obtain ⟨i, hi, ⟨μ', hμ', rfl⟩⟩ := mem_iUnion₂.1 hμ
        rintro _ ⟨ν, hν, rfl⟩
        exact Qp_translate_ne hi hμ' hν
      · rintro _ ⟨ν, hν, rfl⟩; exact ⟨_, Qp_mul_sg hν, (mul_assoc _ _ _).symm⟩
    rw [e, real_inter hdis (hm n) (measurableSet_Zc _).compl ?_ ?_, pow_succ]
    · refine mul_le_mul ih ?_ measureReal_nonneg (pow_nonneg (by linarith) _)
      rw [measureReal_compl (measurableSet_Zc _), probReal_univ]
      linarith [Zc_real_ge (B := B) h0 h1 (m + n)]
    · intro ω ω' h
      refine propext (forall_congr' fun i ↦ forall_congr' fun _ ↦ forall_congr' fun hi ↦
        not_congr (Zc_dependsOn i fun e he ↦ h e ?_).to_iff)
      exact image_mono (subset_iUnion₂_of_subset i hi subset_rfl) he
    · intro ω ω' h
      exact propext (not_congr (Zc_dependsOn _ h).to_iff)

lemma reach_le (h0 : 0 ≤ p) (h1 : p < 1 / 2) (m n : ℕ) :
    (law (Gr B)).real {ω | (openGraph ω p).Reachable (vc B m) (vc B (m + n))} ≤
      (1 - zet p) ^ n := by
  refine (measureReal_mono ?_).trans (no_cut_le (B := B) h0 h1 m n)
  intro ω h i h2 h3 hi
  exact not_reachable_of_Zc hi h2 h3 h

/-- A form of the second Bonferroni inequality. -/
lemma sum_le_one_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i)) {h δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∀ i, h ≤ μ.real (E i))
    (h2 : ∀ i j, i < j → μ.real (E i ∩ E j) ≤ δ) (n : ℕ) :
    n * h ≤ μ.real (⋃ i ∈ Finset.range n, E i) + n ^ 2 * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ⋃ i ∈ Finset.range (n + 1), E i = E n ∪ ⋃ i ∈ Finset.range n, E i := by
      rw [Finset.range_add_one, Finset.set_biUnion_insert]
    have h3 := measureReal_union_add_inter (μ := μ) (s := E n)
      (Finset.measurableSet_biUnion (Finset.range n) fun i _ ↦ hE i) (measure_ne_top _ _)
      (measure_ne_top _ _)
    have h4 : μ.real (E n ∩ ⋃ i ∈ Finset.range n, E i) ≤ n * δ := by
      rw [inter_iUnion₂]
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ δ fun i hi ↦ ?_).trans ?_
      · rw [inter_comm]; exact h2 i n (Finset.mem_range.1 hi)
      · rw [Finset.card_range, nsmul_eq_mul]
    rw [e]
    have := h1 n
    push_cast
    nlinarith

/-- The lower bound in **Lemma 4 (d)**: for `p < 1 / 2` it is not true that there is almost surely
exactly one infinite cluster. -/
theorem not_UIC_of_lt (h1 : p < 1 / 2) : ¬ UIC B p := by
  intro hU
  by_cases h0 : 0 ≤ p
  swap
  · obtain ⟨ω, h⟩ := hU.exists
    obtain ⟨⟨x, hx⟩, -⟩ := oneInfinite_iff.1 h
    refine hx ((finite_singleton x).subset fun y hy ↦ ?_)
    refine reach_induction (P := fun y ↦ y = x) (fun a b hab _ ↦ ?_) hy rfl
    exact (h0 ((ω _).2.1.trans hab.2)).elim
  let I : Gam B → Set (Om B) := fun x ↦ {ω | {y | (openGraph ω p).Reachable x y}.Infinite}
  have hinf : ∀ x, MeasurableSet (I x) := fun x ↦
    measurableSet_infinite fun y ↦ measurableSet_reachable (measurableSet_openAdj p) x y
  have hshift : ∀ x : Gam B, law (Gr B) (I x) = law (Gr B) (I 1) := by
    intro x
    rw [← law_shift (tr x) (I 1)]
    congr 1; ext ω
    have hr : ∀ y, (openGraph (shift (tr x) ω) p).Reachable 1 y ↔
        (openGraph ω p).Reachable (x * 1) (x * y) := fun y ↦ by
      have := hg_shift_reachable x (R := univ) (R' := univ) (by simp) ω p 1 y
      rwa [hg_univ, hg_univ] at this
    have e : {y | (openGraph ω p).Reachable x y} =
        (x * ·) '' {y | (openGraph (shift (tr x) ω) p).Reachable 1 y} := by
      ext y
      constructor
      · intro hy
        refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left _ _⟩
        change (openGraph (shift (tr x) ω) p).Reachable 1 _
        rw [hr, mul_one, mul_inv_cancel_left]; exact hy
      · rintro ⟨y, hy, rfl⟩
        have hy := (hr y).1 hy
        rwa [mul_one] at hy
    change {y | (openGraph ω p).Reachable x y}.Infinite ↔
      {y | (openGraph (shift (tr x) ω) p).Reachable 1 y}.Infinite
    rw [e, infinite_image_iff (mul_right_injective x).injOn]
  have hpos : 0 < (law (Gr B)).real (I 1) := by
    refine ENNReal.toReal_pos (fun h ↦ ?_) (measure_ne_top _ _)
    have h2 : ∀ᵐ ω ∂law (Gr B), ∀ x, ω ∉ I x := ae_all_iff.2 fun x ↦ by
      rw [ae_iff]; simpa using (hshift x).trans h
    obtain ⟨ω, h3, h4⟩ := (hU.and h2).exists
    obtain ⟨⟨x, hx⟩, -⟩ := oneInfinite_iff.1 h3
    exact h4 x hx
  have hz : 0 < zet p := by
    have h2 : 0 < 1 - p := by linarith
    have h3 : 0 < surv p := div_pos (by linarith) (by positivity)
    unfold zet; positivity
  have hz1 : zet p ≤ 1 := (Zc_real_ge (B := B) h0 h1 0).trans measureReal_le_one
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (law (Gr B)).real (I 1))
  rw [div_lt_iff₀ hpos] at hn
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / ((n : ℝ) ^ 2 + 1) by positivity)
    (show 1 - zet p < 1 by linarith)
  have hδ : 0 ≤ (1 - zet p) ^ K := pow_nonneg (by linarith) _
  have key := sum_le_one_add (law (Gr B)) (fun i ↦ I (vc B (K * i))) (fun i ↦ hinf _) hδ
    (h := (law (Gr B)).real (I 1)) (fun i ↦ le_of_eq (congrArg ENNReal.toReal (hshift _).symm))
    (fun i j hij ↦ ?_) n
  · have h3 : (law (Gr B)).real (⋃ i ∈ Finset.range n, I (vc B (K * i))) ≤ 1 := measureReal_le_one
    have h4 : (n : ℝ) ^ 2 * (1 - zet p) ^ K ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at hK
      nlinarith
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - i - 1, by omega⟩
    have e : K * (i + 1 + k) = K * i + (K + K * k) := by ring
    rw [e]
    refine le_trans ?_ ((reach_le (B := B) h0 h1 (K * i) (K + K * k)).trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_add_right _ _)))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hU] with ω h ⟨h5, h6⟩
    exact (oneInfinite_iff.1 h).2 _ _ h5 h6

end MinimalSpanningForests
