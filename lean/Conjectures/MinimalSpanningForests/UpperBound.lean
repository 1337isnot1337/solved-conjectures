import Conjectures.MinimalSpanningForests.Ergodic

/-!
# The upper bound for the uniqueness threshold

For `p ≥ 59 / 100` there is almost surely no infinite path of separating bridges, so `a(p) = 0` and
there is exactly one infinite cluster. This is the upper bound in Lemma 4 (d).
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

/-- The element of the modular group that belongs to a finite sequence of turns. -/
def wd (f : ℕ → Bool) : ℕ → Lam
  | 0 => 1
  | n + 1 => wd f n * cc (f n)

lemma wd_add (f : ℕ → Bool) (m k : ℕ) : wd f (m + k) = wd f m * wd (fun i ↦ f (m + i)) k := by
  induction k with
  | zero => exact (mul_one _).symm
  | succ k ih => rw [← add_assoc, wd, ih, mul_assoc]; rfl

lemma wd_cl (f : ℕ → Bool) (n : ℕ) {ν : Lam} (h : Cl ν) : Cl (wd f n * ν) := by
  induction n generalizing ν with
  | zero => rwa [wd, one_mul]
  | succ n ih => rw [wd, mul_assoc]; exact ih (.of_mem (cc_mul_mem _ h))

lemma wd_mem (f : ℕ → Bool) {n : ℕ} (hn : 0 < n) {ν : Lam} (h : Cl ν) : wd f n * ν ∈ Bd := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : wd f (k + 1) = cc (f 0) * wd (fun i ↦ f (1 + i)) k := by
    rw [add_comm, wd_add]; congr 1; exact one_mul _
  rw [e, mul_assoc]; exact cc_mul_mem _ (wd_cl _ k h)

/-- The two endpoints of the bridges of a path are different. -/
lemma wd_injective (f : ℕ → Bool) :
    Function.Injective fun q : ℕ × Bool ↦ wd f q.1 * uu q.2 := by
  have key : ∀ m n d d', m < n → wd f m * uu d ≠ wd f n * uu d' := by
    intro m n d d' hmn e
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    rw [wd_add, mul_assoc, mul_right_inj] at e
    have := wd_mem (fun i ↦ f (m + i)) (show 0 < k by omega) (cl_uu d')
    rw [← e] at this
    cases d
    · exact sg_notMem_Bd this
    · exact one_notMem_Bd this
  rintro ⟨m, d⟩ ⟨n, d'⟩ h
  dsimp only at h
  rcases lt_trichotomy m n with h' | rfl | h'
  · exact (key _ _ _ _ h' h).elim
  · have h := mul_left_cancel h
    have h2 : (1 : Lam) ≠ sg := fun e ↦ by
      have := zpow_ne_sg 0; rw [zpow_zero] at this; exact this e
    cases d <;> cases d'
    · rfl
    · exact (h2 h.symm).elim
    · exact (h2 h).elim
    · rfl
  · exact (key _ _ _ _ h' h.symm).elim

variable {B : Type} [Group B] [Finite B] {p : ℝ}

/-- The bridge of `x` is closed or has a bad endpoint. -/
def weakB (ω : Om B) (p : ℝ) (x : Gam B) : Prop :=
  p < (ω (bE x) : ℝ) ∨ ¬ good ω p x ∨ ¬ good ω p (x * brg)

/-- The bridges do not occur in the `A`-clusters, so the bad set is independent of them. -/
lemma law_closed_bad_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1)
    (Y : Finset (Gr B).edgeSet) (hY : ∀ e ∈ Y, ∃ x, e = bE x) (X : Finset (Gam B)) :
    law (Gr B) ({ω | ∀ e ∈ Y, p < (ω e : ℝ)} ∩ {ω | ∀ v ∈ X, ¬ good ω p v}) ≤
      qq p ^ Y.card * eps (Nat.card B) ^ X.card := by
  have hdis : Disjoint (Y : Set (Gr B).edgeSet) {e | ∃ x, e ∈ eIn {y : Gam B | fc y = fc x}} := by
    refine disjoint_left.2 ?_
    rintro e he ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hY e he
    exact fc_brg_ne y ((hx y (Sym2.mem_mk_left _ _)).trans
      (hx (y * brg) (Sym2.mem_mk_right _ _)).symm)
  have m1 : MeasurableSet {ω : Om B | ∀ e ∈ Y, p < (ω e : ℝ)} := by
    have : {ω : Om B | ∀ e ∈ Y, p < (ω e : ℝ)} = ⋂ e ∈ Y, {ω | p < (ω e : ℝ)} := by ext; simp
    rw [this]; exact Finset.measurableSet_biInter _ fun e _ ↦ measurableSet_closed e
  have m2 : MeasurableSet {ω : Om B | ∀ v ∈ X, ¬ good ω p v} := by
    have : {ω : Om B | ∀ v ∈ X, ¬ good ω p v} = ⋂ v ∈ X, {ω | ¬ good ω p v} := by ext; simp
    rw [this]; exact Finset.measurableSet_biInter _ fun v _ ↦ measurableSet_bad p v
  have := measure_inter_of_disjoint (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval))
    hdis m1 m2 (fun ω ω' h ↦ propext (forall₂_congr fun e he ↦ by rw [h e he]))
    (fun ω ω' h ↦ propext (forall₂_congr fun v _ ↦ not_congr
      (good_dependsOn p v fun e he ↦ h e ⟨v, he⟩).to_iff))
  refine this.le.trans ?_
  exact mul_le_mul' (law_closed (by linarith) h1 Y).le (law_bad_le hM h0 h1 X)

/-- A given path of `n` bridges consists of weak bridges with probability at most
`(1 - p + 2 ε) ^ n`. -/
lemma law_weak_path_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B)
    (f : ℕ → Bool) (n : ℕ) :
    law (Gr B) {ω | ∀ j ∈ Finset.range n, weakB ω p (mv x (wd f (j + 1)))} ≤
      (qq p + 2 * eps (Nat.card B)) ^ n := by
  classical
  have hsub : {ω : Om B | ∀ j ∈ Finset.range n, weakB ω p (mv x (wd f (j + 1)))} ⊆
      ⋃ Y ∈ (Finset.range n).powerset, ⋃ Z ∈ (Finset.range n \ Y).powerset,
        {ω | ∀ e ∈ Y.image fun j ↦ bE (mv x (wd f (j + 1))), p < (ω e : ℝ)} ∩
        {ω | ∀ v ∈ (Z.image fun j ↦ mv x (wd f (j + 1) * uu true)) ∪
          ((Finset.range n \ Y) \ Z).image fun j ↦ mv x (wd f (j + 1) * uu false),
          ¬ good ω p v} := by
    intro ω hω
    refine mem_iUnion₂.2 ⟨(Finset.range n).filter fun j ↦
      p < (ω (bE (mv x (wd f (j + 1)))) : ℝ), Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
    refine mem_iUnion₂.2 ⟨((Finset.range n) \ _).filter fun j ↦
      ¬ good ω p (mv x (wd f (j + 1))), Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_, ?_⟩
    · intro e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
      exact (Finset.mem_filter.1 hj).2
    · intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
        change ¬ good ω p (mv x (_ * 1)); rw [mul_one]
        exact (Finset.mem_filter.1 hj).2
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hj
        obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 h2
        have h6 : good ω p (mv x (wd f (j + 1))) := by
          by_contra h; exact h3 (Finset.mem_filter.2 ⟨h2, h⟩)
        have h7 : ¬ p < (ω (bE (mv x (wd f (j + 1)))) : ℝ) := fun h ↦
          h5 (Finset.mem_filter.2 ⟨h4, h⟩)
        have := ((hω j h4).resolve_left h7).resolve_left (not_not.2 h6)
        rwa [mul_brg_eq, mv_mv] at this
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hE : Function.Injective fun j ↦ (bE (mv x (wd f (j + 1))) : (Gr B).edgeSet) := by
    intro i j h
    have h : s(mv x (wd f (i + 1)), mv x (wd f (i + 1)) * brg) =
      s(mv x (wd f (j + 1)), mv x (wd f (j + 1)) * brg) := congrArg Subtype.val h
    rw [mul_brg_eq, mul_brg_eq, mv_mv, mv_mv] at h
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
    · have := @wd_injective f (i + 1, true) (j + 1, true)
        (by change _ * 1 = _ * 1; rw [mv_inj.1 h])
      simpa using this
    · have := @wd_injective f (i + 1, true) (j + 1, false)
        (by change _ * 1 = _ * sg; rw [mul_one, mv_inj.1 h])
      simp at this
  have hV : ∀ d, Function.Injective fun j ↦ mv x (wd f (j + 1) * uu d) := by
    intro d i j h
    have := @wd_injective f (i + 1, d) (j + 1, d) (mv_inj.1 h)
    simpa using this
  have hterm : ∀ Y ∈ (Finset.range n).powerset, ∀ Z ∈ (Finset.range n \ Y).powerset,
      law (Gr B) ({ω | ∀ e ∈ Y.image fun j ↦ bE (mv x (wd f (j + 1))), p < (ω e : ℝ)} ∩
        {ω | ∀ v ∈ (Z.image fun j ↦ mv x (wd f (j + 1) * uu true)) ∪
          ((Finset.range n \ Y) \ Z).image fun j ↦ mv x (wd f (j + 1) * uu false),
          ¬ good ω p v}) ≤ qq p ^ Y.card * eps (Nat.card B) ^ (Finset.range n \ Y).card := by
    intro Y _ Z hZ
    refine (law_closed_bad_le hM h0 h1 _ (fun e he ↦ ?_) _).trans (le_of_eq ?_)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he; exact ⟨_, rfl⟩
    · rw [Finset.card_image_of_injective _ hE, Finset.card_union_of_disjoint,
        Finset.card_image_of_injective _ (hV _), Finset.card_image_of_injective _ (hV _),
        add_comm, Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hZ)]
      refine Finset.disjoint_left.2 fun v hv hv' ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨j, -, h⟩ := Finset.mem_image.1 hv'
      have := @wd_injective f (j + 1, false) (i + 1, true) (mv_inj.1 h)
      simp at this
  calc _ ≤ ∑ Y ∈ (Finset.range n).powerset, ∑ Z ∈ (Finset.range n \ Y).powerset,
        qq p ^ Y.card * eps (Nat.card B) ^ (Finset.range n \ Y).card := by
        refine Finset.sum_le_sum fun Y hY ↦ (measure_biUnion_finset_le _ _).trans ?_
        exact Finset.sum_le_sum fun Z hZ ↦ hterm Y hY Z hZ
    _ = ∑ Y ∈ (Finset.range n).powerset,
        qq p ^ Y.card * (2 * eps (Nat.card B)) ^ (n - Y.card) := by
        refine Finset.sum_congr rfl fun Y hY ↦ ?_
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
          Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hY), Finset.card_range, mul_pow]
        push_cast; ring
    _ = _ := by
        have := Finset.sum_pow_mul_eq_add_pow (qq p) (2 * eps (Nat.card B)) (Finset.range n)
        rw [Finset.card_range] at this; exact this

/-- For `p ≥ 59 / 100` the probability `a(p)` is zero. -/
theorem aa_eq_zero (hM : 200 ≤ Nat.card B) (h0 : 59 / 100 ≤ p) (h1 : p ≤ 1) : aa B p = 0 := by
  classical
  have h0' : 1 / 2 ≤ p := by linarith
  have hn : ∀ n : ℕ, aa B p ≤ (2 * (qq p + 2 * eps (Nat.card B))) ^ n := by
    intro n
    have hsub : ∀ᵐ ω ∂law (Gr B), ω ∈ II p (1 : Gam B) → ω ∈ ⋃ f : Fin n → Bool,
        {ω | ∀ j ∈ Finset.range n, weakB ω p (mv (1 : Gam B)
          (wd (fun i ↦ if h : i < n then f ⟨i, h⟩ else true) (j + 1)))} := by
      filter_upwards [ae_Un hM h0' h1, ae_Ex hM h0' h1] with ω hU hE hω
      have hstep : ∀ μ : Lam, ∃ d, sep (RR (1 : Gam B)) ω p (mv 1 μ) (mv 1 μ * brg) →
          sep (RR (1 : Gam B)) ω p (mv 1 (μ * cc d)) (mv 1 (μ * cc d) * brg) := by
        intro μ
        by_cases h : sep (RR (1 : Gam B)) ω p (mv 1 μ) (mv 1 μ * brg)
        · rcases sep_children hU hE h true with h | h <;> rw [mv_mv] at h
          exacts [⟨_, fun _ ↦ h⟩, ⟨_, fun _ ↦ h⟩]
        · exact ⟨true, fun h' ↦ (h h').elim⟩
      choose D hD using hstep
      let g : ℕ → Lam := fun n ↦ Nat.rec 1 (fun _ μ ↦ μ * cc (D μ)) n
      let F : ℕ → Bool := fun n ↦ D (g n)
      have hg : ∀ n, g n = wd F n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => change g n * cc (D (g n)) = wd F n * cc (D (g n)); rw [ih]
      have hsep : ∀ n, sep (RR (1 : Gam B)) ω p (mv 1 (wd F n)) (mv 1 (wd F n) * brg) := by
        intro n
        induction n with
        | zero => rw [wd, mv_one]; exact hω
        | succ n ih =>
          have h2 := hD (g n) (by rw [hg]; exact ih)
          rw [← hg (n + 1)]; exact h2
      refine mem_iUnion.2 ⟨fun i ↦ F i, fun j hj ↦ ?_⟩
      have hj := Finset.mem_range.1 hj
      have e : ∀ m ≤ n, wd (fun i ↦ if h : i < n then F ((⟨i, h⟩ : Fin n) : ℕ) else true) m =
          wd F m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          rw [wd, wd, ih (by omega), dite_eq_left (by omega : m < n)]
      rw [e _ (by omega)]
      by_contra hw
      unfold weakB at hw
      push Not at hw
      refine hsep (j + 1) _ _ rfl rfl hw.2.1 hw.2.2 (SimpleGraph.Adj.reachable ?_)
      refine ⟨⟨gr_adj.2 (Or.inr rfl), hw.1⟩, Or.inr ⟨rfl, mem_RR_mv.2 ?_, ?_⟩⟩
      · have := wd_mem F (Nat.succ_pos j) (Or.inl rfl : Cl 1); rwa [mul_one] at this
      · rw [mul_brg_eq, mv_mv, mem_RR_mv]
        exact wd_mem F (Nat.succ_pos j) (Or.inr (Or.inl rfl))
    refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun f _ ↦ law_weak_path_le hM h0' h1 1 _ n).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, mul_pow]
    push_cast; exact le_rfl
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) hn) zero_le
  rw [qq, eps, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by linarith) (by have := epsR_nonneg (Nat.card B); positivity),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
  have := epsR_le hM
  norm_num at this ⊢; linarith

/-- The upper bound in **Lemma 4 (d)**: for `p ≥ 59 / 100` there is exactly one infinite cluster. -/
theorem UIC_of_ge (hM : 200 ≤ Nat.card B) (h0 : 59 / 100 ≤ p) (h1 : p ≤ 1) : UIC B p := by
  by_contra h
  have h2 := (not_UIC hM (by linarith) h1 h).2
  refine h2.not_ge ?_
  rw [← aa_eq_zero hM h0 h1]
  exact measure_mono fun ω hω ↦ Sig.mem_II hω

end MinimalSpanningForests
