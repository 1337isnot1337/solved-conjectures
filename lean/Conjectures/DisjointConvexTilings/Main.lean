module

public import Conjectures.DisjointConvexTilings.Directions
public import Conjectures.DisjointConvexTilings.Smooth

/-!
# Theorem 1: the regular points are dense in the union of the boundaries
-/

@[expose] public section

namespace DisjointConvexTilings

open Set Metric Topology Pointwise Filter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Facts about tilings -/

lemma IsConvexBody.closure_interior {C : Set X} (hC : IsConvexBody C) :
    closure (interior C) = C := by
  rw [hC.convex.closure_interior_eq_closure_of_nonempty_interior hC.nonempty_interior,
    hC.isClosed.closure_eq]

omit [NormedSpace ℝ X] in
lemma exists_mem_frontier {s C : Set X} (hs : IsPreconnected s) (hC : IsClosed C)
    (h1 : (s ∩ C).Nonempty) (h2 : (s \ C).Nonempty) : (s ∩ frontier C).Nonempty := by
  by_contra hcon
  have hint : ∀ x ∈ s, x ∈ C → x ∈ interior C := fun x hx hxC => by
    by_contra h
    exact hcon ⟨x, hx, hC.frontier_eq ▸ ⟨hxC, h⟩⟩
  obtain ⟨x, hx, hxC⟩ := h1
  obtain ⟨y, hy, hyC⟩ := h2
  obtain ⟨z, -, hz1, hz2⟩ := hs (interior C) Cᶜ isOpen_interior hC.isOpen_compl
    (fun x hx => (em (x ∈ C)).imp (hint x hx) id) ⟨x, hx, hint x hx hxC⟩ ⟨y, hy, hyC⟩
  exact hz2 (interior_subset hz1)

namespace IsTiling

variable {T : Set (Set X)} (hT : IsTiling T)
include hT

lemma disjoint_interior {C C' : Set X} (hC : C ∈ T) (hC' : C' ∈ T) (hne : C ≠ C') :
    Disjoint C (interior C') := by
  have := (hT.interiors_disjoint hC hC' hne).closure_left isOpen_interior
  rwa [(hT.body C hC).closure_interior] at this

lemma exists_mem (x : X) : ∃ C ∈ T, x ∈ C := by
  have : x ∈ ⋃₀ T := hT.cover ▸ mem_univ x
  exact this

lemma exists_frontier {C : Set X} (hC : C ∈ T) {k : X} (hkC : k ∈ C)
    (hsing : ∀ W ∈ 𝓝 k, {C' ∈ T | (C' ∩ W).Nonempty}.Infinite) {F : Set (Set X)} (hF : F.Finite)
    (hCF : C ∈ F) {r : ℝ} (hr : 0 < r) :
    ∃ C' ∈ T, C' ∉ F ∧ (frontier C' ∩ ball k r).Nonempty := by
  obtain ⟨C', ⟨hC', x, hxC', hxr⟩, hC'F⟩ := (hsing _ (ball_mem_nhds k hr)).exists_notMem_finite hF
  refine ⟨C', hC', hC'F, ?_⟩
  have hne : C' ≠ C := fun h => hC'F (h ▸ hCF)
  rw [← (hT.body C hC).closure_interior] at hkC
  obtain ⟨y, hyb, hyC⟩ := mem_closure_iff.1 hkC _ isOpen_ball (mem_ball_self hr)
  obtain ⟨z, hz, hz'⟩ := exists_mem_frontier (convex_ball k r).isPreconnected
    (hT.body C' hC').isClosed ⟨x, hxr, hxC'⟩ ⟨y, hyb, fun hy => (hT.disjoint_interior hC' hC hne).le_bot ⟨hy, hyC⟩⟩
  exact ⟨z, hz', hz⟩

/-- The steering step of the construction. -/
lemma exists_next [CompleteSpace X] {H : ℕ → Set X} (hH : Directions H) {C : Set X} (hC : C ∈ T)
    {k : X} {ν : X →L[ℝ] ℝ} (hk : SmoothPair H C k ν)
    (hsing : ∀ W ∈ 𝓝 k, {C' ∈ T | (C' ∩ W).Nonempty}.Infinite) {F : Set (Set X)} (hF : F.Finite)
    (hCF : C ∈ F) {s : ℝ} (hs : 0 < s) {w : X} (hw : w ∈ ⋃ n, H n) :
    ∃ C' ∈ T, C' ∉ F ∧ ∃ k' ∈ ball k s, ∃ ν', SmoothPair H C' k' ν' ∧ (ν w ≤ 0 ∨ ν' w < 0) := by
  have hkC : k ∈ C := (hT.body C hC).isClosed.frontier_subset hk.mem_frontier
  rcases le_or_gt (ν w) 0 with hνw | hνw
  · obtain ⟨C', hC', hC'F, h⟩ := hT.exists_frontier hC hkC hsing hF hCF hs
    obtain ⟨k', hk', ν', h'⟩ := exists_smoothPair hH.compact (hT.body C' hC') isOpen_ball h
    exact ⟨C', hC', hC'F, k', hk', ν', h', Or.inl hνw⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hw
  obtain ⟨p, hp⟩ := hH.smul (-1) n w hn
  rw [neg_one_smul] at hp
  obtain ⟨τ, hτ, -, hτ'⟩ := hk.smooth p (ν w) hνw
  set t := min τ (s / (4 * (‖w‖ + 1))) with ht
  have htpos : 0 < t := by positivity
  have htw : t * ‖w‖ ≤ s / 4 := by
    calc t * ‖w‖ ≤ s / (4 * (‖w‖ + 1)) * (‖w‖ + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = s / 4 := by field_simp
  obtain ⟨r₀, hr₀, hball⟩ := hτ' t htpos (min_le_left _ _)
  have hball := hball (-w) hp (by simp)
  set r := min r₀ (s / 4)
  have hr : 0 < r := by positivity
  obtain ⟨C', hC', hC'F, z₀, hz₀, hz₀r⟩ := hT.exists_frontier hC hkC hsing hF hCF hr
  have hB := hT.body C' hC'
  have hne : C' ≠ C := fun h => hC'F (h ▸ hCF)
  -- an interior point `y` of the new tile near `k`
  have hz₀' : z₀ ∈ closure (interior C') := by
    rw [hB.closure_interior]; exact hB.isClosed.frontier_subset hz₀
  obtain ⟨y, hyr, hyC⟩ := mem_closure_iff.1 hz₀' _ isOpen_ball hz₀r
  have hyr' : ‖y - k‖ < r := by rwa [mem_ball, dist_eq_norm] at hyr
  have hout : y - t • w ∉ C' := by
    intro hmem
    refine (hT.disjoint_interior hC' hC hne).le_bot ⟨hmem, ?_⟩
    refine interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball ?_
    rw [mem_ball, dist_eq_norm]
    calc ‖y - t • w - (k + t • -w)‖ = ‖y - k‖ := by congr 1; rw [smul_neg]; abel
      _ < r₀ := hyr'.trans_le (min_le_left _ _)
  -- leave the new tile in the direction `-w`
  have hpc : IsPreconnected ((fun a : ℝ => y - a • w) '' Icc 0 t) :=
    isPreconnected_Icc.image _ (by fun_prop)
  obtain ⟨_, ⟨a, ⟨ha0, hat⟩, rfl⟩, hz⟩ := exists_mem_frontier hpc hB.isClosed
    ⟨y, ⟨0, ⟨le_rfl, htpos.le⟩, by simp⟩, interior_subset hyC⟩
    ⟨y - t • w, ⟨t, ⟨htpos.le, le_rfl⟩, rfl⟩, hout⟩
  dsimp only at hz
  have ha : 0 < a := by
    refine ha0.lt_of_ne ?_
    rintro rfl
    rw [zero_smul, sub_zero] at hz
    exact disjoint_interior_frontier.le_bot ⟨hyC, hz⟩
  set z := y - a • w with hzdef
  obtain ⟨δ, hδ, hδC⟩ := Metric.isOpen_iff.1 isOpen_interior y hyC
  obtain ⟨k', hk', ν', hp'⟩ := exists_smoothPair hH.compact hB
    (isOpen_ball (x := z) (ε := min (δ / 4) (s / 2))) ⟨z, hz, mem_ball_self (by positivity)⟩
  rw [mem_ball, dist_eq_norm] at hk'
  refine ⟨C', hC', hC'F, k', ?_, ν', hp', Or.inr ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have h1 : ‖y - k‖ < s / 4 := hyr'.trans_le (min_le_right _ _)
    have h2 : ‖a • w‖ ≤ s / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ha0]
      exact (by gcongr : a * ‖w‖ ≤ t * ‖w‖).trans htw
    have h3 : ‖k' - z‖ < s / 2 := hk'.trans_le (min_le_right _ _)
    have h4 : k' - k = (k' - z) + ((y - k) - a • w) := by rw [hzdef]; abel
    rw [h4]
    linarith [norm_add_le (k' - z) ((y - k) - a • w), norm_sub_le (y - k) (a • w)]
  · -- the outer normal at the exit point is negative on `w`
    obtain ⟨e, he1, he2⟩ : ∃ e : X, ‖e‖ < 1 ∧ 1 / 2 < ν' e := by
      obtain ⟨e, he1, he2⟩ := ν'.exists_lt_apply_of_lt_opNorm (r := 1 / 2)
        (by rw [hp'.norm_eq]; norm_num)
      rw [Real.norm_eq_abs] at he2
      rcases abs_cases (ν' e) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨e, he1, by linarith⟩
      · exact ⟨-e, by simpa using he1, by rw [map_neg]; linarith⟩
    have h1 : ν' (y + δ • e) ≤ ν' k' := by
      refine hp'.isMax _ (interior_subset (hδC ?_))
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      nlinarith
    have h2 : ν' (k' - z) ≤ δ / 4 := by
      refine (le_abs_self _).trans ((ν'.le_opNorm _).trans ?_)
      rw [hp'.norm_eq, one_mul]
      exact (hk'.trans_le (min_le_left _ _)).le
    rw [map_sub, hzdef, map_sub, map_smul, smul_eq_mul] at h2
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h3 : a * ν' w < 0 := by nlinarith
    exact neg_of_mul_neg_right h3 ha0

end IsTiling

/-! ### Dependent choice along a history -/

section Recursion

variable {α : Type*} [Inhabited α]

/-- Forget the values of a sequence from the index `j` on. -/
def trunc (j : ℕ) (h : ℕ → α) : ℕ → α := fun i => if i < j then h i else default

lemma trunc_of_lt {i j : ℕ} (hij : i < j) (h : ℕ → α) : trunc j h i = h i := ite_eq_left hij

lemma trunc_trunc {i j : ℕ} (hij : i ≤ j) (h : ℕ → α) : trunc i (trunc j h) = trunc i h := by
  funext l
  unfold trunc
  split_ifs with h1 h2
  · rfl
  · omega
  · rfl

open Classical in
/-- Choose the next value from the history whenever the property `P` allows it. -/
noncomputable def historySeq (P : ℕ → (ℕ → α) → α → Prop) : ℕ → α
  | j => if h : ∃ a, P j (fun i => if _ : i < j then historySeq P i else default) a
      then h.choose else default

lemma exists_historySeq (P : ℕ → (ℕ → α) → α → Prop)
    (step : ∀ j (h : ℕ → α), (∀ i < j, P i (trunc i h) (h i)) → ∃ a, P j (trunc j h) a) :
    ∃ f : ℕ → α, ∀ j, P j (trunc j f) (f j) := by
  refine ⟨historySeq P, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h := step j _ ih
    have h' : ∃ a, P j (fun i => if _ : i < j then historySeq P i else default) a := by
      simp only [dite_eq_ite]; exact h
    rw [historySeq, dite_eq_left h']
    have h'' := h'.choose_spec
    simp only [dite_eq_ite] at h''
    simp only [dite_eq_ite]
    exact h''

end Recursion

/-! ### The countable set of steering directions -/

section Codes

variable {H : ℕ → Set X} (hH : Directions H)

/-- A sequence in `H n` whose values under `ν` approximate all values on `H n`. -/
noncomputable def approxSeq (ν : ℕ → X →L[ℝ] ℝ) (n : ℕ) : ℕ → X :=
  (exists_approx_seq (hH.zero_mem n) ν).choose

lemma approxSeq_mem (ν : ℕ → X →L[ℝ] ℝ) (n m : ℕ) : approxSeq hH ν n m ∈ H n :=
  (exists_approx_seq (hH.zero_mem n) ν).choose_spec.1 m

lemma approxSeq_spec (ν : ℕ → X →L[ℝ] ℝ) (n : ℕ) {u : X} (hu : u ∈ H n) (l : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ m, ∀ i < l, |ν i (approxSeq hH ν n m) - ν i u| < δ :=
  (exists_approx_seq (hH.zero_mem n) ν).choose_spec.2 u hu l δ hδ

/-- The term `(q, a, n, m)` stands for `q` times the `m`-th vector of the sequence in `H n` that
belongs to the first `a` functionals. A list of terms stands for the sum. -/
noncomputable def codeVal (ν : ℕ → X →L[ℝ] ℝ) (c : List (ℚ × ℕ × ℕ × ℕ)) : X :=
  (c.map fun p => (p.1 : ℝ) • approxSeq hH (trunc p.2.1 ν) p.2.2.1 p.2.2.2).sum

lemma codeVal_mem (ν : ℕ → X →L[ℝ] ℝ) (c : List (ℚ × ℕ × ℕ × ℕ)) :
    codeVal hH ν c ∈ ⋃ n, H n := by
  induction c with
  | nil => exact mem_iUnion.2 ⟨0, by simpa [codeVal] using hH.zero_mem 0⟩
  | cons p c ih =>
    obtain ⟨n, hn⟩ := mem_iUnion.1 ih
    obtain ⟨m, hm⟩ := hH.smul p.1 _ _ (approxSeq_mem hH (trunc p.2.1 ν) p.2.2.1 p.2.2.2)
    obtain ⟨l, hl⟩ := hH.add m n
    exact mem_iUnion.2 ⟨l, by simpa [codeVal] using hl _ hm _ hn⟩

lemma codeVal_trunc (ν : ℕ → X →L[ℝ] ℝ) (c : List (ℚ × ℕ × ℕ × ℕ)) :
    ∃ A, ∀ j, A ≤ j → codeVal hH (trunc j ν) c = codeVal hH ν c := by
  induction c with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons p c ih =>
    obtain ⟨A, hA⟩ := ih
    refine ⟨max A p.2.1, fun j hj => ?_⟩
    have := hA j ((le_max_left _ _).trans hj)
    unfold codeVal at this ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, this,
      trunc_trunc ((le_max_right _ _).trans hj)]

/-- The closed linear span of the steering directions. -/
noncomputable def codeSpan (ν : ℕ → X →L[ℝ] ℝ) : Submodule ℝ X where
  carrier := closure (range (codeVal hH ν))
  add_mem' {x y} hx hy := by
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
    exact ⟨c ++ d, by simp [codeVal]⟩
  zero_mem' := subset_closure ⟨[], by simp [codeVal]⟩
  smul_mem' c x hx := by
    refine map_mem_closure₂ (continuous_smul (M := ℝ) (X := X)) (Rat.denseRange_cast c) hx ?_
    rintro _ ⟨q, rfl⟩ _ ⟨d, rfl⟩
    refine ⟨d.map fun p => (q * p.1, p.2), ?_⟩
    simp [codeVal, List.smul_sum, Function.comp_def, mul_smul]

/-- Every point of `H n` has the same values as some point of the closed span. -/
lemma exists_mem_codeSpan (ν : ℕ → X →L[ℝ] ℝ) {n : ℕ} {u : X} (hu : u ∈ H n) :
    ∃ y ∈ closure (range (codeVal hH ν)), ∀ i, ν i y = ν i u := by
  obtain ⟨y, hy, h⟩ := exists_same_values (hH.compact n) (codeSpan hH ν).convex
    (show IsClosed (closure (range (codeVal hH ν))) from isClosed_closure) ν (u := u) (fun l => by
      obtain ⟨m, hm⟩ := approxSeq_spec hH (trunc l ν) n hu l
        (show 0 < 1 / ((l : ℝ) + 1) by positivity)
      refine ⟨_, ⟨approxSeq_mem hH (trunc l ν) n m, subset_closure ⟨[(1, l, n, m)], ?_⟩⟩, fun i hi => ?_⟩
      · simp [codeVal]
      · have := hm i hi
        rwa [trunc_of_lt hi] at this)
  exact ⟨y, hy.2, h⟩

end Codes

end DisjointConvexTilings
