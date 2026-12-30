import Conjectures.SeparablePackingConstant.PropertyS
import Conjectures.SeparablePackingConstant.Fronts
import Conjectures.SeparablePackingConstant.C0
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Spaces without `c₀` have the property (S)

Proposition 4.2 of `PROOF.md` with Lemmas 4.3 and 4.4: a separable infinite-dimensional Banach
space without property (S) contains an isomorphic copy of `c₀`.
-/

namespace SeparablePackingConstant

open Set Filter Topology
open scoped Ordinal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section lemma43

/-- Successive passage to infinite subsets. -/
theorem exists_chain {P : ℕ → Set ℕ → Prop} {N : Set ℕ} (hN : N.Infinite)
    (h : ∀ i, ∀ M ⊆ N, M.Infinite → ∃ M' ⊆ M, M'.Infinite ∧ P i M') :
    ∃ Ns : ℕ → Set ℕ, Antitone Ns ∧ ∀ i, (Ns i).Infinite ∧ Ns i ⊆ N ∧ P i (Ns i) := by
  choose f hf using fun i (M : {M : Set ℕ // M ⊆ N ∧ M.Infinite}) => h i M.1 M.2.1 M.2.2
  let g : ℕ → {M : Set ℕ // M ⊆ N ∧ M.Infinite} → {M : Set ℕ // M ⊆ N ∧ M.Infinite} :=
    fun i M => ⟨f i M, (hf i M).1.trans M.2.1, (hf i M).2.1⟩
  let s : ℕ → {M : Set ℕ // M ⊆ N ∧ M.Infinite} := fun i =>
    Nat.rec ⟨N, Subset.rfl, hN⟩ (fun i M => g i M) i
  refine ⟨fun i => (s (i + 1)).1, antitone_nat_of_succ_le fun i => (hf (i + 1) (s (i + 1))).1,
    fun i => ⟨(s (i + 1)).2.2, (s (i + 1)).2.1, (hf i (s i)).2.2⟩⟩

/-- **Lemma 4.3.** -/
theorem lemma_4_3 [TopologicalSpace.SeparableSpace X] (hS : ¬ PropertyS X) {N : Set ℕ}
    (hN : N.Infinite) {F : Set (Finset ℕ)} (hF : IsFront N F) {b b' : ℝ} (hb : 0 < b)
    (hbb' : b < b') {y : Finset ℕ → X} (hy : ∀ s ∈ F, ‖y s‖ ≤ b) :
    ∃ (q : X) (ς : ℝ) (N' : Set ℕ), IsSign ς ∧ N' ⊆ N ∧ N'.Infinite ∧
      ∀ s ∈ restr F N', ∀ t ∈ restr F N', Before s t → ‖q + (ς / 2) • y s + y t‖ ≤ b' := by
  by_contra! hcon
  apply hS
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × Bool)
  let q : ℕ → X := fun i => TopologicalSpace.denseSeq X (e i).1
  let ς : ℕ → ℝ := fun i => bif (e i).2 then 1 else -1
  have hς : ∀ i, IsSign (ς i) := fun i => by
    simp only [ς]; cases (e i).2; exacts [Or.inr rfl, Or.inl rfl]
  -- homogeneous sets for all colourings
  obtain ⟨Ns, hanti, hNs⟩ := exists_chain (P := fun i M => ∀ s ∈ restr F M, ∀ t ∈ restr F M,
      Before s t → b' < ‖q i + (ς i / 2) • y s + y t‖) hN (by
    intro i M hM hinf
    obtain ⟨M', hM', hinf', h⟩ := nash_williams hF.plus.antichain
      (fun u => ∀ s ∈ F, ∀ t ∈ F, Before s t → u = s ∪ t → ‖q i + (ς i / 2) • y s + y t‖ ≤ b') hinf
    refine ⟨M', hM', hinf', fun s hs t ht hst => ?_⟩
    have hu : ∀ s ∈ restr F M', ∀ t ∈ restr F M', Before s t → s ∪ t ∈ restr (plus F) M' :=
      fun s hs t ht hst => ⟨⟨s, hs.1, t, ht.1, hst, rfl⟩, by
        rw [Finset.coe_union]; exact union_subset hs.2 ht.2⟩
    rcases h with h | h
    · obtain ⟨s', hs', t', ht', hst', hlt⟩ := hcon (q i) (ς i) M' (hς i) (hM'.trans hM) hinf'
      exact absurd (h _ (hu s' hs' t' ht' hst') s' hs'.1 t' ht'.1 hst' rfl) (not_le.2 hlt)
    · by_contra! hle
      refine h _ (hu s hs t ht hst) fun s' hs' t' ht' hst' e => ?_
      obtain ⟨rfl, rfl⟩ := hF.plus_unique hs.1 ht.1 hs' ht' hst hst' e
      exact hle)
  obtain ⟨n, hn, hnN⟩ := exists_diag_seq fun i => (hNs i).1
  have hrange : range n ⊆ N := by rintro _ ⟨i, rfl⟩; exact (hNs i).2.1 (hnN i)
  obtain ⟨s, hsP, hsr⟩ := exists_seq_of_forall_finset_exists (α := Finset ℕ)
    (fun s => s ∈ restr F (range n)) Before (by
      classical
      intro T _
      obtain ⟨t, ht, htT⟩ := hF.exists_above hrange (infinite_range_of_injective hn.injective)
        (T.sup id)
      exact ⟨t, ht, fun x hx i hi j hj =>
        htT i (Finset.mem_of_subset (Finset.le_sup (f := id) hx) hi) j hj⟩)
  have hsj : ∀ j, ∀ x ∈ s j, j ≤ x := by
    intro j
    induction j with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ j ih =>
      intro x hx
      obtain ⟨z, hz⟩ := hF.nonempty _ (hsP j).1
      exact (ih z hz).trans_lt (hsr j (j + 1) (Nat.lt_succ_self j) z hz x hx)
  have hsN : ∀ i, ∀ᶠ j in atTop, s j ∈ restr F (Ns i) := by
    intro i
    filter_upwards [eventually_ge_atTop (n i)] with j hj
    refine ⟨(hsP j).1, fun x hx => ?_⟩
    obtain ⟨l, rfl⟩ := (hsP j).2 hx
    exact hanti (hn.le_iff_le.1 (hj.trans (hsj j _ hx))) (hnN l)
  have hb1 : 0 < b' / b - 1 := by rw [sub_pos, lt_div_iff₀ hb]; linarith
  refine ⟨min (b' / b - 1) (1 / 2), lt_min hb1 (by norm_num), min_le_right _ _,
    fun j => b⁻¹ • y (s j), isSpread_iff.2 ⟨fun j => ?_, fun p σ hσ c hc => ?_⟩⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hb, mul_one]
    exact hy _ (hsP j).1
  have hc' : 0 < b' / b - c := by
    linarith [min_le_left (b' / b - 1) (1 / 2)]
  obtain ⟨l, hl⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt (b • p)
    (show 0 < b * (b' / b - c) by positivity)
  obtain ⟨i, hi⟩ := he (l, decide (σ = 1))
  have hqi : q i = TopologicalSpace.denseSeq X l := by simp only [q, hi]
  have hςi : ς i = σ := by
    simp only [ς, hi]
    rcases hσ with rfl | rfl <;> norm_num
  rw [← hqi, dist_eq_norm] at hl
  filter_upwards [hsN i] with k hk
  filter_upwards [hsN i, eventually_gt_atTop k] with j hj hkj
  have h1 := (hNs i).2.2 _ hk _ hj (hsr k j hkj)
  rw [hςi] at h1
  have e1 : p + (σ / 2) • b⁻¹ • y (s k) + b⁻¹ • y (s j) =
      b⁻¹ • ((q i + (σ / 2) • y (s k) + y (s j)) + (b • p - q i)) := by
    rw [smul_comm (σ / 2)]
    rw [show q i + (σ / 2) • y (s k) + y (s j) + (b • p - q i) =
      b • p + (σ / 2) • y (s k) + y (s j) by abel, smul_add, smul_add, smul_smul b⁻¹ b,
      inv_mul_cancel₀ hb.ne', one_smul]
  rw [e1, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ hb]
  have h2 := norm_sub_norm_le (q i + (σ / 2) • y (s k) + y (s j)) (-(b • p - q i))
  rw [sub_neg_eq_add, norm_neg] at h2
  have h3 : b * (b' / b - c) = b' - c * b := by field_simp
  linarith

end lemma43

section ranks

/-- The tree `T_w` of all sequences that continue `(w)` in `T`. -/
def sub (T : Set (List X)) (w : X) : Set (List X) := {l | w :: l ∈ T}

/-- `RankGE α T` says that the rank of the tree `T` is at least `α`. The lemmas `rankGE_zero`,
`rankGE_add_one` and `rankGE_limit` give the three clauses of the usual definition. -/
def RankGE (α : Ordinal.{0}) (T : Set (List X)) : Prop :=
  T.Nonempty ∧ ∀ β < α, ∃ w, [w] ∈ T ∧ RankGE β (sub T w)
termination_by α

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem RankGE.anti {α β : Ordinal.{0}} {T : Set (List X)} (h : RankGE α T) (hβ : β ≤ α) :
    RankGE β T := by
  rw [RankGE] at h ⊢
  exact ⟨h.1, fun γ hγ => h.2 γ (hγ.trans_le hβ)⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem rankGE_zero {T : Set (List X)} : RankGE 0 T ↔ T.Nonempty := by
  rw [RankGE]
  exact ⟨fun h => h.1, fun h => ⟨h, fun β hβ => absurd hβ (not_lt.2 zero_le)⟩⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem rankGE_add_one {α : Ordinal.{0}} {T : Set (List X)} :
    RankGE (α + 1) T ↔ ∃ w, [w] ∈ T ∧ RankGE α (sub T w) := by
  constructor
  · intro h
    rw [RankGE] at h
    exact h.2 α (Order.lt_add_one_iff.2 le_rfl)
  · rintro ⟨w, hw, h⟩
    rw [RankGE]
    exact ⟨⟨_, hw⟩, fun β hβ => ⟨w, hw, h.anti (Order.lt_add_one_iff.1 hβ)⟩⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem rankGE_limit {α : Ordinal.{0}} (hα : Order.IsSuccLimit α) {T : Set (List X)} :
    RankGE α T ↔ ∀ β < α, RankGE β T := by
  constructor
  · exact fun h β hβ => h.anti hβ.le
  · intro h
    rw [RankGE]
    refine ⟨rankGE_zero.1 (h 0 hα.bot_lt), fun β hβ => ?_⟩
    exact rankGE_add_one.1 (h (β + 1) (hα.add_one_lt hβ))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem RankGE.mono {α : Ordinal.{0}} : ∀ {T T' : Set (List X)}, T ⊆ T' → RankGE α T →
    RankGE α T' := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro T T' hT h
    rw [RankGE] at h ⊢
    refine ⟨h.1.mono hT, fun β hβ => ?_⟩
    obtain ⟨w, hw, hw'⟩ := h.2 β hβ
    exact ⟨w, hT hw, ih β hβ (fun l hl => hT hl) hw'⟩

/-- The tree `𝒯(A)` of all finite sequences of vectors of norm at least `1/2` that span a cube in
`A`. The sums `∑ ε_i w_i` with `ε_i ∈ {0, 1}` are the sums of the sublists. -/
def cubes (A : Set X) : Set (List X) :=
  {l | (∀ w ∈ l, 1 / 2 ≤ ‖w‖) ∧ ∃ z, ∀ l' : List X, l'.Sublist l → z + l'.sum ∈ A}

omit [NormedSpace ℝ X] in
theorem cubes_mono {A B : Set X} (h : A ⊆ B) : cubes A ⊆ cubes B := fun _ hl =>
  ⟨hl.1, hl.2.imp fun _ hz l' hl' => h (hz l' hl')⟩

omit [NormedSpace ℝ X] in
/-- `𝒯(A)` is closed under initial segments. -/
theorem cubes_prefix {A : Set X} {l l' : List X} (h : l' <+: l) (hl : l ∈ cubes A) :
    l' ∈ cubes A :=
  ⟨fun w hw => hl.1 w (h.subset hw), hl.2.imp fun _ hz r hr => hz r (hr.trans h.sublist)⟩

end ranks

section lemma44

/-- The conclusion of Lemma 4.4 for a front `F` on `N'` and a map `y`. -/
def IsRich (α : Ordinal.{0}) (b : ℝ) (N' : Set ℕ) (F : Set (Finset ℕ)) (y : Finset ℕ → X) : Prop :=
  IsFront N' F ∧ (∀ s ∈ F, ‖y s‖ ≤ b) ∧ ∀ N'' ⊆ N', N''.Infinite →
    RankGE α (cubes (y '' restr F N'')) ∧ ∃ s ∈ restr F N'', ∃ s' ∈ restr F N'', 1 ≤ ‖y s - y s'‖

theorem isRich_zero (hdim : ¬ FiniteDimensional ℝ X) {b : ℝ} (hb : 1 < b) (N : Set ℕ) :
    ∃ F y, IsRich (X := X) 0 b N F y := by
  obtain ⟨f, hf1, hf2⟩ := exists_seq_norm_le_one_le_norm_sub' (𝕜 := ℝ) (E := X)
    (c := (1 + b) / 2) (R := b) (by rw [Real.norm_of_nonneg (by linarith)]; linarith)
    (by rw [Real.norm_of_nonneg (by linarith)]; linarith) hdim
  have hm : ∀ {N'' : Set ℕ}, N'' ⊆ N → ∀ {m}, m ∈ N'' →
      {m} ∈ restr {s : Finset ℕ | ∃ m ∈ N, s = {m}} N'' := fun hN'' m hm =>
    ⟨⟨m, hN'' hm, rfl⟩, by simpa using hm⟩
  refine ⟨{s | ∃ m ∈ N, s = {m}}, fun s => f (s.sup id), ⟨?_, ?_, ?_, ?_⟩, fun s _ => hf1 _,
    fun N'' hN'' hinf => ⟨rankGE_zero.2 ?_, ?_⟩⟩
  · rintro _ ⟨m, -, rfl⟩; exact Finset.singleton_nonempty m
  · rintro _ ⟨m, hm, rfl⟩; simpa using hm
  · intro M hM hinf
    have h := Nat.sInf_mem hinf.nonempty
    refine ⟨{sInf M}, ⟨_, hM h, rfl⟩, by simpa using h, fun m hm i hi hmi => ?_⟩
    rw [Finset.mem_singleton] at hi ⊢
    exact le_antisymm (hi ▸ hmi) (Nat.sInf_le hm)
  · rintro _ ⟨m, -, rfl⟩ _ ⟨m', -, rfl⟩ h
    have := h.1 (Finset.mem_coe.2 (Finset.mem_singleton_self m))
    rw [Finset.mem_singleton.1 (Finset.mem_coe.1 this)]
  · obtain ⟨m, hmN⟩ := hinf.nonempty
    refine ⟨[], by simp, f m, fun l' hl' => ?_⟩
    rw [List.sublist_nil.1 hl', List.sum_nil, add_zero]
    exact ⟨{m}, hm hN'' hmN, by simp⟩
  · obtain ⟨m, hmN⟩ := hinf.nonempty
    obtain ⟨m', hmN', hlt⟩ := hinf.exists_gt m
    exact ⟨{m}, hm hN'' hmN, {m'}, hm hN'' hmN', by simpa using hf2 hlt.ne⟩

open Classical in
/-- The map `y⁺(s ∪ t) = q + ½ ς y(s) + y(t)` on `F⁺`. -/
noncomputable def plusMap (F : Set (Finset ℕ)) (y : Finset ℕ → X) (q : X) (ς : ℝ) :
    Finset ℕ → X := fun u =>
  if h : ∃ s t, s ∈ F ∧ t ∈ F ∧ Before s t ∧ u = s ∪ t then
    q + (ς / 2) • y h.choose + y h.choose_spec.choose else 0

theorem plusMap_union {N : Set ℕ} {F : Set (Finset ℕ)} (hF : IsFront N F) (y : Finset ℕ → X)
    (q : X) (ς : ℝ) {s t : Finset ℕ} (hs : s ∈ F) (ht : t ∈ F) (hst : Before s t) :
    plusMap F y q ς (s ∪ t) = q + (ς / 2) • y s + y t := by
  have h : ∃ s' t', s' ∈ F ∧ t' ∈ F ∧ Before s' t' ∧ s ∪ t = s' ∪ t' := ⟨s, t, hs, ht, hst, rfl⟩
  unfold plusMap
  rw [dite_eq_left h]
  obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec.choose_spec
  obtain ⟨e1, e2⟩ := hF.plus_unique hs ht h1 h2 hst h3 h4
  exact congrArg₂ (fun a b => q + (ς / 2) • y a + y b) e1.symm e2.symm

theorem IsRich.succ [TopologicalSpace.SeparableSpace X] (hS : ¬ PropertyS X) {α : Ordinal.{0}}
    {b b' : ℝ} (hb : 0 < b) (hbb' : b < b') {N : Set ℕ} (hN : N.Infinite) {F : Set (Finset ℕ)}
    {y : Finset ℕ → X} (h : IsRich α b N F y) :
    ∃ N' ⊆ N, N'.Infinite ∧ ∃ F' y', IsRich (X := X) (α + 1) b' N' F' y' := by
  obtain ⟨hF, hyb, hrich⟩ := h
  obtain ⟨q, ς, N', hς, hN'N, hN', hq⟩ := lemma_4_3 hS hN hF hb hbb' hyb
  have hF' := hF.restr hN'N
  refine ⟨N', hN'N, hN', plus (restr F N'), plusMap F y q ς, hF'.plus, ?_, fun N'' hN'' hinf => ?_⟩
  · rintro _ ⟨s, hs, t, ht, hst, rfl⟩
    rw [plusMap_union hF y q ς hs.1 ht.1 hst]
    exact hq s hs t ht hst
  have hval : ∀ s ∈ restr F N'', ∀ t ∈ restr F N'', Before s t →
      s ∪ t ∈ restr (plus (restr F N')) N'' ∧ plusMap F y q ς (s ∪ t) = q + (ς / 2) • y s + y t :=
    fun s hs t ht hst => ⟨⟨⟨s, restr_mono hN'' hs, t, restr_mono hN'' ht, hst, rfl⟩, by
      rw [Finset.coe_union]; exact union_subset hs.2 ht.2⟩, plusMap_union hF y q ς hs.1 ht.1 hst⟩
  obtain ⟨-, s, hs, s', hs', hss'⟩ := hrich N'' (hN''.trans hN'N) hinf
  -- the elements of `N''` above a given finite set
  have habove : ∀ r : Finset ℕ, {m | m ∈ N'' ∧ ∀ i ∈ r, i < m} ⊆ N'' := fun r m hm => hm.1
  constructor
  · refine rankGE_add_one.2 ⟨(ς / 2) • (y s - y s'), ?_, ?_⟩
    all_goals
      have hrk := (hrich {m | m ∈ N'' ∧ ∀ i ∈ s ∪ s', i < m} ((habove _).trans (hN''.trans hN'N))
        (infinite_above hinf _)).1
      have hsub : cubes (y '' restr F {m | m ∈ N'' ∧ ∀ i ∈ s ∪ s', i < m}) ⊆
          sub (cubes (plusMap F y q ς '' restr (plus (restr F N')) N'')) ((ς / 2) • (y s - y s'))
          := by
        rintro l ⟨hl, z, hz⟩
        refine ⟨fun w hw => ?_, q + (ς / 2) • y s' + z, fun l' hl' => ?_⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          · rw [norm_smul, Real.norm_eq_abs, abs_div, hς.abs, abs_two]; linarith
          · exact hl w hw
        · have key : ∀ r ∈ restr F N'', r ⊆ s ∪ s' → ∀ l'' : List X, l''.Sublist l →
              q + (ς / 2) • y r + (z + l''.sum) ∈
                plusMap F y q ς '' restr (plus (restr F N')) N'' := by
            intro r hr hrs l'' hl''
            obtain ⟨t, ht, hty⟩ := hz l'' hl''
            have hrt : Before r t := fun i hi j hj => (ht.2 hj).2 i (hrs hi)
            obtain ⟨h1, h2⟩ := hval r hr t (restr_mono (habove _) ht) hrt
            exact ⟨_, h1, by rw [h2, hty]⟩
          rcases List.sublist_cons_iff.1 hl' with h1 | ⟨r, rfl, h1⟩
          · rw [add_assoc]
            exact key s' hs' Finset.subset_union_right l' h1
          · have h2 := key s hs Finset.subset_union_left r h1
            convert h2 using 1
            rw [List.sum_cons, smul_sub]; abel
    · obtain ⟨hl, z, hz⟩ : ([] : List X) ∈
          cubes (y '' restr F {m | m ∈ N'' ∧ ∀ i ∈ s ∪ s', i < m}) := by
        obtain ⟨l, hl⟩ := rankGE_zero.1 (hrk.anti zero_le)
        exact cubes_prefix (List.nil_prefix) hl
      exact hsub ⟨hl, z, hz⟩
    · exact hrk.mono hsub
  · obtain ⟨-, t, ht, t', ht', htt'⟩ := hrich {m | m ∈ N'' ∧ ∀ i ∈ s, i < m}
      ((habove _).trans (hN''.trans hN'N)) (infinite_above hinf _)
    obtain ⟨h1, h2⟩ := hval s hs t (restr_mono (habove _) ht) fun i hi j hj => (ht.2 hj).2 i hi
    obtain ⟨h3, h4⟩ := hval s hs t' (restr_mono (habove _) ht') fun i hi j hj => (ht'.2 hj).2 i hi
    exact ⟨_, h1, _, h3, by rw [h2, h4, add_sub_add_left_eq_sub]; exact htt'⟩

open Classical in
/-- The map `y({n_i} ∪ s) = y_i(s)` on the diagonal front. -/
noncomputable def diagMap (n : ℕ → ℕ) (F : ℕ → Set (Finset ℕ)) (y : ℕ → Finset ℕ → X) :
    Finset ℕ → X := fun u =>
  if h : ∃ i s, s ∈ restr (F i) (tail n i) ∧ u = insert (n i) s then
    y h.choose h.choose_spec.choose else 0

omit [NormedSpace ℝ X] in
theorem diagMap_insert {n : ℕ → ℕ} (hn : StrictMono n) {F : ℕ → Set (Finset ℕ)}
    (hF : ∀ i, IsFront (tail n i) (restr (F i) (tail n i))) (y : ℕ → Finset ℕ → X) {i : ℕ}
    {s : Finset ℕ} (hs : s ∈ restr (F i) (tail n i)) :
    diagMap n F y (insert (n i) s) = y i s := by
  have h : ∃ j t, t ∈ restr (F j) (tail n j) ∧ insert (n i) s = insert (n j) t := ⟨i, s, hs, rfl⟩
  unfold diagMap
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
  obtain ⟨e1, e2⟩ := diag_init hn hF hs h1 (h2 ▸ IsInit.refl _)
  rw [← e2, ← e1]

omit [NormedSpace ℝ X] in
theorem isRich_limit {α : Ordinal.{0}} (hα : Order.IsSuccLimit α) (hα1 : α < ω₁) {b : ℝ}
    {N : Set ℕ} (hN : N.Infinite) (ih : ∀ β < α, ∀ M ⊆ N, M.Infinite →
      ∃ N' ⊆ M, N'.Infinite ∧ ∃ F y, IsRich (X := X) β b N' F y) :
    ∃ N' ⊆ N, N'.Infinite ∧ ∃ F y, IsRich (X := X) α b N' F y := by
  -- an increasing sequence of ordinals that converges to `α`
  obtain ⟨a, ha, hacof⟩ : ∃ a : ℕ → Ordinal.{0}, (∀ i, a i < α) ∧
      ∀ β < α, ∃ j, ∀ i, j ≤ i → β ≤ a i := by
    obtain ⟨e, he⟩ := (Cardinal.countable_Iio_of_lt_omega_one hα1).exists_eq_range ⟨0, hα.bot_lt⟩
    have hea : ∀ j, e j < α := fun j => by
      have : e j ∈ Iio α := he ▸ mem_range_self j
      exact this
    refine ⟨fun i => (Finset.range (i + 1)).sup e, fun i => ?_, fun β hβ => ?_⟩
    · exact (Finset.sup_lt_iff hα.bot_lt).2 fun j _ => hea j
    · obtain ⟨j, rfl⟩ : β ∈ range e := he ▸ hβ
      exact ⟨j, fun i hi => Finset.le_sup (f := e) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨Ns, hanti, hNs⟩ := exists_chain (P := fun i M => ∃ F y, IsRich (X := X) (a i) b M F y) hN
    fun i M hM hinf => ih (a i) (ha i) M hM hinf
  choose F y hFy using fun i => (hNs i).2.2
  obtain ⟨n, hn, hnN⟩ := exists_diag_seq fun i => (hNs i).1
  have htail : ∀ i, tail n i ⊆ Ns i := by
    rintro i _ ⟨j, hj, rfl⟩
    exact hanti (le_of_lt hj) (hnN j)
  have hF : ∀ i, IsFront (tail n i) (restr (F i) (tail n i)) := fun i => (hFy i).1.restr (htail i)
  refine ⟨range n, ?_, infinite_range_of_injective hn.injective, diagFront n F, diagMap n F y,
    isFront_diagFront hn hF, ?_, fun N'' hN'' hinf => ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (hNs i).2.1 (hnN i)
  · rintro _ ⟨i, s, hs, rfl⟩
    rw [diagMap_insert hn hF y hs]
    exact (hFy i).2.1 s hs.1
  -- the part of the image that comes from `F i`
  have key : ∀ i, n i ∈ N'' → ∃ M ⊆ Ns i, M.Infinite ∧ ∀ s ∈ restr (F i) M,
      insert (n i) s ∈ restr (diagFront n F) N'' ∧ diagMap n F y (insert (n i) s) = y i s := by
    intro i hi
    have hinf' := infinite_above hinf {n i}
    simp only [Finset.mem_singleton, forall_eq] at hinf'
    have hM : {m | m ∈ N'' ∧ n i < m} ⊆ tail n i := fun m hm => mem_tail_of_lt hn (hN'' hm.1) hm.2
    refine ⟨_, hM.trans (htail i), hinf', fun s hs => ?_⟩
    have hs' := restr_mono hM hs
    refine ⟨⟨⟨i, s, hs', rfl⟩, ?_⟩, diagMap_insert hn hF y hs'⟩
    rw [Finset.coe_insert]
    exact insert_subset hi fun x hx => (hs.2 hx).1
  constructor
  · refine (rankGE_limit hα).2 fun β hβ => ?_
    obtain ⟨j, hj⟩ := hacof β hβ
    obtain ⟨m, hm, hjm⟩ := hinf.exists_gt (n j)
    obtain ⟨i, rfl⟩ := hN'' hm
    obtain ⟨M, hMN, hMinf, hMs⟩ := key i hm
    refine (((hFy i).2.2 M hMN hMinf).1.anti (hj i (hn.lt_iff_lt.1 hjm).le)).mono (cubes_mono ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, (hMs s hs).1, (hMs s hs).2⟩
  · obtain ⟨m, hm⟩ := hinf.nonempty
    obtain ⟨i, rfl⟩ := hN'' hm
    obtain ⟨M, hMN, hMinf, hMs⟩ := key i hm
    obtain ⟨-, s, hs, s', hs', h⟩ := (hFy i).2.2 M hMN hMinf
    exact ⟨_, (hMs s hs).1, _, (hMs s' hs').1, by rw [(hMs s hs).2, (hMs s' hs').2]; exact h⟩

/-- **Lemma 4.4.** -/
theorem lemma_4_4 [TopologicalSpace.SeparableSpace X] (hdim : ¬ FiniteDimensional ℝ X)
    (hS : ¬ PropertyS X) (α : Ordinal.{0}) (hα : α < ω₁) : ∀ b : ℝ, 1 < b → ∀ N : Set ℕ,
      N.Infinite → ∃ N' ⊆ N, N'.Infinite ∧ ∃ F y, IsRich (X := X) α b N' F y := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro b hb N hN
    exact ⟨N, Subset.rfl, hN, isRich_zero hdim hb N⟩
  | add_one α ih =>
    intro b hb N hN
    obtain ⟨N₁, hN₁, hinf, F, y, h⟩ := ih ((Order.lt_add_one_iff.2 le_rfl).trans hα)
      ((1 + b) / 2) (by linarith) N hN
    obtain ⟨N', hN', h'⟩ := h.succ hS (by linarith) (by linarith : (1 + b) / 2 < b) hinf
    exact ⟨N', hN'.trans hN₁, h'⟩
  | limit α hlim ih =>
    intro b hb N hN
    exact isRich_limit hlim hα hN fun β hβ M _ hM => ih β hβ (hβ.trans hα) b hb M hM

end lemma44

section branch

/-- The tree at the end of the proof of Proposition 4.2. -/
def sumTree (X : Type*) [NormedAddCommGroup X] : Set (List X) :=
  {l | (∀ w ∈ l, 1 / 2 ≤ ‖w‖) ∧ ∀ l' : List X, l'.Sublist l → ‖l'.sum‖ ≤ 3}

omit [NormedSpace ℝ X] in
theorem cubes_subset_sumTree {A : Set X} (hA : ∀ x ∈ A, ‖x‖ ≤ 3 / 2) : cubes A ⊆ sumTree X := by
  rintro l ⟨hl, z, hz⟩
  refine ⟨hl, fun l' hl' => ?_⟩
  have h1 := hA _ (hz l' hl')
  have h2 := hA _ (hz [] (List.nil_sublist l))
  rw [List.sum_nil, add_zero] at h2
  have h3 := norm_sub_le (z + l'.sum) z
  rw [add_sub_cancel_left] at h3
  linarith

/-- `Close l l'` compares two sequences that are listed with the last term first. The terms with
number `i` (counted from `0`) differ by at most `2 ^ (-(i + 2))`. -/
def Close : List X → List X → Prop
  | [], [] => True
  | q :: l, w :: l' => ‖q - w‖ ≤ (1 / 2) ^ (l.length + 2) ∧ Close l l'
  | _, _ => False

/-- The sequence `l`, listed with the last term first, is close to nodes of `T` above which the rank
of `T` is at least any given countable ordinal. -/
def IsNode (T : Set (List X)) (l : List X) : Prop :=
  ∀ α : Ordinal.{0}, α < ω₁ → ∃ l', Close l l' ∧ RankGE α {m | l'.reverse ++ m ∈ T}

omit [NormedSpace ℝ X] in
theorem IsNode.exists_next [TopologicalSpace.SeparableSpace X] {T : Set (List X)} {l : List X}
    (h : IsNode T l) : ∃ q : X, IsNode T (q :: l) := by
  by_contra! hcon
  -- each term of the dense sequence fails at some countable ordinal
  have h1 : ∀ i : ℕ, ∃ α : Ordinal.{0}, α < ω₁ ∧
      ∀ l', Close (TopologicalSpace.denseSeq X i :: l) l' →
      ¬ RankGE α {m | l'.reverse ++ m ∈ T} := by
    intro i
    have := hcon (TopologicalSpace.denseSeq X i)
    unfold IsNode at this
    push Not at this
    exact this
  choose a ha hafail using h1
  have hsup : ⨆ i, a i < ω₁ := Ordinal.iSup_lt_omega_one ha
  have hlim : Order.IsSuccLimit (ω₁ : Ordinal.{0}) := by
    rw [← Cardinal.ord_aleph]; exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  obtain ⟨l', hl', hr⟩ := h ((⨆ i, a i) + 1) (hlim.add_one_lt hsup)
  obtain ⟨w, -, hw⟩ := rankGE_add_one.1 hr
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt w
    (show (0 : ℝ) < (1 / 2) ^ (l.length + 2) by positivity)
  rw [dist_comm, dist_eq_norm] at hi
  refine hafail i (w :: l') ⟨hi.le, hl'⟩ ?_
  have e : {m | (w :: l').reverse ++ m ∈ T} = sub {m | l'.reverse ++ m ∈ T} w := by
    ext m; simp [sub]
  rw [e]
  exact hw.anti (Ordinal.le_iSup a i)

omit [NormedSpace ℝ X] in
theorem Close.exists_fun {q : ℕ → X} {L : ℕ → List X} (h0 : L 0 = [])
    (hL : ∀ n, L (n + 1) = q n :: L n) :
    ∀ (n : ℕ) (l' : List X), Close (L n) l' → ∃ w : ℕ → X,
      (∀ i < n, ‖q i - w i‖ ≤ (1 / 2) ^ (i + 2) ∧ w i ∈ l') ∧
      ∀ I ⊆ Finset.range n, ∃ r : List X, r.Sublist l' ∧ r.sum = ∑ i ∈ I, w i := by
  classical
  have hlen : ∀ n, (L n).length = n := fun n => by
    induction n with
    | zero => rw [h0]; rfl
    | succ n ih => rw [hL, List.length_cons, ih]
  intro n
  induction n with
  | zero =>
    intro l' _
    refine ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), fun I hI => ⟨[], List.nil_sublist _, ?_⟩⟩
    rw [Finset.range_zero, Finset.subset_empty] at hI
    simp [hI]
  | succ n ih =>
    intro l' h
    rw [hL] at h
    match l', h with
    | a :: l'', h =>
      obtain ⟨h1, h2⟩ := h
      rw [hlen] at h1
      obtain ⟨w, hw1, hw2⟩ := ih l'' h2
      have hsum : ∀ I ⊆ Finset.range n, ∑ i ∈ I, Function.update w n a i = ∑ i ∈ I, w i :=
        fun I hI => Finset.sum_congr rfl fun i hi =>
          Function.update_of_ne (Finset.mem_range.1 (hI hi)).ne _ _
      refine ⟨Function.update w n a, fun i hi => ?_, fun I hI => ?_⟩
      · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
        · rw [Function.update_self]
          exact ⟨h1, List.mem_cons_self⟩
        · rw [Function.update_of_ne hlt.ne]
          exact ⟨(hw1 i hlt).1, List.mem_cons_of_mem _ (hw1 i hlt).2⟩
      · have hI' : I.erase n ⊆ Finset.range n := fun i hi => by
          have h3 := Finset.mem_range.1 (hI (Finset.mem_of_mem_erase hi))
          exact Finset.mem_range.2
            (lt_of_le_of_ne (Nat.lt_succ_iff.1 h3) (Finset.ne_of_mem_erase hi))
        obtain ⟨r, hr, hrs⟩ := hw2 _ hI'
        by_cases hn : n ∈ I
        · refine ⟨a :: r, hr.cons_cons a, ?_⟩
          rw [List.sum_cons, hrs, ← Finset.add_sum_erase I _ hn, Function.update_self, hsum _ hI']
        · rw [Finset.erase_eq_of_notMem hn] at hrs hI'
          exact ⟨r, hr.cons a, by rw [hrs, hsum _ hI']⟩

/-- **Proposition 4.2.** If (S) fails for the separable infinite-dimensional Banach space `X`, then
`X` contains an isomorphic copy of `c₀`. -/
theorem proposition_4_2 [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hdim : ¬ FiniteDimensional ℝ X) (hS : ¬ PropertyS X) : ContainsC0 X := by
  have h0 : IsNode (sumTree X) [] := by
    intro α hα
    obtain ⟨N', -, hinf, F, y, hF, hy, h⟩ := lemma_4_4 hdim hS α hα (3 / 2) (by norm_num) univ
      infinite_univ
    refine ⟨[], trivial, (h N' Subset.rfl hinf).1.mono ?_⟩
    refine (cubes_subset_sumTree ?_).trans fun l hl => by simpa using hl
    rintro _ ⟨s, hs, rfl⟩
    exact hy s hs.1
  choose next hnext using fun l : {l : List X // IsNode (sumTree X) l} => l.2.exists_next
  let S : ℕ → {l : List X // IsNode (sumTree X) l} := fun n =>
    Nat.rec ⟨[], h0⟩ (fun _ l => ⟨next l :: l.1, hnext l⟩) n
  let q : ℕ → X := fun n => next (S n)
  have hfin : ∀ n, ∃ w : ℕ → X, (∀ i < n, ‖q i - w i‖ ≤ (1 / 2) ^ (i + 2) ∧ 1 / 2 ≤ ‖w i‖) ∧
      ∀ I ⊆ Finset.range n, ‖∑ i ∈ I, w i‖ ≤ 3 := by
    intro n
    obtain ⟨l', hl', hr⟩ := (S n).2 0 (Ordinal.omega_pos 1)
    obtain ⟨m, hm⟩ := rankGE_zero.1 hr
    obtain ⟨w, hw1, hw2⟩ := Close.exists_fun (q := q) (L := fun n => (S n).1) rfl (fun _ => rfl)
      n l' hl'
    refine ⟨w, fun i hi => ⟨(hw1 i hi).1, hm.1 _ ?_⟩, fun I hI => ?_⟩
    · exact List.mem_append_left _ (List.mem_reverse.2 (hw1 i hi).2)
    · obtain ⟨r, hr, hrs⟩ := hw2 I hI
      rw [← hrs, ← List.sum_reverse]
      exact hm.2 _ (hr.reverse.trans (List.sublist_append_left _ _))
  refine containsC0_of_bounded_sums (w := q) (ρ := 1 / 4) (C := 4) (by norm_num) (fun i => ?_)
    fun I => ?_
  · obtain ⟨w, hw, -⟩ := hfin (i + 1)
    obtain ⟨h1, h2⟩ := hw i (Nat.lt_succ_self i)
    have h3 : ((1 : ℝ) / 2) ^ (i + 2) ≤ (1 / 2) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 := norm_sub_norm_le (w i) (q i)
    rw [norm_sub_rev] at h4
    norm_num at h3 h2 ⊢
    linarith
  · obtain ⟨w, hw1, hw2⟩ := hfin (I.sup id + 1)
    have hI : I ⊆ Finset.range (I.sup id + 1) := fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have h1 : ‖∑ i ∈ I, (q i - w i)‖ ≤ 1 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans (sum_half_pow_le I))
      refine (hw1 i (Finset.mem_range.1 (hI hi))).1.trans ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 := hw2 I hI
    have h3 : ∑ i ∈ I, q i = ∑ i ∈ I, (q i - w i) + ∑ i ∈ I, w i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by abel
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith)

end branch

end SeparablePackingConstant
