import Conjectures.SeparablePackingConstant.C0Step

/-!
# Spaces that contain `c₀`: the lattice

Proposition 5.1 of `PROOF.md` and Section 4 of `LATTICE.md`: `γ*(X) ≤ 16/9` for every separable
space `X` that contains an isomorphic copy of `c₀`.
-/

namespace SeparablePackingConstant

open Set Filter Topology L1SumsPackingConstant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem sum_biUnion_le {α β : Type*} [DecidableEq β] {f : β → ℝ} (hf : ∀ b, 0 ≤ f b)
    (N : Finset α) (E : α → Finset β) :
    ∑ b ∈ N.biUnion E, f b ≤ ∑ n ∈ N, ∑ b ∈ E n, f b := by
  classical
  induction N using Finset.induction_on with
  | empty => simp
  | insert a N ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := E a) (s₂ := N.biUnion E) (f := f)
    linarith [Finset.sum_nonneg fun b (_ : b ∈ E a ∩ N.biUnion E) => hf b]

namespace Sys

variable {ε : ℝ} (S : Sys X ε)

theorem count_mono {I I' : Finset ℕ} (h : I ⊆ I') (w : X) : S.count I w ≤ S.count I' w :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem card_le_count {I J : Finset ℕ} (h : J ⊆ I) {w : X} (hw : ∀ i ∈ J, 2 * S.θ ≤ |S.φ i w|) :
    J.card ≤ S.count I w :=
  Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨h hi, hw i hi⟩

/-- On one of the two fresh blocks all coordinates of a short element `g + n d` are large. -/
theorem fresh_coord {Y : Submodule ℝ X} {J₁ J₂ I' : Finset ℕ} (h1 : J₁ ⊆ I') (h2 : J₂ ⊆ I')
    (hJ₁ : ∀ i ∈ J₁, ∀ p ∈ Y, ‖p‖ ≤ 11 → |S.φ i p - S.φ₀ p| ≤ S.c)
    (hJ₂ : ∀ i ∈ J₂, ∀ p ∈ Y, ‖p‖ ≤ 11 → |S.φ i p - S.φ₀ p| ≤ S.c)
    {s : ℕ → ℝ} (hs : ∀ i, IsSign (s i)) {σ : ℝ} (hs1 : ∀ i ∈ J₁, s i = σ)
    (hs2 : ∀ i ∈ J₂, s i = -σ) {a : ℝ} (ha0 : 0 ≤ a) (ha3 : a ≤ 3) {p : X} (hp : p ∈ Y) {n : ℝ}
    (hn : 1 ≤ |n|) (hw : ‖p + n • a • ∑ i ∈ I', s i • S.u i‖ < 8) :
    (∀ i ∈ J₁, |n| * (a - S.c) ≤ |S.φ i (p + n • a • ∑ i ∈ I', s i • S.u i)|) ∨
      ∀ i ∈ J₂, |n| * (a - S.c) ≤ |S.φ i (p + n • a • ∑ i ∈ I', s i • S.u i)| := by
  set v := ∑ i ∈ I', s i • S.u i with hv
  have hn0 : 0 < |n| := by linarith
  have hn0' : n ≠ 0 := abs_pos.1 hn0
  have hv1 : ‖v‖ ≤ 1 := S.hu I' s fun i _ => (hs i).abs.le
  have e : p + n • a • v = n • (n⁻¹ • p + a • v) := by
    rw [smul_add, smul_smul n n⁻¹, mul_inv_cancel₀ hn0', one_smul]
  have hq : ‖n⁻¹ • p‖ ≤ 11 := by
    rw [e, norm_smul, Real.norm_eq_abs] at hw
    have h3 : ‖n⁻¹ • p + a • v‖ < 8 := by
      nlinarith [norm_nonneg (n⁻¹ • p + a • v)]
    have h4 := norm_sub_le (n⁻¹ • p + a • v) (a • v)
    rw [add_sub_cancel_right, norm_smul a v, Real.norm_of_nonneg ha0] at h4
    nlinarith [norm_nonneg v]
  have hqY : n⁻¹ • p ∈ Y := Y.smul_mem _ hp
  have key : ∀ i ∈ I', |S.φ i (n⁻¹ • p) - S.φ₀ (n⁻¹ • p)| ≤ S.c →
      0 ≤ s i * S.φ₀ (n⁻¹ • p) → |n| * (a - S.c) ≤ |S.φ i (p + n • a • v)| := by
    intro i hi hc hpos
    rw [e, map_smul, smul_eq_mul, abs_mul]
    gcongr
    rw [map_add, map_smul (S.φ i) a v, smul_eq_mul, hv, S.φ_sum I' s hi]
    rw [abs_le] at hc
    rcases hs i with h | h <;> rw [h] at hpos ⊢
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  rcases le_total 0 (σ * S.φ₀ (n⁻¹ • p)) with h | h
  · exact Or.inl fun i hi => key i (h1 hi) (hJ₁ i hi _ hqY hq) (by rw [hs1 i hi]; exact h)
  · exact Or.inr fun i hi => key i (h2 hi) (hJ₂ i hi _ hqY hq) (by rw [hs2 i hi]; linarith)

/-- **One stage.** The group can be enlarged so that a given point `x` is covered. -/
theorem step {D : AddSubgroup X} {I : Finset ℕ} (h : S.Inv D I) (hε : 0 < ε) (hε2 : ε < 2 / 9)
    (x : X) : ∃ (D' : AddSubgroup X) (I' : Finset ℕ), D ≤ D' ∧ S.Inv D' I' ∧
      ∃ d ∈ D', ‖x - d‖ ≤ 2 - ε := by
  classical
  by_cases hx : ∀ g ∈ D, 2 - ε < ‖x + g‖
  swap
  · push Not at hx
    obtain ⟨g, hg, hgx⟩ := hx
    exact ⟨D, I, le_rfl, h, -g, neg_mem hg, by rwa [sub_neg_eq_add]⟩
  obtain ⟨Z, hZ, hDZ⟩ := h.fin
  obtain ⟨W, hW, hWsum⟩ := h.weight
  have hΛ := S.hΛ
  -- the number of elements of `D` of norm less than `16`
  set P := (finite_short h.sep hDZ 16).toFinset with hP
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℕ, 1 ≤ K ∧
      14 * (P.card : ℝ) * base ^ K < 1 / 8 - ∑ w ∈ W, base ^ S.count I w := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one base_pos.le base_lt_one).const_mul
      (14 * (P.card : ℝ))
    rw [mul_zero] at h1
    exact ((eventually_ge_atTop 1).and (h1.eventually (gt_mem_nhds (sub_pos.2 hWsum)))).exists
  set Y : Submodule ℝ X := Z ⊔ Submodule.span ℝ {x} with hY
  have hZY : Z ≤ Y := le_sup_left
  have hxY : x ∈ Y := le_sup_right (a := Z) (Submodule.mem_span_singleton_self x)
  obtain ⟨J₁, hJ₁c, hJ₁I, hJ₁⟩ := S.exists_fresh Y 11 I K
  obtain ⟨J₂, hJ₂c, hJ₂I, hJ₂⟩ := S.exists_fresh Y 11 (I ∪ J₁) K
  rw [Finset.disjoint_union_right] at hJ₂I
  obtain ⟨s, hs, ⟨σ, -, hs1, hs2⟩, y, a, ha1, ha2, ⟨m, e, heD, hy⟩, hdx, hfree⟩ :=
    S.exists_displacement h hε hε2 hx hJ₁I hJ₂I.1 hJ₂I.2.symm
  set I' := I ∪ J₁ ∪ J₂ with hI'
  set d := y + a • ∑ i ∈ I', s i • S.u i with hd
  have hJ₁I' : J₁ ⊆ I' := Finset.subset_union_right.trans Finset.subset_union_left
  have hJ₂I' : J₂ ⊆ I' := Finset.subset_union_right
  have hII' : I ⊆ I' := Finset.subset_union_left.trans Finset.subset_union_left
  have hyY : y ∈ Y := by
    rw [hy]; exact add_mem hxY (Y.smul_mem _ (add_mem hxY (hZY (hDZ e heD))))
  -- the coordinates of the new short elements
  have hnew : ∀ g ∈ D, ∀ n : ℤ, n ≠ 0 → ‖g + n • d‖ < 8 → ∃ J, J ⊆ I' ∧ J.card = K ∧
      ∀ i ∈ J, |(n : ℝ)| * (a - S.c) ≤ |S.φ i (g + n • d)| := by
    intro g hg n hn hw
    have e1 : g + n • d = (g + (n : ℝ) • y) + (n : ℝ) • a • ∑ i ∈ I', s i • S.u i := by
      rw [hd, ← Int.cast_smul_eq_zsmul ℝ, smul_add, add_assoc]
    rw [e1] at hw ⊢
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rcases S.fresh_coord hJ₁I' hJ₂I' hJ₁ hJ₂ hs hs1 hs2 (by linarith) (by linarith)
      (add_mem (hZY (hDZ g hg)) (Y.smul_mem _ hyY)) hn1 hw with h1 | h1
    exacts [⟨J₁, hJ₁I', hJ₁c, h1⟩, ⟨J₂, hJ₂I', hJ₂c, h1⟩]
  have hac : S.Λ ≤ a - S.c := by linarith [S.htc]
  have hnorm : ∀ g ∈ D, ∀ n : ℤ, n ≠ 0 → ‖g + n • d‖ < 8 → |(n : ℝ)| ≤ ‖g + n • d‖ := by
    intro g hg n hn hw
    obtain ⟨J, -, hJc, hJ⟩ := hnew g hg n hn hw
    obtain ⟨i, hi⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
    have h1 := (hJ i hi).trans (S.abs_φ_le i _)
    have h2 : |(n : ℝ)| * S.Λ ≤ |(n : ℝ)| * (a - S.c) := by gcongr
    exact le_of_mul_le_mul_left (by linarith : S.Λ * |(n : ℝ)| ≤ S.Λ * ‖g + n • d‖) (by linarith)
  set D' := D ⊔ AddSubgroup.zmultiples d with hD'
  have hmem : ∀ w ∈ D', ∃ g ∈ D, ∃ n : ℤ, w = g + n • d := by
    intro w hw
    obtain ⟨g, hg, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hw
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    exact ⟨g, hg, n, rfl⟩
  have hsep : ∀ w ∈ D', w ≠ 0 → 2 ≤ ‖w‖ := by
    intro w hw hw0
    obtain ⟨g, hg, n, rfl⟩ := hmem w hw
    by_cases hn : n = 0
    · subst hn
      rw [zero_smul, add_zero] at hw0 ⊢
      exact h.sep g hg hw0
    by_cases hn1 : n = 1
    · subst hn1; rw [one_smul]; exact hfree g hg
    by_cases hn2 : n = -1
    · subst hn2
      have h1 := hfree (-g) (neg_mem hg)
      rw [← norm_neg] at h1
      convert h1 using 2
      rw [neg_smul, one_smul]; abel
    by_contra! hlt
    have h1 := hnorm g hg n hn (by linarith)
    have h2 : (2 : ℤ) ≤ |n| := by
      rcases abs_cases n with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have h3 : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h2
    linarith
  have hdD' : d ∈ D' := le_sup_right (a := D) (AddSubgroup.mem_zmultiples d)
  have hfin : ∀ w ∈ D', w ∈ Z ⊔ Submodule.span ℝ {d} := by
    intro w hw
    obtain ⟨g, hg, n, rfl⟩ := hmem w hw
    refine add_mem (le_sup_left (b := Submodule.span ℝ {d}) (hDZ g hg)) ?_
    exact zsmul_mem (le_sup_right (a := Z) (Submodule.mem_span_singleton_self d)) n
  refine ⟨D', I', le_sup_left, ⟨hsep, ⟨_, inferInstance, hfin⟩, ?_⟩, d, hdD', by
    rw [norm_sub_rev]; exact hdx⟩
  set W' := (finite_short hsep hfin 8).toFinset.filter fun w => w ≠ 0 ∧ ‖w‖ < 8 with hW'
  have hmemW' : ∀ w, w ∈ W' ↔ w ∈ D' ∧ w ≠ 0 ∧ ‖w‖ < 8 := fun w => by
    simp only [hW', Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.le⟩, h.2⟩⟩
  refine ⟨W', hmemW', ?_⟩
  let N : Finset ℤ := (Finset.Icc (-7) 7).erase 0
  let E : ℤ → Finset X := fun n => W'.filter fun w => w - n • d ∈ D
  have hsub : W' ⊆ W ∪ N.biUnion E := by
    intro w hw
    obtain ⟨hwD, hw0, hw8⟩ := (hmemW' w).1 hw
    obtain ⟨g, hg, n, rfl⟩ := hmem w hwD
    rw [Finset.mem_union]
    by_cases hn : n = 0
    · subst hn
      rw [zero_smul, add_zero] at hw0 hw8 ⊢
      exact Or.inl ((hW g).2 ⟨hg, hw0, hw8⟩)
    · right
      have h1 := (hnorm g hg n hn hw8).trans_lt hw8
      have h2 : |n| < 8 := by exact_mod_cast h1
      rw [abs_lt] at h2
      refine Finset.mem_biUnion.2 ⟨n, Finset.mem_erase.2 ⟨hn, Finset.mem_Icc.2 (by omega)⟩,
        Finset.mem_filter.2 ⟨hw, by rwa [add_sub_cancel_right]⟩⟩
  have hEcard : ∀ n, (E n).card ≤ P.card := by
    intro n
    rcases (E n).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
    · simp [h0]
    · obtain ⟨hw₀', hw₀D⟩ := Finset.mem_filter.1 hw₀
      refine Finset.card_le_card_of_injOn (fun w => w - w₀) (fun w hw => ?_)
        fun _ _ _ _ hab => sub_left_injective hab
      obtain ⟨hw', hwD⟩ := Finset.mem_filter.1 hw
      have e1 : w - w₀ = (w - n • d) - (w₀ - n • d) := by abel
      refine (Set.Finite.mem_toFinset _).2 ⟨?_, ?_⟩
      · change w - w₀ ∈ D
        rw [e1]; exact sub_mem hwD hw₀D
      · linarith [norm_sub_le w w₀, ((hmemW' w).1 hw').2.2, ((hmemW' w₀).1 hw₀').2.2]
  have hE : ∀ n ∈ N, ∑ w ∈ E n, base ^ S.count I' w ≤ P.card * base ^ K := by
    intro n hn
    have hn0 : n ≠ 0 := (Finset.mem_erase.1 hn).1
    calc _ ≤ ∑ _w ∈ E n, base ^ K := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨hw', hwD⟩ := Finset.mem_filter.1 hw
          have e1 : w = (w - n • d) + n • d := by abel
          have hw8 := ((hmemW' w).1 hw').2.2
          rw [e1] at hw8
          obtain ⟨J, hJI, hJc, hJ⟩ := hnew _ hwD n hn0 hw8
          rw [← e1] at hJ
          refine pow_le_pow_of_le_one base_pos.le base_lt_one.le ?_
          rw [← hJc]
          refine S.card_le_count hJI fun i hi => le_trans ?_ (hJ i hi)
          have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
          have h3 := S.h51
          have h4 : 0 < S.Λ * ε := by positivity
          unfold θ
          nlinarith
      _ = (E n).card * base ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have := base_pos
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hEcard n)) (by positivity)
  have hpos : ∀ w, 0 ≤ base ^ S.count I' w := fun w => by have := base_pos; positivity
  have hNc : N.card = 14 := by decide
  calc ∑ w ∈ W', base ^ S.count I' w ≤ ∑ w ∈ W ∪ N.biUnion E, base ^ S.count I' w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hpos w
    _ ≤ ∑ w ∈ W, base ^ S.count I' w + ∑ w ∈ N.biUnion E, base ^ S.count I' w := by
        have h1 := Finset.sum_union_inter (s₁ := W) (s₂ := N.biUnion E)
          (f := fun w => base ^ S.count I' w)
        linarith [Finset.sum_nonneg fun w (_ : w ∈ W ∩ N.biUnion E) => hpos w]
    _ ≤ ∑ w ∈ W, base ^ S.count I w + ∑ n ∈ N, ∑ w ∈ E n, base ^ S.count I' w := by
        refine add_le_add (Finset.sum_le_sum fun w _ =>
          pow_le_pow_of_le_one base_pos.le base_lt_one.le (S.count_mono hII' w)) ?_
        exact sum_biUnion_le hpos N E
    _ ≤ ∑ w ∈ W, base ^ S.count I w + ∑ _n ∈ N, (P.card : ℝ) * base ^ K := by
        exact add_le_add le_rfl (Finset.sum_le_sum hE)
    _ < 1 / 8 := by
        rw [Finset.sum_const, hNc, nsmul_eq_mul]; push_cast; linarith

end Sys

/-- **Proposition 5.1, lattice form (Section 4 of `LATTICE.md`).** If the separable space `X`
contains an isomorphic copy of `c₀`, then `γ*(X) ≤ 16/9`. -/
theorem ContainsC0.gammaStar_le [TopologicalSpace.SeparableSpace X] (h : ContainsC0 X) :
    gammaStar X ≤ ENNReal.ofReal (16 / 9) := by
  have key : ∀ ε : ℝ, 0 < ε → ε < 2 / 9 → gammaStar X ≤ ENNReal.ofReal (2 - ε) := by
    intro ε hε hε2
    obtain ⟨S⟩ := h.nonempty_sys hε hε2
    choose D' I' h1 h2 h3 using fun (p : {p : AddSubgroup X × Finset ℕ // S.Inv p.1 p.2}) x =>
      S.step p.2 hε hε2 x
    let x := TopologicalSpace.denseSeq X
    let q : ℕ → {p : AddSubgroup X × Finset ℕ // S.Inv p.1 p.2} := fun n =>
      Nat.rec ⟨(⊥, ∅), S.inv_bot⟩ (fun n p => ⟨(D' p (x n), I' p (x n)), h2 p (x n)⟩) n
    have hmono : Monotone fun n => (q n).1.1 := monotone_nat_of_le_succ fun n => h1 (q n) (x n)
    have hmem : ∀ w, w ∈ ⨆ n, (q n).1.1 ↔ ∃ n, w ∈ (q n).1.1 := fun w =>
      AddSubgroup.mem_iSup_of_directed hmono.directed_le
    refine L1SumsPackingConstant.gammaStar_le (by linarith) (⨆ n, (q n).1.1)
      (twoSeparated_subgroup fun w hw hw0 => ?_)
      fun η hη => rdense_of_dense (TopologicalSpace.denseRange_denseSeq X) (fun n => ?_) hη
    · obtain ⟨n, hn⟩ := (hmem w).1 hw
      exact (q n).2.sep w hn hw0
    · obtain ⟨d, hd, hdx⟩ := h3 (q n) (x n)
      exact ⟨d, (hmem d).2 ⟨n + 1, hd⟩, hdx⟩
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have h1 : 0 < min (η : ℝ) (1 / 9) := lt_min hη' (by norm_num)
  refine (key (2 / 9 - min (η : ℝ) (1 / 9)) (by linarith [min_le_right (η : ℝ) (1 / 9)])
    (by linarith)).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by norm_num) hη'.le]
  exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left (η : ℝ) (1 / 9)])

end SeparablePackingConstant
