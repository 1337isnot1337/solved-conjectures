import Conjectures.UnexpectedParametersAcyclic.Defs

/-!
# The realization of the barycentric subdivision

The barycentric subdivision of a complex has the same geometric realization, up to homeomorphism.
-/

namespace UnexpectedParametersAcyclic

open Finset HollebenSkeletonQuestions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonnegative weight on finite sets that is supported on a chain of nonempty sets. -/
structure IsChainWeight (z : Finset V → ℝ) : Prop where
  nonneg : ∀ G, 0 ≤ z G
  chain : ∀ G H, z G ≠ 0 → z H ≠ 0 → G ⊆ H ∨ H ⊆ G
  empty : z ∅ = 0

/-- The total weight of the sets that contain `v`. -/
def cover (z : Finset V → ℝ) (v : V) : ℝ := ∑ G, if v ∈ G then z G else 0

/-- The support of a function. -/
noncomputable def supp (x : V → ℝ) : Finset V := by classical exact univ.filter fun v => x v ≠ 0

omit [DecidableEq V] in
theorem mem_supp {x : V → ℝ} {v : V} : v ∈ supp x ↔ x v ≠ 0 := by simp [supp]

theorem le_cover {z : Finset V → ℝ} (hz : IsChainWeight z) {G : Finset V} {v : V} (hv : v ∈ G) :
    z G ≤ cover z v := by
  have := single_le_sum (f := fun G => if v ∈ G then z G else 0)
    (fun G _ => by split_ifs; exacts [hz.nonneg G, le_rfl]) (mem_univ G)
  rwa [ite_eq_left hv] at this

theorem subset_supp {z : Finset V → ℝ} (hz : IsChainWeight z) {G : Finset V} (hG : z G ≠ 0) :
    G ⊆ supp (cover z) := fun _ hv =>
  mem_supp.mpr (((hz.nonneg G).lt_of_ne' hG).trans_le (le_cover hz hv)).ne'

theorem exists_cover_eq {z : Finset V → ℝ} (hz : IsChainWeight z)
    (hS : (supp (cover z)).Nonempty) :
    ∃ v ∈ supp (cover z), cover z v = z (supp (cover z)) := by
  classical
  let S := supp (cover z)
  obtain ⟨G₀, hG₀, hmax⟩ : ∃ G₀ : Finset V, G₀ ⊂ S ∧ ∀ G, z G ≠ 0 → G ≠ S → G ⊆ G₀ := by
    rcases (univ.filter fun G => z G ≠ 0 ∧ G ≠ S).eq_empty_or_nonempty with h | h
    · refine ⟨∅, empty_ssubset.mpr hS, fun G h1 h2 => ?_⟩
      exact absurd (mem_filter.mpr ⟨mem_univ _, h1, h2⟩) (h ▸ notMem_empty G)
    · obtain ⟨G₀, h1, h2⟩ := exists_max_image _ card h
      obtain ⟨-, h3, h4⟩ := mem_filter.mp h1
      refine ⟨G₀, Finset.ssubset_iff_subset_ne.mpr ⟨subset_supp hz h3, h4⟩, fun G h5 h6 => ?_⟩
      rcases hz.chain G G₀ h5 h3 with h | h
      · exact h
      · exact (eq_of_subset_of_card_le h (h2 G (mem_filter.mpr ⟨mem_univ _, h5, h6⟩))).ge
  obtain ⟨v, hv, hv'⟩ := exists_of_ssubset hG₀
  refine ⟨v, hv, ?_⟩
  rw [cover, sum_eq_single S]
  · exact ite_eq_left hv
  · intro G _ hG
    by_cases h : v ∈ G
    · rw [ite_eq_left h]
      by_contra h0
      exact hv' (hmax G h0 hG h)
    · exact ite_eq_right h
  · intro h; exact absurd (mem_univ _) h

theorem cover_update {z : Finset V → ℝ} (S : Finset V) (c : ℝ) (v : V) :
    cover (Function.update z S c) v = cover z v + if v ∈ S then c - z S else 0 := by
  have h : ∀ G, (if v ∈ G then Function.update z S c G else 0) =
      (if v ∈ G then z G else 0) + if G = S then (if v ∈ S then c - z S else 0) else 0 := by
    intro G
    by_cases hG : G = S
    · subst hG; split_ifs <;> simp_all
    · simp [hG]
  rw [cover, sum_congr rfl fun G _ => h G, sum_add_distrib, sum_ite_eq' univ S]
  simp [cover]

omit [Fintype V] in
theorem IsChainWeight.update_zero {z : Finset V → ℝ} (hz : IsChainWeight z) (S : Finset V) :
    IsChainWeight (Function.update z S 0) := by
  have h : ∀ G, Function.update z S 0 G ≠ 0 → z G ≠ 0 := fun G hG => by
    by_cases h : G = S
    · subst h; simp at hG
    · rwa [Function.update_of_ne h] at hG
  refine ⟨fun G => ?_, fun G H hG hH => hz.chain G H (h G hG) (h H hH), ?_⟩
  · by_cases h : G = S
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hz.nonneg G
  · by_contra h'; exact h _ h' hz.empty

theorem chainWeight_unique : ∀ (n : ℕ) (z z' : Finset V → ℝ), IsChainWeight z → IsChainWeight z' →
    cover z = cover z' → #(supp (cover z)) = n → z = z' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z z' hz hz' h hn
    rcases (supp (cover z)).eq_empty_or_nonempty with hS | hS
    · have h0 : ∀ w : Finset V → ℝ, IsChainWeight w → cover w = cover z → w = 0 := by
        intro w hw hwz
        funext G
        by_contra hG
        have h1 := subset_supp hw hG
        rw [hwz, hS, subset_empty] at h1
        exact hG (h1 ▸ hw.empty)
      rw [h0 z hz rfl, h0 z' hz' h.symm]
    · obtain ⟨v, hv, hv1⟩ := exists_cover_eq hz hS
      obtain ⟨v', hv', hv1'⟩ := exists_cover_eq hz' (h ▸ hS)
      rw [← h] at hv' hv1'
      have h1 : z (supp (cover z)) = z' (supp (cover z)) :=
        le_antisymm (hv1' ▸ le_cover hz hv') (hv1 ▸ (congrFun h v).symm ▸ le_cover hz' hv)
      let S := supp (cover z)
      have h2 : cover (Function.update z S 0) = cover (Function.update z' S 0) := by
        funext w
        rw [cover_update, cover_update, ← h, h1]
      have hlt : supp (cover (Function.update z S 0)) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨v, hv, fun hv2 => mem_supp.mp hv2 ?_⟩
          rw [cover_update, ite_eq_left hv, hv1]; ring
        · intro w hw
          by_contra hwS
          refine mem_supp.mp hw ?_
          rw [cover_update, ite_eq_right hwS, add_zero]
          by_contra hw2
          exact hwS (mem_supp.mpr hw2)
      have h3 := ih _ (hn ▸ card_lt_card hlt) _ _ (hz.update_zero S) (hz'.update_zero S) h2 rfl
      funext G
      by_cases hG : G = S
      · rw [hG]; exact h1
      · simpa [Function.update_of_ne hG] using congrFun h3 G

theorem exists_chainWeight : ∀ (n : ℕ) (x : V → ℝ), (∀ v, 0 ≤ x v) → #(supp x) = n →
    ∃ z : Finset V → ℝ, IsChainWeight z ∧ cover z = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    rcases (supp x).eq_empty_or_nonempty with hS | hS
    · refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ _ h => absurd rfl h, rfl⟩, ?_⟩
      funext v
      by_contra h
      have : v ∈ supp x := mem_supp.mpr (by simpa [cover, eq_comm] using h)
      rw [hS] at this
      exact notMem_empty _ this
    · obtain ⟨v, hv, hmin⟩ := exists_min_image _ x hS
      let S := supp x
      let x' : V → ℝ := fun w => x w - if w ∈ S then x v else 0
      have hsub : supp x' ⊆ S := fun w hw => by
        by_contra h
        have h1 : x w = 0 := by_contra fun h' => h (mem_supp.mpr h')
        exact mem_supp.mp hw (by simp only [x']; rw [ite_eq_right h, h1, sub_zero])
      have hv0 : v ∉ supp x' := fun h => mem_supp.mp h (by
        simp only [x']; rw [ite_eq_left hv, sub_self])
      obtain ⟨z, hz, hzx⟩ := ih _ (hn ▸ card_lt_card
        ((Finset.ssubset_iff_of_subset hsub).mpr ⟨v, hv, hv0⟩)) x' (fun w => by
          simp only [x']
          split_ifs with h
          · exact sub_nonneg.mpr (hmin w h)
          · simpa using hx w) rfl
      have hle : ∀ G, z G ≠ 0 → G ⊆ supp x' := fun G hG => hzx ▸ subset_supp hz hG
      have hzS : z S = 0 := by
        by_contra h
        exact hv0 (hle S h hv)
      refine ⟨Function.update z S (x v), ⟨fun G => ?_, fun G H hG hH => ?_, ?_⟩, ?_⟩
      · by_cases h : G = S
        · subst h; simpa using hx v
        · rw [Function.update_of_ne h]; exact hz.nonneg G
      · by_cases h : G = S
        · by_cases h' : H = S
          · exact .inl (h.trans h'.symm).le
          · rw [Function.update_of_ne h'] at hH
            exact .inr (h ▸ (hle H hH).trans hsub)
        · rw [Function.update_of_ne h] at hG
          by_cases h' : H = S
          · exact .inl (h' ▸ (hle G hG).trans hsub)
          · rw [Function.update_of_ne h'] at hH
            exact hz.chain G H hG hH
      · rw [Function.update_of_ne hS.ne_empty.symm]; exact hz.empty
      · funext w
        rw [cover_update, hzx, hzS, sub_zero]
        simp only [x']
        ring

/-! ### The homeomorphism -/

variable (Γ : PreAbstractSimplicialComplex V)

/-- The weight on finite sets given by a point of the subdivision. -/
noncomputable def weight (y : Γ → ℝ) (G : Finset V) : ℝ := by
  classical exact if h : G ∈ Γ then y ⟨G, h⟩ / #G else 0

omit [Fintype V] [DecidableEq V] in
theorem weight_coe (y : Γ → ℝ) (G : Γ) : weight Γ y G.1 = y G / #G.1 := by
  rw [weight, dite_eq_left G.2]

omit [Fintype V] [DecidableEq V] in
theorem card_ne_zero_of_face (G : Γ) : (#G.1 : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (card_pos.mpr (Γ.isRelLowerSet_faces G.2).1).ne'

theorem cover_weight (y : Γ → ℝ) (v : V) :
    cover (weight Γ y) v = ∑ G : Γ, if v ∈ G.1 then y G / #G.1 else 0 := by
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun G hG => ?_) fun G => ?_
  · have : G ∉ Γ := fun h => hG ⟨⟨G, h⟩, rfl⟩
    rw [weight, dite_eq_right this, ite_self]
  · rw [weight_coe]

variable {Γ}

omit [DecidableEq V] in
theorem isChainWeight_weight {y : Γ → ℝ} (hy : y ∈ realization (subdivision Γ)) :
    IsChainWeight (weight Γ y) := by
  obtain ⟨h0, -, c, hc, hyc⟩ := hy
  have hmem : ∀ G, weight Γ y G ≠ 0 → ∃ h : G ∈ Γ, ⟨G, h⟩ ∈ c := fun G hG => by
    by_cases h : G ∈ Γ
    · refine ⟨h, hyc _ fun h' => hG ?_⟩
      rw [weight, dite_eq_left h, h', zero_div]
    · exact absurd (by rw [weight, dite_eq_right h]) hG
  refine ⟨fun G => ?_, fun G H hG hH => ?_, ?_⟩
  · rw [weight]
    split_ifs with h
    · exact div_nonneg (h0 _) (Nat.cast_nonneg _)
    · exact le_rfl
  · obtain ⟨h1, h2⟩ := hmem G hG
    obtain ⟨h3, h4⟩ := hmem H hH
    exact hc.2 _ h2 _ h4
  · by_contra h
    obtain ⟨h1, -⟩ := hmem ∅ h
    exact not_nonempty_empty (Γ.isRelLowerSet_faces h1).1

theorem sum_cover_weight (y : Γ → ℝ) : ∑ v, cover (weight Γ y) v = ∑ G, y G := by
  simp only [cover_weight]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
  exact mul_div_cancel₀ _ (card_ne_zero_of_face Γ G)

/-- The map from the subdivision to the complex that sends each vertex to the barycentre. -/
noncomputable def barycentric (y : realization (subdivision Γ)) : realization Γ :=
  ⟨cover (weight Γ y.1), by
    have hw := isChainWeight_weight y.2
    have h1 : ∑ v, cover (weight Γ y.1) v = 1 := (sum_cover_weight _).trans y.2.2.1
    refine ⟨fun v => sum_nonneg fun G _ => ?_, h1, supp (cover (weight Γ y.1)), ?_,
      fun v hv => mem_supp.mpr hv⟩
    · split_ifs
      exacts [hw.nonneg G, le_rfl]
    · have hS : (supp (cover (weight Γ y.1))).Nonempty := by
        obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero
          (h1 ▸ one_ne_zero : ∑ v, cover (weight Γ y.1) v ≠ 0)
        exact ⟨v, mem_supp.mpr hv⟩
      obtain ⟨v, hv, h2⟩ := exists_cover_eq hw hS
      by_contra h
      rw [weight, dite_eq_right h] at h2
      exact mem_supp.mp hv h2⟩

theorem continuous_barycentric : Continuous (barycentric (Γ := Γ)) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  simp only [cover_weight]
  refine continuous_finsetSum _ fun G _ => ?_
  split_ifs
  · exact ((continuous_apply G).comp continuous_subtype_val).div_const _
  · exact continuous_const

theorem barycentric_injective : (barycentric (Γ := Γ)).Injective := by
  intro y y' h
  have h1 := chainWeight_unique _ _ _ (isChainWeight_weight y.2) (isChainWeight_weight y'.2)
    (congrArg Subtype.val h) rfl
  ext G
  have h2 := congrFun h1 G.1
  rw [weight_coe, weight_coe] at h2
  exact (div_left_inj' (card_ne_zero_of_face Γ G)).mp h2

theorem barycentric_surjective : (barycentric (Γ := Γ)).Surjective := by
  classical
  rintro ⟨x, h0, h1, s, hs, hxs⟩
  obtain ⟨z, hz, rfl⟩ := exists_chainWeight _ x h0 rfl
  have hΓ : ∀ G, z G ≠ 0 → G ∈ Γ := fun G hG => by
    have hne : G.Nonempty := nonempty_iff_ne_empty.mpr fun e => hG (e ▸ hz.empty)
    exact (Γ.isRelLowerSet_faces hs).2
      (fun v hv => hxs v (mem_supp.mp (subset_supp hz hG hv))) hne
  let y : Γ → ℝ := fun G => z G.1 * #G.1
  have hw : weight Γ y = z := by
    funext G
    by_cases h : G ∈ Γ
    · rw [weight, dite_eq_left h]
      exact mul_div_cancel_right₀ _ (card_ne_zero_of_face Γ ⟨G, h⟩)
    · rw [weight, dite_eq_right h]
      by_contra h'
      exact h (hΓ G (Ne.symm h'))
  have hsum : ∑ G, y G = 1 := by rw [← sum_cover_weight, hw]; exact h1
  refine ⟨⟨y, fun G => mul_nonneg (hz.nonneg _) (Nat.cast_nonneg _), hsum,
    univ.filter fun G => y G ≠ 0, ⟨?_, ?_⟩, fun G hG => by simpa using hG⟩, Subtype.ext ?_⟩
  · obtain ⟨G, -, hG⟩ := exists_ne_zero_of_sum_ne_zero (hsum ▸ one_ne_zero : ∑ G, y G ≠ 0)
    exact ⟨G, by simpa using hG⟩
  · intro G hG H hH
    exact hz.chain _ _ (left_ne_zero_of_mul (mem_filter.mp hG).2)
      (left_ne_zero_of_mul (mem_filter.mp hH).2)
  · change cover (weight Γ y) = cover z
    rw [hw]

omit [DecidableEq V] in
theorem isCompact_realization (Δ : PreAbstractSimplicialComplex V) : IsCompact (realization Δ) := by
  have h1 : IsCompact (Set.Icc (0 : V → ℝ) 1) := isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun x hx => ⟨hx.1, fun v => ?_⟩
  · have : realization Δ = {x | ∀ v, 0 ≤ x v} ∩ ({x | ∑ v, x v = 1} ∩
        ⋃ s : {s // s ∈ Δ}, {x | ∀ v, v ∉ s.1 → x v = 0}) := by
      ext x
      simp only [realization, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Subtype.exists,
        exists_prop]
      refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun s =>
        and_congr_right fun _ => forall_congr' fun v => not_imp_comm
    rw [this]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_iUnion_of_finite fun s => ?_))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    · exact isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  · exact (single_le_sum (fun w _ => hx.1 w) (mem_univ v)).trans hx.2.1.le

/-- The realization of the barycentric subdivision is homeomorphic to that of the complex. -/
theorem nonempty_subdivision_homeomorph (Γ : PreAbstractSimplicialComplex V) :
    Nonempty (realization (subdivision Γ) ≃ₜ realization Γ) := by
  have : CompactSpace (realization (subdivision Γ)) :=
    isCompact_iff_compactSpace.mp (isCompact_realization _)
  exact ⟨continuous_barycentric.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨barycentric_injective, barycentric_surjective⟩)⟩

end UnexpectedParametersAcyclic
