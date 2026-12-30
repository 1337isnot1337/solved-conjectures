import Conjectures.ToleranceOneLeray.Collapse

/-!
# A bound for all tolerances

This module proves Proposition 7 of the written proof.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k] {ε : V → Finset V → k}

theorem RegLE.res {X : Set (Finset V)} {m : ℕ} (h : RegLE ε X m) (S : Finset V) :
    RegLE ε (res X S) m := fun W s hs => by
  have e : ToleranceOneLeray.res (ToleranceOneLeray.res X S) W =
      ToleranceOneLeray.res X (S ∩ W) := by
    ext F; simp only [ToleranceOneLeray.res, Set.mem_ofPred_eq, subset_inter_iff, and_assoc]
  rw [e]; exact h _ s hs

/-- If the removal of less than `j` points of `F` never gives a face of the `d`-Leray complex `K`,
then `F` has at most `(d + 1) ^ j` subsets with `j` points whose removal gives a face. -/
theorem card_removals_le (hε : Inc ε) {K : Set (Finset V)} (hK : Down K) {d : ℕ}
    (h : RegLE ε K d) (j : ℕ) : ∀ (F : Finset V) (𝓜 : Finset (Finset V)),
      (∀ C, #C < j → F \ C ∉ K) → (∀ M ∈ 𝓜, M ⊆ F ∧ #M = j ∧ F \ M ∈ K) → #𝓜 ≤ (d + 1) ^ j := by
  induction j with
  | zero =>
    intro F 𝓜 _ h𝓜
    rw [pow_zero, card_le_one]
    intro a ha b hb
    rw [card_eq_zero.mp (h𝓜 a ha).2.1, card_eq_zero.mp (h𝓜 b hb).2.1]
  | succ j ih =>
    intro F 𝓜 hF h𝓜
    have hFK : F ∉ K := by simpa using hF ∅ (by simp)
    obtain ⟨e, heF, heK, hmin⟩ := exists_minimal_nonface hFK
    have he := card_minimal_nonface hε hK h heK hmin
    let N : V → Finset (Finset V) := fun y => (𝓜.filter fun M => y ∈ M).image fun M => M.erase y
    have h1 : 𝓜 ⊆ e.biUnion fun y => (N y).image (insert y) := fun M hM => by
      obtain ⟨y, hy, hyM⟩ : ∃ y ∈ e, y ∈ M := by
        by_contra h2
        push Not at h2
        exact heK (hK _ (h𝓜 M hM).2.2 _ fun y hy => mem_sdiff.mpr ⟨heF hy, h2 y hy⟩)
      exact mem_biUnion.mpr ⟨y, hy, mem_image.mpr ⟨M.erase y,
        mem_image_of_mem _ (mem_filter.mpr ⟨hM, hyM⟩), insert_erase hyM⟩⟩
    have h2 : ∀ y ∈ e, #((N y).image (insert y)) ≤ (d + 1) ^ j := fun y hy => by
      refine card_image_le.trans (ih (F.erase y) (N y) (fun C hC h3 => ?_) fun M' hM' => ?_)
      · refine hF (insert y C) ((card_insert_le _ _).trans_lt (by omega)) ?_
        convert h3 using 1
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      · obtain ⟨M, hM, rfl⟩ := mem_image.mp hM'
        obtain ⟨hM, hyM⟩ := mem_filter.mp hM
        obtain ⟨h3, h4, h5⟩ := h𝓜 M hM
        refine ⟨erase_subset_erase _ h3, by rw [card_erase_of_mem hyM, h4]; rfl, ?_⟩
        convert h5 using 1
        ext x; simp only [mem_sdiff, mem_erase]
        constructor
        · rintro ⟨⟨h6, h7⟩, h8⟩
          exact ⟨h7, fun h9 => h8 ⟨h6, h9⟩⟩
        · rintro ⟨h6, h7⟩
          exact ⟨⟨fun e => h7 (e ▸ hyM), h6⟩, fun h8 => h7 h8.2⟩
    calc #𝓜 ≤ #e * (d + 1) ^ j := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ h2)
      _ ≤ (d + 1) ^ (j + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ he

/-- The regularity bound behind Proposition 7. -/
theorem regLE_tolerance_succ (hε : Inc ε) {K : Set (Finset V)} (hK : Down K) {d : ℕ}
    (h : RegLE ε K d) {j l : ℕ} (hl : RegLE ε (tolerance K j) l) :
    RegLE ε (tolerance K (j + 1)) (l + (d + 1) ^ (j + 1) * (d + (j + 1) + 1)) := by
  have hT := down_tolerance hK j
  have hT' := down_tolerance hK (j + 1)
  have hsub : tolerance K j ⊆ tolerance K (j + 1) := fun F ⟨η, h1, h2, h3⟩ => ⟨η, h1, h2, by omega⟩
  -- the removal of `j` points from a set outside `T_j(K)` does not give a face
  have hout : ∀ F ∉ tolerance K j, ∀ C, #C < j + 1 → F \ C ∉ K := fun F hF C hC h1 =>
    hF ⟨_, h1, sdiff_subset, (card_le_card (by
      intro x hx; simp only [mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1)).trans
        (Nat.lt_succ_iff.mp hC)⟩
  let A := tolerance K (j + 1) \ tolerance K j
  let B : Finset V → Set (Finset V) := fun M => {F | F ∈ A ∧ M ⊆ F ∧ #M = j + 1 ∧ F \ M ∈ K}
  have hU : A = {F | ∃ M ∈ (univ : Finset (Finset V)), F ∈ B M} := by
    ext F
    constructor
    · intro hF
      obtain ⟨⟨η, h1, h2, h3⟩, h4⟩ := hF
      have h5 : #(F \ η) = j + 1 := le_antisymm h3 (by
        by_contra h5
        exact h4 ⟨η, h1, h2, by omega⟩)
      refine ⟨F \ η, mem_univ _, ⟨⟨η, h1, h2, h3⟩, h4⟩, sdiff_subset, h5, ?_⟩
      rwa [Finset.sdiff_sdiff_eq_self h2]
    · rintro ⟨M, -, h1⟩; exact h1.1
  refine RegLE.extension hε (down_ordConnected hT') hsub (down_downIn hT _) (hl.mono (by omega))
    fun W s hs => ?_
  change RelExact ε (res A W) s
  rw [hU]
  refine relExact_biUnion hε (C := A) (ordConnected_diff hT' hT) W _ B
    (l + (d + 1) ^ (j + 1) * (d + (j + 1) + 1) + 1) (fun M F hF => hF.1)
    (fun M F hF G hG hGF => ?_) (fun 𝓜 _ hne s hs => ?_) s (by omega)
  · obtain ⟨-, h1, hM, h2⟩ := hF
    have h3 : M ⊆ G := by
      by_contra h3
      have h4 : #(M ∩ G) < j + 1 := (card_lt_card
        ⟨inter_subset_left, fun h5 => h3 (h5.trans inter_subset_right)⟩).trans_eq hM
      refine hout G hG.2 _ h4 (hK _ h2 _ fun x hx => ?_)
      simp only [mem_sdiff, mem_inter, not_and] at hx ⊢
      exact ⟨hGF hx.1, fun h6 => hx.2 h6 hx.1⟩
    exact ⟨hG, h3, hM, hK _ h2 _ (sdiff_subset_sdiff hGF subset_rfl)⟩
  · rcases {F | ∀ M ∈ 𝓜, F ∈ B M}.eq_empty_or_nonempty with h1 | ⟨F₀, hF₀⟩
    · rw [h1]
      convert relExact_empty (ε := ε) s
      ext F; simp [res]
    have hcard : #𝓜 ≤ (d + 1) ^ (j + 1) := by
      obtain ⟨M, hM⟩ := hne
      exact card_removals_le hε hK h (j + 1) F₀ 𝓜 (hout F₀ (hF₀ M hM).1.2) fun M hM =>
        (hF₀ M hM).2
    let M₀ : Finset V := 𝓜.biUnion id
    have hM₀ : #M₀ ≤ #𝓜 * (j + 1) :=
      card_biUnion_le_card_mul _ _ _ fun M hM => (hF₀ M hM).2.2.1.le
    have hMM : ∀ M ∈ 𝓜, M ⊆ M₀ := fun M hM => subset_biUnion_of_mem id hM
    let X : Set (Finset V) := {F | ∀ M ∈ 𝓜, F ∈ lnk K (M₀ \ M)}
    have hXd : Down X := fun F hF G hG M hM => hK.link _ F (hF M hM) G hG
    have hX : RegLE ε X (#𝓜 * d) :=
      RegLE.iInter hε 𝓜 (fun M _ => hK.link _) fun M _ => h.link hε hK _
    have hZ : RegLE ε (X ∩ lnk (tolerance K j) M₀) (#𝓜 * d + l) :=
      hX.inter hε hXd (hT.link _) (hl.link hε hT _)
    have hdisj : ∀ (D : Set (Finset V)), ∀ F ∈ res D (univ \ M₀), Disjoint M₀ F := fun D F hF =>
      (subset_sdiff.mp hF.2).2.symm
    let P : Set (Finset V) := {F | ∀ M ∈ 𝓜, M ⊆ F ∧ F \ M ∈ K}
    have hP : P = shift M₀ (res X (univ \ M₀)) := by
      ext F
      have h1 : M₀ ⊆ F → ∀ M ∈ 𝓜, F \ M₀ ∪ M₀ \ M = F \ M := fun h1 M hM => by
        ext x
        have h2 := @hMM M hM x
        have h3 := @h1 x
        simp only [mem_union, mem_sdiff]
        tauto
      constructor
      · intro hF
        have h2 : M₀ ⊆ F := biUnion_subset.mpr fun M hM => (hF M hM).1
        refine ⟨h2, fun M hM => ⟨sdiff_disjoint.mono_right sdiff_subset, ?_⟩,
          sdiff_subset_sdiff (subset_univ _) subset_rfl⟩
        rw [h1 h2 M hM]; exact (hF M hM).2
      · rintro ⟨h2, h3, -⟩ M hM
        exact ⟨(hMM M hM).trans h2, h1 h2 M hM ▸ (h3 M hM).2⟩
    have hPT : P ∩ tolerance K j =
        shift M₀ (res (X ∩ lnk (tolerance K j) M₀) (univ \ M₀)) := by
      rw [hP]
      ext F
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨h1, ⟨h2, sdiff_disjoint, by rwa [sdiff_union_of_subset h1]⟩, h3⟩
      · rintro ⟨h1, ⟨h2, -, h4⟩, h3⟩
        rw [sdiff_union_of_subset h1] at h4
        exact ⟨⟨h1, h2, h3⟩, h4⟩
    have hB : {F | ∀ M ∈ 𝓜, F ∈ B M} = P \ (P ∩ tolerance K j) := by
      ext F
      constructor
      · intro hF
        obtain ⟨M, hM⟩ := hne
        exact ⟨fun M hM => ⟨(hF M hM).2.1, (hF M hM).2.2.2⟩, fun h1 => (hF M hM).1.2 h1.2⟩
      · rintro ⟨h1, h2⟩ M hM
        have h3 := (hF₀ M hM).2.2.1
        obtain ⟨h4, h5⟩ := h1 M hM
        refine ⟨⟨⟨_, h5, sdiff_subset, ?_⟩, fun h6 => h2 ⟨h1, h6⟩⟩, h4, h3, h5⟩
        rw [Finset.sdiff_sdiff_eq_self h4, h3]
    have hPreg : RegLE ε P (#𝓜 * d + #M₀) := by
      rw [hP]; exact (hX.res _).shift_points hε M₀ (hdisj _)
    have hPTreg : RegLE ε (P ∩ tolerance K j) (#𝓜 * d + l + #M₀) := by
      rw [hPT]; exact (hZ.res _).shift_points hε M₀ (hdisj _)
    have hPo : P.OrdConnected := ⟨fun F hF G hG H hH M hM => ⟨(hF M hM).1.trans hH.1,
      hK _ (hG M hM).2 _ (sdiff_subset_sdiff hH.2 subset_rfl)⟩⟩
    rw [hB]
    refine RegLE.quotient hε hPo Set.inter_subset_left
      (fun F hF G hG hGF => ⟨hG, hT _ hF.2 _ hGF⟩) (hPreg.mono (by omega)) hPTreg W s ?_
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hcard
    have h1 : 0 < #𝓜 := hne.card_pos
    rw [hc] at hs
    have h2 : (#𝓜 + c) * (d + (j + 1) + 1) =
        #𝓜 * d + #𝓜 * (j + 1) + #𝓜 + c * (d + (j + 1) + 1) := by ring
    rw [h2] at hs
    have h3 : 0 ≤ c * (d + (j + 1) + 1) := Nat.zero_le _
    omega

/-- **Proposition 7**, the recursive bound. If `K` is `d`-Leray and `t ≥ 1`, then
`L(T_t(K)) ≤ L(T_{t-1}(K)) + (d + 1)^t (d + t + 1)`. -/
theorem proposition_seven {K : Set (Finset V)} (hK : Down K) {d : ℕ} (h : IsLeray k K d) {t : ℕ}
    (ht : 1 ≤ t) : lerayNumber k (tolerance K t) ≤
      lerayNumber k (tolerance K (t - 1)) + (d + 1) ^ t * (d + t + 1) := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hε := inc_orderSign (K := k) o
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  exact isLeray_iff_lerayNumber_le.mp ((isLeray_iff hε (down_tolerance hK _)).mpr
    (regLE_tolerance_succ hε hK ((isLeray_iff hε hK).mp h)
      ((isLeray_iff hε (down_tolerance hK _)).mp (isLeray_lerayNumber _))))

/-- **Proposition 7**, the explicit bound for all tolerances. -/
theorem proposition_seven_sum {K : Set (Finset V)} (hK : Down K) {d : ℕ} (h : IsLeray k K d)
    (t : ℕ) : lerayNumber k (tolerance K t) ≤
      d + ∑ j ∈ Icc 1 t, (d + 1) ^ j * (d + j + 1) := by
  induction t with
  | zero =>
    have e : tolerance K 0 = K := by
      refine Set.Subset.antisymm (fun F ⟨η, h1, h2, h3⟩ => ?_) (subset_tolerance K 0)
      rw [Nat.le_zero, card_eq_zero, sdiff_eq_empty_iff_subset] at h3
      exact subset_antisymm h2 h3 ▸ h1
    rw [e]
    exact (isLeray_iff_lerayNumber_le.mp h).trans (Nat.le_add_right _ _)
  | succ t ih =>
    have h1 := proposition_seven hK h (t := t + 1) (by omega)
    rw [Nat.add_sub_cancel] at h1
    rw [sum_Icc_succ_top (by omega)]
    omega

end ToleranceOneLeray
