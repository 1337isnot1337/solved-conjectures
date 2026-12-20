import Conjectures.GeneralPositionNordhausGaddum.GallaiPrelim

/-!
# Gallai's theorem on critical graphs with connected complement

If `J[C]` is vertex-critical and the complement of `J[C]` is connected, then
`2 χ(J[C]) ≤ |C| + 1`.

The proof follows the argument recorded in the repository: take an optimal colouring with the
fewest singleton classes, look at the classes of size at most two as a maximum matching of the
complement, take a maximum Tutte–Berge barrier, and use alternating reassignments of the barrier
vertices to free the components that are reachable from the unmatched ones.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- An optimal colouring of `J[C]` with the fewest singleton classes. -/
def Extreme (J : SimpleGraph V) (C : Finset V) (f : V → V) : Prop :=
  Proper J C f ∧ (C.image f).card = chiOn J C ∧
    ∀ g : V → V, Proper J C g → (C.image g).card = chiOn J C → sing C f ≤ sing C g

lemma exists_extreme (J : SimpleGraph V) (C : Finset V) : ∃ f, Extreme J C f := by
  obtain ⟨f0, hf0, hc0⟩ := exists_optimal J C
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image
    (univ.filter (fun g : V → V => Proper J C g ∧ (C.image g).card = chiOn J C)) (sing C)
    ⟨f0, mem_filter.mpr ⟨mem_univ _, hf0, hc0⟩⟩
  obtain ⟨_, hp, hc⟩ := mem_filter.mp hf
  exact ⟨f, hp, hc, fun g hg hgc => hmin g (mem_filter.mpr ⟨mem_univ _, hg, hgc⟩)⟩

variable {J : SimpleGraph V} {C : Finset V} {f : V → V}

lemma Extreme.le_sing (hf : Extreme J C f) {β : Type*} [DecidableEq β] (g : V → β)
    (hg : Proper J C g) (hgc : (C.image g).card ≤ chiOn J C) : sing C f ≤ sing C g := by
  obtain ⟨g', hg'⟩ := exists_rep C g
  have hp : Proper J C g' := fun u hu v hv huv h => hg u hu v hv huv ((hg' u hu v hv).mp h)
  have hc := card_image_congr hg'
  rw [← sing_congr hg']
  exact hf.2.2 g' hp (le_antisymm (hc ▸ hgc) (chiOn_le_card_image g' hp))

/-! ## Small and large colour classes -/

/-- Vertices whose colour class has at most two elements. -/
def UU (C : Finset V) (f : V → V) : Finset V :=
  C.filter (fun v => (C.filter (fun w => f w = f v)).card ≤ 2)

/-- Vertices whose colour class has at least three elements. -/
def WW (C : Finset V) (f : V → V) : Finset V := C \ UU C f

lemma UU_subset : UU C f ⊆ C := filter_subset _ _

lemma UU_closed {v w : V} (hv : v ∈ UU C f) (hw : w ∈ C) (h : f w = f v) : w ∈ UU C f := by
  simp only [UU, mem_filter] at hv ⊢
  refine ⟨hw, ?_⟩
  simp only [h]; exact hv.2

lemma WW_closed {v w : V} (hv : v ∈ WW C f) (hw : w ∈ C) (h : f w = f v) : w ∈ WW C f := by
  simp only [WW, mem_sdiff] at hv ⊢
  exact ⟨hw, fun hwU => hv.2 (UU_closed hwU hv.1 h.symm)⟩

lemma WW_fib {v : V} (hv : v ∈ WW C f) : 3 ≤ ((WW C f).filter (fun w => f w = f v)).card := by
  have : (WW C f).filter (fun w => f w = f v) = C.filter (fun w => f w = f v) := by
    ext w; simp only [mem_filter]; constructor
    · rintro ⟨hw, h⟩; exact ⟨(mem_sdiff.mp hw).1, h⟩
    · rintro ⟨hw, h⟩; exact ⟨WW_closed hv hw h, h⟩
  rw [this]
  have h1 := (mem_sdiff.mp hv).2
  simp only [UU, mem_filter, not_and, not_le] at h1
  have := h1 (mem_sdiff.mp hv).1; omega

lemma disjoint_WW_UU : Disjoint (WW C f) (UU C f) := sdiff_disjoint

/-- The matching formed by the colour classes of size two. -/
def Mf (C : Finset V) (f : V → V) : SimpleGraph V where
  Adj u w := u ≠ w ∧ u ∈ UU C f ∧ w ∈ UU C f ∧ f u = f w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma Mf_matching (hf : Proper J C f) : IsMatchingOn Jᶜ (UU C f) (Mf C f) where
  le := by
    intro u w h
    rw [compl_adj]
    exact ⟨h.1, fun hj => hf u (UU_subset h.2.1) w (UU_subset h.2.2.1) hj h.2.2.2⟩
  mem := fun _ _ h => h.2.1
  uniq := by
    intro u v w h1 h2
    by_contra hvw
    have hsub : ({u, v, w} : Finset V) ⊆ C.filter (fun x => f x = f u) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨UU_subset h1.2.1, rfl⟩
      · exact mem_filter.mpr ⟨UU_subset h1.2.2.1, h1.2.2.2.symm⟩
      · exact mem_filter.mpr ⟨UU_subset h2.2.2.1, h2.2.2.2.symm⟩
    have h3 := card_le_card hsub
    rw [Finset.card_eq_three.mpr ⟨u, v, w, h1.1, h2.1, hvw, rfl⟩] at h3
    have h4 := (mem_filter.mp h1.2.1).2
    omega

/-- The colouring given by the large classes of `f` and a matching `N` on the small part. -/
def col (C : Finset V) (f : V → V) (N : SimpleGraph V) (v : V) : V ⊕ Sym2 V :=
  if v ∈ UU C f then Sum.inr (pairColor N v) else Sum.inl (f v)

lemma col_proper (hf : Proper J C f) {N : SimpleGraph V} (hN : IsMatchingOn Jᶜ (UU C f) N) :
    Proper J C (col C f N) := by
  intro u hu v hv huv h
  unfold col at h
  by_cases huU : u ∈ UU C f <;> by_cases hvU : v ∈ UU C f <;>
    simp only [huU, hvU, ↓reduceIte, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at h
  · have hadj := hN.le (hN.adj_of_pairColor_eq (J.ne_of_adj huv) h)
    rw [compl_adj] at hadj
    exact hadj.2 huv
  · exact hf u hu v hv huv h

lemma card_image_col (N : SimpleGraph V) :
    (C.image (col C f N)).card ≤ ((WW C f).image f).card + ((UU C f).image (pairColor N)).card := by
  calc (C.image (col C f N)).card ≤ (((WW C f).image f).map Function.Embedding.inl ∪
        ((UU C f).image (pairColor N)).map Function.Embedding.inr).card := by
          apply card_le_card
          intro y hy
          simp only [mem_image] at hy
          obtain ⟨v, hv, rfl⟩ := hy
          simp only [col, mem_union, mem_map, mem_image, Function.Embedding.inl_apply,
            Function.Embedding.inr_apply]
          by_cases hvU : v ∈ UU C f
          · right; exact ⟨_, ⟨v, hvU, rfl⟩, by simp [hvU]⟩
          · left; exact ⟨f v, ⟨v, mem_sdiff.mpr ⟨hv, hvU⟩, rfl⟩, by simp [hvU]⟩
    _ ≤ _ := (card_union_le _ _).trans (by simp)

lemma card_image_f (hf : Proper J C f) :
    (C.image f).card = ((WW C f).image f).card + ((UU C f).image (pairColor (Mf C f))).card := by
  have hM := Mf_matching hf
  have hC : C = WW C f ∪ UU C f := (sdiff_union_of_subset UU_subset).symm
  have h1 : ((UU C f).image (pairColor (Mf C f))).card = ((UU C f).image f).card := by
    apply card_image_congr
    intro u hu v hv
    constructor
    · intro h
      by_cases huv : u = v
      · rw [huv]
      · exact (hM.adj_of_pairColor_eq huv h).2.2.2
    · intro h
      by_cases huv : u = v
      · rw [huv]
      · have hadj : (Mf C f).Adj u v := ⟨huv, hu, hv, h⟩
        simp only [pairColor, hM.partner_eq hadj, hM.partner_eq hadj.symm, Sym2.eq_swap]
  rw [h1]
  conv_lhs => rw [hC]
  rw [image_union, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro c hc hc'
  simp only [mem_image] at hc hc'
  obtain ⟨w, hw, rfl⟩ := hc
  obtain ⟨u, hu, hu'⟩ := hc'
  exact (mem_sdiff.mp hw).2 (UU_closed hu (mem_sdiff.mp hw).1 hu'.symm)

lemma card_pairColor_UU {N : SimpleGraph V} (hN : IsMatchingOn Jᶜ (UU C f) N) :
    2 * ((UU C f).image (pairColor N)).card + (covered N (UU C f)).card = 2 * (UU C f).card :=
  card_image_pairColor hN (fun _ _ _ h => hN.mem' h)

lemma two_mul_chi (hf : Extreme J C f) :
    2 * chiOn J C + (covered (Mf C f) (UU C f)).card =
      2 * ((WW C f).image f).card + 2 * (UU C f).card := by
  have h1 := card_image_f hf.1
  have h2 := card_pairColor_UU (Mf_matching hf.1)
  rw [hf.2.1] at h1
  omega

lemma cov_le (hf : Extreme J C f) {N : SimpleGraph V} (hN : IsMatchingOn Jᶜ (UU C f) N) :
    (covered N (UU C f)).card ≤ (covered (Mf C f) (UU C f)).card := by
  have h1 := chiOn_le_card_image _ (col_proper hf.1 hN)
  have h2 := card_image_col (C := C) (f := f) N
  have h3 := card_image_f hf.1
  have h4 := card_pairColor_UU hN
  have h5 := card_pairColor_UU (Mf_matching hf.1)
  rw [hf.2.1] at h3
  omega

/-- The number of unmatched small vertices. -/
def dd (C : Finset V) (f : V → V) : ℕ := (UU C f \ covered (Mf C f) (UU C f)).card

lemma dd_add : dd C f + (covered (Mf C f) (UU C f)).card = (UU C f).card := by
  unfold dd
  have hs : covered (Mf C f) (UU C f) ⊆ UU C f := fun v hv => (mem_covered.mp hv).1
  rw [card_sdiff_of_subset hs]
  have := card_le_card hs
  omega

lemma dd_le_sing : dd C f ≤ sing C f := by
  apply card_le_card
  intro v hv
  obtain ⟨hvU, hvc⟩ := mem_sdiff.mp hv
  refine mem_singSet.mpr ⟨UU_subset hvU, fun w hw hwv => ?_⟩
  by_contra hne
  exact hvc (mem_covered.mpr ⟨hvU, w, Ne.symm hne, hvU, UU_closed hvU hw hwv, hwv.symm⟩)

lemma dd_large (hf : Extreme J C f) (hbig : C.card + 2 ≤ 2 * chiOn J C) :
    ((WW C f).image f).card + 2 ≤ dd C f := by
  have h1 := two_mul_chi hf
  have h2 := dd_add (C := C) (f := f)
  have h3 := three_mul_card_image_le (WW C f) f (fun v hv => WW_fib hv)
  have h4 : C.card = (WW C f).card + (UU C f).card := by
    rw [← card_union_of_disjoint disjoint_WW_UU, WW, sdiff_union_of_subset UU_subset]
  omega

lemma even_cov (hf : Proper J C f) : Even (covered (Mf C f) (UU C f)).card := by
  have := card_pairColor_UU (Mf_matching hf)
  exact ⟨(UU C f).card - ((UU C f).image (pairColor (Mf C f))).card, by omega⟩


/-! ## Maximum Tutte–Berge barriers -/

section Barrier

variable {H : SimpleGraph V} {S A : Finset V} {d : ℕ}

/-- Deleting a nonempty set from a component of `S \ A` cannot produce a larger barrier. -/
lemma bar_ext (hAS : A ⊆ S) (hbar : A.card + d ≤ (oddComps H (S \ A)).card)
    (hmax : ∀ A', A' ⊆ S → A'.card + d ≤ (oddComps H (S \ A')).card → A'.card ≤ A.card)
    {K : Finset V} (hK : K ∈ comps H (S \ A)) {Y : Finset V} (hY : Y ⊆ K) (hYne : Y.Nonempty) :
    (oddComps H (K \ Y)).card + 1 ≤ Y.card + (if Odd K.card then 1 else 0) := by
  by_contra h
  push Not at h
  have hKT := comps_subset hK
  have hdisj : Disjoint A Y := by
    rw [Finset.disjoint_left]
    intro x hxA hxY
    exact (mem_sdiff.mp (hKT (hY hxY))).2 hxA
  have hsub : A ∪ Y ⊆ S := union_subset hAS (fun x hx => (mem_sdiff.mp (hKT (hY hx))).1)
  have heq : S \ (A ∪ Y) = (S \ A) \ Y := sdiff_sdiff_left.symm
  have hc := card_oddComps_sdiff hK hY
  have := hmax (A ∪ Y) hsub (by
    rw [card_union_of_disjoint hdisj, heq]
    split_ifs at hc h <;> omega)
  rw [card_union_of_disjoint hdisj] at this
  have := card_pos.mpr hYne
  omega

lemma comps_odd (hAS : A ⊆ S) (hbar : A.card + d ≤ (oddComps H (S \ A)).card)
    (hmax : ∀ A', A' ⊆ S → A'.card + d ≤ (oddComps H (S \ A')).card → A'.card ≤ A.card)
    {K : Finset V} (hK : K ∈ comps H (S \ A)) : Odd K.card := by
  by_contra hev
  obtain ⟨v, hv⟩ := comps_nonempty hK
  have h1 := bar_ext hAS hbar hmax hK (singleton_subset_iff.mpr hv) (singleton_nonempty v)
  have hodd : Odd (K \ {v}).card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hv), card_singleton]
    have := card_pos.mpr ⟨v, hv⟩
    rcases Nat.even_or_odd K.card with h | h
    · exact Nat.Even.sub_odd this h odd_one
    · exact absurd h hev
  have h2 := card_pos.mpr (oddComps_nonempty (J := H) hodd)
  simp only [hev, ↓reduceIte, card_singleton] at h1
  omega

/-- The components of `S \ A` for a maximum barrier are factor-critical. -/
lemma factor_critical (hAS : A ⊆ S) (hbar : A.card + d ≤ (oddComps H (S \ A)).card)
    (hmax : ∀ A', A' ⊆ S → A'.card + d ≤ (oddComps H (S \ A')).card → A'.card ≤ A.card)
    {K : Finset V} (hK : K ∈ comps H (S \ A)) {v : V} (hv : v ∈ K) :
    ∃ P, IsMatchingOn H (K.erase v) P ∧ ∀ u ∈ K.erase v, ∃ w, P.Adj u w := by
  by_contra hno
  push Not at hno
  have hKodd := comps_odd hAS hbar hmax hK
  obtain ⟨m, hm⟩ : ∃ m, (K.erase v).card = 2 * m := by
    rw [card_erase_of_mem hv]
    obtain ⟨r, hr⟩ := hKodd
    exact ⟨r, by omega⟩
  obtain ⟨X, hXS, hX⟩ := exists_barrier (J := H) (K.erase v) m hm.ge (by
    intro M hM
    obtain ⟨u, hu, hnu⟩ := hno M hM
    rw [← hm]
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset (fun x hx => (mem_covered.mp hx).1)]
    exact ⟨u, hu, fun h => by obtain ⟨w, hw⟩ := (mem_covered.mp h).2; exact hnu w hw⟩)
  have hvX : v ∉ X := fun h => (mem_erase.mp (hXS h)).1 rfl
  have hY : insert v X ⊆ K := insert_subset hv (fun x hx => (mem_erase.mp (hXS hx)).2)
  have h1 := bar_ext hAS hbar hmax hK hY (insert_nonempty v X)
  have heq : K \ insert v X = K.erase v \ X := by
    ext w; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
  rw [heq, card_insert_of_notMem hvX] at h1
  simp only [hKodd, ↓reduceIte] at h1
  omega

/-- The exceptional vertices of a component: those not matched inside it. -/
def EE (N : SimpleGraph V) (K : Finset V) : Finset V := K.filter (fun v => ¬∃ w ∈ K, N.Adj v w)

lemma odd_EE {N : SimpleGraph V} (hN : IsMatchingOn H S N) {K : Finset V} (hK : Odd K.card) :
    Odd (EE N K).card := by
  have h1 := card_filter_add_card_filter_not (s := K) (fun v => ∃ w ∈ K, N.Adj v w)
  have h2 : Even (K.filter (fun v => ∃ w ∈ K, N.Adj v w)).card := by
    apply even_card_of_matched hN
    intro v hv
    obtain ⟨hvK, w, hwK, hvw⟩ := mem_filter.mp hv
    exact ⟨w, mem_filter.mpr ⟨hwK, v, hvK, hvw.symm⟩, hvw⟩
  unfold EE
  rcases Nat.even_or_odd (K.filter (fun v => ¬∃ w ∈ K, N.Adj v w)).card with h | h
  · exfalso
    have : Even K.card := by rw [← h1]; exact h2.add h
    exact (Nat.not_even_iff_odd.mpr hK) this
  · exact h

/-- **Counting the exceptional vertices.** For a barrier `A` with all components odd and a
matching `N` missing at most `d` vertices, each component has exactly one exceptional vertex,
there are exactly `|A| + d` components, and every vertex of `A` is matched into `S \ A`. -/
lemma count_exc (hbar : A.card + d ≤ (oddComps H (S \ A)).card)
    (hodd : ∀ K ∈ comps H (S \ A), Odd K.card) {N : SimpleGraph V} (hN : IsMatchingOn H S N)
    (hNd : (S \ covered N S).card ≤ d) :
    (comps H (S \ A)).card = A.card + d ∧ (∀ K ∈ comps H (S \ A), (EE N K).card = 1) ∧
      (∀ a ∈ A, ∃ v ∈ S \ A, N.Adj a v) := by
  set T := S \ A with hT
  set cs := comps H T with hcs
  set E := cs.biUnion (EE N) with hE
  let μ : V → V := fun v => if ∃ w, N.Adj v w then partner N v else v
  set Y := (S \ covered N S) ∪ A with hY
  have hET : E ⊆ T := by
    intro v hv
    obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hv
    exact comps_subset hK (mem_filter.mp hvK).1
  have hmap : ∀ v ∈ E, μ v ∈ Y := by
    intro v hv
    obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hv
    obtain ⟨hvK', hno⟩ := mem_filter.mp hvK
    have hvT := comps_subset hK hvK'
    by_cases hc : ∃ w, N.Adj v w
    · simp only [μ, hc, ↓reduceIte]
      have hadj := partner_adj hc
      have hpS := hN.mem' hadj
      apply mem_union_right
      by_contra hpA
      have hpT : partner N v ∈ T := mem_sdiff.mpr ⟨hpS, hpA⟩
      exact hno ⟨_, comps_closed hK hvK' hpT (hN.le hadj), hadj⟩
    · simp only [μ, hc, ↓reduceIte]
      exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hvT).1,
        fun h => hc (mem_covered.mp h).2⟩)
  have hinj : Set.InjOn μ E := by
    intro u _ v _ huv
    simp only [μ] at huv
    by_cases hu : ∃ w, N.Adj u w <;> by_cases hv : ∃ w, N.Adj v w <;>
      simp only [hu, hv, ↓reduceIte] at huv
    · exact hN.uniq (partner_adj hu).symm (huv ▸ (partner_adj hv).symm)
    · exact absurd ⟨u, (huv ▸ partner_adj hu).symm⟩ hv
    · exact absurd ⟨v, (huv.symm ▸ partner_adj hv).symm⟩ hu
    · exact huv
  have hEcard : E.card = ∑ K ∈ cs, (EE N K).card := by
    apply card_biUnion
    intro K hK K' hK' hne
    exact Finset.disjoint_of_subset_left (filter_subset _ _)
      (Finset.disjoint_of_subset_right (filter_subset _ _) (comps_disjoint hK hK' hne))
  have hge : ∀ K ∈ cs, 1 ≤ (EE N K).card := fun K hK =>
    (odd_EE hN (hodd K hK)).pos
  have himg : (E.image μ).card = E.card := card_image_of_injOn hinj
  have hsubY : E.image μ ⊆ Y := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact hmap v hv
  have hYc : Y.card ≤ d + A.card := (card_union_le _ _).trans (by omega)
  have hodd_le : (oddComps H T).card ≤ cs.card := card_le_card (filter_subset _ _)
  have hsum1 : cs.card ≤ ∑ K ∈ cs, (EE N K).card := by
    rw [card_eq_sum_ones]; exact sum_le_sum hge
  have hEle := card_le_card hsubY
  have hsum_eq : ∑ K ∈ cs, (EE N K).card = ∑ K ∈ cs, 1 := by
    rw [← card_eq_sum_ones]; omega
  refine ⟨by omega, fun K hK => ?_, fun a ha => ?_⟩
  · exact (((sum_eq_sum_iff_of_le hge).mp hsum_eq.symm) K hK).symm
  · have hEY : E.image μ = Y := eq_of_subset_of_card_le hsubY (by omega)
    have haY : a ∈ E.image μ := hEY ▸ mem_union_right _ ha
    obtain ⟨v, hv, hva⟩ := mem_image.mp haY
    have hvT := hET hv
    by_cases hc : ∃ w, N.Adj v w
    · simp only [μ, hc, ↓reduceIte] at hva
      exact ⟨v, hvT, (hva ▸ partner_adj hc).symm⟩
    · simp only [μ, hc, ↓reduceIte] at hva
      exact absurd ha (hva ▸ (mem_sdiff.mp hvT).2)

end Barrier


/-! ## Assignments of barrier vertices and the matchings they determine -/

section Assign

variable (H : SimpleGraph V) (S A : Finset V)

/-- An assignment sends the barrier vertices injectively to adjacent components. -/
def Valid (ψ : V → Finset V) : Prop :=
  (∀ a ∈ A, ψ a ∈ comps H (S \ A) ∧ ∃ x ∈ ψ a, H.Adj a x) ∧ Set.InjOn ψ A

/-- A neighbour of `a` in its assigned component. -/
def xa (ψ : V → Finset V) (a : V) : V := if h : ∃ x ∈ ψ a, H.Adj a x then h.choose else a

/-- The designated vertex of a component. -/
def eV (ψ : V → Finset V) (v : V) (L : Finset V) : V :=
  if h : ∃ a ∈ A, ψ a = L then xa H ψ h.choose
  else if v ∈ L then v else if h' : L.Nonempty then h'.choose else v

/-- A perfect matching of a component minus its designated vertex. -/
def PL (ψ : V → Finset V) (v : V) (L : Finset V) : SimpleGraph V :=
  if h : ∃ P, IsMatchingOn H (L.erase (eV H A ψ v L)) P ∧
      ∀ u ∈ L.erase (eV H A ψ v L), ∃ w, P.Adj u w then h.choose else ⊥

/-- The partner function of the glued matching. -/
def pp (ψ : V → Finset V) (v : V) (u : V) : V :=
  if u ∈ A then xa H ψ u
  else if u ∈ S \ A then
    (if u = eV H A ψ v (compOf H (S \ A) u) then
      (if h : ∃ a ∈ A, ψ a = compOf H (S \ A) u then h.choose else u)
     else partner (PL H A ψ v (compOf H (S \ A) u)) u)
  else u

/-- The glued matching. -/
def NN (ψ : V → Finset V) (v : V) : SimpleGraph V where
  Adj u w := u ≠ w ∧ pp H S A ψ v u = w ∧ pp H S A ψ v w = u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {H S A}

lemma xa_spec {ψ : V → Finset V} (hψ : Valid H S A ψ) {a : V} (ha : a ∈ A) :
    xa H ψ a ∈ ψ a ∧ H.Adj a (xa H ψ a) := by
  have h := (hψ.1 a ha).2
  simp only [xa, h, ↓reduceDIte]
  exact h.choose_spec

lemma owner_eq {ψ : V → Finset V} (hψ : Valid H S A ψ) {a : V} (ha : a ∈ A)
    (h : ∃ a' ∈ A, ψ a' = ψ a) : h.choose = a :=
  hψ.2 h.choose_spec.1 ha h.choose_spec.2

lemma eV_owner {ψ : V → Finset V} (hψ : Valid H S A ψ) {v : V} {a : V} (ha : a ∈ A) :
    eV H A ψ v (ψ a) = xa H ψ a := by
  have h : ∃ a' ∈ A, ψ a' = ψ a := ⟨a, ha, rfl⟩
  simp only [eV, h, ↓reduceDIte, owner_eq hψ ha h]

lemma eV_mem {ψ : V → Finset V} (hψ : Valid H S A ψ) {v : V} {L : Finset V}
    (hL : L ∈ comps H (S \ A)) : eV H A ψ v L ∈ L := by
  by_cases h : ∃ a ∈ A, ψ a = L
  · obtain ⟨a, ha, rfl⟩ := h
    rw [eV_owner hψ ha]; exact (xa_spec hψ ha).1
  · simp only [eV, h, ↓reduceDIte]
    by_cases hv : v ∈ L
    · simp only [hv, ↓reduceIte]
    · have hne := comps_nonempty hL
      simp only [hv, ↓reduceIte, hne, ↓reduceDIte]
      exact hne.choose_spec

lemma PL_spec {ψ : V → Finset V} (hψ : Valid H S A ψ) {v : V} {L : Finset V}
    (hL : L ∈ comps H (S \ A))
    (hfc : ∀ K ∈ comps H (S \ A), ∀ x ∈ K, ∃ P, IsMatchingOn H (K.erase x) P ∧
      ∀ u ∈ K.erase x, ∃ w, P.Adj u w) :
    IsMatchingOn H (L.erase (eV H A ψ v L)) (PL H A ψ v L) ∧
      ∀ u ∈ L.erase (eV H A ψ v L), ∃ w, (PL H A ψ v L).Adj u w := by
  have h := hfc L hL _ (eV_mem hψ hL (v := v))
  simp only [PL, h, ↓reduceDIte]
  exact h.choose_spec

lemma pp_key (hAS : A ⊆ S) {ψ : V → Finset V} (hψ : Valid H S A ψ) {v : V}
    (hfc : ∀ K ∈ comps H (S \ A), ∀ x ∈ K, ∃ P, IsMatchingOn H (K.erase x) P ∧
      ∀ u ∈ K.erase x, ∃ w, P.Adj u w)
    {u : V} (hu : pp H S A ψ v u ≠ u) :
    u ∈ S ∧ H.Adj u (pp H S A ψ v u) ∧ pp H S A ψ v (pp H S A ψ v u) = u := by
  by_cases huA : u ∈ A
  · have hpu : pp H S A ψ v u = xa H ψ u := by simp only [pp, huA, ↓reduceIte]
    rw [hpu]
    obtain ⟨hx, hadj⟩ := xa_spec hψ huA
    have hL := (hψ.1 u huA).1
    have hxT : xa H ψ u ∈ (S \ A) := comps_subset hL hx
    have hxA : xa H ψ u ∉ A := (mem_sdiff.mp hxT).2
    have hc : compOf H (S \ A) (xa H ψ u) = ψ u := (comps_eq_compOf hL hx).symm
    have he : xa H ψ u = eV H A ψ v (compOf H (S \ A) (xa H ψ u)) := by rw [hc, eV_owner hψ huA]
    have h : ∃ a ∈ A, ψ a = compOf H (S \ A) (xa H ψ u) := ⟨u, huA, hc.symm⟩
    refine ⟨hAS huA, hadj, ?_⟩
    have hch : h.choose = u := hψ.2 h.choose_spec.1 huA (h.choose_spec.2.trans hc)
    simp only [pp, hxA, hxT, ↓reduceIte, ← he, h, ↓reduceDIte, hch]
  by_cases huT : u ∈ (S \ A)
  swap
  · exfalso; apply hu; simp only [pp, huA, huT, ↓reduceIte]
  set L := compOf H (S \ A) u with hLdef
  have hL : L ∈ comps H (S \ A) := compOf_mem_comps huT
  have huL : u ∈ L := self_mem_compOf huT
  refine ⟨(mem_sdiff.mp huT).1, ?_⟩
  by_cases hue : u = eV H A ψ v L
  · by_cases h : ∃ a ∈ A, ψ a = L
    · have hpu : pp H S A ψ v u = h.choose := by
        simp only [pp, huA, huT, ↓reduceIte, ← hLdef, ← hue, h, ↓reduceDIte]
      rw [hpu]
      have ha := h.choose_spec.1
      have hxa : xa H ψ h.choose = u := by
        have e1 := eV_owner hψ ha (v := v)
        rw [h.choose_spec.2] at e1
        rw [← e1]; exact hue.symm
      refine ⟨?_, ?_⟩
      · have := (xa_spec hψ ha).2; rw [hxa] at this; exact this.symm
      · simp only [pp, ha, ↓reduceIte, hxa]
    · exfalso; apply hu
      simp only [pp, huA, huT, ↓reduceIte, ← hLdef, ← hue, h, ↓reduceDIte]
  · have hpu : pp H S A ψ v u = partner (PL H A ψ v L) u := by
      simp only [pp, huA, huT, ↓reduceIte, ← hLdef, hue]
    rw [hpu]
    obtain ⟨hP, hPc⟩ := PL_spec hψ hL hfc (v := v)
    have huE : u ∈ L.erase (eV H A ψ v L) := mem_erase.mpr ⟨hue, huL⟩
    have hadj := partner_adj (hPc u huE)
    set w := partner (PL H A ψ v L) u with hw
    have hwE := hP.mem' hadj
    have hwL := (mem_erase.mp hwE).2
    have hwT : w ∈ (S \ A) := compOf_subset (J := H) (S \ A) u hwL
    have hwA : w ∉ A := (mem_sdiff.mp hwT).2
    have hcw : compOf H (S \ A) w = L := compOf_eq hwL
    have hwe : w ≠ eV H A ψ v L := (mem_erase.mp hwE).1
    refine ⟨hP.le hadj, ?_⟩
    simp only [pp, hwA, hwT, ↓reduceIte, hcw, hwe]
    exact hP.partner_eq hadj.symm

lemma realize (hAS : A ⊆ S) {d : ℕ} (hcount : (comps H (S \ A)).card = A.card + d)
    (hfc : ∀ K ∈ comps H (S \ A), ∀ x ∈ K, ∃ P, IsMatchingOn H (K.erase x) P ∧
      ∀ u ∈ K.erase x, ∃ w, P.Adj u w)
    {ψ : V → Finset V} (hψ : Valid H S A ψ) {K : Finset V} (hK : K ∈ comps H (S \ A))
    (hKψ : K ∉ A.image ψ) {v : V} (hv : v ∈ K) :
    ∃ N, IsMatchingOn H S N ∧ (S \ covered N S).card ≤ d ∧ ¬∃ w, N.Adj v w := by
  set p := pp H S A ψ v with hp
  refine ⟨NN H S A ψ v, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u w h
    obtain ⟨hne, hpu, _⟩ := h
    have h1 : pp H S A ψ v u ≠ u := fun h => hne (h.symm.trans hpu)
    have := (pp_key hAS hψ hfc h1).2.1
    rw [hpu] at this; exact this
  · intro u w h
    obtain ⟨hne, hpu, _⟩ := h
    have h1 : pp H S A ψ v u ≠ u := fun h => hne (h.symm.trans hpu)
    exact (pp_key hAS hψ hfc h1).1
  · intro u w w' h h'
    exact h.2.1.symm.trans h'.2.1
  · -- uncovered vertices are designated vertices of unassigned components
    have hsub : S \ covered (NN H S A ψ v) S ⊆ (comps H (S \ A) \ A.image ψ).image (eV H A ψ v) := by
      intro u hu
      obtain ⟨huS, hnc⟩ := mem_sdiff.mp hu
      have hfix : p u = u := by
        by_contra hne
        obtain ⟨_, _, h2⟩ := pp_key hAS hψ hfc hne
        exact hnc (mem_covered.mpr ⟨huS, p u, Ne.symm hne, rfl, h2⟩)
      have huA : u ∉ A := by
        intro huA
        have hx := xa_spec hψ huA
        have hxT : xa H ψ u ∈ (S \ A) := comps_subset (hψ.1 u huA).1 hx.1
        have : p u = xa H ψ u := by simp only [hp, pp, huA, ↓reduceIte]
        rw [hfix] at this
        rw [← this] at hxT
        exact (mem_sdiff.mp hxT).2 huA
      have huT : u ∈ (S \ A) := mem_sdiff.mpr ⟨huS, huA⟩
      set L := compOf H (S \ A) u with hLdef
      have hL : L ∈ comps H (S \ A) := compOf_mem_comps huT
      have hue : u = eV H A ψ v L := by
        by_contra hue
        have hpu : p u = partner (PL H A ψ v L) u := by
          simp only [hp, pp, huA, huT, ↓reduceIte, ← hLdef, hue]
        obtain ⟨_, hPc⟩ := PL_spec hψ hL hfc (v := v)
        have hadj := partner_adj (hPc u (mem_erase.mpr ⟨hue, self_mem_compOf huT⟩))
        rw [← hpu, hfix] at hadj
        exact hadj.ne rfl
      have hno : ¬∃ a ∈ A, ψ a = L := by
        intro h
        have hpu : p u = h.choose := by
          simp only [hp, pp, huA, huT, ↓reduceIte, ← hLdef, ← hue, h, ↓reduceDIte]
        rw [hfix] at hpu
        exact huA (hpu ▸ h.choose_spec.1)
      refine mem_image.mpr ⟨L, mem_sdiff.mpr ⟨hL, fun h => hno ?_⟩, hue.symm⟩
      obtain ⟨a, ha, h⟩ := mem_image.mp h
      exact ⟨a, ha, h⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    have himg : A.image ψ ⊆ comps H (S \ A) := by
      intro L hL; obtain ⟨a, ha, rfl⟩ := mem_image.mp hL; exact (hψ.1 a ha).1
    rw [card_sdiff_of_subset himg, card_image_of_injOn hψ.2]
    omega
  · rintro ⟨w, hne, hpv, _⟩
    have hvT : v ∈ (S \ A) := comps_subset hK hv
    have hvA : v ∉ A := (mem_sdiff.mp hvT).2
    have hc : compOf H (S \ A) v = K := (comps_eq_compOf hK hv).symm
    have hno : ¬∃ a ∈ A, ψ a = K := fun ⟨a, ha, h⟩ => hKψ (mem_image.mpr ⟨a, ha, h⟩)
    have he : eV H A ψ v K = v := by simp only [eV, hno, ↓reduceDIte, hv, ↓reduceIte]
    have : p v = v := by
      simp only [hp, pp, hvA, hvT, ↓reduceIte, hc, he, hno, ↓reduceDIte]
    exact hne (this ▸ hpv)

end Assign


/-! ## Components reachable by alternating reassignment -/

section Reach

variable (H : SimpleGraph V) (S A : Finset V)

/-- The components reached after `t` alternating steps from the unassigned ones. -/
def Zt (φ₀ : V → Finset V) : ℕ → Finset (Finset V)
  | 0 => comps H (S \ A) \ A.image φ₀
  | t + 1 => Zt φ₀ t ∪ (A.filter (fun a => ∃ K ∈ Zt φ₀ t, ∃ y ∈ K, H.Adj a y)).image φ₀

/-- All components reachable by alternating reassignment. -/
def ZZ (φ₀ : V → Finset V) : Finset (Finset V) :=
  (comps H (S \ A)).filter (fun K => ∃ t, K ∈ Zt H S A φ₀ t)

variable {H S A}

lemma Zt_subset {φ₀ : V → Finset V} (hφ : Valid H S A φ₀) :
    ∀ t, Zt H S A φ₀ t ⊆ comps H (S \ A)
  | 0 => sdiff_subset
  | t + 1 => by
    refine union_subset (Zt_subset hφ t) ?_
    intro K hK
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hK
    exact (hφ.1 a (mem_filter.mp ha).1).1

lemma Zt_mono {φ₀ : V → Finset V} (t : ℕ) : Zt H S A φ₀ t ⊆ Zt H S A φ₀ (t + 1) :=
  subset_union_left

lemma Zt_invariant {φ₀ : V → Finset V} (hφ : Valid H S A φ₀) : ∀ t, ∀ K ∈ Zt H S A φ₀ t,
    ∃ ψ, Valid H S A ψ ∧ K ∉ A.image ψ ∧ ∀ b ∈ A, φ₀ b ∉ Zt H S A φ₀ t → ψ b = φ₀ b
  | 0 => fun K hK => ⟨φ₀, hφ, (mem_sdiff.mp hK).2, fun _ _ _ => rfl⟩
  | t + 1 => by
    intro K hK
    by_cases hKt : K ∈ Zt H S A φ₀ t
    · obtain ⟨ψ, hψ, hKψ, hinv⟩ := Zt_invariant hφ t K hKt
      exact ⟨ψ, hψ, hKψ, fun b hb hnb => hinv b hb (fun h => hnb (Zt_mono t h))⟩
    have hK' : K ∈ (A.filter (fun a => ∃ K ∈ Zt H S A φ₀ t, ∃ y ∈ K, H.Adj a y)).image φ₀ := by
      rcases mem_union.mp hK with h | h
      · exact absurd h hKt
      · exact h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hK'
    obtain ⟨haA, K', hK't, y, hyK', hay⟩ := mem_filter.mp ha
    obtain ⟨ψ', hψ', hK'ψ', hinv⟩ := Zt_invariant hφ t K' hK't
    have hψa : ψ' a = φ₀ a := hinv a haA hKt
    have hK'c : K' ∈ comps H (S \ A) := Zt_subset hφ t hK't
    have hne : K' ≠ φ₀ a := fun h => hKt (h ▸ hK't)
    refine ⟨Function.update ψ' a K', ⟨fun b hb => ?_, ?_⟩, ?_, ?_⟩
    · by_cases hba : b = a
      · subst hba; simp only [Function.update_self]; exact ⟨hK'c, y, hyK', hay⟩
      · simp only [Function.update_of_ne hba]; exact hψ'.1 b hb
    · intro b hb c hc hbc
      by_cases hba : b = a <;> by_cases hca : c = a
      · rw [hba, hca]
      · subst hba
        simp only [Function.update_self, Function.update_of_ne hca] at hbc
        exact absurd (mem_image.mpr ⟨c, hc, hbc.symm⟩) hK'ψ'
      · subst hca
        simp only [Function.update_self, Function.update_of_ne hba] at hbc
        exact absurd (mem_image.mpr ⟨b, hb, hbc⟩) hK'ψ'
      · simp only [Function.update_of_ne hba, Function.update_of_ne hca] at hbc
        exact hψ'.2 hb hc hbc
    · intro h
      obtain ⟨b, hb, hbK⟩ := mem_image.mp h
      by_cases hba : b = a
      · subst hba; simp only [Function.update_self] at hbK; exact hne hbK
      · simp only [Function.update_of_ne hba] at hbK
        exact hba (hψ'.2 hb haA (hbK.trans hψa.symm))
    · intro b hb hnb
      have hba : b ≠ a := by rintro rfl; exact hnb hK
      simp only [Function.update_of_ne hba]
      exact hinv b hb (fun h => hnb (Zt_mono t h))

lemma ZZ_free (hAS : A ⊆ S) {d : ℕ} (hcount : (comps H (S \ A)).card = A.card + d)
    (hfc : ∀ K ∈ comps H (S \ A), ∀ x ∈ K, ∃ P, IsMatchingOn H (K.erase x) P ∧
      ∀ u ∈ K.erase x, ∃ w, P.Adj u w)
    {φ₀ : V → Finset V} (hφ : Valid H S A φ₀) {K : Finset V} (hK : K ∈ ZZ H S A φ₀) {v : V}
    (hv : v ∈ K) : ∃ N, IsMatchingOn H S N ∧ (S \ covered N S).card ≤ d ∧ ¬∃ w, N.Adj v w := by
  obtain ⟨hKc, t, hKt⟩ := mem_filter.mp hK
  obtain ⟨ψ, hψ, hKψ, _⟩ := Zt_invariant hφ t K hKt
  exact realize hAS hcount hfc hψ hKc hKψ hv

lemma ZZ_closed {φ₀ : V → Finset V} {K : Finset V} (hK : K ∈ ZZ H S A φ₀) {a y : V}
    (ha : a ∈ A) (hy : y ∈ K) (hay : H.Adj a y) (hφ : Valid H S A φ₀) : φ₀ a ∈ ZZ H S A φ₀ := by
  obtain ⟨_, t, hKt⟩ := mem_filter.mp hK
  have : φ₀ a ∈ Zt H S A φ₀ (t + 1) :=
    mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, K, hKt, y, hy, hay⟩, rfl⟩)
  exact mem_filter.mpr ⟨Zt_subset hφ (t + 1) this, t + 1, this⟩

lemma ZZ_card {d : ℕ} (hcount : (comps H (S \ A)).card = A.card + d) {φ₀ : V → Finset V}
    (hφ : Valid H S A φ₀) :
    d + (A.filter (fun a => φ₀ a ∈ ZZ H S A φ₀)).card ≤ (ZZ H S A φ₀).card := by
  have himg : A.image φ₀ ⊆ comps H (S \ A) := by
    intro L hL; obtain ⟨a, ha, rfl⟩ := mem_image.mp hL; exact (hφ.1 a ha).1
  have h0 : (Zt H S A φ₀ 0).card = d := by
    show (comps H (S \ A) \ A.image φ₀).card = d
    rw [card_sdiff_of_subset himg, card_image_of_injOn hφ.2]; omega
  have hsub : Zt H S A φ₀ 0 ∪ (A.filter (fun a => φ₀ a ∈ ZZ H S A φ₀)).image φ₀ ⊆ ZZ H S A φ₀ := by
    refine union_subset (fun K hK => mem_filter.mpr ⟨Zt_subset hφ 0 hK, 0, hK⟩) ?_
    intro K hK
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hK
    exact (mem_filter.mp ha).2
  have hdisj : Disjoint (Zt H S A φ₀ 0) ((A.filter (fun a => φ₀ a ∈ ZZ H S A φ₀)).image φ₀) := by
    rw [Finset.disjoint_left]
    intro K hK hK'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hK'
    exact (mem_sdiff.mp hK).2 (mem_image.mpr ⟨a, (mem_filter.mp ha).1, rfl⟩)
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, h0,
    card_image_of_injOn (fun x hx y hy h => hφ.2 (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)]
    at this
  exact this

end Reach


/-! ## The main argument -/

lemma sum_chiOn_le_of_join (s : Finset (Finset V))
    (hj : ∀ K ∈ s, ∀ K' ∈ s, K ≠ K' → ∀ u ∈ K, ∀ u' ∈ K', J.Adj u u') :
    ∑ K ∈ s, chiOn J K ≤ chiOn J (s.biUnion id) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert K s hK ih =>
    rw [sum_insert hK, biUnion_insert]
    have ih' := ih (fun K1 h1 K2 h2 hne => hj K1 (mem_insert_of_mem h1) K2 (mem_insert_of_mem h2) hne)
    have hjK : ∀ u ∈ id K, ∀ x ∈ s.biUnion id, J.Adj u x := by
      intro u hu x hx
      obtain ⟨K', hK', hxK'⟩ := mem_biUnion.mp hx
      exact hj K (mem_insert_self _ _) K' (mem_insert_of_mem hK') (fun h => hK (h ▸ hK')) u hu x
        hxK'
    have hd : Disjoint (id K) (s.biUnion id) := by
      rw [Finset.disjoint_left]; intro u hu hu'; exact (hjK u hu u hu').ne rfl
    have := chiOn_join hd hjK
    simp only [id] at this ⊢; omega

lemma col_card_le (hf : Extreme J C f) {N : SimpleGraph V} (hN : IsMatchingOn Jᶜ (UU C f) N)
    (hNd : (UU C f \ covered N (UU C f)).card ≤ dd C f) :
    (C.image (col C f N)).card ≤ chiOn J C := by
  have h1 := card_image_col (C := C) (f := f) N
  have h2 := card_pairColor_UU hN
  have h3 := two_mul_chi hf
  have h4 := dd_add (C := C) (f := f)
  have hs : covered N (UU C f) ⊆ UU C f := fun v hv => (mem_covered.mp hv).1
  have h5 := card_sdiff_of_subset hs
  have h6 := card_le_card hs
  omega

/-- The barrier vertex assignment given by the extreme colouring. -/
def phi0 (C : Finset V) (f : V → V) (A : Finset V) (a : V) : Finset V :=
  compOf Jᶜ (UU C f \ A) (partner (Mf C f) a)

/-- The hypotheses of the main argument. -/
structure Setup (J : SimpleGraph V) (C : Finset V) (f : V → V) (A : Finset V) : Prop where
  hf : Extreme J C f
  hAS : A ⊆ UU C f
  hbar : A.card + dd C f ≤ (oddComps Jᶜ (UU C f \ A)).card
  hmax : ∀ A', A' ⊆ UU C f → A'.card + dd C f ≤ (oddComps Jᶜ (UU C f \ A')).card →
    A'.card ≤ A.card

variable {A : Finset V}

lemma Setup.hodd (s : Setup J C f A) : ∀ K ∈ comps Jᶜ (UU C f \ A), Odd K.card :=
  fun _ hK => comps_odd s.hAS s.hbar s.hmax hK

lemma Setup.hfc (s : Setup J C f A) : ∀ K ∈ comps Jᶜ (UU C f \ A), ∀ x ∈ K,
    ∃ P, IsMatchingOn Jᶜ (K.erase x) P ∧ ∀ u ∈ K.erase x, ∃ w, P.Adj u w :=
  fun _ hK _ hx => factor_critical s.hAS s.hbar s.hmax hK hx

lemma Setup.count (s : Setup J C f A) :
    (comps Jᶜ (UU C f \ A)).card = A.card + dd C f ∧
      (∀ K ∈ comps Jᶜ (UU C f \ A), (EE (Mf C f) K).card = 1) ∧
      (∀ a ∈ A, ∃ v ∈ UU C f \ A, (Mf C f).Adj a v) :=
  count_exc s.hbar s.hodd (Mf_matching s.hf.1) le_rfl

lemma Setup.partner_mem (s : Setup J C f A) {a : V} (ha : a ∈ A) :
    partner (Mf C f) a ∈ UU C f \ A ∧ (Mf C f).Adj a (partner (Mf C f) a) := by
  obtain ⟨_, _, hAm⟩ := s.count
  obtain ⟨v, hv, hav⟩ := hAm a ha
  rw [(Mf_matching s.hf.1).partner_eq hav]; exact ⟨hv, hav⟩

lemma Setup.valid (s : Setup J C f A) : Valid Jᶜ (UU C f) A (phi0 (J := J) C f A) := by
  have hM := Mf_matching s.hf.1
  obtain ⟨_, hE1, _⟩ := s.count
  have hpE : ∀ a ∈ A, partner (Mf C f) a ∈ EE (Mf C f) (phi0 (J := J) C f A a) := by
    intro a ha
    obtain ⟨hv, hav⟩ := s.partner_mem ha
    refine mem_filter.mpr ⟨self_mem_compOf hv, ?_⟩
    rintro ⟨w, hw, hvw⟩
    have : w = a := hM.uniq hvw hav.symm
    rw [this] at hw
    exact (mem_sdiff.mp (compOf_subset (J := Jᶜ) _ _ hw)).2 ha
  refine ⟨fun a ha => ⟨compOf_mem_comps (s.partner_mem ha).1, _,
    self_mem_compOf (s.partner_mem ha).1, hM.le (s.partner_mem ha).2⟩, ?_⟩
  intro a ha a' ha' h
  have hK : phi0 (J := J) C f A a ∈ comps Jᶜ (UU C f \ A) := compOf_mem_comps (s.partner_mem ha).1
  obtain ⟨x, hx⟩ := card_eq_one.mp (hE1 _ hK)
  have h1 := hpE a ha
  have h2 := hpE a' ha'
  rw [hx] at h1
  rw [← h, hx] at h2
  have : partner (Mf C f) a = partner (Mf C f) a' :=
    (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm
  exact hM.uniq (s.partner_mem ha).2.symm (this ▸ (s.partner_mem ha').2.symm)

/-- The freed components. -/
def Zf (J : SimpleGraph V) (C : Finset V) (f : V → V) (A : Finset V) : Finset (Finset V) :=
  ZZ Jᶜ (UU C f) A (phi0 (J := J) C f A)

/-- The barrier vertices assigned to freed components. -/
def Astar (J : SimpleGraph V) (C : Finset V) (f : V → V) (A : Finset V) : Finset V :=
  A.filter (fun a => phi0 (J := J) C f A a ∈ Zf J C f A)

lemma Setup.free (s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) {v : V} (hv : v ∈ K) :
    ∃ N, IsMatchingOn Jᶜ (UU C f) N ∧ (UU C f \ covered N (UU C f)).card ≤ dd C f ∧
      ¬∃ w, N.Adj v w :=
  ZZ_free s.hAS s.count.1 s.hfc s.valid hK hv

lemma Setup.sub (_s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) :
    K ⊆ UU C f \ A := comps_subset (mem_filter.mp hK).1

/-- Freed vertices have no complement edge to the large classes. -/
lemma Setup.wsep (s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) {v : V} (hv : v ∈ K)
    {w : V} (hw : w ∈ WW C f) : ¬ Jᶜ.Adj v w := by
  intro hvw
  obtain ⟨N, hN, hNd, hvN⟩ := s.free hK hv
  have hvU : v ∈ UU C f := (mem_sdiff.mp (s.sub hK hv)).1
  have hwU : w ∉ UU C f := (mem_sdiff.mp hw).2
  have hwC : w ∈ C := (mem_sdiff.mp hw).1
  have hvC : v ∈ C := UU_subset hvU
  have hvw' : v ≠ w := fun h => hwU (h ▸ hvU)
  have hgv : ∀ y ∈ C, col C f N y = col C f N v → y = v := by
    intro y _ h
    simp only [col, hvU, ↓reduceIte] at h
    by_cases hyU : y ∈ UU C f
    · simp only [hyU, ↓reduceIte, Sum.inr.injEq] at h
      by_contra hne
      exact hvN ⟨y, (hN.adj_of_pairColor_eq hne h).symm⟩
    · simp only [hyU, ↓reduceIte, reduceCtorEq] at h
  set g := col C f N with hg
  set g' := Function.update g w (g v) with hg'
  have hg'w : g' w = g v := Function.update_self _ _ _
  have hg'o : ∀ y, y ≠ w → g' y = g y := fun y hy => Function.update_of_ne hy _ _
  have hgp := col_proper s.hf.1 hN
  have hnadj : ¬ J.Adj v w := ((compl_adj _ _ _).mp hvw).2
  have hp' : Proper J C g' := by
    intro x hx y hy hxy heq
    by_cases hxw : x = w
    · have hyw : y ≠ w := fun h => (J.ne_of_adj hxy) (hxw.trans h.symm)
      rw [hxw, hg'w, hg'o y hyw] at heq
      have := hgv y hy heq.symm
      rw [hxw, this] at hxy
      exact hnadj hxy.symm
    · by_cases hyw : y = w
      · rw [hyw, hg'w, hg'o x hxw] at heq
        have := hgv x hx heq
        rw [hyw, this] at hxy
        exact hnadj hxy
      · rw [hg'o x hxw, hg'o y hyw] at heq
        exact hgp x hx y hy hxy heq
  have hcard : (C.image g').card ≤ chiOn J C := by
    refine (card_le_card ?_).trans (col_card_le s.hf hN hNd)
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    by_cases hxw : x = w
    · rw [hxw, hg'w]; exact mem_image_of_mem _ hvC
    · rw [hg'o x hxw]; exact mem_image_of_mem _ hx
  have hle := s.hf.le_sing g' hp' hcard
  have hdd := dd_le_sing (C := C) (f := f)
  have hvfree : v ∈ UU C f \ covered N (UU C f) :=
    mem_sdiff.mpr ⟨hvU, fun h => hvN (mem_covered.mp h).2⟩
  have hsub : singSet C g' ⊆ (UU C f \ covered N (UU C f)).erase v := by
    intro u hu
    obtain ⟨huC, hsu⟩ := mem_singSet.mp hu
    have huv : u ≠ v := by
      rintro rfl
      exact hvw' (hsu w hwC (by rw [hg'w, hg'o u hvw'])).symm
    have huw : u ≠ w := by
      rintro rfl
      exact hvw' (hsu v hvC (by rw [hg'w, hg'o v hvw']))
    have huU : u ∈ UU C f := by
      by_contra huU
      have huW : u ∈ WW C f := mem_sdiff.mpr ⟨huC, huU⟩
      have h3 := WW_fib huW
      have h4 : (((WW C f).filter (fun x => f x = f u)).erase u).erase w ≠ ∅ := by
        intro h
        have h5 := card_le_card (erase_subset u ((WW C f).filter (fun x => f x = f u)))
        have h6 := pred_card_le_card_erase (s := ((WW C f).filter (fun x => f x = f u)).erase u)
          (a := w)
        have h7 := pred_card_le_card_erase (s := (WW C f).filter (fun x => f x = f u)) (a := u)
        rw [h, card_empty] at h6
        omega
      obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr h4
      simp only [mem_erase, mem_filter] at hy
      obtain ⟨hyw, hyu, hyW, hfy⟩ := hy
      apply hyu
      apply hsu y (mem_sdiff.mp hyW).1
      rw [hg'o y hyw, hg'o u huw]
      simp only [hg, col, (mem_sdiff.mp hyW).2, huU, ↓reduceIte, hfy]
    refine mem_erase.mpr ⟨huv, mem_sdiff.mpr ⟨huU, fun hc => ?_⟩⟩
    obtain ⟨z, hz⟩ := (mem_covered.mp hc).2
    have hzU : z ∈ UU C f := hN.mem' hz
    have hzw : z ≠ w := fun h => hwU (h ▸ hzU)
    have hzu : z ≠ u := (hz.ne).symm
    apply hzu
    apply hsu z (UU_subset hzU)
    rw [hg'o z hzw, hg'o u huw]
    simp only [hg, col, hzU, huU, ↓reduceIte, pairColor, hN.partner_eq hz, hN.partner_eq hz.symm,
      Sym2.eq_swap]
  have h1 := (card_le_card hsub).trans_lt (card_erase_lt_of_mem hvfree)
  unfold sing at hle hdd
  omega


/-- A freed component needs at least half of its vertices (rounded up) as colours. -/
lemma Setup.clique (s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) :
    K.card + 1 ≤ 2 * chiOn J K := by
  have hKc := (mem_filter.mp hK).1
  obtain ⟨v, hv⟩ := comps_nonempty hKc
  obtain ⟨N, hN, hNd, hvN⟩ := s.free hK hv
  obtain ⟨_, hE1N, _⟩ := count_exc s.hbar s.hodd hN hNd
  have hmatched : ∀ u ∈ K, u ≠ v → ∃ z ∈ K, N.Adj u z := by
    intro u hu huv
    by_contra hno
    have hu' : u ∈ EE N K := mem_filter.mpr ⟨hu, hno⟩
    have hv' : v ∈ EE N K := mem_filter.mpr ⟨hv, fun ⟨z, _, hz⟩ => hvN ⟨z, hz⟩⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp (hE1N K hKc)
    rw [hx] at hu' hv'
    exact huv ((mem_singleton.mp hu').trans (mem_singleton.mp hv').symm)
  have hKU : K ⊆ UU C f := fun u hu => (mem_sdiff.mp (s.sub hK hu)).1
  have hKC : K ⊆ C := hKU.trans UU_subset
  have hNcl : ∀ u ∈ K, ∀ z, N.Adj u z → z ∈ K := by
    intro u hu z hz
    by_cases huv : u = v
    · exact absurd ⟨z, huv ▸ hz⟩ hvN
    · obtain ⟨z', hz'K, hz'⟩ := hmatched u hu huv
      rw [hN.uniq hz hz']; exact hz'K
  have hcl : ∀ u ∈ K, ∀ y ∈ C, col C f N y = col C f N u → y ∈ K := by
    intro u hu y _ h
    have huU := hKU hu
    simp only [col, huU, ↓reduceIte] at h
    by_cases hyU : y ∈ UU C f
    · simp only [hyU, ↓reduceIte, Sum.inr.injEq] at h
      by_cases hyu : y = u
      · rw [hyu]; exact hu
      · exact hNcl u hu y (hN.adj_of_pairColor_eq hyu h).symm
    · simp only [hyU, ↓reduceIte, reduceCtorEq] at h
  have h1 := card_image_le_chiOn_of_closed (col_proper s.hf.1 hN) (col_card_le s.hf hN hNd) hKC
    hcl
  have h2 : (K.image (col C f N)).card = (K.image (pairColor N)).card := by
    apply card_image_congr
    intro u hu y hy
    simp only [col, hKU hu, hKU hy, ↓reduceIte, Sum.inr.injEq]
  have h3 := card_image_pairColor hN hNcl
  have h4 : (covered N K).card = K.card - 1 := by
    rw [← card_erase_of_mem hv]
    congr 1
    ext u; simp only [mem_covered, mem_erase]
    constructor
    · rintro ⟨hu, hw⟩; exact ⟨fun h => hvN (h ▸ hw), hu⟩
    · rintro ⟨huv, hu⟩; obtain ⟨z, _, hz⟩ := hmatched u hu huv; exact ⟨hu, z, hz⟩
  have := card_pos.mpr ⟨v, hv⟩
  omega

/-- A complement edge from a freed component stays in it or goes to `A*`. -/
lemma Setup.adj_cases (s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) {u : V}
    (hu : u ∈ K) {x : V} (hx : x ∈ C) (hux : Jᶜ.Adj u x) : x ∈ K ∨ x ∈ Astar J C f A := by
  by_cases hxU : x ∈ UU C f
  · by_cases hxA : x ∈ A
    · right
      exact mem_filter.mpr ⟨hxA, ZZ_closed hK hxA hu hux.symm s.valid⟩
    · left
      exact comps_closed (mem_filter.mp hK).1 hu (mem_sdiff.mpr ⟨hxU, hxA⟩) hux
  · exact absurd hux (s.wsep hK hu (mem_sdiff.mpr ⟨hx, hxU⟩))

lemma Setup.final (s : Setup J C f A) : chiOn J C ≤ chiOn J (C \ Astar J C f A) := by
  set Z := Zf J C f A with hZ
  set As := Astar J C f A with hAs
  set Zs := Z.biUnion id with hZs
  set R := (C \ As) \ Zs with hR
  have hAsA : As ⊆ A := filter_subset _ _
  have hAsU : As ⊆ UU C f := hAsA.trans s.hAS
  have hZsT : Zs ⊆ UU C f \ A := by
    intro u hu
    obtain ⟨K, hK, huK⟩ := mem_biUnion.mp hu
    exact s.sub hK huK
  have hZsU : Zs ⊆ UU C f := fun u hu => (mem_sdiff.mp (hZsT hu)).1
  have hZsC : Zs ⊆ C \ As := by
    intro u hu
    refine mem_sdiff.mpr ⟨UU_subset (hZsU hu), fun h => ?_⟩
    exact (mem_sdiff.mp (hZsT hu)).2 (hAsA h)
  have hsplit : C \ As = Zs ∪ R := (union_sdiff_of_subset hZsC).symm
  have hjoin : ∀ u ∈ Zs, ∀ x ∈ R, J.Adj u x := by
    intro u hu x hx
    obtain ⟨K, hK, huK⟩ := mem_biUnion.mp hu
    obtain ⟨hxCA, hxZ⟩ := mem_sdiff.mp hx
    obtain ⟨hxC, hxA⟩ := mem_sdiff.mp hxCA
    by_contra hnadj
    have hne : u ≠ x := by rintro rfl; exact hxZ hu
    rcases s.adj_cases hK huK hxC ((compl_adj _ _ _).mpr ⟨hne, hnadj⟩) with h | h
    · exact hxZ (mem_biUnion.mpr ⟨K, hK, h⟩)
    · exact hxA h
  have h1 := chiOn_join (J := J) (disjoint_sdiff : Disjoint Zs ((C \ As) \ Zs)) hjoin
  rw [← hsplit] at h1
  -- the freed part
  have hZj : ∀ K ∈ Z, ∀ K' ∈ Z, K ≠ K' → ∀ u ∈ K, ∀ u' ∈ K', J.Adj u u' := by
    intro K hK K' hK' hne u hu u' hu'
    have hKc := (mem_filter.mp hK).1
    have hK'c := (mem_filter.mp hK').1
    have hdisj := comps_disjoint hKc hK'c hne
    by_contra hnadj
    have huu : u ≠ u' := by
      rintro rfl; exact Finset.disjoint_left.mp hdisj hu hu'
    have := comps_closed hKc hu (comps_subset hK'c hu') ((compl_adj _ _ _).mpr ⟨huu, hnadj⟩)
    exact Finset.disjoint_left.mp hdisj this hu'
  have h2 := sum_chiOn_le_of_join Z hZj
  have h3 : ∑ K ∈ Z, (K.card + 1) ≤ 2 * ∑ K ∈ Z, chiOn J K := by
    rw [mul_sum]; exact sum_le_sum fun K hK => s.clique hK
  have h4 : ∑ K ∈ Z, K.card = Zs.card := by
    rw [hZs, card_biUnion]
    · rfl
    · intro K hK K' hK' hne
      exact comps_disjoint (mem_filter.mp hK).1 (mem_filter.mp hK').1 hne
  rw [sum_add_distrib, ← card_eq_sum_ones, h4] at h3
  -- the rest, coloured by the extreme colouring
  have hM := Mf_matching s.hf.1
  set g₀ := col C f (Mf C f) with hg₀
  have hopt := col_card_le s.hf hM le_rfl
  have hRC : R ⊆ C := fun u hu => (mem_sdiff.mp (mem_sdiff.mp hu).1).1
  have hcl : ∀ u ∈ R, ∀ y ∈ C, g₀ y = g₀ u → y ∈ R := by
    intro u hu y hy h
    obtain ⟨huCA, huZ⟩ := mem_sdiff.mp hu
    obtain ⟨huC, huA⟩ := mem_sdiff.mp huCA
    by_cases hyu : y = u
    · rw [hyu]; exact hu
    by_cases huU : u ∈ UU C f
    · simp only [hg₀, col, huU, ↓reduceIte] at h
      by_cases hyU : y ∈ UU C f
      swap
      · simp only [hyU, ↓reduceIte, reduceCtorEq] at h
      simp only [hyU, ↓reduceIte, Sum.inr.injEq] at h
      have hadj : (Mf C f).Adj u y := (hM.adj_of_pairColor_eq hyu h).symm
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy, fun hyAs => ?_⟩, fun hyZ => ?_⟩
      · obtain ⟨hyA, hyZ⟩ := mem_filter.mp hyAs
        have huT : u ∈ UU C f \ A := by
          refine mem_sdiff.mpr ⟨huU, fun huA' => ?_⟩
          obtain ⟨hpT, hp⟩ := s.partner_mem huA'
          rw [hM.partner_eq hp, hM.uniq hp hadj] at hpT
          exact (mem_sdiff.mp hpT).2 hyA
        have hpu : partner (Mf C f) y = u := hM.partner_eq hadj.symm
        have : u ∈ phi0 (J := J) C f A y := by
          unfold phi0; rw [hpu]; exact self_mem_compOf huT
        exact huZ (mem_biUnion.mpr ⟨_, hyZ, this⟩)
      · obtain ⟨K, hK, hyK⟩ := mem_biUnion.mp hyZ
        rcases s.adj_cases hK hyK huC (hM.le hadj.symm) with h' | h'
        · exact huZ (mem_biUnion.mpr ⟨K, hK, h'⟩)
        · exact huA h'
    · simp only [hg₀, col, huU, ↓reduceIte] at h
      have hyU : y ∉ UU C f := by
        intro hyU; simp only [hyU, ↓reduceIte, reduceCtorEq] at h
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy, fun h' => hyU (hAsU h')⟩,
        fun h' => hyU (hZsU h')⟩
  have h5 := card_image_le_chiOn_of_closed (col_proper s.hf.1 hM) hopt hRC hcl
  set RU := R.filter (fun u => u ∈ UU C f) with hRU
  have hWR : WW C f ⊆ R := by
    intro w hw
    have hwU := (mem_sdiff.mp hw).2
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, fun h => hwU (hAsU h)⟩,
      fun h => hwU (hZsU h)⟩
  have h6 : ((WW C f).image f).card + (RU.image (pairColor (Mf C f))).card ≤
      (R.image g₀).card := by
    have hsub' : ((WW C f).image f).map (Function.Embedding.inl : V ↪ V ⊕ Sym2 V) ∪
        (RU.image (pairColor (Mf C f))).map (Function.Embedding.inr : Sym2 V ↪ V ⊕ Sym2 V) ⊆
        R.image g₀ := by
      intro c hc
      simp only [mem_union, mem_map, mem_image, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply] at hc
      rcases hc with ⟨_, ⟨w, hw, rfl⟩, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      · refine mem_image.mpr ⟨w, hWR hw, ?_⟩
        simp only [hg₀, col, (mem_sdiff.mp hw).2, ↓reduceIte]
      · obtain ⟨huR, huU⟩ := mem_filter.mp hu
        refine mem_image.mpr ⟨u, huR, ?_⟩
        simp only [hg₀, col, huU, ↓reduceIte]
    have hd' : Disjoint (((WW C f).image f).map (Function.Embedding.inl : V ↪ V ⊕ Sym2 V))
        ((RU.image (pairColor (Mf C f))).map (Function.Embedding.inr : Sym2 V ↪ V ⊕ Sym2 V)) := by
      rw [Finset.disjoint_left]
      intro c hc hc'
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hc hc'
      obtain ⟨_, _, rfl⟩ := hc
      obtain ⟨_, _, h⟩ := hc'
      exact Sum.inr_ne_inl h
    have := card_le_card hsub'
    rw [card_union_of_disjoint hd', card_map, card_map] at this
    exact this
  have hRUcl : ∀ u ∈ RU, ∀ z, (Mf C f).Adj u z → z ∈ RU := by
    intro u hu z hz
    obtain ⟨huR, huU⟩ := mem_filter.mp hu
    have hzU : z ∈ UU C f := hM.mem' hz
    refine mem_filter.mpr ⟨hcl u huR z (UU_subset hzU) ?_, hzU⟩
    simp only [hg₀, col, huU, hzU, ↓reduceIte, pairColor, hM.partner_eq hz,
      hM.partner_eq hz.symm, Sym2.eq_swap]
  have h7 := card_image_pairColor hM hRUcl
  have h8 : (covered (Mf C f) RU).card ≤ RU.card :=
    card_le_card (fun u hu => (mem_covered.mp hu).1)
  have hRUeq : RU = (UU C f \ As) \ Zs := by
    ext u
    simp only [hRU, hR, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, h2⟩
    · rintro ⟨⟨h3, h1⟩, h2⟩; exact ⟨⟨⟨UU_subset h3, h1⟩, h2⟩, h3⟩
  have hZsUA : Zs ⊆ UU C f \ As := by
    intro u hu
    exact mem_sdiff.mpr ⟨hZsU hu, (mem_sdiff.mp (hZsC hu)).2⟩
  have h9 : RU.card + Zs.card + As.card = (UU C f).card := by
    rw [hRUeq, card_sdiff_of_subset hZsUA, card_sdiff_of_subset hAsU]
    have a1 := card_le_card hZsUA
    rw [card_sdiff_of_subset hAsU] at a1
    have a2 := card_le_card hAsU
    omega
  have h10 := ZZ_card s.count.1 s.valid
  have h11 := two_mul_chi s.hf
  have h12 := dd_add (C := C) (f := f)
  change dd C f + As.card ≤ Z.card at h10
  have e1 : chiOn J (Z.biUnion id) = chiOn J Zs := rfl
  have e2 : chiOn J ((C \ As) \ Zs) = chiOn J R := rfl
  have e3 : (R.image (col C f (Mf C f))).card = (R.image g₀).card := rfl
  omega

/-- **Gallai's theorem.** A vertex-critical `J[C]` whose complement is connected satisfies
`2 χ(J[C]) ≤ |C| + 1`. -/
theorem gallai (hcrit : Critical J C) (hcoc : CoConnected J C) : 2 * chiOn J C ≤ C.card + 1 := by
  by_contra hbig
  push Not at hbig
  obtain ⟨f, hf⟩ := exists_extreme J C
  have hd2 := dd_large hf (by omega)
  obtain ⟨r, hr⟩ := even_cov hf.1
  have hdadd := dd_add (C := C) (f := f)
  have hex : ∃ A, A ⊆ UU C f ∧ A.card + dd C f ≤ (oddComps Jᶜ (UU C f \ A)).card := by
    obtain ⟨A, hAS, hA⟩ := exists_barrier (J := Jᶜ) (UU C f) (r + 1) (by omega) (by
      intro N hN; have := cov_le hf hN; omega)
    exact ⟨A, hAS, by omega⟩
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image
    ((UU C f).powerset.filter (fun A => A.card + dd C f ≤ (oddComps Jᶜ (UU C f \ A)).card))
    Finset.card
    (by obtain ⟨A, h1, h2⟩ := hex; exact ⟨A, mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩⟩)
  obtain ⟨hAS', hbar⟩ := mem_filter.mp hAmem
  have s : Setup J C f A := ⟨hf, mem_powerset.mp hAS', hbar,
    fun A' h1 h2 => hAmax A' (mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩)⟩
  -- `A*` is empty by criticality
  have hAs : Astar J C f A = ∅ := by
    by_contra hne
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
    have haC : a ∈ C := UU_subset (s.hAS (filter_subset _ _ ha))
    have h1 := s.final
    have h2 := chiOn_mono (J := J) (sdiff_subset_sdiff (le_refl C) (singleton_subset_iff.mpr ha))
    rw [← erase_eq] at h2
    have h3 := hcrit a haC
    omega
  -- two distinct freed components
  have hZ := ZZ_card s.count.1 s.valid
  change dd C f + (Astar J C f A).card ≤ (Zf J C f A).card at hZ
  obtain ⟨K1, hK1, K2, hK2, hne⟩ := one_lt_card.mp (by omega : 1 < (Zf J C f A).card)
  obtain ⟨u1, hu1⟩ := comps_nonempty (mem_filter.mp hK1).1
  obtain ⟨u2, hu2⟩ := comps_nonempty (mem_filter.mp hK2).1
  have hC : ∀ {K : Finset V}, K ∈ Zf J C f A → K ⊆ C := fun hK u hu =>
    UU_subset (mem_sdiff.mp (s.sub hK hu)).1
  have hreach := hcoc u1 (hC hK1 hu1) u2 (hC hK2 hu2)
  have hin : ∀ x, ReachIn Jᶜ C u1 x → x ∈ K1 := by
    intro x hx
    induction hx with
    | refl => exact hu1
    | tail _ hbc ih =>
      rcases s.adj_cases hK1 ih hbc.2.1 hbc.2.2 with h | h
      · exact h
      · rw [hAs] at h; simp at h
  exact Finset.disjoint_left.mp (comps_disjoint (mem_filter.mp hK1).1 (mem_filter.mp hK2).1 hne)
    (hin u2 hreach) hu2

end

end GeneralPositionNordhausGaddum
