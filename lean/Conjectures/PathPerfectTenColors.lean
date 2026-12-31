import Conjectures.PathPerfectThreeIsolates

/-!
# Color partitions of the connectors

The setup for the ten-color bound of `results/cameron-clow-path-perfect-cut/TEN-COLORS.md`:
colorings of the connector set, when a branch extends them, and branches with one exception.
-/

namespace PathPerfectThreeIsolates

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ}
variable {J : Finset V}

/-- A coloring which is proper on the connectors. -/
def Proper (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (σ : V → Fin K) : Prop :=
  ∀ x ∈ conn G J, ∀ y ∈ conn G J, G.Adj x y → σ x ≠ σ y

/-- The colors on the connectors. -/
def used (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (σ : V → Fin K) : Finset (Fin K) :=
  (conn G J).image σ

/-- The coloring `σ` of the connectors extends to the branch of `i`. -/
def Fits (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (σ : V → Fin K) (i : V) : Prop :=
  ∃ g : V → Fin K, Set.InjOn g (branch G J i) ∧
    ∀ z ∈ branch G J i, ∀ s ∈ conn G J, G.Adj s z → g z ≠ σ s

/-- The connectors which miss a vertex of the branch of `i`. -/
def exc (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (i : V) : Finset V :=
  (conn G J).filter fun s => ∃ z ∈ branch G J i, ¬G.Adj s z

/-- Some branch refuses every proper coloring of the connectors. -/
lemma exists_not_fits (hF : Free G) (hG : Critical G K) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    {σ : V → Fin K} (hσ : Proper G J σ) : ∃ i ∈ J, ¬Fits G J σ i := by
  classical
  by_contra h
  push Not at h
  have pick : ∀ i, ∃ g : V → Fin K, i ∈ J → Set.InjOn g (branch G J i) ∧
      ∀ z ∈ branch G J i, ∀ s ∈ conn G J, G.Adj s z → g z ≠ σ s := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨g, hg⟩ := h i hi
      exact ⟨g, fun _ => hg⟩
    · exact ⟨σ, fun h => absurd h hi⟩
  choose g hg using pick
  have rep : ∀ y, ∃ j, y ∉ conn G J → j ∈ J ∧ y ∈ branch G J j := by
    intro y
    by_cases hy : y ∈ conn G J
    · exact ⟨y, fun h => absurd hy h⟩
    obtain ⟨j, hj, h⟩ := exists_branch hJ hy
    exact ⟨j, fun _ => ⟨hj, h⟩⟩
  choose r hr using rep
  refine hG.not_col ⟨fun v => if v ∈ conn G J then σ v else g (r v) v, fun x y hxy => ?_⟩
  by_cases hx : x ∈ conn G J <;> by_cases hy : y ∈ conn G J <;> simp only [hx, hy, ↓reduceIte]
  · exact hσ x hx y hy hxy
  · exact ((hg _ (hr y hy).1).2 y (hr y hy).2 x hx hxy).symm
  · exact (hg _ (hr x hx).1).2 x (hr x hx).2 y hy hxy.symm
  · have e : r x = r y := by
      by_contra ne
      exact (branch_anticomplete hF hJ h5 (hr x hx).1 (hr y hy).1 ne (hr x hx).2
        (hr y hy).2).2 hxy
    rw [← e]
    exact fun c => hxy.ne ((hg _ (hr x hx).1).1 (hr x hx).2 (e ▸ (hr y hy).2) c)

/-- **Private partitions.** Every branch has a coloring of the connectors which every other
branch extends and it does not. -/
lemma exists_private (hF : Free G) (hG : Critical G K) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    {i : V} (hi : i ∈ J) : ∃ σ : V → Fin K, Proper G J σ ∧ ¬Fits G J σ i ∧
      ∀ j ∈ J, j ≠ i → Fits G J σ j := by
  obtain ⟨σ, hσ⟩ := hG.del i
  have ni : ∀ x ∈ conn G J, x ≠ i := fun x hx e => notMem_conn hi (e ▸ hx)
  have proper : Proper G J σ := fun x hx y hy h => hσ x y (ni x hx) (ni y hy) h
  have others : ∀ j ∈ J, j ≠ i → Fits G J σ j := by
    intro j hj ne
    have zi : ∀ z ∈ branch G J j, z ≠ i := fun z hz e =>
      (branch_anticomplete hF hJ h5 hj hi ne hz (self_mem_branch hi)).1 e
    refine ⟨σ, fun x hx y hy e => by_contra fun h => ?_, fun z hz s hs h =>
      (hσ s z (ni s hs) (zi z hz) h).symm⟩
    exact hσ x y (zi x hx) (zi y hy) (branch_clique hF hJ h5 hj hx hy h) e
  refine ⟨σ, proper, fun h => ?_, others⟩
  obtain ⟨j, hj, nf⟩ := exists_not_fits hF hG hJ h5 proper
  by_cases e : j = i
  exacts [nf (e ▸ h), nf (others j hj e)]

/-- A branch extends a coloring exactly when enough of its vertices can take distinct colors
already on the connectors. -/
lemma fits_iff (σ : V → Fin K) (i : V) :
    Fits G J σ i ↔ ∃ M ⊆ branch G J i, ∃ f : V → Fin K, Set.InjOn f M ∧
      (∀ z ∈ M, f z ∈ used G J σ ∧ ∀ s ∈ conn G J, σ s = f z → ¬G.Adj s z) ∧
      (branch G J i \ M).card ≤ K - (used G J σ).card := by
  classical
  set U := used G J σ with hU
  have free : (univ \ U).card = K - U.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨g, inj, hg⟩
    refine ⟨(branch G J i).filter (g · ∈ U), filter_subset _ _, g,
      inj.mono (by exact_mod_cast filter_subset _ _), fun z hz => ?_, ?_⟩
    · obtain ⟨zb, zU⟩ := mem_filter.mp hz
      exact ⟨zU, fun s hs e h => hg z zb s hs h e.symm⟩
    · rw [← free]
      refine card_le_card_of_injOn g (fun z hz => ?_)
        (inj.mono (by exact_mod_cast sdiff_subset))
      obtain ⟨zb, zn⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => zn (mem_filter.mpr ⟨zb, h⟩)⟩
  · rintro ⟨M, sub, f, inj, hf, few⟩
    set R := branch G J i \ M with hR
    obtain ⟨T, hT, Tc⟩ := exists_subset_card_eq (show R.card ≤ (univ \ U).card by lia)
    let e := Finset.equivOfCardEq Tc.symm
    let g : V → Fin K := fun z => if h : z ∈ R then (e ⟨z, h⟩).1 else f z
    have gR : ∀ z ∈ R, g z ∉ U := by
      intro z hz
      simp only [g, dite_eq_left hz]
      exact (mem_sdiff.mp (hT (e ⟨z, hz⟩).2)).2
    have gM : ∀ z ∈ branch G J i, z ∉ R → z ∈ M ∧ g z = f z := by
      intro z hz hn
      refine ⟨by_contra fun h => hn (mem_sdiff.mpr ⟨hz, h⟩), ?_⟩
      simp only [g, dite_eq_right hn]
    refine ⟨g, fun x hx y hy h => ?_, fun z hz s hs adj c => ?_⟩
    · by_cases xR : x ∈ R <;> by_cases yR : y ∈ R
      · simp only [g, dite_eq_left xR, dite_eq_left yR] at h
        exact Subtype.ext_iff.mp (e.injective (Subtype.ext h))
      · obtain ⟨yM, gy⟩ := gM y hy yR
        exact absurd (h.trans gy ▸ (hf y yM).1) (gR x xR)
      · obtain ⟨xM, gx⟩ := gM x hx xR
        exact absurd (h.symm.trans gx ▸ (hf x xM).1) (gR y yR)
      · obtain ⟨xM, gx⟩ := gM x hx xR
        obtain ⟨yM, gy⟩ := gM y hy yR
        exact inj xM yM (gx.symm.trans (h.trans gy))
    · by_cases zR : z ∈ R
      · exact gR z zR (c ▸ mem_image_of_mem _ hs)
      · obtain ⟨zM, gz⟩ := gM z hz zR
        exact (hf z zM).2 s hs (c.symm.trans gz) adj

/-- With a single exceptional connector `x`, a branch of size `n` extends `σ` exactly when `n`
colors are unused, or `n - 1` are unused and no other connector shares the color of `x`. -/
lemma fits_single {σ : V → Fin K} {i x : V} (hx : exc G J i = {x}) :
    Fits G J σ i ↔ (branch G J i).card ≤ K - (used G J σ).card ∨
      (branch G J i).card = K - (used G J σ).card + 1 ∧
        ∀ s ∈ conn G J, σ s = σ x → s = x := by
  classical
  have xexc : x ∈ exc G J i := hx ▸ mem_singleton_self _
  obtain ⟨xS, z0, z0b, z0n⟩ := mem_filter.mp xexc
  have only : ∀ z ∈ branch G J i, ∀ c ∈ used G J σ,
      (∀ s ∈ conn G J, σ s = c → ¬G.Adj s z) →
      c = σ x ∧ ∀ s ∈ conn G J, σ s = σ x → s = x := by
    intro z hz c hc h
    have key : ∀ s ∈ conn G J, σ s = c → s = x := fun s hs e =>
      mem_singleton.mp (by
        have : s ∈ exc G J i := mem_filter.mpr ⟨hs, z, hz, h s hs e⟩
        rwa [hx] at this)
    obtain ⟨s, hs, e⟩ := mem_image.mp hc
    have : s = x := key s hs e
    subst this
    exact ⟨e.symm, fun t ht et => key t ht (et.trans e)⟩
  rw [fits_iff]
  constructor
  · rintro ⟨M, sub, f, inj, hf, few⟩
    have M1 : M.card ≤ 1 := card_le_one.mpr fun a ha b hb => inj ha hb
      ((only a (sub ha) _ (hf a ha).1 (hf a ha).2).1.trans
        (only b (sub hb) _ (hf b hb).1 (hf b hb).2).1.symm)
    have total := card_sdiff_add_card_eq_card sub
    rcases M.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [h, card_empty] at total
      rw [h] at few
      exact Or.inl (by lia)
    · have := (only z (sub hz) _ (hf z hz).1 (hf z hz).2).2
      rcases le_or_gt (branch G J i).card (K - (used G J σ).card) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by lia, this⟩
  · rintro (h | ⟨h, alone⟩)
    · exact ⟨∅, empty_subset _, σ, by simp, by simp, by simpa using h⟩
    · refine ⟨{z0}, by simpa, fun _ => σ x, by simp, fun z hz => ?_, ?_⟩
      · rw [mem_singleton] at hz
        subst hz
        refine ⟨mem_image_of_mem _ xS, fun s hs e => ?_⟩
        rw [alone s hs e]
        exact z0n
      · rw [card_sdiff_of_subset (by simpa), card_singleton]
        lia

/-- Two branches with the same single exceptional connector cannot both exist. -/
lemma single_injective (hF : Free G) (hG : Critical G K) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    {i j x : V} (hi : i ∈ J) (hj : j ∈ J) (hxi : exc G J i = {x}) (hxj : exc G J j = {x}) :
    i = j := by
  by_contra ne
  -- the smaller branch fits whenever the larger one does
  have key : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → exc G J a = {x} → exc G J b = {x} →
      (branch G J a).card ≤ (branch G J b).card → False := by
    intro a ha b hb ab xa xb le
    obtain ⟨σ, -, nf, rest⟩ := exists_private hF hG hJ h5 ha
    refine nf ((fits_single xa).mpr ?_)
    rcases (fits_single xb).mp (rest b hb ab.symm) with h | ⟨h, alone⟩
    · exact Or.inl (le.trans h)
    rcases le_or_gt (branch G J a).card (K - (used G J σ).card) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨by lia, alone⟩
  rcases le_total (branch G J i).card (branch G J j).card with h | h
  exacts [key i hi j hj ne hxi hxj h, key j hj i hi (Ne.symm ne) hxj hxi h]

/-- All branches with a single exceptional connector have the same size. -/
lemma single_card_eq (hF : Free G) (hG : Critical G K) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    {i j x y : V} (hi : i ∈ J) (hj : j ∈ J) (hxi : exc G J i = {x}) (hyj : exc G J j = {y}) :
    (branch G J i).card = (branch G J j).card := by
  have key : ∀ a ∈ J, ∀ b ∈ J, ∀ xa xb, exc G J a = {xa} → exc G J b = {xb} →
      ¬(branch G J a).card < (branch G J b).card := by
    intro a ha b hb xa xb ea eb lt
    have ab : a ≠ b := fun e => by rw [e] at lt; exact lt.false
    obtain ⟨σ, -, nf, rest⟩ := exists_private hF hG hJ h5 ha
    refine nf ((fits_single ea).mpr (Or.inl ?_))
    rcases (fits_single eb).mp (rest b hb ab.symm) with h | ⟨h, -⟩ <;> lia
  exact le_antisymm (not_lt.mp (key j hj i hi y x hyj hxi)) (not_lt.mp (key i hi j hj x y hxi hyj))

end PathPerfectThreeIsolates
