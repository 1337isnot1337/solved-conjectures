import Conjectures.PathPerfectThreeIsolates
import Mathlib.Combinatorics.SimpleGraph.Acyclic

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

/-- For each proper coloring of the connectors, some branch refuses that coloring. -/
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

/-! ## Branches without exceptions, and with two -/

/-- A color usable at a vertex lies on exceptional connectors only. -/
lemma class_sub_exc {σ : V → Fin K} {i z : V} {c : Fin K} (hz : z ∈ branch G J i)
    (h : ∀ s ∈ conn G J, σ s = c → ¬G.Adj s z) {s : V} (hs : s ∈ conn G J) (e : σ s = c) :
    s ∈ exc G J i :=
  mem_filter.mpr ⟨hs, z, hz, h s hs e⟩

lemma fits_of_card_le {σ : V → Fin K} {i : V}
    (h : (branch G J i).card ≤ K - (used G J σ).card) : Fits G J σ i :=
  (fits_iff σ i).mpr ⟨∅, empty_subset _, σ, by simp, by simp, by simpa using h⟩

lemma fits_none {σ : V → Fin K} {i : V} (hi : exc G J i = ∅) :
    Fits G J σ i ↔ (branch G J i).card ≤ K - (used G J σ).card := by
  refine ⟨fun h => ?_, fits_of_card_le⟩
  obtain ⟨M, sub, f, -, hf, few⟩ := (fits_iff σ i).mp h
  have : M = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨s, hs, e⟩ := mem_image.mp (hf z hz).1
    have := class_sub_exc (sub hz) (hf z hz).2 hs e
    rw [hi] at this
    exact notMem_empty _ this
  simpa [this] using few

/-- At most one branch has no exceptional connector. -/
lemma none_injective (hF : Free G) (hG : Critical G K) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    {i j : V} (hi : i ∈ J) (hj : j ∈ J) (ei : exc G J i = ∅) (ej : exc G J j = ∅) : i = j := by
  by_contra ne
  have key : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → exc G J a = ∅ → exc G J b = ∅ →
      (branch G J a).card ≤ (branch G J b).card → False := by
    intro a ha b hb ab xa xb le
    obtain ⟨σ, -, nf, rest⟩ := exists_private hF hG hJ h5 ha
    exact nf ((fits_none xa).mpr (le.trans ((fits_none xb).mp (rest b hb ab.symm))))
  rcases le_total (branch G J i).card (branch G J j).card with h | h
  exacts [key i hi j hj ne ei ej h, key j hj i hi (Ne.symm ne) ej ei h]

/-- Once there is a branch with one exception, every branch has one. -/
lemma exc_nonempty (hF : Free G) (hG : Critical G K) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    {l x : V} (hl : l ∈ J) (el : exc G J l = {x}) {i : V} (hi : i ∈ J) : (exc G J i).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro ei
  have il : i ≠ l := by
    rintro rfl
    rw [ei] at el
    exact (singleton_ne_empty x) el.symm
  have xS : x ∈ conn G J :=
    (mem_filter.mp (show x ∈ exc G J l from el ▸ mem_singleton_self _)).1
  rcases lt_or_ge (branch G J i).card (branch G J l).card with h | h
  · obtain ⟨σ, -, nf, rest⟩ := exists_private hF hG hJ h5 hi
    refine nf ((fits_none ei).mpr ?_)
    rcases (fits_single el).mp (rest l hl il.symm) with h' | ⟨h', -⟩ <;> lia
  · obtain ⟨σ, -, nf, rest⟩ := exists_private hF hG hJ h5 hl
    refine nf (fits_of_card_le ?_)
    exact h.trans ((fits_none ei).mp (rest i hi il))

/-- A branch sharing the exception of a single-exception branch does not have exactly two,
provided some other single-exception branch exists. -/
lemma card_exc_ne_two (hF : Free G) (hG : Critical G K) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    {l l' c x x' : V} (hl : l ∈ J) (hl' : l' ∈ J) (hc : c ∈ J) (el : exc G J l = {x})
    (el' : exc G J l' = {x'}) (ll : l ≠ l') (cl : c ≠ l) (xc : x ∈ exc G J c) :
    (exc G J c).card ≠ 2 := by
  intro two
  obtain ⟨y, z, yz, ec⟩ := card_eq_two.mp two
  have size := single_card_eq hF hG hJ h5 hl hl' el el'
  have big : (branch G J l).card + 1 ≤ (branch G J c).card := by
    by_contra h
    obtain ⟨σ, -, nf, rest⟩ := exists_private hF hG hJ h5 hc
    refine nf ?_
    rcases (fits_single el).mp (rest l hl cl.symm) with h' | ⟨h', alone⟩
    · exact fits_of_card_le (by lia)
    -- use the class of `x` at a vertex of `c` which misses `x`
    rcases le_or_gt (branch G J c).card (K - (used G J σ).card) with h'' | h''
    · exact fits_of_card_le h''
    obtain ⟨xS, w, wb, wn⟩ := mem_filter.mp xc
    refine (fits_iff σ c).mpr ⟨{w}, by simpa, fun _ => σ x, by simp, fun u hu => ?_, ?_⟩
    · rw [mem_singleton] at hu
      subst hu
      refine ⟨mem_image_of_mem _ xS, fun s hs e => ?_⟩
      rw [alone s hs e]
      exact wn
    · rw [card_sdiff_of_subset (by simpa), card_singleton]
      lia
  obtain ⟨σ, -, nf, rest⟩ := exists_private hF hG hJ h5 hl
  have other : (branch G J l').card ≤ K - (used G J σ).card + 1 := by
    rcases (fits_single el').mp (rest l' hl' ll.symm) with h | ⟨h, -⟩ <;> lia
  have few : ¬(branch G J l).card ≤ K - (used G J σ).card := fun h => nf (fits_of_card_le h)
  have shared : ¬∀ s ∈ conn G J, σ s = σ x → s = x := fun h =>
    nf ((fits_single el).mpr (Or.inr ⟨by lia, h⟩))
  -- then `c` needs two singleton classes among its two exceptions
  obtain ⟨M, sub, f, inj, hf, rest'⟩ := (fits_iff σ c).mp (rest c hc cl)
  have M2 : 1 < M.card := by
    have := card_sdiff_add_card_eq_card sub
    lia
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp M2
  have cl1 : ∀ u ∈ M, ∃ s ∈ exc G J c, σ s = f u ∧ ∀ t ∈ conn G J, σ t = f u → t ∈ exc G J c := by
    intro u hu
    obtain ⟨s, hs, e⟩ := mem_image.mp (hf u hu).1
    exact ⟨s, class_sub_exc (sub hu) (hf u hu).2 hs e, e, fun t ht et =>
      class_sub_exc (sub hu) (hf u hu).2 ht et⟩
  have fab : f a ≠ f b := fun e => ab (inj ha hb e)
  obtain ⟨s, sc, es, sa⟩ := cl1 a ha
  obtain ⟨t, tc, et, tb⟩ := cl1 b hb
  have st : s ≠ t := fun e => fab (es.symm.trans (e ▸ et))
  have pair : exc G J c = {s, t} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact sc
      · rw [mem_singleton] at hu; exact hu ▸ tc
    · rw [two, card_pair st]
  apply shared
  intro u hu e
  rw [pair, mem_insert, mem_singleton] at xc
  have uc : u ∈ exc G J c := by
    rcases xc with h | h
    · exact sa u hu (by rw [e, h, es])
    · exact tb u hu (by rw [e, h, et])
  rw [pair, mem_insert, mem_singleton] at uc
  rcases xc with h1 | h1 <;> rcases uc with h2 | h2
  · rw [h1, h2]
  · exact absurd (es.symm.trans (h1 ▸ e.symm.trans (h2 ▸ et))) fab
  · exact absurd (es.symm.trans (h2 ▸ e.trans (h1 ▸ et))) fab
  · rw [h1, h2]

/-! ## Two disjoint sets of branches -/

/-- Incidence and counting conditions on a nonempty set of branches. Each exception
belongs to two branches in the set and to none outside it. Connectivity is not assumed. -/
structure Tight (G : SimpleGraph V) [DecidableRel G.Adj] (J C : Finset V) : Prop where
  sub : C ⊆ J
  ne : C.Nonempty
  two : ∀ s ∈ C.biUnion (exc G J), (C.filter fun i => s ∈ exc G J i).card = 2
  closed : ∀ s ∈ C.biUnion (exc G J), ∀ i ∈ J, s ∈ exc G J i → i ∈ C
  count : C.card = (C.biUnion (exc G J)).card + 1
  linked : 1 < C.card → ∀ i ∈ C, (exc G J i).Nonempty

lemma Tight.sum (h : Tight G J C) : ∑ i ∈ C, (exc G J i).card + 2 = 2 * C.card := by
  have double : ∑ i ∈ C, (exc G J i).card =
      ∑ s ∈ C.biUnion (exc G J), (C.filter fun i => s ∈ exc G J i).card := by
    have : ∀ i ∈ C, exc G J i = (C.biUnion (exc G J)).filter fun s => s ∈ exc G J i := by
      intro i hi
      ext s
      simp only [mem_filter, mem_biUnion]
      exact ⟨fun hs => ⟨⟨i, hi, hs⟩, hs⟩, fun h => h.2⟩
    rw [sum_congr rfl fun i hi => congrArg card (this i hi)]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i s => s ∈ exc G J i)
  rw [double, sum_congr rfl h.two, sum_const, smul_eq_mul]
  have := h.count
  lia

/-- The connectors outnumber the branches by at most... so two components are trees. -/
lemma exists_two_tight (hF : Free G) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    (cut : (conn G J).card + 2 ≤ J.card) :
    ∃ C D : Finset V, Tight G J C ∧ Tight G J D ∧ Disjoint C D := by
  classical
  let H : SimpleGraph J :=
    { Adj := fun i k => i ≠ k ∧ (exc G J i.1 ∩ exc G J k.1).Nonempty
      symm := ⟨fun i k h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have twice : ∀ s ∈ conn G J, (J.filter fun i => s ∈ exc G J i).card ≤ 2 := by
    intro s hs
    by_contra h
    exact not_three_exceptions hF hJ h5 hs (J.filter fun i => s ∈ exc G J i)
      (filter_subset _ _) (by lia) fun i hi => (mem_filter.mp (mem_filter.mp hi).2).2
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  set part : H.ConnectedComponent → Finset V := fun c =>
    (univ.filter fun i : J => H.connectedComponentMk i = c).image Subtype.val with hpart
  have mem_part : ∀ c i, i ∈ part c ↔ ∃ h : i ∈ J, H.connectedComponentMk ⟨i, h⟩ = c := by
    intro c i
    simp only [hpart, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, ha⟩, h, rfl⟩
      exact ⟨ha, h⟩
    · rintro ⟨h, e⟩
      exact ⟨⟨i, h⟩, e, rfl⟩
  set U : H.ConnectedComponent → Finset V := fun c => (part c).biUnion (exc G J) with hU
  have psub : ∀ c, part c ⊆ J := fun c i hi => ((mem_part c i).mp hi).1
  -- exceptions stay inside one component
  have closed : ∀ c, ∀ s ∈ U c, ∀ k ∈ J, s ∈ exc G J k → k ∈ part c := by
    intro c s hs k hk hsk
    obtain ⟨i, hi, hsi⟩ := mem_biUnion.mp hs
    obtain ⟨iJ, ic⟩ := (mem_part c i).mp hi
    refine (mem_part c k).mpr ⟨hk, ?_⟩
    by_cases e : i = k
    · subst e; exact ic
    have adj : H.Adj ⟨i, iJ⟩ ⟨k, hk⟩ :=
      ⟨fun h => e (congrArg Subtype.val h), s, mem_inter.mpr ⟨hsi, hsk⟩⟩
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adj).symm.trans ic
  have Udis : (↑(univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent).PairwiseDisjoint
      U := by
    intro c _ d _ cd
    refine disjoint_left.mpr fun s hc hd => cd ?_
    obtain ⟨k, hk, hsk⟩ := mem_biUnion.mp hd
    obtain ⟨kJ, kd⟩ := (mem_part d k).mp hk
    obtain ⟨_, kc⟩ := (mem_part c k).mp (closed c s hc k kJ hsk)
    exact kc.symm.trans kd
  have Usub : univ.biUnion U ⊆ conn G J := by
    intro s hs
    obtain ⟨c, -, hs⟩ := mem_biUnion.mp hs
    obtain ⟨i, -, hsi⟩ := mem_biUnion.mp hs
    exact (mem_filter.mp hsi).1
  have sumU : ∑ c, (U c).card ≤ (conn G J).card := by
    rw [← card_biUnion Udis]
    exact card_le_card Usub
  have sumP : ∑ c, (part c).card = J.card := by
    have e : ∀ c, (part c).card = (univ.filter fun i : J => H.connectedComponentMk i = c).card :=
      fun c => card_image_of_injective _ Subtype.val_injective
    rw [sum_congr rfl fun c _ => e c]
    rw [← card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := univ)
      (s := univ) (fun _ _ => mem_univ _), card_univ, Fintype.card_coe]
  set two : H.ConnectedComponent → Finset V := fun c =>
    (U c).filter fun s => ((part c).filter fun i => s ∈ exc G J i).card = 2 with htwo
  -- a component is connected, so it needs a two-ended connector for each edge of a tree
  have tree : ∀ c, (part c).card ≤ (two c).card + 1 := by
    intro c
    have conn' := c.connected_toSimpleGraph
    have h1 := conn'.card_vert_le_card_edgeSet_add_one
    have h2 : Nat.card c.supp = (part c).card := by
      rw [show (part c).card = (univ.filter fun i : J => H.connectedComponentMk i = c).card from
        card_image_of_injective _ Subtype.val_injective, Nat.card_eq_fintype_card,
        Fintype.card_of_subtype (univ.filter fun i : J => H.connectedComponentMk i = c)]
      intro x
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    have h3 : Nat.card c.toSimpleGraph.edgeSet ≤ (two c).card := by
      have pick : ∀ e : c.toSimpleGraph.edgeSet, ∃ s ∈ two c, ∀ v ∈ (e : Sym2 c),
          s ∈ exc G J v.1.1 := by
        rintro ⟨e, he⟩
        induction e with
        | _ a b =>
          have adj : H.Adj a.1 b.1 := he
          obtain ⟨ne, s, hs⟩ := adj
          obtain ⟨sa, sb⟩ := mem_inter.mp hs
          have ap : a.1.1 ∈ part c := (mem_part c _).mpr ⟨a.1.2, a.2⟩
          have bp : b.1.1 ∈ part c := (mem_part c _).mpr ⟨b.1.2, b.2⟩
          have ab : a.1.1 ≠ b.1.1 := fun h => ne (Subtype.ext h)
          refine ⟨s, mem_filter.mpr ⟨mem_biUnion.mpr ⟨_, ap, sa⟩, le_antisymm ?_ ?_⟩, ?_⟩
          · refine le_trans (card_le_card (filter_subset_filter _ (psub c))) (twice s ?_)
            exact (mem_filter.mp sa).1
          · refine (card_pair ab).symm.le.trans (card_le_card fun x hx => ?_)
            rcases mem_insert.mp hx with rfl | hx
            · exact mem_filter.mpr ⟨ap, sa⟩
            · rw [mem_singleton] at hx; subst hx; exact mem_filter.mpr ⟨bp, sb⟩
          · intro v hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            exacts [sa, sb]
      choose f f2 fv using pick
      have inj : Function.Injective fun e => (⟨f e, f2 e⟩ : two c) := by
        intro e e' h
        replace h : f e = f e' := Subtype.ext_iff.mp h
        apply Subtype.ext
        obtain ⟨e, he⟩ := e
        obtain ⟨e', he'⟩ := e'
        have all : ∀ v : c, f ⟨e, he⟩ ∈ exc G J v.1.1 → v ∈ e' → v ∈ e := by
          intro v hv hv'
          have card2 := (mem_filter.mp (f2 ⟨e, he⟩)).2
          induction e with
          | _ a b =>
            have ab : a ≠ b := (show c.toSimpleGraph.Adj a b from he).ne
            have av := fv ⟨s(a, b), he⟩ a (Sym2.mem_mk_left _ _)
            have bv := fv ⟨s(a, b), he⟩ b (Sym2.mem_mk_right _ _)
            by_contra nv
            rw [Sym2.mem_iff, not_or] at nv
            have three : ({a.1.1, b.1.1, v.1.1} : Finset V) ⊆
                (part c).filter fun i => f ⟨s(a, b), he⟩ ∈ exc G J i := by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              exacts [mem_filter.mpr ⟨(mem_part c _).mpr ⟨a.1.2, a.2⟩, av⟩,
                mem_filter.mpr ⟨(mem_part c _).mpr ⟨b.1.2, b.2⟩, bv⟩,
                mem_filter.mpr ⟨(mem_part c _).mpr ⟨v.1.2, v.2⟩, hv⟩]
            have inj' : ∀ p q : c, p.1.1 = q.1.1 → p = q := fun p q h =>
              Subtype.ext (Subtype.ext h)
            have := card_le_card three
            rw [card2, card_eq_three.mpr ⟨_, _, _, fun h => ab (inj' _ _ h),
              fun h => nv.1 (inj' _ _ h.symm), fun h => nv.2 (inj' _ _ h.symm), rfl⟩] at this
            lia
        induction e' with
        | _ a b =>
          have ab : a ≠ b := (show c.toSimpleGraph.Adj a b from he').ne
          have av := fv ⟨s(a, b), he'⟩ a (Sym2.mem_mk_left _ _)
          have bv := fv ⟨s(a, b), he'⟩ b (Sym2.mem_mk_right _ _)
          rw [← h] at av bv
          exact (Sym2.mem_and_mem_iff ab).mp
            ⟨all a av (Sym2.mem_mk_left _ _), all b bv (Sym2.mem_mk_right _ _)⟩
      have := Nat.card_le_card_of_injective _ inj
      rwa [Nat.card_eq_fintype_card (α := two c), Fintype.card_coe] at this
    exact h2 ▸ h1.trans (Nat.add_le_add_right h3 1)
  have tightc : ∀ c, (part c).card = (U c).card + 1 → Tight G J (part c) := by
    intro c hc
    have full : two c = U c := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      have := tree c
      lia
    refine ⟨psub c, ?_, fun s hs => ?_, closed c, hc, fun big i hi => ?_⟩
    · exact card_pos.mp (by lia)
    · have : s ∈ two c := full.symm ▸ hs
      exact (mem_filter.mp this).2
    · obtain ⟨k, hk, ki⟩ := exists_mem_ne big i
      obtain ⟨iJ, ic⟩ := (mem_part c i).mp hi
      obtain ⟨kJ, kc⟩ := (mem_part c k).mp hk
      have reach : H.Reachable ⟨i, iJ⟩ ⟨k, kJ⟩ :=
        SimpleGraph.ConnectedComponent.exact (ic.trans kc.symm)
      obtain ⟨w⟩ := reach
      cases w with
      | nil => exact absurd rfl ki
      | cons adj _ => exact adj.2.mono inter_subset_left
  have le : ∀ c, (part c).card ≤ (U c).card + 1 := fun c =>
    (tree c).trans (Nat.add_le_add_right (card_le_card (filter_subset _ _)) 1)
  set good := univ.filter fun c => (part c).card = (U c).card + 1 with hgood
  have many : 1 < good.card := by
    have : ∑ c, (part c).card ≤ ∑ c, ((U c).card + if c ∈ good then 1 else 0) := by
      refine sum_le_sum fun c _ => ?_
      split_ifs with h
      · exact le c
      · have : (part c).card ≠ (U c).card + 1 := fun e => h (mem_filter.mpr ⟨mem_univ _, e⟩)
        have := le c
        lia
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one, sumP] at this
    lia
  obtain ⟨c, hc, d, hd, cd⟩ := one_lt_card.mp many
  refine ⟨part c, part d, tightc c (mem_filter.mp hc).2, tightc d (mem_filter.mp hd).2,
    disjoint_left.mpr fun i hi hi' => cd ?_⟩
  obtain ⟨_, e1⟩ := (mem_part c i).mp hi
  obtain ⟨_, e2⟩ := (mem_part d i).mp hi'
  exact e1.symm.trans e2

/-- The branches with a single exceptional connector. -/
def leaves (G : SimpleGraph V) [DecidableRel G.Adj] (J C : Finset V) : Finset V :=
  C.filter fun i => (exc G J i).card = 1

/-- There exist two disjoint sets satisfying `Tight`, each with at least three branches that
have a single exception. Every branch in `J` has an exception. -/
theorem exists_six_leaves (hF : Free G) (hG : Critical G K) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    (cut : (conn G J).card + 2 ≤ J.card) :
    (∀ i ∈ J, (exc G J i).Nonempty) ∧
      ∃ C D : Finset V, Tight G J C ∧ Tight G J D ∧ Disjoint C D ∧
        3 ≤ (leaves G J C).card ∧ 3 ≤ (leaves G J D).card := by
  obtain ⟨C, D, hC, hD, dis⟩ := exists_two_tight hF hJ h5 cut
  -- A tight set with at least two branches has a single-exception branch.
  have leaf2 : ∀ C, Tight G J C → 1 < C.card → 1 < (leaves G J C).card := by
    intro C hC big
    have s := hC.sum
    have : ∑ i ∈ C, 2 ≤ ∑ i ∈ C, ((exc G J i).card + if i ∈ leaves G J C then 1 else 0) := by
      refine sum_le_sum fun i hi => ?_
      have pos := card_pos.mpr (hC.linked big i hi)
      split_ifs with h
      · lia
      · have : (exc G J i).card ≠ 1 := fun e => h (mem_filter.mpr ⟨hi, e⟩)
        lia
    have sub : C ∩ leaves G J C = leaves G J C := inter_eq_right.mpr (filter_subset _ _)
    rw [sum_add_distrib, sum_ite_mem, sub, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      mul_one] at this
    lia
  -- there is such a component
  have some_leaf : ∃ l ∈ J, ∃ x, exc G J l = {x} := by
    have : 1 < C.card ∨ 1 < D.card := by
      by_contra h
      rw [not_or, not_lt, not_lt] at h
      have lone : ∀ C, Tight G J C → C.card ≤ 1 → ∃ i ∈ C, exc G J i = ∅ := by
        intro C hC le
        obtain ⟨i, hi⟩ := hC.ne
        have := hC.sum
        have s1 := single_le_sum (f := fun i => (exc G J i).card) (fun _ _ => Nat.zero_le _) hi
        have : C.card = 1 := le_antisymm le (card_pos.mpr hC.ne)
        exact ⟨i, hi, card_eq_zero.mp (by lia)⟩
      obtain ⟨i, hi, ei⟩ := lone C hC h.1
      obtain ⟨j, hj, ej⟩ := lone D hD h.2
      have := none_injective hF hG hJ h5 (hC.sub hi) (hD.sub hj) ei ej
      exact disjoint_left.mp dis hi (this ▸ hj)
    have find : ∀ C, Tight G J C → 1 < C.card → ∃ l ∈ J, ∃ x, exc G J l = {x} := by
      intro C hC big
      obtain ⟨l, hl⟩ := card_pos.mp (zero_lt_one.trans (leaf2 C hC big))
      obtain ⟨lC, e⟩ := mem_filter.mp hl
      exact ⟨l, hC.sub lC, card_eq_one.mp e⟩
    rcases this with h | h
    exacts [find C hC h, find D hD h]
  obtain ⟨l0, l0J, x0, e0⟩ := some_leaf
  have all : ∀ i ∈ J, (exc G J i).Nonempty := fun i hi => exc_nonempty hF hG hJ h5 l0J e0 hi
  have three : ∀ C, Tight G J C → 3 ≤ (leaves G J C).card := by
    intro C hC
    have big : 1 < C.card := by
      obtain ⟨i, hi⟩ := hC.ne
      have := hC.sum
      have s1 := single_le_sum (f := fun i => (exc G J i).card) (fun _ _ => Nat.zero_le _) hi
      have := card_pos.mpr (all i (hC.sub hi))
      lia
    have two := leaf2 C hC big
    obtain ⟨l, hl, l', hl', ll⟩ := one_lt_card.mp two
    obtain ⟨lC, e⟩ := mem_filter.mp hl
    obtain ⟨lC', e'⟩ := mem_filter.mp hl'
    obtain ⟨x, ex⟩ := card_eq_one.mp e
    obtain ⟨x', ex'⟩ := card_eq_one.mp e'
    -- the neighbor of a single-exception branch has at least three exceptions
    have xU : x ∈ C.biUnion (exc G J) :=
      mem_biUnion.mpr ⟨l, lC, ex ▸ mem_singleton_self _⟩
    obtain ⟨c, hc, cl⟩ := exists_mem_ne (show 1 < (C.filter fun i => x ∈ exc G J i).card by
      rw [hC.two x xU]; lia) l
    obtain ⟨cC, xc⟩ := mem_filter.mp hc
    have c3 : 3 ≤ (exc G J c).card := by
      have pos := card_pos.mpr (all c (hC.sub cC))
      have n1 : (exc G J c).card ≠ 1 := by
        intro h
        obtain ⟨y, ey⟩ := card_eq_one.mp h
        have : y = x := (mem_singleton.mp (ey ▸ xc)).symm
        exact cl (single_injective hF hG hJ h5 (hC.sub cC) (hC.sub lC) (this ▸ ey) ex)
      have n2 := card_exc_ne_two hF hG hJ h5 (hC.sub lC) (hC.sub lC') (hC.sub cC) ex ex' ll cl xc
      lia
    have s := hC.sum
    have : ∑ i ∈ C, (2 + if i = c then 1 else 0) ≤
        ∑ i ∈ C, ((exc G J i).card + if i ∈ leaves G J C then 1 else 0) := by
      refine sum_le_sum fun i hi => ?_
      have pos := card_pos.mpr (all i (hC.sub hi))
      by_cases ic : i = c
      · subst ic
        rw [ite_eq_left rfl]
        lia
      rw [ite_eq_right ic]
      split_ifs with h
      · lia
      · have : (exc G J i).card ≠ 1 := fun e => h (mem_filter.mpr ⟨hi, e⟩)
        lia
    have sub : C ∩ leaves G J C = leaves G J C := inter_eq_right.mpr (filter_subset _ _)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' C c, ite_eq_left cC, sum_ite_mem, sub,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at this
    lia
  exact ⟨all, C, D, hC, hD, dis, three C hC, three D hD⟩

end PathPerfectThreeIsolates
