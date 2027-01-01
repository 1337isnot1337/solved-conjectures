import Conjectures.MaximalTriangleFreeColourings.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Set.Card

/-!
# Filling one column

The colouring of `results/maximal-triangle-free-colourings/COLUMNS.md` is built column by
column. This file is the step which colours the edges from a new vertex to the countably many
earlier ones.
-/

namespace TriangleFreeColourings

open Set Filter

variable {V : Type}

/-- The vertices joined to `y` by an edge of colour `n`. -/
def nbrs (c : V → V → ℕ) (n : ℕ) (y : V) : Set V := {z | z ≠ y ∧ c z y = n}

/-- Each vertex has at most `k` earlier neighbours of each colour. -/
def ColumnBound [LinearOrder V] (c : V → V → ℕ) (k : ℕ) : Prop :=
  ∀ y n, {z | z < y ∧ c z y = n}.Finite ∧ {z | z < y ∧ c z y = n}.ncard ≤ k

/-- What a column `e` has to satisfy. `D`, `f` and `R` are the request, `A j` and `h j` are
the tests. -/
structure GoodColumn {J : Type} (c : V → V → ℕ) (k : ℕ) (D : Set V) (f : V → ℕ) (R : Set ℕ)
    (A : J → Set V) (h : J → V → ℕ → Bool) (e : V → ℕ) : Prop where
  bound : ∀ n, {y | e y = n}.Finite ∧ {y | e y = n}.ncard ≤ k
  indep : ∀ y z, y ≠ z → e y = n → e z = n → c y z ≠ n
  request : ∀ n ∈ R, ∃ w ∈ D, f w = n ∧ e w = n
  test : ∀ j, ∃ n, ∃ y ∈ A j, ∃ z ∈ A j, e y = n ∧ e z = n ∧ h j y n ≠ h j z n

/-- A partially coloured column: the vertices in `S` have their colour `e`, and the colours in
`P` are used up. -/
structure Partial (c : V → V → ℕ) (k : ℕ) (D : Set V) (f : V → ℕ) (R : Set ℕ) where
  S : Finset V
  P : Finset ℕ
  e : V → ℕ
  used : ∀ y ∈ S, e y ∈ P
  bound : ∀ n, {y | y ∈ S ∧ e y = n}.ncard ≤ k
  indep : ∀ n, ∀ y ∈ S, ∀ z ∈ S, y ≠ z → e y = n → e z = n → c y z ≠ n
  request : ∀ n ∈ P, n ∈ R → ∃ w ∈ D, w ∈ S ∧ f w = n ∧ e w = n

namespace Partial

variable {c : V → V → ℕ} {k : ℕ} {D : Set V} {f : V → ℕ} {R : Set ℕ}

/-- `q` extends `p`. -/
structure Le (p q : Partial c k D f R) : Prop where
  S : p.S ⊆ q.S
  P : p.P ⊆ q.P
  e : ∀ y ∈ p.S, q.e y = p.e y
  old : ∀ y ∈ q.S, q.e y ∈ p.P → y ∈ p.S

theorem Le.refl (p : Partial c k D f R) : Le p p :=
  ⟨Subset.rfl, Subset.rfl, fun _ _ => rfl, fun _ h _ => h⟩

theorem Le.trans {p q r : Partial c k D f R} (h : Le p q) (h' : Le q r) : Le p r where
  S := h.S.trans h'.S
  P := h.P.trans h'.P
  e y hy := (h'.e y (h.S hy)).trans (h.e y hy)
  old y hy hP := by
    have hq : y ∈ q.S := h'.old y hy (h.P hP)
    exact h.old y hq (h'.e y hq ▸ hP)

/-- Give the unused colour `n` to the new vertices `T`. -/
def add [DecidableEq V] (p : Partial c k D f R) (n : ℕ) (hn : n ∉ p.P) (T : Finset V)
    (hT : Disjoint T p.S) (hcard : T.card ≤ k)
    (hind : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → c y z ≠ n)
    (hreq : n ∈ R → ∃ w ∈ D, w ∈ T ∧ f w = n) : Partial c k D f R where
  S := p.S ∪ T
  P := insert n p.P
  e y := if y ∈ T then n else p.e y
  used y hy := by
    rcases Finset.mem_union.1 hy with hy | hy
    · rw [ite_eq_right (Finset.disjoint_right.1 hT hy)]
      exact Finset.mem_insert_of_mem (p.used y hy)
    · rw [ite_eq_left hy]
      exact Finset.mem_insert_self ..
  bound m := by
    by_cases hm : m = n
    · have : {y | y ∈ p.S ∪ T ∧ (if y ∈ T then n else p.e y) = m} ⊆ T := by
        rintro y ⟨hy, he⟩
        by_contra hyT
        rw [ite_eq_right (show y ∉ T from hyT)] at he
        exact hn (hm ▸ he ▸ p.used y ((Finset.mem_union.1 hy).resolve_right hyT))
      exact (ncard_le_ncard this T.finite_toSet).trans ((ncard_coe_finset T).le.trans hcard)
    · have : {y | y ∈ p.S ∪ T ∧ (if y ∈ T then n else p.e y) = m} =
          {y | y ∈ p.S ∧ p.e y = m} := by
        ext y
        by_cases hyT : y ∈ T
        · simp [hyT, Ne.symm hm, Finset.disjoint_left.1 hT hyT]
        · simp [hyT]
      rw [this]
      exact p.bound m
  indep m y hy z hz hyz he he' := by
    by_cases hyT : y ∈ T <;> by_cases hzT : z ∈ T
    · rw [ite_eq_left hyT] at he
      exact he ▸ hind y hyT z hzT hyz
    · rw [ite_eq_left hyT] at he
      rw [ite_eq_right hzT] at he'
      exact absurd (p.used z ((Finset.mem_union.1 hz).resolve_right hzT)) (by rwa [he', ← he])
    · rw [ite_eq_right hyT] at he
      rw [ite_eq_left hzT] at he'
      exact absurd (p.used y ((Finset.mem_union.1 hy).resolve_right hyT)) (by rwa [he, ← he'])
    · rw [ite_eq_right hyT] at he
      rw [ite_eq_right hzT] at he'
      exact p.indep m y ((Finset.mem_union.1 hy).resolve_right hyT) z
        ((Finset.mem_union.1 hz).resolve_right hzT) hyz he he'
  request m hm hmR := by
    rcases Finset.mem_insert.1 hm with rfl | hm
    · obtain ⟨w, hwD, hwT, hfw⟩ := hreq hmR
      exact ⟨w, hwD, Finset.mem_union_right _ hwT, hfw, ite_eq_left hwT⟩
    · obtain ⟨w, hwD, hwS, hfw, hew⟩ := p.request m hm hmR
      exact ⟨w, hwD, Finset.mem_union_left _ hwS, hfw,
        (ite_eq_right (Finset.disjoint_right.1 hT hwS)).trans hew⟩

theorem le_add [DecidableEq V] (p : Partial c k D f R) {n hn T hT hcard hind hreq} :
    Le p (p.add n hn T hT hcard hind hreq) where
  S := Finset.subset_union_left
  P := Finset.subset_insert _ _
  e y hy := ite_eq_right (Finset.disjoint_right.1 hT hy)
  old y hy hP := by
    refine (Finset.mem_union.1 hy).resolve_right fun hyT => hn ?_
    have e : (p.add n hn T hT hcard hind hreq).e y = n := ite_eq_left hyT
    exact e ▸ hP

end Partial

section

variable [LinearOrder V] [Countable V] (c : V → V → ℕ) (hs : ∀ x y, c x y = c y x) {k : ℕ}
  (hk : 2 ≤ k) (hc : ColumnBound c k) (D : Set V) (hD : IsLowerSet D) (f : V → ℕ) (R : Set ℕ)
  (hR : ∀ n ∈ R, {w | w ∈ D ∧ f w = n}.Infinite)
  (hf : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → f x = c x y → f y = c x y → False)
  {J : Type} [Countable J] (hJ : Nonempty J → 3 ≤ k)
  (A : J → Set V) (h : J → V → ℕ → Bool)
  (hA : ∀ j, {n | ∀ b, {y | y ∈ A j ∧ h j y n = b}.Infinite}.Infinite)

include hs hk hc hD hR hf hJ hA

open Classical in
/-- A column satisfying the request and the tests exists. -/
theorem exists_goodColumn : ∃ e : V → ℕ, GoodColumn c k D f R A h e := by
  -- a free ultrafilter on each set `f⁻¹ n` with `n ∈ R`
  have hU : ∀ n ∈ R, ∃ U : Ultrafilter V, {w | w ∈ D ∧ f w = n} ∈ U ∧ (U : Filter V) ≤ cofinite := by
    intro n hn
    have : NeBot (cofinite ⊓ 𝓟 {w | w ∈ D ∧ f w = n}) :=
      (hR n hn).cofinite_inf_principal_neBot
    refine ⟨Ultrafilter.of (cofinite ⊓ 𝓟 {w | w ∈ D ∧ f w = n}), ?_, ?_⟩
    · exact Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
    · exact (Ultrafilter.of_le _).trans inf_le_left
  choose U hUA hUc using hU
  -- the vertices which have many neighbours of colour `n` in `f⁻¹ n`
  let B : ℕ → Set V := fun n => {y | ∃ hn : n ∈ R, nbrs c n y ∈ U n hn}
  have hlater : ∀ n (hn : n ∈ R), ∀ y ∈ B n, {z | y < z ∧ c y z = n} ∈ U n hn := by
    rintro n hn y ⟨_, hy⟩
    have hfin : ({z | z < y ∧ c z y = n} ∪ {y}).Finite := (hc y n).1.union (finite_singleton y)
    filter_upwards [hy, hUc n hn hfin.compl_mem_cofinite] with z hz hz'
    rcases lt_trichotomy z y with hl | he | hl
    exacts [absurd (Or.inl ⟨hl, hz.2⟩) hz', absurd (Or.inr he) hz', ⟨hl, (hs y z).trans hz.2⟩]
  have hBD : ∀ n, B n ⊆ D := by
    intro n y hy
    obtain ⟨hn, -⟩ := id hy
    obtain ⟨z, ⟨hz, -⟩, hzD, -⟩ := Ultrafilter.nonempty_of_mem
      (inter_mem (hlater n hn y hy) (hUA n hn))
    exact hD hz.le hzD
  have hBk : ∀ n (t : Finset V), ↑t ⊆ B n → t.card ≤ k := by
    intro n t ht
    by_contra! hlt
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
    obtain ⟨hn, -⟩ := id (ht hy)
    have hmem : (⋂ y ∈ t, {z | y < z ∧ c y z = n}) ∈ U n hn :=
      (biInter_finset_mem t).2 fun y hy => hlater n hn y (ht hy)
    obtain ⟨z, hz⟩ := Ultrafilter.nonempty_of_mem hmem
    rw [mem_iInter₂] at hz
    have hsub : (t : Set V) ⊆ {y | y < z ∧ c y z = n} := fun y hy => hz y hy
    have := ncard_le_ncard hsub (hc z n).1
    rw [ncard_coe_finset] at this
    exact absurd (this.trans (hc z n).2) (not_le.2 hlt)
  -- the exceptional vertices
  let Z : Set V := {y | ∀ᶠ n in cofinite, y ∈ B n}
  have hZk : ∀ t : Finset V, ↑t ⊆ Z → t.card ≤ k := by
    intro t ht
    have hev : ∀ᶠ n in cofinite, ∀ y ∈ t, y ∈ B n :=
      (eventually_all_finset t).2 fun y hy => ht hy
    obtain ⟨n, hn⟩ := hev.exists
    exact hBk n t hn
  have hZfin : Z.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
    have := hZk t ht
    omega
  have hZD : Z ⊆ D := fun y hy => by
    obtain ⟨n, hn⟩ := Eventually.exists (show ∀ᶠ n in cofinite, y ∈ B n from hy)
    exact hBD n hn
  -- the starting point: exceptional vertices get their value of `f`
  have hmemZ : ∀ y, y ∈ hZfin.toFinset ↔ y ∈ Z := fun y => hZfin.mem_toFinset
  let p₀ : Partial c k D f R :=
    { S := hZfin.toFinset
      P := hZfin.toFinset.image f
      e := f
      used := fun y hy => Finset.mem_image_of_mem _ hy
      bound := fun n => by
        have : {y | y ∈ hZfin.toFinset ∧ f y = n} ⊆
            ↑(hZfin.toFinset.filter fun y => f y = n) := by
          intro y hy
          exact Finset.mem_coe.2 (Finset.mem_filter.2 hy)
        refine (ncard_le_ncard this (Finset.finite_toSet _)).trans ?_
        rw [ncard_coe_finset]
        exact hZk _ fun y hy => (hmemZ y).1 (Finset.mem_filter.1 hy).1
      indep := fun n y hy z hz hyz hey hez hcn =>
        hf y (hZD ((hmemZ y).1 hy)) z (hZD ((hmemZ z).1 hz)) hyz (hey.trans hcn.symm)
          (hez.trans hcn.symm)
      request := fun n hn _ => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hn
        exact ⟨y, hZD ((hmemZ y).1 hy), hy, rfl, rfl⟩ }
  -- one step: give a new colour to `T₀`, adding the witness for the request if needed
  have step : ∀ (p : Partial c k D f R) (n : ℕ), n ∉ p.P → ∀ T₀ : Finset V,
      Disjoint T₀ p.S → (∀ y ∈ T₀, y ∉ B n) → (∀ y ∈ T₀, ∀ z ∈ T₀, y ≠ z → c y z ≠ n) →
      T₀.card + 1 ≤ k → ∃ q, Partial.Le p q ∧ n ∈ q.P ∧ ∀ y ∈ T₀, y ∈ q.S ∧ q.e y = n := by
    intro p n hn T₀ hT₀ hB hind hcard
    have finish : ∀ T : Finset V, T₀ ⊆ T → Disjoint T p.S → T.card ≤ k →
        (∀ y ∈ T, ∀ z ∈ T, y ≠ z → c y z ≠ n) → (n ∈ R → ∃ w ∈ D, w ∈ T ∧ f w = n) →
        ∃ q, Partial.Le p q ∧ n ∈ q.P ∧ ∀ y ∈ T₀, y ∈ q.S ∧ q.e y = n := by
      intro T hsub hdis hc' hi hreq
      refine ⟨p.add n hn T hdis hc' hi hreq, p.le_add, Finset.mem_insert_self .., fun y hy => ?_⟩
      exact ⟨Finset.mem_union_right _ (hsub hy), ite_eq_left (hsub hy)⟩
    by_cases hnR : n ∈ R
    swap
    · exact finish T₀ Subset.rfl hT₀ (by omega) hind fun h => absurd h hnR
    have hmem : ({w | w ∈ D ∧ f w = n} ∩ (↑(p.S ∪ T₀))ᶜ) ∩ (⋂ y ∈ T₀, (nbrs c n y)ᶜ) ∈
        U n hnR := by
      refine inter_mem (inter_mem (hUA n hnR)
        (hUc n hnR (p.S ∪ T₀).finite_toSet.compl_mem_cofinite)) ?_
      refine (biInter_finset_mem T₀).2 fun y hy => ?_
      exact Ultrafilter.compl_mem_iff_notMem.2 fun h => hB y hy ⟨hnR, h⟩
    obtain ⟨w, ⟨⟨hwD, hfw⟩, hwS⟩, hwn⟩ := Ultrafilter.nonempty_of_mem hmem
    rw [mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] at hwS
    rw [mem_iInter₂] at hwn
    have hw : ∀ y ∈ T₀, c w y ≠ n := fun y hy e =>
      hwn y hy ⟨fun h => hwS.2 (h ▸ hy), e⟩
    refine finish (insert w T₀) (Finset.subset_insert _ _)
      (Finset.disjoint_insert_left.2 ⟨hwS.1, hT₀⟩)
      ((Finset.card_insert_le _ _).trans hcard) ?_ fun _ => ⟨w, hwD, Finset.mem_insert_self .., hfw⟩
    intro y hy z hz hyz
    rcases Finset.mem_insert.1 hy with ey | hy' <;> rcases Finset.mem_insert.1 hz with ez | hz'
    · exact absurd (ey.trans ez.symm) hyz
    · rw [ey]; exact hw z hz'
    · rw [ez, hs]; exact hw y hy'
    · exact hind y hy' z hz' hyz
  -- the three kinds of tasks
  have cover : ∀ (p : Partial c k D f R), Partial.Le p₀ p → ∀ y, ∃ q, Partial.Le p q ∧ y ∈ q.S := by
    intro p hp y
    by_cases hy : y ∈ p.S
    · exact ⟨p, .refl p, hy⟩
    have hyZ : y ∉ Z := fun h => hy (hp.S ((hmemZ y).2 h))
    have hfreq : {n | y ∉ B n}.Infinite := frequently_cofinite_iff_infinite.1 (not_eventually.1 hyZ)
    obtain ⟨n, hnB, hnP⟩ := hfreq.exists_notMem_finset p.P
    obtain ⟨q, hq, -, hqT⟩ := step p n hnP {y} (by simpa) (by simpa)
      (fun a ha b hb hab => absurd ((Finset.mem_singleton.1 ha).trans
        (Finset.mem_singleton.1 hb).symm) hab) (by simpa using hk)
    exact ⟨q, hq, (hqT y (Finset.mem_singleton_self y)).1⟩
  have colour : ∀ (p : Partial c k D f R) (n : ℕ), ∃ q, Partial.Le p q ∧ n ∈ q.P := by
    intro p n
    by_cases hn : n ∈ p.P
    · exact ⟨p, .refl p, hn⟩
    obtain ⟨q, hq, hnq, -⟩ := step p n hn ∅ (by simp) (by simp) (by simp)
      (by simp only [Finset.card_empty]; omega)
    exact ⟨q, hq, hnq⟩
  have test : ∀ (p : Partial c k D f R) (j : J), ∃ q, Partial.Le p q ∧
      ∃ n, ∃ y ∈ A j, ∃ z ∈ A j, (y ∈ q.S ∧ q.e y = n) ∧ (z ∈ q.S ∧ q.e z = n) ∧
        h j y n ≠ h j z n := by
    intro p j
    have h3 : 3 ≤ k := hJ ⟨j⟩
    obtain ⟨n, hn, hnP⟩ := (hA j).exists_notMem_finset p.P
    have hBfin : (B n).Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
      have := hBk n t ht
      omega
    have hside : ∀ b, ∃ t : Finset V, t.card = k + 1 ∧
        ∀ y ∈ t, y ∈ A j ∧ h j y n = b ∧ y ∉ p.S ∧ y ∉ B n := by
      intro b
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq
        ((hn b).sdiff (p.S.finite_toSet.union hBfin)) (k + 1)
      refine ⟨t, htc, fun y hy => ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := ht hy
      exact ⟨h1, h2, fun h => h3 (Or.inl h), fun h => h3 (Or.inr h)⟩
    obtain ⟨t₀, ht₀c, ht₀⟩ := hside false
    obtain ⟨t₁, ht₁c, ht₁⟩ := hside true
    obtain ⟨y, hy, z, hz, hyz⟩ : ∃ y ∈ t₀, ∃ z ∈ t₁, c y z ≠ n := by
      by_contra! hall
      have hne : (t₀ ∪ t₁).Nonempty :=
        (Finset.card_pos.1 (by omega : 0 < t₀.card)).mono Finset.subset_union_left
      set w := (t₀ ∪ t₁).max' hne with hw
      have big : ∀ t : Finset V, t.card = k + 1 → t ⊆ t₀ ∪ t₁ → w ∉ t →
          (∀ y ∈ t, c y w = n) → False := by
        intro t htc hsub hwt hcw
        have h1 : (t : Set V) ⊆ {y | y < w ∧ c y w = n} := fun y hy =>
          ⟨lt_of_le_of_ne (Finset.le_max' _ _ (hsub hy)) fun e => hwt (e ▸ hy), hcw y hy⟩
        have := ncard_le_ncard h1 (hc w n).1
        rw [ncard_coe_finset] at this
        have := this.trans (hc w n).2
        omega
      have hdis : ∀ a ∈ t₀, a ∉ t₁ := fun a ha ha' => by
        have := (ht₀ a ha).2.1.symm.trans (ht₁ a ha').2.1
        exact Bool.false_ne_true this
      rcases Finset.mem_union.1 ((t₀ ∪ t₁).max'_mem hne) with hm | hm
      · exact big t₁ ht₁c Finset.subset_union_right (hdis w hm)
          fun y hy => (hs y w).trans (hall w hm y hy)
      · exact big t₀ ht₀c Finset.subset_union_left (fun h => hdis w h hm)
          fun y hy => hall y hy w hm
    obtain ⟨hyA, hyb, hyS, hyB⟩ := ht₀ y hy
    obtain ⟨hzA, hzb, hzS, hzB⟩ := ht₁ z hz
    have hne : y ≠ z := fun e => Bool.false_ne_true (hyb.symm.trans (e ▸ hzb))
    obtain ⟨q, hq, -, hqT⟩ := step p n hnP {y, z}
      (by
        rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
        exact ⟨hyS, hzS⟩)
      (by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        exacts [hyB, Finset.mem_singleton.1 ha ▸ hzB])
      (by
        intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with ea | ha' <;>
          rcases Finset.mem_insert.1 hb with eb | hb'
        · exact absurd (ea.trans eb.symm) hab
        · rw [ea, Finset.mem_singleton.1 hb']; exact hyz
        · rw [eb, Finset.mem_singleton.1 ha', hs]; exact hyz
        · exact absurd ((Finset.mem_singleton.1 ha').trans (Finset.mem_singleton.1 hb').symm) hab)
      ((Nat.succ_le_succ (Finset.card_le_two)).trans h3)
    refine ⟨q, hq, n, y, hyA, z, hzA, hqT y (Finset.mem_insert_self ..),
      hqT z (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)), ?_⟩
    rw [hyb, hzb]
    exact Bool.false_ne_true
  -- carry out all the tasks one after another
  let Goal : (V ⊕ J) ⊕ ℕ → Partial c k D f R → Prop := fun t q =>
    match t with
    | .inl (.inl y) => y ∈ q.S
    | .inl (.inr j) => ∃ n, ∃ y ∈ A j, ∃ z ∈ A j, (y ∈ q.S ∧ q.e y = n) ∧
        (z ∈ q.S ∧ q.e z = n) ∧ h j y n ≠ h j z n
    | .inr n => n ∈ q.P
  have task : ∀ t (p : Partial c k D f R), Partial.Le p₀ p → ∃ q, Partial.Le p q ∧ Goal t q := by
    rintro ((y | j) | n) p hp
    exacts [cover p hp y, test p j, colour p n]
  obtain ⟨sched, hsched⟩ := exists_surjective_nat ((V ⊕ J) ⊕ ℕ)
  have task' : ∀ t (p : {p // Partial.Le p₀ p}), ∃ q : {q // Partial.Le p₀ q},
      Partial.Le p.1 q.1 ∧ Goal t q.1 := by
    intro t p
    obtain ⟨q, hq, hg⟩ := task t p.1 p.2
    exact ⟨⟨q, p.2.trans hq⟩, hq, hg⟩
  choose next hnext hgoal using task'
  let P : ℕ → {p // Partial.Le p₀ p} := fun m =>
    Nat.rec ⟨p₀, .refl p₀⟩ (fun m p => next (sched m) p) m
  have hmono : ∀ m m', m ≤ m' → Partial.Le (P m).1 (P m').1 := by
    intro m m' hm
    induction hm with
    | refl => exact .refl _
    | step _ ih => exact ih.trans (hnext _ _)
  have hcov : ∀ y, ∃ m, y ∈ (P m).1.S := by
    intro y
    obtain ⟨m, hm⟩ := hsched (.inl (.inl y))
    have := hgoal (sched m) (P m)
    rw [hm] at this
    exact ⟨m + 1, by simpa [P, hm] using this⟩
  choose at_ hat using hcov
  let e : V → ℕ := fun y => (P (at_ y)).1.e y
  have hstable : ∀ m y, y ∈ (P m).1.S → e y = (P m).1.e y := by
    intro m y hy
    rcases le_total m (at_ y) with hl | hl
    · exact (hmono _ _ hl).e y hy
    · exact ((hmono _ _ hl).e y (hat y)).symm
  -- a finite set of vertices is coloured at one stage
  have hstage : ∀ t : Finset V, ∀ m₀, ∃ m ≥ m₀, ∀ y ∈ t, y ∈ (P m).1.S := by
    intro t m₀
    refine ⟨max m₀ (t.sup at_), le_max_left _ _, fun y hy => ?_⟩
    exact (hmono _ _ ((Finset.le_sup hy).trans (le_max_right _ _))).S (hat y)
  have hbound : ∀ n (t : Finset V), (∀ y ∈ t, e y = n) → t.card ≤ k := by
    intro n t ht
    obtain ⟨m, -, hm⟩ := hstage t 0
    have hsub : (t : Set V) ⊆ {y | y ∈ (P m).1.S ∧ (P m).1.e y = n} := fun y hy =>
      ⟨hm y hy, (hstable m y (hm y hy)).symm.trans (ht y hy)⟩
    have := ncard_le_ncard hsub ((P m).1.S.finite_toSet.subset fun y hy => hy.1)
    rw [ncard_coe_finset] at this
    exact this.trans ((P m).1.bound n)
  refine ⟨e, fun n => ?_, fun {n} y z hyz hy hz => ?_, fun n hn => ?_, fun j => ?_⟩
  · have hfin : {y | e y = n}.Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
      have := hbound n t fun y hy => ht hy
      omega
    refine ⟨hfin, ?_⟩
    rw [ncard_eq_toFinset_card _ hfin]
    exact hbound n _ fun y hy => hfin.mem_toFinset.1 hy
  · obtain ⟨m, -, hm⟩ := hstage {y, z} 0
    have hym := hm y (Finset.mem_insert_self ..)
    have hzm := hm z (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
    exact (P m).1.indep n y hym z hzm hyz ((hstable m y hym).symm.trans hy)
      ((hstable m z hzm).symm.trans hz)
  · obtain ⟨m, hm⟩ := hsched (.inr n)
    have hg := hgoal (sched m) (P m)
    rw [hm] at hg
    have hP : n ∈ (P (m + 1)).1.P := by simpa [P, hm] using hg
    obtain ⟨w, hwD, hwS, hfw, hew⟩ := (P (m + 1)).1.request n hP hn
    exact ⟨w, hwD, hfw, (hstable (m + 1) w hwS).trans hew⟩
  · obtain ⟨m, hm⟩ := hsched (.inl (.inr j))
    have hg := hgoal (sched m) (P m)
    rw [hm] at hg
    have hg' : Goal (.inl (.inr j)) (P (m + 1)).1 := by simpa [P, hm] using hg
    obtain ⟨n, y, hy, z, hz, ⟨hyS, hye⟩, ⟨hzS, hze⟩, hne⟩ := hg'
    exact ⟨n, y, hy, z, hz, (hstable (m + 1) y hyS).trans hye, (hstable (m + 1) z hzS).trans hze, hne⟩

end

end TriangleFreeColourings
