import Conjectures.PathPerfectTenColors
import Mathlib.Combinatorics.Hall.Basic

/-!
# The forced forest

`results/cameron-clow-path-perfect-cut/OMISSION-FOREST.md`: the forced removal of branches, the
groups it produces, the strict Hall inequality and the two unprotected roots.
-/

namespace PathPerfectThreeIsolates

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ}
variable {J : Finset V}

/-- The unused colors of a coloring of the connectors. -/
def spare (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (σ : V → Fin K) : ℕ :=
  K - (used G J σ).card

/-- The connector `x` is alone in its color class. -/
def Alone (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (σ : V → Fin K) (x : V) : Prop :=
  ∀ s ∈ conn G J, σ s = σ x → s = x

/-- The color `c` may be given to the vertex `v`. -/
def Usable (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (σ : V → Fin K) (c : Fin K)
    (v : V) : Prop :=
  ∀ s ∈ conn G J, σ s = c → ¬G.Adj s v

/-- `n` vertices of the branch of `i` are matched to distinct nonneighbors in `X`. -/
def Match (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (i : V) (X : Finset V)
    (n : ℕ) : Prop :=
  ∃ M ⊆ branch G J i, n ≤ M.card ∧ ∃ r : V → V, Set.InjOn r M ∧ ∀ z ∈ M, r z ∈ X ∧ ¬G.Adj (r z) z

lemma fits_iff_usable (σ : V → Fin K) (i : V) :
    Fits G J σ i ↔ ∃ M ⊆ branch G J i, ∃ f : V → Fin K, Set.InjOn f M ∧
      (∀ z ∈ M, f z ∈ used G J σ ∧ Usable G J σ (f z) z) ∧
      (branch G J i \ M).card ≤ spare G J σ :=
  fits_iff σ i

lemma Match.mono {i : V} {X Y : Finset V} {n m : ℕ} (h : Match G J i X n) (hXY : X ⊆ Y)
    (hmn : m ≤ n) : Match G J i Y m := by
  obtain ⟨M, sub, card, r, inj, hr⟩ := h
  exact ⟨M, sub, hmn.trans card, r, inj, fun z hz => ⟨hXY (hr z hz).1, (hr z hz).2⟩⟩

/-- Representatives are exceptional at the branch. -/
lemma Match.inter_exc {i : V} {X : Finset V} {n : ℕ} (h : Match G J i X n) (hX : X ⊆ conn G J) :
    Match G J i (X ∩ exc G J i) n := by
  obtain ⟨M, sub, card, r, inj, hr⟩ := h
  refine ⟨M, sub, card, r, inj, fun z hz => ⟨mem_inter.mpr ⟨(hr z hz).1, ?_⟩, (hr z hz).2⟩⟩
  exact mem_filter.mpr ⟨hX (hr z hz).1, z, sub hz, (hr z hz).2⟩

lemma Match.erase {i : V} {X : Finset V} {n : ℕ} (h : Match G J i X n) (f : V) :
    Match G J i (X.erase f) (n - 1) := by
  obtain ⟨M, sub, card, r, inj, hr⟩ := h
  have one : (M.filter fun z => r z = f).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    exact inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  refine ⟨M.filter fun z => ¬r z = f, (filter_subset _ _).trans sub, ?_, r,
    inj.mono (by exact_mod_cast filter_subset _ _), fun z hz => ?_⟩
  · have := card_filter_add_card_filter_not (s := M) fun z => r z = f
    lia
  · obtain ⟨zM, ne⟩ := mem_filter.mp hz
    exact ⟨mem_erase.mpr ⟨ne, (hr z zM).1⟩, (hr z zM).2⟩

/-- A matching into singleton classes extends the coloring. -/
lemma fits_of_match {σ : V → Fin K} {i : V} {X : Finset V} {n : ℕ} (h : Match G J i X n)
    (hX : X ⊆ conn G J) (alone : ∀ x ∈ X, Alone G J σ x)
    (card : (branch G J i).card ≤ n + spare G J σ) : Fits G J σ i := by
  obtain ⟨M, sub, le, r, inj, hr⟩ := h
  refine (fits_iff_usable σ i).mpr ⟨M, sub, fun z => σ (r z), fun a ha b hb e => ?_,
    fun z hz => ⟨mem_image_of_mem _ (hX (hr z hz).1), fun s hs e => ?_⟩, ?_⟩
  · exact inj ha hb ((alone _ (hr b hb).1) _ (hX (hr a ha).1) e)
  · rw [alone _ (hr z hz).1 s hs e]
    exact (hr z hz).2
  · rw [card_sdiff_of_subset sub]
    lia

/-- An extension gives a matching, with any representative of each color. -/
lemma match_of_fits {σ : V → Fin K} {i : V} {X : Finset V} (h : Fits G J σ i)
    (rep : ∀ c ∈ used G J σ, ∃ s ∈ X, s ∈ conn G J ∧ σ s = c) :
    Match G J i X ((branch G J i).card - spare G J σ) := by
  classical
  obtain ⟨M, sub, f, inj, hf, few⟩ := (fits_iff_usable σ i).mp h
  have pick : ∀ z, ∃ s, z ∈ M → s ∈ X ∧ s ∈ conn G J ∧ σ s = f z := by
    intro z
    by_cases hz : z ∈ M
    · obtain ⟨s, hs⟩ := rep _ (hf z hz).1
      exact ⟨s, fun _ => hs⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose r hr using pick
  refine ⟨M, sub, ?_, r, fun a ha b hb e => inj ha hb ?_, fun z hz => ⟨(hr z hz).1, ?_⟩⟩
  · have := card_sdiff_add_card_eq_card sub
    lia
  · rw [← (hr a ha).2.2, ← (hr b hb).2.2, e]
  · exact (hf z hz).2 _ (hr z hz).2.1 (hr z hz).2.2

lemma match_conn {σ : V → Fin K} {i : V} (h : Fits G J σ i) :
    Match G J i (conn G J) ((branch G J i).card - spare G J σ) :=
  match_of_fits h fun _ hc => by
    obtain ⟨s, hs, e⟩ := mem_image.mp hc
    exact ⟨s, hs, hs, e⟩

lemma match_avoid {σ : V → Fin K} {i x : V} (h : Fits G J σ i) (hx : ¬Alone G J σ x) :
    Match G J i ((conn G J).erase x) ((branch G J i).card - spare G J σ) := by
  refine match_of_fits h fun c hc => ?_
  obtain ⟨s, hs, e⟩ := mem_image.mp hc
  by_cases sx : s = x
  · simp only [Alone, not_forall] at hx
    obtain ⟨t, ht, et, ne⟩ := hx
    exact ⟨t, mem_erase.mpr ⟨ne, ht⟩, ht, et.trans (sx ▸ e)⟩
  · exact ⟨s, mem_erase.mpr ⟨sx, hs⟩, hs, e⟩

/-- Losing a few colors is harmless when as many become unused. -/
lemma fits_of_keep {σ τ : V → Fin K} {i : V} (h : Fits G J σ i) (bad : Finset (Fin K))
    (keep : ∀ v ∈ branch G J i, ∀ c ∈ used G J σ, c ∉ bad → Usable G J σ c v →
      c ∈ used G J τ ∧ Usable G J τ c v)
    (more : spare G J σ + bad.card ≤ spare G J τ) : Fits G J τ i := by
  obtain ⟨M, sub, f, inj, hf, few⟩ := (fits_iff_usable σ i).mp h
  set N := M.filter fun z => f z ∉ bad with hN
  have NM : N ⊆ M := filter_subset _ _
  refine (fits_iff_usable τ i).mpr ⟨N, NM.trans sub, f, inj.mono (by exact_mod_cast NM),
    fun z hz => ?_, ?_⟩
  · obtain ⟨zM, nb⟩ := mem_filter.mp hz
    exact keep z (sub zM) _ (hf z zM).1 nb (hf z zM).2
  have lost : (M.filter fun z => f z ∈ bad).card ≤ bad.card :=
    card_le_card_of_injOn f (fun z hz => (mem_filter.mp hz).2)
      (inj.mono (by exact_mod_cast filter_subset _ _))
  have split := card_filter_add_card_filter_not (s := M) fun z => f z ∈ bad
  have a := card_sdiff_add_card_eq_card (NM.trans sub)
  have b := card_sdiff_add_card_eq_card sub
  rw [hN] at a ⊢
  lia

/-! ## Forced removals -/

/-- The facts about a bad cut which the removal argument uses. `d` is the common size of the
branches with a single exception. -/
structure Bad (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (K d : ℕ) : Prop where
  free : Free G
  crit : Critical G K
  max : MaxIndep G J
  five : 5 ≤ J.card
  cut : (conn G J).card + 2 ≤ J.card
  size : ∀ l ∈ J, (exc G J l).card = 1 → (branch G J l).card = d
  six : 6 ≤ (leaves G J J).card

lemma exists_bad (hF : Free G) (hG : Critical G K) (hJ : MaxIndep G J) (h5 : 5 ≤ J.card)
    (cut : (conn G J).card + 2 ≤ J.card) : ∃ d, Bad G J K d := by
  obtain ⟨-, C, D, hC, hD, dis, c3, d3⟩ := exists_six_leaves hF hG hJ h5 cut
  have mono : ∀ A ⊆ J, leaves G J A ⊆ leaves G J J := fun A hA => filter_subset_filter _ hA
  have six : 6 ≤ (leaves G J J).card := by
    have := card_le_card (union_subset (mono C hC.sub) (mono D hD.sub))
    rw [card_union_of_disjoint (show Disjoint (leaves G J C) (leaves G J D) from
      dis.mono (filter_subset _ _) (filter_subset _ _))] at this
    lia
  obtain ⟨l, hl⟩ := card_pos.mp (show 0 < (leaves G J J).card by lia)
  obtain ⟨lJ, l1⟩ := mem_filter.mp hl
  obtain ⟨x, ex⟩ := card_eq_one.mp l1
  refine ⟨(branch G J l).card, ⟨hF, hG, hJ, h5, cut, fun m mJ m1 => ?_, six⟩⟩
  obtain ⟨y, ey⟩ := card_eq_one.mp m1
  exact single_card_eq hF hG hJ h5 mJ lJ ey ex

variable {d : ℕ}

/-- No connector is exceptional at three branches. -/
lemma Bad.not_three (B : Bad G J K d) {s a b c : V} (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (sa : s ∈ exc G J a) (sb : s ∈ exc G J b)
    (sc : s ∈ exc G J c) : False := by
  refine not_three_exceptions B.free B.max B.five (mem_filter.mp sa).1 {a, b, c} ?_ ?_ ?_
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [card_eq_three.mpr ⟨a, b, c, ab, ac, bc, rfl⟩]
    lia
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [(mem_filter.mp sa).2, (mem_filter.mp sb).2, (mem_filter.mp sc).2]

/-- A branch with a single exception which avoids a few given vertices. -/
lemma Bad.exists_leaf (B : Bad G J K d) (A X : Finset V) (h : A.card + X.card < 6) :
    ∃ l ∈ J, l ∉ A ∧ ∃ x, exc G J l = {x} ∧ x ∉ X := by
  classical
  by_contra none
  push Not at none
  have key : leaves G J J ⊆ A ∪ (leaves G J J).filter fun l => ∃ x ∈ X, exc G J l = {x} := by
    intro l hl
    obtain ⟨lJ, l1⟩ := mem_filter.mp hl
    by_cases lA : l ∈ A
    · exact mem_union_left _ lA
    obtain ⟨x, ex⟩ := card_eq_one.mp l1
    exact mem_union_right _ (mem_filter.mpr ⟨hl, x, none l lJ lA x ex, ex⟩)
  have le : ((leaves G J J).filter fun l => ∃ x ∈ X, exc G J l = {x}).card ≤ X.card := by
    have pick : ∀ l, ∃ x, (∃ y ∈ X, exc G J l = {y}) → x ∈ X ∧ exc G J l = {x} := by
      intro l
      by_cases h : ∃ y ∈ X, exc G J l = {y}
      · obtain ⟨y, hy⟩ := h
        exact ⟨y, fun _ => hy⟩
      · exact ⟨l, fun h' => absurd h' h⟩
    choose f hf using pick
    refine card_le_card_of_injOn f (fun l hl => (hf l (mem_filter.mp hl).2).1) ?_
    intro a ha b hb e
    obtain ⟨al, a'⟩ := mem_filter.mp ha
    obtain ⟨bl, b'⟩ := mem_filter.mp hb
    exact single_injective B.free B.crit B.max B.five (mem_filter.mp al).1 (mem_filter.mp bl).1
      (hf a a').2 (e ▸ (hf b b').2)
  have := (card_le_card key).trans (card_union_le _ _)
  have := B.six
  lia

/-- A coloring of the connectors which extends to some branch with a single exception leaves at
least `d - 1` colors unused. -/
lemma Bad.le_spare (B : Bad G J K d) {σ : V → Fin K} {l x : V} (lJ : l ∈ J)
    (el : exc G J l = {x}) (h : Fits G J σ l) : d ≤ spare G J σ + 1 := by
  have := B.size l lJ (by rw [el, card_singleton])
  unfold spare
  rcases (fits_single el).mp h with h | ⟨h, -⟩ <;> lia

/-- A private coloring for a branch with a single exception. -/
lemma Bad.leaf_private (B : Bad G J K d) {l x : V} (lJ : l ∈ J) (el : exc G J l = {x}) :
    ∃ σ : V → Fin K, Proper G J σ ∧ spare G J σ + 1 = d ∧ (∀ j ∈ J, j ≠ l → Fits G J σ j) ∧
      ¬Fits G J σ l ∧ ¬Alone G J σ x := by
  obtain ⟨σ, proper, nf, rest⟩ := exists_private B.free B.crit B.max B.five lJ
  have size := B.size l lJ (by rw [el, card_singleton])
  obtain ⟨m, mJ, ml, y, em, -⟩ := B.exists_leaf {l} ∅ (by simp)
  have ge := B.le_spare mJ em (rest m mJ (by simpa using ml))
  have le : spare G J σ < d := by
    by_contra h
    exact nf (fits_of_card_le (show (branch G J l).card ≤ spare G J σ by lia))
  refine ⟨σ, proper, by lia, rest, nf, fun alone => nf ((fits_single el).mpr (Or.inr ⟨?_, alone⟩))⟩
  unfold spare at ge le
  lia

/-- A branch other than one with a single exception has a matching of the required size. -/
lemma Bad.match_all (B : Bad G J K d) {C : V} (CJ : C ∈ J) :
    Match G J C (conn G J) ((branch G J C).card + 1 - d) := by
  obtain ⟨l, lJ, lC, x, el, -⟩ := B.exists_leaf {C} ∅ (by simp)
  obtain ⟨σ, -, sp, rest, -, -⟩ := B.leaf_private lJ el
  refine (match_conn (rest C CJ (Ne.symm (by simpa using lC)))).mono subset_rfl ?_
  lia

/-- Connectors forced to be alone, with the branch that forces each. -/
structure Forest (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (K d : ℕ) (F : Finset V)
    (own : V → V) (rank : V → ℕ) : Prop where
  sub : F ⊆ conn G J
  mem : ∀ x ∈ F, own x ∈ J ∧ x ∈ exc G J (own x)
  inj : Set.InjOn own F
  lt : ∀ x ∈ F, rank x < F.card
  older : ∀ x ∈ F, ∀ y ∈ exc G J (own x), y ≠ x → y ∈ F ∧ rank y < rank x
  forced : ∀ x ∈ F, ∀ σ : V → Fin K, Proper G J σ → spare G J σ + 1 = d → Fits G J σ (own x) →
    Alone G J σ x
  loose : ∀ x ∈ F, ∃ σ : V → Fin K, Proper G J σ ∧ spare G J σ + 1 = d ∧
    (∀ j ∈ J, j ≠ own x → Fits G J σ j) ∧ ¬Alone G J σ x

/-- The branch `C` can be removed: it has a private coloring with `d - 1` unused colors and at
most one unmarked exception. -/
def Removable (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (K d : ℕ) (F : Finset V)
    (C : V) : Prop :=
  (∃ σ : V → Fin K, Proper G J σ ∧ spare G J σ + 1 = d ∧ (∀ j ∈ J, j ≠ C → Fits G J σ j) ∧
    ¬Fits G J σ C) ∧ (exc G J C \ F).card ≤ 1

variable {F : Finset V} {own : V → V} {rank : V → ℕ}

lemma Forest.extend (B : Bad G J K d) (T : Forest G J K d F own rank) {C : V} (CJ : C ∈ J)
    (new : C ∉ F.image own) (rem : Removable G J K d F C) :
    ∃ F' own' rank', Forest G J K d F' own' rank' ∧ F.card < F'.card := by
  classical
  obtain ⟨⟨σ, proper, sp, rest, nf⟩, one⟩ := rem
  have notown : ∀ y ∈ F, own y ≠ C := fun y hy e => new (e ▸ mem_image_of_mem _ hy)
  have alone : ∀ y ∈ F, Alone G J σ y := fun y hy =>
    T.forced y hy σ proper sp (rest _ (T.mem y hy).1 (notown y hy))
  have all := B.match_all CJ
  have card : (branch G J C).card ≤ ((branch G J C).card + 1 - d) + spare G J σ := by lia
  -- the marked connectors do not suffice
  have short : ¬Match G J C F ((branch G J C).card + 1 - d) := fun h =>
    nf (fits_of_match h T.sub alone card)
  have inE := all.inter_exc subset_rfl
  obtain ⟨x, xE, xF⟩ : ∃ x ∈ exc G J C, x ∉ F := by
    by_contra h
    push Not at h
    exact short (inE.mono (fun y hy => h y (mem_inter.mp hy).2) le_rfl)
  have xS : x ∈ conn G J := (mem_filter.mp xE).1
  have only : ∀ y ∈ exc G J C, y ≠ x → y ∈ F := by
    intro y yE ne
    by_contra yF
    exact ne (card_le_one.mp one y (mem_sdiff.mpr ⟨yE, yF⟩) x (mem_sdiff.mpr ⟨xE, xF⟩))
  have forced : ∀ τ : V → Fin K, Proper G J τ → spare G J τ + 1 = d → Fits G J τ C →
      Alone G J τ x := by
    intro τ _ sτ fit
    by_contra h
    refine short ((((match_avoid fit h).inter_exc (erase_subset _ _)).mono (fun y hy => ?_)
      (by lia)))
    obtain ⟨hy, yE⟩ := mem_inter.mp hy
    exact only y yE (mem_erase.mp hy).1
  have loose : ¬Alone G J σ x := by
    intro h
    refine nf (fits_of_match inE inter_subset_left (fun y hy => ?_) card)
    obtain ⟨-, yE⟩ := mem_inter.mp hy
    by_cases yx : y = x
    exacts [yx ▸ h, alone y (only y yE yx)]
  have ne : ∀ y ∈ F, y ≠ x := fun y hy e => xF (e ▸ hy)
  refine ⟨insert x F, Function.update own x C, Function.update rank x F.card, ?_, ?_⟩
  swap
  · rw [card_insert_of_notMem xF]
    lia
  have oF : ∀ y ∈ F, Function.update own x C y = own y := fun y hy =>
    Function.update_of_ne (ne y hy) _ _
  have rF : ∀ y ∈ F, Function.update rank x F.card y = rank y := fun y hy =>
    Function.update_of_ne (ne y hy) _ _
  have ox : Function.update own x C x = C := Function.update_self _ _ _
  have rx : Function.update rank x F.card x = F.card := Function.update_self _ _ _
  have cardF : (insert x F).card = F.card + 1 := card_insert_of_notMem xF
  refine ⟨insert_subset xS T.sub, fun y hy => ?_, fun a ha b hb e => ?_, fun y hy => ?_,
    fun y hy z hz zy => ?_, fun y hy τ pτ sτ fit => ?_, fun y hy => ?_⟩
  · rcases mem_insert.mp hy with h | h
    · rw [h, ox]; exact ⟨CJ, xE⟩
    · rw [oF y h]; exact T.mem y h
  · rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
    · rw [h1, h2]
    · rw [h1, ox, oF b h2] at e
      exact absurd e.symm (notown b h2)
    · rw [h2, ox, oF a h1] at e
      exact absurd e (notown a h1)
    · rw [oF a h1, oF b h2] at e
      exact T.inj h1 h2 e
  · rw [cardF]
    rcases mem_insert.mp hy with h | h
    · rw [h, rx]; lia
    · rw [rF y h]
      have := T.lt y h
      lia
  · rcases mem_insert.mp hy with h | h
    · rw [h, ox] at hz
      rw [h] at zy ⊢
      have zF := only z hz zy
      refine ⟨mem_insert_of_mem zF, ?_⟩
      rw [rx, rF z zF]
      exact T.lt z zF
    · rw [oF y h] at hz
      obtain ⟨zF, lt⟩ := T.older y h z hz zy
      refine ⟨mem_insert_of_mem zF, ?_⟩
      rw [rF y h, rF z zF]
      exact lt
  · rcases mem_insert.mp hy with h | h
    · rw [h, ox] at fit
      rw [h]
      exact forced τ pτ sτ fit
    · rw [oF y h] at fit
      exact T.forced y h τ pτ sτ fit
  · rcases mem_insert.mp hy with h | h
    · rw [h, ox]
      exact ⟨σ, proper, sp, rest, loose⟩
    · rw [oF y h]
      exact T.loose y h

/-- A forest with no further removable branch. -/
lemma Bad.exists_forest (B : Bad G J K d) : ∃ F own rank, Forest G J K d F own rank ∧
    ∀ C ∈ J, C ∉ F.image own → ¬Removable G J K d F C := by
  classical
  let P : ℕ → Prop := fun n => ∃ F own rank, Forest G J K d F own rank ∧ F.card = n
  have P0 : P 0 := ⟨∅, id, fun _ => 0, ⟨empty_subset _, by simp, by simp, by simp, by simp,
    by simp, by simp⟩, rfl⟩
  set N := (conn G J).card with hN
  have big : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le _) P0
  obtain ⟨F, own, rank, T, hF⟩ := big
  refine ⟨F, own, rank, T, fun C CJ new rem => ?_⟩
  obtain ⟨F', own', rank', T', lt⟩ := T.extend B CJ new rem
  have : F'.card ≤ Nat.findGreatest P N :=
    Nat.le_findGreatest (card_le_card T'.sub) ⟨F', own', rank', T', rfl⟩
  lia

/-! ## Groups -/

/-- The branches left after the removals. -/
def roots (J F : Finset V) (own : V → V) : Finset V := J \ F.image own

/-- The destination of the tree containing the marked connector `x`: an unremoved branch, or a
private terminal. -/
noncomputable def dest (G : SimpleGraph V) [DecidableRel G.Adj] (J F : Finset V) (own : V → V)
    (rank : V → ℕ) (x : V) : V ⊕ V :=
  open Classical in
  if h : ∃ z, z ∈ F ∧ z ≠ x ∧ x ∈ exc G J (own z) ∧ rank x < rank z ∧ rank z < F.card then
    dest G J F own rank h.choose
  else if h : ∃ C, C ∈ roots J F own ∧ x ∈ exc G J C then Sum.inl h.choose else Sum.inr x
termination_by F.card - rank x
decreasing_by
  have := h.choose_spec
  lia

/-- A leaf is always removed. -/
lemma Forest.leaf_owned (B : Bad G J K d) (T : Forest G J K d F own rank)
    (stuck : ∀ C ∈ J, C ∉ F.image own → ¬Removable G J K d F C) {l x : V} (lJ : l ∈ J)
    (el : exc G J l = {x}) : ∃ y ∈ F, own y = l ∧ y = x := by
  by_cases h : l ∈ F.image own
  · obtain ⟨y, hy, e⟩ := mem_image.mp h
    have := (T.mem y hy).2
    rw [e, el, mem_singleton] at this
    exact ⟨y, hy, e, this⟩
  refine absurd ?_ (stuck l lJ h)
  obtain ⟨σ, proper, sp, rest, nf, -⟩ := B.leaf_private lJ el
  exact ⟨⟨σ, proper, sp, rest, nf⟩, (card_le_card sdiff_subset).trans (by rw [el, card_singleton])⟩

lemma Forest.dest_older (B : Bad G J K d) (T : Forest G J K d F own rank) {y z : V} (zF : z ∈ F)
    (yE : y ∈ exc G J (own z)) (ne : y ≠ z) : dest G J F own rank y = dest G J F own rank z := by
  obtain ⟨yF, lt⟩ := T.older z zF y yE ne
  have h : ∃ w, w ∈ F ∧ w ≠ y ∧ y ∈ exc G J (own w) ∧ rank y < rank w ∧ rank w < F.card :=
    ⟨z, zF, ne.symm, yE, lt, T.lt z zF⟩
  conv_lhs => rw [dest, dite_eq_left h]
  have s := h.choose_spec
  have : h.choose = z := by
    obtain ⟨wF, wy, yw, -, -⟩ := s
    refine T.inj wF zF (by_contra fun c => ?_)
    have a : own y ≠ own h.choose := fun e => wy (T.inj yF wF e).symm
    have b : own y ≠ own z := fun e => ne (T.inj yF zF e)
    exact B.not_three (T.mem y yF).1 (T.mem _ wF).1 (T.mem z zF).1 a b c (T.mem y yF).2 yw yE
  rw [this]

lemma Forest.dest_root (B : Bad G J K d) (T : Forest G J K d F own rank) {y C : V} (yF : y ∈ F)
    (hC : C ∈ roots J F own) (yE : y ∈ exc G J C) : dest G J F own rank y = Sum.inl C := by
  obtain ⟨CJ, new⟩ := mem_sdiff.mp hC
  have notown : ∀ w ∈ F, own w ≠ C := fun w hw e => new (e ▸ mem_image_of_mem _ hw)
  have np : ¬∃ z, z ∈ F ∧ z ≠ y ∧ y ∈ exc G J (own z) ∧ rank y < rank z ∧ rank z < F.card := by
    rintro ⟨z, zF, zy, yz, -, -⟩
    have a : own y ≠ own z := fun e => zy (T.inj yF zF e).symm
    exact B.not_three (T.mem y yF).1 (T.mem z zF).1 CJ a (notown y yF) (notown z zF)
      (T.mem y yF).2 yz yE
  have h : ∃ D, D ∈ roots J F own ∧ y ∈ exc G J D := ⟨C, hC, yE⟩
  rw [dest, dite_eq_right np, dite_eq_left h]
  obtain ⟨D, E⟩ := h.choose_spec
  obtain ⟨DJ, Dn⟩ := mem_sdiff.mp D
  refine congrArg Sum.inl (by_contra fun c => ?_)
  have Dy : own y ≠ h.choose := fun e => Dn (e ▸ mem_image_of_mem _ yF)
  exact B.not_three (T.mem y yF).1 DJ CJ Dy (notown y yF) c (T.mem y yF).2 E yE

/-- One branch never sees marked connectors of two groups. -/
lemma Forest.dest_eq (B : Bad G J K d) (T : Forest G J K d F own rank) {C y z : V} (CJ : C ∈ J)
    (yF : y ∈ F) (zF : z ∈ F) (yE : y ∈ exc G J C) (zE : z ∈ exc G J C) :
    dest G J F own rank y = dest G J F own rank z := by
  by_cases h : C ∈ F.image own
  · obtain ⟨w, wF, rfl⟩ := mem_image.mp h
    have key : ∀ u ∈ exc G J (own w), dest G J F own rank u = dest G J F own rank w := by
      intro u hu
      by_cases e : u = w
      · rw [e]
      · exact T.dest_older B wF hu e
    rw [key y yE, key z zE]
  · have root : C ∈ roots J F own := mem_sdiff.mpr ⟨CJ, h⟩
    rw [T.dest_root B yF root yE, T.dest_root B zF root zE]

/-! ## Merging -/

/-- Moving `z` into the class of its nonneighbor `y`, both being alone. -/
lemma merge_proper {σ : V → Fin K} (h : Proper G J σ) {y z : V} (yS : y ∈ conn G J)
    (ay : Alone G J σ y) (nadj : ¬G.Adj y z) :
    Proper G J (Function.update σ z (σ y)) := by
  intro a ha b hb ab
  have key : ∀ u ∈ conn G J, G.Adj z u → u ≠ z → σ y ≠ σ u := by
    intro u hu zu _ e
    rw [ay u hu e.symm] at zu
    exact nadj zu.symm
  by_cases az : a = z <;> by_cases bz : b = z
  · exact absurd (az.trans bz.symm) ab.ne
  · subst az
    rw [Function.update_self, Function.update_of_ne bz]
    exact key b hb ab bz
  · subst bz
    rw [Function.update_self, Function.update_of_ne az]
    exact (key a ha ab.symm az).symm
  · rw [Function.update_of_ne az, Function.update_of_ne bz]
    exact h a ha b hb ab

/-- A color class away from the recolored vertices is unchanged. -/
lemma keep_of_ne {σ τ : V → Fin K} (Z : Finset V) (eq : ∀ s ∉ Z, τ s = σ s) {c : Fin K} {v : V}
    (hc : c ∈ used G J σ) (usable : Usable G J σ c v) (ne : ∀ z ∈ Z, σ z ≠ c ∧ τ z ≠ c) :
    c ∈ used G J τ ∧ Usable G J τ c v := by
  constructor
  · obtain ⟨s, hs, e⟩ := mem_image.mp hc
    exact mem_image.mpr ⟨s, hs, (eq s fun h => (ne s h).1 e).trans e⟩
  · intro s hs e
    exact usable s hs ((eq s fun h => (ne s h).2 e).symm.trans e)

/-- The class of a connector which is complete to a branch cannot be used there. -/
lemma not_usable {σ : V → Fin K} {C w v : V} (wS : w ∈ conn G J) (vC : v ∈ branch G J C)
    (h : w ∉ exc G J C) : ¬Usable G J σ (σ w) v :=
  fun u => h (mem_filter.mpr ⟨wS, v, vC, u w wS rfl⟩)

/-- One merge frees a color. -/
lemma merge_card {σ : V → Fin K} {y z : V} (yS : y ∈ conn G J) (zS : z ∈ conn G J) (ne : y ≠ z)
    (az : Alone G J σ z) :
    (used G J (Function.update σ z (σ y))).card + 1 ≤ (used G J σ).card := by
  have yz : σ y ≠ σ z := fun e => ne (az y yS e)
  have sub : used G J (Function.update σ z (σ y)) ⊆ (used G J σ).erase (σ z) := by
    intro c hc
    obtain ⟨s, hs, e⟩ := mem_image.mp hc
    by_cases sz : s = z
    · rw [sz, Function.update_self] at e
      exact mem_erase.mpr ⟨e ▸ yz, e ▸ mem_image_of_mem _ yS⟩
    rw [Function.update_of_ne sz] at e
    exact mem_erase.mpr ⟨fun h => sz (az s hs (e.trans h)), e ▸ mem_image_of_mem _ hs⟩
  have zu : σ z ∈ used G J σ := mem_image_of_mem _ zS
  have := card_le_card sub
  rw [card_erase_of_mem zu] at this
  have := card_pos.mpr ⟨_, zu⟩
  lia

/-- Marked connectors in different groups are adjacent. -/
lemma Forest.adj_of_dest_ne (B : Bad G J K d) (T : Forest G J K d F own rank) {y z : V}
    (yF : y ∈ F) (zF : z ∈ F) (ne : dest G J F own rank y ≠ dest G J F own rank z) :
    G.Adj y z := by
  classical
  by_contra nadj
  have yz : y ≠ z := fun e => ne (by rw [e])
  obtain ⟨l, lJ, -, x, el, xn⟩ := B.exists_leaf ∅ {y, z} (by
    have := card_le_two (a := y) (b := z)
    simp only [card_empty]; lia)
  obtain ⟨σ, proper, sp, rest, -, -⟩ := B.leaf_private lJ el
  have owner : ∀ w ∈ F, w ≠ x → Alone G J σ w := by
    intro w wF wx
    refine T.forced w wF σ proper sp (rest _ (T.mem w wF).1 fun e => wx ?_)
    have := (T.mem w wF).2
    rwa [e, el, mem_singleton] at this
  have ay := owner y yF fun e => xn (by simp [e])
  have az := owner z zF fun e => xn (by simp [e])
  set τ := Function.update σ z (σ y) with hτ
  have fewer := merge_card (T.sub yF) (T.sub zF) yz az
  have more : spare G J σ + 1 ≤ spare G J τ := by
    have : (used G J σ).card ≤ K := (card_le_univ _).trans_eq (Fintype.card_fin K)
    unfold spare
    lia
  have pτ : Proper G J τ := merge_proper proper (T.sub yF) ay nadj
  obtain ⟨C, CJ, nf⟩ := exists_not_fits B.free B.crit B.max B.five pτ
  by_cases Cl : C = l
  · subst Cl
    have size := B.size C CJ (by rw [el, card_singleton])
    exact nf (fits_of_card_le (show (branch G J C).card ≤ spare G J τ by lia))
  refine nf (fits_of_keep (rest C CJ Cl) {if z ∈ exc G J C then σ z else σ y}
    (fun v vC c hc bad usable => ?_) (by rwa [card_singleton]))
  rw [mem_singleton] at bad
  have neither : σ z ≠ c ∧ σ y ≠ c := by
    by_cases h : z ∈ exc G J C
    · rw [ite_eq_left h] at bad
      have yn : y ∉ exc G J C := fun yE => ne (T.dest_eq B CJ yF zF yE h)
      exact ⟨Ne.symm bad, fun e => not_usable (T.sub yF) vC yn (e ▸ usable)⟩
    · rw [ite_eq_right h] at bad
      exact ⟨fun e => not_usable (T.sub zF) vC h (e ▸ usable), Ne.symm bad⟩
  refine keep_of_ne {z} (fun s hs => Function.update_of_ne (mt mem_singleton.mpr hs) _ _) hc usable
    fun w hw => ?_
  rw [mem_singleton] at hw
  rw [hw, hτ, Function.update_self]
  exact neither

/-- At most one group fails to be a clique. -/
lemma Forest.one_nonclique (B : Bad G J K d) (T : Forest G J K d F own rank) {y z y' z' : V}
    (yF : y ∈ F) (zF : z ∈ F) (yF' : y' ∈ F) (zF' : z' ∈ F) (yz : y ≠ z) (yz' : y' ≠ z')
    (same : dest G J F own rank y = dest G J F own rank z)
    (same' : dest G J F own rank y' = dest G J F own rank z')
    (diff : dest G J F own rank y ≠ dest G J F own rank y') (nadj : ¬G.Adj y z)
    (nadj' : ¬G.Adj y' z') : False := by
  classical
  obtain ⟨l, lJ, -, x, el, xn⟩ := B.exists_leaf ∅ {y, z, y', z'} (by
    have := card_le_four (a := y) (b := z) (c := y') (d := z')
    simp only [card_empty]; lia)
  obtain ⟨σ, proper, sp, rest, -, -⟩ := B.leaf_private lJ el
  have owner : ∀ w ∈ F, w ≠ x → Alone G J σ w := by
    intro w wF wx
    refine T.forced w wF σ proper sp (rest _ (T.mem w wF).1 fun e => wx ?_)
    have := (T.mem w wF).2
    rwa [e, el, mem_singleton] at this
  have ay := owner y yF fun e => xn (by simp [e])
  have az := owner z zF fun e => xn (by simp [e])
  have ay' := owner y' yF' fun e => xn (by simp [e])
  have az' := owner z' zF' fun e => xn (by simp [e])
  have y'z : y' ≠ z := fun e => diff (e ▸ same)
  have z'z : z' ≠ z := fun e => diff (same.trans (e ▸ same'.symm))
  have z'y : z' ≠ y := fun e => diff (e ▸ same'.symm)
  set τ := Function.update σ z (σ y) with hτ
  set ρ := Function.update τ z' (τ y') with hρ
  have ty' : τ y' = σ y' := Function.update_of_ne y'z _ _
  have tz' : τ z' = σ z' := Function.update_of_ne z'z _ _
  -- the second pair stays alone after the first merge
  have stays : ∀ u ∈ conn G J, u ≠ z → u ≠ y → Alone G J σ u → Alone G J τ u := by
    intro u _ uz uy au s hs e
    rw [hτ, Function.update_of_ne uz] at e
    by_cases sz : s = z
    · rw [sz, Function.update_self] at e
      exact absurd (au y (T.sub yF) e).symm uy
    · rw [Function.update_of_ne sz] at e
      exact au s hs e
  have ay'τ : Alone G J τ y' := stays y' (T.sub yF') y'z
    (fun e => diff (by rw [e])) ay'
  have az'τ : Alone G J τ z' := stays z' (T.sub zF') z'z z'y az'
  have fewer := merge_card (T.sub yF) (T.sub zF) yz az
  have fewer' := merge_card (T.sub yF') (T.sub zF') yz' az'τ
  have le : (used G J σ).card ≤ K := (card_le_univ _).trans_eq (Fintype.card_fin K)
  have more : spare G J σ + 2 ≤ spare G J ρ := by
    unfold spare
    rw [← hτ] at fewer
    rw [← hρ] at fewer'
    lia
  have pρ : Proper G J ρ :=
    merge_proper (merge_proper proper (T.sub yF) ay nadj) (T.sub yF') ay'τ nadj'
  obtain ⟨C, CJ, nf⟩ := exists_not_fits B.free B.crit B.max B.five pρ
  by_cases Cl : C = l
  · subst Cl
    have size := B.size C CJ (by rw [el, card_singleton])
    exact nf (fits_of_card_le (show (branch G J C).card ≤ spare G J ρ by lia))
  -- the classes a branch may lose come from the one pair it can see
  set P : V → V → Finset (Fin K) := fun a b =>
    if a ∈ exc G J C ∨ b ∈ exc G J C then {σ a, σ b} else ∅ with hP
  have few : (P y z ∪ P y' z').card ≤ 2 := by
    have two : ∀ a b, (P a b).card ≤ 2 := fun a b => by
      simp only [hP]
      split_ifs
      exacts [card_le_two, by simp]
    by_cases h : y ∈ exc G J C ∨ z ∈ exc G J C
    · have : P y' z' = ∅ := by
        refine ite_eq_right fun h' => diff ?_
        have left : ∃ a, a ∈ F ∧ a ∈ exc G J C ∧ dest G J F own rank a =
            dest G J F own rank y := by
          rcases h with h | h
          exacts [⟨y, yF, h, rfl⟩, ⟨z, zF, h, same.symm⟩]
        have right : ∃ a, a ∈ F ∧ a ∈ exc G J C ∧ dest G J F own rank a =
            dest G J F own rank y' := by
          rcases h' with h' | h'
          exacts [⟨y', yF', h', rfl⟩, ⟨z', zF', h', same'.symm⟩]
        obtain ⟨a, aF, aE, ea⟩ := left
        obtain ⟨b, bF, bE, eb⟩ := right
        exact ea.symm.trans ((T.dest_eq B CJ aF bF aE bE).trans eb)
      rw [this, union_empty]
      exact two y z
    · have : P y z = ∅ := ite_eq_right h
      rw [this, empty_union]
      exact two y' z'
  refine nf (fits_of_keep (rest C CJ Cl) (P y z ∪ P y' z') (fun v vC c hc bad usable => ?_)
    ((Nat.add_le_add_left few _).trans more))
  rw [mem_union, not_or] at bad
  have pair : ∀ a b, a ∈ F → b ∈ F → c ∉ P a b → σ a ≠ c ∧ σ b ≠ c := by
    intro a b aF bF nb
    simp only [hP] at nb
    split_ifs at nb with h
    · rw [mem_insert, mem_singleton, not_or] at nb
      exact ⟨Ne.symm nb.1, Ne.symm nb.2⟩
    · rw [not_or] at h
      exact ⟨fun e => not_usable (T.sub aF) vC h.1 (e ▸ usable),
        fun e => not_usable (T.sub bF) vC h.2 (e ▸ usable)⟩
  obtain ⟨n1, n2⟩ := pair y z yF zF bad.1
  obtain ⟨n3, n4⟩ := pair y' z' yF' zF' bad.2
  refine keep_of_ne {z, z'} (fun s hs => ?_) hc usable fun w hw => ?_
  · rw [mem_insert, mem_singleton, not_or] at hs
    rw [hρ, Function.update_of_ne hs.2, hτ, Function.update_of_ne hs.1]
  rcases mem_insert.mp hw with h | h
  · rw [h, hρ, Function.update_of_ne z'z.symm, hτ, Function.update_self]
    exact ⟨n2, n1⟩
  · rw [mem_singleton] at h
    rw [h, hρ, Function.update_self, ty']
    exact ⟨n4, n3⟩

/-! ## Protected roots and the strict Hall inequality -/

/-- A root is protected if the marked connectors meet its demand, or at most one of its
exceptions is unmarked. -/
def Protected (G : SimpleGraph V) [DecidableRel G.Adj] (J F : Finset V) (d : ℕ) (C : V) : Prop :=
  Match G J C F ((branch G J C).card + 1 - d) ∨ (exc G J C \ F).card ≤ 1

/-- A protected root has no private coloring with `d - 1` unused colors. -/
lemma Forest.protected_no_private (T : Forest G J K d F own rank)
    (stuck : ∀ C ∈ J, C ∉ F.image own → ¬Removable G J K d F C) {C : V}
    (hC : C ∈ roots J F own) (prot : Protected G J F d C) {σ : V → Fin K} (proper : Proper G J σ)
    (sp : spare G J σ + 1 = d) (rest : ∀ j ∈ J, j ≠ C → Fits G J σ j) (nf : ¬Fits G J σ C) :
    False := by
  obtain ⟨CJ, new⟩ := mem_sdiff.mp hC
  rcases prot with h | h
  · have alone : ∀ y ∈ F, Alone G J σ y := fun y hy =>
      T.forced y hy σ proper sp (rest _ (T.mem y hy).1 fun e =>
        new (e ▸ mem_image_of_mem _ hy))
    exact nf (fits_of_match h T.sub alone (by lia))
  · exact stuck C CJ new ⟨⟨σ, proper, sp, rest, nf⟩, h⟩

/-- Protected roots and removed branches can spare any one connector. -/
lemma Forest.one_loss (B : Bad G J K d) (T : Forest G J K d F own rank) {C : V} (CJ : C ∈ J)
    (h : C ∈ roots J F own ∧ Protected G J F d C ∨ exc G J C ⊆ F) (f : V) :
    Match G J C (F.erase f) ((branch G J C).card - d) := by
  have all := B.match_all CJ
  have size : (branch G J C).card + 1 - d - 1 = (branch G J C).card - d := by lia
  -- at most one exception is unmarked
  have drop : (exc G J C \ F).card ≤ 1 → ∀ X ⊆ conn G J,
      Match G J C X ((branch G J C).card + 1 - d) → (∀ x ∈ X, x ∈ exc G J C → x ∈ F → x ≠ f) →
      Match G J C (F.erase f) ((branch G J C).card - d) := by
    intro one X XS m avoid
    have m' := m.inter_exc XS
    rcases (exc G J C \ F).eq_empty_or_nonempty with e | ⟨t, ht⟩
    · refine m'.mono (fun x hx => ?_) (by lia)
      obtain ⟨xX, xE⟩ := mem_inter.mp hx
      have xF : x ∈ F := by
        by_contra xF
        exact notMem_empty x (e ▸ mem_sdiff.mpr ⟨xE, xF⟩)
      exact mem_erase.mpr ⟨avoid x xX xE xF, xF⟩
    · refine (m'.erase t).mono (fun x hx => ?_) size.ge
      obtain ⟨xt, hx⟩ := mem_erase.mp hx
      obtain ⟨xX, xE⟩ := mem_inter.mp hx
      have xF : x ∈ F := by
        by_contra xF
        exact xt (card_le_one.mp one x (mem_sdiff.mpr ⟨xE, xF⟩) t ht)
      exact mem_erase.mpr ⟨avoid x xX xE xF, xF⟩
  rcases h with ⟨hC, prot | one⟩ | sub
  · exact (prot.erase f).mono subset_rfl size.ge
  · by_cases hf : f ∈ F ∧ f ∈ exc G J C
    · obtain ⟨fF, fE⟩ := hf
      obtain ⟨σ, -, sp, rest, loose⟩ := T.loose f fF
      have ne : C ≠ own f := fun e => (mem_sdiff.mp hC).2 (e ▸ mem_image_of_mem _ fF)
      have m := match_avoid (rest C CJ ne) loose
      exact drop one _ (erase_subset _ _) (m.mono subset_rfl (by lia))
        fun x hx _ _ => (mem_erase.mp hx).1
    · exact drop one _ subset_rfl all fun x _ xE xF e => hf ⟨e ▸ xF, e ▸ xE⟩
  · refine (((all.inter_exc subset_rfl).mono (Y := F) (fun x hx => sub (mem_inter.mp hx).2)
      le_rfl).erase f).mono subset_rfl size.ge

/-- Such a branch fits when at most one of its marked exceptions shares its color. -/
lemma Forest.fits_one_loss (B : Bad G J K d) (T : Forest G J K d F own rank) {C : V} (CJ : C ∈ J)
    (h : C ∈ roots J F own ∧ Protected G J F d C ∨ exc G J C ⊆ F) {σ : V → Fin K}
    (sp : d ≤ spare G J σ) (f : V)
    (alone : ∀ y ∈ F, y ∈ exc G J C → y ≠ f → Alone G J σ y) : Fits G J σ C := by
  have m := (T.one_loss B CJ h f).inter_exc ((erase_subset _ _).trans T.sub)
  refine fits_of_match m (fun x hx => T.sub (mem_erase.mp (mem_inter.mp hx).1).2)
    (fun x hx => ?_) (by lia)
  obtain ⟨hx, xE⟩ := mem_inter.mp hx
  obtain ⟨ne, xF⟩ := mem_erase.mp hx
  exact alone x xF xE ne

/-- The marked connectors of the group of the root `C` form a clique. -/
def CliqueGroup (G : SimpleGraph V) [DecidableRel G.Adj] (J F : Finset V) (own : V → V)
    (rank : V → ℕ) (C : V) : Prop :=
  ∀ y ∈ F, ∀ z ∈ F, dest G J F own rank y = Sum.inl C → dest G J F own rank z = Sum.inl C →
    y ≠ z → G.Adj y z

/-- The unmarked connectors which miss a marked connector of the group of `C`. -/
def OmitsGroup (G : SimpleGraph V) [DecidableRel G.Adj] (J F : Finset V) (own : V → V)
    (rank : V → ℕ) (C t : V) : Prop :=
  ∃ y ∈ F, dest G J F own rank y = Sum.inl C ∧ ¬G.Adj y t

open Classical in
/-- **Strict Hall inequality.** -/
theorem Forest.strict_hall (B : Bad G J K d) (T : Forest G J K d F own rank)
    (stuck : ∀ C ∈ J, C ∉ F.image own → ¬Removable G J K d F C) (Q : Finset V)
    (hQ : ∀ C ∈ Q, C ∈ roots J F own ∧ Protected G J F d C ∧ CliqueGroup G J F own rank C)
    (A : Finset V) (hAQ : A ⊆ Q) (ne : A.Nonempty) :
    A.card < ((conn G J \ F).filter fun t => ∃ C ∈ A, OmitsGroup G J F own rank C t).card := by
  classical
  set N : Finset V → Finset V := fun A =>
    (conn G J \ F).filter fun t => ∃ C ∈ A, OmitsGroup G J F own rank C t with hN
  change A.card < (N A).card
  by_contra bad
  -- a smallest violating family
  set bads := Q.powerset.filter fun A => A.Nonempty ∧ (N A).card ≤ A.card with hbads
  have mem_bads : ∀ A, A ∈ bads ↔ A ⊆ Q ∧ A.Nonempty ∧ (N A).card ≤ A.card := by
    intro A
    simp only [hbads, mem_filter, mem_powerset]
  obtain ⟨A0, hA0, minimal⟩ := exists_min_image bads card
    ⟨A, (mem_bads A).mpr ⟨hAQ, ne, not_lt.mp bad⟩⟩
  obtain ⟨A0Q, A0ne, A0le⟩ := (mem_bads A0).mp hA0
  have mem_N : ∀ A t, t ∈ N A ↔ t ∈ conn G J \ F ∧ ∃ C ∈ A, OmitsGroup G J F own rank C t := by
    intro A t
    simp only [hN, mem_filter]
  -- a system of distinct neighbors
  have hall : ∃ m : N A0 → V, Function.Injective m ∧
      ∀ t, m t ∈ A0.filter fun C => OmitsGroup G J F own rank C t.1 := by
    refine (all_card_le_biUnion_card_iff_exists_injective _).mp fun Y => ?_
    by_contra short
    rw [not_le] at short
    set Z := Y.biUnion fun t : N A0 => A0.filter fun C => OmitsGroup G J F own rank C t.1 with hZ
    have ZA : Z ⊆ A0 := by
      intro C hC
      obtain ⟨t, -, ht⟩ := mem_biUnion.mp hC
      exact (mem_filter.mp ht).1
    set Y' := Y.image Subtype.val with hY'
    have Y'card : Y'.card = Y.card := card_image_of_injective _ Subtype.val_injective
    have Y'N : Y' ⊆ N A0 := by
      intro t ht
      obtain ⟨u, -, rfl⟩ := mem_image.mp ht
      exact u.2
    have rest : N (A0 \ Z) ⊆ N A0 \ Y' := by
      intro t ht
      obtain ⟨tT, C, hC, o⟩ := (mem_N _ t).mp ht
      obtain ⟨CA, CZ⟩ := mem_sdiff.mp hC
      refine mem_sdiff.mpr ⟨(mem_N _ t).mpr ⟨tT, C, CA, o⟩, fun h => CZ ?_⟩
      obtain ⟨u, uY, e⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨u, uY, mem_filter.mpr ⟨CA, e ▸ o⟩⟩
    have Zne : Z.Nonempty := by
      obtain ⟨u, uY⟩ := card_pos.mp (show 0 < Y.card by lia)
      obtain ⟨-, C, CA, o⟩ := (mem_N _ _).mp u.2
      exact ⟨C, mem_biUnion.mpr ⟨u, uY, mem_filter.mpr ⟨CA, o⟩⟩⟩
    have c1 := card_le_card rest
    rw [card_sdiff_of_subset Y'N] at c1
    have c2 := card_sdiff_add_card_eq_card ZA
    have c3 := card_le_card Y'N
    have c4 := card_pos.mpr Zne
    have smaller : A0 \ Z ∈ bads := by
      refine (mem_bads _).mpr ⟨sdiff_subset.trans A0Q, card_pos.mp (by lia), by lia⟩
    have := minimal _ smaller
    lia
  obtain ⟨m, minj, hm⟩ := hall
  have pick : ∀ t : N A0, ∃ y ∈ F, dest G J F own rank y = Sum.inl (m t) ∧ ¬G.Adj y t.1 :=
    fun t => (mem_filter.mp (hm t)).2
  choose g gF gd gn using pick
  -- the groups of the family
  set Aff := F.filter fun y => ∃ C ∈ A0, dest G J F own rank y = Sum.inl C with hAff
  have mem_Aff : ∀ y, y ∈ Aff ↔ y ∈ F ∧ ∃ C ∈ A0, dest G J F own rank y = Sum.inl C := by
    intro y
    simp only [hAff, mem_filter]
  have complete : ∀ y ∈ Aff, ∀ z ∈ F, y ≠ z → G.Adj y z := by
    intro y hy z zF yz
    obtain ⟨yF, C, CA, e⟩ := (mem_Aff y).mp hy
    by_cases h : dest G J F own rank y = dest G J F own rank z
    · exact (hQ C (A0Q CA)).2.2 y yF z zF e (h.symm.trans e) yz
    · exact T.adj_of_dest_ne B yF zF h
  -- a private coloring of one of its roots has at least `d` unused colors
  obtain ⟨C0, C0A⟩ := A0ne
  have q0 := hQ C0 (A0Q C0A)
  have C0J : C0 ∈ J := (mem_sdiff.mp q0.1).1
  obtain ⟨σ, proper, nf0, rest⟩ :=
    exists_private (K := K) B.free B.crit B.max B.five C0J
  have sp : d ≤ spare G J σ := by
    obtain ⟨l, lJ, lC, x, el, -⟩ := B.exists_leaf {C0} ∅ (by simp)
    have ge := B.le_spare lJ el (rest l lJ (by simpa using lC))
    by_contra h
    exact T.protected_no_private stuck q0.1 q0.2.1 proper (by lia) rest nf0
  -- move each omitting connector next to its assigned marked connector
  set moved := (N A0).filter fun t => ∃ y ∈ Aff, σ y = σ t with hmoved
  set τ : V → Fin K := fun v =>
    if h : v ∈ moved then σ (g ⟨v, (mem_filter.mp h).1⟩) else σ v with hτ
  have τF : ∀ v ∈ F, τ v = σ v := by
    intro v vF
    have : v ∉ moved := fun h => (mem_sdiff.mp ((mem_N _ _).mp (mem_filter.mp h).1).1).2 vF
    simp only [hτ, dite_eq_right this]
  have gAff : ∀ t : N A0, g t ∈ Aff := fun t =>
    (mem_Aff _).mpr ⟨gF t, m t, (mem_filter.mp (hm t)).1, gd t⟩
  -- a member of an affected color class which is not in an affected group lies in `N A0`
  have member : ∀ y ∈ Aff, ∀ s ∈ conn G J, σ s = σ y → s ≠ y → s ∈ moved := by
    intro y hy s sS e sy
    have yF := ((mem_Aff y).mp hy).1
    have nadj : ¬G.Adj y s := fun h => proper y (T.sub yF) s sS h e.symm
    have sF : s ∉ F := fun sF => nadj (complete y hy s sF sy.symm)
    obtain ⟨-, C, CA, d'⟩ := (mem_Aff y).mp hy
    exact mem_filter.mpr ⟨(mem_N _ _).mpr ⟨mem_sdiff.mpr ⟨sS, sF⟩, C, CA, y, yF, d', nadj⟩,
      y, hy, e.symm⟩
  -- the members of an affected class after the move
  have after : ∀ y ∈ Aff, ∀ s ∈ conn G J, τ s = σ y → s = y ∨ ∃ t : N A0, t.1 = s ∧ g t = y := by
    intro y hy s sS e
    by_cases h : s ∈ moved
    · simp only [hτ, dite_eq_left h] at e
      refine Or.inr ⟨⟨s, (mem_filter.mp h).1⟩, rfl, ?_⟩
      set t : N A0 := ⟨s, (mem_filter.mp h).1⟩
      by_contra ne'
      have inm := member y hy (g t) (T.sub (gF t)) e ne'
      exact (mem_sdiff.mp ((mem_N _ _).mp (mem_filter.mp inm).1).1).2 (gF t)
    · simp only [hτ, dite_eq_right h] at e
      exact Or.inl (by_contra fun ne' => h (member y hy s sS e ne'))
  have pτ : Proper G J τ := by
    intro a aS b bS ab e
    by_cases ha : ∃ y ∈ Aff, τ a = σ y
    · obtain ⟨y, hy, ea⟩ := ha
      have yF := ((mem_Aff y).mp hy).1
      have compat : ∀ t : N A0, g t = y → ¬G.Adj y t.1 := fun t h => h ▸ gn t
      rcases after y hy a aS ea with h1 | ⟨t, h1, g1⟩ <;>
        rcases after y hy b bS (e ▸ ea) with h2 | ⟨u, h2, g2⟩
      · exact ab.ne (h1.trans h2.symm)
      · rw [h1, ← h2] at ab
        exact compat u g2 ab
      · rw [h2, ← h1] at ab
        exact compat t g1 ab.symm
      · have : t = u := by
          refine minj (Sum.inl_injective (β := V) ?_)
          rw [← gd t, ← gd u, g1, g2]
        exact ab.ne (h1.symm.trans ((congrArg Subtype.val this).trans h2))
    · have old : ∀ v ∈ conn G J, (¬∃ y ∈ Aff, τ v = σ y) → τ v = σ v := by
        intro v vS h
        by_cases hv : v ∈ moved
        · refine absurd ⟨_, gAff ⟨v, (mem_filter.mp hv).1⟩, ?_⟩ h
          simp only [hτ, dite_eq_left hv]
        · simp only [hτ, dite_eq_right hv]
      have ea := old a aS ha
      have eb := old b bS (e ▸ ha)
      rw [ea, eb] at e
      exact proper a aS b bS ab e
  have sub : used G J τ ⊆ used G J σ := by
    intro c hc
    obtain ⟨s, sS, rfl⟩ := mem_image.mp hc
    by_cases h : s ∈ moved
    · simp only [hτ, dite_eq_left h]
      exact mem_image_of_mem _ (T.sub (gF _))
    · simp only [hτ, dite_eq_right h]
      exact mem_image_of_mem _ sS
  have spτ : d ≤ spare G J τ := by
    have := card_le_card sub
    unfold spare at sp ⊢
    lia
  -- in an affected group only one marked connector keeps company
  have lonely : ∀ t : N A0, ∀ y ∈ Aff, y ≠ g t →
      dest G J F own rank y = dest G J F own rank (g t) → Alone G J τ y := by
    intro t y hy yt same s sS e
    rw [τF y ((mem_Aff y).mp hy).1] at e
    rcases after y hy s sS e with h | ⟨u, -, gu⟩
    · exact h
    have : u = t := by
      refine minj (Sum.inl_injective (β := V) ?_)
      rw [← gd u, ← gd t, gu, same]
    exact absurd (this ▸ gu).symm yt
  obtain ⟨C, CJ, nf⟩ := exists_not_fits B.free B.crit B.max B.five pτ
  by_cases affected : ∃ y ∈ Aff, y ∈ exc G J C
  · obtain ⟨y, hy, yE⟩ := affected
    obtain ⟨yF, D, DA, dy⟩ := (mem_Aff y).mp hy
    have shape : C ∈ roots J F own ∧ Protected G J F d C ∨ exc G J C ⊆ F := by
      by_cases h : C ∈ F.image own
      · obtain ⟨w, wF, rfl⟩ := mem_image.mp h
        refine Or.inr fun u uE => ?_
        by_cases e : u = w
        exacts [e ▸ wF, (T.older w wF u uE e).1]
      · have root : C ∈ roots J F own := mem_sdiff.mpr ⟨CJ, h⟩
        have : D = C := Sum.inl.inj (dy.symm.trans (T.dest_root B yF root yE))
        exact Or.inl ⟨root, (hQ C (A0Q (this ▸ DA))).2.1⟩
    have group : ∀ u ∈ F, u ∈ exc G J C → u ∈ Aff ∧
        dest G J F own rank u = dest G J F own rank y := by
      intro u uF uE
      have := T.dest_eq B CJ uF yF uE yE
      exact ⟨(mem_Aff u).mpr ⟨uF, D, DA, this.trans dy⟩, this⟩
    by_cases h : ∃ t : N A0, dest G J F own rank (g t) = dest G J F own rank y
    · obtain ⟨t, et⟩ := h
      refine nf (T.fits_one_loss B CJ shape spτ (g t) fun u uF uE ne' => ?_)
      obtain ⟨uA, eu⟩ := group u uF uE
      exact lonely t u uA ne' (eu.trans et.symm)
    · refine nf (T.fits_one_loss B CJ shape spτ y fun u uF uE _ => ?_)
      obtain ⟨uA, eu⟩ := group u uF uE
      intro s sS e
      rw [τF u uF] at e
      rcases after u uA s sS e with h1 | ⟨t, -, gt⟩
      · exact h1
      exact absurd ⟨t, gt ▸ eu⟩ h
  · have C0C : C ≠ C0 := by
      rintro rfl
      -- the root of the coloring is affected or fits
      refine nf (T.fits_one_loss B CJ (Or.inl ⟨q0.1, q0.2.1⟩) spτ C fun u uF uE _ => ?_)
      have du := T.dest_root B uF q0.1 uE
      exact absurd ⟨u, (mem_Aff u).mpr ⟨uF, C, C0A, du⟩, uE⟩ affected
    have le : spare G J σ ≤ spare G J τ := by
      have := card_le_card sub
      unfold spare
      lia
    refine nf (fits_of_keep (rest C CJ C0C) ∅ (fun v vC c hc _ usable => ?_) (by simpa))
    have notAff : ∀ y ∈ Aff, σ y ≠ c := fun y hy e =>
      not_usable (T.sub ((mem_Aff y).mp hy).1) vC (fun h => affected ⟨y, hy, h⟩) (e ▸ usable)
    refine keep_of_ne moved (fun s hs => by simp only [hτ, dite_eq_right hs]) hc usable
      fun w hw => ?_
    obtain ⟨y, hy, e⟩ := (mem_filter.mp hw).2
    refine ⟨fun h => notAff y hy (e.trans h), fun h => ?_⟩
    simp only [hτ, dite_eq_left hw] at h
    exact notAff _ (gAff _) h

end PathPerfectThreeIsolates
