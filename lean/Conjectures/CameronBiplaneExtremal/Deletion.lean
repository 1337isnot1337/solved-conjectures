import Conjectures.CameronBiplaneExtremal.Basic
import Mathlib.Data.Finset.Sum

/-!
# Deleting points and Lemma 8

`exists_injective_choice` is a greedy choice of distinct representatives, `lemma8` makes the blocks
of a family pairwise different by adding one point to some of them, `exists_deletion` chooses the
points that are deleted, and `assemble` puts the blocks of the three types together, deletes
points and applies `lemma8`.
-/

namespace CameronBiplaneExtremal

open Finset

/-- If every member of `R` has at least `|R|` options, then different options can be chosen. -/
lemma exists_injective_choice {ι β : Type*} [DecidableEq ι] [DecidableEq β] (R : Finset ι)
    (av : ι → Finset β) [Nonempty β] (h : ∀ i ∈ R, R.card ≤ (av i).card) :
    ∃ T : ι → β, Set.InjOn T R ∧ ∀ i ∈ R, T i ∈ av i := by
  suffices H : ∀ R' ⊆ R, ∃ T : ι → β, Set.InjOn T R' ∧ ∀ i ∈ R', T i ∈ av i from H R Subset.rfl
  intro R'
  induction R' using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  | insert i R' hi ih =>
    intro hR
    obtain ⟨T, hT, hTa⟩ := ih ((subset_insert _ _).trans hR)
    have hlt : (R'.image T).card < (av i).card := by
      refine lt_of_le_of_lt card_image_le (lt_of_lt_of_le ?_ (h i (hR (mem_insert_self _ _))))
      have := card_le_card hR
      rw [card_insert_of_notMem hi] at this
      omega
    obtain ⟨b, hb, hbn⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hne : ∀ j ∈ R', Function.update T i b j = T j := fun j hj =>
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    refine ⟨Function.update T i b, ?_, ?_⟩
    · have hnew : ∀ j ∈ R', Function.update T i b i ≠ Function.update T i b j := by
        intro j hj e
        rw [hne j hj, Function.update_self] at e
        exact hbn (mem_image.2 ⟨j, hj, e.symm⟩)
      intro j hj j' hj' e
      rw [mem_coe, mem_insert] at hj hj'
      rcases hj with rfl | hj <;> rcases hj' with rfl | hj'
      · rfl
      · exact absurd e (hnew _ hj')
      · exact absurd e.symm (hnew _ hj)
      · rw [hne j hj, hne j' hj'] at e
        exact hT hj hj' e
    · intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]; exact hb
      · rw [hne j hj]; exact hTa j hj

/-- **Lemma 8.** A family of blocks in the point set `X` satisfies (a) and (b), and every block that
occurs more than once is a pair of points that lies in exactly `lam` blocks. If `X` is large
compared with the number of repeated blocks, then adding one point to some of the blocks makes them
pairwise different, and (a) and (b) stay true. -/
theorem lemma8 {ι α : Type*} [DecidableEq ι] [DecidableEq α] {X : Finset α} {s : Finset ι}
    {B : ι → Finset α} {lam : ℕ} (hlam : 2 ≤ lam) (hX : ∀ i ∈ s, B i ⊆ X)
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i ∩ B j).card ≤ lam)
    (hb : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → lam ≤ (s.filter fun i => x ∈ B i ∧ y ∈ B i).card)
    (hrep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B i = B j →
      (B i).card = 2 ∧ (s.filter fun k => B i ⊆ B k).card = lam)
    (hR : (s.filter fun i => ∃ j ∈ s, j ≠ i ∧ B j = B i).card + lam + 2 ≤ X.card) :
    ∃ B' : ι → Finset α, (∀ i ∈ s, B i ⊆ B' i ∧ B' i ⊆ X ∧ (B' i).card ≤ (B i).card + 1) ∧
      Set.InjOn B' s ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B' i ∩ B' j).card ≤ lam) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → lam ≤ (s.filter fun i => x ∈ B' i ∧ y ∈ B' i).card := by
  classical
  -- one copy of every block is kept
  let kept : Finset α → ι → Prop := fun β j => j ∈ s ∧ B j = β
  let i₀ : ι → ι := fun i => if h : ∃ j, kept (B i) j then h.choose else i
  have hi₀ : ∀ i ∈ s, i₀ i ∈ s ∧ B (i₀ i) = B i := by
    intro i hi
    have h : ∃ j, kept (B i) j := ⟨i, hi, rfl⟩
    simp only [i₀]
    rw [dite_eq_left h]; exact h.choose_spec
  have hi₀e : ∀ i ∈ s, ∀ j ∈ s, B i = B j → i₀ i = i₀ j := by
    intro i hi j hj h
    have h1 : ∃ k, kept (B j) k := ⟨j, hj, rfl⟩
    simp only [i₀, h]
    rw [dite_eq_left h1, dite_eq_left h1]
  let R : Finset ι := s.filter fun i => i₀ i ≠ i
  have hRs : ∀ i ∈ R, i ∈ s ∧ i₀ i ≠ i := fun i hi =>
    (mem_filter (p := fun i => i₀ i ≠ i)).1 hi
  have hRc : R.card + lam + 2 ≤ X.card := by
    refine le_trans ?_ hR
    have : R ⊆ s.filter fun i => ∃ j ∈ s, j ≠ i ∧ B j = B i := by
      intro i hi
      obtain ⟨h1, h2⟩ := hRs i hi
      exact mem_filter.2 ⟨h1, i₀ i, (hi₀ i h1).1, h2, (hi₀ i h1).2⟩
    have := card_le_card this
    omega
  have hR2 : ∀ i ∈ R, (B i).card = 2 ∧ (s.filter fun k => B i ⊆ B k).card = lam := by
    intro i hi
    obtain ⟨h1, h2⟩ := hRs i hi
    exact hrep i h1 _ (hi₀ i h1).1 h2.symm (hi₀ i h1).2.symm
  let Z₁ : ι → Finset α := fun i => (X \ B i).filter fun z => ∃ k ∈ s, B k = insert z (B i)
  let av : ι → Finset (Finset α) := fun i => ((X \ B i) \ Z₁ i).image fun z => insert z (B i)
  have hins : ∀ i, Set.InjOn (fun z => insert z (B i)) (X \ B i : Finset α) := by
    intro i z hz z' _ h
    simp only at h
    have : z ∈ insert z' (B i) := h ▸ mem_insert_self _ _
    exact (mem_insert.1 this).resolve_right (mem_sdiff.1 hz).2
  have hav : ∀ i ∈ R, R.card ≤ (av i).card := by
    intro i hi
    have h1 : (Z₁ i).card ≤ lam := by
      rw [← (hR2 i hi).2]
      have hk : ∀ z ∈ Z₁ i, ∃ k, k ∈ s ∧ B k = insert z (B i) := fun z hz => (mem_filter.1 hz).2
      have : Nonempty ι := ⟨i⟩
      choose! κ hκ using hk
      refine card_le_card_of_injOn κ ?_ ?_
      · intro z hz
        refine mem_filter.2 ⟨(hκ z hz).1, ?_⟩
        rw [(hκ z hz).2]; exact subset_insert _ _
      · intro z hz z' hz' h
        refine hins i (mem_filter.1 hz).1 (mem_filter.1 hz').1 ?_
        simp only
        rw [← (hκ z hz).2, ← (hκ z' hz').2, h]
    rw [card_image_of_injOn ((hins i).mono (coe_subset.2 sdiff_subset))]
    have h2 := le_card_sdiff (B i) X
    have h3 := le_card_sdiff (Z₁ i) (X \ B i)
    have h4 := (hR2 i hi).1
    omega
  obtain ⟨T, hT, hTa⟩ := exists_injective_choice R av hav
  have hTs : ∀ i ∈ R, B i ⊆ T i ∧ T i ⊆ X ∧ (T i).card = 3 ∧ ∀ k ∈ s, B k ≠ T i := by
    intro i hi
    obtain ⟨z, hz, hzT⟩ := mem_image.1 (hTa i hi)
    obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
    obtain ⟨hzX, hzB⟩ := mem_sdiff.1 hz1
    rw [← hzT]
    refine ⟨subset_insert _ _, insert_subset hzX (hX i (hRs i hi).1), ?_, ?_⟩
    · rw [card_insert_of_notMem hzB, (hR2 i hi).1]
    · intro k hk h
      exact hz2 (mem_filter.2 ⟨hz1, k, hk, h⟩)
  let B' : ι → Finset α := fun i => if i ∈ R then T i else B i
  have hB'R : ∀ i ∈ R, B' i = T i := fun i hi => ite_eq_left hi
  have hB'n : ∀ i, i ∉ R → B' i = B i := fun i hi => ite_eq_right hi
  have hsub : ∀ i ∈ s, B i ⊆ B' i ∧ B' i ⊆ X ∧ (B' i).card ≤ (B i).card + 1 := by
    intro i hi
    by_cases h : i ∈ R
    · rw [hB'R i h]
      exact ⟨(hTs i h).1, (hTs i h).2.1, by rw [(hTs i h).2.2.1, (hR2 i h).1]⟩
    · rw [hB'n i h]; exact ⟨Subset.rfl, hX i hi, Nat.le_succ _⟩
  have hnR : ∀ i ∈ s, i ∉ R → i₀ i = i := fun i hi h => by
    by_contra hne; exact h (mem_filter.2 ⟨hi, hne⟩)
  have hinj : Set.InjOn B' s := by
    intro i hi j hj h
    by_cases h1 : i ∈ R <;> by_cases h2 : j ∈ R
    · rw [hB'R i h1, hB'R j h2] at h; exact hT h1 h2 h
    · rw [hB'R i h1, hB'n j h2] at h; exact absurd h.symm ((hTs i h1).2.2.2 j hj)
    · rw [hB'n i h1, hB'R j h2] at h; exact absurd h ((hTs j h2).2.2.2 i hi)
    · rw [hB'n i h1, hB'n j h2] at h
      rw [← hnR i hi h1, ← hnR j hj h2]; exact hi₀e i hi j hj h
  -- a new block against an old one
  have hnew : ∀ i ∈ R, ∀ j ∈ s, j ∉ R → (T i ∩ B j).card ≤ lam := by
    intro i hi j hj hjR
    obtain ⟨t1, -, t3, t4⟩ := hTs i hi
    by_contra! hlt
    have h3 : (T i ∩ B j).card ≤ 3 := (card_le_card inter_subset_left).trans_eq t3
    have hl2 : lam = 2 := by omega
    have hTB : T i ⊆ B j := by
      have := eq_of_subset_of_card_le (inter_subset_left (s₁ := T i) (s₂ := B j)) (by omega)
      exact inter_eq_left.1 this
    -- the two blocks that contain `B i` are `i` and `i₀ i`
    obtain ⟨his, hine⟩ := hRs i hi
    have hcard := (hR2 i hi).2
    have hsub3 : ({i, i₀ i, j} : Finset ι) ⊆ s.filter fun k => B i ⊆ B k := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact mem_filter.2 ⟨his, Subset.rfl⟩
      · exact mem_filter.2 ⟨(hi₀ i his).1, (hi₀ i his).2.symm.subset⟩
      · exact mem_filter.2 ⟨hj, t1.trans hTB⟩
    have hij : i ≠ j := fun h => hjR (h ▸ hi)
    have hi₀j : i₀ i ≠ j := by
      intro h
      have h5 := card_le_card hTB
      rw [← h, (hi₀ i his).2, (hR2 i hi).1] at h5
      omega
    have := card_le_card hsub3
    rw [card_eq_three.2 ⟨i, i₀ i, j, hine.symm, hij, hi₀j, rfl⟩] at this
    omega
  refine ⟨B', hsub, hinj, ?_, ?_⟩
  · intro i hi j hj hij
    by_cases h1 : i ∈ R <;> by_cases h2 : j ∈ R
    · rw [hB'R i h1, hB'R j h2]
      have hne : T i ≠ T j := fun h => hij (hT h1 h2 h)
      obtain ⟨-, -, t3, -⟩ := hTs i h1
      obtain ⟨-, -, t3', -⟩ := hTs j h2
      by_contra! hlt
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := T i) (s₂ := T j)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := T i) (s₂ := T j)) (by omega)
      exact hne (e1.symm.trans e2)
    · rw [hB'R i h1, hB'n j h2]; exact hnew i h1 j hj h2
    · rw [hB'n i h1, hB'R j h2, inter_comm]; exact hnew j h2 i hi h1
    · rw [hB'n i h1, hB'n j h2]; exact ha i hi j hj hij
  · intro x hx y hy hxy
    refine (hb x hx y hy hxy).trans (card_le_card fun i hi => ?_)
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨h1, (hsub i h1).1 h2, (hsub i h1).1 h3⟩

/-- **The deleted points.** `P` consists of `u` classes with `g` points each. If
`|P| = n + e g + f` with `e + f ≤ u`, then all points of `e` classes and one point
from each of `f` others are deleted. In the set `X` of the remaining `n` points every class is empty
or lacks at most one point, and at most `e + f` classes lack a point. -/
lemma exists_deletion {α Q : Type*} [Nonempty α] [DecidableEq α] [DecidableEq Q]
    {P : Finset α} {c : α → Q} {g u n e f : ℕ}
    (hg : ∀ q ∈ P.image c, (P.filter fun x => c x = q).card = g)
    (hu : (P.image c).card = u) (hn : P.card = n + (e * g + f)) (hef : e + f ≤ u) :
    ∃ X ⊆ P, X.card = n ∧
      (∀ x ∈ X, ((P.filter fun y => c y = c x) \ X).card ≤ 1) ∧
      ((P \ X).image c).card ≤ e + f := by
  classical
  obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq (show e ≤ (P.image c).card by omega)
  obtain ⟨G, hG, hGc⟩ := exists_subset_card_eq (s := P.image c \ E) (n := f) (by
    rw [card_sdiff_of_subset hE]; omega)
  have hGP : G ⊆ P.image c := hG.trans sdiff_subset
  have hr : ∀ q ∈ G, ∃ x, x ∈ P ∧ c x = q := fun q hq => mem_image.1 (hGP hq)
  choose! z hz using hr
  let D : Finset α := (P.filter fun x => c x ∈ E) ∪ G.image z
  have hD : D ⊆ P := by
    refine union_subset (filter_subset _ _) ?_
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
    exact (hz q hq).1
  have hGE : ∀ q ∈ G, q ∉ E := fun q hq => (mem_sdiff.1 (hG hq)).2
  have hDc : D.card = e * g + f := by
    have h1 : (P.filter fun x => c x ∈ E).card = e * g := by
      rw [card_eq_sum_card_fiberwise (f := c) (t := E)
        (fun x hx => mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2), ← hEc,
        ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun q hq => ?_
      rw [← hg q (hE hq), filter_filter]
      congr 1
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hq, h2⟩
    have h2 : (G.image z).card = f := by
      rw [card_image_of_injOn, hGc]
      intro q hq q' hq' h
      rw [← (hz q hq).2, ← (hz q' hq').2, h]
    rw [card_union_of_disjoint, h1, h2]
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hx'
    exact hGE q hq ((hz q hq).2 ▸ (mem_filter.1 hx).2)
  have hPD : P \ (P \ D) = D := Finset.sdiff_sdiff_eq_self hD
  refine ⟨P \ D, sdiff_subset, ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset hD]; omega
  · intro x hx
    obtain ⟨hxP, hxD⟩ := mem_sdiff.1 hx
    have hxE : c x ∉ E := fun h => hxD (mem_union_left _ (mem_filter.2 ⟨hxP, h⟩))
    rw [card_le_one]
    have key : ∀ y ∈ (P.filter fun y => c y = c x) \ (P \ D), c x ∈ G ∧ y = z (c x) := by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hy
      obtain ⟨hyP, hyc⟩ := mem_filter.1 h1
      have hyD : y ∈ D := by
        by_contra h; exact h2 (mem_sdiff.2 ⟨hyP, h⟩)
      rcases mem_union.1 hyD with h | h
      · exact absurd (hyc ▸ (mem_filter.1 h).2) hxE
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 h
        rw [(hz q hq).2] at hyc
        rw [← hyc]; exact ⟨hq, rfl⟩
    intro y hy y' hy'
    rw [(key y hy).2, (key y' hy').2]
  · rw [hPD]
    have : D.image c ⊆ E ∪ G := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
      rcases mem_union.1 hx with h | h
      · exact mem_union_left _ (mem_filter.1 h).2
      · obtain ⟨q', hq', h'⟩ := mem_image.1 h
        rw [← h', (hz q' hq').2]; exact mem_union_right _ hq'
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    rw [hEc, hGc]

/-- **The conclusion of the construction.** Families of blocks of types 1, 2 and 3 on the point set
`P` have the properties from Lemmas 1, 6 and 7. The classes of `c` are the `q`-classes and those of
`ρ` the `r`-classes. After deleting `e g + f` points as in `exists_deletion` and after the changes
of `lemma8`, there is a system of different blocks on `n` points with at most
`|s₁| + |s₂| + |s₃|` blocks. -/
theorem assemble {α Q R ι₁ ι₂ ι₃ : Type*} [Nonempty α] [DecidableEq α] [DecidableEq Q]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    {P : Finset α} {c : α → Q} {ρ : α → R} (hρ : ∀ x y, ρ x = ρ y → c x = c y)
    {lam g u n e f a r : ℕ} (hlam : 2 ≤ lam)
    (hg : ∀ q ∈ P.image c, (P.filter fun x => c x = q).card = g) (hu : (P.image c).card = u)
    (hn : P.card = n + (e * g + f)) (hef : e + f ≤ u)
    -- type 1
    {s₁ : Finset ι₁} {A : ι₁ → Finset α} (AP : ∀ i ∈ s₁, A i ⊆ P) (Aa : ∀ i ∈ s₁, a ≤ (A i).card)
    (Ac : ∀ i ∈ s₁, ∀ x ∈ A i, ∀ y ∈ A i, c x = c y → x = y)
    (AA : ∀ i ∈ s₁, ∀ j ∈ s₁, i ≠ j → (A i ∩ A j).card ≤ lam)
    (Acov : ∀ x ∈ P, ∀ y ∈ P, c x ≠ c y → (s₁.filter fun i => x ∈ A i ∧ y ∈ A i).card = lam)
    -- type 2
    {s₂ : Finset ι₂} {Y : ι₂ → Finset α} (YP : ∀ i ∈ s₂, Y i ⊆ P)
    (Yρ : ∀ i ∈ s₂, ∀ x ∈ Y i, ∀ y ∈ Y i, ρ x = ρ y → x = y)
    (Yr : ∀ i ∈ s₂, ∀ x ∈ Y i, r ≤ ((Y i).filter fun y => c y = c x).card)
    (YY : ∀ i ∈ s₂, ∀ j ∈ s₂, i ≠ j → (Y i ∩ Y j).card ≤ lam)
    (YA : ∀ i ∈ s₂, ∀ j ∈ s₁, (Y i ∩ A j).card ≤ 2)
    (Ycov : ∀ x ∈ P, ∀ y ∈ P, c x = c y → ρ x ≠ ρ y →
      (s₂.filter fun i => x ∈ Y i ∧ y ∈ Y i).card = lam)
    -- type 3
    {s₃ : Finset ι₃} {Z : ι₃ → Finset α}
    (ZZ : ∀ i ∈ s₃, ∀ j ∈ s₃, i ≠ j → (Z i ∩ Z j).card ≤ 2 ∧
      ∀ x ∈ Z i ∩ Z j, ∀ y ∈ Z i ∩ Z j, ρ x = ρ y)
    (ZA : ∀ i ∈ s₃, ∀ j ∈ s₁, (Z i ∩ A j).card ≤ 2)
    (ZY : ∀ i ∈ s₃, ∀ j ∈ s₂, (Z i ∩ Y j).card ≤ 2)
    (Zcov : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ x = ρ y →
      (s₃.filter fun i => x ∈ Z i ∧ y ∈ Z i).card = lam)
    -- sizes
    (ha : lam + (e + f) < a) (hr : lam + 1 < r) (hs : s₃.card + lam + 2 ≤ n) :
    ∃ 𝓑 : Finset (Finset (Fin n)), IsSystem lam 𝓑 ∧ 𝓑.card ≤ s₁.card + (s₂.card + s₃.card) := by
  classical
  obtain ⟨X, hXP, hXn, hX1, hX2⟩ := exists_deletion hg hu hn hef
  let B : ι₁ ⊕ ι₂ ⊕ ι₃ → Finset α := Sum.elim A (Sum.elim Y Z)
  let s : Finset (ι₁ ⊕ ι₂ ⊕ ι₃) := s₁.disjSum (s₂.disjSum s₃)
  have hsc : s.card = s₁.card + (s₂.card + s₃.card) := by simp only [s, card_disjSum]
  have m1 : ∀ i, Sum.inl i ∈ s ↔ i ∈ s₁ := fun i => inl_mem_disjSum
  have m2 : ∀ i, Sum.inr (Sum.inl i) ∈ s ↔ i ∈ s₂ := fun i => by simp [s]
  have m3 : ∀ i, Sum.inr (Sum.inr i) ∈ s ↔ i ∈ s₃ := fun i => by simp [s]
  -- (a) before the deletion
  have hBa : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i ∩ B j).card ≤ lam := by
    rintro (i | i | i) hi (j | j | j) hj hij
    · exact AA i ((m1 i).1 hi) j ((m1 j).1 hj) fun h => hij (by rw [h])
    · rw [inter_comm]; exact (YA j ((m2 j).1 hj) i ((m1 i).1 hi)).trans hlam
    · rw [inter_comm]; exact (ZA j ((m3 j).1 hj) i ((m1 i).1 hi)).trans hlam
    · exact (YA i ((m2 i).1 hi) j ((m1 j).1 hj)).trans hlam
    · exact YY i ((m2 i).1 hi) j ((m2 j).1 hj) fun h => hij (by rw [h])
    · rw [inter_comm]; exact (ZY j ((m3 j).1 hj) i ((m2 i).1 hi)).trans hlam
    · exact (ZA i ((m3 i).1 hi) j ((m1 j).1 hj)).trans hlam
    · exact (ZY i ((m3 i).1 hi) j ((m2 j).1 hj)).trans hlam
    · exact (ZZ i ((m3 i).1 hi) j ((m3 j).1 hj) fun h => hij (by rw [h])).1.trans hlam
  -- counts of blocks through a pair, by type
  have hcount : ∀ x y, (s.filter fun i => x ∈ B i ∧ y ∈ B i).card
      = (s₁.filter fun i => x ∈ A i ∧ y ∈ A i).card
        + ((s₂.filter fun i => x ∈ Y i ∧ y ∈ Y i).card
          + (s₃.filter fun i => x ∈ Z i ∧ y ∈ Z i).card) := by
    intro x y
    rw [← card_disjSum, ← card_disjSum]
    congr 1
    ext i
    rcases i with i | i | i <;> simp [s, B]
  have hBb : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → lam ≤ (s.filter fun i => x ∈ B i ∧ y ∈ B i).card := by
    intro x hx y hy hxy
    rw [hcount]
    by_cases h1 : c x = c y
    · by_cases h2 : ρ x = ρ y
      · have := Zcov x hx y hy hxy h2; omega
      · have := Ycov x hx y hy h1 h2; omega
    · have := Acov x hx y hy h1; omega
  have hBray : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ x = ρ y →
      (s.filter fun i => x ∈ B i ∧ y ∈ B i).card = lam := by
    intro x hx y hy hxy h
    have e1 : (s₁.filter fun i => x ∈ A i ∧ y ∈ A i) = ∅ := filter_eq_empty_iff.2
      fun i hi h' => hxy (Ac i hi x h'.1 y h'.2 (hρ x y h))
    have e2 : (s₂.filter fun i => x ∈ Y i ∧ y ∈ Y i) = ∅ := filter_eq_empty_iff.2
      fun i hi h' => hxy (Yρ i hi x h'.1 y h'.2 h)
    rw [hcount, e1, e2, Zcov x hx y hy hxy h]; simp
  -- after the deletion
  let s' : Finset (ι₁ ⊕ ι₂ ⊕ ι₃) := s.filter fun i => 2 ≤ (B i ∩ X).card
  have hs' : ∀ i ∈ s', i ∈ s ∧ 2 ≤ (B i ∩ X).card := fun i hi => mem_filter.1 hi
  have hpair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      (s'.filter fun i => x ∈ B i ∩ X ∧ y ∈ B i ∩ X) = s.filter fun i => x ∈ B i ∧ y ∈ B i := by
    intro x hx y hy hxy
    ext i
    simp only [s', mem_filter, mem_inter, hx, hy, and_true]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, one_lt_card.2 ⟨x, mem_inter.2 ⟨h2, hx⟩, y, mem_inter.2 ⟨h3, hy⟩, hxy⟩⟩, h2, h3⟩
  -- blocks of types 1 and 2 stay large
  have hbig1 : ∀ i ∈ s₁, lam < (A i ∩ X).card := by
    intro i hi
    have h1 : (A i \ X).card ≤ e + f := by
      refine le_trans ?_ hX2
      refine card_le_card_of_injOn c ?_ ?_
      · intro x hx
        obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem_coe.1 hx)
        exact mem_coe.2 (mem_image_of_mem c (mem_sdiff.2 ⟨AP i hi h1, h2⟩))
      · intro x hx y hy h
        exact Ac i hi x (mem_sdiff.1 (mem_coe.1 hx)).1 y (mem_sdiff.1 (mem_coe.1 hy)).1 h
    have h2 := card_inter_add_card_sdiff (A i) X
    have h3 := Aa i hi
    omega
  have hbig2 : ∀ i ∈ s₂, (Y i ∩ X).Nonempty → lam < (Y i ∩ X).card := by
    rintro i hi ⟨x, hx⟩
    obtain ⟨hxY, hxX⟩ := mem_inter.1 hx
    have h1 := hX1 x hxX
    have h2 := Yr i hi x hxY
    have h3 : (((Y i).filter fun y => c y = c x) \ X).card ≤ 1 := by
      refine (card_le_card ?_).trans h1
      intro y hy
      obtain ⟨h4, h5⟩ := mem_sdiff.1 hy
      obtain ⟨h6, h7⟩ := mem_filter.1 h4
      exact mem_sdiff.2 ⟨mem_filter.2 ⟨YP i hi h6, h7⟩, h5⟩
    have h4 := card_inter_add_card_sdiff ((Y i).filter fun y => c y = c x) X
    have h5 : (((Y i).filter fun y => c y = c x) ∩ X).card ≤ (Y i ∩ X).card :=
      card_le_card (inter_subset_inter_right (filter_subset _ _))
    omega
  -- repeated blocks have type 3
  have htype : ∀ i ∈ s', ∀ j ∈ s', i ≠ j → B i ∩ X = B j ∩ X →
      ∃ i' ∈ s₃, i = Sum.inr (Sum.inr i') := by
    intro i hi j hj hij h
    obtain ⟨his, hi2⟩ := hs' i hi
    obtain ⟨hjs, hj2⟩ := hs' j hj
    have hle : (B i ∩ X).card ≤ lam := by
      refine (card_le_card ?_).trans (hBa i his j hjs hij)
      intro x hx
      exact mem_inter.2 ⟨(mem_inter.1 hx).1, (mem_inter.1 (h ▸ hx)).1⟩
    rcases i with i | i | i
    · exact absurd hle (not_le.2 (hbig1 i ((m1 i).1 his)))
    · refine absurd hle (not_le.2 (hbig2 i ((m2 i).1 his) (card_pos.1 ?_)))
      exact lt_of_lt_of_le (by norm_num) hi2
    · exact ⟨i, (m3 i).1 his, rfl⟩
  obtain ⟨B', h1, h2, h3, h4⟩ := lemma8 (X := X) (s := s') (B := fun i => B i ∩ X) hlam
    (fun i _ => inter_subset_right)
    (fun i hi j hj hij => (card_le_card (inter_subset_inter inter_subset_left
      inter_subset_left)).trans (hBa i (hs' i hi).1 j (hs' j hj).1 hij))
    (fun x hx y hy hxy => by
      rw [hpair x hx y hy hxy]; exact hBb x (hXP hx) y (hXP hy) hxy)
    (fun i hi j hj hij h => by
      obtain ⟨i', hi', rfl⟩ := htype i hi j hj hij h
      obtain ⟨j', hj', rfl⟩ := htype j hj _ hi hij.symm h.symm
      have hsub : Z i' ∩ X ⊆ Z i' ∩ Z j' := fun x hx =>
        mem_inter.2 ⟨(mem_inter.1 hx).1, (mem_inter.1 ((h : Z i' ∩ X = Z j' ∩ X) ▸ hx)).1⟩
      obtain ⟨z1, z2⟩ := ZZ i' hi' j' hj' fun h => hij (by rw [h])
      have hc2 : (Z i' ∩ X).card = 2 :=
        le_antisymm ((card_le_card hsub).trans z1) (hs' _ hi).2
      refine ⟨hc2, ?_⟩
      obtain ⟨x, y, hxy, hxye⟩ := card_eq_two.1 hc2
      have hx : x ∈ Z i' ∩ X := by rw [hxye]; simp
      have hy : y ∈ Z i' ∩ X := by rw [hxye]; simp
      have hxX := (mem_inter.1 hx).2
      have hyX := (mem_inter.1 hy).2
      rw [← hBray x (hXP hxX) y (hXP hyX) hxy (z2 x (hsub hx) y (hsub hy)),
        ← hpair x hxX y hyX hxy]
      congr 1
      refine filter_congr fun k _ => ?_
      change Z i' ∩ X ⊆ B k ∩ X ↔ _
      rw [hxye, insert_subset_iff, singleton_subset_iff])
    (by
      rw [hXn]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _) hs
      refine (card_le_card (t := s₃.image fun i => Sum.inr (Sum.inr i)) ?_).trans card_image_le
      intro i hi
      obtain ⟨hi, j, hj, hji, h⟩ := mem_filter.1 hi
      obtain ⟨i', hi', rfl⟩ := htype i hi j hj hji.symm h.symm
      exact mem_image_of_mem _ hi')
  -- transport to `Fin n`
  let φ : Fin n ≃ X := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXn])).symm
  let ψ : Finset α → Finset (Fin n) := fun S => univ.filter fun t => (φ t : α) ∈ S
  have hψ : ∀ S t, t ∈ ψ S ↔ (φ t : α) ∈ S := fun S t => by simp [ψ]
  have hψ_inter : ∀ S S', (ψ S ∩ ψ S').card ≤ (S ∩ S').card := by
    intro S S'
    refine card_le_card_of_injOn (fun t => (φ t : α)) ?_ ?_
    · intro t ht
      rw [mem_coe, mem_inter, hψ, hψ] at ht
      exact mem_inter.2 ht
    · intro t _ t' _ h; exact φ.injective (Subtype.ext h)
  have hψ_inj : ∀ S ⊆ X, ∀ S' ⊆ X, ψ S = ψ S' → S = S' := by
    have key : ∀ S ⊆ X, ∀ S', ψ S = ψ S' → S ⊆ S' := by
      intro S hS S' h x hx
      have h1 : φ.symm ⟨x, hS hx⟩ ∈ ψ S := (hψ _ _).2 (by simpa using hx)
      rw [h, hψ] at h1
      simpa using h1
    exact fun S hS S' hS' h => Subset.antisymm (key S hS S' h) (key S' hS' S h.symm)
  refine ⟨s'.image fun i => ψ (B' i), ⟨?_, ?_⟩, ?_⟩
  · intro S hS S' hS' hne
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hS
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hS'
    exact (hψ_inter _ _).trans (h3 i hi j hj fun h => hne (by rw [h]))
  · intro t t' htt
    have h5 := h4 (φ t) (φ t).2 (φ t') (φ t').2 fun h => htt (φ.injective (Subtype.ext h))
    refine h5.trans ?_
    refine card_le_card_of_injOn (fun i => ψ (B' i)) ?_ ?_
    · intro i hi
      obtain ⟨h6, h7, h8⟩ := mem_filter.1 (mem_coe.1 hi)
      exact mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem _ h6, (hψ _ _).2 h7, (hψ _ _).2 h8⟩)
    · intro i hi j hj h
      have hi' := (mem_filter.1 (mem_coe.1 hi)).1
      have hj' := (mem_filter.1 (mem_coe.1 hj)).1
      exact h2 hi' hj' (hψ_inj _ (h1 i hi').2.1 _ (h1 j hj').2.1 h)
  · rw [← hsc]
    exact card_image_le.trans (card_filter_le _ _)

end CameronBiplaneExtremal
