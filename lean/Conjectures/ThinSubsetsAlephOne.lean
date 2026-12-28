import Conjectures.ThinSubsetsAlephOne.Set
import Conjectures.ThinSubsetsAlephOne.Thin
import Conjectures.ThinSubsetsAlephOne.Words
import Mathlib.Data.Fintype.EquivFin

/-!
# Thin subsets of groups of cardinality `ℵ₁`

This module formalizes `results/thin-subsets-aleph-one/PROOF.md`, a negative answer to Problem 6.10
of T. Banakh and I. Protasov, *Set-Theoretical Problems in Asymptology* (arXiv:2004.01979v5): is
every `n`-thin subset of a group of cardinality `ℵ₁` a union of `n` thin subsets?

* `thin_subsets_aleph_one` is Theorem 1. There is one group `G` of cardinality `ℵ₁` such that for
  every `n ≥ 2` the group `G × ℤ` has an `n`-thin subset that is not a union of `n` thin subsets;
  for `n = 2` the group `G` itself has such a subset, and that subset is a union of three thin
  subsets.
* `banakh_protasov_problem_6_10` is the negative answer for each `n ≥ 2`, for partitions.

The submodules contain the definitions and (1.1) (`Thin`), Lemma 2.1, the HNN extension and (2.2)
(`Group`), the set `T` and Proposition 3.2 (`Set`), and the exact form of (3.1) (`Words`). This
file contains Corollary 3.3, Section 4 and the theorem. The factor `ℤ` is written
`Multiplicative ℤ`, since groups are multiplicative here.
-/

open Set Cardinal

namespace ThinSubsetsAlephOne

/-! ### The sets `T_n` -/

/-- The points of `T` that are replaced by blocks of size `n - 1`: the points `π_ξ(i)` with `i`
odd and the points `y_{ξη}`. -/
def big : Set G := {x | (∃ ξ k, x = io (pw ξ (2 * k + 1))) ∨
  ∃ η ξ, ξ < η ∧ x = b η * io (pw ξ (2 * phi η ξ))}

theorem big_path (ξ : Omega1) (i : ℕ) : io (pw ξ i) ∈ big ↔ ¬ Even i := by
  constructor
  · rintro (⟨ζ, k, h⟩ | ⟨η, ζ, -, h⟩)
    · obtain ⟨-, rfl⟩ := path_inj h
      simp
    · exact (layer_ne_path _ _ _ _ _ h.symm).elim
  · intro h
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp h
    exact .inl ⟨ξ, k, rfl⟩

theorem big_layer {η ξ : Omega1} (h : ξ < η) (i : ℕ) :
    b η * io (pw ξ i) ∈ big ↔ i = 2 * phi η ξ := by
  constructor
  · rintro (⟨ζ, k, h⟩ | ⟨μ, ζ, -, h⟩)
    · exact (layer_ne_path _ _ _ _ _ h).elim
    · obtain ⟨rfl, rfl, rfl⟩ := layer_inj h
      rfl
  · rintro rfl
    exact .inr ⟨η, ξ, h, rfl⟩

theorem near_even {η ξ : Omega1} {i : ℕ} (h : Near η ξ i) : Even i := by
  rcases h.2 with rfl | rfl
  · simp
  · exact ⟨phi η ξ + 1, by ring⟩

/-- The two points of a pair of the list are not both in `big`. -/
theorem Edge.not_big {t x : G} (h : Edge t x) : ¬ (x ∈ big ∧ t * x ∈ big) := by
  cases h with
  | a ξ i =>
    obtain ⟨j, h0, h1, -⟩ := aLetter_step ξ i
    rw [← map_mul, h1, big_path, big_path]; tauto
  | h ξ i hi =>
    obtain ⟨j, -, h0, h1, -⟩ := hLetter_step ξ hi
    rw [← map_mul, h1, big_path, big_path]; tauto
  | b η ξ i h => rw [big_path]; exact fun h' => h'.1 (near_even h)
  | b' η ξ i h => rw [inv_mul_cancel_left, big_path]; exact fun h' => h'.2 (near_even h)
  | s η ξ h => rw [← layer_step h, big_layer h, big_layer h]; omega
  | s' η ξ h => rw [big_layer h]; omega

open Classical in
/-- The size of the block that replaces the point `x`. -/
noncomputable def q (n : ℕ) (x : G) : ℕ := if x ∈ big then n - 1 else 1

theorem q_big {n : ℕ} {x : G} (h : x ∈ big) : q n x = n - 1 := by simp [q, h]
theorem q_small {n : ℕ} {x : G} (h : x ∉ big) : q n x = 1 := by simp [q, h]

theorem q_le {n : ℕ} (hn : 2 ≤ n) (x : G) : q n x ≤ n := by
  unfold q; split_ifs <;> omega

theorem Edge.q_add_le {n : ℕ} (hn : 2 ≤ n) {t x : G} (h : Edge t x) :
    q n x + q n (t * x) ≤ n := by
  have := h.not_big
  unfold q
  split_ifs with h1 h2 h2
  · exact absurd ⟨h1, h2⟩ this
  all_goals omega

/-- The point `(x, m)` of `G × ℤ`. -/
def lev (x : G) (m : ℕ) : G × Multiplicative ℤ := (x, Multiplicative.ofAdd (m : ℤ))

/-- The set `T_n = {(x, m) : x ∈ T, 0 ≤ m < q x}`. -/
def Tn (n : ℕ) : Set (G × Multiplicative ℤ) := {p | ∃ x ∈ T, ∃ m < q n x, p = lev x m}

theorem lev_inj {x y : G} {m l : ℕ} (h : lev x m = lev y l) : x = y ∧ m = l := by
  simpa [lev] using h

theorem lev_mem {n : ℕ} {x : G} {m : ℕ} : lev x m ∈ Tn n ↔ x ∈ T ∧ m < q n x := by
  constructor
  · rintro ⟨y, hy, l, hl, h⟩
    obtain ⟨rfl, rfl⟩ := lev_inj h
    exact ⟨hy, hl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, h1, m, h2, rfl⟩

/-- For `n = 2` the set `T_n` is `T × {0}`. -/
theorem Tn_two : Tn 2 = MonoidHom.inl G (Multiplicative ℤ) '' T := by
  have hq : ∀ x, q 2 x = 1 := fun x => by unfold q; split_ifs <;> rfl
  ext p
  constructor
  · rintro ⟨x, hx, m, hm, rfl⟩
    rw [hq] at hm
    obtain rfl : m = 0 := by omega
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, 0, by simp [hq], rfl⟩

/-- **Corollary 3.3.** The set `T` is 2-thin. -/
theorem T_two_thin : IsNThin 2 T := by
  refine isNThin_two_iff.mpr fun t t' ht ht' hne => ?_
  refine (((nonedge_finite ht).union (nonedge_finite ht')).union (edge_edge_finite hne)).subset ?_
  rintro x ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩
  by_cases h4 : Edge t x
  · by_cases h5 : Edge t' x
    · exact .inr ⟨h4, h5⟩
    · exact .inl (.inr ⟨h1, h3, h5⟩)
  · exact .inl (.inl ⟨h1, h2, h4⟩)

/-- **Lemma 4.1.** The set `T_n` is `n`-thin in `G × ℤ`. -/
theorem Tn_thin {n : ℕ} (hn : 2 ≤ n) : IsNThin n (Tn n) := by
  classical
  intro F
  let F₀ : Finset G := (F.image Prod.fst).filter (· ≠ 1)
  have hF₀ : ∀ g ∈ F, g.1 ≠ 1 → g.1 ∈ F₀ := fun g hg h =>
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hg, h⟩
  have h1 : (⋃ t ∈ F₀, {x | x ∈ T ∧ t * x ∈ T ∧ ¬ Edge t x}).Finite :=
    F₀.finite_toSet.biUnion fun t ht => nonedge_finite (Finset.mem_filter.mp ht).2
  have h2 : (⋃ p ∈ (F₀ ×ˢ F₀).filter fun p : G × G => p.1 ≠ p.2,
      {x | Edge p.1 x ∧ Edge p.2 x}).Finite :=
    (Finset.finite_toSet _).biUnion fun p hp => edge_edge_finite (Finset.mem_filter.mp hp).2
  refine (((h1.union h2).prod (finite_Iio n)).image fun p => lev p.1 p.2).subset ?_
  rintro _ ⟨⟨x, hx, m, hm, rfl⟩, hbad⟩
  refine ⟨(x, m), ⟨?_, hm.trans_le (q_le hn x)⟩, rfl⟩
  by_contra hgood
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, exists_prop, not_and,
    not_not] at hgood
  obtain ⟨hg1, hg2⟩ := hgood
  apply hbad
  have hfib : ∀ y, ((fun l => lev y l) '' (Finset.range (q n y) : Set ℕ)).ncard ≤ q n y :=
    fun y => (ncard_image_le (Finset.finite_toSet _)).trans (by rw [ncard_coe_finset]; simp)
  by_cases h3 : ∃ t ∈ F₀, t * x ∈ T
  · obtain ⟨t, ht, htx⟩ := h3
    have he := hg1 t ht hx htx
    refine le_trans (ncard_le_ncard (t := (fun l => lev x l) '' (Finset.range (q n x) : Set ℕ) ∪
      (fun l => lev (t * x) l) '' (Finset.range (q n (t * x)) : Set ℕ)) ?_
      ((Finset.finite_toSet _).image _ |>.union ((Finset.finite_toSet _).image _))) ?_
    · rintro _ ⟨hor, ⟨y, hy, l, hl, rfl⟩⟩
      have hy2 : y = x ∨ ∃ t' ∈ F₀, y = t' * x := by
        rcases hor with h | ⟨g, hg, h⟩
        · exact .inl (lev_inj h).1
        · have h4 : g.1 * x = y := congrArg Prod.fst h
          by_cases h5 : g.1 = 1
          · exact .inl (by rw [← h4, h5, one_mul])
          · exact .inr ⟨g.1, hF₀ g hg h5, h4.symm⟩
      rcases hy2 with rfl | ⟨t', ht', rfl⟩
      · exact .inl ⟨l, by simpa using hl, rfl⟩
      · right
        by_cases h6 : t = t'
        · subst h6; exact ⟨l, by simpa using hl, rfl⟩
        · exact absurd (hg1 t' ht' hx hy)
            (hg2 (t, t') (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, ht'⟩, h6⟩) he)
    · exact (ncard_union_le _ _).trans ((add_le_add (hfib _) (hfib _)).trans (he.q_add_le hn))
  · refine le_trans (ncard_le_ncard (t := (fun l => lev x l) '' (Finset.range (q n x) : Set ℕ)) ?_
      ((Finset.finite_toSet _).image _)) ((hfib x).trans (q_le hn x))
    rintro _ ⟨hor, ⟨y, hy, l, hl, rfl⟩⟩
    have hy2 : y = x := by
      rcases hor with h | ⟨g, hg, h⟩
      · exact (lev_inj h).1
      · have h4 : g.1 * x = y := congrArg Prod.fst h
        by_contra h5
        refine h3 ⟨g.1, hF₀ g hg ?_, h4 ▸ hy⟩
        intro h6
        exact h5 (by rw [← h4, h6, one_mul])
    subst hy2
    exact ⟨l, by simpa using hl, rfl⟩

/-! ### Colourings of `T_n` -/

section Colouring

variable {n : ℕ} (c : G × Multiplicative ℤ → Fin n)

/-- The set of the colours of the block that replaces `x`. -/
noncomputable def C (x : G) : Finset (Fin n) :=
  (Finset.range (q n x)).image fun m => c (lev x m)

/-- The pair `x`, `t * x` is good: within each of the two blocks the colours are pairwise
different, and the two blocks have no colour in common. -/
def Good (t x : G) : Prop :=
  (C c x).card = q n x ∧ (C c (t * x)).card = q n (t * x) ∧ Disjoint (C c x) (C c (t * x))

/-- The colour classes in `T_n` are thin, in the form given by (1.1). -/
def ThinColouring : Prop := ∀ g : G × Multiplicative ℤ, g ≠ 1 →
  {p | p ∈ Tn n ∧ g * p ∈ Tn n ∧ c (g * p) = c p}.Finite

variable {c}

theorem coll_finite (hc : ThinColouring c) (t : G) (r r' : ℕ) (h : t ≠ 1 ∨ r ≠ r') :
    {x | x ∈ T ∧ t * x ∈ T ∧ r < q n x ∧ r' < q n (t * x) ∧
      c (lev (t * x) r') = c (lev x r)}.Finite := by
  let g : G × Multiplicative ℤ := (t, Multiplicative.ofAdd ((r' : ℤ) - r))
  have hg : g ≠ 1 := by
    intro h1
    have h2 : t = 1 := congrArg Prod.fst h1
    have h3 : (r' : ℤ) - r = 0 := congrArg (fun p => p.2.toAdd) h1
    rcases h with h | h
    · exact h h2
    · omega
  have hmul : ∀ x, g * lev x r = lev (t * x) r' := by
    intro x
    simp only [g, lev, Prod.mk_mul_mk, ← ofAdd_add]
    congr 2
    ring
  refine ((hc g hg).image Prod.fst).subset ?_
  rintro x ⟨h1, h2, h3, h4, h5⟩
  exact ⟨lev x r, ⟨lev_mem.mpr ⟨h1, h3⟩, by rw [hmul]; exact lev_mem.mpr ⟨h2, h4⟩,
    by rw [hmul]; exact h5⟩, rfl⟩

theorem card_finite (hn : 2 ≤ n) (hc : ThinColouring c) :
    {x | x ∈ T ∧ (C c x).card ≠ q n x}.Finite := by
  have h1 : ∀ p : ℕ × ℕ, p.1 ≠ p.2 → _ := fun p hp => coll_finite hc 1 p.1 p.2 (.inr hp)
  refine (((finite_Iio n).prod (finite_Iio n)).subset (sep_subset _ fun p : ℕ × ℕ => p.1 ≠ p.2)
    |>.biUnion fun p hp => h1 p hp.2).subset ?_
  rintro x ⟨h2, h3⟩
  have h4 : ¬ InjOn (fun m => c (lev x m)) (Finset.range (q n x) : Set ℕ) := fun h =>
    h3 (by rw [C, Finset.card_image_of_injOn h, Finset.card_range])
  simp only [InjOn, not_forall] at h4
  obtain ⟨r, hr, r', hr', h5, h6⟩ := h4
  simp only [Finset.coe_range, mem_Iio] at hr hr'
  have hle := q_le hn x
  refine mem_biUnion (x := (r, r')) ⟨⟨hr.trans_le hle, hr'.trans_le hle⟩, h6⟩ ?_
  simp only [mem_ofPred_eq, one_mul]
  exact ⟨h2, h2, hr, hr', h5.symm⟩

theorem good_finite (hn : 2 ≤ n) (hc : ThinColouring c) {t : G} (ht : t ≠ 1) :
    {x | x ∈ T ∧ t * x ∈ T ∧ ¬ Good c t x}.Finite := by
  have h1 := card_finite hn hc
  have h2 : {x | t * x ∈ T ∧ (C c (t * x)).card ≠ q n (t * x)}.Finite :=
    Set.Finite.of_finite_image (h1.subset (by rintro _ ⟨x, h, rfl⟩; exact h))
      (mul_right_injective t).injOn
  have h3 := ((finite_Iio n).prod (finite_Iio n)).biUnion
    fun (p : ℕ × ℕ) _ => coll_finite hc t p.1 p.2 (.inl ht)
  refine ((h1.union h2).union h3).subset ?_
  rintro x ⟨h4, h5, h6⟩
  by_cases h7 : (C c x).card = q n x
  · by_cases h8 : (C c (t * x)).card = q n (t * x)
    · right
      have h9 : ¬ Disjoint (C c x) (C c (t * x)) := fun h => h6 ⟨h7, h8, h⟩
      rw [Finset.not_disjoint_iff] at h9
      obtain ⟨i, hi, hi'⟩ := h9
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨r', hr', h10⟩ := Finset.mem_image.mp hi'
      rw [Finset.mem_range] at hr hr'
      exact mem_biUnion (x := (r, r')) ⟨hr.trans_le (q_le hn _), hr'.trans_le (q_le hn _)⟩
        ⟨h4, h5, hr, hr', h10⟩
    · exact .inl (.inr ⟨h5, h8⟩)
  · exact .inl (.inl ⟨h4, h7⟩)

theorem Good.compl {t x : G} (h : Good c t x) (hq : q n x + q n (t * x) = n) :
    C c (t * x) = (C c x)ᶜ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    exact Finset.mem_compl.mpr fun h => Finset.disjoint_left.mp h3 h hi
  · rw [Finset.card_compl, Fintype.card_fin, h1, h2]; omega

/-- **Step 1** of the proof of Proposition 4.2: there are `N` and uncountably many `ξ` such that
`C(π_ξ(2k)) = C(π_ξ(2k+2))` for all `k ≥ N`. -/
theorem step_one (hn : 2 ≤ n) (hc : ThinColouring c) : ∃ N, ¬ {ξ | ∀ k ≥ N,
    C c (io (pw ξ (2 * k))) = C c (io (pw ξ (2 * k + 2)))}.Countable := by
  have hU : (⋃ k, {ξ | ¬ Good c (io (fh k)) (io (pw ξ (2 * k + 1)))}).Countable := by
    refine countable_iUnion fun k => Set.Finite.countable ?_
    refine Set.Finite.of_finite_image ((good_finite hn hc (io_of_ne_one (.h k))).subset ?_)
      (f := fun ξ => io (pw ξ (2 * k + 1))) fun ξ _ ζ _ h => (path_inj h).1
    rintro _ ⟨ξ, h, rfl⟩
    exact ⟨path_mem .., by rw [← map_mul, ← pw_even]; exact path_mem .., h⟩
  by_contra! hcon
  have hall : (univ : Set Omega1).Countable := by
    refine (hU.union (countable_iUnion hcon)).mono fun ξ _ => ?_
    by_cases hξ : ξ ∈ ⋃ k, {ξ | ¬ Good c (io (fh k)) (io (pw ξ (2 * k + 1)))}
    · exact .inl hξ
    right
    have hbad : {k | ¬ Good c (io (fa ξ)) (io (pw ξ (2 * k)))}.Finite := by
      refine Set.Finite.of_finite_image ((good_finite hn hc (io_of_ne_one (.a ξ))).subset ?_)
        (f := fun k => io (pw ξ (2 * k))) fun k _ l _ h => by have := (path_inj h).2; omega
      rintro _ ⟨k, h, rfl⟩
      exact ⟨path_mem .., by rw [← map_mul, ← pw_odd]; exact path_mem .., h⟩
    obtain ⟨N, hN⟩ := hbad.bddAbove
    refine mem_iUnion.mpr ⟨N + 1, fun k hk => ?_⟩
    have h1 : Good c (io (fa ξ)) (io (pw ξ (2 * k))) := by
      by_contra h
      have := hN h
      omega
    have h2 : Good c (io (fh k)) (io (pw ξ (2 * k + 1))) := by
      by_contra h
      exact hξ (mem_iUnion.mpr ⟨k, h⟩)
    have q1 : q n (io (pw ξ (2 * k))) = 1 := q_small (by simp [big_path])
    have q2 : q n (io (pw ξ (2 * k + 1))) = n - 1 := q_big (by simp [big_path])
    have q3 : q n (io (pw ξ (2 * k + 2))) = 1 :=
      q_small (by simp [big_path, show 2 * k + 2 = 2 * (k + 1) by ring])
    have h3 := h1.compl (by rw [← map_mul, ← pw_odd, q1, q2]; omega)
    have h4 := h2.compl (by rw [← map_mul, ← pw_even, q3, q2]; omega)
    rw [← map_mul, ← pw_odd] at h3
    rw [← map_mul, ← pw_even] at h4
    rw [h4, h3, compl_compl]
  have := (Set.countable_univ_iff.mp hall)
  rw [← mk_le_aleph0_iff, mk_omega1] at this
  exact aleph0_lt_aleph_one.not_ge this

/-- **Proposition 4.2** for colourings. -/
theorem no_thinColouring (hn : 2 ≤ n) : ¬ ThinColouring c := by
  intro hc
  obtain ⟨N, hS⟩ := step_one hn hc
  generalize hSdef : {ξ | ∀ k ≥ N, C c (io (pw ξ (2 * k))) = C c (io (pw ξ (2 * k + 2)))} = S at hS
  have hSinf : S.Infinite := fun h => hS h.countable
  let e := hSinf.natEmbedding
  -- the stable letters for which a pair `y`, `z` is not good, or that are not above all `e j`
  have hU : (⋃ k, {η | ∃ ξ, ξ < η ∧ phi η ξ = k ∧
      ¬ Good c (io (fs k)) (b η * io (pw ξ (2 * phi η ξ)))}).Countable := by
    refine countable_iUnion fun k => Set.Finite.countable ?_
    have : {p : Omega1 × Omega1 | p.2 < p.1 ∧ phi p.1 p.2 = k ∧
        ¬ Good c (io (fs k)) (b p.1 * io (pw p.2 (2 * phi p.1 p.2)))}.Finite := by
      refine Set.Finite.of_finite_image ((good_finite hn hc (io_of_ne_one (.s k))).subset ?_)
        (f := fun p => b p.1 * io (pw p.2 (2 * phi p.1 p.2)))
        fun p _ p' _ h => Prod.ext (layer_inj h).1 (layer_inj h).2.1
      rintro _ ⟨⟨η, ξ⟩, ⟨h, rfl, h2⟩, rfl⟩
      exact ⟨layer_mem ⟨h, .inl rfl⟩,
        by rw [← layer_step h]; exact layer_mem ⟨h, .inr rfl⟩, h2⟩
    refine (this.image Prod.fst).subset ?_
    rintro η ⟨ξ, h⟩
    exact ⟨(η, ξ), h, rfl⟩
  have hV : (⋃ j, Iic (e j : Omega1)).Countable := by
    refine countable_iUnion fun j => ?_
    rw [← Iio_insert]
    exact (countable_Iio _).insert _
  obtain ⟨η, hη⟩ : ∃ η, η ∉ (⋃ k, {η | ∃ ξ, ξ < η ∧ phi η ξ = k ∧
      ¬ Good c (io (fs k)) (b η * io (pw ξ (2 * phi η ξ)))}) ∪ ⋃ j, Iic (e j : Omega1) := by
    by_contra! h
    have := Set.countable_univ_iff.mp ((hU.union hV).mono fun η _ => h η)
    rw [← mk_le_aleph0_iff, mk_omega1] at this
    exact aleph0_lt_aleph_one.not_ge this
  simp only [mem_union, mem_iUnion, mem_Iic, not_or, not_exists, not_le, mem_ofPred_eq, not_and,
    not_not] at hη
  obtain ⟨hη1, hη2⟩ := hη
  have hinf : (S ∩ Iio η).Infinite := by
    refine (infinite_range_of_injective (Subtype.val_injective.comp e.injective)).mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨(e j).2, hη2 j⟩
  have hb1 : {ξ | ξ < η ∧ ¬ Good c (b η) (io (pw ξ (2 * phi η ξ)))}.Finite := by
    refine Set.Finite.of_finite_image ((good_finite hn hc (b_ne_one η)).subset ?_)
      (f := fun ξ => io (pw ξ (2 * phi η ξ))) fun ξ _ ζ _ h => (path_inj h).1
    rintro _ ⟨ξ, ⟨h, h2⟩, rfl⟩
    exact ⟨path_mem .., layer_mem ⟨h, .inl rfl⟩, h2⟩
  have hb2 : {ξ | ξ < η ∧ ¬ Good c (b η) (io (pw ξ (2 * phi η ξ + 2)))}.Finite := by
    refine Set.Finite.of_finite_image ((good_finite hn hc (b_ne_one η)).subset ?_)
      (f := fun ξ => io (pw ξ (2 * phi η ξ + 2))) fun ξ _ ζ _ h => (path_inj h).1
    rintro _ ⟨ξ, ⟨h, h2⟩, rfl⟩
    exact ⟨path_mem .., layer_mem ⟨h, .inr rfl⟩, h2⟩
  obtain ⟨ξ, ⟨hξS, hξη⟩, hξ⟩ :=
    (hinf.sdiff ((hb1.union hb2).union (phi_le_finite η N))).nonempty
  rw [mem_Iio] at hξη
  simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not, not_le] at hξ
  obtain ⟨⟨hu, hv⟩, hN⟩ := hξ
  replace hu := hu hξη
  replace hv := hv hξη
  have hy := hη1 _ ξ hξη rfl
  have huv : C c (io (pw ξ (2 * phi η ξ))) = C c (io (pw ξ (2 * phi η ξ + 2))) := by
    rw [← hSdef] at hξS
    exact hξS _ (hN hξη).le
  have q1 : q n (io (pw ξ (2 * phi η ξ))) = 1 := q_small (by simp [big_path])
  have q2 : q n (b η * io (pw ξ (2 * phi η ξ))) = n - 1 := q_big (by simp [big_layer hξη])
  have q3 : q n (b η * io (pw ξ (2 * phi η ξ + 2))) = 1 := q_small (by simp [big_layer hξη])
  have h1 := hu.compl (by rw [q1, q2]; omega)
  have h2 := hy.compl (by rw [← layer_step hξη, q2, q3]; omega)
  rw [← layer_step hξη, h1, compl_compl, huv] at h2
  have h3 := hv.2.2
  rw [h2, disjoint_self, Finset.bot_eq_empty, ← huv] at h3
  have h4 := hu.1
  rw [h3, q1] at h4
  simp at h4

end Colouring

/-- **Proposition 4.2.** The set `T_n` is not a union of `n` thin subsets. -/
theorem Tn_not_union {n : ℕ} (hn : 2 ≤ n) : ¬ IsUnionOfThin n (Tn n) := by
  rintro ⟨P, hP, hT⟩
  have h1 : ∀ p, ∃ i : Fin n, p ∈ Tn n → p ∈ P i := by
    intro p
    by_cases hp : p ∈ Tn n
    · rw [hT] at hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h hp⟩
  choose c hc using h1
  refine no_thinColouring (c := c) hn fun g hg => ?_
  refine (finite_iUnion fun i => isNThin_one_iff.mp (hP i) g hg).subset ?_
  rintro p ⟨h1, h2, h3⟩
  exact mem_iUnion.mpr ⟨c p, hc p h1, h3 ▸ hc _ h2⟩

theorem T_not_union : ¬ IsUnionOfThin 2 T := by
  intro h
  apply Tn_not_union le_rfl
  rw [Tn_two]
  exact isUnionOfThin_image _ (fun x y h => congrArg Prod.fst h) h

/-! ### Three thin subsets -/

theorem thin_of_not_edge {P : Set G} (hP : P ⊆ T)
    (h : ∀ t x, Edge t x → x ∈ P → t * x ∉ P) : IsNThin 1 P := by
  refine isNThin_one_iff.mpr fun t ht => (nonedge_finite ht).subset ?_
  rintro x ⟨h1, h2⟩
  exact ⟨hP h1, hP h2, fun h3 => h t x h3 h1 h2⟩

/-- The remark at the end of Section 4: `T` is a union of three thin subsets. -/
theorem T_union_three : IsUnionOfThin 3 T := by
  let P₁ : Set G := {x | ∃ ξ k, x = io (pw ξ (2 * k))}
  let P₃ : Set G := {x | ∃ η ξ, ξ < η ∧ x = b η * io (pw ξ (2 * phi η ξ + 2))}
  have m₁ : ∀ ξ i, io (pw ξ i) ∈ P₁ ↔ Even i := by
    refine fun ξ i => ⟨?_, ?_⟩
    · rintro ⟨ζ, k, h⟩
      obtain ⟨-, rfl⟩ := path_inj h
      simp
    · rintro ⟨k, rfl⟩
      exact ⟨ξ, k, by rw [two_mul]⟩
  have n₁ : ∀ η ξ i, b η * io (pw ξ i) ∉ P₁ := by
    rintro η ξ i ⟨ζ, k, h⟩
    exact layer_ne_path _ _ _ _ _ h
  have n₃ : ∀ ξ i, io (pw ξ i) ∉ P₃ := by
    rintro ξ i ⟨η, ζ, -, h⟩
    exact layer_ne_path _ _ _ _ _ h.symm
  have m₃ : ∀ η ξ, b η * io (pw ξ (2 * phi η ξ)) ∉ P₃ := by
    rintro η ξ ⟨μ, ζ, -, h⟩
    obtain ⟨rfl, rfl, h⟩ := layer_inj h
    omega
  have t₁ : IsNThin 1 P₁ := by
    refine thin_of_not_edge (by rintro _ ⟨ξ, k, rfl⟩; exact path_mem ..) ?_
    intro t x h
    cases h with
    | a ξ i =>
      obtain ⟨j, h0, h1, -⟩ := aLetter_step ξ i
      rw [← map_mul, h1, m₁, m₁]; tauto
    | h ξ i hi =>
      obtain ⟨j, -, h0, h1, -⟩ := hLetter_step ξ hi
      rw [← map_mul, h1, m₁, m₁]; tauto
    | b η ξ i h => exact fun _ => n₁ _ _ _
    | b' η ξ i h => exact fun h => absurd h (n₁ _ _ _)
    | s η ξ h => exact fun h => absurd h (n₁ _ _ _)
    | s' η ξ h => exact fun h => absurd h (n₁ _ _ _)
  have hbig : big ⊆ T := by
    rintro _ (⟨ξ, k, rfl⟩ | ⟨η, ξ, h, rfl⟩)
    · exact path_mem ..
    · exact layer_mem ⟨h, .inl rfl⟩
  have t₂ : IsNThin 1 big := thin_of_not_edge hbig fun t x h h1 h2 => h.not_big ⟨h1, h2⟩
  have hP₃ : P₃ ⊆ T := by
    rintro _ ⟨η, ξ, h, rfl⟩
    exact layer_mem ⟨h, .inr rfl⟩
  have t₃ : IsNThin 1 P₃ := by
    refine thin_of_not_edge hP₃ ?_
    intro t x h
    cases h with
    | a ξ i => exact fun h => absurd h (n₃ _ _)
    | h ξ i hi => exact fun h => absurd h (n₃ _ _)
    | b η ξ i h => exact fun h => absurd h (n₃ _ _)
    | b' η ξ i h => rw [inv_mul_cancel_left]; exact fun _ => n₃ _ _
    | s η ξ h => exact fun h => absurd h (m₃ _ _)
    | s' η ξ h =>
      rw [layer_step h, map_inv, inv_mul_cancel_left]; exact fun _ => m₃ _ _
  refine ⟨![P₁, big, P₃], ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [t₁, t₂, t₃]
  · ext x
    simp only [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro (⟨ξ, i, rfl⟩ | ⟨η, ξ, i, ⟨h, rfl | rfl⟩, rfl⟩)
      · by_cases hi : Even i
        · exact .inl ((m₁ ..).mpr hi)
        · exact .inr (.inl ((big_path ..).mpr hi))
      · exact .inr (.inl ((big_layer h _).mpr rfl))
      · exact .inr (.inr ⟨η, ξ, h, rfl⟩)
    · rintro (⟨ξ, k, rfl⟩ | h | h)
      · exact path_mem ..
      · exact hbig h
      · exact hP₃ h

/-! ### The theorem -/

theorem mk_G_prod : #(G × Multiplicative ℤ) = ℵ₁ := by
  have h : #(Multiplicative ℤ) = ℵ₀ := mk_int
  rw [mk_prod, lift_id, lift_id, mk_G, h]
  exact mul_aleph0_eq (aleph0_le_aleph 1)

/-- **Theorem 1.** There is a group `G` of cardinality `ℵ₁` such that for every `n ≥ 2` the group
`G × ℤ` has an `n`-thin subset that is not a union of `n` thin subsets. For `n = 2` the group `G`
itself has such a subset, and this subset is a union of three thin subsets. -/
theorem thin_subsets_aleph_one : ∃ (G : Type) (_ : Group G), #G = ℵ₁ ∧
    (∀ n ≥ 2, ∃ X : Set (G × Multiplicative ℤ), IsNThin n X ∧ ¬ IsUnionOfThin n X) ∧
    ∃ X : Set G, IsNThin 2 X ∧ ¬ IsUnionOfThin 2 X ∧ IsUnionOfThin 3 X :=
  ⟨G, inferInstance, mk_G, fun n hn => ⟨Tn n, Tn_thin hn, Tn_not_union hn⟩,
    T, T_two_thin, T_not_union, T_union_three⟩

/-- **The answer to Problem 6.10** of Banakh and Protasov: for every `n ≥ 2` it is not true that
every `n`-thin subset of a group of cardinality `ℵ₁` can be partitioned into `n` thin subsets. -/
theorem banakh_protasov_problem_6_10 (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∀ (Γ : Type) [Group Γ], #Γ = ℵ₁ → ∀ X : Set Γ, IsNThin n X →
      ∃ P : Fin n → Set Γ, (∀ i, IsNThin 1 (P i)) ∧ X = ⋃ i, P i ∧
        Pairwise fun i j => Disjoint (P i) (P j) := fun h =>
  Tn_not_union hn (isUnionOfThin_iff_partition.mpr (h _ mk_G_prod _ (Tn_thin hn)))

/-! ### Extra: Britton's lemma for all stable letters, and the coarse form of the definition -/

/-- A nonempty reduced word in one stable letter is not in `F`. -/
theorem syllable_notMem {η : Omega1} {a : ℤˣ × F} {M : List (ℤˣ × F)}
    (h : (a :: M).IsChain fun l l' => l.2 ∈ HNNExtension.toSubgroup (A η) (B η) l.1 →
      l.1 = l'.1) :
    ((a :: M).map fun l => (HNNExtension.t ^ (l.1 : ℤ) * HNNExtension.of l.2 : HN η)).prod ∉
      (incl η).range := by
  intro h5
  let w : HNNExtension.NormalWord.ReducedWord F (A η) (B η) :=
    { head := 1, toList := a :: M, chain := h }
  have h6 : w.prod (isoAB η) ∈ (incl η).range := by
    rw [HNNExtension.NormalWord.ReducedWord.prod, map_one, one_mul]
    exact h5
  exact List.cons_ne_nil _ _
    (HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range (isoAB η) w h6)

/-- Auxiliary to `britton`: letters with the same `η` that follow each other are collected in one
syllable, which is an element of `HN η`. -/
theorem britton_syllables (a : Omega1 × ℤˣ × F) (L : List (Omega1 × ℤˣ × F))
    (hc : (a :: L).IsChain fun l l' => ¬ (l.1 = l'.1 ∧ l'.2.1 = -l.2.1 ∧
      l.2.2 ∈ HNNExtension.toSubgroup (A l.1) (B l.1) l.2.1)) :
    ∃ (M : List (ℤˣ × F)) (R : List (Σ η, HN η)),
      (a.2 :: M).IsChain (fun l l' => l.2 ∈ HNNExtension.toSubgroup (A a.1) (B a.1) l.1 →
        l.1 = l'.1) ∧
      (∀ l ∈ R, l.2 ∉ (incl l.1).range) ∧
      (∀ x : HN a.1, ((⟨a.1, x⟩ : Σ η, HN η) :: R).IsChain fun l l' => l.1 ≠ l'.1) ∧
      ((a :: L).map fun l => b l.1 ^ (l.2.1 : ℤ) * io l.2.2).prod =
        inH a.1 (((a.2 :: M).map fun l =>
          HNNExtension.t ^ (l.1 : ℤ) * HNNExtension.of l.2).prod) *
        (R.map fun l => inH l.1 l.2).prod := by
  induction L generalizing a with
  | nil => exact ⟨[], [], by simp, by simp, by simp, by simp [b]⟩
  | cons a' L ih =>
    rw [List.isChain_cons_cons] at hc
    obtain ⟨M, R, h1, h2, h3, h4⟩ := ih a' hc.2
    by_cases h : a.1 = a'.1
    · obtain ⟨η, e, w⟩ := a
      obtain ⟨η', e', w'⟩ := a'
      obtain rfl : η = η' := h
      refine ⟨(e', w') :: M, R, List.isChain_cons_cons.mpr ⟨fun h5 => ?_, h1⟩, h2, h3, ?_⟩
      · by_contra h6
        refine hc.1 ⟨rfl, ?_, h5⟩
        rcases Int.units_eq_one_or e with rfl | rfl <;>
          rcases Int.units_eq_one_or e' with rfl | rfl <;> simp_all
      · rw [List.map_cons, List.prod_cons, h4, List.map_cons (l := (e', w') :: M),
          List.prod_cons, map_mul, map_mul, map_zpow, inH_of]
        simp only [b, mul_assoc]
    · refine ⟨[], ⟨a'.1, ((a'.2 :: M).map fun l =>
          HNNExtension.t ^ (l.1 : ℤ) * HNNExtension.of l.2).prod⟩ :: R, by simp, ?_, ?_, ?_⟩
      · rintro l (_ | ⟨_, hl⟩)
        · intro h5
          exact syllable_notMem h1 h5
        · exact h2 l hl
      · exact fun x => List.isChain_cons_cons.mpr ⟨h, h3 _⟩
      · rw [List.map_cons, List.prod_cons, h4]
        simp [b]

/-- **Britton's lemma** for `G`, as quoted in Section 2 of the written proof: if the word
`w₀ * b η₁ ^ ε₁ * w₁ * ⋯ * b ηₘ ^ εₘ * wₘ` with `m ≥ 1` has no part `b η * w * (b η)⁻¹` with
`w ∈ A η` and no part `(b η)⁻¹ * w * b η` with `w ∈ B η`, then its value is not in the free
group. (`toSubgroup (A η) (B η)` is `A η` at `1` and `B η` at `-1`.) -/
theorem britton (w₀ : F) (L : List (Omega1 × ℤˣ × F)) (hL : L ≠ [])
    (hc : L.IsChain fun l l' => ¬ (l.1 = l'.1 ∧ l'.2.1 = -l.2.1 ∧
      l.2.2 ∈ HNNExtension.toSubgroup (A l.1) (B l.1) l.2.1)) :
    io w₀ * (L.map fun l => b l.1 ^ (l.2.1 : ℤ) * io l.2.2).prod ∉ io.range := by
  obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  obtain ⟨M, R, h1, h2, h3, h4⟩ := britton_syllables a L hc
  rw [h4, Subgroup.mul_mem_cancel_left _ (MonoidHom.mem_range.mpr ⟨w₀, rfl⟩)]
  refine word_notMem (⟨a.1, _⟩ :: R) (by simp) ?_ (h3 _)
  rintro l (_ | ⟨_, hl⟩)
  · intro h5
    exact syllable_notMem h1 h5
  · exact h2 l hl

/-- The entourages of the finitary coarse structure of a group `Γ`, as in the source: the sets `E`
of pairs that contain the diagonal and are contained in `(L × L) ∪ {(x, y) : y ∈ F x}` for finite
sets `L` and `F` with `1 ∈ F`. -/
def IsFinitaryEntourage {Γ : Type*} [Group Γ] (E : Set (Γ × Γ)) : Prop :=
  (∀ x, (x, x) ∈ E) ∧ ∃ L F : Finset Γ, 1 ∈ F ∧
    ∀ x y, (x, y) ∈ E → (x ∈ L ∧ y ∈ L) ∨ ∃ g ∈ F, y = g * x

/-- `IsNThin` is the definition of `n`-thin sets in the source for the finitary coarse structure:
for every entourage `E` there is a bounded set `D`, that is, a subset of a ball `E' x₀`, such that
`|E x ∩ X| ≤ n` for all `x ∈ X \ D`. -/
theorem isNThin_iff_coarse {Γ : Type*} [Group Γ] {n : ℕ} {X : Set Γ} :
    IsNThin n X ↔ ∀ E : Set (Γ × Γ), IsFinitaryEntourage E →
      ∃ D : Set Γ, (∃ E', IsFinitaryEntourage E' ∧ ∃ x₀, D ⊆ {y | (x₀, y) ∈ E'}) ∧
        ∀ x ∈ X \ D, ({y | (x, y) ∈ E} ∩ X).ncard ≤ n := by
  classical
  have hent : ∀ F : Finset Γ, IsFinitaryEntourage {p : Γ × Γ | ∃ g ∈ insert 1 F, p.2 = g * p.1} :=
    fun F => ⟨fun x => ⟨1, by simp, by simp⟩, ∅, insert 1 F, by simp, fun x y h => .inr h⟩
  constructor
  · rintro h E ⟨-, L, F, -, hE⟩
    let F' : Finset Γ := F ∪ (L ×ˢ L).image fun p => p.2 * p.1⁻¹
    refine ⟨{x | x ∈ X ∧ ¬ (({x} ∪ (fun g => g * x) '' (F' : Set Γ)) ∩ X).ncard ≤ n},
      ⟨_, hent (h F').toFinset, 1, fun y hy => ⟨y, ?_, by simp⟩⟩, fun x hx => ?_⟩
    · exact Finset.mem_insert_of_mem ((Finite.mem_toFinset _).mpr hy)
    · have h1 := not_not.mp fun h2 => hx.2 ⟨hx.1, h2⟩
      refine (ncard_le_ncard (inter_subset_inter_left X fun y hy => ?_)
        (orbit_finite F' X x)).trans h1
      rcases hE x y hy with ⟨h2, h3⟩ | ⟨g, hg, rfl⟩
      · exact .inr ⟨y * x⁻¹, by
          simp only [F', Finset.coe_union, Finset.coe_image]
          exact .inr ⟨(x, y), by simp [h2, h3], rfl⟩, by simp⟩
      · exact .inr ⟨g, by simp only [F', Finset.coe_union]; exact .inl hg, rfl⟩
  · intro h F
    obtain ⟨D, ⟨E', ⟨-, L, F', -, hE'⟩, x₀, hD⟩, h1⟩ := h _ (hent F)
    refine ((L.finite_toSet.union (F'.finite_toSet.image (· * x₀))).subset
      fun y hy => ?_ : D.Finite).subset ?_
    · rcases hE' _ _ (hD hy) with h2 | ⟨g, hg, rfl⟩
      · exact .inl h2.2
      · exact .inr ⟨g, hg, rfl⟩
    · rintro x ⟨hx, h2⟩
      by_contra h3
      refine h2 (le_trans (le_of_eq (congrArg (fun S => (S ∩ X).ncard) ?_)) (h1 x ⟨hx, h3⟩))
      ext y
      simp only [mem_union, mem_singleton_iff, mem_image, Finset.mem_coe, mem_ofPred_eq,
        Finset.mem_insert, exists_eq_or_imp, one_mul, eq_comm (a := y)]

/-- The words `π_ξ(i)` are reduced as written: the reduced word of `π_ξ(i)` has length `i + 1` and
no negative exponents. -/
theorem pw_toWord [DecidableEq Gen] (ξ : Omega1) (i : ℕ) :
    (pw ξ i).toWord.length = i + 1 ∧ ∀ l ∈ (pw ξ i).toWord, l.2 = true := by
  have key : ∃ L : List (Gen × Bool), pw ξ i = FreeGroup.mk L ∧ L.length = i + 1 ∧
      ∀ l ∈ L, l.2 = true := by
    induction i with
    | zero => exact ⟨[(.p ξ, true)], rfl, rfl, by simp⟩
    | succ i ih =>
      obtain ⟨L, h1, h2, h3⟩ := ih
      obtain ⟨g, hg⟩ : ∃ g, step ξ i = FreeGroup.of g := by
        unfold step; split_ifs; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
      exact ⟨(g, true) :: L, by rw [pw, hg, h1]; rfl, by simp [h2], by simpa using h3⟩
  obtain ⟨L, h1, h2, h3⟩ := key
  have h4 : FreeGroup.IsReduced L := by
    refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun a ha c hc _ => ?_)
    rw [h3 a ha, h3 c hc]
  rw [h1, FreeGroup.toWord_mk, h4.reduce_eq]
  exact ⟨h2, h3⟩

end ThinSubsetsAlephOne
