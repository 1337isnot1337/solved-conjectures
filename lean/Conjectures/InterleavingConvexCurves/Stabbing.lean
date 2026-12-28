import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Stabbing families

The combinatorial input of Corollary 4, with its proof. The written proof cites Theorem 1.5 of Alon,
Kaplan, Nivasch, Sharir and Smorodinsky on interval chains here. `stab_bound` is a different
statement with a weaker dependence on the level `m`, which is enough for the corollary.

A set `S` of separators in `{0, …, N - 1}` is split by a `j`-point set `P` if each of the `j + 1`
gaps of `P` contains a separator. In the language of interval chains `S` is the set of ends of the
intervals, and `P` stabs the chain. We construct few `j`-point sets that split every `S` with at
least `thr m j` elements, for all `N` up to a value of an Ackermann hierarchy `tow m`.

The recursion divides `{0, …, N - 1}` into blocks of length `t`. If `S` meets many blocks, a
family for the set of blocks is used. If `S` lies in one block, a family for this block is used.
Otherwise some block contains many elements of `S`, and there is an element of `S` before or after
the block, or on both sides. Then `j - 1` or `j - 2` points in the block and one or both of its
ends split `S`.
-/

namespace InterleavingConvexCurves

open Finset

/-- The number of elements of `P` that are at most `e`. -/
def cnt (P : Finset ℕ) (e : ℕ) : ℕ := (P.filter (· ≤ e)).card

/-- `P` splits `S`: every gap of `P` contains an element of `S`. Here `e` lies in the gap `k` if
exactly `k` elements of `P` are at most `e`. -/
def Splits (P S : Finset ℕ) : Prop := ∀ k ≤ P.card, ∃ e ∈ S, cnt P e = k

/-- There are at most `M` sets such that every `S ⊆ {0, …, N - 1}` with at least `K` elements is
split by one of them that has `j` elements. -/
def Stab (j K N M : ℕ) : Prop :=
  ∃ F : Finset (Finset ℕ), F.card ≤ M ∧
    ∀ S ⊆ range N, K ≤ S.card → ∃ P ∈ F, P.card = j ∧ Splits P S

lemma cnt_le_card (P : Finset ℕ) (e : ℕ) : cnt P e ≤ P.card := card_filter_le _ _

lemma cnt_mono (P : Finset ℕ) : Monotone (cnt P) := fun a b h =>
  card_le_card fun x hx => by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩

lemma Stab.mono {j K N M K' M' : ℕ} (h : Stab j K N M) (hK : K ≤ K') (hM : M ≤ M') :
    Stab j K' N M' := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨F, hF.trans hM, fun S hS hc => h S hS (hK.trans hc)⟩

lemma stab_of_lt {j K N : ℕ} (h : N < K) (M : ℕ) : Stab j K N M := by
  refine ⟨∅, by simp, fun S hS hc => ?_⟩
  have := card_le_card hS
  rw [card_range] at this
  omega

/-! ### Elementary operations -/

lemma splits_mul {Q S : Finset ℕ} {t : ℕ} (ht : 0 < t) (h : Splits Q (S.image (· / t))) :
    Splits (Q.image (· * t)) S ∧ (Q.image (· * t)).card = Q.card := by
  have hinj : Function.Injective (· * t) := fun a b hab => Nat.eq_of_mul_eq_mul_right ht hab
  have hcard : (Q.image (· * t)).card = Q.card := card_image_of_injective _ hinj
  refine ⟨fun k hk => ?_, hcard⟩
  obtain ⟨f, hf, hfk⟩ := h k (hcard ▸ hk)
  obtain ⟨e, he, rfl⟩ := mem_image.1 hf
  refine ⟨e, he, ?_⟩
  rw [← hfk, cnt, cnt, filter_image, card_image_of_injective _ hinj]
  congr 1
  ext q
  simp only [mem_filter, Nat.le_div_iff_mul_le ht]

lemma splits_shift {Q L : Finset ℕ} (B : ℕ) (h : Splits Q L) :
    Splits (Q.image (B + ·)) (L.image (B + ·)) ∧ (Q.image (B + ·)).card = Q.card := by
  have hinj : Function.Injective (B + ·) := fun a b hab => Nat.add_left_cancel hab
  have hcard : (Q.image (B + ·)).card = Q.card := card_image_of_injective _ hinj
  refine ⟨fun k hk => ?_, hcard⟩
  obtain ⟨e, he, hek⟩ := h k (hcard ▸ hk)
  refine ⟨B + e, mem_image_of_mem _ he, ?_⟩
  rw [← hek, cnt, cnt, filter_image, card_image_of_injective _ hinj]
  congr 1
  ext q
  simp

lemma Splits.pos {Q L : Finset ℕ} (h : Splits Q L) : ∀ q ∈ Q, 0 < q := by
  intro q hq
  obtain ⟨e, -, he⟩ := h 0 (Nat.zero_le _)
  by_contra h0
  have : q ∈ Q.filter (· ≤ e) := mem_filter.2 ⟨hq, by omega⟩
  rw [cnt, card_eq_zero] at he
  simp [he] at this

lemma Splits.lt {Q L : Finset ℕ} {t : ℕ} (h : Splits Q L) (hL : ∀ e ∈ L, e < t) :
    ∀ q ∈ Q, q < t := by
  intro q hq
  obtain ⟨e, he, hek⟩ := h _ le_rfl
  have h1 : Q.filter (· ≤ e) = Q := eq_of_subset_of_card_le (filter_subset _ _) hek.ge
  rw [← h1] at hq
  exact (mem_filter.1 hq).2.trans_lt (hL e he)

lemma Splits.mono {P S S' : Finset ℕ} (h : Splits P S') (hS : S' ⊆ S) : Splits P S := fun k hk => by
  obtain ⟨e, he, hek⟩ := h k hk
  exact ⟨e, hS he, hek⟩

/-- Add a point below, given a further separator below it. -/
lemma Splits.insert_low {P S' S : Finset ℕ} {B e₀ : ℕ} (h : Splits P S') (hS : S' ⊆ S)
    (hP : ∀ p ∈ P, B < p) (hB : ∀ e ∈ S', B ≤ e) (he₀ : e₀ ∈ S) (h₀ : e₀ < B) :
    Splits (insert B P) S ∧ (insert B P).card = P.card + 1 := by
  have hBP : B ∉ P := fun hm => lt_irrefl _ (hP B hm)
  have hcard : (insert B P).card = P.card + 1 := card_insert_of_notMem hBP
  refine ⟨fun k hk => ?_, hcard⟩
  rcases k with _ | k
  · refine ⟨e₀, he₀, ?_⟩
    rw [cnt, card_eq_zero, filter_eq_empty_iff]
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · omega
    · have := hP p hp; omega
  · obtain ⟨e, he, hek⟩ := h k (by omega)
    refine ⟨e, hS he, ?_⟩
    rw [cnt, filter_insert, ite_eq_left (hB e he), card_insert_of_notMem (by simp [hBP]), ← hek, cnt]

/-- Add a point above, given a further separator above it. -/
lemma Splits.insert_high {P S' S : Finset ℕ} {H e₁ : ℕ} (h : Splits P S') (hS : S' ⊆ S)
    (hP : ∀ p ∈ P, p < H) (hH : ∀ e ∈ S', e < H) (he₁ : e₁ ∈ S) (h₁ : H ≤ e₁) :
    Splits (insert H P) S ∧ (insert H P).card = P.card + 1 := by
  have hHP : H ∉ P := fun hm => lt_irrefl _ (hP H hm)
  have hcard : (insert H P).card = P.card + 1 := card_insert_of_notMem hHP
  refine ⟨fun k hk => ?_, hcard⟩
  rcases Nat.lt_or_ge P.card k with hk' | hk'
  · refine ⟨e₁, he₁, ?_⟩
    rw [cnt, filter_true_of_mem, hcard]
    · omega
    · intro p hp
      rcases mem_insert.1 hp with rfl | hp
      · exact h₁
      · exact (hP p hp).le.trans h₁
  · obtain ⟨e, he, hek⟩ := h k hk'
    refine ⟨e, hS he, ?_⟩
    rw [cnt, filter_insert, ite_eq_right (not_le.2 (hH e he)), ← hek, cnt]

/-- Every set with more than `j` elements is split by one of its `j`-point subsets. -/
lemma exists_split (j : ℕ) : ∀ S : Finset ℕ, j < S.card → ∃ P ⊆ S, P.card = j ∧ Splits P S := by
  induction j with
  | zero =>
    intro S hS
    obtain ⟨e, he⟩ := card_pos.1 hS
    refine ⟨∅, empty_subset _, rfl, fun k hk => ⟨e, he, ?_⟩⟩
    have : k = 0 := by simpa using hk
    simp [this, cnt]
  | succ j ih =>
    intro S hS
    have hne : S.Nonempty := card_pos.1 (by omega)
    have hM := S.max'_mem hne
    obtain ⟨P, hPS, hPj, hP⟩ := ih (S.erase (S.max' hne)) (by rw [card_erase_of_mem hM]; omega)
    have hlt : ∀ e ∈ S.erase (S.max' hne), e < S.max' hne := fun e he =>
      S.lt_max'_of_mem_erase_max' hne he
    obtain ⟨h1, h2⟩ := hP.insert_high (erase_subset _ _) (fun p hp => hlt p (hPS hp)) hlt hM le_rfl
    exact ⟨_, insert_subset hM (hPS.trans (erase_subset _ _)), by rw [h2, hPj], h1⟩

/-- The family of all `j`-point sets. -/
lemma stab_powersetCard (j N : ℕ) : Stab j (j + 1) N ((powersetCard j (range N)).card) := by
  refine ⟨powersetCard j (range N), le_rfl, fun S hS hc => ?_⟩
  obtain ⟨P, hPS, hPj, hP⟩ := exists_split j S hc
  exact ⟨P, mem_powersetCard.2 ⟨hPS.trans hS, hPj⟩, hPj, hP⟩

/-! ### The recursion -/

lemma sum_block_sizes (t N : ℕ) :
    ∑ b ∈ range (N / t + 1), min t (N - b * t) ≤ N := by
  rw [sum_range_succ]
  have h1 : ∑ b ∈ range (N / t), min t (N - b * t) ≤ ∑ _b ∈ range (N / t), t :=
    sum_le_sum fun b _ => min_le_left _ _
  rw [sum_const, card_range, smul_eq_mul] at h1
  have h2 : N / t * t ≤ N := Nat.div_mul_le_self N t
  have h3 : min t (N - N / t * t) ≤ N - N / t * t := min_le_right _ _
  omega

/-- One step: from families for blocks of length at most `t` and a family for the set of blocks. -/
lemma stab_step {j K K₀ K₁ K₂ N t c₀ c₁ c₂ M : ℕ} (ht : 0 < t) (hK₁ : 0 < K₁)
    (h₀ : ∀ n ≤ t, Stab (j + 2) K n (c₀ * n)) (h₁ : ∀ n ≤ t, Stab (j + 1) K₁ n (c₁ * n))
    (h₂ : ∀ n ≤ t, Stab j K₂ n (c₂ * n)) (hc : Stab (j + 2) K₀ ((N + t - 1) / t) M)
    (hK : K₀ * K₂ + 2 * K₁ ≤ K) :
    Stab (j + 2) K N (M + (c₀ + c₂ + 2 * c₁) * N) := by
  choose! F₀ hF₀ hS₀ using h₀
  choose! F₁ hF₁ hS₁ using h₁
  choose! F₂ hF₂ hS₂ using h₂
  obtain ⟨Fc, hFc, hSc⟩ := hc
  let sz : ℕ → ℕ := fun b => min t (N - b * t)
  have hsz : ∀ b, sz b ≤ t := fun b => min_le_left _ _
  let L : ℕ → Finset (Finset ℕ) := fun b =>
    ((F₀ (sz b)).image fun P => P.image (b * t + ·)) ∪
    ((F₂ (sz b)).image fun P => insert (b * t) (insert (b * t + t) (P.image (b * t + ·)))) ∪
    ((F₁ (sz b)).image fun P => insert (b * t) (P.image (b * t + ·))) ∪
    ((F₁ (sz b)).image fun P => insert (b * t + t) (P.image (b * t + ·)))
  have hL : ∀ b, (L b).card ≤ (c₀ + c₂ + 2 * c₁) * sz b := by
    intro b
    have a0 := (card_image_le (s := F₀ (sz b)) (f := fun P => P.image (b * t + ·))).trans
      (hF₀ _ (hsz b))
    have a2 := (card_image_le (s := F₂ (sz b))
      (f := fun P => insert (b * t) (insert (b * t + t) (P.image (b * t + ·))))).trans
      (hF₂ _ (hsz b))
    have a1 := (card_image_le (s := F₁ (sz b))
      (f := fun P => insert (b * t) (P.image (b * t + ·)))).trans (hF₁ _ (hsz b))
    have a1' := (card_image_le (s := F₁ (sz b))
      (f := fun P => insert (b * t + t) (P.image (b * t + ·)))).trans (hF₁ _ (hsz b))
    have h1 := card_union_le (((F₀ (sz b)).image fun P => P.image (b * t + ·)) ∪
      ((F₂ (sz b)).image fun P => insert (b * t) (insert (b * t + t) (P.image (b * t + ·)))) ∪
      ((F₁ (sz b)).image fun P => insert (b * t) (P.image (b * t + ·))))
      ((F₁ (sz b)).image fun P => insert (b * t + t) (P.image (b * t + ·)))
    have h2 := card_union_le (((F₀ (sz b)).image fun P => P.image (b * t + ·)) ∪
      ((F₂ (sz b)).image fun P => insert (b * t) (insert (b * t + t) (P.image (b * t + ·)))))
      ((F₁ (sz b)).image fun P => insert (b * t) (P.image (b * t + ·)))
    have h3 := card_union_le ((F₀ (sz b)).image fun P => P.image (b * t + ·))
      ((F₂ (sz b)).image fun P => insert (b * t) (insert (b * t + t) (P.image (b * t + ·))))
    have h4 : (c₀ + c₂ + 2 * c₁) * sz b
        = c₀ * sz b + c₂ * sz b + c₁ * sz b + c₁ * sz b := by ring
    rw [h4]
    simp only [L]
    omega
  refine ⟨Fc.image (fun P => P.image (· * t)) ∪ (range (N / t + 1)).biUnion L, ?_, ?_⟩
  · refine (card_union_le _ _).trans (add_le_add (card_image_le.trans hFc) ?_)
    refine card_biUnion_le.trans ((sum_le_sum fun b _ => hL b).trans ?_)
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (sum_block_sizes t N)
  intro S hS hSK
  set Q := S.image (· / t) with hQ
  -- many blocks
  rcases Nat.lt_or_ge Q.card K₀ with hQK | hQK
  swap
  · have hQN : Q ⊆ range ((N + t - 1) / t) := by
      intro b hb
      obtain ⟨e, he, rfl⟩ := mem_image.1 hb
      have h1 := mem_range.1 (hS he)
      rw [mem_range, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le ht]
      have h2 := Nat.div_mul_le_self e t
      rw [Nat.succ_mul]
      omega
    obtain ⟨P, hP, hPj, hPS⟩ := hSc Q hQN hQK
    obtain ⟨h1, h2⟩ := splits_mul ht hPS
    exact ⟨_, mem_union_left _ (mem_image_of_mem _ hP), h2.trans hPj, h1⟩
  -- the part of `S` in the block `b`, moved to `0`
  let loc : ℕ → Finset ℕ := fun b => (range (sz b)).filter fun e => b * t + e ∈ S
  have hlocS : ∀ b, (loc b).image (b * t + ·) = S.filter fun e => e / t = b := by
    intro b
    ext e
    simp only [loc, sz, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
      refine ⟨h2, ?_⟩
      have h3 : e' < t := lt_of_lt_of_le h1 (min_le_left _ _)
      rw [mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt h3, add_zero]
    · rintro ⟨h1, rfl⟩
      have h2 := Nat.div_add_mod' e t
      have h3 := Nat.mod_lt e ht
      have h4 := mem_range.1 (hS h1)
      exact ⟨e % t, ⟨lt_min h3 (by omega), by rw [h2]; exact h1⟩, h2⟩
  have hlocsub : ∀ b, loc b ⊆ range (sz b) := fun b => filter_subset _ _
  have hloclt : ∀ b, ∀ e ∈ loc b, e < t := fun b e he =>
    lt_of_lt_of_le (mem_range.1 (hlocsub b he)) (hsz b)
  have hloccard : ∀ b, (loc b).card = (S.filter fun e => e / t = b).card := by
    intro b
    rw [← hlocS, card_image_of_injective _ fun x y hxy => Nat.add_left_cancel hxy]
  have himg : ∀ b, (loc b).image (b * t + ·) ⊆ S := fun b => by
    rw [hlocS]; exact filter_subset _ _
  have hrange : ∀ b ∈ Q, b ∈ range (N / t + 1) := by
    intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.1 hb
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (mem_range.1 (hS he)).le
  have hblock : ∀ b ∈ Q, ∀ P ∈ L b, P ∈ Fc.image (fun P => P.image (· * t)) ∪
      (range (N / t + 1)).biUnion L := fun b hb P hP =>
    mem_union_right _ (mem_biUnion.2 ⟨b, hrange b hb, hP⟩)
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hQne : Q.Nonempty := hSne.image _
  -- elements before and after a block
  have hbefore : ∀ b b', b' ∈ Q → b' < b → ∃ e ∈ S, e < b * t := by
    intro b b' hb' hlt
    obtain ⟨e, he, rfl⟩ := mem_image.1 hb'
    exact ⟨e, he, (Nat.div_lt_iff_lt_mul ht).1 hlt⟩
  have hafter : ∀ b b', b' ∈ Q → b < b' → ∃ e ∈ S, b * t + t ≤ e := by
    intro b b' hb' hlt
    obtain ⟨e, he, rfl⟩ := mem_image.1 hb'
    refine ⟨e, he, ?_⟩
    have := (Nat.le_div_iff_mul_le ht).1 (Nat.succ_le_of_lt hlt)
    rwa [Nat.succ_mul] at this
  have himglt : ∀ b (P : Finset ℕ), (∀ p ∈ P, p < t) → ∀ e ∈ P.image (b * t + ·), e < b * t + t := by
    intro b P hP e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    have := hP p hp
    omega
  have himggt : ∀ b (P : Finset ℕ), (∀ p ∈ P, 0 < p) → ∀ e ∈ P.image (b * t + ·), b * t < e := by
    intro b P hP e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    have := hP p hp
    omega
  have himgge : ∀ b, ∀ e ∈ (loc b).image (b * t + ·), b * t ≤ e := by
    intro b e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact Nat.le_add_right _ _
  set b₀ := Q.min' hQne with hb₀
  set b₁ := Q.max' hQne with hb₁
  have hb₀Q : b₀ ∈ Q := Q.min'_mem hQne
  have hb₁Q : b₁ ∈ Q := Q.max'_mem hQne
  rcases (Q.min'_le _ hb₁Q : b₀ ≤ b₁).eq_or_lt with h01 | h01
  -- one block
  · have hall : S.filter (fun e => e / t = b₀) = S := by
      refine filter_true_of_mem fun e he => ?_
      have hm : e / t ∈ Q := mem_image_of_mem _ he
      exact le_antisymm ((Q.le_max' _ hm).trans h01.ge) (Q.min'_le _ hm)
    obtain ⟨P, hP, hPj, hPS⟩ := hS₀ _ (hsz b₀) (loc b₀) (hlocsub _)
      (by rw [hloccard, hall]; exact hSK)
    obtain ⟨h1, h2⟩ := splits_shift (b₀ * t) hPS
    refine ⟨_, hblock b₀ hb₀Q _ ?_, h2.trans hPj, h1.mono (himg _)⟩
    simp only [L, mem_union]
    exact Or.inl (Or.inl (Or.inl (mem_image_of_mem _ hP)))
  -- many elements in the first block
  rcases Nat.lt_or_ge (loc b₀).card K₁ with hk0 | hk0
  swap
  · obtain ⟨P, hP, hPj, hPS⟩ := hS₁ _ (hsz b₀) (loc b₀) (hlocsub _) hk0
    obtain ⟨h1, h2⟩ := splits_shift (b₀ * t) hPS
    obtain ⟨e, he, hle⟩ := hafter b₀ b₁ hb₁Q h01
    obtain ⟨h3, h4⟩ := h1.insert_high (himg _) (himglt _ _ (hPS.lt (hloclt b₀)))
      (himglt _ _ (hloclt b₀)) he hle
    refine ⟨_, hblock b₀ hb₀Q _ ?_, by rw [h4, h2, hPj], h3⟩
    simp only [L, mem_union]
    exact Or.inr (mem_image_of_mem _ hP)
  -- many elements in the last block
  rcases Nat.lt_or_ge (loc b₁).card K₁ with hk1 | hk1
  swap
  · obtain ⟨P, hP, hPj, hPS⟩ := hS₁ _ (hsz b₁) (loc b₁) (hlocsub _) hk1
    obtain ⟨h1, h2⟩ := splits_shift (b₁ * t) hPS
    obtain ⟨e, he, hlt⟩ := hbefore b₁ b₀ hb₀Q h01
    obtain ⟨h3, h4⟩ := h1.insert_low (himg _) (himggt _ _ hPS.pos) (himgge b₁) he hlt
    refine ⟨_, hblock b₁ hb₁Q _ ?_, by rw [h4, h2, hPj], h3⟩
    simp only [L, mem_union]
    exact Or.inl (Or.inr (mem_image_of_mem _ hP))
  -- many elements in a block in the middle
  have hex : ∃ b ∈ Q, b ≠ b₀ ∧ b ≠ b₁ ∧ K₂ ≤ (loc b).card := by
    by_contra hcon
    push Not at hcon
    have h1 : S.card = ∑ b ∈ Q, (loc b).card := by
      rw [card_eq_sum_card_image (· / t) S]
      exact sum_congr rfl fun b _ => (hloccard b).symm
    have h2 : ∑ b ∈ Q, (loc b).card
        < ∑ b ∈ Q, (K₂ + (if b = b₀ then K₁ else 0) + (if b = b₁ then K₁ else 0)) := by
      refine sum_lt_sum (fun b hb => ?_) ⟨b₀, hb₀Q, ?_⟩
      · by_cases hb0 : b = b₀
        · subst hb0; rw [ite_eq_left rfl]; omega
        · by_cases hb1 : b = b₁
          · subst hb1; rw [ite_eq_left rfl]; omega
          · have := hcon b hb hb0 hb1; omega
      · rw [ite_eq_left rfl]; omega
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' Q b₀, sum_ite_eq' Q b₁, ite_eq_left hb₀Q,
      ite_eq_left hb₁Q, sum_const, smul_eq_mul] at h2
    have h3 : Q.card * K₂ ≤ K₀ * K₂ := Nat.mul_le_mul_right _ hQK.le
    omega
  obtain ⟨b, hbQ, hbb0, hbb1, hk⟩ := hex
  have hb0 : b₀ < b := lt_of_le_of_ne (Q.min'_le _ hbQ) hbb0.symm
  have hb1 : b < b₁ := lt_of_le_of_ne (Q.le_max' _ hbQ) hbb1
  obtain ⟨P, hP, hPj, hPS⟩ := hS₂ _ (hsz b) (loc b) (hlocsub _) hk
  obtain ⟨h1, h2⟩ := splits_shift (b * t) hPS
  obtain ⟨e, he, hle⟩ := hafter b b₁ hb₁Q hb1
  obtain ⟨e', he', hlt⟩ := hbefore b b₀ hb₀Q hb0
  obtain ⟨h3, h4⟩ := h1.insert_high (S := insert e ((loc b).image (b * t + ·)))
    (subset_insert _ _) (himglt _ _ (hPS.lt (hloclt b))) (himglt _ _ (hloclt b))
    (mem_insert_self _ _) hle
  obtain ⟨h5, h6⟩ := h3.insert_low (S := S) (B := b * t) (e₀ := e') (insert_subset he (himg _))
    (fun p hp => by
      rcases mem_insert.1 hp with rfl | hp
      · omega
      · exact himggt _ _ hPS.pos p hp)
    (fun p hp => by
      rcases mem_insert.1 hp with rfl | hp
      · omega
      · exact himgge b p hp) he' hlt
  refine ⟨_, hblock b hbQ _ ?_, by rw [h6, h4, h2, hPj], h5⟩
  simp only [L, mem_union]
  exact Or.inl (Or.inl (Or.inr (mem_image_of_mem _ hP)))

/-! ### The Ackermann hierarchy and the bound -/

/-- The number of separators that is enough at level `m` for `j`-point sets. -/
def thr : ℕ → ℕ → ℕ
  | 0, j => j + 1
  | _ + 1, 0 => 1
  | _ + 1, 1 => 2
  | m + 1, j + 2 => thr m (j + 2) * thr (m + 1) j + 2 * thr (m + 1) (j + 1)
  termination_by m j => (m, j)

/-- An Ackermann hierarchy: `tow 1 i = 2 ^ i`, and `tow (m + 1)` iterates `tow m`. -/
def tow : ℕ → ℕ → ℕ
  | 0, _ => 2
  | _ + 1, 0 => 1
  | m + 1, i + 1 => tow (m + 1) i * tow m (tow (m + 1) i)
  termination_by m i => (m, i)

lemma thr_pos (m j : ℕ) : 0 < thr m j := by
  induction m, j using thr.induct with
  | case1 j => rw [thr]; omega
  | case2 m => rw [thr]; omega
  | case3 m => rw [thr]; omega
  | case4 m j h1 h2 h3 => rw [thr]; omega

lemma tow_pos (m i : ℕ) : 0 < tow m i := by
  induction m, i using tow.induct with
  | case1 i => rw [tow]; omega
  | case2 m => rw [tow]; omega
  | case3 m i h1 h2 => rw [tow]; exact Nat.mul_pos h1 h2

lemma tow_mono (m : ℕ) : Monotone (tow m) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rcases m with _ | m
  · rw [tow, tow]
  · rw [tow]; exact Nat.le_mul_of_pos_right _ (tow_pos _ _)

/-- `log₂ (thr m j) = O (m ^ ⌊j/2⌋)`. -/
lemma thr_le (m j : ℕ) : thr m j ≤ 2 ^ (2 * j * (m + 1) ^ (j / 2)) := by
  induction m, j using thr.induct with
  | case1 j =>
    rw [thr]
    simp only [zero_add, one_pow, mul_one]
    calc j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      _ ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  | case2 m => rw [thr]; simp
  | case3 m => rw [thr]; simp
  | case4 m j h1 h2 h3 =>
    rw [thr]
    have e1 : (j + 2) / 2 = j / 2 + 1 := by omega
    rw [e1] at h1 ⊢
    set h := j / 2 with hh
    have hpow : (m + 1) ^ (h + 1) + (m + 1 + 1) ^ h ≤ (m + 1 + 1) ^ (h + 1) := by
      have : (m + 1) ^ h ≤ (m + 1 + 1) ^ h := Nat.pow_le_pow_left (by omega) _
      calc (m + 1) ^ (h + 1) + (m + 1 + 1) ^ h
          = (m + 1) ^ h * (m + 1) + (m + 1 + 1) ^ h := by rw [pow_succ]
        _ ≤ (m + 1 + 1) ^ h * (m + 1) + (m + 1 + 1) ^ h := by gcongr
        _ = _ := by ring
    have hone : 1 ≤ (m + 1 + 1) ^ h := Nat.one_le_pow _ _ (by omega)
    have hone' : 1 ≤ (m + 1 + 1) ^ (h + 1) := Nat.one_le_pow _ _ (by omega)
    set A := (m + 1) ^ (h + 1)
    set B := (m + 1 + 1) ^ h with hB
    set D := (m + 1 + 1) ^ (h + 1) with hD
    have a1 : thr m (j + 2) * thr (m + 1) j ≤ 2 ^ (2 * (j + 2) * D - 1) := by
      calc _ ≤ 2 ^ (2 * (j + 2) * A) * 2 ^ (2 * j * B) := Nat.mul_le_mul h1 h2
        _ = 2 ^ (2 * (j + 2) * A + 2 * j * B) := (pow_add _ _ _).symm
        _ ≤ _ := by
          refine Nat.pow_le_pow_right (by norm_num) (Nat.le_sub_one_of_lt ?_)
          have : 2 * (j + 2) * (A + B) ≤ 2 * (j + 2) * D := Nat.mul_le_mul_left _ hpow
          nlinarith
    have a2 : 2 * thr (m + 1) (j + 1) ≤ 2 ^ (2 * (j + 2) * D - 1) := by
      have hle : (m + 1 + 1) ^ ((j + 1) / 2) ≤ D := Nat.pow_le_pow_right (by omega) (by omega)
      calc _ ≤ 2 * 2 ^ (2 * (j + 1) * (m + 1 + 1) ^ ((j + 1) / 2)) := Nat.mul_le_mul_left _ h3
        _ = 2 ^ (2 * (j + 1) * (m + 1 + 1) ^ ((j + 1) / 2) + 1) := by rw [pow_succ, mul_comm]
        _ ≤ _ := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have : 2 * (j + 1) * (m + 1 + 1) ^ ((j + 1) / 2) ≤ 2 * (j + 1) * D :=
            Nat.mul_le_mul_left _ hle
          have h5 : 2 * (j + 2) * D = 2 * (j + 1) * D + 2 * D := by ring
          omega
    have e2 : 2 * (j + 2) * D = (2 * (j + 2) * D - 1) + 1 := by
      have : 0 < 2 * (j + 2) * D := by positivity
      omega
    rw [e2, pow_succ]
    omega

/-- The constants of the bound. -/
def baseD (e : ℕ) : ℕ := 2 ^ (e + 1) + 3

/-- **Stabbing families.** For `j ≤ e` and `N ≤ (tow m i) ^ e` there are at most
`2 ^ 2 ^ e * (2 ^ (e + 1) + 3) ^ (j + m) * (i + 1) ^ j * N` sets such that every
`S ⊆ {0, …, N - 1}` with at least `thr m j` elements is split by one of them with `j` elements. -/
theorem stab_bound (e : ℕ) (m j : ℕ) (hj : j ≤ e) : ∀ i N, N ≤ tow m i ^ e →
    Stab j (thr m j) N (2 ^ 2 ^ e * baseD e ^ (j + m) * (i + 1) ^ j * N) := by
  have hD : 0 < baseD e := by unfold baseD; positivity
  have hconst : ∀ j m i : ℕ, 0 < 2 ^ 2 ^ e * baseD e ^ (j + m) * (i + 1) ^ j := fun j m i => by
    positivity
  induction m, j using thr.induct with
  | case1 j =>
    intro i N hN
    rw [tow] at hN
    rw [thr]
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · exact stab_of_lt (by omega) _
    refine (stab_powersetCard j N).mono le_rfl ?_
    have h1 : (powersetCard j (range N)).card ≤ 2 ^ 2 ^ e := by
      calc _ ≤ (range N).powerset.card := card_le_card fun P hP =>
            mem_powerset.2 (mem_powersetCard.1 hP).1
        _ = 2 ^ N := by rw [card_powerset, card_range]
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hN
    have h2 : 0 < baseD e ^ (j + 0) * (i + 1) ^ j * N := by positivity
    calc _ ≤ 2 ^ 2 ^ e := h1
      _ ≤ 2 ^ 2 ^ e * (baseD e ^ (j + 0) * (i + 1) ^ j * N) := Nat.le_mul_of_pos_right _ h2
      _ = _ := by ring
  | case2 m =>
    intro i N hN
    rw [thr]
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · exact stab_of_lt (by omega) _
    refine (stab_powersetCard 0 N).mono le_rfl ?_
    rw [powersetCard_zero, card_singleton]
    exact Nat.mul_pos (hconst _ _ _) hN0
  | case3 m =>
    intro i N hN
    rw [thr]
    refine (stab_powersetCard 1 N).mono le_rfl ?_
    rw [card_powersetCard, card_range, Nat.choose_one_right]
    exact Nat.le_mul_of_pos_left _ (hconst _ _ _)
  | case4 m j ih0 ih2 ih1 =>
    intro i
    induction i with
    | zero =>
      intro N hN
      rw [tow, one_pow] at hN
      refine stab_of_lt ?_ _
      rw [thr]
      have := thr_pos (m + 1) (j + 1)
      omega
    | succ i ihi =>
      intro N hN
      set h := tow (m + 1) i with hh
      have hhpos : 0 < h := tow_pos _ _
      set t := h ^ e with ht
      have htpos : 0 < t := by positivity
      rcases Nat.lt_or_ge t N with htN | htN
      swap
      · refine (ihi N htN).mono le_rfl ?_
        gcongr
        omega
      set W := 2 ^ 2 ^ e with hW
      set X := W * baseD e ^ (j + 2 + m) with hX
      have hcoarse := ih0 hj h ((N + t - 1) / t) (by
        rw [tow, mul_pow, ← hh, ← ht] at hN
        have h1 : N + t - 1 < t * (tow m h ^ e + 1) := by rw [mul_add]; omega
        have h2 := Nat.div_lt_of_lt_mul h1
        omega)
      rw [thr]
      refine (stab_step (c₀ := X * baseD e * (i + 1) ^ (j + 2))
        (c₁ := X * (i + 1) ^ (j + 1)) (c₂ := X * (i + 1) ^ (j + 1)) htpos (thr_pos (m + 1) (j + 1))
        (fun n hn => ?_) (fun n hn => ?_) (fun n hn => ?_) hcoarse le_rfl).mono le_rfl ?_
      · have h1 := ihi n hn
        rw [thr] at h1
        refine h1.mono le_rfl (le_of_eq ?_)
        simp only [Nat.succ_eq_add_one]
        rw [hX]; ring
      · refine (ih1 (by omega) i n hn).mono le_rfl (le_of_eq ?_)
        rw [hX]; ring
      · refine (ih2 (by omega) i n hn).mono le_rfl ?_
        rw [hX]
        have h1 : baseD e ^ (j + (m + 1)) ≤ baseD e ^ (j + 2 + m) :=
          Nat.pow_le_pow_right hD (by omega)
        have h2 : (i + 1) ^ j ≤ (i + 1) ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        gcongr
      · have h1 : (N + t - 1) / t * (h + 1) ^ (j + 2) ≤ 2 ^ (e + 1) * N := by
          calc _ ≤ (N + t - 1) / t * (2 * h) ^ e := by
                refine Nat.mul_le_mul_left _ ?_
                calc (h + 1) ^ (j + 2) ≤ (2 * h) ^ (j + 2) := Nat.pow_le_pow_left (by omega) _
                  _ ≤ (2 * h) ^ e := Nat.pow_le_pow_right (by omega) hj
            _ = 2 ^ e * ((N + t - 1) / t * t) := by rw [mul_pow, ← ht]; ring
            _ ≤ 2 ^ e * (2 * N) := by
                have h5 : N + t - 1 ≤ 2 * N := by omega
                exact Nat.mul_le_mul_left _ ((Nat.div_mul_le_self (N + t - 1) t).trans h5)
            _ = _ := by ring
        set y := (i + 1) ^ (j + 1) with hy
        have hy1 : 1 ≤ y := Nat.one_le_pow _ _ (by omega)
        have h2 : y + (i + 1) * y ≤ (i + 1 + 1) ^ (j + 2) := by
          calc y + (i + 1) * y = (i + 1 + 1) * y := by ring
            _ ≤ (i + 1 + 1) * (i + 1 + 1) ^ (j + 1) := by
                gcongr; rw [hy]; gcongr; omega
            _ = _ := by ring
        have h3 : (i + 1) ^ (j + 2) = (i + 1) * y := by rw [hy]; ring
        have h4 : 2 ^ (e + 1) ≤ 2 ^ (e + 1) * y := Nat.le_mul_of_pos_right _ hy1
        calc X * (h + 1) ^ (j + 2) * ((N + t - 1) / t)
              + (X * baseD e * (i + 1) ^ (j + 2) + X * y + 2 * (X * y)) * N
            = X * ((N + t - 1) / t * (h + 1) ^ (j + 2))
              + X * (baseD e * ((i + 1) * y) + 3 * y) * N := by rw [h3]; ring
          _ ≤ X * (2 ^ (e + 1) * y * N) + X * (baseD e * ((i + 1) * y) + 3 * y) * N := by
              exact Nat.add_le_add_right
                (Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _ h4))) _
          _ = X * baseD e * (y + (i + 1) * y) * N := by unfold baseD; ring
          _ ≤ X * baseD e * (i + 1 + 1) ^ (j + 2) * N := by gcongr
          _ = _ := by simp only [Nat.succ_eq_add_one]; rw [hX]; ring

end InterleavingConvexCurves
