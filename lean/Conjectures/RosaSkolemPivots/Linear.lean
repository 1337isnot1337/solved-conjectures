import Conjectures.RosaSkolemPivots.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# A linear bound for Rosa's conjecture at a hub

Formalization of `results/rosa-skolem-pivots/linear.md`.
-/

namespace RosaSkolemPivots

open Finset

/-! ## Rosa labellings -/

/-- Absolute difference of natural numbers. -/
def adiff (a b : ℕ) : ℕ := a - b + (b - a)

/-- The difference on edge `e ∈ {0,1,2}` of triangle `k`. -/
def edgeDiff (par f : ℕ → ℕ) (k e : ℕ) : ℕ :=
  if e = 0 then adiff (f (par k)) (f (2 * k + 1))
  else if e = 1 then adiff (f (par k)) (f (2 * k + 2))
  else adiff (f (2 * k + 1)) (f (2 * k + 2))

/-- The largest label allowed: `3n` (graceful) or `3n+1` (near-graceful). -/
def rosaTop (n : ℕ) : ℕ := if n % 4 = 0 ∨ n % 4 = 1 then 3 * n else 3 * n + 1

/-- Rosa's predicted differences: `1..3n` for `n ≡ 0,1 (mod 4)`, otherwise
`1..3n-1` and `3n+1`. -/
def rosaTarget (n : ℕ) : Finset ℕ :=
  if n % 4 = 0 ∨ n % 4 = 1 then Icc 1 (3 * n) else insert (3 * n + 1) (Icc 1 (3 * n - 1))

/-- A graceful (`n ≡ 0,1 mod 4`) or near-graceful (`n ≡ 2,3 mod 4`) labelling of
the cactus `par` of order `n`: injective vertex labels in `0..rosaTop n`, and
the map from the `3n` edges to their label differences is a bijection onto
`rosaTarget n` (every predicted difference occurs exactly once). -/
structure IsRosaLabelling (n : ℕ) (par f : ℕ → ℕ) : Prop where
  inj : Set.InjOn f (Set.Iic (2 * n))
  le_top : ∀ w ≤ 2 * n, f w ≤ rosaTop n
  diffs : (range n ×ˢ range 3).image (fun p => edgeDiff par f p.1 p.2) = rosaTarget n
  diffs_inj : Set.InjOn (fun p : ℕ × ℕ => edgeDiff par f p.1 p.2) (range n ×ˢ range 3 : Finset _)

/-- The allowed positions as a finset. -/
def allowedSet (n : ℕ) (hooked : Bool) : Finset ℕ :=
  if hooked then insert (2 * n + 1) (Icc 1 (2 * n - 1)) else Icc 1 (2 * n)

lemma mem_allowedSet {n : ℕ} {h : Bool} {p : ℕ} (hn : 1 ≤ n) :
    p ∈ allowedSet n h ↔ Allowed n h p := by
  unfold allowedSet Allowed
  cases h
  · simp
  · simp; omega

namespace SkolemSeq

variable {n : ℕ} (S : SkolemSeq n)

lemma positions_eq (hn : 1 ≤ n) :
    (Icc 1 n).image S.a ∪ (Icc 1 n).image (fun i => S.a i + i) = allowedSet n S.hooked := by
  have hAcard : (allowedSet n S.hooked).card = 2 * n := by
    unfold allowedSet; split
    · rw [card_insert_of_notMem (by simp)]; simp; omega
    · simp
  have hL : ((Icc 1 n).image S.a).card = n := by
    rw [card_image_of_injOn (fun i hi j hj h => S.left_inj i hi j hj h)]; simp
  have hR : ((Icc 1 n).image (fun i => S.a i + i)).card = n := by
    rw [card_image_of_injOn (fun i hi j hj h => S.right_inj i hi j hj h)]; simp
  have hdisj : Disjoint ((Icc 1 n).image S.a) ((Icc 1 n).image (fun i => S.a i + i)) := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    simp only [mem_image] at hpL hpR
    obtain ⟨i, hi, rfl⟩ := hpL
    obtain ⟨j, hj, hji⟩ := hpR
    exact S.left_ne_right i hi j hj hji.symm
  have hsub : (Icc 1 n).image S.a ∪ (Icc 1 n).image (fun i => S.a i + i) ⊆
      allowedSet n S.hooked := by
    intro p hp
    rw [mem_allowedSet hn]
    rcases mem_union.1 hp with hp | hp
    · simp only [mem_image] at hp; obtain ⟨i, hi, rfl⟩ := hp; exact S.left_ok i hi
    · simp only [mem_image] at hp; obtain ⟨i, hi, rfl⟩ := hp; exact S.right_ok i hi
  exact eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj]; omega)

end SkolemSeq

/-- The three differences of index `i`. -/
def diffSet (n : ℕ) (S : SkolemSeq n) (i : ℕ) : Finset ℕ := {i, n + S.a i, n + S.a i + i}

lemma biUnion_diffSet {n : ℕ} (S : SkolemSeq n) (hn : 1 ≤ n) :
    (Icc 1 n).biUnion (diffSet n S) = rosaTarget n := by
  have hpos := S.positions_eq hn
  ext x
  simp only [mem_biUnion, diffSet, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, hi, hx⟩
    have hiI := mem_Icc.1 hi
    have hL : S.a i ∈ allowedSet n S.hooked := hpos ▸ mem_union_left _ (mem_image_of_mem _ hi)
    have hR : S.a i + i ∈ allowedSet n S.hooked :=
      hpos ▸ mem_union_right _ (mem_image_of_mem (fun i => S.a i + i) hi)
    unfold allowedSet at hL hR
    unfold rosaTarget
    cases hh : S.hooked
    · have := S.ordinary_mod hn hh
      simp only [hh, mem_Icc, Bool.false_eq_true, ↓reduceIte] at hL hR
      simp only [this, ↓reduceIte, mem_Icc]; omega
    · have := S.hooked_mod hn hh
      have h' : ¬ (n % 4 = 0 ∨ n % 4 = 1) := by omega
      simp only [hh, ↓reduceIte, mem_insert, mem_Icc] at hL hR
      simp only [h', ↓reduceIte, mem_insert, mem_Icc]; omega
  · intro hx
    have cover : ∀ p ∈ allowedSet n S.hooked, ∃ i ∈ Icc 1 n, n + p = n + S.a i ∨ n + p = n + S.a i + i := by
      intro p hp
      rw [← hpos, mem_union, mem_image, mem_image] at hp
      rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact ⟨i, hi, Or.inl rfl⟩
      · exact ⟨i, hi, Or.inr (by ring)⟩
    by_cases hxn : x ≤ n
    · refine ⟨x, ?_, Or.inl rfl⟩
      unfold rosaTarget at hx
      split at hx <;> simp at hx <;> simp [mem_Icc] <;> omega
    · obtain ⟨i, hi, h⟩ := cover (x - n) (by
        unfold rosaTarget at hx; unfold allowedSet
        cases hh : S.hooked
        · have := S.ordinary_mod hn hh
          simp only [this, ↓reduceIte, mem_Icc] at hx; simp; omega
        · have := S.hooked_mod hn hh
          have h' : ¬ (n % 4 = 0 ∨ n % 4 = 1) := by omega
          simp only [h', ↓reduceIte, mem_insert, mem_Icc] at hx; simp; omega)
      exact ⟨i, hi, by omega⟩

lemma card_rosaTarget (n : ℕ) (hn : 1 ≤ n) : (rosaTarget n).card = 3 * n := by
  unfold rosaTarget; split
  · simp
  · rw [card_insert_of_notMem (by simp)]; simp; omega

/-- **Rosa labellings from translated base triples.** If every triangle carries a
translate of one of the two base triples of its own index, the indices are
distinct, and the labels are injective and bounded, the labelling is Rosa's. -/
theorem rosa_of_translates {n : ℕ} (S : SkolemSeq n) (hn : 1 ≤ n) (par : ℕ → ℕ)
    (f σ : ℕ → ℕ) (hf : Set.InjOn f (Set.Iic (2 * n))) (htop : ∀ w ≤ 2 * n, f w ≤ rosaTop n)
    (hσ : Set.InjOn σ (Set.Iio n)) (hσr : ∀ k < n, σ k ∈ Icc 1 n)
    (htri : ∀ k < n, ∃ c X Y : ℕ,
      ((X = n + S.a (σ k) ∧ Y = n + S.a (σ k) + σ k) ∨ (X = σ k ∧ Y = n + S.a (σ k) + σ k)) ∧
      ((f (par k) = c ∧ f (2 * k + 1) = c + X ∧ f (2 * k + 2) = c + Y) ∨
        (f (par k) = c + Y ∧ f (2 * k + 1) = c ∧ f (2 * k + 2) = c + X))) :
    IsRosaLabelling n par f := by
  classical
  have hslot : ∀ k < n, (range 3).image (edgeDiff par f k) = diffSet n S (σ k) := by
    intro k hk
    obtain ⟨c, X, Y, hXY, harr⟩ := htri k hk
    have hi := mem_Icc.1 (hσr k hk)
    have ha := S.a_pos (hσr k hk)
    ext d
    simp only [mem_image, mem_range, diffSet, mem_insert, mem_singleton]
    constructor
    · rintro ⟨e, he, rfl⟩
      interval_cases e <;> simp only [edgeDiff, adiff] <;> norm_num <;>
        rcases hXY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases harr with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> omega
    · intro hd
      rcases hXY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases harr with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;>
        rcases hd with rfl | rfl | rfl
      all_goals first
        | exact ⟨0, by omega, by simp [edgeDiff, adiff]; omega⟩
        | exact ⟨1, by omega, by simp [edgeDiff, adiff]; omega⟩
        | exact ⟨2, by omega, by simp [edgeDiff, adiff]; omega⟩
  have hσimg : (range n).image σ = Icc 1 n := by
    apply eq_of_subset_of_card_le
    · intro i hi; simp only [mem_image, mem_range] at hi; obtain ⟨k, hk, rfl⟩ := hi; exact hσr k hk
    · rw [card_image_of_injOn (fun x hx y hy h => hσ (by simpa using hx) (by simpa using hy) h)]
      simp
  have himg : (range n ×ˢ range 3).image (fun p => edgeDiff par f p.1 p.2) = rosaTarget n := by
    rw [← biUnion_diffSet S hn, ← hσimg]
    ext d
    simp only [mem_image, mem_product, mem_range, mem_biUnion, Prod.exists]
    constructor
    · rintro ⟨k, e, ⟨hk, he⟩, rfl⟩
      exact ⟨σ k, ⟨k, hk, rfl⟩, hslot k hk ▸ mem_image_of_mem _ (mem_range.2 he)⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, hd⟩
      rw [← hslot k hk, mem_image] at hd
      obtain ⟨e, he, rfl⟩ := hd
      exact ⟨k, e, ⟨hk, mem_range.1 he⟩, rfl⟩
  refine ⟨hf, htop, himg, ?_⟩
  apply injOn_of_card_image_eq
  rw [himg, card_rosaTarget n hn, card_product]; simp; ring

/-! ## Langford sequences and Simpson's theorem -/

/-- A Langford sequence of defect `d` and length `L` (ordinary or hooked): for
each index `d ≤ j ≤ d+L-1` two allowed positions `a j < a j + j` in
`1..2L` (or `1..2L-1, 2L+1` when hooked), all distinct. -/
structure LangfordSeq (d L : ℕ) where
  hooked : Bool
  a : ℕ → ℕ
  left_ok : ∀ j ∈ Icc d (d + L - 1), Allowed L hooked (a j)
  right_ok : ∀ j ∈ Icc d (d + L - 1), Allowed L hooked (a j + j)
  left_inj : ∀ i ∈ Icc d (d + L - 1), ∀ j ∈ Icc d (d + L - 1), a i = a j → i = j
  right_inj : ∀ i ∈ Icc d (d + L - 1), ∀ j ∈ Icc d (d + L - 1), a i + i = a j + j → i = j
  left_ne_right : ∀ i ∈ Icc d (d + L - 1), ∀ j ∈ Icc d (d + L - 1), a i ≠ a j + j

/-- The existence half of **Simpson's theorem** (J. E. Simpson, Discrete Math. 44
(1983), in the form of Dyer et al., Theorem 2.2), restricted to `L ≥ 2d - 1`.
This published result is used as an explicit hypothesis. -/
def SimpsonExistence : Prop :=
  ∀ d L : ℕ, 1 ≤ d → 2 * d - 1 ≤ L →
    (((d % 2 = 1 ∧ (L % 4 = 0 ∨ L % 4 = 1)) ∨ (d % 2 = 0 ∧ (L % 4 = 0 ∨ L % 4 = 3))) →
      ∃ La : LangfordSeq d L, La.hooked = false) ∧
    (((d % 2 = 1 ∧ (L % 4 = 2 ∨ L % 4 = 3)) ∨ (d % 2 = 0 ∧ (L % 4 = 1 ∨ L % 4 = 2))) →
      ∃ La : LangfordSeq d L, La.hooked = true)

namespace LangfordSeq

variable {d L : ℕ} (La : LangfordSeq d L)

/-- Every allowed position is occupied. -/
lemma cover (hL : 1 ≤ L) (hd : 1 ≤ d) (p : ℕ) (hp : Allowed L La.hooked p) :
    ∃ j ∈ Icc d (d + L - 1), La.a j = p ∨ La.a j + j = p := by
  classical
  have hAcard : (allowedSet L La.hooked).card = 2 * L := by
    unfold allowedSet; split
    · rw [card_insert_of_notMem (by simp)]; simp; omega
    · simp
  have hIcard : (Icc d (d + L - 1)).card = L := by simp; omega
  have hLc : ((Icc d (d + L - 1)).image La.a).card = L := by
    rw [card_image_of_injOn (fun i hi j hj h => La.left_inj i hi j hj h), hIcard]
  have hRc : ((Icc d (d + L - 1)).image (fun i => La.a i + i)).card = L := by
    rw [card_image_of_injOn (fun i hi j hj h => La.right_inj i hi j hj h), hIcard]
  have hdisj : Disjoint ((Icc d (d + L - 1)).image La.a)
      ((Icc d (d + L - 1)).image (fun i => La.a i + i)) := by
    rw [Finset.disjoint_left]
    intro q hqL hqR
    simp only [mem_image] at hqL hqR
    obtain ⟨i, hi, rfl⟩ := hqL
    obtain ⟨j, hj, hji⟩ := hqR
    exact La.left_ne_right i hi j hj hji.symm
  have hsub : (Icc d (d + L - 1)).image La.a ∪ (Icc d (d + L - 1)).image (fun i => La.a i + i) ⊆
      allowedSet L La.hooked := by
    intro q hq
    rw [mem_allowedSet hL]
    rcases mem_union.1 hq with hq | hq
    · simp only [mem_image] at hq; obtain ⟨i, hi, rfl⟩ := hq; exact La.left_ok i hi
    · simp only [mem_image] at hq; obtain ⟨i, hi, rfl⟩ := hq; exact La.right_ok i hi
  have heq := eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj]; omega)
  have : p ∈ allowedSet L La.hooked := (mem_allowedSet hL).2 hp
  rw [← heq, mem_union, mem_image, mem_image] at this
  rcases this with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
  · exact ⟨j, hj, Or.inl h⟩
  · exact ⟨j, hj, Or.inr h⟩

end LangfordSeq

/-! ## Step 1: the explicit prefix

Everything is expressed through `s`, with `h = 2s+1` and `t = 5h+s = 11s+5`. -/

/-- Smaller block of block pair `g`: blocks `0,1,4,8,2`. -/
def blkB (g : ℕ) : ℕ := if g = 0 then 0 else if g = 1 then 1 else if g = 2 then 4 else if g = 3 then 8 else 2
/-- Larger block of block pair `g`: blocks `3,5,6,9,7`. -/
def blkA (g : ℕ) : ℕ := if g = 0 then 3 else if g = 1 then 5 else if g = 2 then 6 else if g = 3 then 9 else 7

/-- `2u mod h` for `u < h = 2s+1`. -/
def off2 (s u : ℕ) : ℕ := if u ≤ s then 2 * u else 2 * u - (2 * s + 1)

/-- Offsets `β = b₀h + u` and `α = a₀h + (2u mod h)` of the step-1 pair `(g,u)`. -/
def beta (s g u : ℕ) : ℕ := blkB g * (2 * s + 1) + u
def alpha (s g u : ℕ) : ℕ := blkA g * (2 * s + 1) + off2 s u
/-- Index `α - β` of the step-1 pair `(g,u)`. -/
def enc (s g u : ℕ) : ℕ := alpha s g u - beta s g u

/-- Valid step-1 codes. -/
def Code (s g u : ℕ) : Prop := g ≤ 4 ∧ u ≤ 2 * s

lemma code_cases {s g u : ℕ} (hc : Code s g u) : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by
  unfold Code at hc; omega

lemma beta_lt_alpha {s g u : ℕ} (hc : Code s g u) :
    beta s g u < alpha s g u ∧ alpha s g u < 10 * (2 * s + 1) := by
  have := hc.2
  rcases code_cases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [beta, alpha, blkA, blkB, off2] <;> norm_num <;> split_ifs <;> omega

lemma enc_eq {s g u : ℕ} (hc : Code s g u) : enc s g u + beta s g u = alpha s g u := by
  have := beta_lt_alpha hc; unfold enc; omega

lemma enc_range {s g u : ℕ} (hc : Code s g u) : s + 1 ≤ enc s g u ∧ enc s g u ≤ 11 * s + 5 := by
  have := hc.2
  unfold enc
  rcases code_cases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [beta, alpha, blkA, blkB, off2] <;> norm_num <;> split_ifs <;> omega

/-- The offsets of distinct step-1 pairs are distinct. -/
lemma offsets_distinct {s g u g' u' : ℕ} (hc : Code s g u) (hc' : Code s g' u')
    (hne : ¬ (g = g' ∧ u = u')) :
    alpha s g u ≠ alpha s g' u' ∧ beta s g u ≠ beta s g' u' ∧ alpha s g u ≠ beta s g' u' := by
  have := hc.2; have := hc'.2
  rcases code_cases hc with rfl | rfl | rfl | rfl | rfl <;>
  rcases code_cases hc' with rfl | rfl | rfl | rfl | rfl <;>
    simp only [beta, alpha, blkA, blkB, off2] at hne ⊢ <;> norm_num at hne ⊢ <;>
    split_ifs <;> omega

lemma alpha_ne_beta {s g u g' u' : ℕ} (hc : Code s g u) (hc' : Code s g' u') :
    alpha s g u ≠ beta s g' u' := by
  by_cases h : g = g' ∧ u = u'
  · obtain ⟨rfl, rfl⟩ := h; exact (beta_lt_alpha hc).1.ne'
  · exact (offsets_distinct hc hc' h).2.2

lemma enc_inj {s g u g' u' : ℕ} (hc : Code s g u) (hc' : Code s g' u')
    (h : enc s g u = enc s g' u') : g = g' ∧ u = u' := by
  have := hc.2; have := hc'.2
  unfold enc at h
  rcases code_cases hc with rfl | rfl | rfl | rfl | rfl <;>
  rcases code_cases hc' with rfl | rfl | rfl | rfl | rfl <;>
    simp only [beta, alpha, blkA, blkB, off2] at h ⊢ <;> norm_num at h ⊢ <;>
    split_ifs at h <;> omega

lemma enc_surj {s i : ℕ} (hi : s + 1 ≤ i) (hi' : i ≤ 11 * s + 5) :
    ∃ g u, Code s g u ∧ enc s g u = i := by
  have key : ∀ G g, (G = 1 ∧ g = 3 ∨ G = 2 ∧ g = 2 ∨ G = 3 ∧ g = 0 ∨ G = 4 ∧ g = 1 ∨
      G = 5 ∧ g = 4) → G * (2 * s + 1) ≤ i + s → i ≤ G * (2 * s + 1) + s →
      ∃ g u, Code s g u ∧ enc s g u = i := by
    intro G g hG h1 h2
    by_cases hb : G * (2 * s + 1) ≤ i
    · refine ⟨g, i - G * (2 * s + 1), ?_, ?_⟩
      · unfold Code; omega
      · unfold enc
        rcases hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [beta, alpha, blkA, blkB, off2] <;> norm_num <;> split_ifs <;> omega
    · refine ⟨g, i + (2 * s + 1) - G * (2 * s + 1), ?_, ?_⟩
      · unfold Code; omega
      · unfold enc
        rcases hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [beta, alpha, blkA, blkB, off2] <;> norm_num <;> split_ifs <;> omega
  by_cases h1 : i ≤ 3 * s + 1
  · exact key 1 3 (by omega) (by omega) (by omega)
  by_cases h2 : i ≤ 5 * s + 2
  · exact key 2 2 (by omega) (by omega) (by omega)
  by_cases h3 : i ≤ 7 * s + 3
  · exact key 3 0 (by omega) (by omega) (by omega)
  by_cases h4 : i ≤ 9 * s + 4
  · exact key 4 1 (by omega) (by omega) (by omega)
  · exact key 5 4 (by omega) (by omega) (by omega)

/-- Decoding a step-1 index into its code `(g, u)`. -/
noncomputable def dec (s i : ℕ) : ℕ × ℕ :=
  if h : s + 1 ≤ i ∧ i ≤ 11 * s + 5 then
    (Classical.choose (enc_surj h.1 h.2), Classical.choose (Classical.choose_spec (enc_surj h.1 h.2)))
  else (0, 0)

lemma dec_spec {s i : ℕ} (hi : s + 1 ≤ i) (hi' : i ≤ 11 * s + 5) :
    Code s (dec s i).1 (dec s i).2 ∧ enc s (dec s i).1 (dec s i).2 = i := by
  unfold dec
  rw [dite_eq_left ⟨hi, hi'⟩]
  exact Classical.choose_spec (Classical.choose_spec (enc_surj hi hi'))

lemma dec_enc {s g u : ℕ} (hc : Code s g u) : dec s (enc s g u) = (g, u) := by
  have hr := enc_range hc
  have := dec_spec hr.1 hr.2
  have := enc_inj this.1 hc this.2
  exact Prod.ext this.1 this.2

/-! ## The full sequence of order `n` -/

/-- Left positions of the full sequence: step 2 (a Skolem sequence of order `s`
shifted by `10h`) for indices `1..s`, step 1 for `s+1..t`, step 3 (a Langford
sequence shifted by `2t`) for `t+1..n`. -/
noncomputable def fullA (s : ℕ) (Sk La : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ s then 20 * s + 10 + Sk i
  else if i ≤ 11 * s + 5 then 20 * s + 10 - alpha s (dec s i).1 (dec s i).2
  else 22 * s + 10 + La i

lemma fullA_step1 {s : ℕ} {Sk La : ℕ → ℕ} {i : ℕ} (hi : s + 1 ≤ i) (hi' : i ≤ 11 * s + 5) :
    fullA s Sk La i = 20 * s + 10 - alpha s (dec s i).1 (dec s i).2 ∧
      fullA s Sk La i + i = 20 * s + 10 - beta s (dec s i).1 (dec s i).2 ∧
      1 ≤ fullA s Sk La i ∧ fullA s Sk La i + i ≤ 20 * s + 10 := by
  have hd := dec_spec hi hi'
  have he := enc_eq hd.1
  have hb := beta_lt_alpha hd.1
  unfold fullA
  rw [ite_eq_right (by omega), ite_eq_left hi']
  omega

lemma fullA_enc {s : ℕ} {Sk La : ℕ → ℕ} {g u : ℕ} (hc : Code s g u) :
    fullA s Sk La (enc s g u) = 20 * s + 10 - alpha s g u ∧
      fullA s Sk La (enc s g u) + enc s g u = 20 * s + 10 - beta s g u := by
  have hr := enc_range hc
  have := fullA_step1 (Sk := Sk) (La := La) hr.1 hr.2
  rw [dec_enc hc] at this
  exact ⟨this.1, this.2.1⟩

/-- Distinctness of positions of the full sequence: position `fullA i + e·i` with
`e ∈ {0,1}` determines both `i` and `e`. -/
lemma fullA_inj_aux {n s : ℕ} (hs : 1 ≤ s) (Sk : SkolemSeq s)
    (hSk : Sk.hooked = false) (La : LangfordSeq (11 * s + 6) (n - (11 * s + 5)))
    (e e' : ℕ) (he : e ≤ 1) (he' : e' ≤ 1) {i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j)
    (hjn : j ≤ n) (h : fullA s Sk.a La.a i + e * i = fullA s Sk.a La.a j + e' * j) :
    i = j ∧ e = e' := by
  have reg : ∀ k, 1 ≤ k → k ≤ n → ∀ c ≤ 1,
      (k ≤ s → 20 * s + 11 ≤ fullA s Sk.a La.a k + c * k ∧
        fullA s Sk.a La.a k + c * k ≤ 22 * s + 10) ∧
      (s + 1 ≤ k → k ≤ 11 * s + 5 → 1 ≤ fullA s Sk.a La.a k + c * k ∧
        fullA s Sk.a La.a k + c * k ≤ 20 * s + 10) ∧
      (11 * s + 5 < k → 22 * s + 11 ≤ fullA s Sk.a La.a k + c * k) := by
    intro k hk1 hkn c hc
    refine ⟨fun hk => ?_, fun hk hk' => ?_, fun hk => ?_⟩
    · have h1 := SkolemSeq.allowed_ord (hSk ▸ Sk.left_ok k (mem_Icc.2 ⟨hk1, hk⟩))
      have h2 := SkolemSeq.allowed_ord (hSk ▸ Sk.right_ok k (mem_Icc.2 ⟨hk1, hk⟩))
      unfold fullA; rw [ite_eq_left hk]
      interval_cases c <;> omega
    · have := fullA_step1 (Sk := Sk.a) (La := La.a) hk hk'
      interval_cases c <;> omega
    · have := SkolemSeq.allowed_bounds (La.left_ok k (mem_Icc.2 ⟨by omega, by omega⟩))
      unfold fullA; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      interval_cases c <;> omega
  have ri := reg i hi1 hin e he
  have rj := reg j hj1 hjn e' he'
  by_cases h1 : i ≤ s
  · by_cases h1' : j ≤ s
    · have hi' : i ∈ Icc 1 s := mem_Icc.2 ⟨hi1, h1⟩
      have hj' : j ∈ Icc 1 s := mem_Icc.2 ⟨hj1, h1'⟩
      unfold fullA at h; rw [ite_eq_left h1, ite_eq_left h1'] at h
      interval_cases e <;> interval_cases e'
      · exact ⟨Sk.left_inj i hi' j hj' (by omega), rfl⟩
      · exact absurd (by omega) (Sk.left_ne_right i hi' j hj')
      · exact absurd (by omega) (Sk.left_ne_right j hj' i hi')
      · exact ⟨Sk.right_inj i hi' j hj' (by omega), rfl⟩
    · by_cases h2' : j ≤ 11 * s + 5
      · have := ri.1 h1; have := rj.2.1 (by omega) h2'; omega
      · have := ri.1 h1; have := rj.2.2 (by omega); omega
  by_cases h2 : i ≤ 11 * s + 5
  · by_cases h1' : j ≤ s
    · have := ri.2.1 (by omega) h2; have := rj.1 h1'; omega
    by_cases h2' : j ≤ 11 * s + 5
    · have di := dec_spec (s := s) (i := i) (by omega) h2
      have dj := dec_spec (s := s) (i := j) (by omega) h2'
      have fi := fullA_step1 (Sk := Sk.a) (La := La.a) (show s + 1 ≤ i by omega) h2
      have fj := fullA_step1 (Sk := Sk.a) (La := La.a) (show s + 1 ≤ j by omega) h2'
      have hba := beta_lt_alpha di.1
      have hba' := beta_lt_alpha dj.1
      by_cases hsame : (dec s i).1 = (dec s j).1 ∧ (dec s i).2 = (dec s j).2
      · have : i = j := by rw [← di.2, ← dj.2, hsame.1, hsame.2]
        subst this
        refine ⟨rfl, ?_⟩
        interval_cases e <;> interval_cases e' <;> omega
      · have od := offsets_distinct di.1 dj.1 hsame
        have od' := alpha_ne_beta dj.1 di.1
        interval_cases e <;> interval_cases e' <;> simp at h <;> omega
    · have := ri.2.1 (by omega) h2; have := rj.2.2 (by omega); omega
  · by_cases h2' : j ≤ 11 * s + 5
    · by_cases h1' : j ≤ s
      · have := ri.2.2 (by omega); have := rj.1 h1'; omega
      · have := ri.2.2 (by omega); have := rj.2.1 (by omega) h2'; omega
    · have hi' : i ∈ Icc (11 * s + 6) (11 * s + 6 + (n - (11 * s + 5)) - 1) :=
        mem_Icc.2 ⟨by omega, by omega⟩
      have hj' : j ∈ Icc (11 * s + 6) (11 * s + 6 + (n - (11 * s + 5)) - 1) :=
        mem_Icc.2 ⟨by omega, by omega⟩
      unfold fullA at h; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega),
        ite_eq_right h2'] at h
      interval_cases e <;> interval_cases e'
      · exact ⟨La.left_inj i hi' j hj' (by omega), rfl⟩
      · exact absurd (by omega) (La.left_ne_right i hi' j hj')
      · exact absurd (by omega) (La.left_ne_right j hj' i hi')
      · exact ⟨La.right_inj i hi' j hj' (by omega), rfl⟩

/-- The full Skolem sequence of order `n ≥ 3t+1` built from steps 1–3. -/
noncomputable def fullSeq (n s : ℕ) (hs : 1 ≤ s) (hn : 33 * s + 16 ≤ n) (Sk : SkolemSeq s)
    (hSk : Sk.hooked = false) (La : LangfordSeq (11 * s + 6) (n - (11 * s + 5))) :
    SkolemSeq n where
  hooked := La.hooked
  a := fullA s Sk.a La.a
  left_ok := by
    intro i hi
    have hi' := mem_Icc.1 hi
    by_cases h1 : i ≤ s
    · have := Sk.left_ok i (mem_Icc.2 ⟨hi'.1, h1⟩)
      rw [hSk] at this
      have := SkolemSeq.allowed_ord this
      unfold fullA; rw [ite_eq_left h1]; unfold Allowed; split <;> omega
    by_cases h2 : i ≤ 11 * s + 5
    · have := fullA_step1 (Sk := Sk.a) (La := La.a) (by omega) h2
      unfold Allowed; split <;> omega
    · have := La.left_ok i (mem_Icc.2 ⟨by omega, by omega⟩)
      unfold fullA; rw [ite_eq_right h1, ite_eq_right h2]
      unfold Allowed at this ⊢; split at this <;> simp_all <;> omega
  right_ok := by
    intro i hi
    have hi' := mem_Icc.1 hi
    by_cases h1 : i ≤ s
    · have := Sk.right_ok i (mem_Icc.2 ⟨hi'.1, h1⟩)
      rw [hSk] at this
      have := SkolemSeq.allowed_ord this
      unfold fullA; rw [ite_eq_left h1]; unfold Allowed; split <;> omega
    by_cases h2 : i ≤ 11 * s + 5
    · have := fullA_step1 (Sk := Sk.a) (La := La.a) (by omega) h2
      unfold Allowed; split <;> omega
    · have := La.right_ok i (mem_Icc.2 ⟨by omega, by omega⟩)
      unfold fullA; rw [ite_eq_right h1, ite_eq_right h2]
      unfold Allowed at this ⊢; split at this <;> simp_all <;> omega
  left_inj := by
    intro i hi j hj h
    have hi' := mem_Icc.1 hi; have hj' := mem_Icc.1 hj
    exact (fullA_inj_aux hs Sk hSk La 0 0 (by norm_num) (by norm_num) hi'.1 hi'.2 hj'.1 hj'.2
      (by simpa using h)).1
  right_inj := by
    intro i hi j hj h
    have hi' := mem_Icc.1 hi; have hj' := mem_Icc.1 hj
    exact (fullA_inj_aux hs Sk hSk La 1 1 (by norm_num) (by norm_num) hi'.1 hi'.2 hj'.1 hj'.2
      (by simpa using h)).1
  left_ne_right := by
    intro i hi j hj h
    have hi' := mem_Icc.1 hi; have hj' := mem_Icc.1 hj
    have := fullA_inj_aux hs Sk hSk La 0 1 (by norm_num) (by norm_num) hi'.1 hi'.2 hj'.1 hj'.2 (by simpa using h)
    omega

/-! ## Choosing working pairs -/

/-- **Selection.** Among `N` candidates with distinct identities and pairwise
disjoint requests, if `|W| + |U| < N` some candidate avoids `W` and has a
request disjoint from `U`. -/
lemma select_good (N : ℕ) (idx : ℕ → ℕ) (req : ℕ → Finset ℕ)
    (hidx : Set.InjOn idx (range N : Finset ℕ))
    (hreq : ∀ a < N, ∀ b < N, a ≠ b → Disjoint (req a) (req b)) (W U : Finset ℕ)
    (hcount : W.card + U.card < N) : ∃ a < N, idx a ∉ W ∧ Disjoint (req a) U := by
  classical
  by_contra hcon
  push Not at hcon
  set B1 := (range N).filter (fun a => idx a ∈ W)
  set B2 := (range N).filter (fun a => idx a ∉ W)
  have h1 : B1.card ≤ W.card := by
    refine card_le_card_of_injOn idx (fun a ha => ?_) (fun a ha b hb h => ?_)
    · exact (mem_filter.1 (mem_coe.1 ha)).2
    · simp only [B1, coe_filter] at ha hb
      exact hidx (by simpa using ha.1) (by simpa using hb.1) h
  have hex : ∀ a ∈ B2, ∃ x, x ∈ req a ∧ x ∈ U := by
    intro a ha
    simp only [B2, mem_filter, mem_range] at ha
    have := hcon a ha.1 ha.2
    rw [Finset.not_disjoint_iff] at this
    exact this
  choose! g hg1 hg2 using hex
  have h2 : B2.card ≤ U.card := by
    refine card_le_card_of_injOn g (fun a ha => hg2 a ha) (fun a ha b hb h => ?_)
    by_contra hne
    have ha' := ha; have hb' := hb
    simp only [B2, coe_filter, mem_range] at ha' hb'
    exact Finset.disjoint_left.1 (hreq a ha'.1 b hb'.1 hne) (hg1 a ha) (h ▸ hg1 b hb)
  have h3 : (range N).card ≤ B1.card + B2.card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  simp at h3
  omega

/-- Inverse of doubling modulo `h = 2s+1`. -/
def half (s u : ℕ) : ℕ := if u % 2 = 0 then u / 2 else (u + 2 * s + 1) / 2

lemma half_spec {s u : ℕ} (hu : u ≤ 2 * s) : half s u ≤ 2 * s ∧ off2 s (half s u) = u := by
  unfold half off2; split_ifs <;> omega

/-- Candidate working pairs at a low parent label `ℓ`. -/
def cand (s ℓ u : ℕ) : ℕ × ℕ :=
  if ℓ ≤ 12 * s + 5 then (0, u)
  else if ℓ < 14 * s + 6 then (if ℓ - (12 * s + 5) ≤ u then (0, u) else (1, half s u))
  else if ℓ = 14 * s + 6 then (1, u)
  else if ℓ < 16 * s + 7 then (if ℓ - (14 * s + 6) ≤ u then (1, u) else (2, half s u))
  else if ℓ ≤ 20 * s + 9 then (2, u)
  else if ℓ < 22 * s + 10 then (if ℓ - (20 * s + 9) ≤ u then (2, u) else (3, half s u))
  else (3, u)

lemma cand_spec {s ℓ u : ℕ} (hl : 10 * s + 4 ≤ ℓ) (hl' : ℓ ≤ 28 * s + 13) (hu : u ≤ 2 * s) :
    Code s (cand s ℓ u).1 (cand s ℓ u).2 ∧ ℓ ≤ beta s (cand s ℓ u).1 (cand s ℓ u).2 + 12 * s + 5 ∧
      alpha s (cand s ℓ u).1 (cand s ℓ u).2 + 2 * s + 1 ≤ ℓ := by
  have hh := half_spec hu
  unfold cand
  generalize half s u = v at hh ⊢
  unfold off2 at hh
  split_ifs <;> simp only [Code, beta, alpha, blkA, blkB, off2] <;> norm_num <;>
    split_ifs at hh ⊢ <;> omega

lemma cand_inj {s ℓ u u' : ℕ} (hu : u ≤ 2 * s) (hu' : u' ≤ 2 * s) (h : cand s ℓ u = cand s ℓ u') :
    u = u' := by
  have hh := half_spec hu
  have hh' := half_spec hu'
  unfold cand at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> try omega
  all_goals rw [← hh.2, ← hh'.2, h.2]

/-! ## The prefix properties used by the attachment process -/

/-- Properties of the full sequence `S` used in the construction: the step-1
pairs at their codes, the step-2 positions, and the step-3 index `F x` whose
left position is `2t + x` for `1 ≤ x ≤ 5h`. -/
structure Prefix (n s : ℕ) (S : SkolemSeq n) (F : ℕ → ℕ) : Prop where
  hs : 1 ≤ s
  hn : 33 * s + 16 ≤ n
  step1 : ∀ g u, Code s g u → S.a (enc s g u) = 20 * s + 10 - alpha s g u ∧
    S.a (enc s g u) + enc s g u = 20 * s + 10 - beta s g u
  step2 : ∀ j ∈ Icc 1 s, 20 * s + 11 ≤ S.a j ∧ S.a j + j ≤ 22 * s + 10
  F_mem : ∀ x, 1 ≤ x → x ≤ 10 * s + 5 → F x ∈ Icc (11 * s + 6) n ∧ S.a (F x) = 22 * s + 10 + x

lemma Prefix.F_inj {n s : ℕ} {S : SkolemSeq n} {F : ℕ → ℕ} (P : Prefix n s S F) {x y : ℕ}
    (hx : 1 ≤ x) (hx' : x ≤ 10 * s + 5) (hy : 1 ≤ y) (hy' : y ≤ 10 * s + 5) (h : F x = F y) :
    x = y := by
  have a := (P.F_mem x hx hx').2
  have b := (P.F_mem y hy hy').2
  rw [h] at a; omega

lemma prefix_exists (n s : ℕ) (hs : 1 ≤ s) (hn : 33 * s + 16 ≤ n) (Sk : SkolemSeq s)
    (hSk : Sk.hooked = false) (La : LangfordSeq (11 * s + 6) (n - (11 * s + 5))) :
    ∃ F, Prefix n s (fullSeq n s hs hn Sk hSk La) F := by
  have hcov : ∀ x, 1 ≤ x → x ≤ 10 * s + 5 →
      ∃ j, j ∈ Icc (11 * s + 6) n ∧ fullA s Sk.a La.a j = 22 * s + 10 + x := by
    intro x hx hx'
    obtain ⟨j, hj, h⟩ := La.cover (by omega) (by omega) x (by unfold Allowed; split <;> omega)
    have hj' := mem_Icc.1 hj
    have hj'' : j ∈ Icc (11 * s + 6) n := mem_Icc.2 ⟨hj'.1, by omega⟩
    refine ⟨j, hj'', ?_⟩
    unfold fullA; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  choose! F hF using hcov
  refine ⟨F, ⟨hs, hn, fun g u hc => fullA_enc hc, fun j hj => ?_, fun x hx hx' => hF x hx hx'⟩⟩
  have hj' := mem_Icc.1 hj
  have h1 := SkolemSeq.allowed_ord (hSk ▸ Sk.left_ok j hj)
  have h2 := SkolemSeq.allowed_ord (hSk ▸ Sk.right_ok j hj)
  show 20 * s + 11 ≤ fullA s Sk.a La.a j ∧ fullA s Sk.a La.a j + j ≤ 22 * s + 10
  unfold fullA; rw [ite_eq_left hj'.2]; omega

lemma exists_inj_into (A B : Finset ℕ) (h : A.card ≤ B.card) :
    ∃ e : ℕ → ℕ, Set.InjOn e A ∧ ∀ a ∈ A, e a ∈ B := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := B) (by simpa using h)
  refine ⟨fun a => if ha : a ∈ A then (emb ⟨a, ha⟩ : ℕ) else 0, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [mem_coe] at ha hb
    simp only [ha, hb, dite_true] at hab
    have := emb.injective (Subtype.ext hab)
    simpa using this
  · intro a ha
    simp only [ha, dite_true]
    exact (emb ⟨a, ha⟩).2

/-! ## The attachment process -/

section Greedy

open Classical

variable {n s : ℕ} {S : SkolemSeq n} {F : ℕ → ℕ} (par : ℕ → ℕ)

/-- Low labels consumed by a triangle with parent label `p` and new labels
`a1, a2`: the new low labels (high parent), or the indices of the two step-3
pairs released on empty vanes (low parent). -/
noncomputable def lowVals (n s : ℕ) (F : ℕ → ℕ) (p a1 a2 : ℕ) : Finset ℕ :=
  if n < p then {a1, a2} else {F (a1 - (n + 22 * s + 10)), F (a2 - (n + 22 * s + 10))}

/-- Low labels consumed by triangle `k`. -/
noncomputable def lowSet (n s : ℕ) (F par f : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  lowVals n s F (f (par k)) (f (2 * k + 1)) (f (2 * k + 2))

def LowCat (s ℓ : ℕ) : Prop := 10 * s + 4 ≤ ℓ ∧ ℓ ≤ 28 * s + 13
def HighCat (n s ℓ : ℕ) : Prop := n + 20 * s + 11 ≤ ℓ ∧ ℓ ≤ n + 32 * s + 15

/-- Labels `a1, a2` of a new triangle with parent label `p` using index `i`:
a translate of `{0, i, n+b}` at a high parent, or of `{0, n+a, n+b}` at a low
parent. -/
def StepVals (n s : ℕ) (S : SkolemSeq n) (p a1 a2 i : ℕ) : Prop :=
  (n < p ∧ p = a1 + (n + S.a i + i) ∧ a2 = a1 + i ∧ LowCat s a1 ∧ LowCat s a2) ∨
    (p ≤ n ∧ a1 = p + n + S.a i ∧ a2 = a1 + i ∧ n + 22 * s + 11 ≤ a1 ∧ a2 ≤ n + 32 * s + 15)

/-- The labels of the non-hub triangle `k` follow the construction. -/
def StepOK (n s : ℕ) (S : SkolemSeq n) (par f w : ℕ → ℕ) (k : ℕ) : Prop :=
  (∃ g u, Code s g u ∧ w k = enc s g u) ∧
    StepVals n s S (f (par k)) (f (2 * k + 1)) (f (2 * k + 2)) (w k)

/-- Occupied vanes: hub triangles with at least one triangle attached at a corner. -/
noncomputable def occ (n : ℕ) (par : ℕ → ℕ) : Finset ℕ :=
  (range n).filter (fun k => par k = 0 ∧ ∃ k' < n, par k' = 2 * k + 1 ∨ par k' = 2 * k + 2)

/-- Number of triangles avoiding the hub `0`. -/
noncomputable def pendants (n : ℕ) (par : ℕ → ℕ) : ℕ := ((range n).filter (fun k => par k ≠ 0)).card

/-- Invariant after processing the triangles `k < K`. -/
def GInv (n s : ℕ) (S : SkolemSeq n) (F par ov : ℕ → ℕ) (K : ℕ) (f w : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧
  (∀ k ∈ occ n par, f (2 * k + 1) = n + S.a (ov k) ∧ f (2 * k + 2) = n + S.a (ov k) + ov k) ∧
  (∀ k < K, par k ≠ 0 → StepOK n s S par f w k) ∧
  (∀ k < K, ∀ k' < K, par k ≠ 0 → par k' ≠ 0 → w k = w k' → k = k') ∧
  (∀ k < K, ∀ k' < K, par k ≠ 0 → par k' ≠ 0 → k ≠ k' →
    Disjoint (lowSet n s F par f k) (lowSet n s F par f k'))

lemma lowSet_congr {n s : ℕ} {F par f f' : ℕ → ℕ} {k : ℕ} (h0 : f (par k) = f' (par k))
    (h1 : f (2 * k + 1) = f' (2 * k + 1)) (h2 : f (2 * k + 2) = f' (2 * k + 2)) :
    lowSet n s F par f k = lowSet n s F par f' k := by
  unfold lowSet; rw [h0, h1, h2]

lemma stepOK_congr {n s : ℕ} {S : SkolemSeq n} {par f f' w w' : ℕ → ℕ} {k : ℕ}
    (h0 : f (par k) = f' (par k)) (h1 : f (2 * k + 1) = f' (2 * k + 1))
    (h2 : f (2 * k + 2) = f' (2 * k + 2)) (hw : w k = w' k) :
    StepOK n s S par f w k ↔ StepOK n s S par f' w' k := by
  unfold StepOK; rw [h0, h1, h2, hw]

lemma card_lowSet_le {n s : ℕ} {F par f : ℕ → ℕ} (k : ℕ) : (lowSet n s F par f k).card ≤ 2 := by
  unfold lowSet lowVals; split <;> exact card_le_two

/-- **Choosing a working pair** at a parent label `p` in either category. -/
lemma choose_pair {n s : ℕ} {S : SkolemSeq n} {F : ℕ → ℕ} (P : Prefix n s S F) (p : ℕ)
    (hp : HighCat n s p ∨ LowCat s p) (W U : Finset ℕ) (hWU : W.card + U.card < 2 * s + 1) :
    ∃ i a1 a2, (∃ g u, Code s g u ∧ i = enc s g u) ∧ i ∉ W ∧
      Disjoint (lowVals n s F p a1 a2) U ∧ StepVals n s S p a1 a2 i := by
  have hn := P.hn
  rcases hp with ⟨hH1, hH2⟩ | ⟨hL1, hL2⟩
  · set g := if p ≤ n + 22 * s + 10 then 3 else 2 with hg
    have hgc : ∀ u, u ≤ 2 * s → Code s g u := fun u hu => ⟨by rw [hg]; split <;> omega, hu⟩
    set K0 := p - (n + 20 * s + 10) with hK0
    obtain ⟨u, hu, hW, hU⟩ := select_good (2 * s + 1) (fun u => enc s g u)
      (fun u => {K0 + beta s g u, K0 + alpha s g u})
      (fun a ha b hb h => (enc_inj (hgc a (by simp at ha; omega)) (hgc b (by simp at hb; omega)) h).2)
      (by
        intro a ha b hb hab
        have od := offsets_distinct (hgc a (by omega)) (hgc b (by omega)) (fun h => hab h.2)
        have od1 := alpha_ne_beta (hgc a (by omega)) (hgc b (by omega))
        have od2 := alpha_ne_beta (hgc b (by omega)) (hgc a (by omega))
        simp only [disjoint_insert_left, disjoint_insert_right, disjoint_singleton_left,
          mem_insert, mem_singleton, not_or]
        omega)
      W U hWU
    have hc := hgc u (by omega)
    have st := P.step1 g u hc
    have ee := enc_eq hc
    have bl := beta_lt_alpha hc
    refine ⟨enc s g u, K0 + beta s g u, K0 + alpha s g u, ⟨g, u, hc, rfl⟩, hW, ?_, Or.inl ?_⟩
    · unfold lowVals; rw [ite_eq_left (by omega)]; exact hU
    · have hcat : LowCat s (K0 + beta s g u) ∧ LowCat s (K0 + alpha s g u) := by
        unfold LowCat
        by_cases hpc : p ≤ n + 22 * s + 10
        · have hg3 : g = 3 := by rw [hg, ite_eq_left hpc]
          rw [hg3]; simp only [beta, alpha, blkA, blkB, off2]; norm_num; split_ifs <;> omega
        · have hg2 : g = 2 := by rw [hg, ite_eq_right hpc]
          rw [hg2]; simp only [beta, alpha, blkA, blkB, off2]; norm_num; split_ifs <;> omega
      refine ⟨by omega, by omega, by omega, hcat.1, hcat.2⟩
  · have hcs : ∀ u, u ≤ 2 * s → Code s (cand s p u).1 (cand s p u).2 ∧
        p ≤ beta s (cand s p u).1 (cand s p u).2 + 12 * s + 5 ∧
        alpha s (cand s p u).1 (cand s p u).2 + 2 * s + 1 ≤ p := fun u hu => cand_spec hL1 hL2 hu
    obtain ⟨u, hu, hW, hU⟩ := select_good (2 * s + 1)
      (fun u => enc s (cand s p u).1 (cand s p u).2)
      (fun u => {F (p - 2 * s - alpha s (cand s p u).1 (cand s p u).2),
        F (p - 2 * s - beta s (cand s p u).1 (cand s p u).2)})
      (by
        intro a ha b hb h
        simp only [coe_range, Set.mem_Iio] at ha hb
        have e := enc_inj (hcs a (by omega)).1 (hcs b (by omega)).1 h
        exact cand_inj (by omega) (by omega) (Prod.ext e.1 e.2))
      (by
        intro a ha b hb hab
        have hca := hcs a (by omega)
        have hcb := hcs b (by omega)
        have hne : ¬ ((cand s p a).1 = (cand s p b).1 ∧ (cand s p a).2 = (cand s p b).2) :=
          fun h => hab (cand_inj (by omega) (by omega) (Prod.ext h.1 h.2))
        have od := offsets_distinct hca.1 hcb.1 hne
        have od1 := alpha_ne_beta hca.1 hcb.1
        have od2 := alpha_ne_beta hcb.1 hca.1
        have ba := beta_lt_alpha hca.1
        have bb := beta_lt_alpha hcb.1
        have fi : ∀ x y, 1 ≤ x → x ≤ 10 * s + 5 → 1 ≤ y → y ≤ 10 * s + 5 → x ≠ y → F x ≠ F y :=
          fun x y hx hx' hy hy' hxy h => hxy (P.F_inj hx hx' hy hy' h)
        simp only [disjoint_insert_left, disjoint_insert_right, disjoint_singleton_left,
          mem_insert, mem_singleton, not_or]
        refine ⟨⟨fi _ _ ?_ ?_ ?_ ?_ ?_, fi _ _ ?_ ?_ ?_ ?_ ?_⟩, fi _ _ ?_ ?_ ?_ ?_ ?_,
          fi _ _ ?_ ?_ ?_ ?_ ?_⟩ <;> omega)
      W U hWU
    have hc := hcs u (by omega)
    set g := (cand s p u).1
    set u0 := (cand s p u).2
    have st := P.step1 g u0 hc.1
    have ee := enc_eq hc.1
    have bl := beta_lt_alpha hc.1
    refine ⟨enc s g u0, p + n + S.a (enc s g u0), p + n + S.a (enc s g u0) + enc s g u0,
      ⟨g, u0, hc.1, rfl⟩, hW, ?_, Or.inr ⟨by omega, rfl, rfl, by omega, by omega⟩⟩
    unfold lowVals
    rw [ite_eq_right (by omega)]
    have e1 : p + n + S.a (enc s g u0) - (n + 22 * s + 10) = p - 2 * s - alpha s g u0 := by omega
    have e2 : p + n + S.a (enc s g u0) + enc s g u0 - (n + 22 * s + 10) =
        p - 2 * s - beta s g u0 := by omega
    rw [e1, e2]; exact hU

lemma ginv_zero {n s : ℕ} (S : SkolemSeq n) (F par ov : ℕ → ℕ) :
    ∃ f w, GInv n s S F par ov 0 f w := by
  refine ⟨fun v => if v = 0 then 0 else if (v - 1) / 2 ∈ occ n par then
      (if v % 2 = 1 then n + S.a (ov ((v - 1) / 2)) else n + S.a (ov ((v - 1) / 2)) + ov ((v - 1) / 2))
      else 0, fun _ => 0, rfl, ?_, fun k hk => absurd hk (by omega),
      fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega)⟩
  intro k hk
  have e1 : (2 * k + 1 - 1) / 2 = k := by omega
  have e2 : (2 * k + 2 - 1) / 2 = k := by omega
  simp only [e1, e2, hk, ite_true]
  constructor
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma ginv_step {n s : ℕ} {S : SkolemSeq n} {F : ℕ → ℕ} (P : Prefix n s S F) (par ov : ℕ → ℕ)
    (hc : IsTriCactus n par) (hov : ∀ k ∈ occ n par, ov k ∈ Icc 1 s)
    (hm : 3 * (pendants n par - 1) < 2 * s + 1) (K : ℕ) (hK : K < n) (f w : ℕ → ℕ)
    (hI : GInv n s S F par ov K f w) : ∃ f' w', GInv n s S F par ov (K + 1) f' w' := by
  obtain ⟨G0, G1, G2, G3, G4⟩ := hI
  by_cases hK0 : par K = 0
  · refine ⟨f, w, G0, G1, fun k hk hk0 => G2 k (by
        rcases (show k < K ∨ k = K by omega) with h | rfl
        · exact h
        · exact absurd hK0 hk0) hk0, ?_, ?_⟩
    · intro k hk k' hk' h1 h2
      have : k < K := by rcases (show k < K ∨ k = K by omega) with h | rfl; exact h; exact absurd hK0 h1
      have : k' < K := by
        rcases (show k' < K ∨ k' = K by omega) with h | rfl; exact h; exact absurd hK0 h2
      exact G3 k (by omega) k' (by omega) h1 h2
    · intro k hk k' hk' h1 h2
      have : k < K := by rcases (show k < K ∨ k = K by omega) with h | rfl; exact h; exact absurd hK0 h1
      have : k' < K := by
        rcases (show k' < K ∨ k' = K by omega) with h | rfl; exact h; exact absurd hK0 h2
      exact G4 k (by omega) k' (by omega) h1 h2
  -- the parent label is in one of the two categories
  have hpK := hc K hK
  set p := par K with hp
  have hcat : HighCat n s (f p) ∨ LowCat s (f p) := by
    set k0 := (p - 1) / 2
    have hk0 : k0 < K := by omega
    have hpk : p = 2 * k0 + 1 ∨ p = 2 * k0 + 2 := by omega
    by_cases hz : par k0 = 0
    · have hocc : k0 ∈ occ n par := by
        unfold occ; rw [mem_filter, mem_range]
        exact ⟨by omega, hz, K, hK, by omega⟩
      have h1 := G1 k0 hocc
      have h2 := P.step2 (ov k0) (hov k0 hocc)
      left; unfold HighCat; rcases hpk with h | h <;> rw [h] <;> omega
    · obtain ⟨_, hv⟩ := G2 k0 hk0 hz
      unfold StepVals at hv
      unfold HighCat LowCat
      rcases hv with ⟨_, _, h3, h4, h5⟩ | ⟨_, _, h3, h4, h5⟩
      · right; unfold LowCat at h4 h5; rcases hpk with h | h <;> rw [h] <;> omega
      · left; rcases hpk with h | h <;> rw [h] <;> omega
  -- used indices and low labels
  set NK := (range K).filter (fun k => par k ≠ 0)
  have hNK : NK.card ≤ pendants n par - 1 := by
    have hsub : NK ⊆ ((range n).filter (fun k => par k ≠ 0)).erase K := by
      intro k hk
      simp only [NK, mem_filter, mem_range] at hk
      simp only [mem_erase, mem_filter, mem_range]
      exact ⟨by omega, by omega, hk.2⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (by simp only [mem_filter, mem_range]; exact ⟨hK, hK0⟩)] at this
    unfold pendants; exact this
  set W := NK.image w
  set U := NK.biUnion (lowSet n s F par f)
  have hW : W.card ≤ NK.card := card_image_le
  have hU : U.card ≤ NK.card * 2 :=
    card_biUnion_le_card_mul _ _ _ (fun k _ => card_lowSet_le k)
  obtain ⟨i, a1, a2, hcode, hiW, hdisj, hvals⟩ := choose_pair P (f p) hcat W U (by omega)
  refine ⟨fun v => if v = 2 * K + 1 then a1 else if v = 2 * K + 2 then a2 else f v,
    fun k => if k = K then i else w k, ?_, ?_, ?_, ?_, ?_⟩
  · simp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact G0
  · intro k hk
    have hk0 : par k = 0 := (mem_filter.1 hk).2.1
    have hkK : k ≠ K := fun h => hK0 (by rw [hp, ← h]; exact hk0)
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact G1 k hk
  · intro k hk hkp
    have hpk := hc k (by omega)
    obtain hlt | heq := (show k < K ∨ k = K by omega)
    · refine (stepOK_congr ?_ ?_ ?_ ?_).1 (G2 k hlt hkp) <;>
        rw [ite_eq_right (by omega)]
      all_goals rw [ite_eq_right (by omega)]
    · have heq' := heq.symm
      subst heq'
      refine ⟨?_, ?_⟩
      · simp only [ite_true]; exact hcode
      · simp only [show 2 * K + 2 ≠ 2 * K + 1 by omega, show par K ≠ 2 * K + 1 by omega,
          show par K ≠ 2 * K + 2 by omega, ite_true, ite_false]
        exact hvals
  · intro k hk k' hk' h1 h2 heq
    simp only at heq
    obtain hlt | hkK := (show k < K ∨ k = K by omega) <;>
    obtain hlt' | hkK' := (show k' < K ∨ k' = K by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at heq
      exact G3 k hlt k' hlt' h1 h2 heq
    · rw [ite_eq_right (by omega), ite_eq_left hkK'] at heq
      exact absurd (heq ▸ mem_image_of_mem w (by simp [NK]; exact ⟨hlt, h1⟩)) hiW
    · rw [ite_eq_left hkK, ite_eq_right (by omega)] at heq
      exact absurd (heq ▸ mem_image_of_mem w (by simp [NK]; exact ⟨hlt', h2⟩)) hiW
    · exact hkK.trans hkK'.symm
  · have congr_old : ∀ k < K, lowSet n s F par
        (fun v => if v = 2 * K + 1 then a1 else if v = 2 * K + 2 then a2 else f v) k =
        lowSet n s F par f k := by
      intro k hk
      have hpk := hc k (by omega)
      apply lowSet_congr <;> rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have new : lowSet n s F par
        (fun v => if v = 2 * K + 1 then a1 else if v = 2 * K + 2 then a2 else f v) K =
        lowVals n s F (f p) a1 a2 := by
      unfold lowSet
      simp only [show 2 * K + 2 ≠ 2 * K + 1 by omega, show par K ≠ 2 * K + 1 by omega,
        show par K ≠ 2 * K + 2 by omega, ite_true, ite_false]
      rfl
    have hsubU : ∀ k < K, par k ≠ 0 → lowSet n s F par f k ⊆ U := by
      intro k hk hkp
      exact subset_biUnion_of_mem _ (by simp [NK]; exact ⟨hk, hkp⟩)
    intro k hk k' hk' h1 h2 hne
    obtain hlt | heq := (show k < K ∨ k = K by omega) <;>
    obtain hlt' | heq' := (show k' < K ∨ k' = K by omega)
    · rw [congr_old k hlt, congr_old k' hlt']; exact G4 k hlt k' hlt' h1 h2 hne
    · rw [congr_old k hlt, heq', new]; exact (hdisj.mono_right (hsubU k hlt h1)).symm
    · rw [heq, new, congr_old k' hlt']; exact hdisj.mono_right (hsubU k' hlt' h2)
    · exact absurd (heq.trans heq'.symm) hne

lemma ginv_all {n s : ℕ} {S : SkolemSeq n} {F : ℕ → ℕ} (P : Prefix n s S F) (par ov : ℕ → ℕ)
    (hc : IsTriCactus n par) (hov : ∀ k ∈ occ n par, ov k ∈ Icc 1 s)
    (hm : 3 * (pendants n par - 1) < 2 * s + 1) : ∀ K ≤ n, ∃ f w, GInv n s S F par ov K f w := by
  intro K hK
  induction K with
  | zero => exact ginv_zero S F par ov
  | succ K ih =>
    obtain ⟨f, w, h⟩ := ih (by omega)
    exact ginv_step P par ov hc hov hm K (by omega) f w h

end Greedy

lemma SkolemSeq.pos_inj {n : ℕ} (S : SkolemSeq n) {i j b b' : ℕ} (hi : i ∈ Icc 1 n)
    (hj : j ∈ Icc 1 n) (hb : b ≤ 1) (hb' : b' ≤ 1) (h : S.a i + b * i = S.a j + b' * j) :
    i = j ∧ b = b' := by
  interval_cases b <;> interval_cases b'
  · exact ⟨S.left_inj i hi j hj (by simpa using h), rfl⟩
  · exact absurd (by simpa using h) (S.left_ne_right i hi j hj)
  · exact absurd (by simpa using h.symm) (S.left_ne_right j hj i hi)
  · exact ⟨S.right_inj i hi j hj (by simpa using h), rfl⟩

lemma SkolemSeq.pos_le_top {n : ℕ} (S : SkolemSeq n) (hn : 1 ≤ n) {j b : ℕ} (hj : j ∈ Icc 1 n)
    (hb : b ≤ 1) : n + S.a j + b * j ≤ rosaTop n := by
  have h1 := S.left_ok j hj
  have h2 := S.right_ok j hj
  unfold rosaTop
  cases hh : S.hooked
  · have := S.ordinary_mod hn hh
    rw [hh] at h1 h2
    have := SkolemSeq.allowed_ord h1; have := SkolemSeq.allowed_ord h2
    rw [ite_eq_left (by omega)]; interval_cases b <;> omega
  · have := S.hooked_mod hn hh
    have := SkolemSeq.allowed_bounds h1; have := SkolemSeq.allowed_bounds h2
    rw [ite_eq_right (by omega)]; interval_cases b <;> omega

section Final

open Classical

/-- **The linear construction.** Given the prefix properties for `s` with
`s ≥ m` and `2s+1 > 3(m-1)`, where `m` is the number of triangles avoiding the
hub `0`, the cactus has a Rosa labelling with the hub labelled `0`. -/
theorem linear_construction {n s : ℕ} {S : SkolemSeq n} {F : ℕ → ℕ} (P : Prefix n s S F)
    (par : ℕ → ℕ) (hc : IsTriCactus n par) (hm3 : 3 * (pendants n par - 1) < 2 * s + 1)
    (hms : pendants n par ≤ s) : ∃ f, IsRosaLabelling n par f ∧ f 0 = 0 := by
  have hn := P.hn
  have hs := P.hs
  set NH := (range n).filter (fun k => par k ≠ 0) with hNH
  set O := occ n par with hO
  have hOmem : ∀ k, k ∈ O ↔ k < n ∧ par k = 0 ∧ ∃ k' < n, par k' = 2 * k + 1 ∨ par k' = 2 * k + 2 := by
    intro k; simp [O, occ]
  have hOcard : O.card ≤ NH.card := by
    have hex : ∀ k ∈ O, ∃ k', k' < n ∧ (par k' = 2 * k + 1 ∨ par k' = 2 * k + 2) :=
      fun k hk => ((hOmem k).1 hk).2.2
    choose! ch hch1 hch2 using hex
    refine card_le_card_of_injOn ch (fun k hk => ?_) (fun a ha b hb h => ?_)
    · have := hch2 k hk
      simp only [NH, coe_filter, mem_range]
      exact ⟨hch1 k hk, by omega⟩
    · have h1 := hch2 a ha
      have h2 := hch2 b hb
      rw [h] at h1
      omega
  have hpend : pendants n par = NH.card := rfl
  obtain ⟨ov, hovinj, hovmem⟩ := exists_inj_into O (Icc 1 s) (by
    simp only [Nat.card_Icc]; omega)
  obtain ⟨f, w, G0, G1, G2, G3, G4⟩ := ginv_all P par ov hc hovmem hm3 n le_rfl
  set Emp := (range n).filter (fun k => par k = 0 ∧ k ∉ O) with hEmp
  set X := O.image ov ∪ NH.image w with hX
  set R := Icc 1 n \ X with hR
  have hwr : ∀ k < n, par k ≠ 0 → s + 1 ≤ w k ∧ w k ≤ 11 * s + 5 := by
    intro k hk hkp
    obtain ⟨⟨g, u, hcode, hwk⟩, _⟩ := G2 k hk hkp
    rw [hwk]; exact enc_range hcode
  have hXsub : X ⊆ Icc 1 n := by
    intro j hj
    rcases mem_union.1 hj with hj | hj
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
      have := mem_Icc.1 (hovmem k hk); exact mem_Icc.2 ⟨by omega, by omega⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
      have hk' := mem_filter.1 hk
      have := hwr k (mem_range.1 hk'.1) hk'.2; exact mem_Icc.2 ⟨by omega, by omega⟩
  have hEmpR : Emp.card ≤ R.card := by
    have h1 : R.card = n - X.card := by rw [hR, card_sdiff_of_subset hXsub]; simp
    have h2 : X.card ≤ O.card + NH.card :=
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    have h3 : Emp.card + O.card + NH.card ≤ n := by
      have hd1 : Disjoint Emp O := by
        rw [Finset.disjoint_left]; intro k hk hk'; exact (mem_filter.1 hk).2.2 hk'
      have hd2 : Disjoint (Emp ∪ O) NH := by
        rw [Finset.disjoint_left]; intro k hk hk'
        rcases mem_union.1 hk with hk | hk
        · exact (mem_filter.1 hk').2 (mem_filter.1 hk).2.1
        · exact (mem_filter.1 hk').2 ((hOmem k).1 hk).2.1
      have hsub : Emp ∪ O ∪ NH ⊆ range n := by
        intro k hk
        rcases mem_union.1 hk with hk | hk
        · rcases mem_union.1 hk with hk | hk
          · exact (mem_filter.1 hk).1
          · exact mem_range.2 ((hOmem k).1 hk).1
        · exact (mem_filter.1 hk).1
      have := card_le_card hsub
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_range] at this
      exact this
    omega
  obtain ⟨e, heinj, hemem⟩ := exists_inj_into Emp R hEmpR
  have hEmpmem : ∀ k, k ∈ Emp ↔ k < n ∧ par k = 0 ∧ k ∉ O := by intro k; simp [Emp]
  set Aux := (NH.filter (fun k => f (par k) ≤ n)).biUnion (lowSet n s F par f) with hAux
  have hAuxmem : ∀ j, j ∈ Aux ↔ ∃ k, (k < n ∧ par k ≠ 0) ∧ f (par k) ≤ n ∧
      j ∈ lowSet n s F par f k := by
    intro j; simp only [Aux, NH, mem_biUnion, mem_filter, mem_range, and_assoc]
  have hemR : ∀ k ∈ Emp, e k ∈ Icc 1 n ∧ e k ∉ X := fun k hk => mem_sdiff.1 (hemem k hk)
  -- data of the attachment steps
  have hstep : ∀ k < n, par k ≠ 0 → 1 ≤ w k ∧
      ((n < f (par k) ∧ f (par k) = f (2 * k + 1) + (n + S.a (w k) + w k) ∧
        f (2 * k + 2) = f (2 * k + 1) + w k ∧ LowCat s (f (2 * k + 1)) ∧
        LowCat s (f (2 * k + 2)) ∧ lowSet n s F par f k = {f (2 * k + 1), f (2 * k + 2)}) ∨
      (f (par k) ≤ n ∧ f (2 * k + 1) = f (par k) + n + S.a (w k) ∧
        f (2 * k + 2) = f (2 * k + 1) + w k ∧ n + 22 * s + 11 ≤ f (2 * k + 1) ∧
        f (2 * k + 2) ≤ n + 32 * s + 15 ∧ lowSet n s F par f k =
          {F (f (2 * k + 1) - (n + 22 * s + 10)), F (f (2 * k + 2) - (n + 22 * s + 10))})) := by
    intro k hk hkp
    have hw := hwr k hk hkp
    refine ⟨by omega, ?_⟩
    rcases (G2 k hk hkp).2 with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · left; refine ⟨h1, h2, h3, h4, h5, ?_⟩; unfold lowSet lowVals; rw [ite_eq_left h1]
    · right; refine ⟨h1, h2, h3, h4, h5, ?_⟩; unfold lowSet lowVals
      rw [ite_eq_right (by omega)]
  -- the final labelling
  set fs : ℕ → ℕ := fun v => if v = 0 then 0 else if (v - 1) / 2 ∈ Emp then
      (if v % 2 = 1 then (if e ((v - 1) / 2) ∈ Aux then e ((v - 1) / 2)
        else n + S.a (e ((v - 1) / 2)))
        else n + S.a (e ((v - 1) / 2)) + e ((v - 1) / 2)) else f v with hfs
  have fs_zero : fs 0 = 0 := by simp [fs]
  have fs_of : ∀ k v, (v = 2 * k + 1 ∨ v = 2 * k + 2) → k ∉ Emp → fs v = f v := by
    intro k v hv hk
    have h1 : v ≠ 0 := by omega
    have h2 : (v - 1) / 2 = k := by omega
    simp only [fs]
    rw [ite_eq_right h1, h2, ite_eq_right hk]
  have fs_emp1 : ∀ k ∈ Emp, fs (2 * k + 1) = if e k ∈ Aux then e k else n + S.a (e k) := by
    intro k hk
    have h2 : (2 * k + 1 - 1) / 2 = k := by omega
    simp only [fs]
    rw [ite_eq_right (by omega), h2, ite_eq_left hk, ite_eq_left (by omega)]
  have fs_emp2 : ∀ k ∈ Emp, fs (2 * k + 2) = n + S.a (e k) + e k := by
    intro k hk
    have h2 : (2 * k + 2 - 1) / 2 = k := by omega
    simp only [fs]
    rw [ite_eq_right (by omega), h2, ite_eq_left hk, ite_eq_right (by omega)]
  have par_notEmp : ∀ k < n, par k ≠ 0 → (par k - 1) / 2 ∉ Emp := by
    intro k hk hkp hE
    obtain ⟨h1, h2, h3⟩ := (hEmpmem _).1 hE
    have hpk := hc k hk
    exact h3 ((hOmem _).2 ⟨h1, h2, k, hk, by omega⟩)
  have fs_par : ∀ k < n, fs (par k) = f (par k) := by
    intro k hk
    by_cases hkp : par k = 0
    · rw [hkp, fs_zero, G0]
    · have hpk := hc k hk
      exact fs_of ((par k - 1) / 2) (par k) (by omega) (par_notEmp k hk hkp)
  have nhE : ∀ k, par k ≠ 0 → k ∉ Emp := fun k hkp h => hkp ((hEmpmem k).1 h).2.1
  have oE : ∀ k ∈ O, k ∉ Emp := fun k hk h => ((hEmpmem k).1 h).2.2 hk
  -- classification of the labels of non-hub vertices
  have classify : ∀ k < n, ∀ v, (v = 2 * k + 1 ∨ v = 2 * k + 2) →
      (∃ j c, j ∈ Icc 1 n ∧ c ≤ 1 ∧ fs v = n + S.a j + c * j ∧
        ((k ∈ O ∧ j = ov k ∧ c = v - (2 * k + 1) ∧ j ≤ s) ∨
          (k ∈ Emp ∧ j = e k ∧ c = v - (2 * k + 1) ∧ (j ∈ Aux → c = 1)) ∨
          (par k ≠ 0 ∧ f (par k) ≤ n ∧ c = 0 ∧ j ∈ lowSet n s F par f k ∧
            j = F (f v - (n + 22 * s + 10)) ∧ 11 * s + 6 ≤ j ∧ n + 22 * s + 11 ≤ f v ∧
            f v ≤ n + 32 * s + 15))) ∨
      (1 ≤ fs v ∧ fs v ≤ n ∧
        ((k ∈ Emp ∧ e k ∈ Aux ∧ v = 2 * k + 1 ∧ fs v = e k) ∨
          (par k ≠ 0 ∧ n < f (par k) ∧ fs v ∈ lowSet n s F par f k ∧ fs v = f v))) := by
    intro k hk v hv
    by_cases hkp : par k ≠ 0
    · rw [fs_of k v hv (nhE k hkp)]
      obtain ⟨hw1, hst⟩ := hstep k hk hkp
      rcases hst with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
      · right
        unfold LowCat at h4 h5
        refine ⟨by rcases hv with rfl | rfl <;> omega, by rcases hv with rfl | rfl <;> omega,
          Or.inr ⟨hkp, h1, ?_, rfl⟩⟩
        rw [h6]; rcases hv with rfl | rfl <;> simp
      · left
        have hx : 1 ≤ f v - (n + 22 * s + 10) ∧ f v - (n + 22 * s + 10) ≤ 10 * s + 5 := by
          rcases hv with rfl | rfl <;> omega
        have hF := P.F_mem _ hx.1 hx.2
        refine ⟨F (f v - (n + 22 * s + 10)), 0, ?_, by omega, ?_,
          Or.inr (Or.inr ⟨hkp, h1, rfl, ?_, rfl, (mem_Icc.1 hF.1).1, ?_, ?_⟩)⟩
        · exact mem_Icc.2 ⟨by have := mem_Icc.1 hF.1; omega, (mem_Icc.1 hF.1).2⟩
        · rw [hF.2]; omega
        · rw [h6]; rcases hv with rfl | rfl <;> simp
        · rcases hv with rfl | rfl <;> omega
        · rcases hv with rfl | rfl <;> omega
    · push Not at hkp
      by_cases hkO : k ∈ O
      · left
        rw [fs_of k v hv (oE k hkO)]
        have := mem_Icc.1 (hovmem k hkO)
        have g1 := G1 k hkO
        refine ⟨ov k, v - (2 * k + 1), mem_Icc.2 ⟨this.1, by omega⟩, by omega, ?_,
          Or.inl ⟨hkO, rfl, rfl, this.2⟩⟩
        rcases hv with rfl | rfl
        · rw [g1.1]; simp
        · rw [g1.2]; simp
      · have hkE : k ∈ Emp := (hEmpmem k).2 ⟨hk, hkp, hkO⟩
        have he := hemR k hkE
        rcases hv with rfl | rfl
        · rw [fs_emp1 k hkE]
          by_cases hA : e k ∈ Aux
          · right
            rw [ite_eq_left hA]
            exact ⟨(mem_Icc.1 he.1).1, (mem_Icc.1 he.1).2, Or.inl ⟨hkE, hA, rfl, rfl⟩⟩
          · left
            rw [ite_eq_right hA]
            exact ⟨e k, 0, he.1, by omega, by simp,
              Or.inr (Or.inl ⟨hkE, rfl, by omega, fun h => absurd h hA⟩)⟩
        · left
          rw [fs_emp2 k hkE]
          exact ⟨e k, 1, he.1, le_rfl, by simp, Or.inr (Or.inl ⟨hkE, rfl, by omega, fun _ => rfl⟩)⟩
  have fdist : ∀ k < n, par k ≠ 0 → ∀ v v', (v = 2 * k + 1 ∨ v = 2 * k + 2) →
      (v' = 2 * k + 1 ∨ v' = 2 * k + 2) → f v = f v' → v = v' := by
    intro k hk hkp v v' hv hv' h
    obtain ⟨hw1, hst⟩ := hstep k hk hkp
    have h3 : f (2 * k + 2) = f (2 * k + 1) + w k := by
      rcases hst with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> exact h3
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> omega
  have lowdisj : ∀ k < n, ∀ k' < n, par k ≠ 0 → par k' ≠ 0 → ∀ x,
      x ∈ lowSet n s F par f k → x ∈ lowSet n s F par f k' → k = k' := by
    intro k hk k' hk' hp hp' x hx hx'
    by_contra hne
    exact Finset.disjoint_left.1 (G4 k hk k' hk' hp hp' hne) hx hx'
  have inj_nonhub : ∀ k < n, ∀ k' < n, ∀ v v', (v = 2 * k + 1 ∨ v = 2 * k + 2) →
      (v' = 2 * k' + 1 ∨ v' = 2 * k' + 2) → fs v = fs v' → v = v' := by
    intro k hk k' hk' v v' hv hv' heq
    rcases classify k hk v hv with ⟨j, c, hj, hc, hfv, hprov⟩ | ⟨hl1, hl2, hlow⟩ <;>
    rcases classify k' hk' v' hv' with ⟨j', c', hj', hc', hfv', hprov'⟩ | ⟨hl1', hl2', hlow'⟩
    · obtain ⟨rfl, rfl⟩ := S.pos_inj hj hj' hc hc' (by omega)
      rcases hprov with ⟨hO1, hj1, hc1, hs1⟩ | ⟨hE1, hj1, hc1, hA1⟩ |
          ⟨hp1, hf1, hc1, hl1, hj1, hb1, hv1, hv1'⟩ <;>
        rcases hprov' with ⟨hO2, hj2, hc2, hs2⟩ | ⟨hE2, hj2, hc2, hA2⟩ |
          ⟨hp2, hf2, hc2, hl2, hj2, hb2, hv2, hv2'⟩
      · have : k = k' := hovinj hO1 hO2 (hj1.symm.trans hj2)
        subst this; omega
      · exact absurd (hj2 ▸ hj1 ▸ mem_union_left _ (mem_image_of_mem ov hO1)) (hemR k' hE2).2
      · omega
      · exact absurd (hj1 ▸ hj2 ▸ mem_union_left _ (mem_image_of_mem ov hO2)) (hemR k hE1).2
      · have : k = k' := heinj hE1 hE2 (hj1.symm.trans hj2)
        subst this; omega
      · have := hA1 ((hAuxmem j).2 ⟨k', ⟨hk', hp2⟩, hf2, hl2⟩); omega
      · omega
      · have := hA2 ((hAuxmem j).2 ⟨k, ⟨hk, hp1⟩, hf1, hl1⟩); omega
      · have hkk := lowdisj k hk k' hk' hp1 hp2 j hl1 hl2
        subst hkk
        have hx := P.F_inj (x := f v - (n + 22 * s + 10)) (y := f v' - (n + 22 * s + 10))
          (by omega) (by omega) (by omega) (by omega) (hj1.symm.trans hj2)
        exact fdist k hk hp1 v v' hv hv' (by omega)
    · have := S.a_pos hj; omega
    · have := S.a_pos hj'; omega
    · rcases hlow with ⟨hE1, hA1, hv1, hf1⟩ | ⟨hp1, hn1, hl1, hf1⟩ <;>
        rcases hlow' with ⟨hE2, hA2, hv2, hf2⟩ | ⟨hp2, hn2, hl2, hf2⟩
      · have : k = k' := heinj hE1 hE2 (by rw [← hf1, ← hf2, heq])
        subst this; omega
      · obtain ⟨k'', ⟨hk'', hp''⟩, hf'', hl''⟩ := (hAuxmem _).1 hA1
        have := lowdisj k'' hk'' k' hk' hp'' hp2 (e k) hl'' (by rw [← hf1, heq]; exact hl2)
        subst this; omega
      · obtain ⟨k'', ⟨hk'', hp''⟩, hf'', hl''⟩ := (hAuxmem _).1 hA2
        have := lowdisj k'' hk'' k hk hp'' hp1 (e k') hl'' (by rw [← hf2, ← heq]; exact hl1)
        subst this; omega
      · have hkk := lowdisj k hk k' hk' hp1 hp2 (fs v) hl1 (by rw [heq]; exact hl2)
        subst hkk
        exact fdist k hk hp1 v v' hv hv' (by rw [← hf1, ← hf2, heq])
  have fs_pos : ∀ v, 1 ≤ v → v ≤ 2 * n → 1 ≤ fs v ∧ fs v ≤ rosaTop n := by
    intro v hv hv'
    rcases classify ((v - 1) / 2) (by omega) v (by omega) with
      ⟨j, c, hj, hc, hfv, -⟩ | ⟨hl1, hl2, -⟩
    · have := S.a_pos hj
      have := S.pos_le_top (by omega) hj hc
      omega
    · unfold rosaTop; split <;> omega
  have hinj : Set.InjOn fs (Set.Iic (2 * n)) := by
    intro v hv v' hv' heq
    simp only [Set.mem_Iic] at hv hv'
    by_cases h0 : v = 0 <;> by_cases h0' : v' = 0
    · omega
    · subst h0; have := fs_pos v' (by omega) hv'; rw [fs_zero] at heq; omega
    · subst h0'; have := fs_pos v (by omega) hv; rw [fs_zero] at heq; omega
    · exact inj_nonhub ((v - 1) / 2) (by omega) ((v' - 1) / 2) (by omega) v v' (by omega)
        (by omega) heq
  have htop : ∀ w ≤ 2 * n, fs w ≤ rosaTop n := by
    intro v hv
    by_cases h0 : v = 0
    · subst h0; rw [fs_zero]; exact Nat.zero_le _
    · exact (fs_pos v (by omega) hv).2
  -- the indices
  set σ : ℕ → ℕ := fun k => if par k ≠ 0 then w k else if k ∈ O then ov k else e k with hσ
  have hσr : ∀ k < n, σ k ∈ Icc 1 n := by
    intro k hk
    simp only [σ]
    by_cases hkp : par k ≠ 0
    · rw [ite_eq_left hkp]; have := hwr k hk hkp; exact mem_Icc.2 ⟨by omega, by omega⟩
    · rw [ite_eq_right hkp]
      by_cases hkO : k ∈ O
      · rw [ite_eq_left hkO]; have := mem_Icc.1 (hovmem k hkO); exact mem_Icc.2 ⟨this.1, by omega⟩
      · push Not at hkp
        rw [ite_eq_right hkO]; exact (hemR k ((hEmpmem k).2 ⟨hk, hkp, hkO⟩)).1
  have hσinj : Set.InjOn σ (Set.Iio n) := by
    intro k hk k' hk' h
    simp only [Set.mem_Iio] at hk hk'
    simp only [σ] at h
    have wX : ∀ k < n, par k ≠ 0 → w k ∈ X := fun k hk hkp =>
      mem_union_right _ (mem_image_of_mem w (by simp [NH]; exact ⟨hk, hkp⟩))
    have oX : ∀ k ∈ O, ov k ∈ X := fun k hk => mem_union_left _ (mem_image_of_mem ov hk)
    by_cases hp : par k ≠ 0 <;> by_cases hp' : par k' ≠ 0
    · rw [ite_eq_left hp, ite_eq_left hp'] at h; exact G3 k hk k' hk' hp hp' h
    · rw [ite_eq_left hp, ite_eq_right hp'] at h
      push Not at hp'
      by_cases hO' : k' ∈ O
      · rw [ite_eq_left hO'] at h
        have := hwr k hk hp; have := mem_Icc.1 (hovmem k' hO'); omega
      · rw [ite_eq_right hO'] at h
        exact absurd (h ▸ wX k hk hp) (hemR k' ((hEmpmem k').2 ⟨hk', hp', hO'⟩)).2
    · rw [ite_eq_right hp, ite_eq_left hp'] at h
      push Not at hp
      by_cases hO : k ∈ O
      · rw [ite_eq_left hO] at h
        have := hwr k' hk' hp'; have := mem_Icc.1 (hovmem k hO); omega
      · rw [ite_eq_right hO] at h
        exact absurd (h ▸ wX k' hk' hp') (hemR k ((hEmpmem k).2 ⟨hk, hp, hO⟩)).2
    · rw [ite_eq_right hp, ite_eq_right hp'] at h
      push Not at hp hp'
      by_cases hO : k ∈ O <;> by_cases hO' : k' ∈ O
      · rw [ite_eq_left hO, ite_eq_left hO'] at h; exact hovinj hO hO' h
      · rw [ite_eq_left hO, ite_eq_right hO'] at h
        exact absurd (h ▸ oX k hO) (hemR k' ((hEmpmem k').2 ⟨hk', hp', hO'⟩)).2
      · rw [ite_eq_right hO, ite_eq_left hO'] at h
        exact absurd (h ▸ oX k' hO') (hemR k ((hEmpmem k).2 ⟨hk, hp, hO⟩)).2
      · rw [ite_eq_right hO, ite_eq_right hO'] at h
        exact heinj ((hEmpmem k).2 ⟨hk, hp, hO⟩) ((hEmpmem k').2 ⟨hk', hp', hO'⟩) h
  have htri : ∀ k < n, ∃ c X Y : ℕ,
      ((X = n + S.a (σ k) ∧ Y = n + S.a (σ k) + σ k) ∨ (X = σ k ∧ Y = n + S.a (σ k) + σ k)) ∧
      ((fs (par k) = c ∧ fs (2 * k + 1) = c + X ∧ fs (2 * k + 2) = c + Y) ∨
        (fs (par k) = c + Y ∧ fs (2 * k + 1) = c ∧ fs (2 * k + 2) = c + X)) := by
    intro k hk
    rw [fs_par k hk]
    by_cases hp : par k ≠ 0
    · have hσk : σ k = w k := by simp only [σ]; rw [ite_eq_left hp]
      rw [hσk, fs_of k _ (Or.inl rfl) (nhE k hp), fs_of k _ (Or.inr rfl) (nhE k hp)]
      obtain ⟨hw1, hst⟩ := hstep k hk hp
      rcases hst with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
      · exact ⟨f (2 * k + 1), w k, n + S.a (w k) + w k, Or.inr ⟨rfl, rfl⟩,
          Or.inr ⟨by omega, rfl, h3⟩⟩
      · exact ⟨f (par k), n + S.a (w k), n + S.a (w k) + w k, Or.inl ⟨rfl, rfl⟩,
          Or.inl ⟨rfl, by omega, by omega⟩⟩
    · push Not at hp
      rw [hp, G0]
      by_cases hO : k ∈ O
      · have hσk : σ k = ov k := by
          simp only [σ]; rw [ite_eq_right (by simpa using hp), ite_eq_left hO]
        rw [hσk, fs_of k _ (Or.inl rfl) (oE k hO), fs_of k _ (Or.inr rfl) (oE k hO)]
        have g1 := G1 k hO
        exact ⟨0, n + S.a (ov k), n + S.a (ov k) + ov k, Or.inl ⟨rfl, rfl⟩,
          Or.inl ⟨rfl, by omega, by omega⟩⟩
      · have hE : k ∈ Emp := (hEmpmem k).2 ⟨hk, hp, hO⟩
        have hσk : σ k = e k := by
          simp only [σ]; rw [ite_eq_right (by simpa using hp), ite_eq_right hO]
        rw [hσk, fs_emp1 k hE, fs_emp2 k hE]
        by_cases hA : e k ∈ Aux
        · rw [ite_eq_left hA]
          exact ⟨0, e k, n + S.a (e k) + e k, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, by omega, by omega⟩⟩
        · rw [ite_eq_right hA]
          exact ⟨0, n + S.a (e k), n + S.a (e k) + e k, Or.inl ⟨rfl, rfl⟩,
            Or.inl ⟨rfl, by omega, by omega⟩⟩
  exact ⟨fs, rosa_of_translates S (by omega) par fs σ hinj htop hσinj hσr htri, fs_zero⟩

end Final

/-! ### The main theorem -/

/-- A Langford sequence of defect one is a Skolem sequence. -/
def LangfordSeq.toSkolem {s : ℕ} (La : LangfordSeq 1 s) : SkolemSeq s where
  hooked := La.hooked
  a := La.a
  left_ok := by intro i hi; exact La.left_ok i (by simpa using hi)
  right_ok := by intro i hi; exact La.right_ok i (by simpa using hi)
  left_inj := by intro i hi j hj; exact La.left_inj i (by simpa using hi) j (by simpa using hj)
  right_inj := by intro i hi j hj; exact La.right_inj i (by simpa using hi) j (by simpa using hj)
  left_ne_right := by
    intro i hi j hj; exact La.left_ne_right i (by simpa using hi) j (by simpa using hj)

/-- The parameter `s` of the construction for `m` triangles away from the hub:
the least `s ≥ max(m, ⌈(3m-3)/2⌉)` with `s ≡ 0,1 (mod 4)`, i.e. `h = 2s+1` is the least
`h ≥ max(2m+1, 3m-2)` with `h ≡ 1,3 (mod 8)`. -/
def sChoice (m : ℕ) : ℕ :=
  let s0 := if m ≤ (3 * m - 2) / 2 then (3 * m - 2) / 2 else m
  s0 + (if s0 % 4 = 2 then 2 else if s0 % 4 = 3 then 1 else 0)

lemma sChoice_spec (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ sChoice m ∧ (sChoice m % 4 = 0 ∨ sChoice m % 4 = 1) ∧ m ≤ sChoice m ∧
      3 * (m - 1) < 2 * sChoice m + 1 ∧ 33 * sChoice m + 16 ≤ 50 * m + 49 := by
  unfold sChoice
  simp only
  split_ifs <;> omega

/-- **Linear bound for Rosa's triangular-cactus conjecture at a hub**
(`results/rosa-skolem-pivots/linear.md`), conditional only on the published existence
half of Simpson's theorem.  A triangular cactus of order `n` is presented by attachment
(`IsTriCactus n par`, triangle `k = {par k, 2k+1, 2k+2}`); the hub is vertex `0`, and
`pendants n par` is the number `m` of triangles missing the hub.  If `1 ≤ m` and
`n ≥ 50m + 49`, the cactus has a labelling realizing Rosa's predicted difference set
(graceful for `n ≡ 0,1`, near-graceful for `n ≡ 2,3 (mod 4)`) with the hub labelled `0`. -/
theorem rosa_linear_hub (hSimp : SimpsonExistence) (n : ℕ) (par : ℕ → ℕ)
    (hc : IsTriCactus n par) (hm : 1 ≤ pendants n par)
    (hn : 50 * pendants n par + 49 ≤ n) :
    ∃ f, IsRosaLabelling n par f ∧ f 0 = 0 := by
  set m := pendants n par with hmdef
  obtain ⟨hs1, hs4, hms, hm3, hsn⟩ := sChoice_spec m hm
  set s := sChoice m with hsdef
  have hn' : 33 * s + 16 ≤ n := by omega
  -- Step 2: an ordinary Skolem sequence of order `s`
  obtain ⟨La1, hLa1⟩ := (hSimp 1 s le_rfl (by omega)).1 (Or.inl ⟨rfl, hs4⟩)
  -- Step 3: a Langford sequence of defect `11s+6` with `n - (11s+5)` pairs
  have hLa : Nonempty (LangfordSeq (11 * s + 6) (n - (11 * s + 5))) := by
    have h2 := hSimp (11 * s + 6) (n - (11 * s + 5)) (by omega) (by omega)
    rcases hs4 with h | h
    · rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with
        h' | h' | h' | h'
      · exact ⟨(h2.1 (Or.inr ⟨by omega, by omega⟩)).choose⟩
      · exact ⟨(h2.1 (Or.inr ⟨by omega, by omega⟩)).choose⟩
      · exact ⟨(h2.2 (Or.inr ⟨by omega, by omega⟩)).choose⟩
      · exact ⟨(h2.2 (Or.inr ⟨by omega, by omega⟩)).choose⟩
    · rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with
        h' | h' | h' | h'
      · exact ⟨(h2.1 (Or.inl ⟨by omega, by omega⟩)).choose⟩
      · exact ⟨(h2.1 (Or.inl ⟨by omega, by omega⟩)).choose⟩
      · exact ⟨(h2.2 (Or.inl ⟨by omega, by omega⟩)).choose⟩
      · exact ⟨(h2.2 (Or.inl ⟨by omega, by omega⟩)).choose⟩
  obtain ⟨La⟩ := hLa
  obtain ⟨F, P⟩ := prefix_exists n s hs1 hn' La1.toSkolem hLa1 La
  exact linear_construction P par hc hm3 hms

end RosaSkolemPivots
