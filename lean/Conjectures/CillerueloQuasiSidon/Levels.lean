import Conjectures.CillerueloQuasiSidon.PrefixCount
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Log

/-!
# From level sets to the goal

This file is the top of the assembly. It replaces the index bookkeeping of "All prefixes" in
the README by a statement about sets of values.

A `LevelFamily` is a family of finite sets `B l` of positive integers, the *levels*, together
with a relation `Good` on unordered pairs of values, such that

* every element of `B l` lies in `[κ 4^l, κ 4^{l+1})`, so the levels are ordered;
* `B l` is empty for `l < l₀` and `c 2^l ≤ |B l| ≤ C 2^l` for `l ≥ l₀`;
* the sum is injective on the `Good` pairs;
* for each fixed `J` and `ε > 0`, for all large `l` and every level `m` with `l - J ≤ m ≤ l`,
  at most `ε 4^l` ordered pairs in `B l × B m` are not `Good`.

`goal_of_levels` proves that the increasing enumeration of the union of the levels satisfies
the goal. The proof defines the sequence by `Nat.nth`, reads the level of a term from its size,
and checks the hypotheses of `tendsto_of_window` and `growth_of_levels`.
-/

open Filter Topology Finset
open scoped Classical

namespace CillerueloQuasiSidon

/-- The sum of an unordered pair of values. -/
def valSum : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun x y => x + y, fun _ _ => Nat.add_comm _ _⟩

@[simp] lemma valSum_mk (x y : ℕ) : valSum s(x, y) = x + y := rfl

lemma pairSum_eq_valSum (a : ℕ → ℕ) (s : Sym2 ℕ) : pairSum a s = valSum (s.map a) := by
  induction s using Sym2.ind with
  | _ i j => rfl

/-- The levels of a construction with their densities, without any statement on sums. -/
structure LevelData where
  /-- the levels -/
  B : ℕ → Finset ℕ
  /-- the scale of the levels -/
  κ : ℕ
  /-- the first level -/
  l₀ : ℕ
  /-- lower density constant -/
  c : ℝ
  /-- upper density constant -/
  C : ℝ
  hκ : 0 < κ
  hc : 0 < c
  hrange : ∀ l, ∀ x ∈ B l, κ * 4 ^ l ≤ x ∧ x < κ * 4 ^ (l + 1)
  low : ∀ l, l < l₀ → B l = ∅
  card_ge : ∀ l, l₀ ≤ l → c * 2 ^ l ≤ ((B l).card : ℝ)
  card_le : ∀ l, ((B l).card : ℝ) ≤ C * 2 ^ l

/-- **The interface of the construction.** See the module docstring. -/
structure LevelFamily extends LevelData where
  /-- the retained pairs of values -/
  Good : Sym2 ℕ → Prop
  inj : ∀ s t, Good s → Good t → valSum s = valSum t → s = t
  bad : ∀ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L, ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
    ((((B l) ×ˢ (B m)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l

namespace LevelData

variable (F : LevelData)

/-- Membership in some level. -/
def Mem (x : ℕ) : Prop := ∃ l, x ∈ F.B l

/-- The level of a value, read from its size. -/
def levOf (x : ℕ) : ℕ := Nat.log 4 (x / F.κ)

lemma levOf_eq {l x : ℕ} (hx : x ∈ F.B l) : F.levOf x = l := by
  obtain ⟨h1, h2⟩ := F.hrange l x hx
  unfold levOf
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [Nat.le_div_iff_mul_le F.hκ]; linarith [mul_comm F.κ (4 ^ l)]
  · rw [Nat.div_lt_iff_lt_mul F.hκ]; linarith [mul_comm F.κ (4 ^ (l + 1))]

lemma mem_levOf {x : ℕ} (hx : F.Mem x) : x ∈ F.B (F.levOf x) := by
  obtain ⟨l, hl⟩ := hx
  rw [F.levOf_eq hl]; exact hl

lemma C_pos : 0 < F.C := by
  have h1 := F.card_ge F.l₀ le_rfl
  have h2 := F.card_le F.l₀
  have : 0 < F.c * 2 ^ F.l₀ := mul_pos F.hc (by positivity)
  by_contra h
  push Not at h
  have : F.C * 2 ^ F.l₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
  linarith

lemma nonempty {l : ℕ} (hl : F.l₀ ≤ l) : (F.B l).Nonempty := by
  rw [← Finset.card_pos]
  have := F.card_ge l hl
  have : (0 : ℝ) < (F.B l).card := lt_of_lt_of_le (mul_pos F.hc (by positivity)) this
  exact_mod_cast this

lemma infinite : (Set.ofPred F.Mem).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  obtain ⟨x, hx⟩ := F.nonempty (l := max F.l₀ b) (le_max_left _ _)
  have h1 := (F.hrange _ x hx).1
  have h2 : x ≤ b := hb ⟨_, hx⟩
  have h3 : max F.l₀ b < 4 ^ max F.l₀ b := Nat.lt_pow_self (by norm_num)
  have h4 : 4 ^ max F.l₀ b ≤ F.κ * 4 ^ max F.l₀ b := Nat.le_mul_of_pos_left _ F.hκ
  have h5 : b ≤ max F.l₀ b := le_max_right _ _
  omega

/-- The sequence: the increasing enumeration of the union of the levels. -/
noncomputable def seq : ℕ → ℕ := Nat.nth F.Mem

/-- The level of an index. -/
noncomputable def lev (i : ℕ) : ℕ := F.levOf (F.seq i)

lemma seq_strictMono : StrictMono F.seq := Nat.nth_strictMono F.infinite

lemma seq_mem (i : ℕ) : F.Mem (F.seq i) := Nat.nth_mem_of_infinite F.infinite i

lemma seq_mem_lev (i : ℕ) : F.seq i ∈ F.B (F.lev i) := F.mem_levOf (F.seq_mem i)

lemma exists_index {x : ℕ} (hx : F.Mem x) : ∃ j, F.seq j = x := by
  have : x ∈ Set.range (Nat.nth F.Mem) := by
    rw [Nat.range_nth_of_infinite F.infinite]; exact hx
  exact this

/-- A set of values below the `n`-th term has at most `n` elements. -/
lemma card_le_index (T : Finset ℕ) (hT : ∀ x ∈ T, F.Mem x) (n : ℕ)
    (hlt : ∀ x ∈ T, x < F.seq n) : T.card ≤ n := by
  have : T ⊆ (range n).image F.seq := by
    intro x hx
    obtain ⟨j, rfl⟩ := F.exists_index (hT x hx)
    exact mem_image.2 ⟨j, mem_range.2 (F.seq_strictMono.lt_iff_lt.1 (hlt _ hx)), rfl⟩
  exact (card_le_card this).trans (card_image_le.trans (by simp))

lemma lev_ge (i : ℕ) : F.l₀ ≤ F.lev i := by
  by_contra h
  push Not at h
  have := F.seq_mem_lev i
  rw [F.low _ h] at this
  simp at this

/-- If the level of index `n` is `l + 1 > l₀`, then `n ≥ |B l|`. -/
lemma card_prev_le (n l : ℕ) (hl : F.lev n = l + 1) :
    (F.B l).card ≤ n := by
  apply F.card_le_index _ (fun x hx => ⟨l, hx⟩)
  intro x hx
  have h1 := (F.hrange l x hx).2
  have h2 := (F.hrange _ _ (F.seq_mem_lev n)).1
  rw [hl] at h2
  omega

lemma seq_pos (i : ℕ) : 0 < F.seq i := by
  have h := (F.hrange _ _ (F.seq_mem_lev i)).1
  have : 0 < F.κ * 4 ^ F.lev i := Nat.mul_pos F.hκ (by positivity)
  omega

lemma seq_le (i : ℕ) : (F.seq i : ℝ) ≤ (4 * F.κ : ℝ) * 4 ^ F.lev i := by
  have h := (F.hrange _ _ (F.seq_mem_lev i)).2
  have : (F.seq i : ℝ) < (F.κ * 4 ^ (F.lev i + 1) : ℕ) := by exact_mod_cast h
  push_cast at this
  rw [pow_succ] at this
  linarith

lemma count_lower (i : ℕ) :
    min (F.c / 2) (1 / 2 ^ F.l₀) * 2 ^ F.lev i ≤ (i + 1 : ℝ) := by
  rcases Nat.lt_or_ge F.l₀ (F.lev i) with h | h
  · obtain ⟨l, hl⟩ : ∃ l, F.lev i = l + 1 := ⟨F.lev i - 1, by omega⟩
    have hl0 : F.l₀ ≤ l := by omega
    have h1 := F.card_prev_le i l hl
    have h2 := F.card_ge l hl0
    have h3 : ((F.B l).card : ℝ) ≤ i := by exact_mod_cast h1
    calc min (F.c / 2) (1 / 2 ^ F.l₀) * 2 ^ F.lev i ≤ F.c / 2 * 2 ^ F.lev i :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = F.c * 2 ^ l := by rw [hl, pow_succ]; ring
      _ ≤ i + 1 := by linarith
  · have hle : F.lev i = F.l₀ := le_antisymm h (F.lev_ge i)
    calc min (F.c / 2) (1 / 2 ^ F.l₀) * 2 ^ F.lev i ≤ 1 / 2 ^ F.l₀ * 2 ^ F.lev i :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 := by rw [hle]; field_simp
      _ ≤ i + 1 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith

/-- Values of the levels in an index set, counted through the sequence. -/
lemma card_filter_le (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (Ls : Finset ℕ)
    (hP : ∀ l, P l → l ∈ Ls) :
    ((range N).filter fun i => P (F.lev i)).card ≤ ∑ l ∈ Ls, (F.B l).card := by
  have hinj : Set.InjOn F.seq ↑((range N).filter fun i => P (F.lev i)) :=
    fun x _ y _ h => F.seq_strictMono.injective h
  rw [← card_image_of_injOn hinj]
  refine (card_le_card ?_).trans card_biUnion_le
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  rw [mem_filter] at hi
  exact mem_biUnion.2 ⟨F.lev i, hP _ hi.2, F.seq_mem_lev i⟩

lemma sum_card_le (k : ℕ) : (∑ l ∈ range k, ((F.B l).card : ℝ)) ≤ F.C * 2 ^ k := by
  induction k with
  | zero => simpa using F.C_pos.le
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have := F.card_le k
    have h0 : 0 ≤ F.C * 2 ^ k := mul_nonneg F.C_pos.le (by positivity)
    linarith

lemma hdens (J N : ℕ) (hN : 1 ≤ N) :
    (((range N).filter fun i => F.lev i + J < F.lev (N - 1)).card : ℝ) ≤
      (2 * F.C / F.c) * N / 2 ^ J := by
  set l := F.lev (N - 1) with hl
  have hcount := F.card_filter_le N (fun m => m + J < l) (range (l - J))
    (fun m hm => mem_range.2 (by omega))
  have hcount' : (((range N).filter fun i => F.lev i + J < l).card : ℝ) ≤
      ∑ m ∈ range (l - J), ((F.B m).card : ℝ) := by exact_mod_cast hcount
  have hRHS : 0 ≤ (2 * F.C / F.c) * N / 2 ^ J := by
    have := F.C_pos; have := F.hc; positivity
  by_cases hcase : F.l₀ < l - J
  · -- the level `l - 1` is at least `l₀`, so `N - 1 ≥ |B (l-1)| ≥ c 2^{l-1}`
    obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have hk0 : F.l₀ ≤ k := by omega
    have h1 := F.card_prev_le (N - 1) k (by rw [← hk])
    have h2 := F.card_ge k hk0
    have h3 : ((F.B k).card : ℝ) ≤ N := by
      have : (F.B k).card ≤ N := le_trans h1 (Nat.sub_le N 1)
      exact_mod_cast this
    have hsum := F.sum_card_le (l - J)
    have hpow : (2 : ℝ) ^ (l - J) * 2 ^ J = 2 * 2 ^ k := by
      rw [← pow_add, show l - J + J = k + 1 by omega, pow_succ]; ring
    have hc := F.hc
    have hC := F.C_pos
    have key : F.C * 2 ^ (l - J) ≤ (2 * F.C / F.c) * N / 2 ^ J := by
      rw [le_div_iff₀ (by positivity), mul_assoc, hpow]
      have : F.c * 2 ^ k ≤ N := by linarith
      have e : 2 * F.C / F.c * N = 2 * F.C * (N / F.c) := by ring
      rw [e]
      have : 2 ^ k ≤ (N : ℝ) / F.c := by rw [le_div_iff₀ hc]; linarith
      nlinarith
    linarith
  · -- no level below `l - J` is populated
    have : ∑ m ∈ range (l - J), ((F.B m).card : ℝ) = 0 := by
      apply sum_eq_zero
      intro m hm
      rw [F.low m (by rw [mem_range] at hm; omega)]
      simp
    linarith

/-- The level of index `N - 1` tends to infinity. -/
lemma lev_large (L : ℕ) : ∀ N, F.κ * 4 ^ L + 1 ≤ N → L ≤ F.lev (N - 1) := by
  intro N hN
  by_contra h
  push Not at h
  have h1 := (F.hrange _ _ (F.seq_mem_lev (N - 1))).2
  have h2 : N - 1 ≤ F.seq (N - 1) := F.seq_strictMono.id_le _
  have h3 : F.κ * 4 ^ (F.lev (N - 1) + 1) ≤ F.κ * 4 ^ L :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)
  omega

/-- Bad pairs of values in a window of levels. -/
lemma card_bad_window (Good : Sym2 ℕ → Prop) (J : ℕ) (ε : ℝ) (L l : ℕ) (hL : L + J ≤ l)
    (hb : ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
      ((((F.B l) ×ˢ (F.B m)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, ∃ l₁ l₂, p.1 ∈ F.B l₁ ∧ p.2 ∈ F.B l₂ ∧ l ≤ l₂ + J ∧ l₂ ≤ l₁ ∧ l₁ ≤ l ∧
      ¬ Good s(p.1, p.2)) :
    (P.card : ℝ) ≤ (J + 1) ^ 2 * (ε * 4 ^ l) := by
  have hε : 0 ≤ ε := by
    have := hb l (by omega) l (by omega) le_rfl
    have h0 : (0 : ℝ) ≤ _ := Nat.cast_nonneg
      ((((F.B l) ×ˢ (F.B l)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card)
    by_contra hneg
    push Not at hneg
    have : ε * 4 ^ l < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  set I := (Icc (l - J) l ×ˢ Icc (l - J) l).filter fun q : ℕ × ℕ => q.2 ≤ q.1
  have hsub : P ⊆ I.biUnion fun q =>
      ((F.B q.1) ×ˢ (F.B q.2)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2) := by
    intro p hp
    obtain ⟨l₁, l₂, h1, h2, h3, h4, h5, h6⟩ := hP p hp
    refine mem_biUnion.2 ⟨(l₁, l₂), ?_, ?_⟩
    · simp only [I, mem_filter, mem_product, mem_Icc]; omega
    · simp only [mem_filter, mem_product]; exact ⟨⟨h1, h2⟩, h6⟩
  have h1 : (P.card : ℝ) ≤ ∑ q ∈ I,
      ((((F.B q.1) ×ˢ (F.B q.2)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ q ∈ I, ((((F.B q.1) ×ˢ (F.B q.2)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ)
      ≤ ε * 4 ^ l := by
    intro q hq
    simp only [I, mem_filter, mem_product, mem_Icc] at hq
    refine (hb q.1 (by omega) q.2 (by omega) hq.2).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hq.1.1.2) hε
  have h3 : (I.card : ℝ) ≤ (J + 1) ^ 2 := by
    have : I.card ≤ (J + 1) ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [card_product, Nat.card_Icc]
      have : l + 1 - (l - J) ≤ J + 1 := by omega
      nlinarith
    exact_mod_cast this
  calc (P.card : ℝ) ≤ ∑ q ∈ I, ε * 4 ^ l := h1.trans (sum_le_sum h2)
    _ = I.card * (ε * 4 ^ l) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (J + 1) ^ 2 * (ε * 4 ^ l) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg hε (by positivity))

/-- The window hypothesis of `tendsto_of_window`, for one window `J` and one error `ε`, from a
set `Good` of pairs with distinct sums that misses few pairs of levels at distance at most `J`. -/
lemma window_of (Good : Sym2 ℕ → Prop)
    (hGinj : ∀ s t, Good s → Good t → valSum s = valSum t → s = t) (J : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hbad : ∃ L, ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
      ((((F.B l) ×ˢ (F.B m)).filter fun p : ℕ × ℕ => ¬ Good s(p.1, p.2)).card : ℝ) ≤
        ε * F.c ^ 2 / (4 * (J + 1) ^ 2) * 4 ^ l) :
    ∀ᶠ N : ℕ in atTop, ∃ B : Finset (Sym2 ℕ),
    (B.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
    Set.InjOn (pairSum F.seq)
      ↑(((range N).filter fun i => F.lev (N - 1) ≤ F.lev i + J).sym2 \ B) := by
  have hc := F.hc
  set ε' := ε * F.c ^ 2 / (4 * (J + 1) ^ 2) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨L, hL⟩ := hbad
  rw [eventually_atTop]
  refine ⟨F.κ * 4 ^ (L + J + F.l₀ + 1) + 1, fun N hN => ?_⟩
  have hlev := F.lev_large _ N hN
  set l := F.lev (N - 1) with hl
  set S := (range N).filter fun i => l ≤ F.lev i + J
  refine ⟨S.sym2.filter fun s => ¬ Good (s.map F.seq), ?_, ?_⟩
  · -- the count of exceptional pairs
    set P := (S ×ˢ S).filter fun p : ℕ × ℕ =>
      F.lev p.2 ≤ F.lev p.1 ∧ ¬ Good s(F.seq p.1, F.seq p.2)
    have hsub : S.sym2.filter (fun s => ¬ Good (s.map F.seq)) ⊆
        P.image fun p => s(p.1, p.2) := by
      intro s hs
      rw [mem_filter] at hs
      obtain ⟨hs, hg⟩ := hs
      induction s using Sym2.ind with
      | _ i j =>
        rw [mk_mem_sym2_iff] at hs
        simp only [Sym2.map_mk] at hg
        rcases le_total (F.lev j) (F.lev i) with h | h
        · exact mem_image.2 ⟨(i, j), by simp [P, hs.1, hs.2, h, hg], rfl⟩
        · refine mem_image.2 ⟨(j, i), ?_, Sym2.eq_swap⟩
          rw [Sym2.eq_swap] at hg
          simp [P, hs.1, hs.2, h, hg]
    have hcardP : (P.card : ℝ) ≤ (J + 1) ^ 2 * (ε' * 4 ^ l) := by
      have hinj : Set.InjOn (fun p : ℕ × ℕ => (F.seq p.1, F.seq p.2)) ↑P := by
        intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (F.seq_strictMono.injective h.1) (F.seq_strictMono.injective h.2)
      rw [← card_image_of_injOn hinj]
      refine F.card_bad_window Good J ε' L l (by omega) hL _ ?_
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      simp only [P, S, mem_filter, mem_product, mem_range] at hq
      exact ⟨F.lev q.1, F.lev q.2, F.seq_mem_lev _, F.seq_mem_lev _, by omega, hq.2.1, by
        have h1 := hq.1.1.1
        have : F.lev q.1 ≤ F.lev (N - 1) :=
          F.seq_strictMono.monotone (Nat.le_sub_one_of_lt h1) |> fun hle => by
            have a1 := (F.hrange _ _ (F.seq_mem_lev q.1)).1
            have a2 := (F.hrange _ _ (F.seq_mem_lev (N - 1))).2
            by_contra hc
            push Not at hc
            have : F.κ * 4 ^ (F.lev (N - 1) + 1) ≤ F.κ * 4 ^ F.lev q.1 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hc)
            omega
        exact this, hq.2.2⟩
    -- `N ≥ c 2^{l-1}`
    obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have hk0 : F.l₀ ≤ k := by omega
    have h1 := F.card_prev_le (N - 1) k (by rw [← hk])
    have h2 := F.card_ge k hk0
    have h3 : F.c * 2 ^ k ≤ N := by
      have : ((F.B k).card : ℝ) ≤ N := by
        have : (F.B k).card ≤ N := le_trans h1 (Nat.sub_le N 1)
        exact_mod_cast this
      linarith
    have h4 : F.c ^ 2 * 4 ^ l ≤ 4 * (N : ℝ) ^ 2 := by
      have : (F.c * 2 ^ k) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      have e : (4 : ℝ) ^ l = 4 * (2 ^ k) ^ 2 := by
        rw [hk, pow_succ, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
      rw [e]; nlinarith
    calc ((S.sym2.filter fun s => ¬ Good (s.map F.seq)).card : ℝ)
        ≤ ((P.image fun p => s(p.1, p.2)).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ P.card := by exact_mod_cast card_image_le
      _ ≤ (J + 1) ^ 2 * (ε' * 4 ^ l) := hcardP
      _ = ε / 4 * (F.c ^ 2 * 4 ^ l) := by rw [hε']; field_simp
      _ ≤ ε / 4 * (4 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ε * (N : ℝ) ^ 2 := by ring
  · -- injectivity on the retained pairs
    intro s hs t ht hst
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe, mem_filter, not_and, not_not] at hs ht
    have hgs := hs.2 hs.1
    have hgt := ht.2 ht.1
    rw [pairSum_eq_valSum, pairSum_eq_valSum] at hst
    exact Sym2.map.injective F.seq_strictMono.injective (hGinj _ _ hgs hgt hst)

end LevelData

/-- **The goal from a level family.** The increasing enumeration of the union of the levels of
any `LevelFamily` is a sequence as in the goal. -/
theorem goal_of_levels (F : LevelFamily) : Goal := by
  have hwin : ∀ J : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ B : Finset (Sym2 ℕ),
      (B.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
      Set.InjOn (pairSum F.seq)
        ↑(((range N).filter fun i => F.lev (N - 1) ≤ F.lev i + J).sym2 \ B) := by
    intro J ε hε
    have hc := F.hc
    exact F.window_of F.Good F.inj J ε hε (F.bad J _ (by positivity))
  refine ⟨F.seq, F.seq_strictMono, F.seq_pos, ?_, ?_⟩
  · have hc' : 0 < min (F.c / 2) (1 / 2 ^ F.l₀) := lt_min (by linarith [F.hc]) (by positivity)
    exact growth_of_levels F.seq F.lev _ _ hc' F.seq_le F.count_lower
  · exact tendsto_of_window F.seq F.lev _ F.hdens hwin

end CillerueloQuasiSidon
