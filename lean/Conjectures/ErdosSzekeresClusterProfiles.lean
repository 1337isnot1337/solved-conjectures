import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-!
# Erdős–Szekeres: exact convex-chain profiles for ordered clusters

Formalization of `results/erdos-szekeres-ordered-cluster-profiles/PROOF.md`.

* Points live in `ℝ × ℝ`; `orient` is the orientation determinant; caps and cups are
  `σ`-chains (`IsChain`), every x-ordered triple having orientation sign `σ = -1` (cap) or
  `σ = 1` (cup); convex position is Mathlib's `ConvexIndependent`.
* `OrderedCluster` packages a point set with distinct x-coordinates in general position,
  consecutive x-blocks and uniform mixed orientations, with one representative per block.
* `OrderedCluster.chain_exact`, `maxCap_eq`, `maxCup_eq`: exact cap/cup gluing.
* `OrderedCluster.conv_exact`, `maxConv_eq`: exact convex-position gluing.
* `OrderedCluster.threshold_of_convex_quotient`, `threshold_of_profile_bound`: the two
  threshold corollaries, using `sum_two_pow_pred_le` and `F_superadditive`/`sum_F_le_two_pow`.
-/

namespace ErdosSzekeresClusterProfiles

open Finset

/-! ## Part 1. The combinatorial inequalities -/

/-- `2^(a-1) + 2^(b-1) ≤ 2^(a+b-1)` for positive integers. -/
theorem two_pow_pred_add_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ (a - 1) + 2 ^ (b - 1) ≤ 2 ^ (a + b - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : a + 1 + (b + 1) - 1 = (a + b) + 1 := by omega
  simp only [Nat.add_sub_cancel, this, pow_succ]
  omega

/-- The repeated form: `∑ 2^(a_i - 1) ≤ 2^(∑ a_i - 1)` for a nonempty family of
positive integers. -/
theorem sum_two_pow_pred_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, 2 ^ (f i - 1) ≤ 2 ^ (∑ i ∈ s, f i - 1) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have h1 : 1 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hf' : ∀ i ∈ s, 1 ≤ f i := fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have ih := ih hf'
    have hpos : 1 ≤ ∑ i ∈ s, f i := by
      obtain ⟨x, hx⟩ := hs
      exact le_trans (hf' x hx) (Finset.single_le_sum (fun i _ => Nat.zero_le _) hx)
    calc 2 ^ (f a - 1) + ∑ i ∈ s, 2 ^ (f i - 1)
        ≤ 2 ^ (f a - 1) + 2 ^ (∑ i ∈ s, f i - 1) := by omega
      _ ≤ 2 ^ (f a + ∑ i ∈ s, f i - 1) := two_pow_pred_add_le _ _ h1 hpos

/-- The binomial lower tail `F_N(s) = ∑_{j < s} binom(N, j)`. -/
def F (N s : ℕ) : ℕ := ∑ j ∈ range s, N.choose j

lemma choose_mono_lowerHalf (N : ℕ) : ∀ d y, 2 * (y + d) ≤ N →
    N.choose y ≤ N.choose (y + d) := by
  intro d
  induction d with
  | zero => intro y _; simp
  | succ d ih =>
    intro y hy
    have h1 := ih y (by omega)
    have h2 : N.choose (y + d) ≤ N.choose (y + d + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by omega)
    simpa [Nat.add_assoc] using le_trans h1 h2

/-- If `y ≤ x` and `x + y ≤ N` then `binom(N,y) ≤ binom(N,x)`. -/
lemma choose_le_choose_of_sum_le {N x y : ℕ} (hxy : y ≤ x) (hs : x + y ≤ N) :
    N.choose y ≤ N.choose x := by
  by_cases h : 2 * x ≤ N
  · have := choose_mono_lowerHalf N (x - y) y (by omega)
    simpa [Nat.add_sub_cancel' hxy] using this
  · have hxN : x ≤ N := by omega
    rw [← Nat.choose_symm hxN]
    have := choose_mono_lowerHalf N (N - x - y) y (by omega)
    have e : y + (N - x - y) = N - x := by omega
    simpa [e] using this

/-- Window sums of length `b` starting at `a`. -/
def W (N b a : ℕ) : ℕ := ∑ j ∈ range b, N.choose (a + j)

lemma F_add (N a b : ℕ) : F N (a + b) = F N a + W N b a := by
  unfold F W; rw [Finset.sum_range_add]

lemma W_succ (N b a : ℕ) : W N b (a + 1) + N.choose a = W N b a + N.choose (a + b) := by
  unfold W
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : a + 1 + b = a + (b + 1) := by omega
    rw [e1]
    have e2 : a + (b + 1) = a + b + 1 := by omega
    omega

lemma W_zero_eq (N b : ℕ) : W N b 0 = F N b := by simp [W, F]

lemma W_reflect (N b : ℕ) (hb : b ≤ N + 1) : W N b (N + 1 - b) = W N b 0 := by
  unfold W
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have e : N + 1 - b + (b - 1 - j) = N - j := by omega
  rw [e, Nat.choose_symm (by omega)]
  simp

lemma W_forward (N b : ℕ) : ∀ a, 2 * a + b ≤ N + 2 → W N b 0 ≤ W N b a := by
  intro a
  induction a with
  | zero => intro _; exact le_rfl
  | succ a ih =>
    intro h
    have h1 := ih (by omega)
    have h2 : N.choose a ≤ N.choose (a + b) := choose_le_choose_of_sum_le (by omega) (by omega)
    have h3 := W_succ N b a
    omega

lemma W_backward (N b : ℕ) (hb : b ≤ N + 1) : ∀ c a, a + c = N + 1 - b → N ≤ 2 * a + b →
    W N b (N + 1 - b) ≤ W N b a := by
  intro c
  induction c with
  | zero => intro a h _; rw [show a = N + 1 - b by omega]
  | succ c ih =>
    intro a h h'
    have h1 := ih (a + 1) (by omega) (by omega)
    have h2 : N.choose (a + b) ≤ N.choose a := by
      have hab : a + b ≤ N := by omega
      rw [← Nat.choose_symm hab, ← Nat.choose_symm (show a ≤ N by omega)]
      exact choose_le_choose_of_sum_le (by omega) (by omega)
    have h3 := W_succ N b a
    omega

lemma W_ge (N a b : ℕ) (h : a + b ≤ N + 1) : F N b ≤ W N b a := by
  rw [← W_zero_eq]
  by_cases h2 : 2 * a + b ≤ N + 2
  · exact W_forward N b a h2
  · rw [← W_reflect N b (by omega)]
    exact W_backward N b (by omega) (N + 1 - b - a) a (by omega) (by omega)

/-- The binomial window inequality `F_N(a) + F_N(b) ≤ F_N(a+b)` for `a + b ≤ N + 1`. -/
theorem F_superadditive (N a b : ℕ) (h : a + b ≤ N + 1) : F N a + F N b ≤ F N (a + b) := by
  rw [F_add]; have := W_ge N a b h; omega

lemma F_mono (N : ℕ) {a b : ℕ} (h : a ≤ b) : F N a ≤ F N b := by
  unfold F
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

lemma F_top (N : ℕ) : F N (N + 1) = 2 ^ N := by
  unfold F; exact Nat.sum_range_choose N

lemma sum_F_le_F_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℕ)
    (h : ∑ i ∈ s, f i ≤ N + 1) : ∑ i ∈ s, F N (f i) ≤ F N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    rw [Finset.sum_insert ha]
    have := ih (by omega)
    have := F_superadditive N (f a) (∑ i ∈ s, f i) h
    omega

/-- The merged binomial bound: if `∑ s_i ≤ N + 1` then `∑ F_N(s_i) ≤ 2^N`. -/
theorem sum_F_le_two_pow {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℕ)
    (h : ∑ i ∈ s, f i ≤ N + 1) : ∑ i ∈ s, F N (f i) ≤ 2 ^ N := by
  calc ∑ i ∈ s, F N (f i) ≤ F N (∑ i ∈ s, f i) := sum_F_le_F_sum N s f h
    _ ≤ F N (N + 1) := F_mono N h
    _ = 2 ^ N := F_top N

/-! ## Part 2. Points, orientations, caps, cups and convex position -/

noncomputable section
open Classical

/-- Points of the real plane `ℝ²`. -/
abbrev Pt := ℝ × ℝ

/-- The orientation determinant of an ordered triple. -/
def orient (p q r : Pt) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- A `σ`-chain: every triple in increasing x-order has orientation of sign `σ`.
For `σ = -1` this is a cap, for `σ = 1` a cup. -/
def IsChain (σ : ℝ) (S : Set Pt) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p.1 < q.1 → q.1 < r.1 → 0 < σ * orient p q r

/-- A cap: a chain in increasing x-order with strictly decreasing slopes. -/
def IsCap (S : Set Pt) : Prop := IsChain (-1) S

/-- A cup: a chain in increasing x-order with strictly increasing slopes. -/
def IsCup (S : Set Pt) : Prop := IsChain 1 S

/-- Convex position, using Mathlib's `ConvexIndependent`. -/
def ConvexPosition (S : Set Pt) : Prop := ConvexIndependent ℝ (Subtype.val : S → Pt)

lemma convexPosition_iff (S : Set Pt) :
    ConvexPosition S ↔ ∀ p ∈ S, p ∉ convexHull ℝ (S \ {p}) :=
  convexIndependent_set_iff_notMem_convexHull_sdiff

/-- Sanity check of the cap convention: for `p.1 < q.1 < r.1`, a negative orientation
means exactly that the slope of `pq` exceeds the slope of `qr`. -/
lemma orient_neg_iff_slope {p q r : Pt} (h1 : p.1 < q.1) (h2 : q.1 < r.1) :
    orient p q r < 0 ↔ (r.2 - q.2) / (r.1 - q.1) < (q.2 - p.2) / (q.1 - p.1) := by
  have a1 : 0 < q.1 - p.1 := by linarith
  have a2 : 0 < r.1 - q.1 := by linarith
  rw [div_lt_div_iff₀ a2 a1]
  unfold orient
  constructor <;> intro h <;> nlinarith

lemma isChain_mono {σ : ℝ} {S T : Set Pt} (h : S ⊆ T) (hT : IsChain σ T) : IsChain σ S :=
  fun p hp q hq r hr h1 h2 => hT p (h hp) q (h hq) r (h hr) h1 h2

lemma isChain_singleton (σ : ℝ) (p : Pt) : IsChain σ ({p} : Set Pt) := by
  intro a ha b hb c hc h1 h2
  simp only [Set.mem_singleton_iff] at ha hb
  subst ha; subst hb; exact absurd h1 (lt_irrefl _)

lemma four_point {σ : ℝ} {a b c d : Pt} (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h1 : 0 < σ * orient a b c) (h2 : 0 < σ * orient b c d) :
    0 < σ * orient a b d ∧ 0 < σ * orient a c d := by
  have k1 : (c.1 - b.1) * (σ * orient a b d) =
      (d.1 - b.1) * (σ * orient a b c) + (b.1 - a.1) * (σ * orient b c d) := by
    unfold orient; ring
  have k2 : (c.1 - b.1) * (σ * orient a c d) =
      (c.1 - a.1) * (σ * orient b c d) + (d.1 - c.1) * (σ * orient a b c) := by
    unfold orient; ring
  constructor
  · have : 0 < (c.1 - b.1) * (σ * orient a b d) := by
      rw [k1]; exact add_pos (mul_pos (by linarith) h1) (mul_pos (by linarith) h2)
    exact pos_of_mul_pos_right this (by linarith)
  · have : 0 < (c.1 - b.1) * (σ * orient a c d) := by
      rw [k2]; exact add_pos (mul_pos (by linarith) h2) (mul_pos (by linarith) h1)
    exact pos_of_mul_pos_right this (by linarith)

/-- Points of `S` strictly between `p` and `r` in x-order. -/
def between (S : Finset Pt) (p r : Pt) : Finset Pt := S.filter (fun s => p.1 < s.1 ∧ s.1 < r.1)

/-- Local-to-global principle: it suffices to check x-consecutive triples. -/
lemma isChain_of_consecutive (σ : ℝ) (S : Finset Pt)
    (hloc : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p.1 < q.1 → q.1 < r.1 →
      (∀ s ∈ S, ¬ (p.1 < s.1 ∧ s.1 < q.1)) → (∀ s ∈ S, ¬ (q.1 < s.1 ∧ s.1 < r.1)) →
      0 < σ * orient p q r) : IsChain σ (S : Set Pt) := by
  suffices H : ∀ n, ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p.1 < q.1 → q.1 < r.1 →
      (between S p r).card = n → 0 < σ * orient p q r by
    intro p hp q hq r hr h1 h2; exact H _ p hp q hq r hr h1 h2 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp q hq r hr hpq hqr hn
  have sub : ∀ x y : Pt, p.1 ≤ x.1 → y.1 ≤ r.1 → between S x y ⊆ between S p r := by
    intro x y hx hy z hz
    simp only [between, Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  by_cases hA : ∃ s ∈ S, p.1 < s.1 ∧ s.1 < q.1
  · obtain ⟨s, hs, h1, h2⟩ := hA
    have c1 : (between S p q).card < n := by
      rw [← hn]; apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (sub p q le_rfl hqr.le)]
      exact ⟨q, by simp [between, hq, hpq, hqr], by simp [between]⟩
    have c2 : (between S s r).card < n := by
      rw [← hn]; apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (sub s r h1.le le_rfl)]
      exact ⟨s, by simp [between, hs, h1]; linarith, by simp [between]⟩
    have e1 := ih _ c1 p hp s hs q hq h1 h2 rfl
    have e2 := ih _ c2 s hs q hq r hr h2 hqr rfl
    exact (four_point h1 h2 hqr e1 e2).2
  · by_cases hB : ∃ s ∈ S, q.1 < s.1 ∧ s.1 < r.1
    · obtain ⟨s, hs, h1, h2⟩ := hB
      have c1 : (between S p s).card < n := by
        rw [← hn]; apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (sub p s le_rfl h2.le)]
        exact ⟨s, by simp [between, hs, h2]; linarith, by simp [between]⟩
      have c2 : (between S q r).card < n := by
        rw [← hn]; apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (sub q r hpq.le le_rfl)]
        exact ⟨q, by simp [between, hq, hpq, hqr], by simp [between]⟩
      have e1 := ih _ c1 p hp q hq s hs hpq h1 rfl
      have e2 := ih _ c2 q hq s hs r hr h1 h2 rfl
      exact (four_point hpq h1 h2 e1 e2).1
    · push Not at hA hB
      exact hloc p hp q hq r hr hpq hqr (fun s hs h => absurd h.2 (not_lt.2 (hA s hs h.1)))
        (fun s hs h => absurd h.2 (not_lt.2 (hB s hs h.1)))

/-- Chains are characterized by their x-consecutive triples. -/
theorem isChain_iff_consecutive (σ : ℝ) (S : Finset Pt) :
    IsChain σ (S : Set Pt) ↔ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p.1 < q.1 → q.1 < r.1 →
      (∀ s ∈ S, ¬ (p.1 < s.1 ∧ s.1 < q.1)) → (∀ s ∈ S, ¬ (q.1 < s.1 ∧ s.1 < r.1)) →
      0 < σ * orient p q r :=
  ⟨fun h p hp q hq r hr h1 h2 _ _ => h p hp q hq r hr h1 h2, isChain_of_consecutive σ S⟩

/-! ## Part 3. Caps, cups and convex position -/

lemma not_mem_convexHull_of_functional {S : Set Pt} {p : Pt} (α β : ℝ)
    (h : ∀ q ∈ S, α * q.1 + β * q.2 < α * p.1 + β * p.2) : p ∉ convexHull ℝ S := by
  intro hp
  have hconv : Convex ℝ {w : Pt | α * w.1 + β * w.2 < α * p.1 + β * p.2} := by
    apply convex_halfSpace_lt
    exact ⟨fun x y => by simp; ring, fun c x => by simp [smul_eq_mul]; ring⟩
  have := convexHull_min (fun q hq => h q hq) hconv hp
  exact lt_irrefl (α * p.1 + β * p.2) this

lemma orient_slope_identity {q p w : Pt} (h1 : q.1 < p.1) (h2 : p.1 < w.1) :
    orient q p w = (p.1 - q.1) * (w.1 - p.1) *
      ((w.2 - p.2) / (w.1 - p.1) - (p.2 - q.2) / (p.1 - q.1)) := by
  have a1 : p.1 - q.1 ≠ 0 := by linarith
  have a2 : w.1 - p.1 ≠ 0 := by linarith
  unfold orient; field_simp; ring

/-- Per-point step of the sufficiency direction: an interior vertex of one hull chain is
not in the convex hull of the remaining points. -/
lemma not_mem_hull_chain_point {σ : ℝ} (T X Y : Finset Pt) (a b p : Pt)
    (hinj : Set.InjOn Prod.fst (T : Set Pt))
    (hXT : X ⊆ T) (hTXY : ∀ q ∈ T, q ∈ X ∨ q ∈ Y)
    (haX : a ∈ X) (hbX : b ∈ X) (hpX : p ∈ X) (hpa : a.1 < p.1) (hpb : p.1 < b.1)
    (hX : IsChain σ (X : Set Pt))
    (hY : ∀ q ∈ Y, q ≠ a → q ≠ b → a.1 < q.1 ∧ q.1 < b.1 ∧ 0 < -σ * orient a q b) :
    p ∉ convexHull ℝ ((T : Set Pt) \ {p}) := by
  set g : Pt → ℝ := fun q => σ * ((p.2 - q.2) / (p.1 - q.1)) with hg
  set g' : Pt → ℝ := fun w => σ * ((w.2 - p.2) / (w.1 - p.1)) with hg'
  set Lf := (X.filter (fun q => q.1 < p.1)).image g
  set Rt := (X.filter (fun q => p.1 < q.1)).image g'
  have hLf : Lf.Nonempty := ⟨g a, Finset.mem_image.2 ⟨a, by simp [haX, hpa], rfl⟩⟩
  have hRt : Rt.Nonempty := ⟨g' b, Finset.mem_image.2 ⟨b, by simp [hbX, hpb], rfl⟩⟩
  set M1 := Lf.max' hLf
  set M2 := Rt.min' hRt
  have hM : M1 < M2 := by
    obtain ⟨q0, hq0, e0⟩ := Finset.mem_image.1 (Finset.max'_mem Lf hLf)
    obtain ⟨w0, hw0, f0⟩ := Finset.mem_image.1 (Finset.min'_mem Rt hRt)
    simp only [Finset.mem_filter] at hq0 hw0
    have ho := hX q0 hq0.1 p hpX w0 hw0.1 hq0.2 hw0.2
    rw [orient_slope_identity hq0.2 hw0.2] at ho
    have hpos : 0 < (p.1 - q0.1) * (w0.1 - p.1) := mul_pos (by linarith [hq0.2]) (by linarith [hw0.2])
    have : 0 < σ * ((w0.2 - p.2) / (w0.1 - p.1) - (p.2 - q0.2) / (p.1 - q0.1)) := by
      have h' : 0 < (p.1 - q0.1) * (w0.1 - p.1) *
          (σ * ((w0.2 - p.2) / (w0.1 - p.1) - (p.2 - q0.2) / (p.1 - q0.1))) := by
        have := ho; nlinarith [this]
      exact pos_of_mul_pos_right h' hpos.le
    show Lf.max' hLf < Rt.min' hRt
    rw [← e0, ← f0]
    simp only [hg, hg']
    nlinarith [this]
  set μ := (M1 + M2) / 2 with hμ
  have hleft : ∀ q ∈ X, q.1 < p.1 → μ * q.1 + (-σ) * q.2 < μ * p.1 + (-σ) * p.2 := by
    intro q hq hqp
    have h1 : g q ≤ M1 := Finset.le_max' Lf _ (Finset.mem_image.2 ⟨q, by simp [hq, hqp], rfl⟩)
    have h2 : g q < μ := by rw [hμ]; linarith
    simp only [hg] at h2
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)] at h2
    nlinarith
  have hright : ∀ q ∈ X, p.1 < q.1 → μ * q.1 + (-σ) * q.2 < μ * p.1 + (-σ) * p.2 := by
    intro q hq hqp
    have h1 : M2 ≤ g' q := Finset.min'_le Rt _ (Finset.mem_image.2 ⟨q, by simp [hq, hqp], rfl⟩)
    have h2 : μ < g' q := by rw [hμ]; linarith
    simp only [hg'] at h2
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith)] at h2
    nlinarith
  have hXcase : ∀ q ∈ X, q ≠ p → μ * q.1 + (-σ) * q.2 < μ * p.1 + (-σ) * p.2 := by
    intro q hq hqp
    have hne : q.1 ≠ p.1 := fun h => hqp (hinj (hXT hq) (hXT hpX) h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hleft q hq h
    · exact hright q hq h
  apply not_mem_convexHull_of_functional μ (-σ)
  intro q hq
  obtain ⟨hqT, hqp⟩ := hq
  have hqp : q ≠ p := by simpa using hqp
  rcases hTXY q hqT with hqX | hqY
  · exact hXcase q hqX hqp
  · by_cases hqa : q = a
    · subst hqa; exact hXcase q haX hqp
    by_cases hqb : q = b
    · subst hqb; exact hXcase q hbX hqp
    obtain ⟨h1, h2, h3⟩ := hY q hqY hqa hqb
    have fa := hXcase a haX (fun h => by rw [h] at hpa; exact lt_irrefl _ hpa)
    have fb := hXcase b hbX (fun h => by rw [h] at hpb; exact lt_irrefl _ hpb)
    have key : (b.1 - a.1) * (μ * q.1 + (-σ) * q.2) =
        (b.1 - q.1) * (μ * a.1 + (-σ) * a.2) + (q.1 - a.1) * (μ * b.1 + (-σ) * b.2)
          + σ * orient a q b := by unfold orient; ring
    have i1 := mul_lt_mul_of_pos_left fa (show 0 < b.1 - q.1 by linarith)
    have i2 := mul_lt_mul_of_pos_left fb (show 0 < q.1 - a.1 by linarith)
    have i3 : σ * orient a q b < 0 := by nlinarith
    have : (b.1 - a.1) * (μ * q.1 + (-σ) * q.2) < (b.1 - a.1) * (μ * p.1 + (-σ) * p.2) := by
      rw [key]; nlinarith
    exact lt_of_mul_lt_mul_left this (by linarith)

/-- Sufficiency: a cap above the chord and a cup below it, sharing the extreme points,
form a set in convex position. -/
theorem convexPosition_of_cap_cup (T A D : Finset Pt) (a b : Pt)
    (hinj : Set.InjOn Prod.fst (T : Set Pt))
    (hAT : A ⊆ T) (hDT : D ⊆ T) (hTAD : ∀ q ∈ T, q ∈ A ∨ q ∈ D)
    (haA : a ∈ A) (hbA : b ∈ A) (haD : a ∈ D) (hbD : b ∈ D) (hab : a.1 < b.1)
    (hA : IsCap (A : Set Pt)) (hD : IsCup (D : Set Pt))
    (hAside : ∀ q ∈ A, q ≠ a → q ≠ b → a.1 < q.1 ∧ q.1 < b.1 ∧ orient a q b < 0)
    (hDside : ∀ q ∈ D, q ≠ a → q ≠ b → a.1 < q.1 ∧ q.1 < b.1 ∧ 0 < orient a q b) :
    ConvexPosition (T : Set Pt) := by
  rw [convexPosition_iff]
  intro p hp
  have hx : ∀ q ∈ T, q ≠ a → q ≠ b → a.1 < q.1 ∧ q.1 < b.1 := by
    intro q hq h1 h2
    rcases hTAD q hq with h | h
    · exact ⟨(hAside q h h1 h2).1, (hAside q h h1 h2).2.1⟩
    · exact ⟨(hDside q h h1 h2).1, (hDside q h h1 h2).2.1⟩
  by_cases hpa : p = a
  · subst hpa
    apply not_mem_convexHull_of_functional (-1) 0
    intro q ⟨hq, hqp⟩
    have hqp : q ≠ p := by simpa using hqp
    by_cases hqb : q = b
    · subst hqb; linarith
    · have := (hx q hq hqp hqb).1; linarith
  by_cases hpb : p = b
  · subst hpb
    apply not_mem_convexHull_of_functional 1 0
    intro q ⟨hq, hqp⟩
    have hqp : q ≠ p := by simpa using hqp
    by_cases hqa : q = a
    · subst hqa; linarith
    · have := (hx q hq hqa hqp).2; linarith
  have hpx := hx p (by simpa using hp) hpa hpb
  rcases hTAD p (by simpa using hp) with hpA | hpD
  · refine not_mem_hull_chain_point (σ := -1) T A D a b p hinj hAT hTAD haA hbA hpA
      hpx.1 hpx.2 hA ?_
    intro q hq h1 h2
    obtain ⟨u, v, w⟩ := hDside q hq h1 h2
    exact ⟨u, v, by simpa using w⟩
  · refine not_mem_hull_chain_point (σ := 1) T D A a b p hinj hDT
      (fun q hq => (hTAD q hq).symm) haD hbD hpD hpx.1 hpx.2 hD ?_
    intro q hq h1 h2
    obtain ⟨u, v, w⟩ := hAside q hq h1 h2
    exact ⟨u, v, by linarith⟩

/-- A point strictly between two points of a vertical line lies on their segment. -/
lemma mem_segment_vertical (c m v : Pt) (h1 : c.1 = v.1) (h2 : m.1 = v.1)
    (h : 0 < (v.2 - c.2) * (m.2 - v.2)) : v ∈ segment ℝ c m := by
  set D1 := v.2 - c.2 with hD1
  set D2 := m.2 - v.2 with hD2
  have hne : D1 + D2 ≠ 0 := by
    intro h0; have : D2 = -D1 := by linarith
    rw [this] at h; nlinarith [sq_nonneg D1]
  have hcoef : 0 ≤ D2 / (D1 + D2) ∧ 0 ≤ D1 / (D1 + D2) := by
    rcases lt_or_gt_of_ne (show D1 ≠ 0 by rintro h0; rw [h0] at h; simp at h) with h3 | h3
    · have : D2 < 0 := by
        by_contra h4; push Not at h4; nlinarith [mul_nonpos_of_nonpos_of_nonneg h3.le h4]
      exact ⟨div_nonneg_of_nonpos this.le (by linarith), div_nonneg_of_nonpos h3.le (by linarith)⟩
    · have : 0 < D2 := by
        by_contra h4; push Not at h4; nlinarith [mul_nonpos_of_nonneg_of_nonpos h3.le h4]
      exact ⟨div_nonneg this.le (by linarith), div_nonneg h3.le (by linarith)⟩
  refine ⟨D2 / (D1 + D2), D1 / (D1 + D2), hcoef.1, hcoef.2, ?_, ?_⟩
  · field_simp; ring
  · ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, h1, h2]
      field_simp; ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      field_simp; simp only [hD1, hD2]; ring

/-- Necessity: in a set in convex position (distinct x-coordinates, general position),
the extreme points together with the points on one side of the chord form a chain:
a cap above the chord (`σ = -1`) and a cup below it (`σ = 1`). -/
theorem isChain_side_of_convexPosition {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (T : Finset Pt) (a b : Pt)
    (hT : ConvexPosition (T : Set Pt))
    (hgen : ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, p ≠ q → q ≠ r → p ≠ r → orient p q r ≠ 0)
    (ha : a ∈ T) (hb : b ∈ T) (hamin : ∀ q ∈ T, a.1 ≤ q.1) (hbmax : ∀ q ∈ T, q.1 ≤ b.1) :
    IsChain σ ((T.filter (fun q => q = a ∨ q = b ∨ 0 < σ * orient a q b) : Finset Pt) :
      Set Pt) := by
  intro u hu v hv w hw huv hvw
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu hv hw
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hva : v ≠ a := by
    rintro rfl; linarith [hamin u hu.1]
  have hvb : v ≠ b := by
    rintro rfl; linarith [hbmax w hw.1]
  have hab : a.1 < b.1 := by linarith [hamin u hu.1, hbmax w hw.1]
  have havb : 0 < σ * orient a v b := by
    rcases hv.2 with h | h | h
    · exact absurd h hva
    · exact absurd h hvb
    · exact h
  by_contra hneg
  have hne : orient u v w ≠ 0 := hgen u hu.1 v hv.1 w hw.1
    (by rintro rfl; exact lt_irrefl _ huv) (by rintro rfl; exact lt_irrefl _ hvw)
    (by rintro rfl; linarith)
  have huvw : σ * orient u v w < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero (show σ ≠ 0 by rcases hσ with rfl | rfl <;> norm_num) hne)
      with h | h
    · exact h
    · exact absurd h hneg
  rw [convexPosition_iff] at hT
  apply hT v hv.1
  set c : Pt := (v.1, a.2 + (v.1 - a.1) / (b.1 - a.1) * (b.2 - a.2)) with hc
  set m : Pt := (v.1, u.2 + (v.1 - u.1) / (w.1 - u.1) * (w.2 - u.2)) with hm
  have hba : 0 < b.1 - a.1 := by linarith
  have hwu : 0 < w.1 - u.1 := by linarith
  have hva' : a.1 < v.1 := lt_of_le_of_lt (hamin u hu.1) huv
  have hvb' : v.1 < b.1 := lt_of_lt_of_le hvw (hbmax w hw.1)
  have hcseg : c ∈ segment ℝ a b := by
    refine ⟨(b.1 - v.1) / (b.1 - a.1), (v.1 - a.1) / (b.1 - a.1),
      div_nonneg (by linarith) hba.le, div_nonneg (by linarith) hba.le, ?_, ?_⟩
    · field_simp; ring
    · ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hc]; field_simp; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hc]; field_simp; ring
  have hmseg : m ∈ segment ℝ u w := by
    refine ⟨(w.1 - v.1) / (w.1 - u.1), (v.1 - u.1) / (w.1 - u.1),
      div_nonneg (by linarith) hwu.le, div_nonneg (by linarith) hwu.le, ?_, ?_⟩
    · field_simp; ring
    · ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hm]; field_simp; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, hm]; field_simp; ring
  have e1 : (v.2 - c.2) * (b.1 - a.1) = -orient a v b := by
    simp only [hc]; unfold orient; field_simp; ring
  have e2 : (m.2 - v.2) * (w.1 - u.1) = orient u v w := by
    simp only [hm]; unfold orient; field_simp; ring
  have s1 : σ * (v.2 - c.2) < 0 := by
    have : σ * (v.2 - c.2) * (b.1 - a.1) < 0 := by rw [mul_assoc, e1]; linarith
    by_contra h4; push Not at h4; nlinarith [mul_nonneg h4 hba.le]
  have s2 : σ * (m.2 - v.2) < 0 := by
    have : σ * (m.2 - v.2) * (w.1 - u.1) < 0 := by rw [mul_assoc, e2]; linarith
    by_contra h4; push Not at h4; nlinarith [mul_nonneg h4 hwu.le]
  have hprod : 0 < (v.2 - c.2) * (m.2 - v.2) := by
    have : (v.2 - c.2) * (m.2 - v.2) = (σ * (v.2 - c.2)) * (σ * (m.2 - v.2)) := by
      have : (σ * (v.2 - c.2)) * (σ * (m.2 - v.2)) = (σ * σ) * ((v.2 - c.2) * (m.2 - v.2)) := by
        ring
      rw [this, hσσ, one_mul]
    rw [this]; exact mul_pos_of_neg_of_neg s1 s2
  have hvseg : v ∈ segment ℝ c m := mem_segment_vertical c m v rfl rfl hprod
  have memS : ∀ x ∈ T, x ≠ v → x ∈ ((T : Set Pt) \ {v}) := fun x hx hxv =>
    ⟨hx, by simpa using hxv⟩
  have hua : u ≠ v := by rintro rfl; exact lt_irrefl _ huv
  have hwv : w ≠ v := by rintro rfl; exact lt_irrefl _ hvw
  have hcH := segment_subset_convexHull (𝕜 := ℝ) (memS a ha hva.symm) (memS b hb hvb.symm) hcseg
  have hmH := segment_subset_convexHull (𝕜 := ℝ) (memS u hu.1 hua) (memS w hw.1 hwv) hmseg
  exact (convex_convexHull ℝ _).segment_subset hcH hmH hvseg

/-! ## Part 4. Maximum sizes -/

/-- The largest number of vertices of a `σ`-chain (cap for `σ = -1`, cup for `σ = 1`)
inside `X`. -/
def maxChain (σ : ℝ) (X : Finset Pt) : ℕ :=
  (X.powerset.filter (fun S : Finset Pt => IsChain σ (S : Set Pt))).sup Finset.card

/-- The largest number of points of `X` in convex position. -/
def maxConv (X : Finset Pt) : ℕ :=
  (X.powerset.filter (fun S : Finset Pt => ConvexPosition (S : Set Pt))).sup Finset.card

lemma le_maxChain {σ : ℝ} {S X : Finset Pt} (hSX : S ⊆ X) (hS : IsChain σ (S : Set Pt)) :
    S.card ≤ maxChain σ X :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSX, hS⟩)

lemma exists_maxChain (σ : ℝ) (X : Finset Pt) :
    ∃ S ⊆ X, IsChain σ (S : Set Pt) ∧ S.card = maxChain σ X := by
  obtain ⟨S, hS, e⟩ := Finset.exists_mem_eq_sup
    (X.powerset.filter (fun S : Finset Pt => IsChain σ (S : Set Pt)))
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset X, by
      intro p hp; simp at hp⟩⟩ Finset.card
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
  exact ⟨S, Finset.mem_powerset.1 h1, h2, e.symm⟩

lemma le_maxConv {S X : Finset Pt} (hSX : S ⊆ X) (hS : ConvexPosition (S : Set Pt)) :
    S.card ≤ maxConv X :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSX, hS⟩)

lemma convexPosition_empty : ConvexPosition ((∅ : Finset Pt) : Set Pt) := by
  rw [convexPosition_iff]; intro p hp; simp at hp

lemma convexPosition_singleton (p : Pt) : ConvexPosition (({p} : Finset Pt) : Set Pt) := by
  rw [convexPosition_iff]; intro q hq
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hq
  subst hq; simp

lemma exists_maxConv (X : Finset Pt) :
    ∃ S ⊆ X, ConvexPosition (S : Set Pt) ∧ S.card = maxConv X := by
  obtain ⟨S, hS, e⟩ := Finset.exists_mem_eq_sup
    (X.powerset.filter (fun S : Finset Pt => ConvexPosition (S : Set Pt)))
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset X, convexPosition_empty⟩⟩ Finset.card
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
  exact ⟨S, Finset.mem_powerset.1 h1, h2, e.symm⟩

lemma isChain_of_card_le_one {σ : ℝ} {S : Finset Pt} (h : S.card ≤ 1) :
    IsChain σ (S : Set Pt) := by
  intro p hp q hq r hr h1 h2
  exfalso
  have := Finset.card_le_one.1 h p hp q hq
  subst this; exact lt_irrefl _ h1

lemma one_le_maxChain {σ : ℝ} {X : Finset Pt} (hX : X.Nonempty) : 1 ≤ maxChain σ X := by
  obtain ⟨p, hp⟩ := hX
  have := le_maxChain (σ := σ) (Finset.singleton_subset_iff.2 hp)
    (by rw [Finset.coe_singleton]; exact isChain_singleton σ p)
  simpa using this

lemma one_le_maxConv {X : Finset Pt} (hX : X.Nonempty) : 1 ≤ maxConv X := by
  obtain ⟨p, hp⟩ := hX
  have := le_maxConv (Finset.singleton_subset_iff.2 hp) (convexPosition_singleton p)
  simpa using this

lemma sign_aux {σ o o' : ℝ} (hσ : σ = 1 ∨ σ = -1) (ho : o ≠ 0) (ho' : o' ≠ 0)
    (h : 0 < o ↔ 0 < o') : 0 < σ * o ↔ 0 < σ * o' := by
  rcases hσ with rfl | rfl
  · simpa using h
  · simp only [neg_one_mul, neg_pos]
    constructor
    · intro h1
      rcases lt_or_gt_of_ne ho' with h2 | h2
      · exact h2
      · exact absurd (h.2 h2) (not_lt.2 h1.le)
    · intro h1
      rcases lt_or_gt_of_ne ho with h2 | h2
      · exact h2
      · exact absurd (h.1 h2) (not_lt.2 h1.le)

/-! ## Part 5. Ordered clusters with uniform mixed orientations -/

/-- An ordered cluster: a finite planar point set with distinct x-coordinates in general
position, partitioned into consecutive x-blocks (labelled by `blk`), such that the
orientation of a triple depends only on the block labels whenever these labels are not all
equal; `rep` selects one representative in every block. -/
structure OrderedCluster where
  P : Finset Pt
  blk : Pt → ℕ
  rep : ℕ → Pt
  xinj : Set.InjOn Prod.fst (P : Set Pt)
  gen : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → q ≠ r → p ≠ r → orient p q r ≠ 0
  mono : ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 → blk p ≤ blk q
  uni : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ p' ∈ P, ∀ q' ∈ P, ∀ r' ∈ P,
    blk p = blk p' → blk q = blk q' → blk r = blk r' →
    p.1 < q.1 → q.1 < r.1 → p'.1 < q'.1 → q'.1 < r'.1 →
    ¬ (blk p = blk q ∧ blk q = blk r) → (0 < orient p q r ↔ 0 < orient p' q' r')
  rep_mem : ∀ p ∈ P, rep (blk p) ∈ P ∧ blk (rep (blk p)) = blk p

namespace OrderedCluster

variable (K : OrderedCluster)

/-- The set of block indices. -/
def idx : Finset ℕ := K.P.image K.blk

/-- The block with index `j`. -/
def B (j : ℕ) : Finset Pt := K.P.filter (fun p => K.blk p = j)

/-- `i` is the predecessor of `j` in the index list `L`. -/
def IsPred (L : Finset ℕ) (j i : ℕ) : Prop := i ∈ L ∧ i < j ∧ ∀ m ∈ L, m < j → m ≤ i

/-- `k` is the successor of `j` in the index list `L`. -/
def IsSucc (L : Finset ℕ) (j k : ℕ) : Prop := k ∈ L ∧ j < k ∧ ∀ m ∈ L, j < m → k ≤ m

/-- The two expansion tests for block `j` inside the list `L` (sign `σ`): the mixed
orientation of the preceding block followed by two points of `j`, and of two points of `j`
followed by the next block, both have sign `σ` (vacuous when the neighbour is absent or
the block is a singleton). -/
def TestsPass (σ : ℝ) (L : Finset ℕ) (j : ℕ) : Prop :=
  (∀ i, IsPred L j i → ∀ p ∈ K.B i, ∀ u ∈ K.B j, ∀ v ∈ K.B j, u.1 < v.1 →
      0 < σ * orient p u v) ∧
  (∀ k, IsSucc L j k → ∀ u ∈ K.B j, ∀ v ∈ K.B j, ∀ r ∈ K.B k, u.1 < v.1 →
      0 < σ * orient u v r)

/-- The weight of block `j` in the list `L`: its maximum internal `σ`-chain if both tests
pass, and `1` otherwise. -/
def chainWeight (σ : ℝ) (L : Finset ℕ) (j : ℕ) : ℕ :=
  if K.TestsPass σ L j then maxChain σ (K.B j) else 1

lemma mem_B {j : ℕ} {p : Pt} : p ∈ K.B j ↔ p ∈ K.P ∧ K.blk p = j := by
  simp [B]

lemma B_subset (j : ℕ) : K.B j ⊆ K.P := Finset.filter_subset _ _

lemma lt_of_blk_lt {p q : Pt} (hp : p ∈ K.P) (hq : q ∈ K.P) (h : K.blk p < K.blk q) :
    p.1 < q.1 := by
  by_contra h'
  push Not at h'
  rcases lt_or_eq_of_le h' with h'' | h''
  · have := K.mono q hq p hp h''; omega
  · have := K.xinj hq hp h''; subst this; exact lt_irrefl _ h

lemma rep_mem_B {j : ℕ} (hj : j ∈ K.idx) : K.rep j ∈ K.B j := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj
  exact K.mem_B.2 (K.rep_mem p hp)

lemma B_nonempty {j : ℕ} (hj : j ∈ K.idx) : (K.B j).Nonempty := ⟨_, K.rep_mem_B hj⟩

lemma ne_of_fst_lt {p q : Pt} (h : p.1 < q.1) : p ≠ q := by rintro rfl; exact lt_irrefl _ h

/-- Uniform mixed orientations, with an arbitrary sign `σ = ±1`. -/
lemma sig_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p q r p' q' r' : Pt}
    (hp : p ∈ K.P) (hq : q ∈ K.P) (hr : r ∈ K.P)
    (hp' : p' ∈ K.P) (hq' : q' ∈ K.P) (hr' : r' ∈ K.P)
    (e1 : K.blk p = K.blk p') (e2 : K.blk q = K.blk q') (e3 : K.blk r = K.blk r')
    (h1 : p.1 < q.1) (h2 : q.1 < r.1) (h1' : p'.1 < q'.1) (h2' : q'.1 < r'.1)
    (hne : ¬ (K.blk p = K.blk q ∧ K.blk q = K.blk r)) :
    0 < σ * orient p q r ↔ 0 < σ * orient p' q' r' := by
  apply sign_aux hσ
  · exact K.gen p hp q hq r hr (ne_of_fst_lt h1) (ne_of_fst_lt h2) (ne_of_fst_lt (h1.trans h2))
  · exact K.gen p' hp' q' hq' r' hr' (ne_of_fst_lt h1') (ne_of_fst_lt h2')
      (ne_of_fst_lt (h1'.trans h2'))
  · exact K.uni p hp q hq r hr p' hp' q' hq' r' hr' e1 e2 e3 h1 h2 h1' h2' hne

lemma exists_two_of_card {S : Finset Pt} (hS : S ⊆ K.P) (h : 2 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u.1 < v.1 := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h
  have : u.1 ≠ v.1 := fun e => huv (K.xinj (hS hu) (hS hv) e)
  rcases lt_or_gt_of_ne this with h' | h'
  · exact ⟨u, hu, v, hv, h'⟩
  · exact ⟨v, hv, u, hu, h'⟩

/-- Gluing lemma (sufficiency for chains). -/
lemma glue {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (L : Finset ℕ) (hL : L ⊆ K.idx)
    (hrep : IsChain σ ((L.image K.rep : Finset Pt) : Set Pt))
    (C : ℕ → Finset Pt) (hCB : ∀ j ∈ L, C j ⊆ K.B j) (hCne : ∀ j ∈ L, (C j).Nonempty)
    (hCch : ∀ j ∈ L, IsChain σ (C j : Set Pt))
    (hCt : ∀ j ∈ L, 2 ≤ (C j).card → K.TestsPass σ L j) :
    IsChain σ ((L.biUnion C : Finset Pt) : Set Pt) := by
  apply isChain_of_consecutive
  intro p hp q hq r hr hpq hqr hc1 hc2
  obtain ⟨jp, hjp, hpC⟩ := Finset.mem_biUnion.1 hp
  obtain ⟨jq, hjq, hqC⟩ := Finset.mem_biUnion.1 hq
  obtain ⟨jr, hjr, hrC⟩ := Finset.mem_biUnion.1 hr
  have hpB := K.mem_B.1 (hCB jp hjp hpC)
  have hqB := K.mem_B.1 (hCB jq hjq hqC)
  have hrB := K.mem_B.1 (hCB jr hjr hrC)
  have le1 : jp ≤ jq := by
    have := K.mono p hpB.1 q hqB.1 hpq; rw [hpB.2, hqB.2] at this; exact this
  have le2 : jq ≤ jr := by
    have := K.mono q hqB.1 r hrB.1 hqr; rw [hqB.2, hrB.2] at this; exact this
  rcases eq_or_lt_of_le le1 with e1 | l1 <;> rcases eq_or_lt_of_le le2 with e2 | l2
  · rw [← e1] at hqC; rw [← e2, ← e1] at hrC
    exact hCch jp hjp p hpC q hqC r hrC hpq hqr
  · rw [← e1] at hqC hqB
    have h2 : 2 ≤ (C jp).card := Finset.one_lt_card.2 ⟨p, hpC, q, hqC, ne_of_fst_lt hpq⟩
    refine (hCt jp hjp h2).2 jr ⟨hjr, by omega, ?_⟩ p (hCB _ hjp hpC) q (hCB _ hjp hqC) r
      (hCB _ hjr hrC) hpq
    intro m hm hm1
    by_contra hm2
    push Not at hm2
    obtain ⟨s, hs⟩ := hCne m hm
    have hsB := K.mem_B.1 (hCB m hm hs)
    exact hc2 s (Finset.mem_biUnion.2 ⟨m, hm, hs⟩)
      ⟨K.lt_of_blk_lt hqB.1 hsB.1 (by omega), K.lt_of_blk_lt hsB.1 hrB.1 (by omega)⟩
  · rw [← e2] at hrC hrB
    have h2 : 2 ≤ (C jq).card := Finset.one_lt_card.2 ⟨q, hqC, r, hrC, ne_of_fst_lt hqr⟩
    refine (hCt jq hjq h2).1 jp ⟨hjp, by omega, ?_⟩ p (hCB _ hjp hpC) q (hCB _ hjq hqC) r
      (hCB _ hjq hrC) hqr
    intro m hm hm1
    by_contra hm2
    push Not at hm2
    obtain ⟨s, hs⟩ := hCne m hm
    have hsB := K.mem_B.1 (hCB m hm hs)
    exact hc1 s (Finset.mem_biUnion.2 ⟨m, hm, hs⟩)
      ⟨K.lt_of_blk_lt hpB.1 hsB.1 (by omega), K.lt_of_blk_lt hsB.1 hqB.1 (by omega)⟩
  · have rp := K.mem_B.1 (K.rep_mem_B (hL hjp))
    have rq := K.mem_B.1 (K.rep_mem_B (hL hjq))
    have rr := K.mem_B.1 (K.rep_mem_B (hL hjr))
    have h := hrep (K.rep jp) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hjp))
      (K.rep jq) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hjq))
      (K.rep jr) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hjr))
      (K.lt_of_blk_lt rp.1 rq.1 (by omega)) (K.lt_of_blk_lt rq.1 rr.1 (by omega))
    refine (K.sig_iff hσ rp.1 rq.1 rr.1 hpB.1 hqB.1 hrB.1 (by rw [rp.2, hpB.2])
      (by rw [rq.2, hqB.2]) (by rw [rr.2, hrB.2]) (K.lt_of_blk_lt rp.1 rq.1 (by omega))
      (K.lt_of_blk_lt rq.1 rr.1 (by omega)) hpq hqr ?_).1 h
    rw [rp.2, rq.2]; omega

/-- The representatives of the blocks met by a chain form a chain. -/
lemma rep_chain_of_chain {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {S : Finset Pt} (hS : S ⊆ K.P)
    (hch : IsChain σ (S : Set Pt)) :
    IsChain σ (((S.image K.blk).image K.rep : Finset Pt) : Set Pt) := by
  intro x hx y hy z hz hxy hyz
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy hz
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hy
  obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hz
  have rp := K.rep_mem (p) (hS hp)
  have rq := K.rep_mem (q) (hS hq)
  have rr := K.rep_mem (r) (hS hr)
  have l1 : K.blk p < K.blk q := by
    rcases lt_or_eq_of_le (by have := K.mono _ rp.1 _ rq.1 hxy; rwa [rp.2, rq.2] at this)
      with h | h
    · exact h
    · rw [h] at hxy; exact absurd hxy (lt_irrefl _)
  have l2 : K.blk q < K.blk r := by
    rcases lt_or_eq_of_le (by have := K.mono _ rq.1 _ rr.1 hyz; rwa [rq.2, rr.2] at this)
      with h | h
    · exact h
    · rw [h] at hyz; exact absurd hyz (lt_irrefl _)
  have h := hch p hp q hq r hr (K.lt_of_blk_lt (hS hp) (hS hq) l1)
    (K.lt_of_blk_lt (hS hq) (hS hr) l2)
  refine (K.sig_iff hσ rp.1 rq.1 rr.1 (hS hp) (hS hq) (hS hr) rp.2 rq.2 rr.2
    hxy hyz (K.lt_of_blk_lt (hS hp) (hS hq) l1) (K.lt_of_blk_lt (hS hq) (hS hr) l2) ?_).2 h
  rw [rp.2, rq.2]; omega

/-- Necessity for chains, block by block: a chain meets block `j` in at most
`chainWeight σ L j` points, where `L` is the list of blocks it meets. -/
lemma block_count {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {S : Finset Pt} (hS : S ⊆ K.P)
    (hch : IsChain σ (S : Set Pt)) {j : ℕ} (hj : j ∈ S.image K.blk) :
    (S.filter (fun p => K.blk p = j)).card ≤ K.chainWeight σ (S.image K.blk) j := by
  have hjI : j ∈ K.idx := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_image_of_mem _ (hS hs)
  have hsub : S.filter (fun p => K.blk p = j) ⊆ K.B j := by
    intro x hx; rw [Finset.mem_filter] at hx; exact K.mem_B.2 ⟨hS hx.1, hx.2⟩
  by_cases h1 : (S.filter (fun p => K.blk p = j)).card ≤ 1
  · refine le_trans h1 ?_
    unfold chainWeight
    split_ifs
    · exact one_le_maxChain (K.B_nonempty hjI)
    · exact le_rfl
  push Not at h1
  obtain ⟨u', hu', v', hv', huv'⟩ := K.exists_two_of_card (hsub.trans (K.B_subset j)) h1
  rw [Finset.mem_filter] at hu' hv'
  have ht : K.TestsPass σ (S.image K.blk) j := by
    constructor
    · intro i hi p hp u hu v hv huv
      obtain ⟨s, hs, hsi⟩ := Finset.mem_image.1 hi.1
      have hpB := K.mem_B.1 hp
      have huB := K.mem_B.1 hu
      have hvB := K.mem_B.1 hv
      have l : s.1 < u'.1 := K.lt_of_blk_lt (hS hs) (hS hu'.1) (by rw [hsi, hu'.2]; exact hi.2.1)
      have h := hch s hs u' hu'.1 v' hv'.1 l huv'
      refine (K.sig_iff hσ (hS hs) (hS hu'.1) (hS hv'.1) hpB.1 huB.1 hvB.1
        (by rw [hsi, hpB.2]) (by rw [hu'.2, huB.2]) (by rw [hv'.2, hvB.2]) l huv'
        (K.lt_of_blk_lt hpB.1 huB.1 (by rw [hpB.2, huB.2]; exact hi.2.1)) huv ?_).1 h
      have := hi.2.1; rw [hsi, hu'.2, hv'.2]; omega
    · intro k hk u hu v hv r hr huv
      obtain ⟨s, hs, hsk⟩ := Finset.mem_image.1 hk.1
      have hrB := K.mem_B.1 hr
      have huB := K.mem_B.1 hu
      have hvB := K.mem_B.1 hv
      have l : v'.1 < s.1 := K.lt_of_blk_lt (hS hv'.1) (hS hs) (by rw [hsk, hv'.2]; exact hk.2.1)
      have h := hch u' hu'.1 v' hv'.1 s hs huv' l
      refine (K.sig_iff hσ (hS hu'.1) (hS hv'.1) (hS hs) huB.1 hvB.1 hrB.1
        (by rw [hu'.2, huB.2]) (by rw [hv'.2, hvB.2]) (by rw [hsk, hrB.2]) huv' l huv
        (K.lt_of_blk_lt hvB.1 hrB.1 (by rw [hvB.2, hrB.2]; exact hk.2.1)) ?_).1 h
      have := hk.2.1; rw [hu'.2, hv'.2, hsk]; omega
  unfold chainWeight
  simp only [ht, ↓reduceIte]
  exact le_maxChain hsub (isChain_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hch)

/-- A chosen maximum `σ`-chain in `X`. -/
def bestChain (σ : ℝ) (X : Finset Pt) : Finset Pt := Classical.choose (exists_maxChain σ X)

lemma bestChain_spec (σ : ℝ) (X : Finset Pt) :
    bestChain σ X ⊆ X ∧ IsChain σ (bestChain σ X : Set Pt) ∧
      (bestChain σ X).card = maxChain σ X := by
  have := Classical.choose_spec (exists_maxChain σ X)
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- The block pieces used in the sufficiency constructions. -/
def piece (σ : ℝ) (L : Finset ℕ) (j : ℕ) : Finset Pt :=
  if K.TestsPass σ L j then bestChain σ (K.B j) else {K.rep j}

lemma piece_spec (σ : ℝ) (L : Finset ℕ) {j : ℕ} (hj : j ∈ K.idx) :
    K.piece σ L j ⊆ K.B j ∧ (K.piece σ L j).Nonempty ∧ IsChain σ (K.piece σ L j : Set Pt) ∧
      (K.piece σ L j).card = K.chainWeight σ L j ∧
      (2 ≤ (K.piece σ L j).card → K.TestsPass σ L j) := by
  unfold piece chainWeight
  by_cases h : K.TestsPass σ L j
  · simp only [h, ↓reduceIte]
    obtain ⟨h1, h2, h3⟩ := bestChain_spec σ (K.B j)
    refine ⟨h1, ?_, h2, h3, fun _ => trivial⟩
    rw [← Finset.card_pos, h3]; exact one_le_maxChain (K.B_nonempty hj)
  · simp only [h, ↓reduceIte]
    refine ⟨Finset.singleton_subset_iff.2 (K.rep_mem_B hj), Finset.singleton_nonempty _, ?_,
      by simp, fun h2 => by simp at h2⟩
    rw [Finset.coe_singleton]; exact isChain_singleton σ _

lemma image_biUnion_blk (L : Finset ℕ) (C : ℕ → Finset Pt) (hCB : ∀ j ∈ L, C j ⊆ K.B j)
    (hCne : ∀ j ∈ L, (C j).Nonempty) : (L.biUnion C).image K.blk = L := by
  ext j
  simp only [Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, ⟨m, hm, hp⟩, rfl⟩
    rw [(K.mem_B.1 (hCB m hm hp)).2]; exact hm
  · intro hj
    obtain ⟨p, hp⟩ := hCne j hj
    exact ⟨p, ⟨j, hj, hp⟩, (K.mem_B.1 (hCB j hj hp)).2⟩

lemma card_biUnion_blocks (L : Finset ℕ) (C : ℕ → Finset Pt) (hCB : ∀ j ∈ L, C j ⊆ K.B j) :
    (L.biUnion C).card = ∑ j ∈ L, (C j).card := by
  apply Finset.card_biUnion
  intro i hi j hj hij
  rw [Function.onFun, Finset.disjoint_left]
  intro p hpi hpj
  exact hij ((K.mem_B.1 (hCB i hi hpi)).2.symm.trans (K.mem_B.1 (hCB j hj hpj)).2)

/-- **Exact chain gluing for one block list.** Let `L` be a nonempty set of block indices.
(1) Every `σ`-chain meeting exactly the blocks of `L` has representative chain on `L` and at
most `∑_{j ∈ L} chainWeight σ L j` points. (2) If the representatives of `L` form a
`σ`-chain then some `σ`-chain meeting exactly the blocks of `L` has exactly that many
points. -/
theorem chain_exact {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (L : Finset ℕ) (hL : L ⊆ K.idx) :
    (∀ S ⊆ K.P, IsChain σ (S : Set Pt) → S.image K.blk = L →
        IsChain σ ((L.image K.rep : Finset Pt) : Set Pt) ∧
        S.card ≤ ∑ j ∈ L, K.chainWeight σ L j) ∧
    (IsChain σ ((L.image K.rep : Finset Pt) : Set Pt) →
        ∃ S ⊆ K.P, IsChain σ (S : Set Pt) ∧ S.image K.blk = L ∧
          S.card = ∑ j ∈ L, K.chainWeight σ L j) := by
  constructor
  · intro S hS hch hSL
    refine ⟨hSL ▸ K.rep_chain_of_chain hσ hS hch, ?_⟩
    rw [Finset.card_eq_sum_card_image K.blk S, hSL]
    apply Finset.sum_le_sum
    intro j hj
    have := K.block_count hσ hS hch (j := j) (hSL ▸ hj)
    rw [hSL] at this; exact this
  · intro hrep
    have spec := fun j (hj : j ∈ L) => K.piece_spec σ L (hL hj)
    refine ⟨L.biUnion (K.piece σ L), ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.1 hp
      exact K.B_subset j ((spec j hj).1 hpj)
    · exact K.glue hσ L hL hrep _ (fun j hj => (spec j hj).1) (fun j hj => (spec j hj).2.1)
        (fun j hj => (spec j hj).2.2.1) (fun j hj => (spec j hj).2.2.2.2)
    · exact K.image_biUnion_blk L _ (fun j hj => (spec j hj).1) (fun j hj => (spec j hj).2.1)
    · rw [K.card_biUnion_blocks L _ (fun j hj => (spec j hj).1)]
      exact Finset.sum_congr rfl (fun j hj => (spec j hj).2.2.2.1)

/-- **Global chain formula** (the longest cap for `σ = -1`, the longest cup for `σ = 1`). -/
theorem maxChain_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    maxChain σ K.P = (K.idx.powerset.filter (fun L => L.Nonempty ∧
      IsChain σ ((L.image K.rep : Finset Pt) : Set Pt))).sup
        (fun L => ∑ j ∈ L, K.chainWeight σ L j) := by
  apply le_antisymm
  · obtain ⟨S, hS, hch, hcard⟩ := exists_maxChain σ K.P
    rw [← hcard]
    rcases S.eq_empty_or_nonempty with h | h
    · subst h; simp
    have hL : S.image K.blk ⊆ K.idx := Finset.image_subset_image hS
    obtain ⟨h1, h2⟩ := (K.chain_exact hσ (S.image K.blk) hL).1 S hS hch rfl
    refine le_trans h2 (Finset.le_sup (f := fun L => ∑ j ∈ L, K.chainWeight σ L j) ?_)
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hL, h.image _, h1⟩
  · apply Finset.sup_le
    intro L hL
    obtain ⟨hL1, _, hL3⟩ := Finset.mem_filter.1 hL
    obtain ⟨S, hS, hch, _, hcard⟩ :=
      (K.chain_exact hσ L (Finset.mem_powerset.1 hL1)).2 hL3
    rw [← hcard]; exact le_maxChain hS hch

/-! ## Part 6. Exact convex-position gluing -/

/-- First index of a set of block indices. -/
def lo (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0

/-- Last index of a set of block indices. -/
def hi (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.max' h else 0

lemma lo_mem {S : Finset ℕ} (h : S.Nonempty) : lo S ∈ S := by
  unfold lo; simp only [h, ↓reduceDIte]; exact S.min'_mem h

lemma hi_mem {S : Finset ℕ} (h : S.Nonempty) : hi S ∈ S := by
  unfold hi; simp only [h, ↓reduceDIte]; exact S.max'_mem h

lemma lo_le {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) : lo S ≤ j := by
  unfold lo; have h : S.Nonempty := ⟨j, hj⟩; simp only [h, ↓reduceDIte]; exact S.min'_le j hj

lemma le_hi {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) : j ≤ hi S := by
  unfold hi; have h : S.Nonempty := ⟨j, hj⟩; simp only [h, ↓reduceDIte]; exact S.le_max' j hj

lemma lo_lt_hi {S : Finset ℕ} (h : 2 ≤ S.card) : lo S < hi S := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  unfold lo hi; simp only [hne, ↓reduceDIte]; exact Finset.min'_lt_max'_of_card S h

/-- Intermediate block `j` of `S` lies on the upper side: the representative triple
`(lo S, j, hi S)` is a cap. -/
def Up (S : Finset ℕ) (j : ℕ) : Prop := orient (K.rep (lo S)) (K.rep j) (K.rep (hi S)) < 0

/-- The upper list: first, last, and upper intermediate blocks. -/
def Ulist (S : Finset ℕ) : Finset ℕ := S.filter (fun j => j = lo S ∨ j = hi S ∨ K.Up S j)

/-- The lower list: first, last, and lower intermediate blocks. -/
def Dlist (S : Finset ℕ) : Finset ℕ := S.filter (fun j => j = lo S ∨ j = hi S ∨ ¬ K.Up S j)

/-- The extra points of the first block lie above the chord: the mixed type
`(lo, lo, hi)` is a cap. -/
def EndUpL (S : Finset ℕ) : Prop :=
  ∀ u ∈ K.B (lo S), ∀ v ∈ K.B (lo S), ∀ b ∈ K.B (hi S), u.1 < v.1 → orient u v b < 0

/-- The extra points of the last block lie above the chord: the mixed type
`(lo, hi, hi)` is a cap. -/
def EndUpR (S : Finset ℕ) : Prop :=
  ∀ a ∈ K.B (lo S), ∀ u ∈ K.B (hi S), ∀ v ∈ K.B (hi S), u.1 < v.1 → orient a u v < 0

/-- Block `j` expands in the upper list. -/
def ExpandsUp (S : Finset ℕ) (j : ℕ) : Prop :=
  if j = lo S then K.EndUpL S else if j = hi S then K.EndUpR S else K.Up S j

/-- The weight of block `j` for the index set `S`: its chain weight in the list on the side
of its extra points. -/
def convWeight (S : Finset ℕ) (j : ℕ) : ℕ :=
  if K.ExpandsUp S j then K.chainWeight (-1) (K.Ulist S) j else K.chainWeight 1 (K.Dlist S) j

/-- Feasibility of `S`: the representatives of the upper list form a cap and those of the
lower list form a cup. -/
def Feasible (S : Finset ℕ) : Prop :=
  IsChain (-1) (((K.Ulist S).image K.rep : Finset Pt) : Set Pt) ∧
    IsChain 1 (((K.Dlist S).image K.rep : Finset Pt) : Set Pt)

lemma neg_iff {p q r p' q' r' : Pt}
    (hp : p ∈ K.P) (hq : q ∈ K.P) (hr : r ∈ K.P)
    (hp' : p' ∈ K.P) (hq' : q' ∈ K.P) (hr' : r' ∈ K.P)
    (e1 : K.blk p = K.blk p') (e2 : K.blk q = K.blk q') (e3 : K.blk r = K.blk r')
    (h1 : p.1 < q.1) (h2 : q.1 < r.1) (h1' : p'.1 < q'.1) (h2' : q'.1 < r'.1)
    (hne : ¬ (K.blk p = K.blk q ∧ K.blk q = K.blk r)) :
    orient p q r < 0 ↔ orient p' q' r' < 0 := by
  have := K.sig_iff (Or.inr rfl) hp hq hr hp' hq' hr' e1 e2 e3 h1 h2 h1' h2' hne
  simpa using this

lemma mem_Ulist {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) :
    j ∈ K.Ulist S ↔ (j = lo S ∨ j = hi S ∨ K.ExpandsUp S j) := by
  unfold Ulist ExpandsUp
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h1 : j = lo S
      · exact Or.inl h1
      by_cases h2 : j = hi S
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (by simp only [h1, h2, ↓reduceIte]; exact h))
  · rintro (h | h | h)
    · exact ⟨hj, Or.inl h⟩
    · exact ⟨hj, Or.inr (Or.inl h)⟩
    · by_cases h1 : j = lo S
      · exact ⟨hj, Or.inl h1⟩
      by_cases h2 : j = hi S
      · exact ⟨hj, Or.inr (Or.inl h2)⟩
      simp only [h1, h2, ↓reduceIte] at h
      exact ⟨hj, Or.inr (Or.inr h)⟩

lemma mem_Dlist {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) :
    j ∈ K.Dlist S ↔ (j = lo S ∨ j = hi S ∨ ¬ K.ExpandsUp S j) := by
  unfold Dlist ExpandsUp
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases h1 : j = lo S
      · exact Or.inl h1
      by_cases h2 : j = hi S
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (by simp only [h1, h2, ↓reduceIte]; exact h))
  · rintro (h | h | h)
    · exact ⟨hj, Or.inl h⟩
    · exact ⟨hj, Or.inr (Or.inl h)⟩
    · by_cases h1 : j = lo S
      · exact ⟨hj, Or.inl h1⟩
      by_cases h2 : j = hi S
      · exact ⟨hj, Or.inr (Or.inl h2)⟩
      simp only [h1, h2, ↓reduceIte] at h
      exact ⟨hj, Or.inr (Or.inr h)⟩

lemma Ulist_subset (S : Finset ℕ) : K.Ulist S ⊆ S := Finset.filter_subset _ _
lemma Dlist_subset (S : Finset ℕ) : K.Dlist S ⊆ S := Finset.filter_subset _ _

lemma blk_eq_lo_of_min {T : Finset Pt} {S : Finset ℕ} (hT : T ⊆ K.P) (hTS : T.image K.blk = S)
    {a : Pt} (ha : a ∈ T) (hmin : ∀ t ∈ T, a.1 ≤ t.1) : K.blk a = lo S := by
  have haS : K.blk a ∈ S := hTS ▸ Finset.mem_image_of_mem _ ha
  have h1 : lo S ∈ T.image K.blk := by rw [hTS]; exact lo_mem ⟨_, haS⟩
  obtain ⟨t, ht, hti⟩ := Finset.mem_image.1 h1
  rcases eq_or_lt_of_le (lo_le haS) with e | l
  · exact e.symm
  · have := K.lt_of_blk_lt (hT ht) (hT ha) (by rw [hti]; exact l)
    linarith [hmin t ht]

lemma blk_eq_hi_of_max {T : Finset Pt} {S : Finset ℕ} (hT : T ⊆ K.P) (hTS : T.image K.blk = S)
    {b : Pt} (hb : b ∈ T) (hmax : ∀ t ∈ T, t.1 ≤ b.1) : K.blk b = hi S := by
  have hbS : K.blk b ∈ S := hTS ▸ Finset.mem_image_of_mem _ hb
  have h1 : hi S ∈ T.image K.blk := by rw [hTS]; exact hi_mem ⟨_, hbS⟩
  obtain ⟨t, ht, hti⟩ := Finset.mem_image.1 h1
  rcases eq_or_lt_of_le (le_hi hbS) with e | l
  · exact e
  · have := K.lt_of_blk_lt (hT hb) (hT ht) (by rw [hti]; exact l)
    linarith [hmax t ht]

/-- The side of a point relative to the chord `ab` is determined by its block. -/
lemma side_iff {S : Finset ℕ} (hS2 : 2 ≤ S.card) {a b q : Pt} (ha : a ∈ K.B (lo S))
    (hb : b ∈ K.B (hi S)) (hq : q ∈ K.P) (hqS : K.blk q ∈ S) (hqa : a.1 < q.1)
    (hqb : q.1 < b.1) : orient a q b < 0 ↔ K.ExpandsUp S (K.blk q) := by
  have hlh := lo_lt_hi hS2
  have haB := K.mem_B.1 ha
  have hbB := K.mem_B.1 hb
  have hlq := lo_le hqS
  have hqh := le_hi hqS
  unfold ExpandsUp
  split_ifs with h1 h2
  · constructor
    · intro h u hu v hv b' hb' huv
      have huB := K.mem_B.1 hu
      have hvB := K.mem_B.1 hv
      have hb'B := K.mem_B.1 hb'
      refine (K.neg_iff haB.1 hq hbB.1 huB.1 hvB.1 hb'B.1 (by rw [haB.2, huB.2])
        (by rw [h1, hvB.2]) (by rw [hbB.2, hb'B.2]) hqa hqb huv
        (K.lt_of_blk_lt hvB.1 hb'B.1 (by rw [hvB.2, hb'B.2]; exact hlh)) ?_).1 h
      rw [h1, hbB.2]; omega
    · intro h; exact h a ha q (K.mem_B.2 ⟨hq, h1⟩) b hb hqa
  · constructor
    · intro h a' ha' u hu v hv huv
      have huB := K.mem_B.1 hu
      have hvB := K.mem_B.1 hv
      have ha'B := K.mem_B.1 ha'
      refine (K.neg_iff haB.1 hq hbB.1 ha'B.1 huB.1 hvB.1 (by rw [haB.2, ha'B.2])
        (by rw [h2, huB.2]) (by rw [hbB.2, hvB.2]) hqa hqb
        (K.lt_of_blk_lt ha'B.1 huB.1 (by rw [ha'B.2, huB.2]; exact hlh)) huv ?_).1 h
      rw [haB.2, h2]; omega
    · intro h; exact h a ha q (K.mem_B.2 ⟨hq, h2⟩) b hb hqb
  · have hloI : lo S ∈ K.idx := Finset.mem_image.2 ⟨a, haB.1, haB.2⟩
    have hhiI : hi S ∈ K.idx := Finset.mem_image.2 ⟨b, hbB.1, hbB.2⟩
    have hqI : K.blk q ∈ K.idx := Finset.mem_image_of_mem _ hq
    have r1 := K.mem_B.1 (K.rep_mem_B hloI)
    have r2 := K.mem_B.1 (K.rep_mem_B hqI)
    have r3 := K.mem_B.1 (K.rep_mem_B hhiI)
    have l1 : lo S < K.blk q := lt_of_le_of_ne hlq (Ne.symm h1)
    have l2 : K.blk q < hi S := lt_of_le_of_ne hqh h2
    refine K.neg_iff haB.1 hq hbB.1 r1.1 r2.1 r3.1 (by rw [haB.2, r1.2]) r2.2.symm
      (by rw [hbB.2, r3.2]) hqa hqb (K.lt_of_blk_lt r1.1 r2.1 (by rw [r1.2, r2.2]; exact l1))
      (K.lt_of_blk_lt r2.1 r3.1 (by rw [r2.2, r3.2]; exact l2)) ?_
    rw [haB.2]; omega

/-- Generic gluing of one hull chain. -/
lemma side_glue {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (S L : Finset ℕ) (hSI : S ⊆ K.idx) (hLS : L ⊆ S)
    (hrep : IsChain σ ((L.image K.rep : Finset Pt) : Set Pt))
    (C : ℕ → Finset Pt) (hCB : ∀ j ∈ S, C j ⊆ K.B j) (hCne : ∀ j ∈ S, (C j).Nonempty)
    (E : ℕ → Prop)
    (hCE : ∀ j ∈ S, E j → IsChain σ (C j : Set Pt) ∧ (2 ≤ (C j).card → K.TestsPass σ L j))
    (a b : Pt) (ha : a ∈ S.biUnion C) (hb : b ∈ S.biUnion C) (hab : K.blk a ≠ K.blk b)
    (hL : ∀ j ∈ S, j ∈ L ↔ (j = K.blk a ∨ j = K.blk b ∨ E j)) :
    IsChain σ (((S.biUnion C).filter (fun q => q = a ∨ q = b ∨ E (K.blk q)) : Finset Pt) :
      Set Pt) := by
  set T := S.biUnion C with hT
  set Tf := T.filter (fun q => q = a ∨ q = b ∨ E (K.blk q)) with hTf
  have memTf : ∀ q, q ∈ Tf ↔ q ∈ T ∧ (q = a ∨ q = b ∨ E (K.blk q)) := fun q => by
    rw [hTf, Finset.mem_filter]
  have memT : ∀ q ∈ T, q ∈ C (K.blk q) ∧ K.blk q ∈ S := by
    intro q hq
    obtain ⟨m, hm, hqm⟩ := Finset.mem_biUnion.1 hq
    have := (K.mem_B.1 (hCB m hm hqm)).2
    rw [this]; exact ⟨hqm, hm⟩
  have hTP : T ⊆ K.P := by
    intro q hq; exact (K.mem_B.1 (hCB _ (memT q hq).2 (memT q hq).1)).1
  set C' : ℕ → Finset Pt := fun j => Tf.filter (fun q => K.blk q = j) with hC'
  have memC' : ∀ j q, q ∈ C' j ↔ q ∈ Tf ∧ K.blk q = j := fun j q => by
    rw [hC', Finset.mem_filter]
  have hC'sub : ∀ j ∈ S, C' j ⊆ C j := by
    intro j _ q hq
    rw [memC', memTf] at hq
    have := memT q hq.1.1
    rw [hq.2] at this; exact this.1
  have hnotE : ∀ j ∈ S, ¬ E j → (C' j).card ≤ 1 := by
    intro j hj hE
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [memC', memTf] at hx hy
    have hx' : x = a ∨ x = b := by
      rcases hx.1.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [hx.2] at h; exact absurd h hE
    have hy' : y = a ∨ y = b := by
      rcases hy.1.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [hy.2] at h; exact absurd h hE
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · rfl
    · exact absurd (hx.2.trans hy.2.symm) hab
    · exact absurd (hy.2.trans hx.2.symm) hab
    · rfl
  have hglue : IsChain σ ((L.biUnion C' : Finset Pt) : Set Pt) := by
    apply K.glue hσ L (hLS.trans hSI) hrep C'
    · intro j _ q hq
      rw [memC', memTf] at hq
      exact K.mem_B.2 ⟨hTP hq.1.1, hq.2⟩
    · intro j hj
      rcases (hL j (hLS hj)).1 hj with h | h | h
      · exact ⟨a, by rw [memC', memTf]; exact ⟨⟨ha, Or.inl rfl⟩, h.symm⟩⟩
      · exact ⟨b, by rw [memC', memTf]; exact ⟨⟨hb, Or.inr (Or.inl rfl)⟩, h.symm⟩⟩
      · obtain ⟨q, hq⟩ := hCne j (hLS hj)
        have hqB := K.mem_B.1 (hCB j (hLS hj) hq)
        have hqT : q ∈ T := Finset.mem_biUnion.2 ⟨j, hLS hj, hq⟩
        exact ⟨q, by rw [memC', memTf]; exact ⟨⟨hqT, Or.inr (Or.inr
          (by rw [hqB.2]; exact h))⟩, hqB.2⟩⟩
    · intro j hj
      by_cases hE : E j
      · exact isChain_mono (Finset.coe_subset.2 (hC'sub j (hLS hj))) (hCE j (hLS hj) hE).1
      · exact isChain_of_card_le_one (hnotE j (hLS hj) hE)
    · intro j hj h2
      by_cases hE : E j
      · exact (hCE j (hLS hj) hE).2 (le_trans h2 (Finset.card_le_card (hC'sub j (hLS hj))))
      · have := hnotE j (hLS hj) hE; omega
  apply isChain_mono _ hglue
  intro q hq
  rw [Finset.mem_coe] at hq ⊢
  have hqTf := hq
  rw [memTf] at hq
  have hqS := (memT q hq.1).2
  refine Finset.mem_biUnion.2 ⟨K.blk q, ?_, ?_⟩
  · rw [hL _ hqS]
    rcases hq.2 with h | h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  · rw [memC']; exact ⟨hqTf, rfl⟩

/-- **Exact convex-position gluing for a fixed set of met blocks.** Let `S` be a set of at
least two block indices. (1) If a set `T ⊆ P` in convex position meets exactly the blocks of
`S`, then `S` is feasible and `|T| ≤ ∑_{j ∈ S} convWeight S j`. (2) If `S` is feasible, some
`T ⊆ P` in convex position meets exactly the blocks of `S` and has exactly that size. -/
theorem conv_exact (S : Finset ℕ) (hSI : S ⊆ K.idx) (hS2 : 2 ≤ S.card) :
    (∀ T ⊆ K.P, ConvexPosition (T : Set Pt) → T.image K.blk = S →
        K.Feasible S ∧ T.card ≤ ∑ j ∈ S, K.convWeight S j) ∧
    (K.Feasible S → ∃ T ⊆ K.P, ConvexPosition (T : Set Pt) ∧ T.image K.blk = S ∧
        T.card = ∑ j ∈ S, K.convWeight S j) := by
  have hlh := lo_lt_hi hS2
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hloS := lo_mem hSne
  have hhiS := hi_mem hSne
  constructor
  · -- necessity
    intro T hTP hT hTS
    have hTne : T.Nonempty := by
      obtain ⟨j, hj⟩ := hSne; rw [← hTS] at hj
      obtain ⟨t, ht, _⟩ := Finset.mem_image.1 hj; exact ⟨t, ht⟩
    obtain ⟨a, haT, hamin⟩ := T.exists_min_image Prod.fst hTne
    obtain ⟨b, hbT, hbmax⟩ := T.exists_max_image Prod.fst hTne
    have hba := K.blk_eq_lo_of_min hTP hTS haT hamin
    have hbb := K.blk_eq_hi_of_max hTP hTS hbT hbmax
    have haB : a ∈ K.B (lo S) := K.mem_B.2 ⟨hTP haT, hba⟩
    have hbB : b ∈ K.B (hi S) := K.mem_B.2 ⟨hTP hbT, hbb⟩
    have hgenT : ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, p ≠ q → q ≠ r → p ≠ r → orient p q r ≠ 0 :=
      fun p hp q hq r hr => K.gen p (hTP hp) q (hTP hq) r (hTP hr)
    set A := T.filter (fun q => q = a ∨ q = b ∨ 0 < (-1) * orient a q b) with hAdef
    set D := T.filter (fun q => q = a ∨ q = b ∨ 0 < 1 * orient a q b) with hDdef
    have hA : IsChain (-1) (A : Set Pt) :=
      isChain_side_of_convexPosition (Or.inr rfl) T a b hT hgenT haT hbT hamin hbmax
    have hD : IsChain 1 (D : Set Pt) :=
      isChain_side_of_convexPosition (Or.inl rfl) T a b hT hgenT haT hbT hamin hbmax
    have hAP : A ⊆ K.P := (Finset.filter_subset _ _).trans hTP
    have hDP : D ⊆ K.P := (Finset.filter_subset _ _).trans hTP
    -- position of the other points
    have hpos : ∀ q ∈ T, q ≠ a → q ≠ b → a.1 < q.1 ∧ q.1 < b.1 := by
      intro q hq h1 h2
      refine ⟨lt_of_le_of_ne (hamin q hq) ?_, lt_of_le_of_ne (hbmax q hq) ?_⟩
      · intro e; exact h1 (K.xinj (hTP hq) (hTP haT) e.symm)
      · intro e; exact h2 (K.xinj (hTP hq) (hTP hbT) e)
    have hside : ∀ q ∈ T, q ≠ a → q ≠ b → (orient a q b < 0 ↔ K.ExpandsUp S (K.blk q)) := by
      intro q hq h1 h2
      exact K.side_iff hS2 haB hbB (hTP hq) (hTS ▸ Finset.mem_image_of_mem _ hq)
        (hpos q hq h1 h2).1 (hpos q hq h1 h2).2
    have hab : a ≠ b := by intro e; rw [e] at hba; omega
    have horne : ∀ q ∈ T, q ≠ a → q ≠ b → orient a q b ≠ 0 := by
      intro q hq h1 h2
      exact hgenT a haT q hq b hbT (Ne.symm h1) h2 hab
    have hAimg : A.image K.blk = K.Ulist S := by
      ext j
      constructor
      · intro hj
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
        rw [hAdef, Finset.mem_filter] at hq
        have hqS : K.blk q ∈ S := hTS ▸ Finset.mem_image_of_mem _ hq.1
        rw [K.mem_Ulist hqS]
        rcases hq.2 with h | h | h
        · rw [h, hba]; exact Or.inl rfl
        · rw [h, hbb]; exact Or.inr (Or.inl rfl)
        · by_cases h1 : q = a
          · rw [h1, hba]; exact Or.inl rfl
          by_cases h2 : q = b
          · rw [h2, hbb]; exact Or.inr (Or.inl rfl)
          exact Or.inr (Or.inr ((hside q hq.1 h1 h2).1 (by linarith)))
      · intro hj
        have hjS := K.Ulist_subset S hj
        rw [K.mem_Ulist hjS] at hj
        rcases hj with h | h | h
        · exact Finset.mem_image.2 ⟨a, by simp [hAdef, haT], by rw [hba, h]⟩
        · exact Finset.mem_image.2 ⟨b, by simp [hAdef, hbT], by rw [hbb, h]⟩
        · rw [← hTS] at hjS
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hjS
          by_cases h1 : q = a
          · exact Finset.mem_image.2 ⟨a, by simp [hAdef, haT], by rw [h1]⟩
          by_cases h2 : q = b
          · exact Finset.mem_image.2 ⟨b, by simp [hAdef, hbT], by rw [h2]⟩
          refine Finset.mem_image.2 ⟨q, ?_, rfl⟩
          rw [hAdef, Finset.mem_filter]
          exact ⟨hq, Or.inr (Or.inr (by linarith [(hside q hq h1 h2).2 h]))⟩
    have hDimg : D.image K.blk = K.Dlist S := by
      ext j
      constructor
      · intro hj
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
        rw [hDdef, Finset.mem_filter] at hq
        have hqS : K.blk q ∈ S := hTS ▸ Finset.mem_image_of_mem _ hq.1
        rw [K.mem_Dlist hqS]
        rcases hq.2 with h | h | h
        · rw [h, hba]; exact Or.inl rfl
        · rw [h, hbb]; exact Or.inr (Or.inl rfl)
        · by_cases h1 : q = a
          · rw [h1, hba]; exact Or.inl rfl
          by_cases h2 : q = b
          · rw [h2, hbb]; exact Or.inr (Or.inl rfl)
          refine Or.inr (Or.inr (fun hE => ?_))
          have := (hside q hq.1 h1 h2).2 hE
          linarith
      · intro hj
        have hjS := K.Dlist_subset S hj
        rw [K.mem_Dlist hjS] at hj
        rcases hj with h | h | h
        · exact Finset.mem_image.2 ⟨a, by simp [hDdef, haT], by rw [hba, h]⟩
        · exact Finset.mem_image.2 ⟨b, by simp [hDdef, hbT], by rw [hbb, h]⟩
        · rw [← hTS] at hjS
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hjS
          by_cases h1 : q = a
          · exact Finset.mem_image.2 ⟨a, by simp [hDdef, haT], by rw [h1]⟩
          by_cases h2 : q = b
          · exact Finset.mem_image.2 ⟨b, by simp [hDdef, hbT], by rw [h2]⟩
          refine Finset.mem_image.2 ⟨q, ?_, rfl⟩
          rw [hDdef, Finset.mem_filter]
          refine ⟨hq, Or.inr (Or.inr ?_)⟩
          have h3 : ¬ orient a q b < 0 := fun h' => h ((hside q hq h1 h2).1 h')
          rcases lt_or_gt_of_ne (horne q hq h1 h2) with h4 | h4
          · exact absurd h4 h3
          · linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := K.rep_chain_of_chain (Or.inr rfl) hAP hA; rwa [hAimg] at this
    · have := K.rep_chain_of_chain (Or.inl rfl) hDP hD; rwa [hDimg] at this
    · rw [Finset.card_eq_sum_card_image K.blk T, hTS]
      apply Finset.sum_le_sum
      intro j hj
      unfold convWeight
      split_ifs with hE
      · have hsub : T.filter (fun p => K.blk p = j) ⊆ A.filter (fun p => K.blk p = j) := by
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          refine ⟨?_, hq.2⟩
          rw [hAdef, Finset.mem_filter]
          refine ⟨hq.1, ?_⟩
          by_cases h1 : q = a
          · exact Or.inl h1
          by_cases h2 : q = b
          · exact Or.inr (Or.inl h2)
          refine Or.inr (Or.inr ?_)
          have := (hside q hq.1 h1 h2).2 (by rw [hq.2]; exact hE)
          linarith
        have hjA : j ∈ A.image K.blk := by
          rw [hAimg, K.mem_Ulist hj]; exact Or.inr (Or.inr hE)
        have := K.block_count (Or.inr rfl) hAP hA hjA
        rw [hAimg] at this
        exact le_trans (Finset.card_le_card hsub) this
      · have hsub : T.filter (fun p => K.blk p = j) ⊆ D.filter (fun p => K.blk p = j) := by
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          refine ⟨?_, hq.2⟩
          rw [hDdef, Finset.mem_filter]
          refine ⟨hq.1, ?_⟩
          by_cases h1 : q = a
          · exact Or.inl h1
          by_cases h2 : q = b
          · exact Or.inr (Or.inl h2)
          refine Or.inr (Or.inr ?_)
          have h3 : ¬ orient a q b < 0 := fun h' =>
            hE (by rw [← hq.2]; exact (hside q hq.1 h1 h2).1 h')
          rcases lt_or_gt_of_ne (horne q hq.1 h1 h2) with h4 | h4
          · exact absurd h4 h3
          · linarith
        have hjD : j ∈ D.image K.blk := by
          rw [hDimg, K.mem_Dlist hj]; exact Or.inr (Or.inr hE)
        have := K.block_count (Or.inl rfl) hDP hD hjD
        rw [hDimg] at this
        exact le_trans (Finset.card_le_card hsub) this
  · -- sufficiency
    intro hF
    set C : ℕ → Finset Pt := fun j =>
      if K.ExpandsUp S j then K.piece (-1) (K.Ulist S) j else K.piece 1 (K.Dlist S) j with hC
    have hCB : ∀ j ∈ S, C j ⊆ K.B j := by
      intro j hj; simp only [hC]; split_ifs
      · exact (K.piece_spec _ _ (hSI hj)).1
      · exact (K.piece_spec _ _ (hSI hj)).1
    have hCne : ∀ j ∈ S, (C j).Nonempty := by
      intro j hj; simp only [hC]; split_ifs
      · exact (K.piece_spec _ _ (hSI hj)).2.1
      · exact (K.piece_spec _ _ (hSI hj)).2.1
    have hCcard : ∀ j ∈ S, (C j).card = K.convWeight S j := by
      intro j hj; simp only [hC, convWeight]; split_ifs
      · exact (K.piece_spec _ _ (hSI hj)).2.2.2.1
      · exact (K.piece_spec _ _ (hSI hj)).2.2.2.1
    set T := S.biUnion C with hT
    have hTP : T ⊆ K.P := by
      intro q hq
      obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.1 hq
      exact K.B_subset j (hCB j hj hqj)
    have hTS : T.image K.blk = S := K.image_biUnion_blk S C hCB hCne
    have hTcard : T.card = ∑ j ∈ S, K.convWeight S j := by
      rw [hT, K.card_biUnion_blocks S C hCB]; exact Finset.sum_congr rfl hCcard
    have hTne : T.Nonempty := by
      obtain ⟨j, hj⟩ := hSne
      obtain ⟨q, hq⟩ := hCne j hj
      exact ⟨q, Finset.mem_biUnion.2 ⟨j, hj, hq⟩⟩
    obtain ⟨a, haT, hamin⟩ := T.exists_min_image Prod.fst hTne
    obtain ⟨b, hbT, hbmax⟩ := T.exists_max_image Prod.fst hTne
    have hba := K.blk_eq_lo_of_min hTP hTS haT hamin
    have hbb := K.blk_eq_hi_of_max hTP hTS hbT hbmax
    have haB : a ∈ K.B (lo S) := K.mem_B.2 ⟨hTP haT, hba⟩
    have hbB : b ∈ K.B (hi S) := K.mem_B.2 ⟨hTP hbT, hbb⟩
    have hab1 : a.1 < b.1 := K.lt_of_blk_lt (hTP haT) (hTP hbT) (by rw [hba, hbb]; exact hlh)
    have hpos : ∀ q ∈ T, q ≠ a → q ≠ b → a.1 < q.1 ∧ q.1 < b.1 := by
      intro q hq h1 h2
      refine ⟨lt_of_le_of_ne (hamin q hq) ?_, lt_of_le_of_ne (hbmax q hq) ?_⟩
      · intro e; exact h1 (K.xinj (hTP hq) (hTP haT) e.symm)
      · intro e; exact h2 (K.xinj (hTP hq) (hTP hbT) e)
    have hside : ∀ q ∈ T, q ≠ a → q ≠ b → (orient a q b < 0 ↔ K.ExpandsUp S (K.blk q)) := by
      intro q hq h1 h2
      exact K.side_iff hS2 haB hbB (hTP hq) (hTS ▸ Finset.mem_image_of_mem _ hq)
        (hpos q hq h1 h2).1 (hpos q hq h1 h2).2
    have hab : a ≠ b := fun e => by rw [e] at hab1; exact lt_irrefl _ hab1
    have hblkab : K.blk a ≠ K.blk b := by rw [hba, hbb]; omega
    set AU := T.filter (fun q => q = a ∨ q = b ∨ K.ExpandsUp S (K.blk q)) with hAU
    set DD := T.filter (fun q => q = a ∨ q = b ∨ ¬ K.ExpandsUp S (K.blk q)) with hDD
    have hAUch : IsChain (-1) (AU : Set Pt) := by
      rw [hAU, hT]
      refine K.side_glue (Or.inr rfl) S (K.Ulist S) hSI (K.Ulist_subset S) hF.1 C hCB hCne
        (fun j => K.ExpandsUp S j) ?_ a b haT hbT hblkab ?_
      · intro j hj hE
        have hCj : C j = K.piece (-1) (K.Ulist S) j := by simp only [hC, hE, ↓reduceIte]
        rw [hCj]
        exact ⟨(K.piece_spec _ _ (hSI hj)).2.2.1, (K.piece_spec _ _ (hSI hj)).2.2.2.2⟩
      · intro j hj; rw [K.mem_Ulist hj, hba, hbb]
    have hDDch : IsChain 1 (DD : Set Pt) := by
      have hX : ∀ j ∈ S, (fun j => ¬ K.ExpandsUp S j) j → IsChain 1 (C j : Set Pt) ∧
          (2 ≤ (C j).card → K.TestsPass 1 (K.Dlist S) j) := by
        intro j hj hE
        have hCj : C j = K.piece 1 (K.Dlist S) j := by simp only [hC, hE, ↓reduceIte]
        rw [hCj]
        exact ⟨(K.piece_spec _ _ (hSI hj)).2.2.1, (K.piece_spec _ _ (hSI hj)).2.2.2.2⟩
      have hY : ∀ j ∈ S, j ∈ K.Dlist S ↔ (j = K.blk a ∨ j = K.blk b ∨
          (fun j => ¬ K.ExpandsUp S j) j) := by
        intro j hj; rw [K.mem_Dlist hj, hba, hbb]
      have h := K.side_glue (Or.inl rfl) S (K.Dlist S) hSI (K.Dlist_subset S) hF.2 C hCB hCne
        (fun j => ¬ K.ExpandsUp S j) hX a b haT hbT hblkab hY
      rw [hDD, hT]
      convert h using 3
    refine ⟨T, hTP, ?_, hTS, hTcard⟩
    apply convexPosition_of_cap_cup T AU DD a b (K.xinj.mono (Finset.coe_subset.2 hTP))
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) _ (by simp [hAU, haT])
      (by simp [hAU, hbT]) (by simp [hDD, haT]) (by simp [hDD, hbT]) hab1 hAUch hDDch
    · intro q hq h1 h2
      rw [hAU, Finset.mem_filter] at hq
      have hE : K.ExpandsUp S (K.blk q) := by
        rcases hq.2 with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
      exact ⟨(hpos q hq.1 h1 h2).1, (hpos q hq.1 h1 h2).2, (hside q hq.1 h1 h2).2 hE⟩
    · intro q hq h1 h2
      rw [hDD, Finset.mem_filter] at hq
      have hE : ¬ K.ExpandsUp S (K.blk q) := by
        rcases hq.2 with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
      refine ⟨(hpos q hq.1 h1 h2).1, (hpos q hq.1 h1 h2).2, ?_⟩
      have h3 : ¬ orient a q b < 0 := fun h' => hE ((hside q hq.1 h1 h2).1 h')
      have h4 : orient a q b ≠ 0 :=
        K.gen a (hTP haT) q (hTP hq.1) b (hTP hbT) (Ne.symm h1) h2 hab
      rcases lt_or_gt_of_ne h4 with h5 | h5
      · exact absurd h5 h3
      · exact h5
    · intro q hq
      by_cases hE : K.ExpandsUp S (K.blk q)
      · exact Or.inl (by rw [hAU, Finset.mem_filter]; exact ⟨hq, Or.inr (Or.inr hE)⟩)
      · exact Or.inr (by rw [hDD, Finset.mem_filter]; exact ⟨hq, Or.inr (Or.inr hE)⟩)

lemma maxConv_mono {X Y : Finset Pt} (h : X ⊆ Y) : maxConv X ≤ maxConv Y := by
  obtain ⟨S, hS, hc, e⟩ := exists_maxConv X
  rw [← e]; exact le_maxConv (hS.trans h) hc

/-- **Global convex-position gluing formula.** The largest number of points of `P` in convex
position is the maximum of the one-block values `maxConv (B j)` and of the weight sums
`∑_{j ∈ S} convWeight S j` over feasible sets `S` of at least two block indices. -/
theorem maxConv_eq :
    maxConv K.P = max (K.idx.sup (fun j => maxConv (K.B j)))
      ((K.idx.powerset.filter (fun S => 2 ≤ S.card ∧ K.Feasible S)).sup
        (fun S => ∑ j ∈ S, K.convWeight S j)) := by
  apply le_antisymm
  · obtain ⟨T, hTP, hT, e⟩ := exists_maxConv K.P
    rw [← e]
    by_cases h2 : 2 ≤ (T.image K.blk).card
    · have hSI : T.image K.blk ⊆ K.idx := Finset.image_subset_image hTP
      obtain ⟨hF, hc⟩ := (K.conv_exact _ hSI h2).1 T hTP hT rfl
      refine le_trans hc (le_trans ?_ (le_max_right _ _))
      exact Finset.le_sup (f := fun S => ∑ j ∈ S, K.convWeight S j)
        (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSI, h2, hF⟩)
    · push Not at h2
      rcases T.eq_empty_or_nonempty with h | h
      · subst h; simp
      · obtain ⟨t, ht⟩ := h
        have hsub : T ⊆ K.B (K.blk t) := by
          intro q hq
          have := Finset.card_le_one.1 (by omega : (T.image K.blk).card ≤ 1) _
            (Finset.mem_image_of_mem _ hq) _ (Finset.mem_image_of_mem _ ht)
          exact K.mem_B.2 ⟨hTP hq, this⟩
        refine le_trans (le_maxConv hsub hT) (le_trans ?_ (le_max_left _ _))
        exact Finset.le_sup (f := fun j => maxConv (K.B j)) (Finset.mem_image_of_mem _ (hTP ht))
  · apply max_le
    · apply Finset.sup_le; intro j _; exact maxConv_mono (K.B_subset j)
    · apply Finset.sup_le; intro S hS
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hS
      obtain ⟨T, hTP, hT, _, e⟩ := (K.conv_exact S (Finset.mem_powerset.1 h1) h2).2 h3
      rw [← e]; exact le_maxConv hTP hT

/-- If the representatives of `S` are in convex position, `S` is feasible. -/
lemma feasible_of_convex_quotient (S : Finset ℕ) (hSI : S ⊆ K.idx) (hS2 : 2 ≤ S.card)
    (hQ : ConvexPosition ((S.image K.rep : Finset Pt) : Set Pt)) : K.Feasible S := by
  have hlh := lo_lt_hi hS2
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hloS := lo_mem hSne
  have hhiS := hi_mem hSne
  have rB : ∀ j ∈ S, K.rep j ∈ K.P ∧ K.blk (K.rep j) = j := fun j hj =>
    K.mem_B.1 (K.rep_mem_B (hSI hj))
  set Q := S.image K.rep with hQdef
  have hQP : Q ⊆ K.P := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx; exact (rB j hj).1
  have hgenQ : ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, p ≠ q → q ≠ r → p ≠ r → orient p q r ≠ 0 :=
    fun p hp q hq r hr => K.gen p (hQP hp) q (hQP hq) r (hQP hr)
  set a := K.rep (lo S)
  set b := K.rep (hi S)
  have haQ : a ∈ Q := Finset.mem_image_of_mem _ hloS
  have hbQ : b ∈ Q := Finset.mem_image_of_mem _ hhiS
  have hrep_lt : ∀ i ∈ S, ∀ j ∈ S, i < j → (K.rep i).1 < (K.rep j).1 := by
    intro i hi j hj hij
    exact K.lt_of_blk_lt (rB i hi).1 (rB j hj).1 (by rw [(rB i hi).2, (rB j hj).2]; exact hij)
  have hamin : ∀ q ∈ Q, a.1 ≤ q.1 := by
    intro q hq; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    rcases eq_or_lt_of_le (lo_le hj) with e | l
    · rw [← e]
    · exact (hrep_lt _ hloS _ hj l).le
  have hbmax : ∀ q ∈ Q, q.1 ≤ b.1 := by
    intro q hq; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    rcases eq_or_lt_of_le (le_hi hj) with e | l
    · rw [e]
    · exact (hrep_lt _ hj _ hhiS l).le
  have hU := isChain_side_of_convexPosition (σ := -1) (Or.inr rfl) Q a b hQ hgenQ haQ hbQ
    hamin hbmax
  have hD := isChain_side_of_convexPosition (σ := 1) (Or.inl rfl) Q a b hQ hgenQ haQ hbQ
    hamin hbmax
  constructor
  · refine isChain_mono ?_ hU
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjS := K.Ulist_subset S hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨Finset.mem_image_of_mem _ hjS, ?_⟩
    rcases (Finset.mem_filter.1 hj).2 with h | h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by unfold Up at h; linarith))
  · refine isChain_mono ?_ hD
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjS := K.Dlist_subset S hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨Finset.mem_image_of_mem _ hjS, ?_⟩
    rcases (Finset.mem_filter.1 hj).2 with h | h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr (Or.inl rfl)
    · by_cases h1 : j = lo S
      · rw [h1]; exact Or.inl rfl
      by_cases h2 : j = hi S
      · rw [h2]; exact Or.inr (Or.inl rfl)
      refine Or.inr (Or.inr ?_)
      unfold Up at h
      have l1 : lo S < j := lt_of_le_of_ne (lo_le hjS) (Ne.symm h1)
      have l2 : j < hi S := lt_of_le_of_ne (le_hi hjS) h2
      have hne : orient a (K.rep j) b ≠ 0 :=
        hgenQ a haQ _ (Finset.mem_image_of_mem _ hjS) b hbQ
          (ne_of_fst_lt (hrep_lt _ hloS _ hjS l1)) (ne_of_fst_lt (hrep_lt _ hjS _ hhiS l2))
          (ne_of_fst_lt (hrep_lt _ hloS _ hhiS hlh))
      rcases lt_or_gt_of_ne hne with h3 | h3
      · exact absurd h3 h
      · linarith

lemma card_P_eq : K.P.card = ∑ j ∈ K.idx, (K.B j).card :=
  Finset.card_eq_sum_card_image K.blk K.P

lemma convWeight_ge_sum (h2 : 2 ≤ K.idx.card)
    (hQ : ConvexPosition ((K.idx.image K.rep : Finset Pt) : Set Pt)) :
    ∑ j ∈ K.idx, K.convWeight K.idx j ≤ maxConv K.P := by
  obtain ⟨T, hTP, hT, _, e⟩ := (K.conv_exact K.idx (subset_refl _) h2).2
    (K.feasible_of_convex_quotient K.idx (subset_refl _) h2 hQ)
  rw [← e]; exact le_maxConv hTP hT

/-- **A compatible convex quotient preserves the conjectured threshold.** Suppose the
representatives are in convex position, every block passes the expansion tests of its
assigned list, and its maximum cap or cup in the assigned direction equals its convex-position
number. If every block satisfies `|B_j| ≤ 2^(C(B_j) - 1)`, then `|P| ≤ 2^(C(P) - 1)`. -/
theorem threshold_of_convex_quotient (h2 : 2 ≤ K.idx.card)
    (hQ : ConvexPosition ((K.idx.image K.rep : Finset Pt) : Set Pt))
    (htest : ∀ j ∈ K.idx,
      (K.ExpandsUp K.idx j → K.TestsPass (-1) (K.Ulist K.idx) j ∧
          maxChain (-1) (K.B j) = maxConv (K.B j)) ∧
      (¬ K.ExpandsUp K.idx j → K.TestsPass 1 (K.Dlist K.idx) j ∧
          maxChain 1 (K.B j) = maxConv (K.B j)))
    (hloc : ∀ j ∈ K.idx, (K.B j).card ≤ 2 ^ (maxConv (K.B j) - 1)) :
    K.P.card ≤ 2 ^ (maxConv K.P - 1) := by
  have hw : ∀ j ∈ K.idx, K.convWeight K.idx j = maxConv (K.B j) := by
    intro j hj
    unfold convWeight chainWeight
    by_cases hE : K.ExpandsUp K.idx j
    · obtain ⟨t, e⟩ := (htest j hj).1 hE
      simp only [hE, t, ↓reduceIte, e]
    · obtain ⟨t, e⟩ := (htest j hj).2 hE
      simp only [hE, t, ↓reduceIte, e]
  have hsum : ∑ j ∈ K.idx, maxConv (K.B j) ≤ maxConv K.P := by
    rw [← Finset.sum_congr rfl hw]; exact K.convWeight_ge_sum h2 hQ
  have hne : K.idx.Nonempty := Finset.card_pos.1 (by omega)
  calc K.P.card = ∑ j ∈ K.idx, (K.B j).card := K.card_P_eq
    _ ≤ ∑ j ∈ K.idx, 2 ^ (maxConv (K.B j) - 1) := Finset.sum_le_sum hloc
    _ ≤ 2 ^ (∑ j ∈ K.idx, maxConv (K.B j) - 1) :=
        sum_two_pow_pred_le K.idx hne _ (fun j hj => one_le_maxConv (K.B_nonempty hj))
    _ ≤ 2 ^ (maxConv K.P - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The outward chain length of block `j` for the full index set: its longest cap if its
extra points expand upward, its longest cup otherwise. -/
def outward (j : ℕ) : ℕ :=
  if K.ExpandsUp K.idx j then maxChain (-1) (K.B j) else maxChain 1 (K.B j)

/-- **The sharp class from a joint profile bound.** Suppose the representatives are in convex
position, every block passes the expansion tests of its assigned list, and `P` has no `k`
points in convex position. If each block obeys the profile bound
`|B_j| ≤ F_{k-2}(s_j)` with `s_j` its outward chain length (for Baek–Balko decomposable
blocks this is their Theorem 8, an external result assumed here as a hypothesis), then
`|P| ≤ 2^(k-2)`. -/
theorem threshold_of_profile_bound (k : ℕ) (hk : 2 ≤ k) (h2 : 2 ≤ K.idx.card)
    (hQ : ConvexPosition ((K.idx.image K.rep : Finset Pt) : Set Pt))
    (htest : ∀ j ∈ K.idx,
      (K.ExpandsUp K.idx j → K.TestsPass (-1) (K.Ulist K.idx) j) ∧
      (¬ K.ExpandsUp K.idx j → K.TestsPass 1 (K.Dlist K.idx) j))
    (hno : ∀ T ⊆ K.P, ConvexPosition (T : Set Pt) → T.card < k)
    (hloc : ∀ j ∈ K.idx, (K.B j).card ≤ F (k - 2) (K.outward j)) :
    K.P.card ≤ 2 ^ (k - 2) := by
  have hw : ∀ j ∈ K.idx, K.convWeight K.idx j = K.outward j := by
    intro j hj
    unfold convWeight chainWeight outward
    by_cases hE : K.ExpandsUp K.idx j
    · simp only [hE, (htest j hj).1 hE, ↓reduceIte]
    · simp only [hE, (htest j hj).2 hE, ↓reduceIte]
  have hP : maxConv K.P < k := by
    obtain ⟨T, hTP, hT, e⟩ := exists_maxConv K.P
    rw [← e]; exact hno T hTP hT
  have hsum : ∑ j ∈ K.idx, K.outward j ≤ (k - 2) + 1 := by
    have e : ∑ j ∈ K.idx, K.outward j = ∑ j ∈ K.idx, K.convWeight K.idx j :=
      (Finset.sum_congr rfl hw).symm
    have := K.convWeight_ge_sum h2 hQ
    omega
  calc K.P.card = ∑ j ∈ K.idx, (K.B j).card := K.card_P_eq
    _ ≤ ∑ j ∈ K.idx, F (k - 2) (K.outward j) := Finset.sum_le_sum hloc
    _ ≤ 2 ^ (k - 2) := sum_F_le_two_pow (k - 2) K.idx K.outward hsum

/-- The longest cap, by the exact chain formula. -/
theorem maxCap_eq :
    maxChain (-1) K.P = (K.idx.powerset.filter (fun L => L.Nonempty ∧
      IsCap ((L.image K.rep : Finset Pt) : Set Pt))).sup
        (fun L => ∑ j ∈ L, K.chainWeight (-1) L j) :=
  K.maxChain_eq (Or.inr rfl)

/-- The longest cup, by the exact chain formula. -/
theorem maxCup_eq :
    maxChain 1 K.P = (K.idx.powerset.filter (fun L => L.Nonempty ∧
      IsCup ((L.image K.rep : Finset Pt) : Set Pt))).sup
        (fun L => ∑ j ∈ L, K.chainWeight 1 L j) :=
  K.maxChain_eq (Or.inl rfl)

end OrderedCluster

end

end ErdosSzekeresClusterProfiles

