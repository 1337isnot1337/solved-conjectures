import Conjectures.SmallClassUniversal.Basic
import Conjectures.SmallClassUniversal.Rows

/-!
# Binary trees with matched leaves along a path

`chain h μ` is the graph `G_x` of Section 3 of the source.  It consists of a one-way infinite path
`p_0 p_1 p_2 ⋯` and, for every `k`, a binary tree of depth `h k` whose root is joined to `p_k` and
whose leaves are matched by `μ k`.  A vertex is a triple `(k, j, q)`.  For `j ≤ h k` it is the
`q`-th vertex at height `j` of the `k`-th tree, and for `j = h k + 1` it is `p_k`.  Every vertex has
a parent `up`, where the parent of the root of the `k`-th tree is `p_k` and the parent of `p_k` is
`p_{k+1}`.

The file proves that short walks without immediate reversals are not closed, both for walks without
matching edges (`tree_walk_ne`) and for walks inside one tree whose matching has a row system
(`matched_walk_ne`).
-/

namespace SmallClassUniversal

/-- The vertices of the chain of trees. -/
@[ext] structure Vtx (h : ℕ → ℕ) where
  /-- The index of the tree. -/
  k : ℕ
  /-- The height in the tree; `h k + 1` for the path vertex. -/
  j : ℕ
  /-- The position at this height. -/
  q : ℕ
  hj : j ≤ h k + 1
  hq : q < 2 ^ (h k - j)

namespace Vtx

variable {h : ℕ → ℕ}

theorem half_lt {n j q : ℕ} (hj : j ≤ n) (hq : q < 2 ^ (n - j)) : q / 2 < 2 ^ (n - (j + 1)) := by
  rcases Nat.lt_or_ge j n with h | h
  · rw [show n - j = n - (j + 1) + 1 by omega, pow_succ] at hq
    omega
  · obtain rfl : j = n := by omega
    simp at hq
    simp [hq]

/-- The path vertex `p_k`. -/
def path (h : ℕ → ℕ) (k : ℕ) : Vtx h := ⟨k, h k + 1, 0, le_rfl, by positivity⟩

/-- The parent of a vertex. -/
def up (a : Vtx h) : Vtx h :=
  if hj : a.j ≤ h a.k then ⟨a.k, a.j + 1, a.q / 2, by omega, half_lt hj a.hq⟩ else path h (a.k + 1)

theorem up_of_le {a : Vtx h} (hj : a.j ≤ h a.k) :
    a.up.k = a.k ∧ a.up.j = a.j + 1 ∧ a.up.q = a.q / 2 := by
  simp [up, hj]

theorem up_of_lt {a : Vtx h} (hj : h a.k < a.j) : a.up = path h (a.k + 1) := by
  simp [up, Nat.not_le.2 hj]

theorem le_of_up_k {a : Vtx h} (hk : a.up.k = a.k) : a.j ≤ h a.k := by
  by_contra hc
  rw [up_of_lt (Nat.lt_of_not_le hc)] at hk
  simp [path] at hk

/-- A rank that increases from every vertex to its parent. -/
def rank (a : Vtx h) : ℕ := (∑ i ∈ Finset.range a.k, (h i + 2)) + a.j

theorem rank_lt_up (a : Vtx h) : a.rank < a.up.rank := by
  rcases Nat.lt_or_ge (h a.k) a.j with hj | hj
  · rw [up_of_lt hj]
    simp only [rank, path, Finset.sum_range_succ]
    have := a.hj
    omega
  · obtain ⟨h1, h2, -⟩ := up_of_le hj
    simp only [rank, h1, h2]; omega

theorem rank_iterate_strictMono (a : Vtx h) : StrictMono fun n => (up^[n] a).rank :=
  strictMono_nat_of_lt_succ fun n => by
    simp only [Function.iterate_succ_apply']; exact rank_lt_up _

theorem iterate_inj (a : Vtx h) {m n : ℕ} (hmn : up^[m] a = up^[n] a) : m = n :=
  (rank_iterate_strictMono a).injective (congrArg rank hmn)

end Vtx

open Vtx

variable {h : ℕ → ℕ}

/-- The matching edges. -/
def LeafAdj (μ : ∀ k, PerfMatching (h k)) (a b : Vtx h) : Prop :=
  a.k = b.k ∧ a.j = 0 ∧ b.j = 0 ∧ b.q = (μ a.k).f a.q

/-- The edges between a vertex and its parent. -/
def TreeAdj (a b : Vtx h) : Prop := b = a.up ∨ a = b.up

theorem Vtx.leaf_lt {a : Vtx h} (ha : a.j = 0) : a.q < 2 ^ h a.k := by
  simpa [ha] using a.hq

theorem LeafAdj.symm {μ : ∀ k, PerfMatching (h k)} {a b : Vtx h} (hab : LeafAdj μ a b) :
    LeafAdj μ b a := by
  obtain ⟨h1, h2, h3, h4⟩ := hab
  refine ⟨h1.symm, h3, h2, ?_⟩
  rw [h4, ← h1, (μ a.k).invol _ (leaf_lt h2)]

/-- The path with a binary tree with matched leaves at every vertex. -/
def chain (h : ℕ → ℕ) (μ : ∀ k, PerfMatching (h k)) : SimpleGraph (Vtx h) where
  Adj a b := TreeAdj a b ∨ LeafAdj μ a b
  symm := ⟨fun _ _ hab => hab.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩
  loopless := ⟨fun a hab => by
    rcases hab with (h | h) | ⟨-, h1, -, h2⟩
    · exact (rank_lt_up a).ne (congrArg rank h)
    · exact (rank_lt_up a).ne (congrArg rank h)
    · exact (μ a.k).ne _ (leaf_lt h1) h2.symm⟩

/-! ### Walks without matching edges -/

/-- The last step `a → b` of a walk from `u` along tree edges that has only gone up, or has gone
down at least once. -/
def TreeState (u a b : Vtx h) : Prop :=
  (∃ n, a = up^[n] u ∧ b = a.up) ∨ (a = b.up ∧ ∀ n, b ≠ up^[n] u)

theorem TreeState.first {u b : Vtx h} (hb : TreeAdj u b) : TreeState u u b := by
  rcases hb with hb | hb
  · exact Or.inl ⟨0, rfl, hb⟩
  · refine Or.inr ⟨hb, fun n hn => ?_⟩
    have : up^[n + 1] u = up^[0] u := by
      rw [Function.iterate_succ_apply', ← hn, ← hb]; rfl
    exact absurd (iterate_inj u this) (by omega)

theorem TreeState.next {u a b c : Vtx h} (hs : TreeState u a b) (hb : TreeAdj b c) (hac : a ≠ c) :
    TreeState u b c := by
  rcases hs with ⟨n, h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb with hb | hb
  · exact Or.inl ⟨n + 1, by rw [Function.iterate_succ_apply', ← h1, h2], hb⟩
  · refine Or.inr ⟨hb, fun m hm => hac ?_⟩
    have : up^[m + 1] u = up^[n + 1] u := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hm, ← h1, ← hb, h2]
    have := iterate_inj u this
    rw [h1, hm, show m = n by omega]
  · exact absurd (h1.trans hb.symm) hac
  · refine Or.inr ⟨hb, fun m hm => h2 (m + 1) ?_⟩
    rw [Function.iterate_succ_apply', ← hm, hb]

theorem TreeState.ne {u a b : Vtx h} (hs : TreeState u a b) : b ≠ u := by
  rcases hs with ⟨n, h1, h2⟩ | ⟨-, h2⟩
  · intro hb
    have : up^[n + 1] u = up^[0] u := by
      rw [Function.iterate_succ_apply', ← h1, ← h2, hb]; rfl
    exact absurd (iterate_inj u this) (by omega)
  · exact h2 0

/-- A walk along tree edges without immediate reversals is not closed. -/
theorem tree_walk_ne {L : ℕ} (hL : 1 ≤ L) (p : ℕ → Vtx h) (hp : ∀ i < L, TreeAdj (p i) (p (i + 1)))
    (hnb : ∀ i, i + 2 ≤ L → p i ≠ p (i + 2)) : p L ≠ p 0 := by
  have key : ∀ i, i + 1 ≤ L → TreeState (p 0) (p i) (p (i + 1)) := by
    intro i
    induction i with
    | zero => intro hi; exact TreeState.first (hp 0 hi)
    | succ i ih => intro hi; exact (ih (by omega)).next (hp (i + 1) hi) (hnb i hi)
  have := (key (L - 1) (by omega)).ne
  rwa [show L - 1 + 1 = L by omega] at this

/-! ### Walks inside one tree with matching edges -/

theorem div_pow_eq {x y a b : ℕ} (hxy : x / 2 ^ a = y / 2 ^ b) (c : ℕ) :
    x / 2 ^ (a + c) = y / 2 ^ (b + c) := by
  rw [pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hxy]

/-- The leaf `l` and the vertex `b` have the same ancestor at height `t`. -/
def Meets (t l : ℕ) (b : Vtx h) : Prop := b.j ≤ t ∧ l / 2 ^ t = b.q / 2 ^ (t - b.j)

theorem Meets.mono {t t' l : ℕ} {b : Vtx h} (hm : Meets t l b) (ht : t ≤ t') : Meets t' l b := by
  refine ⟨hm.1.trans ht, ?_⟩
  have := div_pow_eq hm.2 (t' - t)
  have h1 := hm.1
  rwa [show t + (t' - t) = t' by omega, show t - b.j + (t' - t) = t' - b.j by omega] at this

/-- The state of a walk after `i` steps `… → a → b` from `u` without matching edges, inside one
tree: a common ancestor of `u` and `b` at height `T`. -/
def State0 (u : Vtx h) (i : ℕ) (a b : Vtx h) : Prop :=
  TreeState u a b ∧ ∃ T, u.j ≤ T ∧ b.j ≤ T ∧ u.q / 2 ^ (T - u.j) = b.q / 2 ^ (T - b.j) ∧
    T - u.j + (T - b.j) ≤ i ∧ (b = a.up → T = b.j)

/-- The state of a walk after `i` steps `… → a → b` that has used a matching edge.  The last matching
edge ended in the leaf `l`, whose row is `(X, Y)`, and since then the walk has reached height `t`. -/
def State1 (s n : ℕ) (F : ℕ → ℕ) (ρ : ℕ → ZMod (2 ^ s) × ZMod (2 ^ s)) (i : ℕ) (a b : Vtx h) :
    Prop :=
  ∃ (l t i₀ : ℕ) (X Y : ℤ), l < 2 ^ n ∧ ρ l = ((X : ZMod (2 ^ s)), (Y : ZMod (2 ^ s))) ∧
    1 ≤ |X| ∧ |Y| < |X| ∧ |X| ≤ 2 ^ i₀ ∧ i₀ + t ≤ i ∧
    ((b.j = t ∧ b.q = l / 2 ^ t ∧ ((t = 0 ∧ a.j = 0 ∧ a.q = F l) ∨
        (a.j + 1 = t ∧ a.q = l / 2 ^ a.j))) ∨
      (a = b.up ∧ b.j < t ∧ b.q / 2 ^ (t - b.j) = l / 2 ^ t ∧ b.q ≠ l / 2 ^ b.j))

theorem up_data {a b : Vtx h} (hk : a.k = b.k) (hb : b = a.up) : b.j = a.j + 1 ∧ b.q = a.q / 2 := by
  subst hb
  obtain ⟨-, h1, h2⟩ := up_of_le (le_of_up_k hk.symm)
  exact ⟨h1, h2⟩

theorem State1.next {s n : ℕ} {F : ℕ → ℕ} {ρ : ℕ → ZMod (2 ^ s) × ZMod (2 ^ s)} (hs : 1 ≤ s)
    (hF : ∀ l < 2 ^ n, F l < 2 ^ n) (hFF : ∀ l < 2 ^ n, F (F l) = l)
    (h1 : ∀ l < 2 ^ n, ∀ l' < 2 ^ n, l / 2 ^ (s - 1) = l' / 2 ^ (s - 1) →
      ρ l' = ((ρ l).1, (ρ l).2 + (2 * l' - 2 * l) * (ρ l).1))
    (h2 : ∀ l < 2 ^ n, ρ (F l) = ((ρ l).2, (ρ l).1)) {i : ℕ} (hi : i + 1 ≤ s - 1) {a b c : Vtx h}
    (hst : State1 s n F ρ i a b) (hkb : a.k = b.k) (hkc : b.k = c.k) (hn : h b.k = n)
    (hbc : TreeAdj b c ∨ (b.j = 0 ∧ c.j = 0 ∧ c.q = F b.q)) (hac : a ≠ c) :
    State1 s n F ρ (i + 1) b c := by
  obtain ⟨l, t, i₀, X, Y, hl, hρ, hX, hY, hX', hit, hcase⟩ := hst
  rcases hbc with (hbc | hbc) | ⟨hbj, hcj, hcq⟩
  · -- one step up
    obtain ⟨hc1, hc2⟩ := up_data hkc hbc
    rcases hcase with ⟨hb1, hb2, -⟩ | ⟨hb1, -⟩
    · refine ⟨l, t + 1, i₀, X, Y, hl, hρ, hX, hY, hX', by omega, Or.inl ⟨by omega, ?_, Or.inr
        ⟨by omega, by rw [hb2, hb1]⟩⟩⟩
      rw [hc2, hb2, Nat.div_div_eq_div_mul, ← pow_succ]
    · exact absurd (hb1.trans hbc.symm) hac
  · -- one step down
    obtain ⟨hc1, hc2⟩ := up_data hkc.symm hbc
    rcases hcase with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3, hb4⟩
    · refine ⟨l, t, i₀, X, Y, hl, hρ, hX, hY, hX', by omega, Or.inr ⟨hbc, by omega, ?_, ?_⟩⟩
      · rw [show t - c.j = 1 by omega, pow_one, ← hc2, hb2]
      · intro hcq
        rcases hb3 with ⟨h0, -⟩ | ⟨h3, h4⟩
        · omega
        · refine hac (Vtx.ext (hkb.trans hkc) (by omega) ?_)
          rw [h4, hcq, show a.j = c.j by omega]
    · refine ⟨l, t, i₀, X, Y, hl, hρ, hX, hY, hX', by omega, Or.inr ⟨hbc, by omega, ?_, ?_⟩⟩
      · rw [← hb3, hc2, Nat.div_div_eq_div_mul, ← pow_succ', show t - c.j = t - b.j + 1 by omega]
      · intro hcq
        apply hb4
        rw [hc2, hcq, Nat.div_div_eq_div_mul, ← pow_succ, hc1]
  · -- a matching edge
    rcases hcase with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3, hb4⟩
    · obtain rfl : t = 0 := by omega
      rcases hb3 with ⟨-, h3, h4⟩ | ⟨h3, -⟩
      · refine absurd (Vtx.ext (hkb.trans hkc) (by omega) ?_) hac
        rw [h4, hcq, hb2]; simp
      · omega
    · rw [hbj] at hb2 hb3 hb4
      simp only [Nat.sub_zero, pow_zero, Nat.div_one] at hb3 hb4
      have hbl : b.q < 2 ^ n := by rw [← hn]; exact leaf_lt hbj
      have hbl' : l / 2 ^ (s - 1) = b.q / 2 ^ (s - 1) := by
        have := div_pow_eq hb3.symm (s - 1 - t)
        rwa [show t + (s - 1 - t) = s - 1 by omega] at this
      have hρ' := h1 l hl b.q hbl hbl'
      rw [hρ] at hρ'
      set δ : ℤ := (b.q : ℤ) - l with hδ
      have hδ0 : δ ≠ 0 := by rw [hδ]; intro h0; apply hb4; omega
      have hδt : |δ| + 1 ≤ 2 ^ t := by
        have e1 := Nat.div_add_mod b.q (2 ^ t)
        have e2 := Nat.div_add_mod l (2 ^ t)
        have e3 := Nat.mod_lt b.q (show 0 < 2 ^ t by positivity)
        have e4 := Nat.mod_lt l (show 0 < 2 ^ t by positivity)
        rw [hb3] at e1
        have e5 : δ = (b.q % 2 ^ t : ℕ) - (l % 2 ^ t : ℕ) := by rw [hδ]; omega
        have e6 : (((2 ^ t : ℕ) : ℤ)) = 2 ^ t := by push_cast; rfl
        rw [e5, ← e6]
        rcases abs_cases (((b.q % 2 ^ t : ℕ) : ℤ) - (l % 2 ^ t : ℕ)) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
      have hδ1 : 1 ≤ |δ| := Int.one_le_abs hδ0
      have hm : |2 * δ * X| = 2 * |δ| * |X| := by rw [abs_mul, abs_mul]; simp
      have hlow : |X| < |Y + 2 * δ * X| := by
        have e1 : |2 * δ * X| - |Y| ≤ |Y + 2 * δ * X| := by
          have := abs_sub_abs_le_abs_sub (2 * δ * X) (-Y)
          rw [abs_neg, sub_neg_eq_add, add_comm (2 * δ * X)] at this
          exact this
        rw [hm] at e1
        nlinarith
      have hup : |Y + 2 * δ * X| ≤ 2 ^ (i₀ + t + 1) := by
        have e1 : |Y + 2 * δ * X| ≤ |Y| + |2 * δ * X| := abs_add_le _ _
        rw [hm] at e1
        have e2 : |Y + 2 * δ * X| ≤ 2 * 2 ^ t * |X| := by nlinarith
        refine e2.trans ?_
        rw [pow_succ, pow_add]
        have : (0 : ℤ) < 2 ^ t := by positivity
        nlinarith
      refine ⟨F b.q, 0, i₀ + t + 1, Y + 2 * δ * X, X, hF _ hbl, ?_, by omega, hlow, hup, by omega,
        Or.inl ⟨hcj, by simpa using hcq, Or.inl ⟨rfl, hbj, (hFF _ hbl).symm⟩⟩⟩
      rw [h2 _ hbl, hρ', hδ]
      push_cast
      ext
      · simp only; ring
      · rfl

theorem State0.next {u a b c : Vtx h} {i : ℕ} (hst : State0 u i a b) (hkc : b.k = c.k)
    (hbc : TreeAdj b c) (hac : a ≠ c) : State0 u (i + 1) b c := by
  obtain ⟨hs, T, h1, h2, h3, h4, h5⟩ := hst
  refine ⟨hs.next hbc hac, ?_⟩
  rcases hbc with hbc | hbc
  · obtain ⟨hc1, hc2⟩ := up_data hkc hbc
    have hT : T = b.j := by
      rcases hs with ⟨n, h6, h7⟩ | ⟨h6, -⟩
      · exact h5 h7
      · exact absurd (h6.trans hbc.symm) hac
    subst hT
    refine ⟨c.j, by omega, le_rfl, ?_, by omega, fun _ => rfl⟩
    have := div_pow_eq h3 1
    rw [Nat.sub_self, Nat.zero_add, pow_one, ← hc2] at this
    rw [Nat.sub_self, pow_zero, Nat.div_one, ← this]
    congr 2; omega
  · obtain ⟨hc1, hc2⟩ := up_data hkc.symm hbc
    refine ⟨T, h1, by omega, ?_, by omega, fun h6 => ?_⟩
    · rw [h3, hc2, Nat.div_div_eq_div_mul, ← pow_succ']; congr 2; omega
    · have := (up_data hkc h6).1; omega

/-- In a tree whose matching has a row system modulo `2 ^ s`, a walk of length at most `s - 1`
without immediate reversals is not closed. -/
theorem matched_walk_ne {s k L : ℕ} (μ : ∀ k, PerfMatching (h k))
    (hrow : RowSystem s (h k) (μ k).f) (hL : 1 ≤ L) (hLs : L ≤ s - 1) (p : ℕ → Vtx h)
    (hk : ∀ i ≤ L, (p i).k = k) (hp : ∀ i < L, (chain h μ).Adj (p i) (p (i + 1)))
    (hnb : ∀ i, i + 2 ≤ L → p i ≠ p (i + 2)) : p L ≠ p 0 := by
  have hfirst : ∀ {i a b c}, i + 1 ≤ s - 1 → State0 (p 0) i a b ∨ (i = 0 ∧ b = p 0) → b.k = k →
      LeafAdj μ b c → ∃ l₀ < 2 ^ h k, Meets (s - 1) l₀ (p 0) ∧ ∀ ρ : ℕ → ZMod (2 ^ s) × ZMod (2 ^ s),
        ρ l₀ = (0, 1) → (∀ l < 2 ^ h k, ρ ((μ k).f l) = ((ρ l).2, (ρ l).1)) →
        State1 s (h k) (μ k).f ρ (i + 1) b c := by
    intro i a b c hi hst hbk ⟨hc1, hc2, hc3, hc4⟩
    have hbl : b.q < 2 ^ h k := by rw [← hbk]; exact leaf_lt hc2
    refine ⟨b.q, hbl, ?_, ?_⟩
    · rcases hst with ⟨-, T, h1, h2, h3, h4, -⟩ | ⟨-, rfl⟩
      · refine Meets.mono (t := T) ⟨h1, ?_⟩ (by omega)
        rw [h3, hc2]; simp
      · refine Meets.mono (t := 0) ⟨by omega, ?_⟩ (by omega)
        simp
    · intro ρ h0 h2
      rw [hbk] at hc4
      refine ⟨(μ k).f b.q, 0, 0, 1, 0, (μ k).lt _ hbl, ?_, by simp, by simp, by simp, by omega,
        Or.inl ⟨hc3, by simpa using hc4, Or.inl ⟨rfl, hc2, ((μ k).invol _ hbl).symm⟩⟩⟩
      rw [h2 _ hbl, h0]; simp
  have key : ∀ i, i + 1 ≤ L → State0 (p 0) (i + 1) (p i) (p (i + 1)) ∨
      ∃ l₀ < 2 ^ h k, Meets (s - 1) l₀ (p 0) ∧ ∃ ρ : ℕ → ZMod (2 ^ s) × ZMod (2 ^ s),
        ρ l₀ = (0, 1) ∧
        (∀ l < 2 ^ h k, ∀ l' < 2 ^ h k, l / 2 ^ (s - 1) = l' / 2 ^ (s - 1) →
          ρ l' = ((ρ l).1, (ρ l).2 + (2 * l' - 2 * l) * (ρ l).1)) ∧
        (∀ l < 2 ^ h k, ρ ((μ k).f l) = ((ρ l).2, (ρ l).1)) ∧
        State1 s (h k) (μ k).f ρ (i + 1) (p i) (p (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rcases hp 0 hi with ht | hl
      · left
        refine ⟨TreeState.first ht, ?_⟩
        have hkk : (p 0).k = (p (0 + 1)).k := (hk 0 (by omega)).trans (hk _ hi).symm
        rcases ht with ht | ht
        · obtain ⟨h1, h2⟩ := up_data hkk ht
          refine ⟨(p (0 + 1)).j, by omega, le_rfl, ?_, by omega, fun _ => rfl⟩
          rw [h1, h2]; simp
        · obtain ⟨h1, h2⟩ := up_data hkk.symm ht
          refine ⟨(p 0).j, le_rfl, by omega, ?_, by omega, fun h6 => ?_⟩
          · rw [h1, h2]; simp
          · have := (up_data hkk h6).1; omega
      · right
        obtain ⟨l₀, h1, h2, h3⟩ := hfirst (i := 0) (a := p 0) (by omega) (Or.inr ⟨rfl, rfl⟩)
          (hk 0 (by omega)) hl
        obtain ⟨ρ, h4, h5, h6⟩ := hrow l₀ h1
        exact ⟨l₀, h1, h2, ρ, h4, h5, h6, h3 ρ h4 h6⟩
    | succ i ih =>
      intro hi
      have hkk := (hk (i + 1) (by omega)).trans (hk (i + 1 + 1) hi).symm
      rcases ih (by omega) with hst | ⟨l₀, h1, h2, ρ, h4, h5, h6, hst⟩
      · rcases hp (i + 1) hi with ht | hl
        · exact Or.inl (hst.next hkk ht (hnb i hi))
        · right
          obtain ⟨l₀, h1, h2, h3⟩ := hfirst (by omega) (Or.inl hst) (hk (i + 1) (by omega)) hl
          obtain ⟨ρ, h4, h5, h6⟩ := hrow l₀ h1
          exact ⟨l₀, h1, h2, ρ, h4, h5, h6, h3 ρ h4 h6⟩
      · right
        refine ⟨l₀, h1, h2, ρ, h4, h5, h6, ?_⟩
        refine hst.next (by omega) (μ k).lt (μ k).invol h5 h6 (by omega)
          ((hk i (by omega)).trans (hk (i + 1) (by omega)).symm) hkk (by rw [hk (i + 1) (by omega)])
          ?_ (hnb i hi)
        rcases hp (i + 1) hi with ht | ⟨-, h7, h8, h9⟩
        · exact Or.inl ht
        · rw [hk (i + 1) (by omega)] at h9
          exact Or.inr ⟨h7, h8, h9⟩
  have hfin := key (L - 1) (by omega)
  rw [show L - 1 + 1 = L by omega] at hfin
  intro hclosed
  rcases hfin with hst | ⟨l₀, hl₀, hm, ρ, h4, h5, -, hst⟩
  · exact hst.1.ne hclosed
  rw [hclosed] at hst
  obtain ⟨l, t, i₀, X, Y, hl, hρ, hX, hY, hX', hit, hcase⟩ := hst
  have hm' : Meets (s - 1) l (p 0) := by
    refine Meets.mono (t := t) ?_ (by omega)
    rcases hcase with ⟨h1, h2, -⟩ | ⟨-, h1, h2, -⟩
    · exact ⟨h1.le, by rw [h1, h2]; simp⟩
    · exact ⟨h1.le, h2.symm⟩
  have h6 := h5 l₀ hl₀ l hl (hm.2.trans hm'.2.symm)
  rw [h4, hρ] at h6
  have h7 : (X : ZMod (2 ^ s)) = 0 := congrArg Prod.fst h6
  have h8 : ((2 ^ s : ℕ) : ℤ) ∣ X := (ZMod.intCast_zmod_eq_zero_iff_dvd X (2 ^ s)).1 h7
  have h9 := Int.le_of_dvd (by omega) ((dvd_abs _ _).2 h8)
  have h10 : (2 : ℤ) ^ i₀ < 2 ^ s := pow_lt_pow_right₀ (by norm_num) (by omega)
  push_cast at h9
  omega

end SmallClassUniversal
