import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Linear chord fraction: basic definitions

All auxiliary graphs live on the vertex type `ℕ`; finite vertex sets are `Finset ℕ`.
`ep G W` is the number of ordered adjacent pairs inside `W`, i.e. twice the number of
edges induced by `W`.
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

/-- Ordered adjacent pairs inside `W` (twice the number of induced edges). -/
def ep (G : SimpleGraph ℕ) (W : Finset ℕ) : ℕ := ((W ×ˢ W).filter (fun q => G.Adj q.1 q.2)).card

/-- Number of neighbours of `v` inside `W`. -/
def dg (G : SimpleGraph ℕ) (W : Finset ℕ) (v : ℕ) : ℕ := (W.filter (G.Adj v)).card

/-- Ordered adjacent pairs from `W₁` to `W₂`. -/
def cr (G : SimpleGraph ℕ) (W₁ W₂ : Finset ℕ) : ℕ :=
  ((W₁ ×ˢ W₂).filter (fun q => G.Adj q.1 q.2)).card

/-- Local sparsity with radius `a` and excess `σ`. -/
def LS (G : SimpleGraph ℕ) (a σ : ℝ) : Prop :=
  ∀ W : Finset ℕ, W.Nonempty → (W.card : ℝ) ≤ a → (ep G W : ℝ) ≤ 2 * (1 + σ) * W.card - 2

/-- `F` is a linear forest of `G` spanning exactly the vertex set `W` (isolated vertices allowed):
its edges are edges of `G` inside `W`, every vertex has degree at most two and every nonempty
subset `U` spans at most `|U| - 1` edges.  The number of paths is `|W| - e(F)`. -/
structure LinForest (G : SimpleGraph ℕ) (W : Finset ℕ) (F : SimpleGraph ℕ) : Prop where
  le : F ≤ G
  inW : ∀ x y, F.Adj x y → x ∈ W ∧ y ∈ W
  deg : ∀ v, dg F W v ≤ 2
  forest : ∀ U ⊆ W, U.Nonempty → ep F U + 2 ≤ 2 * U.card

/-- The path-cover estimate `P(τ, C)`: `e(W) ≤ (1+τ)|W| + C p` for every `W` covered by `p`
vertex-disjoint paths (written with doubled edge counts). -/
def PP (G : SimpleGraph ℕ) (τ C : ℝ) : Prop :=
  ∀ W F, LinForest G W F → (ep G W : ℝ) ≤ 2 * (1 + τ) * W.card + C * (2 * W.card - ep F W)

/-- Induced subgraph on `V` (as a graph on `ℕ`). -/
def ind (G : SimpleGraph ℕ) (V : Finset ℕ) : SimpleGraph ℕ where
  Adj x y := G.Adj x y ∧ x ∈ V ∧ y ∈ V
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

@[simp] lemma ind_adj (G : SimpleGraph ℕ) (V : Finset ℕ) (x y : ℕ) :
    (ind G V).Adj x y ↔ G.Adj x y ∧ x ∈ V ∧ y ∈ V := Iff.rfl

/-! ### Walks as functions -/

/-- `w` is a walk of length `n` in `G`. -/
def IsWk (G : SimpleGraph ℕ) (w : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, G.Adj (w i) (w (i + 1))

/-- There is a walk of length at most `n` from `x` to `y`. -/
def WalkLe (G : SimpleGraph ℕ) (x y : ℕ) (n : ℕ) : Prop :=
  ∃ w k, IsWk G w k ∧ k ≤ n ∧ w 0 = x ∧ w k = y

/-- Distinct members of `S` are at distance greater than `K`. -/
def Sep (G : SimpleGraph ℕ) (S : Finset ℕ) (K : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ WalkLe G x y K

/-- Neighbours inside `V`. -/
def nb (G : SimpleGraph ℕ) (V : Finset ℕ) (v : ℕ) : Finset ℕ := V.filter (G.Adj v)

/-- Iterated neighbourhood ball inside `V`. -/
def ball (G : SimpleGraph ℕ) (V : Finset ℕ) (x : ℕ) : ℕ → Finset ℕ
  | 0 => {x}
  | n + 1 => ball G V x n ∪ (ball G V x n).biUnion (nb G V)

/-! ### Basic lemmas on counts -/

lemma ep_eq_sum (G : SimpleGraph ℕ) (W : Finset ℕ) : ep G W = ∑ v ∈ W, dg G W v := by
  unfold ep dg
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]

lemma ep_mono_set (G : SimpleGraph ℕ) {W W' : Finset ℕ} (h : W' ⊆ W) : ep G W' ≤ ep G W := by
  unfold ep
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
  exact ⟨⟨h hq.1.1, h hq.1.2⟩, hq.2⟩

lemma ep_mono_graph {G G' : SimpleGraph ℕ} (h : G ≤ G') (W : Finset ℕ) : ep G W ≤ ep G' W := by
  unfold ep
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
  exact ⟨hq.1, h hq.2⟩

lemma dg_le_card (G : SimpleGraph ℕ) (W : Finset ℕ) (v : ℕ) : dg G W v ≤ W.card :=
  Finset.card_filter_le _ _

lemma dg_mono_set (G : SimpleGraph ℕ) {W W' : Finset ℕ} (h : W' ⊆ W) (v : ℕ) :
    dg G W' v ≤ dg G W v := by
  unfold dg
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma dg_mono_graph {G G' : SimpleGraph ℕ} (h : G ≤ G') (W : Finset ℕ) (v : ℕ) :
    dg G W v ≤ dg G' W v := by
  unfold dg
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

lemma ep_le_sq (G : SimpleGraph ℕ) (W : Finset ℕ) : ep G W ≤ W.card * W.card := by
  unfold ep
  calc _ ≤ (W ×ˢ W).card := Finset.card_filter_le _ _
    _ = _ := Finset.card_product _ _

lemma cr_symm (G : SimpleGraph ℕ) (W₁ W₂ : Finset ℕ) : cr G W₁ W₂ = cr G W₂ W₁ := by
  unfold cr
  apply Finset.card_bij (fun q _ => (q.2, q.1))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩

lemma cr_eq_sum (G : SimpleGraph ℕ) (W₁ W₂ : Finset ℕ) : cr G W₁ W₂ = ∑ v ∈ W₁, dg G W₂ v := by
  unfold cr dg
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]

/-- Splitting the vertex set into two disjoint parts. -/
lemma ep_union (G : SimpleGraph ℕ) {W₁ W₂ : Finset ℕ} (h : Disjoint W₁ W₂) :
    ep G (W₁ ∪ W₂) = ep G W₁ + ep G W₂ + 2 * cr G W₁ W₂ := by
  have key : ∀ v, dg G (W₁ ∪ W₂) v = dg G W₁ v + dg G W₂ v := by
    intro v
    unfold dg
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter h
  rw [ep_eq_sum, Finset.sum_union h]
  simp only [key, Finset.sum_add_distrib]
  have h1 := cr_eq_sum G W₁ W₂
  have h2 := cr_eq_sum G W₂ W₁
  rw [cr_symm G W₂ W₁] at h2
  rw [ep_eq_sum G W₁, ep_eq_sum G W₂]
  omega

lemma ep_ind (G : SimpleGraph ℕ) (V W : Finset ℕ) : ep (ind G V) W = ep G (W ∩ V) := by
  unfold ep
  apply Finset.card_bij (fun q _ => q)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter, ind_adj] at hq ⊢
    exact ⟨⟨⟨hq.1.1, hq.2.2.1⟩, hq.1.2, hq.2.2.2⟩, hq.2.1⟩
  · intro a _ b _ h; exact h
  · intro q hq
    refine ⟨q, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter, ind_adj] at hq ⊢
    exact ⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.2, hq.1.1.2, hq.1.2.2⟩

lemma ind_le (G : SimpleGraph ℕ) (V : Finset ℕ) : ind G V ≤ G := fun _ _ h => h.1

/-! ### Local sparsity -/

lemma LS.mono {G : SimpleGraph ℕ} {a σ a' σ' : ℝ} (h : LS G a σ) (ha : a' ≤ a) (hs : σ ≤ σ') :
    LS G a' σ' := by
  intro W hW hc
  have := h W hW (le_trans hc ha)
  have : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  nlinarith

lemma LS.le {G : SimpleGraph ℕ} {a σ : ℝ} (h : LS G a σ) (W : Finset ℕ)
    (hc : (W.card : ℝ) ≤ a) : (ep G W : ℝ) ≤ 2 * (1 + σ) * W.card := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [ep]
  · have := h W hW hc
    linarith

lemma LS.subgraph {G G' : SimpleGraph ℕ} {a σ : ℝ} (h : LS G a σ) (hle : G' ≤ G) : LS G' a σ := by
  intro W hW hc
  have := h W hW hc
  have := ep_mono_graph hle W
  have : (ep G' W : ℝ) ≤ ep G W := by exact_mod_cast this
  linarith

/-! ### Linear forests -/

lemma LinForest.ep_le {G W F} (h : LinForest G W F) : ep F W ≤ 2 * W.card := by
  rw [ep_eq_sum]
  calc ∑ v ∈ W, dg F W v ≤ ∑ _v ∈ W, 2 := Finset.sum_le_sum (fun v _ => h.deg v)
    _ = 2 * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma LinForest.mono_graph {G G' W F} (h : LinForest G W F) (hle : G ≤ G') : LinForest G' W F :=
  ⟨le_trans h.le hle, h.inW, h.deg, h.forest⟩

lemma PP.mono {G : SimpleGraph ℕ} {τ C τ' C' : ℝ} (h : PP G τ C) (ht : τ ≤ τ') (hC : C ≤ C') :
    PP G τ' C' := by
  intro W F hF
  have h1 := h W F hF
  have h2 : (ep F W : ℝ) ≤ 2 * W.card := by exact_mod_cast hF.ep_le
  have h3 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have : C * (2 * W.card - ep F W) ≤ C' * (2 * W.card - ep F W) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

lemma PP.subgraph {G G' : SimpleGraph ℕ} {τ C : ℝ} (h : PP G τ C) (hle : G' ≤ G) : PP G' τ C := by
  intro W F hF
  have h1 := h W F (hF.mono_graph hle)
  have := ep_mono_graph hle W
  have : (ep G' W : ℝ) ≤ ep G W := by exact_mod_cast this
  linarith

/-! ### Walks -/

lemma IsWk.mono {G G' : SimpleGraph ℕ} {w n} (h : IsWk G w n) (hle : G ≤ G') : IsWk G' w n :=
  fun i hi => hle (h i hi)

lemma WalkLe.refl (G : SimpleGraph ℕ) (x n : ℕ) : WalkLe G x x n :=
  ⟨fun _ => x, 0, fun _ hi => absurd hi (Nat.not_lt_zero _), Nat.zero_le _, rfl, rfl⟩

lemma WalkLe.mono {G G' : SimpleGraph ℕ} {x y n n'} (h : WalkLe G x y n) (hle : G ≤ G')
    (hn : n ≤ n') : WalkLe G' x y n' := by
  obtain ⟨w, k, hw, hk, h0, hk'⟩ := h
  exact ⟨w, k, hw.mono hle, le_trans hk hn, h0, hk'⟩

lemma WalkLe.symm {G : SimpleGraph ℕ} {x y n} (h : WalkLe G x y n) : WalkLe G y x n := by
  obtain ⟨w, k, hw, hk, h0, hk'⟩ := h
  refine ⟨fun i => w (k - i), k, ?_, hk, by simpa using hk', by simpa using h0⟩
  intro i hi
  have := hw (k - (i + 1)) (by omega)
  have e : k - (i + 1) + 1 = k - i := by omega
  rw [e] at this
  exact this.symm

lemma WalkLe.trans {G : SimpleGraph ℕ} {x y z n m} (h1 : WalkLe G x y n) (h2 : WalkLe G y z m) :
    WalkLe G x z (n + m) := by
  obtain ⟨w, k, hw, hk, h0, hk'⟩ := h1
  obtain ⟨w', k', hw', hk2, h0', hk2'⟩ := h2
  refine ⟨fun i => if i ≤ k then w i else w' (i - k), k + k', ?_, by omega, by simp [h0], ?_⟩
  · intro i hi
    by_cases h : i + 1 ≤ k
    · have : i ≤ k := by omega
      simp only [this, h, ↓reduceIte]
      exact hw i (by omega)
    · by_cases h' : i = k
      · subst h'
        simp only [le_refl, ↓reduceIte, h, ↓reduceIte]
        have := hw' 0 (by omega)
        rw [h0', ← hk'] at this
        simpa [Nat.add_sub_cancel_left] using this
      · have : ¬ i ≤ k := by omega
        simp only [this, h, ↓reduceIte]
        have := hw' (i - k) (by omega)
        have e : i - k + 1 = i + 1 - k := by omega
        rw [e] at this
        exact this
  · by_cases hk0 : k' = 0
    · subst hk0
      simp only [add_zero, le_refl, ↓reduceIte]
      rw [hk', ← hk2', h0']
    · have : ¬ k + k' ≤ k := by omega
      simp only [this, ↓reduceIte, Nat.add_sub_cancel_left]
      exact hk2'

lemma WalkLe.of_adj {G : SimpleGraph ℕ} {x y n} (h : G.Adj x y) (hn : 1 ≤ n) : WalkLe G x y n := by
  refine ⟨fun i => if i = 0 then x else y, 1, ?_, hn, by simp, by simp⟩
  intro i hi
  have : i = 0 := by omega
  subst this
  simpa using h

lemma Sep.mono {G G' : SimpleGraph ℕ} {S S' : Finset ℕ} {K K' : ℕ} (h : Sep G S K) (hG : G' ≤ G)
    (hS : S' ⊆ S) (hK : K' ≤ K) : Sep G' S' K' := by
  intro x hx y hy hxy hw
  exact h x (hS hx) y (hS hy) hxy (hw.mono hG hK)

/-! ### Balls -/

lemma mem_ball_self (G : SimpleGraph ℕ) (V : Finset ℕ) (x n : ℕ) : x ∈ ball G V x n := by
  induction n with
  | zero => simp [ball]
  | succ n ih => simp only [ball]; exact Finset.mem_union_left _ ih

lemma ball_mono (G : SimpleGraph ℕ) (V : Finset ℕ) (x : ℕ) {n m : ℕ} (h : n ≤ m) :
    ball G V x n ⊆ ball G V x m := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (by simp only [ball]; exact Finset.subset_union_left)

lemma walkLe_of_mem_ball {G : SimpleGraph ℕ} {V : Finset ℕ} {x : ℕ} :
    ∀ {n v}, v ∈ ball G V x n → WalkLe G x v n := by
  intro n
  induction n with
  | zero => intro v hv; simp [ball] at hv; subst hv; exact WalkLe.refl G _ _
  | succ n ih =>
    intro v hv
    simp only [ball, Finset.mem_union, Finset.mem_biUnion, nb, Finset.mem_filter] at hv
    rcases hv with hv | ⟨u, hu, _, hadj⟩
    · exact (ih hv).mono le_rfl (Nat.le_succ n)
    · exact (ih hu).trans (WalkLe.of_adj hadj le_rfl)

lemma ball_subset (G : SimpleGraph ℕ) (V : Finset ℕ) {x : ℕ} (hx : x ∈ V) (n : ℕ) :
    ball G V x n ⊆ V := by
  induction n with
  | zero => simpa [ball] using hx
  | succ n ih =>
    simp only [ball]
    intro v hv
    simp only [Finset.mem_union, Finset.mem_biUnion, nb, Finset.mem_filter] at hv
    rcases hv with hv | ⟨u, _, hv, _⟩
    · exact ih hv
    · exact hv

lemma card_ball_le (G : SimpleGraph ℕ) (V : Finset ℕ) (x : ℕ) (D : ℕ)
    (hD : ∀ v, (nb G V v).card ≤ D) (n : ℕ) : (ball G V x n).card ≤ (D + 1) ^ n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    simp only [ball]
    calc _ ≤ (ball G V x n).card + ((ball G V x n).biUnion (nb G V)).card :=
          Finset.card_union_le _ _
      _ ≤ (ball G V x n).card + (ball G V x n).card * D := by
          gcongr
          calc _ ≤ ∑ u ∈ ball G V x n, (nb G V u).card := Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ ball G V x n, D := Finset.sum_le_sum (fun u _ => hD u)
            _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      _ = (ball G V x n).card * (D + 1) := by ring
      _ ≤ (D + 1) ^ n * (D + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- If all edges of `G` at vertices of `V` stay in `V`, walks from `x ∈ V` land in the ball. -/
lemma mem_ball_of_walkLe {G : SimpleGraph ℕ} {V : Finset ℕ} {x : ℕ} (hx : x ∈ V)
    (hV : ∀ u v, G.Adj u v → u ∈ V → v ∈ V) :
    ∀ {n v}, WalkLe G x v n → v ∈ ball G V x n := by
  intro n v hw
  obtain ⟨w, k, hw, hk, h0, hk'⟩ := hw
  have key : ∀ i ≤ k, w i ∈ ball G V x i := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact mem_ball_self _ _ _ _
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hadj := hw i (by omega)
      have hin : w i ∈ V := ball_subset G V hx i hprev
      simp only [ball, Finset.mem_union, Finset.mem_biUnion, nb, Finset.mem_filter]
      exact Or.inr ⟨w i, hprev, hV _ _ hadj hin, hadj⟩
  rw [← hk']
  exact ball_mono G V x hk (key k le_rfl)

end

end LinearChordFraction
