import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Chain
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Push

/-!
# Path packs, packing numbers and truncated costs

Working definitions for `BergeStrongDirectedCographs`. A *pack* of the subdigraph of `G` induced
on a finite vertex set `S` is a list of directed paths (lists of vertices) whose concatenation has
no repeated vertex. Empty lists are allowed as padding: they cover nothing and cost nothing.
`lam G S t` is the largest number of vertices covered by at most `t` disjoint paths, and
`cost k L` is the truncated cost of a pack.
-/

set_option linter.unusedSectionVars false

namespace BergeStrongDirectedCographs

variable {V : Type*} [DecidableEq V]

/-- A list of pairwise disjoint directed simple paths of `G[S]`; empty lists are padding. -/
structure IsPack (G : Digraph V) (S : Finset V) (L : List (List V)) : Prop where
  nodup : L.flatten.Nodup
  sub : ∀ v ∈ L.flatten, v ∈ S
  chain : ∀ p ∈ L, p.IsChain G.Adj

/-- A pack that covers every vertex of `S`, that is, a path partition of `G[S]`. -/
structure IsFull (G : Digraph V) (S : Finset V) (L : List (List V)) : Prop extends
    IsPack G S L where
  cover : ∀ v ∈ S, v ∈ L.flatten

/-- The cost of a family of paths, each path counted with its order truncated at `k`. -/
def cost (k : ℕ) (L : List (List V)) : ℕ := (L.map fun p => min k p.length).sum

/-- `L` is a path partition of `G[S]` of minimum cost at parameter `k`. -/
def IsOpt (G : Digraph V) (S : Finset V) (k : ℕ) (L : List (List V)) : Prop :=
  IsFull G S L ∧ ∀ M, IsFull G S M → cost k L ≤ cost k M

/-- The maximum number of vertices of `S` covered by at most `t` disjoint directed paths. -/
noncomputable def lam (G : Digraph V) (S : Finset V) (t : ℕ) : ℕ :=
  sSup {n | ∃ L, IsPack G S L ∧ L.length ≤ t ∧ L.flatten.length = n}

/-- `L` is a maximum `t`-pack of `G[S]`. -/
structure IsMaxPack (G : Digraph V) (S : Finset V) (t : ℕ) (L : List (List V)) : Prop extends
    IsPack G S L where
  length_le : L.length ≤ t
  eq_lam : L.flatten.length = lam G S t

variable {G : Digraph V} {S T : Finset V} {L M : List (List V)} {k t : ℕ}

/-! ### Basic operations on packs -/

lemma IsPack.card_eq (h : IsPack G S L) : L.flatten.toFinset.card = L.flatten.length :=
  List.toFinset_card_of_nodup h.nodup

lemma IsPack.le_card (h : IsPack G S L) : L.flatten.length ≤ S.card := by
  rw [← h.card_eq]
  exact Finset.card_le_card fun v hv => h.sub v (List.mem_toFinset.1 hv)

lemma IsFull.card_eq (h : IsFull G S L) : L.flatten.length = S.card := by
  rw [← h.toIsPack.card_eq]
  congr 1
  ext v
  exact ⟨fun hv => h.sub v (List.mem_toFinset.1 hv), fun hv => List.mem_toFinset.2 (h.cover v hv)⟩

lemma isPack_nil : IsPack G S [] := ⟨by simp, by simp, by simp⟩

lemma IsPack.mono (h : IsPack G S L) (hST : S ⊆ T) : IsPack G T L :=
  ⟨h.nodup, fun v hv => hST (h.sub v hv), h.chain⟩

lemma IsPack.perm (h : IsPack G S L) (hp : L.Perm M) : IsPack G S M :=
  ⟨hp.flatten.nodup_iff.1 h.nodup, fun v hv => h.sub v (hp.flatten.mem_iff.2 hv),
    fun p hM => h.chain p (hp.mem_iff.2 hM)⟩

lemma IsFull.perm (h : IsFull G S L) (hp : L.Perm M) : IsFull G S M :=
  ⟨h.toIsPack.perm hp, fun v hv => hp.flatten.mem_iff.1 (h.cover v hv)⟩

lemma IsPack.sublist (h : IsPack G S L) (hp : M.Sublist L) : IsPack G S M :=
  ⟨h.nodup.sublist hp.flatten, fun v hv => h.sub v (hp.flatten.subset hv),
    fun p hM => h.chain p (hp.subset hM)⟩

lemma IsPack.append (hL : IsPack G S L) (hM : IsPack G S M)
    (hd : ∀ v ∈ L.flatten, v ∉ M.flatten) : IsPack G S (L ++ M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.flatten_append, List.nodup_append]
    exact ⟨hL.nodup, hM.nodup, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩
  · intro v hv
    rw [List.flatten_append, List.mem_append] at hv
    exact hv.elim (hL.sub v) (hM.sub v)
  · intro p hp
    rw [List.mem_append] at hp
    exact hp.elim (hL.chain p) (hM.chain p)

/-- The one-vertex paths on the members of a list. -/
def singles (l : List V) : List (List V) := l.map fun v => [v]

@[simp] lemma flatten_singles (l : List V) : (singles l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [singles] using ih

lemma isPack_singles {l : List V} (hn : l.Nodup) (hl : ∀ v ∈ l, v ∈ S) :
    IsPack G S (singles l) := by
  refine ⟨by simpa, by simpa, ?_⟩
  intro p hp
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp
  simp

/-! ### Costs -/

lemma cost_append : cost k (L ++ M) = cost k L + cost k M := by simp [cost]

lemma cost_perm (h : L.Perm M) : cost k L = cost k M := (h.map _).sum_eq

lemma cost_le_mul : cost k L ≤ k * L.length := by
  induction L with
  | nil => simp [cost]
  | cons p L ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.mul_succ]
    omega

lemma cost_le_cov : cost k L ≤ L.flatten.length := by
  induction L with
  | nil => simp [cost]
  | cons p L ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append] at *
    omega

lemma cost_eq_mul (h : ∀ p ∈ L, k ≤ p.length) : cost k L = k * L.length := by
  induction L with
  | nil => simp [cost]
  | cons p L ih =>
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.mul_succ]
    omega

lemma cost_eq_cov (h : ∀ p ∈ L, p.length ≤ k) : cost k L = L.flatten.length := by
  induction L with
  | nil => simp [cost]
  | cons p L ih =>
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    simp only [cost, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append] at *
    omega

/-! ### The packing numbers -/

lemma bddAbove_cov (G : Digraph V) (S : Finset V) (t : ℕ) :
    BddAbove {n | ∃ L, IsPack G S L ∧ L.length ≤ t ∧ L.flatten.length = n} :=
  ⟨S.card, by rintro n ⟨L, hL, -, rfl⟩; exact hL.le_card⟩

lemma IsPack.le_lam (h : IsPack G S L) (ht : L.length ≤ t) : L.flatten.length ≤ lam G S t :=
  le_csSup (bddAbove_cov G S t) ⟨L, h, ht, rfl⟩

lemma exists_isMaxPack (G : Digraph V) (S : Finset V) (t : ℕ) : ∃ L, IsMaxPack G S t L := by
  obtain ⟨L, h1, h2, h3⟩ := Nat.sSup_mem
    (s := {n | ∃ L, IsPack G S L ∧ L.length ≤ t ∧ L.flatten.length = n})
    ⟨0, [], isPack_nil, by simp, by simp⟩ (bddAbove_cov G S t)
  exact ⟨L, h1, h2, h3⟩

lemma lam_le_card : lam G S t ≤ S.card := by
  obtain ⟨L, hL⟩ := exists_isMaxPack G S t
  exact hL.eq_lam ▸ hL.toIsPack.le_card

@[simp] lemma lam_zero : lam G S 0 = 0 := by
  obtain ⟨L, hL⟩ := exists_isMaxPack G S 0
  have h := List.length_eq_zero_iff.1 (Nat.le_zero.1 hL.length_le)
  rw [← hL.eq_lam, h]
  rfl

lemma lam_mono {s t : ℕ} (h : s ≤ t) : lam G S s ≤ lam G S t := by
  obtain ⟨L, hL⟩ := exists_isMaxPack G S s
  exact hL.eq_lam ▸ hL.toIsPack.le_lam (hL.length_le.trans h)

/-- Replacing an unfinished pack by one with a further singleton. -/
lemma lam_succ_of_lt (h : lam G S t < S.card) : lam G S t + 1 ≤ lam G S (t + 1) := by
  obtain ⟨L, hL⟩ := exists_isMaxPack G S t
  have hc : L.flatten.toFinset.card < S.card := by
    rw [hL.toIsPack.card_eq, hL.eq_lam]; exact h
  obtain ⟨v, hv, hvL⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  rw [List.mem_toFinset] at hvL
  have hp := (isPack_singles (G := G) (S := S) (l := [v]) (by simp) (by simpa)).append
    hL.toIsPack (by simpa using hvL)
  have := hp.le_lam (t := t + 1) (by simpa [singles] using hL.length_le)
  simp only [List.flatten_append, flatten_singles, List.length_append, List.length_singleton,
    hL.eq_lam] at this
  omega

lemma min_le_lam : min t S.card ≤ lam G S t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : lam G S t < S.card
    · have := lam_succ_of_lt h
      omega
    · have := lam_mono (G := G) (S := S) (Nat.le_add_right t 1)
      omega

/-- Every path of a maximum pack covers at least the last packing gain. -/
lemma IsMaxPack.gain_le (h : IsMaxPack G S (t + 1) L) {p : List V} (hp : p ∈ L) :
    lam G S (t + 1) ≤ lam G S t + p.length := by
  have hperm := List.perm_cons_erase hp
  have h1 := (h.toIsPack.sublist (List.erase_sublist (a := p))).le_lam (t := t) (by
    have := h.length_le
    have := List.length_erase_of_mem hp
    omega)
  have h2 := hperm.flatten.length_eq
  rw [h.eq_lam, List.flatten_cons, List.length_append] at h2
  omega

/-! ### The cost transform -/

/-- Fill up a pack with one-vertex paths. -/
noncomputable def fill (S : Finset V) (L : List (List V)) : List (List V) :=
  L ++ singles (S.toList.filter fun v => v ∉ L.flatten)

lemma IsPack.fill (h : IsPack G S L) : IsFull G S (fill S L) := by
  refine ⟨h.append (isPack_singles (S.nodup_toList.filter _) ?_) ?_, ?_⟩
  · intro v hv
    exact Finset.mem_toList.1 (List.mem_filter.1 hv).1
  · intro v hv hv'
    rw [flatten_singles, List.mem_filter] at hv'
    simpa [hv] using hv'.2
  · intro v hv
    rw [BergeStrongDirectedCographs.fill, List.flatten_append, List.mem_append, flatten_singles,
      List.mem_filter]
    by_cases hL : v ∈ L.flatten
    · exact Or.inl hL
    · exact Or.inr ⟨Finset.mem_toList.2 hv, by simpa using hL⟩

lemma IsPack.cost_fill (h : IsPack G S L) :
    cost k (BergeStrongDirectedCographs.fill S L) + L.flatten.length ≤ cost k L + S.card := by
  have h1 := h.fill.card_eq
  have h2 := cost_le_cov (k := k) (L := singles (S.toList.filter fun v => v ∉ L.flatten))
  rw [BergeStrongDirectedCographs.fill, List.flatten_append, List.length_append] at h1
  rw [BergeStrongDirectedCographs.fill, cost_append]
  omega

/-- The upper half of the transform: an optimal partition costs at most `kt + |S| - λ_t`. -/
lemma IsOpt.cost_le (h : IsOpt G S k L) (t : ℕ) :
    cost k L + lam G S t ≤ k * t + S.card := by
  obtain ⟨M, hM⟩ := exists_isMaxPack G S t
  have h1 := h.2 _ hM.toIsPack.fill
  have h2 := hM.toIsPack.cost_fill (k := k)
  have h3 := cost_le_mul (k := k) (L := M)
  have h4 := Nat.mul_le_mul_left k hM.length_le
  rw [hM.eq_lam] at h2
  omega

/-- The paths of order greater than `k`. -/
def long (k : ℕ) (L : List (List V)) : List (List V) := L.filter fun p => k < p.length

/-- The paths of order at most `k`. -/
def short (k : ℕ) (L : List (List V)) : List (List V) := L.filter fun p => !decide (k < p.length)

lemma long_short_perm : (long k L ++ short k L).Perm L := List.filter_append_perm _ L

lemma mem_long {p : List V} : p ∈ long k L ↔ p ∈ L ∧ k < p.length := by simp [long]

lemma mem_short {p : List V} : p ∈ short k L ↔ p ∈ L ∧ p.length ≤ k := by simp [short]

lemma cost_eq_long_short : cost k L = k * (long k L).length + (short k L).flatten.length := by
  rw [← cost_perm long_short_perm, cost_append, cost_eq_mul fun p hp => (mem_long.1 hp).2.le,
    cost_eq_cov fun p hp => (mem_short.1 hp).2]

lemma IsFull.long_add_short (h : IsFull G S L) :
    (long k L).flatten.length + (short k L).flatten.length = S.card := by
  rw [← h.card_eq, ← (long_short_perm (k := k) (L := L)).flatten.length_eq, List.flatten_append,
    List.length_append]

/-- The lower half of the transform, at the number of long paths. -/
lemma IsFull.le_cost (h : IsFull G S L) :
    k * (long k L).length + S.card ≤ cost k L + lam G S (long k L).length := by
  have h1 := h.long_add_short (k := k)
  have h2 := (h.toIsPack.sublist (List.filter_sublist (l := L)
    (p := fun p => k < p.length))).le_lam le_rfl
  rw [cost_eq_long_short]
  change (long k L).flatten.length ≤ lam G S (long k L).length at h2
  omega

/-- `t` minimizes `kt - λ_t`. -/
def IsBudget (G : Digraph V) (S : Finset V) (k t : ℕ) : Prop :=
  ∀ u, k * t + lam G S u ≤ k * u + lam G S t

lemma IsBudget.le_cost (ht : IsBudget G S k t) (h : IsFull G S L) :
    k * t + S.card ≤ cost k L + lam G S t := by
  have := ht (long k L).length
  have := h.le_cost (k := k)
  omega

lemma exists_isOpt (G : Digraph V) (S : Finset V) (k : ℕ) : ∃ L, IsOpt G S k L := by
  classical
  have hex : ∃ n, ∃ L, IsFull G S L ∧ cost k L = n := ⟨_, _, (isPack_nil (G := G)).fill, rfl⟩
  obtain ⟨L, hL, hc⟩ := Nat.find_spec hex
  exact ⟨L, hL, fun M hM => hc ▸ Nat.find_min' hex ⟨M, hM, rfl⟩⟩

/-- In an optimal partition the paths of order greater than `k` form a maximum pack, and their
number minimizes `kt - λ_t`. -/
lemma IsOpt.long (h : IsOpt G S k L) :
    IsMaxPack G S (long k L).length (long k L) ∧ IsBudget G S k (long k L).length := by
  have hp : IsPack G S (BergeStrongDirectedCographs.long k L) :=
    h.1.toIsPack.sublist List.filter_sublist
  have h1 := h.1.long_add_short (k := k)
  have h2 := h.cost_le (BergeStrongDirectedCographs.long k L).length
  have h3 := hp.le_lam le_rfl
  have h4 := cost_eq_long_short (k := k) (L := L)
  have h5 : (BergeStrongDirectedCographs.long k L).flatten.length =
    lam G S (BergeStrongDirectedCographs.long k L).length := by omega
  refine ⟨⟨hp, le_rfl, h5⟩, fun u => ?_⟩
  have := h.cost_le u
  omega

/-- The cost transform `π_k = min_t (kt + n - λ_t)`, valid for every digraph. -/
theorem cost_transform (h : IsOpt G S k L) :
    (∀ t, cost k L + lam G S t ≤ k * t + S.card) ∧
      ∃ t, cost k L + lam G S t = k * t + S.card :=
  ⟨h.cost_le, (BergeStrongDirectedCographs.long k L).length,
    le_antisymm (h.cost_le _) h.1.le_cost⟩

/-! ### Concave sequences -/

/-- A sequence of natural numbers whose successive gains do not increase. -/
def Concave (f : ℕ → ℕ) : Prop := ∀ t, f t + f (t + 2) ≤ f (t + 1) + f (t + 1)

lemma Concave.exch {f : ℕ → ℕ} (hf : Concave f) {s t : ℕ} (h : s ≤ t) :
    f s + f (t + 1) ≤ f (s + 1) + f t := by
  induction t, h using Nat.le_induction with
  | base => omega
  | succ t _ ih =>
    have h1 : f t + f (t + 1 + 1) ≤ f (t + 1) + f (t + 1) := hf t
    omega

/-- A local minimizer of `kt - f t` is a global one. -/
lemma Concave.budget {f : ℕ → ℕ} (hf : Concave f) {k t : ℕ} (h1 : f (t + 1) ≤ f t + k)
    (h2 : ∀ s, s + 1 = t → f s + k ≤ f t) (u : ℕ) : k * t + f u ≤ k * u + f t := by
  rcases le_total t u with h | h
  · induction u, h using Nat.le_induction with
    | base => omega
    | succ u hu ih => have := hf.exch hu; rw [Nat.mul_succ]; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    clear h h1
    induction d generalizing u with
    | zero => simp
    | succ d ih =>
      have h3 := ih (u + 1) (by
        intro s hs
        have := h2 s (by omega)
        rwa [show u + 1 + d = u + (d + 1) by omega])
      have h4 := h2 (u + d) (by omega)
      have h5 := hf.exch (Nat.le_add_right u d)
      have e1 : u + 1 + d = u + (d + 1) := by omega
      rw [e1, Nat.mul_succ] at h3
      have e2 : u + d + 1 = u + (d + 1) := by omega
      rw [e2] at h5
      omega

end BergeStrongDirectedCographs
