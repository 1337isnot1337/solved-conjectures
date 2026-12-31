/-
Conditional occupancy of maximal independent sets along induced paths, after
`results/frankl-conditional-path-occupancy/PROOF.md`.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Powerset

namespace PathOccupancy

open Finset SimpleGraph

/-- The three newest bits are allowed: no two adjacent ones and no three adjacent zeros. -/
def okHead : List Bool → Bool
  | a :: b :: c :: _ => !(a && b) && (a || b || c)
  | a :: b :: [] => !(a && b)
  | _ => true

/-- Every window of the word is allowed. -/
def Ok : List Bool → Bool
  | [] => true
  | a :: l => okHead (a :: l) && Ok l

/-- The allowed words of length `n`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun l => [true :: l, false :: l].filter okHead

theorem mem_words {l : List Bool} (h : Ok l = true) : l ∈ words l.length := by
  induction l with
  | nil => simp [words]
  | cons a l ih =>
    simp only [Ok, Bool.and_eq_true] at h
    refine List.mem_flatMap.2 ⟨l, ih h.2, List.mem_filter.2 ⟨?_, h.1⟩⟩
    cases a <;> simp

theorem of_mem_words {n : ℕ} {l : List Bool} (h : l ∈ words n) : l.length = n ∧ Ok l = true := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = [] := by simpa [words] using h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, hl⟩ := List.mem_flatMap.1 h
    obtain ⟨hl, ok⟩ := List.mem_filter.1 hl
    have := ih ht
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨by simp [this.1], by simp [Ok, ok, this.2]⟩
    · obtain rfl := List.mem_singleton.1 hl
      exact ⟨by simp [this.1], by simp [Ok, ok, this.2]⟩

/-- `Ok` says exactly that all adjacent pairs and triples are allowed. -/
theorem ok_iff (l : List Bool) : Ok l = true ↔
    (∀ i, i + 1 < l.length → ¬(l.getD i false = true ∧ l.getD (i + 1) false = true)) ∧
      ∀ i, i + 2 < l.length →
        l.getD i false = true ∨ l.getD (i + 1) false = true ∨ l.getD (i + 2) false = true := by
  induction l with
  | nil => simp [Ok]
  | cons a l ih =>
    rw [Ok, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨head, pairs, triples⟩
      constructor
      · intro i hi
        simp only [List.length_cons] at hi
        rcases i with _ | i
        · clear pairs triples
          match l, head, hi with
          | [], _, hi => simp at hi
          | [b], head, _ => revert head; cases a <;> cases b <;> simp [okHead]
          | b :: c :: _, head, _ => revert head; cases a <;> cases b <;> simp [okHead]
        · simp only [List.getD_cons_succ]
          exact pairs i (by omega)
      · intro i hi
        simp only [List.length_cons] at hi
        rcases i with _ | i
        · clear pairs triples
          match l, head, hi with
          | [], _, hi => simp at hi
          | [_], _, hi => simp at hi
          | b :: c :: _, head, _ =>
            revert head; cases a <;> cases b <;> cases c <;> simp [okHead]
        · simp only [List.getD_cons_succ]
          exact triples i (by omega)
    · rintro ⟨pairs, triples⟩
      refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
      · match l, pairs, triples with
        | [], _, _ => rfl
        | [b], pairs, _ =>
          have h := pairs 0 (by simp)
          revert h; cases a <;> cases b <;> simp [okHead]
        | b :: c :: _, pairs, triples =>
          have h := pairs 0 (by simp)
          have k := triples 0 (by simp)
          revert h k; cases a <;> cases b <;> cases c <;> simp [okHead]
      · have := pairs (i + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.getD_cons_succ] using this
      · have := triples (i + 1) (by simp only [List.length_cons]; omega)
        simpa only [List.getD_cons_succ] using this

/-- What an outside trace imposes on the two ends of a path with `n` vertices:
`x`, `y` say that an end is dominated from outside, `a`, `b` that it is needed by an outside
vertex, and `c` that one of the two is needed. -/
def Ends (n : ℕ) (x y a b c : Bool) (l : List Bool) : Prop :=
  (l.getD 0 false = true → x = false) ∧
  (l.getD 0 false = true ∨ l.getD 1 false = true ∨ x = true) ∧
  (l.getD (n - 1) false = true → y = false) ∧
  (l.getD (n - 1) false = true ∨ l.getD (n - 2) false = true ∨ y = true) ∧
  (a = true → l.getD 0 false = true) ∧
  (b = true → l.getD (n - 1) false = true) ∧
  (c = true → l.getD 0 false = true ∨ l.getD (n - 1) false = true)

instance (n x y a b c l) : Decidable (Ends n x y a b c l) := by unfold Ends; infer_instance

/-- The completions of a trace, as words. -/
def completions (n : ℕ) (x y a b c : Bool) : Finset (List Bool) :=
  (words n).toFinset.filter (Ends n x y a b c)

set_option maxRecDepth 100000 in
/-- The finite certificate for eleven vertices: positions `3` and `4` are at most half full. -/
theorem certificate_eleven : ∀ x y a b c : Bool, ∀ k ∈ [3, 4],
    2 * #((completions 11 x y a b c).filter fun l => l.getD k false = true) ≤
      #(completions 11 x y a b c) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The finite certificate for sixteen vertices: positions `8` and `9` have share at most
`16/37`. -/
theorem certificate_sixteen : ∀ x y a b : Bool, ∀ k ∈ [8, 9],
    37 * #((completions 16 x y a b false).filter fun l => l.getD k false = true) ≤
      16 * #(completions 16 x y a b false) := by
  decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A maximal independent set. -/
def MaxInd (S : Finset V) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) ∧ ∀ u, u ∉ S → ∃ v ∈ S, G.Adj u v

instance : DecidablePred (MaxInd G) := fun _ => by unfold MaxInd; infer_instance

/-- An induced path `p 0, …, p (n - 1)` whose internal vertices have no other neighbours.
The values of `p` from `n` onwards are ignored. -/
structure Corridor (n : ℕ) (p : ℕ → V) : Prop where
  inj : ∀ i < n, ∀ j < n, p i = p j → i = j
  path : ∀ i, i + 1 < n → G.Adj (p i) (p (i + 1))
  internal : ∀ i, 0 < i → i + 1 < n → ∀ u, G.Adj (p i) u → u = p (i - 1) ∨ u = p (i + 1)
  ends : ¬G.Adj (p 0) (p (n - 1))

/-- The vertices of the path. -/
def verts (n : ℕ) (p : ℕ → V) : Finset V := (range n).image p

/-- The maximal independent sets with trace `T` outside the path. -/
def fiber (n : ℕ) (p : ℕ → V) (T : Finset V) : Finset (Finset V) :=
  univ.filter fun S => MaxInd G S ∧ S \ verts n p = T

variable {G}

/-- The counts in a fibre are counts of words. -/
theorem card_fiber {n : ℕ} {p : ℕ → V} (hp : Corridor G n p) (n3 : 3 ≤ n) (T : Finset V)
    (ne : (fiber G n p T).Nonempty) :
    ∃ x y a b c : Bool, (c = true → ∃ u, u ∉ verts n p ∧ G.Adj u (p 0) ∧ G.Adj u (p (n - 1))) ∧
      #(fiber G n p T) = #(completions n x y a b c) ∧
      ∀ k < n, #((fiber G n p T).filter fun S => p k ∈ S) =
        #((completions n x y a b c).filter fun l => l.getD k false = true) := by
  classical
  obtain ⟨S₀, h₀⟩ := ne
  simp only [fiber, mem_filter, mem_univ, true_and] at h₀
  obtain ⟨max₀, trace₀⟩ := h₀
  have memV : ∀ i < n, p i ∈ verts n p := fun i hi => mem_image_of_mem _ (mem_range.2 hi)
  have offT : ∀ u ∈ T, u ∉ verts n p := fun u hu => by
    rw [← trace₀] at hu; exact (mem_sdiff.1 hu).2
  have indT : ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v := fun u hu v hv => by
    rw [← trace₀] at hu hv
    exact max₀.1 _ (mem_sdiff.1 hu).1 _ (mem_sdiff.1 hv).1
  -- an internal vertex has no neighbour outside the path
  have inner : ∀ u, u ∉ verts n p → ∀ i < n, G.Adj (p i) u → i = 0 ∨ i = n - 1 := by
    intro u hu i hi h
    by_contra c
    rcases hp.internal i (by omega) (by omega) u h with rfl | rfl
    · exact hu (memV _ (by omega))
    · exact hu (memV _ (by omega))
  -- outside vertices which the trace does not dominate
  let Need : V → Prop := fun u => u ∉ verts n p ∧ u ∉ T ∧ ∀ v ∈ T, ¬G.Adj u v
  let x : Bool := decide (∃ v ∈ T, G.Adj (p 0) v)
  let y : Bool := decide (∃ v ∈ T, G.Adj (p (n - 1)) v)
  let a : Bool := decide (∃ u, Need u ∧ G.Adj u (p 0) ∧ ¬G.Adj u (p (n - 1)))
  let b : Bool := decide (∃ u, Need u ∧ G.Adj u (p (n - 1)) ∧ ¬G.Adj u (p 0))
  let c : Bool := decide (∃ u, Need u ∧ G.Adj u (p 0) ∧ G.Adj u (p (n - 1)))
  let word : Finset V → List Bool := fun S => (List.range n).map fun i => decide (p i ∈ S)
  have length : ∀ S, (word S).length = n := fun S => by simp [word]
  have get : ∀ S i, i < n → ((word S).getD i false = true ↔ p i ∈ S) := by
    intro S i hi
    simp [word, List.getD_eq_getElem?_getD, hi]
  let build : List Bool → Finset V := fun l =>
    T ∪ ((range n).filter fun i => l.getD i false = true).image p
  have buildPath : ∀ l i, i < n → (p i ∈ build l ↔ l.getD i false = true) := by
    intro l i hi
    simp only [build, mem_union, mem_image, mem_filter, mem_range]
    constructor
    · rintro (h | ⟨j, ⟨hj, h⟩, e⟩)
      · exact (offT _ h (memV i hi)).elim
      · rwa [← hp.inj j hj i hi e]
    · exact fun h => Or.inr ⟨i, ⟨hi, h⟩, rfl⟩
  have buildOff : ∀ l u, u ∉ verts n p → (u ∈ build l ↔ u ∈ T) := by
    intro l u hu
    simp only [build, mem_union, mem_image, mem_filter, mem_range]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨j, ⟨hj, -⟩, rfl⟩)
    · exact h
    · exact (hu (memV j hj)).elim
  have trace : ∀ S, S \ verts n p = T → ∀ u, u ∉ verts n p → (u ∈ S ↔ u ∈ T) := by
    intro S h u hu
    rw [← h, mem_sdiff]
    exact ⟨fun c => ⟨c, hu⟩, And.left⟩
  -- the word of a maximal independent set with this trace is a completion
  have forward : ∀ S, MaxInd G S → S \ verts n p = T →
      word S ∈ completions n x y a b c ∧ build (word S) = S := by
    intro S max tr
    have sub : ∀ v ∈ T, v ∈ S := fun v hv => by
      rw [← tr] at hv; exact (mem_sdiff.1 hv).1
    refine ⟨?_, ?_⟩
    · refine mem_filter.2 ⟨List.mem_toFinset.2 ?_, ?_⟩
      · have ok : Ok (word S) = true := by
          rw [ok_iff, length]
          refine ⟨fun i hi h => ?_, fun i hi => ?_⟩
          · rw [get S i (by omega), get S (i + 1) hi] at h
            exact max.1 _ h.1 _ h.2 (hp.path i hi)
          · rw [get S i (by omega), get S (i + 1) (by omega), get S (i + 2) hi]
            by_cases h : p (i + 1) ∈ S
            · exact Or.inr (Or.inl h)
            obtain ⟨v, hv, adj⟩ := max.2 _ h
            rcases hp.internal (i + 1) (by omega) (by omega) v adj with rfl | rfl
            · exact Or.inl (by simpa using hv)
            · exact Or.inr (Or.inr hv)
        have := mem_words ok
        rwa [length] at this
      · have dom : ∀ i < n, ∀ j < n, G.Adj (p i) (p j) → (∀ v, G.Adj (p i) v →
            v = p j ∨ v ∉ verts n p) →
            p i ∈ S ∨ p j ∈ S ∨ ∃ v ∈ T, G.Adj (p i) v := by
          intro i hi j hj _ only
          by_cases h : p i ∈ S
          · exact Or.inl h
          obtain ⟨v, hv, adj⟩ := max.2 _ h
          rcases only v adj with rfl | off
          · exact Or.inr (Or.inl hv)
          · exact Or.inr (Or.inr ⟨v, (trace S tr v off).1 hv, adj⟩)
        have only0 : ∀ v, G.Adj (p 0) v → v = p 1 ∨ v ∉ verts n p := by
          intro v adj
          by_cases h : v ∈ verts n p
          · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
            rw [mem_range] at hj
            refine Or.inl ?_
            rcases Nat.lt_or_ge j 2 with j2 | j2
            · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
              · exact (adj.ne rfl).elim
              · rfl
            rcases eq_or_ne j (n - 1) with rfl | jl
            · exact (hp.ends adj).elim
            rcases hp.internal j (by omega) (by omega) _ adj.symm with e | e
            · have := hp.inj 0 (by omega) (j - 1) (by omega) e
              omega
            · have := hp.inj 0 (by omega) (j + 1) (by omega) e
              omega
          · exact Or.inr h
        have onlyl : ∀ v, G.Adj (p (n - 1)) v → v = p (n - 2) ∨ v ∉ verts n p := by
          intro v adj
          by_cases h : v ∈ verts n p
          · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
            rw [mem_range] at hj
            refine Or.inl ?_
            rcases Nat.lt_or_ge j (n - 2) with j2 | j2
            · rcases Nat.eq_zero_or_pos j with rfl | j0
              · exact (hp.ends adj.symm).elim
              rcases hp.internal j j0 (by omega) _ adj.symm with e | e
              · have := hp.inj (n - 1) (by omega) (j - 1) (by omega) e
                omega
              · have := hp.inj (n - 1) (by omega) (j + 1) (by omega) e
                omega
            · obtain rfl | rfl : j = n - 2 ∨ j = n - 1 := by omega
              · rfl
              · exact (adj.ne rfl).elim
          · exact Or.inr h
        have d0 := dom 0 (by omega) 1 (by omega) (hp.path 0 (by omega)) only0
        have dl : p (n - 1) ∈ S ∨ p (n - 2) ∈ S ∨ ∃ v ∈ T, G.Adj (p (n - 1)) v := by
          refine dom (n - 1) (by omega) (n - 2) (by omega) ?_ onlyl
          have := hp.path (n - 2) (by omega)
          rw [show n - 2 + 1 = n - 1 by omega] at this
          exact this.symm
        have need : ∀ u, Need u → (G.Adj u (p 0) ∧ p 0 ∈ S) ∨
            (G.Adj u (p (n - 1)) ∧ p (n - 1) ∈ S) := by
          rintro u ⟨off, nT, und⟩
          obtain ⟨v, hv, adj⟩ := max.2 u fun h => nT ((trace S tr u off).1 h)
          by_cases h : v ∈ verts n p
          · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
            rw [mem_range] at hj
            rcases inner u off j hj adj.symm with rfl | rfl
            · exact Or.inl ⟨adj, hv⟩
            · exact Or.inr ⟨adj, hv⟩
          · exact (und v ((trace S tr v h).1 hv) adj).elim
        unfold Ends
        rw [get S 0 (by omega), get S 1 (by omega), get S (n - 1) (by omega),
          get S (n - 2) (by omega)]
        simp only [x, y, a, b, c, decide_eq_true_eq, decide_eq_false_iff_not]
        refine ⟨?_, d0, ?_, dl, ?_, ?_, ?_⟩
        · rintro h ⟨v, hv, adj⟩
          exact max.1 _ h _ (sub v hv) adj
        · rintro h ⟨v, hv, adj⟩
          exact max.1 _ h _ (sub v hv) adj
        · rintro ⟨u, hu, -, far⟩
          rcases need u hu with h | h
          · exact h.2
          · exact (far h.1).elim
        · rintro ⟨u, hu, -, far⟩
          rcases need u hu with h | h
          · exact (far h.1).elim
          · exact h.2
        · rintro ⟨u, hu, -, -⟩
          exact (need u hu).imp And.right And.right
    · ext u
      by_cases h : u ∈ verts n p
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
        rw [mem_range] at hi
        rw [buildPath _ _ hi, get S i hi]
      · rw [buildOff _ _ h, trace S tr u h]
  -- every completion comes from a maximal independent set
  have backward : ∀ l ∈ completions n x y a b c,
      (MaxInd G (build l) ∧ build l \ verts n p = T) ∧ word (build l) = l := by
    intro l hl
    rw [completions, mem_filter, List.mem_toFinset] at hl
    obtain ⟨hw, ends⟩ := hl
    obtain ⟨len, ok⟩ := of_mem_words hw
    rw [ok_iff, len] at ok
    obtain ⟨pairs, triples⟩ := ok
    unfold Ends at ends
    simp only [x, y, a, b, c, decide_eq_true_eq, decide_eq_false_iff_not] at ends
    obtain ⟨x0, d0, yl, dl, fa, fb, fc⟩ := ends
    have split : ∀ u ∈ build l, u ∈ T ∨ ∃ i < n, l.getD i false = true ∧ u = p i := by
      intro u hu
      rcases mem_union.1 hu with h | h
      · exact Or.inl h
      obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      rw [mem_filter, mem_range] at hi
      exact Or.inr ⟨i, hi.1, hi.2, rfl⟩
    have cross : ∀ i < n, l.getD i false = true → ∀ v ∈ T, ¬G.Adj (p i) v := by
      intro i hi h v hv adj
      rcases inner v (offT v hv) i hi adj with rfl | rfl
      · exact x0 h ⟨v, hv, adj⟩
      · exact yl h ⟨v, hv, adj⟩
    have along : ∀ i < n, ∀ j < n, l.getD i false = true → l.getD j false = true →
        ¬G.Adj (p i) (p j) := by
      intro i hi j hj h k adj
      have near : ∀ i j, 0 < i → i + 1 < n → j < n → l.getD i false = true →
          l.getD j false = true → ¬G.Adj (p i) (p j) := by
        intro i j i0 il hj h k adj
        rcases hp.internal i i0 il _ adj with e | e
        · have := hp.inj j hj (i - 1) (by omega) e
          subst this
          have := pairs (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at this
          exact this ⟨k, h⟩
        · have := hp.inj j hj (i + 1) il e
          subst this
          exact pairs i il ⟨h, k⟩
      by_cases ci : 0 < i ∧ i + 1 < n
      · exact near i j ci.1 ci.2 hj h k adj
      by_cases cj : 0 < j ∧ j + 1 < n
      · exact near j i cj.1 cj.2 hi k h adj.symm
      obtain rfl | rfl : i = 0 ∨ i = n - 1 := by omega
      · obtain rfl | rfl : j = 0 ∨ j = n - 1 := by omega
        · exact adj.ne rfl
        · exact hp.ends adj
      · obtain rfl | rfl : j = 0 ∨ j = n - 1 := by omega
        · exact hp.ends adj.symm
        · exact adj.ne rfl
    refine ⟨⟨⟨fun u hu v hv adj => ?_, fun u hu => ?_⟩, ?_⟩, ?_⟩
    · rcases split u hu with hu | ⟨i, hi, h, rfl⟩
      · rcases split v hv with hv | ⟨j, hj, k, rfl⟩
        · exact indT _ hu _ hv adj
        · exact cross j hj k _ hu adj.symm
      · rcases split v hv with hv | ⟨j, hj, k, rfl⟩
        · exact cross i hi h _ hv adj
        · exact along i hi j hj h k adj
    · have inB : ∀ v ∈ T, v ∈ build l := fun v hv => mem_union_left _ hv
      have at_ : ∀ i < n, l.getD i false = true → G.Adj u (p i) → ∃ v ∈ build l, G.Adj u v :=
        fun i hi h adj => ⟨p i, (buildPath l i hi).2 h, adj⟩
      have viaT : (∃ v ∈ T, G.Adj u v) → ∃ v ∈ build l, G.Adj u v :=
        fun ⟨v, hv, adj⟩ => ⟨v, inB v hv, adj⟩
      by_cases h : u ∈ verts n p
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
        rw [mem_range] at hi
        have off : l.getD i false ≠ true := fun c => hu ((buildPath l i hi).2 c)
        rcases Nat.eq_zero_or_pos i with rfl | i0
        · rcases d0 with h | h | h
          · exact absurd h off
          · exact at_ 1 (by omega) h (hp.path 0 (by omega))
          · exact viaT h
        rcases eq_or_ne i (n - 1) with rfl | il
        · rcases dl with h | h | h
          · exact absurd h off
          · refine at_ (n - 2) (by omega) h ?_
            have := hp.path (n - 2) (by omega)
            rw [show n - 2 + 1 = n - 1 by omega] at this
            exact this.symm
          · exact viaT h
        have prev := hp.path (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at prev
        have three := triples (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at three
        rcases three with h | h | h
        · exact at_ (i - 1) (by omega) h prev.symm
        · exact absurd h off
        · exact at_ (i + 1) (by omega) h (hp.path i (by omega))
      · have nT : u ∉ T := fun c => hu (inB u c)
        by_cases und : ∃ v ∈ T, G.Adj u v
        · exact viaT und
        have need : Need u := ⟨h, nT, fun v hv adj => und ⟨v, hv, adj⟩⟩
        obtain ⟨v, hv, adj⟩ := max₀.2 u fun c => nT ((trace S₀ trace₀ u h).1 c)
        have vp : v ∈ verts n p := by
          by_contra off
          exact und ⟨v, (trace S₀ trace₀ v off).1 hv, adj⟩
        obtain ⟨j, hj, rfl⟩ := mem_image.1 vp
        rw [mem_range] at hj
        have endj := inner u h j hj adj.symm
        by_cases h0 : G.Adj u (p 0)
        · by_cases hl : G.Adj u (p (n - 1))
          · rcases fc ⟨u, need, h0, hl⟩ with k | k
            · exact at_ 0 (by omega) k h0
            · exact at_ (n - 1) (by omega) k hl
          · exact at_ 0 (by omega) (fa ⟨u, need, h0, hl⟩) h0
        · have hl : G.Adj u (p (n - 1)) := by
            rcases endj with rfl | rfl
            · exact (h0 adj).elim
            · exact adj
          exact at_ (n - 1) (by omega) (fb ⟨u, need, hl, h0⟩) hl
    · ext u
      rw [mem_sdiff]
      constructor
      · rintro ⟨h, off⟩
        exact (buildOff l u off).1 h
      · exact fun h => ⟨mem_union_left _ h, offT u h⟩
    · refine List.ext_getElem (by rw [length, len]) fun i h1 h2 => ?_
      have hi : i < n := len ▸ h2
      have := (get (build l) i hi).trans (buildPath l i hi)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.getD_some] at this
      exact Bool.eq_iff_iff.2 this
  have memF : ∀ S, S ∈ fiber G n p T ↔ MaxInd G S ∧ S \ verts n p = T := fun S => by
    simp [fiber]
  refine ⟨x, y, a, b, c, fun h => ?_, ?_, fun k hk => ?_⟩
  · obtain ⟨u, need, h0, hl⟩ := of_decide_eq_true h
    exact ⟨u, need.1, h0, hl⟩
  · exact card_nbij' word build (fun S hS => (forward S ((memF S).1 hS).1 ((memF S).1 hS).2).1)
      (fun l hl => (memF _).2 (backward l hl).1)
      (fun S hS => (forward S ((memF S).1 hS).1 ((memF S).1 hS).2).2)
      fun l hl => (backward l hl).2
  · refine card_nbij' word build (fun S hS => ?_) (fun l hl => ?_) (fun S hS => ?_) fun l hl => ?_
    · rw [mem_coe, mem_filter, memF] at hS
      rw [mem_coe, mem_filter]
      exact ⟨(forward S hS.1.1 hS.1.2).1, (get S k hk).2 hS.2⟩
    · rw [mem_coe, mem_filter] at hl
      rw [mem_coe, mem_filter, memF]
      exact ⟨(backward l hl.1).1, (buildPath l k hk).2 hl.2⟩
    · rw [mem_coe, mem_filter, memF] at hS
      exact (forward S hS.1.1 hS.1.2).2
    · rw [mem_coe, mem_filter] at hl
      exact (backward l hl.1).2

/-- **Eleven vertices.** Conditionally on any trace outside the path, the fourth and fifth
vertices lie in at most half of the maximal independent sets. -/
theorem half_of_corridor {p : ℕ → V} (hp : Corridor G 11 p) (T : Finset V) {k : ℕ}
    (hk : k = 3 ∨ k = 4) :
    2 * #((fiber G 11 p T).filter fun S => p k ∈ S) ≤ #(fiber G 11 p T) := by
  rcases (fiber G 11 p T).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨x, y, a, b, c, -, total, part⟩ := card_fiber hp (by omega) T h
  rw [total, part k (by omega)]
  exact certificate_eleven x y a b c k (by simpa using hk)

/-- **Sixteen vertices.** If no outside vertex sees both ends, the ninth and tenth vertices
have conditional probability at most `16/37`. -/
theorem sixteen_of_corridor {p : ℕ → V} (hp : Corridor G 16 p)
    (apart : ∀ u, u ∉ verts 16 p → G.Adj u (p 0) → ¬G.Adj u (p 15)) (T : Finset V) {k : ℕ}
    (hk : k = 8 ∨ k = 9) :
    37 * #((fiber G 16 p T).filter fun S => p k ∈ S) ≤ 16 * #(fiber G 16 p T) := by
  rcases (fiber G 16 p T).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨x, y, a, b, c, both, total, part⟩ := card_fiber hp (by omega) T h
  obtain rfl : c = false := by
    by_contra h
    obtain ⟨u, off, h0, hl⟩ := both (by simpa using h)
    exact apart u off h0 hl
  rw [total, part k (by omega)]
  exact certificate_sixteen x y a b k (by simpa using hk)

/-- In a bipartite graph no vertex sees both ends of a path with an even number of vertices,
so the sixteen-vertex bound applies. -/
theorem sixteen_of_bipartite {p : ℕ → V} (hp : Corridor G 16 p) (bip : G.Colorable 2)
    (T : Finset V) {k : ℕ} (hk : k = 8 ∨ k = 9) :
    37 * #((fiber G 16 p T).filter fun S => p k ∈ S) ≤ 16 * #(fiber G 16 p T) := by
  refine sixteen_of_corridor hp (fun u _ h0 hl => ?_) T hk
  obtain ⟨col⟩ := bip
  have flip : ∀ a b : Fin 2, a ≠ b → a = 1 - b := by decide
  have step : ∀ i, i + 1 < 16 → col (p (i + 1)) = 1 - col (p i) := fun i hi =>
    flip _ _ (col.valid (hp.path i hi)).symm
  have two : ∀ i, i + 2 < 16 → col (p (i + 2)) = col (p i) := fun i hi => by
    rw [step (i + 1) hi, step i (by omega)]
    exact sub_sub_cancel _ _
  have last : col (p 15) = 1 - col (p 0) := by
    rw [step 14 (by omega), two 12 (by omega), two 10 (by omega), two 8 (by omega),
      two 6 (by omega), two 4 (by omega), two 2 (by omega), two 0 (by omega)]
  have h1 := flip _ _ (col.valid h0)
  have h2 := col.valid hl
  rw [last, h1] at h2
  exact h2 rfl

/-- Averaging the conditional bound over traces gives the unconditional one. -/
theorem half_of_maxInd {p : ℕ → V} (hp : Corridor G 11 p) {k : ℕ} (hk : k = 3 ∨ k = 4) :
    2 * #(univ.filter fun S => MaxInd G S ∧ p k ∈ S) ≤ #(univ.filter (MaxInd G)) := by
  have split : ∀ (A : Finset (Finset V)),
      #A = ∑ T : Finset V, #(A.filter fun S => S \ verts 11 p = T) := fun A =>
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  rw [split, split (univ.filter (MaxInd G)), Finset.mul_sum]
  refine sum_le_sum fun T _ => ?_
  have := half_of_corridor hp T hk
  have e1 : (univ.filter fun S => MaxInd G S ∧ p k ∈ S).filter
      (fun S => S \ verts 11 p = T) = (fiber G 11 p T).filter fun S => p k ∈ S := by
    simp only [fiber, filter_filter]
    exact filter_congr fun S _ => by tauto
  have e2 : (univ.filter (MaxInd G)).filter (fun S => S \ verts 11 p = T) = fiber G 11 p T := by
    simp only [fiber, filter_filter]
  rw [e1, e2]
  exact this

end PathOccupancy
