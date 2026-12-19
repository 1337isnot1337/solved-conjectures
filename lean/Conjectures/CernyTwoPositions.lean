import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Černý's conjecture for swaps and directed three-cycles

Formalization of `results/cerny-two-positions/TWO-POSITIONS.md`.

* `CernyTwoPositions.two_positions`: the two-position theorem. Letters `B` on `Fin n`, each a
  single transposition or single three-cycle fixing all other states, with connected support
  graph. From any occupied set `X` with `|X| ≥ 2`, any two distinct positions can both be
  occupied in `X w` for a word `w` over `B` of length at most `2 (n - |X|)`.
* `CernyTwoPositions.cerny_swaps_three_cycles`: an automaton whose alphabet contains such a
  connected family and some nonbijective letter has a reset word of length at most `(n - 1)^2`.
* `CernyTwoPositions.path_two_positions_sharp`: the bound `2 r` is attained on a path.
* `CernyTwoPositions.isShortCycle_iff`: the letter predicate agrees with Mathlib's
  `Equiv.Perm.IsSwap` / `Equiv.Perm.IsThreeCycle`.

The proof follows the written argument: route the nearer destination `p` along a shortest
path; then route to `q` by moves holding `p` (one letter, or two letters of a three-cycle
`(x y p)`); handle an empty component of `q` separately; bound the number of two-letter moves by
the in-neighbours of `p`; remove non-consecutive expensive moves by the four-letter shortcut;
and rule out the remaining excess configuration by exchanging the roles of `p` and `q`.
Words are read in the order of application.
-/

namespace CernyTwoPositions

section Generic

variable {α : Type*}

/-- Action of a word, read in the order of application: `act [a₁, …, aₖ] x = aₖ (… (a₁ x))`. -/
def act : List (α → α) → α → α
  | [], x => x
  | a :: w, x => act w (a x)

@[simp] theorem act_nil (x : α) : act [] x = x := rfl
@[simp] theorem act_cons (a : α → α) (w : List (α → α)) (x : α) :
    act (a :: w) x = act w (a x) := rfl

theorem act_append (w₁ w₂ : List (α → α)) (x : α) :
    act (w₁ ++ w₂) x = act w₂ (act w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem act_take_drop (w : List (α → α)) (i : ℕ) (x : α) :
    act (w.drop i) (act (w.take i) x) = act w x := by
  rw [← act_append, List.take_append_drop]

theorem act_fix (w : List (α → α)) (z : α) (h : ∀ c ∈ w, c z = z) : act w z = z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [act_cons]
    rw [h a (by simp)]
    exact ih (fun c hc => h c (by simp [hc]))

/-- Letters that fix a set `F` pointwise and are injective preserve its complement. -/
theorem act_preserve (w : List (α → α)) (F : α → Prop)
    (h : ∀ c ∈ w, Function.Injective c ∧ ∀ z, F z → c z = z) (x : α) (hx : ¬ F x) :
    ¬ F (act w x) := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih =>
    simp only [act_cons]
    apply ih (fun c hc => h c (by simp [hc]))
    intro hF
    have h1 := (h a (by simp)).2 _ hF
    have := (h a (by simp)).1 h1
    exact hx (this ▸ hF)

/-! ### Minimal words and their trajectories -/

/-- `w` is a word over `L` taking some start in `A` to `v`. -/
def GoodWord (L : Set (α → α)) (A : α → Prop) (v : α) (w : List (α → α)) (x : α) : Prop :=
  (∀ c ∈ w, c ∈ L) ∧ A x ∧ act w x = v

theorem exists_min_word (L : Set (α → α)) (A : α → Prop) (v : α)
    (h : ∃ w x, GoodWord L A v w x) :
    ∃ w x, GoodWord L A v w x ∧ ∀ w' x', GoodWord L A v w' x' → w.length ≤ w'.length := by
  classical
  have hex : ∃ k, ∃ w x, GoodWord L A v w x ∧ w.length = k := by
    obtain ⟨w, x, hw⟩ := h
    exact ⟨_, w, x, hw, rfl⟩
  obtain ⟨w, x, hw, hk⟩ := Nat.find_spec hex
  refine ⟨w, x, hw, fun w' x' hw' => ?_⟩
  rw [hk]
  exact Nat.find_min' hex ⟨w', x', hw', rfl⟩

section MinWord

variable {L : Set (α → α)} {A : α → Prop} {v : α} {w : List (α → α)} {x : α}

theorem min_word_traj_notin (hw : GoodWord L A v w x)
    (hmin : ∀ w' x', GoodWord L A v w' x' → w.length ≤ w'.length)
    (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ w.length) : ¬ A (act (w.take i) x) := by
  intro hA
  have := hmin (w.drop i) (act (w.take i) x)
    ⟨fun c hc => hw.1 c (List.mem_of_mem_drop hc), hA, by rw [act_take_drop]; exact hw.2.2⟩
  simp at this
  omega

theorem min_word_traj_inj (hw : GoodWord L A v w x)
    (hmin : ∀ w' x', GoodWord L A v w' x' → w.length ≤ w'.length)
    (i j : ℕ) (hij : i < j) (hj : j ≤ w.length) :
    act (w.take i) x ≠ act (w.take j) x := by
  intro heq
  have := hmin (w.take i ++ w.drop j) x
    ⟨fun c hc => by
      rcases List.mem_append.1 hc with hc | hc
      · exact hw.1 c (List.mem_of_mem_take hc)
      · exact hw.1 c (List.mem_of_mem_drop hc),
     hw.2.1, by rw [act_append, heq, act_take_drop]; exact hw.2.2⟩
  simp only [List.length_append, List.length_take, List.length_drop] at this
  omega

end MinWord

/-- Counting: an injective trajectory indexed by `1..k` inside `S` has `k ≤ |S|`. -/
theorem card_traj_le [DecidableEq α] (f : ℕ → α) (k : ℕ) (S : Finset α)
    (hmaps : ∀ i, 1 ≤ i → i ≤ k → f i ∈ S)
    (hinj : ∀ i j, 1 ≤ i → i < j → j ≤ k → f i ≠ f j) : k ≤ S.card := by
  have := Finset.card_le_card_of_injOn f (s := Finset.Icc 1 k) (t := S)
    (by intro i hi; simp at hi; exact hmaps i hi.1 hi.2)
    (by
      intro i hi j hj hij
      simp at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hinj i j hi.1 h hj.2 hij
      · exact hinj j i hj.1 h hi.2 hij.symm)
  simpa using this

/-! ### Vertex walks -/

/-- `Chain R a l`: `a → l₀ → l₁ → …` is an `R`-walk. -/
def Chain (R : α → α → Prop) : α → List α → Prop
  | _, [] => True
  | a, b :: l => R a b ∧ Chain R b l

/-- Last vertex of the walk starting at `a` and visiting `l`. -/
def lastOf : α → List α → α
  | a, [] => a
  | _, b :: l => lastOf b l

@[simp] theorem chain_nil (R : α → α → Prop) (a : α) : Chain R a [] := trivial
@[simp] theorem chain_cons (R : α → α → Prop) (a b : α) (l : List α) :
    Chain R a (b :: l) ↔ R a b ∧ Chain R b l := Iff.rfl
@[simp] theorem lastOf_nil (a : α) : lastOf a [] = a := rfl
@[simp] theorem lastOf_cons (a b : α) (l : List α) : lastOf a (b :: l) = lastOf b l := rfl

theorem chain_append (R : α → α → Prop) (a : α) (l₁ l₂ : List α) :
    Chain R a (l₁ ++ l₂) ↔ Chain R a l₁ ∧ Chain R (lastOf a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => simp
  | cons b l ih => simp [ih, and_assoc]

theorem lastOf_append (a : α) (l₁ l₂ : List α) :
    lastOf a (l₁ ++ l₂) = lastOf (lastOf a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem lastOf_mem (a : α) (l : List α) : lastOf a l ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [lastOf_cons]
    exact List.mem_cons_of_mem _ (ih b)

theorem exists_dup_split : ∀ (l : List α), ¬ l.Nodup → ∃ s x t u, l = s ++ x :: t ++ x :: u
  | [], h => absurd List.nodup_nil h
  | a :: l, h => by
    by_cases ha : a ∈ l
    · obtain ⟨t, u, rfl⟩ := List.append_of_mem ha
      exact ⟨[], a, t, u, by simp⟩
    · have : ¬ l.Nodup := fun hl => h (List.nodup_cons.2 ⟨ha, hl⟩)
      obtain ⟨s, x, t, u, rfl⟩ := exists_dup_split l this
      exact ⟨a :: s, x, t, u, by simp⟩

/-- A walk of minimal length from a start set has a duplicate-free tail avoiding the start set. -/
theorem exists_min_walk (R : α → α → Prop) (A : α → Prop) (v : α)
    (h : ∃ a l, A a ∧ Chain R a l ∧ lastOf a l = v) :
    ∃ a l, A a ∧ Chain R a l ∧ lastOf a l = v ∧ l.Nodup ∧ ∀ y ∈ l, ¬ A y := by
  classical
  have hex : ∃ k, ∃ a l, A a ∧ Chain R a l ∧ lastOf a l = v ∧ l.length = k := by
    obtain ⟨a, l, h1, h2, h3⟩ := h
    exact ⟨_, a, l, h1, h2, h3, rfl⟩
  obtain ⟨a, l, hA, hc, hl, hk⟩ := Nat.find_spec hex
  have hmin : ∀ a' l', A a' → Chain R a' l' → lastOf a' l' = v → l.length ≤ l'.length := by
    intro a' l' h1 h2 h3
    rw [hk]; exact Nat.find_min' hex ⟨a', l', h1, h2, h3, rfl⟩
  refine ⟨a, l, hA, hc, hl, ?_, ?_⟩
  · by_contra hnd
    obtain ⟨s, y, t, u, rfl⟩ := exists_dup_split l hnd
    have hc' := hc
    simp only [List.append_assoc, List.cons_append] at hc'
    rw [chain_append] at hc'
    obtain ⟨hcs, hy, hct⟩ := hc'
    rw [chain_append] at hct
    obtain ⟨_, hct2⟩ := hct
    have hcu : Chain R y u := hct2.2
    have := hmin a (s ++ y :: u) hA (by rw [chain_append]; exact ⟨hcs, hy, hcu⟩)
      (by
        rw [← hl]
        simp only [List.append_assoc, List.cons_append, lastOf_append, lastOf_cons])
    simp at this
    omega
  · intro y hy hAy
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
    rw [chain_append] at hc
    have := hmin y t hAy hc.2.2 (by rw [← hl, lastOf_append]; rfl)
    simp at this
    omega

end Generic

/-! ### Letters: single transpositions and single three-cycles -/

section Letters

variable {α : Type*}

/-- `b` acts as the single transposition `(x y)` and fixes every other state. -/
def IsSwapLetter (b : α → α) : Prop :=
  ∃ x y, x ≠ y ∧ b x = y ∧ b y = x ∧ ∀ z, z ≠ x → z ≠ y → b z = z

/-- `b` acts as the single three-cycle `x ↦ y ↦ z ↦ x` and fixes every other state. -/
def IsThreeCycleLetter (b : α → α) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ b x = y ∧ b y = z ∧ b z = x ∧
    ∀ w, w ≠ x → w ≠ y → w ≠ z → b w = w

/-- A letter acting as a single transposition or a single three-cycle. -/
def IsShortCycle (b : α → α) : Prop := IsSwapLetter b ∨ IsThreeCycleLetter b

/-- The support graph: two distinct states are adjacent when some letter of `B` moves both. -/
def supportGraph (B : Set (α → α)) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ b ∈ B, b u ≠ u ∧ b v ≠ v
  symm := ⟨fun _ _ ⟨h, b, hb, h1, h2⟩ => ⟨Ne.symm h, b, hb, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `b` is the three-cycle `u ↦ v ↦ w ↦ u` fixing all other states. -/
def tri (b : α → α) (u v w : α) : Prop :=
  b u = v ∧ b v = w ∧ b w = u ∧ ∀ z, z ≠ u → z ≠ v → z ≠ w → b z = z

theorem tri_cube {b : α → α} {u v w : α} (h : tri b u v w) (z : α) : b (b (b z)) = z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases hu : z = u
  · subst hu; rw [h1, h2, h3]
  by_cases hv : z = v
  · subst hv; rw [h2, h3, h1]
  by_cases hw : z = w
  · subst hw; rw [h3, h1, h2]
  rw [h4 z hu hv hw, h4 z hu hv hw, h4 z hu hv hw]

theorem swap_moved {b : α → α} {x y : α} (h : ∀ z, z ≠ x → z ≠ y → b z = z) {u : α}
    (hu : b u ≠ u) : u = x ∨ u = y := by
  by_contra hc
  simp only [not_or] at hc
  exact hu (h u hc.1 hc.2)

theorem three_moved {b : α → α} {x y z : α} (h : ∀ w, w ≠ x → w ≠ y → w ≠ z → b w = w) {u : α}
    (hu : b u ≠ u) : u = x ∨ u = y ∨ u = z := by
  by_contra hc
  simp only [not_or] at hc
  exact hu (h u hc.1 hc.2.1 hc.2.2)

theorem IsShortCycle.leftInverse {b : α → α} (hb : IsShortCycle b) :
    ∃ g : α → α, Function.LeftInverse g b := by
  classical
  rcases hb with ⟨x, y, hxy, h1, h2, h3⟩ | ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3, h4⟩
  · refine ⟨b, fun w => ?_⟩
    by_cases hx : w = x
    · subst hx; rw [h1, h2]
    by_cases hy : w = y
    · subst hy; rw [h2, h1]
    rw [h3 w hx hy, h3 w hx hy]
  · refine ⟨fun w => b (b w), fun w => ?_⟩
    exact tri_cube ⟨h1, h2, h3, h4⟩ w

theorem IsShortCycle.injective {b : α → α} (hb : IsShortCycle b) : Function.Injective b := by
  obtain ⟨g, hg⟩ := hb.leftInverse
  exact hg.injective

/-- Two states moved by the same letter are joined by a word in that letter. -/
theorem IsShortCycle.word {b : α → α} (hb : IsShortCycle b) {u v : α} (hu : b u ≠ u)
    (hv : b v ≠ v) : ∃ w : List (α → α), (∀ c ∈ w, c = b) ∧ act w u = v := by
  rcases hb with ⟨x, y, hxy, h1, h2, h3⟩ | ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3, h4⟩
  · rcases swap_moved h3 hu with rfl | rfl <;> rcases swap_moved h3 hv with rfl | rfl
    · exact ⟨[], by simp, rfl⟩
    · exact ⟨[b], by simp, by simp [h1]⟩
    · exact ⟨[b], by simp, by simp [h2]⟩
    · exact ⟨[], by simp, rfl⟩
  · have one : ∀ s t, b s = t → ∃ w : List (α → α), (∀ c ∈ w, c = b) ∧ act w s = t :=
      fun s t h => ⟨[b], by simp, by simp [h]⟩
    have two : ∀ s t, b (b s) = t → ∃ w : List (α → α), (∀ c ∈ w, c = b) ∧ act w s = t :=
      fun s t h => ⟨[b, b], by simp, by simp [h]⟩
    rcases three_moved h4 hu with rfl | rfl | rfl <;>
      rcases three_moved h4 hv with rfl | rfl | rfl
    all_goals first
      | (refine ⟨[], by simp, ?_⟩; rfl)
      | (apply one; simp [h1, h2, h3]; done)
      | (apply two; simp [h1, h2, h3])

end Letters

/-! ### Moves holding a position -/

section Holding

variable {α : Type*} (B : Set (α → α)) (p : α)

/-- One letter turns an occupied pair `{p, u}` into an occupied pair `{p, v}`. -/
def Cheap (u v : α) : Prop := ∃ b ∈ B, (b p = p ∧ b u = v) ∨ (b u = p ∧ b p = v)

/-- A three-cycle `(u v p)`: two applications turn occupied `{p, u}` into occupied `{p, v}`. -/
def TriP (u v : α) : Prop := ∃ b ∈ B, tri b u v p

/-- Arcs of the digraph of moves holding `p` (on states other than `p`). -/
def Arc (u v : α) : Prop := u ≠ p ∧ v ≠ p ∧ (Cheap B p u v ∨ TriP B p u v)

/-- `PM w u v`: the word `w` sends the pair `{p, u}` onto the pair `{p, v}`. -/
def PM (w : List (α → α)) (u v : α) : Prop :=
  (act w p = p ∧ act w u = v) ∨ (act w u = p ∧ act w p = v)

variable {B p}

theorem PM_nil (u : α) : PM p [] u u := Or.inl ⟨rfl, rfl⟩

theorem PM_append {w₁ w₂ : List (α → α)} {u v v' : α} (h₁ : PM p w₁ u v) (h₂ : PM p w₂ v v') :
    PM p (w₁ ++ w₂) u v' := by
  unfold PM at *
  simp only [act_append]
  rcases h₁ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h₂ with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · left; rw [a1, a2]; exact ⟨b1, b2⟩
  · right; rw [a1, a2]; exact ⟨b1, b2⟩
  · right; rw [a1, a2]; exact ⟨b1, b2⟩
  · left; rw [a1, a2]; exact ⟨b1, b2⟩

open Classical in
/-- The cheapest word realizing an arc of moves holding `p`. -/
noncomputable def arcWord (B : Set (α → α)) (p : α) (u v : α) : List (α → α) :=
  if h : Cheap B p u v then [Classical.choose h]
  else if h2 : TriP B p u v then [Classical.choose h2, Classical.choose h2] else []

open Classical in
/-- Heads of the arcs of a walk that cost two letters. -/
noncomputable def expHeads (B : Set (α → α)) (p : α) : α → List α → List α
  | _, [] => []
  | a, b :: l => (if Cheap B p a b then [] else [b]) ++ expHeads B p b l

/-- The word following a walk of moves holding `p`. -/
noncomputable def routeWord (B : Set (α → α)) (p : α) : α → List α → List (α → α)
  | _, [] => []
  | a, b :: l => arcWord B p a b ++ routeWord B p b l

open Classical in
theorem arcWord_spec {u v : α} (h : Arc B p u v) :
    (∀ c ∈ arcWord B p u v, c ∈ B) ∧
    (arcWord B p u v).length = 1 + (if Cheap B p u v then 0 else 1) ∧
    PM p (arcWord B p u v) u v := by
  classical
  unfold arcWord
  by_cases hc : Cheap B p u v
  · simp only [hc, ↓reduceDIte, ↓reduceIte]
    obtain ⟨hmem, hspec⟩ := Classical.choose_spec hc
    refine ⟨by simpa using hmem, rfl, ?_⟩
    unfold PM
    simpa using hspec
  · have ht : TriP B p u v := h.2.2.resolve_left hc
    simp only [hc, ht, ↓reduceDIte, ↓reduceIte]
    obtain ⟨hmem, h1, h2, h3, _⟩ := Classical.choose_spec ht
    refine ⟨by simp [hmem], rfl, ?_⟩
    right
    simp [h1, h2, h3]

theorem route_spec : ∀ {a : α} {l : List α}, Chain (Arc B p) a l →
    (∀ c ∈ routeWord B p a l, c ∈ B) ∧
    (routeWord B p a l).length = l.length + (expHeads B p a l).length ∧
    PM p (routeWord B p a l) a (lastOf a l)
  | a, [], _ => ⟨by simp [routeWord], by simp [routeWord, expHeads], PM_nil a⟩
  | a, b :: l, h => by
    classical
    obtain ⟨hab, hl⟩ := h
    obtain ⟨m1, l1, p1⟩ := arcWord_spec hab
    obtain ⟨m2, l2, p2⟩ := route_spec hl
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [routeWord, List.mem_append] at hc
      exact hc.elim (m1 c) (m2 c)
    · simp only [routeWord, expHeads, List.length_append, l1, l2, List.length_cons]
      split_ifs <;> simp <;> omega
    · simpa [routeWord] using PM_append p1 p2

theorem expHeads_append (a : α) (l₁ l₂ : List α) :
    expHeads B p a (l₁ ++ l₂) = expHeads B p a l₁ ++ expHeads B p (lastOf a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => simp [expHeads]
  | cons b l ih => simp [expHeads, ih]

theorem expHeads_sublist : ∀ (a : α) (l : List α), (expHeads B p a l).Sublist l
  | _, [] => by simp [expHeads]
  | a, b :: l => by
    classical
    simp only [expHeads]
    split_ifs
    · exact (expHeads_sublist b l).cons b
    · exact (expHeads_sublist b l).cons_cons b

theorem expHeads_mem : ∀ {a : α} {l : List α}, Chain (Arc B p) a l →
    ∀ e ∈ expHeads B p a l, e ≠ p ∧ ∃ b ∈ B, b e = p
  | _, [], _ => by simp [expHeads]
  | a, b :: l, h => by
    classical
    intro e he
    simp only [expHeads, List.mem_append] at he
    rcases he with he | he
    · split_ifs at he with hc
      · simp at he
      · simp at he
        subst he
        obtain ⟨_, hb, hr⟩ := h.1
        obtain ⟨c, hcB, _, h2, _, _⟩ := hr.resolve_left hc
        exact ⟨hb, c, hcB, h2⟩
    · exact expHeads_mem h.2 e he

theorem expHeads_split : ∀ {a : α} {l : List α} {e : α} {rest : List α},
    expHeads B p a l = e :: rest →
    ∃ L₁ L', l = L₁ ++ e :: L' ∧ ¬ Cheap B p (lastOf a L₁) e ∧ expHeads B p e L' = rest
  | _, [], _, _, h => by simp [expHeads] at h
  | a, b :: l, e, rest, h => by
    classical
    simp only [expHeads] at h
    split_ifs at h with hc
    · obtain ⟨L₁, L', rfl, h1, h2⟩ := expHeads_split (a := b) (by simpa using h)
      exact ⟨b :: L₁, L', rfl, by simpa using h1, h2⟩
    · simp only [List.singleton_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      exact ⟨[], l, rfl, by simpa using hc, h2⟩

theorem chain_ne : ∀ {a : α} {l : List α}, Chain (Arc B p) a l → ∀ v ∈ l, v ≠ p
  | _, [], _ => by simp
  | _, b :: l, h => by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1.2.1
    · exact chain_ne h.2 v hv

end Holding

/-! ### Walks of moves holding a position -/

section HWalks

variable {α : Type*} {B : Set (α → α)} {p : α}

/-- There is a walk of moves holding `p` from `w` to `u`. -/
def HWalk (B : Set (α → α)) (p : α) (w u : α) : Prop :=
  ∃ l, Chain (Arc B p) w l ∧ lastOf w l = u

theorem HWalk.refl (u : α) : HWalk B p u u := ⟨[], trivial, rfl⟩

theorem HWalk.trans {u v w : α} (h₁ : HWalk B p u v) (h₂ : HWalk B p v w) : HWalk B p u w := by
  obtain ⟨l₁, c₁, e₁⟩ := h₁
  obtain ⟨l₂, c₂, e₂⟩ := h₂
  refine ⟨l₁ ++ l₂, ?_, ?_⟩
  · rw [chain_append, e₁]; exact ⟨c₁, c₂⟩
  · rw [lastOf_append, e₁, e₂]

theorem HWalk.of_arc {u v : α} (h : Arc B p u v) : HWalk B p u v := ⟨[v], ⟨h, trivial⟩, rfl⟩

/-- A three-cycle `x ↦ y ↦ p ↦ x` joins `x` and `y` in both directions while holding `p`. -/
theorem hwalk_tri {b : α → α} (hbB : b ∈ B) {x y : α} (h1 : b x = y) (h2 : b y = p)
    (h3 : b p = x) (h4 : ∀ w, w ≠ x → w ≠ y → w ≠ p → b w = w) (hx : x ≠ p) (hy : y ≠ p) :
    HWalk B p x y ∧ HWalk B p y x :=
  ⟨HWalk.of_arc ⟨hx, hy, Or.inr ⟨b, hbB, h1, h2, h3, h4⟩⟩,
   HWalk.of_arc ⟨hy, hx, Or.inl ⟨b, hbB, Or.inr ⟨h2, h3⟩⟩⟩⟩

/-- Two states other than `p` moved by the same letter are joined by moves holding `p`. -/
theorem letter_hwalk {b : α → α} (hbB : b ∈ B) (hb : IsShortCycle b) {u w : α} (hu : u ≠ p)
    (hw : w ≠ p) (hbu : b u ≠ u) (hbw : b w ≠ w) : HWalk B p w u := by
  rcases hb with ⟨x, y, hxy, h1, h2, h3⟩ | ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3, h4⟩
  · have cheapArc : ∀ s t, s ≠ p → t ≠ p → b s = t → b p = p → HWalk B p s t :=
      fun s t hs ht h hp => HWalk.of_arc ⟨hs, ht, Or.inl ⟨b, hbB, Or.inl ⟨hp, h⟩⟩⟩
    rcases swap_moved h3 hbu with rfl | rfl <;> rcases swap_moved h3 hbw with rfl | rfl
    · exact HWalk.refl _
    · exact cheapArc _ _ hw hu h2 (h3 p (Ne.symm hu) (Ne.symm hw))
    · exact cheapArc _ _ hw hu h1 (h3 p (Ne.symm hw) (Ne.symm hu))
    · exact HWalk.refl _
  · have key : ∀ s t, (s = x ∨ s = y ∨ s = z) → (t = x ∨ t = y ∨ t = z) → s ≠ p → t ≠ p →
        HWalk B p s t := by
      by_cases hpx : p = x
      · subst hpx
        obtain ⟨wyz, wzy⟩ := hwalk_tri hbB h2 h3 h1
          (fun w a b c => h4 w c a b) (Ne.symm hxy) (Ne.symm hxz)
        intro s t hs ht hsp htp
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
          first | exact HWalk.refl _ | assumption | contradiction
      by_cases hpy : p = y
      · subst hpy
        obtain ⟨wzx, wxz⟩ := hwalk_tri hbB h3 h1 h2
          (fun w a b c => h4 w b c a) (Ne.symm hyz) hxy
        intro s t hs ht hsp htp
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
          first | exact HWalk.refl _ | assumption | contradiction
      by_cases hpz : p = z
      · subst hpz
        obtain ⟨wxy, wyx⟩ := hwalk_tri hbB h1 h2 h3 h4 hxz hyz
        intro s t hs ht hsp htp
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
          first | exact HWalk.refl _ | assumption | contradiction
      have hpp : b p = p := h4 p hpx hpy hpz
      have cheapArc : ∀ s t, s ≠ p → t ≠ p → b s = t → HWalk B p s t :=
        fun s t hs ht h => HWalk.of_arc ⟨hs, ht, Or.inl ⟨b, hbB, Or.inl ⟨hpp, h⟩⟩⟩
      have wxy := cheapArc x y (Ne.symm hpx) (Ne.symm hpy) h1
      have wyz := cheapArc y z (Ne.symm hpy) (Ne.symm hpz) h2
      have wzx := cheapArc z x (Ne.symm hpz) (Ne.symm hpx) h3
      have wxz := wxy.trans wyz
      have wyx := wyz.trans wzx
      have wzy := wzx.trans wxy
      intro s t hs ht _ _
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
        first | exact HWalk.refl _ | assumption
    exact key w u (three_moved h4 hbw) (three_moved h4 hbu) hw hu

end HWalks

/-! ### The shortcut for two non-consecutive expensive arcs -/

section Shortcut

variable {α : Type*} {B : Set (α → α)} {p : α}

theorem shortcut {a : α} {L₁ M L₃ : List α} {e₁ e₂ : α}
    (hc : Chain (Arc B p) a (L₁ ++ e₁ :: (M ++ e₂ :: L₃)))
    (hnd : (a :: (L₁ ++ e₁ :: (M ++ e₂ :: L₃))).Nodup)
    (hp : ∀ v ∈ a :: (L₁ ++ e₁ :: (M ++ e₂ :: L₃)), v ≠ p) (hM : M ≠ [])
    (h₁ : ¬ Cheap B p (lastOf a L₁) e₁) (h₂ : ¬ Cheap B p (lastOf e₁ M) e₂) :
    ∃ w, (∀ c ∈ w, c ∈ B) ∧
      w.length + 1 ≤ (L₁ ++ e₁ :: (M ++ e₂ :: L₃)).length +
        (expHeads B p a (L₁ ++ e₁ :: (M ++ e₂ :: L₃))).length ∧
      PM p w a (lastOf a (L₁ ++ e₁ :: (M ++ e₂ :: L₃))) := by
  classical
  set x := lastOf a L₁ with hx
  set z := lastOf e₁ M with hz
  have hc' := hc
  rw [chain_append] at hc'
  obtain ⟨hc1, hxe1, hc2⟩ := hc'
  rw [chain_append] at hc2
  obtain ⟨_, hze2, hc3⟩ := hc2
  -- the two three-cycles
  obtain ⟨b₁, hb₁, t11, t12, t13, t14⟩ := hxe1.2.2.resolve_left h₁
  obtain ⟨b₂, hb₂, t21, t22, t23, t24⟩ := hze2.2.2.resolve_left h₂
  rw [← hx] at t11 t13 t14
  rw [← hz] at t21 t23 t24
  -- distinctness from the duplicate-free walk
  have hxmem : x ∈ a :: L₁ := lastOf_mem a L₁
  have hzmem : z ∈ e₁ :: M := lastOf_mem e₁ M
  have hnd' : ((a :: L₁) ++ ((e₁ :: M) ++ (e₂ :: L₃))).Nodup := by simpa using hnd
  rw [List.nodup_append] at hnd'
  obtain ⟨_, hnd2, hdis1⟩ := hnd'
  rw [List.nodup_append] at hnd2
  obtain ⟨_, _, hdis2⟩ := hnd2
  have hxz : x ≠ z := hdis1 x hxmem z (List.mem_append_left _ hzmem)
  have hxe2 : x ≠ e₂ := hdis1 x hxmem e₂ (by simp)
  have hxe1' : x ≠ e₁ := hdis1 x hxmem e₁ (by simp)
  have he1e2 : e₁ ≠ e₂ := hdis2 e₁ (by simp) e₂ (by simp)
  have hxp : x ≠ p := hp x (by
    rcases List.mem_cons.1 hxmem with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have he2p : e₂ ≠ p := hp e₂ (by simp)
  -- the shortcut word
  obtain ⟨r1B, r1len, r1PM⟩ := route_spec hc1
  obtain ⟨r3B, r3len, r3PM⟩ := route_spec hc3
  have sPM : PM p [b₂, b₂, b₁, b₁] x e₂ := by
    right
    have fx : b₂ x = x := t24 x hxz hxe2 hxp
    have fe2 : b₁ e₂ = e₂ := t14 e₂ (Ne.symm hxe2) (Ne.symm he1e2) he2p
    simp [fx, t11, t12, t23, t21, fe2]
  refine ⟨routeWord B p a L₁ ++ ([b₂, b₂, b₁, b₁] ++ routeWord B p e₂ L₃), ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hc
    rcases hc with hc | ((rfl | rfl | rfl | rfl | hc) | hc)
    · exact r1B c hc
    all_goals first | assumption | exact absurd hc id | exact r3B c hc
  · have hM' : 1 ≤ M.length := by
      cases M with
      | nil => exact absurd rfl hM
      | cons _ _ => simp
    rw [expHeads_append, ← hx]
    simp only [expHeads, h₁, ↓reduceIte, List.singleton_append]
    rw [expHeads_append, ← hz]
    simp only [expHeads, h₂, ↓reduceIte, List.singleton_append]
    simp only [List.length_append, List.length_cons, List.length_nil, r1len, r3len]
    omega
  · rw [lastOf_append, ← hx]
    simp only [lastOf_cons]
    rw [lastOf_append, ← hz, lastOf_cons]
    exact PM_append r1PM (PM_append sPM r3PM)

end Shortcut

/-! ### Connectivity -/

section Connectivity

variable {α : Type*}

theorem rtg_exit {R : α → α → Prop} {P : α → Prop} {a c : α} (h : Relation.ReflTransGen R a c)
    (ha : P a) (hc : ¬ P c) : ∃ u w, P u ∧ ¬ P w ∧ R u w := by
  induction h with
  | refl => exact absurd ha hc
  | @tail b c' _ hbc ih =>
    by_cases hb : P b
    · exact ⟨b, c', hb, hc, hbc⟩
    · exact ih hb

/-- Strong connectivity of the digraph of single-letter moves. -/
theorem conn_word {B : Set (α → α)} (hB : ∀ b ∈ B, IsShortCycle b) {u v : α}
    (h : Relation.ReflTransGen (supportGraph B).Adj u v) :
    ∃ w, (∀ c ∈ w, c ∈ B) ∧ act w u = v := by
  induction h with
  | refl => exact ⟨[], by simp, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨w, hw, hwu⟩ := ih
    obtain ⟨_, b, hbB, h1, h2⟩ := hbc
    obtain ⟨w', hw', hw'u⟩ := (hB b hbB).word h1 h2
    refine ⟨w ++ w', ?_, by rw [act_append, hwu, hw'u]⟩
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hw c hc
    · rw [hw' c hc]; exact hbB

end Connectivity

/-! ### The empty-component case -/

section CaseB

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem caseB {B : Set (α → α)} (hB : ∀ b ∈ B, IsShortCycle b)
    (hRTG : ∀ u v, Relation.ReflTransGen (supportGraph B).Adj u v) {p q : α} {Y : Finset α}
    (hpY : p ∈ Y) (hqY : q ∉ Y) (hY2 : 2 ≤ Y.card)
    (hA : ¬ ∃ a, a ∈ Y.erase p ∧ HWalk B p a q) :
    ∃ w, (∀ c ∈ w, c ∈ B) ∧ w.length ≤ Yᶜ.card + 1 ∧
      p ∈ Y.image (act w) ∧ q ∈ Y.image (act w) := by
  classical
  have hpq : p ≠ q := fun h => hqY (h ▸ hpY)
  set Cp : α → Prop := fun v => v ≠ p ∧ HWalk B p v q with hCp
  have hqC : Cp q := ⟨Ne.symm hpq, HWalk.refl q⟩
  have hCY : ∀ v, Cp v → v ∉ Y := fun v hv hvY =>
    hA ⟨v, Finset.mem_erase.2 ⟨hv.1, hvY⟩, hv.2⟩
  have clos : ∀ b ∈ B, ∀ u w, Cp u → b u ≠ u → b w ≠ w → w ≠ p → Cp w :=
    fun b hbB u w hu hbu hbw hw =>
      ⟨hw, (letter_hwalk hbB (hB b hbB) hu.1 hw hbu hbw).trans hu.2⟩
  set Cf := Finset.univ.filter Cp with hCf
  have hCfY : Cf ⊆ Yᶜ := by
    intro v hv
    simp only [hCf, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_compl.2 (hCY v hv)
  have hinjB : ∀ b ∈ B, Function.Injective b := fun b hb => (hB b hb).injective
  /- (ii) route the token at `p` to `q` inside the component. -/
  set LC : Set (α → α) := {b | b ∈ B ∧ ∀ w, w ≠ p → b w ≠ w → Cp w} with hLC
  have memLC : ∀ b ∈ B, ∀ u, Cp u → b u ≠ u → b ∈ LC :=
    fun b hbB u hu hbu => ⟨hbB, fun w hw hbw => clos b hbB u w hu hbu hbw hw⟩
  obtain ⟨u, w', hu, hw', hadj⟩ := rtg_exit (hRTG q p) hqC (fun h => h.1 rfl)
  obtain ⟨_, b, hbB, hbu, hbw'⟩ := hadj
  have hw'p : w' = p := by
    by_contra hne
    exact hw' (clos b hbB u w' hu hbu hbw' hne)
  subst hw'p
  have hbLC : b ∈ LC := memLC b hbB u hu hbu
  obtain ⟨wpu, hwpu, hwpu'⟩ := (hB b hbB).word hbw' hbu
  have arcWordLC : ∀ v v1, Cp v → Arc B w' v v1 → ∃ w, (∀ c ∈ w, c ∈ LC) ∧ act w v = v1 := by
    intro v v1 hv harc
    obtain ⟨hvp, hv1p, hcheap | htri⟩ := harc
    · obtain ⟨c, hcB, ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩⟩ := hcheap
      · by_cases hcv : c v = v
        · exact ⟨[], by simp, by rw [← hc2, hcv]; rfl⟩
        · have := memLC c hcB v hv hcv
          exact ⟨[c], by simpa using this, by simpa using hc2⟩
      · have hcv : c v ≠ v := by rw [hc1]; exact Ne.symm hvp
        have := memLC c hcB v hv hcv
        exact ⟨[c, c], by simp [this], by simp [hc1, hc2]⟩
    · obtain ⟨c, hcB, hc1, hc2, hc3, _⟩ := htri
      have hcv : c v ≠ v := by
        intro h
        rw [h] at hc1
        rw [← hc1, h] at hc2
        exact hvp hc2
      have := memLC c hcB v hv hcv
      exact ⟨[c], by simpa using this, by simpa using hc1⟩
  have walkLC : ∀ (l : List α) v, Cp v → Chain (Arc B w') v l → lastOf v l = q →
      ∃ w, (∀ c ∈ w, c ∈ LC) ∧ act w v = q := by
    intro l
    induction l with
    | nil => intro v _ _ hl; exact ⟨[], by simp, hl⟩
    | cons v1 l ih =>
      intro v hv hch hl
      have hv1 : Cp v1 := ⟨hch.1.2.1, l, hch.2, hl⟩
      obtain ⟨wa, hwa, hwa'⟩ := arcWordLC v v1 hv hch.1
      obtain ⟨wb, hwb, hwb'⟩ := ih v1 hv1 hch.2 hl
      refine ⟨wa ++ wb, ?_, by rw [act_append, hwa', hwb']⟩
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hwa c hc
      · exact hwb c hc
  obtain ⟨wuq, hwuq, hwuq'⟩ := walkLC hu.2.choose u hu hu.2.choose_spec.1 hu.2.choose_spec.2
  have hgood1 : ∃ w x, GoodWord LC (· = w') q w x := by
    refine ⟨wpu ++ wuq, w', ⟨?_, rfl, by rw [act_append, hwpu', hwuq']⟩⟩
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rw [hwpu c hc]; exact hbLC
    · exact hwuq c hc
  obtain ⟨w1, x1, hg1, hmin1⟩ := exists_min_word LC (· = w') q hgood1
  have hw1B := hg1.1
  have hw1q := hg1.2.2
  have hx1 : x1 = w' := hg1.2.1
  subst hx1
  have hLCfix : ∀ c ∈ w1, Function.Injective c ∧ ∀ z, (¬ Cp z ∧ z ≠ x1) → c z = z := by
    intro c hc
    refine ⟨hinjB c (hw1B c hc).1, fun z hz => ?_⟩
    by_contra hcz
    exact hz.1 ((hw1B c hc).2 z hz.2 hcz)
  have hlen1 : w1.length ≤ Cf.card := by
    apply card_traj_le (fun i => act (w1.take i) x1) w1.length Cf
    · intro i hi1 hi
      have hne : act (w1.take i) x1 ≠ x1 :=
        min_word_traj_notin hg1 hmin1 i hi1 hi
      have hF := act_preserve (w1.take i) (fun z => ¬ Cp z ∧ z ≠ x1)
        (fun c hc => hLCfix c (List.mem_of_mem_take hc)) x1 (fun h => h.2 rfl)
      simp only [hCf, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hC
      exact hF ⟨hC, hne⟩
    · intro i j _ hij hj
      exact min_word_traj_inj hg1 hmin1 i j hij hj
  /- (iii) tokens outside the component stay put. -/
  have hstay : ∀ z ∈ Y, z ≠ x1 → act w1 z = z := by
    intro z hz hzp
    apply act_fix
    intro c hc
    exact (hLCfix c hc).2 z ⟨fun h => hCY z h hz, hzp⟩
  /- (iv) bring an outside token to `p`. -/
  set Lout : Set (α → α) := {b | b ∈ B ∧ ∀ v, Cp v → b v = v} with hLout
  have outWord : ∀ u, ¬ Cp u → Relation.ReflTransGen (supportGraph B).Adj u x1 →
      ∃ w, (∀ c ∈ w, c ∈ Lout) ∧ act w u = x1 := by
    intro u hu h
    revert hu
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact ⟨[], by simp, rfl⟩
    | @head a a' hadj _ ih =>
      intro hu
      by_cases hap : a = x1
      · exact ⟨[], by simp, hap⟩
      obtain ⟨_, c, hcB, hca, hca'⟩ := hadj
      have hcL : c ∈ Lout := by
        refine ⟨hcB, fun v hv => ?_⟩
        by_contra hcv
        exact hu (clos c hcB v a hv hcv hca hap)
      have ha' : ¬ Cp a' := fun h => hcL.2 a' h |> hca'
      obtain ⟨w2, hw2, hw2'⟩ := ih ha'
      obtain ⟨w3, hw3, hw3'⟩ := (hB c hcB).word hca hca'
      refine ⟨w3 ++ w2, ?_, by rw [act_append, hw3', hw2']⟩
      intro e he
      rcases List.mem_append.1 he with he | he
      · rw [hw3 e he]; exact hcL
      · exact hw2 e he
  have hne : (Y.erase x1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hpY]
    omega
  obtain ⟨z0, hz0⟩ := hne
  have hz0C : ¬ Cp z0 := fun h => hCY z0 h (Finset.mem_of_mem_erase hz0)
  obtain ⟨wz, hwz, hwz'⟩ := outWord z0 hz0C (hRTG z0 x1)
  obtain ⟨w2, x2, hg2, hmin2⟩ :=
    exists_min_word Lout (· ∈ Y.erase x1) x1 ⟨wz, z0, hwz, hz0, hwz'⟩
  obtain ⟨hw2B, hx2, hw2p⟩ := hg2
  have hLoutfix : ∀ c ∈ w2, Function.Injective c ∧ ∀ z, Cp z → c z = z :=
    fun c hc => ⟨hinjB c (hw2B c hc).1, (hw2B c hc).2⟩
  have hx2C : ¬ Cp x2 := fun h => hCY x2 h (Finset.mem_of_mem_erase hx2)
  have hlen2 : w2.length - 1 ≤ (Yᶜ \ Cf).card := by
    apply card_traj_le (fun i => act (w2.take i) x2) (w2.length - 1) (Yᶜ \ Cf)
    · intro i hi1 hi
      have hnot : act (w2.take i) x2 ∉ Y.erase x1 :=
        min_word_traj_notin ⟨hw2B, hx2, hw2p⟩ hmin2 i hi1 (by omega)
      have hnep : act (w2.take i) x2 ≠ x1 := by
        have := min_word_traj_inj ⟨hw2B, hx2, hw2p⟩ hmin2 i w2.length (by omega) le_rfl
        rwa [List.take_length, hw2p] at this
      have hC := act_preserve (w2.take i) Cp
        (fun c hc => hLoutfix c (List.mem_of_mem_take hc)) x2 hx2C
      rw [Finset.mem_sdiff, Finset.mem_compl]
      refine ⟨fun hY => hnot (Finset.mem_erase.2 ⟨hnep, hY⟩), ?_⟩
      simp only [hCf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hC
    · intro i j _ hij hj
      exact min_word_traj_inj ⟨hw2B, hx2, hw2p⟩ hmin2 i j hij (by omega)
  have hcard : (Yᶜ \ Cf).card = Yᶜ.card - Cf.card := Finset.card_sdiff_of_subset hCfY
  have hCfle : Cf.card ≤ Yᶜ.card := Finset.card_le_card hCfY
  refine ⟨w1 ++ w2, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact (hw1B c hc).1
    · exact (hw2B c hc).1
  · simp only [List.length_append]
    omega
  · refine Finset.mem_image.2 ⟨x2, Finset.mem_of_mem_erase hx2, ?_⟩
    rw [act_append, hstay x2 (Finset.mem_of_mem_erase hx2) (Finset.ne_of_mem_erase hx2), hw2p]
  · refine Finset.mem_image.2 ⟨x1, hpY, ?_⟩
    rw [act_append, hw1q]
    exact act_fix w2 q (fun c hc => (hLoutfix c hc).2 q hqC)

end CaseB

/-! ### The case of a token in the component of `q` -/

section CaseA

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem caseA {B : Set (α → α)} {p q : α} {Y : Finset α} {a : α} {l : List α}
    (haY : a ∈ Y.erase p) (hc : Chain (Arc B p) a l) (hl : lastOf a l = q) (hnd : l.Nodup)
    (hout : ∀ v ∈ l, v ∉ Y.erase p) (d r : ℕ) (hr : Yᶜ.card = r) (hdr : d + 1 ≤ r)
    (N : Finset α)
    (hN : 2 ≤ d → (∀ v, v ≠ p → (∃ b ∈ B, b v = p) → v ∈ N) ∧ N.card + d = r + 1)
    (y₀ : α) (hNy : 2 ≤ d → d + 1 = r → ∀ v ∈ N, v = y₀ ∨ v = q) :
    (∃ w, (∀ c ∈ w, c ∈ B) ∧ w.length + d ≤ 2 * r ∧ PM p w a q) ∨
    (∃ y, 1 ≤ d ∧ d + 1 = r ∧ y ≠ p ∧ y ≠ q ∧ y ∉ Y ∧ ¬ Cheap B p y q ∧ TriP B p y q ∧
      (2 ≤ d → y = y₀)) := by
  classical
  have hne := chain_ne hc
  have hlY : ∀ v ∈ l, v ∉ Y := fun v hv hvY => hout v hv (Finset.mem_erase.2 ⟨hne v hv, hvY⟩)
  have hap : a ≠ p := (Finset.mem_erase.1 haY).1
  have hfull : (a :: l).Nodup := List.nodup_cons.2 ⟨fun h => hout a h haY, hnd⟩
  have hallp : ∀ v ∈ a :: l, v ≠ p := by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hap
    · exact hne v hv
  obtain ⟨rB, rlen, rPM⟩ := route_spec hc
  rw [hl] at rPM
  set E := expHeads B p a l with hE
  have hEsub : E.Sublist l := expHeads_sublist a l
  have hEnd : E.Nodup := hEsub.nodup hnd
  have hh : l.length ≤ r := by
    rw [← hr, ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_compl.2 (hlY v (List.mem_toFinset.1 hv))
  have ht : E.length ≤ l.length := hEsub.length_le
  have hEN : 2 ≤ d → E.length + d ≤ r + 1 := by
    intro hd
    obtain ⟨hN1, hN2⟩ := hN hd
    have : E.length ≤ N.card := by
      rw [← List.toFinset_card_of_nodup hEnd]
      apply Finset.card_le_card
      intro v hv
      obtain ⟨h1, h2⟩ := expHeads_mem hc v (List.mem_toFinset.1 hv)
      exact hN1 v h1 h2
    omega
  have hcost : d + l.length + E.length ≤ 2 * r + 1 := by
    rcases Nat.lt_or_ge d 2 with hd | hd
    · omega
    · have := hEN hd; omega
  by_cases hle : d + l.length + E.length ≤ 2 * r
  · left
    exact ⟨routeWord B p a l, rB, by omega, rPM⟩
  have short : ∀ L₁ e₁ M e₂ L₃, l = L₁ ++ e₁ :: (M ++ e₂ :: L₃) → M ≠ [] →
      ¬ Cheap B p (lastOf a L₁) e₁ → ¬ Cheap B p (lastOf e₁ M) e₂ →
      ∃ w, (∀ c ∈ w, c ∈ B) ∧ w.length + d ≤ 2 * r ∧ PM p w a q := by
    intro L₁ e₁ M e₂ L₃ hdec hM h₁ h₂
    subst hdec
    obtain ⟨w, hwB, hwlen, hwPM⟩ := shortcut hc hfull hallp hM h₁ h₂
    rw [hl] at hwPM
    rw [← hE] at hwlen
    exact ⟨w, hwB, by omega, hwPM⟩
  by_cases h3 : 3 ≤ E.length
  · left
    obtain ⟨e₁, e₂, e₃, rest, hE3⟩ : ∃ e₁ e₂ e₃ rest, E = e₁ :: e₂ :: e₃ :: rest := by
      match hm : E, h3 with
      | e₁ :: e₂ :: e₃ :: rest, _ => exact ⟨e₁, e₂, e₃, rest, rfl⟩
    obtain ⟨L₁, L', hl1, hc1, hE1⟩ := expHeads_split hE3
    obtain ⟨L₂, L'', hl2, _, hE2⟩ := expHeads_split hE1
    obtain ⟨L₃, L₄, hl3, hc3, _⟩ := expHeads_split hE2
    refine short L₁ e₁ (L₂ ++ e₂ :: L₃) e₃ L₄ ?_ (by simp) hc1 ?_
    · rw [hl1, hl2, hl3]; simp
    · rw [lastOf_append]; simpa using hc3
  have key : E.length = 2 ∧ d + 1 = r ∧ 1 ≤ d ∧ (d = 1 → l.length = 2) := by
    rcases Nat.lt_or_ge d 2 with hd | hd
    · omega
    · have := hEN hd; omega
  obtain ⟨hE2, hdr', hd1, hd1l⟩ := key
  obtain ⟨e₁, e₂, hE2'⟩ : ∃ e₁ e₂, E = [e₁, e₂] := by
    match hm : E, hE2 with
    | [e₁, e₂], _ => exact ⟨e₁, e₂, rfl⟩
  obtain ⟨L₁, L', hl1, hc1, hE1⟩ := expHeads_split hE2'
  obtain ⟨L₂, L₃, hl2, hc2, _⟩ := expHeads_split hE1
  by_cases hL2 : L₂ = []
  swap
  · left
    exact short L₁ e₁ L₂ e₂ L₃ (by rw [hl1, hl2]) hL2 hc1 hc2
  subst hL2
  simp only [List.nil_append] at hl2
  subst hl2
  simp only [lastOf_nil] at hc2
  -- the arc `e₁ → e₂`
  have harc : Arc B p e₁ e₂ := by
    have := hc
    rw [hl1, chain_append] at this
    exact this.2.2.1
  have hnd2 := hnd
  rw [hl1] at hnd2
  have he1 : e₁ ∉ e₂ :: L₃ := by
    rw [List.nodup_append] at hnd2
    exact (List.nodup_cons.1 hnd2.2.1).1
  have hql : q = lastOf e₂ L₃ := by rw [← hl, hl1, lastOf_append]; rfl
  have he1q : e₁ ≠ q := fun h => he1 (h ▸ hql ▸ lastOf_mem e₂ L₃)
  have he12 : e₁ ≠ e₂ := fun h => he1 (h ▸ List.mem_cons_self)
  have he1l : e₁ ∈ l := by rw [hl1]; simp
  have he2q : e₂ = q ∧ (2 ≤ d → e₁ = y₀) := by
    rcases Nat.lt_or_ge d 2 with hd | hd
    · have hd1' : d = 1 := by omega
      have hlen := hd1l hd1'
      rw [hl1] at hlen
      simp only [List.length_append, List.length_cons] at hlen
      have hL1 : L₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hL3 : L₃ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hL3
      exact ⟨hql.symm, fun h => absurd h (by omega)⟩
    · have hmemN : ∀ e ∈ E, e ∈ N := fun e he =>
        (hN hd).1 e (expHeads_mem hc e he).1 (expHeads_mem hc e he).2
      have h1 := hNy hd hdr' e₁ (hmemN e₁ (by rw [hE2']; simp))
      have h2 := hNy hd hdr' e₂ (hmemN e₂ (by rw [hE2']; simp))
      have hy : e₁ = y₀ := h1.resolve_right he1q
      refine ⟨h2.resolve_left (fun h => he12 (hy.trans h.symm)), fun _ => hy⟩
  obtain ⟨he2q', hy⟩ := he2q
  subst he2q'
  right
  exact ⟨e₁, hd1, hdr', hne e₁ he1l, he12, hlY e₁ he1l, hc2, harc.2.2.resolve_left hc2, hy⟩

end CaseA

/-! ### One routing attempt -/

section Attempt

variable {α : Type*}

theorem act_injective {w : List (α → α)} (h : ∀ c ∈ w, Function.Injective c) :
    Function.Injective (act w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons a w ih =>
    intro x y hxy
    exact h a (by simp) (ih (fun c hc => h c (by simp [hc])) hxy)

theorem image_act_append [DecidableEq α] (X : Finset α) (w₁ w₂ : List (α → α)) :
    X.image (act (w₁ ++ w₂)) = (X.image (act w₁)).image (act w₂) := by
  rw [Finset.image_image]
  congr 1
  funext x
  simp [act_append]

variable [Fintype α] [DecidableEq α]

/-- One attempt of the proof: route the nearer destination `p` first.  Either the budget `2r`
is met, or the attempt ends in the unique excess configuration of the written proof. -/
theorem attempt {B : Set (α → α)} (hB : ∀ b ∈ B, IsShortCycle b)
    (hRTG : ∀ u v, Relation.ReflTransGen (supportGraph B).Adj u v)
    (X : Finset α) (hX : 2 ≤ X.card) (p q : α) (hpq : p ≠ q) (w₀ : List (α → α)) (x₀ : α)
    (hw₀ : GoodWord B (· ∈ X) p w₀ x₀)
    (hmin : ∀ w' x', GoodWord B (· ∈ X) p w' x' → w₀.length ≤ w'.length)
    (hge : ∀ w' x', GoodWord B (· ∈ X) q w' x' → w₀.length ≤ w'.length) :
    (∃ w, (∀ c ∈ w, c ∈ B) ∧ w.length ≤ 2 * Xᶜ.card ∧
      p ∈ X.image (act w) ∧ q ∈ X.image (act w)) ∨
    (∃ y, 1 ≤ w₀.length ∧ w₀.length + 1 = Xᶜ.card ∧ y ≠ p ∧ y ≠ q ∧
      y ∉ X.image (act w₀) ∧ ¬ Cheap B p y q ∧ TriP B p y q ∧
      (2 ≤ w₀.length → y = act (w₀.take (w₀.length - 1)) x₀)) := by
  classical
  obtain ⟨hw0B, hx0, hw0p⟩ := hw₀
  set d := w₀.length with hd
  set r := Xᶜ.card with hr
  set Y := X.image (act w₀) with hY
  set t : ℕ → α := fun i => act (w₀.take i) x₀ with ht
  have tnotX : ∀ i, 1 ≤ i → i ≤ d → t i ∉ X :=
    fun i h1 h2 => min_word_traj_notin ⟨hw0B, hx0, hw0p⟩ hmin i h1 h2
  have tinj : ∀ i j, i < j → j ≤ d → t i ≠ t j :=
    fun i j h1 h2 => min_word_traj_inj ⟨hw0B, hx0, hw0p⟩ hmin i j h1 h2
  have td : t d = p := by simp [ht, hd, hw0p]
  have hinjB : ∀ c ∈ w₀, Function.Injective c := fun c hc => (hB c (hw0B c hc)).injective
  have hYcard : Y.card = X.card := Finset.card_image_of_injective X (act_injective hinjB)
  have hYc : Yᶜ.card = r := by rw [hr, Finset.card_compl, Finset.card_compl, hYcard]
  have hpY : p ∈ Y := Finset.mem_image.2 ⟨x₀, hx0, hw0p⟩
  have hdr0 : d ≤ r := card_traj_le t d Xᶜ
    (fun i h1 h2 => Finset.mem_compl.2 (tnotX i h1 h2)) (fun i j _ h2 h3 => tinj i j h2 h3)
  have succ : ∀ w, (∀ c ∈ w, c ∈ B) → w.length + d ≤ 2 * r → p ∈ Y.image (act w) →
      q ∈ Y.image (act w) → ∃ w, (∀ c ∈ w, c ∈ B) ∧ w.length ≤ 2 * r ∧
        p ∈ X.image (act w) ∧ q ∈ X.image (act w) := by
    intro w hwB hlen hp hq
    refine ⟨w₀ ++ w, ?_, by simp only [List.length_append]; omega, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hw0B c hc
      · exact hwB c hc
    · rw [image_act_append]; exact hp
    · rw [image_act_append]; exact hq
  by_cases hqY : q ∈ Y
  · left
    exact succ [] (by simp) (by simp; omega) (Finset.mem_image.2 ⟨p, hpY, rfl⟩)
      (Finset.mem_image.2 ⟨q, hqY, rfl⟩)
  have hqX : q ∉ X := by
    intro hq
    have h0 := hge [] q ⟨by simp, hq, rfl⟩
    simp only [List.length_nil, Nat.le_zero, hd, List.length_eq_zero_iff] at h0
    apply hqY
    rw [hY, h0]
    exact Finset.mem_image.2 ⟨q, hq, rfl⟩
  have hpX : 1 ≤ d → p ∉ X := by
    intro h1 hp
    have := hmin [] p ⟨by simp, hp, rfl⟩
    simp at this
    omega
  have tnotq : ∀ i, i ≤ d → t i ≠ q := by
    intro i hi heq
    rcases Nat.lt_or_ge i d with hlt | hge'
    · have := hge (w₀.take i) x₀
        ⟨fun c hc => hw0B c (List.mem_of_mem_take hc), hx0, heq⟩
      simp at this
      omega
    · have : i = d := by omega
      subst this
      exact hpq (td.symm.trans heq)
  have hdr : d + 1 ≤ r := by
    have h1 := card_traj_le t d (Xᶜ.erase q)
      (fun i h1 h2 => Finset.mem_erase.2 ⟨tnotq i h2, Finset.mem_compl.2 (tnotX i h1 h2)⟩)
      (fun i j _ h2 h3 => tinj i j h2 h3)
    rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hqX)] at h1
    have : 1 ≤ r := Finset.card_pos.2 ⟨q, Finset.mem_compl.2 hqX⟩
    omega
  have hY2 : 2 ≤ Y.card := by omega
  by_cases hA : ∃ a, a ∈ Y.erase p ∧ HWalk B p a q
  · obtain ⟨a, l, haY, hc, hl, hnd, hout⟩ := exists_min_walk (Arc B p) (· ∈ Y.erase p) q
      (by obtain ⟨a, ha, l, hc, hl⟩ := hA; exact ⟨a, l, ha, hc, hl⟩)
    set T := (Finset.Icc 1 (d - 2)).image t with hT
    set N := (Xᶜ \ T).erase p with hN
    have hTsub : T ⊆ Xᶜ := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      simp only [Finset.mem_Icc] at hi
      exact Finset.mem_compl.2 (tnotX i hi.1 (by omega))
    have hTcard : T.card = d - 2 := by
      rw [hT, Finset.card_image_of_injOn]
      · simp
      · intro i hi j hj hij
        simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact tinj i j h (by omega) hij
        · exact tinj j i h (by omega) hij.symm
    have tnotT : ∀ i, d - 2 < i → i ≤ d → t i ∉ T := by
      intro i hi1 hi2 hiT
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hiT
      simp only [Finset.mem_Icc] at hj
      exact tinj j i (by omega) hi2 hji
    have qnotT : q ∉ T := by
      intro hqT
      obtain ⟨j, hj, hjq⟩ := Finset.mem_image.1 hqT
      simp only [Finset.mem_Icc] at hj
      exact tnotq j (by omega) hjq
    have hNcard : 2 ≤ d → N.card + d = r + 1 := by
      intro hd2
      have hpmem : p ∈ Xᶜ \ T := Finset.mem_sdiff.2
        ⟨Finset.mem_compl.2 (hpX (by omega)), td ▸ tnotT d (by omega) le_rfl⟩
      rw [hN, Finset.card_erase_of_mem hpmem, Finset.card_sdiff_of_subset hTsub, hTcard]
      omega
    have hNin : 2 ≤ d → ∀ v, v ≠ p → (∃ b ∈ B, b v = p) → v ∈ N := by
      intro hd2 v hvp ⟨b, hbB, hbv⟩
      have reach : ∀ w' x', GoodWord B (· ∈ X) v w' x' → d ≤ w'.length + 1 := by
        intro w' x' hg
        have := hmin (w' ++ [b]) x' ⟨fun c hc => by
          rcases List.mem_append.1 hc with hc | hc
          · exact hg.1 c hc
          · simp at hc; rw [hc]; exact hbB, hg.2.1, by rw [act_append, hg.2.2]; simpa using hbv⟩
        simpa using this
      refine Finset.mem_erase.2 ⟨hvp, Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
      · refine Finset.mem_compl.2 (fun hvX => ?_)
        have := reach [] v ⟨by simp, hvX, rfl⟩
        simp at this
        omega
      · intro hvT
        obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1 hvT
        simp only [Finset.mem_Icc] at hi
        have := reach (w₀.take i) x₀ ⟨fun c hc => hw0B c (List.mem_of_mem_take hc), hx0, hiv⟩
        simp at this
        omega
    have hNy : 2 ≤ d → d + 1 = r → ∀ v ∈ N, v = t (d - 1) ∨ v = q := by
      intro hd2 hdr' v hv
      have hy0 : t (d - 1) ∈ N := Finset.mem_erase.2
        ⟨fun h => tinj (d - 1) d (by omega) le_rfl (h.trans td.symm),
         Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 (tnotX (d - 1) (by omega) (by omega)),
           tnotT (d - 1) (by omega) (by omega)⟩⟩
      have hq0 : q ∈ N := Finset.mem_erase.2
        ⟨Ne.symm hpq, Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 hqX, qnotT⟩⟩
      have hyq : t (d - 1) ≠ q := tnotq (d - 1) (by omega)
      have hsub : ({t (d - 1), q} : Finset α) ⊆ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hy0
        · exact hq0
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hyq]; have := hNcard hd2; omega)
      rw [← heq] at hv
      simpa using hv
    rcases caseA haY hc hl hnd hout d r hYc hdr N (fun hd2 => ⟨hNin hd2, hNcard hd2⟩)
        (t (d - 1)) hNy with ⟨w, hwB, hwlen, hwPM⟩ | ⟨y, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · left
      have haY' : a ∈ Y := Finset.mem_of_mem_erase haY
      rcases hwPM with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact succ w hwB hwlen (Finset.mem_image.2 ⟨p, hpY, e1⟩)
          (Finset.mem_image.2 ⟨a, haY', e2⟩)
      · exact succ w hwB hwlen (Finset.mem_image.2 ⟨a, haY', e1⟩)
          (Finset.mem_image.2 ⟨p, hpY, e2⟩)
    · right
      exact ⟨y, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · left
    obtain ⟨w, hwB, hwlen, hp, hq⟩ := caseB hB hRTG hpY hqY hY2 hA
    exact succ w hwB (by omega) hp hq

end Attempt

/-! ### The two-position theorem -/

section TwoPositions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If both attempts of the written proof ran into the excess configuration, the second would
supply a cheap move contradicting the first. -/
theorem two_positions_core {B : Set (α → α)} (hB : ∀ b ∈ B, IsShortCycle b)
    (hRTG : ∀ u v, Relation.ReflTransGen (supportGraph B).Adj u v)
    (X : Finset α) (hX : 2 ≤ X.card) (p q : α) (hpq : p ≠ q) (w₀ : List (α → α)) (x₀ : α)
    (hw₀ : GoodWord B (· ∈ X) p w₀ x₀)
    (hmin : ∀ w' x', GoodWord B (· ∈ X) p w' x' → w₀.length ≤ w'.length)
    (hge : ∀ w' x', GoodWord B (· ∈ X) q w' x' → w₀.length ≤ w'.length) :
    ∃ w, (∀ c ∈ w, c ∈ B) ∧ w.length ≤ 2 * Xᶜ.card ∧
      p ∈ X.image (act w) ∧ q ∈ X.image (act w) := by
  classical
  rcases attempt hB hRTG X hX p q hpq w₀ x₀ hw₀ hmin hge with h |
    ⟨y, hd1, hdr, hyp, hyq, _, hncheap, ⟨b, hbB, hb1, hb2, hb3, hb4⟩, hyt⟩
  · exact h
  obtain ⟨hw0B, hx0, hw0p⟩ := hw₀
  -- When `d = 1`, the holes of `X` are exactly `p` and `q`.
  have hpX : p ∉ X := by
    intro hp
    have := hmin [] p ⟨by simp, hp, rfl⟩
    simp only [List.length_nil] at this; omega
  have hqX : q ∉ X := by
    intro hq
    have := hge [] q ⟨by simp, hq, rfl⟩
    simp only [List.length_nil] at this; omega
  have inX : w₀.length = 1 → ∀ z, z ≠ p → z ≠ q → z ∈ X := by
    intro h1 z hzp hzq
    by_contra hzX
    have hsub : ({p, q, z} : Finset α) ⊆ Xᶜ := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.mem_compl.2 hpX
      · exact Finset.mem_compl.2 hqX
      · exact Finset.mem_compl.2 hzX
    have h3 : ({p, q, z} : Finset α).card = 3 :=
      Finset.card_eq_three.2 ⟨p, q, z, hpq, Ne.symm hzp, Ne.symm hzq, rfl⟩
    have := Finset.card_le_card hsub
    omega
  -- The second attempt fills `q` first.
  obtain ⟨w₁, x₁, hw₁, hlen₁, hy'⟩ : ∃ w₁ x₁, GoodWord B (· ∈ X) q w₁ x₁ ∧
      w₁.length = w₀.length ∧
      ∀ y', y' ≠ p → y' ≠ q → y' ∉ X.image (act w₁) →
        (2 ≤ w₁.length → y' = act (w₁.take (w₁.length - 1)) x₁) → y' = y := by
    by_cases hd2 : 2 ≤ w₀.length
    · refine ⟨w₀.take (w₀.length - 1) ++ [b], x₀, ⟨?_, hx0, ?_⟩, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact hw0B c (List.mem_of_mem_take hc)
        · simp at hc; rw [hc]; exact hbB
      · rw [act_append, ← hyt hd2]; simpa using hb1
      · simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
        omega
      · intro y' _ _ _ h
        have hl : (w₀.take (w₀.length - 1) ++ [b]).length = w₀.length := by
          simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
          omega
        rw [h (by omega), hl, List.take_left' (by simp only [List.length_take]; omega), hyt hd2]
    · have hd : w₀.length = 1 := by omega
      have hyX : y ∈ X := inX hd y hyp hyq
      refine ⟨[b], y, ⟨by simpa using hbB, hyX, by simpa using hb1⟩, by simp [hd], ?_⟩
      intro y' hy'p hy'q hy'Y _
      by_contra hne
      apply hy'Y
      refine Finset.mem_image.2 ⟨y', inX hd y' hy'p hy'q, ?_⟩
      simpa using hb4 y' hne hy'q hy'p
  have hmin₁ : ∀ w' x', GoodWord B (· ∈ X) q w' x' → w₁.length ≤ w'.length :=
    fun w' x' h => hlen₁ ▸ hge w' x' h
  have hge₁ : ∀ w' x', GoodWord B (· ∈ X) p w' x' → w₁.length ≤ w'.length :=
    fun w' x' h => hlen₁ ▸ hmin w' x' h
  rcases attempt hB hRTG X hX q p (Ne.symm hpq) w₁ x₁ hw₁ hmin₁ hge₁ with h |
    ⟨y', _, _, hy'q, hy'p, hy'Y, _, ⟨b', hb'B, hb'1, hb'2, _, _⟩, hy't⟩
  · obtain ⟨w, hwB, hwlen, hq, hp⟩ := h
    exact ⟨w, hwB, hwlen, hp, hq⟩
  · have := hy' y' hy'p hy'q hy'Y hy't
    subst this
    exact absurd ⟨b', hb'B, Or.inr ⟨hb'1, hb'2⟩⟩ hncheap

/-- **Two-position theorem** (generic finite state type). -/
theorem two_positions_gen {B : Set (α → α)} (hB : ∀ b ∈ B, IsShortCycle b)
    (hG : (supportGraph B).Connected) (X : Finset α) (hX : 2 ≤ X.card) (p q : α)
    (hpq : p ≠ q) :
    ∃ w, (∀ c ∈ w, c ∈ B) ∧ w.length ≤ 2 * (Fintype.card α - X.card) ∧
      p ∈ X.image (act w) ∧ q ∈ X.image (act w) := by
  classical
  have hRTG : ∀ u v, Relation.ReflTransGen (supportGraph B).Adj u v :=
    fun u v => (SimpleGraph.reachable_iff_reflTransGen u v).1 (hG.preconnected u v)
  rw [← Finset.card_compl]
  obtain ⟨x, hx⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  have reach : ∀ v, ∃ w x', GoodWord B (· ∈ X) v w x' := by
    intro v
    obtain ⟨w, hw, hwv⟩ := conn_word hB (hRTG x v)
    exact ⟨w, x, hw, hx, hwv⟩
  obtain ⟨wp, xp, hgp, hminp⟩ := exists_min_word B (· ∈ X) p (reach p)
  obtain ⟨wq, xq, hgq, hminq⟩ := exists_min_word B (· ∈ X) q (reach q)
  rcases le_total wp.length wq.length with h | h
  · exact two_positions_core hB hRTG X hX p q hpq wp xp hgp hminp
      (fun w' x' hg => h.trans (hminq w' x' hg))
  · obtain ⟨w, hwB, hwlen, hq, hp⟩ := two_positions_core hB hRTG X hX q p (Ne.symm hpq) wq xq
      hgq hminq (fun w' x' hg => h.trans (hminp w' x' hg))
    exact ⟨w, hwB, hwlen, hp, hq⟩

/-- Reset bound (generic finite state type). -/
theorem reset_bound_gen {A B : Set (α → α)} (hBA : B ⊆ A) (hB : ∀ b ∈ B, IsShortCycle b)
    (hG : (supportGraph B).Connected) {c : α → α} (hcA : c ∈ A)
    (hc : ¬ Function.Bijective c) :
    ∃ w, (∀ a ∈ w, a ∈ A) ∧ w.length ≤ (Fintype.card α - 1) ^ 2 ∧
      ∀ x y, act w x = act w y := by
  classical
  set N := Fintype.card α with hN
  have hcinj : ¬ Function.Injective c := fun h => hc (Finite.injective_iff_bijective.1 h)
  obtain ⟨u, v, hcuv, huv⟩ : ∃ u v, c u = c v ∧ u ≠ v := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    exact hcinj (fun a b hab => by by_contra hne; exact hcon a b hab hne)
  have claim : ∀ m, ∀ Z : Finset α, Z.card = m → Z.Nonempty →
      ∃ w, (∀ a ∈ w, a ∈ A) ∧ w.length + (N - Z.card) ^ 2 ≤ (N - 1) ^ 2 ∧
        (Z.image (act w)).card ≤ 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro Z hZm hZne
      have hZN : Z.card ≤ N := Finset.card_le_univ Z
      have hZpos : 1 ≤ Z.card := Finset.card_pos.2 hZne
      by_cases h1 : Z.card ≤ 1
      · refine ⟨[], by simp, ?_, ?_⟩
        · have : Z.card = 1 := by omega
          simp [this]
        · exact (Finset.card_image_le).trans h1
      obtain ⟨w, hwB, hwlen, hu, hv⟩ := two_positions_gen hB hG Z (by omega) u v huv
      set S := Z.image (act w) with hS
      set Z' := S.image c with hZ'
      have hZ'card : Z'.card + 1 ≤ Z.card := by
        have heq : Z' = (S.erase u).image c := by
          ext z
          simp only [hZ', Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨s, hs, rfl⟩
            by_cases hsu : s = u
            · subst hsu; exact ⟨v, ⟨Ne.symm huv, hv⟩, hcuv.symm⟩
            · exact ⟨s, ⟨hsu, hs⟩, rfl⟩
          · rintro ⟨s, ⟨_, hs⟩, rfl⟩
            exact ⟨s, hs, rfl⟩
        have h1 : Z'.card ≤ (S.erase u).card := heq ▸ Finset.card_image_le
        have h2 : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one hu
        have h3 : S.card ≤ Z.card := Finset.card_image_le
        omega
      have hZ'ne : Z'.Nonempty := ⟨c u, Finset.mem_image.2 ⟨u, hu, rfl⟩⟩
      obtain ⟨w', hw'A, hw'len, hw'card⟩ := ih Z'.card (by omega) Z' rfl hZ'ne
      refine ⟨w ++ [c] ++ w', ?_, ?_, ?_⟩
      · intro a ha
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (ha | rfl) | ha
        · exact hBA (hwB a ha)
        · exact hcA
        · exact hw'A a ha
      · have hpow : (N - Z.card + 1) ^ 2 ≤ (N - Z'.card) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hexp : (N - Z.card + 1) ^ 2 = (N - Z.card) ^ 2 + 2 * (N - Z.card) + 1 := by ring
        simp only [List.length_append, List.length_cons, List.length_nil]
        generalize (N - Z.card) ^ 2 = R at hexp ⊢
        generalize (N - Z'.card) ^ 2 = R' at hpow hw'len
        generalize (N - Z.card + 1) ^ 2 = R'' at hpow hexp
        omega
      · rw [image_act_append, image_act_append]
        exact hw'card
  have hne : (Finset.univ : Finset α).Nonempty := ⟨u, Finset.mem_univ _⟩
  obtain ⟨w, hwA, hwlen, hwcard⟩ := claim _ Finset.univ rfl hne
  refine ⟨w, hwA, ?_, ?_⟩
  · rw [Finset.card_univ, ← hN, Nat.sub_self] at hwlen
    simpa using hwlen
  · intro x y
    exact Finset.card_le_one.1 hwcard _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ y))

end TwoPositions

/-! ### Agreement with Mathlib's transpositions and three-cycles -/

section Bridge

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The letter predicate used here is exactly "acts as a Mathlib swap or three-cycle". -/
theorem isShortCycle_iff (b : α → α) :
    IsShortCycle b ↔ ∃ σ : Equiv.Perm α, (σ.IsSwap ∨ σ.IsThreeCycle) ∧ ⇑σ = b := by
  constructor
  · rintro (⟨x, y, hxy, h1, h2, h3⟩ | ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3, h4⟩)
    · refine ⟨Equiv.swap x y, Or.inl ⟨x, y, hxy, rfl⟩, ?_⟩
      funext v
      by_cases hx : v = x
      · subst hx; rw [Equiv.swap_apply_left, h1]
      by_cases hy : v = y
      · subst hy; rw [Equiv.swap_apply_right, h2]
      rw [Equiv.swap_apply_of_ne_of_ne hx hy, h3 v hx hy]
    · have hsc : IsShortCycle b := Or.inr ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3, h4⟩
      have hinj : Function.Injective b := IsShortCycle.injective hsc
      have hbij : Function.Bijective b := Finite.injective_iff_bijective.1 hinj
      refine ⟨Equiv.ofBijective b hbij, Or.inr ?_, by funext v; simp⟩
      rw [← card_support_eq_three_iff, Finset.card_eq_three]
      refine ⟨x, y, z, hxy, hxz, hyz, ?_⟩
      ext v
      rw [Equiv.Perm.mem_support, Equiv.ofBijective_apply]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact three_moved h4
      · rintro (rfl | rfl | rfl)
        · rw [h1]; exact Ne.symm hxy
        · rw [h2]; exact Ne.symm hyz
        · rw [h3]; exact hxz
  · rintro ⟨σ, ⟨x, y, hxy, rfl⟩ | h3, rfl⟩
    · exact Or.inl ⟨x, y, hxy, Equiv.swap_apply_left x y, Equiv.swap_apply_right x y,
        fun z hx hy => Equiv.swap_apply_of_ne_of_ne hx hy⟩
    · rw [← card_support_eq_three_iff, Finset.card_eq_three] at h3
      obtain ⟨x, y, z, hxy, hxz, hyz, hsupp⟩ := h3
      have mem : ∀ v, σ v ≠ v ↔ v = x ∨ v = y ∨ v = z := by
        intro v
        rw [← Equiv.Perm.mem_support, hsupp]
        simp
      have fix : ∀ v, v ≠ x → v ≠ y → v ≠ z → σ v = v := by
        intro v h1 h2 h3
        by_contra hv
        rcases (mem v).1 hv with h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
      have mx := (mem x).2 (Or.inl rfl)
      have my := (mem y).2 (Or.inr (Or.inl rfl))
      have mz := (mem z).2 (Or.inr (Or.inr rfl))
      have img : ∀ v, σ v ≠ v → σ v = x ∨ σ v = y ∨ σ v = z := fun v hv =>
        (mem (σ v)).1 (fun h => hv (σ.injective h))
      right
      rcases img x mx with h | hx | hx
      · exact absurd h mx
      · -- `x ↦ y`
        rcases img y my with hy | hy | hy
        · rcases img z mz with hz | hz | hz
          · exact absurd (σ.injective (hz.trans hy.symm)) hyz.symm
          · exact absurd (σ.injective (hz.trans hx.symm)) hxz.symm
          · exact absurd hz mz
        · exact absurd hy my
        · rcases img z mz with hz | hz | hz
          · exact ⟨x, y, z, hxy, hyz, hxz, hx, hy, hz, fix⟩
          · exact absurd (σ.injective (hz.trans hx.symm)) hxz.symm
          · exact absurd hz mz
      · -- `x ↦ z`
        rcases img z mz with hz | hz | hz
        · rcases img y my with hy | hy | hy
          · exact absurd (σ.injective (hy.trans hz.symm)) hyz
          · exact absurd hy my
          · exact absurd (σ.injective (hy.trans hx.symm)) hxy.symm
        · rcases img y my with hy | hy | hy
          · exact ⟨x, z, y, hxz, Ne.symm hyz, hxy, hx, hz, hy,
              fun v h1 h2 h3 => fix v h1 h3 h2⟩
          · exact absurd hy my
          · exact absurd (σ.injective (hy.trans hx.symm)) hxy.symm
        · exact absurd hz mz

end Bridge

/-! ### Main statements on `Fin n` -/

section Main

/-- A word `w` is a reset word when it sends every state to the same state. -/
def IsResetWord {n : ℕ} (w : List (Fin n → Fin n)) : Prop := ∀ x y, act w x = act w y

/-- **Two-position theorem** (`TWO-POSITIONS.md`). Let `B` be a set of letters on `Fin n`, each
acting as a single transposition or a single three-cycle and fixing all other states, whose
support graph is connected. For every occupied set `X` with at least two states and any two
distinct positions `p`, `q`, some word over `B` of length at most `2 r`, `r = n - |X|`,
occupies both `p` and `q` in the image `X w`. -/
theorem two_positions (n : ℕ) (B : Set (Fin n → Fin n)) (hB : ∀ b ∈ B, IsShortCycle b)
    (hG : (supportGraph B).Connected) (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    (p q : Fin n) (hpq : p ≠ q) :
    ∃ w : List (Fin n → Fin n), (∀ a ∈ w, a ∈ B) ∧ w.length ≤ 2 * (n - X.card) ∧
      p ∈ X.image (act w) ∧ q ∈ X.image (act w) := by
  simpa using two_positions_gen hB hG X hX p q hpq

/-- **Main theorem** (`README.md`, consequence in `TWO-POSITIONS.md`). A complete deterministic
automaton on `n` states with alphabet `A` (transition maps `Fin n → Fin n`) that contains a
subcollection `B` of letters, each acting as a single transposition or a single three-cycle and
fixing all other states, with connected support graph, together with some nonbijective letter
`c ∈ A`, has a reset word over `A` of length at most `(n - 1)^2`. -/
theorem cerny_swaps_three_cycles (n : ℕ) (A B : Set (Fin n → Fin n)) (hBA : B ⊆ A)
    (hB : ∀ b ∈ B, IsShortCycle b) (hG : (supportGraph B).Connected)
    (c : Fin n → Fin n) (hcA : c ∈ A) (hc : ¬ Function.Bijective c) :
    ∃ w : List (Fin n → Fin n), (∀ a ∈ w, a ∈ A) ∧ w.length ≤ (n - 1) ^ 2 ∧ IsResetWord w := by
  have := reset_bound_gen hBA hB hG hcA hc
  simp only [Fintype.card_fin] at this
  exact this

end Main

/-! ### Sharpness of the routing bound on a path -/

section Sharp

/-- The adjacent transpositions `(i i+1)` of the path on `Fin n`. -/
def pathLetters (n : ℕ) : Set (Fin n → Fin n) :=
  {b | ∃ (i : ℕ) (h : i + 1 < n), b = ⇑(Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩)}

theorem pathLetters_isShortCycle (n : ℕ) : ∀ b ∈ pathLetters n, IsShortCycle b := by
  rintro b ⟨i, h, rfl⟩
  exact (isShortCycle_iff _).2 ⟨_, Or.inl ⟨_, _, by simp [Fin.ext_iff], rfl⟩, rfl⟩

theorem pathLetters_connected (n : ℕ) (hn : 2 ≤ n) : (supportGraph (pathLetters n)).Connected := by
  have hadj : ∀ (i : ℕ) (h : i + 1 < n),
      (supportGraph (pathLetters n)).Adj ⟨i, by omega⟩ ⟨i + 1, h⟩ := by
    intro i h
    refine ⟨by simp [Fin.ext_iff], _, ⟨i, h, rfl⟩, ?_, ?_⟩
    · rw [Equiv.swap_apply_left]; simp [Fin.ext_iff]
    · rw [Equiv.swap_apply_right]; simp [Fin.ext_iff]
  have h0 : ∀ (k : ℕ) (hk : k < n),
      (supportGraph (pathLetters n)).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hadj k hk).reachable
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  exact (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)

theorem path_step {n : ℕ} {b : Fin n → Fin n} (hb : b ∈ pathLetters n) {x y : Fin n}
    (hxy : x ≠ y) : (x : ℕ) + y ≤ (b x : ℕ) + b y + 1 := by
  obtain ⟨i, h, rfl⟩ := hb
  rw [Ne, Fin.ext_iff] at hxy
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

theorem path_sum {n : ℕ} : ∀ (w : List (Fin n → Fin n)), (∀ a ∈ w, a ∈ pathLetters n) →
    ∀ x y : Fin n, x ≠ y → x.val + y.val ≤ (act w x).val + (act w y).val + w.length
  | [], _, x, y, _ => by simp
  | b :: w, hw, x, y, hxy => by
    have hb : b ∈ pathLetters n := hw b (by simp)
    have hinj := (pathLetters_isShortCycle n b hb).injective
    have h1 := path_step hb hxy
    have h2 := path_sum w (fun a ha => hw a (by simp [ha])) (b x) (b y)
      (fun h => hxy (hinj h))
    simp only [act_cons, List.length_cons]
    omega

/-- **Sharpness** (`TWO-POSITIONS.md`): on the path with its adjacent transpositions, leave the
first `r` positions empty; occupying positions `0` and `1` needs at least `2 r` letters, which
equals `2 (n - |X|)`. -/
theorem path_lower_bound (n r : ℕ) (hr : r + 2 ≤ n) (w : List (Fin n → Fin n))
    (hw : ∀ a ∈ w, a ∈ pathLetters n)
    (h0 : (⟨0, by omega⟩ : Fin n) ∈
      (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ.image (act w))
    (h1 : (⟨1, by omega⟩ : Fin n) ∈
      (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ.image (act w)) :
    2 * r ≤ w.length := by
  obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h0
  obtain ⟨y, hy, hy1⟩ := Finset.mem_image.1 h1
  simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx hy
  have hxy : x ≠ y := by
    intro h; subst h; rw [hx0] at hy1; simp [Fin.ext_iff] at hy1
  have := path_sum w hw x y hxy
  rw [hx0, hy1] at this
  simp only at this
  have : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  omega

theorem path_holes (n r : ℕ) (hr : r ≤ n) :
    n - ((Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ).card = r := by
  rw [Finset.card_compl, Fintype.card_fin, Fin.card_filter_val_lt]
  omega

/-- On the path the two-position bound `2 r` is attained exactly. -/
theorem path_two_positions_sharp (n r : ℕ) (hr : r + 2 ≤ n) :
    (∃ w : List (Fin n → Fin n), (∀ a ∈ w, a ∈ pathLetters n) ∧ w.length = 2 * r ∧
      (⟨0, by omega⟩ : Fin n) ∈
        (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ.image (act w) ∧
      (⟨1, by omega⟩ : Fin n) ∈
        (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ.image (act w)) := by
  set X := (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ with hX
  have hcard : n - X.card = r := path_holes n r (by omega)
  have hX2 : 2 ≤ X.card := by omega
  obtain ⟨w, hwB, hwlen, hp, hq⟩ := two_positions n (pathLetters n) (pathLetters_isShortCycle n)
    (pathLetters_connected n (by omega)) X hX2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  have := path_lower_bound n r hr w hwB hp hq
  exact ⟨w, hwB, by omega, hp, hq⟩

/-- Sharpness in one statement: on the path, with the first `r` positions empty, some word of
length exactly `2 r` puts tokens on positions `0` and `1`, and no shorter word does. -/
theorem path_two_positions_sharp_iff (n r : ℕ) (hr : r + 2 ≤ n) :
    (∃ w : List (Fin n → Fin n), (∀ a ∈ w, a ∈ pathLetters n) ∧ w.length = 2 * r ∧
      (⟨0, by omega⟩ : Fin n) ∈
        (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ.image (act w) ∧
      (⟨1, by omega⟩ : Fin n) ∈
        (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ.image (act w)) ∧
    (∀ w : List (Fin n → Fin n), (∀ a ∈ w, a ∈ pathLetters n) →
      (⟨0, by omega⟩ : Fin n) ∈
        (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ.image (act w) →
      (⟨1, by omega⟩ : Fin n) ∈
        (Finset.univ.filter (fun i : Fin n => (i : ℕ) < r))ᶜ.image (act w) →
      2 * r ≤ w.length) :=
  ⟨path_two_positions_sharp n r hr, fun w hw h0 h1 => path_lower_bound n r hr w hw h0 h1⟩

end Sharp

end CernyTwoPositions

#print axioms CernyTwoPositions.two_positions
#print axioms CernyTwoPositions.cerny_swaps_three_cycles
#print axioms CernyTwoPositions.isShortCycle_iff
#print axioms CernyTwoPositions.path_two_positions_sharp
#print axioms CernyTwoPositions.path_lower_bound
#print axioms CernyTwoPositions.path_two_positions_sharp_iff
