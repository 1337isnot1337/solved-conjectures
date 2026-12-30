import Conjectures.LeastPlanarUniversal.Edges
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Pi

/-!
# Tubes

Section 3 of the written proof. All tubes have vertices in `ℕ`. The rim of the wheel `K` consists of the
vertices `0, 1, 2, 3`, its hub is `4`, and step number `k = 0, 1, …` adds the vertex `5 + k`. Positions
are elements of `Fin 4`, with addition modulo four, so `q + 3` is `q - 1`.

* `tube s` is the infinite graph for a sequence `s : ℕ → Fin 4` of positions. The partial tube after `k`
  steps is its restriction to the vertices smaller than `5 + k`.
* `steps p v` is the list of positions for the word `v`, if the marker starts at `p`.
* `pos v`, `size v`: the positions and the number of vertices of `J(v)`.
* `Rolls s n`: the two facts about the first `n` steps of a word that are used later.
* `connected_later`, `exists_later_adj`: Lemma 3(4).
-/

namespace LeastPlanarUniversal

open SimpleGraph KrillMinorClass

/-- The rim after `k` steps. -/
def rim (s : ℕ → Fin 4) : ℕ → Fin 4 → ℕ
  | 0 => fun i => i
  | k + 1 => Function.update (rim s k) (s k) (5 + k)

/-- `x` is a neighbour of `y` that was there before `y`. The base case is the wheel with rim `0123` and
hub `4`. The vertex `5 + k` is joined to all rim vertices except the one opposite to position `s k`. -/
def Earlier (s : ℕ → Fin 4) (x y : ℕ) : Prop :=
  (x < y ∧ y < 5 ∧ (y = 4 ∨ y = x + 1 ∨ (x = 0 ∧ y = 3))) ∨
    ∃ k, y = 5 + k ∧ ∃ i, i ≠ s k + 2 ∧ x = rim s k i

variable {s s' : ℕ → Fin 4}

lemma rim_lt (s : ℕ → Fin 4) (k : ℕ) (i : Fin 4) : rim s k i < 5 + k := by
  induction k with
  | zero => simp only [rim]; omega
  | succ k ih =>
    simp only [rim, Function.update_apply]
    split_ifs <;> omega

lemma Earlier.lt {x y : ℕ} (h : Earlier s x y) : x < y := by
  rcases h with h | ⟨k, rfl, i, -, rfl⟩
  exacts [h.1, rim_lt s k i]

/-- The infinite tube for a sequence of positions. -/
def tube (s : ℕ → Fin 4) : SimpleGraph ℕ where
  Adj x y := Earlier s x y ∨ Earlier s y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact h.lt.ne rfl⟩

lemma rim_succ_self (s : ℕ → Fin 4) (k : ℕ) : rim s (k + 1) (s k) = 5 + k := by simp [rim]

lemma rim_succ_of_ne {k : ℕ} {i : Fin 4} (h : i ≠ s k) : rim s (k + 1) i = rim s k i := by
  simp [rim, h]

lemma rim_injective (s : ℕ → Fin 4) (k : ℕ) : Function.Injective (rim s k) := by
  induction k with
  | zero => exact fun i j h => Fin.ext h
  | succ k ih =>
    intro i j h
    by_cases hi : i = s k <;> by_cases hj : j = s k
    · rw [hi, hj]
    · rw [hi, rim_succ_self, rim_succ_of_ne hj] at h
      exact absurd h (rim_lt s k j).ne'
    · rw [hj, rim_succ_self, rim_succ_of_ne hi] at h
      exact absurd h (rim_lt s k i).ne
    · rw [rim_succ_of_ne hi, rim_succ_of_ne hj] at h
      exact ih h

/-- The rim after `k` steps depends only on these steps. -/
lemma rim_congr {k : ℕ} (h : ∀ j < k, s j = s' j) : rim s k = rim s' k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rim, ih fun j hj => h j (by omega), h k (by omega)]

lemma earlier_congr {k : ℕ} (h : ∀ j < k, s j = s' j) {x y : ℕ} (hy : y < 5 + k) :
    Earlier s x y ↔ Earlier s' x y := by
  unfold Earlier
  refine or_congr Iff.rfl (exists_congr fun l => and_congr_right fun hl => ?_)
  rw [rim_congr (s' := s') fun j hj => h j (by omega), h l (by omega)]

/-- The partial tube after `k` steps depends only on these steps. -/
lemma tube_congr {k : ℕ} (h : ∀ j < k, s j = s' j) {x y : ℕ} (hx : x < 5 + k) (hy : y < 5 + k) :
    (tube s).Adj x y ↔ (tube s').Adj x y :=
  or_congr (earlier_congr h hy) (earlier_congr h hx)

lemma adj_new {k : ℕ} {i : Fin 4} (h : i ≠ s k + 2) : (tube s).Adj (rim s k i) (5 + k) :=
  .inl (.inr ⟨k, rfl, i, h, rfl⟩)

/-- The neighbours of a new vertex among the older ones. -/
lemma adj_new_iff {k x : ℕ} (hx : x < 5 + k) :
    (tube s).Adj (5 + k) x ↔ ∃ i, i ≠ s k + 2 ∧ x = rim s k i := by
  constructor
  · rintro (h | h | ⟨l, hl, h⟩)
    · exact absurd h.lt (by omega)
    · omega
    · obtain rfl : k = l := by omega
      exact h
  · rintro ⟨i, hi, rfl⟩
    exact (adj_new hi).symm

lemma tube_adj_base {x y : ℕ} (hx : x < 5) (hy : y < 5) : (tube s).Adj x y ↔
    (x < y ∧ (y = 4 ∨ y = x + 1 ∨ (x = 0 ∧ y = 3))) ∨
      (y < x ∧ (x = 4 ∨ x = y + 1 ∨ (y = 0 ∧ x = 3))) := by
  constructor
  · rintro ((h | ⟨k, h, -⟩) | (h | ⟨k, h, -⟩))
    · exact .inl ⟨h.1, h.2.2⟩
    · omega
    · exact .inr ⟨h.1, h.2.2⟩
    · omega
  · rintro (h | h)
    exacts [.inl (.inl ⟨h.1, hy, h.2⟩), .inr (.inl ⟨h.1, hx, h.2⟩)]

/-- After each step the rim is a cycle. -/
lemma rim_adj (s : ℕ → Fin 4) (k : ℕ) (i : Fin 4) :
    (tube s).Adj (rim s k i) (rim s k (i + 1)) := by
  induction k with
  | zero =>
    simp only [rim]
    rw [tube_adj_base (by omega) (by omega)]
    revert i
    decide
  | succ k ih =>
    by_cases h1 : i = s k
    · have h2 : i + 1 ≠ s k := by omega
      rw [rim_succ_of_ne h2, h1, rim_succ_self]
      exact (adj_new (by omega)).symm
    · rw [rim_succ_of_ne h1]
      by_cases h2 : i + 1 = s k
      · rw [h2, rim_succ_self]
        exact adj_new (by omega)
      · rw [rim_succ_of_ne h2]
        exact ih

/-! ## Words -/

/-- The positions of the steps for a word, if the marker is at `p`. The letter `0` is `false` and the
letter `1` is `true`. -/
def steps : Fin 4 → List Bool → List (Fin 4)
  | _, [] => []
  | p, false :: v => (p + 1) :: steps (p + 1) v
  | p, true :: v => p :: (p + 1) :: steps (p + 1) v

/-- The positions of the steps for the finite word `v`. Later positions do not matter. -/
def pos (v : List Bool) (k : ℕ) : Fin 4 := (steps 0 v).getD k 0

/-- The number of steps for the finite word `v`. -/
def numSteps (v : List Bool) : ℕ := (steps 0 v).length

/-- The number of vertices of `J(v)`. The vertices are the numbers smaller than `size v`. -/
def size (v : List Bool) : ℕ := 5 + numSteps v

/-- The position of the marker after the word `v`. Every letter moves it by one. -/
def marker (p : Fin 4) (v : List Bool) : Fin 4 := v.foldl (fun q _ => q + 1) p

lemma steps_append (p : Fin 4) (v y : List Bool) :
    steps p (v ++ y) = steps p v ++ steps (marker p v) y := by
  induction v generalizing p with
  | nil => rfl
  | cons b v ih => cases b <;> simp [steps, marker, ih]

lemma length_le_numSteps (v : List Bool) : v.length ≤ numSteps v := by
  have : ∀ p, v.length ≤ (steps p v).length := by
    induction v with
    | nil => simp
    | cons b v ih =>
      intro p
      have := ih (p + 1)
      cases b <;> simp only [steps, List.length_cons] <;> omega
  exact this 0

lemma numSteps_append_le (v y : List Bool) : numSteps v + y.length ≤ numSteps (v ++ y) := by
  have : ∀ p, y.length ≤ (steps p y).length := by
    induction y with
    | nil => simp
    | cons b v ih =>
      intro p
      have := ih (p + 1)
      cases b <;> simp only [steps, List.length_cons] <;> omega
  unfold numSteps
  rw [steps_append, List.length_append]
  have := this (marker 0 v)
  omega

lemma pos_append_left {v : List Bool} (y : List Bool) {k : ℕ} (hk : k < numSteps v) :
    pos (v ++ y) k = pos v k := by
  unfold pos
  rw [steps_append, List.getD_append _ _ _ _ hk]

lemma pos_append_right (v y : List Bool) (k : ℕ) :
    pos (v ++ y) (numSteps v + k) = (steps (marker 0 v) y).getD k 0 := by
  unfold pos numSteps
  rw [steps_append, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- The first `n` steps move on: a step at `q` is followed by a step at `q` or `q + 1`, and later there is
a step at `q + 1`, unless it is the last step. -/
def Rolls (s : ℕ → Fin 4) (n : ℕ) : Prop :=
  ∀ k, k + 1 < n → (s (k + 1) = s k ∨ s (k + 1) = s k + 1) ∧ ∃ j, k < j ∧ j < n ∧ s j = s k + 1

lemma rolls_cons {a : Fin 4} {l : List (Fin 4)} (h : Rolls (fun k => l.getD k 0) l.length)
    (h0 : l ≠ [] → (l.getD 0 0 = a ∨ l.getD 0 0 = a + 1) ∧ ∃ j < l.length, l.getD j 0 = a + 1) :
    Rolls (fun k => (a :: l).getD k 0) (a :: l).length := by
  intro k hk
  rw [List.length_cons] at hk
  cases k with
  | zero =>
    obtain ⟨h1, j, hj, h2⟩ := h0 (by rintro rfl; exact absurd hk (by simp))
    exact ⟨h1, j + 1, by omega, by simpa using hj, h2⟩
  | succ k =>
    obtain ⟨h1, j, hj, hj', h2⟩ := h k (by omega)
    exact ⟨h1, j + 1, by omega, by simpa using hj', h2⟩

lemma rolls_steps (v : List Bool) (p : Fin 4) :
    Rolls (fun k => (p :: steps p v).getD k 0) (p :: steps p v).length := by
  induction v generalizing p with
  | nil => intro k hk; simp [steps] at hk
  | cons b v ih =>
    have h1 := rolls_cons (a := p) (ih (p + 1)) fun _ => ⟨.inr rfl, 0, by simp, rfl⟩
    cases b
    · exact h1
    · exact rolls_cons h1 fun _ => ⟨.inl rfl, 1, Nat.succ_lt_succ (Nat.succ_pos _), rfl⟩

lemma rolls_pos (v : List Bool) : Rolls (pos v) (numSteps v) := by
  cases v with
  | nil => intro k hk; simp [numSteps, steps] at hk
  | cons b v =>
    cases b
    · exact rolls_steps v 1
    · exact rolls_cons (rolls_steps v 1) fun _ => ⟨.inr rfl, 0, by simp, rfl⟩

/-! ## The later vertices (Lemma 3(4)) -/

lemma connected_interval {G : SimpleGraph ℕ} {a b : ℕ} (hab : a < b)
    (h : ∀ i, a ≤ i → i + 1 < b → G.Adj i (i + 1)) :
    (G.induce {x | a ≤ x ∧ x < b}).Connected := by
  induction b, hab using Nat.le_induction with
  | base =>
    have e : {x | a ≤ x ∧ x < a.succ} = {a} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      omega
    rw [e]
    exact connected_singleton a
  | succ b hab ih =>
    have hab : a < b := hab
    have h1 := connected_insert (ih fun i h1 h2 => h i h1 (by omega)) (a := b) (b := b - 1)
      ⟨by omega, by omega⟩ (by
        have := h (b - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact this.symm)
    have e : {x | a ≤ x ∧ x < b + 1} = insert b {x | a ≤ x ∧ x < b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      omega
    rw [e]
    exact h1

/-- The new vertices of two consecutive steps are adjacent. -/
lemma adj_consecutive {k n : ℕ} (hs : Rolls s n) (hk : k + 1 < n) :
    (tube s).Adj (5 + k) (5 + (k + 1)) := by
  have h1 : s k ≠ s (k + 1) + 2 := by
    rcases (hs k hk).1 with h | h <;> rw [h] <;> omega
  have := adj_new (s := s) h1
  rwa [rim_succ_self] at this

/-- The vertices added after `k` steps induce a connected graph. -/
lemma connected_later {k n : ℕ} (hs : Rolls s n) (hk : k < n) :
    ((tube s).induce {x | 5 + k ≤ x ∧ x < 5 + n}).Connected := by
  refine connected_interval (by omega) fun i h1 h2 => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
  exact adj_consecutive hs (by omega)

/-- Every rim vertex after `k` steps has a neighbour among the vertices added later. -/
lemma exists_later_adj {k n : ℕ} (hs : Rolls s n) (hk : k + 1 < n) (i : Fin 4) :
    ∃ x, 5 + k ≤ x ∧ x < 5 + n ∧ (tube s).Adj (rim s k i) x := by
  by_cases hi : i = s k + 2
  · have h1 : ∃ j, k < j ∧ j < n ∧ s j = s k + 1 := (hs k hk).2
    obtain ⟨hj1, hj2, hj3⟩ := Nat.find_spec h1
    have hmin := fun m => Nat.find_min h1 (m := m)
    set j := Nat.find h1
    -- until step `j` all steps are at `s k`
    have h2 : ∀ m, k ≤ m → m < j → s m = s k := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ m hm ih =>
        intro hmj
        have h3 := ih (by omega)
        rcases (hs m (by omega)).1 with h | h
        · rw [h, h3]
        · exact absurd ⟨by omega, by omega, by rw [h, h3]⟩ (hmin (m + 1) hmj)
    have h3 : ∀ m, k ≤ m → m ≤ j → rim s m i = rim s k i := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ m hm ih =>
        intro hmj
        rw [rim_succ_of_ne (by rw [h2 m hm (by omega)]; omega), ih (by omega)]
    refine ⟨5 + j, by omega, by omega, ?_⟩
    rw [← h3 j (by omega) le_rfl]
    exact adj_new (by rw [hj3]; omega)
  · exact ⟨5 + k, le_rfl, by omega, adj_new hi⟩

/-- The vertices that are not on the rim after `k` steps. -/
def inner (s : ℕ → Fin 4) (k : ℕ) : Set ℕ := {x | x < 5 + k ∧ ∀ i, x ≠ rim s k i}

lemma inner_zero : inner s 0 = {4} := by
  ext x
  simp only [inner, rim, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    exact h2 ⟨x, by omega⟩ rfl
  · rintro rfl
    exact ⟨by omega, fun i => by omega⟩

lemma inner_succ (s : ℕ → Fin 4) (k : ℕ) : inner s (k + 1) = insert (rim s k (s k)) (inner s k) := by
  ext x
  simp only [inner, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 (s k)
    rw [rim_succ_self] at h3
    by_cases h : x = rim s k (s k)
    · exact .inl h
    · refine .inr ⟨by omega, fun i => ?_⟩
      by_cases hi : i = s k
      · rwa [hi]
      · rw [← rim_succ_of_ne hi]; exact h2 i
  · rintro (rfl | ⟨h1, h2⟩)
    · have := rim_lt s k (s k)
      refine ⟨by omega, fun i => ?_⟩
      by_cases hi : i = s k
      · rw [hi, rim_succ_self]; omega
      · rw [rim_succ_of_ne hi]; exact fun h => hi (rim_injective s k h).symm
    · refine ⟨by omega, fun i => ?_⟩
      by_cases hi : i = s k
      · rw [hi, rim_succ_self]; omega
      · rw [rim_succ_of_ne hi]; exact h2 i

/-- The inner vertices induce a connected graph, and every rim vertex has an inner neighbour. -/
lemma connected_inner (s : ℕ → Fin 4) (k : ℕ) : ((tube s).induce (inner s k)).Connected ∧
    ∀ i, ∃ x ∈ inner s k, (tube s).Adj (rim s k i) x := by
  induction k with
  | zero =>
    rw [inner_zero]
    refine ⟨connected_singleton 4, fun i => ⟨4, rfl, ?_⟩⟩
    have hi : (i : ℕ) < 4 := i.2
    exact (tube_adj_base (x := i) (by omega) (by omega)).2 (.inl ⟨hi, .inl rfl⟩)
  | succ k ih =>
    rw [inner_succ]
    obtain ⟨x, hx, h⟩ := ih.2 (s k)
    refine ⟨connected_insert ih.1 hx h, fun i => ?_⟩
    by_cases hi : i = s k
    · rw [hi, rim_succ_self]
      exact ⟨_, .inl rfl, (adj_new (by omega)).symm⟩
    · rw [rim_succ_of_ne hi]
      obtain ⟨x, hx, h⟩ := ih.2 i
      exact ⟨x, .inr hx, h⟩

/-! ## Embeddings of partial tubes -/

/-- `φ` embeds the part of the tube on the vertices smaller than `N` in `G`. Values at larger numbers do
not matter. -/
structure Emb {V : Type*} (s : ℕ → Fin 4) (N : ℕ) (G : SimpleGraph V) (φ : ℕ → V) : Prop where
  inj : ∀ x y, x < N → y < N → φ x = φ y → x = y
  adj : ∀ x y, x < N → y < N → (tube s).Adj x y → G.Adj (φ x) (φ y)

variable {V : Type*} {G : SimpleGraph V} {φ : ℕ → V}

lemma Emb.mono {N M : ℕ} (h : Emb s N G φ) (hM : M ≤ N) : Emb s M G φ :=
  ⟨fun x y hx hy => h.inj x y (by omega) (by omega), fun x y hx hy => h.adj x y (by omega) (by omega)⟩

lemma Emb.congr {k : ℕ} {ψ : ℕ → V} (h : Emb s (5 + k) G φ) (hs : ∀ j < k, s j = s' j)
    (hφ : ∀ x < 5 + k, φ x = ψ x) : Emb s' (5 + k) G ψ := by
  refine ⟨fun x y hx hy hxy => h.inj x y hx hy ?_, fun x y hx hy hxy => ?_⟩
  · rw [hφ x hx, hφ y hy, hxy]
  · rw [← hφ x hx, ← hφ y hy]
    exact h.adj x y hx hy ((tube_congr hs hx hy).2 hxy)

lemma connected_image_on {W : Type*} {H : SimpleGraph W} {f : W → V} {S : Set W}
    (hS : (H.induce S).Connected) (h : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → G.Adj (f x) (f y)) :
    (G.induce (f '' S)).Connected := by
  rw [connected_iff_cut] at hS ⊢
  refine ⟨hS.1.image _, ?_⟩
  rintro A ⟨_, ⟨a, ha, rfl⟩, haA⟩ ⟨_, ⟨b, hb, rfl⟩, hbA⟩
  obtain ⟨c, hc, hcA, d, hd, hdA, hcd⟩ := hS.2 (f ⁻¹' A) ⟨a, ha, haA⟩ ⟨b, hb, hbA⟩
  exact ⟨_, ⟨c, hc, rfl⟩, hcA, _, ⟨d, hd, rfl⟩, hdA, h _ hc _ hd hcd⟩

end LeastPlanarUniversal
