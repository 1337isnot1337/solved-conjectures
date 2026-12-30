import Conjectures.LeastPlanarUniversal.Tube

/-!
# Splits of a tube (Lemma 5)

Let `X` be a set of vertices of a tube. `slack s k X` is twice the number of edges with an end in `X`,
minus `6 |X|`, for the partial tube after `k` steps. A new vertex in `X` does not change it. A new vertex
outside `X` raises it by twice the number of its neighbours in `X`. So the slack never falls, and
`bound_le_slack` gives a lower bound that depends only on which rim vertices are in `X`. This replaces the
argument on faces in the written proof.
-/

namespace LeastPlanarUniversal

open SimpleGraph Finset

/-- The part of `X` that exists after `k` steps. -/
noncomputable def part (k : ℕ) (X : Finset ℕ) : Finset ℕ := (range (5 + k)).filter (· ∈ X)

/-- The part of the complement of `X` that exists after `k` steps. -/
noncomputable def rest (k : ℕ) (X : Finset ℕ) : Finset ℕ := (range (5 + k)).filter (· ∉ X)

/-- Twice the number of edges that meet `X`, minus `6 |X|`, after `k` steps. -/
noncomputable def slack (s : ℕ → Fin 4) (k : ℕ) (X : Finset ℕ) : ℤ :=
  inc (tube s) (part k X) (part k X) + 2 * inc (tube s) (part k X) (rest k X) - 6 * (part k X).card

/-- The number of neighbours in `X` of the vertex that is added in step `k`. -/
noncomputable def back (s : ℕ → Fin 4) (k : ℕ) (X : Finset ℕ) : ℕ :=
  (univ.filter fun i => i ≠ s k + 2 ∧ rim s k i ∈ X).card

variable {s : ℕ → Fin 4} {X : Finset ℕ} {k n : ℕ}

lemma mem_part {x : ℕ} : x ∈ part k X ↔ x < 5 + k ∧ x ∈ X := by simp [part]

lemma mem_rest {x : ℕ} : x ∈ rest k X ↔ x < 5 + k ∧ x ∉ X := by simp [rest]

lemma deg_new {B : Finset ℕ} (hB : ∀ x ∈ B, x < 5 + k) :
    deg (tube s) (5 + k) B = (univ.filter fun i => i ≠ s k + 2 ∧ rim s k i ∈ B).card := by
  classical
  have := card_image_of_injective (univ.filter fun i => i ≠ s k + 2 ∧ rim s k i ∈ B) (rim_injective s k)
  unfold deg
  rw [← this]
  congr 1
  ext x
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨i, hi, rfl⟩ := (adj_new_iff (hB x hx)).1 h
    exact ⟨i, ⟨hi, hx⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hx⟩, rfl⟩
    exact ⟨hx, (adj_new hi).symm⟩

lemma deg_part : deg (tube s) (5 + k) (part k X) = back s k X := by
  rw [deg_new fun x hx => (mem_part.1 hx).1]
  unfold back
  congr 1
  ext i
  simp [mem_part, rim_lt]

lemma deg_part_add_rest : deg (tube s) (5 + k) (part k X) + deg (tube s) (5 + k) (rest k X) = 3 := by
  rw [← deg_union _ (Finset.disjoint_left.2 fun x hx hx' => (mem_rest.1 hx').2 (mem_part.1 hx).2),
    deg_new (by
      intro x hx
      rcases mem_union.1 hx with h | h
      exacts [(mem_part.1 h).1, (mem_rest.1 h).1])]
  have : ∀ i, rim s k i ∈ part k X ∪ rest k X := fun i => by
    rw [mem_union, mem_part, mem_rest]
    have := rim_lt s k i
    tauto
  simp only [this, and_true]
  generalize s k = q
  revert q
  decide

lemma slack_succ_of_mem (h : 5 + k ∈ X) : slack s (k + 1) X = slack s k X := by
  have h1 : part (k + 1) X = part k X ∪ {5 + k} := by
    ext x
    simp only [mem_part, mem_union, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x = 5 + k
      exacts [.inr hx, .inl ⟨by omega, h2⟩]
    · rintro (h1 | rfl)
      exacts [⟨by omega, h1.2⟩, ⟨by omega, h⟩]
  have h2 : rest (k + 1) X = rest k X := by
    ext x
    simp only [mem_rest]
    refine and_congr_left fun hx => ?_
    have : x ≠ 5 + k := by rintro rfl; exact hx h
    omega
  have h3 : Disjoint (part k X) {5 + k} := by
    simp [mem_part]
  have h4 := deg_part_add_rest (s := s) (k := k) (X := X)
  unfold slack
  rw [h1, h2, inc_union_self h3, inc_union_left h3, inc_singleton_self, inc_comm (part k X) {5 + k},
    inc_singleton_left, inc_singleton_left, card_union_of_disjoint h3, card_singleton]
  push_cast
  omega

lemma slack_succ_of_notMem (h : 5 + k ∉ X) : slack s (k + 1) X = slack s k X + 2 * back s k X := by
  have h1 : part (k + 1) X = part k X := by
    ext x
    simp only [mem_part]
    refine and_congr_left fun hx => ?_
    have : x ≠ 5 + k := by rintro rfl; exact h hx
    omega
  have h2 : rest (k + 1) X = rest k X ∪ {5 + k} := by
    ext x
    simp only [mem_rest, mem_union, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x = 5 + k
      exacts [.inr hx, .inl ⟨by omega, h2⟩]
    · rintro (h1 | rfl)
      exacts [⟨by omega, h1.2⟩, ⟨by omega, h⟩]
  have h3 : Disjoint (rest k X) {5 + k} := by
    simp [mem_rest]
  unfold slack
  rw [h1, h2, inc_union_right _ h3, inc_comm _ {5 + k}, inc_singleton_left, deg_part]
  push_cast
  ring

lemma slack_le_succ : slack s k X ≤ slack s (k + 1) X := by
  by_cases h : 5 + k ∈ X
  · rw [slack_succ_of_mem h]
  · rw [slack_succ_of_notMem h]; omega

lemma slack_mono {j : ℕ} (h : k ≤ j) : slack s k X ≤ slack s j X :=
  monotone_nat_of_le_succ (f := fun k => slack s k X) (fun _ => slack_le_succ) h

/-- If the slack is not negative after `k` steps and not positive at the end, then a later vertex with a
neighbour in `X` is in `X`. -/
lemma mem_of_back {j : ℕ} (h0 : 0 ≤ slack s k X) (hn : slack s n X ≤ 0) (hk : k ≤ j) (hj : j < n)
    {i : Fin 4} (hi : i ≠ s j + 2) (hX : rim s j i ∈ X) : 5 + j ∈ X := by
  by_contra h
  have h1 := slack_mono (s := s) (X := X) hk
  have h2 := slack_mono (s := s) (X := X) (show j + 1 ≤ n by omega)
  rw [slack_succ_of_notMem h] at h2
  have : 0 < back s j X := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi, hX⟩⟩
  omega

/-! ## A lower bound -/

/-- The lower bound for the slack of a set that contains the rim vertices at the positions `i` with
`r i = true`. -/
def bound (r : Fin 4 → Bool) : ℤ :=
  match (univ.filter fun i => r i = true).card with
  | 0 => 2
  | 1 => 0
  | 2 => if (r 0 && r 2) || (r 1 && r 3) then -2 else -4
  | 3 => -8
  | _ => -14

lemma bound_update_true : ∀ (r : Fin 4 → Bool) (q : Fin 4),
    bound (Function.update r q true) ≤ bound r := by decide +kernel

lemma bound_update_false : ∀ (r : Fin 4 → Bool) (q : Fin 4), bound (Function.update r q false) ≤
    bound r + 2 * (univ.filter fun i => i ≠ q + 2 ∧ r i = true).card := by decide +kernel

/-- Adjacency in the wheel, as a decidable relation. -/
def wheelAdj (x y : ℕ) : Bool :=
  (x < y && (y = 4 || y = x + 1 || (x = 0 && y = 3))) ||
    (y < x && (x = 4 || x = y + 1 || (y = 0 && x = 3)))

lemma wheelAdj_iff {x y : ℕ} (hx : x < 5) (hy : y < 5) : (tube s).Adj x y ↔ wheelAdj x y = true := by
  rw [tube_adj_base hx hy]
  simp [wheelAdj, or_assoc]

lemma bound_wheel : ∀ A ∈ (range 5).powerset, A.Nonempty → bound (fun i => decide (i.1 ∈ A)) ≤
    (∑ x ∈ A, (A.filter fun y => wheelAdj x y = true).card : ℕ) +
      2 * (∑ x ∈ A, (((range 5).filter (· ∉ A)).filter fun y => wheelAdj x y = true).card : ℕ) -
        6 * A.card := by decide +kernel

lemma bound_le_slack (h : (part 0 X).Nonempty) (k : ℕ) :
    bound (fun i => decide (rim s k i ∈ X)) ≤ slack s k X := by
  induction k with
  | zero =>
    have h1 := bound_wheel (part 0 X) (mem_powerset.2 (filter_subset _ _)) h
    have e1 : (fun i : Fin 4 => decide (i.1 ∈ part 0 X)) = fun i => decide (rim s 0 i ∈ X) := by
      funext i
      have : (i : ℕ) < 5 := by omega
      exact decide_eq_decide.2 (by rw [mem_part]; exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩)
    have e2 : (range 5).filter (· ∉ part 0 X) = rest 0 X := by
      ext x
      simp only [mem_filter, mem_range, mem_part, mem_rest]
      tauto
    have e3 : ∀ B : Finset ℕ, (∀ x ∈ B, x < 5) →
        ∑ x ∈ part 0 X, (B.filter fun y => wheelAdj x y = true).card = inc (tube s) (part 0 X) B := by
      intro B hB
      classical
      refine sum_congr rfl fun x hx => ?_
      unfold deg
      congr 1
      refine filter_congr fun y hy => ?_
      exact (wheelAdj_iff (mem_part.1 hx).1 (hB y hy)).symm
    rw [e1, e2, e3 _ fun x hx => (mem_part.1 hx).1, e3 _ fun x hx => (mem_rest.1 hx).1] at h1
    exact h1
  | succ k ih =>
    have e : (fun i => decide (rim s (k + 1) i ∈ X)) =
        Function.update (fun i => decide (rim s k i ∈ X)) (s k) (decide (5 + k ∈ X)) := by
      funext i
      by_cases hi : i = s k
      · subst hi; simp [rim_succ_self]
      · simp [rim_succ_of_ne hi, hi]
    rw [e]
    by_cases hX : 5 + k ∈ X
    · rw [slack_succ_of_mem hX, decide_eq_true hX]
      exact (bound_update_true _ _).trans ih
    · rw [slack_succ_of_notMem hX, decide_eq_false hX]
      refine (bound_update_false _ _).trans ?_
      have : back s k X = (univ.filter fun i => i ≠ s k + 2 ∧ decide (rim s k i ∈ X) = true).card := by
        unfold back
        simp
      rw [this]
      omega

/-! ## Lemma 5 -/

/-- A tight set without vertices of the wheel consists of all vertices from its first one on. -/
lemma later_mem (hs : Rolls s n) (h0 : part 0 X = ∅) (hn : slack s n X ≤ 0) {j : ℕ}
    (hj : 5 + j ∈ X) {k : ℕ} (hjk : j ≤ k) (hk : k < n) : 5 + k ∈ X := by
  have h1 : slack s 0 X = 0 := by simp [slack, h0, inc_empty_left]
  induction k, hjk using Nat.le_induction with
  | base => exact hj
  | succ k hjk ih =>
    refine mem_of_back h1.ge hn (Nat.zero_le _) hk (i := s k) ?_ (by
      rw [rim_succ_self]; exact ih (by omega))
    rcases (hs k hk).1 with h | h <;> rw [h] <;> omega

lemma opposite_of_not_adj : ∀ x < 5, ∀ y < 5, x ≠ y → wheelAdj x y = false →
    ∃ i : Fin 4, x = i.1 ∧ y = (i + 2).1 := by decide

/-- **Lemma 5** for a sequence of positions. The vertices after `n ≥ 2` steps are split into three sets
`Z`, `X₁`, `X₂` such that there is no edge between the nonempty sets `X₁` and `X₂`. If both sets satisfy
`e(X) + e(X, Z) ≤ 3 |X|`, then one of them consists of the last vertex only. -/
theorem split (hs : Rolls s n) (hn : 2 ≤ n) {Z X₁ X₂ : Finset ℕ} (h1 : X₁.Nonempty)
    (h2 : X₂.Nonempty) (hZ1 : Disjoint Z X₁) (hZ2 : Disjoint Z X₂) (h12 : Disjoint X₁ X₂)
    (hU : Z ∪ X₁ ∪ X₂ = range (5 + n)) (he : ∀ x ∈ X₁, ∀ y ∈ X₂, ¬ (tube s).Adj x y)
    (t1 : inc (tube s) X₁ X₁ + 2 * inc (tube s) X₁ Z ≤ 6 * X₁.card)
    (t2 : inc (tube s) X₂ X₂ + 2 * inc (tube s) X₂ Z ≤ 6 * X₂.card) :
    X₁ = {4 + n} ∨ X₂ = {4 + n} := by
  have hlt : ∀ x, x ∈ Z ∪ X₁ ∪ X₂ → x < 5 + n := fun x hx => by rwa [hU, mem_range] at hx
  -- both sets are tight
  have tight : ∀ {X Y : Finset ℕ}, Z ∪ X ∪ Y = range (5 + n) → Disjoint Z X → Disjoint X Y →
      Disjoint Z Y → (∀ x ∈ X, ∀ y ∈ Y, ¬ (tube s).Adj x y) →
      inc (tube s) X X + 2 * inc (tube s) X Z ≤ 6 * X.card → slack s n X ≤ 0 := by
    intro X Y hU hZX hXY hZY he t
    have e1 : part n X = X := by
      ext x
      rw [mem_part, ← mem_range, ← hU]
      simp only [mem_union]
      tauto
    have e2 : rest n X = Z ∪ Y := by
      ext x
      rw [mem_rest, ← mem_range, ← hU]
      simp only [mem_union]
      constructor
      · tauto
      · rintro (h | h)
        exacts [⟨.inl (.inl h), Finset.disjoint_left.1 hZX h⟩,
          ⟨.inr h, Finset.disjoint_right.1 hXY h⟩]
    have e3 : inc (tube s) X Y = 0 := by
      classical
      exact sum_eq_zero fun x hx => card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy => he x hx y hy)
    unfold slack
    rw [e1, e2, inc_union_right _ hZY, e3]
    omega
  have g1 := tight hU hZ1 h12 hZ2 he t1
  have hU' : Z ∪ X₂ ∪ X₁ = range (5 + n) := by rw [← hU, union_right_comm]
  have g2 := tight hU' hZ2 h12.symm hZ1 (fun x hx y hy h => he y hy x hx h.symm) t2
  clear tight t1 t2
  -- one of the sets has no vertex of the wheel
  have free : ∀ {X Y : Finset ℕ}, X.Nonempty → (∀ x ∈ X, x < 5 + n) → (part 0 Y).Nonempty →
      Disjoint X Y → (∀ x ∈ X, ∀ y ∈ Y, ¬ (tube s).Adj x y) → slack s n X ≤ 0 → slack s n Y ≤ 0 →
      part 0 X = ∅ → X = {4 + n} := by
    intro X Y hX hXn hY hXY he gX gY h0
    have h5 : ∀ x ∈ X, 5 ≤ x := fun x hx => by
      by_contra h
      have : x ∈ part 0 X := mem_part.2 ⟨by omega, hx⟩
      rw [h0] at this
      simp at this
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (h5 _ (min'_mem X hX))
    have hjX : 5 + j ∈ X := hj ▸ min'_mem X hX
    have hjn := hXn _ hjX
    by_cases hj' : j + 1 < n
    · exfalso
      have hr : ∀ i, rim s j i ∉ Y := by
        intro i hi
        obtain ⟨x, hx1, hx2, h⟩ := exists_later_adj hs hj' i
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ x by omega)
        exact he _ (later_mem hs h0 gX hjX (k := l) (by omega) (by omega)) _ hi h.symm
      have h3 := bound_le_slack (s := s) hY j
      simp only [hr, decide_false] at h3
      have h4 : bound (fun _ => false) = 2 := by decide
      have h5 := slack_mono (s := s) (X := Y) (show j ≤ n by omega)
      omega
    · refine eq_singleton_iff_unique_mem.2 ⟨by convert hjX using 1; omega, fun x hx => ?_⟩
      have h3 := min'_le X x hx
      have h4 := hXn x hx
      omega
  by_cases b1 : part 0 X₁ = ∅
  · by_cases b2 : part 0 X₂ = ∅
    · exfalso
      have last : ∀ {X : Finset ℕ}, X.Nonempty → (∀ x ∈ X, x < 5 + n) → part 0 X = ∅ →
          slack s n X ≤ 0 → 5 + (n - 1) ∈ X := by
        rintro X ⟨x, hx⟩ hXn h0 g
        have : 5 ≤ x := by
          by_contra h
          have : x ∈ part 0 X := mem_part.2 ⟨by omega, hx⟩
          rw [h0] at this
          simp at this
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le this
        have := hXn _ hx
        exact later_mem hs h0 g hx (by omega) (by omega)
      exact Finset.disjoint_left.1 h12
        (last h1 (fun x hx => hlt x (by simp [hx])) b1 g1)
        (last h2 (fun x hx => hlt x (by simp [hx])) b2 g2)
    · exact .inl (free h1 (fun x hx => hlt x (by simp [hx])) (nonempty_iff_ne_empty.2 b2) h12 he g1 g2 b1)
  by_cases b2 : part 0 X₂ = ∅
  · exact .inr (free h2 (fun x hx => hlt x (by simp [hx])) (nonempty_iff_ne_empty.2 b1) h12.symm
      (fun x hx y hy h => he y hy x hx h.symm) g2 g1 b2)
  -- both sets contain one vertex of the wheel, and these are opposite
  exfalso
  have opp : ∀ x ∈ part 0 X₁, ∀ y ∈ part 0 X₂, ∃ i : Fin 4, x = i.1 ∧ y = (i + 2).1 := by
    intro x hx y hy
    obtain ⟨hx, hx'⟩ := mem_part.1 hx
    obtain ⟨hy, hy'⟩ := mem_part.1 hy
    refine opposite_of_not_adj x hx y hy (fun h => Finset.disjoint_left.1 h12 hx' (h ▸ hy')) ?_
    have := he x hx' y hy'
    rwa [wheelAdj_iff hx hy, Bool.not_eq_true] at this
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 b1
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 b2
  obtain ⟨q, rfl, rfl⟩ := opp x hx y hy
  have p1 : ∀ i, rim s 0 i ∈ X₁ ↔ i = q := by
    intro i
    constructor
    · intro h
      obtain ⟨l, h3, h4⟩ := opp i (mem_part.2 ⟨by omega, h⟩) _ hy
      have := Fin.ext h3
      have := Fin.ext h4
      omega
    · rintro rfl; exact (mem_part.1 hx).2
  have p2 : ∀ i, rim s 0 i ∈ X₂ ↔ i = q + 2 := by
    intro i
    constructor
    · intro h
      obtain ⟨l, h3, h4⟩ := opp _ hx i (mem_part.2 ⟨by omega, h⟩)
      have := Fin.ext h3
      have := Fin.ext h4
      omega
    · rintro rfl; exact (mem_part.1 hy).2
  have b0 : ∀ q : Fin 4, bound (fun i => decide (i = q)) = 0 := by decide
  have z1 : 0 ≤ slack s 0 X₁ := by
    have := bound_le_slack (s := s) ⟨_, hx⟩ 0
    simpa only [p1, b0] using this
  have z2 : 0 ≤ slack s 0 X₂ := by
    have := bound_le_slack (s := s) ⟨_, hy⟩ 0
    simpa only [p2, b0] using this
  have key : ∀ k ≤ n, (∀ i, rim s k i ∈ X₁ ↔ i = q) ∧ (∀ i, rim s k i ∈ X₂ ↔ i = q + 2) ∧
      ∀ j < k, s j = q ∨ s j = q + 2 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨p1, p2, fun j hj => absurd hj (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨q1, q2, q3⟩ := ih (by omega)
      have m1 : q ≠ s k + 2 → 5 + k ∈ X₁ := fun h =>
        mem_of_back z1 g1 (Nat.zero_le _) (by omega) h ((q1 q).2 rfl)
      have m2 : q + 2 ≠ s k + 2 → 5 + k ∈ X₂ := fun h =>
        mem_of_back z2 g2 (Nat.zero_le _) (by omega) h ((q2 (q + 2)).2 rfl)
      have hsk : s k = q ∨ s k = q + 2 := by
        by_contra! h
        exact Finset.disjoint_left.1 h12 (m1 (by omega)) (m2 (by omega))
      refine ⟨fun i => ?_, fun i => ?_, fun j hj => ?_⟩
      · by_cases hi : i = s k
        · rw [hi, rim_succ_self]
          rcases hsk with h | h
          · exact ⟨fun _ => h, fun _ => m1 (by omega)⟩
          · exact ⟨fun h' => absurd (m2 (by omega)) (Finset.disjoint_left.1 h12 h'), fun h' => by omega⟩
        · rw [rim_succ_of_ne hi]; exact q1 i
      · by_cases hi : i = s k
        · rw [hi, rim_succ_self]
          rcases hsk with h | h
          · exact ⟨fun h' => absurd h' (Finset.disjoint_left.1 h12 (m1 (by omega))), fun h' => by omega⟩
          · exact ⟨fun _ => h, fun _ => m2 (by omega)⟩
        · rw [rim_succ_of_ne hi]; exact q2 i
      · rcases Nat.lt_or_ge j k with h | h
        · exact q3 j h
        · obtain rfl : j = k := by omega
          exact hsk
  obtain ⟨-, -, hq⟩ := key n le_rfl
  obtain ⟨j, -, hj, h3⟩ := (hs 0 (by omega)).2
  have h4 := hq 0 (by omega)
  have h5 := hq j hj
  omega

end LeastPlanarUniversal
