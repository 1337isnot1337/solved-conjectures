import Conjectures.LeastPlanarUniversal.Tube

/-!
# Continuations of a tube in a planar graph (Lemma 4)

The written proof uses the faces of a drawing of the partial tube. Here every case gives a `K₃,₃` minor.
The three connected sets are the inner part of the partial tube, one new vertex, and the set of the
vertices added later in one of the two tubes. The three single vertices are rim vertices.
-/

namespace LeastPlanarUniversal

open SimpleGraph KrillMinorClass

variable {V : Type*} {G : SimpleGraph V}

/-- Three connected sets and three vertices that give a `K₃,₃` minor. -/
lemma isMinor_K33 {A : Fin 3 → Set V} {t : Fin 3 → V} (hA : ∀ i, (G.induce (A i)).Connected)
    (hd : ∀ i j, i < j → Disjoint (A i) (A j)) (ht : Function.Injective t) (htA : ∀ i j, t j ∉ A i)
    (h : ∀ i j, ∃ a ∈ A i, G.Adj (t j) a) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  refine ⟨Sum.elim A fun j => {t j}, ⟨?_, ?_, ?_⟩⟩
  · rintro (i | i)
    exacts [hA i, connected_singleton _]
  · rintro (i | i) (j | j) hij
    · have hij : i ≠ j := fun h => hij (h ▸ rfl)
      rcases hij.lt_or_gt with h | h
      exacts [hd _ _ h, (hd _ _ h).symm]
    · simpa using htA i j
    · simpa using htA j i
    · simpa using fun h => hij (congrArg _ (ht h))
  · rintro (i | i) (j | j) hij
    · simp at hij
    · obtain ⟨a, ha, h⟩ := h i j
      exact ⟨a, ha, _, rfl, h.symm⟩
    · obtain ⟨a, ha, h⟩ := h j i
      exact ⟨_, rfl, a, ha, h⟩
    · simp at hij

/-- Two tubes in a graph without a `K₃,₃` minor that agree up to some step agree in the next step, if
their next positions are not opposite and the first tube has at least two more steps. -/
lemma step_unique (hG : MinorFree G) {s₁ s₂ : ℕ → Fin 4} {n₁ n₂ k : ℕ} {φ₁ φ₂ : ℕ → V}
    (h₁ : Emb s₁ (5 + n₁) G φ₁) (h₂ : Emb s₂ (5 + n₂) G φ₂) (w₁ : Rolls s₁ n₁)
    (hk₁ : k + 2 < n₁) (hk₂ : k < n₂) (hs : ∀ j < k, s₁ j = s₂ j) (hφ : ∀ x < 5 + k, φ₁ x = φ₂ x)
    (hq : s₁ k ≠ s₂ k + 2) : φ₁ (5 + k) = φ₂ (5 + k) ∧ s₁ k = s₂ k := by
  have hrim : rim s₂ k = rim s₁ k := (rim_congr hs).symm
  have hrl := rim_lt s₁ k
  let t : Fin 4 → V := fun i => φ₁ (rim s₁ k i)
  have ht : ∀ i j, t i = t j → i = j := fun i j h =>
    rim_injective s₁ k (h₁.inj _ _ (by have := hrl i; omega) (by have := hrl j; omega) h)
  -- the three kinds of connected sets
  let M : Set V := φ₁ '' inner s₁ k
  let R : ℕ → Set V := fun a => φ₁ '' {x | 5 + a ≤ x ∧ x < 5 + n₁}
  have hM : (G.induce M).Connected := connected_image_on (connected_inner s₁ k).1
    fun x hx y hy => h₁.adj x y (by have := hx.1; omega) (by have := hy.1; omega)
  have hR : ∀ a < n₁, (G.induce (R a)).Connected := fun a ha =>
    connected_image_on (connected_later w₁ ha) fun x hx y hy => h₁.adj x y hx.2 hy.2
  have hMt : ∀ i, ∃ a ∈ M, G.Adj (t i) a := by
    intro i
    obtain ⟨x, hx, h⟩ := (connected_inner s₁ k).2 i
    exact ⟨_, ⟨x, hx, rfl⟩, h₁.adj _ _ (by have := hrl i; omega) (by have := hx.1; omega) h⟩
  have htM : ∀ i, t i ∉ M := by
    rintro i ⟨x, hx, h⟩
    exact hx.2 i (h₁.inj _ _ (by have := hx.1; omega) (by have := hrl i; omega) h)
  have htR : ∀ i a, k ≤ a → t i ∉ R a := by
    rintro i a ha ⟨x, hx, h⟩
    have := h₁.inj _ _ hx.2 (by have := hrl i; omega) h
    have := hrl i
    have := hx.1
    omega
  have hRM : ∀ a, k ≤ a → Disjoint (R a) M := by
    intro a ha
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    have := h₁.inj _ _ (by have := hy.1; omega) hx.2 h
    have := hx.1
    have := hy.1
    omega
  -- the new vertices
  have h1t : ∀ i, i ≠ s₁ k + 2 → G.Adj (t i) (φ₁ (5 + k)) := fun i hi =>
    h₁.adj _ _ (by have := hrl i; omega) (by omega) (adj_new hi)
  have h2t : ∀ i, i ≠ s₂ k + 2 → G.Adj (t i) (φ₂ (5 + k)) := fun i hi => by
    have h := h₂.adj _ _ (by have := rim_lt s₂ k i; omega) (by omega) (adj_new hi)
    rwa [hrim, ← hφ _ (hrl i)] at h
  have h1M : φ₁ (5 + k) ∉ M := by
    rintro ⟨x, hx, h⟩
    have := h₁.inj _ _ (by have := hx.1; omega) (by omega) h
    have := hx.1
    omega
  have h2M : φ₂ (5 + k) ∉ M := by
    rintro ⟨x, hx, h⟩
    rw [hφ x hx.1] at h
    have := h₂.inj _ _ (by have := hx.1; omega) (by omega) h
    have := hx.1
    omega
  have h1t' : ∀ i, t i ≠ φ₁ (5 + k) := fun i h => by
    have := h₁.inj _ _ (by have := hrl i; omega) (by omega) h
    have := hrl i
    omega
  have h2t' : ∀ i, t i ≠ φ₂ (5 + k) := fun i h => by
    have h : φ₁ (rim s₁ k i) = _ := h
    rw [hφ _ (hrl i)] at h
    have := h₂.inj _ _ (by have := hrl i; omega) (by omega) h
    have := hrl i
    omega
  have h1R : φ₁ (5 + k) ∉ R (k + 1) := by
    rintro ⟨x, hx, h⟩
    have := h₁.inj _ _ hx.2 (by omega) h
    have := hx.1
    omega
  have hRt : ∀ i, ∃ a ∈ R k, G.Adj (t i) a := by
    intro i
    obtain ⟨x, hx1, hx2, h⟩ := exists_later_adj w₁ (k := k) (by omega) i
    exact ⟨_, ⟨x, ⟨hx1, hx2⟩, rfl⟩, h₁.adj _ _ (by have := hrl i; omega) hx2 h⟩
  have hR't : ∀ i, i ≠ s₁ k → ∃ a ∈ R (k + 1), G.Adj (t i) a := by
    intro i hi
    obtain ⟨x, hx1, hx2, h⟩ := exists_later_adj w₁ (k := k + 1) (by omega) i
    rw [rim_succ_of_ne hi] at h
    exact ⟨_, ⟨x, ⟨hx1, hx2⟩, rfl⟩, h₁.adj _ _ (by have := hrl i; omega) hx2 h⟩
  -- a `K₃,₃` minor from a set `R a`, a vertex `v`, the set `M`, and the rim without position `q + 2`
  have fin : ∀ (a : ℕ) (v : V) (q : Fin 4), k ≤ a → a < n₁ → v ∉ R a → v ∉ M → (∀ i, t i ≠ v) →
      (∀ i, i ≠ q + 2 → G.Adj (t i) v) → (∀ i, i ≠ q + 2 → ∃ b ∈ R a, G.Adj (t i) b) → False := by
    intro a v q ha ha' hvR hvM hvt hv hRa
    have hne : ∀ j : Fin 3, (![q, q + 1, q + 3] j) ≠ q + 2 := by
      clear * -
      revert q
      decide
    have hinj : Function.Injective ![q, q + 1, q + 3] := by
      clear * -
      revert q
      decide
    refine hG.2 (isMinor_K33 (A := ![R a, {v}, M]) (t := fun j => t (![q, q + 1, q + 3] j)) ?_ ?_ ?_ ?_ ?_)
    · intro i
      fin_cases i
      exacts [hR a ha', connected_singleton v, hM]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | exact Set.disjoint_singleton_right.2 hvR
        | exact hRM a ha
        | exact Set.disjoint_singleton_left.2 hvM
    · exact fun i j hij => hinj (ht _ _ hij)
    · intro i j
      fin_cases i
      exacts [htR _ a ha, hvt _, htM _]
    · intro i j
      fin_cases i
      exacts [hRa _ (hne j), ⟨v, rfl, hv _ (hne j)⟩, hMt _]
  have heq : φ₁ (5 + k) = φ₂ (5 + k) := by
    by_contra hne
    by_cases h : φ₂ (5 + k) ∈ R k
    · refine fin (k + 1) (φ₁ (5 + k)) (s₁ k) (by omega) (by omega) h1R h1M h1t' h1t fun i _ => ?_
      by_cases hi : i = s₁ k
      · refine ⟨φ₂ (5 + k), ?_, h2t i (hi ▸ hq)⟩
        obtain ⟨x, hx, hx'⟩ := h
        refine ⟨x, ⟨?_, hx.2⟩, hx'⟩
        have : x ≠ 5 + k := by rintro rfl; exact hne hx'
        have := hx.1
        omega
      · exact hR't i hi
    · exact fin k (φ₂ (5 + k)) (s₂ k) le_rfl (by omega) h h2M h2t' h2t fun i _ => hRt i
  refine ⟨heq, ?_⟩
  by_contra hne
  refine fin (k + 1) (φ₁ (5 + k)) (s₁ k + 2) (by omega) (by omega) h1R h1M h1t' (fun i _ => ?_)
    fun i hi => hR't i (by omega)
  by_cases hi : i = s₁ k + 2
  · rw [heq]
    exact h2t i (by omega)
  · exact h1t i hi

/-- The next letter of a tube in a planar graph is determined if two more letters follow. -/
lemma letter_unique (hG : MinorFree G) {u y₁ y₂ : List Bool} {b₁ b₂ : Bool} {φ₁ φ₂ : ℕ → V}
    (h₁ : Emb (pos (u ++ b₁ :: y₁)) (size (u ++ b₁ :: y₁)) G φ₁)
    (h₂ : Emb (pos (u ++ b₂ :: y₂)) (size (u ++ b₂ :: y₂)) G φ₂) (hy₁ : 2 ≤ y₁.length)
    (hφ : ∀ x < size u, φ₁ x = φ₂ x) :
    b₁ = b₂ ∧ ∀ x < size (u ++ [b₁]), φ₁ x = φ₂ x := by
  set k := numSteps u with hk
  set m := marker 0 u
  have hp : ∀ b y, pos (u ++ b :: y) k = if b then m else m + 1 := by
    intro b y
    have := pos_append_right u (b :: y) 0
    rw [add_zero] at this
    rw [hk, this]
    cases b <;> rfl
  have hp' : ∀ y, pos (u ++ true :: y) (k + 1) = m + 1 := fun y => pos_append_right u (true :: y) 1
  have hs : ∀ j < k, pos (u ++ b₁ :: y₁) j = pos (u ++ b₂ :: y₂) j := fun j hj => by
    rw [pos_append_left _ hj, pos_append_left _ hj]
  have hn : ∀ b y, numSteps (u ++ b :: y) = k + (if b then 2 else 1) + (steps (m + 1) y).length := by
    intro b y
    unfold numSteps
    rw [steps_append, List.length_append]
    cases b <;> simp [steps, hk, m, numSteps] <;> omega
  have hl : 2 ≤ (steps (m + 1) y₁).length := by
    have : ∀ p, y₁.length ≤ (steps p y₁).length := by
      clear * -
      induction y₁ with
      | nil => simp
      | cons b v ih =>
        intro p
        have := ih (p + 1)
        cases b <;> simp only [steps, List.length_cons] <;> omega
    exact hy₁.trans (this _)
  have w₁ := rolls_pos (u ++ b₁ :: y₁)
  have hm : ∀ m : Fin 4, m ≠ m + 2 ∧ m + 1 ≠ m + 1 + 2 ∧ m ≠ m + 1 + 2 ∧ m + 1 ≠ m + 2 := by decide
  have h1 := hn b₁ y₁
  have h2 := hn b₂ y₂
  obtain ⟨e1, e2⟩ := step_unique hG h₁ h₂ w₁ (k := k) (by rw [h1]; split_ifs <;> omega)
    (by rw [h2]; split_ifs <;> omega) hs hφ (by
      rw [hp, hp]
      have := hm m
      split_ifs
      exacts [this.1, this.2.2.1, this.2.2.2, this.2.1])
  rw [hp, hp] at e2
  obtain rfl : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> first
      | rfl
      | (simp at e2)
  refine ⟨rfl, ?_⟩
  have hφ' : ∀ x < 5 + (k + 1), φ₁ x = φ₂ x := fun x hx => by
    rcases Nat.lt_or_ge x (5 + k) with h | h
    · exact hφ x h
    · obtain rfl : x = 5 + k := by omega
      exact e1
  have hs1 : size (u ++ [b₁]) = 5 + (k + if b₁ then 2 else 1) := by
    unfold size
    rw [hn]
    rfl
  cases b₁
  · rw [hs1]
    exact hφ'
  · simp only [ite_true] at h1 h2
    have hs' : ∀ j < k + 1, pos (u ++ true :: y₁) j = pos (u ++ true :: y₂) j := fun j hj => by
      rcases Nat.lt_or_ge j k with h | h
      · exact hs j h
      · obtain rfl : j = k := by omega
        rw [hp, hp]
    obtain ⟨e3, -⟩ := step_unique hG h₁ h₂ w₁ (k := k + 1) (by omega) (by omega) hs' hφ'
      (by rw [hp', hp']; omega)
    rw [hs1]
    intro x hx
    simp only [ite_true] at hx
    rcases Nat.lt_or_ge x (5 + (k + 1)) with h | h
    · exact hφ' x h
    · obtain rfl : x = 5 + (k + 1) := by omega
      exact e3

/-- **Lemma 4.** Let `y`, `y'` be words of the same length `n`. If embeddings of `J(vy)` and `J(vy')` in
a planar graph agree on `J(v)`, then `y` and `y'` agree in their first `n - 2` letters. -/
theorem take_eq_of_agree (hG : MinorFree G) {v y y' : List Bool} (hl : y.length = y'.length)
    {φ₁ φ₂ : ℕ → V} (h₁ : Emb (pos (v ++ y)) (size (v ++ y)) G φ₁)
    (h₂ : Emb (pos (v ++ y')) (size (v ++ y')) G φ₂) (hφ : ∀ x < size v, φ₁ x = φ₂ x) :
    y.take (y.length - 2) = y'.take (y.length - 2) := by
  have key : ∀ i ≤ y.length - 2, y.take i = y'.take i ∧ ∀ x < size (v ++ y.take i), φ₁ x = φ₂ x := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨rfl, by simpa using hφ⟩
    | succ i ih =>
      intro hi
      obtain ⟨e1, e2⟩ := ih (by omega)
      have a1 : i < y.length := by omega
      have a2 : i < y'.length := by omega
      have d1 : v ++ y = (v ++ y.take i) ++ y[i] :: y.drop (i + 1) := by
        rw [List.append_assoc, ← List.drop_eq_getElem_cons a1, List.take_append_drop]
      have d2 : v ++ y' = (v ++ y.take i) ++ y'[i] :: y'.drop (i + 1) := by
        rw [e1, List.append_assoc, ← List.drop_eq_getElem_cons a2, List.take_append_drop]
      rw [d1] at h₁
      rw [d2] at h₂
      obtain ⟨e3, e4⟩ := letter_unique hG h₁ h₂ (by rw [List.length_drop]; omega) e2
      rw [List.append_assoc, ← List.take_succ_eq_append_getElem a1] at e4
      refine ⟨?_, e4⟩
      rw [List.take_succ_eq_append_getElem a1, List.take_succ_eq_append_getElem a2, e1, e3]
  exact (key _ le_rfl).1

end LeastPlanarUniversal
