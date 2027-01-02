import Conjectures.Erdos596EdgeRamsey.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shift graphs

The graph-theoretic facts about shifts in Section 6 of
`results/erdos-596-edge-ramsey/last-edges.md`: a shift of width `t` has no odd closed walk
shorter than `2 t + 1` (`shift_odd_walk`), it contains the cycle of length `2 t + 1`
(`cycle_contained_shift`), and the finite shifts of a fixed width have unbounded chromatic number
(`exists_shift_not_colorable`).
-/

namespace Erdos596EdgeRamsey

open SimpleGraph

/-- Increasing `t`-tuples in `L`. -/
abbrev Window (t : ℕ) (L : Type*) [Preorder L] : Type _ := {x : Fin t → L // StrictMono x}

/-- The arc `(x₁, …, x_t) → (x₂, …, x_t, y)` with `x_t < y`. -/
def ShiftArc {t : ℕ} {L : Type*} [Preorder L] (x y : Window t L) : Prop :=
  (∀ i j : Fin t, (j : ℕ) = i + 1 → x.1 j = y.1 i) ∧ ∀ i : Fin t, (i : ℕ) + 1 = t → x.1 i < y.1 i

/-- The shift graph of width `t` on `L`. -/
def shiftGraph (t : ℕ) (L : Type*) [Preorder L] : SimpleGraph (Window t L) := fromRel ShiftArc

variable {t : ℕ} {L : Type*}

lemma ShiftArc.lt_first [Preorder L] {x y : Window t L} (h : ShiftArc x y) (i : Fin t)
    (hi : (i : ℕ) = 0) : x.1 i < y.1 i := by
  by_cases h1 : (i : ℕ) + 1 = t
  · exact h.2 i h1
  · have h2 : (i : ℕ) + 1 < t := by omega
    rw [← h.1 i ⟨i + 1, h2⟩ rfl]
    exact x.2 (Fin.lt_def.2 (by simp))

lemma ShiftArc.ne [Preorder L] (ht : 1 ≤ t) {x y : Window t L} (h : ShiftArc x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ (h.lt_first ⟨0, ht⟩ rfl)

lemma ShiftArc.adj [Preorder L] (ht : 1 ≤ t) {x y : Window t L} (h : ShiftArc x y) :
    (shiftGraph t L).Adj x y := (fromRel_adj _ _ _).2 ⟨h.ne ht, Or.inl h⟩

/-- The image of a window under a strictly monotone map. -/
def Window.map {L' : Type*} [Preorder L] [Preorder L'] (g : L → L') (hg : StrictMono g)
    (x : Window t L) : Window t L' := ⟨g ∘ x.1, hg.comp x.2⟩

lemma ShiftArc.map {L' : Type*} [Preorder L] [Preorder L'] {g : L → L'} (hg : StrictMono g)
    {x y : Window t L} (h : ShiftArc x y) : ShiftArc (x.map g hg) (y.map g hg) :=
  ⟨fun i j hij => congrArg g (h.1 i j hij), fun i hi => hg (h.2 i hi)⟩

lemma shiftGraph_contained {L' : Type*} [Preorder L] [Preorder L'] {g : L → L'}
    (hg : StrictMono g) (hinj : Function.Injective g) : shiftGraph t L ⊑ shiftGraph t L' := by
  have h1 : Function.Injective (Window.map (t := t) g hg) := by
    intro x y h
    have h2 := congrArg Subtype.val h
    exact Subtype.ext (funext fun i => hinj (congrFun h2 i))
  refine ⟨⟨⟨Window.map g hg, fun {x y} h => ?_⟩, h1⟩⟩
  obtain ⟨h2, h3⟩ := (fromRel_adj _ _ _).1 h
  exact (fromRel_adj _ _ _).2 ⟨h1.ne h2, h3.imp (ShiftArc.map hg) (ShiftArc.map hg)⟩

/-- An arc is the same as an increasing `(t+1)`-tuple, from its first to its last window. -/
lemma ShiftArc.exists_tuple [Preorder L] {x y : Window t L} (ht : 1 ≤ t) (h : ShiftArc x y) :
    ∃ z : Window (t + 1) L, (∀ i : Fin t, z.1 i.castSucc = x.1 i) ∧ ∀ i : Fin t, z.1 i.succ = y.1 i := by
  have h0 : t - 1 < t := by omega
  let z : Fin (t + 1) → L := Fin.snoc (α := fun _ => L) x.1 (y.1 ⟨t - 1, h0⟩)
  have h1 : ∀ i : Fin t, z i.castSucc = x.1 i := fun i => by simp [z]
  have h2 : ∀ i : Fin t, z i.succ = y.1 i := by
    intro i
    by_cases hi : (i : ℕ) + 1 = t
    · have h3 : i.succ = Fin.last t := Fin.ext (by simpa using hi)
      have h4 : ⟨t - 1, h0⟩ = i := Fin.ext (by simp; omega)
      rw [h3]
      simp only [z, Fin.snoc_last, h4]
    · have h3 : i.succ = (⟨i + 1, by omega⟩ : Fin t).castSucc := Fin.ext (by simp)
      rw [h3, h1]
      exact h.1 _ _ rfl
  refine ⟨⟨z, Fin.strictMono_iff_lt_succ.2 fun i => ?_⟩, h1, h2⟩
  by_cases hi : (i : ℕ) + 1 = t
  · rw [h1, h2]
    exact h.2 i hi
  · have h3 : i.succ = (⟨i + 1, by omega⟩ : Fin t).castSucc := Fin.ext (by simp)
    rw [h3, h1, h1]
    exact x.2 (Fin.lt_def.2 (by simp))

/-! ## Odd closed walks -/

/-- Reversal of the order of `L` reverses the arcs. -/
def Window.dual [Preorder L] (x : Window t L) : Window t Lᵒᵈ :=
  ⟨fun i => OrderDual.toDual (x.1 i.rev), fun _ _ h => OrderDual.toDual_lt_toDual.2
    (x.2 (Fin.rev_lt_rev.2 h))⟩

lemma ShiftArc.dual [Preorder L] {x y : Window t L} (h : ShiftArc x y) :
    ShiftArc y.dual x.dual := by
  refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
  · refine congrArg OrderDual.toDual (h.1 j.rev i.rev ?_).symm
    simp only [Fin.val_rev]
    omega
  · exact OrderDual.toDual_lt_toDual.2 (h.lt_first i.rev (by simp only [Fin.val_rev]; omega))

/-- A periodic walk along arcs with more forward than backward steps in a period has length more
than `2 t - 1`. A coordinate is followed through the walk; it starts at the first position. -/
lemma shift_walk_core [Preorder L] {m : ℕ} (w : ℕ → Window t L) (ε : ℕ → ℤ)
    (hw : ∀ i, w (i + m) = w i) (hε : ∀ i, ε (i + m) = ε i)
    (hstep : ∀ i, (ε i = 1 ∧ ShiftArc (w i) (w (i + 1))) ∨ (ε i = -1 ∧ ShiftArc (w (i + 1)) (w i)))
    (hm0 : 1 ≤ m) (hm : m + 1 ≤ 2 * t) (hpos : 0 < ∑ i ∈ Finset.range m, ε i) : False := by
  -- start at a maximum of the partial sums
  let σ : ℕ → ℤ := fun i => ∑ j ∈ Finset.range i, ε j
  have hσ : ∀ i, σ (i + 1) = σ i + ε i := fun i => Finset.sum_range_succ _ _
  have hσm : ∀ i, σ (i + m) = σ i + σ m := by
    intro i
    induction i with
    | zero => simp [σ]
    | succ i ih =>
      rw [show i + 1 + m = (i + m) + 1 by omega, hσ, ih, hσ, hε]
      ring
  obtain ⟨a, ha, hmax⟩ := (Finset.range m).exists_max_image σ ⟨0, Finset.mem_range.2 hm0⟩
  rw [Finset.mem_range] at ha
  have hle : ∀ i ≤ m, σ (a + i) ≤ σ a + σ m := by
    intro i hi
    have hpos' : 0 < σ m := hpos
    by_cases h : a + i < m
    · have := hmax (a + i) (Finset.mem_range.2 h)
      linarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [hk, Nat.add_comm m k, hσm]
      have := hmax k (Finset.mem_range.2 (by omega))
      linarith
  -- the number of steps is the sum plus twice the number of backward steps
  have h0 : 0 < t := by omega
  have key : ∀ i, i ≤ m → ∃ (q : Fin t) (k b : ℕ), k ≤ i ∧ (q : ℤ) = σ (a + k) - σ (a + i) ∧
      (q : ℕ) ≤ b ∧ (i : ℤ) = σ (a + i) - σ a + 2 * b ∧
      ((w a).1 ⟨0, h0⟩ < (w (a + i)).1 q ∨
        ((w a).1 ⟨0, h0⟩ ≤ (w (a + i)).1 q ∧ (q : ℤ) = σ a - σ (a + i))) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨⟨0, h0⟩, 0, 0, le_rfl, by simp, le_rfl, by simp, Or.inr ⟨le_rfl, by simp⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨q, k, b, hk, hq, hqb, hb, hv⟩ := ih (by omega)
      have h1 : σ (a + (i + 1)) = σ (a + i) + ε (a + i) := hσ (a + i)
      have h2 : w (a + (i + 1)) = w (a + i + 1) := rfl
      rcases hstep (a + i) with ⟨he, harc⟩ | ⟨he, harc⟩
      · -- a forward step
        rw [he] at h1
        by_cases hq0 : (q : ℕ) = 0
        · refine ⟨q, i + 1, b, le_rfl, by simp [hq0], hqb, by rw [h1]; push_cast; linarith, Or.inl ?_⟩
          have h3 := harc.lt_first q hq0
          rw [h2]
          rcases hv with h | h
          · exact h.trans h3
          · exact h.1.trans_lt h3
        · have h3 : (q : ℕ) - 1 < t := by omega
          have h4 : (w (a + i + 1)).1 ⟨q - 1, h3⟩ = (w (a + i)).1 q :=
            (harc.1 ⟨q - 1, h3⟩ q (by simp; omega)).symm
          refine ⟨⟨q - 1, h3⟩, k, b, by omega, ?_, by simp; omega, by rw [h1]; push_cast; linarith, ?_⟩
          · rw [h1]
            simp only
            rw [Nat.cast_sub (by omega)]
            push_cast
            linarith
          · rw [h2, h4]
            refine hv.imp id fun h => ⟨h.1, ?_⟩
            rw [h1]
            simp only
            rw [Nat.cast_sub (by omega)]
            push_cast
            linarith [h.2]
      · -- a backward step
        rw [he] at h1
        have h3 : (q : ℕ) + 1 < t := by
          have h7 : ((i + 1 : ℕ) : ℤ) = σ (a + (i + 1)) - σ a + 2 * (b + 1) := by
            rw [h1]; push_cast; linarith
          -- the remaining steps
          have h8 : ∀ j : ℕ, σ (a + (i + 1) + j) ≤ σ (a + (i + 1)) + j := by
            intro j
            induction j with
            | zero => simp
            | succ j ihj =>
              have h9 : σ (a + (i + 1) + (j + 1)) = _ := hσ (a + (i + 1) + j)
              rw [h9]
              rcases hstep (a + (i + 1) + j) with h | h <;> rw [h.1] <;> push_cast <;> linarith
          have h9 := h8 (m - (i + 1))
          rw [show a + (i + 1) + (m - (i + 1)) = a + m by omega, hσm, Nat.cast_sub hi] at h9
          have hpos' : 0 < σ m := hpos
          omega
        have h4 : (w (a + i + 1)).1 ⟨q + 1, h3⟩ = (w (a + i)).1 q := harc.1 q ⟨q + 1, h3⟩ rfl
        refine ⟨⟨q + 1, h3⟩, k, b + 1, by omega, by rw [h1]; push_cast; linarith, by simp; omega,
          by rw [h1]; push_cast; linarith, ?_⟩
        rw [h2, h4]
        exact hv.imp id fun h => ⟨h.1, by rw [h1]; push_cast; linarith [h.2]⟩
  obtain ⟨q, k, b, hk, hq, -, -, hv⟩ := key m le_rfl
  rw [hσm] at hq hv
  have h1 := hle k hk
  have h2 : (q : ℕ) = 0 := by omega
  have h3 : q = ⟨0, h0⟩ := Fin.ext h2
  have hpos' : 0 < σ m := hpos
  rw [hw, h3] at hv
  rcases hv with h | h
  · exact lt_irrefl _ h
  · have := h.2
    simp only at this
    omega

/-- **Odd closed walks.** A shift of width `t` has no closed walk of odd length less than
`2 t + 1`. -/
theorem shift_odd_walk [Preorder L] {x : Window t L} (p : (shiftGraph t L).Walk x x)
    (hp : Odd p.length) : 2 * t + 1 ≤ p.length := by
  classical
  by_contra hlt
  let m := p.length
  have hm0 : 1 ≤ m := hp.pos
  have hm : m + 1 ≤ 2 * t := by
    obtain ⟨k, hk⟩ := hp
    change p.length + 1 ≤ 2 * t
    omega
  let w : ℕ → Window t L := fun i => p.getVert (i % m)
  have hw : ∀ i, w (i + m) = w i := fun i => by simp [w]
  have hadj : ∀ i, (shiftGraph t L).Adj (w i) (w (i + 1)) := by
    intro i
    have h1 : i % m < m := Nat.mod_lt _ hm0
    have h2 := p.adj_getVert_succ h1
    have h3 : w (i + 1) = p.getVert (i % m + 1) := by
      by_cases h : i % m + 1 = m
      · have h4 : (i + 1) % m = 0 := by
          rw [Nat.add_mod, ← Nat.add_mod_mod]
          rcases Nat.lt_or_ge 1 m with h5 | h5
          · rw [Nat.mod_mod, Nat.mod_eq_of_lt h5, h, Nat.mod_self]
          · have : m = 1 := by omega
            rw [this, Nat.mod_one]
        have h5 : p.getVert m = x := p.getVert_length
        simp only [w, h4, h, h5, Walk.getVert_zero]
      · have h4 : (i + 1) % m = i % m + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
        simp only [w, h4]
    rw [h3]
    exact h2
  let ε : ℕ → ℤ := fun i => if ShiftArc (w i) (w (i + 1)) then 1 else -1
  have hε : ∀ i, ε (i + m) = ε i := fun i => by
    have h1 : w (i + m + 1) = w (i + 1) := by rw [show i + m + 1 = i + 1 + m by omega, hw]
    simp only [ε, hw, h1]
  have hstep : ∀ i, (ε i = 1 ∧ ShiftArc (w i) (w (i + 1))) ∨
      (ε i = -1 ∧ ShiftArc (w (i + 1)) (w i)) := by
    intro i
    by_cases h : ShiftArc (w i) (w (i + 1))
    · exact Or.inl ⟨ite_eq_left h, h⟩
    · exact Or.inr ⟨ite_eq_right h, (((fromRel_adj _ _ _).1 (hadj i)).2).resolve_left h⟩
  have hpar : ∀ n, ∃ k : ℤ, ∑ i ∈ Finset.range n, ε i = n + 2 * k := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      rw [Finset.sum_range_succ, hk]
      rcases hstep n with h | h
      · exact ⟨k, by rw [h.1]; push_cast; ring⟩
      · exact ⟨k - 1, by rw [h.1]; push_cast; ring⟩
  rcases lt_trichotomy (∑ i ∈ Finset.range m, ε i) 0 with h | h | h
  · refine shift_walk_core (fun i => (w i).dual) (fun i => -ε i) (fun i => by simp only [hw])
      (fun i => by simp only [hε]) (fun i => ?_) hm0 hm (by rw [Finset.sum_neg_distrib]; linarith)
    rcases hstep i with h | h
    · exact Or.inr ⟨by rw [h.1], h.2.dual⟩
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2.dual⟩
  · obtain ⟨k, hk⟩ := hpar m
    obtain ⟨l, hl⟩ := hp
    have hl' : m = 2 * l + 1 := hl
    rw [h, hl'] at hk
    push_cast at hk
    omega
  · exact shift_walk_core w ε hw hε hstep hm0 hm h

/-! ## Odd cycles in a shift -/

/-- The shift of width `t ≥ 2` on `2 t + 1` points contains the cycle of length `2 t + 1`. -/
theorem cycle_contained_shift (ht : 2 ≤ t) :
    cycleGraph (2 * t + 1) ⊑ shiftGraph t (Fin (2 * t + 1)) := by
  -- the windows of the sequence `0, …, 2 t` and of the same sequence without the point `t`
  let P : ℕ → Fin t → ℕ := fun k i => k + i
  let Q : ℕ → Fin t → ℕ := fun k i => if k + i < t then k + i else k + i + 1
  let c : ℕ → Fin t → ℕ := fun u => if u ≤ t + 1 then P u else Q (2 * t + 1 - u)
  have hc1 : ∀ u i, u ≤ t + 1 → c u i = u + i := fun u i h => by simp only [c, P, ite_eq_left h]
  have hc2 : ∀ u (i : Fin t), t + 1 < u → c u i =
      if 2 * t + 1 - u + i < t then 2 * t + 1 - u + i else 2 * t + 1 - u + i + 1 := fun u i h => by
    simp only [c, Q, ite_eq_right (not_le.2 h)]
  have hlt : ∀ u i, u < 2 * t + 1 → c u i < 2 * t + 1 := by
    intro u i hu
    have := i.2
    by_cases h : u ≤ t + 1
    · rw [hc1 u i h]; omega
    · rw [hc2 u i (not_le.1 h)]; split_ifs <;> omega
  have hmono : ∀ u (i j : Fin t), i < j → c u i < c u j := by
    intro u i j hij
    have hij' : (i : ℕ) < j := hij
    by_cases h : u ≤ t + 1
    · rw [hc1 u i h, hc1 u j h]; omega
    · rw [hc2 u i (not_le.1 h), hc2 u j (not_le.1 h)]; split_ifs <;> omega
  let f : Fin (2 * t + 1) → Window t (Fin (2 * t + 1)) := fun u =>
    ⟨fun i => ⟨c u i, hlt u i u.2⟩, fun i j hij => Fin.lt_def.2 (hmono u i j hij)⟩
  have hf : ∀ u i, ((f u).1 i : ℕ) = c u i := fun _ _ => rfl
  have hinj : Function.Injective f := by
    intro u v h
    have h1 : c u ⟨0, by omega⟩ = c v ⟨0, by omega⟩ := by rw [← hf, ← hf, h]
    have h2 : c u ⟨t - 1, by omega⟩ = c v ⟨t - 1, by omega⟩ := by rw [← hf, ← hf, h]
    apply Fin.ext
    have := u.2
    have := v.2
    by_cases hu : (u : ℕ) ≤ t + 1 <;> by_cases hv : (v : ℕ) ≤ t + 1
    · rw [hc1 _ _ hu, hc1 _ _ hv] at h1; simpa using h1
    · rw [hc1 _ _ hu, hc2 _ _ (not_le.1 hv)] at h1 h2; simp only at h1 h2; split_ifs at h1 h2 <;> omega
    · rw [hc1 _ _ hv, hc2 _ _ (not_le.1 hu)] at h1 h2; simp only at h1 h2; split_ifs at h1 h2 <;> omega
    · rw [hc2 _ _ (not_le.1 hv), hc2 _ _ (not_le.1 hu)] at h1 h2; simp only at h1 h2
      split_ifs at h1 h2 <;> omega
  have harc : ∀ u v : Fin (2 * t + 1), (∀ i j : Fin t, (j : ℕ) = i + 1 → c u j = c v i) →
      (∀ i : Fin t, (i : ℕ) + 1 = t → c u i < c v i) → ShiftArc (f u) (f v) := fun u v h1 h2 =>
    ⟨fun i j hij => Fin.ext (h1 i j hij), fun i hi => Fin.lt_def.2 (h2 i hi)⟩
  have hstep : ∀ u v : Fin (2 * t + 1), (v : ℕ) = u + 1 ∨ ((u : ℕ) = 2 * t ∧ (v : ℕ) = 0) →
      (shiftGraph t (Fin (2 * t + 1))).Adj (f u) (f v) := by
    intro u v h
    have := u.2
    have := v.2
    by_cases hv : (v : ℕ) ≤ t + 1 ∧ (v : ℕ) ≠ 0
    · refine (harc u v (fun i j hij => ?_) fun i hi => ?_).adj (by omega)
      · rw [hc1 _ _ (by omega), hc1 _ _ hv.1]; omega
      · rw [hc1 _ _ (by omega), hc1 _ _ hv.1]; omega
    · refine ((harc v u (fun i j hij => ?_) fun i hi => ?_).adj (by omega)).symm
      · have := j.2
        by_cases hu : (u : ℕ) ≤ t + 1
        · rw [hc1 _ _ hu, hc2 _ _ (by omega)]; split_ifs <;> omega
        · by_cases hv0 : (v : ℕ) = 0
          · rw [hc1 _ _ (by omega), hc2 _ _ (by omega)]; split_ifs <;> omega
          · rw [hc2 _ _ (by omega), hc2 _ _ (by omega)]; split_ifs <;> omega
      · by_cases hu : (u : ℕ) ≤ t + 1
        · rw [hc1 _ _ hu, hc2 _ _ (by omega)]; split_ifs <;> omega
        · by_cases hv0 : (v : ℕ) = 0
          · rw [hc1 _ _ (by omega), hc2 _ _ (by omega)]; split_ifs <;> omega
          · rw [hc2 _ _ (by omega), hc2 _ _ (by omega)]; split_ifs <;> omega
  have hsub : ∀ u v : Fin (2 * t + 1), ((v - u : Fin (2 * t + 1)) : ℕ) = 1 →
      (v : ℕ) = u + 1 ∨ ((u : ℕ) = 2 * t ∧ (v : ℕ) = 0) := by
    intro u v h
    have := u.2
    have := v.2
    rcases le_or_gt u v with h1 | h1
    · rw [Fin.sub_val_of_le h1] at h
      exact Or.inl (by omega)
    · have h2 : (v : ℕ) < u := h1
      rw [Fin.sub_def] at h
      simp only at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact Or.inr (by omega)
  refine ⟨⟨⟨f, fun {u v} h => ?_⟩, hinj⟩⟩
  rcases cycleGraph_adj'.1 h with h | h
  · exact (hstep v u (hsub v u h)).symm
  · exact hstep u v (hsub u v h)

/-! ## Chromatic number -/

/-- The finite shifts of a fixed width have unbounded chromatic number. -/
theorem exists_shift_not_colorable (ht : 1 ≤ t) (q : ℕ) :
    ∃ n, ¬ (shiftGraph t (Fin n)).Colorable q := by
  classical
  induction t, ht using Nat.le_induction generalizing q with
  | base =>
    refine ⟨q + 1, fun ⟨C⟩ => ?_⟩
    let f : Fin (q + 1) → Window 1 (Fin (q + 1)) := fun i =>
      ⟨fun _ => i, fun a b h => absurd h (by simp [Subsingleton.elim a b])⟩
    have hf : ∀ i j, i < j → ShiftArc (f i) (f j) := fun i j h =>
      ⟨fun a b hab => absurd b.2 (by omega), fun _ _ => h⟩
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => C (f i)) (by simp)
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact C.valid ((hf _ _ h').adj le_rfl) h
    · exact C.valid ((hf _ _ h').adj le_rfl) h.symm
  | succ t ht ih =>
    obtain ⟨n, hn⟩ := ih (2 ^ q)
    refine ⟨n, fun ⟨C⟩ => hn ?_⟩
    let S : Window t (Fin n) → Finset (Fin q) := fun x =>
      Finset.univ.filter fun c => ∃ z : Window (t + 1) (Fin n), (∀ i : Fin t, z.1 i.castSucc = x.1 i) ∧ C z = c
    have h1 : ∀ x y : Window t (Fin n), ShiftArc x y → S x ≠ S y := by
      intro x y h h'
      obtain ⟨z, hz1, hz2⟩ := h.exists_tuple ht
      have h2 : C z ∈ S x := Finset.mem_filter.2 ⟨Finset.mem_univ _, z, hz1, rfl⟩
      rw [h'] at h2
      obtain ⟨z', hz3, hz4⟩ := (Finset.mem_filter.1 h2).2
      have h3 : ShiftArc z z' := by
        refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
        · have h4 : (i : ℕ) < t := by omega
          have h5 : j = (⟨i, h4⟩ : Fin t).succ := Fin.ext (by simpa using hij)
          have h6 : i = (⟨i, h4⟩ : Fin t).castSucc := rfl
          exact ((congrArg z.1 h5).trans (hz2 _)).trans ((hz3 _).symm.trans (congrArg z'.1 h6.symm))
        · have h4 : (i : ℕ) - 1 < t := by omega
          have h5 : i = (⟨i - 1, h4⟩ : Fin t).succ := Fin.ext (by simp; omega)
          have h6 : z.1 i = z'.1 (⟨i - 1, h4⟩ : Fin t).castSucc :=
            ((congrArg z.1 h5).trans (hz2 _)).trans (hz3 _).symm
          rw [h6]
          exact z'.2 (Fin.lt_def.2 (show (i : ℕ) - 1 < i by omega))
      exact C.valid (h3.adj (by omega)) hz4.symm
    have h2 : (shiftGraph t (Fin n)).Coloring (Finset (Fin q)) := Coloring.mk S fun {x y} h => by
      rcases ((fromRel_adj _ _ _).1 h).2 with h | h
      · exact h1 _ _ h
      · exact (h1 _ _ h).symm
    have h3 := h2.colorable
    rwa [Fintype.card_finset, Fintype.card_fin] at h3

end Erdos596EdgeRamsey
