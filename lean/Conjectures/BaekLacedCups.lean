import Conjectures.RainbowSevenCycleCombinatorics
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-!
# Baek's laced cups (Conjecture 5 of "On the Erdős–Tuza–Valtr conjecture")

The triples of `Fin N` are coloured by `C : Fin N → Fin N → Fin N → Bool`, with `true` for the
cup colour and `false` for the cap colour. `Chain C b m p q` is an increasing sequence of
`m + 1` vertices from `p` to `q` whose consecutive triples all have colour `b`.

The main theorem `interweaving` says: if `3 ≤ n`, `1 ≤ k`, `(n-1).choose 2 + k ≤ N`, there is no
four-vertex cap and no `n`-vertex cup, then there are `k` laced `(n-1)`-cups whose starts `p`
and ends `q` are strictly increasing with every start at most every end.

## Structure of the proof

The written proof is `results/baek-laced-cups/PROOF.md`.

* `IsPath`: increasing paths with nondecreasing labels in an ordered graph with two edge labels
  (`false` is label 1 and `true` is label 2).
* `one_path`: the one-cup lemma, for every such graph.
* `sort_paths`: exchanging pieces of paths puts one end of a family in order.
* `interweaving`: the cells, the reordered graph, Kőnig's theorem (from
  `Conjectures.RainbowSevenCycleCombinatorics`) and the two sortings.
-/

namespace BaekLacedCups

open Finset

/-! ## Statement -/

/-- A two-colouring of the triples; only increasing triples are inspected. -/
abbrev Coloring (N : ℕ) := Fin N → Fin N → Fin N → Bool

/-- A cup (`b = true`) or cap (`b = false`) on `m + 1` vertices from `p` to `q`. -/
def Chain {N : ℕ} (C : Coloring N) (b : Bool) (m : ℕ) (p q : Fin N) : Prop :=
  ∃ f : Fin (m + 1) → Fin N, StrictMono f ∧ f 0 = p ∧ f (Fin.last m) = q ∧
    ∀ i j k : Fin (m + 1), j.val = i.val + 1 → k.val = j.val + 1 →
      C (f i) (f j) (f k) = b

/-- There is a laced cup on `n - 1` vertices from `p` to `q`. -/
def Laced {N : ℕ} (C : Coloring N) (n : ℕ) (p q : Fin N) : Prop :=
  Chain C true (n - 2) p q ∧
    ∃ a b : ℕ, (a + 1) + (b + 1) = n - 1 ∧
      ∃ s t : Fin N, Chain C true a s p ∧ Chain C true b q t

/-! ## Paths with nondecreasing labels -/

section Paths

variable {V : Type*} [LinearOrder V] {lab : V → V → Bool} {S : Finset V} {m l u : ℕ}
  {f g : ℕ → V}

/-- An increasing path of length `m` inside `S` whose labels are nondecreasing. -/
structure IsPath (lab : V → V → Bool) (S : Finset V) (m : ℕ) (f : ℕ → V) : Prop where
  mem : ∀ i, i ≤ m → f i ∈ S
  lt : ∀ i, i < m → f i < f (i + 1)
  mono : ∀ i, i + 1 < m → lab (f i) (f (i + 1)) ≤ lab (f (i + 1)) (f (i + 2))

lemma IsPath.const {v : V} (hv : v ∈ S) : IsPath lab S 0 (fun _ => v) :=
  ⟨fun _ _ => hv, fun i hi => by omega, fun i hi => by omega⟩

lemma IsPath.sub (hf : IsPath lab S m f) {i l : ℕ} (h : i + l ≤ m) :
    IsPath lab S l (fun j => f (i + j)) :=
  ⟨fun j hj => hf.mem _ (by omega), fun j hj => hf.lt (i + j) (by omega),
    fun j hj => hf.mono (i + j) (by omega)⟩

lemma IsPath.edge {v w : V} (hv : v ∈ S) (hw : w ∈ S) (h : v < w) :
    IsPath lab S 1 (fun i => if i = 0 then v else w) := by
  refine ⟨fun i _ => ?_, fun i hi => ?_, fun i hi => by omega⟩
  · show (if i = 0 then v else w) ∈ S
    split <;> assumption
  · obtain rfl : i = 0 := by omega
    simpa using h

/-- Concatenation of two paths. -/
def cat (m : ℕ) (f g : ℕ → V) : ℕ → V := fun i => if i ≤ m then f i else g (i - m)

omit [LinearOrder V] in
lemma cat_left {i : ℕ} (h : i ≤ m) : cat m f g i = f i := ite_eq_left h

omit [LinearOrder V] in
lemma cat_right (h : f m = g 0) (i : ℕ) : cat m f g (m + i) = g i := by
  unfold cat
  split
  · obtain rfl : i = 0 := by omega
    simpa using h
  · congr 1; omega

lemma IsPath.concat (hf : IsPath lab S m f) (hg : IsPath lab S l g) (h : f m = g 0)
    (hj : 0 < m → 0 < l → lab (f (m - 1)) (f m) ≤ lab (g 0) (g 1)) :
    IsPath lab S (m + l) (cat m f g) := by
  have hR := cat_right (V := V) h
  have hL : ∀ i, i ≤ m → cat m f g i = f i := fun i hi => cat_left hi
  have split : ∀ i, i ≤ m ∨ ∃ j, i = m + j ∧ 0 < j := fun i => by
    rcases le_or_gt i m with hi | hi
    · exact Or.inl hi
    · exact Or.inr ⟨i - m, by omega, by omega⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases split i with h1 | ⟨j, rfl, _⟩
    · rw [hL i h1]; exact hf.mem i h1
    · rw [hR]; exact hg.mem j (by omega)
  · rcases lt_or_ge i m with h1 | h1
    · rw [hL i h1.le, hL (i + 1) h1]; exact hf.lt i h1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [hR, show m + j + 1 = m + (j + 1) by omega, hR]
      exact hg.lt j (by omega)
  · rcases lt_trichotomy (i + 1) m with h1 | h1 | h1
    · rw [hL i (by omega), hL (i + 1) h1.le, hL (i + 2) (by omega)]
      exact hf.mono i h1
    · rw [hL i (by omega), hL (i + 1) h1.le, show i + 2 = m + 1 by omega, hR]
      have := hj (by omega) (by omega)
      rw [← h] at this
      rw [show i = m - 1 by omega, show m - 1 + 1 = m by omega]
      exact this
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
      rw [hR, show m + j + 1 = m + (j + 1) by omega, show m + j + 2 = m + (j + 2) by omega,
        hR, hR]
      exact hg.mono j (by omega)

/-- Append one edge at the end of a path. -/
lemma IsPath.snoc (hf : IsPath lab S m f) {v w : V} (hv : f m = v) (hw : w ∈ S) (h : v < w)
    (hj : 0 < m → lab (f (m - 1)) v ≤ lab v w) :
    ∃ g, IsPath lab S (m + 1) g ∧ g 0 = f 0 ∧ g (m + 1) = w ∧ (∀ i, i ≤ m → g i = f i) := by
  have hvS : v ∈ S := hv ▸ hf.mem m le_rfl
  have he := IsPath.edge (lab := lab) hvS hw h
  refine ⟨_, hf.concat he (by simpa using hv) (fun h0 _ => ?_), cat_left (Nat.zero_le m), ?_,
    fun i hi => cat_left hi⟩
  · simpa [hv] using hj h0
  · rw [cat_right (by simpa using hv)]; simp

/-- Prepend one edge at the start of a path. -/
lemma IsPath.cons (hf : IsPath lab S m f) {v w : V} (hw : f 0 = w) (hv : v ∈ S) (h : v < w)
    (hj : 0 < m → lab v w ≤ lab w (f 1)) :
    ∃ g, IsPath lab S (1 + m) g ∧ g 0 = v ∧ g (1 + m) = f m ∧ g 1 = w := by
  have hwS : w ∈ S := hw ▸ hf.mem 0 (Nat.zero_le m)
  have he := IsPath.edge (lab := lab) hv hwS h
  have hjoin : (fun i => if i = 0 then v else w) 1 = f 0 := by simp [hw]
  refine ⟨_, he.concat hf hjoin (fun _ h0 => ?_), ?_, cat_right hjoin m, ?_⟩
  · simpa [hw] using hj h0
  · rw [cat_left (by omega)]; simp
  · rw [cat_left le_rfl]; simp

/-! ### Ranks -/

open scoped Classical in
/-- `a(v)`: the longest all-label-1 path ending at `v` (searched up to length `u`). -/
noncomputable def rankA (lab : V → V → Bool) (S : Finset V) (u : ℕ) (v : V) : ℕ :=
  Nat.findGreatest (fun m => ∃ f, IsPath lab S m f ∧ f m = v ∧
    ∀ i, i < m → lab (f i) (f (i + 1)) = false) u

open scoped Classical in
/-- `b(v)`: the longest path ending at `v`. -/
noncomputable def rankB (lab : V → V → Bool) (S : Finset V) (u : ℕ) (v : V) : ℕ :=
  Nat.findGreatest (fun m => ∃ f, IsPath lab S m f ∧ f m = v) u

open scoped Classical in
/-- `c(v)`: the longest all-label-2 path starting at `v`. -/
noncomputable def rankC (lab : V → V → Bool) (S : Finset V) (u : ℕ) (v : V) : ℕ :=
  Nat.findGreatest (fun m => ∃ f, IsPath lab S m f ∧ f 0 = v ∧
    ∀ i, i < m → lab (f i) (f (i + 1)) = true) u

open scoped Classical in
/-- `d(v)`: the longest path starting at `v`. -/
noncomputable def rankD (lab : V → V → Bool) (S : Finset V) (u : ℕ) (v : V) : ℕ :=
  Nat.findGreatest (fun m => ∃ f, IsPath lab S m f ∧ f 0 = v) u

/-- Every path inside `S` has length at most `u`. -/
def Bounded (lab : V → V → Bool) (S : Finset V) (u : ℕ) : Prop :=
  ∀ m f, IsPath lab S m f → m ≤ u

lemma le_rankB (hb : Bounded lab S u) {v : V} (hf : IsPath lab S m f) (hv : f m = v) :
    m ≤ rankB lab S u v := by
  classical exact Nat.le_findGreatest (hb _ _ hf) ⟨f, hf, hv⟩

lemma le_rankD (hb : Bounded lab S u) {v : V} (hf : IsPath lab S m f) (hv : f 0 = v) :
    m ≤ rankD lab S u v := by
  classical exact Nat.le_findGreatest (hb _ _ hf) ⟨f, hf, hv⟩

lemma le_rankA (hb : Bounded lab S u) {v : V} (hf : IsPath lab S m f) (hv : f m = v)
    (h : ∀ i, i < m → lab (f i) (f (i + 1)) = false) : m ≤ rankA lab S u v := by
  classical exact Nat.le_findGreatest (hb _ _ hf) ⟨f, hf, hv, h⟩

lemma le_rankC (hb : Bounded lab S u) {v : V} (hf : IsPath lab S m f) (hv : f 0 = v)
    (h : ∀ i, i < m → lab (f i) (f (i + 1)) = true) : m ≤ rankC lab S u v := by
  classical exact Nat.le_findGreatest (hb _ _ hf) ⟨f, hf, hv, h⟩

lemma rankA_spec (u : ℕ) {v : V} (hv : v ∈ S) :
    ∃ f, IsPath lab S (rankA lab S u v) f ∧ f (rankA lab S u v) = v ∧
      ∀ i, i < rankA lab S u v → lab (f i) (f (i + 1)) = false := by
  classical
  exact Nat.findGreatest_spec (m := 0) (P := fun m => ∃ f, IsPath lab S m f ∧ f m = v ∧
    ∀ i, i < m → lab (f i) (f (i + 1)) = false) (Nat.zero_le u)
    ⟨fun _ => v, IsPath.const hv, rfl, fun i hi => by omega⟩

lemma rankB_spec (u : ℕ) {v : V} (hv : v ∈ S) :
    ∃ f, IsPath lab S (rankB lab S u v) f ∧ f (rankB lab S u v) = v := by
  classical
  exact Nat.findGreatest_spec (m := 0) (P := fun m => ∃ f, IsPath lab S m f ∧ f m = v)
    (Nat.zero_le u) ⟨fun _ => v, IsPath.const hv, rfl⟩

lemma rankC_spec (u : ℕ) {v : V} (hv : v ∈ S) :
    ∃ f, IsPath lab S (rankC lab S u v) f ∧ f 0 = v ∧
      ∀ i, i < rankC lab S u v → lab (f i) (f (i + 1)) = true := by
  classical
  exact Nat.findGreatest_spec (m := 0) (P := fun m => ∃ f, IsPath lab S m f ∧ f 0 = v ∧
    ∀ i, i < m → lab (f i) (f (i + 1)) = true) (Nat.zero_le u)
    ⟨fun _ => v, IsPath.const hv, rfl, fun i hi => by omega⟩

lemma rankD_spec (u : ℕ) {v : V} (hv : v ∈ S) :
    ∃ f, IsPath lab S (rankD lab S u v) f ∧ f 0 = v := by
  classical
  exact Nat.findGreatest_spec (m := 0) (P := fun m => ∃ f, IsPath lab S m f ∧ f 0 = v)
    (Nat.zero_le u) ⟨fun _ => v, IsPath.const hv, rfl⟩

lemma rankA_le_rankB (hb : Bounded lab S u) {v : V} (hv : v ∈ S) :
    rankA lab S u v ≤ rankB lab S u v := by
  obtain ⟨f, hf, h1, _⟩ := rankA_spec (lab := lab) u hv
  exact le_rankB hb hf h1

lemma rankC_le_rankD (hb : Bounded lab S u) {v : V} (hv : v ∈ S) :
    rankC lab S u v ≤ rankD lab S u v := by
  obtain ⟨f, hf, h1, _⟩ := rankC_spec (lab := lab) u hv
  exact le_rankD hb hf h1

lemma rankA_add_rankD (hb : Bounded lab S u) {v : V} (hv : v ∈ S) :
    rankA lab S u v + rankD lab S u v ≤ u := by
  obtain ⟨f, hf, h1, h2⟩ := rankA_spec (lab := lab) u hv
  obtain ⟨g, hg, h3⟩ := rankD_spec (lab := lab) u hv
  refine hb _ _ (hf.concat hg (h1.trans h3.symm) (fun h0 _ => ?_))
  have := h2 (rankA lab S u v - 1) (by omega)
  rw [show rankA lab S u v - 1 + 1 = rankA lab S u v by omega] at this
  rw [this]; exact Bool.false_le _

lemma rankB_add_rankC (hb : Bounded lab S u) {v : V} (hv : v ∈ S) :
    rankB lab S u v + rankC lab S u v ≤ u := by
  obtain ⟨f, hf, h1⟩ := rankB_spec (lab := lab) u hv
  obtain ⟨g, hg, h3, h4⟩ := rankC_spec (lab := lab) u hv
  refine hb _ _ (hf.concat hg (h1.trans h3.symm) (fun _ h0 => ?_))
  rw [h4 0 h0]; exact Bool.le_true _

lemma rankA_lt (hb : Bounded lab S u) {v w : V} (hv : v ∈ S) (hw : w ∈ S) (h : v < w)
    (e : lab v w = false) : rankA lab S u v < rankA lab S u w := by
  obtain ⟨f, hf, h1, h2⟩ := rankA_spec (lab := lab) u hv
  have hlast : 0 < rankA lab S u v → lab (f (rankA lab S u v - 1)) v = false := by
    intro h0
    have := h2 (rankA lab S u v - 1) (by omega)
    rwa [show rankA lab S u v - 1 + 1 = rankA lab S u v by omega, h1] at this
  obtain ⟨g, hg, _, hg1, hg2⟩ := hf.snoc h1 hw h (fun h0 => by rw [hlast h0, e])
  refine Nat.lt_of_succ_le (le_rankA hb hg hg1 (fun i hi => ?_))
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · rw [hg2 i hi.le, hg2 (i + 1) hi]; exact h2 i hi
  · subst hi; rw [hg2 _ le_rfl, hg1, h1]; exact e

lemma rankB_lt (hb : Bounded lab S u) {v w : V} (hv : v ∈ S) (hw : w ∈ S) (h : v < w)
    (e : lab v w = true) : rankB lab S u v < rankB lab S u w := by
  obtain ⟨f, hf, h1⟩ := rankB_spec (lab := lab) u hv
  obtain ⟨g, hg, _, hg1, _⟩ := hf.snoc h1 hw h (fun _ => by rw [e]; exact Bool.le_true _)
  exact Nat.lt_of_succ_le (le_rankB hb hg hg1)

lemma rankD_lt (hb : Bounded lab S u) {v w : V} (hv : v ∈ S) (hw : w ∈ S) (h : v < w)
    (e : lab v w = false) : rankD lab S u w < rankD lab S u v := by
  obtain ⟨f, hf, h1⟩ := rankD_spec (lab := lab) u hw
  obtain ⟨g, hg, hg0, _, _⟩ := hf.cons h1 hv h (fun _ => by rw [e]; exact Bool.false_le _)
  have := le_rankD hb hg hg0
  omega

lemma rankC_lt (hb : Bounded lab S u) {v w : V} (hv : v ∈ S) (hw : w ∈ S) (h : v < w)
    (e : lab v w = true) : rankC lab S u w < rankC lab S u v := by
  obtain ⟨f, hf, h1, h2⟩ := rankC_spec (lab := lab) u hw
  have h2' : 0 < rankC lab S u w → lab w (f 1) = true := fun h0 => by
    have := h2 0 h0; rwa [h1] at this
  -- the new path is again all label 2
  have hjoin : (fun i => if i = 0 then v else w) 1 = f 0 := by simp [h1]
  have he := IsPath.edge (lab := lab) hv hw h
  have hc := he.concat hf hjoin (fun _ h0 => by simp [h1, e, h2' h0])
  have := le_rankC hb hc (v := v) (by rw [cat_left (by omega)]; simp) (fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [cat_left (by omega), cat_left le_rfl]; simpa using e
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
      rw [cat_right hjoin, show 1 + j + 1 = 1 + (j + 1) by omega, cat_right hjoin]
      exact h2 j (by omega))
  omega

/-! ### The one-cup lemma -/

/-- Pairs `x ≤ y < m` number at most `(m+1).choose 2`, so an injection into them bounds `S`. -/
lemma card_le_of_cells {α : Type*} (S : Finset α) (x y : α → ℕ) (m : ℕ)
    (h : ∀ v ∈ S, x v ≤ y v ∧ y v < m)
    (inj : ∀ v ∈ S, ∀ w ∈ S, x v = x w → y v = y w → v = w) :
    S.card ≤ (m + 1).choose 2 := by
  induction m generalizing S with
  | zero =>
    have : S = ∅ := Finset.eq_empty_of_forall_notMem (fun v hv => by have := (h v hv).2; omega)
    simp [this]
  | succ m ih =>
    have h1 : (S.filter (fun v => y v < m)).card ≤ (m + 1).choose 2 := by
      refine ih _ (fun v hv => ?_) (fun v hv w hw => ?_)
      · rw [mem_filter] at hv; exact ⟨(h v hv.1).1, hv.2⟩
      · exact inj v (mem_filter.1 hv).1 w (mem_filter.1 hw).1
    have h2 : (S.filter (fun v => ¬ y v < m)).card ≤ m + 1 := by
      have : (S.filter (fun v => ¬ y v < m)).card ≤ (range (m + 1)).card := by
        refine Finset.card_le_card_of_injOn x (fun v hv => ?_) (fun v hv w hw e => ?_)
        · rw [mem_coe, mem_filter] at hv
          have := h v hv.1
          rw [mem_coe, mem_range]; omega
        · rw [mem_coe, mem_filter] at hv hw
          have a := h v hv.1
          have b := h w hw.1
          exact inj v hv.1 w hw.1 e (by omega)
      simpa using this
    have h3 := Finset.card_filter_add_card_filter_not (s := S) (fun v => y v < m)
    have h4 : (m + 1 + 1).choose 2 = (m + 1) + (m + 1).choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    omega

/-- The one-cup lemma: with more than `(u+1).choose 2` vertices some path of length `u`
from `p` to `q` has `b(p) + d(q) ≥ u - 1`. -/
theorem one_path (u : ℕ) (hu : 1 ≤ u) :
    ∀ S : Finset V, Bounded lab S u → (u + 1).choose 2 < S.card →
      ∃ f, IsPath lab S u f ∧ u - 1 ≤ rankB lab S u (f 0) + rankD lab S u (f u) := by
  induction u, hu using Nat.le_induction with
  | base =>
    intro S _ hc
    have h1 : 1 < S.card := by simpa using hc
    obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.1 h1
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, IsPath.edge hv hw h, by omega⟩
    · exact ⟨_, IsPath.edge hw hv h, by omega⟩
  | succ u hu ih =>
    intro S hb hc
    -- some vertex has `b = u + 1`
    have hex : ∃ v ∈ S, rankB lab S (u + 1) v = u + 1 := by
      by_contra hne
      push Not at hne
      have : S.card ≤ (u + 1 + 1).choose 2 := by
        refine card_le_of_cells S (rankA lab S (u + 1)) (rankB lab S (u + 1)) (u + 1)
          (fun v hv => ⟨rankA_le_rankB hb hv, ?_⟩) (fun v hv w hw e1 e2 => ?_)
        · have : rankB lab S (u + 1) v ≤ u + 1 := by
            classical exact Nat.findGreatest_le _
          have := hne v hv
          omega
        · by_contra hvw
          have key : ∀ v ∈ S, ∀ w ∈ S, v < w →
              rankA lab S (u + 1) v = rankA lab S (u + 1) w →
              rankB lab S (u + 1) v = rankB lab S (u + 1) w → False := by
            intro v hv w hw h e1 e2
            cases e : lab v w
            · exact (rankA_lt hb hv hw h e).ne e1
            · exact (rankB_lt hb hv hw h e).ne e2
          rcases lt_or_gt_of_ne hvw with h | h
          · exact key v hv w hw h e1 e2
          · exact key w hw v hv h e1.symm e2.symm
      omega
    -- the first such vertex
    have hQ : (S.filter (fun v => rankB lab S (u + 1) v = u + 1)).Nonempty := by
      obtain ⟨v, hv, h⟩ := hex
      exact ⟨v, mem_filter.2 ⟨hv, h⟩⟩
    obtain ⟨q, hqmem, hqmin⟩ : ∃ q ∈ S.filter (fun v => rankB lab S (u + 1) v = u + 1),
        ∀ v ∈ S.filter (fun v => rankB lab S (u + 1) v = u + 1), q ≤ v :=
      ⟨_, Finset.min'_mem _ hQ, fun v hv => Finset.min'_le _ v hv⟩
    obtain ⟨hqS, hqb⟩ := mem_filter.1 hqmem
    have hble : ∀ v, rankB lab S (u + 1) v ≤ u + 1 := fun v => by
      classical exact Nat.findGreatest_le _
    obtain ⟨fq, hfq, hfq1⟩ := rankB_spec (lab := lab) (u + 1) hqS
    rw [hqb] at hfq hfq1
    by_cases hdq : u ≤ rankD lab S (u + 1) q
    · exact ⟨fq, hfq, by rw [hfq1]; omega⟩
    push Not at hdq
    -- delete the first vertex of each level below `u + 1`
    let lev : ℕ → Finset V := fun j => S.filter (fun v => rankB lab S (u + 1) v = j)
    let D : Finset V := (range (u + 1)).biUnion
      (fun j => if h : (lev j).Nonempty then {(lev j).min' h} else ∅)
    have hDcard : D.card ≤ u + 1 := by
      refine le_trans Finset.card_biUnion_le ?_
      refine le_trans (Finset.sum_le_card_nsmul _ _ 1 (fun j _ => ?_)) (by simp)
      split <;> simp
    set S' := S \ D with hS'
    have hsub : ∀ v ∈ S', v ∈ S := fun v hv => (mem_sdiff.1 hv).1
    have lift : ∀ {m f}, IsPath lab S' m f → IsPath lab S m f := fun h =>
      ⟨fun i hi => hsub _ (h.mem i hi), h.lt, h.mono⟩
    have hpred : ∀ v ∈ S', v < q → ∃ x ∈ S, x ∉ S' ∧ x < v ∧ lab x v = false ∧
        rankB lab S (u + 1) x = rankB lab S (u + 1) v := by
      intro v hv hvq
      have hvS := hsub v hv
      have hlt : rankB lab S (u + 1) v < u + 1 := by
        refine lt_of_le_of_ne (hble v) (fun h => ?_)
        exact absurd (hqmin v (mem_filter.2 ⟨hvS, h⟩)) (not_le.2 hvq)
      have hne : (lev (rankB lab S (u + 1) v)).Nonempty := ⟨v, mem_filter.2 ⟨hvS, rfl⟩⟩
      set x := (lev (rankB lab S (u + 1) v)).min' hne with hx
      have hxmem : x ∈ lev (rankB lab S (u + 1) v) := Finset.min'_mem _ _
      obtain ⟨hxS, hxb⟩ := mem_filter.1 hxmem
      have hxD : x ∈ D := by
        refine mem_biUnion.2 ⟨_, mem_range.2 hlt, ?_⟩
        rw [dite_eq_left hne]; exact mem_singleton_self _
      have hxv : x < v := by
        refine lt_of_le_of_ne (Finset.min'_le (lev (rankB lab S (u + 1) v)) v
          (mem_filter.2 ⟨hvS, rfl⟩)) (fun h => ?_)
        exact (mem_sdiff.1 hv).2 (h ▸ hxD)
      refine ⟨x, hxS, fun h => (mem_sdiff.1 h).2 hxD, hxv, ?_, hxb⟩
      cases e : lab x v
      · rfl
      · exact absurd (rankB_lt hb hxS hvS hxv e) (by omega)
    have hqout : ∀ w ∈ S, q < w → lab q w = false := by
      intro w hw h
      cases e : lab q w
      · rfl
      · have := rankB_lt hb hqS hw h e
        have := hble w
        omega
    have hb' : Bounded lab S' u := by
      intro m f hf
      by_contra hm
      have hf' : IsPath lab S u f := by
        simpa using (lift hf).sub (i := 0) (l := u) (by omega)
      have hf0 : f 0 ∈ S' := hf.mem 0 (by omega)
      rcases lt_trichotomy (f 0) q with h | h | h
      · obtain ⟨x, hxS, _, hxv, hxl, _⟩ := hpred _ hf0 h
        obtain ⟨g, hg, _⟩ := (lift hf).cons rfl hxS hxv
          (fun _ => by rw [hxl]; exact Bool.false_le _)
        have := hb _ _ hg
        omega
      · have := le_rankD hb hf' h
        omega
      · obtain ⟨g, hg, hg0, _⟩ := hf'.cons rfl hqS h
          (fun _ => by rw [hqout _ (hsub _ hf0) h]; exact Bool.false_le _)
        have := le_rankD hb hg hg0
        omega
    have hc' : (u + 1).choose 2 < S'.card := by
      have h1 : S.card ≤ S'.card + D.card := Finset.card_le_card_sdiff_add_card
      have h2 : (u + 1 + 1).choose 2 = (u + 1) + (u + 1).choose 2 := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
      omega
    obtain ⟨g, hg, hrank⟩ := ih S' hb' hc'
    have hv : g 0 ∈ S' := hg.mem 0 (by omega)
    have hvq : g 0 < q := by
      by_contra h
      rcases eq_or_lt_of_le (not_lt.1 h) with h | h
      · have := le_rankD hb (lift hg) h.symm
        omega
      · obtain ⟨g', hg', hg0, _⟩ := (lift hg).cons rfl hqS h
          (fun _ => by rw [hqout _ (hsub _ hv) h]; exact Bool.false_le _)
        have := le_rankD hb hg' hg0
        omega
    obtain ⟨x, hxS, _, hxv, hxl, hxb⟩ := hpred _ hv hvq
    -- `b(v) ≥ b'(v) + 1`
    have hbv : rankB lab S' u (g 0) + 1 ≤ rankB lab S (u + 1) (g 0) := by
      obtain ⟨h, hh, hh1⟩ := rankB_spec (lab := lab) u hv
      set r := rankB lab S' u (g 0) with hr
      have hw : h 0 ∈ S' := hh.mem 0 (by omega)
      have hwq : h 0 < q := by
        refine lt_of_le_of_lt ?_ hvq
        have : ∀ i, i ≤ r → h 0 ≤ h i := by
          intro i
          induction i with
          | zero => intro _; exact le_rfl
          | succ i ihi => intro hi; exact (ihi (by omega)).trans (hh.lt i (by omega)).le
        exact hh1 ▸ this r le_rfl
      obtain ⟨y, hyS, _, hyv, hyl, _⟩ := hpred _ hw hwq
      obtain ⟨h', hh', _, hh'1, _⟩ := (lift hh).cons rfl hyS hyv
        (fun _ => by rw [hyl]; exact Bool.false_le _)
      have := le_rankB hb hh' (hh'1.trans hh1)
      omega
    obtain ⟨g', hg', hg0, hg1, _⟩ := (lift hg).cons rfl hxS hxv
      (fun _ => by rw [hxl]; exact Bool.false_le _)
    rw [Nat.add_comm] at hg' hg1
    refine ⟨g', hg', ?_⟩
    rw [hg0, hg1, hxb]
    have hd : rankD lab S' u (g u) ≤ rankD lab S (u + 1) (g u) := by
      obtain ⟨h, hh, hh0⟩ := rankD_spec (lab := lab) u (hg.mem u le_rfl)
      exact le_rankD hb (lift hh) hh0
    omega

end Paths

/-! ## Exchanging pieces of paths -/

section Exchange

variable {α : Type*} (z : α → ℕ) (P : ℕ → α → Prop) (R : α → α → Prop)

/-- A sequence `g` of positions `0, …, L` following the step relation `R`,
which finishes at height `L`. -/
def Valid (L : ℕ) (g : ℕ → α) : Prop :=
  (∀ i, i ≤ L → P i (g i)) ∧ (∀ i, i < L → R (g i) (g (i + 1))) ∧ z (g L) = L

/-- Sorting a family of sequences by the heights of their first terms, keeping every length and
every last term, by exchanging initial pieces. -/
theorem sort_paths (M : ℕ)
    (meet : ∀ i v w, i ≤ M → P i v → P i w → z v = z w → v = w)
    (low : ∀ i v, P i v → i ≤ z v)
    (step : ∀ v w, R v w → z w ≤ z v + 1 ∧ z v ≤ z w + 1)
    (flat : ∀ i v w, i < M → P i v → P (i + 1) w → z v = z w → R v w)
    (k : ℕ) (L : Fin k → ℕ) (hL : Monotone L) (hLM : ∀ r, L r ≤ M)
    (g : Fin k → ℕ → α) (hg : ∀ r, Valid z P R (L r) (g r))
    (inj : Function.Injective (fun r => z (g r 0))) :
    ∃ (σ : Equiv.Perm (Fin k)) (g' : Fin k → ℕ → α),
      (∀ r, Valid z P R (L r) (g' r) ∧ g' r 0 = g (σ r) 0 ∧ g' r (L r) = g r (L r)) ∧
      Monotone (fun r => z (g' r 0)) := by
  classical
  let Good : Equiv.Perm (Fin k) → Prop := fun σ => ∃ g' : Fin k → ℕ → α,
    ∀ r, Valid z P R (L r) (g' r) ∧ g' r 0 = g (σ r) 0 ∧ g' r (L r) = g r (L r)
  let Φ : Equiv.Perm (Fin k) → ℕ := fun σ => ∑ r, r.val * z (g (σ r) 0)
  have hne : (univ.filter Good).Nonempty :=
    ⟨1, mem_filter.2 ⟨mem_univ _, g, fun r => ⟨hg r, rfl, rfl⟩⟩⟩
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image _ Φ hne
  obtain ⟨g', hg'⟩ := (mem_filter.1 hσ).2
  refine ⟨σ, g', hg', ?_⟩
  by_contra hmono
  obtain ⟨r, r', hrr, hinv⟩ : ∃ r r' : Fin k, r'.val = r.val + 1 ∧ z (g' r' 0) < z (g' r 0) := by
    cases k with
    | zero => exact absurd (fun a => a.elim0) hmono
    | succ k =>
      rw [Fin.monotone_iff_le_succ] at hmono
      push Not at hmono
      obtain ⟨i, hi⟩ := hmono
      exact ⟨i.castSucc, i.succ, by simp, hi⟩
  have hrne : r ≠ r' := fun h => by rw [h] at hrr; omega
  have hlen : L r ≤ L r' := hL (Fin.le_def.2 (by omega))
  obtain ⟨⟨hP, hR, hend⟩, _, hlast⟩ := hg' r
  obtain ⟨⟨hP', hR', hend'⟩, _, hlast'⟩ := hg' r'
  have hM := hLM r
  have hM' := hLM r'
  -- a place where the two sequences can be exchanged
  obtain ⟨κ, hκ, hsw⟩ : ∃ κ, κ ≤ L r ∧ (g' r κ = g' r' κ ∨
      (κ < L r ∧ R (g' r' κ) (g' r (κ + 1)) ∧ R (g' r κ) (g' r' (κ + 1)))) := by
    by_cases hmeet : ∃ κ, κ ≤ L r ∧ z (g' r κ) = z (g' r' κ)
    · obtain ⟨κ, hκ, e⟩ := hmeet
      exact ⟨κ, hκ, Or.inl (meet κ _ _ (by omega) (hP κ hκ) (hP' κ (by omega)) e)⟩
    push Not at hmeet
    have hfin : z (g' r (L r)) < z (g' r' (L r)) := by
      have h1 := low _ _ (hP' (L r) hlen)
      have h2 := hmeet (L r) le_rfl
      omega
    have hex : ∃ i, i ≤ L r ∧ z (g' r i) < z (g' r' i) := ⟨L r, le_rfl, hfin⟩
    have hspec := Nat.find_spec hex
    have hpos : Nat.find hex ≠ 0 := fun h => by
      rw [h] at hspec; omega
    obtain ⟨κ, hκ⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hκ] at hspec
    have hbefore : z (g' r' κ) < z (g' r κ) := by
      have h1 := Nat.find_min hex (m := κ) (by omega)
      have h2 := hmeet κ (by omega)
      have h3 : ¬ z (g' r κ) < z (g' r' κ) := fun h => h1 ⟨by omega, h⟩
      omega
    have hκL : κ < L r := by omega
    have s1 := step _ _ (hR κ hκL)
    have s2 := step _ _ (hR' κ (by omega))
    have s3 := hspec.2
    rw [Nat.succ_eq_add_one] at s3
    refine ⟨κ, hκL.le, Or.inr ⟨hκL, ?_, ?_⟩⟩
    · exact flat κ _ _ (by omega) (hP' κ (by omega)) (hP (κ + 1) hκL) (by omega)
    · exact flat κ _ _ (by omega) (hP κ hκL.le) (hP' (κ + 1) (by omega)) (by omega)
  -- exchange the initial pieces
  let h : ℕ → α := fun i => if i ≤ κ then g' r' i else g' r i
  let h' : ℕ → α := fun i => if i ≤ κ then g' r i else g' r' i
  have valid : ∀ (a b : ℕ → α) (A B : ℕ), κ ≤ A → κ ≤ B → (∀ i, i ≤ A → P i (a i)) →
      (∀ i, i ≤ B → P i (b i)) → (∀ i, i < A → R (a i) (a (i + 1))) →
      (∀ i, i < B → R (b i) (b (i + 1))) → z (b B) = B →
      (κ < B → a κ = b κ ∨ R (a κ) (b (κ + 1))) → (κ = B → a κ = b κ) →
      Valid z P R B (fun i => if i ≤ κ then a i else b i) ∧
        (if B ≤ κ then a B else b B) = b B := by
    intro a b A B hA hB Pa Pb Ra Rb hz hj hj'
    have hfinal : (if B ≤ κ then a B else b B) = b B := by
      split
      · have e : κ = B := by omega
        rw [← e]; exact hj' e
      · rfl
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_, ?_⟩, hfinal⟩
    · dsimp only; split
      · exact Pa i (by omega)
      · exact Pb i hi
    · dsimp only
      rcases lt_trichotomy i κ with hik | hik | hik
      · rw [ite_eq_left hik.le, ite_eq_left (show i + 1 ≤ κ by omega)]; exact Ra i (by omega)
      · subst hik
        rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
        rcases hj hi with e | e
        · rw [e]; exact Rb _ hi
        · exact e
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact Rb i hi
    · dsimp only; rw [hfinal]; exact hz
  have v1 := valid (g' r') (g' r) (L r') (L r) (by omega) hκ hP' hP hR' hR hend
    (fun hlt => by
      rcases hsw with e | ⟨_, e, _⟩
      · exact Or.inl e.symm
      · exact Or.inr e)
    (fun e => by
      rcases hsw with e' | ⟨hlt, _⟩
      · exact e'.symm
      · omega)
  have v2 := valid (g' r) (g' r') (L r) (L r') hκ (by omega) hP hP' hR hR' hend'
    (fun _ => by
      rcases hsw with e | ⟨_, _, e⟩
      · exact Or.inl e
      · exact Or.inr e)
    (fun e => by
      rcases hsw with e' | ⟨hlt, _⟩
      · exact e'
      · omega)
  let τ : Equiv.Perm (Fin k) := σ * Equiv.swap r r'
  have hτr : τ r = σ r' := by simp [τ]
  have hτr' : τ r' = σ r := by simp [τ]
  have hτ : ∀ j, j ≠ r → j ≠ r' → τ j = σ j := fun j h1 h2 => by
    simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hgood : Good τ := by
    refine ⟨fun j => if j = r then h else if j = r' then h' else g' j, fun j => ?_⟩
    by_cases h1 : j = r
    · subst h1
      simp only [ite_true]
      refine ⟨v1.1, ?_, ?_⟩
      · rw [hτr]; simpa [h] using (hg' r').2.1
      · exact v1.2.trans hlast
    by_cases h2 : j = r'
    · subst h2
      simp only [ite_eq_right h1, ite_true]
      refine ⟨v2.1, ?_, ?_⟩
      · rw [hτr']; simpa [h'] using (hg' r).2.1
      · exact v2.2.trans hlast'
    simp only [ite_eq_right h1, ite_eq_right h2, hτ j h1 h2]
    exact hg' j
  have hle := hmax τ (mem_filter.2 ⟨mem_univ _, hgood⟩)
  have hsplit : ∀ ρ : Equiv.Perm (Fin k), Φ ρ = r.val * z (g (ρ r) 0) + r'.val * z (g (ρ r') 0)
      + ∑ j ∈ (univ.erase r).erase r', j.val * z (g (ρ j) 0) := by
    intro ρ
    have hr' : r' ∈ univ.erase r := mem_erase.2 ⟨hrne.symm, mem_univ _⟩
    simp only [Φ]
    rw [← Finset.add_sum_erase univ _ (mem_univ r), ← Finset.add_sum_erase _ _ hr']
    ring
  have hrest : ∑ j ∈ (univ.erase r).erase r', j.val * z (g (τ j) 0)
      = ∑ j ∈ (univ.erase r).erase r', j.val * z (g (σ j) 0) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [mem_erase, mem_univ, and_true] at hj
    rw [hτ j hj.2 hj.1]
  rw [hsplit τ, hsplit σ, hrest, hτr, hτr', hrr] at hle
  rw [(hg' r).2.1, (hg' r').2.1] at hinv
  nlinarith

end Exchange

/-! ## The theorem -/

section Main

variable {N : ℕ} (C : Coloring N) (n : ℕ)

/-- Slope labels: `true` (label 2) if the edge begins a cap triple, `false` (label 1) otherwise. -/
def slope (v w : Fin N) : Bool := decide (∃ z, w < z ∧ C v w z = false)

/-- On a cap triple the two labels are 2 followed by 1. -/
lemma cap_labels (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q) {x y z : Fin N} (hxy : x < y)
    (hyz : y < z) (h : C x y z = false) : slope C x y = true ∧ slope C y z = false := by
  refine ⟨decide_eq_true ⟨z, hyz, h⟩, decide_eq_false (fun ⟨w, hw, h'⟩ => ?_)⟩
  refine hcap x w ⟨![x, y, z, w], ?_, rfl, rfl, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 (fun a => ?_)
    fin_cases a
    · exact hxy
    · exact hyz
    · exact hw
  · intro a b c hb hc
    have ha : a.val = 0 ∨ a.val = 1 := by have := c.isLt; omega
    rcases ha with ha | ha
    · obtain rfl : a = 0 := Fin.ext ha
      obtain rfl : b = 1 := Fin.ext (by simpa using hb)
      obtain rfl : c = 2 := Fin.ext (by simp at hc; simp; omega)
      exact h
    · obtain rfl : a = 1 := Fin.ext (by simpa using ha)
      obtain rfl : b = 2 := Fin.ext (by simp at hb; simp; omega)
      obtain rfl : c = 3 := Fin.ext (by simp at hc; simp; omega)
      exact h'

/-- A path of labelled edges is a chain of the cup colour, when there is no four-vertex cap. -/
lemma chain_of_path (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q) {S : Finset (Fin N)} {m : ℕ}
    {f : ℕ → Fin N} (hf : IsPath (slope C) S m f) : Chain C true m (f 0) (f m) := by
  have hsm : StrictMono (fun i : Fin (m + 1) => f i.val) :=
    Fin.strictMono_iff_lt_succ.2 (fun i => by simpa using hf.lt i.val i.isLt)
  refine ⟨_, hsm, rfl, rfl, fun i j k hj hk => ?_⟩
  have hi : i.val + 2 ≤ m := by have := k.isLt; omega
  simp only [hk, hj]
  have h1 := hf.lt i.val (by omega)
  have h2 := hf.lt (i.val + 1) (by omega)
  have hm := hf.mono i.val (by omega)
  rw [show i.val + 1 + 1 = i.val + 2 by omega] at h2 ⊢
  cases hC : C (f i.val) (f (i.val + 1)) (f (i.val + 2))
  swap
  · rfl
  exfalso
  obtain ⟨e1, e2⟩ := cap_labels C hcap h1 h2 hC
  rw [e1, e2] at hm
  exact absurd hm (by decide)

/-- Without an `n`-vertex cup, paths have length at most `n - 2`. -/
lemma bounded_slope (hn : 2 ≤ n) (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q)
    (hcup : ∀ p q : Fin N, ¬ Chain C true (n - 1) p q) (S : Finset (Fin N)) :
    Bounded (slope C) S (n - 2) := by
  intro m f hf
  by_contra hm
  exact hcup _ _ (chain_of_path C hcap (hf.sub (i := 0) (l := n - 1) (by omega)))

/-- Admissible lacing witnesses: paths ending at `p` and starting at `q`
whose sizes add to `u + 1`. -/
def Witnesses (u : ℕ) (p q : Fin N) : Prop :=
  ∃ α β, α + β + 2 = u + 1 ∧ (∃ f, IsPath (slope C) univ α f ∧ f α = p) ∧
    ∃ g, IsPath (slope C) univ β g ∧ g 0 = q

/-- Lacing witnesses exist exactly when `b(p) + d(q) ≥ u - 1`. -/
lemma witnesses_iff {u : ℕ} (hu : 1 ≤ u) (hb : Bounded (slope C) univ u) (p q : Fin N) :
    Witnesses C u p q ↔ u - 1 ≤ rankB (slope C) univ u p + rankD (slope C) univ u q := by
  constructor
  · rintro ⟨α, β, h, ⟨f, hf, hf1⟩, g, hg, hg0⟩
    have := le_rankB hb hf hf1
    have := le_rankD hb hg hg0
    omega
  · intro h
    obtain ⟨f, hf, hf1⟩ := rankB_spec (lab := slope C) u (mem_univ p)
    obtain ⟨g, hg, hg0⟩ := rankD_spec (lab := slope C) u (mem_univ q)
    set bp := rankB (slope C) univ u p
    set r := min bp (u - 1) with hr
    have h1 := hg.sub (i := 0) (l := u - 1 - r) (by omega)
    have h2 := hf.sub (i := bp - r) (l := r) (by omega)
    refine ⟨r, u - 1 - r, by omega, ⟨_, h2, ?_⟩, ⟨_, h1, by simpa using hg0⟩⟩
    rw [show bp - r + r = bp by omega]; exact hf1

/-- A path of length `n - 2` with admissible witnesses is a laced cup. -/
lemma laced_of_path (hn : 3 ≤ n) (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q)
    {f : ℕ → Fin N} (hf : IsPath (slope C) univ (n - 2) f)
    (hw : Witnesses C (n - 2) (f 0) (f (n - 2))) : Laced C n (f 0) (f (n - 2)) := by
  obtain ⟨α, β, h, ⟨g, hg, hg1⟩, g', hg', hg0⟩ := hw
  refine ⟨chain_of_path C hcap hf, α, β, by omega, g 0, g' β, ?_, ?_⟩
  · exact hg1 ▸ chain_of_path C hcap hg
  · exact hg0 ▸ chain_of_path C hcap hg'

/-! ### Cells -/

variable (u : ℕ)

/-- `v` starts a path of length `u`. -/
def IsStart (v : Fin N) : Prop := rankD (slope C) univ u v = u

/-- `v` ends a path of length `u`. -/
def IsEnd (v : Fin N) : Prop := rankB (slope C) univ u v = u

/-- No end precedes a start. -/
lemma start_le_end (hb : Bounded (slope C) univ u) {p q : Fin N} (hp : IsStart C u p)
    (hq : IsEnd C u q) : p ≤ q := by
  unfold IsStart at hp
  unfold IsEnd at hq
  by_contra h
  push Not at h
  cases e : slope C q p
  · have := rankD_lt hb (mem_univ q) (mem_univ p) h e
    have h2 : rankD (slope C) univ u q ≤ u := by
      classical exact Nat.findGreatest_le _
    omega
  · have := rankB_lt hb (mem_univ q) (mem_univ p) h e
    have h2 : rankB (slope C) univ u p ≤ u := by
      classical exact Nat.findGreatest_le _
    omega

open scoped Classical in
/-- Which of the three coordinate rules applies: at most the last start `P`, strictly between,
or at least the first end `Q`. -/
noncomputable def zone (v : Fin N) : ℕ :=
  if ∃ p, IsStart C u p ∧ v ≤ p then 0 else if ∃ q, IsEnd C u q ∧ q ≤ v then 2 else 1

/-- The first coordinate of the cell of `v`. -/
noncomputable def cx (v : Fin N) : ℕ :=
  if zone C u v ≤ 1 then rankA (slope C) univ u v else u - rankD (slope C) univ u v

/-- The second coordinate of the cell of `v`. -/
noncomputable def cy (v : Fin N) : ℕ :=
  if zone C u v = 0 then rankB (slope C) univ u v else u - rankC (slope C) univ u v

lemma zone_mono {v w : Fin N} (h : v ≤ w) : zone C u v ≤ zone C u w := by
  classical
  have h1 : (∃ p, IsStart C u p ∧ w ≤ p) → ∃ p, IsStart C u p ∧ v ≤ p :=
    fun ⟨p, hp, hwp⟩ => ⟨p, hp, h.trans hwp⟩
  have h2 : (∃ q, IsEnd C u q ∧ q ≤ v) → ∃ q, IsEnd C u q ∧ q ≤ w :=
    fun ⟨q, hq, hqv⟩ => ⟨q, hq, hqv.trans h⟩
  unfold zone
  by_cases a : ∃ p, IsStart C u p ∧ v ≤ p
  · rw [ite_eq_left a]; exact Nat.zero_le _
  rw [ite_eq_right a, ite_eq_right (mt h1 a)]
  by_cases b : ∃ q, IsEnd C u q ∧ q ≤ v
  · rw [ite_eq_left b, ite_eq_left (h2 b)]
  rw [ite_eq_right b]
  split <;> omega

variable {C u}

lemma cell_bounds (hb : Bounded (slope C) univ u) (v : Fin N) :
    cx C u v ≤ cy C u v ∧ cy C u v ≤ u := by
  have h1 := rankA_le_rankB hb (mem_univ v)
  have h2 := rankC_le_rankD hb (mem_univ v)
  have h3 := rankA_add_rankD hb (mem_univ v)
  have h4 := rankB_add_rankC hb (mem_univ v)
  unfold cx cy
  split_ifs <;> omega

/-- The first coordinate increases strictly on a label-1 edge, the second on a label-2 edge. -/
lemma cell_step (hb : Bounded (slope C) univ u) {v w : Fin N} (h : v < w) :
    (slope C v w = false → cx C u v < cx C u w) ∧
      (slope C v w = true → cy C u v < cy C u w) := by
  have hz := zone_mono C u h.le
  have h3 := rankA_add_rankD hb (mem_univ v)
  have h4 := rankB_add_rankC hb (mem_univ v)
  have h3' := rankA_add_rankD hb (mem_univ w)
  have h4' := rankB_add_rankC hb (mem_univ w)
  constructor
  · intro e
    have a := rankA_lt hb (mem_univ v) (mem_univ w) h e
    have d := rankD_lt hb (mem_univ v) (mem_univ w) h e
    unfold cx
    split_ifs <;> omega
  · intro e
    have b := rankB_lt hb (mem_univ v) (mem_univ w) h e
    have c := rankC_lt hb (mem_univ v) (mem_univ w) h e
    unfold cy
    split_ifs <;> omega

/-- Distinct vertices have distinct cells, and comparable cells occur in product order. -/
lemma lt_of_cell_le (hb : Bounded (slope C) univ u) {v w : Fin N}
    (hx : cx C u v ≤ cx C u w) (hy : cy C u v ≤ cy C u w) (hne : v ≠ w) : v < w := by
  refine lt_of_le_of_ne (not_lt.1 (fun h => ?_)) hne
  have := cell_step hb h
  cases e : slope C w v
  · have := this.1 e; omega
  · have := this.2 e; omega

lemma cell_inj (hb : Bounded (slope C) univ u) {v w : Fin N}
    (hx : cx C u v = cx C u w) (hy : cy C u v = cy C u w) : v = w := by
  by_contra hne
  have h1 := lt_of_cell_le hb hx.le hy.le hne
  have h2 := lt_of_cell_le hb hx.ge hy.ge (Ne.symm hne)
  exact absurd (h1.trans h2) (lt_irrefl _)

/-- A start `p` has cell `(0, b(p))`. -/
lemma cell_start (hb : Bounded (slope C) univ u) {p : Fin N} (hp : IsStart C u p) :
    cx C u p = 0 ∧ cy C u p = rankB (slope C) univ u p := by
  have h0 : zone C u p = 0 := by
    classical exact ite_eq_left ⟨p, hp, le_rfl⟩
  have h1 := rankA_add_rankD hb (mem_univ p)
  unfold IsStart at hp
  unfold cx cy
  rw [h0]
  simp only [zero_le_one, ite_true, and_true]
  omega

/-- An end `q` has cell `(u - d(q), u)`. -/
lemma cell_end (hb : Bounded (slope C) univ u) {q : Fin N} (hq : IsEnd C u q) :
    cx C u q = u - rankD (slope C) univ u q ∧ cy C u q = u := by
  have h1 := rankB_add_rankC hb (mem_univ q)
  have h2 := rankA_add_rankD hb (mem_univ q)
  have h3 := rankC_le_rankD hb (mem_univ q)
  have hq' := hq
  unfold IsEnd at hq'
  by_cases hz : zone C u q = 0
  · -- then `q` is both the last start and the first end
    have hstart : IsStart C u q := by
      classical
      unfold zone at hz
      split_ifs at hz with h
      obtain ⟨p, hp, hqp⟩ := h
      obtain rfl : q = p := le_antisymm hqp (start_le_end C u hb hp hq)
      exact hp
    unfold IsStart at hstart
    unfold cx cy
    rw [hz]
    simp only [zero_le_one, ite_true]
    omega
  · have hz2 : zone C u q = 2 := by
      classical
      unfold zone at hz ⊢
      split_ifs at hz ⊢ with h h'
      · exact absurd trivial (by omega)
      · rfl
      · exact absurd ⟨q, hq, le_rfl⟩ h'
    unfold cx cy
    rw [hz2]
    simp only [show ¬ (2 : ℕ) ≤ 1 by omega, show ¬ (2 : ℕ) = 0 by omega, ite_false, true_and]
    omega

/-- At a vertex which both starts and ends a path of length `u`, the three coordinate rules all
give the cell `(0, u)`. -/
lemma rules_agree (hb : Bounded (slope C) univ u) {v : Fin N} (hs : IsStart C u v)
    (he : IsEnd C u v) : rankA (slope C) univ u v = 0 ∧ rankD (slope C) univ u v = u ∧
      rankB (slope C) univ u v = u ∧ rankC (slope C) univ u v = 0 := by
  have h1 := rankA_add_rankD hb (mem_univ v)
  have h2 := rankB_add_rankC hb (mem_univ v)
  unfold IsStart at hs
  unfold IsEnd at he
  omega

/-- The count of cells: at most `(u+2).choose 2` vertices. -/
lemma card_le (hb : Bounded (slope C) univ u) : N ≤ (u + 2).choose 2 := by
  have := card_le_of_cells (univ : Finset (Fin N)) (cx C u) (cy C u) (u + 1)
    (fun v _ => ⟨(cell_bounds hb v).1, Nat.lt_succ_of_le (cell_bounds hb v).2⟩)
    (fun v _ w _ h1 h2 => cell_inj hb h1 h2)
  simpa using this

/-! ### The reordered graph -/

/-- Vertices of the reordered graph: cell sum first, original order on ties. -/
abbrev W (N : ℕ) := ℕ ×ₗ Fin N

variable (C u)

/-- The first cell coordinate of a vertex of the reordered graph. -/
noncomputable def X (z : W N) : ℕ := cx C u (ofLex z).2
/-- The second cell coordinate of a vertex of the reordered graph. -/
noncomputable def Y (z : W N) : ℕ := cy C u (ofLex z).2

/-- The position of `v` in the new order. -/
noncomputable def key (v : Fin N) : W N := toLex (cx C u v + cy C u v, v)

/-- The labels of the reordered graph: the larger coordinate increment, and the old label if the
increments agree. -/
noncomputable def lab' (z z' : W N) : Bool :=
  if Y C u z' + X C u z < X C u z' + Y C u z then false
  else if X C u z' + Y C u z < Y C u z' + X C u z then true
  else slope C (ofLex z).2 (ofLex z').2

/-- The vertex set of the reordered graph. -/
noncomputable def S' : Finset (W N) := univ.image (key C u)

/-- A unit column step: an edge of the reordered graph to the right with label 1. -/
def R1 (z z' : W N) : Prop :=
  z ∈ S' C u ∧ z' ∈ S' C u ∧ X C u z' = X C u z + 1 ∧
    (Y C u z' + 1 = Y C u z ∧ (ofLex z).2 < (ofLex z').2 ∨ Y C u z' = Y C u z ∨
      Y C u z' = Y C u z + 1 ∧ slope C (ofLex z).2 (ofLex z').2 = false)

/-- A unit row step: an edge of the reordered graph upwards with label 2. -/
def R2 (z z' : W N) : Prop :=
  z ∈ S' C u ∧ z' ∈ S' C u ∧ Y C u z' = Y C u z + 1 ∧
    (X C u z' + 1 = X C u z ∧ (ofLex z).2 < (ofLex z').2 ∨ X C u z' = X C u z ∨
      X C u z' = X C u z + 1 ∧ slope C (ofLex z).2 (ofLex z').2 = true)

/-- A path which goes right one column at a time to `(t, t)`, then up one row at a time. -/
def Turned (t : ℕ) (h g : ℕ → W N) : Prop :=
  (∀ i, i ≤ t → h i ∈ S' C u ∧ X C u (h i) = i) ∧ (∀ i, i < t → R1 C u (h i) (h (i + 1))) ∧
  (∀ i, t ≤ i → i ≤ u → g i ∈ S' C u ∧ Y C u (g i) = i) ∧
  (∀ i, t ≤ i → i < u → R2 C u (g i) (g (i + 1))) ∧ h t = g t

variable {C u}

lemma mem_S' {z : W N} : z ∈ S' C u ↔ z = key C u (ofLex z).2 := by
  constructor
  · intro h
    obtain ⟨v, _, rfl⟩ := mem_image.1 h
    rfl
  · intro h
    exact mem_image.2 ⟨_, mem_univ _, h.symm⟩

lemma key_mem (v : Fin N) : key C u v ∈ S' C u := mem_image_of_mem _ (mem_univ v)

lemma eq_of_cells (hb : Bounded (slope C) univ u) {z z' : W N} (hz : z ∈ S' C u)
    (hz' : z' ∈ S' C u) (hx : X C u z = X C u z') (hy : Y C u z = Y C u z') : z = z' := by
  have : (ofLex z).2 = (ofLex z').2 := cell_inj hb hx hy
  rw [mem_S'.1 hz, mem_S'.1 hz', this]

lemma XY (hb : Bounded (slope C) univ u) (z : W N) : X C u z ≤ Y C u z ∧ Y C u z ≤ u :=
  cell_bounds hb _

/-- The chosen coordinate increases strictly on every edge of the reordered graph, and it is the
coordinate with the larger increment. -/
lemma new_step (hb : Bounded (slope C) univ u) {z z' : W N} (hz : z ∈ S' C u)
    (hz' : z' ∈ S' C u) (h : z < z') :
    (lab' C u z z' = false → X C u z < X C u z' ∧ Y C u z' + X C u z ≤ X C u z' + Y C u z) ∧
    (lab' C u z z' = true → Y C u z < Y C u z' ∧ X C u z' + Y C u z ≤ Y C u z' + X C u z) ∧
    (X C u z + Y C u z ≤ X C u z' + Y C u z') ∧
    (X C u z + Y C u z = X C u z' + Y C u z' → (ofLex z).2 < (ofLex z').2) := by
  have hz1 := mem_S'.1 hz
  have hz1' := mem_S'.1 hz'
  have hlt := h
  rw [hz1, hz1'] at hlt
  unfold key at hlt
  rw [Prod.Lex.toLex_lt_toLex] at hlt
  have hsum : X C u z + Y C u z ≤ X C u z' + Y C u z' := by
    unfold X Y
    rcases hlt with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  have htie : X C u z + Y C u z = X C u z' + Y C u z' → (ofLex z).2 < (ofLex z').2 := by
    intro e
    unfold X Y at e
    rcases hlt with h1 | ⟨_, h2⟩
    · dsimp only at h1; omega
    · exact h2
  have hne : (ofLex z).2 ≠ (ofLex z').2 := by
    intro e
    apply h.ne
    rw [hz1, hz1', e]
  have hdist : ¬ (X C u z = X C u z' ∧ Y C u z = Y C u z') := fun ⟨a, b⟩ =>
    hne (cell_inj hb a b)
  -- equal increments: both positive, so the old order and label apply
  have heq : X C u z' + Y C u z = Y C u z' + X C u z →
      X C u z < X C u z' ∧ Y C u z < Y C u z' := fun e => by omega
  have hold : X C u z < X C u z' → Y C u z < Y C u z' → (ofLex z).2 < (ofLex z').2 :=
    fun a b => lt_of_cell_le hb a.le b.le hne
  refine ⟨fun e => ?_, fun e => ?_, hsum, htie⟩
  · unfold lab' at e
    split_ifs at e with h1 h2
    · omega
    · have q := heq (by omega)
      have := (cell_step hb (hold q.1 q.2)).1 e
      unfold X; unfold X Y at h1 h2 q
      unfold Y
      omega
  · unfold lab' at e
    split_ifs at e with h1 h2
    · omega
    · have q := heq (by omega)
      have := (cell_step hb (hold q.1 q.2)).2 e
      unfold X Y; unfold X Y at h1 h2 q
      omega

lemma increasing {φ : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → φ i < φ (i + 1)) :
    φ a + (b - a) ≤ φ b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have := ih (fun i h1 h2 => h i h1 (by omega))
    have := h b hab (by omega)
    omega

/-- The length bound in the reordered graph, in every restriction: the path changes from label 1
to label 2 at a turn `t`, and `X(start) + length ≤ Y(end)`. -/
lemma new_path (hb : Bounded (slope C) univ u) {T : Finset (W N)} (hT : T ⊆ S' C u) {m : ℕ}
    {f : ℕ → W N} (hf : IsPath (lab' C u) T m f) :
    ∃ t ≤ m, (∀ i, i < t → lab' C u (f i) (f (i + 1)) = false) ∧
      (∀ i, t ≤ i → i < m → lab' C u (f i) (f (i + 1)) = true) ∧
      (∀ i, i ≤ t → X C u (f 0) + i ≤ X C u (f i)) ∧
      (∀ i, i ≤ t → X C u (f i) + (t - i) ≤ X C u (f t)) ∧
      (∀ i, t ≤ i → i ≤ m → Y C u (f t) + (i - t) ≤ Y C u (f i)) ∧
      (∀ i, t ≤ i → i ≤ m → Y C u (f i) + (m - i) ≤ Y C u (f m)) ∧
      X C u (f 0) + m ≤ Y C u (f m) := by
  have hex : ∃ t, t = m ∨ lab' C u (f t) (f (t + 1)) = true := ⟨m, Or.inl rfl⟩
  set t := Nat.find hex with ht
  have htm : t ≤ m := Nat.find_min' hex (Or.inl rfl)
  have h1 : ∀ i, i < t → lab' C u (f i) (f (i + 1)) = false := by
    intro i hi
    have := Nat.find_min hex hi
    push Not at this
    simpa using this.2
  have h2 : ∀ i, t ≤ i → i < m → lab' C u (f i) (f (i + 1)) = true := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro h
      rcases Nat.find_spec hex with e | e
      · omega
      · exact e
    | succ i hi ih =>
      intro h
      have a := hf.mono i h
      rw [ih (by omega)] at a
      revert a
      cases lab' C u (f (i + 1)) (f (i + 1 + 1)) <;> decide
  have hstep : ∀ i, i < m → _ := fun i hi =>
    new_step hb (hT (hf.mem i hi.le)) (hT (hf.mem (i + 1) hi)) (hf.lt i hi)
  have hx : ∀ i, i < t → X C u (f i) < X C u (f (i + 1)) := fun i hi =>
    ((hstep i (by omega)).1 (h1 i hi)).1
  have hy : ∀ i, t ≤ i → i < m → Y C u (f i) < Y C u (f (i + 1)) := fun i hi hi' =>
    ((hstep i hi').2.1 (h2 i hi hi')).1
  have a1 : ∀ i, i ≤ t → X C u (f 0) + i ≤ X C u (f i) := fun i hi => by
    simpa using increasing (φ := fun j => X C u (f j)) (Nat.zero_le i)
      (fun j _ hj => hx j (by omega))
  have a2 : ∀ i, i ≤ t → X C u (f i) + (t - i) ≤ X C u (f t) := fun i hi =>
    increasing (φ := fun j => X C u (f j)) hi (fun j _ hj => hx j hj)
  have a3 : ∀ i, t ≤ i → i ≤ m → Y C u (f t) + (i - t) ≤ Y C u (f i) := fun i hi hi' =>
    increasing (φ := fun j => Y C u (f j)) hi (fun j hj hj' => hy j hj (by omega))
  have a4 : ∀ i, t ≤ i → i ≤ m → Y C u (f i) + (m - i) ≤ Y C u (f m) := fun i hi hi' =>
    increasing (φ := fun j => Y C u (f j)) hi' (fun j hj hj' => hy j (by omega) hj')
  refine ⟨t, htm, h1, h2, a1, a2, a3, a4, ?_⟩
  have := a1 t le_rfl
  have := a3 m htm le_rfl
  have := (XY hb (f t)).1
  omega

lemma bounded_new (hb : Bounded (slope C) univ u) {T : Finset (W N)} (hT : T ⊆ S' C u) :
    Bounded (lab' C u) T u := by
  intro m f hf
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := new_path hb hT hf
  have := (XY hb (f m)).2
  omega

/-- A path of length `u` in the reordered graph goes through the diagonal by unit steps. -/
lemma turned_of_path (hb : Bounded (slope C) univ u) {T : Finset (W N)} (hT : T ⊆ S' C u)
    {f : ℕ → W N} (hf : IsPath (lab' C u) T u f) : ∃ t ≤ u, Turned C u t f f := by
  obtain ⟨t, htu, h1, h2, a1, a2, a3, a4, _⟩ := new_path hb hT hf
  have mem : ∀ i, i ≤ u → f i ∈ S' C u := fun i hi => hT (hf.mem i hi)
  have hx0 := a1 t le_rfl
  have hy1 := a3 u htu le_rfl
  have hxy := (XY hb (f t)).1
  have hyu := (XY hb (f u)).2
  have hXt : X C u (f t) = t := by omega
  have hYt : Y C u (f t) = t := by omega
  have hX : ∀ i, i ≤ t → X C u (f i) = i := fun i hi => by
    have := a1 i hi
    have := a2 i hi
    omega
  have hY : ∀ i, t ≤ i → i ≤ u → Y C u (f i) = i := fun i hi hi' => by
    have := a3 i hi hi'
    have := a4 i hi hi'
    omega
  refine ⟨t, htu, fun i hi => ⟨mem i (by omega), hX i hi⟩, fun i hi => ?_,
    fun i hi hi' => ⟨mem i hi', hY i hi hi'⟩, fun i hi hi' => ?_, rfl⟩
  · have s := new_step hb (mem i (by omega)) (mem (i + 1) (by omega)) (hf.lt i (by omega))
    have e := h1 i hi
    have c := s.1 e
    have x0 := hX i hi.le
    have x1 := hX (i + 1) hi
    refine ⟨mem i (by omega), mem (i + 1) (by omega), by omega, ?_⟩
    have hs := s.2.2.1
    rcases lt_trichotomy (Y C u (f (i + 1))) (Y C u (f i)) with hd | hd | hd
    · exact Or.inl ⟨by omega, s.2.2.2 (by omega)⟩
    · exact Or.inr (Or.inl hd)
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      unfold lab' at e
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at e
      exact e
  · have s := new_step hb (mem i (by omega)) (mem (i + 1) (by omega)) (hf.lt i hi')
    have e := h2 i hi hi'
    have c := s.2.1 e
    have y0 := hY i hi hi'.le
    have y1 := hY (i + 1) (by omega) hi'
    refine ⟨mem i (by omega), mem (i + 1) (by omega), by omega, ?_⟩
    have hs := s.2.2.1
    rcases lt_trichotomy (X C u (f (i + 1))) (X C u (f i)) with hd | hd | hd
    · exact Or.inl ⟨by omega, s.2.2.2 (by omega)⟩
    · exact Or.inr (Or.inl hd)
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      unfold lab' at e
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at e
      exact e

/-- Transfer of a column step: it is a label-1 edge of the old graph. -/
lemma R1_old (hb : Bounded (slope C) univ u) {z z' : W N} (h : R1 C u z z') :
    (ofLex z).2 < (ofLex z').2 ∧ slope C (ofLex z).2 (ofLex z').2 = false := by
  obtain ⟨_, _, hx, hy⟩ := h
  unfold X at hx
  unfold Y at hy
  have hne : (ofLex z).2 ≠ (ofLex z').2 := fun e => by rw [e] at hx; omega
  have hlt : (ofLex z).2 < (ofLex z').2 := by
    rcases hy with ⟨_, h⟩ | h | ⟨h, _⟩
    · exact h
    · exact lt_of_cell_le hb (by omega) (by omega) hne
    · exact lt_of_cell_le hb (by omega) (by omega) hne
  refine ⟨hlt, ?_⟩
  cases e : slope C (ofLex z).2 (ofLex z').2
  · rfl
  have := (cell_step hb hlt).2 e
  rcases hy with ⟨h, _⟩ | h | ⟨_, h⟩
  · omega
  · omega
  · rw [e] at h; exact h

/-- Transfer of a row step: it is a label-2 edge of the old graph. -/
lemma R2_old (hb : Bounded (slope C) univ u) {z z' : W N} (h : R2 C u z z') :
    (ofLex z).2 < (ofLex z').2 ∧ slope C (ofLex z).2 (ofLex z').2 = true := by
  obtain ⟨_, _, hy, hx⟩ := h
  unfold Y at hy
  unfold X at hx
  have hne : (ofLex z).2 ≠ (ofLex z').2 := fun e => by rw [e] at hy; omega
  have hlt : (ofLex z).2 < (ofLex z').2 := by
    rcases hx with ⟨_, h⟩ | h | ⟨h, _⟩
    · exact h
    · exact lt_of_cell_le hb (by omega) (by omega) hne
    · exact lt_of_cell_le hb (by omega) (by omega) hne
  refine ⟨hlt, ?_⟩
  cases e : slope C (ofLex z).2 (ofLex z').2
  swap
  · rfl
  have := (cell_step hb hlt).1 e
  rcases hx with ⟨h, _⟩ | h | ⟨_, h⟩
  · omega
  · omega
  · rw [e] at h; exact h

/-- A turned path is a path of length `u` in the old graph. -/
lemma old_path (hb : Bounded (slope C) univ u) {t : ℕ} (ht : t ≤ u) {h g : ℕ → W N}
    (hT : Turned C u t h g) :
    ∃ f, IsPath (slope C) univ u f ∧ f 0 = (ofLex (h 0)).2 ∧ f u = (ofLex (g u)).2 := by
  obtain ⟨_, h1, _, h2, hm⟩ := hT
  refine ⟨fun i => if i ≤ t then (ofLex (h i)).2 else (ofLex (g i)).2, ?_, by simp, ?_⟩
  swap
  · dsimp only
    split_ifs with hu
    · obtain rfl : u = t := by omega
      rw [hm]
    · rfl
  have edge : ∀ i, i < u →
      (if i ≤ t then (ofLex (h i)).2 else (ofLex (g i)).2) <
        (if i + 1 ≤ t then (ofLex (h (i + 1))).2 else (ofLex (g (i + 1))).2) ∧
      slope C (if i ≤ t then (ofLex (h i)).2 else (ofLex (g i)).2)
        (if i + 1 ≤ t then (ofLex (h (i + 1))).2 else (ofLex (g (i + 1))).2) =
          decide (t ≤ i) := by
    intro i hi
    by_cases hit : i < t
    · rw [ite_eq_left hit.le, ite_eq_left (show i + 1 ≤ t by omega), decide_eq_false (by omega)]
      exact R1_old hb (h1 i hit)
    · have a : (if i ≤ t then (ofLex (h i)).2 else (ofLex (g i)).2) = (ofLex (g i)).2 := by
        split_ifs with h'
        · obtain rfl : i = t := by omega
          rw [hm]
        · rfl
      rw [a, ite_eq_right (show ¬ i + 1 ≤ t by omega), decide_eq_true (by omega)]
      exact R2_old hb (h2 i (by omega) hi)
  refine ⟨fun _ _ => mem_univ _, fun i hi => (edge i hi).1, fun i hi => ?_⟩
  rw [(edge i (by omega)).2, (edge (i + 1) hi).2]
  by_cases a : t ≤ i
  · rw [decide_eq_true a, decide_eq_true (show t ≤ i + 1 by omega)]
  · rw [decide_eq_false a]; exact Bool.false_le _

/-- **Transfer.** A path of length `u` in the reordered graph, in any restriction, is a path of the
old graph with the same directions and the same labels. -/
theorem transfer (hb : Bounded (slope C) univ u) {T : Finset (W N)} (hT : T ⊆ S' C u)
    {f : ℕ → W N} (hf : IsPath (lab' C u) T u f) :
    IsPath (slope C) univ u (fun i => (ofLex (f i)).2) ∧
      ∀ i, i < u → slope C (ofLex (f i)).2 (ofLex (f (i + 1))).2 = lab' C u (f i) (f (i + 1)) := by
  obtain ⟨t, _, hturn⟩ := turned_of_path hb hT hf
  have edge : ∀ i, i < u → (ofLex (f i)).2 < (ofLex (f (i + 1))).2 ∧
      slope C (ofLex (f i)).2 (ofLex (f (i + 1))).2 = lab' C u (f i) (f (i + 1)) := by
    intro i hi
    by_cases hit : i < t
    · have r := hturn.2.1 i hit
      have o := R1_old hb r
      refine ⟨o.1, ?_⟩
      obtain ⟨_, _, hx, hy⟩ := r
      unfold lab'
      split_ifs
      · exact o.2
      · omega
      · rfl
    · have r := hturn.2.2.2.1 i (by omega) hi
      have o := R2_old hb r
      refine ⟨o.1, ?_⟩
      obtain ⟨_, _, hy, hx⟩ := r
      unfold lab'
      split_ifs
      · omega
      · exact o.2
      · rfl
  refine ⟨⟨fun _ _ => mem_univ _, fun i hi => (edge i hi).1, fun i hi => ?_⟩,
    fun i hi => (edge i hi).2⟩
  rw [(edge i (by omega)).2, (edge (i + 1) hi).2]
  exact hf.mono i hi

/-- In any restriction, a path ending at a cell `(0, i)` has length at most `i`. -/
lemma length_le_of_end (hb : Bounded (slope C) univ u) {T : Finset (W N)} (hT : T ⊆ S' C u)
    {m : ℕ} {f : ℕ → W N} (hf : IsPath (lab' C u) T m f) (_ : X C u (f m) = 0) :
    m ≤ Y C u (f m) := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := new_path hb hT hf
  omega

/-- In any restriction, a path starting at a cell `(j, u)` has length at most `u - j`. -/
lemma length_le_of_start (hb : Bounded (slope C) univ u) {T : Finset (W N)} (hT : T ⊆ S' C u)
    {m : ℕ} {f : ℕ → W N} (hf : IsPath (lab' C u) T m f) : m ≤ u - X C u (f 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := new_path hb hT hf
  have := (XY hb (f m)).2
  omega

/-! ### Matching and sorting -/

/-- The bipartite graph of the proof has `k` matched pairs of starts and ends. -/
lemma matching (hu : 1 ≤ u) (hb : Bounded (slope C) univ u) {k : ℕ}
    (hN : (u + 1).choose 2 + k ≤ N) :
    ∃ (t : Fin k → ℕ) (f : Fin k → ℕ → W N), (∀ r, t r ≤ u ∧ Turned C u (t r) (f r) (f r)) ∧
      Function.Injective (fun r => f r 0) ∧ Function.Injective (fun r => f r u) ∧
      ∀ r, X C u (f r u) ≤ Y C u (f r 0) + 1 := by
  classical
  let A := (S' C u).filter (fun z => X C u z = 0)
  let B := (S' C u).filter (fun z => Y C u z = u)
  let E : W N → W N → Prop := fun a b => X C u b ≤ Y C u a + 1 ∧
    ∃ f, IsPath (lab' C u) (S' C u) u f ∧ f 0 = a ∧ f u = b
  obtain ⟨M, CA, CB, hM, hC, hcard⟩ := RainbowSevenCycle.konig_bipartite_matching A B E
  have hkM : k ≤ M.card := by
    by_contra hk
    set T := S' C u \ (CA ∪ CB) with hT
    have hTS : T ⊆ S' C u := sdiff_subset
    have hScard : (S' C u).card = N := by
      rw [S', Finset.card_image_of_injective, card_univ, Fintype.card_fin]
      intro a b h
      have h' := congrArg (fun z : W N => (ofLex z).2) h
      simpa [key] using h'
    have hTcard : (u + 1).choose 2 < T.card := by
      have h1 : (S' C u).card ≤ T.card + (CA ∪ CB).card := Finset.card_le_card_sdiff_add_card
      have h2 := Finset.card_union_le CA CB
      omega
    obtain ⟨f, hf, hrank⟩ := one_path (lab := lab' C u) u hu T (bounded_new hb hTS) hTcard
    obtain ⟨t, _, hturn⟩ := turned_of_path hb hTS hf
    have hf0 : f 0 ∈ T := hf.mem 0 (Nat.zero_le u)
    have hfu : f u ∈ T := hf.mem u le_rfl
    have hX0 : X C u (f 0) = 0 := (hturn.1 0 (Nat.zero_le t)).2
    have hYu : Y C u (f u) = u := by
      obtain ⟨t', ht', hturn'⟩ := turned_of_path hb hTS hf
      exact (hturn'.2.2.1 u ht' le_rfl).2
    have hbT : rankB (lab' C u) T u (f 0) ≤ Y C u (f 0) := by
      obtain ⟨g, hg, hg1⟩ := rankB_spec (lab := lab' C u) u hf0
      have := length_le_of_end hb hTS hg (by rw [hg1]; exact hX0)
      rwa [hg1] at this
    have hdT : rankD (lab' C u) T u (f u) ≤ u - X C u (f u) := by
      obtain ⟨g, hg, hg0⟩ := rankD_spec (lab := lab' C u) u hfu
      have := length_le_of_start hb hTS hg
      rwa [hg0] at this
    have hE : E (f 0) (f u) := by
      refine ⟨?_, f, ⟨fun i hi => hTS (hf.mem i hi), hf.lt, hf.mono⟩, rfl, rfl⟩
      have := (XY hb (f u)).1
      have := (XY hb (f u)).2
      omega
    rcases hC.2.2 (f 0) (mem_filter.2 ⟨hTS hf0, hX0⟩) (f u) (mem_filter.2 ⟨hTS hfu, hYu⟩) hE
      with h | h
    · exact (mem_sdiff.1 hf0).2 (mem_union_left _ h)
    · exact (mem_sdiff.1 hfu).2 (mem_union_right _ h)
  obtain ⟨M', hM', hM'card⟩ := Finset.exists_subset_card_eq hkM
  let e : Fin k ≃ M' := (finCongr hM'card.symm).trans M'.equivFin.symm
  have hmem : ∀ r, (e r).1 ∈ M := fun r => hM' (e r).2
  have hE : ∀ r, E (e r).1.1 (e r).1.2 := fun r => (hM.1 _ (hmem r)).2.2
  have hf : ∀ r, ∃ f, IsPath (lab' C u) (S' C u) u f ∧ f 0 = (e r).1.1 ∧ f u = (e r).1.2 :=
    fun r => (hE r).2
  choose f hf hf0 hfu using hf
  have ht : ∀ r, ∃ t ≤ u, Turned C u t (f r) (f r) := fun r =>
    turned_of_path hb (Subset.refl _) (hf r)
  choose t ht hturn using ht
  have inj : ∀ (π : W N × W N → W N), Set.InjOn π M → ∀ a b, π (e a).1 = π (e b).1 → a = b :=
    fun π h a b hab => e.injective (Subtype.ext (h (hmem a) (hmem b) hab))
  refine ⟨t, f, fun r => ⟨ht r, hturn r⟩, fun a b h => ?_, fun a b h => ?_, fun r => ?_⟩
  · exact inj Prod.fst hM.2.1 a b (by simpa [hf0] using h)
  · exact inj Prod.snd hM.2.2 a b (by simpa [hfu] using h)
  · rw [hf0, hfu]; exact (hE r).1

/-- Sorting keeps the matching inequality: the `r`th end index is at most the `r`th start
index plus one. -/
lemma sorted_le {k : ℕ} (i j : Fin k → ℕ) (h : ∀ r, j r ≤ i r + 1)
    (σ τ : Equiv.Perm (Fin k)) (hi : Monotone (i ∘ σ)) (hj : StrictMono (j ∘ τ)) (r : Fin k) :
    j (τ r) ≤ i (σ r) + 1 := by
  by_contra hc
  have key : ∀ m ∈ Finset.Iic r, τ.symm (σ m) ∈ Finset.Iio r := by
    intro m hm
    rw [Finset.mem_Iio, ← hj.lt_iff_lt]
    have h1 : i (σ m) ≤ i (σ r) := hi (Finset.mem_Iic.1 hm)
    have h2 := h (σ m)
    simp only [Function.comp, Equiv.apply_symm_apply]
    omega
  have := Finset.card_le_card_of_injOn (fun m => τ.symm (σ m)) (s := Finset.Iic r)
    (t := Finset.Iio r) key (fun a _ b _ e => σ.injective (τ.symm.injective e))
  rw [Fin.card_Iic, Fin.card_Iio] at this
  omega

/-- `k` turned paths whose start rows and end columns both increase with the index, with the
matching inequality between them. -/
lemma sorted_paths (hu : 1 ≤ u) (hb : Bounded (slope C) univ u) {k : ℕ}
    (hN : (u + 1).choose 2 + k ≤ N) :
    ∃ (t : Fin k → ℕ) (h g : Fin k → ℕ → W N), (∀ r, t r ≤ u ∧ Turned C u (t r) (h r) (g r)) ∧
      StrictMono (fun r => Y C u (h r 0)) ∧ StrictMono (fun r => X C u (g r u)) ∧
      ∀ r, X C u (g r u) ≤ Y C u (h r 0) + 1 := by
  obtain ⟨t0, f0, hf0, inj0, inju, hle0⟩ := matching hu hb hN
  -- list the paths by their turns
  set π := Tuple.sort t0 with hπ
  let t : Fin k → ℕ := fun r => t0 (π r)
  let f : Fin k → ℕ → W N := fun r => f0 (π r)
  have htm : Monotone t := Tuple.monotone_sort t0
  have htu : ∀ r, t r ≤ u := fun r => (hf0 (π r)).1
  have hT : ∀ r, Turned C u (t r) (f r) (f r) := fun r => (hf0 (π r)).2
  have hstartX : ∀ r, f r 0 ∈ S' C u ∧ X C u (f r 0) = 0 := fun r =>
    (hT r).1 0 (Nat.zero_le _)
  have hendY : ∀ r, f r u ∈ S' C u ∧ Y C u (f r u) = u := fun r =>
    (hT r).2.2.1 u (htu r) le_rfl
  have injY : Function.Injective (fun r => Y C u (f r 0)) := fun a b e =>
    π.injective (inj0 (eq_of_cells hb (hstartX a).1 (hstartX b).1
      (by rw [(hstartX a).2, (hstartX b).2]) e))
  have injX : Function.Injective (fun r => X C u (f r u)) := fun a b e =>
    π.injective (inju (eq_of_cells hb (hendY a).1 (hendY b).1 e
      (by rw [(hendY a).2, (hendY b).2])))
  -- sort the starts: exchange initial pieces of the rightward parts
  obtain ⟨σ, h, hh, hhm⟩ := sort_paths (Y C u) (fun i z => z ∈ S' C u ∧ X C u z = i)
    (R1 C u) u
    (fun i v w _ hv hw e => eq_of_cells hb hv.1 hw.1 (by rw [hv.2, hw.2]) e)
    (fun i v hv => by have := (XY hb v).1; omega)
    (fun v w hvw => by
      obtain ⟨_, _, _, h⟩ := hvw
      omega)
    (fun i v w _ hv hw e => ⟨hv.1, hw.1, by rw [hv.2, hw.2], Or.inr (Or.inl e.symm)⟩)
    k t htm htu f
    (fun r => ⟨(hT r).1, (hT r).2.1, by
      have e := (hT r).2.2.2.2
      rw [e]; exact ((hT r).2.2.1 _ le_rfl (htu r)).2⟩)
    injY
  -- sort the ends: the same exchange, read from the top row downwards
  have htrev : Monotone (fun m : Fin k => u - t m.rev) := fun a b hab => by
    have := htm (Fin.rev_le_rev.2 hab)
    dsimp only
    omega
  obtain ⟨τ, g, hg, hgm⟩ := sort_paths (fun z => u - X C u z)
    (fun i z => z ∈ S' C u ∧ Y C u z + i = u) (fun v w => R2 C u w v) u
    (fun i v w _ hv hw e => eq_of_cells hb hv.1 hw.1
      (by have := (XY hb v); have := (XY hb w); omega) (by omega))
    (fun i v hv => by have := (XY hb v).1; omega)
    (fun v w hvw => by
      obtain ⟨_, _, _, h⟩ := hvw
      have := XY hb v
      have := XY hb w
      omega)
    (fun i v w _ hv hw e => ⟨hw.1, hv.1, by omega, Or.inr (Or.inl (by
      have := XY hb v
      have := XY hb w
      omega))⟩)
    k (fun m => u - t m.rev) htrev (fun _ => Nat.sub_le _ _) (fun m i => f m.rev (u - i))
    (fun m => by
      have hm := htu m.rev
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · have := (hT m.rev).2.2.1 (u - i) (by omega) (Nat.sub_le _ _)
        exact ⟨this.1, by show Y C u (f m.rev (u - i)) + i = u; omega⟩
      · have := (hT m.rev).2.2.2.1 (u - (i + 1)) (by omega) (by omega)
        rwa [show u - (i + 1) + 1 = u - i by omega] at this
      · have e : u - (u - t m.rev) = t m.rev := by omega
        have a := ((hT m.rev).1 (t m.rev) le_rfl).2
        dsimp only
        rw [e, a])
    (fun a b e => by
      have ha := (XY hb (f a.rev u))
      have hb' := (XY hb (f b.rev u))
      dsimp only at e
      rw [Nat.sub_zero] at e
      exact Fin.rev_injective (injX (by dsimp only; omega)))
  -- assemble
  let g' : Fin k → ℕ → W N := fun r i => g r.rev (u - i)
  have hgrev : ∀ r : Fin k, u - (u - t r.rev.rev) = t r := fun r => by
    rw [Fin.rev_rev]; have := htu r; omega
  have hgstart : ∀ r, g' r u = f (τ r.rev).rev u := fun r => by
    have := (hg r.rev).2.1
    simpa [g'] using this
  have hhstart : ∀ r, h r 0 = f (σ r) 0 := fun r => (hh r).2.1
  have hgturn : ∀ r, g' r (t r) = f r (t r) := fun r => by
    have := (hg r.rev).2.2
    rwa [hgrev, Fin.rev_rev] at this
  have hturn : ∀ r, Turned C u (t r) (h r) (g' r) := fun r => by
    have hv := (hh r).1
    have hw := (hg r.rev).1
    have hr := htu r
    refine ⟨hv.1, hv.2.1, fun i hi hi' => ?_, fun i hi hi' => ?_, ?_⟩
    · have := hw.1 (u - i) (by rw [Fin.rev_rev]; omega)
      exact ⟨this.1, by have := this.2; simp only [g']; omega⟩
    · have := hw.2.1 (u - (i + 1)) (by rw [Fin.rev_rev]; omega)
      rwa [show u - (i + 1) + 1 = u - i by omega] at this
    · rw [(hh r).2.2, hgturn, (hT r).2.2.2.2]
  have hY : StrictMono (fun r => Y C u (h r 0)) :=
    hhm.strictMono_of_injective (fun a b e => by
      dsimp only at e
      rw [hhstart, hhstart] at e
      exact σ.injective (injY e))
  have hXm : Monotone (fun r => X C u (g' r u)) := fun a b hab => by
    have := hgm (Fin.rev_le_rev.2 hab)
    dsimp only at this ⊢
    have h1 := XY hb (g a.rev 0)
    have h2 := XY hb (g b.rev 0)
    simp only [g', Nat.sub_self]
    omega
  have hX : StrictMono (fun r => X C u (g' r u)) :=
    hXm.strictMono_of_injective (fun a b e => by
      dsimp only at e
      rw [hgstart, hgstart] at e
      exact Fin.rev_injective (τ.injective (Fin.rev_injective (injX e))))
  refine ⟨t, h, g', fun r => ⟨htu r, hturn r⟩, hY, hX, fun r => ?_⟩
  let ρ : Equiv.Perm (Fin k) := (Fin.revPerm.trans τ).trans Fin.revPerm
  have hρ : ∀ r, g' r u = f (ρ r) u := fun r => by
    simpa [ρ] using hgstart r
  have e1 : (fun r => Y C u (f r 0)) ∘ σ = fun r => Y C u (h r 0) := by
    funext r; simp [hhstart]
  have e2 : (fun r => X C u (f r u)) ∘ ρ = fun r => X C u (g' r u) := by
    funext r; simp [hρ]
  have := sorted_le (fun r => Y C u (f r 0)) (fun r => X C u (f r u))
    (fun r => hle0 (π r)) σ ρ (e1 ▸ hY.monotone) (e2 ▸ hX) r
  rw [hhstart, hρ]
  exact this

end Main

/-! ## The results -/

/-- The one-cup case: more than `(n-1).choose 2` vertices give a laced `(n-1)`-cup. -/
theorem one_laced_cup (n N : ℕ) (hn : 3 ≤ n) (C : Coloring N)
    (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q)
    (hcup : ∀ p q : Fin N, ¬ Chain C true (n - 1) p q) (hN : (n - 1).choose 2 < N) :
    ∃ p q : Fin N, Laced C n p q := by
  have hb := bounded_slope C n (by omega) hcap hcup univ
  have hu : n - 2 + 1 = n - 1 := by omega
  obtain ⟨f, hf, hr⟩ := one_path (lab := slope C) (n - 2) (by omega) univ hb (by simpa [hu])
  exact ⟨_, _, laced_of_path C n hn hcap hf ((witnesses_iff C (by omega) hb _ _).2 hr)⟩

/-- A colouring with no four-vertex cap and no `n`-vertex cup has at most `n.choose 2`
vertices. -/
theorem card_le_choose (n N : ℕ) (hn : 2 ≤ n) (C : Coloring N)
    (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q)
    (hcup : ∀ p q : Fin N, ¬ Chain C true (n - 1) p q) : N ≤ n.choose 2 := by
  have := card_le (bounded_slope C n hn hcap hcup univ)
  rwa [show n - 2 + 2 = n by omega] at this

/-- **Baek's Conjecture 5.** -/
theorem interweaving (n k N : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hN : Nat.choose (n - 1) 2 + k ≤ N) (C : Coloring N)
    (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q)
    (hcup : ∀ p q : Fin N, ¬ Chain C true (n - 1) p q) :
    ∃ p q : Fin k → Fin N, StrictMono p ∧ StrictMono q ∧
      (∀ i j : Fin k, p i ≤ q j) ∧
      ∀ i : Fin k, Laced C n (p i) (q i) := by
  have _ := hk
  have hb := bounded_slope C n (by omega) hcap hcup univ
  have hu : 1 ≤ n - 2 := by omega
  obtain ⟨t, h, g, hT, hY, hX, hle⟩ := sorted_paths (C := C) (u := n - 2) hu hb (k := k)
    (by rwa [show n - 2 + 1 = n - 1 by omega])
  have hpath := fun r => old_path hb (hT r).1 (hT r).2
  choose f hf hf0 hfu using hpath
  have hstart : ∀ r, IsStart C (n - 2) (f r 0) := fun r => by
    refine le_antisymm ?_ (le_rankD hb (hf r) rfl)
    classical exact Nat.findGreatest_le _
  have hend : ∀ r, IsEnd C (n - 2) (f r (n - 2)) := fun r => by
    refine le_antisymm ?_ (le_rankB hb (hf r) rfl)
    classical exact Nat.findGreatest_le _
  have hcs := fun r => cell_start hb (hstart r)
  have hce := fun r => cell_end hb (hend r)
  have hY0 : ∀ r, Y C (n - 2) (h r 0) = cy C (n - 2) (f r 0) := fun r => by
    rw [hf0]; rfl
  have hXu : ∀ r, X C (n - 2) (g r (n - 2)) = cx C (n - 2) (f r (n - 2)) := fun r => by
    rw [hfu]; rfl
  refine ⟨fun r => f r 0, fun r => f r (n - 2), fun a b hab => ?_, fun a b hab => ?_,
    fun i j => start_le_end C _ hb (hstart i) (hend j), fun r => ?_⟩
  · have := hY hab
    dsimp only at this ⊢
    rw [hY0, hY0] at this
    exact lt_of_cell_le hb (by rw [(hcs a).1, (hcs b).1]) this.le
      (fun e => by rw [e] at this; omega)
  · have := hX hab
    dsimp only at this ⊢
    rw [hXu, hXu] at this
    exact lt_of_cell_le hb this.le (by rw [(hce a).2, (hce b).2])
      (fun e => by rw [e] at this; omega)
  · refine laced_of_path C n hn hcap (hf r) ((witnesses_iff C hu hb _ _).2 ?_)
    have h1 := hle r
    rw [hXu, hY0, (hce r).1, (hcs r).2] at h1
    omega

/-- With three vertices and only cap triples, `(0, 1)` and `(1, 2)` are laced `2`-cups: the last
start and the first end coincide. -/
theorem three_vertex_example :
    let C : Coloring 3 := fun _ _ _ => false
    (∀ p q : Fin 3, ¬ Chain C false 3 p q) ∧ (∀ p q : Fin 3, ¬ Chain C true (3 - 1) p q) ∧
      Laced C 3 0 1 ∧ Laced C 3 1 2 := by
  intro C
  have cap : ∀ p q : Fin 3, ¬ Chain C false 3 p q := fun p q ⟨f, hf, _⟩ => by
    simpa using Fintype.card_le_of_injective f hf.injective
  have cup : ∀ p q : Fin 3, ¬ Chain C true (3 - 1) p q := fun p q ⟨f, _, _, _, h⟩ =>
    Bool.false_ne_true (h 0 1 2 rfl rfl)
  have edge : ∀ p q : Fin 3, p < q → Chain C true 1 p q := fun p q h => by
    refine ⟨![p, q], Fin.strictMono_iff_lt_succ.2 (fun a => ?_), rfl, rfl, fun i j k hj hk => ?_⟩
    · fin_cases a; exact h
    · have := k.isLt
      omega
  have point : ∀ p : Fin 3, Chain C true 0 p p := fun p => by
    refine ⟨![p], Fin.strictMono_iff_lt_succ.2 (fun a => a.elim0), rfl, rfl,
      fun i j k hj hk => ?_⟩
    have := k.isLt
    omega
  have laced : ∀ p q : Fin 3, p < q → Laced C 3 p q := fun p q h =>
    ⟨edge p q h, 0, 0, rfl, p, q, point p, point q⟩
  exact ⟨cap, cup, laced 0 1 (by decide), laced 1 2 (by decide)⟩

/-- The hypotheses with `k` cups force `k ≤ n - 1`; in particular `k ≥ n` is impossible. -/
theorem lt_of_hypotheses (n k N : ℕ) (hn : 2 ≤ n) (hN : Nat.choose (n - 1) 2 + k ≤ N)
    (C : Coloring N) (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q)
    (hcup : ∀ p q : Fin N, ¬ Chain C true (n - 1) p q) : k < n := by
  have h := card_le_choose n N hn C hcap hcup
  have e : n.choose 2 = (n - 1) + (n - 1).choose 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_sub_cancel]
  omega

/-- Definition 4.4 of Baek: cups from `p` to `r` and from `q` to `s` are interweaved if
`p < q ≤ r < s`. -/
def Interweaved {V : Type*} [LinearOrder V] (p r q s : V) : Prop := p < q ∧ q ≤ r ∧ r < s

/-- For at least two cups, an indexing with `p₁ < ⋯ < pₖ ≤ q₁ < ⋯ < qₖ` exists exactly when
the cups are pairwise interweaved. -/
theorem mutually_interweaved_iff {V : Type*} [LinearOrder V] {k : ℕ} (hk : 2 ≤ k)
    (p q : Fin k → V) :
    (∃ σ : Equiv.Perm (Fin k), StrictMono (p ∘ σ) ∧ StrictMono (q ∘ σ) ∧
      ∀ i j, p (σ i) ≤ q (σ j)) ↔
    Pairwise (fun i j => Interweaved (p i) (q i) (p j) (q j) ∨
      Interweaved (p j) (q j) (p i) (q i)) := by
  constructor
  · rintro ⟨σ, hp, hq, hpq⟩ i j hij
    have key : ∀ a b : Fin k, a < b → Interweaved (p (σ a)) (q (σ a)) (p (σ b)) (q (σ b)) :=
      fun a b hab => ⟨hp hab, hpq b a, hq hab⟩
    rcases lt_or_gt_of_ne (σ.symm.injective.ne hij) with h | h
    · exact Or.inl (by simpa using key _ _ h)
    · exact Or.inr (by simpa using key _ _ h)
  · intro h
    have pinj : Function.Injective p := fun a b e => by
      by_contra hab
      rcases h hab with h | h
      · exact h.1.ne e
      · exact h.1.ne e.symm
    refine ⟨Tuple.sort p, ?_⟩
    have hp : StrictMono (p ∘ Tuple.sort p) :=
      (Tuple.monotone_sort p).strictMono_of_injective (pinj.comp (Tuple.sort p).injective)
    have key : ∀ a b : Fin k, a < b → Interweaved (p (Tuple.sort p a)) (q (Tuple.sort p a))
        (p (Tuple.sort p b)) (q (Tuple.sort p b)) := fun a b hab => by
      rcases h ((Tuple.sort p).injective.ne hab.ne) with h | h
      · exact h
      · exact absurd h.1 (not_lt.2 (hp hab).le)
    have hq : StrictMono (q ∘ Tuple.sort p) := fun a b hab => (key a b hab).2.2
    refine ⟨hp, hq, fun i j => ?_⟩
    let first : Fin k := ⟨0, by omega⟩
    let last : Fin k := ⟨k - 1, by omega⟩
    have hfl : first < last := Fin.lt_def.2 (show 0 < k - 1 by omega)
    exact (hp.monotone (Fin.le_def.2 (show i.val ≤ k - 1 by omega))).trans
      ((key _ _ hfl).2.1.trans (hq.monotone (Fin.le_def.2 (Nat.zero_le _))))

/-! ### Further claims of the written pages -/

section Further
open Finset

variable {N u : ℕ} {C : Coloring N}

/-- Inequality (1): for a start `p` and an end `q`, witnesses exist iff `j ≤ i + 1`. -/
theorem witnesses_iff_cells (hu : 1 ≤ u) (hb : Bounded (slope C) univ u) {p q : Fin N}
    (hp : IsStart C u p) (hq : IsEnd C u q) :
    Witnesses C u p q ↔ cx C u q ≤ cy C u p + 1 := by
  rw [witnesses_iff C hu hb, (cell_start hb hp).2, (cell_end hb hq).1]
  have h := rankA_add_rankD hb (mem_univ q)
  omega

/-- In any restriction of the reordered graph, witnesses for a path of length `u` from a
`(0, i)` cell to a `(j, u)` cell give `j ≤ i + 1`. -/
theorem restricted_witnesses_le (hb : Bounded (slope C) univ u) {T : Finset (W N)}
    (hT : T ⊆ S' C u) {f : ℕ → W N} (h0 : X C u (f 0) = 0) (_hu : Y C u (f u) = u)
    {a b : ℕ} (hab : a + b + 2 = u + 1) {g g' : ℕ → W N}
    (hg : IsPath (lab' C u) T a g) (hg1 : g a = f 0)
    (hg' : IsPath (lab' C u) T b g') (hg0 : g' 0 = f u) :
    X C u (f u) ≤ Y C u (f 0) + 1 := by
  have h1 := length_le_of_end hb hT hg (by rw [hg1]; exact h0)
  have h2 := length_le_of_start hb hT hg'
  rw [hg1] at h1
  rw [hg0] at h2
  have := (XY hb (f u)).1
  have := (XY hb (f u)).2
  omega

/-- When the coordinate increments of a forward edge agree, both are positive and the direction
agrees with the old order. -/
theorem equal_increments (hb : Bounded (slope C) univ u) {z z' : W N} (hz : z ∈ S' C u)
    (hz' : z' ∈ S' C u) (h : z < z') (e : X C u z' + Y C u z = Y C u z' + X C u z) :
    X C u z < X C u z' ∧ Y C u z < Y C u z' ∧ (ofLex z).2 < (ofLex z').2 := by
  have s := (new_step hb hz hz' h).2.2
  have hne : (ofLex z).2 ≠ (ofLex z').2 := fun e' => h.ne (by
    rw [mem_S'.1 hz, mem_S'.1 hz', e'])
  have hx : X C u z < X C u z' := by
    by_contra c
    by_cases t : X C u z + Y C u z = X C u z' + Y C u z'
    · exact hne (cell_inj hb (show X C u z = X C u z' by omega)
        (show Y C u z = Y C u z' by omega))
    · omega
  have hy : Y C u z < Y C u z' := by omega
  exact ⟨hx, hy, lt_of_cell_le hb hx.le hy.le hne⟩

lemma R1_new (hb : Bounded (slope C) univ u) {z z' : W N} (h : R1 C u z z') :
    z < z' ∧ lab' C u z z' = false := by
  have o := R1_old hb h
  obtain ⟨hz, hz', hx, hy⟩ := h
  have hlt : z < z' := by
    rw [mem_S'.1 hz, mem_S'.1 hz']
    unfold key
    rw [Prod.Lex.toLex_lt_toLex]
    unfold X at hx
    unfold Y at hy
    rcases lt_or_eq_of_le (show cx C u (ofLex z).2 + cy C u (ofLex z).2 ≤
        cx C u (ofLex z').2 + cy C u (ofLex z').2 by omega) with c | c
    · exact Or.inl c
    · exact Or.inr ⟨c, o.1⟩
  refine ⟨hlt, ?_⟩
  unfold lab'
  split_ifs
  · rfl
  · omega
  · exact o.2

lemma R2_new (hb : Bounded (slope C) univ u) {z z' : W N} (h : R2 C u z z') :
    z < z' ∧ lab' C u z z' = true := by
  have o := R2_old hb h
  obtain ⟨hz, hz', hy, hx⟩ := h
  have hlt : z < z' := by
    rw [mem_S'.1 hz, mem_S'.1 hz']
    unfold key
    rw [Prod.Lex.toLex_lt_toLex]
    unfold Y at hy
    unfold X at hx
    rcases lt_or_eq_of_le (show cx C u (ofLex z).2 + cy C u (ofLex z).2 ≤
        cx C u (ofLex z').2 + cy C u (ofLex z').2 by omega) with c | c
    · exact Or.inl c
    · exact Or.inr ⟨c, o.1⟩
  refine ⟨hlt, ?_⟩
  unfold lab'
  split_ifs
  · omega
  · rfl
  · exact o.2

/-- A turned path (in particular each sorted path) is an admissible path of length `u` of the
reordered graph. -/
theorem turned_isPath (hb : Bounded (slope C) univ u) {t : ℕ} (ht : t ≤ u) {h g : ℕ → W N}
    (hT : Turned C u t h g) :
    ∃ f, IsPath (lab' C u) (S' C u) u f ∧ f 0 = h 0 ∧ f u = g u := by
  obtain ⟨m1, h1, m2, h2, hm⟩ := hT
  refine ⟨fun i => if i ≤ t then h i else g i, ?_, by simp, ?_⟩
  swap
  · show (if u ≤ t then h u else g u) = g u
    split_ifs with hu
    · obtain rfl : u = t := by omega
      exact hm
    · rfl
  have edge : ∀ i, i < u →
      (if i ≤ t then h i else g i) < (if i + 1 ≤ t then h (i + 1) else g (i + 1)) ∧
      lab' C u (if i ≤ t then h i else g i) (if i + 1 ≤ t then h (i + 1) else g (i + 1)) =
        decide (t ≤ i) := by
    intro i hi
    by_cases hit : i < t
    · rw [ite_eq_left hit.le, ite_eq_left (show i + 1 ≤ t by omega), decide_eq_false (by omega)]
      exact R1_new hb (h1 i hit)
    · have a : (if i ≤ t then h i else g i) = g i := by
        split_ifs with h'
        · obtain rfl : i = t := by omega
          exact hm
        · rfl
      rw [a, ite_eq_right (show ¬ i + 1 ≤ t by omega), decide_eq_true (by omega)]
      exact R2_new hb (h2 i (by omega) hi)
  refine ⟨fun i hi => ?_, fun i hi => (edge i hi).1, fun i hi => ?_⟩
  · show (if i ≤ t then h i else g i) ∈ S' C u
    split_ifs with a
    · exact (m1 i a).1
    · exact (m2 i (by omega) hi).1
  · rw [(edge i (by omega)).2, (edge (i + 1) hi).2]
    by_cases a : t ≤ i
    · rw [decide_eq_true a, decide_eq_true (show t ≤ i + 1 by omega)]
    · rw [decide_eq_false a]; exact Bool.false_le _

/-- A cup or cap may be shortened at either end. -/
lemma Chain.shorten {b : Bool} {m : ℕ} {p q : Fin N} (h : Chain C b m p q) {i l : ℕ}
    (hil : i + l ≤ m) :
    ∃ p' q', Chain C b l p' q' ∧ (i = 0 → p' = p) ∧ (i + l = m → q' = q) := by
  obtain ⟨f, hf, h0, h1, hc⟩ := h
  let g : Fin (l + 1) → Fin N := fun j => f ⟨i + j.val, by have := j.isLt; omega⟩
  have hg : StrictMono g := fun a c hac => hf (by
    have : a.val < c.val := hac
    exact Fin.lt_def.2 (by dsimp only; omega))
  refine ⟨g 0, g (Fin.last l), ⟨g, hg, rfl, rfl, fun x y z hy hz =>
    hc _ _ _ (by dsimp only; omega) (by dsimp only; omega)⟩, fun hi => ?_, fun hi => ?_⟩
  · rw [← h0]
    exact congrArg f (Fin.ext (by simp [hi]))
  · rw [← h1]
    exact congrArg f (Fin.ext (by simp [hi]))

/-- Longer witnesses suffice: they may be shortened at their free ends. -/
theorem laced_of_le {n : ℕ} (hn : 3 ≤ n) {p q s t : Fin N} (h : Chain C true (n - 2) p q)
    {a b : ℕ} (hab : n - 3 ≤ a + b) (ha : Chain C true a s p) (hb : Chain C true b q t) :
    Laced C n p q := by
  obtain ⟨s', q1, h1, _, e1⟩ := ha.shorten (i := a - min a (n - 3)) (l := min a (n - 3))
    (by omega)
  obtain ⟨p2, t', h2, e2, _⟩ := hb.shorten (i := 0) (l := n - 3 - min a (n - 3)) (by omega)
  rw [e1 (by omega)] at h1
  rw [e2 rfl] at h2
  exact ⟨h, _, _, by omega, s', t', h1, h2⟩

/-- Block of a vertex in the extremal colouring: block `b` has `b + 1` vertices. -/
def block (v : ℕ) : ℕ :=
  Nat.find (p := fun b => v < (b + 2).choose 2)
    ⟨v, by rw [Nat.choose_succ_succ', Nat.choose_one_right]; omega⟩

/-- The hypotheses are satisfiable for every `n ≥ 2` with `n.choose 2` vertices, so
`card_le_choose` is sharp. -/
theorem extremal_example (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : Coloring (n.choose 2), (∀ p q, ¬ Chain C false 3 p q) ∧
      ∀ p q, ¬ Chain C true (n - 1) p q := by
  have spec : ∀ v, v < (block v + 2).choose 2 := fun v => Nat.find_spec (p := fun b => v < (b + 2).choose 2) _
  have low : ∀ v, (block v + 1).choose 2 ≤ v := by
    intro v
    rcases Nat.eq_zero_or_pos (block v) with h | h
    · rw [h]; simp
    · have := Nat.find_min (p := fun b => v < (b + 2).choose 2)
        ⟨v, by rw [Nat.choose_succ_succ', Nat.choose_one_right]; omega⟩
        (m := block v - 1) (show block v - 1 < block v by omega)
      rw [show block v - 1 + 2 = block v + 1 by omega] at this
      omega
  have mono : ∀ v w, v ≤ w → block v ≤ block w := fun v w h =>
    Nat.find_min' _ (lt_of_le_of_lt h (spec w))
  refine ⟨fun x y z => !decide (block x.val < block y.val ∧ block y.val = block z.val),
    fun p q ⟨f, hf, _, _, h⟩ => ?_, fun p q ⟨f, hf, _, _, h⟩ => ?_⟩
  · have a := h 0 1 2 rfl rfl
    have b := h 1 2 3 rfl rfl
    simp at a b
    omega
  · have key : ∀ i (hi : i < n - 1 + 1), i ≤ block (f ⟨i, hi⟩).val ∧
        (block (f ⟨i, hi⟩).val = block (f 0).val ∨ ∃ j, ∃ hj : j + 1 = i,
          block (f ⟨j, by omega⟩).val < block (f ⟨i, hi⟩).val) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨Nat.zero_le _, Or.inl rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨h1, h2⟩ := ih (by omega)
        have hstep : (f ⟨i, by omega⟩).val < (f ⟨i + 1, hi⟩).val :=
          hf (show (⟨i, by omega⟩ : Fin (n - 1 + 1)) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
        rcases lt_or_eq_of_le (mono _ _ hstep.le) with c | c
        · exact ⟨by omega, Or.inr ⟨i, rfl, c⟩⟩
        have h0 : block (f ⟨i, by omega⟩).val = block (f 0).val := by
          rcases h2 with h2 | ⟨j, hj, h2⟩
          · exact h2
          · have := h ⟨j, by omega⟩ ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp; omega) rfl
            simp at this
            omega
        refine ⟨?_, Or.inl (c ▸ h0)⟩
        have count : ∀ m (hm : m < n - 1 + 1), (f 0).val + m ≤ (f ⟨m, hm⟩).val := by
          intro m
          induction m with
          | zero => intro _; exact le_rfl
          | succ m ihm =>
            intro hm
            have := ihm (by omega)
            have : (f ⟨m, by omega⟩).val < (f ⟨m + 1, hm⟩).val :=
              hf (show (⟨m, by omega⟩ : Fin (n - 1 + 1)) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
            omega
        have a := count (i + 1) hi
        have b := spec (f ⟨i + 1, hi⟩).val
        have d := low (f 0).val
        rw [← c, h0, show (block (f 0).val + 2).choose 2 = (block (f 0).val + 1) +
            (block (f 0).val + 1).choose 2 by
          rw [Nat.choose_succ_succ', Nat.choose_one_right]] at b
        rw [← c, h0]
        omega
    have a := (key (n - 1) (by omega)).1
    have b := low (f ⟨n - 1, by omega⟩).val
    have c := (f ⟨n - 1, by omega⟩).isLt
    have d : n.choose 2 ≤ (block (f ⟨n - 1, by omega⟩).val + 1).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    omega

/-- Non-vacuity of the main theorem for every `n ≥ 3`, at the largest possible `k = n - 1`. -/
theorem interweaving_sharp (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : Coloring (n.choose 2), (∀ p q, ¬ Chain C false 3 p q) ∧
      (∀ p q, ¬ Chain C true (n - 1) p q) ∧
      ∃ p q : Fin (n - 1) → Fin (n.choose 2), StrictMono p ∧ StrictMono q ∧
        (∀ i j, p i ≤ q j) ∧ ∀ i, Laced C n (p i) (q i) := by
  obtain ⟨C, h1, h2⟩ := extremal_example n (by omega)
  have e : (n - 1).choose 2 + (n - 1) ≤ n.choose 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show (m + 1).choose 2 = m + m.choose 2 by
      rw [Nat.choose_succ_succ', Nat.choose_one_right], Nat.add_sub_cancel]
    omega
  exact ⟨C, h1, h2, interweaving n (n - 1) _ hn (by omega) e C h1 h2⟩

end Further

end BaekLacedCups
