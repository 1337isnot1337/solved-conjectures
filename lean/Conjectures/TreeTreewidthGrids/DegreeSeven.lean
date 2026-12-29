import Conjectures.TreeTreewidthGrids.Gadget
import Conjectures.TreeTreewidthGrids.Planes
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Graphs of maximum degree seven with unbounded tree-treewidth

* `foam n`: a graph with `408 n³` vertices and maximum degree at most seven.
* `le_treeTreewidth_foam`: its tree-treewidth is at least `n / 2 - 1`.
* `not_bounded_degree_seven`: graphs of maximum degree seven have unbounded tree-treewidth.

The graph was found by a computer search as a triangulation of three families of surfaces in a cube of
`n³` cells. The proof does not use this description. Every vertex, edge and square of the `n × n × n` grid
has a carrier in the graph. This is a set of vertices whose triangle complex is connected with vanishing
first cohomology modulo two. The carriers of cells in different parallel layers of the grid are disjoint.
The general form `exists_hitting_set_of_carrier` of Theorem 2 is applied to unions of three layers.
-/

namespace TreeTreewidthGrids

open SimpleGraph Function
open scoped Classical

namespace Gadget

/-! ## The checks -/

attribute [local irreducible] table

lemma entry_lt (s j : ℕ) : entry s j < 32768 := by
  rw [entry]
  exact Nat.mod_lt _ (by norm_num)

section Check

variable {V : Type*} {G : SimpleGraph V} {φ : ℕ → V} {T : List ℕ}
  (hφ : ∀ c ∈ T, ∀ c' ∈ T, Near G (φ c) (φ c') ↔ nearB c c' = true)

include hφ

lemma conn_of_grow : ∀ (n : ℕ) (seen rest : List ℕ), (∀ c ∈ seen, c ∈ T) → (∀ c ∈ rest, c ∈ T) →
    grow n seen rest = true → (ind G (φ '' {c | c ∈ seen})).Conn →
    (ind G (φ '' {c | c ∈ seen ∨ c ∈ rest})).Conn
  | 0, seen, rest, _, _, h, hc => by
    rw [List.isEmpty_iff.1 h]
    simpa using hc
  | n + 1, seen, rest, hs, hr, h, hc => by
    have h1 := conn_of_grow n _ _ (fun c hc => ?_) (fun c hc => hr c (List.mem_filter.1 hc).1) h ?_
    · convert h1 using 3
      ext c
      simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_filter, Bool.not_eq_true']
      cases seen.any (nearB · c) <;> simp [or_comm]
    · rcases List.mem_append.1 hc with hc | hc
      exacts [hr c (List.mem_filter.1 hc).1, hs c hc]
    · convert conn_append hc (B := φ '' {c | c ∈ rest.filter fun y => seen.any (nearB · y)}) ?_ using 2
      · rw [← Set.image_union]
        congr 1
        ext c
        simp only [Set.mem_ofPred_eq, List.mem_append, Set.mem_union]
        exact or_comm
      · rintro _ ⟨c, hc, rfl⟩
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
        obtain ⟨x, hx, h3⟩ := List.any_eq_true.1 h2
        exact ⟨φ x, ⟨x, hx, rfl⟩, (hφ x (hs x hx) c (hr c h1)).2 h3⟩

lemma conn_of_connected {l : List ℕ} (hl : ∀ c ∈ l, c ∈ T) (h : connected l = true) :
    (ind G (φ '' {c | c ∈ l})).Conn := by
  cases l with
  | nil => exact absurd h (by simp [connected])
  | cons x r =>
    have := conn_of_grow hφ 7 [x] r (by simpa using hl x (by simp)) (fun c hc => hl c (by simp [hc])) h
      (by simpa using (good_singleton G (φ x)).1)
    simpa using this

lemma good_of_run : ∀ (S : ℕ) (l : List ℕ) (A : Set ℕ), (∀ c, S.testBit c = true ↔ c ∈ A) →
    (∀ c ∈ A, c ∈ T) → (∀ c ∈ l, c ∈ T) → run S l = true → (ind G (φ '' A)).Good →
    (ind G (φ '' (A ∪ {c | c ∈ l}))).Good
  | S, [], A, _, _, _, _, hg => by simpa using hg
  | S, c :: l, A, hS, hA, hl, h, hg => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have hc : c ∈ T := hl c (by simp)
    have h3 : (ind G (φ '' (insert c A))).Good := by
      by_cases hcA : c ∈ A
      · rwa [Set.insert_eq_of_mem hcA]
      rw [Set.image_insert_eq]
      refine good_insert hg ?_
      have h4 : ∀ a, a ∈ earlier S c ↔ a ∈ A ∧ nearB c a = true := by
        intro a
        simp only [earlier, List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true, hS, nearB,
          Bool.or_eq_true, beq_iff_eq, link, List.any_eq_true]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, h5, h6⟩
          exact ⟨h5, Or.inr ⟨⟨j, hj, rfl⟩, h6⟩⟩
        · rintro ⟨h5, rfl | ⟨⟨j, hj, h6⟩, h7⟩⟩
          · exact absurd h5 hcA
          · exact ⟨⟨j, hj, h6⟩, h5, h7⟩
      have h5 := conn_of_connected hφ (l := earlier S c) (fun a ha => hA a ((h4 a).1 ha).1) h1
      convert h5 using 2
      ext w
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, h6⟩
        exact ⟨a, (h4 a).2 ⟨ha, (hφ c hc a (hA a ha)).1 h6⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨h6, h7⟩ := (h4 a).1 ha
        exact ⟨⟨a, h6, rfl⟩, (hφ c hc a (hA a h6)).2 h7⟩
    have := good_of_run (S ||| 2 ^ c) l (insert c A) (fun a => by
      rw [Nat.testBit_or, Bool.or_eq_true, hS, Nat.testBit_two_pow, decide_eq_true_eq, Set.mem_insert_iff,
        or_comm, eq_comm]) (by
      rintro a (rfl | ha)
      exacts [hc, hA a ha]) (fun a ha => hl a (by simp [ha])) h2 h3
    convert this using 3
    ext a
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
    tauto

lemma good_of_checkTile (h : checkTile T = true) : (ind G (φ '' {c | c ∈ T})).Good := by
  cases T with
  | nil => exact absurd h (by simp [checkTile])
  | cons c l =>
    have := good_of_run hφ (2 ^ c) l {c} (fun a => by
      rw [Nat.testBit_two_pow, decide_eq_true_eq, Set.mem_singleton_iff, eq_comm]) (by simp)
      (fun a ha => by simp [ha]) h (by simpa using good_singleton G (φ c))
    convert this using 3
    ext a
    simp

end Check

lemma testBit_mask (l : List ℕ) (c : ℕ) : (mask l).testBit c = true ↔ c ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    change (mask l ||| 2 ^ a).testBit c = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons,
      or_comm, eq_comm]

end Gadget

open Gadget

attribute [local irreducible] table

/-! ## The graph -/

/-- `v` is one of the seven entries at `u`. -/
def Arc {n : ℕ} (u v : (Fin 3 → Fin n) × Fin 408) : Prop :=
  ∃ j < 7, v.2.val = entry u.2 j % 512 ∧
    ∀ i, (v.1 i).val + 1 = (u.1 i).val + digit i (entry u.2 j)

/-- The part of the periodic graph in a cube of `n³` cells. -/
def foam (n : ℕ) : SimpleGraph ((Fin 3 → Fin n) × Fin 408) where
  Adj u v := u ≠ v ∧ Arc u v ∧ Arc v u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The maximum degree is at most seven.** -/
theorem degree_foam_le (n : ℕ) (u : (Fin 3 → Fin n) × Fin 408) : (foam n).degree u ≤ 7 := by
  have h : ∀ v ∈ (foam n).neighborFinset u, ∃ j < 7, v.2.val = entry u.2 j % 512 ∧
      ∀ i, (v.1 i).val + 1 = (u.1 i).val + digit i (entry u.2 j) := fun v hv =>
    ((foam n).mem_neighborFinset u v |>.1 hv).2.1
  choose! f hf hf' using h
  rw [← card_neighborFinset_eq_degree, ← Finset.card_range 7]
  refine Finset.card_le_card_of_injOn f (fun v hv => Finset.mem_coe.2 (Finset.mem_range.2 (hf v hv)))
    fun v hv w hw h => ?_
  obtain ⟨h1, h2⟩ := hf' v hv
  obtain ⟨h3, h4⟩ := hf' w hw
  refine Prod.ext (funext fun i => Fin.ext ?_) (Fin.ext ?_)
  · have h5 := h2 i
    have h6 := h4 i
    rw [h] at h5
    omega
  · rw [h1, h3, h]

/-! ## Carriers -/

variable {n : ℕ}

/-- The vertex with the code `c`, if the base cell is `m`. -/
def place (m : Fin 3 → Fin n) (c : ℕ) : (Fin 3 → Fin n) × Fin 408 :=
  (fun i => if h : (m i).val + digit i c - 1 < n then ⟨_, h⟩ else m i,
    ⟨c % 512 % 408, Nat.mod_lt _ (by norm_num)⟩)

/-- The code `c` belongs to a cell in the directions `δ`. -/
def Valid (δ : Fin 3 → Bool) (c : ℕ) : Prop :=
  c % 512 < 408 ∧ c < 32768 ∧ ∀ i, digit i c = 1 ∨ (digit i c = 2 ∧ δ i = true)

lemma valid_of_mem {δ : Fin 3 → Bool} {c : ℕ} (h : c ∈ tile δ) : Valid δ c := by
  have := List.all_eq_true.1 (check_cells δ) c h
  simpa [Valid, and_assoc] using this

lemma place_fst {δ : Fin 3 → Bool} {m : Fin 3 → Fin n} (hm : ∀ i, δ i = true → (m i).val + 1 < n)
    {c : ℕ} (hc : Valid δ c) (i : Fin 3) : ((place m c).1 i).val + 1 = (m i).val + digit i c := by
  have h1 := (m i).2
  have h0 := hc.2.2 i
  generalize hd : digit i c = d at h0
  have h : (m i).val + d - 1 < n := by
    rcases h0 with h | ⟨h, h'⟩
    · omega
    · have := hm i h'; omega
  have h2 : ((place m c).1 i).val = (m i).val + d - 1 := by
    simp only [place, hd, h, dite_true]
  omega

lemma place_snd {δ : Fin 3 → Bool} (m : Fin 3 → Fin n) {c : ℕ} (hc : Valid δ c) :
    (place m c).2.val = c % 512 := by
  change c % 512 % 408 = c % 512
  exact Nat.mod_eq_of_lt hc.1

lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i; exacts [h0, h1, h2]⟩

lemma digit_zero (c : ℕ) : digit 0 c = c / 512 % 4 := rfl
lemma digit_one (c : ℕ) : digit 1 c = c / 2048 % 4 := rfl
lemma digit_two (c : ℕ) : digit 2 c = c / 8192 % 4 := rfl

lemma eq_of_digit {c c' : ℕ} (hc : c < 32768) (hc' : c' < 32768) (h : c % 512 = c' % 512)
    (h' : ∀ i, digit i c = digit i c') : c = c' := by
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  rw [digit_zero, digit_zero] at h0
  rw [digit_one, digit_one] at h1
  rw [digit_two, digit_two] at h2
  omega

lemma decomp {c : ℕ} (hc : c < 32768) : (c = c % 512 + 512 * digit 0 c + 2048 * digit 1 c +
    8192 * digit 2 c ∧ c / 512 * 512 = 512 * digit 0 c + 2048 * digit 1 c + 8192 * digit 2 c) ∧
    c % 512 < 512 ∧ digit 0 c < 4 ∧ digit 1 c < 4 ∧ digit 2 c < 4 := by
  rw [digit_zero, digit_one, digit_two]
  omega

/-- The addition of coordinates, if there is no carry. -/
lemma digit_arith {c c' e : ℕ} (hc : c < 32768) (hc' : c' < 32768) (he : e < 32768)
    (h : ∀ i, digit i c = 1 ∨ digit i c = 2) (h' : ∀ i, digit i c' = 1 ∨ digit i c' = 2) :
    (c' % 512 = e % 512 ∧ digit 0 c' + 1 = digit 0 c + digit 0 e ∧
      digit 1 c' + 1 = digit 1 c + digit 1 e ∧ digit 2 c' + 1 = digit 2 c + digit 2 e) ↔
    c / 512 * 512 + e - 10752 = c' := by
  obtain ⟨⟨-, a1⟩, a2⟩ := decomp hc
  obtain ⟨⟨b1, -⟩, b2⟩ := decomp hc'
  obtain ⟨⟨e1, -⟩, e2⟩ := decomp he
  have d0 := h 0
  have d1 := h 1
  have d2 := h 2
  have d0' := h' 0
  have d1' := h' 1
  have d2' := h' 2
  clear h h'
  generalize digit 0 c = x at *
  generalize digit 1 c = y at *
  generalize digit 2 c = z at *
  generalize digit 0 c' = x' at *
  generalize digit 1 c' = y' at *
  generalize digit 2 c' = z' at *
  generalize digit 0 e = u at *
  generalize digit 1 e = v at *
  generalize digit 2 e = w at *
  generalize c % 512 = s at *
  generalize c' % 512 = s' at *
  generalize e % 512 = r at *
  rw [a1]
  clear a1
  subst b1 e1
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    omega
  · intro h
    have h1 : s' = r := by omega
    have h2 : x' + 1 = x + u := by omega
    have h3 : y' + 1 = y + v := by omega
    exact ⟨h1, h2, h3, by omega⟩

lemma place_near {δ : Fin 3 → Bool} {m : Fin 3 → Fin n} (hm : ∀ i, δ i = true → (m i).val + 1 < n)
    {c c' : ℕ} (hc : Valid δ c) (hc' : Valid δ c') :
    Near (foam n) (place m c) (place m c') ↔ nearB c c' = true := by
  have harc : ∀ {c c'}, Valid δ c → Valid δ c' → (Arc (place m c) (place m c') ↔ link c c' = true) := by
    intro c c' hc hc'
    simp only [Arc, link, List.any_eq_true, List.mem_range, beq_iff_eq]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    unfold nb
    rw [place_snd m hc, place_snd m hc']
    have he := entry_lt (c % 512) j
    generalize entry (c % 512) j = e at he
    have h1 := hc.2.1
    have h2 := hc'.2.1
    have h3 : ∀ i, (((place m c').1 i).val + 1 = ((place m c).1 i).val + digit i e ↔
        digit i c' + 1 = digit i c + digit i e) := fun i => by
      have h4 := place_fst hm hc i
      have h5 := place_fst hm hc' i
      omega
    simp only [h3, forall_fin_three]
    exact digit_arith h1 h2 he (fun i => (hc.2.2 i).imp id And.left) fun i => (hc'.2.2 i).imp id And.left
  have hinj : place m c = place m c' ↔ c = c' := by
    refine ⟨fun h => eq_of_digit hc.2.1 hc'.2.1 ?_ fun i => ?_, fun h => by rw [h]⟩
    · rw [← place_snd m hc, ← place_snd m hc', h]
    · have h1 := place_fst hm hc i
      have h2 := place_fst hm hc' i
      rw [h] at h1
      omega
  simp only [Near, nearB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, hinj, foam, harc hc hc',
    harc hc' hc, ne_eq]
  by_cases h : c = c' <;> simp only [h, true_or, false_or, not_false_eq_true, true_and]

/-- The carrier of a face of the grid with the smallest vertex `m` and the directions `δ`. -/
def carrier (m : Fin 3 → Fin n) (δ : Fin 3 → Bool) : Set ((Fin 3 → Fin n) × Fin 408) :=
  place m '' {c | c ∈ tile δ}

lemma good_carrier {m : Fin 3 → Fin n} {δ : Fin 3 → Bool} (hm : ∀ i, δ i = true → (m i).val + 1 < n)
    (hδ : ∃ i, δ i = false) : (ind (foam n) (carrier m δ)).Good :=
  good_of_checkTile (fun _ hc _ hc' => place_near hm (valid_of_mem hc) (valid_of_mem hc'))
    (check_tile δ hδ)

lemma carrier_mono {m m' : Fin 3 → Fin n} {δ δ' : Fin 3 → Bool}
    (hm : ∀ i, δ i = true → (m i).val + 1 < n) (hδ : ∃ i, δ i = false) (h : ∀ i, δ' i = true → δ i = true)
    (hm' : ∀ i, m' i = m i ∨ ((m' i).val = (m i).val + 1 ∧ δ i = true ∧ δ' i = false)) :
    carrier m' δ' ⊆ carrier m δ := by
  rintro _ ⟨c, hc, rfl⟩
  let ε : Fin 3 → Bool := fun i => decide (m' i ≠ m i)
  have hε : ∀ i, ε i = true → δ i = true ∧ δ' i = false := fun i hi =>
    ((hm' i).resolve_left (of_decide_eq_true hi)).2
  have h1 := List.all_eq_true.1 (check_mono δ δ' ε ⟨hδ, h, hε⟩) c hc
  rw [testBit_mask] at h1
  refine ⟨_, h1, ?_⟩
  have h2 := valid_of_mem h1
  have h3 := valid_of_mem hc
  have hd : ∀ i, digit i (c + shift ε) = digit i c + (ε i).toNat ∧ (c + shift ε) % 512 = c % 512 := by
    have e0 : (ε 0).toNat ≤ 1 := Bool.toNat_le _
    have e1 : (ε 1).toNat ≤ 1 := Bool.toNat_le _
    have e2 : (ε 2).toNat ≤ 1 := Bool.toNat_le _
    have d0 := h3.2.2 0
    have d1 := h3.2.2 1
    have d2 := h3.2.2 2
    have := h3.2.1
    intro i
    fin_cases i
    · change digit 0 _ = digit 0 _ + (ε 0).toNat ∧ _
      simp only [digit_zero, digit_one, digit_two, shift] at *
      omega
    · change digit 1 _ = digit 1 _ + (ε 1).toNat ∧ _
      simp only [digit_zero, digit_one, digit_two, shift] at *
      omega
    · change digit 2 _ = digit 2 _ + (ε 2).toNat ∧ _
      simp only [digit_zero, digit_one, digit_two, shift] at *
      omega
  have hm₂ : ∀ i, δ' i = true → (m' i).val + 1 < n := fun i hi => by
    rcases hm' i with h4 | ⟨-, -, h4⟩
    · rw [h4]; exact hm i (h i hi)
    · rw [hi] at h4; exact absurd h4 (by simp)
  refine Prod.ext (funext fun i => Fin.ext ?_) (Fin.ext ?_)
  · have h4 := place_fst hm h2 i
    have h5 := place_fst hm₂ h3 i
    rw [(hd i).1] at h4
    rcases hm' i with h6 | ⟨h6, -⟩
    · have : ε i = false := decide_eq_false (not_not.2 h6)
      rw [this, Bool.toNat_false] at h4
      rw [h6] at h5
      omega
    · have : ε i = true := decide_eq_true fun h => by rw [h] at h6; omega
      rw [this, Bool.toNat_true] at h4
      omega
  · rw [place_snd m h2, place_snd m' h3, (hd 0).2]

/-- The smallest coordinates of three points. -/
def low (g : (Fin 3 → Fin n) × (Fin 3 → Fin n) × (Fin 3 → Fin n)) (i : Fin 3) : Fin n :=
  min (g.1 i) (min (g.2.1 i) (g.2.2 i))

/-- The directions in which three points differ. -/
def dirs (g : (Fin 3 → Fin n) × (Fin 3 → Fin n) × (Fin 3 → Fin n)) (i : Fin 3) : Bool :=
  !decide (g.1 i = g.2.1 i ∧ g.1 i = g.2.2 i)

lemma dirs_eq_false {g : (Fin 3 → Fin n) × (Fin 3 → Fin n) × (Fin 3 → Fin n)} {i : Fin 3} :
    dirs g i = false ↔ g.1 i = g.2.1 i ∧ g.1 i = g.2.2 i := by simp [dirs]

lemma dirs_eq_true {g : (Fin 3 → Fin n) × (Fin 3 → Fin n) × (Fin 3 → Fin n)} {i : Fin 3} :
    dirs g i = true ↔ ¬(g.1 i = g.2.1 i ∧ g.1 i = g.2.2 i) := by
  simp only [dirs, Bool.not_eq_true', decide_eq_false_iff_not]

lemma low_val (g : (Fin 3 → Fin n) × (Fin 3 → Fin n) × (Fin 3 → Fin n)) (i : Fin 3) :
    (low g i).val = min (g.1 i).val (min (g.2.1 i).val (g.2.2 i).val) := by
  simp [low]

/-- Close coordinates. -/
def Close (p q : Fin 3 → Fin n) : Prop := ∀ i, (p i).val ≤ (q i).val + 1 ∧ (q i).val ≤ (p i).val + 1

/-- The graph `foam n` satisfies the bound of Theorem 1. -/
theorem le_of_foam {k : ℕ} (hn : 0 < n) (hk : HasTreeTreewidthAtMost (foam n) k) : n ≤ 2 * k + 2 := by
  let T : ∀ _ : Fin 3, SimpleGraph (Fin n) := fun _ => pathGraph n
  have hT : ∀ i, (T i).IsTree := fun _ => isTree_pathGraph.2 hn.ne'
  have hG : ContainsTriangulation T ⊤ := by
    refine ⟨fun p i x hx h => ?_, fun p i j x y hij hx hy => Or.inl fun h => ?_⟩
    · have := congrFun h i
      rw [update_self] at this
      exact hx.ne this
    · have := congrFun h j
      rw [update_self] at this
      exact hy.ne this
  have hclose : ∀ {p q}, Step T ⊤ p q → Close p q := by
    intro p q h i
    rcases h.2 i with h | h
    · rw [h]; omega
    · have := pathGraph_adj.1 h; omega
  have hbound : ∀ g : (Fin 3 → Fin n) × (Fin 3 → Fin n) × (Fin 3 → Fin n), ∀ i, dirs g i = true →
      (low g i).val + 1 < n := by
    intro g i hi
    have h1 := dirs_eq_true.1 hi
    have h2 := (g.1 i).2
    have h3 := (g.2.1 i).2
    have h4 := (g.2.2 i).2
    rw [Fin.ext_iff, Fin.ext_iff] at h1
    rw [low_val]
    omega
  have hmono : ∀ g g' : (Fin 3 → Fin n) × (Fin 3 → Fin n) × (Fin 3 → Fin n),
      Close g.1 g.2.1 → Close g.1 g.2.2 → Close g.2.1 g.2.2 → (∃ i, dirs g i = false) →
      (g'.1 = g.1 ∨ g'.1 = g.2.1 ∨ g'.1 = g.2.2) → (g'.2.1 = g.1 ∨ g'.2.1 = g.2.1 ∨ g'.2.1 = g.2.2) →
      (g'.2.2 = g.1 ∨ g'.2.2 = g.2.1 ∨ g'.2.2 = g.2.2) →
      carrier (low g') (dirs g') ⊆ carrier (low g) (dirs g) := by
    intro g g' h1 h2 h3 hδ h4 h5 h6
    have hv : ∀ {p : Fin 3 → Fin n}, (p = g.1 ∨ p = g.2.1 ∨ p = g.2.2) → ∀ i,
        (p i).val = (g.1 i).val ∨ (p i).val = (g.2.1 i).val ∨ (p i).val = (g.2.2 i).val := by
      rintro p (rfl | rfl | rfl) i <;> simp
    refine carrier_mono (hbound g) hδ (fun i hi => ?_) fun i => ?_
    · rw [dirs_eq_true, Fin.ext_iff, Fin.ext_iff] at hi ⊢
      have := hv h4 i
      have := hv h5 i
      have := hv h6 i
      omega
    · rw [dirs_eq_true, dirs_eq_false, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
        low_val, low_val]
      have := hv h4 i
      have := hv h5 i
      have := hv h6 i
      have := h1 i
      have := h2 i
      have := h3 i
      omega
  have hself : ∀ u : Fin 3 → Fin n, place u 10752 ∈ carrier (low (u, u, u)) (dirs (u, u, u)) := by
    intro u
    have h1 : low (u, u, u) = u := funext fun i => by simp [low]
    have h2 : dirs (u, u, u) = fun _ => false := funext fun i => dirs_eq_false.2 ⟨rfl, rfl⟩
    rw [h1, h2]
    exact ⟨10752, by simp [tile], rfl⟩
  have hlayer : ∀ g : (Fin 3 → Fin n) × (Fin 3 → Fin n) × (Fin 3 → Fin n), ∀ i, dirs g i = false →
      ∀ v ∈ carrier (low g) (dirs g), v.1 i = g.1 i := by
    rintro g i hi _ ⟨c, hc, rfl⟩
    have h1 := valid_of_mem hc
    have h2 := place_fst (hbound g) h1 i
    have h3 : digit i c = 1 := (h1.2.2 i).resolve_right fun h => by rw [hi] at h; simp at h
    have h4 := dirs_eq_false.1 hi
    rw [low_val, ← h4.1, ← h4.2, h3] at h2
    refine Fin.ext ?_
    omega
  have hrefl : ∀ u : Fin 3 → Fin n, Close u u := fun u i => by omega
  obtain ⟨W, hW, hit⟩ := exists_hitting_set_of_carrier hk
    (fun p : Fin 3 → Fin n => planes T ⊤ (Set.range fun i => ⟨i, p i⟩)) (fun p q r => by
      have := good_planes hT hG p
        ((Finset.univ.image fun i => ⟨i, q i⟩) ∪ Finset.univ.image fun i => ⟨i, r i⟩)
      rwa [Finset.coe_union, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.image_univ, ← Set.union_assoc, planes_union, planes_union] at this)
    (fun u => place u 10752) (fun e => carrier (low (e.1, e.1, e.2)) (dirs (e.1, e.1, e.2)))
    (fun g => carrier (low g) (dirs g)) (fun p => {v | ∃ i, v.1 i = p i})
    (by
      rintro p ⟨u, v⟩ ⟨_, ⟨i, rfl⟩, hu, hv, hs⟩
      have h1 := hclose hs
      have h2 : dirs (u, u, v) i = false := dirs_eq_false.2 ⟨rfl, hu.trans hv.symm⟩
      exact ⟨(good_carrier (hbound _) ⟨i, h2⟩).1,
        hmono (u, u, v) (u, u, u) (hrefl u) h1 h1 ⟨i, h2⟩ (by simp) (by simp) (by simp) (hself u),
        hmono (u, u, v) (v, v, v) (hrefl u) h1 h1 ⟨i, h2⟩ (by simp) (by simp) (by simp) (hself v),
        fun w hw => ⟨i, (hlayer _ i h2 w hw).trans hu⟩⟩)
    (by
      rintro p ⟨u, v, w⟩ ⟨_, ⟨i, rfl⟩, ⟨hu, hv, hw⟩, h1, h2, h3⟩
      have h4 : dirs (u, v, w) i = false := dirs_eq_false.2 ⟨hu.trans hv.symm, hu.trans hw.symm⟩
      refine ⟨good_carrier (hbound _) ⟨i, h4⟩, fun j => ?_, fun x hx => ⟨i, (hlayer _ i h4 x hx).trans hu⟩⟩
      refine hmono (u, v, w) _ (hclose h1) (hclose h2) (hclose h3) ⟨i, h4⟩ ?_ ?_ ?_ <;>
        fin_cases j <;> simp [flag])
    (by
      rintro p u ⟨_, ⟨i, rfl⟩, hu⟩
      exact ⟨i, (hlayer (u, u, u) i (dirs_eq_false.2 ⟨rfl, rfl⟩) _ (hself u)).trans hu⟩)
  obtain ⟨i, hi⟩ : ∃ i, ∀ x : Fin n, ∃ v ∈ W, v.1 i = x := by
    by_contra hcon
    push Not at hcon
    choose x hx using hcon
    obtain ⟨v, hv, i, h⟩ := hit x
    exact hx i v hv h
  have h1 : Nat.card (Fin n) ≤ Nat.card W :=
    Nat.card_le_card_of_surjective (fun v : W => v.1.1 i) fun x => by
      obtain ⟨v, hv, h⟩ := hi x
      exact ⟨⟨v, hv⟩, h⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  exact h1.trans hW

/-- **An explicit family for Corollary 3.** The graph `foam n` has maximum degree at most seven, and its
tree-treewidth is at least `n / 2 - 1`. -/
theorem le_treeTreewidth_foam (hn : 0 < n) :
    (∀ u, (foam n).degree u ≤ 7) ∧ (n : ℝ) / 2 - 1 ≤ treeTreewidth (foam n) := by
  refine ⟨degree_foam_le n, ?_⟩
  have h2 : (n : ℝ) ≤ 2 * treeTreewidth (foam n) + 2 := by
    exact_mod_cast le_of_foam hn (treeTreewidth_le_iff.1 le_rfl)
  linarith

/-- **Corollary 3, second part.** Graphs of maximum degree at most seven have unbounded tree-treewidth. -/
theorem not_bounded_degree_seven (C : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    (∀ u, G.degree u ≤ 7) ∧ C < treeTreewidth G := by
  refine ⟨_, inferInstance, foam (2 * C + 3), degree_foam_le _, ?_⟩
  have := le_of_foam (n := 2 * C + 3) (by omega) (treeTreewidth_le_iff.1 le_rfl)
  omega

end TreeTreewidthGrids
