import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Rainbow matchings on disjoint even cycles with whole patterns (partial result)

This is a restricted case of the "two-pattern cycle blocks" theorem, itself a
restricted case of the Aharoni–Berger conjecture.  It does **not** prove the
conjecture, and it does not treat the forest parts of a pseudoforest support.

* `edge b i` is the `i`-th edge of pattern `b` of the cycle on `Fin (2 * m)`.
* `local_packing`: any `m - 1` or fewer colours can be packed on one cycle,
  whatever pattern each of them asks for.
* `full_pattern`: `m` colours asking for the same pattern fill the cycle.
* `rainbow_matching_of_card`: on a disjoint union of even cycles of length at least
  four, if every colour offers on each cycle a whole pattern or nothing, and each
  colour has at least one more edge than there are colours, then there is a full
  rainbow matching.
* `pattern_perfect`, `edgeSet_eq_patterns`: the two patterns are perfect matchings
  of `SimpleGraph.cycleGraph (2 * m)` and together give all of its edges.
-/

namespace AharoniBergerCyclePacking

open Finset

/-- The `i`-th edge of pattern `b` in the cycle with vertices `Fin (2 * m)`:
it joins `2 * i + b` to the next vertex modulo `2 * m`. -/
def edge {m : ℕ} (b : Fin 2) (i : Fin m) : Sym2 (Fin (2 * m)) :=
  s(⟨2 * i.val + b.val, by have := i.isLt; have := b.isLt; omega⟩,
    ⟨(2 * i.val + b.val + 1) % (2 * m), Nat.mod_lt _ (by have := i.isLt; omega)⟩)

/-- Two edges (finite or not) are vertex-disjoint. -/
def Apart {V : Type*} (e f : Sym2 V) : Prop := ∀ v, v ∈ e → v ∉ f

lemma succ_mod {a n : ℕ} (h : a < n) : (a + 1) % n = if a + 1 = n then 0 else a + 1 := by
  split
  · next h' => rw [h', Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Edges whose starting vertices are neither equal nor cyclically consecutive
are vertex-disjoint. -/
lemma edge_apart {m : ℕ} {b b' : Fin 2} {i i' : Fin m}
    (h0 : 2 * i.val + b.val ≠ 2 * i'.val + b'.val)
    (h1 : (2 * i.val + b.val + 1) % (2 * m) ≠ 2 * i'.val + b'.val)
    (h2 : (2 * i'.val + b'.val + 1) % (2 * m) ≠ 2 * i.val + b.val) :
    Apart (edge b i) (edge b' i') := by
  intro v hv hv'
  simp only [edge, Sym2.mem_iff] at hv hv'
  have hi := i.isLt
  have hi' := i'.isLt
  have hb := b.isLt
  have hb' := b'.isLt
  have e := succ_mod (a := 2 * i.val + b.val) (n := 2 * m) (by omega)
  have e' := succ_mod (a := 2 * i'.val + b'.val) (n := 2 * m) (by omega)
  rw [e] at h1
  rw [e'] at h2
  rcases hv with rfl | rfl <;> rcases hv' with h | h <;>
    simp only [Fin.mk.injEq, e, e'] at h <;>
    split_ifs at h h1 h2 <;> omega

lemma edge_apart_same {m : ℕ} (b : Fin 2) {i i' : Fin m} (h : i ≠ i') :
    Apart (edge b i) (edge b i') := by
  have hv : i.val ≠ i'.val := fun e => h (Fin.ext e)
  have hi := i.isLt
  have hi' := i'.isLt
  have hb := b.isLt
  refine edge_apart (by omega) ?_ ?_ <;>
    rw [succ_mod (by omega)] <;> split_ifs <;> omega

/-- **Local packing.**  On the cycle of length `2 * m`, any set of at most `m - 1`
colours can be given pairwise vertex-disjoint edges, one per colour, each in the
pattern `p c` that the colour asks for. -/
theorem local_packing {C : Type*} [Fintype C] {m : ℕ}
    (hC : Fintype.card C ≤ m - 1) (p : C → Fin 2) :
    ∃ q : C → Fin m, ∀ c d, c ≠ d → Apart (edge (p c) (q c)) (edge (p d) (q d)) := by
  classical
  -- Colours of pattern `0` get the first indices, the others the following ones.
  let e₀ := Fintype.equivFin {c : C // p c = 0}
  let e₁ := Fintype.equivFin {c : C // ¬ p c = 0}
  set k := Fintype.card {c : C // p c = 0} with hk
  have hsum : k + Fintype.card {c : C // ¬ p c = 0} = Fintype.card C := by
    have := Fintype.card_subtype_compl (fun c => p c = 0)
    have := Fintype.card_subtype_le (fun c => p c = 0)
    omega
  let idx : C → ℕ := fun c =>
    if h : p c = 0 then (e₀ ⟨c, h⟩).val else k + (e₁ ⟨c, h⟩).val
  have hzero : ∀ c, p c = 0 → idx c < k := by
    intro c h
    simp only [idx, dite_eq_left h]
    exact (e₀ ⟨c, h⟩).isLt
  have hone : ∀ c, ¬ p c = 0 → k ≤ idx c ∧ idx c < Fintype.card C := by
    intro c h
    have := (e₁ ⟨c, h⟩).isLt
    simp only [idx, dite_eq_right h]
    omega
  have hlt : ∀ c, idx c < m - 1 := by
    intro c
    by_cases h : p c = 0
    · have := hzero c h
      omega
    · have := hone c h
      omega
  have hinj : ∀ c d, idx c = idx d → c = d := by
    intro c d h
    by_cases hc : p c = 0 <;> by_cases hd : p d = 0
    · simp only [idx, dite_eq_left hc, dite_eq_left hd] at h
      exact congrArg Subtype.val (e₀.injective (Fin.ext h))
    · have := hzero c hc
      have := hone d hd
      omega
    · have := hzero d hd
      have := hone c hc
      omega
    · simp only [idx, dite_eq_right hc, dite_eq_right hd] at h
      exact congrArg Subtype.val (e₁.injective (Fin.ext (Nat.add_left_cancel h)))
  refine ⟨fun c => ⟨idx c, by have := hlt c; omega⟩, fun c d hcd => ?_⟩
  have hne : idx c ≠ idx d := fun h => hcd (hinj c d h)
  have hc := hlt c
  have hd := hlt d
  have hpc := (p c).isLt
  have hpd := (p d).isLt
  have key : ∀ x y, idx x < idx y → (p x).val ≤ (p y).val := by
    intro x y hxy
    by_cases hx : p x = 0
    · simp [hx]
    · by_cases hy : p y = 0
      · have := hzero y hy
        have := hone x hx
        omega
      · have := Fin.val_ne_zero_iff.2 hx
        have := Fin.val_ne_zero_iff.2 hy
        have := (p x).isLt
        have := (p y).isLt
        omega
  have h1 := key c d
  have h2 := key d c
  refine edge_apart (by dsimp only; omega) ?_ ?_ <;> dsimp only <;>
    rw [Nat.mod_eq_of_lt (by omega)] <;> omega

/-- `m` colours asking for the same pattern (or fewer) can be placed in it. -/
theorem full_pattern {C : Type*} [Fintype C] {m : ℕ} (hC : Fintype.card C ≤ m)
    (b : Fin 2) :
    ∃ q : C → Fin m, ∀ c d, c ≠ d → Apart (edge b (q c)) (edge b (q d)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin m) (by simpa using hC)
  exact ⟨f, fun c d h => edge_apart_same b (f.injective.ne h)⟩

/-! ### The patterns are the two perfect matchings of the cycle -/

lemma edge_mem_edgeSet {m : ℕ} (b : Fin 2) (i : Fin m) :
    edge b i ∈ (SimpleGraph.cycleGraph (2 * m)).edgeSet := by
  have hi := i.isLt
  have hb := b.isLt
  simp only [edge, SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj', Fin.val_sub]
  right
  rw [succ_mod (by omega)]
  split_ifs with h
  · rw [show 2 * m - (2 * i.val + b.val) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [show 2 * m - (2 * i.val + b.val) + (2 * i.val + b.val + 1) = 1 + 2 * m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Every vertex lies on exactly one edge of each pattern. -/
theorem pattern_perfect {m : ℕ} (b : Fin 2) (v : Fin (2 * m)) :
    ∃! i : Fin m, v ∈ edge b i := by
  have hv := v.isLt
  have hb := b.isLt
  have hex : ∃ i : Fin m, v ∈ edge b i := by
    simp only [edge, Sym2.mem_iff, Fin.ext_iff]
    by_cases h : v.val % 2 = b.val
    · exact ⟨⟨v.val / 2, by omega⟩, Or.inl (by dsimp only; omega)⟩
    · by_cases h0 : v.val = 0
      · refine ⟨⟨m - 1, by omega⟩, Or.inr ?_⟩
        dsimp only
        rw [succ_mod (by omega), ite_eq_left (by omega), h0]
      · refine ⟨⟨(v.val - 1) / 2, by omega⟩, Or.inr ?_⟩
        dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra h
  exact edge_apart_same b h v hj hi

/-- The edges of the two patterns are all the edges of the cycle. -/
theorem edgeSet_eq_patterns {m : ℕ} (e : Sym2 (Fin (2 * m))) :
    e ∈ (SimpleGraph.cycleGraph (2 * m)).edgeSet ↔ ∃ b i, e = edge (m := m) b i := by
  constructor
  swap
  · rintro ⟨b, i, rfl⟩
    exact edge_mem_edgeSet b i
  induction e using Sym2.ind with
  | _ u v =>
    have step : ∀ x y : Fin (2 * m), (y - x).val = 1 → ∃ b i, s(x, y) = edge (m := m) b i := by
      intro x y h
      have hx := x.isLt
      have hy := y.isLt
      refine ⟨⟨x.val % 2, Nat.mod_lt _ two_pos⟩, ⟨x.val / 2, by omega⟩, ?_⟩
      have e1 : 2 * (x.val / 2) + x.val % 2 = x.val := by omega
      have e2 : (x.val + 1) % (2 * m) = y.val := by
        rw [Fin.val_sub] at h
        rw [succ_mod hx]
        rcases lt_or_ge (2 * m - x.val + y.val) (2 * m) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h
          split_ifs <;> omega
        · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h
          split_ifs <;> omega
      simp only [edge, e1, e2, Fin.eta]
    intro h
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj'] at h
    rcases h with h | h
    · rw [Sym2.eq_swap]
      exact step v u h
    · exact step u v h

/-- For cycles of length at least four, different indices give different edges. -/
lemma edge_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective fun x : Fin 2 × Fin m => edge x.1 x.2 := by
  rintro ⟨b, i⟩ ⟨b', i'⟩ h
  have hi := i.isLt
  have hi' := i'.isLt
  have hb := b.isLt
  have hb' := b'.isLt
  simp only [edge, Sym2.eq_iff, Fin.mk.injEq] at h
  rw [succ_mod (by omega), succ_mod (by omega)] at h
  have : b.val = b'.val ∧ i.val = i'.val := by
    rcases h with h | h <;> split_ifs at h <;> omega
  exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

/-- The counting inequality behind the Hall step. -/
lemma sum_bound {J : Type*} (N : Finset J) (s : J → ℕ) (t : ℕ)
    (hs : ∑ j ∈ N, s j < t) :
    ∑ j ∈ N, (s j + 1) * min t (2 * s j) ≤ t * (∑ j ∈ N, s j) + t := by
  classical
  by_cases h : ∃ j ∈ N, t ≤ 2 * s j
  · obtain ⟨j0, hj0, hbig⟩ := h
    rw [← add_sum_erase N _ hj0, ← add_sum_erase N s hj0]
    rw [← add_sum_erase N s hj0] at hs
    have hrest : ∑ j ∈ N.erase j0, (s j + 1) * min t (2 * s j)
        ≤ ∑ j ∈ N.erase j0, t * s j := by
      apply sum_le_sum
      intro j hj
      have : s j ≤ ∑ i ∈ N.erase j0, s i := single_le_sum (fun _ _ => Nat.zero_le _) hj
      have h2 : 2 * (s j + 1) ≤ t := by omega
      calc (s j + 1) * min t (2 * s j) ≤ (s j + 1) * (2 * s j) :=
            Nat.mul_le_mul_left _ (min_le_right _ _)
        _ = 2 * (s j + 1) * s j := by ring
        _ ≤ t * s j := Nat.mul_le_mul_right _ h2
    rw [← mul_sum] at hrest
    rw [min_eq_left hbig]
    nlinarith
  · push Not at h
    have : ∑ j ∈ N, (s j + 1) * min t (2 * s j) ≤ ∑ j ∈ N, (t + 1) * s j := by
      apply sum_le_sum
      intro j hj
      have h2 : 2 * (s j + 1) ≤ t + 1 := by have := h j hj; omega
      calc (s j + 1) * min t (2 * s j) ≤ (s j + 1) * (2 * s j) :=
            Nat.mul_le_mul_left _ (min_le_right _ _)
        _ = 2 * (s j + 1) * s j := by ring
        _ ≤ (t + 1) * s j := Nat.mul_le_mul_right _ h2
    rw [← mul_sum] at this
    nlinarith

section Blocks

variable {J C : Type*} [DecidableEq J] [DecidableEq C] (m : J → ℕ)
  (A : C → J → Option (Fin 2))

/-- A vertex of the disjoint union of the cycles of lengths `2 * m j`. -/
abbrev Vertex := Σ j : J, Fin (2 * m j)

/-- The `i`-th edge of pattern `b` of cycle `j`, as an edge of the disjoint union. -/
def blockEdge (j : J) (b : Fin 2) (i : Fin (m j)) : Sym2 (Vertex m) :=
  (edge b i).map (Sigma.mk j)

omit [DecidableEq J] in
lemma blockEdge_apart {j : J} {b b' : Fin 2} {i i' : Fin (m j)}
    (h : Apart (edge b i) (edge b' i')) :
    Apart (blockEdge m j b i) (blockEdge m j b' i') := by
  intro v hv hv'
  simp only [blockEdge, Sym2.mem_map] at hv hv'
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, hxy⟩ := hv'
  have : y = x := eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
  exact h x hx (this ▸ hy)

omit [DecidableEq J] in
lemma blockEdge_apart_of_ne {j j' : J} (h : j ≠ j') (b b' : Fin 2)
    (i : Fin (m j)) (i' : Fin (m j')) :
    Apart (blockEdge m j b i) (blockEdge m j' b' i') := by
  intro v hv hv'
  simp only [blockEdge, Sym2.mem_map] at hv hv'
  obtain ⟨x, -, rfl⟩ := hv
  obtain ⟨y, -, hxy⟩ := hv'
  exact h (Sigma.mk.inj_iff.1 hxy).1.symm

/-- `e` is an edge that colour `c` offers on one of the cycles in `B`. -/
def Offered (B : Finset J) (c : C) (e : Sym2 (Vertex m)) : Prop :=
  ∃ j ∈ B, ∃ b, A c j = some b ∧ ∃ i, e = blockEdge m j b i

/-- Number of edges colour `c` offers on the cycles in `B`. -/
def size (B : Finset J) (c : C) : ℕ := ∑ j ∈ B, if (A c j).isSome then m j else 0

/-- `E` gives the colours in `S` pairwise vertex-disjoint offered edges on `B`. -/
def Good (S : Finset C) (B : Finset J) (E : C → Sym2 (Vertex m)) : Prop :=
  (∀ c ∈ S, Offered m A B c (E c)) ∧ ∀ c ∈ S, ∀ d ∈ S, c ≠ d → Apart (E c) (E d)

/-- The final stage: no cycle offers one pattern to as many as `m j` colours. -/
lemma residual (S : Finset C) (B : Finset J) (hne : S.Nonempty)
    (hsize : ∀ c ∈ S, S.card + 1 ≤ size m A B c)
    (hfew : ∀ j ∈ B, ∀ b, (S.filter fun c => A c j = some b).card < m j) :
    ∃ E, Good m A S B E := by
  classical
  let slots : {c // c ∈ S} → Finset (Σ j : J, Fin (m j - 1)) := fun c =>
    (B.filter fun j => (A c.1 j).isSome).sigma fun _ => univ
  have hall : ∀ T : Finset {c // c ∈ S}, T.card ≤ (T.biUnion slots).card := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    set N := B.filter fun j => ∃ c ∈ T, (A c.1 j).isSome with hN
    have hU : T.biUnion slots = N.sigma fun _ => univ := by
      ext ⟨j, x⟩
      simp only [slots, hN, mem_biUnion, mem_sigma, mem_filter, mem_univ, and_true]
      constructor
      · rintro ⟨c, hc, hj, h⟩
        exact ⟨hj, c, hc, h⟩
      · rintro ⟨hj, c, hc, h⟩
        exact ⟨c, hc, hj, h⟩
    rw [hU, card_sigma]
    simp only [card_univ, Fintype.card_fin]
    by_contra hlt
    push Not at hlt
    have hTS : T.card ≤ S.card := by
      simpa using card_le_univ T
    have htpos : 0 < T.card := hT.card_pos
    have hlow : T.card * (T.card + 1) ≤ ∑ c ∈ T, size m A B c.1 := by
      have := card_nsmul_le_sum T (fun c => size m A B c.1) (T.card + 1)
        (fun c _ => le_trans (by omega) (hsize c.1 c.2))
      simpa using this
    have hsz : ∀ c ∈ T, size m A B c.1 = ∑ j ∈ N, if (A c.1 j).isSome then m j else 0 := by
      intro c hc
      refine (sum_subset (filter_subset _ _) fun j hj hjN => ?_).symm
      rw [ite_eq_right]
      intro h
      exact hjN (mem_filter.2 ⟨hj, c, hc, h⟩)
    have hup : ∑ c ∈ T, size m A B c.1
        ≤ ∑ j ∈ N, (m j - 1 + 1) * min T.card (2 * (m j - 1)) := by
      rw [sum_congr rfl hsz, sum_comm]
      refine sum_le_sum fun j hj => ?_
      have hjB : j ∈ B := (mem_filter.1 hj).1
      have h0 := hfew j hjB 0
      have h1 := hfew j hjB 1
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
      have hm : m j - 1 + 1 = m j := by omega
      rw [hm]
      refine Nat.mul_le_mul_left _ (le_min (card_filter_le _ _) ?_)
      have hsub : (T.filter fun c => (A c.1 j).isSome).image Subtype.val
          ⊆ (S.filter fun c => A c j = some 0) ∪ (S.filter fun c => A c j = some 1) := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hc).2
        rw [mem_union, mem_filter, mem_filter]
        obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
        · exact Or.inl ⟨c.2, hb⟩
        · exact Or.inr ⟨c.2, hb⟩
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_image_of_injective _ Subtype.val_injective] at this
      omega
    have hb := sum_bound N (fun j => m j - 1) T.card hlt
    have : T.card * (∑ j ∈ N, (m j - 1)) + T.card ≤ T.card * T.card := by
      have := Nat.mul_le_mul_left T.card (Nat.succ_le_of_lt hlt)
      rwa [Nat.mul_succ] at this
    have := hlow.trans (hup.trans (hb.trans this))
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨f, hf, hfs⟩ := (all_card_le_biUnion_card_iff_exists_injective slots).1 hall
  have hfB : ∀ c, (f c).1 ∈ B ∧ (A c.1 (f c).1).isSome := fun c => by
    have := (mem_sigma.1 (hfs c)).1
    exact mem_filter.1 this
  let p : {c // c ∈ S} → Fin 2 := fun c => (A c.1 (f c).1).get (hfB c).2
  have hloc : ∀ j : J, ∃ q : {c : {c // c ∈ S} // (f c).1 = j} → Fin (m j),
      ∀ c d, c ≠ d → Apart (edge (p c.1) (q c)) (edge (p d.1) (q d)) := by
    intro j
    refine local_packing (C := {c : {c // c ∈ S} // (f c).1 = j}) ?_ (fun c => p c.1)
    let g : {c : {c // c ∈ S} // (f c).1 = j} → Fin (m j - 1) := fun c =>
      Fin.cast (by rw [c.2]) (f c.1).2
    have hg : Function.Injective g := by
      intro c d h
      apply Subtype.ext
      apply hf
      refine Sigma.ext (c.2.trans d.2.symm) ((Fin.heq_ext_iff (by rw [c.2, d.2])).2 ?_)
      simpa [g] using congrArg Fin.val h
    simpa using Fintype.card_le_of_injective g hg
  choose q hq using hloc
  let F : {c // c ∈ S} → Sym2 (Vertex m) := fun c =>
    blockEdge m (f c).1 (p c) (q (f c).1 ⟨c, rfl⟩)
  have hF : ∀ (j : J) (c : {c // c ∈ S}) (h : (f c).1 = j),
      F c = blockEdge m j (p c) (q j ⟨c, h⟩) := by
    rintro j c rfl
    rfl
  obtain ⟨c0, hc0⟩ := hne
  refine ⟨fun c => if h : c ∈ S then F ⟨c, h⟩ else F ⟨c0, hc0⟩, ?_, ?_⟩
  · intro c hc
    simp only [dite_eq_left hc]
    exact ⟨_, (hfB ⟨c, hc⟩).1, p ⟨c, hc⟩, (Option.some_get _).symm, _, rfl⟩
  · intro c hc d hd hcd
    simp only [dite_eq_left hc, dite_eq_left hd]
    by_cases h : (f ⟨d, hd⟩).1 = (f ⟨c, hc⟩).1
    · rw [hF _ ⟨c, hc⟩ rfl, hF _ ⟨d, hd⟩ h]
      refine blockEdge_apart m (hq _ _ _ fun e => hcd ?_)
      exact congrArg (fun x => x.1.1) e
    · exact blockEdge_apart_of_ne m (Ne.symm h) _ _ _ _

/-- Induction over the reductions: fill a whole cycle while some cycle offers one
pattern to at least `m j` colours, then apply `residual`. -/
lemma exists_good (S : Finset C) (B : Finset J) (hne : S.Nonempty)
    (hsize : ∀ c ∈ S, S.card + 1 ≤ size m A B c) : ∃ E, Good m A S B E := by
  induction B using Finset.strongInduction generalizing S with
  | H B ih =>
    by_cases hfull : ∃ j ∈ B, ∃ b, m j ≤ (S.filter fun c => A c j = some b).card
    swap
    · push Not at hfull
      exact residual m A S B hne hsize hfull
    obtain ⟨j, hj, b, hcard⟩ := hfull
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hcard
    have hTS : T ⊆ S := hT.trans (filter_subset _ _)
    obtain ⟨q, hq⟩ := full_pattern (C := {c // c ∈ T}) (m := m j) (by simp [hTc]) b
    have hrest : ∀ c ∈ S \ T, (S \ T).card + 1 ≤ size m A (B.erase j) c := by
      intro c hc
      have h1 := hsize c (mem_sdiff.1 hc).1
      have h2 : (if (A c j).isSome then m j else 0) + size m A (B.erase j) c
          = size m A B c :=
        add_sum_erase B (fun j => if (A c j).isSome then m j else 0) hj
      have h3 : (if (A c j).isSome then m j else 0) ≤ m j := by split <;> omega
      have h4 := card_sdiff_add_card_eq_card hTS
      omega
    have hTb : ∀ c ∈ T, A c j = some b := fun c h => (mem_filter.1 (hT h)).2
    -- edges for the remaining colours, on the remaining cycles
    obtain ⟨E', hE'⟩ : ∃ E', Good m A (S \ T) (B.erase j) E' := by
      rcases (S \ T).eq_empty_or_nonempty with h | h
      · obtain ⟨c0, hc0⟩ := hne
        have hc0T : c0 ∈ T := by_contra fun hn =>
          notMem_empty c0 (h ▸ mem_sdiff.2 ⟨hc0, hn⟩)
        exact ⟨fun _ => blockEdge m j b (q ⟨c0, hc0T⟩), by simp [Good, h]⟩
      · exact ih _ (erase_ssubset hj) _ h hrest
    let E : C → Sym2 (Vertex m) := fun c =>
      if h : c ∈ T then blockEdge m j b (q ⟨c, h⟩) else E' c
    have hoff : ∀ c ∈ S, c ∉ T →
        ∃ j' ∈ B, j' ≠ j ∧ ∃ b', A c j' = some b' ∧ ∃ i, E' c = blockEdge m j' b' i := by
      intro c hc hcT
      obtain ⟨j', hj', h⟩ := hE'.1 c (mem_sdiff.2 ⟨hc, hcT⟩)
      exact ⟨j', (mem_erase.1 hj').2, (mem_erase.1 hj').1, h⟩
    have hmix : ∀ c (hc : c ∈ T), ∀ d ∈ S, d ∉ T →
        Apart (blockEdge m j b (q ⟨c, hc⟩)) (E' d) := by
      intro c hc d hd hdT
      obtain ⟨j', -, hne', b', -, i, hi⟩ := hoff d hd hdT
      rw [hi]
      exact blockEdge_apart_of_ne m hne'.symm _ _ _ _
    refine ⟨E, fun c hc => ?_, fun c hc d hd hcd => ?_⟩
    · by_cases h : c ∈ T
      · simp only [E, dite_eq_left h]
        exact ⟨j, hj, b, hTb c h, _, rfl⟩
      · simp only [E, dite_eq_right h]
        obtain ⟨j', hj', -, hh⟩ := hoff c hc h
        exact ⟨j', hj', hh⟩
    · by_cases h : c ∈ T <;> by_cases h' : d ∈ T
      · simp only [E, dite_eq_left h, dite_eq_left h']
        exact blockEdge_apart m (hq _ _ fun e => hcd (congrArg Subtype.val e))
      · simp only [E, dite_eq_left h, dite_eq_right h']
        exact hmix c h d hd h'
      · simp only [E, dite_eq_right h, dite_eq_left h']
        intro v hv hv'
        exact hmix d h' c hc h v hv' hv
      · simp only [E, dite_eq_right h, dite_eq_right h']
        exact hE'.2 c (mem_sdiff.2 ⟨hc, h⟩) d (mem_sdiff.2 ⟨hd, h'⟩) hcd

/-- **Full rainbow matching on disjoint even cycles with whole patterns.**
Cycle `j` has length `2 * m j`; colour `c` offers on it the pattern `b` if
`A c j = some b`, and nothing if `A c j = none`.  If every colour offers at least
one more edge than there are colours, then one offered edge can be chosen for each
colour so that the chosen edges are pairwise vertex-disjoint. -/
theorem rainbow_matching [Fintype J] [Fintype C]
    (hsize : ∀ c, Fintype.card C + 1 ≤ size m A univ c) :
    ∃ E : C → Sym2 (Vertex m), (∀ c, Offered m A univ c (E c)) ∧
      ∀ c d, c ≠ d → Apart (E c) (E d) := by
  rcases isEmpty_or_nonempty C with h | h
  · exact ⟨fun c => (h.false c).elim, fun c => (h.false c).elim, fun c => (h.false c).elim⟩
  obtain ⟨E, h1, h2⟩ := exists_good m A univ univ univ_nonempty (fun c _ => by simpa using hsize c)
  exact ⟨E, fun c => h1 c (mem_univ c), fun c d => h2 c (mem_univ c) d (mem_univ d)⟩

/-! ### The same theorem stated with the matchings as edge sets -/

/-- The matching of colour `c`: on every cycle, the whole pattern it offers, or nothing. -/
def matching [Fintype J] (c : C) : Finset (Sym2 (Vertex m)) :=
  univ.biUnion fun j => (A c j).elim ∅ fun b => univ.image (blockEdge m j b)

omit [DecidableEq C] in
lemma mem_matching [Fintype J] (c : C) (e : Sym2 (Vertex m)) :
    e ∈ matching m A c ↔ Offered m A univ c e := by
  simp only [matching, Offered, mem_biUnion, mem_univ, true_and]
  refine exists_congr fun j => ?_
  cases h : A c j <;> simp [eq_comm]

omit [DecidableEq C] in
/-- The edges of one colour form a matching. -/
theorem matching_apart [Fintype J] (c : C) {e f : Sym2 (Vertex m)}
    (he : e ∈ matching m A c) (hf : f ∈ matching m A c) (h : e ≠ f) : Apart e f := by
  obtain ⟨j, -, b, hb, i, rfl⟩ := (mem_matching m A c e).1 he
  obtain ⟨j', -, b', hb', i', rfl⟩ := (mem_matching m A c f).1 hf
  rcases eq_or_ne j j' with rfl | hj
  · obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    exact blockEdge_apart m (edge_apart_same b fun hi => h (by rw [hi]))
  · exact blockEdge_apart_of_ne m hj _ _ _ _

omit [DecidableEq C] in
lemma card_matching [Fintype J] (hm : ∀ j, 2 ≤ m j) (c : C) :
    (matching m A c).card = size m A univ c := by
  rw [matching, card_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    cases h : A c j with
    | none => simp
    | some b =>
      have : Function.Injective (blockEdge m j b) := by
        intro i i' h
        have h' := Sym2.map.injective (f := Sigma.mk (β := fun j => Fin (2 * m j)) j)
          sigma_mk_injective h
        exact congrArg Prod.snd (edge_injective (hm j) (a₁ := (b, i)) (a₂ := (b, i')) h')
      simp [card_image_of_injective _ this]
  · intro j _ j' _ hne
    rw [Function.onFun, disjoint_left]
    intro e he he'
    have key : ∀ k (e : Sym2 (Vertex m)),
        e ∈ (A c k).elim ∅ (fun b => univ.image (blockEdge m k b)) →
        ∀ v ∈ e, v.1 = k := by
      intro k e he v hv
      cases h : A c k with
      | none => simp [h] at he
      | some b =>
        simp only [h, Option.elim_some, mem_image, mem_univ, true_and] at he
        obtain ⟨i, rfl⟩ := he
        obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 hv
        rfl
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := ⟨_, Sym2.out_fst_mem e⟩
    exact hne ((key j e he v hv).symm.trans (key j' e he' v hv))

/-- **Main partial result.**  Take a disjoint union of cycles of even lengths
`2 * m j ≥ 4`, and matchings `matching m A c`, each consisting on every cycle of a
whole alternating pattern or of nothing.  If each has at least `n + 1` edges, where
`n` is the number of colours, then there is a rainbow matching using every colour. -/
theorem rainbow_matching_of_card [Fintype J] [Fintype C] (hm : ∀ j, 2 ≤ m j)
    (hsize : ∀ c, Fintype.card C + 1 ≤ (matching m A c).card) :
    ∃ E : C → Sym2 (Vertex m), (∀ c, E c ∈ matching m A c) ∧
      ∀ c d, c ≠ d → Apart (E c) (E d) := by
  obtain ⟨E, h1, h2⟩ := rainbow_matching m A fun c => by
    rw [← card_matching m A hm]
    exact hsize c
  exact ⟨E, fun c => (mem_matching m A c _).2 (h1 c), h2⟩

end Blocks

end AharoniBergerCyclePacking
