import Conjectures.EulerianLatticeUpperBound.Merge
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Eulerian lattices of rank 6 with many more facets than edges (Lemma 5)

The surface used here is a triangulation with vertex set `Fin 3 × ZMod n`, whose triangles are
`{(0, i), (1, j), (2, l)}` with `i + j + l ∈ {0, 1}`.  It has `3 n` vertices, `3 n ^ 2` edges and
`2 n ^ 2` triangles.  The square of this complex is a closed Eulerian 4-complex, and Lemma 4 applies.
-/

namespace EulerianLatticeUpperBound

open Finset

/-! ### Two-dimensional complexes with two triangles at every edge -/

section TwoDim

variable {V : Type} [DecidableEq V]

/-- All subsets of the members of `T`. -/
def closure (T : Finset (Finset V)) : Finset (Finset V) := T.biUnion powerset

lemma mem_closure {T : Finset (Finset V)} {S : Finset V} :
    S ∈ closure T ↔ ∃ t ∈ T, S ⊆ t := by simp [closure]

lemma sum_star {Δ : Finset (Finset V)} (N : ℕ) (hN : ∀ S ∈ Δ, #S ≤ N) (S : Finset V) :
    ∑ t ∈ Δ with S ⊆ t, sg #t = ∑ j ∈ range (N + 1), sg j * #{t ∈ Δ | S ⊆ t ∧ #t = j} := by
  have h : ∀ t ∈ Δ.filter (fun t => S ⊆ t), #t ∈ range (N + 1) := fun t ht =>
    mem_range.2 (Nat.lt_succ_of_le (hN t (mem_filter.1 ht).1))
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun j _ => ?_
  rw [filter_filter, sum_congr rfl (g := fun _ => sg j), sum_const, nsmul_eq_mul, mul_comm]
  intro t ht; rw [(mem_filter.1 ht).2.2]

lemma star_self {Δ : Finset (Finset V)} {S : Finset V} (hS : S ∈ Δ) :
    #{t ∈ Δ | S ⊆ t ∧ #t = #S} = 1 := by
  rw [card_eq_one]
  refine ⟨S, ext fun t => ?_⟩
  simp only [mem_filter, mem_singleton]
  exact ⟨fun h => (eq_of_subset_of_card_le h.2.1 h.2.2.le).symm, by rintro rfl; exact ⟨hS, Subset.rfl, rfl⟩⟩

lemma star_lt {Δ : Finset (Finset V)} {S : Finset V} {j : ℕ} (hj : j < #S) :
    #{t ∈ Δ | S ⊆ t ∧ #t = j} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro t - ⟨h1, h2⟩
  have := card_le_card h1; omega

lemma star_top {T : Finset (Finset V)} {N : ℕ} (hT : ∀ t ∈ T, #t = N) (S : Finset V) :
    (closure T).filter (fun t => S ⊆ t ∧ #t = N) = T.filter fun t => S ⊆ t := by
  ext t
  simp only [mem_filter, mem_closure]
  constructor
  · rintro ⟨⟨u, hu, htu⟩, h1, h2⟩
    have := eq_of_subset_of_card_le htu (by rw [hT u hu, h2])
    exact ⟨this ▸ hu, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨t, h1, Subset.rfl⟩, h2, hT t h1⟩

variable (T : Finset (Finset V))

lemma double_count (h2 : ∀ E, #E = 2 → (∃ t ∈ T, E ⊆ t) → #{t ∈ T | E ⊆ t} = 2) (S : Finset V) (c : ℕ)
    (hc : ∀ t ∈ T, S ⊆ t → #{E ∈ t.powersetCard 2 | S ⊆ E} = c) :
    #{E ∈ closure T | S ⊆ E ∧ #E = 2} * 2 = #{t ∈ T | S ⊆ t} * c := by
  refine card_mul_eq_card_mul (fun E t : Finset V => E ⊆ t) ?_ ?_
  · intro E hE
    simp only [mem_filter, mem_closure] at hE
    rw [← h2 E hE.2.2 hE.1, bipartiteAbove, filter_filter]
    congr 1
    ext t; simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hE.2.1.trans h.2, h.2⟩⟩
  · intro t ht
    obtain ⟨ht, hS⟩ := mem_filter.1 ht
    rw [← hc t ht hS, bipartiteBelow, filter_filter]
    congr 1
    ext E; simp only [mem_filter, mem_closure, mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2.2, h.2.1.2⟩, h.2.1.1⟩, fun h => ⟨⟨t, ht, h.1.1⟩, ⟨h.2, h.1.2⟩, h.1.1⟩⟩

/-- Pure two-dimensional complexes in which every edge lies in exactly two triangles. -/
lemma surfaceData (hne : T.Nonempty) (h3 : ∀ t ∈ T, #t = 3)
    (h2 : ∀ E, #E = 2 → (∃ t ∈ T, E ⊆ t) → #{t ∈ T | E ⊆ t} = 2) :
    SimplicialData V 2 (closure T) where
  down := by
    intro S hS R hR
    obtain ⟨t, h, h'⟩ := mem_closure.1 hS
    exact mem_closure.2 ⟨t, h, hR.trans h'⟩
  empty := by
    obtain ⟨t, h⟩ := hne
    exact mem_closure.2 ⟨t, h, empty_subset _⟩
  pure := by
    intro S hS
    obtain ⟨t, h, h'⟩ := mem_closure.1 hS
    exact ⟨t, mem_closure.2 ⟨t, h, Subset.rfl⟩, h', h3 t h⟩
  upper := by
    intro S hS h0
    have hN : ∀ S ∈ closure T, #S ≤ 3 := fun S hS => by
      obtain ⟨t, h, h'⟩ := mem_closure.1 hS
      exact h3 t h ▸ card_le_card h'
    have hpos := card_pos.2 (nonempty_iff_ne_empty.2 h0)
    have hle := hN S hS
    have hself := star_self hS
    rw [sum_star 3 hN S]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rw [star_lt hpos]
    have hcase : #S = 1 ∨ #S = 2 ∨ #S = 3 := by omega
    rcases hcase with h | h | h
    · rw [h] at hself
      have hd := double_count T h2 S 2 (by
        intro t ht hSt
        obtain ⟨v, rfl⟩ := card_eq_one.1 h
        have hv : v ∈ t := hSt (mem_singleton_self v)
        have e1 := card_filter_add_card_filter_not (s := t.powersetCard 2) (fun E => {v} ⊆ E)
        have e2 : (t.powersetCard 2).filter (fun E => ¬{v} ⊆ E) = (t.erase v).powersetCard 2 := by
          ext E; simp only [mem_filter, mem_powersetCard, singleton_subset_iff, subset_erase]
          tauto
        rw [e2, card_powersetCard, card_powersetCard, card_erase_of_mem hv, h3 t ht] at e1
        have : Nat.choose 3 2 = 3 := by decide
        simp only [this, Nat.add_one_sub_one, Nat.choose_self] at e1
        omega)
      rw [hself, star_top h3]
      have : #{E ∈ closure T | S ⊆ E ∧ #E = 2} = #{t ∈ T | S ⊆ t} := by omega
      rw [this]; simp [sg]
    · rw [h] at hself
      rw [star_lt (by omega : 1 < #S), hself, star_top h3, h2 S h (mem_closure.1 hS)]
      simp [sg]
    · rw [h] at hself
      rw [star_lt (by omega : 1 < #S), star_lt (by omega : 2 < #S), hself]
      simp [sg]

lemma edges_triangles (h3 : ∀ t ∈ T, #t = 3)
    (h2 : ∀ E, #E = 2 → (∃ t ∈ T, E ⊆ t) → #{t ∈ T | E ⊆ t} = 2) :
    #{E ∈ closure T | #E = 2} * 2 = #T * 3 := by
  have := double_count T h2 ∅ 3 (by
    intro t ht _
    simp [card_powersetCard, h3 t ht])
  simpa using this

end TwoDim

/-! ### The surface -/

section Surface

variable (n : ℕ) [NeZero n]

/-- The triangle `{(0, i), (1, j), (2, δ - i - j)}`. -/
def tri (p : (ZMod n × ZMod n) × Fin 2) : Finset (Fin 3 × ZMod n) :=
  {(0, p.1.1), (1, p.1.2), (2, (p.2.val : ZMod n) - p.1.1 - p.1.2)}

/-- All triangles. -/
def tris : Finset (Finset (Fin 3 × ZMod n)) := univ.image (tri n)

variable {n}

omit [NeZero n] in
lemma mem_tri {p : (ZMod n × ZMod n) × Fin 2} {a : Fin 3 × ZMod n} :
    a ∈ tri n p ↔ (a.1 = 0 ∧ a.2 = p.1.1) ∨ (a.1 = 1 ∧ a.2 = p.1.2) ∨
      (a.1 = 2 ∧ a.2 = (p.2.val : ZMod n) - p.1.1 - p.1.2) := by
  simp [tri, Prod.ext_iff]

omit [NeZero n] in
lemma tri_card (p : (ZMod n × ZMod n) × Fin 2) : #(tri n p) = 3 := by
  rw [tri, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp

omit [NeZero n] in
lemma val_inj (hn : 2 ≤ n) {a b : Fin 2} (h : (a.val : ZMod n) = b.val) : a = b := by
  have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact Fin.ext h'

omit [NeZero n] in
lemma tri_inj (hn : 2 ≤ n) : Function.Injective (tri n) := by
  rintro ⟨⟨i, j⟩, d⟩ ⟨⟨i', j'⟩, d'⟩ h
  have h0 : ((0 : Fin 3), i) ∈ tri n ((i', j'), d') := h ▸ mem_tri.2 (by simp)
  have h1 : ((1 : Fin 3), j) ∈ tri n ((i', j'), d') := h ▸ mem_tri.2 (by simp)
  have h2 : ((2 : Fin 3), (d.val : ZMod n) - i - j) ∈ tri n ((i', j'), d') :=
    h ▸ mem_tri.2 (by simp)
  rw [mem_tri] at h0 h1 h2
  simp at h0 h1 h2
  subst h0 h1
  have : (d.val : ZMod n) = d'.val := by simpa using h2
  rw [val_inj hn this]

lemma tris_card (hn : 2 ≤ n) : #(tris n) = 2 * n ^ 2 := by
  rw [tris, card_image_of_injective _ (tri_inj hn)]
  simp [ZMod.card]; ring

lemma edge_count (hn : 2 ≤ n) (E : Finset (Fin 3 × ZMod n)) (hE : #E = 2)
    (h : ∃ t ∈ tris n, E ⊆ t) : #{t ∈ tris n | E ⊆ t} = 2 := by
  have e0 : (tris n).filter (fun t => E ⊆ t) =
      (univ.filter fun p => E ⊆ tri n p).image (tri n) := by
    rw [tris, filter_image]
  rw [e0, card_image_of_injective _ (tri_inj hn)]
  suffices hs : ∃ g : Fin 2 → (ZMod n × ZMod n) × Fin 2, (∀ d, (g d).2 = d) ∧
      ∀ p, E ⊆ tri n p ↔ p = g p.2 by
    obtain ⟨g, g1, g2⟩ := hs
    have : (univ.filter fun p => E ⊆ tri n p) = univ.image g := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_image, g2]
      constructor
      · intro h; exact ⟨_, h.symm⟩
      · rintro ⟨d, rfl⟩; rw [g1]
    rw [this, card_image_of_injective]
    · simp
    · intro a b hab; rw [← g1 a, ← g1 b, hab]
  obtain ⟨t, ht, hEt⟩ := h
  obtain ⟨q, -, rfl⟩ := mem_image.1 ht
  obtain ⟨⟨a, x⟩, ⟨b, y⟩, hab, rfl⟩ := card_eq_two.1 hE
  have hne : a ≠ b := by
    rintro rfl
    have h1 := mem_tri.1 (hEt (mem_insert_self _ _))
    have h2 := mem_tri.1 (hEt (mem_insert_of_mem (mem_singleton_self _)))
    apply hab
    fin_cases a <;> simp at h1 h2 <;> rw [h1, h2]
  clear hEt ht hE e0 hab q
  -- the three positions of the edge
  have key : ∀ (a b : Fin 3) (x y : ZMod n), a < b →
      ∃ g : Fin 2 → (ZMod n × ZMod n) × Fin 2, (∀ d, (g d).2 = d) ∧
        ∀ p, ({(a, x), (b, y)} : Finset (Fin 3 × ZMod n)) ⊆ tri n p ↔ p = g p.2 := by
    intro a b x y hlt
    have hc : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun d => ((x, y), d), fun _ => rfl, ?_⟩
      rintro ⟨⟨i, j⟩, d⟩
      simp [insert_subset_iff, mem_tri, eq_comm]
    · refine ⟨fun d => ((x, (d.val : ZMod n) - x - y), d), fun _ => rfl, ?_⟩
      rintro ⟨⟨i, j⟩, d⟩
      simp only [insert_subset_iff, singleton_subset_iff, mem_tri, Prod.mk.injEq, and_true]
      simp
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩
    · refine ⟨fun d => (((d.val : ZMod n) - x - y, x), d), fun _ => rfl, ?_⟩
      rintro ⟨⟨i, j⟩, d⟩
      simp only [insert_subset_iff, singleton_subset_iff, mem_tri, Prod.mk.injEq, and_true]
      simp
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨by ring, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b x y h
  · rw [pair_comm]; exact key b a y x h

lemma tris_three : ∀ t ∈ tris n, #t = 3 := by
  intro t ht
  obtain ⟨q, -, rfl⟩ := mem_image.1 ht
  exact tri_card q

lemma tris_data (hn : 2 ≤ n) : SimplicialData (Fin 3 × ZMod n) 2 (closure (tris n)) :=
  surfaceData _ (univ_nonempty.image _) tris_three (edge_count hn)

/-- The surface. -/
abbrev X (hn : 2 ≤ n) : EulerianComplex 2 := EulerianComplex.ofFaces (tris_data hn)

lemma X_f (hn : 2 ≤ n) : (X hn).f 0 = 3 * n ∧ (X hn).f 1 = 3 * n ^ 2 ∧ (X hn).f 2 = 2 * n ^ 2 := by
  simp only [EulerianComplex.ofFaces_f]
  refine ⟨?_, ?_, ?_⟩
  · have e : (closure (tris n)).filter (fun S => #S = 0 + 1) =
        (univ : Finset (Fin 3 × ZMod n)).image fun v => {v} := by
      ext S
      simp only [mem_filter, mem_closure, zero_add, card_eq_one, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨-, v, rfl⟩; exact ⟨v, rfl⟩
      · rintro ⟨⟨a, x⟩, rfl⟩
        refine ⟨?_, _, rfl⟩
        have hc : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases hc with rfl | rfl | rfl
        · exact ⟨_, mem_image_of_mem (tri n) (mem_univ ((x, 0), 0)), by simp [mem_tri]⟩
        · exact ⟨_, mem_image_of_mem (tri n) (mem_univ ((0, x), 0)), by simp [mem_tri]⟩
        · exact ⟨_, mem_image_of_mem (tri n) (mem_univ ((-x, 0), 0)), by simp [mem_tri]⟩
    rw [e, card_image_of_injective _ singleton_injective]
    simp [ZMod.card]
  · have := edges_triangles (tris n) tris_three (edge_count hn)
    rw [tris_card hn] at this
    norm_num
    omega
  · have := star_top (T := tris n) tris_three ∅
    simp only [empty_subset, true_and, filter_true] at this
    norm_num
    rw [this, tris_card hn]

/-- The product of the surface with itself. -/
abbrev XX (hn : 2 ≤ n) : EulerianComplex 4 := (X hn).prod (X hn)

lemma XX_f (hn : 2 ≤ n) : (XX hn).f 0 = 9 * n ^ 2 ∧ (XX hn).f 1 = 18 * n ^ 3 ∧
    (XX hn).f 2 = 12 * n ^ 3 + 9 * n ^ 4 ∧ (XX hn).f 3 = 12 * n ^ 4 ∧ (XX hn).f 4 = 4 * n ^ 4 := by
  obtain ⟨h0, h1, h2⟩ := X_f hn
  have hbig : ∀ i, 3 ≤ i → (X hn).f i = 0 := by
    intro i hi
    rw [EulerianComplex.f, card_eq_zero, filter_eq_empty_iff]
    intro x _ h
    have := (X hn).rank_le x
    omega
  have h3 := hbig 3 le_rfl
  have h4 := hbig 4 (by omega)
  simp only [EulerianComplex.prod_f, Nat.antidiagonal_succ, Nat.antidiagonal_zero]
  simp [h0, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma XX_chi (hn : 2 ≤ n) : (XX hn).chi = ((n : ℤ) ^ 2 - 3 * n) ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := XX_f hn
  simp only [EulerianComplex.chi, sum_range_succ, range_zero, sum_empty, h0, h1, h2, h3, h4]
  push_cast; ring

end Surface

/-- The lattices of Lemma 5, one for every `n ≥ 4`; here `c` is the Euler characteristic. -/
lemma lattice_n (n : ℕ) (hn4 : 4 ≤ n) :
    ∃ (L : EulerianLattice.{0}) (c : ℤ), L.topRank = 6 ∧ 2 ≤ c ∧ c ≤ (n : ℤ) ^ 4 ∧
      (L.f 0 : ℤ) = (2 * c + 1) * (9 * n ^ 2) ∧ (L.f 1 : ℤ) = (2 * c + 1) * (18 * n ^ 3) ∧
      (L.f 2 : ℤ) = (2 * c + 1) * (12 * n ^ 3 + 9 * n ^ 4) ∧
      (L.f 3 : ℤ) = (2 * c + 1) * (12 * n ^ 4) ∧
      (L.f 4 : ℤ) = (2 * c + 1) * (4 * n ^ 4 - c) + 2 := by
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = ((n : ℤ) ^ 2 - 3 * n) ^ 2 := ⟨_, rfl⟩
  have hn4' : (4 : ℤ) ≤ n := by exact_mod_cast hn4
  have a0 : 4 ≤ (n : ℤ) ^ 2 - 3 * n := by nlinarith
  have a1 : (n : ℤ) ^ 2 - 3 * n ≤ (n : ℤ) ^ 2 := by omega
  have hchi : 2 ≤ c := by rw [hc]; nlinarith
  have hle : c ≤ (n : ℤ) ^ 4 := by
    rw [hc]
    calc ((n : ℤ) ^ 2 - 3 * n) ^ 2 ≤ ((n : ℤ) ^ 2) ^ 2 := pow_le_pow_left₀ (by omega) a1 2
      _ = (n : ℤ) ^ 4 := by ring
  have hX := (XX_chi hn2).trans hc.symm
  obtain ⟨h0, h1, h2, h3, h4⟩ := XX_f hn2
  have p2 : 2 * (XX hn2).chi ≤ (XX hn2).f 4 := by
    rw [hX, h4]; push_cast; linarith
  obtain ⟨L, hL, hf, hf4⟩ := lemma_4 (XX hn2) (by rw [hX]; exact hchi) p2
  have g0 := hf 0 (by omega)
  have g1 := hf 1 (by omega)
  have g2 := hf 2 (by omega)
  have g3 := hf 3 (by omega)
  rw [hX, h0] at g0; rw [hX, h1] at g1; rw [hX, h2] at g2; rw [hX, h3] at g3; rw [hX, h4] at hf4
  push_cast at g0 g1 g2 g3 hf4
  exact ⟨L, c, hL, hchi, hle, g0, g1, g2, g3, hf4⟩

/-- **Lemma 5.** For every `ε > 0` there is an Eulerian lattice of rank 6 with
`1, f₀, f₁ ≤ ε f₄` and `f₂, f₃ ≤ 5 f₄`. -/
theorem lemma_5 (ε : ℝ) (hε : 0 < ε) :
    ∃ L : EulerianLattice.{0}, L.topRank = 6 ∧ 1 ≤ ε * L.f 4 ∧ (L.f 0 : ℝ) ≤ ε * L.f 4 ∧
      (L.f 1 : ℝ) ≤ ε * L.f 4 ∧ (L.f 2 : ℝ) ≤ 5 * L.f 4 ∧ (L.f 3 : ℝ) ≤ 5 * L.f 4 := by
  obtain ⟨m, hm⟩ := exists_nat_ge (6 / ε)
  obtain ⟨n, hn⟩ : ∃ n, n = m + 4 := ⟨_, rfl⟩
  obtain ⟨L, c, hL, hc2, hc4, g0, g1, g2, g3, hf4⟩ := lattice_n n (by omega)
  refine ⟨L, hL, ?_⟩
  have hR : ∃ k : ℝ, 1 ≤ k ∧ (L.f 0 : ℝ) = k * (9 * n ^ 2) ∧ (L.f 1 : ℝ) = k * (18 * n ^ 3) ∧
      (L.f 2 : ℝ) = k * (12 * n ^ 3 + 9 * n ^ 4) ∧ (L.f 3 : ℝ) = k * (12 * n ^ 4) ∧
      k * (3 * n ^ 4) ≤ L.f 4 := by
    refine ⟨((2 * c + 1 : ℤ) : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (by omega : (1 : ℤ) ≤ 2 * c + 1)
    · exact_mod_cast g0
    · exact_mod_cast g1
    · exact_mod_cast g2
    · exact_mod_cast g3
    · have : (2 * c + 1) * (3 * (n : ℤ) ^ 4) ≤ L.f 4 := by
        rw [hf4]
        have := mul_le_mul_of_nonneg_left (by linarith : 3 * (n : ℤ) ^ 4 ≤ 4 * (n : ℤ) ^ 4 - c)
          (by omega : (0 : ℤ) ≤ 2 * c + 1)
        linarith
      exact_mod_cast this
  obtain ⟨k, k1, r0, r1, r2, r3, r4⟩ := hR
  have hnR : (4 : ℝ) ≤ n := by rw [hn]; push_cast; linarith [m.cast_nonneg (α := ℝ)]
  have hεn : 6 ≤ ε * n := by
    have : 6 / ε ≤ n := hm.trans (by rw [hn]; push_cast; linarith)
    rwa [div_le_iff₀ hε, mul_comm] at this
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hkn : 0 ≤ k * (n : ℝ) ^ 3 := by positivity
  have f1 : (L.f 1 : ℝ) ≤ ε * L.f 4 := by
    calc (L.f 1 : ℝ) = 6 * (3 * (k * n ^ 3)) := by rw [r1]; ring
      _ ≤ (ε * n) * (3 * (k * n ^ 3)) := by gcongr
      _ = ε * (k * (3 * n ^ 4)) := by ring
      _ ≤ ε * L.f 4 := by gcongr
  have f0 : (L.f 0 : ℝ) ≤ L.f 1 := by
    rw [r0, r1]
    gcongr
    · norm_num
    · linarith
    · norm_num
  have f00 : (1 : ℝ) ≤ L.f 0 := by rw [r0]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) (sq_nonneg (n : ℝ))]
  have h34 : (n : ℝ) ^ 3 * 4 ≤ (n : ℝ) ^ 4 := by
    calc (n : ℝ) ^ 3 * 4 ≤ (n : ℝ) ^ 3 * n := by gcongr
      _ = (n : ℝ) ^ 4 := by ring
  have h34' := mul_le_mul_of_nonneg_left h34 (by linarith : (0 : ℝ) ≤ k)
  have hk4 : 0 ≤ k * (n : ℝ) ^ 4 := by positivity
  refine ⟨f00.trans (f0.trans f1), f0.trans f1, f1, ?_, ?_⟩
  · rw [r2]; nlinarith
  · rw [r3]; nlinarith

end EulerianLatticeUpperBound
