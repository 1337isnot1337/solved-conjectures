import WildExchangeScore

/-!
# Two exchanges changing a sole failure twice

The two ends have different failure colours. We count ordered pairs of
moves using different pairs of blocks. The mass estimate is external.
-/

namespace WildExchange
open Finset WildFour

variable {C V : Type*} [DecidableEq C] {q : ℕ}

/-- Split the cost-one moves by colour classes. Unless one class is
large, take a smallest union of classes of size at least a third. -/
private theorem split_colours (B : Finset Move) (f : Move → Finset C)
    (one : ∀ s ∈ B, (f s).card = 1) (many : 21 + q ≤ B.card)
    (avail : ∀ d, (hit B f d).card + q + 1 ≤ B.card) :
    ∃ U ⊆ B, ∃ T ⊆ B, U.card + T.card = B.card ∧
      min (q+1) ((B.card+2)/3) ≤ U.card ∧ U.card ≤ T.card ∧
      ∀ s ∈ U, ∀ t ∈ T, f s ≠ f t := by
  let p := min (q+1) ((B.card+2)/3)
  let full (U : Finset Move) := ∀ s ∈ U, ∀ t ∈ B \ U, f s ≠ f t
  have split : ∃ U ⊆ B, p ≤ U.card ∧ U.card + p ≤ B.card ∧ full U := by
    by_cases large : ∃ d, p ≤ (hit B f d).card
    · obtain ⟨d, big⟩ := large
      refine ⟨hit B f d, filter_subset _ _, big, by have := avail d; unfold p; omega, ?_⟩
      intro s hs t ht he
      obtain ⟨hb, h⟩ := mem_sdiff.mp ht
      exact h (mem_filter.mpr ⟨hb, he ▸ (mem_filter.mp hs).2⟩)
    let choices := B.powerset.filter fun U => p ≤ U.card ∧ full U
    have ok : B ∈ choices :=
      mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), by unfold p; omega,
        fun _ _ _ ht => False.elim ((mem_sdiff.mp ht).2 (mem_sdiff.mp ht).1)⟩
    obtain ⟨U, hU, least⟩ := exists_min_image choices card ⟨B, ok⟩
    obtain ⟨raw, a, closed⟩ := mem_filter.mp hU
    have sub := mem_powerset.mp raw
    obtain ⟨s, hs⟩ := card_pos.mp (show 0 < U.card by unfold p at a; omega)
    obtain ⟨d, hd⟩ := card_eq_one.mp (one s (sub hs))
    let G := hit B f d
    have sg : s ∈ G := mem_filter.mpr ⟨sub hs, by simp [hd]⟩
    have strict : (U \ G).card < U.card := card_lt_card
      ⟨sdiff_subset, fun inv => (mem_sdiff.mp (inv hs)).2 sg⟩
    have low : (U \ G).card < p := by
      by_contra! h
      refine (not_lt.mpr (least (U \ G) (mem_filter.mpr
        ⟨mem_powerset.mpr (sdiff_subset.trans sub), h, ?_⟩))) strict
      intro x hx y hy eq
      obtain ⟨xu, xg⟩ := mem_sdiff.mp hx
      obtain ⟨yb, out⟩ := mem_sdiff.mp hy
      by_cases yu : y ∈ U
      · exact out (mem_sdiff.mpr ⟨yu, fun yg =>
          xg (mem_filter.mpr ⟨sub xu, eq.symm ▸ (mem_filter.mp yg).2⟩)⟩)
      exact closed x xu y (mem_sdiff.mpr ⟨yb, yu⟩) eq
    have bound : G.card < p := lt_of_not_ge (fun h => large ⟨d, h⟩)
    have := le_card_sdiff G U
    exact ⟨U, sub, a, by unfold p at *; omega, closed⟩
  obtain ⟨U, sub, a, b, diff⟩ := split
  have h := card_sdiff_of_subset sub
  rcases le_total U.card (B \ U).card with le | le
  · exact ⟨U, sub, _, sdiff_subset, by omega, a, le, diff⟩
  exact ⟨_, sdiff_subset, U, sub, by omega, by unfold p at *; omega, le,
    fun s hs t ht => (diff t ht s hs).symm⟩

private def pair (s : Move) : Block × Block := (s.1.1, s.2.1)

private def cell (U : Finset Move) (i : Block × Block) :=
  U.filter fun s => pair s = i

private def lost (U T : Finset Move) : Finset (Move × Move) :=
  (U ×ˢ T).filter fun z => pair z.1 = pair z.2

private def oriented (U T : Finset Move) := (U ×ˢ T) \ lost U T

private theorem cell_sum (U : Finset Move) : ∑ i, (cell U i).card = U.card :=
  (card_eq_sum_card_fiberwise (f := pair) (fun _ _ => mem_univ _)).symm

private theorem cell_bound {U T : Finset Move} (dis : Disjoint U T) (i : Block × Block) :
    (cell U i).card + (cell T i).card ≤ 9 := by
  have d : Disjoint (cell U i) (cell T i) :=
    dis.mono (filter_subset _ _) (filter_subset _ _)
  let P := same (i.1, 0) ×ˢ same (i.2, 0)
  have sub : cell U i ∪ cell T i ⊆ P := by
    intro s hs
    have e : pair s = i := (mem_union.mp hs).elim (fun h => (mem_filter.mp h).2)
      (fun h => (mem_filter.mp h).2)
    exact mem_product.mpr ⟨(mem_same _ _).mpr (congrArg (fun p : Block × Block => p.1) e),
      (mem_same _ _).mpr (congrArg (fun p : Block × Block => p.2) e)⟩
  rw [← card_union_of_disjoint d]
  exact (card_le_card sub).trans (by simp [P, card_same])

private theorem lost_eq (U T : Finset Move) :
    (lost U T).card = ∑ i, (cell U i).card * (cell T i).card := by
  rw [card_eq_sum_card_fiberwise (f := fun z : Move × Move => pair z.1)
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_product]
  congr 1
  ext z
  simp only [lost, cell, mem_filter, mem_product]
  exact ⟨fun ⟨⟨⟨x,y⟩,e⟩,h⟩ => ⟨⟨x,h⟩,y,e.symm.trans h⟩,
    fun ⟨⟨x,h⟩,y,k⟩ => ⟨⟨⟨x,y⟩,h.trans k.symm⟩,h⟩⟩

private theorem lost_bounds {U T : Finset Move} (d : Disjoint U T) :
    (lost U T).card ≤ 8 * U.card ∧ 4 * (lost U T).card ≤ 9 * (U.card + T.card) := by
  rw [lost_eq, ← cell_sum U, ← cell_sum T, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    have := cell_bound d i
    by_cases h : (cell U i).card = 0
    · simp [h]
    rw [Nat.mul_comm 8]
    exact Nat.mul_le_mul_left _ (by omega)
  refine sum_le_sum fun i _ => ?_
  have h := cell_bound d i
  rcases le_total (cell U i).card (cell T i).card with b | b <;>
    nlinarith [Nat.mul_le_mul_right ((cell U i).card + (cell T i).card) h]

private theorem path_product {n m h : ℕ} (many : 21 + q ≤ n + m)
    (a : min (q+1) ((n+m+2)/3) ≤ n) (b : n ≤ m)
    (x : h ≤ 8 * n) (y : 4 * h ≤ 9 * (n + m)) :
    12 * (q + 1) ≤ n * m - h := by
  suffices 12 * (q + 1) + h ≤ n * m by omega
  by_cases balanced : m ≤ 2 * n
  · have h1 : 2 * (n+m)^2 ≤ 9 * n * m := by nlinarith
    have h2 : 513 * (n+m) ≤ 8 * (n+m)^2 + 8640 := by
      by_cases low : n+m ≤ 32
      · nlinarith
      have : 33 ≤ n+m := by omega
      nlinarith
    nlinarith
  have z : q + 1 ≤ n := by omega
  by_cases big : 20 ≤ m
  · nlinarith [Nat.mul_le_mul_left n big]
  have : n ≤ 12 := by omega
  nlinarith [Nat.mul_le_mul_left n many]

private theorem oriented_card {U T : Finset Move} (dis : Disjoint U T)
    (many : 21 + q ≤ U.card + T.card)
    (a : min (q+1) ((U.card+T.card+2)/3) ≤ U.card) (b : U.card ≤ T.card) :
    12 * (q + 1) ≤ (oriented U T).card := by
  unfold oriented
  rw [card_sdiff_of_subset (show lost U T ⊆ U ×ˢ T from filter_subset _ _),card_product]
  exact path_product many a b (lost_bounds dis).1 (lost_bounds dis).2

private theorem oriented_mem {U T : Finset Move} {z : Move × Move}
    (h : z ∈ oriented U T) : z.1 ∈ U ∧ z.2 ∈ T ∧ pair z.1 ≠ pair z.2 := by
  obtain ⟨g, e⟩ := mem_sdiff.mp h
  exact ⟨(mem_product.mp g).1, (mem_product.mp g).2, fun eq => e (mem_filter.mpr ⟨g, eq⟩)⟩

private theorem different_blocks {X : Finset Block} {s t : Move}
    (hs : s ∈ cross X) (ht : t ∈ cross X) (far : pair s ≠ pair t) :
    ({s.1.1, s.2.1} : Finset Block) ≠ {t.1.1, t.2.1} := by
  have s₁ := (mem_product.mp (mem_product.mp hs).1).1
  have s₂ := (mem_sdiff.mp (mem_product.mp (mem_product.mp hs).2).1).2
  have t₁ := (mem_product.mp (mem_product.mp ht).1).1
  have t₂ := (mem_sdiff.mp (mem_product.mp (mem_product.mp ht).2).1).2
  intro e
  have m : t.1.1 ∈ ({s.1.1, s.2.1} : Finset Block) := by rw [e]; simp
  have n : t.2.1 ∈ ({s.1.1, s.2.1} : Finset Block) := by rw [e]; simp
  simp only [mem_insert, mem_singleton] at m n
  have i : t.1.1 = s.1.1 := m.resolve_right (fun he => s₂ (he ▸ t₁))
  have j : t.2.1 = s.2.1 := n.resolve_left (fun he => t₂ (he.symm ▸ s₁))
  exact far (Prod.ext i.symm j.symm)

variable [Fintype C] (F : Factorization V C)

/-- An ordered pair of exchanges via the centre L, starting and ending
with different sole failures, with different unordered block pairs. -/
def Via (L : Layout V) (c : C) (s t : Move) : Prop :=
  ({s.1.1, s.2.1} : Finset Block) ≠ {t.1.1, t.2.1} ∧
    ∃ d e : C, d ≠ e ∧ after F L s = {d} ∧ after F L t = {e} ∧
      Path F (change L s) s t d c 1 ∧ Path F (change L t) t s e c 1

omit [DecidableEq C] in
private theorem via_symm {L : Layout V} {c : C} {s t : Move}
    (h : Via F L c s t) : Via F L c t s := by
  obtain ⟨ne, d, e, diff, a, b, p, r⟩ := h
  exact ⟨ne.symm, e, d, diff.symm, b, a, r, p⟩

/-- Both orientations are counted. The first two inequalities also
record the numbers of individual moves and choices protecting d. -/
def ThreeCentre (q : ℕ) (L : Layout V) (c : C) (X : Finset Block) : Prop :=
  let B := cheap (repairs F L c X) (after F L)
  bad F L = {c} ∧ 21 + q ≤ B.card ∧
    (∀ d, q + 1 ≤ (B.filter fun s => d ∉ after F L s).card) ∧
    ∃ T ⊆ B ×ˢ B, 24 * (q + 1) ≤ T.card ∧ ∀ z ∈ T, Via F L c z.1 z.2

/-- Test 1, with prices and raw threshold σ in units of 1/72. -/
theorem three_of_score (L : Layout V) (c : C) (X : Finset Block)
    (Q : C → ℕ) (σ u : ℕ) (lo : 20 ≤ u)
    (start : bad F L = {c}) (pos : ∀ s ∈ repairs F L c X, 0 < (after F L s).card)
    (pass : score (repairs F L c X) (damage F L c X) Q σ u 1 0 < σ - 72 * (u + q)) :
    ThreeCentre F q L c X := by
  let R := repairs F L c X
  let f := after F L
  let B := cheap R f
  let D := damage F L c X
  have caps := damage_bound F L c X
  have cost := sum_score D Q σ u 1 0 caps
  have cheapest := cheap_bound pos
  have slack : u + q + 1 + (∑ d, (D d - u)) ≤ B.card := by
    change score R D Q σ u 1 0 < σ - 72 * (u + q) at pass
    change 2 * R.card ≤ total R f + B.card at cheapest
    change σ + 72 * total R f + 0 + 72 * _ ≤ score R D Q σ u 1 0 + 144 * R.card at cost
    omega
  have many : 21 + q ≤ B.card := by omega
  have avail (d) : (hit B f d).card + q + 1 ≤ B.card := by
    have h : D d - u ≤ ∑ i, (D i - u) :=
      single_le_sum (f := fun i => D i - u) (fun _ _ => Nat.zero_le _) (mem_univ d)
    have le : (hit B f d).card ≤ D d :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (caps d)
    omega
  refine ⟨start, many, ?_, ?_⟩
  · intro d
    have e := card_filter_add_card_filter_not (s := B) (fun s => d ∈ f s)
    have h := avail d
    unfold hit at h
    change q + 1 ≤ (B.filter fun s => d ∉ f s).card
    omega
  obtain ⟨U, us, T, ts, sz, a, b, diff⟩ :=
    split_colours B f (fun _ h => (mem_filter.mp h).2) many avail
  have dis : Disjoint U T :=
    disjoint_left.mpr fun s hs ht => diff s hs s ht rfl
  let A := oriented U T
  have bound : 12 * (q + 1) ≤ A.card := oriented_card dis (many.trans sz.ge) (by rw [sz]; exact a) b
  have ok (z : Move × Move) (hz : z ∈ A) : z ∈ B ×ˢ B ∧ Via F L c z.1 z.2 := by
    obtain ⟨h, k, far⟩ := oriented_mem hz
    obtain ⟨hr, hn⟩ := mem_filter.mp (us h)
    obtain ⟨kr, kn⟩ := mem_filter.mp (ts k)
    obtain ⟨d, hd⟩ := card_eq_one.mp hn
    obtain ⟨e, he⟩ := card_eq_one.mp kn
    have ne : d ≠ e := fun eq => diff _ h _ k (hd.trans (eq.symm ▸ he.symm))
    refine ⟨mem_product.mpr ⟨us h, ts k⟩,
      different_blocks (repaired hr).1 (repaired kr).1 far, d, e, ne, hd, he, ?_, ?_⟩
    · exact path_of_keep start hr hd kr (by change d ∉ f z.2; rw [he, mem_singleton]; exact ne) kn
    exact path_of_keep start kr he hr (by change e ∉ f z.1; rw [hd, mem_singleton]; exact ne.symm) hn
  have both (z : Move × Move) (h : z ∈ A ∪ A.image Prod.swap) :
      z ∈ B ×ˢ B ∧ Via F L c z.1 z.2 := by
    rcases mem_union.mp h with g | g
    · exact ok z g
    obtain ⟨w, hw, rfl⟩ := mem_image.mp g
    obtain ⟨x, y⟩ := ok w hw
    exact ⟨mem_product.mpr (mem_product.mp x).symm, via_symm F y⟩
  refine ⟨A ∪ A.image Prod.swap, fun z h => (both z h).1, ?_, fun z h => (both z h).2⟩
  have apart : Disjoint A (A.image Prod.swap) := by
    refine disjoint_left.mpr fun z hz g => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp g
    exact disjoint_left.mp dis (oriented_mem hw).1 (oriented_mem hz).2.1
  rw [card_union_of_disjoint apart, card_image_of_injective _ Prod.swap_injective]
  omega

/-- The mass hypothesis is the normalized marked bound after clearing
denominators. Discard all neighbours of wins before applying the local
test. The inputs are per layout, with the root prescribed. -/
theorem three_of_mass (ppm : ℕ) (E W : Finset (Layout V)) (root : V)
    (c : Layout V → C) (X : Layout V → Finset Block)
    (Q : Layout V → C → ℕ) (σ u : Layout V → ℕ) (N scale : ℕ)
    (lo : ∀ L ∈ E, 20 ≤ u L)
    (fixed : ∀ L ∈ E, L none = root)
    (start : ∀ L ∈ E, bad F L = {c L})
    (wins : ∀ P : Layout V, P none = root → bad F P = ∅ → P ∈ W)
    (pos : 0 < scale)
    (divide : ∀ L ∈ E, scale / (σ L - 72 * (u L + q)) * (σ L - 72 * (u L + q)) = scale)
    (mass : ppm * N * scale + 1000000 * ∑ L ∈ E,
      (scale / (σ L - 72 * (u L + q)) *
       score (repairs F L (c L) (X L)) (damage F L (c L) (X L)) (Q L) (σ L) (u L) 1 0) ≤
        1000000 * scale * (2 * W.card + E.card)) :
    ∃ T ⊆ E, ppm * N ≤ 1000000 * (497 * W.card + T.card) ∧
      ∀ L ∈ T, ThreeCentre F q L (c L) (X L) := by
  classical
  let f := fun L => score (repairs F L (c L) (X L)) (damage F L (c L) (X L)) (Q L)
    (σ L) (u L) 1 0
  let t := fun L => σ L - 72 * (u L + q)
  let good := E.filter fun L => f L < t L
  have hn : ppm * N ≤ 1000000 * (2 * W.card + good.card) :=
    pass_count E f t W.card N scale ppm pos divide mass
  refine ⟨good \ beside W, sdiff_subset.trans (filter_subset _ _), ?_, ?_⟩
  · have := le_card_sdiff (beside W) good
    have := beside_card W
    omega
  intro L hL
  obtain ⟨hg, hm⟩ := mem_sdiff.mp hL
  obtain ⟨he, hs⟩ := mem_filter.mp hg
  apply three_of_score F L (c L) (X L) (Q L) (σ L) (u L) (lo L he) (start L he) _ hs
  intro s hr
  apply card_pos.mpr
  apply nonempty_iff_ne_empty.mpr
  intro e
  exact hm (beside_of_change W (repaired hr).1
    (wins (change L s) ((change_root L s).trans (fixed L he)) e))

/-- Ordered pairs with different block pairs and three distinct sole failures. -/
noncomputable def pathPairs (L : Layout V) (c : C) (X : Finset Block) : Finset (Move × Move) := by
  classical
  let B := cheap (repairs F L c X) (after F L)
  exact (B ×ˢ B).filter fun z => Via F L c z.1 z.2

private theorem pair_score (L : Layout V) (c : C) (X : Finset Block)
    (Q : C → ℕ) (σ u : ℕ) (lo : 20 ≤ u) (start : bad F L = {c})
    (pos : ∀ s ∈ repairs F L c X, 0 < (after F L s).card) :
    24 * ((σ - 72 * u - score (repairs F L c X) (damage F L c X) Q σ u 1 0 + 71) / 72)
      ≤ (pathPairs F L c X).card := by
  classical
  let n := (σ - 72 * u - score (repairs F L c X) (damage F L c X) Q σ u 1 0 + 71) / 72
  by_cases h : n = 0
  · unfold n at h
    rw [h]
    exact Nat.zero_le _
  obtain ⟨q, he⟩ := Nat.exists_eq_succ_of_ne_zero h
  unfold n at he
  have z := three_of_score (q := q) F L c X Q σ u lo start pos (by omega)
  obtain ⟨T, sub, many, ok⟩ := z.2.2.2
  have inc : T ⊆ pathPairs F L c X := fun z hz => mem_filter.mpr ⟨sub hz, ok z hz⟩
  rw [he]
  exact many.trans (card_le_card inc)

private theorem pair_scale {s t f n : ℕ} (lo : 4968 ≤ t)
    (divide : s / t * t = s) (bound : 24 * ((t - f + 71) / 72) ≤ n) :
    1656 * s ≤ s * n + 1656 * (s / t * f) := by
  have a : 1656 * t ≤ n * 4968 + 1656 * f := by omega
  have b := a.trans (Nat.add_le_add_right (Nat.mul_le_mul_left n lo) _)
  have h := Nat.mul_le_mul_left (s / t) b
  calc
    1656 * s = s / t * (1656 * t) := by
      rw [Nat.mul_left_comm, divide]
    _ ≤ s / t * (n * t + 1656 * f) := h
    _ = s * n + 1656 * (s / t * f) := by
      rw [Nat.mul_add, Nat.mul_left_comm (s / t) n t, divide,
        Nat.mul_comm n s, Nat.mul_left_comm (s / t) 1656 f]

/-- If there is no win, retain the full score surplus as a count of
paths. With ppm = 1318 this gives more than twice the number of layouts. -/
theorem paths_of_mass (ppm : ℕ) (E : Finset (Layout V)) (root : V)
    (c : Layout V → C) (X : Layout V → Finset Block)
    (Q : Layout V → C → ℕ) (σ u : Layout V → ℕ) (N scale : ℕ)
    (lo : ∀ L ∈ E, 20 ≤ u L) (threshold : ∀ L ∈ E, 4968 ≤ σ L - 72 * u L)
    (fixed : ∀ L ∈ E, L none = root)
    (start : ∀ L ∈ E, bad F L = {c L})
    (noWin : ∀ P : Layout V, P none = root → bad F P ≠ ∅)
    (pos : 0 < scale)
    (divide : ∀ L ∈ E, scale / (σ L - 72 * u L) * (σ L - 72 * u L) = scale)
    (mass : ppm * N * scale + 1000000 * ∑ L ∈ E,
      (scale / (σ L - 72 * u L) *
       score (repairs F L (c L) (X L)) (damage F L (c L) (X L)) (Q L) (σ L) (u L) 1 0) ≤
        1000000 * scale * E.card) :
    1656 * ppm * N ≤ 1000000 * ∑ L ∈ E, (pathPairs F L (c L) (X L)).card := by
  have per (L) (h : L ∈ E) :
      1656 * scale ≤ scale * (pathPairs F L (c L) (X L)).card +
        1656 * (scale / (σ L - 72 * u L) *
          score (repairs F L (c L) (X L)) (damage F L (c L) (X L)) (Q L) (σ L) (u L) 1 0) :=
    pair_scale (threshold L h) (divide L h) (pair_score F L (c L) (X L) (Q L) (σ L) (u L)
      (lo L h) (start L h) (fun s _ => card_pos.mpr (nonempty_iff_ne_empty.mpr
        (noWin (change L s) ((change_root L s).trans (fixed L h))))))
  have bound := sum_le_sum per
  rw [sum_const, Nat.nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at bound
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [mass, bound]

end WildExchange
