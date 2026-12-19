import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Triangle-free independence ratio: the linear bound `289 m < n + 208 a`

Formalization of the linear bound in `results/triangle-free-independence-ratio/PROOF.md`.

For a finite triangle-free simple graph `G` on `n ≥ 1` vertices with independence number
`a = G.indepNum`, let `m` be the mean size of a uniformly random independent set of `G` (the
empty set included).  We prove `289 m < n + 208 a` and its corollary `a > 4 m / 3` when
`a / n ≥ 4 / 35`.

The written proof uses the Radziszowski–Kreher minimum edge theorem
(`e(3, k+1, n) ≥ 6 n - 13 k`), a published, computer-assisted result that is not formalized
here.  It enters as the explicit hypothesis `RadziszowskiKreherBound`.  Every other step
(the two residual-graph counting identities, `2^d ≥ 8 d - 16`, strictness, the bound on the
residual independence number and the final arithmetic) is proved without it, under only the
ambient hypotheses of the statement: `sum_pow_nbr` assumes `G.CliqueFree 3`, and
`exists_low_degree` assumes `G.CliqueFree 3` and `Nonempty V`.

Not covered: Shearer's degree-sequence corollary (maximum degree ≤ 21, order ≤ 192), the
simultaneous local extension at arbitrary activities (Martinsson–Steiner), and `LIMIT.md`.
-/

namespace TriangleFreeIndependenceRatio

open Finset SimpleGraph

universe u

/-- The Radziszowski–Kreher minimum edge theorem: a triangle-free graph on `n` vertices with
no independent set of size `k + 1` has at least `6 n - 13 k` edges. -/
def RadziszowskiKreherBound : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (k : ℕ),
    H.CliqueFree 3 → H.indepNum ≤ k → 6 * Nat.card W ≤ Nat.card H.edgeSet + 13 * k

section

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

open Classical in
/-- All independent sets of `G` (including the empty set). -/
noncomputable def indepSets : Finset (Finset V) :=
  univ.filter fun s => G.IsIndepSet (s : Set V)

/-- The mean size of a uniformly random independent set of `G`, the empty set included. -/
noncomputable def meanIndepSize : ℚ :=
  ((∑ s ∈ indepSets G, s.card : ℕ) : ℚ) / ((indepSets G).card : ℚ)


/-! ### Counting lemmas -/

lemma sum_card_swap {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α)
    (f : α → Finset β) :
    ∑ a ∈ s, (f a).card = ∑ b, (s.filter fun a => b ∈ f a).card := by
  classical
  calc ∑ a ∈ s, (f a).card = ∑ a ∈ s, ∑ _b ∈ f a, (1 : ℕ) := by simp
    _ = ∑ b ∈ (univ : Finset β), ∑ _a ∈ s.filter (fun a => b ∈ f a), (1 : ℕ) :=
        Finset.sum_comm' (by intro a b; simp)
    _ = _ := by simp

open Classical in
/-- Vertices outside `I` with no neighbour in `I` (the residual graph's vertex set). -/
noncomputable def avail (I : Finset V) : Finset V :=
  univ.filter fun v => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u

open Classical in
/-- Neighbours of `v` inside the residual vertex set of `I`. -/
noncomputable def nbr (I : Finset V) (v : V) : Finset V :=
  (avail G I).filter (G.Adj v)

variable {G}

lemma mem_avail {I : Finset V} {v : V} :
    v ∈ avail G I ↔ v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u := by
  classical
  simp [avail]

lemma mem_nbr {I : Finset V} {v w : V} :
    w ∈ nbr G I v ↔ w ∈ avail G I ∧ G.Adj v w := by
  classical
  simp [nbr]

omit [Fintype V] [DecidableEq V] in
lemma indep_iff {s : Finset V} :
    G.IsIndepSet (s : Set V) ↔ ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y := by
  rw [isIndepSet_iff]
  constructor
  · intro h x hx y hy hxy
    exact h hx hy (G.ne_of_adj hxy) hxy
  · intro h x hx y hy _
    exact h x hx y hy

lemma mem_indepSets {s : Finset V} :
    s ∈ indepSets G ↔ ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y := by
  classical
  simp only [indepSets, mem_filter, mem_univ, true_and]
  exact indep_iff

/-! ### The two counting identities -/

/-- `∑_I |avail I| = ∑_I |I|`. -/
theorem sum_card_avail :
    ∑ I ∈ indepSets G, (avail G I).card = ∑ I ∈ indepSets G, I.card := by
  classical
  rw [sum_card_swap]
  refine Eq.trans ?_ (sum_card_swap (indepSets G) (fun I : Finset V => I)).symm
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.card_bij' (fun I _ => insert v I) (fun J _ => J.erase v) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [mem_filter] at hI ⊢
    obtain ⟨hI, hv⟩ := hI
    rw [mem_avail] at hv
    rw [mem_indepSets] at hI ⊢
    refine ⟨?_, by simp⟩
    intro x hx y hy
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact G.irrefl
    · exact hv.2 y hy
    · exact fun h => hv.2 x hx h.symm
    · exact hI x hx y hy
  · intro J hJ
    simp only [mem_filter] at hJ ⊢
    obtain ⟨hJ, hv⟩ := hJ
    rw [mem_indepSets] at hJ
    refine ⟨?_, ?_⟩
    · rw [mem_indepSets]
      intro x hx y hy
      exact hJ x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    · rw [mem_avail]
      refine ⟨by simp, fun u hu => hJ v hv u (mem_of_mem_erase hu)⟩
  · intro I hI
    simp only [mem_filter] at hI
    exact erase_insert ((mem_avail.1 hI.2).1)
  · intro J hJ
    simp only [mem_filter] at hJ
    exact insert_erase hJ.2

/-- `∑_I ∑_{v ∈ avail I} 2^{deg_H v} = ∑_I (n - |I|)`, in a triangle-free graph. -/
theorem sum_pow_nbr (hG : G.CliqueFree 3) :
    ∑ I ∈ indepSets G, ∑ v ∈ avail G I, 2 ^ (nbr G I v).card =
      ∑ I ∈ indepSets G, (univ \ I).card := by
  classical
  rw [sum_card_swap]
  rw [Finset.sum_comm' (t' := (univ : Finset V))
    (s' := fun v => (indepSets G).filter fun I => v ∈ avail G I)
    (by intro I v; simp)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [← Finset.card_powerset]
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun p _ => p.1 ∪ p.2)
    (fun J _ => ⟨J.filter (fun x => ¬ G.Adj v x), J.filter (G.Adj v)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨I, T⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset] at hp ⊢
    obtain ⟨⟨hI, hv⟩, hT⟩ := hp
    rw [mem_avail] at hv
    rw [mem_indepSets] at hI ⊢
    have hTn : ∀ w ∈ T, w ∈ avail G I ∧ G.Adj v w := fun w hw => mem_nbr.1 (hT hw)
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hI x hx y hy
      · exact fun h => (mem_avail.1 (hTn y hy).1).2 x hx h.symm
      · exact (mem_avail.1 (hTn x hx).1).2 y hy
      · intro hxy
        exact hG {v, x, y} (is3Clique_triple_iff.2 ⟨(hTn x hx).2, (hTn y hy).2, hxy⟩)
    · simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
      exact ⟨hv.1, fun h => G.irrefl (hTn v h).2⟩
  · intro J hJ
    simp only [mem_filter, mem_sdiff, mem_univ, true_and] at hJ
    obtain ⟨hJ, hv⟩ := hJ
    rw [mem_indepSets] at hJ
    simp only [mem_sigma, mem_filter, mem_powerset]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_indepSets]
      intro x hx y hy
      exact hJ x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
    · rw [mem_avail]
      refine ⟨fun h => hv (mem_filter.1 h).1, fun u hu => (mem_filter.1 hu).2⟩
    · intro w hw
      rw [mem_filter] at hw
      rw [mem_nbr, mem_avail]
      refine ⟨⟨fun h => (mem_filter.1 h).2 hw.2, fun u hu => ?_⟩, hw.2⟩
      exact hJ w hw.1 u (mem_filter.1 hu).1
  · rintro ⟨I, T⟩ hp
    simp only [mem_sigma, mem_filter, mem_powerset] at hp
    obtain ⟨⟨hI, hv⟩, hT⟩ := hp
    rw [mem_avail] at hv
    have hTn : ∀ w ∈ T, w ∈ avail G I ∧ G.Adj v w := fun w hw => mem_nbr.1 (hT hw)
    simp only [Sigma.mk.injEq, heq_eq_eq]
    constructor
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, hn⟩
        · exact hx
        · exact absurd (hTn x hx).2 hn
      · intro hx
        exact ⟨Or.inl hx, fun h => hv.2 x hx h⟩
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, ha⟩
        · exact absurd ha (hv.2 x hx)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, (hTn x hx).2⟩
  · intro J _
    ext x
    simp only [mem_union, mem_filter]
    tauto

/-! ### The residual graph and the edge bound -/

omit [Fintype V] [DecidableEq V] in
lemma card_coe_finset (S : Finset V) : Nat.card (S : Set V) = S.card := by
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

omit [Fintype V] [DecidableEq V] in
open Classical in
lemma two_mul_card_edgeSet_induce (S : Finset V) :
    2 * Nat.card (G.induce (S : Set V)).edgeSet = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset, comap_adj] at hy
    simp only [mem_filter]
    exact ⟨y.2, hy⟩
  · intro y _ z _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_filter] at hw
    refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
    rw [mem_neighborFinset, comap_adj]
    exact hw.2

lemma indepNum_induce_avail_add_le {I : Finset V} (hI : I ∈ indepSets G) :
    (G.induce (avail G I : Set V)).indepNum + I.card ≤ G.indepNum := by
  classical
  obtain ⟨t, ht⟩ := (G.induce (avail G I : Set V)).exists_isNIndepSet_indepNum
  set T : Finset V := t.map (Function.Embedding.subtype _) with hTdef
  have hTcard : T.card = (G.induce (avail G I : Set V)).indepNum := by
    rw [hTdef, card_map]; exact ht.card_eq
  have hTmem : ∀ w ∈ T, w ∈ avail G I := by
    intro w hw
    rw [hTdef, mem_map] at hw
    obtain ⟨x, _, rfl⟩ := hw
    exact x.2
  have hTind : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rw [hTdef, mem_map] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have hne : x' ≠ y' := fun h => G.irrefl (h ▸ hxy)
    exact ht.isIndepSet (by exact_mod_cast hx') (by exact_mod_cast hy') hne hxy
  rw [mem_indepSets] at hI
  have hdisj : Disjoint T I := by
    rw [Finset.disjoint_left]
    intro w hw hwI
    exact (mem_avail.1 (hTmem w hw)).1 hwI
  have hind : G.IsIndepSet ((T ∪ I : Finset V) : Set V) := by
    rw [indep_iff]
    intro x hx y hy
    rw [mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hTind x hx y hy
    · exact (mem_avail.1 (hTmem x hx)).2 y hy
    · exact fun h => (mem_avail.1 (hTmem y hy)).2 x hx h.symm
    · exact hI x hx y hy
  have := hind.card_le_indepNum
  rw [card_union_of_disjoint hdisj, hTcard] at this
  exact this

/-- The per-sample consequence of the Radziszowski–Kreher bound:
`12 |V(H)| + 26 |I| ≤ ∑_{v ∈ V(H)} deg_H v + 26 α(G)`. -/
lemma rk_residual (hRK : RadziszowskiKreherBound.{u}) (hG : G.CliqueFree 3)
    {I : Finset V} (hI : I ∈ indepSets G) :
    12 * (avail G I).card + 26 * I.card ≤
      ∑ v ∈ avail G I, (nbr G I v).card + 26 * G.indepNum := by
  classical
  have hcf : (G.induce (avail G I : Set V)).CliqueFree 3 :=
    hG.comap (Copy.induce G _).isContained
  have h1 := hRK (avail G I : Set V) (G.induce (avail G I : Set V)) _ hcf le_rfl
  rw [card_coe_finset] at h1
  have h2 := two_mul_card_edgeSet_induce (G := G) (avail G I)
  have h3 := indepNum_induce_avail_add_le hI
  have h4 : ∑ v ∈ avail G I, (nbr G I v).card =
      ∑ v ∈ avail G I, ((avail G I).filter (G.Adj v)).card := by
    rfl
  omega

lemma eight_mul_le_pow (d : ℕ) : 8 * d ≤ 2 ^ d + 16 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases Nat.lt_or_ge d 3 with h | h
    · interval_cases d <;> norm_num
    · have : 8 ≤ 2 ^ d := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ]
      omega

/-- In a nonempty triangle-free graph some sample has a residual vertex of residual degree at
most one: remove one vertex `u` from a maximum independent set. -/
lemma exists_low_degree [Nonempty V] (hG : G.CliqueFree 3) :
    ∃ I ∈ indepSets G, ∃ v ∈ avail G I, (nbr G I v).card ≤ 1 := by
  classical
  obtain ⟨A, hA⟩ := G.maximumIndepSet_exists
  have hAcard := G.maximumIndepSet_card_eq_indepNum A hA
  have hAind := hA.isIndepSet
  obtain ⟨x⟩ := ‹Nonempty V›
  have hpos : 0 < A.card := by
    have := hA.maximum {x} (by simp)
    simpa using this
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
  rw [indep_iff] at hAind
  refine ⟨A.erase u, ?_, u, ?_, ?_⟩
  · rw [mem_indepSets]
    intro a ha b hb
    exact hAind a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  · rw [mem_avail]
    exact ⟨by simp, fun w hw => hAind u hu w (mem_of_mem_erase hw)⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.1 hlt
    rw [mem_nbr, mem_avail] at hw₁ hw₂
    have h12 : ¬ G.Adj w₁ w₂ := fun h =>
      hG {u, w₁, w₂} (is3Clique_triple_iff.2 ⟨hw₁.2, hw₂.2, h⟩)
    set B : Finset V := insert w₁ (insert w₂ (A.erase u)) with hB
    have hBind : G.IsIndepSet (B : Set V) := by
      rw [indep_iff]
      intro a ha b hb
      rw [hB, mem_insert, mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact G.irrefl
      · exact h12
      · exact hw₁.1.2 b hb
      · exact fun h => h12 h.symm
      · exact G.irrefl
      · exact hw₂.1.2 b hb
      · exact fun h => hw₁.1.2 a ha h.symm
      · exact fun h => hw₂.1.2 a ha h.symm
      · exact hAind a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    have hBcard : B.card = A.card + 1 := by
      rw [hB, card_insert_of_notMem, card_insert_of_notMem hw₂.1.1, card_erase_of_mem hu]
      · have : 0 < A.card := hpos
        omega
      · rw [mem_insert, not_or]
        exact ⟨hne, hw₁.1.1⟩
    have := hA.maximum B hBind
    omega

/-! ### Assembly -/

lemma empty_mem_indepSets : (∅ : Finset V) ∈ indepSets G := by
  rw [mem_indepSets]; simp

/-- Cleared-denominator form of the main inequality:
`289 · ∑_I |I| < (n + 208 α(G)) · #{independent sets}`. -/
theorem linear_bound_nat_of_radziszowskiKreher (hRK : RadziszowskiKreherBound.{u})
    [Nonempty V] (hG : G.CliqueFree 3) :
    289 * ∑ I ∈ indepSets G, I.card <
      (Fintype.card V + 208 * G.indepNum) * (indepSets G).card := by
  classical
  set N := (indepSets G).card
  set a := G.indepNum
  set n := Fintype.card V
  set X := ∑ I ∈ indepSets G, I.card with hX
  set Q := ∑ I ∈ indepSets G, (univ \ I).card with hQ
  set D := ∑ I ∈ indepSets G, ∑ v ∈ avail G I, (nbr G I v).card with hD
  set P := ∑ I ∈ indepSets G, ∑ v ∈ avail G I, 2 ^ (nbr G I v).card with hP
  set S := ∑ I ∈ indepSets G, (avail G I).card with hS
  -- `Q + X = n N`
  have hQX : Q + X = n * N := by
    rw [hQ, hX, ← sum_add_distrib]
    have : ∀ I ∈ indepSets G, (univ \ I).card + I.card = n := by
      intro I _
      rw [card_sdiff_of_subset (subset_univ I), card_univ]
      have := card_le_univ I
      omega
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  have hSX : S = X := sum_card_avail
  have hPQ : P = Q := sum_pow_nbr hG
  -- `12 S + 26 X ≤ D + 26 a N`
  have hRKsum : 12 * S + 26 * X ≤ D + 26 * a * N := by
    have := Finset.sum_le_sum fun I (hI : I ∈ indepSets G) => rk_residual hRK hG hI
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at this
    rw [hS, hX, hD]
    calc _ = _ := rfl
      _ ≤ _ := this
      _ = _ := by ring
  -- `8 D < P + 16 S`
  have hstrict : 8 * D < P + 16 * S := by
    obtain ⟨I₀, hI₀, v₀, hv₀, hd₀⟩ := exists_low_degree hG
    have hle : ∀ I ∈ indepSets G,
        8 * ∑ v ∈ avail G I, (nbr G I v).card ≤
          ∑ v ∈ avail G I, 2 ^ (nbr G I v).card + 16 * (avail G I).card := by
      intro I _
      rw [mul_sum, card_eq_sum_ones (avail G I), mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun v _ => by simpa using eight_mul_le_pow (nbr G I v).card
    have hlt : 8 * ∑ v ∈ avail G I₀, (nbr G I₀ v).card <
          ∑ v ∈ avail G I₀, 2 ^ (nbr G I₀ v).card + 16 * (avail G I₀).card := by
      rw [mul_sum, card_eq_sum_ones (avail G I₀), mul_sum, ← sum_add_distrib]
      refine sum_lt_sum (fun v _ => by simpa using eight_mul_le_pow (nbr G I₀ v).card)
        ⟨v₀, hv₀, ?_⟩
      have := Nat.one_le_two_pow (n := (nbr G I₀ v₀).card)
      omega
    have := sum_lt_sum hle ⟨I₀, hI₀, hlt⟩
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at this
    exact this
  -- combine
  have h1 : 8 * (12 * S + 26 * X) ≤ 8 * (D + 26 * a * N) := Nat.mul_le_mul_left 8 hRKsum
  have h2 : (n + 208 * a) * N = n * N + 208 * (a * N) := by ring
  have h3 : 8 * (D + 26 * a * N) = 8 * D + 208 * (a * N) := by ring
  rw [h2]
  rw [h3] at h1
  omega

/-- **Main theorem, conditional on the Radziszowski–Kreher minimum edge theorem.**
For every nonempty finite triangle-free simple graph `G` on `n` vertices with independence number
`a`, the mean size `m` of a uniformly random independent set (the empty set included) satisfies
`289 m < n + 208 a`. -/
theorem linear_bound_of_radziszowskiKreher (hRK : RadziszowskiKreherBound.{u})
    [Nonempty V] (hG : G.CliqueFree 3) :
    289 * meanIndepSize G < (Fintype.card V : ℚ) + 208 * (G.indepNum : ℚ) := by
  have h := linear_bound_nat_of_radziszowskiKreher hRK hG
  have hN : (0 : ℚ) < ((indepSets G).card : ℚ) := by
    exact_mod_cast Finset.card_pos.2 ⟨∅, empty_mem_indepSets⟩
  unfold meanIndepSize
  rw [mul_div_assoc', div_lt_iff₀ hN]
  exact_mod_cast h

/-- **Corollary (factor four thirds at density at least `4/35`), conditional on
Radziszowski–Kreher.** If `a / n ≥ 4/35` then `a > 4 m / 3`. -/
theorem four_thirds_of_density_of_radziszowskiKreher (hRK : RadziszowskiKreherBound.{u})
    [Nonempty V] (hG : G.CliqueFree 3)
    (hdens : (4 : ℚ) / 35 ≤ (G.indepNum : ℚ) / (Fintype.card V : ℚ)) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) := by
  have h := linear_bound_of_radziszowskiKreher hRK hG
  have hn : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by norm_num) hn] at hdens
  linarith

end

end TriangleFreeIndependenceRatio

#print axioms TriangleFreeIndependenceRatio.linear_bound_of_radziszowskiKreher
#print axioms TriangleFreeIndependenceRatio.linear_bound_nat_of_radziszowskiKreher
#print axioms TriangleFreeIndependenceRatio.four_thirds_of_density_of_radziszowskiKreher
