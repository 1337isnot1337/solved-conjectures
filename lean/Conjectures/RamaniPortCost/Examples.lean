import Conjectures.RamaniPortCost.FourRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Examples: degree weights, regular graphs, stars, cycles, `K₄`, and the two port graphs
-/

namespace RamaniPortCost

open Finset

variable {V : Type*} [Fintype V]

/-! ### Degree weights and regular graphs -/

open Classical in
/-- Counting edges leaving a set. -/
theorem sum_degree_le (J : SimpleGraph V) (S : Finset V) :
    ∑ i ∈ S, J.degree i ≤ ∑ j ∈ nbr J (nonisolates J) S, J.degree j := by
  have h1 : ∀ i, J.degree i = ∑ j, if J.Adj i j then 1 else 0 := by
    intro i
    rw [sum_boole, ← J.card_neighborFinset_eq_degree]
    simp only [Nat.cast_id]
    congr 1; ext j; simp
  calc ∑ i ∈ S, J.degree i = ∑ j, ∑ i ∈ S, if J.Adj i j then 1 else 0 := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => h1 i
    _ = ∑ j ∈ nbr J (nonisolates J) S, ∑ i ∈ S, if J.Adj i j then 1 else 0 := by
        symm
        refine sum_subset (subset_univ _) fun j _ hj => sum_eq_zero fun i hi => ?_
        refine ite_eq_right fun hij => hj (mem_nbr.2 ⟨mem_nonisolates.2 ⟨i, hij.symm⟩, i, hi, hij⟩)
    _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        rw [h1 j]
        refine (sum_le_sum_of_subset (subset_univ S)).trans (sum_le_sum fun i _ => ?_)
        simp only [J.adj_comm]; exact le_rfl

open Classical in
/-- Weighting each nonisolated vertex by its degree gives the neighborhood condition. -/
theorem condition_of_degree (J : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ i ∈ nonisolates J, w i = J.degree i) : NeighborhoodCondition J w := by
  intro S hS _
  have e1 : wt w S = ((∑ i ∈ S, J.degree i : ℕ) : ℝ) := by
    push_cast; exact sum_congr rfl fun i hi => hw i (hS hi)
  have e2 : wt w (nbr J (nonisolates J) S) =
      ((∑ i ∈ nbr J (nonisolates J) S, J.degree i : ℕ) : ℝ) := by
    push_cast; exact sum_congr rfl fun i hi => hw i (nbr_subset _ _ _ hi)
  rw [e1, e2]
  exact_mod_cast sum_degree_le J S

open Classical in
/-- Unit costs satisfy the neighborhood condition when all nonisolated vertices have the same
degree, in particular for every regular graph. -/
theorem condition_of_regular (J : SimpleGraph V) {d : ℕ}
    (hd : ∀ i ∈ nonisolates J, J.degree i = d) : NeighborhoodCondition J fun _ => 1 := by
  intro S hS _
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp only [wt, sum_const, nsmul_eq_mul, mul_one, card_empty, Nat.cast_zero, Nat.cast_nonneg]
  have hd0 : 0 < d := by
    rw [← hd i (hS hi), J.degree_pos_iff_exists_adj]
    exact mem_nonisolates.1 (hS hi)
  have h := sum_degree_le J S
  rw [sum_congr rfl fun i hi => hd i (hS hi),
    sum_congr rfl fun i hi => hd i (nbr_subset _ _ _ hi), sum_const, sum_const, smul_eq_mul,
    smul_eq_mul] at h
  simp only [wt, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.le_of_mul_le_mul_right h hd0

omit [Fintype V] in
theorem wt_one (S : Finset V) : wt (fun _ => (1 : ℝ)) S = S.card := by simp [wt]

/-- The product bound is `w(V) √N + O(1)` for a graph without isolated vertices satisfying the
neighborhood condition. -/
theorem asymptotic_of_condition {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (h : NeighborhoodCondition J w) :
    ∃ K, ∀ N, 1 ≤ N →
      |productCost J w N - (wt w (isolates J) + wt w (nonisolates J) * √N)| ≤ K := by
  obtain ⟨K, hK⟩ := productCost_asymptotic J hw (.stop h)
  exact ⟨K, fun N hN => by simpa [leadCoeff] using hK N hN⟩

/-! ### Cycles -/

/-- A cycle of length `m` has leading coefficient `m`, for its port cost at every order. -/
theorem cycle_portCost {m : ℕ} (hm : 3 ≤ m) :
    ∃ K, ∀ N, 1 ≤ N →
      |portCost (SimpleGraph.cycleGraph m) (fun _ => 1) N - m * √N| ≤ K := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hdeg : ∀ i, (SimpleGraph.cycleGraph (n + 3)).degree i = 2 := fun i => by
    convert SimpleGraph.cycleGraph_degree_three_le (v := i)
  have hnon : nonisolates (SimpleGraph.cycleGraph (n + 3)) = univ := by
    ext i
    simp only [mem_univ, iff_true, mem_nonisolates]
    rw [← SimpleGraph.degree_pos_iff_exists_adj, hdeg]; norm_num
  have hiso : isolates (SimpleGraph.cycleGraph (n + 3)) = ∅ := by
    ext i
    simp only [mem_isolates, notMem_empty, iff_false, not_forall, not_not]
    exact mem_nonisolates.1 (hnon ▸ mem_univ i)
  have hc := condition_of_regular (SimpleGraph.cycleGraph (n + 3)) (d := 2)
    fun i _ => by convert hdeg i
  obtain ⟨K, hK⟩ := asymptotic_of_condition (fun _ => one_pos) hc
  have hcol : (SimpleGraph.cycleGraph (n + 3)).Colorable 3 := by
    rcases Nat.even_or_odd (n + 3) with h | h
    · exact (SimpleGraph.cycleGraph.bicoloring_of_even _ h).colorable.mono (by simp)
    · exact ⟨SimpleGraph.cycleGraph.tricoloring _ (by omega)⟩
  refine ⟨K, fun N hN => ?_⟩
  have := hK N hN
  rw [hiso, hnon, wt_one, wt_one] at this
  rw [(all_orders_iff (fun _ => one_pos) hc).2 hcol N hN]
  simpa using this

/-! ### Stars -/

/-- The star with center `none` and leaves `some i`. -/
def star (d : ℕ) : SimpleGraph (Option (Fin d)) where
  Adj i j := (i = none ∧ j ≠ none) ∨ (i ≠ none ∧ j = none)
  symm := ⟨fun _ _ h => h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) fun h => h.1 h.2⟩

/-- A star with `d ≥ 1` leaves has port cost `min_k (d k + ⌈N / k⌉)`, for every `N ≥ 1`. -/
theorem star_portCost {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    portCost (star d) (fun _ => 1) N = starMin N d 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply le_antisymm
  · obtain ⟨k, hk, h⟩ := (starMin_isLeast hN d 1).1
    rw [← h]
    have hl : 1 ≤ cdiv N k := by
      by_contra h0
      have := le_mul_ceilDiv (N := N) hk.1
      rw [show cdiv N k = 0 by omega] at this
      omega
    refine (portCost_isLeast _ (fun _ => one_pos) N).2 ⟨fun i => i.elim (cdiv N k) fun _ => k,
      ⟨fun i => match i with
        | none => residueCol N _ hl
        | some _ => intervalCol N k hk.1, ?_⟩, ?_⟩
    · have key := interval_residue_injective hk.1 hl (le_mul_ceilDiv hk.1)
      rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij.ne
      · exact fun r s h => key (Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1)
      · exact key
      · exact absurd hij (by simp [star])
    · simp [cost, Fintype.sum_option]; ring
  · obtain ⟨a, ha, h⟩ := (portCost_isLeast (star d) (w := fun _ => 1) (fun _ => one_pos) N).1
    have hf := Realizable.productFeasible hN ha
    rw [← h]
    have h1 : ∀ i : Fin d, starMin N d 1 ≤ d * (a (some i) : ℝ) + 1 * (a none : ℝ) := fun i =>
      starMin_le hN hd'.le zero_le_one (hf.1 _) (hf.2 (some i) none (.inr ⟨by simp, rfl⟩))
    have h2 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib,
      ← mul_sum, one_mul] at h2
    simp only [cost, Fintype.sum_option, one_mul]
    refine le_of_mul_le_mul_left ?_ hd'
    linarith

/-- The star has leading coefficient `2 √d`. -/
theorem star_asymptotic {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    |portCost (star d) (fun _ => 1) N - 2 * √d * √N| ≤ d + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [star_portCost hd hN]
  have h1 := le_starMin hN hd'.le zero_le_one
  have h2 := starMin_le_sqrt hN hd' one_pos
  rw [mul_one] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-! ### The complete graph on four vertices at four rows -/

/-- `K₄` with unit costs and four rows has product bound 8 and port cost 10. -/
theorem complete_four : productCost (⊤ : SimpleGraph (Fin 4)) (fun _ => 1) 4 = 8 ∧
    portCost (⊤ : SimpleGraph (Fin 4)) (fun _ => 1) 4 = 10 := by
  classical
  have hnon : nonisolates (⊤ : SimpleGraph (Fin 4)) = univ := by
    ext i
    simp only [mem_univ, iff_true, mem_nonisolates, SimpleGraph.top_adj]
    exact exists_ne i |>.imp fun _ h => h.symm
  have hiso : isolates (⊤ : SimpleGraph (Fin 4)) = ∅ := by
    ext i
    simp only [mem_isolates, notMem_empty, iff_false, not_forall, not_not]
    exact mem_nonisolates.1 (hnon ▸ mem_univ i)
  have hc := condition_of_regular (⊤ : SimpleGraph (Fin 4)) (d := 3)
    fun i _ => by
      convert SimpleGraph.complete_graph_degree i
      simp
  constructor
  · rw [productCost_eq_of_condition (fun _ => one_pos) hc (by norm_num), sideCeil_four,
      roundGain_four, hnon, hiso, wt_one, wt_one]
    norm_num
  apply le_antisymm
  · refine (portCost_isLeast _ (fun _ => one_pos) 4).2 ⟨![2, 2, 2, 4], ⟨fun i r => ⟨(![![0, 0, 1, 1], ![0, 1, 0, 1],
      ![0, 1, 1, 0], ![0, 1, 2, 3]] : Fin 4 → Fin 4 → ℕ) i r, ?_⟩, ?_⟩, ?_⟩
    · revert i r; decide
    · intro i j hij r s h
      have hij := hij.ne
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      revert i j r s; decide
    · simp [cost, Fin.sum_univ_four]; norm_num
  · obtain ⟨a, ha, h⟩ := (portCost_isLeast (⊤ : SimpleGraph (Fin 4)) (w := fun _ => 1)
      (fun _ => one_pos) 4).1
    rw [← h]
    have hf := Realizable.productFeasible (by norm_num) ha
    suffices h10 : 10 ≤ a 0 + a 1 + a 2 + a 3 by
      simp only [cost, Fin.sum_univ_four, one_mul]
      exact_mod_cast h10
    have p : ∀ i j, i ≠ j → 4 ≤ a i * a j := fun i j hij => hf.2 i j hij
    -- a symbol set of size one forces the others to have size four
    have one : ∀ i j, i ≠ j → a i = 1 → 4 ≤ a j := fun i j hij h1 => by
      have := p i j hij; rw [h1] at this; omega
    have pos := hf.1
    -- three binary columns force a column of size four
    have three : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l →
        a i = 2 → a j = 2 → a k = 2 → 4 ≤ a l := by
      intro i j k l hij hik hjk hil hjl hkl hi hj hk
      obtain ⟨ψ, hψ⟩ := ha
      have sep : ∀ u v, u ≠ v → ∀ r s, (ψ u r : ℕ) = ψ u s → (ψ v r : ℕ) = ψ v s → r = s :=
        fun u v huv r s h1 h2 => hψ u v huv (Prod.ext (Fin.ext h1) (Fin.ext h2))
      have bd : ∀ u, a u = 2 → ∀ r, (ψ u r : ℕ) < 2 := fun u hu r => hu ▸ (ψ u r).2
      have inj : Function.Injective (ψ l) := by
        intro r s hrs
        by_contra hne
        have h0 : (ψ l r : ℕ) = ψ l s := congrArg Fin.val hrs
        have n1 : (ψ i r : ℕ) ≠ ψ i s := fun e => hne (sep i l hil r s e h0)
        have n2 : (ψ j r : ℕ) ≠ ψ j s := fun e => hne (sep j l hjl r s e h0)
        have n3 : (ψ k r : ℕ) ≠ ψ k s := fun e => hne (sep k l hkl r s e h0)
        have third : ∀ r s : Fin 4, ∃ u, u ≠ r ∧ u ≠ s := by decide
        obtain ⟨u, hur, hus⟩ := third r s
        have bin : ∀ v, a v = 2 → (ψ v r : ℕ) ≠ ψ v s →
            (ψ v u : ℕ) = ψ v r ∨ (ψ v u : ℕ) = ψ v s := fun v hv h => by
          have c1 := bd v hv r; have c2 := bd v hv s; have c3 := bd v hv u
          omega
        have pair : ∀ v v', v ≠ v' → ¬((ψ v u : ℕ) = ψ v r ∧ (ψ v' u : ℕ) = ψ v' r) ∧
            ¬((ψ v u : ℕ) = ψ v s ∧ (ψ v' u : ℕ) = ψ v' s) := fun v v' h =>
          ⟨fun e => hur (sep v v' h _ _ e.1 e.2), fun e => hus (sep v v' h _ _ e.1 e.2)⟩
        have p1 := pair i j hij; have p2 := pair i k hik; have p3 := pair j k hjk
        rcases bin i hi n1 with x | x <;> rcases bin j hj n2 with y | y
        · exact p1.1 ⟨x, y⟩
        · rcases bin k hk n3 with z | z
          · exact p2.1 ⟨x, z⟩
          · exact p3.2 ⟨y, z⟩
        · rcases bin k hk n3 with z | z
          · exact p3.1 ⟨y, z⟩
          · exact p2.2 ⟨x, z⟩
        · exact p1.2 ⟨x, y⟩
      simpa using Fintype.card_le_of_injective _ inj
    have o01 := one 0 1 (by decide); have o02 := one 0 2 (by decide); have o03 := one 0 3 (by decide)
    have o10 := one 1 0 (by decide); have o12 := one 1 2 (by decide); have o13 := one 1 3 (by decide)
    have o20 := one 2 0 (by decide); have o21 := one 2 1 (by decide); have o23 := one 2 3 (by decide)
    have o30 := one 3 0 (by decide); have o31 := one 3 1 (by decide); have o32 := one 3 2 (by decide)
    have t3 := three 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have t2 := three 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have t1 := three 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have t0 := three 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have q0 := pos 0; have q1 := pos 1; have q2 := pos 2; have q3 := pos 3
    omega

/-! ### The port graph of the pencil construction -/

section Pencil

variable {J : SimpleGraph V} {o : V} {m q : ℕ} {f : V → Fin m}

/-- An isolated center together with a complete `m`-partite graph with `q` vertices per part. -/
structure IsPencilGraph (J : SimpleGraph V) (o : V) (m q : ℕ) (f : V → Fin m) : Prop where
  adj : ∀ u v, J.Adj u v ↔ u ≠ o ∧ v ≠ o ∧ f u ≠ f v
  card : ∀ k, Nat.card {v // v ≠ o ∧ f v = k} = q

open Classical in
theorem IsPencilGraph.card_part (h : IsPencilGraph J o m q f) (k : Fin m) :
    (univ.filter fun v => v ≠ o ∧ f v = k).card = q := by
  rw [← h.card k, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem IsPencilGraph.exists_mem (h : IsPencilGraph J o m q f) (hq : 1 ≤ q) (k : Fin m) :
    ∃ v, v ≠ o ∧ f v = k := by
  classical
  obtain ⟨v, hv⟩ := card_pos.1 (h.card_part k ▸ hq)
  exact ⟨v, (mem_filter.1 hv).2⟩

theorem IsPencilGraph.nonisolates [DecidableEq V] (h : IsPencilGraph J o m q f) (hq : 1 ≤ q)
    (hm : 2 ≤ m) : nonisolates J = univ.erase o := by
  ext v
  rw [mem_nonisolates, mem_erase]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨((h.adj v u).1 hu).1, mem_univ _⟩
  · rintro ⟨hv, -⟩
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
    obtain ⟨k, hk⟩ := exists_ne (f v)
    obtain ⟨u, hu, rfl⟩ := h.exists_mem hq k
    exact ⟨u, (h.adj v u).2 ⟨hv, hu, hk.symm⟩⟩

open Classical in
theorem IsPencilGraph.card_erase (h : IsPencilGraph J o m q f) :
    (univ.erase o).card = m * q := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp)]
  rw [sum_congr rfl fun k _ => show ((univ.erase o).filter fun v => f v = k).card = q by
    rw [← h.card_part k]; congr 1; ext v; simp]
  simp

theorem IsPencilGraph.isolates (h : IsPencilGraph J o m q f) (hq : 1 ≤ q) (hm : 2 ≤ m) :
    isolates J = {o} := by
  classical
  ext v
  have := mem_nonisolates (J := J) (i := v)
  rw [h.nonisolates hq hm, mem_erase] at this
  rw [mem_isolates, mem_singleton, ← not_exists, ← this]
  simp

theorem IsPencilGraph.condition (h : IsPencilGraph J o m q f) (hq : 1 ≤ q) (hm : 2 ≤ m) :
    NeighborhoodCondition J fun _ => 1 := by
  classical
  refine condition_of_regular J (d := m * q - q) fun v hv => ?_
  rw [h.nonisolates hq hm, mem_erase] at hv
  rw [← h.card_erase, ← h.card_part (f v), ← J.card_neighborFinset_eq_degree,
    ← card_sdiff_of_subset (fun u hu => by simpa using (mem_filter.1 hu).2.1)]
  congr 1
  ext u
  rw [SimpleGraph.mem_neighborFinset, h.adj]
  simp only [mem_sdiff, mem_erase, mem_univ, and_true, mem_filter, true_and]
  constructor
  · rintro ⟨-, h2, h3⟩
    exact ⟨h2, fun h4 => h3 h4.2.symm⟩
  · rintro ⟨h2, h3⟩
    exact ⟨hv.1, h2, fun h4 => h3 ⟨h2, h4.symm⟩⟩

theorem IsPencilGraph.indepWeight (h : IsPencilGraph J o m q f) (hq : 1 ≤ q) (hm : 2 ≤ m) :
    indepWeight J (fun _ => 1) (RamaniPortCost.nonisolates J) = q := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, ind, hw⟩ := exists_indepWeight J (fun _ => (1 : ℝ)) (RamaniPortCost.nonisolates J)
    rw [← hw, wt_one]
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    rw [← h.card_part (f v)]
    norm_cast
    rw [h.nonisolates hq hm] at hS
    refine card_le_card fun u hu => ?_
    have hu' := (mem_erase.1 (hS hu)).1
    have hv' := (mem_erase.1 (hS hv)).1
    refine mem_filter.2 ⟨mem_univ _, hu', ?_⟩
    by_contra hne
    exact isIndepSet_iff.1 ind u hu v hv ((h.adj u v).2 ⟨hu', hv', hne⟩)
  · have hk : Fin m := ⟨0, by omega⟩
    rw [← h.card_part hk, ← wt_one]
    refine wt_le_indepWeight (fun v hv => ?_) ?_
    · rw [h.nonisolates hq hm]
      exact mem_erase.2 ⟨(mem_filter.1 hv).2.1, mem_univ _⟩
    · rw [isIndepSet_iff]
      intro u hu v hv huv
      exact ((h.adj u v).1 huv).2.2 ((mem_filter.1 hu).2.2.trans (mem_filter.1 hv).2.2.symm)

/-- The product bound of the pencil port graph is `1 + q m t - q ε_N`. -/
theorem IsPencilGraph.productCost (h : IsPencilGraph J o m q f) (hq : 1 ≤ q) (hm : 2 ≤ m) {N : ℕ}
    (hN : 1 ≤ N) :
    productCost J (fun _ => 1) N = 1 + q * m * sideCeil N - q * roundGain N := by
  classical
  rw [productCost_eq_of_condition (fun _ => one_pos) (h.condition hq hm) hN,
    h.indepWeight hq hm, h.isolates hq hm, h.nonisolates hq hm, wt_one, wt_one, h.card_erase]
  simp only [card_singleton]
  push_cast
  ring

/-- The pencil port graph is 3-colorable exactly when it has at most three parts. -/
theorem IsPencilGraph.colorable_iff (h : IsPencilGraph J o m q f) (hq : 1 ≤ q) :
    J.Colorable 3 ↔ m ≤ 3 := by
  constructor
  · rintro ⟨c⟩
    choose g hg using h.exists_mem hq
    have : Function.Injective fun k => c (g k) := by
      intro k l hkl
      by_contra hne
      refine c.valid ((h.adj (g k) (g l)).2 ⟨(hg k).1, (hg l).1, ?_⟩) hkl
      rwa [(hg k).2, (hg l).2]
    simpa using Fintype.card_le_of_injective _ this
  · intro hm
    refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE hm (f v)) ?_⟩
    intro u v huv e
    exact ((h.adj u v).1 huv).2.2 (Fin.castLE_injective hm e)

/-- The pencil cost formula holds at every order exactly when there are at most three parts. -/
theorem IsPencilGraph.all_orders_iff (h : IsPencilGraph J o m q f) (hq : 1 ≤ q) (hm : 2 ≤ m) :
    (∀ N, 1 ≤ N → portCost J (fun _ => 1) N = 1 + q * m * sideCeil N - q * roundGain N) ↔
      m ≤ 3 := by
  rw [← h.colorable_iff hq, ← RamaniPortCost.all_orders_iff (fun _ => one_pos) (h.condition hq hm)]
  exact forall₂_congr fun N hN => by rw [h.productCost hq hm hN]

end Pencil

/-! ### The port graph of the order-eight construction -/

section OrderEight

/-- The vertices of `J` correspond to the pairs from nine objects, adjacent when disjoint. -/
structure IsDisjointPairGraph (J : SimpleGraph V) (e : V ≃ {s : Finset (Fin 9) // s.card = 2}) :
    Prop where
  adj : ∀ u v, J.Adj u v ↔ Disjoint (e u).1 (e v).1

variable {J : SimpleGraph V} {e : V ≃ {s : Finset (Fin 9) // s.card = 2}}

theorem IsDisjointPairGraph.degree [DecidableRel J.Adj] (h : IsDisjointPairGraph J e) (v : V) :
    J.degree v = 21 := by
  classical
  rw [← J.card_neighborFinset_eq_degree]
  have h1 : (J.neighborFinset v).card = (powersetCard 2 ((e v).1)ᶜ).card := by
    refine card_bij (fun u _ => (e u).1) (fun u hu => ?_) (fun u _ u' _ h => ?_) fun s hs => ?_
    · rw [SimpleGraph.mem_neighborFinset, h.adj] at hu
      rw [mem_powersetCard]
      exact ⟨fun x hx => mem_compl.2 fun hx' => Finset.disjoint_left.1 hu hx' hx, (e u).2⟩
    · exact e.injective (Subtype.ext h)
    · rw [mem_powersetCard] at hs
      refine ⟨e.symm ⟨s, hs.2⟩, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset, h.adj, Equiv.apply_symm_apply, Finset.disjoint_left]
      exact fun x hx hx' => mem_compl.1 (hs.1 hx') hx
  rw [h1, card_powersetCard, card_compl, (e v).2, Fintype.card_fin]
  rfl

theorem IsDisjointPairGraph.nonisolates (h : IsDisjointPairGraph J e) :
    nonisolates J = univ := by
  classical
  ext v
  rw [mem_nonisolates, ← SimpleGraph.degree_pos_iff_exists_adj, h.degree]
  simp

theorem IsDisjointPairGraph.isolates (h : IsDisjointPairGraph J e) : isolates J = ∅ := by
  ext v
  have : v ∈ RamaniPortCost.nonisolates J := h.nonisolates ▸ mem_univ v
  obtain ⟨u, hu⟩ := mem_nonisolates.1 this
  simp only [mem_isolates, notMem_empty, iff_false]
  exact fun h => h u hu

theorem IsDisjointPairGraph.condition (h : IsDisjointPairGraph J e) :
    NeighborhoodCondition J fun _ => 1 := by
  classical
  exact condition_of_regular J (d := 21) fun v _ => h.degree v

/-- The independence number is eight, by the Erdős–Ko–Rado theorem. -/
theorem IsDisjointPairGraph.indepWeight (h : IsDisjointPairGraph J e) :
    indepWeight J (fun _ => 1) univ = 8 := by
  classical
  have hinj : Function.Injective fun v => (e v).1 := fun u v h => e.injective (Subtype.ext h)
  apply le_antisymm
  · obtain ⟨S, -, ind, hw⟩ := exists_indepWeight J (fun _ => (1 : ℝ)) univ
    rw [← hw, wt_one, ← card_image_of_injective S hinj]
    have := erdos_ko_rado (n := 9) (r := 2) (𝒜 := S.image fun v => (e v).1) (by
      intro s hs t ht hst
      obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hs)
      obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 ht)
      exact isIndepSet_iff.1 ind u hu v hv ((h.adj u v).2 hst)) (by
      intro s hs
      obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hs)
      exact (e u).2) (by norm_num)
    have h8 : (9 - 1).choose (2 - 1) = 8 := rfl
    rw [h8] at this
    exact_mod_cast this
  · have h8 : (univ.filter fun v => (0 : Fin 9) ∈ (e v).1).card = 8 := by
      have h1 : (univ.filter fun v => (0 : Fin 9) ∈ (e v).1).card =
          ((powersetCard 2 (univ : Finset (Fin 9))).filter fun s => 0 ∈ s).card := by
        refine card_bij (fun u _ => (e u).1) (fun u hu => ?_) (fun u _ u' _ h => hinj h)
          fun s hs => ?_
        · exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (e u).2⟩, (mem_filter.1 hu).2⟩
        · obtain ⟨h1, h2⟩ := mem_filter.1 hs
          exact ⟨e.symm ⟨s, (mem_powersetCard.1 h1).2⟩, by simpa using h2, by simp⟩
      rw [h1]; decide +kernel
    have h9 : (8 : ℝ) = wt (fun _ => 1) (univ.filter fun v => (0 : Fin 9) ∈ (e v).1) := by
      rw [wt_one, h8]; norm_num
    rw [h9]
    refine wt_le_indepWeight (subset_univ _) ?_
    rw [isIndepSet_iff]
    intro u hu v hv huv
    exact Finset.disjoint_left.1 ((h.adj u v).1 huv) (mem_filter.1 hu).2 (mem_filter.1 hv).2

/-- The product bound of the order-eight port graph is `36 t - 8 ε_N`. -/
theorem IsDisjointPairGraph.productCost (h : IsDisjointPairGraph J e) {N : ℕ} (hN : 1 ≤ N) :
    productCost J (fun _ => 1) N = 36 * sideCeil N - 8 * roundGain N := by
  classical
  have h36 : Fintype.card V = 36 := by
    rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]; rfl
  rw [productCost_eq_of_condition (fun _ => one_pos) h.condition hN, h.nonisolates, h.isolates,
    h.indepWeight, wt_one, wt_one, card_univ, h36]
  push_cast [card_empty]
  ring

/-- The order-eight port graph is not 3-colorable, so its product formula fails at four rows. -/
theorem IsDisjointPairGraph.four_rows (h : IsDisjointPairGraph J e) :
    portCost J (fun _ => 1) 4 ≠ 36 * sideCeil 4 - 8 * roundGain 4 := by
  rw [← h.productCost (by norm_num), Ne, four_rows_iff (fun _ => one_pos) h.condition]
  rintro ⟨c⟩
  let g : Fin 4 → {s : Finset (Fin 9) // s.card = 2} :=
    ![⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{4, 5}, by decide⟩, ⟨{6, 7}, by decide⟩]
  have hg : ∀ i j, i ≠ j → Disjoint (g i).1 (g j).1 := by decide
  have : Function.Injective fun i => c (e.symm (g i)) := by
    intro i j hij
    by_contra hne
    exact c.valid ((h.adj _ _).2 (by simpa using hg i j hne)) hij
  simpa using Fintype.card_le_of_injective _ this

end OrderEight

end RamaniPortCost
