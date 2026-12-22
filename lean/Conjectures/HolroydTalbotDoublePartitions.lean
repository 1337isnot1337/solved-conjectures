import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Conjectures.HolroydTalbotDoublePartitions.Core
import Conjectures.HolroydTalbotDoublePartitions.IndependentTrace
import Conjectures.HolroydTalbotDoublePartitions.SignedLift
import Conjectures.HolroydTalbotDoublePartitions.TraceObstruction

/-!
# Strict weighted stars in disjoint unions of complete multipartite graphs

Let a finite graph be a disjoint union of at least three complete multipartite graphs, each with
at least two nonempty parts, and let `μ` be the minimum size of a maximal independent set. If `J`
is a nonempty set of positive ranks with maximum `r`, `2r ≤ μ`, and every rank in `J` has a positive
weight, then every maximum-weight intersecting family of independent sets with ranks in `J` is a
full star. The boundary `2r = μ` is included. No external theorem is assumed: the compression,
the weighted allocation and the equality analysis are proved in the submodules.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

section Builder

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Choose largest parts. -/
theorem exists_DP (c : V → κ) (blk : κ → ι) (hc : ∀ j, ∃ v, c v = j)
    (h2 : ∀ i, ∃ j j', j ≠ j' ∧ blk j = i ∧ blk j' = i) :
    ∃ D : DP V ι κ, D.c = c ∧ D.blk = blk := by
  have h : ∀ i, ∃ j, blk j = i ∧ ∀ j', blk j' = i →
      (univ.filter fun v => c v = j').card ≤ (univ.filter fun v => c v = j).card := by
    intro i
    obtain ⟨j₀, -, -, h0, -⟩ := h2 i
    obtain ⟨j, hj, hm⟩ := exists_max_image (univ.filter fun j => blk j = i)
      (fun j => (univ.filter fun v => c v = j).card) ⟨j₀, by simpa using h0⟩
    exact ⟨j, (mem_filter.1 hj).2, fun j' hj' => hm j' (mem_filter.2 ⟨mem_univ _, hj'⟩)⟩
  choose top h3 h4 using h
  refine ⟨⟨c, blk, top, h3, fun j => h4 (blk j) j rfl, hc, fun i => ?_⟩, rfl, rfl⟩
  obtain ⟨j, j', hne, hj, hj'⟩ := h2 i
  by_cases h : j = top i
  · exact ⟨j', hj', fun h' => hne (h.trans h'.symm)⟩
  · exact ⟨j, hj, h⟩

variable (D : DP V ι κ) {G : SimpleGraph V}
  (hG : ∀ u v, G.Adj u v ↔ D.blk (D.c u) = D.blk (D.c v) ∧ D.c u ≠ D.c v)

include hG in
theorem adm_iff (A : Finset V) : G.IsIndepSet (A : Set V) ↔ D.Adm A := by
  constructor
  · intro h u hu v hv huv
    by_contra hne
    have : u ≠ v := fun h' => hne (by rw [h'])
    exact h (mem_coe.2 hu) (mem_coe.2 hv) this ((hG u v).2 ⟨huv, hne⟩)
  · intro h u hu v hv _ huv
    obtain ⟨h1, h2⟩ := (hG u v).1 huv
    exact h2 (h u hu v hv h1)

/-- The union of one chosen part from each block. -/
def transversal (g : ι → κ) : Finset V := univ.filter fun v => D.c v = g (D.blk (D.c v))

theorem mem_transversal {g : ι → κ} {v : V} :
    v ∈ transversal D g ↔ D.c v = g (D.blk (D.c v)) := by simp [transversal]

theorem card_transversal {g : ι → κ} (hg : ∀ i, D.blk (g i) = i) :
    (transversal D g).card = ∑ i, (D.part (g i)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun v => D.blk (D.c v)) (t := univ)
    (fun v _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ext v
  rw [mem_filter, mem_transversal, D.mem_part]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]
  · intro h
    have : D.blk (D.c v) = i := by rw [h, hg]
    exact ⟨by rw [this, h], this⟩

include hG in
/-- The maximal independent sets are exactly the transversal unions. -/
theorem maximal_iff (A : Finset V) :
    Maximal (fun B : Finset V => G.IsIndepSet (B : Set V)) A ↔
      ∃ g : ι → κ, (∀ i, D.blk (g i) = i) ∧ A = transversal D g := by
  have hadm : ∀ g : ι → κ, D.Adm (transversal D g) := fun g u hu v hv h => by
    rw [(mem_transversal D).1 hu, (mem_transversal D).1 hv, h]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (adm_iff D hG A).1 h1
    have h : ∀ i, ∃ j, D.blk j = i ∧ ∀ v ∈ A, D.blk (D.c v) = i → D.c v = j := by
      intro i
      by_cases h : ∃ u ∈ A, D.blk (D.c u) = i
      · obtain ⟨u, hu, hui⟩ := h
        exact ⟨D.c u, hui, fun v hv hvi => h1' v hv u hu (hvi.trans hui.symm)⟩
      · push Not at h
        exact ⟨D.top i, D.blk_top i, fun v hv hvi => absurd hvi (h v hv)⟩
    choose g g1 g2 using h
    have h3 : A ⊆ transversal D g := fun v hv => (mem_transversal D).2 (g2 _ v hv rfl)
    exact ⟨g, g1, Subset.antisymm h3 (h2 ((adm_iff D hG _).2 (hadm g)) h3)⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨(adm_iff D hG _).2 (hadm g), fun B hB h v hv => ?_⟩
    have hB' := (adm_iff D hG B).1 hB
    obtain ⟨w, hw⟩ := D.part_ne (g (D.blk (D.c v)))
    have hwb : D.blk (D.c w) = D.blk (D.c v) := by rw [hw, hg]
    have hwt : w ∈ transversal D g := (mem_transversal D).2 (by rw [hwb, hw])
    rw [mem_transversal, ← hw]
    exact hB' v hv w (h hwt) hwb.symm

include hG in
theorem wide_of_le {m : ℕ} (hm : m ≤ minMaximalIndep G) : D.Wide m := by
  intro g hg
  rw [← card_transversal D hg]
  exact hm.trans (Nat.sInf_le ⟨_, (maximal_iff D hG _).2 ⟨g, hg, rfl⟩, rfl⟩)

include hG in
theorem fullStar_eq (J : Finset ℕ) (x : V) : fullStar G J x = D.star J x := by
  ext A; rw [mem_fullStar, D.mem_star, adm_iff D hG]

include hG in
/-- The theorem for any graph presented by a double partition. -/
theorem strict_of_DP (hι : 3 ≤ Fintype.card ι) (J : Finset ℕ) (hJ : J.Nonempty)
    (hpos : ∀ k ∈ J, 0 < k) (hr : 2 * J.max' hJ ≤ minMaximalIndep G)
    (lam : ℕ → ℝ) (hlam : ∀ k ∈ J, 0 < lam k)
    (F : Finset (Finset V)) (hF : IsIntersectingIndepFamily G J F)
    (hmax : ∀ F', IsIntersectingIndepFamily G J F' → rankWeight lam F' ≤ rankWeight lam F) :
    (∃ y, F = fullStar G J y ∧ (2 ≤ J.max' hJ → ∀ j, D.blk j = D.blk (D.c y) →
      (D.part j).card ≤ (D.part (D.c y)).card)) ∧
    ∃ x, (∀ j, D.blk j = D.blk (D.c x) → (D.part j).card ≤ (D.part (D.c x)).card) ∧
      rankWeight lam (fullStar G J x) = rankWeight lam F := by
  have h := DP.strict_star (D := D) hlam (J.max'_mem hJ)
    (fun k hk => ⟨hpos k hk, J.le_max' k hk⟩) (wide_of_le D hG hr) hι (F := F)
    (fun A hA => (adm_iff D hG A).1 (hF.1 A hA).1) (fun A hA => (hF.1 A hA).2)
    (fun A hA B hB => by
      obtain ⟨y, h1, h2⟩ := not_disjoint_iff.1 (hF.2 (mem_coe.2 hA) (mem_coe.2 hB))
      exact ⟨y, h1, h2⟩)
    (fun x => by
      have := hmax _ (fullStar_isIntersecting G J x)
      rwa [fullStar_eq D hG] at this)
  simp only [fullStar_eq D hG]
  exact h

end Builder

section Sigma

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
  {P : ∀ i, κ i → Type*} [∀ i j, Fintype (P i j)]

/-- The disjoint union over `i` of the complete multipartite graphs with parts `P i j`. -/
abbrev multipartiteUnion (P : ∀ i, κ i → Type*) : SimpleGraph (Σ i, Σ j, P i j) :=
  disjointUnion fun i => SimpleGraph.completeMultipartiteGraph (P i)

theorem multipartiteUnion_adj (u v : Σ i, Σ j, P i j) :
    (multipartiteUnion P).Adj u v ↔
      u.1 = v.1 ∧ (⟨u.1, u.2.1⟩ : Σ i, κ i) ≠ ⟨v.1, v.2.1⟩ := by
  obtain ⟨i, j, a⟩ := u
  obtain ⟨i', j', b⟩ := v
  constructor
  · rintro ⟨h, h'⟩
    dsimp only at h
    subst h
    refine ⟨rfl, fun h => ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact h' h
  · rintro ⟨h, h'⟩
    dsimp only at h
    subst h
    refine ⟨rfl, fun h => h' ?_⟩
    have h2 : j = j' := h
    subst h2
    rfl

variable [DecidableEq ι] [∀ i, DecidableEq (κ i)] [∀ i j, DecidableEq (P i j)]

theorem exists_DP_sigma (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) (hP : ∀ i j, Nonempty (P i j)) :
    ∃ D : DP (Σ i, Σ j, P i j) ι (Σ i, κ i),
      D.c = (fun u => ⟨u.1, u.2.1⟩) ∧ D.blk = Sigma.fst := by
  refine exists_DP _ _ (fun ⟨i, j⟩ => ?_) fun i => ?_
  · obtain ⟨a⟩ := hP i j
    exact ⟨⟨i, j, a⟩, rfl⟩
  · obtain ⟨j, j', h⟩ := Fintype.exists_pair_of_one_lt_card (hκ i)
    exact ⟨⟨i, j⟩, ⟨i, j'⟩, fun h' => h (by simpa using h'), rfl, rfl⟩

theorem card_part_sigma {D : DP (Σ i, Σ j, P i j) ι (Σ i, κ i)}
    (hc : D.c = fun u => ⟨u.1, u.2.1⟩) (i : ι) (j : κ i) :
    (D.part ⟨i, j⟩).card = Fintype.card (P i j) := by
  rw [← card_univ]
  symm
  refine card_bij (fun a _ => (⟨i, j, a⟩ : Σ i, Σ j, P i j)) ?_ ?_ ?_
  · intro a _; rw [D.mem_part, hc]
  · intro a _ b _ h; simpa using h
  · rintro ⟨i', j', a⟩ h
    rw [D.mem_part, hc] at h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h2 := eq_of_heq h
    subst h2
    exact ⟨a, mem_univ _, rfl⟩

/-- **The invariant `μ` of a disjoint union of complete multipartite graphs** is the sum over the
components of the smallest part sizes. -/
theorem minMaximalIndep_multipartiteUnion (hκ : ∀ i, 2 ≤ Fintype.card (κ i))
    (hP : ∀ i j, Nonempty (P i j)) :
    minMaximalIndep (multipartiteUnion P) = ∑ i, ⨅ j, Fintype.card (P i j) := by
  obtain ⟨D, hc, hb⟩ := exists_DP_sigma hκ hP
  have hG : ∀ u v, (multipartiteUnion P).Adj u v ↔
      D.blk (D.c u) = D.blk (D.c v) ∧ D.c u ≠ D.c v := by
    intro u v; rw [multipartiteUnion_adj, hc, hb]
  have hne : ∀ i, Nonempty (κ i) := fun i => Fintype.card_pos_iff.1 (by have := hκ i; omega)
  have hmin : ∀ i, ∃ j, Fintype.card (P i j) = ⨅ j, Fintype.card (P i j) := fun i =>
    Nat.sInf_mem (Set.range_nonempty _)
  choose m hm using hmin
  unfold minMaximalIndep
  refine le_antisymm (Nat.sInf_le ?_) (le_csInf ?_ ?_)
  · refine ⟨_, (maximal_iff D hG _).2 ⟨fun i => ⟨i, m i⟩, fun i => by rw [hb], rfl⟩, ?_⟩
    rw [card_transversal D fun i => by rw [hb]]
    exact sum_congr rfl fun i _ => by rw [card_part_sigma hc, hm]
  · exact ⟨_, _, (maximal_iff D hG _).2 ⟨fun i => ⟨i, m i⟩, fun i => by rw [hb], rfl⟩, rfl⟩
  · rintro n ⟨A, hA, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (maximal_iff D hG _).1 hA
    rw [card_transversal D hg]
    refine sum_le_sum fun i _ => ?_
    have h1 := hg i
    rw [hb] at h1
    have h2 : ∃ j, g i = ⟨i, j⟩ := by
      generalize g i = q at h1
      obtain ⟨i', j⟩ := q
      subst h1
      exact ⟨j, rfl⟩
    obtain ⟨j, h2⟩ := h2
    rw [h2]
    rw [card_part_sigma hc]
    exact Nat.sInf_le ⟨j, rfl⟩

/-- **Strict weighted star theorem for unanchored double partitions** (Theorem 2 of
`double-partitions.md`). Consider the disjoint union of at least three complete multipartite graphs,
each with at least two nonempty finite parts. Let `J` be a nonempty finite set of positive ranks
with maximum `r` and `2r ≤ μ`, and give every rank in `J` a positive weight. Every maximum-weight
intersecting family of independent sets with ranks in `J` is a full star. If `r ≥ 2`, its centre
lies in a largest part of its component. In every case some star centred in a largest part of its
component has the maximum weight. -/
theorem strict_weighted_star (hι : 3 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i))
    (hP : ∀ i j, Nonempty (P i j)) (J : Finset ℕ) (hJ : J.Nonempty) (hpos : ∀ k ∈ J, 0 < k)
    (hr : 2 * J.max' hJ ≤ minMaximalIndep (multipartiteUnion P))
    (lam : ℕ → ℝ) (hlam : ∀ k ∈ J, 0 < lam k) (F : Finset (Finset (Σ i, Σ j, P i j)))
    (hF : IsIntersectingIndepFamily (multipartiteUnion P) J F)
    (hmax : ∀ F', IsIntersectingIndepFamily (multipartiteUnion P) J F' →
      rankWeight lam F' ≤ rankWeight lam F) :
    (∃ y, F = fullStar (multipartiteUnion P) J y ∧
      (2 ≤ J.max' hJ → ∀ j, Fintype.card (P y.1 j) ≤ Fintype.card (P y.1 y.2.1))) ∧
    ∃ x : Σ i, Σ j, P i j, (∀ j, Fintype.card (P x.1 j) ≤ Fintype.card (P x.1 x.2.1)) ∧
      rankWeight lam (fullStar (multipartiteUnion P) J x) = rankWeight lam F := by
  obtain ⟨D, hc, hb⟩ := exists_DP_sigma hκ hP
  have hG : ∀ u v, (multipartiteUnion P).Adj u v ↔
      D.blk (D.c u) = D.blk (D.c v) ∧ D.c u ≠ D.c v := by
    intro u v; rw [multipartiteUnion_adj, hc, hb]
  have conv : ∀ y : Σ i, Σ j, P i j, (∀ j, D.blk j = D.blk (D.c y) →
      (D.part j).card ≤ (D.part (D.c y)).card) →
      ∀ j, Fintype.card (P y.1 j) ≤ Fintype.card (P y.1 y.2.1) := by
    intro y h j
    have := h ⟨y.1, j⟩ (by rw [hb, hc])
    rwa [hc, card_part_sigma hc, card_part_sigma hc] at this
  obtain ⟨⟨y, h1, h2⟩, x, h3, h4⟩ := strict_of_DP D hG hι J hJ hpos hr lam hlam F hF hmax
  exact ⟨⟨y, h1, fun h => conv y (h2 h)⟩, x, conv x h3, h4⟩

/-- **Uniform case.** For `1 ≤ r` and `2r ≤ μ`, every maximum intersecting family of independent
`r`-sets is a full star, including at `2r = μ`. -/
theorem strict_star_uniform (hι : 3 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i))
    (hP : ∀ i j, Nonempty (P i j)) (r : ℕ) (hr0 : 1 ≤ r)
    (hr : 2 * r ≤ ∑ i, ⨅ j, Fintype.card (P i j)) (F : Finset (Finset (Σ i, Σ j, P i j)))
    (hF : IsIntersectingIndepFamily (multipartiteUnion P) {r} F)
    (hmax : ∀ F', IsIntersectingIndepFamily (multipartiteUnion P) {r} F' → F'.card ≤ F.card) :
    ∃ y, F = fullStar (multipartiteUnion P) {r} y := by
  obtain ⟨⟨y, h, -⟩, -⟩ := strict_weighted_star hι hκ hP {r} (singleton_nonempty r)
    (fun k hk => by rw [mem_singleton.1 hk]; exact hr0) (by rw [minMaximalIndep_multipartiteUnion hκ hP]; simpa using hr)
    (fun _ => 1) (by simp) F hF (fun F' hF' => by
      unfold rankWeight; simpa using hmax F' hF')
  exact ⟨y, h⟩

end Sigma

section Intrinsic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The part of `v`: vertices of its component not adjacent to it. -/
noncomputable def partOf (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact univ.filter fun w => G.Reachable w v ∧ ¬ G.Adj w v

/-- **Intrinsic form.** Let `G` be a finite graph with at least three connected components, all of
them complete multipartite and none a single vertex. If `J` is a nonempty set of positive ranks with
maximum `r` and `2r ≤ μ(G)`, then for positive rank weights every maximum-weight intersecting family
of independent sets with ranks in `J` is a full star. -/
theorem strict_weighted_star_components (G : SimpleGraph V)
    (hmp : ∀ C : G.ConnectedComponent, (G.induce C.supp).IsCompleteMultipartite)
    (hedge : ∀ v, ∃ w, G.Adj v w) (h3 : 3 ≤ Nat.card G.ConnectedComponent)
    (J : Finset ℕ) (hJ : J.Nonempty) (hpos : ∀ k ∈ J, 0 < k)
    (hr : 2 * J.max' hJ ≤ minMaximalIndep G) (lam : ℕ → ℝ) (hlam : ∀ k ∈ J, 0 < lam k)
    (F : Finset (Finset V)) (hF : IsIntersectingIndepFamily G J F)
    (hmax : ∀ F', IsIntersectingIndepFamily G J F' → rankWeight lam F' ≤ rankWeight lam F) :
    (∃ y, F = fullStar G J y ∧ (2 ≤ J.max' hJ → ∀ w, G.Reachable w y →
      (partOf G w).card ≤ (partOf G y).card)) ∧
    ∃ x, (∀ w, G.Reachable w x → (partOf G w).card ≤ (partOf G x).card) ∧
      rankWeight lam (fullStar G J x) = rankWeight lam F := by
  classical
  have htr : ∀ u v w, G.Reachable u v → G.Reachable v w → ¬ G.Adj u v → ¬ G.Adj v w →
      ¬ G.Adj u w := by
    intro u v w h1 h2 h3 h4
    let C := G.connectedComponentMk v
    have hu : u ∈ C.supp := SimpleGraph.ConnectedComponent.sound h1
    have hv : v ∈ C.supp := rfl
    have hw : w ∈ C.supp := SimpleGraph.ConnectedComponent.sound h2.symm
    exact (hmp C).trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ h3 h4
  let S : Setoid V :=
    { r := fun u v => G.Reachable u v ∧ ¬ G.Adj u v
      iseqv := ⟨fun u => ⟨SimpleGraph.Reachable.refl u, G.irrefl⟩,
        fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩,
        fun h h' => ⟨h.1.trans h'.1, htr _ _ _ h.1 h'.1 h.2 h'.2⟩⟩ }
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (Quotient S) := Fintype.ofFinite _
  let c : V → Quotient S := Quotient.mk S
  let blk : Quotient S → G.ConnectedComponent :=
    Quotient.lift G.connectedComponentMk fun u v h => SimpleGraph.ConnectedComponent.sound h.1
  obtain ⟨D, hc, hb⟩ := exists_DP c blk (fun j => Quotient.exists_rep j) (fun C => by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      obtain ⟨w, hw⟩ := hedge v
      exact ⟨c v, c w, fun h => (Quotient.exact h).2 hw, rfl,
        SimpleGraph.ConnectedComponent.sound hw.symm.reachable⟩)
  have hcb : ∀ v, D.blk (D.c v) = G.connectedComponentMk v := fun v => by rw [hc, hb]; rfl
  have hreach : ∀ u v, D.blk (D.c u) = D.blk (D.c v) ↔ G.Reachable u v := fun u v => by
    rw [hcb, hcb]; exact SimpleGraph.ConnectedComponent.eq
  have hceq : ∀ u v, D.c u = D.c v ↔ G.Reachable u v ∧ ¬ G.Adj u v := fun u v => by
    rw [hc]; exact Quotient.eq
  have hG : ∀ u v, G.Adj u v ↔ D.blk (D.c u) = D.blk (D.c v) ∧ D.c u ≠ D.c v := by
    intro u v
    rw [hreach, Ne, hceq]
    constructor
    · intro h; exact ⟨h.reachable, fun h' => h'.2 h⟩
    · rintro ⟨h1, h2⟩; by_contra h; exact h2 ⟨h1, h⟩
  have hpart : ∀ v, partOf G v = D.part (D.c v) := by
    intro v; ext w
    rw [D.mem_part, hceq]; simp [partOf]
  have conv : ∀ y, (∀ j, D.blk j = D.blk (D.c y) → (D.part j).card ≤ (D.part (D.c y)).card) →
      ∀ w, G.Reachable w y → (partOf G w).card ≤ (partOf G y).card := by
    intro y h w hw
    rw [hpart, hpart]
    exact h _ ((hreach w y).2 hw)
  obtain ⟨⟨y, h1, h2⟩, x, h3, h4⟩ := strict_of_DP D hG
    (by rwa [Nat.card_eq_fintype_card] at h3) J hJ hpos hr lam hlam F hF hmax
  exact ⟨⟨y, h1, fun h => conv y (h2 h)⟩, x, conv x h3, h4⟩

end Intrinsic

end HolroydTalbotDoublePartitions

