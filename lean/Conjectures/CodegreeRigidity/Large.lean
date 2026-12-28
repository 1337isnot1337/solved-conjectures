import Conjectures.CodegreeRigidity.Extension
import Conjectures.CodegreeRigidity.Order
import Mathlib.Data.Set.Card

/-!
# Large graphs: Theorem 1 and Villányi's rank bound

A graph is closed if every non-adjacent pair increases the rank of its rigidity matrix at a generic
configuration.  This file proves the rank bound `villanyi` (Theorem 4 of the written proof) and
that a graph on `n ≥ d ^ 3` vertices with all codegrees at least `d` is `d`-rigid.
-/

set_option linter.unusedSectionVars false

open Finset Module Submodule Matrix

namespace CodegreeRigidity

variable {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbourhood as a finite set. -/
noncomputable def nbh (G : SimpleGraph V) (v : V) : Finset V :=
  open Classical in Finset.univ.filter fun u => G.Adj v u

@[simp] theorem mem_nbh {G : SimpleGraph V} {v u : V} : u ∈ nbh G v ↔ G.Adj v u := by
  simp [nbh]

theorem notMem_nbh (G : SimpleGraph V) (v : V) : v ∉ nbh G v := by simp

/-- Every two different vertices have at least `k` common neighbours. -/
def MinCodegree (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ u v, u ≠ v → k ≤ (G.commonNeighbors u v).ncard

theorem ncard_commonNeighbors (G : SimpleGraph V) (u v : V) :
    (G.commonNeighbors u v).ncard = (nbh G u ∩ nbh G v).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [SimpleGraph.mem_commonNeighbors]

theorem MinCodegree.mono {G H : SimpleGraph V} {k : ℕ} (h : MinCodegree G k) (hGH : G ≤ H) :
    MinCodegree H k := fun u v huv => (h u v huv).trans
  (Set.ncard_le_ncard (fun _ hw => ⟨hGH hw.1, hGH hw.2⟩) (Set.toFinite _))

/-- Step 1: every degree is larger than the minimum codegree. -/
theorem MinCodegree.degree {G : SimpleGraph V} {k : ℕ} (hc : MinCodegree G k) (hk : 1 ≤ k)
    {u w : V} (huw : u ≠ w) (v : V) : k + 1 ≤ (nbh G v).card := by
  obtain ⟨y, hy⟩ : ∃ y, v ≠ y := by
    by_cases h : v = u
    · exact ⟨w, fun h' => huw (h ▸ h')⟩
    · exact ⟨u, h⟩
  have h1 := hc v y hy
  rw [ncard_commonNeighbors] at h1
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (hk.trans h1)
  have ha := mem_nbh.1 (Finset.mem_inter.1 ha).1
  have h2 := hc v a ha.ne
  rw [ncard_commonNeighbors] at h2
  have h3 : insert a (nbh G v ∩ nbh G a) ⊆ nbh G v :=
    Finset.insert_subset (mem_nbh.2 ha) Finset.inter_subset_left
  have h4 := Finset.card_le_card h3
  rw [Finset.card_insert_of_notMem (by simp)] at h4
  omega

/-- The edges of `G` with both ends in `S`. -/
def ind (G : SimpleGraph V) (S : Finset V) : Set (Sym2 V) := G.edgeSet ∩ clq S

theorem ind_univ (G : SimpleGraph V) : ind G Finset.univ = G.edgeSet := by
  rw [ind, clq_univ, Set.inter_univ]

theorem ind_insert (G : SimpleGraph V) {x : V} {S : Finset V} (hx : x ∉ S) :
    ind G (insert x S) = ind G S ∪ star x (S ∩ nbh G x) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [ind, star, Set.mem_inter_iff, SimpleGraph.mem_edgeSet, mem_clq, Finset.mem_insert,
      Set.mem_union, Set.mem_image, Finset.coe_inter, SetLike.mem_coe, mem_nbh]
    constructor
    · rintro ⟨h, rfl | ha, rfl | hb⟩
      · exact absurd rfl h.ne
      · exact Or.inr ⟨b, ⟨hb, h⟩, rfl⟩
      · exact Or.inr ⟨a, ⟨ha, h.symm⟩, Sym2.eq_swap⟩
      · exact Or.inl ⟨h, ha, hb⟩
    · rintro (⟨h, ha, hb⟩ | ⟨u, ⟨hu, h⟩, he⟩)
      · exact ⟨h, Or.inr ha, Or.inr hb⟩
      · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h, Or.inl rfl, Or.inr hu⟩
        · exact ⟨h.symm, Or.inr hu, Or.inl rfl⟩

theorem avoids_ind (G : SimpleGraph V) {x : V} {S : Finset V} (hx : x ∉ S) :
    Avoids x (ind G S) := (avoids_clq hx).mono Set.inter_subset_right

/-- `G` is closed in the rigidity matroid of the framework `p`. -/
def Closed (p : Cfg d V) (G : SimpleGraph V) : Prop :=
  ∀ u v, u ≠ v → row p s(u, v) ∈ rs p G.edgeSet → G.Adj u v

/-- The closure of `G` in the rigidity matroid of the framework `p`. -/
def closure (p : Cfg d V) (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ row p s(u, v) ∈ rs p G.edgeSet
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem le_closure (p : Cfg d V) (G : SimpleGraph V) : G ≤ closure p G :=
  fun _ _ h => ⟨h.ne, row_mem h⟩

theorem rs_closure (p : Cfg d V) (G : SimpleGraph V) :
    rs p (closure p G).edgeSet = rs p G.edgeSet := by
  apply le_antisymm
  · rw [rs_le]
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact he.2
  · exact rs_mono p (SimpleGraph.edgeSet_mono (le_closure p G))

theorem closed_closure (p : Cfg d V) (G : SimpleGraph V) : Closed p (closure p G) :=
  fun u v huv h => ⟨huv, by rwa [rs_closure] at h⟩

/-- A graph with complete closure is rigid. -/
theorem isRigid_of_closure {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V}
    (h : ∀ u v, u ≠ v → (closure p G).Adj u v) : IsRigid d G := by
  rw [isRigid_iff_rk G hp, ← infRigid_iff_rk G hp, infRigid_iff_mem]
  intro u v
  by_cases huv : u = v
  · rw [huv, row_mk, rowFun_self]; exact zero_mem _
  · exact (h u v huv).2

theorem Closed.rk_lt {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V} (hG : Closed p G)
    {u v : V} (huv : u ≠ v) (h : ¬ G.Adj u v) : rk p G.edgeSet < R d (Fintype.card V) := by
  refine lt_of_le_of_ne ?_ fun he => h (hG u v huv ?_)
  · rw [← Finset.card_univ]; exact rk_le_R p (by rw [clq_univ]; exact Set.subset_univ _)
  · exact (infRigid_iff_mem G p).1 ((infRigid_iff_rk G hp).2 he) u v

/-- (F3) for closed graphs. -/
theorem Closed.adj_clique {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V} (hG : Closed p G)
    {K N : Finset V} (hK : G.IsClique (K : Set V)) (hNK : N ⊆ K) (hN : d ≤ N.card) {v : V}
    (hv : v ∉ K) (hs : ∀ u ∈ N, G.Adj v u) {w : V} (hw : w ∈ K) : G.Adj v w := by
  refine hG v w (fun h => hv (h ▸ hw)) (link_clique hp ?_ hNK hN hv (fun u hu => row_mem (hs u hu)) hw)
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_clq] at he
    by_cases hab : a = b
    · rw [hab, Set.mem_ofPred_eq, row_mk, rowFun_self]; exact zero_mem _
    · exact row_mem (hK he.1 he.2 hab)

theorem gain_min {p : Cfg d V} (hp : IsGen p) (G : SimpleGraph V) {x : V} {S : Finset V}
    (hx : x ∉ S) : rk p (ind G S) + min (S ∩ nbh G x).card d ≤ rk p (ind G (insert x S)) := by
  rw [ind_insert G hx]
  exact rk_star_min hp (avoids_ind G hx) (fun h => hx (Finset.mem_inter.1 h).1)

theorem gain_ext {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V} (hG : Closed p G) {x : V}
    {S : Finset V} (hx : x ∉ S) (hc : d + 1 ≤ (S ∩ nbh G x).card)
    (hq : ¬ G.IsClique ((S ∩ nbh G x : Finset V) : Set V)) :
    rk p (ind G S) + (d + 1) ≤ rk p (ind G (insert x S)) := by
  obtain ⟨a, ha, b, hb, hab, hn⟩ : ∃ a ∈ S ∩ nbh G x, ∃ b ∈ S ∩ nbh G x, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra hcon
    push Not at hcon
    exact hq fun a ha b hb hab => hcon a ha b hb hab
  obtain ⟨N, hN1, hN2, hN3⟩ := Finset.exists_subsuperset_card_eq
    (s := {a, b}) (t := S ∩ nbh G x) (n := d + 1)
    (by intro y hy; rcases Finset.mem_insert.1 hy with rfl | hy
        · exact ha
        · rw [Finset.mem_singleton.1 hy]; exact hb)
    (by
      rw [Finset.card_pair hab]
      by_contra hlt
      have hd : d = 0 := by omega
      subst hd
      refine hn (hG a b hab ?_)
      have : row p s(a, b) = 0 := by ext y; exact y.2.elim0
      rw [this]; exact zero_mem _) hc
  have h := rk_star_ext hp (avoids_ind G hx) (N := N) (fun h => hx (Finset.mem_inter.1 (hN2 h)).1)
    hN3 (hN1 (by simp)) (hN1 (by simp)) hab
    (fun h => hn (hG a b hab (rs_mono p Set.inter_subset_left h)))
  rw [ind_insert G hx]
  exact h.trans (rk_mono p (Set.union_subset_union_right _ (star_mono x hN2)))

theorem gain_clique {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V} (hG : Closed p G) {x : V}
    {S : Finset V} (hx : x ∉ S) :
    (rk p (ind G S) : ℝ) + cliqueGain G d (S ∩ nbh G x) ≤ rk p (ind G (insert x S)) := by
  classical
  unfold cliqueGain
  split_ifs with h
  · have h1 := gain_ext hp hG hx h.1 h.2
    rw [min_eq_right (by exact_mod_cast (Nat.le_succ d).trans h.1)]
    exact_mod_cast h1
  · rw [add_zero]
    exact_mod_cast gain_min hp G hx

/-- The rank bound behind Villányi's theorem, with the clique condition in extension form. -/
theorem le_rk_of_ext {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V} (hG : Closed p G)
    (hd : 1 ≤ d) (h1 : ∀ v, d * (d + 1) ≤ (nbh G v).card)
    (h2 : ∀ v, ¬ G.IsClique (nbh G v : Set V))
    (h3 : ∀ v, ∀ S ⊆ nbh G v, G.IsClique (S : Set V) → d ≤ S.card + 1 → ∀ a ∈ nbh G v,
      ∀ b ∈ nbh G v, a ≠ b → (∀ s ∈ S, G.Adj a s) → (∀ s ∈ S, G.Adj b s) → G.Adj a b) :
    d * Fintype.card V ≤ rk p G.edgeSet := by
  have h := sum_avgGain_le (nbh G) (notMem_nbh G) (fun S => (rk p (ind G S) : ℝ))
    (fun _ => cliqueGain G d) Finset.univ (Nat.cast_nonneg _) (by
      intro S _ x hx
      have := gain_clique hp hG (Finset.notMem_erase x S)
      rwa [Finset.insert_erase hx, Finset.erase_inter, Finset.erase_eq_of_notMem
        (fun h => notMem_nbh G x (Finset.mem_inter.1 h).2)] at this) Finset.univ (Finset.Subset.refl _)
  have h' : ∑ v : V, (d : ℝ) ≤ ∑ v : V, avgGain (cliqueGain G d) (Finset.univ ∩ nbh G v) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.univ_inter]
    exact le_avgGain_cliqueGain G _ hd (h2 v) (h1 v) (h3 v)
  have h'' := h'.trans h
  rw [ind_univ, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h''
  have : (d * Fintype.card V : ℝ) ≤ rk p G.edgeSet := by linarith
  exact_mod_cast this

/-- **Theorem 4** (Villányi).  If `G` is closed, all degrees are at least `d (d + 1)`, no
neighbourhood is a clique, and different maximal cliques of a neighbourhood share at most `d - 2`
vertices, then the rank of `G` is at least `d n`. -/
theorem villanyi {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V} (hG : Closed p G)
    (hd : 2 ≤ d) (h1 : ∀ v, d * (d + 1) ≤ (nbh G v).card)
    (h2 : ∀ v, ¬ G.IsClique (nbh G v : Set V))
    (h3 : ∀ v, ∀ H₁ H₂ : Finset V,
      Maximal (fun H : Finset V => H ⊆ nbh G v ∧ G.IsClique (H : Set V)) H₁ →
      Maximal (fun H : Finset V => H ⊆ nbh G v ∧ G.IsClique (H : Set V)) H₂ →
      H₁ ≠ H₂ → (H₁ ∩ H₂).card ≤ d - 2) :
    d * Fintype.card V ≤ rk p G.edgeSet := by
  refine le_rk_of_ext hp hG (by omega) h1 h2 ?_
  intro v S hS hSq hSc a ha b hb hab haS hbS
  by_contra hn
  have ext : ∀ c ∈ nbh G v, (∀ s ∈ S, G.Adj c s) → ∃ H : Finset V, insert c S ⊆ H ∧
      Maximal (fun H : Finset V => H ⊆ nbh G v ∧ G.IsClique (H : Set V)) H := by
    intro c hc hcS
    refine Set.Finite.exists_le_maximal (Set.toFinite _) ⟨Finset.insert_subset hc hS, ?_⟩
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hSq, fun s hs _ => hcS s hs⟩
  obtain ⟨H₁, hH₁, hm₁⟩ := ext a ha haS
  obtain ⟨H₂, hH₂, hm₂⟩ := ext b hb hbS
  have hne : H₁ ≠ H₂ := by
    rintro rfl
    exact hn (hm₁.prop.2 (hH₁ (Finset.mem_insert_self _ _)) (hH₂ (Finset.mem_insert_self _ _)) hab)
  have hc := h3 v H₁ H₂ hm₁ hm₂ hne
  have hsub : S ⊆ H₁ ∩ H₂ := Finset.subset_inter ((Finset.subset_insert _ _).trans hH₁)
    ((Finset.subset_insert _ _).trans hH₂)
  have := Finset.card_le_card hsub
  omega

/-- Step 2: the common neighbourhood of a non-adjacent pair is not a clique. -/
theorem Closed.common_not_clique {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V}
    (hG : Closed p G) (hc : MinCodegree G d) {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    ¬ G.IsClique ((nbh G x ∩ nbh G y : Finset V) : Set V) := by
  intro hq
  have h1 := hc x y hxy
  rw [ncard_commonNeighbors] at h1
  refine hn (Closed.adj_clique hp hG (K := insert x (nbh G x ∩ nbh G y))
    (N := nbh G x ∩ nbh G y) ?_ (Finset.subset_insert _ _) h1 (v := y) ?_ ?_
    (Finset.mem_insert_self _ _)).symm
  · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    refine ⟨hq, fun s hs _ => ?_⟩
    exact mem_nbh.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hs)).1
  · simp [hxy.symm]
  · exact fun u hu => mem_nbh.1 (Finset.mem_inter.1 hu).2

/-- Step 4: a closed graph with large degrees and codegrees at least `d` is complete. -/
theorem Closed.complete_of_degree {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V}
    (hG : Closed p G) (hd : 1 ≤ d) (hc : MinCodegree G d)
    (hdeg : ∀ v, d * (d + 1) ≤ (nbh G v).card) : ∀ u v, u ≠ v → G.Adj u v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u, w, huw, hn⟩ := hcon
  have h2 : ∀ v, ¬ G.IsClique (nbh G v : Set V) := by
    intro v hq
    have hall : ∀ y, y ≠ v → G.Adj v y := by
      intro y hy
      by_contra hvy
      exact hG.common_not_clique hp hc hy.symm hvy
        (hq.subset (by exact_mod_cast Finset.inter_subset_left))
    apply hn
    by_cases hu : u = v
    · rw [hu]; exact hall w (fun h => huw (hu.trans h.symm))
    · by_cases hw : w = v
      · rw [hw]; exact (hall u hu).symm
      · exact hq (Finset.mem_coe.2 (mem_nbh.2 (hall u hu)))
          (Finset.mem_coe.2 (mem_nbh.2 (hall w hw))) huw
  have h := le_rk_of_ext hp hG hd hdeg h2 (by
    intro v S hS hSq hSc a ha b hb hab haS hbS
    have hvS : v ∉ S := fun h => notMem_nbh G v (hS h)
    rw [mem_nbh] at ha hb
    refine (Closed.adj_clique hp hG (K := insert a (insert v S)) (N := insert v S) ?_
      (Finset.subset_insert _ _) (by rw [Finset.card_insert_of_notMem hvS]; omega) (v := b) ?_ ?_
      (Finset.mem_insert_self _ _)).symm
    · rw [Finset.coe_insert, SimpleGraph.isClique_insert, Finset.coe_insert,
        SimpleGraph.isClique_insert]
      refine ⟨⟨hSq, fun s hs _ => mem_nbh.1 (hS hs)⟩, fun s hs _ => ?_⟩
      rcases Set.mem_insert_iff.1 hs with rfl | hs
      · exact ha.symm
      · exact haS s hs
    · simp only [Finset.mem_insert, not_or]
      exact ⟨hab.symm, hb.ne.symm, fun h => (hbS b h).ne rfl⟩
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hb.symm
      · exact hbS s hs)
  have h3 := hG.rk_lt hp huw hn
  have h4 : (nbh G u).card ≤ Fintype.card V := Finset.card_le_univ _
  have h5 : d ≤ Fintype.card V := le_trans (by nlinarith) ((hdeg u).trans h4)
  have h6 := R_large h5
  nlinarith

/-- Step 3: in a closed graph on at least `d ^ 3` vertices that is not complete, the codegree
condition forces all degrees to be at least `d (d + 1)`. -/
theorem Closed.degree_large {p : Cfg d V} (hp : IsGen p) {G : SimpleGraph V} (hG : Closed p G)
    (hd : 1 ≤ d) (hc : MinCodegree G d) (hn : d ^ 3 ≤ Fintype.card V) {u w : V} (huw : u ≠ w)
    (hadj : ¬ G.Adj u w) (x : V) : d * (d + 1) ≤ (nbh G x).card := by
  have hdeg : ∀ v, d + 1 ≤ (nbh G v).card := fun v => hc.degree hd huw v
  set A := nbh G x with hA
  have hxA : x ∉ A := notMem_nbh G x
  -- the vertices of `A`
  have hApart : (d + 1) * A.card ≤ 2 * rk p (ind G (insert x A)) := by
    have h := sum_avgGain_le (nbh G) (notMem_nbh G) (fun S => (rk p (ind G (insert x S)) : ℝ))
      (fun _ B => min ((B.card : ℝ) + 1) d) A (Nat.cast_nonneg _) (by
        intro S hS a ha
        have hax : a ≠ x := fun h => hxA (h ▸ hS ha)
        have hnot : a ∉ insert x (S.erase a) := by simp [hax]
        have h1 := gain_min hp G hnot
        have e1 : insert a (insert x (S.erase a)) = insert x S := by
          rw [Finset.insert_comm, Finset.insert_erase ha]
        have e2 : insert x (S.erase a) ∩ nbh G a = insert x (S ∩ nbh G a) := by
          rw [Finset.insert_inter_of_mem (mem_nbh.2 (mem_nbh.1 (hS ha)).symm), Finset.erase_inter,
            Finset.erase_eq_of_notMem (fun h => notMem_nbh G a (Finset.mem_inter.1 h).2)]
        rw [e1, e2, Finset.card_insert_of_notMem
          (fun h => hxA (hS (Finset.mem_inter.1 h).1))] at h1
        exact_mod_cast h1) A (Finset.Subset.refl _)
    have h' : ∑ v ∈ A, ((d : ℝ) + 1) / 2 ≤
        ∑ v ∈ A, avgGain (fun B => min ((B.card : ℝ) + 1) d) (A ∩ nbh G v) := by
      refine Finset.sum_le_sum fun v hv => le_avgGain_min _ hd ?_
      have := hc x v (mem_nbh.1 hv).ne
      rwa [ncard_commonNeighbors] at this
    have h'' := h'.trans h
    rw [Finset.sum_const, nsmul_eq_mul] at h''
    have : ((d : ℝ) + 1) * A.card ≤ 2 * rk p (ind G (insert x A)) := by linarith
    exact_mod_cast this
  -- the other vertices
  set B := insert x A with hB
  set Y := Finset.univ \ B with hY
  classical
  let Q : Finset V → Prop := fun Z =>
    2 * rk p (ind G B) + (2 * d + 1) * Z.card ≤ 2 * rk p (ind G (B ∪ Z))
  obtain ⟨Z, hZ, hZmax⟩ := Finset.exists_max_image (Y.powerset.filter Q) Finset.card
    ⟨∅, by simp [Q]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hZ
  obtain ⟨hZY, hZQ⟩ := hZ
  have hYx : ∀ y ∈ Y, x ≠ y ∧ ¬ G.Adj x y := by
    intro y hy
    rw [hY, Finset.mem_sdiff, hB, Finset.mem_insert, not_or, hA, mem_nbh] at hy
    exact ⟨fun h => hy.2.1 h.symm, hy.2.2⟩
  have hYd : ∀ y ∈ Y, d ≤ (A ∩ nbh G y).card := by
    intro y hy
    have := hc x y (hYx y hy).1
    rwa [ncard_commonNeighbors] at this
  have hsubW : ∀ (W : Finset V) (y : V), A ∩ nbh G y ⊆ (B ∪ W) ∩ nbh G y := fun W y =>
    Finset.inter_subset_inter_right
      ((Finset.subset_insert _ _).trans Finset.subset_union_left)
  have hnotW : ∀ W ⊆ Y, ∀ y ∈ Y, y ∉ W → y ∉ B ∪ W := by
    intro W _ y hy hyW h
    rcases Finset.mem_union.1 h with h | h
    · exact (Finset.mem_sdiff.1 hy).2 h
    · exact hyW h
  have hgain1 : ∀ W ⊆ Y, ∀ y ∈ Y, y ∉ W →
      rk p (ind G (B ∪ W)) + d ≤ rk p (ind G (B ∪ insert y W)) := by
    intro W hW y hy hyW
    have h1 := gain_min hp G (hnotW W hW y hy hyW)
    rw [min_eq_right ((hYd y hy).trans (Finset.card_le_card (hsubW W y)))] at h1
    rwa [Finset.union_insert]
  have hgain2 : ∀ W ⊆ Y, ∀ y ∈ Y, y ∉ W → d + 1 ≤ ((B ∪ W) ∩ nbh G y).card →
      rk p (ind G (B ∪ W)) + (d + 1) ≤ rk p (ind G (B ∪ insert y W)) := by
    intro W hW y hy hyW hcard
    have h1 := gain_ext hp hG (hnotW W hW y hy hyW) hcard (fun hq =>
      hG.common_not_clique hp hc (hYx y hy).1 (hYx y hy).2
        (hq.subset (by exact_mod_cast hsubW W y)))
    rwa [Finset.union_insert]
  have hcontra : ∀ W ⊆ Y, Z ⊂ W → ¬ Q W := by
    intro W hW hZW hQ
    have h1 := hZmax W (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hW, hQ⟩)
    exact absurd (Finset.card_lt_card hZW) (by omega)
  have hAx : ∀ y ∈ Y, ∀ z ∈ Y, z ∉ A ∩ nbh G y := by
    intro y _ z hz h
    exact (Finset.mem_sdiff.1 hz).2 (Finset.mem_insert_of_mem (Finset.mem_inter.1 h).1)
  have hZeq : Z = Y := by
    by_contra hne
    obtain ⟨y, hyY, hyZ⟩ := Finset.exists_of_ssubset (hZY.ssubset_of_ne hne)
    have hstep : ∀ y ∈ Y, y ∉ Z → ¬ d + 1 ≤ ((B ∪ Z) ∩ nbh G y).card := by
      intro y hyY hyZ hcard
      have h1 := hgain2 Z hZY y hyY hyZ hcard
      refine hcontra (insert y Z) (Finset.insert_subset hyY hZY) (Finset.ssubset_insert hyZ) ?_
      simp only [Q] at hZQ ⊢
      rw [Finset.card_insert_of_notMem hyZ]
      linarith
    -- `y` has a further neighbour, and it lies in `Y \ Z`
    have hy1 := hstep y hyY hyZ
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ nbh G y, z ∉ (B ∪ Z) ∩ nbh G y := by
      by_contra hcon
      push Not at hcon
      exact hy1 ((hdeg y).trans (Finset.card_le_card hcon))
    have hzB : z ∉ B ∪ Z := fun h => hz' (Finset.mem_inter.2 ⟨h, hz⟩)
    rw [Finset.mem_union, not_or] at hzB
    have hzY : z ∈ Y := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hzB.1⟩
    have hyz : y ≠ z := (mem_nbh.1 hz).ne
    have h1 := hgain1 Z hZY y hyY hyZ
    have hzi : z ∉ insert y Z := by simp [hyz.symm, hzB.2]
    have h2 := hgain2 (insert y Z) (Finset.insert_subset hyY hZY) z hzY hzi (by
      have hsub : insert y (A ∩ nbh G z) ⊆ (B ∪ insert y Z) ∩ nbh G z :=
        Finset.insert_subset (Finset.mem_inter.2 ⟨by simp, mem_nbh.2 (mem_nbh.1 hz).symm⟩)
          (hsubW _ z)
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (hAx z hzY y hyY)] at h3
      have := hYd z hzY
      omega)
    refine hcontra (insert z (insert y Z))
      (Finset.insert_subset hzY (Finset.insert_subset hyY hZY))
      ((Finset.ssubset_insert hyZ).trans (Finset.ssubset_insert hzi)) ?_
    simp only [Q] at hZQ ⊢
    rw [Finset.card_insert_of_notMem hzi, Finset.card_insert_of_notMem hyZ]
    linarith
  -- the count
  have hBY : B ∪ Y = Finset.univ := by rw [hY, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Q] at hZQ
  rw [hZeq, hBY, ind_univ] at hZQ
  have h3 := hG.rk_lt hp huw hadj
  have hBc : B.card = A.card + 1 := Finset.card_insert_of_notMem hxA
  have hcard : A.card + 1 + Y.card = Fintype.card V := by
    rw [← hBc, hY, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have := Finset.card_le_univ B
    omega
  have hAd := hdeg x
  rw [← hA] at hAd
  have h6 := R_large (d := d) (n := Fintype.card V) (by omega)
  rw [← hcard] at h6 h3 hn
  by_contra hlt
  push Not at hlt
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  nlinarith

/-- **Theorem 1.**  A graph on `n ≥ d ^ 3` vertices in which every two vertices have at least `d`
common neighbours is `d`-rigid. -/
theorem isRigid_of_minCodegree {d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph V)
    (hn : d ^ 3 ≤ Fintype.card V) (hG : MinCodegree G d) : IsRigid d G := by
  obtain ⟨p, hp⟩ := exists_isGen d V
  refine isRigid_of_closure hp ?_
  have hc := closed_closure p G
  have hm := hG.mono (le_closure p G)
  by_contra hcon
  push Not at hcon
  obtain ⟨u, w, huw, hadj⟩ := hcon
  exact hadj (hc.complete_of_degree hp hd hm (hc.degree_large hp hd hm hn huw hadj) u w huw)

end CodegreeRigidity
