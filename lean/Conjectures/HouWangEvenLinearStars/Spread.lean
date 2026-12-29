import Conjectures.HouWangEvenLinearStars.Matching
import Conjectures.HouWangSharedNeighbors.Sizes

/-!
# Triple systems with a large support

Let `G` attain the edge bound for maximum degree and matching number `2l + 1`, and let `𝒯` be a
system of triples on the support of `G` such that no point `c` has `2l + 2` petals, each a pair of
`G` or a triple of `𝒯`. If the support has more than `4l + 3` points, `𝒯` is smaller than the
number needed in the comparison with the extremal construction.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors
open GeneralPositionNordhausGaddum (comps compOf comps_closed comps_subset comps_disjoint
  compOf_mem_comps self_mem_compOf)

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The link of `c` in `𝒯` off the neighbours of `c`. -/
def lk (G : SimpleGraph V) (𝒯 : Finset (Finset V)) (c : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ c ≠ u ∧ c ≠ v ∧ ¬ G.Adj c u ∧ ¬ G.Adj c v ∧ {c, u, v} ∈ 𝒯
  symm := ⟨fun u v ⟨h, h1, h2, h3, h4, h5⟩ => ⟨h.symm, h2, h1, h4, h3, by rwa [pair_comm v u]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The finite configuration of pairs and triples. -/
structure Sys (G : SimpleGraph V) (R : Finset V) (𝒯 : Finset (Finset V)) (l : ℕ) : Prop where
  pos : 1 ≤ l
  deg : ∀ v, (nb G v).card ≤ 2 * l + 1
  mat : ¬ HasMatching G (2 * l + 2)
  edges : (prs G).card = (2 * l + 1) * (2 * l + 1) + l
  sup : ∀ v, v ∈ R ↔ ∃ w, G.Adj v w
  triples : ∀ P ∈ 𝒯, P.card = 3 ∧ P ⊆ R
  link : ∀ c ∈ R, ¬ HasMatching (lk G 𝒯 c) (2 * l + 1 - (nb G c).card + 1)
  room : 2 * (2 * l + 2) ≤ Fintype.card V

/-- Few vertices have degree above the matching number. -/
lemma heavy_le {L : SimpleGraph V} {h : ℕ} (hν : ¬ HasMatching L (h + 1))
    (hV : 2 * (h + 1) ≤ Fintype.card V) :
    (univ.filter fun v => h + 1 ≤ (nb L v).card).card ≤ 2 * h + 1 := by
  obtain ⟨A, hA⟩ := barrier_data hν hV
  set σ := ∑ C ∈ comps L (univ \ A), C.card / 2 with hσ
  have key : ∀ v ∉ A, h + 1 ≤ (nb L v).card → σ + 2 ≤ (compOf L (univ \ A) v).card := by
    intro v hv hd
    have hvU : v ∈ univ \ A := by simp [hv]
    have hsub : nb L v ⊆ A ∪ (compOf L (univ \ A) v).erase v := fun w hw => by
      by_cases hwA : w ∈ A
      · exact mem_union_left _ hwA
      · exact mem_union_right _ (mem_erase.mpr ⟨(mem_nb.mp hw).ne', comps_closed
          (compOf_mem_comps hvU) (self_mem_compOf hvU) (by simp [hwA]) (mem_nb.mp hw)⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem (self_mem_compOf hvU)] at h1
    omega
  by_cases hex : ∃ v ∉ A, h + 1 ≤ (nb L v).card
  · obtain ⟨v, hv, hd⟩ := hex
    have hvU : v ∈ univ \ A := by simp [hv]
    set C := compOf L (univ \ A) v with hC
    have hCc : C ∈ comps L (univ \ A) := compOf_mem_comps hvU
    have hCb : σ + 2 ≤ C.card := key v hv hd
    have hsub : (univ.filter fun v => h + 1 ≤ (nb L v).card) ⊆ A ∪ C := by
      intro w hw
      by_cases hwA : w ∈ A
      · exact mem_union_left _ hwA
      have hwU : w ∈ univ \ A := by simp [hwA]
      have h2 := key w hwA (mem_filter.mp hw).2
      by_cases he : compOf L (univ \ A) w = C
      · exact mem_union_right _ (he ▸ self_mem_compOf hwU)
      · exfalso
        have h3 := sum_le_sum_of_subset (f := fun C : Finset V => C.card / 2)
          (show {compOf L (univ \ A) w, C} ⊆ comps L (univ \ A) from
            insert_subset (compOf_mem_comps hwU) (singleton_subset_iff.mpr hCc))
        rw [sum_pair he] at h3
        omega
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h3 := single_le_sum (f := fun C : Finset V => C.card / 2) (fun _ _ => Nat.zero_le _) hCc
    omega
  · push Not at hex
    have : (univ.filter fun v => h + 1 ≤ (nb L v).card) ⊆ A := fun w hw => by
      by_contra hwA
      have := hex w hwA; have := (mem_filter.mp hw).2; omega
    have := card_le_card this
    omega

/-- The third points of the triples on `e`. -/
def ext (𝒯 : Finset (Finset V)) (e : Finset V) : Finset V :=
  univ.filter fun v => v ∉ e ∧ insert v e ∈ 𝒯

/-- Pairs in more than `2l + 1` triples. -/
def Big (𝒯 : Finset (Finset V)) (l : ℕ) (e : Finset V) : Prop := 2 * l + 2 ≤ (ext 𝒯 e).card

/-- The number of big pairs in a triple. -/
def nbig (𝒯 : Finset (Finset V)) (l : ℕ) (P : Finset V) : ℕ :=
  ((P.powersetCard 2).filter (Big 𝒯 l)).card

/-- The share, in sixths, of the pair `e` in the triple `P`. -/
def share (𝒯 : Finset (Finset V)) (l : ℕ) (P e : Finset V) : ℕ :=
  if nbig 𝒯 l P = 0 then 2 else if Big 𝒯 l e then 6 / nbig 𝒯 l P else 0

lemma share_le (𝒯 : Finset (Finset V)) (l : ℕ) (P e : Finset V) : share 𝒯 l P e ≤ 6 := by
  unfold share; split_ifs
  exacts [by omega, Nat.div_le_self _ _, by omega]

lemma pairs_eq {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).powersetCard 2 = {{b, c}, {a, c}, {a, b}} := by
  symm; refine eq_of_subset_of_card_le ?_ ?_
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rw [mem_powersetCard]
    rcases he with rfl | rfl | rfl
    · exact ⟨subset_insert _ _, card_pair hbc⟩
    · exact ⟨insert_subset (by simp) (by simp), card_pair hac⟩
    · exact ⟨insert_subset (by simp) (by simp), card_pair hab⟩
  · have h1 : ({b, c} : Finset V) ≠ {a, c} := fun h => by
      have : a ∈ ({b, c} : Finset V) := h ▸ (by simp)
      simp [hab, hac] at this
    have h2 : ({b, c} : Finset V) ≠ {a, b} := fun h => by
      have : a ∈ ({b, c} : Finset V) := h ▸ (by simp)
      simp [hab, hac] at this
    have h3 : ({a, c} : Finset V) ≠ {a, b} := fun h => by
      have : b ∈ ({a, c} : Finset V) := h ▸ (by simp)
      simp [hab.symm, hbc] at this
    rw [card_powersetCard, card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩,
      card_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩]
    decide

lemma nbig_eq (𝒯 : Finset (Finset V)) (l : ℕ) {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : nbig 𝒯 l {a, b, c} = (if Big 𝒯 l {b, c} then 1 else 0) +
      ((if Big 𝒯 l {a, c} then 1 else 0) + if Big 𝒯 l {a, b} then 1 else 0) := by
  have h1 : ({b, c} : Finset V) ≠ {a, c} := fun h => by
    have : a ∈ ({b, c} : Finset V) := h ▸ (by simp)
    simp [hab, hac] at this
  have h2 : ({b, c} : Finset V) ≠ {a, b} := fun h => by
    have : a ∈ ({b, c} : Finset V) := h ▸ (by simp)
    simp [hab, hac] at this
  have h3 : ({a, c} : Finset V) ≠ {a, b} := fun h => by
    have : b ∈ ({a, c} : Finset V) := h ▸ (by simp)
    simp [hab.symm, hbc] at this
  rw [nbig, pairs_eq hab hac hbc, card_filter, sum_insert (by simp [h1, h2]),
    sum_insert (by simp [h3]), sum_singleton]

lemma share_sum (𝒯 : Finset (Finset V)) (l : ℕ) {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : share 𝒯 l {a, b, c} {b, c} + share 𝒯 l {a, b, c} {a, c} +
      share 𝒯 l {a, b, c} {a, b} = 6 := by
  simp only [share, nbig_eq 𝒯 l hab hac hbc]
  by_cases h1 : Big 𝒯 l {b, c} <;> by_cases h2 : Big 𝒯 l {a, c} <;>
    by_cases h3 : Big 𝒯 l {a, b} <;> simp [h1, h2, h3]

/-- The weight at `c` of the pair `uv`. -/
def wt3 (G : SimpleGraph V) (𝒯 : Finset (Finset V)) (l : ℕ) (c u v : V) : ℕ :=
  if (lk G 𝒯 c).Adj u v then if G.Adj u v then 6 else share 𝒯 l {c, u, v} {u, v} else 0

lemma wt3_symm (G : SimpleGraph V) (𝒯 : Finset (Finset V)) (l : ℕ) (c u v : V) :
    wt3 G 𝒯 l c u v = wt3 G 𝒯 l c v u := by
  simp only [wt3, G.adj_comm u v, (lk G 𝒯 c).adj_comm u v, pair_comm u v]

lemma wt3_le (G : SimpleGraph V) (𝒯 : Finset (Finset V)) (l : ℕ) (c u v : V) :
    wt3 G 𝒯 l c u v ≤ 6 := by
  unfold wt3; split_ifs
  exacts [le_rfl, share_le _ _ _ _, by omega]

namespace Sys

variable {G : SimpleGraph V} {R : Finset V} {𝒯 : Finset (Finset V)} {l : ℕ} (Y : Sys G R 𝒯 l)
include Y

/-- Big pairs at `u` give heavy vertices of its link. -/
lemma big_le {u : V} (hu : u ∈ R) :
    (univ.filter fun v => u ≠ v ∧ ¬ G.Adj u v ∧ Big 𝒯 l {u, v}).card ≤
      2 * (2 * l + 1 - (nb G u).card) + 1 := by
  have h1 := heavy_le (Y.link u hu) (by have := Y.room; omega)
  refine (card_le_card fun v hv => ?_).trans h1
  obtain ⟨-, huv, hG, hb⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have h2 : ext 𝒯 {u, v} \ nb G u ⊆ nb (lk G 𝒯 u) v := by
    intro x hx
    obtain ⟨hx, hxu⟩ := mem_sdiff.mp hx
    obtain ⟨-, h3, h4⟩ := mem_filter.mp hx
    simp only [mem_insert, mem_singleton, not_or] at h3
    refine mem_nb.mpr ⟨Ne.symm h3.2, huv, Ne.symm h3.1, hG, fun h => hxu (mem_nb.mpr h), ?_⟩
    have : ({u, v, x} : Finset V) = insert x {u, v} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    rwa [this]
  have h3 := card_le_card h2
  have h4 := le_card_sdiff (nb G u) (ext 𝒯 {u, v})
  unfold Big at hb
  have := Y.deg u
  omega

/-- The weighted degrees. -/
lemma wt3_deg (c u : V) : ∑ v, wt3 G 𝒯 l c u v ≤ 6 * (2 * l + 1) := by
  by_cases h0 : c = u ∨ G.Adj c u
  · rw [sum_eq_zero fun v _ => ?_]
    · omega
    · refine ite_eq_right fun h => ?_
      rcases h0 with h0 | h0
      exacts [h.2.1 h0, h.2.2.2.1 h0]
  push Not at h0
  obtain ⟨hcu, hG⟩ := h0
  have h1 : ∀ v, wt3 G 𝒯 l c u v ≠ 0 → v ∈ ext 𝒯 {c, u} := by
    intro v hv
    have h : (lk G 𝒯 c).Adj u v := by by_contra h; exact hv (ite_eq_right h)
    refine mem_filter.mpr ⟨mem_univ _, by simp [h.2.2.1.symm, h.1.symm], ?_⟩
    have : insert v ({c, u} : Finset V) = {c, u, v} := by
      ext z; simp only [mem_insert, mem_singleton]; tauto
    rw [this]; exact h.2.2.2.2.2
  by_cases hb : Big 𝒯 l {c, u}
  · by_cases hu : u ∈ R
    swap
    · rw [sum_eq_zero fun v _ => ?_]
      · omega
      · refine ite_eq_right fun h => hu ?_
        exact (Y.triples _ h.2.2.2.2.2).2 (by simp)
    have h2 := Y.big_le hu
    set D := univ.filter fun v => u ≠ v ∧ ¬ G.Adj u v ∧ Big 𝒯 l {u, v} with hD
    have hcD : c ∈ D := mem_filter.mpr ⟨mem_univ _, hcu.symm, fun h => hG h.symm, by
      rwa [pair_comm]⟩
    have h3 : ∑ v, wt3 G 𝒯 l c u v ≤ ∑ v ∈ nb G u, 6 + ∑ v ∈ D.erase c, 3 := by
      have e1 : ∑ v ∈ nb G u, 6 = ∑ v, if v ∈ nb G u then 6 else 0 := by
        rw [sum_ite_mem, univ_inter]
      have e2 : ∑ v ∈ D.erase c, 3 = ∑ v, if v ∈ D.erase c then 3 else 0 := by
        rw [sum_ite_mem, univ_inter]
      rw [e1, e2, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      by_cases hv : G.Adj u v
      · rw [ite_eq_left (mem_nb.mpr hv)]
        exact (wt3_le _ _ _ _ _ _).trans (Nat.le_add_right _ _)
      · unfold wt3
        by_cases a : (lk G 𝒯 c).Adj u v
        swap
        · rw [ite_eq_right a]; omega
        rw [ite_eq_left a, ite_eq_right hv, share, nbig_eq 𝒯 l a.2.1 a.2.2.1 a.1, ite_eq_left hb]
        rw [ite_eq_right (by omega)]
        by_cases e : Big 𝒯 l {u, v}
        · have hvD : v ∈ D.erase c :=
            mem_erase.mpr ⟨a.2.2.1.symm, mem_filter.mpr ⟨mem_univ _, a.1, hv, e⟩⟩
          rw [ite_eq_left hvD, ite_eq_left e, ite_eq_left e]
          refine le_trans ?_ (Nat.le_add_left _ _)
          split_ifs <;> decide
        · rw [ite_eq_right e]; omega
    rw [sum_const, sum_const, card_erase_of_mem hcD, smul_eq_mul, smul_eq_mul] at h3
    have := Y.deg u
    omega
  · have h2 : ∑ v, wt3 G 𝒯 l c u v ≤ ∑ v ∈ ext 𝒯 {c, u}, 6 := by
      rw [← sum_subset (subset_univ (ext 𝒯 {c, u})) fun v _ hv => ?_]
      · exact sum_le_sum fun v _ => wt3_le _ _ _ _ _ _
      · by_contra h; exact hv (h1 v h)
    rw [sum_const, smul_eq_mul] at h2
    unfold Big at hb
    omega

/-- The defect of the degree of `c`. -/
def _root_.HouWangEvenLinearStars.def' (G : SimpleGraph V) (l : ℕ) (c : V) : ℕ :=
  2 * l + 1 - (nb G c).card

lemma wt3_sum (c : V) : ∑ u, ∑ v, wt3 G 𝒯 l c u v ≤ if c ∈ R then
    12 * (2 * l + 1) * def' G l c + (if l + 1 ≤ def' G l c then 6 * (2 * l + 1) else 0) else 0 := by
  split_ifs with hc h
  · have := weighted_bound (fun u v h => ite_eq_right h) (wt3_symm G 𝒯 l c) (wt3_le G 𝒯 l c)
      (Y.wt3_deg c) (h := def' G l c) (Nat.sub_le _ _) (Y.link c hc)
      (by have := Y.room; unfold def'; omega)
    rw [ite_eq_left h] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  · have := weighted_bound (fun u v h => ite_eq_right h) (wt3_symm G 𝒯 l c) (wt3_le G 𝒯 l c)
      (Y.wt3_deg c) (h := def' G l c) (Nat.sub_le _ _) (Y.link c hc)
      (by have := Y.room; unfold def'; omega)
    rw [ite_eq_right h] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  · refine (sum_eq_zero fun u _ => sum_eq_zero fun v _ => ite_eq_right fun h => hc ?_).le
    exact (Y.triples _ h.2.2.2.2.2).2 (by simp)

/-- Triples with an isolated point receive total weight `12`. -/
lemma wt3_triple {P : Finset V} (hP : P ∈ 𝒯) (hT : ¬ Tr G P) :
    12 ≤ ∑ p ∈ (univ : Finset (V × V × V)).filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = P),
      wt3 G 𝒯 l p.1 p.2.1 p.2.2 := by
  have h3 := (Y.triples P hP).1
  obtain ⟨c, hc, hiso⟩ : ∃ c ∈ P, ∀ y ∈ P, ¬ G.Adj c y := by
    by_contra hcon; push Not at hcon
    exact hT ⟨card_pos.mp (by omega), hcon⟩
  obtain ⟨u, v, huv, he⟩ := card_eq_two.mp (show (P.erase c).card = 2 by
    rw [card_erase_of_mem hc, h3])
  have hPe : P = {c, u, v} := by rw [← insert_erase hc, he]
  have hcu : c ≠ u := fun h => by
    have : u ∈ P.erase c := by rw [he]; simp
    exact ne_of_mem_erase this h.symm
  have hcv : c ≠ v := fun h => by
    have : v ∈ P.erase c := by rw [he]; simp
    exact ne_of_mem_erase this h.symm
  have g1 : ¬ G.Adj c u := hiso u (by rw [hPe]; simp)
  have g2 : ¬ G.Adj c v := hiso v (by rw [hPe]; simp)
  subst hPe
  have p1 : ({c, v, u} : Finset V) = {c, u, v} := by rw [pair_comm v u]
  have p2 : ({u, c, v} : Finset V) = {c, u, v} := insert_comm _ _ _
  have p3 : ({u, v, c} : Finset V) = {c, u, v} := by rw [pair_comm v c, p2]
  have p4 : ({v, c, u} : Finset V) = {c, u, v} := by rw [insert_comm, p1]
  have p5 : ({v, u, c} : Finset V) = {c, u, v} := by rw [pair_comm u c, p4]
  by_cases huvG : G.Adj u v
  · have hsub : ({(c, u, v), (c, v, u)} : Finset (V × V × V)) ⊆
        univ.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {c, u, v}) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp
      · exact mem_filter.mpr ⟨mem_univ _, p1⟩
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    rw [sum_pair (by simp [huv])]
    have a1 : wt3 G 𝒯 l c u v = 6 := by
      rw [wt3, ite_eq_left ⟨huv, hcu, hcv, g1, g2, hP⟩, ite_eq_left huvG]
    simp only [wt3_symm G 𝒯 l c v u, a1]; omega
  · have hsub : ({(c, u, v), (c, v, u), (u, c, v), (u, v, c), (v, c, u), (v, u, c)} :
        Finset (V × V × V)) ⊆
        univ.filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {c, u, v}) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, p1⟩,
        mem_filter.mpr ⟨mem_univ _, p2⟩, mem_filter.mpr ⟨mem_univ _, p3⟩,
        mem_filter.mpr ⟨mem_univ _, p4⟩, mem_filter.mpr ⟨mem_univ _, p5⟩]
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    rw [sum_insert (by simp [huv, hcu, hcv]), sum_insert (by simp [hcu, hcv]),
      sum_insert (by simp [huv, hcv]), sum_insert (by simp [huv]), sum_pair (by simp [hcu])]
    have a1 : wt3 G 𝒯 l c u v = share 𝒯 l {c, u, v} {u, v} := by
      rw [wt3, ite_eq_left ⟨huv, hcu, hcv, g1, g2, hP⟩, ite_eq_right huvG]
    have a2 : wt3 G 𝒯 l u c v = share 𝒯 l {c, u, v} {c, v} := by
      rw [wt3, ite_eq_left ⟨hcv, hcu.symm, huv, fun h => g1 h.symm, huvG, p2 ▸ hP⟩,
        ite_eq_right g2, p2]
    have a3 : wt3 G 𝒯 l v c u = share 𝒯 l {c, u, v} {c, u} := by
      rw [wt3, ite_eq_left ⟨hcu, hcv.symm, huv.symm, fun h => g2 h.symm, fun h => huvG h.symm,
        p4 ▸ hP⟩, ite_eq_right g1, p4]
    have := share_sum 𝒯 l hcu hcv huv
    simp only [wt3_symm G 𝒯 l c v u, wt3_symm G 𝒯 l u v c, wt3_symm G 𝒯 l v u c, a1, a2, a3]
    omega

/-- The number of triples with an isolated point. -/
lemma loose_le : 2 * (𝒯.filter fun P => ¬ Tr G P).card ≤
    (2 * l + 1) * ∑ c ∈ R, (2 * def' G l c + if l + 1 ≤ def' G l c then 1 else 0) := by
  have h1 : 12 * (𝒯.filter fun P => ¬ Tr G P).card ≤ ∑ c, ∑ u, ∑ v, wt3 G 𝒯 l c u v := by
    have e : ∑ c, ∑ u, ∑ v, wt3 G 𝒯 l c u v =
        ∑ p : V × V × V, wt3 G 𝒯 l p.1 p.2.1 p.2.2 := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun c _ => by rw [Fintype.sum_prod_type]
    rw [e, mul_comm, ← smul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun P hP =>
      Y.wt3_triple (mem_filter.mp hP).1 (mem_filter.mp hP).2).trans ?_
    rw [← sum_biUnion]
    · exact sum_le_sum_of_subset (subset_univ _)
    · intro P _ Q _ hne
      rw [Function.onFun, disjoint_left]; intro p hp hq
      exact hne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  have h2 := h1.trans (sum_le_sum fun c _ => Y.wt3_sum c)
  rw [← sum_filter, filter_univ_mem] at h2
  have h3 : ∑ c ∈ R, (12 * (2 * l + 1) * def' G l c +
      (if l + 1 ≤ def' G l c then 6 * (2 * l + 1) else 0)) =
      6 * ((2 * l + 1) * ∑ c ∈ R, (2 * def' G l c + if l + 1 ≤ def' G l c then 1 else 0)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [h3] at h2
  omega

/-- The number of triples without an isolated point. -/
lemma tight_le : 2 * (𝒯.filter fun P => Tr G P).card + 4 * (tri G).card ≤
    ∑ c ∈ R, (nb G c).card * ((nb G c).card - 1) := by
  have h1 : (𝒯.filter fun P => Tr G P).card ≤ (tr3 G).card := card_le_card fun P hP => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨mem_univ _, (Y.triples P h1).1, h2⟩
  have h2 := sum_choose_deg G
  have h3 : ∑ c ∈ R, (nb G c).card * ((nb G c).card - 1) = 2 * ∑ v, (nb G v).card.choose 2 := by
    rw [mul_sum, ← sum_subset (subset_univ R) fun v _ hv => ?_]
    · refine sum_congr rfl fun c _ => ?_
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    · have : (nb G v).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw =>
        hv ((Y.sup v).mpr ⟨w, mem_nb.mp hw⟩))
      rw [this]; simp
  rw [h3, h2]; omega

lemma deg_pos {c : V} (hc : c ∈ R) : 1 ≤ (nb G c).card := by
  obtain ⟨w, hw⟩ := (Y.sup c).mp hc
  exact card_pos.mpr ⟨w, mem_nb.mpr hw⟩

lemma def_sum : ∑ c ∈ R, def' G l c + 2 * ((2 * l + 1) * (2 * l + 1) + l) =
    (2 * l + 1) * R.card := by
  rw [← Y.edges, ← handshake, ← sum_subset (subset_univ R) fun v _ hv => ?_, ← sum_add_distrib,
    mul_comm, ← smul_eq_mul, ← sum_const]
  · exact sum_congr rfl fun c _ => Nat.sub_add_cancel (Y.deg c)
  · exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw =>
      hv ((Y.sup v).mpr ⟨w, mem_nb.mp hw⟩))

/-- **Large supports are not extremal.** -/
theorem spread {i : ℕ} (hR : R.card = 4 * l + 4 + i) :
    𝒯.card + 1 ≤ 2 * l * ((2 * l + 1) * (2 * l + 1)) + 2 * l + 1 +
      ((2 * l + 1) * (2 * l + 1) + l) * (i + 1) := by
  have hl := Y.pos
  have h1 := Y.loose_le
  have h2 := Y.tight_le
  have h3 := card_filter_add_card_filter_not (s := 𝒯) (fun P => Tr G P)
  have h4 := Y.def_sum
  have h5 := many_triangles hl Y.deg Y.mat Y.room Y.edges (by
    rintro ⟨C, hC, hs⟩
    have := card_le_card (show R ⊆ C from fun v hv => by
      obtain ⟨w, hw⟩ := (Y.sup v).mp hv; exact hs v w hw)
    omega)
  have h6 : 2 * l * (∑ c ∈ R, (nb G c).card * ((nb G c).card - 1) +
      (2 * l + 1) * ∑ c ∈ R, (2 * def' G l c + if l + 1 ≤ def' G l c then 1 else 0)) ≤
      R.card * (2 * l * ((2 * l + 1) * (2 * l))) +
        (2 * l * (2 * l + 2) + 1) * ∑ c ∈ R, def' G l c := by
    rw [mul_sum R _ (2 * l + 1), ← sum_add_distrib, mul_sum, mul_sum, ← smul_eq_mul (a := R.card),
      ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun c hc => ?_
    have a1 := Y.deg_pos hc
    have a2 := Y.deg c
    unfold def'
    obtain ⟨g, hg⟩ : ∃ g, (nb G c).card = g + 1 := ⟨_, (Nat.sub_add_cancel a1).symm⟩
    rw [hg] at a2 ⊢
    obtain ⟨δ, hδ⟩ : ∃ δ, 2 * l + 1 = g + 1 + δ := ⟨2 * l + 1 - (g + 1), by omega⟩
    rw [show 2 * l + 1 - (g + 1) = δ by omega, Nat.add_sub_cancel]
    obtain rfl | hg0 := Nat.eq_zero_or_pos g
    · obtain rfl : δ = 2 * l := by omega
      rw [ite_eq_left (by omega)]; nlinarith
    · have key : (2 * l + 1) * (if l + 1 ≤ δ then 1 else 0) ≤ δ * (g + 1) := by
        split_ifs with h
        · nlinarith
        · simp
      have e1 : (g + 1) * g + (2 * l + 1) * (2 * δ) + δ * (g + 1) =
          (2 * l + 1) * (2 * l) + (2 * l + 2) * δ := by
        rw [show 2 * l = g + δ by omega]; ring
      have e2 : (g + 1) * g + (2 * l + 1) * (2 * δ + if l + 1 ≤ δ then 1 else 0) ≤
          (2 * l + 1) * (2 * l) + (2 * l + 2) * δ := by
        rw [← e1, mul_add]; omega
      calc _ ≤ 2 * l * ((2 * l + 1) * (2 * l) + (2 * l + 2) * δ) := Nat.mul_le_mul_left _ e2
        _ ≤ _ := by nlinarith
  have h7 : ∑ c ∈ R, def' G l c = (2 * l + 1) * (i + 1) + 1 := by
    rw [hR] at h4; nlinarith
  rw [h7, hR] at h6
  have h8 : 2 * 𝒯.card + 4 * (tri G).card ≤ ∑ c ∈ R, (nb G c).card * ((nb G c).card - 1) +
      (2 * l + 1) * ∑ c ∈ R, (2 * def' G l c + if l + 1 ≤ def' G l c then 1 else 0) := by omega
  have h9 := (Nat.mul_le_mul_left (2 * l) h8).trans h6
  have h10 := Nat.mul_le_mul_left (2 * l) (Nat.mul_le_mul_left 4 h5)
  by_contra hcon; push Not at hcon
  have h11 := Nat.mul_le_mul_left (4 * l) (Nat.le_of_lt_succ hcon)
  have h12 : (2 * l + 1) * (i + 1) ≤ 4 * (l * l) * (i + 1) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  clear h1 h2 h3 h4 h5 h6 h7 h8 hcon
  linarith

end Sys

end

end HouWangEvenLinearStars
