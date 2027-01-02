import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Cases

/-!
# Graph parameters and greedy covers

Chromatic and cochromatic numbers of finite graphs are treated together as covering numbers
for a hereditary family of vertex sets.  The file also proves the two greedy removal lemmas.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Finset

/-- The chromatic number of a graph as a natural number (finite graphs only are used). -/
noncomputable def chi {V : Type*} (G : SimpleGraph V) : ℕ := G.chromaticNumber.toNat

/-- The cochromatic number: the least number of parts in a vertex partition in which every
part is a clique or an independent set.  Empty parts are allowed, as for colourings. -/
noncomputable def zeta {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ c : V → Fin k, ∀ i, G.IsClique (c ⁻¹' {i}) ∨ G.IsIndepSet (c ⁻¹' {i})}

/-- The largest order of a homogeneous vertex set, `max (α, ω)`. -/
noncomputable def hom {V : Type*} (G : SimpleGraph V) : ℕ := max G.indepNum G.cliqueNum

section Cover

variable {V : Type*} [DecidableEq V]

/-- `U` is covered by `k` disjoint (possibly empty) sets with property `P`. -/
def Cov (P : Finset V → Prop) (U : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ U, c v < k) ∧ ∀ i, P (U.filter (fun v => c v = i))

/-- A family of finite sets that contains subsets of its members, and all singletons. -/
structure Hered (P : Finset V → Prop) : Prop where
  sub : ∀ {S T}, S ⊆ T → P T → P S
  one : ∀ v, P {v}
  emp : P ∅

variable {P : Finset V → Prop}

theorem Cov.mono_set (hP : Hered P) {U W : Finset V} {k : ℕ} (h : Cov P U k) (hW : W ⊆ U) :
    Cov P W k := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, fun v hv => h1 v (hW hv), fun i => hP.sub (filter_subset_filter _ hW) (h2 i)⟩

theorem Cov.mono {U : Finset V} {k l : ℕ} (h : Cov P U k) (hl : k ≤ l) : Cov P U l := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, fun v hv => (h1 v hv).trans_le hl, h2⟩

theorem cov_empty (hP : Hered P) : Cov P ∅ 0 := ⟨fun _ => 0, by simp, by simpa using hP.emp⟩

theorem Cov.add (hP : Hered P) {U S : Finset V} {k : ℕ} (h : Cov P (U \ S) k) (hS : P S) :
    Cov P U (k + 1) := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨fun v => if v ∈ S then k else c v, fun v hv => ?_, fun i => ?_⟩
  · by_cases hs : v ∈ S
    · simp [hs]
    · simpa [hs] using (h1 v (by simp [hv, hs])).le.trans_lt (Nat.lt_succ_self k)
  · by_cases hi : i = k
    · refine hP.sub ?_ hS
      intro v hv
      simp only [mem_filter] at hv
      by_contra hs
      have := h1 v (by simp [hv.1, hs])
      simp [hs] at hv
      omega
    · refine hP.sub ?_ (h2 i)
      intro v hv
      simp only [mem_filter] at hv
      by_cases hs : v ∈ S
      · simp [hs] at hv; omega
      · simp [hs] at hv; simp [hv, hs]

theorem cov_card (hP : Hered P) (U : Finset V) : Cov P U U.card := by
  induction U using Finset.induction_on with
  | empty => simpa using cov_empty hP
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha]
    exact Cov.add hP (S := {a}) (ih.mono_set hP (by intro v; simp; tauto)) (hP.one a)

theorem Cov.card_le {U : Finset V} {k a : ℕ} (h : Cov P U k)
    (ha : ∀ S ⊆ U, P S → S.card ≤ a) : U.card ≤ k * a := by
  obtain ⟨c, h1, h2⟩ := h
  rw [card_eq_sum_card_fiberwise (f := c) (t := range k) (fun v hv => by simpa using h1 v hv)]
  calc _ ≤ ∑ _i ∈ range k, a := sum_le_sum fun i _ => ha _ (filter_subset _ _) (h2 i)
    _ = _ := by simp

/-- Remove sets of size `s + 1` from the family while there is one. -/
theorem peel (hP : Hered P) (s : ℕ) (U : Finset V) :
    ∃ H ⊆ U, (∀ S ⊆ H, P S → S.card ≤ s) ∧ ∃ j, j * (s + 1) + H.card = U.card ∧
      ∀ k, Cov P H k → Cov P U (k + j) := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases h : ∀ S ⊆ U, P S → S.card ≤ s
    · exact ⟨U, Subset.rfl, h, 0, by simp, fun k hk => by simpa using hk⟩
    · push Not at h
      obtain ⟨S, hS, hp, hc⟩ := h
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hc)
      have hTU := hT.trans hS
      have hne : T.Nonempty := card_pos.1 (by omega)
      obtain ⟨H, hH, h1, j, hj, h2⟩ := ih (U \ T) (sdiff_ssubset hTU hne)
      refine ⟨H, hH.trans sdiff_subset, h1, j + 1, ?_, fun k hk => ?_⟩
      · have := card_sdiff_add_card_eq_card hTU
        simp only [Nat.succ_eq_add_one] at hTc
        linarith [add_mul j 1 (s+1)]
      · exact Cov.add hP (h2 k hk) (hP.sub hT hp)

/-- Greedy covering with a charge bounded by a nonincreasing function of the current order. -/
theorem greedy (hP : Hered P) (u : ℕ → ℝ) (hu : ∀ m n, 1 ≤ m → m ≤ n → u n ≤ u m)
    (c : ℝ) (hc : 0 ≤ c) (U : Finset V)
    (h : ∀ W ⊆ U, W.Nonempty → ∃ S ⊆ W, P S ∧ S.Nonempty ∧ 1 ≤ c * (S.card * u W.card)) :
    ∃ k, Cov P U k ∧ (k : ℝ) ≤ c * ∑ j ∈ Icc 1 U.card, u j := by
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨0, cov_empty hP, by simp⟩
    obtain ⟨S, hS, hp, hne, h1⟩ := h U Subset.rfl hU
    obtain ⟨k, hk, hk'⟩ := ih (U \ S) (sdiff_ssubset hS hne)
      fun W hW => h W (hW.trans sdiff_subset)
    refine ⟨k + 1, Cov.add hP hk hp, ?_⟩
    have hcard := card_sdiff_add_card_eq_card hS
    have hsplit : ∑ j ∈ Icc 1 U.card, u j = ∑ j ∈ Icc 1 (U \ S).card, u j
        + ∑ j ∈ Ioc (U \ S).card U.card, u j := by
      have e : ∀ n, Icc 1 n = Ioc 0 n := fun n => by ext; simp; omega
      rw [e, e, sum_Ioc_consecutive _ (by omega) (by omega)]
    have h2 : (S.card : ℝ) * u U.card ≤ ∑ j ∈ Ioc (U \ S).card U.card, u j := by
      have : ∑ _j ∈ Ioc (U \ S).card U.card, u U.card ≤ ∑ j ∈ Ioc (U \ S).card U.card, u j :=
        sum_le_sum fun j hj => by simp at hj; exact hu _ _ (by omega) hj.2
      have e : U.card - (U \ S).card = S.card := by omega
      simpa [e] using this
    rw [hsplit, mul_add]
    push_cast
    have := mul_le_mul_of_nonneg_left h2 hc
    linarith

end Cover

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Finite independent sets of a graph. -/
def Ind (S : Finset V) : Prop := G.IsIndepSet (S : Set V)

/-- Finite homogeneous sets of a graph. -/
def Homog (S : Finset V) : Prop := G.IsClique (S : Set V) ∨ G.IsIndepSet (S : Set V)

theorem hered_ind : Hered (Ind G) where
  sub h hT := Set.Pairwise.mono (by exact_mod_cast h) hT
  one v := by simp [Ind, SimpleGraph.isIndepSet_iff]
  emp := by simp [Ind, SimpleGraph.isIndepSet_iff]

theorem hered_homog : Hered (Homog G) where
  sub h hT := hT.imp (Set.Pairwise.mono (by exact_mod_cast h)) (Set.Pairwise.mono (by exact_mod_cast h))
  one v := by simp [Homog]
  emp := by simp [Homog]

theorem chi_le_iff (k : ℕ) : chi G ≤ k ↔ G.Colorable k := by
  have h := G.colorable_chromaticNumber_of_fintype
  have e : (chi G : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, h⟩)
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, ← e, Nat.cast_le]

theorem colorable_induce_iff (U : Finset V) (k : ℕ) :
    (G.induce (U : Set V)).Colorable k ↔ Cov (Ind G) U k := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => if h : v ∈ U then (c ⟨v, h⟩ : ℕ) else 0, fun v hv => by simp [hv], ?_⟩
    intro i v hv w hw _ hadj
    simp only [coe_filter, Set.mem_ofPred_eq] at hv hw
    have h := c.valid (v := ⟨v, hv.1⟩) (w := ⟨w, hw.1⟩) (by simpa using hadj)
    apply h
    have h1 := hv.2; have h2 := hw.2
    simp only [hv.1, hw.1, dite_true] at h1 h2
    exact Fin.ext (h1.trans h2.symm)
  · rintro ⟨c, h1, h2⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v.1, h1 _ v.2⟩) ?_⟩
    intro v w hadj he
    have he : c v = c w := congrArg Fin.val he
    have := h2 (c w) (x := v.1) (by simp [he]) (y := w.1) (by simp)
      (fun h => hadj.ne (Subtype.ext h))
    exact this (by simpa using hadj)

theorem chi_induce_le_iff (U : Finset V) (k : ℕ) :
    chi (G.induce (U : Set V)) ≤ k ↔ Cov (Ind G) U k := by
  rw [chi_le_iff, colorable_induce_iff]

theorem zeta_induce_le_iff (U : Finset V) (k : ℕ) :
    zeta (G.induce (U : Set V)) ≤ k ↔ Cov (Homog G) U k := by
  have key : ∀ l, (∃ c : ↥(U : Set V) → Fin l, ∀ i, (G.induce (U : Set V)).IsClique (c ⁻¹' {i}) ∨
      (G.induce (U : Set V)).IsIndepSet (c ⁻¹' {i})) ↔ Cov (Homog G) U l := by
    intro l
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun v => if h : v ∈ U then (c ⟨v, h⟩ : ℕ) else 0, fun v hv => by simp [hv], ?_⟩
      intro i
      by_cases hi : i < l
      · refine (hc ⟨i, hi⟩).imp ?_ ?_ <;>
        · intro h v hv w hw hne
          simp only [coe_filter, Set.mem_ofPred_eq] at hv hw
          have h1 := hv.2; have h2 := hw.2
          simp only [hv.1, hw.1, dite_true] at h1 h2
          have := h (x := ⟨v, hv.1⟩) (by simpa using Fin.ext h1) (y := ⟨w, hw.1⟩)
            (by simpa using Fin.ext h2) (by simpa [Subtype.ext_iff] using hne)
          simpa using this
      · have : U.filter (fun v => (if h : v ∈ U then (c ⟨v, h⟩ : ℕ) else 0) = i) = ∅ := by
          ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hv; simp only [hv, dite_true]; have := (c ⟨v, hv⟩).2; omega
        rw [this]; exact (hered_homog G).emp
    · rintro ⟨c, h1, h2⟩
      refine ⟨fun v => ⟨c v.1, h1 _ v.2⟩, fun i => (h2 i).imp ?_ ?_⟩ <;>
      · intro h v hv w hw hne
        have hv' : c v.1 = i := congrArg Fin.val hv
        have hw' : c w.1 = i := congrArg Fin.val hw
        have := h (x := v.1) (by simp [hv']) (y := w.1) (by simp [hw'])
          (fun h => hne (Subtype.ext h))
        simpa using this
  rw [← key, zeta]
  constructor
  · intro h
    have hne : {k | ∃ c : ↥(U : Set V) → Fin k, ∀ i, (G.induce (U : Set V)).IsClique (c ⁻¹' {i}) ∨
        (G.induce (U : Set V)).IsIndepSet (c ⁻¹' {i})}.Nonempty :=
      ⟨U.card, (key _).2 (cov_card (hered_homog G) U)⟩
    rw [key]
    exact Cov.mono ((key _).1 (Nat.sInf_mem hne)) h
  · intro h; exact Nat.sInf_le h

theorem indep_induce_le_iff (U : Finset V) (a : ℕ) :
    (G.induce (U : Set V)).indepNum ≤ a ↔ ∀ S ⊆ U, Ind G S → S.card ≤ a := by
  constructor
  · intro h S hS hi
    refine le_trans ?_ h
    have := SimpleGraph.IsIndepSet.card_le_indepNum (G := G.induce (U : Set V))
      (t := S.subtype (· ∈ (U : Set V))) ?_
    · rwa [card_subtype, filter_true_of_mem (fun x hx => by simpa using hS hx)] at this
    · intro v hv w hw hne
      have := hi (x := v.1) (by simpa using hv) (y := w.1) (by simpa using hw)
        (fun h => hne (Subtype.ext h))
      simpa using this
  · intro h
    obtain ⟨s, hs⟩ := (G.induce (U : Set V)).exists_isNIndepSet_indepNum
    rw [← hs.card_eq, ← card_map (Function.Embedding.subtype _)]
    apply h
    · intro v; simp; intro hv _; exact hv
    · intro v hv w hw hne
      simp only [coe_map, Set.mem_image, Function.Embedding.subtype_apply] at hv hw
      obtain ⟨v, hv, rfl⟩ := hv
      obtain ⟨w, hw, rfl⟩ := hw
      have := hs.isIndepSet hv hw (fun h => hne (congrArg _ h))
      simpa using this

theorem clique_induce_le_iff (U : Finset V) (a : ℕ) :
    (G.induce (U : Set V)).cliqueNum ≤ a ↔ ∀ S ⊆ U, G.IsClique (S : Set V) → S.card ≤ a := by
  have e : (G.induce (U : Set V)).cliqueNum = (Gᶜ.induce (U : Set V)).indepNum := by
    rw [← SimpleGraph.indepNum_compl]
    congr 1
    ext v w
    simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
      ne_eq, Subtype.ext_iff]
  rw [e, indep_induce_le_iff]
  simp only [Ind, SimpleGraph.isIndepSet_compl]

theorem hom_induce_le_iff (U : Finset V) (a : ℕ) :
    hom (G.induce (U : Set V)) ≤ a ↔ ∀ S ⊆ U, Homog G S → S.card ≤ a := by
  rw [hom, max_le_iff, indep_induce_le_iff, clique_induce_le_iff]
  constructor
  · rintro ⟨h1, h2⟩ S hS (h | h)
    exacts [h2 S hS h, h1 S hS h]
  · intro h; exact ⟨fun S hS hh => h S hS (.inr hh), fun S hS hh => h S hS (.inl hh)⟩

end Graph

section Iso

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}

theorem clique_iso_le (e : G ≃g G') : G.cliqueNum ≤ G'.cliqueNum := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq, ← card_map e.toEquiv.toEmbedding]
  apply SimpleGraph.IsClique.card_le_cliqueNum
  intro v hv w hw hne
  simp only [coe_map, Set.mem_image] at hv hw
  obtain ⟨v, hv, rfl⟩ := hv
  obtain ⟨w, hw, rfl⟩ := hw
  exact e.map_adj_iff.2 (hs.isClique hv hw (fun h => hne (congrArg _ h)))

theorem clique_iso (e : G ≃g G') : G.cliqueNum = G'.cliqueNum :=
  le_antisymm (clique_iso_le e) (clique_iso_le e.symm)

theorem indep_iso (e : G ≃g G') : G.indepNum = G'.indepNum := by
  rw [← SimpleGraph.cliqueNum_compl, ← SimpleGraph.cliqueNum_compl]
  exact clique_iso ⟨e.toEquiv, by
    intro a b
    have := e.map_adj_iff (v := a) (w := b)
    simp only [SimpleGraph.compl_adj, RelIso.coe_fn_toEquiv, this, ne_eq, e.injective.eq_iff]⟩

theorem chi_iso (e : G ≃g G') : chi G = chi G' := by
  rw [chi, chi, SimpleGraph.chromaticNumber_congr e]

theorem hom_iso (e : G ≃g G') : hom G = hom G' := by rw [hom, hom, indep_iso e, clique_iso e]

theorem zeta_iso_aux (e : G ≃g G') (k : ℕ)
    (h : ∃ c : V → Fin k, ∀ i, G.IsClique (c ⁻¹' {i}) ∨ G.IsIndepSet (c ⁻¹' {i})) :
    ∃ c : W → Fin k, ∀ i, G'.IsClique (c ⁻¹' {i}) ∨ G'.IsIndepSet (c ⁻¹' {i}) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun w => c (e.symm w), fun i => (hc i).imp ?_ ?_⟩ <;>
  · intro h v hv w hw hne
    have := h (x := e.symm v) hv (y := e.symm w) hw (fun h => hne (e.symm.injective h))
    simpa [SimpleGraph.Iso.map_adj_iff] using this

theorem zeta_iso (e : G ≃g G') : zeta G = zeta G' := by
  unfold zeta
  congr 1
  ext k
  exact ⟨zeta_iso_aux e k, zeta_iso_aux e.symm k⟩

end Iso

end Erdos77RamseyLimit
