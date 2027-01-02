import Conjectures.StrongColorability.Iterate
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Strong colorings

The worst-case number `F k d`, a greedy coloring, padding of short parts and the lower examples.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

variable {V ι : Type}

/-- The graph `G` together with a clique on every part. A proper coloring of it is a strong coloring: a
proper coloring of `G` that uses distinct colors in each part. -/
def joined (G : SimpleGraph V) (part : V → ι) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ part u = part v)
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.imp (fun h => h.symm) Eq.symm⟩
  loopless.irrefl := fun _ h => h.1 rfl

/-- `G` has maximum degree at most `d`, and every part has at most `k` vertices. The parts are the
preimages of the indices under `part`. -/
structure Fits [Fintype V] (k d : ℕ) (G : SimpleGraph V) (part : V → ι) : Prop where
  deg : ∀ v, (univ.filter (G.Adj v)).card ≤ d
  size : ∀ i, (univ.filter fun v => part v = i).card ≤ k

/-- The chromatic numbers of the graphs `joined G part`, for the finite graphs `G` of maximum degree at
most `d` and the partitions into parts of at most `k` vertices. -/
def values (k d : ℕ) : Set ℕ :=
  {n | ∃ (V ι : Type) (_ : Fintype V) (_ : Fintype ι) (G : SimpleGraph V) (part : V → ι),
    Fits k d G part ∧ (joined G part).chromaticNumber = n}

/-- The largest number of colors that is necessary for parts of at most `k` vertices and maximum degree
at most `d`. See `F_isGreatest` and `F_le_iff`. -/
def F (k d : ℕ) : ℕ := sSup (values k d)

/-- Greedy coloring of the vertices of `U`. -/
lemma greedy (H : SimpleGraph V) (D : ℕ) (U : Finset V)
    (hU : ∀ v ∈ U, (U.filter (H.Adj v)).card ≤ D) :
    ∃ c : V → ℕ, (∀ v ∈ U, c v ≤ D) ∧ ∀ v ∈ U, ∀ w ∈ U, H.Adj v w → c v ≠ c w := by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a U ha ih =>
    obtain ⟨c, h1, h2⟩ := ih fun v hv => (card_le_card
      (filter_subset_filter _ (subset_insert a U))).trans (hU v (mem_insert_of_mem hv))
    have small : ((U.filter (H.Adj a)).image c).card < (range (D + 1)).card := by
      rw [card_range]
      refine Nat.lt_succ_of_le (card_image_le.trans ?_)
      exact (card_le_card (filter_subset_filter _ (subset_insert a U))).trans
        (hU a (mem_insert_self a U))
    obtain ⟨m, hm, hm'⟩ := exists_mem_notMem_of_card_lt_card small
    have ne : ∀ v ∈ U, v ≠ a := fun v hv e => ha (e ▸ hv)
    have new : ∀ v ∈ U, H.Adj a v → m ≠ c v := fun v hv hav e =>
      hm' (mem_image.2 ⟨v, mem_filter.2 ⟨hv, hav⟩, e.symm⟩)
    refine ⟨Function.update c a m, fun v hv => ?_, fun v hv w hw hvw => ?_⟩
    · rcases mem_insert.1 hv with rfl | hv
      · rw [Function.update_self]; exact Nat.le_of_lt_succ (mem_range.1 hm)
      · rw [Function.update_of_ne (ne v hv)]; exact h1 v hv
    · rcases mem_insert.1 hv with hv' | hv' <;> rcases mem_insert.1 hw with hw' | hw'
      · exact absurd (hv'.trans hw'.symm) hvw.ne
      · rw [hv'] at hvw ⊢
        rw [Function.update_self, Function.update_of_ne (ne w hw')]; exact new w hw' hvw
      · rw [hw'] at hvw ⊢
        rw [Function.update_self, Function.update_of_ne (ne v hv')]
        exact (new v hv' hvw.symm).symm
      · rw [Function.update_of_ne (ne v hv'), Function.update_of_ne (ne w hw')]
        exact h2 v hv' w hw' hvw

lemma joined_deg [Fintype V] (G : SimpleGraph V) (part : V → ι) (U : Finset V) (v : V) :
    (U.filter ((joined G part).Adj v)).card ≤
      (U.filter (G.Adj v)).card + ((U.filter fun w => part w = part v).erase v).card := by
  refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h0, h2⟩ := mem_filter.1 hw
  rw [mem_union, mem_filter, mem_erase, mem_filter]
  exact h2.imp (fun h => ⟨h1, h⟩) fun h => ⟨h0.symm, h1, h.symm⟩

section Values
variable {k d : ℕ}

/-- Greedy coloring uses at most `k + d` colors. -/
lemma Fits.colorable [Fintype V] {G : SimpleGraph V} {part : V → ι} (h : Fits k d G part) :
    (joined G part).Colorable (k + d) := by
  have pos : ∀ v : V, v ∈ univ.filter fun w => part w = part v := fun v => by simp
  have size : ∀ v : V, ((univ.filter fun w => part w = part v).erase v).card + 1 ≤ k := fun v =>
    (card_erase_add_one (pos v)).trans_le (h.size _)
  obtain ⟨c, h1, h2⟩ := greedy (joined G part) (k + d - 1) univ fun v _ =>
    (joined_deg G part univ v).trans (by have := h.deg v; have := size v; omega)
  exact ⟨.mk (fun v => ⟨c v, by have := h1 v (mem_univ v); have := size v; omega⟩) fun {v w} hvw e =>
    h2 v (mem_univ v) w (mem_univ w) hvw (congrArg Fin.val e)⟩

lemma values_bdd (k d : ℕ) : BddAbove (values k d) := by
  refine ⟨k + d, ?_⟩
  rintro n ⟨V, ι, _, _, G, part, h, e⟩
  have := h.colorable.chromaticNumber_le
  rw [e] at this
  exact_mod_cast this

/-- `F k d` is the largest chromatic number of a graph `joined G part`. -/
theorem F_isGreatest (k d : ℕ) : IsGreatest (values k d) (F k d) := by
  refine ⟨Nat.sSup_mem ⟨0, Empty, Empty, inferInstance, inferInstance, ⊥, id,
    ⟨fun v => v.elim, fun i => i.elim⟩, ?_⟩ (values_bdd k d), fun n hn => le_csSup (values_bdd k d) hn⟩
  exact SimpleGraph.chromaticNumber_eq_zero_of_isEmpty

/-- `n` colors always suffice if and only if `F k d ≤ n`. -/
theorem F_le_iff {n : ℕ} : F k d ≤ n ↔ ∀ (V ι : Type) [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (part : V → ι), Fits k d G part → (joined G part).Colorable n := by
  constructor
  · intro h V ι _ _ G part hf
    have hc := SimpleGraph.colorable_chromaticNumber_of_fintype (joined G part)
    refine hc.mono (le_trans ((F_isGreatest k d).2 ⟨V, ι, inferInstance, inferInstance, G, part, hf,
      ?_⟩) h)
    exact (ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.2 ⟨_, hc⟩)).symm
  · intro h
    obtain ⟨V, ι, _, _, G, part, hf, e⟩ := (F_isGreatest k d).1
    have := (h V ι G part hf).chromaticNumber_le
    rw [e] at this
    exact_mod_cast this

/-- Two parts of `k` vertices with a complete bipartite graph between `d` vertices of each. -/
def example₂ (k d : ℕ) : SimpleGraph (Fin 2 × Fin k) where
  Adj a b := a.1 ≠ b.1 ∧ (a.2 : ℕ) < d ∧ (b.2 : ℕ) < d
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun _ h => h.1 rfl

/-- **The lower examples.** They have a clique of `k` vertices and one of `2 d` vertices. -/
theorem lower_example (hdk : d ≤ k) : Fits k d (example₂ k d) Prod.fst ∧
    ∀ n, (joined (example₂ k d) Prod.fst).Colorable n → max k (2 * d) ≤ n := by
  refine ⟨⟨fun v => ?_, fun i => ?_⟩, fun n hn => max_le ?_ ?_⟩
  · have sub : univ.filter ((example₂ k d).Adj v) ⊆
        (univ : Finset (Fin d)).image fun j => (v.1 + 1, Fin.castLE hdk j) := by
      intro w hw
      obtain ⟨h1, -, h2⟩ := (mem_filter.1 hw).2
      refine mem_image.2 ⟨⟨w.2, h2⟩, mem_univ _, Prod.ext ?_ rfl⟩
      have := v.1.2; have := w.1.2
      show v.1 + 1 = w.1
      generalize v.1 = a at *
      generalize w.1 = b at *
      fin_cases a <;> fin_cases b <;> simp_all
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · refine (card_le_card (t := univ.image fun j : Fin k => (i, j)) fun v hv => ?_).trans
      (card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin]))
    have hv : v.1 = i := by simpa using hv
    exact mem_image.2 ⟨v.2, mem_univ _, Prod.ext hv.symm rfl⟩
  · have cl : (joined (example₂ k d) Prod.fst).IsClique
        ((univ.image fun j : Fin k => ((0 : Fin 2), j) : Finset (Fin 2 × Fin k)) : Set _) := by
      intro a ha b hb hne
      obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      exact ⟨hne, .inr rfl⟩
    have := cl.card_le_of_colorable hn
    rwa [card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).2, card_univ,
      Fintype.card_fin] at this
  · have cl : (joined (example₂ k d) Prod.fst).IsClique
        ((univ.image fun p : Fin 2 × Fin d => (p.1, Fin.castLE hdk p.2) :
          Finset (Fin 2 × Fin k)) : Set _) := by
      intro a ha b hb hne
      obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      refine ⟨hne, ?_⟩
      by_cases h : i.1 = j.1
      · exact .inr h
      · exact .inl ⟨h, i.2.2, j.2.2⟩
    have := cl.card_le_of_colorable hn
    rwa [card_image_of_injective _ fun i j h => ?_, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at this
    exact Prod.ext (Prod.ext_iff.1 h).1 (Fin.castLE_injective hdk (Prod.ext_iff.1 h).2)

/-- The lower bound for `F`. -/
theorem le_F (hdk : d ≤ k) : max k (2 * d) ≤ F k d :=
  (lower_example hdk).2 _ (F_le_iff.1 le_rfl _ _ _ _ (lower_example hdk).1)

end Values

end
end StrongColorability
