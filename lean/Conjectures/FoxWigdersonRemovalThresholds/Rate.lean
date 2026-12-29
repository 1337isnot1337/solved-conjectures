import Conjectures.FoxWigdersonRemovalThresholds.Defs
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Rates in removal lemmas

A graph `H` has the rate `f` at `γ` if every graph with minimum degree at least `γ n` that cannot be
made `H`-free by deleting `ε n²` edges contains at least `f ε n^h` copies of `H`. The sets defining
the removal thresholds are described by rates, and the definition of the polynomial removal threshold
with edge-disjoint copies gives the same number.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph PolynomialRemovalThresholdsDense

section Remove

variable {W V V' : Type*} {H : SimpleGraph W} {G : SimpleGraph V}

theorem CanRemove.mono {t t' : ℝ} (h : CanRemove H G t) (ht : t ≤ t') : CanRemove H G t' :=
  let ⟨G', h1, h2, h3⟩ := h
  ⟨G', h1, h2, h3.trans ht⟩

theorem canRemove_of_free (h : H.Free G) {t : ℝ} (ht : 0 ≤ t) : CanRemove H G t :=
  ⟨G, le_rfl, h, by simpa using ht⟩

theorem CanRemove.of_iso {G' : SimpleGraph V'} (e : G ≃g G') {t : ℝ} (h : CanRemove H G t) :
    CanRemove H G' t := by
  obtain ⟨K, h1, h2, h3⟩ := h
  refine ⟨K.comap e.symm, fun a b hab => e.symm.map_adj_iff.1 (h1 hab), ?_, ?_⟩
  · exact fun h => h2 (h.trans ⟨(Iso.comap e.symm.toEquiv K).toCopy⟩)
  · refine le_trans (le_of_eq ?_) h3
    have h4 : G'.edgeSet \ (K.comap e.symm).edgeSet = Sym2.map e '' (G.edgeSet \ K.edgeSet) := by
      ext z
      constructor
      · rintro ⟨h5, h6⟩
        refine ⟨Sym2.map e.symm z, ⟨?_, fun h7 => h6 ?_⟩, by simp [Sym2.map_map]⟩
        · induction z with
          | h a b => exact e.symm.map_adj_iff.2 h5
        · induction z with
          | h a b => exact h7
      · rintro ⟨z, ⟨h5, h6⟩, rfl⟩
        induction z with
        | h a b =>
          refine ⟨e.map_adj_iff.2 h5, fun h7 => h6 ?_⟩
          have h8 : K.Adj (e.symm (e a)) (e.symm (e b)) := h7
          rwa [e.symm_apply_apply, e.symm_apply_apply] at h8
    rw [h4, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

theorem labelledCopyCount_congr [Fintype W] [Fintype V] [Fintype V'] {G' : SimpleGraph V'}
    (e : G ≃g G') : G.labelledCopyCount H = G'.labelledCopyCount H := by
  rw [labelledCopyCount_eq, labelledCopyCount_eq]
  exact Nat.card_congr ⟨fun f => e.toCopy.comp f, fun f => e.symm.toCopy.comp f,
    fun f => by ext x; exact e.symm_apply_apply _, fun f => by ext x; exact e.apply_symm_apply _⟩

theorem one_le_copies [Fintype W] [Fintype V] {t : ℝ} (ht : 0 ≤ t) (h : ¬ CanRemove H G t) :
    1 ≤ G.labelledCopyCount H := by
  have h1 : H ⊑ G := by
    by_contra h'
    exact h (canRemove_of_free h' ht)
  obtain ⟨f⟩ := h1
  rw [labelledCopyCount_eq]
  have : Nonempty (Copy H G) := ⟨f⟩
  have : Finite (Copy H G) := DFunLike.finite _
  exact Nat.card_pos

end Remove

variable {W : Type*} [Fintype W] {H : SimpleGraph W} {γ : ℝ}

/-- Every graph with minimum degree at least `γ n` that cannot be made `H`-free by deleting `ε n²`
edges contains at least `f ε n^h` copies of `H`. -/
def HasRate (H : SimpleGraph W) (γ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < 1 → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    γ * Fintype.card V ≤ G.minDegree → ¬ CanRemove H G (ε * (Fintype.card V : ℝ) ^ 2) →
      f ε * (Fintype.card V : ℝ) ^ Fintype.card W ≤ G.labelledCopyCount H

theorem HasRate.mono {f g : ℝ → ℝ} (h : HasRate H γ f) (hfg : ∀ ε, 0 < ε → ε < 1 → g ε ≤ f ε) :
    HasRate H γ g := fun ε h0 h1 V _ G _ h2 h3 =>
  (mul_le_mul_of_nonneg_right (hfg ε h0 h1) (by positivity)).trans (h ε h0 h1 V G h2 h3)

theorem HasRate.mono_left {γ' : ℝ} {f : ℝ → ℝ} (h : HasRate H γ f) (hγ : γ ≤ γ') :
    HasRate H γ' f := fun ε h0 h1 V _ G _ h2 h3 =>
  h ε h0 h1 V G (le_trans (by gcongr) h2) h3

theorem zero_mem_fwSet {ε : ℝ} (hε : 0 < ε) : (0 : ℝ) ∈ fwSet ε H γ := by
  refine ⟨le_rfl, zero_le_one, fun n G _ h => ?_⟩
  by_contra h1
  have := one_le_copies (by positivity) h1
  rw [zero_mul] at h
  have h2 : (1 : ℝ) ≤ G.labelledCopyCount H := by exact_mod_cast this
  linarith

/-- Lower bounds for `δ(ε, H; γ)` give many copies. -/
theorem hasRate_of_density {f : ℝ → ℝ} (hf : ∀ ε, 0 < ε → ε < 1 → 0 < f ε)
    (h : ∀ ε, 0 < ε → ε < 1 → f ε ≤ fwDensity ε H γ) : HasRate H γ fun ε => f ε / 2 := by
  classical
  intro ε h0 h1 V _ G inst h2 h3
  by_contra! hlt
  have hlt₀ : f ε / 2 < fwDensity ε H γ := by linarith [hf ε h0 h1, h ε h0 h1]
  obtain ⟨δ, hδ, hlt'⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_fwSet h0⟩ hlt₀
  let e := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let i : G' ≃g G := Iso.comap e.symm G
  refine h3 ((hδ.2.2 (Fintype.card V) G' ?_ ?_).of_iso i)
  · refine h2.trans (le_of_eq ?_)
    norm_cast
    convert i.minDegree_eq.symm
  · rw [labelledCopyCount_congr i]
    refine hlt.le.trans ?_
    gcongr

/-- Many copies give lower bounds for `δ(ε, H; γ)`. -/
theorem HasRate.density {f : ℝ → ℝ} (h : HasRate H γ f) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hf : 0 < f ε) (hf1 : f ε ≤ 1) : f ε / 2 ≤ fwDensity ε H γ := by
  classical
  refine le_csSup ⟨1, fun δ h => h.2.1⟩ ⟨by linarith, by linarith, fun n G h2 h3 => ?_⟩
  by_contra h4
  have h5 := h ε h0 h1 (Fin n) G (by simpa using h2) (by simpa using h4)
  rw [Fintype.card_fin] at h5
  have h6 : (n : ℝ) ^ Fintype.card W ≤ 0 := by
    have := h5.trans h3
    by_contra! h7
    nlinarith
  have h7 : n = 0 ∧ Fintype.card W ≠ 0 := by
    have : (n : ℝ) ^ Fintype.card W = 0 := le_antisymm h6 (by positivity)
    simpa using this
  obtain ⟨rfl, h8⟩ := h7
  refine h4 (canRemove_of_free ?_ (by positivity))
  rintro ⟨f⟩
  obtain ⟨w⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h8)
  exact (f w).elim0

theorem mem_linRemovalSet_iff : γ ∈ linRemovalSet H ↔
    0 ≤ γ ∧ γ ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ HasRate H γ fun ε => c * ε := by
  constructor
  · rintro ⟨h0, h1, μ, hμ, h⟩
    refine ⟨h0, h1, μ / 2, by positivity, ?_⟩
    exact (hasRate_of_density (f := fun ε => μ * ε) (fun ε h0 _ => by positivity) h).mono
      fun ε _ _ => by linarith
  · rintro ⟨h0, h1, c, hc, h⟩
    refine ⟨h0, h1, min c 1 / 2, by positivity, fun ε h2 h3 => ?_⟩
    have h4 : HasRate H γ fun ε => min c 1 * ε := h.mono fun ε h _ => by
      gcongr; exact min_le_left _ _
    have := h4.density h2 h3 (by positivity) (by
      calc min c 1 * ε ≤ 1 * 1 := by gcongr; exact min_le_right _ _
        _ = 1 := one_mul 1)
    linarith

theorem mem_fwPolyRemovalSet_iff : γ ∈ fwPolyRemovalSet H ↔
    0 ≤ γ ∧ γ ≤ 1 ∧ ∃ μ : ℝ, 0 < μ ∧ HasRate H γ fun ε => μ * ε ^ (1 / μ) := by
  have key : ∀ μ ε : ℝ, 0 < μ → 0 < ε → ε < 1 →
      μ / 2 * ε ^ (1 / (μ / 2)) ≤ μ * ε ^ (1 / μ) / 2 := by
    intro μ ε hμ h0 h1
    have : ε ^ (1 / (μ / 2)) ≤ ε ^ (1 / μ) :=
      Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by gcongr; linarith)
    calc _ ≤ μ / 2 * ε ^ (1 / μ) := by gcongr
      _ = _ := by ring
  constructor
  · rintro ⟨h0, h1, μ, hμ, h⟩
    exact ⟨h0, h1, μ / 2, by positivity,
      (hasRate_of_density (f := fun ε => μ * ε ^ (1 / μ)) (fun ε h0 _ => by positivity) h).mono
        fun ε h h' => key μ ε hμ h h'⟩
  · rintro ⟨h0, h1, c, hc, h⟩
    set ν := min c 1 with hν
    have hν0 : 0 < ν := by positivity
    have h4 : HasRate H γ fun ε => ν * ε ^ (1 / ν) := h.mono fun ε h h' => by
      have : ε ^ (1 / ν) ≤ ε ^ (1 / c) :=
        Real.rpow_le_rpow_of_exponent_ge h h'.le (by gcongr; exact min_le_left _ _)
      gcongr
      exact min_le_left _ _
    refine ⟨h0, h1, ν / 2, by positivity, fun ε h2 h3 => ?_⟩
    refine (key ν ε hν0 h2 h3).trans (h4.density h2 h3 (by positivity) ?_)
    calc ν * ε ^ (1 / ν) ≤ 1 * 1 := by
          gcongr
          · exact min_le_right _ _
          · exact Real.rpow_le_one h2.le h3.le (by positivity)
      _ = 1 := one_mul 1

/-- Rates `a ε^b` are polynomial rates. -/
theorem hasRate_poly {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : HasRate H γ fun ε => a * ε ^ b) :
    ∃ μ : ℝ, 0 < μ ∧ HasRate H γ fun ε => μ * ε ^ (1 / μ) := by
  refine ⟨min a (1 / b), by positivity, h.mono fun ε h0 h1 => ?_⟩
  have h2 : ε ^ (1 / min a (1 / b)) ≤ ε ^ b := by
    refine Real.rpow_le_rpow_of_exponent_ge h0 h1.le ?_
    rw [le_one_div hb (by positivity)]
    exact min_le_right _ _
  gcongr
  exact min_le_left _ _

/-! ## Edge-disjoint copies -/

omit [Fintype W] in
theorem not_canRemove_of_disjointCopies {V : Type*} [Finite V] {G : SimpleGraph V} {s t : ℝ}
    (h : HasDisjointCopies H G s) (ht : t < s) : ¬ CanRemove H G t := by
  rintro ⟨G', h1, h2, h3⟩
  obtain ⟨C, hC, hs⟩ := h
  have h4 : ∀ f : Copy H G, ∃ e ∈ copyEdges f, e ∈ G.edgeSet \ G'.edgeSet := by
    intro f
    by_contra! h5
    refine h2 ⟨⟨⟨f, fun {u v} huv => ?_⟩, f.injective⟩⟩
    have h6 : s(f u, f v) ∈ copyEdges f := ⟨s(u, v), huv, rfl⟩
    by_contra h7
    exact h5 _ h6 ⟨f.toHom.map_adj huv, h7⟩
  choose e he1 he2 using h4
  have h5 : (C : Set (Copy H G)).ncard ≤ (G.edgeSet \ G'.edgeSet).ncard := by
    refine Set.ncard_le_ncard_of_injOn e (fun f _ => he2 f) (fun f hf g hg hfg => ?_)
      (Set.toFinite _)
    by_contra hne
    exact Set.disjoint_left.1 (hC hf hg hne) (he1 f) (hfg ▸ he1 g)
  rw [Set.ncard_coe_finset] at h5
  have h6 : (C.card : ℝ) ≤ (G.edgeSet \ G'.edgeSet).ncard := by exact_mod_cast h5
  linarith

theorem exists_disjointCopies {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℝ}
    (hE : ∃ u v, H.Adj u v) (h : ¬ CanRemove H G t) :
    HasDisjointCopies H G (t / H.edgeSet.ncard) := by
  classical
  have : Finite (Copy H G) := DFunLike.finite _
  have : Fintype (Copy H G) := Fintype.ofFinite _
  obtain ⟨u, v, huv⟩ := hE
  have hpos : (0 : ℝ) < H.edgeSet.ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨s(u, v), huv⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image
    (univ.filter fun C : Finset (Copy H G) => (C : Set (Copy H G)).PairwiseDisjoint copyEdges) card
    ⟨∅, by simp⟩
  have hC' := (mem_filter.1 hC).2
  refine ⟨C, hC', ?_⟩
  by_contra! hlt
  rw [lt_div_iff₀ hpos] at hlt
  refine h ⟨G.deleteEdges (⋃ f ∈ C, copyEdges f), deleteEdges_le _, ?_, ?_⟩
  · rintro ⟨g⟩
    let g' : Copy H G := ⟨⟨g, fun {a b} hab => deleteEdges_le _ (g.toHom.map_adj hab)⟩, g.injective⟩
    have h1 : ∀ f ∈ C, Disjoint (copyEdges g') (copyEdges f) := by
      intro f hf
      rw [Set.disjoint_left]
      rintro _ ⟨e, he, rfl⟩ h2
      induction e with
      | h a b =>
        have h3 := g.toHom.map_adj he
        rw [deleteEdges_adj] at h3
        exact h3.2 (Set.mem_biUnion hf h2)
    have h2 : g' ∉ C := fun hg => Set.disjoint_left.1 (h1 g' hg)
      (⟨s(u, v), huv, rfl⟩ : _ ∈ copyEdges g') ⟨s(u, v), huv, rfl⟩
    have h3 := hmax (insert g' C) (mem_filter.2 ⟨mem_univ _, by
      rw [coe_insert]
      exact hC'.insert fun f hf _ => h1 f hf⟩)
    rw [card_insert_of_notMem h2] at h3
    omega
  · have h1 : G.edgeSet \ (G.deleteEdges (⋃ f ∈ C, copyEdges f)).edgeSet ⊆
        ⋃ f ∈ C, copyEdges f := by
      rw [edgeSet_deleteEdges, Set.sdiff_sdiff_right_self]
      exact Set.inter_subset_right
    have h2 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Finset.set_ncard_biUnion_le C _)
    have h3 : ∑ f ∈ C, (copyEdges f).ncard ≤ C.card * H.edgeSet.ncard := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun f _ => Set.ncard_image_le (Set.toFinite _)
    refine le_trans ?_ hlt.le
    exact_mod_cast h2.trans h3

/-- The definition with edge-disjoint copies gives the same set. -/
theorem fwPolyRemovalSet_eq (hE : ∃ u v, H.Adj u v) : fwPolyRemovalSet H = polyRemovalSet H := by
  classical
  have hW : Fintype.card W ≠ 0 := by
    obtain ⟨u, -⟩ := hE
    exact (Fintype.card_pos_iff.2 ⟨u⟩).ne'
  ext γ
  rw [mem_fwPolyRemovalSet_iff]
  refine and_congr_right fun h0 => and_congr_right fun h1 => ⟨?_, ?_⟩
  · rintro ⟨μ, hμ, h⟩
    set a := min (μ * (1 / 2) ^ (1 / μ)) 1 with ha
    have ha0 : 0 < a := by positivity
    refine ⟨min a μ, by positivity, fun ε h2 h3 => ?_⟩
    have h4 : min a μ * ε ^ (1 / min a μ) ≤ a * ε ^ (1 / μ) := by
      have : ε ^ (1 / min a μ) ≤ ε ^ (1 / μ) :=
        Real.rpow_le_rpow_of_exponent_ge h2 h3 (by gcongr; exact min_le_right _ _)
      gcongr
      exact min_le_left _ _
    refine h4.trans ((isGreatest_removalDensity ε H γ).2 ⟨by positivity, ?_, fun n G h5 h6 => ?_⟩)
    · calc a * ε ^ (1 / μ) ≤ 1 * 1 := by
            gcongr
            · exact min_le_right _ _
            · exact Real.rpow_le_one h2.le h3 (by positivity)
        _ = 1 := one_mul 1
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.cast_zero, zero_pow hW, mul_zero]; exact Nat.cast_nonneg _
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h7 := h (ε / 2) (by positivity) (by linarith) (Fin n) G (by simpa using h5) (by
        rw [Fintype.card_fin]
        refine not_canRemove_of_disjointCopies h6 ?_
        gcongr
        linarith)
      rw [Fintype.card_fin] at h7
      refine le_trans ?_ h7
      gcongr
      beta_reduce
      rw [show ε / 2 = 1 / 2 * ε by ring, Real.mul_rpow (by norm_num) h2.le, ← mul_assoc]
      gcongr
      exact min_le_left _ _
  · rintro ⟨μ, hμ, h⟩
    have hpos : (0 : ℝ) < H.edgeSet.ncard := by
      obtain ⟨u, v, huv⟩ := hE
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨s(u, v), huv⟩
    have hpos' : (1 : ℝ) ≤ H.edgeSet.ncard := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hpos.ne')
    refine hasRate_poly (a := μ * (1 / H.edgeSet.ncard) ^ (1 / μ)) (b := 1 / μ) (by positivity)
      (by positivity) fun ε h2 h3 V _ G inst h4 h5 => ?_
    have h6 := exists_disjointCopies hE h5
    rw [mul_div_right_comm] at h6
    have h7 := removalDensity_mul_le (γ := γ) G (by convert h4) h6
    refine le_trans ?_ h7
    gcongr
    refine le_trans (le_of_eq ?_) (h (ε / H.edgeSet.ncard) (by positivity)
      (div_le_one_of_le₀ (by linarith) hpos.le))
    rw [show ε / (H.edgeSet.ncard : ℝ) = 1 / H.edgeSet.ncard * ε by ring,
      Real.mul_rpow (by positivity) h2.le, ← mul_assoc]

/-- The polynomial removal threshold of Fox and Wigderson is the one of Gishboliner, Jin and
Sudakov. -/
theorem fwPolyRemovalThreshold_eq (hE : ∃ u v, H.Adj u v) :
    fwPolyRemovalThreshold H = polyRemovalThreshold H := by
  rw [fwPolyRemovalThreshold, fwPolyRemovalSet_eq hE, polyRemovalThreshold]

theorem polyRemovalThreshold_nonneg (H : SimpleGraph W) : 0 ≤ polyRemovalThreshold H :=
  le_csInf ⟨1, one_mem_polyRemovalSet H⟩ fun _ h => h.1

theorem polyRemovalThreshold_le_of_rate (hE : ∃ u v, H.Adj u v) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : HasRate H γ fun ε => a * ε ^ b) : polyRemovalThreshold H ≤ γ := by
  refine csInf_le ⟨0, fun _ h => h.1⟩ ?_
  rw [← fwPolyRemovalSet_eq hE, mem_fwPolyRemovalSet_iff]
  exact ⟨h0, h1, hasRate_poly ha hb h⟩

theorem exists_polyRate_of_lt (hE : ∃ u v, H.Adj u v) (h : polyRemovalThreshold H < γ) :
    0 < γ ∧ ∃ μ : ℝ, 0 < μ ∧ HasRate H γ fun ε => μ * ε ^ (1 / μ) := by
  refine ⟨(polyRemovalThreshold_nonneg H).trans_lt h, ?_⟩
  obtain ⟨γ', hγ', hlt⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_polyRemovalSet H⟩ h
  rw [← fwPolyRemovalSet_eq hE, mem_fwPolyRemovalSet_iff] at hγ'
  obtain ⟨-, -, μ, hμ, h'⟩ := hγ'
  exact ⟨μ, hμ, h'.mono_left hlt.le⟩

/-! ## The chromatic threshold -/

theorem chromBounded_one {W : Type} (H : SimpleGraph W) : ChromBounded H 1 := by
  classical
  refine ⟨0, fun V _ G _ _ h => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact .of_isEmpty _
  · have h6 : G.minDegree < Fintype.card V :=
      (G.minDegree_le_degree (Classical.arbitrary V)).trans_lt (G.degree_lt_card_verts _)
    rw [one_mul] at h
    exact absurd (by exact_mod_cast h) (not_le.2 h6)

theorem chromaticThreshold_nonneg {W : Type} (H : SimpleGraph W) : 0 ≤ chromaticThreshold H :=
  le_csInf (s := {γ | 0 ≤ γ ∧ ChromBounded H γ}) ⟨1, zero_le_one, chromBounded_one H⟩ fun _ h => h.1

theorem exists_chromBounded_of_lt {W : Type} {H : SimpleGraph W} {γ : ℝ}
    (h : chromaticThreshold H < γ) : 0 < γ ∧ ChromBounded H γ := by
  refine ⟨(chromaticThreshold_nonneg H).trans_lt h, ?_⟩
  obtain ⟨γ', ⟨-, C, hC⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {γ | 0 ≤ γ ∧ ChromBounded H γ})
    ⟨1, zero_le_one, chromBounded_one H⟩ h
  exact ⟨C, fun V _ G _ hG hd => hC V G hG (le_trans (by gcongr) hd)⟩

/-! ## Bounds for the linear removal threshold -/

theorem one_mem_linRemovalSet (H : SimpleGraph W) : (1 : ℝ) ∈ linRemovalSet H := by
  classical
  refine mem_linRemovalSet_iff.2 ⟨zero_le_one, le_rfl, 1, one_pos, fun ε h0 h1 V _ G _ h2 h3 => ?_⟩
  have h4 : (1 : ℝ) ≤ G.labelledCopyCount H := by
    exact_mod_cast one_le_copies (by positivity) h3
  have h5 : Fintype.card V = 0 := by
    by_contra h5
    have : Nonempty V := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h5)
    have h6 : G.minDegree < Fintype.card V :=
      (G.minDegree_le_degree (Classical.arbitrary V)).trans_lt (G.degree_lt_card_verts _)
    rw [one_mul] at h2
    exact absurd (by exact_mod_cast h2) (not_le.2 h6)
  refine le_trans ?_ h4
  beta_reduce
  rw [h5, one_mul, Nat.cast_zero]
  calc ε * (0 : ℝ) ^ Fintype.card W ≤ 1 * 1 := by
        gcongr
        exact pow_le_one₀ le_rfl zero_le_one
    _ = 1 := one_mul 1

theorem linRemovalThreshold_le {c : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hc : 0 < c)
    (h : HasRate H γ fun ε => c * ε) : linRemovalThreshold H ≤ γ :=
  csInf_le ⟨0, fun _ h => h.1⟩ (mem_linRemovalSet_iff.2 ⟨h0, h1, c, hc, h⟩)

theorem le_linRemovalThreshold {ρ : ℝ} (h : ∀ γ, 0 ≤ γ → γ < ρ → ∀ c, 0 < c →
    ¬ HasRate H γ fun ε => c * ε) : ρ ≤ linRemovalThreshold H := by
  refine le_csInf ⟨1, one_mem_linRemovalSet H⟩ fun γ hγ => ?_
  obtain ⟨h0, -, c, hc, h'⟩ := mem_linRemovalSet_iff.1 hγ
  by_contra! hlt
  exact h γ h0 hlt c hc h'

theorem linRemovalThreshold_nonneg (H : SimpleGraph W) : 0 ≤ linRemovalThreshold H :=
  le_csInf ⟨1, one_mem_linRemovalSet H⟩ fun _ h => h.1

theorem linRemovalThreshold_le_one (H : SimpleGraph W) : linRemovalThreshold H ≤ 1 :=
  csInf_le ⟨0, fun _ h => h.1⟩ (one_mem_linRemovalSet H)

theorem exists_rate_of_lt (h : linRemovalThreshold H < γ) :
    ∃ c : ℝ, 0 < c ∧ HasRate H γ fun ε => c * ε := by
  obtain ⟨γ', hγ', hlt⟩ := exists_lt_of_csInf_lt ⟨1, one_mem_linRemovalSet H⟩ h
  obtain ⟨-, -, c, hc, h'⟩ := mem_linRemovalSet_iff.1 hγ'
  exact ⟨c, hc, h'.mono_left hlt.le⟩

end FoxWigdersonRemovalThresholds
