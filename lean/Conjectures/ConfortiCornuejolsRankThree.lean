import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The replication conjecture in rank three: partial results

Formalization of `results/conforti-cornuejols-rank-three/PROOF.md`.

A clutter of rank at most three with the packing property has the max-flow
min-cut property if (1) some at most three vertices meet every triple, or
(2) every link has matching number at most three, or (3) there are at most
fifteen vertices.  These theorems are conditional on the published theorem
(from Lehman's theorem; see Cornuéjols, Guenin and Margot, *The packing
property*) that the packing property implies idealness, which appears as the
explicit hypothesis `PackingImpliesIdeal V`.
`exists_witness_of_not_mfmc` is the general reduction: a failure yields a linear
family of triples (`IsWitness`).  The unrestricted conjecture, and its rank-three
case, are not proved here.
-/

namespace ConfortiCornuejolsRankThree

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Definitions -/

/-- No edge is contained in another one. -/
def IsClutter (H : Finset (Finset V)) : Prop := ∀ E ∈ H, ∀ F ∈ H, E ⊆ F → E = F

/-- Every edge has at most three vertices. -/
def RankLeThree (H : Finset (Finset V)) : Prop := ∀ E ∈ H, E.card ≤ 3

/-- `B` meets every edge. -/
def IsCover (H : Finset (Finset V)) (B : Finset V) : Prop := ∀ E ∈ H, (E ∩ B).Nonempty

/-- The total weight of a set of vertices. -/
def wt (w : V → ℕ) (B : Finset V) : ℕ := ∑ v ∈ B, w v

/-- The number of members, with repetition, of `P` through `v`. -/
def load (P : Multiset (Finset V)) (v : V) : ℕ := P.countP (fun E => v ∈ E)

/-- A packing: edges with repetition whose vertex loads are at most `w`. -/
def IsPacking (H : Finset (Finset V)) (w : V → ℕ) (P : Multiset (Finset V)) : Prop :=
  (∀ E ∈ P, E ∈ H) ∧ ∀ v, load P v ≤ w v

/-- `t` is the minimum weight of a cover.  No `t` exists if `∅ ∈ H`. -/
def IsCoverNumber (H : Finset (Finset V)) (w : V → ℕ) (t : ℕ) : Prop :=
  (∃ B, IsCover H B ∧ wt w B = t) ∧ ∀ B, IsCover H B → t ≤ wt w B

/-- The max-flow min-cut property: at all capacities the minimum cover weight is attained
by a packing. -/
def IsMFMC (H : Finset (Finset V)) : Prop :=
  ∀ w t, IsCoverNumber H w t → ∃ P, IsPacking H w P ∧ Multiset.card P = t

/-- The edges avoiding `D`, with `C` removed from each. -/
def rawMinor (H : Finset (Finset V)) (D C : Finset V) : Finset (Finset V) :=
  (H.filter (fun E => Disjoint E D)).image (fun E => E \ C)

/-- The inclusion-minimal members of a family. -/
def minimals (A : Finset (Finset V)) : Finset (Finset V) :=
  A.filter (fun E => ∀ F ∈ A, F ⊆ E → F = E)

/-- The minor obtained by deleting `D` and contracting `C`. -/
def minor (H : Finset (Finset V)) (D C : Finset V) : Finset (Finset V) :=
  minimals (rawMinor H D C)

/-- The packing property: every minor has a packing as large as its covering number. -/
def HasPackingProperty (H : Finset (Finset V)) : Prop :=
  ∀ D C t, IsCoverNumber (minor H D C) (fun _ => 1) t →
    ∃ P, IsPacking (minor H D C) (fun _ => 1) P ∧ Multiset.card P = t

/-- A fractional packing. -/
def IsFracPacking (H : Finset (Finset V)) (w : V → ℕ) (y : Finset V → ℚ) : Prop :=
  (∀ E, 0 ≤ y E) ∧ ∀ v, ∑ E ∈ H with v ∈ E, y E ≤ w v

/-- Idealness, in its linear programming dual form: at all integer capacities some
fractional packing has value equal to the minimum cover weight. -/
def IsIdeal (H : Finset (Finset V)) : Prop :=
  ∀ w t, IsCoverNumber H w t → ∃ y, IsFracPacking H w y ∧ ∑ E ∈ H, y E = t

/-- The published theorem that the packing property implies idealness (a consequence
of Lehman's theorem; see Cornuéjols, Guenin and Margot), for clutters on `V`.  It is
used as a hypothesis and is not proved here. -/
def PackingImpliesIdeal (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ H : Finset (Finset V), IsClutter H → HasPackingProperty H → IsIdeal H

/-- Some `k` pairwise disjoint pairs form triples of `H` with `x`. -/
def HasLinkMatching (H : Finset (Finset V)) (x : V) (k : ℕ) : Prop :=
  ∃ M : Finset (Finset V), M.card = k ∧ (∀ p ∈ M, p.card = 2 ∧ x ∉ p ∧ insert x p ∈ H) ∧
    (M : Set (Finset V)).PairwiseDisjoint id

/-! ## Covering number, gaps -/

/-- The minimum cover weight (`0` if there is no cover). -/
noncomputable def tau (H : Finset (Finset V)) (w : V → ℕ) : ℕ :=
  sInf {k | ∃ B, IsCover H B ∧ wt w B = k}

/-- The minimum cover weight is not attained by packings. -/
def Gap (H : Finset (Finset V)) (w : V → ℕ) : Prop :=
  ¬ ∃ P, IsPacking H w P ∧ tau H w ≤ Multiset.card P

def total (w : V → ℕ) : ℕ := ∑ v, w v

omit [Fintype V] in
lemma tau_le {H : Finset (Finset V)} {w : V → ℕ} {B : Finset V} (h : IsCover H B) :
    tau H w ≤ wt w B := Nat.sInf_le ⟨B, h, rfl⟩

lemma isCover_univ {H : Finset (Finset V)} (h : ∅ ∉ H) : IsCover H univ := by
  intro E hE
  rw [inter_univ, nonempty_iff_ne_empty]
  rintro rfl
  exact h hE

lemma isCoverNumber_tau {H : Finset (Finset V)} (h : ∅ ∉ H) (w : V → ℕ) :
    IsCoverNumber H w (tau H w) := by
  have hne : {k | ∃ B, IsCover H B ∧ wt w B = k}.Nonempty := ⟨_, univ, isCover_univ h, rfl⟩
  exact ⟨Nat.sInf_mem hne, fun B hB => tau_le hB⟩

lemma le_tau {H : Finset (Finset V)} (h : ∅ ∉ H) {w : V → ℕ} {k : ℕ}
    (hk : ∀ B, IsCover H B → k ≤ wt w B) : k ≤ tau H w := by
  obtain ⟨B, hB, e⟩ := (isCoverNumber_tau h w).1
  exact e ▸ hk B hB

omit [Fintype V] in
lemma tau_eq_of_isCoverNumber {H : Finset (Finset V)} {w : V → ℕ} {t : ℕ}
    (h : IsCoverNumber H w t) : tau H w = t := by
  obtain ⟨⟨B, hB, e⟩, hmin⟩ := h
  refine le_antisymm (e ▸ tau_le hB) (le_csInf ⟨t, B, hB, e⟩ ?_)
  rintro k ⟨B', hB', rfl⟩
  exact hmin B' hB'

omit [Fintype V] in
lemma gap_tau_pos {H : Finset (Finset V)} {w : V → ℕ} (h : Gap H w) : 0 < tau H w := by
  by_contra h0
  exact h ⟨0, ⟨by simp, by simp [load]⟩, by simp; omega⟩

omit [Fintype V] in
lemma gap_empty_notMem {H : Finset (Finset V)} {w : V → ℕ} (h : Gap H w) : ∅ ∉ H := by
  intro he
  have : tau H w = 0 := by
    have : {k | ∃ B, IsCover H B ∧ wt w B = k} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro k ⟨B, hB, -⟩
      simpa using hB ∅ he
    simp [tau, this]
  have := gap_tau_pos h
  omega

omit [Fintype V] [DecidableEq V] in
lemma exists_le_card_eq {P : Multiset (Finset V)} {k : ℕ} (h : k ≤ Multiset.card P) :
    ∃ Q ≤ P, Multiset.card Q = k := by
  induction P using Multiset.induction_on generalizing k with
  | empty => exact ⟨0, le_rfl, by simp at h ⊢; omega⟩
  | cons a P ih =>
    rcases k with _ | k
    · exact ⟨0, Multiset.zero_le _, rfl⟩
    · obtain ⟨Q, hQ, hc⟩ := ih (k := k) (by simpa using h)
      exact ⟨a ::ₘ Q, Multiset.cons_le_cons _ hQ, by simp [hc]⟩

omit [Fintype V] in
lemma IsPacking.exact {H : Finset (Finset V)} {w : V → ℕ} {P : Multiset (Finset V)}
    (h : IsPacking H w P) {k : ℕ} (hk : k ≤ Multiset.card P) :
    ∃ Q, IsPacking H w Q ∧ Multiset.card Q = k := by
  obtain ⟨Q, hQ, hc⟩ := exists_le_card_eq hk
  exact ⟨Q, ⟨fun E hE => h.1 E (Multiset.mem_of_le hQ hE),
    fun v => le_trans (Multiset.countP_le_of_le _ hQ) (h.2 v)⟩, hc⟩

omit [Fintype V] in
lemma mfmc_of_no_gap {H : Finset (Finset V)} (h : ∀ w, ¬ Gap H w) : IsMFMC H := by
  intro w t ht
  have h' := not_not.mp (h w)
  obtain ⟨P, hP, hc⟩ := h'
  rw [tau_eq_of_isCoverNumber ht] at hc
  exact hP.exact hc

/-! ## Double counting -/

omit [Fintype V] in
lemma sum_load (P : Multiset (Finset V)) (B : Finset V) :
    ∑ v ∈ B, load P v = (P.map (fun E => (E ∩ B).card)).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [load]
  | cons E P ih =>
    have : ∀ v, load (E ::ₘ P) v = load P v + if v ∈ E then 1 else 0 := by
      intro v; simp [load, Multiset.countP_cons]
    simp only [this, sum_add_distrib, ih, Multiset.map_cons, Multiset.sum_cons]
    rw [sum_boole, filter_mem_eq_inter, inter_comm, add_comm]
    simp

omit [Fintype V] [DecidableEq V] in
lemma card_le_sum_map {P : Multiset (Finset V)} {f : Finset V → ℕ} (h : ∀ E ∈ P, 1 ≤ f E) :
    Multiset.card P ≤ (P.map f).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons E P ih =>
    have h1 := h E (Multiset.mem_cons_self _ _)
    have h2 := ih (fun F hF => h F (Multiset.mem_cons_of_mem hF))
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega

omit [Fintype V] [DecidableEq V] in
/-- A lower bound on a sum in which one term is singled out. -/
lemma add_card_le_sum_map {P : Multiset (Finset V)} {f : Finset V → ℕ} (h : ∀ E ∈ P, 1 ≤ f E)
    {E : Finset V} (hE : E ∈ P) : f E + Multiset.card P ≤ (P.map f).sum + 1 := by
  obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem hE
  have := card_le_sum_map (P := Q) (f := f) (fun F hF => h F (Multiset.mem_cons_of_mem hF))
  simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
  omega

omit [Fintype V] in
lemma saturate {P : Multiset (Finset V)} {w : V → ℕ} {B : Finset V}
    (hcov : ∀ E ∈ P, (E ∩ B).Nonempty) (hload : ∀ v ∈ B, load P v ≤ w v)
    (hw : wt w B ≤ Multiset.card P) :
    (∀ v ∈ B, load P v = w v) ∧ (∀ E ∈ P, (E ∩ B).card = 1) ∧ wt w B = Multiset.card P := by
  have h1 : ∀ E ∈ P, 1 ≤ (E ∩ B).card := fun E hE => (hcov E hE).card_pos
  have h2 := card_le_sum_map h1
  rw [← sum_load] at h2
  have h3 : ∑ v ∈ B, load P v ≤ wt w B := sum_le_sum hload
  refine ⟨?_, ?_, by omega⟩
  · have : ∑ v ∈ B, load P v = ∑ v ∈ B, w v := by
      unfold wt at h3 hw; omega
    exact (sum_eq_sum_iff_of_le hload).mp this
  · intro E hE
    have h4 := add_card_le_sum_map h1 hE
    rw [← sum_load] at h4
    have := h1 E hE
    omega

omit [Fintype V] in
lemma sum_frac (H : Finset (Finset V)) (y : Finset V → ℚ) (B : Finset V) :
    ∑ v ∈ B, ∑ E ∈ H with v ∈ E, y E = ∑ E ∈ H, ((E ∩ B).card : ℚ) * y E := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, inter_comm]

omit [Fintype V] in
lemma frac_le {H : Finset (Finset V)} {w : V → ℕ} {y : Finset V → ℚ}
    (hy : IsFracPacking H w y) {B : Finset V} (hB : IsCover H B) :
    ∑ E ∈ H, y E ≤ (wt w B : ℚ) := by
  calc ∑ E ∈ H, y E ≤ ∑ E ∈ H, ((E ∩ B).card : ℚ) * y E := by
        refine sum_le_sum fun E hE => le_mul_of_one_le_left (hy.1 E) ?_
        exact_mod_cast (hB E hE).card_pos
    _ = ∑ v ∈ B, ∑ E ∈ H with v ∈ E, y E := (sum_frac H y B).symm
    _ ≤ ∑ v ∈ B, (w v : ℚ) := sum_le_sum fun v _ => hy.2 v
    _ = (wt w B : ℚ) := by simp [wt]

omit [Fintype V] in
lemma frac_saturate {H : Finset (Finset V)} {w : V → ℕ} {y : Finset V → ℚ}
    (hy : IsFracPacking H w y) {B : Finset V} (hB : IsCover H B)
    (h : (wt w B : ℚ) ≤ ∑ E ∈ H, y E) :
    (∀ v ∈ B, ∑ E ∈ H with v ∈ E, y E = w v) ∧ (∀ E ∈ H, y E ≠ 0 → (E ∩ B).card = 1) := by
  have h1 : ∀ E ∈ H, y E ≤ ((E ∩ B).card : ℚ) * y E := fun E hE =>
    le_mul_of_one_le_left (hy.1 E) (by exact_mod_cast (hB E hE).card_pos)
  have h2 := sum_le_sum h1
  have h3 : ∑ v ∈ B, ∑ E ∈ H with v ∈ E, y E ≤ ∑ v ∈ B, (w v : ℚ) := sum_le_sum fun v _ => hy.2 v
  have h4 : (wt w B : ℚ) = ∑ v ∈ B, (w v : ℚ) := by simp [wt]
  rw [sum_frac] at h3
  constructor
  · have : ∑ v ∈ B, ∑ E ∈ H with v ∈ E, y E = ∑ v ∈ B, (w v : ℚ) := by
      rw [sum_frac]; linarith
    exact (sum_eq_sum_iff_of_le fun v _ => hy.2 v).mp this
  · intro E hE hne
    have : ∑ E ∈ H, y E = ∑ E ∈ H, ((E ∩ B).card : ℚ) * y E := by linarith
    have h5 := (sum_eq_sum_iff_of_le h1).mp this E hE
    have : ((E ∩ B).card : ℚ) = 1 := by
      have : (((E ∩ B).card : ℚ) - 1) * y E = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hne
    exact_mod_cast this

/-! ## Minors -/

lemma mem_minimals {A : Finset (Finset V)} {E : Finset V} :
    E ∈ minimals A ↔ E ∈ A ∧ ∀ F ∈ A, F ⊆ E → F = E := by
  simp [minimals]

lemma exists_minimals_subset {A : Finset (Finset V)} {E : Finset V} (hE : E ∈ A) :
    ∃ F ∈ minimals A, F ⊆ E := by
  obtain ⟨F, hF, hmin⟩ := (A.filter (fun F => F ⊆ E)).exists_min_image card
    ⟨E, by simp [hE]⟩
  rw [mem_filter] at hF
  refine ⟨F, mem_minimals.mpr ⟨hF.1, fun G hG hGF => ?_⟩, hF.2⟩
  exact eq_of_subset_of_card_le hGF (hmin G (mem_filter.mpr ⟨hG, hGF.trans hF.2⟩))

lemma minimals_eq {A B : Finset (Finset V)} (h1 : A ⊆ B) (h2 : ∀ b ∈ B, ∃ a ∈ A, a ⊆ b) :
    minimals A = minimals B := by
  ext E
  simp only [mem_minimals]
  constructor
  · rintro ⟨hE, hm⟩
    refine ⟨h1 hE, fun F hF hFE => ?_⟩
    obtain ⟨a, ha, haF⟩ := h2 F hF
    have := hm a ha (haF.trans hFE)
    exact Subset.antisymm hFE (this ▸ haF)
  · rintro ⟨hE, hm⟩
    obtain ⟨a, ha, haE⟩ := h2 E hE
    have := hm a (h1 ha) haE
    exact ⟨this ▸ ha, fun F hF hFE => hm F (h1 hF) hFE⟩

omit [Fintype V] in
lemma mem_rawMinor {H : Finset (Finset V)} {D C F : Finset V} :
    F ∈ rawMinor H D C ↔ ∃ E ∈ H, Disjoint E D ∧ E \ C = F := by
  simp [rawMinor, and_assoc]

lemma minor_minor (H : Finset (Finset V)) (D₁ C₁ D₂ C₂ : Finset V) :
    minor (minor H D₁ C₁) D₂ C₂ = minor H (D₁ ∪ (D₂ \ C₁)) (C₁ ∪ C₂) := by
  refine minimals_eq (fun F hF => ?_) (fun b hb => ?_)
  · obtain ⟨F₁, hF₁, hd, rfl⟩ := mem_rawMinor.mp hF
    obtain ⟨E, hE, hd₁, rfl⟩ := mem_rawMinor.mp (mem_minimals.mp hF₁).1
    refine mem_rawMinor.mpr ⟨E, hE, disjoint_union_right.mpr ⟨hd₁, ?_⟩, ?_⟩
    · rw [disjoint_left] at hd ⊢
      intro a ha hc
      rw [mem_sdiff] at hc
      exact hd (mem_sdiff.mpr ⟨ha, hc.2⟩) hc.1
    · rw [sdiff_sdiff_left]; rfl
  · obtain ⟨E, hE, hd, rfl⟩ := mem_rawMinor.mp hb
    rw [disjoint_union_right] at hd
    obtain ⟨F, hF, hFs⟩ := exists_minimals_subset (A := rawMinor H D₁ C₁)
      (mem_rawMinor.mpr ⟨E, hE, hd.1, rfl⟩)
    refine ⟨F \ C₂, mem_rawMinor.mpr ⟨F, hF, ?_, rfl⟩, ?_⟩
    · rw [disjoint_left]
      intro a ha haD
      have := mem_sdiff.mp (hFs ha)
      exact disjoint_left.mp hd.2 this.1 (mem_sdiff.mpr ⟨haD, this.2⟩)
    · intro a ha
      rw [mem_sdiff] at ha
      have := mem_sdiff.mp (hFs ha.1)
      simp [this.1, this.2, ha.2]

lemma isClutter_minor (H : Finset (Finset V)) (D C : Finset V) : IsClutter (minor H D C) :=
  fun _E hE _F hF h => (mem_minimals.mp hF).2 _ (mem_minimals.mp hE).1 h

lemma rankLeThree_minor {H : Finset (Finset V)} (h : RankLeThree H) (D C : Finset V) :
    RankLeThree (minor H D C) := by
  intro F hF
  obtain ⟨E, hE, -, rfl⟩ := mem_rawMinor.mp (mem_minimals.mp hF).1
  exact le_trans (card_le_card sdiff_subset) (h E hE)

lemma packingProperty_minor {H : Finset (Finset V)} (h : HasPackingProperty H) (D C : Finset V) :
    HasPackingProperty (minor H D C) := by
  intro D' C' t ht
  rw [minor_minor] at ht ⊢
  exact h _ _ t ht

lemma minor_empty {H : Finset (Finset V)} (h : IsClutter H) (D : Finset V) :
    minor H D ∅ = H.filter (fun E => Disjoint E D) := by
  have e : rawMinor H D ∅ = H.filter (fun E => Disjoint E D) := by
    simp [rawMinor]
  rw [minor, e, minimals, filter_true_of_mem]
  intro E hE F hF hFE
  exact h F (mem_filter.mp hF).1 E (mem_filter.mp hE).1 hFE

lemma minor_empty_empty {H : Finset (Finset V)} (h : IsClutter H) : minor H ∅ ∅ = H := by
  rw [minor_empty h]; simp

/-! ## A least gap -/

/-- The vertices lying on some edge. -/
def ground (G : Finset (Finset V)) : Finset V := G.biUnion id

omit [Fintype V] in
lemma subset_ground {G : Finset (Finset V)} {E : Finset V} (h : E ∈ G) : E ⊆ ground G :=
  subset_biUnion_of_mem id h

omit [Fintype V] in
lemma isCover_inter_ground {G : Finset (Finset V)} {B : Finset V} (h : IsCover G B) :
    IsCover G (B ∩ ground G) := by
  intro E hE
  have : E ∩ (B ∩ ground G) = E ∩ B := by
    ext a
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h' => ⟨h'.1, h'.2, subset_ground hE h'.1⟩⟩
  rw [this]
  exact h E hE

/-- A gap of least total capacity. -/
def LeastGap (G : Finset (Finset V)) (w : V → ℕ) : Prop :=
  Gap G w ∧ ∀ w', Gap G w' → total w ≤ total w'

lemma exists_leastGap {G : Finset (Finset V)} (h : ∃ w, Gap G w) : ∃ w, LeastGap G w := by
  classical
  have hn : ∃ n, ∃ w, Gap G w ∧ total w = n := let ⟨w, hw⟩ := h; ⟨_, w, hw, rfl⟩
  obtain ⟨w, hw, e⟩ := Nat.find_spec hn
  exact ⟨w, hw, fun w' hw' => e ▸ Nat.find_min' hn ⟨w', hw', rfl⟩⟩

/-- A packing for any smaller total capacity. -/
lemma LeastGap.packs {G : Finset (Finset V)} {w w' : V → ℕ} (h : LeastGap G w)
    (hlt : total w' < total w) : ∃ P, IsPacking G w' P ∧ tau G w' ≤ Multiset.card P := by
  by_contra hc
  have := h.2 w' hc
  omega

/-- A positive vertex of a least gap lies in a minimum cover. -/
lemma LeastGap.exists_cover {G : Finset (Finset V)} {w : V → ℕ} (h : LeastGap G w) {v : V}
    (hv : 0 < w v) : ∃ B, IsCover G B ∧ wt w B = tau G w ∧ v ∈ B := by
  by_contra hc
  have h0 := gap_empty_notMem h.1
  set w' := Function.update w v (w v - 1) with hw'
  have hle : ∀ x, w' x ≤ w x := by
    intro x; rw [hw']
    by_cases hx : x = v
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  have hlt : total w' < total w :=
    sum_lt_sum (fun x _ => hle x) ⟨v, mem_univ _, by simp [hw']; omega⟩
  have hw : ∀ B, wt w' B + (if v ∈ B then 1 else 0) = wt w B := by
    intro B
    have : ∀ x ∈ B, w x = w' x + if x = v then 1 else 0 := by
      intro x _
      by_cases hx : x = v
      · subst hx; simp [hw']; omega
      · simp [hw', hx]
    unfold wt
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq']
  have ht : tau G w ≤ tau G w' := by
    refine le_tau h0 fun B hB => ?_
    have h1 := hw B
    have h2 : tau G w ≤ wt w B := tau_le hB
    by_cases hvB : v ∈ B
    · have : wt w B ≠ tau G w := fun e => hc ⟨B, hB, e, hvB⟩
      rw [ite_eq_left hvB] at h1
      omega
    · rw [ite_eq_right hvB] at h1
      omega
  obtain ⟨P, hP, hcard⟩ := h.packs hlt
  exact h.1 ⟨P, ⟨hP.1, fun x => le_trans (hP.2 x) (hle x)⟩, le_trans ht hcard⟩

/-- A tight edge of a least gap is a triple and has a mate. -/
lemma LeastGap.mate {G : Finset (Finset V)} {w : V → ℕ} (h : LeastGap G w) (hr : RankLeThree G)
    {E : Finset V} (hE : E ∈ G) (hpos : ∀ v ∈ E, 0 < w v)
    (htight : ∀ B, IsCover G B → wt w B = tau G w → (E ∩ B).card = 1) :
    E.card = 3 ∧ ∃ B, IsCover G B ∧ E ⊆ B ∧ wt w B = tau G w + 1 := by
  have h0 := gap_empty_notMem h.1
  have ht := gap_tau_pos h.1
  set w' : V → ℕ := fun v => w v - if v ∈ E then 1 else 0 with hw'
  have hsum : ∀ B, wt w' B + (E ∩ B).card = wt w B := by
    intro B
    have : (E ∩ B).card = ∑ v ∈ B, if v ∈ E then 1 else 0 := by
      rw [sum_boole, filter_mem_eq_inter, inter_comm]; simp
    rw [this, wt, wt, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ E
    · have := hpos v hv; simp [hw', hv]; omega
    · simp [hw', hv]
  have hEne : E.Nonempty := nonempty_iff_ne_empty.mpr fun e => h0 (e ▸ hE)
  have hlt : total w' < total w := by
    have h1 : total w' + (E ∩ univ).card = total w := hsum univ
    rw [inter_univ] at h1
    have := hEne.card_pos
    omega
  have : ∃ B, IsCover G B ∧ wt w' B + 2 ≤ tau G w := by
    by_contra hc
    have h1 : tau G w - 1 ≤ tau G w' := by
      refine le_tau h0 fun B hB => ?_
      by_contra h2
      exact hc ⟨B, hB, by omega⟩
    obtain ⟨P, hP, hcard⟩ := h.packs hlt
    refine h.1 ⟨E ::ₘ P, ⟨?_, ?_⟩, ?_⟩
    · intro F hF
      rcases Multiset.mem_cons.mp hF with rfl | hF
      exacts [hE, hP.1 F hF]
    · intro v
      have h3 := hP.2 v
      have h4 : load (E ::ₘ P) v = load P v + if v ∈ E then 1 else 0 := by
        simp [load, Multiset.countP_cons]
      rw [h4]
      by_cases hv : v ∈ E
      · have := hpos v hv
        simp only [hw', ite_eq_left hv] at h3 ⊢; omega
      · simp only [hw', ite_eq_right hv] at h3 ⊢; omega
    · simp only [Multiset.card_cons]; omega
  obtain ⟨B, hB, hBw⟩ := this
  have h1 := hsum B
  have h2 : tau G w ≤ wt w B := tau_le hB
  have h3 : wt w B ≠ tau G w := by
    intro e
    have := htight B hB e
    omega
  have h4 : (E ∩ B).card ≤ E.card := card_le_card inter_subset_left
  have h5 := hr E hE
  refine ⟨by omega, B, hB, ?_, by omega⟩
  have : E ∩ B = E := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact inter_eq_left.mp this

/-- With idealness, a least gap has a saturating fractional packing supported on triples,
and the total capacity is three times the covering number. -/
lemma LeastGap.frac {G : Finset (Finset V)} {w : V → ℕ} (h : LeastGap G w) (hr : RankLeThree G)
    (hi : IsIdeal G) :
    ∃ y, IsFracPacking G w y ∧ ∑ E ∈ G, y E = tau G w ∧ (∀ E ∈ G, y E ≠ 0 → E.card = 3) ∧
      (∀ v, ∑ E ∈ G with v ∈ E, y E = w v) ∧ total w = 3 * tau G w := by
  have h0 := gap_empty_notMem h.1
  obtain ⟨y, hy, hv⟩ := hi w _ (isCoverNumber_tau h0 w)
  have hsat : ∀ B, IsCover G B → wt w B = tau G w → _ := fun B hB e =>
    frac_saturate hy hB (by rw [hv, e])
  have hload : ∀ v, ∑ E ∈ G with v ∈ E, y E = w v := by
    intro v
    rcases Nat.eq_zero_or_pos (w v) with hz | hp
    · refine le_antisymm (hy.2 v) ?_
      rw [hz, Nat.cast_zero]
      exact sum_nonneg fun E _ => hy.1 E
    · obtain ⟨B, hB, e, hvB⟩ := h.exists_cover hp
      exact (hsat B hB e).1 v hvB
  have h3 : ∀ E ∈ G, y E ≠ 0 → E.card = 3 := by
    intro E hE hne
    refine (h.mate hr hE (fun v hvE => ?_) (fun B hB e => (hsat B hB e).2 E hE hne)).1
    have h1 : y E ≤ ∑ F ∈ G with v ∈ F, y F :=
      single_le_sum (fun F _ => hy.1 F) (mem_filter.mpr ⟨hE, hvE⟩)
    have h2 : 0 < y E := lt_of_le_of_ne (hy.1 E) hne.symm
    have : (0 : ℚ) < w v := lt_of_lt_of_le h2 (le_trans h1 (hy.2 v))
    exact_mod_cast this
  refine ⟨y, hy, hv, h3, hload, ?_⟩
  have h1 := sum_frac G y univ
  simp only [hload, inter_univ] at h1
  have h2 : ∑ E ∈ G, (E.card : ℚ) * y E = 3 * ∑ E ∈ G, y E := by
    rw [mul_sum]
    refine sum_congr rfl fun E hE => ?_
    by_cases hne : y E = 0
    · simp [hne]
    · rw [h3 E hE hne]; norm_num
  rw [h2, hv] at h1
  unfold total
  exact_mod_cast h1

/-! ## Deletion-minimal failures -/

/-- Every restriction of `G` with fewer edges has no gap. -/
def DelMinimal (G : Finset (Finset V)) : Prop :=
  ∀ D, (minor G D ∅).card < G.card → ∀ w, ¬ Gap (minor G D ∅) w

structure Setup (G : Finset (Finset V)) : Prop where
  clutter : IsClutter G
  rank : RankLeThree G
  packing : HasPackingProperty G
  minimal : DelMinimal G
  cgm : PackingImpliesIdeal V

/-- One-vertex contractions at vertices on edges have no gap. -/
lemma Setup.no_gap_contract {G : Finset (Finset V)} (S : Setup G) {x : V} (hx : x ∈ ground G)
    (w : V → ℕ) : ¬ Gap (minor G ∅ {x}) w := by
  intro hg
  obtain ⟨w', hw'⟩ := exists_leastGap (G := minor G ∅ {x}) ⟨w, hg⟩
  set K := minor G ∅ {x} with hK
  have hKr : RankLeThree K := rankLeThree_minor S.rank _ _
  have hKi : IsIdeal K := S.cgm K (isClutter_minor _ _ _) (packingProperty_minor S.packing _ _)
  obtain ⟨y, hy, hv, h3, -, -⟩ := hw'.frac hKr hKi
  set G' := minor G {x} ∅ with hG'
  have eG' : G' = G.filter (fun E => Disjoint E {x}) := minor_empty S.clutter _
  have htri : ∀ E ∈ K, y E ≠ 0 → E ∈ G' := by
    intro F hF hne
    have hF3 := h3 F hF hne
    obtain ⟨E, hE, -, rfl⟩ := mem_rawMinor.mp (mem_minimals.mp hF).1
    have : E \ {x} = E := eq_of_subset_of_card_le sdiff_subset (by rw [hF3]; exact S.rank E hE)
    rw [eG', mem_filter, this]
    exact ⟨hE, by rw [← this]; exact sdiff_disjoint⟩
  have hlt : G'.card < G.card := by
    obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp hx
    rw [eG']
    refine card_lt_card (Finset.filter_ssubset.mpr ⟨E, hE, ?_⟩)
    simpa using hxE
  have h0 : ∅ ∉ G' := by
    rw [eG', mem_filter]
    intro h
    have h1 := gap_tau_pos hg
    have : ∅ ∈ K := by
      have : (∅ : Finset V) ∈ rawMinor G ∅ {x} :=
        mem_rawMinor.mpr ⟨∅, h.1, by simp, by simp⟩
      exact mem_minimals.mpr ⟨this, fun F _ hF => subset_empty.mp hF⟩
    exact gap_empty_notMem hg this
  -- the same weights give a fractional packing of the deletion
  set z : Finset V → ℚ := fun E => if E ∈ K then y E else 0 with hz
  have hz0 : ∀ E, 0 ≤ z E := fun E => by
    simp only [hz]; split
    exacts [hy.1 E, le_rfl]
  have hsum : ∀ (p : Finset V → Prop) [DecidablePred p],
      ∑ E ∈ G' with p E, z E = ∑ E ∈ K with p E, y E := by
    intro p _
    simp only [hz]
    rw [sum_ite_mem]
    refine sum_subset (fun E hE => ?_) (fun E hE hn => ?_)
    · rw [mem_inter, mem_filter] at hE
      exact mem_filter.mpr ⟨hE.2, hE.1.2⟩
    · rw [mem_filter] at hE
      by_contra hne
      exact hn (mem_inter.mpr ⟨mem_filter.mpr ⟨htri E hE.1 hne, hE.2⟩, hE.1⟩)
  have hzf : IsFracPacking G' w' z := by
    refine ⟨hz0, fun v => ?_⟩
    rw [hsum]; exact hy.2 v
  have htau : tau K w' ≤ tau G' w' := by
    refine le_tau h0 fun B hB => ?_
    have h1 := frac_le hzf hB
    have h2 := hsum (fun _ => True)
    simp only [filter_true] at h2
    rw [h2, hv] at h1
    exact_mod_cast h1
  obtain ⟨P, hP, hc⟩ := not_not.mp (S.minimal {x} hlt w')
  have hsub : ∀ E ∈ P, ∃ F ∈ K, F ⊆ E := by
    intro E hE
    have := hP.1 E hE
    rw [← hG', eG', mem_filter] at this
    have hmem : E ∈ rawMinor G ∅ {x} :=
      mem_rawMinor.mpr ⟨E, this.1, by simp, sdiff_eq_self_of_disjoint this.2⟩
    exact exists_minimals_subset hmem
  choose! f hfK hfs using hsub
  refine hw'.1 ⟨P.map f, ⟨?_, fun v => ?_⟩, ?_⟩
  · intro F hF
    obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hF
    exact hfK E hE
  · refine le_trans ?_ (hP.2 v)
    unfold load
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter,
      Multiset.filter_congr (q := fun E => v ∈ f E ∧ E ∈ P) fun E hE => (and_iff_left hE).symm]
    exact Multiset.card_le_card
      (Multiset.monotone_filter_right _ fun E h => hfs E h.2 h.1)
  · rw [Multiset.card_map]; exact le_trans htau hc

/-- All vertices on edges have positive capacity in a least gap. -/
lemma Setup.pos {G : Finset (Finset V)} (S : Setup G) {w : V → ℕ} (h : LeastGap G w) {v : V}
    (hv : v ∈ ground G) : 0 < w v := by
  rw [Nat.pos_iff_ne_zero]
  intro hz
  set G' := minor G {v} ∅ with hG'
  have eG' : G' = G.filter (fun E => Disjoint E {v}) := minor_empty S.clutter _
  have hlt : G'.card < G.card := by
    obtain ⟨E, hE, hvE⟩ := mem_biUnion.mp hv
    rw [eG']
    refine card_lt_card (Finset.filter_ssubset.mpr ⟨E, hE, ?_⟩)
    simpa using hvE
  have h0 : ∅ ∉ G := gap_empty_notMem h.1
  have ht : tau G w ≤ tau G' w := by
    have h0' : ∅ ∉ G' := by rw [eG']; exact fun h => h0 (mem_filter.mp h).1
    refine le_tau h0' fun B hB => ?_
    have hc : IsCover G (insert v B) := by
      intro E hE
      by_cases hvE : v ∈ E
      · exact ⟨v, mem_inter.mpr ⟨hvE, mem_insert_self _ _⟩⟩
      · have : E ∈ G' := by rw [eG', mem_filter]; exact ⟨hE, by simpa using hvE⟩
        exact (hB E this).mono (inter_subset_inter_left (subset_insert _ _))
    refine le_trans (tau_le hc) (le_of_eq ?_)
    unfold wt
    by_cases hvB : v ∈ B
    · rw [insert_eq_of_mem hvB]
    · rw [sum_insert hvB, hz, zero_add]
  obtain ⟨P, hP, hc⟩ := not_not.mp (S.minimal {v} hlt w)
  refine h.1 ⟨P, ⟨fun E hE => ?_, hP.2⟩, le_trans ht hc⟩
  have := hP.1 E hE
  rw [← hG', eG'] at this
  exact (mem_filter.mp this).1

lemma Setup.mem_ground_of_pos {G : Finset (Finset V)} {w : V → ℕ} (h : LeastGap G w) {v : V}
    (hv : 0 < w v) : v ∈ ground G := by
  obtain ⟨B, hB, e, hvB⟩ := h.exists_cover hv
  by_contra hc
  have h1 := tau_le (w := w) (isCover_inter_ground hB)
  have h2 : wt w (B ∩ ground G) < wt w B :=
    sum_lt_sum_of_subset inter_subset_left hvB (fun h => hc (mem_inter.mp h).2) hv
      (fun _ _ _ => Nat.zero_le _)
  omega

/-! ## Minimum covers and labels -/

/-- The minimum covers inside the ground set. -/
noncomputable def mc (G : Finset (Finset V)) (w : V → ℕ) : Finset (Finset V) := by
  classical exact (ground G).powerset.filter (fun B => IsCover G B ∧ wt w B = tau G w)

omit [Fintype V] in
lemma mem_mc {G : Finset (Finset V)} {w : V → ℕ} {B : Finset V} :
    B ∈ mc G w ↔ B ⊆ ground G ∧ IsCover G B ∧ wt w B = tau G w := by
  classical
  simp [mc]

/-- The minimum covers through a vertex. -/
noncomputable def lab (G : Finset (Finset V)) (w : V → ℕ) (v : V) : Finset (Finset V) :=
  (mc G w).filter (fun B => v ∈ B)

lemma exists_mc {G : Finset (Finset V)} {w : V → ℕ} (h : LeastGap G w) {v : V}
    (hv : 0 < w v) : ∃ B ∈ mc G w, v ∈ B := by
  obtain ⟨B, hB, e, hvB⟩ := h.exists_cover hv
  have h1 := tau_le (w := w) (isCover_inter_ground hB)
  have h2 : wt w (B ∩ ground G) ≤ wt w B := sum_le_sum_of_subset inter_subset_left
  exact ⟨B ∩ ground G, mem_mc.mpr ⟨inter_subset_right, isCover_inter_ground hB, by omega⟩,
    mem_inter.mpr ⟨hvB, Setup.mem_ground_of_pos h hv⟩⟩

/-- A least gap with the largest number of minimum covers. -/
def MaxGap (G : Finset (Finset V)) (w : V → ℕ) : Prop :=
  LeastGap G w ∧ ∀ a, LeastGap G a → (mc G a).card ≤ (mc G w).card

lemma exists_maxGap {G : Finset (Finset V)} (h : ∃ w, Gap G w) : ∃ w, MaxGap G w := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_leastGap h
  set N := (range ((ground G).powerset.card + 1)).filter
    (fun k => ∃ a, LeastGap G a ∧ (mc G a).card = k) with hN
  have hmem : ∀ a, LeastGap G a → (mc G a).card ∈ N := by
    intro a ha
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card ?_)), a, ha, rfl⟩
    intro B hB
    exact mem_powerset.mpr (mem_mc.mp hB).1
  have hne : N.Nonempty := ⟨_, hmem w₀ hw₀⟩
  obtain ⟨-, w, hw, e⟩ := mem_filter.mp (N.max'_mem hne)
  exact ⟨w, hw, fun a ha => e ▸ le_max' N _ (hmem a ha)⟩

/-! ## Moving capacity between equally labelled vertices -/

/-- Move one unit of capacity from `d` to `r`. -/
def shift (a : V → ℕ) (d r : V) : V → ℕ :=
  Function.update (Function.update a d (a d - 1)) r (a r + 1)

omit [Fintype V] in
lemma shift_apply {a : V → ℕ} {d r : V} (hdr : d ≠ r) (hd : 1 ≤ a d) (x : V) :
    shift a d r x + (if x = d then 1 else 0) = a x + if x = r then 1 else 0 := by
  unfold shift
  by_cases hxr : x = r
  · subst hxr; simp [hdr.symm]
  · by_cases hxd : x = d
    · subst hxd; simp [hxr]; omega
    · simp [hxr, hxd]

omit [Fintype V] in
lemma wt_shift {a : V → ℕ} {d r : V} (hdr : d ≠ r) (hd : 1 ≤ a d) (B : Finset V) :
    wt (shift a d r) B + (if d ∈ B then 1 else 0) = wt a B + if r ∈ B then 1 else 0 := by
  have h := sum_congr (s₁ := B) rfl (fun x _ => shift_apply hdr hd x)
  simpa only [wt, sum_add_distrib, sum_ite_eq'] using h

/-- The state preserved by moving capacity. -/
def Good (G : Finset (Finset V)) (t : ℕ) (M : Finset (Finset V)) (a : V → ℕ) : Prop :=
  LeastGap G a ∧ tau G a = t ∧ mc G a = M

lemma Setup.shift_good {G : Finset (Finset V)} (S : Setup G) {t : ℕ} {M : Finset (Finset V)}
    (hmax : ∀ a, LeastGap G a → (mc G a).card ≤ M.card) (hM : M.Nonempty)
    {a : V → ℕ} (ha : Good G t M a) {d r : V} (hdr : d ≠ r) (hd : 1 ≤ a d)
    (hl : ∀ B ∈ M, (d ∈ B ↔ r ∈ B)) :
    tau G (shift a d r) = t ∧ M ⊆ mc G (shift a d r) ∧
      total (shift a d r) = total a ∧ (1 ≤ shift a d r d → Good G t M (shift a d r)) := by
  obtain ⟨haL, hat, haM⟩ := ha
  have h0 : ∅ ∉ G := gap_empty_notMem haL.1
  have ht := gap_tau_pos haL.1
  have hdg : d ∈ ground G := Setup.mem_ground_of_pos haL hd
  set a' := shift a d r with ha'
  have hsame : ∀ B ∈ M, wt a' B = t ∧ B ⊆ ground G ∧ IsCover G B := by
    intro B hB
    have hB' := mem_mc.mp (haM.symm ▸ hB)
    have h1 := wt_shift hdr hd B
    rw [← ha'] at h1
    have h2 := hl B hB
    refine ⟨?_, hB'.1, hB'.2.1⟩
    by_cases hdB : d ∈ B
    · rw [ite_eq_left hdB, ite_eq_left (h2.mp hdB)] at h1
      omega
    · rw [ite_eq_right hdB, ite_eq_right (mt h2.mpr hdB)] at h1
      omega
  have htau : tau G a' = t := by
    obtain ⟨B₀, hB₀⟩ := hM
    refine le_antisymm ((hsame B₀ hB₀).1 ▸ tau_le (hsame B₀ hB₀).2.2) (le_tau h0 fun B hB => ?_)
    set B' := B ∩ ground G with hB'
    have hc : IsCover G B' := isCover_inter_ground hB
    refine le_trans ?_ (sum_le_sum_of_subset (s := B') inter_subset_left)
    change t ≤ wt a' B'
    have h1 : t ≤ wt a B' := hat ▸ tau_le hc
    by_cases h2 : wt a B' = t
    · have : B' ∈ M := haM ▸ mem_mc.mpr ⟨inter_subset_right, hc, h2.trans hat.symm⟩
      exact (hsame B' this).1.ge
    · have h3 := wt_shift hdr hd B'
      rw [← ha'] at h3
      split_ifs at h3 <;> omega
  have hsub : M ⊆ mc G a' := fun B hB =>
    mem_mc.mpr ⟨(hsame B hB).2.1, (hsame B hB).2.2, by rw [htau]; exact (hsame B hB).1⟩
  have htot : total a' = total a := by
    have h1 : wt a' univ + _ = wt a univ + _ := wt_shift hdr hd univ
    rw [ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)] at h1
    unfold total wt at *
    omega
  refine ⟨htau, hsub, htot, fun hd' => ?_⟩
  have hgap : Gap G a' := by
    rintro ⟨P, hP, hc⟩
    rw [htau] at hc
    obtain ⟨Q, hQ, hQc⟩ := hP.exact hc
    have hsat : ∀ B ∈ M, (∀ v ∈ B, load Q v = a' v) ∧ (∀ E ∈ Q, (E ∩ B).card = 1) := by
      intro B hB
      have h1 := saturate (P := Q) (w := a') (B := B) (fun E hE => (hsame B hB).2.2 E (hQ.1 E hE))
        (fun v _ => hQ.2 v) (by rw [(hsame B hB).1, hQc])
      exact ⟨h1.1, h1.2.1⟩
    have hnd : ∀ E ∈ Q, d ∉ E := by
      intro E hE
      have hEG := hQ.1 E hE
      obtain ⟨h3, B, hB, hEB, hBw⟩ := haL.mate S.rank hEG
        (fun v hv => S.pos haL (subset_ground hEG hv))
        (fun B hB e => by
          have h1 : (E ∩ (B ∩ ground G)).card = 1 := by
            have hc : IsCover G (B ∩ ground G) := isCover_inter_ground hB
            have h2 : wt a (B ∩ ground G) ≤ wt a B := sum_le_sum_of_subset inter_subset_left
            have h3 := tau_le (w := a) hc
            refine (hsat _ (haM ▸ mem_mc.mpr ⟨inter_subset_right, hc, by omega⟩)).2 E hE
          have : E ∩ (B ∩ ground G) = E ∩ B := by
            rw [← inter_assoc, inter_right_comm, inter_eq_left.mpr (subset_ground hEG)]
          rwa [this] at h1)
      have h1 := add_card_le_sum_map (P := Q) (f := fun F => (F ∩ B).card)
        (fun F hF => (hB F (hQ.1 F hF)).card_pos) hE
      rw [← sum_load, inter_eq_left.mpr hEB, h3, hQc] at h1
      have h2 : ∑ v ∈ B, load Q v ≤ wt a' B := sum_le_sum fun v _ => hQ.2 v
      have h4 := wt_shift hdr hd B
      rw [← ha'] at h4
      intro hdE
      rw [ite_eq_left (hEB hdE)] at h4
      split_ifs at h4 <;> omega
    have hda : 0 < a d := hd
    obtain ⟨B, hB, hdB⟩ := exists_mc haL hda
    have h1 := (hsat B (haM ▸ hB)).1 d hdB
    have h2 : load Q d = 0 := Multiset.countP_eq_zero.mpr hnd
    omega
  have hL : LeastGap G a' := ⟨hgap, fun w' hw' => htot ▸ haL.2 w' hw'⟩
  refine ⟨hL, htau, (eq_of_subset_of_card_le hsub (hmax a' hL)).symm⟩

/-- The capacities with `j` units at `u` and the rest of the pair total at `v`. -/
def sp (w : V → ℕ) (u v : V) (j : ℕ) : V → ℕ :=
  Function.update (Function.update w u j) v (w u + w v - j)

omit [Fintype V] in
lemma sp_u {w : V → ℕ} {u v : V} (h : u ≠ v) (j : ℕ) : sp w u v j u = j := by simp [sp, h]

omit [Fintype V] in
lemma sp_v {w : V → ℕ} {u v : V} (j : ℕ) : sp w u v j v = w u + w v - j := by simp [sp]

omit [Fintype V] in
lemma sp_other {w : V → ℕ} {u v x : V} (h₁ : x ≠ u) (h₂ : x ≠ v) (j : ℕ) : sp w u v j x = w x := by
  simp [sp, h₁, h₂]

omit [Fintype V] in
lemma sp_self {w : V → ℕ} {u v : V} (h : u ≠ v) : sp w u v (w u) = w := by
  ext x
  by_cases hv : x = v
  · subst hv; rw [sp_v]; omega
  · by_cases hu : x = u
    · subst hu; rw [sp_u h]
    · rw [sp_other hu hv]

omit [Fintype V] in
lemma shift_sp_down {w : V → ℕ} {u v : V} (h : u ≠ v) {j : ℕ} (hj : 1 ≤ j) (hq : j ≤ w u + w v) :
    shift (sp w u v j) u v = sp w u v (j - 1) := by
  ext x
  have h1 := shift_apply (a := sp w u v j) h (by rw [sp_u h]; exact hj) x
  by_cases hv : x = v
  · subst hv; rw [ite_eq_right h.symm, ite_eq_left rfl, sp_v] at h1; rw [sp_v]; omega
  · by_cases hu : x = u
    · subst hu; rw [ite_eq_left rfl, ite_eq_right h, sp_u h] at h1; rw [sp_u h]; omega
    · rw [ite_eq_right hu, ite_eq_right hv, sp_other hu hv] at h1; rw [sp_other hu hv]; omega

omit [Fintype V] in
lemma shift_sp_up {w : V → ℕ} {u v : V} (h : u ≠ v) {j : ℕ} (hq : j < w u + w v) :
    shift (sp w u v j) v u = sp w u v (j + 1) := by
  ext x
  have h1 := shift_apply (a := sp w u v j) h.symm (by rw [sp_v]; omega) x
  by_cases hv : x = v
  · subst hv; rw [ite_eq_right h.symm, ite_eq_left rfl, sp_v] at h1; rw [sp_v]; omega
  · by_cases hu : x = u
    · subst hu; rw [ite_eq_left rfl, ite_eq_right h, sp_u h] at h1; rw [sp_u h]; omega
    · rw [ite_eq_right hu, ite_eq_right hv, sp_other hu hv] at h1; rw [sp_other hu hv]; omega

/-! ## The linear family -/

/-- The family of triples obtained from the two endpoint packings at `u` and `v`. -/
structure Fam (G : Finset (Finset V)) (w : V → ℕ) (t : ℕ) (u v : V) (F : Finset (Finset V)) :
    Prop where
  sub : F ⊆ G
  card : F.card = 2 * t
  three : ∀ E ∈ F, E.card = 3
  deg : ∀ x, (F.filter (fun E => x ∈ E)).card = 2 * w x
  mate : ∀ E ∈ F, ∃ B, IsCover G B ∧ E ⊆ B ∧ wt w B = t + 1 ∧
    ∀ E' ∈ F, E' ≠ E → (E' ∩ B).card = 1
  minc : ∀ B ∈ mc G w, ∀ E ∈ F, (E ∩ B).card = 1
  wu : w u = 1
  wv : w v = 1
  nbr_v : ∃ T₁ ∈ F, ∃ T₂ ∈ F, T₁ ≠ T₂ ∧ v ∈ T₁ ∧ v ∈ T₂ ∧ u ∉ T₁ ∧ u ∉ T₂ ∧
    (∀ z ∈ T₁, w z = 1) ∧ ∀ z ∈ T₂, w z = 1
  nbr_u : ∃ T₁ ∈ F, ∃ T₂ ∈ F, T₁ ≠ T₂ ∧ u ∈ T₁ ∧ u ∈ T₂ ∧ v ∉ T₁ ∧ v ∉ T₂ ∧
    (∀ z ∈ T₁, w z = 1) ∧ ∀ z ∈ T₂, w z = 1

omit [Fintype V] in
lemma sum_deg (F : Finset (Finset V)) (B : Finset V) :
    ∑ x ∈ B, (F.filter (fun E => x ∈ E)).card = ∑ E ∈ F, (E ∩ B).card := by
  have h := sum_load F.val B
  have e : ∀ x, load F.val x = (F.filter (fun E => x ∈ E)).card := fun x => by
    unfold load; rw [Multiset.countP_eq_card_filter]; rfl
  simp only [e] at h
  exact h

/-- Both vertices of an equally labelled pair have capacity one, and the two endpoint
packings form a linear family. -/
lemma Setup.twins {G : Finset (Finset V)} (S : Setup G) {w : V → ℕ} (hw : MaxGap G w)
    {u v : V} (hu : u ∈ ground G) (hv : v ∈ ground G) (huv : u ≠ v)
    (hl : lab G w u = lab G w v) : ∃ F, Fam G w (tau G w) u v F := by
  obtain ⟨hwL, hmax⟩ := hw
  set t := tau G w with ht
  set M := mc G w with hMdef
  have h0 : ∅ ∉ G := gap_empty_notMem hwL.1
  have htpos : 0 < t := gap_tau_pos hwL.1
  have hwu := S.pos hwL hu
  have hwv := S.pos hwL hv
  have hM : M.Nonempty := by
    obtain ⟨B, hB, -⟩ := exists_mc hwL hwu
    exact ⟨B, hB⟩
  have hlab : ∀ B ∈ M, (u ∈ B ↔ v ∈ B) := by
    intro B hB
    have := Finset.ext_iff.mp hl B
    simpa [lab, ← hMdef, hB] using this
  set q := w u + w v with hq
  have hdown : ∀ j, 1 ≤ j → j < q → Good G t M (sp w u v j) →
      tau G (sp w u v (j - 1)) = t ∧ M ⊆ mc G (sp w u v (j - 1)) ∧
      total (sp w u v (j - 1)) = total (sp w u v j) ∧
      (2 ≤ j → Good G t M (sp w u v (j - 1))) := by
    intro j hj hjq hg
    have h := S.shift_good (d := u) (r := v) hmax hM hg huv (by rw [sp_u huv]; exact hj) hlab
    rw [shift_sp_down huv hj (by omega)] at h
    exact ⟨h.1, h.2.1, h.2.2.1, fun h2 => h.2.2.2 (by rw [sp_u huv]; omega)⟩
  have hup : ∀ j, 1 ≤ j → j < q → Good G t M (sp w u v j) →
      tau G (sp w u v (j + 1)) = t ∧ M ⊆ mc G (sp w u v (j + 1)) ∧
      total (sp w u v (j + 1)) = total (sp w u v j) ∧
      (j + 1 < q → Good G t M (sp w u v (j + 1))) := by
    intro j _ hjq hg
    have h := S.shift_good (d := v) (r := u) hmax hM hg huv.symm (by rw [sp_v]; omega)
      (fun B hB => (hlab B hB).symm)
    rw [shift_sp_up huv hjq] at h
    exact ⟨h.1, h.2.1, h.2.2.1, fun h2 => h.2.2.2 (by rw [sp_v]; omega)⟩
  have hstart : Good G t M (sp w u v (w u)) := by
    rw [sp_self huv]; exact ⟨hwL, rfl, rfl⟩
  have hD : ∀ k, k + 1 ≤ w u → Good G t M (sp w u v (w u - k)) := by
    intro k
    induction k with
    | zero => intro _; simpa using hstart
    | succ k ih =>
      intro hk
      have h := (hdown (w u - k) (by omega) (by omega) (ih (by omega))).2.2.2 (by omega)
      rwa [show w u - k - 1 = w u - (k + 1) by omega] at h
  have hU : ∀ k, w u + k < q → Good G t M (sp w u v (w u + k)) := by
    intro k
    induction k with
    | zero => intro _; simpa using hstart
    | succ k ih =>
      intro hk
      exact (hup (w u + k) (by omega) (by omega) (ih (by omega))).2.2.2 (by omega)
  have g1 : Good G t M (sp w u v 1) := by
    have h := hD (w u - 1) (by omega)
    rwa [show w u - (w u - 1) = 1 by omega] at h
  have g2 : Good G t M (sp w u v (q - 1)) := by
    have h := hU (q - 1 - w u) (by omega)
    rwa [show w u + (q - 1 - w u) = q - 1 by omega] at h
  have e0 := hdown 1 le_rfl (by omega) g1
  have eq_ := hup (q - 1) (by omega) (by omega) g2
  rw [Nat.sub_self] at e0
  rw [show q - 1 + 1 = q by omega] at eq_
  -- packings at the two endpoints
  have hpack : ∀ a : V → ℕ, ∀ x ∈ ground G, a x = 0 → tau G a = t → total a = total w →
      ∃ P, IsPacking G a P ∧ Multiset.card P = t := by
    intro a x hx hax hat htot
    have : ¬ Gap G a := by
      intro hg
      have := S.pos (w := a) ⟨hg, fun w' hw' => htot ▸ hwL.2 w' hw'⟩ hx
      omega
    obtain ⟨P, hP, hc⟩ := not_not.mp this
    exact hP.exact (hat ▸ hc)
  have htot0 : total (sp w u v 0) = total w := e0.2.2.1.trans (le_antisymm
    (g1.1.2 w hwL.1) (hwL.2 _ g1.1.1))
  have htotq : total (sp w u v q) = total w := eq_.2.2.1.trans (le_antisymm
    (g2.1.2 w hwL.1) (hwL.2 _ g2.1.1))
  obtain ⟨Pv, hPv, hPvc⟩ := hpack _ u hu (sp_u huv 0) e0.1 htot0
  obtain ⟨Pu, hPu, hPuc⟩ := hpack _ v hv (by rw [sp_v]; omega) eq_.1 htotq
  have hsat : ∀ a P, IsPacking G a P → Multiset.card P = t → tau G a = t → M ⊆ mc G a →
      ∀ B ∈ M, (∀ x ∈ B, load P x = a x) ∧ (∀ E ∈ P, (E ∩ B).card = 1) := by
    intro a P hP hc hat hsub B hB
    have h1 := mem_mc.mp (hsub hB)
    have h2 := saturate (P := P) (w := a) (B := B) (fun E hE => h1.2.1 E (hP.1 E hE))
      (fun x _ => hP.2 x) (by rw [h1.2.2, hat, hc])
    exact ⟨h2.1, h2.2.1⟩
  have hsatv := hsat _ Pv hPv hPvc e0.1 e0.2.1
  have hsatu := hsat _ Pu hPu hPuc eq_.1 eq_.2.1
  -- mates of the edges of the first packing
  have hmatev : ∀ E ∈ Pv, E.card = 3 ∧ ∃ B, IsCover G B ∧ E ⊆ B ∧ v ∈ B ∧ u ∉ B ∧
      wt (sp w u v 1) B = t + 1 := by
    intro E hE
    have hEG := hPv.1 E hE
    obtain ⟨g1L, g1t, g1M⟩ := g1
    obtain ⟨h3, B, hB, hEB, hBw⟩ := g1L.mate S.rank hEG
      (fun x hx => S.pos g1L (subset_ground hEG hx))
      (fun B hB e => by
        have h1 : (E ∩ (B ∩ ground G)).card = 1 := by
          have hc : IsCover G (B ∩ ground G) := isCover_inter_ground hB
          have h2 : wt (sp w u v 1) (B ∩ ground G) ≤ wt (sp w u v 1) B :=
            sum_le_sum_of_subset inter_subset_left
          have h3 := tau_le (w := sp w u v 1) hc
          exact (hsatv _ (g1M ▸ mem_mc.mpr ⟨inter_subset_right, hc, by omega⟩)).2 E hE
        have : E ∩ (B ∩ ground G) = E ∩ B := by
          rw [← inter_assoc, inter_right_comm, inter_eq_left.mpr (subset_ground hEG)]
        rwa [this] at h1)
    rw [g1t] at hBw
    have h1 := add_card_le_sum_map (P := Pv) (f := fun F => (F ∩ B).card)
      (fun F hF => (hB F (hPv.1 F hF)).card_pos) hE
    rw [← sum_load, inter_eq_left.mpr hEB, h3, hPvc] at h1
    have h2 : ∑ x ∈ B, load Pv x ≤ wt (sp w u v 0) B := sum_le_sum fun x _ => hPv.2 x
    have h4 := wt_shift (a := sp w u v 1) huv (by rw [sp_u huv]) B
    rw [shift_sp_down huv le_rfl (by omega), Nat.sub_self] at h4
    refine ⟨h3, B, hB, hEB, ?_, ?_, hBw⟩
    · by_contra hc
      rw [ite_eq_right hc] at h4
      split_ifs at h4 <;> omega
    · intro hc
      rw [ite_eq_left hc] at h4
      split_ifs at h4 <;> omega
  -- the pair total is two
  have hq2 : q ≤ 2 := by
    obtain ⟨E, hE⟩ := Multiset.card_pos_iff_exists_mem.mp (hPvc ▸ htpos)
    obtain ⟨-, B, hB, -, hvB, huB, hBw⟩ := hmatev E hE
    have h1 : wt (sp w u v q) B + (q - 1) = wt (sp w u v 1) B := by
      have : ∀ x ∈ B, sp w u v 1 x = sp w u v q x + if x = v then q - 1 else 0 := by
        intro x hx
        have hxu : x ≠ u := fun h => huB (h ▸ hx)
        by_cases hxv : x = v
        · subst hxv; rw [sp_v, sp_v, ite_eq_left rfl]; omega
        · rw [sp_other hxu hxv, sp_other hxu hxv, ite_eq_right hxv, add_zero]
      unfold wt
      rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq', ite_eq_left hvB]
    have h2 := tau_le (w := sp w u v q) hB
    rw [eq_.1] at h2
    omega
  have hwu1 : w u = 1 := by omega
  have hwv1 : w v = 1 := by omega
  have hsp1 : sp w u v 1 = w := by rw [← hwu1]; exact sp_self huv
  have hq' : q = 2 := by omega
  have hdeg : ∀ x, load (Pv + Pu) x = 2 * w x := by
    intro x
    obtain ⟨B, hB, hxB⟩ : ∃ B ∈ M, x ∈ B ∨ x ∉ ground G := by
      by_cases hx : x ∈ ground G
      · obtain ⟨B, hB, h⟩ := exists_mc hwL (S.pos hwL hx)
        exact ⟨B, hB, Or.inl h⟩
      · obtain ⟨B, hB⟩ := hM
        exact ⟨B, hB, Or.inr hx⟩
    have hsum : load (Pv + Pu) x = load Pv x + load Pu x := Multiset.countP_add _ _ _
    rw [hsum]
    rcases hxB with hxB | hx
    · rw [(hsatv B hB).1 x hxB, (hsatu B hB).1 x hxB]
      by_cases hxv : x = v
      · subst hxv; rw [sp_v, sp_v]; omega
      · by_cases hxu : x = u
        · subst hxu; rw [sp_u huv, sp_u huv]; omega
        · rw [sp_other hxu hxv, sp_other hxu hxv]; omega
    · have hwx : w x = 0 := by
        by_contra h
        exact hx (Setup.mem_ground_of_pos hwL (Nat.pos_of_ne_zero h))
      have h1 : ∀ a P, IsPacking G a P → load P x = 0 := fun a P hP =>
        Multiset.countP_eq_zero.mpr fun E hE h => hx (subset_ground (hP.1 E hE) h)
      rw [h1 _ _ hPv, h1 _ _ hPu, hwx]
  have hmem : ∀ E ∈ Pv + Pu, E ∈ G ∧ ∀ B ∈ M, (E ∩ B).card = 1 := by
    intro E hE
    rcases Multiset.mem_add.mp hE with h | h
    · exact ⟨hPv.1 E h, fun B hB => (hsatv B hB).2 E h⟩
    · exact ⟨hPu.1 E h, fun B hB => (hsatu B hB).2 E h⟩
  have htight : ∀ E ∈ Pv + Pu, E.card = 3 ∧ ∃ B, IsCover G B ∧ E ⊆ B ∧ wt w B = t + 1 := by
    intro E hE
    obtain ⟨hEG, h1⟩ := hmem E hE
    refine hwL.mate S.rank hEG (fun x hx => S.pos hwL (subset_ground hEG hx)) (fun B hB e => ?_)
    have hc : IsCover G (B ∩ ground G) := isCover_inter_ground hB
    have h2 : wt w (B ∩ ground G) ≤ wt w B := sum_le_sum_of_subset inter_subset_left
    have h3 := tau_le (w := w) hc
    have h4 := h1 _ (mem_mc.mpr ⟨inter_subset_right, hc, by omega⟩)
    have : E ∩ (B ∩ ground G) = E ∩ B := by
      rw [← inter_assoc, inter_right_comm, inter_eq_left.mpr (subset_ground hEG)]
    rwa [this] at h4
  have hPcard : Multiset.card (Pv + Pu) = 2 * t := by rw [Multiset.card_add, hPvc, hPuc]; ring
  have hothers : ∀ E ∈ Pv + Pu, ∀ B, IsCover G B → E ⊆ B → wt w B = t + 1 →
      ∀ E' ∈ (Pv + Pu).erase E, (E' ∩ B).card = 1 := by
    intro E hE B hB hEB hBw E' hE'
    have h3 := (htight E hE).1
    have hsum : ((Pv + Pu).map (fun F => (F ∩ B).card)).sum = 2 * t + 2 := by
      rw [← sum_load]
      simp only [hdeg]
      rw [← mul_sum]
      change 2 * wt w B = _
      omega
    have hcons := Multiset.cons_erase hE
    set R := (Pv + Pu).erase E with hR
    rw [← hcons, Multiset.map_cons, Multiset.sum_cons, inter_eq_left.mpr hEB, h3] at hsum
    have hRc : Multiset.card R + 1 = 2 * t := by
      rw [← hPcard, ← hcons, Multiset.card_cons]
    have h1 : ∀ F ∈ R, 1 ≤ (F ∩ B).card := fun F hF =>
      (hB F (hmem F (hcons ▸ Multiset.mem_cons_of_mem hF)).1).card_pos
    have h2 := add_card_le_sum_map h1 hE'
    have := h1 E' hE'
    omega
  have hmate : ∀ E ∈ Pv + Pu, ∃ B, IsCover G B ∧ E ⊆ B ∧ wt w B = t + 1 ∧
      ∀ E' ∈ (Pv + Pu).erase E, (E' ∩ B).card = 1 := by
    intro E hE
    obtain ⟨-, B, hB, hEB, hBw⟩ := htight E hE
    exact ⟨B, hB, hEB, hBw, hothers E hE B hB hEB hBw⟩
  have hnd : (Pv + Pu).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro E
    by_contra hc
    have hE : E ∈ Pv + Pu := Multiset.count_pos.mp (by omega)
    obtain ⟨B, -, hEB, -, h⟩ := hmate E hE
    have h' : E ∈ (Pv + Pu).erase E := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
    have h1 := h E h'
    rw [inter_eq_left.mpr hEB, (htight E hE).1] at h1
    omega
  set F : Finset (Finset V) := ⟨Pv + Pu, hnd⟩ with hF
  have hmemF : ∀ E, E ∈ F ↔ E ∈ Pv + Pu := fun E => Iff.rfl
  have hFdeg : ∀ x, (F.filter (fun E => x ∈ E)).card = 2 * w x := by
    intro x
    rw [← hdeg x]; unfold load; rw [Multiset.countP_eq_card_filter]; rfl
  -- neighbours through the doubled vertex of each endpoint packing
  have hnbr : ∀ (a : V → ℕ) (P : Multiset (Finset V)) (x y : V), IsPacking G a P →
      Multiset.card P = t → P.Nodup →
      (∀ E ∈ P, E ∈ Pv + Pu) → y ∈ ground G → a y = 0 → a x = 2 → y ≠ x →
      (∀ z, z ≠ x → z ≠ y → a z = w z) → w x = 1 → w y = 1 →
      (∀ B ∈ M, ∀ z ∈ B, load P z = a z) →
      ∃ T₁ ∈ F, ∃ T₂ ∈ F, T₁ ≠ T₂ ∧ x ∈ T₁ ∧ x ∈ T₂ ∧ y ∉ T₁ ∧ y ∉ T₂ ∧
        (∀ z ∈ T₁, w z = 1) ∧ ∀ z ∈ T₂, w z = 1 := by
    intro a P x y hP hPc hPnd hsubP hy hay hax hyx haz hwx hwy hsatP
    have hxg : x ∈ ground G := by
      obtain ⟨B, hB, hxB⟩ := exists_mc hwL (show 0 < w x by omega)
      exact (mem_mc.mp hB).1 hxB
    have hload : ∀ z ∈ ground G, load P z = a z := by
      intro z hz
      obtain ⟨B, hB, h⟩ := exists_mc hwL (S.pos hwL hz)
      exact hsatP B hB z h
    set Q : Finset (Finset V) := (⟨P, hPnd⟩ : Finset (Finset V)) with hQ
    have hQdeg : ∀ z, (Q.filter (fun E => z ∈ E)).card = load P z := fun z => by
      unfold load; rw [Multiset.countP_eq_card_filter]; rfl
    obtain ⟨T₁, T₂, hne, hT⟩ := card_eq_two.mp
      (show (Q.filter (fun E => x ∈ E)).card = 2 by rw [hQdeg, hload x hxg, hax])
    have hT₁ : T₁ ∈ P ∧ x ∈ T₁ := by
      have : T₁ ∈ Q.filter (fun E => x ∈ E) := by rw [hT]; simp
      exact mem_filter.mp this
    have hT₂ : T₂ ∈ P ∧ x ∈ T₂ := by
      have : T₂ ∈ Q.filter (fun E => x ∈ E) := by rw [hT]; simp
      exact mem_filter.mp this
    have hyP : ∀ E ∈ P, y ∉ E := by
      intro E hE
      exact Multiset.countP_eq_zero.mp (show load P y = 0 by rw [hload y hy, hay]) E hE
    have hunit : ∀ T T', T ∈ P → x ∈ T → T' ∈ P → x ∈ T' → T ≠ T' → ∀ z ∈ T, w z = 1 := by
      intro T T' hTP hxT hT'P hxT' hTT z hz
      by_cases hzx : z = x
      · rw [hzx, hwx]
      have hzy : z ≠ y := fun h => hyP T hTP (h ▸ hz)
      have hzg : z ∈ ground G := subset_ground (hP.1 T hTP) hz
      have hle : (Q.filter (fun E => z ∈ E)).card ≤ 1 := by
        rw [card_le_one]
        intro E hE E' hE'
        rw [mem_filter] at hE hE'
        have hTz : ∀ E, E ∈ P → z ∈ E → E = T := by
          intro E hE hzE
          by_contra hne'
          obtain ⟨B, hB, hEB, hBw, hm⟩ := hmate E (hsubP E hE)
          have hxB : x ∈ B := by
            have h1 := add_card_le_sum_map (P := P) (f := fun F => (F ∩ B).card)
              (fun F hF => (hB F (hP.1 F hF)).card_pos) hE
            rw [← sum_load, inter_eq_left.mpr hEB, (htight E (hsubP E hE)).1, hPc] at h1
            have h2 : ∑ z ∈ B, load P z ≤ wt a B := sum_le_sum fun z _ => hP.2 z
            have h3 : wt a B + (if y ∈ B then 1 else 0) =
                wt w B + (if x ∈ B then 1 else 0) := by
              have : ∀ z ∈ B, a z + (if z = y then 1 else 0) = w z + if z = x then 1 else 0 := by
                intro z _
                by_cases hzx : z = x
                · rw [hzx, ite_eq_right hyx.symm, ite_eq_left rfl, hax, hwx]
                · by_cases hzy : z = y
                  · rw [hzy, ite_eq_left rfl, ite_eq_right hyx, hay, hwy]
                  · rw [ite_eq_right hzy, ite_eq_right hzx, haz z hzx hzy]
              have h := sum_congr rfl this
              simpa only [wt, sum_add_distrib, sum_ite_eq'] using h
            by_contra hxB
            rw [ite_eq_right hxB] at h3
            split_ifs at h3 <;> omega
          have h1 : (T ∩ B).card = 1 := hm T ((Multiset.mem_erase_of_ne (Ne.symm hne')).mpr
            (hsubP T hTP))
          have h2 : 1 < (T ∩ B).card := one_lt_card.mpr
            ⟨x, mem_inter.mpr ⟨hxT, hxB⟩, z, mem_inter.mpr ⟨hz, hEB hzE⟩, Ne.symm hzx⟩
          omega
        rw [hTz E hE.1 hE.2, hTz E' hE'.1 hE'.2]
      rw [hQdeg, hload z hzg, haz z hzx hzy] at hle
      have := S.pos hwL hzg
      omega
    exact ⟨T₁, hsubP _ hT₁.1, T₂, hsubP _ hT₂.1, hne, hT₁.2, hT₂.2, hyP _ hT₁.1, hyP _ hT₂.1,
      hunit T₁ T₂ hT₁.1 hT₁.2 hT₂.1 hT₂.2 hne, hunit T₂ T₁ hT₂.1 hT₂.2 hT₁.1 hT₁.2 hne.symm⟩
  refine ⟨F, ?_⟩
  refine
    { sub := fun E hE => (hmem E hE).1
      card := hPcard
      three := fun E hE => (htight E hE).1
      deg := hFdeg
      mate := fun E hE => by
        obtain ⟨B, hB, hEB, hBw, h⟩ := hmate E hE
        exact ⟨B, hB, hEB, hBw, fun E' hE' hne => h E' ((Multiset.mem_erase_of_ne hne).mpr hE')⟩
      minc := fun B hB E hE => (hmem E hE).2 B hB
      wu := hwu1
      wv := hwv1
      nbr_v := hnbr _ Pv v u hPv hPvc (Multiset.nodup_of_le (Multiset.le_add_right _ _) hnd)
        (fun E hE => Multiset.mem_add.mpr (Or.inl hE)) hu (sp_u huv 0)
        (by rw [sp_v]; omega) huv (fun z h₁ h₂ => sp_other h₂ h₁ 0) hwv1 hwu1
        (fun B hB => (hsatv B hB).1)
      nbr_u := hnbr _ Pu u v hPu hPuc (Multiset.nodup_of_le (Multiset.le_add_left _ _) hnd)
        (fun E hE => Multiset.mem_add.mpr (Or.inr hE)) hv
        (by rw [sp_v]; omega) (by rw [sp_u huv]; exact hq') huv.symm
        (fun z h₁ h₂ => sp_other h₁ h₂ q) hwu1 hwv1 (fun B hB => (hsatu B hB).1) }

/-! ## Labels and heavy vertices -/

/-- A vertex with an inclusion-minimal label shares it with another vertex. -/
lemma Setup.exists_twin {G : Finset (Finset V)} (S : Setup G) {w : V → ℕ} (h : LeastGap G w)
    {x : V} (hx : x ∈ ground G) (hmin : ∀ v ∈ ground G, lab G w v ⊆ lab G w x →
      lab G w v = lab G w x) : ∃ y ∈ ground G, y ≠ x ∧ lab G w y = lab G w x := by
  by_contra hc
  set t := tau G w with ht
  have h0 : ∅ ∉ G := gap_empty_notMem h.1
  obtain ⟨y, hy, -, h3, hload, htot⟩ := h.frac S.rank (S.cgm G S.clutter S.packing)
  have hsing : {x} ∉ G := by
    intro hx1
    have hwx : (0 : ℚ) < w x := by exact_mod_cast S.pos h hx
    obtain ⟨E, hE, hne⟩ := exists_ne_zero_of_sum_ne_zero ((hload x).trans_ne hwx.ne')
    rw [mem_filter] at hE
    have := S.clutter _ hx1 E hE.1 (singleton_subset_iff.mpr hE.2)
    have h1 := h3 E hE.1 hne
    rw [← this, card_singleton] at h1
    omega
  set K := minor G ∅ {x} with hK
  have hmemK : ∀ F ∈ K, ∃ E ∈ G, E \ {x} = F := by
    intro F hF
    obtain ⟨E, hE, -, e⟩ := mem_rawMinor.mp (mem_minimals.mp hF).1
    exact ⟨E, hE, e⟩
  have h0K : ∅ ∉ K := by
    intro hF
    obtain ⟨E, hE, e⟩ := hmemK _ hF
    rcases subset_singleton_iff.mp (sdiff_eq_empty_iff_subset.mp e) with rfl | rfl
    exacts [h0 hE, hsing hE]
  have htK : t ≤ tau K w := by
    refine le_tau h0K fun B hB => tau_le fun E hE => ?_
    have : E \ {x} ∈ rawMinor G ∅ {x} := mem_rawMinor.mpr ⟨E, hE, by simp, rfl⟩
    obtain ⟨F, hF, hFs⟩ := exists_minimals_subset this
    exact (hB F hF).mono (inter_subset_inter_right (hFs.trans sdiff_subset))
  obtain ⟨P, hP, hPc⟩ := not_not.mp (S.no_gap_contract hx w)
  obtain ⟨Q, hQ, hQc⟩ := hP.exact (le_trans htK hPc)
  choose! f hfG hfe using hmemK
  set R := Q.map (fun F => f F) with hR
  have hRG : ∀ E ∈ R, E ∈ G := by
    intro E hE
    obtain ⟨F, hF, rfl⟩ := Multiset.mem_map.mp hE
    exact hfG F (hQ.1 F hF)
  have hRc : Multiset.card R = t := by rw [hR, Multiset.card_map, hQc]
  have hRload : ∀ v, v ≠ x → load R v ≤ w v := by
    intro v hv
    refine le_trans (le_of_eq ?_) (hQ.2 v)
    unfold load
    rw [hR, Multiset.countP_map, Multiset.countP_eq_card_filter]
    congr 1
    refine Multiset.filter_congr fun F hF => ?_
    conv_rhs => rw [← hfe F (hQ.1 F hF)]
    simp [hv]
  have hsat : ∀ v ∈ ground G, v ≠ x → load R v = w v := by
    intro v hv hvx
    obtain ⟨B, hB, hvB, hxB⟩ : ∃ B ∈ mc G w, v ∈ B ∧ x ∉ B := by
      by_contra hn
      have hsub : lab G w v ⊆ lab G w x := by
        intro B hB
        rw [lab, mem_filter] at hB ⊢
        exact ⟨hB.1, by_contra fun hxB => hn ⟨B, hB.1, hB.2, hxB⟩⟩
      exact hc ⟨v, hv, hvx, hmin v hv hsub⟩
    have hB' := mem_mc.mp hB
    exact (saturate (P := R) (w := w) (B := B) (fun E hE => hB'.2.1 E (hRG E hE))
      (fun z hz => hRload z fun e => hxB (e ▸ hz)) (by rw [hB'.2.2, hRc])).1 v hvB
  have hxload : load R x ≤ w x := by
    have h1 : ∑ v, load R v ≤ 3 * t := by
      rw [sum_load]
      have h2 := Multiset.sum_le_card_nsmul (R.map fun E => (E ∩ univ).card) 3 (by
        intro n hn
        obtain ⟨E, hE, rfl⟩ := Multiset.mem_map.mp hn
        rw [inter_univ]; exact S.rank E (hRG E hE))
      rwa [Multiset.card_map, hRc, smul_eq_mul, mul_comm] at h2
    have h2 : ∑ v ∈ univ.erase x, load R v = ∑ v ∈ univ.erase x, w v := by
      refine sum_congr rfl fun v hv => ?_
      have hvx := (mem_erase.mp hv).1
      by_cases hvg : v ∈ ground G
      · exact hsat v hvg hvx
      · have h3 : load R v = 0 := Multiset.countP_eq_zero.mpr fun E hE hvE =>
          hvg (subset_ground (hRG E hE) hvE)
        have h4 : ¬ 0 < w v := fun hp => hvg (Setup.mem_ground_of_pos h hp)
        omega
    have h3 := sum_erase_add univ (load R) (mem_univ x)
    have h4 := sum_erase_add univ w (mem_univ x)
    unfold total at htot
    omega
  refine h.1 ⟨R, ⟨hRG, fun v => ?_⟩, hRc.ge⟩
  by_cases hvx : v = x
  · rw [hvx]; exact hxload
  · exact hRload v hvx

/-- The packing property forces some capacity to be at least two. -/
lemma Setup.exists_heavy {G : Finset (Finset V)} (S : Setup G) {w : V → ℕ} (h : LeastGap G w) :
    ∃ x, 2 ≤ w x := by
  by_contra hc
  have h0 : ∅ ∉ G := gap_empty_notMem h.1
  have hcov := isCoverNumber_tau h0 (fun _ => 1)
  obtain ⟨P, hP, hPc⟩ := S.packing ∅ ∅ _ (by rwa [minor_empty_empty S.clutter])
  rw [minor_empty_empty S.clutter] at hP
  refine h.1 ⟨P, ⟨hP.1, fun v => ?_⟩, ?_⟩
  · by_cases hv : v ∈ ground G
    · have := S.pos h hv
      have h1 : load P v ≤ 1 := hP.2 v
      omega
    · have : load P v = 0 := Multiset.countP_eq_zero.mpr fun E hE hvE =>
        hv (subset_ground (hP.1 E hE) hvE)
      omega
  · rw [hPc]
    refine le_tau h0 fun B hB => le_trans (tau_le hB) (sum_le_sum fun v _ => ?_)
    have : ¬ 2 ≤ w v := fun h => hc ⟨v, h⟩
    omega

/-! ## Properties of the linear family -/

section Family

variable {G F : Finset (Finset V)} {w : V → ℕ} {t : ℕ} {u v : V}

omit [Fintype V] in
lemma Fam.linear (hF : Fam G w t u v F) {E E' : Finset V} (hE : E ∈ F) (hE' : E' ∈ F)
    (hne : E ≠ E') {x y : V} (hx : x ∈ E) (hx' : x ∈ E') (hy : y ∈ E) (hy' : y ∈ E') : x = y := by
  obtain ⟨B, -, hEB, -, h⟩ := hF.mate E hE
  exact card_le_one.mp (h E' hE' hne.symm).le x (mem_inter.mpr ⟨hx', hEB hx⟩) y
    (mem_inter.mpr ⟨hy', hEB hy⟩)

omit [Fintype V] in
lemma Fam.mate_sum (hF : Fam G w t u v F) {B : Finset V} (hB : wt w B = t + 1) :
    ∑ E ∈ F, (E ∩ B).card = 2 * t + 2 := by
  rw [← sum_deg]
  simp only [hF.deg]
  rw [← mul_sum]
  unfold wt at hB
  omega

omit [Fintype V] in
private lemma third_vertex {T : Finset V} (h : T.card = 3) {a b : V} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≠ b) : ∃ p, p ≠ a ∧ p ≠ b ∧ T = {a, b, p} := by
  have h1 : ((T.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, h]
  obtain ⟨p, hp⟩ := card_eq_one.mp h1
  have hp' : p ∈ (T.erase a).erase b := hp ▸ mem_singleton_self p
  simp only [mem_erase] at hp'
  refine ⟨p, hp'.2.1, hp'.1, ?_⟩
  rw [← hp, insert_erase (mem_erase.mpr ⟨hab.symm, hb⟩), insert_erase ha]

/-- No three members meet in pairs at three different vertices. -/
lemma Fam.no_triangle (S : Setup G) (hw : LeastGap G w) (ht : tau G w = t)
    (hF : Fam G w t u v F) {T₁ T₂ T₃ : Finset V} (h1 : T₁ ∈ F) (h2 : T₂ ∈ F) (h3 : T₃ ∈ F)
    {a b c : V} (a1 : a ∈ T₁) (a2 : a ∈ T₂) (b1 : b ∈ T₁) (b3 : b ∈ T₃) (c2 : c ∈ T₂)
    (c3 : c ∈ T₃) (n12 : T₁ ≠ T₂) (n13 : T₁ ≠ T₃) (n23 : T₂ ≠ T₃) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : False := by
  have cT1 : c ∉ T₁ := fun h => hac (hF.linear h1 h2 n12 a1 a2 h c2)
  have bT2 : b ∉ T₂ := fun h => hab (hF.linear h1 h2 n12 a1 a2 b1 h)
  have aT3 : a ∉ T₃ := fun h => hab (hF.linear h1 h3 n13 a1 h b1 b3)
  obtain ⟨p₁, p1a, p1b, e1⟩ := third_vertex (hF.three _ h1) a1 b1 hab
  obtain ⟨p₂, p2a, p2c, e2⟩ := third_vertex (hF.three _ h2) a2 c2 hac
  obtain ⟨p₃, p3b, p3c, e3⟩ := third_vertex (hF.three _ h3) b3 c3 hbc
  have p11 : p₁ ∈ T₁ := by simp [e1]
  have p22 : p₂ ∈ T₂ := by simp [e2]
  have p33 : p₃ ∈ T₃ := by simp [e3]
  have p1T2 : p₁ ∉ T₂ := fun h => p1a (hF.linear h1 h2 n12 p11 h a1 a2)
  -- minimum covers through the shared vertices
  have single : ∀ {B T : Finset V}, (T ∩ B).card = 1 → ∀ {x y : V}, x ∈ T → x ∈ B → y ∈ T →
      y ≠ x → y ∉ B := by
    intro B T h x y hx hxB hy hne hyB
    exact hne (card_le_one.mp h.le y (mem_inter.mpr ⟨hy, hyB⟩) x (mem_inter.mpr ⟨hx, hxB⟩))
  have hpos : ∀ E ∈ F, ∀ x ∈ E, 0 < w x := fun E hE x hx =>
    S.pos hw (subset_ground (hF.sub hE) hx)
  set X : Finset V := {a, b, c, p₁, p₂, p₃} with hX
  have pair : ∀ (s q : V) (T T' : Finset V), T ∈ F → T' ∈ F → s ∈ T → s ∈ T' →
      (∀ x ∈ X, x ∈ T ∨ x ∈ T' ∨ x = q) →
      ∀ E ∈ G, E ⊆ X → s ∈ E ∨ q ∈ E := by
    intro s q T T' hT hT' hsT hsT' hcover E hE hEX
    obtain ⟨B, hB, hsB⟩ := exists_mc hw (hpos T hT s hsT)
    have key : ∀ x ∈ X, x ∈ B → x = s ∨ x = q := by
      intro x hx hxB
      rcases hcover x hx with h | h | h
      · exact Or.inl (by_contra fun hne => single (hF.minc B hB T hT) hsT hsB h hne hxB)
      · exact Or.inl (by_contra fun hne => single (hF.minc B hB T' hT') hsT' hsB h hne hxB)
      · exact Or.inr h
    obtain ⟨z, hz⟩ := (mem_mc.mp hB).2.1 E hE
    rw [mem_inter] at hz
    rcases key z (hEX hz.1) hz.2 with rfl | rfl
    exacts [Or.inl hz.1, Or.inr hz.1]
  have hXa : ∀ E ∈ G, E ⊆ X → a ∈ E ∨ p₃ ∈ E := by
    refine pair a p₃ T₁ T₂ h1 h2 a1 a2 ?_
    simp [hX, e1, e2]
  have hXb : ∀ E ∈ G, E ⊆ X → b ∈ E ∨ p₂ ∈ E := by
    refine pair b p₂ T₁ T₃ h1 h3 b1 b3 ?_
    simp [hX, e1, e3]
  have hXc : ∀ E ∈ G, E ⊆ X → c ∈ E ∨ p₁ ∈ E := by
    refine pair c p₁ T₂ T₃ h2 h3 c2 c3 ?_
    simp [hX, e2, e3]
  -- the mate of each of the three triples restricts to it
  have mateX : ∀ T ∈ F, (∀ B, IsCover G B → T ⊆ B → (∀ E ∈ F, E ≠ T → (E ∩ B).card = 1) →
      ∀ x ∈ X, x ∈ B → x ∈ T) → ∀ E ∈ G, E ⊆ X → (E ∩ T).Nonempty := by
    intro T hT h E hE hEX
    obtain ⟨B, hB, hTB, -, hothers⟩ := hF.mate T hT
    obtain ⟨z, hz⟩ := hB E hE
    rw [mem_inter] at hz
    exact ⟨z, mem_inter.mpr ⟨hz.1, h B hB hTB hothers z (hEX hz.1) hz.2⟩⟩
  have m1 : ∀ E ∈ G, E ⊆ X → (E ∩ T₁).Nonempty := by
    refine mateX T₁ h1 fun B _ hTB ho x hx hxB => ?_
    have o2 := ho T₂ h2 n12.symm
    have o3 := ho T₃ h3 n13.symm
    have hc : c ∉ B := single o2 a2 (hTB a1) c2 hac.symm
    have hp2 : p₂ ∉ B := single o2 a2 (hTB a1) p22 p2a
    have hp3 : p₃ ∉ B := single o3 b3 (hTB b1) p33 p3b
    simp only [hX, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [a1, b1, absurd hxB hc, p11, absurd hxB hp2, absurd hxB hp3]
  have m2 : ∀ E ∈ G, E ⊆ X → (E ∩ T₂).Nonempty := by
    refine mateX T₂ h2 fun B _ hTB ho x hx hxB => ?_
    have o1 := ho T₁ h1 n12
    have o3 := ho T₃ h3 n23.symm
    have hb : b ∉ B := single o1 a1 (hTB a2) b1 hab.symm
    have hp1 : p₁ ∉ B := single o1 a1 (hTB a2) p11 p1a
    have hp3 : p₃ ∉ B := single o3 c3 (hTB c2) p33 p3c
    simp only [hX, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [a2, absurd hxB hb, c2, absurd hxB hp1, p22, absurd hxB hp3]
  have m3 : ∀ E ∈ G, E ⊆ X → (E ∩ T₃).Nonempty := by
    refine mateX T₃ h3 fun B _ hTB ho x hx hxB => ?_
    have o1 := ho T₁ h1 n13
    have o2 := ho T₂ h2 n23
    have ha : a ∉ B := single o1 b1 (hTB b3) a1 hab
    have hp1 : p₁ ∉ B := single o1 b1 (hTB b3) p11 p1b
    have hp2 : p₂ ∉ B := single o2 c2 (hTB c3) p22 p2c
    simp only [hX, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [absurd hxB ha, b3, c3, absurd hxB hp1, absurd hxB hp2, p33]
  -- two disjoint edges inside the six vertices
  set K := minor G Xᶜ ∅ with hK
  have eK : K = G.filter (fun E => Disjoint E Xᶜ) := minor_empty S.clutter _
  have memK : ∀ E, E ∈ K ↔ E ∈ G ∧ E ⊆ X := by
    intro E
    rw [eK, mem_filter, disjoint_compl_right_iff]
  have h0K : ∅ ∉ K := fun h => gap_empty_notMem hw.1 ((memK _).mp h).1
  have htau : 2 ≤ tau K (fun _ => 1) := by
    refine le_tau h0K fun B hB => ?_
    have hwt : wt (fun _ => 1) B = B.card := by simp [wt]
    rw [hwt]
    by_contra hlt
    have hle : B.card ≤ 1 := by omega
    have mk : ∀ T ∈ F, (∀ x ∈ T, x ∈ X) → ∃ z ∈ T, z ∈ B := by
      intro T hT hTX
      obtain ⟨z, hz⟩ := hB T ((memK _).mpr ⟨hF.sub hT, hTX⟩)
      exact ⟨z, (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
    obtain ⟨z, z1, zB⟩ := mk T₁ h1 (by simp [e1, hX])
    obtain ⟨z', z2, z'B⟩ := mk T₂ h2 (by simp [e2, hX])
    obtain ⟨z'', z3, z''B⟩ := mk T₃ h3 (by simp [e3, hX])
    rw [card_le_one.mp hle z' z'B z zB] at z2
    rw [card_le_one.mp hle z'' z''B z zB] at z3
    rw [e1] at z1
    simp only [mem_insert, mem_singleton] at z1
    rcases z1 with rfl | rfl | rfl
    exacts [aT3 z3, bT2 z2, p1T2 z2]
  obtain ⟨P, hP, hPc⟩ := S.packing Xᶜ ∅ _ (isCoverNumber_tau h0K _)
  obtain ⟨E₁, hE₁⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Multiset.card P by
    rw [hPc]; omega)
  obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem hE₁
  obtain ⟨E₂, hE₂⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < Multiset.card Q by
    rw [Multiset.card_cons] at hPc; omega)
  have k1 := (memK E₁).mp (hP.1 E₁ (Multiset.mem_cons_self _ _))
  have k2 := (memK E₂).mp (hP.1 E₂ (Multiset.mem_cons_of_mem hE₂))
  have disj : ∀ z, z ∈ E₁ → z ∉ E₂ := by
    intro z z1 z2
    have hl : load (E₁ ::ₘ Q) z ≤ 1 := hP.2 z
    have : 0 < load Q z := Multiset.countP_pos.mpr ⟨E₂, hE₂, z2⟩
    have e : load (E₁ ::ₘ Q) z = load Q z + 1 := by simp [load, z1]
    omega
  have notsub : ∀ T : Finset V, (∀ E ∈ G, E ⊆ X → (E ∩ T).Nonempty) →
      ∀ E E' : Finset V, E' ∈ G → E' ⊆ X → (∀ z, z ∈ E → z ∉ E') → T ⊆ E → False := by
    intro T hm E E' hE' hE'X hd hTE
    obtain ⟨z, hz⟩ := hm E' hE' hE'X
    rw [mem_inter] at hz
    exact hd z (hTE hz.2) hz.1
  -- hence the three shared vertices form an edge
  have hD : {a, b, c} ∈ G := by
    have full : ∀ E ∈ G, a ∈ E → b ∈ E → c ∈ E → {a, b, c} ∈ G := by
      intro E hE ha hb hc
      have hsub : {a, b, c} ⊆ E := by simp [insert_subset_iff, ha, hb, hc]
      have h3' : ({a, b, c} : Finset V).card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
      rwa [eq_of_subset_of_card_le hsub (h3' ▸ S.rank E hE)]
    have s1 : ∀ E : Finset V, a ∈ E → b ∈ E → p₁ ∈ E → T₁ ⊆ E := by
      intro E x y z; simp [e1, insert_subset_iff, x, y, z]
    have s2 : ∀ E : Finset V, a ∈ E → c ∈ E → p₂ ∈ E → T₂ ⊆ E := by
      intro E x y z; simp [e2, insert_subset_iff, x, y, z]
    have s3 : ∀ E : Finset V, b ∈ E → c ∈ E → p₃ ∈ E → T₃ ⊆ E := by
      intro E x y z; simp [e3, insert_subset_iff, x, y, z]
    have d' : ∀ z, z ∈ E₂ → z ∉ E₁ := fun z h2 h1 => disj z h1 h2
    have A1 := hXa E₁ k1.1 k1.2
    have B1 := hXb E₁ k1.1 k1.2
    have C1 := hXc E₁ k1.1 k1.2
    have A2 := hXa E₂ k2.1 k2.2
    have B2 := hXb E₂ k2.1 k2.2
    have C2 := hXc E₂ k2.1 k2.2
    have other : ∀ {x y : V}, (x ∈ E₁ ∨ y ∈ E₁) → (x ∈ E₂ ∨ y ∈ E₂) → x ∉ E₁ → y ∈ E₁ ∧ x ∈ E₂ := by
      intro x y h1 h2 hx
      have hy := h1.resolve_left hx
      exact ⟨hy, h2.resolve_right (disj y hy)⟩
    have other' : ∀ {x y : V}, (x ∈ E₂ ∨ y ∈ E₂) → x ∈ E₁ → y ∈ E₂ := by
      intro x y h2 hx
      exact h2.resolve_left (disj x hx)
    by_cases ha : a ∈ E₁ <;> by_cases hb : b ∈ E₁ <;> by_cases hc : c ∈ E₁
    · exact full E₁ k1.1 ha hb hc
    · exact (notsub T₁ m1 E₁ E₂ k2.1 k2.2 disj (s1 _ ha hb (other C1 C2 hc).1)).elim
    · exact (notsub T₂ m2 E₁ E₂ k2.1 k2.2 disj (s2 _ ha hc (other B1 B2 hb).1)).elim
    · exact (notsub T₃ m3 E₂ E₁ k1.1 k1.2 d'
        (s3 _ (other B1 B2 hb).2 (other C1 C2 hc).2 (other' A2 ha))).elim
    · exact (notsub T₃ m3 E₁ E₂ k2.1 k2.2 disj (s3 _ hb hc (other A1 A2 ha).1)).elim
    · exact (notsub T₂ m2 E₂ E₁ k1.1 k1.2 d'
        (s2 _ (other A1 A2 ha).2 (other C1 C2 hc).2 (other' B2 hb))).elim
    · exact (notsub T₁ m1 E₂ E₁ k1.1 k1.2 d'
        (s1 _ (other A1 A2 ha).2 (other B1 B2 hb).2 (other' C2 hc))).elim
    · exact full E₂ k2.1 (other A1 A2 ha).2 (other B1 B2 hb).2 (other C1 C2 hc).2
  -- the mate of that edge is too expensive
  have dpos : ∀ x ∈ ({a, b, c} : Finset V), 0 < w x := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hpos T₁ h1 _ a1, hpos T₁ h1 _ b1, hpos T₂ h2 _ c2]
  obtain ⟨-, B, hB, hDB, hBw⟩ := hw.mate S.rank hD dpos (fun B hB e => by
    refine le_antisymm (card_le_one.mpr fun x hx y hy => ?_) (hB _ hD).card_pos
    rw [mem_inter] at hx hy
    have hB' : IsCover G (B ∩ ground G) := isCover_inter_ground hB
    have hwB : wt w (B ∩ ground G) ≤ wt w B := sum_le_sum_of_subset inter_subset_left
    have hm : B ∩ ground G ∈ mc G w :=
      mem_mc.mpr ⟨inter_subset_right, hB', le_antisymm (e ▸ hwB) (tau_le hB')⟩
    by_contra hne
    have mem' : ∀ z, z ∈ ({a, b, c} : Finset V) → z ∈ B → z ∈ B ∩ ground G := fun z hz hzB =>
      mem_inter.mpr ⟨hzB, subset_ground hD hz⟩
    have two : ∀ T ∈ F, x ∈ T → y ∈ T → False := fun T hT xT yT =>
      hne (card_le_one.mp (hF.minc _ hm T hT).le x (mem_inter.mpr ⟨xT, mem' x hx.1 hx.2⟩) y
        (mem_inter.mpr ⟨yT, mem' y hy.1 hy.2⟩))
    have hx1 := hx.1
    have hy1 := hy.1
    simp only [mem_insert, mem_singleton] at hx1 hy1
    rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
    exacts [hne rfl, two T₁ h1 a1 b1, two T₂ h2 a2 c2, two T₁ h1 b1 a1, hne rfl,
      two T₃ h3 b3 c3, two T₂ h2 c2 a2, two T₃ h3 c3 b3, hne rfl])
  rw [ht] at hBw
  have hsum := hF.mate_sum hBw
  have two : ∀ T ∈ F, ∀ x y : V, x ≠ y → x ∈ T → y ∈ T → x ∈ B → y ∈ B → 2 ≤ (T ∩ B).card :=
    fun T _ x y hne xT yT xB yB =>
      one_lt_card.mpr ⟨x, mem_inter.mpr ⟨xT, xB⟩, y, mem_inter.mpr ⟨yT, yB⟩, hne⟩
  have aB : a ∈ B := hDB (by simp)
  have bB : b ∈ B := hDB (by simp)
  have cB : c ∈ B := hDB (by simp)
  have hge : ∀ E ∈ F, 1 + (if E ∈ ({T₁, T₂, T₃} : Finset _) then 1 else 0) ≤ (E ∩ B).card := by
    intro E hE
    split_ifs with h
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      exacts [two _ hE a b hab a1 b1 aB bB, two _ hE a c hac a2 c2 aB cB,
        two _ hE b c hbc b3 c3 bB cB]
    · exact (hB E (hF.sub hE)).card_pos
  have hs := sum_le_sum hge
  have h3' : ({T₁, T₂, T₃} : Finset (Finset V)).card = 3 :=
    card_eq_three.mpr ⟨_, _, _, n12, n13, n23, rfl⟩
  have hsubF : ({T₁, T₂, T₃} : Finset (Finset V)) ⊆ F := by
    simp [insert_subset_iff, h1, h2, h3]
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hsubF, sum_const, sum_const, h3',
    hF.card, hsum] at hs
  simp at hs

/-- Every capacity is at most a third of the covering number. -/
lemma Fam.three_mul_le (S : Setup G) (hw : LeastGap G w) (ht : tau G w = t)
    (hF : Fam G w t u v F) (x : V) : 3 * w x ≤ t := by
  set Fx := F.filter (fun E => x ∈ E) with hFx
  have memx : ∀ T ∈ Fx, T ∈ F ∧ x ∈ T := fun T hT => mem_filter.mp hT
  set N := Fx.biUnion (fun T => T.erase x) with hN
  have hNc : N.card = 2 * Fx.card := by
    rw [hN, card_biUnion]
    · rw [sum_congr rfl fun T hT => show (T.erase x).card = 2 by
        rw [card_erase_of_mem (memx T hT).2, hF.three T (memx T hT).1]]
      rw [sum_const, smul_eq_mul, mul_comm]
    · intro T hT T' hT' hne
      refine disjoint_left.mpr fun z hz hz' => ?_
      rw [mem_erase] at hz hz'
      exact hz.1 (hF.linear (memx T hT).1 (memx T' hT').1 hne hz.2 hz'.2
        (memx T hT).2 (memx T' hT').2)
  have hex : ∀ z ∈ N, ∃ E ∈ F, z ∈ E ∧ x ∉ E := by
    intro z hz
    obtain ⟨T, hT, hzT⟩ := mem_biUnion.mp hz
    rw [mem_erase] at hzT
    have h1 : 0 < (F.filter (fun E => z ∈ E)).card :=
      card_pos.mpr ⟨T, mem_filter.mpr ⟨(memx T hT).1, hzT.2⟩⟩
    rw [hF.deg] at h1
    have h2 : 1 < (F.filter (fun E => z ∈ E)).card := by rw [hF.deg]; omega
    obtain ⟨E, hE, hne⟩ := exists_mem_ne h2 T
    rw [mem_filter] at hE
    refine ⟨E, hE.1, hE.2, fun hxE => ?_⟩
    exact hzT.1 (hF.linear hE.1 (memx T hT).1 hne hE.2 hzT.2 hxE (memx T hT).2)
  choose! g hgF hzg hxg using hex
  have hinj : Set.InjOn g N := by
    intro z hz z' hz' e
    by_contra hne
    obtain ⟨T, hT, hzT⟩ := mem_biUnion.mp (mem_coe.mp hz)
    obtain ⟨T', hT', hzT'⟩ := mem_biUnion.mp (mem_coe.mp hz')
    rw [mem_erase] at hzT hzT'
    have hz'g : z' ∈ g z := e ▸ hzg z' hz'
    have nT : T ≠ g z := fun h => hxg z hz (h ▸ (memx T hT).2)
    have nT' : T' ≠ g z := fun h => hxg z hz (h ▸ (memx T' hT').2)
    by_cases hTT : T = T'
    · subst hTT
      exact hne (hF.linear (memx T hT).1 (hgF z hz) nT hzT.2 (hzg z hz) hzT'.2 hz'g)
    · exact Fam.no_triangle S hw ht hF (memx T hT).1 (memx T' hT').1 (hgF z hz)
        (memx T hT).2 (memx T' hT').2 hzT.2 (hzg z hz) hzT'.2 hz'g hTT nT nT'
        (Ne.symm hzT.1) (Ne.symm hzT'.1) hne
  have hdisj : Disjoint Fx (N.image g) := by
    refine disjoint_left.mpr fun E hE hE' => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hE'
    exact hxg z hz (memx _ hE).2
  have hsub : Fx ∪ N.image g ⊆ F := by
    refine union_subset (filter_subset _ _) fun E hE => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hE
    exact hgF z hz
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, hNc, hF.card] at h
  have : Fx.card = 2 * w x := hF.deg x
  omega

/-- No proper nonempty subfamily has all degrees even. -/
lemma Fam.no_even (S : Setup G) (hw : LeastGap G w) (ht : tau G w = t)
    (hF : Fam G w t u v F) {A : Finset (Finset V)} (hA : A ⊆ F) (hne : A.Nonempty)
    (heven : ∀ x, Even (A.filter (fun E => x ∈ E)).card) : A = F := by
  by_contra hAF
  have h0 : ∅ ∉ G := gap_empty_notMem hw.1
  have htpos : 0 < t := ht ▸ gap_tau_pos hw.1
  obtain ⟨B₀, hB₀⟩ : (mc G w).Nonempty := by
    obtain ⟨E, hE⟩ := hne
    have h3 := hF.three E (hA hE)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < E.card by omega)
    obtain ⟨B, hB, -⟩ := exists_mc hw (S.pos hw (subset_ground (hF.sub (hA hE)) hx))
    exact ⟨B, hB⟩
  have total3 : ∀ A' ⊆ F, ∑ x, (A'.filter (fun E => x ∈ E)).card = 3 * A'.card := by
    intro A' h
    rw [sum_deg, sum_congr rfl fun E hE => show (E ∩ univ).card = 3 by
      rw [inter_univ]; exact hF.three E (h hE)]
    rw [sum_const, smul_eq_mul, mul_comm]
  have part : ∀ A' ⊆ F, A'.card < F.card → (∀ x, Even (A'.filter (fun E => x ∈ E)).card) →
      ∃ P, IsPacking G (fun x => (A'.filter (fun E => x ∈ E)).card / 2) P ∧
        2 * Multiset.card P = A'.card := by
    intro A' hA' hlt hev
    set a : V → ℕ := fun x => (A'.filter (fun E => x ∈ E)).card / 2 with ha
    have h2 : ∀ x, 2 * a x = (A'.filter (fun E => x ∈ E)).card := fun x =>
      Nat.two_mul_div_two_of_even (hev x)
    have hwt : ∀ B : Finset V, 2 * wt a B = ∑ E ∈ A', (E ∩ B).card := by
      intro B
      rw [← sum_deg, wt, mul_sum]
      exact sum_congr rfl fun x _ => h2 x
    have htot : 2 * total a = 3 * A'.card := by
      rw [← total3 A' hA', total, mul_sum]
      exact sum_congr rfl fun x _ => h2 x
    have htotw : total w = 3 * t := by
      have h1 := total3 F subset_rfl
      simp only [hF.deg] at h1
      rw [← mul_sum, hF.card] at h1
      unfold total
      omega
    have hlt' : total a < total w := by rw [hF.card] at hlt; omega
    have hup : 2 * tau G a ≤ A'.card := by
      have h1 := tau_le (w := a) (mem_mc.mp hB₀).2.1
      have h3 := hwt B₀
      rw [sum_congr rfl fun E hE => hF.minc B₀ hB₀ E (hA' hE), sum_const, smul_eq_mul,
        mul_one] at h3
      omega
    have hlow : A'.card ≤ 2 * tau G a := by
      obtain ⟨B, hB, e⟩ := (isCoverNumber_tau h0 a).1
      rw [← e, hwt, card_eq_sum_ones]
      exact sum_le_sum fun E hE => (hB E (hF.sub (hA' hE))).card_pos
    have heA : Even A'.card := by
      have : Even (3 * A'.card) := htot ▸ even_two_mul _
      rcases Nat.even_mul.mp this with h | h
      · exact absurd h (by decide)
      · exact h
    obtain ⟨P, hP, hc⟩ := hw.packs hlt'
    obtain ⟨k, hk⟩ := heA
    obtain ⟨Q, hQ, hQc⟩ := hP.exact hc
    exact ⟨Q, hQ, by omega⟩
  have hlt : A.card < F.card := card_lt_card (hA.ssubset_of_ne hAF)
  have hdeg : ∀ x, ((F \ A).filter (fun E => x ∈ E)).card + (A.filter (fun E => x ∈ E)).card =
      2 * w x := by
    intro x
    rw [← hF.deg x, ← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint),
      ← filter_union, sdiff_union_of_subset hA]
  have hc : (F \ A).card + A.card = F.card := card_sdiff_add_card_eq_card hA
  have hApos := hne.card_pos
  obtain ⟨P, hP, hPc⟩ := part A hA hlt heven
  obtain ⟨Q, hQ, hQc⟩ := part (F \ A) sdiff_subset (by omega) (fun x => by
    have h1 : Even (((F \ A).filter (fun E => x ∈ E)).card +
        (A.filter (fun E => x ∈ E)).card) := hdeg x ▸ even_two_mul _
    exact (Nat.even_add.mp h1).mpr (heven x))
  refine hw.1 ⟨P + Q, ⟨fun E hE => ?_, fun x => ?_⟩, ?_⟩
  · rcases Multiset.mem_add.mp hE with h | h
    exacts [hP.1 E h, hQ.1 E h]
  · have h1 : load P x ≤ (A.filter (fun E => x ∈ E)).card / 2 := hP.2 x
    have h2 : load Q x ≤ ((F \ A).filter (fun E => x ∈ E)).card / 2 := hQ.2 x
    have h3 := hdeg x
    have h4 : load (P + Q) x = load P x + load Q x := Multiset.countP_add _ _ _
    omega
  · rw [Multiset.card_add, ht]
    have := hF.card
    omega

/-- The family cannot be covered by three vertices. -/
lemma Fam.four_le_cover (S : Setup G) (hw : LeastGap G w) (ht : tau G w = t)
    (hF : Fam G w t u v F) {C : Finset V} (hC : ∀ E ∈ F, (E ∩ C).Nonempty) : 4 ≤ C.card := by
  by_contra hlt
  have h6 : 6 ≤ t := by
    obtain ⟨h, hh⟩ := S.exists_heavy hw
    have := Fam.three_mul_le S hw ht hF h
    omega
  have htC : t ≤ wt w C := by
    have h1 : F.card ≤ ∑ E ∈ F, (E ∩ C).card := by
      rw [card_eq_sum_ones]; exact sum_le_sum fun E hE => (hC E hE).card_pos
    rw [← sum_deg] at h1
    simp only [hF.deg] at h1
    rw [← mul_sum, hF.card] at h1
    unfold wt; omega
  -- two vertices of weight one in `C`
  have two : ∃ z₁ ∈ C, ∃ z₂ ∈ C, z₁ ≠ z₂ ∧ w z₁ = 1 ∧ w z₂ = 1 := by
    have nbr : ∀ x, (∃ T₁ ∈ F, ∃ T₂ ∈ F, T₁ ≠ T₂ ∧ x ∈ T₁ ∧ x ∈ T₂ ∧
        (∀ z ∈ T₁, w z = 1) ∧ ∀ z ∈ T₂, w z = 1) → x ∉ C →
        ∃ z₁ ∈ C, ∃ z₂ ∈ C, z₁ ≠ z₂ ∧ w z₁ = 1 ∧ w z₂ = 1 := by
      intro x ⟨T₁, h1, T₂, h2, hne, x1, x2, u1, u2⟩ hxC
      obtain ⟨z₁, hz₁⟩ := hC T₁ h1
      obtain ⟨z₂, hz₂⟩ := hC T₂ h2
      rw [mem_inter] at hz₁ hz₂
      refine ⟨z₁, hz₁.2, z₂, hz₂.2, fun e => ?_, u1 z₁ hz₁.1, u2 z₂ hz₂.1⟩
      have := hF.linear h1 h2 hne hz₁.1 (e ▸ hz₂.1) x1 x2
      exact hxC (this ▸ hz₁.2)
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · by_cases huv : u = v
        · obtain ⟨T₁, h1, T₂, -, -, v1, -, u1, -, -, -⟩ := hF.nbr_v
          exact absurd (huv ▸ v1) u1
        · exact ⟨u, hu, v, hv, huv, hF.wu, hF.wv⟩
      · obtain ⟨T₁, h1, T₂, h2, hne, x1, x2, -, -, a, b⟩ := hF.nbr_v
        exact nbr v ⟨T₁, h1, T₂, h2, hne, x1, x2, a, b⟩ hv
    · obtain ⟨T₁, h1, T₂, h2, hne, x1, x2, -, -, a, b⟩ := hF.nbr_u
      exact nbr u ⟨T₁, h1, T₂, h2, hne, x1, x2, a, b⟩ hu
  obtain ⟨z₁, h1, z₂, h2, hne, w1, w2⟩ := two
  have h2' : z₂ ∈ C.erase z₁ := mem_erase.mpr ⟨hne.symm, h2⟩
  have hR : ((C.erase z₁).erase z₂).card ≤ 1 := by
    rw [card_erase_of_mem h2', card_erase_of_mem h1]; omega
  have hR' : 3 * wt w ((C.erase z₁).erase z₂) ≤ t := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR with h | h
    · rw [card_eq_zero.mp h]; simp [wt]
    · obtain ⟨z, hz⟩ := card_eq_one.mp h
      rw [hz]
      simpa [wt] using Fam.three_mul_le S hw ht hF z
  have e1 := sum_erase_add C w h1
  have e2 := sum_erase_add (C.erase z₁) w h2'
  unfold wt at htC hR'
  omega

end Family

/-! ## Counting independent minimum covers -/

/-- The ground set has at least `2t + 4` vertices. -/
lemma Setup.two_mul_add_four_le {G : Finset (Finset V)} (S : Setup G) {w : V → ℕ}
    (hw : MaxGap G w) {u v : V} {F : Finset (Finset V)} (hF : Fam G w (tau G w) u v F) :
    2 * tau G w + 4 ≤ (ground G).card := by
  classical
  have hwL := hw.1
  set t := tau G w with ht
  set U := ground G with hU
  have htpos : 0 < t := gap_tau_pos hwL.1
  have hsubU : ∀ E ∈ F, E ⊆ U := fun E hE => subset_ground (hF.sub hE)
  -- the incidence rows are independent
  set A : Matrix F U ℚ := Matrix.of fun E x => if x.1 ∈ E.1 then 1 else 0 with hA
  have hcount : ∀ (E : Finset V), E ⊆ U → ∀ B : Finset V,
      ∑ x : U, (if x.1 ∈ E then (1 : ℚ) else 0) * (if x.1 ∈ B then 1 else 0) =
        ((E ∩ B).card : ℚ) := by
    intro E hE B
    rw [sum_coe_sort U (fun x => (if x ∈ E then (1 : ℚ) else 0) * (if x ∈ B then 1 else 0))]
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_mem, inter_eq_right.mpr hE, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  have hli : LinearIndependent ℚ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set σ := ∑ E : F, g E with hσ
    have key : ∀ E' : F, σ + 2 * g E' = 0 := by
      intro E'
      obtain ⟨B, -, hEB, -, ho⟩ := hF.mate E'.1 E'.2
      have hcard : ∀ E : F, (((E.1 ∩ B).card : ℕ) : ℚ) = 1 + if E = E' then 2 else 0 := by
        intro E
        by_cases h : E = E'
        · rw [h, ite_eq_left rfl, inter_eq_left.mpr hEB, hF.three E'.1 E'.2]; norm_num
        · rw [ite_eq_right h, ho E.1 E.2 (fun e => h (Subtype.ext e))]; norm_num
      have h1 : ∑ x : U, (∑ E : F, g E • A.row E) x * (if x.1 ∈ B then (1 : ℚ) else 0) = 0 := by
        rw [hg]; simp
      have h2 : ∑ x : U, (∑ E : F, g E • A.row E) x * (if x.1 ∈ B then (1 : ℚ) else 0) =
          ∑ E : F, g E * ((E.1 ∩ B).card : ℚ) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun E _ => ?_
        rw [← hcount E.1 (hsubU _ E.2), mul_sum]
        exact sum_congr rfl fun x _ => by rw [mul_assoc]; rfl
      rw [h2] at h1
      simp only [hcard, mul_add, mul_one, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq',
        mem_univ, ite_eq_left] at h1
      rw [← hσ] at h1
      linarith
    have hσ0 : σ = 0 := by
      have h1 := sum_congr (s₁ := (univ : Finset F)) rfl (fun E _ => key E)
      rw [sum_add_distrib, sum_const, ← mul_sum, ← hσ, sum_const_zero, nsmul_eq_mul] at h1
      have h2 : ((univ : Finset F).card : ℚ) + 2 ≠ 0 := by positivity
      have h3 : σ * (((univ : Finset F).card : ℚ) + 2) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_right h2
    intro E
    have := key E
    linarith
  set f : (U → ℚ) →ₗ[ℚ] (F → ℚ) := A.mulVecLin with hf
  have hrank : Module.finrank ℚ (LinearMap.range f) = 2 * t := by
    have h := hli.rank_matrix
    rw [Fintype.card_coe, hF.card] at h
    exact h
  have hker : 2 * t + Module.finrank ℚ (LinearMap.ker f) = U.card := by
    have h := f.finrank_range_add_finrank_ker
    rwa [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  -- a basis of the span of the minimum covers
  set χ : Finset V → (U → ℚ) := fun B x => if x.1 ∈ B then 1 else 0 with hχ
  have hfχ : ∀ B ∈ mc G w, f (χ B) = fun _ => 1 := by
    intro B hB
    funext E
    have h1 := hcount E.1 (hsubU _ E.2) B
    rw [hF.minc B hB E.1 E.2, Nat.cast_one] at h1
    exact h1
  set W := Submodule.span ℚ (χ '' (mc G w : Set (Finset V))) with hW
  obtain ⟨β, hβsub, hβspan, hβli⟩ := exists_linearIndependent ℚ (χ '' (mc G w : Set (Finset V)))
  have hβfin : β.Finite := ((mc G w).finite_toSet.image χ).subset hβsub
  have := hβfin.fintype
  have hdimW : Module.finrank ℚ W = β.toFinset.card := by
    rw [hW, ← hβspan]; exact finrank_span_set_eq_card hβli
  have hbound : β.toFinset.card ≤ 1 + Module.finrank ℚ (LinearMap.ker f) := by
    rw [← hdimW]
    set g := f.domRestrict W with hg
    have h := g.finrank_range_add_finrank_ker
    have h1 : Module.finrank ℚ (LinearMap.range g) ≤ 1 := by
      have hle : LinearMap.range g ≤ Submodule.span ℚ {(fun _ => 1 : F → ℚ)} := by
        rw [hg, LinearMap.range_domRestrict, hW, Submodule.map_span_le]
        rintro _ ⟨B, hB, rfl⟩
        rw [hfχ B hB]
        exact Submodule.mem_span_singleton_self _
      refine le_trans (Submodule.finrank_mono hle) ?_
      exact le_trans (finrank_span_le_card _) (by simp)
    have h2 : Module.finrank ℚ (LinearMap.ker g) ≤ Module.finrank ℚ (LinearMap.ker f) := by
      set i : LinearMap.ker g →ₗ[ℚ] LinearMap.ker f :=
        LinearMap.codRestrict (LinearMap.ker f) (W.subtype.comp (LinearMap.ker g).subtype)
          (fun z => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp z.2)) with hi
      refine LinearMap.finrank_le_finrank_of_injective (f := i) fun x y e => ?_
      have := congrArg (fun z : LinearMap.ker f => (z : U → ℚ)) e
      exact Subtype.ext (Subtype.ext this)
    omega
  set K := (mc G w).filter (fun B => χ B ∈ β) with hK
  have hKmc : ∀ B ∈ K, B ∈ mc G w := fun B hB => (mem_filter.mp hB).1
  have hKc : K.card = β.toFinset.card := by
    refine card_bij (fun B _ => χ B) (fun B hB => Set.mem_toFinset.mpr (mem_filter.mp hB).2)
      (fun B hB B' hB' e => ?_) (fun c hc => ?_)
    · have key : ∀ C ∈ K, ∀ C' ∈ K, χ C = χ C' → C ⊆ C' := by
        intro C hC C' _ e x hx
        have h1 := congrFun e ⟨x, (mem_mc.mp (hKmc C hC)).1 hx⟩
        simp only [hχ, ite_eq_left hx] at h1
        by_contra h2
        rw [ite_eq_right h2] at h1
        exact one_ne_zero h1
      exact Subset.antisymm (key B hB B' hB' e) (key B' hB' B hB e.symm)
    · rw [Set.mem_toFinset] at hc
      obtain ⟨B, hB, rfl⟩ := hβsub hc
      exact ⟨B, mem_filter.mpr ⟨hB, hc⟩, rfl⟩
  by_cases h5 : 5 ≤ K.card
  · omega
  -- at most four basis covers
  set tr : V → Finset (Finset V) := fun x => K.filter (fun B => x ∈ B) with htr
  have hagree : ∀ x y : U, (∀ c ∈ β, c x = c y) → ∀ B ∈ mc G w, χ B x = χ B y := by
    intro x y h B hB
    have h1 : Set.EqOn (LinearMap.proj (R := ℚ) (φ := fun _ : U => ℚ) x)
        (LinearMap.proj (R := ℚ) (φ := fun _ : U => ℚ) y) (Submodule.span ℚ β) :=
      LinearMap.eqOn_span fun c hc => h c hc
    have h2 : χ B ∈ Submodule.span ℚ β := by
      rw [hβspan]; exact Submodule.subset_span ⟨B, hB, rfl⟩
    exact h1 h2
  have hβtr : ∀ c ∈ β, ∃ B ∈ K, χ B = c := by
    intro c hc
    obtain ⟨B, hB, e⟩ := hβsub hc
    exact ⟨B, mem_filter.mpr ⟨hB, e ▸ hc⟩, e⟩
  have htr_lab : ∀ x y : V, x ∈ U → y ∈ U → tr x = tr y → lab G w x = lab G w y := by
    intro x y hx hy e
    have h1 : ∀ c ∈ β, c ⟨x, hx⟩ = c ⟨y, hy⟩ := by
      intro c hc
      obtain ⟨B, hB, rfl⟩ := hβtr c hc
      have : x ∈ B ↔ y ∈ B := by
        have h2 := Finset.ext_iff.mp e B
        simpa [htr, hB] using h2
      simp only [hχ, this]
    refine filter_congr fun B hB => ?_
    have h2 := hagree _ _ h1 B hB
    simp only [hχ] at h2
    by_cases a : x ∈ B <;> by_cases b : y ∈ B <;> simp [a, b] at h2 ⊢
  have htr_ne : ∀ x ∈ U, (tr x).Nonempty := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := exists_mc hwL (S.pos hwL hx)
    by_contra hn
    have h1 : ∀ c ∈ β, c ⟨x, hx⟩ = 0 := by
      intro c hc
      obtain ⟨B', hB', rfl⟩ := hβtr c hc
      have : x ∉ B' := fun h => hn ⟨B', mem_filter.mpr ⟨hB', h⟩⟩
      simp only [hχ, ite_eq_right this]
    have h2 : Set.EqOn (LinearMap.proj (R := ℚ) (φ := fun _ : U => ℚ) ⟨x, hx⟩) (0 : (U → ℚ) →ₗ[ℚ] ℚ)
        (Submodule.span ℚ β) := LinearMap.eqOn_span fun c hc => h1 c hc
    have h3 : χ B ⟨x, hx⟩ = 0 := h2 (by rw [hβspan]; exact Submodule.subset_span ⟨B, hB, rfl⟩)
    simp [hχ, hxB] at h3
  have hE : ∀ E ∈ F, ∑ x ∈ E, (tr x).card = K.card := by
    intro E hE
    simp only [htr]
    rw [sum_deg, card_eq_sum_ones]
    refine sum_congr rfl fun B hB => ?_
    rw [inter_comm]
    exact hF.minc B (hKmc B hB) E hE
  have hheavy : ∀ x, 2 ≤ w x → x ∈ U ∧ 2 ≤ (tr x).card := by
    intro x hx
    have hxU : x ∈ U := Setup.mem_ground_of_pos hwL (by omega)
    refine ⟨hxU, ?_⟩
    obtain ⟨y, hyU, hsub, hne⟩ : ∃ y ∈ U, lab G w y ⊆ lab G w x ∧ lab G w y ≠ lab G w x := by
      by_contra hn
      obtain ⟨y, hy, hyx, e⟩ := S.exists_twin hwL hxU (fun y hy hs =>
        by_contra fun h => hn ⟨y, hy, hs, h⟩)
      obtain ⟨F', hF'⟩ := S.twins hw hxU hy hyx.symm e.symm
      have := hF'.wu
      omega
    have hs : tr y ⊆ tr x := by
      intro B hB
      rw [htr, mem_filter] at hB ⊢
      have : B ∈ lab G w x := hsub (mem_filter.mpr ⟨hKmc B hB.1, hB.2⟩)
      exact ⟨hB.1, (mem_filter.mp this).2⟩
    have hss : tr y ⊂ tr x :=
      hs.ssubset_of_ne fun e => hne (htr_lab y x hyU hxU e)
    have h1 := card_lt_card hss
    have h2 := (htr_ne y hyU).card_pos
    omega
  set Hv := U.filter (fun x => 2 ≤ w x) with hHv
  have hone : ∀ E ∈ F, (E ∩ Hv).card ≤ 1 := by
    intro E hEF
    rw [card_le_one]
    intro x hx y hy
    by_contra hne
    rw [mem_inter] at hx hy
    have hx2 := (hheavy x (mem_filter.mp hx.2).2).2
    have hy2 := (hheavy y (mem_filter.mp hy.2).2).2
    obtain ⟨p, px, py, e⟩ := third_vertex (hF.three E hEF) hx.1 hy.1 hne
    have hpU : p ∈ U := hsubU E hEF (by simp [e])
    have hp1 := (htr_ne p hpU).card_pos
    have h1 := hE E hEF
    rw [e, sum_insert (by simp [hne, px.symm]), sum_insert (by simp [py.symm]),
      sum_singleton] at h1
    omega
  -- four triples without heavy vertices
  obtain ⟨T₁, t1, T₂, t2, n12, v1, v2, u1, u2, a1, a2⟩ := hF.nbr_v
  obtain ⟨T₃, t3, T₄, t4, n34, u3, u4, v3, v4, a3, a4⟩ := hF.nbr_u
  set Q : Finset (Finset V) := {T₁, T₂, T₃, T₄} with hQ
  have hQc : Q.card = 4 := by
    have n13 : T₁ ≠ T₃ := fun e => u1 (e ▸ u3)
    have n14 : T₁ ≠ T₄ := fun e => u1 (e ▸ u4)
    have n23 : T₂ ≠ T₃ := fun e => u2 (e ▸ u3)
    have n24 : T₂ ≠ T₄ := fun e => u2 (e ▸ u4)
    rw [hQ, card_insert_of_notMem (by simp [n12, n13, n14]),
      card_insert_of_notMem (by simp [n23, n24]), card_insert_of_notMem (by simp [n34]),
      card_singleton]
  have hQF : Q ⊆ F := by simp [hQ, insert_subset_iff, t1, t2, t3, t4]
  have hQ0 : ∀ E ∈ Q, (E ∩ Hv).card = 0 := by
    intro E hEQ
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_inter] at hz
    have h2 := (mem_filter.mp hz.2).2
    simp only [hQ, mem_insert, mem_singleton] at hEQ
    have : w z = 1 := by
      rcases hEQ with rfl | rfl | rfl | rfl
      exacts [a1 z hz.1, a2 z hz.1, a3 z hz.1, a4 z hz.1]
    omega
  have hsum : 2 * ∑ x ∈ Hv, w x + 4 ≤ 2 * t := by
    have h1 : ∑ x ∈ Hv, (F.filter (fun E => x ∈ E)).card = ∑ E ∈ F, (E ∩ Hv).card :=
      sum_deg F Hv
    simp only [hF.deg] at h1
    rw [← mul_sum, ← sum_sdiff hQF, sum_eq_zero hQ0, add_zero] at h1
    have h2 : ∑ E ∈ F \ Q, (E ∩ Hv).card ≤ (F \ Q).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun E hE => hone E (mem_sdiff.mp hE).1
    have h3 := card_sdiff_add_card_eq_card hQF
    rw [hQc, hF.card] at h3
    omega
  have htot : 3 * t + Hv.card = (∑ x ∈ Hv, w x) + U.card := by
    have h1 : ∑ x ∈ U, w x = 3 * t := by
      have h2 := sum_deg F U
      simp only [hF.deg] at h2
      rw [← mul_sum, sum_congr rfl fun E hE => show (E ∩ U).card = 3 by
        rw [inter_eq_left.mpr (hsubU E hE)]; exact hF.three E hE] at h2
      rw [sum_const, smul_eq_mul, hF.card] at h2
      omega
    have h3 : ∑ x ∈ U \ Hv, w x = (U \ Hv).card := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun x hx => ?_
      rw [mem_sdiff] at hx
      have h4 := S.pos hwL hx.1
      have h5 : ¬ 2 ≤ w x := fun h => hx.2 (mem_filter.mpr ⟨hx.1, h⟩)
      omega
    have h6 := sum_sdiff (f := w) (show Hv ⊆ U from filter_subset _ _)
    have h7 := card_sdiff_add_card_eq_card (show Hv ⊆ U from filter_subset _ _)
    omega
  obtain ⟨h, hh⟩ := S.exists_heavy hwL
  have hhv : h ∈ Hv := mem_filter.mpr ⟨(hheavy h hh).1, hh⟩
  have h3h := Fam.three_mul_le S hwL ht.symm hF h
  rcases Nat.lt_or_ge Hv.card 2 with hr | hr
  · have h1 : Hv = {h} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hhv, fun x hx => ?_⟩
      exact card_le_one.mp (Nat.lt_succ_iff.mp hr) x hx h hhv
    rw [h1, sum_singleton, card_singleton] at htot
    omega
  · omega

/-! ## The witness family and the three criteria -/

/-- What a failure of the max-flow min-cut property yields: capacities `w`, their minimum
cover weight `t`, and a family `F` of triples of `H`. -/
structure IsWitness (H : Finset (Finset V)) (w : V → ℕ) (t : ℕ) (F : Finset (Finset V)) :
    Prop where
  sub : F ⊆ H
  three : ∀ E ∈ F, E.card = 3
  linear : ∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → (E ∩ E').card ≤ 1
  degree : ∀ x, (F.filter (fun E => x ∈ E)).card = 2 * w x
  card : F.card = 2 * t
  no_even : ∀ A ⊆ F, A.Nonempty → (∀ x, Even (A.filter (fun E => x ∈ E)).card) → A = F
  four_le_cover : ∀ C : Finset V, (∀ E ∈ F, (E ∩ C).Nonempty) → 4 ≤ C.card
  no_triangle : ∀ T₁ ∈ F, ∀ T₂ ∈ F, ∀ T₃ ∈ F, T₁ ≠ T₂ → T₁ ≠ T₃ → T₂ ≠ T₃ →
    ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
      a ∈ T₁ → a ∈ T₂ → b ∈ T₁ → b ∈ T₃ → c ∈ T₂ → c ∈ T₃ → False
  cover_number : IsCoverNumber H w t
  no_packing : ¬ ∃ P, IsPacking H w P ∧ Multiset.card P = t
  half_packing : IsFracPacking H w (fun E => if E ∈ F then 1 / 2 else 0) ∧
    ∑ E ∈ H, (if E ∈ F then (1 / 2 : ℚ) else 0) = t
  link : ∀ x, HasLinkMatching H x (2 * w x)
  three_mul_le : ∀ x, 3 * w x ≤ t
  heavy : ∃ x, 2 ≤ w x
  size : 2 * t + 4 ≤ Fintype.card V

/-- **General reduction in rank three**, conditional on `PackingImpliesIdeal V`. -/
theorem exists_witness_of_not_mfmc (hCGM : PackingImpliesIdeal V) (H : Finset (Finset V))
    (hc : IsClutter H) (hr : RankLeThree H) (hp : HasPackingProperty H) (hn : ¬ IsMFMC H) :
    ∃ w t F, IsWitness H w t F := by
  classical
  -- a restriction with the fewest edges among those with a gap
  have hex : ∃ n, ∃ D, (minor H D ∅).card = n ∧ ∃ w, Gap (minor H D ∅) w := by
    have : ∃ w, Gap H w := by
      by_contra h
      exact hn (mfmc_of_no_gap fun w hw => h ⟨w, hw⟩)
    exact ⟨_, ∅, rfl, by rwa [minor_empty_empty hc]⟩
  obtain ⟨D, hDc, hgap⟩ := Nat.find_spec hex
  set G := minor H D ∅ with hG
  have S : Setup G := by
    refine ⟨isClutter_minor _ _ _, rankLeThree_minor hr _ _, packingProperty_minor hp _ _,
      fun D' hlt w hg => ?_, hCGM⟩
    have e : minor G D' ∅ = minor H (D ∪ D') ∅ := by
      rw [hG, minor_minor, sdiff_empty, empty_union]
    rw [e] at hlt hg
    exact Nat.find_min hex (hDc ▸ hlt) ⟨_, rfl, w, hg⟩
  obtain ⟨w, hw⟩ := exists_maxGap hgap
  have hwL := hw.1
  set t := tau G w with ht
  have h0 : ∅ ∉ G := gap_empty_notMem hwL.1
  -- a pair of equally labelled vertices
  obtain ⟨h, hh⟩ := S.exists_heavy hwL
  have hU : (ground G).Nonempty := ⟨h, Setup.mem_ground_of_pos hwL (by omega)⟩
  obtain ⟨x, hx, hmin⟩ := (ground G).exists_min_image (fun v => (lab G w v).card) hU
  obtain ⟨y, hy, hyx, e⟩ := S.exists_twin hwL hx
    (fun v hv hs => eq_of_subset_of_card_le hs (hmin v hv))
  obtain ⟨F, hF⟩ := S.twins hw hx hy hyx.symm e.symm
  -- back to `H`
  have eG : G = H.filter (fun E => Disjoint E D) := minor_empty hc D
  have hGH : G ⊆ H := eG ▸ filter_subset _ _
  have hzero : ∀ z ∉ ground G, w z = 0 := fun z hz =>
    Nat.eq_zero_of_not_pos fun hp => hz (Setup.mem_ground_of_pos hwL hp)
  have h0H : ∅ ∉ H := fun hm => h0 (eG ▸ mem_filter.mpr ⟨hm, disjoint_empty_left _⟩)
  have hpackH : ∀ P, IsPacking H w P → IsPacking G w P := by
    intro P hP
    refine ⟨fun E hE => eG ▸ mem_filter.mpr ⟨hP.1 E hE, disjoint_left.mpr fun z hz hzD => ?_⟩,
      hP.2⟩
    have h1 : 0 < load P z := Multiset.countP_pos.mpr ⟨E, hE, hz⟩
    have h2 := hP.2 z
    obtain ⟨E', hE', hzE'⟩ := mem_biUnion.mp (Setup.mem_ground_of_pos hwL (v := z) (by omega))
    rw [eG, mem_filter] at hE'
    exact disjoint_left.mp hE'.2 hzE' hzD
  have hcovH : IsCoverNumber H w t := by
    refine ⟨?_, fun B hB => tau_le fun E hE => hB E (hGH hE)⟩
    obtain ⟨B, hB, hBw⟩ := (isCoverNumber_tau h0 w).1
    refine ⟨B ∪ (ground G)ᶜ, fun E hE => ?_, ?_⟩
    · by_cases hd : Disjoint E D
      · exact (hB E (eG ▸ mem_filter.mpr ⟨hE, hd⟩)).mono
          (inter_subset_inter_left subset_union_left)
      · obtain ⟨z, hz, hzD⟩ := not_disjoint_iff.mp hd
        refine ⟨z, mem_inter.mpr ⟨hz, mem_union_right _ (mem_compl.mpr fun hzU => ?_)⟩⟩
        obtain ⟨E', hE', hzE'⟩ := mem_biUnion.mp hzU
        rw [eG, mem_filter] at hE'
        exact disjoint_left.mp hE'.2 hzE' hzD
    · rw [ht, ← hBw]
      refine (sum_subset subset_union_left fun z hz hzB => hzero z ?_).symm
      rcases mem_union.mp hz with h | h
      exacts [absurd h hzB, mem_compl.mp h]
  have hFH : F ⊆ H := hF.sub.trans hGH
  have hhalf : ∀ x, ∑ E ∈ H with x ∈ E, (if E ∈ F then (1 / 2 : ℚ) else 0) = w x := by
    intro x
    have e : (H.filter (fun E => x ∈ E)) ∩ F = F.filter (fun E => x ∈ E) := by
      ext E
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hFH h.1, h.2⟩, h.1⟩⟩
    rw [sum_ite_mem, e, sum_const, hF.deg, nsmul_eq_mul]
    push_cast; ring
  refine ⟨w, t, F, ?_⟩
  refine
    { sub := hFH
      three := hF.three
      linear := fun E hE E' hE' hne => card_le_one.mpr fun a ha b hb => by
        rw [mem_inter] at ha hb
        exact hF.linear hE hE' hne ha.1 ha.2 hb.1 hb.2
      degree := hF.deg
      card := hF.card
      no_even := fun A hA hne hev => Fam.no_even S hwL ht.symm hF hA hne hev
      four_le_cover := fun C hC => Fam.four_le_cover S hwL ht.symm hF hC
      no_triangle := fun T₁ h1 T₂ h2 T₃ h3 n12 n13 n23 a b c hab hac hbc a1 a2 b1 b3 c2 c3 =>
        Fam.no_triangle S hwL ht.symm hF h1 h2 h3 a1 a2 b1 b3 c2 c3 n12 n13 n23 hab hac hbc
      cover_number := hcovH
      no_packing := fun ⟨P, hP, hPc⟩ => hwL.1 ⟨P, hpackH P hP, hPc.ge⟩
      half_packing := ?_
      link := fun x => ?_
      three_mul_le := Fam.three_mul_le S hwL ht.symm hF
      heavy := ⟨h, hh⟩
      size := (S.two_mul_add_four_le hw hF).trans (card_le_univ _) }
  · refine ⟨⟨fun E => by dsimp only; split_ifs <;> norm_num, fun x => (hhalf x).le⟩, ?_⟩
    rw [sum_ite_mem, inter_eq_right.mpr hFH, sum_const, hF.card, nsmul_eq_mul]
    push_cast; ring
  · set Fx := F.filter (fun E => x ∈ E) with hFx
    have memx : ∀ T ∈ Fx, T ∈ F ∧ x ∈ T := fun T hT => mem_filter.mp hT
    refine ⟨Fx.image (fun T => T.erase x), ?_, ?_, ?_⟩
    · rw [card_image_of_injOn, hFx, hF.deg]
      intro T hT T' hT' e
      have h1 := insert_erase (memx T hT).2
      have h2 := insert_erase (memx T' hT').2
      simp only at e
      rw [← h1, ← h2, e]
    · intro p hp
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hp
      refine ⟨by rw [card_erase_of_mem (memx T hT).2, hF.three T (memx T hT).1], by simp, ?_⟩
      rw [insert_erase (memx T hT).2]
      exact hFH (memx T hT).1
    · intro p hp q hq hne
      obtain ⟨T, hT, rfl⟩ := mem_image.mp (mem_coe.mp hp)
      obtain ⟨T', hT', rfl⟩ := mem_image.mp (mem_coe.mp hq)
      refine disjoint_left.mpr fun z hz hz' => ?_
      simp only [id_eq, mem_erase] at hz hz'
      have hTT : T ≠ T' := fun e => hne (by rw [e])
      exact hz.1 (hF.linear (memx T hT).1 (memx T' hT').1 hTT hz.2 hz'.2 (memx T hT).2
        (memx T' hT').2)

/-- In a witness, the ground set has at least sixteen vertices and every capacity is at most
`(n - 4) / 6`. -/
theorem IsWitness.bounds {H F : Finset (Finset V)} {w : V → ℕ} {t : ℕ} (h : IsWitness H w t F) :
    16 ≤ Fintype.card V ∧ ∀ x, w x ≤ (Fintype.card V - 4) / 6 := by
  have hs := h.size
  obtain ⟨y, hy⟩ := h.heavy
  have h3 := h.three_mul_le y
  refine ⟨by omega, fun x => ?_⟩
  have := h.three_mul_le x
  omega

/-- **Criterion 1**: at most three vertices meet every triple.  Conditional on
`PackingImpliesIdeal V`. -/
theorem mfmc_of_triple_cover (hCGM : PackingImpliesIdeal V) (H : Finset (Finset V))
    (hc : IsClutter H) (hr : RankLeThree H) (hp : HasPackingProperty H) (C : Finset V)
    (hC : C.card ≤ 3) (hmeet : ∀ E ∈ H, E.card = 3 → (E ∩ C).Nonempty) : IsMFMC H := by
  by_contra hn
  obtain ⟨w, t, F, h⟩ := exists_witness_of_not_mfmc hCGM H hc hr hp hn
  have := h.four_le_cover C fun E hE => hmeet E (h.sub hE) (h.three E hE)
  omega

/-- **Criterion 2**: every link has matching number at most three.  Conditional on
`PackingImpliesIdeal V`. -/
theorem mfmc_of_link_matching_le_three (hCGM : PackingImpliesIdeal V) (H : Finset (Finset V))
    (hc : IsClutter H) (hr : RankLeThree H) (hp : HasPackingProperty H)
    (hlink : ∀ x k, HasLinkMatching H x k → k ≤ 3) : IsMFMC H := by
  by_contra hn
  obtain ⟨w, t, F, h⟩ := exists_witness_of_not_mfmc hCGM H hc hr hp hn
  obtain ⟨x, hx⟩ := h.heavy
  have := hlink x _ (h.link x)
  omega

/-- **Criterion 3**: at most fifteen vertices.  Conditional on `PackingImpliesIdeal V`. -/
theorem mfmc_of_card_le_fifteen (hCGM : PackingImpliesIdeal V) (H : Finset (Finset V))
    (hc : IsClutter H) (hr : RankLeThree H) (hp : HasPackingProperty H)
    (hV : Fintype.card V ≤ 15) : IsMFMC H := by
  by_contra hn
  obtain ⟨w, t, F, h⟩ := exists_witness_of_not_mfmc hCGM H hc hr hp hn
  have := h.bounds.1
  omega

end ConfortiCornuejolsRankThree

