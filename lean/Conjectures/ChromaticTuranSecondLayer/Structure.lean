import Conjectures.ChromaticTuranSecondLayer.Witness
import Conjectures.ChromaticTuranSecondLayer.Straus
import Conjectures.Erdos1011Mycielskian
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Bounded structure of the extremal graphs

For every fixed `r ≥ 2` and `s`, all spectral maximizers of large order, and a selected edge
maximizer, have `r` repeated twin classes of size `n/r + O(1)`, only `O(1)` other vertices, and
minimum cost. The extremal values follow up to the stated errors.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

/-- `L` is the linear cost of some finite admissible graph with a distinguished `r`-clique. -/
def IsCostL (r s L : ℕ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (H : SimpleGraph C) (c : Fin r → C),
    Admissible r s H ∧ IsFrame H c ∧ costL H c = L

/-- `w` is the quadratic cost of some finite admissible graph with a distinguished `r`-clique. -/
def IsCostW (r s w : ℕ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (H : SimpleGraph C) (c : Fin r → C),
    Admissible r s H ∧ IsFrame H c ∧ costW H c = w

/-- The minimum linear cost `L_*`. -/
noncomputable def minL (r s : ℕ) : ℕ := sInf {L | IsCostL r s L}

/-- The minimum quadratic cost `W_*`. -/
noncomputable def minW (r s : ℕ) : ℕ := sInf {w | IsCostW r s w}

/-- A finite admissible graph containing an `r`-clique: the disjoint union of a complete graph
and an iterated Mycielskian. -/
theorem exists_framed (r s : ℕ) (hr : 2 ≤ r) :
    ∃ (C : Type) (_ : Fintype C) (H : SimpleGraph C) (c : Fin r → C),
      Admissible r s H ∧ IsFrame H c := by
  obtain ⟨T, hT, hs⟩ := Erdos1011Mycielskian.exists_witness s
  refine ⟨Fin r ⊕ Fin (2 ^ s - 1), inferInstance, (⊤ : SimpleGraph (Fin r)) ⊕g T, Sum.inl,
    ⟨?_, hs.trans ?_⟩, fun i j hij => by simpa using hij⟩
  · intro S hS
    by_cases hL : ∃ i, Sum.inl i ∈ S
    · obtain ⟨i, hi⟩ := hL
      have hall : ∀ a ∈ S, ∃ j, a = Sum.inl j := by
        intro a ha
        rcases a with j | t
        · exact ⟨j, rfl⟩
        · have := hS.1 hi ha (by simp)
          simp at this
      have hsub : S ⊆ univ.image (Sum.inl : Fin r → Fin r ⊕ Fin (2 ^ s - 1)) := fun a ha => by
        obtain ⟨j, rfl⟩ := hall a ha; simp
      have h1 := card_le_card hsub
      have h2 := card_image_le (s := (univ : Finset (Fin r)))
        (f := (Sum.inl : Fin r → Fin r ⊕ Fin (2 ^ s - 1)))
      rw [card_univ, Fintype.card_fin] at h2
      have := hS.2
      omega
    · push Not at hL
      have hall : ∀ a ∈ S, ∃ j, a = Sum.inr j := by
        intro a ha
        rcases a with j | t
        · exact absurd ha (hL j)
        · exact ⟨t, rfl⟩
      set S' : Finset (Fin (2 ^ s - 1)) := univ.filter fun t => Sum.inr t ∈ S with hS'
      have himg : S'.image Sum.inr = S := by
        ext a
        simp only [hS', mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro ha; obtain ⟨t, rfl⟩ := hall a ha; exact ⟨t, ha, rfl⟩
      refine (hT.mono (show 3 ≤ r + 1 by omega)) S' ⟨fun a ha b hb hab => ?_, ?_⟩
      · have := hS.1 (mem_filter.1 ha).2 (mem_filter.1 hb).2 (fun h => hab (Sum.inr_injective h))
        simpa using this
      · rw [← hS.2, ← himg, card_image_of_injective _ Sum.inr_injective]
  · exact SimpleGraph.chromaticNumber_mono_of_hom
      (⟨Sum.inr, fun h => by simpa using h⟩ : T →g (⊤ : SimpleGraph (Fin r)) ⊕g T)

lemma minL_spec (r s : ℕ) (hr : 2 ≤ r) : IsCostL r s (minL r s) := by
  refine Nat.sInf_mem (s := {L | IsCostL r s L}) ?_
  obtain ⟨C, i, H, c, h1, h2⟩ := exists_framed r s hr
  exact ⟨_, C, i, H, c, h1, h2, rfl⟩

lemma minW_spec (r s : ℕ) (hr : 2 ≤ r) : IsCostW r s (minW r s) := by
  refine Nat.sInf_mem (s := {w | IsCostW r s w}) ?_
  obtain ⟨C, i, H, c, h1, h2⟩ := exists_framed r s hr
  exact ⟨_, C, i, H, c, h1, h2, rfl⟩

section

variable {V : Type} [Fintype V] {r s : ℕ} {G : SimpleGraph V}

lemma minL_le (h : Admissible r s G) (F : Frame r G) : minL r s ≤ costL G F.c :=
  Nat.sInf_le ⟨V, inferInstance, G, F.c, h, F.frame, rfl⟩

lemma minW_le (h : Admissible r s G) (F : Frame r G) : minW r s ≤ costW G F.c :=
  Nat.sInf_le ⟨V, inferInstance, G, F.c, h, F.frame, rfl⟩

/-- The bounded structure shared by the spectral and the edge problem. -/
structure Tight (G : SimpleGraph V) (F : Frame r G) (K : ℝ) : Prop where
  rep : ∀ i, Repeated G (F.c i)
  cover : ∀ v, Repeated G v → ∃ i, Twin G v (F.c i)
  exc_le : (#F.exc : ℝ) ≤ K
  sing_le : (#F.sing : ℝ) ≤ K
  part_le : ∀ i, |(#(F.part i) : ℝ) - Fintype.card V / r| ≤ K

lemma not_repeated_of_sing {F : Frame r G} (hcov : ∀ v, Repeated G v → ∃ i, Twin G v (F.c i))
    {v : V} (hv : v ∈ F.sing ∨ v ∈ F.exc) : ¬ Repeated G v := by
  intro h
  obtain ⟨i, hi⟩ := hcov v h
  obtain ⟨h1, h2⟩ := F.twin_root hi
  rcases hv with hv | hv
  · exact (F.mem_sing.1 hv).2 (h1 ▸ hi)
  · exact h2 hv

lemma card_exc_add_sing {F : Frame r G} (hcov : ∀ v, Repeated G v → ∃ i, Twin G v (F.c i)) :
    #F.exc + #F.sing ≤ #(univ.filter fun v => ¬ Repeated G v) := by
  rw [← card_union_of_disjoint]
  · refine card_le_card fun v hv => mem_filter.2 ⟨mem_univ v, not_repeated_of_sing hcov ?_⟩
    rcases mem_union.1 hv with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rw [disjoint_left]
    intro v hv hs
    exact (F.mem_sing.1 hs).1 hv

/-- The part with index `i` consists of the twin class of `c i` and vertices without twins. -/
lemma part_card_bounds (F : Frame r G) (i : Fin r) :
    classCard G (F.c i) ≤ #(F.part i) ∧ #(F.part i) ≤ classCard G (F.c i) + #F.sing := by
  constructor
  · refine card_le_card fun v hv => F.mem_part.2 ?_
    obtain ⟨h1, h2⟩ := F.twin_root (mem_filter.1 hv).2
    exact ⟨h2, h1⟩
  · refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
    obtain ⟨h1, h2⟩ := F.mem_part.1 hv
    by_cases h : Twin G v (F.c i)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ v, h⟩)
    · exact mem_union_right _ (F.mem_sing.2 ⟨h1, by rwa [h2]⟩)

/-- Few missing pairs force few regular vertices without twins. -/
lemma sing_bound (hG : Good r s G) (hr : 1 ≤ r) {F : Frame r G}
    (hcov : ∀ v, Repeated G v → ∃ i, Twin G v (F.c i)) {H : ℝ} {f₀ : ℕ}
    (hf : #F.exc ≤ f₀) (hM : F.missTwo ≤ H * (#F.sing + 1)) :
    (#F.sing : ℝ) ≤ 2 * singleBound r f₀ ⌈4 * H⌉₊ := by
  set m := #F.sing with hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  set D := ⌈4 * H⌉₊ with hD
  have h1 := single_bound (f := F.root) (B := F.exc) hG.adm.1 hG.sat hr
    (fun u v hu hv huv => F.indep hG.adm.1 hu hv huv) D
  have hmono : singleBound r #F.exc D ≤ singleBound r f₀ D := by
    unfold singleBound
    gcongr
  set L := F.sing.filter fun u => D < #(F.mlist u) with hL
  have h2 : (#L : ℝ) * (D + 1) ≤ F.missTwo := by
    have h3 : (#L : ℝ) * (D + 1) ≤ ∑ u ∈ L, (#(F.mlist u) : ℝ) := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun u hu => ?_
      exact_mod_cast (mem_filter.1 hu).2
    refine h3.trans (sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun _ _ _ => Nat.cast_nonneg _)
    exact mem_compl.2 (F.mem_sing.1 (mem_filter.1 hu).1).1
  have h3 : (#L : ℝ) ≤ m / 2 := by
    have h4 : 4 * H ≤ D := Nat.le_ceil _
    have h5 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
    have h6 : (#L : ℝ) * (D + 1) ≤ m / 2 * (D + 1) := by nlinarith
    exact le_of_mul_le_mul_right h6 (by positivity)
  have h4 : m ≤ #L + singleBound r #F.exc D := by
    refine le_trans ?_ (Nat.add_le_add_left h1 _)
    refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
    by_cases h : D < #(F.mlist u)
    · exact mem_union_left _ (mem_filter.2 ⟨hu, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ u, (F.mem_sing.1 hu).1,
        not_repeated_of_sing hcov (Or.inl hu), not_lt.1 h⟩)
  have h5 : (m : ℝ) ≤ #L + singleBound r f₀ D := by exact_mod_cast h4.trans (by omega)
  linarith

/-- The set-up common to both problems: a dense graph has a frame made of repeated classes, a
bounded exceptional set and nearly equal parts. -/
theorem eventually_frame (r s : ℕ) (hr : 2 ≤ r) (A : ℝ) (hA : 0 ≤ A) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V → Good r s G →
      dens r * (Fintype.card V : ℝ) ^ 2 / 2 - A * Fintype.card V ≤ edges G →
      ∃ F : Frame r G, (∀ i, Repeated G (F.c i)) ∧
        (∀ v, Repeated G v → ∃ i, Twin G v (F.c i)) ∧ (#F.exc : ℝ) ≤ 2 * r * A ∧
        1000 * (#F.exc : ℝ) ≤ Fintype.card V ∧ 1000 * (#F.sing : ℝ) ≤ Fintype.card V ∧
        ∀ i, |(#(F.part i) : ℝ) - Fintype.card V / r| ≤ Fintype.card V / 500 := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set δ : ℝ := 1 / (1000 * r ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hr2 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
  have hδ1 : δ * r < 1 := by
    rw [hδ, one_div, inv_mul_lt_iff₀ (by positivity)]; nlinarith
  have hδ3 : δ ≤ 1 / 1000 := by
    rw [hδ]; apply one_div_le_one_div_of_le (by norm_num); linarith
  obtain ⟨n₀, h⟩ := eventually_classes r s (by omega) A hA δ hδ0 hδ1
  refine ⟨n₀ + 1, fun V _ G hV hG he => ?_⟩
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h V G (by omega) hG he
  obtain ⟨F, rfl⟩ := exists_frame hG.adm.1 h1
  have hn : 0 < Fintype.card V := by omega
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have h6 : (#F.exc + #F.sing : ℝ) ≤ δ * Fintype.card V := by
    refine le_trans ?_ h5
    exact_mod_cast card_exc_add_sing h3
  have h7 : δ * (Fintype.card V : ℝ) ≤ Fintype.card V / 1000 := by nlinarith
  have hs0 : (0 : ℝ) ≤ #F.sing := by positivity
  have hf0 : (0 : ℝ) ≤ #F.exc := by positivity
  refine ⟨F, h2, h3, F.exc_bound hG.adm.1 (by omega) ?_ he h4 h6 hn, by linarith, by linarith,
    fun i => ?_⟩
  · rw [hδ]; field_simp; norm_num
  · obtain ⟨h8, h9⟩ := part_card_bounds F i
    have h8' : (classCard G (F.c i) : ℝ) ≤ #(F.part i) := by exact_mod_cast h8
    have h9' : (#(F.part i) : ℝ) ≤ classCard G (F.c i) + #F.sing := by exact_mod_cast h9
    have := abs_le.1 (h4 i)
    rw [abs_le]; constructor <;> linarith

lemma part_dev (F : Frame r G) (hr : 1 ≤ r) {K₁ K₂ : ℝ} (h1 : F.devSq ≤ K₁ ^ 2) (h0 : 0 ≤ K₁)
    (h2 : (#F.exc : ℝ) ≤ K₂) (i : Fin r) :
    |(#(F.part i) : ℝ) - Fintype.card V / r| ≤ K₁ + K₂ := by
  have h3 : F.dev i ^ 2 ≤ K₁ ^ 2 :=
    (single_le_sum (fun i _ => sq_nonneg (F.dev i)) (mem_univ i)).trans h1
  have h4 := abs_le_of_sq_le_sq h3 h0
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h5 : (#(F.part i) : ℝ) - Fintype.card V / r = F.dev i - #F.exc / r := by
    unfold Frame.dev Frame.reg; ring
  have h6 : (#F.exc : ℝ) / r ≤ #F.exc := div_le_self (by positivity) hrR
  have h7 : 0 ≤ (#F.exc : ℝ) / r := by positivity
  rw [h5, abs_le]
  have := abs_le.1 h4
  constructor <;> linarith

/-- The bound on the number of regular vertices without twins. -/
noncomputable def singConst (r f₀ : ℕ) (Q : ℝ) : ℝ := 2 * singleBound r f₀ ⌈4 * Q⌉₊

lemma singConst_nonneg (r f₀ : ℕ) (Q : ℝ) : 0 ≤ singConst r f₀ Q := by
  unfold singConst; positivity

lemma tight_of_defects (hG : Good r s G) (hr : 1 ≤ r) {F : Frame r G}
    (hrep : ∀ i, Repeated G (F.c i)) (hcov : ∀ v, Repeated G v → ∃ i, Twin G v (F.c i)) {Q : ℝ}
    (hQ : 0 ≤ Q) {f₀ : ℕ} (hf : #F.exc ≤ f₀) (hM : F.devSq + F.missTwo ≤ Q * (#F.sing + 1)) :
    (#F.sing : ℝ) ≤ singConst r f₀ Q ∧
      Tight G F (Q * (singConst r f₀ Q + 1) + singConst r f₀ Q + f₀ + 1) := by
  have hdev0 := F.devSq_nonneg
  have hmis0 := F.missTwo_nonneg
  have hfR : (#F.exc : ℝ) ≤ f₀ := by exact_mod_cast hf
  have hm : (#F.sing : ℝ) ≤ singConst r f₀ Q := sing_bound hG hr hcov hf (by linarith)
  have hm0 := singConst_nonneg r f₀ Q
  have h0 : 0 ≤ Q * (singConst r f₀ Q + 1) := by positivity
  have hQ1 : F.devSq ≤ Q * (singConst r f₀ Q + 1) := by
    have : Q * (#F.sing + 1) ≤ Q * (singConst r f₀ Q + 1) := by gcongr
    linarith
  have hQ2 : F.devSq ≤ (Q * (singConst r f₀ Q + 1) + 1) ^ 2 := by nlinarith
  have hf0 : (0 : ℝ) ≤ f₀ := by positivity
  refine ⟨hm, hrep, hcov, by linarith, by linarith, fun i => ?_⟩
  have := part_dev F hr hQ2 (by positivity) hfR i
  linarith

/-- A cost larger than the minimum is too expensive at large order. -/
lemma cost_eq {a b : ℕ} (h : b ≤ a) {y E : ℝ} (hy : 0 ≤ y) (h1 : y * ((a : ℝ) - b) ≤ E) (h2 : E < y) :
    a = b := by
  refine le_antisymm ?_ h
  by_contra hlt
  have h3 : (b : ℝ) + 1 ≤ a := by exact_mod_cast not_le.1 hlt
  nlinarith

/-- The error constant of the edge bound. -/
noncomputable def edgeConst (r f₀ : ℕ) : ℝ := (2 * r + 2) * (f₀ : ℝ) ^ 2 + 2 * f₀

lemma edgeConst_nonneg (r f₀ : ℕ) : 0 ≤ edgeConst r f₀ := by unfold edgeConst; positivity

lemma edge_defects (hG : Good r s G) (hr : 0 < r) (F : Frame r G) {f₀ : ℕ} (hf : #F.exc ≤ f₀)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hlow : dens r * (Fintype.card V : ℝ) ^ 2 / 2
      - (Fintype.card V / r) * minL r s - K₀ ≤ edges G) :
    F.devSq + F.missTwo ≤ 2 * (edgeConst r f₀ + 2 * K₀) * (#F.sing + 1) ∧
      (Fintype.card V / r : ℝ) * ((costL G F.c : ℝ) - minL r s)
        ≤ edgeConst r f₀ * (#F.sing + 1) + 2 * K₀ ∧
      2 * (edges G : ℝ) ≤ dens r * (Fintype.card V : ℝ) ^ 2
        - 2 * (Fintype.card V / r) * minL r s + edgeConst r f₀ * (#F.sing + 1) := by
  have hfR : (#F.exc : ℝ) ≤ f₀ := by exact_mod_cast hf
  have hup := F.edge_bound hG.adm.1 hr
  have hcost : (minL r s : ℝ) ≤ costL G F.c := by exact_mod_cast minL_le hG.adm F
  have hdev0 := F.devSq_nonneg
  have hmis0 := F.missTwo_nonneg
  have herr : 2 * (#F.exc : ℝ) * #F.sing + (2 * r + 2) * (#F.exc : ℝ) ^ 2
      ≤ edgeConst r f₀ * (#F.sing + 1) := by
    have h1 : 2 * (#F.exc : ℝ) * #F.sing ≤ 2 * f₀ * #F.sing := by gcongr
    have h2 : (2 * (r : ℝ) + 2) * (#F.exc : ℝ) ^ 2 ≤ (2 * r + 2) * (f₀ : ℝ) ^ 2 := by gcongr
    have h3 : 0 ≤ (2 * (r : ℝ) + 2) * (f₀ : ℝ) ^ 2 * #F.sing := by positivity
    have h4 : (0 : ℝ) ≤ 2 * f₀ := by positivity
    unfold edgeConst; linarith
  have hgap := mul_nonneg (show (0 : ℝ) ≤ Fintype.card V / r by positivity) (sub_nonneg.2 hcost)
  have hs0 : (0 : ℝ) ≤ #F.sing := by positivity
  have h5 : 2 * K₀ ≤ 2 * K₀ * (#F.sing + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨by linarith, by linarith, by linarith⟩

end

/-- **Structure of the edge maximizers.** -/
theorem edge_structure (r s : ℕ) (hr : 2 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V →
      (∀ G : SimpleGraph V, EdgeMax r s G → Good r s G →
        ∃ F : Frame r G, Tight G F K ∧ costL G F.c = minL r s) ∧
      (∃ G : SimpleGraph V, EdgeMax r s G ∧ Good r s G) ∧
      ∀ G : SimpleGraph V, EdgeMax r s G →
        |(edges G : ℝ) - (dens r * (Fintype.card V : ℝ) ^ 2 / 2
          - Fintype.card V / r * minL r s)| ≤ K := by
  have hr0 : 0 < r := by omega
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C, _, H, c, hH1, hH2, hH3⟩ := minL_spec r s hr
  obtain ⟨F₀, rfl⟩ := exists_frame hH1.1 hH2
  obtain ⟨K₀, hK₀, n₁, hwit⟩ := witness_bounds (F := F₀) hr hH1
  rw [hH3] at hwit
  have hA0 : (0 : ℝ) ≤ minL r s + K₀ := by positivity
  obtain ⟨n₂, hfr⟩ := eventually_frame r s hr _ hA0
  obtain ⟨f₀, hf₀⟩ := exists_nat_ge (2 * r * (minL r s + K₀))
  have hK₁ := edgeConst_nonneg r f₀
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (edgeConst r f₀ + 2 * K₀) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hm₀0 := singConst_nonneg r f₀ Q
  obtain ⟨E, hE⟩ : ∃ E, E = edgeConst r f₀ * (singConst r f₀ Q + 1) + 2 * K₀ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = Q * (singConst r f₀ Q + 1) + singConst r f₀ Q + f₀ + 1 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (r * E)
  have hex : ∀ (V : Type) [Fintype V], n₁ ≤ Fintype.card V → ∃ H : SimpleGraph V, Admissible r s H :=
    fun V _ hV => by obtain ⟨G, hG, -⟩ := hwit V hV; exact ⟨G, hG⟩
  have core : ∀ (V : Type) [Fintype V], n₁ + n₂ + n₃ + 1 ≤ Fintype.card V →
      ∀ G : SimpleGraph V, EdgeMax r s G → Good r s G →
        ∃ F : Frame r G, Tight G F T ∧ costL G F.c = minL r s ∧
          |(edges G : ℝ) - (dens r * (Fintype.card V : ℝ) ^ 2 / 2
            - Fintype.card V / r * minL r s)| ≤ E + K₀ := by
    intro V _ hV G hmax hG
    obtain ⟨G₁, hG₁, he₁, -⟩ := hwit V (by omega)
    have hlow := he₁.trans (show (edges G₁ : ℝ) ≤ edges G by exact_mod_cast hmax.2 G₁ hG₁)
    have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
    have hlow' : dens r * (Fintype.card V : ℝ) ^ 2 / 2 - (minL r s + K₀) * Fintype.card V
        ≤ edges G := by
      refine le_trans ?_ hlow
      have h1 : (Fintype.card V / r : ℝ) * minL r s ≤ Fintype.card V * minL r s := by
        gcongr; exact div_le_self (by positivity) (by linarith)
      have h2 : K₀ ≤ K₀ * Fintype.card V := le_mul_of_one_le_right hK₀ hn1
      linarith
    obtain ⟨F, hrep, hcov, hexc, -, -, -⟩ := hfr V G (by omega) hG hlow'
    have hf : #F.exc ≤ f₀ := by exact_mod_cast hexc.trans hf₀
    obtain ⟨h1, h2, h3⟩ := edge_defects hG hr0 F hf hK₀ hlow
    rw [← hQ] at h1
    obtain ⟨h4, h5⟩ := tight_of_defects hG (by omega) hrep hcov hQ0 hf h1
    rw [← hT] at h5
    have h6 : edgeConst r f₀ * (#F.sing + 1) + 2 * K₀ ≤ E := by rw [hE]; gcongr
    have hcosteq : costL G F.c = minL r s := by
      refine cost_eq (minL_le hG.adm F) (by positivity) (h2.trans h6) ?_
      have h7 : (n₃ : ℝ) ≤ Fintype.card V := by exact_mod_cast (show n₃ ≤ Fintype.card V by omega)
      rw [lt_div_iff₀ (by positivity)]; linarith
    refine ⟨F, h5, hcosteq, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  refine ⟨T + E + K₀, by positivity, n₁ + n₂ + n₃ + 1, fun V _ hV =>
    ⟨fun G h1 h2 => ?_, exists_edgeMax_good (hex V (by omega)), fun G hG => ?_⟩⟩
  · obtain ⟨F, hF, hF2, -⟩ := core V hV G h1 h2
    exact ⟨F, ⟨hF.1, hF.2, by linarith [hF.3], by linarith [hF.4],
      fun i => by linarith [hF.5 i]⟩, hF2⟩
  · obtain ⟨G', h1, h2⟩ := exists_edgeMax_good (hex V (by omega))
    obtain ⟨F, -, -, h3⟩ := core V hV G' h1 h2
    have h4 : edges G = edges G' := le_antisymm (h1.2 G hG.1) (hG.2 G' h1.1)
    rw [h4]
    linarith

end ChromaticTuranSecondLayer
