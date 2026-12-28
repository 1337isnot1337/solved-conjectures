import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Shadows and intersecting families on a finite ground set

Consequences of the Kruskal-Katona and Erdős-Ko-Rado theorems of Mathlib for families on a
finite subset `W` of an arbitrary type. `shadow_ratio` is the estimate (9) of the written proof at
integer top parameters.
-/

open Finset
open scoped FinsetFamily

namespace IntersectingFamilyDegree

/-- The degree of a point: the number of members of the family that contain it. -/
def degree {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (i : α) : ℕ :=
  #(F.filter (fun K => i ∈ K))

lemma degree_le_card {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (i : α) :
    degree F i ≤ #F := card_filter_le _ _

lemma card_filter_notMem {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (i : α) :
    #(F.filter (fun K => i ∉ K)) = #F - degree F i := by
  have := card_filter_add_card_filter_not (s := F) (fun K => i ∈ K)
  rw [degree]
  omega

/-- Double counting of incidences between a point set and a family. -/
lemma sum_degree {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (A : Finset α) :
    ∑ i ∈ A, degree F i = ∑ K ∈ F, #(A ∩ K) := by
  simp_rw [degree, card_filter, ← filter_mem_eq_inter, card_filter]
  exact sum_comm

/-- A colex initial segment of every size up to the number of `r`-sets. -/
lemma exists_initSeg (n r m : ℕ) (hm : m ≤ n.choose r) :
    ∃ 𝒞 : Finset (Finset (Fin n)), #𝒞 = m ∧ Colex.IsInitSeg 𝒞 r := by
  classical
  induction m with
  | zero => exact ⟨∅, rfl, by simp [Colex.IsInitSeg]⟩
  | succ m ih =>
    obtain ⟨𝒞, hc, hsz, hin⟩ := ih (by omega)
    have hne : (powersetCard r (univ : Finset (Fin n)) \ 𝒞).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff 𝒞 (powersetCard r (univ : Finset (Fin n)))
      rw [card_powersetCard, card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨A, hA, hmin⟩ := exists_min_image _ (fun A => toColex A) hne
    rw [mem_sdiff, mem_powersetCard] at hA
    refine ⟨insert A 𝒞, by rw [card_insert_of_notMem hA.2, hc], ?_, ?_⟩
    · intro B hB
      rcases mem_insert.1 (mem_coe.1 hB) with rfl | hB
      · exact hA.1.2
      · exact hsz hB
    · intro B D hB hD
      by_cases hDC : D ∈ 𝒞
      · exact mem_insert_of_mem hDC
      rcases mem_insert.1 hB with rfl | hB
      · have := hmin D (mem_sdiff.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hD.2⟩, hDC⟩)
        exact absurd hD.1 (not_lt.2 this)
      · exact absurd (hin hB hD) hDC

/-- Local LYM, iterated. -/
lemma lym_iterate {x w : ℕ} {𝒜 : Finset (Finset (Fin x))}
    (h : (𝒜 : Set (Finset (Fin x))).Sized w) (hwx : w ≤ x) (i : ℕ) (hi : i ≤ w) :
    #𝒜 * x.choose (w - i) ≤ #(∂^[i] 𝒜) * x.choose w := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    have hs : (∂^[i] 𝒜 : Set (Finset (Fin x))).Sized (w - i) := h.shadow_iterate
    have h2 := local_lubell_yamamoto_meshalkin_inequality_div (𝕜 := ℚ) (by omega) hs
    rw [Fintype.card_fin, div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_pos (by omega))] at h2
    norm_cast at h2
    rw [Function.iterate_succ_apply']
    rw [show w - (i + 1) = w - i - 1 by omega]
    have hp : 0 < x.choose (w - i) := Nat.choose_pos (by omega)
    refine Nat.le_of_mul_le_mul_right ?_ hp
    calc #𝒜 * x.choose (w - i - 1) * x.choose (w - i)
        = (#𝒜 * x.choose (w - i)) * x.choose (w - i - 1) := by ring
      _ ≤ (#(∂^[i] 𝒜) * x.choose w) * x.choose (w - i - 1) := Nat.mul_le_mul_right _ h1
      _ = (#(∂^[i] 𝒜) * x.choose (w - i - 1)) * x.choose w := by ring
      _ ≤ (#(∂ (∂^[i] 𝒜)) * x.choose (w - i)) * x.choose w := Nat.mul_le_mul_right _ h2
      _ = _ := by ring

/-- The subsets of the first `x` points. -/
def first (n x : ℕ) : Finset (Fin n) := univ.filter (fun i => i.1 < x)

lemma card_first {n x : ℕ} (h : x ≤ n) : #(first n x) = x := by
  have h1 : (first n x).map Fin.valEmbedding = range x := by
    ext i
    simp only [first, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨j, hj, h'⟩ => h' ▸ hj, fun hi => ⟨⟨i, by omega⟩, hi, rfl⟩⟩
  rw [← card_map Fin.valEmbedding, h1, card_range]

lemma isInitSeg_first (n x r : ℕ) : Colex.IsInitSeg (powersetCard r (first n x)) r := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  rintro A B hA ⟨hlt, hB⟩
  rw [mem_powersetCard] at hA ⊢
  refine ⟨fun t ht => ?_, hB⟩
  rw [first, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  have : toColex (image Fin.val B) < toColex (image Fin.val A) := by
    rwa [Colex.toColex_image_lt_toColex_image Fin.val_strictMono]
  refine Colex.forall_lt_mono this.le ?_ t.1 (mem_image.2 ⟨t, ht, rfl⟩)
  simp_rw [mem_image]
  rintro _ ⟨a, ha, rfl⟩
  exact (mem_filter.1 (hA.1 ha)).2

/-- Transport of a family on a finite ground set to `Fin`. -/
lemma exists_transport {α : Type*} [DecidableEq α] (W : Finset α) :
    ∃ e : Fin #W ↪ α, univ.map e = W := by
  refine ⟨W.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext a
  simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact (W.equivFin.symm i).2
  · intro h
    exact ⟨W.equivFin ⟨a, h⟩, by simp⟩

/-- The pullback of a family along an embedding. -/
def pull {α : Type*} [DecidableEq α] {N : ℕ} (e : Fin N ↪ α) (𝒜 : Finset (Finset α)) :
    Finset (Finset (Fin N)) := univ.filter (fun A => A.map e ∈ 𝒜)

lemma card_pull {α : Type*} [DecidableEq α] {N : ℕ} (e : Fin N ↪ α) {𝒜 : Finset (Finset α)}
    (h : ∀ A ∈ 𝒜, A ⊆ univ.map e) : #(pull e 𝒜) = #𝒜 := by
  rw [← card_map (mapEmbedding e).toEmbedding]
  congr 1
  ext A
  simp only [pull, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact hB
  · intro hA
    obtain ⟨B, -, hB⟩ := subset_map_iff.1 (h A hA)
    exact ⟨B, by rwa [← hB], hB.symm⟩

lemma card_pull_le {α : Type*} [DecidableEq α] {N : ℕ} (e : Fin N ↪ α) (𝒜 : Finset (Finset α)) :
    #(pull e 𝒜) ≤ #𝒜 := by
  rw [← card_map (mapEmbedding e).toEmbedding]
  refine card_le_card fun A => ?_
  simp only [pull, mem_map, mem_filter, mem_univ, true_and]
  rintro ⟨B, hB, rfl⟩
  exact hB

/-- Display (9) at an integer top parameter: a family of at most `x.choose w` many `w`-sets has at
least the share of `u`-subsets that all `w`-subsets of an `x`-set have. -/
theorem shadow_ratio {α : Type*} [DecidableEq α] {W : Finset α} {𝒜 ℬ : Finset (Finset α)}
    {w x u : ℕ} (h𝒜 : 𝒜 ⊆ powersetCard w W) (hx : #𝒜 ≤ x.choose w) (hwx : w ≤ x)
    (hxW : x ≤ #W) (hu : u ≤ w) (hB : ∀ A ∈ 𝒜, ∀ B ⊆ A, #B = u → B ∈ ℬ) :
    #𝒜 * x.choose u ≤ #ℬ * x.choose w := by
  obtain ⟨e, he⟩ := exists_transport W
  have hc := card_pull e (𝒜 := 𝒜) (by rw [he]; exact fun A hA => (mem_powersetCard.1 (h𝒜 hA)).1)
  have hsz : (pull e 𝒜 : Set (Finset (Fin #W))).Sized w := by
    intro A hA
    have := (mem_powersetCard.1 (h𝒜 (mem_filter.1 (mem_coe.1 hA)).2)).2
    rwa [card_map] at this
  have hsh : ∂^[w - u] (pull e 𝒜) ⊆ pull e ℬ := by
    intro B hB'
    rw [mem_shadow_iterate_iff_exists_sdiff] at hB'
    obtain ⟨A, hA, hBA, hcard⟩ := hB'
    rw [pull, mem_filter]
    refine ⟨mem_univ _, hB _ (mem_filter.1 hA).2 _ (map_subset_map.2 hBA) ?_⟩
    rw [card_map]
    have h1 := hsz (mem_coe.2 hA)
    rw [card_sdiff_of_subset hBA] at hcard
    have := card_le_card hBA
    omega
  obtain ⟨𝒞, hCc, hC⟩ := exists_initSeg #W w #𝒜 (hx.trans (Nat.choose_le_choose _ hxW))
  have hCsub : 𝒞 ⊆ powersetCard w (first #W x) := by
    rcases hC.total (isInitSeg_first #W x w) with h | h
    · exact h
    · refine (eq_of_subset_of_card_le h ?_).ge
      rw [hCc, card_powersetCard, card_first hxW]
      exact hx
  have hkk := iterated_kk (k := w - u) hsz (by rw [hc, hCc]) hC
  obtain ⟨e', he'⟩ := exists_transport (first #W x)
  have hf := card_first hxW
  have hc' := card_pull e' (𝒜 := 𝒞)
    (by rw [he']; exact fun A hA => (mem_powersetCard.1 (hCsub hA)).1)
  have hsz' : (pull e' 𝒞 : Set (Finset (Fin #(first #W x)))).Sized w := by
    intro A hA
    have := hC.1 (mem_coe.2 (mem_filter.1 (mem_coe.1 hA)).2)
    rwa [card_map] at this
  have hsh' : ∂^[w - u] (pull e' 𝒞) ⊆ pull e' (∂^[w - u] 𝒞) := by
    intro B hB'
    rw [mem_shadow_iterate_iff_exists_sdiff] at hB'
    obtain ⟨A, hA, hBA, hcard⟩ := hB'
    rw [pull, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_shadow_iterate_iff_exists_sdiff]
    exact ⟨A.map e', (mem_filter.1 hA).2, map_subset_map.2 hBA, by
      rw [← hcard, ← Finset.map_sdiff, card_map]⟩
  have hl := lym_iterate hsz' (by omega) (w - u) (by omega)
  have hcx : ∀ r, (#(first #W x)).choose r = x.choose r := fun r => by rw [hf]
  rw [hc', hCc, hcx, hcx, show w - (w - u) = u by omega] at hl
  refine hl.trans (Nat.mul_le_mul_right _ ?_)
  calc _ ≤ #(pull e' (∂^[w - u] 𝒞)) := card_le_card hsh'
    _ ≤ #(∂^[w - u] 𝒞) := card_pull_le _ _
    _ ≤ #(∂^[w - u] (pull e 𝒜)) := hkk
    _ ≤ #(pull e ℬ) := card_le_card hsh
    _ ≤ #ℬ := card_pull_le _ _

/-- The Erdős-Ko-Rado theorem on a finite ground set. -/
theorem ekr {α : Type*} [DecidableEq α] {W : Finset α} {𝒜 : Finset (Finset α)} {k : ℕ}
    (h𝒜 : 𝒜 ⊆ powersetCard k W) (hi : (𝒜 : Set (Finset α)).Intersecting) (hk : 2 * k ≤ #W) :
    #𝒜 ≤ (#W - 1).choose (k - 1) := by
  obtain ⟨e, he⟩ := exists_transport W
  have hc := card_pull e (𝒜 := 𝒜) (by rw [he]; exact fun A hA => (mem_powersetCard.1 (h𝒜 hA)).1)
  rw [← hc]
  refine erdos_ko_rado ?_ ?_ (by omega)
  · intro A hA B hB hAB
    exact hi (mem_coe.2 (mem_filter.1 (mem_coe.1 hA)).2) (mem_coe.2 (mem_filter.1 (mem_coe.1 hB)).2)
      ((disjoint_map e).2 hAB)
  · intro A hA
    have := (mem_powersetCard.1 (h𝒜 (mem_filter.1 (mem_coe.1 hA)).2)).2
    rwa [card_map] at this

end IntersectingFamilyDegree
