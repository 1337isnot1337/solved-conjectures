import Conjectures.DeepIntersectingShadows.Band
import Conjectures.DeepIntersectingShadows.Bridge
import Conjectures.DeepIntersectingShadows.FullDown
import Conjectures.DeepIntersectingShadows.TwoStep

/-!
# Intersecting families without long chains

The reduction of Li and Wu to the deep shadow problem, with its proof, and the large-order answer to
the question of Balogh, Linz and Patkós.
-/

open Finset

namespace DeepIntersectingShadows

/-! ### The reduction -/

section reduction

variable {n r k : ℕ}

/-- The levels `b, …, r` without the shadow of `G`, together with `G`. -/
def band (r k : ℕ) (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((univ.filter fun A => r + 1 - k ≤ #A ∧ #A ≤ r) \ falling (r + 1 - k) G) ∪ G

lemma mem_band {G : Finset (Finset (Fin n))} {A : Finset (Fin n)} : A ∈ band r k G ↔
    ((r + 1 - k ≤ #A ∧ #A ≤ r) ∧ A ∉ falling (r + 1 - k) G) ∨ A ∈ G := by simp [band]

lemma card_levels (n b r : ℕ) : #(univ.filter fun A : Finset (Fin n) => b ≤ #A ∧ #A ≤ r) =
    ∑ j ∈ Ico b (r + 1), n.choose j := by
  rw [card_eq_sum_card_fiberwise (f := card) (t := Ico b (r + 1)) fun A hA => by
    have := (mem_filter.1 (mem_coe.1 hA)).2
    simp only [coe_Ico, Set.mem_Ico]; omega]
  refine sum_congr rfl fun j hj => ?_
  conv_rhs => rw [← Fintype.card_fin n, ← card_univ, ← card_powersetCard]
  refine congrArg card ?_
  ext A
  rw [mem_Ico] at hj
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  omega

lemma card_band (hk : 1 ≤ k) (hkr : k ≤ r + 1) {G : Finset (Finset (Fin n))}
    (hG : (G : Set (Finset (Fin n))).Sized (r + 1)) :
    (#(band r k G) : ℤ) = ∑ j ∈ Ico (r + 1 - k) (r + 1), (n.choose j : ℤ) +
      score (r + 1 - k) G := by
  have h1 : Disjoint ((univ.filter fun A : Finset (Fin n) => r + 1 - k ≤ #A ∧ #A ≤ r) \
      falling (r + 1 - k) G) G := disjoint_left.2 fun A hA hA' => by
    have h2 := (mem_filter.1 (mem_sdiff.1 hA).1).2
    have := hG (mem_coe.2 hA')
    omega
  have h2 : falling (r + 1 - k) G ⊆ univ.filter fun A : Finset (Fin n) => r + 1 - k ≤ #A ∧ #A ≤ r :=
    fun A hA => by
      have := (mem_falling.1 hA).2
      simp only [mem_filter, mem_univ, true_and]; omega
  have h3 := card_sdiff_add_card_eq_card h2
  rw [band, card_union_of_disjoint h1, score]
  rw [card_levels] at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) h3
  push_cast at h4 ⊢
  linarith

lemma kSperner_band (hk : 1 ≤ k) (hkr : k ≤ r + 1) {G : Finset (Finset (Fin n))}
    (hG : (G : Set (Finset (Fin n))).Sized (r + 1)) : KSperner k (band r k G) := by
  classical
  -- subtract one below the members of `G`
  have key : ∀ A ∈ band r k G, (∃ B ∈ G, A ⊆ B) → r + 1 - k < #A := by
    rintro A hA ⟨B, hB, hAB⟩
    rcases mem_band.1 hA with ⟨h1, h2⟩ | h1
    · refine lt_of_le_of_ne h1.1 fun h3 => h2 (mem_falling.2 ⟨⟨B, hB, hAB⟩, h3.symm⟩)
    · have := hG (mem_coe.2 h1); omega
  have hr : ∀ A ∈ band r k G, r + 1 - k ≤ #A ∧ (#A ≤ r ∨ A ∈ G ∧ #A = r + 1) := fun A hA => by
    rcases mem_band.1 hA with ⟨h1, h2⟩ | h1
    · exact ⟨h1.1, Or.inl h1.2⟩
    · have := hG (mem_coe.2 h1); exact ⟨by omega, Or.inr ⟨h1, this⟩⟩
  refine kSperner_iff.2 ⟨fun A => if ∃ B ∈ G, A ⊆ B then #A - (r + 1 - k) - 1 else #A - (r + 1 - k),
    fun A hA => ?_, fun A hA B hB hAB => ?_⟩
  · beta_reduce
    obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := hr A hA
    · split_ifs <;> omega
    · rw [ite_eq_left ⟨A, h2, Subset.rfl⟩]; omega
  · beta_reduce
    have h1 := card_lt_card hAB
    have h2 := (hr A hA).1
    by_cases h3 : ∃ C ∈ G, B ⊆ C
    · have h4 : ∃ C ∈ G, A ⊆ C := h3.imp fun C hC => ⟨hC.1, hAB.subset.trans hC.2⟩
      have := key A hA h4
      rw [ite_eq_left h3, ite_eq_left h4]; omega
    · rw [ite_eq_right h3]
      split_ifs <;> omega

lemma union_band {G : Finset (Finset (Fin n))}
    (hG : (G : Set (Finset (Fin n))).Sized (r + 1)) (hI : (G : Set (Finset (Fin n))).Intersecting) :
    ∀ A ∈ band r k G, ∀ B ∈ band r k G, #(A ∪ B) ≤ 2 * r + 1 := by
  intro A hA B hB
  have h1 := card_union_add_card_inter A B
  rcases mem_band.1 hA with ⟨h2, -⟩ | h2 <;> rcases mem_band.1 hB with ⟨h3, -⟩ | h3
  · omega
  · have := hG (mem_coe.2 h3); omega
  · have := hG (mem_coe.2 h2); omega
  · have h4 := hG (mem_coe.2 h2)
    have h5 := hG (mem_coe.2 h3)
    have h6 : 0 < #(A ∩ B) := by
      rw [card_pos, ← not_disjoint_iff_nonempty_inter]
      exact hI (mem_coe.2 h2) (mem_coe.2 h3)
    omega

/-- The upper bound in the reduction of Li and Wu. -/
lemma card_le_of_union (hk : k ≤ r + 1) (hn : 2 * r + 1 < n) {F : Finset (Finset (Fin n))}
    (hF : KSperner k F) (hu : ∀ A ∈ F, ∀ B ∈ F, #(A ∪ B) ≤ 2 * r + 1) :
    (#F : ℤ) ≤ ∑ j ∈ Ico (r + 1 - k) (r + 1), (n.choose j : ℤ) + g n r k := by
  let D : Finset (Finset (Fin n)) := univ.filter fun X => ∃ A ∈ F, X ⊆ A
  have hD : ∀ {X}, X ∈ D ↔ ∃ A ∈ F, X ⊆ A := by simp [D]
  obtain ⟨D', h1, h2, h3, F', h4, h5, h6⟩ := exists_full (D := D) (s := 2 * r + 1) (k := k) (m := #F)
    (fun X hX Y hY => by obtain ⟨A, hA, h⟩ := hD.1 hX; exact hD.2 ⟨A, hA, hY.trans h⟩)
    (fun X hX Y hY => by
      obtain ⟨A, hA, h⟩ := hD.1 hX
      obtain ⟨B, hB, h'⟩ := hD.1 hY
      exact (card_le_card (union_subset_union h h')).trans (hu A hA B hB))
    ⟨F, fun A hA => hD.2 ⟨A, hA, Subset.rfl⟩, hF, le_rfl⟩
  have hsz : ∀ A ∈ D', #A ≤ r + 1 := by
    intro A hA
    by_contra hcon
    push Not at hcon
    obtain ⟨A', h7, h8⟩ := exists_subset_card_eq (s := A) (n := r + 1) hcon.le
    obtain ⟨B, h9, h10⟩ := exists_subset_card_eq (s := A'ᶜ) (n := r + 1) (by
      rw [card_compl, Fintype.card_fin, h8]; omega)
    have h11 := h2 A' (h1 A hA A' h7) B (h3 A hA B (by omega))
    rw [card_union_of_disjoint (disjoint_left.2 fun x hx hx' => (mem_compl.1 (h9 hx')) hx)] at h11
    omega
  have hg0 : 0 ≤ g n r k := (isGreatest_g n r k).2
    ⟨∅, by simp [Set.Sized], by simp [Set.Intersecting], by simp [score, falling]⟩
  have h7 := card_le_band (k := k) (b := r + 1 - k) (r := r) (m := (g n r k).toNat) (F := F')
    (H := D'.filter fun A => #A = r + 1) (by omega) (by rw [Fintype.card_fin]; omega) h5
    (fun A hA => hsz A (h4 hA)) (fun A hA h => mem_filter.2 ⟨h4 hA, h⟩)
    (fun A hA => (mem_filter.1 hA).2) (fun G hG => by
      have h8 : score (r + 1 - k) G ≤ g n r k := (isGreatest_g n r k).2 ⟨G,
        fun A hA => (mem_filter.1 (hG (mem_coe.1 hA))).2, fun A hA B hB hAB => by
          obtain ⟨h9, h10⟩ := mem_filter.1 (hG (mem_coe.1 hA))
          obtain ⟨h11, h12⟩ := mem_filter.1 (hG (mem_coe.1 hB))
          have := h2 A h9 B h11
          rw [card_union_of_disjoint hAB] at this
          omega, rfl⟩
      rw [score] at h8
      omega)
  rw [Fintype.card_fin] at h7
  have h8 : ((#F : ℕ) : ℤ) ≤ ((∑ j ∈ Ico (r + 1 - k) (r + 1), n.choose j + (g n r k).toNat : ℕ) : ℤ) := by
    exact_mod_cast h6.trans h7
  rw [Nat.cast_add, Int.toNat_of_nonneg hg0] at h8
  exact_mod_cast h8

/-- **Theorem 1.8 of Li and Wu.** For `1 ≤ k ≤ r + 1` and `n > 2 r + 1`, the largest size of a
`k`-Sperner family on `n` points in which every union of two members has at most `2 r + 1` points is
the sum of the levels `r + 1 - k, …, r` plus the largest score of the deep shadow problem. -/
theorem li_wu (hk : 1 ≤ k) (hkr : k ≤ r + 1) (hn : 2 * r + 1 < n) :
    IsGreatest {x : ℤ | ∃ F : Finset (Finset (Fin n)), KSperner k F ∧
      (∀ A ∈ F, ∀ B ∈ F, #(A ∪ B) ≤ 2 * r + 1) ∧ (#F : ℤ) = x}
      (∑ j ∈ Ico (r + 1 - k) (r + 1), (n.choose j : ℤ) + g n r k) := by
  constructor
  · obtain ⟨G, h1, h2, h3⟩ := (isGreatest_g n r k).1
    exact ⟨band r k G, kSperner_band hk hkr h1, union_band h1 h2, by rw [card_band hk hkr h1, h3]⟩
  · rintro x ⟨F, h1, h2, rfl⟩
    exact card_le_of_union hkr hn h1 h2

end reduction

/-! ### The question of Balogh, Linz and Patkós -/

section question

variable {n r t k : ℕ}

/-- The sizes of the `t`-intersecting `k`-Sperner families on `n` points. A single member is also
required to have at least `t` points. -/
def sizes (n t k : ℕ) : Set ℤ := {x | ∃ F : Finset (Finset (Fin n)), KSperner k F ∧
  (∀ A ∈ F, ∀ B ∈ F, t ≤ #(A ∩ B)) ∧ (#F : ℤ) = x}

lemma kSperner_compl {F : Finset (Finset (Fin n))} (hF : KSperner k F) :
    KSperner k (F.image compl) := by
  obtain ⟨h, h1, h2⟩ := kSperner_iff.1 hF
  refine kSperner_iff.2 ⟨fun A => k - 1 - h Aᶜ, fun A hA => ?_, fun A hA B hB hAB => ?_⟩
  · obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
    have := h1 A' hA'
    change k - 1 - h A'ᶜᶜ < k; omega
  · obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
    obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
    have h3 := h2 B' hB' A' hA' (compl_ssubset_compl.1 hAB)
    have h4 := h1 A' hA'
    change k - 1 - h A'ᶜᶜ < k - 1 - h B'ᶜᶜ
    rw [compl_compl, compl_compl]; omega

lemma card_inter_compl (hn : n = 2 * r + t + 1) (A B : Finset (Fin n)) :
    t ≤ #(Aᶜ ∩ Bᶜ) ↔ #(A ∪ B) ≤ 2 * r + 1 := by
  rw [← compl_union, card_compl, Fintype.card_fin]
  have := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at this
  omega

lemma sum_levels (hkr : k ≤ r + 1) (hn : n = 2 * r + t + 1) :
    ∑ j ∈ Ico (r + 1 - k) (r + 1), (n.choose j : ℤ) = ∑ j ∈ Icc 1 k, (n.choose (r + t + j) : ℤ) := by
  refine sum_nbij' (fun j => r + 1 - j) (fun j => r + 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_Ico] at hj; rw [mem_Icc]; omega
  · intro j hj; rw [mem_Icc] at hj; rw [mem_Ico]; omega
  · intro j hj; rw [mem_Ico] at hj; omega
  · intro j hj; rw [mem_Icc] at hj; omega
  · intro j hj
    rw [mem_Ico] at hj
    rw [Nat.choose_symm_of_eq_add (show n = j + (r + t + (r + 1 - j)) by omega)]

/-- The reduction for `t`-intersecting families, with `n = 2 r + t + 1`. -/
theorem isGreatest_sizes (ht : 1 ≤ t) (hk : 1 ≤ k) (hkr : k ≤ r + 1) (hn : n = 2 * r + t + 1) :
    IsGreatest (sizes n t k) (∑ j ∈ Icc 1 k, (n.choose (r + t + j) : ℤ) + g n r k) := by
  rw [← sum_levels hkr hn]
  obtain ⟨⟨F, h1, h2, h3⟩, h4⟩ := li_wu (n := n) hk hkr (by omega)
  refine ⟨⟨F.image compl, kSperner_compl h1, fun A hA B hB => ?_, ?_⟩, ?_⟩
  · obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
    obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
    exact (card_inter_compl hn A' B').2 (h2 A' hA' B' hB')
  · rw [card_image_of_injective _ compl_injective, h3]
  · rintro x ⟨F, h5, h6, rfl⟩
    refine h4 ⟨F.image compl, kSperner_compl h5, fun A hA B hB => ?_, ?_⟩
    · obtain ⟨A', hA', rfl⟩ := mem_image.1 hA
      obtain ⟨B', hB', rfl⟩ := mem_image.1 hB
      exact (card_inter_compl hn _ _).1 (by rw [compl_compl, compl_compl]; exact h6 A' hA' B' hB')
    · rw [card_image_of_injective _ compl_injective]

/-- The construction for a marked set `B` of size `t + 2 i`: the sets of size `a = r + t` with at
least `t + i` points in `B`, all sets of sizes `a + 1, …, a + k - 1`, and the sets of size `a + k`
with fewer than `t + i` points in `B`. -/
def family (n r t k i : ℕ) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun A => (#A = r + t ∧ t + i ≤ #(A ∩ B)) ∨ (r + t < #A ∧ #A < r + t + k) ∨
    (#A = r + t + k ∧ #(A ∩ B) < t + i)

/-- The construction consists of the complements of the family in the reduction. -/
lemma family_eq {i : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r + 1) (hi : i ≤ r) (hn : n = 2 * r + t + 1)
    {B : Finset (Fin n)} (hB : #B = t + 2 * i) :
    family n r t k i B = (band r k (few n r i B)).image compl := by
  have hcard : ∀ A : Finset (Fin n), #A + #Aᶜ = n := fun A => by
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ A
    rw [Fintype.card_fin] at this; omega
  have hB' : ∀ A : Finset (Fin n), #(A ∩ B) + #(Aᶜ ∩ B) = t + 2 * i := fun A => by
    rw [← hB, inter_comm A, inter_comm Aᶜ, ← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
  have hfall : ∀ A : Finset (Fin n), #A = r + t + k →
      (Aᶜ ∈ falling (r + 1 - k) (few n r i B) ↔ t + i ≤ #(A ∩ B)) := by
    intro A hA
    rw [mem_falling]
    constructor
    · rintro ⟨⟨C, hC, h1⟩, -⟩
      have h2 := (mem_few.1 hC).2
      have h3 := card_le_card (inter_subset_inter_right (u := B) h1)
      have := hB' A
      omega
    · intro h1
      obtain ⟨Z, h2, h3⟩ := exists_subset_card_eq h1
      obtain ⟨S, h4, h5, h6⟩ := exists_subsuperset_card_eq (h2.trans inter_subset_left)
        (n := r + t) (by omega) (by omega)
      refine ⟨⟨Sᶜ, mem_few.2 ⟨?_, ?_⟩, compl_subset_compl.2 h5⟩, ?_⟩
      · have := hcard S; omega
      · have h7 := card_le_card (subset_inter h4 (h2.trans inter_subset_right))
        have := hB' S
        omega
      · have := hcard A; omega
  ext A
  have h1 := hcard A
  have h2 := hB' A
  have h3 : A ∈ (band r k (few n r i B)).image compl ↔ Aᶜ ∈ band r k (few n r i B) := by
    rw [mem_image]
    exact ⟨by rintro ⟨C, hC, rfl⟩; rwa [compl_compl], fun h => ⟨_, h, compl_compl A⟩⟩
  rw [h3, mem_band, mem_few]
  simp only [family, mem_filter, mem_univ, true_and]
  by_cases h4 : #A = r + t + k
  · rw [hfall A h4]; omega
  · have h5 : Aᶜ ∉ falling (r + 1 - k) (few n r i B) := fun h5 => by
      have := (mem_falling.1 h5).2; omega
    simp only [h5, not_false_eq_true, and_true]
    omega

/-- The candidate scores are the scores of the families of all `(r + 1)`-sets with at most `i` points
in a marked set of size `t + 2 i`. -/
theorem score_few {i : ℕ} (hk : k ≤ r + 1) (hi : i ≤ r) (hn : n = 2 * r + t + 1)
    {B : Finset (Fin n)} (hB : #B = t + 2 * i) : score (r + 1 - k) (few n r i B) = c t r k i := by
  subst hn
  set B' : Finset (Fin (2 * r + t + 1)) := univ.filter fun x => (x : ℕ) < t + 2 * i
  have hBm : B'.map Fin.valEmbedding = range (t + 2 * i) := by
    ext x
    simp only [B', mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨y, h1, h2⟩ => h2 ▸ h1, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  have hB' : #B' = t + 2 * i := by rw [← card_map Fin.valEmbedding, hBm, card_range]
  have hsz : (few (2 * r + t + 1) r i B' : Set (Finset (Fin (2 * r + t + 1)))).Sized (r + 1) :=
    fun A hA => (mem_few.1 (mem_coe.1 hA)).1
  have hfew : ∀ S : Finset ℕ, S ⊆ range (2 * r + t + 1) → #S = r + t →
      (dec (2 * r + t + 1) S ∈ few (2 * r + t + 1) r i B' ↔ t + i ≤ #(S ∩ range (t + 2 * i))) := by
    intro S hS hSc
    have h2 : #(S ∩ range (t + 2 * i)) = t + 2 * i - #(dec (2 * r + t + 1) S ∩ B') := by
      conv_lhs => rw [← comp_dec hS, ← hBm]
      rw [comp, ← map_inter, card_map, inter_comm, ← sdiff_eq_inter_compl, card_sdiff, hB']
    have h3 : #(dec (2 * r + t + 1) S ∩ B') ≤ t + 2 * i := hB' ▸ card_le_card inter_subset_right
    rw [mem_few, card_dec hS]
    omega
  have hlvl : ∀ l, lvl (r + t + l) (toT (few (2 * r + t + 1) r i B')) =
      lvl (r + t + l) (full (2 * r + t + 1) (t + 2 * i) (cand t i)) := by
    intro l
    ext Y
    rw [mem_lvl, mem_lvl, mem_toT, mem_full, mem_cand]
    refine and_congr_left fun hY => and_congr_right fun hYn => ?_
    constructor
    · rintro ⟨A, hA, h1⟩
      refine ⟨inter_subset_right, ?_⟩
      have h2 := (hfew (comp A) (comp_subset A) (by
        rw [card_comp, (mem_few.1 hA).1]; omega)).1 (by rwa [dec_comp])
      exact h2.trans (card_le_card (inter_subset_inter_right h1))
    · rintro ⟨-, h1⟩
      obtain ⟨Z, h2, h3⟩ := exists_subset_card_eq h1
      obtain ⟨S, h4, h5, h6⟩ := exists_subsuperset_card_eq (h2.trans inter_subset_left)
        (n := r + t) (by omega) (by omega)
      have h7 := h5.trans hYn
      refine ⟨dec _ S, (hfew S h7 h6).2 ?_, by rwa [comp_dec h7]⟩
      rw [← h3]
      exact card_le_card (subset_inter h4 (h2.trans inter_subset_right))
  have h0 := hlvl 0
  rw [add_zero] at h0
  rw [score_few_eq (hB.trans hB'.symm), ← W_toT hk hsz, W_full, h0, hlvl k,
    ← W_eq_full (by omega) (adm_cand t i),
    show 2 * r + t + 1 - (t + 2 * i) = 2 * r + 1 - 2 * i by omega, W_cand]

/-- The construction is a `t`-intersecting `k`-Sperner family, and its size is the sum of the levels
`a + 1, …, a + k` plus the candidate score. -/
theorem family_spec {i : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r + 1) (hi : i ≤ r)
    (hn : n = 2 * r + t + 1) {B : Finset (Fin n)} (hB : #B = t + 2 * i) :
    KSperner k (family n r t k i B) ∧
      (∀ A ∈ family n r t k i B, ∀ A' ∈ family n r t k i B, t ≤ #(A ∩ A')) ∧
      (#(family n r t k i B) : ℤ) = ∑ j ∈ Icc 1 k, (n.choose (r + t + j) : ℤ) + c t r k i := by
  have hsz : (few n r i B : Set (Finset (Fin n))).Sized (r + 1) :=
    fun A hA => (mem_few.1 (mem_coe.1 hA)).1
  have hI : (few n r i B : Set (Finset (Fin n))).Intersecting := by
    subst hn; exact few_intersecting hB hi
  rw [family_eq hk hkr hi hn hB]
  refine ⟨kSperner_compl (kSperner_band hk hkr hsz), fun A hA A' hA' => ?_, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hA
    obtain ⟨C', hC', rfl⟩ := mem_image.1 hA'
    exact (card_inter_compl hn C C').2 (union_band hsz hI C hC C' hC')
  · rw [card_image_of_injective _ compl_injective, card_band hk hkr hsz, score_few hkr hi hn hB,
      sum_levels hkr hn]

/-- For `t = 1` or `k = 1` the first candidate is optimal at every order. -/
theorem g_eq_zero (ht : 1 ≤ t) (hkr : k ≤ r + 1) (h : t = 1 ∨ k = 1) (hn : n = 2 * r + t + 1) :
    g n r k = c t r k 0 := by
  subst hn
  exact g_eq_of_unimodal ht hkr (Nat.zero_le r) (by simp)
    fun j _ hj => c_le_of_eq_one (by omega) ht h

lemma index_zero (h : t = 1 ∨ k = 1) : (t - 1) * (k - 1) / 2 = 0 := by
  rcases h with rfl | rfl <;> simp

/-- **The large-order answer.** Fix `t ≥ 1` and `k ≥ 1`, and put `I = (t - 1) (k - 1) / 2`, rounded
down. For all large `n = 2 r + t + 1`, the largest size of a `t`-intersecting `k`-Sperner family on
`n` points is the sum of the levels `a + 1, …, a + k` plus the candidate score with index `I`, where
`a = r + t`. -/
theorem large_order (t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r,
    n = 2 * r + t + 1 →
    IsGreatest (sizes n t k)
      (∑ j ∈ Icc 1 k, (n.choose (r + t + j) : ℤ) + c t r k ((t - 1) * (k - 1) / 2)) := by
  by_cases h : t = 1 ∨ k = 1
  · refine ⟨2 * k + t + 1, fun n hn r hr => ?_⟩
    rw [index_zero h, ← g_eq_zero ht (by omega) h hr]
    exact isGreatest_sizes ht hk (by omega) hr
  · push Not at h
    obtain ⟨R, hR⟩ := theorem_three t k ht (by omega)
    refine ⟨2 * (R + k) + t + 1, fun n hn r hr => ?_⟩
    rw [← (isGreatest_g n r k).unique (hR r (by omega) n hr).1]
    exact isGreatest_sizes ht hk (by omega) hr

/-- The candidate with index zero is optimal for all large orders exactly when
`(t - 1) (k - 1) ≤ 1`. -/
theorem index_zero_iff (t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r, n = 2 * r + t + 1 → IsGreatest (sizes n t k)
      (∑ j ∈ Icc 1 k, (n.choose (r + t + j) : ℤ) + c t r k 0)) ↔ (t - 1) * (k - 1) ≤ 1 := by
  obtain ⟨n₁, h1⟩ := large_order t k ht hk
  constructor
  · rintro ⟨n₀, h0⟩
    by_contra hcon
    have hk2 : 2 ≤ k := by
      by_contra h2
      obtain rfl : k = 1 := by omega
      simp at hcon
    obtain ⟨I, hI⟩ : ∃ I, I = (t - 1) * (k - 1) / 2 := ⟨_, rfl⟩
    have hI1 : 1 ≤ I := by omega
    set r := n₀ + n₁ + I + k
    have h2 := (h0 (2 * r + t + 1) (by omega) r rfl).unique (h1 (2 * r + t + 1) (by omega) r rfl)
    rw [← hI, add_right_inj] at h2
    have h3 : ∀ j ≤ I, c t r k 0 + j ≤ c t r k j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have h4 := ih (by omega)
        have h5 : c t r k j < c t r k (j + 1) := c_lt (by omega) hk2 ht (by
          have : 2 * I ≤ (t - 1) * (k - 1) := by omega
          omega)
        push_cast; omega
    have := h3 I le_rfl
    omega
  · intro h
    refine ⟨n₁, fun n hn r hr => ?_⟩
    have := h1 n hn r hr
    rwa [show (t - 1) * (k - 1) / 2 = 0 by omega] at this

/-- For `t = k = 2` the candidate with index zero is optimal for every odd `n ≥ 13`. -/
theorem two_two (hn : n = 2 * r + 3) (h : 13 ≤ n) :
    IsGreatest (sizes n 2 2) ((n.choose (r + 3) : ℤ) + n.choose (r + 4) + c 2 r 2 0) := by
  have h1 := isGreatest_sizes (n := n) (r := r) (t := 2) (k := 2) (by omega) (by omega) (by omega) hn
  rwa [hn, g_two_two (by omega), ite_eq_right (by omega), ← hn, sum_Icc_succ_top (by omega),
    Icc_self, sum_singleton] at h1

end question

end DeepIntersectingShadows
