import Conjectures.DeepIntersectingShadows.Exact

/-!
# Theorem 3
-/

open Finset

namespace DeepIntersectingShadows

/-- For large `r` a shifted optimal family has the lower level of the candidate with index
`(t - 1) (k - 1) / 2`. -/
theorem shifted_large (t k : ℕ) (ht : 1 ≤ t) (hk : 2 ≤ k) : ∃ R : ℕ, ∀ r ≥ R,
    ∀ F, Adm t (range (2 * r + t + 1)) F → Shifted F →
    (∀ T, Adm t (range (2 * r + t + 1)) T → W (r + t) k 0 T ≤ W (r + t) k 0 F) →
    W (r + t) k 0 F = c t r k ((t - 1) * (k - 1) / 2) ∧
    lvl (r + t) F = star (2 * r + t + 1) (r + t) (t + (t - 1) * (k - 1) / 2)
      (range (t + 2 * ((t - 1) * (k - 1) / 2))) := by
  obtain ⟨C, hC, R, hR⟩ := exists_close t k ht hk
  obtain ⟨I, hI⟩ : ∃ I, I = (t - 1) * (k - 1) / 2 := ⟨_, rfl⟩
  rw [← hI] at hR ⊢
  obtain ⟨E, hE⟩ : ∃ E, E = 8 * I + 8 * t + 8 * k := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (C * (2 ^ (3 * t + 4 * I + k) * 4 ^ E))
  refine ⟨R + K + 20 * E + 20, fun r hr F hF hFs hmax => ?_⟩
  obtain ⟨H, h1, h2, h3⟩ := hR r (by omega) F hF hFs hmax
  obtain ⟨x, hx⟩ : ∃ x, x + (4 * I + 2 * t + k) = 2 * r + 1 := ⟨2 * r + 1 - (4 * I + 2 * t + k),
    by omega⟩
  have hnm : 2 * r + t + 1 - (t + 2 * I) = 2 * r + 1 - 2 * I := by omega
  have hsmall : ∀ e, x ≤ 2 * e + E → 2 * e ≤ x + E →
      dist (r + t) (2 * r + 1 - 2 * I) (t + 2 * I) (lvl (r + t) F) H ≤ x.choose e := by
    intro e he1 he2
    have h4 := choose_le_const (x := x) (e := e) (E := E) (by omega) he1 he2 (3 * t + 4 * I + k)
      (r + t)
    rw [show x + (3 * t + 4 * I + k) = 2 * r + t + 1 by omega] at h4
    have h4' : ((2 * r + t + 1).choose (r + t) : ℝ) ≤ 2 ^ (3 * t + 4 * I + k) * 4 ^ E * x.choose e := by
      exact_mod_cast h4
    have h5 := h3.trans (mul_le_mul_of_nonneg_left h4' hC)
    have h6 : (K : ℝ) ≤ (2 * r + t + 1 : ℕ) := by exact_mod_cast (by omega : K ≤ 2 * r + t + 1)
    have h7 := mul_le_mul_of_nonneg_right (hK.trans h6) (by positivity : (0 : ℝ) ≤ x.choose e)
    have h8 : (0 : ℝ) < (2 * r + t + 1 : ℕ) := by positivity
    have h9 : (dist (r + t) (2 * r + 1 - 2 * I) (t + 2 * I) (lvl (r + t) F) H : ℝ) ≤ x.choose e := by
      refine le_of_mul_le_mul_left ?_ h8
      linarith
    exact_mod_cast h9
  obtain ⟨h4, h5⟩ := eq_of_close (k := k) (x := x) (a := r + t) hF h1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (fun p hp => by
      rw [hnm]
      exact ⟨hsmall (2 * r + 1 - 2 * I - (r + t - p)) (by omega) (by omega),
        hsmall (r + t - p + k) (by omega) (by omega)⟩)
  rw [hnm] at h4 h5
  have h6 := W_le_of_max (N := 2 * r + 1 - 2 * I) (by omega) hmax h1
  have h7 := W_le_of_max (N := 2 * r + 1 - 2 * I) (by omega) hmax (adm_cand t I)
  rw [W_cand] at h7
  obtain ⟨h8, h9⟩ := tight (r := r) ht hk I (by omega)
    (fun j hj => c_lt (by omega) hk ht (by omega)) H h1 h2
  have h10 := h9 (by omega)
  refine ⟨by omega, ?_⟩
  rw [h5 (by omega), h10]
  ext S
  rw [mem_lvl, mem_full, mem_star, mem_cand]
  constructor
  · rintro ⟨⟨a1, -, a2⟩, a3⟩; exact ⟨a1, a3, a2⟩
  · rintro ⟨a1, a3, a2⟩; exact ⟨⟨a1, inter_subset_right, a2⟩, a3⟩

section perm

variable {n : ℕ}

lemma score_map (σ : Equiv.Perm (Fin n)) (b : ℕ) (G : Finset (Finset (Fin n))) :
    score b (G.image fun A => A.map σ.toEmbedding) = score b G := by
  have hinj : Function.Injective fun A : Finset (Fin n) => A.map σ.toEmbedding :=
    map_injective _
  have : falling b (G.image fun A => A.map σ.toEmbedding) =
      (falling b G).image fun A => A.map σ.toEmbedding := by
    ext B
    simp only [mem_falling, mem_image]
    constructor
    · rintro ⟨⟨_, ⟨A, hA, rfl⟩, h⟩, hB⟩
      obtain ⟨B', h1, rfl⟩ := subset_map_iff.1 h
      exact ⟨B', ⟨⟨A, hA, h1⟩, by rwa [card_map] at hB⟩, rfl⟩
    · rintro ⟨B', ⟨⟨A, hA, h1⟩, h2⟩, rfl⟩
      exact ⟨⟨_, ⟨A, hA, rfl⟩, map_subset_map.2 h1⟩, by rwa [card_map]⟩
  rw [score, score, this, card_image_of_injective _ hinj, card_image_of_injective _ hinj]

/-- The score of a candidate depends only on the size of the marked set. -/
lemma score_few_eq {r i b : ℕ} {B B' : Finset (Fin n)} (h : #B = #B') :
    score b (few n r i B) = score b (few n r i B') := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), B.map σ.toEmbedding = B' := by
    let e : {x // x ∈ B} ≃ {x // x ∈ B'} := B.equivOfCardEq h
    refine ⟨e.extendSubtype, eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_map, h])⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact e.extendSubtype_mem x hx
  rw [← score_map σ b (few n r i B)]
  congr 1
  ext A
  rw [mem_image, mem_few, ← hσ]
  constructor
  · rintro ⟨A', h1, rfl⟩
    rw [mem_few] at h1
    rwa [card_map, ← map_inter, card_map]
  · intro h1
    refine ⟨A.map σ.symm.toEmbedding, mem_few.2 ?_, ?_⟩
    · have h2 : (A.map σ.symm.toEmbedding).map σ.toEmbedding = A := by
        rw [map_map]; ext x; simp
      have h3 : #(A ∩ B.map σ.toEmbedding) = #(A.map σ.symm.toEmbedding ∩ B) := by
        conv_lhs => rw [← h2, ← map_inter, card_map]
      rwa [h3, ← card_map σ.symm.toEmbedding] at h1
    · rw [map_map]; ext x; simp

end perm

/-- The sets with at most `i` points in a marked `(t + 2 i)`-set meet in pairs. -/
lemma few_intersecting {t r i : ℕ} {B : Finset (Fin (2 * r + t + 1))}
    (hB : #B = t + 2 * i) (hi : i ≤ r) :
    (few (2 * r + t + 1) r i B : Set (Finset (Fin (2 * r + t + 1)))).Intersecting := by
  intro A hA A' hA' hd
  obtain ⟨h1, h2⟩ := mem_few.1 (mem_coe.1 hA)
  obtain ⟨h3, h4⟩ := mem_few.1 (mem_coe.1 hA')
  have h5 := card_sdiff_add_card_inter A B
  have h6 := card_sdiff_add_card_inter A' B
  have h7 : Disjoint (A \ B) (A' \ B) := hd.mono sdiff_subset sdiff_subset
  have h8 := card_union_of_disjoint h7
  have h9 : (A \ B) ∪ (A' \ B) ⊆ Bᶜ := by
    rw [← union_sdiff_distrib, sdiff_eq_inter_compl]; exact inter_subset_right
  have h10 := card_le_card h9
  rw [card_compl, Fintype.card_fin, hB] at h10
  omega

/-- **Theorem 3.** Fix `t ≥ 1` and `k ≥ 2`, and put `I = (t - 1) (k - 1) / 2`, rounded down. For all
large `r` and `n = 2 r + t + 1`, the largest score is the candidate score with index `I`, and the
optimal families are exactly the families of all `(r + 1)`-sets that meet a fixed `(t + 2 I)`-set in
at most `I` points. -/
theorem theorem_three (t k : ℕ) (ht : 1 ≤ t) (hk : 2 ≤ k) : ∃ R : ℕ, ∀ r ≥ R, ∀ n,
    n = 2 * r + t + 1 →
    IsGreatest (scores n r k) (c t r k ((t - 1) * (k - 1) / 2)) ∧
    ∀ G : Finset (Finset (Fin n)),
      ((G : Set (Finset (Fin n))).Sized (r + 1) ∧ (G : Set (Finset (Fin n))).Intersecting ∧
        score (r + 1 - k) G = c t r k ((t - 1) * (k - 1) / 2)) ↔
      ∃ B : Finset (Fin n), #B = t + 2 * ((t - 1) * (k - 1) / 2) ∧
        G = few n r ((t - 1) * (k - 1) / 2) B := by
  obtain ⟨R, hR⟩ := shifted_large t k ht hk
  obtain ⟨I, hI⟩ : ∃ I, I = (t - 1) * (k - 1) / 2 := ⟨_, rfl⟩
  have hti : I = 0 ∨ 2 ≤ t := by
    rcases eq_or_lt_of_le ht with h | h
    · left; rw [hI, ← h]; simp
    · right; omega
  rw [← hI] at hR ⊢
  refine ⟨R + I + k, fun r hr n hn => ?_⟩
  subst hn
  have hR' := hR r (by omega)
  have hg : g (2 * r + t + 1) r k = c t r k I := by
    obtain ⟨T, hT, hW⟩ := (isGreatest_admissible (r := r) (k := k) ht (by omega)).1
    rw [← W_full] at hW
    obtain ⟨F, h1, h2, h3, -⟩ := exists_shifted (fun _ => 0) (by simp) T hT
    have h4 : W (r + t) k 0 F = g (2 * r + t + 1) r k := by rw [← hW, W, W, h3]
    rw [← h4]
    exact (hR' F h1 h2 fun T' hT' => h4 ▸ W_le_g ht (by omega) hT').1
  have hmax : ∀ T, Adm t (range (2 * r + t + 1)) T → W (r + t) k 0 T ≤ c t r k I := fun T hT =>
    hg ▸ W_le_g ht (by omega) hT
  have huniq : ∀ G : Finset (Finset (Fin (2 * r + t + 1))),
      (G : Set (Finset (Fin (2 * r + t + 1)))).Sized (r + 1) →
      (G : Set (Finset (Fin (2 * r + t + 1)))).Intersecting →
      score (r + 1 - k) G = c t r k I → ∃ B, #B = t + 2 * I ∧ G = few (2 * r + t + 1) r I B := by
    intro G h1 h2 h3
    obtain ⟨B, hB1, hB2, hB3⟩ := unique_of_shifted (i := I) (by omega) (by omega) hti
      (Or.inr (by omega)) ht hmax (fun T hT hs hW => ⟨range (t + 2 * I), range_mono (by omega),
        card_range _, (hR' T hT hs fun T' hT' => hW ▸ hmax T' hT').2⟩) (toT G)
      (adm_toT ht h1 h2) (by rw [W_toT (by omega) h1, h3])
    exact eq_few h1 hB1 hB2 hB3
  have hG := isGreatest_g (2 * r + t + 1) r k
  rw [hg] at hG
  refine ⟨hG, fun G => ⟨fun ⟨h1, h2, h3⟩ => huniq G h1 h2 h3, ?_⟩⟩
  rintro ⟨B, hB, rfl⟩
  refine ⟨fun A hA => (mem_few.1 (mem_coe.1 hA)).1, few_intersecting hB (by omega), ?_⟩
  obtain ⟨G, h1, h2, h3⟩ := hG.1
  obtain ⟨B', hB', rfl⟩ := huniq G h1 h2 h3
  rw [score_few_eq (hB.trans hB'.symm), h3]

end DeepIntersectingShadows
