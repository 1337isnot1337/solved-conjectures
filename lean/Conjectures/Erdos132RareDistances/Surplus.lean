import Conjectures.Erdos132RareDistances.CoreCount

/-!
# Surplus from the smallest rich distance

Points incident with long edges are removed by successively peeling exposed points.  The smallest
distance which is not rare has most of its edges outside them.  This forces many edges in the cores.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- Remove all strictly exposed points. -/
def peel (S : Finset ℂ) : Finset ℂ := S.filter fun x => ¬ ∃ ν : ℂ, ∀ z ∈ S, z ≠ x →
  ν.re * (z.re - x.re) + ν.im * (z.im - x.im) < 0

theorem peel_subset (S : Finset ℂ) : peel S ⊆ S := filter_subset _ _

theorem exposed_sdiff_peel (S : Finset ℂ) : Exposed (S \ peel S) := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
  have : ∃ ν : ℂ, ∀ z ∈ S, z ≠ x → ν.re * (z.re - x.re) + ν.im * (z.im - x.im) < 0 := by
    by_contra h; exact h2 (mem_filter.2 ⟨h1, h⟩)
  obtain ⟨ν, hν⟩ := this
  exact ⟨ν, fun z hz => hν z (mem_sdiff.1 hz).1⟩

theorem exists_farther {S : Finset ℂ} {x : ℂ} (hx : x ∈ peel S) {y : ℂ} :
    ∃ x' ∈ S, dist x y < dist x' y := by
  by_contra hc
  push Not at hc
  refine (mem_filter.1 hx).2 ⟨x - y, fun z hz hzx => ?_⟩
  have h1 := (dist_le_iff _ _ _ _).1 (hc z hz)
  have h2 := ne_iff_sq_pos.1 hzx
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith

theorem layer_subset (P : Finset ℂ) (i : ℕ) : peel^[i] P ⊆ P := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (peel_subset _).trans ih

theorem layer_count (P : Finset ℂ) {y : ℂ} (hy : y ∈ P) (i : ℕ) : ∀ x ∈ peel^[i] P,
    i ≤ ((distances P).filter fun d => dist x y < d).card := by
  induction i with
  | zero => intro _ _; exact Nat.zero_le _
  | succ i ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    obtain ⟨x', hx', h⟩ := exists_farther hx (y := y)
    have h1 := ih x' hx'
    refine Nat.succ_le_of_lt (h1.trans_lt (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun he => ?_⟩)))
    · intro d hd
      obtain ⟨g1, g2⟩ := mem_filter.1 hd; exact mem_filter.2 ⟨g1, h.trans g2⟩
    · have hne : x' ≠ y := fun h0 => by rw [h0, dist_self] at h; exact absurd h (not_lt.2 dist_nonneg)
      have : dist x' y ∈ (distances P).filter fun d => dist x y < d :=
        mem_filter.2 ⟨dist_mem_distances (layer_subset P i hx') hy hne, h⟩
      rw [← he] at this
      exact lt_irrefl _ (mem_filter.1 this).2

/-- Points outside the `J`-th layer are covered by `J` exposed sets. -/
theorem card_layers (P : Finset ℂ) (p : ℂ → Prop) (Y : ℕ) (h : ∀ A ⊆ P, Exposed A → (A.filter p).card ≤ Y) (i : ℕ) :
    ((P \ peel^[i] P).filter p).card ≤ i * Y := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (P \ peel^[i + 1] P).filter p ⊆ (P \ peel^[i] P).filter p ∪ (peel^[i] P \ peel (peel^[i] P)).filter p := by
      rw [Function.iterate_succ_apply']
      intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨h3, h4⟩ := mem_sdiff.1 h1
      by_cases h5 : x ∈ peel^[i] P
      · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h5, h4⟩, h2⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h3, h5⟩, h2⟩)
    have h6 := h _ (sdiff_subset.trans (layer_subset P i)) (exposed_sdiff_peel (peel^[i] P))
    have := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add ih h6))
    rw [add_mul, one_mul]; exact this

/-- Points whose mutual distances are all shorter than a length below which every distance is rare. -/
theorem card_short {P S : Finset ℂ} {ρ : ℝ} (hρ : ∀ d ∈ distances P, d < ρ → d ∈ rare P) (hS : S ⊆ P)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y < ρ) : S.card ≤ 2 + 2 * (rare P).card ^ 2 :=
  card_le_of_distances S (rare P) fun x hx y hy hxy =>
    hρ _ (dist_mem_distances (hS hx) (hS hy) hxy) (h x hx y hy)

/-- Some point of `P` has distance `ρ` from `x`. -/
def Incident (P : Finset ℂ) (ρ : ℝ) (x : ℂ) : Prop := ∃ y ∈ P, dist x y = ρ

/-- The surplus inequality. -/
theorem exists_surplus : ∃ c : ℕ, 1 ≤ c ∧ ∀ (P : Finset ℂ) (Λ : Finset ℝ) (r D : ℝ) (M X T : ℕ),
    Long P Λ r D M → (∀ d ∈ distances P, r ≤ d → d ∈ Λ) → Λ ⊆ distances P → (rare P).card < Λ.card → 6 ≤ P.card →
    ChainBd P X → 7692 * X * Λ.card ^ 4 * P.card ≤ T ^ 2 →
    (Λ.card - (rare P).card) * (2 * P.card) ≤ c * (1 + (rare P).card ^ 2) *
      (Λ.card ^ 2 * X * (1 + (rare P).card ^ 2) + P.card + Λ.card ^ 4 * (Λ.card * M + 1) + Λ.card ^ 22 * T) := by
  obtain ⟨N, cell, hcell⟩ := exists_cells (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨c₁, hirr⟩ := exists_irregular_bound
  obtain ⟨c₂, hexc⟩ := exists_exceptional_bound
  refine ⟨2 * N * (36 + 172068 + 7168 * c₁ + 312 * c₂) + 1, by omega,
    fun P Λ r D M X T hL hmem hΛ hKJ hn hX hT => ?_⟩
  set K := (rare P).card with hK
  set J := Λ.card with hJ
  have hJ1 : 1 ≤ J := by omega
  set n := P.card with hndef
  -- points incident with long edges
  set B := P.filter fun x => ∃ y ∈ P, r ≤ dist x y with hB
  set L := peel^[J] P with hLdef
  have hBL : B.card + L.card ≤ n := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (layer_subset P J))
    · refine disjoint_left.2 fun x hx hxL => ?_
      obtain ⟨hxP, y, hy, hr⟩ := mem_filter.1 hx
      have h1 := layer_count P hy J x hxL
      have h2 : ((distances P).filter fun d => dist x y < d) ⊆ Λ.erase (dist x y) := by
        intro d hd
        obtain ⟨g1, g2⟩ := mem_filter.1 hd
        exact mem_erase.2 ⟨g2.ne', hmem d g1 (hr.trans g2.le)⟩
      have h3 := (card_le_card h2).trans_lt (card_erase_lt_of_mem (hL.mem x hxP y hy hr))
      omega
  -- the cores
  have hcores : ∀ d : ℝ, ∃ C ⊆ B, (∀ v ∈ C, 2 ≤ (nbr C d v).card) ∧
      (0 < d → (opairs B d).card + 2 * C.card ≤ (opairs C d).card + 2 * B.card) := by
    intro d
    by_cases hd : 0 < d
    · obtain ⟨C, h1, h2, h3⟩ := exists_core d hd B; exact ⟨C, h1, h2, fun _ => h3⟩
    · exact ⟨∅, empty_subset _, by simp, fun h => absurd h hd⟩
  choose C hCB hC2 hC3 using hcores
  have hC : Cores P C := ⟨fun d => (hCB d).trans (filter_subset _ _), hC2⟩
  have hopB : ∀ d ∈ Λ, (opairs P d).card ≤ (opairs (C d) d).card + 2 * B.card := by
    intro d hd
    have hd1 := (hL.le d hd).1
    have h1 := hC3 d (hL.pos.trans_le hd1)
    have h2 : (opairs P d).card ≤ (opairs B d).card := by
      refine card_le_card fun p hp => ?_
      simp only [opairs, mem_filter, mem_product] at hp ⊢
      obtain ⟨⟨g1, g2⟩, g3⟩ := hp
      exact ⟨⟨mem_filter.2 ⟨g1, p.2, g2, by rw [g3]; exact hd1⟩,
        mem_filter.2 ⟨g2, p.1, g1, by rw [dist_comm, g3]; exact hd1⟩⟩, g3⟩
    omega
  have hBn : B.card ≤ n := card_le_card (filter_subset _ _)
  have hcount := hL.core_count hC hn hJ1
  have hI := hirr P Λ r D M hL
  have hE := hexc P Λ (forced Λ) r D M X T C hL hC hJ1 (fun d hd => (hopB d hd).trans (by omega)) hX hT
  -- lower bound for the cores
  have hlow : (J - K) * (2 * L.card) ≤ ∑ p ∈ P, (P.filter (CoreAdj Λ C p)).card := by
    have h1 : (J - K) * (2 * L.card) ≤ ∑ d ∈ Λ, (opairs (C d) d).card := by
      have h2 : ∀ d ∈ Λ \ rare P, 2 * L.card ≤ (opairs (C d) d).card := by
        intro d hd
        obtain ⟨g1, g2⟩ := mem_sdiff.1 hd
        have h3 := hopB d g1
        have h4 : 2 * n < (opairs P d).card := by
          by_contra h; exact g2 (mem_rare.2 ⟨hΛ g1, not_lt.1 h⟩)
        omega
      have h5 : J - K ≤ (Λ \ rare P).card := le_card_sdiff _ _
      calc _ ≤ (Λ \ rare P).card * (2 * L.card) := Nat.mul_le_mul_right _ h5
        _ ≤ ∑ d ∈ Λ \ rare P, (opairs (C d) d).card := by rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum h2
        _ ≤ _ := sum_le_sum_of_subset sdiff_subset
    refine h1.trans ?_
    have h6 : ∀ d ∈ Λ, (opairs (C d) d).card = ∑ p ∈ P, if p ∈ C d then (nbr (C d) d p).card else 0 := by
      intro d _
      rw [card_opairs, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext x; rw [mem_filter]; exact ⟨fun h => ⟨hC.sub d h, h⟩, fun h => h.2⟩
    rw [sum_congr rfl h6, sum_comm]
    refine sum_le_sum fun p _ => ?_
    rw [← sum_filter, ← card_biUnion]
    · refine card_le_card fun q hq => ?_
      obtain ⟨d, hd, hq⟩ := mem_biUnion.1 hq
      obtain ⟨g1, g2⟩ := mem_filter.1 hd
      obtain ⟨g3, g4⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨hC.sub d g3, by unfold CoreAdj; rw [g4]; exact ⟨g1, g2, g3⟩⟩
    · intro d _ d' _ hne
      refine disjoint_left.2 fun q hq hq' => hne ?_
      rw [← (mem_filter.1 hq).2, ← (mem_filter.1 hq').2]
  -- the smallest rich distance
  have hrich : ((distances P) \ rare P).Nonempty := by
    obtain ⟨d, hd, hd'⟩ := exists_mem_notMem_of_card_lt_card hKJ
    exact ⟨d, mem_sdiff.2 ⟨hΛ hd, hd'⟩⟩
  obtain ⟨ρ, hρ, hmin⟩ := exists_min_image _ id hrich
  obtain ⟨hρ1, hρ2⟩ := mem_sdiff.1 hρ
  have hρ0 := distances_pos hρ1
  have hbelow : ∀ d ∈ distances P, d < ρ → d ∈ rare P := by
    intro d hd hlt
    by_contra h
    exact absurd (hmin d (mem_sdiff.2 ⟨hd, h⟩)) (not_le.2 hlt)
  have hρr : 2 * n < (opairs P ρ).card := by
    by_contra h; exact hρ2 (mem_rare.2 ⟨hρ1, not_lt.1 h⟩)
  have hdeg : ∀ v, (nbr P ρ v).card ≤ N * (2 + 2 * K ^ 2) := by
    intro v
    have h1 := card_le_mul_card_image_of_maps_to (s := nbr P ρ v) (t := (univ : Finset (Fin N)))
      (f := fun y => cell (dir v y)) (fun _ _ => mem_univ _) (2 + 2 * K ^ 2) fun k _ => by
        refine card_short hbelow ((filter_subset _ _).trans (filter_subset _ _)) fun x hx y hy => ?_
        obtain ⟨g1, g2⟩ := mem_filter.1 hx; obtain ⟨g3, g4⟩ := mem_filter.1 hy
        have g1 := (mem_filter.1 g1).2; have g3 := (mem_filter.1 g3).2
        have n1 : v ≠ x := dist_pos.1 (by rw [g1]; exact hρ0)
        have n2 : v ≠ y := dist_pos.1 (by rw [g3]; exact hρ0)
        have h2 := hcell _ _ (norm_eq_one_of_sq (dir_sq n1)).le (norm_eq_one_of_sq (dir_sq n2)).le (g2.trans g4.symm)
        have e : x - y = (ρ : ℂ) * (dir v x - dir v y) := by
          have e1 := sub_eq_dir n1; have e2 := sub_eq_dir n2
          rw [g1] at e1; rw [g3] at e2
          linear_combination e1 - e2
        rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, ← dist_eq_norm]
        exact mul_lt_of_lt_one_right hρ0 h2
    rw [card_univ, Fintype.card_fin] at h1
    rw [mul_comm]; exact h1
  have hinc : ∀ A ⊆ P, Exposed A → (A.filter (Incident P ρ)).card ≤ 6 * X * (3 + 2 * K ^ 2) := by
    intro A hA hAe
    obtain ⟨I, hI, hind, hc⟩ := exists_indep_of_degree (A.filter (Incident P ρ))
      (fun x y => dist x y < ρ / 10 ^ 6) (fun x y h => by rw [dist_comm]; exact h) (2 + 2 * K ^ 2) fun x hx => by
        refine card_short hbelow (fun y hy => hA (mem_filter.1 (mem_filter.1 hy).1).1) fun y hy z hz => ?_
        have h1 := (mem_filter.1 hy).2.2; have h2 := (mem_filter.1 hz).2.2
        have := dist_triangle_left y z x
        have : ρ / 10 ^ 6 + ρ / 10 ^ 6 < ρ := by linarith
        linarith
    have hIA : I ⊆ A := hI.trans (filter_subset _ _)
    have h3 := hX.exposed (hIA.trans hA) (hAe.subset hIA) hρ0 (fun x hx z hz hxz => not_lt.1 (hind x hx z hz hxz))
      fun x hx => (mem_filter.1 (hI hx)).2
    refine hc.trans ((Nat.mul_le_mul_right _ h3).trans (le_of_eq ?_)); ring
  have hY := card_layers P (Incident P ρ) _ hinc J
  set Z := (P \ peel^[J] P).filter (Incident P ρ) with hZ
  have hedge : (opairs P ρ).card ≤ (2 * Z.card + L.card) * (N * (2 + 2 * K ^ 2)) := by
    have h1 : (opairs P ρ).card ≤ ∑ x ∈ P, ((if x ∈ Z ∪ L then (nbr P ρ x).card else 0)) := by
      rw [card_opairs]
      refine sum_le_sum fun x hx => ?_
      split_ifs with h
      · exact le_rfl
      · refine le_of_eq (card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => h ?_))
        obtain ⟨g1, g2⟩ := mem_filter.1 hy
        by_cases h2 : x ∈ L
        · exact mem_union_right _ h2
        · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hx, h2⟩, y, g1, g2⟩)
    refine h1.trans ?_
    rw [← sum_filter]
    refine (sum_le_sum fun x _ => hdeg x).trans ?_
    rw [sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((card_le_card fun x hx => (mem_filter.1 hx).2).trans ((card_union_le _ _).trans ?_))
    omega
  -- final bookkeeping
  have hfor := card_forced Λ
  rw [← hJ] at hfor hcount hI hE
  set S := ∑ p ∈ P, (P.filter (CoreAdj Λ C p)).card
  have f1 : S ≤ 172068 * n + 7 * (c₁ * (16 * (J * M) + 2) * (8 * J ^ 2) ^ 2)
      + 3 * (c₂ * (13 * J ^ 19 * J) * T * (8 * J ^ 2)) := by
    refine hcount.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hI)) _)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hE.trans ?_))))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfor))
  set V := J ^ 2 * X * (1 + K ^ 2) + n + J ^ 4 * (J * M + 1) + J ^ 22 * T with hV
  have v1 : J * (J * (6 * X * (3 + 2 * K ^ 2))) ≤ 18 * V := by
    have : J * (J * (6 * X * (3 + 2 * K ^ 2))) ≤ 18 * (J ^ 2 * X * (1 + K ^ 2)) := by
      nlinarith [Nat.zero_le (J ^ 2 * X * K ^ 2)]
    omega
  have v2 : S ≤ (172068 + 7168 * c₁ + 312 * c₂) * V := by
    have a1 : 7 * (c₁ * (16 * (J * M) + 2) * (8 * J ^ 2) ^ 2) ≤ 7168 * c₁ * (J ^ 4 * (J * M + 1)) := by
      have : 7 * (c₁ * (16 * (J * M) + 2) * (8 * J ^ 2) ^ 2) + 6272 * (c₁ * J ^ 4) = 7168 * c₁ * (J ^ 4 * (J * M + 1)) := by ring
      omega
    have a2 : 3 * (c₂ * (13 * J ^ 19 * J) * T * (8 * J ^ 2)) = 312 * c₂ * (J ^ 22 * T) := by ring
    have a3 : 172068 * n ≤ 172068 * V := Nat.mul_le_mul_left _ (by omega)
    have a4 := Nat.mul_le_mul_left (7168 * c₁) (show J ^ 4 * (J * M + 1) ≤ V by omega)
    have a5 := Nat.mul_le_mul_left (312 * c₂) (show J ^ 22 * T ≤ V by omega)
    rw [add_mul, add_mul]; omega
  have w1 : (J - K) * (2 * n) ≤ (J - K) * ((2 * Z.card + L.card) * (N * (2 + 2 * K ^ 2))) :=
    Nat.mul_le_mul_left _ (hρr.le.trans hedge)
  have w2 : (J - K) * (2 * Z.card + L.card) ≤ (36 + 172068 + 7168 * c₁ + 312 * c₂) * V := by
    have b1 : (J - K) * Z.card ≤ J * (J * (6 * X * (3 + 2 * K ^ 2))) := Nat.mul_le_mul (Nat.sub_le _ _) hY
    have b2 : (J - K) * (2 * Z.card + L.card) ≤ 2 * ((J - K) * Z.card) + (J - K) * (2 * L.card) := by
      have : (J - K) * (2 * Z.card + L.card) + (J - K) * L.card = 2 * ((J - K) * Z.card) + (J - K) * (2 * L.card) := by ring
      omega
    have b3 : (36 + 172068 + 7168 * c₁ + 312 * c₂) * V = 36 * V + (172068 + 7168 * c₁ + 312 * c₂) * V := by ring
    omega
  calc _ ≤ _ := w1
    _ = ((J - K) * (2 * Z.card + L.card)) * (N * (2 + 2 * K ^ 2)) := by ring
    _ ≤ ((36 + 172068 + 7168 * c₁ + 312 * c₂) * V) * (N * (2 + 2 * K ^ 2)) := Nat.mul_le_mul_right _ w2
    _ = (2 * N * (36 + 172068 + 7168 * c₁ + 312 * c₂)) * (1 + K ^ 2) * V := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end

end Erdos132RareDistances
