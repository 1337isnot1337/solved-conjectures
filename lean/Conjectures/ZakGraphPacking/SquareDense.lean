import Conjectures.ZakGraphPacking.SquareSparse
import Mathlib.Analysis.Real.Sqrt

/-!
# One almost universal vertex: many edges in the other graph

`pack_dense` treats the case in which `H` has at least about as many edges as vertices.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

universe u v

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α β : Type*} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β}

set_option maxHeartbeats 2000000 in
/-- The case in which `H` has at least about as many edges as vertices. -/
lemma pack_dense {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n : ℕ) (v : α) (s : ℕ), N ≤ n → Fintype.card α = n →
      Fintype.card β = n → G.degree v + s = n → 4 ≤ s → (s : ℝ) ≤ ε / 4 * n →
      (∀ y, (H.degree y : ℝ) ≤ (1 - b) * n) →
      (∀ y, 1 ≤ H.degree y) → (1 - ε / 4) * n ≤ (H.edgeFinset.card : ℝ) →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ (3 - ε) * n →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ 2 * (n - s) + (s - 1) * √s → Packs G H := by
  obtain ⟨K₀, N1, hN1⟩ := exists_bounded.{v} (ε := ε / 2) (by positivity) hb hb1
  set K := K₀ + 1 with hK
  set γ := min (ε / 8) (b / 4) with hγ
  have γ0 : 0 < γ := by positivity
  have γ1 : 2 * γ ≤ ε / 4 := by linarith [min_le_left (ε / 8) (b / 4)]
  have γ2 : 2 * γ ≤ b / 2 := by linarith [min_le_right (ε / 8) (b / 4)]
  obtain ⟨η, η0, N2, hN2⟩ := complete_second.{u, v} γ0 (by linarith) (K + 1)
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set μ := η / K with hμ
  have μ0 : 0 < μ := by positivity
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (4 / μ + 144 * K ^ 2 + 4)
  obtain ⟨N3, hN3⟩ := exists_nat_ge ((12 * s₀ ^ 2 + 10) / (b / 3) + 8 / ε)
  refine ⟨N1 + N2 + N3 + 100 * s₀ ^ 2 + 100, ?_⟩
  intro α β _ _ G H n v s hn cα cβ hv hs hsn dH h1 eH he hsq
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN3' : (N3 : ℝ) ≤ n := by exact_mod_cast (by omega : N3 ≤ n)
  have t1 : (0 : ℝ) < (12 * s₀ ^ 2 + 10) / (b / 3) := by positivity
  have t2 : (0 : ℝ) < 8 / ε := by positivity
  have u1 : (12 * s₀ ^ 2 + 10 : ℝ) ≤ b / 3 * n := by
    have : (12 * s₀ ^ 2 + 10) / (b / 3) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have u2 : (8 : ℝ) ≤ ε * n := by
    have : 8 / ε ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have hvr : (G.degree v : ℝ) + s = n := by exact_mod_cast hv
  have s4 : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have r0 : 0 ≤ √(s : ℝ) := Real.sqrt_nonneg _
  have r1 : √(s : ℝ) * √s = s := Real.mul_self_sqrt (by linarith)
  have r2 : 2 ≤ √(s : ℝ) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt s4
  have r3 : 2 * √(s : ℝ) ≤ s := by nlinarith
  have cS := card_nonN G v
  have sS := sum_nonN G v
  have sSr : (∑ x ∈ nonN G v, (G.degree x : ℝ)) + 2 * G.degree v ≤ 2 * G.edgeFinset.card := by
    exact_mod_cast sS
  have eD : (G.edgeFinset.card : ℝ) - G.degree v ≤ (1 - ε / 2) * n := by linarith only [he, hvr, hsn, eH]
  have eGv : (G.degree v : ℝ) ≤ G.edgeFinset.card := by
    have := edges_del_single (G := G) v
    exact_mod_cast (by omega : G.degree v ≤ G.edgeFinset.card)
  -- the main placement
  have star : ∀ (x : β) (I : Finset α), H.degree x ≤ K → I ⊆ nonN G v → I.card = H.degree x →
      (∀ a ∈ I, ∀ c ∈ I, ¬ G.Adj a c) → (∀ a ∈ I, (G.degree a : ℝ) ≤ μ * n) →
      (((H.neighborFinset x).biUnion fun y => H.neighborFinset y).card : ℝ) ≤ (1 - b / 2) * n →
      Packs G H := by
    intro x I hxK hI cI hi hId hU
    obtain ⟨P, hP, cP, p1, p2, p3⟩ := star_map (G := G) (H := H) (v := v) (x := x) hI cI hi
    have fv : ∀ a ∈ freeL P, a ≠ v := fun a ha e => mem_freeL.mp ha _ p1 e.symm
    have d1 : ∀ {c d : ℝ}, 2 * γ ≤ c → d ≤ (1 - c) * n → d ≤ (1 - 2 * γ) * n := by
      intro c d h3 h4; nlinarith
    refine hN2 α β G H n P (by omega) cα cβ hP (by omega) (fun a ha => ?_)
      (fun w _ => d1 (c := b) (by linarith) (dH w)) ?_ ?_ (I.biUnion fun a => G.neighborFinset a)
      ((H.neighborFinset x).biUnion fun y => H.neighborFinset y) ?_ (d1 γ2 hU) ?_
    · have a1 := degree_pair_le (G := G) (fv a ha)
      have a2 : (G.degree v : ℝ) + G.degree a ≤ G.edgeFinset.card + 1 := by exact_mod_cast a1
      refine d1 γ1 ?_
      linarith
    · have a1 := edges_sub_le (G := G) (P := P) (v := v) (fun h => fv v h rfl)
      have a2 : ((sub G (freeL P)).edgeFinset.card : ℝ) + G.degree v ≤ G.edgeFinset.card := by
        exact_mod_cast a1
      exact d1 (c := ε / 2) (by linarith) (by linarith)
    · have a1 := edges_sub_le_self (G := H) (freeR P)
      have a2 : ((sub H (freeR P)).edgeFinset.card : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast a1
      have a4 : (2 * (sub H (freeR P)).edgeFinset.card : ℝ) ≤ 5 * n := by linarith only [he, hvr, hsn, eGv, u2, a2]
      exact_mod_cast a4
    · have a1 : ((I.biUnion fun a => G.neighborFinset a).card : ℝ) ≤ ∑ a ∈ I, (G.degree a : ℝ) := by
        exact_mod_cast card_biUnion_le.trans
          (sum_le_sum fun a _ => (card_neighborFinset_eq_degree G a).le)
      refine a1.trans ((sum_le_card_nsmul _ _ _ hId).trans ?_)
      rw [nsmul_eq_mul, cI]
      have a2 : (H.degree x : ℝ) ≤ K := by exact_mod_cast hxK
      calc (H.degree x : ℝ) * (μ * n) ≤ K * (μ * n) := by gcongr
        _ = η * n := by rw [hμ]; field_simp
    · intro p hp a ha w hw hpa hpw
      rcases p2 _ hp with rfl | ⟨e1, e2⟩
      · obtain ⟨c, hc⟩ := p3 w hpw
        exact absurd rfl (mem_freeR.mp hw _ hc)
      · exact ⟨mem_biUnion.mpr ⟨p.1, e1, by simpa using hpa⟩,
          mem_biUnion.mpr ⟨p.2, by simpa using e2, by simpa using hpw⟩⟩
  have hE : ∑ x ∈ nonN G v, G.degree x ≤ 2 * n := by
    have : (∑ x ∈ nonN G v, (G.degree x : ℝ)) ≤ 2 * n := by linarith only [sSr, eD, u2]
    exact_mod_cast this
  have low := card_low_ge cα hv (by omega) μ0 hE
  set T := (nonN G v).filter fun z => (G.degree z : ℝ) ≤ μ * n with hT
  have hTS : T ⊆ nonN G v := filter_subset _ _
  have hsm : 2 / μ = 4 / μ / 2 := by ring
  have hs0r : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
  -- the slack for bounded `s`
  have slack : s < s₀ → G.edgeFinset.card + H.edgeFinset.card + 2 * s ≤ 2 * n + s₀ ^ 2 := by
    intro hlt
    have a1 : (s : ℝ) ≤ s₀ := by exact_mod_cast hlt.le
    have a2 : (s - 1) * √(s : ℝ) ≤ s * s := mul_le_mul (by linarith) (by linarith) r0 (by linarith)
    have a3 : (s * s : ℝ) ≤ s₀ ^ 2 := by rw [pow_two]; gcongr
    have a4 : (G.edgeFinset.card + H.edgeFinset.card + 2 * s : ℝ) ≤ 2 * n + s₀ ^ 2 := by linarith
    exact_mod_cast a4
  by_cases hleaf : ∃ x, H.degree x = 1
  · obtain ⟨x, hx1⟩ := hleaf
    have hx1' := hx1
    rw [← card_neighborFinset_eq_degree] at hx1'
    obtain ⟨y, hy⟩ := card_eq_one.mp hx1'
    have hxy : H.Adj x y := by rw [← mem_neighborFinset, hy]; simp
    have hx : ∀ w, H.Adj x w → w = y := fun w hw => by
      rw [← mem_neighborFinset, hy] at hw; simpa using hw
    by_cases hlt : s < s₀
    · -- the forbidden rectangle
      have sl := slack hlt
      obtain ⟨z, hz, hmin⟩ := exists_min_image (nonN G v) (fun x => G.degree x)
        (card_pos.mp (by omega))
      have Sg : (nonN G v).card * G.degree z ≤ ∑ u ∈ nonN G v, G.degree u :=
        card_nsmul_le_sum _ _ _ hmin
      have Sg3 : 3 * G.degree z ≤ (nonN G v).card * G.degree z :=
        Nat.mul_le_mul_right _ (by omega)
      have eHy : H.degree y ≤ H.edgeFinset.card := by
        have := edges_del_single (G := H) y; omega
      have b1 : 3 * G.degree z + 2 * H.degree y ≤ 2 * n + 2 * s₀ ^ 2 := by omega
      have b2 : (3 * G.degree z + 2 * H.degree y : ℝ) ≤ 2 * n + 2 * s₀ ^ 2 := by exact_mod_cast b1
      have b3 := dH y
      have b4 : (H.degree y + G.degree z + 11 * s₀ ^ 2 + 9 : ℝ) ≤ n := by linarith only [b2, b3, u1]
      have b5 : H.degree y + G.degree z + 11 * s₀ ^ 2 + 9 ≤ n := by exact_mod_cast b4
      exact pack_leaf (v := v) (z := z) (r := n - 1 - H.degree y - G.degree z) (by omega) hxy hx hz
        (by omega) (by omega) (by omega)
    · have a1 : (s₀ : ℝ) ≤ s := by exact_mod_cast not_lt.mp hlt
      have a2 : (0 : ℝ) < T.card := by
        have : 0 < 4 / μ := by positivity
        have : (0 : ℝ) < 144 * K ^ 2 := by positivity
        linarith
      obtain ⟨z, hz⟩ := card_pos.mp (by exact_mod_cast a2 : 0 < T.card)
      refine star x {z} (by omega) (by simpa using hTS hz) (by rw [hx1, card_singleton]) (by simp)
        (by simpa using (mem_filter.mp hz).2) ?_
      rw [hy, singleton_biUnion, card_neighborFinset_eq_degree]
      have : 0 < b * n := by positivity
      linarith only [dH y, this]
  · push Not at hleaf
    have h2 : ∀ x, 2 ≤ H.degree x := fun x => by have := h1 x; have := hleaf x; omega
    have e1 : n ≤ H.edgeFinset.card := by
      have h1 := card_nsmul_le_sum univ (fun x => H.degree x) 2 fun x _ => h2 x
      rw [H.sum_degrees_eq_twice_card_edges, card_univ, smul_eq_mul, cβ] at h1
      omega
    have e2 : (n : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast e1
    have eD2 : (G.edgeFinset.card : ℝ) - G.degree v ≤ (s - 1) * √s - s := by linarith
    by_cases hlt : s < s₀
    · -- a vertex of degree two
      have sl := slack hlt
      refine pack_two (t := s₀ ^ 2) (v := v) (s := s) (by omega) ?_ h2 (by omega) (by omega)
        (by omega) ?_ (by omega)
      · calc s ≤ s₀ := hlt.le
          _ ≤ s₀ ^ 2 := Nat.le_self_pow (by norm_num) _
      · obtain ⟨w, rfl⟩ : ∃ w, s = w + 2 := ⟨s - 2, by omega⟩
        have a1 : (2 * G.edgeFinset.card + 2 * (w + 2 : ℕ) : ℝ) < 2 * n + (w + 1) * w := by
          push_cast at eD2 r3 s4 hvr r0 ⊢
          have q : (w + 2 - 1 : ℝ) * √(w + 2) ≤ (w + 2 - 1) * ((w + 2) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [r3]) (by linarith only [s4])
          linarith only [q, eD2, hvr, s4]
        have a2 : 2 * G.edgeFinset.card + 2 * (w + 2) < 2 * n + (w + 1) * w := by
          exact_mod_cast a1
        rw [cα, show w + 2 - 1 = w + 1 by omega, show w + 2 - 2 = w by omega]
        exact a2
    · have a1 : (s₀ : ℝ) ≤ s := by exact_mod_cast not_lt.mp hlt
      have a2 : (s / 2 : ℝ) ≤ T.card := by
        have : (0 : ℝ) < 144 * K ^ 2 := by positivity
        linarith
      have a3 : 12 * (K : ℝ) < √s := by
        refine Real.lt_sqrt_of_sq_lt ?_
        have : 0 < 4 / μ := by positivity
        have e : (12 * (K : ℝ)) ^ 2 = 144 * K ^ 2 := by ring
        linarith only [this, e, a1, hs₀]
      obtain ⟨x, hxK, hxU⟩ := hN1 β H n (by omega) cβ (by linarith only [he, hvr, hsn, eGv, u2]) dH
      by_cases hind : ∀ I ⊆ T, (∀ a ∈ I, ∀ c ∈ I, ¬ G.Adj a c) → I.card ≤ K
      · exfalso
        have b1 := (turan K T hind).1
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at b1
        have b2 : ∑ x ∈ T, dIn G T x ≤ ∑ x ∈ nonN G v, G.degree x :=
          (sum_le_sum fun x _ => dIn_le_degree T x).trans (sum_le_sum_of_subset hTS)
        have b3 : ((∑ x ∈ T, dIn G T x : ℕ) : ℝ) ≤ 2 * ((s - 1) * √s - s) := by
          have : ((∑ x ∈ T, dIn G T x : ℕ) : ℝ) ≤ ∑ x ∈ nonN G v, (G.degree x : ℝ) := by
            exact_mod_cast b2
          linarith
        have b4 : (T.card * T.card : ℝ) ≤ K * ((∑ x ∈ T, dIn G T x : ℕ) + T.card) := by
          exact_mod_cast b1
        have b5 : (T.card : ℝ) ≤ s := by
          exact_mod_cast (card_le_card hTS).trans (by omega)
        have b6 : ((∑ x ∈ T, dIn G T x : ℕ) : ℝ) + T.card ≤ 2 * (s * √s) := by
          linarith only [b3, b5, r0, s4]
        have b7 : (s / 2 * (s / 2) : ℝ) ≤ T.card * T.card := by gcongr
        have b8 : (s / 2 * (s / 2) : ℝ) ≤ K * (2 * (s * √s)) :=
          b7.trans (b4.trans (by gcongr))
        have b10 : √(s : ℝ) * (s * √s) = s * s := by
          calc √(s : ℝ) * (s * √s) = s * (√s * √s) := by ring
            _ = s * s := by rw [r1]
        have b11 : (0 : ℝ) < s * s := by positivity
        have b12 : 12 * K * (s * √s) < √s * (s * √s) := by
          have : (0 : ℝ) < s * √s := by positivity
          gcongr
        linarith only [b8, b12, b10, b11]
      · push Not at hind
        obtain ⟨I, i1, i2, i3⟩ := hind
        obtain ⟨J, j1, j2⟩ := exists_subset_card_eq (by omega : H.degree x ≤ I.card)
        exact star x J (by omega) ((j1.trans i1).trans hTS) j2
          (fun a ha c hc => i2 a (j1 ha) c (j1 hc))
          (fun a ha => (mem_filter.mp (i1 (j1 ha))).2) hxU

end

end ZakGraphPacking
