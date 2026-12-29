import Conjectures.ZakGraphPacking.SquareTools

/-!
# One almost universal vertex: few edges in the other graph

`pack_sparse` treats the case in which `H` has fewer edges than vertices by a linear amount.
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

lemma degree_pair_le {v a : α} (h : a ≠ v) :
    G.degree v + G.degree a ≤ G.edgeFinset.card + 1 := by
  have h1 := sum_degree_le (G := G) {v, a}
  rw [sum_pair h.symm, sum_pair h.symm] at h1
  have r1 := dIn_lt (G := G) (T := {v, a}) (x := v) (by simp)
  have r2 := dIn_lt (G := G) (T := {v, a}) (x := a) (by simp)
  rw [card_pair h.symm] at r1 r2
  omega

lemma edges_sub_le_self (S : Finset α) : (sub G S).edgeFinset.card ≤ G.edgeFinset.card := by
  have h1 := two_mul_edges_sub (G := G) S
  have h2 : ∑ x ∈ S, dIn G S x ≤ ∑ x, G.degree x :=
    (sum_le_sum fun x _ => dIn_le_degree S x).trans (sum_le_sum_of_subset (subset_univ _))
  rw [G.sum_degrees_eq_twice_card_edges] at h2
  omega

/-- Two leaves of `H` in separate places against two almost universal vertices of `G`. -/
lemma pack_two_leaves (hc : Fintype.card α = Fintype.card β) {v v' z z' : α} {x x' y y' : β}
    (hv : v' ≠ v) (hz : z ∈ nonN G v) (hz' : z' ∈ nonN G v') (h1 : z ≠ v') (h2 : z' ≠ v)
    (h3 : z' ≠ z) (hxy : H.Adj x y) (hx : ∀ w, H.Adj x w → w = y) (hxy' : H.Adj x' y')
    (hx' : ∀ w, H.Adj x' w → w = y') (k1 : x' ≠ x) (k2 : x' ≠ y) (k3 : y' ≠ x) (k4 : y' ≠ y)
    (k5 : ¬ H.Adj y y')
    (hn : G.edgeFinset.card + H.edgeFinset.card + 6 < Fintype.card α + G.degree v + G.degree v') :
    Packs G H := by
  obtain ⟨z1, z2⟩ := mem_nonN.mp hz
  obtain ⟨z3, z4⟩ := mem_nonN.mp hz'
  have n1 : ¬ H.Adj x x' := fun h => k2 (hx _ h)
  have n2 : ¬ H.Adj x y' := fun h => k4 (hx _ h)
  have n3 : ¬ H.Adj y x' := fun h => k4 (hx' _ h.symm).symm
  have hP : IsPP G H {(v, x), (z, y), (v', x'), (z', y')} := by
    refine (((IsPP.empty.insert (x := z') (y := y') (by simp [mem_freeL]) (by simp [mem_freeR])
      (by simp)).insert (x := v') (y := x') ?_ ?_ ?_).insert (x := z) (y := y) ?_ ?_ ?_).insert
        ?_ ?_ ?_
    · simpa [mem_freeL] using z3
    · simpa [mem_freeR] using hxy'.ne'
    · simpa using fun h : G.Adj z' v' => absurd h.symm z4
    · simpa [mem_freeL] using ⟨h1.symm, h3⟩
    · simpa [mem_freeR] using ⟨k2, k4⟩
    · simp only [mem_insert, notMem_empty, or_false]
      rintro q (rfl | rfl) h
      · exact fun h' => n3 h'.symm
      · exact fun h' => k5 h'.symm
    · simpa [mem_freeL] using ⟨z1, hv, h2⟩
    · simpa [mem_freeR] using ⟨hxy.ne', k1, k3⟩
    · simp only [mem_insert, notMem_empty, or_false]
      rintro q (rfl | rfl | rfl) h
      · exact absurd h.symm z2
      · exact fun h' => n1 h'.symm
      · exact fun h' => n2 h'.symm
  set P : Finset (α × β) := {(v, x), (z, y), (v', x'), (z', y')} with hPdef
  have cP : P.card ≤ 4 := card_le_four
  have hP' : IsPP (del G {v, v'}) H P :=
    ⟨hP.fst_inj, hP.snd_inj, fun p hp q hq h => hP.no_clash p hp q hq h.1⟩
  have e1 := two_mul_edges_del (G := G) {v, v'}
  rw [sum_pair hv.symm, sum_pair hv.symm] at e1
  have r1 := dIn_lt (G := G) (T := {v, v'}) (x := v) (by simp)
  have r2 := dIn_lt (G := G) (T := {v, v'}) (x := v') (by simp)
  rw [card_pair hv.symm] at r1 r2
  obtain ⟨f, hf, hf'⟩ := first_extension hP' hc (by omega)
  have fv : f v = x := hf (v, x) (by simp [hPdef])
  have fz : f z = y := hf (z, y) (by simp [hPdef])
  have fv' : f v' = x' := hf (v', x') (by simp [hPdef])
  have fz' : f z' = y' := hf (z', y') (by simp [hPdef])
  have key : ∀ a b, (a = v ∨ a = v') → G.Adj a b → ¬ H.Adj (f a) (f b) := by
    rintro a b (rfl | rfl) hab hadj
    · rw [fv] at hadj
      have := f.injective ((hx _ hadj).trans fz.symm)
      exact z2 (this ▸ hab)
    · rw [fv'] at hadj
      have := f.injective ((hx' _ hadj).trans fz'.symm)
      exact z4 (this ▸ hab)
  refine ⟨f, fun a b hab => ?_⟩
  by_cases ha : a = v ∨ a = v'
  · exact key a b ha hab
  · by_cases hb : b = v ∨ b = v'
    · exact fun h => key b a hb hab.symm h.symm
    · exact hf' a b ⟨hab, by simpa using ha, by simpa using hb⟩

set_option maxHeartbeats 1000000 in
/-- The case in which `H` has fewer edges than vertices by a linear amount. -/
lemma pack_sparse {ε θ b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 < θ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n : ℕ) (v : α) (s : ℕ), N ≤ n → Fintype.card α = n →
      Fintype.card β = n → G.degree v + s = n → 4 ≤ s → (s : ℝ) ≤ ε / 4 * n →
      (∀ a, G.degree a + s ≤ n) → (∀ y, (H.degree y : ℝ) ≤ (1 - b) * n) →
      (∀ y, 1 ≤ H.degree y) → (H.edgeFinset.card : ℝ) ≤ (1 - θ) * n →
      (G.edgeFinset.card + H.edgeFinset.card : ℝ) ≤ (3 - ε) * n → Packs G H := by
  set γ := min (ε / 4) (min θ b) / 2 with hγ
  have γ0 : 0 < γ := by positivity
  have γ1 : 2 * γ ≤ ε / 4 := by rw [hγ]; linarith [min_le_left (ε / 4) (min θ b)]
  have γ2 : 2 * γ ≤ θ := by
    rw [hγ]; linarith [min_le_right (ε / 4) (min θ b), min_le_left θ b]
  have γ3 : 2 * γ ≤ b := by
    rw [hγ]; linarith [min_le_right (ε / 4) (min θ b), min_le_right θ b]
  obtain ⟨η, η0, N1, hN1⟩ := complete_second.{v, u} γ0 (by linarith) 2
  obtain ⟨K, hK⟩ := exists_nat_ge (8 / θ)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (((K + 1) * K + 2) / (θ / 2) + K / η + 24 / ε)
  refine ⟨N1 + N2 + 1, ?_⟩
  intro α β _ _ G H n v s hn cα cβ hv hs hsn dG dH h1 eH he
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN2' : (N2 : ℝ) ≤ n := by exact_mod_cast (by omega : N2 ≤ n)
  have t1 : (0 : ℝ) < ((K + 1) * K + 2) / (θ / 2) := by positivity
  have t2 : (0 : ℝ) ≤ K / η := by positivity
  have t3 : (0 : ℝ) < 24 / ε := by positivity
  have u1 : ((K + 1) * K + 2 : ℝ) ≤ θ / 2 * n := by
    have : ((K + 1) * K + 2) / (θ / 2) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have u2 : (K : ℝ) ≤ η * n := by
    have : K / η ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ η0] at this; linarith
  have u3 : (24 : ℝ) ≤ ε * n := by
    have : 24 / ε ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have hvr : (G.degree v : ℝ) + s = n := by exact_mod_cast hv
  set W := univ.filter fun x => H.degree x = 1 ∧ ∃ y, H.Adj x y ∧ H.degree y ≤ K with hW
  have cW : θ / 2 * n < W.card := by
    have a1 := low_leaves h1 K
    have a2 := card_high_mul_le (H := H) K
    rw [cβ] at a1
    set A := (univ.filter fun x => K < H.degree x).card
    have a3 : (n : ℝ) ≤ H.edgeFinset.card + A + W.card := by exact_mod_cast a1
    have a4 : (A * K : ℝ) ≤ 2 * H.edgeFinset.card := by exact_mod_cast a2
    have a5 : (A * 8 : ℝ) ≤ A * K * θ := by
      rw [div_le_iff₀ hθ] at hK
      have : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      nlinarith
    have a6 : (A * 8 : ℝ) ≤ 2 * n * θ := by
      refine a5.trans (mul_le_mul_of_nonneg_right ?_ hθ.le)
      nlinarith
    linarith [mul_pos hθ n0]
  have leaf : ∀ x ∈ W, ∃ y, H.Adj x y ∧ H.degree y ≤ K ∧ ∀ w, H.Adj x w → w = y := by
    intro x hx
    obtain ⟨-, a1, y, a2, a3⟩ := mem_filter.mp hx
    refine ⟨y, a2, a3, fun w hw => ?_⟩
    rw [← card_neighborFinset_eq_degree, card_eq_one] at a1
    obtain ⟨c, hc⟩ := a1
    have e1 : w ∈ H.neighborFinset x := by simpa using hw
    have e2 : y ∈ H.neighborFinset x := by simpa using a2
    rw [hc, mem_singleton] at e1 e2
    rw [e1, e2]
  obtain ⟨x, hxW⟩ : W.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < W.card := lt_trans (by positivity) cW
    exact_mod_cast this)
  obtain ⟨y, hxy, hyK, hx⟩ := leaf x hxW
  have cS := card_nonN G v
  by_cases hD : ∃ v', v' ≠ v ∧ (1 - ε / 4) * n < G.degree v'
  · -- a second almost universal vertex
    obtain ⟨v', hvv, hv'⟩ := hD
    have cS' := card_nonN G v'
    have dv' := dG v'
    obtain ⟨z, hz, hzv⟩ := exists_mem_ne (by omega : 1 < (nonN G v).card) v'
    obtain ⟨z', hz', hz2⟩ := exists_mem_notMem_of_card_lt_card
      (s := {v, z}) (t := nonN G v') (lt_of_le_of_lt card_le_two (by omega))
    simp only [mem_insert, mem_singleton, not_or] at hz2
    -- a leaf far from the first one
    set M := ((insert y (H.neighborFinset y)).filter fun w => H.degree w ≤ K).biUnion
      fun w => H.neighborFinset w with hM
    have cM : (insert y M).card < W.card := by
      have a1 : M.card ≤ (H.degree y + 1) * K := by
        refine (card_biUnion_le_card_mul _ _ K fun w hw => ?_).trans ?_
        · rw [card_neighborFinset_eq_degree]; exact (mem_filter.mp hw).2
        · refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ((card_insert_le _ _).trans ?_))
          rw [card_neighborFinset_eq_degree]
      have a2 : (insert y M).card ≤ (K + 1) * K + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (a1.trans
          (Nat.mul_le_mul_right _ (by omega))) 1)
      have a3 : ((insert y M).card : ℝ) ≤ (K + 1) * K + 1 := by exact_mod_cast a2
      have : ((insert y M).card : ℝ) < W.card := by linarith
      exact_mod_cast this
    obtain ⟨x', hx'W, hx'M⟩ := exists_mem_notMem_of_card_lt_card cM
    rw [mem_insert, not_or] at hx'M
    obtain ⟨y', hxy', hyK', hx'⟩ := leaf x' hx'W
    have far : ∀ w ∈ insert y (H.neighborFinset y), H.degree w ≤ K → ¬ H.Adj w x' :=
      fun w hw hwK h => hx'M.2 (mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hw, hwK⟩, by simpa using h⟩)
    have k4 : y' ≠ y := fun e => far y (mem_insert_self _ _) hyK (e ▸ hxy'.symm)
    have k5 : ¬ H.Adj y y' := fun h =>
      far y' (mem_insert_of_mem (by simpa using h)) hyK' hxy'.symm
    refine pack_two_leaves (by omega) hvv hz hz' hzv hz2.1 hz2.2 hxy hx hxy' hx'
      (fun e => k4 (hx _ (e ▸ hxy'))) hx'M.1 (fun e => hx'M.1 (hx _ (e ▸ hxy'.symm))) k4 k5 ?_
    have : (G.edgeFinset.card + H.edgeFinset.card + 6 : ℝ) < n + G.degree v + G.degree v' := by
      nlinarith
    rw [cα]
    exact_mod_cast this
  · -- the second extension fact
    push Not at hD
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (nonN G v).card)
    have zv := (mem_nonN.mp hz).1
    have hdx : H.degree x = 1 := (mem_filter.mp hxW).2.1
    obtain ⟨P, hP, cP, p1, p2, p3⟩ := star_map (G := G) (H := H) (v := v) (x := x) (I := {z})
      (by simpa using hz) (by rw [hdx, card_singleton]) (by simp)
    have fv : ∀ a ∈ freeL P, a ≠ v := fun a ha e => mem_freeL.mp ha _ p1 e.symm
    have d1 : ∀ {c d : ℝ}, 2 * γ ≤ c → d ≤ (1 - c) * n → d ≤ (1 - 2 * γ) * n := by
      intro c d h3 h4; nlinarith
    refine Packs.symm (hN1 β α H G n (flip P) (by omega) cβ cα hP.flip
      (by rw [card_flip]; omega) (fun w _ => d1 γ3 (dH w)) (fun a ha => ?_) ?_ ?_
      (H.neighborFinset y) (G.neighborFinset z) ?_ ?_ ?_)
    · rw [freeR_flip] at ha
      exact d1 γ1 (hD a (fv a ha))
    · exact d1 γ2 ((Nat.cast_le.mpr (edges_sub_le_self _)).trans eH)
    · rw [freeR_flip]
      have a1 := edges_sub_le (G := G) (P := P) (v := v) (fun h => fv v h rfl)
      have a2 : ((sub G (freeL P)).edgeFinset.card : ℝ) + G.degree v ≤ G.edgeFinset.card := by
        exact_mod_cast a1
      have a3 : (0 : ℝ) ≤ H.edgeFinset.card := Nat.cast_nonneg _
      have a4 : (2 * (sub G (freeL P)).edgeFinset.card : ℝ) ≤ 5 * n := by nlinarith
      exact_mod_cast a4
    · rw [card_neighborFinset_eq_degree]
      exact (Nat.cast_le.mpr hyK).trans u2
    · rw [card_neighborFinset_eq_degree]
      exact d1 γ1 (hD z zv)
    · intro p hp w hw a ha hpw hpa
      rw [mem_flip] at hp
      rw [freeL_flip] at hw
      rcases p2 _ hp with e | ⟨e1, e2⟩
      · have e2 : p.1 = x := congrArg Prod.snd e
        rw [e2] at hpw
        obtain ⟨c, hc⟩ := p3 y hxy
        exact absurd (hx w hpw).symm (mem_freeR.mp hw _ hc)
      · rw [mem_singleton] at e1
        simp only at e1 e2
        rw [hx _ e2] at hpw
        rw [e1] at hpa
        exact ⟨by simpa using hpw, by simpa using hpa⟩

end

end ZakGraphPacking
