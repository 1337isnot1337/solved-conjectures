import Conjectures.FoxWigdersonRemovalThresholds.GoddardLyle
import Conjectures.FoxWigdersonRemovalThresholds.Luczak

/-!
# Clique-free graphs above the threshold

Lemma 7 of the second text: every `K_r`-free graph with `n` vertices and minimum degree at least
`((2r - 5)/(2r - 3) + α) n` is homomorphic to the join of `K_{r-3}` and a triangle-free graph of
bounded order. Here `r = p + 3`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

/-- The join of the complete graph with `p` vertices and `Q`. -/
def joinClique {T : Type*} (p : ℕ) (Q : SimpleGraph T) : SimpleGraph (Fin p ⊕ T) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inr s, .inr t => Q.Adj s t
    | _, _ => True
  symm := ⟨by
    rintro (i | s) (j | t) h
    exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by
    rintro (i | s) h
    exacts [h rfl, h.ne rfl]⟩

section

variable {T : Type*} {p : ℕ} {Q : SimpleGraph T}

@[simp] theorem joinClique_inl_inl {i j : Fin p} :
    (joinClique p Q).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl

@[simp] theorem joinClique_inr_inr {s t : T} :
    (joinClique p Q).Adj (.inr s) (.inr t) ↔ Q.Adj s t := Iff.rfl

@[simp] theorem joinClique_inl_inr {i : Fin p} {t : T} : (joinClique p Q).Adj (.inl i) (.inr t) :=
  trivial

@[simp] theorem joinClique_inr_inl {i : Fin p} {t : T} : (joinClique p Q).Adj (.inr t) (.inl i) :=
  trivial

end

/-- A vertex partition as in the theorem of Goddard and Lyle gives a homomorphism to a join. -/
theorem exists_hom_joinClique {V T : Type*} {p : ℕ} {G : SimpleGraph V} {Q : SimpleGraph T}
    {f : V → Option (Fin p)} (hf : ∀ x y i, f x = some i → f y = some i → ¬ G.Adj x y)
    (φ : G.induce {v | f v = none} →g Q) : Nonempty (G →g joinClique p Q) := by
  classical
  have key : ∀ x, ∃ t : Fin p ⊕ T, (∃ i, f x = some i ∧ t = .inl i) ∨
      ∃ h : f x = none, t = .inr (φ ⟨x, h⟩) := fun x => by
    by_cases h : f x = none
    · exact ⟨.inr (φ ⟨x, h⟩), .inr ⟨h, rfl⟩⟩
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
      exact ⟨.inl i, .inl ⟨i, hi, rfl⟩⟩
  choose g hg using key
  refine ⟨⟨g, fun {x y} hxy => ?_⟩⟩
  rcases hg x with ⟨i, h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hg y with ⟨j, h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h2, h4]
  · rw [joinClique_inl_inl]
    rintro rfl
    exact hf x y i h1 h3 hxy
  · exact joinClique_inl_inr
  · exact joinClique_inr_inl
  · rw [joinClique_inr_inr]
    exact φ.map_adj hxy

open GoddardLyle in
/-- **Theorem B** (Goddard and Lyle), with `r = p + 3`: a `K_r`-free graph with `n` vertices and
minimum degree greater than `(2 r - 5) n / (2 r - 3)` is homomorphic to the join of `K_{r-3}` and a
triangle-free graph. -/
theorem goddard_lyle.{u} {V : Type u} [Fintype V] {p : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree (p + 3)) (hd : (2 * p + 1) * Fintype.card V < (2 * p + 3) * G.minDegree) :
    ∃ (T : Type u) (Q : SimpleGraph T), Q.CliqueFree 3 ∧ Nonempty (G →g joinClique p Q) := by
  obtain ⟨f, h1, h2⟩ := exists_partition hG hd
  exact ⟨_, _, h2, exists_hom_joinClique h1 (Hom.id : G.induce {v | f v = none} →g _)⟩

open GoddardLyle in
/-- **Lemma 7.** -/
theorem lemma_7 (p : ℕ) {α : ℝ} (hα : 0 < α) : ∃ M : ℕ, ∀ (V : Type) [Fintype V]
    (L : SimpleGraph V) [DecidableRel L.Adj], L.CliqueFree (p + 3) →
      ((2 * p + 1) / (2 * p + 3) + α) * Fintype.card V ≤ L.minDegree →
        ∃ (T : Type) (_ : Fintype T) (Q : SimpleGraph T), Fintype.card T ≤ M ∧ Q.CliqueFree 3 ∧
          Nonempty (L →g joinClique p Q) := by
  classical
  obtain ⟨M, hM⟩ := Luczak.exists_target hα
  refine ⟨M, fun V _ L _ hL hd => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨Empty, inferInstance, ⊥, by simp, fun s hs => by
      obtain ⟨x, -⟩ := card_pos.1 (by rw [hs.card_eq]; norm_num : 0 < s.card)
      exact x.elim, ⟨⟨hV.elim, fun {u} => hV.elim u⟩⟩⟩
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hN : (0 : ℝ) < 2 * p + 3 := by positivity
  have hdN : (2 * p + 1) * n + (2 * p + 3) * α * n ≤ (2 * p + 3) * L.minDegree := by
    have := mul_le_mul_of_nonneg_left hd hN.le
    refine le_trans (le_of_eq ?_) this
    field_simp
  obtain ⟨f, h1, h2⟩ := exists_partition hL (by
    have h3 : (2 * p + 1) * n < (2 * p + 3) * L.minDegree := by
      have : 0 < (2 * p + 3) * α * n := by positivity
      linarith
    rw [hndef] at h3
    exact_mod_cast h3)
  -- the non-neighbours
  have hmiss : ∀ x, (2 * p + 3) * ∑ z, (miss L x z : ℝ) ≤ 2 * n - (2 * p + 3) * α * n := fun x => by
    have h3 : (∑ z, (miss L x z : ℝ)) + L.degree x = n := by
      rw [hndef]
      exact_mod_cast sum_miss_add_degree (G := L) x
    have h4 : (L.minDegree : ℝ) ≤ L.degree x := by exact_mod_cast L.minDegree_le_degree x
    nlinarith
  have hsub : ∀ (S : Finset V) (x : V), (∀ z ∈ S, ¬ L.Adj x z) →
      (S.card : ℝ) ≤ ∑ z, (miss L x z : ℝ) := fun S x h => by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine (sum_le_sum fun z hz => ?_).trans
      (sum_le_univ_sum_of_nonneg fun z => Nat.cast_nonneg _)
    rw [miss_eq_one.2 (h z hz)]
  have hb : 0 ≤ 2 * n - (2 * p + 3) * α * n :=
    le_trans (mul_nonneg hN.le (sum_nonneg fun _ _ => Nat.cast_nonneg _))
      (hmiss (Classical.arbitrary V))
  have hclass : ∀ i, (2 * p + 3) * ((univ.filter fun v => f v = some i).card : ℝ) ≤
      2 * n - (2 * p + 3) * α * n := fun i => by
    rcases (univ.filter fun v => f v = some i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, card_empty, Nat.cast_zero, mul_zero]
      exact hb
    · refine le_trans (mul_le_mul_of_nonneg_left (hsub _ x fun z hz => ?_) hN.le) (hmiss x)
      exact h1 x z i (mem_filter.1 hx).2 (mem_filter.1 hz).2
  have hcard : Fintype.card {v | f v = none} = (univ.filter fun v => f v = none).card :=
    Fintype.card_subtype _
  have hT : 3 * n ≤ (2 * p + 3) * Fintype.card {v | f v = none} := by
    have h3 : Fintype.card V = (univ.filter fun v => f v = none).card +
        ∑ i, (univ.filter fun v => f v = some i).card := by
      rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _,
        Fintype.sum_option]
    have h4 : n = Fintype.card {v | f v = none} +
        ∑ i, ((univ.filter fun v => f v = some i).card : ℝ) := by
      rw [hcard, hndef]
      exact_mod_cast h3
    have h5 := sum_le_card_nsmul univ _ _ fun i _ => hclass i
    rw [← mul_sum, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    have h6 : 0 ≤ (p : ℝ) * ((2 * p + 3) * α * n) := by positivity
    nlinarith
  obtain ⟨T, i, Q, h3, h4, ⟨φ⟩⟩ := hM _ (L.induce {v | f v = none}) h2 (by
    rcases isEmpty_or_nonempty {v | f v = none} with h | h
    · rw [Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    obtain ⟨v, hv⟩ := (L.induce {v | f v = none}).exists_minimal_degree_vertex
    rw [hv]
    have h5 : (Fintype.card {v | f v = none} : ℝ) ≤ (L.induce {v | f v = none}).degree v +
        ∑ z, (miss L v z : ℝ) := by
      have h6 := hsub ((univ.filter fun w : {v | f v = none} => ¬ L.Adj v w).map
        (Function.Embedding.subtype _)) v (by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
          exact (mem_filter.1 hw).2)
      rw [card_map] at h6
      have h7 := card_filter_add_card_filter_not (s := (univ : Finset {v | f v = none}))
        fun w => L.Adj v w
      have h8 : (univ.filter fun w : {v | f v = none} => L.Adj v w).card =
          (L.induce {v | f v = none}).degree v := by
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
        rfl
      rw [h8, card_univ] at h7
      have h9 : ((L.induce {v | f v = none}).degree v : ℝ) +
          ((univ.filter fun w : {v | f v = none} => ¬ L.Adj v w).card : ℝ) =
            Fintype.card {v | f v = none} := by exact_mod_cast h7
      linarith
    have h6 := hmiss v
    have h7 : (Fintype.card {v | f v = none} : ℝ) ≤ n :=
      Nat.cast_le.2 (Fintype.card_subtype_le _)
    generalize (Fintype.card {v | f v = none} : ℝ) = t at *
    have h8 : (2 * p + 3) * α * t ≤ (2 * p + 3) * α * n := by gcongr
    refine le_of_mul_le_mul_left ?_ hN
    nlinarith)
  exact ⟨T, i, Q, h3, h4, exists_hom_joinClique h1 φ⟩

end FoxWigdersonRemovalThresholds
