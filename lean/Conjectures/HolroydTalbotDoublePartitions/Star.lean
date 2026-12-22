import Conjectures.HolroydTalbotDoublePartitions.Cyclic

/-!
# Extremal families of sets below half the ground set are stars

If every cyclic order carries either no window or the maximal number of windows of an
intersecting family of `t`-sets, `2t < s`, and the family is nonempty, then it contains a full star.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

section StarLemma

variable {s : ℕ} [NeZero s] {α : Type*} [Fintype α] [DecidableEq α]

/-- A cyclic order carrying prescribed disjoint sets to prescribed disjoint sets. -/
theorem exists_order {κ : Type*} (P : κ → Finset (ZMod s)) (Q : κ → Finset α)
    (hs : Fintype.card α = s) (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (hPQ : ∀ i, (P i).card = (Q i).card) :
    ∃ σ : ZMod s ≃ α, ∀ i, (P i).map σ.toEmbedding = Q i := by
  classical
  have hcard : Fintype.card (ZMod s) = Fintype.card α := by rw [ZMod.card, hs]
  let σ₀ : ZMod s ≃ α := Fintype.equivOfCardEq hcard
  let e : ∀ i, {x // x ∈ P i} ≃ {x // x ∈ Q i} := fun i => Finset.equivOfCardEq (hPQ i)
  let f : ZMod s → α := fun x =>
    if h : ∃ i, x ∈ P i then (e h.choose ⟨x, h.choose_spec⟩ : α) else σ₀ x
  have hf : ∀ i x (hx : x ∈ P i), f x = e i ⟨x, hx⟩ := by
    intro i x hx
    have h : ∃ i, x ∈ P i := ⟨i, hx⟩
    have hi : h.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hP _ _ hne) h.choose_spec hx
    simp only [f, h, dite_true]
    have key : ∀ j (hj : x ∈ P j), j = i → (e j ⟨x, hj⟩ : α) = e i ⟨x, hx⟩ := by
      rintro j hj rfl; rfl
    exact key _ h.choose_spec hi
  let U : Finset (ZMod s) := univ.filter fun x => ∃ i, x ∈ P i
  have hinj : Set.InjOn f (U : Set (ZMod s)) := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := (mem_filter.1 (mem_coe.1 hx)).2
    obtain ⟨j, hj⟩ := (mem_filter.1 (mem_coe.1 hy)).2
    rw [hf i x hi, hf j y hj] at hxy
    have hij : i = j := by
      by_contra hne
      refine disjoint_left.1 (hQ _ _ hne) (e i ⟨x, hi⟩).2 ?_
      rw [hxy]; exact (e j ⟨y, hj⟩).2
    subst hij
    have := (e i).injective (Subtype.ext hxy)
    exact congrArg Subtype.val this
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset α))
    (by rw [hcard, card_univ]) (subset_univ (U.image f)) hinj
  let σ : ZMod s ≃ α := g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x)
  refine ⟨σ, fun i => eq_of_subset_of_card_le ?_ (by rw [card_map, hPQ])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
  have hxU : x ∈ U := mem_filter.2 ⟨mem_univ _, i, hx⟩
  change (g x : α) ∈ Q i
  rw [hg x hxU, hf i x hx]
  exact (e i ⟨x, hx⟩).2

variable {A : Finset α → Prop} (hA : ∀ T T', A T → A T' → (T ∩ T').Nonempty) {t : ℕ}
  (ht : 0 < t) (hst : 2 * t < s) (hs : Fintype.card α = s)
  (hσ : ∀ σ : ZMod s ≃ α, (starts A σ t).card = 0 ∨ (starts A σ t).card = t)

include hA ht hst hs hσ in
theorem exchange {x z : α} {B D : Finset α} (hB : B.card = t - 1) (hD : D.card = t - 1)
    (hxB : x ∉ B) (hxD : x ∉ D) (hzx : z ≠ x) (hzB : z ∉ B) (hzD : z ∉ D) (hBD : Disjoint B D)
    (h1 : A (insert x B)) (h2 : ¬ A (insert z B)) : A (insert x D) := by
  let P : Fin 4 → Finset (ZMod s) :=
    ![{0}, win (0 + 1) (t - 1), {((t : ℕ) : ZMod s)}, win (((t : ℕ) : ZMod s) + 1) (t - 1)]
  let Q : Fin 4 → Finset α := ![{z}, B, {x}, D]
  have ts : t - 1 + 1 = t := Nat.succ_pred_eq_of_pos ht
  have w0 : win (0 : ZMod s) t = insert 0 (win (0 + 1) (t - 1)) := by
    rw [← win_succ_left, ts]
  have w1 : win (0 + 1 : ZMod s) t = insert ((t : ℕ) : ZMod s) (win (0 + 1) (t - 1)) := by
    conv_lhs => rw [← ts, win_succ_right]
    congr 1
    rw [zero_add, add_comm, ← Nat.cast_succ, Nat.succ_eq_add_one, ts]
  have w2 : win ((t : ℕ) : ZMod s) t = insert ((t : ℕ) : ZMod s) (win (((t : ℕ) : ZMod s) + 1) (t - 1)) := by
    rw [← win_succ_left, ts]
  have d1 : Disjoint (win (0 : ZMod s) t) (win ((t : ℕ) : ZMod s) t) := by
    have := win_disjoint (0 : ZMod s) (t := t) (t' := t) (by omega)
    rwa [zero_add] at this
  have d2 : (0 : ZMod s) ∉ win (0 + 1 : ZMod s) (t - 1) := by
    intro h
    obtain ⟨j, hj, h'⟩ := mem_win.1 h
    have h3 : ((j + 1 : ℕ) : ZMod s) = ((0 : ℕ) : ZMod s) := by
      push_cast; rw [← h']; ring
    have := natCast_inj_of_lt (by omega) (by omega) h3
    omega
  have d3 : ((t : ℕ) : ZMod s) ∉ win ((t : ℕ) + 1 : ZMod s) (t - 1) := by
    intro h
    obtain ⟨j, hj, h'⟩ := mem_win.1 h
    have h3 : ((j + 1 : ℕ) : ZMod s) = ((0 : ℕ) : ZMod s) := by
      push_cast; linear_combination h'
    have := natCast_inj_of_lt (by omega) (by omega) h3
    omega
  rw [w0, w2, disjoint_insert_left, disjoint_insert_right] at d1
  simp only [mem_insert, not_or] at d1
  obtain ⟨⟨d4, d5⟩, d6, d7⟩ := d1
  obtain ⟨σ, hσP⟩ := exists_order P Q hs
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals simp only [P, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        disjoint_singleton_left, disjoint_singleton_right, mem_singleton]
      · exact d2
      · exact fun h => d4 h.symm
      · exact d5
      · exact d2
      · exact d6
      · exact d7
      · exact d4
      · exact d6
      · exact d3
      · exact d5
      · exact d7.symm
      · exact d3)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals simp only [Q, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        disjoint_singleton_left, disjoint_singleton_right, mem_singleton]
      · exact hzB
      · exact fun h => hzx h.symm
      · exact hzD
      · exact hzB
      · exact hxB
      · exact hBD
      · exact hzx
      · exact hxB
      · exact hxD
      · exact hzD
      · exact hBD.symm
      · exact hxD)
    (by
      intro i
      fin_cases i
      · rfl
      · exact (card_win _ (by omega)).trans hB.symm
      · rfl
      · exact (card_win _ (by omega)).trans hD.symm)
  have q0 : σ 0 = z := by
    have : ({0} : Finset (ZMod s)).map σ.toEmbedding = {z} := hσP 0
    simpa using this
  have q1 : (win (0 + 1 : ZMod s) (t - 1)).map σ.toEmbedding = B := hσP 1
  have q2 : σ t = x := by
    have : ({((t : ℕ) : ZMod s)} : Finset (ZMod s)).map σ.toEmbedding = {x} := hσP 2
    simpa using this
  have q3 : (win ((t : ℕ) + 1 : ZMod s) (t - 1)).map σ.toEmbedding = D := hσP 3
  have s1 : (0 + 1 : ZMod s) ∈ starts A σ t := by
    rw [mem_starts, w1, map_insert, q1]
    simpa [q2] using h1
  have s0 : (0 + 1 - 1 : ZMod s) ∉ starts A σ t := by
    rw [add_sub_cancel_right, mem_starts, w0, map_insert, q1]
    simpa [q0] using h2
  have hc : (starts A σ t).card = t := (hσ σ).resolve_left fun h => by
    rw [card_eq_zero] at h; rw [h] at s1; exact absurd s1 (notMem_empty _)
  have h3 := last_start hA σ hst.le ht hc s1 s0
  have h4 : (0 + 1 + ((t - 1 : ℕ) : ZMod s)) = ((t : ℕ) : ZMod s) := by
    rw [zero_add, add_comm, ← Nat.cast_succ, Nat.succ_eq_add_one, ts]
  rw [h4, mem_starts, w2, map_insert, q3] at h3
  simpa [q2] using h3

include hA ht hst hs hσ in
/-- Replace the first of two disjoint members of the star. -/
theorem swap_member {x w : α} {D₁ D₂ D₃ : Finset α} (h2 : D₂.card = t - 1)
    (h3 : D₃.card = t - 1) (x1 : x ∉ D₁) (x2 : x ∉ D₂) (x3 : x ∉ D₃) (d12 : Disjoint D₁ D₂)
    (d32 : Disjoint D₃ D₂) (hwx : w ≠ x) (w1 : w ∉ D₁) (w2 : w ∉ D₂) (w3 : w ∉ D₃)
    (a1 : A (insert x D₁)) (a2 : A (insert x D₂)) : A (insert x D₃) := by
  refine exchange hA ht hst hs hσ h2 h3 x2 x3 hwx w2 w3 d32.symm a2 fun h => ?_
  obtain ⟨y, hy⟩ := hA _ _ h a1
  rw [mem_inter, mem_insert, mem_insert] at hy
  rcases hy with ⟨rfl | hy, rfl | hy'⟩
  · exact hwx rfl
  · exact w1 hy'
  · exact x2 hy
  · exact disjoint_left.1 d12 hy' hy

include hA ht hst hs hσ in
theorem star_of_pair {x : α} : ∀ (n : ℕ) (D₁ D₂ D : Finset α), (D \ D₁).card = n →
    D₁.card = t - 1 → D₂.card = t - 1 → D.card = t - 1 → x ∉ D₁ → x ∉ D₂ → x ∉ D →
    Disjoint D₁ D₂ → A (insert x D₁) → A (insert x D₂) → A (insert x D) := by
  have spare : ∀ D₁ D₂ : Finset α, D₁.card = t - 1 → D₂.card = t - 1 → ∀ b, ∃ w, w ≠ b ∧ w ≠ x ∧
      w ∉ D₁ ∧ w ∉ D₂ := by
    intro D₁ D₂ h1 h2 b
    have : (insert b (insert x (D₁ ∪ D₂))).card < (univ : Finset α).card := by
      have e1 := card_insert_le b (insert x (D₁ ∪ D₂))
      have e2 := card_insert_le x (D₁ ∪ D₂)
      have e3 := card_union_le D₁ D₂
      rw [card_univ, hs]; omega
    obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card this
    simp only [mem_insert, mem_union, not_or] at hw
    exact ⟨w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  intro n
  induction n with
  | zero =>
    intro D₁ D₂ D hn h1 _ h3 _ _ _ _ a1 _
    have : D ⊆ D₁ := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)
    rwa [eq_of_subset_of_card_le this (by omega)]
  | succ n ih =>
    intro D₁ D₂ D hn h1 h2 h3 x1 x2 x3 d12 a1 a2
    obtain ⟨b, hb⟩ := card_pos.1 (hn ▸ Nat.succ_pos n : 0 < (D \ D₁).card)
    obtain ⟨hbD, hb1⟩ := mem_sdiff.1 hb
    have hbx : b ≠ x := fun h => x3 (h ▸ hbD)
    obtain ⟨a, ha⟩ : (D₁ \ D).Nonempty := by
      rw [← card_pos]
      have := card_sdiff_add_card_inter D D₁
      have h' := card_sdiff_add_card_inter D₁ D
      rw [inter_comm] at h'
      omega
    obtain ⟨ha1, haD⟩ := mem_sdiff.1 ha
    -- the main exchange step, once `b` is not in the second set
    have main : ∀ D₂ : Finset α, D₂.card = t - 1 → x ∉ D₂ → Disjoint D₁ D₂ → A (insert x D₂) →
        b ∉ D₂ → A (insert x D) := by
      intro D₂ h2 x2 d12 a2 hb2
      obtain ⟨w, wb, wx, w1, w2⟩ := spare D₁ D₂ h1 h2 b
      have hbe : b ∉ D₁.erase a := fun h => hb1 (mem_of_mem_erase h)
      have c3 : (insert b (D₁.erase a)).card = t - 1 := by
        have := card_pos.2 ⟨a, ha1⟩
        rw [card_insert_of_notMem hbe, card_erase_of_mem ha1]; omega
      have d32 : Disjoint (insert b (D₁.erase a)) D₂ :=
        disjoint_insert_left.2 ⟨hb2, d12.mono_left (erase_subset _ _)⟩
      have x3' : x ∉ insert b (D₁.erase a) := by
        rw [mem_insert, not_or]; exact ⟨hbx.symm, fun h => x1 (mem_of_mem_erase h)⟩
      have w3 : w ∉ insert b (D₁.erase a) := by
        rw [mem_insert, not_or]; exact ⟨wb, fun h => w1 (mem_of_mem_erase h)⟩
      have a3 := swap_member hA ht hst hs hσ h2 c3 x1 x2 x3' d12 d32 wx w1 w2 w3 a1 a2
      refine ih _ D₂ D ?_ c3 h2 h3 x3' x2 x3 d32 a3 a2
      have : D \ insert b (D₁.erase a) = (D \ D₁).erase b := by
        ext y
        simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
        constructor
        · rintro ⟨h, h', h''⟩
          exact ⟨h', h, fun hy => h'' (fun hya => haD (hya ▸ h)) hy⟩
        · rintro ⟨h, h', h''⟩
          exact ⟨h', h, fun _ hy => h'' hy⟩
      rw [this, card_erase_of_mem hb, hn]; rfl
    by_cases hb2 : b ∈ D₂
    · obtain ⟨w1, -, w1x, w11, w12⟩ := spare D₁ D₂ h1 h2 b
      obtain ⟨w, ww1, wx, w1', w2'⟩ := spare D₁ D₂ h1 h2 w1
      have hwe : w1 ∉ D₂.erase b := fun h => w12 (mem_of_mem_erase h)
      have c3 : (insert w1 (D₂.erase b)).card = t - 1 := by
        have := card_pos.2 ⟨b, hb2⟩
        rw [card_insert_of_notMem hwe, card_erase_of_mem hb2]; omega
      have d32 : Disjoint (insert w1 (D₂.erase b)) D₁ :=
        disjoint_insert_left.2 ⟨w11, d12.symm.mono_left (erase_subset _ _)⟩
      have x3' : x ∉ insert w1 (D₂.erase b) := by
        rw [mem_insert, not_or]; exact ⟨w1x.symm, fun h => x2 (mem_of_mem_erase h)⟩
      have w3 : w ∉ insert w1 (D₂.erase b) := by
        rw [mem_insert, not_or]; exact ⟨ww1, fun h => w2' (mem_of_mem_erase h)⟩
      have a3 := swap_member hA ht hst hs hσ h1 c3 x2 x1 x3' d12.symm d32 wx w2' w1' w3 a2 a1
      refine main _ c3 x3' d32.symm a3 ?_
      rw [mem_insert, not_or]
      exact ⟨fun h => w12 (h ▸ hb2), fun h => (mem_erase.1 h).1 rfl⟩
    · exact main D₂ h2 x2 d12 a2 hb2

include hA ht hst hs hσ in
/-- A nonempty intersecting family of `t`-sets with maximal cyclic traffic contains a full
star. -/
theorem exists_star {A₀ : Finset α} (h0 : A A₀) (hc0 : A₀.card = t) :
    ∃ x, ∀ T : Finset α, T.card = t → x ∈ T → A T := by
  obtain ⟨σ, hσ0⟩ := exists_order (fun _ : Unit => win (0 : ZMod s) t) (fun _ => A₀) hs
    (fun i j h => absurd rfl h) (fun i j h => absurd rfl h)
    (fun _ => (card_win _ (by omega)).trans hc0.symm)
  have h1 : (0 : ZMod s) ∈ starts A σ t := by rw [mem_starts, hσ0 ()]; exact h0
  have hc : (starts A σ t).card = t := (hσ σ).resolve_left fun h => by
    rw [card_eq_zero] at h; rw [h] at h1; exact absurd h1 (notMem_empty _)
  obtain ⟨i, hi, hi'⟩ : ∃ i ∈ starts A σ t, i - 1 ∉ starts A σ t := by
    by_contra hcon
    push Not at hcon
    have := eq_univ_of_sub_one ⟨0, h1⟩ hcon
    rw [this, card_univ, ZMod.card] at hc
    omega
  have h3 := last_start hA σ hst.le ht hc hi hi'
  have ts : t - 1 + 1 = t := Nat.succ_pred_eq_of_pos ht
  set k : ZMod s := i + ((t - 1 : ℕ) : ZMod s) with hk
  have w1 : win i t = insert k (win i (t - 1)) := by
    conv_lhs => rw [← ts, win_succ_right]
  have w2 : win k t = insert k (win (k + 1) (t - 1)) := by
    conv_lhs => rw [← ts, win_succ_left]
  have hk1 : k + 1 = i + ((t : ℕ) : ZMod s) := by
    rw [hk, add_assoc, ← Nat.cast_succ, Nat.succ_eq_add_one, ts]
  have d : Disjoint (win i t) (win (k + 1) (t - 1)) := by
    rw [hk1]; exact win_disjoint i (by omega)
  have cd : ∀ j : ZMod s, ((win j (t - 1)).map σ.toEmbedding).card = t - 1 := fun j => by
    rw [card_map, card_win _ (by omega)]
  have n1 : k ∉ win i (t - 1) := by
    intro h
    have e := card_win i (t := t) (by omega)
    rw [w1, insert_eq_of_mem h, card_win _ (by omega)] at e
    omega
  have n2 : k ∉ win (k + 1) (t - 1) := by
    intro h
    have e := card_win k (t := t) (by omega)
    rw [w2, insert_eq_of_mem h, card_win _ (by omega)] at e
    omega
  rw [mem_starts, w1, map_insert] at hi
  rw [mem_starts, w2, map_insert] at h3
  refine ⟨σ k, fun T hT hkT => ?_⟩
  have := star_of_pair hA ht hst hs hσ (x := σ k) _ ((win i (t - 1)).map σ.toEmbedding)
    ((win (k + 1) (t - 1)).map σ.toEmbedding) (T.erase (σ k)) rfl (cd _) (cd _)
    (by rw [card_erase_of_mem hkT, hT]) (by simpa using n1) (by simpa using n2)
    (notMem_erase _ _) (by
      rw [disjoint_map]; exact d.mono_left (win_mono i (by omega))) hi h3
  rwa [insert_erase hkT] at this

end StarLemma

end HolroydTalbotDoublePartitions
