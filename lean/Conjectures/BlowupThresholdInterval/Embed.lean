import Conjectures.BlowupThresholdInterval.Defs
import Conjectures.BlowupThresholdInterval.Weights
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort

/-!
# Step 3 of the upper bound: fewer than `K` disjoint objects

If `K = k + N` pairwise disjoint objects existed, `k` of them would share many points of one part,
and `H k N` could be embedded greedily.
-/

set_option linter.unusedSectionVars false

namespace BlowupThresholdInterval

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The final real inequality of the count. -/
lemma count_false {a b d β κ K : ℝ} (hd : 2 / 5 < d) (hd' : d < 1 / 2) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 1000) (hab : a + b = 1) (hle : a ≤ b) (ha : d - β ≤ a) (hκ : 0 ≤ κ) (hK : κ ≤ K)
    (hbig : 100 * K * β < d * (3 * K - 2 * κ) - K)
    (h : K * (d * (3 * d - 1) + (a - d) ^ 2 - 30 * β) ≤
      (2 * d - a) * (κ * b + K * β) + (2 * d - b) * (κ * a + K * β)) : False := by
  obtain rfl : b = 1 - a := by linarith
  have h1 : 0 ≤ (a - d + β) * (1 - 2 * a) := mul_nonneg (by linarith) (by linarith)
  have h2 : 2 * d - 2 * a * (1 - a) ≤ 2 * d ^ 2 + 2 * β := by
    nlinarith [sq_nonneg (a - d), mul_nonneg hβ.le (show 0 ≤ a by linarith)]
  have h3 := mul_le_mul_of_nonneg_left h2 hκ
  have h4 : 0 ≤ K * (a - d) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h5 : κ * β ≤ K * β := mul_le_mul_of_nonneg_right hK hβ.le
  have h6 : 0 ≤ K * β := mul_nonneg (by linarith) hβ.le
  have h7 : (4 * d - 1) * (K * β) ≤ 1 * (K * β) := mul_le_mul_of_nonneg_right (by linarith) h6
  have h8 : K * (d * (3 * d - 1)) ≤ κ * (2 * d ^ 2) + 33 * (K * β) := by nlinarith
  have h9 : d * (100 * K * β) ≤ d * (d * (3 * K - 2 * κ) - K) :=
    mul_le_mul_of_nonneg_left hbig.le (by linarith)
  have h10 : 2 / 5 * (100 * K * β) ≤ d * (100 * K * β) :=
    mul_le_mul_of_nonneg_right hd.le (by linarith)
  have h11 : K * β ≤ 0 := by nlinarith
  have h12 : K * β = 0 := le_antisymm h11 h6
  have hK0 : K = 0 := by
    rcases mul_eq_zero.1 h12 with h | h
    · exact h
    · exact absurd h hβ.ne'
  have hκ0 : κ = 0 := le_antisymm (hK0 ▸ hK) hκ
  subst hK0 hκ0
  simp at hbig

/-- Greedy choice of disjoint tuples. Each index `i ∈ I` has a set `D i` of vertices that only its
own tuple may use. -/
lemma greedy [Nonempty V] {ι α : Type*} [Fintype α] [DecidableEq ι] (I : Finset ι) (D : ι → Finset V)
    (X0 : Finset V) (P : ι → (α → V) → Prop) (hD : ∀ i, D i ⊆ X0)
    (hDd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (h : ∀ i ∈ I, ∀ X, X0 ⊆ X → #X ≤ #X0 + #I * Fintype.card α →
      ∃ e : α → V, P i e ∧ ∀ a, e a ∈ D i ∨ e a ∉ X) :
    ∃ e : ι → α → V, (∀ i ∈ I, P i (e i) ∧ ∀ a, e i a ∈ D i ∨ e i a ∉ X0) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a b, e i a ≠ e j b := by
  classical
  suffices hs : ∀ J ⊆ I, ∃ e : ι → α → V, (∀ i ∈ J, P i (e i) ∧ ∀ a, e i a ∈ D i ∨ e i a ∉ X0) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ a b, e i a ≠ e j b from hs I subset_rfl
  intro J
  induction J using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨fun _ _ => Classical.arbitrary V, by simp, by simp⟩
  | insert i J hiJ ih =>
    intro hJ
    obtain ⟨e, he1, he2⟩ := ih ((Finset.subset_insert _ _).trans hJ)
    let X := X0 ∪ (J ×ˢ (univ : Finset α)).image fun p => e p.1 p.2
    have hX : #X ≤ #X0 + #I * Fintype.card α := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card ((Finset.subset_insert _ _).trans hJ))
    obtain ⟨e', hP, he'⟩ := h i (hJ (Finset.mem_insert_self _ _)) X Finset.subset_union_left hX
    have hnew : ∀ j ∈ J, ∀ a b, e' a ≠ e j b := by
      intro j hj a b hab
      rcases he' a with h1 | h1
      · rcases (he1 j hj).2 b with h2 | h2
        · exact Finset.disjoint_left.1 (hDd i j (by rintro rfl; exact hiJ hj)) h1 (hab ▸ h2)
        · exact h2 (hab ▸ hD i h1)
      · exact h1 (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(j, b), Finset.mem_product.2 ⟨hj, Finset.mem_univ _⟩, hab.symm⟩))
    have hj' : ∀ j ∈ J, j ≠ i := by rintro j hj rfl; exact hiJ hj
    refine ⟨Function.update e i e', ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        exact ⟨hP, fun a => (he' a).imp_right fun h1 h2 => h1 (Finset.mem_union_left _ h2)⟩
      · rw [Function.update_of_ne (hj' j hj)]
        exact he1 j hj
    · intro j hj l hl hjl a b
      rcases Finset.mem_insert.1 hj with rfl | hj1 <;> rcases Finset.mem_insert.1 hl with rfl | hl1
      · exact (hjl rfl).elim
      · rw [Function.update_self, Function.update_of_ne (hj' l hl1)]
        exact hnew l hl1 a b
      · rw [Function.update_self, Function.update_of_ne (hj' j hj1)]
        exact (hnew j hj1 b a).symm
      · rw [Function.update_of_ne (hj' j hj1), Function.update_of_ne (hj' l hl1)]
        exact he2 j hj1 l hl1 hjl a b

namespace Cut

variable {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {T : Finset V} {d β n : ℝ}

lemma C_side {o : Bool → V} {s : Bool} : ∀ u ∈ C G c β n o s, c u = s := by
  intro u hu
  rw [C] at hu
  split_ifs at hu
  · exact nb_side u (Finset.mem_filter.1 hu).1
  · simp at hu
  · exact nb_side u (Finset.mem_inter.1 hu).1

/-- For one of the two parts `s`, more than `βn` vertices lie in at least `k = κ+1` of the `K` sets
`C (o i) s`. -/
lemma many_common (h : Cut G c T d β n) {κ K : ℕ} (hκ : κ ≤ K)
    (hbig : 100 * K * β < d * (3 * K - 2 * κ) - K) (o : Fin K → Bool → V)
    (ho : ∀ i, IsObj G c T (o i)) :
    ∃ s : Bool, β * n < #{u | κ + 1 ≤ #{i | u ∈ C G c β n (o i) s}} := by
  by_contra hcon
  push Not at hcon
  have hn := h.pos
  have hsum : ∀ s, ∑ i, (#(C G c β n (o i) s) : ℝ) ≤ (κ * sz c s + K * β) * n := by
    intro s
    have e1 : ∑ i, (#(C G c β n (o i) s) : ℝ) = ∑ u, (#{i | u ∈ C G c β n (o i) s} : ℝ) := by
      have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset (Fin K))) (t := (univ : Finset V)) (fun i u => u ∈ C G c β n (o i) s)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.filter_univ_mem] at e
      exact_mod_cast e
    rw [e1]
    have e2 : ∀ u, (#{i | u ∈ C G c β n (o i) s} : ℝ) ≤
        (if u ∈ ({u | c u = s} : Finset V) then (κ : ℝ) else 0) +
        (if u ∈ ({u | κ + 1 ≤ #{i | u ∈ C G c β n (o i) s}} : Finset V) then (K : ℝ) else 0) := by
      intro u
      have p1 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
      by_cases hu : κ + 1 ≤ #{i | u ∈ C G c β n (o i) s}
      · have e3 : (#{i | u ∈ C G c β n (o i) s} : ℝ) ≤ K := by
          have := Finset.card_le_univ ({i | u ∈ C G c β n (o i) s} : Finset (Fin K))
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu, ite_true]
        split_ifs <;> linarith
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu, ite_false, add_zero]
        split_ifs with hs
        · exact_mod_cast Nat.lt_succ_iff.1 (not_le.1 hu)
        · have : ({i | u ∈ C G c β n (o i) s} : Finset (Fin K)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _ hi
            exact hs (C_side u hi)
          rw [this]; simp
    refine (Finset.sum_le_sum fun u _ => e2 u).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, h.sz_mul]
    have := mul_le_mul_of_nonneg_right (hcon s) (Nat.cast_nonneg (α := ℝ) K)
    linarith
  obtain ⟨r, hr⟩ : ∃ r, sz c r ≤ sz c (!r) := by
    rcases le_total (sz c false) (sz c true) with h1 | h1
    · exact ⟨false, h1⟩
    · exact ⟨true, h1⟩
  have hw := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin K))) => h.weight hr (ho i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hw
  have q1 := h.sz_add r
  have q2 := h.sz_ge r
  have q3 := h.sz_le r
  have q4 := h.sz_le (!r)
  have d1 := h.d_gt
  have d2 := h.d_lt
  have b2 := h.β_le
  have w1 := mul_le_mul_of_nonneg_left (hsum (!r)) (show 0 ≤ 2 * d - sz c r by linarith)
  have w2 := mul_le_mul_of_nonneg_left (hsum r) (show 0 ≤ 2 * d - sz c (!r) by linarith)
  refine count_false d1 d2 h.β_pos b2 q1 hr q2 (Nat.cast_nonneg κ) (Nat.cast_le.2 hκ) hbig
    (le_of_mul_le_mul_right ?_ hn)
  linarith

/-- An object whose set contains `W` gives an edge that is joined to a positive proportion of
`W`. -/
lemma shrink (h : Cut G c T d β n) {o : Bool → V} {s : Bool} (ho : IsObj G c T o) {W : Finset V}
    (hW : W ⊆ C G c β n o s) (hWn : W.Nonempty) (X : Finset V) (hX : #X ≤ β ^ 3 / 2 * n) :
    ∃ f : Bool → V, G.Adj (f false) (f true) ∧ (∀ b, f b ∈ univ.image o ∨ f b ∉ X) ∧
      ∃ W' ⊆ W, β ^ 3 / 2 * #W ≤ #W' ∧ ∀ u ∈ W', ∀ b, G.Adj u (f b) := by
  have hn := h.pos
  have hβ := h.β_pos
  have hb3 : 0 < β ^ 3 := pow_pos hβ 3
  rcases ho with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨p, rfl⟩ : ∃ p, o = fun _ => p := ⟨o false, by ext b; cases b <;> simp [h1]⟩
    rw [C_point rfl rfl] at hW
    set Q := nb G c (!s) p \ X with hQ
    have hq : ∀ u ∈ W, β ^ 3 / 2 * n ≤ (#(Q.filter fun q => G.Adj q u) : ℝ) := by
      intro u hu
      have e1 := (Finset.mem_filter.1 (hW hu)).2
      have e2 : nb G c (!s) p ∩ nb G c (!s) u ⊆ (Q.filter fun q => G.Adj q u) ∪ X := by
        intro q hq
        rw [Finset.mem_inter] at hq
        by_cases hqX : q ∈ X
        · exact Finset.mem_union_right _ hqX
        · exact Finset.mem_union_left _ (Finset.mem_filter.2
            ⟨Finset.mem_sdiff.2 ⟨hq.1, hqX⟩, (mem_nb.1 hq.2).1.symm⟩)
      have e3 : (#(nb G c (!s) p ∩ nb G c (!s) u) : ℝ) ≤ #(Q.filter fun q => G.Adj q u) + #X := by
        exact_mod_cast (Finset.card_le_card e2).trans (Finset.card_union_le _ _)
      linarith
    have hQne : Q.Nonempty := by
      obtain ⟨u, hu⟩ := hWn
      have e1 := (mul_pos (half_pos hb3) hn).trans_le (hq u hu)
      have e2 : 0 < #(Q.filter fun q => G.Adj q u) := by exact_mod_cast e1
      exact (Finset.card_pos.1 e2).mono (Finset.filter_subset _ _)
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q) (t := W) G.Adj
    have hsum : ∑ _q ∈ Q, β ^ 3 / 2 * (#W : ℝ) ≤ ∑ q ∈ Q, (#(W.filter fun u => G.Adj q u) : ℝ) := by
      have e1 : ∑ q ∈ Q, (#(W.filter fun u => G.Adj q u) : ℝ) =
          ∑ u ∈ W, (#(Q.filter fun q => G.Adj q u) : ℝ) := by
        simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
        exact_mod_cast hdc
      rw [e1, Finset.sum_const, nsmul_eq_mul]
      have e2 := Finset.card_nsmul_le_sum _ _ _ hq
      rw [nsmul_eq_mul] at e2
      have e3 : (#Q : ℝ) ≤ n := by rw [← h.card]; exact Nat.cast_le.2 (Finset.card_le_univ _)
      have e4 := mul_le_mul_of_nonneg_right e3
        (show 0 ≤ β ^ 3 / 2 * (#W : ℝ) by positivity)
      linarith
    obtain ⟨q, hq, hqW⟩ := Finset.exists_le_of_sum_le hQne hsum
    rw [hQ, Finset.mem_sdiff, mem_nb] at hq
    refine ⟨fun b => if b then q else p, by simpa using hq.1.1, ?_, _, Finset.filter_subset _ _,
      hqW, ?_⟩
    · intro b; cases b
      · left; simp
      · right; simpa using hq.2
    · intro u hu b
      rw [Finset.mem_filter] at hu
      cases b
      · simpa using (mem_nb.1 (Finset.mem_filter.1 (hW hu.1)).1).1.symm
      · simpa using hu.2.symm
  · refine ⟨o, h1, fun b => Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)), W, subset_rfl,
      ?_, ?_⟩
    · have : β ^ 3 ≤ 1 := pow_le_one₀ hβ.le (by linarith [h.β_le])
      nlinarith [(Nat.cast_nonneg #W : (0 : ℝ) ≤ #W)]
    · intro u hu b
      have := hW hu
      rw [C, ite_eq_right h1.ne] at this
      split_ifs at this
      · simp at this
      · rw [Finset.mem_inter, mem_nb, mem_nb] at this
        cases b
        · exact this.1.1.symm
        · exact this.2.1.symm

/-- The copy of the `k` edges together with a linear number of common neighbours. -/
lemma edges (h : Cut G c T d β n) {K : ℕ} (o : Fin K → Bool → V) (ho : ∀ i, IsObj G c T (o i))
    (hdis : ∀ i j, i ≠ j → Disjoint (univ.image (o i)) (univ.image (o j))) (s : Bool)
    (S : Finset (Fin K)) (W : Finset V) (hWn : W.Nonempty)
    (hW : ∀ i ∈ S, W ⊆ C G c β n (o i) s) (X0 : Finset V) (hX0 : ∀ i, univ.image (o i) ⊆ X0)
    (hX0c : (#X0 + 2 * K : ℝ) ≤ β ^ 3 / 2 * n) :
    ∃ f : Fin K → Bool → V, ∃ W' ⊆ W, (β ^ 3 / 2) ^ #S * #W ≤ #W' ∧
      (∀ i ∈ S, G.Adj (f i false) (f i true) ∧ (∀ b, f i b ∈ univ.image (o i) ∨ f i b ∉ X0) ∧
        ∀ u ∈ W', ∀ b, G.Adj u (f i b)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ a b, f i a ≠ f j b := by
  have hb3 : 0 < β ^ 3 / 2 := half_pos (pow_pos h.β_pos 3)
  induction S using Finset.induction_on with
  | empty => exact ⟨o, W, subset_rfl, by simp, by simp, by simp⟩
  | insert i J hiJ ih =>
    obtain ⟨f, W1, hW1, hW1c, hf, hfd⟩ := ih fun j hj => hW j (Finset.mem_insert_of_mem hj)
    let X := X0 ∪ (J ×ˢ (univ : Finset Bool)).image fun p => f p.1 p.2
    have hX : (#X : ℝ) ≤ β ^ 3 / 2 * n := by
      have e1 : #X ≤ #X0 + 2 * K := by
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
        have := Finset.card_le_univ J
        rw [Fintype.card_fin] at this
        omega
      have e2 : (#X : ℝ) ≤ #X0 + 2 * K := by exact_mod_cast e1
      linarith
    have hW1n : W1.Nonempty := by
      have e1 : (0 : ℝ) < #W := by exact_mod_cast Finset.card_pos.2 hWn
      have e2 : (0 : ℝ) < #W1 := (mul_pos (pow_pos hb3 _) e1).trans_le hW1c
      exact Finset.card_pos.1 (by exact_mod_cast e2)
    obtain ⟨f', hf1, hf2, W2, hW2, hW2c, hf3⟩ := h.shrink (ho i)
      (hW1.trans (hW i (Finset.mem_insert_self _ _))) hW1n X hX
    have hnew : ∀ j ∈ J, ∀ a b, f' a ≠ f j b := by
      intro j hj a b hab
      rcases hf2 a with h1 | h1
      · rcases (hf j hj).2.1 b with h2 | h2
        · exact Finset.disjoint_left.1 (hdis i j (by rintro rfl; exact hiJ hj)) h1 (hab ▸ h2)
        · exact h2 (hab ▸ hX0 i h1)
      · exact h1 (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(j, b), Finset.mem_product.2 ⟨hj, Finset.mem_univ _⟩, hab.symm⟩))
    have hj' : ∀ j ∈ J, j ≠ i := by rintro j hj rfl; exact hiJ hj
    refine ⟨Function.update f i f', W2, hW2.trans hW1, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hiJ, pow_succ, mul_comm _ (β ^ 3 / 2), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hW1c hb3.le).trans hW2c
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        exact ⟨hf1, fun a => (hf2 a).imp_right fun h1 h2 => h1 (Finset.mem_union_left _ h2), hf3⟩
      · rw [Function.update_of_ne (hj' j hj)]
        exact ⟨(hf j hj).1, (hf j hj).2.1, fun u hu => (hf j hj).2.2 u (hW2 hu)⟩
    · intro j hj l hl hjl a b
      rcases Finset.mem_insert.1 hj with rfl | hj1 <;> rcases Finset.mem_insert.1 hl with rfl | hl1
      · exact (hjl rfl).elim
      · rw [Function.update_self, Function.update_of_ne (hj' l hl1)]
        exact hnew l hl1 a b
      · rw [Function.update_self, Function.update_of_ne (hj' j hj1)]
        exact (hnew j hj1 b a).symm
      · rw [Function.update_of_ne (hj' j hj1), Function.update_of_ne (hj' l hl1)]
        exact hfd j hj1 l hl1 hjl a b

/-- The tuple `e` is a triangle `e 0, e 1, e 2` with a path `w, e 3, e 4, e 0`. -/
def TriPath (G : SimpleGraph V) (w : V) (e : Fin 5 → V) : Prop :=
  Function.Injective e ∧ G.Adj (e 0) (e 1) ∧ G.Adj (e 0) (e 2) ∧ G.Adj (e 1) (e 2) ∧
    G.Adj w (e 3) ∧ G.Adj (e 3) (e 4) ∧ G.Adj (e 4) (e 0)

lemma exists_not_mem {Y X : Finset V} (h : (#X : ℝ) < #Y) : ∃ u ∈ Y, u ∉ X := by
  by_contra hcon
  push Not at hcon
  exact absurd (Nat.cast_le (α := ℝ).2 (Finset.card_le_card hcon)) (not_le.2 h)

/-- An object lies in a triangle with a vertex outside `T` in a prescribed part `!s`. -/
lemma triangle (h : Cut G c T d β n) {o : Bool → V} (ho : IsObj G c T o) (s : Bool)
    (X : Finset V) (hT : T ⊆ X) (hX : #X < β ^ 3 * n) :
    ∃ v x y : V, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y ∧ v ∉ T ∧ c v = !s ∧
      ∀ u ∈ ({v, x, y} : Finset V), u ∈ univ.image o ∨ u ∉ X := by
  have hn := h.pos
  have hβ := h.β_pos
  have hβ1 := h.β_le
  have d1 := h.d_gt
  have d2 := h.d_lt
  have hb31 : β ^ 3 * n ≤ β * n := mul_le_mul_of_nonneg_right
    (pow_le_of_le_one hβ.le (by linarith) (by norm_num)) hn.le
  -- it suffices to find a third vertex on one side
  have fin : ∀ a u q : V, G.Adj u q → G.Adj a u → G.Adj a q → u ∉ T → q ∉ T → c u ≠ c q →
      (a ∈ univ.image o ∨ a ∉ X) → (u ∈ univ.image o ∨ u ∉ X) → (q ∈ univ.image o ∨ q ∉ X) →
      ∃ v x y : V, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y ∧ v ∉ T ∧ c v = !s ∧
        ∀ u ∈ ({v, x, y} : Finset V), u ∈ univ.image o ∨ u ∉ X := by
    intro a u q h1 h2 h3 h4 h5 h6 h7 h8 h9
    by_cases hu : c u = !s
    · refine ⟨u, q, a, h1, h2.symm, h3.symm, h4, hu, ?_⟩
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · refine ⟨q, u, a, h1.symm, h3.symm, h2.symm, h5, ?_, ?_⟩
      · cases s <;> cases e1 : c u <;> cases e2 : c q <;> simp_all
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
  have hw := h.weight (r := if sz c true ≤ sz c false then true else false)
    (by split_ifs with h1 <;> simp <;> linarith) ho
  rcases ho with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨p, rfl⟩ : ∃ p, o = fun _ => p := ⟨o false, by ext b; cases b <;> simp [h1]⟩
    have hpo : p ∈ univ.image fun _ : Bool => p := by simp
    obtain ⟨r, hr⟩ : ∃ r, β * n ≤ #(C G c β n (fun _ => p) r) := by
      by_contra hcon
      push Not at hcon
      generalize (if sz c true ≤ sz c false then true else false) = r at hw
      have a1 := h.sz_ge r
      have a2 := h.sz_ge (!r)
      have a3 := h.sz_le r
      have a4 := h.sz_le (!r)
      have w1 := mul_le_mul_of_nonneg_left (hcon (!r)).le (show 0 ≤ 2 * d - sz c r by linarith)
      have w2 := mul_le_mul_of_nonneg_left (hcon r).le (show 0 ≤ 2 * d - sz c (!r) by linarith)
      have w3 : (2 * d - sz c r) * (β * n) ≤ 1 * (β * n) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_pos hβ hn).le
      have w4 : (2 * d - sz c (!r)) * (β * n) ≤ 1 * (β * n) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_pos hβ hn).le
      have w5 : (3 * β) * n ≤ (d * (3 * d - 1) + (sz c r - d) ^ 2 - 30 * β) * n := by
        refine mul_le_mul_of_nonneg_right ?_ hn.le
        nlinarith [sq_nonneg (sz c r - d)]
      nlinarith [mul_pos hβ hn]
    obtain ⟨u, hu, huX⟩ := exists_not_mem (hX.trans_le (hb31.trans hr))
    rw [C_point rfl rfl, Finset.mem_filter] at hu
    obtain ⟨q, hq, hqX⟩ := exists_not_mem (hX.trans_le hu.2)
    rw [Finset.mem_inter, mem_nb, mem_nb] at hq
    refine fin p u q hq.2.1 (mem_nb.1 hu.1).1 hq.1.1 (fun h => huX (hT h)) (fun h => hqX (hT h)) ?_
      (Or.inl hpo) (Or.inr huX) (Or.inr hqX)
    rw [(mem_nb.1 hu.1).2, hq.1.2]; cases r <;> simp
  · have e1 := h.common_ge (s := !c (o false)) h3 h4 (by simp) (by simp [h2])
    have e2 : β * n ≤ (2 * d - sz c (!c (o false)) - 2 * β) * n :=
      mul_le_mul_of_nonneg_right (by linarith [h.sz_le (!c (o false))]) hn.le
    obtain ⟨u, hu, huX⟩ := exists_not_mem (hX.trans_le (hb31.trans (e2.trans e1)))
    rw [Finset.mem_inter, mem_nb, mem_nb] at hu
    refine fin (o true) (o false) u hu.1.1 h1.symm hu.2.1 h3 (fun h => huX (hT h)) ?_
      (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (Or.inr huX)
    rw [hu.1.2]; simp

/-- An object, a vertex `w` outside `T` and a small forbidden set give a triangle with a path. -/
lemma triPath (h : Cut G c T d β n) {o : Bool → V} (ho : IsObj G c T o) {w : V} (hw : w ∉ T)
    (X : Finset V) (hT : T ⊆ X) (hX : #X + 4 < β ^ 3 * n) :
    ∃ e : Fin 5 → V, TriPath G w e ∧ ∀ a, e a ∈ univ.image o ∨ e a ∉ X := by
  have hn := h.pos
  have hβ := h.β_pos
  have hβ1 := h.β_le
  have d1 := h.d_gt
  have d2 := h.d_lt
  have hb31 : β ^ 3 * n ≤ β * n := mul_le_mul_of_nonneg_right
    (pow_le_of_le_one hβ.le (by linarith) (by norm_num)) hn.le
  obtain ⟨v, x, y, h1, h2, h3, hvT, hv, hall⟩ := h.triangle ho (c w) X hT (by linarith)
  have hins : ∀ (a : V) (Z : Finset V), (#(insert a Z) : ℝ) ≤ #Z + 1 := fun a Z => by
    exact_mod_cast Finset.card_insert_le a Z
  obtain ⟨p, hp, hpX⟩ := exists_not_mem (Y := nb G c (!c w) w) (X := insert v (insert x (insert y X)))
    (by
      have e1 := h.nb_other hw
      have e2 : β * n ≤ (d - β) * n := mul_le_mul_of_nonneg_right (by linarith) hn.le
      linarith [hins v (insert x (insert y X)), hins x (insert y X), hins y X])
  rw [mem_nb] at hp
  simp only [Finset.mem_insert, not_or] at hpX
  have hpT : p ∉ T := fun h => hpX.2.2.2 (hT h)
  obtain ⟨z, hz, hzX⟩ := exists_not_mem (Y := nb G c (c w) p ∩ nb G c (c w) v)
    (X := insert p (insert v (insert x (insert y X)))) (by
      have e1 := h.common_ge hpT hvT hp.2 hv
      have e2 : β * n ≤ (2 * d - sz c (c w) - 2 * β) * n :=
        mul_le_mul_of_nonneg_right (by linarith [h.sz_le (c w)]) hn.le
      linarith [hins p (insert v (insert x (insert y X))), hins v (insert x (insert y X)),
        hins x (insert y X), hins y X])
  rw [Finset.mem_inter, mem_nb, mem_nb] at hz
  simp only [Finset.mem_insert, not_or] at hzX
  refine ⟨![v, x, y, p, z], ⟨?_, h1, h2, h3, hp.1, hz.1.1, hz.2.1.symm⟩, ?_⟩
  · have n1 := h1.ne
    have n2 := h2.ne
    have n3 := h3.ne
    obtain ⟨p1, p2, p3, -⟩ := hpX
    obtain ⟨z0, z1, z2, z3, -⟩ := hzX
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  · intro a
    fin_cases a
    · exact hall v (by simp)
    · exact hall x (by simp)
    · exact hall y (by simp)
    · exact Or.inr hpX.2.2.2
    · exact Or.inr hzX.2.2.2.2

end Cut

end BlowupThresholdInterval
