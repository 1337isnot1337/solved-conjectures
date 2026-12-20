import Conjectures.Erdos866PairwiseSums.Extension
import Conjectures.Erdos866PairwiseSums.Partition

/-!
# Section 3: the quartet from one parity class and the triples from the other

* `exists_quartet` : three pairs with a common sum in one interval give four summands of one
  parity whose six pairwise sums are twice the six entries.
* `tri_subset` : for a quartet `Q`, every ordered triple of distinct elements `u,v,w` of the
  other parity class in an interval `K` produces `u+v-w, u+w-v, v+w-u ∈ K*`, and some cross
  sum with `Q` is a missing odd number.
* `cnt_bound` : the count of `(u,v,w) ∈ S³` with `u+v-w ∈ X` is
  `≪ |S| √(|S||X|) |S|^{1-2^{-6}}`, from (1) with `j = 6`.
-/

namespace Erdos866PairwiseSums

open Finset

lemma card_pairs_lt (R : Finset ℤ) :
    2 * ((R ×ˢ R).filter (fun q => q.1 < q.2)).card = R.card * R.card - R.card := by
  have hoff : R.offDiag = (R ×ˢ R).filter (fun q => q.1 < q.2) ∪
      (R ×ˢ R).filter (fun q => q.2 < q.1) := by
    ext ⟨x, y⟩
    simp only [mem_offDiag, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      rcases lt_or_gt_of_ne hxy with h | h
      · exact Or.inl ⟨⟨hx, hy⟩, h⟩
      · exact Or.inr ⟨⟨hx, hy⟩, h⟩
    · rintro (⟨⟨hx, hy⟩, h⟩ | ⟨⟨hx, hy⟩, h⟩)
      · exact ⟨hx, hy, h.ne⟩
      · exact ⟨hx, hy, h.ne'⟩
  have hdisj : Disjoint ((R ×ˢ R).filter (fun q => q.1 < q.2))
      ((R ×ˢ R).filter (fun q => q.2 < q.1)) := by
    rw [disjoint_left]
    intro q h1 h2
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2
    omega
  have hswap : ((R ×ˢ R).filter (fun q => q.2 < q.1)).card =
      ((R ×ˢ R).filter (fun q => q.1 < q.2)).card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro q hq
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro q hq
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro q _; simp
    · intro q _; simp
  rw [← offDiag_card, hoff, card_union_of_disjoint hdisj, hswap]
  ring

lemma mem_of_eq' {A : Finset ℤ} {z w : ℤ} (h : z = w) (hw : w ∈ A) : z ∈ A := h ▸ hw

/-- **A quartet from one class.** -/
lemma exists_quartet {N : ℕ} {A : Finset ℤ} {a p q : ℤ} (R : Finset ℤ)
    (hR : ∀ x ∈ R, x ∈ Eset N A ∧ x % 2 = a ∧ p ≤ x ∧ x ≤ q)
    (hpq : p ≤ q) (hJ1 : 1 ≤ 2 * p - q) (hJ2 : 2 * q - p ≤ N)
    (hbig : 4 * (2 * (q - p) + 1) < (R.card : ℤ) * (R.card - 1)) :
    ∃ Q : Finset ℤ, Q.card = 4 ∧ (∀ b ∈ Q, 1 ≤ b ∧ b ≤ N ∧ b % 2 = a) ∧
      ∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → b + b' ∈ A := by
  classical
  set Pairs := (R ×ˢ R).filter (fun t => t.1 < t.2) with hPairs
  have hP2 := card_pairs_lt R
  rw [← hPairs] at hP2
  have hmaps : ∀ t ∈ Pairs, t.1 + t.2 ∈ Icc (2 * p) (2 * q) := by
    intro t ht
    rw [hPairs, mem_filter, mem_product] at ht
    have h1 := hR _ ht.1.1; have h2 := hR _ ht.1.2
    rw [mem_Icc]; omega
  have hIcc : ((Icc (2 * p) (2 * q)).card : ℤ) = 2 * (q - p) + 1 := by
    rw [Int.card_Icc]; omega
  have hlt : (Icc (2 * p) (2 * q)).card * 2 < Pairs.card := by
    have hr : R.card ≤ R.card * R.card := Nat.le_mul_self _
    have h3 : (2 * Pairs.card : ℤ) = (R.card : ℤ) * R.card - R.card := by
      have : ((2 * Pairs.card : ℕ) : ℤ) = ((R.card * R.card - R.card : ℕ) : ℤ) := by
        rw [hP2]
      push_cast [Nat.cast_sub hr] at this
      linarith
    have : ((Icc (2 * p) (2 * q)).card : ℤ) * 2 < Pairs.card := by
      rw [hIcc]; nlinarith
    exact_mod_cast this
  obtain ⟨P0, -, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  obtain ⟨t1, t2, t3, h1, h2, h3, h12, h13, h23⟩ := two_lt_card_iff.1 hfib
  simp only [mem_filter, hPairs, mem_product] at h1 h2 h3
  obtain ⟨⟨⟨hx1, hy1⟩, hl1⟩, hs1⟩ := h1
  obtain ⟨⟨⟨hx2, hy2⟩, hl2⟩, hs2⟩ := h2
  obtain ⟨⟨⟨hx3, hy3⟩, hl3⟩, hs3⟩ := h3
  obtain ⟨x1, y1⟩ := t1
  obtain ⟨x2, y2⟩ := t2
  obtain ⟨x3, y3⟩ := t3
  simp only at hx1 hy1 hl1 hs1 hx2 hy2 hl2 hs2 hx3 hy3 hl3 hs3
  have hne12 : x1 ≠ x2 := by
    intro h; apply h12; rw [Prod.mk.injEq]; omega
  have hne13 : x1 ≠ x3 := by
    intro h; apply h13; rw [Prod.mk.injEq]; omega
  have hne23 : x2 ≠ x3 := by
    intro h; apply h23; rw [Prod.mk.injEq]; omega
  have rx1 := hR _ hx1; have ry1 := hR _ hy1
  have rx2 := hR _ hx2; have ry2 := hR _ hy2
  have rx3 := hR _ hx3; have ry3 := hR _ hy3
  have A1 := (mem_Eset.1 rx1.1).2.2; have A2 := (mem_Eset.1 rx2.1).2.2
  have A3 := (mem_Eset.1 rx3.1).2.2; have B1 := (mem_Eset.1 ry1.1).2.2
  have B2 := (mem_Eset.1 ry2.1).2.2; have B3 := (mem_Eset.1 ry3.1).2.2
  set b1 := x1 + x2 + x3 - P0 with hb1
  refine ⟨{b1, 2 * x1 - b1, 2 * x2 - b1, 2 * x3 - b1}, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · omega
    · simp only [mem_insert, mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
  · intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> omega
  · intro b hb b' hb' hbb
    simp only [mem_insert, mem_singleton] at hb hb'
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hbb
      | (apply mem_of_eq' _ A1; linarith)
      | (apply mem_of_eq' _ A2; linarith)
      | (apply mem_of_eq' _ A3; linarith)
      | (apply mem_of_eq' _ B1; linarith)
      | (apply mem_of_eq' _ B2; linarith)
      | (apply mem_of_eq' _ B3; linarith)

/-- Triples `(u,v,w) ∈ S³` with `u + v - w ∈ X`. -/
def B1 (S X : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (S ×ˢ S ×ˢ S).filter (fun t => t.1 + t.2.1 - t.2.2 ∈ X)

def B2 (S X : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (S ×ˢ S ×ˢ S).filter (fun t => t.1 + t.2.2 - t.2.1 ∈ X)

def B3 (S X : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (S ×ˢ S ×ˢ S).filter (fun t => t.2.1 + t.2.2 - t.1 ∈ X)

/-- Ordered triples of distinct elements. -/
def tri (S : Finset ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (S ×ˢ S ×ˢ S).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

lemma card_B2_le (S X : Finset ℤ) : (B2 S X).card ≤ (B1 S X).card := by
  apply card_le_card_of_injOn (fun t => (t.1, t.2.2, t.2.1))
  · intro t ht
    simp only [B1, B2, coe_filter, Set.mem_ofPred_eq, mem_product] at ht ⊢
    exact ⟨⟨ht.1.1, ht.1.2.2, ht.1.2.1⟩, ht.2⟩
  · intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp [h.1, h.2.1, h.2.2]

lemma card_B3_le (S X : Finset ℤ) : (B3 S X).card ≤ (B1 S X).card := by
  apply card_le_card_of_injOn (fun t => (t.2.1, t.2.2, t.1))
  · intro t ht
    simp only [B1, B3, coe_filter, Set.mem_ofPred_eq, mem_product] at ht ⊢
    exact ⟨⟨ht.1.2.1, ht.1.2.2, ht.1.1⟩, ht.2⟩
  · intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp [h.1, h.2.1, h.2.2]

lemma card_tri_ge (S : Finset ℤ) :
    (S.card : ℝ) ^ 3 - 3 * (S.card : ℝ) ^ 2 ≤ (tri S).card := by
  classical
  set D1 := (S ×ˢ S ×ˢ S).filter (fun t => t.1 = t.2.1)
  set D2 := (S ×ˢ S ×ˢ S).filter (fun t => t.1 = t.2.2)
  set D3 := (S ×ˢ S ×ˢ S).filter (fun t => t.2.1 = t.2.2)
  have hsub : S ×ˢ S ×ˢ S ⊆ tri S ∪ (D1 ∪ (D2 ∪ D3)) := by
    intro t ht
    simp only [tri, D1, D2, D3, mem_union, mem_filter]
    by_cases h1 : t.1 = t.2.1
    · exact Or.inr (Or.inl ⟨ht, h1⟩)
    by_cases h2 : t.1 = t.2.2
    · exact Or.inr (Or.inr (Or.inl ⟨ht, h2⟩))
    by_cases h3 : t.2.1 = t.2.2
    · exact Or.inr (Or.inr (Or.inr ⟨ht, h3⟩))
    exact Or.inl ⟨ht, h1, h2, h3⟩
  have hD : ∀ (D : Finset (ℤ × ℤ × ℤ)) (g : ℤ × ℤ × ℤ → ℤ × ℤ),
      (∀ t ∈ D, g t ∈ S ×ˢ S) → Set.InjOn g D → D.card ≤ S.card * S.card := by
    intro D g hg hinj
    rw [← card_product]
    exact card_le_card_of_injOn g hg hinj
  have hD1 : D1.card ≤ S.card * S.card := by
    apply hD D1 (fun t => (t.1, t.2.2))
    · intro t ht
      simp only [D1, mem_filter, mem_product] at ht ⊢
      exact ⟨ht.1.1, ht.1.2.2⟩
    · intro t ht t' ht' h
      simp only [D1, coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at ht ht' h
      ext
      · exact h.1
      · rw [← ht.2, ← ht'.2]; exact h.1
      · exact h.2
  have hD2 : D2.card ≤ S.card * S.card := by
    apply hD D2 (fun t => (t.1, t.2.1))
    · intro t ht
      simp only [D2, mem_filter, mem_product] at ht ⊢
      exact ⟨ht.1.1, ht.1.2.1⟩
    · intro t ht t' ht' h
      simp only [D2, coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at ht ht' h
      ext
      · exact h.1
      · exact h.2
      · rw [← ht.2, ← ht'.2]; exact h.1
  have hD3 : D3.card ≤ S.card * S.card := by
    apply hD D3 (fun t => (t.1, t.2.1))
    · intro t ht
      simp only [D3, mem_filter, mem_product] at ht ⊢
      exact ⟨ht.1.1, ht.1.2.1⟩
    · intro t ht t' ht' h
      simp only [D3, coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at ht ht' h
      ext
      · exact h.1
      · exact h.2
      · rw [← ht.2, ← ht'.2]; exact h.2
  have h1 := card_le_card hsub
  have h2a := card_union_le (tri S) (D1 ∪ (D2 ∪ D3))
  have h2b := card_union_le D1 (D2 ∪ D3)
  have h2c := card_union_le D2 D3
  rw [card_product, card_product] at h1
  have : S.card * (S.card * S.card) ≤ (tri S).card + 3 * (S.card * S.card) := by omega
  have h3 : (S.card : ℝ) * (S.card * S.card) ≤ (tri S).card + 3 * (S.card * S.card) := by
    exact_mod_cast this
  nlinarith

/-- The set `X_b(K) = (M ∩ (b + K*)) - b`. -/
def Xb (N : ℕ) (A : Finset ℤ) (K : ℤ × ℤ) (b : ℤ) : Finset ℤ :=
  ((Mset N A).filter (fun z => InStar K (z - b))).image (fun z => z - b)

/-- **Triples from the other class.**  Every ordered triple of distinct elements produces a
cross sum with the quartet in the missing set `M`. -/
lemma tri_subset {pos : Bool} {N : ℕ} {A Q : Finset ℤ} {a : ℤ} (K : ℤ × ℤ)
    (hav : Avoids pos 7 A) (hK1 : 1 ≤ 2 * K.1 - K.2) (hK2 : 2 * K.2 - K.1 ≤ N)
    (hQc : Q.card = 4) (hQ : ∀ b ∈ Q, 1 ≤ b ∧ b ≤ N ∧ b % 2 = a)
    (hQA : ∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → b + b' ∈ A)
    (S : Finset ℤ) (hS : ∀ x ∈ S, x ∈ Eset N A ∧ x % 2 ≠ a ∧ K.1 ≤ x ∧ x ≤ K.2) :
    tri S ⊆ Q.biUnion (fun b => B1 S (Xb N A K b) ∪ B2 S (Xb N A K b) ∪ B3 S (Xb N A K b)) := by
  classical
  intro t ht
  obtain ⟨u, v, w⟩ := t
  simp only [tri, mem_filter, mem_product] at ht
  obtain ⟨⟨hu, hv, hw⟩, huv, huw, hvw⟩ := ht
  by_contra hnot
  simp only [mem_biUnion, mem_union, not_exists, not_and, not_or] at hnot
  have su := hS u hu; have sv := hS v hv; have sw := hS w hw
  have Au := (mem_Eset.1 su.1).2.2; have Av := (mem_Eset.1 sv.1).2.2
  have Aw := (mem_Eset.1 sw.1).2.2
  have ha : a = 0 ∨ a = 1 := by
    obtain ⟨b, hb⟩ : Q.Nonempty := card_pos.1 (by omega)
    have := (hQ b hb).2.2; omega
  set T : Finset ℤ := {u + v - w, u + w - v, v + w - u} with hT
  have hTmem : ∀ x ∈ T, InStar K x ∧ x % 2 ≠ a := by
    intro x hx
    simp only [hT, mem_insert, mem_singleton] at hx
    unfold InStar
    rcases hx with rfl | rfl | rfl <;> omega
  -- cross sums are in `A`
  have hcross : ∀ b ∈ Q, ∀ x ∈ T, b + x ∈ A := by
    intro b hb x hx
    by_contra hc
    have hbq := hQ b hb
    have hx' := hTmem x hx
    have hz : b + x ∈ Mset N A := by
      unfold InStar at hx'
      rw [mem_Mset]; refine ⟨by omega, by omega, by omega, hc⟩
    have hxX : x ∈ Xb N A K b := by
      unfold Xb
      rw [mem_image]
      refine ⟨b + x, mem_filter.2 ⟨hz, ?_⟩, by ring⟩
      rw [show b + x - b = x by ring]; exact hx'.1
    obtain ⟨⟨n1, n2⟩, n3⟩ := hnot b hb
    simp only [hT, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact n1 (mem_filter.2 ⟨by simp [hu, hv, hw], hxX⟩)
    · exact n2 (mem_filter.2 ⟨by simp [hu, hv, hw], hxX⟩)
    · exact n3 (mem_filter.2 ⟨by simp [hu, hv, hw], hxX⟩)
  have hTT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x + y ∈ A := by
    intro x hx y hy hxy
    simp only [hT, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | (apply mem_of_eq' _ Au; ring1)
      | (apply mem_of_eq' _ Av; ring1)
      | (apply mem_of_eq' _ Aw; ring1)
  have hdisj : Disjoint Q T := by
    rw [disjoint_left]
    intro x hxQ hxT
    exact (hTmem x hxT).2 (hQ x hxQ).2.2
  have hTc : T.card = 3 := by
    rw [hT, card_insert_of_notMem, card_pair]
    · omega
    · simp only [mem_insert, mem_singleton]; omega
  apply hav (Q ∪ T)
  refine ⟨?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, hQc, hTc]
  · intro x hx _
    rcases mem_union.1 hx with h | h
    · have := hQ x h; omega
    · have := hTmem x h; unfold InStar at this; omega
  · intro x hx y hy hxy
    rcases mem_union.1 hx with h1 | h1 <;> rcases mem_union.1 hy with h2 | h2
    · exact hQA x h1 y h2 hxy
    · exact hcross x h1 y h2
    · rw [add_comm]; exact hcross y h2 x h1
    · exact hTT x h1 y h2 hxy

/-- Bound on `#{(u,v,w) ∈ S³ : u+v-w ∈ X}` from the incidence bound with `j = 6`. -/
lemma cnt_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ S X : Finset ℤ, CubeFree S ∅ 6 →
    ((B1 S X).card : ℝ) ≤
      C * S.card * √((S.card : ℝ) * X.card) * (S.card : ℝ) ^ (1 - (1 / 2 : ℝ) ^ 6) := by
  classical
  obtain ⟨C, hC, hb⟩ := incidence_bound 6 0
  refine ⟨C, hC, ?_⟩
  intro S X hcf
  set β : ℝ := 1 - (1 / 2 : ℝ) ^ 6
  have hβ : 0 ≤ β := by norm_num [β]
  have hfib := card_eq_sum_card_fiberwise (f := fun t : ℤ × ℤ × ℤ => t.2.2) (s := B1 S X)
    (t := S) (by
      intro t ht
      have := (mem_filter.1 (mem_coe.1 ht)).1
      simp only [mem_product] at this
      simpa using this.2.2)
  have hterm : ∀ w ∈ S, (((B1 S X).filter (fun t => t.2.2 = w)).card : ℝ) ≤
      C * √((S.card : ℝ) * X.card) * (S.card : ℝ) ^ β := by
    intro w _
    have h1 : ((B1 S X).filter (fun t => t.2.2 = w)).card ≤
        inc S (X.image (fun x => x + w)) (S.image (fun v => -v)) := by
      unfold inc
      apply card_le_card_of_injOn (fun t => (t.1 + t.2.1, -t.2.1))
      · intro t ht
        simp only [B1, coe_filter, mem_filter, Set.mem_ofPred_eq, mem_product] at ht
        obtain ⟨⟨⟨hu, hv, hw⟩, hX⟩, hw'⟩ := ht
        simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_image]
        refine ⟨⟨⟨t.1 + t.2.1 - t.2.2, hX, by rw [hw']; ring⟩, ⟨t.2.1, hv, rfl⟩⟩, ?_⟩
        simpa using hu
      · intro t ht t' ht' h
        simp only [B1, coe_filter, mem_filter, Set.mem_ofPred_eq, mem_product,
          Prod.mk.injEq] at ht ht' h
        ext
        · omega
        · omega
        · rw [ht.2, ht'.2]
    have h2 := hb S ∅ (X.image (fun x => x + w)) (S.image (fun v => -v)) (by simp) hcf
    have h3 : ((X.image (fun x => x + w)).card : ℝ) ≤ X.card := by exact_mod_cast card_image_le
    have h4 : ((S.image (fun v => -v)).card : ℝ) ≤ S.card := by exact_mod_cast card_image_le
    calc (((B1 S X).filter (fun t => t.2.2 = w)).card : ℝ)
        ≤ inc S (X.image (fun x => x + w)) (S.image (fun v => -v)) := by exact_mod_cast h1
      _ ≤ _ := h2
      _ ≤ C * √((S.card : ℝ) * X.card) * (S.card : ℝ) ^ β := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_left h3 (by positivity))) hC)
            (Real.rpow_le_rpow (by positivity) h4 hβ) (by positivity) (by positivity)
  calc ((B1 S X).card : ℝ) = ∑ w ∈ S, (((B1 S X).filter (fun t => t.2.2 = w)).card : ℝ) := by
        rw [hfib]; push_cast; rfl
    _ ≤ ∑ w ∈ S, C * √((S.card : ℝ) * X.card) * (S.card : ℝ) ^ β := sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end Erdos866PairwiseSums
