import Conjectures.HouWangSharedNeighbors.Sparse
import Conjectures.HouWangSharedNeighbors.Stars
import Conjectures.HouWangSharedNeighbors.Arith

/-!
# Stability

A family without the expanded tree that has nearly the extremal size has a set `W` of `q = |A| - 1`
points such that almost every point forms a rich pair with every point of `W`.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

lemma choose_shift (n q s : ℕ) : n.choose (s + 1) ≤ (n - q).choose (s + 1) + q * n ^ s := by
  induction q with
  | zero => simp
  | succ q ih =>
    rcases Nat.lt_or_ge q n with h | h
    · have e : n - q = (n - (q + 1)) + 1 := by omega
      rw [e, Nat.choose_succ_succ' (n - (q + 1)) s] at ih
      have := (Nat.choose_le_choose s (Nat.sub_le n (q + 1))).trans (Nat.choose_le_pow n s)
      rw [add_mul, one_mul]; omega
    · rw [show n - (q + 1) = n - q by omega, add_mul]; omega

variable {n m r L : ℕ} {T : SimpleGraph (Fin m)} {F : Family n} {A : Finset (Fin m)}

/-- The points whose rich neighbours in `H` are exactly `W`. -/
def typ (F : Family n) (L : ℕ) (H W : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∉ H ∧ nbIn (richG F L) H x = W

/-- **The structural count.** Here `H` is any set; points off `H` have degree at most `n / E`. -/
lemma count_by_type (hr : ∀ E ∈ F, E.card = r) (h4 : 4 ≤ r) {q : ℕ} (hq : 1 ≤ q)
    (hG : (prs (richG F L)).card ≤ m * n) (H U : Finset (Fin n)) {E : ℕ}
    (hlow : ∀ x ∉ H, E * (nb (richG F L) x).card ≤ n)
    (hU : ∀ x ∉ H, x ∉ U → (nbIn (richG F L) H x).card ≤ q) :
    ∃ low : ℕ, E * low ≤ 2 * m * n ^ (r - 1) ∧
      F.card ≤ (2 * (2 ^ r * L) ^ 2 + m * m + 2 * (m * (2 ^ r * L)) + H.card * (H ∪ U).card) *
          n ^ (r - 2) + low + (q - 1) * n.choose (r - 1) +
        ∑ W ∈ H.powersetCard q, (typ F L H W).card.choose (r - 1) := by
  set G := richG F L with hGdef
  refine ⟨∑ x ∈ univ \ H, (nb G x).card.choose (r - 1), ?_, ?_⟩
  · rw [mul_sum]
    calc _ ≤ ∑ x ∈ univ \ H, (nb G x).card * n ^ (r - 2) := by
          refine sum_le_sum fun x hx => ?_
          have h1 := hlow x (mem_sdiff.mp hx).2
          have h2 : (nb G x).card ≤ n := (card_le_univ _).trans (by simp)
          calc _ ≤ E * (nb G x).card ^ (r - 1) := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
            _ = E * (nb G x).card * ((nb G x).card * (nb G x).card ^ (r - 3)) := by
                rw [show r - 1 = r - 3 + 1 + 1 by omega, pow_succ, pow_succ]; ring
            _ ≤ n * ((nb G x).card * n ^ (r - 3)) := Nat.mul_le_mul h1
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
            _ = _ := by rw [show r - 2 = r - 3 + 1 by omega, pow_succ]; ring
      _ ≤ ∑ x, (nb G x).card * n ^ (r - 2) := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * (prs G).card * n ^ (r - 2) := by rw [← sum_mul, handshake]
      _ ≤ 2 * (m * n) * n ^ (r - 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hG)
      _ = _ := by rw [show r - 1 = r - 2 + 1 by omega, pow_succ]; ring
  let Low : Family n := (univ \ H).biUnion fun x => ((nb G x).powersetCard (r - 1)).image (insert x)
  let Two : Family n := ((H ×ˢ (H ∪ U)).filter fun p => p.1 ≠ p.2).biUnion fun p =>
    (univ.powersetCard r).filter (({p.1, p.2} : Finset (Fin n)) ⊆ ·)
  let Ds := (univ \ (H ∪ U)).powersetCard (r - 1)
  let Z : Finset (Fin n) → Finset (Fin n) := fun D => H.filter fun w => D ⊆ nb G w
  let Main : Family n := Ds.biUnion fun D => (Z D).image fun w => insert w D
  have hsub : F ⊆ (F.filter fun E => ¬ ∃ x ∈ E, ∀ v ∈ E, v ≠ x → Rich F L {x, v}) ∪
      (Low ∪ (Two ∪ Main)) := by
    intro X hX
    by_cases hst : ∃ x ∈ X, ∀ v ∈ X, v ≠ x → Rich F L {x, v}
    swap
    · exact mem_union_left _ (mem_filter.mpr ⟨hX, hst⟩)
    refine mem_union_right _ ?_
    obtain ⟨x, hx, hst⟩ := hst
    have hD : X.erase x ⊆ nb G x := fun v hv =>
      mem_nb.mpr ⟨(ne_of_mem_erase hv).symm, hst v (mem_of_mem_erase hv) (ne_of_mem_erase hv)⟩
    have hDc : (X.erase x).card = r - 1 := by rw [card_erase_of_mem hx, hr X hX]
    by_cases hxH : x ∈ H
    swap
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x, by simp [hxH], mem_image.mpr
        ⟨X.erase x, mem_powersetCard.mpr ⟨hD, hDc⟩, insert_erase hx⟩⟩)
    refine mem_union_right _ ?_
    by_cases hy : ∃ y ∈ X.erase x, y ∈ H ∪ U
    · obtain ⟨y, hy, hyH⟩ := hy
      refine mem_union_left _ (mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hxH, hyH⟩,
        (ne_of_mem_erase hy).symm⟩, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hr X hX⟩,
          insert_subset hx (singleton_subset_iff.mpr (mem_of_mem_erase hy))⟩⟩)
    · push Not at hy
      exact mem_union_right _ (mem_biUnion.mpr ⟨X.erase x, mem_powersetCard.mpr ⟨fun y hy' =>
        mem_sdiff.mpr ⟨mem_univ _, hy y hy'⟩, hDc⟩, mem_image.mpr ⟨x, mem_filter.mpr ⟨hxH, hD⟩,
          insert_erase hx⟩⟩)
  have cLow : Low.card ≤ ∑ x ∈ univ \ H, (nb G x).card.choose (r - 1) :=
    card_biUnion_le.trans (sum_le_sum fun x _ => card_image_le.trans (card_powersetCard _ _).le)
  have cTwo : Two.card ≤ H.card * (H ∪ U).card * n ^ (r - 2) := by
    refine (card_biUnion_le_card_mul _ _ (n ^ (r - 2)) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_product _ _).le))
    have h2 := card_pair (mem_filter.mp hp).2
    have := card_super (r := r) {p.1, p.2} (by omega)
    rwa [h2] at this
  have cMain : Main.card ≤ (q - 1) * n.choose (r - 1) +
      ∑ W ∈ H.powersetCard q, (typ F L H W).card.choose (r - 1) := by
    have h1 : ∀ D ∈ Ds, (Z D).card ≤ (q - 1) +
        ((H.powersetCard q).filter fun W => D ⊆ typ F L H W).card := by
      intro D hD
      obtain ⟨hD, hDc⟩ := mem_powersetCard.mp hD
      have hτ : ∀ x ∈ D, Z D ⊆ nbIn G H x ∧ (nbIn G H x).card ≤ q ∧ x ∉ H := by
        intro x hx
        obtain ⟨-, h⟩ := mem_sdiff.mp (hD hx)
        rw [mem_union, not_or] at h
        refine ⟨fun w hw => ?_, hU x h.1 h.2, h.1⟩
        obtain ⟨hw, hDw⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hw, (mem_nb.mp (hDw hx)).symm⟩
      obtain ⟨x₀, hx₀⟩ := card_pos.mp (by omega : 0 < D.card)
      have h2 := (card_le_card (hτ x₀ hx₀).1).trans (hτ x₀ hx₀).2.1
      by_cases h3 : (Z D).card = q
      · have : Z D ∈ (H.powersetCard q).filter fun W => D ⊆ typ F L H W := by
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, h3⟩, fun x hx => ?_⟩
          obtain ⟨a, b, c⟩ := hτ x hx
          exact mem_filter.mpr ⟨mem_univ _, c, (eq_of_subset_of_card_le a (by omega)).symm⟩
        have := card_pos.mpr ⟨_, this⟩
        omega
      · omega
    calc Main.card ≤ ∑ D ∈ Ds, (Z D).card :=
          card_biUnion_le.trans (sum_le_sum fun D _ => card_image_le)
      _ ≤ ∑ D ∈ Ds, ((q - 1) + ((H.powersetCard q).filter fun W => D ⊆ typ F L H W).card) :=
          sum_le_sum h1
      _ = Ds.card * (q - 1) + ∑ W ∈ H.powersetCard q, (Ds.filter fun D => D ⊆ typ F L H W).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
          congr 1
          have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Ds)
            (t := H.powersetCard q) (fun D W => D ⊆ typ F L H W)
          simpa only [bipartiteAbove, bipartiteBelow] using this
      _ ≤ _ := by
          refine Nat.add_le_add ?_ (sum_le_sum fun W _ => ?_)
          · rw [mul_comm]
            refine Nat.mul_le_mul_left _ ?_
            rw [card_powersetCard]
            exact Nat.choose_le_choose _ ((card_le_univ _).trans (by simp))
          · rw [← card_powersetCard]
            refine card_le_card fun D hD => ?_
            obtain ⟨hD, hs⟩ := mem_filter.mp hD
            exact mem_powersetCard.mpr ⟨hs, (mem_powersetCard.mp hD).2⟩
  have e1 := card_le_card hsub
  have e2 := card_union_le (F.filter fun E => ¬ ∃ x ∈ E, ∀ v ∈ E, v ≠ x → Rich F L {x, v})
    (Low ∪ (Two ∪ Main))
  have e3 := card_union_le Low (Two ∪ Main)
  have e4 := card_union_le Two Main
  have e5 := few_starless hr h4 hG
  rw [add_mul _ (H.card * _)]
  omega

/-- The numerical end of the stability argument. -/
lemma stab_arith (r m M : ℕ) (hr : 4 ≤ r) (hM : 2 ≤ M) : ∃ E, 1 ≤ E ∧ ∀ C₂, ∃ n₀, ∀ n ≥ n₀,
    ∀ {ι : Type} (I : Finset ι) (p : ι → ℕ) (low : ℕ), E * low ≤ 2 * m * n ^ (r - 1) →
    ∑ i ∈ I, p i ≤ n →
    n.choose (r - 1) ≤ C₂ * n ^ (r - 2) + low + ∑ i ∈ I, (p i).choose (r - 1) →
    ∃ i ∈ I, M * (n - p i) ≤ n := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  rw [show s + 2 - 1 = s + 1 by omega, show s + 2 - 2 = s by omega]
  obtain ⟨K, n₁, hK, hpow⟩ := pow_le_mul_choose s 1
  set K₁ := (s + 1) * (2 * m + 1) with hK₁
  refine ⟨2 * M * (K₁ * K + 1), Nat.mul_pos (by omega) (by omega), fun C₂ => ?_⟩
  set E := 2 * M * (K₁ * K + 1) with hE
  refine ⟨n₁ + E * C₂ + 2 * M + s + 3, fun n hn ι I p low hlow hsum hn1 => ?_⟩
  by_contra hcon; push Not at hcon
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, d1, ht1⟩ : ∃ t, M * t ≤ N + 1 ∧ N + 1 < M * (t + 1) := by
    refine ⟨(N + 1) / M, Nat.mul_div_le _ _, ?_⟩
    have := Nat.lt_mul_div_succ (N + 1) (show 0 < M by omega)
    exact this
  have ht2 : N + 1 ≤ 2 * M * t := by rw [mul_add, mul_one] at ht1; rw [mul_assoc]; omega
  have htN : t ≤ N := by
    have : 2 * t ≤ M * t := Nat.mul_le_mul_right _ hM
    omega
  obtain ⟨P, hP⟩ : ∃ P, P + t = N := ⟨N - t, by omega⟩
  have hpP : ∀ i ∈ I, p i ≤ P + 1 := by
    intro i hi
    by_contra h; push Not at h
    have h1 := hcon i hi
    have h2 := Nat.mul_le_mul_left M (show N + 1 - p i ≤ t by omega)
    omega
  set Q := N.choose s with hQ
  have hQpos : 0 < Q := Nat.choose_pos (by omega)
  have h1 : (s + 1) * ∑ i ∈ I, (p i).choose (s + 1) ≤ (N + 1) * P.choose s := by
    rw [mul_sum]
    calc _ ≤ ∑ i ∈ I, p i * P.choose s :=
          sum_le_sum fun i hi => (term_le (by omega) (hpP i hi)).1
      _ = (∑ i ∈ I, p i) * P.choose s := by rw [sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hsum
  have h2 := mul_choose_pred s N
  have h3 : (N + 1) * (E * Q) ≤ (N + 1) * (K₁ * (N + 1) ^ s + E * P.choose s) := by
    calc _ = E * ((s + 1) * (N + 1).choose (s + 1)) := by rw [h2]; ring
      _ ≤ E * ((s + 1) * (C₂ * (N + 1) ^ s + low + ∑ i ∈ I, (p i).choose (s + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn1)
      _ = (s + 1) * (E * C₂) * (N + 1) ^ s + (s + 1) * (E * low) +
            E * ((s + 1) * ∑ i ∈ I, (p i).choose (s + 1)) := by ring
      _ ≤ (s + 1) * (N + 1) * (N + 1) ^ s + (s + 1) * (2 * m * (N + 1) ^ (s + 1)) +
            E * ((N + 1) * P.choose s) := by
          refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hlow))
            (Nat.mul_le_mul_left _ h1)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [hK₁, pow_succ]; ring
  have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
  have h5 := hpow (N + 1) (by omega)
  rw [Nat.add_sub_cancel, ← hQ] at h5
  have h6 : N * P.choose s ≤ P * Q := mul_choose_le (by omega) (by omega)
  have h7 : (N * E) * Q ≤ (N * (K₁ * K) + E * P) * Q := by
    calc _ = N * (E * Q) := by ring
      _ ≤ N * (K₁ * (K * Q) + E * P.choose s) :=
          Nat.mul_le_mul_left _ (h4.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h5) _))
      _ = N * (K₁ * K) * Q + E * (N * P.choose s) := by ring
      _ ≤ N * (K₁ * K) * Q + E * (P * Q) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h6) _
      _ = _ := by ring
  have h8 := Nat.le_of_mul_le_mul_right h7 hQpos
  have h9 : E * t ≤ N * (K₁ * K) := by
    have : N * E = E * P + E * t := by rw [← mul_add, hP, mul_comm]
    omega
  have h10 : (K₁ * K + 1) * (N + 1) ≤ E * t := by
    calc _ ≤ (K₁ * K + 1) * (2 * M * t) := Nat.mul_le_mul_left _ ht2
      _ = _ := by rw [hE]; ring
  have h11 : (K₁ * K + 1) * (N + 1) = N * (K₁ * K) + K₁ * K + N + 1 := by ring
  omega

/-- **Stability.** -/
theorem stability (hT : T.IsAcyclic) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) (hr : 4 ≤ r)
    {q : ℕ} (hq : 1 ≤ q) (hA : A.card = q + 1) (hL : m + 2 * (m * m * r) ≤ L) (C₀ M : ℕ)
    (hM : 2 ≤ M) : ∃ n₀, ∀ n ≥ n₀, ∀ F : Family n, Free T r F →
      q * n.choose (r - 1) ≤ F.card + C₀ * n ^ (r - 2) →
      ∃ W : Finset (Fin n), W.card = q ∧ M * (n - (goods F L W).card) ≤ n := by
  obtain ⟨E, hE, hst⟩ := stab_arith r m M hr hM
  set h := 2 * m * E with hh
  obtain ⟨n₀, hn₀⟩ := hst (C₀ + (2 * (2 ^ r * L) ^ 2 + m * m + 2 * (m * (2 ^ r * L)) +
    h * (h + 2 ^ h * m)))
  refine ⟨n₀ + 1, fun n hn F hF hlow => ?_⟩
  have hrF := hF.1
  have hG := richG_sparse hrF hp hL hF hT
  set H := univ.filter fun x => n < E * (nb (richG F L) x).card with hH
  set U := univ.filter fun x => x ∉ H ∧ q < (nbIn (richG F L) H x).card with hU
  have cH : H.card ≤ h := by
    have h1 : H.card * n ≤ h * n := by
      calc H.card * n ≤ ∑ x ∈ H, E * (nb (richG F L) x).card := by
            rw [← smul_eq_mul]
            exact card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.mp hx).2.le
        _ ≤ ∑ x, E * (nb (richG F L) x).card := sum_le_sum_of_subset (subset_univ _)
        _ = E * (2 * (prs (richG F L)).card) := by rw [← mul_sum, handshake]
        _ ≤ E * (2 * (m * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
        _ = _ := by rw [hh]; ring
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have cU : U.card ≤ 2 ^ h * m := by
    have h1 : U ⊆ (H.powersetCard (q + 1)).biUnion fun R =>
        univ.filter fun x => ∀ w ∈ R, (richG F L).Adj w x := by
      intro x hx
      obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq (mem_filter.mp hx).2.2
      refine mem_biUnion.mpr ⟨R, mem_powersetCard.mpr ⟨hR.trans (filter_subset _ _), hRc⟩,
        mem_filter.mpr ⟨mem_univ _, fun w hw => ((mem_filter.mp (hR hw)).2).symm⟩⟩
    refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ m fun R hR => ?_).trans
      (Nat.mul_le_mul_right _ ?_))
    · exact (few_common hrF hp hL hF R (univ.filter fun x => ∀ w ∈ R, (richG F L).Adj w x) ((mem_powersetCard.mp hR).2.trans hA.symm)
        fun w hw y hy => (mem_filter.mp hy).2 w hw).le
    · refine (card_le_card fun x hx => mem_powerset.mpr (mem_powersetCard.mp hx).1).trans ?_
      rw [card_powerset]; exact Nat.pow_le_pow_right (by omega) cH
  obtain ⟨low, hl1, hl2⟩ := count_by_type hrF hr hq hG H U (E := E)
    (fun x hx => by by_contra hc; exact hx (mem_filter.mpr ⟨mem_univ _, not_le.mp hc⟩))
    (fun x hx hxU => by
      by_contra hc; exact hxU (mem_filter.mpr ⟨mem_univ _, hx, not_le.mp hc⟩))
  have hsum : ∑ W ∈ H.powersetCard q, (typ F L H W).card ≤ n := by
    rw [← card_biUnion]
    · exact (card_le_univ _).trans (by simp)
    · intro W _ W' _ hne
      rw [Function.onFun, disjoint_left]; intro x hx hx'
      exact hne ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hx').2.2)
  obtain ⟨W, hW, hgood⟩ := hn₀ n (by omega) (H.powersetCard q) (fun W => (typ F L H W).card) low
    hl1 hsum (by
      have h1 : H.card * (H ∪ U).card ≤ h * (h + 2 ^ h * m) :=
        Nat.mul_le_mul cH ((card_union_le _ _).trans (Nat.add_le_add cH cU))
      have h2 := Nat.mul_le_mul_right (n ^ (r - 2)) (Nat.add_le_add_left h1
        (2 * (2 ^ r * L) ^ 2 + m * m + 2 * (m * (2 ^ r * L))))
      have h3 : q * n.choose (r - 1) = (q - 1) * n.choose (r - 1) + n.choose (r - 1) := by
        rw [← Nat.succ_mul]; congr 1; omega
      rw [add_mul C₀]; omega)
  obtain ⟨hWH, hWc⟩ := mem_powersetCard.mp hW
  refine ⟨W, hWc, (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (card_le_card fun x hx => ?_) _)).trans
    hgood⟩
  obtain ⟨-, hxH, hx⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_univ _, fun h => hxH (hWH h), fun w hw => ?_⟩
  rw [← hx] at hw
  rw [pair_comm]; exact (mem_filter.mp hw).2.2

end

end HouWangSharedNeighbors
