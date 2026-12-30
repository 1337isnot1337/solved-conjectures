import Conjectures.OrderedStarCliques.Embed
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The vertices of high degree
-/

namespace OrderedStarCliques

open Finset FullStarMatching

variable {V : Type*} [DecidableEq V] [Fintype V] {H : Finset (Finset V)}

theorem exists_high {s : ℕ} (hH : IsTripleSystem H) (hM : MatchingLE s H) :
    ∃ A : Finset V, A.card ≤ s ∧
      (H.filter fun e => Disjoint e A).card ≤ 9 * s ^ 2 * Fintype.card V ∧
      (A.card = s → ∀ e ∈ H, ¬ Disjoint e A) := by
  classical
  let A : Finset V := univ.filter fun v => 3 * s * Fintype.card V < (star H v).card
  have hA : ∀ v ∈ A, 3 * s * Fintype.card V < (star H v).card := fun v hv => (mem_filter.1 hv).2
  have key : ∀ T ⊆ A, ∀ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) →
      (∀ e ∈ M, Disjoint e T) → M.card + T.card ≠ s + 1 := by
    intro T hT M hM' hd hdT hc
    obtain ⟨M', h1, h2, h3⟩ := extend_matching hH T M hM' hd hdT (fun v hv => hA v (hT hv)) hc.le
    have := hM M' (mem_powerset.2 h1) h2
    omega
  have hAs : A.card ≤ s := by
    by_contra! h
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show s + 1 ≤ A.card by omega)
    exact key T hT ∅ (empty_subset _) (by simp) (by simp) (by simp [hTc])
  have hlow := card_low_le hH A (s := s)
    (fun v hv => by by_contra! h; exact hv (mem_filter.2 ⟨mem_univ _, h⟩))
    (fun N hN hd _ => hM N (mem_powerset.2 hN) hd)
  refine ⟨A, hAs, by convert hlow, fun hc e he hd => ?_⟩
  · refine key A subset_rfl {e} (singleton_subset_iff.2 he) ?_ (by simpa using hd)
      (by simp [hc, add_comm])
    intro a ha b hb hab
    exact absurd ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm) hab

omit [Fintype V] in
theorem links_le {q : ℕ} (hq : 1 ≤ q) (hF : ¬ ContainsFP (q + 1) H) {A X : Finset V}
    (hd : Disjoint A X) :
    2 * q * totalEdges (lk H A X) ≤
      (if A.card < q then A.card * q else A.card * (q - 1)) * X.card ^ 2 := by
  classical
  split_ifs with h
  · have h1 : ∀ c, 2 * (lk H A X c).edgeSet.ncard ≤ X.card ^ 2 := by
      intro c
      rw [two_mul_edges]
      calc _ ≤ ∑ _x : X, ∑ _y : X, 1 := sum_le_sum fun x _ => sum_le_sum fun y _ => by split_ifs <;> simp
        _ = _ := by simp [sq]
    calc 2 * q * totalEdges (lk H A X) = q * ∑ c, 2 * (lk H A X c).edgeSet.ncard := by
          rw [totalEdges, ← mul_sum]; ring
      _ ≤ q * ∑ _c : A, X.card ^ 2 := Nat.mul_le_mul_left _ (sum_le_sum fun c _ => h1 c)
      _ = _ := by simp; ring
  · have h1 := (ordered_star_bound hq (by simpa using h) (lk_free hF hd)).1
    simp only [Fintype.card_coe] at h1
    have h2 := two_mul_turan hq X.card
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have h3 : 2 * (r + 1) * SimpleGraph.turanNumber X.card (r + 1) ≤ r * X.card ^ 2 := by
      have : (r + 1) * X.card ^ 2 = r * X.card ^ 2 + X.card ^ 2 := by ring
      omega
    calc _ ≤ 2 * (r + 1) * (A.card * SimpleGraph.turanNumber X.card (r + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = A.card * (2 * (r + 1) * SimpleGraph.turanNumber X.card (r + 1)) := by ring
      _ ≤ A.card * (r * X.card ^ 2) := Nat.mul_le_mul_left _ h3
      _ = _ := by simp; ring

/-- A nearly extremal system has `s` vertices meeting every triple, or `s = q` and all but `O(n)`
triples meet some `q - 1` vertices. -/
theorem exists_centers {s q K : ℕ} (hq : 2 ≤ q) (hH : PAdmissible s q H)
    (hn : 2 * q * (10 * s ^ 2 + s ^ 3) + K < Fintype.card V)
    (hbig : (if s < q then s * q else s * (q - 1)) * Fintype.card V ^ 2 ≤
      2 * q * H.card + K * Fintype.card V) :
    ∃ A : Finset V, (A.card = s ∧ ∀ e ∈ H, ¬ Disjoint e A) ∨ (s = q ∧ A.card = q - 1 ∧
      (H.filter fun e => Disjoint e A).card ≤ 9 * s ^ 2 * Fintype.card V) := by
  obtain ⟨hT, hF, hM⟩ := hH
  obtain ⟨A, hAs, hlow, hAe⟩ := exists_high hT hM
  refine ⟨A, ?_⟩
  by_cases h1 : A.card = s
  · exact Or.inl ⟨h1, hAe h1⟩
  by_cases h2 : s = q ∧ A.card = q - 1
  · exact Or.inr ⟨h2.1, h2.2, hlow⟩
  exfalso
  set n := Fintype.card V
  have hc1 : (Aᶜ).card ≤ n := card_le_univ _
  have b1 := card_le_split hT A
  have b2 := links_le (by omega) hF (disjoint_compl_right (a := A))
  have b3 := two_le H A Aᶜ
  have b4 := ins_le hT A
  have b5 : A.card.choose 2 ≤ s ^ 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hAs 2)
  have b6 : A.card.choose 3 ≤ s ^ 3 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hAs 3)
  have b7 : two H A Aᶜ ≤ s ^ 2 * n := b3.trans (Nat.mul_le_mul b5 hc1)
  have b8 : (ins H A).card ≤ s ^ 3 * n := b4.trans (b6.trans (Nat.le_mul_of_pos_right _ (by omega)))
  set G := if A.card < q then A.card * q else A.card * (q - 1) with hG
  have b9 : 2 * q * totalEdges (lk H A Aᶜ) ≤ G * n ^ 2 :=
    b2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc1 2))
  have b10 : 2 * q * H.card ≤ G * n ^ 2 + 2 * q * (10 * s ^ 2 + s ^ 3) * n := by
    calc _ ≤ 2 * q * (9 * s ^ 2 * n + totalEdges (lk H A Aᶜ) + s ^ 2 * n + s ^ 3 * n) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * q * totalEdges (lk H A Aᶜ) + 2 * q * (10 * s ^ 2 + s ^ 3) * n := by ring
      _ ≤ _ := Nat.add_le_add_right b9 _
  have b11 : G + 1 ≤ if s < q then s * q else s * (q - 1) := by
    have hlt : A.card < s := lt_of_le_of_ne hAs h1
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    rw [hG]
    split_ifs with h3 h4 h4
    · nlinarith
    · rcases Nat.lt_or_ge (r + 1) s with h5 | h5
      · nlinarith
      · have h6 : s = r + 1 := by omega
        subst h6
        have : A.card + 1 ≤ r := by
          have : A.card ≠ r := fun h => h2 ⟨rfl, h⟩
          omega
        nlinarith
    · omega
    · nlinarith
  have b12 := Nat.mul_le_mul_right (n ^ 2) b11
  have b13 : n ^ 2 ≤ (2 * q * (10 * s ^ 2 + s ^ 3) + K) * n := by
    rw [add_mul, one_mul] at b12
    rw [add_mul]; omega
  rw [sq] at b13
  exact absurd (Nat.le_of_mul_le_mul_right b13 (by omega)) (by omega)

end OrderedStarCliques
