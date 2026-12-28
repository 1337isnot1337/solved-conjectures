import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Towers of partitions (Lemma 5)

Levels are numbered from `0`, so level `k` here is level `k + 1` in the written proof.
-/

namespace DistinctSizeFractionalFamilies

open Finset

/-- A tower of height `t`: maps `π k : X → V`, `k < t`, whose fibres have size `L`; fibres of two
levels `j < k` meet in `0` or `G k` points; two points that agree at levels `j < k` agree at all
levels from `k` on. The node `v` of level `k` stands for the pair `(k, v)`, so different levels
have disjoint sets of nodes, each of size `card V`. -/
structure Tower (t : ℕ) where
  X : Type
  V : Type
  [fintypeX : Fintype X]
  [fintypeV : Fintype V]
  [decEqX : DecidableEq X]
  [decEqV : DecidableEq V]
  π : ℕ → X → V
  L : ℕ
  G : ℕ → ℕ
  fibre : ∀ k < t, ∀ v, (univ.filter fun x => π k x = v).card = L
  inter : ∀ j k, j < k → k < t → ∀ v w,
    (univ.filter fun x => π j x = v ∧ π k x = w).card = 0 ∨
    (univ.filter fun x => π j x = v ∧ π k x = w).card = G k
  agree : ∀ j k l, j < k → k ≤ l → l < t → ∀ x y, π j x = π j y → π k x = π k y → π l x = π l y

attribute [instance] Tower.fintypeX Tower.fintypeV Tower.decEqX Tower.decEqV

namespace Tower

variable {t : ℕ} (T : Tower t)

/-- The points are counted by the fibres of any level. -/
theorem card_X (ht : 0 < t) : Fintype.card T.X = Fintype.card T.V * T.L := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := T.π 0) (t := univ) fun _ _ => mem_univ _,
    sum_congr rfl fun v _ => T.fibre 0 ht v, sum_const, card_univ, smul_eq_mul]

/-- All maps of a tower are surjective. -/
theorem surjective (hL : 0 < T.L) {k : ℕ} (hk : k < t) : Function.Surjective (T.π k) := by
  intro v
  have := T.fibre k hk v
  rw [← this, card_pos] at hL
  obtain ⟨x, hx⟩ := hL
  exact ⟨x, (mem_filter.1 hx).2⟩

/-- The next tower: copies of `T` indexed by `V × 𝔽_Q`, glued along lines. -/
def next (ht : 0 < t) (Q : ℕ) [Fact Q.Prime] (ι : T.V ↪ ZMod Q) (σ : ℕ → T.V → ZMod Q)
    (hσ : ∀ j k, j < k → k < t → ∀ v w, σ j v ≠ σ k w) : Tower (t + 1) where
  X := T.V × ZMod Q × T.X
  V := T.V × ZMod Q
  fintypeX := inferInstance
  fintypeV := inferInstance
  decEqX := inferInstance
  decEqV := inferInstance
  π k p := if k < t then (T.π k p.2.2, p.2.1 - σ k (T.π k p.2.2) * ι p.1) else (p.1, p.2.1)
  L := Fintype.card T.V * T.L
  G k := if k = t then T.L else T.G k
  fibre := by
    rintro k hk ⟨i, c⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · simp only [h, ite_true, Prod.mk.injEq]
      rw [← T.fibre k h i, ← card_univ, ← card_product]
      refine card_bij' (fun p _ => (p.1, p.2.2)) (fun q _ => (q.1, c + σ k i * ι q.1, q.2))
        ?_ ?_ ?_ ?_
      · rintro ⟨u, v, x⟩ hp
        simp only [mem_filter, mem_univ, true_and, mem_product] at hp ⊢
        exact hp.1
      · rintro ⟨u, x⟩ hp
        simp only [mem_filter, mem_univ, true_and, mem_product] at hp ⊢
        exact ⟨hp, by rw [hp]; ring⟩
      · rintro ⟨u, v, x⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        rw [← hp.2, hp.1]
        simp
      · rintro ⟨u, x⟩ _
        rfl
    · subst h
      simp only [lt_irrefl, ite_false, Prod.mk.injEq]
      rw [← T.card_X ht, ← card_univ]
      refine card_bij' (fun p _ => p.2.2) (fun x _ => (i, c, x)) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro x _; simp
      · rintro ⟨u, v, x⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp
        rw [hp.1, hp.2]
      · intro x _; rfl
  inter := by
    rintro j k hjk hk ⟨i, c⟩ ⟨i', c'⟩
    have hj : j < t := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · simp only [hj, h, h.ne, ite_true, ite_false, Prod.mk.injEq]
      rw [or_iff_not_imp_left]
      intro hne
      obtain ⟨⟨u₀, v₀, x₀⟩, h₀⟩ := card_pos.1 (Nat.pos_of_ne_zero hne)
      simp only [mem_filter, mem_univ, true_and] at h₀
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h₀
      have hinter := T.inter j k hjk h i i'
      have hne' : (univ.filter fun x => T.π j x = i ∧ T.π k x = i').card ≠ 0 :=
        (card_pos.2 ⟨x₀, mem_filter.2 ⟨mem_univ _, a1, a3⟩⟩).ne'
      rw [← hinter.resolve_left hne']
      refine card_bij' (fun p _ => p.2.2) (fun x _ => (u₀, v₀, x)) ?_ ?_ ?_ ?_
      · rintro ⟨u, v, x⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.1, hp.2.1⟩
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        rw [a1] at a2; rw [a3] at a4
        exact ⟨⟨hx.1, by rw [hx.1, a2]⟩, hx.2, by rw [hx.2, a4]⟩
      · rintro ⟨u, v, x⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hp
        rw [a1] at a2; rw [a3] at a4; rw [b1] at b2; rw [b3] at b4
        have e : (σ j i - σ k i') * (ι u₀ - ι u) = 0 := by linear_combination a4 - a2 + b2 - b4
        have e1 := (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 (hσ j k hjk h i i'))
        have e2 : u₀ = u := ι.injective (sub_eq_zero.1 e1)
        subst e2
        have e3 : v₀ = v := by linear_combination a2 - b2
        rw [e3]
      · intro x _; rfl
    · subst h
      simp only [hj, lt_irrefl, ite_true, ite_false, Prod.mk.injEq]
      rw [or_iff_not_imp_left]
      intro hne
      obtain ⟨⟨u₀, v₀, x₀⟩, h₀⟩ := card_pos.1 (Nat.pos_of_ne_zero hne)
      simp only [mem_filter, mem_univ, true_and] at h₀
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h₀
      rw [← T.fibre j hj i]
      refine card_bij' (fun p _ => p.2.2) (fun x _ => (u₀, v₀, x)) ?_ ?_ ?_ ?_
      · rintro ⟨u, v, x⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.1.1
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        rw [a1] at a2
        exact ⟨⟨hx, by rw [hx, a2]⟩, a3, a4⟩
      · rintro ⟨u, v, x⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        rw [hp.2.1, hp.2.2, a3, a4]
      · intro x _; rfl
  agree := by
    rintro j k l hjk hkl hl ⟨u, v, x⟩ ⟨u', v', x'⟩ h1 h2
    have hj : j < t := by omega
    by_cases hk : k < t
    · simp only [hj, hk, ite_true, Prod.mk.injEq] at h1 h2
      obtain ⟨b1, b2⟩ := h1
      obtain ⟨b3, b4⟩ := h2
      rw [b1] at b2; rw [b3] at b4
      have e : (σ j (T.π j x') - σ k (T.π k x')) * (ι u - ι u') = 0 := by
        linear_combination b4 - b2
      have e1 := (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 (hσ j k hjk hk _ _))
      have e2 : u = u' := ι.injective (sub_eq_zero.1 e1)
      subst e2
      have e3 : v = v' := by linear_combination b2
      subst e3
      by_cases hlt : l < t
      · simp only [hlt, ite_true]
        rw [T.agree j k l hjk hkl hlt x x' b1 b3]
      · simp only [hlt, ite_false]
    · have : l = k := by omega
      subst this
      exact h2

end Tower

/-- **Lemma 5**, for height `k + 1`. Here `c` is any integer that is at least twice the height; the
written proof takes `c = 2 t`. -/
theorem exists_tower (R c : ℕ) (hR : 1 ≤ R) : ∀ k : ℕ, 2 * (k + 1) ≤ c →
    ∃ T : Tower (k + 1), R ≤ Fintype.card T.V ∧ 1 ≤ T.L ∧ T.L ≤ Fintype.card T.V ∧
      c * Fintype.card T.V ≤ (c * R) ^ 2 ^ k ∧
      (k = 0 → T.L = 1) ∧
      (1 ≤ k → T.G 1 = 1 ∧ T.G k ∣ T.L ∧ R * T.G k ≤ T.L) ∧
      ∀ i, 1 ≤ i → i < k → T.G i ∣ T.G (i + 1) ∧ R * T.G i ≤ T.G (i + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨{ X := Fin R, V := Fin R, π := fun _ x => x, L := 1, G := fun _ => 1,
              fibre := ?_, inter := ?_, agree := ?_ }, ?_⟩
    · intro k _ v
      rw [filter_eq' univ v]; simp
    · intro j k h1 h2; omega
    · intro j k l h1 h2 h3; omega
    · refine ⟨by simp, le_rfl, by simpa using hR, by simp, fun _ => rfl, by omega, by omega⟩
  | succ k ih =>
    intro hc
    obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := ih (by omega)
    set z := Fintype.card T.V with hz
    have hz0 : z ≠ 0 := by omega
    obtain ⟨Q, hQ, hQ1, hQ2⟩ := Nat.exists_prime_lt_and_le_two_mul ((k + 1) * z)
      (Nat.mul_ne_zero (by omega) hz0)
    have : Fact Q.Prime := ⟨hQ⟩
    have hzQ : z ≤ Q := by nlinarith
    obtain ⟨ι⟩ : Nonempty (T.V ↪ ZMod Q) :=
      Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; exact hzQ)
    obtain ⟨s⟩ : Nonempty (Fin (k + 1) × T.V ↪ ZMod Q) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]; exact hQ1.le)
    set σ : ℕ → T.V → ZMod Q := fun j v => if h : j < k + 1 then s (⟨j, h⟩, v) else 0 with hσdef
    have hσ : ∀ j l, j < l → l < k + 1 → ∀ v w, σ j v ≠ σ l w := by
      intro j l hjl hl v w h
      simp only [hσdef, hl, hjl.trans hl, dite_true] at h
      have := s.injective h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at this
      omega
    refine ⟨T.next (by omega) Q ι σ hσ, ?_⟩
    have hV : Fintype.card (T.next (by omega) Q ι σ hσ).V = z * Q := by
      change Fintype.card (T.V × ZMod Q) = _
      rw [Fintype.card_prod, ZMod.card]
    have hL : (T.next (by omega) Q ι σ hσ).L = z * T.L := rfl
    have hG : ∀ i, (T.next (by omega) Q ι σ hσ).G i = if i = k + 1 then T.L else T.G i :=
      fun _ => rfl
    have hQpos := hQ.pos
    rw [hV, hL]
    refine ⟨by nlinarith, Nat.mul_pos (by omega) h2, Nat.mul_le_mul_left _ (h3.trans hzQ), ?_,
      by omega, ?_, ?_⟩
    · calc c * (z * Q) ≤ c * (z * (c * z)) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hQ2.trans ?_))
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ (by omega)
        _ = (c * z) ^ 2 := by ring
        _ ≤ ((c * R) ^ 2 ^ k) ^ 2 := Nat.pow_le_pow_left h4 2
        _ = (c * R) ^ 2 ^ (k + 1) := by rw [← pow_mul, pow_succ]
    · intro _
      rw [hG, hG, ite_eq_left rfl]
      refine ⟨?_, Dvd.intro_left z rfl, Nat.mul_le_mul_right _ h1⟩
      split_ifs with h
      · exact h5 (by omega)
      · exact (h6 (by omega)).1
    · intro i hi1 hi2
      rw [hG, hG, ite_eq_right (by omega)]
      split_ifs with h
      · have : i = k := by omega
        subst this
        exact (h6 hi1).2
      · exact h7 i hi1 (by omega)

end DistinctSizeFractionalFamilies
