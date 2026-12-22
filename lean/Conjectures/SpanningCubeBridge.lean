import Conjectures.Erdos1035Spanning
import Conjectures.SpanningCubeHall

/-! # The bipartite form of the spanning cube problem

Deleting the first bit identifies either parity class of the cube with all
shorter words. Two words of opposite parity are adjacent exactly when the
shorter words are equal or differ in one bit.
-/

noncomputable section
open scoped Classical
open Finset

namespace SpanningCube

variable {n : ℕ}

section parity
open Erdos1035Spanning

private def par (x : Word n) : ZMod 2 := ∑ i, if x i then 1 else 0

private lemma odd_iff (x : Word n) : odd x ↔ par x = 1 := by
  rw [odd, ← ZMod.natCast_eq_one_iff_odd, par, sum_boole]

private lemma par_edge {x y : Word n} (h : Edge x y) : par x = par y + 1 := by
  obtain ⟨i, hi, h⟩ := h
  have : par x - par y = 1 := by
    rw [par, par, ← sum_sub_distrib, sum_eq_single i]
    · revert hi
      cases x i <;> cases y i <;> decide
    · intro j _ hj
      have : x j = y j := by by_contra hn; exact hj (h j hn)
      rw [this, sub_self]
    · simp
  rw [← this]; ring

private lemma two (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

/-- A pair of permutations in the bipartite form gives a spanning cube. -/
theorem spans_of_placements {η : ℝ}
    (h : ∀ R : W n → W n → Prop, DenseRel η R →
      ∃ f g : Equiv.Perm (W n), ∀ y o, R (f (ngb y o)) (g y))
    {V : Type*} [Fintype V] (hV : Fintype.card V = 2 ^ (n + 1)) (G : SimpleGraph V)
    (hG : Dense (n + 1) (η / 2) G) : Spans (n + 1) G := by
  let e : Bool × W n ≃ V := Fintype.equivOfCardEq (by simp [hV, pow_succ, mul_comm])
  let R (a b : W n) : Prop := G.Adj (e (false, a)) (e (true, b))
  have miss (v : V) (s : Bool) : (#{b : W n | ¬G.Adj v (e (s, b))} : ℝ) ≤ η * 2 ^ n := by
    have c : #{b : W n | ¬G.Adj v (e (s, b))} ≤ #{w | ¬G.Adj v w} := by
      refine card_le_card_of_injOn (fun b => e (s, b)) (fun b hb => ?_) fun a _ b _ hab => ?_
      · simpa using hb
      · simpa using hab
    have t : #{w | G.Adj v w} + #{w | ¬G.Adj v w} = 2 ^ (n + 1) := by
      rw [card_filter_add_card_filter_not, card_univ, hV]
    have c' : (#{b : W n | ¬G.Adj v (e (s, b))} : ℝ) ≤ #{w | ¬G.Adj v w} := by exact_mod_cast c
    have t' : (#{w | G.Adj v w} : ℝ) + #{w | ¬G.Adj v w} = 2 ^ (n + 1) := by exact_mod_cast t
    have := hG v
    have p : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [p] at t' this
    linarith
  obtain ⟨f, g, hfg⟩ := h R ⟨fun a => miss _ true, fun b => by
    have := miss (e (true, b)) false
    simpa only [R, G.adj_comm (e (true, b))] using this⟩
  let tl (x : Word (n + 1)) : W n := fun i => x i.succ
  let a (x : Word (n + 1)) : V := if odd x then e (false, f (tl x)) else e (true, g (tl x))
  have key {x y : Word (n + 1)} (t : tl x = tl y) (p : odd x ↔ odd y) : x = y := by
    by_cases h0 : x 0 = y 0
    · funext i
      refine Fin.cases h0 (fun j => congrFun t j) i
    · have ed : Edge x y := ⟨0, h0, fun j hj => by
        by_contra hn
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hn
        exact hj (congrFun t k)⟩
      have := par_edge ed
      rw [odd_iff, odd_iff] at p
      rcases two (par y) with hy | hy <;> rw [hy] at this p <;> simp [this] at p
  have inj : Function.Injective a := by
    intro x y hxy
    by_cases hx : odd x <;> by_cases hy : odd y <;> simp only [a, hx, hy, ite_true, ite_false,
      e.injective.eq_iff, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at hxy
    · exact key (f.injective hxy) (by simp [hx, hy])
    · exact key (g.injective hxy) (by simp [hx, hy])
  have bij := (Fintype.bijective_iff_injective_and_card a).mpr ⟨inj, by simp [Word, hV]⟩
  have one {x y : Word (n + 1)} (hx : odd x) (hy : ¬odd y) (ed : Edge x y) : G.Adj (a x) (a y) := by
    simp only [a, hx, hy, ite_true, ite_false]
    obtain ⟨i, hi, hu⟩ := ed
    obtain ⟨o, ho⟩ : ∃ o, tl x = ngb (tl y) o := by
      refine Fin.cases (fun hi hu => ⟨none, ?_⟩) (fun j hi hu => ⟨some j, ?_⟩) i hi hu
      · funext k
        by_contra hn
        exact absurd (hu k.succ hn) (Fin.succ_ne_zero k)
      · funext k
        by_cases hk : k = j
        · subst hk
          simp only [ngb, Function.update_self, tl]
          revert hi
          cases x k.succ <;> cases y k.succ <;> decide
        · rw [ngb, Function.update_of_ne hk]
          by_contra hn
          exact hk (Fin.succ_injective _ (hu k.succ hn))
    rw [ho]
    exact hfg _ o
  refine ⟨Equiv.ofBijective a bij, fun x y ed => ?_⟩
  change G.Adj (a x) (a y)
  have p := par_edge ed
  by_cases hx : odd x <;> by_cases hy : odd y
  · rw [odd_iff] at hx hy; rw [hx, hy] at p; exact absurd p (by decide)
  · exact one hx hy ed
  · obtain ⟨i, hi, hu⟩ := ed
    exact (one hy hx ⟨i, hi.symm, fun j hj => hu j (Ne.symm hj)⟩).symm
  · rw [odd_iff] at hx hy
    rw [(two _).resolve_right hx, (two _).resolve_right hy] at p
    exact absurd p (by decide)

end parity

end SpanningCube
