import Conjectures.FullStarMatching.ThreeA
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.IntervalCases

/-!
# Three leaves: aligning bipartitions, and the recursion from `m` to `m + 2`

Centers that lie together in a triple with a noncenter have the same bipartition off a bounded set.
In each component of the graph of such pairs there are two noncenters that are opposite in every
bipartition. Cloning or deleting these pairs, a separate pair for each component, changes the number
of triples by exactly `s (m + 1)`.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Sys

variable {s m : ℕ} {S : Sys (Fin s) (Fin m)}

/-- Centers that lie together in a triple with a noncenter. -/
def Gam (S : Sys (Fin s) (Fin m)) : SimpleGraph (Fin s) where
  Adj a c := ∃ x, (S.D x).Adj a c
  symm := ⟨fun _ _ ⟨x, h⟩ => ⟨x, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h.ne rfl⟩

/-- Vertices in a triple with two centers or in a missing pair. -/
noncomputable def marked {q : ℕ} (S : Sys (Fin s) (Fin m)) (c : Fin s → Fin m → Fin q) :
    Finset (Fin m) := univ.filter fun x => S.wx c x ≠ 0 ∨ S.D x ≠ ⊥

theorem ne_pos_of_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G ≠ ⊥) : 1 ≤ ne G := by
  rw [Nat.one_le_iff_ne_zero, ne]
  intro h0
  exact h (by simpa using h0)

theorem card_marked_le (hS : S.Ext 2) (hs : 1 ≤ s) {c : Fin s → Fin m → Fin 2} (hc : S.Proper c) :
    ((S.marked c).card : ℝ) ≤ 6 * s ^ 3 := by
  have h1 : ((S.marked c).card : ℝ) ≤ ∑ x, ((S.wx c x : ℝ) + ne (S.D x)) := by
    rw [marked, card_filter]; push_cast
    refine sum_le_sum fun x _ => ?_
    split_ifs with h
    · rcases h with h | h
      · have : (1 : ℝ) ≤ S.wx c x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
        have h2 : (0 : ℝ) ≤ ne (S.D x) := Nat.cast_nonneg _
        linarith
      · have : (1 : ℝ) ≤ ne (S.D x) := by exact_mod_cast ne_pos_of_ne_bot h
        have h2 : (0 : ℝ) ≤ S.wx c x := Nat.cast_nonneg _
        linarith
    · positivity
  have h2 := W_eq (by norm_num) hc
  have h3 := dev2_nonneg c
  have h4 := hS.W_le_two hs
  have h5 := hS.dbl_le_two hs
  have h6 : (S.dbl : ℝ) = ∑ x, (ne (S.D x) : ℝ) := by rw [dbl]; push_cast; rfl
  have hs0 : (0 : ℝ) ≤ s ^ 3 := by positivity
  rw [sum_add_distrib, ← h6] at h1
  linarith

theorem step (hS : S.Ext 2) (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m)
    {c : Fin s → Fin m → Fin 2} (hc : S.Proper c) {a d : Fin s} (h : S.Gam.Adj a d) :
    ∃ Z : Finset (Fin m), (Z.card : ℝ) ≤ 7 * s ^ 2 ∧ ∀ y ∉ Z, ∀ z ∉ Z, y ∉ S.marked c →
      z ∉ S.marked c → (c a y = c a z ↔ c d y = c d z) := by
  obtain ⟨x, hx⟩ := h
  have had : a ≠ d := hx.ne
  have hxS : x ∈ S.Sac a d := mem_filter.2 ⟨mem_univ _, hx⟩
  have hdis : ∀ y, (S.G a).Adj x y → ¬ (S.G d).Adj x y := fun y h1 h2 =>
    sac_disjoint hS.free hxS h1 h2
  let Z : Finset (Fin m) := univ.filter fun y => ¬ (S.G a).Adj x y ∧ ¬ (S.G d).Adj x y
  have hcount : Z.card + dg (S.G a) x + dg (S.G d) x = m := by
    have : (univ : Finset (Fin m)).card = m := by simp
    rw [dg, dg, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    conv_rhs => rw [← this, card_eq_sum_ones]
    refine sum_congr rfl fun y _ => ?_
    have := hdis y
    split_ifs <;> simp_all
  have hdg : ∀ b, (dg (S.G b) x : ℝ) + miss (S.G b) (c b) x + dev (c b) (c b x) = m / 2 := by
    intro b
    have h1 := dg_add_miss (S.G b) (c b) (hc b) x
    rw [Fintype.card_fin] at h1
    have h2 : (dg (S.G b) x + miss (S.G b) (c b) x + sz (c b) (c b x) : ℝ) = m := by
      exact_mod_cast h1
    rw [dev, Fintype.card_fin]; push_cast; linarith
  have hmiss : miss (S.G a) (c a) x + miss (S.G d) (c d) x ≤ S.wx c x := by
    rw [wx, ← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.2 ⟨had.symm, mem_univ d⟩)]
    omega
  have hmiss' : (miss (S.G a) (c a) x : ℝ) + miss (S.G d) (c d) x ≤ S.wx c x := by
    exact_mod_cast hmiss
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hdev : ∀ b, dev (c b) (c b x) ≤ 3 / 2 * s ^ 2 := by
    intro b
    refine le_of_sq_le_sq ((abs_dev_two_le hS hs hc b _).trans ?_) (by positivity)
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ s) 3]
  refine ⟨Z, ?_, ?_⟩
  · have h1 : (Z.card : ℝ) + dg (S.G a) x + dg (S.G d) x = m := by exact_mod_cast hcount
    have := hdg a; have := hdg d; have := hdev a; have := hdev d
    have := hS.wx_le_two hs hm hc x
    linarith
  · have key : ∀ y ∉ Z, y ∉ S.marked c → (c a y = c a x ↔ c d y ≠ c d x) := by
      intro y hy hyX
      have hw : S.wx c y = 0 := by
        by_contra h; exact hyX (mem_filter.2 ⟨mem_univ _, Or.inl h⟩)
      simp only [Z, mem_filter, mem_univ, true_and, not_and_or, not_not] at hy
      constructor
      · intro h1 h2
        rcases hy with h | h
        · exact hc a _ _ h h1.symm
        · exact hc d _ _ h h2.symm
      · intro h1
        by_contra h2
        exact hdis y ((adj_of_wx hw a h2).symm) ((adj_of_wx hw d h1).symm)
    intro y hy z hz hyX hzX
    have h1 := key y hy hyX
    have h2 := key z hz hzX
    generalize c a y = p1 at *; generalize c a z = p2 at *; generalize c a x = p3 at *
    generalize c d y = p4 at *; generalize c d z = p5 at *; generalize c d x = p6 at *
    omega

theorem exists_aligned (hS : S.Ext 2) (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m)
    {c : Fin s → Fin m → Fin 2} (hc : S.Proper c) (a : Fin s) :
    ∃ y z, y ∉ S.marked c ∧ z ∉ S.marked c ∧ ∀ d, S.Gam.Reachable a d → c d y ≠ c d z := by
  let Good : Finset (Fin s) → Prop := fun T => a ∈ T ∧ ∃ Z : Finset (Fin m),
    (Z.card : ℝ) ≤ 7 * s ^ 2 * (T.card - 1) ∧ ∀ y ∉ Z, ∀ z ∉ Z, y ∉ S.marked c →
      z ∉ S.marked c → ∀ d ∈ T, (c a y = c a z ↔ c d y = c d z)
  have h0 : Good {a} := ⟨by simp, ∅, by simp, by
    intro y _ z _ _ _ d hd; rw [mem_singleton.1 hd]⟩
  obtain ⟨T, hT, hmax⟩ := (univ.filter Good).exists_max_image card ⟨{a}, by simp [h0]⟩
  obtain ⟨haT, Z, hZ, hal⟩ := (mem_filter.1 hT).2
  have hclosed : ∀ d ∈ T, ∀ e, S.Gam.Adj d e → e ∈ T := by
    intro d hd e he
    by_contra heT
    obtain ⟨Z', hZ', hal'⟩ := step hS hs hm hc he
    have : Good (insert e T) := by
      refine ⟨mem_insert_of_mem haT, Z ∪ Z', ?_, ?_⟩
      · rw [card_insert_of_notMem heT]
        have h1 : ((Z ∪ Z').card : ℝ) ≤ Z.card + Z'.card := by exact_mod_cast card_union_le _ _
        push_cast; linarith
      · intro y hy z hz hyX hzX b hb
        simp only [mem_union, not_or] at hy hz
        rcases mem_insert.1 hb with rfl | hb
        · exact (hal y hy.1 z hz.1 hyX hzX d hd).trans (hal' y hy.2 z hz.2 hyX hzX)
        · exact hal y hy.1 z hz.1 hyX hzX b hb
    have := hmax _ (mem_filter.2 ⟨mem_univ _, this⟩)
    rw [card_insert_of_notMem heT] at this
    omega
  have hreach : ∀ d, S.Gam.Reachable a d → d ∈ T := by
    intro d hd
    obtain ⟨p⟩ := hd
    have : ∀ u v (p : S.Gam.Walk u v), u ∈ T → v ∈ T := by
      intro u v p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hu => ih (hclosed _ hu _ h)
    exact this _ _ p haT
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hm' : (100 * s ^ 3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs3 : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs'
  have hTs : (T.card : ℝ) ≤ s := by
    have := card_le_univ T
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have hbad : ((Z ∪ S.marked c).card : ℝ) ≤ 13 * s ^ 3 := by
    have h1 : ((Z ∪ S.marked c).card : ℝ) ≤ Z.card + (S.marked c).card := by
      exact_mod_cast card_union_le _ _
    have h2 := card_marked_le hS hs hc
    have h3 : 7 * (s : ℝ) ^ 2 * (T.card - 1) ≤ 7 * s ^ 2 * s := by gcongr; linarith
    nlinarith
  have hpick : ∀ j, ∃ y, c a y = j ∧ y ∉ Z ∧ y ∉ S.marked c := by
    intro j
    have h1 : ((Z ∪ S.marked c).card : ℝ) < (univ.filter fun y => c a y = j).card := by
      have h2 := abs_dev_two_le hS hs hc a j
      have h3 : -(3 / 2 * (s : ℝ) ^ 2) ≤ dev (c a) j := by
        refine neg_le_of_neg_le (le_of_sq_le_sq ?_ (by positivity))
        rw [neg_sq]
        refine h2.trans ?_
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ s) 3]
      rw [dev, sz, Fintype.card_fin] at h3
      push_cast at h3
      have h4 : (s : ℝ) ^ 2 ≤ s ^ 3 := by nlinarith [sq_nonneg (s : ℝ)]
      linarith
    obtain ⟨y, hy, hyZ⟩ := exists_mem_notMem_of_card_lt_card (by exact_mod_cast h1 :
      (Z ∪ S.marked c).card < (univ.filter fun y => c a y = j).card)
    simp only [mem_union, not_or] at hyZ
    exact ⟨y, (mem_filter.1 hy).2, hyZ⟩
  obtain ⟨y, hy, hyZ, hyX⟩ := hpick 0
  obtain ⟨z, hz, hzZ, hzX⟩ := hpick 1
  refine ⟨y, z, hyX, hzX, fun d hd h => ?_⟩
  have := (hal y hyZ z hzZ hyX hzX d (hreach d hd)).2 h
  rw [hy, hz] at this
  exact absurd this (by decide)

/-- One pair of opposite ordinary vertices for each center, constant on components. -/
theorem exists_pairs (hS : S.Ext 2) (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m) :
    ∃ y z : Fin s → Fin m, (∀ x a d, (S.D x).Adj a d → y a = y d ∧ z a = z d) ∧
      (∀ a, S.D (y a) = ⊥ ∧ S.D (z a) = ⊥) ∧
      ∀ a, (S.G a).Adj (y a) (z a) ∧ dg (S.G a) (y a) + dg (S.G a) (z a) = m := by
  obtain ⟨c, hc⟩ := hS.exists_proper_two hs hm
  choose y z hy hz hyz using exists_aligned hS hs hm hc
  let r : Fin s → Fin s := fun a => (S.Gam.connectedComponentMk a).out
  have hr : ∀ a, S.Gam.Reachable (r a) a := fun a =>
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
  have hun : ∀ x, x ∉ S.marked c → S.wx c x = 0 ∧ S.D x = ⊥ := by
    intro x hx
    simpa [marked, not_or] using hx
  refine ⟨fun a => y (r a), fun a => z (r a), ?_, ?_, ?_⟩
  · intro x a d h
    have : S.Gam.connectedComponentMk a = S.Gam.connectedComponentMk d :=
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨x, h⟩)
    simp only [r, this, and_self]
  · exact fun a => ⟨(hun _ (hy _)).2, (hun _ (hz _)).2⟩
  · intro a
    have hne := hyz (r a) a (hr a)
    have h1 := (hun _ (hy (r a))).1
    have h2 := (hun _ (hz (r a))).1
    refine ⟨adj_of_wx h1 a hne, ?_⟩
    have h3 := dg_add_miss (S.G a) (c a) (hc a) (y (r a))
    have h4 := dg_add_miss (S.G a) (c a) (hc a) (z (r a))
    have h5 := miss_le_wx (S := S) c a (y (r a))
    have h6 := miss_le_wx (S := S) c a (z (r a))
    have h7 := sum_sz (c a)
    rw [Fin.sum_univ_two] at h7
    rw [Fintype.card_fin] at h3 h4 h7
    generalize c a (y (r a)) = i at *
    generalize c a (z (r a)) = j at *
    fin_cases i <;> fin_cases j <;> simp_all <;> omega

/-- Edges of a graph on `V ⊕ Fin 2` whose last two vertices are adjacent. -/
theorem ne_sum_two {V : Type*} [Fintype V] (G : SimpleGraph (V ⊕ Fin 2))
    (h : G.Adj (.inr 0) (.inr 1)) : ne G + 1 =
      ne (G.comap Sum.inl) + dg G (.inr 0) + dg G (.inr 1) := by
  have h1 := two_mul_ne_sum G
  have h2 : ne (G.comap Sum.inr) = 1 := by
    have := two_mul_ne_of (G.comap (Sum.inr : Fin 2 → V ⊕ Fin 2))
      (fun x y => G.Adj (.inr x) (.inr y)) fun _ _ => Iff.rfl
    simp only [Fin.sum_univ_two, h, h.symm, SimpleGraph.irrefl, ite_true, ite_false] at this
    omega
  have h3 : ∀ i, dg G (.inr i) = ∑ x, (if G.Adj (.inl x) (.inr i) then 1 else 0) + 1 := by
    intro i
    rw [dg, Fintype.sum_sum_type]
    congr 1
    · exact sum_congr rfl fun x _ => by simp only [G.adj_comm]
    · rw [Fin.sum_univ_two]; fin_cases i <;> simp [h, h.symm]
  simp only [Fin.sum_univ_two, sum_add_distrib] at h1
  rw [h3, h3]
  omega

theorem E_add_two_ge (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m) : E s 2 m + s * (m + 1) ≤ E s 2 (m + 2) := by
  have hm2 : 100 * s ^ 2 ≤ m := le_trans (by
    rw [pow_succ s 2]; nlinarith [Nat.zero_le (s ^ 2)]) hm
  obtain ⟨S, hfree, hval⟩ := exists_sys hs le_rfl hm2
  have hS : S.Ext 2 := ⟨hfree, hval⟩
  obtain ⟨y, z, hcomp, hD, hG⟩ := exists_pairs hS hs hm
  let f : Fin s → Fin m ⊕ Fin 2 → Fin m := fun a => Sum.elim id ![y a, z a]
  have hf : ∀ x a d, (S.D x).Adj a d → f a = f d := by
    intro x a d h
    simp only [f, (hcomp x a d h).1, (hcomp x a d h).2]
  let T := S.pullF f hf
  have h1 := T.val_le_E' (m := m + 2) (by norm_num) (free_pullF (by norm_num) hfree f hf)
    (Fintype.card_fin s) (by simp)
  refine le_trans (le_of_eq ?_) h1
  have hGa : ∀ a, ne (T.G a) = ne (S.G a) + (m + 1) := by
    intro a
    have h2 := ne_sum_two (T.G a) (hG a).1
    have h3 : ∀ i, dg (T.G a) (.inr i) = dg (S.G a) (![y a, z a] i) + 1 := by
      intro i
      have e : dg (T.G a) (.inr i) = ∑ x, (if (S.G a).Adj (![y a, z a] i) x then 1 else 0) +
          ∑ j, if (S.G a).Adj (![y a, z a] i) (![y a, z a] j) then 1 else 0 := by
        rw [dg, Fintype.sum_sum_type]; rfl
      rw [e]
      congr 1
      rw [Fin.sum_univ_two]; fin_cases i <;> simp [(hG a).1, (hG a).1.symm]
    have h4 : (T.G a).comap Sum.inl = S.G a := rfl
    rw [h3, h3, h4] at h2
    have h5 := (hG a).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    omega
  have hDx : ∑ x, ne (T.D x) = ∑ x, ne (S.D x) := by
    rw [Fintype.sum_sum_type]
    have h2 : ∀ i, ne (T.D (.inr i)) = 0 := by
      intro i
      have : T.D (.inr i) = ⊥ := by
        ext a d
        have : (T.D (.inr i)).Adj a d ↔ (S.D (![y a, z a] i)).Adj a d := Iff.rfl
        rw [this]
        fin_cases i <;> simp [(hD a).1, (hD a).2]
      rw [this]; simp [ne]
    simp only [h2, sum_const_zero, add_zero]
    rfl
  rw [← hval, val, val, sum_congr rfl fun a _ => hGa a, sum_add_distrib, hDx]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  change _ = _ + S.C.card
  ring

theorem exists_equiv_pair {n : ℕ} {u v : Fin (n + 2)} (h : u ≠ v) :
    ∃ g : Fin n ⊕ Fin 2 ≃ Fin (n + 2), g (.inr 0) = u ∧ g (.inr 1) = v := by
  let e : Fin n ⊕ Fin 2 ≃ Fin (n + 2) := finSumFinEquiv
  have he : e (.inr 0) ≠ e (.inr 1) := fun h => by simpa using e.injective h
  let g1 := e.trans (Equiv.swap (e (.inr 0)) u)
  have h1 : g1 (.inr 0) = u := by simp [g1]
  have h2 : g1 (.inr 1) ≠ u := by
    rw [← h1]; exact fun h => by simpa using g1.injective h
  refine ⟨g1.trans (Equiv.swap (g1 (.inr 1)) v), ?_, ?_⟩
  · rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne h2.symm h]
  · simp

theorem E_add_two_le (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m) : E s 2 (m + 2) ≤ E s 2 m + s * (m + 1) := by
  have hm2 : 100 * s ^ 2 ≤ m := le_trans (by
    rw [pow_succ s 2]; nlinarith [Nat.zero_le (s ^ 2)]) hm
  obtain ⟨S, hfree, hval⟩ := exists_sys (m := m + 2) hs le_rfl (by omega)
  have hS : S.Ext 2 := ⟨hfree, hval⟩
  obtain ⟨y, z, hcomp, hD, hG⟩ := exists_pairs hS hs (by omega)
  have hequiv : ∀ p : Fin (m + 2) × Fin (m + 2), ∃ g : Fin m ⊕ Fin 2 ≃ Fin (m + 2), p.1 ≠ p.2 →
      g (.inr 0) = p.1 ∧ g (.inr 1) = p.2 := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨finSumFinEquiv, fun h => absurd hp h⟩
    · obtain ⟨g, hg⟩ := exists_equiv_pair hp
      exact ⟨g, fun _ => hg⟩
  choose g hg using hequiv
  let f : Fin s → Fin m → Fin (m + 2) := fun a x => g (y a, z a) (.inl x)
  have hf : ∀ x a d, (S.D x).Adj a d → f a = f d := by
    intro x a d h
    simp only [f, (hcomp x a d h).1, (hcomp x a d h).2]
  let T := S.pullF f hf
  have h1 := T.val_le_E' (by norm_num) (free_pullF (by norm_num) hfree f hf)
    (Fintype.card_fin s) (Fintype.card_fin m)
  have hgy : ∀ a, g (y a, z a) (.inr 0) = y a ∧ g (y a, z a) (.inr 1) = z a := fun a =>
    hg (y a, z a) (hG a).1.ne
  have hGa : ∀ a, ne (S.G a) = ne (T.G a) + (m + 1) := by
    intro a
    have h2 := ne_sum_two ((S.G a).comap (g (y a, z a))) (by
      simp only [SimpleGraph.comap_adj, hgy a, (hG a).1])
    rw [ne_comap_equiv] at h2
    have h3 : ∀ i, dg ((S.G a).comap (g (y a, z a))) i = dg (S.G a) (g (y a, z a) i) := by
      intro i
      rw [dg, dg, ← (g (y a, z a)).sum_comp]; rfl
    have h4 : ((S.G a).comap (g (y a, z a))).comap Sum.inl = T.G a := rfl
    rw [h3, h3, h4, (hgy a).1, (hgy a).2] at h2
    have h5 := (hG a).2
    omega
  have hDx : ∑ x, ne (S.D x) = ∑ x, ne (T.D x) := by
    have h2 : 2 * ∑ x, ne (S.D x) = 2 * ∑ x, ne (T.D x) := by
      simp_rw [mul_sum, two_mul_ne]
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin m)))]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin m)))]
      refine sum_congr rfl fun d _ => ?_
      rw [← (g (y a, z a)).sum_comp, Fintype.sum_sum_type]
      simp only [Fin.sum_univ_two, hgy a, hD a, SimpleGraph.bot_adj, ite_false, add_zero]
      rfl
    omega
  rw [← hval, val, sum_congr rfl fun a _ => hGa a, sum_add_distrib, hDx]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : T.val = ∑ a, ne (T.G a) + ∑ x, ne (T.D x) + S.C.card := rfl
  omega

/-- The recursion behind (15). -/
theorem E_add_two (hs : 1 ≤ s) (hm : 100 * s ^ 3 ≤ m) : E s 2 (m + 2) = E s 2 m + s * (m + 1) :=
  le_antisymm (E_add_two_le hs hm) (E_add_two_ge hs hm)

end Sys

end FullStarMatching
