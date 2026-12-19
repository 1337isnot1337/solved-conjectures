import Conjectures.OrientedTreeGP
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-! # General position via minimum-cost assignment

A directed walk in a tree cannot backtrack, so the relation governing
general position is precisely the order given by reachability. For this
order solve an integral assignment problem with costs 0 (strict ascent),
1 (fixed point) and 2 (other move). Tight diagonal entries form a general
position set. Cutting a tight permutation at non-ascending moves gives
the matching partition. The assignment argument uses only finite Hall.
-/

noncomputable section
open scoped Classical
open Finset Relation

namespace Prove2MeOrientedTreeGP

variable {V : Type*} {G : SimpleGraph V} {E : V → V → Prop} {x y z : V} {m n : ℕ}

private lemma walk_zero : Walk E x y 0 ↔ x = y := by
  constructor
  · rintro ⟨w, hx, hy, _⟩
    exact hx.symm.trans hy
  · rintro rfl
    exact ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩

private lemma walk_succ : Walk E x y (n+1) ↔ ∃ z, E x z ∧ Walk E z y n := by
  constructor
  · rintro ⟨w, rfl, hy, h⟩
    refine ⟨_, h 0, fun i => w i.succ, rfl, hy, ?_⟩
    exact fun i => h i.succ
  · rintro ⟨z, hx, w, hw, hy, h⟩
    refine ⟨Fin.cons x w, by simp, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hy
    · intro i
      cases i using Fin.cases with
      | zero => simpa [hw] using hx
      | succ j => simpa only [← Fin.succ_castSucc, Fin.cons_succ] using h j

private lemma join_walk (a : Walk E x y m) (b : Walk E y z n) : Walk E x z (m+n) := by
  induction m generalizing x with
  | zero => obtain rfl := walk_zero.mp a; simpa using b
  | succ m ih =>
    obtain ⟨v, h, hv⟩ := walk_succ.mp a
    rw [Nat.succ_add, walk_succ]
    exact ⟨v, h, ih hv⟩

private lemma reach_refl (x : V) : Reach E x x := ⟨0, walk_zero.mpr rfl⟩

private lemma reach_trans (a : Reach E x y) (b : Reach E y z) : Reach E x z := by
  obtain ⟨_, ha⟩ := a
  obtain ⟨_, hb⟩ := b
  exact ⟨_, join_walk ha hb⟩

private def Oriented (E : V → V → Prop) : {u v : V} → G.Walk u v → Prop
  | _, _, .nil => True
  | x, _, .cons (v := y) _ p => E x y ∧ Oriented E p

private lemma to_graph (hE : Orientation G E) (a : Walk E x y n) :
    ∃ p : G.Walk x y, Oriented E p ∧ p.length = n := by
  induction n generalizing x with
  | zero =>
    obtain rfl := walk_zero.mp a
    exact ⟨.nil, trivial, rfl⟩
  | succ n ih =>
    obtain ⟨v, h, hv⟩ := walk_succ.mp a
    obtain ⟨p, hp, hn⟩ := ih hv
    exact ⟨.cons ((hE x v).1.mpr (.inl h)) p, ⟨h, hp⟩, by simp [hn]⟩

private lemma path_of_oriented (hG : G.IsTree) (hE : Orientation G E)
    (p : G.Walk x y) (h : Oriented E p) : p.IsPath := by
  rw [hG.isAcyclic.isPath_iff_isChain]
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have hp := ih h.2
    cases p with
    | nil => simp
    | @cons _ t _ f q =>
      rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons,
        List.isChain_cons_cons]
      refine ⟨?_, hp⟩
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact e.ne rfl
      · exact (hE _ _).2 ⟨h.1, h.2.1⟩

private lemma unique_length (hG : G.IsTree) (hE : Orientation G E)
    (a : Walk E x y m) (b : Walk E x y n) : m = n := by
  obtain ⟨p, hp, rfl⟩ := to_graph hE a
  obtain ⟨q, hq, rfl⟩ := to_graph hE b
  exact congrArg SimpleGraph.Walk.length ((hG.existsUnique_path x y).unique
    (path_of_oriented hG hE p hp) (path_of_oriented hG hE q hq))

private lemma reach_antisymm (hG : G.IsTree) (hE : Orientation G E)
    (a : Reach E x y) (b : Reach E y x) : x = y := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  have h := unique_length hG hE (join_walk hi hj) (walk_zero.mpr rfl)
  have : i = 0 := by omega
  exact walk_zero.mp (this ▸ hi)

private lemma cap (hG : G.IsTree) (hE : Orientation G E)
    {S B : Finset V} (hS : IsGP E S)
    (hB : ∀ u ∈ B, ∀ v ∈ B, Reach E u v ∨ Reach E v u) :
    (S ∩ B).card ≤ 2 := by
  have forbid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      Reach E a b → Reach E b c → False := by
    rintro a ha b hb c hc ab ac bc ⟨i, hi⟩ ⟨j, hj⟩
    exact hS a ha b hb c hc ab ac bc ⟨i, j, hi, hj,
      fun _ hl => (unique_length hG hE (join_walk hi hj) hl).le⟩
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp h
  obtain ⟨sa, ba⟩ := mem_inter.mp ha
  obtain ⟨sb, bb⟩ := mem_inter.mp hb
  obtain ⟨sc, bc'⟩ := mem_inter.mp hc
  rcases hB a ba b bb with h | h
  · rcases hB b bb c bc' with g | g
    · exact forbid a sa b sb c sc ab ac bc h g
    rcases hB a ba c bc' with f | f
    · exact forbid a sa c sc b sb ac ab bc.symm f g
    · exact forbid c sc a sa b sb ac.symm bc.symm ab f h
  · rcases hB a ba c bc' with g | g
    · exact forbid b sb a sa c sc ab.symm bc ac h g
    rcases hB b bb c bc' with f | f
    · exact forbid b sb c sc a sa bc ab.symm ac.symm f g
    · exact forbid c sc b sb a sa bc.symm ac.symm ab.symm f h

variable [Fintype V]

private lemma gp_le (hG : G.IsTree) (hE : Orientation G E)
    {P : Finset (Finset V)} (hP : ChainPartition E P) :
    gp E ≤ ∑ B ∈ P, min 2 B.card := by
  refine csSup_le ?_ ?_
  · exact ⟨0, ∅, by simp [IsGP], rfl⟩
  rintro _ ⟨S, hS, rfl⟩
  have inc : S ⊆ P.biUnion (fun B => S ∩ B) := by
    intro a ha
    obtain ⟨B, ⟨hB, hab⟩, _⟩ := hP.1 a
    exact mem_biUnion.mpr ⟨B, hB, mem_inter.mpr ⟨ha, hab⟩⟩
  refine (card_le_card inc).trans (card_biUnion_le.trans (sum_le_sum ?_))
  exact fun B hB => le_min (cap hG hE hS (hP.2 B hB).2) (card_le_card inter_subset_right)

private def price (E : V → V → Prop) (x y : V) : ℤ :=
  if x = y then 1 else if Reach E x y then 0 else 2

omit [Fintype V] in
private lemma price_nonneg (x y : V) : 0 ≤ price E x y := by
  unfold price
  split_ifs <;> norm_num

/-- Integral assignment duality in the form used here. A deficient Hall set
of rows admits a unit increase paid for only by its tight neighbor columns. -/
private lemma optimal (E : V → V → Prop) :
    ∃ (u v : V → ℤ) (p : Equiv.Perm V),
      (∀ x y, u x + v y ≤ price E x y) ∧ ∀ x, u x + v (p x) = price E x (p x) := by
  let obj (u v : V → ℤ) := ∑ x, (u x + v x)
  let feasible (k : ℤ) := ∃ u v : V → ℤ, (∀ x y, u x + v y ≤ price E x y) ∧ obj u v = k
  have bound : ∃ b : ℤ, ∀ z, feasible z → z ≤ b := by
    refine ⟨∑ x, price E x x, ?_⟩
    rintro _ ⟨u, v, h, rfl⟩
    exact sum_le_sum fun x _ => h x x
  have init : ∃ z, feasible z :=
    ⟨_, fun _ => 0, fun _ => 0, fun x y => by simpa using (price_nonneg (E := E) x y), rfl⟩
  obtain ⟨_, ⟨u, v, h, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd bound init
  let t (x : V) := univ.filter fun y => u x + v y = price E x y
  have hall : ∀ A : Finset V, A.card ≤ (A.biUnion t).card := by
    intro A
    let B := A.biUnion t
    let d (C : Finset V) (x : V) : ℤ := if x ∈ C then 1 else 0
    let u' := fun x => u x + d A x
    let v' := fun y => v y - d B y
    have ok : ∀ x y, u' x + v' y ≤ price E x y := by
      intro x y
      have le := h x y
      have mem : x ∈ A → u x + v y = price E x y → y ∈ B :=
        fun hx he => mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, he⟩⟩
      dsimp [u', v', d]
      split_ifs with hx hy hy
      · omega
      · have ne := mt (mem hx) hy
        omega
      · omega
      · omega
    have improve : obj u' v' = obj u v + A.card - B.card := by
      have delta (C : Finset V) : ∑ x, d C x = C.card := by
        simp [d]
      unfold obj
      calc
        _ = ∑ x, (u x + v x + d A x - d B x) := by
          apply sum_congr rfl
          intro x _
          dsimp [u', v']
          ring
        _ = _ := by rw [sum_sub_distrib, sum_add_distrib, delta, delta]
    have upper := hmax _ ⟨u', v', ok, rfl⟩
    change A.card ≤ B.card
    omega
  obtain ⟨f, hf, tight⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨u, v, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), h,
    fun x => (mem_filter.mp (tight x)).2⟩

private lemma diagonal {u v : V → ℤ} {p : Equiv.Perm V}
    (h : ∀ x y, u x + v y ≤ price E x y) (tight : ∀ x, u x + v (p x) = price E x (p x)) :
    ∑ x, price E x (p x) ≤ (gp E : ℤ) := by
  let S := univ.filter fun x => u x + v x = 1
  have good : IsGP E S := by
    rintro a ha b hb c hc ab _ bc ⟨_, _, h₁, h₂, _⟩
    have A := (mem_filter.mp ha).2
    have B := (mem_filter.mp hb).2
    have C := (mem_filter.mp hc).2
    have hab := h a b
    have hbc := h b c
    have hca := h c a
    have r : Reach E a b := ⟨_, h₁⟩
    have s : Reach E b c := ⟨_, h₂⟩
    simp only [price, ab, bc, r, s, ↓reduceIte] at hab hbc
    unfold price at hca
    split_ifs at hca <;> omega
  have size : S.card ≤ gp E := by
    apply le_csSup _ (show S.card ∈ {n | ∃ T : Finset V, IsGP E T ∧ n=T.card}
      from ⟨S, good, rfl⟩)
    refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨T, _, rfl⟩
    exact card_le_univ T
  calc
    ∑ x, price E x (p x) = ∑ x, (u x + v x) := by
      simp_rw [← tight]
      rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p v]
    _ ≤ ∑ x, (if u x + v x = 1 then 1 else 0 : ℤ) := by
      refine sum_le_sum fun x _ => ?_
      have le := h x x
      simp only [price, ↓reduceIte] at le
      split <;> omega
    _ = (S.card : ℤ) := by simp only [S, sum_boole]
    _ ≤ _ := by exact_mod_cast size

private def rise (E : V → V → Prop) (p : Equiv.Perm V) (x y : V) : Prop :=
  p x = y ∧ x ≠ y ∧ Reach E x y

omit [Fintype V] in
private lemma connected_rise {p : Equiv.Perm V} (h : ReflTransGen (rise E p) x y) :
    Reach E x y := by
  induction h with
  | refl => exact reach_refl _
  | tail _ h ih => exact reach_trans ih h.2.2

omit [Fintype V] in
private lemma comparable {p : Equiv.Perm V} (a : ReflTransGen (rise E p) x z)
    (b : ReflTransGen (rise E p) y z) : Reach E x y ∨ Reach E y x := by
  induction a generalizing y with
  | refl => exact .inr (connected_rise b)
  | @tail u v prev step ih =>
    rcases b.cases_tail with rfl | ⟨w, bw, hw⟩
    · exact .inl (connected_rise (prev.tail step))
    have eq : w = u := p.injective (hw.1.trans step.1.symm)
    subst w
    exact ih bw

private lemma end_exists (hG : G.IsTree) (hE : Orientation G E) (p : Equiv.Perm V) (x : V) :
    ∃ y, ReflTransGen (rise E p) x y ∧ ¬ rise E p y (p y) := by
  let pred (z : V) := univ.filter fun a => Reach E a z
  let R := univ.filter (ReflTransGen (rise E p) x)
  have ne : R.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, .refl⟩⟩
  obtain ⟨y, hy, hmax⟩ := exists_max_image R (fun z => (pred z).card) ne
  have path := (mem_filter.mp hy).2
  refine ⟨y, path, fun step => ?_⟩
  have h := hmax (p y) (mem_filter.mpr ⟨mem_univ _, path.tail step⟩)
  apply (not_lt_of_ge h)
  apply card_lt_card
  constructor
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, reach_trans (mem_filter.mp ha).2 step.2.2⟩
  · intro sub
    have hp : p y ∈ pred (p y) := mem_filter.mpr ⟨mem_univ _, reach_refl _⟩
    exact step.2.1 (reach_antisymm hG hE step.2.2 (mem_filter.mp (sub hp)).2)

private lemma split_cycles (hG : G.IsTree) (hE : Orientation G E) (p : Equiv.Perm V) :
    ∃ P : Finset (Finset V), ChainPartition E P ∧
      ((∑ B ∈ P, min 2 B.card : ℕ) : ℤ) ≤ ∑ x, price E x (p x) := by
  choose t ht stop using end_exists hG hE p
  let Q := univ.image t
  let block (y : V) := univ.filter fun x => t x = y
  have mem (x y : V) : x ∈ block y ↔ t x = y := by simp [block]
  have terminal (y : V) (hy : y ∈ Q) : ¬ rise E p y (p y) := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact stop x
  have self (y : V) (hy : y ∈ Q) : y ∈ block y := by
    apply (mem y y).mpr
    rcases (ht y).cases_head with h | ⟨z, hz, _⟩
    · exact h.symm
    · exact (terminal y hy (hz.1.symm ▸ hz)).elim
  refine ⟨Q.image block, ⟨?_, ?_⟩, ?_⟩
  · intro x
    have hx : t x ∈ Q := mem_image_of_mem _ (mem_univ x)
    refine ⟨block (t x), ⟨mem_image_of_mem _ hx, (mem _ _).mpr rfl⟩, ?_⟩
    rintro B ⟨hB, hxB⟩
    obtain ⟨y, _, rfl⟩ := mem_image.mp hB
    rw [(mem x y).mp hxB]
  · intro B hB
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
    refine ⟨⟨y, self y hy⟩, ?_⟩
    intro a ha b hb
    have h : t a = t b := ((mem a y).mp ha).trans ((mem b y).mp hb).symm
    exact comparable (h ▸ ht a : ReflTransGen (rise E p) a (t b)) (ht b)
  · have charge (y : V) (hy : y ∈ Q) :
        (min 2 (block y).card : ℕ) ≤ (price E y (p y) : ℤ) := by
      by_cases fix : y = p y
      · have small : block y ⊆ {y} := by
          intro x hx
          have path : ReflTransGen (rise E p) x y := (mem x y).mp hx ▸ ht x
          rcases path.cases_tail with h | ⟨z, _, hz⟩
          · exact mem_singleton.mpr h.symm
          · exact (hz.2.1 (p.injective (hz.1.trans fix))).elim
        have le := card_le_card small
        rw [card_singleton] at le
        simp only [price, ite_eq_left fix]
        omega
      · have n : ¬ Reach E y (p y) := fun r => terminal y hy ⟨rfl, fix, r⟩
        simp only [price, ite_eq_right fix, ite_eq_right n]
        omega
    calc
      _ ≤ ((∑ y ∈ Q, min 2 (block y).card : ℕ) : ℤ) := by
        exact_mod_cast (sum_image_le_of_nonneg
          (s := Q) (g := block) (f := fun B => min 2 B.card) fun _ _ => Nat.zero_le _)
      _ ≤ ∑ y ∈ Q, price E y (p y) := by
        rw [Nat.cast_sum]
        exact sum_le_sum charge
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => price_nonneg _ _

/-- The general position number is the least sum of chain sizes truncated at two. -/
theorem minimum_chain_partition (G : SimpleGraph V) (hG : G.IsTree)
    (E : V → V → Prop) (hE : Orientation G E) :
    IsLeast {c | ∃ P : Finset (Finset V), ChainPartition E P ∧ c=∑ B ∈ P, min 2 B.card} (gp E) := by
  constructor
  · obtain ⟨u, v, p, h, tight⟩ := optimal E
    obtain ⟨P, hP, small⟩ := split_cycles hG hE p
    exact ⟨P, hP, le_antisymm (gp_le hG hE hP) (by exact_mod_cast small.trans (diagonal h tight))⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact gp_le hG hE hP

end Prove2MeOrientedTreeGP
