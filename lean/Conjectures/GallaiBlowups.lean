/-
Path decompositions of uniform independent blow-ups, after
`results/gallai-uniform-independent-blowups/PROOF.md`: simple paths lift for every fibre
size, and a blown-up cycle of length `ℓ` has path number `m + 1` when `ℓ` is even or `m`
is odd.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace GallaiBlowups

open Finset SimpleGraph

variable {V W : Type}

/-- The uniform independent blow-up: every vertex becomes `m` independent vertices. -/
def blowup (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × ZMod m) := G.comap Prod.fst

/-- A partition of the edges of `G` into simple paths indexed by `ι`. Path `i` runs through
`f i 0, …, f i (len i)`. -/
structure PathPartition (G : SimpleGraph V) (ι : Type) where
  len : ι → ℕ
  f : ι → ℕ → V
  pos : ∀ i, 1 ≤ len i
  inj : ∀ i p q, p ≤ len i → q ≤ len i → f i p = f i q → p = q
  adj : ∀ i p, p < len i → G.Adj (f i p) (f i (p + 1))
  cover : ∀ a b, G.Adj a b → ∃ i p, p < len i ∧ s(f i p, f i (p + 1)) = s(a, b)
  unique : ∀ i j p q, p < len i → q < len j →
    s(f i p, f i (p + 1)) = s(f j q, f j (q + 1)) → i = j ∧ p = q

/-- `G` has a partition into `r` simple paths. -/
def HasPaths (G : SimpleGraph V) (r : ℕ) : Prop := Nonempty (PathPartition G (Fin r))

namespace PathPartition

variable {G : SimpleGraph V} {ι κ : Type}

/-- Reindex the paths. -/
def reindex (P : PathPartition G ι) (e : κ ≃ ι) : PathPartition G κ where
  len i := P.len (e i)
  f i := P.f (e i)
  pos i := P.pos _
  inj i := P.inj _
  adj i := P.adj _
  cover a b h := by
    obtain ⟨i, p, hp, he⟩ := P.cover a b h
    exact ⟨e.symm i, p, by simpa using hp, by simpa using he⟩
  unique i j p q hp hq h := by
    obtain ⟨h1, h2⟩ := P.unique _ _ _ _ hp hq h
    exact ⟨e.injective h1, h2⟩

theorem hasPaths [Fintype ι] (P : PathPartition G ι) : HasPaths G (Fintype.card ι) :=
  ⟨P.reindex (Fintype.equivFin ι).symm⟩

/-- Carry a partition along an isomorphism. -/
def map {H : SimpleGraph W} (P : PathPartition G ι) (e : G ≃g H) : PathPartition H ι where
  len := P.len
  f i p := e (P.f i p)
  pos := P.pos
  inj i p q hp hq h := P.inj i p q hp hq (e.injective h)
  adj i p hp := e.map_adj_iff.2 (P.adj i p hp)
  cover a b h := by
    obtain ⟨i, p, hp, he⟩ := P.cover (e.symm a) (e.symm b) (e.symm.map_adj_iff.2 h)
    refine ⟨i, p, hp, ?_⟩
    have := congrArg (Sym2.map e) he
    simpa only [Sym2.map_mk, RelIso.apply_symm_apply] using this
  unique i j p q hp hq h := by
    refine P.unique i j p q hp hq (Sym2.map.injective e.injective ?_)
    simpa only [Sym2.map_mk] using h

/-- Partitions of the parts of an edge partition combine. -/
def glue {K : Type} {G : SimpleGraph V} (H : K → SimpleGraph V) (hle : ∀ k, H k ≤ G)
    (hcover : ∀ a b, G.Adj a b → ∃ k, (H k).Adj a b)
    (hdisj : ∀ k k' a b, (H k).Adj a b → (H k').Adj a b → k = k')
    {ι : K → Type} (P : ∀ k, PathPartition (H k) (ι k)) : PathPartition G (Σ k, ι k) where
  len i := (P i.1).len i.2
  f i := (P i.1).f i.2
  pos i := (P i.1).pos i.2
  inj i := (P i.1).inj i.2
  adj i p hp := hle i.1 ((P i.1).adj i.2 p hp)
  cover a b h := by
    obtain ⟨k, hk⟩ := hcover a b h
    obtain ⟨i, p, hp, he⟩ := (P k).cover a b hk
    exact ⟨⟨k, i⟩, p, hp, he⟩
  unique := by
    rintro ⟨k, i⟩ ⟨k', j⟩ p q hp hq h
    have h1 := (P k).adj i p hp
    have h2 := (P k').adj j q hq
    have h3 : (H k').Adj ((P k).f i p) ((P k).f i (p + 1)) := by
      have : s((P k).f i p, (P k).f i (p + 1)) ∈ (H k').edgeSet := h ▸ h2
      exact this
    obtain rfl := hdisj k k' _ _ h1 h3
    obtain ⟨rfl, rfl⟩ := (P k).unique i j p q hp hq h
    exact ⟨rfl, rfl⟩

end PathPartition

/-! ### The graph of one path -/

/-- The edges of the walk `g 0, …, g n`. -/
def walkGraph (g : ℕ → V) (n : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ i < n, e = s(g i, g (i + 1))}

/-- The sequence `g 0, …, g n` has no repeated vertex. -/
def Simple (g : ℕ → V) (n : ℕ) : Prop := ∀ p q, p ≤ n → q ≤ n → g p = g q → p = q

theorem Simple.ne_succ {g : ℕ → V} {n i : ℕ} (h : Simple g n) (hi : i < n) : g i ≠ g (i + 1) :=
  fun e => by have := h i (i + 1) (by omega) (by omega) e; omega

theorem walkGraph_adj {g : ℕ → V} {n : ℕ} (h : Simple g n) {a b : V} :
    (walkGraph g n).Adj a b ↔ ∃ i < n, s(a, b) = s(g i, g (i + 1)) := by
  simp only [walkGraph, fromEdgeSet_adj]
  refine ⟨fun h => h.1, fun ⟨i, hi, e⟩ => ⟨⟨i, hi, e⟩, ?_⟩⟩
  rintro rfl
  rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h.ne_succ hi (h1.symm.trans h2)
  · exact h.ne_succ hi (h2.symm.trans h1)

/-- The edges of a simple walk determine their positions. -/
theorem Simple.edge_inj {g : ℕ → V} {n i j : ℕ} (h : Simple g n) (hi : i < n) (hj : j < n)
    (e : s(g i, g (i + 1)) = s(g j, g (j + 1))) : i = j := by
  rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h i j (by omega) (by omega) h1
  · have a := h i (j + 1) (by omega) (by omega) h1
    have b := h (i + 1) j (by omega) (by omega) h2
    omega

/-! ### Lifting a path with odd fibres -/

section Odd

variable (g : ℕ → V) (n h : ℕ)

/-- The direction of the zigzag on interface `i`. -/
def sgn (i : ℕ) : ZMod (2 * h + 1) := (-1) ^ i

/-- The label at which the lifted path with initial label `t` enters fibre `i`. -/
def start (t : ZMod (2 * h + 1)) (i : ℕ) : ZMod (2 * h + 1) := t + if i % 2 = 0 then 0 else h

/-- Vertex number `q` on interface `i`. -/
def vert (t : ZMod (2 * h + 1)) (i q : ℕ) : V × ZMod (2 * h + 1) :=
  if q % 2 = 0 then (g i, start h t i - sgn h i * (q / 2 : ℕ))
  else (g (i + 1), start h t i + sgn h i * (q / 2 : ℕ))

/-- The lifted path. -/
def lift (t : ZMod (2 * h + 1)) (p : ℕ) : V × ZMod (2 * h + 1) :=
  vert g h t (p / (2 * h + 1)) (p % (2 * h + 1))

theorem two_mul_add_one_eq_zero : (2 : ZMod (2 * h + 1)) * h + 1 = 0 := by
  have := ZMod.natCast_self (2 * h + 1)
  push_cast at this
  exact this

theorem start_succ (t : ZMod (2 * h + 1)) (i : ℕ) :
    start h t (i + 1) = start h t i + sgn h i * h := by
  have h0 := two_mul_add_one_eq_zero h
  rcases Nat.even_or_odd i with he | ho
  · have h1 : i % 2 = 0 := Nat.even_iff.1 he
    have h2 : (i + 1) % 2 ≠ 0 := by omega
    simp [start, sgn, h1, h2, he.neg_one_pow]
  · have h1 : i % 2 ≠ 0 := by rw [Nat.odd_iff] at ho; omega
    have h2 : (i + 1) % 2 = 0 := by omega
    simp only [start, sgn, ite_eq_right h1, ite_eq_left h2, ho.neg_one_pow]
    ring

/-- The formula for the vertices holds up to the start of the next interface. -/
theorem lift_eq (t : ZMod (2 * h + 1)) (i q : ℕ) (hq : q ≤ 2 * h + 1) :
    lift g h t (i * (2 * h + 1) + q) = vert g h t i q := by
  rcases hq.lt_or_eq with hq | rfl
  · have h1 : (i * (2 * h + 1) + q) / (2 * h + 1) = i := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq, zero_add]
    have h2 : (i * (2 * h + 1) + q) % (2 * h + 1) = q := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
    rw [lift, h1, h2]
  · rw [lift, show i * (2 * h + 1) + (2 * h + 1) = (i + 1) * (2 * h + 1) by ring,
      Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
    have h1 : (2 * h + 1) % 2 = 1 := by omega
    have h2 : (2 * h + 1) / 2 = h := by omega
    simp [vert, h1, h2, start_succ]

/-- The edge at step `q` of interface `i`. -/
theorem lift_edge (t : ZMod (2 * h + 1)) (i q : ℕ) (hq : q < 2 * h + 1) :
    s(lift g h t (i * (2 * h + 1) + q), lift g h t (i * (2 * h + 1) + q + 1)) =
      s((g i, start h t i - sgn h i * ((q + 1) / 2 : ℕ)),
        (g (i + 1), start h t i - sgn h i * ((q + 1) / 2 : ℕ) + sgn h i * q)) := by
  rw [lift_eq g h t i q hq.le, add_assoc, lift_eq g h t i (q + 1) hq]
  obtain ⟨j, rfl | rfl⟩ : ∃ j, q = 2 * j ∨ q = 2 * j + 1 := ⟨q / 2, by omega⟩
  · have e1 : 2 * j % 2 = 0 := by omega
    have e2 : (2 * j + 1) % 2 = 1 := by omega
    have e3 : 2 * j / 2 = j := by omega
    have e4 : (2 * j + 1) / 2 = j := by omega
    simp only [vert, e1, e2, e3, e4, ite_true, one_ne_zero, ite_false]
    refine congrArg _ (congrArg (Prod.mk _) ?_)
    push_cast
    ring
  · have e1 : (2 * j + 1) % 2 = 1 := by omega
    have e2 : (2 * j + 1 + 1) % 2 = 0 := by omega
    have e3 : (2 * j + 1) / 2 = j := by omega
    have e4 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    simp only [vert, e1, e2, e3, e4, ite_true, one_ne_zero, ite_false]
    rw [Sym2.eq_swap]
    refine congrArg _ (congrArg (Prod.mk _) ?_)
    push_cast
    ring

theorem natCast_inj_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m) (e : (a : ZMod m) = b) :
    a = b := by
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

theorem sgn_mul_cancel (i : ℕ) {a b : ZMod (2 * h + 1)} (e : sgn h i * a = sgn h i * b) :
    a = b := by
  have : sgn h i * sgn h i = 1 := by
    rw [sgn, ← mul_pow]; simp
  calc a = (sgn h i * sgn h i) * a := by rw [this, one_mul]
    _ = (sgn h i * sgn h i) * b := by rw [mul_assoc, mul_assoc, e]
    _ = b := by rw [this, one_mul]

variable {g n}

theorem lift_simple (hg : Simple g n) (t : ZMod (2 * h + 1)) :
    Simple (lift g h t) (n * (2 * h + 1)) := by
  intro p p' hp hp' e
  have bound : ∀ p, p ≤ n * (2 * h + 1) →
      p / (2 * h + 1) + (p % (2 * h + 1)) % 2 ≤ n ∧ p / (2 * h + 1) ≤ n := by
    intro p hp
    have hd : p / (2 * h + 1) ≤ n :=
      (Nat.div_le_div_right hp).trans_eq (Nat.mul_div_cancel _ (by omega))
    refine ⟨?_, hd⟩
    rcases hd.lt_or_eq with hd' | hd'
    · have := Nat.mod_lt (p % (2 * h + 1)) (show 0 < 2 by norm_num)
      omega
    · have h1 := Nat.div_add_mod p (2 * h + 1)
      rw [hd', mul_comm] at h1
      omega
  have hm := Nat.mod_lt p (show 0 < 2 * h + 1 by omega)
  have hm' := Nat.mod_lt p' (show 0 < 2 * h + 1 by omega)
  have b := bound p hp
  have b' := bound p' hp'
  have d := Nat.div_add_mod p (2 * h + 1)
  have d' := Nat.div_add_mod p' (2 * h + 1)
  unfold lift at e
  generalize p / (2 * h + 1) = i at *
  generalize p' / (2 * h + 1) = i' at *
  generalize p % (2 * h + 1) = q at *
  generalize p' % (2 * h + 1) = q' at *
  suffices i = i' ∧ q = q' by
    obtain ⟨rfl, rfl⟩ := this
    omega
  -- a vertex which ends interface `i` is not one which starts interface `i + 1`
  have cross : ∀ i q q', q < 2 * h + 1 → q' < 2 * h + 1 → q % 2 = 1 → q' % 2 = 0 →
      start h t i + sgn h i * (q / 2 : ℕ) ≠
        start h t (i + 1) - sgn h (i + 1) * (q' / 2 : ℕ) := by
    intro i q q' hq hq' _ _ e
    have hs : sgn h (i + 1) = - sgn h i := by simp [sgn, pow_succ]
    rw [start_succ, hs] at e
    have : sgn h i * (q / 2 : ℕ) = sgn h i * ((h + q' / 2 : ℕ) : ZMod (2 * h + 1)) := by
      push_cast
      linear_combination e
    have := natCast_inj_of_lt (by omega) (by omega) (sgn_mul_cancel h i this)
    omega
  unfold vert at e
  split_ifs at e with h1 h2 h2 <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e
  · have hi := hg _ _ b.2 b'.2 e1
    subst hi
    have := natCast_inj_of_lt (m := 2 * h + 1) (by omega) (by omega)
      (sgn_mul_cancel h i (sub_right_injective e2))
    omega
  · have hi := hg _ _ b.2 (by omega : i' + 1 ≤ n) e1
    subst hi
    exact absurd e2.symm (cross i' q' q hm' hm (by omega) h1)
  · have hi := hg _ _ (by omega : i + 1 ≤ n) b'.2 e1
    subst hi
    exact absurd e2 (cross i q q' hm hm' (by omega) h2)
  · have hi := hg _ _ (by omega : i + 1 ≤ n) (by omega : i' + 1 ≤ n) e1
    obtain rfl : i = i' := by omega
    have := natCast_inj_of_lt (m := 2 * h + 1) (by omega) (by omega)
      (sgn_mul_cancel h i (add_left_cancel e2))
    omega

/-- A simple path lifts to `m` simple paths partitioning its blow-up, for odd `m`. -/
def liftOdd (hg : Simple g n) (hn : 1 ≤ n) :
    PathPartition (blowup (walkGraph g n) (2 * h + 1)) (ZMod (2 * h + 1)) where
  len _ := n * (2 * h + 1)
  f := lift g h
  pos _ := Nat.mul_pos hn (by omega)
  inj t := lift_simple h hg t
  adj t p hp := by
    have hi : p / (2 * h + 1) < n := (Nat.div_lt_iff_lt_mul (by omega)).2 hp
    have hq := Nat.mod_lt p (show 0 < 2 * h + 1 by omega)
    have e := lift_edge g h t (p / (2 * h + 1)) _ hq
    rw [Nat.div_add_mod' p] at e
    have key : ∀ x y : V × ZMod (2 * h + 1), x.1 = g (p / (2 * h + 1)) →
        y.1 = g (p / (2 * h + 1) + 1) → (blowup (walkGraph g n) (2 * h + 1)).Adj x y :=
      fun x y hx hy => (walkGraph_adj hg).2 ⟨_, hi, by rw [hx, hy]⟩
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key _ _ (by rw [h1]) (by rw [h2])
    · exact (key _ _ (by rw [h2]) (by rw [h1])).symm
  cover := by
    rintro ⟨a, x⟩ ⟨b, y⟩ hab
    -- order the two ends along the path
    have main : ∀ i < n, ∀ x y : ZMod (2 * h + 1), ∃ t p, p < n * (2 * h + 1) ∧
        s(lift g h t p, lift g h t (p + 1)) = s((g i, x), (g (i + 1), y)) := by
      intro i hi x y
      set q := (sgn h i * (y - x)).val with hq
      have hqm : q < 2 * h + 1 := ZMod.val_lt _
      set t := x + sgn h i * ((q + 1) / 2 : ℕ) - (if i % 2 = 0 then 0 else (h : ZMod (2 * h + 1)))
        with ht
      have hx : start h t i - sgn h i * ((q + 1) / 2 : ℕ) = x := by
        simp only [start, ht]; split_ifs <;> push_cast <;> ring
      have hy : sgn h i * (q : ZMod (2 * h + 1)) = y - x := by
        rw [hq, ZMod.natCast_zmod_val, ← mul_assoc,
          show sgn h i * sgn h i = 1 by rw [sgn, ← mul_pow]; simp, one_mul]
      refine ⟨t, i * (2 * h + 1) + q, ?_, ?_⟩
      · have : (i + 1) * (2 * h + 1) ≤ n * (2 * h + 1) := Nat.mul_le_mul_right _ hi
        rw [add_one_mul] at this
        omega
      · rw [lift_edge g h t i q hqm, hx, hy, add_sub_cancel]
    obtain ⟨i, hi, e⟩ := (walkGraph_adj hg).1 hab
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1 h2
      exact main i hi x y
    · simp only at h1 h2
      subst h1 h2
      rw [Sym2.eq_swap]
      exact main i hi y x
  unique t t' p p' hp hp' e := by
    have hi : p / (2 * h + 1) < n := (Nat.div_lt_iff_lt_mul (by omega)).2 hp
    have hi' : p' / (2 * h + 1) < n := (Nat.div_lt_iff_lt_mul (by omega)).2 hp'
    have hq := Nat.mod_lt p (show 0 < 2 * h + 1 by omega)
    have hq' := Nat.mod_lt p' (show 0 < 2 * h + 1 by omega)
    have d := Nat.div_add_mod' p (2 * h + 1)
    have d' := Nat.div_add_mod' p' (2 * h + 1)
    have e1 := lift_edge g h t (p / (2 * h + 1)) _ hq
    have e2 := lift_edge g h t' (p' / (2 * h + 1)) _ hq'
    rw [d] at e1
    rw [d'] at e2
    rw [e1, e2] at e
    generalize p / (2 * h + 1) = i at *
    generalize p' / (2 * h + 1) = i' at *
    generalize p % (2 * h + 1) = q at *
    generalize p' % (2 * h + 1) = q' at *
    have hii : i = i' := by
      refine hg.edge_inj hi hi' ?_
      have := congrArg (Sym2.map Prod.fst) e
      simpa only [Sym2.map_mk] using this
    subst hii
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have a := (Prod.mk.inj h1).2
      have b := (Prod.mk.inj h2).2
      rw [a, add_right_inj] at b
      have hqq := natCast_inj_of_lt hq hq' (sgn_mul_cancel h i b)
      subst hqq
      refine ⟨?_, by omega⟩
      simp only [start] at a
      exact add_right_cancel (sub_left_injective a)
    · exact absurd (Prod.mk.inj h1).1 (hg.ne_succ hi)

end Odd

/-! ### Fibres of size two -/

section Two

variable {g : ℕ → V} {n : ℕ}

/-- The label of vertex number `k` of a piece on interface `i` for copy `c`. A short piece
is one edge at label zero; a long piece visits labels `0, 1, 1, 0`. -/
def twoVert (g : ℕ → V) (c : ZMod 2) (i k : ℕ) : V × ZMod 2 :=
  if (i : ZMod 2) = c then
    if k = 0 then (g i, 0) else (g (i + 1), 0)
  else
    if k = 0 then (g i, 0) else if k = 1 then (g (i + 1), 1)
    else if k = 2 then (g i, 1) else (g (i + 1), 0)

/-- The length of the piece of copy `c` on interface `i`. -/
def twoLen (c : ZMod 2) (i : ℕ) : ℕ := if (i : ZMod 2) = c then 1 else 3

/-- The position at which interface `i` starts. -/
def twoStart (c : ZMod 2) : ℕ → ℕ
  | 0 => 0
  | i + 1 => twoStart c i + twoLen c i

theorem one_le_twoLen (c : ZMod 2) (i : ℕ) : 1 ≤ twoLen c i := by
  unfold twoLen; split_ifs <;> omega

theorem twoStart_mono (c : ZMod 2) : Monotone (twoStart c) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

/-- Every position before the end lies on one interface. -/
theorem exists_interface (c : ZMod 2) (n p : ℕ) (hp : p < twoStart c n) :
    ∃ i k, i < n ∧ k < twoLen c i ∧ p = twoStart c i + k := by
  induction n with
  | zero => simp [twoStart] at hp
  | succ n ih =>
    by_cases h : p < twoStart c n
    · obtain ⟨i, k, hi, hk, e⟩ := ih h
      exact ⟨i, k, by omega, hk, e⟩
    · simp only [twoStart] at hp
      exact ⟨n, p - twoStart c n, by omega, by omega, by omega⟩

/-- The interface and offset of a position. -/
noncomputable def twoPath (g : ℕ → V) (n : ℕ) (c : ZMod 2) (p : ℕ) : V × ZMod 2 :=
  open Classical in
  if h : p < twoStart c n then
    twoVert g c (exists_interface c n p h).choose (exists_interface c n p h).choose_spec.choose
  else (g n, 0)

theorem interface_unique (c : ZMod 2) {i i' k k' : ℕ} (hk : k < twoLen c i)
    (hk' : k' < twoLen c i') (e : twoStart c i + k = twoStart c i' + k') : i = i' ∧ k = k' := by
  have key : ∀ i i' k k', k < twoLen c i → twoStart c i + k = twoStart c i' + k' → i < i' →
      False := by
    intro i i' k k' hk e h
    have := twoStart_mono c (Nat.succ_le_of_lt h)
    simp only [twoStart] at this
    omega
  rcases lt_trichotomy i i' with h | h | h
  · exact (key i i' k k' hk e h).elim
  · subst h; exact ⟨rfl, by omega⟩
  · exact (key i' i k' k hk' e.symm h).elim

theorem twoPath_eq (c : ZMod 2) {i k : ℕ} (hi : i < n) (hk : k ≤ twoLen c i) :
    twoPath g n c (twoStart c i + k) = twoVert g c i k := by
  have inside : ∀ i k, i < n → k < twoLen c i →
      twoPath g n c (twoStart c i + k) = twoVert g c i k := by
    intro i k hi hk
    have hlt : twoStart c i + k < twoStart c n := by
      have := twoStart_mono c (Nat.succ_le_of_lt hi)
      simp only [twoStart] at this
      omega
    rw [twoPath, dite_eq_left hlt]
    have hs := (exists_interface c n _ hlt).choose_spec.choose_spec
    obtain ⟨h1, h2⟩ := interface_unique c hs.2.1 hk hs.2.2.symm
    rw [h2, h1]
  rcases hk.lt_or_eq with hk | rfl
  · exact inside i k hi hk
  have last : twoVert g c i (twoLen c i) = (g (i + 1), 0) := by
    by_cases hc : (i : ZMod 2) = c <;> simp [twoVert, twoLen, hc]
  rw [last, show twoStart c i + twoLen c i = twoStart c (i + 1) from rfl]
  by_cases h : i + 1 < n
  · have := inside (i + 1) 0 h (one_le_twoLen c _)
    rw [add_zero] at this
    rw [this]
    simp [twoVert]
  · obtain rfl : n = i + 1 := by omega
    rw [twoPath, dite_eq_right (lt_irrefl _)]

theorem lt_twoStart (c : ZMod 2) {i k : ℕ} (hi : i < n) (hk : k < twoLen c i) :
    twoStart c i + k < twoStart c n := by
  have := twoStart_mono c (Nat.succ_le_of_lt hi)
  simp only [twoStart] at this
  omega

/-- A simple path lifts to two simple paths partitioning its blow-up with fibres of size
two. -/
noncomputable def liftTwo (hg : Simple g n) (hn : 1 ≤ n) :
    PathPartition (blowup (walkGraph g n) 2) (ZMod 2) where
  len c := twoStart c n
  f := twoPath g n
  pos c := by
    have := lt_twoStart (n := n) c (i := 0) (k := 0) hn (one_le_twoLen c 0)
    omega
  inj c p q hp hq e := by
    -- describe every position by an interface and an offset
    have desc : ∀ p, p ≤ twoStart c n → ∃ i k, i ≤ n ∧ p = twoStart c i + k ∧
        (i = n → k = 0) ∧ (i < n → k < twoLen c i) ∧
        twoPath g n c p = if i < n then twoVert g c i k else (g n, 0) := by
      intro p hp
      rcases hp.lt_or_eq with hp | rfl
      · obtain ⟨i, k, hi, hk, rfl⟩ := exists_interface c n p hp
        exact ⟨i, k, hi.le, rfl, fun h => by omega, fun _ => hk,
          by rw [ite_eq_left hi, twoPath_eq c hi hk.le]⟩
      · exact ⟨n, 0, le_rfl, rfl, fun _ => rfl, fun h => by omega,
          by rw [ite_eq_right (lt_irrefl _), twoPath, dite_eq_right (lt_irrefl _)]⟩
    obtain ⟨i, k, hi, rfl, hk0, hk, hv⟩ := desc p hp
    obtain ⟨i', k', hi', rfl, hk0', hk', hv'⟩ := desc q hq
    rw [hv, hv'] at e
    suffices i = i' ∧ k = k' by rw [this.1, this.2]
    have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    -- the vertex determines the fibre, and within a fibre the two labels
    have shape : ∀ i k, i ≤ n → (i = n → k = 0) → (i < n → k < twoLen c i) →
        ∃ j x, j ≤ n ∧ (if i < n then twoVert g c i k else (g n, 0)) = (g j, x) ∧
          ((j = i ∧ x = 0 ∧ k = 0) ∨
           (j = i + 1 ∧ x = 1 ∧ (i : ZMod 2) ≠ c ∧ k = 1 ∧ i < n) ∨
           (j = i ∧ x = 1 ∧ (i : ZMod 2) ≠ c ∧ k = 2 ∧ i < n)) := by
      intro i k hi h0 hk
      by_cases h : i < n
      · have hk := hk h
        rw [ite_eq_left h]
        unfold twoLen at hk
        unfold twoVert
        by_cases hc : (i : ZMod 2) = c
        · rw [ite_eq_left hc] at hk ⊢
          obtain rfl : k = 0 := by omega
          exact ⟨i, 0, hi, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · rw [ite_eq_right hc] at hk ⊢
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · exact ⟨i, 0, hi, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · exact ⟨i + 1, 1, h, rfl, Or.inr (Or.inl ⟨rfl, rfl, hc, rfl, h⟩)⟩
          · exact ⟨i, 1, hi, rfl, Or.inr (Or.inr ⟨rfl, rfl, hc, rfl, h⟩)⟩
      · obtain rfl : i = n := by omega
        obtain rfl := h0 rfl
        exact ⟨i, 0, le_rfl, by rw [ite_eq_right h], Or.inl ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨j, x, hj, hx, h1⟩ := shape i k hi hk0 hk
    obtain ⟨j', x', hj', hx', h2⟩ := shape i' k' hi' hk0' hk'
    rw [hx, hx'] at e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain rfl := hg j j' hj hj' e1
    have alt : ∀ a : ℕ, ((a + 1 : ℕ) : ZMod 2) ≠ (a : ZMod 2) := by
      intro a h
      push_cast at h
      exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
    have other : ∀ a b : ZMod 2, a ≠ c → b ≠ c → a = b := by
      intro a b
      revert a b
      generalize c = d
      revert d
      decide
    have clash : ∀ a b : ℕ, b = a + 1 → (a : ZMod 2) ≠ c → (b : ZMod 2) ≠ c → False := by
      rintro a b rfl ha hb
      exact alt a (other _ _ hb ha)
    rcases h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4, _⟩ | ⟨a1, a2, a3, a4, _⟩ <;>
      rcases h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4, _⟩ | ⟨b1, b2, b3, b4, _⟩
    · exact ⟨by omega, by omega⟩
    · exact absurd (a2.symm.trans b2) (by decide)
    · exact absurd (a2.symm.trans b2) (by decide)
    · exact absurd (a2.symm.trans b2) (by decide)
    · exact ⟨by omega, by omega⟩
    · exact (clash i i' (by omega) a3 b3).elim
    · exact absurd (a2.symm.trans b2) (by decide)
    · exact (clash i' i (by omega) b3 a3).elim
    · exact ⟨by omega, by omega⟩
  adj c p hp := by
    obtain ⟨i, k, hi, hk, rfl⟩ := exists_interface c n p hp
    rw [twoPath_eq c hi hk.le, add_assoc, twoPath_eq c hi hk]
    have fwd : (walkGraph g n).Adj (g i) (g (i + 1)) := (walkGraph_adj hg).2 ⟨i, hi, rfl⟩
    change (walkGraph g n).Adj (twoVert g c i k).1 (twoVert g c i (k + 1)).1
    unfold twoLen at hk
    by_cases hc : (i : ZMod 2) = c
    · rw [ite_eq_left hc] at hk
      obtain rfl : k = 0 := by omega
      simpa [twoVert, hc] using fwd
    · rw [ite_eq_right hc] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simpa [twoVert, hc] using fwd
      · simpa [twoVert, hc] using fwd.symm
      · simpa [twoVert, hc] using fwd
  cover := by
    rintro ⟨a, x⟩ ⟨b, y⟩ hab
    have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have main : ∀ i < n, ∀ x y : ZMod 2, ∃ c p, p < twoStart c n ∧
        s(twoPath g n c p, twoPath g n c (p + 1)) = s((g i, x), (g (i + 1), y)) := by
      intro i hi x y
      have mk : ∀ c k, k < twoLen c i →
          s(twoVert g c i k, twoVert g c i (k + 1)) = s((g i, x), (g (i + 1), y)) →
          ∃ c p, p < twoStart c n ∧
            s(twoPath g n c p, twoPath g n c (p + 1)) = s((g i, x), (g (i + 1), y)) := by
        intro c k hk e
        refine ⟨c, twoStart c i + k, lt_twoStart c hi hk, ?_⟩
        rw [twoPath_eq c hi hk.le, add_assoc, twoPath_eq c hi hk]
        exact e
      have other : ∀ a : ZMod 2, a ≠ a + 1 := by decide
      have long : ∀ k, k < 3 →
          s(twoVert g ((i : ZMod 2) + 1) i k, twoVert g ((i : ZMod 2) + 1) i (k + 1)) =
            s((g i, x), (g (i + 1), y)) → ∃ c p, p < twoStart c n ∧
            s(twoPath g n c p, twoPath g n c (p + 1)) = s((g i, x), (g (i + 1), y)) :=
        fun k hk e => mk _ k (by rw [twoLen, ite_eq_right (other _)]; exact hk) e
      rcases two x with rfl | rfl <;> rcases two y with rfl | rfl
      · exact mk (i : ZMod 2) 0 (by rw [twoLen, ite_eq_left rfl]; omega) (by simp [twoVert])
      · exact long 0 (by omega) (by simp [twoVert, other])
      · refine long 2 (by omega) ?_
        simp [twoVert, other]
      · refine long 1 (by omega) ?_
        simp [twoVert, other, Sym2.eq_swap]
    obtain ⟨i, hi, e⟩ := (walkGraph_adj hg).1 hab
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1 h2
      exact main i hi x y
    · simp only at h1 h2
      subst h1 h2
      rw [Sym2.eq_swap]
      exact main i hi y x
  unique c c' p p' hp hp' e := by
    obtain ⟨i, k, hi, hk, rfl⟩ := exists_interface c n p hp
    obtain ⟨i', k', hi', hk', rfl⟩ := exists_interface c' n p' hp'
    rw [twoPath_eq c hi hk.le, add_assoc, twoPath_eq c hi hk,
      twoPath_eq c' hi' hk'.le, add_assoc, twoPath_eq c' hi' hk'] at e
    have fibres : ∀ c i k, k < twoLen c i →
        Sym2.map Prod.fst s(twoVert g c i k, twoVert g c i (k + 1)) = s(g i, g (i + 1)) := by
      intro c i k hk
      unfold twoLen at hk
      by_cases hc : (i : ZMod 2) = c
      · rw [ite_eq_left hc] at hk
        obtain rfl : k = 0 := by omega
        simp [twoVert, hc]
      · rw [ite_eq_right hc] at hk
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
          simp [twoVert, hc, Sym2.eq_swap]
    have hii : i = i' := by
      refine hg.edge_inj hi hi' ?_
      have := congrArg (Sym2.map Prod.fst) e
      rwa [fibres c i k hk, fibres c' i' k' hk'] at this
    subst hii
    have key : c = c' ∧ k = k' := by
      have ne : g i ≠ g (i + 1) := hg.ne_succ hi
      have table : ∀ (j c c' : ZMod 2) (k k' : ℕ), k < (if j = c then 1 else 3) →
          k' < (if j = c' then 1 else 3) →
          (let lab := fun (c : ZMod 2) (k : ℕ) => if j = c then ((0 : ZMod 2), (0 : ZMod 2))
            else if k = 0 then (0, 1) else if k = 1 then (1, 1) else (1, 0)
           lab c k = lab c' k') → c = c' ∧ k = k' := by
        intro j c c' k k' hk hk'
        have h3 : k < 3 := by split_ifs at hk <;> omega
        have h3' : k' < 3 := by split_ifs at hk' <;> omega
        revert hk hk'
        interval_cases k <;> interval_cases k' <;> revert j c c' <;> decide
      -- the labels at the two ends of an edge
      have lab : ∀ c k, k < twoLen c i →
          s(twoVert g c i k, twoVert g c i (k + 1)) =
            (let l := if (i : ZMod 2) = c then ((0 : ZMod 2), (0 : ZMod 2))
              else if k = 0 then (0, 1) else if k = 1 then (1, 1) else (1, 0)
             s((g i, l.1), (g (i + 1), l.2))) := by
        intro c k hk
        unfold twoLen at hk
        unfold twoVert
        by_cases hc : (i : ZMod 2) = c
        · rw [ite_eq_left hc] at hk
          obtain rfl : k = 0 := by omega
          simp [hc]
        · rw [ite_eq_right hc] at hk
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · simp [hc]
          · simp [hc, Sym2.eq_swap]
          · simp [hc]
      rw [lab c k hk, lab c' k' hk'] at e
      refine table (i : ZMod 2) c c' k k' hk hk' ?_
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
      · exact absurd (Prod.mk.inj h1).1 ne
    obtain ⟨rfl, rfl⟩ := key
    exact ⟨rfl, rfl⟩

end Two

/-! ### Every fibre size -/

/-- The blow-up commutes with the edge partition of a path partition. -/
theorem hasPaths_blowup_of_single {m r : ℕ} [NeZero m] {G : SimpleGraph V}
    (single : ∀ (g : ℕ → V) (n : ℕ), Simple g n → 1 ≤ n →
      Nonempty (PathPartition (blowup (walkGraph g n) m) (ZMod m)))
    (h : HasPaths G r) : HasPaths (blowup G m) (m * r) := by
  obtain ⟨P⟩ := h
  have simple : ∀ i, Simple (P.f i) (P.len i) := fun i => P.inj i
  have Q : ∀ i, PathPartition (blowup (walkGraph (P.f i) (P.len i)) m) (ZMod m) := fun i =>
    Classical.choice (single (P.f i) (P.len i) (simple i) (P.pos i))
  have R := PathPartition.glue (G := blowup G m)
    (fun i => blowup (walkGraph (P.f i) (P.len i)) m)
    (fun i x y hxy => by
      obtain ⟨p, hp, e⟩ := (walkGraph_adj (simple i)).1 hxy
      change G.Adj x.1 y.1
      have : s(x.1, y.1) ∈ G.edgeSet := e ▸ P.adj i p hp
      exact this)
    (fun x y hxy => by
      obtain ⟨i, p, hp, e⟩ := P.cover x.1 y.1 hxy
      exact ⟨i, (walkGraph_adj (simple i)).2 ⟨p, hp, e.symm⟩⟩)
    (fun i j x y hi hj => by
      obtain ⟨p, hp, e⟩ := (walkGraph_adj (simple i)).1 hi
      obtain ⟨q, hq, e'⟩ := (walkGraph_adj (simple j)).1 hj
      exact (P.unique i j p q hp hq (e.symm.trans e')).1)
    Q
  have := R.hasPaths
  rwa [Fintype.card_sigma, sum_const, card_univ, Fintype.card_fin, ZMod.card, smul_eq_mul,
    mul_comm] at this

theorem hasPaths_blowup_odd (h r : ℕ) {G : SimpleGraph V} (H : HasPaths G r) :
    HasPaths (blowup G (2 * h + 1)) ((2 * h + 1) * r) :=
  hasPaths_blowup_of_single (fun _ _ hg hn => ⟨liftOdd h hg hn⟩) H

theorem hasPaths_blowup_two (r : ℕ) {G : SimpleGraph V} (H : HasPaths G r) :
    HasPaths (blowup G 2) (2 * r) :=
  hasPaths_blowup_of_single (fun _ _ hg hn => ⟨liftTwo hg hn⟩) H

/-- Blowing up twice is blowing up once. -/
noncomputable def blowupBlowup (G : SimpleGraph V) (a b : ℕ) [NeZero a] [NeZero b] :
    blowup (blowup G a) b ≃g blowup G (a * b) :=
  have : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let e : ZMod a × ZMod b ≃ ZMod (a * b) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card])
  ⟨(Equiv.prodAssoc V (ZMod a) (ZMod b)).trans (Equiv.prodCongr (Equiv.refl V) e), Iff.rfl⟩

/-- Statement 1: path partitions lift to every uniform independent blow-up. -/
theorem hasPaths_blowup (m : ℕ) (hm : 1 ≤ m) {V : Type} (G : SimpleGraph V) (r : ℕ)
    (H : HasPaths G r) : HasPaths (blowup G m) (m * r) := by
  induction m using Nat.strong_induction_on generalizing V r with
  | _ m ih =>
    rcases Nat.even_or_odd m with ⟨a, ha⟩ | ⟨h, rfl⟩
    · have ha1 : 1 ≤ a := by omega
      have : NeZero a := ⟨by omega⟩
      obtain rfl : m = a * 2 := by omega
      obtain ⟨P⟩ := hasPaths_blowup_two (a * r) (ih a (by omega) ha1 G r H)
      have e := blowupBlowup G a 2
      have : HasPaths (blowup G (a * 2)) (2 * (a * r)) := ⟨P.map e⟩
      rwa [show a * 2 * r = 2 * (a * r) by ring]
    · exact hasPaths_blowup_odd h r H

/-! ### Cycles -/

/-- The sequence `c` runs round a cycle of length `l`. -/
structure IsCycle (c : ℕ → V) (l : ℕ) : Prop where
  three : 3 ≤ l
  period : ∀ p, c (p % l) = c p
  inj : ∀ p q, p < l → q < l → c p = c q → p = q

/-- The edges of the cycle. -/
def cycleGraphOf (c : ℕ → V) (l : ℕ) : SimpleGraph V := walkGraph c l

variable {c : ℕ → V} {l : ℕ}

theorem IsCycle.ne_succ (hc : IsCycle c l) {i : ℕ} (hi : i < l) : c i ≠ c (i + 1) := by
  intro e
  have h3 := hc.three
  rw [← hc.period (i + 1)] at e
  have := hc.inj i ((i + 1) % l) hi (Nat.mod_lt _ (by omega)) e
  by_cases h : i + 1 < l
  · rw [Nat.mod_eq_of_lt h] at this; omega
  · rw [show i + 1 = l by omega, Nat.mod_self] at this; omega

theorem IsCycle.adj (hc : IsCycle c l) {a b : V} :
    (cycleGraphOf c l).Adj a b ↔ ∃ i < l, s(a, b) = s(c i, c (i + 1)) := by
  simp only [cycleGraphOf, walkGraph, fromEdgeSet_adj]
  refine ⟨fun h => h.1, fun ⟨i, hi, e⟩ => ⟨⟨i, hi, e⟩, ?_⟩⟩
  rintro rfl
  rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hc.ne_succ hi (h1.symm.trans h2)
  · exact hc.ne_succ hi (h2.symm.trans h1)

theorem IsCycle.edge_inj (hc : IsCycle c l) {i j : ℕ} (hi : i < l) (hj : j < l)
    (e : s(c i, c (i + 1)) = s(c j, c (j + 1))) : i = j := by
  have h3 := hc.three
  have succ : ∀ k, k < l → c (k + 1) = c ((k + 1) % l) := fun k _ => (hc.period _).symm
  have mod : ∀ k, k < l → (k + 1) % l = if k + 1 = l then 0 else k + 1 := by
    intro k hk
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hc.inj i j hi hj h1
  · rw [succ j hj] at h1
    rw [succ i hi] at h2
    have a := hc.inj i _ hi (Nat.mod_lt _ (by omega)) h1
    have b := hc.inj _ j (Nat.mod_lt _ (by omega)) hj h2
    rw [mod j hj] at a
    rw [mod i hi] at b
    split_ifs at a b <;> omega

/-- Shifts for the Hamilton decomposition: interface `0` has shift `d`, every interface
runs through all shifts, and a full lap adds one. -/
structure Shifts (m l : ℕ) where
  s : ZMod m → ℕ → ZMod m
  zero : ∀ d, s d 0 = d
  bij : ∀ i < l, Function.Bijective fun d => s d i
  lap : ∀ d, ∑ i ∈ range l, s d i = 1

theorem sum_alternate {m : ℕ} (d : ZMod m) (r : ℕ) :
    ∑ i ∈ range (2 * r), (if i % 2 = 0 then d else -d) = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 2 * r % 2 = 0 := by omega
    have h2 : (2 * r + 1) % 2 ≠ 0 := by omega
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, ite_eq_left h1,
      ite_eq_right h2]
    ring

/-- Shifts exist on an even cycle. -/
def shiftsEven (m r : ℕ) [NeZero m] (hr : 1 ≤ r) : Shifts m (2 * r) where
  s d i := (if i % 2 = 0 then d else -d) + if i = 2 * r - 1 then 1 else 0
  zero d := by
    have : (0 : ℕ) ≠ 2 * r - 1 := by omega
    simp [this]
  bij i _ := by
    refine Finite.injective_iff_bijective.1 fun a b h => ?_
    have := add_right_cancel h
    split_ifs at this
    exacts [this, neg_injective this]
  lap d := by
    rw [sum_add_distrib, sum_alternate, sum_ite_eq' (range (2 * r)) (2 * r - 1) fun _ => (1 : ZMod m),
      ite_eq_left (mem_range.2 (by omega)), zero_add]

/-- Shifts exist on an odd cycle when the fibre size is odd. -/
def shiftsOdd (h r : ℕ) : Shifts (2 * h + 1) (2 * r + 3) where
  s d i := if i = 2 then 1 - 2 * d else if i < 2 then d else if i % 2 = 1 then d else -d
  zero d := by simp
  bij i _ := by
    have h0 := two_mul_add_one_eq_zero h
    have inj : Function.Injective fun d : ZMod (2 * h + 1) =>
        if i = 2 then 1 - 2 * d else if i < 2 then d else if i % 2 = 1 then d else -d := by
      intro a b e
      simp only at e
      split_ifs at e
      · linear_combination ((h : ZMod (2 * h + 1))) * e + (a - b) * h0
      · exact e
      · exact e
      · exact neg_injective e
    exact Finite.injective_iff_bijective.1 inj
  lap d := by
    have e : ∀ i, (if 3 + i = 2 then 1 - 2 * d else if 3 + i < 2 then d
        else if (3 + i) % 2 = 1 then d else -d) = if i % 2 = 0 then d else -d := by
      intro i
      rw [ite_eq_right (show 3 + i ≠ 2 by omega), ite_eq_right (show ¬ 3 + i < 2 by omega)]
      by_cases hi : i % 2 = 0
      · rw [ite_eq_left (by omega), ite_eq_left hi]
      · rw [ite_eq_right (by omega), ite_eq_right hi]
    rw [show 2 * r + 3 = 3 + 2 * r by ring, sum_range_add,
      sum_congr rfl fun i (_ : i ∈ range (2 * r)) => e i, sum_alternate]
    simp only [sum_range_succ, range_zero, sum_empty]
    norm_num
    ring

section Cycle

variable {m : ℕ} [NeZero m] (S : Shifts m l) (c)

/-- The Hamilton cycle with first shift `d`. -/
def ham (d : ZMod m) (p : ℕ) : V × ZMod m :=
  (c p, (p / l : ℕ) + ∑ k ∈ range (p % l), S.s d k)

variable {c}

omit [NeZero m] in
theorem ham_eq (hc : IsCycle c l) (d : ZMod m) (q i : ℕ) (hi : i ≤ l) :
    ham c S d (q * l + i) = (c i, (q : ZMod m) + ∑ k ∈ range i, S.s d k) := by
  have h3 := hc.three
  have hv : c (q * l + i) = c i := by
    rw [← hc.period, mul_comm, Nat.mul_add_mod, hc.period]
  unfold ham
  rcases hi.lt_or_eq with hi | rfl
  · rw [hv, mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi, add_zero]
  · rw [hv, show q * i + i = (q + 1) * i by ring, Nat.mul_div_cancel _ (by omega),
      Nat.mul_mod_left, S.lap]
    simp

omit [NeZero m] in
/-- The edge at step `i` of lap `q`. -/
theorem ham_edge (hc : IsCycle c l) (d : ZMod m) (q i : ℕ) (hi : i < l) :
    s(ham c S d (q * l + i), ham c S d (q * l + i + 1)) =
      s((c i, (q : ZMod m) + ∑ k ∈ range i, S.s d k),
        (c (i + 1), (q : ZMod m) + ∑ k ∈ range i, S.s d k + S.s d i)) := by
  rw [ham_eq S hc d q i hi.le, add_assoc, ham_eq S hc d q (i + 1) hi, sum_range_succ,
    add_assoc]

omit [NeZero m] in
/-- The Hamilton cycle has period `l m`. -/
theorem ham_mod (hc : IsCycle c l) (d : ZMod m) (p : ℕ) :
    ham c S d (p % (l * m)) = ham c S d p := by
  have h1 : (p % (l * m)) % l = p % l := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  unfold ham
  refine Prod.ext ?_ ?_
  · change c (p % (l * m)) = c p
    rw [← hc.period, h1, hc.period]
  · change (((p % (l * m)) / l : ℕ) : ZMod m) + _ = _
    rw [Nat.mod_mul_right_div_self, ZMod.natCast_mod, h1]

omit [NeZero m] in
theorem ham_inj (hc : IsCycle c l) (d : ZMod m) {p p' : ℕ} (e : ham c S d p = ham c S d p') :
    p % (l * m) = p' % (l * m) := by
  have h3 := hc.three
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have hmod : p % l = p' % l := by
    refine hc.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_
    rw [hc.period, hc.period, e1]
  rw [hmod, add_left_inj, ZMod.natCast_eq_natCast_iff'] at e2
  rw [Nat.mod_mul, Nat.mod_mul, hmod, e2]

/-- The position on interface `0` of the edge of the zigzag with difference `d`. -/
def cut (l : ℕ) (d : ZMod m) : ℕ := (-((d.val + 1) / 2 : ℕ) : ZMod m).val * l

/-- The zigzag through interface `0`. -/
def zigzag (c : ℕ → V) (q : ℕ) : V × ZMod m :=
  if q % 2 = 0 then (c 0, -((q / 2 : ℕ) : ZMod m)) else (c 1, ((q / 2 : ℕ) : ZMod m))

omit [NeZero m] in
theorem zigzag_edge (q : ℕ) :
    s(zigzag (m := m) c q, zigzag c (q + 1)) =
      s((c 0, -(((q + 1) / 2 : ℕ) : ZMod m)),
        (c 1, -(((q + 1) / 2 : ℕ) : ZMod m) + (q : ZMod m))) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, q = 2 * j ∨ q = 2 * j + 1 := ⟨q / 2, by omega⟩
  · have e1 : 2 * j % 2 = 0 := by omega
    have e2 : (2 * j + 1) % 2 = 1 := by omega
    have e3 : 2 * j / 2 = j := by omega
    have e4 : (2 * j + 1) / 2 = j := by omega
    simp only [zigzag, e1, e2, e3, e4, ite_true, one_ne_zero, ite_false]
    refine congrArg _ (congrArg (Prod.mk _) ?_)
    push_cast
    ring
  · have e1 : (2 * j + 1) % 2 = 1 := by omega
    have e2 : (2 * j + 1 + 1) % 2 = 0 := by omega
    have e3 : (2 * j + 1) / 2 = j := by omega
    have e4 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    simp only [zigzag, e1, e2, e3, e4, ite_true, one_ne_zero, ite_false]
    rw [Sym2.eq_swap]
    refine congrArg _ (congrArg (Prod.mk _) ?_)
    push_cast
    ring

theorem zigzag_simple (hc : IsCycle c l) : Simple (zigzag (m := m) c) m := by
  intro p q hp hq e
  have hm := NeZero.pos m
  have h3 := hc.three
  have ne : c 0 ≠ c 1 := hc.ne_succ (by omega)
  unfold zigzag at e
  split_ifs at e with h1 h2 h2 <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e
  · have := natCast_inj_of_lt (m := m) (by omega) (by omega) (neg_injective e2)
    omega
  · exact absurd e1 ne
  · exact absurd e1.symm ne
  · have := natCast_inj_of_lt (m := m) (by omega) (by omega) e2
    omega

/-- Every edge of the blown-up cycle lies on one Hamilton cycle at one position of a period. -/
theorem ham_cover (hc : IsCycle c l) {i : ℕ} (hi : i < l) (x y : ZMod m) :
    ∃ d p, p < l * m ∧ p % l = i ∧
      s(ham c S d p, ham c S d (p + 1)) = s((c i, x), (c (i + 1), y)) ∧
      S.s d i = y - x ∧ ((p / l : ℕ) : ZMod m) = x - ∑ k ∈ range i, S.s d k := by
  have h3 := hc.three
  obtain ⟨d, hd⟩ := (S.bij i hi).2 (y - x)
  simp only at hd
  set q := (x - ∑ k ∈ range i, S.s d k).val with hq
  have hqm : q < m := ZMod.val_lt _
  have hdiv : (q * l + i) / l = q := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
  refine ⟨d, q * l + i, ?_, ?_, ?_, hd, ?_⟩
  · have : (q + 1) * l ≤ m * l := Nat.mul_le_mul_right _ hqm
    rw [add_one_mul, mul_comm m] at this
    omega
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · rw [ham_edge S hc d q i hi, hq, ZMod.natCast_zmod_val, sub_add_cancel, hd, add_sub_cancel]
  · rw [hdiv, hq, ZMod.natCast_zmod_val]

/-- The blow-up of a cycle splits into `m + 1` simple paths. -/
def cyclePartition (hc : IsCycle c l) :
    PathPartition (blowup (cycleGraphOf c l) m) (Option (ZMod m)) where
  len o := o.elim m fun _ => l * m - 1
  f o := match o with
    | none => zigzag c
    | some d => fun p => ham c S d (cut l d + 1 + p)
  pos o := by
    have h3 := hc.three
    have hm := NeZero.pos m
    have : 3 * 1 ≤ l * m := Nat.mul_le_mul h3 hm
    cases o
    · exact hm
    · change 1 ≤ l * m - 1; omega
  inj o := by
    have h3 := hc.three
    cases o with
    | none => exact zigzag_simple (m := m) hc
    | some d =>
      intro p q hp hq e
      change p ≤ l * m - 1 at hp
      change q ≤ l * m - 1 at hq
      have hm : 0 < l * m := Nat.mul_pos (by omega) (NeZero.pos m)
      have h : (cut l d + 1 + p) ≡ (cut l d + 1 + q) [MOD l * m] := ham_inj S hc d e
      have := Nat.ModEq.add_left_cancel' _ h
      exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
  adj o p hp := by
    have h3 := hc.three
    have edge : ∀ x y : V × ZMod m, ∀ i < l, Sym2.map Prod.fst s(x, y) = s(c i, c (i + 1)) →
        (blowup (cycleGraphOf c l) m).Adj x y := by
      intro x y i hi e
      exact hc.adj.2 ⟨i, hi, by simpa only [Sym2.map_mk] using e⟩
    cases o with
    | none =>
      refine edge _ _ 0 (by omega) ?_
      change Sym2.map Prod.fst s(zigzag (m := m) c p, zigzag c (p + 1)) = _
      rw [zigzag_edge, Sym2.map_mk]
    | some d =>
      set r := cut l d + 1 + p with hr
      have e := ham_edge S hc d (r / l) (r % l) (Nat.mod_lt _ (by omega))
      rw [Nat.div_add_mod' r] at e
      refine edge _ _ (r % l) (Nat.mod_lt _ (by omega)) ?_
      change Sym2.map Prod.fst s(ham c S d r, ham c S d (cut l d + 1 + (p + 1))) = _
      rw [show cut l d + 1 + (p + 1) = r + 1 by omega, e, Sym2.map_mk]
  cover := by
    rintro ⟨a, x⟩ ⟨b, y⟩ hab
    have h3 := hc.three
    have hm := NeZero.pos m
    have hlm : 0 < l * m := Nat.mul_pos (by omega) hm
    have main : ∀ i < l, ∀ x y : ZMod m, ∃ o : Option (ZMod m), ∃ p, p < o.elim m (fun _ => l * m - 1) ∧
        s((match o with
            | none => zigzag c
            | some d => fun p => ham c S d (cut l d + 1 + p)) p,
          (match o with
            | none => zigzag c
            | some d => fun p => ham c S d (cut l d + 1 + p)) (p + 1)) =
          s((c i, x), (c (i + 1), y)) := by
      intro i hi x y
      obtain ⟨d, p, hp, hpl, he, hs, hq⟩ := ham_cover S hc hi x y
      by_cases hcut : p = cut l d
      · -- the edge lies on the zigzag
        have hi0 : i = 0 := by
          rw [← hpl, hcut, cut, Nat.mul_mod_left]
        subst hi0
        have hx : x = -(((d.val + 1) / 2 : ℕ) : ZMod m) := by
          rw [range_zero, sum_empty, sub_zero] at hq
          rw [← hq, hcut, cut, Nat.mul_div_cancel _ (by omega), ZMod.natCast_zmod_val]
        have hy : y = x + d := by
          rw [S.zero] at hs
          rw [hs]; ring
        refine ⟨none, d.val, ZMod.val_lt d, ?_⟩
        change s(zigzag (m := m) c d.val, zigzag c (d.val + 1)) = _
        rw [zigzag_edge, ← hx, ZMod.natCast_zmod_val, ← hy]
      · have hcl : cut l d < l * m := by
          have : ((-((d.val + 1) / 2 : ℕ) : ZMod m).val + 1) * l ≤ m * l :=
            Nat.mul_le_mul_right _ (ZMod.val_lt _)
          rw [add_one_mul, mul_comm m] at this
          unfold cut
          omega
        -- walk round from the cut
        set k := (p + (l * m - (cut l d + 1))) % (l * m) with hk
        have hk1 : (cut l d + 1 + k) % (l * m) = p := by
          rw [hk, Nat.add_mod_mod,
            show cut l d + 1 + (p + (l * m - (cut l d + 1))) = p + l * m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hp]
        have hk2 : k < l * m - 1 := by
          have h1 : k < l * m := Nat.mod_lt _ hlm
          rcases Nat.lt_or_ge k (l * m - 1) with h | h
          · exact h
          exfalso
          rw [show cut l d + 1 + k = cut l d + l * m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hcl] at hk1
          exact hcut hk1.symm
        have v : ∀ t, ham c S d (cut l d + 1 + k + t) = ham c S d (p + t) := by
          intro t
          rw [← ham_mod S hc d (cut l d + 1 + k + t), ← ham_mod S hc d (p + t),
            ← Nat.mod_add_mod (cut l d + 1 + k), hk1]
        refine ⟨some d, k, hk2, ?_⟩
        change s(ham c S d (cut l d + 1 + k), ham c S d (cut l d + 1 + (k + 1))) = _
        rw [← add_assoc (cut l d + 1), v 1]
        have v0 := v 0
        simp only [add_zero] at v0
        rw [v0, he]
    obtain ⟨i, hi, e⟩ := hc.adj.1 hab
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1 h2
      exact main i hi x y
    · simp only at h1 h2
      subst h1 h2
      rw [Sym2.eq_swap]
      exact main i hi y x
  unique o o' p p' hp hp' e := by
    have h3 := hc.three
    have hm := NeZero.pos m
    have hlm : 0 < l * m := Nat.mul_pos (by omega) hm
    have hcl : ∀ d : ZMod m, cut l d < l * m := by
      intro d
      have : ((-((d.val + 1) / 2 : ℕ) : ZMod m).val + 1) * l ≤ m * l :=
        Nat.mul_le_mul_right _ (ZMod.val_lt _)
      rw [add_one_mul, mul_comm m] at this
      unfold cut
      omega
    -- an edge of a Hamilton cycle determines the cycle and the position in a period
    have hamu : ∀ (d d' : ZMod m) (r r' : ℕ),
        s(ham c S d r, ham c S d (r + 1)) = s(ham c S d' r', ham c S d' (r' + 1)) →
        d = d' ∧ r % (l * m) = r' % (l * m) := by
      intro d d' r r' e
      have e1 := ham_edge S hc d (r / l) (r % l) (Nat.mod_lt _ (by omega))
      have e2 := ham_edge S hc d' (r' / l) (r' % l) (Nat.mod_lt _ (by omega))
      rw [Nat.div_add_mod' r] at e1
      rw [Nat.div_add_mod' r'] at e2
      have e' := e1.symm.trans (e.trans e2)
      have hii : r % l = r' % l := by
        refine hc.edge_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ?_
        have := congrArg (Sym2.map Prod.fst) e'
        simpa only [Sym2.map_mk] using this
      rw [← hii] at e'
      rcases Sym2.eq_iff.1 e' with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have a := (Prod.mk.inj h1).2
        have b := (Prod.mk.inj h2).2
        rw [a, add_right_inj] at b
        have hd : d = d' := (S.bij (r % l) (Nat.mod_lt _ (by omega))).1 b
        subst hd
        refine ⟨rfl, ham_inj S hc d ?_⟩
        refine Prod.ext ?_ ?_
        · change c r = c r'
          rw [← hc.period r, ← hc.period r', hii]
        · change ((r / l : ℕ) : ZMod m) + _ = ((r' / l : ℕ) : ZMod m) + _
          rw [← hii]
          exact a
      · exact absurd (Prod.mk.inj h1).1 (hc.ne_succ (Nat.mod_lt _ (by omega)))
    -- the zigzag uses exactly the cut edges
    have zz : ∀ (q : ℕ) (d : ZMod m) (r : ℕ), q < m →
        s(zigzag (m := m) c q, zigzag c (q + 1)) = s(ham c S d r, ham c S d (r + 1)) →
        d = (q : ZMod m) ∧ r % (l * m) = cut l d := by
      intro q d r hq e
      have hqv : (q : ZMod m).val = q := ZMod.val_natCast_of_lt hq
      have zcut : s(zigzag (m := m) c q, zigzag c (q + 1)) =
          s(ham c S (q : ZMod m) (cut l (q : ZMod m)),
            ham c S (q : ZMod m) (cut l (q : ZMod m) + 1)) := by
        have := ham_edge S hc (q : ZMod m) (-(((q + 1) / 2 : ℕ)) : ZMod m).val 0 (by omega)
        rw [add_zero] at this
        rw [cut, hqv, this, zigzag_edge, range_zero, sum_empty, add_zero, S.zero,
          ZMod.natCast_zmod_val]
      obtain ⟨h1, h2⟩ := hamu _ _ _ _ (e.symm.trans zcut)
      subst h1
      exact ⟨rfl, h2.trans (Nat.mod_eq_of_lt (hcl _))⟩
    have notcut : ∀ (d : ZMod m) (k : ℕ), k < l * m - 1 →
        (cut l d + 1 + k) % (l * m) ≠ cut l d := by
      intro d k hk h
      have h' : cut l d + (1 + k) ≡ cut l d + 0 [MOD l * m] := by
        rw [Nat.ModEq, add_zero, ← add_assoc, h, Nat.mod_eq_of_lt (hcl d)]
      have := Nat.ModEq.add_left_cancel' _ h'
      have := Nat.ModEq.eq_of_lt_of_lt this (by omega) hlm
      omega
    rcases o with _ | d <;> rcases o' with _ | d'
    · exact ⟨rfl, (zigzag_simple (m := m) hc).edge_inj hp hp' e⟩
    · change s(zigzag (m := m) c p, zigzag c (p + 1)) =
        s(ham c S d' (cut l d' + 1 + p'), ham c S d' (cut l d' + 1 + p' + 1)) at e
      exact absurd (zz p d' _ hp e).2 (notcut d' p' hp')
    · change s(ham c S d (cut l d + 1 + p), ham c S d (cut l d + 1 + p + 1)) =
        s(zigzag (m := m) c p', zigzag c (p' + 1)) at e
      exact absurd (zz p' d _ hp' e.symm).2 (notcut d p hp)
    · change s(ham c S d (cut l d + 1 + p), ham c S d (cut l d + 1 + p + 1)) =
        s(ham c S d' (cut l d' + 1 + p'), ham c S d' (cut l d' + 1 + p' + 1)) at e
      obtain ⟨rfl, h⟩ := hamu _ _ _ _ e
      have := Nat.ModEq.add_left_cancel' _ (show cut l d + 1 + p ≡ cut l d + 1 + p' [MOD l * m] from h)
      change p < l * m - 1 at hp
      change p' < l * m - 1 at hp'
      exact ⟨rfl, Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)⟩

end Cycle

/-- The blow-up of a cycle splits into `m + 1` paths when the cycle is even or the fibre
size is odd. -/
theorem hasPaths_cycle (m : ℕ) [NeZero m] (hc : IsCycle c l) (h : Even l ∨ Odd m) :
    HasPaths (blowup (cycleGraphOf c l) m) (m + 1) := by
  have h3 := hc.three
  have S : Nonempty (Shifts m l) := by
    rcases Nat.even_or_odd l with ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain rfl : l = 2 * r := by omega
      exact ⟨shiftsEven m r (by omega)⟩
    · have hm : Odd m := h.resolve_left fun he => (Nat.not_even_iff_odd.2 ⟨r, hr⟩) he
      obtain ⟨a, rfl⟩ := hm
      obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
      obtain rfl : l = 2 * b + 3 := by omega
      exact ⟨shiftsOdd a b⟩
  obtain ⟨S⟩ := S
  have := (cyclePartition S hc).hasPaths
  rwa [Fintype.card_option, ZMod.card] at this

/-- No partition of a blown-up cycle uses `m` or fewer paths. -/
theorem lt_of_hasPaths_cycle (m r : ℕ) [NeZero m] (hc : IsCycle c l)
    (h : HasPaths (blowup (cycleGraphOf c l) m) r) : m < r := by
  classical
  obtain ⟨P⟩ := h
  have h3 := hc.three
  have hm := NeZero.pos m
  have hcinj : ∀ i j : Fin l, c i = c j → i = j := fun i j e =>
    Fin.ext (hc.inj i j i.2 j.2 e)
  -- a path visits `l m` vertices at most
  have short : ∀ i, P.len i < l * m := by
    intro i
    have mem : ∀ p ≤ P.len i, ∃ a : Fin l × ZMod m, (c a.1, a.2) = P.f i p := by
      intro p hp
      have : ∃ j < l, c j = (P.f i p).1 := by
        have onedge : ∀ a b, (cycleGraphOf c l).Adj a b → ∃ j < l, c j = a := by
          intro a b hab
          obtain ⟨j, hj, e⟩ := hc.adj.1 hab
          rcases Sym2.eq_iff.1 e with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ⟨j, hj, h1.symm⟩
          · exact ⟨(j + 1) % l, Nat.mod_lt _ (by omega), (hc.period _).trans h1.symm⟩
        rcases hp.lt_or_eq with hp | rfl
        · exact onedge _ _ (P.adj i p hp)
        · have h1 := P.pos i
          have := P.adj i (P.len i - 1) (by omega)
          rw [Nat.sub_add_cancel h1] at this
          exact onedge _ _ this.symm
      obtain ⟨j, hj, e⟩ := this
      exact ⟨(⟨j, hj⟩, (P.f i p).2), Prod.ext e rfl⟩
    choose a ha using mem
    have : (univ : Finset (Fin (P.len i + 1))).card ≤ (univ : Finset (Fin l × ZMod m)).card := by
      refine card_le_card_of_injOn (fun p => a p (Nat.lt_succ_iff.1 p.2))
        (fun _ _ => mem_univ _) fun p _ q _ e => Fin.ext ?_
      refine P.inj i _ _ (Nat.lt_succ_iff.1 p.2) (Nat.lt_succ_iff.1 q.2) ?_
      have e' := congrArg (fun z : Fin l × ZMod m => (c z.1, z.2)) e
      simp only at e'
      rwa [ha, ha] at e'
    rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
      ZMod.card] at this
    omega
  -- there are `l m²` edges
  have edges : ∀ a : Fin l × ZMod m × ZMod m, ∃ b : Σ i : Fin r, Fin (P.len i),
      s(P.f b.1 b.2, P.f b.1 (b.2 + 1)) = s((c a.1, a.2.1), (c (a.1 + 1), a.2.2)) := by
    intro a
    obtain ⟨i, p, hp, e⟩ := P.cover (c a.1, a.2.1) (c (a.1 + 1), a.2.2)
      (hc.adj.2 ⟨a.1, a.1.2, rfl⟩)
    exact ⟨⟨i, ⟨p, hp⟩⟩, e⟩
  choose b hb using edges
  have binj : b.Injective := by
    intro a a' e
    have h' := hb a'
    rw [← e] at h'
    have h := (hb a).symm.trans h'
    have hi : (a.1 : ℕ) = a'.1 := by
      refine hc.edge_inj a.1.2 a'.1.2 ?_
      have := congrArg (Sym2.map Prod.fst) h
      simpa only [Sym2.map_mk] using this
    have hi' : a.1 = a'.1 := Fin.ext hi
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext hi' (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2)
    · have := (Prod.mk.inj h1).1
      rw [← hi] at this
      exact absurd this (hc.ne_succ a.1.2)
  have count := Fintype.card_le_of_injective b binj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_sigma]
    at count
  simp only [Fintype.card_fin] at count
  have total : ∑ i, P.len i ≤ r * (l * m - 1) := by
    have := sum_le_card_nsmul univ P.len (l * m - 1) fun i _ => by
      have := short i; omega
    rwa [card_univ, Fintype.card_fin, smul_eq_mul] at this
  by_contra hr
  have h1 : r * (l * m - 1) ≤ m * (l * m - 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : m * (l * m - 1) < l * (m * m) := by
    have : 1 ≤ l * m := Nat.mul_pos (by omega) hm
    calc m * (l * m - 1) < m * (l * m) := Nat.mul_lt_mul_of_pos_left (by omega) hm
      _ = l * (m * m) := by ring
  omega

/-- Statement 3 without Lovász's theorem: paths and cycles which partition the edges of
`G` give a partition of `blowup G m` into `m (p + q) + q` paths. -/
theorem hasPaths_of_paths_and_cycles (m p q : ℕ) [NeZero m] {G : SimpleGraph V}
    (H : Fin p ⊕ Fin q → SimpleGraph V) (hle : ∀ k, H k ≤ G)
    (hcover : ∀ a b, G.Adj a b → ∃ k, (H k).Adj a b)
    (hdisj : ∀ k k' a b, (H k).Adj a b → (H k').Adj a b → k = k')
    (hpath : ∀ i, HasPaths (H (.inl i)) 1)
    (len : Fin q → ℕ) (cyc : Fin q → ℕ → V) (hcyc : ∀ j, IsCycle (cyc j) (len j))
    (heq : ∀ j, H (.inr j) = cycleGraphOf (cyc j) (len j))
    (hpar : ∀ j, Even (len j) ∨ Odd m) : HasPaths (blowup G m) (m * (p + q) + q) := by
  have part : ∀ k, HasPaths (blowup (H k) m) (Sum.elim (fun _ => m) (fun _ => m + 1) k) := by
    rintro (i | j)
    · have := hasPaths_blowup m (NeZero.pos m) _ 1 (hpath i)
      rwa [mul_one] at this
    · rw [heq j]
      exact hasPaths_cycle m (hcyc j) (hpar j)
  have Q : ∀ k, PathPartition (blowup (H k) m)
      (Fin (Sum.elim (fun _ => m) (fun _ => m + 1) k)) := fun k => Classical.choice (part k)
  have R := PathPartition.glue (G := blowup G m) (fun k => blowup (H k) m)
    (fun k x y h => hle k h) (fun x y h => hcover x.1 y.1 h)
    (fun k k' x y h h' => hdisj k k' x.1 y.1 h h') Q
  have total : Fintype.card (Σ k : Fin p ⊕ Fin q, Fin (Sum.elim (fun _ => m) (fun _ => m + 1) k))
      = m * (p + q) + q := by
    have e1 : ∀ i : Fin p, Sum.elim (fun _ => m) (fun _ : Fin q => m + 1) (.inl i) = m :=
      fun _ => rfl
    have e2 : ∀ j : Fin q, Sum.elim (fun _ : Fin p => m) (fun _ => m + 1) (.inr j) = m + 1 :=
      fun _ => rfl
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, e1, e2, sum_const,
      card_univ, smul_eq_mul]
    ring
  rw [← total]
  exact R.hasPaths

end GallaiBlowups
