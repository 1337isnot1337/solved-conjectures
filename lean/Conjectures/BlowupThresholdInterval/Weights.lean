import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The partition and the weighted count of the upper bound

A partition of the vertex set into two parts is a map `c : V → Bool`. This file contains the
choice of an optimal partition, the sets `C o s` that the written proof calls `A(o)` and `B(o)`,
and Lemma 3 of the written proof.
-/

set_option linter.unusedSectionVars false

namespace BlowupThresholdInterval

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbours of `v` in the part `s`. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (s : Bool) (v : V) : Finset V :=
  {u | G.Adj v u ∧ c u = s}

@[simp] lemma mem_nb {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {s : Bool} {u v : V} :
    u ∈ nb G c s v ↔ G.Adj v u ∧ c u = s := by simp [nb]

/-- A partition with few inner edges can be chosen so that no vertex has more neighbours in its
own part than in the other one. -/
theorem exists_cut (G : SimpleGraph V) [DecidableRel G.Adj] (c0 : V → Bool) :
    ∃ c : V → Bool, (∑ v, #(nb G c (c v) v) ≤ ∑ v, #(nb G c0 (c0 v) v)) ∧
      ∀ v, #(nb G c (c v) v) ≤ #(nb G c (!c v) v) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_min_image (univ : Finset (V → Bool))
    (fun c => ∑ v, #(nb G c (c v) v)) ⟨c0, Finset.mem_univ _⟩
  refine ⟨c, hc c0 (Finset.mem_univ _), fun p => ?_⟩
  let c' : V → Bool := Function.update c p (!c p)
  have hp : c' p = !c p := by simp [c']
  have hne : ∀ v, v ≠ p → c' v = c v := fun v hv => by simp [c', hv]
  have h1 : nb G c' (c' p) p = nb G c (!c p) p := by
    ext u
    rw [mem_nb, mem_nb, hp]
    refine and_congr_right fun hu => ?_
    rw [hne u hu.ne']
  have h2 : ∀ v, v ≠ p → #(nb G c' (c' v) v) + (if G.Adj v p ∧ c p = c v then 1 else 0) =
      #(nb G c (c v) v) + (if G.Adj v p ∧ c p = !c v then 1 else 0) := by
    intro v hv
    have e1 : ∀ e : V → Bool, #(nb G e (e v) v) =
        ∑ u ∈ univ.erase p, (if G.Adj v u ∧ e u = e v then 1 else 0) +
          (if G.Adj v p ∧ e p = e v then 1 else 0) := by
      intro e
      rw [nb, Finset.card_filter, Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    rw [e1 c', e1 c, hp, hne v hv]
    have e2 : ∑ u ∈ univ.erase p, (if G.Adj v u ∧ c' u = c v then 1 else 0) =
        ∑ u ∈ univ.erase p, (if G.Adj v u ∧ c u = c v then 1 else 0) :=
      Finset.sum_congr rfl fun u hu => by rw [hne u (Finset.ne_of_mem_erase hu)]
    rw [e2]
    have e3 : (!c p) = c v ↔ c p = !c v := by cases c p <;> cases c v <;> simp
    simp only [e3]
    ring
  have h3 := hc c' (Finset.mem_univ _)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
    ← Finset.sum_erase_add (univ : Finset V) (fun v => #(nb G c' (c' v) v)) (Finset.mem_univ p),
    h1] at h3
  have h4 := Finset.sum_congr (rfl : univ.erase p = univ.erase p) fun v hv =>
    h2 v (Finset.ne_of_mem_erase hv)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h4
  have h5 : ∀ s : Bool, ∑ v ∈ univ.erase p, (if G.Adj v p ∧ c p = (s ^^ c v) then 1 else 0) =
      #(nb G c (s ^^ c p) p) := by
    intro s
    rw [nb, Finset.card_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    simp only [SimpleGraph.irrefl, false_and, ite_false, add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : (c p = (s ^^ c v)) ↔ (c v = (s ^^ c p)) := by
      cases s <;> cases c p <;> cases c v <;> simp
    simp only [G.adj_comm v p, this]
  have h6 := h5 false
  have h7 := h5 true
  simp only [Bool.false_xor, Bool.true_xor] at h6 h7
  rw [h6, h7] at h4
  omega

/-- The assumptions of the upper bound on a partition `c` and the set `T` of vertices with many
neighbours in their own part; `n` is the number of vertices. -/
structure Cut (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (T : Finset V)
    (d β n : ℝ) : Prop where
  card : (Fintype.card V : ℝ) = n
  pos : 0 < n
  d_gt : 2 / 5 < d
  d_lt : d < 1 / 2
  β_pos : 0 < β
  β_le : β ≤ 1 / 1000
  deg : ∀ v, d * n ≤ G.degree v
  cut : ∀ v, #(nb G c (c v) v) ≤ #(nb G c (!c v) v)
  mem_T : ∀ v, v ∈ T ↔ β * n ≤ #(nb G c (c v) v)
  card_T : (#T : ℝ) ≤ 2 * β ^ 4 * n

/-- The number of vertices in the part `s`, divided by the number of all vertices. -/
noncomputable def sz (c : V → Bool) (s : Bool) : ℝ := (#{v | c v = s} : ℝ) / Fintype.card V

/-- The two sets `A(o)`, `B(o)` of an object. An object is given by its two ends
`o false`, `o true`; they are equal for a vertex `p` of `T`, and then `C o s` consists of the
neighbours of `p` in the part `s` that have at least `β³n` common neighbours with `p` in the other
part. For an edge inside a part, `C o s` is the set of common neighbours of its ends in the part `s`
if `s` is the other part, and empty otherwise. -/
noncomputable def C (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (β n : ℝ)
    (o : Bool → V) (s : Bool) : Finset V :=
  if o false = o true then
    {u ∈ nb G c s (o false) | β ^ 3 * n ≤ #(nb G c (!s) (o false) ∩ nb G c (!s) u)}
  else if c (o false) = s then ∅ else nb G c s (o false) ∩ nb G c s (o true)

/-- An object: a vertex of `T`, or an edge outside `T` inside one of the parts. -/
def IsObj (G : SimpleGraph V) (c : V → Bool) (T : Finset V) (o : Bool → V) : Prop :=
  (o false = o true ∧ o false ∈ T) ∨
    (G.Adj (o false) (o true) ∧ c (o false) = c (o true) ∧ o false ∉ T ∧ o true ∉ T)

lemma weight_product {a d β : ℝ} (hd : 2 / 5 < d) (hd' : d < 1 / 2) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 1000) (ha : a ≤ 1 / 2) (ha' : d - β ≤ a) :
    d * (3 * d - 1) + (a - d) ^ 2 - 2 * β ≤ (2 * d - a) * (2 * d - (1 - a)) := by
  have h : 0 ≤ (a - d + β) * (1 - 2 * a) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The real inequality behind Lemma 3 for a vertex of `T`. -/
lemma weight_point {a b d β x y P Q : ℝ} (hd : 2 / 5 < d) (hd' : d < 1 / 2) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 1000) (hab : a + b = 1) (hle : a ≤ b) (ha' : d - β ≤ a) (hxy : d ≤ x + y)
    (h1 : x + d - b - 4 * β ≤ P) (h1' : a - d + 2 * β ≤ y → x - β ≤ P)
    (h2 : y + d - a - 4 * β ≤ Q) (h2' : b - d + 2 * β ≤ x → y - β ≤ Q)
    (hx0 : 0 ≤ x) :
    d * (3 * d - 1) + (a - d) ^ 2 - 30 * β ≤ (2 * d - a) * P + (2 * d - b) * Q := by
  obtain rfl : b = 1 - a := by linarith
  have hA : 0 ≤ 2 * d - (1 - a) := by linarith
  have hB : 0 ≤ 2 * d - a := by linarith
  have hw := weight_product hd hd' hβ hβ' (by linarith) ha'
  by_cases hx : 1 - a - d + 2 * β ≤ x
  · by_cases hy' : a - d + 2 * β ≤ y
    · have e1 := mul_le_mul_of_nonneg_left (h1' hy') hB
      have e2 := mul_le_mul_of_nonneg_left (h2' hx) hA
      have e3 : 0 ≤ (1 - 2 * a) * (x - (1 - a - d + 2 * β)) :=
        mul_nonneg (by linarith) (by linarith)
      have e4 : (2 * d - (1 - a)) * d ≤ (2 * d - (1 - a)) * (x + y) :=
        mul_le_mul_of_nonneg_left hxy hA
      have e5 : 0 ≤ (1 - 2 * a) * (1 - a - d + 2 * β) := mul_nonneg (by linarith) (by linarith)
      have e6 : -(2 * β) ≤ (a - d) * (2 * d - a) := by
        nlinarith [mul_nonneg (show 0 ≤ a - d + β by linarith) hB]
      nlinarith
    · push Not at hy'
      have e1 := mul_le_mul_of_nonneg_left h1 hB
      have e2 := mul_le_mul_of_nonneg_left (h2' hx) hA
      have e3 : (2 * d - a) * (d - y) ≤ (2 * d - a) * x :=
        mul_le_mul_of_nonneg_left (by linarith) hB
      have e4 : (1 - 2 * a) * y ≤ (1 - 2 * a) * (a - d + 2 * β) :=
        mul_le_mul_of_nonneg_left hy'.le (by linarith)
      nlinarith
  · push Not at hx
    have hy' : a - d + 2 * β ≤ y := by linarith
    have e1 := mul_le_mul_of_nonneg_left (h1' hy') hB
    have e2 := mul_le_mul_of_nonneg_left h2 hA
    have e3 : (2 * d - (1 - a)) * (d - x) ≤ (2 * d - (1 - a)) * y :=
      mul_le_mul_of_nonneg_left (by linarith) hA
    have e4 : 0 ≤ (1 - 2 * a) * x := mul_nonneg (by linarith) hx0
    nlinarith

namespace Cut

variable {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool} {T : Finset V} {d β n : ℝ}

lemma degree_eq (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (s : Bool) (v : V) :
    G.degree v = #(nb G c s v) + #(nb G c (!s) v) := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
  · congr 1; ext u; cases h : c u <;> cases s <;> simp [h]
  · rw [Finset.disjoint_left]; intro u h1 h2
    rw [mem_nb] at h1 h2
    exact absurd (h1.2.symm.trans h2.2) (by cases s <;> simp)

lemma sz_add (h : Cut G c T d β n) (s : Bool) : sz c s + sz c (!s) = 1 := by
  have h1 : #{v | c v = s} + #{v | c v = !s} = Fintype.card V := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := univ) (c · = s)]
    congr 2; ext v; cases c v <;> cases s <;> simp
  rw [sz, sz, ← add_div, h.card, div_eq_one_iff_eq h.pos.ne', ← h.card, ← h1]
  push_cast; ring

lemma sz_mul (h : Cut G c T d β n) (s : Bool) : (#{v | c v = s} : ℝ) = sz c s * n := by
  rw [sz, h.card, div_mul_cancel₀ _ h.pos.ne']

lemma T_small (h : Cut G c T d β n) : (#T : ℝ) ≤ β ^ 3 / 100 * n := by
  refine h.card_T.trans (mul_le_mul_of_nonneg_right ?_ h.pos.le)
  have := h.β_le; have h3 : 0 < β ^ 3 := pow_pos h.β_pos 3
  nlinarith

lemma T_small' (h : Cut G c T d β n) : (#T : ℝ) ≤ β / 100 * n := by
  refine h.T_small.trans (mul_le_mul_of_nonneg_right ?_ h.pos.le)
  have := h.β_le; have h3 := h.β_pos
  have : β ^ 3 ≤ β := pow_le_of_le_one h3.le (by linarith) (by norm_num)
  linarith

/-- A vertex outside `T` has at least `(d-β)n` neighbours in the other part. -/
lemma nb_other (h : Cut G c T d β n) {v : V} (hv : v ∉ T) : (d - β) * n ≤ #(nb G c (!c v) v) := by
  have h1 := h.deg v
  rw [degree_eq G c (c v) v] at h1
  rw [h.mem_T] at hv
  push_cast at h1
  linarith

lemma nb_other' (h : Cut G c T d β n) {v : V} (hv : v ∉ T) {s : Bool} (hs : c v = !s) :
    (d - β) * n ≤ #(nb G c s v) := by
  have := h.nb_other hv
  rwa [hs, Bool.not_not] at this

lemma sz_ge (h : Cut G c T d β n) (s : Bool) : d - β ≤ sz c s := by
  by_cases hex : ∃ v, v ∉ T ∧ c v = !s
  · obtain ⟨v, hv, hs⟩ := hex
    have h1 := h.nb_other' hv hs
    have h2 : (#(nb G c s v) : ℝ) ≤ sz c s * n := by
      rw [← h.sz_mul]
      exact Nat.cast_le.2 (Finset.card_le_card fun u hu => by simp_all)
    exact le_of_mul_le_mul_right (h1.trans h2) h.pos
  · push Not at hex
    have h1 : (sz c (!s) * n : ℝ) ≤ β / 100 * n := by
      rw [← h.sz_mul]
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)) h.T_small'
      by_contra hu'
      exact hex u hu' (Finset.mem_filter.1 hu).2
    have h2 := le_of_mul_le_mul_right h1 h.pos
    linarith [h.sz_add s, h.d_lt, h.β_le, h.β_pos]

lemma sz_le (h : Cut G c T d β n) (s : Bool) : sz c s ≤ 1 - d + β := by
  linarith [h.sz_ge (!s), h.sz_add s]

/-- Two sets inside one part intersect. -/
lemma inter_ge (h : Cut G c T d β n) (s : Bool) (X Y : Finset V) (hX : ∀ v ∈ X, c v = s)
    (hY : ∀ v ∈ Y, c v = s) : (#X : ℝ) + #Y - sz c s * n ≤ #(X ∩ Y) := by
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 : (#(X ∪ Y) : ℝ) ≤ sz c s * n := by
    rw [← h.sz_mul]
    refine Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)
    rcases Finset.mem_union.1 hu with hu | hu <;> simp [hX, hY, hu]
  have h3 : (#(X ∪ Y) : ℝ) + #(X ∩ Y) = #X + #Y := by exact_mod_cast h1
  linarith

lemma nb_side {s : Bool} {v : V} : ∀ u ∈ nb G c s v, c u = s := fun _ hu => (mem_nb.1 hu).2

/-- Two vertices outside `T` in the same part have many common neighbours in the other part. -/
lemma common_ge (h : Cut G c T d β n) {v v' : V} (hv : v ∉ T) (hv' : v' ∉ T) {s : Bool}
    (hs : c v = !s) (hs' : c v' = !s) :
    (2 * d - sz c s - 2 * β) * n ≤ #(nb G c s v ∩ nb G c s v') := by
  have := h.inter_ge s _ _ (nb_side (G := G) (v := v)) (nb_side (G := G) (v := v'))
  linarith [h.nb_other' hv hs, h.nb_other' hv' hs']

lemma C_point {p : V} {o : Bool → V} (h0 : o false = p) (h1 : o true = p) (s : Bool) :
    C G c β n o s = {u ∈ nb G c s p | β ^ 3 * n ≤ #(nb G c (!s) p ∩ nb G c (!s) u)} := by
  simp [C, h0, h1]

/-- The second bound in (2) and (3) of the written proof. -/
lemma C_ge_second (h : Cut G c T d β n) (p : V) (s : Bool)
    (hy : (sz c (!s) - d + 2 * β) * n ≤ #(nb G c (!s) p)) :
    #(nb G c s p) - β * n ≤ #(C G c β n (fun _ => p) s) := by
  have h1 : nb G c s p \ T ⊆ C G c β n (fun _ => p) s := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    rw [C_point rfl rfl, Finset.mem_filter]
    refine ⟨hu.1, ?_⟩
    have h2 := h.nb_other' (s := !s) hu.2 (by rw [Bool.not_not]; exact nb_side u hu.1)
    have h3 := h.inter_ge (!s) _ _ (nb_side (G := G) (v := p)) (nb_side (G := G) (v := u))
    have h4 : β ^ 3 * n ≤ β * n := by
      refine mul_le_mul_of_nonneg_right ?_ h.pos.le
      exact pow_le_of_le_one h.β_pos.le (by linarith [h.β_le]) (by norm_num)
    linarith
  have h2 : #(nb G c s p) ≤ #(C G c β n (fun _ => p) s) + #T := by
    have := Finset.card_le_card h1
    have := Finset.le_card_sdiff T (nb G c s p)
    omega
  have h3 : (#(nb G c s p) : ℝ) ≤ #(C G c β n (fun _ => p) s) + #T := by exact_mod_cast h2
  have := h.T_small'
  nlinarith [mul_pos h.β_pos h.pos]

/-- The first bound in (2) and (3) of the written proof. -/
lemma C_ge_first (h : Cut G c T d β n) (p : V) (s : Bool) (hy : β * n ≤ #(nb G c (!s) p)) :
    #(nb G c s p) + (d - sz c s - 4 * β) * n ≤ #(C G c β n (fun _ => p) s) := by
  set X := nb G c s p with hX
  set Y := nb G c (!s) p with hYd
  set P := C G c β n (fun _ => p) s with hP
  have hn := h.pos
  have hβ := h.β_pos
  have hβ1 := h.β_le
  set g : ℝ := #X + (d - sz c s - β) * n with hg
  rcases le_or_gt g 0 with h0 | h0
  · nlinarith [mul_pos hβ hn, (Nat.cast_nonneg #P : (0 : ℝ) ≤ #P)]
  have hdc : ∑ v ∈ Y, (#(X ∩ nb G c s v) : ℝ) = ∑ u ∈ X, (#(Y ∩ nb G c (!s) u) : ℝ) := by
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Y) (t := X) G.Adj
    have e1 : ∀ v ∈ Y, X ∩ nb G c s v = Finset.bipartiteAbove G.Adj X v := by
      intro v _; ext u
      simp only [Finset.mem_inter, mem_nb, Finset.mem_bipartiteAbove, hX]; tauto
    have e2 : ∀ u ∈ X, Y ∩ nb G c (!s) u = Finset.bipartiteBelow G.Adj Y u := by
      intro v _; ext u
      simp only [Finset.mem_inter, mem_nb, Finset.mem_bipartiteBelow, hYd, G.adj_comm v u]; tauto
    rw [← Nat.cast_sum, ← Nat.cast_sum, Finset.sum_congr rfl fun v hv => congrArg _ (e1 v hv),
      e, Finset.sum_congr rfl fun u hu => congrArg _ (e2 u hu)]
  have hlow : (#(Y \ T) : ℝ) * g ≤ ∑ v ∈ Y, (#(X ∩ nb G c s v) : ℝ) := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.cast_nonneg _)
    rw [Finset.mem_sdiff] at hv
    have e1 := h.nb_other' (s := s) hv.2 (nb_side v hv.1)
    have e2 := h.inter_ge s _ _ (nb_side (G := G) (v := p)) (nb_side (G := G) (v := v))
    rw [hg]; linarith
  have hup : ∑ u ∈ X, (#(Y ∩ nb G c (!s) u) : ℝ) ≤ #P * #Y + #X * (β ^ 3 * n) := by
    have e1 : ∀ u ∈ X, (#(Y ∩ nb G c (!s) u) : ℝ) ≤ (if u ∈ P then (#Y : ℝ) else 0) + β ^ 3 * n := by
      intro u hu
      split_ifs with hu'
      · have : (#(Y ∩ nb G c (!s) u) : ℝ) ≤ #Y :=
          Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_left)
        have : 0 ≤ β ^ 3 * n := by positivity
        linarith
      · rw [hP, C_point rfl rfl, Finset.mem_filter] at hu'
        push Not at hu'
        rw [zero_add]
        exact (hu' hu).le
    refine (Finset.sum_le_sum e1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    have : (#(X ∩ P) : ℝ) ≤ #P := Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right)
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) #Y)
    linarith
  have hT : (#Y : ℝ) - #T ≤ #(Y \ T) := by
    have : #Y ≤ #(Y \ T) + #T := by have := Finset.le_card_sdiff T Y; omega
    have : (#Y : ℝ) ≤ #(Y \ T) + #T := by exact_mod_cast this
    linarith
  have hXn : (#X : ℝ) ≤ n := by rw [← h.card]; exact Nat.cast_le.2 (Finset.card_le_univ _)
  have hgn : g ≤ n := by
    have : 0 ≤ (sz c s + β - d) * n := mul_nonneg (by linarith [h.sz_ge s]) hn.le
    rw [hg]; linarith
  have hTn := h.card_T
  have hYpos : (0 : ℝ) < #Y := (mul_pos hβ hn).trans_le hy
  -- divide by `|Y| ≥ βn`
  have e1 : ((#Y : ℝ) - #T) * g ≤ #P * #Y + #X * (β ^ 3 * n) :=
    (mul_le_mul_of_nonneg_right hT h0.le).trans (hlow.trans (hdc.le.trans hup))
  have e2 : (#T : ℝ) * g ≤ 2 * β ^ 4 * n * n :=
    mul_le_mul hTn hgn h0.le (by positivity)
  have e3 : (#X : ℝ) * (β ^ 3 * n) ≤ n * (β ^ 3 * n) :=
    mul_le_mul_of_nonneg_right hXn (by positivity)
  have e4 : 2 * β ^ 4 * n * n + n * (β ^ 3 * n) ≤ 2 * β * n * #Y := by
    have f1 : 2 * β * n * (β * n) ≤ 2 * β * n * #Y := mul_le_mul_of_nonneg_left hy (by positivity)
    have f2 : 2 * β ^ 4 + β ^ 3 ≤ 2 * β ^ 2 := by
      have : β ^ 2 ≤ β := by nlinarith
      have : β ^ 3 ≤ β ^ 2 := by nlinarith [sq_nonneg β]
      have : β ^ 4 ≤ β ^ 2 * (1 / 1000) := by nlinarith [sq_nonneg β]
      nlinarith [sq_nonneg β]
    have f3 := mul_le_mul_of_nonneg_right f2 (mul_pos hn hn).le
    nlinarith
  have e5 : (g - 2 * β * n) * #Y ≤ #P * #Y := by nlinarith
  have e6 := le_of_mul_le_mul_right e5 hYpos
  rw [hg] at e6
  nlinarith [mul_pos hβ hn]

/-- **Lemma 3.** The weighted sum of the two sets of an object; `r` is the smaller part. -/
theorem weight (h : Cut G c T d β n) {r : Bool} (hr : sz c r ≤ sz c (!r)) {o : Bool → V}
    (ho : IsObj G c T o) :
    (d * (3 * d - 1) + (sz c r - d) ^ 2 - 30 * β) * n ≤
      (2 * d - sz c r) * #(C G c β n o (!r)) + (2 * d - sz c (!r)) * #(C G c β n o r) := by
  have hn := h.pos
  have hadd := h.sz_add r
  have ha := h.sz_ge r
  rcases ho with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨p, rfl⟩ : ∃ p, o = fun _ => p := ⟨o false, by ext b; cases b <;> simp [h1]⟩
    replace h2 : p ∈ T := h2
    have hown : ∀ s, β * n ≤ #(nb G c s p) := by
      intro s
      have e1 := (h.mem_T p).1 h2
      by_cases hs : c p = s
      · rwa [hs] at e1
      · have : s = !c p := by cases s <;> cases hh : c p <;> simp_all
        rw [this]
        exact e1.trans (Nat.cast_le.2 (h.cut p))
    have hdiv : ∀ t : ℝ, t / n * n = t := fun t => div_mul_cancel₀ t hn.ne'
    have hdeg := h.deg p
    rw [degree_eq G c r p] at hdeg
    push_cast at hdeg
    have a1 := h.C_ge_first p (!r) (hown _)
    have a2 := h.C_ge_first p r (hown _)
    have a3 := h.C_ge_second p (!r)
    have a4 := h.C_ge_second p r
    rw [Bool.not_not] at a3
    have key := weight_point (a := sz c r) (b := sz c (!r)) (x := #(nb G c (!r) p) / n)
      (y := #(nb G c r p) / n) (P := #(C G c β n (fun _ => p) (!r)) / n)
      (Q := #(C G c β n (fun _ => p) r) / n) h.d_gt h.d_lt h.β_pos h.β_le hadd hr ha
      (by rw [← add_div, le_div_iff₀ hn]; linarith)
      (by refine le_of_mul_le_mul_right ?_ hn; rw [hdiv]
          linarith [hdiv #(nb G c (!r) p)])
      (by intro hh; rw [le_div_iff₀ hn] at hh
          refine le_of_mul_le_mul_right ?_ hn; rw [hdiv]
          linarith [hdiv #(nb G c (!r) p), a3 hh])
      (by refine le_of_mul_le_mul_right ?_ hn; rw [hdiv]
          linarith [hdiv #(nb G c r p)])
      (by intro hh; rw [le_div_iff₀ hn] at hh
          refine le_of_mul_le_mul_right ?_ hn; rw [hdiv]
          linarith [hdiv #(nb G c r p), a4 hh])
      (by positivity)
    have := mul_le_mul_of_nonneg_right key hn.le
    rwa [add_mul, mul_assoc (2 * d - sz c r), mul_assoc (2 * d - sz c (!r)), hdiv, hdiv] at this
  · have hw := weight_product h.d_gt h.d_lt h.β_pos h.β_le (by linarith) ha
    have hb : sz c (!r) = 1 - sz c r := by linarith
    have hle := h.sz_le (!r)
    have hle' := h.sz_le r
    have d1 := h.d_gt
    have d2 := h.d_lt
    have b1 := h.β_pos
    have b2 := h.β_le
    have hside : ∀ s, c (o false) = !s → (2 * d - sz c s - 2 * β) * n ≤ #(C G c β n o s) := by
      intro s hs
      have : C G c β n o s = nb G c s (o false) ∩ nb G c s (o true) := by
        rw [C, ite_eq_right h1.ne, ite_eq_right (by rw [hs]; cases s <;> simp)]
      rw [this]
      exact h.common_ge h3 h4 hs (h2 ▸ hs)
    by_cases hc : c (o false) = r
    · have e1 := hside (!r) (by simpa using hc)
      have e2 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 2 * d - sz c r by linarith)
      have e3 : 0 ≤ (2 * d - sz c (!r)) * (#(C G c β n o r) : ℝ) :=
        mul_nonneg (by linarith) (Nat.cast_nonneg _)
      have e4 : (d * (3 * d - 1) + (sz c r - d) ^ 2 - 30 * β) * n ≤
          ((2 * d - sz c r) * (2 * d - sz c (!r) - 2 * β)) * n := by
        refine mul_le_mul_of_nonneg_right ?_ hn.le
        rw [hb]; nlinarith
      linarith
    · have e1 := hside r (by cases r <;> cases hh : c (o false) <;> simp_all)
      have e2 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 2 * d - sz c (!r) by linarith)
      have e3 : 0 ≤ (2 * d - sz c r) * (#(C G c β n o (!r)) : ℝ) :=
        mul_nonneg (by linarith) (Nat.cast_nonneg _)
      have e4 : (d * (3 * d - 1) + (sz c r - d) ^ 2 - 30 * β) * n ≤
          ((2 * d - sz c (!r)) * (2 * d - sz c r - 2 * β)) * n := by
        refine mul_le_mul_of_nonneg_right ?_ hn.le
        rw [hb]; nlinarith
      linarith

end Cut

end BlowupThresholdInterval
