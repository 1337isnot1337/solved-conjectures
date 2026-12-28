import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.WellFounded
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graded orders and the graphs of Briański, Davies and Walczak

A finite strict order with an additive length function `d` gives a graph for every `p` and every
set `S` of residues modulo `p`: `u < v` are adjacent if `d u v` lies in `S` modulo `p`. For the
order of an acyclic digraph with unique directed paths and `S = {x | x ≠ 0}` this is the graph
`D^(p)` of the written proof. Only the additivity of `d` is used.

* `Graded.cliqueNum_le`, `Graded.colorable`: Lemma 1 of the written proof
  (Lemmas 5 and 6 of Briański, Davies and Walczak).
* `Graded.cliqueNum_near_le`, `Graded.colorable_near`: the variant of Section 5 for clique
  numbers that need not be prime (their Lemmas 7 to 9).
-/

namespace FractionalChiBoundedness

open Finset SimpleGraph

/-- A strict order with a length function that is additive along the order. -/
structure Graded (V : Type*) where
  /-- The strict order. -/
  lt : V → V → Prop
  /-- The length. -/
  d : V → V → ℕ
  irrefl : ∀ v, ¬ lt v v
  trans : ∀ {u v w}, lt u v → lt v w → lt u w
  d_self : ∀ v, d v v = 0
  d_add : ∀ {u v w}, lt u v → lt v w → d u w = d u v + d v w

/-- The residues at circular distance between `1` and `n - 1` from `0`. -/
def near (p n : ℕ) : Set (ZMod p) := {x | x ≠ 0 ∧ (x.val < n ∨ p - n < x.val)}

namespace Graded

variable {V : Type*} (D : Graded V) {p : ℕ}

/-- `u < v` are adjacent if the length from `u` to `v` lies in `S` modulo `p`. -/
def graph (p : ℕ) (S : Set (ZMod p)) : SimpleGraph V where
  Adj u v := (D.lt u v ∧ (D.d u v : ZMod p) ∈ S) ∨ (D.lt v u ∧ (D.d v u : ZMod p) ∈ S)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by rcases h with h | h <;> exact D.irrefl v h.1⟩

/-- The order induced on the domain of an injection. -/
def comap {W : Type*} (f : W ↪ V) : Graded W where
  lt u v := D.lt (f u) (f v)
  d u v := D.d (f u) (f v)
  irrefl _ := D.irrefl _
  trans := D.trans
  d_self _ := D.d_self _
  d_add := D.d_add

theorem eq_graph_comap {W : Type*} {S : Set (ZMod p)} {G : SimpleGraph W}
    (f : G ↪g D.graph p S) : G = (D.comap f.toEmbedding).graph p S := by
  ext u v
  exact f.map_rel_iff.symm

variable {D} {S : Set (ZMod p)}

/-- `C` is a clique with first vertex `v`. -/
def IsFirst (D : Graded V) (p : ℕ) (S : Set (ZMod p)) (v : V) (C : Finset V) : Prop :=
  v ∈ C ∧ (D.graph p S).IsClique (C : Set V) ∧ ∀ w ∈ C, w ≠ v → D.lt v w

theorem exists_first [Finite V] {C : Finset V} (hC : (D.graph p S).IsClique (C : Set V))
    (hne : C.Nonempty) : ∃ v, D.IsFirst p S v C := by
  have : IsTrans V D.lt := ⟨fun _ _ _ => D.trans⟩
  have : Std.Irrefl D.lt := ⟨D.irrefl⟩
  obtain ⟨v, hv, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl D.lt).has_min (C : Set V) hne
  refine ⟨v, hv, hC, fun w hw hwv => ?_⟩
  rcases hC hw hv hwv with h | h
  · exact (hmin w hw h.1).elim
  · exact h.1

theorem IsFirst.add {v : V} {C : Finset V} (h : D.IsFirst p S v C) {x y : V} (hx : x ∈ C)
    (hxy : D.lt x y) : D.d v y = D.d v x + D.d x y := by
  by_cases hxv : x = v
  · subst hxv
    rw [D.d_self, zero_add]
  · exact D.d_add (h.2.2 x hx hxv) hxy

/-- The differences of the residues of a clique lie in `S`, in one of the two orders. -/
theorem IsFirst.sub_mem {v : V} {C : Finset V} (h : D.IsFirst p S v C) {x y : V} (hx : x ∈ C)
    (hy : y ∈ C) (hxy : x ≠ y) :
    (D.d v y : ZMod p) - D.d v x ∈ S ∨ (D.d v x : ZMod p) - D.d v y ∈ S := by
  rcases h.2.1 hx hy hxy with h' | h'
  · left
    rw [h.add hx h'.1]
    simpa using h'.2
  · right
    rw [h.add hy h'.1]
    simpa using h'.2

/-- The residue of a clique with first vertex `v`. -/
def res [DecidableEq V] (D : Graded V) (p : ℕ) (v : V) (C : Finset V) : Finset (ZMod p) :=
  C.image fun w => (D.d v w : ZMod p)

theorem IsFirst.injOn {v : V} {C : Finset V} (hS : (0 : ZMod p) ∉ S) (h : D.IsFirst p S v C) :
    Set.InjOn (fun w => (D.d v w : ZMod p)) C := by
  intro x hx y hy hxy
  by_contra hne
  simp only at hxy
  rcases h.sub_mem hx hy hne with h' | h' <;> simp [hxy] at h' <;> exact hS h'

theorem IsFirst.card_res [DecidableEq V] {v : V} {C : Finset V} (hS : (0 : ZMod p) ∉ S)
    (h : D.IsFirst p S v C) : (D.res p v C).card = C.card :=
  card_image_of_injOn (h.injOn hS)

/-- The clique number of `D^(p)` is at most `p`. -/
theorem cliqueNum_le [Finite V] [NeZero p] (D : Graded V) :
    (D.graph p {x | x ≠ 0}).cliqueNum ≤ p := by
  classical
  obtain ⟨C, hC⟩ := (D.graph p {x | x ≠ 0}).exists_isNClique_cliqueNum
  rcases C.eq_empty_or_nonempty with h0 | hne
  · rw [← hC.card_eq, h0]
    simp
  obtain ⟨v, hv⟩ := exists_first hC.isClique hne
  rw [← hC.card_eq, ← hv.card_res (by simp)]
  exact (card_le_univ _).trans (ZMod.card p).le

/-! ### Translates of a set of residues -/

/-- The translates of `B` that contain `0`. -/
def shifts (B : Finset (ZMod p)) : Finset (Finset (ZMod p)) :=
  B.image fun b => B.image (· - b)

theorem card_shifts_le (B : Finset (ZMod p)) : (shifts B).card ≤ B.card := card_image_le

theorem mem_shifts {B : Finset (ZMod p)} (h : 0 ∈ B) : B ∈ shifts B :=
  mem_image.2 ⟨0, h, by simp⟩

theorem shifts_image_add (B : Finset (ZMod p)) (e : ZMod p) :
    shifts (B.image (· + e)) = shifts B := by
  simp only [shifts, image_image]
  refine image_congr fun b _ => ?_
  simp only [Function.comp_def]
  exact image_congr fun x _ => by simp

theorem eq_univ_of_image_add [Fact p.Prime] {B : Finset (ZMod p)} {e : ZMod p} (he : e ≠ 0)
    (h0 : 0 ∈ B) (h : B.image (· + e) = B) : B = univ := by
  have key : ∀ n : ℕ, (n : ZMod p) * e ∈ B := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [← h, mem_image]
      exact ⟨_, ih, by push_cast; ring⟩
  refine eq_univ_of_forall fun x => ?_
  have := key (x * e⁻¹).val
  rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ he, mul_one] at this

/-! ### The colouring -/

theorem triple_eq {a b c a' b' c' : ℕ} (h1 : c < b) (h2 : b < a) (h1' : c' < b') (h2' : b' < a')
    (h : ({c, b, a} : Finset ℕ) = {c', b', a'}) : a = a' ∧ b = b' ∧ c = c' := by
  have e1 := Finset.ext_iff.1 h c
  have e2 := Finset.ext_iff.1 h b
  have e3 := Finset.ext_iff.1 h a
  have e4 := Finset.ext_iff.1 h c'
  have e5 := Finset.ext_iff.1 h b'
  have e6 := Finset.ext_iff.1 h a'
  simp only [mem_insert, mem_singleton, true_or, or_true, true_iff, iff_true] at *
  omega

/-- A graph with a proper labelling by triples `c < b ≤ a ≤ m` is `(m + 2 choose 3)`-colourable. -/
theorem colorable_of_triples {G : SimpleGraph V} {m : ℕ} (a b c : V → ℕ) (h1 : ∀ v, c v < b v)
    (h2 : ∀ v, b v ≤ a v) (h3 : ∀ v, a v ≤ m)
    (h : ∀ u v, G.Adj u v → a u = a v → b u = b v → c u = c v → False) :
    G.Colorable ((m + 2).choose 3) := by
  let f : V → {s // s ∈ powersetCard 3 (range (m + 2))} := fun v =>
    ⟨{c v, b v, a v + 1}, by
      have := h1 v; have := h2 v; have := h3 v
      rw [mem_powersetCard]
      refine ⟨?_, card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_range]
        omega
      all_goals omega⟩
  have hc := (Coloring.mk (G := G) f fun {u v} huv he => by
    obtain ⟨e1, e2, e3⟩ := triple_eq (h1 u) (Nat.lt_succ_of_le (h2 u)) (h1 v)
      (Nat.lt_succ_of_le (h2 v)) (Subtype.ext_iff.1 he)
    exact h u v huv (by omega) e2 e3).colorable
  simpa using hc

/-- **Lemma 1.** If the clique number `m` of `D^(p)` is smaller than the prime `p`, then the
chromatic number is at most `(m + 2 choose 3)`. -/
theorem colorable [Finite V] [Fact p.Prime] (D : Graded V)
    (hm : (D.graph p {x | x ≠ 0}).cliqueNum < p) :
    (D.graph p {x | x ≠ 0}).Colorable (((D.graph p {x | x ≠ 0}).cliqueNum + 2).choose 3) := by
  classical
  have := Fintype.ofFinite V
  set S : Set (ZMod p) := {x | x ≠ 0} with hS
  have hS0 : (0 : ZMod p) ∉ S := by simp [hS]
  set G := D.graph p S with hG
  -- the largest size of a clique with a given first vertex
  let fam : V → Finset (Finset V) := fun v => univ.filter fun C => D.IsFirst p S v C
  let a : V → ℕ := fun v => (fam v).sup card
  have hsing : ∀ v, D.IsFirst p S v {v} := fun v => by simp [IsFirst]
  have hle : ∀ v C, D.IsFirst p S v C → C.card ≤ a v := fun v C h =>
    le_sup (f := card) (by simpa [fam] using h)
  have hex : ∀ v, ∃ C, D.IsFirst p S v C ∧ C.card = a v := fun v => by
    obtain ⟨C, hC, h⟩ := exists_mem_eq_sup (fam v) ⟨{v}, by simpa [fam] using hsing v⟩ card
    exact ⟨C, by simpa [fam] using hC, h.symm⟩
  have ham : ∀ v, a v ≤ G.cliqueNum := fun v => by
    obtain ⟨C, hC, h⟩ := hex v
    exact h ▸ hC.2.1.card_le_cliqueNum
  let B : V → Finset (ZMod p) := fun v =>
    univ.filter fun x => ∀ C, D.IsFirst p S v C → C.card = a v → x ∈ D.res p v C
  have hB0 : ∀ v, 0 ∈ B v := fun v => by
    simp only [B, mem_filter, mem_univ, true_and]
    exact fun C hC _ => mem_image.2 ⟨v, hC.1, by simp [D.d_self]⟩
  have hBa : ∀ v, (B v).card ≤ a v := fun v => by
    obtain ⟨C, hC, h⟩ := hex v
    rw [← h, ← hC.card_res hS0]
    exact card_le_card fun x hx => (mem_filter.1 hx).2 C hC h
  let c : V → ℕ := fun v => (shifts (B v)).toList.idxOf (B v)
  -- the main step
  have main : ∀ u v, D.lt u v → (D.d u v : ZMod p) ∈ S → a u = a v → (B u).card = (B v).card →
      c u = c v → False := by
    intro u v huv he hau hb hc
    have hsub : B u ⊆ (B v).image (· + (D.d u v : ZMod p)) := by
      intro x hx
      refine mem_image.2 ⟨x - D.d u v, ?_, by simp⟩
      simp only [B, mem_filter, mem_univ, true_and]
      intro C hC hCa
      have huC : u ∉ C := fun h => by
        by_cases huv' : u = v
        · exact D.irrefl v (huv' ▸ huv)
        · exact D.irrefl u (D.trans huv (hC.2.2 u h huv'))
      have hlt : ∀ w ∈ C, D.lt u w := fun w hw => by
        by_cases hwv : w = v
        · exact hwv ▸ huv
        · exact D.trans huv (hC.2.2 w hw hwv)
      have hdu : ∀ w ∈ C, D.d u w = D.d u v + D.d v w := fun w hw => by
        by_cases hwv : w = v
        · rw [hwv, D.d_self, add_zero]
        · exact D.d_add huv (hC.2.2 w hw hwv)
      -- adding `u` to a part of `C`
      have hins : ∀ C' ⊆ C, (∀ w ∈ C', (D.d v w : ZMod p) ≠ -(D.d u v : ZMod p)) →
          D.IsFirst p S u (insert u C') := by
        intro C' hC' hne
        refine ⟨mem_insert_self _ _, ?_, ?_⟩
        · rw [coe_insert, isClique_insert]
          refine ⟨hC.2.1.subset (by exact_mod_cast hC'), fun w hw _ => .inl ⟨hlt w (hC' hw), ?_⟩⟩
          rw [hdu w (hC' hw), hS, Set.mem_ofPred_eq]
          push_cast
          intro h0
          exact hne w hw (by linear_combination h0)
        · intro w hw hwu
          exact hlt w (hC' ((mem_insert.1 hw).resolve_left hwu))
      obtain ⟨w, hw, hwe⟩ : ∃ w ∈ C, (D.d v w : ZMod p) = -(D.d u v : ZMod p) := by
        by_contra! hno
        have := hle u _ (hins C Subset.rfl hno)
        rw [card_insert_of_notMem huC] at this
        omega
      have hw' := hins (C.erase w) (erase_subset _ _) fun w' hw' h =>
        (mem_erase.1 hw').1 (hC.injOn hS0 (mem_erase.1 hw').2 hw (h.trans hwe.symm))
      have hcard : (insert u (C.erase w)).card = a u := by
        rw [card_insert_of_notMem fun h => huC (mem_erase.1 h).2, card_erase_of_mem hw, hau, ← hCa]
        have := card_pos.2 ⟨w, hw⟩
        omega
      obtain ⟨y, hy, hyx⟩ := mem_image.1 ((mem_filter.1 hx).2 _ hw' hcard)
      rw [← hyx]
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_image.2 ⟨w, hw, by simp [hwe, D.d_self]⟩
      · refine mem_image.2 ⟨y, (mem_erase.1 hy).2, ?_⟩
        rw [hdu y (mem_erase.1 hy).2]
        push_cast
        ring
    have hinj : ((B v).image (· + (D.d u v : ZMod p))).card = (B v).card :=
      card_image_of_injective _ (add_left_injective _)
    have heq := eq_of_subset_of_card_le hsub (by rw [hinj, hb])
    have hsh : shifts (B u) = shifts (B v) := by rw [heq, shifts_image_add]
    have hBB : B u = B v := by
      have h1 : B u ∈ (shifts (B v)).toList := by
        rw [mem_toList, ← hsh]
        exact mem_shifts (hB0 u)
      simp only [c, hsh] at hc
      exact (List.idxOf_inj h1).1 hc
    have huniv := eq_univ_of_image_add he (hB0 v) (heq.symm.trans hBB)
    have h1 := hBa v
    have h2 := ham v
    rw [huniv, card_univ, ZMod.card] at h1
    omega
  refine colorable_of_triples a (fun v => (B v).card) c (fun v => ?_) hBa ham ?_
  · refine lt_of_lt_of_le ?_ (card_shifts_le (B v))
    rw [← length_toList]
    exact List.idxOf_lt_length_of_mem (mem_toList.2 (mem_shifts (hB0 v)))
  · intro u v huv ha hb hc
    rcases huv with h | h
    · exact main u v h.1 h.2 ha hb hc
    · exact main v u h.1 h.2 ha.symm hb.symm hc.symm

/-! ### Residues near zero -/

theorem near_subset (p n : ℕ) : near p n ⊆ {x | x ≠ 0} := fun _ h => h.1

theorem graph_mono (D : Graded V) {S T : Set (ZMod p)} (h : S ⊆ T) : D.graph p S ≤ D.graph p T := by
  intro u v huv
  rcases huv with h' | h'
  · exact .inl ⟨h'.1, h h'.2⟩
  · exact .inr ⟨h'.1, h h'.2⟩

theorem not_near [NeZero p] {n : ℕ} (hn : 0 < n) (hp : 2 * n ≤ p) {x y : ZMod p}
    (h : y.val = x.val + (p - n)) : y - x ∉ near p n ∧ x - y ∉ near p n := by
  have h1 : y - x = ((p - n : ℕ) : ZMod p) := by
    rw [← ZMod.natCast_zmod_val y, h]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have h2 : x - y = ((n : ℕ) : ZMod p) := by
    rw [← neg_sub, h1, Nat.cast_sub (by omega)]
    simp
  constructor
  · rw [h1]
    rintro ⟨-, h⟩
    rw [ZMod.val_natCast_of_lt (by omega)] at h
    omega
  · rw [h2]
    rintro ⟨-, h⟩
    rw [ZMod.val_natCast_of_lt (by omega)] at h
    omega

/-- The clique number of the graph for the residues at circular distance less than `n` is at most
`n`. -/
theorem cliqueNum_near_le [Finite V] {n : ℕ} (hn : 0 < n) (hp : 2 * n ≤ p) (D : Graded V) :
    (D.graph p (near p n)).cliqueNum ≤ n := by
  classical
  have : NeZero p := ⟨by omega⟩
  obtain ⟨C, hC⟩ := (D.graph p (near p n)).exists_isNClique_cliqueNum
  rcases C.eq_empty_or_nonempty with h0 | hne
  · rw [← hC.card_eq, h0]
    simp
  obtain ⟨v, hv⟩ := exists_first hC.isClique hne
  have h0 : (0 : ZMod p) ∉ near p n := fun h => h.1 rfl
  rw [← hC.card_eq, ← card_range n]
  let g : V → ℕ := fun w =>
    if (D.d v w : ZMod p).val < n then (D.d v w : ZMod p).val else (D.d v w : ZMod p).val - (p - n)
  have hpos : ∀ w ∈ C, ¬ (D.d v w : ZMod p).val < n → p - n < (D.d v w : ZMod p).val := by
    intro w hw h
    have hwv : w ≠ v := by
      rintro rfl
      simp [D.d_self] at h
      omega
    rcases hv.2.1 hv.1 hw hwv.symm with h' | h'
    · exact h'.2.2.resolve_left h
    · exact (D.irrefl v (D.trans (hv.2.2 w hw hwv) h'.1)).elim
  refine card_le_card_of_injOn g (fun w hw => ?_) (fun x hx y hy hxy => ?_)
  · have := ZMod.val_lt (D.d v w : ZMod p)
    simp only [g, coe_range, Set.mem_Iio]
    split_ifs with h <;> omega
  · by_contra hne
    have hd := hv.sub_mem hx hy hne
    have hval : (D.d v x : ZMod p).val ≠ (D.d v y : ZMod p).val := fun h =>
      hne (hv.injOn h0 hx hy (ZMod.val_injective p h))
    have hx' := hpos x hx
    have hy' := hpos y hy
    simp only [g] at hxy
    split_ifs at hxy with h1 h2 h2
    · exact hval hxy
    · have := not_near hn hp (x := (D.d v x : ZMod p)) (y := D.d v y) (by have := hy' h2; omega)
      tauto
    · have := not_near hn hp (x := (D.d v y : ZMod p)) (y := D.d v x) (by have := hx' h1; omega)
      tauto
    · have := hx' h1; have := hy' h2
      omega

/-- A clique of `D^(p)` with `q` vertices contains a clique for the residues at circular distance
less than `n` with at least `n q / p` vertices. -/
theorem cliqueNum_mul_le [Finite V] {n : ℕ} (hp : n < p) (D : Graded V) :
    n * (D.graph p {x | x ≠ 0}).cliqueNum ≤ p * (D.graph p (near p n)).cliqueNum := by
  classical
  have : NeZero p := ⟨by omega⟩
  obtain ⟨C, hC⟩ := (D.graph p {x | x ≠ 0}).exists_isNClique_cliqueNum
  rcases C.eq_empty_or_nonempty with h0 | hne
  · rw [← hC.card_eq, h0]
    simp
  obtain ⟨v, hv⟩ := exists_first hC.isClique hne
  have h0 : (0 : ZMod p) ∉ {x : ZMod p | x ≠ 0} := by simp
  let J : ZMod p → Finset V := fun i => C.filter fun w => ((D.d v w : ZMod p) - i).val < n
  have hJ : ∀ i, (J i).card ≤ (D.graph p (near p n)).cliqueNum := by
    intro i
    refine IsClique.card_le_cliqueNum (t := J i) ?_
    have hdiff : ∀ x ∈ J i, ∀ y ∈ J i, (D.d v x : ZMod p) - D.d v y ≠ 0 →
        (D.d v x : ZMod p) - D.d v y ∈ near p n := by
      intro x hx y hy h
      refine ⟨h, ?_⟩
      have hx := (mem_filter.1 hx).2
      have hy := (mem_filter.1 hy).2
      generalize (D.d v x : ZMod p) = s at *
      generalize (D.d v y : ZMod p) = t at *
      have e : s - t = (s - i) - (t - i) := by ring
      rcases le_or_gt (t - i).val (s - i).val with hl | hl
      · left
        rw [e, ZMod.val_sub hl]
        omega
      · right
        have : (t - s).val = (t - i).val - (s - i).val := by
          rw [← ZMod.val_sub hl.le]
          congr 1
          ring
        rw [← neg_sub, ZMod.neg_val, ite_eq_right (by rw [← neg_sub]; exact neg_ne_zero.2 h), this]
        omega
    intro x hx y hy hxy
    have hxC := (mem_filter.1 hx).1
    have hyC := (mem_filter.1 hy).1
    rcases hv.2.1 hxC hyC hxy with h' | h'
    · refine .inl ⟨h'.1, ?_⟩
      have e : (D.d x y : ZMod p) = D.d v y - D.d v x := by
        rw [hv.add hxC h'.1]
        simp
      rw [e]
      exact hdiff y hy x hx (e ▸ h'.2)
    · refine .inr ⟨h'.1, ?_⟩
      have e : (D.d y x : ZMod p) = D.d v x - D.d v y := by
        rw [hv.add hyC h'.1]
        simp
      rw [e]
      exact hdiff x hx y hy (e ▸ h'.2)
  have hcount : ∑ i, (J i).card = C.card * n := by
    simp only [J, card_filter]
    rw [sum_comm, sum_const_nat]
    intro w _
    rw [← card_filter]
    have : (univ.filter fun i : ZMod p => ((D.d v w : ZMod p) - i).val < n)
        = (range n).image fun j : ℕ => (D.d v w : ZMod p) - j := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
      constructor
      · intro h
        exact ⟨_, h, by simp⟩
      · rintro ⟨j, hj, rfl⟩
        rwa [sub_sub_cancel, ZMod.val_natCast_of_lt (hj.trans hp)]
    rw [this, card_image_of_injOn, card_range]
    intro j hj j' hj' h
    simp only [coe_range, Set.mem_Iio] at hj hj'
    have := congrArg ZMod.val (sub_right_injective h)
    simpa [ZMod.val_natCast_of_lt (hj.trans hp), ZMod.val_natCast_of_lt (hj'.trans hp)] using this
  calc n * (D.graph p {x | x ≠ 0}).cliqueNum = ∑ i, (J i).card := by
        rw [hcount, hC.card_eq, mul_comm]
    _ ≤ ∑ _i : ZMod p, (D.graph p (near p n)).cliqueNum := sum_le_sum fun i _ => hJ i
    _ = _ := by simp [ZMod.card]

/-- If `2n < p < 3n` for the prime `p` and the clique number `m` for the residues at circular
distance less than `n` is smaller than `n`, then the chromatic number is at most
`(3m + 1 choose 3)`. -/
theorem colorable_near [Finite V] [Fact p.Prime] {n : ℕ} (hp : 2 * n < p) (hp' : p < 3 * n)
    (D : Graded V) (hm : (D.graph p (near p n)).cliqueNum < n) :
    (D.graph p (near p n)).Colorable ((3 * (D.graph p (near p n)).cliqueNum + 1).choose 3) := by
  have h := D.cliqueNum_mul_le (p := p) (n := n) (by omega)
  set m := (D.graph p (near p n)).cliqueNum
  set q := (D.graph p {x | x ≠ 0}).cliqueNum with hq
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · have hV : IsEmpty V := by
      by_contra hV
      rw [not_isEmpty_iff] at hV
      exact cliqueNum_ne_zero_of_finite (D.graph p (near p n)) h0
    exact Colorable.of_isEmpty _
  have h1 : q < p := by
    by_contra! h'
    have := Nat.mul_le_mul_left n h'
    have := Nat.mul_lt_mul_of_pos_left hm (show 0 < p by omega)
    linarith [Nat.mul_comm n p]
  have h2 : q < 3 * m := by
    by_contra! h'
    have := Nat.mul_le_mul_left n h'
    have := Nat.mul_lt_mul_of_pos_right hp' hpos
    nlinarith
  exact ((D.colorable h1).mono_left (D.graph_mono (near_subset p n))).mono
    (Nat.choose_le_choose 3 (by omega))

end Graded

end FractionalChiBoundedness
