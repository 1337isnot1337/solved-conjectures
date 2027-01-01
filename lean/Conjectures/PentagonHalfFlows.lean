/-
Compatible half-flow pairs on cubic graphs with a pentagon 2-factor, after
`results/tutte-five-flow-short-cycle-factors/PROOF.md`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Combinatorics.Hall.Basic

namespace PentagonHalfFlows

open Finset

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The vertices: a pentagon and a position on it. -/
abbrev Stub (C : Type*) := C × Fin 5

/-- A flow compatible with the factor. The matching is the involution `m`; `b v` is the flow
leaving `v` along its matching edge and `y (c, i)` the flow on the pentagon edge from
position `i` to the next one. -/
structure HalfFlow (m : Stub C → Stub C) where
  b : Stub C → ℤ
  y : Stub C → ℤ
  anti : ∀ v, b (m v) = -b v
  heavy : ∀ v, 2 ≤ |b v| ∧ |b v| ≤ 3
  small : ∀ v, |y v| ≤ 3
  conserve : ∀ c i, y (c, i) - y (c, i - 1) + b (c, i) = 0

/-- The quotient multigraph is bipartite. -/
def QuotientBipartite (m : Stub C → Stub C) : Prop :=
  ∃ col : C → Bool, ∀ v : Stub C, col (m v).1 = !col v.1

/-- The five heavy values at a pentagon which sum to zero. -/
def pattern (v : Fin 5 → Fin 4) (i : Fin 5) : ℤ := ![-3, -2, 2, 3] (v i)

/-- Five values of absolute value two or three summing to zero are two equal threes and
three twos of the opposite sign. -/
theorem local_shape (f : Fin 5 → ℤ) (heavy : ∀ i, 2 ≤ |f i| ∧ |f i| ≤ 3)
    (zero : ∑ i, f i = 0) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ i, f i = 3 * s ∨ f i = -2 * s := by
  have key : ∀ v : Fin 5 → Fin 4, ∑ i, pattern v i = 0 →
      (∀ i, pattern v i = 3 ∨ pattern v i = -2) ∨
        ∀ i, pattern v i = -3 ∨ pattern v i = 2 := by
    decide +kernel
  have code : ∀ i, ∃ k : Fin 4, ![-3, -2, 2, 3] k = f i := by
    intro i
    obtain ⟨h2, h3⟩ := heavy i
    rw [abs_le] at h3
    rcases le_abs.1 h2 with h | h
    · rcases (show f i = 2 ∨ f i = 3 by omega) with e | e
      · exact ⟨2, e ▸ rfl⟩
      · exact ⟨3, e ▸ rfl⟩
    · rcases (show f i = -2 ∨ f i = -3 by omega) with e | e
      · exact ⟨1, e ▸ rfl⟩
      · exact ⟨0, e ▸ rfl⟩
  choose v hv using code
  have e : f = pattern v := funext fun i => (hv i).symm
  rw [e] at zero ⊢
  rcases key v zero with h | h
  · exact ⟨1, Or.inl rfl, fun i => by simpa using h i⟩
  · exact ⟨-1, Or.inr rfl, fun i => by simpa using h i⟩

omit [Fintype C] [DecidableEq C] in
theorem bipartite_of_halfFlow {m : Stub C → Stub C} (F : HalfFlow m) : QuotientBipartite m := by
  have zero : ∀ c, ∑ i, F.b (c, i) = 0 := by
    intro c
    have h := Finset.sum_eq_zero (s := univ) fun i (_ : i ∈ univ) => F.conserve c i
    rw [sum_add_distrib, sum_sub_distrib] at h
    have shift : ∑ i : Fin 5, F.y (c, i - 1) = ∑ i, F.y (c, i) :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin 5)) fun i => F.y (c, i)
    omega
  choose s unit shape using fun c => local_shape (fun i => F.b (c, i)) (fun i => F.heavy _) (zero c)
  have flip : ∀ v : Stub C, s (m v).1 = -s v.1 := by
    intro v
    have h1 := shape v.1 v.2
    have h2 := shape (m v).1 (m v).2
    rw [Prod.mk.eta] at h1 h2
    rw [F.anti] at h2
    have u1 := unit v.1
    have u2 := unit (m v).1
    omega
  refine ⟨fun c => decide (s c = 1), fun v => ?_⟩
  change decide (s (m v).1 = 1) = !decide (s v.1 = 1)
  rw [flip]
  rcases unit v.1 with h | h <;> rw [h] <;> decide

omit [Fintype C] in
/-- Hall's theorem for a set of matching ends which has `k` elements at every pentagon of
one side and receives `k` at every pentagon of the other. -/
theorem exists_system {m : Stub C → Stub C} (col : C → Bool)
    (flip : ∀ v : Stub C, col (m v).1 = !col v.1) (T : Finset (Stub C)) (k : ℕ) (k0 : 0 < k)
    (left : ∀ c, col c = true → #(T.filter fun v => v.1 = c) = k)
    (right : ∀ d, col d = false → #(T.filter fun v => (m v).1 = d) ≤ k) :
    ∃ f : {c : C // col c = true} → Stub C, (∀ c, f c ∈ T ∧ (f c).1 = c.1) ∧
      Function.Injective fun c => (m (f c)).1 := by
  let N : {c : C // col c = true} → Finset C := fun c =>
    (T.filter fun v => v.1 = c.1).image fun v => (m v).1
  have hall : ∀ S : Finset {c : C // col c = true}, #S ≤ #(S.biUnion N) := by
    intro S
    set U := S.biUnion fun c => T.filter fun v => v.1 = c.1 with hU
    have cardU : #U = k * #S := by
      rw [hU, card_biUnion, sum_const_nat fun c _ => left c.1 c.2, Nat.mul_comm]
      intro a _ b _ ne
      rw [Function.onFun, disjoint_left]
      intro v ha hb
      rw [mem_filter] at ha hb
      exact ne (Subtype.ext (ha.2.symm.trans hb.2))
    have le : #U ≤ k * #(S.biUnion N) := by
      refine card_le_mul_card_image_of_maps_to (f := fun v => (m v).1) (fun v hv => ?_) k
        fun d hd => ?_
      · obtain ⟨c, hc, hv⟩ := mem_biUnion.1 hv
        exact mem_biUnion.2 ⟨c, hc, mem_image_of_mem _ hv⟩
      · obtain ⟨c, -, hd⟩ := mem_biUnion.1 hd
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hd
        rw [mem_filter] at hv
        have off : col (m v).1 = false := by rw [flip, hv.2, c.2]; rfl
        refine (card_le_card fun w hw => ?_).trans (right _ off)
        rw [mem_filter] at hw ⊢
        obtain ⟨c', -, hw'⟩ := mem_biUnion.1 hw.1
        exact ⟨(mem_filter.1 hw').1, hw.2⟩
    exact Nat.le_of_mul_le_mul_left (cardU ▸ le) k0
  obtain ⟨g, ginj, gmem⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 hall
  choose f hf using fun c => mem_image.1 (gmem c)
  refine ⟨f, fun c => mem_filter.1 (hf c).1, fun a b h => ginj ?_⟩
  rw [← (hf a).2, ← (hf b).2]
  exact h

/-- A bipartite quotient has a set of matching edges meeting every pentagon twice. -/
theorem exists_two_factor {m : Stub C → Stub C} (invol : Function.Involutive m)
    (col : C → Bool) (flip : ∀ v : Stub C, col (m v).1 = !col v.1) :
    ∃ H : Finset (Stub C), (∀ v ∈ H, m v ∈ H) ∧ ∀ c, #(H.filter fun v => v.1 = c) = 2 := by
  have inj := invol.injective
  -- the number of matching ends arriving at a pentagon is five
  have five : ∀ d : C, #(univ.filter fun v : Stub C => v.1 = d) = 5 := by
    intro d
    have : (univ.filter fun v : Stub C => v.1 = d) = univ.image fun i : Fin 5 => (d, i) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨v.2, by rw [← h]⟩, fun ⟨i, h⟩ => h ▸ rfl⟩
    rw [this, card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, card_univ,
      Fintype.card_fin]
  have arrive : ∀ d : C, #(univ.filter fun v => (m v).1 = d) = 5 := by
    intro d
    refine Eq.trans ?_ (five d)
    exact card_bij' (fun v _ => m v) (fun v _ => m v) (fun v hv => by simpa using hv)
      (fun v hv => by simpa [invol v] using hv) (fun v _ => invol v) fun v _ => invol v
  -- the two sides have the same size
  set L := univ.filter fun c => col c = true with hL
  set R := univ.filter fun c => col c = false with hR
  obtain ⟨f, f1, finj⟩ := exists_system col flip univ 5 (by omega)
    (fun c _ => five c) fun d _ => (arrive d).le
  let g : {c : C // col c = true} → C := fun c => (m (f c)).1
  have gR : ∀ c, col (g c) = false := fun c => by
    change col (m (f c)).1 = false
    rw [flip, (f1 c).2, c.2]; rfl
  have card : #R ≤ #L := by
    have : #(R.biUnion fun d => univ.filter fun v : Stub C => v.1 = d) ≤
        #(L.biUnion fun c => univ.filter fun v : Stub C => v.1 = c) := by
      refine card_le_card_of_injOn m (fun v hv => ?_) inj.injOn
      rw [mem_coe, mem_biUnion] at hv
      obtain ⟨d, hd, hv⟩ := hv
      rw [hR, mem_filter] at hd
      rw [mem_filter] at hv
      refine mem_coe.2 (mem_biUnion.2 ⟨(m v).1, ?_, by simp⟩)
      rw [hL, mem_filter, flip, hv.2, hd.2]
      exact ⟨mem_univ _, rfl⟩
    have size : ∀ A : Finset C,
        #(A.biUnion fun c => univ.filter fun v : Stub C => v.1 = c) = 5 * #A := by
      intro A
      rw [card_biUnion, sum_const_nat fun c _ => five c, Nat.mul_comm]
      intro a _ b _ ne
      rw [Function.onFun, disjoint_left]
      intro v ha hb
      rw [mem_filter] at ha hb
      exact ne (ha.2.symm.trans hb.2)
    rw [size, size] at this
    omega
  have onto : ∀ d, col d = false → ∃ c, g c = d := by
    intro d hd
    have : univ.image g = R := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨c, -, rfl⟩ := mem_image.1 hx
        rw [hR, mem_filter]
        exact ⟨mem_univ _, gR c⟩
      · rw [card_image_of_injective _ finj, card_univ, Fintype.card_subtype, ← hL]
        exact card
    have mem : d ∈ R := by rw [hR, mem_filter]; exact ⟨mem_univ _, hd⟩
    rw [← this] at mem
    obtain ⟨c, -, h⟩ := mem_image.1 mem
    exact ⟨c, h⟩
  -- a second system among the remaining ends
  set T := univ.filter fun v : Stub C => ∀ c, v ≠ f c ∧ v ≠ m (f c)
  have leftT : ∀ c, col c = true → #(T.filter fun v => v.1 = c) = 4 := by
    intro c hc
    have : T.filter (fun v => v.1 = c) = (univ.filter fun v => v.1 = c).erase (f ⟨c, hc⟩) := by
      ext v
      simp only [T, mem_filter, mem_erase, mem_univ, true_and]
      constructor
      · exact fun h => ⟨(h.1 ⟨c, hc⟩).1, h.2⟩
      · rintro ⟨ne, rfl⟩
        refine ⟨fun c' => ⟨fun e => ne ?_, fun e => ?_⟩, rfl⟩
        · have : c' = ⟨v.1, hc⟩ :=
            Subtype.ext (show c'.1 = v.1 from (f1 c').2.symm.trans (congrArg Prod.fst e.symm))
          exact e.trans (congrArg f this)
        · have := congrArg (fun w => col w.1) e
          change col v.1 = col (g c') at this
          rw [hc, gR] at this
          exact Bool.noConfusion this
    rw [this, card_erase_of_mem, five]
    rw [mem_filter]
    exact ⟨mem_univ _, (f1 _).2⟩
  have rightT : ∀ d, col d = false → #(T.filter fun v => (m v).1 = d) ≤ 4 := by
    intro d hd
    obtain ⟨c, hc⟩ := onto d hd
    have : T.filter (fun v => (m v).1 = d) ⊆
        (univ.filter fun v => (m v).1 = d).erase (f c) := by
      intro v hv
      simp only [T, mem_filter, mem_univ, true_and] at hv
      rw [mem_erase, mem_filter]
      exact ⟨(hv.1 c).1, mem_univ _, hv.2⟩
    refine (card_le_card this).trans ?_
    rw [card_erase_of_mem, arrive]
    rw [mem_filter]
    exact ⟨mem_univ _, hc⟩
  obtain ⟨h, h1, hinj⟩ := exists_system col flip T 4 (by omega) leftT rightT
  have apart : ∀ a b, h a ≠ f b ∧ h a ≠ m (f b) := fun a b => by
    have := (h1 a).1
    simp only [T, mem_filter, mem_univ, true_and] at this
    exact this b
  set A := univ.image f ∪ univ.image h with hA
  refine ⟨A ∪ A.image m, fun v hv => ?_, fun c => ?_⟩
  · rcases mem_union.1 hv with hv | hv
    · exact mem_union_right _ (mem_image_of_mem _ hv)
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      rw [invol]
      exact mem_union_left _ hw
  have side : ∀ v ∈ A, col v.1 = true := by
    intro v hv
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨a, -, rfl⟩ := mem_image.1 hv
    · rw [(f1 a).2]; exact a.2
    · rw [(h1 a).2]; exact a.2
  have other : ∀ v ∈ A.image m, col v.1 = false := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    rw [flip, side w hw]; rfl
  cases hc : col c
  · obtain ⟨a, ha⟩ := onto c hc
    have hc' : col c = false := hc
    obtain ⟨b, hb⟩ : ∃ b, (m (h b)).1 = c := by
      have : univ.image (fun b => (m (h b)).1) = R := by
        refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨b, -, rfl⟩ := mem_image.1 hx
          rw [hR, mem_filter, flip, (h1 b).2, b.2]
          exact ⟨mem_univ _, rfl⟩
        · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_subtype, ← hL]
          exact card
      have mem : c ∈ R := by rw [hR, mem_filter]; exact ⟨mem_univ _, hc'⟩
      rw [← this] at mem
      obtain ⟨b, -, e⟩ := mem_image.1 mem
      exact ⟨b, e⟩
    have : (A ∪ A.image m).filter (fun v => v.1 = c) = {m (f a), m (h b)} := by
      ext v
      rw [mem_filter, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv | hv, e⟩
        · have := side v hv
          rw [e, hc] at this
          exact Bool.noConfusion this
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
        rcases mem_union.1 hw with hw | hw <;> obtain ⟨x, -, rfl⟩ := mem_image.1 hw
        · exact Or.inl (by rw [finj (show (m (f x)).1 = (m (f a)).1 from e.trans ha.symm)])
        · exact Or.inr (by rw [hinj (show (m (h x)).1 = (m (h b)).1 from e.trans hb.symm)])
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))),
            ha⟩
        · exact ⟨Or.inr (mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))),
            hb⟩
    rw [this, card_pair]
    exact fun e => (apart b a).1 (inj e).symm
  · have : (A ∪ A.image m).filter (fun v => v.1 = c) = {f ⟨c, hc⟩, h ⟨c, hc⟩} := by
      ext v
      rw [mem_filter, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv | hv, e⟩
        · rcases mem_union.1 hv with hv | hv <;> obtain ⟨x, -, rfl⟩ := mem_image.1 hv
          · have : x = ⟨c, hc⟩ := Subtype.ext ((f1 x).2.symm.trans e)
            exact Or.inl (by rw [this])
          · have : x = ⟨c, hc⟩ := Subtype.ext ((h1 x).2.symm.trans e)
            exact Or.inr (by rw [this])
        · have := other v hv
          rw [e, hc] at this
          exact Bool.noConfusion this
      · rintro (rfl | rfl)
        · exact ⟨Or.inl (mem_union_left _ (mem_image_of_mem _ (mem_univ _))), (f1 _).2⟩
        · exact ⟨Or.inl (mem_union_right _ (mem_image_of_mem _ (mem_univ _))), (h1 _).2⟩
    rw [this, card_pair]
    exact fun e => (apart _ _).1 e.symm

/-- The matching values at a pentagon with sign `s` whose two threes are at `S`. -/
def values (s : Bool) (S : Fin 5 → Bool) (i : Fin 5) : ℤ :=
  (if s then 1 else -1) * if S i then 3 else -2

/-- The sum of the matching values up to position `i`. -/
def upTo (f : Fin 5 → ℤ) (i : Fin 5) : ℤ := (((List.finRange 5).take (i.val + 1)).map f).sum

set_option maxRecDepth 100000 in
/-- Any cyclic placement of the two threes extends to pentagon flows of size at most three:
a translate of the negated prefix sums. -/
theorem extend_pentagon (s : Bool) (S : Fin 5 → Bool) (two : #(univ.filter fun i => S i) = 2) :
    ∃ y : Fin 5 → ℤ, (∀ i, -3 ≤ y i ∧ y i ≤ 3) ∧
      ∀ i, y i - y (i - 1) + values s S i = 0 := by
  have key : ∀ (s : Bool) (S : Fin 5 → Bool), #(univ.filter fun i => S i) = 2 →
      ∃ t : Fin 7, ∀ i : Fin 5,
        (-3 ≤ (t : ℤ) - 3 - upTo (values s S) i ∧ (t : ℤ) - 3 - upTo (values s S) i ≤ 3) ∧
          upTo (values s S) (i - 1) - upTo (values s S) i + values s S i = 0 := by
    decide +kernel
  obtain ⟨t, ht⟩ := key s S two
  refine ⟨fun i => (t : ℤ) - 3 - upTo (values s S) i, fun i => (ht i).1, fun i => ?_⟩
  have := (ht i).2
  dsimp only
  omega

theorem halfFlow_of_bipartite {m : Stub C → Stub C} (invol : Function.Involutive m)
    (bip : QuotientBipartite m) : Nonempty (HalfFlow m) := by
  obtain ⟨col, flip⟩ := bip
  obtain ⟨H, closed, two⟩ := exists_two_factor invol col flip
  let S : C → Fin 5 → Bool := fun c i => decide ((c, i) ∈ H)
  have count : ∀ c, #(univ.filter fun i => S c i) = 2 := by
    intro c
    rw [← two c]
    refine card_bij (fun i _ => (c, i)) (fun i hi => ?_) (fun a _ b _ h => (Prod.mk.inj h).2)
      fun v hv => ?_
    · simpa [S] using hi
    · rw [mem_filter] at hv
      obtain ⟨d, i⟩ := v
      obtain ⟨h, rfl⟩ := hv
      exact ⟨i, by simpa [S] using h, rfl⟩
  choose y hy using fun c => extend_pentagon (col c) (S c) (count c)
  have mem : ∀ v, m v ∈ H ↔ v ∈ H := fun v =>
    ⟨fun h => invol v ▸ closed _ h, closed v⟩
  refine ⟨⟨fun v => values (col v.1) (S v.1) v.2, fun v => y v.1 v.2, fun v => ?_,
    fun v => ?_, fun v => abs_le.2 ((hy v.1).1 v.2), fun c i => (hy c).2 i⟩⟩
  · have : S (m v).1 (m v).2 = S v.1 v.2 := by
      simp only [S, Prod.mk.eta, decide_eq_decide]
      exact mem v
    simp only [values, this, flip]
    cases col v.1 <;> cases S v.1 v.2 <;> rfl
  · simp only [values]
    cases col v.1 <;> cases S v.1 v.2 <;> decide

/-- **The pentagon criterion.** A compatible half-flow pair exists exactly when the quotient
multigraph is bipartite. -/
theorem halfFlow_iff {m : Stub C → Stub C} (invol : Function.Involutive m) :
    Nonempty (HalfFlow m) ↔ QuotientBipartite m :=
  ⟨fun ⟨F⟩ => bipartite_of_halfFlow F, halfFlow_of_bipartite invol⟩

omit [Fintype C] [DecidableEq C] in
/-- With a unit flow round every pentagon, `5 α + β` is twice a circular nowhere-zero
`5`-flow: it is conserved, and every value has absolute value between `2` and `8`. -/
theorem circular_five_flow {m : Stub C → Stub C} (F : HalfFlow m) :
    (∀ c i, (5 + F.y (c, i)) - (5 + F.y (c, i - 1)) + F.b (c, i) = 0) ∧
      (∀ v, 2 ≤ |5 + F.y v| ∧ |5 + F.y v| ≤ 8) ∧ ∀ v, 2 ≤ |F.b v| ∧ |F.b v| ≤ 8 := by
  refine ⟨fun c i => ?_, fun v => ?_, fun v => ⟨(F.heavy v).1, (F.heavy v).2.trans (by omega)⟩⟩
  · have := F.conserve c i
    omega
  · have := abs_le.1 (F.small v)
    rw [abs_of_nonneg (by omega)]
    omega

end PentagonHalfFlows
