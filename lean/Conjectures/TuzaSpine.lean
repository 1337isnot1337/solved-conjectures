/-
Tuza's conjecture when no triangle has two edges of high multiplicity, after
`results/tuza-single-spine-triangles/PROOF.md`: the packing and cover argument, from the
weighted matching lemma of that proof.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.EquivFin

namespace TuzaSpine

open Finset

/-- **The weighted lemma** of the written proof, as a statement: a graph of maximum degree
at most three, no component of which is a triangle, has a matching `M` and an independent
set `I` with `|V| - |M| ≤ ∑_{v ∈ I} (1 + d(v) / 3)`. It is not proved here. -/
def WeightedLemma : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (X : SimpleGraph W) [DecidableRel X.Adj],
    (∀ v, X.degree v ≤ 3) →
    (∀ a b c, X.Adj a b → X.Adj b c → X.Adj a c →
      ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ (X.Adj a d ∨ X.Adj b d ∨ X.Adj c d)) →
    ∃ (M : Finset (W × W)) (I : Finset W),
      (∀ e ∈ M, X.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1, e.2} : Finset W) {f.1, f.2}) ∧
      (∀ a ∈ I, ∀ b ∈ I, ¬X.Adj a b) ∧
      3 * Fintype.card W ≤ 3 * #M + ∑ v ∈ I, (3 + X.degree v)

variable {E : Type} [DecidableEq E] (T : Finset (Finset E))

/-- The number of members of `T` through the element `e`. -/
def mult (e : E) : ℕ := #(T.filter fun t => e ∈ t)

/-- The spines: elements in at least three members. -/
def spines : Finset E := (T.biUnion id).filter fun e => 3 ≤ mult T e

/-- The ordinary members, which contain no spine. -/
def ordinary : Finset (Finset E) := T.filter fun t => Disjoint t (spines T)

/-- The conflict graph of the ordinary members. -/
def conflict : SimpleGraph (ordinary T) where
  Adj a b := a ≠ b ∧ (a.1 ∩ b.1).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel (conflict T).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a.1 ∩ b.1).Nonempty))

variable {T}

theorem mult_le_two {t : Finset E} (ht : t ∈ ordinary T) {e : E} (he : e ∈ t) :
    mult T e ≤ 2 := by
  rw [ordinary, mem_filter] at ht
  by_contra h
  exact disjoint_left.1 ht.2 he
    (mem_filter.2 ⟨mem_biUnion.2 ⟨t, ht.1, he⟩, by omega⟩)

/-- A second member through an element of an ordinary member is unique. -/
theorem third_eq {a b c : Finset E} (ha : a ∈ ordinary T) (hb : b ∈ T) (hc : c ∈ T)
    {e : E} (ea : e ∈ a) (eb : e ∈ b) (ec : e ∈ c) (ab : b ≠ a) (ac : c ≠ a) : b = c := by
  by_contra bc
  have sub : {a, b, c} ⊆ T.filter fun t => e ∈ t := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> rw [mem_filter]
    exacts [⟨(mem_filter.1 ha).1, ea⟩, ⟨hb, eb⟩, ⟨hc, ec⟩]
  have three : #({a, b, c} : Finset (Finset E)) = 3 :=
    card_eq_three.2 ⟨a, b, c, ab.symm, ac.symm, bc, rfl⟩
  have := card_le_card sub
  have := mult_le_two ha ea
  unfold mult at this
  omega

/-- Members meeting `a` through the elements of `F ⊆ a`, each element being in at most two
members: at most `|F|` of them. -/
theorem card_through (a : Finset E) (haT : a ∈ T) (F : Finset E) (N : Finset (Finset E))
    (low : ∀ f ∈ F, mult T f ≤ 2) (sub : N ⊆ T) (other : a ∉ N) (Fa : F ⊆ a)
    (meet : ∀ b ∈ N, ∃ f ∈ F, f ∈ b) : #N ≤ #F := by
  have cover : N ⊆ F.biUnion fun f => (T.filter fun t => f ∈ t).erase a := by
    intro b hb
    obtain ⟨f, hf, fb⟩ := meet b hb
    exact mem_biUnion.2 ⟨f, hf, mem_erase.2
      ⟨fun h => other (h ▸ hb), mem_filter.2 ⟨sub hb, fb⟩⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  rw [card_eq_sum_ones F]
  refine sum_le_sum fun f hf => ?_
  rw [card_erase_of_mem (mem_filter.2 ⟨haT, Fa hf⟩)]
  have := low f hf
  unfold mult at this
  omega

/-- In the quantitative packing bound, `U` is precisely the set of spines missed
by the packing `P`, and `p` counts the remaining spines. -/
theorem packing_cover_spines (lemma_ : WeightedLemma) (three : ∀ t ∈ T, #t = 3)
    (one : ∀ t ∈ T, #(t ∩ spines T) ≤ 1)
    (noTriangle : ∀ a b c, (conflict T).Adj a b → (conflict T).Adj b c →
      (conflict T).Adj a c → ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
        ((conflict T).Adj a d ∨ (conflict T).Adj b d ∨ (conflict T).Adj c d)) :
    ∃ P ⊆ T, ∃ C : Finset E, (∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b) ∧
      (∀ t ∈ T, (t ∩ C).Nonempty) ∧ #C ≤ 2 * #P ∧
      ∃ p U, U ⊆ spines T ∧ #U + p = #(spines T) ∧
        (∀ e, e ∈ U ↔ e ∈ spines T ∧ ∀ t ∈ P, e ∉ t) ∧
        3 * #C + p + ∑ e ∈ U, (mult T e - 3) ≤ 6 * #P := by
  classical
  set X := conflict T with hX
  have degree : ∀ v : ordinary T, X.degree v ≤ 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_image_of_injective _
      Subtype.val_injective, ← three v.1 (mem_filter.1 v.2).1]
    refine card_through v.1 (mem_filter.1 v.2).1 v.1 _ (fun f hf => mult_le_two v.2 hf) ?_ ?_
      subset_rfl ?_
    · intro b hb
      obtain ⟨u, -, rfl⟩ := mem_image.1 hb
      exact (mem_filter.1 u.2).1
    · intro h
      obtain ⟨u, hu, e⟩ := mem_image.1 h
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact hu.1 (Subtype.ext e.symm)
    · intro b hb
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
      rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨f, hf⟩ := hu.2
      exact ⟨f, (mem_inter.1 hf).1, (mem_inter.1 hf).2⟩
  obtain ⟨M, I, adj, matching, indep, weight⟩ := lemma_ (ordinary T) X degree noTriangle
  -- cover the ordinary members
  have nonempty : ∀ t ∈ T, t.Nonempty := fun t ht => card_pos.1 (by rw [three t ht]; omega)
  let pick : ordinary T → E := fun v => (nonempty v.1 (mem_filter.1 v.2).1).choose
  have pick_mem : ∀ v, pick v ∈ v.1 := fun v =>
    (nonempty v.1 (mem_filter.1 v.2).1).choose_spec
  let share : ordinary T × ordinary T → E := fun q =>
    if h : (q.1.1 ∩ q.2.1).Nonempty then h.choose else pick q.1
  let matched := M.biUnion fun q => {q.1, q.2}
  have matched_card : #matched = 2 * #M := by
    rw [card_biUnion fun a ha b hb ab => matching a ha b hb ab,
      sum_congr rfl fun q hq => card_pair (adj q hq).ne, sum_const, smul_eq_mul, Nat.mul_comm]
  let C₁ := M.image share ∪ (univ \ matched).image pick
  have C₁_card : #C₁ + #M ≤ Fintype.card (ordinary T) := by
    have h1 : #(M.image share) ≤ #M := card_image_le
    have h2 : #((univ \ matched).image pick) ≤ Fintype.card (ordinary T) - #matched := by
      refine card_image_le.trans (le_of_eq ?_)
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have h3 := card_le_univ matched
    have : #C₁ ≤ _ := card_union_le (M.image share) ((univ \ matched).image pick)
    omega
  have C₁_cover : ∀ v : ordinary T, (v.1 ∩ C₁).Nonempty := by
    intro v
    by_cases hv : v ∈ matched
    · obtain ⟨q, hq, hv⟩ := mem_biUnion.1 hv
      have ne : (q.1.1 ∩ q.2.1).Nonempty := (adj q hq).2
      have mem : share q ∈ q.1.1 ∩ q.2.1 := by
        simp only [share, dite_eq_left ne]
        exact ne.choose_spec
      refine ⟨share q, mem_inter.2 ⟨?_, mem_union_left _ (mem_image_of_mem _ hq)⟩⟩
      rcases mem_insert.1 hv with rfl | hv
      · exact (mem_inter.1 mem).1
      · rw [mem_singleton] at hv
        rw [hv]
        exact (mem_inter.1 mem).2
    · exact ⟨pick v, mem_inter.2 ⟨pick_mem v, mem_union_right _
        (mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ _, hv⟩))⟩⟩
  -- extend the independent set by pages
  set J := I.image Subtype.val with hJ
  have J_card : #J = #I := card_image_of_injective _ Subtype.val_injective
  have J_ord : ∀ a ∈ J, a ∈ ordinary T := fun a ha => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 ha
    exact v.2
  have J_disj : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → Disjoint a b := by
    intro a ha b hb ab
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun h => indep u hu v hv ⟨fun e => ab (congrArg _ e), h⟩
  set pages := T \ ordinary T with hpages
  let Good : Finset (Finset E) → Prop := fun Q =>
    ∀ a ∈ J ∪ Q, ∀ b ∈ J ∪ Q, a ≠ b → Disjoint a b
  obtain ⟨Q, hQ, maximal⟩ := exists_max_image (pages.powerset.filter Good) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simpa only [Good, union_empty] using J_disj⟩⟩
  rw [mem_filter, mem_powerset] at hQ
  obtain ⟨Qsub, Qgood⟩ := hQ
  -- each page has exactly one spine
  have spine : ∀ t ∈ pages, #(t ∩ spines T) = 1 := by
    intro t ht
    rw [hpages, mem_sdiff, ordinary, mem_filter, not_and, disjoint_iff_inter_eq_empty] at ht
    refine le_antisymm (one t ht.1) (card_pos.2 ?_)
    exact nonempty_iff_ne_empty.2 (ht.2 ht.1)
  set R := Q.biUnion fun t => t ∩ spines T with hR
  have R_card : #R = #Q := by
    rw [card_biUnion, sum_congr rfl fun t ht => spine t (Qsub ht), sum_const, smul_eq_mul,
      Nat.mul_one]
    intro a ha b hb ab
    exact (Qgood a (mem_union_right _ ha) b (mem_union_right _ hb) ab).mono
      inter_subset_left inter_subset_left
  have R_sub : R ⊆ spines T := by
    intro e he
    obtain ⟨t, -, h⟩ := mem_biUnion.1 he
    exact (mem_inter.1 h).2
  set U := spines T \ R with hU
  have U_card : #U + #Q = #(spines T) := by
    rw [hU, ← R_card]
    exact card_sdiff_add_card_eq_card R_sub
  have JQ : Disjoint J Q := by
    rw [disjoint_left]
    intro a ha hq
    exact (mem_sdiff.1 (Qsub hq)).2 (J_ord a ha)
  have P_sub : J ∪ Q ⊆ T := union_subset (fun a ha => (mem_filter.1 (J_ord a ha)).1)
    fun a ha => (mem_sdiff.1 (Qsub ha)).1
  have P_card : #(J ∪ Q) = #I + #Q := by rw [card_union_of_disjoint JQ, J_card]
  -- the pages of the unrepresented books
  set Z := T.filter fun t => (t ∩ U).Nonempty with hZ
  have Z_card : ∑ e ∈ U, mult T e ≤ #Z := by
    have each : ∀ e ∈ U, T.filter (fun t => e ∈ t) = Z.filter fun t => e ∈ t := by
      intro e he
      rw [hZ, filter_filter]
      refine filter_congr fun t _ => ⟨fun h => ⟨⟨e, mem_inter.2 ⟨h, he⟩⟩, h⟩, fun h => h.2⟩
    unfold mult
    rw [sum_congr rfl fun e he => congrArg card (each e he)]
    rw [← card_biUnion]
    · exact card_le_card fun t ht => by
        obtain ⟨e, -, h⟩ := mem_biUnion.1 ht
        exact (mem_filter.1 h).1
    intro e he f hf ef
    refine disjoint_left.2 fun t h1 h2 => ef ?_
    rw [mem_filter] at h1 h2
    have tT := (mem_filter.1 h1.1).1
    exact card_le_one.1 (one t tT) _ (mem_inter.2 ⟨h1.2, (mem_sdiff.1 he).1⟩)
      _ (mem_inter.2 ⟨h2.2, (mem_sdiff.1 hf).1⟩)
  have avoid : ∀ a ∈ J ∪ Q, Disjoint a U := by
    intro a ha
    refine disjoint_left.2 fun e ea eU => ?_
    rw [hU, mem_sdiff] at eU
    rcases mem_union.1 ha with h | h
    · exact disjoint_left.1 (mem_filter.1 (J_ord a h)).2 ea eU.1
    · exact eU.2 (mem_biUnion.2 ⟨a, h, mem_inter.2 ⟨ea, eU.1⟩⟩)
  have notP : ∀ t ∈ Z, t ∉ J ∪ Q := by
    intro t ht h
    obtain ⟨e, he⟩ := (mem_filter.1 ht).2
    exact disjoint_left.1 (avoid t h) (mem_inter.1 he).1 (mem_inter.1 he).2
  let Hit : Finset E → Finset (Finset E) := fun a => Z.filter fun t => (a ∩ t).Nonempty
  have witness : Z ⊆ (J ∪ Q).biUnion Hit := by
    intro t ht
    have tT := (mem_filter.1 ht).1
    have tpage : t ∈ pages := by
      refine mem_sdiff.2 ⟨tT, fun h => ?_⟩
      obtain ⟨e, he⟩ := (mem_filter.1 ht).2
      exact disjoint_left.1 (mem_filter.1 h).2 (mem_inter.1 he).1
        (mem_sdiff.1 (mem_inter.1 he).2).1
    have blocked : ∃ a ∈ J ∪ Q, (a ∩ t).Nonempty := by
      by_contra none
      push Not at none
      have free : ∀ a ∈ J ∪ Q, Disjoint a t := fun a ha =>
        disjoint_iff_inter_eq_empty.2 (none a ha)
      have tQ : t ∉ Q := fun h => notP t ht (mem_union_right _ h)
      have good : insert t Q ∈ pages.powerset.filter Good := by
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset tpage Qsub), fun a ha b hb ab => ?_⟩
        rw [union_insert, mem_insert] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) ab
        · rw [ha]; exact (free b hb).symm
        · rw [hb]; exact free a ha
        · exact Qgood a ha b hb ab
      have := maximal _ good
      rw [card_insert_of_notMem tQ] at this
      omega
    obtain ⟨a, ha, h⟩ := blocked
    exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨ht, h⟩⟩
  have pageHit : ∀ a ∈ Q, #(Hit a) ≤ 2 := by
    intro a ha
    have aT := P_sub (mem_union_right _ ha)
    have size : #(a \ spines T) = 2 := by
      have := card_sdiff_add_card_inter a (spines T)
      rw [three a aT, spine a (Qsub ha)] at this
      omega
    rw [← size]
    refine card_through a aT _ _ (fun f hf => ?_) (fun t ht => ?_) (fun h => ?_)
      sdiff_subset fun t ht => ?_
    · rw [mem_sdiff] at hf
      by_contra h
      exact hf.2 (mem_filter.2 ⟨mem_biUnion.2 ⟨a, aT, hf.1⟩, by omega⟩)
    · exact (mem_filter.1 (mem_filter.1 ht).1).1
    · exact notP a (mem_filter.1 h).1 (mem_union_right _ ha)
    · rw [mem_filter] at ht
      obtain ⟨f, hf⟩ := ht.2
      rw [mem_inter] at hf
      refine ⟨f, mem_sdiff.2 ⟨hf.1, fun fS => ?_⟩, hf.2⟩
      -- the common element is not a spine
      obtain ⟨e, he⟩ := (mem_filter.1 ht.1).2
      rw [mem_inter] at he
      have eq : e = f := card_le_one.1 (one t (mem_filter.1 ht.1).1) _
        (mem_inter.2 ⟨he.1, (mem_sdiff.1 he.2).1⟩) _ (mem_inter.2 ⟨hf.2, fS⟩)
      exact disjoint_left.1 (avoid a (mem_union_right _ ha)) (eq ▸ hf.1) he.2
  have ordinaryHit : ∀ v ∈ I, #(Hit v.1) + X.degree v ≤ 3 := by
    intro v hv
    set N := (X.neighborFinset v).image Subtype.val with hN
    have N_card : #N = X.degree v := by
      rw [card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree]
    have disj : Disjoint (Hit v.1) N := by
      refine disjoint_left.2 fun t ht hn => ?_
      obtain ⟨u, -, rfl⟩ := mem_image.1 hn
      obtain ⟨e, he⟩ := (mem_filter.1 (mem_filter.1 ht).1).2
      rw [mem_inter] at he
      exact disjoint_left.1 (mem_filter.1 u.2).2 he.1 (mem_sdiff.1 he.2).1
    have vT := (mem_filter.1 v.2).1
    have vP : v.1 ∈ J ∪ Q := mem_union_left _ (mem_image_of_mem _ hv)
    have : #(Hit v.1 ∪ N) ≤ #v.1 := by
      refine card_through v.1 vT v.1 _ (fun f hf => mult_le_two v.2 hf) ?_ ?_ subset_rfl ?_
      · intro t ht
        rcases mem_union.1 ht with h | h
        · exact (mem_filter.1 (mem_filter.1 h).1).1
        · obtain ⟨u, -, rfl⟩ := mem_image.1 h
          exact (mem_filter.1 u.2).1
      · intro h
        rcases mem_union.1 h with h | h
        · exact notP _ (mem_filter.1 h).1 vP
        · obtain ⟨u, hu, e⟩ := mem_image.1 h
          rw [SimpleGraph.mem_neighborFinset] at hu
          exact hu.1 (Subtype.ext e.symm)
      · intro t ht
        have : (v.1 ∩ t).Nonempty := by
          rcases mem_union.1 ht with h | h
          · exact (mem_filter.1 h).2
          · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
            rw [SimpleGraph.mem_neighborFinset] at hu
            exact hu.2
        obtain ⟨f, hf⟩ := this
        exact ⟨f, (mem_inter.1 hf).1, (mem_inter.1 hf).2⟩
    rw [card_union_of_disjoint disj, N_card, three v.1 vT] at this
    exact this
  have count : ∑ e ∈ U, mult T e + ∑ v ∈ I, X.degree v ≤ 3 * #I + 2 * #Q := by
    have h1 : #Z ≤ ∑ a ∈ J ∪ Q, #(Hit a) := (card_le_card witness).trans card_biUnion_le
    rw [sum_union JQ, hJ, sum_image (fun a _ b _ h => Subtype.val_injective h)] at h1
    have h2 : ∑ a ∈ Q, #(Hit a) ≤ 2 * #Q := by
      refine (sum_le_sum pageHit).trans ?_
      rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have h3 : ∑ v ∈ I, #(Hit v.1) + ∑ v ∈ I, X.degree v ≤ 3 * #I := by
      rw [← sum_add_distrib]
      refine (sum_le_sum ordinaryHit).trans ?_
      rw [sum_const, smul_eq_mul, Nat.mul_comm]
    omega
  have slack : ∑ e ∈ U, mult T e = 3 * #U + ∑ e ∈ U, (mult T e - 3) := by
    have : ∀ e ∈ U, mult T e = 3 + (mult T e - 3) := fun e he => by
      have := (mem_filter.1 (mem_sdiff.1 he).1).2
      omega
    rw [sum_congr rfl this, sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm]
  set C := C₁ ∪ spines T with hC
  have bound : 3 * #C + #Q + ∑ e ∈ U, (mult T e - 3) ≤ 6 * #(J ∪ Q) := by
    have h1 : #C ≤ #C₁ + #(spines T) := card_union_le _ _
    rw [sum_add_distrib, sum_const, smul_eq_mul] at weight
    rw [P_card]
    omega
  have unused : ∀ e, e ∈ U ↔ e ∈ spines T ∧ ∀ t ∈ J ∪ Q, e ∉ t := by
    intro e
    constructor
    · intro he
      exact ⟨(mem_sdiff.1 he).1, fun t ht et => disjoint_left.1 (avoid t ht) et he⟩
    · rintro ⟨hs, missed⟩
      refine mem_sdiff.2 ⟨hs, fun hr => ?_⟩
      obtain ⟨t, ht, et⟩ := mem_biUnion.1 hr
      exact missed t (mem_union_right _ ht) (mem_inter.1 et).1
  refine ⟨J ∪ Q, P_sub, C, Qgood, fun t ht => ?_, by omega, #Q, U, sdiff_subset,
    U_card, unused, bound⟩
  by_cases h : t ∈ ordinary T
  · obtain ⟨e, he⟩ := C₁_cover ⟨t, h⟩
    rw [mem_inter] at he
    exact ⟨e, mem_inter.2 ⟨he.1, mem_union_left _ he.2⟩⟩
  · obtain ⟨e, he⟩ := card_pos.1 (by rw [spine t (mem_sdiff.2 ⟨ht, h⟩)]; omega)
    rw [mem_inter] at he
    exact ⟨e, mem_inter.2 ⟨he.1, mem_union_right _ he.2⟩⟩

/-- The packing and cover inequality without specifying which spines are missed. -/
theorem packing_cover (lemma_ : WeightedLemma) (three : ∀ t ∈ T, #t = 3)
    (one : ∀ t ∈ T, #(t ∩ spines T) ≤ 1)
    (noTriangle : ∀ a b c, (conflict T).Adj a b → (conflict T).Adj b c →
      (conflict T).Adj a c → ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
        ((conflict T).Adj a d ∨ (conflict T).Adj b d ∨ (conflict T).Adj c d)) :
    ∃ P ⊆ T, ∃ C : Finset E, (∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a b) ∧
      (∀ t ∈ T, (t ∩ C).Nonempty) ∧ #C ≤ 2 * #P ∧
      ∃ p U, U ⊆ spines T ∧ #U + p = #(spines T) ∧
        3 * #C + p + ∑ e ∈ U, (mult T e - 3) ≤ 6 * #P := by
  obtain ⟨P, sub, C, disj, cover, bound, p, U, hU, count, -, slack⟩ :=
    packing_cover_spines lemma_ three one noTriangle
  exact ⟨P, sub, C, disj, cover, bound, p, U, hU, count, slack⟩

/-! ### Triangles of a graph -/

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The three edges of a set of three vertices. -/
def edges (t : Finset V) : Finset (Sym2 V) := t.sym2.filter fun e => ¬e.IsDiag

/-- The triangles of `G`, as edge sets. -/
def triangles : Finset (Finset (Sym2 V)) := (G.cliqueFinset 3).image edges

omit [Fintype V] in
theorem mem_edges {t : Finset V} {x y : V} :
    s(x, y) ∈ edges t ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  simp [edges, and_assoc]

omit [Fintype V] in
theorem edges_three {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    edges {a, b, c} = {s(a, b), s(a, c), s(b, c)} := by
  ext e
  induction e with
  | _ x y =>
    simp only [mem_edges, mem_insert, mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, h⟩ <;>
        first
          | exact absurd rfl h
          | simp
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩) <;> simp [ab, ac, bc, ab.symm, ac.symm, bc.symm]

omit [Fintype V] in
theorem card_edges {t : Finset V} (ht : #t = 3) : #(edges t) = 3 := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 ht
  rw [edges_three ab ac bc]
  refine card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
    simp [ab, ac, bc, ab.symm]

omit [Fintype V] in
theorem edges_injective {s t : Finset V} (hs : 1 < #s) (ht : 1 < #t) (e : edges s = edges t) :
    s = t := by
  have sub : ∀ {s t : Finset V}, 1 < #s → edges s = edges t → s ⊆ t := by
    intro s t hs e x hx
    obtain ⟨y, hy, ne⟩ := exists_mem_ne hs x
    have : s(x, y) ∈ edges s := mem_edges.2 ⟨hx, hy, ne.symm⟩
    rw [e, mem_edges] at this
    exact this.1
  exact (sub hs e).antisymm (sub ht e.symm)

variable {G}

theorem mem_triangles {t : Finset (Sym2 V)} :
    t ∈ triangles G ↔ ∃ A, G.IsNClique 3 A ∧ edges A = t := by
  simp [triangles]

/-- No component of the conflict graph of the triangles of a graph is a triangle. -/
theorem no_triangle_component (a b c : ordinary (triangles G))
    (ab : (conflict (triangles G)).Adj a b) (bc : (conflict (triangles G)).Adj b c)
    (ac : (conflict (triangles G)).Adj a c) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ((conflict (triangles G)).Adj a d ∨
      (conflict (triangles G)).Adj b d ∨ (conflict (triangles G)).Adj c d) := by
  have inT : ∀ v : ordinary (triangles G), v.1 ∈ triangles G := fun v => (mem_filter.1 v.2).1
  obtain ⟨A, hA, eA⟩ := mem_triangles.1 (inT a)
  obtain ⟨B, hB, eB⟩ := mem_triangles.1 (inT b)
  obtain ⟨C, hC, eC⟩ := mem_triangles.1 (inT c)
  have ne : ∀ {p q : ordinary (triangles G)} {P Q : Finset V}, edges P = p.1 → edges Q = q.1 →
      p ≠ q → P ≠ Q := fun hp hq pq h => pq (Subtype.ext (by rw [← hp, ← hq, h]))
  -- the edge shared by `A` and `B`
  obtain ⟨e, he⟩ := ab.2
  rw [mem_inter, ← eA, ← eB] at he
  obtain ⟨x, y, rfl⟩ : ∃ x y, e = s(x, y) := Sym2.ind (fun x y => ⟨x, y, rfl⟩) e
  obtain ⟨xA, yA, xy⟩ := mem_edges.1 he.1
  obtain ⟨xB, yB, -⟩ := mem_edges.1 he.2
  have third : ∀ {P : Finset V}, #P = 3 → x ∈ P → y ∈ P →
      ∃ w, w ≠ x ∧ w ≠ y ∧ P = {x, y, w} := by
    intro P hP hx hy
    have yx : y ∈ P.erase x := mem_erase.2 ⟨xy.symm, hy⟩
    have : #((P.erase x).erase y) = 1 := by
      rw [card_erase_of_mem yx, card_erase_of_mem hx, hP]
    obtain ⟨w, hw⟩ := card_eq_one.1 this
    have mem : w ∈ (P.erase x).erase y := hw ▸ mem_singleton_self w
    rw [mem_erase, mem_erase] at mem
    refine ⟨w, mem.2.1, mem.1, ?_⟩
    rw [← insert_erase hx, ← insert_erase yx, hw]
  obtain ⟨u, ux, uy, Au⟩ := third hA.card_eq xA yA
  obtain ⟨v, vx, vy, Bv⟩ := third hB.card_eq xB yB
  have uv : u ≠ v := fun h => ne eA eB ab.1 (by rw [Au, Bv, h])
  -- `C` does not contain that edge
  have notC : s(x, y) ∉ edges C := by
    intro h
    have : b.1 = c.1 := third_eq a.2 (inT b) (inT c) (e := s(x, y)) (eA ▸ he.1) (eB ▸ he.2)
      (eC ▸ h) (fun h => ab.1 (Subtype.ext h.symm)) (fun h => ac.1 (Subtype.ext h.symm))
    exact bc.1 (Subtype.ext this)
  -- `C` has a second edge of `A` and of `B`
  have side : ∀ {p : ordinary (triangles G)} {P : Finset V} {w : V}, edges P = p.1 →
      P = {x, y, w} → w ≠ x → w ≠ y → (conflict (triangles G)).Adj p c →
      w ∈ C ∧ (x ∈ C ∨ y ∈ C) := by
    intro p P w eP Pw wx wy adj
    obtain ⟨f, hf⟩ := adj.2
    rw [mem_inter, ← eP, ← eC, Pw, edges_three xy wx.symm wy.symm] at hf
    obtain ⟨hf, fC⟩ := hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact absurd fC notC
    · rw [mem_edges] at fC
      exact ⟨fC.2.1, Or.inl fC.1⟩
    · rw [mem_edges] at fC
      exact ⟨fC.2.1, Or.inr fC.1⟩
  obtain ⟨uC, xyC⟩ := side eA Au ux uy ac
  obtain ⟨vC, -⟩ := side eB Bv vx vy bc
  -- name the vertex of `{x, y}` in `C` by `z`, the other by `t`
  obtain ⟨z, t, zC, pair⟩ : ∃ z t, z ∈ C ∧ (z = x ∧ t = y ∨ z = y ∧ t = x) := by
    rcases xyC with h | h
    exacts [⟨x, y, h, Or.inl ⟨rfl, rfl⟩⟩, ⟨y, x, h, Or.inr ⟨rfl, rfl⟩⟩]
  have zu : z ≠ u := by rcases pair with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [ux.symm, uy.symm]
  have zv : z ≠ v := by rcases pair with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [vx.symm, vy.symm]
  have tu : t ≠ u := by rcases pair with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [uy.symm, ux.symm]
  have tv : t ≠ v := by rcases pair with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [vy.symm, vx.symm]
  have tz : t ≠ z := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [xy.symm, xy]
  have tA : t ∈ A := by rcases pair with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [yA, xA]
  have tB : t ∈ B := by rcases pair with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [yB, xB]
  have uA : u ∈ A := by rw [Au]; simp
  have vB : v ∈ B := by rw [Bv]; simp
  have Cz : C = {z, u, v} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · simp [insert_subset_iff, zC, uC, vC]
    · rw [hC.card_eq, card_eq_three.2 ⟨z, u, v, zu, zv, uv, rfl⟩]
  have tC : t ∉ C := by rw [Cz]; simp [tz, tu, tv]
  -- the fourth face
  have face : G.IsNClique 3 {t, u, v} := by
    rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨hA.isClique tA uA tu, hB.isClique tB vB tv, hC.isClique uC vC uv⟩
  have low : ∀ f ∈ edges ({t, u, v} : Finset V), mult (triangles G) f ≤ 2 := by
    intro f hf
    rw [edges_three tu tv uv] at hf
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact mult_le_two a.2 (by rw [← eA, mem_edges]; exact ⟨tA, uA, tu⟩)
    · exact mult_le_two b.2 (by rw [← eB, mem_edges]; exact ⟨tB, vB, tv⟩)
    · exact mult_le_two c.2 (by rw [← eC, mem_edges]; exact ⟨uC, vC, uv⟩)
  have ord : edges ({t, u, v} : Finset V) ∈ ordinary (triangles G) := by
    refine mem_filter.2 ⟨mem_triangles.2 ⟨_, face, rfl⟩, disjoint_left.2 fun f hf hs => ?_⟩
    have := (mem_filter.1 hs).2
    have := low f hf
    omega
  have differ : ∀ {p : ordinary (triangles G)} {P : Finset V}, edges P = p.1 → #P = 3 →
      ∀ w ∈ ({t, u, v} : Finset V), w ∉ P → (⟨_, ord⟩ : ordinary (triangles G)) ≠ p := by
    intro p P eP hP w hw out h
    have : ({t, u, v} : Finset V) = P := edges_injective (by rw [face.card_eq]; omega)
      (by omega) (by rw [eP, ← h])
    exact out (this ▸ hw)
  have vA : v ∉ A := by rw [Au]; simp [vx, vy, uv.symm]
  have uB : u ∉ B := by rw [Bv]; simp [ux, uy, uv]
  refine ⟨⟨_, ord⟩, differ eA hA.card_eq v (by simp) vA, differ eB hB.card_eq u (by simp) uB,
    differ eC hC.card_eq t (by simp) tC, Or.inl ⟨(differ eA hA.card_eq v (by simp) vA).symm,
      s(t, u), mem_inter.2 ⟨?_, ?_⟩⟩⟩
  · rw [← eA, mem_edges]; exact ⟨tA, uA, tu⟩
  · change s(t, u) ∈ edges ({t, u, v} : Finset V)
    rw [edges_three tu tv uv]
    exact mem_insert_self _ _

/-- The single-spine packing bound with a penalty for each represented spine
and for the excess multiplicity of each unrepresented spine. -/
theorem tuza_single_spine_slack (lemma_ : WeightedLemma)
    (one : ∀ t ∈ triangles G, #(t ∩ spines (triangles G)) ≤ 1) :
    ∃ P ⊆ G.cliqueFinset 3, ∃ C ⊆ G.edgeFinset,
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (edges a) (edges b)) ∧
      (∀ t ∈ G.cliqueFinset 3, (edges t ∩ C).Nonempty) ∧ #C ≤ 2 * #P ∧
      ∃ p U, U ⊆ spines (triangles G) ∧ #U + p = #(spines (triangles G)) ∧
        (∀ e, e ∈ U ↔ e ∈ spines (triangles G) ∧ ∀ a ∈ P, e ∉ edges a) ∧
        3 * #C + p + ∑ e ∈ U, (mult (triangles G) e - 3) ≤ 6 * #P := by
  have three : ∀ t ∈ triangles G, #t = 3 := fun t ht => by
    obtain ⟨A, hA, rfl⟩ := mem_triangles.1 ht
    exact card_edges hA.card_eq
  obtain ⟨P, PT, C, disj, cover, bound, p, U, hU, count, unused, slack⟩ :=
    packing_cover_spines lemma_ three one no_triangle_component
  set P' := (G.cliqueFinset 3).filter fun A => edges A ∈ P with hP'
  have size : ∀ A ∈ P', 1 < #A := fun A hA => by
    rw [(G.mem_cliqueFinset_iff.1 (mem_filter.1 hA).1).card_eq]
    omega
  have image : P'.image edges = P := by
    ext t
    rw [mem_image]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact (mem_filter.1 hA).2
    · intro ht
      obtain ⟨A, hA, rfl⟩ := mem_triangles.1 (PT ht)
      exact ⟨A, mem_filter.2 ⟨G.mem_cliqueFinset_iff.2 hA, ht⟩, rfl⟩
  have card : #P' = #P := by
    rw [← image, card_image_of_injOn]
    exact fun a ha b hb e => edges_injective (size a ha) (size b hb) e
  refine ⟨P', filter_subset _ _, C.filter fun e => e ∈ G.edgeFinset,
    fun e he => (mem_filter.1 he).2, fun a ha b hb ab => ?_, fun t ht => ?_,
    ?_, p, U, hU, count, ?_, ?_⟩
  · refine disj _ (mem_filter.1 ha).2 _ (mem_filter.1 hb).2 fun h => ab ?_
    exact edges_injective (size a ha) (size b hb) h
  · have clique := G.mem_cliqueFinset_iff.1 ht
    obtain ⟨e, he⟩ := cover (edges t) (mem_triangles.2 ⟨t, clique, rfl⟩)
    rw [mem_inter] at he
    obtain ⟨x, y, rfl⟩ : ∃ x y, e = s(x, y) := Sym2.ind (fun x y => ⟨x, y, rfl⟩) e
    obtain ⟨hx, hy, xy⟩ := mem_edges.1 he.1
    exact ⟨s(x, y), mem_inter.2 ⟨he.1, mem_filter.2
      ⟨he.2, G.mem_edgeFinset.2 (clique.isClique hx hy xy)⟩⟩⟩
  · rw [card]
    exact (card_filter_le _ _).trans bound
  · intro e
    rw [unused]
    refine and_congr_right fun _ => ⟨fun h a ha => h (edges a) (mem_filter.1 ha).2, ?_⟩
    intro h t ht
    rw [← image] at ht
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    exact h a ha
  · rw [card]
    have shrink : #(C.filter fun e => e ∈ G.edgeFinset) ≤ #C := card_filter_le _ _
    omega

/-- **Tuza's conjecture when no triangle has two edges of high multiplicity**, given the
weighted lemma: there are edge-disjoint triangles `P` and a set `C` of edges meeting every
triangle with `|C| ≤ 2 |P|`. -/
theorem tuza_single_spine (lemma_ : WeightedLemma)
    (one : ∀ t ∈ triangles G, #(t ∩ spines (triangles G)) ≤ 1) :
    ∃ P ⊆ G.cliqueFinset 3, ∃ C ⊆ G.edgeFinset,
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (edges a) (edges b)) ∧
      (∀ t ∈ G.cliqueFinset 3, (edges t ∩ C).Nonempty) ∧ #C ≤ 2 * #P := by
  obtain ⟨P, sub, C, hC, disj, cover, bound, -⟩ := tuza_single_spine_slack lemma_ one
  exact ⟨P, sub, C, hC, disj, cover, bound⟩

end Graph

end TuzaSpine
