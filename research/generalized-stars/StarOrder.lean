import StarPathCount
import StarAvoid

/-! # A missing class at a branching prefix

Two distinct children supply disjoint continuations. Each contains the
required class on a complete path below that child.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {r k : ℕ}
    {P U T : Finset A} {d : ℕ → ℕ}

/-- Complete a prefix using only the vertices of its own continuation. -/
private theorem edge_inside (b : Branch E d k P U) (pos : ∀ j ∈ Ico 1 r, 0 < d j)
    (size : P.card + k = r) : ∃ e ∈ E, P ⊆ e ∧ e ⊆ P ∪ U := by
  induction b with
  | @leaf P edge => exact ⟨P, edge, Subset.rfl, subset_union_left⟩
  | @step n P C count fresh _ _ ih =>
    have ne : 0 < C.card := by
      rw [count, fan]
      split
      · exact Nat.zero_lt_one
      · exact pos _ (mem_Ico.mpr (by omega))
    obtain ⟨u, hu⟩ := card_pos.mp ne
    have sz : (insert u.1 P).card + n = r := by
      rw [card_insert_of_notMem (fresh u hu).1]
      omega
    obtain ⟨e, he, sub, inc⟩ := ih u hu sz
    refine ⟨e, he, (subset_insert _ _).trans sub, inc.trans ?_⟩
    intro a ha
    rcases mem_union.mp ha with hp | hv
    · rcases mem_insert.mp hp with rfl | hp
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_insert_self ..⟩)
      · exact mem_union_left _ hp
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_insert_of_mem hv⟩)

/-- At any genuine split, a class missing from the prefix has at least
two possible vertices on host edges extending that prefix. -/
theorem Branch.no_single {c : A → Fin r} {y : Fin r} (b : Branch E d k P U)
    (pos : ∀ j ∈ Ico 1 r, 0 < d j) (size : P.card + k = r) (lo : 1 ≤ P.card)
    (hi : P.card < r) (split : 1 < d P.card) (classes : ∀ e ∈ E, e.image c = univ)
    (missing : y ∉ P.image c)
    (cap : ∀ e ∈ E, P ⊆ e → ∀ v ∈ e, c v = y → v ∈ T) : 1 < T.card := by
  cases b with
  | leaf => omega
  | @step n P C count fresh apart next =>
    have two : 1 < C.card := by
      rw [count, fan, ite_eq_right (by omega)]
      exact split
    have each (u : A × Finset A) (hu : u ∈ C) : ∃ a ∈ T, a ∈ used u := by
      have sz : (insert u.1 P).card + n = r := by
        rw [card_insert_of_notMem (fresh u hu).1]
        omega
      obtain ⟨e, he, sub, inc⟩ := edge_inside (next u hu) pos sz
      have hy : y ∈ e.image c := (classes e he).symm ▸ mem_univ _
      obtain ⟨a, ha, ca⟩ := mem_image.mp hy
      refine ⟨a, cap e he ((subset_insert _ _).trans sub) a ha ca, ?_⟩
      rcases mem_union.mp (inc ha) with hp | hv
      · rcases mem_insert.mp hp with eq | hp
        · exact mem_insert.mpr (.inl eq)
        · exact (missing (mem_image.mpr ⟨a, hp, ca⟩)).elim
      · exact mem_insert_of_mem hv
    obtain ⟨u, v, hu, hv, ne⟩ := one_lt_card_iff.mp two
    obtain ⟨a, ha, au⟩ := each u hu
    obtain ⟨b, hb, bv⟩ := each v hv
    refine one_lt_card_iff.mpr ⟨a, b, ha, hb, ?_⟩
    rintro rfl
    exact disjoint_left.mp (apart hu hv ne) au bv

end Stars

/-! # Bounding the routes using one fixed class order -/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)}
    {d : ℕ → ℕ} {U : Finset A} {r : ℕ} {L : Finset (List A)} {c : A → Fin r}

/-- At the obstructing prefix at most a fraction 1/(2 r!) of all
continuations follow this order. Other paths may use different orders. -/
theorem Routes.order_bound (b : Routes E d r ∅ U L)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (classes : ∀ e ∈ E, e.image c = univ) (small : ClassSmall E c d)
    {l : List (Fin r)} (nd : l.Nodup) (all : l.toFinset = univ) :
    2*r.factorial*(L.filter fun w => w.map c = l).card ≤ L.card := by
  obtain ⟨i,j,lo,ij,jr,split,y,entry,test⟩ := small l nd all
  have hy : y ∉ (l.take i).toFinset := by
    have later : y ∈ l.drop i := by
      apply List.mem_of_getElem? (i := j - 1 - i)
      rw [List.getElem?_drop, show i + (j - 1 - i) = j-1 by omega, entry]
    have h : (l.take i ++ l.drop i).Nodup := by simpa using nd
    exact fun mem => (List.nodup_append.mp h).2.2 y (List.mem_toFinset.mp mem) y later rfl
  apply b.lift_bound [] rfl rfl (show (∅ : Finset A).card ≤ i by simp)
    (by simp; omega) (fun w => w.map c = l)
  intro k P W Z tree card depth p len pq
  simp only [card_empty, zero_add] at depth
  have size : P.card + k = r := by omega
  let H := Z.filter fun w => (p ++ w).map c = l
  change 2*r.factorial*H.card ≤ Z.card
  rcases H.eq_empty_or_nonempty with empty | ne
  · simp [empty]
  obtain ⟨u, hu⟩ := ne
  have eq : P.image c = (l.take i).toFinset := by
    have map := (mem_filter.mp hu).2
    rw [← pq, ← map, List.map_append, ← len]
    have take : (p.map c ++ u.map c).take p.length = p.map c := by
      simpa only [List.length_map] using (List.take_left (l₁ := p.map c) (l₂ := u.map c))
    rw [take]
    ext v
    simp
  obtain ⟨T,bound,cap⟩ := test P card eq
  have large := tree.branch.no_single pos size (by omega) (by omega) (by rwa [card]) classes
    (by rwa [eq]) cap
  have few := bound.resolve_left (Nat.not_le.mpr large)
  let t := j-1-i
  have sub : H ⊆ Z.filter fun w => ∃ v ∈ T, w[t]? = some v := by
    intro w hw
    obtain ⟨h, m⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨h,?_⟩
    have lookup := entry
    rw [← m, List.getElem?_map, List.getElem?_append_right (by omega), len] at lookup
    change (w[t]?).map c = some y at lookup
    cases hit : w[t]? with
    | none => simp [hit] at lookup
    | some v =>
      rw [hit, Option.map_some, Option.some.injEq] at lookup
      have ev := (tree.path h).2.2
      exact ⟨v, cap _ ev subset_union_left v (mem_union_right _
        (List.mem_toFinset.mpr (List.mem_of_getElem? hit))) lookup, rfl⟩
  have count := (card_le_card sub).trans (tree.in_set t (by unfold t; omega) T)
  rw [show P.card + t + 1 = j by unfold t; omega, size, nodeProduct_eq d (by omega)] at count
  rw [tree.card, size, card, nodeProduct_eq d lo]
  calc
    _ ≤ 2*r.factorial*(T.card * blockProduct d j r) := Nat.mul_le_mul_left _ count
    _ = (2*r.factorial*T.card) * blockProduct d j r := (Nat.mul_assoc ..).symm
    _ ≤ blockProduct d i j * blockProduct d j r := Nat.mul_le_mul_right _ few
    _ = _ := prod_Ico_consecutive d ij.le jr

end Stars
