import GPLongJoins

/-!
# When the general position number of an orientation can equal two

The theorem `large_join_two` concerns the join of an independent set of
size r and any graph on s vertices, where s is positive and r > s + 1.
Only the complete bipartite graph K₄,₂ has a score-two orientation. It
comes from a directed four-cycle with two opposite vertices doubled.

The final theorem `multipartite_full` combines this classification with the
interval theorem to characterize complete multipartite graphs that realize
every score from two through their order.
-/

namespace GPInterval.Two
open Finset

section

/-- In the exceptional graph, the first four vertices form one side. -/
private def K42 : Arcs (Fin 6) := fun u v =>
  (u.val < 4 ∧ 4 ≤ v.val) ∨ (v.val < 4 ∧ 4 ≤ u.val)

/-- Both even positions of the four-cycle are doubled. -/
private def phase (v : Fin 6) : ℕ :=
  if v.val < 4 then 2 * (v.val / 2) else 2 * (v.val - 4) + 1

private def cycleArc (u v : Fin 6) : Prop := phase v = (phase u + 1) % 4

private theorem cycle_orients : Orients K42 cycleArc := by
  unfold Orients K42 cycleArc
  decide

private theorem phase_onto (j : ℕ) (hj : j < 4) : ∃ v, phase v = j := by
  have : ∀ p : Fin 4, ∃ v, phase v = p.val := by decide
  exact this ⟨j, hj⟩

private theorem cycle_walk (u v : Fin 6) (n : ℕ) :
    Walk cycleArc (n+1) u v ↔ phase v = (phase u + (n+1)) % 4 := by
  induction n generalizing u with
  | zero => simp [Walk, cycleArc]
  | succ n ih =>
    rw [Walk]
    constructor
    · rintro ⟨w, h, g⟩
      rw [ih] at g
      unfold cycleArc at h
      omega
    · intro h
      obtain ⟨w, hw⟩ := phase_onto ((phase u + 1) % 4) (by omega)
      exact ⟨w, hw, (ih w).mpr (by omega)⟩

private def steps (u v : Fin 6) : ℕ := (phase v + 3 - phase u) % 4 + 1

private theorem cycle_geo (u v : Fin 6) (ne : u ≠ v) : Geo cycleArc u v (steps u v) := by
  have bound : ∀ w : Fin 6, phase w < 4 := by decide
  have hu := bound u
  have hv := bound v
  unfold steps
  constructor
  · rw [cycle_walk]
    omega
  · intro k hk w
    cases k with
    | zero => exact ne w
    | succ k =>
      rw [cycle_walk] at w
      omega

private theorem cycle_between (a b c : Fin 6) (ab : a ≠ b) (bc : b ≠ c)
    (ac : a ≠ c) (eq : steps a b + steps b c = steps a c) : Between cycleArc a b c := by
  exact ⟨_, _, (cycle_geo _ _ ab).1, (cycle_geo _ _ bc).1,
    fun k hk => (cycle_geo _ _ ac).2 k (hk.trans_eq eq)⟩

private theorem cycle_order : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
    steps a b + steps b c = steps a c ∨
    steps a c + steps c b = steps a b ∨
    steps b a + steps a c = steps b c := by
  decide

/-- The complete bipartite graph with sides of size four and two
admits an orientation with general position number two. -/
theorem cycle_six :
    ∃ D : Arcs (Fin 6), Orients (fun a b =>
      (a.val < 4 ∧ 4 ≤ b.val) ∨ (b.val < 4 ∧ 4 ≤ a.val)) D ∧ score D = 2 := by
  refine ⟨cycleArc, cycle_orients, le_antisymm ?_ ?_⟩
  · obtain ⟨S, gen, eq⟩ := score_max cycleArc
    rw [← eq]
    by_contra! ht
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp ht
    rcases cycle_order a b c ab ac bc with h | h | h
    · exact gen _ ha _ hb _ hc ab bc ac (cycle_between _ _ _ ab bc ac h)
    · exact gen _ ha _ hc _ hb ac bc.symm ab (cycle_between _ _ _ ac bc.symm ab h)
    · exact gen _ hb _ ha _ hc ab.symm ac bc (cycle_between _ _ _ ab.symm ac bc h)
  · have size : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
    have gen : General cycleArc {0, 1} := by
      intro a ha b hb c hc ab bc ac
      have := two_lt_card_iff.mpr ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩
      omega
    exact size ▸ score_bound cycleArc {0, 1} gen

end

/-! Relabelling directed walks and the exceptional complete bipartite graph. -/

section

variable {V W : Type*} {U D : Arcs V} {E : Arcs W}

private theorem walk_equiv (e : V ≃ W) (arc : ∀ a b, D a b ↔ E (e a) (e b))
    (n : ℕ) (a b : V) : Walk D n a b ↔ Walk E n (e a) (e b) := by
  induction n generalizing a with
  | zero => exact e.injective.eq_iff.symm
  | succ n ih =>
    constructor
    · rintro ⟨z, az, zb⟩
      exact ⟨e z, (arc a z).mp az, (ih z).mp zb⟩
    · rintro ⟨w, aw, wb⟩
      obtain ⟨z, rfl⟩ := e.surjective w
      exact ⟨z, (arc a z).mpr aw, (ih z).mpr wb⟩

variable [Fintype V] [Fintype W]

private theorem score_le_equiv (e : V ≃ W) (arc : ∀ a b, D a b ↔ E (e a) (e b)) :
    score D ≤ score E := by
  obtain ⟨S, g, hs⟩ := score_max D
  rw [← hs, ← card_map e.toEmbedding]
  apply score_bound
  intro a ha b hb c hc
  obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
  obtain ⟨z, hz, rfl⟩ := mem_map.mp hc
  simp only [Equiv.toEmbedding_apply, ne_eq, e.injective.eq_iff, Between, ← walk_equiv e arc]
  exact g x hx y hy z hz

/-- A vertex bijection preserving and reflecting arcs preserves the general position number. -/
theorem score_equiv (e : V ≃ W) (arc : ∀ a b, D a b ↔ E (e a) (e b)) :
    score D = score E := by
  refine le_antisymm (score_le_equiv e arc) (score_le_equiv e.symm ?_)
  intro x y
  simp [arc]

private theorem number_sides [DecidableEq V] (X : Finset V)
    (hx : X.card = 4) (hy : (univ \ X).card = 2) :
    ∃ e : V ≃ Fin 6, ∀ a, (e a).val < 4 ↔ a ∈ X := by
  let l : {a // a ∈ X} ≃ {i : Fin 6 // i.val < 4} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, filter_mem_eq_inter, univ_inter, hx]
      decide)
  let r : {a // a ∉ X} ≃ {i : Fin 6 // ¬ i.val < 4} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, filter_notMem_eq_sdiff, hy]
      decide)
  let e := ((Equiv.sumCompl (· ∈ X)).symm.trans (l.sumCongr r)).trans
    (Equiv.sumCompl (fun i : Fin 6 => i.val < 4))
  refine ⟨e, fun a => ?_⟩
  by_cases h : a ∈ X
  · simpa [e, Equiv.sumCompl_symm_apply_of_pos h, h] using (l ⟨a, h⟩).property
  · simpa [e, Equiv.sumCompl_symm_apply_of_neg h, h] using (r ⟨a, h⟩).property

/-- Number the independent sides separately and pull back the six-vertex cycle orientation. -/
theorem cycle_transport [DecidableEq V] {X : Finset V} (j : Join U X)
    (four : X.card = 4) (two : (univ \ X).card = 2)
    (empty : ∀ a ∉ X, ∀ b ∉ X, ¬ U a b)
    (cycle : ∃ D : Arcs (Fin 6), Orients (fun a b =>
      (a.val < 4 ∧ 4 ≤ b.val) ∨ (b.val < 4 ∧ 4 ≤ a.val)) D ∧ score D = 2) :
    ∃ D, Orients U D ∧ score D = 2 := by
  obtain ⟨e, side⟩ := number_sides X four two
  obtain ⟨D, o, sc⟩ := cycle
  have adj (a b : V) : U a b ↔
      ((e a).val < 4 ∧ 4 ≤ (e b).val) ∨ ((e b).val < 4 ∧ 4 ≤ (e a).val) := by
    simp only [← not_lt, side]
    by_cases ha : a ∈ X
    · simp [ha, j.adj a ha b]
    by_cases hb : b ∈ X
    · rw [j.sym a b, j.adj b hb a]
      simp [ha, hb]
    · simp [ha, hb, empty a ha b hb]
  refine ⟨fun a b => D (e a) (e b), ?_, ?_⟩
  · intro a b
    rw [adj]
    exact o (e a) (e b)
  · exact (score_equiv (E := D) e (fun _ _ => Iff.rfl)).trans sc

end

/-! ## Classification for joins with a larger independent side -/

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Suppose the independent side of a join has at least two more vertices
than the other, nonempty side. A score at most two forces the graph K₄,₂. -/
theorem join_two_necessary (U D : Arcs V) (X : Finset V) (j : Join U X) (o : Orients U D)
    (pos : 1 ≤ (univ \ X).card) (big : (univ \ X).card + 1 < X.card) (sc : score D ≤ 2) :
    X.card = 4 ∧ (univ \ X).card = 2 ∧ ∀ a ∉ X, ∀ b ∉ X, ¬ U a b := by
  have tr := score_triples D X sc
  by_cases sh : Short D X
  · exact small_case j o sh tr pos big
  obtain ⟨u, v, d, long⟩ := longest D X sh
  obtain ⟨l, lay⟩ := make_layers j o tr long
  obtain ⟨sep, fib⟩ := central j o tr long lay
  obtain ⟨succ, pred, extra⟩ := adjacent_layers j o long lay sep
  have le := layer_size X (univ \ X) l d lay.bound
    (fun x hx y hy ne eq => (sep x hx y hy ne eq).1) fib succ pred extra
  exact (big.not_ge le).elim

/-- For the join of an independent set of size r and a graph on s vertices,
with s ≥ 1 and r > s + 1, the orientation spectrum contains 2 exactly when
r = 4, s = 2 and the graph on the other side is edgeless. -/
theorem large_join_two (U : Arcs V) (X : Finset V) (j : Join U X)
    (pos : 1 ≤ (univ \ X).card) (big : (univ \ X).card + 1 < X.card) :
    (∃ D, Orients U D ∧ score D = 2) ↔
      X.card = 4 ∧ (univ \ X).card = 2 ∧ ∀ a ∉ X, ∀ b ∉ X, ¬ U a b := by
  constructor
  · rintro ⟨D, o, sc⟩
    exact join_two_necessary U D X j o pos big sc.le
  · rintro ⟨four, two, empty⟩
    exact cycle_transport j four two empty cycle_six

end

/-! ## Complete multipartite graphs with full spectrum -/

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

private theorem transitive_cap {W : Type*} (U D : Arcs W) (T : Finset W)
    (o : Orients U D) (tr : TransitiveOn D T) : T.card ≤ cap U T := by
  classical
  unfold cap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), D, o, tr⟩)

/-- Order the finitely many occupied parts. Direct every edge from the
earlier part to the later one. This orientation is transitive on the
whole graph, in particular on the complement of X. -/
private theorem multipartite_upper (p : V → ι) (X : Finset V) :
    Fintype.card V ≤ joinMax (fun a b => p a ≠ p b) X := by
  classical
  let e := Fintype.equivFin (univ.image p)
  let r := fun a => e ⟨p a, mem_image_of_mem p (mem_univ a)⟩
  let D : Arcs V := fun a b => r a < r b
  have eq (a b) : r a = r b ↔ p a = p b := by
    simp only [r, e.injective.eq_iff, Subtype.mk.injEq]
  have o : Orients (fun a b => p a ≠ p b) D := by
    intro a b
    exact ⟨fun h k => ne_of_lt h ((eq a b).mpr k), fun h => not_lt_of_ge (le_of_lt h),
      fun h => lt_or_gt_of_ne (mt (eq a b).mp h)⟩
  have tr : TransitiveOn D (univ \ X) := fun _ _ _ _ _ _ h k => lt_trans h k
  have h := transitive_cap _ _ _ o tr
  have total := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ] at total
  unfold joinMax
  omega

/-- Let X be a largest part of a finite complete multipartite graph with
at least two nonempty parts. All scores from two through the order of
the graph occur precisely when X is at most one larger than its complement
or the graph has just two parts of sizes four and two. -/
theorem multipartite_full (p : V → ι) (i : ι) (X : Finset V)
    (part : ∀ v, v ∈ X ↔ p v = i)
    (largest : ∀ j, (univ.filter (fun v => p v = j)).card ≤ X.card)
    (pos : 1 ≤ (univ \ X).card) :
    (∀ k, 2 ≤ k → k ≤ Fintype.card V → ∃ D, Orients (fun a b => p a ≠ p b) D ∧ score D = k) ↔
      X.card ≤ (univ \ X).card + 1 ∨
        (X.card = 4 ∧ (univ \ X).card = 2 ∧ ∀ a ∉ X, ∀ b ∉ X, p a = p b) := by
  let U : Arcs V := fun a b => p a ≠ p b
  have j : Join U X := by
    refine ⟨fun _ _ => ne_comm, ?_⟩
    intro a ha b
    unfold U
    rw [(part a).mp ha, part b]
    exact ne_comm
  have total := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ] at total
  constructor
  · intro full
    rcases le_or_gt X.card ((univ \ X).card + 1) with bal | big
    · exact .inl bal
    obtain ⟨four, two, empty⟩ :=
      (large_join_two U X j pos big).mp (full 2 le_rfl (by omega))
    exact .inr ⟨four, two, fun a ha b hb => not_not.mp (empty a ha b hb)⟩
  intro cases k lo hi
  have top : k ≤ joinMax U X := hi.trans (multipartite_upper p X)
  rcases cases with bal | ⟨four, two, rest⟩
  · by_cases hx : 2 ≤ X.card
    · have path : HasPath U univ := multipartite_path p fun a => by
        have := largest a
        omega
      exact (traceable_spectrum U X j (fun _ h => h rfl) hx path k).mpr ⟨lo, top⟩
    -- Every occupied part is a singleton, so the graph is complete.
    have inj : Function.Injective p := by
      intro a b ab
      exact card_le_one_iff.mp ((largest (p b)).trans (by omega))
        (mem_filter.mpr ⟨mem_univ a, ab⟩) (mem_filter.mpr ⟨mem_univ b, rfl⟩)
    have graph : (fun a b => p a ≠ p b) = (fun a b : V => a ≠ b) := by
      funext a b
      exact propext (not_congr inj.eq_iff)
    rw [graph]
    exact complete_score k lo hi
  · obtain ⟨L, ol, sl⟩ := cycle_transport j four two (fun a ha b hb h => h (rest a ha b hb)) cycle_six
    obtain ⟨H, oh, sh⟩ := attain_max U L ol X j
    exact multipartite_interval p L H ol oh k (sl.trans_le lo) (top.trans_eq sh.symm)

end GPInterval.Two
