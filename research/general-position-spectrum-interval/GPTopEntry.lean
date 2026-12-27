import GPTopSelect
import GPTopDefs

/-!
# Entry from a geodesic with optional auxiliary vertices

Give the exterior and auxiliary vertices ranks bounding progress per arc.
Their union has no incoming arcs. Its edges to the selected set
realize the entry labels. A walk that continues through another selected
vertex is longer than a direct entry at its endpoint, since the labels
do not increase along selected arcs.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D E : Arcs V} {J B A K T : Finset V}
    {e x y : V} {r R L : V → ℕ} {δ t infinity n : ℕ}

private theorem entry_bound
    (step : ∀ a b, b ∈ K → E a b → a ∈ K ∧ R b ≤ R a + 1)
    (hy : y ∈ K) (w : Walk E n x y) : x ∈ K ∧ R y ≤ R x + n := by
  induction n generalizing x with
  | zero =>
    rw [show x = y from w]
    exact ⟨hy, le_rfl⟩
  | succ n ih =>
    obtain ⟨u, xu, rest⟩ := w
    obtain ⟨hu, tail⟩ := ih rest
    obtain ⟨hx, one⟩ := step _ _ hu xu
    exact ⟨hx, by omega⟩

private theorem entry_general [DecidableEq V]
    (he : e ∈ K) (zero : R e = 0) (apart : Disjoint K T)
    (step : ∀ a b, b ∈ K → E a b → a ∈ K ∧ R b ≤ R a + 1)
    (path : ∀ a ∈ K, Walk E (R a) e a)
    (incoming : ∀ a b, b ∈ T → E a b → a ∈ T ∨ a ∈ K)
    (tr : TransitiveOn E T)
    (mono : ∀ a ∈ T, ∀ b ∈ T, E a b → L b ≤ L a)
    (bound : ∀ a ∈ K, ∀ b ∈ T, E a b → L b < infinity ∧ L b ≤ R a + 1)
    (reach : ∀ b ∈ T, L b < infinity → ∃ a ∈ K, E a b ∧ R a + 1 ≤ L b) :
    General E (insert e T) := by
  have avoid {a b : V} {k : ℕ} (ha : a ∈ T) (w : Walk E k a b) : b ∉ K :=
    fun hb => disjoint_left.mp apart (entry_bound step hb w).1 ha
  have short {a b : V} {k : ℕ} (ha : a ∈ T) (hb : b ∈ T) (w : Walk E k a b)
      (ne : a ≠ b) : E a b := by
    induction k generalizing b with
    | zero => exact (ne w).elim
    | succ k ih =>
      obtain ⟨u, first, last⟩ := Two.last_arc w
      by_cases eq : a = u
      · exact eq.symm ▸ last
      have hu := (incoming _ _ hb last).resolve_right (avoid ha first)
      exact tr a ha u hu b hb (ih hu first eq) last
  have dist {b : V} {k : ℕ} (hb : b ∈ T) (w : Walk E k e b) :
      L b < infinity ∧ L b ≤ k := by
    induction k generalizing b with
    | zero => exact (disjoint_left.mp apart he ((show e = b from w).symm ▸ hb)).elim
    | succ k ih =>
      obtain ⟨u, first, last⟩ := Two.last_arc w
      rcases incoming _ _ hb last with hu | hu
      · obtain ⟨lt, le⟩ := ih hu first
        have := mono u hu b hb last
        omega
      obtain ⟨lt, le⟩ := bound _ hu _ hb last
      have := (entry_bound step hu first).2
      omega
  rintro a ha b hb c hc ab bc ac ⟨m,n,p,q,least⟩
  have hm : m ≠ 0 := by rintro rfl; exact ab p
  have hn : n ≠ 0 := by rintro rfl; exact bc q
  rcases mem_insert.mp ha with rfl | ha
  · have bT := (mem_insert.mp hb).resolve_left ab.symm
    have cT := (mem_insert.mp hc).resolve_left ac.symm
    obtain ⟨lt, le⟩ := dist bT p
    have dec := mono _ bT _ cT (short bT cT q bc)
    obtain ⟨u, hu, last, len⟩ := reach c cT (dec.trans_lt lt)
    exact least (R u + 1) (by omega) (Two.append (path _ hu) (show Walk E 1 u c from ⟨c,last,rfl⟩))
  have w := Two.append p q
  have cT := (mem_insert.mp hc).resolve_left (fun eq => avoid ha w (eq.symm ▸ he))
  exact least 1 (by omega) ⟨c, short ha cT w ac, rfl⟩

/-- Direct one-step advances forward and longer jumps backward.
The auxiliary points may have equal ranks, so ties keep their old arcs. -/
private theorem entry_orient (sym : ∀ a b, U a b ↔ U b a) (o : Orients U D)
    (apart : Disjoint K T) (R : V → ℕ) :
    ∃ E, Orients U E ∧
      (∀ a b, b ∈ K → E a b → a ∈ K ∧ R b ≤ R a + 1) ∧
      (∀ a ∈ K, ∀ b, U a b → R a + 1 = R b → E a b) ∧
      (∀ a b, b ∈ T → E a b → a ∈ T ∨ a ∈ K) ∧
      (∀ a ∈ K, ∀ b ∈ T, U a b → E a b) ∧
      (∀ a ∈ T, ∀ b ∈ T, E a b ↔ D a b) := by
  let P : Arcs V := fun a b =>
    (a ∈ K ∧ (b ∉ K ∨ R a + 1 = R b ∨ R b + 1 < R a)) ∨
    (a ∈ T ∧ b ∉ K ∧ b ∉ T)
  have asym (a b) : P a b → ¬ P b a := by
    rintro (⟨ak, near⟩ | ⟨at', nbk, nbt⟩) (⟨bk, far⟩ | ⟨bt, ak', at''⟩)
    · have := near.resolve_left (not_not.mpr bk)
      have := far.resolve_left (not_not.mpr ak)
      omega
    · exact ak' ak
    · contradiction
    exact nbt bt
  let E : Arcs V := fun a b => U a b ∧ (P a b ∨ (D a b ∧ ¬ P b a))
  have oe : Orients U E := by
    intro a b
    refine ⟨And.left, ?_, ?_⟩
    · rintro ⟨_, force | ⟨d, no⟩⟩ ⟨_, back | ⟨rev, bad⟩⟩
      · exact asym _ _ force back
      · exact bad force
      · exact no back
      exact (o a b).2.1 d rev
    intro edge
    have back := (sym _ _).mp edge
    by_cases ab : P a b
    · exact .inl ⟨edge, .inl ab⟩
    by_cases ba : P b a
    · exact .inr ⟨back, .inl ba⟩
    exact ((o a b).2.2 edge).imp (fun h => ⟨edge, .inr ⟨h, ba⟩⟩)
      (fun h => ⟨back, .inr ⟨h, ab⟩⟩)
  have block {a b} (ab : E a b) : ¬ P b a :=
    fun h => (oe a b).2.1 ab ⟨(sym _ _).mp ab.1, .inl h⟩
  refine ⟨E, oe, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hb ab
    exact ⟨by_contra fun ha => block ab (.inl ⟨hb, .inl ha⟩),
      le_of_not_gt fun gt => block ab (.inl ⟨hb, .inr (.inr gt)⟩)⟩
  · exact fun a ha b edge eq => ⟨edge, .inl (.inl ⟨ha, .inr (.inl eq)⟩)⟩
  · intro a b hb ab
    by_contra! no
    exact block ab (.inr ⟨hb, no.2, no.1⟩)
  · exact fun a ha b hb edge =>
      ⟨edge, .inl (.inl ⟨ha, .inl (disjoint_right.mp apart hb)⟩)⟩
  have clear {a b} (ha : a ∈ T) (hb : b ∈ T) : ¬ P a b :=
    fun h => h.elim (fun k => disjoint_left.mp apart k.1 ha) (fun k => k.2.2 hb)
  intro a ha b hb
  exact ⟨fun h => (h.2.resolve_left (clear ha hb)).1,
    fun h => ⟨(o _ _).1 h, .inr ⟨h, clear hb ha⟩⟩⟩

private theorem entry_path (ord : PathOrder U B r) (he : e ∈ B) (first : r e = 0)
    (along : ∀ a ∈ B, ∀ b ∈ B, r a + 1 = r b → E a b) (x : V) (hx : x ∈ B) :
    Walk E (r x) e x := by
  induction h : r x generalizing x with
  | zero => exact ord.inj _ he _ hx (first.trans h.symm)
  | succ k ih =>
    have := ord.lt _ hx
    obtain ⟨u, hu, pos⟩ := ord.onto k (by omega)
    exact Two.append (ih u hu pos) (show Walk E 1 u x from ⟨x, along _ hu _ hx (by omega), rfl⟩)

variable [Fintype V] [DecidableEq V]

/-- Realise the prescribed entry distances, including those via auxiliary
vertices. The selected set plus e would contradict the geodesic obstruction. -/
theorem entry (ctx : Exterior U t J B) (ord : PathOrder U B r)
    (he : e ∈ B) (first : r e = 0) (inc : T ⊆ J) (large : t ≤ T.card + 1)
    (o : Orients U D) (tr : TransitiveOn D T)
    (cost : Distance U B A r δ L T infinity)
    (mono : ∀ x ∈ T, ∀ y ∈ T, D x y → L y ≤ L x) : False := by
  let K := B ∪ A
  let R (x : V) := if x ∈ B then r x else δ
  have bR (x : V) (hx : x ∈ B) : R x = r x := ite_eq_left hx
  have aR (x : V) (hx : x ∈ A) : R x = δ := ite_eq_right (disjoint_left.mp cost.ab hx)
  have bK : B ⊆ K := subset_union_left
  have aK : A ⊆ K := subset_union_right
  have apart : Disjoint K T := by
    refine disjoint_union_left.mpr ⟨disjoint_left.mpr ?_, cost.at'⟩
    intro x hx xt
    rw [ctx.cover] at hx
    exact (mem_sdiff.mp hx).2 (inc xt)
  obtain ⟨E, oe, step, forward, incoming, cross, same⟩ :=
    entry_orient ctx.sym o apart R
  have along (x) (hx : x ∈ B) (y) (hy : y ∈ B) (eq : r x + 1 = r y) : E x y :=
    forward x (bK hx) y (ord.next _ hx _ hy eq) (by rw [bR x hx, bR y hy, eq])
  have geo (x) (hx : x ∈ B) (y) (hy : y ∈ B) (n) (w : Walk E n x y) :
      r y ≤ r x + n := by
    rw [← bR y hy, ← bR x hx]
    exact (entry_bound step (bK hy) w).2
  have path (x) (hx : x ∈ K) : Walk E (R x) e x := by
    rcases mem_union.mp hx with hb | ha
    · rw [bR x hb]
      exact entry_path ord he first along x hb
    obtain ⟨y, hy, edge, len⟩ := cost.aux _ ha
    have arc := forward y (bK hy) x edge (by rw [aR x ha, bR y hy, len])
    rw [aR x ha, ← len]
    exact Two.append (entry_path ord he first along y hy) (show Walk E 1 y x from ⟨x, arc, rfl⟩)
  have trans : TransitiveOn E T := by
    intro a ha b hb c hc ab bc
    exact (same _ ha _ hc).mpr (tr a ha b hb c hc ((same _ ha _ hb).mp ab)
      ((same _ hb _ hc).mp bc))
  have gen : General E (insert e T) := by
    refine entry_general (bK he) ((bR _ he).trans first) apart step path incoming trans
      (L := L) (infinity := infinity) (fun a ha b hb ab => mono a ha b hb
        ((same _ ha _ hb).mp ab)) ?_ ?_
    · intro a ha b hb ab
      have edge := (oe _ _).1 ab
      rcases mem_union.mp ha with left | right
      · rw [bR _ left]
        have le := cost.viaB _ hb _ left edge
        have top := ord.lt _ left
        have cap := cost.boundB
        exact ⟨by omega, le⟩
      rw [aR _ right]
      have le := cost.viaA _ hb _ right edge
      exact ⟨le.trans_lt cost.boundA, le⟩
    intro b hb finite
    rcases cost.hit b hb finite with ⟨a, ha, ab, eq⟩ | ⟨a, ha, ab, eq⟩
    · exact ⟨a, bK ha, cross _ (bK ha) _ hb ab, by rw [bR _ ha, eq]⟩
    exact ⟨a, aK ha, cross _ (aK ha) _ hb ab, by rw [aR _ ha, eq]⟩
  have hi := score_bound E _ gen
  rw [card_insert_of_notMem (disjoint_left.mp apart (bK he))] at hi
  exact impossible ctx ord oe (large.trans hi) along geo

end GPInterval.Rank.Pair.Top
