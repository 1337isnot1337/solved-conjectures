import GPBridges

/-!
# Ordering induced three-vertex paths

Find two induced paths whose union has at least five vertices. A third
path omitting their possible intersection leaves a private vertex of one
of the first two paths. Moving this vertex last preserves the other paths.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [DecidableEq V] {U : Arcs V} {H T F : Finset V}

private def Triple (U : Arcs V) (H T : Finset V) : Prop :=
  T ⊆ H ∧ ∃ a b c, T = {a,b,c} ∧ U a b ∧ U b c ∧ a ≠ c ∧ ¬ U a c

private def ForwardPath (U : Arcs V) (T : Finset V) (r : V → ℕ) : Prop :=
  ∃ a b c, T = {a,b,c} ∧ U a b ∧ U b c ∧ ¬ U a c ∧ r a < r b ∧ r b < r c

private theorem Triple.size (h : Triple U H T) (loopless : ∀ x, ¬ U x x) : T.card = 3 := by
  obtain ⟨_, a, b, c, rfl, ab, bc, ac, _⟩ := h
  have ab' : a ≠ b := by rintro rfl; exact loopless _ ab
  have bc' : b ≠ c := by rintro rfl; exact loopless _ bc
  rw [card_insert_of_notMem (by simp [ab', ac]), card_pair bc']

/-- A vertex outside an induced path with a neighbour on it belongs
to an induced path. -/
private theorem neighbour_triple (sym : ∀ u v, U u v ↔ U v u)
    (h : Triple U H T) {x y : V} (hx : x ∈ T) (hy : y ∈ H) (out : y ∉ T) (xy : U x y) :
    ∃ R, Triple U H R ∧ y ∈ R := by
  obtain ⟨sub, a, b, c, rfl, ab, bc, ac, gap⟩ := h
  simp only [insert_subset_iff, singleton_subset_iff] at sub
  simp only [mem_insert, mem_singleton, not_or] at out
  have give (u v : V) (hu : u ∈ H) (hv : v ∈ H) (yu : U y u) (uv : U u v)
      (yv : y ≠ v) (miss : ¬ U y v) : ∃ R, Triple U H R ∧ y ∈ R := by
    refine ⟨{y,u,v}, ⟨?_, y, u, v, rfl, yu, uv, yv, miss⟩, by simp⟩
    simp [insert_subset_iff, hy, hu, hv]
  by_cases yb : U y b
  · by_cases ya : U y a
    · by_cases yc : U y c
      · refine ⟨{a,y,c}, ⟨?_, a, y, c, rfl, (sym _ _).mp ya, yc, ac, gap⟩, by simp⟩
        simp [insert_subset_iff, sub.1, sub.2.2, hy]
      · exact give b c sub.2.1 sub.2.2 yb bc out.2.2 yc
    · exact give b a sub.2.1 sub.1 yb ((sym _ _).mp ab) out.1 ya
  have yx := (sym _ _).mp xy
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact give _ _ sub.1 sub.2.1 yx ab out.2.1 yb
  · exact (yb yx).elim
  · exact give _ _ sub.2.2 sub.2.1 yx ((sym _ _).mp bc) out.2.1 yb

/-- If all pairs of triples meet in at least two vertices, take two
different triples with union of size four. Connectivity gives a third
triple through a new vertex. The three have a common vertex, and a
triple omitting it would have to cover the four other vertices. -/
private theorem spread (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ x, ¬ U x x)
    (big : 5 ≤ H.card)
    (conn : ∀ A ⊆ H, A.Nonempty → A ≠ H → ∃ x ∈ A, ∃ y ∈ H, y ∉ A ∧ U x y)
    (avoid : ∀ x ∈ H, ∃ T, Triple U H T ∧ x ∉ T) :
    ∃ T F, Triple U H T ∧ Triple U H F ∧ 5 ≤ (T ∪ F).card := by
  by_contra bad
  have small {X Y} (hx : Triple U H X) (hy : Triple U H Y) : (X ∪ Y).card ≤ 4 :=
    Nat.lt_succ_iff.mp (Nat.lt_of_not_ge fun h => bad ⟨X, Y, hx, hy, h⟩)
  have contain {X Y : Finset V} (hx : Triple U H X) (hy : Triple U H Y)
      {v} (here : v ∈ X) (out : v ∉ Y) : X ⊆ insert v Y := by
    have eq : insert v Y = X ∪ Y := by
      apply eq_of_subset_of_card_le
      · exact insert_subset_iff.mpr ⟨mem_union_left _ here, subset_union_right⟩
      · rw [card_insert_of_notMem out, hy.size loopless]
        exact small hx hy
    rw [eq]
    exact subset_union_left
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨T, ht, _⟩ := avoid v hv
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < T.card by rw [ht.size loopless]; decide)
  obtain ⟨F, hf, zf⟩ := avoid z (ht.1 hz)
  have four : (T ∪ F).card = 4 := by
    have inc : insert z F ⊆ T ∪ F :=
      insert_subset_iff.mpr ⟨mem_union_left _ hz, subset_union_right⟩
    have lb := card_le_card inc
    rw [card_insert_of_notMem zf, hf.size loopless] at lb
    exact le_antisymm (small ht hf) lb
  obtain ⟨x, hx, y, hy, out, xy⟩ := conn (T ∪ F) (union_subset ht.1 hf.1)
    ⟨z, mem_union_left _ hz⟩ (fun e => by rw [e] at four; omega)
  obtain ⟨yt, yf⟩ := not_or.mp (mt mem_union.mpr out)
  have outside : ∃ R, Triple U H R ∧ y ∈ R := by
    rcases mem_union.mp hx with h | h
    · exact neighbour_triple sym ht h hy yt xy
    · exact neighbour_triple sym hf h hy yf xy
  obtain ⟨R, hr, yr⟩ := outside
  obtain ⟨w, hw, neq⟩ := exists_mem_ne (show 1 < R.card by rw [hr.size loopless]; decide) y
  have wt := (mem_insert.mp (contain hr ht yr yt hw)).resolve_left neq
  have wf := (mem_insert.mp (contain hr hf yr yf hw)).resolve_left neq
  obtain ⟨G, hg, miss⟩ := avoid w (hr.1 hw)
  have inc : insert y (T ∪ F) ⊆ insert w G :=
    insert_subset_iff.mpr ⟨contain hr hg hw miss yr,
      union_subset (contain ht hg wt miss) (contain hf hg wf miss)⟩
  have h := card_le_card inc
  rw [card_insert_of_notMem out, four, card_insert_of_notMem miss, hg.size loopless] at h
  omega

/-- Move a chosen vertex of a triple so that the middle vertex of the
path lies between its endpoints. Keep the relative order of all other
vertices. The moved vertex gets an odd rank and all other ranks are even. -/
private theorem place (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ x, ¬ U x x)
    (h : Triple U H T) {v : V} (hv : v ∈ T) (r : V → ℕ) (inj : Function.Injective r) :
    ∃ q : V → ℕ, Function.Injective q ∧ ForwardPath U T q ∧
      ∀ X, v ∉ X → ForwardPath U X r → ForwardPath U X q := by
  obtain ⟨_, a, b, c, rfl, ab, bc, ac, gap⟩ := h
  have ab' : a ≠ b := by rintro rfl; exact loopless _ ab
  have bc' : b ≠ c := by rintro rfl; exact loopless _ bc
  let q (k : ℕ) (x : V) := if x = v then 2 * k + 1 else 2 * r x + 2
  have fit : ∃ k, (q k a < q k b ∧ q k b < q k c) ∨ (q k c < q k b ∧ q k b < q k a) := by
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · have ne := inj.ne bc'
      refine ⟨if r b < r c then 0 else r b + 1, ?_⟩
      simp only [q, ite_true, ite_false, Ne.symm ab', Ne.symm ac]
      split <;> omega
    · have ne := inj.ne ac
      refine ⟨min (r a) (r c) + 1, ?_⟩
      simp only [q, ite_true, ite_false, ab', Ne.symm bc']
      omega
    · have ne := inj.ne ab'
      refine ⟨if r a < r b then r b + 1 else 0, ?_⟩
      simp only [q, ite_true, ite_false, ac, bc']
      split <;> omega
  obtain ⟨k, fit⟩ := fit
  refine ⟨q k, ?_, ?_, ?_⟩
  · intro x y eq
    unfold q at eq
    split_ifs at eq with hx hy
    · exact hx.trans hy.symm
    · omega
    · omega
    · exact inj (by omega)
  · rcases fit with good | good
    · exact ⟨a, b, c, rfl, ab, bc, gap, good⟩
    · refine ⟨c, b, a, ?_, (sym _ _).mp bc, (sym _ _).mp ab,
        fun h => gap ((sym _ _).mp h), good⟩
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
  · rintro X out ⟨x, y, z, rfl, xy, yz, xz, lt, gt⟩
    simp only [mem_insert, mem_singleton, not_or] at out
    refine ⟨x, y, z, rfl, xy, yz, xz, ?_⟩
    simp only [q, Ne.symm out.1, Ne.symm out.2.1, Ne.symm out.2.2, ite_false]
    omega

variable [Fintype V]

/-- Two paths can always be placed. For distinct triples the second path
has a vertex outside the first. -/
private theorem two_paths (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ x, ¬ U x x)
    (ht : Triple U H T) (hf : Triple U H F) :
    ∃ r : V → ℕ, Function.Injective r ∧ ForwardPath U T r ∧ ForwardPath U F r := by
  let e := Fintype.equivFin V
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < T.card by rw [ht.size loopless]; decide)
  obtain ⟨p, inj, first, _⟩ := place sym loopless ht hu
    (fun x => (e x).val) (Fin.val_injective.comp e.injective)
  by_cases sub : F ⊆ T
  · have eq := eq_of_subset_of_card_le sub (by rw [ht.size loopless, hf.size loopless])
    exact ⟨p, inj, first, eq.symm ▸ first⟩
  obtain ⟨v, hv, out⟩ := not_subset.mp sub
  obtain ⟨q, distinct, second, keep⟩ := place sym loopless hf hv p inj
  exact ⟨q, distinct, keep T out first, second⟩

/-- A private vertex allows the third path to be placed last. -/
private theorem three_paths (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ x, ¬ U x x)
    {R : Finset V} (ht : Triple U H T) (hf : Triple U H F) (hr : Triple U H R)
    (out : ¬ R ⊆ T ∪ F) :
    ∃ r : V → ℕ, Function.Injective r ∧ ForwardPath U T r ∧ ForwardPath U F r ∧
      ForwardPath U R r := by
  obtain ⟨p, inj, first, second⟩ := two_paths sym loopless ht hf
  obtain ⟨v, hv, miss⟩ := not_subset.mp out
  obtain ⟨q, distinct, third, keep⟩ := place sym loopless hr hv p inj
  obtain ⟨vt, vf⟩ := not_or.mp (mt mem_union.mpr miss)
  exact ⟨q, distinct, keep T vt first, keep F vf second, third⟩

/-- In a connected graph of order at least five, if every vertex misses
some induced three-vertex path, a single linear order can witness this
for all vertices using paths directed forward. -/
theorem path_order {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {H : Finset V}
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (big : 5 ≤ H.card)
    (conn : ∀ A ⊆ H, A.Nonempty → A ≠ H → ∃ x ∈ A, ∃ y ∈ H, y ∉ A ∧ U x y)
    (none : ∀ x ∈ H, ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, U a b ∧ U b c ∧ a ≠ c ∧
      ¬ U a c ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x) :
    ∃ r : V → ℕ, (∀ u ∈ H, ∀ v ∈ H, r u = r v → u = v) ∧
      ∀ x ∈ H, ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, U a b ∧ U b c ∧ ¬ U a c ∧
        a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ r a < r b ∧ r b < r c := by
  have avoid (x) (hx : x ∈ H) : ∃ T, Triple U H T ∧ x ∉ T := by
    obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap, ax, bx, cx⟩ := none x hx
    exact ⟨{a,b,c}, ⟨by simp [insert_subset_iff, ha, hb, hc], a,b,c,rfl,ab,bc,ac,gap⟩,
      by simp [ax.symm, bx.symm, cx.symm]⟩
  obtain ⟨T, F, ht, hf, large⟩ := spread sym loopless big conn avoid
  have pivot : ∃ v ∈ H, ∀ x ∈ T, x ∈ F → x = v := by
    by_cases shared : (T ∩ F).Nonempty
    · obtain ⟨v, hv⟩ := shared
      have size := card_union_add_card_inter T F
      rw [ht.size loopless, hf.size loopless] at size
      have one := card_le_one.mp (show (T ∩ F).card ≤ 1 by omega)
      exact ⟨v, ht.1 (mem_inter.mp hv).1, fun x xt xf => one x (mem_inter.mpr ⟨xt,xf⟩) v hv⟩
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < H.card by omega)
    exact ⟨v, hv, fun x xt xf => (shared ⟨x, mem_inter.mpr ⟨xt,xf⟩⟩).elim⟩
  obtain ⟨v, hv, same⟩ := pivot
  obtain ⟨R, hr, miss⟩ := avoid v hv
  have ordered : ∃ r : V → ℕ, Function.Injective r ∧ ForwardPath U T r ∧
      ForwardPath U F r ∧ ForwardPath U R r := by
    by_cases sub : T ⊆ F ∪ R
    · have privateF : ¬ F ⊆ T ∪ R := by
        intro sub'
        have inc : T ∪ F ⊆ insert v R := by
          intro x hx
          rcases mem_union.mp hx with xt | xf
          · exact mem_insert.mpr ((mem_union.mp (sub xt)).imp_left (same x xt))
          · exact mem_insert.mpr ((mem_union.mp (sub' xf)).imp_left fun xt => same x xt xf)
        have h := card_le_card inc
        rw [card_insert_of_notMem miss, hr.size loopless] at h
        omega
      obtain ⟨r, inj, t, g, f⟩ := three_paths sym loopless ht hr hf privateF
      exact ⟨r, inj, t, f, g⟩
    obtain ⟨r, inj, f, g, t⟩ := three_paths sym loopless hf hr ht sub
    exact ⟨r, inj, t, f, g⟩
  obtain ⟨r, inj, ft, ff, fr⟩ := ordered
  refine ⟨r, fun _ _ _ _ h => inj h, ?_⟩
  intro x _
  have choose : ∃ X ⊆ H, ForwardPath U X r ∧ x ∉ X := by
    by_cases xt : x ∈ T
    · by_cases xf : x ∈ F
      · exact ⟨R, hr.1, fr, (same x xt xf).symm ▸ miss⟩
      · exact ⟨F, hf.1, ff, xf⟩
    exact ⟨T, ht.1, ft, xt⟩
  obtain ⟨X, sub, ⟨a,b,c,rfl,ab,bc,gap,lt,gt⟩, out⟩ := choose
  simp only [mem_insert, mem_singleton, not_or] at out
  simp only [insert_subset_iff, singleton_subset_iff] at sub
  exact ⟨a, sub.1, b, sub.2.1, c, sub.2.2, ab, bc, gap,
    Ne.symm out.1, Ne.symm out.2.1, Ne.symm out.2.2, lt, gt⟩

end GPInterval.Rank
