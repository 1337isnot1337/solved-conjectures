import GPPathOrder
import GPTwoCliques

/-!
# Scores from a transitively orientable suffix of a Hamilton path

The main theorem is GPInterval.Rank.suffix_comparability_band. Two
consequences are the full spectrum of a traceable comparability graph
and attainment of all scores through four on a traceable graph of order
at least four. These address cases of Conjecture 4.30 of Chandran et al.,
arXiv:2604.15909v1.

For a suffix H of size t, use the preceding geodesic with every boundary
edge directed into H. If the orientation on H is transitive, a missing
score t forces at least t−1 selected vertices of H even after a selected
vertex becomes a sink. We use an order obstructing all such selections,
or a structural decomposition around a common vertex of the induced
three-vertex paths. Several cases use the shorter suffix of size t−1.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {H A B : Finset V} {v : V}

theorem path_connected (sym : ∀ u v, U u v ↔ U v u) (path : HasPath U H) :
    ∀ A ⊆ H, A.Nonempty → A ≠ H → ∃ x ∈ A, ∃ y ∈ H, y ∉ A ∧ U x y := by
  obtain ⟨r, ord⟩ := path
  rintro A sub ⟨a, ha⟩ ne
  by_contra no
  obtain ⟨z, hz, zero⟩ := ord.onto 0 (card_pos.mpr ⟨a, sub ha⟩)
  have same (x : V) (hx : x ∈ H) : x ∈ A ↔ z ∈ A := by
    induction pos : r x generalizing x with
    | zero => rw [ord.inj x hx z hz (pos.trans zero.symm)]
    | succ n ih =>
      obtain ⟨y, hy, eq⟩ := ord.onto n (by have := ord.lt x hx; omega)
      have yx := ord.next y hy x hx (by omega)
      apply Iff.trans _ (ih y hy eq)
      exact ⟨fun h => by_contra fun e => no ⟨x, h, y, hy, e, (sym y x).mp yx⟩,
        fun h => by_contra fun e => no ⟨y, h, x, hx, e, yx⟩⟩
  exact ne (Subset.antisymm sub fun x hx => (same x hx).mpr ((same a (sub ha)).mp ha))

variable [DecidableEq V]

/-- Deleting a vertex meeting every induced three-vertex path leaves
adjacency transitive on distinct endpoints. -/
private def Cluster (U : Arcs V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, U x y → U y z → x ≠ z → U x z

omit [DecidableEq V] in
private theorem Cluster.subset (cluster : Cluster U A) (sub : B ⊆ A) : Cluster U B :=
  fun x hx y hy z hz => cluster x (sub hx) y (sub hy) z (sub hz)

omit [DecidableEq V] in
private theorem Cluster.complete (cluster : Cluster U A) (sym : ∀ u v, U u v ↔ U v u)
    (path : HasPath U A) : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → U x y := by
  apply (clique_or_path sym path).resolve_right
  rintro ⟨x, hx, y, hy, z, hz, xy, yz, ne, gap⟩
  exact gap (cluster x hx y hy z hz xy yz ne)

variable [Fintype V] {r : V → ℕ}

private def Suffix (r : V → ℕ) (H : Finset V) : Prop :=
  ∀ x, x ∈ H ↔ (univ \ H).card ≤ r x

private theorem Suffix.path (s : Suffix r H) (ord : PathOrder U univ r) : HasPath U H := by
  refine ⟨_, middle_order ord H (univ \ H).card (Fintype.card V) (card_le_univ _) le_rfl ?_⟩
  intro x
  have lt : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  simp [s x, lt]

private theorem Suffix.before (s : Suffix r H) (ord : PathOrder U univ r) :
    HasPath U (univ \ H) := by
  refine ⟨_, middle_order ord _ 0 (univ \ H).card (by omega) (card_le_univ _) ?_⟩
  intro x
  simp [s x]

private theorem Suffix.drop (s : Suffix r H) (ord : PathOrder U univ r) (pos : 0 < H.card) :
    ∃ h ∈ H, Suffix r (H.erase h) := by
  have size := card_sdiff_add_card_eq_card (subset_univ H)
  obtain ⟨h, _, eq⟩ := ord.onto (univ \ H).card (by omega)
  have hh := (s h).mpr eq.ge
  have diff := card_sdiff_add_card_eq_card (subset_univ (H.erase h))
  have := card_erase_add_one hh
  refine ⟨h, hh, ?_⟩
  intro x
  have same : x = h ↔ r x = r h :=
    ⟨fun e => congrArg r e, ord.inj x (mem_univ _) h (mem_univ _)⟩
  rw [mem_erase, s x, Ne, same]
  omega

private theorem suffix_size (ord : PathOrder U univ r) {t : ℕ} (bound : t ≤ Fintype.card V) :
    ∃ H : Finset V, Suffix r H ∧ H.card = t := by
  let A := front r (Fintype.card V - t)
  have size : A.card = Fintype.card V - t := card_front ord _ (by omega)
  refine ⟨univ \ A, ?_, ?_⟩
  · intro x
    have eq : univ \ (univ \ A) = A := by ext; simp
    rw [eq, size]
    simp [A, mem_front]
  rw [card_sdiff_of_subset (subset_univ _), card_univ, size]
  omega

private theorem Suffix.mono (s : Suffix r H) (small : Suffix r B) (size : B.card ≤ H.card) :
    B ⊆ H := by
  have := card_sdiff_add_card_eq_card (subset_univ B)
  have := card_sdiff_add_card_eq_card (subset_univ H)
  intro x hx
  exact (s x).mpr (le_trans (by omega) ((small x).mp hx))

/-- After deleting v each of the two remaining paths forms a clique. -/
private theorem same_side (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U univ r) (s : Suffix r H) (hv : v ∈ H)
    (cluster : Cluster U (H.erase v)) :
    ∀ x ∈ H.erase v, ∀ y ∈ H.erase v, (r x < r v ↔ r y < r v) → x ≠ y → U x y := by
  let L := (H.erase v).filter fun z => r z < r v
  let R := (H.erase v).filter fun z => ¬ r z < r v
  have high (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have bound := (s v).mp hv
  have eq (x : V) : x = v ↔ r x = r v :=
    ⟨congrArg r, ord.inj x (mem_univ _) v (mem_univ _)⟩
  have left : HasPath U L := by
    refine ⟨_, middle_order ord L (univ \ H).card (r v) bound (high v).le ?_⟩
    intro x
    simp only [L, mem_filter, mem_erase, s x, Ne, eq x]
    omega
  have right : HasPath U R := by
    refine ⟨_, middle_order ord R (r v + 1) (Fintype.card V) (high v) le_rfl ?_⟩
    intro x
    simp only [R, mem_filter, mem_erase, s x, Ne, eq x, high x, and_true]
    omega
  intro x hx y hy side ne
  by_cases h : r x < r v
  · exact (cluster.subset (show L ⊆ H.erase v from filter_subset _ _)).complete sym left
      x (mem_filter.mpr ⟨hx, h⟩) y (mem_filter.mpr ⟨hy, side.mp h⟩) ne
  exact (cluster.subset (show R ⊆ H.erase v from filter_subset _ _)).complete sym right
    x (mem_filter.mpr ⟨hx, h⟩) y (mem_filter.mpr ⟨hy, mt side.mpr h⟩) ne

omit [Fintype V] in
/-- In a connected set H where deleting v leaves a disjoint union
of cliques, separate the component of c from the other components.
If there are at least two, v has neighbours in both parts. -/
theorem Pair.cluster_parts (sym : ∀ u v, U u v ↔ U v u)
    (conn : ∀ A ⊆ H, A.Nonempty → A ≠ H → ∃ x ∈ A, ∃ y ∈ H, y ∉ A ∧ U x y)
    (hv : v ∈ H)
    (cluster : ∀ x ∈ H.erase v, ∀ y ∈ H.erase v, ∀ z ∈ H.erase v,
      U x y → U y z → x ≠ z → U x z)
    (gap : ¬ (∀ a ∈ H.erase v, ∀ b ∈ H.erase v, a ≠ b → U a b))
    {c : V} (hc : c ∈ H.erase v) :
    ∃ C D : Finset V, (∀ x, x ∈ H ↔ x = v ∨ x ∈ C ∨ x ∈ D) ∧
      v ∉ C ∧ v ∉ D ∧ Disjoint C D ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → U a b) ∧
      (∀ a ∈ C, ∀ b ∈ D, ¬ U a b) ∧ c ∈ C ∧ (∃ u ∈ C, U v u) ∧ (∃ w ∈ D, U v w) := by
  classical
  let C := (H.erase v).filter fun x => x = c ∨ U x c
  let D := H.erase v \ C
  have cC : c ∈ C := mem_filter.mpr ⟨hc, .inl rfl⟩
  have subC : C ⊆ H.erase v := filter_subset _ _
  have subD : D ⊆ H.erase v := sdiff_subset
  have vc : v ∉ C := fun h => notMem_erase _ _ (subC h)
  have vd : v ∉ D := fun h => notMem_erase _ _ (subD h)
  have parts (x : V) : x ∈ H ↔ x = v ∨ x ∈ C ∨ x ∈ D := by
    by_cases eq : x = v
    · simp [eq, hv]
    by_cases cx : x ∈ C
    · simp [cx, mem_of_mem_erase (subC cx)]
    simp [D, cx, eq]
  have cl (x : V) (hx : x ∈ C) (y : V) (hy : y ∈ C) (ne : x ≠ y) : U x y := by
    rcases (mem_filter.mp hx).2 with eq | xc
    · subst x
      exact (sym y c).mp ((mem_filter.mp hy).2.resolve_left ne.symm)
    rcases (mem_filter.mp hy).2 with eq | yc
    · exact eq.symm ▸ xc
    exact cluster x (subC hx) c hc y (subC hy) xc ((sym y c).mp yc) ne
  have far (x : V) (hx : x ∈ D) : ¬ (x = c ∨ U x c) :=
    fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨subD hx, h⟩)
  have sep (x : V) (hx : x ∈ C) (y : V) (hy : y ∈ D) (xy : U x y) : False := by
    have yx := (sym x y).mp xy
    have ne : y ≠ c := fun e => far y hy (.inl e)
    apply far y hy
    right
    rcases (mem_filter.mp hx).2 with eq | xc
    · exact eq ▸ yx
    exact cluster y (subD hy) x (subC hx) c hc yx xc ne
  have nonempty : D.Nonempty := by
    by_contra empty
    have all (x : V) (hx : x ∈ H.erase v) : x ∈ C :=
      by_contra fun h => empty ⟨x, mem_sdiff.mpr ⟨hx, h⟩⟩
    exact gap (fun x hx y hy => cl x (all x hx) y (all y hy))
  refine ⟨C, D, parts, vc, vd, disjoint_left.mpr (fun _ h g => (mem_sdiff.mp g).2 h),
    cl, sep, cC, ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, out, xy⟩ := conn C
      (subC.trans (erase_subset _ _)) ⟨c, cC⟩ (fun eq => vc (eq.symm ▸ hv))
    have eq := ((parts y).mp hy).resolve_right fun h => sep x hx y (h.resolve_left out) xy
    exact ⟨x, hx, eq ▸ (sym x y).mp xy⟩
  · obtain ⟨x, hx, y, hy, out, xy⟩ := conn D
      (subD.trans (erase_subset _ _)) nonempty (fun eq => vd (eq.symm ▸ hv))
    have eq := ((parts y).mp hy).resolve_right fun h =>
      sep y (h.resolve_right out) x hx ((sym x y).mp xy)
    exact ⟨x, hx, eq ▸ (sym x y).mp xy⟩

/-- Take C to be the clique of a specified vertex c. All remaining
vertices apart from v are on the other side of v along the path, and
hence also form a clique. Each clique must meet v by connectedness. -/
private theorem decompose (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U univ r) (s : Suffix r H) (hv : v ∈ H)
    (cluster : Cluster U (H.erase v))
    (gap : ¬ (∀ a ∈ H.erase v, ∀ b ∈ H.erase v, a ≠ b → U a b))
    {c : V} (hc : c ∈ H.erase v) :
    ∃ C D : Finset V, (∀ x, x ∈ H ↔ x = v ∨ x ∈ C ∨ x ∈ D) ∧
      v ∉ C ∧ v ∉ D ∧ Disjoint C D ∧
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → U a b) ∧ (∀ a ∈ D, ∀ b ∈ D, a ≠ b → U a b) ∧
      (∀ a ∈ C, ∀ b ∈ D, ¬ U a b) ∧ c ∈ C ∧ (∃ u ∈ C, U v u) ∧ (∃ w ∈ D, U v w) := by
  obtain ⟨C, D, parts, vc, vd, dis, cl, sep, cC, first, second⟩ :=
    Pair.cluster_parts sym (path_connected sym (s.path ord)) hv cluster gap hc
  refine ⟨C, D, parts, vc, vd, dis, cl, ?_, sep, cC, first, second⟩
  have subD : D ⊆ H.erase v := fun x hx => mem_erase.mpr
    ⟨fun eq => vd (eq ▸ hx), (parts x).mpr (.inr (.inr hx))⟩
  have other (x : V) (hx : x ∈ D) : ¬ (r x < r v ↔ r c < r v) := by
    intro same
    exact sep c cC x hx (same_side sym ord s hv cluster c hc x (subD hx) same.symm
      (fun eq => disjoint_left.mp dis cC (eq.symm ▸ hx)))
  intro x hx y hy
  apply same_side sym ord s hv cluster x (subD hx) y (subD hy)
  have := other x hx
  have := other y hy
  omega

/-- Handle a vertex meeting all induced three-vertex paths. A clique
after deleting v, or a universal v, allows the shorter suffix. In the
remaining case use the two-clique reversal on the entire suffix. -/
private theorem common_vertex_score (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (s : Suffix r H)
    {h : V} (hh : h ∈ H) (short : Suffix r (H.erase h))
    (gap : ¬ (∀ a ∈ H.erase h, ∀ b ∈ H.erase h, a ≠ b → U a b))
    (hv : v ∈ H) (cluster : Cluster U (H.erase v)) :
    ∃ D, Orients U D ∧ score D = H.card := by
  have path := short.path ord
  have ne : v ≠ h := by
    rintro rfl
    exact gap (cluster.complete sym path)
  have vb := mem_erase.mpr ⟨ne, hv⟩
  have sub : (H.erase h).erase v ⊆ H.erase v :=
    fun _ hx => mem_erase.mpr ⟨ne_of_mem_erase hx, mem_of_mem_erase (mem_of_mem_erase hx)⟩
  by_cases all : ∀ x ∈ H, x ≠ v → U v x
  · have scoreB := universal_suffix sym loopless (short.before ord) ⟨h, notMem_erase _ _⟩
      path gap v vb (fun x hx => all x (mem_of_mem_erase hx)) (cluster.subset sub)
    rwa [card_erase_add_one hh] at scoreB
  by_cases cl : ∀ a ∈ H.erase v, ∀ b ∈ H.erase v, a ≠ b → U a b
  · have scoreB := one_clique_suffix sym loopless (short.before ord) path gap v vb
      (fun a ha b hb => cl a (sub ha) b (sub hb)) h (notMem_erase _ _)
      (fun b hb => cl h (mem_erase.mpr ⟨ne.symm, hh⟩) b (sub hb)
        (ne_of_mem_erase (mem_of_mem_erase hb)).symm)
    rwa [card_erase_add_one hh] at scoreB
  push Not at all
  obtain ⟨c, hc, cv, miss⟩ := all
  obtain ⟨C, D, parts, vc, vd, dis, clC, clD, sep, cC, adj, w, hw, vw⟩ :=
    decompose sym ord s hv cluster cl (mem_erase.mpr ⟨cv, hc⟩)
  exact two_cliques sym loopless (s.before ord) hv parts vc vd dis clC clD sep cC miss adj hw vw

/-- Every possible single omission still leaves a forward induced
three-vertex path. Such an order forces the exact terminal score. -/
theorem Pair.ordered_terminal (sym : ∀ u v, U u v ↔ U v u)
    (path : HasPath U (univ \ H)) (ne : H.Nonempty)
    (tr : ∃ D, Orients U D ∧ TransitiveOn D H)
    (q : V → ℕ) (inj : ∀ u ∈ H, ∀ v ∈ H, q u = q v → u = v)
    (ordered : ∀ x ∈ H, ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, U a b ∧ U b c ∧ ¬ U a c ∧
      a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ q a < q b ∧ q b < q c) :
    ∃ E, Orients U E ∧ score E = H.card := by
  obtain ⟨D, o, trans⟩ := tr
  obtain ⟨E, state, _, hi⟩ := Bip.start sym path o trans
  by_contra missing
  obtain ⟨S, sub, F, ofF, tr, fwd, size⟩ :=
    selected_order U sym H q inj state hi (fun G og eq => missing ⟨G, og, eq⟩)
  have omitOne : ∃ x ∈ H, ∀ y ∈ H, y ≠ x → y ∈ S := by
    by_cases full : S = H
    · obtain ⟨x, hx⟩ := ne
      exact ⟨x, hx, fun _ h _ => full.symm ▸ h⟩
    obtain ⟨x, hx, out⟩ := (ssubset_iff_of_subset sub).mp
      (show S ⊂ H from ⟨sub, fun e => full (Subset.antisymm sub e)⟩)
    have small : (H \ S).card ≤ 1 := by rw [card_sdiff_of_subset sub]; omega
    refine ⟨x, hx, ?_⟩
    intro y hy ne
    by_contra miss
    exact ne (card_le_one_iff.mp small (mem_sdiff.mpr ⟨hy, miss⟩) (mem_sdiff.mpr ⟨hx, out⟩))
  obtain ⟨x, hx, keep⟩ := omitOne
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, gap, ax, bx, cx, f, g⟩ := ordered x hx
  have sa := keep a ha ax
  have sb := keep b hb bx
  have sc := keep c hc cx
  have fab := ((ofF a b).2.2 ab).resolve_right (fun h => lt_asymm f (fwd b sb a sa h))
  have fbc := ((ofF b c).2.2 bc).resolve_right (fun h => lt_asymm g (fwd c sc b sb h))
  exact gap ((ofF a c).1 (tr a sa b sb c sc fab fbc))

private theorem no_common_score (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (s : Suffix r H) (big : 5 ≤ H.card)
    (o : Orients U D) (trans : TransitiveOn D H)
    (no : ¬ ∃ v ∈ H, Cluster U (H.erase v)) :
    ∃ E, Orients U E ∧ score E = H.card := by
  have avoid (x : V) (hx : x ∈ H) :
      ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, U a b ∧ U b c ∧ a ≠ c ∧
        ¬ U a c ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x := by
    have h : ¬ Cluster U (H.erase x) := fun e => no ⟨x, hx, e⟩
    unfold Cluster at h
    push Not at h
    obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap⟩ := h
    exact ⟨a, mem_of_mem_erase ha, b, mem_of_mem_erase hb, c, mem_of_mem_erase hc,
      ab, bc, ac, gap, ne_of_mem_erase ha, ne_of_mem_erase hb, ne_of_mem_erase hc⟩
  obtain ⟨q, inj, ordered⟩ :=
    path_order sym loopless big (path_connected sym (s.path ord)) avoid
  exact Pair.ordered_terminal sym (s.before ord) (card_pos.mp (by omega))
    ⟨D, o, trans⟩ q inj ordered

/-- A noncomplete connected suffix of order at most three is an induced
three-vertex path. Its middle vertex is universal. -/
private theorem tiny_suffix_score (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (s : Suffix r B) (outside : ∃ x, x ∉ B)
    (small : B.card ≤ 3) (gap : ¬ (∀ a ∈ B, ∀ b ∈ B, a ≠ b → U a b)) :
    ∃ E, Orients U E ∧ score E = B.card + 1 := by
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, _⟩ :=
    (clique_or_path sym (s.path ord)).resolve_left gap
  have ne (x y : V) (xy : U x y) : x ≠ y := fun e => loopless y (e ▸ xy)
  have all (x : V) (hx : x ∈ B) (xb : x ≠ b) : U b x := by
    have set : B = {a, b, c} := by
      symm
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff, ha, hb, hc]
      simpa [ne a b ab, ac, ne b c bc] using small
    rw [set] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | h | rfl
    · exact (sym _ b).mp ab
    · exact (xb h).elim
    exact bc
  apply universal_suffix sym loopless (s.before ord) outside (s.path ord) gap b hb all
  intro x hx y hy z hz xy yz xz
  have := two_lt_card_iff.mpr ⟨x, y, z, hx, hy, hz, ne x y xy, xz, ne y z yz⟩
  have := card_erase_add_one hb
  omega

/-- Use the suffix of size t−1 if it is complete or t ≤ 4. Otherwise
test whether some vertex of the last t vertices meets every induced
three-vertex path. The transitive orientation is needed only in the
case where there is no such vertex. -/
private theorem suffix_score (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (s : Suffix r H) (lo : 2 ≤ H.card)
    (hyp : H.card ≤ 4 ∨ ∃ D, Orients U D ∧ TransitiveOn D H) :
    ∃ E, Orients U E ∧ score E = H.card := by
  obtain ⟨h, hh, short⟩ := s.drop ord (by omega)
  have size := card_erase_add_one hh
  have bound := card_le_univ H
  by_cases cl : ∀ a ∈ H.erase h, ∀ b ∈ H.erase h, a ≠ b → U a b
  · have scoreB := clique_suffix sym loopless ord short cl (by omega) (by omega)
    rwa [size] at scoreB
  by_cases small : H.card ≤ 4
  · have scoreB := tiny_suffix_score sym loopless ord short ⟨h, notMem_erase _ _⟩ (by omega) cl
    rwa [size] at scoreB
  by_cases common : ∃ v ∈ H, Cluster U (H.erase v)
  · obtain ⟨v, hv, cluster⟩ := common
    exact common_vertex_score sym loopless ord s hh short cl hv cluster
  obtain ⟨D, o, tr⟩ := hyp.resolve_left small
  exact no_common_score sym loopless ord s (by omega) o tr common

omit [DecidableEq V] in
/-- Every traceable finite simple graph attains every score from two to
the smaller of four and its order. -/
theorem traceable_through_four (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ min 4 (Fintype.card V)) :
    ∃ D, Orients U D ∧ score D = t := by
  classical
  obtain ⟨r, ord⟩ := path
  obtain ⟨H, s, size⟩ := suffix_size ord (le_min_iff.mp hi).2
  rw [← size] at lo hi ⊢
  exact suffix_score sym loopless ord s lo (.inl (le_min_iff.mp hi).1)

omit [DecidableEq V] in
/-- A transitively orientable suffix of a Hamilton path supplies every
score from two through its order. Only edges within H need be transitive. -/
theorem suffix_comparability_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (H : Finset V)
    (suffix : ∀ x, x ∈ H ↔ Fintype.card V - H.card ≤ r x)
    (comparable : ∃ D, Orients U D ∧ TransitiveOn D H)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ H.card) :
    ∃ E, Orients U E ∧ score E = t := by
  classical
  have s : Suffix r H := by
    intro x
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    exact suffix x
  obtain ⟨B, small, size⟩ := suffix_size ord (hi.trans (card_le_univ H))
  rw [← size] at lo hi ⊢
  have sub := s.mono small hi
  obtain ⟨D, o, tr⟩ := comparable
  exact suffix_score sym loopless ord small lo (.inr ⟨D, o,
    fun x hx y hy z hz => tr x (sub hx) y (sub hy) z (sub hz)⟩)

omit [DecidableEq V] in
/-- The spectrum of a traceable comparability graph of order at least two
is exactly the integer interval from two to its order. -/
theorem traceable_comparability_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (comparable : ∃ D, Orients U D ∧ TransitiveOn D univ)
    (size : 2 ≤ Fintype.card V) (t : ℕ) :
    (∃ E, Orients U E ∧ score E = t) ↔ 2 ≤ t ∧ t ≤ Fintype.card V := by
  constructor
  · rintro ⟨D, o, rfl⟩
    obtain ⟨bounds, _⟩ := Track.traceable_no_consecutive U sym loopless path size
    obtain ⟨S, _, eq⟩ := score_max D
    exact ⟨(bounds D o).1, eq ▸ card_le_univ S⟩
  rintro ⟨lo, hi⟩
  obtain ⟨r, ord⟩ := path
  exact suffix_comparability_band U sym loopless ord univ (by simp) comparable t lo (by simpa)

omit [DecidableEq V] in
/-- The interval formulation, including orders zero and one. -/
theorem traceable_comparability_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (comparable : ∃ D, Orients U D ∧ TransitiveOn D univ) : Interval U := by
  intro D E od oe t lo hi
  by_cases size : 2 ≤ Fintype.card V
  · have spec := traceable_comparability_spectrum U sym loopless path comparable size
    exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
      hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩
  obtain ⟨S, _, eq⟩ := score_max E
  have := card_le_univ S
  by_cases dt : score D = t
  · exact ⟨D, od, dt⟩
  exact ⟨E, oe, by omega⟩

end GPInterval.Rank
