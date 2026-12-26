import GPBridges

/-! # Adding one vertex to a transitively oriented suffix -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {H : Finset V} {a b c : V}

/-- Stop at the first visit to H by forbidding all subsequent arcs. -/
private def entry (D : Arcs V) (H : Finset V) : Arcs V := fun x y => x ∉ H ∧ D x y

/-- A common finite sentinel M above all finite distances represents infinity. -/
private theorem distance_profile [Fintype V] (G : Arcs V) (a : V) :
    ∃ (f : V → ℕ) (M : ℕ), (∀ x, f x ≤ M) ∧ (∀ x, f x < M → Walk G (f x) a x) ∧
      (∀ x n, Walk G n a x → f x < M ∧ f x ≤ n) := by
  classical
  let reaches (x : V) := ∃ n, Walk G n a x
  let d (x : V) := if h : reaches x then Nat.find h else 0
  let M := univ.sup d + 1
  have lt (x : V) : d x < M := Nat.lt_succ_of_le (le_sup (f := d) (mem_univ x))
  let f (x : V) := if reaches x then d x else M
  refine ⟨f, M, ?_, ?_, ?_⟩
  · intro x
    unfold f
    split
    · exact (lt x).le
    exact le_rfl
  · intro x hx
    by_cases h : reaches x
    · simpa [f, d, h] using Nat.find_spec h
    simp [f, h] at hx
  intro x n w
  have h : reaches x := ⟨n, w⟩
  refine ⟨by simpa [f, h] using lt x, ?_⟩
  simpa [f, d, h] using Nat.find_min' h w

private theorem restore_entry {n : ℕ} (w : Walk (entry D H) n a b) : Walk D n a b := by
  induction n generalizing a with
  | zero => exact w
  | succ n ih =>
    obtain ⟨u, au, ub⟩ := w
    exact ⟨u, au.2, ih ub⟩

variable [Fintype V] [DecidableEq V] {r : V → ℕ}

/-- A walk ending before the cut has never visited H. -/
private theorem before_cut (st : Bip.State U H D) {n : ℕ} (out : b ∉ H)
    (w : Walk D n a b) : Walk (entry D H) n a b := by
  induction n generalizing a with
  | zero => exact w
  | succ n ih =>
    have ha : a ∉ H := fun h => out (bridge_closed st h w)
    obtain ⟨u, au, ub⟩ := w
    exact ⟨u, ⟨ha, au⟩, ih ub⟩

private theorem inside_shortcut (st : Bip.State U H D) (tr : TransitiveOn D H)
    {n : ℕ} (ha : a ∈ H) (w : Walk D n a b) (ne : a ≠ b) : D a b := by
  induction n generalizing a with
  | zero => exact (ne w).elim
  | succ n ih =>
    obtain ⟨u, au, ub⟩ := w
    by_cases e : u = b
    · exact e ▸ au
    have hu := st.closed ha au
    exact tr a ha u hu b (bridge_closed st hu ub) au (ih hu ub e)

/-- Whenever a suffix vertex is reached in n steps, its first-entry
distance is finite and at most n. Induct on the length of the original
walk, using the nonincrease of f after the first visit. -/
private theorem entry_general (st : Bip.State U H D) (tr : TransitiveOn D H)
    (ha : a ∉ H) (f : V → ℕ) (M : ℕ)
    (reach : ∀ x, f x < M → Walk (entry D H) (f x) a x)
    (bound : ∀ x n, Walk (entry D H) n a x → f x < M ∧ f x ≤ n)
    (mono : ∀ x ∈ H, ∀ y ∈ H, D x y → f y ≤ f x) :
    General D (insert a H) := by
  have dist {x : V} {n : ℕ} (hx : x ∈ H) (w : Walk D n a x) : f x < M ∧ f x ≤ n := by
    induction n generalizing x with
    | zero => exact (ha ((show a = x from w).symm ▸ hx)).elim
    | succ n ih =>
      obtain ⟨u, au, ux⟩ := Two.last_arc w
      by_cases hu : u ∈ H
      · obtain ⟨lt, le⟩ := ih hu au
        have := mono u hu x hx ux
        omega
      have last : Walk (entry D H) 1 u x := ⟨x, ⟨hu, ux⟩, rfl⟩
      exact bound x _ (Two.append (before_cut st hu au) last)
  rintro x hx y hy z hz xy yz xz ⟨m, n, p, q, shortest⟩
  have hm : m ≠ 0 := by rintro rfl; exact xy p
  have hn : n ≠ 0 := by rintro rfl; exact yz q
  rcases mem_insert.mp hx with rfl | hx
  · have yH := (mem_insert.mp hy).resolve_left xy.symm
    have zH := (mem_insert.mp hz).resolve_left xz.symm
    have := mono y yH z zH (inside_shortcut st tr yH q yz)
    obtain ⟨lt, le⟩ := dist yH p
    exact shortest (f z) (by omega) (restore_entry (reach z (by omega)))
  exact shortest 1 (by omega) ⟨z, inside_shortcut st tr hx (Two.append p q) xz, rfl⟩

/-- Replacing only the internal orientation preserves every first-entry walk. -/
private theorem replace_suffix (path : PathOrder U (univ \ H) r)
    (s : Bip.State U H D) (rank : Ranked D (univ \ H) r (univ \ H).card)
    {F : Arcs V} (o : Orients U F) :
    ∃ E, Bip.State U H E ∧ Ranked E (univ \ H) r (univ \ H).card ∧
      entry E H = entry D H ∧ (∀ x ∈ H, ∀ y ∈ H, E x y ↔ F x y) := by
  let E : Arcs V := fun x y => if x ∈ H ∧ y ∈ H then F x y else D x y
  have oe : Orients U E := by
    intro x y
    by_cases h : x ∈ H ∧ y ∈ H
    · simpa [E, h.1, h.2] using o x y
    have k : ¬ (y ∈ H ∧ x ∈ H) := fun e => h e.symm
    simpa [E, h, k] using s.o x y
  have same {x y : V} (hy : y ∈ univ \ H) : E x y ↔ D x y := by
    simp [E, (mem_sdiff.mp hy).2]
  have re : Ranked E (univ \ H) r (univ \ H).card :=
    ⟨rank.lt, rank.onto,
      fun u hu v hv eq => (same hv).mpr (rank.next u hu v hv eq),
      fun u v hv uv => rank.step u v hv ((same hv).mp uv)⟩
  refine ⟨E, ⟨oe, r, path, re⟩, re, ?_, ?_⟩
  · funext x y
    by_cases h : x ∈ H <;> simp [entry, E, h]
  intro x hx y hy
  simp [E, hx, hy]

/-- An internal transitive orientation along which first-entry distances
do not increase allows us to add a to the suffix. The choice rule sees
the extreme values forced by adjacency to a and by absence of cut edges. -/
theorem entry_start_order (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : PathOrder U (univ \ H) r) (a : V) (ha : a ∉ H)
    (choose : ∀ f : V → ℕ, (∀ v ∈ H, U a v → ∀ x ∈ H, f v ≤ f x) →
      (∀ v ∈ H, (∀ u, u ∉ H → ¬ U u v) → ∀ x ∈ H, f x ≤ f v) →
      ∃ D, Orients U D ∧ TransitiveOn D H ∧ ∀ x ∈ H, ∀ y ∈ H, D x y → f y ≤ f x) :
    ∃ E, Bip.State U H E ∧ Ranked E (univ \ H) r (univ \ H).card ∧ General E (insert a H) := by
  obtain ⟨G, _, st, rank, _⟩ := initial U sym loopless H path
  obtain ⟨f, M, le, reach, bound⟩ := distance_profile (entry G H) a
  have near (v : V) (hv : v ∈ H) (av : U a v) (x : V) (hx : x ∈ H) : f v ≤ f x := by
    obtain ⟨lt, one⟩ := bound v 1 ⟨v, ⟨ha, st.into ha hv av⟩, rfl⟩
    by_contra! small
    have w := reach x (by omega)
    rw [show f x = 0 by omega, Walk] at w
    exact ha (w.symm ▸ hx)
  have far (v : V) (hv : v ∈ H) (none : ∀ u, u ∉ H → ¬ U u v)
      (x : V) (_ : x ∈ H) : f x ≤ f v := by
    by_contra! small
    have w := reach v (small.trans_le (le x))
    cases n : f v with
    | zero =>
      rw [n, Walk] at w
      exact ha (w.symm ▸ hv)
    | succ k =>
      rw [n] at w
      obtain ⟨u, _, uv⟩ := Two.last_arc w
      exact none u uv.1 ((st.o u v).1 uv.2)
  obtain ⟨F, o, tr, mono⟩ := choose f near far
  obtain ⟨E, se, re, same, inner⟩ := replace_suffix path st rank o
  have trans : TransitiveOn E H := by
    intro u hu v hv w hw uv vw
    exact (inner u hu w hw).mpr
      (tr u hu v hv w hw ((inner u hu v hv).mp uv) ((inner v hv w hw).mp vw))
  rw [← same] at reach bound
  exact ⟨E, se, re, entry_general se trans ha f M reach bound
    (fun x hx y hy xy => mono x hx y hy ((inner x hx y hy).mp xy))⟩

/-- The score lower bound when only existence of the initial path matters. -/
theorem entry_start (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U (univ \ H)) (a : V) (ha : a ∉ H)
    (choose : ∀ f : V → ℕ, (∀ v ∈ H, U a v → ∀ x ∈ H, f v ≤ f x) →
      (∀ v ∈ H, (∀ u, u ∉ H → ¬ U u v) → ∀ x ∈ H, f x ≤ f v) →
      ∃ D, Orients U D ∧ TransitiveOn D H ∧ ∀ x ∈ H, ∀ y ∈ H, D x y → f y ≤ f x) :
    ∃ E, Bip.State U H E ∧ H.card + 1 ≤ score E := by
  obtain ⟨_, order⟩ := path
  obtain ⟨E, se, _, g⟩ := entry_start_order sym loopless order a ha choose
  exact ⟨E, se, by simpa [card_insert_of_notMem ha] using score_bound E _ g⟩

end GPInterval.Rank

/-! # A noncomplete suffix and orientations by decreasing keys -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] {U D : Arcs V} {H : Finset V}

/-- Refine decreasing entry values to a strict order, breaking ties by a
fixed enumeration of the vertices. -/
theorem entry_tiebreak (f : V → ℕ) :
    ∃ r : V → ℕ, Function.Injective r ∧ ∀ u v, r u < r v → f v ≤ f u := by
  let e := Fintype.equivFin V
  let M := univ.sup f
  let r (u : V) := (M - f u) * Fintype.card V + (e u).val
  have rev (u v : V) (lt : f u < f v) : r v < r u := by
    have top : f v ≤ M := le_sup (mem_univ v)
    have step := Nat.mul_le_mul_right (Fintype.card V)
      (show (M - f v).succ ≤ M - f u by omega)
    rw [Nat.succ_mul] at step
    have := (e v).isLt
    unfold r
    omega
  refine ⟨r, ?_, fun u v h => le_of_not_gt fun lt => h.not_ge (rev u v lt).le⟩
  intro u v eq
  have same : f u = f v := by
    rcases lt_trichotomy (f u) (f v) with lt | h | gt
    · exact ((rev u v lt).ne eq.symm).elim
    · exact h
    exact ((rev v u gt).ne eq).elim
  unfold r at eq
  rw [same] at eq
  exact e.injective (Fin.ext (Nat.add_left_cancel eq))

/-- Direct edges in order of decreasing key. Whenever a two-arc walk has
adjacent endpoints, the shortcut points forward. -/
theorem key_order (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (f : V → ℕ) : ∃ D, Orients U D ∧ (∀ u v, D u v → f v ≤ f u) ∧
      ∀ u v w, D u v → D v w → u ≠ w ∧ (U u w → D u w) := by
  obtain ⟨r, inj, dec⟩ := entry_tiebreak f
  let E : Arcs V := fun u v => U u v ∧ r u < r v
  refine ⟨E, ?_, fun u v h => dec u v h.2, ?_⟩
  · intro u v
    refine ⟨And.left, fun h k => h.2.not_ge k.2.le, ?_⟩
    intro uv
    rcases lt_trichotomy (r u) (r v) with lt | eq | gt
    · exact .inl ⟨uv, lt⟩
    · exact (loopless u ((inj eq).symm ▸ uv)).elim
    exact .inr ⟨(sym u v).mp uv, gt⟩
  intro u v w uv vw
  have lt := lt_trans uv.2 vw.2
  exact ⟨fun eq => lt.ne (congrArg r eq), fun uw => ⟨uw, lt⟩⟩

/-- On a noncomplete path suffix, reaching one more than its order in a
cut orientation suffices to attain that score exactly. The prescribed
order would otherwise admit a transitive subset as large as the suffix. -/
theorem noncomplete_suffix [DecidableEq V] (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U H)
    (gap : ¬ (∀ a ∈ H, ∀ b ∈ H, a ≠ b → U a b))
    (s : Bip.State U H D) (hi : H.card + 1 ≤ score D) :
    ∃ E, Orients U E ∧ score E = H.card + 1 := by
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := (clique_or_path sym path).resolve_left gap
  obtain ⟨r, inj, exclude⟩ := excluding_order U sym loopless H ha hb hc ab bc ac no
  by_contra miss
  obtain ⟨S, sub, E, o, tr, fwd, size⟩ :=
    selected_order U sym H r inj s hi (fun F ofF eq => miss ⟨F, ofF, eq⟩)
  have lt := exclude S sub E o tr fwd
  obtain ⟨T, _, th, _, _, eq⟩ := cap_attained U D s.o H
  have := card_le_card th
  omega

end GPInterval.Rank

/-! # A Hamilton path with a clique suffix -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {H A : Finset V} {r : V → ℕ} {a b x h : V}

/-- Follow the path, including a possible walk of length zero. -/
private theorem along_path (ord : PathOrder U A r) (rank : Ranked D A r A.card)
    (ha : a ∈ A) (hb : b ∈ A) (le : r a ≤ r b) : Walk D (r b - r a) a b := by
  induction eq : r b - r a generalizing a with
  | zero => exact ord.inj a ha b hb (by omega)
  | succ n ih =>
    have := rank.lt b hb
    obtain ⟨v, hv, rv⟩ := rank.onto (r a + 1) (by omega)
    exact ⟨v, rank.next a ha v hv rv.symm, ih hv (by omega) (by omega)⟩

/-- A walk ending on the path cannot advance faster than one rank per arc. -/
private theorem path_length (rank : Ranked D A r A.card) (hb : b ∈ A)
    {n : ℕ} (w : Walk D n a b) : a ∈ A ∧ r b ≤ r a + n := by
  induction n generalizing a with
  | zero => exact (show a = b from w).symm ▸ ⟨hb, le_rfl⟩
  | succ n ih =>
    obtain ⟨v, av, vb⟩ := w
    obtain ⟨hv, bound⟩ := ih vb
    obtain ⟨ha, step⟩ := rank.step a v hv av
    exact ⟨ha, by omega⟩

variable [Fintype V] [DecidableEq V]

/-- An ordered clique is transitive, so the first-entry construction applies. -/
private theorem clique_entry (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U (univ \ H) r)
    (clique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → U u v) (ha : a ∉ H) :
    ∃ D, Bip.State U H D ∧ Ranked D (univ \ H) r (univ \ H).card ∧ General D (insert a H) := by
  refine entry_start_order sym loopless ord a ha ?_
  intro f _ _
  obtain ⟨D, o, mono, trans⟩ := key_order sym loopless f
  refine ⟨D, o, ?_, fun u _ v _ => mono u v⟩
  intro u hu v _ w hw uv vw
  obtain ⟨ne, direct⟩ := trans u v w uv vw
  exact direct (clique u hu w hw ne)

/-- If every path vertex can reach h, and the last step must come from
elsewhere in H, a general position set containing H cannot use the path. -/
private theorem sink_bound (st : Bip.State U H D) (hh : h ∈ H)
    (none : ∀ u, u ∉ H → ¬ U u h)
    (reach : ∀ u, u ∉ H → ∃ n, Walk D n u h) : score D ≤ H.card + 1 := by
  classical
  by_contra! large
  obtain ⟨S, g, size⟩ := score_max D
  have top := st.path_count g
  have count := card_inter_add_card_sdiff S H
  have bound := card_le_card (show S ∩ H ⊆ H from inter_subset_right)
  have all : H ⊆ S := by
    have eq := eq_of_subset_of_card_le (show S ∩ H ⊆ H from inter_subset_right) (by omega)
    exact eq ▸ inter_subset_left
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (S \ H).card by omega)
  obtain ⟨us, out⟩ := mem_sdiff.mp hu
  have uh : u ≠ h := fun e => out (e.symm ▸ hh)
  have ex := reach u out
  have shortest := Nat.find_spec ex
  cases len : Nat.find ex with
  | zero =>
    rw [len, Walk] at shortest
    exact uh shortest
  | succ n =>
    rw [len] at shortest
    obtain ⟨v, uv, vh⟩ := Two.last_arc shortest
    have hv : v ∈ H := by
      by_contra miss
      exact none v miss ((st.o v h).1 vh)
    have ne : v ≠ h := by
      rintro rfl
      exact (st.o v v).2.1 vh vh
    exact g u us v (all hv) h (all hh) (fun eq => out (eq.symm ▸ hv)) ne uh
      ⟨n, 1, uv, ⟨h, vh, rfl⟩, fun k hk => Nat.find_min ex (by omega)⟩

/-- If score |H|+1 is missing, making the inaccessible clique vertex h a
sink preserves a larger score. The path reaches h via the first vertex x
of the clique, contradicting the preceding bound. -/
private theorem clique_gap (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U (univ \ H) r)
    (clique : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → U u v)
    (hx : x ∈ H) (ha : a ∉ H) (last : r a + 1 = (univ \ H).card) (ax : U a x)
    (hh : h ∈ H) (none : ∀ u, u ∉ H → ¬ U u h) :
    ∃ E, Orients U E ∧ score E = H.card + 1 := by
  by_contra miss
  have missing : Bip.Missing U (H.card + 1) := fun E oe eq => miss ⟨E, oe, eq⟩
  obtain ⟨D, st, rank, gen⟩ := clique_entry sym loopless ord clique ha
  have high := score_bound D _ gen
  rw [card_insert_of_notMem ha] at high
  obtain ⟨S, sub, _, bound, sink⟩ := Bip.choose sym missing st high
  have eq := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨E, se, he, keep, _, into⟩ := sink h (eq.symm ▸ hh)
  have xh : x ≠ h := fun e => none a ha (e ▸ ax)
  have tail : Walk E 2 a h :=
    ⟨x, se.into ha hx ax, h, into x (clique x hx h hh xh), rfl⟩
  have ne (u : V) (hu : u ∈ univ \ H) : u ≠ h :=
    fun e => (mem_sdiff.mp hu).2 (e.symm ▸ hh)
  have re : Ranked E (univ \ H) r (univ \ H).card := by
    refine ⟨rank.lt, rank.onto, ?_, ?_⟩
    · intro u hu v hv step
      exact (keep u v (ne u hu) (ne v hv)).mp (rank.next u hu v hv step)
    intro u v hv uv
    have hu : u ∈ univ \ H :=
      mem_sdiff.mpr ⟨mem_univ _, fun e => (mem_sdiff.mp hv).2 (se.closed e uv)⟩
    exact rank.step u v hv ((keep u v (ne u hu) (ne v hv)).mpr uv)
  have reach (u : V) (out : u ∉ H) : ∃ n, Walk E n u h := by
    have hu := mem_sdiff.mpr ⟨mem_univ u, out⟩
    have := ord.lt u hu
    have p := along_path ord re hu (mem_sdiff.mpr ⟨mem_univ a, ha⟩) (by omega)
    exact ⟨_, Two.append p tail⟩
  exact missing E se.o (le_antisymm (sink_bound se hh none reach) he)

/-- The first path vertex a already belongs to a general position set
with H. Add x if x points into all of H and every vertex of H is also
adjacent to some earlier path vertex. -/
private theorem add_clique_vertex (st : Bip.State U H D)
    (ord : PathOrder U (univ \ H) r) (rank : Ranked D (univ \ H) r (univ \ H).card)
    (ha : a ∉ H) (first : r a = 0) (hx : x ∉ H)
    (adj : ∀ z ∈ H, U x z)
    (early : ∀ z ∈ H, ∃ u, u ∉ H ∧ r u < r x ∧ U u z)
    (gen : General D (insert a H)) : General D (insert x (insert a H)) := by
  rintro u hu v hv w hw uv vw uw ⟨i, j, p, q, short⟩
  have hi : i ≠ 0 := by rintro rfl; exact uv p
  have hj : j ≠ 0 := by rintro rfl; exact vw q
  have wH : w ∈ H := by
    by_contra out
    have outV : v ∉ H := fun e => out (bridge_closed st e q)
    have outU : u ∉ H := fun e => outV (bridge_closed st e p)
    have pair {z : V} (hz : z ∈ insert x (insert a H)) (nz : z ∉ H) :
        z ∈ ({x,a} : Finset V) := by simpa [nz] using hz
    exact (not_lt_of_ge card_le_two) (two_lt_card_iff.mpr
      ⟨u, v, w, pair hu outU, pair hv outV, pair hw out, uv, uw, vw⟩)
  rcases mem_insert.mp hu with rfl | hu0
  · exact short 1 (by omega) ⟨w, st.into hx wH (adj w wH), rfl⟩
  rcases mem_insert.mp hv with rfl | hv
  · have ua := (mem_insert.mp hu0).resolve_right (fun h => hx (bridge_closed st h p))
    subst u
    have bound := (path_length rank (mem_sdiff.mpr ⟨mem_univ _, hx⟩) p).2
    obtain ⟨z, hz, lt, zw⟩ := early w wH
    have az := along_path ord rank (mem_sdiff.mpr ⟨mem_univ _, ha⟩)
      (mem_sdiff.mpr ⟨mem_univ _, hz⟩) (by omega)
    have endArc : Walk D 1 z w := ⟨w, st.into hz wH zw, rfl⟩
    exact short _ (by omega) (Two.append az endArc)
  exact gen u hu0 v hv w (mem_insert_of_mem wH) uv vw uw ⟨i, j, p, q, short⟩

/-- If a nonempty proper suffix of a Hamilton path is a clique, then the
score one above the size of that suffix occurs. -/
theorem clique_suffix (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (suffix : ∀ x, x ∈ H ↔ (univ \ H).card ≤ r x)
    (clique : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → U a b)
    (nonempty : 1 ≤ H.card) (small : H.card < Fintype.card V) :
    ∃ D, Orients U D ∧ score D = H.card + 1 := by
  let k := (univ \ H).card
  have size : k + H.card = Fintype.card V := by
    simpa [k] using card_sdiff_add_card_eq_card (subset_univ H)
  have comp (z : V) : z ∉ H ↔ r z < k := by simp [suffix, k]
  obtain ⟨x, hx, rx⟩ := ord.onto k (by rw [card_univ]; omega)
  have xH := (suffix x).mpr rx.ge
  by_cases gap : ∃ h ∈ H, ∀ u, u ∉ H → ¬ U u h
  · obtain ⟨h, hh, none⟩ := gap
    obtain ⟨p, hp, rp⟩ := ord.onto (k-1) (by rw [card_univ]; omega)
    have out := (comp p).mpr (by omega)
    have path : PathOrder U (univ \ H) r := by
      have eq : univ \ H = front r k := by ext z; simp [comp, mem_front]
      rw [eq]
      exact front_order ord k (by omega)
    exact clique_gap sym loopless path clique xH out (by change r p + 1 = k; omega)
      (ord.next p hp x hx (by omega)) hh none
  -- Move x into the geodesic and order the remaining clique by first-entry distance.
  let K := H.erase x
  have sub : K ⊆ H := erase_subset _ _
  have nx : x ∉ K := notMem_erase _ _
  have path : PathOrder U (univ \ K) r := by
    have eq : univ \ K = front r (k+1) := by
      ext z
      simp only [mem_sdiff, mem_univ, true_and, K, mem_erase, mem_front]
      have iffH : z ∈ H ↔ k ≤ r z := suffix z
      have iffX : z = x ↔ r z = k :=
        ⟨fun e => (congrArg r e).trans rx,
          fun e => ord.inj z (mem_univ _) x hx (e.trans rx.symm)⟩
      rw [iffH, ne_eq, iffX]
      omega
    rw [eq]
    exact front_order ord (k+1) (by omega)
  obtain ⟨a, _, ra⟩ := ord.onto 0 (by rw [card_univ]; omega)
  have ha : a ∉ K := fun e => (comp a).mpr (by omega) (sub e)
  have ax : x ≠ a := by rintro rfl; omega
  obtain ⟨D, st, rank, gen⟩ := clique_entry sym loopless path
    (fun u hu v hv => clique u (sub hu) v (sub hv)) ha
  have adj (z : V) (hz : z ∈ K) : U x z := clique x xH z (sub hz) (ne_of_mem_erase hz).symm
  have early (z : V) (hz : z ∈ K) : ∃ u, u ∉ K ∧ r u < r x ∧ U u z := by
    by_contra none
    apply gap
    refine ⟨z, sub hz, ?_⟩
    intro u out uz
    have := (comp u).mp out
    exact none ⟨u, fun e => out (sub e), by omega, uz⟩
  have g := add_clique_vertex st path rank ha ra nx adj early gen
  have low := score_bound D _ g
  rw [card_insert_of_notMem (by simp [ax, nx]), card_insert_of_notMem ha] at low
  have high := st.bound
  have card : K.card + 1 = H.card := card_erase_add_one xH
  exact ⟨D, st.o, by omega⟩

end GPInterval.Rank

/-! # Noncomplete suffixes with a distinguished vertex -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {H : Finset V}

/-- Break ties at a minimum by putting v last, or at a maximum by putting
v first. Then v cannot be the middle of a directed two-edge path in H. -/
private theorem universal_order (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (v : V) (all : ∀ x ∈ H, x ≠ v → U v x)
    (cluster : ∀ a ∈ H.erase v, ∀ b ∈ H.erase v, ∀ c ∈ H.erase v,
      U a b → U b c → a ≠ c → U a c)
    (f : V → ℕ) (extreme : (∀ x ∈ H, f v ≤ f x) ∨ (∀ x ∈ H, f x ≤ f v)) :
    ∃ D, Orients U D ∧ TransitiveOn D H ∧
      ∀ x ∈ H, ∀ y ∈ H, D x y → f y ≤ f x := by
  classical
  let low := ∀ x ∈ H, f v ≤ f x
  let k (x : V) := 3 * f x + (if x = v then if low then 0 else 2 else 1)
  obtain ⟨D, o, dec, short⟩ := key_order sym loopless k
  refine ⟨D, o, ?_, ?_⟩
  · intro a ha b hb c hc ab bc
    obtain ⟨ac, close⟩ := short _ _ _ ab bc
    apply close
    by_cases av : a = v
    · subst a
      exact all c hc ac.symm
    by_cases cv : c = v
    · subst c
      exact (sym _ _).mpr (all a ha av)
    by_cases bv : b = v
    · subst b
      by_cases lo : low
      · have le := dec _ _ bc
        have := lo c hc
        simp [k, lo, cv] at le
        omega
      have le := dec _ _ ab
      have := extreme.resolve_left lo a ha
      simp [k, lo, av] at le
      omega
    exact cluster a (mem_erase.mpr ⟨av, ha⟩) b (mem_erase.mpr ⟨bv, hb⟩)
      c (mem_erase.mpr ⟨cv, hc⟩) ((o _ _).1 ab) ((o _ _).1 bc) ac
  intro x _ y _ xy
  have le := dec _ _ xy
  unfold k at le
  split_ifs at le <;> omega

/-- If all vertices of H other than v form a clique and have minimum
entry value, put v first, then its non-neighbours, then its neighbours. -/
private theorem single_clique_order (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (v : V) (clique : ∀ a ∈ H.erase v, ∀ b ∈ H.erase v, a ≠ b → U a b)
    (f : V → ℕ) (low : ∀ b ∈ H.erase v, ∀ x ∈ H, f b ≤ f x) :
    ∃ D, Orients U D ∧ TransitiveOn D H ∧
      ∀ x ∈ H, ∀ y ∈ H, D x y → f y ≤ f x := by
  classical
  let k (x : V) := if x = v then 2 else if U v x then 0 else 1
  obtain ⟨D, o, dec, short⟩ := key_order sym loopless k
  have source {a b : V} (ab : D a b) : b ≠ v := by
    intro bv
    have av : a ≠ v := fun eq => loopless v (by simpa [eq, bv] using (o _ _).1 ab)
    have le := dec _ _ ab
    simp only [k, ite_eq_left bv, ite_eq_right av] at le
    split_ifs at le <;> omega
  refine ⟨D, o, ?_, fun x hx y hy xy => low y (mem_erase.mpr ⟨source xy, hy⟩) x hx⟩
  intro a ha b hb c hc ab bc
  obtain ⟨ac, close⟩ := short _ _ _ ab bc
  apply close
  have bv := source ab
  have cv := source bc
  by_cases av : a = v
  · subst a
    by_contra no
    have le := dec _ _ bc
    simp [k, bv, cv, (o _ _).1 ab, no] at le
  exact clique a (mem_erase.mpr ⟨av, ha⟩) c (mem_erase.mpr ⟨cv, hc⟩) ac

/-- A universal vertex with a neighbour before the cut can be given
minimum entry value by starting there. Without such a neighbour it has
maximum entry value from every start. -/
theorem universal_suffix (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (front : HasPath U (univ \ H)) (outside : ∃ a, a ∉ H) (path : HasPath U H)
    (gap : ¬ (∀ a ∈ H, ∀ b ∈ H, a ≠ b → U a b))
    (v : V) (hv : v ∈ H) (all : ∀ x ∈ H, x ≠ v → U v x)
    (cluster : ∀ a ∈ H.erase v, ∀ b ∈ H.erase v, ∀ c ∈ H.erase v,
      U a b → U b c → a ≠ c → U a c) :
    ∃ E, Orients U E ∧ score E = H.card + 1 := by
  obtain ⟨a, ha, extreme⟩ : ∃ a, a ∉ H ∧ (U a v ∨ ∀ u, u ∉ H → ¬ U u v) := by
    by_cases seen : ∃ a, a ∉ H ∧ U a v
    · obtain ⟨a, ha, av⟩ := seen
      exact ⟨a, ha, .inl av⟩
    obtain ⟨a, ha⟩ := outside
    exact ⟨a, ha, .inr (fun u hu uv => seen ⟨u, hu, uv⟩)⟩
  obtain ⟨D, state, high⟩ := entry_start sym loopless front a ha
    (fun f near far => universal_order sym loopless v all cluster f
      (extreme.imp (near v hv) (far v hv)))
  exact noncomplete_suffix sym loopless path gap state high

/-- If deleting v leaves one clique and a vertex before the cut sees the
whole clique, that vertex supplies minimum entry values throughout it. -/
theorem one_clique_suffix (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (front : HasPath U (univ \ H)) (path : HasPath U H)
    (gap : ¬ (∀ a ∈ H, ∀ b ∈ H, a ≠ b → U a b))
    (v : V) (_hv : v ∈ H) (vcl : ∀ a ∈ H.erase v, ∀ b ∈ H.erase v, a ≠ b → U a b)
    (h : V) (hh : h ∉ H) (adj : ∀ b ∈ H.erase v, U h b) :
    ∃ E, Orients U E ∧ score E = H.card + 1 := by
  obtain ⟨D, state, high⟩ := entry_start sym loopless front h hh
    (fun f near _ => single_clique_order sym loopless v vcl f
      (fun b hb => near b (mem_of_mem_erase hb) (adj b hb)))
  exact noncomplete_suffix sym loopless path gap state high

end GPInterval.Rank
