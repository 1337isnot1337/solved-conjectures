import GPShortJoins

/-!
# No consecutive missing general position scores along a path

The main results are `GPInterval.Track.path_no_consecutive` and
`GPInterval.Track.traceable_no_consecutive`. The first applies above the
transitive capacity of the complement of any path. For a spanning path the
second also identifies the two endpoints of the spectrum.

The starting points are the path orientation and maximum-score characterization
of Chandran et al. (arXiv:2604.15909v1, Lemma 4.9 and Theorem 4.4).
The proofs below use the corresponding finite-graph lemmas from GPPaths.
-/

/-! # Cutting a path at a prescribed transitive capacity -/

namespace GPInterval.Track
open Finset

variable {V : Type*}

/-- Deleting the last vertex leaves the ranks of the prefix unchanged. -/
private theorem drop_last [DecidableEq V] {U : Arcs V} {P : Finset V} {r : V → ℕ}
    (order : PathOrder U P r) (x : V) (hx : x ∈ P) (last : r x + 1 = P.card) :
    PathOrder U (P.erase x) r := by
  have size := card_erase_add_one hx
  constructor
  · intro u hu
    have lt := order.lt u (mem_of_mem_erase hu)
    have ne : r u ≠ r x := fun h =>
      ne_of_mem_erase hu (order.inj u (mem_of_mem_erase hu) x hx h)
    omega
  · intro i hi
    obtain ⟨u, hu, eq⟩ := order.onto i (by omega)
    have ne : u ≠ x := by rintro rfl; omega
    exact ⟨u, mem_erase.mpr ⟨ne, hu⟩, eq⟩
  · intro u hu v hv
    exact order.inj u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
  · intro u hu v hv
    exact order.next u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)

variable [Fintype V] [DecidableEq V]

/-- Move vertices from the end of the path into its complement until the
capacity first reaches t. At the crossing, the last move gains exactly one. -/
theorem cutoff (U D : Arcs V) (o : Orients U D) (P : Finset V) (path : HasPath U P)
    (t : ℕ) (lo : cap U (univ \ P) < t) (hi : t + 1 ≤ cap U univ) :
    ∃ (A : Finset V) (x : V) (r : V → ℕ), x ∉ A ∧ PathOrder U A r ∧
      (∀ p ∈ A, r p + 1 = A.card → U p x) ∧ cap U (univ \ A) = t ∧
      cap U (univ \ insert x A) + 1 = t := by
  have pos : 0 < P.card := by
    by_contra h
    have empty : P = ∅ := card_eq_zero.mp (by omega)
    simp [empty] at lo
    omega
  obtain ⟨r, order⟩ := path
  obtain ⟨x, hx, rank⟩ := order.onto (P.card - 1) (by omega)
  have shorter := drop_last order x hx (by omega)
  by_cases below : cap U (univ \ P.erase x) < t
  · exact cutoff U D o (P.erase x) ⟨r, shorter⟩ t below hi
  have step := path_step U D o ∅ P x hx
  simp [pathScore] at step
  refine ⟨P.erase x, x, r, notMem_erase x P, shorter, ?_, by omega, ?_⟩
  · intro p hp eq
    exact order.next p (mem_of_mem_erase hp) x hx (by rw [eq, card_erase_of_mem hx, rank])
  · rw [insert_erase hx]
    omega
termination_by P.card
decreasing_by exact card_erase_lt_of_mem hx

end GPInterval.Track

/-! Turning a selected vertex into a source preserves general position on the remaining set. -/

namespace GPInterval.Track
open Finset

variable {V : Type*} {D E : Arcs V} {x a b : V} {n : ℕ}

/-- A walk starting away from a source cannot visit it. -/
theorem source_walk (outside : Outside D E x) (src : ∀ v, ¬ D v x) (ha : a ≠ x)
    (p : Walk D n a b) : Walk E n a b := by
  induction n generalizing a with
  | zero => exact p
  | succ n ih =>
    obtain ⟨w, aw, wb⟩ := p
    have hw : w ≠ x := fun e => src a (e ▸ aw)
    exact ⟨w, (outside a w ha hw).mp aw, ih hw wb⟩

/-- If the walk does not survive a change at x, split it at a visit to x. -/
private theorem walk_or_split (outside : Outside D E x) (ha : a ≠ x) (p : Walk D n a b) :
    Walk E n a b ∨ ∃ i j, i + j = n ∧ Walk D i a x ∧ Walk D j x b := by
  induction n generalizing a with
  | zero => exact .inl p
  | succ n ih =>
    obtain ⟨w, aw, wb⟩ := p
    by_cases hw : w = x
    · subst w
      exact .inr ⟨1, n, Nat.one_add n, ⟨x, aw, rfl⟩, wb⟩
    rcases ih hw wb with tail | ⟨i, j, e, wx, xb⟩
    · exact .inl ⟨w, (outside a w ha hw).mp aw, tail⟩
    exact .inr ⟨i + 1, j, by omega, ⟨w, aw, wx⟩, xb⟩

/-- Reorient the edges incident to x outwards. Between two other selected vertices,
every original shortest walk avoids x by general position and hence survives. -/
theorem make_source [DecidableEq V] (U D : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (o : Orients U D) (x : V) (S : Finset V) (gen : General D S) (hx : x ∈ S) :
    ∃ E, Orients U E ∧ Outside D E x ∧ (∀ v, ¬ E v x) ∧ General E (S.erase x) := by
  classical
  let E : Arcs V := fun u v => v ≠ x ∧ if u = x then U u v else D u v
  have out : Outside D E x := by
    intro u v hu hv
    simp [E, hu, hv]
  have src : ∀ v, ¬ E v x := fun _ h => h.1 rfl
  refine ⟨E, ?_, out, src, ?_⟩
  · have loop : ¬ U x x := by
      intro e
      obtain d | d := (o x x).2.2 e <;> exact (o x x).2.1 d d
    intro u v
    by_cases hu : u = x
    · subst u
      by_cases hv : v = x
      · subst v
        simp [E, loop]
      simp [E, hv]
    by_cases hv : v = x
    · subst v
      simp [E, hu, sym u x]
    simpa [E, hu, hv] using o u v
  rintro a ha b hb c hc ab bc ac ⟨m, n, p, q, short⟩
  obtain ⟨ax, aS⟩ := mem_erase.mp ha
  obtain ⟨bx, bS⟩ := mem_erase.mp hb
  obtain ⟨cx, cS⟩ := mem_erase.mp hc
  have back : Outside E D x := fun u v hu hv => (out u v hu hv).symm
  refine gen a aS b bS c cS ab bc ac
    ⟨m, n, source_walk back src ax p, source_walk back src bx q, ?_⟩
  intro k hk w
  have ex : ∃ i, Walk D i a c := ⟨k, w⟩
  rcases walk_or_split out ax (Nat.find_spec ex) with path | ⟨i, j, e, l, r⟩
  · exact short _ (lt_of_le_of_lt (Nat.find_min' ex w) hk) path
  exact gen a aS x hx c cS ax cx.symm ac
    ⟨i, j, l, r, fun _ h => Nat.find_min ex (e ▸ h)⟩

end GPInterval.Track

/-! Reversing one arc at a selected source while retaining a general position subset. -/

namespace GPInterval.Flip
open Finset

variable {V : Type*} {U D : Arcs V} {x p : V} {A S T : Finset V}

/-- Delete the arc from x to p and insert the reverse arc. -/
def reverse (D : Arcs V) (x p : V) : Arcs V :=
  fun u v => (D u v ∧ (u ≠ x ∨ v ≠ p)) ∨ (u = p ∧ v = x)

theorem orients (o : Orients U D) (sym : ∀ u v, U u v ↔ U v u) (xp : D x p) :
    Orients U (reverse D x p) := by
  have px : p ≠ x := by
    intro e
    subst p
    exact (o x x).2.1 xp xp
  have kept (u v : V) (d : D u v) : reverse D x p u v ∨ reverse D x p v u := by
    by_cases h : u = x ∧ v = p
    · exact .inr (.inr h.symm)
    exact .inl (.inl ⟨d, not_and_or.mp h⟩)
  intro u v
  refine ⟨?_, ?_, fun h => ((o u v).2.2 h).elim (kept u v) (fun d => (kept v u d).symm)⟩
  · rintro (⟨uv,_⟩ | ⟨rfl,rfl⟩)
    · exact (o u v).1 uv
    exact (sym _ _).mp ((o _ _).1 xp)
  · rintro (⟨uv,h⟩ | ⟨up,vx⟩) (⟨vu,k⟩ | ⟨vp,ux⟩)
    · exact (o u v).2.1 uv vu
    · exact h.elim (fun ne => ne ux) (fun ne => ne vp)
    · exact k.elim (fun ne => ne vx) (fun ne => ne up)
    · exact px (up.symm.trans ux)

private theorem outside (D : Arcs V) (x p : V) : Outside D (reverse D x p) x := by
  intro a b ax bx
  exact ⟨fun ab => .inl ⟨ab, .inl ax⟩, fun h => h.elim And.left (fun e => (bx e.2).elim)⟩

/-- Split at the last use of the new arc. The suffix from x is an old walk. -/
private theorem split_walk {a b : V} {n : ℕ} (w : Walk (reverse D x p) n a b) :
    Walk D n a b ∨
      ∃ i j, n = i+1+j ∧ Walk (reverse D x p) i a p ∧ Walk D j x b := by
  induction n generalizing a with
  | zero => exact .inl w
  | succ n ih =>
    obtain ⟨v,e,tail⟩ := w
    rcases ih tail with old | ⟨i,j,len,left,right⟩
    · rcases e with ⟨d,_⟩ | ⟨ap,vx⟩
      · exact .inl ⟨v,d,old⟩
      exact .inr ⟨0,n,by omega,ap,vx ▸ old⟩
    exact .inr ⟨i+1,j,by omega,⟨v,e,left⟩,right⟩

/-- Every walk to p starts in A or at x. The sole arc entering x comes from p. -/
private theorem reaches_p (px : p ∈ A) (src : ∀ u, ¬ D u x)
    (cut : ∀ u v, v ∈ A → reverse D x p u v → u ∈ A ∨ u = x)
    {a : V} {n : ℕ} (w : Walk (reverse D x p) n a p) : a ∈ A ∨ a = x := by
  induction n generalizing a with
  | zero => exact .inl ((show a = p from w).symm ▸ px)
  | succ n ih =>
    obtain ⟨v,e,tail⟩ := w
    rcases ih tail with h | vx
    · exact cut a v h e
    rcases e with ⟨d,_⟩ | ⟨ap,_⟩
    · exact (src a (vx ▸ d)).elim
    exact .inl (ap.symm ▸ px)

/-- A route from x in D costs at most one more step from p after the flip.
If its first step goes to p, just take the remaining steps. -/
private theorem reroute (src : ∀ u, ¬ D u x) {b : V} {n : ℕ} (w : Walk D n x b) :
    ∃ k ≤ n+1, Walk (reverse D x p) k p b := by
  have rev : reverse D x p p x := .inr ⟨rfl,rfl⟩
  cases n with
  | zero => exact ⟨1,le_rfl,x,rev,w⟩
  | succ n =>
    obtain ⟨v,e,tail⟩ := w
    have ne : v ≠ x := fun eq => src x (eq ▸ e)
    have t := Track.source_walk (outside D x p) src ne tail
    by_cases h : v = p
    · exact ⟨n,by omega,h ▸ t⟩
    exact ⟨n+2,le_rfl,x,rev,v,.inl ⟨e,.inr h⟩,t⟩

/-- Suppose the only possible entry to A from outside is from the selected
source x. After reversing x → p, discard x and keep at most one point of A. -/
theorem general (src : ∀ u, ¬ D u x) (px : p ∈ A)
    (cut : ∀ u v, v ∈ A → reverse D x p u v → u ∈ A ∨ u = x)
    (hx : x ∈ S) (gp : General D S) (sub : T ⊆ S) (out : x ∉ T)
    (one : ∀ a ∈ T, a ∈ A → ∀ b ∈ T, b ∈ A → a = b) :
    General (reverse D x p) T := by
  rintro a ha b hb c hc ab bc ac ⟨m,n,left,right,short⟩
  have ax : a ≠ x := fun e => out (e ▸ ha)
  have bx : b ≠ x := fun e => out (e ▸ hb)
  have cx : c ≠ x := fun e => out (e ▸ hc)
  -- If the second piece uses p → x then a and b both reach p.
  have tail : Walk D n b c := by
    rcases split_walk right with old | ⟨i,_,_,w,_⟩
    · exact old
    have haA := (reaches_p px src cut (Two.append left w)).resolve_right ax
    have hbA := (reaches_p px src cut w).resolve_right bx
    exact (ab (one a ha haA b hb hbA)).elim
  rcases split_walk left with old | ⟨i,j,len,pref,suf⟩
  · apply gp a (sub ha) b (sub hb) c (sub hc) ab bc ac
    refine ⟨m,n,old,tail,?_⟩
    intro k hk w
    exact short k hk (Track.source_walk (outside D x p) src ax w)
  -- In the remaining case x, b, c form a forbidden triple in D.
  apply gp x hx b (sub hb) c (sub hc) bx.symm bc cx.symm
  refine ⟨j,n,suf,tail,?_⟩
  intro k hk w
  obtain ⟨l,hl,lw⟩ := reroute (p := p) src w
  exact short (i+l) (by omega) (Two.append pref lw)

end GPInterval.Flip

/-!
# Counting before and after the reversal

A path with vertex set P controls scores above the transitive capacity of
its complement. The last two moves create a new source and then reverse
one arc, extending a directed geodesic by a single vertex.
-/

namespace GPInterval.Track

open Finset

variable {V : Type*} {U D E : Arcs V} {A S : Finset V} {x : V} {r : V → ℕ}

private theorem restrict {T : Finset V} (g : General D S) (sub : T ⊆ S) :
    General D T :=
  fun u hu v hv w hw => g u (sub hu) v (sub hv) w (sub hw)

/-- A geodesic with distinct ranks contains at most two selected vertices. -/
private theorem on_path (rank : Ranked D A r A.card)
    (inj : ∀ u ∈ A, ∀ v ∈ A, r u = r v → u = v) (sub : S ⊆ A)
    (g : General D S) : S.card ≤ 2 := by
  refine rank_count D S r 1 g ?_ ?_
  · intro u hu v hv w hw
    exact ranked_between D A r A.card rank (sub hu) (sub hv) (sub hw)
  · intro j
    apply card_le_one_iff.mpr
    intro u v hu hv
    obtain ⟨hu, eu⟩ := mem_filter.mp hu
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    exact inj u (sub hu) v (sub hv) (eu.trans ev.symm)

/- All walks ending on the original path stay on it. When x outside the path
becomes a source, these walks remain available. Conversely, no walk starting
elsewhere can reach x in the new orientation. -/
private theorem after_source [DecidableEq V] (rank : Ranked D A r A.card) (hx : x ∉ A)
    (out : Outside D E x) (src : ∀ v, ¬ E v x) (g : General E S) :
    General D (S ∩ A) := by
  have old {a b : V} {n : ℕ} (hb : b ∈ A) (w : Walk D n a b) :
      a ∈ A ∧ Walk E n a b := by
    induction n generalizing a with
    | zero =>
      rw [Walk] at w ⊢
      exact ⟨w.symm ▸ hb, w⟩
    | succ n ih =>
      rw [Walk] at w
      obtain ⟨z, az, zb⟩ := w
      obtain ⟨hz, rest⟩ := ih zb
      have ha := (rank.step a z hz az).1
      exact ⟨ha, z, (out a z (fun e => hx (e ▸ ha)) (fun e => hx (e ▸ hz))).mp az, rest⟩
  have back : Outside E D x := fun u v hu hv => (out u v hu hv).symm
  rintro a ha b hb c hc ab bc ac ⟨m, n, p, q, shortest⟩
  obtain ⟨sa, aa⟩ := mem_inter.mp ha
  obtain ⟨sb, ba⟩ := mem_inter.mp hb
  obtain ⟨sc, ca⟩ := mem_inter.mp hc
  exact g a sa b sb c sc ab bc ac ⟨m, n, (old ba p).2, (old ca q).2,
    fun k hk w => shortest k hk (source_walk back src (fun e => hx (e ▸ aa)) w)⟩

variable [Fintype V] [DecidableEq V]

/-- Direct the path forward with all chords backward, and retain an optimal
transitive set outside the path. The empty independent part of the join
construction imposes no extra hypothesis. -/
private theorem start (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (path : PathOrder U A r) :
    ∃ E, Orients U E ∧ Ranked E A r A.card ∧ cap U (univ \ A) ≤ score E := by
  have join : Join U ∅ := ⟨sym, by simp⟩
  obtain ⟨T, H, sub, oh, trans, size⟩ := cap_attained U D o (univ \ A)
  have out : ∀ u ∈ T, u ∉ (∅ : Finset V) ∧ u ∉ A :=
    fun u hu => ⟨notMem_empty u, (mem_sdiff.mp (sub hu)).2⟩
  obtain ⟨E, oe, prep, rank⟩ := prepare_order U H ∅ A T join oh out trans r path
  have gen := prepared_general U E ∅ A _ ∅ join oe prep (empty_subset _) (empty_subset _) (by simp)
  refine ⟨E, oe, rank, ?_⟩
  simpa [size] using score_bound E _ gen

private theorem outside (o : Orients U D) (g : General D S) (A : Finset V) :
    (S \ A).card ≤ cap U (univ \ A) := by
  refine cap_upper U D o _ _ ?_ (restrict g sdiff_subset)
  intro u hu
  exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hu).2⟩

/-- Equality in the counting bound forces the vertex x and two path vertices. -/
private theorem saturated {t : ℕ} (o : Orients U D) (g : General D S)
    (hx : x ∉ A) (bound : (S ∩ A).card ≤ 2)
    (capB : cap U (univ \ insert x A) + 1 = t) (big : t + 2 ≤ S.card) :
    x ∈ S ∧ (S ∩ A).card = 2 := by
  have rest := outside o g (insert x A)
  have split := card_inter_add_card_sdiff S (insert x A)
  by_cases hs : x ∈ S
  · have eq : S ∩ insert x A = insert x (S ∩ A) := by
      ext v
      by_cases hv : v = x <;> simp [hv, hs]
    rw [eq, card_insert_of_notMem (by simp [hx])] at split
    exact ⟨hs, by omega⟩
  · have eq : S ∩ insert x A = S ∩ A := by
      ext v
      by_cases hv : v = x <;> simp [hv, hs]
    rw [eq] at split
    omega

/-- Ranked vertices contribute at most two. The others are bounded by the
capacity of the induced graph off the path. -/
private theorem ranked_score (o : Orients U D) (rank : Ranked D A r A.card)
    (inj : ∀ u ∈ A, ∀ v ∈ A, r u = r v → u = v) :
    score D ≤ 2 + cap U (univ \ A) := by
  obtain ⟨T, gen, eq⟩ := score_max D
  have top : (T ∩ A).card ≤ 2 := on_path rank inj inter_subset_right
    (restrict gen inter_subset_left)
  have rest := outside o gen A
  have part := card_inter_add_card_sdiff T A
  omega

omit [Fintype V] in
/-- If the only arc into x comes from the last path vertex, append x.
No other arc at x can violate the bound on the forward change in rank. -/
private theorem extend {p : V} (path : PathOrder U A r) (rank : Ranked D A r A.card)
    (hx : x ∉ A) (hp : p ∈ A) (last : r p + 1 = A.card)
    (out : Outside D E x) (arrival : ∀ u, E u x ↔ u = p) :
    ∃ q, Ranked E (insert x A) q (insert x A).card ∧
      ∀ u ∈ insert x A, ∀ v ∈ insert x A, q u = q v → u = v := by
  let q (u : V) := if u = x then A.card else r u
  have qx : q x = A.card := ite_eq_left rfl
  have ne (u : V) (hu : u ∈ A) : u ≠ x := fun e => hx (e ▸ hu)
  have qa (u : V) (hu : u ∈ A) : q u = r u := ite_eq_right (ne u hu)
  have lt (u : V) (hu : u ∈ A) : q u < A.card := (qa u hu).trans_lt (rank.lt u hu)
  rw [card_insert_of_notMem hx]
  refine ⟨q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hua
    · omega
    · exact (lt u hua).trans (Nat.lt_succ_self _)
  · intro j hj
    by_cases h : j = A.card
    · exact ⟨x, mem_insert_self .., qx.trans h.symm⟩
    obtain ⟨u, hu, eq⟩ := rank.onto j (by omega)
    exact ⟨u, mem_insert_of_mem hu, (qa u hu).trans eq⟩
  · intro u hu v hv step
    rcases mem_insert.mp hu with rfl | hua
    · rcases mem_insert.mp hv with rfl | hva
      · omega
      · have := lt v hva
        omega
    rcases mem_insert.mp hv with rfl | hva
    · apply (arrival u).mpr
      rw [qa u hua] at step
      exact path.inj u hua p hp (by omega)
    · rw [qa u hua, qa v hva] at step
      exact (out u v (ne u hua) (ne v hva)).mp (rank.next u hua v hva step)
  · intro u v hv uv
    rcases mem_insert.mp hv with rfl | hva
    · have eq := (arrival u).mp uv
      subst u
      exact ⟨mem_insert_of_mem hp, by rw [qx, qa p hp, last]⟩
    by_cases e : u = x
    · subst u
      have := lt v hva
      exact ⟨mem_insert_self .., by omega⟩
    obtain ⟨hu, bound⟩ := rank.step u v hva ((out u v e (ne v hva)).mpr uv)
    exact ⟨mem_insert_of_mem hu, by rwa [qa u hu, qa v hva]⟩
  · intro u hu v hv eq
    rcases mem_insert.mp hu with rfl | hua <;> rcases mem_insert.mp hv with rfl | hva
    · rfl
    · have := lt v hva
      omega
    · have := lt u hua
      omega
    · rw [qa u hua, qa v hva] at eq
      exact path.inj u hua v hva eq

/-- Reverse the source arc to the last path vertex. The new geodesic gives
the upper bound. For the lower bound discard x and one selected path vertex. -/
private theorem reverse_step (sym : ∀ u v, U u v ↔ U v u)
    (path : PathOrder U A r) (rank : Ranked D A r A.card)
    (hx : x ∉ A) (last : ∀ p ∈ A, r p + 1 = A.card → U p x)
    (o : Orients U E) (out : Outside D E x) (src : ∀ u, ¬ E u x)
    (g : General E S) (sel : x ∈ S) (two : (S ∩ A).card = 2) :
    ∃ H, Orients U H ∧ S.card ≤ score H + 2 ∧
      score H ≤ 2 + cap U (univ \ insert x A) := by
  have enough : 2 ≤ A.card := two ▸ card_le_card (show S ∩ A ⊆ A from inter_subset_right)
  obtain ⟨p, hp, pe⟩ := rank.onto (A.card - 1) (by omega)
  have pend : r p + 1 = A.card := by omega
  have xp : E x p := ((o p x).2.2 (last p hp pend)).resolve_left (src p)
  let H := Flip.reverse E x p
  have oh : Orients U H := Flip.orients o sym xp
  have same : Outside D H x := by
    intro u v hu hv
    exact (out u v hu hv).trans
      ⟨fun h => .inl ⟨h, .inl hu⟩, fun h => h.elim And.left (fun e => (hv e.2).elim)⟩
  have arrival : ∀ u, H u x ↔ u = p := by
    intro u
    exact ⟨fun h => h.elim (fun e => (src u e.1).elim) And.left,
      fun e => .inr ⟨e, rfl⟩⟩
  obtain ⟨q, ext, inj⟩ := extend path rank hx hp pend same arrival
  refine ⟨H, oh, ?_, ranked_score oh ext inj⟩
  have cut (u v : V) (hv : v ∈ A) (arc : H u v) : u ∈ A ∨ u = x :=
    (mem_insert.mp (ext.step u v (mem_insert_of_mem hv) arc).1).symm
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (S ∩ A).card by omega)
  let T := (S.erase x).erase a
  have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have omit_x : x ∉ T := fun h => notMem_erase _ _ (mem_of_mem_erase h)
  have small : ((S ∩ A).erase a).card ≤ 1 := by
    rw [card_erase_of_mem ha, two]
  have one (u : V) (hu : u ∈ T) (au : u ∈ A) (v : V) (hv : v ∈ T) (av : v ∈ A) : u = v :=
    card_le_one_iff.mp small
      (mem_erase.mpr ⟨ne_of_mem_erase hu, mem_inter.mpr ⟨sub hu, au⟩⟩)
      (mem_erase.mpr ⟨ne_of_mem_erase hv, mem_inter.mpr ⟨sub hv, av⟩⟩)
  have low : T.card ≤ score H := score_bound _ _ (Flip.general src hp cut sel g sub omit_x one)
  have ax : a ≠ x := fun e => hx (e ▸ (mem_inter.mp ha).2)
  have h₁ := card_erase_add_one sel
  have h₂ := card_erase_add_one (mem_erase.mpr ⟨ax, (mem_inter.mp ha).1⟩)
  unfold T at low
  omega

/-- Given any path P, every consecutive pair in the range from one above
the capacity off P through the capacity of the whole graph contains a score. -/
theorem path_no_consecutive (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (P : Finset V) (path : HasPath U P) (t : ℕ)
    (lo : cap U (univ \ P) < t) (hi : t + 1 ≤ cap U univ) :
    ∃ H, Orients U H ∧ (score H = t ∨ score H = t + 1) := by
  by_contra missing
  have jump (H : Arcs V) (oh : Orients U H) (low : t ≤ score H) : t + 2 ≤ score H := by
    have skip : ¬ (score H = t ∨ score H = t + 1) := fun h => missing ⟨H, oh, h⟩
    omega
  obtain ⟨G, og⟩ := simple_orientation U sym loopless
  obtain ⟨A, x, r, hx, order, last, before, after⟩ := cutoff U G og P path t lo hi
  -- The first orientation realizes t off A. Its maximum set must contain x.
  obtain ⟨D, od, rank, low⟩ := start sym og order
  obtain ⟨S, gen, size⟩ := score_max D
  have big := jump D od (before ▸ low)
  have bound : (S ∩ A).card ≤ 2 :=
    on_path rank order.inj inter_subset_right (restrict gen inter_subset_left)
  have sel := (saturated od gen hx bound after (by omega)).1
  -- All but x survive when x becomes a source. A new maximum set again
  -- contains x and exactly two vertices of A.
  obtain ⟨E, oe, out, src, keep⟩ := make_source U D sym od x S gen sel
  have h₁ := card_erase_add_one sel
  have h₂ := score_bound E _ keep
  have large := jump E oe (by omega)
  obtain ⟨T, good, eq⟩ := score_max E
  have top := on_path rank order.inj inter_subset_right (after_source rank hx out src good)
  obtain ⟨xt, two⟩ := saturated oe good hx top after (by omega)
  obtain ⟨H, oh, left, right⟩ := reverse_step sym order rank hx last oe out src good xt two
  exact missing ⟨H, oh, by omega⟩

omit [DecidableEq V] in
private theorem pair_bound (D : Arcs V) (size : 2 ≤ Fintype.card V) :
    2 ≤ score D := by
  obtain ⟨T, _, card⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 2) (by simpa)
  have g : General D T := by
    intro u hu v hv w hw uv vw uw
    have := two_lt_card_iff.mpr ⟨u, v, w, hu, hv, hw, uv, uw, vw⟩
    omega
  exact card ▸ score_bound D T g

omit [DecidableEq V] in
/-- For a traceable graph of order at least two the least score is two, the
largest is the transitive capacity, and two successive scores cannot both
be missing between those endpoints. Isolated gaps are not excluded. -/
theorem traceable_no_consecutive (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ) (size : 2 ≤ Fintype.card V) :
    (∀ D, Orients U D → 2 ≤ score D ∧ score D ≤ cap U univ) ∧
    (∃ D, Orients U D ∧ score D = 2) ∧
    (∃ D, Orients U D ∧ score D = cap U univ) ∧
    ∀ t : ℕ, 2 ≤ t → t + 1 ≤ cap U univ →
      ∃ D, Orients U D ∧ (score D = t ∨ score D = t + 1) := by
  classical
  obtain ⟨G, og⟩ := simple_orientation U sym loopless
  have zero : cap U (univ \ univ) = 0 := by
    obtain ⟨T, _, sub, _, _, card⟩ := cap_attained U G og (univ \ univ)
    have bound := card_le_card sub
    rw [← card]
    simpa using bound
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D o
    obtain ⟨S, g, hs⟩ := score_max D
    exact ⟨pair_bound D size, hs ▸ cap_upper U D o univ S (subset_univ S) g⟩
  · obtain ⟨r, order⟩ := path
    obtain ⟨E, oe, rank, _⟩ := start sym og order
    have top := ranked_score oe rank order.inj
    rw [zero, add_zero] at top
    exact ⟨E, oe, le_antisymm top (pair_bound E size)⟩
  · simpa [joinMax] using attain_max U G og ∅ ⟨sym, by simp⟩
  · intro t lo hi
    exact path_no_consecutive U sym loopless univ path t (by omega) hi

end GPInterval.Track
