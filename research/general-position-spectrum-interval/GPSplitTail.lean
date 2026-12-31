import GPSplitDefs

/-!
# A geodesic prefix up to the last contact

After the last vertex adjacent to b, the rest of the path contains
a clique of size d. Realize score d on that suffix and direct every
edge between the two segments into the suffix. Its vertices are
exactly those that cannot reach b, and the prefix contributes at most
two further vertices to a general position set.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D E : Arcs V} {A B P K S : Finset V} {a b z : V} {r : V → ℕ}

/-- Walks starting in K have exactly the same lengths in the two graphs. -/
private theorem tail_general (sub : S ⊆ K)
    (eq : ∀ x ∈ K, ∀ y, D x y ↔ restricted E K x y) :
    General D S ↔ General (restricted E K) S := by
  have walks {x : V} (hx : x ∈ K) (n : ℕ) (y : V) :
      Walk D n x y ↔ Walk (restricted E K) n x y := by
    induction n generalizing x with
    | zero => exact Iff.rfl
    | succ n ih =>
      constructor
      · rintro ⟨v, e, rest⟩
        have edge := (eq _ hx _).mp e
        exact ⟨v, edge, (ih edge.2.2).mp rest⟩
      rintro ⟨v, e, rest⟩
      exact ⟨v, (eq _ hx _).mpr e, (ih e.2.2).mpr rest⟩
  have bet (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (z : V) :
      Between D x y z ↔ Between (restricted E K) x y z := by
    simp only [Between, walks (sub hx), walks (sub hy)]
  exact ⟨fun g x hx y hy z hz xy yz xz h =>
      g x hx y hy z hz xy yz xz ((bet x hx y hy z).mpr h),
    fun g x hx y hy z hz xy yz xz h =>
      g x hx y hy z hz xy yz xz ((bet x hx y hy z).mp h)⟩

private theorem prefix_count (ord : PathOrder U P r) (rank : Ranked D P r P.card)
    (g : General D S) (sub : S ⊆ P) : S.card ≤ 2 := by
  refine rank_count D S r 1 g ?_ ?_
  · intro u hu v hv w hw
    exact ranked_between D _ _ _ rank (sub hu) (sub hv) (sub hw)
  intro j
  apply card_le_one_iff.mpr
  intro u v hu hv
  obtain ⟨hu, eu⟩ := mem_filter.mp hu
  obtain ⟨hv, ev⟩ := mem_filter.mp hv
  exact ord.inj u (sub hu) v (sub hv) (eu.trans ev.symm)

/-- Prescribe E on the suffix and use a geodesic orientation on P. -/
private theorem orient_prefix [DecidableEq V] (sym : ∀ u v, U u v ↔ U v u)
    (o : Orients U E) (ord : PathOrder U P r) (sub : P ⊆ A) :
    ∃ D, Orients U D ∧ Ranked (restricted D A) P r P.card ∧
      ∀ x ∈ A \ P, ∀ y, restricted D A x y ↔ restricted E (A \ P) x y := by
  obtain ⟨G, og, _, rank⟩ := prepare_order U E ∅ P ∅ ⟨sym, by simp⟩ o (by simp)
    (by simp [TransitiveOn]) r ord
  let D : Arcs V := fun u v => if u ∉ P ∧ v ∉ P then E u v else G u v
  have into (u v : V) (hv : v ∈ P) : D u v ↔ G u v := by simp [D, hv]
  refine ⟨D, ?_, ⟨ord.lt, ord.onto, ?_, ?_⟩, ?_⟩
  · intro u v
    by_cases h : u ∉ P ∧ v ∉ P
    · simpa [D, h.1, h.2] using o u v
    have h' : ¬ (v ∉ P ∧ u ∉ P) := fun h' => h h'.symm
    simpa [D, h, h'] using og u v
  · intro u hu v hv eq
    exact ⟨(into u v hv).mpr (rank.next u hu v hv eq), sub hu, sub hv⟩
  · intro u v hv e
    exact rank.step u v hv ((into u v hv).mp e.1)
  intro x hx y
  obtain ⟨xa, xp⟩ := mem_sdiff.mp hx
  by_cases yp : y ∈ P
  · have no : ¬ D x y := fun e => xp (rank.step x y yp ((into x y yp).mp e)).1
    simp [restricted, no, yp]
  simp [restricted, D, xa, xp, yp]

/-- Every vertex of the prefix can follow it through its final contact z. -/
private theorem reach_last (ord : PathOrder U P r) (rank : Ranked (restricted D A) P r P.card)
    (hz : z ∈ P) (za : z ∈ A) (zb : U z b) (last : ∀ x ∈ P, r x ≤ r z)
    (x : V) (hx : x ∈ P) : ∃ n, Walk (sideWithSink U D A b) n x b := by
  induction dist : r z - r x generalizing x with
  | zero =>
    have := last x hx
    have eq := ord.inj x hx z hz (by omega)
    subst x
    exact ⟨1, b, .inr ⟨za, rfl, zb⟩, rfl⟩
  | succ n ih =>
    have := rank.lt z hz
    obtain ⟨y, hy, ry⟩ := rank.onto (r x + 1) (by omega)
    obtain ⟨k, w⟩ := ih y hy (by omega)
    exact ⟨k + 1, y, .inl (rank.next x hx y hy ry.symm), w⟩

/-- The part after the last contact cannot reach b. -/
private theorem tail_away (out : b ∉ A) (sub : K ⊆ A)
    (eq : ∀ x ∈ K, ∀ y, restricted D A x y ↔ restricted E K x y)
    (no : ∀ x ∈ K, ¬ U x b) : Away U D A b K := by
  intro x hx n
  induction n generalizing x with
  | zero =>
    intro w
    exact out ((show x = b from w) ▸ sub hx)
  | succ n ih =>
    rintro ⟨v, edge | edge, rest⟩
    · exact ih v ((eq x hx v).mp edge).2.2 rest
    exact no x hx edge.2.2

/-- The two scores follow by projecting a maximum set onto the two segments. -/
private theorem tail_scores [DecidableEq V] (ord : PathOrder U P r)
    (rank : Ranked (restricted D A) P r P.card)
    (eq : ∀ x ∈ A \ P, ∀ y, restricted D A x y ↔ restricted E (A \ P) x y)
    (reach : ∀ x ∈ P, ∃ n, Walk (sideWithSink U D A b) n x b)
    (away : Away U D A b (A \ P)) :
    scoreOn D A ≤ scoreOn E (A \ P) + 2 ∧ awayScore U D A b = scoreOn E (A \ P) := by
  constructor
  · obtain ⟨S, sub, gen, size⟩ := scoreOn_max D A
    have left : General (restricted D A) (S ∩ P) :=
      fun x hx y hy z hz => gen x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z (mem_inter.mp hz).1
    have right : General (restricted D A) (S \ P) :=
      fun x hx y hy z hz => gen x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1
    have sk : S \ P ⊆ A \ P := fun _ h =>
      mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    have l := prefix_count ord rank left inter_subset_right
    have h := scoreOn_bound E _ _ sk ((tail_general sk eq).mp right)
    have := card_inter_add_card_sdiff S P
    omega
  apply le_antisymm
  · obtain ⟨S, sub, gen, no, size⟩ := awayScore_max U D A b
    have sk : S ⊆ A \ P := by
      intro x hx
      refine mem_sdiff.mpr ⟨sub hx, fun xp => ?_⟩
      obtain ⟨n, w⟩ := reach x xp
      exact no x hx n w
    rw [← size]
    exact scoreOn_bound E _ _ sk ((tail_general sk eq).mp gen)
  obtain ⟨S, sub, gen, size⟩ := scoreOn_max E (A \ P)
  rw [← size]
  exact awayScore_bound U D A b S (sub.trans sdiff_subset) ((tail_general sub eq).mpr gen)
    (fun x hx => away x (sub hx))

variable [Fintype V] [DecidableEq V]

/-- The reverse order places the prescribed clique strictly after any contact. -/
private theorem tail_capacity (cut : SplitCut U A B a b) (ord : PathOrder U A r)
    (za : z ∈ A) (zb : U z b) {d : ℕ} (hi : d ≤ A.card)
    (ends : ∀ r, PathOrder U A r → Clique U (before A r d) ∧
      ∀ x ∈ before A r d, ¬ U b x) :
    d ≤ cap U (A \ before A r (r z + 1)) := by
  let s := fun x => A.card - 1 - r x
  have rev : PathOrder U A s := turn_segment cut.sym ord
  obtain ⟨cl, no⟩ := ends s rev
  have zd : d ≤ s z := le_of_not_gt fun h =>
    no z (mem_filter.mpr ⟨za, h⟩) ((cut.sym z b).mp zb)
  have sub : before A s d ⊆ A \ before A r (r z + 1) := by
    intro x hx
    obtain ⟨xa, xd⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨xa, fun h => ?_⟩
    have xz : r x < r z + 1 := (mem_filter.mp h).2
    unfold s at xd zd
    omega
  have size : (before A s d).card = d := by
    have := (path_parts rev hi).1
    have := card_sdiff_add_card_eq_card (show before A s d ⊆ A from filter_subset _ _)
    omega
  obtain ⟨F, o, _, shortcut⟩ := key_order cut.sym cut.loopless (fun _ => 0)
  refine size.symm.trans_le (trans_bound o sub ?_)
  intro u hu v _ w hw uv vw
  obtain ⟨ne, close⟩ := shortcut u v w uv vw
  exact close (cl u hu w hw ne)

/-- Orient up to the last contact as a geodesic, preserving exactly
score d among the vertices that cannot reach the sink. -/
theorem split_tail (cut : SplitCut U A B a b) (path : HasPath U A)
    (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ A.card)
    (ends : ∀ r, PathOrder U A r → Clique U (before A r d) ∧
      ∀ x ∈ before A r d, ¬ U b x) :
    ∃ D, Orients U D ∧ scoreOn D A ≤ d+2 ∧ awayScore U D A b = d := by
  classical
  obtain ⟨r, ord⟩ := path
  obtain ⟨z, hz, last⟩ := exists_max_image (A.filter fun x => U x b) r
    ⟨a, mem_filter.mpr ⟨cut.ha, cut.ab⟩⟩
  obtain ⟨za, zb⟩ := mem_filter.mp hz
  let P := before A r (r z + 1)
  have sub : P ⊆ A := filter_subset _ _
  obtain ⟨_, suffix, pref⟩ := path_parts ord (show r z + 1 ≤ A.card from ord.lt z za)
  have capK := tail_capacity cut ord za zb hi ends
  obtain ⟨E, o, size⟩ := module_induced cut.sym cut.loopless ⟨_, suffix⟩ d lo capK
  obtain ⟨D, od, rank, eq⟩ := orient_prefix cut.sym o pref sub
  have reach := reach_last pref rank (mem_filter.mpr ⟨za, Nat.lt_succ_self _⟩) za zb
    (fun x hx => Nat.le_of_lt_succ (mem_filter.mp hx).2)
  have no (x : V) (hx : x ∈ A \ P) (e : U x b) : False :=
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
      Nat.lt_succ_of_le (last x (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, e⟩))⟩)
  have out : b ∉ A := fun h => disjoint_left.mp cut.dis h cut.hb
  obtain ⟨le, away⟩ := tail_scores pref rank eq reach (tail_away out sdiff_subset eq no)
  exact ⟨D, od, le.trans_eq (congrArg (· + 2) size), away.trans size⟩

end GPInterval.Rank.Pair.Top
