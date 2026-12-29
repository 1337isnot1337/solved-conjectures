import GPApexLeafDefs

/-! # Full selection at a terminal clique

The first-entry construction supplies the initial high score. A sink
order off the path then prescribes the order on the clique, since the
geodesic bound forces the entire complement of the path to be selected.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {t : ℕ}
    {z e x p : V} {X P : Finset V} {r s : V → ℕ}

/-- The terminal set consists of one clique and an isolated vertex.
Ordering by decreasing key therefore gives a transitive orientation. -/
private theorem terminal_order (ctx : LeafCtx U t z X P r e x p) (f : V → ℕ) :
    ∃ D, Orients U D ∧ TransitiveOn D (insert z X) ∧
      ∀ u ∈ insert z X, ∀ v ∈ insert z X, D u v → f v ≤ f u := by
  obtain ⟨D, o, dec, shortcut⟩ := key_order ctx.sym ctx.loopless f
  have inside {u v : V} (hu : u ∈ insert z X) (hv : v ∈ insert z X) (uv : U u v) : u ∈ X := by
    rcases mem_insert.mp hu with rfl | h
    · rcases mem_insert.mp hv with rfl | h
      · exact (ctx.loopless _ uv).elim
      exact (ctx.anti _ h uv).elim
    exact h
  refine ⟨D, o, ?_, fun u _ v _ => dec u v⟩
  intro a ha b hb c hc ab bc
  obtain ⟨ne, close⟩ := shortcut a b c ab bc
  exact close (ctx.cl _ (inside ha hb ((o a b).1 ab))
    _ (inside hc hb ((ctx.sym b c).mp ((o b c).1 bc))) ne)

/-- Any prescribed decreasing order on X can be realised while the
initial path and its outward cut stay fixed. Exactly two path vertices
and all remaining vertices are selected. -/
theorem apex_full (ctx : LeafCtx U t z X P r e x p) (ord : PathOrder U P s)
    (f : V → ℕ) :
    ∃ D S, Orients U D ∧ Ranked D P s P.card ∧ General D S ∧ S.card = t + 1 ∧
      insert z X ⊆ S ∧ (S ∩ P).card = 2 ∧ ∀ u ∈ X, ∀ v ∈ X, D u v → f v ≤ f u := by
  have path : PathOrder U (univ \ insert z X) s := ctx.cover ▸ ord
  have away : p ∉ insert z X := (mem_sdiff.mp (ctx.cover ▸ ctx.hp : p ∈ univ \ insert z X)).2
  obtain ⟨D, st, rank, gen⟩ := entry_start_order ctx.sym ctx.loopless path p away
    (fun k _ _ => terminal_order ctx k)
  have size : (insert z X).card + 1 = t := by
    rw [card_insert_of_notMem ctx.out]
    exact ctx.size
  rw [← ctx.cover] at rank
  obtain ⟨k, inj, mono⟩ := entry_tiebreak f
  -- Keep an explicit witness containing z. Score alone would not
  -- suffice when the excluded value is conditional on selecting z.
  let C (F : Arcs V) := Orients U F ∧ Ranked F P s P.card ∧
    ∃ T, General F T ∧ z ∈ T ∧ T.card = t
  have init : C D := ⟨st.o, rank, _, gen, mem_insert_of_mem (mem_insert_self ..),
    by rw [card_insert_of_notMem away,size]⟩
  obtain ⟨E, ⟨oe,re,T,gT,zt,ct⟩, best⟩ :=
    extremal U ctx.sym X k (fun _ _ _ _ h => inj h) C ⟨D,init⟩ (fun _ h => h.1)
  have state : Bip.State U (insert z X) E := ⟨oe, s, path, by rw [← ctx.cover]; exact re⟩
  have sink (u : V) (zu : E z u) : False := by
    have edge := (oe _ _).1 zu
    rcases mem_insert.mp (state.closed (mem_insert_self ..) zu) with rfl | ux
    · exact ctx.loopless _ edge
    exact ctx.anti u ux edge
  obtain ⟨S,g,n⟩ := score_max E
  have ne := ctx.miss.avoid E oe sink T gT zt ct
  have init_size := score_bound E T gT
  have few := state.path_count g
  have split := card_inter_add_card_sdiff S (insert z X)
  have bound : (S ∩ insert z X).card ≤ (insert z X).card := card_le_card inter_subset_right
  have all : insert z X ⊆ S := inter_eq_right.mp
    (eq_of_subset_of_card_le inter_subset_right (by omega))
  refine ⟨E, S, oe, re, g, by omega, all, ?_, ?_⟩
  · rw [ctx.cover, ← inter_sdiff_assoc, inter_univ]
    omega
  intro u hu v hv uv
  have us := all (mem_insert_of_mem hu)
  obtain ⟨F,of',out,src,rest⟩ := Track.make_source U (Bip.rev E) ctx.sym
    (Bip.orients_rev ctx.sym oe) u S (Bip.general_rev g) us
  have same : Outside E (Bip.rev F) u := fun a b au bu => out b a bu au
  have orient := Bip.orients_rev ctx.sym of'
  have up : u ∉ P := by simp [ctx.cover,hu]
  have fixed (a b : V) (hb : b ∈ P) : E a b ↔ Bip.rev F a b := by
    by_cases au : a = u
    · subst a
      exact iff_of_false (fun ub => up (re.step _ _ hb ub).1) (src b)
    exact same _ _ au (fun bu => up (bu ▸ hb))
  have keep : Ranked (Bip.rev F) P s P.card :=
    ⟨re.lt, re.onto, fun a ha b hb eq => (fixed _ _ hb).mp (re.next a ha b hb eq),
      fun a b hb ab => re.step a b hb ((fixed _ _ hb).mpr ab)⟩
  have zu : z ≠ u := fun h => ctx.out (h.symm ▸ hu)
  have next : C (Bip.rev F) :=
    ⟨orient,keep,_,Bip.general_rev rest,
      mem_erase.mpr ⟨zu,all (mem_insert_self ..)⟩, by
        have := card_erase_add_one us
        omega⟩
  exact mono _ _ (best u hu (Bip.rev F) next same
    (fun a au => ((orient _ _).2.2 au).resolve_right (src a)) v hv uv)

/-- Reversing the path and then all arcs gives the inward cut with
any prescribed increasing order on the clique. -/
theorem apex_full_inward (ctx : LeafCtx U t z X P r e x p) (f : V → ℕ) :
    ∃ D S, Orients U D ∧ Ranked (Bip.rev D) P (fun v => P.card - 1 - r v) P.card ∧
      General D S ∧ S.card = t + 1 ∧ insert z X ⊆ S ∧ (S ∩ P).card = 2 ∧
      ∀ u ∈ X, ∀ v ∈ X, D u v → f u ≤ f v := by
  obtain ⟨D, S, o, rank, gen, size, all, few, dec⟩ :=
    apex_full ctx (turn_segment ctx.sym ctx.ord) f
  exact ⟨Bip.rev D, S, Bip.orients_rev ctx.sym o, rank, Bip.general_rev gen, size,
    all, few, fun u hu v hv => dec v hv u hu⟩

/-- Choose x last so every other clique vertex points to x. -/
theorem apex_inward (ctx : LeafCtx U t z X P r e x p) :
    ∃ D S, Orients U D ∧ General D S ∧ S.card = t + 1 ∧ x ∈ S ∧ (S ∩ P).card ≤ 2 ∧
      Ranked (Bip.rev D) P (fun v => P.card - 1 - r v) P.card ∧
      ∀ y ∈ X.erase x, D y x := by
  obtain ⟨D, S, o, rank, gen, size, all, few, inc⟩ :=
    apex_full_inward ctx (fun v => if v = x then 1 else 0)
  refine ⟨D, S, o, gen, size, all (mem_insert_of_mem ctx.hx), few.le, rank, ?_⟩
  intro y hy
  obtain ⟨ne, mem⟩ := mem_erase.mp hy
  refine ((o y x).2.2 (ctx.cl _ mem _ ctx.hx ne)).resolve_right ?_
  intro back
  simpa [ne] using inc x ctx.hx y mem back

omit [Fintype V] [DecidableEq V] in
/-- On a shortest walk between selected vertices the last predecessor
lies outside any fully selected block containing only the target endpoint. -/
private theorem last_contact {D : Arcs V} {H S : Finset V} {a y : V}
    (o : Orients U D) (gen : General D S) (all : H ⊆ S)
    (sel : a ∈ S) (out : a ∉ H) (hy : y ∈ H) (reach : ∃ n, Walk D n a y) :
    ∃ b ∉ H, U b y := by
  classical
  have ay : a ≠ y := fun eq => out (eq ▸ hy)
  have best := Nat.find_spec reach
  cases len : Nat.find reach with
  | zero =>
    rw [len] at best
    exact (ay best).elim
  | succ n =>
    rw [len] at best
    obtain ⟨b, pre, last⟩ := Two.last_arc best
    refine ⟨b, ?_, (o b y).1 last⟩
    intro hb
    have ab : a ≠ b := fun eq => out (eq ▸ hb)
    have byne : b ≠ y := by
      rintro rfl
      exact (o _ _).2.1 last last
    exact gen a sel b (all hb) y (all hy) ab byne ay
      ⟨n, 1, pre, ⟨y, last, rfl⟩, fun _ lt => Nat.find_min reach (len ▸ lt)⟩

/-- Put y last in X. Every path vertex reaches y through e and x.
A shortest walk from a selected path vertex must enter the terminal
set at y itself, giving the required contact. -/
theorem apex_contact (ctx : LeafCtx U t z X P r e x p) :
    ∀ y ∈ X.erase x, ∃ v ∈ P, U v y := by
  intro y hy
  obtain ⟨ne, mem⟩ := mem_erase.mp hy
  obtain ⟨D, S, o, rank, gen, _, all, two, dec⟩ :=
    apex_full ctx ctx.ord (fun v => if v = y then 0 else 1)
  have xy : D x y := by
    refine ((o x y).2.2 (ctx.cl _ ctx.hx _ mem ne.symm)).resolve_right ?_
    intro back
    simpa [ne.symm] using dec y mem x ctx.hx back
  have away (u : V) (hu : u ∈ P) : u ∉ insert z X :=
    (mem_sdiff.mp (ctx.cover ▸ hu : u ∈ univ \ insert z X)).2
  have ex : D e x := ((o e x).2.2 ctx.edge).resolve_right fun back =>
    away x (rank.step x e ctx.he back).1 (mem_insert_of_mem ctx.hx)
  obtain ⟨a, h⟩ := card_pos.mp (two.symm ▸ (by decide : 0 < 2) : 0 < (S ∩ P).card)
  obtain ⟨sel, ha⟩ := mem_inter.mp h
  have ae : Walk D (r e - r a) a e := by
    have le : r a ≤ r e := by
      have := ctx.ord.lt a ha
      have := ctx.last
      omega
    rcases le.eq_or_lt with eq | lt
    · rw [eq, Nat.sub_self]
      exact ctx.ord.inj _ ha _ ctx.he eq
    exact walk_up rank ha ctx.he lt
  have reach : ∃ n, Walk D n a y :=
    ⟨_, Two.append ae (show Walk D 2 e y from ⟨x, ex, y, xy, rfl⟩)⟩
  obtain ⟨b, hb, byedge⟩ := last_contact o gen all sel (away a ha) (mem_insert_of_mem mem) reach
  exact ⟨b, by rw [ctx.cover]; exact mem_sdiff.mpr ⟨mem_univ _, hb⟩, byedge⟩

end GPInterval.Rank.Pair.Top
