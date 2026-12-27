import WildRootCentrePair
import WildRootCentreFaces
import WildRootOmissions

/-!
# Charges from the four leaves of a rooted group

Each leaf maps to the mate of the root in the colour of its edge to
the centre. This is another leaf. Distinct leaves give distinct mates,
and swapping two leaves would repeat a rooted triple at the centre.
Hence the permutation is a four-cycle.

Index each leaf triple by the leaf it omits. A missing triple forces
the four-set obtained by deleting the next leaf to have no ordinary
double. If the support is nonempty and proper, one such four-set
has all four rooted faces.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V]

private theorem cycle_bound {A : Finset V} (size : A.card = 4)
    (f : V → V) (maps : ∀ y ∈ A, f y ∈ A) (inj : Set.InjOn f ↑A)
    (ne : ∀ y ∈ A, f y ≠ y) (long : ∀ y ∈ A, f (f y) ≠ y)
    (seen free : V → Prop) [DecidablePred seen] [DecidablePred free]
    (step : ∀ y ∈ A, ¬ seen y → free (f y)) :
    4 ≤ (A.filter seen).card + (A.filter fun y => ¬ seen y ∧ free y).card +
      (A.filter fun y => seen y ∧ free y).card ∧
    (0 < (A.filter seen).card → (A.filter seen).card < 4 →
      1 ≤ (A.filter fun y => seen y ∧ free y).card) := by
  have split := card_filter_add_card_filter_not (s := A) seen
  constructor
  · have le : (A.filter fun y => ¬ seen y).card ≤ (A.filter free).card := by
      refine card_le_card_of_injOn f ?_ (fun _ ha _ hb eq =>
        inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 eq)
      intro a ha
      obtain ⟨h, no⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨maps _ h, step _ h no⟩
    have eq := card_filter_add_card_filter_not (s := A.filter free) seen
    simp only [filter_filter, and_comm] at eq ⊢
    omega
  intro pos small
  by_contra none
  have stable (y : V) (hy : y ∈ A) (miss : ¬ seen y) : ¬ seen (f y) := by
    intro yes
    exact none (card_pos.mpr ⟨f y, mem_filter.mpr ⟨maps _ hy, yes, step _ hy miss⟩⟩)
  -- At least three successive leaves would index missing triples.
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (A.filter fun y => ¬ seen y).card by omega)
  obtain ⟨aa, miss⟩ := mem_filter.mp ha
  have fa := maps _ aa
  have one := stable _ aa miss
  have two := stable _ fa one
  have sub : ({a, f a, f (f a)} : Finset V) ⊆ A.filter fun y => ¬ seen y := by
    simp [insert_subset_iff, aa, fa, maps _ fa, miss, one, two]
  have three := card_le_card sub
  have sz : ({a, f a, f (f a)} : Finset V).card = 3 := by
    simp [(ne _ aa).symm, (ne _ fa).symm, (long _ aa).symm]
  -- The sole supported leaf and its predecessor must then coincide.
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (A.filter seen).card = 1 by omega)
  have yes := mem_filter.mp (show b ∈ A.filter seen by rw [hb]; simp)
  have all : A.image f = A := eq_of_subset_of_card_le (image_subset_iff.mpr maps)
    (card_image_of_injOn inj).symm.le
  obtain ⟨c, hc, cb⟩ := mem_image.mp (show b ∈ A.image f by rw [all]; exact yes.1)
  have prev : c ∈ A.filter seen :=
    mem_filter.mpr ⟨hc, by_contra fun h => stable _ hc h (cb.symm ▸ yes.2)⟩
  rw [hb, mem_singleton] at prev
  exact ne _ hc (cb.trans prev.symm)

variable [Fintype C] (F : Factorization V C) (z : V)

/-- Clear four-sets with k rooted faces, obtained by removing one leaf. -/
def cycleClear (G : Finset V) (x : V) (k : ℕ) : ℕ :=
  ((G.erase x).filter fun y =>
    (faces F z (G.erase y)).card = k ∧ (F.doubles (G.erase y)).card = 0).card

private theorem cycle_double {S : Finset V} {c : C} (size : S.card = 4)
    (closed : ∀ u ∈ S, F.mate c u ∈ S) : c ∈ F.doubles S := by
  exact mem_filter.mpr ⟨mem_univ _, by rw [ends, filter_eq_self.mpr closed, size]⟩

private def leafName (x y : V) : V := F.mate (F.colour x y) z

private theorem name_double {x y : V} (zx : z ≠ x) (zy : z ≠ y) (xy : x ≠ y) :
    leafName F z x y ≠ z ∧ leafName F z x y ≠ x ∧ leafName F z x y ≠ y ∧
    F.colour x y ∈ F.doubles {z,x,y,leafName F z x y} := by
  let c := F.colour x y
  have mx : F.mate c x = y := (F.edge c x y xy).mp rfl
  have my : F.mate c y = x := (F.edge c y x xy.symm).mp (F.symm y x)
  have nz : F.mate c z ≠ z := F.ne c z
  have nx : F.mate c z ≠ x := fun e => zy (F.mate_inj c (e.trans my.symm))
  have ny : F.mate c z ≠ y := fun e => zx (F.mate_inj c (e.trans mx.symm))
  refine ⟨nz, nx, ny, cycle_double F ?_ ?_⟩
  · change ({z,x,y,F.mate c z} : Finset V).card = 4
    simp [zx, zy, xy, nz.symm, nx.symm, ny.symm]
  intro u hu
  change F.mate c u ∈ ({z,x,y,F.mate c z} : Finset V)
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp [mx, my, leafName, c, F.invol]

/-- A double after deleting the name of y pairs x with y. Replacing
that matched edge by the edge at z gives a supported leaf triple. -/
private theorem cycle_step {G : Finset V} {x : V} (size : G.card = 5)
    (out : z ∉ G) (hx : x ∈ G)
    (maps : ∀ y ∈ G.erase x, leafName F z x y ∈ G.erase x)
    (inj : Set.InjOn (leafName F z x) ↑(G.erase x))
    (ne : ∀ y ∈ G.erase x, leafName F z x y ≠ y) (y : V) (hy : y ∈ G.erase x)
    (miss : ¬ 0 < wt F z ((G.erase x).erase y)) :
    (F.doubles (G.erase (leafName F z x y))).card = 0 := by
  let a := leafName F z x y
  have ha : a ∈ G.erase x := maps _ hy
  have ay : a ≠ y := ne y hy
  let Q := G.erase a
  have four : Q.card = 4 := by
    unfold Q
    rw [card_erase_of_mem (mem_erase.mp ha).2, size]
  by_contra neq
  obtain ⟨c, hc⟩ := card_pos.mp (Nat.pos_of_ne_zero neq)
  have closed : ∀ u ∈ Q, F.mate c u ∈ Q := by
    exact card_filter_eq_iff.mp ((mem_filter.mp hc).2.trans four.symm)
  have mx := closed x (mem_erase.mpr ⟨(mem_erase.mp ha).1.symm, hx⟩)
  have leaf : F.mate c x ∈ G.erase x :=
    mem_erase.mpr ⟨F.ne c x, (mem_erase.mp mx).2⟩
  have mz : F.mate c z = a := by
    have inside := (mem_erase.mp (maps _ leaf)).2
    rw [leafName, F.mate_colour] at inside
    by_contra ne
    have back := closed _ (mem_erase.mpr ⟨ne, inside⟩)
    rw [F.invol] at back
    exact out (mem_erase.mp back).2
  have pair : F.mate c x = y := by
    apply inj leaf hy
    rwa [leafName, F.mate_colour]
  apply miss
  refine card_pos.mpr ⟨c, cycle_double F ?_ ?_⟩
  · have outside : z ∉ (G.erase x).erase y :=
      fun h => out (mem_erase.mp (mem_erase.mp h).2).2
    rw [card_insert_of_notMem outside, card_erase_of_mem hy, card_erase_of_mem hx, size]
  intro u hu
  rcases mem_insert.mp hu with rfl | h
  · rw [mz]
    exact mem_insert_of_mem (mem_erase.mpr ⟨ay, ha⟩)
  obtain ⟨uy, inG⟩ := mem_erase.mp h
  obtain ⟨ux, ug⟩ := mem_erase.mp inG
  by_cases ua : u = a
  · rw [ua, ← mz, F.invol]
    exact mem_insert_self ..
  have inside := (mem_erase.mp (closed _ (mem_erase.mpr ⟨ua, ug⟩))).2
  have ny : F.mate c u ≠ y := fun e => ux (F.mate_inj c (e.trans pair.symm))
  have nx : F.mate c u ≠ x := fun e => uy (F.mate_inj c (by rw [e, ← pair, F.invol]))
  exact mem_insert_of_mem (mem_erase.mpr ⟨ny, mem_erase.mpr ⟨nx, inside⟩⟩)

variable [Fintype V]

/-- Every missing leaf face yields a distinct clear set. If leaf
faces are present but incomplete, at least one such set has four faces. -/
theorem cycle_count {G : Finset V} {x : V} (hG : G ∈ (pool z).powersetCard 5)
    (hx : x ∈ centres F z G) :
    4 ≤ (faces F z (G.erase x)).card + cycleClear F z G x 3 + cycleClear F z G x 4 ∧
    (0 < (faces F z (G.erase x)).card → (faces F z (G.erase x)).card < 4 →
      1 ≤ cycleClear F z G x 4) := by
  classical
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hG
  have out : z ∉ G := fun h => notMem_erase _ _ (sub h)
  have xg := (mem_filter.mp hx).1
  have four : (G.erase x).card = 4 := by rw [card_erase_of_mem xg, size]
  let f := leafName F z x
  have info (y : V) (hy : y ∈ G.erase x) :=
    name_double F z (fun e => out (e.symm ▸ xg))
      (fun e => out (e.symm ▸ (mem_erase.mp hy).2)) (mem_erase.mp hy).1.symm
  have maps (y : V) (hy : y ∈ G.erase x) : f y ∈ G.erase x := by
    obtain ⟨nz, nx, ny, yes⟩ := info _ hy
    have h : f y ∈ nb F z x y := mem_filter.mpr
      ⟨mem_erase.mpr ⟨nx, mem_erase.mpr ⟨nz, mem_univ _⟩⟩, ny, card_pos.mpr ⟨_, yes⟩⟩
    rw [centre_nb F z hG hx hy] at h
    exact mem_erase.mpr ⟨nx, (mem_sdiff.mp h).1⟩
  have inj : Set.InjOn f ↑(G.erase x) := fun _ ha _ hb e =>
    F.colour_inj (mem_erase.mp ha).1.symm (mem_erase.mp hb).1.symm (F.colour_mate_inj z e)
  have ne (y : V) (hy : y ∈ G.erase x) : f y ≠ y := (info _ hy).2.2.1
  have long (y : V) (hy : y ∈ G.erase x) : f (f y) ≠ y := by
    intro swap
    obtain ⟨nx, fg⟩ := mem_erase.mp (maps _ hy)
    have fit : f y ∈ G \ {x,y} := mem_sdiff.mpr ⟨fg, by simp [nx, ne _ hy]⟩
    obtain ⟨c, eq⟩ := card_eq_one.mp (centre_wt_one F z hG hx hy fit)
    have first : F.colour x y ∈ F.doubles {z,x,y,f y} := (info _ hy).2.2.2
    have second : F.colour x (f y) ∈ F.doubles {z,x,f y,f (f y)} :=
      (info _ (maps _ hy)).2.2.2
    rw [swap, pair_comm (f y) y] at second
    rw [eq, mem_singleton] at first second
    exact ne _ hy (F.colour_inj nx.symm (mem_erase.mp hy).1.symm (second.trans first.symm))
  let seen (y : V) := 0 < wt F z ((G.erase x).erase y)
  let free (y : V) := (F.doubles (G.erase y)).card = 0
  have result := cycle_bound four f maps inj ne long seen free
    (cycle_step F z size out xg maps inj ne)
  have three : ((G.erase x).filter fun y => ¬ seen y ∧ free y).card = cycleClear F z G x 3 := by
    refine congrArg card (filter_congr ?_)
    intro y hy
    dsimp only [seen, free]
    rw [centre_faces F z hG hx hy]
    by_cases h : 0 < wt F z ((G.erase x).erase y) <;> simp [h]
  have full : ((G.erase x).filter fun y => seen y ∧ free y).card = cycleClear F z G x 4 := by
    refine congrArg card (filter_congr ?_)
    intro y hy
    dsimp only [seen, free]
    rw [centre_faces F z hG hx hy]
    by_cases h : 0 < wt F z ((G.erase x).erase y) <;> simp [h]
  rw [three, full, omitted_card F z four] at result
  exact result

end WildFour.Factorization.Rooted
