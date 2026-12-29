import WildThreeRuns
import WildThreeBad

/-!
# Three teams of seven with at most two exceptional colours

This extends Krystian Boruszewski's all-regular three-team argument at
orders 21 and 22. We use a completed factorization and delete the root z
in the odd case. See three-teams.md for the proof and source references.
-/

/-!
## Counting surviving partitions with a different bound for each seed

For a fixed seed the sum of the profile prices bounds the number of
labelled fillings lost to one or more colours. Pass to unordered triples
and reinsert the seed. Distinct seeds give disjoint families because a
partition built this way contains just one transversal of the teams.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype C] {z a b d : V} {A B D : Finset V}
variable {F : Factorization V C} {n : ℕ}

/-- Counts of labelled fillings for the six rows, and their
unlabelled images, after removing every spoiled filling. -/
private theorem ThreePaid.surviving_rows (price : F.ThreePaid z A B D n)
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (sa : A.card = 6) (sb : B.card = 6) (sd : D.card = 6) :
    ∃ L : Finset (ThreeFill A B D), 512 * n ≤ L.card ∧
      n ≤ (L.image threeRows).card ∧ ∀ w ∈ L, ∀ c, ¬ F.SpoiledSeven z (threeRows w) c := by
  obtain ⟨cost,limit,matchings⟩ := price
  let lost (c : C) := univ.filter (fun w : ThreeFill A B D => F.SpoiledSeven z (threeRows w) c)
  have bound : (univ.biUnion lost).card + 512 * n ≤ 373248000 :=
    (Nat.add_le_add_right (card_biUnion_le.trans (sum_le_sum
      (fun c _ => F.spoiledSeven_card ab ad bd hz (matchings c)))) _).trans limit
  let L := univ \ univ.biUnion lost
  have size : 512 * n ≤ L.card := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,threeFill_card sa sb sd]
    omega
  have labels := threeRows_bound ab ad bd L
  refine ⟨L,size,by omega,?_⟩
  intro w hw c bad
  exact (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,bad⟩⟩)

/-- A price bound leaving at least 512n labelled fillings provides
at least n surviving partitions with the specified sole transversal. -/
theorem ThreePaid.seed_wins (price : F.ThreePaid z (A.erase a) (B.erase b) (D.erase d) n)
    (h : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D) :
    ∃ W : Finset (Finset (Finset V)), n ≤ W.card ∧
      ∀ P ∈ W, F.SurvivingSeven z P ∧ ThreeSeedAt A B D a b d P := by
  have hz : z ∉ A.erase a ∪ B.erase b ∪ D.erase d := by
    have sub : A.erase a ∪ B.erase b ∪ D.erase d ⊆ A ∪ B ∪ D :=
      union_subset_union (union_subset_union (erase_subset _ _) (erase_subset _ _))
        (erase_subset _ _)
    exact fun hz => (h.cover z).mpr (sub hz) rfl
  obtain ⟨L,_,size,good⟩ := price.surviving_rows
    (h.ab.mono (erase_subset _ _) (erase_subset _ _))
    (h.ad.mono (erase_subset _ _) (erase_subset _ _))
    (h.bd.mono (erase_subset _ _) (erase_subset _ _)) hz
    (by rw [card_erase_of_mem ha,h.sizeA])
    (by rw [card_erase_of_mem hb,h.sizeB])
    (by rw [card_erase_of_mem hd,h.sizeD])
  let T : Finset V := {a,b,d}
  have each (U) (hu : U ∈ L.image threeRows) :
      T ∉ U ∧ F.SurvivingSeven z (insert T U) ∧ ThreeSeedAt A B D a b d (insert T U) := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨part,out,seed⟩ := three_layout h ha hb hd w
    refine ⟨out,⟨part,T,mem_insert_self _ _,?_⟩,seed⟩
    rw [erase_insert (show T ∉ threeRows w from out)]
    exact good w hw
  refine ⟨(L.image threeRows).image (insert T),?_,?_⟩
  · refine size.trans_eq (card_image_iff.mpr ?_).symm
    intro U hu U' hu' eq
    have eq' := congrArg (fun Q : Finset (Finset V) => Q.erase T) eq
    simpa only [erase_insert (each _ hu).1,erase_insert (each _ hu').1] using eq'
  intro P hp
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hp
  exact (each U hu).2

/-- Add the guarantees for the individual seeds. The cyclic order
of the teams and the lower bound may both depend on the seed. -/
theorem ThreeRun.many (run : F.ThreeRun z A B D n) (t : ThreeTeams z A B D) :
    F.ManySeven z n := by
  obtain ⟨S,cost,size,seeds⟩ := run
  have give (p : V × V × V) (hp : p ∈ S) :
      ∃ W : Finset (Finset (Finset V)), cost p ≤ W.card ∧
        ∀ P ∈ W, F.SurvivingSeven z P ∧ ThreeSeedAt A B D p.1 p.2.1 p.2.2 P := by
    obtain ⟨ha,hb,hd,price | price⟩ := seeds p hp
    · exact price.seed_wins t ha hb hd
    obtain ⟨W,num,ok⟩ := price.seed_wins t.swapped hb ha hd
    exact ⟨W,num,fun P hP => ⟨(ok P hP).1,(ok P hP).2.swap⟩⟩
  choose! W hw using give
  have dis : (S : Set (V × V × V)).PairwiseDisjoint W := by
    intro p hp q hq ne
    refine disjoint_left.mpr ?_
    intro P lp lq
    obtain ⟨ha,hb,hd,_⟩ := seeds p hp
    have left := ((hw p hp).2 P lp).2 _ ha _ hb _ hd
    have right := ((hw q hq).2 P lq).2 _ ha _ hb _ hd
    exact ne (right.mp (left.mpr rfl))
  refine ⟨S.biUnion W,?_,?_⟩
  · rw [card_biUnion dis]
    exact size.trans (sum_le_sum (fun p hp => (hw p hp).1))
  intro P hp
  obtain ⟨p,sp,lp⟩ := mem_biUnion.mp hp
  exact ((hw p sp).2 P lp).1

end WildFour.Factorization

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
variable {z : V} {A B D : Finset V} {e f : C}

theorem TwoHomes.run (h : F.TwoHomes z A B D e f) :
    F.ThreeRun z A B D 228096 := by
  let m := (F.ends A e).card / 2
  have hm : (F.ends A e).card = 2*m := F.ends_double A e
  have lm := (h.sizes hm).1
  by_cases full : (F.ends A e).card = 6
  · exact all_regular_run h.teams (h.all_regular_of_full full)
  by_cases one : (F.ends A e).card = 2
  · exact h.middle one
  exact h.directions hm (by omega)

/-- At least 228,096 distinct partitions of the nonroot points into triples. -/
theorem ThreeTeams.many (t : ThreeTeams z A B D)
    (hm : (univ.filter (fun c => ¬F.RegularThree z A B D c)).card ≤ 2) :
    F.ManySeven z 228096 := by
  rcases t.split_regular hm with reg|⟨X,Y,Z,e,f,h⟩
  · exact (all_regular_run t reg).many t
  · exact h.run.many h.teams

/-- Fourteen wild edges suffice both before and after restoring the root. -/
theorem ThreeTeams.fourteen [Fintype V] (t : ThreeTeams z A B D)
    (hm : (univ.filter (fun c => ¬F.RegularThree z A B D c)).card ≤ 2) :
    F.Winning14 z ∧ F.FullWinning14 := by
  have odd := (t.many hm).winning (by decide)
  exact ⟨odd, odd.restore⟩

end WildFour.Factorization
