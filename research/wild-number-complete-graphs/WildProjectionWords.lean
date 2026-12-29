import WildProjectionDefs
import Mathlib.Tactic.FinCases
import WildProjectionSides
import WildProjectionPrice

/-! # Incidences of the six labelled points

For each exceptional colour we recover the internal and crossing counts by
pulling the endpoint filters back through the label equivalence. Each of
the other seeds exposes exactly one crossing, even if both exposed labels
coincide.
-/

namespace WildFour.Factorization.ProjRoles
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
    {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C} {a : Fin 3 → V}
    {ix : ↥(projErase M a 0) ≃ Fin 6} {q : ProjPlacement} {s : ProjSigs} {T : ProjProfiles}

omit [DecidableEq V] in
private theorem label_count {A : Finset V} (e : ↥A ≃ Fin 6) (p : V → Prop)
    [DecidablePred p] (r : Fin 6 → Prop) [DecidablePred r]
    (iff : ∀ k, p (projLabel e k) ↔ r k) :
    (A.filter p).card = (univ.filter r).card := by
  rw [card_filter, card_filter, ← sum_attach]
  refine (Equiv.sum_comp e.symm (fun x => if p x.val then (1 : ℕ) else 0)).symm.trans ?_
  apply sum_congr rfl
  intro k _
  change (if p (projLabel e k) then 1 else 0) = _
  simp only [iff]

private theorem contact (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    {i j : Fin 3} {k : Fin 6} (eq : F.mate (E j) (a i) = projLabel ix k) :
    s i j = 0 := by
  have p := (mem_erase.mp (seed.partner i j)).2
  rw [eq] at p
  exact h.unique p (mem_erase.mp (ix.symm k).property).2

private theorem home_spec (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (hr : F.ProjRoles z M E a ix q) (k : Fin 6) :
    F.mate (E (q.home k)) (projLabel ix k) ∈ insert z (M 0) ∧
    (F.mate (E (q.home k)) (projLabel ix k) ∈ projErase M a 0 ↔ k < 4) := by
  let P (i : Fin 6) (v : V) := v ∈ insert z (M 0) ∧ (v ∈ projErase M a 0 ↔ i < 4)
  have pt (i l : Fin 6) (hi : i < 4) : P i (projLabel ix l) :=
    ⟨mem_insert_of_mem (mem_erase.mp (ix.symm l).property).2,
      iff_of_true (ix.symm l).property hi⟩
  change P k (F.mate (E (q.home k)) (projLabel ix k))
  fin_cases k
  · change P 0 (F.mate (E q.left) (projLabel ix 0))
    rw [hr.pair01]
    exact pt 0 1 (by decide)
  · change P 1 (F.mate (E q.left) (projLabel ix 1))
    rw [← hr.pair01, F.invol]
    exact pt 1 0 (by decide)
  · change P 2 (F.mate (E q.right) (projLabel ix 2))
    rw [hr.pair23]
    exact pt 2 3 (by decide)
  · change P 3 (F.mate (E q.right) (projLabel ix 3))
    rw [← hr.pair23, F.invol]
    exact pt 3 2 (by decide)
  · change P 4 (F.mate (E 0) (projLabel ix 4))
    rw [← hr.special, F.invol]
    exact ⟨mem_insert_self _ _, iff_of_false (fun hz => h.root 0 (mem_erase.mp hz).2) (by decide)⟩
  · change P 5 (F.mate (E q.contact) (projLabel ix 5))
    rw [← hr.exposed, F.invol]
    exact ⟨mem_insert_of_mem (seed.mem 0), iff_of_false (notMem_erase _ _) (by decide)⟩

theorem separate (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (hr : F.ProjRoles z M E a ix q) (k : Fin 6) :
    q.home k ≠ q.toB k ∧ q.home k ≠ q.toD k ∧ q.toB k ≠ q.toD k := by
  have excl {j i : Fin 3} (hi : i ≠ 0) (p : F.mate (E j) (projLabel ix k) ∈ M i) :
      q.home k ≠ j := by
    rintro rfl
    rcases mem_insert.mp (home_spec h seed hr k).1 with eq | ha
    · exact h.root i (eq ▸ p)
    · exact hi (h.unique p ha)
  refine ⟨excl (by decide) (hr.crossB k), excl (by decide) (hr.crossD k), ?_⟩
  intro eq
  have b := hr.crossB k
  rw [eq] at b
  exact disjoint_left.mp h.teams.bd b (hr.crossD k)

private theorem spans (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (hr : F.ProjRoles z M E a ix q) (k : Fin 6) (j : Fin 3) :
    q.home k = j ∨ q.toB k = j ∨ q.toD k = j := by
  obtain ⟨u,v,w⟩ := separate h seed hr k
  exact (by decide : ∀ x y z t : Fin 3, x ≠ y → x ≠ z → y ≠ z →
    x = t ∨ y = t ∨ z = t) _ _ _ _ u v w

private theorem internal_count (u v j : Fin 3) :
    (univ.filter (fun k : Fin 6 => k < 4 ∧ (if k < 2 then u else v) = j)).card =
      2 * ((if u = j then 1 else 0) + (if v = j then 1 else 0)) := by
  revert u v j
  decide

private theorem internal (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (hr : F.ProjRoles z M E a ix q) (j : Fin 3) :
    (F.ends (projErase M a 0) (E j)).card =
      2 * ((if q.left = j then 1 else 0) + (if q.right = j then 1 else 0)) := by
  rw [← internal_count]
  apply label_count ix (fun x => F.mate (E j) x ∈ projErase M a 0)
  intro k
  have iff : F.mate (E j) (projLabel ix k) ∈ projErase M a 0 ↔ k < 4 ∧ q.home k = j := by
    rcases spans h seed hr k j with rfl | rfl | rfl
    · simpa only [and_true] using (home_spec h seed hr k).2
    · exact iff_of_false (fun p => disjoint_left.mp h.teams.ab (mem_erase.mp p).2 (hr.crossB k))
        (fun p => (separate h seed hr k).1 p.2)
    · exact iff_of_false (fun p => disjoint_left.mp h.teams.ad (mem_erase.mp p).2 (hr.crossD k))
        (fun p => (separate h seed hr k).2.1 p.2)
  rw [iff]
  by_cases h4 : k < 4 <;> simp [ProjPlacement.home, h4]

private theorem crossing (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (i : Fin 3) (f : Fin 6 → Fin 3) (x : Fin 6)
    (cross : ∀ k, F.mate (E (f k)) (projLabel ix k) ∈ M i)
    (exp : F.mate (E (f x)) (a i) = projLabel ix x)
    (k : Fin 6) (j : Fin 3) :
    F.mate (E j) (projLabel ix k) ∈ projErase M a i ↔ f k = j ∧ k ≠ x := by
  have eq (p : F.mate (E j) (projLabel ix k) ∈ M i) : f k = j := by
    have odd (t : Fin 3) (ht : F.mate (E t) (projLabel ix k) ∈ M i) :
        F.oddMate z (E t) (projLabel ix k) ∈ M i := by
      unfold oddMate
      rwa [ite_eq_right (show F.mate (E t) (projLabel ix k) ≠ z from
        fun e => h.root i (e ▸ ht))]
    exact (h.target 0 _ (mem_erase.mp (ix.symm k).property).2 i).unique
      (odd _ (cross k)) (odd _ p)
  constructor
  · intro p
    have e := eq (mem_erase.mp p).2
    refine ⟨e, ?_⟩
    rintro rfl
    exact (mem_erase.mp p).1 (by rw [← e, ← exp, F.invol])
  · rintro ⟨rfl,ne⟩
    refine mem_erase.mpr ⟨?_,cross k⟩
    intro e
    have t : F.mate (E (f k)) (a i) = projLabel ix k := by rw [← e, F.invol]
    have ce := seed.perms i ((contact h seed t).trans (contact h seed exp).symm)
    apply ne
    apply ix.symm.injective
    apply Subtype.ext
    exact t.symm.trans ((congrArg (fun j => F.mate (E j) (a i)) ce).trans exp)

theorem crossesB (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (hr : F.ProjRoles z M E a ix q) (k : Fin 6) (j : Fin 3) :
    F.mate (E j) (projLabel ix k) ∈ projErase M a 1 ↔ k ∈ q.bSet j := by
  simp only [ProjPlacement.bSet, mem_filter, mem_univ, true_and]
  exact crossing h seed 1 q.toB q.x hr.crossB hr.exposedB k j

theorem crossesD (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (hr : F.ProjRoles z M E a ix q) (k : Fin 6) (j : Fin 3) :
    F.mate (E j) (projLabel ix k) ∈ projErase M a 2 ↔ k ∈ q.dSet j := by
  simp only [ProjPlacement.dSet, mem_filter, mem_univ, true_and]
  exact crossing h seed 2 q.toD q.y hr.crossD hr.exposedD k j

theorem fits (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (m : F.ProjMatches z (projErase M a) E T) (hr : F.ProjRoles z M E a ix q) :
    q.Fits T s := by
  refine ⟨?_, ?_, ?_, contact h seed hr.exposed, contact h seed hr.exposedB,
    contact h seed hr.exposedD, separate h seed hr⟩
  · intro j
    exact Nat.mul_left_cancel (by decide : 0 < 2) ((m j).aa.symm.trans (internal h seed hr j))
  · intro j
    rw [← (m j).ab]
    exact label_count ix (fun x => F.mate (E j) x ∈ projErase M a 1)
      (fun k => q.toB k = j ∧ k ≠ q.x) (by
        simpa only [ProjPlacement.bSet, mem_filter, mem_univ, true_and] using
          (fun k => crossesB h seed hr k j))
  · intro j
    rw [← (m j).ad]
    exact label_count ix (fun x => F.mate (E j) x ∈ projErase M a 2)
      (fun k => q.toD k = j ∧ k ≠ q.y) (by
        simpa only [ProjPlacement.dSet, mem_filter, mem_univ, true_and] using
          (fun k => crossesD h seed hr k j))

end WildFour.Factorization.ProjRoles

/-! # Projected words of the exceptional colours in both row orientations -/

namespace WildFour.Factorization.ProjRoles
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
    {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C} {a : Fin 3 → V}
    {ix : ↥(projErase M a 0) ≃ Fin 6} {q : ProjPlacement} {s : ProjSigs} {T : ProjProfiles}

theorem words (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (m : F.ProjMatches z (projErase M a) E T) (hr : F.ProjRoles z M E a ix q)
    (fit : q.Fits T s) (j : Fin 3) :
    (F.residual z (E j) (projErase M a 0 ∪ projErase M a 1 ∪ projErase M a 2)).val.map
      (projectedSize (projectionMask ix) (projErase M a 1) (projErase M a 2)) =
      (q.words T j : Multiset _) := by
  let A := projErase M a 0
  let B := projErase M a 1
  let D := projErase M a 2
  have ab : Disjoint A B := h.teams.ab.mono (erase_subset _ _) (erase_subset _ _)
  have ad : Disjoint A D := h.teams.ad.mono (erase_subset _ _) (erase_subset _ _)
  have bd : Disjoint B D := h.teams.bd.mono (erase_subset _ _) (erase_subset _ _)
  have hz : z ∉ A ∪ B ∪ D := by simp [A,B,D,projErase,h.root]
  have miss : (T j).a = if j = 0 then 1 else 0 := by
    rw [← (m j).a]
    have equiv : F.mate (E j) z ∈ projErase M a 0 ↔ j = 0 := by
      rw [projErase, mem_erase, h.home_iff]
      exact ⟨And.right, fun e => ⟨seed.ordinary 0 j,e⟩⟩
    simp only [equiv]
  refine F.projected_refine ab ad bd hz (m j) ix (q.front j)
    (q.nodup_front j) (ProjPlacement.length_front fit j miss) ?_
  have ha (k : Fin 6) : projLabel ix k ∈ A := (ix.symm k).property
  have u (k : Fin 6) : projLabel ix k ∈ A ∪ B ∪ D := mem_union_left _ (mem_union_left _ (ha k))
  intro w hw
  rcases (q.mem_front j w).mp hw with
    (((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩) | ⟨k,hk,rfl⟩) | ⟨k,hk,rfl⟩
  · have e := F.projected_pair ab ad hz ix 0 (u 1) hr.pair01
    rw [projectionMask_label, ite_eq_right (disjoint_left.mp ab (ha 1)),
      ite_eq_right (disjoint_left.mp ad (ha 1))] at e
    exact e
  · have e := F.projected_pair ab ad hz ix 2 (u 3) hr.pair23
    rw [projectionMask_label, ite_eq_right (disjoint_left.mp ab (ha 3)),
      ite_eq_right (disjoint_left.mp ad (ha 3))] at e
    exact e
  · exact F.projected_singleton ab ad ix 4 hr.special
  · have x : F.mate (E j) (projLabel ix k) ∈ B := (crossesB h seed hr k j).mpr hk
    have e := F.projected_pair (c := E j) ab ad hz ix k (mem_union_left _ (mem_union_right _ x)) rfl
    rw [projectionMask_outside ix (disjoint_left.mp ab.symm x), add_zero,
      ite_eq_left x, ite_eq_right (disjoint_left.mp bd x)] at e
    exact e
  · have x : F.mate (E j) (projLabel ix k) ∈ D := (crossesD h seed hr k j).mpr hk
    have e := F.projected_pair (c := E j) ab ad hz ix k (mem_union_right _ x) rfl
    rw [projectionMask_outside ix (disjoint_left.mp ad.symm x), add_zero,
      ite_eq_right (disjoint_left.mp bd.symm x), ite_eq_left x] at e
    exact e

theorem words_flip (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (m : F.ProjMatches z (projErase M a) E T) (hr : F.ProjRoles z M E a ix q)
    (fit : q.Fits T s) (j : Fin 3) :
    (F.residual z (E j) (projErase M a 0 ∪ projErase M a 2 ∪ projErase M a 1)).val.map
      (projectedSize (projectionMask ix) (projErase M a 2) (projErase M a 1)) =
      ((q.words T j).map projectionFlip : Multiset _) := by
  have e := congrArg (Multiset.map projectionFlip) (words h seed m hr fit j)
  rw [Multiset.map_map] at e
  rw [union_assoc, union_comm (projErase M a 2), ← union_assoc]
  exact e

end WildFour.Factorization.ProjRoles

/-! # From the exceptional matching roles to the conditional price -/

namespace WildFour.Factorization

variable {V C : Type*} [DecidableEq V] {F : Factorization V C} {z : V}
    {M : Fin 3 → Finset V} {E : Fin 3 → C} {a : Fin 3 → V} {s : ProjSigs}
    {ix : ↥(projErase M a 0) ≃ Fin 6} {q : ProjPlacement} {T : ProjProfiles}

theorem ThreeHomes.exceptional (h : F.ThreeHomes z M E)
    (seed : F.ProjSeed z M E a s) (m : F.ProjMatches z (projErase M a) E T)
    (hr : F.ProjRoles z M E a ix q) (fit : q.Fits T s) (i : ProjMove) (j : Fin 3) :
    F.projFailures z (projErase M a) ix i (E j) ≤ 144 * projExtra T q i j :=
  h.failure_bound seed ix (E j) i (q.words T j) (hr.words h seed m fit j)

end WildFour.Factorization

/-!
# The first home colour missing the seed point

The unconditional price for this regular colour is zero. In particular
no filling can be spoiled when the A positions have been fixed in advance.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] {F : Factorization V C} {z : V} {c : C}

attribute [local irreducible] ThreeProfile.price

private theorem inactive_fixed {A B D : Finset V} {x y w : V}
    (t : ThreeTeams z A B D) (hx : x ∈ A) (hy : y ∈ B) (hw : w ∈ D)
    (clean : F.CleanThree z x y w) (reg : F.RegularThree z A B D c)
    (miss : F.mate c z = x) (p : ThreeSlot ≃ ↥(A.erase x)) :
    (univ.filter fun q : (ThreeSlot ≃ ↥(B.erase y)) × (ThreeSlot ≃ ↥(D.erase w)) =>
      F.SpoiledSeven z (threeRows (p,q)) c).card = 0 := by
  have zx : F.colour z x = c := by rw [← miss, F.mate_colour]
  have xy : F.colour x y ≠ c := by
    rw [← zx, F.symm z x]
    exact fun eq => t.rootB (F.colour_inj (x := x) (y := y) (z := z)
      (fun h => disjoint_left.mp t.ab (h ▸ hx) hy)
      (fun h => t.rootA (h ▸ hx)) eq ▸ hy)
  have xw : F.colour x w ≠ c := by
    rw [← zx, F.symm z x]
    exact fun eq => t.rootD (F.colour_inj (x := x) (y := w) (z := z)
      (fun h => disjoint_left.mp t.ad (h ▸ hx) hw)
      (fun h => t.rootA (h ▸ hx)) eq ▸ hw)
  have yw : F.colour y w ≠ c := fun eq => clean.1 (zx.trans eq.symm)
  have edge : F.edgeWeight x y w c = 0 := by simp [edgeWeight,threeHit,xy,xw,yw]
  have root : 1 ≤ F.rootWeight z x y w c := by
    unfold rootWeight
    rw [show F.threeHit z x c = 1 by simp [threeHit,zx]]
    omega
  obtain ⟨L,valid,cost⟩ := regular_profile t hx hy hw clean reg
  have hz : z ∉ A.erase x ∪ B.erase y ∪ D.erase w := by simp [t.rootA,t.rootB,t.rootD]
  have bound := F.spoiledSeven_card (t.ab.mono (erase_subset _ _) (erase_subset _ _))
    (t.ad.mono (erase_subset _ _) (erase_subset _ _))
    (t.bd.mono (erase_subset _ _) (erase_subset _ _)) hz valid
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro q hq
  have pos := card_pos.mpr (show (univ.filter (fun u : ThreeFill (A.erase x) (B.erase y)
      (D.erase w) => F.SpoiledSeven z (threeRows u) c)).Nonempty from
    ⟨(p,q),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2⟩⟩)
  omega

variable {M : Fin 3 → Finset V} {E : Fin 3 → C} {a : Fin 3 → V} {s : ProjSigs}

theorem ThreeHomes.inactive_zero (h : F.ThreeHomes z M E)
    (seed : F.ProjSeed z M E a s) (ix : ↥(projErase M a 0) ≃ Fin 6) (i : ProjMove)
    (miss : F.mate c z = a 0) :
    F.projFailures z (projErase M a) ix i c = 0 := by
  have away (j) : c ≠ E j := fun eq => seed.ordinary 0 j (eq ▸ miss)
  have reg := h.reg c (away 0) (away 1) (away 2)
  unfold projFailures
  split
  · have clean : F.CleanThree z (a 0) (a 2) (a 1) :=
      ⟨fun eq => seed.clean.1 (eq.trans (F.symm _ _)), seed.clean.2.2, seed.clean.2.1⟩
    exact inactive_fixed h.teams.rotate.rotate.swapped (seed.mem 0) (seed.mem 2) (seed.mem 1)
      clean reg.rotate.rotate.swapped miss ((chargeLayout i.1).trans ix.symm)
  exact inactive_fixed h.teams (seed.mem 0) (seed.mem 1) (seed.mem 2)
    seed.clean reg miss ((chargeLayout i.1).trans ix.symm)

end WildFour.Factorization
