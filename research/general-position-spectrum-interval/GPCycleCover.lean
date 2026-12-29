import GPCycleInterval
import Mathlib.Data.Fintype.Prod

/-! # Score two with arbitrarily large minimum path cover

Double every even position of a cycle of length 2h. Its h odd
positions form a vertex cover. Each path uses at most one more
vertex outside that cover than inside it. The h triples consisting
of a doubled position and the next singleton attain the bound.
-/

namespace GPInterval.Copies
open Finset

variable {V : Type*} {U : Arcs V} {P : Finset (Finset V)}

/-- Partition into nonempty vertex sets, each spanned by a path.
Singletons are allowed and a path need not be induced. -/
def PathCover (U : Arcs V) (P : Finset (Finset V)) : Prop :=
  (∀ S ∈ P, S.Nonempty ∧ HasPath U S) ∧ ∀ v, ∃! S, S ∈ P ∧ v ∈ S

variable [DecidableEq V]

private theorem count_parts (paths : PathCover U P) (B : Finset V) :
    ∑ S ∈ P, (S ∩ B).card = B.card := by
  have all : P.biUnion (fun S => S ∩ B) = B := by
    ext v
    rw [mem_biUnion]
    refine ⟨?_,?_⟩
    · rintro ⟨S,_,hs⟩
      exact (mem_inter.mp hs).2
    intro hv
    obtain ⟨S,hs,vs⟩ := (paths.2 v).exists
    exact ⟨S,hs,mem_inter.mpr ⟨vs,hv⟩⟩
  have distinct : (P : Set (Finset V)).PairwiseDisjoint (fun S => S ∩ B) := by
    intro S hs T ht ne
    apply disjoint_left.mpr
    intro v vs vt
    exact ne ((paths.2 v).unique ⟨hs,(mem_inter.mp vs).1⟩ ⟨ht,(mem_inter.mp vt).1⟩)
  rw [← card_biUnion distinct,all]

/-- Each vertex outside a vertex cover is either first or immediately
follows a member of the cover in the path order. -/
private theorem path_count {B S : Finset V}
    (cover : ∀ u v, U u v → u ∈ B ∨ v ∈ B) (path : HasPath U S) :
    S.card ≤ 2 * (S ∩ B).card + 1 := by
  obtain ⟨r,ord⟩ := path
  let T := (S ∩ B).image (fun u => r u + 1)
  have count : (S \ B).card ≤ (insert 0 T).card := by
    apply card_le_card_of_injOn r
    · intro v hv
      obtain ⟨vs,vb⟩ := mem_sdiff.mp hv
      by_cases zero : r v = 0
      · exact mem_insert.mpr (.inl zero)
      have := ord.lt v vs
      obtain ⟨u,us,prev⟩ := ord.onto (r v-1) (by omega)
      have next : r u + 1 = r v := by omega
      have ub := (cover u v (ord.next u us v vs next)).resolve_right vb
      exact mem_insert_of_mem (mem_image.mpr ⟨u,mem_inter.mpr ⟨us,ub⟩,next⟩)
    exact fun u hu v hv => ord.inj _ (mem_sdiff.mp hu).1 _ (mem_sdiff.mp hv).1
  have := card_insert_le 0 T
  have small : T.card ≤ (S ∩ B).card := card_image_le
  have := card_inter_add_card_sdiff S B
  omega

/-- A partition into paths has at least n - 2|B| parts for any vertex cover B. -/
theorem PathCover.bound [Fintype V] (paths : PathCover U P) (B : Finset V)
    (cover : ∀ u v, U u v → u ∈ B ∨ v ∈ B) :
    Fintype.card V ≤ 2 * B.card + P.card := by
  have count := sum_le_sum (s := P) fun S hS => path_count cover (paths.1 S hS).2
  have total : ∑ S ∈ P, S.card = Fintype.card V := by simpa using count_parts paths univ
  rwa [total, sum_add_distrib, ← mul_sum, count_parts paths B, sum_const, nsmul_eq_mul, Nat.cast_id,
    mul_one] at count

/-- The vertices (i,0) and (i,2) occupy position 2i and the vertex
(i,1) occupies position 2i+1. -/
def alternating (h : ℕ) (hh : 3 ≤ h) : Cycle (Fin h × Fin 3) (2*h) where
  hm := by omega
  pos v := 2 * v.1.val + v.2.val % 2
  lt v := by have := v.1.isLt; omega
  rep i := (⟨(i/2)%h,Nat.mod_lt _ (by omega)⟩,⟨i%2,by omega⟩)
  at_rep i hi := by
    dsimp only
    rw [Nat.mod_eq_of_lt (show i/2 < h by omega)]
    omega
  sparse := by
    intro i hi j hj ij
    have single (a : ℕ) (ha : a < 2*h) (odd : a%2 = 1) (v : Fin h × Fin 3)
        (eq : 2 * v.1.val + v.2.val % 2 = a) :
        v = (⟨(a/2)%h,Nat.mod_lt _ (by omega)⟩,⟨a%2,by omega⟩) := by
      have := v.2.isLt
      apply Prod.ext
      · apply Fin.ext
        dsimp only
        rw [Nat.mod_eq_of_lt (show a/2 < h by omega)]
        omega
      apply Fin.ext
      dsimp only
      omega
    unfold Next at ij
    rcases (show i%2 = 1 ∨ j%2 = 1 by omega) with oi | oj
    · exact .inl (single i hi oi)
    exact .inr (single j hj oj)

private theorem alt_score (h : ℕ) (hh : 3 ≤ h) : score (alternating h hh).cyclic = 2 := by
  let C := alternating h hh
  refine le_antisymm ((C.cyclic_le 2).mpr ⟨le_rfl,?_⟩) (C.two_le _)
  intro i _
  refine le_trans ?_ (card_range 2).le
  apply card_le_card_of_injOn (fun v : Fin h × Fin 3 => v.2.val / 2)
  · intro v _
    have := v.2.isLt
    exact mem_range.mpr (by dsimp only; omega)
  intro u hu v hv eq
  have left := C.mem_fiber.mp hu
  have right := C.mem_fiber.mp hv
  have := u.2.isLt
  have := v.2.isLt
  dsimp only [C,alternating] at left right eq
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem alt_lower (h : ℕ) (hh : 3 ≤ h) {P : Finset (Finset (Fin h × Fin 3))}
    (paths : PathCover (alternating h hh).graph P) : h ≤ P.card := by
  let B := univ.image (fun i : Fin h => (i,(1 : Fin 3)))
  have cover : ∀ u v, (alternating h hh).graph u v → u ∈ B ∨ v ∈ B := by
    intro u v edge
    have mem (w : Fin h × Fin 3) (one : w.2.val = 1) : w ∈ B :=
      mem_image.mpr ⟨w.1,mem_univ _,Prod.ext rfl (Fin.ext one.symm)⟩
    have := u.2.isLt
    have := v.2.isLt
    simp only [Cycle.graph, alternating, Next] at edge
    exact Or.imp (mem u) (mem v) (by omega)
  have size : B.card ≤ h := card_image_le.trans (by simp)
  have bound := paths.bound B cover
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at bound
  omega

/-- The h sets with fixed first coordinate are three-vertex paths. -/
private theorem alt_upper (h : ℕ) (hh : 3 ≤ h) :
    ∃ P, PathCover (alternating h hh).graph P ∧ P.card = h := by
  let block (i : Fin h) := univ.image (fun j : Fin 3 => (i,j))
  have mem (v : Fin h × Fin 3) (i : Fin h) : v ∈ block i ↔ v.1 = i := by
    rcases v with ⟨x,y⟩
    simp [block,eq_comm]
  have path (i : Fin h) : HasPath (alternating h hh).graph (block i) := by
    have size : (block i).card = 3 := by
      unfold block
      rw [card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq),card_univ,
        Fintype.card_fin]
    refine ⟨fun v => v.2.val,?_,?_,?_,?_⟩
    · intro v _
      rw [size]
      exact v.2.isLt
    · intro j hj
      rw [size] at hj
      exact ⟨(i,⟨j,hj⟩),(mem _ _).mpr rfl,rfl⟩
    · intro u hu v hv eq
      exact Prod.ext (((mem _ _).mp hu).trans ((mem _ _).mp hv).symm) (Fin.ext eq)
    intro u hu v hv next
    have := u.2.isLt
    have := v.2.isLt
    simp only [Cycle.graph, alternating, Next, (mem _ _).mp hu, (mem _ _).mp hv]
    omega
  let P := univ.image block
  have paths : PathCover (alternating h hh).graph P := by
    constructor
    · intro S hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact ⟨⟨(i,0),(mem _ _).mpr rfl⟩,path i⟩
    intro v
    refine ⟨block v.1,⟨mem_image_of_mem _ (mem_univ _),(mem _ _).mpr rfl⟩,?_⟩
    rintro T ⟨ht,vt⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact congrArg block ((mem _ _).mp vt).symm
  exact ⟨P,paths,le_antisymm (card_image_le.trans (by simp)) (alt_lower h hh paths)⟩

/-- A graph with score two and minimum vertex-disjoint path cover h
exists on 3h vertices for every h ≥ 3. -/
theorem alternating_cover (h : ℕ) (hh : 3 ≤ h) :
    ∃ C : Cycle (Fin h × Fin 3) (2*h), Fintype.card (Fin h × Fin 3) = 3*h ∧
      score C.cyclic = 2 ∧ (∀ P, PathCover C.graph P → h ≤ P.card) ∧
      ∃ P, PathCover C.graph P ∧ P.card = h :=
  ⟨alternating h hh,by simp [Nat.mul_comm],alt_score h hh,
    fun _ => alt_lower h hh,alt_upper h hh⟩

/-- For the explicit alternating family every score from two to the full
order is attained, although any disjoint path cover needs at least h paths. -/
theorem alternating_spectrum (h : ℕ) (hh : 3 ≤ h) :
    (∀ k, (alternating h hh).HasScore k ↔ 2 ≤ k ∧ k ≤ 3*h) ∧
    (∀ P, PathCover (alternating h hh).graph P → h ≤ P.card) ∧
    ∃ P, PathCover (alternating h hh).graph P ∧ P.card = h := by
  let C := alternating h hh
  have up : Fintype.card (Fin h × Fin 3) - (2*h) % 2 = 3*h := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  refine ⟨fun k => ?_, fun _ => alt_lower h hh, alt_upper h hh⟩
  rw [← up]
  refine ⟨fun ⟨D, o, e⟩ => ⟨e ▸ C.two_le D, e ▸ C.ceiling o⟩, fun ⟨lo, hi⟩ => ?_⟩
  exact C.raise _ C.cyclic_orients k ((alt_score h hh).trans_le lo) hi

end GPInterval.Copies
