import StarDefs
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange

/-!
# Shrinking the alphabet by keeping a largest class of block indices

Inside the class, every coordinate has a fixed quotient. A prefix of
residues therefore determines the original prefix, so the tested
conditional supports cannot increase.
-/

namespace Stars
open Finset

/-- Reduce the alphabet to size `n/r` at cost at most `(2*r)^r`. -/
theorem shrink_alphabet {r n : ℕ} (R : Finset (Fin r → Fin n)) (d : ℕ → ℕ)
    (hr : 0 < r) (room : r ≤ n) (obs : Obstructing R d) :
    ∃ S : Finset (Fin r → Fin (n/r)), Obstructing S d ∧ R.card ≤ (2*r)^r * S.card := by
  have pos := Nat.div_pos room hr
  have cover : n ≤ 2*r*(n/r) := calc
    n ≤ r*(n/r + 1) := (Nat.lt_mul_div_succ n hr).le
    _ ≤ r*(2*(n/r)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*r*(n/r) := by rw [← Nat.mul_assoc, Nat.mul_comm r 2]
  let block (x : Fin r → Fin n) (i : Fin r) : Fin (2*r) :=
    ⟨(x i).val / (n/r), (Nat.div_lt_iff_lt_mul pos).mpr ((x i).isLt.trans_le cover)⟩
  let res (a : Fin n) : Fin (n/r) := ⟨a.val % (n/r), Nat.mod_lt _ pos⟩
  let project (x : Fin r → Fin n) (i : Fin r) := res (x i)
  let part (b : Fin r → Fin (2*r)) := R.filter fun x => block x = b
  let B : Finset (Fin r → Fin (2*r)) := univ
  have ne : B.Nonempty := ⟨fun _ => ⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨b,_,best⟩ := exists_max_image B (fun c => (part c).card) ne
  have recover (x) (hx : x ∈ part b) (z) (hz : z ∈ part b) (i : Fin r)
      (eq : project x i = project z i) : x i = z i := by
    have same : block x = block z :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
    have q : (x i).val / (n/r) = (z i).val / (n/r) :=
      congrArg Fin.val (congrFun same i)
    have m : (x i).val % (n/r) = (z i).val % (n/r) := congrArg Fin.val eq
    apply Fin.ext
    exact (Nat.div_add_mod (x i).val (n/r)).symm.trans
      ((congrArg₂ (· + ·) (congrArg ((n/r) * ·) q) m).trans (Nat.div_add_mod _ _))
  refine ⟨(part b).image project, ?_, ?_⟩
  · intro l nd enum
    obtain ⟨i,j,lo,ij,jr,split,y,entry,limit⟩ := obs l nd enum
    refine ⟨i,j,lo,ij,jr,split,y,entry,?_⟩
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    refine le_trans ?_ (limit x (mem_filter.mp hx).1)
    refine le_trans (card_le_card ?_) (card_image_le (f := res))
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨hmem,eq⟩ := mem_fiber.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hmem
    have agree : Agree (l.take i).toFinset x z :=
      fun k hk => recover x hx z hz k (eq k hk)
    have mem : z ∈ fiber R (l.take i).toFinset x :=
      mem_fiber.mpr ⟨(mem_filter.mp hz).1,agree⟩
    exact mem_image.mpr ⟨z y, mem_image.mpr ⟨z,mem,rfl⟩,rfl⟩
  · have inj : Set.InjOn project (↑(part b) : Set (Fin r → Fin n)) := by
      intro x hx z hz eq
      exact funext fun i => recover x hx z hz i (congrFun eq i)
    have sub : R ⊆ B.biUnion part := by
      intro x hx
      exact mem_biUnion.mpr ⟨block x,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
    have size : B.card = (2*r)^r := by
      rw [show B = univ from rfl, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
    rw [card_image_iff.mpr inj, ← size]
    exact (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_card_nsmul B (fun c => (part c).card) _ best))

end Stars

namespace Stars
open Finset

def Trimmed {r : ℕ} {A : Type*} [DecidableEq A]
    (R : Finset (Fin r → A)) (d : ℕ → ℕ) : Prop :=
  ∀ l : List (Fin r), l.Nodup → l.toFinset = univ →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧ ∃ y : Fin r, l[j-1]? = some y ∧
    ∀ x ∈ R, let t := ((fiber R (l.take i).toFinset x).image (fun z => z y)).card
             t ≤ 1 ∨ 2*r.factorial*t ≤ blockProduct d i j

end Stars

/-! # Thinning all conditional support tests at once -/

namespace Stars
open Finset

variable {r : ℕ} {A : Type*} [DecidableEq A]

/-- Partition a bounded support into numbered groups. The second coordinate
of a rectangular embedding distinguishes the values within each group. -/
private theorem support_groups (r D : ℕ) (H : Finset A) :
    ∃ c : A → Fin (4*r.factorial), H.card ≤ D →
      ∀ S ⊆ H, ∀ b, (∀ x ∈ S, c x = b) →
        S.card ≤ 1 ∨ 2*r.factorial*S.card ≤ D := by
  have pos := Nat.factorial_pos r
  let zero : Fin (4*r.factorial) := ⟨0, by omega⟩
  by_cases bound : H.card ≤ D
  · let Q := max 1 (D / (2*r.factorial))
    have fit : H.card ≤ (4*r.factorial)*Q := calc
      _ ≤ D := bound
      _ ≤ 2*r.factorial * (D / (2*r.factorial) + 1) :=
        (Nat.lt_mul_div_succ D (by omega)).le
      _ ≤ 2*r.factorial * (2*Q) := Nat.mul_le_mul_left _ (by unfold Q; omega)
      _ = _ := by rw [show 4 = 2*2 from rfl]; ac_rfl
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card H ≤ Fintype.card (Fin (4*r.factorial) × Fin Q) by simpa using fit)
    let c : A → Fin (4*r.factorial) := fun x => if h : x ∈ H then (e ⟨x,h⟩).1 else zero
    refine ⟨c, fun _ S sub b same => ?_⟩
    let inc : S → H := fun x => ⟨x.val, sub x.property⟩
    have fst (x : S) : (e (inc x)).1 = b := by
      simpa [c, inc, sub x.property] using same x.val x.property
    have inj : Function.Injective (fun x : S => (e (inc x)).2) := by
      intro x y h
      have eq := e.injective (Prod.ext ((fst x).trans (fst y).symm) h)
      exact Subtype.ext (congrArg (fun z : H => z.val) eq)
    have size : S.card ≤ Q := by simpa using Fintype.card_le_of_injective _ inj
    exact (le_max_iff.mp size).imp id fun h =>
      (Nat.mul_le_mul_left _ h).trans (Nat.mul_div_le ..)
  · exact ⟨fun _ => zero, fun h => (bound h).elim⟩

/-- For one permutation, the group assigned to a row depends on the
support of its prefix fiber and the value at the tested coordinate. -/
private theorem trim_label {R : Finset (Fin r → A)} {d : ℕ → ℕ} (obs : Obstructing R d)
    (l : List (Fin r)) (perm : l.Perm (List.finRange r)) :
    ∃ c : (Fin r → A) → Fin (4*r.factorial), ∀ S ⊆ R, ∀ b, (∀ x ∈ S, c x = b) →
      ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧ ∃ y : Fin r, l[j-1]? = some y ∧
      ∀ x ∈ S, let t := ((fiber S (l.take i).toFinset x).image (fun z => z y)).card
               t ≤ 1 ∨ 2*r.factorial*t ≤ blockProduct d i j := by
  have nd := perm.nodup_iff.mpr (List.nodup_finRange r)
  have enum : l.toFinset = univ := eq_univ_of_forall fun x =>
    List.mem_toFinset.mpr (perm.mem_iff.mpr (List.mem_finRange x))
  obtain ⟨i,j,lo,lt,hi,active,y,entry,small⟩ := obs l nd enum
  rw [Fintype.card_fin] at hi
  let T := (l.take i).toFinset
  let f := fun x : Fin r → A => x y
  let support := fun x => (fiber R T x).image f
  choose colour spec using support_groups (A := A) r (blockProduct d i j)
  refine ⟨fun x => colour (support x) (f x), fun S sub b same =>
    ⟨i,j,lo,lt,hi,active,y,entry,fun x hx => ?_⟩⟩
  apply spec (support x) (small x (sub hx)) _ _ b
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    unfold support
    rw [fiber_eq R (mem_fiber.mp hz).2]
    exact same z (mem_fiber.mp hz).1
  · exact image_subset_image (filter_subset_filter _ sub)

/-- A row records a group number for each of the r! coordinate orders.
The largest common class retains all the required support bounds. -/
theorem trim_tests {r : ℕ} {A : Type*} [DecidableEq A]
    (R : Finset (Fin r → A)) (d : ℕ → ℕ) (obs : Obstructing R d) :
    ∃ S ⊆ R, Trimmed S d ∧ R.card ≤ (4*r.factorial)^r.factorial*S.card := by
  classical
  let P := (List.finRange r).permutations.toFinset
  have count : P.card = r.factorial := by
    unfold P
    rw [List.toFinset_card_of_nodup
      (List.nodup_permutations _ (List.nodup_finRange r)),
      List.length_permutations, List.length_finRange]
  choose label spec using fun l : P => trim_label obs l.val
    (List.mem_permutations.mp (List.mem_toFinset.mp l.property))
  let I := P → Fin (4*r.factorial)
  let key : (Fin r → A) → I := fun x l => label l x
  let cell (k : I) := R.filter fun x => key x = k
  have pos := Nat.factorial_pos r
  obtain ⟨k,_,best⟩ := univ.exists_max_image (fun k => (cell k).card)
    ⟨fun _ => ⟨0, by omega⟩, mem_univ _⟩
  refine ⟨cell k, filter_subset _ _, ?_, ?_⟩
  · intro l nd all
    have perm := (List.perm_ext_iff_of_nodup nd (List.nodup_finRange r)).mpr fun x =>
      iff_of_true (List.mem_toFinset.mp (all.symm ▸ mem_univ x)) (List.mem_finRange x)
    let p : P := ⟨l,List.mem_toFinset.mpr (List.mem_permutations.mpr perm)⟩
    exact spec p (cell k) (filter_subset _ _) (k p) fun x hx =>
      congrFun (mem_filter.mp hx).2 p
  · have sum : ∑ j : I, (cell j).card = R.card := by
      simpa [cell] using sum_card_fiberwise_eq_card_filter R univ key
    rw [← sum]
    simpa [I, Fintype.card_fun, count] using
      sum_le_card_nsmul univ (fun j => (cell j).card) _ best

end Stars
