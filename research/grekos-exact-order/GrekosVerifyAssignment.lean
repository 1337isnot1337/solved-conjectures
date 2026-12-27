import GrekosBinary
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Assigning reconstructed words to repeated headers

Occurrences are indexed by Fin k. Each has a prescribed header,
which can coincide with other headers. Word checks at a fixed address
and sets of possible digit sums are independent of the assignment
within each header class.
-/

namespace GrekosVerify

variable {α β : Type*} {k : ℕ}

/-- Forget the order of the occurrences and keep their multiplicities. -/
def bag (x : Fin k → α) : Multiset α := List.ofFn x

private theorem bag_succ (x : Fin (k+1) → α) :
    bag x = x 0 ::ₘ bag (fun i : Fin k => x i.succ) := by
  simp [bag, List.ofFn_succ]

private theorem bag_map (f : α → β) (x : Fin k → α) :
    (bag x).map f = bag (f ∘ x) := by
  simp [bag, List.map_ofFn]

/-- A multiset with the required header multiplicities can always be
assigned to the prescribed indexed occurrences. -/
theorem assign {f : α → β} {U : Multiset α} {h : Fin k → β}
    (matchHeaders : U.map f = bag h) :
    ∃ x : Fin k → α, bag x = U ∧ f ∘ x = h := by
  induction k generalizing U with
  | zero =>
    have u0 : U = 0 := by simpa [bag] using matchHeaders
    refine ⟨Fin.elim0, by simp [u0, bag], ?_⟩
    exact funext fun i => i.elim0
  | succ k ih =>
    rw [bag_succ] at matchHeaders
    have hm : h 0 ∈ U.map f := by rw [matchHeaders]; simp
    obtain ⟨a, ha, eq⟩ := Multiset.mem_map.mp hm
    obtain ⟨V, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.map_cons, eq, Multiset.cons_inj_right] at matchHeaders
    obtain ⟨y, hy, tail⟩ := ih matchHeaders
    refine ⟨Fin.cons a y, ?_, ?_⟩
    · rw [bag_succ]
      simp [hy]
    · funext i
      cases i using Fin.cases with
      | zero => simpa using eq
      | succ j => simpa using congrFun tail j

private theorem permutation {x y : Fin k → α} (same : bag x = bag y) :
    ∃ σ : Equiv.Perm (Fin k), x ∘ σ = y := by
  have map : (bag (id : Fin k → Fin k)).map x = bag y := by
    rw [bag_map, Function.comp_id, same]
  obtain ⟨t, ht, val⟩ := assign map
  have onto : Function.Surjective t := by
    intro i
    have mem : i ∈ bag t := by rw [ht]; simp [bag, List.mem_ofFn]
    simpa [bag, List.mem_ofFn] using mem
  exact ⟨Equiv.ofBijective t ⟨Finite.injective_iff_surjective.mpr onto, onto⟩, val⟩

theorem bag_perm (x : Fin k → α) (σ : Equiv.Perm (Fin k)) :
    bag (x ∘ σ) = bag x :=
  Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm x)

/-- Any two assignments with the same multiset and prescribed headers
differ by one header-preserving permutation, even with repeated words. -/
theorem reassign {x y : Fin k → α} {f : α → β} {h : Fin k → β}
    (same : bag x = bag y) (left : f ∘ x = h) (right : f ∘ y = h) :
    ∃ σ : Equiv.Perm (Fin k), h ∘ σ = h ∧ x ∘ σ = y := by
  obtain ⟨σ, rfl⟩ := permutation same
  exact ⟨σ, by rw [← left]; exact right.trans left.symm, rfl⟩

/-- Test every word using its own header. -/
theorem check_perm (check : β → α → Prop) (h : Fin k → β) (x : Fin k → α)
    (σ : Equiv.Perm (Fin k)) (preserve : h ∘ σ = h) :
    (∀ i, check (h i) ((x ∘ σ) i)) ↔ ∀ i, check (h i) (x i) := by
  have eq (i) : h (σ i) = h i := congrFun preserve i
  constructor
  · intro ok i
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [eq]
    exact ok j
  · intro ok i
    simpa only [eq, Function.comp_apply] using ok (σ i)

variable {G : Type*} [AddCommMonoid G]

/-- The possible sums when each occurrence chooses independently from
the digit set determined by its header and whole word. -/
def totals (allowed : β → α → Set G) (h : Fin k → β) (x : Fin k → α) : Set G :=
  {s | ∃ z : Fin k → G, (∀ i, z i ∈ allowed (h i) (x i)) ∧ ∑ i, z i = s}

private theorem totals_sub (allowed : β → α → Set G) (h : Fin k → β)
    (x : Fin k → α) (σ : Equiv.Perm (Fin k)) (preserve : h ∘ σ = h) :
    totals allowed h x ⊆ totals allowed h (x ∘ σ) := by
  rintro s ⟨z, hz, rfl⟩
  refine ⟨z ∘ σ, ?_, Equiv.sum_comp σ z⟩
  intro i
  have eq : h (σ i) = h i := congrFun preserve i
  simpa only [eq, Function.comp_apply] using hz (σ i)

/-- The same assignment may be kept over every digit of an interval
because all its sets of available sums are unchanged. -/
theorem totals_perm (allowed : β → α → Set G) (h : Fin k → β) (x : Fin k → α)
    (σ : Equiv.Perm (Fin k)) (preserve : h ∘ σ = h) :
    totals allowed h (x ∘ σ) = totals allowed h x := by
  refine Set.Subset.antisymm ?_ (totals_sub allowed h x σ preserve)
  have inv : h ∘ σ.symm = h := by
    funext i
    have eq : h (σ (σ.symm i)) = h (σ.symm i) := congrFun preserve _
    simpa using eq.symm
  have eq : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
  simpa only [eq] using totals_sub allowed h (x ∘ σ) σ.symm inv

/-- A probe may miss pins, so the allowed sets can grow. One probe
must recover all the exact sets simultaneously. The predicate on the
sum vector can impose arbitrary joint constraints, such as a carry path
with prescribed endpoints and fixed unversioned terms. -/
theorem interval_probes {D Q : Type*} (target : (D → G) → Prop)
    (allowed : D → β → α → Set G) (h : Fin k → β) (x : Fin k → α)
    (query : Q → D → Fin k → Set G)
    (enlarge : ∀ q d i, allowed d (h i) (x i) ⊆ query q d i)
    (sharp : ∃ q, ∀ d i, query q d i = allowed d (h i) (x i)) :
    (∃ z : D → G, target z ∧ ∀ d, z d ∈ totals (allowed d) h x) ↔
      ∀ q, ∃ z : D → G, target z ∧ ∀ d,
        ∃ u : Fin k → G, (∀ i, u i ∈ query q d i) ∧ ∑ i, u i = z d := by
  constructor
  · rintro ⟨z, good, ok⟩ q
    refine ⟨z, good, ?_⟩
    intro d
    obtain ⟨u, hu, eq⟩ := ok d
    exact ⟨u, fun i => enlarge q d i (hu i), eq⟩
  · intro all
    obtain ⟨q, exactSets⟩ := sharp
    obtain ⟨z, good, ok⟩ := all q
    refine ⟨z, good, ?_⟩
    intro d
    obtain ⟨u, hu, eq⟩ := ok d
    exact ⟨u, fun i => (exactSets d i) ▸ hu i, eq⟩

end GrekosVerify
