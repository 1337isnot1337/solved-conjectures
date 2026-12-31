import Mathlib.Tactic.IntervalCases
import WildDensityStart
import WildDensityExit
import WildDensityNames
import WildDensityPairs

/-!
# Passing from counts of wins to counts at distance two

For any fixed root, compare all winning partitions with all partitions
with two different isolated triples and exchange distance exactly two.
-/

noncomputable section
namespace WildExchange.Double.Density
open Finset WildFour
open scoped Classical

variable {V C : Type*} [Fintype C] (F : Factorization V C)

def rate (h : ℕ) := h*h*(56+128*h)

omit [Fintype C] in
private theorem load_bound (Q : Layout V) (hi : number F Q ≤ 4)
    (j : ℕ) (lo : 1 ≤ j) (up : j ≤ 3) :
    3*((marks F Q).card * (j*j*b (number F Q))) +
      4*j*j*((marks F Q).card * (b (number F Q) + 24*bound j (number F Q))) ≤
        108*rate j := by
  rw [marks,offDiag_card]
  unfold number at hi ⊢
  generalize (locked F Q).card = k at hi ⊢
  interval_cases k <;> interval_cases j <;> decide

private theorem combine (W A D x y j : ℕ) (lo : 1 ≤ j) (up : j ≤ 3)
    (a : 324*W ≤ j*j*648*A + x) (c : 486*A ≤ y) (h : 3*x + 4*j*j*y ≤ D*(108*rate j)) :
    9*W ≤ rate j*D := by
  interval_cases j <;> norm_num [rate] at a h ⊢ <;> omega

variable [Fintype V] (P : Layout V)

theorem layouts {j : ℕ} (lo : 1 ≤ j) (up : j ≤ 3) (cap : limit F P j) :
    9 * (winning F P).card ≤ rate j * (distant F P).card := by
  have h := sum_le_sum (s := distant F P) fun Q hQ =>
    load_bound F Q (four ((at_two _).mp hQ).1) j lo up
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,Nat.nsmul_eq_mul] at h
  exact combine _ _ _ _ _ _ lo up (first_bound F P cap) (second_bound F P cap) h

theorem rename (Q : Layout V) (h : Q ∈ winning F P) : pack Q ⊆ winning F P := by
  intro R hR
  obtain ⟨r,w⟩ := (at_win _).mp h
  obtain ⟨rt,eq⟩ := reindex.mp hR
  refine (at_win _).mpr ⟨rt.trans r,?_⟩
  apply eq_empty_of_forall_notMem
  intro c badR
  have x := (mem_bad F Q c).mpr (transfer_cut eq ((mem_bad F R c).mp badR))
  rw [w] at x
  exact notMem_empty _ x

theorem by_multiplicity {j : ℕ} (lo : 1 ≤ j) (up : j ≤ 3) (cap : limit F P j) :
    9 * partitionCount (winning F P) ≤ rate j * partitionCount (distant F P) := by
  have h := count_upper (distant F P) (r := P none) fun _ m => ((at_two _).mp m).1.1
  have q := (Nat.mul_le_mul_left 9 (count_lower (winning F P) (rename F P))).trans
    ((layouts F P lo up cap).trans (Nat.mul_le_mul_left (rate j) h))
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at q
  exact Nat.le_of_mul_le_mul_right q positive

theorem bounded {j : ℕ} (lo : 1 ≤ j) (up : j ≤ 3)
    (cap : ∀ U : Finset V, P none ∈ U → U.card = 4 → (F.doubles U).card ≤ j) :
    9 * partitionCount (winning F P) ≤ rate j * partitionCount (distant F P) :=
  by_multiplicity F P lo up (from_root F P cap)

theorem without_squares
    (test : ∀ c d, F.mate c (F.mate d (P none)) = F.mate d (F.mate c (P none)) → c = d) :
    9 * partitionCount (winning F P) ≤ 184 * partitionCount (distant F P) :=
  bounded F P (j := 1) (by decide) (by decide) (no_square F (P none) test)

theorem partitions :
    partitionCount (winning F P) ≤ 440 * partitionCount (distant F P) := by
  have q := by_multiplicity F P (j := 3) (by decide) (by decide) (three F P)
  rw [show rate 3 = 3960 by decide] at q
  omega

omit [Fintype V] in
theorem many_starts (Z : Finset (Layout V))
    (wins : ∀ Q ∈ Z, Q none = P none ∧ bad F Q = ∅) :
    ∃ L : Finset (Layout V), partitionCount Z ≤ 440 * partitionCount L ∧
      ∀ Q ∈ L, distance_two F P Q ∧ guarded F Q univ := by
  let _ : Fintype V := Fintype.ofEquiv _ P
  have s : Z ⊆ winning F P := fun Q m => (at_win _).mpr (wins Q m)
  exact ⟨distant F P,(partitionCount_le Z s).trans (partitions F P),
    fun Q m => (at_two Q).mp m⟩

end WildExchange.Double.Density
