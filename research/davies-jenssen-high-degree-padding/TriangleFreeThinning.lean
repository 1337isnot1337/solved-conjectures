import Conjectures.TriangleFreeIndependenceRatio
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Thinning a uniform independent set

We sum over the original independent sets without normalising. The inner
sum is a probability average over their subsets. The main identity groups
the original samples by the part outside a specified set of vertices.
-/

open Finset SimpleGraph

namespace TriangleFreeIndependenceRatio.Thinning
noncomputable section

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def x : ℚ := 19 / 200
def z : ℚ := 1 + x

lemma x_pos : 0 < x := by norm_num [x]
lemma z_pos : 0 < z := by norm_num [z, x]

omit [Fintype V] [DecidableEq V] in
lemma subset_sum (S : Finset V) (q : ℚ) :
    ∑ T ∈ S.powerset, q ^ T.card = (1 + q) ^ S.card := by
  simpa using (prod_one_add (f := fun _ : V => q) S).symm

/-- Retain each member with probability 181/200. -/
def thin (I : Finset V) (f : Finset V → ℚ) : ℚ :=
  x ^ I.card * ∑ J ∈ I.powerset, (181 / 19 : ℚ) ^ J.card * f J

def total (G : SimpleGraph V) (f : Finset V → ℚ) : ℚ :=
  ∑ I ∈ indepSets G, thin I f

omit [Fintype V] [DecidableEq V] in
lemma thin_const (I : Finset V) (b : ℚ) : thin I (fun _ => b) = b := by
  rw [thin, ← sum_mul, subset_sum, ← mul_assoc, ← mul_pow]
  norm_num [x]

omit [Fintype V] in
lemma thin_disjoint (I A : Finset V) :
    thin I (fun J => if Disjoint J A then 1 else 0) = x ^ (I ∩ A).card := by
  have eq : I.powerset.filter (fun J => Disjoint J A) = (I \ A).powerset := by
    ext J
    simp only [mem_filter, mem_powerset, Finset.disjoint_left, subset_iff, mem_sdiff]
    grind
  unfold thin
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, eq, subset_sum]
  rw [← card_sdiff_add_card_inter I A, pow_add, mul_right_comm, ← mul_pow]
  norm_num [x]

lemma total_const (G : SimpleGraph V) (b : ℚ) :
    total G (fun _ => b) = (indepSets G).card * b := by
  simp [total, thin_const]

lemma total_add (G : SimpleGraph V) (f g : Finset V → ℚ) :
    total G (fun J => f J + g J) = total G f + total G g := by
  simp only [total, thin, mul_add, sum_add_distrib]

lemma total_mul (G : SimpleGraph V) (b : ℚ) (f : Finset V → ℚ) :
    total G (fun J => b * f J) = b * total G f := by
  simp only [total, thin, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma total_sum (G : SimpleGraph V) {α : Type*} (S : Finset α)
    (f : α → Finset V → ℚ) :
    total G (fun J => ∑ v ∈ S, f v J) = ∑ v ∈ S, total G (f v) := by
  unfold total thin
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun _ _ => ?_
  simp only [← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]

lemma total_mono {f g : Finset V → ℚ} (h : ∀ J ∈ indepSets G, f J ≤ g J) :
    total G f ≤ total G g := by
  refine sum_le_sum fun I hI => mul_le_mul_of_nonneg_left
    (sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (h J ?_) (by positivity))
    (pow_nonneg x_pos.le _)
  have sub := mem_powerset.mp hJ
  exact mem_indepSets.mpr fun u hu v hv => mem_indepSets.mp hI u (sub hu) v (sub hv)

lemma total_size (G : SimpleGraph V) :
    total G (fun J => J.card) = (1-x) * ∑ I ∈ indepSets G, (I.card : ℚ) := by
  rw [total, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have each (u : V) (hu : u ∈ I) :
      thin I (fun J => if u ∈ J then 1 else 0) = 1-x := by
    have h := thin_disjoint I {u}
    rw [show I ∩ {u} = {u} from inter_eq_right.mpr (singleton_subset_iff.mpr hu)] at h
    have hsum : thin I (fun J => if u ∈ J then 1 else 0) +
        thin I (fun J => if Disjoint J {u} then 1 else 0) = 1 := by
      apply Eq.trans _ (thin_const I 1)
      unfold thin
      rw [← mul_add, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun J _ => ?_)
      by_cases hj : u ∈ J <;> simp [hj]
    simp only [card_singleton, pow_one] at h
    linarith
  calc
    _ = ∑ u ∈ I, thin I (fun J => if u ∈ J then 1 else 0) := by
      unfold thin
      rw [← mul_sum, sum_comm (s := I)]
      refine congrArg _ (sum_congr rfl fun J hJ => ?_)
      rw [← mul_sum]
      have hfil : I.filter (fun u => u ∈ J) = J := by
        ext u
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun hu => mem_powerset.mp hJ hu
      rw [← sum_filter, hfil]
      simp
    _ = _ := by rw [sum_congr rfl each, sum_const, nsmul_eq_mul, mul_comm]

/-- Weighted independent subsets on a prescribed set of vertices. -/
def choices (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  S.powerset ∩ indepSets G

def ways (G : SimpleGraph V) (S : Finset V) : ℚ :=
  ∑ T ∈ choices G S, x ^ T.card

lemma mem_choices {T S : Finset V} :
    T ∈ choices G S ↔ T ⊆ S ∧ T ∈ indepSets G := by
  simp [choices]

/-- Group each original sample by its part outside A. Its intersection
with A can be any independent subset still available inside A. -/
lemma group_disjoint (G : SimpleGraph V) (A : Finset V) :
    total G (fun J => if Disjoint J A then 1 else 0) =
      ∑ K ∈ (indepSets G).filter (fun K => Disjoint K A), ways G (avail G K ∩ A) := by
  classical
  simp only [total, thin_disjoint, ways]
  rw [sum_sigma']
  refine sum_bij' (fun I _ => ⟨I \ A, I ∩ A⟩) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    have hi := mem_indepSets.mp hI
    simp only [mem_sigma, mem_filter, mem_choices, mem_indepSets]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact fun u hu v hv => hi u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1
    · exact Finset.disjoint_left.mpr fun _ hu => (mem_sdiff.mp hu).2
    · intro v hv
      obtain ⟨hvI, hvA⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨mem_avail.mpr ⟨fun h => (mem_sdiff.mp h).2 hvA,
        fun u hu => hi v hvI u (mem_sdiff.mp hu).1⟩, hvA⟩
    · exact fun u hu v hv => hi u (mem_inter.mp hu).1 v (mem_inter.mp hv).1
  · rintro ⟨K, T⟩ hp
    simp only [mem_sigma, mem_filter, mem_choices, mem_indepSets] at hp
    obtain ⟨⟨hk, _⟩, hsub, ht⟩ := hp
    have ha : ∀ u ∈ T, ∀ v ∈ K, ¬G.Adj u v :=
      fun _ hu => (mem_avail.mp (mem_inter.mp (hsub hu)).1).2
    refine mem_indepSets.mpr fun u hu v hv => ?_
    rcases mem_union.mp hu with h | h <;> rcases mem_union.mp hv with k | k
    · exact hk u h v k
    · exact fun huv => ha v k u h huv.symm
    · exact ha u h v k
    · exact ht u h v k
  · intro I _
    ext u
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · rintro ⟨K, T⟩ hp
    simp only [mem_sigma, mem_filter, mem_choices, Finset.disjoint_left] at hp
    obtain ⟨⟨_, hd⟩, hs, _⟩ := hp
    have sub : T ⊆ A := fun _ hv => (mem_inter.mp (hs hv)).2
    simp only [Sigma.mk.injEq, heq_eq_eq]
    constructor <;> ext v <;> simp only [mem_union, mem_sdiff, mem_inter] <;> grind
  · intro I _
    rfl

end
end TriangleFreeIndependenceRatio.Thinning
