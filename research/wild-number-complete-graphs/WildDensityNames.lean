import WildDensityCount
import Mathlib.Data.Fintype.Perm

/-!
# Forgetting names of positions and blocks

On the winning side we use that reindexing each layout preserves the
cut condition. On the other side only an upper bound on each fibre
is needed.
-/

noncomputable section
namespace WildExchange.Double.Density
open Finset WildFour
open scoped Classical

variable {V C : Type*} {P Q : Layout V} {F : Factorization V C}

private theorem onto (i : Option Block) : ∃ p : Option Port, row p = i := by
  cases i with
  | none => exact ⟨none,rfl⟩
  | some b => exact ⟨some (b,0),rfl⟩

theorem transfer_cut (same : together Q = together P) {c : C} (badQ : Fails F Q c) :
    Fails F P c := by
  obtain ⟨U,non,proper,closed⟩ := badQ
  let src := fun p => Q.symm (P p)
  let B := (univ.filter fun p => row (src p) ∈ U).image row
  have move (p) : row p ∈ B ↔ row (src p) ∈ U := by
    constructor
    · intro hp
      obtain ⟨q,hq,e⟩ := mem_image.mp hp
      have r : row (src q) = row (src p) := by
        change together Q (P q) (P p)
        rw [same]
        simpa only [together,P.symm_apply_apply] using e
      exact r ▸ (mem_filter.mp hq).2
    exact fun h => mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have lift (p) : row (P.symm (Q p)) ∈ B ↔ row p ∈ U := by
    rw [move]
    simp [src]
  refine ⟨B,?_,?_,?_⟩
  · obtain ⟨i,h⟩ := non
    obtain ⟨p,rfl⟩ := onto i
    exact ⟨_,(lift p).mpr h⟩
  · intro e
    apply proper
    apply eq_univ_of_forall
    intro i
    obtain ⟨p,rfl⟩ := onto i
    exact (lift p).mp (by rw [e]; exact mem_univ _)
  · intro p hp
    apply (move _).mpr
    have h : row (Q.symm (F.mate c (Q (src p)))) ∈ U := closed _ ((move p).mp hp)
    simpa only [src,P.apply_symm_apply,Q.apply_symm_apply] using h

def permutations : Finset (Equiv.Perm (Option Port)) :=
  univ.filter fun s : Equiv.Perm (Option Port) => s none = none ∧ ∀ p q, (row (s p) = row (s q) ↔ row p = row q)

theorem positive : 0 < permutations.card := by
  apply card_pos.mpr
  exact ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,rfl,fun _ _ => Iff.rfl⟩⟩

def pack (Q : Layout V) := permutations.image fun s => s.trans Q

theorem pack_size (Q : Layout V) : (pack Q).card = permutations.card := by
  apply card_image_of_injective
  intro s t e
  exact Equiv.ext fun p => Q.injective (DFunLike.congr_fun e p)

theorem reindex : P ∈ pack Q ↔ P none = Q none ∧ together P = together Q := by
  constructor
  · intro h
    obtain ⟨s,m,rfl⟩ := mem_image.mp h
    obtain ⟨_,r,k⟩ := mem_filter.mp m
    refine ⟨congrArg Q r,?_⟩
    funext x y
    apply propext
    have eq := (k (s.symm (Q.symm x)) (s.symm (Q.symm y))).symm
    change row (s.symm (Q.symm x)) = row (s.symm (Q.symm y)) ↔ row (Q.symm x) = row (Q.symm y)
    simpa only [Equiv.apply_symm_apply] using eq
  · rintro ⟨r,k⟩
    refine mem_image.mpr ⟨P.trans Q.symm,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
    · simp [r]
    · intro x y
      change together Q (P x) (P y) ↔ row x = row y
      rw [← k]
      simp only [together,P.symm_apply_apply]
    · ext i
      simp

variable (S : Finset (Layout V))

/-- Count vertex partitions, forgetting row names and positions. -/
def partitionCount := (S.image together).card

theorem partitionCount_le {T : Finset (Layout V)} (h : S ⊆ T) : partitionCount S ≤ partitionCount T :=
  card_le_card (image_mono together h)

theorem count_upper {r : V} (root : ∀ Q ∈ S, Q none = r) :
    S.card ≤ partitionCount S * permutations.card := by
  unfold partitionCount
  rw [card_eq_sum_card_image together S,← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro q h
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp h
  rw [← pack_size Q]
  apply card_le_card
  intro P hp
  obtain ⟨a,b⟩ := mem_filter.mp hp
  exact reindex.mpr ⟨(root _ a).trans (root _ hQ).symm,b⟩

theorem count_lower (stable : ∀ Q ∈ S, pack Q ⊆ S) :
    partitionCount S * permutations.card ≤ S.card := by
  unfold partitionCount
  rw [card_eq_sum_card_image together S,← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro q h
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp h
  rw [← pack_size Q]
  apply card_le_card
  intro P hp
  exact mem_filter.mpr ⟨stable Q hQ hp,(reindex.mp hp).2⟩

end WildExchange.Double.Density
