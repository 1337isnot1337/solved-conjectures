import Conjectures.JointWordEvaluation

/-! A label histogram counts each cycle once for every element in it.
Pass to actual counts of distinct orbits, indexed by lengths 1 through D. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

variable {n : ℕ} {α K : Type}

/-- The orbit of a label, including the singleton of a fixed point. -/
def cycleSet (W : Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  univ.filter (W.SameCycle x)

/-- Count distinct cycles of length t, irrespective of their labels. -/
def cyclesOfLength (W : Perm (Fin n)) (t : ℕ) :=
  ((univ.filter fun x => cycleLength W x = t).image (cycleSet W)).card

theorem cycleProfile_count (W : Perm (Fin n)) (t : ℕ) :
    cycleProfile W t = cyclesOfLength W t * t := by
  let s := univ.filter fun x => cycleLength W x = t
  have h : Set.MapsTo (cycleSet W) ↑s ↑(s.image (cycleSet W)) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [cycleProfile, ← card_filter]
  change s.card = (s.image (cycleSet W)).card * t
  rw [card_eq_sum_card_fiberwise h, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro A hA
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
  have he : (cycleSet W x).card = t := (mem_filter.mp hx).2
  suffices (s.filter fun y => cycleSet W y = cycleSet W x) = cycleSet W x by
    rw [this,he]
  ext y
  rw [mem_filter]
  constructor
  · rintro ⟨_,hy⟩
    rw [← hy]
    exact mem_filter.mpr ⟨mem_univ _, Perm.SameCycle.rfl⟩
  intro hy
  have hxy : W.SameCycle x y := (mem_filter.mp hy).2
  have eq : cycleSet W y = cycleSet W x := by
    apply filter_congr
    exact fun _ _ => ⟨hxy.trans,hxy.symm.trans⟩
  exact ⟨mem_filter.mpr ⟨mem_univ _,(congrArg card eq).trans he⟩,eq⟩

theorem recover_cycle_count (W : Perm (Fin n)) {t : ℕ} (ht : 0 < t) :
    cycleProfile W t / t = cyclesOfLength W t := by
  rw [cycleProfile_count, Nat.mul_div_cancel _ ht]

/-- One tuple of generators supplies the entire vector of ranked cycles. -/
def wordRanks (w : K → FreeGroup α) (N : ℕ) (g : α → Perm (Fin (N+1))) : K → UnitRanks :=
  fun k => ⟨rankedCycles N (FreeGroup.lift g (w k)), permutation_mass _⟩

def wordCounts (w : K → FreeGroup α) (D : ℕ) {N : ℕ} (g : α → Perm (Fin (N+1)))
    (k : K) (l : Fin D) := cyclesOfLength (FreeGroup.lift g (w k)) (l.val + 1)

def binCounts {D : ℕ} (bins : K → Fin (D+1) → ℕ) (k : K) (l : Fin D) :=
  bins k l.succ / (l.val + 1)

end
end FerayNonpower.Joint
