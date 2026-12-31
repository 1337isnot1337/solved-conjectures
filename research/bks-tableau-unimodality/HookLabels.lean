import HookProduct
import HookScore

/-!
# The matching board of a Young diagram

Label a row i by its pivot, and a column b by its position between
the pivots. The pivot is larger precisely at a cell of the diagram.
The difference there is Stanley's hook length.
-/

noncomputable section
namespace HookAudit.Gaps
open Finset Sporadic Formula Cells Moves

variable {a : Shape}

def col (a : Shape) (b : ℕ) :=
  b + ((univ : Finset (Fin a.length)).filter fun j => ¬ b < width a j.val).card

def pivot (a : Shape) (i : Fin a.length) := heights a i

theorem rows (ha : Antitone (width a)) : StrictAnti (pivot a) := by
  intro i j lt
  have x : i.val < j.val := lt
  have := ha x.le
  simp only [pivot,heights,Fin.val_rev]
  omega

theorem cols (a : Shape) : StrictMono (col a) := by
  intro b c h
  unfold col
  apply Nat.add_lt_add_of_lt_of_le h
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun hh => (mem_filter.mp hi).2 (h.trans hh)⟩

theorem difference (ha : Antitone (width a)) (i : Fin a.length)
    {b : ℕ} (e : b < width a i.val) :
    col a b < pivot a i ∧ pivot a i - col a b = hook a i b := by
  have eq : (univ.filter fun j : Fin a.length => ¬ b < width a j.val) =
      ((Ioi i).filter fun j => ¬ b < width a j.val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Ioi]
    exact ⟨fun h => ⟨lt_of_not_ge fun t => h (e.trans_le (ha t)),h⟩,And.right⟩
  have k := card_filter_add_card_filter_not (s := Ioi i) fun j => b < width a j.val
  rw [Fin.card_Ioi] at k
  rw [col,eq,pivot,heights,Fin.val_rev,hook]
  omega

theorem beyond (ha : Antitone (width a)) (i : Fin a.length)
    {b : ℕ} (e : width a i.val ≤ b) : pivot a i < col a b := by
  have sub : Ici i ⊆ (univ.filter fun j : Fin a.length => ¬ b < width a j.val) :=
    fun j hj => mem_filter.mpr ⟨mem_univ _,not_lt.mpr ((ha (show i ≤ j from mem_Ici.mp hj)).trans e)⟩
  have h := card_le_card sub
  rw [Fin.card_Ici] at h
  rw [col,pivot,heights,Fin.val_rev]
  omega

def sources (a : Shape) := univ.image (pivot a)
def targets (a : Shape) := (range (width a 0)).image (col a)

def choices (a : Shape) (marks : Fin a.length → Finset ℕ) : ℕ → Finset ℕ :=
  Function.extend (pivot a) (fun i => (marks i).image (col a)) (fun _ => ∅)

theorem mass_eq (ha : Antitone (width a)) :
    mass (sources a) = a.sum + mass (range (sources a).card) := by
  rw [mass,sources,card_image_of_injective _ (rows ha).injective,card_univ,
    Fintype.card_fin,sum_image (rows ha).injective.injOn]
  change (∑ i : Fin a.length, heights a i) = _
  rw [size_heights a rfl]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => i) a.length

variable {marks : Fin a.length → Finset ℕ}

theorem layout (ha : Antitone (width a)) (cell : ∀ i, ∀ b ∈ marks i, b < width a i.val) :
    Board (sources a) (targets a) (choices a marks) := by
  constructor
  · apply disjoint_left.mpr
    intro x h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,eq⟩ := mem_image.mp k
    rcases lt_or_ge b (width a i.val) with e|e
    · exact (difference ha i e).1.ne eq
    exact (beyond ha i e).ne eq.symm
  · intro p hp q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rw [choices,(rows ha).injective.extend_apply] at hq
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    have e := cell i b hb
    exact ⟨mem_image.mpr ⟨b,mem_range.mpr (e.trans_le (ha (Nat.zero_le _))),rfl⟩,
      (difference ha i e).1⟩

theorem selected (ha : Antitone (width a)) (marks : Fin a.length → Finset ℕ) :
    (∑ p ∈ sources a, (choices a marks p).card) = ∑ i, (marks i).card := by
  rw [sources,sum_image (rows ha).injective.injOn]
  apply sum_congr rfl
  intro i _
  rw [choices,(rows ha).injective.extend_apply,card_image_of_injective _ (cols a).injective]

/-- Arbitrarily marked cells of a partition give more distinct sums
of nonattacking hook lengths than there are marks. All sums are at
most the size of the partition. -/
theorem rooks (ha : Antitone (width a)) (cell : ∀ i, ∀ b ∈ marks i, b < width a i.val) :
    ∃ S : Finset ℕ, (∑ i, (marks i).card) < S.card ∧ ∀ x ∈ S,
      x ≤ a.sum ∧ ∃ f, Matching (sources a) (targets a) (choices a marks) f ∧
        score (targets a) f = x := by
  have d := layout ha cell
  obtain ⟨S,big,get⟩ := scores d
  rw [selected ha] at big
  refine ⟨S,big,?_⟩
  intro x hx
  obtain ⟨f,m,rfl⟩ := get x hx
  have h := budget d m
  rw [mass_eq ha] at h
  exact ⟨Nat.le_of_add_le_add_right h,f,m,rfl⟩

end HookAudit.Gaps
