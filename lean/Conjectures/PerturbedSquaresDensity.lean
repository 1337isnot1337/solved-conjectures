import Conjectures.PerturbedSquaresGroups

/-! For infinite summands sparse sumsets contain few squares, uniformly in the cutoff. -/

namespace PerturbedSquares
open Finset
noncomputable section

open Filter

def size (X : ℕ) := X.sqrt+1
def sqs : Set ℕ := {s | ∃ i : ℕ, i^2 = s}

theorem large_cut {A : Set ℕ} (h : A.Infinite) (N : ℕ) :
    ∀ᶠ X in atTop, N ≤ (cut A X).card := by
  obtain ⟨U,hu,hu'⟩ := h.exists_subset_card_eq N
  filter_upwards [eventually_ge_atTop (U.sup id)] with X hx
  rw [← hu']
  exact card_le_card fun i hi => mem_cut.mpr ⟨(le_sup (f := id) hi).trans hx,hu hi⟩

lemma size_tendsto : Tendsto size atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n^2)] with X hx
  exact (Nat.le_sqrt'.mpr hx).trans (Nat.le_succ _)

theorem square_count (X : ℕ) :
    cut sqs X = (range (size X)).image (fun i : ℕ => i^2) := by
  ext s
  rw [mem_cut, mem_image]
  constructor
  · rintro ⟨hs,i,rfl⟩
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hs)),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨Nat.le_sqrt'.mp (Nat.le_of_lt_succ (mem_range.mp hi)),i,rfl⟩

lemma sq_inj : Function.Injective (fun i : ℕ => i^2) :=
  Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)

@[simp] lemma card_squares (X : ℕ) : (cut sqs X).card = size X := by
  rw [square_count,card_image_of_injective _ sq_inj,card_range]

lemma count_hits (R : Set ℕ) (X : ℕ) :
    (cut (R ∩ sqs) X).card = (roots R (size X)).card := by
  have h : cut (R ∩ sqs) X = (roots R (size X)).image (fun i : ℕ => i^2) := by
    ext s
    rw [mem_cut, mem_image]
    constructor
    · rintro ⟨hs,hr,i,rfl⟩
      exact ⟨i,mem_roots.mpr ⟨Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hs),hr⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨h₁,h₂⟩ := mem_roots.mp hi
      exact ⟨Nat.le_sqrt'.mp (Nat.le_of_lt_succ h₁),h₂,i,rfl⟩
  rw [h,card_image_of_injective _ sq_inj]

theorem sparse_hits {A B : Set ℕ} (ha : A.Infinite) (hb : B.Infinite) (T M : ℕ) :
    ∀ᶠ X in atTop, (cut (sums A B) X).card ≤ M*size X →
      T*(cut (sums A B ∩ sqs) X).card ≤ size X := by
  by_cases h : T = 0
  · simp [h]
  have ht := Nat.pos_of_ne_zero h
  obtain ⟨P,hP⟩ := uniform_divisors
  let N := 2*(M+1)*(6*(4*T)*T)
  obtain ⟨H,hA,hB,hH⟩ := ((large_cut ha N).and ((large_cut hb N).and
    (eventually_ge_atTop 1))).exists
  filter_upwards [size_tendsto.eventually (eventually_ge_atTop (4*T*(H+2))),
    size_tendsto.eventually (eventually_ge_atTop (threshold (6*(4*T)*T) H (M+1) P)),
    eventually_ge_atTop 1] with X hg hc hx hr
  obtain ⟨D,hd,hd',hh⟩ := hP X hx
  rw [count_hits]
  exact grid_rows ht (Nat.succ_pos M) hH hd hd' hh rfl hg hc hA hB
    (hr.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end
end PerturbedSquares
