import Conjectures.SaxtonCube

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def Covers (c : I → J → K) (b : I → K) (R : Finset I) (D : Finset J) :=
  ∀ x : J → K, Bit x → ∃ i ∈ R, point c b D x i = 0

def Essential (c : I → J → K) (b : I → K) (R : Finset I) (D : Finset J) :=
  Covers c b R D ∧ (∀ S ⊂ R, ¬ Covers c b S D) ∧ hits c D R = D

omit [DecidableEq I] in
theorem splice_point (c : I → J → K) (b : I → K) (hB : B ⊆ D)
    (x y : J → K) (i : I) :
    point c b D (fun j => if j ∈ B then y j else x j) i =
      point c (point c b (D \ B) x) B y i := by
  unfold point
  rw [← sum_sdiff hB]
  have h₁ : (∑ j ∈ D \ B, c i j * (if j ∈ B then y j else x j)) =
      ∑ j ∈ D \ B, c i j * x j :=
    sum_congr rfl fun j hj => by rw [ite_eq_right (mem_sdiff.mp hj).2]
  have h₂ : (∑ j ∈ B, c i j * (if j ∈ B then y j else x j)) =
      ∑ j ∈ B, c i j * y j :=
    sum_congr rfl fun j hj => by rw [ite_eq_left hj]
  rw [h₁,h₂,add_comm _ (∑ j ∈ B, _),add_assoc]

theorem escape [Finite J] {b : I → K} (ha : ¬ Covers c b S D)
    (hp : FullPermanent c (R \ S) (D \ hits c D S)) : ¬ Covers c b R D := by
  unfold Covers at ha
  push Not at ha
  obtain ⟨x,hx,hix⟩ := ha
  obtain ⟨B,hB,e,he⟩ := hp
  have hb := hB.trans sdiff_subset
  obtain ⟨y,hy,hiy⟩ := avoids_square (point c b (D \ B) x) e he
  intro hc
  obtain ⟨i,hi,h0⟩ := hc (fun j => if j ∈ B then y j else x j)
    (fun j => by dsimp only;split <;> [exact hy j; exact hx j])
  by_cases him : i ∈ S
  · apply hix i him
    refine Eq.trans ?_ h0
    apply congrArg (· + b i)
    refine sum_congr rfl fun j hj => ?_
    dsimp only
    split
    · next h =>
      have heq : c i j = 0 := by
        by_contra hn
        exact (mem_sdiff.mp (hB h)).2 (in_hits.mpr ⟨hj,i,him,hn⟩)
      simp [heq]
    · rfl
  · rw [splice_point _ _ hb] at h0
    exact hiy i (mem_sdiff.mpr ⟨hi,him⟩) h0
end
end Saxton
