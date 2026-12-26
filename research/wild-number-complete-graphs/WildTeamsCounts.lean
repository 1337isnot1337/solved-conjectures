import WildSix
import WildFourIncidence

/-!
# Counting colours in a balanced cut

Classify colours by the number of endpoints of internal edges on one
team. This number is unchanged on passing to the other team.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)
  {R : Finset V} {i : C}

def acrossTeam (R : Finset V) : Finset C := univ.filter fun i => (F.ends R i).card = 0

def insideTeam (R : Finset V) : Finset C := univ.filter fun i => (F.ends R i).card = 8

def mixedTeam (R : Finset V) : Finset C :=
  univ.filter fun i => (F.ends R i).card ≠ 0 ∧ (F.ends R i).card ≠ 8

@[simp] theorem mem_acrossTeam : i ∈ F.acrossTeam R ↔ (F.ends R i).card = 0 := by
  simp [acrossTeam]

@[simp] theorem mem_insideTeam : i ∈ F.insideTeam R ↔ (F.ends R i).card = 8 := by
  simp [insideTeam]

@[simp] theorem mem_mixedTeam :
    i ∈ F.mixedTeam R ↔ (F.ends R i).card ≠ 0 ∧ (F.ends R i).card ≠ 8 := by
  simp [mixedTeam]

/-- The two possible four-exception cases. k counts endpoints, so
k = 6 means three red edges and k = 2 means one. -/
structure FourMixed (R : Finset V) (k : ℕ) : Prop where
  size : R.card = 8
  mixed : (F.mixedTeam R).card = 4
  number : ∀ i ∈ F.mixedTeam R, (F.ends R i).card = k
  across : (F.acrossTeam R).card = if k = 6 then 7 else 5
  inside : (F.insideTeam R).card = if k = 6 then 4 else 6

/-- At most four exceptions, with their frequencies determined in
the extremal case. -/
theorem team_cases (nc : Fintype.card C = 15) (sz : R.card = 8)
    (bound : 7 ≤ (F.acrossTeam R).card ∨ 6 ≤ (F.insideTeam R).card) :
    (F.mixedTeam R).card ≤ 3 ∨ F.FourMixed R 6 ∨ F.FourMixed R 2 := by
  let n (i : C) := (F.ends R i).card
  let a (i : C) := if n i = 0 then 1 else 0
  let b (i : C) := if n i = 8 then 1 else 0
  let m (i : C) := if n i ≠ 0 ∧ n i ≠ 8 then 1 else 0
  have counts (i : C) (_ : i ∈ (univ : Finset C)) : a i + b i + m i = 1 := by
    unfold a b m
    split_ifs <;> omega
  have lo (i : C) (_ : i ∈ (univ : Finset C)) : 2 * m i + 8 * b i ≤ n i := by
    have even : n i % 2 = 0 := F.endpoints_even R i
    unfold m b
    split_ifs <;> omega
  have hi (i : C) (_ : i ∈ (univ : Finset C)) : n i ≤ 6 * m i + 8 * b i := by
    have even : n i % 2 = 0 := F.endpoints_even R i
    have le : n i ≤ R.card := card_le_card (filter_subset _ _)
    unfold m b
    split_ifs <;> omega
  have sumA : ∑ i, a i = (F.acrossTeam R).card := (card_filter _ _).symm
  have sumB : ∑ i, b i = (F.insideTeam R).card := (card_filter _ _).symm
  have sumM : ∑ i, m i = (F.mixedTeam R).card := (card_filter _ _).symm
  have sumN : ∑ i, n i = 56 := by unfold n; rw [F.mass, sz]
  have total := sum_const_nat counts
  have lower := sum_le_sum lo
  have upper := sum_le_sum hi
  simp only [sum_add_distrib, ← mul_sum, sumA, sumB, sumM, sumN, card_univ, nc]
    at total lower upper
  by_cases few : (F.mixedTeam R).card ≤ 3
  · exact Or.inl few
  rcases bound with cross | inside
  · refine Or.inr (Or.inl ⟨sz, by omega, ?_, by simp; omega, by simp; omega⟩)
    have eq : ∑ i, n i = ∑ i, (6 * m i + 8 * b i) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sumN, sumM, sumB]
      omega
    intro i hi'
    have term := (sum_eq_sum_iff_of_le hi).mp eq i (mem_univ _)
    obtain ⟨nz, ne⟩ := (F.mem_mixedTeam).mp hi'
    simpa [n, m, b, ne, show F.ends R i ≠ ∅ from fun h => nz (card_eq_zero.mpr h)] using term
  refine Or.inr (Or.inr ⟨sz, by omega, ?_, by simp; omega, by simp; omega⟩)
  have eq : ∑ i, (2 * m i + 8 * b i) = ∑ i, n i := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sumN, sumM, sumB]
    omega
  intro i hi'
  have term := (sum_eq_sum_iff_of_le lo).mp eq i (mem_univ _)
  obtain ⟨nz, ne⟩ := (F.mem_mixedTeam).mp hi'
  simpa [n, m, b, ne, show F.ends R i ≠ ∅ from fun h => nz (card_eq_zero.mpr h)] using term.symm

variable [Fintype V]

omit [Fintype C] in
theorem team_ends_compl (nv : Fintype.card V = 16) (sz : R.card = 8) (i : C) :
    (F.ends Rᶜ i).card = (F.ends R i).card := by
  have balance := F.cross R i
  have count := card_filter_add_card_filter_not (s := Rᶜ) (fun x => F.mate i x ∈ R)
  rw [card_compl, nv, sz] at count
  simp only [ends, mem_compl]
  unfold ends at balance
  omega

theorem team_swap (nv : Fintype.card V = 16) (sz : R.card = 8) :
    F.acrossTeam Rᶜ = F.acrossTeam R ∧ F.insideTeam Rᶜ = F.insideTeam R ∧
      F.mixedTeam Rᶜ = F.mixedTeam R := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> simp [F.team_ends_compl nv sz]


theorem FourMixed.flip {F : Factorization V C} {k : ℕ} (h : F.FourMixed R k)
    (nv : Fintype.card V = 16) : F.FourMixed Rᶜ k := by
  obtain ⟨a, b, m⟩ := F.team_swap nv h.size
  refine ⟨by rw [card_compl, nv, h.size], by rw [m, h.mixed],
    ?_, by rw [a, h.across], by rw [b, h.inside]⟩
  intro i hi
  rw [m] at hi
  rw [F.team_ends_compl nv h.size, h.number i hi]

end WildFour.Factorization
