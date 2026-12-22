import Conjectures.ErdosFaudreeOrdmanStarBound
import Conjectures.ErdosFaudreeOrdmanMasks

/-! Assign the five coordinates of the full type. If all five arms
are large, the square of each required entry has an affine majorant,
so the total norm follows directly from the sum of the arm scores. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift
open scoped Classical
noncomputable section

abbrev Face := Finset (Fin 5)

def charge (p g : ℝ) := p - g * slope p
def target (p : ℝ) := 5/14 * min 1 (2*p)

private theorem cover {p g : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g)
    (floor : 2/7 ≤ g) (high : p-5/14 ≤ g*(2*p-5858/10000)) :
    charge p g ≤ target p := by
  unfold charge target
  rcases le_total (2*p) 1 with h|h
  · rw [min_eq_right h]
    linarith only [mul_le_mul floor (show p ≤ slope p from le_max_left _ _) hp hg]
  rw [min_eq_left h]
  linarith only [high,mul_le_mul_of_nonneg_left
    (show 2*p-5858/10000 ≤ slope p from le_max_right _ _) hg]

private theorem low {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 65/100) :
    charge p (411/1000) ≤ target p := by
  unfold charge target
  have hbase : p ≤ slope p := le_max_left _ _
  have hline : 2*p-5858/10000 ≤ slope p := le_max_right _ _
  rcases le_total (2*p) 1 with h|h
  · rw [min_eq_right h]
    linarith
  rw [min_eq_left h]
  linarith

private theorem all {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    charge p (455/1000) ≤ target p :=
  cover hp (by norm_num) (by norm_num) (by linarith)

def entry (p : ℝ) := Real.sqrt (1298/10000 + 78/1000*p)

private theorem entry_floor {p : ℝ} (hp : 65/100 ≤ p) : 42/100 ≤ entry p :=
  Real.le_sqrt_of_sq_le (by linarith)

private theorem entry_covers {p : ℝ} (hp : 65/100 ≤ p) :
    charge p (entry p) ≤ target p := by
  have lower := entry_floor hp
  apply cover (by linarith) (by linarith) (by linarith)
  have sq : (p-5/14)^2 ≤ (entry p * (2*p-5858/10000))^2 := by
    rw [mul_pow,entry,Real.sq_sqrt (by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (p-9/10)),
      sq_nonneg (p-9/10),sq_nonneg (p-9/10+32/10000),hp]
  have nn := mul_nonneg (by linarith : 0 ≤ entry p) (by linarith : 0 ≤ 2*p-5858/10000)
  nlinarith only [sq,nn]

variable {Y : Face → Face → ℝ} {x : Face → ℝ}

structure Entries (Y : Face → Face → ℝ) (x : Face → ℝ) (v : Fin 5 → ℝ) : Prop where
  norm : ∑ i, v i ^ 2 ≤ 1
  floor : ∀ i, 410/1000 ≤ v i
  pair : ∀ i j, i ≠ j → 835/1000 ≤ v i + v j
  cover : ∀ i, 0 < x univ → 0 < x {i} →
    charge (max 0 (Y univ {i})) (v i) ≤ target (max 0 (Y univ {i}))

def Large (Y : Face → Face → ℝ) (x : Face → ℝ) :=
  0 < x univ ∧ (∀ i : Fin 5, 0 < x {i} ∧ 65/100 ≤ Y univ {i}) ∧
    9/2 ≤ ∑ i : Fin 5, Y univ {i}

theorem entries (h : Dual (masks 5) Y) (excluded : ¬Large Y x) :
    ∃ v, Entries Y x v := by
  by_cases ok : ∀ i : Fin 5, 0 < x univ ∧ 0 < x {i} ∧ 65/100 ≤ Y univ {i}
  · have total : ∑ i : Fin 5, Y univ {i} < 9/2 := lt_of_not_ge fun hl =>
      excluded ⟨(ok 0).1,fun i => (ok i).2,hl⟩
    refine ⟨fun i => entry (Y univ {i}),?_,?_,?_,?_⟩
    · have sq (i : Fin 5) : entry (Y univ {i})^2 = 1298/10000+78/1000*Y univ {i} :=
        Real.sq_sqrt (by linarith [(ok i).2.2])
      simp only [sq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
      push_cast
      linarith
    · intro i
      linarith [entry_floor (ok i).2.2]
    · intro i j _
      linarith [entry_floor (ok i).2.2,entry_floor (ok j).2.2]
    intro i _ _
    rw [max_eq_right (by linarith [(ok i).2.2])]
    exact entry_covers (ok i).2.2
  push Not at ok
  obtain ⟨a,ha⟩ := ok
  let v (i : Fin 5) : ℝ := if i = a then 411/1000 else 455/1000
  refine ⟨v,?_,?_,?_,?_⟩
  · have sq (i : Fin 5) : v i ^ 2 = (455/1000:ℝ)^2 -
        (if i = a then (455/1000)^2 - (411/1000)^2 else 0) := by
      unfold v
      split <;> ring
    simp only [sq,sum_sub_distrib]
    norm_num
  · intro i
    unfold v
    split <;> norm_num
  · intro i j ne
    unfold v
    split_ifs <;> first | exact (ne (by subst_vars; rfl)).elim | norm_num
  intro i hu hi
  unfold v
  split
  · next he =>
      subst i
      exact low (le_max_left _ _) (max_le (by norm_num) (ha hu hi).le)
  exact all (le_max_left _ _) (max_le zero_le_one (h.entry _ _))

end
end ErdosFaudreeOrdmanRectangle.Five
