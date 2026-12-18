import Conjectures.FastJLSparse

/-! A cap on every coordinate restriction is equivalent to a bound
against all sparse unit vectors. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {x y : V I} {k j : ℕ} {r R : ℝ}

def Ball (k : ℕ) (x : V I) := Sparse k x ∧ len x ≤ 1

def Cap (k : ℕ) (x : V I) (r : ℝ) := ∀ s : Finset I, s.card ≤ k → len (part s x) ≤ r
def Mix (k : ℕ) (Q : Rotation I) (r : ℝ) :=
  ∀ x : V I, Ball k x → Cap k (Q.act x) r

theorem unit_en (h : len x ≤ 1) : en x ≤ 1 := by
  simpa using (len_le (x:=x) zero_le_one).mp h
theorem en_unit (h : en x ≤ 1) : len x ≤ 1 := by
  apply (len_le zero_le_one).mpr
  simpa using h
theorem Ball.mono (h : Ball j x) (hj : j ≤ k) : Ball k x :=
  ⟨h.1.mono hj,h.2⟩
theorem part_ball {s : Finset I} (h : s.card ≤ k) (hx : len x ≤ 1) :
    Ball k (part s x) := ⟨part_sparse h x,(part_len _ _).trans hx⟩
theorem Cap.mono (h : Cap k x r) (hj : j ≤ k) (hr : r ≤ R) : Cap j x R :=
  fun s hs => (h s (hs.trans hj)).trans hr
theorem cap_all (k : ℕ) (hx : len x ≤ r) : Cap k x r := fun _ _ => (part_len _ _).trans hx

theorem Cap.test (h : Cap k x r) (hy : Ball k y) : |ip x y| ≤ r := by
  obtain ⟨⟨s,hs,hsy⟩,hy⟩ := hy
  have he : ip (part s x) y = ip x y := by rw [ip_part,hsy.part]
  rw [← he]
  exact (cs _ _).trans ((mul_le_of_le_one_right (len_nn _) hy).trans (h s hs))

theorem cap_test (hr : 0 ≤ r) (h : ∀ y : V I, Ball k y → |ip x y| ≤ r) :
    Cap k x r := by
  intro s hs
  let u := part s x
  by_cases hu : len u = 0
  · exact hu.le.trans hr
  obtain ⟨y,hy,he,hz⟩ := unit_form u
  have hsy : On s y := (part_on s x).of_zero hz
  have ht := h y ⟨⟨s,hs,hsy⟩,hy⟩
  have h₁ : len u * ip x y = len u * len u := by
    have e : ip u y = ip x y := by unfold u; rw [ip_part,hsy.part]
    rw [← e,← ip_smul',← he,ip_self,← len_sq,sq]
  exact (mul_left_cancel₀ hu h₁).symm.le.trans ((le_abs_self _).trans ht)

theorem Mix.pair {Q : Rotation I} (h : Mix k Q r) (hx : Ball k x) (hy : Ball k y) :
    |ip (Q.act x) y| ≤ r := (h x hx).test hy

theorem mix_pair {Q : Rotation I} (hr : 0 ≤ r)
    (h : ∀ x y : V I, Ball k x → Ball k y → |ip (Q.act x) y| ≤ r) :
    Mix k Q r := fun x hx => cap_test hr fun y hy => h x y hx hy

theorem Mix.tr {Q : Rotation I} (h : Mix k Q r) (hr : 0 ≤ r) :
    Mix k Q.tr r := by
  refine mix_pair hr fun x y hx hy => ?_
  change |ip (Q.rev x) y| ≤ r
  rw [ip_comm,← Q.adj]
  exact h.pair hy hx

theorem Mix.mono {Q : Rotation I} (h : Mix k Q r) (hj : j ≤ k) (hr : r ≤ R) :
    Mix j Q R := fun x hx => (h x (hx.mono hj)).mono hj hr

theorem mix_one (Q : Rotation I) (k : ℕ) : Mix k Q 1 :=
  fun _ h => cap_all _ (by rw [Q.lengths]; exact h.2)

theorem Cap.sum (h : Cap k x r) {s : Finset I} (hs : s.card ≤ k) :
    (∑ i ∈ s, x i^2) ≤ r^2 := by
  rw [← part_en,← len_sq]
  exact pow_le_pow_left₀ (len_nn _) (h s hs) _

end
end FastJL
