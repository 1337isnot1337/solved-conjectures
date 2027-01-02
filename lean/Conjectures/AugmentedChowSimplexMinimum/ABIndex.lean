import Conjectures.AugmentedChowSimplexMinimum.PosetMaps

/-!
# The `ab`-index

The `cd`-index `cdx` is defined by a recursion of Stanley. This file shows that it is the usual `cd`-index:
the substitution `c = a + b`, `d = ab + ba` turns it into the `ab`-index, the sum of the weights of all
chains.
-/

namespace AugmentedChowSimplexMinimum

open Finset W

set_option linter.unusedSectionVars false

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] {A : Type*} [Ring A] [Algebra ℝ A] (a b : A)

open scoped Classical in
/-- The `ab`-index of the interval `[x, z]`: the sum over the chains `x < y₁ < ... < y_k < z` of the weights
`(a - b) ^ (ρ(x, y₁) - 1) b (a - b) ^ (ρ(y₁, y₂) - 1) b ... b (a - b) ^ (ρ(y_k, z) - 1)`, computed by splitting off
the last element of the chain. -/
noncomputable def abIndex (r : α → ℕ) (x z : α) : A :=
  (a - b) ^ (r z - r x - 1) +
    ∑ y ∈ (Ioo x z).attach, abIndex r x y.1 * b * (a - b) ^ (r z - r y.1 - 1)
termination_by #(Ioo x z)
decreasing_by
  have hy := mem_Ioo.1 y.2
  refine card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
  · have := mem_Ioo.1 hw; exact mem_Ioo.2 ⟨this.1, this.2.trans hy.2⟩
  · exact lt_irrefl _ (mem_Ioo.1 (h y.2)).2

lemma abIndex_eq (r : α → ℕ) (x z : α) : abIndex a b r x z = (a - b) ^ (r z - r x - 1) +
    ∑ y ∈ Ioo x z, abIndex a b r x y * b * (a - b) ^ (r z - r y - 1) := by
  rw [abIndex, sum_attach (Ioo x z) fun y => abIndex a b r x y * b * (a - b) ^ (r z - r y - 1)]

/-- The substitution `c = a + b`, `d = ab + ba` in a word. -/
def abWord : W → A
  | W.one => 1
  | W.c w => abWord w * (a + b)
  | W.d w => abWord w * (a * b + b * a)

lemma abWord_eq (w : W) : abWord a b w = eps w • (a - b) ^ w.deg +
    cop (fun u v => eps v • (abWord a b u * b * (a - b) ^ v.deg)) w := by
  induction w with
  | one => simp [abWord]
  | c w ih =>
    have h1 : cop (fun x y => eps (c y) • (abWord a b x * b * (a - b) ^ (c y).deg)) w =
        cop (fun u v => eps v • (abWord a b u * b * (a - b) ^ v.deg)) w * (a - b) := by
      refine Eq.trans (cop_congr _ fun x y _ => ?_) (cop_map (LinearMap.mulRight ℝ (a - b)) _ w)
      simp only [eps_c, deg_c, pow_succ, LinearMap.mulRight_apply, smul_mul_assoc, mul_assoc]
    have h2 : eps (c w) • (a - b) ^ (c w).deg = (eps w • (a - b) ^ w.deg) * (a - b) := by
      rw [eps_c, deg_c, pow_succ, smul_mul_assoc]
    rw [cop_c, h1, h2, eq_sub_of_add_eq' ih.symm]
    simp only [abWord, eps_one, deg_one, pow_zero, one_smul, mul_one]
    generalize eps w • (a - b) ^ w.deg = E
    simp only [two_smul, mul_add, mul_sub, sub_mul]
    abel
  | d w ih =>
    have h1 : cop (fun x y => eps (d y) • (abWord a b x * b * (a - b) ^ (d y).deg)) w = 0 := by
      simp only [eps_d, zero_smul]; exact cop_zero w
    rw [cop_d, h1]
    simp only [abWord, eps_one, eps_c, eps_d, deg_one, deg_c, pow_zero, one_smul, mul_one, zero_smul, zero_add, pow_one,
      add_zero, mul_add, mul_sub, add_mul, mul_assoc]
    abel

/-- The substitution `c = a + b`, `d = ab + ba` in the `cd`-index gives the `ab`-index. -/
theorem abIndex_eq_cdx {r : α → ℕ} (hr : IsEulerian r) {x z : α} (hxz : x < z) :
    abIndex a b r x z = ev (abWord a b) (cdx r x z) := by
  have e : ∀ (x z : α) (q : A), x < z → ev (fun w => eps w • (q * (a - b) ^ w.deg)) (cdx r x z) =
      q * (a - b) ^ (r z - r x - 1) := by
    intro x z q h
    rw [ev_cdx_congr hr.mono x z h _ (fun w => eps w • (q * (a - b) ^ (r z - r x - 1)))
      fun w hw => by rw [show w.deg = r z - r x - 1 by omega]]
    have := ev_map (LinearMap.toSpanSingleton ℝ A (q * (a - b) ^ (r z - r x - 1))) eps (cdx r x z)
    simp only [LinearMap.toSpanSingleton_apply] at this
    rw [← this, hr.eps_cdx x z h, one_smul]
  revert hxz
  refine Ioo_right_induction (P := fun x z => x < z → abIndex a b r x z = ev (abWord a b) (cdx r x z)) ?_ x z
  intro x z ih hxz
  have h0 := e x z 1 hxz
  simp only [one_mul] at h0
  rw [show abWord a b = fun w => eps w • (a - b) ^ w.deg +
    cop (fun u v => eps v • (abWord a b u * b * (a - b) ^ v.deg)) w from funext (abWord_eq a b), ev_add_fun, h0,
    ← hr.coproduct, abIndex_eq]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨h1, h2⟩ := mem_Ioo.1 hy
  rw [ih y hy h1]
  have : (fun u => ev (fun v => eps v • (abWord a b u * b * (a - b) ^ v.deg)) (cdx r y z)) =
      fun u => abWord a b u * (b * (a - b) ^ (r z - r y - 1)) := funext fun u => by rw [e y z _ h2, mul_assoc]
  rw [this, mul_assoc]
  exact ev_map (LinearMap.mulRight ℝ (b * (a - b) ^ (r z - r y - 1))) (abWord a b) _

end AugmentedChowSimplexMinimum
