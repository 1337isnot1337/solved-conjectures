module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteStep.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteEndRows

/-! One simultaneous step of the projection table. The event family
consists of all old weights paired with all p^32 translated targets. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

def nextCoeff (C K : ℝ) (s : ℕ) := exp 2 * C^s * K + 500*C^2
def capacity (p K : ℝ) (n : ℕ) := K * height p^3 * p^n
def rowCap (p C : ℝ) (n : ℕ) := 5*C^2 * height p^2 * p^n

variable {p K C : ℝ} {n l s : ℕ}

theorem capacity_mean (hp : 1 ≤ p) (C K : ℝ) (n s : ℕ) :
    exp 2 * ((C/p)^s * capacity p K (n+s)) ≤ capacity p (nextCoeff C K s) n := by
  have h0 := zero_lt_one.trans_le hp
  have h1 := height_one hp
  unfold capacity nextCoeff
  have he : exp 2 * ((C/p)^s * (K * height p^3 * p^(n+s))) =
      exp 2 * C^s * K * height p^3 * p^n := by
    rw [div_pow,pow_add]
    field_simp
  rw [he,add_mul,add_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem row_probability (hp : 1 ≤ p) (hc : 1 ≤ C) (hk : 0 ≤ K) (n s : ℕ) :
    exp ((1-2) * (capacity p (nextCoeff C K s) n / rowCap p C n)) ≤ exp (-(100*log p)) := by
  have hp' := zero_lt_one.trans_le hp
  have hc' := zero_lt_one.trans_le hc
  have hh := zero_lt_one.trans_le (height_one hp)
  have hb : 0 < rowCap p C n := by unfold rowCap; positivity
  rw [exp_le_exp,show (1:ℝ)-2 = -1 by norm_num,neg_one_mul,neg_le_neg_iff,le_div_iff₀ hb]
  calc
    _ ≤ 100*height p * rowCap p C n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by unfold height; linarith) (by norm_num)) hb.le
    _ = 500*C^2 * height p^3 * p^n := by unfold rowCap; ring
    _ ≤ _ := by
      unfold capacity nextCoeff
      rw [add_mul,add_mul]
      exact le_add_of_nonneg_left (by positivity)

theorem row_union {Z : ℝ} (hp : 1 < p) (hz : Z ≤ (log p)^6) :
    Z*p^32 * exp (-(100*log p)) < 1 := by
  have hp' := zero_lt_one.trans hp
  have hz' := hz.trans (pow_le_pow_left₀ (log_nonneg hp.le) (log_le_self hp'.le) _)
  calc
    _ ≤ p^6*p^32 * exp (-(100*log p)) := by gcongr
    _ = exp (38*log p) * exp (-(100*log p)) := by
      rw [show (38:ℝ)*log p = log (p^38) by rw [log_pow]; norm_num,exp_log (by positivity)]
      ring
    _ < _ := by rw [← exp_add,exp_lt_one_iff]; linarith only [log_pos hp]

variable {J F : Type*} [Field F] [Fintype F]
    {S : Finset J} {W : J → Planes F → ℝ} {D : Tests F} {U : Endo F}

/-- A single family of shifts for the entire family of weights. -/
def BoundAt (S : Finset J) (W : J → Planes F → ℝ) (D : Tests F) (U : Endo F)
    (l n : ℕ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∃ f : Shifts F, PrefixShift f ∧ ∀ j ∈ S, ∀ v,
    mass (W j) (live D f l U v) ≤ capacity (Fintype.card F) K n

def RowBound (S : Finset J) (W : J → Planes F → ℝ) (D : Tests F) (U : Endo F)
    (h : l+s ≤ 16) (n : ℕ) (C : ℝ) : Prop :=
  ∀ j ∈ S, ∀ v T a k, mass (W j) (rowPart h D U v T a k) ≤ rowCap (Fintype.card F) C n

theorem BoundAt.step (hp : 1 < (Fintype.card F : ℝ)) (hc : 1 ≤ C)
    (hs : (S.card : ℝ) ≤ (log (Fintype.card F))^6) (hw : ∀ j ∈ S, WeightBound (W j) C)
    (hd : ∀ i, ((D i).card : ℝ) ≤ C * Fintype.card F)
    (h : l+s ≤ 16) (hr : RowBound S W D U h n C) (hi : BoundAt S W D U l (n+s) K) :
    BoundAt S W D U (l+s) n (nextCoeff C K s) := by
  obtain ⟨hk,f,hf,hf'⟩ := hi
  have hc' := zero_lt_one.trans_le hc
  have hp' := zero_lt_one.trans hp
  have hh := zero_lt_one.trans_le (height_one hp.le)
  let T := S ×ˢ (univ : Finset (Planes F))
  let R := fun j : J × Planes F ↦ fun a k ↦
    mass (W j.1) (rowPart h D U j.2 (live D f l U j.2) a k)
  let z := fun _ : J × Planes F ↦ capacity (Fintype.card F) (nextCoeff C K s) n
  have ht : (T.card : ℝ) * exp (-(100*log (Fintype.card F))) < 1 := by
    rw [card_product,card_univ,plane_card,Nat.cast_mul,Nat.cast_pow]
    exact row_union hp hs
  have hb : 0 < rowCap (Fintype.card F) C n := by unfold rowCap; positivity
  have hR : ∀ j ∈ T, ∀ a k, R j a k ∈ Set.Icc (0 : ℝ) (rowCap (Fintype.card F) C n) := by
    intro j hj a k
    have hj' := (mem_product.mp hj).1
    exact ⟨mass_nonneg (hw _ hj').nonneg _,hr j.1 hj' _ _ _ _⟩
  have hm : ∀ j ∈ T, exp 2 * (∑ a, (∑ k, R j a k) / Fintype.card (Row F s)) ≤ z j := by
    intro j hj
    have hj' := (mem_product.mp hj).1
    refine le_trans ?_ (capacity_mean hp.le C K n s)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (row_mean h hd (hw _ hj').nonneg U j.2 _).trans
      (mul_le_mul_of_nonneg_left (hf' j.1 hj' j.2) (by positivity))
  obtain ⟨g,hg⟩ := uniform_choices R z hb (by norm_num : (0:ℝ) ≤ 2) hR hm
    (fun _ _ ↦ row_probability hp.le hc hk n s) ht
  refine ⟨by unfold nextCoeff; positivity,patch h f g,patch_prefix h hf g,?_⟩
  intro j hj v
  exact (live_le_rows h D f g U v (hw j hj).nonneg).trans
    (hg (j,v) (mk_mem_product hj (mem_univ v))).le

end Erdos66.Remote
