import Conjectures.Erdos176Labels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
Sign a finite family of words by independent fair signs, one per
letter. This is a sum over finite functions, with no probability space
or measurability hypotheses.
-/
namespace E176
noncomputable section
open Finset Real
open scoped Classical

variable {α : Type} {B : ℕ}

def Sparse (w : Fin B → α) : Prop :=
  ∀ i j k, i < j → j < k → w j = w i → w k = w i → False

def sign (b : Bool) : ℝ := if b then 1 else -1

def disc (w : Fin B → α) (σ : α → Bool) : ℝ := ∑ i, sign (σ (w i))

theorem two {w : Fin B → α} (h : Sparse w) (x : α) :
    (univ.filter fun i => w i = x).card ≤ 2 := by
  let S := univ.filter fun i => w i = x
  by_cases hS : S.Nonempty
  · have sub : S ⊆ {S.min' hS, S.max' hS} := by
      intro j hj
      by_contra hh
      simp only [mem_insert, mem_singleton, not_or] at hh
      exact h _ _ _ (lt_of_le_of_ne (S.min'_le j hj) (Ne.symm hh.1))
        (lt_of_le_of_ne (S.le_max' j hj) hh.2)
        ((mem_filter.mp hj).2.trans (mem_filter.mp (S.min'_mem hS)).2.symm)
        ((mem_filter.mp (S.max'_mem hS)).2.trans (mem_filter.mp (S.min'_mem hS)).2.symm)
    exact (card_le_card sub).trans card_le_two
  change S.card ≤ 2
  simp [not_nonempty_iff_eq_empty.mp hS]

private theorem moment [Fintype α] {w : Fin B → α} (h : Sparse w) (t : ℝ) :
    (∑ σ : α → Bool, exp (t * disc w σ)) ≤
      (2:ℝ)^(Fintype.card α) * exp (t^2 * B) := by
  let m := fun x => ((univ.filter fun i => w i = x).card : ℝ)
  have ht : (∑ x, m x) = B := by
    simpa [m] using sum_fiberwise univ w (fun _ => (1:ℝ))
  have hf (σ : α → Bool) : (∑ x, m x * sign (σ x)) = disc w σ := by
    simpa [m, disc] using sum_fiberwise_of_maps_to' (s:=univ) (t:=univ)
      (g:=w) (fun _ _ => mem_univ _) (fun x => sign (σ x))
  have hs : (∑ x, (t*m x)^2/2) ≤ t^2*B := by
    rw [← ht, mul_sum]
    refine sum_le_sum (fun x _ => ?_)
    have hu : m x ≤ 2 := by unfold m; exact_mod_cast two h x
    have hm : 0 ≤ m x := Nat.cast_nonneg _
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (show m x^2 ≤ 2*m x by nlinarith) (sq_nonneg t)]
  let f := fun x b => exp (t * (m x * sign b))
  calc
    _ = ∑ σ : α → Bool, ∏ x, f x (σ x) := by
      refine sum_congr rfl (fun σ _ => ?_)
      rw [← hf σ, mul_sum, exp_sum]
    _ = ∏ x, ∑ b, f x b := (Fintype.prod_sum f).symm
    _ ≤ ∏ x, 2 * exp ((t*m x)^2/2) := by
      refine Finset.prod_le_prod₀ (fun x _ => sum_nonneg (fun _ _ => (exp_pos _).le)) (fun x _ => ?_)
      rw [Fintype.sum_bool]
      simp only [f, sign, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_neg]
      have hc := cosh_le_exp_half_sq (t*m x)
      rw [cosh_eq] at hc
      linarith
    _ = 2^(Fintype.card α) * exp (∑ x, (t*m x)^2/2) := by
      rw [prod_mul_distrib, prod_const, card_univ, exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hs) (by positivity)

private theorem signed [Fintype α] (W : Finset (Fin B → α)) (h : ∀ w ∈ W, Sparse w)
    {ε : ℝ} (he : 0 < ε) (hw : 2*(W.card:ℝ) < exp (ε^2*B/4)) :
    ∃ σ : α → Bool, ∀ w ∈ W, |disc w σ| < ε*B := by
  let t := ε/2
  let E := exp (t^2 * B)
  let N := (2:ℝ)^(Fintype.card α)
  let f := fun (σ : α → Bool) (w : Fin B → α) => exp (t*disc w σ) + exp ((-t)*disc w σ)
  have hb (w) (hW : w ∈ W) : (∑ σ, f σ w) ≤ N*E + N*E := by
    unfold f
    rw [sum_add_distrib]
    apply add_le_add (moment (h w hW) t)
    simpa only [neg_sq] using moment (h w hW) (-t)
  have hE : 2*(W.card:ℝ) < E := by unfold E t; rw [show (ε/2)^2*B = ε^2*B/4 by ring]; exact hw
  have hs : (∑ σ : α → Bool, ∑ w ∈ W, f σ w) < ∑ _ : α → Bool, exp (t * (ε*B)) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ W, (N*E + N*E) := sum_le_sum hb
      _ = 2 * W.card * (N*E) := by rw [sum_const, nsmul_eq_mul]; ring
      _ < E * (N*E) := mul_lt_mul_of_pos_right hE (by unfold N E; positivity)
      _ = N * exp (t*(ε*B)) := by
        rw [mul_left_comm, show t*(ε*B) = t^2*B + t^2*B by unfold t; ring, exp_add]
      _ = _ := by simp [N]
  obtain ⟨σ,_,hσ⟩ := exists_lt_of_sum_lt hs
  refine ⟨σ, fun w hw => ?_⟩
  have hl := lt_of_le_of_lt (single_le_sum (f:=f σ)
    (fun _ _ => add_nonneg (exp_pos _).le (exp_pos _).le) hw) hσ
  unfold f at hl
  have ht : 0 < t := half_pos he
  rw [abs_lt]
  constructor
  · have hh := exp_lt_exp.mp (lt_of_le_of_lt (le_add_of_nonneg_left (exp_pos _).le) hl)
    exact lt_of_mul_lt_mul_left (a:=t) (by linarith) ht.le
  exact lt_of_mul_lt_mul_left
    (exp_lt_exp.mp (lt_of_le_of_lt (le_add_of_nonneg_right (exp_pos _).le) hl)) ht.le

theorem signing (W : Finset (Fin B → α)) (h : ∀ w ∈ W, Sparse w)
    {ε : ℝ} (he : 0 < ε) (hw : 2*(W.card:ℝ) < exp (ε^2*B/4)) :
    ∃ σ : α → Bool, ∀ w ∈ W, |disc w σ| < ε*B := by
  let T := W.biUnion fun w => univ.image w
  have ht (w : W) (i : Fin B) : w.val i ∈ T :=
    mem_biUnion.mpr ⟨_, w.property, mem_image_of_mem _ (mem_univ _)⟩
  let g := fun w : W => fun i : Fin B => (⟨w.val i, ht w i⟩ : T)
  let M := univ.image g
  have hn : M.card ≤ W.card := card_image_le.trans (by simp)
  have hm : ∀ w ∈ M, Sparse w := by
    intro w hw
    obtain ⟨v, _, rfl⟩ := mem_image.mp hw
    exact fun i j k hij hjk hj hk => h v.val v.property i j k hij hjk
      (congrArg Subtype.val hj) (congrArg Subtype.val hk)
  obtain ⟨τ,hτ⟩ := signed M hm he (lt_of_le_of_lt (by gcongr) hw)
  let σ := fun x => if hx : x ∈ T then τ ⟨x,hx⟩ else false
  refine ⟨σ, fun w hw => ?_⟩
  let v : W := ⟨w,hw⟩
  have heq : disc w σ = disc (g v) τ := by
    refine sum_congr rfl fun i _ => ?_
    have hwi : w i ∈ T := ht v i
    simp only [σ, dite_eq_left hwi]
    rfl
  rw [heq]
  exact hτ _ (mem_image_of_mem g (mem_univ v))

end
end E176
