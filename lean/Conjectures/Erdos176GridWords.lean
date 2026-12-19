import Conjectures.Erdos176Gram

/-!
# Arbitrary-length words on a rounded grid

A carry record, a coordinate record and a Gram record suffice.
Their logarithmic costs are all proportional to D² times the logarithm
of the scale times the word length.
-/

namespace E176.Grid
open Finset Module
open scoped Classical
noncomputable section

variable {B D m : ℕ} (w : Coeff m) (a : Input → ℤ) (θ : Fin D → ℝ)

private theorem test_bounds (hb : 10 ≤ B) (hdb : D ≤ B) (hw : Fits w) (p : Test m D) :
    |tests w (trace w a θ B) p (coeffs a θ B)| ≤ (K (size B m):ℝ) := by
  obtain ⟨i,j,e⟩ := p
  rw [eval]
  let N := size B m
  obtain ⟨hn,hb',hm⟩ := size_basic hb m
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ size B m by omega)
  have hg (k l : Input) :
      ((w i k:ℝ) * w i l) * Int.fract (gram a θ B j e k l) ≤ (N:ℝ)^2 := by
    refine (mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le).trans ?_
    have H (r : Input) : (w i r:ℝ) ≤ N := by
      exact_mod_cast (hw i r).trans (show m+1 ≤ size B m by omega)
    rw [sq]
    exact mul_le_mul (H _) (H _) (by positivity) (by positivity)
  have hg₀ (k l : Input) : 0 ≤ ((w i k:ℝ) * w i l) * Int.fract (gram a θ B j e k l) :=
    mul_nonneg (by positivity) (Int.fract_nonneg _)
  have ht (r : Fin D) :
      0 ≤ ((trace w a θ B (i,j,r)).1:ℝ) * lineVal w a θ B i (level e) r ∧
      ((trace w a θ B (i,j,r)).1:ℝ) * lineVal w a θ B i (level e) r ≤ (N:ℝ)^2 := by
    obtain ⟨h₀,h₁⟩ := line_bounds w a θ hb hw i j.val r
    obtain ⟨h₂,h₃⟩ := line_bounds w a θ hb hw i (level e) r
    have h₄ : 0 ≤ ((trace w a θ B (i,j,r)).1:ℝ) := by
      exact_mod_cast (show 0 ≤ (trace w a θ B (i,j,r)).1 from Int.floor_nonneg.mpr h₀)
    rw [sq]
    exact ⟨mul_nonneg h₄ h₂,mul_le_mul ((Int.floor_le _).trans h₁) h₃ h₂ (by positivity)⟩
  let A := ∑ k, ∑ l, ((w i k:ℝ) * w i l) * Int.fract (gram a θ B j e k l)
  let C := ∑ r, ((trace w a θ B (i,j,r)).1:ℝ) * lineVal w a θ B i (level e) r
  have ha : 0 ≤ A := sum_nonneg fun k _ => sum_nonneg fun l _ => hg₀ k l
  have hc : 0 ≤ C := sum_nonneg fun r _ => (ht r).1
  have ha' : A ≤ 9 * (N:ℝ)^3 := by
    calc
      _ ≤ ∑ _ : Input, ∑ _ : Input, (N:ℝ)^2 :=
        sum_le_sum (fun k _ => sum_le_sum (fun l _ => hg k l))
      _ = 9 * (N:ℝ)^2 := by simp [Input]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) (by norm_num)
  have hc' : C ≤ (N:ℝ)^3 := by
    calc
      _ ≤ ∑ _ : Fin D, (N:ℝ)^2 := sum_le_sum fun r _ => (ht r).2
      _ = (D:ℝ)*N^2 := by simp
      _ ≤ (N:ℝ)*N^2 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast hdb.trans hb') (by positivity)
      _ = _ := by ring
  change |A-2*C| ≤ ((16*N^3:ℕ):ℝ)
  push_cast
  rw [abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ (N:ℝ)^3 by positivity]

private def unpack (T : Track m D) (f : Test m D → ℤ × ℤ) : Fin m → Label D :=
  fun i => (fun p => (T (i,p)).2,
    fun p => if p.1.val ≤ level p.2 then (f (i,p)).2 else 0)

private theorem recover (B : ℕ) :
    unpack (trace w a θ B)
      (fun p => readout B (tests w (trace w a θ B) p (coeffs a θ B))) =
        (fun i => lab B θ (value w a i)) := by
  funext i
  apply Prod.ext
  · funext p
    simp only [unpack,trace,readout,lab,along]
  funext p
  simp only [unpack,lab,readout]
  split
  · next h => rw [(test_correct w a θ i p.1 p.2 h).frac]
  rfl

theorem listed (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) (hw : Fits w) :
    ∃ W : Finset (Fin m → Label D), W.card ≤ size B m ^ (1210*D^2) ∧
      ∀ a, (fun i => lab B θ (value w a i)) ∈ W := by
  let N := size B m
  obtain ⟨hn,hb',hm⟩ := size_basic hb m
  have hd' : D ≤ N := hdb.trans hb'
  have hm' : m ≤ N := by unfold N; omega
  have hn' : Fintype.card (Test m D) ≤ 2 * size B m ^ 3 := by
    simp only [Test,Obs,Scale,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    calc
      _ ≤ N * (N*(N+N)) := by gcongr
      _ = 2*N^3 := by ring
  have hr : Fintype.card (Params D) ≤ 10*(2*D)^2 := by
    simp only [Params,Input,Obs,Scale,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    nlinarith
  obtain ⟨W,hW,h⟩ := track_list w θ hb hd hdb hw
  choose V hV hv using fun T : Track m D =>
    coarse hb (show 0 < 2*D by omega) hn' hr (tests w T)
  refine ⟨W.biUnion (fun T => (V T).image (unpack T)),?_,fun a => ?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ W, budget (size B m) (2*D) := sum_le_sum fun T _ => card_image_le.trans (hV T)
      _ = W.card * budget (size B m) (2*D) := by simp
      _ ≤ budget (size B m) D * budget (size B m) (2*D) := Nat.mul_le_mul_right _ hW
      _ = _ := by rw [budget,budget,← pow_add]; ring
  exact mem_biUnion.mpr ⟨_, h a, mem_image.mpr
    ⟨_, hv _ (coeffs a θ B) (test_bounds w a θ hb hdb hw), recover w a θ B⟩⟩

theorem words (g : Grid B D) (m : ℕ) :
    ∃ W : Finset (Fin m → Label D), W.card ≤ size B m ^ (1452*D^2) ∧
      ∀ (a : ℤ) (d : ℕ), (fun i : Fin m => g.mark (pt a d i.val)) ∈ W := by
  obtain ⟨W,hW,hF,h⟩ := g.carry_list m
  have h' (w : Coeff m) : ∃ V : Finset (Fin m → Label D),
      V.card ≤ size B m ^ (1210*D^2) ∧
      (w ∈ W → ∀ a, (fun i => lab B g.coeff (value w a i)) ∈ V) := by
    by_cases he : w ∈ W
    · obtain ⟨V,hV,hv⟩ := listed w g.coeff g.hb (by have := g.hd; omega) g.hdb (hF w he)
      exact ⟨V,hV,fun _ => hv⟩
    exact ⟨∅,by simp,fun h => False.elim (he h)⟩
  choose V hV hv using h'
  refine ⟨W.biUnion V,?_,fun a d => ?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ W, size B m ^ (1210*D^2) := sum_le_sum fun w _ => hV w
      _ = W.card * size B m ^ (1210*D^2) := by simp
      _ ≤ budget (size B m) D * size B m ^ (1210*D^2) := Nat.mul_le_mul_right _ hW
      _ = _ := by rw [budget,← pow_add]; ring
  refine mem_biUnion.mpr ⟨_,h a d,?_⟩
  have hp := hv _ (h a d) (fun k => if k = 0 then g.idx a else if k = 1 then g.idx d else 1)
  simpa only [values,mark] using hp

end
end E176.Grid
