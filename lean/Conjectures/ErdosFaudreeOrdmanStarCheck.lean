import Conjectures.ErdosFaudreeOrdmanStarPayment

/-! Exact dual certificates for unary rows and for groups of chords.
For a group, the two coefficients of the residuals are decreased
independently. Since both residuals are nonnegative, one certificate
then proves all the specified chord inequalities. -/

namespace ErdosFaudreeOrdmanRectangle.Star
open Lift Finset
noncomputable section

abbrev Solution := ℕ × ℕ × List (ℕ × Rule)
abbrev Group := ℕ × ℕ × ℕ × Solution

def combine (B : Box) (t : Pattern) (g : ℕ) : List (ℕ × Rule) → Form
  | [] => const 0
  | (k,r)::cs => add (mul k (rule B t g r)) (combine B t g cs)

def verify (B : Box) (t : Pattern) (g : ℕ) (f : Form) (s : Solution) :=
  check f (combine B t g s.2.2) s.1 s.2.1

def deficit (B : Box) (i : ℕ) :=
  sub (mul B.den (row B i)) (const (B.num*B.total))

def unary (B : Box) (t : Pattern) (s : Solution) :=
  verify B t 0 (deficit B (first B.q t)) s

def objective (B : Box) (t : Pattern) (g : ℕ) (low : Bool) (x y d : ℕ) :=
  let f := add (mul x (deficit B (first B.q t))) (mul y (deficit B (last B.q t)))
  let k := B.den*d*B.theta
  if low then add (mul (2*scale) f) (mul k (sub (const scale) (const g)))
  else add f (mul k (var 1))

def covers (a : Group) (c : ℕ × ℕ × ℕ) : Bool :=
  0 < a.2.2.1 && a.1*c.2.2 ≤ c.1*a.2.2.1 && a.2.1*c.2.2 ≤ c.2.1*a.2.2.1

def group (B : Box) (t : Pattern) (g : ℕ) (low : Bool) (s : List Group) : Bool :=
  (s.all fun a => verify B t g (objective B t g low a.1 a.2.1 a.2.2.1) a.2.2.2) &&
    (chords.all fun c => s.any fun a => covers a c)

variable {B : Box} {Y : Mask B.q → Mask B.q → ℝ} {g : ℕ}
    {t : Pattern} {e : Fin B.q ≃ Fin B.q} {w : ℝ}

private theorem verified {f : Form} {s : Solution} {z : ℝ}
    (h : Dual (masks B.q) Y) (a : Inputs B Y)
    (hw : Aux g (clipped Y (mask t e (first B.q t)) (mask t e (last B.q t))) w)
    (hc : verify B t g f s) (ev : Eval (values Y t e w) f z) : z ≤ 0 := by
  have good (cs : List (ℕ × Rule)) : Valid (values Y t e w) (combine B t g cs) := by
    induction cs with
    | nil => exact (Eval.const rfl 0).valid (by simp)
    | cons p cs ih => exact ((valid_rule h a hw p.2).mul p.1).add ih
  exact sound rfl ev (good _) hc

private theorem deficit_eval (h : Dual (masks B.q) Y) (hd : 0 < B.den) (i : ℕ) :
    Eval (values Y t e w) (deficit B i) (-(B.den:ℝ) * residual B Y (mask t e i)) := by
  have l : 0 < (B.den:ℝ) := by exact_mod_cast hd
  have eq : -(B.den:ℝ) * residual B Y (mask t e i) =
      B.den * response B Y (mask t e i) - ((B.num*B.total:ℕ):ℝ) := by
    rw [residual,Box.target,Nat.cast_mul]
    field_simp
    ring
  rw [eq]
  exact ((eval_row h i).mul B.den).sub (Eval.const rfl _)

theorem nonnegative {s : Solution} (h : Dual (masks B.q) Y) (a : Inputs B Y)
    (hd : 0 < B.den) (i : Mask B.q) (hc : unary B ⟨i.card,0,0⟩ s) : 0 ≤ residual B Y i := by
  let t : Pattern := ⟨i.card,0,0⟩
  obtain ⟨e,h₁,h₂⟩ := pair_first_last i ∅
  simp only [inter_empty,card_empty] at h₁ h₂
  have he : clipped Y i ∅ = 0 := by
    apply h.clipped_zero
    simp [meet,masks]
  have hw : Aux 0 (clipped Y (mask t e (first B.q t)) (mask t e (last B.q t))) 0 := by
    rw [← h₁,← h₂,he]
    constructor <;> simp
  have hv := verified h a hw hc (deficit_eval h hd (first B.q t))
  rw [← h₁] at hv
  exact nonneg_of_mul_nonneg_right (by linarith only [hv] :
    0 ≤ (B.den:ℝ)*residual B Y i) (by exact_mod_cast hd)

private theorem direction (h : Dual (masks B.q) Y) (a : Inputs B Y) (hd : 0 < B.den)
    (hw : Aux g (clipped Y (mask t e (first B.q t)) (mask t e (last B.q t))) w)
    {low : Bool} {s : Solution} {x y d : ℕ}
    (hc : verify B t g (objective B t g low x y d) s) :
    (d:ℝ) * (B.theta * (if low then ((1-(g:ℝ)/10^8)/2) else w)) ≤
      x * residual B Y (mask t e (first B.q t)) + y * residual B Y (mask t e (last B.q t)) := by
  have l : 0 < (B.den:ℝ) := by exact_mod_cast hd
  have ev := ((deficit_eval (t:=t) (e:=e) (w:=w) h hd (first B.q t)).mul x).add
    ((deficit_eval h hd (last B.q t)).mul y)
  have cv := Eval.const (x:=values Y t e w) rfl
  apply le_of_mul_le_mul_left _ l
  cases low
  · have hv := verified h a hw hc (ev.add ((Eval.var _ 1).mul (B.den*d*B.theta)))
    simp only [ite_false,values,Nat.cast_mul,Bool.false_eq_true] at hv ⊢
    linarith only [hv]
  have hv := verified h a hw hc ((ev.mul (2*scale)).add
    (((cv scale).sub (cv g)).mul (B.den*d*B.theta)))
  norm_num [scale] at hv ⊢
  linarith only [hv]

private theorem by_chords {s : List Group} {r u v : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hc : chords.all fun c => s.any fun a => covers a c)
    (hp : ∀ a ∈ s, (a.2.2.1:ℝ)*v ≤ a.1*r + a.2.1*u) :
    v ≤ halfSum r u := by
  apply chord_bound _ _ _ hr hu
  intro c hm
  obtain ⟨a,ha,hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc c hm)
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at hk
  have dx : (a.1:ℝ)*c.2.2 ≤ c.1*a.2.2.1 := by exact_mod_cast hk.1.2
  have dy : (a.2.1:ℝ)*c.2.2 ≤ c.2.1*a.2.2.1 := by exact_mod_cast hk.2
  apply le_of_mul_le_mul_left _ (show 0 < (a.2.2.1:ℝ) by exact_mod_cast hk.1.1)
  linarith only [mul_le_mul_of_nonneg_left (hp a ha) (Nat.cast_nonneg (α:=ℝ) c.2.2),
    mul_le_mul_of_nonneg_right dx hr,mul_le_mul_of_nonneg_right dy hu]

theorem paid {low : Bool} {s : List Group} (h : Dual (masks B.q) Y) (a : Inputs B Y)
    (hd : 0 < B.den) (i j : Mask B.q) (hi : 0 ≤ residual B Y i) (hj : 0 ≤ residual B Y j)
    (hp : 0 < Y i j) (hc : group B ⟨i.card,j.card,(i∩j).card⟩ g low s) :
    (B.theta:ℝ) * (if low then ((1-(g:ℝ)/10^8)/2) else benchmark g (Y i j)) ≤
      halfSum (residual B Y i) (residual B Y j) := by
  let t : Pattern := ⟨i.card,j.card,(i∩j).card⟩
  obtain ⟨e,h₁,h₂⟩ := pair_first_last i j
  have hw : Aux g (clipped Y (mask t e (first B.q t)) (mask t e (last B.q t)))
      (benchmark g (Y i j)) := by
    rw [← h₁,← h₂,clipped,max_eq_right (by linarith)]
    exact aux_benchmark _ hp.le
  obtain ⟨checks,all⟩ := (Bool.and_eq_true _ _).mp hc
  apply by_chords hi hj all
  intro b hb
  have he := direction h a hd hw (List.all_eq_true.mp checks b hb)
  rw [← h₁,← h₂] at he
  exact he

end
end ErdosFaudreeOrdmanRectangle.Star
