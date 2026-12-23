import Conjectures.EFXAdditiveGoods
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! The floor criterion in LAYERS.md. The proof uses the published line
completion theorem and finite strict comparisons for the zero-entry case.
See THREE-TYPE-FLOOR.md for the source revision and scope. -/

noncomputable section
namespace ThreeTypeFloor
open Finset EFXAdditiveGoods

def X (p : ℝ) : GType → ℝ
  | .A => 1
  | .B => 0
  | .C => p

def Y (q : ℝ) : GType → ℝ
  | .A => 0
  | .B => 1
  | .C => q

variable {G A : Type} [DecidableEq G] [Fintype G]

def atRatio (ty : G → GType) (p q t : ℝ) (g : G) :=
  X p (ty g) + t * Y q (ty g)

def cut (p : ℝ) := (⌊p⌋₊ : ℝ) + 1

def Criterion (p q : ℝ) := p / cut p + q / cut q ≤ 1

lemma gap (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h : Criterion p q) :
    p*q ≤ (cut p - p)*(cut q - q) := by
  have u : 0 < cut p := hp.trans (Nat.lt_floor_add_one p)
  have v : 0 < cut q := hq.trans (Nat.lt_floor_add_one q)
  unfold Criterion at h
  field_simp at h
  nlinarith

omit [DecidableEq G] [Fintype G] in
lemma large_sum (ty : G → GType) (D : Finset G) (c p : ℝ) (hp : 0 < p)
    (L R : GType → ℝ) (hC : R .C = c)
    (hR : ∀ z, 0 ≤ R z) (hL : ∀ z, z ≠ .C → L z = 0 ∨ L z = 1)
    (hD : p < ∑ x ∈ D, L (ty x)) (hD' : ∑ x ∈ D, R (ty x) < c) :
    cut p ≤ ∑ x ∈ D, L (ty x) := by
  classical
  have good (x : G) (hx : x ∈ D) : ty x ≠ .C := by
    intro he
    have := single_le_sum (s := D) (f := fun x => R (ty x)) (fun i _ => hR _) hx
    rw [he,hC] at this
    exact (not_lt_of_ge this) hD'
  have e : (∑ x ∈ D, L (ty x)) = ((D.filter fun x => L (ty x) = 1).card : ℝ) := by
    rw [← sum_boole]
    exact sum_congr rfl fun x hx => by rcases hL (ty x) (good x hx) with h|h <;> simp [h]
  rw [e] at hD ⊢
  unfold cut
  exact_mod_cast Nat.succ_le_of_lt ((Nat.floor_lt hp.le).mpr hD)

omit [DecidableEq G] [Fintype G] in
lemma eval_sum (ty : G → GType) (p q t : ℝ) (S : Finset G) :
    (∑ x ∈ S, atRatio ty p q t x) =
    (∑ x ∈ S, X p (ty x)) + t * ∑ x ∈ S, Y q (ty x) := by
  simp only [atRatio,sum_add_distrib,mul_sum]

lemma impossible {p q l h : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : Criterion p q) (hl : 0 < l) (hlh : l < h)
    (ty : G → GType) (g : G) (D F : Finset G) :
    ¬ Obstructs (atRatio ty p q l) (atRatio ty p q h) g D F := by
  intro obs
  obtain ⟨d₀,d₁,f₀,f₁⟩ := obs.oppCross
  rw [eval_sum] at d₀ d₁ f₀ f₁
  unfold atRatio at d₀ d₁ f₀ f₁
  let r := ∑ x ∈ D, X p (ty x)
  let s := ∑ x ∈ D, Y q (ty x)
  let u := ∑ x ∈ F, X p (ty x)
  let v := ∑ x ∈ F, Y q (ty x)
  have nnX (z : GType) : 0 ≤ X p z := by cases z <;> simp [X,hp.le]
  have nnY (z : GType) : 0 ≤ Y q z := by cases z <;> simp [Y,hq.le]
  have hs : s < Y q (ty g) := by
    by_contra! hh
    have := mul_nonneg (sub_nonneg.mpr hlh.le) (sub_nonneg.mpr hh)
    unfold s at *
    nlinarith only [this,d₀,d₁]
  have hv : X p (ty g) > u := by
    by_contra! hh
    have hd := mul_nonneg (sub_nonneg.mpr hlh.le) (sub_nonneg.mpr hh)
    unfold u at *
    nlinarith only [hd, mul_lt_mul_of_pos_left f₀ (hl.trans hlh), mul_le_mul_of_nonneg_left f₁ hl.le]
  have hg : ty g = .C := by
    have ns : 0 ≤ s := sum_nonneg fun i _ => nnY _
    have nu : 0 ≤ u := sum_nonneg fun i _ => nnX _
    cases he : ty g
    · rw [he] at hs; exact absurd hs (not_lt_of_ge ns)
    · rw [he] at hv; exact absurd hv (not_lt_of_ge nu)
    · rfl
  rw [hg] at hs hv d₀ d₁ f₀ f₁
  change s < q at hs
  change p > u at hv
  change p + l*q ≤ r + l*s at d₀
  change p + h*q ≤ u + h*v at f₁
  have hr : p < r := by
    have hsl := mul_lt_mul_of_pos_left hs hl
    unfold r s at *
    linarith only [hsl,d₀]
  have hv' : q < v := by
    have : 0 < h := hl.trans hlh
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh this.le
    unfold u v at *
    linarith only [hv,this,f₁]
  have rbig : cut p ≤ r := large_sum ty D q p hp (X p) (Y q) rfl nnY
    (by intro z hz; cases z <;> first | exact .inl rfl | exact .inr rfl | contradiction) hr hs
  have vbig : cut q ≤ v := large_sum ty F p q hq (Y q) (X p) rfl nnX
    (by intro z hz; cases z <;> first | exact .inl rfl | exact .inr rfl | contradiction) hv' hv
  obtain ⟨_,_,_,_,_,i,j,hi,hj,hanti,hmono,hD,hF,hij⟩ := obs
  let m := (i+j)/2
  have hdm := hanti (show i < m by unfold m; linarith)
  have hfm := hmono (show m < j by unfold m; linarith)
  dsimp only at hdm hfm
  rw [hD] at hdm
  rw [hF] at hfm
  let t := l + m*(h-l)
  have ht : 0 < t := add_pos_of_pos_of_nonneg hl
    (mul_nonneg (by unfold m; linarith [hi.1]) (by linarith))
  have below (S : Finset G)
      (lt : lineVal (atRatio ty p q l) (atRatio ty p q h) m S -
        ((1-m)*atRatio ty p q l g + m*atRatio ty p q h g) < 0) :
      (∑ x ∈ S, X p (ty x)) + t * (∑ x ∈ S, Y q (ty x)) < p+t*q := by
    rw [lineVal_eq,eval_sum,eval_sum] at lt
    unfold atRatio at lt
    rw [hg] at lt
    change _ - ((1-m)*(p+l*q) + m*(p+h*q)) < 0 at lt
    unfold t
    linarith only [lt]
  have low : cut p - p < t*q := by
    have ns : 0 ≤ ∑ x ∈ D, Y q (ty x) := sum_nonneg fun i _ => nnY _
    unfold r at rbig
    linarith only [below D hdm, mul_nonneg ht.le ns, rbig]
  have high : t*(cut q-q) < p := by
    have nu : 0 ≤ ∑ x ∈ F, X p (ty x) := sum_nonneg fun i _ => nnX _
    unfold v at vbig
    linarith only [below F hfm, nu, mul_le_mul_of_nonneg_left vbig ht.le]
  have hgap : 0 < cut q - q := sub_pos.mpr (Nat.lt_floor_add_one q)
  exact (not_lt_of_ge (gap p q hp hq hc)) (calc
    _ < t*q*(cut q-q) := mul_lt_mul_of_pos_right low hgap
    _ = t*(cut q-q)*q := by ring
    _ < _ := mul_lt_mul_of_pos_right high hq)

variable [Fintype A] [DecidableEq A] [Nonempty A]

def values (ty : G → GType) (p q : ℝ) (α β : A → ℝ) (i : A) (g : G) :=
  α i * X p (ty g) + β i * Y q (ty g)

/-- With positive primitive values every partial EFX allocation can be
completed while preserving or increasing all utilities. -/
theorem positive (ty : G → GType) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : Criterion p q) (α β : A → ℝ) (ha : ∀ i, 0 < α i) (hb : ∀ i, 0 < β i)
    (Z : A → Finset G) (hz : IsPartialAllocation Z) (he : IsEFX (values ty p q α β) Z) :
    ∃ W, IsPartialAllocation W ∧ IsComplete W ∧ IsEFX (values ty p q α β) W ∧
      WeaklyImproves (values ty p q α β) Z W := by
  let r (i : A) := β i / α i
  obtain ⟨i,_,hmin⟩ := univ.exists_min_image r univ_nonempty
  obtain ⟨j,_,hmax⟩ := univ.exists_max_image r univ_nonempty
  let l := r i
  let h := r j + 1
  have hl : 0 < l := div_pos (hb i) (ha i)
  have hlh : l < h := by unfold l h; linarith [hmax i (mem_univ i)]
  let t (k : A) := (r k - l)/(h-l)
  have ht (k : A) : t k ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr (hmin k (mem_univ _))) (sub_nonneg.mpr hlh.le),
      (div_le_one (sub_pos.mpr hlh)).mpr ?_⟩
    unfold h
    linarith [hmax k (mem_univ k)]
  have nn (x : ℝ) (hx : 0 < x) (g : G) : 0 ≤ atRatio ty p q x g := by
    unfold atRatio
    cases ty g <;> simp only [X,Y] <;> positivity
  have eq (k : A) (g : G) : values ty p q α β k g =
      α k * ((1 - t k) * atRatio ty p q l g + t k * atRatio ty p q h g) := by
    have hk := ha k
    have hne := sub_pos.mpr hlh
    unfold values atRatio
    have ht' : t k * (h-l) = β k / α k - l := div_mul_cancel₀ _ hne.ne'
    have ht'' : α k * (l + t k * (h-l)) = β k := by
      rw [ht', add_sub_cancel, mul_div_cancel₀ _ hk.ne']
    linear_combination -Y q (ty g) * ht''
  exact exists_complete_efx_weaklyImproving_of_no_obstruction _ _ (nn _ hl)
    (nn _ (hl.trans hlh)) α t (fun k => (ha k).le) ht _ eq
    (impossible hp hq hc hl hlh ty) Z hz he

/-- Small perturbations preserve all strict comparisons in a finite list. -/
private lemma stable {T : Type} [Fintype T] [Nonempty T] (u v : T → ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ x, u x + e * v x ≤ 0 → u x ≤ 0 := by
  let b (x : T) := if 0 < u x then u x / (|v x| + 1) else 1
  have pos (x : T) : 0 < b x := by
    unfold b
    split <;> positivity
  obtain ⟨y,_,hy⟩ := univ.exists_min_image b univ_nonempty
  refine ⟨b y,pos y,fun x h => ?_⟩
  by_contra! hx
  have e := hy x (mem_univ _)
  have e' : b y ≤ u x / (|v x| + 1) := by simpa only [b,ite_eq_left hx] using e
  have bound := (le_div_iff₀ (by positivity : 0 < |v x| + 1)).mp e'
  nlinarith only [bound,h,pos y,mul_le_mul_of_nonneg_left (neg_le_abs (v x)) (pos y).le]

/-- Existence covers zero entries and zero rows as well. -/
theorem nonnegative (ty : G → GType) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : Criterion p q) (α β : A → ℝ) (ha : ∀ i, 0 ≤ α i) (hb : ∀ i, 0 ≤ β i) :
    ∃ W, IsPartialAllocation W ∧ IsComplete W ∧ IsEFX (values ty p q α β) W := by
  let v := values ty p q α β
  let u := values ty p q (fun _ : A => 1) (fun _ => 1)
  let diff (V : A → G → ℝ) (x : A × Finset G × Finset G) :=
    val V x.1 x.2.1 - val V x.1 x.2.2
  obtain ⟨e,he,transfer⟩ := stable (diff v) (diff u)
  let w := values ty p q (fun i => α i + e) (fun i => β i + e)
  have pert (i : A) (S : Finset G) : val w i S = val v i S + e * val u i S := by
    unfold EFXAdditiveGoods.val
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by unfold w u v values; ring)
  have hempty : IsEFX w (fun _ => ∅) := by
    intro i j h hh
    exact False.elim (notMem_empty h hh)
  obtain ⟨W,hW,hw,hef,_⟩ := positive ty hp hq hc (fun i => α i + e)
    (fun i => β i + e) (fun i => by linarith [ha i]) (fun i => by linarith [hb i])
    (fun _ => ∅) (by intro i j _; simp) hempty
  refine ⟨W,hW,hw,fun i j g hg => ?_⟩
  have le : val w i (W j \ {g}) ≤ val w i (W i) := hef i j g hg
  rw [pert,pert] at le
  apply sub_nonpos.mp
  apply transfer (i,W j \ {g}, W i)
  dsimp only [diff]
  linarith

#print axioms positive
#print axioms nonnegative

end ThreeTypeFloor
