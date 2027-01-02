import Conjectures.AugmentedChowSimplexMinimum.Local

/-!
# The comparison inequality

The linear maps `N_v`, the reduction to words that begin with `d`, and both inequalities of
Theorem A in terms of `cd`-polynomials and Eulerian posets with an atom.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial W Finset

set_option linter.unusedSectionVars false

/-- All coefficients are nonnegative. -/
def PNN (f : ℝ[X]) : Prop := ∀ i, 0 ≤ f.coeff i

/-- All coefficients are nonnegative. -/
def CNN (φ : CD) : Prop := ∀ w, 0 ≤ φ.coeff w

lemma PNN.zero : PNN 0 := fun i => by simp
lemma PNN.add {f g : ℝ[X]} (hf : PNN f) (hg : PNN g) : PNN (f + g) := fun i => by
  rw [coeff_add]; exact add_nonneg (hf i) (hg i)
lemma PNN.sum {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) (h : ∀ i ∈ s, PNN (F i)) : PNN (∑ i ∈ s, F i) :=
  fun i => by rw [finsetSum_coeff]; exact sum_nonneg fun j hj => h j hj i
lemma PNN.mul {f g : ℝ[X]} (hf : PNN f) (hg : PNN g) : PNN (f * g) := fun i => by
  rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)
lemma PNN.tr {f : ℝ[X]} (hf : PNN f) (m : ℕ) : PNN (tr m f) := fun i => by
  rw [coeff_tr]; split_ifs
  · exact hf i
  · exact le_rfl

/-- `N_w(φ) = γ(A_w(φ))`: the coefficient of `t ^ m` is `⟨g_m w, φ⟩`. -/
noncomputable def NN (w : W) (φ : CD) : ℝ[X] := ev (sfx gam w) φ

lemma W.mul_right_cancel {a b v : W} (h : a * v = b * v) : a = b := by
  induction v with
  | one => exact h
  | c v ih => exact ih (by simpa using h)
  | d v ih => exact ih (by simpa using h)

section sfx

variable {N : Type*} [AddCommGroup N] [Module ℝ N]

lemma sfx_cases (B : W → N) (v w : W) :
    (sfx B v w = 0 ∧ ∀ u, w ≠ u * v) ∨ ∃ u, w = u * v ∧ sfx B v w = B u := by
  induction v generalizing w with
  | one => exact Or.inr ⟨w, rfl, sfx_one B w⟩
  | c v ih =>
    cases w with
    | one => exact Or.inl ⟨rfl, fun u h => by simp at h⟩
    | c w =>
      rcases ih w with ⟨h1, h2⟩ | ⟨u, rfl, h⟩
      · exact Or.inl ⟨h1, fun u h => h2 u (by simpa using h)⟩
      · exact Or.inr ⟨u, rfl, h⟩
    | d w => exact Or.inl ⟨rfl, fun u h => by simp at h⟩
  | d v ih =>
    cases w with
    | one => exact Or.inl ⟨rfl, fun u h => by simp at h⟩
    | c w => exact Or.inl ⟨rfl, fun u h => by simp at h⟩
    | d w =>
      rcases ih w with ⟨h1, h2⟩ | ⟨u, rfl, h⟩
      · exact Or.inl ⟨h1, fun u h => h2 u (by simpa using h)⟩
      · exact Or.inr ⟨u, rfl, h⟩

@[simp] lemma sfx_mul_self (B : W → N) (u v : W) : sfx B v (u * v) = B u := by
  induction v with
  | one => simp
  | c v ih => simpa using ih
  | d v ih => simpa using ih

lemma sfx_of_ne (B : W → N) {v w : W} (h : ∀ u, w ≠ u * v) : sfx B v w = 0 := by
  rcases sfx_cases B v w with ⟨h1, -⟩ | ⟨u, h1, -⟩
  · exact h1
  · exact absurd h1 (h u)

lemma sfx_congr {B B' : W → N} (v w : W) (h : ∀ u, u.deg + v.deg = w.deg → B u = B' u) :
    sfx B v w = sfx B' v w := by
  rcases sfx_cases B v w with ⟨h1, h2⟩ | ⟨u, rfl, h1⟩
  · rw [h1, sfx_of_ne B' h2]
  · rw [h1, sfx_mul_self, h u (by simp)]

lemma sfx_deg (B : W → N) {v w : W} (h : w.deg < v.deg) : sfx B v w = 0 :=
  sfx_of_ne B fun u e => by rw [e, deg_mul] at h; omega

lemma sfx_map {N' : Type*} [AddCommGroup N'] [Module ℝ N'] (L : N →ₗ[ℝ] N') (B : W → N) (v w : W) :
    sfx (fun u => L (B u)) v w = L (sfx B v w) := by
  rcases sfx_cases B v w with ⟨h1, h2⟩ | ⟨u, rfl, h1⟩
  · rw [h1, sfx_of_ne _ h2, map_zero]
  · rw [h1, sfx_mul_self]

lemma sfx_mul (B : W → N) (a v w : W) : sfx B (a * v) w = sfx (sfx B a) v w := by
  rcases sfx_cases (sfx B a) v w with ⟨h1, h2⟩ | ⟨u, rfl, h1⟩
  · rw [h1]; exact sfx_of_ne _ fun u e => h2 (u * a) (by rw [e, mul_assoc])
  · rw [h1]
    rcases sfx_cases B a u with ⟨h3, h4⟩ | ⟨u, rfl, h3⟩
    · rw [h3]; refine sfx_of_ne _ fun s e => h4 s ?_
      rw [← mul_assoc] at e; exact W.mul_right_cancel e
    · rw [h3, mul_assoc, sfx_mul_self]

end sfx

lemma NN_mon (w u : W) : NN w (mon u) = sfx gam w u := ev_mon _ _

/-- Values on homogeneous elements are nonnegative if the values on the words are, for a functional
applied to an element with nonnegative coefficients. -/
lemma ev_nonneg {k : ℕ} {φ : CD} (hφ : Hom k φ) (h : CNN φ) (B : W → ℝ[X])
    (hB : ∀ w, w.deg = k → PNN (B w)) : PNN (ev B φ) := by
  rw [hφ.ev_eq, ev_apply]
  intro i
  rw [Finsupp.sum, finsetSum_coeff]
  refine sum_nonneg fun w _ => ?_
  rw [coeff_smul]
  refine mul_nonneg (h w) ?_
  split_ifs with h1
  · exact hB w h1 i
  · simp

/-- The functional `N_w` in the top degree is the coefficient of the word. -/
lemma NN_top {w : W} {φ : CD} (hφ : Hom w.deg φ) : (NN w φ).coeff 0 = φ.coeff w := by
  have h : ∀ u : W, u.deg = w.deg → (lcoeff ℝ 0) (sfx gam w u) = (mon u).coeff w := by
    intro u hu
    rw [lcoeff_apply, mon, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h1
    · subst h1; rw [show sfx gam u u = gam W.one by simpa using sfx_mul_self gam W.one u, gam_one, coeff_one_zero]
    · rw [sfx_of_ne, coeff_zero]
      intro s hs
      rw [hs, deg_mul] at hu
      have : s = W.one := by
        cases s with
        | one => rfl
        | c s => simp at hu
        | d s => simp at hu
      rw [this] at hs; exact h1 (by simpa using hs)
  let L : CD →ₗ[ℝ] ℝ := ev fun u => (mon u).coeff w
  have hL : ∀ φ : CD, φ.coeff w = L φ := fun φ => by
    refine CD.induction (P := fun φ => φ.coeff w = L φ) φ (fun u => (ev_mon (fun u => (mon u).coeff w) u).symm) ?_ ?_
    · intro a b h1 h2
      rw [map_add, ← h1, ← h2, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    · intro a b h1
      rw [map_smul, ← h1, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  rw [hL, NN]
  have := ev_map (lcoeff ℝ 0) (sfx gam w) φ
  rw [lcoeff_apply] at this
  rw [this]
  exact hφ.congr h

lemma coeff_mon (u w : W) : (mon u).coeff w = if u = w then 1 else 0 := by
  rw [mon, MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma CNN_of_NN {k : ℕ} {φ : CD} (hφ : Hom k φ) (h : ∀ w, PNN (NN w φ)) : CNN φ := by
  intro w
  by_cases hw : w.deg = k
  · subst hw; rw [← NN_top hφ]; exact h w 0
  · have h1 : φ.coeff w = 0 := by
      rw [← hφ]
      refine CD.induction (P := fun φ => (ev (fun w => if w.deg = k then mon w else 0) φ).coeff w = 0) φ
        (fun u => ?_) ?_ ?_
      · rw [ev_mon]; split_ifs with h2
        · rw [coeff_mon, ite_eq_right]; rintro rfl; exact hw h2
        · rfl
      · intro a b h1 h2; rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]
      · intro a b h1; rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, h1, smul_zero]
    rw [h1]

/-- The support of `N_w`. -/
lemma Lo_NN {n : ℕ} {φ : CD} (hφ : Hom n φ) (w : W) {i : ℕ} (hi : n < 2 * i + w.deg) :
    (NN w φ).coeff i = 0 := by
  have h1 := ev_map (lcoeff ℝ i) (sfx gam w) φ
  rw [lcoeff_apply] at h1
  rw [NN, h1, hφ.congr (B' := fun _ => (0 : ℝ)) fun u hu => ?_, ev_zero_fun]
  rw [lcoeff_apply]
  rcases sfx_cases gam w u with ⟨h2, -⟩ | ⟨s, rfl, h2⟩
  · rw [h2, coeff_zero]
  · rw [h2]; rw [deg_mul] at hu; exact Lo_gam s i (by omega)

lemma coeff_gam_c (u : W) (i : ℕ) (hi : 2 * i < u.deg) :
    (gam u).coeff i = ((1 - X) * sfx gam (c W.one) u).coeff i := by
  cases u with
  | one => simp at hi
  | c s =>
    rw [deg_c] at hi
    rw [sfx_cc, sfx_one, gam_c, coeff_add, gam_d, coeff_actD, ite_eq_right (by omega), add_zero]
  | d s =>
    rw [deg_d] at hi
    rw [sfx_cd, gam_d, coeff_actD, ite_eq_right (by omega), mul_zero, coeff_zero]

/-- One step of the reduction in Section 6. -/
lemma NN_reduce {n : ℕ} {φ : CD} (hφ : Hom n φ) (w : W) (h : PNN (NN w φ)) : PNN (NN (c W.one * w) φ) := by
  have h1 : ∀ i, 2 * i + w.deg < n → (NN w φ).coeff i = ((1 - X) * NN (c W.one * w) φ).coeff i := by
    intro i hi
    have e1 := ev_map (lcoeff ℝ i) (sfx gam w) φ
    have e2 := ev_map ((lcoeff ℝ i).comp (LinearMap.mulLeft ℝ (1 - X))) (sfx gam (c W.one * w)) φ
    simp only [lcoeff_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply] at e1 e2
    rw [NN, NN, e1, e2]
    refine hφ.congr fun u hu => ?_
    rw [sfx_mul]
    rcases sfx_cases gam w u with ⟨h2, h3⟩ | ⟨s, rfl, h2⟩
    · rw [h2, sfx_of_ne _ h3, mul_zero]
    · rw [sfx_mul_self, sfx_mul_self]; rw [deg_mul] at hu; exact coeff_gam_c s i (by omega)
  have hdeg : (c W.one * w).deg = w.deg + 1 := by rw [deg_mul]; simp [add_comm]
  intro i
  by_cases hi : 2 * i + w.deg < n
  · have : ∀ j, 2 * j + w.deg < n → 0 ≤ (NN (c W.one * w) φ).coeff j := by
      intro j
      induction j with
      | zero => intro hj; rw [← coeff_one_sub_X_mul_zero, ← h1 0 hj]; exact h 0
      | succ j ih =>
        intro hj
        have h2 := h1 (j + 1) hj
        rw [coeff_one_sub_X_mul_succ] at h2
        have h3 := ih (by omega)
        have h4 := h (j + 1)
        linarith
    exact this i hi
  · rw [Lo_NN hφ _ (by omega)]

/-- Every word is a product of a power of `c` and a word that is empty or begins with `d`. -/
lemma W.induction_left {P : W → Prop} (h1 : P W.one) (hd : ∀ w, BeginsD w → P w)
    (hc : ∀ w, P w → P (c W.one * w)) (w : W) : P w := by
  have key : ∀ w : W, w = W.one ∨ BeginsD w ∨ ∃ s, w = c W.one * s ∧ s.deg < w.deg := by
    intro w
    induction w with
    | one => exact Or.inl rfl
    | c w ih =>
      rcases ih with rfl | h | ⟨s, rfl, h⟩
      · exact Or.inr (Or.inr ⟨W.one, rfl, by simp⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨c s, rfl, Nat.succ_lt_succ h⟩)
    | d w ih =>
      rcases ih with rfl | h | ⟨s, rfl, h⟩
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr ⟨d s, rfl, Nat.add_lt_add_right h 2⟩)
  induction hn : w.deg using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    rcases key w with rfl | h | ⟨s, rfl, h⟩
    · exact h1
    · exact hd w h
    · exact hc s (ih _ h s rfl)

/-- The **reduction** in Section 6. -/
lemma NN_reduction {n : ℕ} {φ : CD} (hφ : Hom n φ) (h1 : PNN (ev gam φ))
    (hd : ∀ v, BeginsD v → PNN (NN v φ)) (w : W) : PNN (NN w φ) := by
  refine W.induction_left (P := fun w => PNN (NN w φ)) ?_ hd (fun w => NN_reduce hφ w) w
  rwa [NN, show sfx gam W.one = gam from funext (sfx_one gam)]

lemma NN_one (φ : CD) : NN W.one φ = ev gam φ := by
  rw [NN, show sfx gam W.one = gam from funext (sfx_one gam)]

lemma nuS_ev {N : Type*} [AddCommGroup N] [Module ℝ N] (B : W → W → N) (v : W) (φ : CD) :
    ev (fun w => nuS (fun ω => B ω w) v) φ = nuS (fun ω => ev (B ω) φ) v := by
  refine CD.induction (P := fun φ => ev (fun w => nuS (fun ω => B ω w) v) φ =
    nuS (fun ω => ev (B ω) φ) v) φ (fun u => by simp only [ev_mon]) ?_ ?_
  · intro a b h1 h2; simp only [map_add, nuS_add, h1, h2]
  · intro a b h1; simp only [map_smul, h1]
    exact (nuS_map (a • (LinearMap.id : N →ₗ[ℝ] N)) (fun ω => ev (B ω) b) v).symm

lemma nuS_nonneg (B : W → ℝ[X]) (h : ∀ ω, PNN (B ω)) (v : W) : PNN (nuS B v) := by
  induction v generalizing B with
  | one => exact PNN.zero
  | c v ih =>
    refine (ih _ fun ω => h _).add ?_
    cases v with
    | one => exact PNN.zero
    | c v => exact PNN.zero
    | d v => exact h _
  | d v ih => exact (ih _ fun ω => h _).add (h _)

/-- `N_v(Pyr φ) = N_v(φ) + ∑ ν_ω N_ω(φ)` for a word `v` that begins with `d`. -/
lemma NN_pyr {v : W} (hv : BeginsD v) (φ : CD) :
    NN v (pyrCD φ) = NN v φ + nuS (fun ω => NN ω φ) v := by
  rw [NN, ev_pyrCD, show pyr (sfx gam v) = fun y => sfx (pyr gam) v y + nuS (fun ω => sfx gam ω y) v
    from funext (pyr_sfx gam hv), ev_add_fun, nuS_ev, show pyr gam = gam from funext pyr_gam]
  rfl

/-- The pyramid operation preserves nonnegativity of all the functionals `N_w`. -/
lemma NN_pyr_nonneg {n : ℕ} {φ : CD} (hφ : Hom n φ) (h : ∀ w, PNN (NN w φ)) (w : W) :
    PNN (NN w (pyrCD φ)) := by
  refine NN_reduction hφ.pyr ?_ (fun v hv => ?_) w
  · rw [ev_pyrCD, show pyr gam = gam from funext pyr_gam, ← NN_one]; exact h _
  · rw [NN_pyr hv]; exact (h v).add (nuS_nonneg _ h v)

/-! ### The first inequality -/

lemma NN_mul_of_ge {k : ℕ} {φ : CD} (hφ : Hom k φ) (v e : W) (he : v.deg ≤ e.deg) :
    NN v (φ * mon e) = sfx (act k (ev gam φ)) v e := by
  rw [NN, ev_mul]
  simp only [ev_mon]
  have : ∀ u : W, sfx gam v (u * e) = sfx (fun s => gam (u * s)) v e := by
    intro u
    rcases sfx_cases (fun s => gam (u * s)) v e with ⟨h1, h2⟩ | ⟨s, rfl, h1⟩
    · rw [h1]; refine sfx_of_ne _ fun s hs => ?_
      have key : ∀ (v e s u : W), v.deg ≤ e.deg → u * e = s * v → ∃ t, e = t * v := by
        intro v
        induction v with
        | one => intro e _ _ _ _; exact ⟨e, rfl⟩
        | c v ih =>
          intro e s u h h'
          cases e with
          | one => simp at h
          | c e => obtain ⟨t, rfl⟩ := ih e s u (by simpa using h) (by simpa using h'); exact ⟨t, rfl⟩
          | d e => simp at h'
        | d v ih =>
          intro e s u h h'
          cases e with
          | one => simp at h
          | c e => simp at h'
          | d e => obtain ⟨t, rfl⟩ := ih e s u (by simpa using h) (by simpa using h'); exact ⟨t, rfl⟩
      obtain ⟨t, ht⟩ := key v e s u he hs
      exact h2 t ht
    · rw [h1, ← mul_assoc, sfx_mul_self]
  simp only [this]
  rcases sfx_cases (act k (ev gam φ)) v e with ⟨h1, h2⟩ | ⟨s, rfl, h1⟩
  · rw [h1]; simp only [sfx_of_ne _ h2, ev_zero_fun]
  · rw [h1]
    simp only [sfx_mul_self]
    have := ev_gam_mul hφ (mon s)
    rw [ev_mul, ev_mon] at this
    simpa only [ev_mon] using this

lemma NN_mul_of_lt (φ : CD) {v e : W} (hv : BeginsD v) (he : e.deg < v.deg)
    (h : ∀ v1, BeginsD v1 → v = v1 * e → PNN (NN v1 φ)) : PNN (NN v (φ * mon e)) := by
  rw [NN, ev_mul]
  simp only [ev_mon]
  have key : ∀ (e v : W), BeginsD v → e.deg < v.deg →
      (∃ v1, BeginsD v1 ∧ v = v1 * e) ∨ ∀ u (B : W → ℝ[X]), sfx B v (u * e) = 0 := by
    intro e
    induction e with
    | one => intro v hv _; exact Or.inl ⟨v, hv, rfl⟩
    | c e ih =>
      intro v hv he
      cases v with
      | one => exact hv.elim
      | c v =>
        rcases ih v hv (by simpa using he) with ⟨v1, h1, rfl⟩ | h
        · exact Or.inl ⟨v1, h1, rfl⟩
        · exact Or.inr fun u B => h u B
      | d v => exact Or.inr fun u B => rfl
    | d e ih =>
      intro v hv he
      cases v with
      | one => exact hv.elim
      | c v => exact Or.inr fun u B => rfl
      | d v =>
        have h1 : BeginsD v := by
          rcases hv with rfl | h
          · simp at he
          · exact h
        rcases ih v h1 (by simpa using he) with ⟨v1, h2, rfl⟩ | h
        · exact Or.inl ⟨v1, h2, rfl⟩
        · exact Or.inr fun u B => h u B
  rcases key e v hv he with ⟨v1, h1, h2⟩ | h1
  · have h3 := h v1 h1 h2
    have : ∀ u, sfx gam v (u * e) = sfx gam v1 u := by
      intro u
      rw [h2, sfx_mul, sfx_mul_self]
    simp only [this]; exact h3
  · simp only [h1, ev_zero_fun]; exact PNN.zero

section linear

variable {N : Type*} [AddCommGroup N] [Module ℝ N]

lemma sfx_ev (B : W → W → N) (φ : CD) (v w : W) :
    sfx (fun w => ev (fun u => B u w) φ) v w = ev (fun u => sfx (B u) v w) φ := by
  rcases sfx_cases (fun w => ev (fun u => B u w) φ) v w with ⟨h1, h2⟩ | ⟨s, rfl, h1⟩
  · rw [h1]; simp only [sfx_of_ne _ h2, ev_zero_fun]
  · rw [h1]; simp only [sfx_mul_self]

lemma sfx_act_sum {ι : Type*} (s : Finset ι) (p : ℕ) (F : ι → ℝ[X]) (v w : W) :
    sfx (act p (∑ i ∈ s, F i)) v w = ∑ i ∈ s, sfx (act p (F i)) v w := by
  rcases sfx_cases (act p (∑ i ∈ s, F i)) v w with ⟨h1, h2⟩ | ⟨u, rfl, h1⟩
  · rw [h1]; simp only [sfx_of_ne _ h2, sum_const_zero]
  · rw [h1]; simp only [sfx_mul_self, act_eq_actL, map_sum]

end linear

/-- The nonnegativity of `Y_f(A_ω(φ))`, from Corollary 2(ii). -/
lemma Yf_nonneg {k p : ℕ} {φ : CD} (hφ : Hom k φ) {f : ℝ[X]} (hL : Lo p f) (hf : PNN f) (ω : W)
    (h : PNN (NN ω φ)) : PNN (ev (sfx (Yf p f) ω) φ) := by
  by_cases hk : ω.deg ≤ k
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hk
    let L : ℝ[X] →ₗ[ℝ] ℝ[X] := (tr (p + q)).comp ((LinearMap.mulLeft ℝ (ellf p f)).comp
      (LinearMap.id - hatL q))
    have h1 : ev (sfx (Yf p f) ω) φ = L (NN ω φ) := by
      rw [NN, ev_map]
      refine hφ.congr fun w hw => ?_
      rw [← sfx_map]
      refine sfx_congr _ _ fun u hu => ?_
      rw [(lemma_two hL u).1, hgam, show u.deg = q by omega]
      rfl
    rw [h1]
    exact ellf_mul_nonneg hf (fun i hi => Lo_NN hφ ω (by omega)) h
  · rw [hφ.congr (B' := fun _ => (0 : ℝ[X])) fun w hw => sfx_deg _ (by omega), ev_zero_fun]
    exact PNN.zero

section atom

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α]
variable {r : α → ℕ} (hr : IsEulerian r) (h0 : r ⊥ = 0) {V : α} (hV : r V = 1)
include hr h0 hV

/-- Equation (5.2) summed over an interval. -/
lemma five_two_sum {z y : α} (h1 : V ≤ z) (h2 : z < y) {v : W} (hv : BeginsD v) :
    ∑ x ∈ Ico z y, ev (sfx (act (r x - 1) (tr (r x - 1) (nab r V z * ghat r z x))) v)
        (pyrCD (cdx r x y)) =
      nab r V z * NN v (cdx r z y) +
        nuS (fun ω => ev (sfx (Yf (r z - 1) (nab r V z)) ω) (cdx r z y)) v := by
  have h3 := hr.mono h2
  have h4 := r_pos hr h0 hV h1
  have h5 := congrArg (fun B => ev B (cdx r z y)) (funext (five_two (Lo_nab r V z) hv))
  simp only [ev_add_fun, nuS_ev] at h5
  have h6 : ev (sfx (fun u => nab r V z * gam u) v) (cdx r z y) = nab r V z * NN v (cdx r z y) := by
    rw [show sfx (fun u => nab r V z * gam u) v = fun w => nab r V z * sfx gam v w from
      funext fun w => sfx_map (LinearMap.mulLeft ℝ (nab r V z)) gam v w]
    exact (ev_map (LinearMap.mulLeft ℝ (nab r V z)) _ _).symm
  rw [h6] at h5
  rw [← h5, sum_Ico_eq h2, ghat_self, mul_one, tr_of_Lo (Lo_nab r V z), ev_pyrCD, ← hr.coproduct]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨h7, h8⟩ := mem_Ioo.1 hx
  have h9 := hr.mono h7
  have e1 := funext (act_tr_ev hr h0 hV h7 (r z - 1) (nab r V z))
  have e3 := funext (sfx_ev (fun u => act (r z - 1 + u.deg + 1) (Af (r z - 1) (nab r V z) u))
    (cdx r z x) v)
  have e2 := funext (pyr_ev (fun u => sfx (act (r z - 1 + u.deg + 1) (Af (r z - 1) (nab r V z) u)) v)
    (cdx r z x))
  rw [show r x - 1 = r z - 1 + (r x - r z - 1) + 1 by omega, ev_pyrCD, e1, e3]
  exact (congrArg (fun B => ev B (cdx r x y)) e2).trans (ev_swap _ _ _)

/-- The first inequality of **Theorem A** at the word `1`. -/
theorem first_one (hl : ∀ x, V ≤ x → (locH r V x).natDegree ≤ r x - 1 ∧
      reflect (r x - 1) (locH r V x) = locH r V x ∧ PNN (nab r V x))
    {y : α} (hy : V < y) (hN : ∀ z, V < z → z < y → PNN (ev gam (cdx r z y))) :
    PNN (ev gam (cdx r ⊥ y - pyrCD (cdx r V y))) := by
  have hby := (bot_lt_atom hr h0 hV).trans hy
  rw [map_sub, ev_pyrCD, show pyr gam = gam from funext pyr_gam, ← (toricG_eq_gam hr _ _ hby).1,
    ← (toricG_eq_gam hr _ _ hy).1, three_two hr h0 hV (fun x hx => ⟨(hl x hx).1, (hl x hx).2.1⟩) hy.le,
    sum_Icc_eq hy, nab_atom hr h0 hV, one_mul, toricG_self, mul_one, add_assoc, add_sub_cancel_left]
  refine (hl y hy.le).2.2.add (PNN.sum _ _ fun z hz => ?_)
  obtain ⟨h1, h2⟩ := mem_Ioo.1 hz
  rw [(toricG_eq_gam hr _ _ h2).1]
  exact (hl z h1.le).2.2.mul (hN z h1 h2)

/-- The first inequality of **Theorem A** for words that begin with `d`. -/
theorem first_d (hl : ∀ x, V ≤ x → (locH r V x).natDegree ≤ r x - 1 ∧
      reflect (r x - 1) (locH r V x) = locH r V x ∧ PNN (nab r V x))
    (hD : ∀ x, V < x → ∀ v, BeginsD v → v.deg ≤ r x - 1 → PNN (NN v (Dcl r V x)))
    {y : α} (hy : V < y) (hN : ∀ z, V < z → z < y → ∀ w, PNN (NN w (cdx r z y)))
    {v : W} (hv : BeginsD v) : PNN (NN v (cdx r ⊥ y - pyrCD (cdx r V y))) := by
  classical
  have hD' : ∀ x, V < x → ∀ v, BeginsD v → PNN (NN v (Dcl r V x)) := by
    intro x hx v hv
    by_cases h : v.deg ≤ r x - 1
    · exact hD x hx v hv h
    · intro i; rw [Lo_NN (Hom_Dcl hr h0 hV hx.le) v (by omega)]
  have h1 : cdx r ⊥ y - pyrCD (cdx r V y) = Dcl r V y + ∑ x ∈ Ioo V y, Dcl r V x * pyrCD (cdx r x y) := by
    rw [four_one hr h0 hV hy.le, sum_Icc_eq hy, Dcl_self, one_mul, pyrI_lt r hy, pyrI_self, mul_one,
      sum_congr rfl fun x hx => by rw [pyrI_lt r (mem_Ioo.1 hx).2]]
    abel
  let T : α → α → ℝ[X] := fun z x => ev (sfx (act (r x - 1) (tr (r x - 1) (nab r V z * ghat r z x))) v)
        (pyrCD (cdx r x y))
  have h2 : ∀ x ∈ Ioo V y, PNN (NN v (Dcl r V x * pyrCD (cdx r x y)) - ∑ z ∈ Ioc V x, T z x) := by
    intro x hx
    obtain ⟨h3, h4⟩ := mem_Ioo.1 hx
    have h5 := (Hom_cdx hr h4).pyr
    have h6 := hr.mono h3
    have h7 := hr.mono h4
    rw [show r y - r x - 1 + 1 = r y - r x by omega] at h5
    have h8 : NN v (Dcl r V x * pyrCD (cdx r x y)) =
        ev (fun e => NN v (Dcl r V x * mon e)) (pyrCD (cdx r x y)) := by
      have := ev_map ((ev (sfx gam v)).comp (LinearMap.mulLeft ℝ (Dcl r V x))) mon (pyrCD (cdx r x y))
      rw [ev_mon_eq] at this
      exact this
    by_cases h9 : v.deg ≤ r y - r x
    · have h10 : NN v (Dcl r V x * pyrCD (cdx r x y)) = ∑ z ∈ Ioc V x, T z x := by
        rw [h8, ← ev_sum_fun]
        refine h5.congr fun e he => ?_
        rw [NN_mul_of_ge (Hom_Dcl hr h0 hV h3.le) v e (by omega),
          four_two hr h0 hV (fun x hx => ⟨(hl x hx).1, (hl x hx).2.1⟩) h3.le, ← Ioc_insert_left h3.le,
          sum_insert (by simp), nab_atom hr h0 hV, one_mul, ghat_lt r h3,
          tr_of_Hi ((Hi_hat (Lo_toricG hr h3)).mono (by omega)), zero_add, sfx_act_sum]
      rw [h10, sub_self]; exact PNN.zero
    · have h10 : ∑ z ∈ Ioc V x, T z x = 0 := sum_eq_zero fun z _ => by
        simp only [T]
        rw [h5.congr (B' := fun _ => (0 : ℝ[X])) fun w hw => sfx_deg _ (by omega), ev_zero_fun]
      rw [h10, sub_zero, h8]
      refine ev_nonneg h5 (CNN_of_NN h5 (NN_pyr_nonneg (Hom_cdx hr h4) (hN x h3 h4))) _ fun e he => ?_
      exact NN_mul_of_lt _ hv (by omega) fun v1 h11 _ => hD' x h3 v1 h11
  have h3 : ∑ x ∈ Ioo V y, ∑ z ∈ Ioc V x, T z x = ∑ z ∈ Ioo V y, ∑ x ∈ Ico z y, T z x := by
    refine sum_comm' fun x z => ?_
    simp only [mem_Ico, mem_Ioo, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.2, h.1.2⟩, h.2.1, h.2.2.trans_lt h.1.2⟩,
      fun h => ⟨⟨h.2.1.trans_le h.1.1, h.1.2⟩, h.2.1, h.1.1⟩⟩
  have h4 : NN v (cdx r ⊥ y - pyrCD (cdx r V y)) = NN v (Dcl r V y) +
      (∑ x ∈ Ioo V y, (NN v (Dcl r V x * pyrCD (cdx r x y)) - ∑ z ∈ Ioc V x, T z x) +
        ∑ z ∈ Ioo V y, ∑ x ∈ Ico z y, T z x) := by
    rw [sum_sub_distrib, h3, sub_add_cancel, h1, NN, map_add, map_sum]; rfl
  rw [h4]
  refine (hD' y hy v hv).add ((PNN.sum _ _ h2).add (PNN.sum _ _ fun z hz => ?_))
  obtain ⟨h5, h6⟩ := mem_Ioo.1 hz
  rw [five_two_sum hr h0 hV h5.le h6 hv]
  have h7 := (hl z h5.le).2.2
  exact (h7.mul (hN z h5 h6 v)).add (nuS_nonneg _ (fun ω =>
    Yf_nonneg (Hom_cdx hr h6) (Lo_nab r V z) h7 ω (hN z h5 h6 ω)) v)

end atom

end AugmentedChowSimplexMinimum
