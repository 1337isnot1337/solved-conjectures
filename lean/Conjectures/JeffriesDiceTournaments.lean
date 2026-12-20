import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Sign.Defs

/-!
# Jeffries dice tournaments: prescribed signs for every roll count

Formalization of the finite construction in
`results/jeffries-dice-tournaments/proof.md`.

Main results (namespace `JeffriesDiceTournaments`):

* `exists_dice_sign_pattern`: for all `n m` and every antisymmetric prescription
  `σ : Fin n → Fin n → ℕ → SignType`, there are `n` fair dice `D i : Fin F → ℕ` with a common
  number `F > 0` of faces and positive labels such that for every `1 ≤ t ≤ m` the margin
  `Pr(S_i(t) > S_j(t)) - Pr(S_i(t) < S_j(t))` has sign `σ i j t`, and a prescribed win has
  probability `> 1/2`.
* `exists_dice_exact_margins`: every sufficiently small antisymmetric rational array of margins
  is realized exactly, with all draw probabilities below any prescribed `δ > 0`.

Probabilities are normalized counts over `(Fin t → Fin F) × (Fin t → Fin F)`; there is no
measure theory. The proof works with rational laws in the group ring `ℚ[ℤ]` and uses a
component-wise lexicographic variant of the paper's construction: one five-coordinate component
per (roll count, pair), combined by base-`Q` digits, followed by a triangular solve.

The recurrence theorem of `ties.md` (infinitely many ties force symmetry) is not formalized.
-/

set_option linter.unusedSectionVars false

namespace JeffriesDiceTournaments
open AddMonoidAlgebra Finset

variable {G : Type*} [AddCommGroup G]

noncomputable def lam (s : G → ℚ) : AddMonoidAlgebra ℚ G →ₗ[ℚ] ℚ where
  toFun x := x.coeff.sum (fun v c => c * s v)
  map_add' x y := by
    rw [coeff_add]; exact Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_mul _ _ _)
  map_smul' c x := by
    simp only [coeff_smul, RingHom.id_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]
    simp [mul_assoc]

theorem lam_apply (s : G → ℚ) (x : AddMonoidAlgebra ℚ G) :
    lam s x = x.coeff.sum (fun v c => c * s v) := rfl

theorem lam_single (s : G → ℚ) (v : G) (c : ℚ) : lam s (single v c) = c * s v := by
  rw [lam_apply, coeff_single, Finsupp.sum_single_index (by simp)]

theorem lam_mapDomain {H : Type*} [AddCommGroup H] (s : H → ℚ) (f : G → H)
    (x : AddMonoidAlgebra ℚ G) : lam s (mapDomain f x) = lam (s ∘ f) x := by
  rw [lam_apply, lam_apply, coeff_mapDomain, Finsupp.sum_mapDomain_index (by simp)
    (fun _ _ _ => add_mul _ _ _)]
  rfl

theorem lam_congr {s s' : G → ℚ} {x : AddMonoidAlgebra ℚ G}
    (h : ∀ v ∈ x.coeff.support, s v = s' v) : lam s x = lam s' x := by
  rw [lam_apply, lam_apply]; exact Finsupp.sum_congr (fun v hv => by rw [h v hv])

theorem lam_add_fun (s s' : G → ℚ) (x : AddMonoidAlgebra ℚ G) :
    lam (s + s') x = lam s x + lam s' x := by
  rw [lam_apply, lam_apply, lam_apply, ← Finsupp.sum_add]
  exact Finsupp.sum_congr (fun v _ => by simp [mul_add])

theorem lam_neg_fun (s : G → ℚ) (x : AddMonoidAlgebra ℚ G) :
    lam (fun v => - s v) x = - lam s x := by
  rw [lam_apply, lam_apply, ← Finsupp.sum_neg]
  exact Finsupp.sum_congr (fun v _ => by ring)

/-- Expansion of an element as a finite sum of monomials. -/
theorem eq_sum_single (x : AddMonoidAlgebra ℚ G) :
    x = ∑ v ∈ x.coeff.support, single v (x.coeff v) := (sum_coeff_single x).symm

/-- An involution `φ` fixing `x` and negating `s` kills `lam s x`. -/
theorem lam_eq_zero_of_invol (s : G → ℚ) (φ : G → G) (x : AddMonoidAlgebra ℚ G)
    (hx : mapDomain φ x = x) (hs : ∀ v, s (φ v) = - s v) : lam s x = 0 := by
  have h1 : lam s x = lam (s ∘ φ) x := by rw [← lam_mapDomain, hx]
  have h3 : s ∘ φ = fun v => - s v := funext hs
  rw [h3, lam_neg_fun] at h1
  linarith

noncomputable def tot : AddMonoidAlgebra ℚ G →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ G 1

theorem tot_apply (x : AddMonoidAlgebra ℚ G) : tot x = x.coeff.sum (fun _ c => c) := by
  rw [tot, lift_apply]; simp

theorem tot_single (v : G) (c : ℚ) : tot (single v c) = c := by
  rw [tot_apply, coeff_single, Finsupp.sum_single_index rfl]

theorem tot_mapDomain {H : Type*} [AddCommGroup H] (f : G → H) (x : AddMonoidAlgebra ℚ G) :
    tot (mapDomain f x) = tot x := by
  rw [tot_apply, tot_apply, coeff_mapDomain, Finsupp.sum_mapDomain_index (by simp)
    (fun _ _ _ => rfl)]

/-! Nonnegativity. -/

def NN (x : AddMonoidAlgebra ℚ G) : Prop := ∀ v, 0 ≤ x.coeff v

theorem NN_add {x y : AddMonoidAlgebra ℚ G} (hx : NN x) (hy : NN y) : NN (x + y) := by
  intro v; rw [coeff_add, Finsupp.add_apply]; exact add_nonneg (hx v) (hy v)

theorem NN_single (v : G) {c : ℚ} (hc : 0 ≤ c) : NN (single v c) := by
  classical
  intro w; rw [coeff_single, Finsupp.single_apply]; split_ifs <;> simp [hc]

theorem NN_mul {x y : AddMonoidAlgebra ℚ G} (hx : NN x) (hy : NN y) : NN (x * y) := by
  classical
  intro v; rw [coeff_mul]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    dsimp only
    split_ifs
    · exact mul_nonneg (hx a) (hy b)
    · exact le_refl _

theorem NN_one : NN (1 : AddMonoidAlgebra ℚ G) := by
  rw [one_def]; exact NN_single _ zero_le_one

theorem NN_pow {x : AddMonoidAlgebra ℚ G} (hx : NN x) (t : ℕ) : NN (x ^ t) := by
  induction t with
  | zero => rw [pow_zero]; exact NN_one
  | succ t ih => rw [pow_succ]; exact NN_mul ih hx

theorem NN_mapDomain {H : Type*} [AddCommGroup H] (f : G → H) {x : AddMonoidAlgebra ℚ G}
    (hx : NN x) : NN (mapDomain f x) := by
  classical
  intro w
  rw [coeff_mapDomain, Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finset.sum_nonneg fun a _ => by
    dsimp only
    rw [Finsupp.single_apply]; split_ifs
    · exact hx a
    · exact le_refl _

theorem NN_erase {x : AddMonoidAlgebra ℚ G} (hx : NN x) (v : G) : NN (x.erase v) := by
  classical
  intro w; rw [coeff_erase, Finsupp.erase_apply]; split_ifs
  · exact le_refl _
  · exact hx w

theorem coeff_zero_mul_ge {x y : AddMonoidAlgebra ℚ G} (hx : NN x) (hy : NN y) :
    x.coeff 0 * y.coeff 0 ≤ (x * y).coeff 0 := by
  have hsplit := single_add_erase (0 : G) x
  conv_rhs => rw [← hsplit]
  rw [add_mul, coeff_add, Finsupp.add_apply, coeff_single_mul_apply]
  simp only [neg_zero, add_zero]
  linarith [NN_mul (NN_erase hx 0) hy 0]

theorem coeff_zero_pow_ge {x : AddMonoidAlgebra ℚ G} (hx : NN x) (t : ℕ) :
    x.coeff 0 ^ t ≤ (x ^ t).coeff 0 := by
  induction t with
  | zero => simp [one_def, coeff_single]
  | succ t ih =>
    rw [pow_succ, pow_succ]
    calc x.coeff 0 ^ t * x.coeff 0 ≤ (x ^ t).coeff 0 * x.coeff 0 :=
          mul_le_mul_of_nonneg_right ih (hx 0)
      _ ≤ _ := coeff_zero_mul_ge (NN_pow hx t) hx

theorem coeff_le_tot {x : AddMonoidAlgebra ℚ G} (hx : NN x) (v : G) : x.coeff v ≤ tot x := by
  classical
  rw [tot_apply, Finsupp.sum]
  by_cases hv : v ∈ x.coeff.support
  · exact Finset.single_le_sum (f := fun u => x.coeff u) (fun u _ => hx u) hv
  · rw [Finsupp.notMem_support_iff.mp hv]
    exact Finset.sum_nonneg fun u _ => hx u

theorem coeff_mapDomain_ge {H : Type*} [AddCommGroup H] (f : G → H) {x : AddMonoidAlgebra ℚ G}
    (hx : NN x) (v : G) : x.coeff v ≤ (mapDomain f x).coeff (f v) := by
  have hsplit := single_add_erase v x
  conv_rhs => rw [← hsplit]
  rw [mapDomain_add, mapDomain_single, coeff_add, Finsupp.add_apply, coeff_single,
    Finsupp.single_eq_same]
  linarith [NN_mapDomain f (NN_erase hx v) (f v)]

/-! Supports. -/

def SuppIn (P : G → Prop) (x : AddMonoidAlgebra ℚ G) : Prop := ∀ v ∈ x.coeff.support, P v

theorem SuppIn_mono {P P' : G → Prop} (h : ∀ v, P v → P' v) {x : AddMonoidAlgebra ℚ G}
    (hx : SuppIn P x) : SuppIn P' x := fun v hv => h v (hx v hv)

theorem SuppIn_zero (P : G → Prop) : SuppIn P (0 : AddMonoidAlgebra ℚ G) := by
  intro v hv; simp at hv

theorem SuppIn_add {P : G → Prop} {x y : AddMonoidAlgebra ℚ G} (hx : SuppIn P x)
    (hy : SuppIn P y) : SuppIn P (x + y) := by
  classical
  intro v hv
  rw [coeff_add] at hv
  rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
  · exact hx v h
  · exact hy v h

theorem SuppIn_single {P : G → Prop} {v : G} (hv : P v) (c : ℚ) : SuppIn P (single v c) := by
  intro w hw
  rw [coeff_single] at hw
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hw)]; exact hv

theorem SuppIn_smul {P : G → Prop} {x : AddMonoidAlgebra ℚ G} (hx : SuppIn P x) (c : ℚ) :
    SuppIn P (c • x) := by
  intro v hv; rw [coeff_smul] at hv; exact hx v (Finsupp.support_smul hv)

theorem SuppIn_mul {P1 P2 P3 : G → Prop} (h : ∀ a b, P1 a → P2 b → P3 (a + b))
    {x y : AddMonoidAlgebra ℚ G} (hx : SuppIn P1 x) (hy : SuppIn P2 y) : SuppIn P3 (x * y) := by
  classical
  intro v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset x y hv)
  exact h a b (hx a ha) (hy b hb)

theorem SuppIn_pow {P : ℕ → G → Prop} {P1 : G → Prop} (h0 : P 0 0)
    (h : ∀ k a b, P k a → P1 b → P (k + 1) (a + b)) {x : AddMonoidAlgebra ℚ G}
    (hx : SuppIn P1 x) (t : ℕ) : SuppIn (P t) (x ^ t) := by
  induction t with
  | zero => rw [pow_zero, one_def]; exact SuppIn_single h0 _
  | succ t ih => rw [pow_succ]; exact SuppIn_mul (h t) ih hx

theorem SuppIn_mapDomain {H : Type*} [AddCommGroup H] {P : G → Prop} {Q : H → Prop}
    (f : G → H) (hf : ∀ v, P v → Q (f v)) {x : AddMonoidAlgebra ℚ G} (hx : SuppIn P x) :
    SuppIn Q (mapDomain f x) := by
  classical
  intro w hw
  rw [coeff_mapDomain] at hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  exact hf v (hx v hv)


/-! ## Laws on the integers -/

/-- Finitely supported rational weights on `ℤ` with convolution product. -/
abbrev R := AddMonoidAlgebra ℚ ℤ

/-- Reflection `z ↦ -z`. -/
noncomputable def refl : R →+* R := mapDomainRingHom ℚ (negAddMonoidHom : ℤ →+ ℤ)

/-- Scaling `z ↦ Q z`. -/
noncomputable def sc (Q : ℤ) : R →+* R := mapDomainRingHom ℚ (AddMonoidHom.mulLeft Q)

/-- Signed mass: `∑ sign z · w(z)`. -/
noncomputable def ell : R →ₗ[ℚ] ℚ := lam (fun z : ℤ => (Int.sign z : ℚ))

/-- Margin `Pr(S_a(t) > S_b(t)) - Pr(S_a(t) < S_b(t))` for laws `a`, `b`. -/
noncomputable def W (a b : R) (t : ℕ) : ℚ := ell (a ^ t * refl b ^ t)

/-- Tie probability `Pr(S_a(t) = S_b(t))`. -/
noncomputable def T (a b : R) (t : ℕ) : ℚ := (a ^ t * refl b ^ t).coeff 0

theorem refl_apply (x : R) : refl x = mapDomain (fun z : ℤ => -z) x := rfl

theorem sc_apply (Q : ℤ) (x : R) : sc Q x = mapDomain (fun z : ℤ => Q * z) x := rfl

theorem refl_single (z : ℤ) (c : ℚ) : refl (single z c) = single (-z) c := by
  rw [refl_apply, mapDomain_single]

theorem sc_single (Q z : ℤ) (c : ℚ) : sc Q (single z c) = single (Q * z) c := by
  rw [sc_apply, mapDomain_single]

theorem refl_refl (x : R) : refl (refl x) = x := by
  have : (refl.comp refl) = RingHom.id R := by
    rw [refl, ← mapDomainRingHom_comp]
    have : (negAddMonoidHom : ℤ →+ ℤ).comp negAddMonoidHom = AddMonoidHom.id ℤ := by
      ext; simp
    rw [this, mapDomainRingHom_id]
  exact RingHom.congr_fun this x

theorem refl_sc (Q : ℤ) (x : R) : refl (sc Q x) = sc Q (refl x) := by
  have : refl.comp (sc Q) = (sc Q).comp refl := by
    rw [refl, sc, ← mapDomainRingHom_comp, ← mapDomainRingHom_comp]
    congr 1
    ext; simp
  exact RingHom.congr_fun this x

theorem ell_single (z : ℤ) (c : ℚ) : ell (single z c) = c * (Int.sign z : ℚ) := lam_single _ _ _

theorem ell_refl (x : R) : ell (refl x) = - ell x := by
  rw [ell, refl_apply, lam_mapDomain, ← lam_neg_fun]
  congr 2; funext z; simp [Int.sign_neg]

theorem ell_eq_zero_of_symm {x : R} (hx : refl x = x) : ell x = 0 := by
  have := ell_refl x; rw [hx] at this; linarith

theorem tot_refl (x : R) : tot (refl x) = tot x := tot_mapDomain _ _

theorem W_swap (a b : R) (t : ℕ) : W b a t = - W a b t := by
  rw [W, W, ← ell_refl]
  congr 1
  rw [map_mul, map_pow, map_pow, refl_refl, mul_comm]

theorem W_self (a : R) (t : ℕ) : W a a t = 0 := by
  have := W_swap a a t; linarith

theorem T_swap (a b : R) (t : ℕ) : T b a t = T a b t := by
  have h : b ^ t * refl a ^ t = refl (a ^ t * refl b ^ t) := by
    rw [map_mul, map_pow, map_pow, refl_refl, mul_comm]
  have hinj : Function.Injective (fun z : ℤ => -z) := fun u v huv => by simpa using huv
  rw [T, T, h, refl_apply, coeff_mapDomain]
  simpa using Finsupp.mapDomain_apply_of_injective hinj (a ^ t * refl b ^ t).coeff 0

theorem W_one_one (t : ℕ) : W 1 1 t = 0 := by
  rw [W, map_one, one_pow, one_mul, one_def, ell_single]; simp

theorem T_one_one (t : ℕ) : T 1 1 t = 1 := by
  rw [T, map_one, one_pow, one_mul, one_def, coeff_single]; simp

theorem sc_mul_expand (Q : ℤ) (F G : R) :
    sc Q F * G = ∑ a ∈ F.coeff.support, ∑ b ∈ G.coeff.support,
      single (Q * a + b) (F.coeff a * G.coeff b) := by
  conv_lhs => rw [eq_sum_single F, eq_sum_single G]
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sc_single, single_mul_single]

/-- Lexicographic composition: a high digit `F` scaled by `Q` above a low digit `G`. -/
theorem lex_formula {Q : ℤ} (F G : R) (hG : SuppIn (fun z : ℤ => |z| < Q) G) :
    ell (sc Q F * G) = ell F * tot G + F.coeff 0 * ell G ∧
      (sc Q F * G).coeff 0 = F.coeff 0 * G.coeff 0 := by
  classical
  have key : ∀ a b : ℤ, |b| < Q →
      ((Int.sign (Q * a + b) : ℤ) : ℚ) = (Int.sign a : ℚ) + (if a = 0 then (Int.sign b : ℚ) else 0) := by
    intro a b hb
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have : Q * a + b < 0 := by
        have h1 : Q * a ≤ -Q := by nlinarith [abs_lt.mp hb]
        linarith [abs_lt.mp hb]
      simp [Int.sign_eq_neg_one_of_neg this, Int.sign_eq_neg_one_of_neg ha, ha.ne]
    · subst ha; simp
    · have : 0 < Q * a + b := by
        have h1 : Q ≤ Q * a := by nlinarith [abs_lt.mp hb]
        linarith [abs_lt.mp hb]
      simp [Int.sign_eq_one_of_pos this, Int.sign_eq_one_of_pos ha, ha.ne']
  have hz : ∀ a b : ℤ, |b| < Q → (Q * a + b = 0 ↔ a = 0 ∧ b = 0) := by
    intro a b hb
    constructor
    · intro h
      rcases lt_trichotomy a 0 with ha | ha | ha
      · nlinarith [abs_lt.mp hb]
      · subst ha; simp at h; exact ⟨rfl, h⟩
      · nlinarith [abs_lt.mp hb]
    · rintro ⟨rfl, rfl⟩; simp
  rw [sc_mul_expand]
  constructor
  · rw [map_sum]
    simp_rw [map_sum, ell_single]
    have : ∀ a ∈ F.coeff.support, ∀ b ∈ G.coeff.support,
        F.coeff a * G.coeff b * ((Int.sign (Q * a + b) : ℤ) : ℚ) =
          F.coeff a * (Int.sign a : ℚ) * G.coeff b +
            (if a = 0 then F.coeff a * (G.coeff b * (Int.sign b : ℚ)) else 0) := by
      intro a _ b hb
      rw [key a b (hG b hb)]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => this a ha b hb]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [ell, lam_apply, lam_apply, tot_apply, Finsupp.sum, Finsupp.sum, Finsupp.sum]
    congr 1
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h0
    · simp [Finset.mul_sum]
    · rw [Finsupp.notMem_support_iff.mp h0]; simp
  · simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
    have : ∀ a ∈ F.coeff.support, ∀ b ∈ G.coeff.support,
        (if Q * a + b = 0 then F.coeff a * G.coeff b else 0) =
          if a = 0 then (if b = 0 then F.coeff a * G.coeff b else 0) else 0 := by
      intro a _ b hb
      by_cases h : Q * a + b = 0
      · rw [ite_eq_left h, ite_eq_left ((hz a b (hG b hb)).mp h).1, ite_eq_left ((hz a b (hG b hb)).mp h).2]
      · rw [ite_eq_right h]; split_ifs with h1 h2
        · exact absurd ((hz a b (hG b hb)).mpr ⟨h1, h2⟩) h
        · rfl
        · rfl
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => this a ha b hb]
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h0
    · rw [Finset.sum_ite_eq']; split_ifs with h1
      · rfl
      · rw [Finsupp.notMem_support_iff.mp h1]; simp
    · rw [Finsupp.notMem_support_iff.mp h0]; simp


/-! ## Lexicographic composition of whole dice -/

theorem tot_pow_mul_refl {c d : R} (hc : tot c = 1) (hd : tot d = 1) (t : ℕ) :
    tot (c ^ t * refl d ^ t) = 1 := by
  rw [map_mul, map_pow, map_pow, tot_refl, hc, hd]; simp

theorem comp_step {Q : ℤ} (a b c d : R) (t : ℕ)
    (hcd : SuppIn (fun z : ℤ => |z| < Q) (c ^ t * refl d ^ t)) (hc : tot c = 1) (hd : tot d = 1) :
    W (c * sc Q a) (d * sc Q b) t = W a b t + T a b t * W c d t ∧
      T (c * sc Q a) (d * sc Q b) t = T a b t * T c d t := by
  have e : (c * sc Q a) ^ t * refl (d * sc Q b) ^ t =
      sc Q (a ^ t * refl b ^ t) * (c ^ t * refl d ^ t) := by
    rw [map_mul, refl_sc, mul_pow, mul_pow, map_mul, map_pow, map_pow]; ring
  obtain ⟨h1, h2⟩ := lex_formula (a ^ t * refl b ^ t) _ hcd
  refine ⟨?_, ?_⟩
  · unfold W T; rw [e, h1, tot_pow_mul_refl hc hd, mul_one]
  · unfold T; rw [e, h2]

theorem SuppIn_pow_abs {c : R} {M : ℤ} (hc : SuppIn (fun z : ℤ => |z| ≤ M) c) (t : ℕ) :
    SuppIn (fun z : ℤ => |z| ≤ t * M) (c ^ t) :=
  SuppIn_pow (P := fun k z => |z| ≤ k * M) (by simp)
    (fun k a b ha hb => by
      calc |a + b| ≤ |a| + |b| := abs_add_le a b
        _ ≤ k * M + M := add_le_add ha hb
        _ = ((k + 1 : ℕ) : ℤ) * M := by push_cast; ring) hc t

theorem SuppIn_refl {c : R} {M : ℤ} (hc : SuppIn (fun z : ℤ => |z| ≤ M) c) :
    SuppIn (fun z : ℤ => |z| ≤ M) (refl c) :=
  SuppIn_mapDomain _ (fun z hz => by simpa using hz) hc

theorem SuppIn_pair {c d : R} {M : ℤ} (hc : SuppIn (fun z : ℤ => |z| ≤ M) c)
    (hd : SuppIn (fun z : ℤ => |z| ≤ M) d) (t : ℕ) :
    SuppIn (fun z : ℤ => |z| ≤ 2 * t * M) (c ^ t * refl d ^ t) :=
  SuppIn_mul (fun a b ha hb => by
      calc |a + b| ≤ |a| + |b| := abs_add_le a b
        _ ≤ t * M + t * M := add_le_add ha hb
        _ = 2 * t * M := by ring)
    (SuppIn_pow_abs hc t) (SuppIn_pow_abs (SuppIn_refl hd) t)

/-! ## Filtering by a predicate -/

noncomputable def filt (p : G → Prop) (x : AddMonoidAlgebra ℚ G) : AddMonoidAlgebra ℚ G :=
  open Classical in ofCoeff (Finsupp.filter p x.coeff)

theorem coeff_filt (p : G → Prop) (x : AddMonoidAlgebra ℚ G) (v : G) :
    (filt p x).coeff v = open Classical in if p v then x.coeff v else 0 := by
  classical
  rw [filt, coeff_ofCoeff, Finsupp.filter_apply]

theorem filt_add (p : G → Prop) (x y : AddMonoidAlgebra ℚ G) :
    filt p (x + y) = filt p x + filt p y := by
  ext v; rw [coeff_add, Finsupp.add_apply, coeff_filt, coeff_filt, coeff_filt, coeff_add]
  classical
  split_ifs <;> simp

theorem filt_of_SuppIn {p : G → Prop} {x : AddMonoidAlgebra ℚ G} (h : SuppIn p x) :
    filt p x = x := by
  classical
  ext v; rw [coeff_filt]; split_ifs with hv
  · rfl
  · by_contra hne; exact hv (h v (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

theorem filt_eq_zero {p : G → Prop} {x : AddMonoidAlgebra ℚ G} (h : SuppIn (fun v => ¬ p v) x) :
    filt p x = 0 := by
  classical
  ext v; rw [coeff_filt]; split_ifs with hv
  · by_contra hne; exact h v (Finsupp.mem_support_iff.mpr hne) hv
  · rfl

theorem filt_add_filt_not (p : G → Prop) (x : AddMonoidAlgebra ℚ G) :
    filt p x + filt (fun v => ¬ p v) x = x := by
  classical
  ext v; rw [coeff_add, Finsupp.add_apply, coeff_filt, coeff_filt]; split_ifs <;> simp_all

theorem SuppIn_filt {p P : G → Prop} {x : AddMonoidAlgebra ℚ G} (h : SuppIn P x) :
    SuppIn (fun v => p v ∧ P v) (filt p x) := by
  classical
  intro v hv
  have hv' := Finsupp.mem_support_iff.mp hv
  rw [coeff_filt] at hv'
  split_ifs at hv' with hp
  · exact ⟨hp, h v (Finsupp.mem_support_iff.mpr hv')⟩
  · exact absurd rfl hv'

theorem lam_filt (p : G → Prop) [DecidablePred p] (s : G → ℚ) (x : AddMonoidAlgebra ℚ G) :
    lam (fun v => if p v then s v else 0) x = lam s (filt p x) := by
  conv_lhs => rw [← filt_add_filt_not p x]
  rw [map_add]
  have h1 : lam (fun v => if p v then s v else 0) (filt p x) = lam s (filt p x) :=
    lam_congr fun v hv => by
      have := (SuppIn_filt (P := fun _ => True) (p := p) (x := x) (fun _ _ => trivial)) v hv
      simp [this.1]
  have h2 : lam (fun v => if p v then s v else 0) (filt (fun v => ¬ p v) x) = 0 := by
    rw [lam_congr (s' := fun _ => 0)]
    · simp [lam_apply]
    · intro v hv
      have := (SuppIn_filt (P := fun _ => True) (p := fun v => ¬ p v) (x := x)
        (fun _ _ => trivial)) v hv
      simp [this.1]
  rw [h1, h2, add_zero]

/-- Leading form of a product with respect to an additive grading `f`. -/
theorem filt_top_mul (f : G →+ ℤ) {c d : ℤ} {x y : AddMonoidAlgebra ℚ G}
    (hx : SuppIn (fun v => f v ≤ c) x) (hy : SuppIn (fun v => f v ≤ d) y) :
    filt (fun v => f v = c + d) (x * y) = filt (fun v => f v = c) x * filt (fun v => f v = d) y := by
  set X1 := filt (fun v => f v = c) x
  set X2 := filt (fun v => ¬ f v = c) x
  set Y1 := filt (fun v => f v = d) y
  set Y2 := filt (fun v => ¬ f v = d) y
  have hX1 : SuppIn (fun v => f v = c) X1 := SuppIn_mono (fun v h => h.1) (SuppIn_filt hx)
  have hX2 : SuppIn (fun v => f v ≤ c - 1) X2 :=
    SuppIn_mono (fun v h => by have := h.2; have := h.1; omega) (SuppIn_filt hx)
  have hY1 : SuppIn (fun v => f v = d) Y1 := SuppIn_mono (fun v h => h.1) (SuppIn_filt hy)
  have hY2 : SuppIn (fun v => f v ≤ d - 1) Y2 :=
    SuppIn_mono (fun v h => by have := h.2; have := h.1; omega) (SuppIn_filt hy)
  have ex : x = X1 + X2 := (filt_add_filt_not _ x).symm
  have ey : y = Y1 + Y2 := (filt_add_filt_not _ y).symm
  rw [ex, ey, add_mul, mul_add, mul_add, filt_add, filt_add, filt_add]
  rw [filt_of_SuppIn (SuppIn_mul (fun a b ha hb => by rw [map_add, ha, hb]) hX1 hY1)]
  rw [filt_eq_zero (SuppIn_mul (P3 := fun v => ¬ f v = c + d)
      (fun a b ha hb => by rw [map_add]; omega) hX1 hY2)]
  rw [filt_eq_zero (SuppIn_mul (P3 := fun v => ¬ f v = c + d)
      (fun a b ha hb => by rw [map_add]; omega) hX2 hY1)]
  rw [filt_eq_zero (SuppIn_mul (P3 := fun v => ¬ f v = c + d)
      (fun a b ha hb => by rw [map_add]; omega) hX2 hY2)]
  simp

theorem filt_top_pow (f : G →+ ℤ) {c : ℤ} {x : AddMonoidAlgebra ℚ G}
    (hx : SuppIn (fun v => f v ≤ c) x) (n : ℕ) :
    filt (fun v => f v = n * c) (x ^ n) = filt (fun v => f v = c) x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, one_def]
    exact filt_of_SuppIn (SuppIn_single (by simp) _)
  | succ n ih =>
    have hxn : SuppIn (fun v => f v ≤ n * c) (x ^ n) :=
      SuppIn_pow (P := fun k v => f v ≤ k * c) (by simp)
        (fun k a b ha hb => by rw [map_add]; push_cast; linarith) hx n
    rw [pow_succ, pow_succ, ← ih, ← filt_top_mul f hxn hx]
    congr 1; funext v; push_cast; ring_nf


/-! ## Tables of monomials -/

theorem SuppIn_sum {ι : Type*} {s : Finset ι} {P : G → Prop} {f : ι → AddMonoidAlgebra ℚ G}
    (h : ∀ i ∈ s, SuppIn P (f i)) : SuppIn P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact SuppIn_zero P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact SuppIn_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem NN_sum {ι : Type*} {s : Finset ι} {f : ι → AddMonoidAlgebra ℚ G}
    (h : ∀ i ∈ s, NN (f i)) : NN (∑ i ∈ s, f i) := by
  intro v
  rw [coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i hi => h i hi v

theorem mapDomain_table {n : ℕ} (vs : Fin n → G) (w : Fin n → ℚ) (φ : G →+ G)
    (π : Fin n → Fin n) (hπ : Function.Involutive π) (hv : ∀ i, φ (vs i) = vs (π i))
    (hw : ∀ i, w (π i) = w i) :
    mapDomain φ (∑ i, single (vs i) (w i)) = ∑ i, single (vs i) (w i) := by
  have h1 : mapDomain φ (∑ i, single (vs i) (w i)) = ∑ i, single (vs (π i)) (w (π i)) := by
    rw [show mapDomain (⇑φ) (∑ i, single (vs i) (w i)) =
      mapDomainRingHom ℚ φ (∑ i, single (vs i) (w i)) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mapDomainRingHom_apply, mapDomain_single, hv i, hw i]
  rw [h1]
  exact Equiv.sum_comp (hπ.toPerm π) (fun j => single (vs j) (w j))

theorem coeff_table {n : ℕ} (vs : Fin n → G) (w : Fin n → ℚ) (v : G) :
    (∑ i, single (vs i) (w i)).coeff v = ∑ i, open Classical in if vs i = v then w i else 0 := by
  classical
  rw [coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_single, Finsupp.single_apply]

theorem tot_table {n : ℕ} (vs : Fin n → G) (w : Fin n → ℚ) :
    tot (∑ i, single (vs i) (w i)) = ∑ i, w i := by
  rw [map_sum]; simp_rw [tot_single]

theorem filt_single (p : G → Prop) [DecidablePred p] (v : G) (c : ℚ) :
    filt p (single v c) = if p v then single v c else 0 := by
  split_ifs with hv
  · exact filt_of_SuppIn (SuppIn_single hv c)
  · exact filt_eq_zero (SuppIn_single (P := fun w => ¬ p w) hv c)

theorem filt_zero (p : G → Prop) : filt p (0 : AddMonoidAlgebra ℚ G) = 0 :=
  filt_eq_zero (SuppIn_zero _)

noncomputable def filtHom (p : G → Prop) : AddMonoidAlgebra ℚ G →+ AddMonoidAlgebra ℚ G where
  toFun := filt p
  map_zero' := filt_zero p
  map_add' := filt_add p

theorem filt_table {n : ℕ} (p : G → Prop) [DecidablePred p] (vs : Fin n → G) (w : Fin n → ℚ) :
    filt p (∑ i, single (vs i) (w i)) = ∑ i, if p (vs i) then single (vs i) (w i) else 0 := by
  have := map_sum (filtHom p) (fun i => single (vs i) (w i)) Finset.univ
  simp only [filtHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => filt_single p _ _

/-! ## The free lattice of one component -/

/-- Coordinates: `0 ↦ a`, `1 ↦ b`, `2 ↦ c`, `3 ↦ d` (high), `4 ↦` low. -/
abbrev V := Fin 5 → ℤ
abbrev Fr := AddMonoidAlgebra ℚ V

def vecs : Fin 11 → V := ![![0,0,0,0,0], ![1,0,0,0,0], ![-1,0,0,0,0],
  ![0,1,0,0,1], ![0,1,0,0,-1], ![0,-1,0,0,1], ![0,-1,0,0,-1],
  ![0,0,1,0,1], ![0,0,1,0,-1], ![0,0,-1,0,1], ![0,0,-1,0,-1]]

def wts (x : ℚ) : Fin 11 → ℚ := ![1/4, 1/8, 1/8, (1+x)/16, (1-x)/16, (1+x)/16, (1-x)/16,
  (1-x)/16, (1+x)/16, (1-x)/16, (1+x)/16]

/-- The law of the first die of a component, with parameter `x`. -/
noncomputable def muF (x : ℚ) : Fr := ∑ i, single (vecs i) (wts x i)

def nvecs : Fin 3 → V := ![![0,0,0,0,0], ![0,0,0,1,0], ![0,0,0,-1,0]]

def nwts : Fin 3 → ℚ := ![3/4, 1/8, 1/8]

/-- The law of the second die of a component. -/
noncomputable def nuF : Fr := ∑ i, single (nvecs i) (nwts i)

def rhoH : V →+ V := AddMonoidHom.mk' (fun v => ![-v 0, -v 1, -v 2, -v 3, v 4]) (by
  intro a b; funext i; fin_cases i <;> simp [add_comm])

def psi : V →+ V := AddMonoidHom.mk' (fun v => ![v 0, v 2, v 1, v 3, -v 4]) (by
  intro a b; funext i; fin_cases i <;> simp [add_comm])

theorem rhoH_apply (v : V) : rhoH v = ![-v 0, -v 1, -v 2, -v 3, v 4] := rfl
theorem psi_apply (v : V) : psi v = ![v 0, v 2, v 1, v 3, -v 4] := rfl

theorem rhoH_muF (x : ℚ) : mapDomain rhoH (muF x) = muF x :=
  mapDomain_table _ _ _ ![0,2,1,5,6,3,4,9,10,7,8] (by intro i; fin_cases i <;> rfl) (by decide)
    (by intro i; fin_cases i <;> rfl)

theorem psi_muF (x : ℚ) : mapDomain psi (muF x) = muF x :=
  mapDomain_table _ _ _ ![0,1,2,8,7,10,9,4,3,6,5] (by intro i; fin_cases i <;> rfl) (by decide)
    (by intro i; fin_cases i <;> rfl)

theorem neg_muF0 : mapDomain (negAddMonoidHom : V →+ V) (muF 0) = muF 0 :=
  mapDomain_table _ _ _ ![0,2,1,6,5,4,3,10,9,8,7] (by intro i; fin_cases i <;> rfl) (by decide)
    (by intro i; fin_cases i <;> norm_num [wts])

theorem rhoH_nuF : mapDomain rhoH nuF = nuF :=
  mapDomain_table _ _ _ ![0,2,1] (by intro i; fin_cases i <;> rfl) (by decide) (by intro i; fin_cases i <;> rfl)

theorem psi_nuF : mapDomain psi nuF = nuF :=
  mapDomain_table _ _ _ ![0,1,2] (by intro i; fin_cases i <;> rfl) (by decide) (by intro i; fin_cases i <;> rfl)

theorem neg_nuF : mapDomain (negAddMonoidHom : V →+ V) nuF = nuF :=
  mapDomain_table _ _ _ ![0,2,1] (by intro i; fin_cases i <;> rfl) (by decide) (by intro i; fin_cases i <;> rfl)


/-! ## Digit encoding of one component -/

/-- The high digits `(a - (r-1)b) + K (d + r b) + K² c` of a free vector. -/
def ee (r K : ℤ) (v : V) : ℤ := (v 0 - (r - 1) * v 1) + K * (v 3 + r * v 1) + K ^ 2 * v 2

/-- Integer encoding: high digits scaled by `Q₁`, low digit added. -/
def E5 (r K Q1 : ℤ) : V →+ ℤ := AddMonoidHom.mk' (fun v => Q1 * ee r K v + v 4) (by
  intro a b; simp only [ee, Pi.add_apply]; ring)

theorem E5_apply (r K Q1 : ℤ) (v : V) : E5 r K Q1 v = Q1 * ee r K v + v 4 := rfl

theorem digit_zero {a b K : ℤ} (ha : |a| < K) (h : a + K * b = 0) : a = 0 ∧ b = 0 := by
  have hK : 0 < K := lt_of_le_of_lt (abs_nonneg a) ha
  have := abs_lt.mp ha
  rcases lt_trichotomy b 0 with hb | hb | hb
  · exfalso; nlinarith
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exfalso; nlinarith

/-- Coordinate bounds satisfied on the supports of products of at most `m` factors. -/
def Bd (m : ℕ) (v : V) : Prop := |v 0| + |v 1| + |v 2| ≤ m ∧ |v 3| ≤ m ∧ |v 4| ≤ m

def KK (m : ℕ) : ℤ := 2 * ((m : ℤ) + 1) ^ 2

theorem ee_zero {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) {v : V} (hv : Bd m v)
    (h : ee r (KK m) v = 0) : v 0 = (r - 1) * v 1 ∧ v 3 = - (r * v 1) ∧ v 2 = 0 := by
  obtain ⟨h1, h3, _⟩ := hv
  have a0 := abs_nonneg (v 0); have a1 := abs_nonneg (v 1); have a2 := abs_nonneg (v 2)
  have hm : (r : ℤ) ≤ m := by exact_mod_cast hrm
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hd0 : |v 0 - (r - 1) * v 1| < KK m := by
    calc |v 0 - (r - 1) * v 1| ≤ |v 0| + |(r - 1) * v 1| := (by have := abs_add_le (v 0) (-((r - 1) * v 1)); rwa [abs_neg, ← sub_eq_add_neg] at this)
      _ = |v 0| + (r - 1) * |v 1| := by rw [abs_mul, abs_of_nonneg (by linarith : (0:ℤ) ≤ r - 1)]
      _ ≤ m + m * m := by nlinarith
      _ < KK m := by unfold KK; nlinarith
  have hd1 : |v 3 + r * v 1| < KK m := by
    calc |v 3 + r * v 1| ≤ |v 3| + |(r:ℤ) * v 1| := abs_add_le _ _
      _ = |v 3| + r * |v 1| := by rw [abs_mul, abs_of_nonneg (by linarith : (0:ℤ) ≤ r)]
      _ ≤ m + m * m := by nlinarith
      _ < KK m := by unfold KK; nlinarith
  have e1 : (v 0 - (r - 1) * v 1) + KK m * ((v 3 + r * v 1) + KK m * v 2) = 0 := by
    rw [← h]; unfold ee; ring
  obtain ⟨z0, z1⟩ := digit_zero hd0 e1
  obtain ⟨z2, z3⟩ := digit_zero hd1 z1
  exact ⟨by linarith, by linarith, z3⟩

theorem sign_E5 {m : ℕ} (r K : ℤ) {v : V} (h4 : |v 4| ≤ m) (h : ee r K v ≠ 0) :
    Int.sign (E5 r K ((m : ℤ) + 1) v) = Int.sign (ee r K v) := by
  rw [E5_apply]
  have := abs_le.mp h4
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases lt_or_gt_of_ne h with hn | hp
  · have : (m + 1) * ee r K v + v 4 < 0 := by nlinarith
    rw [Int.sign_eq_neg_one_of_neg this, Int.sign_eq_neg_one_of_neg hn]
  · have : 0 < (m + 1) * ee r K v + v 4 := by nlinarith
    rw [Int.sign_eq_one_of_pos this, Int.sign_eq_one_of_pos hp]

/-- The sign of the encoded integer. -/
def sE (m r : ℕ) (v : V) : ℚ := (Int.sign (E5 r (KK m) ((m : ℤ) + 1) v) : ℚ)
def s1 (m r : ℕ) (v : V) : ℚ := (Int.sign (ee r (KK m) v) : ℚ)
def s2 (v : V) : ℚ := if v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 then (Int.sign (v 4) : ℚ) else 0
def s3 (m r : ℕ) (v : V) : ℚ := if ee r (KK m) v = 0 ∧ v 1 ≠ 0 then (Int.sign (v 4) : ℚ) else 0

theorem sE_split {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) {v : V} (hv : Bd m v) :
    sE m r v = (s1 m r + s2 + s3 m r) v := by
  simp only [Pi.add_apply, sE, s1, s2, s3]
  by_cases he : ee r (KK m) v = 0
  · obtain ⟨h0, h3, h2⟩ := ee_zero hr hrm hv he
    rw [E5_apply, he]
    by_cases h1 : v 1 = 0
    · have e0 : v 0 = 0 := by rw [h0, h1]; ring
      have e3 : v 3 = 0 := by rw [h3, h1]; ring
      simp [e0, h1, h2, e3]
    · simp [h1]
  · rw [sign_E5 _ _ hv.2.2 he]
    have : ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0) := by
      rintro ⟨a, b, c, d⟩; apply he; simp [ee, a, b, c, d]
    simp [this, he]

theorem ee_rhoH (r K : ℤ) (v : V) : ee r K (rhoH v) = - ee r K v := by
  simp only [ee, rhoH_apply, Matrix.cons_val]; ring

theorem s1_rhoH (m r : ℕ) (v : V) : s1 m r (rhoH v) = - s1 m r v := by
  simp only [s1, ee_rhoH, Int.sign_neg, Int.cast_neg]

theorem s2_psi (v : V) : s2 (psi v) = - s2 v := by
  simp only [s2, psi_apply, Matrix.cons_val]
  by_cases h : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0
  · have h' : v 0 = 0 ∧ v 2 = 0 ∧ v 1 = 0 ∧ v 3 = 0 := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
    simp [h, Int.sign_neg]
  · have h' : ¬ (v 0 = 0 ∧ v 2 = 0 ∧ v 1 = 0 ∧ v 3 = 0) := fun h' =>
      h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩
    simp only [h, h', ite_false, neg_zero]

theorem lam_sE {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) {P : Fr} (hP : SuppIn (Bd m) P)
    (hρ : mapDomain rhoH P = P) (hψ : mapDomain psi P = P) :
    lam (sE m r) P = lam (s3 m r) P := by
  rw [lam_congr (s' := s1 m r + s2 + s3 m r) (fun v hv => sE_split hr hrm (hP v hv)),
    lam_add_fun, lam_add_fun, lam_eq_zero_of_invol (s1 m r) rhoH P hρ (s1_rhoH m r),
    lam_eq_zero_of_invol s2 psi P hψ s2_psi]
  ring

theorem lam_s3_zero {m r : ℕ} {P : Fr} (h : ∀ v ∈ P.coeff.support, ee r (KK m) v = 0 → v 1 = 0) :
    lam (s3 m r) P = 0 := by
  rw [lam_congr (s' := fun _ => 0)]
  · simp [lam_apply]
  · intro v hv
    simp only [s3]
    split_ifs with h'
    · exact absurd (h v hv h'.1) h'.2
    · rfl


/-! ## Supports of the component laws -/

theorem muF_supp (x : ℚ) :
    SuppIn (fun v : V => |v 0| + |v 1| + |v 2| ≤ 1 ∧ v 3 = 0 ∧ |v 4| ≤ 1) (muF x) := by
  have h : ∀ i, (fun v : V => |v 0| + |v 1| + |v 2| ≤ 1 ∧ v 3 = 0 ∧ |v 4| ≤ 1) (vecs i) := by
    decide
  exact SuppIn_sum fun i _ => SuppIn_single
    (P := fun v : V => |v 0| + |v 1| + |v 2| ≤ 1 ∧ v 3 = 0 ∧ |v 4| ≤ 1) (h i) _

theorem nuF_supp :
    SuppIn (fun v : V => v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ |v 3| ≤ 1 ∧ v 4 = 0) nuF := by
  have h : ∀ i, (fun v : V => v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ |v 3| ≤ 1 ∧ v 4 = 0) (nvecs i) := by
    decide
  exact SuppIn_sum fun i _ => SuppIn_single
    (P := fun v : V => v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ |v 3| ≤ 1 ∧ v 4 = 0) (h i) _

theorem muF_pow_supp (x : ℚ) (t : ℕ) :
    SuppIn (fun v : V => |v 0| + |v 1| + |v 2| ≤ t ∧ v 3 = 0 ∧ |v 4| ≤ t) (muF x ^ t) :=
  SuppIn_pow (P := fun k (v : V) => |v 0| + |v 1| + |v 2| ≤ k ∧ v 3 = 0 ∧ |v 4| ≤ k) (by simp)
    (fun k a b ha hb => by
      simp only [Pi.add_apply]
      obtain ⟨ha1, ha2, ha3⟩ := ha; obtain ⟨hb1, hb2, hb3⟩ := hb
      refine ⟨?_, by rw [ha2, hb2]; rfl, ?_⟩
      · have := abs_add_le (a 0) (b 0); have := abs_add_le (a 1) (b 1)
        have := abs_add_le (a 2) (b 2)
        push_cast; linarith
      · have := abs_add_le (a 4) (b 4); push_cast; linarith)
    (muF_supp x) t

theorem nuF_pow_supp (t : ℕ) :
    SuppIn (fun v : V => v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ |v 3| ≤ t ∧ v 4 = 0) (nuF ^ t) :=
  SuppIn_pow (P := fun k (v : V) => v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ |v 3| ≤ k ∧ v 4 = 0) (by simp)
    (fun k a b ha hb => by
      simp only [Pi.add_apply]
      obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha; obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
      refine ⟨by rw [ha0, hb0]; rfl, by rw [ha1, hb1]; rfl, by rw [ha2, hb2]; rfl, ?_,
        by rw [ha4, hb4]; rfl⟩
      have := abs_add_le (a 3) (b 3); push_cast; linarith)
    nuF_supp t

theorem Bd_mono {t m : ℕ} (h : t ≤ m) {v : V} (hv : Bd t v) : Bd m v := by
  have : (t : ℤ) ≤ m := by exact_mod_cast h
  exact ⟨hv.1.trans this, hv.2.1.trans this, hv.2.2.trans this⟩

theorem prod_supp (x : ℚ) (t : ℕ) : SuppIn (Bd t) (muF x ^ t * nuF ^ t) :=
  SuppIn_mul (fun a b ha hb => by
      obtain ⟨ha1, ha2, ha3⟩ := ha; obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
      simp only [Bd, Pi.add_apply, hb0, hb1, hb2, hb4, ha2, add_zero, zero_add]
      exact ⟨ha1, hb3, ha3⟩)
    (muF_pow_supp x t) (nuF_pow_supp t)

theorem mD_eq (φ : V →+ V) (y : Fr) : mapDomain φ y = mapDomainRingHom ℚ φ y := rfl

theorem prod_inv (φ : V →+ V) {x : ℚ} {N : Fr} (hμ : mapDomain φ (muF x) = muF x)
    (hN : mapDomain φ N = N) (t : ℕ) : mapDomain φ (muF x ^ t * N) = muF x ^ t * N := by
  rw [mD_eq] at *; rw [map_mul, map_pow, hμ, hN]

theorem nuF_pow_inv (φ : V →+ V) (h : mapDomain φ nuF = nuF) (t : ℕ) :
    mapDomain φ (nuF ^ t) = nuF ^ t := by
  rw [mD_eq] at *; rw [map_pow, h]

/-- Before time `r` the component margin vanishes. -/
theorem margF_lt {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (x : ℚ) {t : ℕ} (ht : t < r) :
    lam (sE m r) (muF x ^ t * nuF ^ t) = 0 := by
  have hb : SuppIn (Bd t) (muF x ^ t * nuF ^ t) := prod_supp x t
  rw [lam_sE hr hrm (SuppIn_mono (fun v => Bd_mono (by omega)) hb)
    (prod_inv rhoH (rhoH_muF x) (nuF_pow_inv rhoH rhoH_nuF t) t)
    (prod_inv psi (psi_muF x) (nuF_pow_inv psi psi_nuF t) t)]
  apply lam_s3_zero
  intro v hv he
  obtain ⟨_, h3, _⟩ := ee_zero hr hrm (Bd_mono (by omega) (hb v hv)) he
  have hv3 := (hb v hv).2.1
  by_contra h1
  have : 1 ≤ |v 1| := Int.one_le_abs h1
  have hrt : (t : ℤ) < r := by exact_mod_cast ht
  rw [h3, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ r)] at hv3
  nlinarith

/-- Against a constant die the component margin always vanishes. -/
theorem margF_one {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (x : ℚ) {t : ℕ} (ht : t ≤ m) :
    lam (sE m r) (muF x ^ t * 1) = 0 := by
  have hb := muF_pow_supp x t
  rw [mul_one]
  have hB : SuppIn (Bd m) (muF x ^ t) := fun v hv => by
    obtain ⟨h1, h3, h4⟩ := hb v hv
    refine Bd_mono ht ⟨h1, ?_, h4⟩
    rw [h3]; simp
  have hρ : mapDomain rhoH (muF x ^ t) = muF x ^ t := by
    rw [mD_eq] at *; rw [map_pow, ← mD_eq, rhoH_muF]
  have hψ : mapDomain psi (muF x ^ t) = muF x ^ t := by
    rw [mD_eq] at *; rw [map_pow, ← mD_eq, psi_muF]
  rw [lam_sE hr hrm hB hρ hψ]
  apply lam_s3_zero
  intro v hv he
  obtain ⟨_, h3, _⟩ := ee_zero hr hrm (hB v hv) he
  have : (r : ℤ) * v 1 = 0 := by have := (hb v hv).2.1; linarith
  rcases mul_eq_zero.mp this with h | h
  · omega
  · exact h


/-! ## The leading event at time `r` -/

/-- Grading `a + b - d`; every monomial of either component die has grade at most one. -/
def gr : V →+ ℤ :=
  AddMonoidHom.mk' (fun v : V => v 0 + v 1 - v 3) (by intro a b; simp only [Pi.add_apply]; ring)

theorem gr_apply (v : V) : gr v = v 0 + v 1 - v 3 := rfl

theorem muF_gr (x : ℚ) : SuppIn (fun v => gr v ≤ 1) (muF x) := by
  have h : ∀ i, gr (vecs i) ≤ 1 := by decide
  exact SuppIn_sum fun i _ => SuppIn_single (P := fun v => gr v ≤ 1) (h i) _

theorem nuF_gr : SuppIn (fun v => gr v ≤ 1) nuF := by
  have h : ∀ i, gr (nvecs i) ≤ 1 := by decide
  exact SuppIn_sum fun i _ => SuppIn_single (P := fun v => gr v ≤ 1) (h i) _

theorem filt_muF (x : ℚ) : filt (fun v => gr v = 1) (muF x) =
    single (vecs 1) (1/8) + (single (vecs 3) ((1+x)/16) + single (vecs 4) ((1-x)/16)) := by
  rw [muF, filt_table]
  simp [Fin.sum_univ_succ, gr_apply, vecs, wts]

theorem filt_nuF : filt (fun v => gr v = 1) nuF = single (nvecs 2) (1/8) := by
  rw [nuF, filt_table]
  simp [Fin.sum_univ_succ, gr_apply, nvecs, nwts]

def s3p (m r : ℕ) (v : V) : ℚ := if ee r (KK m) v = 0 ∧ 0 < v 1 then (Int.sign (v 4) : ℚ) else 0
def s4 (m r : ℕ) (v : V) : ℚ := if ee r (KK m) v = 0 then (Int.sign (v 4) : ℚ) else 0

theorem rhoH_1 (v : V) : rhoH v 1 = - v 1 := rfl
theorem rhoH_4 (v : V) : rhoH v 4 = v 4 := rfl

theorem s3_eq (m r : ℕ) : s3 m r = s3p m r + (s3p m r ∘ rhoH) := by
  funext v
  simp only [Pi.add_apply, Function.comp, s3, s3p, ee_rhoH, rhoH_1, rhoH_4, neg_eq_zero,
    Left.neg_pos_iff]
  rcases lt_trichotomy (v 1) 0 with h | h | h
  · simp [h.ne, not_lt.mpr h.le, h]
  · simp [h]
  · simp [h.ne', h, not_lt.mpr h.le]

theorem s3p_eq_top {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) {v : V} (hv : Bd r v) :
    s3p m r v = if gr v = r + r then s4 m r v else 0 := by
  obtain ⟨h1, h3, h4⟩ := hv
  have hB : Bd m v := Bd_mono hrm ⟨h1, h3, h4⟩
  simp only [s3p, s4, gr_apply]
  by_cases he : ee r (KK m) v = 0
  · obtain ⟨e0, e3, e2⟩ := ee_zero hr hrm hB he
    have a0 := le_abs_self (v 0); have a1 := le_abs_self (v 1); have a2 := abs_nonneg (v 2)
    have n3 := neg_abs_le (v 3)
    by_cases hp : 0 < v 1
    · have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
      have hv1 : v 1 = 1 := by
        rw [e3, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ r), abs_of_pos hp] at h3
        nlinarith
      have : v 0 + v 1 - v 3 = r + r := by rw [e0, e3, hv1]; ring
      simp [he, hp, this]
    · have : ¬ v 0 + v 1 - v 3 = r + r := by
        intro hc
        have hv3 : v 3 = -r := by linarith [abs_nonneg (v 0)]
        have : (r : ℤ) * v 1 = r := by linarith
        have hr1 : (0:ℤ) < r := by exact_mod_cast hr
        have : v 1 = 1 := by
          have := mul_left_cancel₀ hr1.ne' (this.trans (mul_one (r:ℤ)).symm); exact this
        exact hp (by omega)
      simp [he, hp, this]
  · simp [he]


theorem lead_core {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (x : ℚ) :
    lam (s4 m r) ((single (vecs 1) (1/8) + (single (vecs 3) ((1+x)/16) +
      single (vecs 4) ((1-x)/16))) ^ r * single (r • nvecs 2) ((1/8 : ℚ) ^ r)) =
      r * x * (1/8) ^ (2 * r) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [add_pow, Finset.sum_mul, map_sum, Finset.sum_eq_single s]
  · rw [show s + 1 - s = 1 by omega, pow_one, Nat.choose_succ_self_right, single_pow, natCast_def]
    simp only [mul_add, add_mul, single_mul_single, map_add, lam_single]
    have hp : s4 m (s + 1) (s • vecs 1 + vecs 3 + 0 + (s + 1) • nvecs 2) = 1 := by
      have hv : s • vecs 1 + vecs 3 + 0 + (s + 1) • nvecs 2 =
          (![(s : ℤ), 1, 0, -((s : ℤ) + 1), 1] : V) := by
        funext i; fin_cases i <;> simp [vecs, nvecs]
      have he : ee ((s + 1 : ℕ) : ℤ) (KK m) (![(s : ℤ), 1, 0, -((s : ℤ) + 1), 1] : V) = 0 := by
        simp [ee]
      rw [hv, s4, ite_eq_left he]; simp
    have hn : s4 m (s + 1) (s • vecs 1 + vecs 4 + 0 + (s + 1) • nvecs 2) = -1 := by
      have hv : s • vecs 1 + vecs 4 + 0 + (s + 1) • nvecs 2 =
          (![(s : ℤ), 1, 0, -((s : ℤ) + 1), -1] : V) := by
        funext i; fin_cases i <;> simp [vecs, nvecs]
      have he : ee ((s + 1 : ℕ) : ℤ) (KK m) (![(s : ℤ), 1, 0, -((s : ℤ) + 1), -1] : V) = 0 := by
        simp [ee]
      rw [hv, s4, ite_eq_left he]; simp
    rw [hp, hn]; push_cast; ring
  · intro k hk hks
    have hk' : k ≤ s + 1 := by have := Finset.mem_range.mp hk; omega
    set j := s + 1 - k with hj
    have h1 : SuppIn (fun v : V => v = k • vecs 1) (single (vecs 1) (1 / 8 : ℚ) ^ k) := by
      rw [single_pow]; exact SuppIn_single (P := fun v : V => v = k • vecs 1) rfl _
    have hB : SuppIn (fun v : V => v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 0 ∧ v 3 = 0 ∧ |v 4| ≤ 1)
        (single (vecs 3) ((1 + x) / 16) + single (vecs 4) ((1 - x) / 16)) :=
      SuppIn_add (SuppIn_single (by decide) _) (SuppIn_single (by decide) _)
    have h2 := SuppIn_pow (P := fun (i : ℕ) (v : V) => v 0 = 0 ∧ v 1 = i ∧ v 2 = 0 ∧ v 3 = 0 ∧
        |v 4| ≤ i) (by simp)
      (fun i a b ha hb => by
        simp only [Pi.add_apply]
        obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha; obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
        refine ⟨by rw [ha0, hb0]; rfl, by rw [ha1, hb1]; push_cast; ring,
          by rw [ha2, hb2]; rfl, by rw [ha3, hb3]; rfl, ?_⟩
        have := abs_add_le (a 4) (b 4); push_cast; linarith) hB j
    have h3 : SuppIn (fun v : V => v = 0) ((((s + 1).choose k : ℕ) : Fr)) := by
      rw [natCast_def]; exact SuppIn_single (P := fun v : V => v = 0) rfl _
    have h4 : SuppIn (fun v : V => v = (s + 1) • nvecs 2)
        (single ((s + 1) • nvecs 2) ((1 / 8 : ℚ) ^ (s + 1))) :=
      SuppIn_single (P := fun v : V => v = (s + 1) • nvecs 2) rfl _
    have hall := SuppIn_mul (P3 := fun v : V => v 0 = k ∧ v 1 = j ∧ v 2 = 0 ∧
        v 3 = -((s : ℤ) + 1) ∧ |v 4| ≤ j)
      (fun a b ha hb => by
        obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
        subst hb
        simp only [Pi.add_apply, Pi.smul_apply, nvecs, ha0, ha1, ha2, ha3]
        simp [ha4])
      (SuppIn_mul (P3 := fun v : V => v 0 = k ∧ v 1 = j ∧ v 2 = 0 ∧ v 3 = 0 ∧ |v 4| ≤ j)
        (fun a b ha hb => by
          obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
          subst hb; simp [ha0, ha1, ha2, ha3, ha4])
        (SuppIn_mul (P3 := fun v : V => v 0 = k ∧ v 1 = j ∧ v 2 = 0 ∧ v 3 = 0 ∧ |v 4| ≤ j)
          (fun a b ha hb => by
            subst ha
            obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
            simp only [Pi.add_apply, Pi.smul_apply, vecs, hb0, hb1, hb2, hb3]
            simp [hb4]) h1 h2) h3) h4
    rw [lam_congr (s' := fun _ => 0)]
    · simp [lam_apply]
    · intro v hv
      obtain ⟨e0, e1, e2, e3, e4⟩ := hall v hv
      simp only [s4]
      split_ifs with he
      · exfalso
        have hjk : (j : ℤ) = s + 1 - k := by rw [hj]; push_cast [hk']; ring
        have hB : Bd m v := by
          refine ⟨?_, ?_, ?_⟩
          · have hkk : (k : ℤ) ≤ s + 1 := by exact_mod_cast hk'
            rw [e0, e1, e2, hjk, abs_of_nonneg (by positivity : (0:ℤ) ≤ k),
              abs_of_nonneg (by linarith : (0:ℤ) ≤ s + 1 - k)]
            simp; linarith [show ((s:ℤ) + 1) ≤ m by exact_mod_cast hrm]
          · rw [e3]; rw [abs_neg]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hrm
          · refine e4.trans ?_; rw [hjk]; have : (s : ℤ) + 1 ≤ m := by exact_mod_cast hrm
            have : (0 : ℤ) ≤ k := by positivity
            linarith
        obtain ⟨_, f3, _⟩ := ee_zero hr hrm hB he
        rw [e3, e1, hjk] at f3
        have : ((s : ℤ) + 1) * (s - k) = 0 := by push_cast at f3; linarith
        rcases mul_eq_zero.mp this with h | h
        · have : (0 : ℤ) ≤ s := by positivity
          linarith
        · exact hks (by omega)
      · rfl
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h


theorem gr_pow_supp {y : Fr} (hy : SuppIn (fun v => gr v ≤ 1) y) (t : ℕ) :
    SuppIn (fun v => gr v ≤ t) (y ^ t) :=
  SuppIn_pow (P := fun k v => gr v ≤ k) (by simp)
    (fun k a b ha hb => by rw [map_add]; push_cast; linarith) hy t

/-- At time `r` the component margin is linear in the parameter. -/
theorem margF_lead {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (x : ℚ) :
    lam (sE m r) (muF x ^ r * nuF ^ r) = 2 * r * x * (1/8) ^ (2 * r) := by
  have hb : SuppIn (Bd r) (muF x ^ r * nuF ^ r) := prod_supp x r
  have hρ := prod_inv rhoH (rhoH_muF x) (nuF_pow_inv rhoH rhoH_nuF r) r
  have hψ := prod_inv psi (psi_muF x) (nuF_pow_inv psi psi_nuF r) r
  rw [lam_sE hr hrm (SuppIn_mono (fun v => Bd_mono hrm) hb) hρ hψ, s3_eq, lam_add_fun,
    ← lam_mapDomain, hρ]
  rw [lam_congr (s' := fun v => if gr v = r + r then s4 m r v else 0)
    (fun v hv => s3p_eq_top hr hrm (hb v hv)), lam_filt]
  rw [filt_top_mul gr (gr_pow_supp (muF_gr x) r) (gr_pow_supp nuF_gr r)]
  have e1 := filt_top_pow gr (muF_gr x) r
  have e2 := filt_top_pow gr nuF_gr r
  simp only [mul_one] at e1 e2
  rw [e1, e2, filt_muF, filt_nuF, single_pow, lead_core hr hrm x]
  ring

/-! ## A component as integer dice -/

/-- Encoding of a component (time `r`, horizon `m`) into integers. -/
noncomputable def mD5 (m r : ℕ) : Fr →+* R := mapDomainRingHom ℚ (E5 r (KK m) ((m : ℤ) + 1))

noncomputable def cI (m r : ℕ) (x : ℚ) : R := mD5 m r (muF x)
noncomputable def cJ (m r : ℕ) : R := mD5 m r nuF

theorem mD5_apply (m r : ℕ) (y : Fr) : mD5 m r y = mapDomain (E5 r (KK m) ((m : ℤ) + 1)) y := rfl

theorem refl_mD5 (m r : ℕ) (y : Fr) :
    refl (mD5 m r y) = mD5 m r (mapDomain (negAddMonoidHom : V →+ V) y) := by
  have : refl.comp (mD5 m r) = (mD5 m r).comp (mapDomainRingHom ℚ (negAddMonoidHom : V →+ V)) := by
    rw [refl, mD5, ← mapDomainRingHom_comp, ← mapDomainRingHom_comp]
    congr 1; ext v; simp
  exact RingHom.congr_fun this y

theorem ell_mD5 (m r : ℕ) (y : Fr) : ell (mD5 m r y) = lam (sE m r) y := by
  rw [ell, mD5_apply, lam_mapDomain]; rfl

theorem W_IJ (m r : ℕ) (x : ℚ) (t : ℕ) :
    W (cI m r x) (cJ m r) t = lam (sE m r) (muF x ^ t * nuF ^ t) := by
  rw [W, cI, cJ, refl_mD5, neg_nuF, ← map_pow, ← map_pow, ← map_mul, ell_mD5]

theorem W_I1 (m r : ℕ) (x : ℚ) (t : ℕ) :
    W (cI m r x) 1 t = lam (sE m r) (muF x ^ t * 1) := by
  rw [W, cI, map_one, one_pow, mul_one, ← map_pow, ell_mD5, mul_one]

theorem W_J1 (m r : ℕ) (t : ℕ) : W (cJ m r) 1 t = 0 := by
  rw [W, map_one, one_pow, mul_one]
  apply ell_eq_zero_of_symm
  rw [map_pow, cJ, refl_mD5, neg_nuF]

theorem refl_cI0 (m r : ℕ) : refl (cI m r 0) = cI m r 0 := by
  rw [cI, refl_mD5, neg_muF0]

theorem refl_cJ (m r : ℕ) : refl (cJ m r) = cJ m r := by
  rw [cJ, refl_mD5, neg_nuF]

theorem W_eq_zero_of_symm {a b : R} (ha : refl a = a) (hb : refl b = b) (t : ℕ) : W a b t = 0 := by
  apply ell_eq_zero_of_symm
  rw [map_mul, map_pow, map_pow, refl_refl, ha, hb]


/-! ## Properties of the component laws -/

theorem muF_NN {x : ℚ} (hx : |x| ≤ 1) : NN (muF x) := by
  have := abs_le.mp hx
  have h : ∀ i, 0 ≤ wts x i := by
    intro i; fin_cases i <;> simp [wts] <;> linarith
  exact NN_sum fun i _ => NN_single _ (h i)

theorem nuF_NN : NN nuF := by
  have h : ∀ i, 0 ≤ nwts i := by intro i; fin_cases i <;> norm_num [nwts]
  exact NN_sum fun i _ => NN_single _ (h i)

theorem muF_tot (x : ℚ) : tot (muF x) = 1 := by
  rw [muF, tot_table]; simp [Fin.sum_univ_succ, wts]; ring

theorem nuF_tot : tot nuF = 1 := by
  rw [nuF, tot_table]; simp [Fin.sum_univ_succ, nwts]; norm_num

theorem muF_coeff0 (x : ℚ) : (muF x).coeff 0 = 1/4 := by
  rw [muF, coeff_table]; simp [Fin.sum_univ_succ, vecs, wts, funext_iff, Fin.forall_fin_succ]

theorem nuF_coeff0 : nuF.coeff 0 = 3/4 := by
  rw [nuF, coeff_table]; simp [Fin.sum_univ_succ, nvecs, nwts, funext_iff, Fin.forall_fin_succ]

theorem cI_NN (m r : ℕ) {x : ℚ} (hx : |x| ≤ 1) : NN (cI m r x) := NN_mapDomain _ (muF_NN hx)
theorem cJ_NN (m r : ℕ) : NN (cJ m r) := NN_mapDomain _ nuF_NN
theorem cI_tot (m r : ℕ) (x : ℚ) : tot (cI m r x) = 1 := by
  rw [cI, mD5_apply, tot_mapDomain, muF_tot]
theorem cJ_tot (m r : ℕ) : tot (cJ m r) = 1 := by
  rw [cJ, mD5_apply, tot_mapDomain, nuF_tot]

theorem cI_coeff0 (m r : ℕ) {x : ℚ} (hx : |x| ≤ 1) : 1/4 ≤ (cI m r x).coeff 0 := by
  have := coeff_mapDomain_ge (E5 r (KK m) ((m : ℤ) + 1)) (muF_NN hx) 0
  rw [map_zero (E5 r (KK m) ((m : ℤ) + 1)), muF_coeff0] at this
  rwa [cI, mD5_apply]

theorem cJ_coeff0 (m r : ℕ) : 1/4 ≤ (cJ m r).coeff 0 := by
  have := coeff_mapDomain_ge (E5 r (KK m) ((m : ℤ) + 1)) nuF_NN 0
  rw [map_zero (E5 r (KK m) ((m : ℤ) + 1)), nuF_coeff0] at this
  rw [cJ, mD5_apply]; linarith

/-- A bound for the labels of every component. -/
def Mc (m : ℕ) : ℤ := ((m : ℤ) + 1) ^ 2 * (1 + KK m + KK m ^ 2) + 1

theorem KK_nonneg (m : ℕ) : 0 ≤ KK m := by unfold KK; positivity

theorem abs_E5_le {m r : ℕ} (hrm : r ≤ m) (hr : 1 ≤ r) {v : V} (hv : ∀ i, |v i| ≤ 1) :
    |E5 r (KK m) ((m : ℤ) + 1) v| ≤ Mc m := by
  have hK := KK_nonneg m
  have hm : (r : ℤ) ≤ m := by exact_mod_cast hrm
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3; have h4 := hv 4
  have he : |ee r (KK m) v| ≤ ((m : ℤ) + 1) * (1 + KK m + KK m ^ 2) := by
    unfold ee
    have t1 : |v 0 - (r - 1) * v 1| ≤ 1 + (r - 1) := by
      have := abs_add_le (v 0) (-((r - 1) * v 1))
      rw [abs_neg, ← sub_eq_add_neg, abs_mul, abs_of_nonneg (by linarith : (0:ℤ) ≤ r - 1)] at this
      nlinarith
    have t2 : |KK m * (v 3 + r * v 1)| ≤ KK m * (1 + r) := by
      rw [abs_mul, abs_of_nonneg hK]
      have := abs_add_le (v 3) (r * v 1)
      rw [abs_mul, abs_of_nonneg (by linarith : (0:ℤ) ≤ r)] at this
      apply mul_le_mul_of_nonneg_left _ hK; nlinarith
    have t3 : |KK m ^ 2 * v 2| ≤ KK m ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (KK m)]
    calc _ ≤ |v 0 - (r - 1) * v 1 + KK m * (v 3 + r * v 1)| + |KK m ^ 2 * v 2| := abs_add_le _ _
      _ ≤ |v 0 - (r - 1) * v 1| + |KK m * (v 3 + r * v 1)| + |KK m ^ 2 * v 2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (1 + (r - 1)) + KK m * (1 + r) + KK m ^ 2 := by linarith
      _ ≤ _ := by nlinarith
  rw [E5_apply]
  calc _ ≤ |((m : ℤ) + 1) * ee r (KK m) v| + |v 4| := abs_add_le _ _
    _ = ((m : ℤ) + 1) * |ee r (KK m) v| + |v 4| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ) + 1)]
    _ ≤ ((m : ℤ) + 1) * (((m : ℤ) + 1) * (1 + KK m + KK m ^ 2)) + 1 := by
        gcongr
    _ = Mc m := by unfold Mc; ring

theorem cI_supp {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (x : ℚ) :
    SuppIn (fun z : ℤ => |z| ≤ Mc m) (cI m r x) := by
  rw [cI, mD5_apply]
  refine SuppIn_mapDomain (P := fun v : V => ∀ j, |v j| ≤ 1) (Q := fun z : ℤ => |z| ≤ Mc m)
    (E5 r (KK m) ((m : ℤ) + 1)) (fun v hv => abs_E5_le hrm hr hv) (SuppIn_mono ?_ (muF_supp x))
  rintro v ⟨h1, h3, h4⟩ j
  have := abs_nonneg (v 0); have := abs_nonneg (v 1); have := abs_nonneg (v 2)
  fin_cases j
  · show |v 0| ≤ 1; linarith
  · show |v 1| ≤ 1; linarith
  · show |v 2| ≤ 1; linarith
  · show |v 3| ≤ 1; rw [h3]; simp
  · exact h4

theorem cJ_supp {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    SuppIn (fun z : ℤ => |z| ≤ Mc m) (cJ m r) := by
  rw [cJ, mD5_apply]
  refine SuppIn_mapDomain (P := fun v : V => ∀ j, |v j| ≤ 1) (Q := fun z : ℤ => |z| ≤ Mc m)
    (E5 r (KK m) ((m : ℤ) + 1)) (fun v hv => abs_E5_le hrm hr hv) (SuppIn_mono ?_ nuF_supp)
  rintro v ⟨h0, h1, h2, h3, h4⟩ j
  fin_cases j
  · show |v 0| ≤ 1; rw [h0]; simp
  · show |v 1| ≤ 1; rw [h1]; simp
  · show |v 2| ≤ 1; rw [h2]; simp
  · exact h3
  · show |v 4| ≤ 1; rw [h4]; simp

theorem one_supp (M : ℤ) (hM : 0 ≤ M) : SuppIn (fun z : ℤ => |z| ≤ M) (1 : R) := by
  rw [one_def]; exact SuppIn_single (by simpa using hM) _

def dw : Fin 11 → ℚ := ![0, 0, 0, 1/16, -1/16, 1/16, -1/16, -1/16, 1/16, -1/16, 1/16]

noncomputable def tauF : Fr := ∑ i, single (vecs i) (dw i)

noncomputable def cT (m r : ℕ) : R := mD5 m r tauF

theorem muF_affine (x : ℚ) : muF x = muF 0 + algebraMap ℚ Fr x * tauF := by
  have h : ∀ i, wts x i = wts 0 i + x * dw i := by
    intro i; fin_cases i <;> simp [wts, dw] <;> ring
  rw [muF, muF, tauF, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, coe_algebraMap, Function.comp_apply, single_mul_single, zero_add, single_add]
  rfl

theorem cI_affine (m r : ℕ) (x : ℚ) : cI m r x = cI m r 0 + algebraMap ℚ R x * cT m r := by
  rw [cI, muF_affine x, map_add, map_mul, cI, cT]
  congr 2
  exact RingHom.congr_fun (mapDomainRingHom_comp_algebraMap _) x

theorem refl_algebraMap (y : ℚ) : refl (algebraMap ℚ R y) = algebraMap ℚ R y :=
  RingHom.congr_fun (mapDomainRingHom_comp_algebraMap _) y


/-! ## Polynomial dependence on a parameter -/

theorem poly_bound (c : ℕ → ℚ) (D : ℕ) (f : ℚ → ℚ) (hf : ∀ y, f y = ∑ k ∈ range D, y ^ k * c k)
    (h0 : f 0 = 0) : ∀ y : ℚ, |y| ≤ 1 → |f y| ≤ (∑ k ∈ range D, |c k|) * |y| := by
  intro y hy
  have e : f y = ∑ k ∈ range D, (y ^ k - 0 ^ k) * c k := by
    rw [hf y]
    have := hf 0; rw [h0] at this
    simp only [sub_mul, Finset.sum_sub_distrib, ← this, sub_zero]
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · rw [zero_pow hk.ne', sub_zero, abs_pow]
    calc |y| ^ k = |y| ^ (k - 1) * |y| := by rw [← pow_succ]; congr 1; omega
      _ ≤ 1 * |y| := by gcongr; exact pow_le_one₀ (abs_nonneg _) hy
      _ = |y| := one_mul _

theorem W_lip (a0 a1 b0 b1 : R) (t : ℕ) (h0 : W a0 b0 t = 0) :
    ∃ M : ℚ, 0 ≤ M ∧ ∀ y : ℚ, |y| ≤ 1 →
      |W (a0 + algebraMap ℚ R y * a1) (b0 + algebraMap ℚ R y * b1) t| ≤ M * |y| := by
  open Polynomial in
  let P : R[X] := (C a0 + X * C a1) ^ t * (C (refl b0) + X * C (refl b1)) ^ t
  have hev : ∀ y : ℚ, W (a0 + algebraMap ℚ R y * a1) (b0 + algebraMap ℚ R y * b1) t =
      ∑ k ∈ range (P.natDegree + 1), y ^ k * ell (P.coeff k) := by
    intro y
    have : (a0 + algebraMap ℚ R y * a1) ^ t * refl (b0 + algebraMap ℚ R y * b1) ^ t =
        P.eval (algebraMap ℚ R y) := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul, refl_algebraMap]
    rw [W, this, Polynomial.eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  refine ⟨∑ k ∈ range (P.natDegree + 1), |ell (P.coeff k)|,
    Finset.sum_nonneg fun k _ => abs_nonneg _, ?_⟩
  exact poly_bound _ _ _ hev (by simpa using h0)


/-! ## Successive solving of the triangular system -/

theorem solve_triangular (N : ℕ) (Tf Wf : ℕ → ℕ → ℚ → ℚ) (act : ℕ → Prop) [DecidablePred act]
    (κ : ℕ → ℚ) (κ0 e0 M : ℚ) (hκ0 : 0 < κ0) (he0 : 0 < e0) (hM : 0 ≤ M)
    (h1 : ∀ k < N, act k → ∀ l < N, k < l → ∀ y, Wf k l y = 0)
    (h2 : ∀ k < N, act k → ∀ y, Wf k k y = κ k * y)
    (h3 : ∀ k < N, act k → κ0 ≤ κ k)
    (h4 : ∀ k < N, ∀ l < N, ∀ y, |y| ≤ 1 → e0 ≤ Tf k l y ∧ Tf k l y ≤ 1)
    (h5 : ∀ k < N, ∀ l < N, ∀ y, |y| ≤ 1 → |Wf k l y| ≤ M * |y|) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ w : ℕ → ℚ, (∀ k, |w k| ≤ ε) → ∃ x : ℕ → ℚ, (∀ k, |x k| ≤ 1) ∧
      ∀ k < N, act k →
        ∑ l ∈ range N, (∏ l' ∈ range l, Tf k l' (x l')) * Wf k l (x l) = w k := by
  set S : ℕ → (ℕ → ℚ) → ℚ := fun k x =>
    ∑ l ∈ range N, (∏ l' ∈ range l, Tf k l' (x l')) * Wf k l (x l) with hS
  set κ1 := min κ0 1
  set e1 := min e0 1
  have hκ1 : 0 < κ1 := lt_min hκ0 one_pos
  have he1 : 0 < e1 := lt_min he0 one_pos
  have he1' : e1 ≤ 1 := min_le_right _ _
  have hκ1' : κ1 ≤ 1 := min_le_right _ _
  set c := e1 ^ N * κ1
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    have : e1 ^ N ≤ 1 := pow_le_one₀ he1.le he1'
    calc c ≤ 1 * 1 := mul_le_mul this hκ1' hκ1.le zero_le_one
      _ = 1 := by ring
  set a := (1 + M * N) / c
  have ha : 1 ≤ a := by
    rw [le_div_iff₀ hc]
    have : 0 ≤ M * N := by positivity
    linarith
  set ε := 1 / a ^ N
  have hapos : 0 < a := by linarith
  have hε : 0 < ε := by positivity
  have hεa : ε * a ^ N = 1 := by
    simp only [ε]; field_simp
  refine ⟨ε, hε, fun w hw => ?_⟩
  -- bound used below
  have hbnd : ∀ l, l < N → ε * a ^ (l + 1) ≤ 1 := fun l hl => by
    rw [← hεa]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) hε.le
  -- dependence only on earlier parameters
  have agree : ∀ k < N, act k → ∀ x x' : ℕ → ℚ, (∀ l ≤ k, x' l = x l) → S k x' = S k x := by
    intro k hk hak x x' hxx
    refine Finset.sum_congr rfl fun l hl => ?_
    by_cases hlk : l ≤ k
    · rw [hxx l hlk]
      congr 1
      exact Finset.prod_congr rfl fun l' hl' => by
        rw [hxx l' (by have := Finset.mem_range.mp hl'; omega)]
    · rw [h1 k hk hak l (Finset.mem_range.mp hl) (by omega),
        h1 k hk hak l (Finset.mem_range.mp hl) (by omega), mul_zero, mul_zero]
  have key : ∀ K, K ≤ N → ∃ x : ℕ → ℚ, (∀ l, |x l| ≤ ε * a ^ (l + 1)) ∧
      (∀ l, K ≤ l → x l = 0) ∧ ∀ k < K, act k → S k x = w k := by
    intro K
    induction K with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun l => by simp; positivity, fun _ _ => rfl, fun k hk => by omega⟩
    | succ K ih =>
      intro hK
      obtain ⟨x, hxb, hx0, hxe⟩ := ih (by omega)
      have hx1 : ∀ l < N, |x l| ≤ 1 := fun l hl => (hxb l).trans (hbnd l hl)
      set P' := ∏ l' ∈ range K, Tf K l' (x l')
      set S' := ∑ l ∈ range K, (∏ l' ∈ range l, Tf K l' (x l')) * Wf K l (x l)
      obtain ⟨v, hv⟩ : ∃ v : ℚ, v = if act K then (w K - S') / (P' * κ K) else 0 := ⟨_, rfl⟩
      obtain ⟨x', hx'K, hx'ne⟩ : ∃ x' : ℕ → ℚ, x' K = v ∧ ∀ l, l ≠ K → x' l = x l :=
        ⟨Function.update x K v, Function.update_self _ _ _,
          fun l hl => Function.update_of_ne hl _ _⟩
      have hP'lo : e1 ^ N ≤ P' := by
        calc e1 ^ N ≤ e1 ^ K := pow_le_pow_of_le_one he1.le he1' (by omega)
          _ = ∏ _l' ∈ range K, e1 := by rw [Finset.prod_const, Finset.card_range]
          _ ≤ P' := Finset.prod_le_prod₀ (fun _ _ => he1.le) fun l' hl' =>
              (min_le_left _ _).trans (h4 K (by omega) l' (by have := Finset.mem_range.mp hl'; omega)
                (x l') (hx1 l' (by have := Finset.mem_range.mp hl'; omega))).1
      have hS'bd : |S'| ≤ K * (M * (ε * a ^ K)) := by
        calc |S'| ≤ ∑ l ∈ range K, |(∏ l' ∈ range l, Tf K l' (x l')) * Wf K l (x l)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l ∈ range K, M * (ε * a ^ K) := Finset.sum_le_sum fun l hl => by
              have hlK := Finset.mem_range.mp hl
              have hprod0 : 0 ≤ ∏ l' ∈ range l, Tf K l' (x l') := Finset.prod_nonneg fun l' hl' =>
                he0.le.trans (h4 K (by omega) l' (by have := Finset.mem_range.mp hl'; omega)
                  (x l') (hx1 l' (by have := Finset.mem_range.mp hl'; omega))).1
              have hprod1 : ∏ l' ∈ range l, Tf K l' (x l') ≤ 1 := Finset.prod_le_one₀
                (fun l' hl' => he0.le.trans (h4 K (by omega) l'
                  (by have := Finset.mem_range.mp hl'; omega)
                  (x l') (hx1 l' (by have := Finset.mem_range.mp hl'; omega))).1)
                (fun l' hl' => (h4 K (by omega) l' (by have := Finset.mem_range.mp hl'; omega)
                  (x l') (hx1 l' (by have := Finset.mem_range.mp hl'; omega))).2)
              rw [abs_mul, abs_of_nonneg hprod0]
              calc (∏ l' ∈ range l, Tf K l' (x l')) * |Wf K l (x l)| ≤ 1 * (M * |x l|) :=
                    mul_le_mul hprod1 (h5 K (by omega) l (by omega) (x l) (hx1 l (by omega)))
                      (abs_nonneg _) zero_le_one
                _ ≤ M * (ε * a ^ K) := by
                    rw [one_mul]; gcongr
                    exact (hxb l).trans (mul_le_mul_of_nonneg_left
                      (pow_le_pow_right₀ ha (by omega)) hε.le)
          _ = K * (M * (ε * a ^ K)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine ⟨x', ?_, ?_, ?_⟩
      · intro l
        by_cases hl : l = K
        · subst hl
          rw [hx'K, hv]
          split_ifs with hact
          · have hκ := h3 l (by omega) hact
            have hden : c ≤ P' * κ l := mul_le_mul hP'lo (le_trans (min_le_left _ _) hκ)
              hκ1.le (by linarith [pow_pos he1 N])
            rw [abs_div, abs_of_pos (lt_of_lt_of_le hc hden), div_le_iff₀ (lt_of_lt_of_le hc hden)]
            have hwS : |w l - S'| ≤ ε + l * (M * (ε * a ^ l)) := by
              calc |w l - S'| ≤ |w l| + |S'| := abs_sub _ _
                _ ≤ _ := add_le_add (hw l) hS'bd
            have hal : 1 ≤ a ^ l := one_le_pow₀ ha
            have hlN : (l : ℚ) ≤ N := by exact_mod_cast (by omega : l ≤ N)
            calc |w l - S'| ≤ ε + l * (M * (ε * a ^ l)) := hwS
              _ ≤ ε * a ^ l * (1 + M * N) := by
                  have h1' : ε ≤ ε * a ^ l := by nlinarith
                  have h2' : l * (M * (ε * a ^ l)) ≤ N * (M * (ε * a ^ l)) := by
                    apply mul_le_mul_of_nonneg_right hlN; positivity
                  nlinarith
              _ = ε * a ^ (l + 1) * c := by
                  have hac : a * c = 1 + M * N := by simp only [a]; field_simp
                  rw [pow_succ, ← hac]; ring
              _ ≤ ε * a ^ (l + 1) * (P' * κ l) := by gcongr
          · rw [abs_zero]; positivity
        · rw [hx'ne l hl]; exact hxb l
      · intro l hl
        rw [hx'ne l (by omega)]; exact hx0 l (by omega)
      · intro k hk hak
        by_cases hkK : k < K
        · rw [agree k (by omega) hak x x' (fun l hl => hx'ne l (by omega))]
          exact hxe k hkK hak
        · have hkK' : k = K := by omega
          subst hkK'
          have hsplit := Finset.sum_range_add_sum_Ico
            (fun l => (∏ l' ∈ range l, Tf k l' (x' l')) * Wf k l (x' l)) hK
          simp only [S]
          rw [← hsplit, Finset.sum_eq_zero (s := Ico (k + 1) N) (fun l hl => by
            have := Finset.mem_Ico.mp hl
            rw [h1 k (by omega) hak l (by omega) (by omega), mul_zero]), add_zero,
            Finset.sum_range_succ]
          have e1' : ∑ l ∈ range k, (∏ l' ∈ range l, Tf k l' (x' l')) * Wf k l (x' l) = S' :=
            Finset.sum_congr rfl fun l hl => by
              have hlk := Finset.mem_range.mp hl
              rw [hx'ne l (by omega)]
              congr 1
              exact Finset.prod_congr rfl fun l' hl' => by
                rw [hx'ne l' (by have := Finset.mem_range.mp hl'; omega)]
          have e2' : ∏ l' ∈ range k, Tf k l' (x' l') = P' :=
            Finset.prod_congr rfl fun l' hl' => by
              rw [hx'ne l' (by have := Finset.mem_range.mp hl'; omega)]
          rw [e1', e2', hx'K, h2 k (by omega) hak, hv, ite_eq_left hak]
          have hκ := h3 k (by omega) hak
          have hP'pos : 0 < P' := lt_of_lt_of_le (pow_pos he1 N) hP'lo
          have hκne : κ k ≠ 0 := (by linarith : (0 : ℚ) < κ k).ne'
          have hP'ne : P' ≠ 0 := hP'pos.ne'
          field_simp
          ring
  obtain ⟨x, hxb, hx0, hxe⟩ := key N le_rfl
  refine ⟨x, fun l => ?_, hxe⟩
  by_cases hl : l < N
  · exact (hxb l).trans (hbnd l hl)
  · rw [hx0 l (by omega)]; simp


/-! ## Lexicographic composition of many components -/

/-- `comp Q c L = c (L-1) * sc Q (c (L-2) * sc Q (⋯ (c 0 * sc Q 1)))`: the earliest
component is the most significant digit. -/
noncomputable def comp (Q : ℤ) (c : ℕ → R) : ℕ → R
  | 0 => 1
  | L + 1 => c L * sc Q (comp Q c L)

theorem tot_sc (Q : ℤ) (a : R) : tot (sc Q a) = tot a := tot_mapDomain _ _

theorem comp_formula (Q : ℤ) (c d : ℕ → R) (t L : ℕ)
    (h : ∀ l < L, tot (c l) = 1 ∧ tot (d l) = 1 ∧
      SuppIn (fun z : ℤ => |z| < Q) (c l ^ t * refl (d l) ^ t)) :
    W (comp Q c L) (comp Q d L) t =
        ∑ l ∈ range L, (∏ l' ∈ range l, T (c l') (d l') t) * W (c l) (d l) t ∧
      T (comp Q c L) (comp Q d L) t = ∏ l ∈ range L, T (c l) (d l) t := by
  induction L with
  | zero =>
    simp only [comp, Finset.sum_range_zero, Finset.prod_range_zero]
    exact ⟨W_one_one t, T_one_one t⟩
  | succ L ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun l hl => h l (by omega))
    obtain ⟨hc, hd, hs⟩ := h L (by omega)
    obtain ⟨e1, e2⟩ := comp_step (Q := Q) (comp Q c L) (comp Q d L) (c L) (d L) t hs hc hd
    simp only [comp]
    rw [e1, e2, ih1, ih2, Finset.sum_range_succ, Finset.prod_range_succ]
    exact ⟨rfl, rfl⟩

theorem comp_tot (Q : ℤ) (c : ℕ → R) (L : ℕ) (h : ∀ l < L, tot (c l) = 1) :
    tot (comp Q c L) = 1 := by
  induction L with
  | zero => simp [comp]
  | succ L ih =>
    simp only [comp]
    rw [map_mul, tot_sc, ih (fun l hl => h l (by omega)), h L (by omega), mul_one]

theorem comp_NN (Q : ℤ) (c : ℕ → R) (L : ℕ) (h : ∀ l < L, NN (c l)) : NN (comp Q c L) := by
  induction L with
  | zero => exact NN_one
  | succ L ih =>
    simp only [comp]
    exact NN_mul (h L (by omega)) (NN_mapDomain _ (ih (fun l hl => h l (by omega))))

theorem refl_coeff0 (d : R) : (refl d).coeff 0 = d.coeff 0 := by
  have hinj : Function.Injective (fun z : ℤ => -z) := fun u v huv => by simpa using huv
  rw [refl_apply, coeff_mapDomain]
  have := Finsupp.mapDomain_apply_of_injective hinj d.coeff 0
  simpa using this

theorem T_bounds {c d : R} (hc : NN c) (hd : NN d) (htc : tot c = 1) (htd : tot d = 1)
    (hc0 : 1/4 ≤ c.coeff 0) (hd0 : 1/4 ≤ d.coeff 0) {t m : ℕ} (ht : t ≤ m) :
    (1/16 : ℚ) ^ m ≤ T c d t ∧ T c d t ≤ 1 := by
  have hrd : NN (refl d) := NN_mapDomain _ hd
  constructor
  · calc (1/16 : ℚ) ^ m ≤ (1/16) ^ t := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
      _ = (1/4) ^ t * (1/4) ^ t := by rw [← mul_pow]; norm_num
      _ ≤ c.coeff 0 ^ t * (refl d).coeff 0 ^ t := by
          rw [refl_coeff0]
          exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hc0 t)
            (pow_le_pow_left₀ (by norm_num) hd0 t) (by positivity)
            (pow_nonneg (by linarith) t)
      _ ≤ (c ^ t).coeff 0 * (refl d ^ t).coeff 0 :=
          mul_le_mul (coeff_zero_pow_ge hc t) (coeff_zero_pow_ge hrd t)
            (pow_nonneg (by rw [refl_coeff0]; linarith) t) (NN_pow hc t 0)
      _ ≤ T c d t := coeff_zero_mul_ge (NN_pow hc t) (NN_pow hrd t)
  · have := coeff_le_tot (NN_mul (NN_pow hc t) (NN_pow hrd t)) 0
    rw [map_mul, map_pow, map_pow, tot_refl, htc, htd, one_pow, one_mul] at this
    exact this

/-! ## The array of components -/

theorem Mc_pos (m : ℕ) : 0 < Mc m := by
  unfold Mc KK; positivity

section Construction

variable (n m : ℕ)

def tK (l : ℕ) : ℕ := l / (n * n)
def iK (l : ℕ) : ℕ := l % (n * n) / n
def jK (l : ℕ) : ℕ := l % n

theorem dec_K (l : ℕ) : l = n * n * tK n l + (n * iK n l + jK n l) := by
  unfold tK iK jK
  have h1 := Nat.div_add_mod l (n * n)
  have h2 := Nat.div_add_mod (l % (n * n)) n
  rw [Nat.mod_mul_right_mod] at h2
  omega

theorem iK_lt (hn : 0 < n) (l : ℕ) : iK n l < n :=
  (Nat.div_lt_iff_lt_mul hn).2 (Nat.mod_lt _ (Nat.mul_pos hn hn))

theorem jK_lt (hn : 0 < n) (l : ℕ) : jK n l < n := Nat.mod_lt _ hn

theorem tK_lt {l : ℕ} (hl : l < m * (n * n)) : tK n l < m := by
  have hn : 0 < n * n := by
    rcases Nat.eq_zero_or_pos (n * n) with h | h
    · rw [h, mul_zero] at hl; omega
    · exact h
  exact (Nat.div_lt_iff_lt_mul hn).2 hl

theorem enc_K {t i j : ℕ} (hi : i < n) (hj : j < n) :
    tK n (n * n * t + (n * i + j)) = t ∧ iK n (n * n * t + (n * i + j)) = i ∧
      jK n (n * n * t + (n * i + j)) = j := by
  have hn : 0 < n := by omega
  have hs : n * i + j < n * n := by nlinarith
  unfold tK iK jK
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_add_div (Nat.mul_pos hn hn), Nat.div_eq_of_lt hs, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
  · rw [show n * n * t + (n * i + j) = n * (n * t + i) + j by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj]

theorem enc_lt {t i j : ℕ} (ht : t < m) (hi : i < n) (hj : j < n) :
    n * n * t + (n * i + j) < m * (n * n) := by
  have hs : n * i + j < n * n := by nlinarith
  have : n * n * t + n * n ≤ m * (n * n) := by nlinarith
  omega

theorem tK_mono {k l : ℕ} (hkl : k < l) (hi : iK n l = iK n k) (hj : jK n l = jK n k) :
    tK n k < tK n l := by
  have hk := dec_K n k
  have hl := dec_K n l
  rw [hi, hj] at hl
  by_contra h
  have : n * n * tK n l ≤ n * n * tK n k := Nat.mul_le_mul_left _ (not_lt.mp h)
  omega

/-- The integer modulus of the lexicographic composition. -/
def Qc : ℤ := 2 * m * Mc m + 1

/-- Component number `l` assigned to vertex `u`, with parameter `y`. -/
noncomputable def compN (l : ℕ) (y : ℚ) (u : ℕ) : R :=
  if iK n l < jK n l then
    (if u = iK n l then cI m (tK n l + 1) y else if u = jK n l then cJ m (tK n l + 1) else 1)
  else 1

noncomputable def compB (l u : ℕ) : R :=
  if iK n l < jK n l ∧ u = iK n l then cT m (tK n l + 1) else 0

theorem compN_affine (l : ℕ) (y : ℚ) (u : ℕ) :
    compN n m l y u = compN n m l 0 u + algebraMap ℚ R y * compB n m l u := by
  unfold compN compB
  by_cases ha : iK n l < jK n l
  · by_cases hu : u = iK n l
    · rw [ite_eq_left ha, ite_eq_left hu, ite_eq_left ha, ite_eq_left hu,
        ite_eq_left ⟨ha, hu⟩, cI_affine]
    · rw [ite_eq_right (fun h : iK n l < jK n l ∧ u = iK n l => hu h.2), mul_zero, add_zero,
        ite_eq_left ha, ite_eq_right hu, ite_eq_left ha, ite_eq_right hu]
  · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right (fun h : iK n l < jK n l ∧ u = iK n l => ha h.1), mul_zero, add_zero]

theorem refl_compN0 (l u : ℕ) : refl (compN n m l 0 u) = compN n m l 0 u := by
  unfold compN
  split_ifs
  · exact refl_cI0 _ _
  · exact refl_cJ _ _
  · exact map_one _
  · exact map_one _

theorem compN_tot (l : ℕ) (y : ℚ) (u : ℕ) : tot (compN n m l y u) = 1 := by
  unfold compN
  split_ifs
  · exact cI_tot _ _ _
  · exact cJ_tot _ _
  · exact map_one _
  · exact map_one _

theorem compN_NN (l : ℕ) {y : ℚ} (hy : |y| ≤ 1) (u : ℕ) : NN (compN n m l y u) := by
  unfold compN
  split_ifs
  · exact cI_NN _ _ hy
  · exact cJ_NN _ _
  · exact NN_one
  · exact NN_one

theorem compN_coeff0 (l : ℕ) {y : ℚ} (hy : |y| ≤ 1) (u : ℕ) :
    1/4 ≤ (compN n m l y u).coeff 0 := by
  have h1 : (1 : R).coeff 0 = 1 := by rw [one_def, coeff_single]; simp
  unfold compN
  split_ifs
  · exact cI_coeff0 _ _ hy
  · exact cJ_coeff0 _ _
  · rw [h1]; norm_num
  · rw [h1]; norm_num

theorem compN_supp {l : ℕ} (hl : tK n l < m) (y : ℚ) (u : ℕ) :
    SuppIn (fun z : ℤ => |z| ≤ Mc m) (compN n m l y u) := by
  unfold compN
  split_ifs
  · exact cI_supp (by omega) (by omega) y
  · exact cJ_supp (by omega) (by omega)
  · exact one_supp _ (Mc_pos m).le
  · exact one_supp _ (Mc_pos m).le

theorem compN_pair {l : ℕ} (hl : tK n l < m) (y : ℚ) (u v : ℕ) {t : ℕ} (ht : t ≤ m) :
    SuppIn (fun z : ℤ => |z| < Qc m) (compN n m l y u ^ t * refl (compN n m l y v) ^ t) := by
  refine SuppIn_mono (fun z hz => ?_) (SuppIn_pair (compN_supp n m hl y u) (compN_supp n m hl y v) t)
  have hM := (Mc_pos m).le
  have : (t : ℤ) ≤ m := by exact_mod_cast ht
  have : 2 * (t : ℤ) * Mc m ≤ 2 * m * Mc m := by nlinarith
  unfold Qc; linarith

theorem Wf_zero {k l : ℕ} (hk : iK n k < jK n k) (hkm : tK n k < m) (hlm : tK n l < m)
    (hkl : k < l) (y : ℚ) :
    W (compN n m l y (iK n k)) (compN n m l y (jK n k)) (tK n k + 1) = 0 := by
  unfold compN
  by_cases ha : iK n l < jK n l
  swap
  · rw [ite_eq_right ha, ite_eq_right ha]; exact W_one_one _
  rw [ite_eq_left ha, ite_eq_left ha]
  by_cases hp : iK n l = iK n k ∧ jK n l = jK n k
  · have ht := tK_mono n hkl hp.1 hp.2
    rw [ite_eq_left hp.1.symm, ite_eq_right (show ¬ jK n k = iK n l by omega),
      ite_eq_left hp.2.symm, W_IJ]
    exact margF_lt (by omega) (by omega) y (by omega)
  · have htm : tK n k + 1 ≤ m := by omega
    by_cases h1 : iK n k = iK n l
    · rw [ite_eq_left h1, ite_eq_right (show ¬ jK n k = iK n l by omega),
        ite_eq_right (show ¬ jK n k = jK n l by omega), W_I1]
      exact margF_one (by omega) (by omega) y htm
    · rw [ite_eq_right h1]
      by_cases h2 : iK n k = jK n l
      · rw [ite_eq_left h2, ite_eq_right (show ¬ jK n k = iK n l by omega),
          ite_eq_right (show ¬ jK n k = jK n l by omega), W_J1]
      · rw [ite_eq_right h2]
        by_cases h3 : jK n k = iK n l
        · rw [ite_eq_left h3, W_swap, W_I1, margF_one (by omega) (by omega) y htm, neg_zero]
        · rw [ite_eq_right h3]
          by_cases h4 : jK n k = jK n l
          · rw [ite_eq_left h4, W_swap, W_J1, neg_zero]
          · rw [ite_eq_right h4]; exact W_one_one _

theorem Wf_diag {k : ℕ} (hk : iK n k < jK n k) (hkm : tK n k < m) (y : ℚ) :
    W (compN n m k y (iK n k)) (compN n m k y (jK n k)) (tK n k + 1) =
      (2 * ((tK n k : ℚ) + 1) * (1/8) ^ (2 * (tK n k + 1))) * y := by
  unfold compN
  rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left rfl,
    ite_eq_right (show ¬ jK n k = iK n k by omega), ite_eq_left rfl, W_IJ,
    margF_lead (by omega) (by omega)]
  push_cast; ring

/-- The composed law of vertex `u` for the parameter sequence `x`. -/
noncomputable def lawX (x : ℕ → ℚ) (u : ℕ) : R :=
  comp (Qc m) (fun l => compN n m l (x l) u) (m * (n * n))

theorem lawX_tot (x : ℕ → ℚ) (u : ℕ) : tot (lawX n m x u) = 1 :=
  comp_tot _ _ _ fun l _ => compN_tot n m l (x l) u

theorem lawX_NN {x : ℕ → ℚ} (hx : ∀ l, |x l| ≤ 1) (u : ℕ) : NN (lawX n m x u) :=
  comp_NN _ _ _ fun l _ => compN_NN n m l (hx l) u

theorem lawX_W (x : ℕ → ℚ) (u v t : ℕ) (ht : t ≤ m) :
    W (lawX n m x u) (lawX n m x v) t =
      ∑ l ∈ range (m * (n * n)), (∏ l' ∈ range l, T (compN n m l' (x l') u)
        (compN n m l' (x l') v) t) * W (compN n m l (x l) u) (compN n m l (x l) v) t :=
  (comp_formula _ _ _ t _ fun l hl => ⟨compN_tot n m l (x l) u, compN_tot n m l (x l) v,
    compN_pair n m (tK_lt n m hl) (x l) u v ht⟩).1

/-- **Exact realization of small margin arrays by rational laws.** -/
theorem exists_laws_exact :
    ∃ ε : ℚ, 0 < ε ∧ ∀ w : ℕ → ℕ → ℕ → ℚ, (∀ i j t, |w i j t| ≤ ε) →
      ∃ x : ℕ → ℚ, (∀ l, |x l| ≤ 1) ∧
        ∀ i j t, i < j → j < n → 1 ≤ t → t ≤ m →
          W (lawX n m x i) (lawX n m x j) t = w i j t := by
  set N := m * (n * n) with hN
  have hlip : ∀ k l : ℕ, ∃ M : ℚ, 0 ≤ M ∧ ∀ y : ℚ, |y| ≤ 1 →
      |W (compN n m l 0 (iK n k) + algebraMap ℚ R y * compB n m l (iK n k))
        (compN n m l 0 (jK n k) + algebraMap ℚ R y * compB n m l (jK n k)) (tK n k + 1)|
        ≤ M * |y| := fun k l =>
    W_lip _ _ _ _ _ (W_eq_zero_of_symm (refl_compN0 n m l _) (refl_compN0 n m l _) _)
  choose Mf hMf0 hMf using hlip
  set M := ∑ k ∈ range N, ∑ l ∈ range N, Mf k l
  have hMle : ∀ k < N, ∀ l < N, Mf k l ≤ M := fun k hk l hl =>
    (Finset.single_le_sum (f := fun l => Mf k l) (fun l _ => hMf0 k l)
      (Finset.mem_range.2 hl)).trans
      (Finset.single_le_sum (f := fun k => ∑ l ∈ range N, Mf k l)
        (fun k _ => Finset.sum_nonneg fun l _ => hMf0 k l) (Finset.mem_range.2 hk))
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hMf0 k l
  obtain ⟨ε, hε, H⟩ := solve_triangular N
    (fun k l y => T (compN n m l y (iK n k)) (compN n m l y (jK n k)) (tK n k + 1))
    (fun k l y => W (compN n m l y (iK n k)) (compN n m l y (jK n k)) (tK n k + 1))
    (fun k => iK n k < jK n k)
    (fun k => 2 * ((tK n k : ℚ) + 1) * (1/8) ^ (2 * (tK n k + 1)))
    (2 * (1/8) ^ (2 * m)) ((1/16) ^ m) M (by positivity) (by positivity) hM
    (fun k hk hak l hl hkl y => Wf_zero n m hak (tK_lt n m hk) (tK_lt n m hl) hkl y)
    (fun k hk hak y => Wf_diag n m hak (tK_lt n m hk) y)
    (fun k hk _ => by
      have ht := tK_lt n m hk
      have h1 : ((1 : ℚ)/8) ^ (2 * m) ≤ (1/8) ^ (2 * (tK n k + 1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : (0 : ℚ) ≤ (tK n k : ℚ) := by positivity
      have h3 : (0 : ℚ) ≤ (1/8) ^ (2 * (tK n k + 1)) := by positivity
      nlinarith)
    (fun k hk l hl y hy => T_bounds (compN_NN n m l hy _) (compN_NN n m l hy _)
      (compN_tot n m l y _) (compN_tot n m l y _) (compN_coeff0 n m l hy _)
      (compN_coeff0 n m l hy _) (by have := tK_lt n m hk; omega))
    (fun k hk l hl y hy => by
      rw [compN_affine n m l y (iK n k), compN_affine n m l y (jK n k)]
      exact (hMf k l y hy).trans (mul_le_mul_of_nonneg_right (hMle k hk l hl) (abs_nonneg y)))
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨x, hx, hsol⟩ := H (fun k => w (iK n k) (jK n k) (tK n k + 1)) (fun k => hw _ _ _)
  refine ⟨x, hx, fun i j t hij hjn ht1 htm => ?_⟩
  obtain ⟨e1, e2, e3⟩ := enc_K n (t := t - 1) (by omega : i < n) hjn
  have hk := enc_lt n m (t := t - 1) (by omega) (by omega : i < n) hjn
  have := hsol _ hk (by rw [e2, e3]; exact hij)
  rw [e1, e2, e3, show t - 1 + 1 = t by omega] at this
  rw [lawX_W n m x i j t htm]
  exact this

end Construction


/-! ## Refinement (small tie probability) and shift (positive labels) -/

theorem NN_refl {b : R} (hb : NN b) : NN (refl b) := NN_mapDomain (fun z : ℤ => -z) hb

theorem T_nonneg {a b : R} (ha : NN a) (hb : NN b) (t : ℕ) : 0 ≤ T a b t :=
  NN_mul (NN_pow ha t) (NN_pow (NN_mapDomain _ hb) t) 0

theorem T_le_one {a b : R} (ha : NN a) (hb : NN b) (hta : tot a = 1) (htb : tot b = 1)
    (t : ℕ) : T a b t ≤ 1 := by
  have := coeff_le_tot (NN_mul (NN_pow ha t) (NN_pow (NN_refl hb) t)) 0
  rwa [tot_pow_mul_refl hta htb] at this

theorem coeff_mul_le_tot {x y : R} (hx : NN x) {B : ℚ} (hB : ∀ v, y.coeff v ≤ B) (g : ℤ) :
    (x * y).coeff g ≤ tot x * B := by
  rw [coeff_mul_apply_left, tot_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hB _) (hx h)

/-- The uniform law on `{0, …, L-1}`. -/
noncomputable def unif (L : ℕ) : R := ∑ h ∈ range L, single (h : ℤ) ((1 : ℚ) / L)

theorem unif_tot {L : ℕ} (hL : 0 < L) : tot (unif L) = 1 := by
  rw [unif, map_sum]
  simp_rw [tot_single]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (L : ℚ) ≠ 0 := by positivity
  field_simp

theorem unif_NN (L : ℕ) : NN (unif L) := NN_sum fun _ _ => NN_single _ (by positivity)

theorem unif_supp (L : ℕ) : SuppIn (fun z : ℤ => |z| ≤ L) (unif L) :=
  SuppIn_sum fun h hh => SuppIn_single (P := fun z : ℤ => |z| ≤ L)
    (by have := Finset.mem_range.mp hh; rw [abs_of_nonneg (by positivity)]; omega) _

theorem refl_coeff (d : R) (v : ℤ) : (refl d).coeff v = d.coeff (-v) := by
  have hinj : Function.Injective (fun z : ℤ => -z) := fun u v huv => by simpa using huv
  rw [refl_apply, coeff_mapDomain]
  have := Finsupp.mapDomain_apply_of_injective hinj d.coeff (-v)
  simpa using this

theorem unif_coeff_le (L : ℕ) (v : ℤ) : (unif L).coeff v ≤ 1 / L := by
  classical
  rw [unif, coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.filter (fun h : ℕ => (h : ℤ) = v) (range L)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => by
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      exact_mod_cast h1.trans h2.symm
  have : ((Finset.filter (fun h : ℕ => (h : ℤ) = v) (range L)).card : ℚ) ≤ 1 := by
    exact_mod_cast hc
  calc _ ≤ 1 * ((1 : ℚ) / L) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := one_mul _

theorem T_unif_le {L : ℕ} (hL : 0 < L) {t : ℕ} (ht : 1 ≤ t) : T (unif L) (unif L) t ≤ 1 / L := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [T, pow_succ (refl _), ← mul_assoc]
  have h := coeff_mul_le_tot (NN_mul (NN_pow (unif_NN L) (s + 1))
    (NN_pow (NN_refl (unif_NN L)) s)) (y := refl (unif L)) (B := 1 / L)
    (fun v => by rw [refl_coeff]; exact unif_coeff_le L _) 0
  rwa [map_mul, map_pow, map_pow, tot_refl, unif_tot hL, one_pow, one_pow, one_mul,
    one_mul] at h

/-- Refinement: `unif L * sc Q a` keeps every margin and scales tie probabilities by
`T (unif L) (unif L) t`. For `1 ≤ t ≤ m` this factor is at most `1/L`. -/
theorem refine_step {L : ℕ} (hL : 0 < L) {m : ℕ} (a b : R) {t : ℕ} (htm : t ≤ m) :
    W (unif L * sc (2 * m * L + 1) a) (unif L * sc (2 * m * L + 1) b) t = W a b t ∧
      T (unif L * sc (2 * m * L + 1) a) (unif L * sc (2 * m * L + 1) b) t =
        T a b t * T (unif L) (unif L) t := by
  have hs : SuppIn (fun z : ℤ => |z| < 2 * m * L + 1) (unif L ^ t * refl (unif L) ^ t) := by
    refine SuppIn_mono (fun z hz => ?_) (SuppIn_pair (unif_supp L) (unif_supp L) t)
    have : (t : ℤ) ≤ m := by exact_mod_cast htm
    have : 2 * (t : ℤ) * L ≤ 2 * m * L := by nlinarith
    linarith
  obtain ⟨e1, e2⟩ := comp_step a b (unif L) (unif L) t hs (unif_tot hL) (unif_tot hL)
  rw [e1, W_self, mul_zero, add_zero]
  exact ⟨rfl, e2⟩

theorem shift_step (s : ℤ) (a b : R) (t : ℕ) :
    W (single s 1 * a) (single s 1 * b) t = W a b t ∧
      T (single s 1 * a) (single s 1 * b) t = T a b t := by
  have e : (single s 1 * a) ^ t * refl (single s 1 * b) ^ t = a ^ t * refl b ^ t := by
    rw [map_mul, refl_single, mul_pow, mul_pow, single_pow, single_pow]
    have : single (t • s) ((1 : ℚ) ^ t) * single (t • -s) ((1 : ℚ) ^ t) = (1 : R) := by
      rw [single_mul_single, one_pow, mul_one, smul_neg, add_neg_cancel, one_def]
    calc single (t • s) ((1 : ℚ) ^ t) * a ^ t * (single (t • -s) ((1 : ℚ) ^ t) * refl b ^ t)
        = (single (t • s) ((1 : ℚ) ^ t) * single (t • -s) ((1 : ℚ) ^ t)) * (a ^ t * refl b ^ t) := by
          ring
      _ = a ^ t * refl b ^ t := by rw [this, one_mul]
  exact ⟨by rw [W, W, e], by rw [T, T, e]⟩

theorem exists_bound (x : R) : ∃ B : ℤ, 0 ≤ B ∧ SuppIn (fun z : ℤ => |z| ≤ B) x :=
  ⟨∑ v ∈ x.coeff.support, |v|, Finset.sum_nonneg fun v _ => abs_nonneg v, fun _v hv =>
    Finset.single_le_sum (f := fun v : ℤ => |v|) (fun v _ => abs_nonneg v) hv⟩

/-- **Exact margins, small ties, positive labels (law form).** -/
theorem exists_laws_refined (n m : ℕ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ w : ℕ → ℕ → ℕ → ℚ, (∀ i j t, |w i j t| ≤ ε) →
      ∀ δ : ℚ, 0 < δ → ∃ μ : ℕ → R,
        (∀ u, NN (μ u) ∧ tot (μ u) = 1) ∧ (∀ u < n, SuppIn (fun z : ℤ => 0 < z) (μ u)) ∧
        (∀ i j t, i < j → j < n → 1 ≤ t → t ≤ m → W (μ i) (μ j) t = w i j t) ∧
        (∀ i j t, 1 ≤ t → t ≤ m → T (μ i) (μ j) t ≤ δ) := by
  obtain ⟨ε, hε, H⟩ := exists_laws_exact n m
  refine ⟨ε, hε, fun w hw δ hδ => ?_⟩
  obtain ⟨x, hx, hW⟩ := H w hw
  set L := δ.den
  have hL0 : 0 < L := δ.den_pos
  have hLδ : 1 / (L : ℚ) ≤ δ := by
    rw [div_le_iff₀ (by positivity), Rat.mul_den_eq_num]
    have : 0 < δ.num := Rat.num_pos.mpr hδ
    exact_mod_cast this
  set ν : ℕ → R := fun u => unif L * sc (2 * m * L + 1) (lawX n m x u)
  choose B hB0 hB using fun u => exists_bound (ν u)
  set s : ℤ := ∑ u ∈ range n, B u + 1
  refine ⟨fun u => single s 1 * ν u, fun u => ⟨?_, ?_⟩, fun u hu => ?_, fun i j t hij hjn ht1 htm => ?_,
    fun i j t ht1 htm => ?_⟩
  · exact NN_mul (NN_single _ zero_le_one) (NN_mul (unif_NN L) (NN_mapDomain _ (lawX_NN n m hx u)))
  · rw [map_mul, map_mul, tot_single, tot_sc, unif_tot hL0, lawX_tot, one_mul, one_mul]
  · refine SuppIn_mul (P1 := fun z : ℤ => z = s) (P2 := fun z : ℤ => |z| ≤ B u)
      (fun a b ha hb => ?_) (SuppIn_single (P := fun z : ℤ => z = s) rfl _) (hB u)
    have hBu : B u ≤ ∑ u ∈ range n, B u :=
      Finset.single_le_sum (f := B) (fun u _ => hB0 u) (Finset.mem_range.2 hu)
    have := neg_abs_le b
    rw [ha]; simp only [s]; linarith
  · dsimp only
    rw [(shift_step _ _ _ _).1, (refine_step hL0 _ _ htm).1]
    exact hW i j t hij hjn ht1 htm
  · dsimp only
    rw [(shift_step _ _ _ _).2, (refine_step hL0 _ _ htm).2]
    have h1 := T_le_one (lawX_NN n m hx i) (lawX_NN n m hx j) (lawX_tot n m x i) (lawX_tot n m x j) t
    have h2 := T_nonneg (lawX_NN n m hx i) (lawX_NN n m hx j) t
    have h3 := T_unif_le hL0 ht1
    have h4 := T_nonneg (unif_NN L) (unif_NN L) t
    calc _ ≤ 1 * T (unif L) (unif L) t := mul_le_mul_of_nonneg_right h1 h4
      _ ≤ δ := by rw [one_mul]; exact h3.trans hLδ


/-! ## Dice: labels, rolls and probabilities as normalized counts -/

/-- Sum of the labels shown when the die `D` (with `F` faces) is rolled `t` times with
outcomes `ω`. -/
def rollSum {F t : ℕ} (D : Fin F → ℕ) (ω : Fin t → Fin F) : ℕ := ∑ s, D (ω s)

/-- `Pr(S_D(t) > S_E(t))`: independent uniform rolls of `D` and `E`, `t` times each. -/
noncomputable def winProb {F : ℕ} (D E : Fin F → ℕ) (t : ℕ) : ℚ :=
  ((Finset.univ.filter fun p : (Fin t → Fin F) × (Fin t → Fin F) =>
      rollSum E p.2 < rollSum D p.1).card : ℚ) / (F : ℚ) ^ (2 * t)

/-- `Pr(S_D(t) < S_E(t))`. -/
noncomputable def lossProb {F : ℕ} (D E : Fin F → ℕ) (t : ℕ) : ℚ :=
  ((Finset.univ.filter fun p : (Fin t → Fin F) × (Fin t → Fin F) =>
      rollSum D p.1 < rollSum E p.2).card : ℚ) / (F : ℚ) ^ (2 * t)

/-- `Pr(S_D(t) = S_E(t))`. -/
noncomputable def drawProb {F : ℕ} (D E : Fin F → ℕ) (t : ℕ) : ℚ :=
  ((Finset.univ.filter fun p : (Fin t → Fin F) × (Fin t → Fin F) =>
      rollSum D p.1 = rollSum E p.2).card : ℚ) / (F : ℚ) ^ (2 * t)

/-- The margin `Pr(S_D(t) > S_E(t)) - Pr(S_D(t) < S_E(t))`. -/
noncomputable def margin {F : ℕ} (D E : Fin F → ℕ) (t : ℕ) : ℚ :=
  winProb D E t - lossProb D E t

/-- The law of a fair die. -/
noncomputable def lawD {F : ℕ} (D : Fin F → ℕ) : R := ∑ f, single ((D f : ℕ) : ℤ) ((1 : ℚ) / F)

theorem lawD_pow {F : ℕ} (D : Fin F → ℕ) (t : ℕ) :
    lawD D ^ t = ∑ ω : Fin t → Fin F, single ((rollSum D ω : ℕ) : ℤ) (((1 : ℚ) / F) ^ t) := by
  classical
  rw [← Fin.prod_const, lawD, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [prod_single, Finset.prod_const, Finset.card_univ, Fintype.card_fin, rollSum, Nat.cast_sum]

theorem lawD_prod {F : ℕ} (D E : Fin F → ℕ) (t : ℕ) :
    lawD D ^ t * refl (lawD E) ^ t = ∑ p : (Fin t → Fin F) × (Fin t → Fin F),
      single ((rollSum D p.1 : ℤ) - rollSum E p.2) (((1 : ℚ) / F) ^ t * ((1 : ℚ) / F) ^ t) := by
  rw [← map_pow, lawD_pow, lawD_pow, map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [refl_single, single_mul_single, sub_eq_add_neg]

theorem sign_sub_nat (a b : ℕ) : ((Int.sign ((a : ℤ) - b) : ℤ) : ℚ) =
    (if b < a then 1 else 0) - (if a < b then 1 else 0) := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg (by omega), ite_eq_right (by omega), ite_eq_left h]; norm_num
  · simp
  · rw [Int.sign_eq_one_of_pos (by omega), ite_eq_left h, ite_eq_right (by omega)]; norm_num

theorem sq_inv_pow (F t : ℕ) : ((1 : ℚ) / F) ^ t * ((1 : ℚ) / F) ^ t = 1 / (F : ℚ) ^ (2 * t) := by
  rw [← pow_add, ← two_mul, one_div_pow]

/-- **Bridge 1.** The counting margin of two fair dice is the margin `W` of their laws. -/
theorem margin_eq_W {F : ℕ} (D E : Fin F → ℕ) (t : ℕ) :
    margin D E t = W (lawD D) (lawD E) t := by
  rw [W, lawD_prod, map_sum]
  have hs : ∀ p : (Fin t → Fin F) × (Fin t → Fin F),
      ell (single ((rollSum D p.1 : ℤ) - rollSum E p.2) (((1 : ℚ) / F) ^ t * ((1 : ℚ) / F) ^ t)) =
        1 / (F : ℚ) ^ (2 * t) * ((if rollSum E p.2 < rollSum D p.1 then 1 else 0) -
          (if rollSum D p.1 < rollSum E p.2 then 1 else 0)) := by
    intro p; rw [ell_single, sign_sub_nat, sq_inv_pow]
  rw [Finset.sum_congr rfl fun p _ => hs p, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.sum_boole, margin, winProb, lossProb]
  ring

/-- **Bridge 2.** The counting draw probability is the tie probability `T` of the laws. -/
theorem drawProb_eq_T {F : ℕ} (D E : Fin F → ℕ) (t : ℕ) :
    drawProb D E t = T (lawD D) (lawD E) t := by
  classical
  rw [T, lawD_prod, coeff_sum, Finsupp.finsetSum_apply]
  have hs : ∀ p : (Fin t → Fin F) × (Fin t → Fin F),
      (single ((rollSum D p.1 : ℤ) - rollSum E p.2)
        (((1 : ℚ) / F) ^ t * ((1 : ℚ) / F) ^ t)).coeff 0 =
        1 / (F : ℚ) ^ (2 * t) * (if rollSum D p.1 = rollSum E p.2 then 1 else 0) := by
    intro p
    rw [coeff_single, Finsupp.single_apply, sq_inv_pow]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [Finset.sum_congr rfl fun p _ => hs p, ← Finset.mul_sum, Finset.sum_boole, drawProb]
  ring

theorem probs_sum {F : ℕ} (hF : 0 < F) (D E : Fin F → ℕ) (t : ℕ) :
    winProb D E t + lossProb D E t + drawProb D E t = 1 := by
  have h : ∀ p : (Fin t → Fin F) × (Fin t → Fin F),
      ((if rollSum E p.2 < rollSum D p.1 then 1 else 0) +
        (if rollSum D p.1 < rollSum E p.2 then 1 else 0) +
        (if rollSum D p.1 = rollSum E p.2 then 1 else 0) : ℚ) = 1 := by
    intro p; split_ifs <;> first | (exfalso; omega) | norm_num
  have hsum := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => h p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
    Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    nsmul_eq_mul, mul_one] at hsum
  simp only [Fintype.card_fin] at hsum
  have hFp : (0 : ℚ) < (F : ℚ) ^ (2 * t) := by positivity
  rw [winProb, lossProb, drawProb, ← add_div, ← add_div, div_eq_one_iff_eq hFp.ne', hsum]
  push_cast; ring

/-- **Bridge 3.** Rational laws with positive integer support come from fair dice with a
common number of faces. -/
theorem dice_of_laws {n : ℕ} (μ : Fin n → R) (hNN : ∀ i, NN (μ i)) (htot : ∀ i, tot (μ i) = 1)
    (hpos : ∀ i, SuppIn (fun z : ℤ => 0 < z) (μ i)) :
    ∃ F : ℕ, 0 < F ∧ ∃ D : Fin n → Fin F → ℕ, (∀ i f, 0 < D i f) ∧ ∀ i, lawD (D i) = μ i := by
  classical
  set Dn : ℕ := ∏ i, ∏ v ∈ (μ i).coeff.support, ((μ i).coeff v).den with hDn_def
  have hDn : 0 < Dn := Finset.prod_pos fun i _ => Finset.prod_pos fun v _ => Rat.den_pos _
  have hdvd : ∀ i, ∀ v ∈ (μ i).coeff.support, ((μ i).coeff v).den ∣ Dn := fun i v hv =>
    (Finset.dvd_prod_of_mem _ hv).trans (Finset.dvd_prod_of_mem
      (fun i => ∏ v ∈ (μ i).coeff.support, ((μ i).coeff v).den) (Finset.mem_univ i))
  set cnt : Fin n → ℤ → ℕ := fun i v => ((μ i).coeff v).num.toNat * (Dn / ((μ i).coeff v).den)
    with hcnt_def
  have hcnt : ∀ i, ∀ v ∈ (μ i).coeff.support, (cnt i v : ℚ) = (μ i).coeff v * Dn := by
    intro i v hv
    have hq := Rat.mul_den_eq_num ((μ i).coeff v)
    have hnn : 0 ≤ ((μ i).coeff v).num := Rat.num_nonneg.mpr (hNN i v)
    have hc : ((((μ i).coeff v).num.toNat : ℕ) : ℚ) = (((μ i).coeff v).num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    obtain ⟨k, hk⟩ := hdvd i v hv
    simp only [hcnt_def]
    rw [hk, Nat.mul_div_cancel_left _ (Rat.den_pos _), Nat.cast_mul, Nat.cast_mul, hc, ← hq]
    ring
  have hcard : ∀ i, Fintype.card (Σ v : (μ i).coeff.support, Fin (cnt i v)) = Dn := by
    intro i
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [Finset.sum_coe_sort (μ i).coeff.support (cnt i)]
    have : ((∑ v ∈ (μ i).coeff.support, cnt i v : ℕ) : ℚ) = Dn := by
      push_cast
      rw [Finset.sum_congr rfl (hcnt i), ← Finset.sum_mul]
      have := htot i
      rw [tot_apply, Finsupp.sum] at this
      rw [this, one_mul]
    exact_mod_cast this
  let e : ∀ i, (Σ v : (μ i).coeff.support, Fin (cnt i v)) ≃ Fin Dn :=
    fun i => Fintype.equivFinOfCardEq (hcard i)
  refine ⟨Dn, hDn, fun i f => ((e i).symm f).1.1.toNat, fun i f => ?_, fun i => ?_⟩
  · have := hpos i _ ((e i).symm f).1.2
    show 0 < (((e i).symm f).1.1).toNat
    omega
  · rw [lawD]
    rw [Equiv.sum_comp (e i).symm (fun s : (Σ v : (μ i).coeff.support, Fin (cnt i v)) =>
      single (((s.1.1.toNat : ℕ) : ℤ)) ((1 : ℚ) / Dn)), Fintype.sum_sigma]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_coe_sort (μ i).coeff.support
      (fun v => cnt i v • single (((v.toNat : ℕ) : ℤ)) ((1 : ℚ) / Dn))]
    conv_rhs => rw [eq_sum_single (μ i)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv0 : 0 ≤ v := (hpos i v hv).le
    rw [Int.toNat_of_nonneg hv0, smul_single, nsmul_eq_mul, hcnt i v hv]
    have : (Dn : ℚ) ≠ 0 := by positivity
    congr 1
    field_simp


/-! ## Main theorems -/

/-- **Exact realization by fair dice.** For every `n` and `m` there is `ε > 0` such that every
antisymmetric array of rational margins `w i j t` with `|w i j t| ≤ ε` (for `1 ≤ t ≤ m`) is realized exactly, for
all roll counts `1 ≤ t ≤ m`, by `n` fair dice with a common number of faces and positive integer
labels; moreover all draw probabilities can be made at most any prescribed `δ > 0`. -/
theorem exists_dice_exact_margins (n m : ℕ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ w : Fin n → Fin n → ℕ → ℚ, (∀ i j t, w j i t = - w i j t) →
      (∀ i j t, 1 ≤ t → t ≤ m → |w i j t| ≤ ε) → ∀ δ : ℚ, 0 < δ →
        ∃ F : ℕ, 0 < F ∧ ∃ D : Fin n → Fin F → ℕ, (∀ i f, 0 < D i f) ∧
          ∀ i j t, 1 ≤ t → t ≤ m →
            margin (D i) (D j) t = w i j t ∧ drawProb (D i) (D j) t ≤ δ := by
  obtain ⟨ε, hε, H⟩ := exists_laws_refined n m
  refine ⟨ε, hε, fun w hanti hw δ hδ => ?_⟩
  set w' : ℕ → ℕ → ℕ → ℚ := fun i j t =>
    if h : i < n ∧ j < n ∧ 1 ≤ t ∧ t ≤ m then w ⟨i, h.1⟩ ⟨j, h.2.1⟩ t else 0 with hw'_def
  have hw' : ∀ i j : Fin n, ∀ t, 1 ≤ t → t ≤ m → w' i j t = w i j t := fun i j t h1 h2 => by
    simp [hw'_def, i.isLt, j.isLt, h1, h2]
  have hw'b : ∀ i j t, |w' i j t| ≤ ε := fun i j t => by
    simp only [hw'_def]
    split_ifs with h
    · exact hw _ _ _ h.2.2.1 h.2.2.2
    · rw [abs_zero]; exact hε.le
  obtain ⟨μ, hμ, hpos, hW, hT⟩ := H w' hw'b δ hδ
  obtain ⟨F, hF, D, hDpos, hD⟩ := dice_of_laws (fun i : Fin n => μ i) (fun i => (hμ i).1)
    (fun i => (hμ i).2) (fun i => hpos i i.isLt)
  refine ⟨F, hF, D, hDpos, fun i j t ht1 htm => ⟨?_, ?_⟩⟩
  · rw [margin_eq_W, hD, hD]
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · rw [hW i j t h j.isLt ht1 htm, hw' i j t ht1 htm]
    · have hij : i = j := Fin.ext h
      subst hij
      rw [W_self]
      have := hanti i i t
      linarith
    · rw [W_swap, hW j i t h i.isLt ht1 htm, hw' j i t ht1 htm, hanti, neg_neg]
  · rw [drawProb_eq_T, hD, hD]
    exact hT i j t ht1 htm

/-- **Jeffries dice tournaments (sign form).** For every `n`, `m` and every antisymmetric
prescription `σ i j t ∈ {+1, 0, -1}` there are `n` fair dice with a common number of faces and
positive integer labels such that, for every `1 ≤ t ≤ m`, the margin
`Pr(S_i(t) > S_j(t)) - Pr(S_i(t) < S_j(t))` has sign `σ i j t`; when `σ i j t = 1` the die `i`
even wins with probability greater than `1/2`. -/
theorem exists_dice_sign_pattern (n m : ℕ) (σ : Fin n → Fin n → ℕ → SignType)
    (hσ : ∀ i j t, σ j i t = - σ i j t) :
    ∃ F : ℕ, 0 < F ∧ ∃ D : Fin n → Fin F → ℕ, (∀ i f, 0 < D i f) ∧
      ∀ i j t, 1 ≤ t → t ≤ m →
        SignType.sign (margin (D i) (D j) t) = σ i j t ∧
          (σ i j t = 1 → 1 / 2 < winProb (D i) (D j) t) := by
  obtain ⟨ε, hε, H⟩ := exists_dice_exact_margins n m
  have hσb : ∀ i j t, |((σ i j t : SignType) : ℚ)| ≤ 1 := fun i j t => by
    rcases σ i j t with _ | _ | _ <;> simp
  obtain ⟨F, hF, D, hDpos, hD⟩ := H (fun i j t => ε * (σ i j t : ℚ))
    (fun i j t => by simp only [hσ i j t, SignType.coe_neg]; ring)
    (fun i j t _ _ => by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |((σ i j t : SignType) : ℚ)| ≤ ε * 1 := mul_le_mul_of_nonneg_left (hσb i j t) hε.le
        _ = ε := mul_one ε)
    (ε / 2) (by positivity)
  refine ⟨F, hF, D, hDpos, fun i j t ht1 htm => ?_⟩
  obtain ⟨hm, hd⟩ := hD i j t ht1 htm
  refine ⟨?_, fun h1 => ?_⟩
  · rw [hm]
    rcases hs : σ i j t with _ | _ | _
    · simp
    · simp [sign_neg (neg_lt_zero.mpr hε)]
    · simp [sign_pos hε]
  · rw [h1, SignType.coe_one, mul_one] at hm
    have hsum := probs_sum hF (D i) (D j) t
    rw [margin] at hm
    linarith


end JeffriesDiceTournaments
