import Conjectures.FredericksonYepremyanOddAffine.Basic

/-!
# Minimal-length robustness

Section 3 of `results/frederickson-yepremyan-odd-affine/PROOF.md`: weights, robust vectors,
Lemma 3.1 (`lemma_3_1`) and Corollary 3.2 (`corollary_3_2`).
-/

namespace FredericksonYepremyanOddAffine

open Finset
open scoped Classical

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {ι : Type*} [Fintype ι]

/-- The tuples `x ∈ B ^ ι` with `∑ i, lam i • x i ∈ Z`. -/
noncomputable def solSet (lam : ι → F) (B Z : Finset V) : Finset (ι → V) :=
  (Fintype.piFinset fun _ => B).filter fun x => ∑ i, lam i • x i ∈ Z

/-- The weight `w_lam(Z)`: the number of tuples in `B ^ ι` whose `lam`-sum lies in `Z`. -/
noncomputable def weight (lam : ι → F) (B Z : Finset V) : ℕ := (solSet lam B Z).card

theorem mem_solSet {lam : ι → F} {B Z : Finset V} {x : ι → V} :
    x ∈ solSet lam B Z ↔ (∀ i, x i ∈ B) ∧ ∑ i, lam i • x i ∈ Z := by
  simp [solSet, Fintype.mem_piFinset]

/-- The weight of a set is the sum of the weights of its members. -/
theorem weight_eq_sum (lam : ι → F) (B Z : Finset V) :
    weight lam B Z = ∑ z ∈ Z, weight lam B {z} := by
  unfold weight
  rw [card_eq_sum_card_fiberwise (f := fun x => ∑ i, lam i • x i) (t := Z)
    fun x hx => (mem_solSet.1 hx).2]
  refine sum_congr rfl fun z hz => congrArg card ?_
  ext x
  simp only [mem_filter, mem_solSet, mem_singleton]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hz⟩, h2⟩

/-- `z` is `(δ, lam)`-robust for `B`: each further equation not proportional to `lam` holds on
fewer than a `δ`-fraction of the representations of `z`. -/
def Robust (δ : ℝ) (lam : ι → F) (B : Finset V) (z : V) : Prop :=
  ∀ (y : V) (mu : ι → F), (¬ ∃ c : F, mu = c • lam) →
    (((solSet lam B {z}).filter fun x => ∑ i, mu i • x i = y).card : ℝ) < δ * weight lam B {z}

/-- `γ_j = (δ / (4 q ^ s)) ^ (s - j)`. -/
noncomputable def gam (q s : ℕ) (δ : ℝ) (j : ℕ) : ℝ := (δ / (4 * (q : ℝ) ^ s)) ^ (s - j)

/-- `η = γ₁ / 4`. -/
noncomputable def eta (q s : ℕ) (δ : ℝ) : ℝ := gam q s δ 1 / 4

/-- `ε_j = η ^ j`. -/
noncomputable def eps (q s : ℕ) (δ : ℝ) (j : ℕ) : ℝ := eta q s δ ^ j

variable (F) in
/-- The property `(P_l)`. -/
def PropP (q s : ℕ) (δ : ℝ) (B : Finset V) (l : ℕ) : Prop :=
  ∃ lam : Fin l → F, (∀ i, lam i ≠ 0) ∧ ∃ Z : Finset V,
    (Z.card : ℝ) ≤ eps q s δ l * (B.card : ℝ) ^ l ∧ gam q s δ l * (B.card : ℝ) ^ l ≤ weight lam B Z

omit [AddCommGroup V] in
theorem card_pi_const {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Finset V) :
    (Fintype.piFinset fun _ : κ => B).card = B.card ^ Fintype.card κ := by
  rw [Fintype.card_piFinset, prod_const, card_univ]

section constants

variable {q s : ℕ} {δ : ℝ}

theorem rho_pos (hq : 1 ≤ q) (hδ : 0 < δ) : 0 < δ / (4 * (q : ℝ) ^ s) := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  positivity

theorem rho_le_one (hq : 1 ≤ q) (hδ1 : δ ≤ 1) : δ / (4 * (q : ℝ) ^ s) ≤ 1 := by
  have h : (1 : ℝ) ≤ (q : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hq)
  rw [div_le_one (by positivity)]
  linarith

theorem gam_pos (hq : 1 ≤ q) (hδ : 0 < δ) (j : ℕ) : 0 < gam q s δ j := pow_pos (rho_pos hq hδ) _

theorem gam_mono (hq : 1 ≤ q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {i j : ℕ} (h : i ≤ j) :
    gam q s δ i ≤ gam q s δ j :=
  pow_le_pow_of_le_one (rho_pos hq hδ).le (rho_le_one hq hδ1) (by omega)

theorem gam_le_one (hq : 1 ≤ q) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (j : ℕ) : gam q s δ j ≤ 1 :=
  pow_le_one₀ (rho_pos hq hδ).le (rho_le_one hq hδ1)

theorem eta_pos (hq : 1 ≤ q) (hδ : 0 < δ) : 0 < eta q s δ := by
  have := gam_pos (s := s) hq hδ 1
  unfold eta; positivity

theorem eps_pos (hq : 1 ≤ q) (hδ : 0 < δ) (j : ℕ) : 0 < eps q s δ j := pow_pos (eta_pos hq hδ) _

end constants

/-- If `(P_t)` fails, small sets have small weight for every index type with `t` elements. -/
theorem weight_lt_of_not_propP {q s : ℕ} {δ : ℝ} {B : Finset V} {κ : Type*} [Fintype κ]
    (h : ¬ PropP F q s δ B (Fintype.card κ)) (lam : κ → F) (hlam : ∀ i, lam i ≠ 0) (Z : Finset V)
    (hZ : (Z.card : ℝ) ≤ eps q s δ (Fintype.card κ) * (B.card : ℝ) ^ Fintype.card κ) :
    (weight lam B Z : ℝ) < gam q s δ (Fintype.card κ) * (B.card : ℝ) ^ Fintype.card κ := by
  by_contra hcon
  push Not at hcon
  let e := Fintype.equivFin κ
  refine h ⟨lam ∘ e.symm, fun i => hlam _, Z, hZ, hcon.trans_eq ?_⟩
  norm_cast
  unfold weight
  refine card_equiv (e.arrowCongr (Equiv.refl V)) fun x => ?_
  simp only [mem_solSet, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  rw [← e.symm.sum_comp fun i => lam i • x i]
  refine and_congr_left fun _ => ?_
  exact e.symm.forall_congr_right.symm

/-- The fibre estimate in the proof of Lemma 3.1. -/
theorem fibre_bound [Fintype V] {q s : ℕ} {δ : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) {B : Finset V}
    (hB : B.Nonempty) {l : ℕ} (hmin : ∀ t, 1 ≤ t → t < l → ¬ PropP F q s δ B t)
    (lam mu : Fin l → F) (hlam : ∀ i, lam i ≠ 0) (hmu : ∃ i, mu i ≠ 0) (hmu0 : ∃ i, mu i = 0)
    (Z : Finset V) (hZ : (Z.card : ℝ) ≤ eps q s δ l * (B.card : ℝ) ^ l) (yf : V → V) :
    ∃ t, 1 ≤ t ∧ t < l ∧
    (((solSet lam B Z).filter fun x => ∑ i, mu i • x i = yf (∑ i, lam i • x i)).card : ℝ) ≤
      (gam q s δ t + gam q s δ (l - t)) * (B.card : ℝ) ^ l := by
  let T := {i : Fin l // mu i ≠ 0}
  let Tc := {i : Fin l // ¬ mu i ≠ 0}
  have hcards : Fintype.card T + Fintype.card Tc = l := by
    have := Fintype.card_subtype_compl (fun i : Fin l => mu i ≠ 0)
    have h2 := Fintype.card_subtype_le (fun i : Fin l => mu i ≠ 0)
    rw [Fintype.card_fin] at this h2
    change Fintype.card {i : Fin l // mu i ≠ 0} + Fintype.card {i : Fin l // ¬ mu i ≠ 0} = l
    omega
  have hT : 1 ≤ Fintype.card T := by
    obtain ⟨i, hi⟩ := hmu
    exact Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩
  have hTc : 1 ≤ Fintype.card Tc := by
    obtain ⟨i, hi⟩ := hmu0
    exact Fintype.card_pos_iff.2 ⟨⟨i, not_not.2 hi⟩⟩
  set t := Fintype.card T with ht
  set u := Fintype.card Tc with hu
  have hul : l - t = u := by omega
  refine ⟨t, hT, by omega, ?_⟩
  rw [hul]
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  let Py : V → Finset V := fun y => Z.filter fun z => yf z = y
  let Yl : Finset V := univ.filter fun y => eps q s δ u * (B.card : ℝ) ^ u < (Py y).card
  have hYl : (Yl.card : ℝ) ≤ eps q s δ t * (B.card : ℝ) ^ t := by
    have h1 : (∑ y ∈ Yl, (Py y).card : ℝ) ≤ Z.card := by
      have := card_eq_sum_card_fiberwise (s := Z) (t := (univ : Finset V)) (f := yf)
        fun _ _ => mem_univ _
      rw [this]
      push_cast
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    have h2 : (Yl.card : ℝ) * (eps q s δ u * (B.card : ℝ) ^ u) ≤ ∑ y ∈ Yl, ((Py y).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun y hy => (mem_filter.1 hy).2.le
    have h3 : (0 : ℝ) < eps q s δ u * (B.card : ℝ) ^ u :=
      mul_pos (eps_pos hq hδ u) (pow_pos hb _)
    refine le_of_mul_le_mul_right ((h2.trans h1).trans (hZ.trans_eq ?_)) h3
    unfold eps
    rw [← hcards]
    ring
  let muT : T → F := fun i => mu i
  let laT : T → F := fun i => lam i
  let laC : Tc → F := fun i => lam i
  have hlarge := weight_lt_of_not_propP (hmin t hT (by omega)) muT (fun i => i.2) Yl hYl
  let W := (solSet lam B Z).filter fun x => ∑ i, mu i • x i = yf (∑ i, lam i • x i)
  let rT : (Fin l → V) → T → V := fun x i => x i
  have hmusum : ∀ x : Fin l → V, ∑ i, mu i • x i = ∑ i : T, muT i • rT x i := by
    intro x
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => mu i ≠ 0)]
    have : ∑ i : {i : Fin l // ¬ mu i ≠ 0}, mu i • x i = 0 :=
      sum_eq_zero fun i _ => by rw [not_not.1 i.2, zero_smul]
    rw [this, add_zero]
  have hlasum : ∀ x : Fin l → V, ∑ i, lam i • x i =
      ∑ i : T, laT i • rT x i + ∑ i : Tc, laC i • x i := fun x =>
    (Fintype.sum_subtype_add_sum_subtype (fun i => mu i ≠ 0) fun i => lam i • x i).symm
  have hW : W.card = ∑ a ∈ Fintype.piFinset (fun _ : T => B), (W.filter fun x => rT x = a).card :=
    card_eq_sum_card_fiberwise fun x hx => by
      rw [mem_coe, Fintype.mem_piFinset]
      exact fun i => (mem_solSet.1 (mem_filter.1 hx).1).1 i
  have hfib : ∀ (a : T → V) (S : Finset (Tc → V)),
      (∀ x ∈ W, rT x = a → (fun i : Tc => x i) ∈ S) → (W.filter fun x => rT x = a).card ≤ S.card := by
    intro a S hS
    refine card_le_card_of_injOn (fun x (i : Tc) => x i)
      (fun x hx => hS x (mem_filter.1 hx).1 (mem_filter.1 hx).2) ?_
    intro x hx y hy hxy
    funext i
    by_cases hi : mu i ≠ 0
    · exact congrFun ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) ⟨i, hi⟩
    · exact congrFun hxy ⟨i, hi⟩
  have hterm : ∀ a ∈ Fintype.piFinset (fun _ : T => B),
      ((W.filter fun x => rT x = a).card : ℝ) ≤
        (if ∑ i, muT i • a i ∈ Yl then (B.card : ℝ) ^ u else 0) +
          gam q s δ u * (B.card : ℝ) ^ u := by
    intro a _
    have hg : 0 ≤ gam q s δ u * (B.card : ℝ) ^ u := (mul_pos (gam_pos hq hδ u) (pow_pos hb _)).le
    split_ifs with hy
    · have h1 := hfib a (Fintype.piFinset fun _ : Tc => B) fun x hx _ => by
        rw [Fintype.mem_piFinset]
        exact fun i => (mem_solSet.1 (mem_filter.1 hx).1).1 i
      rw [card_pi_const] at h1
      have h2 : ((W.filter fun x => rT x = a).card : ℝ) ≤ (B.card : ℝ) ^ u := by exact_mod_cast h1
      linarith
    · rw [zero_add]
      let S := (Py (∑ i, muT i • a i)).image fun z => z - ∑ i, laT i • a i
      have hSc : (S.card : ℝ) ≤ eps q s δ u * (B.card : ℝ) ^ u := by
        have h1 : ¬ eps q s δ u * (B.card : ℝ) ^ u < (Py (∑ i, muT i • a i)).card :=
          fun h => hy (mem_filter.2 ⟨mem_univ _, h⟩)
        exact (Nat.cast_le.2 card_image_le).trans (not_lt.1 h1)
      have hsmall := weight_lt_of_not_propP (hmin u hTc (by omega)) laC (fun i => hlam i) S hSc
      refine le_trans ?_ hsmall.le
      refine Nat.cast_le.2 (hfib a (solSet laC B S) fun x hx hxa => ?_)
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hx3, hx4⟩ := mem_solSet.1 hx1
      refine mem_solSet.2 ⟨fun i => hx3 i, mem_image.2 ⟨∑ i, lam i • x i, ?_, ?_⟩⟩
      · refine mem_filter.2 ⟨hx4, ?_⟩
        rw [← hx2, hmusum, hxa]
      · rw [hlasum, hxa, add_sub_cancel_left]
  have hsum : (W.card : ℝ) ≤ ∑ a ∈ Fintype.piFinset (fun _ : T => B),
      ((if ∑ i, muT i • a i ∈ Yl then (B.card : ℝ) ^ u else 0) + gam q s δ u * (B.card : ℝ) ^ u) := by
    rw [hW]; push_cast
    exact sum_le_sum hterm
  refine hsum.trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_pi_const]
  have hwe : ((Fintype.piFinset fun _ : T => B).filter fun a => ∑ i, muT i • a i ∈ Yl).card =
      weight muT B Yl := by
    unfold weight solSet
    congr!
  rw [hwe]
  have hpow : (B.card : ℝ) ^ l = (B.card : ℝ) ^ t * (B.card : ℝ) ^ u := by rw [← hcards, pow_add]
  rw [hpow]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right hlarge.le (pow_pos hb u).le
  rw [← ht] at h1 ⊢
  linarith

theorem exists_not_smul {l : ℕ} (hl : 2 ≤ l) (lam : Fin l → F) (hlam : ∀ i, lam i ≠ 0) :
    ∃ mu : Fin l → F, ¬ ∃ c : F, mu = c • lam := by
  refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩
  rintro ⟨c, hc⟩
  have h1 := congrFun hc ⟨1, by omega⟩
  have h0 := congrFun hc ⟨0, by omega⟩
  have hne : (⟨1, by omega⟩ : Fin l) ≠ ⟨0, by omega⟩ := by simp
  simp only [Pi.single_eq_of_ne hne, Pi.smul_apply, smul_eq_mul, zero_eq_mul, hlam, or_false] at h1
  simp [h1] at h0

/-- **Lemma 3.1.** Let `q = |F|`, `s ≥ 2`, `0 < δ ≤ 1` and `|B| ≥ ε_s ^ (-1/s) N ^ (1/s)` with
`N = |V|`, `B` nonempty. Some `l ∈ [1, s]` has property `(P_l)`. If `l` is the least one, then
`2 ≤ l ≤ s`, and for every witness `(lam, Z)` of `(P_l)` the robust members of `Z` have weight at least
`γ_l / 2 * |B| ^ l`. -/
theorem lemma_3_1 [Fintype F] [Fintype V] {s : ℕ} (hs : 2 ≤ s) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {B : Finset V} (hBne : B.Nonempty)
    (hB : eps (Fintype.card F) s δ s ^ (-(1 / (s : ℝ))) * (Fintype.card V : ℝ) ^ (1 / (s : ℝ)) ≤
      B.card) :
    (∃ l, IsLeast {l | 1 ≤ l ∧ l ≤ s ∧ PropP F (Fintype.card F) s δ B l} l) ∧
    ∀ l, IsLeast {l | 1 ≤ l ∧ l ≤ s ∧ PropP F (Fintype.card F) s δ B l} l →
      2 ≤ l ∧ l ≤ s ∧
      ∀ lam : Fin l → F, (∀ i, lam i ≠ 0) → ∀ Z : Finset V,
        (Z.card : ℝ) ≤ eps (Fintype.card F) s δ l * (B.card : ℝ) ^ l →
        gam (Fintype.card F) s δ l * (B.card : ℝ) ^ l ≤ weight lam B Z →
        gam (Fintype.card F) s δ l / 2 * (B.card : ℝ) ^ l ≤
          weight lam B (Z.filter (Robust δ lam B)) := by
  set q := Fintype.card F with hqdef
  have hq : 1 ≤ q := Fintype.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hs0 : s ≠ 0 := by omega
  have hN : (Fintype.card V : ℝ) ≤ eps q s δ s * (B.card : ℝ) ^ s := by
    have he := eps_pos (s := s) hq hδ s
    have h1 := pow_le_pow_left₀ (by positivity) hB s
    rw [mul_pow, ← Real.rpow_mul_natCast he.le, ← Real.rpow_mul_natCast (by positivity)] at h1
    have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
    rw [neg_mul, one_div_mul_cancel hsR, Real.rpow_one, Real.rpow_neg_one,
      inv_mul_le_iff₀ he] at h1
    exact h1
  have hPs : PropP F q s δ B s := by
    refine ⟨fun _ => 1, fun _ => one_ne_zero, univ, by rw [card_univ]; exact hN, ?_⟩
    have : weight (fun _ : Fin s => (1 : F)) B univ = B.card ^ s := by
      unfold weight solSet
      simp
    rw [this]
    simp [gam]
  have hP1 : ¬ PropP F q s δ B 1 := by
    rintro ⟨lam, hlam, Z, hZ, hw⟩
    have h1 : weight lam B Z ≤ Z.card := by
      refine card_le_card_of_injOn (fun x => ∑ i, lam i • x i) (fun x hx => (mem_solSet.1 hx).2) ?_
      intro x _ y _ hxy
      simp only [univ_unique, sum_singleton] at hxy
      funext i
      rw [Subsingleton.elim i default]
      exact smul_right_injective V (hlam default) hxy
    have h2 : (weight lam B Z : ℝ) ≤ Z.card := by exact_mod_cast h1
    have h3 := gam_pos (s := s) hq hδ 1
    have h4 : 0 < gam q s δ 1 * (B.card : ℝ) ^ 1 := by positivity
    simp only [eps, eta, pow_one] at hZ hw h4
    nlinarith
  constructor
  · have hne : ∃ l, 1 ≤ l ∧ l ≤ s ∧ PropP F q s δ B l := ⟨s, by omega, le_rfl, hPs⟩
    exact ⟨Nat.find hne, Nat.find_spec hne, fun m hm => Nat.find_min' hne hm⟩
  rintro l ⟨⟨hl1, hls, hPl⟩, hleast⟩
  have hl2 : 2 ≤ l := by
    by_contra h
    obtain rfl : l = 1 := by omega
    exact hP1 hPl
  refine ⟨hl2, hls, fun lam hlam Z hZ hw => ?_⟩
  have hmin : ∀ t, 1 ≤ t → t < l → ¬ PropP F q s δ B t := fun t h1 h2 h3 => by
    have := hleast ⟨h1, by omega, h3⟩
    omega
  set R := Z.filter (Robust δ lam B) with hR
  let i₀ : Fin l := ⟨0, by omega⟩
  -- a normalised obstruction for each non-robust vector
  have hobs : ∀ z, ∃ (y : V) (mu : Fin l → F), ¬ Robust δ lam B z →
      mu i₀ = 0 ∧ (∃ i, mu i ≠ 0) ∧ δ * weight lam B {z} ≤
        (((solSet lam B {z}).filter fun x => ∑ i, mu i • x i = y).card : ℝ) := by
    intro z
    by_cases hz : Robust δ lam B z
    · exact ⟨0, 0, fun h => absurd hz h⟩
    unfold Robust at hz
    push Not at hz
    obtain ⟨y, mu, hmu, hle⟩ := hz
    refine ⟨y - (mu i₀ / lam i₀) • z, mu - (mu i₀ / lam i₀) • lam, fun _ => ⟨?_, ?_, ?_⟩⟩
    · simp [hlam i₀]
    · by_contra hall
      push Not at hall
      exact hmu (mu i₀ / lam i₀) (funext fun i => sub_eq_zero.1 (hall i))
    · refine hle.trans (Nat.cast_le.2 (card_le_card fun x hx => ?_))
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨h1, ?_⟩
      have h3 := mem_singleton.1 (mem_solSet.1 h1).2
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, sum_sub_distrib, h2, smul_assoc,
        ← smul_sum, h3]
  choose yf muf hobs using hobs
  have hρ := rho_pos (s := s) hq hδ
  have hγ := gam_pos (s := s) hq hδ (l - 1)
  have hbad : δ * (weight lam B (Z \ R) : ℝ) ≤
      (q : ℝ) ^ l * (2 * gam q s δ (l - 1) * (B.card : ℝ) ^ l) := by
    have h1 : δ * (weight lam B (Z \ R) : ℝ) ≤ ∑ z ∈ Z \ R,
        (((solSet lam B {z}).filter fun x => ∑ i, muf z i • x i = yf z).card : ℝ) := by
      rw [weight_eq_sum]
      push_cast
      rw [mul_sum]
      refine sum_le_sum fun z hz => (hobs z ?_).2.2
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      exact fun h => hz2 (mem_filter.2 ⟨hz1, h⟩)
    refine h1.trans ?_
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Fin l → F))) (g := muf)
      fun _ _ => mem_univ _]
    have h2 : ∀ mu ∈ (univ : Finset (Fin l → F)), ∑ z ∈ (Z \ R).filter (fun z => muf z = mu),
        (((solSet lam B {z}).filter fun x => ∑ i, muf z i • x i = yf z).card : ℝ) ≤
        2 * gam q s δ (l - 1) * (B.card : ℝ) ^ l := by
      intro mu _
      set Bm := (Z \ R).filter fun z => muf z = mu with hBm
      rcases Bm.eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
      · rw [he, sum_empty]; positivity
      have hz₀' := mem_filter.1 hz₀
      have hnr : ¬ Robust δ lam B z₀ := fun h =>
        (mem_sdiff.1 hz₀'.1).2 (mem_filter.2 ⟨(mem_sdiff.1 hz₀'.1).1, h⟩)
      obtain ⟨hm0, hm1, -⟩ := hobs z₀ hnr
      rw [hz₀'.2] at hm0 hm1
      have hBmZ : (Bm.card : ℝ) ≤ eps q s δ l * (B.card : ℝ) ^ l :=
        (Nat.cast_le.2 (card_le_card ((filter_subset _ _).trans sdiff_subset))).trans hZ
      obtain ⟨t, ht1, htl, hbound⟩ :=
        fibre_bound hq hδ hBne hmin lam mu hlam hm1 ⟨i₀, hm0⟩ Bm hBmZ yf
      have h3 : ∑ z ∈ Bm, ((solSet lam B {z}).filter fun x => ∑ i, muf z i • x i = yf z).card =
          ((solSet lam B Bm).filter fun x =>
            ∑ i, mu i • x i = yf (∑ i, lam i • x i)).card := by
        rw [card_eq_sum_card_fiberwise (f := fun x => ∑ i, lam i • x i) (t := Bm)
          fun x hx => (mem_solSet.1 (mem_filter.1 hx).1).2]
        refine sum_congr rfl fun z hz => congrArg card ?_
        have hzmu := (mem_filter.1 hz).2
        ext x
        simp only [mem_filter, mem_solSet, mem_singleton, hzmu]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨⟨h1, h2 ▸ hz⟩, by rw [h2, h3]⟩, h2⟩
        · rintro ⟨⟨⟨h1, -⟩, h3⟩, h2⟩
          exact ⟨⟨h1, h2⟩, by rw [h3, h2]⟩
      rw [← Nat.cast_sum, h3]
      refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h4 := gam_mono (s := s) hq hδ hδ1 (show t ≤ l - 1 by omega)
      have h5 := gam_mono (s := s) hq hδ hδ1 (show l - t ≤ l - 1 by omega)
      linarith
    refine (sum_le_card_nsmul _ _ _ h2).trans_eq ?_
    rw [nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, ← hqdef]
    push_cast
    ring
  have hγstep : gam q s δ (l - 1) = δ / (4 * (q : ℝ) ^ s) * gam q s δ l := by
    unfold gam
    rw [show s - (l - 1) = (s - l) + 1 by omega, pow_succ]
    ring
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpow : (q : ℝ) ^ l ≤ (q : ℝ) ^ s := pow_le_pow_right₀ hqR hls
  have hbad2 : (weight lam B (Z \ R) : ℝ) ≤ gam q s δ l / 2 * (B.card : ℝ) ^ l := by
    refine le_of_mul_le_mul_left (hbad.trans ?_) hδ
    rw [hγstep]
    have hγl := gam_pos (s := s) hq hδ l
    have hqs : (0 : ℝ) < (q : ℝ) ^ s := by positivity
    calc _ = ((q : ℝ) ^ l / (q : ℝ) ^ s) * (δ * (gam q s δ l / 2 * (B.card : ℝ) ^ l)) := by
          field_simp; ring
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right ((div_le_one hqs).2 hqpow) (by positivity)
      _ = _ := one_mul _
  have hsplit : weight lam B Z = weight lam B (Z \ R) + weight lam B R := by
    rw [weight_eq_sum lam B Z, weight_eq_sum lam B (Z \ R), weight_eq_sum lam B R,
      sum_sdiff (filter_subset _ _)]
  rw [hsplit] at hw
  push_cast at hw
  linarith

/-- A dependent set in a slice contains a circuit with at least three elements. -/
theorem exists_circuit_of_dep {φ : Module.Dual F V} {D : Finset V}
    (hφ : ∀ v ∈ D, φ v = 1) (hD : ¬ LinearIndepOn F id (D : Set V)) :
    ∃ C ⊆ D, 3 ≤ C.card ∧ IsCircuit F C := by
  obtain ⟨C, hCD, hC⟩ := 
    exists_minimal_le_of_wellFoundedLT (fun E : Finset V => ¬ LinearIndepOn F id (E : Set V)) D hD
  have hcirc : IsCircuit F C := ⟨hC.prop, fun E hE => by
    by_contra h
    exact hE.2 (hC.le_of_le h hE.1)⟩
  refine ⟨C, hCD, ?_, hcirc⟩
  by_contra hlt
  have hc : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 := by omega
  refine hcirc.1 (linearIndepOn_finset_iff.2 fun g hg v hv => ?_)
  rcases hc with h | h | h
  · rw [card_eq_zero.1 h] at hv; simp at hv
  · obtain ⟨u, rfl⟩ := card_eq_one.1 h
    have h1 := congrArg φ hg
    simp only [sum_singleton, id, map_smul, map_zero, hφ u (hCD (mem_singleton_self u)),
      smul_eq_mul, mul_one] at h1
    rwa [mem_singleton.1 hv]
  · obtain ⟨u, w, huw, rfl⟩ := card_eq_two.1 h
    rw [sum_pair huw] at hg
    have := slice_pair (hφ u (hCD (by simp))) (hφ w (hCD (by simp))) huw hg
    rcases mem_insert.1 hv with rfl | hv
    · exact this.1
    · rw [mem_singleton.1 hv]; exact this.2

/-- **Corollary 3.2.** If `B` lies in a slice, has neither a 3-circuit nor a 4-circuit, and
`|B| ≥ 2 / γ₂`, then `(P₂)` fails. Consequently, under the hypotheses of Lemma 3.1, `s ≥ 3` and the
least length `l` satisfies `3 ≤ l ≤ s`. -/
theorem corollary_3_2 [Fintype F] [Fintype V] {s : ℕ} (hs : 2 ≤ s) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {B : Finset V} {φ : Module.Dual F V} (hφ : ∀ v ∈ B, φ v = 1)
    (h3 : ¬ HasCircuit F B 3) (h4 : ¬ HasCircuit F B 4)
    (hBγ : 2 / gam (Fintype.card F) s δ 2 ≤ B.card) :
    ¬ PropP F (Fintype.card F) s δ B 2 ∧
    (eps (Fintype.card F) s δ s ^ (-(1 / (s : ℝ))) * (Fintype.card V : ℝ) ^ (1 / (s : ℝ)) ≤ B.card →
      3 ≤ s ∧ ∀ l, IsLeast {l | 1 ≤ l ∧ l ≤ s ∧ PropP F (Fintype.card F) s δ B l} l →
        3 ≤ l ∧ l ≤ s) := by
  set q := Fintype.card F with hqdef
  have hq : 1 ≤ q := Fintype.card_pos
  have hγ2 := gam_pos (s := s) hq hδ 2
  have hb : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hBγ
  have hBne : B.Nonempty := card_pos.1 (by exact_mod_cast hb)
  have hind : ∀ D ⊆ B, D.card ≤ 4 → LinearIndepOn F id (D : Set V) := by
    intro D hD hc
    by_contra hdep
    obtain ⟨C, hCD, hC3, hC⟩ := exists_circuit_of_dep (fun v hv => hφ v (hD hv)) hdep
    have := card_le_card hCD
    have hc : C.card = 3 ∨ C.card = 4 := by omega
    rcases hc with h | h
    · exact h3 ⟨C, hCD.trans hD, h, hC⟩
    · exact h4 ⟨C, hCD.trans hD, h, hC⟩
  have hP2 : ¬ PropP F q s δ B 2 := by
    rintro ⟨lam, hlam, Z, hZ, hw⟩
    have hoff : ∀ z, ((solSet lam B {z}).filter fun x => x 0 ≠ x 1).card ≤ 2 := by
      intro z
      rcases ((solSet lam B {z}).filter fun x => x 0 ≠ x 1).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · rw [he]; simp
      refine (card_le_card (t := {x, ![x 1, x 0]}) fun y hy => ?_).trans card_le_two
      simp only [mem_filter, mem_solSet, mem_singleton, Fin.sum_univ_two] at hx hy
      obtain ⟨⟨hxB, hxz⟩, hxne⟩ := hx
      obtain ⟨⟨hyB, hyz⟩, hyne⟩ := hy
      rw [mem_insert, mem_singleton]
      have hrel : lam 0 • x 0 + lam 1 • x 1 = lam 0 • y 0 + lam 1 • y 1 := hxz.trans hyz.symm
      have indep : ∀ (D : Finset V), D ⊆ B → D.card ≤ 4 → ∀ g : V → F, ∑ v ∈ D, g v • v = 0 →
          ∀ v ∈ D, g v = 0 := fun D h1 h2 => linearIndepOn_finset_iff.1 (hind D h1 h2)
      by_cases h00 : x 0 = y 0
      · left
        rw [h00, add_right_inj] at hrel
        funext i
        fin_cases i
        · exact h00.symm
        · exact (smul_right_injective V (hlam 1) hrel).symm
      by_cases h11 : x 1 = y 1
      · left
        rw [h11, add_left_inj] at hrel
        exact absurd (smul_right_injective V (hlam 0) hrel) h00
      by_cases h01 : x 0 = y 1
      · by_cases h10 : x 1 = y 0
        · right
          funext i
          fin_cases i
          · exact h10.symm
          · exact h01.symm
        · exfalso
          have := indep {x 0, x 1, y 0} (by simp [insert_subset_iff, hxB, hyB])
            (card_le_three.trans (by norm_num))
            (fun v => if v = x 1 then lam 1 else if v = y 0 then - lam 0 else lam 0 - lam 1) (by
              rw [sum_insert (by simp [hxne, h00]), sum_insert (by simp [h10]), sum_singleton]
              simp only [hxne, h00, ite_true, ite_false, Ne.symm h10]
              rw [← h01] at hrel
              rw [← sub_eq_zero.2 hrel]; module) (x 1) (by simp)
          simp [hlam] at this
      · by_cases h10 : x 1 = y 0
        · exfalso
          have := indep {x 0, x 1, y 1} (by simp [insert_subset_iff, hxB, hyB])
            (card_le_three.trans (by norm_num))
            (fun v => if v = x 0 then lam 0 else if v = y 1 then - lam 1 else lam 1 - lam 0) (by
              rw [sum_insert (by simp [hxne, h01]), sum_insert (by simp [h11]), sum_singleton]
              simp only [ite_true, ite_false, Ne.symm hxne, h11, Ne.symm h01]
              rw [← h10] at hrel
              rw [← sub_eq_zero.2 hrel]; module) (x 0) (by simp)
          simp [hlam] at this
        · exfalso
          have := indep {x 0, x 1, y 0, y 1} (by simp [insert_subset_iff, hxB, hyB])
            card_le_four
            (fun v => if v = x 0 then lam 0 else if v = x 1 then lam 1 else
              if v = y 0 then - lam 0 else - lam 1) (by
              rw [sum_insert (by simp [hxne, h00, h01]), sum_insert (by simp [h10, h11]),
                sum_insert (by simp [hyne]), sum_singleton]
              simp only [ite_true, ite_false, Ne.symm hxne, Ne.symm h00, Ne.symm h01, Ne.symm h10,
                Ne.symm h11, Ne.symm hyne]
              rw [← sub_eq_zero.2 hrel]; module) (x 0) (by simp)
          simp [hlam] at this
    have hdiag : ((solSet lam B Z).filter fun x => ¬ x 0 ≠ x 1).card ≤ B.card := by
      refine card_le_card_of_injOn (fun x => x 0)
        (fun x hx => (mem_solSet.1 (mem_filter.1 hx).1).1 0) ?_
      intro x hx y hy hxy
      have h1 := not_not.1 (mem_filter.1 hx).2
      have h2 := not_not.1 (mem_filter.1 hy).2
      funext i
      fin_cases i
      · exact hxy
      · change x 1 = y 1
        rw [← h1, ← h2]; exact hxy
    have hoffZ : ((solSet lam B Z).filter fun x => x 0 ≠ x 1).card ≤ Z.card * 2 := by
      rw [mul_comm]
      refine card_le_mul_card_image_of_maps_to (f := fun x => ∑ i, lam i • x i) (t := Z)
        (fun x hx => (mem_solSet.1 (mem_filter.1 hx).1).2) 2 fun z _ => ?_
      refine (card_le_card fun x hx => ?_).trans (hoff z)
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      exact mem_filter.2 ⟨mem_solSet.2 ⟨(mem_solSet.1 h3).1, mem_singleton.2 h2⟩, h4⟩
    have hW : weight lam B Z ≤ Z.card * 2 + B.card := by
      unfold weight
      rw [← card_filter_add_card_filter_not (fun x : Fin 2 → V => x 0 ≠ x 1)]
      exact add_le_add hoffZ hdiag
    have hWR : (weight lam B Z : ℝ) ≤ Z.card * 2 + B.card := by exact_mod_cast hW
    have hγ1 := gam_pos (s := s) hq hδ 1
    have hγ12 := gam_mono (s := s) hq hδ hδ1 (show 1 ≤ 2 by norm_num)
    have hγ1le := gam_le_one (s := s) hq hδ hδ1 1
    have he : eps q s δ 2 ≤ gam q s δ 2 / 16 := by
      unfold eps eta
      nlinarith
    have hBb : (B.card : ℝ) ≤ gam q s δ 2 / 2 * (B.card : ℝ) ^ 2 := by
      rw [div_le_iff₀ hγ2] at hBγ
      nlinarith
    have hb2 : (0 : ℝ) < (B.card : ℝ) ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_right he hb2.le
    have h6 := mul_pos hγ2 hb2
    linarith
  refine ⟨hP2, fun hB => ?_⟩
  obtain ⟨⟨l₀, hl₀⟩, h31⟩ := lemma_3_1 hs hδ hδ1 hBne hB
  have key : ∀ l, IsLeast {l | 1 ≤ l ∧ l ≤ s ∧ PropP F q s δ B l} l → 3 ≤ l ∧ l ≤ s := by
    intro l hl
    obtain ⟨h2, hls, -⟩ := h31 l hl
    refine ⟨?_, hls⟩
    rcases Nat.lt_or_ge 2 l with h | h
    · exact h
    · obtain rfl : l = 2 := by omega
      exact absurd hl.1.2.2 hP2
  have := key l₀ hl₀
  exact ⟨by omega, key⟩

end FredericksonYepremyanOddAffine
