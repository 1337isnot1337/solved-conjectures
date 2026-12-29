import Conjectures.StretchedGridFlats.Glue
import Mathlib.Data.Nat.Choose.Basic

/-!
# Scaled systems and the induction step

A point `(x₁, …, x_d)` is a function `p : ℕ → K` with `p 0 = 1` and `p b = x_b`. The set `X_{b+1}`
of the written proof is `X b`; its elements are compared with the ring `O b` and bounded in
`O (b + 1)`.
-/

namespace StretchedGridFlats

open Finset Module

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A subring `O` is convex if `0 ≤ y ≤ z ∈ O` implies `y ∈ O`. -/
def IsConvex (O : Subring K) : Prop := ∀ y z, 0 ≤ y → y ≤ z → z ∈ O → y ∈ O

/-- A good scaled system of dimension `d`, with one more ring `O d` at the end of the chain. -/
structure Good (O : ℕ → Subring K) (X : ℕ → Set K) (d : ℕ) : Prop where
  conv : ∀ b ≤ d, IsConvex (O b)
  lt : ∀ b < d, O b < O (b + 1)
  one_le : ∀ b < d, ∀ x ∈ X b, 1 ≤ x
  bdd : ∀ b < d, ∃ L ∈ O (b + 1), ∀ x ∈ X b, x ≤ L

omit [IsStrictOrderedRing K] in
lemma Good.mono {O : ℕ → Subring K} {X : ℕ → Set K} {d d' : ℕ} (h : Good O X d) (hd : d' ≤ d) :
    Good O X d' :=
  ⟨fun b hb => h.conv b (hb.trans hd), fun b hb => h.lt b (hb.trans_le hd),
    fun b hb => h.one_le b (hb.trans_le hd), fun b hb => h.bdd b (hb.trans_le hd)⟩

/-- Equivalence of `x` and `y` with respect to a subring. -/
def Near (O : Subring K) (x y : K) : Prop := x / y ∈ O ∧ y / x ∈ O

/-- The points of the product `X 0 × ⋯ × X (d - 1)`. -/
def IsPt (X : ℕ → Set K) (d : ℕ) (p : ℕ → K) : Prop := p 0 = 1 ∧ ∀ b < d, p (b + 1) ∈ X b

/-- The value of the affine function `v` at the point `p`. -/
def ev {d : ℕ} (v : Fin d → K) (p : ℕ → K) : K := ∑ i, v i * p i

/-- The depth `Δ_{k,d}` in terms of the dimension `r = d - k` of the space of functions. -/
def dep : ℕ → ℕ → ℕ
  | _, 0 => 0
  | d, s + 1 => (d - 1).choose s

/-- The size `Γ_{k,d}` of the family in terms of `r = d - k`. -/
def siz : ℕ → ℕ → ℕ
  | _, 0 => 0
  | d, s + 1 => (d - 1).choose s + d.choose s

lemma dep_succ {d : ℕ} (hd : 1 ≤ d) (s : ℕ) : dep (d + 1) (s + 1) = dep d (s + 1) + dep d s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  cases s with
  | zero => simp [dep]
  | succ s => simp [dep, Nat.choose_succ_succ, add_comm]

lemma siz_succ {d : ℕ} (hd : 1 ≤ d) (s : ℕ) : siz (d + 1) (s + 1) = siz d (s + 1) + siz d s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  cases s with
  | zero => simp [siz]
  | succ s =>
    have h1 := Nat.choose_succ_succ' d s
    have h2 := Nat.choose_succ_succ' (d + 1) s
    simp only [siz, Nat.add_sub_cancel]
    omega

lemma siz_eq (d s : ℕ) : siz d (s + 1) = dep (d + 1) (s + 1) + dep d (s + 1) := by
  simp [siz, dep, add_comm]

lemma dep_le_siz (d s : ℕ) : dep d s ≤ siz d s := by
  cases s <;> simp [siz, dep]

/-- The conclusion of Proposition 4 for a space `W` of dimension `r`, with all margins bounded by
one element `B` of `O d`. The pairs in `E` stand for the exceptional layers. -/
def Covered (O : ℕ → Subring K) (X : ℕ → Set K) (d : ℕ) (W : Submodule K (Fin (d + 1) → K))
    (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → Fin (d + 1) → K) (B : K) (E : Finset (ℕ × K)),
    Fintype.card ι = siz d r ∧ B ∈ O d ∧ 1 ≤ B ∧ (∀ j, H j ∈ W) ∧ (∀ j, Bdd B (H j)) ∧
    Deep W H (dep d r) B ∧ E.card ≤ 2 ^ d - 1 ∧ (∀ e ∈ E, e.1 < d ∧ e.2 ∈ X e.1) ∧
    ∀ p, IsPt X d p → (∀ e ∈ E, ¬ Near (O e.1) (p (e.1 + 1)) e.2) →
      (∀ j, 1 ≤ B * |ev (H j) p|) ∧ #{j | 0 < ev (H j) p} = dep d r

lemma Deep.mono {ι κ : Type*} [Fintype κ] {V : Submodule K (ι → K)} {H : κ → ι → K} {D : ℕ}
    {C C' : K} (h : Deep V H D C) (hC : 0 < C) (hCC : C ≤ C') : Deep V H D C' := by
  intro l v hv hv1
  have key : ∀ x, 0 ≤ C * x → C * x ≤ C' * x := fun x hx =>
    mul_le_mul_of_nonneg_right hCC (nonneg_of_mul_nonneg_right hx hC)
  rcases le_or_gt 0 (l v) with h0 | h0
  · refine (h l v hv hv1).trans (card_le_card fun j => ?_)
    simp only [mem_filter, mem_univ, true_and]
    exact fun hj => hj.trans (key _ (h0.trans hj))
  · refine (h l 0 V.zero_mem fun i => by simp).trans (card_le_card fun j => ?_)
    simp only [mem_filter, mem_univ, true_and, map_zero]
    exact fun hj => h0.le.trans (hj.trans (key _ hj))

lemma half_stable {a b : K} (h : |b - a| ≤ |a| / 2) : (0 < b ↔ 0 < a) ∧ |a| / 2 ≤ |b| := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [abs_of_neg ha] at *
    refine ⟨⟨fun hb => by linarith, fun hb => by linarith⟩, ?_⟩
    rw [abs_of_neg (by linarith)]
    linarith
  · subst ha
    simp only [abs_zero] at *
    have : b = 0 := by linarith
    simp [this]
  · rw [abs_of_pos ha] at *
    refine ⟨⟨fun hb => by linarith, fun hb => by linarith⟩, ?_⟩
    rw [abs_of_pos (by linarith)]
    linarith

omit [IsStrictOrderedRing K] in
lemma Good.le {O : ℕ → Subring K} {X : ℕ → Set K} {d : ℕ} (h : Good O X d) {b : ℕ} (hb : b < d) :
    O b ≤ O (b + 1) := (h.lt b hb).le

/-- The coordinates of all points are bounded in the last ring. -/
lemma Good.exists_bound {O : ℕ → Subring K} {X : ℕ → Set K} {d : ℕ} (h : Good O X d) :
    ∃ L ∈ O d, 1 ≤ L ∧ ∀ p, IsPt X d p → ∀ i ≤ d, 1 ≤ p i ∧ p i ≤ L := by
  induction d with
  | zero =>
    refine ⟨1, Subring.one_mem _, le_rfl, fun p hp i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp [hp.1]
  | succ d ih =>
    obtain ⟨L, hL, hL1, hLp⟩ := ih (h.mono (Nat.le_succ d))
    obtain ⟨L', hL', hLX⟩ := h.bdd d (Nat.lt_succ_self d)
    refine ⟨L + |L'|, Subring.add_mem _ (h.le (Nat.lt_succ_self d) hL) ?_, ?_, fun p hp i hi => ?_⟩
    · rcases abs_choice L' with h | h <;> rw [h]
      · exact hL'
      · exact Subring.neg_mem _ hL'
    · have := abs_nonneg L'; linarith
    · rcases Nat.lt_or_ge i (d + 1) with hi' | hi'
      · have h1 := hLp p ⟨hp.1, fun b hb => hp.2 b (by omega)⟩ i (by omega)
        have := abs_nonneg L'
        exact ⟨h1.1, by linarith⟩
      · obtain rfl : i = d + 1 := by omega
        have h1 := hp.2 d (Nat.lt_succ_self d)
        have h2 := hLX _ h1
        have h3 := le_abs_self L'
        exact ⟨h.one_le d (Nat.lt_succ_self d) _ h1, by linarith⟩

lemma ev_sub_le {d : ℕ} {v w : Fin (d + 1) → K} {p : ℕ → K} {L R : K} (hR : 0 ≤ R)
    (hp : ∀ i ≤ d, 1 ≤ p i ∧ p i ≤ L) (h : Bdd R (v - w)) :
    |ev v p - ev w p| ≤ (d + 1 : ℕ) * (R * L) := by
  have h1 : ev v p - ev w p = ∑ i, (v - w) i * p i := by
    simp only [ev, ← sum_sub_distrib, Pi.sub_apply, sub_mul]
  rw [h1]
  refine (abs_sum_mul_le univ _ _ (B := L) hR (fun i _ => h i) fun i _ => ?_).trans (by simp)
  have := hp i (by omega)
  rw [abs_of_nonneg (by linarith)]
  exact this.2

/-- **The induction step.** The space `W` is the image of `V` under `φ`, and the last coefficient of
`φ v` is `σ * t v`. Either `φ` keeps the other coefficients, or `σ` is larger than every element of
`O d`. -/
theorem step {O : ℕ → Subring K} {X : ℕ → Set K} {d : ℕ} (hd : 1 ≤ d) (hG : Good O X (d + 1))
    {V : Submodule K (Fin (d + 1) → K)} {W : Submodule K (Fin (d + 1 + 1) → K)}
    {t : (Fin (d + 1) → K) →ₗ[K] K} {w : Fin (d + 1) → K} (hw : w ∈ V) (htw : t w = 1)
    {φ : (Fin (d + 1) → K) →ₗ[K] (Fin (d + 1 + 1) → K)} {σ C0 A0 B' : K} (hσ : 0 ≤ σ)
    (hC0O : C0 ∈ O d) (hC0 : 1 ≤ C0) (hA0O : A0 ∈ O d) (hA0 : 0 ≤ A0)
    (hB'O : B' ∈ O (d + 1)) (hB' : 0 ≤ B') (hwC : Bdd C0 w)
    (ht : ∀ v ∈ V, ∀ R, 0 ≤ R → Bdd R v → |t v| ≤ C0 * R)
    (hφW : ∀ v ∈ V, φ v ∈ W) (hφl : ∀ v ∈ V, φ v (Fin.last _) = σ * t v)
    (hφs : ∀ u ∈ W, Bdd 1 u → ∃ v ∈ V, Bdd C0 v ∧ φ v = u)
    (hφb : ∀ v ∈ V, ∀ R, 0 ≤ R → Bdd R v → Bdd (B' * R) (φ v))
    (halt : (∀ v ∈ V, ∀ i : Fin (d + 1), φ v i.castSucc = v i) ∨
      (σ ∉ O d ∧ ∀ p, IsPt X (d + 1) p → ∀ v ∈ V, ∀ R, 0 ≤ R → Bdd R v →
        |ev (fun i : Fin (d + 1) => φ v i.castSucc) p| ≤ A0 * R))
    {s : ℕ} (h1 : Covered O X d V (s + 1)) (h2 : Covered O X d (V ⊓ LinearMap.ker t) s) :
    Covered O X (d + 1) W (s + 1) := by
  classical
  have hGd := hG.mono (Nat.le_succ d)
  have hle : O d ≤ O (d + 1) := hG.le (Nat.lt_succ_self d)
  have hconv := hG.conv d (Nat.le_succ d)
  obtain ⟨L, hLO, hL1, hL⟩ := hGd.exists_bound
  obtain ⟨κ', _, H', B1, E1, hc1, hB1O, hB1, hV1, hb1, hd1, hE1, hEX1, hp1⟩ := h1
  obtain ⟨κ'', _, H'', B2, E2, hc2, hB2O, hB2, hV2, hb2, hd2, hE2, hEX2, hp2⟩ := h2
  set B : K := B1 + B2 + C0 with hB
  have hBO : B ∈ O d := (O d).add_mem ((O d).add_mem hB1O hB2O) hC0O
  have hBone : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  set Θ : K := 2 * B * ((d + 1 : ℕ) * L) with hΘ
  have hdL : 1 ≤ ((d + 1 : ℕ) : K) * L :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)) hL1
  have hΘ1 : 1 ≤ Θ := one_le_mul_of_one_le_of_one_le (by linarith) hdL
  have hΘ0 : 0 < Θ := by linarith
  have hdLO : ((d + 1 : ℕ) : K) * L ∈ O d := (O d).mul_mem (natCast_mem _ _) hLO
  obtain ⟨J', J'', C, hCO, hC1, hJ1, hJ2, hJb1, hJb2, htJ, htc, hdeep⟩ :=
    glue (O := O d) V t hw htw (B := B) hBO hBone (hwC.mono (by linarith))
      (fun v hv R hR hvR => (ht v hv R hR hvR).trans
        (mul_le_mul_of_nonneg_right (by linarith) hR))
      (D := dep (d + 1) (s + 1)) (D' := dep d (s + 1)) (D'' := dep d s) (dep_succ hd s)
      (by rw [hc1, siz_eq]) (by rw [hc2]; exact dep_le_siz d s) hV1
      (fun j => (hb1 j).mono (by linarith)) (hd1.mono (by linarith) (by linarith)) hV2
      (fun j => (hb2 j).mono (by linarith)) (hd2.mono (by linarith) (by linarith))
      (Θ := Θ) ((O d).mul_mem ((O d).mul_mem (ofNat_mem _ 2) hBO) hdLO) hΘ1
  set J : κ' ⊕ κ'' → Fin (d + 1) → K := Sum.elim J' J'' with hJ
  have hJV : ∀ s, J s ∈ V := by
    rintro (j | j)
    · exact hJ1 j
    · exact hJ2 j
  have hJb : ∀ s, Bdd Θ⁻¹ (J s - Sum.elim H' H'' s) := by
    rintro (j | j)
    · exact hJb1 j
    · exact hJb2 j
  set R : K := B + 1 with hR
  have hR0 : 0 ≤ R := by linarith
  have hJR : ∀ s, Bdd R (J s) := fun s => by
    have h1 : Bdd B (Sum.elim H' H'' s) := by
      rcases s with j | j
      · exact (hb1 j).mono (by linarith)
      · exact (hb2 j).mono (by linarith)
    have h2 := h1.add ((hJb s).mono (inv_le_one_of_one_le₀ hΘ1))
    rwa [add_sub_cancel] at h2
  have hRO : R ∈ O d := (O d).add_mem hBO (O d).one_mem
  -- the exceptional class of the last coordinate
  set Un : K → Prop := fun q => σ * q ∈ O d ∧ ∃ z ∈ O d, 1 < σ * q * z with hUn
  obtain ⟨E3, hE3c, hE3X, hE3⟩ : ∃ E3 : Finset (ℕ × K), E3.card ≤ 1 ∧
      (∀ e ∈ E3, e.1 = d ∧ e.2 ∈ X d) ∧ ∀ q ∈ X d, Un q → ∃ e ∈ E3, e.1 = d ∧ Near (O d) q e.2 := by
    by_cases hex : ∃ q0 ∈ X d, Un q0
    · obtain ⟨q0, hq0, h0O, z0, hz0, h0⟩ := hex
      refine ⟨{(d, q0)}, by simp, by simp [hq0], fun q hq hqU => ⟨(d, q0), by simp, rfl, ?_⟩⟩
      obtain ⟨hqO, z, hz, hqz⟩ := hqU
      have hpos : ∀ q ∈ X d, 0 < q := fun q hq =>
        zero_lt_one.trans_le (hG.one_le d (Nat.lt_succ_self d) q hq)
      have key : ∀ q ∈ X d, ∀ q' ∈ X d, ∀ z ∈ O d, 1 < σ * q' * z → σ * q ∈ O d → q / q' ∈ O d := by
        intro q hq q' hq' z hz h1 h2
        have hσ0 : 0 < σ := by
          rcases hσ.eq_or_lt with h | h
          · rw [← h] at h1; simp at h1; linarith
          · exact h
        have hy : 0 < σ * q' := mul_pos hσ0 (hpos q' hq')
        have h3 : q / q' = σ * q * (σ * q')⁻¹ := by
          have := (hpos q' hq').ne'
          field_simp
        rw [h3]
        refine (O d).mul_mem h2 (hconv _ z (inv_nonneg.2 hy.le) ?_ hz)
        rw [inv_le_iff_one_le_mul₀ hy, mul_comm]
        exact h1.le
      exact ⟨key q hq q0 hq0 z0 hz0 h0 hqO, key q0 hq0 q hq z hz hqz h0O⟩
    · exact ⟨∅, by simp, by simp, fun q hq hqU => absurd ⟨q, hq, hqU⟩ hex⟩
  set A1 : K := A0 * R + (d + 1 : ℕ) * (R * L) with hA1
  have hA1O : A1 ∈ O d := (O d).add_mem ((O d).mul_mem hA0O hRO)
    ((O d).mul_mem (natCast_mem _ _) ((O d).mul_mem hRO hLO))
  have hA10 : 0 ≤ A1 := by positivity
  set F : K := B' * R + C0 * C + 4 * B + 2 * C with hF
  have hF1 : C0 * C ≤ F := by
    have : 0 ≤ B' * R := by positivity
    linarith
  have hF2 : 4 * B ≤ F := by
    have : 0 ≤ B' * R := by positivity
    have : 0 ≤ C0 * C := by positivity
    linarith
  have hF3 : 2 * C ≤ F := by
    have : 0 ≤ B' * R := by positivity
    have : 0 ≤ C0 * C := by positivity
    linarith
  have hC0C : 1 ≤ C0 * C := one_le_mul_of_one_le_of_one_le hC0 hC1
  refine ⟨κ' ⊕ κ'', inferInstance, fun s => φ (J s), F, E1 ∪ E2 ∪ E3, ?_, ?_, by linarith,
    fun s => hφW _ (hJV s), fun s => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, hc1, hc2, siz_succ hd]
  · refine Subring.add_mem _ (Subring.add_mem _ (Subring.add_mem _ (Subring.mul_mem _ hB'O
      (hle hRO)) (hle ((O d).mul_mem hC0O hCO))) (hle ((O d).mul_mem (ofNat_mem _ 4) hBO)))
      (hle ((O d).mul_mem (ofNat_mem _ 2) hCO))
  · refine (hφb _ (hJV s) R hR0 (hJR s)).mono ?_
    have : 0 ≤ C0 * C := by positivity
    linarith
  · -- the depth
    refine Deep.mono (C := C0 * C) ?_ (by positivity) hF1
    intro l u hu hu1
    obtain ⟨v, hv, hvb, rfl⟩ := hφs u hu hu1
    have hCpos : 0 < C0 := by linarith
    refine (hdeep (l ∘ₗ φ) (C0⁻¹ • v) (V.smul_mem _ hv) ?_).trans (card_le_card fun j => ?_)
    · have := hvb.smul (c := C0⁻¹) (abs_of_pos (inv_pos.2 hCpos)).le
      rwa [inv_mul_cancel₀ hCpos.ne'] at this
    · simp only [mem_filter, mem_univ, true_and, map_smul, smul_eq_mul, LinearMap.comp_apply]
      intro hj
      rw [inv_mul_le_iff₀ hCpos] at hj
      rwa [mul_assoc]
  · have h1 := card_union_le (E1 ∪ E2) E3
    have h2 := card_union_le E1 E2
    have h3 := Nat.one_le_two_pow (n := d)
    rw [pow_succ]
    omega
  · intro e he
    simp only [mem_union] at he
    rcases he with (he | he) | he
    · exact ⟨(hEX1 e he).1.trans (Nat.lt_succ_self d), (hEX1 e he).2⟩
    · exact ⟨(hEX2 e he).1.trans (Nat.lt_succ_self d), (hEX2 e he).2⟩
    · obtain ⟨h1, h2⟩ := hE3X e he
      rw [h1]
      exact ⟨Nat.lt_succ_self d, h2⟩
  -- the sign pattern
  intro p hp hpE
  have hpd : IsPt X d p := ⟨hp.1, fun b hb => hp.2 b (by omega)⟩
  have hpL := hL p hpd
  have hqX := hp.2 d (Nat.lt_succ_self d)
  have hq1 := hG.one_le d (Nat.lt_succ_self d) _ hqX
  set q := p (d + 1) with hq
  have hy0 : 0 ≤ σ * q := by positivity
  have hev : ∀ s, ev (φ (J s)) p =
      ev (fun i : Fin (d + 1) => φ (J s) i.castSucc) p + σ * q * t (J s) := fun s => by
    rw [ev, Fin.sum_univ_castSucc, hφl _ (hJV s)]
    simp only [Fin.val_castSucc, Fin.val_last, ev]
    ring
  by_cases hyO : σ * q ∈ O d
  · by_cases hsmall : ∀ z ∈ O d, σ * q * z ≤ 1
    · -- small last coordinate
      have hφ' : ∀ v ∈ V, ∀ i : Fin (d + 1), φ v i.castSucc = v i := by
        refine halt.resolve_right fun h => h.1 ?_
        refine hconv σ (σ * q) hσ (le_mul_of_one_le_right hσ hq1) hyO
      obtain ⟨g1, g2⟩ := hp1 p hpd fun e he => hpE e (by simp [he])
      obtain ⟨g3, g4⟩ := hp2 p hpd fun e he => hpE e (by simp [he])
      have hbase : ∀ s, 1 ≤ B * |ev (Sum.elim H' H'' s) p| := by
        rintro (j | j)
        · exact (g1 j).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        · exact (g3 j).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      have hst1 : ∀ s, (0 < ev (J s) p ↔ 0 < ev (Sum.elim H' H'' s) p) ∧
          1 ≤ 2 * B * |ev (J s) p| := fun s => by
        have h1 := ev_sub_le (inv_nonneg.2 hΘ0.le) hpL (hJb s)
        have h2 : ((d + 1 : ℕ) : K) * (Θ⁻¹ * L) = (2 * B)⁻¹ := by
          have : ((d + 1 : ℕ) : K) * L ≠ 0 := by linarith
          rw [hΘ, mul_inv, mul_left_comm, mul_assoc]
          rw [inv_mul_cancel₀ this, mul_one]
        have h3 : (2 * B)⁻¹ ≤ |ev (Sum.elim H' H'' s) p| / 2 := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have := hbase s
          linarith
        obtain ⟨h4, h5⟩ := half_stable ((h1.trans h2.le).trans h3)
        refine ⟨h4, ?_⟩
        have h6 := mul_le_mul_of_nonneg_left h5 hB0.le
        have := hbase s
        linarith
      have hst2 : ∀ s, (0 < ev (φ (J s)) p ↔ 0 < ev (J s) p) ∧
          1 ≤ 4 * B * |ev (φ (J s)) p| := fun s => by
        have h0 : ev (φ (J s)) p = ev (J s) p + σ * q * t (J s) := by
          rw [hev]
          congr 2
          exact funext fun i => hφ' _ (hJV s) i
        have h1 := hsmall (C0 * R * (4 * B)) ((O d).mul_mem ((O d).mul_mem hC0O hRO)
          ((O d).mul_mem (ofNat_mem _ 4) hBO))
        have h2 : |σ * q * t (J s)| ≤ σ * q * (C0 * R) := by
          rw [abs_mul, abs_of_nonneg hy0]
          exact mul_le_mul_of_nonneg_left (ht _ (hJV s) R hR0 (hJR s)) hy0
        have h3 : |σ * q * t (J s)| ≤ |ev (J s) p| / 2 := by
          refine le_of_mul_le_mul_left ?_ (show 0 < 4 * B by positivity)
          have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * B by positivity)
          have h5 := (hst1 s).2
          linarith
        obtain ⟨h4, h5⟩ := half_stable (a := ev (J s) p) (b := ev (φ (J s)) p)
          (by rw [h0, add_sub_cancel_left]; exact h3)
        refine ⟨h4, ?_⟩
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 * B by positivity)
        have := (hst1 s).2
        linarith
      refine ⟨fun s => (hst2 s).2.trans (mul_le_mul_of_nonneg_right hF2 (abs_nonneg _)), ?_⟩
      have h1 : #{s | 0 < ev (φ (J s)) p} = #{s | 0 < ev (Sum.elim H' H'' s) p} := by
        congr 1
        ext s
        simp only [mem_filter, mem_univ, true_and]
        exact (hst2 s).1.trans (hst1 s).1
      rw [h1, card_filter_elim (fun v => 0 < ev v p), g2, g4, dep_succ hd]
    · -- the exceptional class
      exfalso
      push Not at hsmall
      obtain ⟨e, he, hed, hne⟩ := hE3 q hqX ⟨hyO, hsmall⟩
      refine hpE e (by simp [he]) ?_
      rw [hed]
      exact hne
  · -- large last coordinate
    have hbig : ∀ z ∈ O d, z ≤ σ * q := fun z hz => by
      by_contra h
      exact hyO (hconv _ z hy0 (not_le.1 h).le hz)
    have hy1 : 1 ≤ σ * q := hbig 1 (O d).one_mem
    have hA : ∀ s, |ev (fun i : Fin (d + 1) => φ (J s) i.castSucc) p| ≤ A1 := fun s => by
      rcases halt with h | h
      · have h1 := ev_sub_le (v := J s) (w := 0) hR0 hpL (by rw [sub_zero]; exact hJR s)
        have h2 : (fun i : Fin (d + 1) => φ (J s) i.castSucc) = J s := funext (h _ (hJV s))
        have h3 : ev (0 : Fin (d + 1) → K) p = 0 := by simp [ev]
        rw [h2]
        rw [h3, sub_zero] at h1
        have : 0 ≤ A0 * R := by positivity
        linarith
      · refine (h.2 p hp _ (hJV s) R hR0 (hJR s)).trans ?_
        have : 0 ≤ ((d + 1 : ℕ) : K) * (R * L) := by positivity
        linarith
    have hst : ∀ s, (0 < ev (φ (J s)) p ↔ 0 < t (J s)) ∧ 1 ≤ 2 * C * |ev (φ (J s)) p| := fun s => by
      have hCp : 0 < C := by linarith
      have h1 := hbig (2 * C * A1) ((O d).mul_mem ((O d).mul_mem (ofNat_mem _ 2) hCO) hA1O)
      have h2 : |σ * q * t (J s)| = σ * q * |t (J s)| := by rw [abs_mul, abs_of_nonneg hy0]
      have h3 : σ * q ≤ C * (σ * q * |t (J s)|) := by
        have := mul_le_mul_of_nonneg_left (htJ s) hy0
        linarith
      obtain ⟨h4, h5⟩ := half_stable (a := σ * q * t (J s)) (b := ev (φ (J s)) p) (by
        rw [hev, add_sub_cancel_right]
        refine (hA s).trans ?_
        rw [h2]
        refine le_of_mul_le_mul_left ?_ (show 0 < 2 * C by positivity)
        linarith)
      refine ⟨h4.trans (mul_pos_iff_of_pos_left (by linarith)), ?_⟩
      rw [h2] at h5
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * C by positivity)
      linarith
    refine ⟨fun s => (hst s).2.trans (mul_le_mul_of_nonneg_right hF3 (abs_nonneg _)), ?_⟩
    rw [← htc]
    congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and]
    exact (hst s).1

end StretchedGridFlats
