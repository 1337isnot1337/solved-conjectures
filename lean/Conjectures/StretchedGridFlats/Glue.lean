import Conjectures.StretchedGridFlats.Basis
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# The gluing lemma with explicit margins

`glue` is the gluing lemma (Lemma 3 of the written proof) over an arbitrary ordered field. All
margins are bounded by elements of a given subring, so neither compactness nor Tarski's
theorem is used.
-/

namespace StretchedGridFlats

open Finset Module

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The family `H` is `D`-deep in `V` with margin `C⁻¹`: for every functional `l` and every `v` in
the unit ball of `V`, at least `D` members satisfy `l v ≤ C * l (H j)`. -/
def Deep {ι κ : Type*} [Fintype κ] (V : Submodule K (ι → K)) (H : κ → ι → K) (D : ℕ) (C : K) :
    Prop :=
  ∀ l : (ι → K) →ₗ[K] K, ∀ v ∈ V, Bdd 1 v → D ≤ #{j | l v ≤ C * l (H j)}

lemma card_filter_elim {α β γ : Type*} [Fintype α] [Fintype β] (p : γ → Prop)
    [DecidablePred p] (f : α → γ) (g : β → γ) :
    #{s | p (Sum.elim f g s)} = #{a | p (f a)} + #{b | p (g b)} := by
  rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  rfl

/-- The estimate for the first family when the normal component of `l` dominates. -/
lemma dominated {a c x y τ κ E : K} (hx : |x| ≤ E * a) (hE : 0 ≤ E) {F : K} (ha : a ≤ F * |c|)
    (hEF : 2 * (E * F) ≤ τ) (hκ : 2 * κ ≤ τ) (hy : τ ≤ |y|) (hcy : 0 ≤ c * y) :
    κ * |c| ≤ x + c * y := by
  have h1 : c * y = |c| * |y| := by rw [← abs_mul, abs_of_nonneg hcy]
  have h2 := neg_abs_le x
  have h3 : E * a ≤ E * (F * |c|) := mul_le_mul_of_nonneg_left ha hE
  have h4 : 2 * (E * F) * |c| ≤ τ * |c| := mul_le_mul_of_nonneg_right hEF (abs_nonneg c)
  have h5 : 2 * κ * |c| ≤ τ * |c| := mul_le_mul_of_nonneg_right hκ (abs_nonneg c)
  have h6 : τ * |c| ≤ |y| * |c| := mul_le_mul_of_nonneg_right hy (abs_nonneg c)
  rw [h1]
  linarith

/-- **The gluing lemma with margins.** Here `t` is the functional, `w` a vector with `t w = 1`,
and the elements `B` and `Θ` of the subring `O` bound the input and the inverse of the
allowed change. -/
theorem glue {ι κ' κ'' : Type*} [Finite ι] [Nonempty ι] [Fintype κ'] [Fintype κ''] {O : Subring K}
    (V : Submodule K (ι → K)) (t : (ι → K) →ₗ[K] K) {w : ι → K} (hw : w ∈ V)
    (htw : t w = 1) {B : K} (hBO : B ∈ O) (hB : 1 ≤ B) (hwB : Bdd B w)
    (htB : ∀ v ∈ V, ∀ R, 0 ≤ R → Bdd R v → |t v| ≤ B * R)
    {H' : κ' → ι → K} {H'' : κ'' → ι → K} {D D' D'' : ℕ} (hD : D = D' + D'')
    (hc' : Fintype.card κ' = D + D') (hc'' : D'' ≤ Fintype.card κ'')
    (hV' : ∀ j, H' j ∈ V) (hB' : ∀ j, Bdd B (H' j)) (hd' : Deep V H' D' B)
    (hV'' : ∀ j, H'' j ∈ V ⊓ LinearMap.ker t) (hB'' : ∀ j, Bdd B (H'' j))
    (hd'' : Deep (V ⊓ LinearMap.ker t) H'' D'' B) {Θ : K} (hΘO : Θ ∈ O) (hΘ : 1 ≤ Θ) :
    ∃ (J' : κ' → ι → K) (J'' : κ'' → ι → K) (C : K), C ∈ O ∧ 1 ≤ C ∧
      (∀ j, J' j ∈ V) ∧ (∀ j, J'' j ∈ V) ∧
      (∀ j, Bdd Θ⁻¹ (J' j - H' j)) ∧ (∀ j, Bdd Θ⁻¹ (J'' j - H'' j)) ∧
      (∀ s, 1 ≤ C * |t (Sum.elim J' J'' s)|) ∧
      #{s | 0 < t (Sum.elim J' J'' s)} = D ∧ Deep V (Sum.elim J' J'') D C := by
  classical
  obtain ⟨n, hn1, hsup⟩ := exists_sup (K := K) (ι := ι)
  set C0 : K := (n : K) with hC0
  have hC0O : C0 ∈ O := natCast_mem O n
  have hC1 : 1 ≤ C0 := by rw [hC0]; exact_mod_cast hn1
  clear_value C0
  have hB0 : 0 < B := by linarith
  have hC00 : 0 < C0 := by linarith
  have hΘ0 : 0 < Θ := by linarith
  -- the constants
  set P : K := 2 * C0 * B ^ 2 * Θ with hP
  set R' : K := B + B * B * B with hR'
  set M : K := 4 * C0 * B ^ 2 with hM
  set Q : K := 4 * C0 * R' * B * M * Θ * P with hQ
  have hPO : P ∈ O := by
    exact O.mul_mem (O.mul_mem (O.mul_mem (ofNat_mem O 2) hC0O) (O.pow_mem hBO 2)) hΘO
  have hR'O : R' ∈ O := O.add_mem hBO (O.mul_mem (O.mul_mem hBO hBO) hBO)
  have hMO : M ∈ O := O.mul_mem (O.mul_mem (ofNat_mem O 4) hC0O) (O.pow_mem hBO 2)
  have hQO : Q ∈ O := O.mul_mem (O.mul_mem (O.mul_mem (O.mul_mem (O.mul_mem (O.mul_mem
    (ofNat_mem O 4) hC0O) hR'O) hBO) hMO) hΘO) hPO
  have hP0 : 0 < P := by positivity
  have hR'0 : 0 < R' := by positivity
  have hR'1 : 1 ≤ R' := by
    have : 0 < B * B * B := by positivity
    linarith
  have hM0 : 0 < M := by positivity
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hCB : 1 ≤ C0 * B ^ 2 := one_le_mul_of_one_le_of_one_le hC1 hB2
  have hM4 : 4 ≤ M := by rw [hM]; linarith
  have hQ0 : 0 < Q := by positivity
  set τ : K := P⁻¹ with hτ
  set k : K := Q⁻¹ with hk
  have hτ0 : 0 < τ := inv_pos.2 hP0
  have hk0 : 0 < k := inv_pos.2 hQ0
  have e1 : τ * (2 * C0 * B ^ 2) * Θ = 1 := by
    rw [hτ, hP]; field_simp
  have e2 : k * (4 * C0 * R' * B * M) * Θ = τ := by
    rw [hk, hQ, hτ]; field_simp
  have f1 : τ * (2 * C0 * B ^ 2) ≤ 1 := by
    refine le_trans ?_ e1.le
    exact le_mul_of_one_le_right (by positivity) hΘ
  have f2 : k * (4 * C0 * R' * B * M) ≤ τ := by
    refine le_trans ?_ e2.le
    exact le_mul_of_one_le_right (by positivity) hΘ
  have hCRB : 1 ≤ C0 * R' * B :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hR'1) hB
  have f3 : 4 * (k * M) ≤ τ := by
    refine le_trans ?_ f2
    have : 0 < k * M := by positivity
    calc 4 * (k * M) ≤ 4 * (k * M) * (C0 * R' * B) := le_mul_of_one_le_right (by positivity) hCRB
      _ = _ := by ring
  have hτB : τ * B ≤ Θ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hΘ0, ← one_div, le_div_iff₀ (by positivity)]
    calc Θ * (τ * B) = τ * B * Θ * 1 := by ring
      _ ≤ τ * B * Θ * (2 * C0 * B) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := one_le_mul_of_one_le_of_one_le hC1 hB
        linarith
      _ = 1 := by rw [← e1]; ring
  have hkM : k * M * B ≤ Θ⁻¹ := by
    refine le_trans ?_ hτB
    refine mul_le_mul_of_nonneg_right ?_ hB0.le
    have : 0 < k * M := by positivity
    linarith
  have hkτ : 2 * k ≤ τ := by
    have : k * 4 ≤ k * M := mul_le_mul_of_nonneg_left hM4 hk0.le
    linarith
  have hτ1 : τ ≤ 1 := by
    have : τ ≤ τ * (2 * (C0 * B ^ 2)) := le_mul_of_one_le_right hτ0.le (by linarith)
    linarith
  have hkM1 : k * M ≤ 1 := by
    have : 0 < k * M := by positivity
    linarith
  -- the first new family
  set g : κ' → K := fun j => if 0 ≤ t (H' j) then 1 else -1 with hg
  have hg1 : ∀ j, |τ * g j| ≤ τ := fun j => by
    rw [abs_mul, abs_of_pos hτ0]
    simp only [hg]
    split_ifs <;> simp
  set J' : κ' → ι → K := fun j => H' j + (τ * g j) • w with hJ'
  have hJ'V : ∀ j, J' j ∈ V := fun j => V.add_mem (hV' j) (V.smul_mem _ hw)
  have htJ' : ∀ j, τ ≤ |t (J' j)| := fun j => by
    have : t (J' j) = t (H' j) + τ * g j := by simp [hJ', htw]
    rw [this]
    simp only [hg]
    split_ifs with h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hJ'U : ∀ l : (ι → K) →ₗ[K] K, ∀ j,
      l (J' j) = l (H' j - t (H' j) • w) + l w * t (J' j) := fun l j => by
    simp [hJ', htw]; ring
  have hUmem : ∀ v ∈ V, v - t v • w ∈ V ⊓ LinearMap.ker t := fun v hv =>
    ⟨V.sub_mem hv (V.smul_mem _ hw), by simp [htw]⟩
  have hUb : ∀ v ∈ V, ∀ R, 0 ≤ R → Bdd R v → Bdd (R + B * R * B) (v - t v • w) :=
    fun v hv R hR hvR => by
      have := hvR.add (hwB.smul (c := -t v) (C := B * R) (by rw [abs_neg]; exact htB v hv R hR hvR))
      rwa [neg_smul, ← sub_eq_add_neg] at this
  -- the number of members of the first family on which a functional is large
  have hdJ' : ∀ l : (ι → K) →ₗ[K] K, ∃ a, 0 ≤ a ∧
      (∀ v ∈ V, ∀ R, 0 ≤ R → Bdd R v → |l v| ≤ C0 * R * a) ∧
      D' ≤ #{j | a ≤ 2 * B * l (J' j)} := fun l => by
    obtain ⟨u, huV, hu1, hu0, hu⟩ := hsup V l
    refine ⟨l u, hu0, hu, (hd' l u huV hu1).trans (card_le_card fun j => ?_)⟩
    simp only [mem_filter, mem_univ, true_and]
    intro hj
    have h1 : l (J' j) = l (H' j) + τ * g j * l w := by simp [hJ']
    have h2 := hu w hw B hB0.le hwB
    have h3 : |τ * g j * l w| ≤ τ * (C0 * B * l u) := by
      rw [abs_mul]
      exact mul_le_mul (hg1 j) h2 (abs_nonneg _) hτ0.le
    have h4 := neg_abs_le (τ * g j * l w)
    have h5 : 2 * B * (τ * (C0 * B * l u)) = τ * (2 * C0 * B ^ 2) * l u := by ring
    have h6 := mul_le_mul_of_nonneg_right f1 hu0
    have h7 : 2 * B * -(τ * (C0 * B * l u)) ≤ 2 * B * (τ * g j * l w) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [h1]
    linarith
  have hpos : ∀ l : (ι → K) →ₗ[K] K, l w ≠ 0 → D' ≤ #{j | 0 < l (J' j)} := fun l hl => by
    obtain ⟨a, ha0, ha, h⟩ := hdJ' l
    refine h.trans (card_le_card fun j => ?_)
    simp only [mem_filter, mem_univ, true_and]
    intro hj
    have h1 := (abs_pos.2 hl).trans_le (ha w hw B hB0.le hwB)
    have h2 : 0 < a := pos_of_mul_pos_right h1 (by positivity)
    exact pos_of_mul_pos_right (h2.trans_le hj) (by positivity)
  set u := #{j | 0 < t (J' j)} with hu
  have hneg : #{j | t (J' j) < 0} = D + D' - u := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset κ')) (fun j => 0 < t (J' j))
    rw [card_univ, hc'] at h1
    have h2 : #{j | t (J' j) < 0} = #{j | ¬ 0 < t (J' j)} := by
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, not_lt]
      refine ⟨le_of_lt, fun h => lt_of_le_of_ne h fun h0 => ?_⟩
      have := htJ' j
      rw [h0, abs_zero] at this
      linarith
    omega
  have hu1 : D' ≤ u := hpos t (by rw [htw]; exact one_ne_zero)
  have hu2 : D' ≤ D + D' - u := by
    rw [← hneg]
    simpa using hpos (-t) (by simp [htw])
  have huD : u ≤ D := by
    have : u ≤ D + D' := by rw [← hc', ← card_univ]; exact card_filter_le _ _
    omega
  -- the second new family
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset κ'')) (n := D - u)
    (by rw [card_univ]; omega)
  set h : κ'' → K := fun j => if j ∈ T then M else -1 with hh
  have hh1 : ∀ j, -1 ≤ h j := fun j => by simp only [hh]; split_ifs <;> linarith
  have hhM : ∀ j, |k * h j| ≤ k * M := fun j => by
    rw [abs_mul, abs_of_pos hk0]
    refine mul_le_mul_of_nonneg_left ?_ hk0.le
    simp only [hh]
    split_ifs
    · rw [abs_of_pos hM0]
    · rw [abs_neg, abs_one]; linarith
  set J'' : κ'' → ι → K := fun j => H'' j + (k * h j) • w with hJ''
  have hlJ'' : ∀ l : (ι → K) →ₗ[K] K, ∀ j, l (J'' j) = l (H'' j) + k * h j * l w :=
    fun l j => by simp [hJ'']
  have htJ'' : ∀ j, t (J'' j) = k * h j := fun j => by
    rw [hlJ'', htw, show t (H'' j) = 0 from (hV'' j).2]; ring
  have htpos'' : #{j | 0 < t (J'' j)} = D - u := by
    rw [← hT]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, htJ'', hh]
    split_ifs with hj
    · simp only [hj, iff_true]; positivity
    · simp only [hj, iff_false, not_lt]; linarith
  set C4 : K := 4 * C0 * B ^ 2 + 2 * B + 2 * Q with hC4
  have hC4O : C4 ∈ O := O.add_mem (O.add_mem hMO (O.mul_mem (ofNat_mem O 2) hBO))
    (O.mul_mem (ofNat_mem O 2) hQO)
  have hC40 : 0 < C4 := by positivity
  have hkQ : k * Q = 1 := inv_mul_cancel₀ hQ0.ne'
  set P2 : K := C0 * (1 + B * 1 * B) + B with hP2
  have hP2O : P2 ∈ O := O.add_mem (O.mul_mem hC0O (O.add_mem O.one_mem
    (O.mul_mem (O.mul_mem hBO O.one_mem) hBO))) hBO
  have hP21 : 1 ≤ P2 := by
    have : 0 < C0 * (1 + B * 1 * B) := by positivity
    linarith
  have hC41 : 1 ≤ C4 := by
    have : 0 < 4 * C0 * B ^ 2 := by positivity
    linarith
  refine ⟨J', J'', P2 * C4, O.mul_mem hP2O hC4O, one_le_mul_of_one_le_of_one_le hP21 hC41, hJ'V,
    fun j => V.add_mem (hV'' j).1 (V.smul_mem _ hw), fun j => ?_, fun j => ?_, ?_, ?_, ?_⟩
  · simp only [hJ', add_sub_cancel_left]
    exact (hwB.smul (hg1 j)).mono hτB
  · simp only [hJ'', add_sub_cancel_left]
    exact (hwB.smul (hhM j)).mono hkM
  · have key : ∀ x : K, k ≤ x → 1 ≤ P2 * C4 * x := fun x hx => by
      have h1 : 1 ≤ C4 * k := by
        have : 0 < (4 * C0 * B ^ 2 + 2 * B) * k := by positivity
        rw [hC4]; linarith
      have h2 : C4 * k ≤ C4 * x := mul_le_mul_of_nonneg_left hx hC40.le
      rw [mul_assoc]
      exact one_le_mul_of_one_le_of_one_le hP21 (h1.trans h2)
    rintro (j | j)
    · exact key _ (le_trans (by linarith) (htJ' j))
    · refine key _ ?_
      simp only [Sum.elim_inr, htJ'', abs_mul, abs_of_pos hk0]
      refine le_mul_of_one_le_right hk0.le ?_
      simp only [hh]
      split_ifs
      · rw [abs_of_pos hM0]; linarith
      · simp
  · rw [card_filter_elim (fun v => 0 < t v)]
    omega
  -- the depth
  intro l v hvV hv1
  obtain ⟨u0, hu0U, hu01, ha0, ha⟩ := hsup (V ⊓ LinearMap.ker t) l
  set a := l u0 with haa
  set c := l w with hcc
  have hlv : l v ≤ P2 * (a + |c|) := by
    have h1 := ha _ (hUmem v hvV) _ (by positivity) (hUb v hvV 1 zero_le_one hv1)
    have h2 : l v = l (v - t v • w) + t v * c := by simp [hcc]
    have h3 := htB v hvV 1 zero_le_one hv1
    have h4 : |t v * c| ≤ B * |c| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h5 := le_abs_self (l (v - t v • w))
    have h6 := le_abs_self (t v * c)
    have h7 : 0 ≤ B * a := by positivity
    have h8 : 0 ≤ C0 * (1 + B * 1 * B) * |c| := by positivity
    rw [hP2, h2]
    linarith
  suffices hs : D ≤ #{s | a + |c| ≤ C4 * l (Sum.elim J' J'' s)} by
    refine hs.trans (card_le_card fun s => ?_)
    simp only [mem_filter, mem_univ, true_and]
    intro hs
    have := mul_le_mul_of_nonneg_left hs (zero_le_one.trans hP21)
    rw [mul_assoc]
    exact hlv.trans this
  rw [card_filter_elim (fun v => a + |c| ≤ C4 * l v)]
  have hcoef : ∀ y A x : K, 0 ≤ x → A ≤ C4 → y ≤ A * x → y ≤ C4 * x := fun y A x hx hA hy =>
    hy.trans (mul_le_mul_of_nonneg_right hA hx)
  have hdU := hd'' l u0 hu0U hu01
  rcases le_or_gt (2 * B * (k * M) * |c|) a with hcase | hcase
  · -- the tangential part dominates
    have h1 : D' ≤ #{j | a + |c| ≤ C4 * l (J' j)} := by
      obtain ⟨b, hb0, hb, hbc⟩ := hdJ' l
      refine hbc.trans (card_le_card fun j => ?_)
      simp only [mem_filter, mem_univ, true_and]
      intro hj
      have h1 : a ≤ C0 * 1 * b := (le_abs_self _).trans (hb u0 hu0U.1 1 zero_le_one hu01)
      have h2 : |c| ≤ C0 * B * b := hb w hw B hB0.le hwB
      have h3 : 0 ≤ l (J' j) := by
        by_contra hcon
        have : 2 * B * l (J' j) < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hcon)
        linarith
      refine hcoef _ (4 * C0 * B ^ 2) _ h3 (by rw [hC4]; linarith) ?_
      have h4 : C0 * 1 * b ≤ C0 * B * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hC00.le) hb0
      have h5 : C0 * B * b ≤ C0 * B * (2 * B * l (J' j)) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      linarith
    have h2 : D'' ≤ #{j | a + |c| ≤ C4 * l (J'' j)} := by
      refine hdU.trans (card_le_card fun j => ?_)
      simp only [mem_filter, mem_univ, true_and]
      intro hj
      have h1 : |k * h j * c| ≤ k * M * |c| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hhM j) (abs_nonneg _)
      have h2 := neg_abs_le (k * h j * c)
      have h3 : 2 * B * -(k * M * |c|) ≤ 2 * B * (k * h j * c) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : a ≤ 2 * B * l (J'' j) := by rw [hlJ'']; linarith
      have h5 : 0 ≤ l (J'' j) := by
        by_contra hcon
        have : 2 * B * l (J'' j) < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hcon)
        linarith
      refine hcoef _ (2 * B + Q) _ h5 (by
        have : 0 < 4 * C0 * B ^ 2 := by positivity
        rw [hC4]; linarith) ?_
      have h6 : 2 * B * (k * |c|) ≤ 2 * B * l (J'' j) := by
        refine le_trans ?_ (hcase.trans h4)
        have : k * 1 * |c| ≤ k * M * |c| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hk0.le)
            (abs_nonneg _)
        calc 2 * B * (k * |c|) = 2 * B * (k * 1 * |c|) := by ring
          _ ≤ 2 * B * (k * M * |c|) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      have h7 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h6 (by positivity)) hQ0.le
      have h8 : Q * (k * |c|) = |c| := by rw [← mul_assoc, mul_comm Q, hkQ, one_mul]
      linarith
    omega
  · -- the normal part dominates
    have hc0 : 0 < |c| := by
      rcases (abs_nonneg c).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at hcase; linarith
      · exact h0
    have hfin : ∀ x, k * |c| ≤ x → a + |c| ≤ C4 * x := fun x hx => by
      have hx0 : 0 ≤ x := le_trans (by positivity) hx
      refine hcoef _ (2 * Q) _ hx0 (by
        have : 0 < 4 * C0 * B ^ 2 := by positivity
        rw [hC4]; linarith) ?_
      have h1 : 2 * B * (k * M) ≤ 1 := by
        refine le_trans ?_ (f2.trans hτ1)
        have h0 : 1 ≤ 2 * (C0 * R') := by
          have := one_le_mul_of_one_le_of_one_le hC1 hR'1
          linarith
        calc 2 * B * (k * M) ≤ 2 * B * (k * M) * (2 * (C0 * R')) :=
              le_mul_of_one_le_right (by positivity) h0
          _ = _ := by ring
      have h2 : a ≤ |c| := hcase.le.trans (by
        simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg c))
      have h3 := mul_le_mul_of_nonneg_left hx hQ0.le
      have h4 : Q * (k * |c|) = |c| := by rw [← mul_assoc, mul_comm Q, hkQ, one_mul]
      linarith
    have hin : ∀ j, 0 ≤ c * t (J' j) → a + |c| ≤ C4 * l (J' j) := fun j hj => by
      refine hfin _ ?_
      rw [hJ'U l j]
      refine dominated (E := C0 * R') (F := 2 * B * (k * M)) ?_ (by positivity) hcase.le ?_ hkτ
        (htJ' j) hj
      · refine ha _ (hUmem _ (hV' j)) _ hR'0.le ?_
        exact hUb _ (hV' j) B hB0.le (hB' j)
      · refine le_trans (le_of_eq ?_) f2
        ring
    rcases lt_or_gt_of_ne (abs_pos.1 hc0) with hcneg | hcpos
    · -- `c < 0`
      have hca : |c| = -c := abs_of_neg hcneg
      have h1 : D + D' - u ≤ #{j | a + |c| ≤ C4 * l (J' j)} := by
        rw [← hneg]
        refine card_le_card fun j => ?_
        simp only [mem_filter, mem_univ, true_and]
        exact fun hj => hin j (mul_nonneg_of_nonpos_of_nonpos hcneg.le hj.le)
      have h2 : D'' - (D - u) ≤ #{j | a + |c| ≤ C4 * l (J'' j)} := by
        rw [← hT]
        refine (Nat.sub_le_sub_right hdU _).trans ((le_card_sdiff _ _).trans
          (card_le_card fun j => ?_))
        simp only [mem_filter, mem_univ, true_and, Finset.mem_sdiff]
        rintro ⟨hj, hjT⟩
        refine hfin _ ?_
        have h3 : 0 ≤ l (H'' j) := by
          by_contra hcon
          have : B * l (H'' j) < 0 := mul_neg_of_pos_of_neg hB0 (not_le.1 hcon)
          linarith
        rw [hlJ'', hca]
        simp only [hh, hjT, ite_false]
        linarith
      omega
    · -- `c > 0`
      have hca : |c| = c := abs_of_pos hcpos
      have h1 : u ≤ #{j | a + |c| ≤ C4 * l (J' j)} := by
        refine card_le_card fun j => ?_
        simp only [mem_filter, mem_univ, true_and]
        exact fun hj => hin j (mul_nonneg hcpos.le hj.le)
      have h2 : D - u ≤ #{j | a + |c| ≤ C4 * l (J'' j)} := by
        rcases le_or_gt (2 * (C0 * B * a)) (k * M * c) with hs | hs
        · rw [← hT]
          refine card_le_card fun j => ?_
          simp only [mem_filter, mem_univ, true_and]
          intro hj
          refine hfin _ ?_
          have h3 := ha (H'' j) (hV'' j) B hB0.le (hB'' j)
          have h4 := neg_abs_le (l (H'' j))
          have h5 : k * 4 * c ≤ k * M * c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM4 hk0.le) hcpos.le
          have h6 : 0 < k * c := by positivity
          rw [hlJ'', hca]
          simp only [hh, hj, ite_true]
          linarith
        · have : D - u ≤ D'' := by omega
          refine this.trans (hdU.trans (card_le_card fun j => ?_))
          simp only [mem_filter, mem_univ, true_and]
          intro hj
          refine hfin _ ?_
          have h3 : k * -1 * c ≤ k * h j * c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh1 j) hk0.le) hcpos.le
          have h4 : 2 * (k * c) ≤ l (H'' j) := by
            have h5 : 2 * (C0 * B * a) ≤ 2 * (C0 * B * (B * l (H'' j))) := by
              have := mul_le_mul_of_nonneg_left hj (show 0 ≤ C0 * B by positivity)
              linarith
            have h6 : 2 * (C0 * B ^ 2) * (2 * (k * c)) ≤ 2 * (C0 * B ^ 2) * l (H'' j) := by
              rw [hM] at hs
              linarith
            exact le_of_mul_le_mul_left h6 (by positivity)
          rw [hlJ'', hca]
          linarith
      omega

end StretchedGridFlats
