import Conjectures.ErdosStretchedExponentialFrequencies.Pairs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Signed relations and moments

Signed relations among four tail frequencies are counted with the pair estimate, and the count
bounds the fourth moment of trigonometric sums over sets of tail indices.
-/

open Finset Filter Topology MeasureTheory

namespace ErdosStretchedExponentialFrequencies

/-! ### Moments as counts of signed relations -/

/-- The trigonometric sum over a finite set of indices. -/
noncomputable def trig (m : ℕ → ℤ) (θ : ℕ → ℝ) (I : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ I, Real.cos (2 * Real.pi * m k * x + θ k)

lemma trig_continuous (m : ℕ → ℤ) (θ : ℕ → ℝ) (I : Finset ℕ) : Continuous (trig m θ I) := by
  unfold trig; fun_prop

/-- The sign attached to a truth value. -/
def sg (s : Bool) : ℤ := if s then 1 else -1

lemma sg_cases (s : Bool) : sg s = 1 ∨ sg s = -1 := by cases s <;> simp [sg]

/-- Ordered `n`-tuples of signed indices from `I` whose signed frequencies add up to zero. -/
def relSet (n : ℕ) (m : ℕ → ℤ) (I : Finset ℕ) : Finset (Fin n → Bool × ℕ) :=
  {f ∈ Fintype.piFinset fun _ => univ ×ˢ I | ∑ i, sg (f i).1 * m (f i).2 = 0}

lemma mem_relSet {n : ℕ} {m : ℕ → ℤ} {I : Finset ℕ} {f : Fin n → Bool × ℕ} :
    f ∈ relSet n m I ↔ (∀ i, (f i).2 ∈ I) ∧ ∑ i, sg (f i).1 * m (f i).2 = 0 := by
  simp [relSet, Fintype.mem_piFinset]

lemma integral_character (M : ℤ) (c : ℝ) :
    ‖∫ x in (0 : ℝ)..1, Complex.exp (((2 * Real.pi * M * x + c : ℝ) : ℂ) * Complex.I)‖ ≤
      if M = 0 then 1 else 0 := by
  by_cases hM : M = 0
  · simp only [hM, ite_true]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun x _ => ?_).trans ?_
    · rw [Complex.norm_exp_ofReal_mul_I]
    · simp
  · simp only [hM, ite_false]
    have hc : (2 * Real.pi * M * Complex.I : ℂ) ≠ 0 := by
      simp [hM, Real.pi_ne_zero]
    have h1 : ∀ x : ℝ, Complex.exp (((2 * Real.pi * M * x + c : ℝ) : ℂ) * Complex.I) =
        Complex.exp (c * Complex.I) * Complex.exp ((2 * Real.pi * M * Complex.I : ℂ) * x) := by
      intro x
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    have h2 : Complex.exp ((2 * Real.pi * M * Complex.I : ℂ) * (1 : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨M, by push_cast; ring⟩
    rw [h2]
    simp

/-- A moment of a trigonometric sum is at most the normalized number of signed relations. -/
lemma moment_le (n : ℕ) (m : ℕ → ℤ) (θ : ℕ → ℝ) (I : Finset ℕ) :
    ∫ x in (0 : ℝ)..1, trig m θ I x ^ n ≤ (relSet n m I).card / 2 ^ n := by
  let φ : Bool × ℕ → ℝ → ℂ := fun p x =>
    Complex.exp (((2 * Real.pi * (sg p.1 * m p.2 : ℤ) * x + sg p.1 * θ p.2 : ℝ) : ℂ) * Complex.I)
  have h1 : ∀ x, ((trig m θ I x : ℝ) : ℂ) = (1 / 2) * ∑ p ∈ univ ×ˢ I, φ p x := by
    intro x
    rw [sum_product, trig, Complex.ofReal_sum]
    simp only [Fintype.sum_bool, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [φ, sg]
    push_cast
    ring_nf
  have h2 : ∀ x, ((trig m θ I x ^ n : ℝ) : ℂ) = (1 / 2) ^ n *
      ∑ f ∈ Fintype.piFinset fun _ : Fin n => univ ×ˢ I, Complex.exp
        (((2 * Real.pi * (∑ i, sg (f i).1 * m (f i).2 : ℤ) * x +
          ∑ i, sg (f i).1 * θ (f i).2 : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [Complex.ofReal_pow, h1, mul_pow, sum_pow']
    congr 1
    refine sum_congr rfl fun f _ => ?_
    simp only [φ]
    rw [← Complex.exp_sum, ← sum_mul]
    congr 2
    push_cast
    rw [sum_add_distrib, mul_sum, sum_mul]
  have h3 : ((∫ x in (0 : ℝ)..1, trig m θ I x ^ n : ℝ) : ℂ) = (1 / 2) ^ n *
      ∑ f ∈ Fintype.piFinset fun _ : Fin n => univ ×ˢ I, ∫ x in (0 : ℝ)..1, Complex.exp
        (((2 * Real.pi * (∑ i, sg (f i).1 * m (f i).2 : ℤ) * x +
          ∑ i, sg (f i).1 * θ (f i).2 : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [h2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    intro f _
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h4 : ‖((∫ x in (0 : ℝ)..1, trig m θ I x ^ n : ℝ) : ℂ)‖ ≤
      (1 / 2) ^ n * (relSet n m I).card := by
    rw [h3, norm_mul]
    refine mul_le_mul (by simp) ?_ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ((sum_le_sum fun f _ => integral_character _ _).trans ?_)
    rw [relSet, card_filter]
    push_cast
    exact le_rfl
  rw [Complex.norm_real] at h4
  calc _ ≤ _ := (le_abs_self _).trans h4
    _ = _ := by rw [one_div, inv_pow]; ring

section tail

variable {α c₀ : ℝ} {k₀ : ℕ} {m : ℕ → ℤ}

lemma signed_pair_zero (h : TailGap α c₀ k₀ m) {p q : Bool × ℕ} (hp : k₀ ≤ p.2) (hq : k₀ ≤ q.2)
    (he : sg p.1 * m p.2 + sg q.1 * m q.2 = 0) : p.2 = q.2 := by
  have h1 := (h _ hp).1
  have h2 := (h _ hq).1
  refine h.strictMonoOn.injOn hp hq ?_
  rcases sg_cases p.1 with a | a <;> rcases sg_cases q.1 with b | b <;> rw [a, b] at he <;> omega

/-- The second moment is at most half the number of indices. -/
lemma second_moment (h : TailGap α c₀ k₀ m) (θ : ℕ → ℝ) (I : Finset ℕ) (hI : ∀ k ∈ I, k₀ ≤ k) :
    ∫ x in (0 : ℝ)..1, trig m θ I x ^ 2 ≤ I.card / 2 := by
  classical
  have hcard : (relSet 2 m I).card ≤ 2 * I.card := by
    have hinj : Set.InjOn (fun f : Fin 2 → Bool × ℕ => f 0) (relSet 2 m I) := by
      intro f hf g hg hfg
      obtain ⟨f1, f2⟩ := mem_relSet.1 hf
      obtain ⟨g1, g2⟩ := mem_relSet.1 hg
      rw [Fin.sum_univ_two] at f2 g2
      have e1 := signed_pair_zero h (hI _ (f1 0)) (hI _ (f1 1)) f2
      have e2 := signed_pair_zero h (hI _ (g1 0)) (hI _ (g1 1)) g2
      have hfg' : f 0 = g 0 := hfg
      have hpos := (h _ (hI _ (f1 0))).1
      have e3 : (f 1).2 = (g 1).2 := by rw [← e1, ← e2, hfg']
      have e4 : (f 1).1 = (g 1).1 := by
        rw [← e1] at f2
        rw [← e2, ← hfg'] at g2
        have : (sg (f 1).1 - sg (g 1).1) * m (f 0).2 = 0 := by linarith
        have h5 := (mul_eq_zero.1 this).resolve_right hpos.ne'
        revert h5
        cases (f 1).1 <;> cases (g 1).1 <;> simp [sg]
      funext i
      fin_cases i
      · exact hfg'
      · exact Prod.ext e4 e3
    have hmaps : ∀ f ∈ relSet 2 m I, f 0 ∈ (univ : Finset Bool) ×ˢ I := fun f hf => by
      simp [(mem_relSet.1 hf).1 0]
    refine (card_le_card_of_injOn _ hmaps hinj).trans ?_
    simp [card_product]
  have h1 := moment_le 2 m θ I
  have h2 : ((relSet 2 m I).card : ℝ) ≤ 2 * I.card := by exact_mod_cast hcard
  linarith

/-! ### Four frequencies -/

/-- Signed representations of a nonzero target by two tail frequencies, in either order. -/
lemma signed_pairs_card (h : TailGap α c₀ k₀ m) {N P : ℕ}
    (hP : ∀ D σ : ℝ, 0 < D → σ = 1 ∨ σ = -1 → (pairSet k₀ N m D σ).card ≤ P)
    {I : Finset ℕ} (hI : ∀ k ∈ I, k₀ ≤ k ∧ k ≤ N) {E : ℤ} (hE : E ≠ 0)
    (S : Finset ((Bool × ℕ) × (Bool × ℕ)))
    (hS : ∀ p ∈ S, p.1.2 ∈ I ∧ p.2.2 ∈ I ∧ sg p.1.1 * m p.1.2 + sg p.2.1 * m p.2.2 = E) :
    S.card ≤ (2 * P + 1) * 4 := by
  classical
  -- increasing pairs with prescribed signs
  have hinc : ∀ (s t : Bool) (R : Finset (ℕ × ℕ)), (∀ q ∈ R, q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2 ∧
      sg s * m q.1 + sg t * m q.2 = E) → R.card ≤ P := by
    intro s t R hR
    rcases R.eq_empty_or_nonempty with he | ⟨q₀, hq₀⟩
    · simp [he]
    have hst : (-(sg s * sg t) : ℤ) = 1 ∨ (-(sg s * sg t) : ℤ) = -1 := by
      cases s <;> cases t <;> simp [sg]
    have heq : ∀ q ∈ R, m q.2 = sg t * E + -(sg s * sg t) * m q.1 := by
      intro q hq
      rw [← (hR q hq).2.2.2]
      cases s <;> cases t <;> simp [sg]
    have hD : 0 < sg t * E := by
      have e := heq q₀ hq₀
      obtain ⟨g1, g2, g3, -⟩ := hR q₀ hq₀
      have g4 := h.strictMonoOn (hI _ g1).1 (hI _ g2).1 g3
      have g5 := (h _ (hI _ g1).1).1
      rcases hst with a | a <;> rw [a] at e <;> linarith
    refine le_trans (card_le_card ?_) (hP ((sg t * E : ℤ) : ℝ) ((-(sg s * sg t) : ℤ) : ℝ)
      (by exact_mod_cast hD) (by rcases hst with a | a <;> simp [a]))
    intro q hq
    obtain ⟨g1, g2, g3, -⟩ := hR q hq
    exact mem_pairSet.2 ⟨(hI _ g2).2, (hI _ g1).1, g3, by exact_mod_cast heq q hq⟩
  have hfib : ∀ st ∈ (univ : Finset (Bool × Bool)), #{p ∈ S | (p.1.1, p.2.1) = st} ≤ 2 * P + 1 := by
    rintro ⟨s, t⟩ -
    set R := ({p ∈ S | (p.1.1, p.2.1) = (s, t)} : Finset _).image fun p => (p.1.2, p.2.2)
    have hRc : R.card = #{p ∈ S | (p.1.1, p.2.1) = (s, t)} := by
      refine card_image_of_injOn ?_
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ hp' he
      have e1 := (mem_filter.1 hp).2
      have e2 := (mem_filter.1 hp').2
      simp only [Prod.mk.injEq] at e1 e2 he ⊢
      exact ⟨⟨e1.1.trans e2.1.symm, he.1⟩, e1.2.trans e2.2.symm, he.2⟩
    have hR : ∀ q ∈ R, q.1 ∈ I ∧ q.2 ∈ I ∧ sg s * m q.1 + sg t * m q.2 = E := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      simp only [Prod.mk.injEq] at hp2
      rw [← hp2.1, ← hp2.2]
      exact hS p hp1
    rw [← hRc]
    have hsplit : R ⊆ {q ∈ R | q.1 < q.2} ∪ ({q ∈ R | q.2 < q.1} ∪ {q ∈ R | q.1 = q.2}) := by
      intro q hq
      simp only [mem_union, mem_filter, hq, true_and]
      omega
    have a1 : #{q ∈ R | q.1 < q.2} ≤ P := hinc s t _ fun q hq => by
      obtain ⟨g1, g2⟩ := mem_filter.1 hq
      obtain ⟨g3, g4, g5⟩ := hR q g1
      exact ⟨g3, g4, g2, g5⟩
    have a2 : #{q ∈ R | q.2 < q.1} ≤ P := by
      rw [← card_image_of_injective _ Prod.swap_injective]
      refine hinc t s _ fun q hq => ?_
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      obtain ⟨g1, g2⟩ := mem_filter.1 hq'
      obtain ⟨g3, g4, g5⟩ := hR q' g1
      exact ⟨g4, g3, g2, by rw [← g5]; simp only [Prod.fst_swap, Prod.snd_swap]; ring⟩
    have a3 : #{q ∈ R | q.1 = q.2} ≤ 1 := by
      refine card_le_one.2 fun q hq q' hq' => ?_
      obtain ⟨g1, g2⟩ := mem_filter.1 hq
      obtain ⟨g1', g2'⟩ := mem_filter.1 hq'
      obtain ⟨g3, g4, g5⟩ := hR q g1
      obtain ⟨g3', g4', g5'⟩ := hR q' g1'
      rw [← g2, ← add_mul] at g5
      rw [← g2', ← add_mul] at g5'
      have hne : sg s + sg t ≠ 0 := fun h0 => hE (by rw [← g5, h0, zero_mul])
      have h6 := mul_left_cancel₀ hne (g5.trans g5'.symm)
      have h7 := h.strictMonoOn.injOn (hI _ g3).1 (hI _ g3').1 h6
      exact Prod.ext h7 (by rw [← g2, ← g2', h7])
    have := (card_le_card hsplit).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  have := card_le_mul_card_image_of_maps_to (f := fun p : (Bool × ℕ) × (Bool × ℕ) =>
    (p.1.1, p.2.1)) (s := S) (fun p _ => mem_univ _) (2 * P + 1) hfib
  simpa using this

/-- Relations listed by decreasing index whose two leading terms do not cancel. -/
lemma sorted_relations_card (h : TailGap α c₀ k₀ m) (hc₀ : 0 < c₀) (hk₀ : 1 ≤ k₀) {N P : ℕ}
    (hN : 1 ≤ N)
    (hP : ∀ D σ : ℝ, 0 < D → σ = 1 ∨ σ = -1 → (pairSet k₀ N m D σ).card ≤ P)
    {I : Finset ℕ} (hI : ∀ k ∈ I, k₀ ≤ k ∧ k ≤ N) (S : Finset (Fin 4 → Bool × ℕ))
    (hS : ∀ f ∈ S, f ∈ relSet 4 m I ∧ (f 1).2 ≤ (f 0).2 ∧ (f 2).2 ≤ (f 1).2 ∧
      (f 3).2 ≤ (f 1).2 ∧ sg (f 0).1 * m (f 0).2 + sg (f 1).1 * m (f 1).2 ≠ 0) :
    S.card ≤ (2 * P + 1) * 4 *
      (4 * I.card * (⌊Real.log 3 / c₀ * (N : ℝ) ^ (1 - min α 1)⌋₊ + 1)) := by
  classical
  set W := ⌊Real.log 3 / c₀ * (N : ℝ) ^ (1 - min α 1)⌋₊
  -- the possible leading pairs
  let T : Finset ((Bool × ℕ) × (Bool × ℕ)) :=
    ((univ : Finset (Bool × Bool)) ×ˢ (I ×ˢ range (W + 1))).image
      fun z => ((z.1.1, z.2.1), (z.1.2, z.2.1 - z.2.2))
  have hT : T.card ≤ 4 * I.card * (W + 1) := by
    refine card_image_le.trans (le_of_eq ?_)
    simp [card_product, mul_assoc]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmaps : ∀ f ∈ S, (f 0, f 1) ∈ T := by
    intro f hf
    obtain ⟨hr, h1, h2, h3, h4⟩ := hS f hf
    obtain ⟨g1, g2⟩ := mem_relSet.1 hr
    rw [Fin.sum_univ_four] at g2
    have p0 := (h _ (hI _ (g1 0)).1).1
    have p1 := (h _ (hI _ (g1 1)).1).1
    have p2 := (h _ (hI _ (g1 2)).1).1
    have p3 := (h _ (hI _ (g1 3)).1).1
    have q2 := h.strictMonoOn.monotoneOn (hI _ (g1 2)).1 (hI _ (g1 1)).1 h2
    have q3 := h.strictMonoOn.monotoneOn (hI _ (g1 3)).1 (hI _ (g1 1)).1 h3
    have h5 : m (f 0).2 ≤ 3 * m (f 1).2 := by
      rcases sg_cases (f 0).1 with a | a <;> rcases sg_cases (f 1).1 with b | b <;>
      rcases sg_cases (f 2).1 with c | c <;> rcases sg_cases (f 3).1 with d | d <;>
      rw [a, b, c, d] at g2 <;> linarith
    have h6 := h.log_gap hc₀ hk₀ (hI _ (g1 1)).1 h1 (hI _ (g1 0)).2
    have p0' : (0 : ℝ) < m (f 0).2 := by exact_mod_cast p0
    have p1' : (0 : ℝ) < m (f 1).2 := by exact_mod_cast p1
    have h7 : Real.log (m (f 0).2) - Real.log (m (f 1).2) ≤ Real.log 3 := by
      rw [← Real.log_div p0'.ne' p1'.ne']
      refine Real.log_le_log (div_pos p0' p1') ?_
      rw [div_le_iff₀ p1']
      exact_mod_cast h5
    have h8 : ((f 0).2 : ℝ) - (f 1).2 ≤ Real.log 3 / c₀ * (N : ℝ) ^ (1 - min α 1) := by
      have e : (N : ℝ) ^ (1 - min α 1) = ((N : ℝ) ^ (min α 1 - 1))⁻¹ := by
        rw [← Real.rpow_neg hN0.le]; ring_nf
      have h0 : 0 < (N : ℝ) ^ (min α 1 - 1) := Real.rpow_pos_of_pos hN0 _
      rw [e, ← div_eq_mul_inv, div_div, le_div_iff₀ (mul_pos hc₀ h0)]
      linarith
    have h9 : (((f 0).2 - (f 1).2 : ℕ) : ℝ) ≤ Real.log 3 / c₀ * (N : ℝ) ^ (1 - min α 1) := by
      rwa [Nat.cast_sub h1]
    have h10 : (f 0).2 - (f 1).2 ≤ W := Nat.le_floor h9
    refine mem_image.2 ⟨(((f 0).1, (f 1).1), ((f 0).2, (f 0).2 - (f 1).2)), ?_, ?_⟩
    · simp only [mem_product, mem_univ, true_and, mem_range]
      exact ⟨g1 0, by omega⟩
    · have : (f 0).2 - ((f 0).2 - (f 1).2) = (f 1).2 := by omega
      simp [this]
  have hfib : ∀ t ∈ T, #{f ∈ S | (f 0, f 1) = t} ≤ (2 * P + 1) * 4 := by
    intro t _
    set R := {f ∈ S | (f 0, f 1) = t}
    rcases R.eq_empty_or_nonempty with he | ⟨f₀, hf₀⟩
    · simp [he]
    obtain ⟨hf₀S, hf₀t⟩ := mem_filter.1 hf₀
    have hinj : Set.InjOn (fun f : Fin 4 → Bool × ℕ => (f 2, f 3)) R := by
      intro f hf g hg he
      have e1 := (mem_filter.1 hf).2
      have e2 := (mem_filter.1 hg).2
      rw [← e2] at e1
      simp only [Prod.mk.injEq] at e1 he
      funext i
      fin_cases i
      exacts [e1.1, e1.2, he.1, he.2]
    rw [← card_image_of_injOn hinj]
    refine signed_pairs_card h hP hI
      (E := -(sg (f₀ 0).1 * m (f₀ 0).2 + sg (f₀ 1).1 * m (f₀ 1).2))
      (neg_ne_zero.2 (hS f₀ hf₀S).2.2.2.2) _ ?_
    intro p hp
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hp
    obtain ⟨hfS, hft⟩ := mem_filter.1 hf
    rw [← hf₀t] at hft
    simp only [Prod.mk.injEq] at hft
    obtain ⟨g1, g2⟩ := mem_relSet.1 (hS f hfS).1
    rw [Fin.sum_univ_four, hft.1, hft.2] at g2
    exact ⟨g1 2, g1 3, by simp only; linarith⟩
  refine (card_le_mul_card_image_of_maps_to hmaps _ hfib).trans ?_
  exact Nat.mul_le_mul_left _ hT

/-- Every tuple becomes ordered by decreasing index after a permutation, so permutation-invariant
families of tuples are at most `24` times as large as their ordered members. -/
lemma card_le_sorted (S : Finset (Fin 4 → Bool × ℕ))
    (hperm : ∀ f ∈ S, ∀ π : Equiv.Perm (Fin 4), f ∘ π ∈ S) :
    S.card ≤ 24 * #{f ∈ S | (f 1).2 ≤ (f 0).2 ∧ (f 2).2 ≤ (f 1).2 ∧ (f 3).2 ≤ (f 1).2} := by
  classical
  set R := {f ∈ S | (f 1).2 ≤ (f 0).2 ∧ (f 2).2 ≤ (f 1).2 ∧ (f 3).2 ≤ (f 1).2}
  have hsub : S ⊆ (univ : Finset (Equiv.Perm (Fin 4))).biUnion fun π => R.image (· ∘ π) := by
    intro f hf
    let k : Fin 4 → ℕᵒᵈ := fun i => OrderDual.toDual (f i).2
    let π := Tuple.sort k
    have hmono := Tuple.monotone_sort k
    have hle : ∀ i j, i ≤ j → (f (π j)).2 ≤ (f (π i)).2 := fun i j hij => hmono hij
    refine mem_biUnion.2 ⟨π⁻¹, mem_univ _, mem_image.2 ⟨f ∘ π, ?_, ?_⟩⟩
    · exact mem_filter.2 ⟨hperm f hf π, hle 0 1 (by decide), hle 1 2 (by decide),
        hle 1 3 (by decide)⟩
    · funext i
      simp
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun π _ => card_image_le).trans ?_
  simp [Fintype.card_perm, Nat.factorial]

lemma relSet_perm {n : ℕ} {I : Finset ℕ} {f : Fin n → Bool × ℕ} (hf : f ∈ relSet n m I)
    (π : Equiv.Perm (Fin n)) : f ∘ π ∈ relSet n m I := by
  obtain ⟨h1, h2⟩ := mem_relSet.1 hf
  refine mem_relSet.2 ⟨fun i => h1 (π i), ?_⟩
  rw [← h2]
  exact Equiv.sum_comp π fun i => sg (f i).1 * m (f i).2

/-- Ordered signed quadruples of tail frequencies which add up to zero and have pairwise distinct
absolute values, given by their signs and indices. -/
def distinctRelSet (m : ℕ → ℤ) (I : Finset ℕ) : Finset (Fin 4 → Bool × ℕ) :=
  {f ∈ relSet 4 m I | Function.Injective fun i => (f i).2}

lemma distinct_relations_nat (h : TailGap α c₀ k₀ m) (hc₀ : 0 < c₀) (hk₀ : 1 ≤ k₀) {N P : ℕ}
    (hN : 1 ≤ N)
    (hP : ∀ D σ : ℝ, 0 < D → σ = 1 ∨ σ = -1 → (pairSet k₀ N m D σ).card ≤ P)
    {I : Finset ℕ} (hI : ∀ k ∈ I, k₀ ≤ k ∧ k ≤ N) :
    (distinctRelSet m I).card ≤ 24 * ((2 * P + 1) * 4 *
      (4 * I.card * (⌊Real.log 3 / c₀ * (N : ℝ) ^ (1 - min α 1)⌋₊ + 1))) := by
  classical
  refine (card_le_sorted _ ?_).trans (Nat.mul_le_mul_left _
    (sorted_relations_card h hc₀ hk₀ hN hP hI _ ?_))
  · intro f hf π
    obtain ⟨h1, h2⟩ := mem_filter.1 hf
    exact mem_filter.2 ⟨relSet_perm h1 π, h2.comp π.injective⟩
  · intro f hf
    obtain ⟨hf1, hf2, hf3, hf4⟩ := mem_filter.1 hf
    obtain ⟨h1, h2⟩ := mem_filter.1 hf1
    refine ⟨h1, hf2, hf3, hf4, fun h0 => ?_⟩
    obtain ⟨g1, -⟩ := mem_relSet.1 h1
    have := h2 (signed_pair_zero h (hI _ (g1 0)).1 (hI _ (g1 1)).1 h0)
    exact absurd this (by decide)

lemma all_relations_nat (h : TailGap α c₀ k₀ m) (hc₀ : 0 < c₀) (hk₀ : 1 ≤ k₀) {N P : ℕ}
    (hN : 1 ≤ N)
    (hP : ∀ D σ : ℝ, 0 < D → σ = 1 ∨ σ = -1 → (pairSet k₀ N m D σ).card ≤ P)
    {I : Finset ℕ} (hI : ∀ k ∈ I, k₀ ≤ k ∧ k ≤ N) :
    (relSet 4 m I).card ≤ 24 * ((2 * P + 1) * 4 *
      (4 * I.card * (⌊Real.log 3 / c₀ * (N : ℝ) ^ (1 - min α 1)⌋₊ + 1)) + 16 * I.card ^ 2) := by
  classical
  refine (card_le_sorted _ fun f hf π => relSet_perm hf π).trans (Nat.mul_le_mul_left _ ?_)
  set R := {f ∈ relSet 4 m I | (f 1).2 ≤ (f 0).2 ∧ (f 2).2 ≤ (f 1).2 ∧ (f 3).2 ≤ (f 1).2}
  rw [← card_filter_add_card_filter_not
    (fun f => sg (f 0).1 * m (f 0).2 + sg (f 1).1 * m (f 1).2 ≠ 0)]
  refine add_le_add (sorted_relations_card h hc₀ hk₀ hN hP hI _ ?_) ?_
  · intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hf1
    exact ⟨h1, h2, h3, h4, hf2⟩
  · let g : (Fin 4 → Bool × ℕ) → ((Fin 4 → Bool) × (ℕ × ℕ)) := fun f =>
      (fun i => (f i).1, ((f 0).2, (f 2).2))
    have hrep : ∀ f ∈ ({f ∈ R | ¬ sg (f 0).1 * m (f 0).2 + sg (f 1).1 * m (f 1).2 ≠ 0} :
        Finset _), (∀ i, (f i).2 ∈ I) ∧ (f 0).2 = (f 1).2 ∧ (f 2).2 = (f 3).2 := by
      intro f hf
      obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
      obtain ⟨g1, g2⟩ := mem_relSet.1 (mem_filter.1 hf1).1
      push Not at hf2
      rw [Fin.sum_univ_four, hf2, zero_add] at g2
      exact ⟨g1, signed_pair_zero h (hI _ (g1 0)).1 (hI _ (g1 1)).1 hf2,
        signed_pair_zero h (hI _ (g1 2)).1 (hI _ (g1 3)).1 g2⟩
    have hmaps : ∀ f ∈ ({f ∈ R | ¬ sg (f 0).1 * m (f 0).2 + sg (f 1).1 * m (f 1).2 ≠ 0} :
        Finset _), g f ∈ (univ : Finset (Fin 4 → Bool)) ×ˢ (I ×ˢ I) := by
      intro f hf
      obtain ⟨g1, -, -⟩ := hrep f hf
      simp [g, g1 0, g1 2]
    refine (card_le_card_of_injOn g hmaps ?_).trans (le_of_eq ?_)
    · intro f hf f' hf' he
      obtain ⟨-, e1, e2⟩ := hrep f hf
      obtain ⟨-, e1', e2'⟩ := hrep f' hf'
      simp only [g, Prod.mk.injEq] at he
      obtain ⟨a1, a2, a3⟩ := he
      funext i
      refine Prod.ext (congrFun a1 i) ?_
      fin_cases i
      · exact a2
      · exact e1.symm.trans (a2.trans e1')
      · exact a3
      · exact e2.symm.trans (a3.trans e2')
    · simp [card_product, sq]

end tail

/-- The four-term counts in powers of `N`: relations with distinct magnitudes number
`O(N ^ (2 - b + ε))` with `b = min α 1`, and allowing repetitions adds a multiple of `|I| ^ 2`. -/
theorem relations_count {a α A C c₀ : ℝ} (ha : 0 < a) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hc₀ : 0 < c₀) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ → ℤ, Approx a α A C m → TailGap α c₀ k₀ m →
      ∀ N : ℕ, 1 ≤ N → ∀ I : Finset ℕ, (∀ k ∈ I, k₀ ≤ k ∧ k ≤ N) →
        ((distinctRelSet m I).card : ℝ) ≤ K * (N : ℝ) ^ (2 - min α 1 + ε) ∧
        ((relSet 4 m I).card : ℝ) ≤
          K * (N : ℝ) ^ (2 - min α 1 + ε) + 384 * (I.card : ℝ) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := pair_estimate ha hα hA hC hc₀ hk₀ hε
  set b := min α 1
  have hb1 : b ≤ 1 := min_le_right _ _
  have hlog3 : 0 ≤ Real.log 3 / c₀ := div_nonneg (Real.log_nonneg (by norm_num)) hc₀.le
  refine ⟨24 * ((2 * K + 1) * 4 * (4 * (Real.log 3 / c₀ + 1))), by positivity, ?_⟩
  intro m hm h N hN I hI
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set P := ⌊K * (N : ℝ) ^ ε⌋₊
  have hP : ∀ D σ : ℝ, 0 < D → σ = 1 ∨ σ = -1 → (pairSet k₀ N m D σ).card ≤ P :=
    fun D σ hD hσ => Nat.le_floor (hK m hm h N hN D σ hD hσ)
  have hcardI : (I.card : ℝ) ≤ N := by
    have : I ⊆ Icc 1 N := fun k hk => mem_Icc.2 ⟨hk₀.trans (hI k hk).1, (hI k hk).2⟩
    have := card_le_card this
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hNε : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 hε.le
  have hNb : 1 ≤ (N : ℝ) ^ (1 - b) := Real.one_le_rpow hN1 (by linarith)
  have e1 : (2 * (P : ℝ) + 1) ≤ (2 * K + 1) * (N : ℝ) ^ ε := by
    have := Nat.floor_le (by positivity : 0 ≤ K * (N : ℝ) ^ ε)
    linarith
  have e2 : ((⌊Real.log 3 / c₀ * (N : ℝ) ^ (1 - b)⌋₊ : ℝ) + 1) ≤
      (Real.log 3 / c₀ + 1) * (N : ℝ) ^ (1 - b) := by
    have := Nat.floor_le (by positivity : 0 ≤ Real.log 3 / c₀ * (N : ℝ) ^ (1 - b))
    linarith
  have hexp : (N : ℝ) ^ (2 - b + ε) = (N : ℝ) ^ ε * (N * (N : ℝ) ^ (1 - b)) := by
    rw [show (2 - b + ε) = ε + (1 + (1 - b)) by ring, Real.rpow_add hN0, Real.rpow_add hN0,
      Real.rpow_one]
  have e3 : (24 : ℝ) * ((2 * P + 1) * 4 *
      (4 * I.card * (⌊Real.log 3 / c₀ * (N : ℝ) ^ (1 - b)⌋₊ + 1))) ≤
      24 * ((2 * K + 1) * 4 * (4 * (Real.log 3 / c₀ + 1))) * (N : ℝ) ^ (2 - b + ε) := by
    rw [hexp]
    calc _ ≤ 24 * ((2 * K + 1) * (N : ℝ) ^ ε * 4 *
          (4 * N * ((Real.log 3 / c₀ + 1) * (N : ℝ) ^ (1 - b)))) := by gcongr
      _ = _ := by ring
  constructor
  · have h1 := distinct_relations_nat h hc₀ hk₀ hN hP hI
    refine le_trans ?_ e3
    exact_mod_cast h1
  · have h1 := all_relations_nat h hc₀ hk₀ hN hP hI
    have h2 : ((relSet 4 m I).card : ℝ) ≤ 24 * ((2 * P + 1) * 4 *
      (4 * I.card * (⌊Real.log 3 / c₀ * (N : ℝ) ^ (1 - b)⌋₊ + 1)) + 16 * (I.card : ℝ) ^ 2) := by
      exact_mod_cast h1
    linarith

end ErdosStretchedExponentialFrequencies
