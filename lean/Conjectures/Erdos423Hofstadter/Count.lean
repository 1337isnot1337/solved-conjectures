import Conjectures.Erdos423Hofstadter.Setup

/-!
# Erdős 423: the counting core of the omission theorem

Test numbers `2^f q` with `q` prime in `(d + h, d + 2h)`, `d = 2^(f+1)`, `h` a hole.
Every represented test number crosses a block of holes with smallest hole `h₁` and largest
hole `h₂`.  We bound the number of primes for each block: blocks of small holes through a
divisor-function average, blocks reaching a distant hole through progressions.
-/

open Finset
open scoped Classical

namespace Erdos423Hofstadter

/-- The positive integers up to `X` missing from `A`. -/
noncomputable def holeSet (A : Set ℕ) (X : ℕ) : Finset ℕ := (Icc 1 X).filter (· ∉ A)

lemma card_holeSet (A : Set ℕ) (X : ℕ) : (holeSet A X).card = holeCount A X := rfl

/-- The primes `q` with `d + h < q < d + 2h`, `d = 2^(f+1)`. -/
def testPrimes (f h : ℕ) : Finset ℕ := (Ioo (2 ^ (f + 1) + h) (2 ^ (f + 1) + 2 * h)).filter Nat.Prime

/-- Test primes whose test number `2^f q` is represented across a block of holes with least
hole `h₁` and largest hole `h₂`. -/
noncomputable def blockSet (A : Set ℕ) (f h h₁ h₂ : ℕ) : Finset ℕ :=
  (testPrimes f h).filter (fun q => ∃ u v, u < v ∧ u ∈ A ∧ v ∈ A ∧
    2 ^ f * q = ∑ x ∈ (Icc u v).filter (· ∈ A), x ∧ u ≤ h₁ ∧ h₁ ≤ h₂ ∧ h₂ ≤ v ∧
    h₁ ∉ A ∧ h₂ ∉ A ∧ ∀ x ∈ Icc u v, x ∉ A → h₁ ≤ x ∧ x ≤ h₂)

/-! ## Good hole -/

lemma good_hole (A : Set ℕ) (X h0 : ℕ) (h0pos : 1 ≤ h0) (h0A : h0 ∉ A) (Z G : ℝ)
    (hG : 1 ≤ G) (hZX : Z ≤ X) (hpow : (h0 : ℝ) * G ^ (holeCount A X) ≤ Z) :
    ∃ h : ℕ, h0 ≤ h ∧ (h : ℝ) ≤ Z ∧ h ∉ A ∧ ∀ n : ℕ, h < n → (n : ℝ) ≤ h * G → n ∈ A := by
  by_contra H
  push Not at H
  set k := holeCount A X with hk
  let F : ℕ → Finset ℕ := fun i =>
    (Icc 1 X).filter (fun n => n ∉ A ∧ h0 ≤ n ∧ (n : ℝ) ≤ h0 * G ^ i)
  have hGi : ∀ i, i ≤ k → (h0 : ℝ) * G ^ i ≤ Z := by
    intro i hi
    calc (h0 : ℝ) * G ^ i ≤ h0 * G ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hi) (by positivity)
      _ ≤ Z := hpow
  have claim : ∀ i, i ≤ k → i + 1 ≤ (F i).card := by
    intro i
    induction i with
    | zero =>
      intro _
      have hmem : h0 ∈ F 0 := by
        simp only [F, Finset.mem_filter, Finset.mem_Icc, pow_zero, mul_one]
        have : (h0 : ℝ) ≤ X := by
          have := hGi 0 (Nat.zero_le _); simp at this; linarith
        refine ⟨⟨h0pos, by exact_mod_cast this⟩, h0A, le_refl _, le_refl _⟩
      simpa using Finset.card_pos.mpr ⟨h0, hmem⟩
    | succ i ih =>
      intro hi
      have hi' : i ≤ k := by omega
      have hc := ih hi'
      have hne : (F i).Nonempty := Finset.card_pos.mp (by omega)
      set m := (F i).max' hne with hm
      have hmF : m ∈ F i := (F i).max'_mem hne
      simp only [F, Finset.mem_filter, Finset.mem_Icc] at hmF
      obtain ⟨⟨hm1, _⟩, hmA, hm0, hmle⟩ := hmF
      have hmZ : (m : ℝ) ≤ Z := hmle.trans (hGi i hi')
      obtain ⟨n, hmn, hnle, hnA⟩ := H m (by omega) hmZ hmA
      have hnle' : (n : ℝ) ≤ h0 * G ^ (i + 1) := by
        calc (n : ℝ) ≤ m * G := hnle
          _ ≤ (h0 * G ^ i) * G := mul_le_mul_of_nonneg_right hmle (by linarith)
          _ = h0 * G ^ (i + 1) := by ring
      have hnX : (n : ℝ) ≤ X := hnle'.trans ((hGi (i + 1) hi).trans hZX)
      have hnF : n ∈ F (i + 1) := by
        simp only [F, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by exact_mod_cast hnX⟩, hnA, by omega, hnle'⟩
      have hnnot : n ∉ F i := by
        intro hn
        have := (F i).le_max' n hn
        rw [← hm] at this; omega
      have hsub : insert n (F i) ⊆ F (i + 1) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hnF
        · simp only [F, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_⟩
          calc (x : ℝ) ≤ h0 * G ^ i := hx.2.2.2
            _ ≤ h0 * G ^ (i + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (by omega)) (by positivity)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnnot] at this
      omega
  have hk1 := claim k (le_refl k)
  have hsub : F k ⊆ (Icc 1 X).filter (· ∉ A) := by
    intro x hx
    simp only [F, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((Icc 1 X).filter (· ∉ A)).card = k := rfl
  omega

/-! ## Covering the test primes by blocks -/

lemma mem_testPrimes {f h q : ℕ} (hq : q ∈ testPrimes f h) :
    q.Prime ∧ 2 ^ (f + 1) + h < q ∧ q < 2 ^ (f + 1) + 2 * h := by
  simp only [testPrimes, Finset.mem_filter, Finset.mem_Ioo] at hq
  exact ⟨hq.2, hq.1.1, hq.1.2⟩

lemma le_sum_of_mem_filter (A : Set ℕ) {u v x : ℕ} (hx : x ∈ Icc u v) (hxA : x ∈ A) :
    x ≤ ∑ y ∈ (Icc u v).filter (· ∈ A), y := by
  have hm : x ∈ (Icc u v).filter (· ∈ A) := Finset.mem_filter.mpr ⟨hx, hxA⟩
  exact Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hm

lemma cover (A : Set ℕ) (h0A : (0 : ℕ) ∉ A) (N0 X f h : ℕ)
    (hrep : ∀ n ∈ A, N0 ≤ n → Represented A n) (hh : h ∉ A) (hhd : h ≤ 2 ^ (f + 1))
    (hQ : ∀ q ∈ testPrimes f h, N0 ≤ 2 ^ f * q ∧ 2 ^ f * q ≤ X) :
    (testPrimes f h).card ≤ holeCount A X +
      ∑ p ∈ holeSet A X ×ˢ holeSet A X, (blockSet A f h p.1 p.2).card := by
  set Q := testPrimes f h with hQdef
  have hsub : Q ⊆ Q.filter (fun q => 2 ^ f * q ∉ A) ∪
      (holeSet A X ×ˢ holeSet A X).biUnion (fun p => blockSet A f h p.1 p.2) := by
    intro q hq
    by_cases hNA : 2 ^ f * q ∈ A
    · apply Finset.mem_union_right
      obtain ⟨hqp, hq1, hq2⟩ := mem_testPrimes hq
      obtain ⟨u, v, huv, huA, hvA, hsum⟩ := hrep _ hNA (hQ q hq).1
      have hu1 : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · rw [h0] at huA; exact absurd huA h0A
        · exact h0
      have hvN : v ≤ 2 ^ f * q := by
        rw [hsum]; exact le_sum_of_mem_filter A (Finset.mem_Icc.mpr ⟨huv.le, le_refl _⟩) hvA
      set F := (Icc u v).filter (· ∉ A) with hF
      have hFne : F.Nonempty := by
        by_contra hFe
        rw [Finset.not_nonempty_iff_eq_empty] at hFe
        have hsp := sum_split A u v
        rw [← hF, hFe, Finset.sum_empty, add_zero, ← hsum] at hsp
        have hg := gauss_nat u v huv.le
        rw [← hsp] at hg
        have h2 : 2 ^ f * q * 2 = 2 ^ (f + 1) * q := by ring
        rw [h2] at hg
        obtain ⟨hl, hs⟩ := factor_unique (f + 1) (v + 1 - u) (u + v) q hqp (by omega)
          (by omega) (by omega) (by omega) hg.symm
        have hhF : h ∈ F := by
          rw [hF, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, hh⟩ <;> omega
        rw [hFe] at hhF; simp at hhF
      set h₁ := F.min' hFne with hh₁
      set h₂ := F.max' hFne with hh₂
      have h₁F : h₁ ∈ F := F.min'_mem hFne
      have h₂F : h₂ ∈ F := F.max'_mem hFne
      have h₁F' := h₁F
      have h₂F' := h₂F
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at h₁F' h₂F'
      apply Finset.mem_biUnion.mpr
      refine ⟨(h₁, h₂), ?_, ?_⟩
      · simp only [Finset.mem_product, holeSet, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨⟨by omega, ?_⟩, h₁F'.2⟩, ⟨⟨by omega, ?_⟩, h₂F'.2⟩⟩
        · have := (hQ q hq).2; omega
        · have := (hQ q hq).2; omega
      · simp only [blockSet, Finset.mem_filter]
        refine ⟨hq, u, v, huv, huA, hvA, hsum, h₁F'.1.1, F.min'_le_max' hFne, h₂F'.1.2,
          h₁F'.2, h₂F'.2, ?_⟩
        intro x hx hxA
        have hxF : x ∈ F := by rw [hF, Finset.mem_filter]; exact ⟨hx, hxA⟩
        exact ⟨F.min'_le x hxF, F.le_max' x hxF⟩
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨hq, hNA⟩
  have hbad : (Q.filter (fun q => 2 ^ f * q ∉ A)).card ≤ holeCount A X := by
    rw [← card_holeSet]
    apply Finset.card_le_card_of_injOn (fun q => 2 ^ f * q)
    · intro q hq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hq
      simp only [holeSet, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      obtain ⟨hqp, _, _⟩ := mem_testPrimes hq.1
      refine ⟨⟨?_, (hQ q hq.1).2⟩, hq.2⟩
      have := hqp.pos
      have := Nat.one_le_two_pow (n := f)
      nlinarith
    · intro a _ b _ hab
      simp only at hab
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hab
  calc Q.card ≤ (Q.filter (fun q => 2 ^ f * q ∉ A) ∪
        (holeSet A X ×ˢ holeSet A X).biUnion (fun p => blockSet A f h p.1 p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Q.filter (fun q => 2 ^ f * q ∉ A)).card +
        ((holeSet A X ×ˢ holeSet A X).biUnion (fun p => blockSet A f h p.1 p.2)).card :=
        Finset.card_union_le _ _
    _ ≤ holeCount A X + ∑ p ∈ holeSet A X ×ˢ holeSet A X, (blockSet A f h p.1 p.2).card :=
        Nat.add_le_add hbad Finset.card_biUnion_le

/-! ## Blocks of small holes -/

lemma holes_eq (A : Set ℕ) {u v h₁ h₂ : ℕ} (hu : u ≤ h₁) (hv : h₂ ≤ v)
    (hx : ∀ x ∈ Icc u v, x ∉ A → h₁ ≤ x ∧ x ≤ h₂) :
    (Icc u v).filter (· ∉ A) = (Icc h₁ h₂).filter (· ∉ A) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hxuv, hxA⟩
    exact ⟨hx x (Finset.mem_Icc.mpr hxuv) hxA, hxA⟩
  · rintro ⟨⟨h1, h2⟩, hxA⟩
    exact ⟨⟨by omega, by omega⟩, hxA⟩

lemma small_block (A : Set ℕ) (f h h₁ h₂ Dmax z : ℕ) (hh₂ : h₂ ≤ h)
    (hD : ∑ x ∈ (Icc h₁ h₂).filter (· ∉ A), x ≤ Dmax) (hD8 : 8 * Dmax ≤ h ^ 2)
    (hDd : 2 * Dmax < 2 ^ (f + 1))
    (hz : 1 ≤ z) (hzT : z ^ 4 ≤ 5 * h ^ 2 / 2 ^ (f + 1)) (h12 : 21 * h ^ 2 < z ^ 12)
    (h11 : 21 * h ^ 2 < (z + 1) ^ 11) :
    ((blockSet A f h h₁ h₂).card : ℝ) ≤
      2 * ((Real.log ((21 * h ^ 2 : ℕ) : ℝ) / Real.log 2 + 1) * 2 ^ 11 *
        (3 * ((5 * h ^ 2 / 2 ^ (f + 1) : ℕ) : ℝ)) * (1 + Real.log ((z ^ 4 : ℕ) : ℝ)) ^ 16) := by
  set d := 2 ^ (f + 1) with hd
  set D := ∑ x ∈ (Icc h₁ h₂).filter (· ∉ A), x with hDdef
  set T := 5 * h ^ 2 / d with hT
  set S := blockSet A f h h₁ h₂ with hS
  have hRHS : 0 ≤ 2 * ((Real.log ((21 * h ^ 2 : ℕ) : ℝ) / Real.log 2 + 1) * 2 ^ 11 *
        (3 * ((T : ℕ) : ℝ)) * (1 + Real.log ((z ^ 4 : ℕ) : ℝ)) ^ 16) := by
    have h1 : 0 ≤ Real.log ((21 * h ^ 2 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos one_lt_two).le
    have h2 : 0 ≤ 1 + Real.log ((z ^ 4 : ℕ) : ℝ) := by
      have := Real.log_natCast_nonneg (z ^ 4)
      linarith
    positivity
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe]; simpa using hRHS
  -- D ≥ 1 from any member
  have hD1 : 1 ≤ D := by
    obtain ⟨q0, hq0⟩ := hSne
    simp only [hS, blockSet, Finset.mem_filter] at hq0
    obtain ⟨_, u, v, huv, huA, hvA, _, hu1, h12', h2v, h1A, _, _⟩ := hq0
    have hu1' : 1 ≤ h₁ := by
      rcases Nat.eq_zero_or_pos h₁ with h0 | h0
      · exfalso
        have : u = 0 := by omega
        rw [this] at huA; rw [h0] at h1A; exact h1A huA
      · exact h0
    have hm : h₁ ∈ (Icc h₁ h₂).filter (· ∉ A) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨le_refl _, h12'⟩, h1A⟩
    have := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hm
    exact le_trans hu1' this
  have hd4 : (2 : ℤ) ^ (f + 3) = 4 * d := by rw [hd]; push_cast; ring
  -- the shifted value is never zero
  have hMne : ∀ t : ℤ, (2 : ℤ) ^ (f + 3) * t + -(8 * (D : ℤ)) ≠ 0 := by
    intro t ht
    rw [hd4] at ht
    have hDd' : 2 * (D : ℤ) < d := by
      have : 2 * D < d := by omega
      exact_mod_cast this
    have hD1' : (1 : ℤ) ≤ D := by exact_mod_cast hD1
    have hdpos : (0 : ℤ) < d := by rw [hd]; positivity
    rcases lt_trichotomy t 0 with htn | ht0 | htp
    · have : (d : ℤ) * t ≤ -d := by nlinarith
      linarith
    · rw [ht0] at ht; linarith
    · have : (d : ℤ) ≤ d * t := by nlinarith
      linarith
  -- every member has a small shift t with a difference-of-squares equation
  have hkey : ∀ q ∈ S, ∃ t ∈ Icc (-(T : ℤ)) T, ∃ s : ℤ,
      s ^ 2 - ((q : ℤ) - d + t) ^ 2 = 2 ^ (f + 3) * t + -(8 * (D : ℤ)) := by
    intro q hq
    have hq' := hq
    simp only [hS, blockSet, Finset.mem_filter] at hq'
    obtain ⟨hqT, u, v, huv, huA, hvA, hsum, hu1, h12', h2v, h1A, h2A, hx⟩ := hq'
    obtain ⟨_, hq1, hq2⟩ := mem_testPrimes hqT
    have hhe := holes_eq A hu1 h2v hx
    have hsp := sum_split A u v
    rw [← hsum, hhe, ← hDdef] at hsp
    have hg := gauss_int u v huv.le
    rw [← hsp] at hg
    push_cast at hg
    set t : ℤ := 2 * v + 1 - (d + q) with ht
    have hdz : (d : ℤ) = 2 ^ (f + 1) := by rw [hd]; push_cast; rfl
    have h8 : (2 : ℤ) ^ f * q * 8 = 4 * d * q := by rw [hdz]; ring
    have hid : t * (2 * v + 1 + d + q) = (2 * (u : ℤ) - 1) ^ 2 + 8 * D - ((q : ℤ) - d) ^ 2 := by
      rw [ht]
      linear_combination (-1 : ℤ) * hg + h8
    have huh : (u : ℤ) ≤ h := by exact_mod_cast (by omega : u ≤ h)
    have hu0 : (0 : ℤ) ≤ u := by positivity
    have hqd1 : (h : ℤ) < q - d := by
      have : (d : ℤ) + h < q := by exact_mod_cast hq1
      linarith
    have hqd2 : (q : ℤ) - d < 2 * h := by
      have : (q : ℤ) < d + 2 * h := by exact_mod_cast hq2
      linarith
    have hD8' : 8 * (D : ℤ) ≤ h ^ 2 := by
      have : 8 * D ≤ h ^ 2 := by omega
      exact_mod_cast this
    have hD0 : (0 : ℤ) ≤ D := by positivity
    have hh1 : (1 : ℤ) ≤ h := by linarith
    have hs1 : (2 * (u : ℤ) - 1) ^ 2 ≤ 4 * h ^ 2 := by
      calc (2 * (u : ℤ) - 1) ^ 2 ≤ (2 * h) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        _ = 4 * h ^ 2 := by ring
    have hs2 : ((q : ℤ) - d) ^ 2 ≤ 4 * h ^ 2 := by
      calc ((q : ℤ) - d) ^ 2 ≤ (2 * h) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        _ = 4 * h ^ 2 := by ring
    have hs3 : (0 : ℤ) ≤ (2 * (u : ℤ) - 1) ^ 2 := sq_nonneg _
    have hs4 : (0 : ℤ) ≤ ((q : ℤ) - d) ^ 2 := sq_nonneg _
    have hR1 : (2 * (u : ℤ) - 1) ^ 2 + 8 * D - ((q : ℤ) - d) ^ 2 ≤ 5 * h ^ 2 := by
      linarith
    have hR2 : -(5 * (h : ℤ) ^ 2) ≤ (2 * (u : ℤ) - 1) ^ 2 + 8 * D - ((q : ℤ) - d) ^ 2 := by
      linarith
    have hW : (d : ℤ) ≤ 2 * v + 1 + d + q := by
      have : (0 : ℤ) ≤ v := by positivity
      have : (0 : ℤ) ≤ q := by positivity
      linarith
    have hdpos : (0 : ℤ) < d := by rw [hd]; positivity
    have hta : |t| * d ≤ 5 * h ^ 2 := by
      have h1 : |t| * (2 * v + 1 + d + q) ≤ 5 * h ^ 2 := by
        have : |t * (2 * v + 1 + d + q)| ≤ 5 * h ^ 2 := by
          rw [hid, abs_le]; constructor <;> linarith
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℤ) < 2 * v + 1 + d + q)] at this
        exact this
      calc |t| * d ≤ |t| * (2 * v + 1 + d + q) :=
            mul_le_mul_of_nonneg_left hW (abs_nonneg t)
        _ ≤ 5 * h ^ 2 := h1
    have htT : t.natAbs ≤ T := by
      rw [hT, Nat.le_div_iff_mul_le (by rw [hd]; positivity)]
      have : ((t.natAbs * d : ℕ) : ℤ) ≤ ((5 * h ^ 2 : ℕ) : ℤ) := by
        push_cast; exact hta
      exact_mod_cast this
    refine ⟨t, ?_, 2 * u - 1, ?_⟩
    · rw [Finset.mem_Icc]
      have : (t.natAbs : ℤ) ≤ T := by exact_mod_cast htT
      rw [Int.natCast_natAbs] at this
      constructor <;> [linarith [neg_abs_le t]; linarith [le_abs_self t]]
    · rw [hd4, ht]
      linear_combination hg - h8
  -- cover by shifts
  set Sh : ℤ → Finset ℕ := fun t => S.filter (fun q => ∃ s : ℤ,
      s ^ 2 - ((q : ℤ) - d + t) ^ 2 = 2 ^ (f + 3) * t + -(8 * (D : ℤ))) with hSh
  have hcov : S ⊆ (Icc (-(T : ℤ)) T).biUnion Sh := by
    intro q hq
    obtain ⟨t, ht, s, hs⟩ := hkey q hq
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hq, s, hs⟩⟩
  have hSh_le : ∀ t : ℤ, (Sh t).card ≤ 2 * tau ((2 : ℤ) ^ (f + 3) * t + -(8 * (D : ℤ))).natAbs := by
    intro t
    have hinj : Function.Injective (fun q : ℕ => (q : ℤ) - d + t) := by
      intro a b hab; simp only at hab; omega
    rw [← Finset.card_image_of_injective _ hinj]
    apply card_sq_diff_le _ (hMne t)
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hq).2
  have hmax : ∀ t ∈ Icc (-(T : ℤ)) T, ((2 : ℤ) ^ (f + 3) * t + -(8 * (D : ℤ))).natAbs ≤ 21 * h ^ 2 := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
    have hTd : T * d ≤ 5 * h ^ 2 := Nat.div_mul_le_self _ _
    have hTd' : (T : ℤ) * d ≤ 5 * h ^ 2 := by exact_mod_cast hTd
    have hD8' : 8 * (D : ℤ) ≤ h ^ 2 := by
      have : 8 * D ≤ h ^ 2 := by omega
      exact_mod_cast this
    have hD0 : (0 : ℤ) ≤ D := by positivity
    have hdpos : (0 : ℤ) < d := by rw [hd]; positivity
    have hdt1 : (d : ℤ) * t ≤ d * T := mul_le_mul_of_nonneg_left ht2 hdpos.le
    have hdt2 : -((d : ℤ) * T) ≤ d * t := by
      have := mul_le_mul_of_nonneg_left ht1 hdpos.le; linarith
    have : |(2 : ℤ) ^ (f + 3) * t + -(8 * (D : ℤ))| ≤ 21 * h ^ 2 := by
      rw [hd4, abs_le]
      constructor <;> linarith
    have h2 : (((2 : ℤ) ^ (f + 3) * t + -(8 * (D : ℤ))).natAbs : ℤ) ≤ ((21 * h ^ 2 : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact this
    exact_mod_cast h2
  have hds := divsum_ap T (f + 3) (-(8 * (D : ℤ))) (21 * h ^ 2) z hz hzT h12 h11
    (fun t _ => hMne t) hmax
  calc (S.card : ℝ) ≤ (((Icc (-(T : ℤ)) T).biUnion Sh).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcov
    _ ≤ ∑ t ∈ Icc (-(T : ℤ)) T, ((Sh t).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Icc (-(T : ℤ)) T,
          2 * (tau ((2 : ℤ) ^ (f + 3) * t + -(8 * (D : ℤ))).natAbs : ℝ) := by
        apply Finset.sum_le_sum; intro t _; exact_mod_cast hSh_le t
    _ = 2 * ∑ t ∈ Icc (-(T : ℤ)) T,
          (tau ((2 : ℤ) ^ (f + 3) * t + -(8 * (D : ℤ))).natAbs : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hds

/-! ## Blocks reaching a distant hole -/

lemma large_block (A : Set ℕ) (f h h₁ h₂ K : ℕ) (G : ℝ) (hh : 1 ≤ h) (hG : 1 ≤ G)
    (hw : (h : ℝ) * G < h₂) (hD : ∑ x ∈ (Icc h₁ h₂).filter (· ∉ A), x ≤ K * h₂) :
    ((blockSet A f h h₁ h₂).card : ℝ) ≤
      ((((2 : ℝ) ^ (f + 1) * h + 2 * ((2 : ℝ) ^ (f + 1) * (2 ^ (f + 1) + 2 * h) / (h * G) + 2 * K) ^ 2)
          / (2 * (h * G))) + 1) +
      (2 * ((2 : ℝ) ^ (f + 1) * (2 ^ (f + 1) + 2 * h) / (h * G) + 2 * K) / 2 ^ (f + 1)) *
        ((f + 2) * (((2 : ℝ) ^ (f + 1) * h + 2 * ((2 : ℝ) ^ (f + 1) * (2 ^ (f + 1) + 2 * h) / (h * G)
          + 2 * K) ^ 2) / (2 * (h * G))) + 2 ^ (f + 2)) := by
  set d := 2 ^ (f + 1) with hd
  set D := ∑ x ∈ (Icc h₁ h₂).filter (· ∉ A), x with hDdef
  set S := blockSet A f h h₁ h₂ with hS
  set dR : ℝ := (2 : ℝ) ^ (f + 1) with hdR
  have hdRd : dR = (d : ℝ) := by rw [hdR, hd]; push_cast; rfl
  set Λ : ℝ := dR * (dR + 2 * h) / (h * G) + 2 * K with hΛ
  set Δ : ℝ := (dR * h + 2 * Λ ^ 2) / (2 * (h * G)) with hΔ
  set w : ℝ := (h₂ : ℝ) with hwdef
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhG : 0 < (h : ℝ) * G := by nlinarith
  have hwpos : 0 < w := lt_trans hhG hw
  have hdpos : 0 < dR := by rw [hdR]; positivity
  set lam0 : ℝ := (dR * (dR + h) + 2 * D - Λ ^ 2) / (2 * w) with hlam0
  set lam1 : ℝ := (dR * (dR + 2 * h) + 2 * D + Λ ^ 2) / (2 * w) with hlam1
  have hlam : lam1 - lam0 = (dR * h + 2 * Λ ^ 2) / (2 * w) := by
    rw [hlam0, hlam1]; field_simp; ring
  have hlamle : lam1 - lam0 ≤ Δ := by
    rw [hlam, hΔ]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have hlam01 : lam0 ≤ lam1 := by
    have : 0 ≤ lam1 - lam0 := by rw [hlam]; positivity
    linarith
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  -- per-member facts
  have hkey : ∀ q ∈ S, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ Λ ∧ lam0 ≤ ℓ ∧ (ℓ : ℝ) ≤ lam1 ∧
      ℓ ∣ d * q + 2 * D ∧ (2 * w * ℓ - 2 * D - (ℓ : ℝ) ^ 2) / dR ≤ q ∧
      (q : ℝ) ≤ (2 * w * ℓ - 2 * D + (ℓ : ℝ) ^ 2) / dR := by
    intro q hq
    have hq' := hq
    simp only [hS, blockSet, Finset.mem_filter] at hq'
    obtain ⟨hqT, u, v, huv, huA, hvA, hsum, hu1, h12', h2v, h1A, h2A, hx⟩ := hq'
    obtain ⟨_, hq1, hq2⟩ := mem_testPrimes hqT
    have hhe := holes_eq A hu1 h2v hx
    have hsp := sum_split A u v
    rw [← hsum, hhe, ← hDdef] at hsp
    have hg := gauss_nat u v huv.le
    rw [← hsp] at hg
    set ℓ := v + 1 - u with hℓ
    have hprod : ℓ * (u + v) = d * q + 2 * D := by
      rw [← hg, hd]; ring
    have hℓ2 : 2 ≤ ℓ := by omega
    have huw : u ≤ h₂ := by omega
    have hℓR : (ℓ : ℝ) = v + 1 - u := by rw [hℓ, Nat.cast_sub (by omega)]; push_cast; ring
    have hprodR : (ℓ : ℝ) * ((u : ℝ) + v) = dR * q + 2 * D := by
      rw [hdRd]; exact_mod_cast hprod
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    have huwR : (u : ℝ) ≤ w := by rw [hwdef]; exact_mod_cast huw
    have hwvR : w ≤ (v : ℝ) := by rw [hwdef]; exact_mod_cast h2v
    have hu0 : (0 : ℝ) ≤ u := by positivity
    have hDK : (D : ℝ) ≤ K * w := by rw [hwdef]; exact_mod_cast hD
    have hq1R : dR + h + 1 ≤ (q : ℝ) := by
      rw [hdRd]; exact_mod_cast (by omega : d + h + 1 ≤ q)
    have hq2R : (q : ℝ) ≤ dR + 2 * h := by
      rw [hdRd]; exact_mod_cast hq2.le
    -- (a) ℓ ≤ Λ
    have hℓΛ : (ℓ : ℝ) ≤ Λ := by
      have h1 : (ℓ : ℝ) * w ≤ dR * (dR + 2 * h) + 2 * K * w := by
        calc (ℓ : ℝ) * w ≤ ℓ * ((u : ℝ) + v) := by
              apply mul_le_mul_of_nonneg_left _ hℓpos.le; linarith
          _ = dR * q + 2 * D := hprodR
          _ ≤ dR * (dR + 2 * h) + 2 * (K * w) := by
              have := mul_le_mul_of_nonneg_left hq2R hdpos.le
              linarith
          _ = dR * (dR + 2 * h) + 2 * K * w := by ring
      have h2 : (ℓ : ℝ) ≤ dR * (dR + 2 * h) / w + 2 * K := by
        have e : dR * (dR + 2 * h) / w + 2 * K = (dR * (dR + 2 * h) + 2 * K * w) / w := by
          field_simp
        rw [e, le_div_iff₀ hwpos]; exact h1
      have h3 : dR * (dR + 2 * h) / w ≤ dR * (dR + 2 * h) / (h * G) :=
        div_le_div_of_nonneg_left (by positivity) hhG hw.le
      rw [hΛ]; linarith
    -- (b) the sum is close to 2 w ℓ
    have hs1 : (1 : ℝ) - ℓ ≤ (u : ℝ) + v - 2 * w := by rw [hℓR]; linarith
    have hs2 : (u : ℝ) + v - 2 * w ≤ ℓ - 1 := by rw [hℓR]; linarith
    have hb1 : 2 * w * ℓ - (ℓ : ℝ) ^ 2 ≤ dR * q + 2 * D := by
      have : (ℓ : ℝ) * (1 - ℓ) ≤ ℓ * ((u : ℝ) + v - 2 * w) :=
        mul_le_mul_of_nonneg_left hs1 hℓpos.le
      nlinarith
    have hb2 : dR * q + 2 * D ≤ 2 * w * ℓ + (ℓ : ℝ) ^ 2 := by
      have : (ℓ : ℝ) * ((u : ℝ) + v - 2 * w) ≤ ℓ * (ℓ - 1) :=
        mul_le_mul_of_nonneg_left hs2 hℓpos.le
      nlinarith
    have hℓsq : (ℓ : ℝ) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hℓpos.le hℓΛ 2
    refine ⟨ℓ, by omega, hℓΛ, ?_, ?_, ⟨u + v, hprod.symm⟩, ?_, ?_⟩
    · rw [hlam0, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hq1R hdpos.le
      linarith
    · rw [hlam1, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hq2R hdpos.le
      linarith
    · rw [div_le_iff₀ hdpos]; linarith
    · rw [le_div_iff₀ hdpos]; linarith
  -- counting
  set Lset := (Icc 1 ⌊Λ⌋₊).filter (fun ℓ : ℕ => lam0 ≤ ℓ ∧ (ℓ : ℝ) ≤ lam1) with hLset
  set Sl : ℕ → Finset ℕ := fun ℓ =>
    (S.filter (fun q : ℕ => (2 * w * ℓ - 2 * D - (ℓ : ℝ) ^ 2) / dR ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (2 * w * ℓ - 2 * D + (ℓ : ℝ) ^ 2) / dR)).filter (fun q => ℓ ∣ d * q + 2 * D)
    with hSl
  have hcov : S ⊆ Lset.biUnion Sl := by
    intro q hq
    obtain ⟨ℓ, hℓ1, hℓΛ, h0, h1, hdvd, hi1, hi2⟩ := hkey q hq
    apply Finset.mem_biUnion.mpr
    refine ⟨ℓ, ?_, ?_⟩
    · rw [hLset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hℓ1, Nat.le_floor hℓΛ⟩, h0, h1⟩
    · simp only [hSl, Finset.mem_filter]
      exact ⟨⟨hq, hi1, hi2⟩, hdvd⟩
  have hSl_le : ∀ ℓ ∈ Lset, ((Sl ℓ).card : ℝ) ≤ 2 * Λ * (Nat.gcd ℓ d : ℝ) / dR + 1 := by
    intro ℓ hℓ
    rw [hLset, Finset.mem_filter, Finset.mem_Icc] at hℓ
    obtain ⟨⟨hℓ1, hℓf⟩, _, _⟩ := hℓ
    have hℓΛ : (ℓ : ℝ) ≤ Λ := (Nat.le_floor_iff hΛ0).mp hℓf
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
    have hap := ap_card_le_nat
      (S.filter (fun q => (2 * w * ℓ - 2 * D - (ℓ : ℝ) ^ 2) / dR ≤ q ∧
        (q : ℝ) ≤ (2 * w * ℓ - 2 * D + (ℓ : ℝ) ^ 2) / dR))
      ((2 * w * ℓ - 2 * D - (ℓ : ℝ) ^ 2) / dR) ((2 * w * ℓ - 2 * D + (ℓ : ℝ) ^ 2) / dR)
      (by apply div_le_div_of_nonneg_right _ hdpos.le; nlinarith)
      (by intro x hx; exact (Finset.mem_filter.mp hx).2) ℓ hℓ1 d (2 * D)
    have hg0 : (0 : ℝ) ≤ Nat.gcd ℓ d := by positivity
    calc ((Sl ℓ).card : ℝ)
        ≤ ((2 * w * ℓ - 2 * D + (ℓ : ℝ) ^ 2) / dR - (2 * w * ℓ - 2 * D - (ℓ : ℝ) ^ 2) / dR) *
            (Nat.gcd ℓ d : ℝ) / ℓ + 1 := hap
      _ = 2 * ℓ * (Nat.gcd ℓ d : ℝ) / dR + 1 := by field_simp; ring
      _ ≤ 2 * Λ * (Nat.gcd ℓ d : ℝ) / dR + 1 := by
          have : 2 * (ℓ : ℝ) * (Nat.gcd ℓ d) ≤ 2 * Λ * (Nat.gcd ℓ d) := by
            have := mul_le_mul_of_nonneg_right hℓΛ hg0; linarith
          have := div_le_div_of_nonneg_right this hdpos.le
          linarith
  have hLcard : (Lset.card : ℝ) ≤ (lam1 - lam0) + 1 := by
    have hap := ap_card_le_nat Lset lam0 lam1 hlam01 (by
      intro x hx; rw [hLset, Finset.mem_filter] at hx; exact hx.2) 1 one_pos 0 0
    rw [Finset.filter_true_of_mem (fun x _ => one_dvd _)] at hap
    simpa using hap
  have hgsum := sum_gcd_pow_two_le Lset lam0 lam1 hlam01 (by
      intro x hx; rw [hLset, Finset.mem_filter] at hx; exact hx.2) (f + 1)
  calc (S.card : ℝ) ≤ ((Lset.biUnion Sl).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
    _ ≤ ∑ ℓ ∈ Lset, ((Sl ℓ).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ ℓ ∈ Lset, (2 * Λ * (Nat.gcd ℓ d : ℝ) / dR + 1) := Finset.sum_le_sum hSl_le
    _ = (2 * Λ / dR) * ∑ ℓ ∈ Lset, (Nat.gcd ℓ (2 ^ (f + 1)) : ℝ) + Lset.card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        apply Finset.sum_congr rfl; intro ℓ _; rw [hd]; ring
    _ ≤ (2 * Λ / dR) * (((f + 1 : ℕ) + 1 : ℝ) * (lam1 - lam0) + 2 ^ (f + 1 + 1)) +
          ((lam1 - lam0) + 1) := by
        apply add_le_add _ hLcard
        apply mul_le_mul_of_nonneg_left hgsum (by positivity)
    _ ≤ (Δ + 1) + (2 * Λ / dR) * ((f + 2) * Δ + 2 ^ (f + 2)) := by
        have h1 : ((f + 1 : ℕ) + 1 : ℝ) * (lam1 - lam0) ≤ (f + 2) * Δ := by
          have e : ((f + 1 : ℕ) + 1 : ℝ) = (f : ℝ) + 2 := by push_cast; ring
          rw [e]
          exact mul_le_mul_of_nonneg_left hlamle (by positivity)
        have h2 : 0 ≤ 2 * Λ / dR := by positivity
        have h3 := mul_le_mul_of_nonneg_left h1 h2
        have e2 : (2 : ℝ) ^ (f + 1 + 1) = 2 ^ (f + 2) := by ring_nf
        rw [e2]
        calc 2 * Λ / dR * (((f + 1 : ℕ) + 1 : ℝ) * (lam1 - lam0) + 2 ^ (f + 2)) +
              (lam1 - lam0 + 1)
            = 2 * Λ / dR * (((f + 1 : ℕ) + 1 : ℝ) * (lam1 - lam0)) + 2 * Λ / dR * 2 ^ (f + 2) +
              (lam1 - lam0 + 1) := by ring
          _ ≤ 2 * Λ / dR * ((f + 2) * Δ) + 2 * Λ / dR * 2 ^ (f + 2) + (Δ + 1) := by linarith
          _ = (Δ + 1) + (2 * Λ / dR) * ((f + 2) * Δ + 2 ^ (f + 2)) := by ring

end Erdos423Hofstadter
