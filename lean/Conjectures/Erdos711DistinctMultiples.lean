import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Distinct multiples in every interval (Erdős #711 / #709 comparison)

Formalization of `results/erdos-711-distinct-multiples/transfer.md`.

* `P n`, `H n`, `f n` are the least guaranteeing lengths / multiplier, defined with `sInf` over
  `Guarantees`, which quantifies over **every** block of consecutive integers.
* `main_bounds`: with `L n = ⌈P(12n)/(4n)⌉`, there are `C` and `N` with
  `H n ≤ C n L² log n` and `f n ≤ C L³ log n` for all `n ≥ N`.
* `equivalence`: `P(n) = n^{1+o(1)}`, `H(n) = n^{1+o(1)}` and `f(n) = n^{o(1)}` are equivalent.

The averaging over a random rotation and a random scale is replaced by explicit pigeonhole
arguments over integer rotations `k / Q` (`Q` prime) and integer scales `ρ / 380`.  The prime
count used is `≫ n / log n` primes in `[5n, 11n]`, proved here from Mathlib's elementary
Chebyshev bounds (`Chebyshev.theta_ge`, `Chebyshev.theta_le_log4_mul_x`).  No hypotheses are
assumed.

See `results/erdos-711-distinct-multiples/FORMALIZATION.md`.
-/

namespace Erdos711DistinctMultiples

open Finset

/-- The block of `h` consecutive integers `X, X+1, …, X+h-1` contains distinct multiples of
the elements of `A`: there is a choice `g a` in the block with `a ∣ g a`, injective on `A`. -/
def HasDistinctMultiples (A : Finset ℕ) (X : ℤ) (h : ℕ) : Prop :=
  ∃ g : ℕ → ℤ, Set.InjOn g A ∧ ∀ a ∈ A, X ≤ g a ∧ g a < X + h ∧ (a : ℤ) ∣ g a

/-- Every block of `h` consecutive integers contains distinct multiples of the elements of `A`. -/
def Guarantees (A : Finset ℕ) (h : ℕ) : Prop :=
  ∀ X : ℤ, HasDistinctMultiples A X h

/-- The primes up to `n`. -/
def primesUpTo (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime

/-- `P n`: the least length guaranteeing distinct multiples of the primes up to `n` in every
block. -/
noncomputable def P (n : ℕ) : ℕ := sInf {h | Guarantees (primesUpTo n) h}

/-- `H n`: the least length guaranteeing distinct multiples of `1, …, n` in every block. -/
noncomputable def H (n : ℕ) : ℕ := sInf {h | Guarantees (Finset.Icc 1 n) h}

/-- `f n`: the least integer multiplier `c` such that every set `A` of `n` distinct integers
at least two, with maximum `M`, has distinct multiples in every block of length `c * M`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {c | ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → Guarantees A (c * A.sup id)}

/-- `L n = ⌈P(12n)/(4n)⌉`. -/
noncomputable def L (n : ℕ) : ℕ := ⌈(P (12 * n) : ℝ) / (4 * n)⌉₊

/-- The union of the progressions `{a d + j d : 0 ≤ j < L}` over `d ∈ D`. -/
def rows (D : Finset ℕ) (a : ℕ → ℤ) (L : ℕ) : Finset ℤ :=
  D.biUnion (fun d => (range L).image (fun j : ℕ => a d + (j : ℤ) * d))

/-! ## Basic properties of `Guarantees` -/

theorem Guarantees.mono_length {A : Finset ℕ} {h h' : ℕ} (hG : Guarantees A h) (hh : h ≤ h') :
    Guarantees A h' := by
  intro X
  obtain ⟨g, hinj, hg⟩ := hG X
  refine ⟨g, hinj, fun a ha => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hg a ha
  exact ⟨h1, by have : (h : ℤ) ≤ h' := by exact_mod_cast hh
                linarith, h3⟩

theorem Guarantees.mono_set {A B : Finset ℕ} {h : ℕ} (hG : Guarantees A h) (hBA : B ⊆ A) :
    Guarantees B h := by
  intro X
  obtain ⟨g, hinj, hg⟩ := hG X
  exact ⟨g, hinj.mono (by exact_mod_cast hBA), fun a ha => hg a (hBA ha)⟩

/-- A guaranteed length is at least every positive element of the set. -/
theorem Guarantees.le_length {A : Finset ℕ} {h : ℕ} (hG : Guarantees A h) {a : ℕ} (ha : a ∈ A) : a ≤ h := by
  obtain ⟨g, -, hg⟩ := hG 1
  obtain ⟨h1, h2, h3⟩ := hg a ha
  have := Int.le_of_dvd (by linarith) h3
  have : (a : ℤ) ≤ h := by linarith
  exact_mod_cast this

/-! ## From lower bounds for unions of progressions to matchings (Hall) -/

theorem mem_rows {D : Finset ℕ} {a : ℕ → ℤ} {L : ℕ} {y : ℤ} :
    y ∈ rows D a L ↔ ∃ d ∈ D, ∃ j < L, a d + (j : ℤ) * d = y := by
  simp [rows]

theorem guarantees_of_rows (A : Finset ℕ) (L M K : ℕ) (hA : ∀ d ∈ A, 0 < d ∧ d ≤ M)
    (hrows : ∀ D ⊆ A, ∀ a : ℕ → ℤ, (∀ d ∈ D, 0 ≤ a d ∧ a d < d) →
      D.card ≤ K * (rows D a L).card) :
    Guarantees A (K * L * M) := by
  intro X
  classical
  let t : A → Finset ℤ := fun d =>
    (Finset.Ico X (X + ((K * L * M : ℕ) : ℤ))).filter (fun y => ((d : ℕ) : ℤ) ∣ y)
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let D : Finset ℕ := s.map (Function.Embedding.subtype _)
    have hDA : D ⊆ A := by
      intro d hd
      simp only [D, Finset.mem_map, Function.Embedding.coe_subtype] at hd
      obtain ⟨x, -, rfl⟩ := hd
      exact x.2
    have hDcard : D.card = s.card := by simp [D]
    rw [← hDcard]
    -- the `i`-th sub-block
    let Xi : ℕ → ℤ := fun i => X + (i : ℤ) * (L * M)
    let ai : ℕ → ℕ → ℤ := fun i d => (-(Xi i)) % (d : ℤ)
    have hai : ∀ i, ∀ d ∈ D, 0 ≤ ai i d ∧ ai i d < d := by
      intro i d hd
      have hd0 : (0 : ℤ) < d := by exact_mod_cast (hA d (hDA hd)).1
      exact ⟨Int.emod_nonneg _ hd0.ne', Int.emod_lt_of_pos _ hd0⟩
    let T : ℕ → Finset ℤ := fun i => (rows D (ai i) L).image (fun y => y + Xi i)
    have hTmem : ∀ i, ∀ y ∈ T i, Xi i ≤ y ∧ y < Xi i + L * M ∧ ∃ d ∈ D, (d : ℤ) ∣ y := by
      intro i y hy
      simp only [T, Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [mem_rows] at hz
      obtain ⟨d, hd, j, hj, rfl⟩ := hz
      obtain ⟨h0, h1⟩ := hai i d hd
      have hdM : (d : ℤ) ≤ M := by exact_mod_cast (hA d (hDA hd)).2
      have hjL : (j : ℤ) + 1 ≤ L := by exact_mod_cast hj
      have hj0 : (0 : ℤ) ≤ j := by positivity
      refine ⟨by nlinarith, ?_, d, hd, ?_⟩
      · have : (j : ℤ) * d + d ≤ L * M := by nlinarith
        linarith
      · have : ai i d + Xi i = - ((d : ℤ) * (-(Xi i) / d)) := by
          simp only [ai]; rw [Int.emod_def]; ring
        have h2 : ai i d + (j : ℤ) * d + Xi i = (d : ℤ) * (j - (-(Xi i) / d)) := by
          linear_combination this
        rw [h2]; exact Dvd.intro _ rfl
    have hTsub : (range K).biUnion T ⊆ s.biUnion t := by
      intro y hy
      simp only [Finset.mem_biUnion, Finset.mem_range] at hy
      obtain ⟨i, hi, hyT⟩ := hy
      obtain ⟨h1, h2, d, hd, hdy⟩ := hTmem i y hyT
      simp only [D, Finset.mem_map, Function.Embedding.coe_subtype] at hd
      obtain ⟨x, hx, rfl⟩ := hd
      rw [Finset.mem_biUnion]
      refine ⟨x, hx, ?_⟩
      simp only [t, Finset.mem_filter, Finset.mem_Ico]
      have hi' : (i : ℤ) + 1 ≤ K := by exact_mod_cast hi
      have hLM : (0 : ℤ) ≤ L * M := by positivity
      refine ⟨⟨?_, ?_⟩, hdy⟩
      · have : (0:ℤ) ≤ (i : ℤ) * (L * M) := by positivity
        simp only [Xi] at h1; linarith
      · have : ((i : ℤ) + 1) * (L * M) ≤ K * (L * M) := by nlinarith
        simp only [Xi] at h2; push_cast; nlinarith
    have hdisj : ∀ i ∈ range K, ∀ j ∈ range K, i ≠ j → Disjoint (T i) (T j) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro y hyi hyj
      obtain ⟨a1, a2, -⟩ := hTmem i y hyi
      obtain ⟨b1, b2, -⟩ := hTmem j y hyj
      simp only [Xi] at a1 a2 b1 b2
      have hLM : (0 : ℤ) < L * M := by nlinarith
      have h1 : (i : ℤ) < j + 1 := by
        by_contra hc; have hc := not_lt.mp hc; nlinarith
      have h2 : (j : ℤ) < i + 1 := by
        by_contra hc; have hc := not_lt.mp hc; nlinarith
      exact hij (by exact_mod_cast (show (i : ℤ) = j by omega))
    have hcardT : ∀ i, (T i).card = (rows D (ai i) L).card := by
      intro i
      exact Finset.card_image_of_injective _ (add_left_injective _)
    have hsum : ∑ i ∈ range K, (rows D (ai i) L).card ≤ (s.biUnion t).card := by
      calc ∑ i ∈ range K, (rows D (ai i) L).card = ((range K).biUnion T).card := by
            rw [Finset.card_biUnion hdisj]; simp [hcardT]
        _ ≤ _ := Finset.card_le_card hTsub
    rcases Nat.eq_zero_or_pos K with hK | hK
    · have := hrows D hDA (ai 0) (hai 0)
      rw [hK, zero_mul] at this
      omega
    · have : K * D.card ≤ K * ∑ i ∈ range K, (rows D (ai i) L).card := by
        rw [Finset.mul_sum]
        calc K * D.card = ∑ i ∈ range K, D.card := by simp
          _ ≤ _ := Finset.sum_le_sum (fun i _ => hrows D hDA (ai i) (hai i))
      have := Nat.le_of_mul_le_mul_left this hK
      omega
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨fun a => if h : a ∈ A then g ⟨a, h⟩ else 0, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    simp only [ha, hb, dite_true] at hab
    exact congrArg Subtype.val (hginj hab)
  · intro a ha
    simp only [ha, dite_true]
    have := hg ⟨a, ha⟩
    simp only [t, Finset.mem_filter, Finset.mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

/-- Trivial bound: length `|A| * M` always suffices. -/
theorem guarantees_trivial (A : Finset ℕ) (M : ℕ) (hA : ∀ d ∈ A, 0 < d ∧ d ≤ M) :
    Guarantees A (A.card * 1 * M) := by
  apply guarantees_of_rows A 1 M A.card hA
  intro D hDA a _
  rcases D.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
  · simp
  · have : 1 ≤ (rows D a 1).card := by
      apply Finset.card_pos.mpr
      exact ⟨a d + ((0 : ℕ) : ℤ) * d, mem_rows.mpr ⟨d, hd, 0, by norm_num, rfl⟩⟩
    calc D.card ≤ A.card := Finset.card_le_card hDA
      _ ≤ A.card * (rows D a 1).card := Nat.le_mul_of_pos_right _ this

/-! ## Inequality (1): the CRT step -/

/-- Inequality (1) of the proof.  If every block of length `4 n Lr` contains distinct multiples of
the primes up to `12 n`, then for distinct primes `p i ∈ [4n, 12n]` with residues
`0 ≤ b i < p i` the union of the progressions `{b i + j p i : 0 ≤ j < Lr}` has at least
`|I|` elements. -/
theorem crt_rows {n Lr : ℕ} (hG : Guarantees (primesUpTo (12 * n)) (4 * n * Lr))
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (p : ι → ℕ) (hp : Set.InjOn p I)
    (hpr : ∀ i ∈ I, (p i).Prime ∧ 4 * n ≤ p i ∧ p i ≤ 12 * n)
    (b : ι → ℤ) (hb : ∀ i ∈ I, 0 ≤ b i ∧ b i < p i) :
    I.card ≤ (I.biUnion (fun i => (range Lr).image (fun j : ℕ => b i + (j : ℤ) * p i))).card := by
  have hs : ∀ i ∈ I, p i ≠ 0 := fun i hi => (hpr i hi).1.ne_zero
  have pp : Set.Pairwise (I : Set ι) (Function.onFun Nat.Coprime p) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hpr i hi).1 (hpr j hj).1).2 (fun h => hij (hp hi hj h))
  obtain ⟨X, hX⟩ := Nat.chineseRemainderOfFinset (fun i => p i - (b i).toNat) p I hs pp
  have hXdvd : ∀ i ∈ I, (p i : ℤ) ∣ (X : ℤ) + b i := by
    intro i hi
    have h1 := (Nat.modEq_iff_dvd.mp (hX i hi).symm)
    have hb0 := hb i hi
    have hle : (b i).toNat ≤ p i := by omega
    have : (((p i - (b i).toNat : ℕ) : ℤ)) = (p i : ℤ) - b i := by
      rw [Nat.cast_sub hle, Int.toNat_of_nonneg hb0.1]
    rw [this] at h1
    have h2 : (X : ℤ) + b i = (X - ((p i : ℤ) - b i)) + p i := by ring
    rw [h2]
    exact dvd_add h1 (dvd_refl _)
  obtain ⟨g, hginj, hg⟩ := hG X
  let o : ι → ℤ := fun i => g (p i) - X
  have hmemP : ∀ i ∈ I, p i ∈ primesUpTo (12 * n) := by
    intro i hi
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨(hpr i hi).1.one_lt.le, (hpr i hi).2.2⟩, (hpr i hi).1⟩
  apply Finset.card_le_card_of_injOn o
  · intro i hi
    simp only [Finset.mem_coe] at hi
    obtain ⟨g1, g2, g3⟩ := hg (p i) (hmemP i hi)
    obtain ⟨b0, b1⟩ := hb i hi
    have h4 := (hpr i hi).2.1
    have hpos : (0 : ℤ) < p i := by exact_mod_cast (hpr i hi).1.pos
    have hdvd : (p i : ℤ) ∣ o i - b i := by
      have : o i - b i = g (p i) - (X + b i) := by simp only [o]; ring
      rw [this]; exact dvd_sub g3 (hXdvd i hi)
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : 0 ≤ k := by
      by_contra hc
      have hc : k ≤ -1 := by omega
      have : (p i : ℤ) * k ≤ (p i : ℤ) * (-1) := by nlinarith
      simp only [o] at hk
      linarith
    have hkL : k < Lr := by
      by_contra hc
      have hc : (Lr : ℤ) ≤ k := by omega
      have h5 : (4 * n * Lr : ℤ) ≤ (p i : ℤ) * k := by
        have : (4 * n : ℤ) ≤ p i := by exact_mod_cast h4
        nlinarith
      simp only [o] at hk
      push_cast at g2
      linarith
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨i, hi, Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [Int.toNat_of_nonneg hk0]
    linarith
  · intro i hi j hj hij
    simp only [o, sub_left_inj] at hij
    exact hp hi hj (hginj (hmemP i hi) (hmemP j hj) hij)

/-- The number of primes in `[5n, 11n]`. -/
def primesMid (n : ℕ) : ℕ := ((Finset.Icc (5 * n) (11 * n)).filter Nat.Prime).card

/-! ## Inequality (3): bounded moduli -/

theorem exists_large_fiber {α : Type*} (T : Finset α) (hT : T.Nonempty) (F : α → ℕ) :
    ∃ t ∈ T, ∑ x ∈ T, F x ≤ T.card * F t := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image T F hT
  refine ⟨t, ht, ?_⟩
  calc ∑ x ∈ T, F x ≤ ∑ _x ∈ T, F t := Finset.sum_le_sum hmax
    _ = T.card * F t := by simp

/-- Combinatorial form of inequality (3): moduli `D ⊆ [1, n]` with starts `0 ≤ a d < d`. -/
theorem bounded_rows {n Lr : ℕ} (hG : Guarantees (primesUpTo (12 * n)) (4 * n * Lr))
    (D : Finset ℕ) (hD : D ⊆ Finset.Icc 1 n) (a : ℕ → ℤ) (ha : ∀ d ∈ D, 0 ≤ a d ∧ a d < d) :
    D.card * primesMid n ≤ (7 * n + 1) * (Lr * (rows D a Lr).card) := by
  classical
  let T := Finset.Icc (4 * n) (11 * n)
  let E : ℕ → Finset ℕ := fun t => D.filter (fun d => (d + t).Prime)
  have hsum : D.card * primesMid n ≤ ∑ t ∈ T, (E t).card := by
    have : ∑ t ∈ T, (E t).card = ∑ d ∈ D, (T.filter (fun t => (d + t).Prime)).card := by
      simp only [E, Finset.card_filter]
      exact Finset.sum_comm
    rw [this, show D.card * primesMid n = ∑ _d ∈ D, primesMid n by simp]
    apply Finset.sum_le_sum
    intro d hd
    have hd' := Finset.mem_Icc.mp (hD hd)
    apply Finset.card_le_card_of_injOn (fun v => v - d)
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hv
      simp only [T, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show d + (v - d) = v by omega]; exact hv.2
    · intro v hv w hw hvw
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hv hw
      simp only at hvw
      omega
  have hTne : T.Nonempty := ⟨4 * n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨t, ht, hmax⟩ := exists_large_fiber T hTne (fun t => (E t).card)
  have hTcard : T.card = 7 * n + 1 := by simp [T]; omega
  have ht' := Finset.mem_Icc.mp ht
  have hcrt := crt_rows hG (E t) (fun d => d + t)
    (by intro x _ y _ h; simpa using h)
    (by
      intro d hd
      simp only [E, Finset.mem_filter] at hd
      have := Finset.mem_Icc.mp (hD hd.1)
      exact ⟨hd.2, by omega, by omega⟩)
    a
    (by
      intro d hd
      simp only [E, Finset.mem_filter] at hd
      obtain ⟨h1, h2⟩ := ha d hd.1
      exact ⟨h1, by push_cast; omega⟩)
  have hsub : (E t).biUnion (fun d => (range Lr).image (fun j : ℕ => a d + (j : ℤ) * ((d + t : ℕ) : ℤ)))
      ⊆ (rows D a Lr ×ˢ range Lr).image (fun xj => xj.1 + (xj.2 : ℤ) * t) := by
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, E,
      Finset.mem_filter] at hy
    obtain ⟨d, ⟨hdD, -⟩, j, hj, rfl⟩ := hy
    rw [Finset.mem_image]
    refine ⟨(a d + (j : ℤ) * d, j), Finset.mem_product.mpr
      ⟨mem_rows.mpr ⟨d, hdD, j, hj, rfl⟩, Finset.mem_range.mpr hj⟩, ?_⟩
    push_cast; ring
  have h3 : (E t).card ≤ (rows D a Lr).card * Lr := by
    calc (E t).card ≤ _ := hcrt
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (rows D a Lr ×ˢ range Lr).card := Finset.card_image_le
      _ = _ := by simp
  calc D.card * primesMid n ≤ ∑ t ∈ T, (E t).card := hsum
    _ ≤ T.card * (E t).card := hmax
    _ ≤ (7 * n + 1) * (Lr * (rows D a Lr).card) := by
      rw [hTcard]; exact Nat.mul_le_mul_left _ (by rw [mul_comm]; exact h3)

/-! ## Inequality (4): arbitrary moduli

The random rotation `α` is replaced by `α = k / Q` for a prime `Q` exceeding all the moduli, and
the random scale `R` by `R = ρ / 380`, with integer `k` and `ρ`; the averaging becomes explicit
pigeonhole over `k ∈ [0, Q)` and over `ρ ∈ [80 n, 228 n]`.  The parameters `2 + u` and `[2n, 4n]`
of the written proof become `19 + u` and `[80n/380, 228n/380]`; this keeps the primes in
`[4n, 12n]` and makes the floors of the scaled values cover `[5n, 11n]`, an interval in which
Chebyshev's elementary bounds already give `≫ n / log n` primes. -/

/-- The discretized fractional part `Q {k z / Q}`. -/
def rot (Q k : ℕ) (z : ℤ) : ℤ := ((k : ℤ) * z) % (Q : ℤ)

theorem rot_nonneg {Q : ℕ} (hQ : 0 < Q) (k : ℕ) (z : ℤ) : 0 ≤ rot Q k z :=
  Int.emod_nonneg _ (by exact_mod_cast hQ.ne')

theorem rot_lt {Q : ℕ} (hQ : 0 < Q) (k : ℕ) (z : ℤ) : rot Q k z < Q :=
  Int.emod_lt_of_pos _ (by exact_mod_cast hQ)

theorem rot_def (Q k : ℕ) (z : ℤ) : rot Q k z = k * z - Q * (k * z / Q) := by
  unfold rot; rw [Int.emod_def]

/-- For distinct `d, e < Q` (with `Q` prime), at most `2W` rotations `k ∈ [0, Q)` bring the
rotated points within distance `W`. -/
theorem rot_close_card {Q : ℕ} (hQ : Q.Prime) {d e : ℕ} (hd : d < Q) (he : e < Q) (hde : d ≠ e)
    (W : ℕ) :
    ((range Q).filter (fun k => |rot Q k d - rot Q k e| < W)).card ≤ 2 * W := by
  have hQ0 : 0 < Q := hQ.pos
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hprime : Prime (Q : ℤ) := Nat.prime_iff_prime_int.mp hQ
  have target_card : (Finset.Ico (0 : ℤ) W ∪ Finset.Ioo ((Q : ℤ) - W) Q).card ≤ 2 * W := by
    calc _ ≤ (Finset.Ico (0 : ℤ) W).card + (Finset.Ioo ((Q : ℤ) - W) Q).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * W := by simp only [Int.card_Ico, Int.card_Ioo]; omega
  refine le_trans (Finset.card_le_card_of_injOn (fun k => rot Q k ((d : ℤ) - e)) ?_ ?_)
    target_card
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
    simp only [Finset.coe_union, Finset.coe_Ico, Finset.coe_Ioo, Set.mem_union, Set.mem_Ico,
      Set.mem_Ioo]
    have hu0 := rot_nonneg hQ0 k d
    have hu1 := rot_lt hQ0 k d
    have hv0 := rot_nonneg hQ0 k e
    have hv1 := rot_lt hQ0 k e
    have hsub : rot Q k ((d : ℤ) - e) = (rot Q k d - rot Q k e) % Q := by
      unfold rot; rw [mul_sub, Int.sub_emod]
    rw [hsub]
    have habs := hk.2
    rcases le_or_gt (rot Q k e) (rot Q k d) with h | h
    · left
      rw [Int.emod_eq_of_lt (by linarith) (by linarith)]
      rw [abs_lt] at habs
      constructor <;> linarith
    · right
      have : (rot Q k d - rot Q k e) % Q = rot Q k d - rot Q k e + Q := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by linarith) (by linarith)]
      rw [this]
      rw [abs_lt] at habs
      constructor <;> linarith
  · intro k1 hk1 k2 hk2 heq
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk1 hk2
    simp only [rot] at heq
    have hdvd : (Q : ℤ) ∣ ((k2 : ℤ) - k1) * ((d : ℤ) - e) := by
      have := (Int.ModEq.dvd (show (k1 : ℤ) * ((d : ℤ) - e) ≡ (k2 : ℤ) * ((d : ℤ) - e)
        [ZMOD Q] from heq))
      rw [sub_mul]; exact this
    rcases hprime.dvd_or_dvd hdvd with h | h
    · have h0 := Int.eq_zero_of_abs_lt_dvd h (by
        rw [abs_lt]; constructor <;> omega)
      omega
    · have h0 := Int.eq_zero_of_abs_lt_dvd h (by
        rw [abs_lt]; constructor <;> omega)
      omega

/-- The deletion step: a rotation separating a subset with at least half the points. -/
theorem exists_separated {Q : ℕ} (hQ : Q.Prime) (D' : Finset ℕ) (hD' : ∀ d ∈ D', d < Q) (W : ℕ)
    (hW : 4 * W * D'.card ≤ Q) :
    ∃ k : ℕ, ∃ Y ⊆ D', D'.card ≤ 2 * Y.card ∧
      ∀ d ∈ Y, ∀ e ∈ Y, d ≠ e → (W : ℤ) ≤ |rot Q k d - rot Q k e| := by
  classical
  have hQ0 : 0 < Q := hQ.pos
  let close : ℕ → ℕ × ℕ → Prop := fun k pr => pr.1 ≠ pr.2 ∧ |rot Q k pr.1 - rot Q k pr.2| < W
  let bad : ℕ → Finset (ℕ × ℕ) := fun k => (D' ×ˢ D').filter (close k)
  have hsum : ∑ k ∈ range Q, (bad k).card ≤ D'.card * D'.card * (2 * W) := by
    have : ∑ k ∈ range Q, (bad k).card =
        ∑ pr ∈ D' ×ˢ D', ((range Q).filter (fun k => close k pr)).card := by
      simp only [bad, Finset.card_filter]
      exact Finset.sum_comm
    rw [this, ← Finset.card_product]
    rw [show (D' ×ˢ D').card * (2 * W) = ∑ _pr ∈ D' ×ˢ D', 2 * W by simp]
    apply Finset.sum_le_sum
    intro pr hpr
    rw [Finset.mem_product] at hpr
    by_cases h : pr.1 = pr.2
    · have : (range Q).filter (fun k => close k pr) = ∅ := by
        apply Finset.filter_false_of_mem
        intro k _ hc; exact hc.1 h
      rw [this]; simp
    · calc ((range Q).filter (fun k => close k pr)).card
          ≤ ((range Q).filter (fun k => |rot Q k pr.1 - rot Q k pr.2| < W)).card := by
            apply Finset.card_le_card
            intro k hk
            simp only [Finset.mem_filter] at hk ⊢
            exact ⟨hk.1, hk.2.2⟩
        _ ≤ 2 * W := rot_close_card hQ (hD' _ hpr.1) (hD' _ hpr.2) h W
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (range Q) (fun k => (bad k).card)
    ⟨0, Finset.mem_range.mpr hQ0⟩
  have hQk : Q * (bad k).card ≤ D'.card * D'.card * (2 * W) := by
    calc Q * (bad k).card = ∑ _x ∈ range Q, (bad k).card := by simp
      _ ≤ ∑ x ∈ range Q, (bad x).card := Finset.sum_le_sum (fun x hx => hmin x hx)
      _ ≤ _ := hsum
  have h2bad : 2 * (bad k).card ≤ D'.card := by
    have h1 : Q * (2 * (bad k).card) ≤ Q * D'.card := by
      calc Q * (2 * (bad k).card) = 2 * (Q * (bad k).card) := by ring
        _ ≤ 2 * (D'.card * D'.card * (2 * W)) := Nat.mul_le_mul_left _ hQk
        _ = (4 * W * D'.card) * D'.card := by ring
        _ ≤ Q * D'.card := Nat.mul_le_mul_right _ hW
    exact Nat.le_of_mul_le_mul_left h1 hQ0
  let good : ℕ → Prop := fun d => ∀ e ∈ D', e < d → (W : ℤ) ≤ |rot Q k d - rot Q k e|
  refine ⟨k, D'.filter good, Finset.filter_subset _ _, ?_, ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := D') good
    have hneg : (D'.filter (fun d => ¬ good d)).card ≤ (bad k).card := by
      calc (D'.filter (fun d => ¬ good d)).card ≤ ((bad k).image Prod.fst).card := by
            apply Finset.card_le_card
            intro d hd
            simp only [Finset.mem_filter, good, not_forall, not_le] at hd
            obtain ⟨hdD, e, heD, hed, hcl⟩ := hd
            rw [Finset.mem_image]
            exact ⟨(d, e), by
              simp only [bad, close, Finset.mem_filter, Finset.mem_product]
              exact ⟨⟨hdD, heD⟩, by omega, hcl⟩, rfl⟩
        _ ≤ (bad k).card := Finset.card_image_le
    omega
  · intro d hd e he hde
    simp only [Finset.mem_filter, good] at hd he
    rcases lt_or_gt_of_ne hde with h | h
    · rw [abs_sub_comm]; exact he.2 d hd.1 h
    · exact hd.2 e he.1 h

/-- The rotated point as a natural number. -/
def rotN (Q k : ℕ) (z : ℤ) : ℕ := (rot Q k z).toNat

theorem rotN_cast {Q : ℕ} (hQ : 0 < Q) (k : ℕ) (z : ℤ) : (rotN Q k z : ℤ) = rot Q k z :=
  Int.toNat_of_nonneg (rot_nonneg hQ k z)

theorem rotN_lt {Q : ℕ} (hQ : 0 < Q) (k : ℕ) (z : ℤ) : rotN Q k z < Q := by
  have := rot_lt hQ k z
  have h0 := rot_nonneg hQ k z
  unfold rotN; omega

/-- The new step `p_d = ⌊R (19 + u_d)⌋` with `R = ρ/380`, `u_d = rot/Q`. -/
def newStep (Q k ρ d : ℕ) : ℕ := ρ * (19 * Q + rotN Q k d) / (380 * Q)

/-- The new residue `b = ⌊R u⌋`. -/
def newStart (Q k ρ : ℕ) (z : ℤ) : ℕ := ρ * rotN Q k z / (380 * Q)

/-- For each step, many scales make the new step a prime in `[5n, 11n]`. -/
theorem many_prime_scales {n Q : ℕ} (hn : 3 ≤ n) (hQ : 0 < Q) (k d : ℕ) :
    19 * primesMid n ≤
      ((Finset.Icc (80 * n) (228 * n)).filter (fun ρ => (newStep Q k ρ d).Prime)).card := by
  set m := 19 * Q + rotN Q k d with hm
  have hr := rotN_lt hQ k (d : ℤ)
  have hm1 : 19 * Q ≤ m := by omega
  have hm2 : m < 20 * Q := by omega
  have hm0 : 0 < m := by omega
  let ρ0 : ℕ → ℕ := fun v => (v * (380 * Q) + m - 1) / m
  have key : ∀ v, 5 * n ≤ v → v ≤ 11 * n → ∀ i < 19,
      newStep Q k (ρ0 v + i) d = v ∧ 80 * n ≤ ρ0 v + i ∧ ρ0 v + i ≤ 228 * n := by
    intro v hv1 hv2 i hi
    have A1 : m * ρ0 v ≤ v * (380 * Q) + m - 1 := Nat.mul_div_le _ _
    have A2 : v * (380 * Q) + m - 1 < m * (ρ0 v + 1) := Nat.lt_mul_div_succ _ hm0
    have B1 : v * (380 * Q) ≤ m * ρ0 v := by rw [mul_add] at A2; omega
    have A1' : m * ρ0 v + 1 ≤ v * (380 * Q) + m := by omega
    have h19 : 19 * m < 380 * Q := by omega
    have hvQ : v * (380 * Q) ≤ 11 * n * (380 * Q) := Nat.mul_le_mul_right _ hv2
    refine ⟨?_, ?_, ?_⟩
    · unfold newStep
      rw [← hm]
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm (ρ0 v + i)]; nlinarith
      · rw [mul_comm (ρ0 v + i)]
        have : m * i ≤ m * 18 := Nat.mul_le_mul_left _ (by omega)
        have e : m * (ρ0 v + i) = m * ρ0 v + m * i := Nat.mul_add _ _ _
        rw [e]
        linarith
    · by_contra hc
      have hc : ρ0 v < 95 * n := by omega
      have : m * ρ0 v < 20 * Q * (95 * n) := by
        calc m * ρ0 v ≤ 20 * Q * ρ0 v := Nat.mul_le_mul_right _ hm2.le
          _ < 20 * Q * (95 * n) := Nat.mul_lt_mul_of_pos_left hc (by omega)
      nlinarith
    · by_contra hc
      have hc : 220 * n + 2 ≤ ρ0 v := by omega
      have : 19 * Q * (220 * n + 2) ≤ m * ρ0 v := by
        calc 19 * Q * (220 * n + 2) ≤ m * (220 * n + 2) := Nat.mul_le_mul_right _ hm1
          _ ≤ m * ρ0 v := Nat.mul_le_mul_left _ hc
      nlinarith
  calc 19 * primesMid n = (((Finset.Icc (5 * n) (11 * n)).filter Nat.Prime) ×ˢ range 19).card := by
        rw [Finset.card_product, primesMid]; simp [mul_comm]
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (fun vi => ρ0 vi.1 + vi.2)
      · intro vi hvi
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_Icc,
          Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] at hvi
        obtain ⟨⟨⟨h1, h2⟩, hp⟩, hi⟩ := hvi
        obtain ⟨e1, e2, e3⟩ := key vi.1 h1 h2 vi.2 hi
        simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
        exact ⟨⟨e2, e3⟩, by rw [e1]; exact hp⟩
      · intro vi hvi wj hwj heq
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_Icc,
          Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] at hvi hwj
        simp only at heq
        have e1 := (key vi.1 hvi.1.1.1 hvi.1.1.2 vi.2 hvi.2).1
        have e2 := (key wj.1 hwj.1.1.1 hwj.1.1.2 wj.2 hwj.2).1
        have hv : vi.1 = wj.1 := by rw [← e1, ← e2, heq]
        have hi : vi.2 = wj.2 := by rw [hv] at heq; omega
        exact Prod.ext hv hi

/-- The image of an original point `x = a₀ + j d` under the change of step: the new point
`b + j p` equals `⌊R (u_x + q)⌋ - i` for some `q < 20 L` and `i < L`; here `u_x` depends only
on `x`, not on the row. -/
theorem new_point_eq {Q k ρ Lr : ℕ} (hQ : 0 < Q) (d : ℕ) (a0 : ℤ) (j : ℕ) (hj : j < Lr) :
    ∃ q < 20 * Lr, ∃ i < Lr, (newStart Q k ρ a0 : ℤ) + (j : ℤ) * (newStep Q k ρ d : ℤ) =
      (ρ : ℤ) * (rot Q k (a0 + (j : ℤ) * d) + Q * q) / (380 * Q) - i := by
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  set x : ℤ := a0 + (j : ℤ) * d with hx
  set c : ℤ := (k * x) / Q - (k * a0) / Q - j * ((k * (d : ℤ)) / Q) with hc
  have hid : rot Q k a0 + j * rot Q k d = rot Q k x + Q * c := by
    rw [rot_def, rot_def, rot_def, hc, hx]; ring
  have ra0 := rot_nonneg hQ k a0
  have ra1 := rot_lt hQ k a0
  have rd0 := rot_nonneg hQ k d
  have rd1 := rot_lt hQ k d
  have rx0 := rot_nonneg hQ k x
  have rx1 := rot_lt hQ k x
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hjL : (j : ℤ) + 1 ≤ Lr := by exact_mod_cast hj
  have hc0 : 0 ≤ c := by
    by_contra h
    have h : c ≤ -1 := by omega
    have : (Q : ℤ) * c ≤ -Q := by nlinarith
    nlinarith
  have hc1 : c ≤ j := by
    by_contra h
    have h : (j : ℤ) + 1 ≤ c := by omega
    have h1 : (Q : ℤ) * ((j : ℤ) + 1) ≤ Q * c := by nlinarith
    have h2 : (j : ℤ) * rot Q k d ≤ j * (Q - 1) := by nlinarith
    nlinarith
  set q : ℤ := c + 19 * j with hq
  have hq0 : 0 ≤ q := by omega
  have hq1 : q < 20 * Lr := by omega
  -- the floors
  have hB1 := Nat.div_mul_le_self (ρ * rotN Q k a0) (380 * Q)
  have hB2 := Nat.lt_div_mul_add (a := ρ * rotN Q k a0) (show 0 < 380 * Q by omega)
  have hP1 := Nat.div_mul_le_self (ρ * (19 * Q + rotN Q k d)) (380 * Q)
  have hP2 := Nat.lt_div_mul_add (a := ρ * (19 * Q + rotN Q k d)) (show 0 < 380 * Q by omega)
  have hrot_a := rotN_cast hQ k a0
  have hrot_d := rotN_cast hQ k (d : ℤ)
  set B : ℤ := (newStart Q k ρ a0 : ℤ) with hB
  set Pp : ℤ := (newStep Q k ρ d : ℤ) with hPp
  have eB1 : B * (380 * Q) ≤ ρ * rot Q k a0 := by
    rw [hB, ← hrot_a]; unfold newStart; exact_mod_cast hB1
  have eB2 : (ρ : ℤ) * rot Q k a0 < B * (380 * Q) + 380 * Q := by
    rw [hB, ← hrot_a]; unfold newStart; exact_mod_cast hB2
  have eP1 : Pp * (380 * Q) ≤ ρ * (19 * Q + rot Q k d) := by
    rw [hPp, ← hrot_d]; unfold newStep; exact_mod_cast hP1
  have eP2 : (ρ : ℤ) * (19 * Q + rot Q k d) < Pp * (380 * Q) + 380 * Q := by
    rw [hPp, ← hrot_d]; unfold newStep; exact_mod_cast hP2
  set V : ℤ := (ρ : ℤ) * (rot Q k x + Q * q) with hV
  have hVeq : V = ρ * rot Q k a0 + j * (ρ * (19 * Q + rot Q k d)) := by
    rw [hV, hq]; linear_combination (-(ρ : ℤ)) * hid
  have hlo : (B + j * Pp) * (380 * Q) ≤ V := by
    rw [hVeq]
    have := mul_le_mul_of_nonneg_left eP1 hj0
    linarith
  have hhi : V < (B + j * Pp + Lr) * (380 * Q) := by
    rw [hVeq]
    have := mul_le_mul_of_nonneg_left eP2.le hj0
    have hQ380 : (0 : ℤ) ≤ 380 * Q := by positivity
    have : ((j : ℤ) + 1) * (380 * Q) ≤ Lr * (380 * Q) := mul_le_mul_of_nonneg_right hjL hQ380
    linarith
  have hpos : (0 : ℤ) < 380 * Q := by positivity
  have hE1 : B + j * Pp ≤ V / (380 * Q) := (Int.le_ediv_iff_mul_le hpos).mpr hlo
  have hE2 : V / (380 * Q) < B + j * Pp + Lr := (Int.ediv_lt_iff_lt_mul hpos).mpr hhi
  refine ⟨q.toNat, by omega, (V / (380 * Q) - (B + j * Pp)).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hq0, Int.toNat_of_nonneg (by omega)]
  ring

/-- The scale step of inequality (4), after separation. -/
theorem scale_step {n Lr Q k W : ℕ} (hG : Guarantees (primesUpTo (12 * n)) (4 * n * Lr))
    (hn : 3 ≤ n) (hQ : 0 < Q) (hW : 19 * Q < 4 * n * W) (Y D : Finset ℕ) (hYD : Y ⊆ D)
    (hsep : ∀ d ∈ Y, ∀ e ∈ Y, d ≠ e → (W : ℤ) ≤ |rot Q k d - rot Q k e|) (a : ℕ → ℤ) :
    Y.card * (19 * primesMid n) ≤ (148 * n + 1) * (20 * Lr * Lr * (rows D a Lr).card) := by
  classical
  let R := Finset.Icc (80 * n) (228 * n)
  let Yρ : ℕ → Finset ℕ := fun ρ => Y.filter (fun d => (newStep Q k ρ d).Prime)
  have hsum : Y.card * (19 * primesMid n) ≤ ∑ ρ ∈ R, (Yρ ρ).card := by
    have : ∑ ρ ∈ R, (Yρ ρ).card = ∑ d ∈ Y, (R.filter (fun ρ => (newStep Q k ρ d).Prime)).card := by
      simp only [Yρ, Finset.card_filter]
      exact Finset.sum_comm
    rw [this, show Y.card * (19 * primesMid n) = ∑ _d ∈ Y, 19 * primesMid n by simp]
    exact Finset.sum_le_sum (fun d _ => many_prime_scales hn hQ k d)
  have hRne : R.Nonempty := ⟨80 * n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨ρ, hρ, hmax⟩ := exists_large_fiber R hRne (fun ρ => (Yρ ρ).card)
  have hRcard : R.card = 148 * n + 1 := by simp [R]; omega
  have hρ' := Finset.mem_Icc.mp hρ
  have hcrt := crt_rows hG (Yρ ρ) (fun d => newStep Q k ρ d)
    (by
      intro d hd e he hde
      simp only [Yρ, Finset.coe_filter, Set.mem_ofPred_eq] at hd he
      simp only at hde
      by_contra hne
      have hs := hsep d hd.1 e he.1 hne
      rw [← rotN_cast hQ, ← rotN_cast hQ] at hs
      have hW' : 380 * Q ≤ ρ * W := by
        have : 80 * n * W ≤ ρ * W := Nat.mul_le_mul_right _ hρ'.1
        nlinarith
      have key : ∀ u v : ℕ, W + rotN Q k v ≤ rotN Q k u →
          newStep Q k ρ v + 1 ≤ newStep Q k ρ u := by
        intro u v huv
        unfold newStep
        have h1 : ρ * (19 * Q + rotN Q k v) + 380 * Q ≤ ρ * (19 * Q + rotN Q k u) := by
          have : ρ * (W + rotN Q k v) ≤ ρ * rotN Q k u := Nat.mul_le_mul_left _ huv
          nlinarith
        calc ρ * (19 * Q + rotN Q k v) / (380 * Q) + 1
            = (ρ * (19 * Q + rotN Q k v) + 380 * Q) / (380 * Q) := by
              rw [Nat.add_div_right _ (by omega)]
          _ ≤ _ := Nat.div_le_div_right h1
      rcases le_abs'.mp hs with h | h
      · have := key e d (by omega)
        omega
      · have := key d e (by omega)
        omega)
    (by
      intro d hd
      simp only [Yρ, Finset.mem_filter] at hd
      refine ⟨hd.2, ?_, ?_⟩
      · unfold newStep
        rw [Nat.le_div_iff_mul_le (by omega)]
        have : 80 * n * (19 * Q) ≤ ρ * (19 * Q + rotN Q k d) := by
          calc 80 * n * (19 * Q) ≤ ρ * (19 * Q) := Nat.mul_le_mul_right _ hρ'.1
            _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · unfold newStep
        have hr := rotN_lt hQ k (d : ℤ)
        have : ρ * (19 * Q + rotN Q k d) < 12 * n * (380 * Q) := by
          calc ρ * (19 * Q + rotN Q k d) ≤ 228 * n * (19 * Q + rotN Q k d) :=
                Nat.mul_le_mul_right _ hρ'.2
            _ < 228 * n * (20 * Q) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            _ = 12 * n * (380 * Q) := by ring
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this |>.le)
    (fun d => (newStart Q k ρ (a d) : ℤ))
    (by
      intro d _
      refine ⟨by positivity, ?_⟩
      have : newStart Q k ρ (a d) + 1 ≤ newStep Q k ρ d := by
        unfold newStart newStep
        have hr := rotN_lt hQ k (a d)
        have h1 : ρ * rotN Q k (a d) + 380 * Q ≤ ρ * (19 * Q + rotN Q k d) := by
          have : ρ * rotN Q k (a d) ≤ ρ * Q := Nat.mul_le_mul_left _ hr.le
          have : 240 * (18 * Q) ≤ ρ * (18 * Q) := Nat.mul_le_mul_right _ (by omega)
          have : ρ * (19 * Q) ≤ ρ * (19 * Q + rotN Q k d) := Nat.mul_le_mul_left _ (by omega)
          nlinarith
        calc ρ * rotN Q k (a d) / (380 * Q) + 1
            = (ρ * rotN Q k (a d) + 380 * Q) / (380 * Q) := by
              rw [Nat.add_div_right _ (by omega)]
          _ ≤ _ := Nat.div_le_div_right h1
      exact_mod_cast this)
  have hsub : (Yρ ρ).biUnion (fun d => (range Lr).image
        (fun j : ℕ => (newStart Q k ρ (a d) : ℤ) + (j : ℤ) * (newStep Q k ρ d : ℤ)))
      ⊆ (rows D a Lr ×ˢ (range (20 * Lr) ×ˢ range Lr)).image
        (fun x => (ρ : ℤ) * (rot Q k x.1 + Q * (x.2.1 : ℤ)) / (380 * Q) - (x.2.2 : ℤ)) := by
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Yρ,
      Finset.mem_filter] at hy
    obtain ⟨d, ⟨hdY, -⟩, j, hj, rfl⟩ := hy
    obtain ⟨q, hq, i, hi, heq⟩ := new_point_eq (ρ := ρ) (k := k) hQ d (a d) j hj
    rw [Finset.mem_image]
    refine ⟨(a d + (j : ℤ) * d, q, i), ?_, heq.symm⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨mem_rows.mpr ⟨d, hYD hdY, j, hj, rfl⟩, hq, hi⟩
  have h3 : (Yρ ρ).card ≤ 20 * Lr * Lr * (rows D a Lr).card := by
    calc (Yρ ρ).card ≤ _ := hcrt
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = 20 * Lr * Lr * (rows D a Lr).card := by simp [Finset.card_product]; ring
  calc Y.card * (19 * primesMid n) ≤ ∑ ρ ∈ R, (Yρ ρ).card := hsum
    _ ≤ R.card * (Yρ ρ).card := hmax
    _ ≤ _ := by rw [hRcard]; exact Nat.mul_le_mul_left _ h3

/-- Combinatorial form of inequality (4): arbitrary distinct moduli and arbitrary starts. -/
theorem general_rows {n Lr : ℕ} (hG : Guarantees (primesUpTo (12 * n)) (4 * n * Lr))
    (hn : 40 ≤ n) (D : Finset ℕ) (hD : D.card ≤ n) (a : ℕ → ℤ) :
    D.card * (19 * primesMid n) ≤
      160 * ((148 * n + 1) * (20 * Lr * Lr * (rows D a Lr).card)) := by
  obtain ⟨D', hD'D, hD'card⟩ :=
    Finset.exists_subset_card_eq (s := D) (n := min D.card (n / 40)) (min_le_left _ _)
  obtain ⟨Q, hQge, hQ⟩ := Nat.exists_infinite_primes (max (D'.sup id + 1) n)
  have hQ0 : 0 < Q := hQ.pos
  have hQn : n ≤ Q := le_trans (le_max_right _ _) hQge
  have hD'Q : ∀ d ∈ D', d < Q := by
    intro d hd
    have : d ≤ D'.sup id := Finset.le_sup (f := id) hd
    have := le_trans (le_max_left _ _) hQge
    omega
  set W := 19 * Q / (4 * n) + 1 with hWdef
  have hW : 19 * Q < 4 * n * W := Nat.lt_mul_div_succ _ (by omega)
  have hW2 : 4 * W * D'.card ≤ Q := by
    have h1 : 4 * n * (19 * Q / (4 * n)) ≤ 19 * Q := Nat.mul_div_le _ _
    have h2 : 40 * D'.card ≤ n := by rw [hD'card]; omega
    have h3 : 4 * W * (40 * D'.card) ≤ 4 * W * n := Nat.mul_le_mul_left _ h2
    have h4 : 4 * W * n = 4 * n * (19 * Q / (4 * n)) + 4 * n := by rw [hWdef]; ring
    have h5 : 40 * (4 * W * D'.card) ≤ 40 * Q := by nlinarith
    omega
  obtain ⟨k, Y, hYD', hYcard, hsep⟩ := exists_separated hQ D' hD'Q W hW2
  have hstep := scale_step hG (by omega) hQ0 hW Y D (hYD'.trans hD'D) hsep a
  have hDY : D.card ≤ 160 * Y.card := by
    have : D.card ≤ 80 * D'.card := by rw [hD'card]; omega
    omega
  calc D.card * (19 * primesMid n) ≤ (160 * Y.card) * (19 * primesMid n) :=
        Nat.mul_le_mul_right _ hDY
    _ = 160 * (Y.card * (19 * primesMid n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hstep

/-! ## Chebyshev's bound for primes in `[5n, 11n]` -/

open Real in
/-- `θ(11n) - θ(5n) ≤ π[5n, 11n] · log (11n)`. -/
theorem theta_diff_le (n : ℕ) :
    Chebyshev.theta ((11 * n : ℕ) : ℝ) - Chebyshev.theta ((5 * n : ℕ) : ℝ) ≤
      (primesMid n : ℝ) * Real.log ((11 * n : ℕ) : ℝ) := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (5 * n)) (by omega : 5 * n ≤ 11 * n),
    add_sub_cancel_left, ← Finset.sum_filter]
  have hlog0 : 0 ≤ Real.log ((11 * n : ℕ) : ℝ) := Real.log_natCast_nonneg _
  calc ∑ p ∈ (Finset.Ioc (5 * n) (11 * n)).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ _p ∈ (Finset.Ioc (5 * n) (11 * n)).filter Nat.Prime, Real.log ((11 * n : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2)
    _ = ((Finset.Ioc (5 * n) (11 * n)).filter Nat.Prime).card * Real.log ((11 * n : ℕ) : ℝ) := by
        simp
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hlog0
        unfold primesMid
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.Ioc_subset_Icc_self)

theorem poly_est (t L2 : ℝ) (ht : 1000 ≤ t) (hL2 : 0.69 < L2) :
    1 + 4 * t + 8 * t ^ 3 ≤ t ^ 4 * L2 / 44 := by
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have h1 : 1000 * t ^ 3 ≤ t ^ 4 := by
    have : t ^ 4 = t * t ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right ht ht3
  have h2 : 1 + 4 * t ≤ t ^ 3 := by
    have : t ^ 3 = t * t * t := by ring
    rw [this]
    have : 1000 * 1000 ≤ t * t := by nlinarith
    nlinarith
  have h3 : t ^ 4 * 0.69 ≤ t ^ 4 * L2 := mul_le_mul_of_nonneg_left hL2.le (by positivity)
  nlinarith

theorem log_est (t : ℝ) (ht : 1 ≤ t) :
    Real.log (t ^ 4 + 1) + 2 * Real.sqrt (t ^ 4) * Real.log (t ^ 4) ≤ 1 + 4 * t + 8 * t ^ 3 := by
  have htpos : 0 < t := by linarith
  have hsq : Real.sqrt (t ^ 4) = t ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hlogy : Real.log (t ^ 4) = 4 * Real.log t := by rw [Real.log_pow]; norm_num
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  have hy0 : 0 < t ^ 4 := by positivity
  have hlogy1 : Real.log (t ^ 4 + 1) ≤ Real.log 2 + Real.log (t ^ 4) := by
    rw [← Real.log_mul (by norm_num) hy0.ne']
    have : 1 ≤ t ^ 4 := one_le_pow₀ ht
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  rw [hsq, hlogy]
  rw [hlogy] at hlogy1
  have : t ^ 2 * Real.log t ≤ t ^ 2 * (t - 1) := mul_le_mul_of_nonneg_left hlogt (by positivity)
  have e : 2 * t ^ 2 * (4 * Real.log t) = 8 * (t ^ 2 * Real.log t) := by ring
  rw [e]
  nlinarith

/-- Chebyshev-type lower bound: `n log 2 ≤ 4 (log n) π[5n, 11n]` for all large `n`.  This is
derived from Mathlib's `Chebyshev.theta_ge` and `Chebyshev.theta_le_log4_mul_x`; no prime
number theorem is assumed. -/
theorem primesMid_lower : ∃ N : ℕ, ∀ n ≥ N,
    (n : ℝ) * Real.log 2 ≤ 4 * Real.log n * primesMid n := by
  refine ⟨10 ^ 11, fun n hn => ?_⟩
  have hnR : (10 : ℝ) ^ 11 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h11 : ((11 * n : ℕ) : ℝ) = 11 * n := by push_cast; ring
  have h5 : ((5 * n : ℕ) : ℝ) = 5 * n := by push_cast; ring
  have hlb := Chebyshev.theta_ge (11 * n)
  have hub := Chebyshev.theta_le_log4_mul_x (x := ((5 * n : ℕ) : ℝ)) (by positivity)
  have hdiff := theta_diff_le n
  rw [h11] at hlb hdiff
  rw [h5] at hub hdiff
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog2 := Real.log_two_gt_d9
  -- t = (11 n)^(1/4)
  have hy0 : (0 : ℝ) < 11 * n := by positivity
  obtain ⟨t, ht0, ht4⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 4 = 11 * n := by
    refine ⟨Real.sqrt (Real.sqrt (11 * n)), Real.sqrt_nonneg _, ?_⟩
    rw [show Real.sqrt (Real.sqrt (11 * n)) ^ 4 = (Real.sqrt (Real.sqrt (11 * n)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hy0.le]
  have ht1000 : 1000 ≤ t := by
    by_contra h
    have h : t < 1000 := not_le.mp h
    have : t ^ 4 < 1000 ^ 4 := by
      apply pow_lt_pow_left₀ h ht0 (by norm_num)
    linarith
  have e2 := log_est t (by linarith)
  have e3 := poly_est t (Real.log 2) ht1000 (by linarith)
  rw [ht4] at e2 e3
  have hmain : 11 * n * Real.log 2 / 22 ≤ (primesMid n : ℝ) * Real.log (11 * n) := by
    nlinarith
  have hlogn : Real.log (11 * n) ≤ 2 * Real.log n := by
    rw [two_mul, ← Real.log_mul hn0.ne' hn0.ne']
    apply Real.log_le_log hy0
    nlinarith
  have hpm0 : (0 : ℝ) ≤ primesMid n := by positivity
  have : (primesMid n : ℝ) * Real.log (11 * n) ≤ (primesMid n : ℝ) * (2 * Real.log n) :=
    mul_le_mul_of_nonneg_left hlogn hpm0
  nlinarith

/-! ## The functions `P`, `H`, `f` are attained -/

theorem guarantees_P (n : ℕ) : Guarantees (primesUpTo n) (P n) := by
  have hne : ({h | Guarantees (primesUpTo n) h} : Set ℕ).Nonempty := by
    refine ⟨(primesUpTo n).card * 1 * n, guarantees_trivial _ _ ?_⟩
    intro d hd
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hd
    exact ⟨by omega, hd.1.2⟩
  exact Nat.sInf_mem hne

theorem guarantees_H (n : ℕ) : Guarantees (Finset.Icc 1 n) (H n) := by
  have hne : ({h | Guarantees (Finset.Icc 1 n) h} : Set ℕ).Nonempty := by
    refine ⟨(Finset.Icc 1 n).card * 1 * n, guarantees_trivial _ _ ?_⟩
    intro d hd
    simp only [Finset.mem_Icc] at hd
    exact ⟨by omega, hd.2⟩
  exact Nat.sInf_mem hne

theorem guarantees_f (n : ℕ) :
    ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → Guarantees A (f n * A.sup id) := by
  have hne : ({c | ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
      Guarantees A (c * A.sup id)} : Set ℕ).Nonempty := by
    refine ⟨n, fun A hA h2 => ?_⟩
    have := guarantees_trivial A (A.sup id) (fun d hd => ⟨by have := h2 d hd; omega,
      Finset.le_sup (f := id) hd⟩)
    rwa [hA, mul_one] at this
  exact Nat.sInf_mem hne

theorem H_le {n h : ℕ} (hG : Guarantees (Finset.Icc 1 n) h) : H n ≤ h := Nat.sInf_le hG

theorem f_le {n c : ℕ}
    (hG : ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → Guarantees A (c * A.sup id)) :
    f n ≤ c := Nat.sInf_le hG

theorem two_le_P {n : ℕ} (hn : 2 ≤ n) : 2 ≤ P n :=
  (guarantees_P n).le_length (by simp [primesUpTo, Nat.prime_two]; omega)

theorem guarantees_L {n : ℕ} (hn : 1 ≤ n) :
    Guarantees (primesUpTo (12 * n)) (4 * n * L n) := by
  apply (guarantees_P (12 * n)).mono_length
  have h1 : (P (12 * n) : ℝ) / (4 * n) ≤ L n := Nat.le_ceil _
  have h2 : (0 : ℝ) < 4 * n := by positivity
  rw [div_le_iff₀ h2] at h1
  have : (P (12 * n) : ℝ) ≤ ((4 * n * L n : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem one_le_L {n : ℕ} (hn : 1 ≤ n) : 1 ≤ L n := by
  unfold L
  apply Nat.one_le_iff_ne_zero.mpr
  apply Nat.pos_iff_ne_zero.mp
  apply Nat.ceil_pos.mpr
  have := two_le_P (n := 12 * n) (by omega)
  have : (0 : ℝ) < P (12 * n) := by exact_mod_cast (show 0 < P (12 * n) by omega)
  positivity

/-! ## Inequalities (3) and (4) in analytic form -/

theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Inequality (3): `|S| ≫ s / (L log n)` for moduli in `[1, n]`. -/
theorem bounded_rows_analytic : ∃ N : ℕ, ∀ n ≥ N, ∀ D ⊆ Finset.Icc 1 n, ∀ a : ℕ → ℤ,
    (∀ d ∈ D, 0 ≤ a d ∧ a d < d) →
    (D.card : ℝ) ≤ 32 / Real.log 2 * L n * Real.log n * (rows D a (L n)).card := by
  obtain ⟨N0, hN0⟩ := primesMid_lower
  refine ⟨max N0 3, fun n hn D hD a ha => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hpm := hN0 n (le_trans (le_max_left _ _) hn)
  have hb := bounded_rows (guarantees_L (by omega)) D hD a ha
  have hbR : (D.card : ℝ) * primesMid n ≤ (7 * n + 1) * (L n * (rows D a (L n)).card) := by
    exact_mod_cast hb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn := one_le_log hn3
  have hn0 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hs0 : (0 : ℝ) ≤ D.card := by positivity
  have hX0 : (0 : ℝ) ≤ L n * (rows D a (L n)).card := by positivity
  have key : (D.card : ℝ) * (n * Real.log 2) ≤
      (32 / Real.log 2 * L n * Real.log n * (rows D a (L n)).card) * (n * Real.log 2) := by
    have e : (32 / Real.log 2 * L n * Real.log n * (rows D a (L n)).card) * (n * Real.log 2) =
        32 * n * Real.log n * (L n * (rows D a (L n)).card) := by
      field_simp
    rw [e]
    calc (D.card : ℝ) * (n * Real.log 2) ≤ D.card * (4 * Real.log n * primesMid n) :=
          mul_le_mul_of_nonneg_left hpm hs0
      _ = 4 * Real.log n * (D.card * primesMid n) := by ring
      _ ≤ 4 * Real.log n * ((7 * n + 1) * (L n * (rows D a (L n)).card)) :=
          mul_le_mul_of_nonneg_left hbR (by positivity)
      _ ≤ 32 * n * Real.log n * (L n * (rows D a (L n)).card) := by
          have : (7 * (n : ℝ) + 1) ≤ 8 * n := by linarith
          have h4 : 0 ≤ 4 * Real.log n * (L n * (rows D a (L n)).card) := by positivity
          nlinarith
  exact le_of_mul_le_mul_right key (by positivity)

/-- The constant in inequality (4). -/
noncomputable def C4 : ℝ := 4 * 160 * 149 * 20 / (19 * Real.log 2)

/-- Inequality (4): `|S| ≫ s / (L² log n)` for arbitrary distinct moduli and starts. -/
theorem general_rows_analytic : ∃ N : ℕ, ∀ n ≥ N, ∀ D : Finset ℕ, D.card ≤ n → ∀ a : ℕ → ℤ,
    (D.card : ℝ) ≤ C4 * (L n : ℝ) ^ 2 * Real.log n * (rows D a (L n)).card := by
  obtain ⟨N0, hN0⟩ := primesMid_lower
  refine ⟨max N0 40, fun n hn D hD a => ?_⟩
  have hn40 : 40 ≤ n := le_trans (le_max_right _ _) hn
  have hpm := hN0 n (le_trans (le_max_left _ _) hn)
  have hb := general_rows (guarantees_L (by omega)) hn40 D hD a
  have hbR : (D.card : ℝ) * (19 * primesMid n) ≤
      160 * ((148 * n + 1) * (20 * L n * L n * (rows D a (L n)).card)) := by
    exact_mod_cast hb
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn := one_le_log (n := n) (by omega)
  have hn0 : (40 : ℝ) ≤ n := by exact_mod_cast hn40
  have hs0 : (0 : ℝ) ≤ D.card := by positivity
  have key : (D.card : ℝ) * (19 * (n * Real.log 2)) ≤
      (C4 * (L n : ℝ) ^ 2 * Real.log n * (rows D a (L n)).card) * (19 * (n * Real.log 2)) := by
    have e : (C4 * (L n : ℝ) ^ 2 * Real.log n * (rows D a (L n)).card) * (19 * (n * Real.log 2)) =
        4 * Real.log n * (160 * (149 * n * (20 * L n * L n * (rows D a (L n)).card))) := by
      unfold C4; field_simp
    rw [e]
    calc (D.card : ℝ) * (19 * (n * Real.log 2)) ≤ D.card * (19 * (4 * Real.log n * primesMid n)) :=
          mul_le_mul_of_nonneg_left (by linarith) hs0
      _ = 4 * Real.log n * (D.card * (19 * primesMid n)) := by ring
      _ ≤ 4 * Real.log n * (160 * ((148 * n + 1) * (20 * L n * L n * (rows D a (L n)).card))) :=
          mul_le_mul_of_nonneg_left hbR (by positivity)
      _ ≤ _ := by
          have : (148 * (n : ℝ) + 1) ≤ 149 * n := by linarith
          have h4 : 0 ≤ 4 * Real.log n * (160 * (20 * L n * L n * (rows D a (L n)).card)) := by
            positivity
          nlinarith
  exact le_of_mul_le_mul_right key (by positivity)

/-! ## The main theorem -/

theorem le_ceil_mul_of_le {s r : ℕ} {X : ℝ} (h : (s : ℝ) ≤ X * r) : s ≤ ⌈X⌉₊ * r := by
  have h1 : X * r ≤ (⌈X⌉₊ : ℝ) * r := mul_le_mul_of_nonneg_right (Nat.le_ceil X) (by positivity)
  exact_mod_cast h.trans h1

/-- Length bound for `1, …, n` obtained from inequality (3) and Hall's theorem. -/
theorem guarantees_Icc_bound : ∃ N : ℕ, ∀ n ≥ N,
    Guarantees (Finset.Icc 1 n) (⌈32 / Real.log 2 * L n * Real.log n⌉₊ * L n * n) := by
  obtain ⟨N, hN⟩ := bounded_rows_analytic
  refine ⟨N, fun n hn => ?_⟩
  apply guarantees_of_rows
  · intro d hd; simp only [Finset.mem_Icc] at hd; exact ⟨by omega, hd.2⟩
  · intro D hD a ha
    exact le_ceil_mul_of_le (hN n hn D hD a ha)

/-- Multiplier bound for arbitrary moduli obtained from inequality (4) and Hall's theorem. -/
theorem guarantees_general_bound : ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℕ, A.card = n →
    (∀ a ∈ A, 2 ≤ a) → Guarantees A (⌈C4 * (L n : ℝ) ^ 2 * Real.log n⌉₊ * L n * A.sup id) := by
  obtain ⟨N, hN⟩ := general_rows_analytic
  refine ⟨N, fun n hn A hA h2 => ?_⟩
  apply guarantees_of_rows
  · intro d hd; exact ⟨by have := h2 d hd; omega, Finset.le_sup (f := id) hd⟩
  · intro D hD a _
    exact le_ceil_mul_of_le (hN n hn D (hA ▸ Finset.card_le_card hD) a)

theorem C4_pos : 0 < C4 := by
  unfold C4; have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity

/-- **Main theorem.**  With `L = ⌈P(12n)/(4n)⌉`, there are an absolute constant `C` and a
threshold `N` such that for all `n ≥ N`,
`H(n) ≤ C n L² log n` and `f(n) ≤ C L³ log n`. -/
theorem main_bounds : ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
    (H n : ℝ) ≤ C * n * (L n : ℝ) ^ 2 * Real.log n ∧
    (f n : ℝ) ≤ C * (L n : ℝ) ^ 3 * Real.log n := by
  obtain ⟨N1, hN1⟩ := guarantees_Icc_bound
  obtain ⟨N2, hN2⟩ := guarantees_general_bound
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC4 := C4_pos
  refine ⟨32 / Real.log 2 + C4 + 1, max (max N1 N2) 3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hlog := one_le_log hn3
  have hL1 : (1 : ℝ) ≤ L n := by exact_mod_cast one_le_L (by omega)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hc1 : 0 < 32 / Real.log 2 := by positivity
  constructor
  · set X := 32 / Real.log 2 * L n * Real.log n with hX
    have hH := H_le (hN1 n hn1)
    have hK : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hHR : (H n : ℝ) ≤ ⌈X⌉₊ * L n * n := by exact_mod_cast hH
    have hLlog : 1 ≤ (L n : ℝ) * Real.log n := by nlinarith
    calc (H n : ℝ) ≤ ⌈X⌉₊ * L n * n := hHR
      _ ≤ (X + 1) * L n * n := by
          apply mul_le_mul_of_nonneg_right _ hn0
          exact mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ (X + (L n : ℝ) * Real.log n) * L n * n := by
          apply mul_le_mul_of_nonneg_right _ hn0
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = (32 / Real.log 2 + 1) * n * (L n : ℝ) ^ 2 * Real.log n := by rw [hX]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hn0
          linarith
  · set X := C4 * (L n : ℝ) ^ 2 * Real.log n with hX
    have hf := f_le (hN2 n hn2)
    have hK : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hfR : (f n : ℝ) ≤ ⌈X⌉₊ * L n := by
      rw [← hX] at hf; exact_mod_cast hf
    have hLlog : 1 ≤ (L n : ℝ) ^ 2 * Real.log n := by nlinarith
    calc (f n : ℝ) ≤ ⌈X⌉₊ * L n := hfR
      _ ≤ (X + 1) * L n := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ (X + (L n : ℝ) ^ 2 * Real.log n) * L n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = (C4 + 1) * (L n : ℝ) ^ 3 * Real.log n := by rw [hX]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith

/-! ## Elementary comparisons between `P`, `H` and `f` -/

theorem P_le_H (n : ℕ) : P n ≤ H n := by
  apply Nat.sInf_le
  apply (guarantees_H n).mono_set
  intro p hp
  simp only [primesUpTo, Finset.mem_filter] at hp
  exact hp.1

theorem n_le_H (n : ℕ) : n ≤ H n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · exact (guarantees_H n).le_length (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)

/-- `P(n) ≥ n/2`, from Bertrand's postulate. -/
theorem half_le_P {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) / 2 ≤ P n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpP : p ≤ P n := (guarantees_P n).le_length (by
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩)
  have : n ≤ 2 * P n := by omega
  have : (n : ℝ) ≤ 2 * P n := by exact_mod_cast this
  linarith

theorem sup_Icc_two (n : ℕ) (hn : 2 ≤ n) : (Finset.Icc 2 n).sup id = n := by
  apply le_antisymm
  · exact Finset.sup_le (fun b hb => (Finset.mem_Icc.mp hb).2)
  · exact Finset.le_sup (f := id) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)

theorem one_le_f {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f n := by
  have hG := guarantees_f n (Finset.Icc 2 (n + 1)) (by simp) (fun a ha => (Finset.mem_Icc.mp ha).1)
  have := hG.le_length (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rcases Nat.eq_zero_or_pos (f n) with h | h
  · rw [h, zero_mul] at this; omega
  · exact h

/-- `H(n) ≤ n f(n-1)`: take `2, …, n` in the definition of `f` and use a spare point for the
modulus one. -/
theorem H_le_mul_f {n : ℕ} (hn : 2 ≤ n) : H n ≤ n * f (n - 1) := by
  classical
  have hA := guarantees_f (n - 1) (Finset.Icc 2 n) (by rw [Nat.card_Icc]; omega)
    (fun a ha => (Finset.mem_Icc.mp ha).1)
  rw [sup_Icc_two n hn] at hA
  have hf1 : 1 ≤ f (n - 1) := one_le_f (by omega)
  apply H_le
  rw [mul_comm]
  intro X
  obtain ⟨g, hginj, hg⟩ := hA X
  set h := f (n - 1) * n with hh
  have hhn : n ≤ h := by rw [hh]; nlinarith
  -- a spare point
  have hcard : ((Finset.Icc 2 n).image g).card < (Finset.Ico X (X + h)).card := by
    calc ((Finset.Icc 2 n).image g).card ≤ (Finset.Icc 2 n).card := Finset.card_image_le
      _ < (Finset.Ico X (X + h)).card := by simp; omega
  obtain ⟨y, hy, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨fun a => if a = 1 then y else g a, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    simp only at hab
    by_cases h1 : a = 1 <;> by_cases h2 : b = 1
    · rw [h1, h2]
    · simp only [h1, h2, ↓reduceIte] at hab
      exact absurd (Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨by omega, hb.2⟩, hab.symm⟩) hyn
    · simp only [h1, h2, ↓reduceIte] at hab
      exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨by omega, ha.2⟩, hab⟩) hyn
    · simp only [h1, h2, ↓reduceIte] at hab
      exact hginj (by simp only [Finset.coe_Icc, Set.mem_Icc]; omega)
        (by simp only [Finset.coe_Icc, Set.mem_Icc]; omega) hab
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    by_cases h1 : a = 1
    · simp only [h1, ↓reduceIte, Finset.mem_Ico] at hy ⊢
      exact ⟨hy.1, hy.2, by simp⟩
    · simp only [h1, ↓reduceIte]
      exact hg a (Finset.mem_Icc.mpr ⟨by omega, ha.2⟩)

/-! ## The equivalence of the three subpower statements -/

/-- `F(n) = n^{1+o(1)}`. -/
def NearLinear (F : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ (1 - ε) ≤ F n ∧ (F n : ℝ) ≤ (n : ℝ) ^ (1 + ε)

/-- `F(n) = n^{o(1)}`. -/
def Subpower (F : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ (-ε) ≤ F n ∧ (F n : ℝ) ≤ (n : ℝ) ^ ε

theorem eventually_mul_rpow_log_le (K a δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, K * (n : ℝ) ^ a * Real.log n ≤ (n : ℝ) ^ (a + δ) := by
  have hlo := (isLittleO_log_rpow_atTop hδ).bound (show (0 : ℝ) < 1 / (|K| + 1) by positivity)
  have hreal : ∀ᶠ x : ℝ in Filter.atTop, K * x ^ a * Real.log x ≤ x ^ (a + δ) := by
    filter_upwards [hlo, Filter.eventually_gt_atTop 0] with x hx hx0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 δ)] at hx
    have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
    have hK1 : 0 < |K| + 1 := by positivity
    calc K * x ^ a * Real.log x ≤ |K| * x ^ a * |Real.log x| := by
          have h1 : K * Real.log x ≤ |K| * |Real.log x| := by
            rw [← abs_mul]; exact le_abs_self _
          nlinarith
      _ ≤ |K| * x ^ a * (1 / (|K| + 1) * x ^ δ) := by
          apply mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ x ^ a * x ^ δ := by
          have : |K| * (1 / (|K| + 1)) ≤ 1 := by
            rw [mul_one_div, div_le_one hK1]; linarith
          have hxd : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
          calc |K| * x ^ a * (1 / (|K| + 1) * x ^ δ) = (|K| * (1 / (|K| + 1))) * (x ^ a * x ^ δ) := by
                ring
            _ ≤ 1 * (x ^ a * x ^ δ) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = _ := one_mul _
      _ = x ^ (a + δ) := (Real.rpow_add hx0 a δ).symm
  exact tendsto_natCast_atTop_atTop.eventually hreal

theorem eventually_two_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ ε :=
  tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hε).eventually_ge_atTop 2)

theorem rpow_one_sub_le_half {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (h2 : (2 : ℝ) ≤ (n : ℝ) ^ ε) :
    (n : ℝ) ^ (1 - ε) ≤ n / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_sub hn0, Real.rpow_one, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

theorem rpow_one_sub_le_self {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 ≤ ε) :
    (n : ℝ) ^ (1 - ε) ≤ n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = n := Real.rpow_one _

/-- If `P(12n) ≤ (12n)^{1+δ}` with `0 < δ ≤ 1`, then `L(n) ≤ 48 n^δ`. -/
theorem L_le_of_P_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : (P (12 * n) : ℝ) ≤ ((12 * n : ℕ) : ℝ) ^ (1 + δ)) :
    (L n : ℝ) ≤ 48 * (n : ℝ) ^ δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : (L n : ℝ) < (P (12 * n) : ℝ) / (4 * n) + 1 := Nat.ceil_lt_add_one (by positivity)
  have e12 : ((12 * n : ℕ) : ℝ) ^ (1 + δ) = 12 * n * ((12 : ℝ) ^ δ * (n : ℝ) ^ δ) := by
    push_cast
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow (by norm_num) hn0.le]
  have h12 : (12 : ℝ) ^ δ ≤ 12 := by
    calc (12 : ℝ) ^ δ ≤ (12 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 12 := Real.rpow_one _
  have hnδ : 1 ≤ (n : ℝ) ^ δ := Real.one_le_rpow h1n hδ0.le
  rw [e12] at hP
  have h4 : (P (12 * n) : ℝ) / (4 * n) ≤ 3 * ((12 : ℝ) ^ δ * (n : ℝ) ^ δ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have : (12 : ℝ) ^ δ * (n : ℝ) ^ δ ≤ 12 * (n : ℝ) ^ δ :=
    mul_le_mul_of_nonneg_right h12 (by positivity)
  linarith

theorem rpow_pow_eq (x δ : ℝ) (hx : 0 ≤ x) (k : ℕ) : (x ^ δ) ^ k = x ^ ((k : ℝ) * δ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

theorem eventually_shift12 {Q : ℕ → Prop} (h : ∀ᶠ m in Filter.atTop, Q m) :
    ∀ᶠ n in Filter.atTop, Q (12 * n) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn => hN _ (by omega)⟩

/-- A bound on `P(12n)` of the form `(12n)^{1+δ}` gives `H(n) ≤ n^{1+3δ}` eventually. -/
theorem H_upper_of_P_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : ∀ᶠ n : ℕ in Filter.atTop, (P (12 * n) : ℝ) ≤ ((12 * n : ℕ) : ℝ) ^ (1 + δ)) :
    ∀ᶠ n : ℕ in Filter.atTop, (H n : ℝ) ≤ (n : ℝ) ^ (1 + 3 * δ) ∧
      (f n : ℝ) ≤ (n : ℝ) ^ (4 * δ) := by
  obtain ⟨C, N, hCN⟩ := main_bounds
  filter_upwards [hP, Filter.eventually_ge_atTop (max N 1),
    eventually_mul_rpow_log_le (C * 48 ^ 2) (1 + 2 * δ) δ hδ0,
    eventually_mul_rpow_log_le (C * 48 ^ 3) (3 * δ) δ hδ0] with n hPn hn hlog1 hlog2
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg h1n
  obtain ⟨hH, hf⟩ := hCN n hnN
  have hLb := L_le_of_P_le hn1 hδ0 hδ1 hPn
  have hL0 : (0 : ℝ) ≤ L n := by positivity
  have hC0 : 0 ≤ C := by
    have h1 : (1 : ℝ) ≤ L n := by exact_mod_cast one_le_L hn1
    have := one_le_f hn1
    have hf1 : (1 : ℝ) ≤ f n := by exact_mod_cast this
    by_contra hc
    have hc : C < 0 := not_le.mp hc
    have : C * (L n : ℝ) ^ 3 * Real.log n ≤ 0 := by
      have : 0 ≤ (L n : ℝ) ^ 3 * Real.log n := by positivity
      nlinarith
    linarith
  have hnδ0 : 0 ≤ (n : ℝ) ^ δ := by positivity
  constructor
  · calc (H n : ℝ) ≤ C * n * (L n : ℝ) ^ 2 * Real.log n := hH
      _ ≤ C * n * (48 * (n : ℝ) ^ δ) ^ 2 * Real.log n := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ hL0 hLb 2
      _ = C * 48 ^ 2 * (n : ℝ) ^ (1 + 2 * δ) * Real.log n := by
          rw [mul_pow, rpow_pow_eq _ _ hn0.le 2, Real.rpow_add hn0, Real.rpow_one]
          push_cast; ring
      _ ≤ (n : ℝ) ^ (1 + 2 * δ + δ) := hlog1
      _ = (n : ℝ) ^ (1 + 3 * δ) := by ring_nf
  · calc (f n : ℝ) ≤ C * (L n : ℝ) ^ 3 * Real.log n := hf
      _ ≤ C * (48 * (n : ℝ) ^ δ) ^ 3 * Real.log n := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          apply mul_le_mul_of_nonneg_left _ hC0
          exact pow_le_pow_left₀ hL0 hLb 3
      _ = C * 48 ^ 3 * (n : ℝ) ^ (3 * δ) * Real.log n := by
          rw [mul_pow, rpow_pow_eq _ _ hn0.le 3]
          push_cast; ring
      _ ≤ (n : ℝ) ^ (3 * δ + δ) := hlog2
      _ = (n : ℝ) ^ (4 * δ) := by ring_nf

theorem H_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 - ε) ≤ H n := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  calc (n : ℝ) ^ (1 - ε) ≤ n := rpow_one_sub_le_self hn hε.le
    _ ≤ H n := by exact_mod_cast n_le_H n

theorem rpow_mono_exp {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) :
    (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

/-- `P(n) = n^{1+o(1)}` if and only if `H(n) = n^{1+o(1)}`. -/
theorem nearLinear_P_iff_nearLinear_H : NearLinear P ↔ NearLinear H := by
  constructor
  · intro hP ε hε
    set δ := min ε 1 / 3 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by have := min_le_right ε 1; linarith
    have hδε : 3 * δ ≤ ε := by have := min_le_left ε 1; linarith
    have hP12 := eventually_shift12 (Q := fun m => (P m : ℝ) ≤ (m : ℝ) ^ (1 + δ))
      ((hP δ hδ0).mono fun m hm => hm.2)
    filter_upwards [H_lower hε, H_upper_of_P_upper hδ0 hδ1 hP12,
      Filter.eventually_ge_atTop 1] with n h1 h2 hn
    exact ⟨h1, h2.1.trans (rpow_mono_exp hn (by linarith))⟩
  · intro hH ε hε
    filter_upwards [hH ε hε, eventually_two_le_rpow hε, Filter.eventually_ge_atTop 2]
      with n h1 h2 hn
    refine ⟨(rpow_one_sub_le_half (by omega) h2).trans (half_le_P hn), ?_⟩
    exact le_trans (by exact_mod_cast P_le_H n) h1.2

/-- `H(n) = n^{1+o(1)}` if and only if `f(n) = n^{o(1)}`. -/
theorem nearLinear_H_iff_subpower_f : NearLinear H ↔ Subpower f := by
  constructor
  · intro hH ε hε
    set δ := min ε 1 / 4 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by have := min_le_right ε 1; linarith
    have hδε : 4 * δ ≤ ε := by have := min_le_left ε 1; linarith
    have hP12 := eventually_shift12 (Q := fun m => (P m : ℝ) ≤ (m : ℝ) ^ (1 + δ))
      ((hH δ hδ0).mono fun m hm => le_trans (by exact_mod_cast P_le_H m) hm.2)
    filter_upwards [H_upper_of_P_upper hδ0 hδ1 hP12, Filter.eventually_ge_atTop 1] with n h2 hn
    refine ⟨?_, h2.2.trans (rpow_mono_exp hn hδε)⟩
    calc (n : ℝ) ^ (-ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
      _ ≤ f n := by exact_mod_cast one_le_f hn
  · intro hf ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf ε hε)
    filter_upwards [H_lower hε, Filter.eventually_ge_atTop (N + 2)] with n h1 hn
    refine ⟨h1, ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hf' := (hN (n - 1) (by omega)).2
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hmono : ((n - 1 : ℕ) : ℝ) ^ ε ≤ (n : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hcast hε.le
    calc (H n : ℝ) ≤ n * f (n - 1) := by exact_mod_cast H_le_mul_f (by omega)
      _ ≤ n * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left (hf'.trans hmono) hn0.le
      _ = (n : ℝ) ^ (1 + ε) := by rw [Real.rpow_add hn0, Real.rpow_one]

/-- **Equivalence.**  The three statements `P(n) = n^{1+o(1)}`, `H(n) = n^{1+o(1)}` and
`f(n) = n^{o(1)}` are equivalent. -/
theorem equivalence :
    (NearLinear P ↔ NearLinear H) ∧ (NearLinear H ↔ Subpower f) ∧
      (NearLinear P ↔ Subpower f) :=
  ⟨nearLinear_P_iff_nearLinear_H, nearLinear_H_iff_subpower_f,
    nearLinear_P_iff_nearLinear_H.trans nearLinear_H_iff_subpower_f⟩


end Erdos711DistinctMultiples
