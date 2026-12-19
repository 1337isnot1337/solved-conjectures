import Conjectures.Erdos1188CoveringSystems.Combinatorics
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Choose.Basic

/-!
# Building the data of the construction for one `x`

Fix `h ≥ 100` and an integer `u ≥ 1` (in the application
`u = ⌊log₂ x⌋ / (2h²)`).  With `A = hu` and `B = h²u` the thresholds of the
written proof are powers of two:

* `y = 2^{2u}` (`x^{η²}`), `Ts = 2^A` (`x^{η/2}`), word blocks of `b = 2A`
  bits (`η log₂ x`), `J = h - 2` blocks;
* main moduli `n ∈ [2^{2B-A}, x]` (`[x^{1-η/2}, x]`) whose prime factors are
  at most `Z = 2^{B-10A}` (`x^{1/2-5η}`), whose largest prime exceeds
  `V = 2^{8A}` (`x^{4η}`), whose `y`-smooth part is at most `Ts`, and whose
  rough part is squarefree;
* auxiliary moduli at most `Dmax · Tdiv = 2^{B-2A} 2^B` (`x^{1-η}`).

`build` produces a `Data x` record from these choices and records the loss:
the number of eligible integers is at most `G (M + x/V) + M + Bad +
(h-1) ⌊x / 2^b⌋` with `Bad · 2^σ ≤ x`, where `M = 2^{bJ}` is the size of a
group and `σ = (2A - 2h³)/J` is the surplus of the binary rows.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset

/-! ### Smooth parts -/

/-- The `v`-smooth part of `n`: the product of its prime powers `p^e` with
`p ≤ v`. -/
def smoothPart (v n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (· ≤ v), p ^ n.factorization p

theorem smoothPart_pos (v n : ℕ) : 0 < smoothPart v n :=
  prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos _

theorem prime_le_of_dvd_smoothPart {v n q : ℕ} (hq : q.Prime) (h : q ∣ smoothPart v n) : q ≤ v := by
  unfold smoothPart at h
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  have hp' := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
  have := (Nat.prime_dvd_prime_iff_eq hq hp').1 (hq.dvd_of_dvd_pow hqp)
  subst this
  exact (mem_filter.1 hp).2

theorem prod_primeFactors_pow (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn

theorem smoothPart_eq_self {v n : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, p ≤ v) :
    smoothPart v n = n := by
  unfold smoothPart
  rw [filter_true_of_mem h]
  exact prod_primeFactors_pow n hn

theorem decomp_smooth {v n : ℕ} (hn : n ≠ 0)
    (hsq : ∀ p ∈ n.primeFactors, v < p → ¬ p ^ 2 ∣ n) :
    n = smoothPart v n * ∏ p ∈ n.primeFactors.filter (v < ·), p := by
  have h1 : ∏ p ∈ n.primeFactors.filter (v < ·), p =
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ v), p ^ n.factorization p := by
    have hfe : n.primeFactors.filter (v < ·) = n.primeFactors.filter (fun p => ¬ p ≤ v) := by
      ext p; simp
    rw [hfe]
    apply prod_congr rfl
    intro p hp
    obtain ⟨hpf, hpv⟩ := mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have h1 : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hn).1 (Nat.dvd_of_mem_primeFactors hpf)
    have h2 : n.factorization p < 2 := by
      by_contra h
      push Not at h
      exact hsq p hpf (by omega) ((hpp.pow_dvd_iff_le_factorization hn).2 h)
    have : n.factorization p = 1 := by omega
    rw [this, pow_one]
  rw [h1, smoothPart, prod_filter_mul_prod_filter_not, prod_primeFactors_pow n hn]

theorem smoothPart_dvd_W {y Ts n : ℕ} (hle : smoothPart y n ≤ Ts) : smoothPart y n ∣ W y Ts :=
  dvd_W_of_smooth (smoothPart_pos y n).ne' hle fun _ hq hqd => prime_le_of_dvd_smoothPart hq hqd

/-! ### Divisor supply -/

/-- Products of `j` distinct primes at most `y`. -/
def divSupply (y j : ℕ) : Finset ℕ := ((Nat.primesLE y).powersetCard j).image fun A => ∏ p ∈ A, p

theorem card_divSupply (y j : ℕ) : (divSupply y j).card = (Nat.primesLE y).card.choose j := by
  unfold divSupply
  rw [card_image_of_injOn, card_powersetCard]
  intro A hA A' hA' he
  rw [mem_coe, mem_powersetCard] at hA hA'
  have hp : ∀ p ∈ A, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hA.1 hp)
  have hp' : ∀ p ∈ A', p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hA'.1 hp)
  simp only at he
  rw [← Nat.primeFactors_prod hp, ← Nat.primeFactors_prod hp', he]

theorem divSupply_dvd {y Ts j d : ℕ} (hyT : y ≤ Ts) (hd : d ∈ divSupply y j) : d ∣ W y Ts := by
  unfold divSupply at hd
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hd
  obtain ⟨hAs, -⟩ := mem_powersetCard.1 hA
  unfold W
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ hAs)
  apply prod_dvd_prod_of_dvd
  intro p hp
  have hpp := Nat.prime_of_mem_primesLE (hAs hp)
  have hpy := Nat.le_of_mem_primesLE (hAs hp)
  apply dvd_pow_self
  have : 1 ≤ Nat.log p Ts := Nat.le_log_of_pow_le hpp.one_lt (by simpa using hpy.trans hyT)
  omega

theorem divSupply_le {y j d : ℕ} (hd : d ∈ divSupply y j) : d ≤ y ^ j := by
  unfold divSupply at hd
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hd
  obtain ⟨hAs, hAc⟩ := mem_powersetCard.1 hA
  rw [← hAc]
  exact prod_le_pow_card _ _ _ fun p hp => Nat.le_of_mem_primesLE (hAs hp)

/-! ### Selector primes -/

theorem bertrand_pow (e : ℕ) : ∃ p, p.Prime ∧ 2 ^ e < p ∧ p ≤ 2 ^ (e + 1) := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ e) (pow_ne_zero _ two_ne_zero)
  exact ⟨p, hp, h1, by rw [pow_succ]; linarith⟩

/-- A prime in `(2^e, 2^{e+1}]`. -/
noncomputable def bprime (e : ℕ) : ℕ := Classical.choose (bertrand_pow e)

theorem bprime_spec (e : ℕ) : (bprime e).Prime ∧ 2 ^ e < bprime e ∧ bprime e ≤ 2 ^ (e + 1) :=
  Classical.choose_spec (bertrand_pow e)

/-! ### Eligibility -/

/-- Eligible main moduli for parameters `h, u` and bound `x`. -/
def Elig (h u x n : ℕ) : Prop :=
  2 ^ (2 * (h * h * u) - h * u) ≤ n ∧ n ≤ x ∧
  (∀ p ∈ n.primeFactors, p ≤ 2 ^ (h * h * u - 10 * (h * u))) ∧
  (∀ p ∈ n.primeFactors, 2 ^ (2 * u) < p → ¬ p ^ 2 ∣ n) ∧
  smoothPart (2 ^ (2 * u)) n ≤ 2 ^ (h * u) ∧
  (∃ p ∈ n.primeFactors, 2 ^ (8 * (h * u)) < p)

open Classical in
/-- The eligible integers up to `x`. -/
noncomputable def E0 (h u x : ℕ) : Finset ℕ := (Icc 1 x).filter (Elig h u x)

theorem card_multiples_le (x p : ℕ) : ((Icc 1 x).filter (p ∣ ·)).card ≤ x / p := by
  have := Nat.card_multiples' x p
  rw [← this]
  apply card_le_card
  intro k hk
  simp only [mem_filter, mem_Icc] at hk
  simp only [mem_filter, mem_range]
  omega

/-- The largest prime factor (`0` for `1`). -/
def keyOf (n : ℕ) : ℕ := n.primeFactors.sup id

theorem keyOf_mem {n : ℕ} (h : n.primeFactors.Nonempty) : keyOf n ∈ n.primeFactors := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup n.primeFactors h id
  unfold keyOf; rw [he]; exact hi

theorem le_keyOf {n p : ℕ} (h : p ∈ n.primeFactors) : p ≤ keyOf n :=
  Finset.le_sup (f := id) h

theorem log_sum_ge (P : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, p ≤ 2 ^ (∑ p ∈ P, (Nat.log 2 p + 1)) := by
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun p _ => ?_)
  exact (Nat.lt_pow_succ_log_self (by norm_num) p).le

set_option maxHeartbeats 1000000 in
/-- **Building the data.**  For `h ≥ 100`, `u ≥ h²`, `u = ⌊log₂ x⌋/(2h²)`, and an
adequate divisor supply, there is `Data x` with `J = h - 2`, `b = 2hu`, such
that the eligible integers are almost all used in groups. -/
theorem build (h u x : ℕ) (hh : 100 ≤ h) (hu : h * h ≤ u) (hx : 1 ≤ x)
    (hux : u = Nat.log 2 x / (2 * (h * h)))
    (hdiv : 2 ^ (h * h * u - 2 * (h * u)) ≤ (Nat.primesLE (2 ^ (2 * u))).card.choose (h * h / 2)) :
    ∃ D : Data x, D.J = h - 2 ∧ D.b = 2 * (h * u) ∧
      ∃ Bad : ℕ, Bad * 2 ^ ((2 * (h * u) - 2 * (h * h * h)) / (h - 2)) ≤ x ∧
        (E0 h u x).card ≤ D.G * (2 ^ (2 * (h * u) * (h - 2)) + x / 2 ^ (8 * (h * u))) +
          2 ^ (2 * (h * u) * (h - 2)) + Bad + (h - 1) * (x / 2 ^ (2 * (h * u))) := by
  classical
  -- abbreviations
  set A := h * u with hAdef
  set B := h * h * u with hBdef
  set J := h - 2 with hJdef
  set b := 2 * A with hbdef
  set y := 2 ^ (2 * u) with hydef
  set M := 2 ^ (b * J) with hMdef
  set V := 2 ^ (8 * A) with hVdef
  set σ0 := (2 * A - 2 * (h * h * h)) / J with hσdef
  have hu1 : 1 ≤ u := le_trans (by nlinarith) hu
  have hBA : B = h * A := by rw [hBdef, hAdef]; ring
  have hB100 : 100 * A ≤ B := by rw [hBA]; exact Nat.mul_le_mul_right _ hh
  have hA100 : 100 * u ≤ A := by rw [hAdef]; exact Nat.mul_le_mul_right _ hh
  have hJpos : 0 < J := by omega
  have hJb : J * b = 2 * B - 4 * A := by
    rw [hBA, hbdef, hJdef]
    have : 2 ≤ h := by omega
    zify [this, (by nlinarith : 4 * A ≤ 2 * (h * A))]
    ring
  have hbJ : b * J = 2 * B - 4 * A := by rw [mul_comm]; exact hJb
  have hAh3 : h * h * h ≤ A := by rw [hAdef]; nlinarith
  have hσ : J * σ0 ≤ 2 * A - 2 * (h * h * h) := Nat.mul_div_le _ _
  have hJh : (J + 1) * (2 * (h * h)) ≤ 2 * (h * h * h) := by
    have : J + 1 ≤ h := by omega
    nlinarith
  -- size of x
  have hlogx : Nat.log 2 x < 2 * (h * h) * (u + 1) := by
    rw [hux]
    have := Nat.lt_div_mul_add (a := Nat.log 2 x) (b := 2 * (h * h)) (by positivity)
    calc Nat.log 2 x < _ := this
      _ = _ := by ring
  have hxlt : x < 2 ^ (2 * B + 2 * (h * h)) := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have h2 : 2 * (h * h) * (u + 1) = 2 * B + 2 * (h * h) := by rw [hBdef]; ring
    calc x < 2 ^ (Nat.log 2 x).succ := h1
      _ ≤ 2 ^ (2 * B + 2 * (h * h)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hxge : 2 ^ (2 * B) ≤ x := by
    have h1 := Nat.pow_log_le_self 2 (by omega : x ≠ 0)
    have h2 : 2 * B ≤ Nat.log 2 x := by
      rw [hBdef, hux]
      calc 2 * (h * h * (Nat.log 2 x / (2 * (h * h))))
          = Nat.log 2 x / (2 * (h * h)) * (2 * (h * h)) := by ring
        _ ≤ Nat.log 2 x := Nat.div_mul_le_self _ _
    exact le_trans (Nat.pow_le_pow_right (by norm_num) h2) h1
  have hhA : 2 * (h * h) ≤ A := by rw [hAdef]; nlinarith
  have hAh : h ≤ A := by rw [hAdef]; nlinarith
  -- selector primes
  let q0 := bprime (5 * A)
  have hq0 := bprime_spec (5 * A)
  let q : Fin J → ℕ := fun i => bprime (b + i)
  have hqs : ∀ i : Fin J, (q i).Prime ∧ 2 ^ (b + i) < q i ∧ q i ≤ 2 ^ (b + i + 1) :=
    fun i => bprime_spec (b + i)
  have hqle : ∀ i : Fin J, q i ≤ 2 ^ (b + J) := fun i =>
    (hqs i).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by have := i.isLt; omega))
  have hqge : ∀ i : Fin J, 2 ^ b < q i := fun i =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) (hqs i).2.1
  have hqq0 : ∀ i : Fin J, q i < q0 := by
    intro i
    have : 2 ^ (b + J) ≤ 2 ^ (5 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt ((hqle i).trans this) hq0.2.1
  have hqinj : Function.Injective q := by
    intro i i' he
    by_contra hne
    have hne' : (i : ℕ) ≠ i' := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have h1 := (hqs i).2.2
      have h2 := (hqs i').2.1
      have : 2 ^ (b + i + 1) ≤ 2 ^ (b + i') := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [q] at he h1 h2
      omega
    · have h1 := (hqs i').2.2
      have h2 := (hqs i).2.1
      have : 2 ^ (b + i' + 1) ≤ 2 ^ (b + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [q] at he h1 h2
      omega
  have hyb : y ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  let Qset : Finset ℕ := insert q0 (univ.image q)
  -- rough primes and rows
  let Z := 2 ^ (B - 10 * A)
  let R : Finset ℕ := ((Icc (y + 1) Z).filter Nat.Prime) \ Qset
  let a : ℕ → ℕ := fun p => (Nat.log 2 p - 1) / J
  let E1 := (E0 h u x).filter (fun n => ∀ q' ∈ Qset, ¬ q' ∣ n)
  let P : ℕ → Finset ℕ := fun n => n.primeFactors.filter (y < ·)
  let rows : ℕ → Finset (ℕ × ℕ) := fun n => (P n).biUnion fun p => (range (a p)).image fun j => (p, j)
  let S : Finset (ℕ × ℕ) := R.biUnion fun p => (range (a p)).image fun j => (p, j)
  -- facts on eligible integers
  have helig : ∀ n ∈ E1, (2 ^ (2 * B - A) ≤ n ∧ n ≤ x ∧
      (∀ p ∈ n.primeFactors, p ≤ Z) ∧ (∀ p ∈ n.primeFactors, y < p → ¬ p ^ 2 ∣ n) ∧
      smoothPart y n ≤ 2 ^ A ∧ (∃ p ∈ n.primeFactors, V < p)) ∧ ∀ q' ∈ Qset, ¬ q' ∣ n := by
    intro n hn
    simp only [E1, E0, mem_filter, mem_Icc] at hn
    exact ⟨hn.1.2, hn.2⟩
  have hn0 : ∀ n ∈ E1, n ≠ 0 := by
    intro n hn
    have := (helig n hn).1.1
    have : 0 < 2 ^ (2 * B - A) := by positivity
    omega
  have hPR : ∀ n ∈ E1, P n ⊆ R := by
    intro n hn p hp
    obtain ⟨hpf, hpy⟩ := mem_filter.1 hp
    obtain ⟨⟨-, -, hZ, -⟩, hQ⟩ := helig n hn
    simp only [R, mem_sdiff, mem_filter, mem_Icc]
    refine ⟨⟨⟨by omega, hZ p hpf⟩, Nat.prime_of_mem_primeFactors hpf⟩, fun hq => ?_⟩
    exact hQ p hq (Nat.dvd_of_mem_primeFactors hpf)
  have hdec : ∀ n ∈ E1, n = smoothPart y n * ∏ p ∈ P n, p := fun n hn =>
    decomp_smooth (hn0 n hn) (helig n hn).1.2.2.2.1
  have hsle : ∀ n ∈ E1, smoothPart y n ≤ 2 ^ A := fun n hn => (helig n hn).1.2.2.2.2.1
  have hkeyP : ∀ n ∈ E1, keyOf n ∈ P n ∧ V < keyOf n := by
    intro n hn
    obtain ⟨p, hp, hpV⟩ := (helig n hn).1.2.2.2.2.2
    have hk := keyOf_mem ⟨p, hp⟩
    have hle := le_keyOf hp
    have : y < V := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact ⟨mem_filter.2 ⟨hk, by omega⟩, by omega⟩
  -- row counts
  have hrowscard : ∀ n ∈ E1, (rows n).card = ∑ p ∈ P n, a p := by
    intro n hn
    simp only [rows]
    rw [card_biUnion]
    · apply sum_congr rfl
      intro p _
      rw [card_image_of_injective _ (fun j j' h => by simpa using h), card_range]
    · intro p _ p' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro r hr hr'
      obtain ⟨j, -, rfl⟩ := mem_image.1 hr
      obtain ⟨j', -, he⟩ := mem_image.1 hr'
      exact hne (congrArg Prod.fst he).symm
  have hrowsS : ∀ n ∈ E1, rows n ⊆ S := by
    intro n hn r hr
    simp only [rows, S, mem_biUnion] at hr ⊢
    obtain ⟨p, hp, hr⟩ := hr
    exact ⟨p, hPR n hn hp, hr⟩
  have hcnt : ∀ n ∈ E1, b + σ0 ≤ (rows n).card := by
    intro n hn
    rw [hrowscard n hn]
    have hPp : ∀ p ∈ P n, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
    -- the rough product is large
    have hprodlb : 2 ^ (2 * B - 2 * A) ≤ ∏ p ∈ P n, p := by
      have h1 := (helig n hn).1.1
      have h2 := hsle n hn
      have h3 := hdec n hn
      have h4 : 2 ^ (2 * B - A) = 2 ^ (2 * B - 2 * A) * 2 ^ A := by
        rw [← pow_add]; congr 1; omega
      by_contra hcon
      push Not at hcon
      have : smoothPart y n * ∏ p ∈ P n, p < 2 ^ A * 2 ^ (2 * B - 2 * A) := by
        calc smoothPart y n * ∏ p ∈ P n, p ≤ 2 ^ A * ∏ p ∈ P n, p := Nat.mul_le_mul_right _ h2
          _ < 2 ^ A * 2 ^ (2 * B - 2 * A) := Nat.mul_lt_mul_of_pos_left hcon (by positivity)
      rw [mul_comm (2 ^ A)] at this
      omega
    have hsum1 : 2 * B - 2 * A ≤ ∑ p ∈ P n, (Nat.log 2 p + 1) := by
      have := hprodlb.trans (log_sum_ge (P n) hPp)
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    -- few rough primes
    have hPcard : (P n).card < 2 * (h * h) := by
      have h1 : y ^ (P n).card ≤ ∏ p ∈ P n, p :=
        pow_card_le_prod _ _ _ fun p hp => (mem_filter.1 hp).2.le
      have h2 : ∏ p ∈ P n, p ≤ n := by
        conv_rhs => rw [hdec n hn]
        exact Nat.le_mul_of_pos_left _ (smoothPart_pos _ _)
      have h3 := (helig n hn).1.2.1
      have h4 : y ^ (P n).card < 2 ^ (2 * B + 2 * (h * h)) := by omega
      rw [hydef, ← pow_mul] at h4
      have h5 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
      have h6 : 2 * B + 2 * (h * h) ≤ 2 * u * (2 * (h * h)) := by
        rw [hBdef]; nlinarith
      by_contra hc
      push Not at hc
      have : 2 * u * (2 * (h * h)) ≤ 2 * u * (P n).card := Nat.mul_le_mul_left _ hc
      omega
    have hsum2 : ∑ p ∈ P n, Nat.log 2 p ≤ J * ∑ p ∈ P n, a p + J * (P n).card := by
      rw [mul_sum, show J * (P n).card = ∑ _p ∈ P n, J by rw [sum_const, smul_eq_mul, mul_comm],
        ← sum_add_distrib]
      apply sum_le_sum
      intro p _
      have := Nat.lt_div_mul_add (a := Nat.log 2 p - 1) (b := J) hJpos
      simp only [a]
      have : (Nat.log 2 p - 1) / J * J = J * ((Nat.log 2 p - 1) / J) := mul_comm _ _
      omega
    have hsum3 : ∑ p ∈ P n, (Nat.log 2 p + 1) = ∑ p ∈ P n, Nat.log 2 p + (P n).card := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    have hmain : J * (b + σ0) ≤ J * ∑ p ∈ P n, a p := by
      have : (J + 1) * (P n).card ≤ (J + 1) * (2 * (h * h)) := Nat.mul_le_mul_left _ hPcard.le
      have e1 : J * (b + σ0) = J * b + J * σ0 := by ring
      have e2 : (J + 1) * (P n).card = J * (P n).card + (P n).card := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmain hJpos
  -- choose the rows
  obtain ⟨ρ', hρ'⟩ := exists_good_rows S b E1 rows hrowsS σ0 hcnt
  let badP : ℕ → Prop := fun n => ∃ v : Fin b → ZMod 2, v ≠ 0 ∧ ∀ r ∈ rows n, dot (ρ' r) v = 0
  let E := E1.filter (fun n => ¬ badP n)
  have hEsplit : E1.card = E.card + (E1.filter badP).card := by
    rw [add_comm]; exact (card_filter_add_card_filter_not _).symm
  have hEsub : E ⊆ E1 := filter_subset _ _
  -- grouping
  have hfib : ∀ p, (E.filter (fun n => keyOf n = p)).card ≤ x / V := by
    intro p
    by_cases hp : V < p
    · calc (E.filter (fun n => keyOf n = p)).card ≤ ((Icc 1 x).filter (p ∣ ·)).card := by
            apply card_le_card
            intro n hn
            obtain ⟨hnE, hk⟩ := mem_filter.1 hn
            have hnE1 := hEsub hnE
            have hnx := (helig n hnE1).1.2.1
            have hkP := (hkeyP n hnE1).1
            simp only [mem_filter, mem_Icc]
            refine ⟨⟨Nat.pos_of_ne_zero (hn0 n hnE1), hnx⟩, ?_⟩
            rw [← hk]
            exact Nat.dvd_of_mem_primeFactors (mem_filter.1 hkP).1
        _ ≤ x / p := card_multiples_le x p
        _ ≤ x / V := Nat.div_le_div_left hp.le (by positivity)
    · have : E.filter (fun n => keyOf n = p) = ∅ := by
        apply filter_false_of_mem
        intro n hn hk
        have := (hkeyP n (hEsub hn)).2
        omega
      rw [this]; simp
  have hM : 0 < M := by positivity
  obtain ⟨G, grp, hg1, hg2, hg3⟩ := grouping M (x / V) hM keyOf E hfib
  -- disjointness and the size of `G`
  have hdisj : ∀ g g' : Fin G, g ≠ g' → Disjoint (grp g) (grp g') := by
    intro g g' hne
    rw [disjoint_left]
    intro n hn hn'
    exact hne (hg2 g g' n n hn hn' rfl)
  have hGM : G * M ≤ x := by
    have h1 : (univ.biUnion grp).card = G * M := by
      rw [card_biUnion (fun g _ g' _ hne => hdisj g g' hne)]
      simp [(hg1 _).2]
    have h2 : univ.biUnion grp ⊆ E1 := by
      intro n hn
      obtain ⟨g, -, hn⟩ := mem_biUnion.1 hn
      exact hEsub ((hg1 g).1 hn)
    have h3 : E1.card ≤ x := by
      calc E1.card ≤ (Icc 1 x).card := card_le_card (by
              intro n hn
              simp only [E1, E0, mem_filter] at hn
              exact hn.1.1)
        _ = x := by simp
    rw [← h1]
    exact (card_le_card h2).trans h3
  have hGq0 : G < q0 := by
    have h1 : x < M * 2 ^ (5 * A) := by
      rw [hMdef, ← pow_add, hbJ]
      calc x < 2 ^ (2 * B + 2 * (h * h)) := hxlt
        _ ≤ 2 ^ (2 * B - 4 * A + 5 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_contra hcon
    push Not at hcon
    have : M * 2 ^ (5 * A) ≤ G * M := by
      rw [mul_comm G]; exact Nat.mul_le_mul_left _ (hq0.2.1.le.trans hcon)
    omega
  -- equivalences between words and groups
  have hcardW : Fintype.card (Words J b) = M := by
    simp [Words, Fintype.card_fun, ZMod.card, hMdef, pow_mul]
  let e : ∀ g : Fin G, Words J b ≃ grp g := fun g =>
    Fintype.equivOfCardEq (by rw [hcardW, Fintype.card_coe, (hg1 g).2])
  let μ : Fin G → Words J b → ℕ := fun g w => (e g w).1
  have hμE : ∀ g w, μ g w ∈ E := fun g w => (hg1 g).1 (e g w).2
  have hμE1 : ∀ g w, μ g w ∈ E1 := fun g w => hEsub (hμE g w)
  -- the divisor supply
  let jd := h * h / 2
  have hyTs : y ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDvle : ∀ d ∈ divSupply y jd, d ≤ 2 ^ B := by
    intro d hd
    refine (divSupply_le hd).trans ?_
    rw [hydef, ← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    have : 2 * jd ≤ h * h := Nat.mul_div_le _ _
    rw [hBdef]; nlinarith
  -- facts for the record
  have hRf : ∀ p ∈ R, p.Prime ∧ y < p ∧ p ≠ q0 ∧ ∀ i, p ≠ q i := by
    intro p hp
    simp only [R, mem_sdiff, mem_filter, mem_Icc, Qset, mem_insert, mem_image, mem_univ,
      true_and] at hp
    obtain ⟨⟨⟨hp1, -⟩, hpp⟩, hpq⟩ := hp
    push Not at hpq
    exact ⟨hpp, by omega, hpq.1, fun i h => hpq.2 i h.symm⟩
  have hRZ : ∀ p ∈ R, p ≤ Z := by
    intro p hp
    simp only [R, mem_sdiff, mem_filter, mem_Icc] at hp
    exact hp.1.1.2
  have haf : ∀ p ∈ R, 2 ^ (1 + a p * J) ≤ p := by
    intro p hp
    have hpp := (hRf p hp).1
    have h1 : a p * J ≤ Nat.log 2 p - 1 := Nat.div_mul_le_self _ _
    have h2 : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) (by simpa using hpp.two_le)
    calc 2 ^ (1 + a p * J) ≤ 2 ^ Nat.log 2 p := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p := Nat.pow_log_le_self 2 hpp.ne_zero
  have hμinj : ∀ g w g' w', μ g w = μ g' w' → g = g' ∧ w = w' := by
    intro g w g' w' he
    have hg : g = g' := hg2 g g' _ _ (e g w).2 (Eq.mpr (congrArg (· ∈ grp g') he) (e g' w').2) rfl
    subst hg
    exact ⟨rfl, (e g).injective (Subtype.ext he)⟩
  have hrowsD : ∀ g w, ∀ v v' : Fin b → ZMod 2,
      (∀ p ∈ P (μ g w), ∀ j < a p, dot (ρ' (p, j)) v = dot (ρ' (p, j)) v') → v = v' := by
    intro g w v v' hvv
    have hnb : ¬ badP (μ g w) := (mem_filter.1 (hμE g w)).2
    by_contra hne
    apply hnb
    refine ⟨v - v', sub_ne_zero.2 hne, ?_⟩
    intro r hr
    simp only [rows, mem_biUnion, mem_image, mem_range] at hr
    obtain ⟨p, hp, j, hj, rfl⟩ := hr
    have := hvv p hp j hj
    unfold dot at this ⊢
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [this, sub_self]
  have hq0y : y < q0 :=
    lt_of_le_of_lt (hyb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) hq0.2.1
  have hqD : ∀ i, (q i).Prime ∧ y < q i ∧ q i ≠ q0 ∧ 2 ^ b ≤ q i :=
    fun i => ⟨(hqs i).1, lt_of_le_of_lt hyb (hqge i), (hqq0 i).ne, (hqge i).le⟩
  have hauxL : 2 ^ (B - 2 * A) * 2 ^ B < 2 ^ (2 * B - A) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hWL : 2 ^ A * y < 2 ^ (2 * B - A) := by
    rw [hydef, ← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hL2 : 2 ≤ 2 ^ (2 * B - A) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * B - A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLx : 2 ^ (2 * B - A) ≤ x := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hxge
  have hDq0 : q0 ≤ 2 ^ (B - 2 * A) := hq0.2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hDq : ∀ i, q i ≤ 2 ^ (B - 2 * A) :=
    fun i => (hqle i).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hDp0 : ∀ p ∈ R, p * q0 ≤ 2 ^ (B - 2 * A) := by
    intro p hp
    calc p * q0 ≤ Z * 2 ^ (5 * A + 1) := Nat.mul_le_mul (hRZ p hp) hq0.2.2
      _ = 2 ^ (B - 10 * A + (5 * A + 1)) := by rw [show Z = 2 ^ (B - 10 * A) from rfl, ← pow_add]
      _ ≤ 2 ^ (B - 2 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDpq : ∀ p ∈ R, ∀ i, p * q i ≤ 2 ^ (B - 2 * A) := by
    intro p hp i
    calc p * q i ≤ Z * 2 ^ (b + J) := Nat.mul_le_mul (hRZ p hp) (hqle i)
      _ = 2 ^ (B - 10 * A + (b + J)) := by rw [show Z = 2 ^ (B - 10 * A) from rfl, ← pow_add]
      _ ≤ 2 ^ (B - 2 * A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDvcard : 2 ^ (B - 2 * A) ≤ (divSupply y jd).card := by rw [card_divSupply]; exact hdiv
  -- assemble the data
  let D : Data x :=
  { y := y, Ts := 2 ^ A, b := b, J := J, G := G, L := 2 ^ (2 * B - A),
    Dmax := 2 ^ (B - 2 * A), Tdiv := 2 ^ B, q0 := q0, q := q, R := R, a := a,
    ρ := fun p j => ρ' (p, j), μ := μ, s := smoothPart y, P := P, key := keyOf,
    Dv := divSupply y jd,
    hyTs := hyTs
    hq0 := hq0.1
    hq0y := hq0y
    hq := hqD
    hqinj := hqinj
    hR := hRf
    ha := haf
    hG := hGq0
    hμinj := hμinj
    hdecomp := fun g w => hdec _ (hμE1 g w)
    hsW := fun g w => smoothPart_dvd_W (hsle _ (hμE1 g w))
    hPR := fun g w => hPR _ (hμE1 g w)
    hkey := fun g w => (hkeyP _ (hμE1 g w)).1
    hkeysep := fun g w g' w' he => hg2 g g' _ _ (e g w).2 (e g' w').2 he
    hrows := hrowsD
    hμL := fun g w => (helig _ (hμE1 g w)).1.1
    hμx := fun g w => (helig _ (hμE1 g w)).1.2.1
    hDv := fun d hd => divSupply_dvd hyTs hd
    hDvle := hDvle
    hDvcard := hDvcard
    hauxL := hauxL
    hWL := hWL
    hL2 := hL2
    hLx := hLx
    hDq0 := hDq0
    hDq := hDq
    hDp0 := hDp0
    hDpq := hDpq }
  refine ⟨D, rfl, rfl, (E1.filter badP).card, ?_, ?_⟩
  · have := hρ'
    have h3 : E1.card ≤ x := by
      calc E1.card ≤ (Icc 1 x).card := card_le_card (by
              intro n hn
              simp only [E1, E0, mem_filter] at hn
              exact hn.1.1)
        _ = x := by simp
    exact this.trans h3
  · -- the loss from the selector primes
    have hQloss : (E0 h u x).card ≤ E1.card + (h - 1) * (x / 2 ^ b) := by
      have hsub : E0 h u x ⊆ E1 ∪ Qset.biUnion (fun q' => (Icc 1 x).filter (q' ∣ ·)) := by
        intro n hn
        by_cases hq : ∀ q' ∈ Qset, ¬ q' ∣ n
        · exact mem_union_left _ (mem_filter.2 ⟨hn, hq⟩)
        · push Not at hq
          obtain ⟨q', hq', hdvd⟩ := hq
          apply mem_union_right
          simp only [mem_biUnion, mem_filter]
          simp only [E0, mem_filter] at hn
          exact ⟨q', hq', hn.1, hdvd⟩
      have h1 := card_le_card hsub
      have h2 := card_union_le E1 (Qset.biUnion (fun q' => (Icc 1 x).filter (q' ∣ ·)))
      have h3 := card_biUnion_le (s := Qset) (t := fun q' => (Icc 1 x).filter (q' ∣ ·))
      have h4 : ∀ q' ∈ Qset, ((Icc 1 x).filter (q' ∣ ·)).card ≤ x / 2 ^ b := by
        intro q' hq'
        refine (card_multiples_le x q').trans (Nat.div_le_div_left ?_ (by positivity))
        simp only [Qset, mem_insert, mem_image, mem_univ, true_and] at hq'
        rcases hq' with rfl | ⟨i, rfl⟩
        · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hq0.2.1.le
        · exact (hqge i).le
      have h5 : Qset.card ≤ h - 1 := by
        calc Qset.card ≤ (univ.image q).card + 1 := card_insert_le _ _
          _ ≤ (univ : Finset (Fin J)).card + 1 := by gcongr; exact card_image_le
          _ = h - 1 := by simp; omega
      have h6 : ∑ q' ∈ Qset, ((Icc 1 x).filter (q' ∣ ·)).card ≤ (h - 1) * (x / 2 ^ b) :=
        (sum_le_sum h4).trans (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h5)
      omega
    have hEg : E.card ≤ G * (M + x / V) + M := hg3
    simp only [D]
    omega

end Erdos1188CoveringSystems
