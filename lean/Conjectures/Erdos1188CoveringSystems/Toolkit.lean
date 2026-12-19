import Conjectures.Erdos1188CoveringSystems.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-!
# Number-theoretic toolkit

* the Chinese remainder theorem over `ℤ` for finitely many pairwise coprime
  natural moduli;
* the modulus `W = ∏_{p ≤ y} p ^ ⌊log_p Ts⌋` and its divisibility facts;
* Section 2 of the written proof: distinct classes `d p^{a-1} (mod p^a)`,
  `0 (mod d)` of modulus `p^a d`, `1 ≤ d < p`, which cover exactly the
  integers not divisible by `W`.
-/

namespace Erdos1188CoveringSystems

open Finset

/-! ### Small helpers for `if` -/

theorem ifPos {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ifNeg {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem difPos {α : Sort*} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬ c → α) :
    dite c a b = a h := by simp [h]

/-! ### Chinese remainder theorem -/

theorem crt2 {m n : ℕ} (h : m.Coprime n) (a b : ℤ) :
    ∃ r : ℤ, ∀ z : ℤ, z ≡ r [ZMOD ((m * n : ℕ) : ℤ)] ↔ z ≡ a [ZMOD m] ∧ z ≡ b [ZMOD n] := by
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.2 h : IsCoprime (m : ℤ) n)
  refine ⟨a * (v * n) + b * (u * m), fun z => ?_⟩
  have hra : a * (v * n) + b * (u * m) ≡ a [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a * u - b * u, by linear_combination (-a) * huv⟩
  have hrb : a * (v * n) + b * (u * m) ≡ b [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨b * v - a * v, by linear_combination (-b) * huv⟩
  have hcop : (m : ℤ).natAbs.Coprime (n : ℤ).natAbs := by simpa using h
  rw [show ((m * n : ℕ) : ℤ) = (m : ℤ) * n by push_cast; ring,
    ← Int.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans hra, h2.trans hrb⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans hra.symm, h2.trans hrb.symm⟩

theorem crt_finset (I : Finset ℕ) (m : ℕ → ℕ) (c : ℕ → ℤ)
    (hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (m i).Coprime (m j)) :
    ∃ r : ℤ, ∀ z : ℤ, z ≡ r [ZMOD ((∏ i ∈ I, m i : ℕ) : ℤ)] ↔ ∀ i ∈ I, z ≡ c i [ZMOD m i] := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, fun z => by simp [Int.modEq_one]⟩
  | insert a s has ih =>
    obtain ⟨r, hr⟩ := ih (fun i hi j hj hij =>
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    have hc : (m a).Coprime (∏ i ∈ s, m i) := Nat.Coprime.prod_right (fun i hi =>
      hcop a (mem_insert_self _ _) i (mem_insert_of_mem hi) (by rintro rfl; exact has hi))
    obtain ⟨r', hr'⟩ := crt2 hc (c a) r
    refine ⟨r', fun z => ?_⟩
    rw [prod_insert has, hr', hr, forall_mem_insert]

theorem int_prod_dvd_of_coprime (A : Finset ℕ) (f : ℕ → ℕ) (z : ℤ)
    (hcop : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (f i).Coprime (f j)) (hdvd : ∀ i ∈ A, (f i : ℤ) ∣ z) :
    ((∏ i ∈ A, f i : ℕ) : ℤ) ∣ z := by
  push_cast
  exact Finset.prod_dvd_of_coprime
    (fun i hi j hj hij => Nat.isCoprime_iff_coprime.2 (hcop i hi j hj hij)) hdvd

theorem modEq_unique {p a b : ℕ} {z : ℤ} (ha : a < p) (hb : b < p)
    (h1 : z ≡ a [ZMOD p]) (h2 : z ≡ b [ZMOD p]) : a = b := by
  have h := h1.symm.trans h2
  unfold Int.ModEq at h
  have hp : (0 : ℤ) < p := by omega
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact_mod_cast h

/-! ### The modulus `W` -/

/-- `W y Ts = ∏_{p ≤ y} p ^ ⌊log_p Ts⌋`. -/
def W (y Ts : ℕ) : ℕ := ∏ p ∈ Nat.primesLE y, p ^ Nat.log p Ts

theorem W_pos (y Ts : ℕ) : 0 < W y Ts :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem prime_le_of_dvd_W {y Ts p : ℕ} (hp : p.Prime) (h : p ∣ W y Ts) : p ≤ y := by
  unfold W at h
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  have hq' := Nat.prime_of_mem_primesLE hq
  have := (Nat.prime_dvd_prime_iff_eq hp hq').1 (hp.dvd_of_dvd_pow hpq)
  subst this
  exact Nat.le_of_mem_primesLE hq

theorem prime_le_of_dvd_dvd_W {y Ts p d : ℕ} (hp : p.Prime) (hd : d ∣ W y Ts) (h : p ∣ d) :
    p ≤ y := prime_le_of_dvd_W hp (h.trans hd)

theorem coprime_of_dvd_W {y Ts p d : ℕ} (hp : p.Prime) (hpy : y < p) (hd : d ∣ W y Ts) :
    p.Coprime d := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have := prime_le_of_dvd_dvd_W hp hd h
  omega

theorem coprime_prod_of_dvd_W {y Ts d : ℕ} (Γ : Finset ℕ) (hΓ : ∀ p ∈ Γ, p.Prime ∧ y < p)
    (hd : d ∣ W y Ts) : (∏ p ∈ Γ, p).Coprime d :=
  Nat.Coprime.prod_left fun p hp => coprime_of_dvd_W (hΓ p hp).1 (hΓ p hp).2 hd

theorem pow_coprime_pow_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (a b : ℕ) :
    (p ^ a).Coprime (q ^ b) :=
  Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).2 hne)

theorem dvd_W_iff {y Ts : ℕ} (z : ℤ) :
    (W y Ts : ℤ) ∣ z ↔ ∀ p ∈ Nat.primesLE y, ((p ^ Nat.log p Ts : ℕ) : ℤ) ∣ z := by
  constructor
  · intro h p hp
    exact (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ hp)).trans h
  · intro h
    exact int_prod_dvd_of_coprime _ _ z (fun i hi j hj hij =>
      pow_coprime_pow_of_ne (Nat.prime_of_mem_primesLE hi) (Nat.prime_of_mem_primesLE hj) hij _ _) h

/-- A number `d ≤ Ts` all of whose prime factors `q` satisfy
`q ^ ⌊log_q Ts⌋ ∣ z` divides `z`. -/
theorem dvd_of_smooth {Ts d : ℕ} {z : ℤ} (hd : d ≠ 0) (hdT : d ≤ Ts)
    (h : ∀ q, q.Prime → q ∣ d → ((q ^ Nat.log q Ts : ℕ) : ℤ) ∣ z) : (d : ℤ) ∣ z := by
  have hprod : ∏ q ∈ d.primeFactors, q ^ d.factorization q = d := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hd
  rw [← hprod]
  refine int_prod_dvd_of_coprime _ _ z (fun i hi j hj hij => pow_coprime_pow_of_ne
    (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj) hij _ _) ?_
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hle : d.factorization q ≤ Nat.log q Ts := by
    apply Nat.le_log_of_pow_le hqp.one_lt
    exact (Nat.ordProj_le q hd).trans hdT
  exact (Int.natCast_dvd_natCast.2 (pow_dvd_pow q hle)).trans
    (h q hqp (Nat.dvd_of_mem_primeFactors hq))

theorem dvd_W_of_smooth {y Ts d : ℕ} (hd : d ≠ 0) (hdT : d ≤ Ts)
    (h : ∀ q, q.Prime → q ∣ d → q ≤ y) : d ∣ W y Ts := by
  have := dvd_of_smooth (z := (W y Ts : ℤ)) hd hdT (fun q hq hqd =>
    (dvd_W_iff (W y Ts : ℤ)).1 dvd_rfl q (Nat.mem_primesLE.2 ⟨h q hq hqd, hq⟩))
  exact_mod_cast this

/-! ### Enforcing divisibility by `W` (Section 2) -/

/-- Indices `(p,a,d)` with `p ≤ y` prime, `1 ≤ a ≤ ⌊log_p Ts⌋`, `1 ≤ d < p`. -/
def IW (y Ts : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Nat.primesLE y) ×ˢ (range (Ts + 1) ×ˢ range (y + 1))).filter
    (fun t => 1 ≤ t.2.1 ∧ t.2.1 ≤ Nat.log t.1 Ts ∧ 1 ≤ t.2.2 ∧ t.2.2 < t.1)

theorem mem_IW {y Ts : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ IW y Ts ↔ (t.1.Prime ∧ t.1 ≤ y) ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ Nat.log t.1 Ts ∧
      1 ≤ t.2.2 ∧ t.2.2 < t.1 := by
  obtain ⟨p, a, d⟩ := t
  simp only [IW, mem_filter, mem_product, Nat.mem_primesLE, mem_range]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, _, _⟩, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
  · rintro ⟨⟨h2, h1⟩, h3, h4, h5, h6⟩
    refine ⟨⟨⟨h1, h2⟩, ?_, by omega⟩, h3, h4, h5, h6⟩
    have := Nat.log_le_self p Ts
    omega

/-- The modulus `p^a d`. -/
def modW (t : ℕ × ℕ × ℕ) : ℕ := t.1 ^ t.2.1 * t.2.2

/-- The class `z ≡ d p^{a-1} (mod p^a)`, `d ∣ z`. -/
def InW (t : ℕ × ℕ × ℕ) (z : ℤ) : Prop :=
  z ≡ ((t.2.2 * t.1 ^ (t.2.1 - 1) : ℕ) : ℤ) [ZMOD ((t.1 ^ t.2.1 : ℕ) : ℤ)] ∧ (t.2.2 : ℤ) ∣ z

theorem coprime_IW {y Ts : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ IW y Ts) :
    (t.1 ^ t.2.1).Coprime t.2.2 := by
  obtain ⟨⟨hp, _⟩, _, _, hd1, hdp⟩ := mem_IW.1 ht
  apply Nat.Coprime.pow_left
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => by
    have := Nat.le_of_dvd (by omega) h; omega

/-- A residue representing the class `InW t`. -/
noncomputable def resW (t : ℕ × ℕ × ℕ) : ℤ :=
  if h : (t.1 ^ t.2.1).Coprime t.2.2 then
    Classical.choose (crt2 h ((t.2.2 * t.1 ^ (t.2.1 - 1) : ℕ) : ℤ) 0)
  else 0

theorem resW_spec {y Ts : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ IW y Ts) (z : ℤ) :
    z ≡ resW t [ZMOD (modW t : ℤ)] ↔ InW t z := by
  have h := coprime_IW ht
  unfold resW
  split_ifs
  · have := Classical.choose_spec (crt2 h ((t.2.2 * t.1 ^ (t.2.1 - 1) : ℕ) : ℤ) 0) z
    unfold modW InW
    rw [this, Int.modEq_zero_iff_dvd]

theorem not_InW_of_dvd {y Ts : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ IW y Ts) {z : ℤ}
    (hz : (W y Ts : ℤ) ∣ z) : ¬ InW t z := by
  obtain ⟨p, a, d⟩ := t
  obtain ⟨⟨hp, hpy⟩, ha1, hale, hd1, hdp⟩ := mem_IW.1 ht
  simp only at hp hpy ha1 hale hd1 hdp
  rintro ⟨h1, -⟩
  have hpa : ((p ^ a : ℕ) : ℤ) ∣ z := by
    have := (dvd_W_iff z).1 hz p (Nat.mem_primesLE.2 ⟨hpy, hp⟩)
    exact (Int.natCast_dvd_natCast.2 (pow_dvd_pow p hale)).trans this
  have h2 : ((p ^ a : ℕ) : ℤ) ∣ ((d * p ^ (a - 1) : ℕ) : ℤ) := by
    have := (Int.modEq_iff_dvd.1 h1)
    have h3 := dvd_add this hpa
    simpa using h3
  have h4 : p ^ (a - 1) * p ∣ p ^ (a - 1) * d := by
    rw [← pow_succ, show a - 1 + 1 = a by omega, mul_comm]
    exact_mod_cast h2
  have h5 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h4
  have := Nat.le_of_dvd (by omega) h5
  omega

theorem exists_InW {y Ts : ℕ} (hyT : y ≤ Ts) {z : ℤ} (hz : ¬ (W y Ts : ℤ) ∣ z) :
    ∃ t ∈ IW y Ts, InW t z := by
  classical
  have hex : ∃ p, p.Prime ∧ p ≤ y ∧ ¬ ((p ^ Nat.log p Ts : ℕ) : ℤ) ∣ z := by
    by_contra hcon
    push Not at hcon
    apply hz
    rw [dvd_W_iff]
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact hcon p hp.2 hp.1
  have hp := (Nat.find_spec hex).1
  have hpy := (Nat.find_spec hex).2.1
  have hpz := (Nat.find_spec hex).2.2
  set p := Nat.find hex with hpdef
  have hmin : ∀ q, q < p → q.Prime → q ≤ y → ((q ^ Nat.log q Ts : ℕ) : ℤ) ∣ z := by
    intro q hlt hq hqy
    by_contra h
    exact Nat.find_min hex hlt ⟨hq, hqy, h⟩
  have hexa : ∃ a, ¬ ((p ^ a : ℕ) : ℤ) ∣ z := ⟨_, hpz⟩
  have ha := Nat.find_spec hexa
  have hale : Nat.find hexa ≤ Nat.log p Ts := Nat.find_min' hexa hpz
  set a := Nat.find hexa with hadef
  have ha1 : 1 ≤ a := by
    by_contra h
    have h0 : a = 0 := by omega
    rw [h0] at ha
    simp at ha
  have hprev : ((p ^ (a - 1) : ℕ) : ℤ) ∣ z := by
    by_contra h
    exact Nat.find_min hexa (by omega : a - 1 < a) h
  obtain ⟨w, hw⟩ := hprev
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  set d := (w % p).toNat with hddef
  have hd : (d : ℤ) = w % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  have hdp : d < p := by have := Int.emod_lt_of_pos w hp0; omega
  have hwd : w = p * (w / p) + d := by rw [hd]; exact (Int.mul_ediv_add_emod w p).symm
  have hd1 : 1 ≤ d := by
    by_contra h
    have h0 : d = 0 := by omega
    apply ha
    have hw' : w = p * (w / p) := by rw [h0] at hwd; simpa using hwd
    refine ⟨w / p, ?_⟩
    rw [hw]
    nth_rewrite 1 [hw']
    push_cast
    rw [show a = (a - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨(p, a, d), mem_IW.2 ⟨⟨hp, hpy⟩, ha1, hale, hd1, hdp⟩, ?_, ?_⟩
  · simp only
    rw [Int.modEq_iff_dvd]
    refine ⟨-(w / p), ?_⟩
    rw [hw]
    nth_rewrite 1 [hwd]
    push_cast
    rw [show a = (a - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  · simp only
    apply dvd_of_smooth (Ts := Ts) (by omega) (by omega)
    intro q hq hqd
    have hqd' := Nat.le_of_dvd (by omega) hqd
    exact hmin q (by omega) hq (by omega)

theorem factorization_pow_mul {p a d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) (hd0 : d ≠ 0) :
    (p ^ a * d).factorization p = a := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hd0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hd]
  simp

theorem modW_injOn (y Ts : ℕ) : Set.InjOn modW (IW y Ts) := by
  rintro ⟨p, a, d⟩ ht ⟨p', a', d'⟩ ht' h
  obtain ⟨⟨hp, -⟩, ha1, -, hd1, hdp⟩ := mem_IW.1 ht
  obtain ⟨⟨hp', -⟩, ha1', -, hd1', hdp'⟩ := mem_IW.1 ht'
  simp only [modW] at h hp hp' ha1 ha1' hd1 hd1' hdp hdp'
  have hpp : p = p' := by
    by_contra hne
    have h1 : p ∣ p' ^ a' * d' := h ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d
    have h1' : p' ∣ p ^ a * d := h.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p' (by omega)) d'
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp hp').1 (hp.dvd_of_dvd_pow h2))
    · rcases (Nat.Prime.dvd_mul hp').1 h1' with h3 | h3
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp' hp).1 (hp'.dvd_of_dvd_pow h3)).symm
      · have := Nat.le_of_dvd (by omega) h2
        have := Nat.le_of_dvd (by omega) h3
        omega
  subst hpp
  have hnd : ¬ p ∣ d := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hnd' : ¬ p ∣ d' := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have haa : a = a' := by
    have := congrArg (fun n => n.factorization p) h
    rwa [factorization_pow_mul hp hnd (by omega), factorization_pow_mul hp hnd' (by omega)] at this
  subst haa
  have hdd : d = d' := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h
  subst hdd
  rfl

theorem modW_bounds {y Ts : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ IW y Ts) :
    2 ≤ modW t ∧ modW t ≤ Ts * y ∧ ∀ q, q.Prime → q ∣ modW t → q ≤ y := by
  obtain ⟨p, a, d⟩ := t
  obtain ⟨⟨hp, hpy⟩, ha1, hale, hd1, hdp⟩ := mem_IW.1 ht
  simp only [modW] at *
  have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  have hpaT : p ^ a ≤ Ts := by
    have h1 : p ^ a ≤ p ^ Nat.log p Ts := Nat.pow_le_pow_right hp.pos hale
    have h2 : p ^ Nat.log p Ts ≤ Ts := Nat.pow_log_le_self p (by
      intro h0; rw [h0] at hale; simp at hale; omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · have := hp.two_le
    calc 2 ≤ p := this
      _ ≤ p ^ a := hpa
      _ = p ^ a * 1 := by ring
      _ ≤ p ^ a * d := Nat.mul_le_mul_left _ hd1
  · exact Nat.mul_le_mul hpaT (by omega)
  · intro q hq hqd
    rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by omega) h; omega

end Erdos1188CoveringSystems
