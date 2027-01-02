import Conjectures.GilbreathPrimeWindowSieve.Defs
import Mathlib.NumberTheory.LucasPrimality

/-!
# Verified checkers for the finite witness

Kernel-evaluable checkers, each proved sound:

* `run`: Lucas (Pratt) primality certificates, processed with a stack of already certified
  prime factors (factors `< 1000` are checked by trial division);
* `scan`: every integer of an interval is either in a given list or has a small or an explicit
  divisor;
* `incB`: strict increase of a list;
* `diffsIter`: iterated absolute differences of a list of naturals.
-/

namespace GilbreathPrimeWindowSieve

/-! ### Modular exponentiation -/

/-- Binary modular exponentiation with fuel: `acc * b^e mod m`. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e = 0 then acc
    else powModAux fuel (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

/-- `b^e mod m` (correct for `e < 2^64`). -/
def powMod (b e m : ℕ) : ℕ := powModAux 64 (b % m) e m 1 % m

theorem powModAux_mod : ∀ fuel b e m acc, e < 2 ^ fuel →
    powModAux fuel b e m acc % m = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero => intro b e m acc he; have : e = 0 := by omega
            subst this; simp [powModAux]
  | succ fuel ih =>
    intro b e m acc he
    simp only [powModAux]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ _ _ (by rw [pow_succ] at he; omega)]
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast [ZMod.natCast_mod]
      have hb : (b : ZMod m) ^ e = ((b : ZMod m) * b) ^ (e / 2) * b := by
        rw [← pow_two, ← pow_mul, ← pow_succ]; congr 1; omega
      rw [hb]; ring
    · rw [ih _ _ _ _ (by rw [pow_succ] at he; omega)]
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast [ZMod.natCast_mod]
      have hb : (b : ZMod m) ^ e = ((b : ZMod m) * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul]; congr 1; omega
      rw [hb]

theorem powMod_eq {b e m : ℕ} (he : e < 2 ^ 64) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_mod _ _ _ _ _ he, one_mul, ← Nat.pow_mod]

/-! ### Lucas certificates -/

/-- Trial division for `q < 1000`. -/
def smallPrime (q : ℕ) : Bool :=
  decide (2 ≤ q) && decide (q < 1000) &&
    (List.range 32).all fun d => decide (d < 2) || decide (q < d * d) || q % d != 0

theorem smallPrime_sound {q : ℕ} (h : smallPrime q = true) : q.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, h1000⟩, hd⟩ := h
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hm := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd := Nat.minFac_dvd q
  have hm2 := hm.two_le
  have hm32 : q.minFac < 32 := by nlinarith
  rcases hd q.minFac hm32 with (h | h) | h
  · omega
  · nlinarith
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-- `∏ q^e`. -/
def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | qe :: l => qe.1 ^ qe.2 * prodPow l

theorem exists_of_dvd_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ fs : List (ℕ × ℕ), q ∣ prodPow fs → ∃ qe ∈ fs, q ∣ qe.1 ^ qe.2 := by
  intro fs
  induction fs with
  | nil => intro h; simp only [prodPow, Nat.dvd_one] at h; exact absurd h hq.one_lt.ne'
  | cons qe l ih =>
    intro h
    simp only [prodPow] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · exact ⟨qe, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, hx2⟩ := ih h1; exact ⟨x, List.mem_cons_of_mem _ hx, hx2⟩

/-- The Lucas test for `n` with witness `a` and factorization `n - 1 = ∏ q^e`. -/
def entryOK (n a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ n) && decide (n < 2 ^ 64) && powMod a (n - 1) n == 1 && prodPow fs == n - 1 &&
    fs.all fun qe => (decide (1000 ≤ qe.1) || smallPrime qe.1) && powMod a ((n - 1) / qe.1) n != 1

theorem prime_of_entryOK {n a : ℕ} {fs : List (ℕ × ℕ)} (h : entryOK n a fs = true)
    (hfs : ∀ qe ∈ fs, qe.1.Prime) : n.Prime := by
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h2, h64⟩, hpow⟩, hprod⟩, hall⟩ := h
  have hlt : n - 1 < 2 ^ 64 := by omega
  apply lucas_primality n (a : ZMod n)
  · rw [powMod_eq hlt] at hpow
    have : ((a ^ (n - 1) % n : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by rw [hpow]
    rw [ZMod.natCast_mod] at this
    push_cast at this
    exact this
  · intro q hq hdvd habs
    rw [← hprod] at hdvd
    obtain ⟨qe, hmem, hqe⟩ := exists_of_dvd_prodPow hq fs hdvd
    have hqq : q = qe.1 := (Nat.prime_dvd_prime_iff_eq hq (hfs qe hmem)).1 (hq.dvd_of_dvd_pow hqe)
    have hne := (hall qe hmem).2
    rw [← hqq, powMod_eq (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)] at hne
    apply hne
    have : ((a ^ ((n - 1) / q) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by push_cast; exact habs
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rw [this, Nat.mod_eq_of_lt (by omega)]

/-- The factors `≥ 1000`. -/
def bigs : List (ℕ × ℕ) → List ℕ
  | [] => []
  | qe :: l => if 1000 ≤ qe.1 then qe.1 :: bigs l else bigs l

theorem mem_bigs {fs : List (ℕ × ℕ)} {qe : ℕ × ℕ} (h : qe ∈ fs) (hq : 1000 ≤ qe.1) :
    qe.1 ∈ bigs fs := by
  induction fs with
  | nil => simp at h
  | cons x l ih =>
    simp only [bigs]
    rcases List.mem_cons.1 h with rfl | h'
    · simp [hq]
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih h')
      · exact ih h'

/-- Pop the listed factors from the top of the stack. -/
def popMatch : List ℕ → List ℕ → Option (List ℕ)
  | [], st => some st
  | q :: qs, s :: st => if q = s then popMatch qs st else none
  | _ :: _, [] => none

theorem popMatch_sound : ∀ (l st st' : List ℕ), popMatch l st = some st' →
    (∀ q ∈ l, q ∈ st) ∧ ∀ x ∈ st', x ∈ st := by
  intro l
  induction l with
  | nil => intro st st' h; simp only [popMatch, Option.some.injEq] at h; subst h; simp
  | cons q qs ih =>
    intro st st' h
    cases st with
    | nil => simp [popMatch] at h
    | cons s st =>
      simp only [popMatch] at h
      split_ifs at h with hqs
      obtain ⟨h1, h2⟩ := ih st st' h
      subst hqs
      refine ⟨fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h1 x hx)

/-- One certificate entry. -/
def step (st : List ℕ) (e : ℕ × ℕ × List (ℕ × ℕ)) : Option (List ℕ) :=
  if entryOK e.1 e.2.1 e.2.2 then (popMatch (bigs e.2.2) st).map (e.1 :: ·) else none

/-- Run a certificate list on a stack of certified primes. -/
def run : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Option (List ℕ)
  | st, [] => some st
  | st, e :: es => match step st e with
    | some st' => run st' es
    | none => none

theorem step_sound {st st' : List ℕ} {e : ℕ × ℕ × List (ℕ × ℕ)} (hst : ∀ x ∈ st, x.Prime)
    (h : step st e = some st') : ∀ x ∈ st', x.Prime := by
  unfold step at h
  split_ifs at h with hok
  obtain ⟨st0, hpop, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hin, hsub⟩ := popMatch_sound _ _ _ hpop
  have hfs : ∀ qe ∈ e.2.2, qe.1.Prime := by
    intro qe hqe
    by_cases hq : 1000 ≤ qe.1
    · exact hst _ (hin _ (mem_bigs hqe hq))
    · have := hok
      simp only [entryOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at this
      rcases (this.2 qe hqe).1 with h1 | h1
      · exact absurd h1 hq
      · exact smallPrime_sound h1
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact prime_of_entryOK hok hfs
  · exact hst x (hsub x hx)

theorem run_sound : ∀ (es : List (ℕ × ℕ × List (ℕ × ℕ))) (st st' : List ℕ),
    (∀ x ∈ st, x.Prime) → run st es = some st' → ∀ x ∈ st', x.Prime := by
  intro es
  induction es with
  | nil => intro st st' hst h; simp only [run, Option.some.injEq] at h; subst h; exact hst
  | cons e es ih =>
    intro st st' hst h
    simp only [run] at h
    split at h
    · rename_i st1 h1
      exact ih st1 st' (step_sound hst h1) h
    · simp at h

/-! ### Interval scan -/

def smallOdd : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def hasSmallFactor (n : ℕ) : Bool := n % 2 == 0 || smallOdd.any fun p => n % p == 0

/-- Certify that `n` is composite (using up one explicit witness if needed). -/
def compOK (n : ℕ) (wit : List (ℕ × ℕ)) : Option (List (ℕ × ℕ)) :=
  if decide (100 < n) && hasSmallFactor n then some wit else
  match wit with
  | md :: w =>
    if md.1 == n && decide (1 < md.2) && decide (md.2 < n) && n % md.2 == 0 then some w else none
  | [] => none

theorem not_prime_of_dvd {n d : ℕ} (h1 : 1 < d) (h2 : d < n) (h : d ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d h with h3 | h3 <;> omega

theorem compOK_sound {n : ℕ} {wit w : List (ℕ × ℕ)} (h : compOK n wit = some w) :
    ¬ n.Prime := by
  unfold compOK at h
  split_ifs at h with hs
  · simp only [Bool.and_eq_true, decide_eq_true_eq, hasSmallFactor, Bool.or_eq_true,
      beq_iff_eq, List.any_eq_true] at hs
    obtain ⟨h100, h2 | ⟨p, hp, hpn⟩⟩ := hs
    · exact not_prime_of_dvd (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero h2)
    · have hall : ∀ p ∈ smallOdd, 3 ≤ p ∧ p < 100 := by decide
      have hp3 := hall p hp
      exact not_prime_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hpn)
  · split at h
    · rename_i md w'
      split_ifs at h with hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := hc
      exact not_prime_of_dvd h1 h2 (Nat.dvd_of_mod_eq_zero h3)
    · simp at h

/-- Check the integers `n, n+1, …, n+f-1`. -/
def scan : ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | 0, _, ps, wit => ps.isEmpty && wit.isEmpty
  | f + 1, n, ps, wit =>
    match ps with
    | p :: ps' => if n = p then scan f (n + 1) ps' wit else
        match compOK n wit with
        | some w => scan f (n + 1) ps w
        | none => false
    | [] => match compOK n wit with
        | some w => scan f (n + 1) [] w
        | none => false

theorem scan_sound : ∀ (f n : ℕ) (ps : List ℕ) (wit : List (ℕ × ℕ)), scan f n ps wit = true →
    ∀ m, n ≤ m → m < n + f → m.Prime → m ∈ ps := by
  intro f
  induction f with
  | zero => intro n ps wit _ m h1 h2; omega
  | succ f ih =>
    intro n ps wit h m h1 h2 hm
    cases ps with
    | cons p ps' =>
      simp only [scan] at h
      split_ifs at h with hnp
      · rcases (show m = n ∨ n + 1 ≤ m by omega) with rfl | h3
        · rw [hnp]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ _ _ h m h3 (by omega) hm)
      · split at h
        · rename_i w hw
          rcases (show m = n ∨ n + 1 ≤ m by omega) with rfl | h3
          · exact absurd hm (compOK_sound hw)
          · exact ih _ _ _ h m h3 (by omega) hm
        · simp at h
    | nil =>
      simp only [scan] at h
      split at h
      · rename_i w hw
        rcases (show m = n ∨ n + 1 ≤ m by omega) with rfl | h3
        · exact absurd hm (compOK_sound hw)
        · exact ih _ _ _ h m h3 (by omega) hm
      · simp at h

/-! ### Strict increase -/

def incB : List ℕ → Bool
  | [] => true
  | a :: l => match l with
    | [] => true
    | b :: _ => decide (a < b) && incB l

theorem incB_getD : ∀ (L : List ℕ), incB L = true →
    ∀ t, t + 1 < L.length → L.getD t 0 < L.getD (t + 1) 0 := by
  intro L
  induction L with
  | nil => intro _ t ht; simp at ht
  | cons a l ih =>
    intro h t ht
    cases l with
    | nil => simp at ht
    | cons b l' =>
      simp only [incB, Bool.and_eq_true, decide_eq_true_eq] at h
      cases t with
      | zero => simpa using h.1
      | succ t =>
        have := ih h.2 t (by simp at ht ⊢; omega)
        simpa using this

theorem incB_strict {L : List ℕ} (h : incB L = true) :
    ∀ t u, t < u → u < L.length → L.getD t 0 < L.getD u 0 := by
  intro t u htu hu
  induction u with
  | zero => omega
  | succ u ih =>
    have h1 := incB_getD L h u hu
    rcases (show t = u ∨ t < u by omega) with rfl | h2
    · exact h1
    · exact lt_trans (ih h2 (by omega)) h1

/-! ### Iterated absolute differences of a list -/

def ndiff (a b : ℕ) : ℕ := (b - a) + (a - b)

def diffs : List ℕ → List ℕ
  | [] => []
  | a :: l => match l with
    | [] => []
    | b :: _ => ndiff a b :: diffs l

def diffsIter : ℕ → List ℕ → List ℕ
  | 0, l => l
  | r + 1, l => diffsIter r (diffs l)

theorem ndiff_cast (a b : ℕ) : ((ndiff a b : ℕ) : ℤ) = |(b : ℤ) - a| := by
  unfold ndiff
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, abs_of_nonneg (by omega)]; push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, abs_of_nonpos (by omega)]; push_cast [Nat.cast_sub h]; ring

theorem length_diffs : ∀ L : List ℕ, (diffs L).length = L.length - 1 := by
  intro L
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l' => simp only [diffs, List.length_cons] at ih ⊢; omega

theorem getD_diffs : ∀ (L : List ℕ) (j : ℕ), j + 1 < L.length →
    (diffs L).getD j 0 = ndiff (L.getD j 0) (L.getD (j + 1) 0) := by
  intro L
  induction L with
  | nil => intro j hj; simp at hj
  | cons a l ih =>
    intro j hj
    cases l with
    | nil => simp at hj
    | cons b l' =>
      cases j with
      | zero => simp [diffs]
      | succ j =>
        simp only [diffs, List.getD_cons_succ]
        exact ih j (by simp at hj ⊢; omega)

theorem diffsIter_succ : ∀ r (L : List ℕ), diffsIter (r + 1) L = diffs (diffsIter r L) := by
  intro r
  induction r with
  | zero => intro L; rfl
  | succ r ih => intro L; simp only [diffsIter] at ih ⊢; exact ih (diffs L)

theorem diffsIter_add : ∀ a b (L : List ℕ), diffsIter (a + b) L = diffsIter b (diffsIter a L) := by
  intro a
  induction a with
  | zero => intro b L; simp [diffsIter]
  | succ a ih =>
    intro b L
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [diffsIter]
    exact ih b (diffs L)

theorem length_diffsIter : ∀ r (L : List ℕ), (diffsIter r L).length = L.length - r := by
  intro r
  induction r with
  | zero => intro L; rfl
  | succ r ih => intro L; rw [diffsIter_succ, length_diffs, ih]; omega

/-- The list computation agrees with the triangle `absDiff`. -/
theorem diffsIter_getD : ∀ r (L : List ℕ) (j : ℕ), j + r < L.length →
    (((diffsIter r L).getD j 0 : ℕ) : ℤ) = absDiff (fun t => ((L.getD t 0 : ℕ) : ℤ)) r j := by
  intro r
  induction r with
  | zero => intro L j _; rfl
  | succ r ih =>
    intro L j hj
    rw [diffsIter_succ, getD_diffs _ _ (by rw [length_diffsIter]; omega), ndiff_cast,
      ih L j (by omega), ih L (j + 1) (by omega)]
    rfl

end GilbreathPrimeWindowSieve
