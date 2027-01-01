import HookCubic

/-!
# A short integer certificate for the initial rows

Evaluate numerator and denominator at 2^64. In the lower half, the
coefficients of the difference polynomial are small enough to read
as ordinary unsigned digits. A check on those digits proves this
without assuming positivity or a global bound on the distribution.
To check strict growth, take one unit off each difference from the
second step on before testing the digits.
-/

namespace HookAudit.Seven.Packed

def base : ℤ := 18446744073709551616

def weight : List ℕ → ℤ
  | [] => 1
  | h :: hs => (1-base^h)*weight hs

def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => 281474976710655 + 18446744073709551616 * mask n

def pack : ℕ → Seq → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + base * pack n (fun i => f (i+1))

def adjustment (b : Prop) [Decidable b] (i : ℕ) : ℤ :=
  if b ∧ 2 ≤ i then -1 else 0

def check (N H : List ℕ) (K : ℕ) (b : Prop) [Decidable b] : Prop :=
  let t := pack (K+1) (adjustment b)
  let w := ((weight N / weight H + t) % base^(K+1)).toNat
  (weight H * ((w:ℤ)-t) - weight N) % base^(K+1) = 0 ∧ w &&& mask (K+1) = w

instance (N H : List ℕ) (K : ℕ) (b : Prop) [Decidable b] : Decidable (check N H K b) := by
  unfold check
  infer_instance

/-- The first n signed digits f of w. There is no restriction on the
remaining integer, and the digits may initially be outside the base. -/
def Enc : ℕ → Seq → ℤ → Prop
  | 0, _, _ => True
  | n+1, f, w => ∃ q, w = f 0 + base*q ∧ Enc n (fun i => f (i+1)) q

variable {n : ℕ} {f g : Seq} {w v : ℤ}

private theorem Enc.shorten (h : Enc (n+1) f w) : Enc n f w := by
  induction n generalizing f w with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨a,e,s⟩ := h
    exact ⟨a,e,ih s⟩

private theorem Enc.sub (a : Enc n f w) (b : Enc n g v) :
    Enc n (fun i => f i - g i) (w-v) := by
  induction n generalizing f g w v with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨p,rfl,ap⟩ := a
    obtain ⟨q,rfl,bq⟩ := b
    exact ⟨p-q,by simp only [mul_sub]; omega,ih ap bq⟩

private def delay (h : ℕ) (f : Seq) (k : ℕ) : ℤ := if h ≤ k then f (k-h) else 0

private theorem Enc.delay (a : Enc n f w) (h : ℕ) :
    Enc n (Packed.delay h f) (base^h*w) := by
  induction h with
  | zero =>
    have e : Packed.delay 0 f = f := by funext j; simp [Packed.delay]
    simpa [e] using a
  | succ h ih =>
    cases n with
    | zero => exact True.intro
    | succ n =>
      refine ⟨base^h*w,?_,?_⟩
      · simp [Packed.delay,pow_succ',mul_assoc]
      simp only [Packed.delay,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      exact ih.shorten

private theorem Enc.prod (a : Enc n f w) (H : List ℕ) :
    Enc n (factors H f) (weight H*w) := by
  induction H with
  | nil => simpa [weight,factors]
  | cons h H ih =>
    rw [factors,← factors_comm,weight,mul_assoc,sub_mul,one_mul]
    exact ih.sub (ih.delay h)

private theorem initial (n : ℕ) : Enc n start 1 := by
  have z (m : ℕ) : Enc m (fun _ => 0) 0 := by
    induction m with
    | zero => exact True.intro
    | succ m ih => exact ⟨0,by simp,ih⟩
  cases n with
  | zero => exact True.intro
  | succ n => exact ⟨0,by simp [start],by simpa [start] using z n⟩


private theorem digits {w : ℕ} (a : w &&& mask n = w) :
    ∃ g : Seq, Enc n g w ∧ ∀ i < n, 0 ≤ g i ∧ g i ≤ 281474976710656 := by
  induction n generalizing w with
  | zero => exact ⟨fun _ => 0,True.intro,by simp⟩
  | succ n ih =>
    have rest := congrArg (fun k : ℕ => k / 2^64) a
    have low := congrArg (fun k : ℕ => k % 2^64) a
    have r : mask (n+1) / 2^64 = mask n := by rw [mask]; omega
    have s : mask (n+1) % 2^64 = 281474976710655 := by rw [mask]; omega
    change (w &&& mask (n+1)) / 2^64 = _ at rest
    change (w &&& mask (n+1)) % 2^64 = _ at low
    rw [Nat.and_div_two_pow,r] at rest
    rw [Nat.and_mod_two_pow,s] at low
    have bound : w % 2^64 < 2^48 := by
      rw [← low]
      exact Nat.and_lt_two_pow _ (by decide)
    obtain ⟨f,h,e⟩ := ih rest
    let g : Seq := fun i => if i = 0 then (w % 2^64 : ℕ) else f (i-1)
    refine ⟨g,⟨(w / 2^64 : ℕ),?_,?_⟩,?_⟩
    · simp only [g,ite_true,base]
      omega
    · simpa [g] using h
    intro i il
    cases i with
    | zero => simp only [g,ite_true]; omega
    | succ i => simpa [g] using e i (by omega)

/-- Carry-free uniqueness when comparing two signed expansions. -/
private theorem unique (a : Enc n f w) (z : base^n ∣ w)
    (bound : ∀ i < n, -base < f i ∧ f i < base) : ∀ i < n, f i = 0 := by
  induction n generalizing f w with
  | zero => simp
  | succ n ih =>
    obtain ⟨q,rfl,hq⟩ := a
    obtain ⟨m,eq⟩ := z
    rw [pow_succ',mul_assoc] at eq
    have e := bound 0 (by omega)
    have zero : f 0 = 0 := by unfold base at e eq; omega
    have div : base^n ∣ q := by
      refine ⟨m,?_⟩
      rw [zero,zero_add] at eq
      exact mul_left_cancel₀ (by decide : base ≠ 0) eq
    intro i hi
    cases i with
    | zero => exact zero
    | succ i => exact ih hq div (fun j hj => bound (j+1) (by omega)) i (by omega)

private theorem bounded (H : List ℕ) (b : ℤ) (pos : 0 ≤ b)
    (h : ∀ i < n, -b ≤ f i ∧ f i ≤ b) :
    ∀ i < n, -(2^H.length*b) ≤ factors H f i ∧ factors H f i ≤ 2^H.length*b := by
  induction H with
  | nil => simpa [factors] using h
  | cons a H ih =>
    intro i hi
    have m := ih i hi
    have nn : 0 ≤ 2^H.length*b := mul_nonneg (pow_nonneg (by decide) _) pos
    rw [List.length_cons,pow_succ',mul_assoc,factors,← factors_comm,diff]
    split
    · have t := ih (i-a) (by omega)
      omega
    · omega

private theorem packed (n : ℕ) (f : Seq) : Enc n f (pack n f) := by
  induction n generalizing f with
  | zero => exact True.intro
  | succ n ih => exact ⟨_,rfl,ih _⟩

theorem correct {N H : List ℕ} {K : ℕ} {b : Prop} [Decidable b] (ok : check N H K b)
    (lenN : N.length = 7) (lenH : H.length = 6) (pos : ∀ h ∈ H, 0 < h)
    (a : Seq) (formula : factors H a = factors N start) :
    ∀ i ≤ K, 0 ≤ a i ∧ (b → 2 ≤ i → 0 < a i) := by
  obtain ⟨eq,bits⟩ := ok
  obtain ⟨d,w,h⟩ := digits bits
  let g := fun i => d i - adjustment b i
  have decoded := w.sub (packed (K+1) (adjustment b))
  have e := (decoded.prod H).sub ((initial (K+1)).prod N)
  rw [mul_one] at e
  have small : ∀ i < K+1, -base < factors H g i - factors N start i ∧
      factors H g i - factors N start i < base := by
    have l := bounded (f := g) (n := K+1) H 281474976710657 (by decide)
      (by
        intro i hi
        have := h i hi
        unfold g adjustment
        split <;> omega)
    have r := bounded (f := start) (n := K+1) N 1 (by decide)
      (by intro i hi; unfold start; split <;> decide)
    rw [lenH] at l
    rw [lenN] at r
    intro i hi
    have := l i hi
    have := r i hi
    unfold base
    omega
  have same := unique e (Int.dvd_of_emod_eq_zero eq) small
  have agree : Agree 0 K (factors H g) (factors H a) := by
    rw [formula]
    intro i hi
    rw [sub_eq_zero.mp (same i (by omega))]
  intro i hi
  rw [← Int.modEq_zero_iff.mp (cancel_all pos agree i hi)]
  have := (h i (by omega)).1
  unfold g adjustment
  split
  · exact ⟨by omega,fun _ _ => by omega⟩
  · rename_i e
    exact ⟨by omega,fun x y => False.elim (e ⟨x,y⟩)⟩

end HookAudit.Seven.Packed
