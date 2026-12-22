import Conjectures.StrongSixSeparation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the slopes in the strong six-cycle construction

We construct the ordinary digits, allow arbitrary choices for all
interior carries and auxiliary entries, and count the matrices by
recovering their row parameters and their free tail.
-/

namespace StrongSixShift
open Finset Matrix

variable {Z M H S U F : Type}

section Count

variable [Zero F]

/-- Assemble the slope from a tuple of parameters and a free tail. -/
def assemble (φ : Z → S ⊕ U → F) (t : (M → Z) × (Option H → U → F)) : rowSlopes M H φ :=
  ⟨Matrix.of (Sum.elim (φ ∘ t.1) (fun j => Sum.elim (fun _ => 0) (t.2 j))),
    fun i => ⟨t.1 i,rfl⟩,fun _ _ => rfl⟩

theorem assemble_bijective {φ : Z → S ⊕ U → F} (h : Function.Injective φ) :
    Function.Bijective (assemble (M := M) (H := H) φ) := by
  constructor
  · intro x y eq
    apply Prod.ext
    · funext i
      apply h
      exact congrArg (fun B : rowSlopes M H φ => B.val (.inl i)) eq
    · funext j u
      exact congrArg (fun B : rowSlopes M H φ => B.val (.inr j) (.inr u)) eq
  · rintro ⟨A,hA⟩
    choose z hz using hA.1
    refine ⟨(z, fun j u => A (.inr j) (.inr u)),?_⟩
    apply Subtype.ext
    ext i s
    cases i with
    | inl i => exact (congrFun (hz i) s).symm
    | inr j =>
      cases s with
      | inl s => exact (hA.2 j s).symm
      | inr u => rfl

theorem card_rowSlopes (M H : Type) [Fintype M] [Fintype H]
    [Fintype Z] [Fintype U] [Fintype F] {φ : Z → S ⊕ U → F} (h : Function.Injective φ) :
    Nat.card (rowSlopes M H φ) =
      Fintype.card Z ^ Fintype.card M *
        Fintype.card F ^ ((Fintype.card H + 1) * Fintype.card U) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ (assemble_bijective (M := M) (H := H) h)),
    Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_option,← pow_mul,mul_comm (Fintype.card U)]

end Count

/-- Ordinary base-b digits, starting with the units digit. -/
def ordinary (b x : ℤ) (i : ℕ) := x / b^i % b

theorem ordinary_recombine {b x : ℤ} {n : ℕ} (hb : 0 < b) (hx : 0 ≤ x) (hn : x < b^n) :
    ∑ i ∈ range n, b^i * ordinary b x i = x := by
  have step (i : ℕ) : b^i * ordinary b x i =
      b^i*(x/b^i) - b^(i+1)*(x/b^(i+1)) := by
    have eq := Int.emod_add_mul_ediv (x/b^i) b
    rw [Int.ediv_ediv_of_nonneg (pow_nonneg hb.le _),← pow_succ] at eq
    rw [show ordinary b x i = x/b^i - b*(x/b^(i+1)) from eq_sub_of_add_eq eq,pow_succ]
    ring
  simp_rw [step]
  rw [sum_range_sub' (fun i => b^i*(x/b^i)),Int.ediv_eq_zero_of_lt hx hn]
  simp

variable {A b h : ℕ}

/-- A coordinate has h digits and the squared norm has 2h digits. -/
def blockLength (h : ℕ) : Option H → ℕ
  | some _ => h
  | none => 2*h

/-- Extend a choice of interior carries by zeros at both ends. -/
def blockCarry {n : ℕ} (c : Fin (n-1) → Fin b) (i : ℕ) : ℤ :=
  if hi : 0 < i ∧ i < n then ((c ⟨i-1,by omega⟩).val : ℤ) else 0

private theorem carry_bound {n : ℕ} (hb : 0 < b) (c : Fin (n-1) → Fin b) (i : ℕ) :
    0 ≤ blockCarry (n := n) c i ∧ blockCarry (n := n) c i < b := by
  unfold blockCarry
  split
  · next hi =>
      have := (c ⟨i-1,by omega⟩).isLt
      omega
  · omega

def coordinates (z : H → Fin A) (j : H) : ℤ := (z j).val

private theorem coordinates_inj : Function.Injective (coordinates (H := H) (A := A)) := by
  intro z w eq
  funext j
  apply Fin.ext
  exact Int.ofNat_inj.mp (congrFun eq j)

private theorem weight_bound (hA : 0 < A) (z : H → Fin A) (j : Option H) :
    |weight (coordinates z) j| ≤ A := by
  cases j with
  | none => simp only [weight,abs_one]; omega
  | some j =>
    have := (z j).isLt
    simp only [weight,coordinates,abs_of_nonneg (Int.natCast_nonneg _)]
    omega

variable [Fintype H]

private theorem fits (hcoord : (A : ℤ) ≤ (b : ℤ)^h)
    (henergy : (Fintype.card H : ℤ) * (A : ℤ)^2 < (b : ℤ)^(2*h))
    (z : H → Fin A) (j : Option H) :
    0 ≤ encoded (coordinates z) j ∧ encoded (coordinates z) j < (b : ℤ)^blockLength h j := by
  cases j with
  | some j =>
    exact ⟨Int.natCast_nonneg _,(Int.ofNat_lt.mpr (z j).isLt).trans_le hcoord⟩
  | none =>
    refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),lt_of_le_of_lt ?_ henergy⟩
    calc
      _ ≤ ∑ _j : H, (A : ℤ)^2 := sum_le_sum (fun j _ =>
        pow_le_pow_left₀ (Int.natCast_nonneg _) (Int.ofNat_le.mpr (z j).isLt.le) _)
      _ = _ := by simp

abbrev Blocks (H : Type) (h : ℕ) := Σ j : Option H, Fin (blockLength h j)

abbrev Carries (H : Type) (A b h : ℕ) :=
  (H → Fin A) → (j : Option H) → Fin (blockLength h j - 1) → Fin b

/-- Each parameter has one row with signed digit blocks and auxiliary columns. -/
def slopeTable [Field F] (c : Carries H A b h) (aux : (H → Fin A) → U → F)
    (z : H → Fin A) : Blocks H h ⊕ U → F :=
  Sum.elim (fun s => (signed b (ordinary b (encoded (coordinates z) s.1))
    (blockCarry (n := blockLength h s.1) (c z s.1)) s.2.val : F)) (aux z)

variable [Field F] {p : ℕ} [CharP F p]

/-- Signed digits can be recovered before recombining the coordinates. -/
theorem slopeTable_injective (c : Carries H A b h) (aux : (H → Fin A) → U → F)
    (hb : 0 < b) (hcoord : (A : ℤ) ≤ (b : ℤ)^h) (hp : 2*(b : ℤ)^2 < p) :
    Function.Injective (slopeTable c aux) := by
  have hb' : (0 : ℤ) < b := Int.ofNat_lt.mpr hb
  intro z w eq
  funext j
  let d (t : H → Fin A) := ordinary b (t j).val
  let carry (t : H → Fin A) := blockCarry (n := h) (c t (some j))
  have decode (t : H → Fin A) :
      ∑ i ∈ range h, (b : ℤ)^i*signed b (d t) (carry t) i = (t j).val := by
    rw [recombine b (by simp [carry,blockCarry]) (by simp [carry,blockCarry])]
    exact ordinary_recombine hb' (Int.natCast_nonneg _)
      ((Int.ofNat_lt.mpr (t j).isLt).trans_le hcoord)
  have size (t : H → Fin A) (i : ℕ) (hi : i < h) :
      |signed b (d t) (carry t) i| ≤ (b : ℤ)^2 :=
    signed_bound hi (fun _ _ => ⟨Int.emod_nonneg _ hb'.ne',Int.emod_lt_of_pos _ hb'⟩)
      (fun i _ => carry_bound (n := h) hb (c t (some j)) i)
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [← decode z,← decode w]
  refine sum_congr rfl (fun i hi => congrArg ((b : ℤ)^i * ·) ?_)
  have hi' := mem_range.mp hi
  have he : (signed b (d z) (carry z) i : F) = (signed b (d w) (carry w) i : F) :=
    congrFun eq (.inl ⟨some j,⟨i,hi'⟩⟩)
  have hz := abs_le.mp (size z i hi')
  have hw := abs_le.mp (size w i hi')
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff F p _).mp (by rw [Int.cast_sub,he,sub_self]))
  omega

/-- The slope family for any frozen table under the explicit finite
bounds on coordinate capacity, energy capacity, and field size. -/
theorem slopeTable_count (M : Type) [Fintype M] [Nonempty M] [DecidableEq H]
    [Fintype U] [Fintype F] (c : Carries H A b h) (aux : (H → Fin A) → U → F)
    (hA : 0 < A) (hb : 0 < b) (hcoord : (A : ℤ) ≤ (b : ℤ)^h)
    (henergy : (Fintype.card H : ℤ) * (A : ℤ)^2 < (b : ℤ)^(2*h))
    (hp : 2 * (Fintype.card M : ℤ) * (A*(b : ℤ)^2) < p) :
    Separates (Option H) (rowSlopes M H (slopeTable c aux)) ∧
      Nat.card (rowSlopes M H (slopeTable c aux)) =
        A ^ (Fintype.card H * Fintype.card M) *
          Fintype.card F ^ ((Fintype.card H + 1) * Fintype.card U) := by
  have hb' : (0 : ℤ) < b := Int.ofNat_lt.mpr hb
  constructor
  · refine separates_signed M (blockLength h) (slopeTable c aux) coordinates coordinates_inj b
      (fun z j => ordinary b (encoded (coordinates z) j))
      (fun z j => blockCarry (n := blockLength h j) (c z j))
      (fun _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ (weight_bound hA) hp
    · intro z j
      exact ordinary_recombine hb' (fits hcoord henergy z j).1 (fits hcoord henergy z j).2
    · exact fun _ _ _ _ => ⟨Int.emod_nonneg _ hb'.ne',Int.emod_lt_of_pos _ hb'⟩
    · exact fun z j i _ => carry_bound (n := blockLength h j) hb (c z j) i
    · simp [blockCarry]
    · simp [blockCarry]
  · have hsmall : 2*(b : ℤ)^2 < p := by
      apply lt_of_le_of_lt _ hp
      have ha : (1 : ℤ) ≤ A := Int.ofNat_le.mpr hA
      have hm : (1 : ℤ) ≤ Fintype.card M := Int.ofNat_le.mpr Fintype.card_pos
      have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg (b : ℤ))
      have h₂ := mul_le_mul_of_nonneg_right hm
        (mul_nonneg (Int.natCast_nonneg A) (sq_nonneg (b : ℤ)))
      rw [one_mul] at h₁ h₂
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (by decide)
    rw [card_rowSlopes M H (slopeTable_injective c aux hb hcoord hsmall),
      Fintype.card_fun,Fintype.card_fin,← pow_mul]

/-- For the dimensions of Lemma 2 and the floor choice of A, the
upper bound is N. The lower bound is N times (A/(A+1))^((k-1)m),
written without division. -/
theorem slope_size_bounds {k m u A q : ℕ} (hk : 0 < k) (hm : m = k^6)
    (hu : u = (2*k-1)*k^4+k) (ha : A^k ≤ q^(k-1)) (ha' : q^(k-1) ≤ (A+1)^k) :
    let e := (k-1)*m
    let S := A^e*q^(k*u)
    let N := q^(k*(m+k))
    S ≤ N ∧ N*A^e ≤ S*(A+1)^e := by
  intro e S N
  have exponents : (k-1)*e+k*u*k = k*(m+k)*k := by
    unfold e
    rw [hm,hu]
    cases k with
    | zero => omega
    | succ i =>
      rw [Nat.succ_sub_one,show 2*(i+1)-1 = 2*i+1 by omega]
      ring
  have count (x : ℕ) : (x^e*q^(k*u))^k = (x^k)^e*q^(k*u*k) := by
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm e k]
  have ambient : N^k = (q^(k-1))^e*q^(k*u*k) := by
    unfold N
    rw [← pow_mul,← pow_mul,← pow_add,exponents]
  have lower : S^k ≤ N^k := by
    unfold S
    rw [count,ambient]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
  have upper : N^k ≤ ((A+1)^e*q^(k*u))^k := by
    rw [count,ambient]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha' _)
  have hN : N ≤ (A+1)^e*q^(k*u) :=
    le_of_not_gt fun h => upper.not_gt (Nat.pow_lt_pow_left h hk.ne')
  refine ⟨le_of_not_gt fun h => lower.not_gt (Nat.pow_lt_pow_left h hk.ne'),?_⟩
  exact (Nat.mul_le_mul_right _ hN).trans_eq (by unfold S; ac_rfl)

end StrongSixShift
