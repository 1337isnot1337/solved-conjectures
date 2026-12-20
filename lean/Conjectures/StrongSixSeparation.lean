import Conjectures.StrongSixShift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Separating slopes by their encoded row parameters

The first rows are drawn from one fixed table. Its initial columns
encode integer coordinates and their squared norm by signed digits.
The remaining rows vanish on those columns. We lift the product
entries to the integers before applying the decoding weights.
-/

namespace StrongSixShift
open Finset Matrix

variable {M H Z S U F : Type}

/-- The first rows use the same table, including its auxiliary columns.
The final rows have free auxiliary columns. -/
def rowSlopes (M H : Type) [Zero F] (φ : Z → S ⊕ U → F) :
    Set (Matrix (M ⊕ Option H) (S ⊕ U) F) :=
  {A | (∀ i : M, ∃ z, A (.inl i) = φ z) ∧
    ∀ j : Option H, ∀ s : S, A (.inr j) (.inl s) = 0}

/-- The last entry is the coefficient used for the energy equation. -/
def weight (v : H → ℤ) : Option H → ℤ
  | some j => v j
  | none => 1

/-- The block labelled by none stores the squared norm. -/
def encoded [Fintype H] (v : H → ℤ) : Option H → ℤ
  | some j => v j
  | none => ∑ j, v j ^ 2

variable [Fintype M] [Fintype H]

private theorem norm_identity {v w : M → H → ℤ}
    (h : ∀ j : Option H, ∑ i, weight (v i) j * encoded (w i) j =
      ∑ i, weight (v i) j * encoded (v i) j) : w = v := by
  have ht : ∑ j, ∑ i, (w i j)^2 = ∑ j, ∑ i, (v i j)^2 := by
    rw [sum_comm,sum_comm (s := (univ : Finset H)) (t := (univ : Finset M))]
    simpa [weight,encoded] using h none
  have hc (j : H) : ∑ i, v i j * w i j = ∑ i, (v i j)^2 := by
    simpa [weight,encoded,pow_two] using h (some j)
  have hz : ∑ j, ∑ i, (w i j - v i j)^2 = 0 := by
    simp_rw [show ∀ x y : ℤ, (x-y)^2 = x^2 + y^2 - 2*(y*x) from by intros; ring,
      sum_sub_distrib,sum_add_distrib,← mul_sum,hc]
    rw [ht]
    ring
  have hz' := (sum_eq_zero_iff_of_nonneg (fun j _ => sum_nonneg
    (fun i _ => sq_nonneg (w i j - v i j)))).mp hz
  funext i j
  exact sub_eq_zero.mp ((sum_sq_eq_zero_iff _ _).mp (hz' j (mem_univ j)) i (mem_univ i))

private theorem decode {v w : M → H → ℤ} [Fintype S]
    (d e : M → S → ℤ) (read : Option H → S → ℤ)
    (hd : ∀ i j, ∑ s, read j s * d i s = encoded (v i) j)
    (he : ∀ i j, ∑ s, read j s * e i s = encoded (w i) j)
    (h : ∀ j s, ∑ i, weight (v i) j * e i s = ∑ i, weight (v i) j * d i s) :
    w = v := by
  apply norm_identity
  intro j
  have swap (f : M → S → ℤ) :
      ∑ i, weight (v i) j * (∑ s, read j s * f i s) =
        ∑ s, read j s * (∑ i, weight (v i) j * f i s) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun s _ => sum_congr rfl (fun i _ => by ring))
  simp_rw [← he,← hd,swap,h]

variable [Field F]

private theorem lift_sum {p : ℕ} [CharP F p] {B C : ℤ}
    (hp : 2 * (Fintype.card M : ℤ) * (B*C) < p)
    {a d e : M → ℤ} (ha : ∀ i, |a i| ≤ B)
    (hd : ∀ i, |d i| ≤ C) (he : ∀ i, |e i| ≤ C)
    (h : ∑ i, (a i : F) * d i = ∑ i, (a i : F) * e i) :
    ∑ i, a i * d i = ∑ i, a i * e i := by
  have bound (b : M → ℤ) (hb : ∀ i, |b i| ≤ C) :
      |∑ i, a i * b i| ≤ (Fintype.card M : ℤ) * (B*C) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : M, B*C := sum_le_sum (fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (ha i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (ha i)))
      _ = _ := by simp
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff F p _).mp (by simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul,h,
      sub_self]))
  have hd' := abs_le.mp (bound d hd)
  have he' := abs_le.mp (bound e he)
  rw [mul_assoc] at hp
  omega

variable [DecidableEq H]

private def direction (v : M → H → ℤ) : Matrix (Option H) (M ⊕ Option H) F :=
  Matrix.of fun j i => Sum.elim (fun a => (weight (v a) j : F))
    (fun k => if k = j then 1 else 0) i

private theorem direction_mul (v : M → H → ℤ) (X : Matrix (M ⊕ Option H) (S ⊕ U) F)
    (j : Option H) (s : S ⊕ U) :
    (direction (F := F) v * X) j s =
      (∑ i : M, (weight (v i) j : F) * X (.inl i) s) + X (.inr j) s := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [direction]

omit [DecidableEq H] in
private theorem invalid_row (φ : Z → S ⊕ U → F) (L : Matrix (M ⊕ Option H) (S ⊕ U) F)
    (hl : L ∉ rowSlopes M H φ) :
    ∃ D : Matrix (Option H) (M ⊕ Option H) F, D ≠ 0 ∧
      ∀ A ∈ rowSlopes M H φ, D*A ≠ D*L := by
  classical
  have bad : ∃ i, ∀ A ∈ rowSlopes M H φ, A i ≠ L i := by
    by_contra! all
    apply hl
    constructor
    · intro i
      obtain ⟨A,hA,he⟩ := all (.inl i)
      rw [← he]
      exact hA.1 i
    · intro j s
      obtain ⟨A,hA,he⟩ := all (.inr j)
      rw [← he]
      exact hA.2 j s
  obtain ⟨i,hi⟩ := bad
  let D : Matrix (Option H) (M ⊕ Option H) F := Matrix.of fun _ j => if j = i then 1 else 0
  refine ⟨D,?_,?_⟩
  · intro eq
    have := congrArg (fun B : Matrix (Option H) (M ⊕ Option H) F => B none i) eq
    simp [D] at this
  intro A hA he
  apply hi A hA
  funext s
  have := congrArg (fun B : Matrix (Option H) (S ⊕ U) F => B none s) he
  simpa [D,Matrix.mul_apply] using this

variable [Fintype S]

/-- Property 1 of Lemma 2 for every table with the stated signed digit
bounds and a linear decoding of each coordinate and the squared norm.
The dimension of the auxiliary part of the table is unrestricted. -/
theorem separates_encoded {p : ℕ} [CharP F p] (M : Type) [Fintype M]
    (φ : Z → S ⊕ U → F) (x : Z → H → ℤ) (hx : Function.Injective x)
    (d : Z → S → ℤ) (read : Option H → S → ℤ)
    (hc : ∀ z s, φ z (.inl s) = (d z s : F))
    (hr : ∀ z j, ∑ s, read j s * d z s = encoded (x z) j)
    {B C : ℤ} (hb : ∀ z j, |weight (x z) j| ≤ B) (hd : ∀ z s, |d z s| ≤ C)
    (hp : 2 * (Fintype.card M : ℤ) * (B*C) < p) :
    Separates (Option H) (rowSlopes M H φ) := by
  intro L
  by_cases hl : L ∈ rowSlopes M H φ
  case neg =>
    obtain ⟨D,hD,hd⟩ := invalid_row φ L hl
    exact ⟨D,hD,fun A hA _ _ eq _ => (hd A hA eq).elim⟩
  choose v hv using hl.1
  let D : Matrix (Option H) (M ⊕ Option H) F := direction (x ∘ v)
  have hD : D ≠ 0 := by
    intro e
    have := congrArg (fun B : Matrix (Option H) (M ⊕ Option H) F => B none (.inr none)) e
    simp [D,direction] at this
  have unique (A) (hA : A ∈ rowSlopes M H φ) (eq : D*A = D*L) : A = L := by
    choose w hw using hA.1
    have prod (j s) := congrArg (fun B : Matrix (Option H) (S ⊕ U) F => B j s) eq
    simp only [D,direction_mul,Function.comp_apply] at prod
    have h : x ∘ w = x ∘ v := by
      refine decode (d ∘ v) (d ∘ w) read (fun i => hr (v i)) (fun i => hr (w i)) ?_
      intro j s
      apply lift_sum (F := F) hp (fun i => hb (v i) j)
        (fun i => hd (w i) s) (fun i => hd (v i) s)
      simpa only [hA.2,hl.2,hw,hv,hc,add_zero] using prod j (.inl s)
    have heads (i : M) : A (.inl i) = L (.inl i) := by
      rw [hw,hv,hx (show x (w i) = x (v i) from congrFun h i)]
    ext i s
    cases i with
    | inl i => rw [heads]
    | inr j =>
      have he := prod j s
      simp only [heads] at he
      exact add_left_cancel he
  exact ⟨D,hD,fun A hA B hB e f => (unique A hA e).trans (unique B hB f).symm⟩

/-- Carry c(i+1) goes into position i and out of position i+1. -/
def signed (b : ℤ) (d c : ℕ → ℤ) (i : ℕ) := d i + b*c (i+1) - c i

theorem recombine (b : ℤ) {d c : ℕ → ℤ} {n : ℕ} (h0 : c 0 = 0) (hn : c n = 0) :
    ∑ i ∈ range n, b^i * signed b d c i = ∑ i ∈ range n, b^i * d i := by
  have h (i : ℕ) : b^i * signed b d c i =
      b^i * d i + (b^(i+1)*c (i+1) - b^i*c i) := by
    unfold signed
    rw [pow_succ]
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_range_sub (fun i => b^i*c i)]
  simp [h0,hn]

theorem signed_bound {b : ℤ} {n i : ℕ} (hi : i < n) {d c : ℕ → ℤ}
    (hd : ∀ j, j < n → 0 ≤ d j ∧ d j < b)
    (hc : ∀ j, j ≤ n → 0 ≤ c j ∧ c j < b) : |signed b d c i| ≤ b^2 := by
  obtain ⟨hd₁,hd₂⟩ := hd i hi
  obtain ⟨hc₁,hc₂⟩ := hc i hi.le
  obtain ⟨hc₃,hc₄⟩ := hc (i+1) hi
  have hb : 0 ≤ b := hd₁.trans hd₂.le
  have low := mul_nonneg hb hc₃
  have high := mul_le_mul_of_nonneg_left (show c (i+1) ≤ b-1 by omega) hb
  have big := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) hb
  rw [mul_sub,mul_one] at high
  rw [mul_one] at big
  unfold signed
  rw [abs_le,sq]
  omega

/-- For the signed blocks in the construction, separating directions
exist simultaneously for all choices of interior carries and auxiliary
entries. The strict size bound prevents wraparound in the product. -/
theorem separates_signed {p : ℕ} [CharP F p] (M : Type) [Fintype M]
    (len : Option H → ℕ) (φ : Z → (Σ j, Fin (len j)) ⊕ U → F)
    (x : Z → H → ℤ) (hx : Function.Injective x) (b : ℤ)
    (d c : Z → Option H → ℕ → ℤ)
    (hφ : ∀ z j (i : Fin (len j)), φ z (.inl ⟨j,i⟩) =
      (signed b (d z j) (c z j) i.val : F))
    (hr : ∀ z j, ∑ i ∈ range (len j), b^i*d z j i = encoded (x z) j)
    (hd : ∀ z j i, i < len j → 0 ≤ d z j i ∧ d z j i < b)
    (hc : ∀ z j i, i ≤ len j → 0 ≤ c z j i ∧ c z j i < b)
    (h0 : ∀ z j, c z j 0 = 0) (hn : ∀ z j, c z j (len j) = 0)
    {B : ℤ} (hb : ∀ z j, |weight (x z) j| ≤ B)
    (hp : 2 * (Fintype.card M : ℤ) * (B*b^2) < p) :
    Separates (Option H) (rowSlopes M H φ) := by
  let digits (z : Z) (s : Σ j, Fin (len j)) := signed b (d z s.1) (c z s.1) s.2.val
  let read (j : Option H) (s : Σ j, Fin (len j)) := if s.1 = j then b^s.2.val else 0
  refine separates_encoded M φ x hx digits read ?_ ?_ hb ?_ hp
  · rintro z ⟨j,i⟩
    exact hφ z j i
  · intro z j
    rw [Fintype.sum_sigma,sum_eq_single j]
    · simp only [read,digits,ite_true]
      rw [Fin.sum_univ_eq_sum_range (fun i => b^i * signed b (d z j) (c z j) i),
        recombine b (h0 z j) (hn z j),hr]
    · intro k _ hk
      simp [read,hk]
    · simp
  · rintro z ⟨j,i⟩
    exact signed_bound i.isLt (hd z j) (hc z j)

end StrongSixShift
