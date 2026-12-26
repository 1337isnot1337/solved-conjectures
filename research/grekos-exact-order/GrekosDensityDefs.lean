import GrekosDensity
import Conjectures.GrekosUniformSides

/-! Fixed-size tuple arrays for the quantitative deletion bound. -/
namespace GrekosDensity
open GrekosOrderGrowth.Uniform GrekosGroupOrders
open Pointwise
noncomputable section

abbrev Grid (m : ℕ) := Fin (d m) → Fin (m+1)
abbrev Row (H : Type*) (n : ℕ) := Fin n → H
abbrev Entry (H : Type*) (n m : ℕ) := Row H n → Grid m → H

theorem card_grid (m : ℕ) : Fintype.card (Grid m) = G m := by
  simp [Grid, G]

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ}

def guardSet (pool : Finset H) (S : Fin n → Finset H) :=
  pool ∪ Finset.univ.biUnion S

def Valid {α : Type*} (guard : Finset H) (A : Set H) (m : ℕ)
    (U : Finset α) (M : α → Finset (Grid m)) (f : α → Grid m → H) : Prop :=
  ∀ t ∈ U, ∀ w ∈ M t, f t w ∈ Sums A m ∧ f t w ∉ Sums (↑guard : Set H) m

def Positive (I : Finset (Fin n)) (f : Entry H n m) : Prop :=
  ∀ t w, ∀ i ∈ I, ∀ c, f (Function.update t i c) w + t i = f t w + c

/-- A label quota (a,b) means a ≤ b times the number of surviving labels. -/
abbrev Quota := ℕ × ℕ

def keep (m : ℕ) := P m - (m-1)
def gain (m : ℕ) := P m + (2*b m+3)*(m-1)
def decay (m : ℕ) (q : Quota) : Quota := (keep m*q.1,P m*q.2)
def enlarge (m : ℕ) (q : Quota) : Quota := (gain m*q.1,P m*q.2)
def cycleQ (m : ℕ) (q : Quota) := decay m (decay m (enlarge m q))
def seed (m j : ℕ) : Quota := (keep m ^ (Z m+j) * G m,P m ^ (Z m+j))
def after (m j : ℕ) : Quota :=
  ((keep m ^ 2 * gain m)^j * (seed m (L m)).1,
    (P m ^ 3)^j * (seed m (L m)).2)

/-- Absorb a factor of two in the initial quota by charging P virtual losses. -/
theorem seed_half (hm : 2 ≤ m) (hb : 2 ≤ b m) :
    2*keep m ^ Z m ≤ P m ^ Z m := by
  let k := keep m
  have hp := (sizes hm).1
  have h₁ : 0 < k := by unfold k keep; omega
  have h₂ : k+1 ≤ P m := by unfold k keep; omega
  have bern (j : ℕ) : (k+j)*k^j ≤ k*(k+1)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      nlinarith only [Nat.mul_le_mul_right (k+1) ih, Nat.zero_le (j*k^j)]
  have cost : 2*k^(P m) ≤ P m^(P m) := by
    apply Nat.le_of_mul_le_mul_left _ h₁
    calc
      _ = (k+k)*k^(P m) := by ring
      _ ≤ (k+P m)*k^(P m) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ k*(k+1)^(P m) := bern _
      _ ≤ k*P m^(P m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
  simpa only [Z, hb, ↓reduceIte] using cost

open scoped Classical in
def neighbors (S : Finset (Grid m)) : Finset (Grid m) :=
  Finset.univ.filter fun w => ∃ v ∈ S, v = w ∨
    ∃ (i : Fin (d m)) (r : Fin (m+1)), Function.update v i r = w ∧
      (v i).val ≤ r.val + 1 ∧ r.val ≤ (v i).val + 1

def AtDensity (pool : Finset H) (A : Set H) (m : ℕ) (S : Fin n → Finset H)
    (den : ℕ) (q : Quota) (f : Entry H n m) : Prop :=
  ∃ (z : H) (U : Finset (Row H n)) (M : Row H n → Finset (Grid m)),
    U ⊆ Fintype.piFinset S ∧ N m ^ n ≤ den * U.card ∧
    (∀ t ∈ U, (M t).Nonempty ∧ q.1 ≤ q.2 * (M t).card) ∧
    Valid (guardSet pool S) A m U M (fun t w => z + f t w)

abbrev Active (pool : Finset H) (A : Set H) (m : ℕ) (S : Fin n → Finset H) (j : ℕ) :=
  AtDensity pool A m S (D m j)

/-- A single choice of a common label set may precede the next insertion. -/
abbrev Relaxed (pool : Finset H) (A : Set H) (m : ℕ) (S : Fin n → Finset H) (j : ℕ) :=
  AtDensity pool A m S (2^(G m) * D m j)

theorem relax {pool : Finset H} {A : Set H} {S : Fin n → Finset H}
    {j : ℕ} {q : Quota} {f : Entry H n m} (act : Active pool A m S j q f) :
    Relaxed pool A m S j q f := by
  obtain ⟨z,U,M,hU,hu,hM,hf⟩ := act
  exact ⟨z,U,M,hU,hu.trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by positivity))),hM,hf⟩

def Q (m n p : ℕ) := p * 2^(G m) * N m ^ (n-1)
def R (m p : ℕ) := p * N m
def discarded (m n : ℕ) := (1+m*G m)*N m^n

def PairRule (m : ℕ) (S : Fin n → Finset H) : Prop :=
  ∀ (I : Finset (Fin n)) (U : Finset (Row H n))
    (M : Row H n → Finset (Grid m)) (i : Row H n → Fin n) (F : Row H n → Finset H),
    I.Nonempty → U ⊆ Fintype.piFinset S →
    (∀ t ∈ U, i t ∈ I) → (∀ t ∈ U, (F t).card ≤ m*G m) →
    2 * Q m n I.card * discarded m n ≤ U.card^2 →
    ∃ (c : H) (V : Finset (Row H n)), (∃ k, c ∈ S k) ∧ V ⊆ U ∧
      U.card^2 ≤ 2 * Q m n I.card * R m I.card * V.card ∧
      ∀ t ∈ V, c ≠ t (i t) ∧ c ∉ F t ∧
        let t' := Function.update t (i t) c
        t' ∈ U ∧ M t' = M t ∧ i t' = i t

def LossStep (m p : ℕ) (q q' : Quota) : Prop :=
  q' = (0,1) ∨ (p = P m ∧ q' = decay m q)

structure Moves (pool : Finset H) (A : Set H) (m : ℕ) (S : Fin n → Finset H) : Prop where
  start : ∀ f : Entry H n m, (∀ t ∈ Fintype.piFinset S, ∀ w, f t w ∈ Sums A m) →
    Active pool A m S 0 (0,1) f
  step : ∀ {j : ℕ} {loss loss' : Quota} {f : Entry H n m} (I : Finset (Fin n)) (v : Entry H n m),
    j < J m → m ≤ I.card → I.card ≤ P m → Positive I f →
    (∀ t ∈ Fintype.piFinset S, ∀ w, v t w ∈ A) →
    LossStep m I.card loss loss' → Relaxed pool A m S j loss f →
    Active pool A m S (j+1) loss' (fun t w => f t w - v t w) ∧
    Active pool A m S (j+1) loss' (fun t w => -(f t w - v t w))

end
end GrekosDensity
