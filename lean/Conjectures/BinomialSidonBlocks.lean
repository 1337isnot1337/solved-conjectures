import Conjectures.NathansonSidonDigits
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-!
# Weighted sums packed without carries

The same alphabet and encoding are used in every position, including
when entries of a tuple coincide. The padding factor is independent of
the alphabet and of the length of a word.
-/

namespace BinomialSidon

open NathansonSidon Finset

variable {h s L r M a p : ℕ}

def form (c x : Fin h → ℕ) : ℕ := ∑ i, c i * x i

def pad (c : Fin h → ℕ) := (∑ i, c i) + 1

def Sidon {α : Type} (c : Fin h → ℕ) (e : α → ℕ) :=
  ∀ x y : Fin h → α, form c (e ∘ x) = form c (e ∘ y) → x = y

def Code (c : Fin h → ℕ) (s M : ℕ) : Prop :=
  ∃ e : Fin s → ℕ, (∀ i, e i < M) ∧ Sidon c e

def next (a p : ℕ) (c : Fin h → ℕ) : Fin (h+1) → ℕ :=
  Fin.cons a (fun i => p * c i)

theorem form_next (c : Fin h → ℕ) (f : Fin (h+1) → ℕ) :
    form (next a p c) f = a * f 0 + p * form c (fun i => f i.succ) := by
  simp [next,form,Fin.sum_univ_succ,Finset.mul_sum,mul_assoc]

theorem pad_pos (c : Fin h → ℕ) : 0 < pad c := Nat.succ_pos _

theorem small (c : Fin h → ℕ) {x : Fin h → ℕ}
    (b : ∀ i, x i < M) (pos : 0 < M) : form c x < pad c * M := by
  have le : form c x ≤ (∑ i, c i) * M := by
    rw [form,sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (b i).le
  rw [pad,add_mul,one_mul]
  omega

theorem form_add (c : Fin h → ℕ) (x y : Fin h → ℕ) (d : ℕ) :
    form c (fun i => x i + d * y i) = form c x + d * form c y := by
  simp only [form,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- Read the first input modulo the common divisor of the other coefficients. -/
theorem read_first {c : Fin h → ℕ} (cop : p.Coprime a)
    {x y : Fin (h+1) → ℕ} (e : form (next a p c) x = form (next a p c) y) :
    x 0 ≡ y 0 [MOD p] := by
  rw [form_next,form_next] at e
  have hmod := congrArg (· % p) e
  simp only [Nat.add_mul_mod_self_left] at hmod
  exact Nat.ModEq.cancel_left_of_coprime cop hmod

theorem separate (pos : 0 < r) {x y u v : ℕ} (hx : x < r) (hy : y < r)
    (eq : x + r * u = y + r * v) : x = y ∧ u = v := by
  have h := congrArg (· % r) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  subst y
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)⟩

def block (r : ℕ) (x : Fin L → ℕ) : ℕ := ∑ i, r ^ i.val * x i

theorem block_lt {x : Fin L → ℕ} (b : ∀ i, x i < r) : block r x < r^L :=
  pack_lt (fun i => ⟨x i,b i⟩ : Fin L → Fin r)

theorem recover_block (pos : 0 < r) {x y : Fin L → ℕ} (bx : ∀ i, x i < r)
    (by' : ∀ i, y i < r) (eq : block r x = block r y) : x = y := by
  have e : (fun i => (⟨x i,bx i⟩ : Fin r)) = fun i => (⟨y i,by' i⟩ : Fin r) :=
    pack_injective pos eq
  exact funext fun i => congrArg Fin.val (congrFun e i)

theorem block_form (c : Fin h → ℕ) (r : ℕ) (x : Fin h → Fin L → ℕ) :
    form c (fun i => block r (x i)) = block r (fun j => form c (fun i => x i j)) := by
  simp only [form,block,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem block_succ (x : Fin (L+1) → ℕ) :
    block r x = x 0 + r * block r (fun i => x i.succ) := by
  simp only [block,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
    pow_succ,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem code_of_embedding {α : Type} [Fintype α] {c : Fin h → ℕ} {e : α → ℕ}
    (size : s ≤ Fintype.card α) (bound : ∀ i, e i < M) (inj : Sidon c e) :
    Code c s M := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using size : Fintype.card (Fin s) ≤ Fintype.card α)
  refine ⟨e ∘ f,fun i => bound _,fun x y eq => ?_⟩
  have t := inj (f ∘ x) (f ∘ y) eq
  exact funext fun i => f.injective (congrFun t i)

theorem enlarge {c : Fin h → ℕ} {N : ℕ} (g : Code c s M) (le : M ≤ N) : Code c s N := by
  obtain ⟨e,b,h⟩ := g
  exact ⟨e,fun i => (b i).trans_le le,h⟩

end BinomialSidon
