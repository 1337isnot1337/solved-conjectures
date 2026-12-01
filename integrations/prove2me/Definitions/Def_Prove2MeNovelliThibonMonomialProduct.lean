import Mathlib

namespace Prove2MeNovelliThibonMonomialProduct

abbrev Shape (n : ℕ) := Fin n → Fin (n+1)
abbrev Exponent (n : ℕ) := ℤ × (Fin n → ℤ)

def Partition {n : ℕ} (shape : Shape n) : Prop :=
  Antitone shape ∧ (∑ i, (shape i).val)=n

def rowSize {n : ℕ} (shape : Shape n) (i : ℕ) : ℕ :=
  if hi : i < n then (shape ⟨i,hi⟩).val else 0

abbrev Cell {n : ℕ} (shape : Shape n) :=
  {p : Fin n × Fin n | p.2.val < (shape p.1).val}

def row {n : ℕ} {shape : Shape n} (u : Cell shape) : ℕ := u.val.1.val
def col {n : ℕ} {shape : Shape n} (u : Cell shape) : ℕ := u.val.2.val

def rowPairs {n : ℕ} (shape : Shape n) : ℕ :=
  ∑ i : Fin n, ((shape i).val).choose 2

def Attacks {n : ℕ} {shape : Shape n} (u v : Cell shape) : Prop :=
  (row u=row v ∧ col u < col v) ∨ (row u=row v+1 ∧ col v < col u)

def arm {n : ℕ} {shape : Shape n} (u : Cell shape) : ℕ := rowSize shape (row u)-col u-1

def legLabel {n : ℕ} {shape : Shape n} (u : Cell shape) : ℕ :=
  1+(Finset.univ.filter (fun v : Cell shape => row u < row v ∧ col u=col v)).card

def VertDesc {n m : ℕ} {shape : Shape n} (f : Cell shape → Fin m) (u : Cell shape) : Prop :=
  ∃ v : Cell shape, row u=row v+1 ∧ col u=col v ∧ f v < f u

noncomputable def modified {n : ℕ} (μ : Shape n) (m : ℕ) (q : ℝ) (t : ℕ → ℝ) :
    MvPolynomial (Fin m) ℝ := by
  classical
  exact ∑ f : Cell μ → Fin m,
    let U := Finset.univ.filter (VertDesc f)
    let inv := ((Finset.univ.product (Finset.univ : Finset (Cell μ))).filter
      (fun (u,v) => Attacks u v ∧ f v < f u)).card
    let k := (inv : ℤ) - ∑ u ∈ U, (arm u : ℤ)
    MvPolynomial.C (q^k*(∏ u ∈ U, t (legLabel u))) * (∏ u, MvPolynomial.X (f u))

def Semistandard {n m : ℕ} {shape : Shape n} (f : Cell shape → Fin m) : Prop :=
  (∀ u v, row u=row v → col u < col v → f u ≤ f v) ∧
  (∀ u v, col u=col v → row u < row v → f u < f v)

noncomputable def schur {n : ℕ} (shape : Shape n) (m : ℕ) : MvPolynomial (Fin m) ℝ := by
  classical
  exact ∑ f : Cell shape → Fin m, if Semistandard f then ∏ u, MvPolynomial.X (f u) else 0

noncomputable def verticalTableaux {n : ℕ} (shape : Shape n) : ℕ :=
  Set.ncard {f : Cell shape → Fin n | Function.Bijective f ∧ Semistandard f ∧
    ∃ u v : Cell shape, row u=0 ∧ row v=1 ∧ col u=0 ∧ col v=0 ∧ (f u).val=0 ∧ (f v).val=1}

noncomputable def laurentEval {n : ℕ} (c : Exponent n →₀ ℤ) (q : ℝ) (t : ℕ → ℝ) : ℝ :=
  ∑ e ∈ c.support, (c e : ℝ)*q^e.1*(∏ j : Fin n, (t (j.val+1))^(e.2 j))

def IsSchurExpansion {n : ℕ} (μ : Shape n) (c : Shape n → (Exponent n →₀ ℤ)) : Prop := by
  classical
  exact ∀ m : ℕ, n ≤ m → ∀ q : ℝ, 0 < q → ∀ t : ℕ → ℝ, (∀ j, 0 < t j) →
    modified μ m q t=∑ shape : Shape n,
      if Partition shape then MvPolynomial.C (laurentEval (c shape) q t)*schur shape m else 0

end Prove2MeNovelliThibonMonomialProduct
