import Conjectures.CompoundTraceOraclePackets

/-! Multiplication counts and intermediate bit lengths for the integer
matrix and scale factor in each query. -/

namespace CompoundTrace.RandomTape.Products
open Finset IntegerQuery

structure Item where
  value : ℕ
  count : ℕ
  peak : ℕ

def number (x : ℕ) : Item := ⟨x,0,x.size⟩

def multiply (x y : Item) : Item :=
  let z := x.value * y.value
  ⟨z,x.count+y.count+1,max z.size (max x.peak y.peak)⟩

def product : (n : ℕ) → (Fin n → Item) → Item
  | 0, _ => number 1
  | n+1, f => multiply (f 0) (product n fun i => f i.succ)

variable {n b c : ℕ}

theorem product_eq (f : Fin n → Item) :
    (product n f).value = ∏ i, (f i).value := by
  induction n with
  | zero => simp [product,number]
  | succ n ih => rw [Fin.prod_univ_succ,product]; exact congrArg ((f 0).value * ·) (ih _)

theorem product_count {f : Fin n → Item} (hc : ∀ i, (f i).count = c) :
    (product n f).count = n*(c+1) := by
  induction n with
  | zero => simp [product,number]
  | succ n ih =>
    have h := ih (f:=fun i => f i.succ) fun i => hc i.succ
    simp only [product,multiply,h,hc,Nat.succ_mul]
    omega

def Fits (x : Item) (B : ℕ) := x.value.size ≤ B ∧ x.peak ≤ B

theorem product_fits {f : Fin n → Item} (hb : ∀ i, Fits (f i) b) :
    Fits (product n f) (n*b+1) := by
  induction n with
  | zero => simp [Fits,product,number]
  | succ n ih =>
    obtain ⟨hx,hx'⟩ := hb 0
    obtain ⟨hy,hy'⟩ := ih (f:=fun i => f i.succ) fun i => hb i.succ
    have hp : ((f 0).value * (product n fun i => f i.succ).value).size ≤ (n+1)*b+1 := by
      rw [Nat.size_le,show (n+1)*b+1 = b+(n*b+1) by rw [Nat.succ_mul]; omega,pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp hx) (Nat.size_le.mp hy)
    refine ⟨hp,max_le hp (max_le ?_ ?_)⟩
    · refine hx'.trans ?_
      rw [Nat.succ_mul]
      omega
    refine hy'.trans ?_
    rw [Nat.succ_mul]
    omega

variable {J : Type} [DecidableEq J] (e : J ≃ Fin n) (D : J → J → ℚ)

def cell (i j : Fin n) :=
  product n fun t =>
    let q := D (e.symm t) (e.symm j)
    number (if t = i then q.num.natAbs else q.den)

def factor (j : Fin n) :=
  product n fun i => number (D (e.symm i) (e.symm j)).den

def overall := product n (factor e D)

omit [DecidableEq J] in
theorem cell_count (i j : Fin n) : (cell e D i j).count = n := by
  unfold cell
  simpa using product_count (f:=fun t =>
    let q := D (e.symm t) (e.symm j)
    number (if t = i then q.num.natAbs else q.den)) (c:=0) fun _ => rfl

omit [DecidableEq J] in
theorem factor_count (j : Fin n) : (factor e D j).count = n := by
  unfold factor
  simpa using product_count (f:=fun i => number (D (e.symm i) (e.symm j)).den)
    (c:=0) fun _ => rfl

omit [DecidableEq J] in
theorem overall_count : (overall e D).count = n*(n+1) :=
  product_count (factor_count e D)

variable [Fintype J]

theorem cell_eq (i j : Fin n) :
    (cell e D i j).value = integer D (e.symm i) (e.symm j) := by
  rw [cell,product_eq,integer]
  refine Fintype.prod_equiv e.symm _ _ fun t => ?_
  simp only [number,Equiv.apply_eq_iff_eq]

omit [DecidableEq J] in
theorem factor_eq (j : Fin n) :
    (factor e D j).value = column D (e.symm j) := by
  rw [factor,product_eq,column]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

omit [DecidableEq J] in
theorem overall_eq : (overall e D).value = scale D := by
  rw [overall,product_eq,scale]
  exact Fintype.prod_equiv e.symm _ _ (factor_eq e D)

omit [DecidableEq J] in
private theorem sizes (i j : J) :
    max (D i j).num.natAbs.size (D i j).den.size ≤ digits D :=
  le_trans (le_sup (f:=fun j => max (D i j).num.natAbs.size (D i j).den.size) (mem_univ j))
    (le_sup (f:=fun i => univ.sup fun j => max (D i j).num.natAbs.size (D i j).den.size) (mem_univ i))

omit [DecidableEq J] in
theorem cell_fits (i j : Fin n) :
    Fits (cell e D i j) (n*digits D+1) := by
  apply product_fits
  intro t
  obtain ⟨hn,hd⟩ := max_le_iff.mp (sizes D (e.symm t) (e.symm j))
  dsimp only
  split
  · exact ⟨hn,hn⟩
  exact ⟨hd,hd⟩

omit [DecidableEq J] in
theorem overall_fits :
    Fits (overall e D) (n*(n*digits D+1)+1) := by
  apply product_fits
  intro j
  apply product_fits
  intro i
  have h := (max_le_iff.mp (sizes D (e.symm i) (e.symm j))).2
  exact ⟨h,h⟩

end CompoundTrace.RandomTape.Products
