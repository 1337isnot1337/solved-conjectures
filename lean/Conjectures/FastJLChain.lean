import Conjectures.FastJLRemove
import Conjectures.FastJLSignedPair

/-! Signs at every cut, including the input and output. -/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

abbrev Rolls (I : Type) (n : ℕ) := Fin (n+1) → Signs I
def Test {I : Type} [Fintype I] (A : Rotation I) (x y : V I) (t : ℝ) :=
  |ip (A.act x) y| ≤ t
def leak (r : ℕ) (ρ : ℝ) := 2 * exp (-(ρ^2 * r / 2))

variable {I : Type} [Fintype I] {r n m : ℕ} {ρ t u : ℝ} {x y z : V I}
variable {A : Rotation I}

theorem Test.mono (h : Test A x y t) (ht : t ≤ u) : Test A x y u := le_trans h ht
theorem Test.add (hx : Test A x y t) (hz : Test A z y u) : Test A (x+z) y (t+u) := by
  rw [Test,A.forward.map_add,ip_add]
  exact (abs_add_le _ _).trans (add_le_add hx hz)
theorem Test.small (hx : len x ≤ t) (hy : len y ≤ 1) : Test A x y t :=
  (cs _ _).trans ((mul_le_of_le_one_right (len_nn _) hy).trans ((A.lengths x).le.trans hx))

theorem leak_pos (r : ℕ) (ρ : ℝ) : 0 < leak r ρ := by unfold leak; positivity

theorem risk.cons (P : Rolls I n → Prop)
    (h : ∀ a : Signs I, risk (fun w : Fin n → Signs I => P (Fin.cons a w)) ≤ t) :
    risk P ≤ t := by
  rw [risk,avg_succ]
  exact avg_le h

namespace Layer
variable (L : Layer I r ρ)

def chain : (n : ℕ) → Rolls I n → Rotation I
  | 0,w => flip (w 0)
  | n+1,w => ((flip (w 0)).seq L.A).seq (chain n (Fin.tail w))

def suffix (m : ℕ) : (n : ℕ) → Rolls I (m+n) → Rotation I
  | 0,w => L.chain m w
  | n+1,w => suffix m n (Fin.tail w)

def rest : (n : ℕ) → (Fin n → Signs I) → Rotation I
  | 0,_ => Rotation.ident _
  | n+1,w => L.A.seq (L.chain n w)

theorem chain_start (n : ℕ) (a : Signs I) (w : Fin n → Signs I) (x : V I) :
    (L.chain n (Fin.cons a w)).act x = (L.rest n w).act ((flip a).act x) := by
  cases n <;> simp [chain,rest,Rotation.ident,Rotation.seq]

theorem chain_step (n : ℕ) (a : Signs I) (w : Rolls I n) (x : V I) :
    (L.chain (n+1) (Fin.cons a w)).act x =
      (L.chain n w).act (L.A.act ((flip a).act x)) := by
  simp [chain,Rotation.seq]

theorem suffix_step (m n : ℕ) (a : Signs I) (w : Rolls I (m+n)) :
    L.suffix m (n+1) (Fin.cons a w) = L.suffix m n w := by simp [suffix]

theorem chain_cost (n : ℕ) (w : Rolls I n) :
    (L.chain n w).cost = n*L.A.cost + (n+1)*Fintype.card I := by
  induction n with
  | zero => simp [chain,flip]
  | succ n ih =>
    rw [chain]
    change Fintype.card I + L.A.cost + (L.chain n (Fin.tail w)).cost = _
    rw [ih,Nat.cast_succ]
    ring

theorem light (n : ℕ) (hr : 0 < r) (hρ : 0 ≤ ρ) (x : V I) (hy : len y ≤ 1) :
    risk (fun w => Test (L.chain n w) (trim r 1 x) y ρ) ≤ leak r ρ := by
  rw [risk,avg_succ,avg_swap]
  apply avg_le
  intro w
  simp only [Test,chain_start,Rotation.adj (L.rest n w),not_le]
  have ht : len ((L.rest n w).rev y) ≤ 1 := ((L.rest n w).tr.lengths y).le.trans hy
  exact sign_bound (coeff_flat (trim_sq r 1 x) ht (by positivity))
    (by positivity) hρ (by field_simp; exact le_rfl)

end Layer
end
end FastJL
