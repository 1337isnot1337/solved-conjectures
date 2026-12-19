import Conjectures.BinomialSidonBlocks

/-!
# Decoding with changing moduli

The first block stores the old letters. In each other block the digits
of one label are packed across all positions. Carries inside each of
these blocks are allowed. Cancel a whole position before reading the next.
-/

namespace BinomialSidon

variable {h s L u p a : ℕ} {c : Fin h → ℕ}
  {e : Fin s → ℕ} {d : Fin s → Fin u → Fin p}

def stripe (d : Fin s → Fin u → Fin p) (x : Fin L → Fin s) (j : Fin u) :=
  block p (fun t => (d (x t) j).val)

theorem stripe_succ (x : Fin (L+1) → Fin s) (j : Fin u) :
    stripe d x j = (d (x 0) j).val + p * stripe d (fun t => x t.succ) j :=
  block_succ _

theorem decode (pos : 0 < p) (cop : p.Coprime a)
    (old : Sidon c e) (labels : Function.Injective d)
    (x y : Fin (h+1) → Fin L → Fin s)
    (data : ∀ t, form (next a p c) (fun i => e (x i t)) =
        form (next a p c) (fun i => e (y i t)))
    (aux : ∀ j, form (next a p c) (fun i => stripe d (x i) j) =
        form (next a p c) (fun i => stripe d (y i) j)) : x = y := by
  induction L with
  | zero => exact funext fun i => Subsingleton.elim _ _
  | succ L ih =>
    have first : x 0 0 = y 0 0 := by
      apply labels
      funext j
      apply Fin.ext
      have mod := read_first cop (aux j)
      change stripe d (x 0) j % p = stripe d (y 0) j % p at mod
      rw [stripe_succ,stripe_succ,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (d (x 0 0) j).isLt,Nat.mod_eq_of_lt (d (y 0 0) j).isLt] at mod
      exact mod
    have all (i) : x i 0 = y i 0 := by
      have h0 := data 0
      rw [form_next,form_next,first] at h0
      have eq := old (fun i => x i.succ 0) (fun i => y i.succ 0)
        (Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel h0))
      exact Fin.cases first (fun j => congrFun eq j) i
    have tails : (fun i t => x i (Fin.succ t)) = (fun i t => y i (Fin.succ t)) := by
      refine ih _ _ (fun j => data j.succ) ?_
      intro j
      have eq := aux j
      simp only [stripe_succ,form_add,all] at eq
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
    exact funext fun i => funext fun j => Fin.cases (all i)
      (fun t => congrFun (congrFun tails i) t) j

/-- The extra digit stripes cost one more alphabet factor per letter. -/
theorem lift_code {M : ℕ} (pos : 0 < p) (cop : p.Coprime a)
    (pm : 0 < M) (g : Code c s M) (label_bound : s ≤ p^u) (L : ℕ) :
    Code (next a p c) (s^L) ((pad (next a p c) * M)^L *
      (pad (next a p c) * p^L)^u) := by
  obtain ⟨e,b,old⟩ := g
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin s) (β := Fin u → Fin p) (by simpa using label_bound)
  let C := next a p c
  let R := pad C * M
  let T := pad C * p^L
  have pp := pad_pos C
  have rp : 0 < R := Nat.mul_pos pp pm
  have tp : 0 < T := Nat.mul_pos pp (pow_pos pos _)
  let B := fun x : Fin L → Fin s => block R (fun t => e (x t))
  let A := fun x : Fin L → Fin s => block T (stripe d x)
  let E := fun x => B x + R^L * A x
  have st (x : Fin L → Fin s) (j : Fin u) : stripe d x j < p^L :=
    block_lt fun t => (d (x t) j).isLt
  have bound (x) : E x < R^L * T^u := by
    have bx : B x < R^L :=
      block_lt fun t => (b _).trans_le (Nat.le_mul_of_pos_left _ pp)
    have ax : A x < T^u :=
      block_lt fun j => (st x j).trans_le (Nat.le_mul_of_pos_left _ pp)
    have prod := Nat.mul_le_mul_left (R^L) (Nat.succ_le_of_lt ax)
    rw [Nat.mul_succ] at prod
    unfold E
    omega
  refine code_of_embedding (α := Fin L → Fin s) (by simp) bound ?_
  intro x y eq
  let X := fun (x : Fin (h+1) → Fin L → Fin s) t => form C (fun i => e (x i t))
  let Y := fun (x : Fin (h+1) → Fin L → Fin s) j => form C (fun i => stripe d (x i) j)
  have unpack (x : Fin (h+1) → Fin L → Fin s) :
      form C (E ∘ x) = block R (X x) + R^L * block T (Y x) := by
    simp only [Function.comp_def,E,B,A,form_add,block_form,X,Y]
  have xb (x) (t) : X x t < R := small C (fun _ => b _) pm
  have yb (x) (j) : Y x j < T := small C (fun _ => st _ _) (pow_pos pos _)
  rw [unpack,unpack] at eq
  obtain ⟨h1,h2⟩ := separate (pow_pos rp L) (block_lt (xb x)) (block_lt (xb y)) eq
  exact decode pos cop old d.injective x y
    (congrFun (recover_block rp (xb x) (xb y) h1))
    (congrFun (recover_block tp (yb x) (yb y) h2))

end BinomialSidon
