import Conjectures.JointWordMovePair

/-! A function invariant under moving each pair separately stays
invariant when all pairs move between matching, distinct blocks.
Use the original switch ordering and the fixed-point lemmas. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Mixture
open scoped Classical Fin.NatCast
noncomputable section

variable {n N m : ℕ} [NeZero n] {C V D : Type*} [DecidableEq V]
  {W : Perm V} {c : V → C} {x y u v : Fin n → V}

def PairInvariant (W : Perm V) (c : V → C) (x y u v : Fin n → V) (G : Perm V → D) : Prop :=
  ∀ (i : Fin n) (Q : Perm V), (∀ z, c z = c (x i) ∨ c z = c (y i) → Q z = W z) →
    G (Q * swap (x i) (y i)) = G (Q * swap (u i) (v i))

variable {G : Perm V → D}

theorem PairInvariant.last {P : Perm V} (hr : PairInvariant W c x y u v G)
    (w : Fin n → Bool) (b : Bool)
    (hx : c ∘ x = c ∘ u) (hy : c ∘ y = c ∘ v)
    (hi : Function.Injective (bothRows (c ∘ x) (c ∘ y))) (i : Fin n)
    (ha : ∀ z, c z = c (x i) ∨ c z = c (y i) → P z = W z) :
    G (P * swap (x i) (y i) * switches w b u v i.val) =
      G (P * swap (u i) (v i) * switches w b u v i.val) := by
  let S := switches w b u v i.val
  have ex (j) : c (x j) = c (u j) := congrFun hx j
  have ey (j) : c (y j) = c (v j) := congrFun hy j
  have fix (z) (hz : c z = c (x i) ∨ c z = c (y i)) : S z = z := by
    apply switches_fixed w b c u v z i.isLt.le
    intro j hj
    rw [← ex, ← ey]
    exact outside_rows hi (ne_of_gt (show i > j from hj)) hz
  have commute (a d : V) (ha : S a = a) (hd : S d = d) :
      P * swap a d * S = P * S * swap a d := by
    rw [mul_assoc, mul_assoc, Equiv.mul_swap_eq_swap_mul, ha, hd]
  rw [commute _ _ (fix _ (Or.inl rfl)) (fix _ (Or.inr rfl)),
    commute _ _ (fix _ (Or.inl (ex i).symm)) (fix _ (Or.inr (ey i).symm))]
  exact hr i _ (fun z hz => by
    rw [mul_apply, fix z hz, ha z hz])

/-- Replace one pair at a time. All earlier switches fix both colors of the
new pair, so the comparison takes place on the same two regions. -/
theorem PairInvariant.prefix (hr : PairInvariant W c x y u v G)
    (w : Fin n → Bool) (b : Bool) (hx : c ∘ x = c ∘ u) (hy : c ∘ y = c ∘ v)
    (hi : Function.Injective (bothRows (c ∘ x) (c ∘ y)))
    (P : Perm (V)) {k : ℕ} (hk : k ≤ n)
    (ha : ∀ i : Fin n, i.val < k → ∀ z, c z = c (x i) ∨ c z = c (y i) → P z = W z) :
    G (P * switches w b x y k) = G (P * switches w b u v k) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    let i := (k : Fin n)
    have hi' : i.val = k := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
    rw [switches, switches]
    by_cases h : w i = b
    · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, ← mul_assoc]
      have hmatch (j : Fin n) (hj : j.val < k) (z : V) (hz : c z = c (x j) ∨ c z = c (y j)) :
          (P * swap (x i) (y i)) z = W z := by
        have hji : j ≠ i := ne_of_lt (show j < i from hj.trans_eq hi'.symm)
        obtain ⟨h1,h2⟩ := outside_rows hi hji hz
        rw [mul_apply, swap_apply_of_ne_of_ne (mt (congrArg c) h1) (mt (congrArg c) h2)]
        exact ha j (Nat.lt_succ_of_lt hj) z hz
      rw [ih _ (Nat.le_of_succ_le hk) hmatch]
      have hm := hr.last w b hx hy hi i
        (ha i (hi'.trans_lt (Nat.lt_succ_self _)))
      rw [hi'] at hm
      exact hm
    · rw [ite_eq_right h, ite_eq_right h, one_mul, one_mul]
      exact ih _ (Nat.le_of_succ_le hk) (fun j hj => ha j (Nat.lt_succ_of_lt hj))

theorem Tracks.switches_residue {W : Perm (Fin (N+1))} {c : Fin (N+1) → C}
    {f : Fin (N+1) → ZMod m} (hf : Tracks W c f)
    (w : Fin n → Bool) (b : Bool) {x y u v : Fin n → Fin (N+1)}
    (hx : c ∘ x = c ∘ u) (hy : c ∘ y = c ∘ v)
    (hi : Function.Injective (bothRows (c ∘ x) (c ∘ y)))
    (he : f ∘ x = f ∘ u) (hg : f ∘ y = f ∘ v)
    {p} (hp : Avoids c x y p) :
    (cycleLength (W * switches w b x y n) p : ZMod m) =
      cycleLength (W * switches w b u v n) p := by
  have h : PairInvariant W c x y u v (fun R => (cycleLength R p : ZMod m)) :=
    fun i _ ha => hf.pair ha (congrFun hx i) (congrFun hy i) (distinct_rows hi i)
      (hp i) (congrFun he i) (congrFun hg i)
  exact h.prefix w b hx hy hi W le_rfl (fun _ _ _ _ => rfl)

end
end FerayNonpower.Joint
