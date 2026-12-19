import Conjectures.NonpowerWordCycleSwap

/-! Switching marks within color classes. Each class can be a union of whole
cycles or a connected arc. In the latter case the arc must stay connected when
edges leaving vertices of other colors are changed. -/

namespace FerayNonpower

open Equiv Equiv.Perm FerayConjugatePowerWord.Cycles
open scoped Classical Fin.NatCast
noncomputable section

variable {V C : Type*} {N n : ℕ} [NeZero n]

/-- On a connected class, any permutation retaining the outgoing edges on
that class has every pair of its vertices on the same cycle. -/
def Regions (W : Perm V) (c : V → C) : Prop :=
  ∀ a : C, (∀ z, c z = a → c (W z) = a) ∨
    (∀ P : Perm V, (∀ z, c z = a → P z = W z) →
      ∀ x y, c x = a → c y = a → P.SameCycle x y)

theorem closed_color [Finite V] {P W : Perm V} {c : V → C} {a : C}
    (h : ∀ z, c z = a → c (W z) = a) (ha : ∀ z, c z = a → P z = W z)
    {x y : V} (hx : c x = a) (hxy : P.SameCycle x y) : c y = a := by
  obtain ⟨k,rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', mul_apply, ha _ ih]; exact h _ ih

theorem sameCycle_of_regions [Finite V] {P W : Perm V} {c : V → C} {x y u v : V}
    (hr : Regions W c) (hx : c x = c u) (hy : c y = c v) (hne : c x ≠ c y)
    (ha : ∀ z, c z = c x ∨ c z = c y → P z = W z) :
    P.SameCycle x y ↔ P.SameCycle u v := by
  have h1 := fun z hz => ha z (Or.inl hz)
  have h2 := fun z hz => ha z (Or.inr hz)
  rcases hr (c x) with ht | ht
  · exact iff_of_false (fun h => hne.symm (closed_color ht h1 rfl h))
      (fun h => hne.symm (hy.trans (closed_color ht h1 hx.symm h)))
  rcases hr (c y) with hs | hs
  · exact iff_of_false (fun h => hne (closed_color hs h2 rfl h.symm))
      (fun h => hne (hx.trans (closed_color hs h2 hy.symm h.symm)))
  have e1 := ht P h1 x u rfl hx.symm
  have e2 := hs P h2 y v rfl hy.symm
  exact ⟨fun h => e1.symm.trans (h.trans e2), fun h => e1.trans (h.trans e2.symm)⟩

theorem count_of_regions {P W : Perm (Fin N)} {c : Fin N → C} {x y u v : Fin N}
    (hr : Regions W c) (hx : c x = c u) (hy : c y = c v) (hne : c x ≠ c y)
    (ha : ∀ z, c z = c x ∨ c z = c y → P z = W z) :
    cycleCount (P * swap x y) = cycleCount (P * swap u v) := by
  have he := sameCycle_of_regions hr hx hy hne ha
  have hxy : x ≠ y := fun h => hne (congrArg c h)
  have huv : u ≠ v := fun h => hne (hx.trans ((congrArg c h).trans hy.symm))
  by_cases h : P.SameCycle x y
  · rw [cycle_split hxy h, cycle_split huv (he.mp h)]
  · exact Nat.add_right_cancel ((cycle_merge h).trans (cycle_merge (mt he.mpr h)).symm)

/-- No switch before k can change a vertex outside the earlier marked colors. -/
theorem switches_fixed [DecidableEq V] (w : Fin n → Bool) (b : Bool) (c : V → C)
    (x y : Fin n → V) (z : V) {k : ℕ} (hk : k ≤ n)
    (hz : ∀ i : Fin n, i.val < k → c z ≠ c (x i) ∧ c z ≠ c (y i)) :
    switches w b x y k z = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hi : (k : Fin n).val = k := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
    obtain ⟨h1,h2⟩ := hz (k : Fin n) (by rw [hi]; exact Nat.lt_succ_self _)
    rw [switches, mul_apply, ih (Nat.le_of_succ_le hk) (fun i h => hz i (Nat.lt_succ_of_lt h))]
    split
    · exact swap_apply_of_ne_of_ne (mt (congrArg c) h1) (mt (congrArg c) h2)
    · rfl

omit [NeZero n] in
theorem distinct_rows {c : V → C} {x y : Fin n → V}
    (hi : Function.Injective (bothRows (c ∘ x) (c ∘ y))) (i : Fin n) : c (x i) ≠ c (y i) := by
  intro e
  have h : (true,i) = (false,i) := hi e
  simp at h

omit [NeZero n] in
theorem outside_rows {c : V → C} {x y : Fin n → V}
    (hi : Function.Injective (bothRows (c ∘ x) (c ∘ y))) {i j : Fin n} (hij : i ≠ j)
    {z : V} (hz : c z = c (x i) ∨ c z = c (y i)) : c z ≠ c (x j) ∧ c z ≠ c (y j) := by
  have neq (a b : Bool) :
      bothRows (c ∘ x) (c ∘ y) (a,i) ≠ bothRows (c ∘ x) (c ∘ y) (b,j) :=
    fun he => hij (congrArg Prod.snd (hi he))
  rcases hz with h | h
  · rw [h]; exact ⟨neq true true,neq true false⟩
  · rw [h]; exact ⟨neq false true,neq false false⟩

theorem move_last_switch {W P : Perm (Fin N)} {c : Fin N → C}
    (hr : Regions W c) (w : Fin n → Bool) (b : Bool)
    {x y u v : Fin n → Fin N} (hx : c ∘ x = c ∘ u) (hy : c ∘ y = c ∘ v)
    (hi : Function.Injective (bothRows (c ∘ x) (c ∘ y))) (i : Fin n)
    (ha : ∀ z, c z = c (x i) ∨ c z = c (y i) → P z = W z) :
    cycleCount (P * swap (x i) (y i) * switches w b u v i.val) =
      cycleCount (P * swap (u i) (v i) * switches w b u v i.val) := by
  let S := switches w b u v i.val
  have ex (j) : c (x j) = c (u j) := congrFun hx j
  have ey (j) : c (y j) = c (v j) := congrFun hy j
  have fix (z) (hz : c z = c (x i) ∨ c z = c (y i)) : S z = z := by
    apply switches_fixed w b c u v z i.isLt.le
    intro j hj
    rw [← ex, ← ey]
    exact outside_rows hi (ne_of_gt (show i > j from hj)) hz
  have commute (a d : Fin N) (ha : S a = a) (hd : S d = d) :
      P * swap a d * S = P * S * swap a d := by
    rw [mul_assoc, mul_assoc, Equiv.mul_swap_eq_swap_mul, ha, hd]
  rw [commute _ _ (fix _ (Or.inl rfl)) (fix _ (Or.inr rfl)),
    commute _ _ (fix _ (Or.inl (ex i).symm)) (fix _ (Or.inr (ey i).symm))]
  exact count_of_regions hr (ex i) (ey i) (distinct_rows hi i) (fun z hz => by
    rw [mul_apply, fix z hz, ha z hz])

/-- Replace one pair at a time. All earlier switches fix both colors of the
new pair, so the comparison takes place on the same two regions. -/
theorem prefix_regions {W : Perm (Fin N)} {c : Fin N → C}
    (hr : Regions W c) (w : Fin n → Bool) (b : Bool)
    {x y u v : Fin n → Fin N} (hx : c ∘ x = c ∘ u) (hy : c ∘ y = c ∘ v)
    (hi : Function.Injective (bothRows (c ∘ x) (c ∘ y)))
    (P : Perm (Fin N)) {k : ℕ} (hk : k ≤ n)
    (ha : ∀ i : Fin n, i.val < k → ∀ z, c z = c (x i) ∨ c z = c (y i) → P z = W z) :
    cycleCount (P * switches w b x y k) = cycleCount (P * switches w b u v k) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    let i := (k : Fin n)
    have hi' : i.val = k := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
    rw [switches, switches]
    by_cases h : w i = b
    · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, ← mul_assoc]
      have hmatch (j : Fin n) (hj : j.val < k) (z : Fin N) (hz : c z = c (x j) ∨ c z = c (y j)) :
          (P * swap (x i) (y i)) z = W z := by
        have hji : j ≠ i := ne_of_lt (show j < i from hj.trans_eq hi'.symm)
        obtain ⟨h1,h2⟩ := outside_rows hi hji hz
        rw [mul_apply, swap_apply_of_ne_of_ne (mt (congrArg c) h1) (mt (congrArg c) h2)]
        exact ha j (Nat.lt_succ_of_lt hj) z hz
      rw [ih _ (Nat.le_of_succ_le hk) hmatch]
      have hm := move_last_switch hr w b hx hy hi i
        (ha i (hi'.trans_lt (Nat.lt_succ_self _)))
      rw [hi'] at hm
      exact hm
    · rw [ite_eq_right h, ite_eq_right h, one_mul, one_mul]
      exact ih _ (Nat.le_of_succ_le hk) (fun j hj => ha j (Nat.lt_succ_of_lt hj))

theorem cycle_color_stable {W : Perm (Fin N)} {c : Fin N → C}
    (hr : Regions W c) (w : Fin n → Bool) (b : Bool) {η : ℝ} (hη : 0 ≤ η) :
    ColorStable c (cutChange (fun P => (cycleCount P : ℝ)) w b W) η := by
  intro x y u v hx hy hi
  have h := prefix_regions hr w b hx hy hi W le_rfl (fun _ _ _ _ => rfl)
  simp only [cutChange, h, sub_self, abs_zero]
  exact hη

end
end FerayNonpower
