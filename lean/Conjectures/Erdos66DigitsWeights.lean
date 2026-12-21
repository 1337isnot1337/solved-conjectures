module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsWeights.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsRecords

/-! Deterministic output carries, bounds on a single edge and the total
mass of all repeated ordered label pairs. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

/-- The entire mass of a repeated entry, not just the duplicate copies. -/
def repeated (n : ℕ) := if n ≤ 1 then 0 else n

theorem repeated_mul (a b : ℕ) :
    repeated (a*b) ≤ repeated a * b + a * repeated b := by
  by_cases ha : a ≤ 1
  · by_cases hb : b ≤ 1
    · have hab : a*b ≤ 1 := (Nat.mul_le_mul ha hb).trans (by decide)
      simp [repeated, hab]
    · have he : repeated b = b := by simp [repeated, hb]
      rw [he]
      unfold repeated
      split <;> omega
  · have he : repeated a = a := by simp [repeated, ha]
    rw [he]
    unfold repeated
    split <;> omega

variable {α β γ δ : Type*}

namespace Labeled

def Deterministic (A : Labeled α β) : Prop :=
  ∀ t < A.q, ∀ h e e' u v, 0 < A.entry t h e u v → 0 < A.entry t h e' u v → e = e'

def EdgeBound (A : Labeled α β) (m : ℕ) : Prop :=
  ∀ t < A.q, ∀ h e u v, A.entry t h e u v ≤ m

theorem deterministic_of_halves (A : Labeled α β)
    (hl : ∀ x ∈ A.left, ∀ z ∈ A.left, A.l x = A.l z → (2*x < A.q ↔ 2*z < A.q))
    (hr : ∀ y ∈ A.right, ∀ w ∈ A.right, A.r y = A.r w → (2*y < A.q ↔ 2*w < A.q)) :
    A.Deterministic := by
  intro t _ h e e' u v h₁ h₂
  obtain ⟨⟨x,y⟩, hp, hx, hy⟩ := entry_pos.mp h₁
  obtain ⟨⟨z,w⟩, hp', hz, hw⟩ := entry_pos.mp h₂
  obtain ⟨⟨hxl, hyr⟩, hs⟩ := Block.mem_pairs.mp hp
  obtain ⟨⟨hzl, hwr⟩, hs'⟩ := Block.mem_pairs.mp hp'
  exact carry_of_halves (A.left_lt _ hxl) (A.right_lt _ hyr)
    (A.left_lt _ hzl) (A.right_lt _ hwr)
    (hl _ hxl _ hzl (hx.trans hz.symm)) (hr _ hyr _ hwr (hy.trans hw.symm)) hs hs'

/-- At least one side records its entire digit, possibly encoded. -/
def FixedSide (A : Labeled α β) : Prop :=
  Set.InjOn A.l A.left ∨ Set.InjOn A.r A.right

theorem fixed_unique {A : Labeled α β} (ha : A.FixedSide) {t : ℕ}
    {h e e' : Bool} {x y z w : ℕ}
    (hp : (x,y) ∈ A.pairs t h e) (hp' : (z,w) ∈ A.pairs t h e')
    (hl : A.l x = A.l z) (hr : A.r y = A.r w) :
    x = z ∧ y = w ∧ e = e' := by
  obtain ⟨⟨hxl, hyr⟩, hs⟩ := Block.mem_pairs.mp hp
  obtain ⟨⟨hzl, hwr⟩, hs'⟩ := Block.mem_pairs.mp hp'
  change x + y + h.toNat = t + A.q*e.toNat at hs
  change z + w + h.toNat = t + A.q*e'.toNat at hs'
  rcases ha with ha | ha
  · have eq : x = z := ha hxl hzl hl
    subst z
    exact ⟨rfl, free_unique (A.right_lt _ hyr) (A.right_lt _ hwr) hs hs'⟩
  · have eq : y = w := ha hyr hwr hr
    subst w
    rw [Nat.add_comm x y] at hs
    rw [Nat.add_comm z y] at hs'
    have H := free_unique (A.left_lt _ hxl) (A.left_lt _ hzl) hs hs'
    exact ⟨H.1, rfl, H.2⟩

theorem FixedSide.deterministic {A : Labeled α β} (ha : A.FixedSide) :
    A.Deterministic := by
  intro t _ h e e' u v h₁ h₂
  obtain ⟨⟨x,y⟩, hp, hx, hy⟩ := entry_pos.mp h₁
  obtain ⟨⟨z,w⟩, hp', hz, hw⟩ := entry_pos.mp h₂
  exact (fixed_unique ha hp hp' (hx.trans hz.symm) (hy.trans hw.symm)).2.2

theorem FixedSide.edgeBound {A : Labeled α β} (ha : A.FixedSide) :
    A.EdgeBound 1 := by
  intro t _ h e u v
  rw [entry_eq, card_le_one]
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hp'
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  obtain ⟨hp', he'⟩ := mem_filter.mp hp'
  obtain ⟨hl, hr⟩ := Prod.mk.inj (he.trans he'.symm)
  have H := fixed_unique ha hp hp' hl hr
  exact Prod.ext H.1 H.2.1

/-- Detect which intermediate state can contribute to this label pair. -/
theorem Deterministic.zero {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) (u : α) (v : β) :
    A.entry t h false u v = 0 ∨ A.entry t h true u v = 0 := by
  by_contra! H
  have : false = true := ha t ht h false true u v (Nat.pos_of_ne_zero H.1) (Nat.pos_of_ne_zero H.2)
  cases this

/-- For fixed low labels the same intermediate state works simultaneously
for both values of the final carry and every choice of high labels. -/
theorem Deterministic.select {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) (u : α) (v : β) :
    ∃ z : Bool, ∀ (e : Bool) (w : γ) (r : δ),
      (A.join B).entry (t + A.q*s) h e (u,w) (v,r) =
        A.entry t h z u v * B.entry s z e w r := by
  rw [entry_join A B ht]
  rcases ha.zero ht h u v with h₀ | h₁
  · exact ⟨true, by simp [compose, h₀]⟩
  · exact ⟨false, by simp [compose, h₁]⟩

theorem Deterministic.join {A : Labeled α β} {B : Labeled γ δ}
    (ha : A.Deterministic) (hb : B.Deterministic) : (A.join B).Deterministic := by
  rintro n hn h e e' ⟨u,w⟩ ⟨v,r⟩ he he'
  have hs : n / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
    rw [Nat.mul_comm]
    exact hn)
  obtain ⟨z,H⟩ := ha.select B (Nat.mod_lt n A.pos) (n/A.q) h u v
  rw [Nat.mod_add_div] at H
  rw [H] at he he'
  exact hb _ hs z e e' w r (Nat.pos_of_mul_pos_left he) (Nat.pos_of_mul_pos_left he')

theorem EdgeBound.join {A : Labeled α β} {B : Labeled γ δ} {m n : ℕ}
    (hma : A.EdgeBound m) (hmb : B.EdgeBound n) (ha : A.Deterministic) :
    (A.join B).EdgeBound (m*n) := by
  rintro k hk h e ⟨u,w⟩ ⟨v,r⟩
  have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
    rw [Nat.mul_comm]
    exact hk)
  have ht := Nat.mod_lt k A.pos
  obtain ⟨z,H⟩ := ha.select B ht (k/A.q) h u v
  rw [Nat.mod_add_div] at H
  rw [H]
  exact Nat.mul_le_mul (hma _ ht h z u v) (hmb _ hs z e w r)

theorem repeated_join_entry {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool)
    (u : α × γ) (v : β × δ) :
    repeated ((A.join B).entry (t + A.q*s) h e u v) ≤
      ∑ z : Bool, (repeated (A.entry t h z u.1 v.1) * B.entry s z e u.2 v.2 +
        A.entry t h z u.1 v.1 * repeated (B.entry s z e u.2 v.2)) := by
  obtain ⟨z, H⟩ := ha.select B ht s h u.1 v.1
  rw [H e u.2 v.2]
  refine (repeated_mul _ _).trans ?_
  rw [Fintype.sum_bool]
  cases z <;> omega

section Total

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def heavyRow (A : Labeled α β) (t : ℕ) (h e : Bool) :=
  ∑ u, ∑ v, repeated (A.entry t h e u v)

def heavy (A : Labeled α β) (t : ℕ) (h : Bool) := ∑ e, A.heavyRow t h e

theorem FixedSide.heavy_eq_zero {A : Labeled α β} (ha : A.FixedSide)
    {t : ℕ} (ht : t < A.q) (h : Bool) : A.heavy t h = 0 := by
  simp [heavy, heavyRow, repeated, ha.edgeBound t ht]

theorem sum_pairs_product (g : α → β → ℕ) (g' : γ → δ → ℕ) :
    (∑ p : α × γ, ∑ r : β × δ, g p.1 r.1 * g' p.2 r.2) =
     (∑ u, ∑ v, g u v) * ∑ w, ∑ z, g' w z := by
  simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

theorem heavyRow_join {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h e : Bool) :
    (A.join B).heavyRow (t + A.q*s) h e ≤
      ∑ z : Bool, (A.heavyRow t h z * #(B.pairs s z e) +
        #(A.pairs t h z) * B.heavyRow s z e) := by
  unfold heavyRow
  refine (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦
    repeated_join_entry ha B ht s h e u v).trans_eq ?_
  simp_rw [sum_comm (s := (univ : Finset (β × δ))) (t := (univ : Finset Bool))]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  simp_rw [sum_add_distrib]
  rw [sum_pairs_product (fun u v ↦ repeated (A.entry t h z u v)) (B.entry s z e),
    sum_pairs_product (A.entry t h z) (fun w r ↦ repeated (B.entry s z e w r)),
    sum_entries, sum_entries]

/-- Charge each repeated pair to a repeated entry in at least one block.
No independence of the two positions is required. -/
theorem heavy_join {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool) :
    (A.join B).heavy (t + A.q*s) h ≤
      ∑ z : Bool, (A.heavyRow t h z * B.cyclic s z +
        #(A.pairs t h z) * B.heavy s z) := by
  refine (sum_le_sum fun e _ ↦ heavyRow_join ha B ht s h e).trans_eq ?_
  rw [sum_comm]
  simp only [sum_add_distrib, ← mul_sum, Block.cyclic, heavy]

end Total
end Labeled
end Erdos66.Digit
