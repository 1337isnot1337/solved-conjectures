module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteLocal.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteCyclic

/-! The three cases in §7.1: a later free position, an unchanged
restriction, or a fresh restriction tested against previous projections. -/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

open Digit

/-- At one position, fixing a variable restricts the available words. -/
structure Position where
  q : ℕ
  pos : 0 < q
  old : Finset ℕ
  fresh : Finset ℕ
  oldFixed : Finset ℕ
  freshFixed : Finset ℕ
  old_lt : ∀ x ∈ old, x < q
  fresh_lt : ∀ x ∈ fresh, x < q
  old_sub : oldFixed ⊆ old
  fresh_sub : freshFixed ⊆ fresh

namespace Position

def block (A : Position) (left right : Bool) : Block where
  q := A.q
  pos := A.pos
  left := if left then A.oldFixed else A.old
  right := if right then A.freshFixed else A.fresh
  left_lt x hx := by
    split_ifs at hx
    · exact A.old_lt x (A.old_sub hx)
    · exact A.old_lt x hx
  right_lt x hx := by
    split_ifs at hx
    · exact A.fresh_lt x (A.fresh_sub hx)
    · exact A.fresh_lt x hx

/-- k is the product of the square roots of the old lambda factors
at this position. f is 1 for a restricted position and W₀ at the top. -/
structure Bounds (A : Position) (B P k u f T : ℝ) : Prop where
  neither : CyclicBound A.q A.old A.fresh (B*k*√(u*f))
  fixOld : CyclicBound A.q A.oldFixed A.fresh (B*k*√f)
  fixNew : CyclicBound A.q A.old A.freshFixed (P*k*(1 + √u/T))
  both : CyclicBound A.q A.oldFixed A.freshFixed (P*k)

/-- Equations (5) and (6) for one supplied projection and a specified later label.
H absorbs the additive term 20 (log log Q)^2. -/
structure Tested (A : Position) (X : Finset ℕ) (C H Tq : ℝ) : Prop where
  full : CyclicBound A.q X A.fresh (C * (1 + X.card / √(A.q : ℝ)))
  label : CyclicBound A.q X A.freshFixed (H + 20 * (X.card / √(A.q : ℝ) / Tq))

variable {A : Position} {B P k u f T C H Tq : ℝ}

theorem free (hB : 1 ≤ B) (hP : 1 ≤ P) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (ha : (A.old.card : ℝ) ≤ k * √(u*f)) (hb : (A.oldFixed.card : ℝ) ≤ k * √f)
    (hc : (A.freshFixed.card : ℝ) ≤ 1) : Bounds A B P k u f T := by
  have hpk := one_le_mul_of_one_le_of_one_le hP hk
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  refine ⟨(cyclicBound_left A.old A.fresh_lt).weaken (ha.trans ?_),
    (cyclicBound_left A.oldFixed A.fresh_lt).weaken (hb.trans ?_),
    (cyclicBound_right A.freshFixed A.old_lt).weaken (hc.trans ?_),
    (cyclicBound_right A.freshFixed
      (fun x hx ↦ A.old_lt x (A.old_sub hx))).weaken (hc.trans hpk)⟩
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hB
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hB
  · exact one_le_mul_of_one_le_of_one_le hpk (le_add_of_nonneg_right (by positivity))

theorem unchanged {D : Finset ℕ} {L : ℝ}
    (hD : CyclicBound A.q D D L) (ho : A.old ⊆ D) (hn : A.fresh ⊆ D)
    (h0 : 0 ≤ L) (hB : L ≤ B) (hP : L ≤ P) (hk : 1 ≤ k)
    (hu : 1 ≤ u) (hf : 1 ≤ f) (hT : 1 ≤ T) : Bounds A B P k u f T := by
  have hbk := hB.trans (le_mul_of_one_le_right (h0.trans hB) hk)
  have hpk := hP.trans (le_mul_of_one_le_right (h0.trans hP) hk)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have h := hD.subsets ho hn
  refine ⟨h.weaken ?_, (h.subsets A.old_sub (Subset.refl _)).weaken ?_,
    (h.subsets (Subset.refl _) A.fresh_sub).weaken ?_,
    (h.subsets A.old_sub A.fresh_sub).weaken hpk⟩
  · exact hbk.trans (le_mul_of_one_le_right (h0.trans hbk)
      (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hu hf)))
  · exact hbk.trans (le_mul_of_one_le_right (h0.trans hbk) (Real.one_le_sqrt.mpr hf))
  · exact hpk.trans (le_mul_of_one_le_right (h0.trans hpk) (le_add_of_nonneg_right (by positivity)))

theorem scale_full {x a : ℝ} (hC : 0 ≤ C) (hB : 2*C ≤ B)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hx : x ≤ k*a) : C*(1+x) ≤ B*k*a := by
  calc
    _ ≤ C*(k*a + k*a) := mul_le_mul_of_nonneg_left
      (add_le_add (one_le_mul_of_one_le_of_one_le hk ha) hx) hC
    _ = (2*C)*k*a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hk))
      (zero_le_one.trans ha)

theorem scale_label {x a : ℝ} (hH : 0 ≤ H) (hP : H+20 ≤ P)
    (hk : 1 ≤ k) (hT : 1 ≤ T) (hTq : T ≤ Tq)
    (hx0 : 0 ≤ x) (hx : x ≤ k*a) : H+20*(x/Tq) ≤ P*k*(1+a/T) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hP0 : 0 ≤ P := by linarith
  have h₁ : H ≤ P*k := (show H ≤ P by linarith).trans (le_mul_of_one_le_right hP0 hk)
  have h₂ : x/Tq ≤ k*a/T := (div_le_div_of_nonneg_left hx0 hT0 hTq).trans
    (div_le_div_of_nonneg_right hx hT0.le)
  calc
    _ ≤ P*k + P*(k*a/T) := add_le_add h₁
      (mul_le_mul (by linarith : (20 : ℝ) ≤ P) h₂
        (div_nonneg hx0 (hT0.le.trans hTq)) hP0)
    _ = _ := by ring

theorem scale_both {x : ℝ} (hH : 0 ≤ H) (hP : H+20 ≤ P)
    (hk : 1 ≤ k) (hTq : 1 ≤ Tq) (hx0 : 0 ≤ x) (hx : x ≤ k) :
    H + 20*(x/Tq) ≤ P*k := by
  calc
    _ ≤ H*k + 20*k := add_le_add (le_mul_of_one_le_right hH hk)
      (mul_le_mul_of_nonneg_left ((div_le_self hx0 hTq).trans hx) (by norm_num))
    _ = (H+20)*k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (zero_le_one.trans hk)

/-- The old fixed projection need only be a subset of a translate of X₀.
Its old labels may be ignored. Both incoming carries are covered later
by the same cyclic bound. -/
theorem restricted {X₀ : Finset ℕ} {d : ℕ}
    (hold : Tested A A.old C H Tq) (hzero : Tested A X₀ C H Tq)
    (hshift : A.oldFixed ⊆ X₀.image (· + d))
    (hsize : (A.old.card : ℝ) ≤ k * √((A.q : ℝ)*u))
    (hsize₀ : (X₀.card : ℝ) ≤ k * √(A.q : ℝ))
    (hC : 0 ≤ C) (hB : 2*C ≤ B) (hH : 0 ≤ H) (hP : H+20 ≤ P)
    (hk : 1 ≤ k) (hu : 1 ≤ u) (hT : 1 ≤ T) (hTq : T ≤ Tq) :
    Bounds A B P k u 1 T := by
  have hq : 0 < (A.q : ℝ) := by exact_mod_cast A.pos
  have hr := Real.sqrt_pos.mpr hq
  have ha : (A.old.card : ℝ) / √(A.q : ℝ) ≤ k * √u := by
    apply (div_le_iff₀ hr).mpr
    rw [Real.sqrt_mul hq.le] at hsize
    exact hsize.trans_eq (by ring)
  have hz := (div_le_iff₀ hr).mpr hsize₀
  refine ⟨hold.full.weaken ?_, (hzero.full.translate d hshift).weaken ?_,
    hold.label.weaken (scale_label hH hP hk hT hTq (by positivity) ha),
    (hzero.label.translate d hshift).weaken
      (scale_both hH hP hk (hT.trans hTq) (by positivity) hz)⟩
  · rw [mul_one]
    exact scale_full hC hB hk (Real.one_le_sqrt.mpr hu) ha
  · rw [Real.sqrt_one]
    exact scale_full hC hB hk le_rfl (by rw [mul_one]; exact hz)

end Position

/-- The four actual counts are formed from the same radices in the same order.
No factor for choosing an outgoing carry occurs. -/
theorem position_table (A : ℕ → Position) (n v : ℕ)
    {k u f : ℕ → ℝ} {B P T U V W W₀ : ℝ}
    (hk : ∀ i < n, 0 ≤ k i) (hu : ∀ i < n, 1 ≤ u i) (hf : ∀ i < n, 0 ≤ f i)
    (hp : 0 ≤ P) (ht : 1 ≤ T)
    (hU : (∏ i ∈ range n, u i) = U) (hF : (∏ i ∈ range n, f i) = V * W₀ / W)
    (h : ∀ i < n, (A i).Bounds B P (k i) (u i) (f i) T) :
    let pairs := fun a b ↦
      let X := concatenate (fun i ↦ (A i).block a b) n
      ((sumPairs X.left X.right v).card : ℝ)
    pairs false false ≤ B ^ n * (∏ i ∈ range n, k i) * √(U * V * W₀ / W) ∧
    pairs true false ≤ B ^ n * (∏ i ∈ range n, k i) * √(V * W₀ / W) ∧
    pairs false true ≤ (2*P) ^ n * (∏ i ∈ range n, k i) * (1 + √U / T) ∧
    pairs true true ≤ P ^ n * ∏ i ∈ range n, k i := by
  let a := fun i ↦ B*k i*√(u i*f i)
  let b := fun i ↦ B*k i*√(f i)
  let c := fun i ↦ P*k i*(1+√(u i)/T)
  let e := fun i ↦ P*k i
  have hn {i : ℕ} {x : ℝ} {D : Block} (hD : CyclicBound D.q D.left D.right x) :
      0 ≤ x := (Nat.cast_nonneg _).trans (hD _ (Nat.mod_lt i D.pos))
  have ha : ∀ i < n, CyclicBound ((A i).block false false).q
      ((A i).block false false).left ((A i).block false false).right (a i) :=
    fun i hi ↦ (h i hi).neither
  have hb : ∀ i < n, CyclicBound ((A i).block true false).q
      ((A i).block true false).left ((A i).block true false).right (b i) :=
    fun i hi ↦ (h i hi).fixOld
  have hc : ∀ i < n, CyclicBound ((A i).block false true).q
      ((A i).block false true).left ((A i).block false true).right (c i) :=
    fun i hi ↦ (h i hi).fixNew
  have he : ∀ i < n, CyclicBound ((A i).block true true).q
      ((A i).block true true).left ((A i).block true true).right (e i) :=
    fun i hi ↦ (h i hi).both
  have H := product_table (range n) (a := a) (b := b) (c := c) (e := e) (B := B)
    (fun i hi ↦ hk i (mem_range.mp hi)) (fun i hi ↦ hu i (mem_range.mp hi))
    (fun i hi ↦ hf i (mem_range.mp hi)) hp ht hU hF
    (fun i hi ↦ ⟨hn (i := v) (ha i (mem_range.mp hi)), le_rfl⟩)
    (fun i hi ↦ ⟨hn (i := v) (hb i (mem_range.mp hi)), le_rfl⟩)
    (fun i hi ↦ ⟨hn (i := v) (hc i (mem_range.mp hi)), le_rfl⟩)
    (fun i hi ↦ ⟨hn (i := v) (he i (mem_range.mp hi)), le_rfl⟩)
  rw [card_range] at H
  exact ⟨(concatenated_pairs _ n v ha).trans H.1,
    (concatenated_pairs _ n v hb).trans H.2.1, (concatenated_pairs _ n v hc).trans H.2.2.1,
    (concatenated_pairs _ n v he).trans H.2.2.2⟩

end Erdos66.Remote
