import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Larsson–Saha–Yokoo, Figure 17: the arithmetic additive subtraction game

Larsson, Saha and Yokoo (*Subtraction games in more than one dimension*, Theoretical
Computer Science 1016 (2024), Definition 48) leave open whether the colouring updates of
their Figure 17 give the P-positions of the middle segment of the two-heap game with moves
(1,2), (3,4), (4,6). `LSYFigure17.figure_17` identifies the losing positions of every
positive scaling (a,2a), (3a,4a), (4a,6a) with three explicit families, and
`LSYFigure17Grundy.complete_value` gives the whole Sprague–Grundy function.

Contributed by NHLOCAL (developed with OpenAI ChatGPT, GPT-6.2) in
solved-conjectures issue 997 as `Figure17.lean` (SHA-256
77edf6568fd64fea7fa07cc15f664471d478367dc7f40ac95935a98f14a353a9) and
`Figure17Grundy.lean` (SHA-256
448b941b50f32c98ab68b9ca4951c6c7f159e6823f26a0770fb75c5ab2feb3f9) for Lean 4.19.0.
The repository port joins the two files and renames their namespaces
`Figure17` and `Figure17Grundy` to `LSYFigure17` and `LSYFigure17Grundy`; any other change
for the pinned toolchain is listed in the result's audit.
-/

namespace LSYFigure17

/-- The three regions use the row z obtained by pairing consecutive original rows. -/
def colored (x z : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ z ∧
  if 3*z ≤ 2*x then z % 4 = 0
  else if 6*x ≤ 7*z then x % 7 = 0 ∨ x % 7 = 2
  else (6*x-7*z) % 8 = 0 ∨ (6*x-7*z) % 8 = 6

set_option maxHeartbeats 10000000 in
theorem local_rule (x z : ℤ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    colored x z ↔
      ¬colored (x-1) (z-1) ∧ ¬colored (x-3) (z-2) ∧ ¬colored (x-4) (z-3) := by
  unfold colored
  split_ifs <;> try omega
  all_goals
    have hr₁ := Int.emod_nonneg (6*x-7*z) (by decide : (8:ℤ) ≠ 0)
    have hr₂ := Int.emod_lt_of_pos (6*x-7*z) (by decide : (0:ℤ) < 8)
    interval_cases hr : (6*x-7*z) % 8 <;> omega

/-- The origin produces alternating purple and green sites, and either color
may start a blue ray. The two outer families include their boundary seed;
this seed already belongs to the central family (j = 0 or i = 0). -/
def generated (x z : ℤ) : Prop :=
  (∃ j h : ℤ, 0 ≤ j ∧ 0 ≤ h ∧ x = 6*j+h ∧ z = 4*j) ∨
  (∃ i h e : ℤ, 0 ≤ i ∧ 0 ≤ h ∧ (e=0 ∨ e=1) ∧
       x = 7*i+2*e ∧ z = 6*i+2*e+h) ∨
  (∃ i j e : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ (e=0 ∨ e=1) ∧
       x = 7*i+6*j+2*e ∧ z = 6*i+4*j+2*e)

theorem colored_iff_generated (x z : ℤ) : colored x z ↔ generated x z := by
  unfold colored generated
  constructor
  · rintro ⟨hx,hz,h⟩
    split_ifs at h with hl hu
    · exact Or.inl ⟨z/4,x-6*(z/4),by omega,by omega,by omega,by omega⟩
    · rcases h with h|h
      · exact Or.inr (Or.inl ⟨x/7,z-6*(x/7),0,by omega,by omega,Or.inl rfl,by omega,by omega⟩)
      · exact Or.inr (Or.inl ⟨x/7,z-6*(x/7)-2,1,by omega,by omega,Or.inr rfl,by omega,by omega⟩)
    · rcases h with h|h
      · let j := (6*x-7*z)/8
        refine Or.inr (Or.inr ⟨x-z-2*j,j,0,?_,?_,Or.inl rfl,?_,?_⟩) <;> dsimp [j] <;> omega
      · let j := (6*x-7*z)/8+1
        refine Or.inr (Or.inr ⟨x-z-2*j,j,1,?_,?_,Or.inr rfl,?_,?_⟩) <;> dsimp [j] <;> omega
  · rintro (⟨j,h,hj,hh,rfl,rfl⟩|⟨i,h,e,hi,hh,he,rfl,rfl⟩|⟨i,j,e,hi,hj,he,rfl,rfl⟩)
    · split_ifs <;> omega
    · rcases he with rfl|rfl <;> split_ifs <;> first | omega | (by_cases H : i=0 <;> by_cases K : h=0 <;> omega)
    · rcases he with rfl|rfl <;> split_ifs <;> omega

/-- Every positive scaling of the Figure 17 game, in the original coordinates.
The three move vectors are (a,2a), (3a,4a), (4a,6a). -/
def moveSize (i j : ℕ) : Prop :=
  (i=1 ∧ j=1) ∨ (i=3 ∧ j=2) ∨ (i=4 ∧ j=3)

def losing (a : ℕ) (ha : 0 < a) (x y : ℕ) : Prop :=
  ∀ (i j : ℕ) (hm : moveSize i j) (hx : a*i ≤ x) (_ : (2*a)*j ≤ y),
    ¬ losing a ha (x-a*i) (y-(2*a)*j)
termination_by x
decreasing_by
  have hi : 0<i := by rcases hm with h|h|h <;> omega
  have ht := Nat.mul_pos ha hi
  omega

private theorem accessible (a b i j x y : ℕ) (ha : 0 < a) (hb : 0 < b) :
    colored ((x/a:ℕ)- (i:ℤ)) ((y/b:ℕ)- (j:ℤ)) ↔
    ∃ (_ : a*i ≤ x) (_ : b*j ≤ y), colored ((x-a*i)/a:ℕ) ((y-b*j)/b:ℕ) := by
  rw [Nat.mul_comm a i, Nat.mul_comm b j, ← Nat.le_div_iff_mul_le ha, ← Nat.le_div_iff_mul_le hb]
  by_cases hx : i ≤ x/a
  · by_cases hy : j ≤ y/b
    · have hxa : a*i ≤ x := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).1 hx
      have hyb : b*j ≤ y := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hb).1 hy
      rw [Nat.mul_comm i a, Nat.mul_comm j b, Nat.sub_mul_div x a i, Nat.sub_mul_div y b j,
        Int.natCast_sub hx, Int.natCast_sub hy]
      exact ⟨fun h => ⟨by assumption, by assumption, h⟩, fun ⟨_, _, h⟩ => h⟩
    · simp only [hy, exists_prop, and_false, false_and]
      rw [iff_false]
      intro h
      have := h.2.1
      omega
  · simp only [hx, exists_prop, false_and]
    rw [iff_false]
    intro h
    have := h.1
    omega

theorem classification (a : ℕ) (ha : 0 < a) (x y : ℕ) :
    losing a ha x y ↔ colored (x/a:ℕ) (y/(2*a):ℕ) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rw [losing,local_rule _ _ (by positivity) (by positivity)]
    have hb : 0 < 2*a := by omega
    constructor
    · intro h
      have none (i j : ℕ) (hm : moveSize i j) :
          ¬ colored ((x/a:ℕ)-(i:ℤ)) ((y/(2*a):ℕ)-(j:ℤ)) := by
        intro hc
        obtain ⟨hx,hy,hh⟩ := (accessible a (2*a) i j x y ha hb).1 hc
        have hi : 0<i := by rcases hm with h|h|h <;> omega
        have ht := Nat.mul_pos ha hi
        exact h i j hm hx hy ((ih (x-a*i) (by omega) _).2 hh)
      exact ⟨none 1 1 (Or.inl ⟨rfl,rfl⟩), none 3 2 (Or.inr (Or.inl ⟨rfl,rfl⟩)),
        none 4 3 (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
    · rintro ⟨h₁,h₂,h₃⟩ i j hm hx hy hh
      have hi : 0<i := by rcases hm with h|h|h <;> omega
      have ht := Nat.mul_pos ha hi
      have hc := (accessible a (2*a) i j x y ha hb).2 ⟨hx,hy,(ih (x-a*i) (by omega) _).1 hh⟩
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h₁ hc
      · exact h₂ hc
      · exact h₃ hc

/-- Full answer to the Figure 17 question, including all scaled rulesets of Definition 48. -/
theorem figure_17 (a : ℕ) (ha : 0 < a) (x y : ℕ) :
    losing a ha x y ↔ generated (x/a:ℕ) (y/(2*a):ℕ) :=
  (classification a ha x y).trans (colored_iff_generated _ _)


end LSYFigure17

/-! All Sprague-Grundy values of the arithmetic additive game of Figure 17.
Values outside the legal board are represented by -1, which the mex ignores. -/
namespace LSYFigure17Grundy

def upper (r : ℤ) : ℤ := [0,1,0,1,2,3,2][r.toNat]!
def middle (r : ℤ) : ℤ := [0,3,2,3,2,1,0,1][r.toNat]!

def value (x z : ℤ) : ℤ :=
  if x<0 ∨ z<0 then -1 else
  if 3*z ≤ 2*x then z%4 else
  if 6*x ≤ 7*z then upper (x%7) else middle ((6*x-7*z)%8)

def mex3 (a b c : ℤ) : ℤ :=
  if a≠0 ∧ b≠0 ∧ c≠0 then 0 else
  if a≠1 ∧ b≠1 ∧ c≠1 then 1 else
  if a≠2 ∧ b≠2 ∧ c≠2 then 2 else 3

def localOK (x z : ℤ) : Prop :=
  value x z = mex3 (value (x-1) (z-1)) (value (x-3) (z-2)) (value (x-4) (z-3))

private abbrev offset (i j : ℤ) : Prop :=
  (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ (i=3 ∧ j=2) ∨ (i=4 ∧ j=3)

private def translated (x z d e : ℤ) : Prop :=
  ∀ i j, offset i j → value (x-i) (z-j) = value (x-d-i) (z-e-j)

private theorem transport {x z d e : ℤ} (h : translated x z d e) :
    localOK (x-d) (z-e) → localOK x z := by
  have h₀ := h 0 0 (by decide)
  simp only [sub_zero] at h₀
  unfold localOK
  rw [h₀,h 1 1 (by decide),h 3 2 (by decide),h 4 3 (by decide)]
  exact id

private theorem leftShift {x z : ℤ} (hz : 0 ≤ z) (hx : 5 ≤ x)
    (h : 3*z - 2*x ≤ -2) : translated x z 1 0 := by
  rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    unfold value <;> simp only [sub_zero] <;> split_ifs <;> first | rfl | omega

private theorem downShift {x z : ℤ} (hx : 0 ≤ x) (hz : 4 ≤ z)
    (h₁ : 5 ≤ 3*z-2*x) (h₂ : 6*x-7*z ≤ -8) : translated x z 0 1 := by
  rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    unfold value <;> simp only [sub_zero] <;> split_ifs <;> first | rfl | omega

private theorem blueShift {x z : ℤ} (hx : 10 ≤ x) (hz : 7 ≤ z)
    (h : 13 ≤ 6*x-7*z) : translated x z 6 4 := by
  rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    unfold value <;> split_ifs <;> first | rfl | omega | (congr 1; omega)

private theorem cycleShift {x z : ℤ} (hx : 11 ≤ x) (hz : 9 ≤ z)
    (h : 6 ≤ 3*z-2*x) : translated x z 7 6 := by
  rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    unfold value <;> split_ifs <;> first | rfl | omega | (congr 1; omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem smallBox : ∀ x z : Fin 25, localOK x.val z.val := by
  unfold localOK
  decide

/-- The explicit formula satisfies the mex recurrence everywhere on the infinite board. -/
theorem mex_recurrence (x z : ℕ) : localOK x z := by
  generalize he : x+z=n
  induction n using Nat.strong_induction_on generalizing x z with
  | h n ih =>
    by_cases hsmall : x<25 ∧ z<25
    · exact smallBox ⟨x,hsmall.1⟩ ⟨z,hsmall.2⟩
    have step (d e : ℕ) (hd : d ≤ x) (he' : e ≤ z) (hp : 0 < d+e)
        (ht : translated x z d e) : localOK x z := by
      have hprev := ih ((x-d)+(z-e)) (by omega) (x-d) (z-e) rfl
      rw [Int.natCast_sub hd, Int.natCast_sub he'] at hprev
      exact transport ht hprev
    by_cases h₁ : 3*(z:ℤ)-2*x ≤ -2
    · exact step 1 0 (by omega) (by omega) (by decide) (leftShift (by omega) (by omega) h₁)
    by_cases h₂ : 6*(x:ℤ)-7*z ≤ -8
    · exact step 0 1 (by omega) (by omega) (by decide)
        (downShift (by omega) (by omega) (by omega) h₂)
    by_cases h₃ : 13 ≤ 6*(x:ℤ)-7*z
    · exact step 6 4 (by omega) (by omega) (by decide) (blueShift (by omega) (by omega) h₃)
    exact step 7 6 (by omega) (by omega) (by decide) (cycleShift (by omega) (by omega) (by omega))

/-- Mex of the nonnegative entries, allowing -1 for an unavailable move. -/
theorem mex3_spec (a b c : ℤ) :
    0 ≤ mex3 a b c ∧ mex3 a b c ≠ a ∧ mex3 a b c ≠ b ∧ mex3 a b c ≠ c ∧
    ∀ k : ℤ, 0 ≤ k → k < mex3 a b c → k=a ∨ k=b ∨ k=c := by
  unfold mex3
  split_ifs <;> refine ⟨by omega,by omega,by omega,by omega,?_⟩ <;> intro k hk hlt <;> omega

/-- Sprague-Grundy function in the ORIGINAL independent pile units, scaled by a. -/
def originalValue (a : ℕ) (x y : ℤ) : ℤ :=
  value (x / (a:ℤ)) (y / (2*(a:ℤ)))

/-- The defining recurrence of the original scaled game on the whole integer lattice. -/
def IsGrundy (a : ℕ) (G : ℤ → ℤ → ℤ) : Prop :=
  ∀ x y, G x y =
    if x<0 ∨ y<0 then -1 else
      mex3 (G (x-a) (y-2*a)) (G (x-3*a) (y-4*a)) (G (x-4*a) (y-6*a))

private theorem shift_div (x d k : ℤ) (hd : 0<d) : (x-k*d)/d = x/d-k := by
  have h := Int.add_mul_ediv_right x (-k) (ne_of_gt hd)
  simpa [sub_eq_add_neg,neg_mul] using h

theorem original_grundy (a : ℕ) (ha : 0<a) : IsGrundy a (originalValue a) := by
  intro x y
  have h₁ : 0 < (a:ℤ) := by omega
  have h₂ : 0 < 2*(a:ℤ) := by omega
  by_cases h : x<0 ∨ y<0
  · rw [ite_eq_left h]
    unfold originalValue value
    rw [ite_eq_left]
    rcases h with hx|hy
    · exact Or.inl ((Int.ediv_neg_of_neg_of_pos hx h₁))
    · exact Or.inr ((Int.ediv_neg_of_neg_of_pos hy h₂))
  rw [ite_eq_right h]
  have hx : 0 ≤ x/(a:ℤ) := Int.ediv_nonneg (by omega) (by omega)
  have hy : 0 ≤ y/(2*(a:ℤ)) := Int.ediv_nonneg (by omega) (by omega)
  have hs := mex_recurrence (x/(a:ℤ)).toNat (y/(2*(a:ℤ))).toNat
  unfold localOK at hs
  rw [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy] at hs
  unfold originalValue
  rw [show x-a = x-1*(a:ℤ) by omega, show y-2*a = y-1*(2*(a:ℤ)) by omega,
    show y-4*a = y-2*(2*(a:ℤ)) by omega, show y-6*a = y-3*(2*(a:ℤ)) by omega]
  simpa only [shift_div _ _ _ h₁,shift_div _ _ _ h₂] using hs

/-- The three-option recurrence uniquely specifies the game value. -/
theorem unique_grundy (a : ℕ) (ha : 0<a) {G H : ℤ → ℤ → ℤ}
    (hG : IsGrundy a G) (hH : IsGrundy a H) : G = H := by
  funext x y
  generalize he : (x+1).toNat=n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    rw [hG x y, hH x y]
    split
    · rfl
    · congr 1 <;> apply ih _ (by omega) _ _ rfl

theorem complete_value (a : ℕ) (ha : 0<a) :
    IsGrundy a (originalValue a) ∧ ∀ G, IsGrundy a G → G = originalValue a :=
  ⟨original_grundy a ha,fun _ h => unique_grundy a ha h (original_grundy a ha)⟩


end LSYFigure17Grundy
