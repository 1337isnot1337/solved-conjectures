import Conjectures.CillerueloQuasiSidon.LowerLayout
import Conjectures.CillerueloQuasiSidon.Stages

/-!
# The concrete marks of one stage

`Stage` collects the data of one stage of the construction with the properties they need:
`n` principal labels with progression steps and shifts, `S` secondary labels (`S = 1` when the
stage has one label position), the packed lower positions (`T` radices; the label position `jL`,
the active plane `jA`, the secondary label position `jS`, and further positions whose digit sets
depend on the principal label: lines and options), the active plane over `𝔽_P` with directions
and offsets, and the finite codes of roles.md.

A mark is `((label, secondary label, code input), (word, index, travel, digit choices))`; the
marks of level `a` of the stage are the product set `Stage.marks a`, and `Stage.val` is the raw
mark `U₂ (A_q w + a_i x + c_{i,w}) + lower`.

Proved here, for every `Stage`:
* `val_range`: a mark of level `a` lies in `[4^{h+a}, 4^{h+a+1})`;
* `val_inj`: distinct marks have distinct values;
* `val_sum_inj`: on retained pairs (`Ret`) the sum of the values is injective, through
  `instage_inj`;
* `card_nonRet_le`: at most a proportion `frac = 1/n + [S ≠ 1]/S + η + 2 ε` of the pairs of marks
  of two levels is not retained;
* `card_marks_ge`, `card_marks_le`: there are about `2^{h+a}` marks of level `a`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The travel accuracy of planes.md. -/
noncomputable def stageDelta : ℝ := 1 / 10 ^ 13

/-- The data of one stage. See the module docstring. -/
structure Stage where
  /-- first level -/
  h : ℕ
  /-- width -/
  W : ℕ
  /-- number of principal labels -/
  n : ℕ
  /-- number of secondary labels -/
  S : ℕ
  /-- number of lower positions -/
  T : ℕ
  /-- the principal label position -/
  jL : ℕ
  /-- the active plane position -/
  jA : ℕ
  /-- the secondary label position -/
  jS : ℕ
  /-- the lower modulus -/
  U₂ : ℕ
  /-- the word scale -/
  Aq : ℕ
  /-- the number of progression indices -/
  X0 : ℕ
  /-- the code modulus -/
  M : ℕ
  /-- the number of code inputs -/
  Z : ℕ
  /-- the prime of the active plane -/
  P : ℕ
  /-- the radices of the lower positions -/
  rad : ℕ → ℕ
  /-- progression steps -/
  step : ℕ → ℕ
  /-- shifts -/
  shift : ℕ → ℕ → ℕ
  /-- digit of a principal label -/
  labDig : ℕ → ℕ
  /-- digit of a secondary label -/
  secDig : ℕ → ℕ
  /-- number of choices in a further position -/
  b : ℕ → ℕ
  /-- digit of choice `c` in position `k` for label `i` -/
  dg : ℕ → ℕ → ℕ → ℕ
  /-- directions of the active plane -/
  dir : ℕ → ZMod P × ZMod P
  /-- offsets: label, secondary label, word, index, code input -/
  off : ℕ → ℕ → ℕ → ℕ → Fin Z → ZMod P × ZMod P
  /-- code of the first role -/
  Xc : Fin W → Fin (max S 2) → Fin Z → ZMod M × ZMod M
  /-- code of the second role -/
  Yc : Fin W → Fin (max S 2) → Fin Z → ZMod M × ZMod M
  /-- excluded code inputs -/
  Bad : Fin W → Fin W → Fin (max S 2) → Fin (max S 2) → Finset (Fin Z × Fin Z)
  /-- number of travel parameters at a level -/
  R : ℕ → ℕ
  /-- accuracy of the offsets -/
  ρ : ℝ
  /-- proportion of incompatible labels -/
  η : ℝ
  /-- proportion of excluded code inputs -/
  ε : ℝ
  /-- the constant of the volume of the parameters -/
  Cv : ℝ
  hP : P.Prime
  hM : 0 < M
  hZ : 0 < Z
  hZM : Z ≤ M
  hMZ : M ≤ 3072 * Z
  hn : 2 ≤ n
  hS : 1 ≤ S
  hη : 0 ≤ η
  hε : 0 ≤ ε
  hCv : 0 < Cv
  hjL : jL < T
  hjA : jA < T
  hjS : jS < T
  hLA : jL ≠ jA
  hLS : jL ≠ jS
  hAS : jA ≠ jS
  hU : U₂ = ∏ k ∈ range T, rad k
  hAq_ge : 4 ^ h ≤ U₂ * Aq
  hAq_le : U₂ * Aq ≤ 2 * 4 ^ h
  hX0 : 0 < X0
  hXstep : ∀ i < n, X0 ≤ step i
  hcop : ∀ i < n, ∀ j < n, i ≠ j → Nat.Coprime (step i) (step j)
  hup : ∀ i < n, ∀ w, ∀ x < X0, 2 * (step i * x + shift i w) < Aq
  hlab : ∀ i < n, 2 * labDig i < rad jL
  hlab_dec : ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n, labDig i + labDig j = labDig k + labDig l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  hsec : ∀ i < S, 2 * secDig i < rad jS
  hsec_dec : ∀ i < S, ∀ j < S, ∀ k < S, ∀ l < S, secDig i + secDig j = secDig k + secDig l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  hradA : rad jA = 4 * P ^ 2
  hb : ∀ k, 0 < b k
  hb_spec : b jL = 1 ∧ b jA = 1 ∧ b jS = 1
  hdg : ∀ k < T, k ≠ jL → k ≠ jA → k ≠ jS → ∀ i < n, ∀ c < b k, 2 * dg k i c < rad k
  hdg_inj : ∀ k < T, k ≠ jL → k ≠ jA → k ≠ jS → ∀ i < n, ∀ c < b k, ∀ c' < b k,
    dg k i c = dg k i c' → c = c'
  hdet : haveI := Fact.mk hP; ∀ i < n, ∀ j < n, i ≠ j → det2 (dir i) (dir j) ≠ 0
  hR_hi : ∀ a < W, (R a : ℝ) * M * 2 ^ a ≤ stageDelta * P
  hR_lo : ∀ a < W, stageDelta * P ≤ 2 * ((R a : ℝ) * M * 2 ^ a)
  hρ : 2 * M * ρ * 2 ^ W ≤ stageDelta
  hXinj : ∀ a i, Function.Injective (Xc a i)
  hYinj : ∀ a i, Function.Injective (Yc a i)
  horder : ∀ a b a' b' i j i' j' z z' w w', (z, z') ∉ Bad a b i j →
    (w, w') ∉ Bad a' b' i' j' → Xc a i z + Yc b j z' = Xc a' i' w + Yc b' j' w' →
    max a b = max a' b' → a ≠ b → a' ≠ b' → (a < b ↔ a' < b')
  hswap : ∀ a b a' b' i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
    Xc a i z + Yc b j z' ≠ Xc a' j w + Yc b' i w'
  hrec : ∀ a b i j z z' w w', i ≠ j → (z, z') ∉ Bad a b i j →
    Xc a i z + Yc b j z' = Xc a i w + Yc b j w' → z = w ∧ z' = w'
  hBad : ∀ a b i j, ((Bad a b i j).card : ℝ) ≤ ε * (Z : ℝ) ^ 2
  hincompat : ∀ i < n, (Nat.card {j : ℕ // j < n ∧
    ¬ ∀ k < T, k ≠ jL → k ≠ jA → k ≠ jS → ∀ c₁ < b k, ∀ c₂ < b k, ∀ c₁' < b k, ∀ c₂' < b k,
      dg k i c₁ + dg k j c₂ = dg k i c₁' + dg k j c₂' →
        dg k i c₁ = dg k i c₁' ∧ dg k j c₂ = dg k j c₂'} : ℝ) ≤ η * n
  hoffX : haveI := Fact.mk hP; ∀ i < n, ∀ j < n, i < j → ∀ (σ : Fin (max S 2)), σ.val < S → ∀ (a : Fin W) w,
    IsLevel a w → ∀ x < X0, ∀ z,
      Near (((crd (dir i) (dir j) (off i σ w x z)).1.val : ℝ) / P -
        ((Xc a σ z).1.val : ℝ) / M) ρ ∧
      Near (((crd (dir i) (dir j) (off i σ w x z)).2.val : ℝ) / P -
        (((Xc a σ z).2.val : ℝ) + oddFrac a w / 4) / M) ρ
  hoffY : haveI := Fact.mk hP; ∀ i < n, ∀ j < n, j < i → ∀ (σ : Fin (max S 2)) (τ : Fin (max S 2)), σ.val < S →
    τ.val = (if S = 1 then 1 else σ.val) → ∀ (a : Fin W) w, IsLevel a w → ∀ x < X0, ∀ z,
      Near (((crd (dir j) (dir i) (off i σ w x z)).1.val : ℝ) / P -
        (((Yc a τ z).1.val : ℝ) + evenFrac a w / 4) / M) ρ ∧
      Near (((crd (dir j) (dir i) (off i σ w x z)).2.val : ℝ) / P -
        ((Yc a τ z).2.val : ℝ) / M) ρ
  hvol_ge : (2 : ℝ) ^ h ≤ Cv * ((n : ℝ) * S * X0 * P * ∏ k ∈ range T, (b k : ℝ))
  hvol_le : (n : ℝ) * S * X0 * P * ∏ k ∈ range T, (b k : ℝ) ≤ Cv * 2 ^ h

/-- The words of level `a`. -/
def stageWords (a : ℕ) : Finset ℕ := Ico (4 ^ a) (4 ^ a + (4 ^ a + 1) / 2)

lemma mem_stageWords {a w : ℕ} : w ∈ stageWords a ↔ IsLevel a w := by
  unfold stageWords IsLevel
  rw [mem_Ico]
  omega

lemma card_stageWords (a : ℕ) : (stageWords a).card = (4 ^ a + 1) / 2 := by
  simp [stageWords]

lemma isLevel_unique {a a' w : ℕ} (h : IsLevel a w) (h' : IsLevel a' w) : a = a' := by
  have key : ∀ x y : ℕ, IsLevel x w → IsLevel y w → ¬ x < y := by
    intro x y hx hy hxy
    have : 4 ^ (x + 1) ≤ 4 ^ y := Nat.pow_le_pow_right (by norm_num) hxy
    rw [pow_succ] at this
    unfold IsLevel at hx hy
    omega
  have := key a a' h h'
  have := key a' a h' h
  omega

/-- The rounding step: equal coordinates modulo `P`, after travels smaller than a cell, come from
equal code digits. -/
lemma code_coord_eq {P M : ℕ} [NeZero P] [NeZero M] {ρ δ : ℝ} (hδ : δ ≤ 1 / 256)
    (hρ : 2 * M * ρ ≤ δ) (x y : ZMod M) (f : ℝ) (A A' : ZMod P) (r r' : ℕ)
    (hr : (r : ℝ) * M ≤ δ * P) (hr' : (r' : ℝ) * M ≤ δ * P)
    (hA : Near ((A.val : ℝ) / P - ((x.val : ℝ) + f) / M) ρ)
    (hA' : Near ((A'.val : ℝ) / P - ((y.val : ℝ) + f) / M) ρ)
    (h : A + (r : ZMod P) = A' + (r' : ZMod P)) : x = y := by
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hz : (((A.val : ℤ) + r - A'.val - r' : ℤ) : ZMod P) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
    ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨k, hk⟩ := hz
  obtain ⟨m, hm⟩ := hA
  obtain ⟨m', hm'⟩ := hA'
  have hkR : (A.val : ℝ) + r - A'.val - r' = P * k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) ≤ (r : ℝ) * M / P := by positivity
  have hr0' : (0 : ℝ) ≤ (r' : ℝ) * M / P := by positivity
  have hr1 : (r : ℝ) * M / P ≤ δ := by rw [div_le_iff₀ hP]; exact hr
  have hr1' : (r' : ℝ) * M / P ≤ δ := by rw [div_le_iff₀ hP]; exact hr'
  set e : ℝ := (A.val : ℝ) / P - ((x.val : ℝ) + f) / M - m with he
  set e' : ℝ := (A'.val : ℝ) / P - ((y.val : ℝ) + f) / M - m' with he'
  have key : (x.val : ℝ) - y.val - M * (k - m + m') =
      M * e' - M * e - (r : ℝ) * M / P + (r' : ℝ) * M / P := by
    have hk' : (k : ℝ) = ((A.val : ℝ) + r - A'.val - r') / P := by
      rw [hkR]; field_simp
    rw [he, he', hk']; field_simp; ring
  have hMe : |(M : ℝ) * e| ≤ M * ρ := by
    rw [abs_mul, abs_of_pos hM]; exact mul_le_mul_of_nonneg_left hm hM.le
  have hMe' : |(M : ℝ) * e'| ≤ M * ρ := by
    rw [abs_mul, abs_of_pos hM]; exact mul_le_mul_of_nonneg_left hm' hM.le
  have hlt : |(x.val : ℝ) - y.val - M * (k - m + m')| < 1 := by
    rw [key, abs_lt]
    rw [abs_le] at hMe hMe'
    constructor <;> linarith [hMe.1, hMe.2, hMe'.1, hMe'.2]
  have hltZ : |(x.val : ℤ) - y.val - M * (k - m + m')| < 1 := by exact_mod_cast hlt
  have h0 : (x.val : ℤ) - y.val = M * (k - m + m') := by
    have := Int.abs_lt_one_iff.1 hltZ; omega
  have hx := x.val_lt
  have hy := y.val_lt
  have hxy : x.val = y.val := by
    have hd : (M : ℤ) ∣ (x.val : ℤ) - y.val := ⟨_, h0⟩
    have : (x.val : ℤ) - y.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  exact ZMod.val_injective M hxy

namespace Stage

variable (s : Stage)

instance : Fact s.P.Prime := ⟨s.hP⟩

/-- A mark: `((label, secondary label, code input), (word, index, travel, choices))`. -/
abbrev Mk : Type := (ℕ × ℕ × Fin s.Z) × (ℕ × ℕ × ℕ × (Fin s.T → ℕ))

/-- The labels and code inputs. -/
def heads : Finset (ℕ × ℕ × Fin s.Z) := range s.n ×ˢ range s.S ×ˢ univ

/-- The remaining data of a mark of level `a`. -/
def tails (a : ℕ) : Finset (ℕ × ℕ × ℕ × (Fin s.T → ℕ)) :=
  stageWords a ×ˢ range s.X0 ×ˢ range (s.R a) ×ˢ Fintype.piFinset fun k : Fin s.T => range (s.b k)

/-- The marks of level `a` of the stage. -/
def marks (a : ℕ) : Finset s.Mk := s.heads ×ˢ s.tails a

/-- Being a mark of some level. -/
def Valid (m : s.Mk) : Prop := ∃ a < s.W, m ∈ s.marks a

lemma mem_marks {a : ℕ} {m : s.Mk} : m ∈ s.marks a ↔
    m.1.1 < s.n ∧ m.1.2.1 < s.S ∧ IsLevel a m.2.1 ∧ m.2.2.1 < s.X0 ∧ m.2.2.2.1 < s.R a ∧
      ∀ k : Fin s.T, m.2.2.2.2 k < s.b k := by
  simp [marks, heads, tails, mem_stageWords, and_assoc]

/-- The point of a mark in the active plane. -/
def pt (m : s.Mk) : ZMod s.P × ZMod s.P :=
  s.off m.1.1 m.1.2.1 m.2.1 m.2.2.1 m.1.2.2 + smul2 (m.2.2.2.1 : ZMod s.P) (s.dir m.1.1)

/-- The digits of the lower positions of a mark. -/
def digit (m : s.Mk) (k : ℕ) : ℕ :=
  if k = s.jL then s.labDig m.1.1 else if k = s.jA then ptPack s.P (s.pt m)
  else if k = s.jS then s.secDig m.1.2.1
  else if hk : k < s.T then s.dg k m.1.1 (m.2.2.2.2 ⟨k, hk⟩) else 0

/-- The packed lower part. -/
def lower (m : s.Mk) : ℕ := pack s.rad (s.digit m) s.T

/-- The raw mark. -/
def val (m : s.Mk) : ℕ :=
  markVal s.U₂ s.Aq s.step s.shift m.1.1 m.2.1 m.2.2.1 (s.lower m)

lemma digit_jL (m : s.Mk) : s.digit m s.jL = s.labDig m.1.1 := by simp [digit]

lemma digit_jA (m : s.Mk) : s.digit m s.jA = ptPack s.P (s.pt m) := by
  simp [digit, s.hLA.symm]

lemma digit_jS (m : s.Mk) : s.digit m s.jS = s.secDig m.1.2.1 := by
  simp [digit, s.hLS.symm, s.hAS.symm]

lemma digit_other (m : s.Mk) {k : ℕ} (hk : k < s.T) (h1 : k ≠ s.jL) (h2 : k ≠ s.jA)
    (h3 : k ≠ s.jS) : s.digit m k = s.dg k m.1.1 (m.2.2.2.2 ⟨k, hk⟩) := by
  simp [digit, h1, h2, h3, hk]

lemma digit_double_lt {m : s.Mk} (hm : s.Valid m) :
    ∀ k < s.T, 2 * s.digit m k < s.rad k := by
  obtain ⟨a, _, hm⟩ := hm
  rw [s.mem_marks] at hm
  obtain ⟨h1, h2, _, _, _, h6⟩ := hm
  intro k hk
  by_cases e1 : k = s.jL
  · rw [e1, digit_jL]; exact s.hlab _ h1
  by_cases e2 : k = s.jA
  · have : NeZero s.P := ⟨s.hP.ne_zero⟩
    rw [e2, digit_jA, s.hradA]; exact ptPack_double_lt _
  by_cases e3 : k = s.jS
  · rw [e3, digit_jS]; exact s.hsec _ h2
  rw [s.digit_other m hk e1 e2 e3]
  exact s.hdg k hk e1 e2 e3 _ h1 _ (h6 ⟨k, hk⟩)

lemma two_mul_lower_lt {m : s.Mk} (hm : s.Valid m) : 2 * s.lower m < s.U₂ := by
  unfold lower
  rw [s.hU, two_mul, pack_add]
  apply pack_lt
  intro k hk
  have := s.digit_double_lt hm k hk
  omega

/-- A mark of level `a` lies in `[4^{h+a}, 4^{h+a+1})`. -/
theorem val_range {a : ℕ} (ha : a < s.W) {m : s.Mk} (hm : m ∈ s.marks a) :
    4 ^ (s.h + a) ≤ s.val m ∧ s.val m < 4 ^ (s.h + a + 1) := by
  have hv : s.Valid m := ⟨a, ha, hm⟩
  have hlow := s.two_mul_lower_lt hv
  rw [s.mem_marks] at hm
  obtain ⟨h1, _, h3, h4, _, _⟩ := hm
  have hu := s.hup _ h1 m.2.1 _ h4
  unfold IsLevel at h3
  unfold val markVal
  set w := m.2.1
  set e := s.step m.1.1 * m.2.2.1 + s.shift m.1.1 w with he
  have e' : s.Aq * w + s.step m.1.1 * m.2.2.1 + s.shift m.1.1 w = s.Aq * w + e := by
    rw [he]; ring
  rw [e']
  constructor
  · calc 4 ^ (s.h + a) = 4 ^ s.h * 4 ^ a := pow_add _ _ _
      _ ≤ (s.U₂ * s.Aq) * w := Nat.mul_le_mul s.hAq_ge h3.1
      _ = s.U₂ * (s.Aq * w) := by ring
      _ ≤ s.U₂ * (s.Aq * w + e) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  · have hw : w + 1 ≤ 2 * 4 ^ a := by
      have : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
      omega
    calc s.U₂ * (s.Aq * w + e) + s.lower m < s.U₂ * (s.Aq * w + e) + s.U₂ := by omega
      _ = s.U₂ * (s.Aq * w + e + 1) := by ring
      _ ≤ s.U₂ * (s.Aq * (w + 1)) := by
          apply Nat.mul_le_mul_left
          rw [Nat.mul_add, mul_one]
          omega
      _ = (s.U₂ * s.Aq) * (w + 1) := by ring
      _ ≤ (2 * 4 ^ s.h) * (2 * 4 ^ a) := Nat.mul_le_mul s.hAq_le hw
      _ = 4 ^ (s.h + a + 1) := by rw [pow_succ, pow_add]; ring

lemma delta_bounds : (0 : ℝ) ≤ stageDelta ∧ stageDelta ≤ 1 / 256 := by
  unfold stageDelta; constructor <;> norm_num

lemma two_M_rho : 2 * (s.M : ℝ) * s.ρ ≤ stageDelta := by
  by_cases h : 0 ≤ s.ρ
  · refine le_trans ?_ s.hρ
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · have h0 : 2 * (s.M : ℝ) * s.ρ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt (not_le.1 h))
    exact h0.trans delta_bounds.1

/-- The travel parameter of a mark is small. -/
lemma trav_bound {a : ℕ} (ha : a < s.W) {r : ℕ} (hr : r < s.R a) :
    (r : ℝ) * s.M * 2 ^ a ≤ stageDelta * s.P := by
  refine le_trans ?_ (s.hR_hi a ha)
  have : (r : ℝ) ≤ s.R a := by exact_mod_cast hr.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity))
    (by positivity)

/-- The plane point, the label, the secondary label, the word and the index determine the code
input and the travel parameter. -/
lemma inp_trav_eq {i σ w x a a' : ℕ} (hi : i < s.n) (hσ : σ < s.S) (ha : a < s.W)
    (hw : IsLevel a w) (hx : x < s.X0) (z z' : Fin s.Z) {r r' : ℕ} (hr : r < s.R a)
    (hr' : r' < s.R a') (haa : a' = a)
    (h : s.off i σ w x z + smul2 (r : ZMod s.P) (s.dir i) =
      s.off i σ w x z' + smul2 (r' : ZMod s.P) (s.dir i)) : z = z' ∧ r = r' := by
  subst haa
  have : Fact s.P.Prime := ⟨s.hP⟩
  have : NeZero s.P := ⟨s.hP.ne_zero⟩
  have : NeZero s.M := ⟨s.hM.ne'⟩
  have hPpos : (0 : ℝ) < s.P := by exact_mod_cast s.hP.pos
  have htr := s.trav_bound ha hr
  have htr' := s.trav_bound ha hr'
  have small : ∀ t : ℕ, (t : ℝ) * s.M * 2 ^ a' ≤ stageDelta * s.P →
      (t : ℝ) * s.M ≤ stageDelta * s.P := fun t ht =>
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))) ht
  have hrP : r < s.P := (travel_bound hPpos s.hM _ delta_bounds.2 htr).1
  have hrP' : r' < s.P := (travel_bound hPpos s.hM _ delta_bounds.2 htr').1
  have h0 : ((0 : ℕ) : ℝ) * s.M ≤ stageDelta * s.P := by
    simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg delta_bounds.1 hPpos.le
  have hσ' : σ < max s.S 2 := lt_of_lt_of_le hσ (le_max_left _ _)
  set σf : Fin (max s.S 2) := ⟨σ, hσ'⟩ with hσf
  set af : Fin s.W := ⟨a', ha⟩ with haf
  -- another label
  obtain ⟨j, hj, hji⟩ : ∃ j < s.n, j ≠ i := by
    have := s.hn
    by_cases hi0 : i = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, Ne.symm hi0⟩
  have key : z = z' ∧ (r : ZMod s.P) = r' := by
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · have hd := s.hdet j hj i hi hji
      set τf : Fin (max s.S 2) := ⟨if s.S = 1 then 1 else σ, by
        split_ifs
        · exact lt_of_lt_of_le one_lt_two (le_max_right _ _)
        · exact hσ'⟩ with hτf
      have Y1 := s.hoffY i hi j hj hlt σf τf hσ rfl af w hw x hx z
      have Y2 := s.hoffY i hi j hj hlt σf τf hσ rfl af w hw x hx z'
      have hc := congrArg (crd (s.dir j) (s.dir i)) h
      simp only [crd_add, crd_smul_right hd] at hc
      have c1 := congrArg Prod.fst hc
      have c2 := congrArg Prod.snd hc
      simp only [Prod.fst_add, Prod.snd_add] at c1 c2
      have y2 := code_coord_eq delta_bounds.2 s.two_M_rho
        (s.Yc af τf z).2 (s.Yc af τf z').2 0 _ _ r r' (small r htr) (small r' htr')
        (by simpa only [add_zero] using Y1.2) (by simpa only [add_zero] using Y2.2) c2
      have y1 := code_coord_eq delta_bounds.2 s.two_M_rho
        (s.Yc af τf z).1 (s.Yc af τf z').1 (evenFrac a' w / 4) _ _ 0 0 h0 h0 Y1.1 Y2.1
        (by simpa only [Nat.cast_zero, add_zero] using c1)
      have hz : z = z' := s.hYinj af τf (Prod.ext y1 y2)
      subst hz
      exact ⟨rfl, add_left_cancel c2⟩
    · have hd := s.hdet i hi j hj hji.symm
      have X1 := s.hoffX i hi j hj hlt σf hσ af w hw x hx z
      have X2 := s.hoffX i hi j hj hlt σf hσ af w hw x hx z'
      have hc := congrArg (crd (s.dir i) (s.dir j)) h
      simp only [crd_add, crd_smul_left hd] at hc
      have c1 := congrArg Prod.fst hc
      have c2 := congrArg Prod.snd hc
      simp only [Prod.fst_add, Prod.snd_add] at c1 c2
      have x1 := code_coord_eq delta_bounds.2 s.two_M_rho
        (s.Xc af σf z).1 (s.Xc af σf z').1 0 _ _ r r' (small r htr) (small r' htr')
        (by simpa only [add_zero] using X1.1) (by simpa only [add_zero] using X2.1) c1
      have x2 := code_coord_eq delta_bounds.2 s.two_M_rho
        (s.Xc af σf z).2 (s.Xc af σf z').2 (oddFrac a' w / 4) _ _ 0 0 h0 h0 X1.2 X2.2
        (by simpa only [Nat.cast_zero, add_zero] using c2)
      have hz : z = z' := s.hXinj af σf (Prod.ext x1 x2)
      subst hz
      exact ⟨rfl, add_left_cancel c1⟩
  refine ⟨key.1, ?_⟩
  have := congrArg ZMod.val key.2
  rwa [ZMod.val_natCast_of_lt hrP, ZMod.val_natCast_of_lt hrP'] at this

lemma ptPack_inj' {p : ℕ} [NeZero p] {a b : ZMod p × ZMod p} (h : ptPack p a = ptPack p b) :
    a = b := by
  have h2 : ptPack p a + ptPack p a = ptPack p b + ptPack p b := by rw [h]
  have := ptPack_add_decode h2
  have ha := a.1.val_lt; have hb := b.1.val_lt
  have e : 2 * p * a.2.val + a.1.val = 2 * p * b.2.val + b.1.val := by
    unfold ptPack at h; linarith
  obtain ⟨e2, e1⟩ := split_sum (U₂ := 2 * p) (by omega) (by omega) e
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

/-- Distinct marks have distinct values. -/
theorem val_inj {m m' : s.Mk} (hm : s.Valid m) (hm' : s.Valid m') (h : s.val m = s.val m') :
    m = m' := by
  have hl := s.two_mul_lower_lt hm
  have hl' := s.two_mul_lower_lt hm'
  have hd := s.digit_double_lt hm
  have hd' := s.digit_double_lt hm'
  obtain ⟨a, ha, hma⟩ := hm
  obtain ⟨a', ha', hma'⟩ := hm'
  rw [s.mem_marks] at hma hma'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hma
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hma'
  unfold val markVal at h
  obtain ⟨hUp, hLow⟩ := split_sum (by omega) (by omega) h
  unfold lower at hLow
  have dig := pack_inj s.rad _ _ s.T (fun k hk => by have := hd k hk; omega)
    (fun k hk => by have := hd' k hk; omega) hLow
  -- labels
  have eL := dig s.jL s.hjL
  rw [digit_jL, digit_jL] at eL
  have ei : m.1.1 = m'.1.1 := by
    have := s.hlab_dec _ h1 _ h1 _ h1' _ h1' (by rw [eL])
    omega
  have eS := dig s.jS s.hjS
  rw [digit_jS, digit_jS] at eS
  have eσ : m.1.2.1 = m'.1.2.1 := by
    have := s.hsec_dec _ h2 _ h2 _ h2' _ h2' (by rw [eS])
    omega
  -- word and index
  have u := s.hup _ h1 m.2.1 _ h4
  have u' := s.hup _ h1' m'.2.1 _ h4'
  rw [add_assoc, add_assoc] at hUp
  obtain ⟨ew, er⟩ := split_sum (by omega) (by omega) hUp
  rw [← ei, ← ew] at er
  have ex : m.2.2.1 = m'.2.2.1 := by
    have hstep : 0 < s.step m.1.1 := lt_of_lt_of_le s.hX0 (s.hXstep _ h1)
    exact Nat.eq_of_mul_eq_mul_left hstep (Nat.add_right_cancel er)
  -- the further choices
  have ec : m.2.2.2.2 = m'.2.2.2.2 := by
    funext k
    have hk := k.isLt
    have hb1 := s.hb_spec
    have one : ∀ j : ℕ, (k : ℕ) = j → s.b j = 1 → m.2.2.2.2 k = m'.2.2.2.2 k := by
      intro j hj hbj
      have x1 := h6 k
      have x2 := h6' k
      rw [hj, hbj] at x1 x2
      omega
    by_cases e1 : (k : ℕ) = s.jL
    · exact one _ e1 hb1.1
    by_cases e2 : (k : ℕ) = s.jA
    · exact one _ e2 hb1.2.1
    by_cases e3 : (k : ℕ) = s.jS
    · exact one _ e3 hb1.2.2
    have := dig k hk
    rw [s.digit_other m hk e1 e2 e3, s.digit_other m' hk e1 e2 e3, ← ei] at this
    exact s.hdg_inj k hk e1 e2 e3 _ h1 _ (h6 k) _ (h6' k) this
  -- the plane
  have : NeZero s.P := ⟨s.hP.ne_zero⟩
  have eA := dig s.jA s.hjA
  rw [digit_jA, digit_jA] at eA
  have ept := ptPack_inj' eA
  unfold pt at ept
  rw [← ei, ← eσ, ← ew, ← ex] at ept
  have eaa : a' = a := isLevel_unique (ew ▸ h3') h3
  obtain ⟨ez, et⟩ := s.inp_trav_eq h1 h2 ha h3 h4 m.1.2.2 m'.1.2.2 h5 h5' eaa ept
  exact Prod.ext (Prod.ext ei (Prod.ext eσ ez))
    (Prod.ext ew (Prod.ext ex (Prod.ext et ec)))

/-! ### Retained pairs -/

/-- The further digit sets of the labels `i` and `j` are compatible. -/
def Compat (i j : ℕ) : Prop :=
  ∀ k < s.T, k ≠ s.jL → k ≠ s.jA → k ≠ s.jS → ∀ c₁ < s.b k, ∀ c₂ < s.b k, ∀ c₁' < s.b k,
    ∀ c₂' < s.b k, s.dg k i c₁ + s.dg k j c₂ = s.dg k i c₁' + s.dg k j c₂' →
      s.dg k i c₁ = s.dg k i c₁' ∧ s.dg k j c₂ = s.dg k j c₂'

lemma compat_symm {i j : ℕ} (h : s.Compat i j) : s.Compat j i := by
  intro k hk h1 h2 h3 c₁ x1 c₂ x2 c₁' x3 c₂' x4 e
  have := h k hk h1 h2 h3 c₂ x2 c₁ x1 c₂' x4 c₁' x3 (by omega)
  exact ⟨this.2, this.1⟩

lemma max_pos : 0 < max s.S 2 := lt_of_lt_of_le two_pos (le_max_right _ _)

/-- The tag of a secondary label in the first role. -/
def tagX (σ : ℕ) : Fin (max s.S 2) := ⟨σ % max s.S 2, Nat.mod_lt _ s.max_pos⟩

/-- The tag of a secondary label in the second role: tags `0, 1` when there is one secondary
label. -/
def tagY (σ : ℕ) : Fin (max s.S 2) := s.tagX (if s.S = 1 then 1 else σ)

lemma tagX_val {σ : ℕ} (h : σ < s.S) : (s.tagX σ).val = σ :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le h (le_max_left _ _))

lemma tagY_val {σ : ℕ} (h : σ < s.S) : (s.tagY σ).val = if s.S = 1 then 1 else σ := by
  refine Nat.mod_eq_of_lt ?_
  split_ifs
  · exact lt_of_lt_of_le one_lt_two (le_max_right _ _)
  · exact lt_of_lt_of_le h (le_max_left _ _)

/-- Retention of labels and code inputs, at levels `a`, `b`. -/
def RetH (a b : Fin s.W) (θ θ' : ℕ × ℕ × Fin s.Z) : Prop :=
  θ.1 < θ'.1 ∧ (s.S ≠ 1 → θ.2.1 ≠ θ'.2.1) ∧ s.Compat θ.1 θ'.1 ∧
    (θ.2.2, θ'.2.2) ∉ s.Bad a b (s.tagX θ.2.1) (s.tagY θ'.2.1)

/-- A retained ordered pair of marks, the mark of the smaller label first. -/
def Ret (μ ν : s.Mk) : Prop :=
  ∃ a b : Fin s.W, μ ∈ s.marks a ∧ ν ∈ s.marks b ∧ s.RetH a b μ.1 ν.1

/-- **Injectivity on the retained pairs of a stage.** -/
theorem val_sum_inj {μ ν μ' ν' : s.Mk} (hr : s.Ret μ ν) (hr' : s.Ret μ' ν')
    (hsum : s.val μ + s.val ν = s.val μ' + s.val ν') : μ = μ' ∧ ν = ν' := by
  have : Fact s.P.Prime := ⟨s.hP⟩
  have : NeZero s.P := ⟨s.hP.ne_zero⟩
  have : NeZero s.M := ⟨s.hM.ne'⟩
  have : Nonempty (Fin s.W) := by obtain ⟨a, _⟩ := hr; exact ⟨a⟩
  let κ := {m : s.Mk // s.Valid m}
  have vm : ∀ m n : s.Mk, s.Ret m n → s.Valid m ∧ s.Valid n := by
    rintro m n ⟨a, b, h1, h2, -⟩
    exact ⟨⟨a, a.isLt, h1⟩, ⟨b, b.isLt, h2⟩⟩
  have hlv : ∀ m : κ, ∃ a : Fin s.W, m.1 ∈ s.marks a := by
    rintro ⟨m, a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩
  choose lev hlev using hlv
  have mm : ∀ m : κ, m.1.1.1 < s.n ∧ m.1.1.2.1 < s.S ∧ IsLevel (lev m) m.1.2.1 ∧
      m.1.2.2.1 < s.X0 ∧ m.1.2.2.2.1 < s.R (lev m) ∧ ∀ k : Fin s.T, m.1.2.2.2.2 k < s.b k :=
    fun m => (s.mem_marks).1 (hlev m)
  have lev_eq : ∀ (m : κ) (a : Fin s.W), m.1 ∈ s.marks a → lev m = a := by
    intro m a h
    exact Fin.ext (isLevel_unique (mm m).2.2.1 ((s.mem_marks).1 h).2.2.1)
  let Rt : κ → κ → Prop := fun m n => s.RetH (lev m) (lev n) m.1.1 n.1.1
  have toRt : ∀ (m n : κ), s.Ret m.1 n.1 → Rt m n := by
    rintro m n ⟨a, b, h1, h2, h⟩
    simp only [Rt, lev_eq m a h1, lev_eq n b h2]; exact h
  obtain ⟨v1, v2⟩ := vm _ _ hr
  obtain ⟨v3, v4⟩ := vm _ _ hr'
  have main := instage_inj (κ := κ) (P := s.P) (M := s.M) s.Xc s.Yc s.Bad s.horder s.hswap s.hrec
    s.ρ stageDelta delta_bounds.1 delta_bounds.2 s.hρ s.U₂ s.Aq s.step s.shift
    (fun m => m.1.1.1) lev (fun m => m.1.2.1) (fun m => m.1.2.2.1) (fun m => m.1.1.2.2)
    (fun m => m.1.2.2.2.1) (fun m => s.tagX m.1.1.2.1) (fun m => s.tagY m.1.1.2.1)
    (fun m => s.off m.1.1.1 m.1.1.2.1 m.1.2.1 m.1.2.2.1 m.1.1.2.2) s.dir (fun m => s.lower m.1) Rt
    ?hRet ?hdet (fun m => (mm m).2.2.1) ?hcop ?hidx (fun m => s.hup _ (mm m).1 _ _ (mm m).2.2.2.1)
    (fun m => s.two_mul_lower_lt m.2) (fun m => s.trav_bound (lev m).isLt (mm m).2.2.2.2.1)
    ?hoffX ?hoffY ?hHL ?htag ?hoff ?hHR (μ := ⟨μ, v1⟩) (ν := ⟨ν, v2⟩) (μ' := ⟨μ', v3⟩)
    (ν' := ⟨ν', v4⟩) (toRt _ _ hr) (toRt _ _ hr') hsum
  case hRet =>
    rintro m n ⟨h1, h2, _, h4⟩
    refine ⟨h1, fun e => ?_, h4⟩
    have e' := congrArg Fin.val e
    rw [s.tagX_val (mm m).2.1, s.tagY_val (mm n).2.1] at e'
    split_ifs at e' with hS
    · have := (mm m).2.1; omega
    · exact h2 hS e'
  case hdet =>
    rintro m n ⟨h1, _⟩
    exact s.hdet _ (mm m).1 _ (mm n).1 h1.ne
  case hcop =>
    rintro m n ⟨h1, _⟩
    exact s.hcop _ (mm m).1 _ (mm n).1 h1.ne
  case hidx =>
    rintro m n _
    exact ⟨lt_of_lt_of_le (mm m).2.2.2.1 (s.hXstep _ (mm n).1),
      lt_of_lt_of_le (mm n).2.2.2.1 (s.hXstep _ (mm m).1)⟩
  case hoffX =>
    rintro m n ⟨h1, _⟩
    have key := s.hoffX _ (mm m).1 _ (mm n).1 h1 (s.tagX m.1.1.2.1)
      (by rw [s.tagX_val (mm m).2.1]; exact (mm m).2.1) (lev m) _ (mm m).2.2.1 _ (mm m).2.2.2.1
      m.1.1.2.2
    rwa [s.tagX_val (mm m).2.1] at key
  case hoffY =>
    rintro m n ⟨h1, _⟩
    have key := s.hoffY _ (mm n).1 _ (mm m).1 h1 (s.tagX n.1.1.2.1) (s.tagY n.1.1.2.1)
      (by rw [s.tagX_val (mm n).2.1]; exact (mm n).2.1)
      (by rw [s.tagY_val (mm n).2.1, s.tagX_val (mm n).2.1]) (lev n) _ (mm n).2.2.1 _
      (mm n).2.2.2.1 n.1.1.2.2
    rwa [s.tagX_val (mm n).2.1] at key
  case htag =>
    intro m m' e
    have e' := congrArg Fin.val e
    rw [s.tagY_val (mm m).2.1, s.tagY_val (mm m').2.1] at e'
    apply Fin.ext
    rw [s.tagX_val (mm m).2.1, s.tagX_val (mm m').2.1]
    split_ifs at e' with hS
    · have := (mm m).2.1; have := (mm m').2.1; omega
    · exact e'
  case hoff =>
    intro m m' e1 e2 e3 e4 e5
    have e5' := congrArg Fin.val e5
    rw [s.tagX_val (mm m).2.1, s.tagX_val (mm m').2.1] at e5'
    simp only [e1, e2, e3, e4, e5']
  case hHL =>
    rintro m n m' n' ⟨h1, -⟩ ⟨h1', -⟩ heq
    have dd := pack_add_digits s.rad _ _ _ _ s.T
      (fun k hk => by
        have := s.digit_double_lt m.2 k hk
        have := s.digit_double_lt n.2 k hk
        omega)
      (fun k hk => by
        have := s.digit_double_lt m'.2 k hk
        have := s.digit_double_lt n'.2 k hk
        omega) heq
    have dL := dd s.jL s.hjL
    simp only [digit_jL] at dL
    have el : m.1.1.1 = m'.1.1.1 ∧ n.1.1.1 = n'.1.1.1 :=
      ordered_of_unordered h1 h1'
        (s.hlab_dec _ (mm m).1 _ (mm n).1 _ (mm m').1 _ (mm n').1 dL)
    refine ⟨el.1, el.2, ?_, ?_⟩
    · have dA := dd s.jA s.hjA
      simp only [digit_jA] at dA
      unfold pt at dA
      exact ptPack_add_decode dA
    · have dS := dd s.jS s.hjS
      simp only [digit_jS] at dS
      rcases s.hsec_dec _ (mm m).2.1 _ (mm n).2.1 _ (mm m').2.1 _ (mm n').2.1 dS with
        ⟨a1, a2⟩ | ⟨a1, a2⟩
      · left
        exact ⟨by rw [a1], by rw [a2]⟩
      · by_cases hS : s.S = 1
        · left
          have x1 := (mm m).2.1; have x2 := (mm n).2.1
          have x3 := (mm m').2.1; have x4 := (mm n').2.1
          have y1 : m'.1.1.2.1 = m.1.1.2.1 := by omega
          have y2 : n'.1.1.2.1 = n.1.1.2.1 := by omega
          exact ⟨by rw [y1], by rw [y2]⟩
        · right
          refine ⟨?_, ?_⟩
          · simp only [tagY, ite_eq_right hS, a2]
          · simp only [tagY, ite_eq_right hS, a1]
  case hHR =>
    rintro m n m' n' ⟨h1, _, h3, _⟩ _ heq e1 _ e3 e4 e5 e6 e7 f1 _ f3 f4 f5 f6 f7
    have dd := pack_add_digits s.rad _ _ _ _ s.T
      (fun k hk => by
        have := s.digit_double_lt m.2 k hk
        have := s.digit_double_lt n.2 k hk
        omega)
      (fun k hk => by
        have := s.digit_double_lt m'.2 k hk
        have := s.digit_double_lt n'.2 k hk
        omega) heq
    have e7' := congrArg Fin.val e7
    rw [s.tagX_val (mm m).2.1, s.tagX_val (mm m').2.1] at e7'
    have f7' : n.1.1.2.1 = n'.1.1.2.1 := by
      have f7v := congrArg Fin.val f7
      rw [s.tagY_val (mm n).2.1, s.tagY_val (mm n').2.1] at f7v
      split_ifs at f7v with hS
      · have := (mm n).2.1; have := (mm n').2.1; omega
      · exact f7v
    have both : ∀ k : Fin s.T, m.1.2.2.2.2 k = m'.1.2.2.2.2 k ∧
        n.1.2.2.2.2 k = n'.1.2.2.2.2 k := by
      intro k
      have hk := k.isLt
      have hb1 := s.hb_spec
      have one : ∀ j : ℕ, (k : ℕ) = j → s.b j = 1 →
          m.1.2.2.2.2 k = m'.1.2.2.2.2 k ∧ n.1.2.2.2.2 k = n'.1.2.2.2.2 k := by
        intro j hj hbj
        have x1 := (mm m).2.2.2.2.2 k
        have x2 := (mm m').2.2.2.2.2 k
        have x3 := (mm n).2.2.2.2.2 k
        have x4 := (mm n').2.2.2.2.2 k
        rw [hj, hbj] at x1 x2 x3 x4
        omega
      by_cases c1 : (k : ℕ) = s.jL
      · exact one _ c1 hb1.1
      by_cases c2 : (k : ℕ) = s.jA
      · exact one _ c2 hb1.2.1
      by_cases c3 : (k : ℕ) = s.jS
      · exact one _ c3 hb1.2.2
      have dk := dd k hk
      rw [s.digit_other _ hk c1 c2 c3, s.digit_other _ hk c1 c2 c3,
        s.digit_other _ hk c1 c2 c3, s.digit_other _ hk c1 c2 c3, ← e1, ← f1] at dk
      have := h3 k hk c1 c2 c3 _ ((mm m).2.2.2.2.2 k) _ ((mm n).2.2.2.2.2 k)
        _ ((mm m').2.2.2.2.2 k) _ ((mm n').2.2.2.2.2 k) dk
      exact ⟨s.hdg_inj k hk c1 c2 c3 _ (mm m).1 _ ((mm m).2.2.2.2.2 k) _
          ((mm m').2.2.2.2.2 k) this.1,
        s.hdg_inj k hk c1 c2 c3 _ (mm n).1 _ ((mm n).2.2.2.2.2 k) _
          ((mm n').2.2.2.2.2 k) this.2⟩
    constructor
    · exact Subtype.ext (Prod.ext (Prod.ext e1 (Prod.ext e7' e5))
        (Prod.ext e3 (Prod.ext e4 (Prod.ext e6 (funext fun k => (both k).1)))))
    · exact Subtype.ext (Prod.ext (Prod.ext f1 (Prod.ext f7' f5))
        (Prod.ext f3 (Prod.ext f4 (Prod.ext f6 (funext fun k => (both k).2)))))
  exact ⟨congrArg Subtype.val main.1, congrArg Subtype.val main.2⟩

/-! ### Counting -/

/-- The proportion of discarded pairs. -/
noncomputable def frac : ℝ :=
  (1 : ℝ) / s.n + (if s.S = 1 then (0 : ℝ) else (1 : ℝ) / s.S) + s.η + 2 * s.ε

lemma card_heads : s.heads.card = s.n * s.S * s.Z := by
  simp [heads, mul_assoc]

open scoped Classical in
/-- At most a proportion `frac` of the pairs of heads is retained in neither order. -/
lemma card_heads_nonRet (a b : Fin s.W) :
    (((s.heads ×ˢ s.heads).filter fun p => ¬ (s.RetH a b p.1 p.2 ∨ s.RetH b a p.2 p.1)).card : ℝ)
      ≤ s.frac * (s.heads.card : ℝ) ^ 2 := by
  set I := range s.n ×ˢ range s.S with hI
  have hIc : I.card = s.n * s.S := by simp [hI]
  let mk : (ℕ × ℕ) → Fin s.Z → ℕ × ℕ × Fin s.Z := fun q z => (q.1, q.2, z)
  let glue : ((ℕ × ℕ) × (ℕ × ℕ)) → Fin s.Z × Fin s.Z →
      (ℕ × ℕ × Fin s.Z) × (ℕ × ℕ × Fin s.Z) := fun q z => (mk q.1 z.1, mk q.2 z.2)
  let F : Finset ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ) → Finset (Fin s.Z × Fin s.Z)) →
      Finset ((ℕ × ℕ × Fin s.Z) × (ℕ × ℕ × Fin s.Z)) :=
    fun Q G => Q.biUnion fun q => (G q).image (glue q)
  have Fcard : ∀ Q G (c : ℝ), (∀ q ∈ Q, ((G q).card : ℝ) ≤ c) →
      ((F Q G).card : ℝ) ≤ Q.card * c := by
    intro Q G c h
    have h1 : ((F Q G).card : ℝ) ≤ ∑ q ∈ Q, ((G q).card : ℝ) := by
      exact_mod_cast card_biUnion_le.trans (sum_le_sum fun q _ => card_image_le)
    refine h1.trans ((sum_le_sum h).trans ?_)
    rw [sum_const, nsmul_eq_mul]
  set Q1 := (I ×ˢ I).filter fun q => q.1.1 = q.2.1 with hQ1
  set Q2 := (I ×ˢ I).filter fun q => s.S ≠ 1 ∧ q.1.2 = q.2.2 with hQ2
  set Q3 := (I ×ˢ I).filter fun q => ¬ s.Compat q.1.1 q.2.1 with hQ3
  set G4 : (ℕ × ℕ) × (ℕ × ℕ) → Finset (Fin s.Z × Fin s.Z) := fun q =>
    s.Bad a b (s.tagX q.1.2) (s.tagY q.2.2) with hG4
  set G5 : (ℕ × ℕ) × (ℕ × ℕ) → Finset (Fin s.Z × Fin s.Z) := fun q =>
    (s.Bad b a (s.tagX q.2.2) (s.tagY q.1.2)).image Prod.swap with hG5
  have hsub : ((s.heads ×ˢ s.heads).filter fun p =>
      ¬ (s.RetH a b p.1 p.2 ∨ s.RetH b a p.2 p.1)) ⊆
      F Q1 (fun _ => univ) ∪ F Q2 (fun _ => univ) ∪ F Q3 (fun _ => univ) ∪
        F (I ×ˢ I) G4 ∪ F (I ×ˢ I) G5 := by
    intro p hp
    obtain ⟨⟨i, σ, z⟩, ⟨j, τ, z'⟩⟩ := p
    simp only [mem_filter, mem_product, heads, mem_range, mem_univ, and_true] at hp
    obtain ⟨⟨⟨hi, hσ⟩, hj, hτ⟩, hn⟩ := hp
    have hq : ((i, σ), (j, τ)) ∈ I ×ˢ I := by simp [hI, hi, hσ, hj, hτ]
    have inF : ∀ Q G, ((i, σ), (j, τ)) ∈ Q → (z, z') ∈ G ((i, σ), (j, τ)) →
        ((i, σ, z), (j, τ, z')) ∈ F Q G := fun Q G h1 h2 =>
      mem_biUnion.2 ⟨_, h1, mem_image.2 ⟨(z, z'), h2, rfl⟩⟩
    simp only [mem_union]
    by_cases h1 : i = j
    · exact Or.inl (Or.inl (Or.inl (Or.inl (inF _ _ (mem_filter.2 ⟨hq, h1⟩) (mem_univ _)))))
    by_cases h2 : s.S ≠ 1 ∧ σ = τ
    · exact Or.inl (Or.inl (Or.inl (Or.inr (inF _ _ (mem_filter.2 ⟨hq, h2⟩) (mem_univ _)))))
    by_cases h3 : s.Compat i j
    swap
    · exact Or.inl (Or.inl (Or.inr (inF _ _ (mem_filter.2 ⟨hq, h3⟩) (mem_univ _))))
    rcases lt_or_gt_of_ne h1 with hlt | hlt
    · refine Or.inl (Or.inr (inF _ _ hq ?_))
      by_contra hb
      exact hn (Or.inl ⟨hlt, fun hS e => h2 ⟨hS, e⟩, h3, hb⟩)
    · refine Or.inr (inF _ _ hq ?_)
      refine mem_image.2 ⟨(z', z), ?_, rfl⟩
      by_contra hb
      exact hn (Or.inr ⟨hlt, fun hS e => h2 ⟨hS, e.symm⟩, s.compat_symm h3, hb⟩)
  have hu : ((univ : Finset (Fin s.Z × Fin s.Z)).card : ℝ) ≤ (s.Z : ℝ) ^ 2 := by
    simp [sq]
  have c1 := Fcard Q1 _ _ (fun _ _ => hu)
  have c2 := Fcard Q2 _ _ (fun _ _ => hu)
  have c3 := Fcard Q3 _ _ (fun _ _ => hu)
  have c4 := Fcard (I ×ˢ I) G4 (s.ε * (s.Z : ℝ) ^ 2) (fun _ _ => s.hBad _ _ _ _)
  have c5 := Fcard (I ×ˢ I) G5 (s.ε * (s.Z : ℝ) ^ 2) (fun _ _ =>
    le_trans (by exact_mod_cast card_image_le) (s.hBad _ _ _ _))
  have nS : (0 : ℝ) < s.n := by have := s.hn; exact_mod_cast (show 0 < s.n by omega)
  have SS : (0 : ℝ) < s.S := by exact_mod_cast s.hS
  have q1 : (Q1.card : ℝ) ≤ s.n * s.S * s.S := by
    have : Q1.card ≤ (I ×ˢ range s.S).card := by
      refine card_le_card_of_injOn (fun q => (q.1, q.2.2)) (fun q hq => ?_) (fun q hq q' hq' e => ?_)
      · simp only [hQ1, hI, coe_filter, mem_product, Set.mem_ofPred_eq] at hq
        simp only [hI, coe_product, Set.mem_prod, mem_coe]
        exact ⟨hq.1.1, hq.1.2.2⟩
      · simp only [hQ1, coe_filter, Set.mem_ofPred_eq] at hq hq'
        obtain ⟨⟨x1, x2⟩, y1, y2⟩ := q
        obtain ⟨⟨x1', x2'⟩, y1', y2'⟩ := q'
        simp only [Prod.mk.injEq] at e hq hq' ⊢
        omega
    rw [card_product, hIc, card_range] at this
    exact_mod_cast this
  have q2 : (Q2.card : ℝ) ≤ (if s.S = 1 then 0 else (s.n : ℝ) * s.S * s.n) := by
    split_ifs with hS
    · have : Q2 = ∅ := by
        rw [hQ2, filter_eq_empty_iff]; intro q _ h; exact h.1 hS
      simp [this]
    · have : Q2.card ≤ (I ×ˢ range s.n).card := by
        refine card_le_card_of_injOn (fun q => (q.1, q.2.1)) (fun q hq => ?_)
          (fun q hq q' hq' e => ?_)
        · simp only [hQ2, hI, coe_filter, mem_product, Set.mem_ofPred_eq] at hq
          simp only [hI, coe_product, Set.mem_prod, mem_coe]
          exact ⟨hq.1.1, hq.1.2.1⟩
        · simp only [hQ2, coe_filter, Set.mem_ofPred_eq] at hq hq'
          obtain ⟨⟨x1, x2⟩, y1, y2⟩ := q
          obtain ⟨⟨x1', x2'⟩, y1', y2'⟩ := q'
          simp only [Prod.mk.injEq] at e hq hq' ⊢
          omega
      rw [card_product, hIc, card_range] at this
      exact_mod_cast this
  have q3 : (Q3.card : ℝ) ≤ s.η * s.n * s.n * s.S * s.S := by
    set J : ℕ → Finset ℕ := fun i => (range s.n).filter fun j => ¬ s.Compat i j with hJ
    have hJc : ∀ i < s.n, ((J i).card : ℝ) ≤ s.η * s.n := by
      intro i hi
      have e : Nat.card {j : ℕ // j < s.n ∧ ¬ s.Compat i j} = (J i).card := by
        rw [← Nat.card_eq_finsetCard]
        refine Nat.card_congr (Equiv.subtypeEquivRight fun j => ?_)
        simp [hJ]
      have := s.hincompat i hi
      unfold Compat at e
      rw [e] at this
      exact this
    have : Q3.card ≤ ∑ q ∈ I, ((J q.1) ×ˢ range s.S).card := by
      have hs : Q3 ⊆ I.biUnion fun q => ((J q.1) ×ˢ range s.S).image fun r => (q, r) := by
        intro q hq
        simp only [hQ3, mem_filter, mem_product] at hq
        obtain ⟨⟨h1, h2⟩, h3⟩ := hq
        rw [hI, mem_product] at h2
        refine mem_biUnion.2 ⟨q.1, h1, mem_image.2 ⟨q.2, ?_, rfl⟩⟩
        exact mem_product.2 ⟨mem_filter.2 ⟨h2.1, h3⟩, h2.2⟩
      exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun q _ => card_image_le))
    have h2 : (Q3.card : ℝ) ≤ ∑ q ∈ I, (((J q.1) ×ˢ range s.S).card : ℝ) := by exact_mod_cast this
    refine h2.trans ?_
    have h3 : ∀ q ∈ I, (((J q.1) ×ˢ range s.S).card : ℝ) ≤ s.η * s.n * s.S := by
      intro q hq
      rw [hI, mem_product, mem_range] at hq
      rw [card_product, card_range, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (hJc _ hq.1) (Nat.cast_nonneg _)
    refine (sum_le_sum h3).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, hIc]; push_cast; ring
  have qI : (((I ×ˢ I).card : ℕ) : ℝ) = (s.n : ℝ) * s.S * (s.n * s.S) := by
    rw [card_product, hIc]; push_cast; ring
  have total : (((s.heads ×ˢ s.heads).filter fun p =>
      ¬ (s.RetH a b p.1 p.2 ∨ s.RetH b a p.2 p.1)).card : ℝ) ≤
      (F Q1 fun _ => univ).card + (F Q2 fun _ => univ).card + (F Q3 fun _ => univ).card +
        (F (I ×ˢ I) G4).card + (F (I ×ˢ I) G5).card := by
    have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
    exact_mod_cast this
  have hZ2 : (0 : ℝ) ≤ (s.Z : ℝ) ^ 2 := by positivity
  have d1 := c1.trans (mul_le_mul_of_nonneg_right q1 hZ2)
  have d2 := c2.trans (mul_le_mul_of_nonneg_right q2 hZ2)
  have d3 := c3.trans (mul_le_mul_of_nonneg_right q3 hZ2)
  rw [qI] at c4 c5
  refine total.trans ((add_le_add (add_le_add (add_le_add (add_le_add d1 d2) d3) c4) c5).trans
    (le_of_eq ?_))
  rw [card_heads]
  unfold frac
  push_cast
  split_ifs <;> field_simp <;> ring

open scoped Classical in
/-- **The discarded pairs of marks of two levels.** -/
theorem card_nonRet_le (a b : Fin s.W) :
    (((s.marks a ×ˢ s.marks b).filter fun p => ¬ (s.Ret p.1 p.2 ∨ s.Ret p.2 p.1)).card : ℝ) ≤
      s.frac * (s.marks a).card * (s.marks b).card := by
  set H := (s.heads ×ˢ s.heads).filter fun p => ¬ (s.RetH a b p.1 p.2 ∨ s.RetH b a p.2 p.1)
    with hH
  have hsub : ((s.marks a ×ˢ s.marks b).filter fun p => ¬ (s.Ret p.1 p.2 ∨ s.Ret p.2 p.1)) ⊆
      (H ×ˢ (s.tails a ×ˢ s.tails b)).image fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by
    rintro ⟨⟨h1, t1⟩, h2, t2⟩ hp
    simp only [mem_filter, mem_product, marks] at hp
    obtain ⟨⟨⟨x1, y1⟩, x2, y2⟩, hn⟩ := hp
    refine mem_image.2 ⟨((h1, h2), (t1, t2)), mem_product.2 ⟨?_, mem_product.2 ⟨y1, y2⟩⟩, rfl⟩
    refine mem_filter.2 ⟨mem_product.2 ⟨x1, x2⟩, fun h => hn ?_⟩
    have m1 : (h1, t1) ∈ s.marks a := mem_product.2 ⟨x1, y1⟩
    have m2 : (h2, t2) ∈ s.marks b := mem_product.2 ⟨x2, y2⟩
    rcases h with h | h
    · exact Or.inl ⟨a, b, m1, m2, h⟩
    · exact Or.inr ⟨b, a, m2, m1, h⟩
  have h1 := (card_le_card hsub).trans card_image_le
  rw [card_product, card_product] at h1
  have h2 : (((s.marks a ×ˢ s.marks b).filter fun p =>
      ¬ (s.Ret p.1 p.2 ∨ s.Ret p.2 p.1)).card : ℝ) ≤
      (H.card : ℝ) * ((s.tails a).card * (s.tails b).card) := by exact_mod_cast h1
  refine h2.trans ((mul_le_mul_of_nonneg_right (s.card_heads_nonRet a b)
    (by positivity)).trans (le_of_eq ?_))
  simp only [marks, card_product s.heads]
  push_cast
  ring

lemma card_marks (a : ℕ) : ((s.marks a).card : ℝ) =
    (s.n : ℝ) * s.S * s.X0 * (∏ k ∈ range s.T, (s.b k : ℝ)) *
      (((4 ^ a + 1) / 2 : ℕ) : ℝ) * ((s.Z : ℝ) * s.R a) := by
  have e : (s.marks a).card = s.n * s.S * s.Z *
      (((4 ^ a + 1) / 2) * (s.X0 * (s.R a * ∏ k ∈ range s.T, s.b k))) := by
    rw [marks, card_product, card_heads, tails, card_product, card_product, card_product,
      card_stageWords, card_range, card_range, Fintype.card_piFinset]
    simp only [card_range, Fin.prod_univ_eq_prod_range (fun k => s.b k)]
  rw [e]
  push_cast
  ring

lemma ZR_bounds {a : ℕ} (ha : a < s.W) :
    stageDelta * s.P ≤ 6144 * 2 ^ a * ((s.Z : ℝ) * s.R a) ∧
      (s.Z : ℝ) * s.R a * 2 ^ a ≤ stageDelta * s.P := by
  have hMZ : (s.M : ℝ) ≤ 3072 * s.Z := by exact_mod_cast s.hMZ
  have hZM : (s.Z : ℝ) ≤ s.M := by exact_mod_cast s.hZM
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  have hR : (0 : ℝ) ≤ s.R a := Nat.cast_nonneg _
  constructor
  · refine (s.hR_lo a ha).trans ?_
    have := mul_le_mul_of_nonneg_left hMZ (mul_nonneg hR h2.le)
    nlinarith
  · refine le_trans ?_ (s.hR_hi a ha)
    have := mul_le_mul_of_nonneg_right hZM (mul_nonneg hR h2.le)
    nlinarith

/-- At least `δ 2^{h+a} / (12288 C_v)` marks of level `a`. -/
theorem card_marks_ge {a : ℕ} (ha : a < s.W) :
    stageDelta / (12288 * s.Cv) * 2 ^ (s.h + a) ≤ ((s.marks a).card : ℝ) := by
  rw [s.card_marks]
  set V := (s.n : ℝ) * s.S * s.X0 * (∏ k ∈ range s.T, (s.b k : ℝ)) with hV
  have hV0 : 0 ≤ V := by positivity
  have hw : (4 : ℝ) ^ a ≤ 2 * (((4 ^ a + 1) / 2 : ℕ) : ℝ) := by
    have : 4 ^ a ≤ 2 * ((4 ^ a + 1) / 2) := by omega
    exact_mod_cast this
  have hvol : (2 : ℝ) ^ s.h ≤ s.Cv * (V * s.P) := by
    refine s.hvol_ge.trans (le_of_eq ?_); rw [hV]; ring
  obtain ⟨hz, _⟩ := s.ZR_bounds ha
  set w : ℝ := (((4 ^ a + 1) / 2 : ℕ) : ℝ) with hwdef
  set zr := (s.Z : ℝ) * s.R a with hzr
  have h4 : (4 : ℝ) ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  have hδ := delta_bounds.1
  have key : stageDelta * 2 ^ (s.h + a) * 2 ^ a ≤ 12288 * s.Cv * (V * w * zr) * 2 ^ a := by
    have s1 : stageDelta * 2 ^ (s.h + a) * 2 ^ a = stageDelta * 2 ^ s.h * 4 ^ a := by
      rw [pow_add, h4]; ring
    rw [s1]
    calc stageDelta * 2 ^ s.h * 4 ^ a ≤ stageDelta * (s.Cv * (V * s.P)) * (2 * w) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hvol hδ) hw (by positivity)
          have := s.hCv.le
          positivity
      _ = (stageDelta * s.P) * (2 * s.Cv * V * w) := by ring
      _ ≤ (6144 * 2 ^ a * zr) * (2 * s.Cv * V * w) := by
          apply mul_le_mul_of_nonneg_right hz
          have := s.hCv.le
          positivity
      _ = 12288 * s.Cv * (V * w * zr) * 2 ^ a := by ring
  have := le_of_mul_le_mul_right key h2
  have hCv := s.hCv
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- At most `δ C_v 2^{h+a}` marks of level `a`. -/
theorem card_marks_le {a : ℕ} (ha : a < s.W) :
    ((s.marks a).card : ℝ) ≤ stageDelta * s.Cv * 2 ^ (s.h + a) := by
  rw [s.card_marks]
  set V := (s.n : ℝ) * s.S * s.X0 * (∏ k ∈ range s.T, (s.b k : ℝ)) with hV
  have hV0 : 0 ≤ V := by positivity
  have hw : (((4 ^ a + 1) / 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ a := by
    have : (4 ^ a + 1) / 2 ≤ 4 ^ a := by
      have : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact_mod_cast this
  have hvol : V * s.P ≤ s.Cv * 2 ^ s.h := by
    refine le_trans (le_of_eq ?_) s.hvol_le; rw [hV]; ring
  obtain ⟨_, hz⟩ := s.ZR_bounds ha
  set w : ℝ := (((4 ^ a + 1) / 2 : ℕ) : ℝ) with hwdef
  set zr := (s.Z : ℝ) * s.R a with hzr
  have h4 : (4 : ℝ) ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
  have h2 : (0 : ℝ) < 2 ^ a := by positivity
  have hδ := delta_bounds.1
  have key : V * w * zr * 2 ^ a ≤ stageDelta * s.Cv * 2 ^ (s.h + a) * 2 ^ a := by
    calc V * w * zr * 2 ^ a = (V * w) * (zr * 2 ^ a) := by ring
      _ ≤ (V * 4 ^ a) * (stageDelta * s.P) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hw hV0) hz (by positivity) (by positivity)
      _ = stageDelta * (V * s.P) * 4 ^ a := by ring
      _ ≤ stageDelta * (s.Cv * 2 ^ s.h) * 4 ^ a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol hδ) (by positivity)
      _ = stageDelta * s.Cv * 2 ^ (s.h + a) * 2 ^ a := by rw [pow_add, h4]; ring
  exact le_of_mul_le_mul_right key h2

end Stage

end CillerueloQuasiSidon
