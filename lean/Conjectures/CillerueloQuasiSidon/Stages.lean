import Conjectures.CillerueloQuasiSidon.Levels

/-!
# From stages to a level family

This is the second layer of the assembly. It formalizes the stage structure of the README:
the marks of stage `s` are `4 y + (s mod 2)`, where `y` runs over the *raw marks* of the
stage, and only pairs from one stage or from two consecutive stages are retained.

A `StageFamily` consists of

* the first levels `h s` of the stages, strictly increasing, with widths `h (s+1) - h s`
  tending to infinity;
* raw marks `Y l` for each level `l`, in `[κ 4^l, κ 4^{l+1})`, empty below `h 0`, with
  `c 2^l ≤ |Y l| ≤ C 2^l` from `h 0` on;
* for every stage `s` a relation `InStage s` on unordered pairs of raw marks of stage `s`,
  on which the sum is injective, and a relation `Cross s x y` between raw marks `x` of stage `s`
  and `y` of stage `s+1`, on which the sum is injective;
* the proportion bounds: for every `ε > 0` and all large `s`, at most `ε 4^l` pairs in
  `Y l × Y m` are not retained, for levels `m ≤ l` of stage `s` (in-stage), and for an old level
  `m` in the second half of stage `s` and a new level `l` of stage `s+1` (consecutive stages).

`StageFamily.toLevelFamily` builds the levels `B l = {4 y + (s mod 2) : y ∈ Y l}` for the stage
`s` of `l`, with the retained pairs given by `InStage` and `Cross`. The residue of a sum modulo
`4` tells whether the two stages are equal and, if so, the parity of the stage; the size of the
sum separates stages of the same parity. `goal_of_stages` concludes the goal.

This is the reduction "Injectivity on the retained pairs" and "All prefixes" of the README,
without its decoding steps: these are what the relations `InStage` and `Cross` must provide.
-/

open Filter Topology Finset
open scoped Classical

namespace CillerueloQuasiSidon

/-- A staged construction without its asymptotic hypotheses. -/
structure StageData where
  /-- the first level of stage `s` -/
  h : ℕ → ℕ
  /-- the raw marks of level `l` -/
  Y : ℕ → Finset ℕ
  /-- the scale of the raw marks -/
  κ : ℕ
  /-- lower density constant -/
  c : ℝ
  /-- upper density constant -/
  C : ℝ
  /-- retained pairs inside stage `s` -/
  InStage : ℕ → Sym2 ℕ → Prop
  /-- retained pairs of an old mark of stage `s` and a new mark of stage `s + 1` -/
  Cross : ℕ → ℕ → ℕ → Prop
  hκ : 0 < κ
  hc : 0 < c
  h_lt : ∀ s, h s < h (s + 1)
  hrange : ∀ l, ∀ x ∈ Y l, κ * 4 ^ l ≤ x ∧ x < κ * 4 ^ (l + 1)
  low : ∀ l, l < h 0 → Y l = ∅
  card_ge : ∀ l, h 0 ≤ l → c * 2 ^ l ≤ ((Y l).card : ℝ)
  card_le : ∀ l, ((Y l).card : ℝ) ≤ C * 2 ^ l
  inStage_mem : ∀ s p, InStage s p → ∀ x ∈ p, ∃ l, h s ≤ l ∧ l < h (s + 1) ∧ x ∈ Y l
  cross_mem : ∀ s x y, Cross s x y →
    (∃ l, h s ≤ l ∧ l < h (s + 1) ∧ x ∈ Y l) ∧ (∃ l, h (s + 1) ≤ l ∧ l < h (s + 2) ∧ y ∈ Y l)
  inj_in : ∀ s p q, InStage s p → InStage s q → valSum p = valSum q → p = q
  inj_cross : ∀ s x y x' y', Cross s x y → Cross s x' y' → x + y = x' + y' → x = x' ∧ y = y'

/-- **The interface of a staged construction.** See the module docstring. -/
structure StageFamily extends StageData where
  wide : ∀ J : ℕ, ∃ s₀, ∀ s, s₀ ≤ s → J + h s ≤ h (s + 1)
  bad_in : ∀ ε : ℝ, 0 < ε → ∃ s₀, ∀ s, s₀ ≤ s → ∀ l m, h s ≤ m → m ≤ l → l < h (s + 1) →
    ((((Y l) ×ˢ (Y m)).filter fun p : ℕ × ℕ => ¬ InStage s s(p.1, p.2)).card : ℝ) ≤ ε * 4 ^ l
  bad_cross : ∀ ε : ℝ, 0 < ε → ∃ s₀, ∀ s, s₀ ≤ s → ∀ m l, h s + h (s + 1) ≤ 2 * m →
    m < h (s + 1) → h (s + 1) ≤ l → l < h (s + 2) →
    ((((Y m) ×ˢ (Y l)).filter fun p : ℕ × ℕ => ¬ Cross s p.1 p.2).card : ℝ) ≤ ε * 4 ^ l

namespace StageData

variable (F : StageData)

lemma h_strictMono : StrictMono F.h := strictMono_nat_of_lt_succ F.h_lt

lemma h_ge (s : ℕ) : s + F.h 0 ≤ F.h s := by
  induction s with
  | zero => simp
  | succ s ih => have := F.h_lt s; omega

/-- The stage of a level. -/
def stage (l : ℕ) : ℕ := Nat.findGreatest (fun s => F.h s ≤ l) l

lemma stage_eq {s l : ℕ} (h1 : F.h s ≤ l) (h2 : l < F.h (s + 1)) : F.stage l = s := by
  unfold stage
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => h1, fun n hn _ => ?_⟩
  · have := F.h_ge s; omega
  · have : F.h (s + 1) ≤ F.h n := F.h_strictMono.monotone hn
    omega

lemma stage_spec {l : ℕ} (hl : F.h 0 ≤ l) :
    F.h (F.stage l) ≤ l ∧ l < F.h (F.stage l + 1) := by
  have hP : F.h (F.stage l) ≤ l := by
    unfold stage
    exact Nat.findGreatest_spec (P := fun s => F.h s ≤ l) (Nat.zero_le l) hl
  refine ⟨hP, ?_⟩
  by_contra hcon
  push Not at hcon
  have hle : F.stage l + 1 ≤ l := by have := F.h_ge (F.stage l + 1); omega
  have := Nat.le_findGreatest (P := fun s => F.h s ≤ l) hle hcon
  unfold stage at this
  omega

/-- The tag of stage `s`: the mark of a raw mark `x`. -/
def tag (s x : ℕ) : ℕ := 4 * x + s % 2

lemma tag_inj (s : ℕ) : Function.Injective (tag s) := by
  intro x y hxy; unfold tag at hxy; omega

/-- The levels. -/
def B (l : ℕ) : Finset ℕ := (F.Y l).image (tag (F.stage l))

/-- The retained pairs of marks. -/
def Good (p : Sym2 ℕ) : Prop :=
  ∃ s x y, (F.InStage s s(x, y) ∧ p = s(tag s x, tag s y)) ∨
    (F.Cross s x y ∧ p = s(tag s x, tag (s + 1) y))

/-- Raw marks of stage `s` lie in `[κ 4^{h s}, κ 4^{h (s+1)})`. -/
lemma bounds_of_mem {s l x : ℕ} (h1 : F.h s ≤ l) (h2 : l < F.h (s + 1)) (hx : x ∈ F.Y l) :
    F.κ * 4 ^ F.h s ≤ x ∧ x < F.κ * 4 ^ F.h (s + 1) := by
  obtain ⟨a1, a2⟩ := F.hrange l x hx
  constructor
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h1)) a1
  · exact lt_of_lt_of_le a2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h2))

lemma inStage_bounds {s x y : ℕ} (hp : F.InStage s s(x, y)) :
    (F.κ * 4 ^ F.h s ≤ x ∧ x < F.κ * 4 ^ F.h (s + 1)) ∧
      (F.κ * 4 ^ F.h s ≤ y ∧ y < F.κ * 4 ^ F.h (s + 1)) := by
  obtain ⟨l, h1, h2, hx⟩ := F.inStage_mem s _ hp x (Sym2.mem_mk_left x y)
  obtain ⟨m, h3, h4, hy⟩ := F.inStage_mem s _ hp y (Sym2.mem_mk_right x y)
  exact ⟨F.bounds_of_mem h1 h2 hx, F.bounds_of_mem h3 h4 hy⟩

lemma cross_bounds {s x y : ℕ} (hp : F.Cross s x y) :
    (F.κ * 4 ^ F.h s ≤ x ∧ x < F.κ * 4 ^ F.h (s + 1)) ∧
      (F.κ * 4 ^ F.h (s + 1) ≤ y ∧ y < F.κ * 4 ^ F.h (s + 2)) := by
  obtain ⟨⟨l, h1, h2, hx⟩, ⟨m, h3, h4, hy⟩⟩ := F.cross_mem s x y hp
  exact ⟨F.bounds_of_mem h1 h2 hx, F.bounds_of_mem h3 h4 hy⟩

/-- `4^{h s} ≤ 4^{h s'}` for `s ≤ s'`, and a factor `4` more when `s < s'`. -/
lemma pow_h_le {s s' : ℕ} (hs : s ≤ s') : F.κ * 4 ^ F.h s ≤ F.κ * 4 ^ F.h s' :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (F.h_strictMono.monotone hs))

lemma pow_h_lt {s s' : ℕ} (hs : s < s') : 4 * (F.κ * 4 ^ F.h s) ≤ F.κ * 4 ^ F.h s' := by
  have : F.h s + 1 ≤ F.h s' := F.h_strictMono hs
  have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) this
  rw [pow_succ] at this
  nlinarith

lemma same_stage_of_sum {s s' x y x' y' : ℕ} (hp : F.InStage s s(x, y))
    (hq : F.InStage s' s(x', y')) (hpar : s % 2 = s' % 2) (hsum : x + y = x' + y') : s = s' := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := F.inStage_bounds hp
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := F.inStage_bounds hq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := F.pow_h_lt (show s + 1 < s' by omega)
    omega
  · have := F.pow_h_lt (show s' + 1 < s by omega)
    omega

lemma same_cross_of_sum {s s' x y x' y' : ℕ} (hp : F.Cross s x y) (hq : F.Cross s' x' y')
    (hsum : x + y = x' + y') : s = s' := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := F.cross_bounds hp
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := F.cross_bounds hq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := F.pow_h_le (show s + 1 ≤ s' by omega)
    have := F.pow_h_le (show s + 2 ≤ s' + 1 by omega)
    omega
  · have := F.pow_h_le (show s' + 1 ≤ s by omega)
    have := F.pow_h_le (show s' + 2 ≤ s + 1 by omega)
    omega

lemma good_inj (p q : Sym2 ℕ) (hp : F.Good p) (hq : F.Good q) (hpq : valSum p = valSum q) :
    p = q := by
  obtain ⟨s, x, y, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ := hp <;>
    obtain ⟨s', x', y', ⟨hs', rfl⟩ | ⟨hs', rfl⟩⟩ := hq <;>
    simp only [valSum_mk, tag] at hpq
  · have hpar : s % 2 = s' % 2 := by omega
    have hsum : x + y = x' + y' := by omega
    obtain rfl := F.same_stage_of_sum hs hs' hpar hsum
    have := F.inj_in s _ _ hs hs' (by simpa using hsum)
    exact congrArg (Sym2.map (tag s)) this
  · omega
  · omega
  · have hsum : x + y = x' + y' := by omega
    obtain rfl := F.same_cross_of_sum hs hs' hsum
    obtain ⟨rfl, rfl⟩ := F.inj_cross s x y x' y' hs hs' hsum
    rfl

lemma card_B (l : ℕ) : (F.B l).card = (F.Y l).card :=
  card_image_of_injective _ (tag_inj _)

lemma bad_levels (J : ℕ) (ε : ℝ)
    (hin : ∃ s₀, ∀ s, s₀ ≤ s → ∀ l m, F.h s ≤ m → m ≤ l → l < F.h (s + 1) →
      ((((F.Y l) ×ˢ (F.Y m)).filter fun p : ℕ × ℕ => ¬ F.InStage s s(p.1, p.2)).card : ℝ) ≤
        ε * 4 ^ l)
    (hcr : ∃ s₀, ∀ s, s₀ ≤ s → ∀ m l, F.h s + F.h (s + 1) ≤ 2 * m →
      m < F.h (s + 1) → F.h (s + 1) ≤ l → l < F.h (s + 2) →
      ((((F.Y m) ×ˢ (F.Y l)).filter fun p : ℕ × ℕ => ¬ F.Cross s p.1 p.2).card : ℝ) ≤ ε * 4 ^ l)
    (hwide : ∃ s₀, ∀ s, s₀ ≤ s → 2 * J + 2 + F.h s ≤ F.h (s + 1)) : ∃ L, ∀ l, L ≤ l → ∀ m, l ≤ m + J → m ≤ l →
    ((((F.B l) ×ˢ (F.B m)).filter fun p : ℕ × ℕ => ¬ F.Good s(p.1, p.2)).card : ℝ) ≤
      ε * 4 ^ l := by
  obtain ⟨s₁, hs₁⟩ := hin
  obtain ⟨s₂, hs₂⟩ := hcr
  obtain ⟨s₃, hs₃⟩ := hwide
  set S := max s₁ (max s₂ s₃)
  refine ⟨F.h (S + 1) + J, fun l hl m hm hml => ?_⟩
  have hl0 : F.h 0 ≤ l := by have := F.h_strictMono.monotone (Nat.zero_le (S + 1)); omega
  obtain ⟨hsl, hls⟩ := F.stage_spec hl0
  set s := F.stage l with hs
  have hsS : S + 1 ≤ s := by
    by_contra hcon
    push Not at hcon
    have := F.h_strictMono.monotone (show s + 1 ≤ S + 1 by omega)
    omega
  rcases le_or_gt (F.h s) m with hm' | hm'
  · -- both levels in stage `s`
    have hstm : F.stage m = s := F.stage_eq hm' (by omega)
    have hsub : ((F.B l) ×ˢ (F.B m)).filter (fun p : ℕ × ℕ => ¬ F.Good s(p.1, p.2)) ⊆
        (((F.Y l) ×ˢ (F.Y m)).filter fun p : ℕ × ℕ => ¬ F.InStage s s(p.1, p.2)).image
          fun p => (tag s p.1, tag s p.2) := by
      intro p hp
      simp only [mem_filter, mem_product, B, mem_image] at hp
      obtain ⟨⟨⟨x, hx, hpx⟩, ⟨y, hy, hpy⟩⟩, hg⟩ := hp
      rw [hstm] at hpy
      refine mem_image.2 ⟨(x, y), ?_, ?_⟩
      · simp only [mem_filter, mem_product]
        refine ⟨⟨hx, hy⟩, fun hin => hg ⟨s, x, y, Or.inl ⟨hin, ?_⟩⟩⟩
        rw [← hpx, ← hpy]
      · rw [hpx, hpy]
    calc ((((F.B l) ×ˢ (F.B m)).filter fun p : ℕ × ℕ => ¬ F.Good s(p.1, p.2)).card : ℝ)
        ≤ ((((F.Y l) ×ˢ (F.Y m)).filter fun p : ℕ × ℕ => ¬ F.InStage s s(p.1, p.2)).card : ℝ) :=
          by exact_mod_cast (card_le_card hsub).trans card_image_le
      _ ≤ ε * 4 ^ l := hs₁ s (by omega) l m hm' hml hls
  · -- `m` in the second half of stage `s - 1`
    obtain ⟨t, ht⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [ht] at hsl hls hsS hm'
    have hw := hs₃ t (by omega)
    have htm : F.h t ≤ m := by omega
    have hstm : F.stage m = t := F.stage_eq htm hm'
    have hsub : ((F.B l) ×ˢ (F.B m)).filter (fun p : ℕ × ℕ => ¬ F.Good s(p.1, p.2)) ⊆
        (((F.Y m) ×ˢ (F.Y l)).filter fun p : ℕ × ℕ => ¬ F.Cross t p.1 p.2).image
          fun p => (tag (t + 1) p.2, tag t p.1) := by
      intro p hp
      simp only [mem_filter, mem_product, B, mem_image] at hp
      obtain ⟨⟨⟨x, hx, hpx⟩, ⟨y, hy, hpy⟩⟩, hg⟩ := hp
      rw [hstm] at hpy
      rw [← hs, ht] at hpx
      refine mem_image.2 ⟨(y, x), ?_, ?_⟩
      · simp only [mem_filter, mem_product]
        refine ⟨⟨hy, hx⟩, fun hc => hg ⟨t, y, x, Or.inr ⟨hc, ?_⟩⟩⟩
        rw [← hpx, ← hpy, Sym2.eq_swap]
      · rw [hpx, hpy]
    calc ((((F.B l) ×ˢ (F.B m)).filter fun p : ℕ × ℕ => ¬ F.Good s(p.1, p.2)).card : ℝ)
        ≤ ((((F.Y m) ×ˢ (F.Y l)).filter fun p : ℕ × ℕ => ¬ F.Cross t p.1 p.2).card : ℝ) :=
          by exact_mod_cast (card_le_card hsub).trans card_image_le
      _ ≤ ε * 4 ^ l := hs₂ t (by omega) m l (by omega) hm' hsl hls

end StageData

/-- The levels of a staged construction with their densities. -/
def StageData.toLevelData (F : StageData) : LevelData where
  B := F.B
  κ := 4 * F.κ
  l₀ := F.h 0
  c := F.c
  C := F.C
  hκ := by have := F.hκ; omega
  hc := F.hc
  hrange := by
    intro l x hx
    simp only [B, mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := F.hrange l y hy
    have : F.stage l % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have e1 : 4 * F.κ * 4 ^ l = 4 * (F.κ * 4 ^ l) := by ring
    have e2 : 4 * F.κ * 4 ^ (l + 1) = 4 * (F.κ * 4 ^ (l + 1)) := by ring
    unfold tag
    constructor <;> omega
  low := by intro l hl; simp [B, F.low l hl]
  card_ge := by intro l hl; rw [F.card_B]; exact F.card_ge l hl
  card_le := by intro l; rw [F.card_B]; exact F.card_le l

/-- The level family of a staged construction. -/
def StageFamily.toLevelFamily (F : StageFamily) : LevelFamily where
  toLevelData := F.toStageData.toLevelData
  Good := F.toStageData.Good
  inj := F.toStageData.good_inj
  bad J ε hε := F.toStageData.bad_levels J ε (F.bad_in ε hε) (F.bad_cross ε hε) (F.wide _)

/-- **The goal from a staged construction.** -/
theorem goal_of_stages (F : StageFamily) : Goal := goal_of_levels F.toLevelFamily

end CillerueloQuasiSidon
