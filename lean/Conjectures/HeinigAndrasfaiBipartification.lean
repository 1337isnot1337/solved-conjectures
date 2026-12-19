import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Heinig's Andrásfai bipartification conjecture (Conjecture 6 of arXiv:0907.3928v3)

This file formalizes the repository's proof in
`results/heinig-andrasfai-bipartification/PROOF.md`.

* `andrasfai k` is the Cayley graph on `ZMod (3k-1)` with connection set the residues `≡ 1 (mod 3)`.
* `heinig_three_cut_alternative` (unconditional): for an Andrásfai-homomorphic graph on an even
  number `n` of vertices, either some cut leaves at most `n²/25` edges monochromatic, or the graph
  lies in a triangle-free graph on the same vertices with more than `4n²/25` edges.  This is the
  three rotated cuts plus the six-mass inequality.
* `heinig_conjecture6_of_BCL` and `heinig_conjecture6_weighted_of_BCL`: the full unweighted and
  real-weighted statements, **conditional on** the published theorem of Balogh, Clemen and
  Lidický (arXiv:2103.14179, Theorem 1.2(b)), which is faithfully restated as the hypothesis
  `BCLDenseTail` and is not formalized.  The blow-up transfer, the rational blow-ups and the
  density/continuity passage to real weights are all proved here.
-/

namespace HeinigAndrasfaiBipartification
open Finset


/-- Core of the median case, in sum/difference coordinates. -/
theorem sixMass_sd (s0 s1 s2 d0 d1 : ℝ) (hsum : s0 + s1 + s2 = 2)
    (h0 : 0 ≤ s0) (h1 : 0 ≤ s1)
    (hQ : s0^2 + s1^2 + s2^2 + (d0^2 + d1^2 + (d0+d1)^2) ≤ 52/25)
    (hd : 8/25 ≤ s0 * s1 + d0 * d1)
    (hmed : (2*d0 + d1) * (d0 + 2*d1) ≤ 0) :
    16/25 ≤ s0^2 + s1^2 + s2^2 - (d0^2 + d1^2 + (d0+d1)^2) := by
  have hs2e : s2 = 2 - s0 - s1 := by linarith
  subst hs2e
  by_cases hS : 34/25 ≤ s0^2 + s1^2 + (2 - s0 - s1)^2
  · linarith
  · have hS' : s0^2 + s1^2 + (2 - s0 - s1)^2 < 34/25 := lt_of_not_ge hS
    have hE2 : 3 * ((2 - s0 - s1) - 2/3)^2 ≤ 2 * (s0^2 + s1^2 + (2 - s0 - s1)^2 - 4/3) := by
      nlinarith [sq_nonneg (s0 - s1)]
    have he2 : ((2 - s0 - s1) - 2/3)^2 < 4/225 := by linarith
    have hs2 : s0 + s1 < 22/15 := by
      by_contra h
      have h' : 2/15 ≤ s0 + s1 - 4/3 := by linarith
      have : (2/15)^2 ≤ (s0 + s1 - 4/3)^2 := by
        exact pow_le_pow_left₀ (by norm_num) h' 2
      nlinarith
    have hs01 : s0 * s1 ≤ 121/225 := by
      have hp : 0 ≤ s0 + s1 := by linarith
      have : (s0 + s1)^2 ≤ (22/15)^2 := pow_le_pow_left₀ hp hs2.le 2
      nlinarith [sq_nonneg (s0 - s1)]
    have hdd : -(49/225) ≤ d0 * d1 := by linarith
    have hD : d0^2 + d1^2 + (d0+d1)^2 ≤ 49/75 := by nlinarith
    have hS2 : 4/3 ≤ s0^2 + s1^2 + (2 - s0 - s1)^2 := by
      nlinarith [sq_nonneg (s0 - s1), sq_nonneg (s0 + s1 - 4/3)]
    linarith

/-- Median case of the six-mass inequality: `d₂` lies between `d₀` and `d₁`. -/
theorem sixMass_median (x0 x1 x2 y0 y1 y2 : ℝ)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1)
    (hx : x0 + x1 + x2 = 1) (hy : y0 + y1 + y2 = 1)
    (h01 : 4/25 ≤ x0*x1 + y0*y1) (h02 : 4/25 ≤ x0*x2 + y0*y2)
    (h12 : 4/25 ≤ x1*x2 + y1*y2)
    (hmed : ((x0 - y0) - (x2 - y2)) * ((x1 - y1) - (x2 - y2)) ≤ 0) :
    4/25 ≤ x0*y0 + x1*y1 + x2*y2 := by
  have hx2' : x2 = 1 - x0 - x1 := by linarith
  have hy2' : y2 = 1 - y0 - y1 := by linarith
  subst hx2' hy2'
  have iQ : (x0 + y0)^2 + (x1 + y1)^2 + ((1 - x0 - x1) + (1 - y0 - y1))^2
      + ((x0 - y0)^2 + (x1 - y1)^2 + ((x0 - y0) + (x1 - y1))^2)
      = 4 - 4 * ((x0*x1 + y0*y1) + (x0*(1-x0-x1) + y0*(1-y0-y1))
          + (x1*(1-x0-x1) + y1*(1-y0-y1))) := by ring
  have iD : (x0 + y0) * (x1 + y1) + (x0 - y0) * (x1 - y1) = 2 * (x0*x1 + y0*y1) := by ring
  have iM : (2*(x0 - y0) + (x1 - y1)) * ((x0 - y0) + 2*(x1 - y1))
      = ((x0 - y0) - ((1 - x0 - x1) - (1 - y0 - y1))) *
        ((x1 - y1) - ((1 - x0 - x1) - (1 - y0 - y1))) := by ring
  have iR : (x0 + y0)^2 + (x1 + y1)^2 + ((1 - x0 - x1) + (1 - y0 - y1))^2
      - ((x0 - y0)^2 + (x1 - y1)^2 + ((x0 - y0) + (x1 - y1))^2)
      = 4 * (x0*y0 + x1*y1 + (1-x0-x1)*(1-y0-y1)) := by ring
  have key := sixMass_sd (x0 + y0) (x1 + y1) ((1 - x0 - x1) + (1 - y0 - y1)) (x0 - y0) (x1 - y1)
    (by ring) (by linarith) (by linarith) (by rw [iQ]; linarith) (by rw [iD]; linarith)
    (by rw [iM]; exact hmed)
  rw [iR] at key
  linarith

theorem pair_iff (a b c d h : ℝ) (hh : 0 < h) :
    4/25 ≤ a / h * (b / h) + c / h * (d / h) ↔ 4 * h ^ 2 ≤ 25 * (a * b + c * d) := by
  rw [show a / h * (b / h) + c / h * (d / h) = (a * b + c * d) / h ^ 2 by field_simp,
    le_div_iff₀ (by positivity)]
  constructor <;> intro <;> linarith

theorem med_aux (a b c : ℝ) (h : (a ≤ c ∧ c ≤ b) ∨ (b ≤ c ∧ c ≤ a)) :
    (a - c) * (b - c) ≤ 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- The six-mass inequality. -/
theorem sixMass (x0 x1 x2 y0 y1 y2 : ℝ)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hx : x0 + x1 + x2 = 1) (hy : y0 + y1 + y2 = 1)
    (h01 : 4/25 ≤ x0*x1 + y0*y1) (h02 : 4/25 ≤ x0*x2 + y0*y2)
    (h12 : 4/25 ≤ x1*x2 + y1*y2) :
    4/25 ≤ x0*y0 + x1*y1 + x2*y2 := by
  rcases le_total (x0 - y0) (x1 - y1) with h01' | h01' <;>
  rcases le_total (x1 - y1) (x2 - y2) with h12' | h12' <;>
  rcases le_total (x0 - y0) (x2 - y2) with h02' | h02'
  all_goals first
    | exact sixMass_median x0 x1 x2 y0 y1 y2 hx0 hx1 hy0 hy1 hx hy h01 h02 h12
          (med_aux _ _ _ (by first | exact Or.inl ⟨by assumption, by assumption⟩
                                   | exact Or.inr ⟨by assumption, by assumption⟩))
    | (have := sixMass_median x0 x2 x1 y0 y2 y1 hx0 hx2 hy0 hy2 (by linarith) (by linarith)
          h02 h01 (by linarith)
          (med_aux _ _ _ (by first | exact Or.inl ⟨by assumption, by assumption⟩
                                   | exact Or.inr ⟨by assumption, by assumption⟩)); linarith)
    | (have := sixMass_median x1 x2 x0 y1 y2 y0 hx1 hx2 hy1 hy2 (by linarith) (by linarith)
          h12 (by linarith) (by linarith)
          (med_aux _ _ _ (by first | exact Or.inl ⟨by assumption, by assumption⟩
                                   | exact Or.inr ⟨by assumption, by assumption⟩)); linarith)




/-- The `k`-th Andrásfai graph: the Cayley graph on `ℤ/(3k-1)` whose connection set is the
residues `r ∈ {0,…,3k-2}` with `r ≡ 1 (mod 3)`. -/
def andrasfai (k : ℕ) : SimpleGraph (ZMod (3 * k - 1)) :=
  SimpleGraph.fromRel fun i j => (j - i).val % 3 = 1

/-- Sector of a circle position `P ∈ [0,m)`: `⌊3P/m⌋`. -/
def sec (m P : ℕ) : Fin 3 := if 3 * P < m then 0 else if 3 * P < 2 * m then 1 else 2

/-- Position of `P` inside its sector, scaled: `3P - sec·m`. -/
def key (m P : ℕ) : ℕ := 3 * P - (sec m P).val * m

/-- Adjacency in the sector model. -/
def secAdj (a : Fin 3) (p : ℕ) (b : Fin 3) (q : ℕ) : Prop :=
  (b = a + 1 ∧ p < q) ∨ (a = b + 1 ∧ q < p)

theorem secAdj_symm {a b : Fin 3} {p q : ℕ} : secAdj a p b q → secAdj b q a p := by
  unfold secAdj; tauto

theorem secAdj_of_disp (k P Q d : ℕ) (hk : 1 ≤ k) (hP : P < 3 * k - 1) (hQ : Q < 3 * k - 1)
    (hd1 : k ≤ d) (hd2 : d ≤ 2 * k - 1) (hQd : Q = P + d ∨ Q + (3 * k - 1) = P + d) :
    secAdj (sec (3*k-1) P) (key (3*k-1) P) (sec (3*k-1) Q) (key (3*k-1) Q) := by
  unfold secAdj key sec
  split_ifs <;> simp <;> omega

theorem key_ne (k P Q : ℕ) (hk : 1 ≤ k) (h : sec (3*k-1) P ≠ sec (3*k-1) Q) :
    key (3*k-1) P ≠ key (3*k-1) Q := by
  unfold key
  unfold sec at *
  split_ifs at * <;> simp_all <;> omega

theorem kr_mod (k j : ℕ) (hk : 1 ≤ k) (hj : 3 * j + 1 < 3 * k - 1) :
    (k * (3 * j + 1)) % (3 * k - 1) = k + j := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hm : 3 * (k' + 1) - 1 = 3 * k' + 2 := by omega
  rw [hm] at hj ⊢
  have : (k' + 1) * (3 * j + 1) = j * (3 * k' + 2) + (k' + 1 + j) := by ring
  rw [this, Nat.mul_add_mod_of_lt (by omega)]

theorem disp_of_adj (k : ℕ) (hk : 1 ≤ k) (a b : ZMod (3 * k - 1)) (h : (b - a).val % 3 = 1) :
    k ≤ ((k : ZMod (3*k-1)) * b - k * a).val ∧ ((k : ZMod (3*k-1)) * b - k * a).val ≤ 2 * k - 1 := by
  have : NeZero (3 * k - 1) := ⟨by omega⟩
  have hlt := ZMod.val_lt (b - a)
  rw [← mul_sub, ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (show k < 3 * k - 1 by omega)]
  obtain ⟨j, hj⟩ : ∃ j, (b - a).val = 3 * j + 1 := ⟨(b - a).val / 3, by omega⟩
  rw [hj, kr_mod k j hk (by omega)]
  omega

theorem pos_of_disp (n : ℕ) [NeZero n] (x y : ZMod n) :
    y.val = x.val + (y - x).val ∨ y.val + n = x.val + (y - x).val := by
  have h := ZMod.val_add x (y - x)
  simp only [add_sub_cancel] at h
  have h1 := ZMod.val_lt x
  have h2 := ZMod.val_lt (y - x)
  rcases lt_or_ge (x.val + (y - x).val) n with h3 | h3
  · left; rw [h, Nat.mod_eq_of_lt h3]
  · right
    rw [h, Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The circle position of an Andrásfai vertex after multiplying labels by `k`. -/
def pos (k : ℕ) (a : ZMod (3 * k - 1)) : ℕ := ((k : ZMod (3*k-1)) * a).val

theorem secAdj_of_andrasfai (k : ℕ) (hk : 1 ≤ k) {a b : ZMod (3 * k - 1)}
    (h : (andrasfai k).Adj a b) :
    secAdj (sec (3*k-1) (pos k a)) (key (3*k-1) (pos k a))
      (sec (3*k-1) (pos k b)) (key (3*k-1) (pos k b)) := by
  have : NeZero (3 * k - 1) := ⟨by omega⟩
  obtain ⟨-, h⟩ := h
  have hP := ZMod.val_lt ((k : ZMod (3*k-1)) * a)
  have hQ := ZMod.val_lt ((k : ZMod (3*k-1)) * b)
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := disp_of_adj k hk a b h
    exact secAdj_of_disp k _ _ _ hk hP hQ h1 h2 (pos_of_disp _ _ _)
  · obtain ⟨h1, h2⟩ := disp_of_adj k hk b a h
    exact secAdj_symm (secAdj_of_disp k _ _ _ hk hQ hP h1 h2 (pos_of_disp _ _ _))




/-! Boolean skeletons of the per-pair counting. -/
def adjB (su sv : Fin 3) (lt gt : Bool) : ℕ :=
  if (sv = su + 1 ∧ lt = true) ∨ (su = sv + 1 ∧ gt = true) then 1 else 0
def xB (i : Fin 3) (a : Bool) (s : Fin 3) : ℕ := if a = true ∧ s = i then 1 else 0
def yB (i : Fin 3) (a : Bool) (s : Fin 3) : ℕ := if a = false ∧ s = i + 1 then 1 else 0
def cB (h : Fin 3) (a : Bool) (s : Fin 3) : Bool := if a = true then decide (s = h) else decide (s ≠ h + 1)
def monoB (h su sv : Fin 3) (lt gt uA vA : Bool) : ℕ :=
  if ((sv = su + 1 ∧ lt = true) ∨ (su = sv + 1 ∧ gt = true)) ∧ cB h uA su = cB h vA sv then 1 else 0

def Cons (uA vA lt gt : Bool) (su sv : Fin 3) : Prop :=
  ¬ (lt = true ∧ gt = true) ∧ (su ≠ sv → lt = true ∨ gt = true) ∧
  (uA = true ∧ vA = false → gt = false) ∧ (vA = true ∧ uA = false → lt = false)

instance (uA vA lt gt : Bool) (su sv : Fin 3) : Decidable (Cons uA vA lt gt su sv) := by
  unfold Cons; infer_instance

theorem P1gen : ∀ (uA vA lt gt : Bool) (su sv : Fin 3), Cons uA vA lt gt su sv →
    monoB 0 su sv lt gt uA vA + monoB 1 su sv lt gt uA vA + monoB 2 su sv lt gt uA vA +
      ((xB 0 uA su * yB 0 vA sv + yB 0 uA su * xB 0 vA sv) +
       (xB 1 uA su * yB 1 vA sv + yB 1 uA su * xB 1 vA sv) +
       (xB 2 uA su * yB 2 vA sv + yB 2 uA su * xB 2 vA sv)) ≤ adjB su sv lt gt := by
  decide

theorem P2gen : ∀ (h : Fin 3) (uA vA lt gt : Bool) (su sv : Fin 3), Cons uA vA lt gt su sv →
    monoB h su sv lt gt uA vA ≤
      xB (h+1) uA su * xB (h+2) vA sv + xB (h+2) uA su * xB (h+1) vA sv +
      (yB (h+1) uA su * yB (h+2) vA sv + yB (h+2) uA su * yB (h+1) vA sv) := by
  decide


theorem xB_sum : ∀ (a : Bool) (s : Fin 3), xB 0 a s + xB 1 a s + xB 2 a s =
    if a = true then 1 else 0 := by decide

theorem yB_sum : ∀ (a : Bool) (s : Fin 3), yB 0 a s + yB 1 a s + yB 2 a s =
    if a = false then 1 else 0 := by decide

theorem Fin3_ne_succ (a : Fin 3) : a ≠ a + 1 := by fin_cases a <;> decide

theorem sixMassNat (X0 X1 X2 Y0 Y1 Y2 h : ℕ) (hx : X0 + X1 + X2 = h) (hy : Y0 + Y1 + Y2 = h)
    (h01 : 4 * h ^ 2 ≤ 25 * (X0 * X1 + Y0 * Y1)) (h02 : 4 * h ^ 2 ≤ 25 * (X0 * X2 + Y0 * Y2))
    (h12 : 4 * h ^ 2 ≤ 25 * (X1 * X2 + Y1 * Y2)) :
    4 * h ^ 2 ≤ 25 * (X0 * Y0 + X1 * Y1 + X2 * Y2) := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp
  have hh : (0 : ℝ) < h := by exact_mod_cast hpos
  have hxR : (X0 : ℝ) + X1 + X2 = h := by exact_mod_cast hx
  have hyR : (Y0 : ℝ) + Y1 + Y2 = h := by exact_mod_cast hy
  have cast2 : ∀ a b c d : ℕ, 4 * h ^ 2 ≤ 25 * (a * b + c * d) →
      (4/25 : ℝ) ≤ (a : ℝ) / h * (b / h) + (c : ℝ) / h * (d / h) := by
    intro a b c d hab
    rw [pair_iff _ _ _ _ _ hh]
    exact_mod_cast hab
  have key := sixMass ((X0 : ℝ) / h) (X1 / h) (X2 / h) (Y0 / h) (Y1 / h) (Y2 / h)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity)
    (by rw [← add_div, ← add_div, hxR, div_self hh.ne'])
    (by rw [← add_div, ← add_div, hyR, div_self hh.ne'])
    (cast2 _ _ _ _ h01) (cast2 _ _ _ _ h02) (cast2 _ _ _ _ h12)
  have e : (X0 : ℝ) / h * (Y0 / h) + X1 / h * (Y1 / h) + X2 / h * (Y2 / h)
      = ((X0 : ℝ) * Y0 + X1 * Y1 + X2 * Y2) / h ^ 2 := by field_simp
  rw [e, le_div_iff₀ (by positivity)] at key
  have : (4 * h ^ 2 : ℝ) ≤ 25 * ((X0 : ℝ) * Y0 + X1 * Y1 + X2 * Y2) := by linarith
  exact_mod_cast this

/-- The sector graph determined by sector labels `σ` and in-sector keys `τ`. -/
def secGraph {V : Type*} (σ : V → Fin 3) (τ : V → ℕ) : SimpleGraph V where
  Adj u v := secAdj (σ u) (τ u) (σ v) (τ v)
  symm := ⟨fun u v h => by unfold secAdj at *; tauto⟩
  loopless := ⟨fun u h => by
    unfold secAdj at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact Fin3_ne_succ _ h⟩

section Counting
variable {V : Type*} [Fintype V]

open Classical in
/-- Ordered count of monochromatic adjacent pairs (twice the number of monochromatic edges). -/
noncomputable def ocount (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0

open Classical in
/-- Ordered count of adjacent pairs (twice the number of edges). -/
noncomputable def ecount (G : SimpleGraph V) : ℕ :=
  ∑ u, ∑ v, if G.Adj u v then 1 else 0

theorem exists_lowerSet (f : V → ℕ) : ∀ h ≤ Fintype.card V,
    ∃ A : Finset V, A.card = h ∧ ∀ a ∈ A, ∀ b ∉ A, f a ≤ f b := by
  classical
  intro h
  induction h with
  | zero => intro _; exact ⟨∅, by simp, by simp⟩
  | succ h ih =>
    intro hh
    obtain ⟨A, hA, hAf⟩ := ih (by omega)
    have hne : (univ \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have : (univ \ A).card = 0 := by rw [he]; rfl
      rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ] at this
      omega
    obtain ⟨b, hb, hbmin⟩ := exists_min_image (univ \ A) f hne
    have hbA : b ∉ A := by simpa using hb
    refine ⟨insert b A, by rw [card_insert_of_notMem hbA, hA], ?_⟩
    intro a ha c hc
    have hcA : c ∉ A := fun h => hc (mem_insert_of_mem h)
    rcases mem_insert.1 ha with rfl | ha
    · exact hbmin c (by simpa using hcA)
    · exact hAf a ha c hcA

end Counting

/-- The core alternative for sector graphs of even order: one of three explicit cuts misses at
most `n²/25` edges, or the graph has more than `4n²/25` edges. -/
theorem core {V : Type*} [Fintype V] (σ : V → Fin 3) (τ : V → ℕ)
    (hdist : ∀ u v, σ u ≠ σ v → τ u ≠ τ v) (h : ℕ) (hn : Fintype.card V = 2 * h) :
    (∃ c : V → Bool, 25 * ocount (secGraph σ τ) c ≤ 2 * (Fintype.card V) ^ 2) ∨
      8 * (Fintype.card V) ^ 2 < 25 * ecount (secGraph σ τ) := by
  classical
  obtain ⟨A, hA, hAτ⟩ := exists_lowerSet τ h (by omega)
  set a : V → Bool := fun v => decide (v ∈ A) with ha
  have hcons : ∀ u v, Cons (a u) (a v) (decide (τ u < τ v)) (decide (τ v < τ u)) (σ u) (σ v) := by
    intro u v
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · intro hs; have := hdist u v hs; simp; omega
    · intro ⟨h1, h2⟩; simp [ha] at h1 h2; have := hAτ u h1 v h2; simp; omega
    · intro ⟨h1, h2⟩; simp [ha] at h1 h2; have := hAτ v h1 u h2; simp; omega
  set cut : Fin 3 → V → Bool := fun t v => cB t (a v) (σ v) with hcut
  -- pointwise identifications
  have hadj : ∀ u v, (if (secGraph σ τ).Adj u v then 1 else 0) =
      adjB (σ u) (σ v) (decide (τ u < τ v)) (decide (τ v < τ u)) := by
    intro u v; unfold adjB; exact if_congr (by simp [secGraph, secAdj]) rfl rfl
  have hmono : ∀ t u v, (if (secGraph σ τ).Adj u v ∧ cut t u = cut t v then 1 else 0) =
      monoB t (σ u) (σ v) (decide (τ u < τ v)) (decide (τ v < τ u)) (a u) (a v) := by
    intro t u v; simp [secGraph, secAdj, monoB, hcut]
  set X : Fin 3 → ℕ := fun i => ∑ v, xB i (a v) (σ v) with hX
  set Y : Fin 3 → ℕ := fun i => ∑ v, yB i (a v) (σ v) with hY
  have hprod : ∀ (f g : V → ℕ), ∑ u, ∑ v, f u * g v = (∑ u, f u) * (∑ v, g v) := by
    intro f g; rw [Finset.sum_mul_sum]
  -- the bound for each cut
  have hcutb : ∀ t, ocount (secGraph σ τ) (cut t) ≤
      2 * (X (t+1) * X (t+2) + Y (t+1) * Y (t+2)) := by
    intro t
    unfold ocount
    calc (∑ u, ∑ v, if (secGraph σ τ).Adj u v ∧ cut t u = cut t v then 1 else 0)
        = ∑ u, ∑ v, monoB t (σ u) (σ v) (decide (τ u < τ v)) (decide (τ v < τ u)) (a u) (a v) := by
          simp only [hmono]
      _ ≤ ∑ u, ∑ v, (xB (t+1) (a u) (σ u) * xB (t+2) (a v) (σ v)
            + xB (t+2) (a u) (σ u) * xB (t+1) (a v) (σ v) +
            (yB (t+1) (a u) (σ u) * yB (t+2) (a v) (σ v)
            + yB (t+2) (a u) (σ u) * yB (t+1) (a v) (σ v))) := by
          gcongr with u _ v _
          exact P2gen t _ _ _ _ _ _ (hcons u v)
      _ = 2 * (X (t+1) * X (t+2) + Y (t+1) * Y (t+2)) := by
          simp only [Finset.sum_add_distrib, hprod, hX, hY]; ring
  have hecount : ocount (secGraph σ τ) (cut 0) + ocount (secGraph σ τ) (cut 1)
      + ocount (secGraph σ τ) (cut 2) + 2 * (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2)
      ≤ ecount (secGraph σ τ) := by
    unfold ocount ecount
    simp only [hmono, hadj]
    calc _ = ∑ u, ∑ v, (monoB 0 (σ u) (σ v) (decide (τ u < τ v)) (decide (τ v < τ u)) (a u) (a v) +
          monoB 1 (σ u) (σ v) (decide (τ u < τ v)) (decide (τ v < τ u)) (a u) (a v) +
          monoB 2 (σ u) (σ v) (decide (τ u < τ v)) (decide (τ v < τ u)) (a u) (a v) +
          ((xB 0 (a u) (σ u) * yB 0 (a v) (σ v) + yB 0 (a u) (σ u) * xB 0 (a v) (σ v)) +
           (xB 1 (a u) (σ u) * yB 1 (a v) (σ v) + yB 1 (a u) (σ u) * xB 1 (a v) (σ v)) +
           (xB 2 (a u) (σ u) * yB 2 (a v) (σ v) + yB 2 (a u) (σ u) * xB 2 (a v) (σ v)))) := by
          simp only [Finset.sum_add_distrib, hprod, hX, hY]; ring
      _ ≤ _ := by
          gcongr with u _ v _
          exact P1gen _ _ _ _ _ _ (hcons u v)
  have hXsum : X 0 + X 1 + X 2 = h := by
    simp only [hX, ← Finset.sum_add_distrib, xB_sum, ha]
    simp [hA]
  have hYsum : Y 0 + Y 1 + Y 2 = h := by
    simp only [hY, ← Finset.sum_add_distrib, yB_sum, ha]
    simp only [decide_eq_false_iff_not, Finset.sum_boole, Nat.cast_id]
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (subset_univ _), card_univ]
    simp [hA]; omega
  by_cases hex : ∃ t, 25 * ocount (secGraph σ τ) (cut t) ≤ 2 * (Fintype.card V) ^ 2
  · obtain ⟨t, ht⟩ := hex
    exact Or.inl ⟨cut t, ht⟩
  right
  push Not at hex
  rw [hn] at hex ⊢
  have h0 := hex 0
  have h1 := hex 1
  have h2 := hex 2
  have c0 := hcutb 0
  have c1 := hcutb 1
  have c2 := hcutb 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at c0 c1 c2
  have p12 : 4 * h ^ 2 ≤ 25 * (X 1 * X 2 + Y 1 * Y 2) := by nlinarith
  have p02 : 4 * h ^ 2 ≤ 25 * (X 0 * X 2 + Y 0 * Y 2) := by nlinarith
  have p01 : 4 * h ^ 2 ≤ 25 * (X 0 * X 1 + Y 0 * Y 1) := by nlinarith
  have hR := sixMassNat (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2) h hXsum hYsum p01 p02 p12
  nlinarith



/-! ## Rounding fractional cuts -/
section Rounding
variable {V : Type*} [Fintype V]

open Classical in
/-- Fractional weighted cut cost: `p u` is the fraction of the class of `u` coloured `true`. -/
noncomputable def fcost (H : SimpleGraph V) (w p : V → ℝ) : ℝ :=
  ∑ a, ∑ b, if H.Adj a b then w a * w b * (p a * p b + (1 - p a) * (1 - p b)) else 0

/-- Indicator of a cut. -/
def ind (c : V → Bool) (u : V) : ℝ := if c u then 1 else 0

theorem fcost_affine [DecidableEq V] (H : SimpleGraph V) (w p : V → ℝ) (u : V) :
    fcost H w p = (1 - p u) * fcost H w (Function.update p u 0) +
      p u * fcost H w (Function.update p u 1) := by
  classical
  unfold fcost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : H.Adj a b
  · have hne : a ≠ b := H.ne_of_adj hab
    simp only [hab, ite_true]
    by_cases ha : a = u
    · subst ha
      have hb : b ≠ a := fun h => hne h.symm
      simp [Function.update_self, Function.update_of_ne hb]
      ring
    · by_cases hb : b = u
      · subst hb
        simp [Function.update_self, Function.update_of_ne ha]
        ring
      · simp [Function.update_of_ne ha, Function.update_of_ne hb]
        ring
  · simp [hab]

theorem round_aux [DecidableEq V] (H : SimpleGraph V) (w : V → ℝ) (S : Finset V) :
    ∀ p : V → ℝ, (∀ u, 0 ≤ p u ∧ p u ≤ 1) → (∀ u ∉ S, p u = 0 ∨ p u = 1) →
      ∃ c : V → Bool, fcost H w (ind c) ≤ fcost H w p := by
  induction S using Finset.induction_on with
  | empty =>
    intro p _ hS
    refine ⟨fun u => decide (p u = 1), le_of_eq ?_⟩
    congr 1
    funext u
    unfold ind
    rcases hS u (Finset.notMem_empty u) with h | h <;> simp [h]
  | insert u S hu ih =>
    intro p hp hS
    have h0 := ih (Function.update p u 0) (by
        intro v; by_cases hv : v = u
        · subst hv; simp
        · rw [Function.update_of_ne hv]; exact hp v)
      (by
        intro v hv; by_cases hvu : v = u
        · subst hvu; simp
        · rw [Function.update_of_ne hvu]
          exact hS v (by simp [hvu, hv]))
    have h1 := ih (Function.update p u 1) (by
        intro v; by_cases hv : v = u
        · subst hv; simp
        · rw [Function.update_of_ne hv]; exact hp v)
      (by
        intro v hv; by_cases hvu : v = u
        · subst hvu; simp
        · rw [Function.update_of_ne hvu]
          exact hS v (by simp [hvu, hv]))
    obtain ⟨c0, hc0⟩ := h0
    obtain ⟨c1, hc1⟩ := h1
    have hA := fcost_affine H w p u
    obtain ⟨hp0, hp1⟩ := hp u
    rcases le_total (fcost H w (Function.update p u 0)) (fcost H w (Function.update p u 1))
      with hle | hle
    · refine ⟨c0, hc0.trans ?_⟩
      rw [hA]; nlinarith
    · refine ⟨c1, hc1.trans ?_⟩
      rw [hA]; nlinarith

/-- Every fractional cut can be rounded to an integral cut of no larger weighted cost. -/
theorem exists_round (H : SimpleGraph V) (w p : V → ℝ) (hp : ∀ u, 0 ≤ p u ∧ p u ≤ 1) :
    ∃ c : V → Bool, fcost H w (ind c) ≤ fcost H w p := by
  classical
  exact round_aux H w Finset.univ p hp (fun u hu => absurd (Finset.mem_univ u) hu)

end Rounding

/-! ## Uniform blow-ups -/
section Blowup
variable {V : Type*} [Fintype V]

/-- The uniform `T`-fold independent blow-up of `H`. -/
def blowup (H : SimpleGraph V) (T : ℕ) : SimpleGraph (V × Fin T) where
  Adj x y := H.Adj x.1 y.1
  symm := ⟨fun _ _ h => H.adj_symm h⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩

theorem ite_eq_bool (x y : Bool) :
    (if x = y then (1 : ℝ) else 0) = ind (fun _ : Unit => x) () * ind (fun _ : Unit => y) () +
      (1 - ind (fun _ : Unit => x) ()) * (1 - ind (fun _ : Unit => y) ()) := by
  cases x <;> cases y <;> simp [ind]

theorem ocount_eq_fcost (H : SimpleGraph V) (c : V → Bool) :
    (ocount H c : ℝ) = fcost H 1 (ind c) := by
  classical
  unfold ocount fcost
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : H.Adj a b
  · have := ite_eq_bool (c a) (c b)
    simp only [ind] at this
    simp only [hab, true_and, ite_true, Pi.one_apply, one_mul, ind]
    convert this using 2
  · simp [hab]

theorem ocount_blowup (H : SimpleGraph V) (T : ℕ) (hT : 0 < T) (C : V × Fin T → Bool) :
    (ocount (blowup H T) C : ℝ) =
      (T : ℝ) ^ 2 * fcost H 1 (fun u => (∑ a, ind C (u, a)) / T) := by
  classical
  have hTR : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold ocount fcost
  push_cast
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : H.Adj u v
  · simp only [blowup, huv, true_and, ite_true, Pi.one_apply, one_mul]
    have e : ∀ a b, (if C (u, a) = C (v, b) then (1 : ℝ) else 0) =
        ind C (u, a) * ind C (v, b) + (1 - ind C (u, a)) * (1 - ind C (v, b)) := by
      intro a b; unfold ind; cases C (u, a) <;> cases C (v, b) <;> simp
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  · simp [blowup, huv]

/-- Transfer back from a uniform blow-up: a cut of the blow-up gives a cut of `H` whose ordered
monochromatic count is at most `1/T²` times as large. -/
theorem cut_of_blowup_cut (H : SimpleGraph V) (T : ℕ) (hT : 0 < T) (C : V × Fin T → Bool) :
    ∃ c : V → Bool, (T : ℝ) ^ 2 * ocount H c ≤ ocount (blowup H T) C := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨c, hc⟩ := exists_round H 1 (fun u => (∑ a, ind C (u, a)) / T) (by
    intro u
    have h0 : ∀ a, 0 ≤ ind C (u, a) := fun a => by unfold ind; split_ifs <;> norm_num
    have h1 : ∀ a, ind C (u, a) ≤ 1 := fun a => by unfold ind; split_ifs <;> norm_num
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun a _ => h0 a) hTR.le
    · rw [div_le_one hTR]
      calc (∑ a, ind C (u, a)) ≤ ∑ _a : Fin T, (1 : ℝ) := Finset.sum_le_sum fun a _ => h1 a
        _ = T := by simp)
  refine ⟨c, ?_⟩
  rw [ocount_blowup H T hT C, ocount_eq_fcost]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end Blowup

/-! ## Deletion sets versus cuts -/
section Deletion
variable {V : Type*} [Fintype V]

/-- `G` can be made bipartite by deleting a set of at most `D` of its edges. -/
def BipartizableWithin (G : SimpleGraph V) (D : ℝ) : Prop :=
  ∃ s : Finset (Sym2 V), (↑s : Set (Sym2 V)) ⊆ G.edgeSet ∧ (s.card : ℝ) ≤ D ∧
    (G.deleteEdges ↑s).Colorable 2

/-- The subgraph of edges left monochromatic by a cut. -/
def monoGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

theorem ecount_eq (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] :
    ecount G = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  unfold ecount
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1

theorem ocount_eq_ecount_mono (G : SimpleGraph V) (c : V → Bool) :
    ocount G c = ecount (monoGraph G c) := by
  classical
  unfold ocount ecount
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact if_congr Iff.rfl rfl rfl

theorem bip_of_cut (G : SimpleGraph V) (c : V → Bool) (D : ℝ)
    (hc : (ocount G c : ℝ) ≤ 2 * D) : BipartizableWithin G D := by
  classical
  refine ⟨(monoGraph G c).edgeFinset, ?_, ?_, ?_⟩
  · intro e he
    simp only [SimpleGraph.coe_edgeFinset] at he
    exact SimpleGraph.edgeSet_mono (show monoGraph G c ≤ G from fun u v h => h.1) he
  · have h1 := ecount_eq (monoGraph G c)
    rw [← ocount_eq_ecount_mono] at h1
    rw [h1] at hc
    push_cast at hc
    linarith
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if c v then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj] at huv
    obtain ⟨huv, hnot⟩ := huv
    simp only [SimpleGraph.coe_edgeFinset, SimpleGraph.mem_edgeSet] at hnot
    have hne : c u ≠ c v := fun h => hnot ⟨huv, h⟩
    cases hcu : c u <;> cases hcv : c v <;> simp_all

theorem cut_of_bip (G : SimpleGraph V) (D : ℝ) (h : BipartizableWithin G D) :
    ∃ c : V → Bool, (ocount G c : ℝ) ≤ 2 * D := by
  classical
  obtain ⟨s, -, hcard, ⟨C⟩⟩ := h
  refine ⟨fun v => decide (C v = 0), ?_⟩
  rw [ocount_eq_ecount_mono, ecount_eq]
  have hsub : (monoGraph G fun v => decide (C v = 0)).edgeFinset ⊆ s := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    obtain ⟨huv, hc⟩ := he
    by_contra hns
    have hadj : (G.deleteEdges ↑s).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, hns⟩
    apply C.valid hadj
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (C u) with h | h <;> rcases h2 (C v) with h' | h' <;> simp_all
  have := Finset.card_le_card hsub
  push_cast
  have : ((monoGraph G fun v => decide (C v = 0)).edgeFinset.card : ℝ) ≤ s.card := by
    exact_mod_cast this
  linarith

end Deletion

/-! ## Sector graphs are triangle-free -/

theorem secAdj_triangle (a b c : Fin 3) (p q r : ℕ) (h1 : secAdj a p b q) (h2 : secAdj a p c r)
    (h3 : secAdj b q c r) : False := by
  unfold secAdj at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h1 h2 h3 <;> omega

theorem secGraph_cliqueFree {V : Type*} (σ : V → Fin 3) (τ : V → ℕ) :
    (secGraph σ τ).CliqueFree 3 := by
  classical
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
  exact secAdj_triangle _ _ _ _ _ _ hab hac hbc

/-! ## The imported dense-tail theorem and the assembly -/

/-- **Balogh–Clemen–Lidický, Theorem 1.2(b)** (arXiv:2103.14179), faithfully restated as a
proposition (the paper writes `D₂(G) ≤ n²/25` for the minimum deletion count; here this is
the equivalent `BipartizableWithin G (n²/25)`): there is `n₀` such that every triangle-free
graph on `n ≥ n₀` vertices with at least `0.3197 · C(n,2)` edges can be made bipartite by deleting at most `n²/25` edges.  This published,
flag-algebra-based theorem is **not** formalized here; it is an explicit hypothesis. -/
def BCLDenseTail : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 3 → (0.3197 : ℝ) * (n.choose 2 : ℕ) ≤ (G.edgeFinset.card : ℝ) →
      BipartizableWithin G ((n : ℝ) ^ 2 / 25)

theorem ocount_zero_of_card {V : Type*} [Fintype V] (hV : Fintype.card V = 0)
    (G : SimpleGraph V) (c : V → Bool) : ocount G c = 0 := by
  have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
  simp [ocount]

theorem ocount_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) (c : V → Bool) :
    ocount G c ≤ ocount H c := by
  classical
  unfold ocount
  gcongr with u _ v _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨hle h1.1, h1.2⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Every sector graph has a cut leaving at most `n²/25` edges monochromatic, assuming the
Balogh–Clemen–Lidický dense tail. -/
theorem secGraph_cut (hBCL : BCLDenseTail) {V : Type*} [Fintype V] (σ : V → Fin 3) (τ : V → ℕ)
    (hdist : ∀ u v, σ u ≠ σ v → τ u ≠ τ v) :
    ∃ c : V → Bool, 25 * ocount (secGraph σ τ) c ≤ 2 * (Fintype.card V) ^ 2 := by
  classical
  set n := Fintype.card V with hn
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · exact ⟨fun _ => true, by rw [ocount_zero_of_card (by rw [← hn]; exact hn0)]; simp⟩
  obtain ⟨n₀, hn₀⟩ := hBCL
  set T := 2 * (n₀ + 1) with hT
  have hTpos : 0 < T := by omega
  set N := Fintype.card (V × Fin T) with hN
  have hNnT : N = n * T := by simp [hN, Fintype.card_prod, hn]
  let e : V × Fin T ≃ Fin N := Fintype.equivFin (V × Fin T)
  let σ' : Fin N → Fin 3 := fun i => σ (e.symm i).1
  let τ' : Fin N → ℕ := fun i => τ (e.symm i).1
  have hdist' : ∀ i j, σ' i ≠ σ' j → τ' i ≠ τ' j := fun i j h => hdist _ _ h
  -- a good cut of the sector graph on `Fin N`
  have hK : ∃ c : Fin N → Bool, 25 * ocount (secGraph σ' τ') c ≤ 2 * N ^ 2 := by
    rcases core σ' τ' hdist' (n * (n₀ + 1)) (by simp [hNnT, hT]; ring) with hc | hdense
    · simpa using hc
    · simp only [Fintype.card_fin] at hdense
      have hNn₀ : n₀ ≤ N := by
        rw [hNnT]; nlinarith
      have hE := ecount_eq (secGraph σ' τ')
      have hbip := hn₀ N hNn₀ (secGraph σ' τ') (secGraph_cliqueFree σ' τ') (by
        rw [Nat.cast_choose_two]
        have h1 : (8 * N ^ 2 : ℝ) < 25 * (2 * ((secGraph σ' τ').edgeFinset.card : ℝ)) := by
          have := hdense; rw [hE] at this; exact_mod_cast this
        have h2 : (0 : ℝ) ≤ N := by positivity
        nlinarith)
      obtain ⟨c, hc⟩ := cut_of_bip _ _ hbip
      refine ⟨c, ?_⟩
      have : (25 * ocount (secGraph σ' τ') c : ℝ) ≤ 2 * N ^ 2 := by linarith
      exact_mod_cast this
  obtain ⟨c'', hc''⟩ := hK
  -- transport to the blow-up
  have htrans : ocount (blowup (secGraph σ τ) T) (fun x => c'' (e x)) =
      ocount (secGraph σ' τ') c'' := by
    unfold ocount
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.apply_symm_apply]
    exact if_congr Iff.rfl rfl rfl
  obtain ⟨c, hc⟩ := cut_of_blowup_cut (secGraph σ τ) T hTpos (fun x => c'' (e x))
  refine ⟨c, ?_⟩
  rw [htrans] at hc
  have hTR : (0 : ℝ) < T := by exact_mod_cast hTpos
  have h1 : (25 * ocount (secGraph σ' τ') c'' : ℝ) ≤ 2 * N ^ 2 := by exact_mod_cast hc''
  have hNR : (N : ℝ) = n * T := by exact_mod_cast hNnT
  rw [hNR] at h1
  have h2 : (T : ℝ) ^ 2 * (25 * ocount (secGraph σ τ) c) ≤ (T : ℝ) ^ 2 * (2 * n ^ 2) := by
    nlinarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  exact_mod_cast h3

/-- Andrásfai-homomorphic graphs lie inside the sector graph of their circle positions. -/
theorem le_secGraph {V : Type*} (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (f : G →g andrasfai k) :
    G ≤ secGraph (fun v => sec (3*k-1) (pos k (f v))) (fun v => key (3*k-1) (pos k (f v))) :=
  fun _ _ h => secAdj_of_andrasfai k hk (f.map_rel h)

/-- **Heinig's Conjecture 6 (arXiv:0907.3928v3, p. 7), conditional on the published
Balogh–Clemen–Lidický dense-tail theorem.**  Every finite simple graph on `n` vertices admitting a
homomorphism to some Andrásfai graph can be made bipartite by deleting at most `n²/25` edges. -/
theorem heinig_conjecture6_of_BCL (hBCL : BCLDenseTail) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (f : G →g andrasfai k) :
    BipartizableWithin G ((Fintype.card V : ℝ) ^ 2 / 25) := by
  obtain ⟨c, hc⟩ := secGraph_cut hBCL (fun v => sec (3*k-1) (pos k (f v)))
    (fun v => key (3*k-1) (pos k (f v))) (fun u v h => key_ne k _ _ hk h)
  refine bip_of_cut G c _ ?_
  have h1 := ocount_mono (le_secGraph G hk f) c
  have h2 : (25 * ocount G c : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by
    have : 25 * ocount G c ≤ 2 * Fintype.card V ^ 2 := by omega
    exact_mod_cast this
  linarith


/-! ## Natural vertex weights -/
section WeightedBlowup
variable {V : Type*} [Fintype V]

/-- The independent blow-up replacing `u` by `W u` copies. -/
def blowupW (H : SimpleGraph V) (W : V → ℕ) : SimpleGraph (Σ u, Fin (W u)) where
  Adj x y := H.Adj x.1 y.1
  symm := ⟨fun _ _ h => H.adj_symm h⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩

theorem ocount_blowupW (H : SimpleGraph V) (W : V → ℕ) (C : (Σ u, Fin (W u)) → Bool) :
    (ocount (blowupW H W) C : ℝ) =
      fcost H (fun u => (W u : ℝ)) (fun u => (∑ a, ind C ⟨u, a⟩) / W u) := by
  classical
  unfold ocount fcost
  push_cast
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : H.Adj u v
  · simp only [blowupW, huv, true_and, ite_true]
    have e : ∀ a b, (if C ⟨u, a⟩ = C ⟨v, b⟩ then (1 : ℝ) else 0) =
        ind C ⟨u, a⟩ * ind C ⟨v, b⟩ + (1 - ind C ⟨u, a⟩) * (1 - ind C ⟨v, b⟩) := by
      intro a b; unfold ind; cases C ⟨u, a⟩ <;> cases C ⟨v, b⟩ <;> simp
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rcases Nat.eq_zero_or_pos (W u) with hu | hu
    · have : IsEmpty (Fin (W u)) := by rw [hu]; infer_instance
      simp [hu]
    rcases Nat.eq_zero_or_pos (W v) with hv | hv
    · have : IsEmpty (Fin (W v)) := by rw [hv]; infer_instance
      simp [hv]
    have hu' : (W u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hv' : (W v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
  · simp [blowupW, huv]

end WeightedBlowup

/-- Natural-weight version for sector graphs, conditional on the dense tail. -/
theorem secGraph_natWeight_cut (hBCL : BCLDenseTail) {V : Type*} [Fintype V] (σ : V → Fin 3)
    (τ : V → ℕ) (hdist : ∀ u v, σ u ≠ σ v → τ u ≠ τ v) (W : V → ℕ) :
    ∃ c : V → Bool, 25 * fcost (secGraph σ τ) (fun u => (W u : ℝ)) (ind c) ≤
      2 * (∑ u, (W u : ℝ)) ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := secGraph_cut hBCL (fun x : (Σ u, Fin (W u)) => σ x.1) (fun x => τ x.1)
    (fun x y h => hdist _ _ h)
  have hcard : Fintype.card (Σ u, Fin (W u)) = ∑ u, W u := by simp
  have hblow : ocount (secGraph (fun x : (Σ u, Fin (W u)) => σ x.1) (fun x => τ x.1)) C =
      ocount (blowupW (secGraph σ τ) W) C := by
    unfold ocount
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact if_congr Iff.rfl rfl rfl
  rw [hblow, hcard] at hC
  obtain ⟨c, hc⟩ := exists_round (secGraph σ τ) (fun u => (W u : ℝ))
    (fun u => (∑ a, ind C ⟨u, a⟩) / W u) (by
      intro u
      have h0 : ∀ a, 0 ≤ ind C ⟨u, a⟩ := fun a => by unfold ind; split_ifs <;> norm_num
      have h1 : ∀ a, ind C ⟨u, a⟩ ≤ 1 := fun a => by unfold ind; split_ifs <;> norm_num
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun a _ => h0 a) (Nat.cast_nonneg _)
      · rcases Nat.eq_zero_or_pos (W u) with hu | hu
        · simp [hu]
        · have hu' : (0 : ℝ) < W u := by exact_mod_cast hu
          rw [div_le_one hu']
          calc (∑ a, ind C ⟨u, a⟩) ≤ ∑ _a : Fin (W u), (1 : ℝ) :=
                Finset.sum_le_sum fun a _ => h1 a
            _ = W u := by simp)
  refine ⟨c, ?_⟩
  rw [← ocount_blowupW] at hc
  have : (25 * ocount (blowupW (secGraph σ τ) W) C : ℝ) ≤ 2 * ((∑ u, W u : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hC
  push_cast at this
  linarith

/-! ## Real vertex weights -/

theorem fcost_smul {V : Type*} [Fintype V] (H : SimpleGraph V) (t : ℝ) (w p : V → ℝ) :
    fcost H (fun u => t * w u) p = t ^ 2 * fcost H w p := by
  classical
  unfold fcost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

theorem fcost_continuous {V : Type*} [Fintype V] (H : SimpleGraph V) (p : V → ℝ) :
    Continuous fun w : V → ℝ => fcost H w p := by
  classical
  unfold fcost
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  split_ifs
  · exact ((continuous_apply a).mul (continuous_apply b)).mul continuous_const
  · exact continuous_const

/-- Passing from nonnegative rational points to nonnegative real points by density. -/
theorem real_of_rat {V : Type*} [Fintype V] (Φ : (V → Bool) → (V → ℝ) → ℝ)
    (hcont : ∀ c, Continuous (Φ c))
    (hq : ∀ q : V → ℚ, ∃ c, Φ c (fun u => |(q u : ℝ)|) ≤ 0)
    (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) : ∃ c, Φ c w ≤ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set U : Set (V → ℝ) := ⋂ c : V → Bool, {x | 0 < Φ c (fun u => |x u|)} with hU
  have hUo : IsOpen U := by
    refine isOpen_iInter_of_finite fun c => ?_
    exact isOpen_lt continuous_const
      ((hcont c).comp (continuous_pi fun u => (continuous_apply u).abs))
  have hwU : w ∈ U := by
    rw [hU, Set.mem_iInter]
    intro c
    have : (fun u => |w u|) = w := funext fun u => abs_of_nonneg (hw u)
    simp only [Set.mem_ofPred_eq, this]
    exact hcon c
  have hd : DenseRange (fun q : V → ℚ => fun u => (q u : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hx⟩ := hd.exists_mem_open hUo ⟨w, hwU⟩
  obtain ⟨c, hc⟩ := hq q
  rw [hU, Set.mem_iInter] at hx
  have := hx c
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-- Real-weight version for sector graphs, conditional on the dense tail. -/
theorem secGraph_realWeight_cut (hBCL : BCLDenseTail) {V : Type*} [Fintype V] (σ : V → Fin 3)
    (τ : V → ℕ) (hdist : ∀ u v, σ u ≠ σ v → τ u ≠ τ v) (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) :
    ∃ c : V → Bool, 25 * fcost (secGraph σ τ) w (ind c) ≤ 2 * (∑ u, w u) ^ 2 := by
  classical
  have key := real_of_rat
    (fun c w => 25 * fcost (secGraph σ τ) w (ind c) - 2 * (∑ u, w u) ^ 2)
    (fun c => ((fcost_continuous _ _).const_mul 25).sub
      ((continuous_finsetSum _ fun u _ => continuous_apply u).pow 2 |>.const_mul 2))
    ?_ w hw
  · obtain ⟨c, hc⟩ := key
    exact ⟨c, by linarith⟩
  intro q
  -- clear denominators
  set D : ℕ := ∏ v, (q v).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun v _ => (q v).den_pos
  set W : V → ℕ := fun u => (q u).num.natAbs * ∏ v ∈ Finset.univ.erase u, (q v).den with hW
  have hWq : ∀ u, (W u : ℝ) = D * |(q u : ℝ)| := by
    intro u
    have hden : ((q u).den : ℝ) ≠ 0 := by exact_mod_cast (q u).den_pos.ne'
    have hsplit : (D : ℝ) = (q u).den * ∏ v ∈ Finset.univ.erase u, ((q v).den : ℝ) := by
      rw [hD]; push_cast
      exact (Finset.mul_prod_erase Finset.univ (fun v => ((q v).den : ℝ)) (Finset.mem_univ u)).symm
    rw [hsplit, hW]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, Rat.cast_def, abs_div,
      abs_of_pos (show (0 : ℝ) < (q u).den by exact_mod_cast (q u).den_pos)]
    field_simp
  obtain ⟨c, hc⟩ := secGraph_natWeight_cut hBCL σ τ hdist W
  refine ⟨c, ?_⟩
  have hWfun : (fun u => (W u : ℝ)) = fun u => (D : ℝ) * |(q u : ℝ)| := funext hWq
  rw [hWfun, fcost_smul] at hc
  simp only [← Finset.mul_sum] at hc
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
  have h2 : (D : ℝ) ^ 2 * (25 * fcost (secGraph σ τ) (fun u => |(q u : ℝ)|) (ind c)) ≤
      (D : ℝ) ^ 2 * (2 * (∑ u, |(q u : ℝ)|) ^ 2) := by nlinarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  simp only
  linarith

/-! ## Weighted deletion sets -/
section WeightedDeletion
variable {V : Type*} [Fintype V]

/-- The product weight `p u * p v` of the edge `uv`. -/
def edgeWeight (p : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => p u * p v, fun _ _ => mul_comm _ _⟩

/-- `G` can be made bipartite by deleting a set of its edges of total product weight at most `D`. -/
def WeightedBipartizableWithin (G : SimpleGraph V) (p : V → ℝ) (D : ℝ) : Prop :=
  ∃ s : Finset (Sym2 V), (↑s : Set (Sym2 V)) ⊆ G.edgeSet ∧ (∑ e ∈ s, edgeWeight p e) ≤ D ∧
    (G.deleteEdges ↑s).Colorable 2

theorem sum_adj_eq_twice_sum_edges (K : SimpleGraph V) [DecidableRel K.Adj] [DecidableEq V]
    (f : Sym2 V → ℝ) :
    (∑ u, ∑ v, if K.Adj u v then f s(u, v) else 0) = 2 * ∑ e ∈ K.edgeFinset, f e := by
  -- sum over darts
  have h1 : (∑ d : K.Dart, f d.edge) = 2 * ∑ e ∈ K.edgeFinset, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := K.edgeFinset)
      (g := SimpleGraph.Dart.edge) (fun d _ => by
        rw [SimpleGraph.mem_edgeFinset]; exact d.edge_mem)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f e) (fun d hd => by
      rw [(Finset.mem_filter.1 hd).2])]
    rw [Finset.sum_const, K.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.1 he)]
    simp
  rw [← h1]
  let eq : K.Dart ≃ {p : V × V // K.Adj p.1 p.2} :=
    { toFun := fun d => ⟨d.toProd, d.adj⟩
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv eq (fun d => f d.edge) (fun p => f s(p.1.1, p.1.2)) (fun _ => rfl)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : V × V => K.Adj p.1 p.2)
    (by simp) (fun p : V × V => f s(p.1, p.2))]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

theorem weighted_bip_of_cut (G : SimpleGraph V) (p : V → ℝ) (c : V → Bool) (D : ℝ)
    (hc : fcost G p (ind c) ≤ 2 * D) : WeightedBipartizableWithin G p D := by
  classical
  refine ⟨(monoGraph G c).edgeFinset, ?_, ?_, ?_⟩
  · intro e he
    simp only [SimpleGraph.coe_edgeFinset] at he
    exact SimpleGraph.edgeSet_mono (show monoGraph G c ≤ G from fun u v h => h.1) he
  · have h1 := sum_adj_eq_twice_sum_edges (monoGraph G c) (edgeWeight p)
    have h2 : fcost G p (ind c) =
        ∑ u, ∑ v, if (monoGraph G c).Adj u v then edgeWeight p s(u, v) else 0 := by
      unfold fcost
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [monoGraph, edgeWeight, Sym2.lift_mk, ind]
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (c u) with h | h <;>
          rcases Bool.eq_false_or_eq_true (c v) with h' | h' <;> simp [h, h']
      · simp [huv]
    rw [h2, h1] at hc
    linarith
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if c v then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj] at huv
    obtain ⟨huv, hnot⟩ := huv
    simp only [SimpleGraph.coe_edgeFinset, SimpleGraph.mem_edgeSet] at hnot
    have hne : c u ≠ c v := fun h => hnot ⟨huv, h⟩
    cases hcu : c u <;> cases hcv : c v <;> simp_all

theorem fcost_mono {G H : SimpleGraph V} (hle : G ≤ H) (p : V → ℝ) (hp : ∀ u, 0 ≤ p u)
    (c : V → Bool) : fcost G p (ind c) ≤ fcost H p (ind c) := by
  classical
  unfold fcost
  gcongr with u _ v _
  have hnn : 0 ≤ p u * p v * (ind c u * ind c v + (1 - ind c u) * (1 - ind c v)) := by
    have := mul_nonneg (hp u) (hp v)
    unfold ind
    cases c u <;> cases c v <;> simp [this]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hle h1) h2
  · exact hnn
  · exact le_rfl

end WeightedDeletion

/-- **Heinig's Conjecture 6, weighted form, conditional on the Balogh–Clemen–Lidický dense
tail.**  If `G` admits a homomorphism to some Andrásfai graph and the vertices carry nonnegative
real weights `p` with total `N`, then deleting a set of edges of total product weight at most
`N²/25` makes `G` bipartite. -/
theorem heinig_conjecture6_weighted_of_BCL (hBCL : BCLDenseTail) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (f : G →g andrasfai k) (p : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) :
    WeightedBipartizableWithin G p ((∑ v, p v) ^ 2 / 25) := by
  obtain ⟨c, hc⟩ := secGraph_realWeight_cut hBCL (fun v => sec (3*k-1) (pos k (f v)))
    (fun v => key (3*k-1) (pos k (f v))) (fun u v h => key_ne k _ _ hk h) p hp
  refine weighted_bip_of_cut G p c _ ?_
  have := fcost_mono (le_secGraph G hk f) p hp c
  linarith


/-! ## The unconditional three-cut alternative -/

/-- **Unconditional part of the argument.**  If `G` has an even number `n` of vertices and admits a
homomorphism to some Andrásfai graph, then either `G` can be made bipartite by deleting at most
`n²/25` edges, or `G` is a subgraph of a triangle-free graph on the same vertices with more than
`4n²/25` edges (the completed sector graph).  No external theorem is used. -/
theorem heinig_three_cut_alternative {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) (f : G →g andrasfai k) (h : ℕ) (hn : Fintype.card V = 2 * h) :
    BipartizableWithin G ((Fintype.card V : ℝ) ^ 2 / 25) ∨
      ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
        (4 * (Fintype.card V : ℝ) ^ 2 / 25) < Nat.card H.edgeSet := by
  classical
  set σ : V → Fin 3 := fun v => sec (3*k-1) (pos k (f v))
  set τ : V → ℕ := fun v => key (3*k-1) (pos k (f v))
  rcases core σ τ (fun u v h => key_ne k _ _ hk h) h hn with ⟨c, hc⟩ | hdense
  · left
    refine bip_of_cut G c _ ?_
    have h1 : ocount G c ≤ ocount (secGraph σ τ) c := ocount_mono (le_secGraph G hk f) c
    have : 25 * ocount G c ≤ 2 * Fintype.card V ^ 2 := by omega
    have : (25 * ocount G c : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast this
    linarith
  · right
    refine ⟨secGraph σ τ, le_secGraph G hk f, secGraph_cliqueFree σ τ, ?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    have hE := ecount_eq (secGraph σ τ)
    rw [hE] at hdense
    have : (8 * (Fintype.card V : ℝ) ^ 2) < 25 * (2 * ((secGraph σ τ).edgeFinset.card : ℝ)) := by
      exact_mod_cast hdense
    linarith

/-! ## Sanity checks on the definition of the Andrásfai graphs -/

/-- For `k ≥ 1` the symmetrisation in `andrasfai` is redundant: `i ~ j` iff `j - i`, read as a
residue in `{0, …, 3k-2}`, is congruent to `1` modulo `3`. -/
theorem andrasfai_adj_iff (k : ℕ) (hk : 1 ≤ k) (i j : ZMod (3 * k - 1)) :
    (andrasfai k).Adj i j ↔ (j - i).val % 3 = 1 := by
  have : NeZero (3 * k - 1) := ⟨by omega⟩
  constructor
  · rintro ⟨hne, h | h⟩
    · exact h
    · have hji : j - i ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      have hneg : i - j = -(j - i) := by ring
      rw [hneg, ZMod.neg_val] at h
      simp only [hji, ↓reduceIte] at h
      have := ZMod.val_lt (j - i)
      omega
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp at h

/-- `And₁ = K₂` in the sense that its two vertices are adjacent. -/
example : (andrasfai 1).Adj 0 1 := by
  rw [andrasfai_adj_iff 1 le_rfl]; decide

/-- `And₂` is the pentagon `0-1-2-3-4-0`. -/
theorem andrasfai_two_adj (i j : ZMod (3 * 2 - 1)) :
    (andrasfai 2).Adj i j ↔ (j - i = 1 ∨ j - i = 4) := by
  rw [andrasfai_adj_iff 2 (by norm_num)]
  revert i j
  decide


end HeinigAndrasfaiBipartification
