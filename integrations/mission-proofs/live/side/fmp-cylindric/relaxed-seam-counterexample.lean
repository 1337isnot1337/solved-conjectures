import Definitions.Def_Prove2MeFMPCylindricOrderPolynomials
import Mathlib

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62,
file `lean/Conjectures/FMPCylindric.lean` (Lean formalization committed by Cinna Davis;
written resolution in `results/fmp-cylindric/PROOF.md`).
This file uses only the imports `Definitions.Def_Prove2MeFMPCylindricOrderPolynomials` and `Mathlib`.

Modified for Prove2Me:
* From the source module we keep the 13-cell encoding, the exact filling count `cpp`,
  its packing into nested sums and the 14 kernel-checked sample values
  (`cpp_exact_samples`). The `module`/`public import` lines and the parts not needed here
  (the linear functional `weight`, the nonnegativity results and the alternate
  full-column convention) are removed. `pack` is rewritten with projections instead of
  `obtain` so that `packingEquiv` still checks by `rfl` under Lean 4.33.1.
* New (section `FMPPort` and below): the order-polynomial decomposition of the number of
  antitone maps by the size of their image, the explicit polynomial
  `∑ₖ sₖ · (X choose k)`, its linear coefficient, and the bridge to the platform's
  `Shape`, `Cell`, `Step`, `fillCount`, `Relaxed` and `Acyclic`.

The source code is distributed under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

set_option autoImplicit false

namespace Conjectures.FMPCylindric

abbrev Cell := Fin 5 × ℕ
def outer : Fin 5 → ℕ := ![9,9,8,6,2]
def inner : Fin 5 → ℕ := ![7,7,6,1,0]
def rowShift : ℕ := 6

def cell (i : Fin 13) : Cell :=
  ![(3,2),(4,1),(3,3),(4,2),(3,4),(0,8),(3,5),(0,9),
     (1,8),(2,7),(3,6),(1,9),(2,8)] i

abbrev cellEdge (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ a.2 + 1 = b.2) ∨
  (a.1.val + 1 = b.1.val ∧ a.2 = b.2) ∨
  (a.1 = 4 ∧ b.1 = 0 ∧ a.2 + rowShift = b.2)

def edges : List (Fin 13 × Fin 13) :=
  [(0,2),(0,3),(1,3),(2,4),(3,5),(4,6),(5,7),(5,8),
    (6,10),(7,11),(8,11),(8,12),(9,12)]

theorem edge_exact : ∀ i j : Fin 13, cellEdge (cell i) (cell j) ↔ (i,j) ∈ edges := by
  decide +kernel

theorem cell_injective : Function.Injective cell := by
  change ∀ i j : Fin 13, cell i = cell j → i = j
  decide +kernel

theorem cell_mem_rows : ∀ i : Fin 13, inner (cell i).1 < (cell i).2 ∧
    (cell i).2 ≤ outer (cell i).1 := by
  decide +kernel

theorem row_seam : outer 0 ≤ outer 4 + rowShift + 1 ∧
    inner 0 ≤ inner 4 + rowShift + 1 := by decide +kernel

def valid {t : ℕ} (x : Fin 13 → Fin t) : Prop :=
  ∀ uv ∈ edges, x uv.1 ≤ x uv.2

theorem valid_iff_geometric {t : ℕ} (x : Fin 13 → Fin t) :
    valid x ↔ ∀ i j, cellEdge (cell i) (cell j) → x i ≤ x j := by
  constructor
  · intro h i j hij
    exact h (i,j) ((edge_exact i j).mp hij)
  · intro h uv huv
    exact h uv.1 uv.2 ((edge_exact _ _).mpr huv)

theorem valid_iff_links {t : ℕ} (x : Fin 13 → Fin t) :
    valid x ↔ x 0 ≤ x 2 ∧ x 0 ≤ x 3 ∧ x 1 ≤ x 3 ∧ x 2 ≤ x 4 ∧
      x 3 ≤ x 5 ∧ x 4 ≤ x 6 ∧ x 5 ≤ x 7 ∧ x 5 ≤ x 8 ∧
      x 6 ≤ x 10 ∧ x 7 ≤ x 11 ∧ x 8 ≤ x 11 ∧ x 8 ≤ x 12 ∧
      x 9 ≤ x 12 := by
  simp [valid, edges, forall_eq_or_imp]

instance {t : ℕ} (x : Fin 13 → Fin t) : Decidable (valid x) := by
  rw [valid_iff_links]
  infer_instance

abbrev Filling (t : ℕ) := {x : Fin 13 → Fin t // valid x}
abbrev Up {t : ℕ} (a : Fin t) := {x : Fin t // a ≤ x}
abbrev Down {t : ℕ} (a : Fin t) := {x : Fin t // x ≤ a}
abbrev Between {t : ℕ} (a b : Fin t) := {x : Fin t // a ≤ x ∧ x ≤ b}

abbrev Lower {t : ℕ} (c : Fin t) :=
  Σ a : Down c, Σ x2 : Up a.val, Σ x4 : Up x2.val, Σ x6 : Up x4.val, Up x6.val

abbrev Upper {t : ℕ} (c : Fin t) :=
  Σ a : Up c, Σ u : Up a.val, (Σ v : Up u.val, Between a.val v.val) ×
    (Σ w : Up u.val, Down w.val)

abbrev Packed (t : ℕ) := Σ c : Fin t, Down c × Lower c × Upper c

def pack {t : ℕ} (a : Filling t) : Packed t :=
  let h := (valid_iff_links a.val).mp a.property
  ⟨a.val 3, ⟨a.val 1,h.2.2.1⟩,
    ⟨⟨a.val 0,h.2.1⟩,⟨a.val 2,h.1⟩,⟨a.val 4,h.2.2.2.1⟩,⟨a.val 6,h.2.2.2.2.2.1⟩,⟨a.val 10,h.2.2.2.2.2.2.2.2.1⟩⟩,
    ⟨⟨a.val 5,h.2.2.2.2.1⟩,⟨a.val 8,h.2.2.2.2.2.2.2.1⟩,
      ⟨⟨a.val 11,h.2.2.2.2.2.2.2.2.2.2.1⟩,⟨a.val 7,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1⟩⟩,⟨⟨a.val 12,h.2.2.2.2.2.2.2.2.2.2.2.1⟩,⟨a.val 9,h.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩⟩⟩

def unpack {t : ℕ} (a : Packed t) : Filling t := by
  rcases a with ⟨c,b,lo,hi⟩
  rcases lo with ⟨a,x2,x4,x6,x10⟩
  rcases hi with ⟨s,u,⟨v,x7⟩,⟨w,x9⟩⟩
  let x : Fin 13 → Fin t := ![a.val,b.val,x2.val,c,x4.val,s.val,x6.val,
    x7.val,u.val,x9.val,x10.val,v.val,w.val]
  refine ⟨x,(valid_iff_links x).mpr ?_⟩
  exact ⟨x2.property,a.property,b.property,x4.property,s.property,x6.property,
    x7.property.1,u.property,x10.property,x7.property.2,v.property,w.property,x9.property⟩

def packingEquiv (t : ℕ) : Filling t ≃ Packed t where
  toFun := pack
  invFun := unpack
  left_inv := by
    intro a
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨c,b,⟨a,x2,x4,x6,x10⟩,⟨s,u,⟨v,x7⟩,⟨w,x9⟩⟩⟩
    rfl

noncomputable def cpp (t : ℕ) : ℕ := Fintype.card (Filling t)

theorem cpp_packed (t : ℕ) : cpp t = Fintype.card (Packed t) :=
  Fintype.card_congr (packingEquiv t)


theorem outer_partition : ∀ i j : Fin 5, i ≤ j → outer j ≤ outer i := by decide +kernel
theorem inner_partition : ∀ i j : Fin 5, i ≤ j → inner j ≤ inner i := by decide +kernel
theorem inner_le_outer : ∀ i : Fin 5, inner i ≤ outer i := by decide +kernel

theorem cell_surj : ∀ (r : Fin 5) (c : ℕ), inner r < c → c ≤ outer r →
    ∃ i : Fin 13, cell i = (r,c) := by
  have hm : ∀ r : Fin 5, outer r ≤ 9 := by decide +kernel
  have hfin : ∀ (r : Fin 5) (c : Fin 10), inner r < c.val → c.val ≤ outer r →
      ∃ i : Fin 13, cell i = (r,c.val) := by decide +kernel
  intro r c hi ho
  exact hfin r ⟨c, (ho.trans (hm r)).trans_lt (by decide)⟩ hi ho

open scoped BigOperators

def runSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => runSum n f + f n

theorem sum_fin_eq_runSum (t : ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin t, f i.val = runSum t f := by
  induction t with
  | zero => simp [runSum]
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin t, f i.val) + f t = runSum t f + f t
    rw [ih]

def sumIf (t : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) : ℕ :=
  runSum t (fun j => if p j then f j else 0)

theorem sum_sub_fin_eq_sumIf (t : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
    ∑ i : {i : Fin t // p i.val}, f i.val.val = sumIf t p f := by
  unfold sumIf
  rw [← sum_fin_eq_runSum]
  rw [← Finset.subtype_univ (fun i : Fin t => p i.val)]
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin t)).filter (fun i => p i.val), f i.val :=
      Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun i : Fin t => p i.val)
        (fun i : Fin t => f i.val)
    _ = _ := Finset.sum_filter (s := Finset.univ)
      (fun i : Fin t => p i.val) (fun i : Fin t => f i.val)

private theorem sum_up {t : ℕ} (a : Fin t) (f : ℕ → ℕ) :
    ∑ i : Up a, f i.val.val = sumIf t (fun j => a.val ≤ j) f :=
  sum_sub_fin_eq_sumIf t (fun j => a.val ≤ j) f

private theorem sum_down {t : ℕ} (a : Fin t) (f : ℕ → ℕ) :
    ∑ i : Down a, f i.val.val = sumIf t (fun j => j ≤ a.val) f :=
  sum_sub_fin_eq_sumIf t (fun j => j ≤ a.val) f

private theorem card_sub_fin (t : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    Fintype.card {i : Fin t // p i.val} = sumIf t p (fun _ => 1) := by
  rw [Fintype.card_eq_sum_ones, ← sum_sub_fin_eq_sumIf]

def chainCount (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, a => sumIf t (fun i => a ≤ i) (chainCount t n)

def lowerCount (t c : ℕ) := sumIf t (fun a => a ≤ c) (chainCount t 4)

def firstUpper (t s u : ℕ) := sumIf t (fun v => u ≤ v)
  (fun v => sumIf t (fun x => s ≤ x ∧ x ≤ v) fun _ => 1)

def secondUpper (t u : ℕ) := sumIf t (fun w => u ≤ w)
  (fun w => sumIf t (fun x => x ≤ w) fun _ => 1)

def upperCount (t c : ℕ) := sumIf t (fun s => c ≤ s) (fun s =>
  sumIf t (fun u => s ≤ u) (fun u => firstUpper t s u * secondUpper t u))

def evalCpp (t : ℕ) : ℕ := runSum t fun c =>
  (sumIf t (fun i => i ≤ c) fun _ => 1) * (lowerCount t c * upperCount t c)

private theorem card_up {t : ℕ} (a : Fin t) :
    Fintype.card (Up a) = chainCount t 1 a.val :=
  card_sub_fin t (fun i => a.val ≤ i)

private theorem card_down {t : ℕ} (a : Fin t) :
    Fintype.card (Down a) = sumIf t (fun i => i ≤ a.val) (fun _ => 1) :=
  card_sub_fin t (fun i => i ≤ a.val)

private theorem card_between {t : ℕ} (a b : Fin t) :
    Fintype.card (Between a b) = sumIf t (fun i => a.val ≤ i ∧ i ≤ b.val) (fun _ => 1) :=
  card_sub_fin t (fun i => a.val ≤ i ∧ i ≤ b.val)

private theorem card_chain_step {t : ℕ} (m : ℕ) (a : Fin t)
    (Y : Fin t → Type) [∀ i, Fintype (Y i)]
    (hY : ∀ i, Fintype.card (Y i) = chainCount t m i.val) :
    Fintype.card (Σ i : Up a, Y i.val) = chainCount t (m+1) a.val := by
  rw [Fintype.card_sigma]
  simp_rw [hY]
  exact sum_up a (chainCount t m)

private theorem card_chain2 {t : ℕ} (a : Fin t) :
    Fintype.card (Σ i : Up a, Up i.val) = chainCount t 2 a.val :=
  card_chain_step 1 a Up card_up

private theorem card_chain3 {t : ℕ} (a : Fin t) :
    Fintype.card (Σ i : Up a, Σ j : Up i.val, Up j.val) = chainCount t 3 a.val :=
  card_chain_step 2 a (fun i => Σ j : Up i, Up j.val) card_chain2

private theorem card_chain4 {t : ℕ} (a : Fin t) :
    Fintype.card (Σ i : Up a, Σ j : Up i.val, Σ k : Up j.val, Up k.val) =
      chainCount t 4 a.val :=
  card_chain_step 3 a (fun i => Σ j : Up i, Σ k : Up j.val, Up k.val) card_chain3

private theorem card_lower {t : ℕ} (c : Fin t) :
    Fintype.card (Lower c) = lowerCount t c.val := by
  unfold Lower lowerCount
  rw [Fintype.card_sigma]
  simp_rw [card_chain4]
  exact sum_down c (chainCount t 4)

private theorem card_upper1 {t : ℕ} (a u : Fin t) :
    Fintype.card (Σ v : Up u, Between a v.val) = firstUpper t a.val u.val := by
  rw [Fintype.card_sigma]
  simp_rw [card_between]
  exact sum_up u (fun v => sumIf t (fun x => a.val ≤ x ∧ x ≤ v) fun _ => 1)

private theorem card_upper2 {t : ℕ} (u : Fin t) :
    Fintype.card (Σ w : Up u, Down w.val) = secondUpper t u.val := by
  rw [Fintype.card_sigma]
  simp_rw [card_down]
  exact sum_up u (fun w => sumIf t (fun x => x ≤ w) fun _ => 1)

private theorem card_upper_for_a {t : ℕ} (a : Fin t) :
    Fintype.card (Σ u : Up a, (Σ v : Up u.val, Between a v.val) ×
      (Σ w : Up u.val, Down w.val)) =
        sumIf t (fun u => a.val ≤ u) (fun u => firstUpper t a.val u * secondUpper t u) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, card_upper1, card_upper2]
  exact sum_up a (fun u => firstUpper t a.val u * secondUpper t u)

private theorem card_upper {t : ℕ} (c : Fin t) :
    Fintype.card (Upper c) = upperCount t c.val := by
  unfold Upper upperCount
  rw [Fintype.card_sigma]
  simp_rw [card_upper_for_a]
  exact sum_up c (fun a =>
    sumIf t (fun u => a ≤ u) (fun u => firstUpper t a u * secondUpper t u))

theorem cpp_eq_evalCpp (t : ℕ) : cpp t = evalCpp t := by
  unfold evalCpp
  rw [cpp_packed]
  change Fintype.card (Σ c : Fin t, Down c × Lower c × Upper c) = _
  rw [Fintype.card_sigma]
  calc
    _ = ∑ c : Fin t, (sumIf t (fun i => i ≤ c.val) fun _ => 1) *
        (lowerCount t c.val * upperCount t c.val) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Fintype.card_prod, Fintype.card_prod, card_down, card_lower, card_upper]
    _ = _ := sum_fin_eq_runSum t
      (fun c => (sumIf t (fun i => i ≤ c) fun _ => 1) * (lowerCount t c * upperCount t c))

/-- A literal decreasing, unpinned filling in the convention of Morales's
Conjecture 4: the last row is shifted right and placed above the first. -/
abbrev sourceValid {t : ℕ} (x : Fin 13 → Fin t) : Prop := valid (fun i => (x i).rev)

theorem sourceValid_iff {t : ℕ} (x : Fin 13 → Fin t) :
    sourceValid x ↔ ∀ i j, cellEdge (cell i) (cell j) → x j ≤ x i := by
  change valid (fun i => (x i).rev) ↔ _
  rw [valid_iff_geometric]
  simp only [Fin.rev_le_rev]

abbrev SourceFilling (t : ℕ) := {x : Fin 13 → Fin t // sourceValid x}

def sourceEquiv (t : ℕ) : SourceFilling t ≃ Filling t where
  toFun x := ⟨fun i => (x.val i).rev, x.property⟩
  invFun x := ⟨fun i => (x.val i).rev, by
    change valid (fun i => (x.val i).rev.rev)
    simpa only [Fin.rev_rev] using x.property⟩
  left_inv := by intro x; apply Subtype.ext; funext i; simp only [Fin.rev_rev]
  right_inv := by intro x; apply Subtype.ext; funext i; simp only [Fin.rev_rev]

noncomputable def sourceCpp (t : ℕ) := Fintype.card (SourceFilling t)

theorem sourceCpp_eq_cpp (t : ℕ) : sourceCpp t = cpp t := Fintype.card_congr (sourceEquiv t)


/-- Literal sample count table, with zero outside the 14 certified nodes. -/
def sampleValue : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 99
  | 3 => 2559
  | 4 => 33041
  | 5 => 275160
  | 6 => 1687503
  | 7 => 8248254
  | 8 => 33826449
  | 9 => 120595278
  | 10 => 383436376
  | 11 => 1108248906
  | 12 => 2954764590
  | 13 => 7350892820
  | _ => 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem exact_samples : ∀ n : Fin 14, evalCpp n.val = sampleValue n.val := by
  decide +kernel

theorem cpp_exact_samples (n : ℕ) (hn : n < 14) : cpp n = sampleValue n := by
  rw [cpp_eq_evalCpp]
  exact exact_samples ⟨n,hn⟩

end Conjectures.FMPCylindric

/-! ## New for this port: the order-polynomial decomposition, the bridge to the
platform's `fillCount`, and the explicit polynomial. -/

namespace FMPPort

open Finset Polynomial

section OrderPoly

variable {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]

/-- Maps `α → Fin t` that are antitone along `R`. -/
abbrev MonoMaps (t : ℕ) := {f : α → Fin t // ∀ u v, R u v → f v ≤ f u}

/-- Surjective maps `α → Fin k` that are antitone along `R`. -/
abbrev SurjMaps (k : ℕ) := {g : α → Fin k // (∀ u v, R u v → g v ≤ g u) ∧ Function.Surjective g}

/-- The maps with a prescribed image `S` correspond to the surjections onto `Fin S.card`. -/
noncomputable def fiberEquiv (t : ℕ) (S : Finset (Fin t)) :
    {f : MonoMaps R t // univ.image f.1 = S} ≃ SurjMaps R S.card where
  toFun f := ⟨fun a => (S.orderIsoOfFin rfl).symm
      ⟨f.1.1 a, by
        have hm := mem_image_of_mem f.1.1 (mem_univ a); rwa [f.2] at hm⟩, by
    refine ⟨fun u v huv => ?_, fun i => ?_⟩
    · rw [OrderIso.le_iff_le, Subtype.mk_le_mk]
      exact f.1.2 u v huv
    · have hi : ((S.orderIsoOfFin rfl i : {x // x ∈ S}) : Fin t) ∈ univ.image f.1.1 := by
        rw [f.2]; exact (S.orderIsoOfFin rfl i).2
      obtain ⟨a, -, ha⟩ := mem_image.mp hi
      refine ⟨a, ?_⟩
      apply (S.orderIsoOfFin rfl).injective
      rw [OrderIso.apply_symm_apply]
      exact Subtype.ext ha⟩
  invFun g := ⟨⟨fun a => S.orderEmbOfFin rfl (g.1 a), fun u v huv =>
      (S.orderEmbOfFin rfl).le_iff_le.mpr (g.2.1 u v huv)⟩, by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact orderEmbOfFin_mem S rfl _
    · intro hx
      have hr : x ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hr
      obtain ⟨a, ha⟩ := g.2.2 i
      exact ⟨a, by rw [ha]⟩⟩
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext; funext a
    simp only [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  right_inv g := by
    apply Subtype.ext; funext a
    apply (S.orderIsoOfFin rfl).injective
    rw [OrderIso.apply_symm_apply]
    apply Subtype.ext
    simp only [coe_orderIsoOfFin_apply]

theorem surjMaps_card_eq_zero {k : ℕ} (hk : Fintype.card α < k) :
    Nat.card (SurjMaps R k) = 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  refine ⟨fun g => ?_⟩
  have := Fintype.card_le_of_surjective _ g.2.2
  simp at this
  omega

/-- The order-polynomial decomposition by the size of the image. -/
theorem card_monoMaps (t : ℕ) :
    Nat.card (MonoMaps R t) = ∑ k ∈ range (Fintype.card α + 1),
      t.choose k * Nat.card (SurjMaps R k) := by
  classical
  simp only [Nat.card_eq_fintype_card]
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun f : MonoMaps R t => univ.image f.1)),
    Fintype.card_sigma]
  simp_rw [Fintype.card_congr (fiberEquiv R t _)]
  rw [← powerset_univ, sum_powerset_apply_card (f := fun k => Fintype.card (SurjMaps R k)),
    card_univ, Fintype.card_fin]
  simp only [smul_eq_mul]
  -- both sides agree with the sum over `range (t + card α + 1)`
  have hL : ∑ m ∈ range (t + 1), t.choose m * Fintype.card (SurjMaps R m) =
      ∑ m ∈ range (t + Fintype.card α + 1), t.choose m * Fintype.card (SurjMaps R m) := by
    apply sum_subset
    · intro m hm; simp only [mem_range] at hm ⊢; omega
    · intro m _ hm
      simp only [mem_range, not_lt] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have hR : ∑ m ∈ range (Fintype.card α + 1), t.choose m * Fintype.card (SurjMaps R m) =
      ∑ m ∈ range (t + Fintype.card α + 1), t.choose m * Fintype.card (SurjMaps R m) := by
    apply sum_subset
    · intro m hm; simp only [mem_range] at hm ⊢; omega
    · intro m _ hm
      simp only [mem_range, not_lt] at hm
      rw [← Nat.card_eq_fintype_card, surjMaps_card_eq_zero R (by omega), mul_zero]
  rw [hL, hR]

end OrderPoly

/-- The polynomial `X choose k` over `ℚ`. -/
noncomputable def binomPoly (k : ℕ) : ℚ[X] := descPochhammer ℚ k * C ((k.factorial : ℚ)⁻¹)

theorem binomPoly_eval (k t : ℕ) : (binomPoly k).eval (t : ℚ) = (t.choose k : ℚ) := by
  rw [binomPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem descPochhammer_coeff_zero (k : ℕ) : (descPochhammer ℚ (k+1)).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, descPochhammer_eval_zero]
  simp

theorem descPochhammer_coeff_one (k : ℕ) :
    (descPochhammer ℚ (k+1)).coeff 1 = (-1)^k * (k.factorial : ℚ) := by
  induction k with
  | zero => simp [descPochhammer_one]
  | succ k ih =>
    rw [descPochhammer_succ_right, show ((k+1 : ℕ) : ℚ[X]) = C ((k+1 : ℕ) : ℚ) by simp,
      coeff_mul_X_sub_C, descPochhammer_coeff_zero, ih, Nat.factorial_succ]
    push_cast
    ring

theorem binomPoly_coeff_one (k : ℕ) :
    (binomPoly (k+1)).coeff 1 = (-1)^k / ((k+1 : ℕ) : ℚ) := by
  rw [binomPoly, coeff_mul_C, descPochhammer_coeff_one, Nat.factorial_succ]
  push_cast
  field_simp

end FMPPort

open Conjectures.FMPCylindric FMPPort Prove2MeFMPCylindricOrderPolynomials

/-- The edge relation of the 13 cells, oriented as in the platform's `Step`. -/
abbrev Rel13 (i j : Fin 13) : Prop := cellEdge (cell i) (cell j)

theorem cpp_eq_monoMaps (t : ℕ) : cpp t = Nat.card (MonoMaps Rel13 t) := by
  rw [← sourceCpp_eq_cpp, sourceCpp, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => sourceValid_iff x))

theorem solve_values (s : ℕ → ℕ)
    (e : ∀ n < 14, sampleValue n = ∑ k ∈ Finset.range 14, n.choose k * s k) :
    s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 97 ∧ s 3 = 2265 ∧ s 4 = 23395 ∧ s 5 = 134560 ∧ s 6 = 482457 ∧ s 7 = 1145151 ∧ s 8 = 1853871 ∧ s 9 = 2062524 ∧ s 10 = 1554606 ∧ s 11 = 759600 ∧ s 12 = 217350 ∧ s 13 = 27675 := by
  have s0 : s 0 = 0 := by
    have h : sampleValue 0 = 1 * s 0 + 0 * s 1 + 0 * s 2 + 0 * s 3 + 0 * s 4 + 0 * s 5 + 0 * s 6 + 0 * s 7 + 0 * s 8 + 0 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 0 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 0 = 0 from rfl] at h
    omega
  have s1 : s 1 = 1 := by
    have h : sampleValue 1 = 1 * s 0 + 1 * s 1 + 0 * s 2 + 0 * s 3 + 0 * s 4 + 0 * s 5 + 0 * s 6 + 0 * s 7 + 0 * s 8 + 0 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 1 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 1 = 1 from rfl, s0] at h
    omega
  have s2 : s 2 = 97 := by
    have h : sampleValue 2 = 1 * s 0 + 2 * s 1 + 1 * s 2 + 0 * s 3 + 0 * s 4 + 0 * s 5 + 0 * s 6 + 0 * s 7 + 0 * s 8 + 0 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 2 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 2 = 99 from rfl, s0, s1] at h
    omega
  have s3 : s 3 = 2265 := by
    have h : sampleValue 3 = 1 * s 0 + 3 * s 1 + 3 * s 2 + 1 * s 3 + 0 * s 4 + 0 * s 5 + 0 * s 6 + 0 * s 7 + 0 * s 8 + 0 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 3 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 3 = 2559 from rfl, s0, s1, s2] at h
    omega
  have s4 : s 4 = 23395 := by
    have h : sampleValue 4 = 1 * s 0 + 4 * s 1 + 6 * s 2 + 4 * s 3 + 1 * s 4 + 0 * s 5 + 0 * s 6 + 0 * s 7 + 0 * s 8 + 0 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 4 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 4 = 33041 from rfl, s0, s1, s2, s3] at h
    omega
  have s5 : s 5 = 134560 := by
    have h : sampleValue 5 = 1 * s 0 + 5 * s 1 + 10 * s 2 + 10 * s 3 + 5 * s 4 + 1 * s 5 + 0 * s 6 + 0 * s 7 + 0 * s 8 + 0 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 5 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 5 = 275160 from rfl, s0, s1, s2, s3, s4] at h
    omega
  have s6 : s 6 = 482457 := by
    have h : sampleValue 6 = 1 * s 0 + 6 * s 1 + 15 * s 2 + 20 * s 3 + 15 * s 4 + 6 * s 5 + 1 * s 6 + 0 * s 7 + 0 * s 8 + 0 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 6 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 6 = 1687503 from rfl, s0, s1, s2, s3, s4, s5] at h
    omega
  have s7 : s 7 = 1145151 := by
    have h : sampleValue 7 = 1 * s 0 + 7 * s 1 + 21 * s 2 + 35 * s 3 + 35 * s 4 + 21 * s 5 + 7 * s 6 + 1 * s 7 + 0 * s 8 + 0 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 7 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 7 = 8248254 from rfl, s0, s1, s2, s3, s4, s5, s6] at h
    omega
  have s8 : s 8 = 1853871 := by
    have h : sampleValue 8 = 1 * s 0 + 8 * s 1 + 28 * s 2 + 56 * s 3 + 70 * s 4 + 56 * s 5 + 28 * s 6 + 8 * s 7 + 1 * s 8 + 0 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 8 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 8 = 33826449 from rfl, s0, s1, s2, s3, s4, s5, s6, s7] at h
    omega
  have s9 : s 9 = 2062524 := by
    have h : sampleValue 9 = 1 * s 0 + 9 * s 1 + 36 * s 2 + 84 * s 3 + 126 * s 4 + 126 * s 5 + 84 * s 6 + 36 * s 7 + 9 * s 8 + 1 * s 9 + 0 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 9 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 9 = 120595278 from rfl, s0, s1, s2, s3, s4, s5, s6, s7, s8] at h
    omega
  have s10 : s 10 = 1554606 := by
    have h : sampleValue 10 = 1 * s 0 + 10 * s 1 + 45 * s 2 + 120 * s 3 + 210 * s 4 + 252 * s 5 + 210 * s 6 + 120 * s 7 + 45 * s 8 + 10 * s 9 + 1 * s 10 + 0 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 10 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 10 = 383436376 from rfl, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9] at h
    omega
  have s11 : s 11 = 759600 := by
    have h : sampleValue 11 = 1 * s 0 + 11 * s 1 + 55 * s 2 + 165 * s 3 + 330 * s 4 + 462 * s 5 + 462 * s 6 + 330 * s 7 + 165 * s 8 + 55 * s 9 + 11 * s 10 + 1 * s 11 + 0 * s 12 + 0 * s 13 := by
      refine (e 11 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 11 = 1108248906 from rfl, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10] at h
    omega
  have s12 : s 12 = 217350 := by
    have h : sampleValue 12 = 1 * s 0 + 12 * s 1 + 66 * s 2 + 220 * s 3 + 495 * s 4 + 792 * s 5 + 924 * s 6 + 792 * s 7 + 495 * s 8 + 220 * s 9 + 66 * s 10 + 12 * s 11 + 1 * s 12 + 0 * s 13 := by
      refine (e 12 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 12 = 2954764590 from rfl, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11] at h
    omega
  have s13 : s 13 = 27675 := by
    have h : sampleValue 13 = 1 * s 0 + 13 * s 1 + 78 * s 2 + 286 * s 3 + 715 * s 4 + 1287 * s 5 + 1716 * s 6 + 1716 * s 7 + 1287 * s 8 + 715 * s 9 + 286 * s 10 + 78 * s 11 + 13 * s 12 + 1 * s 13 := by
      refine (e 13 (by norm_num)).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rfl
    rw [show sampleValue 13 = 7350892820 from rfl, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12] at h
    omega
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩

noncomputable def sCount (k : ℕ) : ℕ := Nat.card (SurjMaps Rel13 k)

theorem cpp_eq_sum (t : ℕ) : cpp t = ∑ k ∈ Finset.range 14, t.choose k * sCount k := by
  have h := card_monoMaps Rel13 t
  rw [Fintype.card_fin] at h
  rw [cpp_eq_monoMaps]
  exact h

theorem sCount_values :
    sCount 0 = 0 ∧ sCount 1 = 1 ∧ sCount 2 = 97 ∧ sCount 3 = 2265 ∧ sCount 4 = 23395 ∧ sCount 5 = 134560 ∧ sCount 6 = 482457 ∧ sCount 7 = 1145151 ∧ sCount 8 = 1853871 ∧ sCount 9 = 2062524 ∧ sCount 10 = 1554606 ∧ sCount 11 = 759600 ∧ sCount 12 = 217350 ∧ sCount 13 = 27675 :=
  solve_values sCount fun n hn => by rw [← cpp_eq_sum, cpp_exact_samples n hn]

theorem fmp_coeff_value :
    ∑ k ∈ Finset.range 13, (sCount (k+1) : ℚ) * ((-1)^k / ((k+1 : ℕ) : ℚ)) =
      -(1 : ℚ)/17160 := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := sCount_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  norm_num

/-! ### The platform's shape and the 13 cells -/

instance stepDecidable (S : Shape) : DecidableRel (Step S) := by
  intro u v; unfold Step; infer_instance

theorem cell_col_lt : ∀ i : Fin 13, (cell i).2 < columnBound exampleShape + 1 := by
  decide

theorem cell_mem_shape : ∀ i : Fin 13,
    exampleShape.inner ⟨(cell i).1.val, (cell i).1.isLt⟩ < (cell i).2 ∧
      (cell i).2 ≤ exampleShape.outer ⟨(cell i).1.val, (cell i).1.isLt⟩ := by
  decide

/-- The `i`-th of the 13 source cells as a cell of the platform's `exampleShape`. -/
def toCell (i : Fin 13) : Cell exampleShape :=
  ⟨(⟨(cell i).1.val, (cell i).1.isLt⟩, ⟨(cell i).2, cell_col_lt i⟩), cell_mem_shape i⟩

theorem card_cell : Fintype.card (Cell exampleShape) = 13 := by
  decide

theorem toCell_injective : Function.Injective toCell := by
  intro i j h
  apply cell_injective
  have h1 := congrArg (fun c : Cell exampleShape => c.val.1.val) h
  have h2 := congrArg (fun c : Cell exampleShape => c.val.2.val) h
  simp only [toCell] at h1 h2
  exact Prod.ext (Fin.ext h1) h2

noncomputable def cellEquiv : Fin 13 ≃ Cell exampleShape :=
  Equiv.ofBijective toCell
    ((Fintype.bijective_iff_injective_and_card toCell).mpr
      ⟨toCell_injective, by rw [card_cell, Fintype.card_fin]⟩)

theorem step_iff : ∀ i j : Fin 13, Step exampleShape (toCell i) (toCell j) ↔ Rel13 i j := by
  decide

theorem fillCount_eq_cpp (t : ℕ) : fillCount exampleShape t = cpp t := by
  classical
  rw [cpp_eq_monoMaps, fillCount, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    (Equiv.subtypeEquiv (cellEquiv.arrowCongr (Equiv.refl (Fin t))).symm ?_)
  intro f
  simp only [Set.mem_ofPred_eq, Equiv.arrowCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
    Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  constructor
  · intro hf i j hij
    exact hf _ _ ((step_iff i j).mpr hij)
  · intro hf u v huv
    obtain ⟨i, rfl⟩ := cellEquiv.surjective u
    obtain ⟨j, rfl⟩ := cellEquiv.surjective v
    exact hf i j ((step_iff i j).mp huv)

/-- A strictly increasing potential along `Step`. -/
def potential (c : Cell exampleShape) : ℕ := 5 * c.val.2.val + c.val.1.val

theorem potential_step (u v : Cell exampleShape) (h : Step exampleShape u v) :
    potential u < potential v := by
  have hu : u.val.1.val < 5 := u.val.1.isLt
  unfold Step at h
  unfold potential
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h1]; omega
  · rw [h2]; omega
  · change u.val.1.val + 1 = 5 at h1
    change v.val.2.val = u.val.2.val + 6 at h3
    omega

theorem exampleShape_acyclic : Acyclic exampleShape := by
  rintro ⟨d, hd, w, hw, hstep⟩
  have key : ∀ i (hi : i ≤ d), potential (w 0) + i ≤ potential (w ⟨i, by omega⟩) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := potential_step _ _ (hstep ⟨i, by omega⟩)
      have e1 : (⟨i, by omega⟩ : Fin (d+1)) = (⟨i, by omega⟩ : Fin d).castSucc := rfl
      have e2 : (⟨i+1, by omega⟩ : Fin (d+1)) = (⟨i, by omega⟩ : Fin d).succ := rfl
      rw [e1] at h1
      rw [e2]
      omega
  have := key d le_rfl
  have e : (⟨d, by omega⟩ : Fin (d+1)) = Fin.last d := rfl
  rw [e, ← hw] at this
  omega

theorem exampleShape_relaxed : Relaxed exampleShape := by
  refine ⟨⟨by decide, ?_, ?_, by decide⟩, ?_⟩
  · intro a b hab
    revert a b
    decide
  · intro a b hab
    revert a b
    decide
  · unfold Seam
    decide

/-- The explicit polynomial: `∑ₖ sₖ · (X choose k)`. -/
noncomputable def fmpPoly : Polynomial ℚ :=
  ∑ k ∈ Finset.range 14, Polynomial.C (sCount k : ℚ) * binomPoly k

theorem fmpPoly_counts : Counts exampleShape fmpPoly := by
  intro t _
  rw [fillCount_eq_cpp, cpp_eq_sum, fmpPoly, Polynomial.eval_finsetSum]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval]
  ring

theorem fmpPoly_coeff_one : fmpPoly.coeff 1 = -(1 : ℚ)/17160 := by
  rw [fmpPoly, Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  simp only [Polynomial.coeff_C_mul, binomPoly_coeff_one]
  rw [← fmp_coeff_value, sCount_values.1]
  simp

theorem solution :
    Relaxed exampleShape ∧ Acyclic exampleShape ∧ Fintype.card (Cell exampleShape)=13 ∧
    ∃ p : Polynomial ℚ, Counts exampleShape p ∧ p.coeff 1=-(1 : ℚ)/17160 :=
  ⟨exampleShape_relaxed, exampleShape_acyclic, card_cell, fmpPoly, fmpPoly_counts,
    fmpPoly_coeff_one⟩
