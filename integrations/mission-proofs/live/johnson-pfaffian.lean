import Mathlib
import Definitions.Def_Prove2MeJohnsonPfaffian

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b, the
30 modules in the import closure of lean/Conjectures/JohnsonPfaffian.lean (JohnsonPfaffian*,
GilmoreCrossingNesting and related files), curated by OpenAI Codex and Cinna Davis
(results/johnson-pfaffian, coordination issue #211). The conjecture is Conjecture 7.1 of W. Johnson, "Pfaffian Positivity
for Convex Kernels and Optimal Matching Bounds", arXiv:2610.24371v1. Used under the MIT License:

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

Changes for Prove2Me: imports removed and each module wrapped in a `section`; for Lean v4.33.1 /
Mathlib 0df444a3: `ite_eq_left`/`ite_eq_right`/`dite_eq_left` with a condition argument renamed
`if_pos`/`if_neg`/`dif_pos` (41 uses); a space inserted after `≤`/`<` before a letter (120 places);
in nine proofs `crosses` is unfolded after `split_ifs` rather than before (its decidability
instance hides the condition from `split_ifs` here); `List.Pairwise.getElem_inj` replaced by
`List.Nodup.getElem_inj_iff` (2), `Finset.prod_le_prod₀` by `Finset.prod_le_prod`, one
`simp only [AddMonoidAlgebra.coeff_add, ...]` by `rw [MvPolynomial.coeff_add]`, one `change` by
`show` with an explicit cast, the empty case of `labels_sum` closed explicitly, and two `convert`
tails also close instance goals by `rfl`. New for this port: the section `JPBridge` (the
platform's permutation Pfaffian of `kernel x f` equals the repository's `matchingPfaffian`) and the
final theorem `solution`. This file imports only `Mathlib` and
`Definitions.Def_Prove2MeJohnsonPfaffian`.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedVariables false

-- ===== from lean/Conjectures/JohnsonPfaffianFour.lean =====
section
open Set
namespace JohnsonPfaffian

theorem convex_four_point (g : ℝ → ℝ) (h : ConvexOn ℝ (Ioi 0) g)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    g (b+a) + g (b+c) ≤ g b + g (b+a+c) := by
  have hs : 0 < a+c := by positivity
  have hα : 0 ≤ a/(a+c) := by positivity
  have hβ : 0 ≤ c/(a+c) := by positivity
  have hab : a/(a+c)+c/(a+c)=1 := by field_simp
  have h1 := h.2 (show b ∈ Ioi 0 from hb) (show b+a+c ∈ Ioi 0 by change 0 < b+a+c; positivity) hβ hα (by linarith)
  have h2 := h.2 (show b ∈ Ioi 0 from hb) (show b+a+c ∈ Ioi 0 by change 0 < b+a+c; positivity) hα hβ hab
  simp only [smul_eq_mul] at h1 h2
  have he1 : c/(a+c)*b + a/(a+c)*(b+a+c) = b+a := by field_simp; ring
  have he2 : a/(a+c)*b + c/(a+c)*(b+a+c) = b+c := by field_simp; ring
  rw [he1] at h1
  rw [he2] at h2
  have he3 : c/(a+c)*g b + a/(a+c)*g (b+a+c) + (a/(a+c)*g b + c/(a+c)*g (b+a+c)) = g b + g (b+a+c) := by field_simp; ring
  linarith

theorem logconvex_crossing (f : ℝ → ℝ) (hf : ∀ x > 0, 0 < f x)
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    f (b+a)*f (b+c) ≤ f b*f (b+a+c) := by
  have h := convex_four_point (fun x => Real.log (f x)) hconv a b c ha hb hc
  have hh := Real.exp_le_exp.mpr h
  rw [Real.exp_add, Real.exp_add, Real.exp_log (hf _ (by positivity)), Real.exp_log (hf _ (by positivity)),
    Real.exp_log (hf _ hb), Real.exp_log (hf _ (by positivity))] at hh
  exact hh

theorem four_node_kernel (f : ℝ → ℝ) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let p := f a*f c - f (a+b)*f (b+c) + f (a+b+c)*f b
    f a*f c ≤ p ∧ f (a+b)*f (b+c) ≤ p ∧ f (a+b+c)*f b ≤ p := by
  dsimp
  have hcross := logconvex_crossing f hf hconv a b c ha hb hc
  have hleft : f (a+b) ≤ f a := hanti (show a ∈ Ioi 0 from ha) (show a+b ∈ Ioi 0 by change 0< a+b; positivity) (by linarith)
  have hright : f (b+c) ≤ f c := hanti (show c ∈ Ioi 0 from hc) (show b+c ∈ Ioi 0 by change 0< b+c; positivity) (by linarith)
  have hprod : f (a+b)*f (b+c) ≤ f a*f c := mul_le_mul hleft hright (hf _ (by positivity)).le (hf _ ha).le
  have hr : f (a+b)*f (b+c) ≤ f (a+b+c)*f b := by
    simpa [add_comm, add_left_comm, add_assoc, mul_comm] using hcross
  constructor <;> [linarith; constructor <;> linarith]

noncomputable def pfaffian4 (f : ℝ → ℝ) (x₁ x₂ x₃ x₄ : ℝ) : ℝ :=
  f (x₂-x₁)*f (x₄-x₃) - f (x₃-x₁)*f (x₄-x₂) + f (x₄-x₁)*f (x₃-x₂)

theorem four_node_source_conjecture (f : ℝ → ℝ) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (x₁ x₂ x₃ x₄ : ℝ) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) :
    f (x₂-x₁)*f (x₄-x₃) ≤ pfaffian4 f x₁ x₂ x₃ x₄ ∧
    f (x₃-x₁)*f (x₄-x₂) ≤ pfaffian4 f x₁ x₂ x₃ x₄ ∧
    f (x₄-x₁)*f (x₃-x₂) ≤ pfaffian4 f x₁ x₂ x₃ x₄ := by
  have hh := four_node_kernel f hf hanti hconv (x₂-x₁) (x₃-x₂) (x₄-x₃)
    (by linarith) (by linarith) (by linarith)
  have ha : (x₂-x₁)+(x₃-x₂)=x₃-x₁ := by ring
  have hb : (x₃-x₂)+(x₄-x₃)=x₄-x₂ := by ring
  have hc : (x₂-x₁)+(x₃-x₂)+(x₄-x₃)=x₄-x₁ := by ring
  have hd : (x₃-x₁)+(x₄-x₃)=x₄-x₁ := by ring
  simpa only [pfaffian4, ha, hb, hc, hd] using hh
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianUncross.lean =====
section
open Set
namespace JohnsonPfaffian

theorem kernel_uncrossing (f : ℝ → ℝ) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (x₁ x₂ x₃ x₄ : ℝ) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) :
    f (x₃-x₁)*f (x₄-x₂) ≤ f (x₂-x₁)*f (x₄-x₃) ∧
    f (x₃-x₁)*f (x₄-x₂) ≤ f (x₄-x₁)*f (x₃-x₂) := by
  have a : 0 < x₂-x₁ := by linarith
  have b : 0 < x₃-x₂ := by linarith
  have c : 0 < x₄-x₃ := by linarith
  have hleft : f (x₃-x₁) ≤ f (x₂-x₁) := hanti (show x₂-x₁ ∈ Ioi 0 from a) (show x₃-x₁ ∈ Ioi 0 by change 0< x₃-x₁; linarith) (by linarith)
  have hright : f (x₄-x₂) ≤ f (x₄-x₃) := hanti (show x₄-x₃ ∈ Ioi 0 from c) (show x₄-x₂ ∈ Ioi 0 by change 0< x₄-x₂; linarith) (by linarith)
  constructor
  · exact mul_le_mul hleft hright (hf _ (by linarith)).le (hf _ a).le
  · have hh := logconvex_crossing f hf hconv (x₂-x₁) (x₃-x₂) (x₄-x₃) a b c
    have h1 : (x₃-x₂)+(x₂-x₁)=x₃-x₁ := by ring
    have h2 : (x₃-x₂)+(x₄-x₃)=x₄-x₂ := by ring
    have h3 : (x₃-x₂)+(x₂-x₁)+(x₄-x₃)=x₄-x₁ := by ring
    have h4 : (x₃-x₁)+(x₄-x₃)=x₄-x₁ := by ring
    simpa only [h1,h2,h3,h4,mul_comm] using hh

theorem uncrossing_improves_matching (f : ℝ → ℝ) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (nodes : ℕ → ℝ) (hnodes : StrictMono nodes) (i j k l : ℕ)
    (hij : i< j) (hjk : j< k) (hkl : k< l) (W : ℝ) (hW : 0 ≤ W) :
    W*(f (nodes k-nodes i)*f (nodes l-nodes j)) ≤
      W*(f (nodes j-nodes i)*f (nodes l-nodes k)) ∧
    W*(f (nodes k-nodes i)*f (nodes l-nodes j)) ≤
      W*(f (nodes l-nodes i)*f (nodes k-nodes j)) ∧
    (j-i)+(l-k) < (k-i)+(l-j) := by
  have hh := kernel_uncrossing f hf hanti hconv (nodes i) (nodes j) (nodes k) (nodes l)
    (hnodes hij) (hnodes hjk) (hnodes hkl)
  exact ⟨mul_le_mul_of_nonneg_left hh.1 hW, mul_le_mul_of_nonneg_left hh.2 hW, by omega⟩
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianIntervals.lean =====
section
namespace JohnsonPfaffian

noncomputable def boundaries (I : Finset (ℕ × ℕ)) : Finset ℕ :=
  (I.image Prod.fst) ∪ (I.image (fun e => e.2+1))

theorem boundaries_card_le (I : Finset (ℕ × ℕ)) : (boundaries I).card ≤ 2*I.card := by
  unfold boundaries
  calc
    _ ≤ (I.image Prod.fst).card + (I.image (fun e => e.2+1)).card := Finset.card_union_le _ _
    _ ≤ I.card + I.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2*I.card := by omega

theorem covered_intervals_have_twins (n : ℕ) (I : Finset (ℕ × ℕ))
    (hn : 0 < n) (hcount : 2*I.card ≤ n)
    (hvalid : ∀ e ∈ I, e.1 ≤ e.2 ∧ e.2 < n)
    (hcover : ∀ v < n, ∃ e ∈ I, e.1 ≤ v ∧ v ≤ e.2) :
    ∃ v, v+1 < n ∧ ∀ e ∈ I, (e.1 ≤ v ∧ v ≤ e.2) ↔ (e.1 ≤ v+1 ∧ v+1 ≤ e.2) := by
  classical
  have h0 : 0 ∈ boundaries I := by
    obtain ⟨e, he, hl, hr⟩ := hcover 0 hn
    have : e.1 = 0 := by omega
    unfold boundaries
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨e,he,this⟩
  have hN : n ∈ boundaries I := by
    obtain ⟨e, he, hl, hr⟩ := hcover (n-1) (by omega)
    have hv := hvalid e he
    have : e.2+1 = n := by omega
    unfold boundaries
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨e,he,this⟩
  have hgap : ∃ g, 0 < g ∧ g < n ∧ g ∉ boundaries I := by
    by_contra hnone
    have hsubset : Finset.range (n+1) ⊆ boundaries I := by
      intro g hg
      have hg' : g < n+1 := Finset.mem_range.mp hg
      by_cases hg0 : g=0
      · simpa [hg0] using h0
      by_cases hgn : g=n
      · simpa [hgn] using hN
      by_contra hmem
      apply hnone
      exact ⟨g, by omega, by omega, hmem⟩
    have hcard := Finset.card_le_card hsubset
    have hbound := boundaries_card_le I
    simp only [Finset.card_range] at hcard
    omega
  obtain ⟨g, hg0, hgn, hg⟩ := hgap
  refine ⟨g-1, by omega, ?_⟩
  intro e he
  have hleft : e.1 ≠ g := by
    intro hh
    apply hg
    unfold boundaries
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨e,he,hh⟩
  have hright : e.2+1 ≠ g := by
    intro hh
    apply hg
    unfold boundaries
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨e,he,hh⟩
  omega
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianSummation.lean =====
section
namespace JohnsonPfaffian

theorem summation_by_parts (a z : ℕ → ℝ) : ∀ n,
    (∑ j ∈ Finset.range (n+1), a j*(z (j+1)-z j)) =
      a n*z (n+1)-a 0*z 0 + ∑ j ∈ Finset.range n, (a j-a (j+1))*z (j+1) := by
  intro n
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem nonnegative_prefix_expansion (a z : ℕ → ℝ) (n : ℕ)
    (hz0 : z 0 = 0) (ha : 0 ≤ a n)
    (hz : ∀ j ≤ n+1, 0 ≤ z j)
    (hmono : ∀ j < n, a (j+1) ≤ a j) :
    0 ≤ ∑ j ∈ Finset.range (n+1), a j*(z (j+1)-z j) := by
  rw [summation_by_parts, hz0]
  have hsum : 0 ≤ ∑ j ∈ Finset.range n, (a j-a (j+1))*z (j+1) := by
    apply Finset.sum_nonneg
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact mul_nonneg (sub_nonneg.mpr (hmono j hj')) (hz (j+1) (by omega))
  have hp := mul_nonneg ha (hz (n+1) le_rfl)
  nlinarith

theorem endpoint_from_nonnegative_prefixes (a z : ℕ → ℝ) (n : ℕ) (pf endpoint : ℝ)
    (hz0 : z 0 = 0) (ha : 0 ≤ a n)
    (hz : ∀ j ≤ n+1, 0 ≤ z j)
    (hmono : ∀ j < n, a (j+1) ≤ a j)
    (hexp : pf-endpoint = ∑ j ∈ Finset.range (n+1), a j*(z (j+1)-z j)) :
    endpoint ≤ pf := by
  have hh := nonnegative_prefix_expansion a z n hz0 ha hz hmono
  linarith
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianTelescoping.lean =====
section
namespace JohnsonPfaffian

def intervalCoefficient (F : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  F (a+1) b - F a b - F (a+1) (b+1) + F a (b+1)

theorem interval_row_telescope (F : ℕ → ℕ → ℝ) (a j : ℕ) : ∀ m,
    (∑ k ∈ Finset.range m, intervalCoefficient F a (j+k)) =
      F (a+1) j-F a j-F (a+1) (j+m)+F a (j+m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    unfold intervalCoefficient
    have he : j+(m+1)=j+m+1 := by omega
    rw [he]
    ring

theorem interval_telescope (F : ℕ → ℕ → ℝ) (j m : ℕ) : ∀ i,
    (∑ a ∈ Finset.range i, ∑ k ∈ Finset.range m, intervalCoefficient F a (j+k)) =
      F i j-F 0 j-F i (j+m)+F 0 (j+m) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, interval_row_telescope]
    ring

theorem logconvex_interval_coefficient_nonnegative (f : ℝ → ℝ)
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (f x)))
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ Real.log (f b) - Real.log (f (b+a)) - Real.log (f (b+c)) + Real.log (f (b+a+c)) := by
  have hh := convex_four_point (fun x => Real.log (f x)) hconv a b c ha hb hc
  linarith

theorem interval_product_representation (F : ℕ → ℕ → ℝ) (i j m : ℕ)
    (h0 : F 0 j = 0) (hN : F i (j+m) = 0) (h00 : F 0 (j+m) = 0) :
    Real.exp (F i j) = ∏ a ∈ Finset.range i, ∏ k ∈ Finset.range m, Real.exp (intervalCoefficient F a (j+k)) := by
  have ht := interval_telescope F j m i
  rw [h0,hN,h00] at ht
  have he : F i j = ∑ a ∈ Finset.range i, ∑ k ∈ Finset.range m, intervalCoefficient F a (j+k) := by linarith
  rw [he]
  simp only [Real.exp_sum]

theorem interval_factor_at_least_one (F : ℕ → ℕ → ℝ) (a b : ℕ)
    (h : 0 ≤ intervalCoefficient F a b) : 1 ≤ Real.exp (intervalCoefficient F a b) := by
  exact Real.one_le_exp h

theorem log_boundary_coefficient_nonnegative (f : ℝ → ℝ) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Set.Ioi 0)) (d D : ℝ) (hd : 0 < d) (hD : 0 < D) (h : d ≤ D) :
    0 ≤ Real.log (f d)-Real.log (f D) := by
  have hm : f D ≤ f d := hanti hd hD h
  exact sub_nonneg.mpr (Real.log_le_log (hf D hD) hm)

theorem source_kernel_interval_product (f : ℝ → ℝ) (d D : ℝ)
    (hd : 0 < f d) (hD : 0 < f D) (F : ℕ → ℕ → ℝ) (i j m : ℕ)
    (hval : F i j = Real.log (f d)-Real.log (f D))
    (h0 : F 0 j = 0) (hN : F i (j+m) = 0) (h00 : F 0 (j+m) = 0) :
    f d = f D * ∏ a ∈ Finset.range i, ∏ k ∈ Finset.range m, Real.exp (intervalCoefficient F a (j+k)) := by
  have hp := interval_product_representation F i j m h0 hN h00
  rw [hval, Real.exp_sub, Real.exp_log hd, Real.exp_log hD] at hp
  rw [← hp]
  field_simp
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianSource.lean =====
section
open Set
namespace JohnsonPfaffian

noncomputable def sourceLogMatrix (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n a b : ℕ) : ℝ :=
  if a=0 ∨ b=n then 0 else Real.log (f (nodes b-nodes (a-1))) - Real.log (f (nodes (n-1)-nodes 0))

theorem source_interior_coefficient_nonnegative (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n a b : ℕ)
    (hnodes : StrictMono nodes)
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (ha : 0 < a) (hab : a < b) (hb : b+1 < n) :
    0 ≤ intervalCoefficient (sourceLogMatrix f nodes n) a b := by
  have hA : 0 < nodes a-nodes (a-1) := sub_pos.mpr (hnodes (by omega))
  have hB : 0 < nodes b-nodes a := sub_pos.mpr (hnodes hab)
  have hC : 0 < nodes (b+1)-nodes b := sub_pos.mpr (hnodes (by omega))
  have hh := logconvex_interval_coefficient_nonnegative f hconv
    (nodes a-nodes (a-1)) (nodes b-nodes a) (nodes (b+1)-nodes b) hA hB hC
  have h1 : (nodes b-nodes a)+(nodes a-nodes (a-1))=nodes b-nodes (a-1) := by ring
  have h2 : (nodes b-nodes a)+(nodes (b+1)-nodes b)=nodes (b+1)-nodes a := by ring
  simp only [h1,h2] at hh
  unfold intervalCoefficient sourceLogMatrix
  simp only [show a+1 ≠ 0 by omega, show a ≠ 0 by omega, show b ≠ n by omega,
    show b+1 ≠ n by omega, false_or, ite_false, Nat.add_sub_cancel]
  have h4 : nodes b-nodes (a-1)+(nodes (b+1)-nodes b)=nodes (b+1)-nodes (a-1) := by ring
  rw [h4] at hh
  linarith

theorem source_left_coefficient_nonnegative (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n b : ℕ)
    (hnodes : StrictMono nodes) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0)) (hb0 : 0 < b) (hb : b+1 < n) :
    0 ≤ intervalCoefficient (sourceLogMatrix f nodes n) 0 b := by
  have hd : 0 < nodes b-nodes 0 := sub_pos.mpr (hnodes hb0)
  have hD : 0 < nodes (b+1)-nodes 0 := sub_pos.mpr (hnodes (by omega))
  have hle : nodes b-nodes 0 ≤ nodes (b+1)-nodes 0 := by have hh := hnodes (show b< b+1 by omega); linarith
  have hh := log_boundary_coefficient_nonnegative f hf hanti (nodes b-nodes 0) (nodes (b+1)-nodes 0) hd hD hle
  unfold intervalCoefficient sourceLogMatrix
  simp only [show (0:ℕ)+1 ≠ 0 by omega, show b ≠ n by omega, show b+1 ≠ n by omega,
    false_or, true_or, ite_false, ite_true, Nat.add_sub_cancel]
  linarith

theorem source_right_coefficient_nonnegative (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n a b : ℕ)
    (hnodes : StrictMono nodes) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0)) (ha : 0 < a) (hab : a < b) (hb : b+1 = n) :
    0 ≤ intervalCoefficient (sourceLogMatrix f nodes n) a b := by
  have hd : 0 < nodes b-nodes a := sub_pos.mpr (hnodes hab)
  have hD : 0 < nodes b-nodes (a-1) := sub_pos.mpr (hnodes (by omega))
  have hle : nodes b-nodes a ≤ nodes b-nodes (a-1) := by have hh := hnodes (show a-1< a by omega); linarith
  have hh := log_boundary_coefficient_nonnegative f hf hanti (nodes b-nodes a) (nodes b-nodes (a-1)) hd hD hle
  unfold intervalCoefficient sourceLogMatrix
  simp only [show a+1 ≠ 0 by omega, show a ≠ 0 by omega, show b ≠ n by omega,
    hb, false_or, or_true, ite_false, ite_true, Nat.add_sub_cancel]
  linarith

theorem source_corner_coefficient_zero (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n b : ℕ)
    (hb : b+1 = n) : intervalCoefficient (sourceLogMatrix f nodes n) 0 b = 0 := by
  unfold intervalCoefficient sourceLogMatrix
  have hbn : b ≠ n := by omega
  have hlast : n-1=b := by omega
  simp [hb,hbn,hlast]

theorem source_all_coefficients_nonnegative (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n a b : ℕ)
    (hnodes : StrictMono nodes) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hab : a < b) (hb : b < n) :
    0 ≤ intervalCoefficient (sourceLogMatrix f nodes n) a b := by
  by_cases ha : a=0
  · subst a
    by_cases hlast : b+1=n
    · rw [source_corner_coefficient_zero f nodes n b hlast]
    · exact source_left_coefficient_nonnegative f nodes n b hnodes hf hanti (by omega) (by omega)
  · by_cases hlast : b+1=n
    · exact source_right_coefficient_nonnegative f nodes n a b hnodes hf hanti (by omega) hab hlast
    · exact source_interior_coefficient_nonnegative f nodes n a b hnodes hconv (by omega) hab (by omega)

theorem source_kernel_all_interval_factors (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n i j : ℕ)
    (hnodes : StrictMono nodes) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hn : 2 ≤ n) (hi : 0 < i) (hij : i ≤ j) (hj : j< n) :
    f (nodes j-nodes (i-1)) = f (nodes (n-1)-nodes 0) *
      ∏ a ∈ Finset.range i, ∏ k ∈ Finset.range (n-j),
        Real.exp (intervalCoefficient (sourceLogMatrix f nodes n) a (j+k)) ∧
    (∀ a < i, ∀ k < n-j, 1 ≤ Real.exp (intervalCoefficient (sourceLogMatrix f nodes n) a (j+k))) := by
  have hd : 0 < nodes j-nodes (i-1) := sub_pos.mpr (hnodes (by omega))
  have hD : 0 < nodes (n-1)-nodes 0 := sub_pos.mpr (hnodes (by omega))
  have hsum : j+(n-j)=n := by omega
  have hval : sourceLogMatrix f nodes n i j =
      Real.log (f (nodes j-nodes (i-1)))-Real.log (f (nodes (n-1)-nodes 0)) := by
    simp [sourceLogMatrix, show i ≠ 0 by omega, show j ≠ n by omega]
  have h0 : sourceLogMatrix f nodes n 0 j = 0 := by simp [sourceLogMatrix]
  have hN : sourceLogMatrix f nodes n i (j+(n-j)) = 0 := by simp [sourceLogMatrix,hsum]
  have h00 : sourceLogMatrix f nodes n 0 (j+(n-j)) = 0 := by simp [sourceLogMatrix]
  constructor
  · exact source_kernel_interval_product f _ _ (hf _ hd) (hf _ hD) _ i j (n-j) hval h0 hN h00
  · intro a ha k hk
    apply interval_factor_at_least_one
    exact source_all_coefficients_nonnegative f nodes n a (j+k) hnodes hf hanti hconv (by omega) (by omega)
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianProduct.lean =====
section
namespace JohnsonPfaffian

noncomputable def pairIndicator {α : Type*} [DecidableEq α] (S : Finset α) (x y : α) : ℝ :=
  if x ∈ S ∧ y ∈ S then 1 else 0

theorem product_intersection_expansion {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (T : Finset ι) (S : ι → Finset α) (t : ι → ℝ) (x y : α) :
    (∏ q ∈ T, if x ∈ S q ∧ y ∈ S q then t q else 1) =
      ∑ K ∈ T.powerset, (∏ q ∈ K, (t q-1)) *
        (if ∀ q ∈ K, x ∈ S q ∧ y ∈ S q then 1 else 0) := by
  classical
  have hf (q : ι) : (if x ∈ S q ∧ y ∈ S q then t q else 1) =
      1 + ((t q-1)*pairIndicator (S q) x y) := by
    by_cases h : x ∈ S q ∧ y ∈ S q <;> simp [pairIndicator,h]
  calc
    _ = ∏ q ∈ T, (1 + ((t q-1)*pairIndicator (S q) x y)) := by
      apply Finset.prod_congr rfl
      intro q hq
      exact hf q
    _ = ∑ K ∈ T.powerset, ∏ q ∈ K, (t q-1)*pairIndicator (S q) x y := Finset.prod_one_add T
    _ = _ := by
      apply Finset.sum_congr rfl
      intro K hK
      by_cases h : ∀ q ∈ K, x ∈ S q ∧ y ∈ S q
      · rw [if_pos h, mul_one]
        apply Finset.prod_congr rfl
        intro q hq
        simp [pairIndicator, h q hq]
      · have hn : ∃ q ∈ K, ¬(x ∈ S q ∧ y ∈ S q) := by
          by_contra hn
          apply h
          intro q hq
          by_contra hqbad
          exact hn ⟨q,hq,hqbad⟩
        obtain ⟨q,hq,hqbad⟩ := hn
        have hz : (∏ q ∈ K, (t q-1)*pairIndicator (S q) x y)=0 := by
          apply Finset.prod_eq_zero hq
          simp [pairIndicator,hqbad]
        simp [h,hz]

theorem intersection_is_interval {ι : Type*} (K : Finset ι) (S : ι → Finset ℕ)
    (hS : ∀ q ∈ K, ∀ x y z, x ≤ y → y ≤ z → x ∈ S q → z ∈ S q → y ∈ S q)
    (x y z : ℕ) (hxy : x≤ y) (hyz : y≤ z)
    (hx : ∀ q ∈ K, x ∈ S q) (hz : ∀ q ∈ K, z ∈ S q) :
    ∀ q ∈ K, y ∈ S q := by
  intro q hq
  exact hS q hq x y z hxy hyz (hx q hq) (hz q hq)

theorem intersection_coefficient_nonnegative {ι : Type*} (K : Finset ι) (t : ι → ℝ)
    (ht : ∀ q ∈ K, 1 ≤ t q) : 0 ≤ ∏ q ∈ K, (t q-1) := by
  apply Finset.prod_nonneg
  intro q hq
  exact sub_nonneg.mpr (ht q hq)

noncomputable def intervalFactor (t : ℝ) (u v : Bool) : ℝ := if u && v then t else 1
noncomputable def complementGauge (t : ℝ) (u : Bool) : ℝ := if u then Real.sqrt t else (Real.sqrt t)⁻¹

theorem complement_gauge (t : ℝ) (u v : Bool) (ht : 0 < t) :
    intervalFactor t u v = complementGauge t u * complementGauge t v * intervalFactor t (!u) (!v) := by
  have hs : (Real.sqrt t)^2 = t := Real.sq_sqrt ht.le
  have hn : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  cases u <;> cases v <;> simp [intervalFactor, complementGauge] <;> field_simp [hn] <;> nlinarith

theorem complementGauge_positive (t : ℝ) (u : Bool) (ht : 0 < t) : 0 < complementGauge t u := by
  cases u <;> simp [complementGauge] <;> positivity

theorem product_complement_gauge {ι : Type*} (T : Finset ι) (t : ι → ℝ) (u v : ι → Bool)
    (ht : ∀ q ∈ T, 0 < t q) :
    (∏ q ∈ T, intervalFactor (t q) (u q) (v q)) =
      (∏ q ∈ T, complementGauge (t q) (u q)) *
      (∏ q ∈ T, complementGauge (t q) (v q)) *
      (∏ q ∈ T, intervalFactor (t q) (!(u q)) (!(v q))) := by
  calc
    _ = ∏ q ∈ T, (complementGauge (t q) (u q) * complementGauge (t q) (v q) *
        intervalFactor (t q) (!(u q)) (!(v q))) := by
      apply Finset.prod_congr rfl
      intro q hq
      exact complement_gauge _ _ _ (ht q hq)
    _ = _ := by simp only [Finset.prod_mul_distrib]
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianScaling.lean =====
section
namespace JohnsonPfaffian

def endpoints (M : List (ℕ × ℕ)) : List ℕ := M.flatMap (fun e => [e.1,e.2])
def edgeProduct {R : Type*} [CommSemiring R] (w : ℕ → ℕ → R) (M : List (ℕ × ℕ)) : R :=
  (M.map (fun e => w e.1 e.2)).prod

theorem diagonal_matching_scale {R : Type*} [CommSemiring R]
    (d : ℕ → R) (w : ℕ → ℕ → R) (M : List (ℕ × ℕ)) :
    edgeProduct (fun i j => d i*d j*w i j) M =
      ((endpoints M).map d).prod * edgeProduct w M := by
  induction M with
  | nil => simp [edgeProduct,endpoints]
  | cons e M ih =>
    simp only [edgeProduct,endpoints,List.map_cons,List.prod_cons,List.flatMap_cons,List.map_append,
      List.prod_append,List.map_nil,List.prod_nil,mul_one] at *
    rw [ih]
    ring

theorem diagonal_matching_scale_on_vertices {R : Type*} [CommSemiring R]
    (d : ℕ → R) (w : ℕ → ℕ → R) (M : List (ℕ × ℕ)) (V : List ℕ)
    (hM : (endpoints M).Perm V) :
    edgeProduct (fun i j => d i*d j*w i j) M = (V.map d).prod * edgeProduct w M := by
  rw [diagonal_matching_scale, (hM.map d).prod_eq]

theorem diagonal_signed_matching_sum_scale {R : Type*} [CommSemiring R]
    (d : ℕ → R) (w : ℕ → ℕ → R) (sign : List (ℕ × ℕ) → R)
    (𝓜 : Finset (List (ℕ × ℕ))) (V : List ℕ)
    (hM : ∀ M ∈ 𝓜, (endpoints M).Perm V) :
    (∑ M ∈ 𝓜, sign M * edgeProduct (fun i j => d i*d j*w i j) M) =
      (V.map d).prod * ∑ M ∈ 𝓜, sign M * edgeProduct w M := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hmem
  rw [diagonal_matching_scale_on_vertices d w M V (hM M hmem)]
  ring
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/GilmoreCrossingNesting.lean =====
section
namespace GilmoreCrossingNesting

open Finset

variable {R : Type*} [CommSemiring R]

def quantum (r s : R) (h : ℕ) : R :=
  ∑ j ∈ Finset.range h, r^(h-1-j) * s^j

def rowTerm (μ y : R) (q : ℕ → R) (prev : ℕ → R) (n k j : ℕ) : R :=
  μ^(n-j) * prev (j-1) * y^(j-k) * ∏ v ∈ Finset.Ico k j, q v

def rowSum (μ y : R) (q : ℕ → R) (prev : ℕ → R) (n k : ℕ) : R :=
  ∑ j ∈ Finset.Icc k n, rowTerm μ y q prev n k j

theorem interval_split (k n : ℕ) (hkn : k ≤ n) :
    Finset.Icc k n = insert k (Finset.Icc (k+1) n) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

theorem rowTerm_base (μ y : R) (q : ℕ → R) (prev : ℕ → R) (n k : ℕ) :
    rowTerm μ y q prev n k k = μ^(n-k) * prev (k-1) := by
  simp [rowTerm]

theorem rowTerm_step (μ y : R) (q : ℕ → R) (prev : ℕ → R)
    (n k j : ℕ) (hkj : k < j) :
    rowTerm μ y q prev n k j = y * q k * rowTerm μ y q prev n (k+1) j := by
  unfold rowTerm
  rw [Finset.prod_eq_prod_Ico_succ_bot hkj]
  have hd : j-k = (j-(k+1))+1 := by omega
  rw [hd, pow_succ]
  ring

theorem row_recurrence (μ y : R) (q : ℕ → R) (prev : ℕ → R)
    (n k : ℕ) (hkn : k ≤ n) :
    rowSum μ y q prev n k = y*q k*rowSum μ y q prev n (k+1) +
      μ^(n-k)*prev (k-1) := by
  unfold rowSum
  rw [interval_split k n hkn, Finset.sum_insert (by simp)]
  rw [rowTerm_base]
  rw [Finset.mul_sum]
  have he : (∑ j ∈ Finset.Icc (k+1) n, rowTerm μ y q prev n k j) =
      ∑ j ∈ Finset.Icc (k+1) n, y*q k*rowTerm μ y q prev n (k+1) j := by
    apply Finset.sum_congr rfl
    intro j hj
    apply rowTerm_step
    have h := Finset.mem_Icc.mp hj
    omega
  rw [← he]
  exact add_comm _ _

inductive Path : ℕ → ℕ → Type
  | empty : Path 0 0
  | up {u d : ℕ} : Path u d → Path (u+1) d
  | down {u d : ℕ} : Path u d → d < u → Path u (d+1)
  deriving DecidableEq

def Path.weight (μ y : R) (q : ℕ → R) : {u d : ℕ} → Path u d → R
  | _, _, .empty => 1
  | _, _, @Path.up u d p => p.weight μ y q * μ^d
  | _, _, @Path.down u d p _ => p.weight μ y q * y * q (u-d)

def paths : (u d : ℕ) → Finset (Path u d)
  | 0, 0 => {Path.empty}
  | 0, d+1 => ∅
  | u+1, 0 => (paths u 0).image Path.up
  | u+1, d+1 =>
      (paths u (d+1)).image Path.up ∪
      if h : d < u+1 then (paths (u+1) d).image (fun p => Path.down p h) else ∅
termination_by u d => u+d

theorem paths_complete (u d : ℕ) (p : Path u d) : p ∈ paths u d := by
  induction p with
  | empty => simp [paths]
  | @up u d p ih =>
    cases d with
    | zero => simp [paths, ih]
    | succ d => simp [paths, ih]
  | @down u d p h ih =>
    cases u with
    | zero => omega
    | succ u =>
      simp [paths, h, ih]

def pathSum (μ y : R) (q : ℕ → R) (u d : ℕ) : R :=
  ∑ p ∈ paths u d, p.weight μ y q

theorem pathSum_base (μ y : R) (q : ℕ → R) : pathSum μ y q 0 0 = 1 := by
  simp [pathSum, paths, Path.weight]

theorem pathSum_step (μ y : R) (q : ℕ → R) (u d : ℕ) (h : d < u+1) :
    pathSum μ y q (u+1) (d+1) =
      pathSum μ y q u (d+1) * μ^(d+1) +
      pathSum μ y q (u+1) d * y * q (u+1-d) := by
  unfold pathSum
  rw [paths, dif_pos h]
  rw [Finset.sum_union]
  · rw [Finset.sum_image, Finset.sum_image]
    · simp only [Path.weight, Finset.sum_mul]
    · intro a _ b _ he
      cases he
      rfl
    · intro a _ b _ he
      cases he
      rfl
  · apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp2
    cases hb

theorem Path.valid {u d : ℕ} (p : Path u d) : d ≤ u := by
  induction p with
  | empty => omega
  | up _ ih => omega
  | down _ h _ => omega

theorem paths_empty_of_excess (u d : ℕ) (h : u < d) : paths u d = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hv := p.valid
  omega

theorem pathSum_zero_of_excess (μ y : R) (q : ℕ → R) (u d : ℕ) (h : u < d) :
    pathSum μ y q u d = 0 := by
  simp [pathSum, paths_empty_of_excess u d h]

theorem pathSum_no_down (μ y : R) (q : ℕ → R) (u : ℕ) : pathSum μ y q u 0 = 1 := by
  induction u with
  | zero => exact pathSum_base μ y q
  | succ u ih =>
    unfold pathSum at *
    rw [paths, Finset.sum_image]
    · simp only [Path.weight, pow_zero, mul_one]
      exact ih
    · intro a _ b _ h
      cases h
      rfl

def pathEntry (μ y : R) (q : ℕ → R) (n k : ℕ) : R :=
  pathSum μ y q (n-1) (n-k)

theorem pathEntry_step (μ y : R) (q : ℕ → R) (n k : ℕ)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    pathEntry μ y q n k = y*q k*pathEntry μ y q n (k+1) +
      μ^(n-k)*pathEntry μ y q (n-1) (k-1) := by
  have h := pathSum_step μ y q (n-2) (n-k-1) (by omega)
  have h1 : n-2+1 = n-1 := by omega
  have h2 : n-k-1+1 = n-k := by omega
  have h3 : n-1-(n-k-1) = k := by omega
  have h4 : n-(k+1) = n-k-1 := by omega
  have h5 : (n-1)-1 = n-2 := by omega
  have h6 : (n-1)-(k-1) = n-k := by omega
  rw [h1, h2, h3] at h
  unfold pathEntry
  rw [h4, h5, h6]
  calc
    pathSum μ y q (n-1) (n-k) =
      pathSum μ y q (n-2) (n-k) * μ^(n-k) +
        pathSum μ y q (n-1) (n-k-1) * y * q k := h
    _ = _ := by ring

theorem pathEntry_diagonal (μ y : R) (q : ℕ → R) (n : ℕ) :
    pathEntry μ y q n n = 1 := by
  simp [pathEntry, pathSum_no_down]

theorem pathEntry_zero (μ y : R) (q : ℕ → R) (n : ℕ) (hn : 1 ≤ n) :
    pathEntry μ y q n 0 = 0 := by
  unfold pathEntry
  simp only [Nat.sub_zero]
  apply pathSum_zero_of_excess
  omega

theorem recurrence_unique (μ y : R) (q : ℕ → R) (M : ℕ → ℕ → R)
    (hdiag : ∀ n, 1 ≤ n → M n n = 1)
    (hzero : ∀ n, 1 ≤ n → M n 0 = 0)
    (hstep : ∀ n k, 2 ≤ n → 1 ≤ k → k < n →
      M n k = y*q k*M n (k+1) + μ^(n-k)*M (n-1) (k-1)) :
    ∀ n k, 1 ≤ n → 1 ≤ k → k ≤ n → M n k = pathEntry μ y q n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hn hk hkn
    have hrow : ∀ d k, d = n-k → 1 ≤ k → k ≤ n → M n k = pathEntry μ y q n k := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro k hd hk hkn
        by_cases heq : k = n
        · subst k
          rw [hdiag n hn, pathEntry_diagonal]
        · have hlt : k < n := by omega
          have hn2 : 2 ≤ n := by omega
          rw [hstep n k hn2 hk hlt, pathEntry_step μ y q n k hn2 hk hlt]
          have hnext : M n (k+1) = pathEntry μ y q n (k+1) :=
            ihd (n-(k+1)) (by omega) (k+1) rfl (by omega) (by omega)
          rw [hnext]
          by_cases hk1 : k = 1
          · subst k
            have hprev : M (n-1) 0 = 0 := hzero (n-1) (by omega)
            have hp : pathEntry μ y q (n-1) 0 = 0 := pathEntry_zero μ y q (n-1) (by omega)
            simp only [Nat.sub_self, hprev, hp]
          · have hprev := ih (n-1) (by omega) (k-1) (by omega) (by omega) (by omega)
            rw [hprev]
    exact hrow (n-k) k rfl hk hkn

theorem row_formula_implies_paths (μ y : R) (q : ℕ → R) (M : ℕ → ℕ → R)
    (hdiag : ∀ n, 1 ≤ n → M n n = 1)
    (hzero : ∀ n, 1 ≤ n → M n 0 = 0)
    (hformula : ∀ n k, 2 ≤ n → 1 ≤ k → k ≤ n →
      M n k = rowSum μ y q (M (n-1)) n k) :
    ∀ n k, 1 ≤ n → 1 ≤ k → k ≤ n → M n k = pathEntry μ y q n k := by
  apply recurrence_unique μ y q M hdiag hzero
  intro n k hn hk hkn
  rw [hformula n k hn hk (by omega), row_recurrence μ y q (M (n-1)) n k (by omega)]
  rw [hformula n (k+1) hn (by omega) (by omega)]

def bidiagonalInverseEntry (z : R) (q : ℕ → R) (a b : ℕ) : R :=
  if b ≤ a then z^(a-b) * ∏ v ∈ Finset.Ico (b+1) (a+1), q v else 0

theorem inverseEntry_above (z : R) (q : ℕ → R) (a b : ℕ) (h : a < b) :
    bidiagonalInverseEntry z q a b = 0 := by
  simp [bidiagonalInverseEntry, Nat.not_le_of_gt h]

theorem inverseEntry_diagonal (z : R) (q : ℕ → R) (a : ℕ) :
    bidiagonalInverseEntry z q a a = 1 := by
  simp [bidiagonalInverseEntry]

theorem inverseEntry_step (z : R) (q : ℕ → R) (a b : ℕ) (h : b < a) :
    bidiagonalInverseEntry z q a b = z*q (b+1)*bidiagonalInverseEntry z q a (b+1) := by
  unfold bidiagonalInverseEntry
  rw [if_pos (by omega : b ≤ a), if_pos (by omega : b+1 ≤ a)]
  rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : b+1 < a+1)]
  have he : a-b = (a-(b+1))+1 := by omega
  rw [he, pow_succ]
  ring

def Labels : {u d : ℕ} → Path u d → Type
  | _, _, .empty => PUnit
  | _, _, .up p => Labels p
  | _, _, @Path.down u d p _ => Labels p × Fin (u-d)

@[instance_reducible] noncomputable def labelsFintype : {u d : ℕ} → (p : Path u d) → Fintype (Labels p)
  | _, _, .empty => by dsimp [Labels]; exact inferInstance
  | _, _, .up p => labelsFintype p
  | _, _, @Path.down u d p _ => by
      letI := labelsFintype p
      dsimp [Labels]
      exact inferInstance

noncomputable def labelsWeight (r s μ y : R) : {u d : ℕ} → (p : Path u d) → Labels p → R
  | _, _, .empty, _ => 1
  | _, _, @Path.up u d p, l => labelsWeight r s μ y p l * μ^d
  | _, _, @Path.down u d p _, l =>
      labelsWeight r s μ y p l.1 * y * r^(u-d-1-l.2.val) * s^l.2.val


theorem labels_sum (r s μ y : R) {u d : ℕ} (p : Path u d) :
    letI := labelsFintype p
    ∑ l : Labels p, labelsWeight r s μ y p l = p.weight μ y (quantum r s) := by
  induction p with
  | empty =>
    simp [Labels, labelsWeight, Path.weight]
    exact (congrArg Nat.cast (Finset.card_eq_one.mpr ⟨PUnit.unit, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun x _ => rfl⟩⟩)).trans Nat.cast_one
  | @up u d p ih =>
    simp [Labels, labelsWeight, Path.weight, ← Finset.sum_mul, ih]
  | @down u d p h ih =>
    simp only [Labels, labelsWeight, Path.weight]
    let : Fintype (Labels p) := labelsFintype p
    rw [Fintype.sum_prod_type]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ih]
    congr 1
    unfold quantum
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j => r^(u-d-1-j) * s^j) (u-d)



noncomputable def labelledPathSum (r s μ y : R) (u d : ℕ) : R :=
  ∑ p ∈ paths u d, letI := labelsFintype p; ∑ l : Labels p, labelsWeight r s μ y p l

theorem labelledPathSum_eq_pathSum (r s μ y : R) (u d : ℕ) :
    labelledPathSum r s μ y u d = pathSum μ y (quantum r s) u d := by
  unfold labelledPathSum pathSum
  apply Finset.sum_congr rfl
  intro p hp
  exact labels_sum r s μ y p


def openEndpoints : {u d : ℕ} → (p : Path u d) → Labels p → List ℕ
  | _, _, .empty, _ => []
  | _, _, @Path.up u d p, l => openEndpoints p l ++ [u+d]
  | _, _, @Path.down u d p _, l => (openEndpoints p l.1).eraseIdx l.2.val

theorem openEndpoints_length {u d : ℕ} (p : Path u d) (l : Labels p) :
    (openEndpoints p l).length = u-d := by
  induction p with
  | empty => simp [openEndpoints]
  | @up u d p ih =>
    change Labels p at l
    have hp := p.valid
    simp only [openEndpoints, List.length_append, List.length_singleton]
    rw [ih]
    omega
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [openEndpoints]
    have hl : l.2.val < (openEndpoints p l.1).length := by rw [ih]; exact l.2.isLt
    rw [List.length_eraseIdx_of_lt hl, ih]
    omega


def closedArcs : {u d : ℕ} → (p : Path u d) → Labels p → List (ℕ × ℕ)
  | _, _, .empty, _ => []
  | _, _, .up p, l => closedArcs p l
  | _, _, @Path.down u d p _, l =>
      ((openEndpoints p l.1).getD l.2.val 0, u+d) :: closedArcs p l.1

theorem closedArcs_length {u d : ℕ} (p : Path u d) (l : Labels p) :
    (closedArcs p l).length = d := by
  induction p with
  | empty => simp [closedArcs]
  | @up u d p ih =>
    change Labels p at l
    simp only [closedArcs]
    exact ih l
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [closedArcs, List.length_cons, ih]


def arcEndpoints (arcs : List (ℕ × ℕ)) : List ℕ := arcs.flatMap (fun e => [e.1, e.2])

theorem endpoints_partition {u d : ℕ} (p : Path u d) (l : Labels p) :
    ((openEndpoints p l) ++ arcEndpoints (closedArcs p l)).Perm (List.range (u+d)) := by
  induction p with
  | empty => simp [openEndpoints, closedArcs, arcEndpoints]
  | @up u d p ih =>
    change Labels p at l
    have hi := ih l
    simp only [openEndpoints, closedArcs]
    rw [show u+1+d = (u+d)+1 by omega, List.range_succ]
    have hp : ((openEndpoints p l ++ [u+d]) ++ arcEndpoints (closedArcs p l)).Perm
        ((openEndpoints p l ++ arcEndpoints (closedArcs p l)) ++ [u+d]) := by
      simp only [List.append_assoc]
      apply List.Perm.append_left
      exact List.perm_append_comm
    exact hp.trans (List.Perm.append_right _ hi)
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    have hi := ih l.1
    have hl : l.2.val < (openEndpoints p l.1).length := by
      rw [openEndpoints_length]
      exact l.2.isLt
    have he : (openEndpoints p l.1).getD l.2.val 0 = (openEndpoints p l.1)[l.2.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      rfl
    simp only [openEndpoints, closedArcs, arcEndpoints, List.flatMap_cons]
    rw [show u+(d+1) = (u+d)+1 by omega, List.range_succ, he]
    let L := (openEndpoints p l.1).eraseIdx l.2.val
    let x := (openEndpoints p l.1)[l.2.val]
    let A := (closedArcs p l.1).flatMap (fun e => [e.1, e.2])
    let t := u+d
    change (L ++ ([x,t] ++ A)).Perm (List.range (u+d) ++ [t])
    have h1 : (L ++ ([x,t] ++ A)).Perm (x :: (L ++ (t :: A))) := by
      simp
    have h2 : (L ++ (t :: A)).Perm ((L ++ A) ++ [t]) := by
      simpa only [List.append_assoc, List.singleton_append] using
        (List.Perm.append_left L (List.perm_append_comm (l₁ := [t]) (l₂ := A)))
    have h3 : (x :: (L ++ A)).Perm (openEndpoints p l.1 ++ A) := by
      have hp := List.getElem_cons_eraseIdx_perm hl
      exact List.Perm.append_right A hp
    have h4 : ((openEndpoints p l.1 ++ A) ++ [t]).Perm (List.range (u+d) ++ [t]) := by
      exact List.Perm.append_right [t] hi
    exact h1.trans ((h2.cons x).trans ((List.Perm.append_right [t] h3).trans h4))


theorem openEndpoints_before {u d : ℕ} (p : Path u d) (l : Labels p) :
    ∀ x ∈ openEndpoints p l, x < u+d := by
  induction p with
  | empty => simp [openEndpoints]
  | @up u d p ih =>
    change Labels p at l
    intro x hx
    simp only [openEndpoints, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hh := ih l x hx
      omega
    · omega
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    intro x hx
    simp only [openEndpoints] at hx
    have hh := ih l.1 x (List.mem_of_mem_eraseIdx hx)
    omega

theorem closedArcs_ordered {u d : ℕ} (p : Path u d) (l : Labels p) :
    ∀ e ∈ closedArcs p l, e.1 < e.2 := by
  induction p with
  | empty => simp [closedArcs]
  | @up u d p ih =>
    change Labels p at l
    exact ih l
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    intro e he
    simp only [closedArcs, List.mem_cons] at he
    rcases he with he | he
    · subst e
      have hl : l.2.val < (openEndpoints p l.1).length := by
        rw [openEndpoints_length]
        exact l.2.isLt
      have hm : (openEndpoints p l.1).getD l.2.val 0 ∈ openEndpoints p l.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
        exact List.getElem_mem hl
      exact openEndpoints_before p l.1 _ hm
    · exact ih l.1 e he

theorem completePath_matching {u : ℕ} (p : Path u u) (l : Labels p) :
    (closedArcs p l).length = u ∧
      (arcEndpoints (closedArcs p l)).Perm (List.range (2*u)) ∧
      ∀ e ∈ closedArcs p l, e.1 < e.2 := by
  have hlen := openEndpoints_length p l
  have hempty : openEndpoints p l = [] := by
    apply List.eq_nil_of_length_eq_zero
    omega
  have hperm := endpoints_partition p l
  rw [hempty] at hperm
  simp only [List.nil_append] at hperm
  constructor
  · exact closedArcs_length p l
  · constructor
    · simpa [two_mul] using hperm
    · exact closedArcs_ordered p l


theorem openEndpoints_sorted {u d : ℕ} (p : Path u d) (l : Labels p) :
    (openEndpoints p l).Pairwise (· < ·) := by
  induction p with
  | empty => simp [openEndpoints]
  | @up u d p ih =>
    change Labels p at l
    simp only [openEndpoints, List.pairwise_append]
    refine ⟨ih l, by simp, ?_⟩
    intro x hx z hz
    simp only [List.mem_singleton] at hz
    subst z
    exact openEndpoints_before p l x hx
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [openEndpoints]
    exact (ih l.1).eraseIdx l.2.val


theorem closing_rank_order {u d : ℕ} (p : Path u d) (l : Labels p)
    (i j : Fin (u-d)) (hij : i < j) :
    (openEndpoints p l).getD i.val 0 < (openEndpoints p l).getD j.val 0 := by
  have hi : i.val < (openEndpoints p l).length := by rw [openEndpoints_length]; exact i.isLt
  have hj : j.val < (openEndpoints p l).length := by rw [openEndpoints_length]; exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp only [Option.getD_some]
  exact (List.pairwise_iff_getElem.mp (openEndpoints_sorted p l)) i.val j.val hi hj hij



private theorem filter_lt_getElem_length (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (hs : xs.Pairwise (· < ·)) : (xs.filter (· < xs[i])).length = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false]
      have hx : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hs).1
      have hf : xs.filter (· < x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simpa using Nat.not_lt_of_ge (Nat.le_of_lt (hx y hy))
      simp [hf]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hs' := (List.pairwise_cons.mp hs).2
      have hx : x < xs[i] := (List.pairwise_cons.mp hs).1 _ (List.getElem_mem hi')
      simp only [List.getElem_cons_succ, List.filter_cons]
      simp [hx, ih i hi' hs']

private theorem filter_gt_getElem_length (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (hs : xs.Pairwise (· < ·)) : (xs.filter (xs[i] < ·)).length = xs.length - i - 1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false]
      have hx : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hs).1
      have hf : xs.filter (x < ·) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simpa using hx y hy
      simp [hf]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hs' := (List.pairwise_cons.mp hs).2
      have hx : ¬ xs[i] < x := Nat.not_lt_of_ge (Nat.le_of_lt ((List.pairwise_cons.mp hs).1 _ (List.getElem_mem hi')))
      simp only [List.getElem_cons_succ, List.filter_cons]
      simp [hx, ih i hi' hs']


theorem closing_rank_counts {u d : ℕ} (p : Path u d) (l : Labels p) (i : Fin (u-d)) :
    let xs := openEndpoints p l
    let x := xs.getD i.val 0
    (xs.filter (· < x)).length = i.val ∧
      (xs.filter (x < ·)).length = u-d-1-i.val := by
  have hi : i.val < (openEndpoints p l).length := by
    rw [openEndpoints_length]
    exact i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  constructor
  · exact filter_lt_getElem_length _ _ hi (openEndpoints_sorted p l)
  · rw [filter_gt_getElem_length _ _ hi (openEndpoints_sorted p l), openEndpoints_length]
    omega



-- Inserting a new opener gives a sorted predecessor state, with a valid
-- closing index whose removal recovers the original open endpoints.
theorem predecessor_insert (xs : List ℕ) (x : ℕ) (hx : x ∉ xs)
    (hs : xs.Pairwise (· ≤ ·)) (hnodup : xs.Nodup) :
    ∃ (ys : List ℕ) (i : ℕ) (hi : i < ys.length),
      ys.Pairwise (· ≤ ·) ∧ ys.Perm (x :: xs) ∧ ys[i] = x ∧ ys.eraseIdx i = xs := by
  let ys := xs.orderedInsert (· ≤ ·) x
  have hperm : ys.Perm (x :: xs) := List.perm_orderedInsert _ _ _
  have hsorted : ys.Pairwise (· ≤ ·) := hs.orderedInsert x xs
  have hmem : x ∈ ys := hperm.mem_iff.mpr (by simp)
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  have herase : ys.erase x = xs := by
    dsimp [ys]
    exact List.erase_orderedInsert (r := (· ≤ ·)) x xs
  have hn : ys.Nodup := by
    rw [hperm.nodup_iff]
    exact List.nodup_cons.mpr ⟨hx, hnodup⟩
  refine ⟨ys, i, hi, hsorted, hperm, he, ?_⟩
  rw [← hn.erase_getElem i hi, he, herase]


theorem decode_down_of_reachable {u d : ℕ} (p : Path u d) (l : Labels p) (h : d < u)
    (xs : List ℕ) (x : ℕ) (hx : x ∉ xs)
    (hs : xs.Pairwise (· ≤ ·)) (hnodup : xs.Nodup)
    (hp : (openEndpoints p l).Perm (x :: xs)) :
    ∃ labels : Labels (Path.down p h),
      openEndpoints (Path.down p h) labels = xs ∧
      closedArcs (Path.down p h) labels = (x, u+d) :: closedArcs p l := by
  obtain ⟨ys, i, hi, hys, hysp, hyse, hyserase⟩ := predecessor_insert xs x hx hs hnodup
  have hopen : openEndpoints p l = ys := by
    have hsopen : (openEndpoints p l).Pairwise (· ≤ ·) :=
      List.Pairwise.imp (fun h => Nat.le_of_lt h) (openEndpoints_sorted p l)
    exact List.Perm.eq_of_pairwise' hsopen hys (hp.trans hysp.symm)
  have hi' : i < u-d := by
    rw [← openEndpoints_length p l, hopen]
    exact hi
  refine ⟨(l, ⟨i, hi'⟩), ?_, ?_⟩
  · simpa [openEndpoints, hopen] using hyserase
  · simp only [closedArcs]
    rw [hopen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp [hyse]


theorem labels_injective_for_path {u d : ℕ} (p : Path u d) :
    Function.Injective (fun l : Labels p => (openEndpoints p l, closedArcs p l)) := by
  induction p with
  | empty =>
    intro a b h
    cases a
    cases b
    rfl
  | @up u d p ih =>
    intro a b h
    change Labels p at a b
    apply ih
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [openEndpoints, closedArcs] at h1 h2
    have hopen : openEndpoints p a = openEndpoints p b := by simpa using h1
    exact Prod.ext hopen h2
  | @down u d p hvalid ih =>
    intro a b h
    change Labels p × Fin (u-d) at a b
    have ho := congrArg Prod.fst h
    have hc := congrArg Prod.snd h
    simp only [openEndpoints, closedArcs] at ho hc
    have hhead := (List.cons.inj hc).1
    have htail := (List.cons.inj hc).2
    have hselected := congrArg Prod.fst hhead
    have ha : a.2.val < (openEndpoints p a.1).length := by rw [openEndpoints_length]; exact a.2.isLt
    have hb : b.2.val < (openEndpoints p b.1).length := by rw [openEndpoints_length]; exact b.2.isLt
    have hgeta : (openEndpoints p a.1).getD a.2.val 0 = (openEndpoints p a.1)[a.2.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
      rfl
    have hgetb : (openEndpoints p b.1).getD b.2.val 0 = (openEndpoints p b.1)[b.2.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
      rfl
    change (openEndpoints p a.1).getD a.2.val 0 = (openEndpoints p b.1).getD b.2.val 0 at hselected
    rw [hgeta, hgetb] at hselected
    have hperm : (openEndpoints p a.1).Perm (openEndpoints p b.1) := by
      have hpa := List.getElem_cons_eraseIdx_perm ha
      have hpb := List.getElem_cons_eraseIdx_perm hb
      apply hpa.symm.trans
      rw [hselected, ho]
      exact hpb
    have hopen : openEndpoints p a.1 = openEndpoints p b.1 := by
      apply List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => Nat.le_antisymm hxy hyx)
        ((openEndpoints_sorted p a.1).imp (fun h => Nat.le_of_lt h))
        ((openEndpoints_sorted p b.1).imp (fun h => Nat.le_of_lt h)) hperm
    have hnodup : (openEndpoints p a.1).Nodup :=
      List.nodup_iff_pairwise_ne.mpr ((openEndpoints_sorted p a.1).imp (fun h => Nat.ne_of_lt h))
    have hidx : a.2 = b.2 := by
      apply Fin.ext
      have hb' : b.2.val < (openEndpoints p a.1).length := by rw [hopen]; exact hb
      have hsel' : (openEndpoints p a.1)[a.2.val] = (openEndpoints p a.1)[b.2.val] := by
        simpa only [hopen] using hselected
      exact (List.Nodup.getElem_inj_iff hnodup (hi := ha) (hj := hb')).mp hsel'
    have hprev : a.1 = b.1 := ih (Prod.ext hopen htail)
    exact Prod.ext hprev hidx


theorem closedArcs_before {u d : ℕ} (p : Path u d) (l : Labels p) :
    ∀ e ∈ closedArcs p l, e.2 < u+d := by
  induction p with
  | empty => simp [closedArcs]
  | @up u d p ih =>
    change Labels p at l
    intro e he
    have hh := ih l e he
    omega
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    intro e he
    simp only [closedArcs, List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · have hh := ih l.1 e he
      omega


def closingPositions : {u d : ℕ} → Path u d → List ℕ
  | _, _, .empty => []
  | _, _, .up p => closingPositions p
  | _, _, @Path.down u d p _ => (u+d) :: closingPositions p

theorem closingPositions_eq {u d : ℕ} (p : Path u d) (l : Labels p) :
    (closedArcs p l).map Prod.snd = closingPositions p := by
  induction p with
  | empty => rfl
  | @up u d p ih =>
    change Labels p at l
    exact ih l
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [closedArcs, List.map_cons, closingPositions]
    rw [ih]

theorem closingPositions_before {u d : ℕ} (p : Path u d) :
    ∀ t ∈ closingPositions p, t < u+d := by
  induction p with
  | empty => simp [closingPositions]
  | @up u d p ih =>
    intro t ht
    have hh := ih t ht
    omega
  | @down u d p h ih =>
    intro t ht
    simp only [closingPositions, List.mem_cons] at ht
    rcases ht with rfl | ht
    · omega
    · have hh := ih t ht
      omega


theorem closingPositions_injective {u d : ℕ} : Function.Injective (@closingPositions u d) := by
  intro p
  induction p with
  | empty =>
    intro p' h
    cases p'
    rfl
  | @up u d p ih =>
    intro p' h
    cases p' with
    | up p' =>
      simp only [closingPositions] at h
      have hp := ih h
      subst p'
      rfl
    | @down v e p' hd =>
      simp only [closingPositions] at h
      have hm : (u+1+e) ∈ closingPositions p := by
        rw [h]
        simp
      have hb := closingPositions_before p (u+1+e) hm
      omega
  | @down u d p hv ih =>
    intro p' h
    cases p' with
    | @up v e p' =>
      simp only [closingPositions] at h
      have hm : (v+1+d) ∈ closingPositions p' := by
        rw [← h]
        simp
      have hb := closingPositions_before p' (v+1+d) hm
      omega
    | down p' hd =>
      simp only [closingPositions, List.cons.injEq] at h
      have hp := ih h.2
      subst p'
      rfl


def DecoratedPath (u d : ℕ) := Σ p : Path u d, Labels p

def decodeState {u d : ℕ} (p : DecoratedPath u d) : List ℕ × List (ℕ × ℕ) :=
  (openEndpoints p.1 p.2, closedArcs p.1 p.2)

theorem decodeState_injective {u d : ℕ} : Function.Injective (@decodeState u d) := by
  rintro ⟨p, l⟩ ⟨p', l'⟩ h
  have hc := congrArg Prod.snd h
  change closedArcs p l = closedArcs p' l' at hc
  have hp : p = p' := by
    apply closingPositions_injective
    rw [← closingPositions_eq p l, ← closingPositions_eq p' l', hc]
  subst p'
  have hl : l = l' := labels_injective_for_path p h
  subst l'
  rfl


def decodeMatching {u : ℕ} (p : DecoratedPath u u) : List (ℕ × ℕ) := closedArcs p.1 p.2

theorem decodeMatching_injective {u : ℕ} : Function.Injective (@decodeMatching u) := by
  intro p q h
  apply decodeState_injective
  apply Prod.ext
  · have hp : openEndpoints p.1 p.2 = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [openEndpoints_length]
      omega
    have hq : openEndpoints q.1 q.2 = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [openEndpoints_length]
      omega
    change openEndpoints p.1 p.2 = openEndpoints q.1 q.2
    rw [hp, hq]
  · exact h


theorem closedArcs_sorted {u d : ℕ} (p : Path u d) (l : Labels p) :
    (closedArcs p l).Pairwise (fun a b => b.2 < a.2) := by
  induction p with
  | empty => simp [closedArcs]
  | @up u d p ih =>
    change Labels p at l
    exact ih l
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    simp only [closedArcs, List.pairwise_cons]
    constructor
    · intro e he
      exact closedArcs_before p l.1 e he
    · exact ih l.1


theorem decodeMatching_injective_up_to_perm {u : ℕ} (p q : DecoratedPath u u)
    (h : (decodeMatching p).Perm (decodeMatching q)) : p = q := by
  apply decodeMatching_injective
  apply List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1))
    (fun a b _ _ hab hba => by
      rcases hab with hab | ⟨h2, h1⟩ <;> rcases hba with hba | ⟨h2', h1'⟩
      · omega
      · omega
      · omega
      · apply Prod.ext <;> omega)
    ((closedArcs_sorted p.1 p.2).imp (fun h => Or.inl h))
    ((closedArcs_sorted q.1 q.2).imp (fun h => Or.inl h)) h


section Ring
variable {S : Type*} [CommRing S]


theorem remove_last_closed (t : ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ))
    (hpart : (opens ++ arcEndpoints arcs).Perm (List.range (t+1)))
    (hord : ∀ e ∈ arcs, e.1 < e.2) (hnot : t ∉ opens) :
    ∃ (x : ℕ) (rest : List (ℕ × ℕ)),
      arcs.Perm ((x,t)::rest) ∧ x < t ∧
      ((x::opens) ++ arcEndpoints rest).Perm (List.range t) := by
  have ht : t ∈ arcEndpoints arcs := by
    have hm : t ∈ opens ++ arcEndpoints arcs := hpart.mem_iff.mpr (by simp)
    exact (List.mem_append.mp hm).resolve_left hnot
  obtain ⟨e, he, het⟩ := List.mem_flatMap.mp ht
  have heord := hord e he
  have hebound : e.2 < t+1 := by
    have hem : e.2 ∈ opens ++ arcEndpoints arcs := by
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      exact ⟨e, he, by simp⟩
    simpa using hpart.mem_iff.mp hem
  have he2 : e.2 = t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with h | h
    · omega
    · exact h.symm
  have he1 : e.1 < t := by omega
  refine ⟨e.1, arcs.erase e, ?_, he1, ?_⟩
  · simpa [← he2, Prod.eta] using List.perm_cons_erase he
  · have hp := (List.perm_cons_erase he).flatMap (f := fun e : ℕ × ℕ => [e.1,e.2]) (fun _ _ => List.Perm.refl _)
    change (arcEndpoints arcs).Perm ([e.1,e.2] ++ arcEndpoints (arcs.erase e)) at hp
    have hfull := (hp.append_left opens).symm.trans hpart
    rw [List.range_succ] at hfull
    have hrearr : (e.2 :: ((e.1::opens) ++ arcEndpoints (arcs.erase e))).Perm
        (opens ++ ([e.1,e.2] ++ arcEndpoints (arcs.erase e))) := by
      have h₁ : (opens ++ e.1 :: e.2 :: arcEndpoints (arcs.erase e)).Perm
          (e.1 :: opens ++ e.2 :: arcEndpoints (arcs.erase e)) := List.perm_middle
      have h₂ : (e.1 :: opens ++ e.2 :: arcEndpoints (arcs.erase e)).Perm
          (e.1 :: e.2 :: opens ++ arcEndpoints (arcs.erase e)) :=
        (List.perm_middle (a := e.2)).cons e.1
      exact (h₁.trans (h₂.trans (List.Perm.swap e.2 e.1 _))).symm
    have hrange : (List.range t ++ [t]).Perm (e.2 :: List.range t) := by
      simpa only [he2, List.append_nil] using
        (List.perm_middle (a := t) (l₁ := List.range t) (l₂ := []))
    have h := (hrearr.trans (hfull.trans hrange)).cons_inv
    exact h


theorem remove_last_open (t : ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ))
    (hpart : (opens ++ arcEndpoints arcs).Perm (List.range (t+1)))
    (hs : opens.Pairwise (· < ·)) (ht : t ∈ opens) :
    ∃ rest, opens = rest ++ [t] ∧
      (rest ++ arcEndpoints arcs).Perm (List.range t) := by
  obtain ⟨pre, post, heq⟩ := List.append_of_mem ht
  have hpost : post = [] := by
    cases post with
    | nil => rfl
    | cons y ys =>
      have hsort : t < y := by
        have hp : (t :: y :: ys).Pairwise (· < ·) := by
          rw [heq, List.pairwise_append] at hs
          exact hs.2.1
        exact (List.pairwise_cons.mp hp).1 y (by simp)
      have hy : y ∈ opens ++ arcEndpoints arcs := by
        apply List.mem_append.mpr
        left
        rw [heq]
        simp
      have hybound : y < t+1 := by simpa using hpart.mem_iff.mp hy
      omega
  refine ⟨pre, ?_, ?_⟩
  · simpa [hpost] using heq
  · rw [heq, hpost] at hpart
    simp only [List.range_succ] at hpart
    have hleft : (t :: (pre ++ arcEndpoints arcs)).Perm
        ((pre ++ [t]) ++ arcEndpoints arcs) := by
      simpa [List.append_assoc] using
        (List.perm_middle (a := t) (l₁ := pre) (l₂ := arcEndpoints arcs)).symm
    have hright : (List.range t ++ [t]).Perm (t :: List.range t) := by
      simpa only [List.append_nil] using
        (List.perm_middle (a := t) (l₁ := List.range t) (l₂ := []))
    exact (hleft.trans (hpart.trans hright)).cons_inv


theorem sorted_nodup_lt (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·)) (hn : xs.Nodup) :
    xs.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem] at hs ⊢
  intro i j hi hj hij
  have hne : xs[i] ≠ xs[j] := by
    intro he
    have := (List.Nodup.getElem_inj_iff hn).mp he
    omega
  have hle := hs i j hi hj hij
  omega

theorem state_surjective (u d : ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ))
    (hdu : d ≤ u) (hlen : opens.length = u-d) (hal : arcs.length = d)
    (hs : opens.Pairwise (· < ·))
    (hpart : (opens ++ arcEndpoints arcs).Perm (List.range (u+d)))
    (hord : ∀ e ∈ arcs, e.1 < e.2) :
    ∃ p : Path u d, ∃ l : Labels p,
      openEndpoints p l = opens ∧ (closedArcs p l).Perm arcs := by
  have hmain : ∀ n : ℕ, ∀ u d : ℕ, u+d=n → ∀ (opens : List ℕ) (arcs : List (ℕ × ℕ)),
      d ≤ u → opens.length = u-d → arcs.length = d → opens.Pairwise (· < ·) →
      (opens ++ arcEndpoints arcs).Perm (List.range (u+d)) →
      (∀ e ∈ arcs, e.1 < e.2) →
      ∃ p : Path u d, ∃ l : Labels p, openEndpoints p l = opens ∧ (closedArcs p l).Perm arcs := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u d hun opens arcs hdu hlen hal hs hpart hord
      cases n with
      | zero =>
        have hu : u = 0 := by omega
        have hd : d = 0 := by omega
        have ho : opens = [] := List.eq_nil_of_length_eq_zero (by omega)
        have ha : arcs = [] := List.eq_nil_of_length_eq_zero (by omega)
        cases u with
        | succ u => omega
        | zero =>
          cases d with
          | succ d => omega
          | zero =>
            subst opens
            subst arcs
            exact ⟨Path.empty, PUnit.unit, rfl, List.Perm.refl _⟩
      | succ t =>
        have htime : u+d=t+1 := by omega
        have hpart' : (opens ++ arcEndpoints arcs).Perm (List.range (t+1)) := by simpa [htime] using hpart
        by_cases ht : t ∈ opens
        · obtain ⟨pre, hopen, hprev⟩ := remove_last_open t opens arcs hpart' hs ht
          cases u with
          | zero => omega
          | succ u =>
            have hdprev : d ≤ u := by rw [hopen] at hlen; simp at hlen; omega
            have hlenprev : pre.length = u-d := by rw [hopen] at hlen; simp at hlen; omega
            have hspre : pre.Pairwise (· < ·) := by
              rw [hopen, List.pairwise_append] at hs
              exact hs.1
            have hsum : u+d=t := by omega
            have hprev' : (pre ++ arcEndpoints arcs).Perm (List.range (u+d)) := by simpa [hsum] using hprev
            obtain ⟨p, l, hl, ha⟩ := ih t (by omega) u d hsum pre arcs hdprev hlenprev hal hspre hprev' hord
            refine ⟨Path.up p, l, ?_, ?_⟩
            · simp only [openEndpoints, hl, hopen, hsum]
            · simpa [closedArcs] using ha
        · obtain ⟨x, rest, harcs, hxlt, hprev⟩ := remove_last_closed t opens arcs hpart' hord ht
          cases d with
          | zero => have := harcs.length_eq; simp [hal] at this
          | succ d =>
            have hduprev : d < u := by omega
            have hsum : u+d=t := by omega
            have hnodupall : ((x::opens) ++ arcEndpoints rest).Nodup :=
              hprev.nodup_iff.mpr List.nodup_range
            have hncons : (x::opens).Nodup := hnodupall.of_append_left
            have hxnot : x ∉ opens := (List.nodup_cons.mp hncons).1
            have hnopen : opens.Nodup := (List.nodup_cons.mp hncons).2
            have hsle : opens.Pairwise (· ≤ ·) := List.Pairwise.imp (fun h => Nat.le_of_lt h) hs
            obtain ⟨ys, i, hi, hys, hysp, hyse, hyserase⟩ := predecessor_insert opens x hxnot hsle hnopen
            have hnys : ys.Nodup := hysp.nodup_iff.mpr hncons
            have hslt : ys.Pairwise (· < ·) := sorted_nodup_lt ys hys hnys
            have hlenprev : ys.length = u-d := by
              have hh := hysp.length_eq
              simp only [List.length_cons] at hh
              omega
            have halprev : rest.length = d := by
              have hh := harcs.length_eq
              simp only [List.length_cons] at hh
              omega
            have hprev' : (ys ++ arcEndpoints rest).Perm (List.range (u+d)) := by
              have hp := (hysp.append_right (arcEndpoints rest)).trans hprev
              simpa [hsum] using hp
            have hordprev : ∀ e ∈ rest, e.1 < e.2 := by
              intro e he
              apply hord e
              exact harcs.mem_iff.mpr (by simp [he])
            obtain ⟨p, l, hl, ha⟩ := ih t (by omega) u d hsum ys rest (by omega)
              hlenprev halprev hslt hprev' hordprev
            have hp : (openEndpoints p l).Perm (x::opens) := by rw [hl]; exact hysp
            obtain ⟨labels, hopen, hclosed⟩ := decode_down_of_reachable p l hduprev opens x
              hxnot hsle hnopen hp
            refine ⟨Path.down p hduprev, labels, hopen, ?_⟩
            rw [hclosed]
            exact (ha.cons (x,u+d)).trans (by simpa [hsum] using harcs.symm)
  exact hmain (u+d) u d rfl opens arcs hdu hlen hal hs hpart hord


theorem arcEndpoints_length (arcs : List (ℕ × ℕ)) :
    (arcEndpoints arcs).length = 2 * arcs.length := by
  induction arcs with
  | nil => rfl
  | cons e arcs ih => simp [arcEndpoints, List.flatMap_cons] at ih ⊢; omega

theorem decodeMatching_surjective {u : ℕ} (arcs : List (ℕ × ℕ))
    (hpart : (arcEndpoints arcs).Perm (List.range (2*u)))
    (hord : ∀ e ∈ arcs, e.1 < e.2) :
    ∃ p : DecoratedPath u u, (decodeMatching p).Perm arcs := by
  have hal : arcs.length = u := by
    have hh := hpart.length_eq
    rw [arcEndpoints_length, List.length_range] at hh
    omega
  have hp : ([] ++ arcEndpoints arcs).Perm (List.range (u+u)) := by simpa [two_mul] using hpart
  obtain ⟨p, l, ho, ha⟩ := state_surjective u u [] arcs (by omega) (by simp) hal (by simp) hp hord
  exact ⟨⟨p,l⟩, ha⟩


theorem inverseEntry_right_inverse (z : S) (q : ℕ → S) (a b : ℕ) :
    bidiagonalInverseEntry z q a b -
      bidiagonalInverseEntry z q a (b+1)*z*q (b+1) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst b
    rw [inverseEntry_diagonal, inverseEntry_above z q a (a+1) (by omega)]
    simp
  · by_cases hba : b < a
    · rw [inverseEntry_step z q a b hba]
      simp only [if_neg hab]
      ring
    · have hlt : a < b := by omega
      rw [inverseEntry_above z q a b hlt, inverseEntry_above z q a (b+1) (by omega)]
      simp [hab]

noncomputable def inverseMatrix (N : ℕ) (z : S) (q : ℕ → S) : Matrix (Fin N) (Fin N) S :=
  fun a b => bidiagonalInverseEntry z q a.val b.val

noncomputable def bidiagonalMatrix (N : ℕ) (z : S) (q : ℕ → S) : Matrix (Fin N) (Fin N) S :=
  fun a b => (if a = b then 1 else 0) - (if a.val = b.val+1 then z*q a.val else 0)

theorem inverseMatrix_mul_bidiagonal (N : ℕ) (z : S) (q : ℕ → S) :
    inverseMatrix N z q * bidiagonalMatrix N z q = 1 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, inverseMatrix, bidiagonalMatrix, mul_sub, Finset.sum_sub_distrib]
  have hdiag : (∑ x : Fin N, bidiagonalInverseEntry z q a.val x.val * (if x = b then 1 else 0)) =
      bidiagonalInverseEntry z q a.val b.val := by simp
  rw [hdiag]
  by_cases hb : b.val+1 < N
  · let nb : Fin N := ⟨b.val+1, hb⟩
    have hsum : (∑ x : Fin N, bidiagonalInverseEntry z q a.val x.val *
        (if x.val = b.val+1 then z*q x.val else 0)) =
        bidiagonalInverseEntry z q a.val (b.val+1) * z * q (b.val+1) := by
      calc
        (∑ x : Fin N, bidiagonalInverseEntry z q a.val x.val *
          (if x.val = b.val+1 then z*q x.val else 0)) =
          bidiagonalInverseEntry z q a.val nb.val *
          (if nb.val = b.val+1 then z*q nb.val else 0) := by
            apply Finset.sum_eq_single nb
            · intro x _ hne
              have hval : x.val ≠ b.val+1 := by
                intro he
                apply hne
                exact Fin.ext he
              simp [hval]
            · simp
        _ = _ := by simp [nb, mul_assoc]
    rw [hsum, inverseEntry_right_inverse]
    simp [Matrix.one_apply, Fin.ext_iff]
  · have hsum : (∑ x : Fin N, bidiagonalInverseEntry z q a.val x.val *
        (if x.val = b.val+1 then z*q x.val else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hval : x.val ≠ b.val+1 := by have := x.isLt; omega
      simp [hval]
    rw [hsum, sub_zero]
    have hnext : bidiagonalInverseEntry z q a.val (b.val+1) = 0 :=
      inverseEntry_above z q a.val (b.val+1) (by have := a.isLt; omega)
    have hi := inverseEntry_right_inverse z q a.val b.val
    rw [hnext] at hi
    simp only [zero_mul, sub_zero] at hi
    rw [hi]
    simp [Matrix.one_apply, Fin.ext_iff]

noncomputable def shiftedBlock (N i : ℕ) (μ y : S) (q : ℕ → S) : Matrix (Fin N) (Fin N) S :=
  fun a b => if a.val ≤ i then (if a = b then 1 else 0)
    else if b.val ≤ i then 0
    else bidiagonalInverseEntry (μ^i*y) q (a.val-(i+1)) (b.val-(i+1))

theorem shiftedBlock_row_fixed (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val ≤ i) :
    shiftedBlock N i μ y q a b = if a = b then 1 else 0 := by
  simp [shiftedBlock, h]

theorem shiftedBlock_above (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val < b.val) : shiftedBlock N i μ y q a b = 0 := by
  have hne : a ≠ b := by intro he; have := congrArg Fin.val he; omega
  by_cases ha : a.val ≤ i
  · simp [shiftedBlock, ha, hne]
  · have hb : ¬ b.val ≤ i := by omega
    have ht : a.val-(i+1) < b.val-(i+1) := by omega
    simp [shiftedBlock, ha, hb, inverseEntry_above (μ^i*y) q _ _ ht]

theorem shiftedBlock_diagonal (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N) :
    shiftedBlock N i μ y q a a = 1 := by
  by_cases ha : a.val ≤ i
  · simp [shiftedBlock, ha]
  · simp [shiftedBlock, ha, inverseEntry_diagonal]

noncomputable def blockProduct (N : ℕ) (μ y : S) (q : ℕ → S) : ℕ → Matrix (Fin N) (Fin N) S
  | 0 => 1
  | i+1 => shiftedBlock N i μ y q * blockProduct N μ y q i

theorem blockProduct_row_step_fixed (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val ≤ i) :
    blockProduct N μ y q (i+1) a b = blockProduct N μ y q i a b := by
  rw [blockProduct]
  simp [Matrix.mul_apply, shiftedBlock, h]

theorem blockProduct_row_stable (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val ≤ i) :
    blockProduct N μ y q (i+1) a b = blockProduct N μ y q (a.val+1) a b := by
  induction i with
  | zero =>
    have ha : a.val = 0 := by omega
    simp [ha]
  | succ i ih =>
    by_cases hi : a.val ≤ i
    · rw [blockProduct_row_step_fixed N (i+1) μ y q a b (by omega), ih hi]
    · have he : a.val = i+1 := by omega
      simp [he]

theorem blockProduct_above (N i : ℕ) (μ y : S) (q : ℕ → S)
    (a b : Fin N) (h : a.val < b.val) : blockProduct N μ y q i a b = 0 := by
  induction i generalizing a b with
  | zero =>
    have hne : a ≠ b := by intro he; have := congrArg Fin.val he; omega
    simp [blockProduct, hne]
  | succ i ih =>
    rw [blockProduct, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hax : a.val < x.val
    · rw [shiftedBlock_above N i μ y q a x hax, zero_mul]
    · have hxb : x.val < b.val := by omega
      rw [ih x b hxb, mul_zero]

theorem blockProduct_diagonal (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N) :
    blockProduct N μ y q i a a = 1 := by
  induction i with
  | zero => simp [blockProduct]
  | succ i ih =>
    rw [blockProduct, Matrix.mul_apply]
    calc
      (∑ x : Fin N, shiftedBlock N i μ y q a x * blockProduct N μ y q i x a) =
          shiftedBlock N i μ y q a a * blockProduct N μ y q i a a := by
        apply Finset.sum_eq_single a
        · intro x hx hne
          have hval : x.val ≠ a.val := by intro he; apply hne; exact Fin.ext he
          by_cases hax : a.val < x.val
          · rw [shiftedBlock_above N i μ y q a x hax, zero_mul]
          · have hxa : x.val < a.val := by omega
            rw [blockProduct_above N i μ y q x a hxa, mul_zero]
        · simp
      _ = 1 := by rw [shiftedBlock_diagonal, ih]; simp

theorem blockProduct_stable_step (N i : ℕ) (μ y : S) (q : ℕ → S) (h : N ≤ i) :
    blockProduct N μ y q (i+1) = blockProduct N μ y q i := by
  ext a b
  exact blockProduct_row_step_fixed N i μ y q a b (by have := a.isLt; omega)

theorem blockProduct_stable (N i : ℕ) (μ y : S) (q : ℕ → S) :
    blockProduct N μ y q (N+i) = blockProduct N μ y q N := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show N+(i+1) = (N+i)+1 by omega,
      blockProduct_stable_step N (N+i) μ y q (by omega), ih]

theorem shiftedBlock_shift (N i : ℕ) (μ y : S) (q : ℕ → S) (a b : Fin N) :
    shiftedBlock (N+1) (i+1) μ y q a.succ b.succ = shiftedBlock N i μ (μ*y) q a b := by
  have hpow : μ^(i+1)*y = μ^i*(μ*y) := by rw [pow_succ]; ring
  have ha : (a.succ : Fin (N+1)).val ≤ i+1 ↔ a.val ≤ i := by simp
  have hb : (b.succ : Fin (N+1)).val ≤ i+1 ↔ b.val ≤ i := by simp
  have hsuba : (a.succ : Fin (N+1)).val - (i+1+1) = a.val-(i+1) := by simp
  have hsubb : (b.succ : Fin (N+1)).val - (i+1+1) = b.val-(i+1) := by simp
  simp only [shiftedBlock, ha, hb, Fin.succ_inj, hsuba, hsubb, hpow]

noncomputable def tailProduct (N : ℕ) (μ y : S) (q : ℕ → S) : ℕ → Matrix (Fin (N+1)) (Fin (N+1)) S
  | 0 => 1
  | i+1 => shiftedBlock (N+1) (i+1) μ y q * tailProduct N μ y q i

theorem shiftedBlock_succ_zero (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N) :
    shiftedBlock (N+1) (i+1) μ y q a.succ 0 = 0 := by
  simp [shiftedBlock, Fin.succ_ne_zero]

theorem tailProduct_shift (N i : ℕ) (μ y : S) (q : ℕ → S) (a b : Fin N) :
    tailProduct N μ y q i a.succ b.succ = blockProduct N μ (μ*y) q i a b := by
  induction i generalizing a b with
  | zero => simp [tailProduct, blockProduct, Matrix.one_apply, Fin.succ_inj]
  | succ i ih =>
    rw [tailProduct, blockProduct, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [shiftedBlock_succ_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro x hx
    rw [shiftedBlock_shift, ih x b]

theorem blockProduct_split_head (N i : ℕ) (μ y : S) (q : ℕ → S) :
    blockProduct (N+1) μ y q (i+1) =
      tailProduct N μ y q i * shiftedBlock (N+1) 0 μ y q := by
  induction i with
  | zero => simp [blockProduct, tailProduct]
  | succ i ih =>
    rw [blockProduct, tailProduct, ih, Matrix.mul_assoc]

theorem shiftedBlock_zero_succ (N : ℕ) (μ y : S) (q : ℕ → S) (b : Fin N) :
    shiftedBlock (N+1) 0 μ y q 0 b.succ = 0 := by
  simp [shiftedBlock, Ne.symm (Fin.succ_ne_zero b)]

theorem shiftedBlock_zero_tail (N : ℕ) (μ y : S) (q : ℕ → S) (a b : Fin N) :
    shiftedBlock (N+1) 0 μ y q a.succ b.succ = bidiagonalInverseEntry y q a.val b.val := by
  simp [shiftedBlock]

theorem blockProduct_row_formula_scaled (N i : ℕ) (μ y : S) (q : ℕ → S) (a b : Fin N) :
    blockProduct (N+1) μ y q (i+1) a.succ b.succ =
      ∑ j : Fin N, blockProduct N μ (μ*y) q i a j * bidiagonalInverseEntry y q j.val b.val := by
  rw [blockProduct_split_head, Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [shiftedBlock_zero_succ, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [tailProduct_shift, shiftedBlock_zero_tail]

theorem inverseEntry_scale (z t : S) (q : ℕ → S) (a b : ℕ) :
    bidiagonalInverseEntry (t*z) q a b = t^(a-b) * bidiagonalInverseEntry z q a b := by
  unfold bidiagonalInverseEntry
  by_cases h : b ≤ a
  · simp only [h, ite_true, mul_pow]
    ring
  · simp [h]

theorem shiftedBlock_scale (N i : ℕ) (μ y t : S) (q : ℕ → S) (a b : Fin N) :
    shiftedBlock N i μ (t*y) q a b = t^(a.val-b.val) * shiftedBlock N i μ y q a b := by
  by_cases hab : a.val < b.val
  · rw [shiftedBlock_above _ _ _ _ _ _ _ hab, shiftedBlock_above _ _ _ _ _ _ _ hab, mul_zero]
  · by_cases ha : a.val ≤ i
    · rw [shiftedBlock_row_fixed N i μ (t*y) q a b ha, shiftedBlock_row_fixed N i μ y q a b ha]
      by_cases he : a = b
      · subst b; simp
      · simp [he]
    · by_cases hb : b.val ≤ i
      · simp [shiftedBlock, ha, hb]
      · have hsub : (a.val-(i+1))-(b.val-(i+1)) = a.val-b.val := by omega
        have hmul : μ^i*(t*y) = t*(μ^i*y) := by ring
        simp only [shiftedBlock, ha, hb, ite_false, hmul, inverseEntry_scale, hsub]

theorem blockProduct_scale (N i : ℕ) (μ y t : S) (q : ℕ → S) (a b : Fin N) :
    blockProduct N μ (t*y) q i a b = t^(a.val-b.val) * blockProduct N μ y q i a b := by
  induction i generalizing a b with
  | zero =>
    by_cases h : a = b
    · subst b; simp [blockProduct]
    · simp [blockProduct, h]
  | succ i ih =>
    rw [blockProduct, blockProduct, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [shiftedBlock_scale, ih]
    by_cases hax : a.val < x.val
    · rw [shiftedBlock_above N i μ y q a x hax]
      simp
    · by_cases hxb : x.val < b.val
      · rw [blockProduct_above N i μ y q x b hxb]
        simp
      · have hexp : (a.val-x.val) + (x.val-b.val) = a.val-b.val := by omega
        have hpow : t^(a.val-x.val)*t^(x.val-b.val) = t^(a.val-b.val) := by
          rw [← pow_add, hexp]
        calc
          t^(a.val-x.val) * shiftedBlock N i μ y q a x *
              (t^(x.val-b.val) * blockProduct N μ y q i x b) =
            (t^(a.val-x.val)*t^(x.val-b.val)) *
              (shiftedBlock N i μ y q a x * blockProduct N μ y q i x b) := by ring
          _ = _ := by rw [hpow]

noncomputable def matrixEntry (μ y : S) (q : ℕ → S) (n k : ℕ) : S :=
  if h : k ≤ n then blockProduct (n+1) μ y q (n+1) ⟨n, by omega⟩ ⟨k, by omega⟩ else 0

theorem matrixEntry_diagonal (μ y : S) (q : ℕ → S) (n : ℕ) : matrixEntry μ y q n n = 1 := by
  simp [matrixEntry, blockProduct_diagonal]

theorem shiftedBlock_column_zero (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N)
    (ha : a.val ≠ 0) : shiftedBlock N i μ y q a ⟨0, by have := a.isLt; omega⟩ = 0 := by
  by_cases h : a.val ≤ i
  · have hne : a ≠ (⟨0, by have := a.isLt; omega⟩ : Fin N) := by
      intro he
      have hv := congrArg Fin.val he
      simp only at hv
      exact ha hv
    simp [shiftedBlock, h, hne]
  · simp [shiftedBlock, h]

theorem blockProduct_column_zero (N i : ℕ) (μ y : S) (q : ℕ → S) (a : Fin N)
    (ha : a.val ≠ 0) : blockProduct N μ y q i a ⟨0, by have := a.isLt; omega⟩ = 0 := by
  induction i generalizing a with
  | zero =>
    have hne : a ≠ (⟨0, by have := a.isLt; omega⟩ : Fin N) := by
      intro he
      have hv := congrArg Fin.val he
      exact ha hv
    simp [blockProduct, hne]
  | succ i ih =>
    rw [blockProduct, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj0 : j.val = 0
    · have he : j = (⟨0, by have := a.isLt; omega⟩ : Fin N) := Fin.ext hj0
      rw [he, shiftedBlock_column_zero N i μ y q a ha, zero_mul]
    · rw [ih j hj0, mul_zero]

theorem matrixEntry_zero (μ y : S) (q : ℕ → S) (n : ℕ) (hn : 1 ≤ n) :
    matrixEntry μ y q n 0 = 0 := by
  simp only [matrixEntry, Nat.zero_le, dif_pos]
  exact blockProduct_column_zero (n+1) (n+1) μ y q ⟨n, by omega⟩ (by simp; omega)

theorem matrixEntry_row_fin (μ y : S) (q : ℕ → S) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    matrixEntry μ y q n k =
      ∑ j : Fin n, μ^((n-1)-j.val) * matrixEntry μ y q (n-1) j.val *
        bidiagonalInverseEntry y q j.val (k-1) := by
  let a : Fin n := ⟨n-1, by omega⟩
  let b : Fin n := ⟨k-1, by omega⟩
  have ha : a.succ = (⟨n, by omega⟩ : Fin (n+1)) := by apply Fin.ext; simp [a]; omega
  have hb : b.succ = (⟨k, by omega⟩ : Fin (n+1)) := by apply Fin.ext; simp [b]; omega
  unfold matrixEntry
  rw [dif_pos hkn, ← ha, ← hb, blockProduct_row_formula_scaled]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j.val ≤ n-1 := by have := j.isLt; omega
  rw [dif_pos hjle, blockProduct_scale]
  cases n with
  | zero => omega
  | succ n => simp [a, b]

theorem matrixEntry_row_formula (μ y : S) (q : ℕ → S) (n k : ℕ)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    matrixEntry μ y q n k = rowSum μ y q (matrixEntry μ y q (n-1)) n k := by
  rw [matrixEntry_row_fin μ y q n k (by omega) hk hkn]
  let f : ℕ → S := fun j => μ^((n-1)-j) * matrixEntry μ y q (n-1) j *
    bidiagonalInverseEntry y q j (k-1)
  change (∑ j : Fin n, f j.val) = rowSum μ y q (matrixEntry μ y q (n-1)) n k
  rw [Fin.sum_univ_eq_sum_range]
  have hsub : Finset.Icc (k-1) (n-1) ⊆ Finset.range n := by
    intro j hj
    have h := Finset.mem_Icc.mp hj
    simp only [Finset.mem_range]
    omega
  have hrestrict : (∑ j ∈ Finset.Icc (k-1) (n-1), f j) = ∑ j ∈ Finset.range n, f j := by
    apply Finset.sum_subset hsub
    intro j hj hjnot
    have hjn := Finset.mem_range.mp hj
    have hjk : j < k-1 := by
      simp only [Finset.mem_Icc, not_and_or] at hjnot
      omega
    simp [f, inverseEntry_above y q j (k-1) hjk]
  rw [← hrestrict]
  unfold rowSum
  apply Finset.sum_bij (fun j _ => j+1)
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro a ha b hb h
    omega
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    refine ⟨j-1, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hjk : k-1 ≤ j := hj'.1
    have he1 : n-(j+1) = n-1-j := by omega
    have he2 : j+1-k = j-(k-1) := by omega
    have he3 : k-1+1 = k := by omega
    have he4 : (j+1)-1 = j := by omega
    simp only [f, rowTerm, bidiagonalInverseEntry, hjk, ite_true, he1, he2, he3, he4]
    ring

theorem matrixEntry_eq_pathEntry (μ y : S) (q : ℕ → S) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    matrixEntry μ y q n k = pathEntry μ y q n k := by
  apply row_formula_implies_paths μ y q (matrixEntry μ y q)
  · intro n hn
    exact matrixEntry_diagonal μ y q n
  · exact matrixEntry_zero μ y q
  · exact matrixEntry_row_formula μ y q
  · exact hn
  · exact hk
  · exact hkn

theorem matrixEntry_eq_labelledPathSum (r s μ y : S) (n k : ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    matrixEntry μ y (quantum r s) n k = labelledPathSum r s μ y (n-1) (n-k) := by
  rw [matrixEntry_eq_pathEntry μ y (quantum r s) n k hn hk hkn,
    labelledPathSum_eq_pathSum]
  rfl

end Ring


-- Pair counts are computed with arcs in decreasing order of their right endpoint.
-- Pending counts track interactions with still-open arcs during the decoding.
def pointArcCount (F : ℕ → (ℕ × ℕ) → ℕ) (x : ℕ) (arcs : List (ℕ × ℕ)) : ℕ :=
  (arcs.map (F x)).sum

def pendingCount (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ)) : ℕ :=
  (opens.map (fun x => pointArcCount F x arcs)).sum

def pairCount (F : ℕ → (ℕ × ℕ) → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e::es => pointArcCount F e.1 es + pairCount F es

def stateCount (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ) (arcs : List (ℕ × ℕ)) : ℕ :=
  pairCount F arcs + pendingCount F opens arcs

theorem pending_add_arc (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ)
    (e : ℕ × ℕ) (arcs : List (ℕ × ℕ)) :
    pendingCount F opens (e::arcs) = (opens.map (fun x => F x e)).sum + pendingCount F opens arcs := by
  induction opens with
  | nil => simp [pendingCount]
  | cons x xs ih =>
    simp only [pendingCount, List.map_cons, List.sum_cons, pointArcCount] at *
    omega

theorem state_close (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ)
    (arcs : List (ℕ × ℕ)) (i t : ℕ) (hi : i < opens.length) :
    let x := opens[i]
    stateCount F (opens.eraseIdx i) ((x,t)::arcs) =
      stateCount F opens arcs + ((opens.eraseIdx i).map (fun z => F z (x,t))).sum := by
  have hp := (List.getElem_cons_eraseIdx_perm hi).map (fun x => pointArcCount F x arcs)
  have heq := hp.sum_eq
  simp only [List.map_cons, List.sum_cons] at heq
  simp only [stateCount, pairCount, pending_add_arc]
  unfold pendingCount at *
  omega


def crossContribution (z : ℕ) (e : ℕ × ℕ) : ℕ := if e.1 < z ∧ z < e.2 then 1 else 0

def nestContribution (z : ℕ) (e : ℕ × ℕ) : ℕ := if z < e.1 then 1 else 0

def alignContribution (z : ℕ) (e : ℕ × ℕ) : ℕ := if e.2 < z then 1 else 0

theorem indicator_sum (xs : List ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (xs.map (fun x => if P x then 1 else 0)).sum = (xs.filter P).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases hx : P x <;> simp [hx, ih, Nat.add_comm]

theorem sum_erase_of_zero (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (f : ℕ → ℕ) (hz : f xs[i] = 0) :
    ((xs.eraseIdx i).map f).sum = (xs.map f).sum := by
  have he := ((List.getElem_cons_eraseIdx_perm hi).map f).sum_eq
  simp only [List.map_cons, List.sum_cons, hz, zero_add] at he
  exact he

theorem cross_open_sum (xs : List ℕ) (x t : ℕ) (hxs : ∀ z ∈ xs, z < t) :
    (xs.map (fun z => crossContribution z (x,t))).sum = (xs.filter (x < ·)).length := by
  have hmap : xs.map (fun z => crossContribution z (x,t)) =
      xs.map (fun z => if x < z then 1 else 0) := by
    apply List.map_congr_left
    intro z hz
    simp [crossContribution, hxs z hz]
  rw [hmap, indicator_sum]

theorem nest_open_sum (xs : List ℕ) (x t : ℕ) :
    (xs.map (fun z => nestContribution z (x,t))).sum = (xs.filter (· < x)).length := by
  simpa [nestContribution] using indicator_sum xs (fun z => z < x)

theorem align_open_sum (xs : List ℕ) (x t : ℕ) (hxs : ∀ z ∈ xs, z < t) :
    (xs.map (fun z => alignContribution z (x,t))).sum = 0 := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have hz := hxs z (by simp)
    have hz' : ∀ v ∈ zs, v < t := fun v hv => hxs v (by simp [hv])
    have htail := ih hz'
    simp [alignContribution] at htail
    simp [alignContribution, Nat.not_lt_of_ge (Nat.le_of_lt hz), htail]


theorem state_down_counts {u d : ℕ} (p : Path u d) (l : Labels p) (h : d < u)
    (i : Fin (u-d)) :
    let p' := Path.down p h
    let l' : Labels p' := (l,i)
    stateCount crossContribution (openEndpoints p' l') (closedArcs p' l') =
      stateCount crossContribution (openEndpoints p l) (closedArcs p l) + (u-d-1-i.val) ∧
    stateCount nestContribution (openEndpoints p' l') (closedArcs p' l') =
      stateCount nestContribution (openEndpoints p l) (closedArcs p l) + i.val ∧
    stateCount alignContribution (openEndpoints p' l') (closedArcs p' l') =
      stateCount alignContribution (openEndpoints p l) (closedArcs p l) := by
  let xs := openEndpoints p l
  have hi : i.val < xs.length := by dsimp [xs]; rw [openEndpoints_length]; exact i.isLt
  have hi0 : i.val < (openEndpoints p l).length := hi
  have hget : xs.getD i.val 0 = xs[i.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  have hxs : ∀ z ∈ xs, z < u+d := openEndpoints_before p l
  have hx : xs[i.val] < u+d := hxs _ (List.getElem_mem hi)
  have hc : ((xs.eraseIdx i.val).map (fun z => crossContribution z (xs[i.val],u+d))).sum = u-d-1-i.val := by
    rw [sum_erase_of_zero xs i.val hi _ (by simp [crossContribution]), cross_open_sum xs _ _ hxs]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0] using (closing_rank_counts p l i).2
  have hn : ((xs.eraseIdx i.val).map (fun z => nestContribution z (xs[i.val],u+d))).sum = i.val := by
    rw [sum_erase_of_zero xs i.val hi _ (by simp [nestContribution]), nest_open_sum]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0] using (closing_rank_counts p l i).1
  have ha : ((xs.eraseIdx i.val).map (fun z => alignContribution z (xs[i.val],u+d))).sum = 0 := by
    apply align_open_sum
    intro z hz
    exact hxs z (List.mem_of_mem_eraseIdx hz)
  have hc' := state_close crossContribution xs (closedArcs p l) i.val (u+d) hi
  have hn' := state_close nestContribution xs (closedArcs p l) i.val (u+d) hi
  have ha' := state_close alignContribution xs (closedArcs p l) i.val (u+d) hi
  simp only [hc] at hc'
  simp only [hn] at hn'
  simp only [ha, Nat.add_zero] at ha'
  simpa [openEndpoints, closedArcs, xs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0] using And.intro hc' (And.intro hn' ha')


theorem state_open (F : ℕ → (ℕ × ℕ) → ℕ) (opens : List ℕ)
    (arcs : List (ℕ × ℕ)) (t : ℕ) :
    stateCount F (opens ++ [t]) arcs = stateCount F opens arcs + pointArcCount F t arcs := by
  simp [stateCount, pendingCount, Nat.add_assoc]

theorem pointArcCount_of_all (F : ℕ → (ℕ × ℕ) → ℕ) (arcs : List (ℕ × ℕ))
    (x c : ℕ) (h : ∀ e ∈ arcs, F x e = c) : pointArcCount F x arcs = arcs.length * c := by
  induction arcs with
  | nil => simp [pointArcCount]
  | cons e es ih =>
    have he := h e (by simp)
    have hes : ∀ e ∈ es, F x e = c := fun e he => h e (by simp [he])
    simp only [pointArcCount, List.map_cons, List.sum_cons] at *
    simp [he, ih hes, Nat.succ_mul, Nat.add_comm]

theorem state_up_counts {u d : ℕ} (p : Path u d) (l : Labels p) :
    let p' := Path.up p
    stateCount crossContribution (openEndpoints p' l) (closedArcs p' l) =
      stateCount crossContribution (openEndpoints p l) (closedArcs p l) ∧
    stateCount nestContribution (openEndpoints p' l) (closedArcs p' l) =
      stateCount nestContribution (openEndpoints p l) (closedArcs p l) ∧
    stateCount alignContribution (openEndpoints p' l) (closedArcs p' l) =
      stateCount alignContribution (openEndpoints p l) (closedArcs p l) + d := by
  have hb := closedArcs_before p l
  have ho := closedArcs_ordered p l
  have hc : pointArcCount crossContribution (u+d) (closedArcs p l) = 0 := by
    apply (pointArcCount_of_all _ _ _ 0 ?_).trans (by simp)
    intro e he
    have he' := hb e he
    simp [crossContribution, Nat.not_lt_of_ge (Nat.le_of_lt he')]
  have hn : pointArcCount nestContribution (u+d) (closedArcs p l) = 0 := by
    apply (pointArcCount_of_all _ _ _ 0 ?_).trans (by simp)
    intro e he
    have he' := hb e he
    have he'' := ho e he
    simp [nestContribution, show ¬ u+d < e.1 by omega]
  have ha : pointArcCount alignContribution (u+d) (closedArcs p l) = d := by
    rw [pointArcCount_of_all _ _ _ 1 (by
      intro e he
      simp [alignContribution, hb e he]), closedArcs_length]
    simp
  have hc' := state_open crossContribution (openEndpoints p l) (closedArcs p l) (u+d)
  have hn' := state_open nestContribution (openEndpoints p l) (closedArcs p l) (u+d)
  have ha' := state_open alignContribution (openEndpoints p l) (closedArcs p l) (u+d)
  simp only [hc, Nat.add_zero] at hc'
  simp only [hn, Nat.add_zero] at hn'
  rw [ha] at ha'
  simpa [openEndpoints, closedArcs] using And.intro hc' (And.intro hn' ha')


theorem labelsWeight_statistics {R : Type*} [CommSemiring R] (r s μ y : R)
    {u d : ℕ} (p : Path u d) (l : Labels p) :
    labelsWeight r s μ y p l =
      r^(stateCount crossContribution (openEndpoints p l) (closedArcs p l)) *
      s^(stateCount nestContribution (openEndpoints p l) (closedArcs p l)) *
      μ^(stateCount alignContribution (openEndpoints p l) (closedArcs p l)) * y^d := by
  induction p with
  | empty => simp [labelsWeight, openEndpoints, closedArcs, stateCount, pairCount, pendingCount]
  | @up u d p ih =>
    change Labels p at l
    have hs := state_up_counts p l
    simp only [labelsWeight, ih l, hs.1, hs.2.1, hs.2.2, pow_add]
    ring
  | @down u d p h ih =>
    change Labels p × Fin (u-d) at l
    have hs := state_down_counts p l.1 h l.2
    simp only [labelsWeight, ih l.1, hs.1, hs.2.1, hs.2.2, pow_add, pow_succ]
    ring


theorem complete_weight_statistics {R : Type*} [CommSemiring R] (r s μ y : R)
    {u : ℕ} (p : Path u u) (l : Labels p) :
    labelsWeight r s μ y p l =
      r^(pairCount crossContribution (closedArcs p l)) *
      s^(pairCount nestContribution (closedArcs p l)) *
      μ^(pairCount alignContribution (closedArcs p l)) * y^u := by
  have he : openEndpoints p l = [] := List.eq_nil_of_length_eq_zero (by
    rw [openEndpoints_length]; omega)
  simpa [he, stateCount, pendingCount] using labelsWeight_statistics r s μ y p l


@[instance_reducible] noncomputable def pathFintype (u d : ℕ) : Fintype (Path u d) :=
  Fintype.ofList (paths u d).toList (by intro p; simpa using paths_complete u d p)

@[instance_reducible] noncomputable def decoratedFintype (u d : ℕ) : Fintype (DecoratedPath u d) := by
  letI := pathFintype u d
  letI : (p : Path u d) → Fintype (Labels p) := labelsFintype
  change Fintype (Σ p : Path u d, Labels p)
  exact inferInstance

-- Canonical representatives list each matching by decreasing right endpoint.
noncomputable def matchingFinset (u : ℕ) : Finset (List (ℕ × ℕ)) := by
  classical
  letI := decoratedFintype u u
  exact (Finset.univ : Finset (DecoratedPath u u)).image decodeMatching

theorem mem_matchingFinset {u : ℕ} (arcs : List (ℕ × ℕ)) :
    arcs ∈ matchingFinset u ↔
      (arcEndpoints arcs).Perm (List.range (2*u)) ∧
      (∀ e ∈ arcs, e.1 < e.2) ∧
      arcs.Pairwise (fun a b => b.2 < a.2) := by
  classical
  constructor
  · intro h
    simp only [matchingFinset, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨⟨p,l⟩, rfl⟩ := h
    exact ⟨(completePath_matching p l).2.1, (completePath_matching p l).2.2, closedArcs_sorted p l⟩
  · rintro ⟨hpart, hord, hs⟩
    obtain ⟨⟨p,l⟩, hp⟩ := decodeMatching_surjective arcs hpart hord
    have heq : decodeMatching ⟨p,l⟩ = arcs := by
      apply List.Perm.eq_of_pairwise (le := fun a b => b.2 < a.2) ?_ (closedArcs_sorted p l) hs hp
      intro a b ha hb hab hba
      omega
    simp only [matchingFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨p,l⟩, heq⟩


noncomputable def matchingWeight {R : Type*} [CommSemiring R]
    (r s μ y : R) (u : ℕ) (arcs : List (ℕ × ℕ)) : R :=
  r^(pairCount crossContribution arcs) * s^(pairCount nestContribution arcs) *
    μ^(pairCount alignContribution arcs) * y^u

theorem matching_sum_eq_labelled {R : Type*} [CommSemiring R] (r s μ y : R) (u : ℕ) :
    ∑ arcs ∈ matchingFinset u, matchingWeight r s μ y u arcs = labelledPathSum r s μ y u u := by
  classical
  let : Fintype (Path u u) := pathFintype u u
  let : (p : Path u u) → Fintype (Labels p) := labelsFintype
  let : Fintype (DecoratedPath u u) := decoratedFintype u u
  unfold matchingFinset
  rw [Finset.sum_image (fun a _ b _ h => decodeMatching_injective h)]
  have hweight : ∀ p : DecoratedPath u u,
      matchingWeight r s μ y u (decodeMatching p) = labelsWeight r s μ y p.1 p.2 := by
    intro ⟨p,l⟩
    exact (complete_weight_statistics r s μ y p l).symm
  simp_rw [hweight]
  change (∑ x : Σ p : Path u u, Labels p, labelsWeight r s μ y x.1 x.2) = _
  rw [Fintype.sum_sigma']
  unfold labelledPathSum
  have huniv : (Finset.univ : Finset (Path u u)) = paths u u := by
    ext p
    simp [paths_complete]
  rw [huniv]


theorem gilmore_conjecture {R : Type*} [CommRing R] (r s μ y : R) (n : ℕ) (hn : 1 ≤ n) :
    matrixEntry μ y (quantum r s) n 1 =
      ∑ arcs ∈ matchingFinset (n-1), matchingWeight r s μ y (n-1) arcs := by
  rw [matrixEntry_eq_labelledPathSum r s μ y n 1 hn (by omega) (by omega)]
  exact (matching_sum_eq_labelled r s μ y (n-1)).symm


theorem contribution_semantics (e f : ℕ × ℕ)
    (he : e.1 < e.2) (hf : f.1 < f.2) (hclose : f.2 < e.2) :
    (crossContribution e.1 f = 1 ↔ f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2) ∧
    (nestContribution e.1 f = 1 ↔ e.1 < f.1 ∧ f.1 < f.2 ∧ f.2 < e.2) ∧
    (alignContribution e.1 f = 1 ↔ f.1 < f.2 ∧ f.2 < e.1 ∧ e.1 < e.2) := by
  simp [crossContribution, nestContribution, alignContribution, he, hf, hclose]

theorem original_conjecture {R : Type*} [CommRing R] (r s : R) (n : ℕ) (hn : 1 ≤ n) :
    matrixEntry 1 1 (quantum r s) n 1 =
      ∑ arcs ∈ matchingFinset (n-1),
        r^(pairCount crossContribution arcs) * s^(pairCount nestContribution arcs) := by
  simpa [matchingWeight] using gilmore_conjecture r s (1 : R) 1 n hn


end GilmoreCrossingNesting
end

-- ===== from lean/Conjectures/JohnsonPfaffianMatching.lean =====
section
namespace JohnsonPfaffian
open GilmoreCrossingNesting

noncomputable def matchingPfaffian (u : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ M ∈ matchingFinset u, (-1:ℝ)^(pairCount crossContribution M) * edgeProduct w M

theorem matchingPfaffian_diagonal_scale (u : ℕ) (d : ℕ → ℝ) (w : ℕ → ℕ → ℝ) :
    matchingPfaffian u (fun i j => d i*d j*w i j) =
      ((List.range (2*u)).map d).prod * matchingPfaffian u w := by
  unfold matchingPfaffian
  apply diagonal_signed_matching_sum_scale
  intro M hM
  have hh := ((mem_matchingFinset (u := u) (arcs := M)).mp hM).1
  exact hh
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianSmall.lean =====
section
namespace JohnsonPfaffian
open GilmoreCrossingNesting

theorem matchingFinset_two : matchingFinset 2 =
    {[(2,3),(0,1)], [(1,3),(0,2)], [(0,3),(1,2)]} := by
  classical
  ext M
  rw [mem_matchingFinset]
  constructor
  · rintro ⟨hp, ho, hs⟩
    have hlen := hp.length_eq
    rw [arcEndpoints_length, List.length_range] at hlen
    have hm : M.length = 2 := by omega
    cases M with
    | nil => simp at hm
    | cons e es =>
      cases es with
      | nil => simp at hm
      | cons d tail =>
        cases tail with
        | cons z zs => simp at hm
        | nil =>
          rcases e with ⟨a,b⟩
          rcases d with ⟨c,d⟩
          simp only [arcEndpoints,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hp
          have hbnd (v : ℕ) (hv : v∈[a,b,c,d]) : v<4 := by
            have hv' : v∈List.range (2*2) := hp.mem_iff.mp hv
            simpa using hv'
          have ha : a<4 := hbnd a (by simp)
          have hb : b<4 := hbnd b (by simp)
          have hc : c<4 := hbnd c (by simp)
          have hd : d<4 := hbnd d (by simp)
          have hn : ([a,b,c,d] : List ℕ).Nodup := hp.nodup_iff.mpr (by decide)
          simp at hn
          simp at ho
          simp at hs
          have hb3 : b=3 := by omega
          subst b
          interval_cases a <;> interval_cases c <;> interval_cases d <;> simp_all
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide

theorem matchingPfaffian_two (w : ℕ → ℕ → ℝ) :
    matchingPfaffian 2 w = w 0 1*w 2 3-w 0 2*w 1 3+w 0 3*w 1 2 := by
  simp [matchingPfaffian, matchingFinset_two, edgeProduct, pairCount, pointArcCount, crossContribution]
  ring

theorem actual_four_node_source (f : ℝ → ℝ) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (f x)))
    (nodes : ℕ → ℝ) (hnodes : StrictMono nodes) :
    let p := matchingPfaffian 2 (fun i j => f (nodes j-nodes i))
    f (nodes 1-nodes 0)*f (nodes 3-nodes 2) ≤ p ∧
    f (nodes 2-nodes 0)*f (nodes 3-nodes 1) ≤ p ∧
    f (nodes 3-nodes 0)*f (nodes 2-nodes 1) ≤ p := by
  have hh := four_node_source_conjecture f hf hanti hconv (nodes 0) (nodes 1) (nodes 2) (nodes 3)
    (hnodes (by omega)) (hnodes (by omega)) (hnodes (by omega))
  simpa [pfaffian4, matchingPfaffian_two] using hh
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianRotation.lean =====
section
namespace JohnsonPfaffian

def rotateVertex (n x : ℕ) : ℕ := if x+1=n then 0 else x+1

def crosses (a b c d : ℕ) : Prop := (a< c ∧ c< b ∧ b< d) ∨ (c< a ∧ a< d ∧ d< b)

theorem crossing_rotate (n a b c d : ℕ) (ha : a< b) (hc : c< d)
    (hb : b< n) (hd : d< n) :
    crosses a b c d ↔ crosses
      (min (rotateVertex n a) (rotateVertex n b)) (max (rotateVertex n a) (rotateVertex n b))
      (min (rotateVertex n c) (rotateVertex n d)) (max (rotateVertex n c) (rotateVertex n d)) := by
  unfold crosses rotateVertex
  simp only [min_def, max_def]
  split_ifs <;> omega

instance crossesDecidable (a b c d : ℕ) : Decidable (crosses a b c d) := by
  unfold crosses
  infer_instance

def edgeCross (e f : ℕ × ℕ) : ℕ := if crosses e.1 e.2 f.1 f.2 then 1 else 0

def crossingCount : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e::es => (es.map (edgeCross e)).sum + crossingCount es

def rotateEdge (n : ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  (min (rotateVertex n e.1) (rotateVertex n e.2), max (rotateVertex n e.1) (rotateVertex n e.2))

theorem crosses_comm (a b c d : ℕ) : crosses a b c d ↔ crosses c d a b := by
  unfold crosses
  tauto

theorem edgeCross_comm (e f : ℕ × ℕ) : edgeCross e f = edgeCross f e := by
  simp only [edgeCross, crosses_comm]

theorem crossingCount_perm {M N : List (ℕ × ℕ)} (h : M.Perm N) : crossingCount M = crossingCount N := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    simp only [crossingCount]
    rw [(h.map (edgeCross e)).sum_eq, ih]
  | swap e f es =>
    simp only [crossingCount, List.map_cons, List.sum_cons]
    rw [edgeCross_comm e f]
    omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem edgeCross_rotate (n : ℕ) (e f : ℕ × ℕ)
    (he : e.1 < e.2 ∧ e.2 < n) (hf : f.1 < f.2 ∧ f.2 < n) :
    edgeCross (rotateEdge n e) (rotateEdge n f) = edgeCross e f := by
  simp only [edgeCross, rotateEdge, ← crossing_rotate n e.1 e.2 f.1 f.2 he.1 hf.1 he.2 hf.2]

theorem crossingCount_rotate (n : ℕ) (M : List (ℕ × ℕ))
    (hM : ∀ e ∈ M, e.1 < e.2 ∧ e.2 < n) :
    crossingCount (M.map (rotateEdge n)) = crossingCount M := by
  induction M with
  | nil => rfl
  | cons e es ih =>
    have he : e.1 < e.2 ∧ e.2 < n := hM e (by simp)
    have hes : ∀ f ∈ es, f.1 < f.2 ∧ f.2 < n := by
      intro f hf
      exact hM f (by simp [hf])
    simp only [List.map_cons,crossingCount]
    rw [ih hes]
    congr 1
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro f hf
    exact edgeCross_rotate n e f he (hes f hf)

theorem crossingCount_rotate_and_reorder (n : ℕ) (M N : List (ℕ × ℕ))
    (hM : ∀ e ∈ M, e.1 < e.2 ∧ e.2 < n)
    (hN : N.Perm (M.map (rotateEdge n))) : crossingCount N = crossingCount M := by
  rw [crossingCount_perm hN, crossingCount_rotate n M hM]

theorem edgeCross_eq_contribution (e f : ℕ × ℕ)
    (_he : e.1 < e.2) (_hf : f.1 < f.2) (hclose : f.2 < e.2) :
    edgeCross e f = GilmoreCrossingNesting.crossContribution e.1 f := by
  unfold edgeCross GilmoreCrossingNesting.crossContribution
  split_ifs <;> (try unfold crosses at *) <;> omega

theorem crossingCount_eq_pairCount (M : List (ℕ × ℕ))
    (hord : ∀ e ∈ M, e.1 < e.2)
    (hsort : M.Pairwise (fun e f => f.2 < e.2)) :
    crossingCount M = GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M := by
  induction M with
  | nil => rfl
  | cons e es ih =>
    have he : e.1 < e.2 := hord e (by simp)
    have hes : ∀ f ∈ es, f.1 < f.2 := by
      intro f hf
      exact hord f (by simp [hf])
    have hpair := List.pairwise_cons.mp hsort
    simp only [crossingCount,GilmoreCrossingNesting.pairCount,GilmoreCrossingNesting.pointArcCount]
    rw [ih hes hpair.2]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro f hf
    exact edgeCross_eq_contribution e f he (hes f hf) (hpair.1 f hf)

theorem matching_crossings_rotate (u : ℕ) (M N : List (ℕ × ℕ))
    (hM : M ∈ GilmoreCrossingNesting.matchingFinset u)
    (hN : N ∈ GilmoreCrossingNesting.matchingFinset u)
    (hperm : N.Perm (M.map (rotateEdge (2*u)))) :
    GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution N =
      GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M := by
  obtain ⟨hpartM,hordM,hsortM⟩ := (GilmoreCrossingNesting.mem_matchingFinset (u := u) (arcs := M)).mp hM
  obtain ⟨hpartN,hordN,hsortN⟩ := (GilmoreCrossingNesting.mem_matchingFinset (u := u) (arcs := N)).mp hN
  have hvalid : ∀ e ∈ M, e.1 < e.2 ∧ e.2 < 2*u := by
    intro e he
    have he2 : e.2 ∈ GilmoreCrossingNesting.arcEndpoints M := by
      unfold GilmoreCrossingNesting.arcEndpoints
      exact List.mem_flatMap.mpr ⟨e, he, by simp⟩
    have hrange : e.2 ∈ List.range (2*u) := hpartM.mem_iff.mp he2
    exact ⟨hordM e he, List.mem_range.mp hrange⟩
  rw [← crossingCount_eq_pairCount N hordN hsortN, ← crossingCount_eq_pairCount M hordM hsortM]
  exact crossingCount_rotate_and_reorder (2*u) M N hvalid hperm

theorem rotate_range_perm (n : ℕ) : ((List.range n).map (rotateVertex n)).Perm (List.range n) := by
  have hinj : ∀ x ∈ List.range n, ∀ y ∈ List.range n, rotateVertex n x = rotateVertex n y → x = y := by
    intro x hx y hy he
    simp only [List.mem_range] at hx hy
    unfold rotateVertex at he
    split_ifs at he <;> omega
  have hnodup : ((List.range n).map (rotateVertex n)).Nodup := List.Nodup.map_on hinj List.nodup_range
  have hsubset : (List.range n).map (rotateVertex n) ⊆ List.range n := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    simp only [List.mem_range] at hx ⊢
    unfold rotateVertex
    split_ifs <;> omega
  apply (List.subperm_of_subset hnodup hsubset).perm_of_length_le
  simp

theorem rotate_endpoints_perm (n : ℕ) (M : List (ℕ × ℕ)) :
    (GilmoreCrossingNesting.arcEndpoints (M.map (rotateEdge n))).Perm
      ((GilmoreCrossingNesting.arcEndpoints M).map (rotateVertex n)) := by
  induction M with
  | nil => simp [GilmoreCrossingNesting.arcEndpoints]
  | cons e es ih =>
    have hpair : ([min (rotateVertex n e.1) (rotateVertex n e.2), max (rotateVertex n e.1) (rotateVertex n e.2)] : List ℕ).Perm
        [rotateVertex n e.1, rotateVertex n e.2] := by
      by_cases h : rotateVertex n e.1 ≤ rotateVertex n e.2
      · simp [min_eq_left h, max_eq_right h]
      · have hh : rotateVertex n e.2 ≤ rotateVertex n e.1 := le_of_not_ge h
        simp only [min_eq_right hh, max_eq_left hh]
        exact List.Perm.swap _ _ _
    simpa [GilmoreCrossingNesting.arcEndpoints, rotateEdge] using hpair.append ih

theorem rotateVertex_inj (n x y : ℕ) (_hx : x< n) (_hy : y< n)
    (h : rotateVertex n x = rotateVertex n y) : x=y := by
  unfold rotateVertex at h
  split_ifs at h <;> omega

theorem rotateEdge_ordered (n : ℕ) (e : ℕ × ℕ) (he : e.1< e.2 ∧ e.2< n) :
    (rotateEdge n e).1 < (rotateEdge n e).2 := by
  have hne : rotateVertex n e.1 ≠ rotateVertex n e.2 := by
    intro hh
    have heq := rotateVertex_inj n e.1 e.2 (by omega) he.2 hh
    omega
  unfold rotateEdge
  dsimp only
  by_cases h : rotateVertex n e.1 ≤ rotateVertex n e.2
  · rw [min_eq_left h,max_eq_right h]
    omega
  · have hh : rotateVertex n e.2 ≤ rotateVertex n e.1 := le_of_not_ge h
    rw [min_eq_right hh,max_eq_left hh]
    omega

theorem rotated_matching_exists (u : ℕ) (M : List (ℕ × ℕ))
    (hM : M ∈ GilmoreCrossingNesting.matchingFinset u) :
    ∃ N ∈ GilmoreCrossingNesting.matchingFinset u, N.Perm (M.map (rotateEdge (2*u))) := by
  obtain ⟨hpart,hord,hsort⟩ := (GilmoreCrossingNesting.mem_matchingFinset (u := u) (arcs := M)).mp hM
  have hvalid : ∀ e ∈ M, e.1 < e.2 ∧ e.2 < 2*u := by
    intro e he
    have he2 : e.2 ∈ GilmoreCrossingNesting.arcEndpoints M := by
      unfold GilmoreCrossingNesting.arcEndpoints
      exact List.mem_flatMap.mpr ⟨e,he,by simp⟩
    exact ⟨hord e he, List.mem_range.mp (hpart.mem_iff.mp he2)⟩
  have hpart' : (GilmoreCrossingNesting.arcEndpoints (M.map (rotateEdge (2*u)))).Perm (List.range (2*u)) :=
    (rotate_endpoints_perm (2*u) M).trans ((hpart.map (rotateVertex (2*u))).trans (rotate_range_perm (2*u)))
  have hord' : ∀ e ∈ M.map (rotateEdge (2*u)), e.1< e.2 := by
    intro e he
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    exact rotateEdge_ordered (2*u) e' (hvalid e' he')
  obtain ⟨p,hp⟩ := GilmoreCrossingNesting.decodeMatching_surjective (M.map (rotateEdge (2*u))) hpart' hord'
  refine ⟨GilmoreCrossingNesting.decodeMatching p, ?_, hp⟩
  apply (GilmoreCrossingNesting.mem_matchingFinset (u := u) (arcs := GilmoreCrossingNesting.decodeMatching p)).mpr
  exact ⟨(GilmoreCrossingNesting.completePath_matching p.1 p.2).2.1,
    (GilmoreCrossingNesting.completePath_matching p.1 p.2).2.2,
    GilmoreCrossingNesting.closedArcs_sorted p.1 p.2⟩

def unrotateVertex (n x : ℕ) : ℕ := if x=0 then n-1 else x-1

def unrotateEdge (n : ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  (min (unrotateVertex n e.1) (unrotateVertex n e.2), max (unrotateVertex n e.1) (unrotateVertex n e.2))

theorem unrotate_rotateVertex (n x : ℕ) (_hx : x< n) : unrotateVertex n (rotateVertex n x) = x := by
  by_cases h : x+1=n
  · have hn : n-1=x := by omega
    simp [rotateVertex, unrotateVertex, h, hn]
  · simp [rotateVertex, unrotateVertex, h]

theorem unrotate_rotateEdge (n : ℕ) (e : ℕ × ℕ) (he : e.1< e.2 ∧ e.2< n) :
    unrotateEdge n (rotateEdge n e) = e := by
  have h1 : e.1< n := by omega
  have h2 := he.2
  unfold unrotateEdge rotateEdge
  dsimp only
  by_cases h : rotateVertex n e.1 ≤ rotateVertex n e.2
  · rw [min_eq_left h, max_eq_right h, unrotate_rotateVertex n e.1 h1, unrotate_rotateVertex n e.2 h2]
    simp [min_eq_left he.1.le,max_eq_right he.1.le]
  · have hh : rotateVertex n e.2 ≤ rotateVertex n e.1 := le_of_not_ge h
    rw [min_eq_right hh, max_eq_left hh, unrotate_rotateVertex n e.1 h1, unrotate_rotateVertex n e.2 h2]
    simp [min_eq_right he.1.le,max_eq_left he.1.le]

theorem valid_matching_edges (u : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ GilmoreCrossingNesting.matchingFinset u) :
    ∀ e ∈ M, e.1 < e.2 ∧ e.2 < 2*u := by
  obtain ⟨hpart,hord,hsort⟩ := (GilmoreCrossingNesting.mem_matchingFinset (u := u) (arcs := M)).mp hM
  intro e he
  have he2 : e.2 ∈ GilmoreCrossingNesting.arcEndpoints M := by
    unfold GilmoreCrossingNesting.arcEndpoints
    exact List.mem_flatMap.mpr ⟨e,he,by simp⟩
  exact ⟨hord e he, List.mem_range.mp (hpart.mem_iff.mp he2)⟩

noncomputable def rotateMatching (u : ℕ) (M : {M // M ∈ GilmoreCrossingNesting.matchingFinset u}) :
    {M // M ∈ GilmoreCrossingNesting.matchingFinset u} := by
  classical
  let N := Classical.choose (rotated_matching_exists u M.val M.property)
  exact ⟨N, (Classical.choose_spec (rotated_matching_exists u M.val M.property)).1⟩

theorem rotateMatching_spec (u : ℕ) (M : {M // M ∈ GilmoreCrossingNesting.matchingFinset u}) :
    (rotateMatching u M).val.Perm (M.val.map (rotateEdge (2*u))) := by
  exact (Classical.choose_spec (rotated_matching_exists u M.val M.property)).2

theorem unrotate_rotate_list (u : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ GilmoreCrossingNesting.matchingFinset u) :
    (M.map (rotateEdge (2*u))).map (unrotateEdge (2*u)) = M := by
  rw [List.map_map]
  calc
    _ = M.map id := by
      apply List.map_congr_left
      intro e he
      exact unrotate_rotateEdge (2*u) e (valid_matching_edges u M hM e he)
    _ = M := List.map_id M

theorem rotateMatching_injective (u : ℕ) : Function.Injective (rotateMatching u) := by
  intro M N h
  apply Subtype.ext
  have hMN : (M.val.map (rotateEdge (2*u))).Perm (N.val.map (rotateEdge (2*u))) := by
    have hm := rotateMatching_spec u M
    have hn := rotateMatching_spec u N
    have heq : (rotateMatching u M).val = (rotateMatching u N).val := congrArg Subtype.val h
    rw [heq] at hm
    exact hm.symm.trans hn
  have hp := hMN.map (unrotateEdge (2*u))
  rw [unrotate_rotate_list u M.val M.property, unrotate_rotate_list u N.val N.property] at hp
  have hsM := ((GilmoreCrossingNesting.mem_matchingFinset (u := u) (arcs := M.val)).mp M.property).2.2
  have hsN := ((GilmoreCrossingNesting.mem_matchingFinset (u := u) (arcs := N.val)).mp N.property).2.2
  apply List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => b.2 < a.2) ?_ hsM hsN hp
  intro a b ha hb hab hba
  omega

theorem rotateMatching_bijective (u : ℕ) : Function.Bijective (rotateMatching u) := by
  have hinj := rotateMatching_injective u
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

noncomputable def rotateWeight (n : ℕ) (w : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  w (min (unrotateVertex n i) (unrotateVertex n j)) (max (unrotateVertex n i) (unrotateVertex n j))

theorem rotate_weight_edge (n : ℕ) (w : ℕ → ℕ → ℝ) (e : ℕ × ℕ)
    (he : e.1< e.2 ∧ e.2< n) :
    rotateWeight n w (rotateEdge n e).1 (rotateEdge n e).2 = w e.1 e.2 := by
  change w (unrotateEdge n (rotateEdge n e)).1 (unrotateEdge n (rotateEdge n e)).2 = w e.1 e.2
  rw [unrotate_rotateEdge n e he]

theorem rotateMatching_edgeProduct (u : ℕ) (w : ℕ → ℕ → ℝ)
    (M : {M // M ∈ GilmoreCrossingNesting.matchingFinset u}) :
    edgeProduct (rotateWeight (2*u) w) (rotateMatching u M).val = edgeProduct w M.val := by
  unfold edgeProduct
  rw [((rotateMatching_spec u M).map (fun e => rotateWeight (2*u) w e.1 e.2)).prod_eq]
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  exact rotate_weight_edge (2*u) w e (valid_matching_edges u M.val M.property e he)

theorem matchingPfaffian_cyclic_rotation (u : ℕ) (w : ℕ → ℕ → ℝ) :
    matchingPfaffian u (rotateWeight (2*u) w) = matchingPfaffian u w := by
  unfold matchingPfaffian
  symm
  apply Finset.sum_bij (fun M hM => (rotateMatching u ⟨M,hM⟩).val)
  · intro M hM
    exact (rotateMatching u ⟨M,hM⟩).property
  · intro M hM N hN h
    have hh : rotateMatching u ⟨M,hM⟩ = rotateMatching u ⟨N,hN⟩ := Subtype.ext h
    exact congrArg Subtype.val (rotateMatching_injective u hh)
  · intro N hN
    obtain ⟨M,hM⟩ := (rotateMatching_bijective u).2 ⟨N,hN⟩
    exact ⟨M.val,M.property,congrArg Subtype.val hM⟩
  · intro M hM
    have hc := matching_crossings_rotate u M (rotateMatching u ⟨M,hM⟩).val hM
      (rotateMatching u ⟨M,hM⟩).property (rotateMatching_spec u ⟨M,hM⟩)
    have hw := rotateMatching_edgeProduct u w ⟨M,hM⟩
    rw [hc,hw]
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianSwap.lean =====
section
namespace JohnsonPfaffian
open GilmoreCrossingNesting

def swapVertex (i x : ℕ) : ℕ := if x=i then i+1 else if x=i+1 then i else x

theorem swapVertex_involutive (i x : ℕ) : swapVertex i (swapVertex i x) = x := by
  unfold swapVertex
  split_ifs <;> omega

theorem swapVertex_injective (i : ℕ) : Function.Injective (swapVertex i) := by
  intro x y h
  have hh := congrArg (swapVertex i) h
  simpa [swapVertex_involutive] using hh

theorem swap_range_perm (n i : ℕ) (hi : i+1< n) : ((List.range n).map (swapVertex i)).Perm (List.range n) := by
  have hnodup : ((List.range n).map (swapVertex i)).Nodup := (List.nodup_range).map (swapVertex_injective i)
  have hsubset : (List.range n).map (swapVertex i) ⊆ List.range n := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    simp only [List.mem_range] at hx ⊢
    unfold swapVertex
    split_ifs <;> omega
  apply (List.subperm_of_subset hnodup hsubset).perm_of_length_le
  simp

def swapEdge (i : ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  (min (swapVertex i e.1) (swapVertex i e.2), max (swapVertex i e.1) (swapVertex i e.2))

theorem swapEdge_ordered (i : ℕ) (e : ℕ × ℕ) (he : e.1< e.2) :
    (swapEdge i e).1 < (swapEdge i e).2 := by
  have hne : swapVertex i e.1 ≠ swapVertex i e.2 := by
    intro hh
    have heq := swapVertex_injective i hh
    omega
  unfold swapEdge
  dsimp only
  by_cases h : swapVertex i e.1 ≤ swapVertex i e.2
  · rw [min_eq_left h,max_eq_right h]; omega
  · have hh : swapVertex i e.2 ≤ swapVertex i e.1 := le_of_not_ge h
    rw [min_eq_right hh,max_eq_left hh]; omega

theorem swap_endpoints_perm (i : ℕ) (M : List (ℕ × ℕ)) :
    (arcEndpoints (M.map (swapEdge i))).Perm ((arcEndpoints M).map (swapVertex i)) := by
  induction M with
  | nil => simp [arcEndpoints]
  | cons e es ih =>
    have hpair : ([min (swapVertex i e.1) (swapVertex i e.2), max (swapVertex i e.1) (swapVertex i e.2)] : List ℕ).Perm
        [swapVertex i e.1, swapVertex i e.2] := by
      by_cases h : swapVertex i e.1 ≤ swapVertex i e.2
      · simp [min_eq_left h,max_eq_right h]
      · have hh : swapVertex i e.2 ≤ swapVertex i e.1 := le_of_not_ge h
        simp only [min_eq_right hh,max_eq_left hh]
        exact List.Perm.swap _ _ _
    simpa [arcEndpoints,swapEdge] using hpair.append ih

theorem swapped_matching_exists (u i : ℕ) (hi : i+1<2*u) (M : List (ℕ × ℕ))
    (hM : M ∈ matchingFinset u) : ∃ N ∈ matchingFinset u, N.Perm (M.map (swapEdge i)) := by
  obtain ⟨hpart,hord,hsort⟩ := (mem_matchingFinset (u := u) (arcs := M)).mp hM
  have hpart' : (arcEndpoints (M.map (swapEdge i))).Perm (List.range (2*u)) :=
    (swap_endpoints_perm i M).trans ((hpart.map (swapVertex i)).trans (swap_range_perm (2*u) i hi))
  have hord' : ∀ e ∈ M.map (swapEdge i), e.1< e.2 := by
    intro e he
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    exact swapEdge_ordered i e' (hord e' he')
  obtain ⟨p,hp⟩ := decodeMatching_surjective (M.map (swapEdge i)) hpart' hord'
  refine ⟨decodeMatching p, ?_, hp⟩
  apply (mem_matchingFinset (u := u) (arcs := decodeMatching p)).mpr
  exact ⟨(completePath_matching p.1 p.2).2.1,(completePath_matching p.1 p.2).2.2,closedArcs_sorted p.1 p.2⟩

theorem swapEdge_involutive (i : ℕ) (e : ℕ × ℕ) (he : e.1< e.2) : swapEdge i (swapEdge i e) = e := by
  unfold swapEdge
  dsimp only
  by_cases h : swapVertex i e.1 ≤ swapVertex i e.2
  · rw [min_eq_left h,max_eq_right h,swapVertex_involutive,swapVertex_involutive]
    simp [min_eq_left he.le,max_eq_right he.le]
  · have hh : swapVertex i e.2 ≤ swapVertex i e.1 := le_of_not_ge h
    rw [min_eq_right hh,max_eq_left hh,swapVertex_involutive,swapVertex_involutive]
    simp [min_eq_right he.le,max_eq_left he.le]

noncomputable def swapMatching (u i : ℕ) (hi : i+1<2*u) (M : {M // M ∈ matchingFinset u}) :
    {M // M ∈ matchingFinset u} := by
  classical
  let N := Classical.choose (swapped_matching_exists u i hi M.val M.property)
  exact ⟨N,(Classical.choose_spec (swapped_matching_exists u i hi M.val M.property)).1⟩

theorem swapMatching_spec (u i : ℕ) (hi : i+1<2*u) (M : {M // M ∈ matchingFinset u}) :
    (swapMatching u i hi M).val.Perm (M.val.map (swapEdge i)) := by
  exact (Classical.choose_spec (swapped_matching_exists u i hi M.val M.property)).2

theorem swap_swap_list (u i : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) :
    (M.map (swapEdge i)).map (swapEdge i) = M := by
  rw [List.map_map]
  calc
    _ = M.map id := by
      apply List.map_congr_left
      intro e he
      exact swapEdge_involutive i e (valid_matching_edges u M hM e he).1
    _ = M := List.map_id M

theorem swapMatching_involutive (u i : ℕ) (hi : i+1<2*u) : Function.Involutive (swapMatching u i hi) := by
  intro M
  apply Subtype.ext
  have hfirst := swapMatching_spec u i hi M
  have hsecond := swapMatching_spec u i hi (swapMatching u i hi M)
  have hp := hsecond.trans (hfirst.map (swapEdge i))
  rw [swap_swap_list u i M.val M.property] at hp
  have hsM := ((mem_matchingFinset (u := u) (arcs := M.val)).mp M.property).2.2
  have hsN := ((mem_matchingFinset (u := u) (arcs := (swapMatching u i hi (swapMatching u i hi M)).val)).mp
    (swapMatching u i hi (swapMatching u i hi M)).property).2.2
  apply List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => b.2 < a.2) ?_ hsN hsM hp
  intro a b ha hb hab hba
  omega

theorem matching_edges_disjoint (u : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u)
    (e f : ℕ × ℕ) (he : e ∈ M) (hf : f ∈ M) (hne : e ≠ f) :
    ([e.1,e.2] : List ℕ).Disjoint [f.1,f.2] := by
  have hpart := ((mem_matchingFinset (u := u) (arcs := M)).mp hM).1
  have hnodup : (arcEndpoints M).Nodup := hpart.nodup_iff.mpr List.nodup_range
  have hpair := (List.nodup_flatMap.mp hnodup).2
  obtain ⟨i,hi,hei⟩ := List.getElem_of_mem he
  obtain ⟨j,hj,hfj⟩ := List.getElem_of_mem hf
  have hij : i ≠ j := by
    intro hh
    subst j
    apply hne
    exact hei.symm.trans hfj
  by_cases hlt : i< j
  · have hh := List.pairwise_iff_getElem.mp hpair i j hi hj hlt
    simpa [hei,hfj,Function.onFun] using hh
  · have hh := List.pairwise_iff_getElem.mp hpair j i hj hi (by omega)
    have hh' : ([f.1,f.2] : List ℕ).Disjoint [e.1,e.2] := by
      simpa [hei,hfj,Function.onFun] using hh
    exact hh'.symm

theorem matching_edge_at_vertex (u v : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) (hv : v<2*u) :
    ∃ e ∈ M, e.1=v ∨ e.2=v := by
  have hp := ((mem_matchingFinset (u := u) (arcs := M)).mp hM).1
  have hm : v ∈ arcEndpoints M := hp.mem_iff.mpr (List.mem_range.mpr hv)
  unfold arcEndpoints at hm
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hm
  refine ⟨e,he,?_⟩
  simpa [eq_comm] using hm

theorem swapEdge_shared_other (i : ℕ) (e : ℕ × ℕ) (he : e.1< e.2)
    (hi : e.1=i ∨ e.2=i) (hn : e ≠ (i,i+1)) :
    swapEdge i e ≠ e ∧ ∃ v, v ∈ ([e.1,e.2] : List ℕ) ∧ v ∈ [(swapEdge i e).1,(swapEdge i e).2] := by
  rcases e with ⟨a,b⟩
  dsimp only at he hi hn
  rcases hi with h | h
  · subst a
    have hb : i+1< b := by
      have hne : b ≠ i+1 := by intro hh; apply hn; simp [hh]
      omega
    have hswap : swapEdge i (i,b) = (i+1,b) := by
      unfold swapEdge swapVertex
      simp [show b ≠ i by omega, show b ≠ i+1 by omega, min_eq_left (by omega : i+1 ≤ b), max_eq_right (by omega : i+1 ≤ b)]
    rw [hswap]
    constructor
    · intro hh; have := congrArg Prod.fst hh; simp at this
    · exact ⟨b,by simp,by simp⟩
  · subst b
    have ha : a < i := he
    have hswap : swapEdge i (a,i) = (a,i+1) := by
      unfold swapEdge swapVertex
      simp [show a ≠ i by omega, show a ≠ i+1 by omega, min_eq_left (by omega : a ≤ i+1), max_eq_right (by omega : a ≤ i+1)]
    rw [hswap]
    constructor
    · intro hh; have := congrArg Prod.snd hh; simp at this
    · exact ⟨a,by simp,by simp⟩

theorem swapMatching_no_fixed (u i : ℕ) (hi : i+1<2*u) (M : {M // M ∈ matchingFinset u})
    (hpair : (i,i+1) ∉ M.val) : swapMatching u i hi M ≠ M := by
  intro hfixed
  obtain ⟨e,he,hei⟩ := matching_edge_at_vertex u i M.val M.property (by omega)
  have hne : e ≠ (i,i+1) := by
    intro heq
    subst e
    exact hpair he
  have heord := (valid_matching_edges u M.val M.property e he).1
  have hshared := swapEdge_shared_other i e heord hei hne
  have hin : swapEdge i e ∈ (swapMatching u i hi M).val := by
    apply (swapMatching_spec u i hi M).mem_iff.mpr
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have hinM : swapEdge i e ∈ M.val := by simpa [hfixed] using hin
  have hdis := matching_edges_disjoint u M.val M.property e (swapEdge i e) he hinM hshared.1.symm
  obtain ⟨v,hv1,hv2⟩ := hshared.2
  exact (List.disjoint_left.mp hdis hv1) hv2
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianParity.lean =====
section
set_option linter.unusedSimpArgs false
namespace JohnsonPfaffian
open GilmoreCrossingNesting

theorem swap_cross_both_right (i b d : ℕ) (hb : i+1< b) (hd : i+1< d) (hbd : b≠d) :
    edgeCross (swapEdge i (i,b)) (swapEdge i (i+1,d)) + edgeCross (i,b) (i+1,d) = 1 := by
  have hbi : b ≠ i := by omega
  have hbi1 : b ≠ i+1 := by omega
  have hdi : d ≠ i := by omega
  have hdi1 : d ≠ i+1 := by omega
  have he : swapEdge i (i,b) = (i+1,b) := by
    simp [swapEdge,swapVertex,hbi,hbi1,min_eq_left (by omega : i+1 ≤ b),max_eq_right (by omega : i+1 ≤ b)]
  have hf : swapEdge i (i+1,d) = (i,d) := by
    simp [swapEdge,swapVertex,hdi,hdi1,min_eq_left (by omega : i ≤ d),max_eq_right (by omega : i ≤ d)]
  rw [he,hf]
  unfold edgeCross
  dsimp only
  split_ifs <;> (try unfold crosses at *) <;> omega

theorem swap_cross_both_left (i a c : ℕ) (ha : a < i) (hc : c < i) (hac : a≠c) :
    edgeCross (swapEdge i (a,i)) (swapEdge i (c,i+1)) + edgeCross (a,i) (c,i+1) = 1 := by
  have he : swapEdge i (a,i) = (a,i+1) := by
    simp [swapEdge,swapVertex,show a≠i by omega,show a≠i+1 by omega,min_eq_left (by omega : a ≤ i+1),max_eq_right (by omega : a ≤ i+1)]
  have hf : swapEdge i (c,i+1) = (c,i) := by
    simp [swapEdge,swapVertex,show c≠i by omega,show c≠i+1 by omega,min_eq_left (by omega : c ≤ i),max_eq_right (by omega : c ≤ i)]
  rw [he,hf]
  unfold edgeCross
  dsimp only
  split_ifs <;> (try unfold crosses at *) <;> omega

theorem swap_cross_straddle (i a d : ℕ) (ha : a < i) (hd : i+1< d) :
    edgeCross (swapEdge i (a,i)) (swapEdge i (i+1,d)) + edgeCross (a,i) (i+1,d) = 1 := by
  have he : swapEdge i (a,i) = (a,i+1) := by
    simp [swapEdge,swapVertex,show a≠i by omega,show a≠i+1 by omega,min_eq_left (by omega : a ≤ i+1),max_eq_right (by omega : a ≤ i+1)]
  have hf : swapEdge i (i+1,d) = (i,d) := by
    simp [swapEdge,swapVertex,show d≠i by omega,show d≠i+1 by omega,min_eq_left (by omega : i ≤ d),max_eq_right (by omega : i ≤ d)]
  rw [he,hf]
  unfold edgeCross
  dsimp only
  split_ifs <;> (try unfold crosses at *) <;> omega

theorem swap_cross_nested (i b c : ℕ) (hb : i+1< b) (hc : c < i) :
    edgeCross (swapEdge i (i,b)) (swapEdge i (c,i+1)) + edgeCross (i,b) (c,i+1) = 1 := by
  have he : swapEdge i (i,b) = (i+1,b) := by
    simp [swapEdge,swapVertex,show b≠i by omega,show b≠i+1 by omega,min_eq_left (by omega : i+1 ≤ b),max_eq_right (by omega : i+1 ≤ b)]
  have hf : swapEdge i (c,i+1) = (c,i) := by
    simp [swapEdge,swapVertex,show c≠i by omega,show c≠i+1 by omega,min_eq_left (by omega : c ≤ i),max_eq_right (by omega : c ≤ i)]
  rw [he,hf]
  unfold edgeCross
  dsimp only
  split_ifs <;> (try unfold crosses at *) <;> omega

theorem swap_cross_toggles (i : ℕ) (e f : ℕ × ℕ)
    (he : e.1< e.2) (hf : f.1< f.2)
    (hdis : ([e.1,e.2] : List ℕ).Disjoint [f.1,f.2])
    (heI : e.1=i ∨ e.2=i) (hfI : f.1=i+1 ∨ f.2=i+1) :
    edgeCross (swapEdge i e) (swapEdge i f) + edgeCross e f = 1 := by
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  dsimp only at *
  have hdis' := List.disjoint_left.mp hdis
  have h1 : a ≠ c := by intro h; exact (hdis' (by simp : a ∈ [a,b])) (by simp [h])
  have h2 : a ≠ d := by intro h; exact (hdis' (by simp : a ∈ [a,b])) (by simp [h])
  have h3 : b ≠ c := by intro h; exact (hdis' (by simp : b ∈ [a,b])) (by simp [h])
  have h4 : b ≠ d := by intro h; exact (hdis' (by simp : b ∈ [a,b])) (by simp [h])
  rcases heI with heI | heI <;> rcases hfI with hfI | hfI
  · subst a; subst c
    exact swap_cross_both_right i b d (by omega) (by omega) h4
  · subst a; subst d
    exact swap_cross_nested i b c (by omega) (by omega)
  · subst b; subst c
    exact swap_cross_straddle i a d (by omega) (by omega)
  · subst b; subst d
    exact swap_cross_both_left i a c (by omega) (by omega) h1

theorem crossing_increment_left (i b c d : ℕ) (hb : i+1< b) (hcd : c< d)
    (hc0 : c≠i) (hc1 : c≠i+1) (hd0 : d≠i) (hd1 : d≠i+1) :
    edgeCross (i+1,b) (c,d) = edgeCross (i,b) (c,d) := by
  unfold edgeCross
  dsimp only
  split_ifs <;> (try unfold crosses at *) <;> omega

theorem crossing_increment_right (a i c d : ℕ) (ha : a < i) (hcd : c< d)
    (hc0 : c≠i) (hc1 : c≠i+1) (hd0 : d≠i) (hd1 : d≠i+1) :
    edgeCross (a,i+1) (c,d) = edgeCross (a,i) (c,d) := by
  unfold edgeCross
  dsimp only
  split_ifs <;> (try unfold crosses at *) <;> omega

theorem swapEdge_untouched (i : ℕ) (e : ℕ × ℕ) (he : e.1< e.2)
    (h1 : e.1≠i) (h2 : e.1≠i+1) (h3 : e.2≠i) (h4 : e.2≠i+1) : swapEdge i e = e := by
  rcases e with ⟨a,b⟩
  dsimp only at *
  simp [swapEdge,swapVertex,h1,h2,h3,h4,min_eq_left he.le,max_eq_right he.le]
theorem swap_cross_one (i : ℕ) (e f : ℕ × ℕ)
    (he : e.1< e.2) (hf : f.1< f.2)
    (h1 : f.1≠i) (h2 : f.1≠i+1) (h3 : f.2≠i) (h4 : f.2≠i+1) :
    edgeCross (swapEdge i e) (swapEdge i f) = edgeCross e f := by
  rw [swapEdge_untouched i f hf h1 h2 h3 h4]
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  dsimp only at *
  by_cases ha : a=i
  · subst a
    by_cases hb : b=i+1
    · subst b
      simp [swapEdge,swapVertex, min_eq_right (by omega : i ≤ i+1), max_eq_left (by omega : i ≤ i+1)]
    · have hb0 : b≠i := by omega
      have hb1 : i+1< b := by omega
      have hs : swapEdge i (i,b) = (i+1,b) := by
        simp [swapEdge,swapVertex,hb0,hb,min_eq_left (by omega : i+1 ≤ b),max_eq_right (by omega : i+1 ≤ b)]
      rw [hs]
      exact crossing_increment_left i b c d hb1 hf h1 h2 h3 h4
  · by_cases ha1 : a=i+1
    · subst a
      have hb0 : b≠i := by omega
      have hb1 : b≠i+1 := by omega
      have hs : swapEdge i (i+1,b) = (i,b) := by
        simp [swapEdge,swapVertex,hb0,hb1,min_eq_left (by omega : i ≤ b),max_eq_right (by omega : i ≤ b)]
      rw [hs]
      exact (crossing_increment_left i b c d (by omega) hf h1 h2 h3 h4).symm
    · by_cases hb : b=i
      · subst b
        have hs : swapEdge i (a,i) = (a,i+1) := by
          simp [swapEdge,swapVertex,ha,ha1,min_eq_left (by omega : a ≤ i+1),max_eq_right (by omega : a ≤ i+1)]
        rw [hs]
        exact crossing_increment_right a i c d he hf h1 h2 h3 h4
      · by_cases hb1 : b=i+1
        · subst b
          have hs : swapEdge i (a,i+1) = (a,i) := by
            simp [swapEdge,swapVertex,ha,ha1,min_eq_left (by omega : a ≤ i),max_eq_right (by omega : a ≤ i)]
          rw [hs]
          exact (crossing_increment_right a i c d (by omega) hf h1 h2 h3 h4).symm
        · rw [swapEdge_untouched i (a,b) he ha ha1 hb hb1]
theorem swap_crossingCount_pair (i : ℕ) (e f : ℕ × ℕ) (R : List (ℕ × ℕ))
    (he : e.1< e.2) (hf : f.1< f.2)
    (hdis : ([e.1,e.2] : List ℕ).Disjoint [f.1,f.2])
    (heI : e.1=i ∨ e.2=i) (hfI : f.1=i+1 ∨ f.2=i+1)
    (hR : ∀ g ∈ R, g.1< g.2 ∧ g.1≠i ∧ g.1≠i+1 ∧ g.2≠i ∧ g.2≠i+1) :
    (crossingCount ((e::f::R).map (swapEdge i)) + crossingCount (e::f::R)) % 2 = 1 := by
  have hmap : R.map (swapEdge i) = R := by
    conv_rhs => rw [← List.map_id R]
    apply List.map_congr_left
    intro g hg
    obtain ⟨ho,h1,h2,h3,h4⟩ := hR g hg
    exact swapEdge_untouched i g ho h1 h2 h3 h4
  have heq (x : ℕ × ℕ) (hx : x.1< x.2) :
      (R.map (edgeCross (swapEdge i x))).sum = (R.map (edgeCross x)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro g hg
    obtain ⟨ho,h1,h2,h3,h4⟩ := hR g hg
    have h := swap_cross_one i x g hx ho h1 h2 h3 h4
    rw [swapEdge_untouched i g ho h1 h2 h3 h4] at h
    exact h
  have htoggle := swap_cross_toggles i e f he hf hdis heI hfI
  simp only [List.map_cons, crossingCount, List.sum_cons]
  rw [hmap, heq e he, heq f hf]
  omega
theorem swap_matching_crossing_parity (u i : ℕ) (hi : i+1<2*u)
    (M : {M // M ∈ matchingFinset u}) (hpair : (i,i+1) ∉ M.val) :
    (crossingCount (swapMatching u i hi M).val + crossingCount M.val) % 2 = 1 := by
  obtain ⟨e,he,hei⟩ := matching_edge_at_vertex u i M.val M.property (by omega)
  obtain ⟨f,hf,hfi⟩ := matching_edge_at_vertex u (i+1) M.val M.property hi
  have heord := (valid_matching_edges u M.val M.property e he).1
  have hford := (valid_matching_edges u M.val M.property f hf).1
  have hef : e ≠ f := by
    intro h; subst f
    rcases e with ⟨a,b⟩
    dsimp only at *
    have : (a,b) = (i,i+1) := by rcases hei with h | h <;> rcases hfi with h' | h' <;> simp_all
    exact hpair (this ▸ he)
  have hdis := matching_edges_disjoint u M.val M.property e f he hf hef
  have hsort := ((mem_matchingFinset (u := u) (arcs := M.val)).mp M.property).2.2
  have hnodup : M.val.Nodup := List.nodup_iff_pairwise_ne.mpr (hsort.imp (by intro a b h hab; subst b; omega))
  let R := (M.val.erase e).erase f
  have hf' : f ∈ M.val.erase e := (List.mem_erase_of_ne hef.symm).mpr hf
  have hp : M.val.Perm (e::f::R) :=
    (List.perm_cons_erase he).trans ((List.perm_cons_erase hf').cons e)
  have hR : ∀ g ∈ R, g.1< g.2 ∧ g.1≠i ∧ g.1≠i+1 ∧ g.2≠i ∧ g.2≠i+1 := by
    intro g hg
    have hg1 := (List.Nodup.mem_erase_iff (hnodup.erase e)).mp hg
    have hg2 := (List.Nodup.mem_erase_iff hnodup).mp hg1.2
    have hgM := hg2.2
    have hge := matching_edges_disjoint u M.val M.property g e hgM he hg2.1
    have hgf := matching_edges_disjoint u M.val M.property g f hgM hf hg1.1
    have hge' := List.disjoint_left.mp hge
    have hgf' := List.disjoint_left.mp hgf
    have hie : i ∈ ([e.1,e.2] : List ℕ) := by simpa [eq_comm] using hei
    have hif : i+1 ∈ ([f.1,f.2] : List ℕ) := by simpa [eq_comm] using hfi
    have hga : g.1≠i := by intro h; apply hge' _ hie; simp [h]
    have hgb : g.2≠i := by intro h; apply hge' _ hie; simp [h]
    have hgc : g.1≠i+1 := by intro h; apply hgf' _ hif; simp [h]
    have hgd : g.2≠i+1 := by intro h; apply hgf' _ hif; simp [h]
    exact ⟨(valid_matching_edges u M.val M.property g hgM).1,hga,hgc,hgb,hgd⟩
  have hpar := swap_crossingCount_pair i e f R heord hford hdis hei hfi hR
  rw [← crossingCount_perm hp] at hpar
  have hperms : (swapMatching u i hi M).val.Perm ((e::f::R).map (swapEdge i)) :=
    (swapMatching_spec u i hi M).trans (hp.map _)
  rw [← crossingCount_perm hperms] at hpar
  exact hpar
theorem swap_matching_sign {R : Type*} [CommRing R] (u i : ℕ) (hi : i+1<2*u)
    (M : {M // M ∈ matchingFinset u}) (hpair : (i,i+1) ∉ M.val) :
    (-1:R)^(pairCount crossContribution (swapMatching u i hi M).val) =
      -((-1:R)^(pairCount crossContribution M.val)) := by
  have hpar := swap_matching_crossing_parity u i hi M hpair
  have ⟨_,horig,hsorig⟩ := (mem_matchingFinset (u := u) (arcs := M.val)).mp M.property
  have ⟨_,hnew,hsnew⟩ := (mem_matchingFinset (u := u) (arcs := (swapMatching u i hi M).val)).mp (swapMatching u i hi M).property
  rw [← crossingCount_eq_pairCount _ hnew hsnew, ← crossingCount_eq_pairCount _ horig hsorig]
  by_cases h : Even (crossingCount M.val)
  · have hnewodd : Odd (crossingCount (swapMatching u i hi M).val) := by
      rw [Nat.odd_iff]; have := Nat.even_iff.mp h; omega
    rw [hnewodd.neg_one_pow, h.neg_one_pow]
  · have holdodd : Odd (crossingCount M.val) := by
      rw [Nat.odd_iff]; have := Nat.mod_lt (crossingCount M.val) (by decide : 0<2)
      have hn : crossingCount M.val % 2 ≠ 0 := by simpa [Nat.even_iff] using h
      omega
    have hneweven : Even (crossingCount (swapMatching u i hi M).val) := by
      rw [Nat.even_iff]; have := Nat.odd_iff.mp holdodd
      have := Nat.mod_lt (crossingCount (swapMatching u i hi M).val) (by decide : 0<2)
      omega
    rw [hneweven.neg_one_pow, holdodd.neg_one_pow]; norm_num
theorem swapMatching_edgeProduct {R : Type*} [CommRing R] (u i : ℕ) (hi : i+1<2*u) (w : ℕ → ℕ → R)
    (hw : ∀ e : ℕ × ℕ, e.1< e.2 → w (swapEdge i e).1 (swapEdge i e).2 = w e.1 e.2)
    (M : {M // M ∈ matchingFinset u}) :
    edgeProduct w (swapMatching u i hi M).val = edgeProduct w M.val := by
  unfold edgeProduct
  rw [((swapMatching_spec u i hi M).map (fun e => w e.1 e.2)).prod_eq]
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  exact hw e (valid_matching_edges u M.val M.property e he).1

theorem swapMatching_avoids_pair (u i : ℕ) (hi : i+1<2*u)
    (M : {M // M ∈ matchingFinset u}) (hpair : (i,i+1) ∉ M.val) :
    (i,i+1) ∉ (swapMatching u i hi M).val := by
  intro hh
  have hm := (swapMatching_spec u i hi M).mem_iff.mp hh
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hm
  have ho := (valid_matching_edges u M.val M.property e he).1
  have hs : swapEdge i (i,i+1) = (i,i+1) := by simp [swapEdge,swapVertex]
  have heq' := congrArg (swapEdge i) heq
  rw [swapEdge_involutive i e ho, hs] at heq'
  exact hpair (heq' ▸ he)
theorem adjacent_swap_matching_cancellation {R : Type*} [CommRing R] (u i : ℕ) (hi : i+1<2*u) (w : ℕ → ℕ → R)
    (hw : ∀ e : ℕ × ℕ, e.1< e.2 → w (swapEdge i e).1 (swapEdge i e).2 = w e.1 e.2) :
    ∑ M ∈ (matchingFinset u).filter (fun M => (i,i+1) ∉ M),
      (-1:R)^(pairCount crossContribution M) * edgeProduct w M = 0 := by
  classical
  apply Finset.sum_involution (fun M hM => (swapMatching u i hi ⟨M,(Finset.mem_filter.mp hM).1⟩).val)
  · intro M hM
    have hp := (Finset.mem_filter.mp hM).2
    have hs := swap_matching_sign (R := R) u i hi ⟨M,(Finset.mem_filter.mp hM).1⟩ hp
    have hw' := swapMatching_edgeProduct u i hi w hw ⟨M,(Finset.mem_filter.mp hM).1⟩
    simp only at hs hw'
    rw [hs,hw']
    ring
  · intro M hM _ hh
    have hn := swapMatching_no_fixed u i hi ⟨M,(Finset.mem_filter.mp hM).1⟩ (Finset.mem_filter.mp hM).2
    apply hn
    exact Subtype.ext hh
  · intro M hM
    exact congrArg Subtype.val (swapMatching_involutive u i hi ⟨M,(Finset.mem_filter.mp hM).1⟩)
  · intro M hM
    apply Finset.mem_filter.mpr
    exact ⟨(swapMatching u i hi ⟨M,(Finset.mem_filter.mp hM).1⟩).property,
      swapMatching_avoids_pair u i hi ⟨M,(Finset.mem_filter.mp hM).1⟩ (Finset.mem_filter.mp hM).2⟩
theorem twin_rows_swap_weight {R : Type*} [CommRing R] (i : ℕ) (w : ℕ → ℕ → R)
    (htwin : ∀ k, k≠i → k≠i+1 →
      w (min i k) (max i k) = w (min (i+1) k) (max (i+1) k)) :
    ∀ e : ℕ × ℕ, e.1< e.2 → w (swapEdge i e).1 (swapEdge i e).2 = w e.1 e.2 := by
  intro ⟨a,b⟩ he
  dsimp only at he
  by_cases ha : a=i
  · subst a
    by_cases hb : b=i+1
    · subst b; simp [swapEdge,swapVertex]
    · have hb0 : b≠i := by omega
      have hb1 : i+1< b := by omega
      have hs : swapEdge i (i,b) = (i+1,b) := by
        simp [swapEdge,swapVertex,hb0,hb,min_eq_left (by omega : i+1 ≤ b),max_eq_right (by omega : i+1 ≤ b)]
      rw [hs]
      simpa [min_eq_left (by omega : i ≤ b),max_eq_right (by omega : i ≤ b),
        min_eq_left hb1.le,max_eq_right hb1.le] using (htwin b hb0 hb).symm
  · by_cases ha1 : a=i+1
    · subst a
      have hb0 : b≠i := by omega
      have hb1 : b≠i+1 := by omega
      have hs : swapEdge i (i+1,b) = (i,b) := by
        simp [swapEdge,swapVertex,hb0,hb1,min_eq_left (by omega : i ≤ b),max_eq_right (by omega : i ≤ b)]
      rw [hs]
      simpa [min_eq_left (by omega : i ≤ b),max_eq_right (by omega : i ≤ b),
        min_eq_left (by omega : i+1 ≤ b),max_eq_right (by omega : i+1 ≤ b)] using htwin b hb0 hb1
    · by_cases hb : b=i
      · subst b
        have hs : swapEdge i (a,i) = (a,i+1) := by
          simp [swapEdge,swapVertex,ha,ha1,min_eq_left (by omega : a ≤ i+1),max_eq_right (by omega : a ≤ i+1)]
        rw [hs]
        simpa [min_eq_right (by omega : a ≤ i),max_eq_left (by omega : a ≤ i),
          min_eq_right (by omega : a ≤ i+1),max_eq_left (by omega : a ≤ i+1)] using (htwin a ha ha1).symm
      · by_cases hb1 : b=i+1
        · subst b
          have hs : swapEdge i (a,i+1) = (a,i) := by
            simp [swapEdge,swapVertex,ha,ha1,min_eq_left (by omega : a ≤ i),max_eq_right (by omega : a ≤ i)]
          rw [hs]
          simpa [min_eq_right (by omega : a ≤ i),max_eq_left (by omega : a ≤ i),
            min_eq_right (by omega : a ≤ i+1),max_eq_left (by omega : a ≤ i+1)] using htwin a ha ha1
        · rw [swapEdge_untouched i (a,b) he ha ha1 hb hb1]

theorem twin_rows_matching_cancellation {R : Type*} [CommRing R] (u i : ℕ) (hi : i+1<2*u) (w : ℕ → ℕ → R)
    (htwin : ∀ k, k≠i → k≠i+1 →
      w (min i k) (max i k) = w (min (i+1) k) (max (i+1) k)) :
    ∑ M ∈ (matchingFinset u).filter (fun M => (i,i+1) ∉ M),
      (-1:R)^(pairCount crossContribution M) * edgeProduct w M = 0 :=
  adjacent_swap_matching_cancellation u i hi w (twin_rows_swap_weight i w htwin)
theorem twin_rows_zero_pivot (u i : ℕ) (hi : i+1<2*u) {R : Type*} [CommRing R]
    (w : ℕ → ℕ → R) (hw0 : w i (i+1) = 0)
    (htwin : ∀ k, k≠i → k≠i+1 →
      w (min i k) (max i k) = w (min (i+1) k) (max (i+1) k)) :
    ∑ M ∈ matchingFinset u, (-1:R)^(pairCount crossContribution M) * edgeProduct w M = 0 := by
  classical
  have hzero : ∑ M ∈ (matchingFinset u).filter (fun M => (i,i+1) ∈ M),
      (-1:R)^(pairCount crossContribution M) * edgeProduct w M = 0 := by
    apply Finset.sum_eq_zero
    intro M hM
    have hpair := (Finset.mem_filter.mp hM).2
    have hp : edgeProduct w M = 0 := by
      unfold edgeProduct
      apply List.prod_eq_zero
      apply List.mem_map.mpr
      exact ⟨(i,i+1),hpair,hw0⟩
    simp [hp]
  have hcancel := twin_rows_matching_cancellation u i hi w htwin
  have hsplit := Finset.sum_filter_add_sum_filter_not (matchingFinset u)
      (fun M => (i,i+1) ∈ M) (fun M => (-1:R)^(pairCount crossContribution M) * edgeProduct w M)
  rw [hzero,hcancel] at hsplit
  simpa using hsplit.symm
theorem adjacent_edge_crosses_none (i : ℕ) (f : ℕ × ℕ) : edgeCross (i,i+1) f = 0 := by
  unfold edgeCross
  split_ifs <;> (try unfold crosses at *) <;> omega

theorem adjacent_edge_crossingCount_erase (i : ℕ) (M : List (ℕ × ℕ))
    (hpair : (i,i+1) ∈ M) : crossingCount M = crossingCount (M.erase (i,i+1)) := by
  rw [crossingCount_perm (List.perm_cons_erase hpair)]
  simp only [crossingCount]
  have hz : ((M.erase (i,i+1)).map (edgeCross (i,i+1))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
    exact adjacent_edge_crosses_none i f
  rw [hz, Nat.zero_add]

theorem adjacent_edge_product_erase {R : Type*} [CommRing R] (i : ℕ)
    (w : ℕ → ℕ → R) (M : List (ℕ × ℕ)) (hpair : (i,i+1) ∈ M) :
    edgeProduct w M = w i (i+1) * edgeProduct w (M.erase (i,i+1)) := by
  unfold edgeProduct
  rw [((List.perm_cons_erase hpair).map (fun e => w e.1 e.2)).prod_eq]
  simp

theorem twin_rows_delete_sum (u i : ℕ) (hi : i+1<2*u) {R : Type*} [CommRing R]
    (w : ℕ → ℕ → R)
    (htwin : ∀ k, k≠i → k≠i+1 →
      w (min i k) (max i k) = w (min (i+1) k) (max (i+1) k)) :
    (∑ M ∈ matchingFinset u, (-1:R)^(pairCount crossContribution M) * edgeProduct w M) =
      w i (i+1) * ∑ M ∈ (matchingFinset u).filter (fun M => (i,i+1) ∈ M),
        (-1:R)^(crossingCount (M.erase (i,i+1))) * edgeProduct w (M.erase (i,i+1)) := by
  classical
  have hcancel := twin_rows_matching_cancellation u i hi w htwin
  have hsplit := Finset.sum_filter_add_sum_filter_not (matchingFinset u)
      (fun M => (i,i+1) ∈ M) (fun M => (-1:R)^(pairCount crossContribution M) * edgeProduct w M)
  rw [hcancel, add_zero] at hsplit
  rw [← hsplit, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hM
  obtain ⟨hM,hpair⟩ := Finset.mem_filter.mp hM
  obtain ⟨_,hord,hsort⟩ := (mem_matchingFinset (u := u) (arcs := M)).mp hM
  rw [← crossingCount_eq_pairCount M hord hsort, adjacent_edge_crossingCount_erase i M hpair,
    adjacent_edge_product_erase i w M hpair]
  ring
noncomputable def residualMatchingFinset (u i : ℕ) : Finset (List (ℕ × ℕ)) :=
  ((matchingFinset u).filter (fun M => (i,i+1) ∈ M)).image (fun M => M.erase (i,i+1))

theorem erase_adjacent_injective (u i : ℕ) :
    Set.InjOn (fun M : List (ℕ × ℕ) => M.erase (i,i+1))
      ((matchingFinset u).filter (fun M => (i,i+1) ∈ M)) := by
  intro M hM N hN h
  obtain ⟨hM,hMpair⟩ := Finset.mem_filter.mp hM
  obtain ⟨hN,hNpair⟩ := Finset.mem_filter.mp hN
  change M.erase (i,i+1) = N.erase (i,i+1) at h
  have hp : M.Perm N := (List.perm_cons_erase hMpair).trans
    ((by rw [h]; exact (List.perm_cons_erase hNpair).symm))
  have hsM := ((mem_matchingFinset (u := u) (arcs := M)).mp hM).2.2
  have hsN := ((mem_matchingFinset (u := u) (arcs := N)).mp hN).2.2
  apply List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => b.2 < a.2) ?_ hsM hsN hp
  intro a b ha hb hab hba
  omega

theorem twin_rows_delete_residual (u i : ℕ) (hi : i+1<2*u) {R : Type*} [CommRing R]
    (w : ℕ → ℕ → R)
    (htwin : ∀ k, k≠i → k≠i+1 →
      w (min i k) (max i k) = w (min (i+1) k) (max (i+1) k)) :
    (∑ M ∈ matchingFinset u, (-1:R)^(pairCount crossContribution M) * edgeProduct w M) =
      w i (i+1) * ∑ M ∈ residualMatchingFinset u i,
        (-1:R)^(crossingCount M) * edgeProduct w M := by
  rw [twin_rows_delete_sum u i hi w htwin]
  congr 1
  unfold residualMatchingFinset
  exact (Finset.sum_image (f := fun M => (-1:R)^(crossingCount M) * edgeProduct w M) (erase_adjacent_injective u i)).symm
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianResidual.lean =====
section
namespace JohnsonPfaffian
open GilmoreCrossingNesting

theorem residual_matching_valid (u i : ℕ) (R : List (ℕ × ℕ))
    (hR : R ∈ residualMatchingFinset u i) :
    (arcEndpoints R).Perm (((List.range (2*u)).erase i).erase (i+1)) ∧
    (∀ e ∈ R, e.1 < e.2) ∧ R.Pairwise (fun e f => f.2 < e.2) := by
  obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hM,hpair⟩ := Finset.mem_filter.mp hM
  obtain ⟨hpart,hord,hsort⟩ := (mem_matchingFinset (u := u) (arcs := M)).mp hM
  have hp := List.perm_cons_erase hpair
  have hflat : (arcEndpoints ((i,i+1)::M.erase (i,i+1))).Perm (arcEndpoints M) := by
    unfold arcEndpoints
    apply hp.symm.flatMap
    intro a ha
    rfl
  have hperm := (hflat.trans hpart).erase i |>.erase (i+1)
  simp only [arcEndpoints, List.flatMap_cons, List.cons_append, List.nil_append,
    List.erase_cons_head] at hperm
  refine ⟨hperm, ?_, hsort.sublist List.erase_sublist⟩
  intro e he
  exact hord e (List.mem_of_mem_erase he)
theorem residual_matching_complete (u i : ℕ) (hi : i+1<2*u) (R : List (ℕ × ℕ))
    (hpart : (arcEndpoints R).Perm (((List.range (2*u)).erase i).erase (i+1)))
    (hord : ∀ e ∈ R, e.1 < e.2)
    (hsort : R.Pairwise (fun e f => f.2 < e.2)) : R ∈ residualMatchingFinset u i := by
  have hi0 : i ∈ List.range (2*u) := List.mem_range.mpr (by omega)
  have hi1 : i+1 ∈ (List.range (2*u)).erase i := (List.mem_erase_of_ne (by omega)).mpr (List.mem_range.mpr hi)
  have hrange : (i::(i+1)::((List.range (2*u)).erase i).erase (i+1)).Perm (List.range (2*u)) :=
    ((List.perm_cons_erase hi1).cons i).symm.trans (List.perm_cons_erase hi0).symm
  have hpart' : (arcEndpoints ((i,i+1)::R)).Perm (List.range (2*u)) := by
    simpa [arcEndpoints] using ((hpart.cons (i+1)).cons i).trans hrange
  have hord' : ∀ e ∈ ((i,i+1)::R), e.1 < e.2 := by
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · exact hord e he
  obtain ⟨p,hp⟩ := decodeMatching_surjective ((i,i+1)::R) hpart' hord'
  let N := decodeMatching p
  have hN : N ∈ matchingFinset u := by
    apply (mem_matchingFinset (u := u) (arcs := N)).mpr
    exact ⟨(completePath_matching p.1 p.2).2.1,(completePath_matching p.1 p.2).2.2,closedArcs_sorted p.1 p.2⟩
  have hNpair : (i,i+1) ∈ N := hp.mem_iff.mpr (by simp)
  have hp' : (N.erase (i,i+1)).Perm R := by
    have := hp.erase (i,i+1)
    simpa using this
  have hsN := ((mem_matchingFinset (u := u) (arcs := N)).mp hN).2.2
  have heq : N.erase (i,i+1) = R := by
    apply List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => b.2 < a.2) ?_ (hsN.sublist List.erase_sublist) hsort hp'
    intro a b ha hb hab hba
    omega
  apply Finset.mem_image.mpr
  exact ⟨N, Finset.mem_filter.mpr ⟨hN,hNpair⟩, heq⟩
def skipAdjacent (i x : ℕ) : ℕ := if x < i then x else x+2

theorem skipAdjacent_strictMono (i : ℕ) : StrictMono (skipAdjacent i) := by
  intro a b hab
  unfold skipAdjacent
  split_ifs <;> omega

theorem skipAdjacent_range (u i : ℕ) (hi : i+1<2*(u+1)) :
    ((List.range (2*u)).map (skipAdjacent i)).Perm
      (((List.range (2*(u+1))).erase i).erase (i+1)) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range : (List.range (2*u)).Nodup).map (skipAdjacent_strictMono i).injective)
    ((List.nodup_range : (List.range (2*(u+1))).Nodup).erase i |>.erase (i+1))).mpr
  intro x
  simp only [List.mem_map, List.mem_range, List.Nodup.mem_erase_iff, List.nodup_range,
    List.Nodup.erase]
  constructor
  · rintro ⟨a,ha,rfl⟩
    unfold skipAdjacent
    split_ifs <;> omega
  · rintro ⟨hx1,hx0,hx⟩
    by_cases hxi : x < i
    · refine ⟨x,by omega,?_⟩
      simp [skipAdjacent,hxi]
    · refine ⟨x-2,by omega,?_⟩
      have hx2 : i ≤ x-2 := by omega
      simp [skipAdjacent, show ¬ x-2 < i by omega]
      omega
def unskipAdjacent (i x : ℕ) : ℕ := if x < i then x else x-2

theorem unskip_skipAdjacent (i x : ℕ) : unskipAdjacent i (skipAdjacent i x) = x := by
  unfold unskipAdjacent skipAdjacent
  split_ifs <;> omega

theorem skip_unskipAdjacent (i x : ℕ) (h0 : x≠i) (h1 : x≠i+1) :
    skipAdjacent i (unskipAdjacent i x) = x := by
  unfold unskipAdjacent skipAdjacent
  split_ifs <;> omega

theorem unskipAdjacent_lt (i a b : ℕ) (hab : a< b)
    (ha0 : a≠i) (ha1 : a≠i+1) (hb0 : b≠i) (hb1 : b≠i+1) :
    unskipAdjacent i a < unskipAdjacent i b := by
  unfold unskipAdjacent
  split_ifs <;> omega

def mapEndpoints (f : ℕ → ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (f e.1, f e.2)

theorem arcEndpoints_mapEndpoints (f : ℕ → ℕ) (M : List (ℕ × ℕ)) :
    arcEndpoints (M.map (mapEndpoints f)) = (arcEndpoints M).map f := by
  induction M with
  | nil => rfl
  | cons e es ih => simp only [arcEndpoints] at ih ⊢; simp [mapEndpoints,ih]

theorem skipMatching_valid (u i : ℕ) (hi : i+1<2*(u+1)) (M : List (ℕ × ℕ))
    (hM : M ∈ matchingFinset u) :
    M.map (mapEndpoints (skipAdjacent i)) ∈ residualMatchingFinset (u+1) i := by
  obtain ⟨hpart,hord,hsort⟩ := (mem_matchingFinset (u := u) (arcs := M)).mp hM
  apply residual_matching_complete (u+1) i hi
  · rw [arcEndpoints_mapEndpoints]
    exact (hpart.map (skipAdjacent i)).trans (skipAdjacent_range u i hi)
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact skipAdjacent_strictMono i (hord f hf)
  · apply hsort.map (mapEndpoints (skipAdjacent i))
    intro a b hab
    exact skipAdjacent_strictMono i hab
theorem unskipMatching_valid (u i : ℕ) (hi : i+1<2*(u+1)) (R : List (ℕ × ℕ))
    (hR : R ∈ residualMatchingFinset (u+1) i) :
    R.map (mapEndpoints (unskipAdjacent i)) ∈ matchingFinset u ∧
    (R.map (mapEndpoints (unskipAdjacent i))).map (mapEndpoints (skipAdjacent i)) = R := by
  obtain ⟨hpart,hord,hsort⟩ := residual_matching_valid (u+1) i R hR
  have havoid : ∀ x ∈ arcEndpoints R, x≠i ∧ x≠i+1 := by
    intro x hx
    have hx' := hpart.mem_iff.mp hx
    have hn : ((List.range (2*(u+1))).erase i).Nodup := List.Nodup.erase i List.nodup_range
    have hx1 := (List.Nodup.mem_erase_iff hn).mp hx'
    have hx0 := (List.Nodup.mem_erase_iff List.nodup_range).mp hx1.2
    exact ⟨hx0.1,hx1.1⟩
  have hedge (e : ℕ × ℕ) (he : e ∈ R) :
      e.1≠i ∧ e.1≠i+1 ∧ e.2≠i ∧ e.2≠i+1 := by
    have h1 := havoid e.1 (by unfold arcEndpoints; exact List.mem_flatMap.mpr ⟨e,he,by simp⟩)
    have h2 := havoid e.2 (by unfold arcEndpoints; exact List.mem_flatMap.mpr ⟨e,he,by simp⟩)
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩
  have hback : (R.map (mapEndpoints (unskipAdjacent i))).map (mapEndpoints (skipAdjacent i)) = R := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id R]
    apply List.map_congr_left
    intro e he
    obtain ⟨h0,h1,h2,h3⟩ := hedge e he
    simp [mapEndpoints,skip_unskipAdjacent i e.1 h0 h1,
      skip_unskipAdjacent i e.2 h2 h3]
  have hrange : ((((List.range (2*(u+1))).erase i).erase (i+1)).map (unskipAdjacent i)).Perm
      (List.range (2*u)) := by
    have hp := (skipAdjacent_range u i hi).symm.map (unskipAdjacent i)
    simpa [List.map_map,Function.comp_def,unskip_skipAdjacent] using hp
  refine ⟨?_,hback⟩
  apply (mem_matchingFinset (u := u) (arcs := R.map (mapEndpoints (unskipAdjacent i)))).mpr
  refine ⟨?_,?_,?_⟩
  · rw [arcEndpoints_mapEndpoints]
    exact (hpart.map (unskipAdjacent i)).trans hrange
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨h0,h1,h2,h3⟩ := hedge f hf
    exact unskipAdjacent_lt i f.1 f.2 (hord f hf) h0 h1 h2 h3
  · apply List.pairwise_map.mpr
    apply hsort.imp_of_mem
    intro a b ha hb hab
    obtain ⟨_,_,ha0,ha1⟩ := hedge a ha
    obtain ⟨_,_,hb0,hb1⟩ := hedge b hb
    exact unskipAdjacent_lt i b.2 a.2 hab hb0 hb1 ha0 ha1
theorem edgeCross_skipAdjacent (i : ℕ) (e f : ℕ × ℕ) :
    edgeCross (mapEndpoints (skipAdjacent i) e) (mapEndpoints (skipAdjacent i) f) = edgeCross e f := by
  simp only [edgeCross,crosses,mapEndpoints, (skipAdjacent_strictMono i).lt_iff_lt]

theorem crossingCount_skipAdjacent (i : ℕ) (M : List (ℕ × ℕ)) :
    crossingCount (M.map (mapEndpoints (skipAdjacent i))) = crossingCount M := by
  induction M with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,crossingCount,ih]
    congr 1
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro f hf
    exact edgeCross_skipAdjacent i e f

theorem skipMatching_injective (i : ℕ) : Function.Injective (fun M : List (ℕ × ℕ) =>
    M.map (mapEndpoints (skipAdjacent i))) := by
  intro M N h
  have h' := congrArg (List.map (mapEndpoints (unskipAdjacent i))) h
  simp only [List.map_map,Function.comp_def,mapEndpoints,unskip_skipAdjacent] at h'
  simpa using h'

theorem twin_rows_delete_standard (u i : ℕ) (hi : i+1<2*(u+1)) {R : Type*} [CommRing R]
    (w : ℕ → ℕ → R)
    (htwin : ∀ k, k≠i → k≠i+1 →
      w (min i k) (max i k) = w (min (i+1) k) (max (i+1) k)) :
    (∑ M ∈ matchingFinset (u+1), (-1:R)^(pairCount crossContribution M) * edgeProduct w M) =
      w i (i+1) * ∑ M ∈ matchingFinset u,
        (-1:R)^(pairCount crossContribution M) *
          edgeProduct (fun a b => w (skipAdjacent i a) (skipAdjacent i b)) M := by
  rw [twin_rows_delete_residual (u+1) i hi w htwin]
  congr 1
  symm
  apply Finset.sum_bij (fun M _ => M.map (mapEndpoints (skipAdjacent i)))
  · intro M hM
    exact skipMatching_valid u i hi M hM
  · intro M hM N hN heq
    exact skipMatching_injective i heq
  · intro M hM
    obtain ⟨hsmall,hback⟩ := unskipMatching_valid u i hi M hM
    exact ⟨M.map (mapEndpoints (unskipAdjacent i)),hsmall,hback⟩
  · intro M hM
    obtain ⟨_,hord,hsort⟩ := (mem_matchingFinset (u := u) (arcs := M)).mp hM
    rw [← crossingCount_eq_pairCount M hord hsort, crossingCount_skipAdjacent]
    simp [edgeProduct,List.map_map,mapEndpoints,Function.comp_def]
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianSparse.lean =====
section
namespace JohnsonPfaffian
open GilmoreCrossingNesting

noncomputable def intervalWeight {R : Type*} [CommRing R] (I : Finset (ℕ × ℕ))
    (t : ℕ × ℕ → R) (a b : ℕ) : R :=
  ∑ J ∈ I, if J.1 ≤ a ∧ a ≤ J.2 ∧ J.1 ≤ b ∧ b ≤ J.2 then t J else 0

theorem intervalWeight_twin {R : Type*} [CommRing R] (I : Finset (ℕ × ℕ))
    (t : ℕ × ℕ → R) (i : ℕ)
    (htwin : ∀ J ∈ I, (J.1 ≤ i ∧ i ≤ J.2) ↔ (J.1 ≤ i+1 ∧ i+1 ≤ J.2)) :
    ∀ k, k≠i → k≠i+1 →
      intervalWeight I t (min i k) (max i k) =
      intervalWeight I t (min (i+1) k) (max (i+1) k) := by
  intro k hk0 hk1
  unfold intervalWeight
  apply Finset.sum_congr rfl
  intro J hJ
  have hh (a b : ℕ) :
      (J.1 ≤ min a b ∧ min a b ≤ J.2 ∧ J.1 ≤ max a b ∧ max a b ≤ J.2) ↔
      ((J.1 ≤ a ∧ a ≤ J.2) ∧ (J.1 ≤ b ∧ b ≤ J.2)) := by
    simp only [le_min_iff, min_le_iff, le_max_iff, max_le_iff]
    tauto
  simp only [hh,htwin J hJ]

theorem intervalWeight_twin_delete (u i : ℕ) (hi : i+1<2*(u+1))
    {R : Type*} [CommRing R] (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R)
    (htwin : ∀ J ∈ I, (J.1 ≤ i ∧ i ≤ J.2) ↔ (J.1 ≤ i+1 ∧ i+1 ≤ J.2)) :
    (∑ M ∈ matchingFinset (u+1), (-1:R)^(pairCount crossContribution M) * edgeProduct (intervalWeight I t) M) =
      intervalWeight I t i (i+1) * ∑ M ∈ matchingFinset u,
        (-1:R)^(pairCount crossContribution M) *
          edgeProduct (fun a b => intervalWeight I t (skipAdjacent i a) (skipAdjacent i b)) M :=
  twin_rows_delete_standard u i hi (intervalWeight I t) (intervalWeight_twin I t i htwin)
theorem uncovered_interval_weight {R : Type*} [CommRing R] (I : Finset (ℕ × ℕ))
    (t : ℕ × ℕ → R) (v a b : ℕ)
    (huncovered : ∀ J ∈ I, ¬ (J.1 ≤ v ∧ v ≤ J.2)) (hv : a=v ∨ b=v) :
    intervalWeight I t a b = 0 := by
  unfold intervalWeight
  apply Finset.sum_eq_zero
  intro J hJ
  have h := huncovered J hJ
  split_ifs with hp
  · exfalso
    apply h
    rcases hv with rfl | rfl <;> omega
  · rfl

theorem uncovered_interval_matching_sum (u v : ℕ) {R : Type*} [CommRing R]
    (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) (hv : v<2*u)
    (huncovered : ∀ J ∈ I, ¬ (J.1 ≤ v ∧ v ≤ J.2)) :
    ∑ M ∈ matchingFinset u, (-1:R)^(pairCount crossContribution M) * edgeProduct (intervalWeight I t) M = 0 := by
  apply Finset.sum_eq_zero
  intro M hM
  obtain ⟨e,he,hei⟩ := matching_edge_at_vertex u v M hM hv
  have hezero := uncovered_interval_weight I t v e.1 e.2 huncovered hei
  have hp : edgeProduct (intervalWeight I t) M = 0 := by
    unfold edgeProduct
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨e,he,hezero⟩
  simp [hp]

theorem sparse_interval_reduction (u : ℕ) {R : Type*} [CommRing R]
    (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R)
    (hcard : I.card ≤ u+1) (hvalid : ∀ J ∈ I, J.1 ≤ J.2 ∧ J.2 < 2*(u+1)) :
    (∑ M ∈ matchingFinset (u+1), (-1:R)^(pairCount crossContribution M) * edgeProduct (intervalWeight I t) M) = 0 ∨
    ∃ i, i+1<2*(u+1) ∧
      (∑ M ∈ matchingFinset (u+1), (-1:R)^(pairCount crossContribution M) * edgeProduct (intervalWeight I t) M) =
        intervalWeight I t i (i+1) * ∑ M ∈ matchingFinset u,
          (-1:R)^(pairCount crossContribution M) *
            edgeProduct (fun a b => intervalWeight I t (skipAdjacent i a) (skipAdjacent i b)) M := by
  classical
  by_cases hcover : ∀ v < 2*(u+1), ∃ J ∈ I, J.1 ≤ v ∧ v ≤ J.2
  · obtain ⟨i,hi,htwin⟩ := covered_intervals_have_twins (2*(u+1)) I (by omega) (by omega) hvalid hcover
    exact Or.inr ⟨i,hi,intervalWeight_twin_delete u i hi I t htwin⟩
  · push Not at hcover
    obtain ⟨v,hv,hno⟩ := hcover
    exact Or.inl (uncovered_interval_matching_sum (u+1) v I t hv (by intro J hJ h; exact Nat.not_le_of_gt (hno J hJ h.1) h.2))
noncomputable def restrictedInterval (u i : ℕ) (J : ℕ × ℕ) : Finset ℕ :=
  (Finset.range (2*u)).filter (fun x => J.1 ≤ skipAdjacent i x ∧ skipAdjacent i x ≤ J.2)

theorem restrictedInterval_mem (u i : ℕ) (J : ℕ × ℕ) (x : ℕ) :
    x ∈ restrictedInterval u i J ↔
      x<2*u ∧ J.1 ≤ skipAdjacent i x ∧ skipAdjacent i x ≤ J.2 := by
  simp [restrictedInterval]

theorem restrictedInterval_convex (u i : ℕ) (J : ℕ × ℕ) (a b c : ℕ)
    (ha : a ∈ restrictedInterval u i J) (hc : c ∈ restrictedInterval u i J)
    (hab : a≤ b) (hbc : b≤ c) : b ∈ restrictedInterval u i J := by
  rw [restrictedInterval_mem] at ha hc ⊢
  have hab' := (skipAdjacent_strictMono i).monotone hab
  have hbc' := (skipAdjacent_strictMono i).monotone hbc
  omega

theorem restricted_interval_weight {R : Type*} [CommRing R] (u i : ℕ)
    (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) (a b : ℕ) (ha : a<2*u) (hb : b<2*u) :
    intervalWeight I t (skipAdjacent i a) (skipAdjacent i b) =
      ∑ J ∈ I, if a ∈ restrictedInterval u i J ∧ b ∈ restrictedInterval u i J then t J else 0 := by
  unfold intervalWeight
  apply Finset.sum_congr rfl
  intro J hJ
  simp [restrictedInterval_mem,ha,hb, and_assoc]
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianRestriction.lean =====
section
namespace JohnsonPfaffian

noncomputable def compressedInterval (u i : ℕ) (J : ℕ × ℕ) : ℕ × ℕ :=
  let S := restrictedInterval u i J
  if h : S.Nonempty then (S.min' h,S.max' h) else (0,0)

theorem compressedInterval_mem (u i : ℕ) (J : ℕ × ℕ) (a : ℕ)
    (hS : (restrictedInterval u i J).Nonempty) :
    a ∈ restrictedInterval u i J ↔ (compressedInterval u i J).1 ≤ a ∧ a ≤ (compressedInterval u i J).2 := by
  simp only [compressedInterval, dif_pos hS]
  constructor
  · intro ha
    exact ⟨Finset.min'_le _ a ha, Finset.le_max' _ a ha⟩
  · rintro ⟨ha,hb⟩
    exact restrictedInterval_convex u i J _ a _ (Finset.min'_mem _ hS) (Finset.max'_mem _ hS) ha hb

theorem compressedInterval_pair (u i : ℕ) (J : ℕ × ℕ) (a b : ℕ) (hab : a< b) :
    (a ∈ restrictedInterval u i J ∧ b ∈ restrictedInterval u i J) ↔
    ((compressedInterval u i J).1 ≤ a ∧ a ≤ (compressedInterval u i J).2 ∧
      (compressedInterval u i J).1 ≤ b ∧ b ≤ (compressedInterval u i J).2) := by
  classical
  by_cases h : (restrictedInterval u i J).Nonempty
  · simp only [compressedInterval_mem u i J _ h, and_assoc]
  · have he : restrictedInterval u i J = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he,compressedInterval]
    omega
theorem compressedInterval_valid (u i : ℕ) (J : ℕ × ℕ) (hu : 0< u) :
    (compressedInterval u i J).1 ≤ (compressedInterval u i J).2 ∧
      (compressedInterval u i J).2 < 2*u := by
  classical
  by_cases h : (restrictedInterval u i J).Nonempty
  · simp only [compressedInterval,dif_pos h]
    constructor
    · exact Finset.min'_le _ _ (Finset.max'_mem _ h)
    · have := (restrictedInterval_mem u i J _).mp (Finset.max'_mem _ h)
      exact this.1
  · simp [compressedInterval,h]
    omega

noncomputable def compressedIntervalWeights {R : Type*} [CommRing R] (u i : ℕ)
    (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) (K : ℕ × ℕ) : R :=
  ∑ J ∈ I.filter (fun J => compressedInterval u i J = K), t J

theorem intervalWeight_restrict {R : Type*} [CommRing R] (u i : ℕ)
    (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) (a b : ℕ) (hab : a< b) (hb : b<2*u) :
    intervalWeight I t (skipAdjacent i a) (skipAdjacent i b) =
      intervalWeight (I.image (compressedInterval u i)) (compressedIntervalWeights u i I t) a b := by
  classical
  have ha : a<2*u := by omega
  rw [restricted_interval_weight u i I t a b ha hb]
  unfold intervalWeight compressedIntervalWeights
  have hfiber := Finset.sum_fiberwise_of_maps_to (t := I.image (compressedInterval u i))
    (g := compressedInterval u i) (fun J hJ => Finset.mem_image_of_mem _ hJ)
    (fun J => if a ∈ restrictedInterval u i J ∧ b ∈ restrictedInterval u i J then t J else 0)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro K hK
  by_cases hKcond : K.1 ≤ a ∧ a ≤ K.2 ∧ K.1 ≤ b ∧ b ≤ K.2
  · simp only [if_pos hKcond]
    apply Finset.sum_congr rfl
    intro J hJ
    have hj := (Finset.mem_filter.mp hJ).2
    have hc := (compressedInterval_pair u i J a b hab).mpr (by simpa [hj] using hKcond)
    simp [hc]
  · simp only [if_neg hKcond]
    apply Finset.sum_eq_zero
    intro J hJ
    have hj := (Finset.mem_filter.mp hJ).2
    have hc : ¬(a ∈ restrictedInterval u i J ∧ b ∈ restrictedInterval u i J) := by
      intro h
      apply hKcond
      simpa [hj] using (compressedInterval_pair u i J a b hab).mp h
    simp [hc]
theorem restricted_matching_edgeProduct {R : Type*} [CommRing R] (u i : ℕ)
    (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) (M : List (ℕ × ℕ))
    (hM : M ∈ GilmoreCrossingNesting.matchingFinset u) :
    edgeProduct (fun a b => intervalWeight I t (skipAdjacent i a) (skipAdjacent i b)) M =
      edgeProduct (intervalWeight (I.image (compressedInterval u i)) (compressedIntervalWeights u i I t)) M := by
  unfold edgeProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  have hvalid := valid_matching_edges u M hM e he
  exact intervalWeight_restrict u i I t e.1 e.2 hvalid.1 hvalid.2

theorem sparse_interval_inductive_step (u : ℕ) {R : Type*} [CommRing R]
    (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R)
    (hcard : I.card ≤ u+1) (hvalid : ∀ J ∈ I, J.1 ≤ J.2 ∧ J.2 < 2*(u+1)) :
    (∑ M ∈ GilmoreCrossingNesting.matchingFinset (u+1),
      (-1:R)^(GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M) * edgeProduct (intervalWeight I t) M) = 0 ∨
    ∃ i, i+1<2*(u+1) ∧
      (∑ M ∈ GilmoreCrossingNesting.matchingFinset (u+1),
        (-1:R)^(GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M) * edgeProduct (intervalWeight I t) M) =
        intervalWeight I t i (i+1) * ∑ M ∈ GilmoreCrossingNesting.matchingFinset u,
          (-1:R)^(GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M) *
            edgeProduct (intervalWeight (I.image (compressedInterval u i)) (compressedIntervalWeights u i I t)) M := by
  rcases sparse_interval_reduction u I t hcard hvalid with hz | ⟨i,hi,heq⟩
  · exact Or.inl hz
  · right
    refine ⟨i,hi,?_⟩
    rw [heq]
    congr 1
    apply Finset.sum_congr rfl
    intro M hM
    rw [restricted_matching_edgeProduct u i I t M hM]
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianCoefficients.lean =====
section
namespace JohnsonPfaffian
open MvPolynomial

def NonnegativeCoeffs {σ : Type*} (p : MvPolynomial σ ℤ) : Prop := ∀ m, 0 ≤ p.coeff m

theorem coeffs_nonnegative_C {σ : Type*} (z : ℤ) (hz : 0≤ z) : NonnegativeCoeffs (MvPolynomial.C z : MvPolynomial σ ℤ) := by
  classical
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs <;> omega

theorem coeffs_nonnegative_X {σ : Type*} (x : σ) : NonnegativeCoeffs (MvPolynomial.X x : MvPolynomial σ ℤ) := by
  classical
  intro m
  rw [MvPolynomial.coeff_X]
  split_ifs <;> omega

theorem coeffs_nonnegative_add {σ : Type*} (p q : MvPolynomial σ ℤ)
    (hp : NonnegativeCoeffs p) (hq : NonnegativeCoeffs q) : NonnegativeCoeffs (p+q) := by
  intro m
  rw [MvPolynomial.coeff_add]
  exact add_nonneg (hp m) (hq m)

theorem coeffs_nonnegative_mul {σ : Type*} (p q : MvPolynomial σ ℤ)
    (hp : NonnegativeCoeffs p) (hq : NonnegativeCoeffs q) : NonnegativeCoeffs (p*q) := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (hp _) (hq _))

theorem coeffs_nonnegative_sum {σ α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ)
    (hf : ∀ x ∈ s, NonnegativeCoeffs (f x)) : NonnegativeCoeffs (∑ x ∈ s, f x) := by
  intro m
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg (fun x hx => hf x hx m)

theorem coeffs_nonnegative_prod {σ α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ)
    (hf : ∀ x ∈ s, NonnegativeCoeffs (f x)) : NonnegativeCoeffs (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coeffs_nonnegative_C (σ := σ) 1 (by omega))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffs_nonnegative_mul _ _ (hf a (by simp)) (ih (by intro x hx; exact hf x (by simp [hx])))

theorem coeffs_nonnegative_pow {σ : Type*} (p : MvPolynomial σ ℤ)
    (hp : NonnegativeCoeffs p) (n : ℕ) : NonnegativeCoeffs (p^n) := by
  induction n with
  | zero => simpa using (coeffs_nonnegative_C (σ := σ) 1 (by omega))
  | succ n ih => rw [pow_succ]; exact coeffs_nonnegative_mul _ _ ih hp

theorem coeffs_nonnegative_substitution {σ τ : Type*} (p : MvPolynomial σ ℤ)
    (hp : NonnegativeCoeffs p) (g : σ → MvPolynomial τ ℤ)
    (hg : ∀ x, NonnegativeCoeffs (g x)) :
    NonnegativeCoeffs (MvPolynomial.eval₂ (MvPolynomial.C : ℤ →+* MvPolynomial τ ℤ) g p) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply coeffs_nonnegative_sum
  intro m hm
  apply coeffs_nonnegative_mul
  · exact coeffs_nonnegative_C _ (hp m)
  · apply coeffs_nonnegative_prod
    intro x hx
    exact coeffs_nonnegative_pow _ (hg x) _
noncomputable def intervalPfaffian {R : Type*} [CommRing R] (u : ℕ)
    (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) : R :=
  ∑ M ∈ GilmoreCrossingNesting.matchingFinset u,
    (-1:R)^(GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M) * edgeProduct (intervalWeight I t) M

theorem map_intervalWeight {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) (a b : ℕ) :
    f (intervalWeight I t a b) = intervalWeight I (fun J => f (t J)) a b := by
  simp only [intervalWeight, map_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs <;> simp

theorem map_edgeProduct {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (w : ℕ → ℕ → R) (M : List (ℕ × ℕ)) :
    f (edgeProduct w M) = edgeProduct (fun a b => f (w a b)) M := by
  induction M with
  | nil => simp [edgeProduct]
  | cons e es ih =>
    simp only [edgeProduct, List.map_cons, List.prod_cons, map_mul]
    exact congrArg (fun x => f (w e.1 e.2) * x) ih

theorem map_intervalPfaffian {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u : ℕ) (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) :
    f (intervalPfaffian u I t) = intervalPfaffian u I (fun J => f (t J)) := by
  unfold intervalPfaffian
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro M hM
  rw [map_mul, map_pow, map_neg, map_one, map_edgeProduct]
  congr 2
  funext a b
  exact map_intervalWeight f I t a b
theorem matching_length (u : ℕ) (M : List (ℕ × ℕ))
    (hM : M ∈ GilmoreCrossingNesting.matchingFinset u) : M.length = u := by
  have hpart := ((GilmoreCrossingNesting.mem_matchingFinset (u := u) (arcs := M)).mp hM).1
  have hlen : (GilmoreCrossingNesting.arcEndpoints M).length = 2*M.length := by
    induction M with
    | nil => rfl
    | cons e es ih => simp [GilmoreCrossingNesting.arcEndpoints] at ih ⊢; omega
  have hp := hpart.length_eq
  simp only [List.length_range] at hp
  omega

theorem intervalWeight_homogeneous (I : Finset (ℕ × ℕ)) (a b : ℕ) :
    (intervalWeight I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) a b).IsHomogeneous 1 := by
  unfold intervalWeight
  apply MvPolynomial.IsHomogeneous.sum
  intro J hJ
  split_ifs
  · exact MvPolynomial.isHomogeneous_X ℤ J
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem intervalProduct_homogeneous (I : Finset (ℕ × ℕ)) (M : List (ℕ × ℕ)) :
    (edgeProduct (intervalWeight I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))) M).IsHomogeneous M.length := by
  induction M with
  | nil => simpa [edgeProduct] using (MvPolynomial.isHomogeneous_one (σ := ℕ × ℕ) ℤ)
  | cons e es ih =>
    simp only [edgeProduct,List.map_cons,List.prod_cons,List.length_cons]
    simpa [Nat.add_comm,edgeProduct] using (intervalWeight_homogeneous I e.1 e.2).mul ih

theorem intervalPfaffian_homogeneous (u : ℕ) (I : Finset (ℕ × ℕ)) :
    (intervalPfaffian u I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))).IsHomogeneous u := by
  unfold intervalPfaffian
  apply MvPolynomial.IsHomogeneous.sum
  intro M hM
  have hs : ((-1 : MvPolynomial (ℕ × ℕ) ℤ)^(GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M)).IsHomogeneous 0 := by
    simpa using ((MvPolynomial.isHomogeneous_one (σ := ℕ × ℕ) ℤ).neg.pow _)
  have hp := intervalProduct_homogeneous I M
  rw [matching_length u M hM] at hp
  simpa using hs.mul hp

theorem support_card_le_degree {σ : Type*} (m : σ →₀ ℕ) : m.support.card ≤ Finsupp.degree m := by
  classical
  rw [Finsupp.degree_apply]
  calc
    m.support.card = ∑ _ ∈ m.support, (1:ℕ) := by simp
    _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum (by intro x hx; have := Finsupp.mem_support_iff.mp hx; omega)
noncomputable def specializeVariables {σ : Type*} (K : Finset σ) :
    MvPolynomial σ ℤ →+* MvPolynomial σ ℤ :=
  ((MvPolynomial.rename (Subtype.val : {x // x ∈ K} → σ)).comp
    (MvPolynomial.killCompl (f := (Subtype.val : {x // x ∈ K} → σ)) Subtype.val_injective)).toRingHom

theorem specializeVariables_X {σ : Type*} [DecidableEq σ] (K : Finset σ) (x : σ) :
    specializeVariables K (MvPolynomial.X x) = if x ∈ K then MvPolynomial.X x else 0 := by
  classical
  unfold specializeVariables
  change (MvPolynomial.rename (Subtype.val : {x // x ∈ K} → σ))
    (MvPolynomial.killCompl Subtype.val_injective (MvPolynomial.X x)) = _
  by_cases hx : x ∈ K
  · let y : {x // x ∈ K} := ⟨x,hx⟩
    have hxy : (Subtype.val y) = x := rfl
    rw [← hxy, ← MvPolynomial.rename_X, MvPolynomial.killCompl_rename_app, MvPolynomial.rename_X]
    simp [hxy,hx]
  · simp [MvPolynomial.killCompl, hx]

theorem specializeVariables_coeff {σ : Type*} (K : Finset σ) (p : MvPolynomial σ ℤ)
    (m : σ →₀ ℕ) (hm : m.support ⊆ K) :
    (specializeVariables K p).coeff m = p.coeff m := by
  classical
  let f : {x // x ∈ K} → σ := Subtype.val
  let m' := m.comapDomain f (Subtype.val_injective.injOn)
  have hrange : (↑m.support : Set σ) ⊆ Set.range f := by
    intro x hx
    exact ⟨⟨x,hm hx⟩,rfl⟩
  have hmap : Finsupp.mapDomain f m' = m := Finsupp.mapDomain_comapDomain f Subtype.val_injective m hrange
  unfold specializeVariables
  change ((MvPolynomial.rename f) (MvPolynomial.killCompl Subtype.val_injective p)).coeff m = p.coeff m
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain f Subtype.val_injective, MvPolynomial.coeff_killCompl]
theorem intervalPfaffian_weight_congr {R : Type*} [CommRing R] (u : ℕ)
    (I J : Finset (ℕ × ℕ)) (t s : ℕ × ℕ → R)
    (h : ∀ a b, intervalWeight I t a b = intervalWeight J s a b) :
    intervalPfaffian u I t = intervalPfaffian u J s := by
  unfold intervalPfaffian
  apply Finset.sum_congr rfl
  intro M hM
  congr 1
  apply congrArg (fun w => edgeProduct w M)
  funext a b
  exact h a b

theorem specialize_intervalPfaffian (u : ℕ) (I K : Finset (ℕ × ℕ)) :
    specializeVariables K (intervalPfaffian u I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))) =
      intervalPfaffian u (I.filter (fun J => J ∈ K)) (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) := by
  classical
  rw [map_intervalPfaffian]
  apply intervalPfaffian_weight_congr
  intro a b
  simp only [intervalWeight,specializeVariables_X,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs <;> simp_all
noncomputable def intervalUniverse (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n).product (Finset.range n)).filter (fun J => J.1 ≤ J.2)

theorem mem_intervalUniverse (n : ℕ) (J : ℕ × ℕ) :
    J ∈ intervalUniverse n ↔ J.1 ≤ J.2 ∧ J.2 < n := by
  rcases J with ⟨a,b⟩
  simp [intervalUniverse]
  omega

theorem intervalPfaffian_extend {R : Type*} [CommRing R] (u : ℕ)
    (I U : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) (hsub : I ⊆ U) :
    intervalPfaffian u I t = intervalPfaffian u U (fun J => if J ∈ I then t J else 0) := by
  classical
  apply intervalPfaffian_weight_congr
  intro a b
  unfold intervalWeight
  symm
  calc
    _ = ∑ J ∈ I, if J.1 ≤ a ∧ a ≤ J.2 ∧ J.1 ≤ b ∧ b ≤ J.2 then (if J ∈ I then t J else 0) else 0 := by
      symm
      apply Finset.sum_subset hsub
      intro J hJU hJI
      simp [hJI]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J hJ
      simp [hJ]

theorem compressedIntervalWeights_nonnegative (u i : ℕ) (I : Finset (ℕ × ℕ)) (K : ℕ × ℕ) :
    NonnegativeCoeffs (compressedIntervalWeights u i I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) K) := by
  unfold compressedIntervalWeights
  apply coeffs_nonnegative_sum
  intro J hJ
  exact coeffs_nonnegative_X J

theorem compressed_intervalPfaffian_nonnegative (u i : ℕ) (hu : 0< u) (I : Finset (ℕ × ℕ))
    (hIH : NonnegativeCoeffs (intervalPfaffian u (intervalUniverse (2*u)) (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)))) :
    NonnegativeCoeffs (intervalPfaffian u (I.image (compressedInterval u i))
      (compressedIntervalWeights u i I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)))) := by
  classical
  let U := intervalUniverse (2*u)
  let I' := I.image (compressedInterval u i)
  let t := compressedIntervalWeights u i I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))
  have hsub : I' ⊆ U := by
    intro J hJ
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hJ
    exact (mem_intervalUniverse _ _).mpr (compressedInterval_valid u i K hu)
  let g : ℕ × ℕ → MvPolynomial (ℕ × ℕ) ℤ := fun J => if J ∈ I' then t J else 0
  have hg : ∀ J, NonnegativeCoeffs (g J) := by
    intro J
    by_cases h : J ∈ I'
    · simp only [g,if_pos h]
      exact compressedIntervalWeights_nonnegative u i I J
    · simp only [g,if_neg h]
      simpa using (coeffs_nonnegative_C (σ := ℕ × ℕ) 0 (by omega))
  have hp := coeffs_nonnegative_substitution _ hIH g hg
  have hmap := map_intervalPfaffian (MvPolynomial.eval₂Hom (MvPolynomial.C : ℤ →+* MvPolynomial (ℕ × ℕ) ℤ) g)
    u U (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))
  change MvPolynomial.eval₂ (MvPolynomial.C : ℤ →+* MvPolynomial (ℕ × ℕ) ℤ) g (intervalPfaffian u U (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))) = intervalPfaffian u U (fun J => MvPolynomial.eval₂ (MvPolynomial.C : ℤ →+* MvPolynomial (ℕ × ℕ) ℤ) g (MvPolynomial.X J)) at hmap
  simp only [MvPolynomial.eval₂_X] at hmap
  rw [hmap] at hp
  have hext := intervalPfaffian_extend u I' U t hsub
  change NonnegativeCoeffs (intervalPfaffian u U g) at hp
  rw [← hext] at hp
  exact hp
theorem matchingFinset_zero : GilmoreCrossingNesting.matchingFinset 0 = {[]} := by
  classical
  ext M
  constructor
  · intro hM
    have hlen := matching_length 0 M hM
    have : M = [] := by cases M <;> simp_all
    simp [this]
  · intro hM
    have : M = [] := by simpa using hM
    subst M
    apply (GilmoreCrossingNesting.mem_matchingFinset (u := 0) (arcs := [])).mpr
    simp [GilmoreCrossingNesting.arcEndpoints]

theorem intervalPfaffian_zero {R : Type*} [CommRing R] (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → R) :
    intervalPfaffian 0 I t = 1 := by
  simp [intervalPfaffian,matchingFinset_zero,edgeProduct,GilmoreCrossingNesting.pairCount]

theorem intervalWeight_X_nonnegative (I : Finset (ℕ × ℕ)) (a b : ℕ) :
    NonnegativeCoeffs (intervalWeight I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) a b) := by
  unfold intervalWeight
  apply coeffs_nonnegative_sum
  intro J hJ
  split_ifs
  · exact coeffs_nonnegative_X J
  · simpa using (coeffs_nonnegative_C (σ := ℕ × ℕ) 0 (by omega))
theorem intervalPfaffian_coefficients_nonnegative (u : ℕ) :
    NonnegativeCoeffs (intervalPfaffian u (intervalUniverse (2*u)) (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))) := by
  classical
  induction u with
  | zero =>
    rw [intervalPfaffian_zero]
    simpa using (coeffs_nonnegative_C (σ := ℕ × ℕ) 1 (by omega))
  | succ u ih =>
    intro m
    by_cases hdeg : Finsupp.degree m = u+1
    · let U := intervalUniverse (2*(u+1))
      let I := U.filter (fun J => J ∈ m.support)
      have hcard : I.card ≤ u+1 := by
        have hsub : I ⊆ m.support := by intro J hJ; exact (Finset.mem_filter.mp hJ).2
        have := Finset.card_le_card hsub
        have := support_card_le_degree m
        omega
      have hvalid : ∀ J ∈ I, J.1 ≤ J.2 ∧ J.2 < 2*(u+1) := by
        intro J hJ
        exact (mem_intervalUniverse _ _).mp (Finset.mem_filter.mp hJ).1
      have hcoeff : (intervalPfaffian (u+1) U (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))).coeff m =
          (intervalPfaffian (u+1) I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))).coeff m := by
        have h := specializeVariables_coeff m.support (intervalPfaffian (u+1) U (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))) m (by rfl)
        rw [specialize_intervalPfaffian] at h
        exact h.symm
      change 0 ≤ (intervalPfaffian (u+1) U (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))).coeff m
      rw [hcoeff]
      rcases sparse_interval_inductive_step u I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) hcard hvalid with hz | ⟨i,hi,heq⟩
      · change intervalPfaffian (u+1) I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) = 0 at hz
        rw [hz]
        simp
      · change intervalPfaffian (u+1) I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) =
            intervalWeight I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) i (i+1) *
              intervalPfaffian u (I.image (compressedInterval u i))
                (compressedIntervalWeights u i I (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))) at heq
        rw [heq]
        apply coeffs_nonnegative_mul
        · exact intervalWeight_X_nonnegative I i (i+1)
        · by_cases hu : 0< u
          · exact compressed_intervalPfaffian_nonnegative u i hu I ih
          · have hu0 : u=0 := by omega
            subst u
            rw [intervalPfaffian_zero]
            simpa using (coeffs_nonnegative_C (σ := ℕ × ℕ) 1 (by omega))
    · have hh := intervalPfaffian_homogeneous (u+1) (intervalUniverse (2*(u+1)))
      rw [hh.coeff_eq_zero hdeg]
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianPositive.lean =====
section
namespace JohnsonPfaffian
open MvPolynomial

theorem eval_nonnegative_of_coeffs {σ : Type*} (p : MvPolynomial σ ℤ)
    (hp : NonnegativeCoeffs p) (g : σ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ MvPolynomial.eval₂ (Int.castRingHom ℝ) g p := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply Finset.sum_nonneg
  intro m hm
  apply mul_nonneg
  · show (0:ℝ) ≤ ((MvPolynomial.coeff m p : ℤ) : ℝ)
    exact_mod_cast hp m
  · exact Finset.prod_nonneg (fun x hx => pow_nonneg (hg x) _)

theorem intervalPfaffian_nonnegative (u : ℕ) (I : Finset (ℕ × ℕ)) (t : ℕ × ℕ → ℝ)
    (hvalid : ∀ J ∈ I, J.1 ≤ J.2 ∧ J.2 < 2*u) (ht : ∀ J ∈ I, 0 ≤ t J) :
    0 ≤ intervalPfaffian u I t := by
  classical
  let U := intervalUniverse (2*u)
  have hsub : I ⊆ U := by
    intro J hJ
    exact (mem_intervalUniverse _ _).mpr (hvalid J hJ)
  let g : ℕ × ℕ → ℝ := fun J => if J ∈ I then t J else 0
  have hg : ∀ J, 0 ≤ g J := by
    intro J
    by_cases h : J ∈ I
    · simp [g,h,ht J h]
    · simp [g,h]
  have hp := eval_nonnegative_of_coeffs (intervalPfaffian u U (fun J => MvPolynomial.X J))
    (intervalPfaffian_coefficients_nonnegative u) g hg
  have hmap := map_intervalPfaffian (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) g)
    u U (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ))
  change MvPolynomial.eval₂ (Int.castRingHom ℝ) g (intervalPfaffian u U (fun J => MvPolynomial.X J)) =
    intervalPfaffian u U (fun J => MvPolynomial.eval₂ (Int.castRingHom ℝ) g (MvPolynomial.X J)) at hmap
  simp only [MvPolynomial.eval₂_X] at hmap
  rw [hmap, ← intervalPfaffian_extend u I U t hsub] at hp
  exact hp
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianPrefix.lean =====
section
namespace JohnsonPfaffian

theorem coeffs_nonnegative_pderiv {σ : Type*} (p : MvPolynomial σ ℤ)
    (hp : NonnegativeCoeffs p) (i : σ) : NonnegativeCoeffs (MvPolynomial.pderiv i p) := by
  classical
  intro m
  rw [MvPolynomial.coeff_pderiv]
  apply mul_nonneg (hp _)
  positivity

theorem intervalPfaffian_pderiv_nonnegative (u : ℕ) (i : ℕ × ℕ) (g : ℕ × ℕ → ℝ)
    (hg : ∀ J, 0 ≤ g J) :
    0 ≤ MvPolynomial.eval₂ (Int.castRingHom ℝ) g
      (MvPolynomial.pderiv i (intervalPfaffian u (intervalUniverse (2*u)) (fun J => MvPolynomial.X J))) :=
  eval_nonnegative_of_coeffs _ (coeffs_nonnegative_pderiv _ (intervalPfaffian_coefficients_nonnegative u) i) g hg
theorem eval_deriv_edgeProduct {σ : Type*} (i : σ) (g : σ → ℝ)
    (w : ℕ → ℕ → MvPolynomial σ ℤ) (M : List (ℕ × ℕ)) (e : ℕ × ℕ) (he : e ∈ M)
    (hz : MvPolynomial.eval₂ (Int.castRingHom ℝ) g (w e.1 e.2) = 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) g (MvPolynomial.pderiv i (edgeProduct w M)) =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) g (MvPolynomial.pderiv i (w e.1 e.2)) *
        edgeProduct (fun a b => MvPolynomial.eval₂ (Int.castRingHom ℝ) g (w a b)) (M.erase e) := by
  have heq : edgeProduct w M = w e.1 e.2 * edgeProduct w (M.erase e) := by
    unfold edgeProduct
    rw [((List.perm_cons_erase he).map (fun f => w f.1 f.2)).prod_eq]
    simp
  rw [heq,MvPolynomial.pderiv_mul]
  let E := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) g
  change E (_ + _) = E _ * _
  rw [map_add,map_mul,map_mul]
  change _ + MvPolynomial.eval₂ (Int.castRingHom ℝ) g (w e.1 e.2) * _ = _
  rw [hz,zero_mul,add_zero]
  congr 1
  exact map_edgeProduct E w (M.erase e)
theorem intervalWeight_eval_first_zero (n j : ℕ) (g : ℕ × ℕ → ℝ)
    (hg : ∀ J, J.1=0 → g J = 0) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) g
      (intervalWeight (intervalUniverse n) (fun J => MvPolynomial.X J) 0 j) = 0 := by
  let E := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) g
  change E (intervalWeight (intervalUniverse n) (fun J => MvPolynomial.X J) 0 j) = 0
  rw [map_intervalWeight]
  unfold intervalWeight
  apply Finset.sum_eq_zero
  intro J hJ
  split_ifs with h
  · have hj : J.1=0 := by omega
    simpa [E] using hg J hj
  · rfl

theorem intervalWeight_deriv_first (n q j : ℕ) (hq : q< n) :
    MvPolynomial.pderiv (0,q)
      (intervalWeight (intervalUniverse n) (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) 0 j) =
        if j≤ q then 1 else 0 := by
  classical
  have hderiv : MvPolynomial.pderiv (0,q)
      (intervalWeight (intervalUniverse n) (fun J => (MvPolynomial.X J : MvPolynomial (ℕ × ℕ) ℤ)) 0 j) =
      ∑ x ∈ intervalUniverse n, if x.1 ≤ 0 ∧ 0 ≤ x.2 ∧ x.1 ≤ j ∧ j ≤ x.2 then
        (if x = (0,q) then 1 else 0) else 0 := by
    unfold intervalWeight
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : x.1 = 0 ∧ x.1 ≤ j ∧ j ≤ x.2
    · simp [h,MvPolynomial.pderiv_X,Pi.single_apply]
    · simp [h]
  rw [hderiv]
  have hmem : (0,q) ∈ intervalUniverse n := (mem_intervalUniverse n (0,q)).mpr (by simp [hq])
  calc
    _ = ∑ x ∈ intervalUniverse n, if x=(0,q) then (if j≤ q then (1 : MvPolynomial (ℕ × ℕ) ℤ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : x=(0,q)
      · subst x; simp
      · simp [h]
    _ = _ := by simp [hmem]
noncomputable def borderWeight (q : ℕ) (w : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  if a=0 then (if b≤ q then 1 else 0) else w a b

theorem matching_has_zero_edge (u : ℕ) (M : List (ℕ × ℕ))
    (hM : M ∈ GilmoreCrossingNesting.matchingFinset (u+1)) :
    ∃ j, (0,j) ∈ M ∧ 0< j := by
  obtain ⟨e,he,hei⟩ := matching_edge_at_vertex (u+1) 0 M hM (by omega)
  have heord := (valid_matching_edges (u+1) M hM e he).1
  have he0 : e.1=0 := by rcases hei with h | h <;> omega
  refine ⟨e.2,?_,by omega⟩
  simpa [← he0] using he

theorem border_edgeProduct (u q j : ℕ) (w : ℕ → ℕ → ℝ) (M : List (ℕ × ℕ))
    (hM : M ∈ GilmoreCrossingNesting.matchingFinset (u+1)) (he : (0,j) ∈ M) :
    edgeProduct (borderWeight q w) M = (if j≤ q then 1 else 0) * edgeProduct w (M.erase (0,j)) := by
  have hsort := ((GilmoreCrossingNesting.mem_matchingFinset (u := u+1) (arcs := M)).mp hM).2.2
  have hn : M.Nodup := List.nodup_iff_pairwise_ne.mpr (hsort.imp (by intro a b h hab; subst b; omega))
  have hrest : edgeProduct (borderWeight q w) (M.erase (0,j)) = edgeProduct w (M.erase (0,j)) := by
    unfold edgeProduct
    apply congrArg List.prod
    apply List.map_congr_left
    intro e he'
    have he'' := (List.Nodup.mem_erase_iff hn).mp he'
    have hdis := matching_edges_disjoint (u+1) M hM e (0,j) he''.2 he he''.1
    have he0 : e.1 ≠ 0 := by
      intro hz
      have hh := List.disjoint_left.mp hdis (by simp : e.1 ∈ [e.1,e.2])
      apply hh
      simp [hz]
    simp [borderWeight,he0]
  have hp : edgeProduct (borderWeight q w) M = borderWeight q w 0 j * edgeProduct (borderWeight q w) (M.erase (0,j)) := by
    unfold edgeProduct
    rw [((List.perm_cons_erase he).map (fun e => borderWeight q w e.1 e.2)).prod_eq]
    simp
  rw [hp,hrest]
  simp [borderWeight]
theorem intervalPfaffian_deriv_border (u q : ℕ) (hq : q < 2*(u+1))
    (g : ℕ × ℕ → ℝ) (hg0 : ∀ J, J.1=0 → g J=0) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) g
      (MvPolynomial.pderiv (0,q) (intervalPfaffian (u+1) (intervalUniverse (2*(u+1))) (fun J => MvPolynomial.X J))) =
    ∑ M ∈ GilmoreCrossingNesting.matchingFinset (u+1),
      (-1:ℝ)^(GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M) *
        edgeProduct (borderWeight q (intervalWeight (intervalUniverse (2*(u+1))) g)) M := by
  classical
  let W : ℕ → ℕ → MvPolynomial (ℕ × ℕ) ℤ := intervalWeight (intervalUniverse (2*(u+1))) (fun J => MvPolynomial.X J)
  let E := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) g
  unfold intervalPfaffian
  rw [map_sum]
  change E (∑ M ∈ GilmoreCrossingNesting.matchingFinset (u+1), _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro M hM
  obtain ⟨j,he,hj⟩ := matching_has_zero_edge u M hM
  let k := GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M
  have hsign : (-1 : MvPolynomial (ℕ × ℕ) ℤ)^k = MvPolynomial.C ((-1:ℤ)^k) := by simp
  change E (MvPolynomial.pderiv (0,q) ((-1 : MvPolynomial (ℕ × ℕ) ℤ)^k * edgeProduct W M)) = _
  rw [hsign,MvPolynomial.pderiv_C_mul,map_mul]
  have hEw : ∀ a b, E (W a b) = intervalWeight (intervalUniverse (2*(u+1))) g a b := by
    intro a b
    rw [map_intervalWeight]
    simp [E]
  have hz : MvPolynomial.eval₂ (Int.castRingHom ℝ) g (W 0 j) = 0 :=
    intervalWeight_eval_first_zero _ j g hg0
  have hp := eval_deriv_edgeProduct (0,q) g W M (0,j) he hz
  change E (MvPolynomial.pderiv (0,q) (edgeProduct W M)) = _ at hp
  rw [hp, border_edgeProduct u q j _ M hM he]
  have hd : MvPolynomial.eval₂ (Int.castRingHom ℝ) g (MvPolynomial.pderiv (0,q) (W 0 j)) = if j≤ q then 1 else 0 := by
    rw [intervalWeight_deriv_first _ q j hq]
    split_ifs <;> simp
  rw [hd]
  have hwprod : edgeProduct (fun a b => MvPolynomial.eval₂ (Int.castRingHom ℝ) g (W a b)) (M.erase (0,j)) =
      edgeProduct (intervalWeight (intervalUniverse (2*(u+1))) g) (M.erase (0,j)) := by
    apply congrArg (fun w => edgeProduct w _)
    funext a b
    exact hEw a b
  rw [hwprod]
  simp [E,k]
theorem border_prefix_matching_nonnegative (u q : ℕ) (hq : q<2*(u+1))
    (g : ℕ × ℕ → ℝ) (hg : ∀ J, 0 ≤ g J) (hg0 : ∀ J, J.1=0 → g J=0) :
    0 ≤ ∑ M ∈ GilmoreCrossingNesting.matchingFinset (u+1),
      (-1:ℝ)^(GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution M) *
        edgeProduct (borderWeight q (intervalWeight (intervalUniverse (2*(u+1))) g)) M := by
  have hp := intervalPfaffian_pderiv_nonnegative (u+1) (0,q) g hg
  rw [intervalPfaffian_deriv_border u q hq g hg0] at hp
  exact hp
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianExpansion.lean =====
section
namespace JohnsonPfaffian
open GilmoreCrossingNesting

noncomputable def zeroPartner (u : ℕ) (M : List (ℕ × ℕ)) : ℕ :=
  if h : M ∈ matchingFinset (u+1) then Classical.choose (matching_has_zero_edge u M h) else 0

theorem zeroPartner_spec (u : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset (u+1)) :
    (0,zeroPartner u M) ∈ M ∧ 0< zeroPartner u M ∧ zeroPartner u M < 2*(u+1) := by
  classical
  have h := Classical.choose_spec (matching_has_zero_edge u M hM)
  have hval := valid_matching_edges (u+1) M hM _ h.1
  simp only [zeroPartner, dif_pos hM]
  exact ⟨h.1,h.2,hval.2⟩

noncomputable def residualTerm (u : ℕ) (w : ℕ → ℕ → ℝ) (M : List (ℕ × ℕ)) : ℝ :=
  (-1:ℝ)^(pairCount crossContribution M) * edgeProduct w (M.erase (0,zeroPartner u M))

noncomputable def borderPrefix (u q : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ M ∈ matchingFinset (u+1), (-1:ℝ)^(pairCount crossContribution M) * edgeProduct (borderWeight q w) M

theorem borderPrefix_eq_sum (u q : ℕ) (w : ℕ → ℕ → ℝ) :
    borderPrefix u q w = ∑ M ∈ matchingFinset (u+1),
      (if zeroPartner u M ≤ q then residualTerm u w M else 0) := by
  unfold borderPrefix
  apply Finset.sum_congr rfl
  intro M hM
  have hp := zeroPartner_spec u M hM
  rw [border_edgeProduct u q (zeroPartner u M) w M hM hp.1]
  unfold residualTerm
  split_ifs <;> ring

theorem borderPrefix_zero (u : ℕ) (w : ℕ → ℕ → ℝ) : borderPrefix u 0 w = 0 := by
  rw [borderPrefix_eq_sum]
  apply Finset.sum_eq_zero
  intro M hM
  have h := (zeroPartner_spec u M hM).2.1
  simp [show ¬zeroPartner u M ≤ 0 by omega]

theorem prefix_difference (u q : ℕ) (w : ℕ → ℕ → ℝ) :
    borderPrefix u (q+1) w - borderPrefix u q w =
      ∑ M ∈ matchingFinset (u+1), if zeroPartner u M = q+1 then residualTerm u w M else 0 := by
  rw [borderPrefix_eq_sum,borderPrefix_eq_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro M hM
  split_ifs <;> simp_all
  all_goals omega
theorem matching_term_factor (u : ℕ) (w : ℕ → ℕ → ℝ) (M : List (ℕ × ℕ))
    (hM : M ∈ matchingFinset (u+1)) :
    (-1:ℝ)^(pairCount crossContribution M) * edgeProduct w M =
      w 0 (zeroPartner u M) * residualTerm u w M := by
  have he := (zeroPartner_spec u M hM).1
  have hp : edgeProduct w M = w 0 (zeroPartner u M) * edgeProduct w (M.erase (0,zeroPartner u M)) := by
    unfold edgeProduct
    rw [((List.perm_cons_erase he).map (fun e => w e.1 e.2)).prod_eq]
    simp
  rw [hp]
  unfold residualTerm
  ring

theorem matchingPfaffian_first_row (u : ℕ) (w : ℕ → ℕ → ℝ) :
    matchingPfaffian (u+1) w =
      ∑ j ∈ Finset.range (2*u+1), w 0 (j+1) * (borderPrefix u (j+1) w - borderPrefix u j w) := by
  unfold matchingPfaffian
  simp_rw [prefix_difference, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro M hM
  rw [matching_term_factor u w M hM]
  have hp := zeroPartner_spec u M hM
  let p := zeroPartner u M
  have hp0 : 0< p := hp.2.1
  have hpmax : p<2*(u+1) := hp.2.2
  have hmem : p-1 ∈ Finset.range (2*u+1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (p-1)]
  · have hpval : p-1+1 = zeroPartner u M := by dsimp [p]; omega
    simp only [hpval, ite_true]
  · intro j hj hjne
    have hn : zeroPartner u M ≠ j+1 := by dsimp [p] at hjne; omega
    simp [hn]
  · intro hn
    exact False.elim (hn hmem)
theorem intervalWeight_nonnegative (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ)
    (hg : ∀ J ∈ I, 0≤ g J) (a b : ℕ) : 0 ≤ intervalWeight I g a b := by
  unfold intervalWeight
  apply Finset.sum_nonneg
  intro J hJ
  split_ifs <;> simp_all

theorem intervalWeight_antitone_right (I : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ)
    (hg : ∀ J ∈ I, 0≤ g J) (a b c : ℕ) (hab : a≤ b) (hbc : b≤ c) :
    intervalWeight I g a c ≤ intervalWeight I g a b := by
  unfold intervalWeight
  apply Finset.sum_le_sum
  intro J hJ
  have hgJ := hg J hJ
  split_ifs <;> simp_all
  all_goals omega

theorem interval_endpoint_prefix_bound (u : ℕ) (hu : 0< u) (g : ℕ × ℕ → ℝ)
    (hg : ∀ J, 0≤ g J) (hg0 : ∀ J, J.1=0 → g J=0) :
    let w := intervalWeight (intervalUniverse (2*(u+1))) g
    w 0 (2*u+1) * (borderPrefix u (2*u+1) w - borderPrefix u (2*u) w) ≤ matchingPfaffian (u+1) w := by
  let w := intervalWeight (intervalUniverse (2*(u+1))) g
  let a : ℕ → ℝ := fun j => w 0 (j+1)
  let z : ℕ → ℝ := fun q => borderPrefix u q w
  have hz0 : z 0 = 0 := borderPrefix_zero u w
  have hapos : 0 ≤ a (2*u-1) := intervalWeight_nonnegative _ _ (by intro J hJ; exact hg J) _ _
  have hz : ∀ q ≤ (2*u-1)+1, 0 ≤ z q := by
    intro q hq
    have hq' : q < 2*(u+1) := by omega
    exact border_prefix_matching_nonnegative u q hq' g hg hg0
  have hmono : ∀ j < 2*u-1, a (j+1) ≤ a j := by
    intro j hj
    exact intervalWeight_antitone_right _ _ (by intro J hJ; exact hg J) _ _ _ (by omega) (by omega)
  have hpartial := nonnegative_prefix_expansion a z (2*u-1) hz0 hapos hz hmono
  have hN : 2*u-1+1 = 2*u := by omega
  rw [hN] at hpartial
  change w 0 (2*u+1) * (z (2*u+1)-z (2*u)) ≤ matchingPfaffian (u+1) w
  rw [matchingPfaffian_first_row, Finset.sum_range_succ]
  change w 0 (2*u+1) * (z (2*u+1)-z (2*u)) ≤
    (∑ j ∈ Finset.range (2*u), a j * (z (j+1)-z j)) + w 0 (2*u+1) * (z (2*u+1)-z (2*u))
  linarith
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianEndpoint.lean =====
section
namespace JohnsonPfaffian
open GilmoreCrossingNesting

theorem borderPrefix_interior_congr (u q : ℕ) (w v : ℕ → ℕ → ℝ)
    (h : ∀ a b, 0< a → a< b → b<2*(u+1) → w a b = v a b) :
    borderPrefix u q w = borderPrefix u q v := by
  unfold borderPrefix
  apply Finset.sum_congr rfl
  intro M hM
  congr 1
  unfold edgeProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro e he
  have hv := valid_matching_edges (u+1) M hM e he
  by_cases h0 : e.1=0
  · simp [borderWeight,h0]
  · simp [borderWeight,h0,h e.1 e.2 (by omega) hv.1 hv.2]

theorem general_endpoint_prefix_bound (u : ℕ) (hu : 0< u) (w : ℕ → ℕ → ℝ)
    (g : ℕ × ℕ → ℝ) (hg : ∀ J, 0≤ g J) (hg0 : ∀ J, J.1=0 → g J=0)
    (hint : ∀ a b, 0< a → a< b → b<2*(u+1) →
      w a b = intervalWeight (intervalUniverse (2*(u+1))) g a b)
    (hpos : ∀ j, 0< j → j<2*(u+1) → 0≤ w 0 j)
    (hmono : ∀ j, 0< j → j+1<2*(u+1) → w 0 (j+1) ≤ w 0 j) :
    w 0 (2*u+1) * (borderPrefix u (2*u+1) w - borderPrefix u (2*u) w) ≤ matchingPfaffian (u+1) w := by
  let a : ℕ → ℝ := fun j => w 0 (j+1)
  let z : ℕ → ℝ := fun q => borderPrefix u q w
  have hz0 : z 0 = 0 := borderPrefix_zero u w
  have hapos : 0 ≤ a (2*u-1) := hpos _ (by omega) (by omega)
  have hz : ∀ q ≤ (2*u-1)+1, 0 ≤ z q := by
    intro q hq
    have hq' : q < 2*(u+1) := by omega
    rw [show z q = borderPrefix u q (intervalWeight (intervalUniverse (2*(u+1))) g) from borderPrefix_interior_congr u q w _ hint]
    exact border_prefix_matching_nonnegative u q hq' g hg hg0
  have hmono' : ∀ j < 2*u-1, a (j+1) ≤ a j := by
    intro j hj
    exact hmono (j+1) (by omega) (by omega)
  have hpartial := nonnegative_prefix_expansion a z (2*u-1) hz0 hapos hz hmono'
  have hN : 2*u-1+1 = 2*u := by omega
  rw [hN] at hpartial
  rw [matchingPfaffian_first_row, Finset.sum_range_succ]
  change w 0 (2*u+1) * (z (2*u+1)-z (2*u)) ≤
    (∑ j ∈ Finset.range (2*u), a j * (z (j+1)-z j)) + w 0 (2*u+1) * (z (2*u+1)-z (2*u))
  linarith
def interiorInterval (J : ℕ × ℕ) : ℕ × ℕ :=
  if J.2=0 then (1,1) else (max J.1 1,J.2)

theorem interiorInterval_valid (n : ℕ) (hn : 1< n) (J : ℕ × ℕ)
    (hJ : J ∈ intervalUniverse n) : interiorInterval J ∈ intervalUniverse n := by
  have hv := (mem_intervalUniverse n J).mp hJ
  apply (mem_intervalUniverse n (interiorInterval J)).mpr
  unfold interiorInterval
  split_ifs <;> simp_all
  all_goals omega

theorem interiorInterval_first_pos (J : ℕ × ℕ) : 0<(interiorInterval J).1 := by
  unfold interiorInterval
  split_ifs <;> simp_all

theorem interiorInterval_covers (J : ℕ × ℕ) (a b : ℕ)
    (ha : 0< a) (hab : a< b) :
    ((interiorInterval J).1 ≤ a ∧ a ≤ (interiorInterval J).2 ∧
      (interiorInterval J).1 ≤ b ∧ b ≤ (interiorInterval J).2) ↔
    (J.1 ≤ a ∧ a ≤ J.2 ∧ J.1 ≤ b ∧ b ≤ J.2) := by
  unfold interiorInterval
  split_ifs <;> simp_all <;> omega

noncomputable def interiorWeights (n : ℕ) (t : ℕ × ℕ → ℝ) (K : ℕ × ℕ) : ℝ :=
  ∑ J ∈ (intervalUniverse n).filter (fun J => interiorInterval J = K), t J

theorem interiorWeights_nonnegative (n : ℕ) (t : ℕ × ℕ → ℝ)
    (ht : ∀ J ∈ intervalUniverse n, 0≤ t J) (K : ℕ × ℕ) : 0 ≤ interiorWeights n t K := by
  unfold interiorWeights
  apply Finset.sum_nonneg
  intro J hJ
  exact ht J (Finset.mem_filter.mp hJ).1

theorem interiorWeights_zero_first (n : ℕ) (t : ℕ × ℕ → ℝ) (K : ℕ × ℕ)
    (h0 : K.1=0) : interiorWeights n t K = 0 := by
  unfold interiorWeights
  apply Finset.sum_eq_zero
  intro J hJ
  have heq := (Finset.mem_filter.mp hJ).2
  have hp := interiorInterval_first_pos J
  rw [heq,h0] at hp
  omega

theorem intervalWeight_interior (n : ℕ) (hn : 1< n) (t : ℕ × ℕ → ℝ) (a b : ℕ)
    (ha : 0< a) (hab : a< b) :
    intervalWeight (intervalUniverse n) t a b = intervalWeight (intervalUniverse n) (interiorWeights n t) a b := by
  classical
  unfold intervalWeight interiorWeights
  have hfiber := Finset.sum_fiberwise_of_maps_to (t := intervalUniverse n)
    (g := interiorInterval) (fun J hJ => interiorInterval_valid n hn J hJ)
    (fun J => if J.1 ≤ a ∧ a ≤ J.2 ∧ J.1 ≤ b ∧ b ≤ J.2 then t J else 0)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro K hK
  by_cases hKcond : K.1 ≤ a ∧ a ≤ K.2 ∧ K.1 ≤ b ∧ b ≤ K.2
  · simp only [if_pos hKcond]
    apply Finset.sum_congr rfl
    intro J hJ
    have hj := (Finset.mem_filter.mp hJ).2
    have hc := (interiorInterval_covers J a b ha hab).mp (by simpa [hj] using hKcond)
    simp [hc]
  · simp only [if_neg hKcond]
    apply Finset.sum_eq_zero
    intro J hJ
    have hj := (Finset.mem_filter.mp hJ).2
    have hc : ¬(J.1 ≤ a ∧ a ≤ J.2 ∧ J.1 ≤ b ∧ b ≤ J.2) := by
      intro h
      apply hKcond
      simpa [hj] using (interiorInterval_covers J a b ha hab).mpr h
    simp [hc]
theorem interval_endpoint_prefix_general (u : ℕ) (hu : 0< u) (t : ℕ × ℕ → ℝ)
    (ht : ∀ J ∈ intervalUniverse (2*(u+1)), 0≤ t J) :
    let w := intervalWeight (intervalUniverse (2*(u+1))) t
    w 0 (2*u+1) * (borderPrefix u (2*u+1) w - borderPrefix u (2*u) w) ≤ matchingPfaffian (u+1) w := by
  let n := 2*(u+1)
  let w := intervalWeight (intervalUniverse n) t
  let g := interiorWeights n t
  have hn : 1< n := by dsimp [n]; omega
  have hg : ∀ J, 0≤ g J := interiorWeights_nonnegative n t ht
  have hg0 : ∀ J, J.1=0 → g J=0 := interiorWeights_zero_first n t
  have hint : ∀ a b, 0< a → a< b → b<2*(u+1) → w a b = intervalWeight (intervalUniverse (2*(u+1))) g a b := by
    intro a b ha hab hb
    exact intervalWeight_interior n hn t a b ha hab
  have hpos : ∀ j, 0< j → j<2*(u+1) → 0≤ w 0 j := by
    intro j hj hj'
    exact intervalWeight_nonnegative _ _ ht _ _
  have hmono : ∀ j, 0< j → j+1<2*(u+1) → w 0 (j+1) ≤ w 0 j := by
    intro j hj hj'
    exact intervalWeight_antitone_right _ _ ht 0 j (j+1) (by omega) (by omega)
  exact general_endpoint_prefix_bound u hu w g hg hg0 hint hpos hmono
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianOuter.lean =====
section
namespace JohnsonPfaffian
open GilmoreCrossingNesting

def outerMatching (u : ℕ) (M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (0,2*u+1) :: M.map (mapEndpoints Nat.succ)

theorem outer_range_perm (u : ℕ) :
    (0::(2*u+1)::(List.range (2*u)).map Nat.succ).Perm (List.range (2*(u+1))) := by
  have hp : ((2*u+1)::(List.range (2*u)).map Nat.succ).Perm
      ((List.range (2*u)).map Nat.succ ++ [2*u+1]) := by
    simpa using (List.perm_middle (a := 2*u+1) (l₁ := (List.range (2*u)).map Nat.succ) (l₂ := [])).symm
  have hr : List.range (2*(u+1)) = 0 :: ((List.range (2*u)).map Nat.succ ++ [2*u+1]) := by
    have hn : 2*(u+1) = (2*u+1)+1 := by omega
    rw [hn,List.range_succ_eq_map,List.range_succ]
    simp
  rw [hr]
  exact hp.cons 0

theorem outerMatching_valid (u : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) :
    outerMatching u M ∈ matchingFinset (u+1) := by
  obtain ⟨hpart,hord,hsort⟩ := (mem_matchingFinset (u := u) (arcs := M)).mp hM
  apply (mem_matchingFinset (u := u+1) (arcs := outerMatching u M)).mpr
  refine ⟨?_,?_,?_⟩
  · simp only [outerMatching,arcEndpoints,List.flatMap_cons,List.cons_append,List.nil_append]
    have hp := (hpart.map Nat.succ).trans (List.Perm.refl _)
    have hmap : (M.map (mapEndpoints Nat.succ)).flatMap (fun e => [e.1,e.2]) = (arcEndpoints M).map Nat.succ := by
      exact arcEndpoints_mapEndpoints Nat.succ M
    rw [hmap]
    exact ((hp.cons (2*u+1)).cons 0).trans (outer_range_perm u)
  · intro e he
    simp only [outerMatching,List.mem_cons,List.mem_map] at he
    rcases he with rfl | ⟨f,hf,rfl⟩
    · simp
    · exact Nat.succ_lt_succ (hord f hf)
  · apply List.pairwise_cons.mpr
    constructor
    · intro e he
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      have hv := valid_matching_edges u M hM f hf
      change Nat.succ f.2 < 2*u+1
      omega
    · exact hsort.map (mapEndpoints Nat.succ) (by intro a b hab; exact Nat.succ_lt_succ hab)
theorem outerMatching_surjective (u : ℕ) (N : List (ℕ × ℕ))
    (hN : N ∈ matchingFinset (u+1)) (he : (0,2*u+1) ∈ N) :
    ∃ M ∈ matchingFinset u, outerMatching u M = N := by
  let R := N.erase (0,2*u+1)
  obtain ⟨hpart,hord,hsort⟩ := (mem_matchingFinset (u := u+1) (arcs := N)).mp hN
  have hp := List.perm_cons_erase he
  have hflat : (arcEndpoints ((0,2*u+1)::R)).Perm (arcEndpoints N) := by
    unfold arcEndpoints
    apply hp.symm.flatMap
    intro a ha
    rfl
  have hrange := (hflat.trans hpart).trans (outer_range_perm u).symm
  have hrest : (arcEndpoints R).Perm ((List.range (2*u)).map Nat.succ) := by
    simp only [arcEndpoints,List.flatMap_cons,List.cons_append,List.nil_append] at hrange ⊢
    exact hrange.cons_inv.cons_inv
  have hpos : ∀ x ∈ arcEndpoints R, 0< x := by
    intro x hx
    have hx' := hrest.mem_iff.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx'
    omega
  have hedge (e : ℕ × ℕ) (he' : e ∈ R) : 0< e.1 ∧ 0< e.2 := by
    constructor
    · apply hpos
      unfold arcEndpoints
      exact List.mem_flatMap.mpr ⟨e,he',by simp⟩
    · apply hpos
      unfold arcEndpoints
      exact List.mem_flatMap.mpr ⟨e,he',by simp⟩
  let M := R.map (mapEndpoints Nat.pred)
  have hback : M.map (mapEndpoints Nat.succ) = R := by
    dsimp [M]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id R]
    apply List.map_congr_left
    intro e he'
    obtain ⟨h1,h2⟩ := hedge e he'
    change (Nat.succ (Nat.pred e.1), Nat.succ (Nat.pred e.2)) = e
    exact Prod.ext (Nat.succ_pred_eq_of_pos h1) (Nat.succ_pred_eq_of_pos h2)
  have hM : M ∈ matchingFinset u := by
    apply (mem_matchingFinset (u := u) (arcs := M)).mpr
    refine ⟨?_,?_,?_⟩
    · dsimp [M]
      rw [arcEndpoints_mapEndpoints]
      have hr := hrest.map Nat.pred
      simpa [List.map_map,Function.comp_def] using hr
    · intro e he'
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he'
      have hfN : f ∈ N := List.mem_of_mem_erase hf
      have ho := hord f hfN
      have hh := hedge f hf
      change Nat.pred f.1 < Nat.pred f.2
      exact Nat.pred_lt_pred (Nat.ne_of_gt hh.1) ho
    · dsimp [M]
      apply List.pairwise_map.mpr
      have hsR := hsort.sublist (List.erase_sublist (a := (0,2*u+1)))
      apply hsR.imp_of_mem
      intro a b ha hb hab
      have h1 := (hedge a ha).2
      have h2 := (hedge b hb).2
      change Nat.pred b.2 < Nat.pred a.2
      exact Nat.pred_lt_pred (Nat.ne_of_gt h2) hab
  refine ⟨M,hM,?_⟩
  have hperm : N.Perm (outerMatching u M) := by
    simpa [outerMatching,hback] using hp
  have hsM := ((mem_matchingFinset (u := u+1) (arcs := outerMatching u M)).mp (outerMatching_valid u M hM)).2.2
  have heq : N = outerMatching u M := by
    apply List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => b.2 < a.2) ?_ hsort hsM hperm
    intro a b ha hb hab hba
    omega
  exact heq.symm
theorem outerMatching_injective (u : ℕ) : Function.Injective (outerMatching u) := by
  intro M N h
  have ht := congrArg List.tail h
  simp only [outerMatching,List.tail_cons] at ht
  have hp := congrArg (List.map (mapEndpoints Nat.pred)) ht
  simp [List.map_map,Function.comp_def,mapEndpoints] at hp
  exact hp

theorem outerMatching_partner (u : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) :
    zeroPartner u (outerMatching u M) = 2*u+1 := by
  have hN := outerMatching_valid u M hM
  have hp := zeroPartner_spec u (outerMatching u M) hN
  have he : (0,2*u+1) ∈ outerMatching u M := by simp [outerMatching]
  by_contra hn
  have hneq : (0,zeroPartner u (outerMatching u M)) ≠ (0,2*u+1) := by simp [hn]
  have hdis := matching_edges_disjoint (u+1) (outerMatching u M) hN _ _ hp.1 he hneq
  exact (List.disjoint_left.mp hdis (show 0 ∈ [0,zeroPartner u (outerMatching u M)] by simp)) (by simp)

theorem edgeCross_shift (e f : ℕ × ℕ) :
    edgeCross (mapEndpoints Nat.succ e) (mapEndpoints Nat.succ f) = edgeCross e f := by
  simp [edgeCross,crosses,mapEndpoints]

theorem crossingCount_shift (M : List (ℕ × ℕ)) :
    crossingCount (M.map (mapEndpoints Nat.succ)) = crossingCount M := by
  induction M with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,crossingCount,ih]
    congr 1
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro f hf
    exact edgeCross_shift e f

theorem crossingCount_outerMatching (u : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) :
    crossingCount (outerMatching u M) = crossingCount M := by
  unfold outerMatching
  simp only [crossingCount]
  have hz : ((M.map (mapEndpoints Nat.succ)).map (edgeCross (0,2*u+1))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    have hv := valid_matching_edges u M hM f hf
    unfold edgeCross mapEndpoints
    split_ifs <;> (try unfold crosses at *) <;> omega
  rw [hz,Nat.zero_add,crossingCount_shift]

theorem outerMatching_residualTerm (u : ℕ) (w : ℕ → ℕ → ℝ) (M : List (ℕ × ℕ))
    (hM : M ∈ matchingFinset u) :
    residualTerm u w (outerMatching u M) =
      (-1:ℝ)^(pairCount crossContribution M) * edgeProduct (fun a b => w (a+1) (b+1)) M := by
  have hN := outerMatching_valid u M hM
  obtain ⟨_,hoN,hsN⟩ := (mem_matchingFinset (u := u+1) (arcs := outerMatching u M)).mp hN
  obtain ⟨_,hoM,hsM⟩ := (mem_matchingFinset (u := u) (arcs := M)).mp hM
  unfold residualTerm
  rw [outerMatching_partner u M hM, ← crossingCount_eq_pairCount _ hoN hsN,
    crossingCount_outerMatching u M hM, crossingCount_eq_pairCount _ hoM hsM]
  simp [outerMatching,edgeProduct,List.map_map,mapEndpoints,Function.comp_def,Nat.succ_eq_add_one]
theorem final_prefix_difference (u : ℕ) (w : ℕ → ℕ → ℝ) :
    borderPrefix u (2*u+1) w - borderPrefix u (2*u) w =
      matchingPfaffian u (fun a b => w (a+1) (b+1)) := by
  classical
  rw [prefix_difference]
  unfold matchingPfaffian
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun M _ => outerMatching u M)
  · intro M hM
    apply Finset.mem_filter.mpr
    exact ⟨outerMatching_valid u M hM,outerMatching_partner u M hM⟩
  · intro M hM N hN heq
    exact outerMatching_injective u heq
  · intro N hN
    obtain ⟨hN,hpartner⟩ := Finset.mem_filter.mp hN
    have he : (0,2*u+1) ∈ N := by simpa [hpartner] using (zeroPartner_spec u N hN).1
    obtain ⟨M,hM,hEq⟩ := outerMatching_surjective u N hN he
    exact ⟨M,hM,hEq⟩
  · intro M hM
    exact (outerMatching_residualTerm u w M hM).symm

theorem interval_endpoint_bound (u : ℕ) (hu : 0< u) (g : ℕ × ℕ → ℝ)
    (hg : ∀ J, 0≤ g J) (hg0 : ∀ J, J.1=0 → g J=0) :
    let w := intervalWeight (intervalUniverse (2*(u+1))) g
    w 0 (2*u+1) * matchingPfaffian u (fun a b => w (a+1) (b+1)) ≤ matchingPfaffian (u+1) w := by
  have h := interval_endpoint_prefix_bound u hu g hg hg0
  dsimp only at h ⊢
  rw [final_prefix_difference] at h
  exact h
theorem interval_endpoint_general (u : ℕ) (hu : 0< u) (t : ℕ × ℕ → ℝ)
    (ht : ∀ J ∈ intervalUniverse (2*(u+1)), 0≤ t J) :
    let w := intervalWeight (intervalUniverse (2*(u+1))) t
    w 0 (2*u+1) * matchingPfaffian u (fun a b => w (a+1) (b+1)) ≤ matchingPfaffian (u+1) w := by
  have h := interval_endpoint_prefix_general u hu t ht
  dsimp only at h ⊢
  rw [final_prefix_difference] at h
  exact h
theorem matchingFinset_one : matchingFinset 1 = {[(0,1)]} := by
  classical
  ext N
  constructor
  · intro hN
    obtain ⟨j,he,hj⟩ := matching_has_zero_edge 0 N hN
    have hv := valid_matching_edges 1 N hN (0,j) he
    have hj1 : j=1 := by omega
    subst j
    obtain ⟨M,hM,hEq⟩ := outerMatching_surjective 0 N hN he
    have hM0 : M=[] := by simpa [matchingFinset_zero] using hM
    simpa [hM0,outerMatching] using hEq.symm
  · intro hN
    have hEq : N = [(0,1)] := by simpa using hN
    subst N
    simpa [outerMatching] using outerMatching_valid 0 [] (by simp [matchingFinset_zero])

theorem matchingPfaffian_one (w : ℕ → ℕ → ℝ) : matchingPfaffian 1 w = w 0 1 := by
  simp [matchingPfaffian,matchingFinset_one,edgeProduct,pairCount,pointArcCount]

theorem matchingPfaffian_zero (w : ℕ → ℕ → ℝ) : matchingPfaffian 0 w = 1 := by
  simp [matchingPfaffian,matchingFinset_zero,edgeProduct,pairCount]

theorem interval_endpoint_all (u : ℕ) (t : ℕ × ℕ → ℝ)
    (ht : ∀ J ∈ intervalUniverse (2*(u+1)), 0≤ t J) :
    let w := intervalWeight (intervalUniverse (2*(u+1))) t
    w 0 (2*u+1) * matchingPfaffian u (fun a b => w (a+1) (b+1)) ≤ matchingPfaffian (u+1) w := by
  by_cases hu : 0< u
  · exact interval_endpoint_general u hu t ht
  · have hu0 : u=0 := by omega
    subst u
    simp [matchingPfaffian_zero,matchingPfaffian_one]
end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianCircular.lean =====
section
/-!
# Johnson's conjecture

Circular interval products, as in Sections 2--3 of
`results/johnson-pfaffian/PROOF.md`. These lemmas extend the existing
source-kernel and additive-interval formalizations without assuming the
remaining matching inequality.
-/

namespace JohnsonPfaffian

open GilmoreCrossingNesting

/-- An interval predicate on the first `n` vertices; empty intervals are allowed. -/
def LinearSupport (n : ℕ) (S : ℕ → Bool) : Prop :=
  ∀ a b c, a ≤ b → b ≤ c → c < n → S a = true → S c = true → S b = true

/-- A circular interval is an interval or the complement of an interval. -/
def CircularSupport (n : ℕ) (S : ℕ → Bool) : Prop :=
  LinearSupport n S ∨ LinearSupport n (fun i => !(S i))

theorem linearSupport_pullback {n m : ℕ} {S : ℕ → Bool}
    (hS : LinearSupport n S) (f : ℕ → ℕ) (hf : StrictMono f)
    (hbound : ∀ i < m, f i < n) : LinearSupport m (fun i => S (f i)) := by
  intro a b c hab hbc hc ha hd
  exact hS (f a) (f b) (f c) (hf.monotone hab) (hf.monotone hbc) (hbound c hc) ha hd

theorem circularSupport_pullback {n m : ℕ} {S : ℕ → Bool}
    (hS : CircularSupport n S) (f : ℕ → ℕ) (hf : StrictMono f)
    (hbound : ∀ i < m, f i < n) : CircularSupport m (fun i => S (f i)) := by
  rcases hS with hS | hS
  · exact Or.inl (linearSupport_pullback hS f hf hbound)
  · exact Or.inr (linearSupport_pullback hS f hf hbound)

theorem linearSupport_rotate_of_end_false {n : ℕ} {S : ℕ → Bool}
    (hS : LinearSupport n S) (hend : S (n-1) = false) :
    LinearSupport n (fun i => S (unrotateVertex n i)) := by
  intro a b c hab hbc hc ha hd
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    simp [unrotateVertex, hend] at ha
  have hb0 : b ≠ 0 := by omega
  have hc0 : c ≠ 0 := by omega
  simp only [unrotateVertex, if_neg ha0, if_neg hb0, if_neg hc0] at ha hd ⊢
  exact hS (a-1) (b-1) (c-1) (by omega) (by omega) (by omega) ha hd

theorem linearSupport_rotate_complement_of_end_true {n : ℕ} {S : ℕ → Bool}
    (hS : LinearSupport n S) (hend : S (n-1) = true) :
    LinearSupport n (fun i => !(S (unrotateVertex n i))) := by
  intro a b c hab hbc hc ha hd
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    simp [unrotateVertex, hend] at ha
  have hb0 : b ≠ 0 := by omega
  have hc0 : c ≠ 0 := by omega
  simp only [unrotateVertex, if_neg ha0, if_neg hb0, if_neg hc0] at ha hd ⊢
  cases hs : S (b-1) with
  | false => rfl
  | true =>
    have hsc := hS (b-1) (c-1) (n-1) (by omega) (by omega) (by omega) hs hend
    simp [hsc] at hd

theorem linearSupport_circular_rotate {n : ℕ} {S : ℕ → Bool}
    (hS : LinearSupport n S) : CircularSupport n (fun i => S (unrotateVertex n i)) := by
  cases hs : S (n-1) with
  | false => exact Or.inl (linearSupport_rotate_of_end_false hS hs)
  | true => exact Or.inr (linearSupport_rotate_complement_of_end_true hS hs)

theorem circularSupport_rotate {n : ℕ} {S : ℕ → Bool}
    (hS : CircularSupport n S) : CircularSupport n (fun i => S (unrotateVertex n i)) := by
  rcases hS with hS | hS
  · exact linearSupport_circular_rotate hS
  · rcases linearSupport_circular_rotate hS with h | h
    · exact Or.inr h
    · left
      simpa only [Bool.not_not] using h

structure CircularData where
  count : ℕ
  support : Fin count → ℕ → Bool
  parameter : Fin count → ℝ
  diagonal : ℕ → ℝ

def CircularData.Valid (D : CircularData) (n : ℕ) : Prop :=
  (∀ q, CircularSupport n (D.support q)) ∧
  (∀ q, 1 ≤ D.parameter q) ∧ (∀ i < n, 0 < D.diagonal i)

noncomputable def CircularData.weight (D : CircularData) (i j : ℕ) : ℝ :=
  D.diagonal i * D.diagonal j *
    ∏ q, intervalFactor (D.parameter q) (D.support q i) (D.support q j)

theorem intervalFactor_symm (t : ℝ) (a b : Bool) :
    intervalFactor t a b = intervalFactor t b a := by
  cases a <;> cases b <;> rfl

theorem CircularData.weight_symm (D : CircularData) (i j : ℕ) :
    D.weight i j = D.weight j i := by
  unfold CircularData.weight
  rw [mul_comm (D.diagonal i) (D.diagonal j)]
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  exact intervalFactor_symm _ _ _

theorem CircularData.weight_minmax (D : CircularData) (i j : ℕ) :
    D.weight (min i j) (max i j) = D.weight i j := by
  by_cases h : i ≤ j
  · simp [min_eq_left h, max_eq_right h]
  · have h' : j ≤ i := le_of_not_ge h
    simpa [min_eq_right h', max_eq_left h'] using D.weight_symm j i

theorem intervalFactor_positive (t : ℝ) (a b : Bool) (ht : 0 < t) :
    0 < intervalFactor t a b := by
  cases a <;> cases b <;> simp [intervalFactor, ht]

theorem CircularData.weight_positive {D : CircularData} {n : ℕ}
    (hD : D.Valid n) (i j : ℕ) (hi : i < n) (hj : j < n) : 0 < D.weight i j := by
  unfold CircularData.weight
  apply mul_pos (mul_pos (hD.2.2 i hi) (hD.2.2 j hj))
  exact Finset.prod_pos (fun q _ => intervalFactor_positive _ _ _ (lt_of_lt_of_le zero_lt_one (hD.2.1 q)))

def CircularData.pullback (D : CircularData) (f : ℕ → ℕ) : CircularData where
  count := D.count
  support q i := D.support q (f i)
  parameter := D.parameter
  diagonal i := D.diagonal (f i)

theorem CircularData.pullback_weight (D : CircularData) (f : ℕ → ℕ) (i j : ℕ) :
    (D.pullback f).weight i j = D.weight (f i) (f j) := rfl

theorem CircularData.pullback_valid {D : CircularData} {n m : ℕ}
    (hD : D.Valid n) (f : ℕ → ℕ) (hf : StrictMono f)
    (hbound : ∀ i < m, f i < n) : (D.pullback f).Valid m := by
  refine ⟨?_, hD.2.1, ?_⟩
  · intro q
    exact circularSupport_pullback (hD.1 q) f hf hbound
  · intro i hi
    exact hD.2.2 (f i) (hbound i hi)

theorem unrotateVertex_lt {n i : ℕ} (hi : i < n) : unrotateVertex n i < n := by
  unfold unrotateVertex
  split_ifs <;> omega

theorem CircularData.rotate_valid {D : CircularData} {n : ℕ}
    (hD : D.Valid n) : (D.pullback (unrotateVertex n)).Valid n := by
  refine ⟨?_, hD.2.1, ?_⟩
  · intro q
    exact circularSupport_rotate (hD.1 q)
  · intro i hi
    exact hD.2.2 _ (unrotateVertex_lt hi)

theorem CircularData.rotate_weight (D : CircularData) (n i j : ℕ) :
    (D.pullback (unrotateVertex n)).weight i j = rotateWeight n D.weight i j := by
  exact (D.weight_minmax _ _).symm

theorem matchingPfaffian_congr_on (u : ℕ) (w v : ℕ → ℕ → ℝ)
    (h : ∀ i j, i < j → j < 2*u → w i j = v i j) :
    matchingPfaffian u w = matchingPfaffian u v := by
  unfold matchingPfaffian
  apply Finset.sum_congr rfl
  intro M hM
  congr 1
  unfold edgeProduct
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨ho, hb⟩ := valid_matching_edges u M hM e he
  exact h e.1 e.2 ho hb

end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianCircularAdditive.lean =====
section
/-!
# Johnson's conjecture

The finite complement gauge and conversion of ordinary interval products to
nonnegative additive interval weights. This is the literal algebraic argument
in Sections 2.2--2.3 of the existing proof.
-/

namespace JohnsonPfaffian

noncomputable def CircularData.linearSupport (D : CircularData) (n : ℕ)
    (q : Fin D.count) (i : ℕ) : Bool := by
  classical
  exact if LinearSupport n (D.support q) then D.support q i else !(D.support q i)

noncomputable def CircularData.gauge (D : CircularData) (n : ℕ)
    (q : Fin D.count) (i : ℕ) : ℝ := by
  classical
  exact if LinearSupport n (D.support q) then 1
    else complementGauge (D.parameter q) (D.support q i)

noncomputable def CircularData.linearize (D : CircularData) (n : ℕ) : CircularData where
  count := D.count
  support := D.linearSupport n
  parameter := D.parameter
  diagonal i := D.diagonal i * ∏ q, D.gauge n q i

theorem CircularData.linearize_linear {D : CircularData} {n : ℕ}
    (hD : D.Valid n) (q : Fin D.count) : LinearSupport n ((D.linearize n).support q) := by
  classical
  change LinearSupport n (fun i => if LinearSupport n (D.support q)
    then D.support q i else !(D.support q i))
  by_cases h : LinearSupport n (D.support q)
  · simpa only [if_pos h] using h
  · simpa only [if_neg h] using (hD.1 q).resolve_left h

theorem CircularData.gauge_positive {D : CircularData} {n : ℕ}
    (hD : D.Valid n) (q : Fin D.count) (i : ℕ) : 0 < D.gauge n q i := by
  classical
  unfold gauge
  split_ifs
  · exact zero_lt_one
  · exact complementGauge_positive _ _ (lt_of_lt_of_le zero_lt_one (hD.2.1 q))

theorem CircularData.linearize_valid {D : CircularData} {n : ℕ}
    (hD : D.Valid n) : (D.linearize n).Valid n := by
  refine ⟨fun q => Or.inl (D.linearize_linear hD q), hD.2.1, ?_⟩
  intro i hi
  change 0 < D.diagonal i * ∏ q, D.gauge n q i
  exact mul_pos (hD.2.2 i hi) (Finset.prod_pos (fun q _ => D.gauge_positive hD q i))

theorem CircularData.gauge_factor {D : CircularData} {n : ℕ}
    (hD : D.Valid n) (q : Fin D.count) (i j : ℕ) :
    intervalFactor (D.parameter q) (D.support q i) (D.support q j) =
      D.gauge n q i * D.gauge n q j *
        intervalFactor (D.parameter q) (D.linearSupport n q i) (D.linearSupport n q j) := by
  classical
  by_cases h : LinearSupport n (D.support q)
  · simp [gauge, linearSupport, h]
  · simpa [gauge, linearSupport, h] using
      complement_gauge (D.parameter q) (D.support q i) (D.support q j)
        (lt_of_lt_of_le zero_lt_one (hD.2.1 q))

theorem CircularData.linearize_weight {D : CircularData} {n : ℕ}
    (hD : D.Valid n) (i j : ℕ) : D.weight i j = (D.linearize n).weight i j := by
  classical
  have hp : (∏ q, intervalFactor (D.parameter q) (D.support q i) (D.support q j)) =
      (∏ q, D.gauge n q i) * (∏ q, D.gauge n q j) *
        ∏ q, intervalFactor (D.parameter q) (D.linearSupport n q i) (D.linearSupport n q j) := by
    calc
      _ = ∏ q, D.gauge n q i * D.gauge n q j *
            intervalFactor (D.parameter q) (D.linearSupport n q i) (D.linearSupport n q j) := by
        apply Finset.prod_congr rfl
        intro q _
        exact D.gauge_factor hD q i j
      _ = _ := by simp only [Finset.prod_mul_distrib]
  unfold CircularData.weight linearize
  dsimp only
  rw [hp]
  ring

/-- The finite realization of a Boolean interval predicate. -/
def supportFinset (n : ℕ) (S : ℕ → Bool) : Finset ℕ :=
  (Finset.range n).filter (fun i => S i)

theorem mem_supportFinset (n : ℕ) (S : ℕ → Bool) (i : ℕ) :
    i ∈ supportFinset n S ↔ i < n ∧ S i = true := by
  simp [supportFinset]

noncomputable def supportBounds (n : ℕ) (S : ℕ → Bool) : ℕ × ℕ :=
  if h : (supportFinset n S).Nonempty then
    ((supportFinset n S).min' h, (supportFinset n S).max' h)
  else (0, 0)

theorem supportBounds_valid (n : ℕ) (hn : 0 < n) (S : ℕ → Bool) :
    supportBounds n S ∈ intervalUniverse n := by
  classical
  apply (mem_intervalUniverse n _).mpr
  by_cases h : (supportFinset n S).Nonempty
  · simp only [supportBounds, dif_pos h]
    exact ⟨Finset.min'_le _ _ (Finset.max'_mem _ h),
      ((mem_supportFinset _ _ _).mp (Finset.max'_mem _ h)).1⟩
  · simp [supportBounds, h, hn]

theorem supportBounds_pair {n : ℕ} {S : ℕ → Bool}
    (hS : LinearSupport n S) (i j : ℕ) (hij : i < j) (hj : j < n) :
    (S i = true ∧ S j = true) ↔
      ((supportBounds n S).1 ≤ i ∧ i ≤ (supportBounds n S).2 ∧
       (supportBounds n S).1 ≤ j ∧ j ≤ (supportBounds n S).2) := by
  classical
  by_cases h : (supportFinset n S).Nonempty
  · simp only [supportBounds, dif_pos h]
    have hmin := (mem_supportFinset n S _).mp (Finset.min'_mem _ h)
    have hmax := (mem_supportFinset n S _).mp (Finset.max'_mem _ h)
    constructor
    · rintro ⟨hiS, hjS⟩
      have hi' : i ∈ supportFinset n S := (mem_supportFinset _ _ _).mpr ⟨by omega, hiS⟩
      have hj' : j ∈ supportFinset n S := (mem_supportFinset _ _ _).mpr ⟨hj, hjS⟩
      exact ⟨Finset.min'_le _ _ hi', Finset.le_max' _ _ hi',
        Finset.min'_le _ _ hj', Finset.le_max' _ _ hj'⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨hS _ i _ h1 h2 hmax.1 hmin.2 hmax.2,
        hS _ j _ h3 h4 hmax.1 hmin.2 hmax.2⟩
  · have he : supportFinset n S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hiS : S i = false := by
      cases hi : S i with
      | false => rfl
      | true =>
        have hm : i ∈ supportFinset n S := (mem_supportFinset _ _ _).mpr ⟨by omega, hi⟩
        simp [he] at hm
    simp [supportBounds, h, hiS]
    omega

noncomputable def intersectionSupport {ι : Type*} (K : Finset ι) (S : ι → ℕ → Bool)
    (i : ℕ) : Bool := by
  classical
  exact decide (∀ q ∈ K, S q i = true)

theorem intersectionSupport_linear {ι : Type*} (n : ℕ) (K : Finset ι)
    (S : ι → ℕ → Bool) (hS : ∀ q ∈ K, LinearSupport n (S q)) :
    LinearSupport n (intersectionSupport K S) := by
  classical
  intro a b c hab hbc hc ha hd
  simp only [intersectionSupport, decide_eq_true_eq] at ha hd ⊢
  intro q hq
  exact hS q hq a b c hab hbc hc (ha q hq) (hd q hq)

noncomputable def productIntervalCoefficients {ι : Type*} [Fintype ι]
    (n : ℕ) (S : ι → ℕ → Bool) (t : ι → ℝ) (J : ℕ × ℕ) : ℝ := by
  classical
  exact ∑ K ∈ (Finset.univ : Finset ι).powerset.filter
    (fun K => supportBounds n (intersectionSupport K S) = J), ∏ q ∈ K, (t q - 1)

theorem productIntervalCoefficients_nonnegative {ι : Type*} [Fintype ι]
    (n : ℕ) (S : ι → ℕ → Bool) (t : ι → ℝ) (ht : ∀ q, 1 ≤ t q)
    (J : ℕ × ℕ) : 0 ≤ productIntervalCoefficients n S t J := by
  classical
  unfold productIntervalCoefficients
  apply Finset.sum_nonneg
  intro K _
  exact intersection_coefficient_nonnegative K t (fun q _ => ht q)

theorem product_intervalWeight {ι : Type*} [Fintype ι]
    (n : ℕ) (S : ι → ℕ → Bool) (t : ι → ℝ)
    (hS : ∀ q, LinearSupport n (S q)) (i j : ℕ) (hij : i < j) (hj : j < n) :
    (∏ q, intervalFactor (t q) (S q i) (S q j)) =
      intervalWeight (intervalUniverse n) (productIntervalCoefficients n S t) i j := by
  classical
  have hi : i < n := lt_trans hij hj
  let B : Finset ι → ℕ × ℕ := fun K => supportBounds n (intersectionSupport K S)
  let c : Finset ι → ℝ := fun K => ∏ q ∈ K, (t q - 1)
  have hcover (K : Finset ι) :
      (∀ q ∈ K, i ∈ supportFinset n (S q) ∧ j ∈ supportFinset n (S q)) ↔
        ((B K).1 ≤ i ∧ i ≤ (B K).2 ∧ (B K).1 ≤ j ∧ j ≤ (B K).2) := by
    rw [← supportBounds_pair (intersectionSupport_linear n K S (fun q _ => hS q)) i j hij hj]
    simp [intersectionSupport, mem_supportFinset, hi, hj, forall_and]
  have hprod := product_intersection_expansion (Finset.univ : Finset ι)
    (fun q => supportFinset n (S q)) t i j
  have he : (∏ q, intervalFactor (t q) (S q i) (S q j)) =
      ∑ K ∈ (Finset.univ : Finset ι).powerset,
        if (B K).1 ≤ i ∧ i ≤ (B K).2 ∧ (B K).1 ≤ j ∧ j ≤ (B K).2 then c K else 0 := by
    calc
      _ = ∏ q, if i ∈ supportFinset n (S q) ∧ j ∈ supportFinset n (S q)
            then t q else 1 := by
        apply Finset.prod_congr rfl
        intro q _
        simp [intervalFactor, mem_supportFinset, hi, hj, Bool.and_eq_true]
      _ = _ := by
        rw [hprod]
        apply Finset.sum_congr rfl
        intro K _
        simp only [hcover K]
        split_ifs <;> simp [c]
  rw [he]
  unfold intervalWeight productIntervalCoefficients
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset ι).powerset) (t := intervalUniverse n) (g := B)
    (fun K _ => supportBounds_valid n (by omega) (intersectionSupport K S))
    (fun K => if (B K).1 ≤ i ∧ i ≤ (B K).2 ∧ (B K).1 ≤ j ∧ j ≤ (B K).2
      then c K else 0)
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro J _
  by_cases hJ : J.1 ≤ i ∧ i ≤ J.2 ∧ J.1 ≤ j ∧ j ≤ J.2
  · rw [if_pos hJ]
    apply Finset.sum_congr rfl
    intro K hK
    have hB := (Finset.mem_filter.mp hK).2
    simp only [hB, if_pos hJ]
    rfl
  · rw [if_neg hJ]
    apply Finset.sum_eq_zero
    intro K hK
    have hB := (Finset.mem_filter.mp hK).2
    simp only [hB, if_neg hJ]

theorem CircularData.additive_representation {D : CircularData} {n : ℕ}
    (hD : D.Valid n) :
    ∃ (d : ℕ → ℝ) (t : ℕ × ℕ → ℝ),
      (∀ i < n, 0 < d i) ∧ (∀ J, 0 ≤ t J) ∧
      ∀ i j, i < j → j < n →
        D.weight i j = d i * d j * intervalWeight (intervalUniverse n) t i j := by
  let E := D.linearize n
  refine ⟨E.diagonal, productIntervalCoefficients n E.support E.parameter,
    (D.linearize_valid hD).2.2, ?_, ?_⟩
  · intro J
    exact productIntervalCoefficients_nonnegative n E.support E.parameter hD.2.1 J
  · intro i j hij hj
    rw [D.linearize_weight hD]
    unfold CircularData.weight
    rw [product_intervalWeight n E.support E.parameter (D.linearize_linear hD) i j hij hj]

theorem CircularData.endpoint_bound {D : CircularData} (u : ℕ)
    (hD : D.Valid (2*(u+1))) :
    D.weight 0 (2*u+1) * matchingPfaffian u (fun a b => D.weight (a+1) (b+1)) ≤
      matchingPfaffian (u+1) D.weight := by
  classical
  obtain ⟨d, t, hd, ht, hw⟩ := D.additive_representation hD
  let w := intervalWeight (intervalUniverse (2*(u+1))) t
  have hfull : matchingPfaffian (u+1) D.weight =
      ((List.range (2*(u+1))).map d).prod * matchingPfaffian (u+1) w := by
    rw [matchingPfaffian_congr_on (u+1) D.weight (fun i j => d i*d j*w i j) hw]
    exact matchingPfaffian_diagonal_scale (u+1) d w
  have hinner : matchingPfaffian u (fun a b => D.weight (a+1) (b+1)) =
      ((List.range (2*u)).map (fun a => d (a+1))).prod *
        matchingPfaffian u (fun a b => w (a+1) (b+1)) := by
    rw [matchingPfaffian_congr_on u (fun a b => D.weight (a+1) (b+1))
      (fun a b => d (a+1) * d (b+1) * w (a+1) (b+1))
      (fun a b hab hb => hw (a+1) (b+1) (by omega) (by omega))]
    exact matchingPfaffian_diagonal_scale u (fun a => d (a+1)) (fun a b => w (a+1) (b+1))
  have hdiag : ((List.range (2*(u+1))).map d).prod =
      d 0 * d (2*u+1) * ((List.range (2*u)).map (fun a => d (a+1))).prod := by
    have hp := ((outer_range_perm u).map d).prod_eq
    simpa [List.map_map, Function.comp_def, Nat.succ_eq_add_one, mul_assoc] using hp.symm
  have hpos : 0 ≤ ((List.range (2*(u+1))).map d).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (hd i (List.mem_range.mp hi)).le
  have he := mul_le_mul_of_nonneg_left
    (interval_endpoint_all u t (fun J _ => ht J)) hpos
  rw [hfull, hinner, hw 0 (2*u+1) (by omega) (by omega)]
  convert he using 1 <;> first | (with_reducible_and_instances rfl) | (rw [hdiag]; ring)

end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianNoncrossing.lean =====
section
/-!
# Johnson's conjecture

The arbitrary-order noncrossing matching induction in §4 of the recorded
proof. Every step uses the circular endpoint inequality already proved from
nonnegative additive interval coefficients.
-/

namespace JohnsonPfaffian

open GilmoreCrossingNesting

def Noncrossing (M : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ¬ crosses e.1 e.2 f.1 f.2

theorem noncrossing_rotate (u : ℕ) (M : {M // M ∈ matchingFinset u})
    (hM : Noncrossing M.val) : Noncrossing (rotateMatching u M).val := by
  intro e he f hf hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((rotateMatching_spec u M).mem_iff.mp he)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ((rotateMatching_spec u M).mem_iff.mp hf)
  have hva := valid_matching_edges u M.val M.property a ha
  have hvb := valid_matching_edges u M.val M.property b hb
  exact hM a ha b hb ((crossing_rotate (2*u) a.1 a.2 b.1 b.2
    hva.1 hvb.1 hva.2 hvb.2).mpr hc)

theorem noncrossing_outer_inner (u : ℕ) (M : List (ℕ × ℕ))
    (hM : Noncrossing (outerMatching u M)) : Noncrossing M := by
  intro e he f hf
  have h := hM (mapEndpoints Nat.succ e)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    (mapEndpoints Nat.succ f)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
  simpa [crosses, mapEndpoints] using h

theorem noncrossing_has_adjacent (u : ℕ) (M : List (ℕ × ℕ))
    (hM : M ∈ matchingFinset (u+1)) (hnc : Noncrossing M) :
    ∃ i, (i, i+1) ∈ M := by
  classical
  obtain ⟨e₀, he₀, _⟩ := matching_edge_at_vertex (u+1) 0 M hM (by omega)
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image M.toFinset
    (fun e : ℕ × ℕ => e.2-e.1) ⟨e₀, by simpa using he₀⟩
  have heM : e ∈ M := by simpa using he
  have hv := valid_matching_edges (u+1) M hM e heM
  by_cases hadj : e.2 = e.1+1
  · exact ⟨e.1, by simpa [← hadj] using heM⟩
  have hgap : e.1+1 < e.2 := by omega
  obtain ⟨f, hf, hfi⟩ := matching_edge_at_vertex (u+1) (e.1+1) M hM (by omega)
  have hfv := valid_matching_edges (u+1) M hM f hf
  have hef : e ≠ f := by
    intro h
    subst f
    omega
  have hd := matching_edges_disjoint (u+1) M hM e f heM hf hef
  have hd₁ := List.disjoint_left.mp hd (by simp : e.1 ∈ [e.1,e.2])
  have hd₂ := List.disjoint_left.mp hd (by simp : e.2 ∈ [e.1,e.2])
  simp only [List.mem_cons, not_or] at hd₁ hd₂
  have hcross := hnc e heM f hf
  unfold crosses at hcross
  have hm := hmin f (by simpa using hf)
  omega

theorem edgeProduct_outer (u : ℕ) (w : ℕ → ℕ → ℝ) (M : List (ℕ × ℕ)) :
    edgeProduct w (outerMatching u M) =
      w 0 (2*u+1) * edgeProduct (fun a b => w (a+1) (b+1)) M := by
  simp [edgeProduct, outerMatching, List.map_map, Function.comp_def,
    mapEndpoints, Nat.succ_eq_add_one]

theorem CircularData.rotate_comparison (u : ℕ) (D : CircularData)
    (M : {M // M ∈ matchingFinset u}) :
    (edgeProduct (D.pullback (unrotateVertex (2*u))).weight (rotateMatching u M).val ≤
      matchingPfaffian u (D.pullback (unrotateVertex (2*u))).weight) ↔
    edgeProduct D.weight M.val ≤ matchingPfaffian u D.weight := by
  have hw : (D.pullback (unrotateVertex (2*u))).weight = rotateWeight (2*u) D.weight := by
    funext i j
    exact D.rotate_weight (2*u) i j
  rw [hw, rotateMatching_edgeProduct, matchingPfaffian_cyclic_rotation]

theorem CircularData.outer_noncrossing_bound (u : ℕ)
    (ih : ∀ (E : CircularData), E.Valid (2*u) → ∀ N ∈ matchingFinset u,
      Noncrossing N → edgeProduct E.weight N ≤ matchingPfaffian u E.weight)
    (D : CircularData) (hD : D.Valid (2*(u+1))) (M : List (ℕ × ℕ))
    (hM : M ∈ matchingFinset (u+1)) (hnc : Noncrossing M)
    (he : (0, 2*u+1) ∈ M) : edgeProduct D.weight M ≤ matchingPfaffian (u+1) D.weight := by
  obtain ⟨N, hN, rfl⟩ := outerMatching_surjective u M hM he
  have hE : (D.pullback Nat.succ).Valid (2*u) :=
    D.pullback_valid hD Nat.succ (fun _ _ h => Nat.succ_lt_succ h) (by intro i hi; omega)
  have hb := ih (D.pullback Nat.succ) hE N hN (noncrossing_outer_inner u N hnc)
  rw [edgeProduct_outer]
  calc
    _ ≤ D.weight 0 (2*u+1) *
        matchingPfaffian u (fun a b => D.weight (a+1) (b+1)) :=
      mul_le_mul_of_nonneg_left hb (D.weight_positive hD 0 (2*u+1) (by omega) (by omega)).le
    _ ≤ _ := D.endpoint_bound u hD

theorem CircularData.adjacent_noncrossing_bound (u : ℕ)
    (ih : ∀ (E : CircularData), E.Valid (2*u) → ∀ N ∈ matchingFinset u,
      Noncrossing N → edgeProduct E.weight N ≤ matchingPfaffian u E.weight)
    (k : ℕ) : ∀ (i : ℕ) (D : CircularData), k+i+2 = 2*(u+1) →
      D.Valid (2*(u+1)) → ∀ M ∈ matchingFinset (u+1), Noncrossing M →
      (i,i+1) ∈ M → edgeProduct D.weight M ≤ matchingPfaffian (u+1) D.weight := by
  induction k with
  | zero =>
    intro i D hi hD M hM hnc he
    let N := rotateMatching (u+1) ⟨M,hM⟩
    have hrot : rotateEdge (2*(u+1)) (i,i+1) = (0,2*u+1) := by
      have h₁ : i+1 ≠ 2*(u+1) := by omega
      have h₂ : i+1+1 = 2*(u+1) := by omega
      have h₃ : i+1 = 2*u+1 := by omega
      simp only [rotateEdge, rotateVertex, if_neg h₁, if_pos h₂]
      simp [h₃]
    have heN : (0,2*u+1) ∈ N.val := by
      apply (rotateMatching_spec (u+1) ⟨M,hM⟩).mem_iff.mpr
      exact List.mem_map.mpr ⟨(i,i+1), he, hrot⟩
    apply (D.rotate_comparison (u+1) ⟨M,hM⟩).mp
    exact CircularData.outer_noncrossing_bound u ih _ (D.rotate_valid hD) N.val
      N.property (noncrossing_rotate (u+1) ⟨M,hM⟩ hnc) heN
  | succ k hk =>
    intro i D hi hD M hM hnc he
    let N := rotateMatching (u+1) ⟨M,hM⟩
    have hrot : rotateEdge (2*(u+1)) (i,i+1) = (i+1,(i+1)+1) := by
      have h₁ : i+1 ≠ 2*(u+1) := by omega
      have h₂ : i+1+1 ≠ 2*(u+1) := by omega
      simp [rotateEdge, rotateVertex, h₁, h₂]
    have heN : (i+1,(i+1)+1) ∈ N.val := by
      apply (rotateMatching_spec (u+1) ⟨M,hM⟩).mem_iff.mpr
      exact List.mem_map.mpr ⟨(i,i+1), he, hrot⟩
    apply (D.rotate_comparison (u+1) ⟨M,hM⟩).mp
    exact hk (i+1) (D.pullback (unrotateVertex (2*(u+1)))) (by omega)
      (D.rotate_valid hD) N.val N.property (noncrossing_rotate (u+1) ⟨M,hM⟩ hnc) heN

theorem CircularData.noncrossing_bound (u : ℕ) (D : CircularData)
    (hD : D.Valid (2*u)) (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u)
    (hnc : Noncrossing M) : edgeProduct D.weight M ≤ matchingPfaffian u D.weight := by
  induction u generalizing D M with
  | zero =>
    have hM0 : M = [] := by simpa [matchingFinset_zero] using hM
    simp [hM0, edgeProduct, matchingPfaffian_zero]
  | succ u ih =>
    obtain ⟨i, hi⟩ := noncrossing_has_adjacent u M hM hnc
    have hv := valid_matching_edges (u+1) M hM (i,i+1) hi
    exact D.adjacent_noncrossing_bound u ih (2*(u+1)-i-2) i (by omega) hD M hM hnc hi

end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianAllMatching.lean =====
section
/-!
# Johnson's conjecture

The strictly decreasing total-span uncrossing argument from the paragraph
following Johnson's Conjecture 7.1, and §4 of the repository proof.
-/

namespace JohnsonPfaffian

open GilmoreCrossingNesting

def matchingSpan (M : List (ℕ × ℕ)) : ℕ := (M.map (fun e => e.2-e.1)).sum

theorem matchingSpan_perm {M N : List (ℕ × ℕ)} (h : M.Perm N) :
    matchingSpan M = matchingSpan N := (h.map _).sum_eq

theorem edgeProduct_perm (w : ℕ → ℕ → ℝ) {M N : List (ℕ × ℕ)} (h : M.Perm N) :
    edgeProduct w M = edgeProduct w N := (h.map _).prod_eq

theorem matching_canonicalize (u : ℕ) (L : List (ℕ × ℕ))
    (hpart : (arcEndpoints L).Perm (List.range (2*u)))
    (hord : ∀ e ∈ L, e.1 < e.2) : ∃ N ∈ matchingFinset u, N.Perm L := by
  obtain ⟨p, hp⟩ := decodeMatching_surjective L hpart hord
  refine ⟨decodeMatching p, ?_, hp⟩
  apply (mem_matchingFinset (u := u) (arcs := decodeMatching p)).mpr
  exact ⟨(completePath_matching p.1 p.2).2.1,
    (completePath_matching p.1 p.2).2.2, closedArcs_sorted p.1 p.2⟩

theorem uncross_matching_oriented (u : ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ i j, i < j → j < 2*u → 0 ≤ w i j)
    (huncross : ∀ a b c d, a < b → b < c → c < d → d < 2*u →
      w a c * w b d ≤ w a b * w c d)
    (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u)
    (e f : ℕ × ℕ) (he : e ∈ M) (hf : f ∈ M)
    (h₁ : e.1 < f.1) (h₂ : f.1 < e.2) (h₃ : e.2 < f.2) :
    ∃ N ∈ matchingFinset u, matchingSpan N < matchingSpan M ∧
      edgeProduct w M ≤ edgeProduct w N := by
  classical
  have hef : f ≠ e := by intro h; subst f; omega
  have hf' : f ∈ M.erase e := (List.mem_erase_of_ne hef).mpr hf
  let R := (M.erase e).erase f
  have hp : M.Perm (e::f::R) :=
    (List.perm_cons_erase he).trans ((List.perm_cons_erase hf').cons e)
  have hR (g : ℕ × ℕ) (hg : g ∈ R) : g ∈ M :=
    List.mem_of_mem_erase (List.mem_of_mem_erase hg)
  let L := (e.1,f.1)::(e.2,f.2)::R
  have hflat : (arcEndpoints L).Perm (arcEndpoints (e::f::R)) := by
    simp only [L, arcEndpoints, List.flatMap_cons, List.cons_append, List.nil_append]
    exact (List.Perm.swap _ _ _).cons _
  have hflatM : (arcEndpoints (e::f::R)).Perm (arcEndpoints M) := by
    unfold arcEndpoints
    apply hp.symm.flatMap
    intro g _
    rfl
  have hpart : (arcEndpoints L).Perm (List.range (2*u)) :=
    hflat.trans (hflatM.trans ((mem_matchingFinset (u := u) (arcs := M)).mp hM).1)
  have hord : ∀ g ∈ L, g.1 < g.2 := by
    intro g hg
    rcases (List.mem_cons.mp hg) with rfl | hg
    · exact h₁
    rcases (List.mem_cons.mp hg) with rfl | hg
    · exact h₃
    exact (valid_matching_edges u M hM g (hR g hg)).1
  obtain ⟨N, hN, hNL⟩ := matching_canonicalize u L hpart hord
  refine ⟨N, hN, ?_, ?_⟩
  · rw [matchingSpan_perm hNL, matchingSpan_perm hp]
    simp only [L, matchingSpan, List.map_cons, List.sum_cons]
    omega
  · have hRpos : 0 ≤ edgeProduct w R := by
      unfold edgeProduct
      apply List.prod_nonneg
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      have hv := valid_matching_edges u M hM g (hR g hg)
      exact hw g.1 g.2 hv.1 hv.2
    have hfv := valid_matching_edges u M hM f hf
    have hc := mul_le_mul_of_nonneg_right
      (huncross e.1 f.1 e.2 f.2 h₁ h₂ h₃ hfv.2) hRpos
    rw [edgeProduct_perm w hp, edgeProduct_perm w hNL]
    simpa only [L, edgeProduct, List.map_cons, List.prod_cons, mul_assoc] using hc

theorem exists_noncrossing_dominating (u : ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ i j, i < j → j < 2*u → 0 ≤ w i j)
    (huncross : ∀ a b c d, a < b → b < c → c < d → d < 2*u →
      w a c * w b d ≤ w a b * w c d)
    (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) :
    ∃ N ∈ matchingFinset u, Noncrossing N ∧ edgeProduct w M ≤ edgeProduct w N := by
  classical
  have aux : ∀ k, ∀ M, matchingSpan M = k → M ∈ matchingFinset u →
      ∃ N ∈ matchingFinset u, Noncrossing N ∧ edgeProduct w M ≤ edgeProduct w N := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro M hspan hM
      by_cases hnc : Noncrossing M
      · exact ⟨M, hM, hnc, le_rfl⟩
      · simp only [Noncrossing, not_forall, exists_prop, not_not] at hnc
        obtain ⟨e, he, f, hf, hc⟩ := hnc
        have hstep : ∃ N ∈ matchingFinset u, matchingSpan N < matchingSpan M ∧
            edgeProduct w M ≤ edgeProduct w N := by
          rcases hc with hc | hc
          · exact uncross_matching_oriented u w hw huncross M hM e f he hf hc.1 hc.2.1 hc.2.2
          · exact uncross_matching_oriented u w hw huncross M hM f e hf he hc.1 hc.2.1 hc.2.2
        obtain ⟨N, hN, hs, hp⟩ := hstep
        obtain ⟨P, hP, hncP, hNP⟩ := ih (matchingSpan N) (by omega) N rfl hN
        exact ⟨P, hP, hncP, hp.trans hNP⟩
  exact aux (matchingSpan M) M rfl hM

theorem CircularData.matching_bound_of_uncrossing (u : ℕ) (D : CircularData)
    (hD : D.Valid (2*u))
    (huncross : ∀ a b c d, a < b → b < c → c < d → d < 2*u →
      D.weight a c * D.weight b d ≤ D.weight a b * D.weight c d)
    (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) :
    edgeProduct D.weight M ≤ matchingPfaffian u D.weight := by
  obtain ⟨N, hN, hnc, hMN⟩ := exists_noncrossing_dominating u D.weight
    (fun i j hij hj => (D.weight_positive hD i j (lt_trans hij hj) hj).le) huncross M hM
  exact hMN.trans (D.noncrossing_bound u hD N hN hnc)

end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianKernel.lean =====
section
/-!
# Johnson's conjecture

Section 5 of the existing proof: the finite mixed-difference factorization of
each positive nonincreasing log-convex distance kernel.  The interval factors
are indexed by the actual finite set of vertex intervals.
-/

namespace JohnsonPfaffian

open GilmoreCrossingNesting Set

noncomputable def CircularData.ofFamily {ι : Type*} [Fintype ι]
    (S : ι → ℕ → Bool) (t : ι → ℝ) (d : ℕ → ℝ) : CircularData where
  count := Fintype.card ι
  support q := S ((Fintype.equivFin ι).symm q)
  parameter q := t ((Fintype.equivFin ι).symm q)
  diagonal := d

theorem CircularData.ofFamily_weight {ι : Type*} [Fintype ι]
    (S : ι → ℕ → Bool) (t : ι → ℝ) (d : ℕ → ℝ) (i j : ℕ) :
    (CircularData.ofFamily S t d).weight i j =
      d i * d j * ∏ q, intervalFactor (t q) (S q i) (S q j) := by
  unfold ofFamily weight
  dsimp only
  rw [(Fintype.equivFin ι).symm.prod_comp (fun q => intervalFactor (t q) (S q i) (S q j))]

theorem CircularData.ofFamily_valid {ι : Type*} [Fintype ι]
    (n : ℕ) (S : ι → ℕ → Bool) (t : ι → ℝ) (d : ℕ → ℝ)
    (hS : ∀ q, CircularSupport n (S q)) (ht : ∀ q, 1 ≤ t q)
    (hd : ∀ i < n, 0 < d i) : (CircularData.ofFamily S t d).Valid n :=
  ⟨fun q => hS ((Fintype.equivFin ι).symm q),
    fun q => ht ((Fintype.equivFin ι).symm q), hd⟩

def intervalSupport (J : ℕ × ℕ) (i : ℕ) : Bool := decide (J.1 ≤ i ∧ i ≤ J.2)

theorem intervalSupport_linear (n : ℕ) (J : ℕ × ℕ) : LinearSupport n (intervalSupport J) := by
  intro a b c hab hbc _ ha hc
  simp only [intervalSupport, decide_eq_true_eq] at ha hc ⊢
  omega

noncomputable def kernelIntervalParameter (f : ℝ → ℝ) (nodes : ℕ → ℝ)
    (n : ℕ) (J : ℕ × ℕ) : ℝ :=
  if J.1 < J.2 then Real.exp (intervalCoefficient (sourceLogMatrix f nodes n) J.1 J.2) else 1

theorem kernelIntervalParameter_ge_one (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n : ℕ)
    (hnodes : StrictMono nodes) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (J : ℕ × ℕ) (hJ : J ∈ intervalUniverse n) : 1 ≤ kernelIntervalParameter f nodes n J := by
  unfold kernelIntervalParameter
  split_ifs with h
  · exact Real.one_le_exp_iff.mpr (source_all_coefficients_nonnegative f nodes n J.1 J.2
      hnodes hf hanti hconv h ((mem_intervalUniverse n J).mp hJ).2)
  · exact le_rfl

theorem kernel_interval_factor (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n : ℕ)
    (J : ℕ × ℕ) (i j : ℕ) (hij : i < j) :
    intervalFactor (kernelIntervalParameter f nodes n J) (intervalSupport J i) (intervalSupport J j) =
      if J.1 ≤ i ∧ j ≤ J.2 then
        Real.exp (intervalCoefficient (sourceLogMatrix f nodes n) J.1 J.2) else 1 := by
  have he : ((J.1 ≤ i ∧ i ≤ J.2) ∧ (J.1 ≤ j ∧ j ≤ J.2)) ↔
      (J.1 ≤ i ∧ j ≤ J.2) := by omega
  simp only [intervalFactor, intervalSupport, Bool.and_eq_true, decide_eq_true_eq, he]
  by_cases h : J.1 ≤ i ∧ j ≤ J.2
  · have ho : J.1 < J.2 := by omega
    simp [h, kernelIntervalParameter, ho]
  · simp [h]

theorem kernel_full_interval_product (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n i j : ℕ)
    (hij : i < j) (_hj : j < n) :
    (∏ J ∈ intervalUniverse n,
      intervalFactor (kernelIntervalParameter f nodes n J) (intervalSupport J i) (intervalSupport J j)) =
      ∏ a ∈ Finset.range (i+1), ∏ k ∈ Finset.range (n-j),
        Real.exp (intervalCoefficient (sourceLogMatrix f nodes n) a (j+k)) := by
  classical
  let T := (Finset.range (i+1)).product (Finset.Ico j n)
  let F := fun J : ℕ × ℕ =>
    if J.1 ≤ i ∧ j ≤ J.2 then Real.exp (intervalCoefficient (sourceLogMatrix f nodes n) J.1 J.2)
    else 1
  have hT (J : ℕ × ℕ) : J ∈ T ↔ J.1 ≤ i ∧ j ≤ J.2 ∧ J.2 < n := by
    simp [T]
  have hsub : T ⊆ intervalUniverse n := by
    intro J hJ
    apply (mem_intervalUniverse n J).mpr
    have h := (hT J).mp hJ
    exact ⟨by omega, h.2.2⟩
  calc
    _ = ∏ J ∈ intervalUniverse n, F J := by
      apply Finset.prod_congr rfl
      intro J _
      exact kernel_interval_factor f nodes n J i j hij
    _ = ∏ J ∈ T, F J := by
      symm
      apply Finset.prod_subset hsub
      intro J hJ hn
      have hbound := ((mem_intervalUniverse n J).mp hJ).2
      have hnot : ¬(J.1 ≤ i ∧ j ≤ J.2) := by
        intro h
        exact hn ((hT J).mpr ⟨h.1, h.2, hbound⟩)
      simp [F, hnot]
    _ = ∏ J ∈ T, Real.exp (intervalCoefficient (sourceLogMatrix f nodes n) J.1 J.2) := by
      apply Finset.prod_congr rfl
      intro J hJ
      have h := (hT J).mp hJ
      simp [F, h.1, h.2.1]
    _ = _ := by
      dsimp only [T]
      rw [Finset.product_eq_sprod, Finset.prod_product (Finset.range (i+1)) (Finset.Ico j n)
        (fun J : ℕ × ℕ => Real.exp (intervalCoefficient (sourceLogMatrix f nodes n) J.1 J.2))]
      apply Finset.prod_congr rfl
      intro a _
      exact Finset.prod_Ico_eq_prod_range
        (fun b => Real.exp (intervalCoefficient (sourceLogMatrix f nodes n) a b)) j n

noncomputable def sourceKernelData (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n : ℕ) : CircularData :=
  CircularData.ofFamily (ι := {J // J ∈ intervalUniverse n})
    (fun J => intervalSupport J.val) (fun J => kernelIntervalParameter f nodes n J.val)
    (fun _ => Real.sqrt (f (nodes (n-1)-nodes 0)))

theorem sourceKernelData_valid (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n : ℕ)
    (hnodes : StrictMono nodes) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x))) (hn : 2 ≤ n) :
    (sourceKernelData f nodes n).Valid n := by
  apply CircularData.ofFamily_valid
  · exact fun J => Or.inl (intervalSupport_linear n J.val)
  · exact fun J => kernelIntervalParameter_ge_one f nodes n hnodes hf hanti hconv J.val J.property
  · intro i _
    exact Real.sqrt_pos.mpr (hf _ (sub_pos.mpr (hnodes (by omega))))

theorem sourceKernelData_weight (f : ℝ → ℝ) (nodes : ℕ → ℝ) (n : ℕ)
    (hnodes : StrictMono nodes) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x))) (hn : 2 ≤ n)
    (i j : ℕ) (hij : i < j) (hj : j < n) :
    (sourceKernelData f nodes n).weight i j = f (nodes j-nodes i) := by
  unfold sourceKernelData
  rw [CircularData.ofFamily_weight,
    Finset.prod_coe_sort (intervalUniverse n)
      (fun J => intervalFactor (kernelIntervalParameter f nodes n J) (intervalSupport J i) (intervalSupport J j))]
  have hD : 0 < f (nodes (n-1)-nodes 0) := hf _ (sub_pos.mpr (hnodes (by omega)))
  rw [Real.mul_self_sqrt hD.le, kernel_full_interval_product f nodes n i j hij hj]
  have h := (source_kernel_all_interval_factors f nodes n (i+1) j
    hnodes hf hanti hconv hn (by omega) (by omega) hj).1
  simpa only [Nat.add_sub_cancel] using h.symm

theorem edgeProduct_congr_on (u : ℕ) (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u)
    (w v : ℕ → ℕ → ℝ) (h : ∀ i j, i < j → j < 2*u → w i j = v i j) :
    edgeProduct w M = edgeProduct v M := by
  unfold edgeProduct
  congr 1
  apply List.map_congr_left
  intro e he
  have hv := valid_matching_edges u M hM e he
  exact h e.1 e.2 hv.1 hv.2

theorem kernel_matching_bound (u : ℕ) (f : ℝ → ℝ) (nodes : ℕ → ℝ)
    (hnodes : StrictMono nodes) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) :
    edgeProduct (fun i j => f (nodes j-nodes i)) M ≤
      matchingPfaffian u (fun i j => f (nodes j-nodes i)) := by
  by_cases hu : u = 0
  · subst u
    have hM0 : M = [] := by simpa [matchingFinset_zero] using hM
    simp [hM0, edgeProduct, matchingPfaffian_zero]
  have hn : 2 ≤ 2*u := by omega
  let D := sourceKernelData f nodes (2*u)
  have hD := sourceKernelData_valid f nodes (2*u) hnodes hf hanti hconv hn
  have hw := sourceKernelData_weight f nodes (2*u) hnodes hf hanti hconv hn
  have huncross : ∀ a b c d, a < b → b < c → c < d → d < 2*u →
      D.weight a c * D.weight b d ≤ D.weight a b * D.weight c d := by
    intro a b c d hab hbc hcd hd
    rw [hw a c (by omega) (by omega), hw b d (by omega) hd,
      hw a b hab (by omega), hw c d hcd hd]
    exact (kernel_uncrossing f hf hanti hconv (nodes a) (nodes b) (nodes c) (nodes d)
      (hnodes hab) (hnodes hbc) (hnodes hcd)).1
  have hb := D.matching_bound_of_uncrossing u hD huncross M hM
  rw [edgeProduct_congr_on u M hM D.weight (fun i j => f (nodes j-nodes i)) hw,
    matchingPfaffian_congr_on u D.weight (fun i j => f (nodes j-nodes i)) hw] at hb
  exact hb

end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffianCircularUncrossing.lean =====
section
/-!
# Johnson's conjecture

The circular interval product theorem in Section 2 of the existing proof.
Circular support excludes the two alternating four-vertex patterns, which
gives the uncrossing inequality factor by factor.
-/

namespace JohnsonPfaffian

open GilmoreCrossingNesting

theorem circular_intervalFactor_uncrossing {n : ℕ} {S : ℕ → Bool}
    (hS : CircularSupport n S) (t : ℝ) (ht : 1 ≤ t)
    (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < n) :
    intervalFactor t (S a) (S c) * intervalFactor t (S b) (S d) ≤
      intervalFactor t (S a) (S b) * intervalFactor t (S c) (S d) := by
  have h1010 : ¬(S a = true ∧ S b = false ∧ S c = true ∧ S d = false) := by
    rintro ⟨ha, hb, hc, hd'⟩
    rcases hS with hS | hS
    · have h := hS a b c hab.le hbc.le (lt_trans hcd hd) ha hc
      simp [hb] at h
    · have h := hS b c d hbc.le hcd.le hd (by simp [hb]) (by simp [hd'])
      simp [hc] at h
  have h0101 : ¬(S a = false ∧ S b = true ∧ S c = false ∧ S d = true) := by
    rintro ⟨ha, hb, hc, hd'⟩
    rcases hS with hS | hS
    · have h := hS b c d hbc.le hcd.le hd hb hd'
      simp [hc] at h
    · have h := hS a b c hab.le hbc.le (lt_trans hcd hd) (by simp [ha]) (by simp [hc])
      simp [hb] at h
  cases ha : S a <;> cases hb : S b <;> cases hc : S c <;> cases hd' : S d <;>
    simp_all [intervalFactor]

theorem CircularData.uncrossing (D : CircularData) {n : ℕ} (hD : D.Valid n)
    (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < n) :
    D.weight a c * D.weight b d ≤ D.weight a b * D.weight c d := by
  have hp :
      (∏ q, intervalFactor (D.parameter q) (D.support q a) (D.support q c) *
        intervalFactor (D.parameter q) (D.support q b) (D.support q d)) ≤
      ∏ q, intervalFactor (D.parameter q) (D.support q a) (D.support q b) *
        intervalFactor (D.parameter q) (D.support q c) (D.support q d) := by
    apply Finset.prod_le_prod
    · intro q _
      exact mul_nonneg (intervalFactor_positive _ _ _ (lt_of_lt_of_le zero_lt_one (hD.2.1 q))).le
        (intervalFactor_positive _ _ _ (lt_of_lt_of_le zero_lt_one (hD.2.1 q))).le
    · intro q _
      exact circular_intervalFactor_uncrossing (hD.1 q) _ (hD.2.1 q) a b c d hab hbc hcd hd
  have hdiag : 0 ≤ D.diagonal a * D.diagonal b * D.diagonal c * D.diagonal d := by
    apply le_of_lt
    exact mul_pos (mul_pos (mul_pos (hD.2.2 a (by omega)) (hD.2.2 b (by omega)))
      (hD.2.2 c (by omega))) (hD.2.2 d hd)
  have h := mul_le_mul_of_nonneg_left hp hdiag
  simp only [Finset.prod_mul_distrib] at h
  unfold CircularData.weight
  convert h using 1 <;> first | ring | rfl | (with_reducible_and_instances rfl)

/-- Every perfect matching is bounded by the Pfaffian for every circular interval product. -/
theorem CircularData.matching_bound (u : ℕ) (D : CircularData) (hD : D.Valid (2*u))
    (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) :
    edgeProduct D.weight M ≤ matchingPfaffian u D.weight :=
  D.matching_bound_of_uncrossing u hD (D.uncrossing hD) M hM

end JohnsonPfaffian
end

-- ===== from lean/Conjectures/JohnsonPfaffian.lean =====
section
/-!
# Johnson's conjecture

Full Conjecture 7.1 of William Johnson, *Pfaffian Positivity for Convex Kernels
and Optimal Matching Bounds*, arXiv:2610.24371v1, p.14.  The proof follows
`results/johnson-pfaffian/PROOF.md`, including the cited endpoint inequality
and Johnson's uncrossing reduction.  The existing repository entry records
the proof authors and the qualification that its priority audit is bounded.

`matchingPfaffian` is the literal signed perfect-matching expansion: each
upper entry is `f (x_j-x_i)` and the sign is `(-1)` to the number of chord
crossings.  The input nodes below need to be ordered only on the finite
vertex set.  No property of an artificial infinite continuation is assumed.
-/

namespace JohnsonPfaffian

open GilmoreCrossingNesting Set

def extendNodes (nodes : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if i < n then nodes i else nodes (n-1) + ((i : ℝ) - (n-1 : ℕ))

theorem extendNodes_eq (nodes : ℕ → ℝ) (n i : ℕ) (hi : i < n) :
    extendNodes nodes n i = nodes i := by simp [extendNodes, hi]

theorem extendNodes_strictMono (nodes : ℕ → ℝ) (n : ℕ)
    (hnodes : ∀ i j, i < j → j < n → nodes i < nodes j) :
    StrictMono (extendNodes nodes n) := by
  intro i j hij
  by_cases hi : i < n
  · by_cases hj : j < n
    · simpa only [extendNodes, if_pos hi, if_pos hj] using hnodes i j hij hj
    · have hle : nodes i ≤ nodes (n-1) := by
        by_cases he : i = n-1
        · simp [he]
        · exact (hnodes i (n-1) (by omega) (by omega)).le
      have hgap : (n-1 : ℕ) < j := by omega
      have hgapR : (n-1 : ℕ) < (j : ℝ) := by exact_mod_cast hgap
      simp only [extendNodes, if_pos hi, if_neg hj]
      linarith
  · have hj : ¬ j < n := by omega
    have hijR : (i : ℝ) < j := by exact_mod_cast hij
    simp only [extendNodes, if_neg hi, if_neg hj]
    linarith

/-- Johnson's full conjecture, for every even order and every perfect matching. -/
theorem johnson_conjecture (u : ℕ) (f : ℝ → ℝ) (nodes : ℕ → ℝ)
    (hnodes : ∀ i j, i < j → j < 2*u → nodes i < nodes j)
    (hf : ∀ x > 0, 0 < f x) (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (M : List (ℕ × ℕ)) (hM : M ∈ matchingFinset u) :
    edgeProduct (fun i j => f (nodes j-nodes i)) M ≤
      matchingPfaffian u (fun i j => f (nodes j-nodes i)) := by
  let x := extendNodes nodes (2*u)
  have hbound := kernel_matching_bound u f x (extendNodes_strictMono nodes (2*u) hnodes)
    hf hanti hconv M hM
  have hw : ∀ i j, i < j → j < 2*u →
      f (x j-x i) = f (nodes j-nodes i) := by
    intro i j hij hj
    simp only [x, extendNodes_eq nodes (2*u) i (lt_trans hij hj), extendNodes_eq nodes (2*u) j hj]
  rw [edgeProduct_congr_on u M hM _ _ hw, matchingPfaffian_congr_on u _ _ hw] at hbound
  exact hbound

/-- The matching need not be stored in the canonical enumeration order. -/
theorem johnson_conjecture_arbitrary_matching (u : ℕ) (f : ℝ → ℝ) (nodes : ℕ → ℝ)
    (hnodes : ∀ i j, i < j → j < 2*u → nodes i < nodes j)
    (hf : ∀ x > 0, 0 < f x) (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (M : List (ℕ × ℕ)) (hpart : (arcEndpoints M).Perm (List.range (2*u)))
    (horder : ∀ e ∈ M, e.1 < e.2) :
    edgeProduct (fun i j => f (nodes j-nodes i)) M ≤
      matchingPfaffian u (fun i j => f (nodes j-nodes i)) := by
  obtain ⟨N, hN, hp⟩ := matching_canonicalize u M hpart horder
  have h := johnson_conjecture u f nodes hnodes hf hanti hconv N hN
  rw [edgeProduct_perm _ hp] at h
  exact h

/-- Extend a genuinely finite tuple by a harmless default outside its domain. -/
def finiteNodeValues {n : ℕ} (nodes : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then nodes ⟨i,h⟩ else 0

/-- Source statement with an ordered tuple of exactly `2*u` real nodes. -/
theorem johnson_conjecture_fin (u : ℕ) (f : ℝ → ℝ) (nodes : Fin (2*u) → ℝ)
    (hnodes : StrictMono nodes) (hf : ∀ x > 0, 0 < f x)
    (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (M : List (ℕ × ℕ)) (hpart : (arcEndpoints M).Perm (List.range (2*u)))
    (horder : ∀ e ∈ M, e.1 < e.2) :
    edgeProduct (fun i j => f (finiteNodeValues nodes j-finiteNodeValues nodes i)) M ≤
      matchingPfaffian u (fun i j => f (finiteNodeValues nodes j-finiteNodeValues nodes i)) := by
  apply johnson_conjecture_arbitrary_matching u f (finiteNodeValues nodes) ?_ hf hanti hconv M hpart horder
  intro i j hij hj
  have hi : i < 2*u := lt_trans hij hj
  simpa only [finiteNodeValues, dif_pos hi, dif_pos hj] using
    hnodes (show (⟨i,hi⟩ : Fin (2*u)) < ⟨j,hj⟩ from hij)

end JohnsonPfaffian
end

open Prove2MeJohnsonPfaffian

open scoped BigOperators

/-! ## Bridge to the platform's permutation Pfaffian (new for this port) -/

namespace JPBridge

/-- Crossing sign of two arcs. -/
noncomputable def chi (e f : ℕ × ℕ) : ℝ :=
  if (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2) then -1 else 1

theorem chi_comm (e f : ℕ × ℕ) : chi e f = chi f e := by
  unfold chi
  congr 1
  exact propext ⟨fun h => h.symm, fun h => h.symm⟩

/-- Product of crossing signs over the pairs of a list. -/
noncomputable def Xl : List (ℕ × ℕ) → ℝ
  | [] => 1
  | e :: es => (es.map (chi e)).prod * Xl es

theorem Xl_perm {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) : Xl l₁ = Xl l₂ := by
  induction h with
  | nil => rfl
  | cons e h ih => simp only [Xl]; rw [(h.map _).prod_eq, ih]
  | swap a b l => simp only [Xl, List.map_cons, List.prod_cons, chi_comm a b]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Xl_ofFn : ∀ (n : ℕ) (a : Fin n → ℕ × ℕ),
    Xl (List.ofFn a) = ∏ k, ∏ l, if l < k then chi (a l) (a k) else 1
  | 0, a => by simp [Xl]
  | n + 1, a => by
    rw [List.ofFn_succ, Xl, Xl_ofFn n, List.map_ofFn, List.prod_ofFn, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ, Fin.succ_pos, if_true, Fin.not_lt_zero, if_false,
      Finset.prod_const_one, one_mul, Fin.succ_lt_succ_iff, Fin.succ_ne_zero]
    rw [Finset.prod_mul_distrib]
    rfl

theorem sign_eq_signAux' {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  refine Equiv.Perm.swap_induction_on σ (by simp) ?_
  intro f x y hxy ih
  rw [Equiv.Perm.sign_mul, Equiv.Perm.signAux_mul, ih, Equiv.Perm.sign_swap hxy,
    Equiv.Perm.signAux_swap hxy]

/-- Inversion sign of a pair of positions. -/
noncomputable def sg {n : ℕ} (σ : Equiv.Perm (Fin n)) (p q : Fin n) : ℝ :=
  if q < p then (if σ p < σ q then -1 else 1) else 1

theorem sign_real {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) = ∏ p, ∏ q, sg σ p q := by
  rw [sign_eq_signAux', Equiv.Perm.signAux, Units.coe_prod, Int.cast_prod,
    Equiv.Perm.finPairsLT, Finset.prod_sigma]
  apply Finset.prod_congr rfl
  intro p _
  have hset : (Finset.range p).attachFin (fun _ hm => (Finset.mem_range.1 hm).trans p.2) =
      Finset.univ.filter (· < p) := by
    ext q
    simp only [Finset.mem_attachFin, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.lt_def]
  rw [hset, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro q _
  unfold sg
  by_cases hq : q < p
  · have hne : σ p ≠ σ q := fun h => (ne_of_gt hq) (σ.injective h)
    simp only [hq, if_true]
    by_cases h : σ p < σ q
    · simp only [h, h.le, if_true]; norm_num
    · have h' : ¬ σ p ≤ σ q := fun h' => h (lt_of_le_of_ne h' hne)
      simp only [h, h', if_false]; norm_num
  · simp only [hq, if_false]

/-- Positions `2k + b`. -/
def E (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))

theorem E_val (m : ℕ) (x : Fin m × Fin 2) : ((E m x : Fin (2 * m)) : ℕ) = x.2 + 2 * x.1 := rfl

theorem four (u0 u1 v0 v1 : ℕ) (h01 : u0 ≠ u1) (hv : v0 ≠ v1) (h1 : u0 ≠ v0) (h2 : u0 ≠ v1)
    (h3 : u1 ≠ v0) (h4 : u1 ≠ v1) :
    (if u0 < v0 then (-1 : ℝ) else 1) * (if u0 < v1 then (-1 : ℝ) else 1) *
      ((if u1 < v0 then (-1 : ℝ) else 1) * (if u1 < v1 then (-1 : ℝ) else 1)) =
      chi (min v0 v1, max v0 v1) (min u0 u1, max u0 u1) := by
  unfold chi
  simp only [min_def, max_def]
  split_ifs <;> (try norm_num) <;> omega


theorem E_lt {m : ℕ} (k l : Fin m) (b c : Fin 2) :
    E m (l, c) < E m (k, b) ↔ (c : ℕ) + 2 * l < b + 2 * k := by
  rw [Fin.lt_def, E_val, E_val]

/-- The skew kernel built from upper entries `g`. -/
noncomputable def K (g : ℕ → ℕ → ℝ) {n : ℕ} (i j : Fin n) : ℝ :=
  if i < j then g i j else if j < i then -g j i else 0

/-- The arc of block `k` of `σ`. -/
def arc {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (k : Fin m) : ℕ × ℕ :=
  (min (σ (E m (k, 0)) : ℕ) (σ (E m (k, 1)) : ℕ), max (σ (E m (k, 0)) : ℕ) (σ (E m (k, 1)) : ℕ))

theorem E_ne {m : ℕ} {x y : Fin m × Fin 2} (h : x ≠ y) : E m x ≠ E m y :=
  fun h' => h ((E m).injective h')

theorem block_prod {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (k l : Fin m) :
    (∏ b : Fin 2, ∏ c : Fin 2, sg σ (E m (k, b)) (E m (l, c))) =
      (if l < k then chi (arc σ l) (arc σ k) else 1) *
        (if l = k then (if σ (E m (k, 1)) < σ (E m (k, 0)) then (-1 : ℝ) else 1) else 1) := by
  have hb := fun b : Fin 2 => b.isLt
  rcases lt_trichotomy l k with hlk | hlk | hlk
  · have hc : ∀ b c : Fin 2, E m (l, c) < E m (k, b) := by
      intro b c; rw [E_lt]; have := hb b; have := hb c; have : (l : ℕ) < k := hlk; omega
    simp only [sg, hc, if_true, if_pos hlk, if_neg (ne_of_lt hlk), mul_one, Fin.prod_univ_two]
    have hinj : ∀ x y : Fin m × Fin 2, x ≠ y → ((σ (E m x) : Fin (2 * m)) : ℕ) ≠ σ (E m y) :=
      fun x y h h' => E_ne h (σ.injective (Fin.ext h'))
    have hkl : k ≠ l := ne_of_gt hlk
    simp only [Fin.lt_def]
    exact four _ _ _ _ (hinj _ _ (by simp)) (hinj _ _ (by simp)) (hinj _ _ (by simp [hkl]))
      (hinj _ _ (by simp [hkl])) (hinj _ _ (by simp [hkl])) (hinj _ _ (by simp [hkl]))
  · subst hlk
    have h00 : ¬ E m (l, 0) < E m (l, 0) := lt_irrefl _
    have h11 : ¬ E m (l, 1) < E m (l, 1) := lt_irrefl _
    have h01 : ¬ E m (l, 1) < E m (l, 0) := by rw [E_lt]; simp
    have h10 : E m (l, 0) < E m (l, 1) := by rw [E_lt]; simp
    simp only [sg, Fin.prod_univ_two, h00, h11, h01, h10, if_true, if_false, lt_irrefl,
      if_pos rfl, one_mul, mul_one]
  · have hc : ∀ b c : Fin 2, ¬ E m (l, c) < E m (k, b) := by
      intro b c; rw [E_lt]; have := hb b; have := hb c; have : (k : ℕ) < l := hlk; omega
    simp only [sg, hc, if_false, if_neg (not_lt_of_gt hlk), if_neg (ne_of_gt hlk), mul_one,
      Fin.prod_univ_two]

theorem prod_sg_blocks {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    (∏ p, ∏ q, sg σ p q) =
      (∏ k : Fin m, ∏ l : Fin m, if l < k then chi (arc σ l) (arc σ k) else 1) *
        ∏ k : Fin m, (if σ (E m (k, 1)) < σ (E m (k, 0)) then (-1 : ℝ) else 1) := by
  rw [← Fintype.prod_equiv (E m) (fun x => ∏ q, sg σ (E m x) q) _ (fun _ => rfl)]
  have hin : ∀ x : Fin m × Fin 2, ∏ q, sg σ (E m x) q = ∏ y, sg σ (E m x) (E m y) :=
    fun x => (Fintype.prod_equiv (E m) _ _ (fun _ => rfl)).symm
  rw [Finset.prod_congr rfl (fun x _ => hin x), Fintype.prod_prod_type]
  simp_rw [Fintype.prod_prod_type]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [Finset.prod_comm]
  rw [Finset.prod_congr rfl (fun l _ => block_prod σ k l), Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ k]
  simp

theorem within {m : ℕ} (g : ℕ → ℕ → ℝ) (σ : Equiv.Perm (Fin (2 * m))) (k : Fin m) :
    (if σ (E m (k, 1)) < σ (E m (k, 0)) then (-1 : ℝ) else 1) *
      K g (σ (E m (k, 0))) (σ (E m (k, 1))) = g (arc σ k).1 (arc σ k).2 := by
  have hne : σ (E m (k, 0)) ≠ σ (E m (k, 1)) := fun h => E_ne (by simp) (σ.injective h)
  unfold K arc
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt_of_gt h), if_pos h, one_mul, min_eq_left (Fin.le_def.mp h.le),
      max_eq_right (Fin.le_def.mp h.le)]
  · rw [if_pos h, if_neg (not_lt_of_gt h), if_pos h, min_eq_right (Fin.le_def.mp h.le),
      max_eq_left (Fin.le_def.mp h.le)]
    ring

theorem term_eq {m : ℕ} (g : ℕ → ℕ → ℝ) (σ : Equiv.Perm (Fin (2 * m))) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin m, K g (σ ⟨2 * i.val, by omega⟩) (σ ⟨2 * i.val + 1, by omega⟩) =
      Xl (List.ofFn (arc σ)) * ((List.ofFn (arc σ)).map (fun e => g e.1 e.2)).prod := by
  have e0 : ∀ i : Fin m, (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = E m (i, 0) :=
    fun i => Fin.ext (by rw [E_val]; simp)
  have e1 : ∀ i : Fin m, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) = E m (i, 1) :=
    fun i => Fin.ext (by rw [E_val]; simp; omega)
  simp only [e0, e1]
  rw [sign_real, prod_sg_blocks, Xl_ofFn, List.map_ofFn, List.prod_ofFn, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  exact within g σ k


section Canon

variable {m : ℕ}

/-- Repository-style crossing counts (copies for the scratch test). -/
def crossContributionS (z : ℕ) (e : ℕ × ℕ) : ℕ := if e.1 < z ∧ z < e.2 then 1 else 0

def pairCountS (F : ℕ → (ℕ × ℕ) → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: es => (es.map (F e.1)).sum + pairCountS F es

theorem chi_sorted (e f : ℕ × ℕ) (he : e.1 < e.2) (hf : f.1 < f.2) (hfe : f.2 < e.2) :
    chi e f = (-1 : ℝ) ^ (crossContributionS e.1 f) := by
  unfold chi crossContributionS
  by_cases hc : f.1 < e.1 ∧ e.1 < f.2
  · rw [if_pos (Or.inr ⟨hc.1, hc.2, hfe⟩), if_pos hc]; norm_num
  · have hn : ¬ ((e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)) := by
      rintro (⟨-, -, h⟩ | ⟨h1, h2, -⟩)
      · omega
      · exact hc ⟨h1, h2⟩
    rw [if_neg hn, if_neg hc]; norm_num

theorem Xl_sorted : ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => b.2 < a.2) →
    (∀ e ∈ L, e.1 < e.2) → Xl L = (-1 : ℝ) ^ (pairCountS crossContributionS L)
  | [], _, _ => by simp [Xl, pairCountS]
  | e :: es, hs, ho => by
    rw [List.pairwise_cons] at hs
    have hrest := Xl_sorted es hs.2 (fun f hf => ho f (List.mem_cons_of_mem _ hf))
    have hhead : ∀ l : List (ℕ × ℕ), (∀ f ∈ l, f.1 < f.2 ∧ f.2 < e.2) →
        (l.map (chi e)).prod = (-1 : ℝ) ^ ((l.map (crossContributionS e.1)).sum) := by
      intro l hl
      induction l with
      | nil => simp
      | cons f l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
        rw [ih (fun g hg => hl g (List.mem_cons_of_mem _ hg)),
          chi_sorted e f (ho e List.mem_cons_self) (hl f List.mem_cons_self).1
            (hl f List.mem_cons_self).2]
    rw [Xl, pairCountS, pow_add, hrest, hhead es (fun f hf =>
      ⟨ho f (List.mem_cons_of_mem _ hf), hs.1 f hf⟩)]

def arcs (σ : Equiv.Perm (Fin (2 * m))) : List (ℕ × ℕ) := List.ofFn (arc σ)

def canon (σ : Equiv.Perm (Fin (2 * m))) : List (ℕ × ℕ) :=
  (arcs σ).mergeSort (fun a b => decide (b.2 ≤ a.2))

def blk (σ : Equiv.Perm (Fin (2 * m))) (u : Fin (2 * m)) : Fin m := ((E m).symm (σ.symm u)).1

def side (σ : Equiv.Perm (Fin (2 * m))) (u : Fin (2 * m)) : Fin 2 := ((E m).symm (σ.symm u)).2

theorem val_eq (σ : Equiv.Perm (Fin (2 * m))) (u : Fin (2 * m)) :
    σ (E m (blk σ u, side σ u)) = u := by
  simp [blk, side]

theorem eq_of_blk_side {σ : Equiv.Perm (Fin (2 * m))} {u v : Fin (2 * m)}
    (h1 : blk σ u = blk σ v) (h2 : side σ u = side σ v) : u = v := by
  rw [← val_eq σ u, ← val_eq σ v, h1, h2]

@[simp] theorem blk_apply (σ : Equiv.Perm (Fin (2 * m))) (k : Fin m) (b : Fin 2) :
    blk σ (σ (E m (k, b))) = k := by simp [blk]

@[simp] theorem side_apply (σ : Equiv.Perm (Fin (2 * m))) (k : Fin m) (b : Fin 2) :
    side σ (σ (E m (k, b))) = b := by simp [side]

theorem fin2_eq_of_ne {a b c : Fin 2} (h1 : a ≠ c) (h2 : b ≠ c) : a = b := by
  have h1' := Fin.val_ne_of_ne h1; have h2' := Fin.val_ne_of_ne h2
  apply Fin.ext; have := a.isLt; have := b.isLt; have := c.isLt; omega

theorem arc_lt (σ : Equiv.Perm (Fin (2 * m))) (k : Fin m) : (arc σ k).1 < (arc σ k).2 := by
  have hne : (σ (E m (k, 0)) : ℕ) ≠ σ (E m (k, 1)) :=
    fun h => E_ne (by simp) (σ.injective (Fin.ext h))
  exact min_lt_max.mpr hne

theorem mem_arcs (σ : Equiv.Perm (Fin (2 * m))) (e : ℕ × ℕ) :
    e ∈ arcs σ ↔ ∃ u v : Fin (2 * m), u < v ∧ blk σ u = blk σ v ∧ e = ((u : ℕ), (v : ℕ)) := by
  unfold arcs
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    rcases lt_or_gt_of_ne (show σ (E m (k, 0)) ≠ σ (E m (k, 1)) from
      fun h => E_ne (by simp) (σ.injective h)) with h | h
    · refine ⟨_, _, h, by simp, ?_⟩
      unfold arc
      rw [min_eq_left (Fin.le_def.mp h.le), max_eq_right (Fin.le_def.mp h.le)]
    · refine ⟨_, _, h, by simp, ?_⟩
      unfold arc
      rw [min_eq_right (Fin.le_def.mp h.le), max_eq_left (Fin.le_def.mp h.le)]
  · rintro ⟨u, v, huv, hb, rfl⟩
    have hs : side σ u ≠ side σ v := fun h => (ne_of_lt huv) (eq_of_blk_side hb h)
    refine ⟨blk σ u, ?_⟩
    have hu := val_eq σ u
    have hv := val_eq σ v
    rw [← hb] at hv
    have hsv : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    rcases hsv (side σ u) with h0 | h0 <;> rcases hsv (side σ v) with h1 | h1
    · exact absurd (h0.trans h1.symm) hs
    · rw [h0] at hu; rw [h1] at hv
      unfold arc; rw [hu, hv]
      rw [min_eq_left (Fin.le_def.mp huv.le), max_eq_right (Fin.le_def.mp huv.le)]
    · rw [h0] at hu; rw [h1] at hv
      unfold arc; rw [hu, hv]
      rw [min_eq_right (Fin.le_def.mp huv.le), max_eq_left (Fin.le_def.mp huv.le)]
    · exact absurd (h0.trans h1.symm) hs

theorem arc_injective (σ : Equiv.Perm (Fin (2 * m))) : Function.Injective (arc σ) := by
  intro k l h
  have hk : ∃ b, ((arc σ k).1 : ℕ) = (σ (E m (k, b)) : ℕ) := by
    unfold arc
    rcases min_choice ((σ (E m (k, 0)) : ℕ)) ((σ (E m (k, 1)) : ℕ)) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hl : ∃ b, ((arc σ l).1 : ℕ) = (σ (E m (l, b)) : ℕ) := by
    unfold arc
    rcases min_choice ((σ (E m (l, 0)) : ℕ)) ((σ (E m (l, 1)) : ℕ)) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨b, hb⟩ := hk
  obtain ⟨c, hc⟩ := hl
  rw [h, hc] at hb
  have := congrArg Prod.fst ((E m).injective (σ.injective (Fin.ext hb)))
  exact this.symm

theorem arcs_nodup (σ : Equiv.Perm (Fin (2 * m))) : (arcs σ).Nodup :=
  List.nodup_ofFn.mpr (arc_injective σ)

theorem pair_mem {σ : Equiv.Perm (Fin (2 * m))} {u v : Fin (2 * m)} (huv : u < v) :
    ((u : ℕ), (v : ℕ)) ∈ arcs σ ↔ blk σ u = blk σ v := by
  rw [mem_arcs]
  constructor
  · rintro ⟨u', v', -, hb, he⟩
    have h1 : u = u' := Fin.ext (congrArg Prod.fst he)
    have h2 : v = v' := Fin.ext (congrArg Prod.snd he)
    rw [h1, h2]; exact hb
  · intro hb; exact ⟨u, v, huv, hb, rfl⟩

theorem arcs_perm_iff (σ τ : Equiv.Perm (Fin (2 * m))) :
    (arcs σ).Perm (arcs τ) ↔ ∀ u v, (blk σ u = blk σ v ↔ blk τ u = blk τ v) := by
  rw [List.perm_ext_iff_of_nodup (arcs_nodup σ) (arcs_nodup τ)]
  constructor
  · intro h u v
    rcases lt_trichotomy u v with huv | rfl | huv
    · rw [← pair_mem huv, ← pair_mem huv, h]
    · simp
    · rw [eq_comm, ← pair_mem huv, eq_comm (a := blk τ u), ← pair_mem huv, h]
  · intro h e
    rw [mem_arcs, mem_arcs]
    constructor
    · rintro ⟨u, v, huv, hb, rfl⟩; exact ⟨u, v, huv, (h u v).mp hb, rfl⟩
    · rintro ⟨u, v, huv, hb, rfl⟩; exact ⟨u, v, huv, (h u v).mpr hb, rfl⟩

theorem snd_inj {σ : Equiv.Perm (Fin (2 * m))} {a b : ℕ × ℕ} (ha : a ∈ arcs σ) (hb : b ∈ arcs σ)
    (h : a.2 = b.2) : a = b := by
  rw [mem_arcs] at ha hb
  obtain ⟨u, v, huv, hbuv, rfl⟩ := ha
  obtain ⟨u', v', huv', hbuv', rfl⟩ := hb
  have hv : v = v' := Fin.ext h
  subst hv
  have hs1 : side σ u ≠ side σ v := fun h => (ne_of_lt huv) (eq_of_blk_side hbuv h)
  have hs2 : side σ u' ≠ side σ v := fun h => (ne_of_lt huv') (eq_of_blk_side hbuv' h)
  have : u = u' := eq_of_blk_side (hbuv.trans hbuv'.symm) (fin2_eq_of_ne hs1 hs2)
  rw [this]

theorem pairwise_canon (σ : Equiv.Perm (Fin (2 * m))) :
    (canon σ).Pairwise (fun a b => b.2 ≤ a.2) := by
  unfold canon
  exact (List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).imp
    (fun h => by simpa using h)

theorem canon_perm (σ : Equiv.Perm (Fin (2 * m))) : (canon σ).Perm (arcs σ) :=
  List.mergeSort_perm _ _

theorem canon_strict (σ : Equiv.Perm (Fin (2 * m))) :
    (canon σ).Pairwise (fun a b => b.2 < a.2) := by
  have hnd : (canon σ).Nodup := (canon_perm σ).nodup_iff.mpr (arcs_nodup σ)
  refine List.Pairwise.imp_of_mem ?_ ((pairwise_canon σ).and hnd)
  rintro a b ha hb ⟨hle, hne⟩
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exact absurd (snd_inj ((canon_perm σ).mem_iff.mp ha) ((canon_perm σ).mem_iff.mp hb) h.symm) hne

theorem canon_eq_iff (σ τ : Equiv.Perm (Fin (2 * m))) :
    canon σ = canon τ ↔ (arcs σ).Perm (arcs τ) := by
  constructor
  · intro h; exact (canon_perm σ).symm.trans (h ▸ canon_perm τ)
  · intro h
    apply List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => b.2 ≤ a.2) _ (pairwise_canon σ)
      (pairwise_canon τ) ((canon_perm σ).trans (h.trans (canon_perm τ).symm))
    intro a b ha hb h1 h2
    have ha' : a ∈ arcs σ := (canon_perm σ).mem_iff.mp ha
    have hb' : b ∈ arcs σ := h.symm.mem_iff.mp ((canon_perm τ).mem_iff.mp hb)
    exact snd_inj ha' hb' (le_antisymm h2 h1)


/-- Permutations of positions that map blocks onto blocks. -/
def Hset (m : ℕ) : Finset (Equiv.Perm (Fin (2 * m))) :=
  Finset.univ.filter (fun h => ∀ a b, ((E m).symm (h a)).1 = ((E m).symm (h b)).1 ↔
    ((E m).symm a).1 = ((E m).symm b).1)

theorem blk_iff (σ τ : Equiv.Perm (Fin (2 * m))) :
    (∀ u v, (blk σ u = blk σ v ↔ blk τ u = blk τ v)) ↔ σ⁻¹ * τ ∈ Hset m := by
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h a b
    have := h (τ a) (τ b)
    simpa [blk, Equiv.Perm.inv_def] using this
  · intro h u v
    have := h (τ.symm u) (τ.symm v)
    simpa [blk, Equiv.Perm.inv_def] using this

theorem card_fiber (τ : Equiv.Perm (Fin (2 * m))) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * m)) => canon σ = canon τ)).card =
      (Hset m).card := by
  apply Finset.card_nbij' (fun σ => σ⁻¹ * τ) (fun h => τ * h⁻¹)
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    rw [Finset.mem_coe, ← blk_iff, ← arcs_perm_iff, ← canon_eq_iff]
    exact hσ
  · intro h hh
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [canon_eq_iff, arcs_perm_iff, blk_iff]
    simpa [mul_assoc] using hh
  · intro σ _; simp [mul_assoc]
  · intro h _; simp [mul_assoc]

/-- The block-preserving permutation with block map `π` and in-block maps `τ`. -/
def shear (x : Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 2))) : Equiv.Perm (Fin (2 * m)) :=
  (E m).symm.trans ((Equiv.prodShear x.1 x.2).trans (E m))

theorem shear_apply (x : Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 2))) (k : Fin m)
    (b : Fin 2) : shear x (E m (k, b)) = E m (x.1 k, x.2 k b) := by
  simp [shear, Equiv.prodShear]

theorem card_Hset (m : ℕ) : (Hset m).card = 2 ^ m * m.factorial := by
  have hU : (Finset.univ : Finset (Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 2)))).card =
      2 ^ m * m.factorial := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_pi, Fintype.card_fin]
    simp [Fintype.card_perm, mul_comm]
  rw [← hU]
  symm
  apply Finset.card_bij (fun x _ => shear x)
  · intro x _
    simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a b
    obtain ⟨⟨k, c⟩, rfl⟩ := (E m).surjective a
    obtain ⟨⟨l, d⟩, rfl⟩ := (E m).surjective b
    rw [shear_apply, shear_apply]
    simp [x.1.injective.eq_iff]
  · intro x _ y _ h
    have hk : ∀ k b, E m (x.1 k, x.2 k b) = E m (y.1 k, y.2 k b) := by
      intro k b; rw [← shear_apply, ← shear_apply, h]
    have hk' : ∀ k b, x.1 k = y.1 k ∧ x.2 k b = y.2 k b := fun k b =>
      Prod.ext_iff.mp ((E m).injective (hk k b))
    apply Prod.ext
    · ext k; exact congrArg Fin.val (hk' k 0).1
    · funext k; ext b; exact congrArg Fin.val (hk' k b).2
  · intro h hh
    simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    let ρ : Fin m × Fin 2 → Fin m × Fin 2 := fun x => (E m).symm (h (E m x))
    have hρ : ∀ x y, (ρ x).1 = (ρ y).1 ↔ x.1 = y.1 := by
      intro x y; have := hh (E m x) (E m y); simpa [ρ] using this
    have hρinj : Function.Injective ρ := by
      intro x y hxy; simpa [ρ] using hxy
    have hπ : Function.Injective (fun k => (ρ (k, 0)).1) := by
      intro k l hkl; simpa using (hρ (k, 0) (l, 0)).mp hkl
    have hτ : ∀ k, Function.Injective (fun c => (ρ (k, c)).2) := by
      intro k c d hcd
      have h1 : (ρ (k, c)).1 = (ρ (k, d)).1 := (hρ _ _).mpr rfl
      have := hρinj (Prod.ext h1 hcd)
      simpa using this
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hπ)
    let τ : Fin m → Equiv.Perm (Fin 2) := fun k =>
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hτ k))
    refine ⟨(π, τ), Finset.mem_univ _, ?_⟩
    ext a
    obtain ⟨⟨k, c⟩, rfl⟩ := (E m).surjective a
    rw [shear_apply]
    have h1 : (ρ (k, c)).1 = (ρ (k, 0)).1 := (hρ _ _).mpr rfl
    have : E m (π k, τ k c) = E m (ρ (k, c)) := by
      congr 1
      exact Prod.ext h1.symm rfl
    rw [this]
    simp [ρ]

end Canon

section Sum

variable {m : ℕ}

theorem perm_sum (g : ℕ → ℕ → ℝ) :
    ∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin m, K g (σ ⟨2 * i.val, by omega⟩) (σ ⟨2 * i.val + 1, by omega⟩) =
      ((2 ^ m * m.factorial : ℕ) : ℝ) * ∑ L ∈ Finset.univ.image (canon (m := m)),
        (-1 : ℝ) ^ (pairCountS crossContributionS L) * (L.map (fun e => g e.1 e.2)).prod := by
  have hT : ∀ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin m, K g (σ ⟨2 * i.val, by omega⟩) (σ ⟨2 * i.val + 1, by omega⟩) =
      (-1 : ℝ) ^ (pairCountS crossContributionS (canon σ)) *
        ((canon σ).map (fun e => g e.1 e.2)).prod := by
    intro σ
    rw [term_eq]
    change Xl (arcs σ) * ((arcs σ).map (fun e => g e.1 e.2)).prod = _
    have hp := canon_perm σ
    rw [← Xl_perm hp, ← (hp.map _).prod_eq,
      Xl_sorted _ (canon_strict σ) (fun e he => ?_)]
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (hp.mem_iff.mp he)
    exact arc_lt σ k
  rw [Finset.sum_congr rfl (fun σ _ => hT σ),
    Finset.sum_comp (s := Finset.univ) (g := canon (m := m))
      (f := fun L => (-1 : ℝ) ^ (pairCountS crossContributionS L) * (L.map (fun e => g e.1 e.2)).prod),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L hL
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hL
  rw [card_fiber τ, card_Hset, nsmul_eq_mul]

def arcEndpointsS (arcs : List (ℕ × ℕ)) : List ℕ := arcs.flatMap (fun e => [e.1, e.2])

theorem perm_range_of_nodup {l : List ℕ} {n : ℕ} (hl : l.Nodup) (hb : ∀ x ∈ l, x < n)
    (hlen : l.length = n) : l.Perm (List.range n) := by
  rw [List.perm_ext_iff_of_nodup hl List.nodup_range]
  have hsub : l.toFinset ⊆ Finset.range n := by
    intro x hx; exact Finset.mem_range.mpr (hb x (List.mem_toFinset.mp hx))
  have hcard : (Finset.range n).card ≤ l.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hl, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro x
  rw [List.mem_range, ← List.mem_toFinset, heq, Finset.mem_range]

theorem arc_vals (σ : Equiv.Perm (Fin (2 * m))) (k : Fin m) (c : ℕ)
    (hc : c = (arc σ k).1 ∨ c = (arc σ k).2) : ∃ b, c = (σ (E m (k, b)) : ℕ) := by
  unfold arc at hc
  rcases hc with h | h
  · rcases min_choice ((σ (E m (k, 0)) : ℕ)) ((σ (E m (k, 1)) : ℕ)) with h' | h'
    · exact ⟨0, h.trans h'⟩
    · exact ⟨1, h.trans h'⟩
  · rcases max_choice ((σ (E m (k, 0)) : ℕ)) ((σ (E m (k, 1)) : ℕ)) with h' | h'
    · exact ⟨0, h.trans h'⟩
    · exact ⟨1, h.trans h'⟩

theorem arcEndpoints_length (L : List (ℕ × ℕ)) : (arcEndpointsS L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [arcEndpointsS, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]; ring

theorem canon_endpoints (σ : Equiv.Perm (Fin (2 * m))) :
    (arcEndpointsS (canon σ)).Perm (List.range (2 * m)) := by
  have hp : (arcEndpointsS (canon σ)).Perm (arcEndpointsS (arcs σ)) :=
    (canon_perm σ).flatMap_right _
  refine hp.trans (perm_range_of_nodup ?_ ?_ ?_)
  · unfold arcEndpointsS arcs
    rw [List.nodup_flatMap]
    refine ⟨fun e he => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ne_of_lt (arc_lt σ k)
    · rw [List.pairwise_ofFn]
      intro i j hij
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro c hci hcj
      have hci' : c = (arc σ i).1 ∨ c = (arc σ i).2 := by simpa using hci
      have hcj' : c = (arc σ j).1 ∨ c = (arc σ j).2 := by simpa using hcj
      obtain ⟨b, hb⟩ := arc_vals σ i c hci'
      obtain ⟨b', hb'⟩ := arc_vals σ j c hcj'
      have := congrArg Prod.fst ((E m).injective (σ.injective (Fin.ext (hb.symm.trans hb'))))
      exact absurd this (ne_of_lt hij)
  · intro c hc
    unfold arcEndpointsS at hc
    obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
    have hc' : c = (arc σ k).1 ∨ c = (arc σ k).2 := by simpa using hce
    obtain ⟨b, rfl⟩ := arc_vals σ k c hc'
    exact (σ (E m (k, b))).isLt
  · rw [arcEndpoints_length]; simp [arcs]

theorem mem_image_canon (L : List (ℕ × ℕ)) :
    L ∈ Finset.univ.image (canon (m := m)) ↔
      (arcEndpointsS L).Perm (List.range (2 * m)) ∧ (∀ e ∈ L, e.1 < e.2) ∧
        L.Pairwise (fun a b => b.2 < a.2) := by
  constructor
  · intro hL
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hL
    refine ⟨canon_endpoints σ, fun e he => ?_, canon_strict σ⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ((canon_perm σ).mem_iff.mp he)
    exact arc_lt σ k
  · rintro ⟨hp, hord, hs⟩
    have hlen : L.length = m := by
      have := hp.length_eq
      rw [arcEndpoints_length, List.length_range] at this
      omega
    have hnd : (arcEndpointsS L).Nodup := hp.nodup_iff.mpr List.nodup_range
    unfold arcEndpointsS at hnd
    rw [List.nodup_flatMap] at hnd
    have hdisj := List.pairwise_iff_getElem.mp hnd.2
    have hmem : ∀ (k : ℕ) (hk : k < L.length), (L[k]).1 < 2 * m ∧ (L[k]).2 < 2 * m := by
      intro k hk
      have h1 : (L[k]).1 ∈ arcEndpointsS L :=
        List.mem_flatMap.mpr ⟨L[k], List.getElem_mem hk, by simp⟩
      have h2 : (L[k]).2 ∈ arcEndpointsS L :=
        List.mem_flatMap.mpr ⟨L[k], List.getElem_mem hk, by simp⟩
      exact ⟨List.mem_range.mp (hp.mem_iff.mp h1), List.mem_range.mp (hp.mem_iff.mp h2)⟩
    let val : Fin m × Fin 2 → ℕ := fun x =>
      if x.2 = 0 then (L[x.1.val]'(by omega)).1 else (L[x.1.val]'(by omega)).2
    have hval : ∀ x, val x < 2 * m := by
      intro x; simp only [val]; split_ifs
      · exact (hmem _ _).1
      · exact (hmem _ _).2
    let sf : Fin (2 * m) → Fin (2 * m) := fun p => ⟨val ((E m).symm p), hval _⟩
    have hvinj : Function.Injective val := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ hxy
      have hx2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z => by fin_cases z <;> simp
      simp only [val] at hxy
      rcases lt_trichotomy a.val a'.val with hk | hk | hk
      · exfalso
        have := hdisj a.val a'.val (by omega) (by omega) hk
        simp only [Function.onFun] at this
        rw [List.disjoint_left] at this
        exact @this (if b = 0 then (L[a.val]'(by omega)).1 else (L[a.val]'(by omega)).2)
          (by split_ifs <;> simp) (by rw [hxy]; split_ifs <;> simp)
      · have hk' : a = a' := Fin.ext hk
        subst hk'
        have hne := ne_of_lt (hord _ (List.getElem_mem (show a.val < L.length by omega)))
        refine Prod.ext rfl ?_
        rcases hx2 b with h1 | h1 <;> rcases hx2 b' with h2 | h2 <;> subst h1 h2 <;>
          first | rfl | (exfalso; simp at hxy; exact hne hxy) | (exfalso; simp at hxy; exact hne hxy.symm)
      · exfalso
        have := hdisj a'.val a.val (by omega) (by omega) hk
        simp only [Function.onFun] at this
        rw [List.disjoint_left] at this
        exact @this (if b' = 0 then (L[a'.val]'(by omega)).1 else (L[a'.val]'(by omega)).2)
          (by split_ifs <;> simp) (by rw [← hxy]; split_ifs <;> simp)
    have hsf : Function.Injective sf := by
      intro p q hpq
      have := hvinj (Fin.ext_iff.mp hpq)
      exact (E m).symm.injective this
    let σ : Equiv.Perm (Fin (2 * m)) := Equiv.ofBijective sf (Finite.injective_iff_bijective.mp hsf)
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
    have harc : ∀ k : Fin m, arc σ k = L[k.val]'(by omega) := by
      intro k
      have hlt := hord _ (List.getElem_mem (show k.val < L.length by omega))
      unfold arc
      have h0 : ((σ (E m (k, 0)) : Fin (2 * m)) : ℕ) = (L[k.val]'(by omega)).1 := by
        simp [σ, sf, val]
      have h1 : ((σ (E m (k, 1)) : Fin (2 * m)) : ℕ) = (L[k.val]'(by omega)).2 := by
        simp [σ, sf, val]
      rw [h0, h1, min_eq_left hlt.le, max_eq_right hlt.le]
    have harcs : arcs σ = L := by
      apply List.ext_getElem
      · simp [arcs, hlen]
      · intro n h1 h2
        simp only [arcs, List.getElem_ofFn]
        exact harc ⟨n, by simpa [arcs] using h1⟩
    unfold canon
    rw [harcs]
    exact List.mergeSort_of_pairwise (hs.imp (fun h => by simpa using h.le))

end Sum


section Links

theorem pairCountS_eq : ∀ L : List (ℕ × ℕ),
    pairCountS crossContributionS L = GilmoreCrossingNesting.pairCount GilmoreCrossingNesting.crossContribution L
  | [] => rfl
  | e :: es => by
    rw [pairCountS, GilmoreCrossingNesting.pairCount, GilmoreCrossingNesting.pointArcCount, pairCountS_eq es]
    rfl

theorem image_canon_eq (m : ℕ) :
    Finset.univ.image (canon (m := m)) = GilmoreCrossingNesting.matchingFinset m := by
  ext L
  rw [mem_image_canon, GilmoreCrossingNesting.mem_matchingFinset]
  rfl

/-- The permutation formula of the platform's `pfaffian` equals the repository's signed
perfect-matching expansion `matchingPfaffian`, for the kernel of an ordered tuple. -/
theorem pfaffian_kernel_eq (m : ℕ) (x : Fin (2 * m) → ℝ) (f : ℝ → ℝ) :
    Prove2MeJohnsonPfaffian.pfaffian (Prove2MeJohnsonPfaffian.kernel x f) =
      JohnsonPfaffian.matchingPfaffian m
        (fun i j => f (JohnsonPfaffian.finiteNodeValues x j - JohnsonPfaffian.finiteNodeValues x i)) := by
  set w : ℕ → ℕ → ℝ :=
    fun i j => f (JohnsonPfaffian.finiteNodeValues x j - JohnsonPfaffian.finiteNodeValues x i) with hw
  have hk : Prove2MeJohnsonPfaffian.kernel x f = fun i j => K w i j := by
    funext i j
    unfold Prove2MeJohnsonPfaffian.kernel K
    simp only [hw, JohnsonPfaffian.finiteNodeValues, dif_pos i.isLt, dif_pos j.isLt]
  unfold Prove2MeJohnsonPfaffian.pfaffian JohnsonPfaffian.matchingPfaffian
  rw [hk, perm_sum w, image_canon_eq]
  have hc : ((2 ^ m * m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc, show ((2 : ℝ) ^ m * m.factorial) = ((2 ^ m * m.factorial : ℕ) : ℝ) by push_cast; ring,
    mul_comm, div_mul_cancel₀ _ hc]
  apply Finset.sum_congr rfl
  intro L _
  rw [pairCountS_eq]
  rfl

end Links

end JPBridge

open JohnsonPfaffian in
theorem solution (m : ℕ) (hm : 0 < m) (x : Fin (2*m) → ℝ) (hx : StrictMono x)
    (f : ℝ → ℝ) (hpos : ∀ t > 0, 0 < f t)
    (hanti : AntitoneOn f (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun t => Real.log (f t)))
    (a b : Fin m → Fin (2*m)) (hpartition : Function.Bijective (Sum.elim a b))
    (hab : ∀ i, a i < b i) :
    (∏ i, f (x (b i) - x (a i))) ≤ pfaffian (kernel x f) := by
  let M : List (ℕ × ℕ) := List.ofFn (fun i => ((a i : ℕ), (b i : ℕ)))
  have hinj := hpartition.1
  have hpart : (GilmoreCrossingNesting.arcEndpoints M).Perm (List.range (2 * m)) := by
    apply JPBridge.perm_range_of_nodup
    · unfold GilmoreCrossingNesting.arcEndpoints
      rw [List.nodup_flatMap]
      refine ⟨fun e he => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ne_of_lt (hab i)
      · rw [List.pairwise_ofFn]
        intro i j hij
        simp only [Function.onFun]
        rw [List.disjoint_left]
        intro c hci hcj
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hci hcj
        have hne : i ≠ j := ne_of_lt hij
        rcases hci with rfl | rfl <;> rcases hcj with h | h
        · exact hne (Sum.inl_injective (hinj (Fin.ext h)))
        · exact absurd (@hinj (Sum.inl i) (Sum.inr j) (Fin.ext h)) (by simp)
        · exact absurd (@hinj (Sum.inr i) (Sum.inl j) (Fin.ext h)) (by simp)
        · exact hne (Sum.inr_injective (hinj (Fin.ext h)))
    · intro c hc
      unfold GilmoreCrossingNesting.arcEndpoints at hc
      obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl
      · exact (a i).isLt
      · exact (b i).isLt
    · have := JPBridge.arcEndpoints_length M
      rw [show JPBridge.arcEndpointsS M = GilmoreCrossingNesting.arcEndpoints M from rfl] at this
      rw [this]; simp [M]
  have horder : ∀ e ∈ M, e.1 < e.2 := by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact hab i
  have h := johnson_conjecture_fin m f x hx hpos hanti hconv M hpart horder
  have hL : edgeProduct (fun i j => f (finiteNodeValues x j - finiteNodeValues x i)) M =
      ∏ i, f (x (b i) - x (a i)) := by
    unfold edgeProduct
    rw [List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Function.comp_apply, finiteNodeValues, dif_pos (b i).isLt, dif_pos (a i).isLt]
  rw [← hL, JPBridge.pfaffian_kernel_eq]
  exact h

