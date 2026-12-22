import Mathlib
import Definitions.Def_Prove2MeCyrusianKaplanOrdinarization

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
the 86 modules lean/Conjectures/CyrusianKaplan*.lean in the import closure of
CyrusianKaplanFullCheckpoint.lean (https://github.com/1337isnot1337/solved-conjectures), curated
by OpenAI Codex and Cinna Davis (discovery issue #467). The question is Remark 3.7 of Cyrusian and
Kaplan; eventual monotonicity was obtained earlier by Akul Kumar (Zenodo,
doi:10.5281/zenodo.24430898). Used under the MIT License:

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

Changes for Prove2Me: the modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`); `set_option autoImplicit false` added; spacing of `<s`/`≤s`
style binary operators (seventeen places), because with all of Mathlib imported `≤s` is a graph
notation; backports `ite_eq_left/right` -> `if_pos/if_neg`, `StrictMono.eq_of_range_eq` ->
`(StrictMono.range_inj _ _).1`, and in `fromEncodingPair` an `obtain` on a proof replaced by
projections (so that later `change` steps unfold it). New: the namespace `CyrusianKaplanBridge`
(an equivalence between the platform's cofinite submonoids of genus g with r members in [1,g]
and the source's `ExactOrdinarizationClass g r`, via `exact_ordinarization_index_iff`) and the
final `solution`, which takes the quasipolynomial component of
`cyrusian_kaplan_ordinarization_resolution` and reindexes its `Fin p` family by `ℕ`.
-/

set_option autoImplicit false

-- ===== from lean/Conjectures/CyrusianKaplanEncoding.lean =====
section
namespace CyrusianKaplan

open Finset

/-- Actual carrier encoded by its positive low members and high gaps. -/
def EncodedMember (g : ℕ) (A B : Finset ℕ) (n : ℕ) : Prop :=
  n=0 ∨ (n≤g ∧ n∈B) ∨ (g<n ∧ n∉A)

def encodedGaps (g : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 g\B)∪A

/-- The two finite membership tests in the written proof, without
a finite screen or an eventual-g assumption. -/
def EncodingTests (g : ℕ) (A B : Finset ℕ) : Prop :=
  (∀ b∈B,∀ c∈B,EncodedMember g A B (b+c)) ∧
  (∀ a∈A,∀ b∈B,¬EncodedMember g A B (a-b))

theorem encodedMember_zero (g : ℕ) (A B : Finset ℕ) : EncodedMember g A B 0 :=
  Or.inl rfl

theorem encodedMember_of_low_mem {g : ℕ} {A B : Finset ℕ}
    (hB : B⊆Finset.Icc 1 g) {b : ℕ} (hb : b∈B) : EncodedMember g A B b :=
  Or.inr (Or.inl ⟨(Finset.mem_Icc.mp (hB hb)).2,hb⟩)

theorem encodedMember_not_of_high_gap {g : ℕ} {A B : Finset ℕ}
    (hA : A⊆Finset.Ioo g (2*g)) {a : ℕ} (ha : a∈A) : ¬EncodedMember g A B a := by
  have hA' := (Finset.mem_Ioo.mp (hA ha)).1
  rintro (h0|⟨hle,_⟩|⟨_,hnot⟩)
  · omega
  · omega
  · exact hnot ha

/-- The encoded set is an additive monoid exactly when all low
sums are present and every corresponding high-gap difference is
absent. Two high positive summands cannot hit a high gap. -/
theorem encodedMember_add_closed_iff (g : ℕ) (A B : Finset ℕ)
    (hA : A⊆Finset.Ioo g (2*g)) (hB : B⊆Finset.Icc 1 g) :
    (∀ b c,EncodedMember g A B b→EncodedMember g A B c→EncodedMember g A B (b+c))
      ↔ EncodingTests g A B := by
  constructor
  · intro h
    refine ⟨fun b hb c hc=>h b c (encodedMember_of_low_mem hB hb)
      (encodedMember_of_low_mem hB hc),?_⟩
    intro a ha b hb hab
    have hle : b≤a := (Finset.mem_Icc.mp (hB hb)).2.trans
      (Finset.mem_Ioo.mp (hA ha)).1.le
    have hbad := h (a-b) b hab (encodedMember_of_low_mem hB hb)
    rw [Nat.sub_add_cancel hle] at hbad
    exact encodedMember_not_of_high_gap hA ha hbad
  · rintro ⟨hbb,hab⟩ x y hx hy
    rcases hx with h0|⟨hxle,hxB⟩|⟨hxlt,hxA⟩
    · simpa only [h0,zero_add] using hy
    · rcases hy with h0|⟨_,hyB⟩|⟨hylt,hyA⟩
      · simpa only [h0,add_zero] using encodedMember_of_low_mem hB hxB
      · exact hbb x hxB y hyB
      · refine Or.inr (Or.inr ⟨by omega,?_⟩)
        intro hSum
        apply hab (x+y) hSum x hxB
        simpa only [Nat.add_sub_cancel_left] using
          (show EncodedMember g A B y from Or.inr (Or.inr ⟨hylt,hyA⟩))
    · rcases hy with h0|⟨hyle,hyB⟩|⟨hylt,_⟩
      · simpa only [h0,add_zero] using
          (show EncodedMember g A B x from Or.inr (Or.inr ⟨hxlt,hxA⟩))
      · refine Or.inr (Or.inr ⟨by omega,?_⟩)
        intro hSum
        apply hab (x+y) hSum y hyB
        simpa only [Nat.add_sub_cancel] using
          (show EncodedMember g A B x from Or.inr (Or.inr ⟨hxlt,hxA⟩))
      · refine Or.inr (Or.inr ⟨by omega,?_⟩)
        intro hSum
        have hu := (Finset.mem_Ioo.mp (hA hSum)).2
        omega

/-- The total encoded gap finset matches the positive complement of
the actual carrier, at every natural argument. -/
theorem mem_encodedGaps_iff (g : ℕ) (A B : Finset ℕ)
    (hA : A⊆Finset.Ioo g (2*g)) (n : ℕ) :
    n∈encodedGaps g A B ↔ 0<n ∧ ¬EncodedMember g A B n := by
  by_cases hn : n=0
  · subst n
    have ha : 0∉A := fun h=>by
      have z := (Finset.mem_Ioo.mp (hA h)).1
      omega
    simp [encodedGaps,EncodedMember,ha]
  · have hp : 0<n := Nat.pos_of_ne_zero hn
    have h1 : 1≤n := hp
    by_cases hl : n≤g
    · have ha : n∉A := fun h=>(not_lt_of_ge hl) (Finset.mem_Ioo.mp (hA h)).1
      simp [encodedGaps,EncodedMember,hn,hp,h1,hl,ha,not_lt_of_ge hl]
    · have ht : g<n := lt_of_not_ge hl
      simp [encodedGaps,EncodedMember,hn,hp,hl,ht]

/-- Balanced low and high lists of equal size encode exactly genus
g; the bound is valid on all positive (and degenerate zero) genera. -/
theorem encodedGaps_card (g : ℕ) (A B : Finset ℕ)
    (hA : A⊆Finset.Ioo g (2*g)) (hB : B⊆Finset.Icc 1 g)
    (hcard : A.card=B.card) : (encodedGaps g A B).card=g := by
  have hD : Disjoint (Finset.Icc 1 g\B) A := by
    refine Finset.disjoint_left.mpr (fun n hLow hHigh=>?_ )
    exact (not_lt_of_ge (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hLow).1).2)
      (Finset.mem_Ioo.mp (hA hHigh)).1
  rw [encodedGaps,Finset.card_union_of_disjoint hD,hcard,
    Finset.card_sdiff_add_card_eq_card hB,Nat.card_Icc]
  omega

/-- The literal additive submonoid attached to an admissible pair. -/
def encodedSubmonoid (g : ℕ) (A B : Finset ℕ)
    (hA : A⊆Finset.Ioo g (2*g)) (hB : B⊆Finset.Icc 1 g)
    (ht : EncodingTests g A B) : AddSubmonoid ℕ where
  carrier := {n | EncodedMember g A B n}
  zero_mem' := encodedMember_zero g A B
  add_mem' := fun hx hy=>(encodedMember_add_closed_iff g A B hA hB).mpr ht _ _ hx hy

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanHomogeneous.lean =====
section
namespace CyrusianKaplan

open Finset

def RealEncodedMember (g : ℝ) (A B : Finset ℝ) (x : ℝ) : Prop :=
  x=0 ∨ (x≤g ∧ x∈B) ∨ (g<x ∧ x∉A)

def RealEncodingTests (g : ℝ) (A B : Finset ℝ) : Prop :=
  (∀ b∈B,∀ d∈B,RealEncodedMember g A B (b+d)) ∧
  (∀ a∈A,∀ b∈B,¬RealEncodedMember g A B (a-b))

def RealAdmissibleEncoding (g : ℝ) (r : ℕ) (A B : Finset ℝ) : Prop :=
  A.card=r ∧ B.card=r ∧
    (∀ a∈A,g<a ∧ a<2*g) ∧
    (∀ b∈B,0<b ∧ b≤g) ∧ RealEncodingTests g A B

def positiveScaleEmbedding (c : ℝ) (hc : 0<c) : ℝ ↪ ℝ :=
  ⟨fun x=>c*x,fun _ _ h=>mul_left_cancel₀ hc.ne' h⟩

theorem mem_positiveScale_map_iff {c x : ℝ} (hc : 0<c) (A : Finset ℝ) :
    c*x∈A.map (positiveScaleEmbedding c hc) ↔ x∈A := by
  constructor
  · intro h
    obtain ⟨y,hy,hEq⟩ := Finset.mem_map.mp h
    have he : y=x := (positiveScaleEmbedding c hc).injective hEq
    rwa [he] at hy
  · intro h
    exact Finset.mem_map.mpr ⟨x,h,rfl⟩

theorem realEncodedMember_scale_iff {c g x : ℝ} (hc : 0<c) (A B : Finset ℝ) :
    RealEncodedMember (c*g) (A.map (positiveScaleEmbedding c hc))
      (B.map (positiveScaleEmbedding c hc)) (c*x) ↔ RealEncodedMember g A B x := by
  unfold RealEncodedMember
  simp only [mul_eq_zero,hc.ne',false_or,mul_le_mul_iff_right₀ hc,mul_lt_mul_iff_right₀ hc,
    mem_positiveScale_map_iff hc]

private theorem finset_scale_forall_iff {c : ℝ} (hc : 0<c) (A : Finset ℝ) (P : ℝ→Prop) :
    (∀ y∈A.map (positiveScaleEmbedding c hc),P y) ↔ ∀ x∈A,P (c*x) := by
  constructor
  · intro h x hx
    exact h (c*x) ((mem_positiveScale_map_iff hc A).mpr hx)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact h x hx

theorem realEncodingTests_scale_iff {c g : ℝ} (hc : 0<c) (A B : Finset ℝ) :
    RealEncodingTests (c*g) (A.map (positiveScaleEmbedding c hc))
      (B.map (positiveScaleEmbedding c hc)) ↔ RealEncodingTests g A B := by
  unfold RealEncodingTests
  rw [finset_scale_forall_iff hc B,finset_scale_forall_iff hc A]
  simp_rw [finset_scale_forall_iff hc B,← mul_add,← mul_sub,realEncodedMember_scale_iff hc]

/-- All constraints in the actual set model are homogeneous:
normalizing from any positive genus to one does not shift a boundary. -/
theorem realAdmissibleEncoding_scale_iff {c g : ℝ} (hc : 0<c) (r : ℕ) (A B : Finset ℝ) :
    RealAdmissibleEncoding (c*g) r (A.map (positiveScaleEmbedding c hc))
      (B.map (positiveScaleEmbedding c hc)) ↔ RealAdmissibleEncoding g r A B := by
  unfold RealAdmissibleEncoding
  simp only [Finset.card_map,realEncodingTests_scale_iff hc,
    finset_scale_forall_iff hc,show (2:ℝ)*(c*g)=c*(2*g) by ring,
    mul_le_mul_iff_right₀ hc,mul_lt_mul_iff_right₀ hc,mul_pos_iff_of_pos_left hc]

def natRealEmbedding : ℕ ↪ ℝ := ⟨Nat.cast,Nat.cast_injective⟩

private theorem nat_cast_mem_real_map (A : Finset ℕ) (n : ℕ) :
    (n:ℝ)∈A.map natRealEmbedding ↔ n∈A := by
  constructor
  · intro h
    obtain ⟨k,hk,hkn⟩ := Finset.mem_map.mp h
    have he : k=n := natRealEmbedding.injective hkn
    rwa [he] at hk
  · intro h
    exact Finset.mem_map.mpr ⟨n,h,rfl⟩

theorem realEncodedMember_nat_iff (g n : ℕ) (A B : Finset ℕ) :
    RealEncodedMember (g:ℝ) (A.map natRealEmbedding) (B.map natRealEmbedding) (n:ℝ)
      ↔ EncodedMember g A B n := by
  unfold RealEncodedMember EncodedMember
  simp only [Nat.cast_eq_zero,Nat.cast_le,Nat.cast_lt,nat_cast_mem_real_map]

private theorem finset_nat_real_forall_iff (A : Finset ℕ) (P : ℝ→Prop) :
    (∀ x∈A.map natRealEmbedding,P x) ↔ ∀ n∈A,P (n:ℝ) := by
  constructor
  · intro h n hn
    exact h n ((nat_cast_mem_real_map A n).mpr hn)
  · intro h x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hx
    exact h n hn

/-- Integer encodings have exactly the same membership and additive
tests in the homogeneous real region. Negative differences are not
truncated in the real model: the bounds ensure a>b at the only
tested differences. -/
theorem realEncodingTests_nat_iff (g : ℕ) (A B : Finset ℕ)
    (hA : A⊆Finset.Ioo g (2*g)) (hB : B⊆Finset.Icc 1 g) :
    RealEncodingTests (g:ℝ) (A.map natRealEmbedding) (B.map natRealEmbedding)
      ↔ EncodingTests g A B := by
  unfold RealEncodingTests EncodingTests
  simp only [finset_nat_real_forall_iff]
  have hAdd (b d : ℕ) : RealEncodedMember (g:ℝ) (A.map natRealEmbedding)
      (B.map natRealEmbedding) (↑b+ ↑d)↔EncodedMember g A B (b+d) := by
    rw [← Nat.cast_add,realEncodedMember_nat_iff]
  have hSub (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈B) :
      RealEncodedMember (g:ℝ) (A.map natRealEmbedding) (B.map natRealEmbedding)
        (↑a- ↑b)↔EncodedMember g A B (a-b) := by
    have h : b≤a := ((Finset.mem_Icc.mp (hB hb)).2).trans (Finset.mem_Ioo.mp (hA ha)).1.le
    rw [← Nat.cast_sub h,realEncodedMember_nat_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun b hb d hd=>(hAdd b d).mp (h₁ b hb d hd),
      fun a ha b hb he=>h₂ a ha b hb ((hSub a ha b hb).mpr he)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun b hb d hd=>(hAdd b d).mpr (h₁ b hb d hd),
      fun a ha b hb he=>h₂ a ha b hb ((hSub a ha b hb).mp he)⟩

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanOrderedCoordinates.lean =====
section
namespace CyrusianKaplan

open Finset Set

/-- The underlying finite set of a coordinate tuple. -/
def indexedFinset {r : ℕ} {α : Type*} [DecidableEq α] (f : Fin r→α) : Finset α :=
  Finset.univ.image f

theorem mem_indexedFinset_iff {r : ℕ} {α : Type*} [DecidableEq α] (f : Fin r→α) (x : α) :
    x∈indexedFinset f ↔ ∃ i,f i=x := by simp [indexedFinset]

theorem forall_indexedFinset_iff {r : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin r→α) (P : α→Prop) :
    (∀ x∈indexedFinset f,P x) ↔ ∀ i,P (f i) := by
  constructor
  · intro h i
    exact h _ ((mem_indexedFinset_iff f _).mpr ⟨i,rfl⟩)
  · intro h x hx
    obtain ⟨i,rfl⟩ := (mem_indexedFinset_iff f x).mp hx
    exact h i

theorem card_indexedFinset {r : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin r→α) (hf : StrictMono f) : (indexedFinset f).card=r := by
  unfold indexedFinset
  rw [Finset.card_image_of_injective _ hf.injective,Finset.card_univ,Fintype.card_fin]

/-- Finite sets of fixed size are identified with their unique
strictly increasing coordinate tuples, for either integers or reals. -/
def sortedCoordinateEquiv (r : ℕ) (α : Type*) [LinearOrder α] :
    {f : Fin r→α // StrictMono f} ≃ {A : Finset α // A.card=r} where
  toFun f := ⟨indexedFinset f.val,card_indexedFinset f.val f.property⟩
  invFun A := ⟨A.val.orderEmbOfFin A.property,(A.val.orderEmbOfFin A.property).strictMono⟩
  left_inv f := by
    apply Subtype.ext
    apply (StrictMono.range_inj
      (((indexedFinset f.val).orderEmbOfFin (card_indexedFinset f.val f.property)).strictMono)
      f.property).1
    rw [Finset.range_orderEmbOfFin]
    ext x
    exact mem_indexedFinset_iff f.val x
  right_inv A := by
    apply Subtype.ext
    exact Finset.image_orderEmbOfFin_univ A.val A.property

/-- Membership expressed directly by affine comparisons between
the tested value and coordinates: no enumeration of sample genera. -/
def RealTupleMember {r : ℕ} (g : ℝ) (a b : Fin r→ℝ) (x : ℝ) : Prop :=
  x=0 ∨ (x≤g ∧ ∃ i,b i=x) ∨ (g<x ∧ ∀ i,x≠a i)

theorem realTupleMember_iff {r : ℕ} (g : ℝ) (a b : Fin r→ℝ) (x : ℝ) :
    RealEncodedMember g (indexedFinset a) (indexedFinset b) x↔RealTupleMember g a b x := by
  unfold RealEncodedMember RealTupleMember
  simp only [mem_indexedFinset_iff,not_exists,ne_comm]

/-- The actual region has the written coordinate tests in fixed
dimension 2r. The comparisons may all be used as hyperplane
constraints without adding a nonhomogeneous intercept. -/
theorem real_admissibility_iff_ordered_tuple_tests {r : ℕ} (g : ℝ) (a b : Fin r→ℝ)
    (ha : StrictMono a) (hb : StrictMono b) :
    RealAdmissibleEncoding g r (indexedFinset a) (indexedFinset b) ↔
      (∀ i,g<a i ∧ a i<2*g) ∧
      (∀ i,0<b i ∧ b i≤g) ∧
      (∀ i j,RealTupleMember g a b (b i+b j)) ∧
      (∀ i j,¬RealTupleMember g a b (a i-b j)) := by
  unfold RealAdmissibleEncoding RealEncodingTests
  simp only [card_indexedFinset a ha,card_indexedFinset b hb,true_and,
    forall_indexedFinset_iff,realTupleMember_iff]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanStratumClosure.lean =====
section
namespace CyrusianKaplan

open Filter Set
open scoped Topology

/-- Equality indices and oriented negative indices of a sign
stratum. A positive sign is represented by negating its form. -/
def strictAffineStratum {E ι : Type*} (f : ι→E→ℝ) (I₀ Iminus : Set ι) : Set E :=
  {x | (∀ i∈I₀,f i x=0) ∧ (∀ i∈Iminus,f i x<0)}

def weakAffineStratum {E ι : Type*} (f : ι→E→ℝ) (I₀ Iminus : Set ι) : Set E :=
  {x | (∀ i∈I₀,f i x=0) ∧ (∀ i∈Iminus,f i x≤0)}

private theorem isClosed_weakAffineStratum {E ι : Type*} [TopologicalSpace E]
    (f : ι→E→ℝ) (I₀ Iminus : Set ι) (hf : ∀ i,Continuous (f i)) :
    IsClosed (weakAffineStratum f I₀ Iminus) := by
  have h :
      (⋂ i : I₀,{x : E | f i.val x=0}) ∩ (⋂ i : Iminus,{x : E | f i.val x≤0}) =
        weakAffineStratum f I₀ Iminus := by
    ext x
    change (_ ∧ _) ↔ (_ ∧ _)
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun ⟨a,b⟩=>⟨fun i hi=>a ⟨i,hi⟩,fun i hi=>b ⟨i,hi⟩⟩,
      fun ⟨a,b⟩=>⟨fun i=>a i.val i.property,fun i=>b i.val i.property⟩⟩
  rw [← h]
  exact (isClosed_iInter (fun i : I₀ => isClosed_eq (hf i.val) continuous_const)).inter
    (isClosed_iInter (fun i : Iminus => isClosed_le (hf i.val) continuous_const))

/-- For a nonempty strict sign stratum, replacing strict constraints
by weak constraints gives exactly its closure. The same interior
witness approximates a weak point by convex combinations, uniformly
over all the prescribed signs. -/
theorem closure_strictAffineStratum_eq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι→E→ℝ) (I₀ Iminus : Set ι) (hf : ∀ i,Continuous (f i))
    (hAff : ∀ (i : ι) (x y : E) (t : ℝ),
      f i ((1-t)•x+t•y)=(1-t)*f i x+t*f i y)
    (hN : (strictAffineStratum f I₀ Iminus).Nonempty) :
    closure (strictAffineStratum f I₀ Iminus)=weakAffineStratum f I₀ Iminus := by
  apply le_antisymm
  · apply closure_minimal _ (isClosed_weakAffineStratum f I₀ Iminus hf)
    intro x hx
    exact ⟨hx.1,fun i hi=>(hx.2 i hi).le⟩
  · intro x (hx : x∈weakAffineStratum f I₀ Iminus)
    obtain ⟨y,hy⟩ := hN
    let u (n : ℕ) : ℝ := 1/((n:ℝ)+1)
    let z (n : ℕ) : E := (1-u n)•x+u n•y
    have hU : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hOne : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hX : Tendsto (fun _ : ℕ=>x) atTop (𝓝 x) := tendsto_const_nhds
    have hY : Tendsto (fun _ : ℕ=>y) atTop (𝓝 y) := tendsto_const_nhds
    have hL : Tendsto z atTop (𝓝 x) := by
      simpa only [z,sub_zero,one_smul,zero_smul,add_zero] using
        (((hOne.sub hU).smul hX).add (hU.smul hY))
    apply mem_closure_of_tendsto hL
    apply Filter.Eventually.of_forall
    intro n
    have hP : 0<u n := by unfold u; positivity
    have hQ : 0≤1-u n := by
      apply sub_nonneg.mpr
      unfold u
      apply (div_le_one₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).mpr
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    change (∀ i∈I₀,f i (z n)=0) ∧ (∀ i∈Iminus,f i (z n)<0)
    refine ⟨?_,?_⟩
    · intro i hi
      change f i ((1-u n)•x+u n•y)=0
      rw [hAff,hx.1 i hi,hy.1 i hi,mul_zero,mul_zero,add_zero]
    · intro i hi
      change f i ((1-u n)•x+u n•y)<0
      rw [hAff]
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hQ (hx.2 i hi))
        (mul_neg_of_pos_of_neg hP (hy.2 i hi))

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanSignPartition.lean =====
section
namespace CyrusianKaplan

open Set

/-- The three possible signs of a real affine test, with all
boundaries represented by equality rather than rounding. -/
noncomputable def affineTestSign (x : ℝ) : Ordering := by
  classical
  exact if x < 0 then .lt else if x = 0 then .eq else .gt

theorem affineTestSign_eq_lt (x : ℝ) : affineTestSign x = .lt ↔ x < 0 := by
  classical
  unfold affineTestSign
  split_ifs <;> simp_all

theorem affineTestSign_eq_eq (x : ℝ) : affineTestSign x = .eq ↔ x = 0 := by
  classical
  by_cases h : x < 0
  · simp [affineTestSign, h, h.ne]
  · simp [affineTestSign, h]

theorem affineTestSign_eq_gt (x : ℝ) : affineTestSign x = .gt ↔ 0 < x := by
  classical
  by_cases h : x < 0
  · simp [affineTestSign, h, not_lt_of_ge h.le]
  · by_cases he : x = 0
    · simp [he, affineTestSign]
    · have hp : 0 < x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
      simp [affineTestSign, h, he, hp]

noncomputable def affineSignCode {E ι : Type*} (f : ι → E → ℝ) (x : E) : ι → Ordering :=
  fun i => affineTestSign (f i x)

def affineSignFibre {E ι : Type*} (f : ι → E → ℝ) (s : ι → Ordering) : Set E :=
  {x | affineSignCode f x = s}

theorem affineSignFibre_pairwiseDisjoint {E ι : Type*} (f : ι → E → ℝ) :
    Pairwise (fun s t => Disjoint (affineSignFibre f s) (affineSignFibre f t)) := by
  intro s t h
  apply Set.disjoint_left.mpr
  intro x (hx : affineSignCode f x = s) (hy : affineSignCode f x = t)
  exact h (hx.symm.trans hy)

/-- A predicate determined by finitely many signs is the exact
disjoint union of those sign fibres for which it has a witness. -/
theorem set_eq_iUnion_admissibleSignFibres {E ι : Type*} [Finite ι]
    (f : ι → E → ℝ) (P : Set E)
    (hP : ∀ ⦃x y⦄, affineSignCode f x = affineSignCode f y → (x ∈ P ↔ y ∈ P)) :
    P = ⋃ s : {s : ι → Ordering // ∃ x ∈ P, affineSignCode f x = s}, affineSignFibre f s.val := by
  ext x
  constructor
  · intro hx
    exact mem_iUnion.mpr ⟨⟨affineSignCode f x,⟨x,hx,rfl⟩⟩,rfl⟩
  · intro hx
    obtain ⟨⟨s,y,hy,hys⟩,hxs⟩ := mem_iUnion.mp hx
    exact (hP ((show affineSignCode f x = s from hxs).trans hys.symm)).mpr hy

/-- The sign fibres are exactly the oriented strict strata to which
the convex-combination closure theorem applies. -/
theorem affineSignFibre_eq_strictStratum {E ι : Type*}
    (f : ι → E → ℝ) (s : ι → Ordering) :
    affineSignFibre f s =
      strictAffineStratum (fun i x => if s i = .gt then -f i x else f i x)
        {i | s i = .eq} {i | s i ≠ .eq} := by
  classical
  ext x
  constructor
  · intro (h : affineSignCode f x = s)
    have hc (i : ι) : affineTestSign (f i x) = s i := congrFun h i
    refine ⟨?_,?_⟩
    · intro i (hi : s i = .eq)
      simpa [hi] using (affineTestSign_eq_eq _).mp ((hc i).trans hi)
    · intro i (hi : s i ≠ .eq)
      cases hsi : s i with
      | lt =>
        simpa [hsi] using (affineTestSign_eq_lt _).mp ((hc i).trans hsi)
      | eq => exact (hi hsi).elim
      | gt =>
        simpa [hsi,neg_lt_zero] using (affineTestSign_eq_gt _).mp ((hc i).trans hsi)
  · intro ⟨hEq,hNe⟩
    change affineSignCode f x = s
    funext i
    change affineTestSign (f i x) = s i
    cases hsi : s i with
    | lt =>
      apply (affineTestSign_eq_lt _).mpr
      simpa [hsi] using hNe i (by simp [hsi])
    | eq =>
      apply (affineTestSign_eq_eq _).mpr
      simpa [hsi] using hEq i hsi
    | gt =>
      apply (affineTestSign_eq_gt _).mpr
      simpa [hsi,neg_lt_zero] using hNe i (by simp [hsi])

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanTupleArrangement.lean =====
section
namespace CyrusianKaplan

open Set

abbrev TupleSpace (r : ℕ) := (Fin r → ℝ) × (Fin r → ℝ)

/-- Indices for the exact finite affine arrangement, including the
box, order, additive closure tests, and comparison baseline. -/
inductive TupleAffineTest (r : ℕ)
  | highLower (i : Fin r)
  | highUpper (i : Fin r)
  | lowLower (i : Fin r)
  | lowUpper (i : Fin r)
  | highOrder (i j : Fin r)
  | lowOrder (i j : Fin r)
  | sumCut (i j : Fin r)
  | sumLow (i j k : Fin r)
  | sumHigh (i j k : Fin r)
  | diffCut (i j : Fin r)
  | diffLow (i j k : Fin r)
  | diffHigh (i j k : Fin r)
  deriving DecidableEq, Fintype

def tupleAffineForm {r : ℕ} (g : ℝ) (i : TupleAffineTest r) (z : TupleSpace r) : ℝ :=
  match i with
  | .highLower i => g - z.1 i
  | .highUpper i => z.1 i - 2 * g
  | .lowLower i => -z.2 i
  | .lowUpper i => z.2 i - g
  | .highOrder i j => z.1 i - z.1 j
  | .lowOrder i j => z.2 i - z.2 j
  | .sumCut i j => z.2 i + z.2 j - g
  | .sumLow i j k => z.2 i + z.2 j - z.2 k
  | .sumHigh i j k => z.2 i + z.2 j - z.1 k
  | .diffCut i j => z.1 i - z.2 j - g
  | .diffLow i j k => z.1 i - z.2 j - z.2 k
  | .diffHigh i j k => z.1 i - z.2 j - z.1 k

theorem continuous_tupleAffineForm {r : ℕ} (g : ℝ) (i : TupleAffineTest r) :
    Continuous (tupleAffineForm g i) := by
  have hA (i : Fin r) : Continuous (fun z : TupleSpace r => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hB (i : Fin r) : Continuous (fun z : TupleSpace r => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  cases i <;> unfold tupleAffineForm
  all_goals fun_prop (disch := first | apply hA | apply hB)

private theorem fst_tuple_smul {r : ℕ} (k : ℝ) (z : TupleSpace r) (i : Fin r) :
    (k • z).1 i = k*z.1 i := rfl

private theorem snd_tuple_smul {r : ℕ} (k : ℝ) (z : TupleSpace r) (i : Fin r) :
    (k • z).2 i = k*z.2 i := rfl

theorem tupleAffineForm_combination {r : ℕ} (g : ℝ) (i : TupleAffineTest r)
    (x y : TupleSpace r) (t : ℝ) :
    tupleAffineForm g i ((1-t) • x + t • y) =
      (1-t) * tupleAffineForm g i x + t * tupleAffineForm g i y := by
  cases i <;> simp only [tupleAffineForm,Prod.fst_add,Prod.snd_add,
    fst_tuple_smul,snd_tuple_smul,Pi.add_apply] <;> ring

theorem tupleAffineForm_scale {r : ℕ} (g c : ℝ) (i : TupleAffineTest r)
    (x : TupleSpace r) :
    tupleAffineForm (c*g) i (c • x) = c * tupleAffineForm g i x := by
  cases i <;> simp only [tupleAffineForm,fst_tuple_smul,snd_tuple_smul] <;> ring

/-- Ordered coordinate version of the region whose lattice points
are counted. No integrality condition is built into its sign fibres. -/
def admissibleTupleRegion (r : ℕ) (g : ℝ) : Set (TupleSpace r) :=
  {z | StrictMono z.1 ∧ StrictMono z.2 ∧
    RealAdmissibleEncoding g r (indexedFinset z.1) (indexedFinset z.2)}

private theorem tupleMember_pos_iff {r : ℕ} (g : ℝ) (a b : Fin r → ℝ) (u : ℝ)
    (hu : 0 < u) :
    RealTupleMember g a b u ↔
      ((¬ 0 < u-g) ∧ ∃ k, u-b k=0) ∨ (0 < u-g ∧ ∀ k, u-a k≠0) := by
  unfold RealTupleMember
  simp only [hu.ne',false_or,not_lt,sub_pos,sub_eq_zero]
  constructor
  · rintro (⟨h,k,hk⟩ | h)
    · exact Or.inl ⟨h,k,hk.symm⟩
    · exact Or.inr ⟨h.1,fun k h0 => h.2 k (sub_eq_zero.mp h0)⟩
  · rintro (⟨h,k,hk⟩ | h)
    · exact Or.inl ⟨h,k,hk.symm⟩
    · exact Or.inr ⟨h.1,fun k h0 => h.2 k (sub_eq_zero.mpr h0)⟩

private theorem tupleForm_eq_iff {r : ℕ} {g : ℝ} {x y : TupleSpace r}
    (hs : affineSignCode (tupleAffineForm g) x = affineSignCode (tupleAffineForm g) y)
    (i : TupleAffineTest r) :
    tupleAffineForm g i x=0 ↔ tupleAffineForm g i y=0 := by
  rw [← affineTestSign_eq_eq,← affineTestSign_eq_eq]
  exact iff_of_eq (congrArg (fun q : Ordering => q = .eq) (congrFun hs i))

private theorem tupleForm_lt_iff {r : ℕ} {g : ℝ} {x y : TupleSpace r}
    (hs : affineSignCode (tupleAffineForm g) x = affineSignCode (tupleAffineForm g) y)
    (i : TupleAffineTest r) :
    tupleAffineForm g i x<0 ↔ tupleAffineForm g i y<0 := by
  rw [← affineTestSign_eq_lt,← affineTestSign_eq_lt]
  exact iff_of_eq (congrArg (fun q : Ordering => q = .lt) (congrFun hs i))

private theorem tupleForm_gt_iff {r : ℕ} {g : ℝ} {x y : TupleSpace r}
    (hs : affineSignCode (tupleAffineForm g) x = affineSignCode (tupleAffineForm g) y)
    (i : TupleAffineTest r) :
    0<tupleAffineForm g i x ↔ 0<tupleAffineForm g i y := by
  rw [← affineTestSign_eq_gt,← affineTestSign_eq_gt]
  exact iff_of_eq (congrArg (fun q : Ordering => q = .gt) (congrFun hs i))

theorem admissibleTupleRegion_sign_invariant {r : ℕ} (g : ℝ) {x y : TupleSpace r}
    (hs : affineSignCode (tupleAffineForm g) x = affineSignCode (tupleAffineForm g) y) :
    x ∈ admissibleTupleRegion r g ↔ y ∈ admissibleTupleRegion r g := by
  suffices hdir : ∀ {u v : TupleSpace r},
      affineSignCode (tupleAffineForm g) u = affineSignCode (tupleAffineForm g) v →
        u ∈ admissibleTupleRegion r g → v ∈ admissibleTupleRegion r g by
    exact ⟨hdir hs,hdir hs.symm⟩
  intro u v huv ⟨hAo,hBo,hReg⟩
  have hAord : StrictMono v.1 := fun i j hij => sub_neg.mp
    ((tupleForm_lt_iff huv (.highOrder i j)).mp (sub_neg.mpr (hAo hij)))
  have hBord : StrictMono v.2 := fun i j hij => sub_neg.mp
    ((tupleForm_lt_iff huv (.lowOrder i j)).mp (sub_neg.mpr (hBo hij)))
  obtain ⟨hA,hB,hSum,hDiff⟩ :=
    (real_admissibility_iff_ordered_tuple_tests g u.1 u.2 hAo hBo).mp hReg
  have hA' (i : Fin r) : g<v.1 i ∧ v.1 i<2*g :=
    ⟨sub_neg.mp ((tupleForm_lt_iff huv (.highLower i)).mp (sub_neg.mpr (hA i).1)),
      sub_neg.mp ((tupleForm_lt_iff huv (.highUpper i)).mp (sub_neg.mpr (hA i).2))⟩
  have hB' (i : Fin r) : 0<v.2 i ∧ v.2 i≤g :=
    ⟨neg_lt_zero.mp ((tupleForm_lt_iff huv (.lowLower i)).mp (neg_lt_zero.mpr (hB i).1)),
      sub_nonpos.mp (not_lt.mp (fun h =>
        not_lt_of_ge (sub_nonpos.mpr (hB i).2) ((tupleForm_gt_iff huv (.lowUpper i)).mpr h)))⟩
  refine ⟨hAord,hBord,(real_admissibility_iff_ordered_tuple_tests g v.1 v.2 hAord hBord).mpr
    ⟨hA',hB',?_,?_⟩⟩
  · intro i j
    have h := hSum i j
    rw [tupleMember_pos_iff _ _ _ _ (add_pos (hB i).1 (hB j).1)] at h
    rw [tupleMember_pos_iff _ _ _ _ (add_pos (hB' i).1 (hB' j).1)]
    rcases h with h | h
    · obtain ⟨hCut,k,hk⟩ := h
      exact Or.inl ⟨fun hc => hCut ((tupleForm_gt_iff huv (.sumCut i j)).mpr hc),
        k,(tupleForm_eq_iff huv (.sumLow i j k)).mp hk⟩
    · exact Or.inr ⟨(tupleForm_gt_iff huv (.sumCut i j)).mp h.1,fun k hk =>
        h.2 k ((tupleForm_eq_iff huv (.sumHigh i j k)).mpr hk)⟩
  · intro i j hj
    apply hDiff i j
    rw [tupleMember_pos_iff _ _ _ _ (sub_pos.mpr ((hB j).2.trans_lt (hA i).1))]
    rw [tupleMember_pos_iff _ _ _ _ (sub_pos.mpr ((hB' j).2.trans_lt (hA' i).1))] at hj
    rcases hj with h | h
    · obtain ⟨hCut,k,hk⟩ := h
      exact Or.inl ⟨fun hc => hCut ((tupleForm_gt_iff huv (.diffCut i j)).mp hc),
        k,(tupleForm_eq_iff huv (.diffLow i j k)).mpr hk⟩
    · exact Or.inr ⟨(tupleForm_gt_iff huv (.diffCut i j)).mpr h.1,fun k hk =>
        h.2 k ((tupleForm_eq_iff huv (.diffHigh i j k)).mp hk)⟩

theorem admissibleTupleRegion_eq_sign_union (r : ℕ) (g : ℝ) :
    admissibleTupleRegion r g =
      ⋃ s : {s : TupleAffineTest r → Ordering //
        ∃ x ∈ admissibleTupleRegion r g, affineSignCode (tupleAffineForm g) x = s},
        affineSignFibre (tupleAffineForm g) s.val :=
  set_eq_iUnion_admissibleSignFibres _ _ (fun _ _ => admissibleTupleRegion_sign_invariant g)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRelativeInterior.lean =====
section
namespace CyrusianKaplan

open AffineSubspace Filter Set
open scoped Topology

/-- The finite sign strata in the ordinarization argument are
exactly the relative interiors of their weak closures. A zero
of an oriented strict constraint is not relatively interior:
extrapolate away from any actual strict point. -/
theorem intrinsicInterior_weakAffineStratum_eq {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (f : ι → E →ᵃ[ℝ] ℝ) (I₀ Iminus : Set ι)
    (hf : ∀ i, Continuous (f i))
    (hn : (strictAffineStratum (fun i => f i) I₀ Iminus).Nonempty) :
    intrinsicInterior ℝ (weakAffineStratum (fun i => f i) I₀ Iminus) =
      strictAffineStratum (fun i => f i) I₀ Iminus := by
  let W := weakAffineStratum (fun i => f i) I₀ Iminus
  let Q := affineSpan ℝ W
  have hEq (i : ι) (hi : i ∈ I₀) (x : Q) : f i x.val = 0 := by
    let H := (affineSpan ℝ ({0} : Set ℝ)).comap (f i)
    have hH : Q ≤ H := by
      apply affineSpan_le.mpr
      intro z (hz : z ∈ W)
      apply AffineSubspace.mem_comap.mpr
      exact (mem_affineSpan_singleton ℝ ℝ).mpr (hz.1 i hi)
    exact (mem_affineSpan_singleton ℝ ℝ).mp (AffineSubspace.mem_comap.mp (hH x.property))
  have hOpen : IsOpen (⋂ i : Iminus, {x : Q | f i.val x.val < 0}) :=
    isOpen_iInter_of_finite (fun i : Iminus =>
      isOpen_lt ((hf i.val).comp continuous_subtype_val) continuous_const)
  apply le_antisymm
  · intro x hx
    obtain ⟨z,hz,hzx⟩ := mem_intrinsicInterior.mp hx
    subst x
    have hZW : z ∈ (Subtype.val ⁻¹' W : Set Q) :=
      interior_subset (show z ∈ interior (Subtype.val ⁻¹' W : Set Q) from hz)
    have hZ : z.val ∈ W := hZW
    refine ⟨hZ.1,?_⟩
    intro i hi
    have hzLe := hZ.2 i hi
    by_contra! hNot
    have hzEq : f i z.val = 0 := le_antisymm hzLe hNot
    obtain ⟨y,hy⟩ := hn
    have hyW : y ∈ W := ⟨hy.1,fun j hj => (hy.2 j hj).le⟩
    let u (n : ℕ) : ℝ := -(1 / ((n : ℝ) + 1))
    let q (n : ℕ) : Q :=
      ⟨AffineMap.lineMap z.val y (u n),
        AffineMap.lineMap_mem _ z.property (subset_affineSpan ℝ W hyW)⟩
    have hu : Tendsto u atTop (𝓝 0) := by
      have hu₀ : Tendsto (fun n : ℕ => (1:ℝ) / ((n:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [u,neg_zero] using hu₀.neg
    have hq : Tendsto q atTop (𝓝 z) := by
      apply tendsto_subtype_rng.mpr
      have hc : Continuous (AffineMap.lineMap z.val y : ℝ →ᵃ[ℝ] E) :=
        AffineMap.lineMap_continuous
      change Tendsto ((AffineMap.lineMap z.val y) ∘ u) atTop (𝓝 z.val)
      have hlim := (hc.tendsto (0:ℝ)).comp hu
      rwa [AffineMap.lineMap_apply_zero] at hlim
    have hm : ∀ᶠ n in atTop, (q n).val ∈ W :=
      hq.eventually (mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨n,hnW⟩ := hm.exists
    have hUn : u n < 0 := by
      unfold u
      exact neg_lt_zero.mpr (by positivity)
    have hPos : 0 < f i (q n).val := by
      change 0 < f i (AffineMap.lineMap z.val y (u n))
      rw [(f i).apply_lineMap,AffineMap.lineMap_apply_ring,hzEq,mul_zero,zero_add]
      exact mul_pos_of_neg_of_neg hUn (hy.2 i hi)
    exact (not_lt_of_ge (hnW.2 i hi)) hPos
  · intro x (hx : x ∈ strictAffineStratum (fun i => f i) I₀ Iminus)
    have hxW : x ∈ W := ⟨hx.1,fun i hi => (hx.2 i hi).le⟩
    let z : Q := ⟨x,subset_affineSpan ℝ W hxW⟩
    refine mem_intrinsicInterior.mpr ⟨z,?_,rfl⟩
    have hs : (⋂ i : Iminus, {x : Q | f i.val x.val < 0}) ⊆
        (Subtype.val ⁻¹' W : Set Q) := by
      intro y hy
      change y.val ∈ W
      exact ⟨fun i hi => hEq i hi y,fun i hi =>
        ((mem_iInter.mp hy) ⟨i,hi⟩ : f i y.val < 0).le⟩
    have hm : z ∈ (⋂ i : Iminus, {x : Q | f i.val x.val < 0}) :=
      mem_iInter.mpr (fun i : Iminus => hx.2 i.val i.property)
    exact interior_maximal hs hOpen hm

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanTuplePolyhedra.lean =====
section
namespace CyrusianKaplan

open Set

def highAffine {r : ℕ} (i : Fin r) : TupleSpace r →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))).toAffineMap

def lowAffine {r : ℕ} (i : Fin r) : TupleSpace r →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.snd ℝ (Fin r → ℝ) (Fin r → ℝ))).toAffineMap

def tupleAffineMap {r : ℕ} (g : ℝ) (i : TupleAffineTest r) :
    TupleSpace r →ᵃ[ℝ] ℝ :=
  let c := AffineMap.const ℝ (TupleSpace r) g
  match i with
  | .highLower i => c - highAffine i
  | .highUpper i => highAffine i - AffineMap.const ℝ (TupleSpace r) (2*g)
  | .lowLower i => -lowAffine i
  | .lowUpper i => lowAffine i - c
  | .highOrder i j => highAffine i - highAffine j
  | .lowOrder i j => lowAffine i - lowAffine j
  | .sumCut i j => lowAffine i + lowAffine j - c
  | .sumLow i j k => lowAffine i + lowAffine j - lowAffine k
  | .sumHigh i j k => lowAffine i + lowAffine j - highAffine k
  | .diffCut i j => highAffine i - lowAffine j - c
  | .diffLow i j k => highAffine i - lowAffine j - lowAffine k
  | .diffHigh i j k => highAffine i - lowAffine j - highAffine k

theorem tupleAffineMap_apply {r : ℕ} (g : ℝ) (i : TupleAffineTest r) (z : TupleSpace r) :
    tupleAffineMap g i z = tupleAffineForm g i z := by
  cases i <;> rfl

def orientedTupleAffineMap {r : ℕ} (g : ℝ) (s : TupleAffineTest r → Ordering)
    (i : TupleAffineTest r) : TupleSpace r →ᵃ[ℝ] ℝ :=
  if s i = .gt then -tupleAffineMap g i else tupleAffineMap g i

theorem orientedTupleAffineMap_apply {r : ℕ} (g : ℝ) (s : TupleAffineTest r → Ordering)
    (i : TupleAffineTest r) (z : TupleSpace r) :
    orientedTupleAffineMap g s i z =
      if s i = .gt then -tupleAffineForm g i z else tupleAffineForm g i z := by
  unfold orientedTupleAffineMap
  split_ifs
  · change -tupleAffineMap g i z = -tupleAffineForm g i z
    rw [tupleAffineMap_apply]
  · exact tupleAffineMap_apply g i z

def weakTupleSignPolyhedron {r : ℕ} (g : ℝ) (s : TupleAffineTest r → Ordering) :
    Set (TupleSpace r) :=
  weakAffineStratum (fun i => orientedTupleAffineMap g s i)
    {i | s i = .eq} {i | s i ≠ .eq}

private theorem exact_tupleSignFibre {r : ℕ} (g : ℝ) (s : TupleAffineTest r → Ordering) :
    affineSignFibre (tupleAffineForm g) s =
      strictAffineStratum (fun i => orientedTupleAffineMap g s i)
        {i | s i = .eq} {i | s i ≠ .eq} := by
  rw [affineSignFibre_eq_strictStratum]
  congr 1
  funext i z
  exact (orientedTupleAffineMap_apply g s i z).symm

private theorem continuous_orientedTupleAffineMap {r : ℕ} (g : ℝ)
    (s : TupleAffineTest r → Ordering) (i : TupleAffineTest r) :
    Continuous (orientedTupleAffineMap g s i) := by
  by_cases hi : s i = .gt
  · have h : (fun z => orientedTupleAffineMap g s i z) =
      fun z => -tupleAffineForm g i z := funext fun z => by
        rw [orientedTupleAffineMap_apply,if_pos hi]
    change Continuous (fun z => orientedTupleAffineMap g s i z)
    rw [h]
    exact (continuous_tupleAffineForm g i).neg
  · have h : (fun z => orientedTupleAffineMap g s i z) =
      tupleAffineForm g i := funext fun z => by
        rw [orientedTupleAffineMap_apply,if_neg hi]
    change Continuous (fun z => orientedTupleAffineMap g s i z)
    rw [h]
    exact continuous_tupleAffineForm g i

/-- Each nonempty sign fibre of the actual arrangement is the
relative interior of its closed weakification, as used before the
open lattice-point enumeration step. -/
theorem tupleSignFibre_eq_intrinsicInterior {r : ℕ} (g : ℝ)
    (s : TupleAffineTest r → Ordering)
    (h : (affineSignFibre (tupleAffineForm g) s).Nonempty) :
    affineSignFibre (tupleAffineForm g) s =
      intrinsicInterior ℝ (weakTupleSignPolyhedron g s) := by
  rw [exact_tupleSignFibre g s] at h ⊢
  exact (intrinsicInterior_weakAffineStratum_eq
    (fun i => orientedTupleAffineMap g s i) {i | s i = .eq} {i | s i ≠ .eq}
    (continuous_orientedTupleAffineMap g s) h).symm


/-- The weak polyhedron is exactly the closure of the nonempty
sign fibre, not merely a closed superset. -/
theorem closure_tupleSignFibre_eq {r : ℕ} (g : ℝ)
    (s : TupleAffineTest r → Ordering)
    (h : (affineSignFibre (tupleAffineForm g) s).Nonempty) :
    closure (affineSignFibre (tupleAffineForm g) s) = weakTupleSignPolyhedron g s := by
  rw [exact_tupleSignFibre g s] at h ⊢
  apply closure_strictAffineStratum_eq _ _ _ (continuous_orientedTupleAffineMap g s) _ h
  intro i x y t
  rw [← AffineMap.lineMap_apply_module,(orientedTupleAffineMap g s i).apply_lineMap,
    AffineMap.lineMap_apply_ring]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanCompactStrata.lean =====
section
namespace CyrusianKaplan

open Set

/-- Every admissible weak sign region is compact: the entire
strict fibre lies in the closed genus box, and weakification
is exactly its closure. This verifies the boundedness needed
before trying to count lattice points in the strata. -/
theorem isCompact_admissibleWeakSignRegion {r : ℕ} (g : ℝ)
    (s : TupleAffineTest r → Ordering)
    (x : TupleSpace r) (hx : x ∈ admissibleTupleRegion r g)
    (hs : affineSignCode (tupleAffineForm g) x = s) :
    IsCompact (weakTupleSignPolyhedron g s) := by
  let A : Set (Fin r → ℝ) := Set.univ.pi (fun _ => Icc g (2*g))
  let B : Set (Fin r → ℝ) := Set.univ.pi (fun _ => Icc 0 g)
  have hA : IsCompact A := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hBox : IsCompact (A ×ˢ B) := hA.prod hB
  have hSub : affineSignFibre (tupleAffineForm g) s ⊆ A ×ˢ B := by
    intro y (hy : affineSignCode (tupleAffineForm g) y = s)
    have hyReg := (admissibleTupleRegion_sign_invariant g (hs.trans hy.symm)).mp hx
    obtain ⟨ha,hb,hR⟩ := hyReg
    obtain ⟨hHigh,hLow,_,_⟩ :=
      (real_admissibility_iff_ordered_tuple_tests g y.1 y.2 ha hb).mp hR
    exact ⟨fun i _ => ⟨(hHigh i).1.le,(hHigh i).2.le⟩,
      fun i _ => ⟨(hLow i).1.le,(hLow i).2⟩⟩
  rw [← closure_tupleSignFibre_eq g s ⟨x,hs⟩]
  exact hBox.of_isClosed_subset isClosed_closure (closure_minimal hSub hBox.isClosed)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanPolyhedronVertices.lean =====
section
namespace CyrusianKaplan

open Filter Set
open scoped Topology

def finiteAffinePolyhedron {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ι → E →ᵃ[ℝ] ℝ) (c : ι → ℝ) : Set E :=
  {x | ∀ i, f i x≤c i}

/-- A vertex is determined by the equalities of its active rows.
Otherwise the line through any second solution moves in both
directions inside the polyhedron for sufficiently small steps. -/
theorem extremePoint_eq_of_agreeing_active_rows {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (f : ι → E →ᵃ[ℝ] ℝ) (c : ι → ℝ) (hf : ∀ i,Continuous (f i))
    {x y : E} (hx : x ∈ (finiteAffinePolyhedron f c).extremePoints ℝ)
    (hy : ∀ i,f i x=c i → f i y=c i) : y=x := by
  let z : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hCont : Continuous z := AffineMap.lineMap_continuous
  have hIn : ∀ᶠ t : ℝ in 𝓝 0, z t ∈ finiteAffinePolyhedron f c := by
    refine eventually_all.mpr (fun i => ?_)
    by_cases ha : f i x=c i
    · apply Filter.Eventually.of_forall
      intro t
      have ht : f i (z t)=c i := by
        change f i (AffineMap.lineMap x y t)=c i
        rw [(f i).apply_lineMap,ha,hy i ha,AffineMap.lineMap_same_apply]
      exact ht.le
    · have hlt : f i x<c i := lt_of_le_of_ne (hx.1 i) ha
      have hC : Continuous (fun t => f i (z t)) := (hf i).comp hCont
      have hz : f i (z 0)=f i x := by simp [z]
      exact (hC.continuousAt.eventually_lt continuousAt_const (by simpa only [hz] using hlt)).mono
        (fun _ h => h.le)
  have hNeg : ∀ᶠ t : ℝ in 𝓝 0, z (-t) ∈ finiteAffinePolyhedron f c := by
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg (G:=ℝ)).tendsto (0:ℝ)
    exact hn.eventually hIn
  have hNear : ∀ᶠ t : ℝ in 𝓝[Ioi 0] (0:ℝ),
      (z t ∈ finiteAffinePolyhedron f c ∧ z (-t) ∈ finiteAffinePolyhedron f c) ∧ t ∈ Ioi 0 :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hIn.and hNeg)).and
      self_mem_nhdsWithin
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := hNear.exists
  have htP : 0<t := ht
  have hSegment : x ∈ openSegment ℝ (z t) (z (-t)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    unfold z
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
    module
  have he := hx.2 h₁ h₂ hSegment
  change AffineMap.lineMap x y t=x at he
  rw [AffineMap.lineMap_apply_module'] at he
  have he' : t • (y-x)+x=0+x := by simpa only [zero_add] using he
  have hZero : t • (y-x)=0 := add_right_cancel he'
  exact sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_left htP.ne')

/-- A finite list of inequalities has only finitely many extreme
points, since different vertices must have different active sets. -/
theorem finite_extremePoints_finiteAffinePolyhedron {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (f : ι → E →ᵃ[ℝ] ℝ) (c : ι → ℝ) (hf : ∀ i,Continuous (f i)) :
    (finiteAffinePolyhedron f c).extremePoints ℝ |>.Finite := by
  classical
  let active (x : ↥((finiteAffinePolyhedron f c).extremePoints ℝ)) (i : ι) : Bool :=
    decide (f i x.val=c i)
  have hInj : Function.Injective active := by
    intro x y h
    apply Subtype.ext
    symm
    apply extremePoint_eq_of_agreeing_active_rows f c hf x.property
    intro i hi
    have hEq := congrFun h i
    change decide (f i x.val=c i)=decide (f i y.val=c i) at hEq
    exact of_decide_eq_true (hEq.symm.trans (decide_eq_true hi))
  have : Finite ↥((finiteAffinePolyhedron f c).extremePoints ℝ) :=
    Finite.of_injective active hInj
  exact Set.toFinite _

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRationalSignPolytope.lean =====
section
namespace CyrusianKaplan

open Set

def signWeakConstraint {r : ℕ} (g : ℝ) (s : TupleAffineTest r → Ordering)
    (i : TupleAffineTest r × Bool) : TupleSpace r →ᵃ[ℝ] ℝ :=
  if s i.1 = .gt ∨ (s i.1 = .eq ∧ i.2 = true)
    then -tupleAffineMap g i.1 else tupleAffineMap g i.1

theorem signWeakConstraint_apply {r : ℕ} (g : ℝ) (s : TupleAffineTest r → Ordering)
    (i : TupleAffineTest r × Bool) (z : TupleSpace r) :
    signWeakConstraint g s i z =
      if s i.1 = .gt ∨ (s i.1 = .eq ∧ i.2 = true)
        then -tupleAffineForm g i.1 z else tupleAffineForm g i.1 z := by
  unfold signWeakConstraint
  split_ifs
  · change -tupleAffineMap g i.1 z = -tupleAffineForm g i.1 z
    rw [tupleAffineMap_apply]
  · exact tupleAffineMap_apply g i.1 z

theorem weak_sign_eq_finiteAffinePolyhedron {r : ℕ} (g : ℝ)
    (s : TupleAffineTest r → Ordering) :
    weakTupleSignPolyhedron g s =
      finiteAffinePolyhedron (signWeakConstraint g s) (fun _ => 0) := by
  ext z
  change
    ((∀ i, s i=.eq → orientedTupleAffineMap g s i z=0) ∧
      (∀ i, s i≠.eq → orientedTupleAffineMap g s i z≤0)) ↔
      ∀ i,signWeakConstraint g s i z≤0
  constructor
  · intro ⟨hE,hS⟩ ⟨i,b⟩
    rw [signWeakConstraint_apply]
    by_cases he : s i=.eq
    · have h := hE i he
      rw [orientedTupleAffineMap_apply] at h
      simp [he] at h
      simp [h]
    · have h := hS i he
      rw [orientedTupleAffineMap_apply] at h
      simpa [he] using h
  · intro h
    constructor
    · intro i hi
      have h₁ := h (i,false)
      have h₂ := h (i,true)
      rw [signWeakConstraint_apply] at h₁ h₂
      rw [orientedTupleAffineMap_apply]
      simp [hi] at h₁ h₂ ⊢
      exact le_antisymm h₁ h₂
    · intro i hi
      have h₁ := h (i,false)
      rw [signWeakConstraint_apply] at h₁
      rw [orientedTupleAffineMap_apply]
      simpa [hi] using h₁

theorem continuous_signWeakConstraint {r : ℕ} (g : ℝ)
    (s : TupleAffineTest r → Ordering) (i : TupleAffineTest r × Bool) :
    Continuous (signWeakConstraint g s i) := by
  by_cases h : s i.1 = .gt ∨ (s i.1 = .eq ∧ i.2 = true)
  · have he : (fun z => signWeakConstraint g s i z) = fun z => -tupleAffineForm g i.1 z :=
      funext fun z => by simp [signWeakConstraint_apply,h]
    change Continuous (fun z => signWeakConstraint g s i z)
    rw [he]
    exact (continuous_tupleAffineForm g i.1).neg
  · have he : (fun z => signWeakConstraint g s i z) = tupleAffineForm g i.1 :=
      funext fun z => by simp [signWeakConstraint_apply,h]
    change Continuous (fun z => signWeakConstraint g s i z)
    rw [he]
    exact continuous_tupleAffineForm g i.1

private theorem tuple_row_commutes_with_rat_retraction {r : ℕ} (L : ℝ →ₗ[ℚ] ℚ)
    (hL : ∀ a : ℚ,L (a:ℝ)=a) (i : TupleAffineTest r) (z : TupleSpace r) :
    (L (tupleAffineForm 1 i z):ℝ) =
      tupleAffineForm 1 i (fun j => (L (z.1 j):ℝ),fun j => (L (z.2 j):ℝ)) := by
  have hOne : L (1:ℝ)=(1:ℚ) := by simpa using hL 1
  have hTwo : L (2:ℝ)=(2:ℚ) := by simpa using hL 2
  cases i <;> simp [tupleAffineForm,map_add,map_sub,map_neg,hOne,hTwo]

/-- Every vertex of the actual compact weak-sign cell at genus one
has rational coordinates. The active rows determine the point;
a scalar rational-linear retraction preserves those exact equalities. -/
theorem actual_weak_sign_extreme_point_rational {r : ℕ}
    (s : TupleAffineTest r → Ordering) {z : TupleSpace r}
    (hz : z∈(weakTupleSignPolyhedron 1 s).extremePoints ℝ) :
    ∃ a b : Fin r → ℚ,(fun i => (a i:ℝ),fun i => (b i:ℝ))=z := by
  let c : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  have hc : Function.Injective c := (algebraMap ℚ ℝ).injective
  obtain ⟨L,h⟩ := c.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hc)
  have hL (a : ℚ) : L (a:ℝ)=a := congrArg (fun f : ℚ →ₗ[ℚ] ℚ => f a) h
  rw [weak_sign_eq_finiteAffinePolyhedron] at hz
  refine ⟨fun i => L (z.1 i),fun i => L (z.2 i),?_⟩
  apply extremePoint_eq_of_agreeing_active_rows _ _ (continuous_signWeakConstraint 1 s) hz
  intro i hi
  have hI := tuple_row_commutes_with_rat_retraction L hL i.1 z
  rw [signWeakConstraint_apply] at hi ⊢
  split_ifs with hs
  · rw [if_pos hs,neg_eq_zero] at hi
    rw [← hI,hi,map_zero,Rat.cast_zero,neg_zero]
  · rw [if_neg hs] at hi
    rw [← hI,hi,map_zero,Rat.cast_zero]

/-- The compact weak sign cell is the convex hull of a finite
set of rational vertices. This is the precise rational-polytope
input for an eventual triangulation theorem. -/
theorem actual_weak_sign_is_rational_convexHull {r : ℕ}
    (s : TupleAffineTest r → Ordering) (z : TupleSpace r)
    (hz : z ∈ admissibleTupleRegion r 1)
    (hs : affineSignCode (tupleAffineForm 1) z=s) :
    ∃ T : Finset (TupleSpace r), weakTupleSignPolyhedron 1 s=convexHull ℝ (T:Set (TupleSpace r)) ∧
      ∀ x∈T, ∃ a b : Fin r → ℚ,(fun i => (a i:ℝ),fun i => (b i:ℝ))=x := by
  classical
  let W := weakTupleSignPolyhedron 1 s
  have hC : IsCompact W := isCompact_admissibleWeakSignRegion 1 s z hz hs
  have hV : (W.extremePoints ℝ).Finite := by
    unfold W
    rw [weak_sign_eq_finiteAffinePolyhedron]
    exact finite_extremePoints_finiteAffinePolyhedron _ _ (continuous_signWeakConstraint 1 s)
  have hConv : Convex ℝ W := by
    have he : W=⋂ i, (signWeakConstraint 1 s i) ⁻¹' (Iic (0:ℝ)) := by
      unfold W
      rw [weak_sign_eq_finiteAffinePolyhedron]
      ext x
      simp [finiteAffinePolyhedron]
    rw [he]
    exact convex_iInter (fun i => (convex_Iic (0:ℝ)).affine_preimage _)
  have hHull : convexHull ℝ (W.extremePoints ℝ)=W := by
    have hK := closure_convexHull_extremePoints hC hConv
    rwa [(hV.isClosed_convexHull ℝ).closure_eq] at hK
  refine ⟨hV.toFinset,?_,?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact hHull.symm
  · intro x hx
    exact actual_weak_sign_extreme_point_rational s (hV.mem_toFinset.mp hx)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRationalVertices.lean =====
section
namespace CyrusianKaplan

open Set
open scoped BigOperators

/-- A real solution to a system with rational coefficients gives
a rational solution by applying a rational-linear retraction of
the coefficient field coordinate by coordinate. This is used
only for existence, not as a numerical solver. -/
theorem exists_rational_solution_from_real {ι η : Type*} [Fintype η]
    (A : ι → η → ℚ) (b : ι → ℚ) (x : η → ℝ)
    (hx : ∀ i,(∑ j,(A i j:ℝ)*x j)=(b i:ℝ)) :
    ∃ q : η → ℚ, ∀ i,(∑ j,A i j*q j)=b i := by
  let cast : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  have hinj : Function.Injective cast := (algebraMap ℚ ℝ).injective
  obtain ⟨L,hL⟩ := cast.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hLfix (a : ℚ) : L (a:ℝ)=a := by
    have h := congrArg (fun f : ℚ →ₗ[ℚ] ℚ => f a) hL
    exact h
  have hTerm (a : ℚ) (z : ℝ) : L ((a:ℝ)*z)=a*L z := by
    change L ((algebraMap ℚ ℝ a)*z)=a*L z
    rw [← Algebra.smul_def,L.map_smul]
    rfl
  refine ⟨fun j => L (x j),fun i => ?_⟩
  have h := congrArg (fun y : ℝ => L y) (hx i)
  change L (∑ j,(A i j:ℝ)*x j)=L (b i:ℝ) at h
  rw [map_sum,hLfix] at h
  simp_rw [hTerm] at h
  exact h

/-- Every extreme point of a polyhedron defined by rational
affine rows has rational coordinates. Combined with finite
active sets, this removes the arbitrary-real-vertex issue
from the compact sign regions. -/
theorem finiteAffinePolyhedron_extreme_point_is_rational {d : ℕ} {ι : Type*}
    [Finite ι] (A : ι → Fin d → ℚ) (b c : ι → ℚ)
    (f : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hf : ∀ i,Continuous (f i))
    (rep : ∀ i z,f i z=(∑ j,(A i j:ℝ)*z j)+(b i:ℝ))
    (x : Fin d → ℝ)
    (hx : x ∈ (finiteAffinePolyhedron f (fun i => (c i:ℝ))).extremePoints ℝ) :
    ∃ q : Fin d → ℚ,(fun j => (q j:ℝ))=x := by
  let I := {i : ι // f i x=(c i:ℝ)}
  let a (i : I) := A i.val
  let t (i : I) := c i.val-b i.val
  have hSys (i : I) : (∑ j,(a i j:ℝ)*x j)=(t i:ℝ) := by
    have h := i.property
    rw [rep] at h
    change (∑ j,(A i.val j:ℝ)*x j)=((c i.val-b i.val:ℚ):ℝ)
    rw [Rat.cast_sub]
    linarith
  obtain ⟨q,hq⟩ := exists_rational_solution_from_real a t x hSys
  refine ⟨q,extremePoint_eq_of_agreeing_active_rows f (fun i => (c i:ℝ)) hf hx ?_⟩
  intro i hi
  have he := hq (⟨i,hi⟩ : I)
  have he' : (∑ j,(A i j:ℝ)*(q j:ℝ))=((c i-b i:ℚ):ℝ) := by
    exact_mod_cast he
  rw [rep,he',Rat.cast_sub,sub_add_cancel]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRationalPolytopeCheckpoint.lean =====
section
/-! Every actual admissible weak sign cell at genus one is a compact
convex hull of finitely many rational vertices. This verifies the
rational polytope input to triangulation, not triangulation itself. -/
end

-- ===== from lean/Conjectures/CyrusianKaplanRationalStratumPoint.lean =====
section
namespace CyrusianKaplan

open Set

def RationalTuple {r : ℕ} (z : TupleSpace r) : Prop :=
  ∃ a b : Fin r → ℚ,(fun i => (a i:ℝ),fun i => (b i:ℝ))=z

theorem rationalTuple_midpoint {r : ℕ} {x y : TupleSpace r}
    (hx : RationalTuple x) (hy : RationalTuple y) :
    RationalTuple (AffineMap.lineMap x y (1/2:ℝ)) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨fun i => (a i+c i)/2,fun i => (b i+d i)/2,Prod.ext ?_ ?_⟩
  · funext i
    rw [AffineMap.lineMap_apply_module]
    change (((a i+c i)/2:ℚ):ℝ) =
      (1-1/2:ℝ)*(a i:ℝ)+(1/2:ℝ)*(c i:ℝ)
    push_cast
    ring
  · funext i
    rw [AffineMap.lineMap_apply_module]
    change (((b i+d i)/2:ℚ):ℝ) =
      (1-1/2:ℝ)*(b i:ℝ)+(1/2:ℝ)*(d i:ℝ)
    push_cast
    ring

/-- Finitely many distinct strict rows can share one rational
witness. A midpoint of rational witnesses preserves any strict
row satisfied at either endpoint and weakly satisfied at the other. -/
theorem finite_negative_rows_joint_rational_witness {ι : Type*} [Finite ι] {r : ℕ}
    (W : Set (TupleSpace r)) (hW : Convex ℝ W)
    (f : ι → TupleSpace r →ᵃ[ℝ] ℝ)
    (hBase : ∃ z∈W,RationalTuple z)
    (hNonpos : ∀ z∈W,∀ i,f i z≤0)
    (hNeg : ∀ i,∃ z∈W,RationalTuple z ∧ f i z<0) :
    ∃ z∈W,RationalTuple z ∧ ∀ i,f i z<0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hStep (S : Finset ι) :
      ∃ z∈W,RationalTuple z ∧ ∀ i∈S,f i z<0 := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨z,hz,hq⟩ := hBase
      exact ⟨z,hz,hq,by simp⟩
    | insert i S hi hS =>
      obtain ⟨a,ha,hqa,hsa⟩ := hS
      obtain ⟨b,hb,hqb,hsb⟩ := hNeg i
      let z := AffineMap.lineMap a b (1/2:ℝ)
      have hz : z∈W := by
        change AffineMap.lineMap a b (1/2:ℝ)∈W
        rw [AffineMap.lineMap_apply_module]
        exact hW ha hb (by norm_num) (by norm_num) (by ring)
      refine ⟨z,hz,rationalTuple_midpoint hqa hqb,fun j hj => ?_⟩
      have h := Finset.mem_insert.mp hj
      have he : f j z=(f j a+f j b)/2 := by
        change f j (AffineMap.lineMap a b (1/2:ℝ))=_
        rw [(f j).apply_lineMap,AffineMap.lineMap_apply_ring]
        ring
      rw [he]
      rcases h with rfl|hj
      · linarith [hNonpos a ha j,hsb]
      · linarith [hsa j hj,hNonpos b hb j]
  obtain ⟨z,hz,hq,hAll⟩ := hStep Finset.univ
  exact ⟨z,hz,hq,fun i => hAll i (Finset.mem_univ i)⟩

/-- Every actually admissible nonempty sign cell has a rational
point with all its exact strict signs. Such points can be used
as rational centers when subdividing the weak cells. -/
theorem actual_admissible_signFibre_has_rational_point {r : ℕ}
    (s : TupleAffineTest r → Ordering) (x : TupleSpace r)
    (hx : x∈admissibleTupleRegion r 1) (hs : affineSignCode (tupleAffineForm 1) x=s) :
    ∃ z∈affineSignFibre (tupleAffineForm 1) s,RationalTuple z := by
  let W := weakTupleSignPolyhedron 1 s
  let I := {i : TupleAffineTest r // s i≠.eq}
  let f (i : I) := orientedTupleAffineMap 1 s i.val
  have hStratum : affineSignFibre (tupleAffineForm 1) s =
      strictAffineStratum (fun i => orientedTupleAffineMap 1 s i)
        {i | s i=.eq} {i | s i≠.eq} := by
    rw [affineSignFibre_eq_strictStratum]
    congr 1
    funext i z
    exact (orientedTupleAffineMap_apply 1 s i z).symm
  have hxS : x∈strictAffineStratum (fun i => orientedTupleAffineMap 1 s i)
      {i | s i=.eq} {i | s i≠.eq} := by
    rw [← hStratum]
    exact hs
  have hX : x∈W := ⟨hxS.1,fun i hi => (hxS.2 i hi).le⟩
  obtain ⟨T,hT,hR⟩ := actual_weak_sign_is_rational_convexHull s x hx hs
  have hT' : W=convexHull ℝ (T:Set (TupleSpace r)) := hT
  have hMem {z : TupleSpace r} (hz : z∈T) : z∈W := hT'.symm ▸ subset_convexHull ℝ _ hz
  have hWe (z : TupleSpace r) (hz : z∈W) (i : I) : f i z≤0 := hz.2 i.val i.property
  have hBase : ∃ z∈W,RationalTuple z := by
    have hTNe : T.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      rw [hT',he,Finset.coe_empty,convexHull_empty] at hX
      exact hX
    obtain ⟨t,ht⟩ := hTNe
    exact ⟨t,hMem ht,hR t ht⟩
  have hCv : Convex ℝ W := hT'.symm ▸ convex_convexHull ℝ _
  have hRow (i : I) : ∃ z∈W,RationalTuple z ∧ f i z<0 := by
    have hXNeg : f i x<0 := hxS.2 i.val i.property
    by_contra! hN
    have hZero : (T:Set (TupleSpace r)) ⊆ (f i) ⁻¹' ({0}:Set ℝ) := by
      intro t ht
      have htT : t∈T := ht
      exact le_antisymm (hWe t (hMem htT) i) (hN t (hMem htT) (hR t htT))
    have hC : Convex ℝ ((f i) ⁻¹' ({0}:Set ℝ)) :=
      (convex_singleton (0:ℝ)).affine_preimage _
    have hn := convexHull_min hZero hC (hT' ▸ hX)
    exact hXNeg.ne (show f i x=0 from hn)
  obtain ⟨z,hz,hRat,hAll⟩ := finite_negative_rows_joint_rational_witness
    W hCv f hBase hWe hRow
  refine ⟨z,?_,hRat⟩
  rw [hStratum]
  exact ⟨hz.1,fun i hi => hAll ⟨i,hi⟩⟩

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanPolyhedronRayExit.lean =====
section
namespace CyrusianKaplan

open Set

/-- Every nonconstant ray from a point of a compact finite
polyhedron meets a first boundary. Its maximal parameter is
the least ratio among rising rows, and the endpoint activates
a row that was strict at the initial point. -/
theorem compact_finiteAffinePolyhedron_ray_exit {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (f : ι → E →ᵃ[ℝ] ℝ) (c : ι → ℝ)
    (hc : IsCompact (finiteAffinePolyhedron f c))
    {x y : E} (hx : x∈finiteAffinePolyhedron f c) (hy : y∈finiteAffinePolyhedron f c)
    (hxy : x≠y) :
    ∃ T : ℝ, 1≤T ∧
      (∀ t : ℝ, 0≤t → (AffineMap.lineMap x y t∈finiteAffinePolyhedron f c ↔ t≤T)) ∧
      ∃ i : ι, f i (AffineMap.lineMap x y T)=c i ∧ f i x<c i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let d (i : ι) := f i y-f i x
  let rise := Finset.univ.filter fun i => 0<d i
  let ratio (i : ι) := (c i-f i x)/d i
  have hLine (i : ι) (t : ℝ) :
      f i (AffineMap.lineMap x y t)=f i x+t*d i := by
    rw [(f i).apply_lineMap,AffineMap.lineMap_apply_ring]
    unfold d
    ring
  have hR : rise.Nonempty := by
    by_contra hEmpty
    have hn (i : ι) : d i≤0 := by
      apply le_of_not_gt
      intro hi
      exact hEmpty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨B,hB,hBound⟩ := hc.isBounded.exists_pos_norm_le
    have hnrm : 0<‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
    let t := (B + ‖x‖ + 1)/‖y-x‖
    have ht : 0<t := by
      unfold t
      exact div_pos (by linarith [norm_nonneg x]) hnrm
    have htW : AffineMap.lineMap x y t∈finiteAffinePolyhedron f c := by
      intro i
      rw [hLine]
      have h := mul_nonpos_of_nonneg_of_nonpos ht.le (hn i)
      exact (add_le_of_nonpos_right h).trans (hx i)
    have hB' := hBound _ htW
    rw [AffineMap.lineMap_apply_module'] at hB'
    have hTri := norm_sub_le (t • (y-x)+x) x
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hTri
    have he : t*‖y-x‖=B + ‖x‖ + 1 := by
      unfold t
      rw [div_mul_cancel₀ _ hnrm.ne']
    linarith
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image rise ratio hR
  have hjd : 0<d j := (Finset.mem_filter.mp hj).2
  have hOne : 1≤ratio j := by
    apply (le_div_iff₀ hjd).mpr
    rw [one_mul]
    exact sub_le_sub_right (hy j) _
  refine ⟨ratio j,hOne,?_,j,?_,?_⟩
  · intro t ht
    constructor
    · intro h
      apply (le_div_iff₀ hjd).mpr
      have hj' := h j
      rw [hLine] at hj'
      linarith
    · intro h i
      rw [hLine]
      by_cases hi : 0<d i
      · have hTi : t≤ratio i := h.trans (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
        have hmul := (le_div_iff₀ hi).mp hTi
        linarith
      · have hmul := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hi)
        exact (add_le_of_nonpos_right hmul).trans (hx i)
  · rw [hLine]
    unfold ratio
    rw [div_mul_cancel₀ _ hjd.ne']
    ring
  · have hh : f j x<f j y := sub_pos.mp hjd
    exact hh.trans_le (hy j)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRayBoundary.lean =====
section
namespace CyrusianKaplan
open Set

/-- Radial boundary with respect to the centre: a row strictly below
its bound at the centre attains the bound at the endpoint. -/
def radialBoundary {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ι → E →ᵃ[ℝ] ℝ) (c : ι → ℝ) (x : E) : Set E :=
  {z ∈ finiteAffinePolyhedron f c | ∃ i, f i x < c i ∧ f i z = c i}

/-- A radial-boundary endpoint in a rising direction cannot be passed. -/
theorem radialBoundary_lineMap_not_mem {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ι → E →ᵃ[ℝ] ℝ) (c : ι → ℝ) {x z : E}
    (hz : z ∈ radialBoundary f c x) {t : ℝ} (ht : 1 < t) :
    AffineMap.lineMap x z t ∉ finiteAffinePolyhedron f c := by
  obtain ⟨_,i,hi,hiz⟩ := hz
  intro hm
  have h := hm i
  rw [(f i).apply_lineMap, AffineMap.lineMap_apply_ring, hiz] at h
  have hp := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hi)
  nlinarith only [h,hp]

/-- A noncentral nonboundary point lies on an open radius,
and its endpoint and interpolation weight are unique. -/
theorem compact_finiteAffinePolyhedron_open_radius {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (f : ι → E →ᵃ[ℝ] ℝ) (c : ι → ℝ)
    (hc : IsCompact (finiteAffinePolyhedron f c))
    {x y : E} (hx : x∈finiteAffinePolyhedron f c) (hy : y∈finiteAffinePolyhedron f c)
    (hxy : x≠y) (hyB : y∉radialBoundary f c x) :
    ∃! p : E × ℝ, p.1 ∈ radialBoundary f c x ∧
      p.2 ∈ Ioo (0:ℝ) 1 ∧ AffineMap.lineMap x p.1 p.2 = y := by
  obtain ⟨T,hT,hmax,i,hi,hix⟩ := compact_finiteAffinePolyhedron_ray_exit f c hc hx hy hxy
  have hTpos : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hT' : 1<T := by
    apply lt_of_le_of_ne hT
    intro h
    rw [← h, AffineMap.lineMap_apply_one] at hi
    exact hyB ⟨hy,i,hix,hi⟩
  have hZ : AffineMap.lineMap x y T ∈ radialBoundary f c x :=
    ⟨(hmax T hTpos.le).mpr le_rfl,i,hix,hi⟩
  let z := AffineMap.lineMap x y T
  refine ⟨(z,T⁻¹),⟨hZ,⟨inv_pos.mpr hTpos,(inv_lt_one₀ hTpos).mpr hT'⟩,?_⟩,?_⟩
  · change AffineMap.lineMap x (AffineMap.lineMap x y T) T⁻¹ = y
    rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ hTpos.ne', AffineMap.lineMap_apply_one]
  · intro q hq
    obtain ⟨hz,ht,he⟩ := hq
    have hqpos : 0<q.2 := ht.1
    have hEq (t : ℝ) :
        AffineMap.lineMap x y t = AffineMap.lineMap x q.1 (t*q.2) := by
      rw [← AffineMap.lineMap_lineMap_right, he]
    have hEnd : AffineMap.lineMap x y (q.2⁻¹) = q.1 := by
      rw [hEq, inv_mul_cancel₀ hqpos.ne', AffineMap.lineMap_apply_one]
    have hle : q.2⁻¹≤T := (hmax _ (inv_nonneg.mpr hqpos.le)).mp (hEnd ▸ hz.1)
    have hge : T≤q.2⁻¹ := by
      by_contra hn
      have hm : 1<T*q.2 := by
        have hh := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hqpos
        rwa [inv_mul_cancel₀ hqpos.ne'] at hh
      have hh := (hmax T hTpos.le).mpr le_rfl
      rw [hEq] at hh
      exact radialBoundary_lineMap_not_mem f c hz hm hh
    have hInv : q.2⁻¹ = T := le_antisymm hle hge
    apply Prod.ext
    · change q.1 = z
      rw [hInv] at hEnd
      exact hEnd.symm
    · change q.2 = T⁻¹
      rw [← hInv, inv_inv]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanCompactSignFaces.lean =====
section
namespace CyrusianKaplan
open Set

theorem tupleFibre_eq_strict {r : ℕ} (g : ℝ) (s : TupleAffineTest r → Ordering) :
    affineSignFibre (tupleAffineForm g) s =
      strictAffineStratum (fun i => orientedTupleAffineMap g s i)
        {i | s i=.eq} {i | s i≠.eq} := by
  rw [affineSignFibre_eq_strictStratum]
  congr 1
  funext i z
  exact (orientedTupleAffineMap_apply g s i z).symm

theorem compact_weak_sign_is_rational_convexHull {r : ℕ}
    (s : TupleAffineTest r → Ordering) (hC : IsCompact (weakTupleSignPolyhedron 1 s)) :
    ∃ T : Finset (TupleSpace r), weakTupleSignPolyhedron 1 s=convexHull ℝ (T:Set (TupleSpace r)) ∧
      ∀ x∈T, ∃ a b : Fin r → ℚ,(fun i => (a i:ℝ),fun i => (b i:ℝ))=x := by
  classical
  let W := weakTupleSignPolyhedron 1 s
  have hV : (W.extremePoints ℝ).Finite := by
    unfold W
    rw [weak_sign_eq_finiteAffinePolyhedron]
    exact finite_extremePoints_finiteAffinePolyhedron _ _ (continuous_signWeakConstraint 1 s)
  have hConv : Convex ℝ W := by
    have he : W=⋂ i, (signWeakConstraint 1 s i) ⁻¹' (Iic (0:ℝ)) := by
      unfold W
      rw [weak_sign_eq_finiteAffinePolyhedron]
      ext x
      simp [finiteAffinePolyhedron]
    rw [he]
    exact convex_iInter (fun i => (convex_Iic (0:ℝ)).affine_preimage _)
  have hHull : convexHull ℝ (W.extremePoints ℝ)=W := by
    have hK := closure_convexHull_extremePoints hC hConv
    rwa [(hV.isClosed_convexHull ℝ).closure_eq] at hK
  refine ⟨hV.toFinset,?_,?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact hHull.symm
  · intro x hx
    exact actual_weak_sign_extreme_point_rational s (hV.mem_toFinset.mp hx)

theorem compact_signFibre_has_rational_point {r : ℕ}
    (s : TupleAffineTest r → Ordering) (x : TupleSpace r)
    (hC : IsCompact (weakTupleSignPolyhedron 1 s)) (hs : affineSignCode (tupleAffineForm 1) x=s) :
    ∃ z∈affineSignFibre (tupleAffineForm 1) s,RationalTuple z := by
  let W := weakTupleSignPolyhedron 1 s
  let I := {i : TupleAffineTest r // s i≠.eq}
  let f (i : I) := orientedTupleAffineMap 1 s i.val
  have hxS : x∈strictAffineStratum (fun i => orientedTupleAffineMap 1 s i)
      {i | s i=.eq} {i | s i≠.eq} := by
    rw [← tupleFibre_eq_strict]
    exact hs
  have hX : x∈W := ⟨hxS.1,fun i hi => (hxS.2 i hi).le⟩
  obtain ⟨T,hT,hR⟩ := compact_weak_sign_is_rational_convexHull s hC
  have hT' : W=convexHull ℝ (T:Set (TupleSpace r)) := hT
  have hMem {z : TupleSpace r} (hz : z∈T) : z∈W := hT'.symm ▸ subset_convexHull ℝ _ hz
  have hWe (z : TupleSpace r) (hz : z∈W) (i : I) : f i z≤0 := hz.2 i.val i.property
  have hBase : ∃ z∈W,RationalTuple z := by
    have hTNe : T.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      rw [hT',he,Finset.coe_empty,convexHull_empty] at hX
      exact hX
    obtain ⟨t,ht⟩ := hTNe
    exact ⟨t,hMem ht,hR t ht⟩
  have hCv : Convex ℝ W := hT'.symm ▸ convex_convexHull ℝ _
  have hRow (i : I) : ∃ z∈W,RationalTuple z ∧ f i z<0 := by
    have hXNeg : f i x<0 := hxS.2 i.val i.property
    by_contra! hN
    have hZero : (T:Set (TupleSpace r)) ⊆ (f i) ⁻¹' ({0}:Set ℝ) := by
      intro t ht
      have htT : t∈T := ht
      exact le_antisymm (hWe t (hMem htT) i) (hN t (hMem htT) (hR t htT))
    have hC : Convex ℝ ((f i) ⁻¹' ({0}:Set ℝ)) :=
      (convex_singleton (0:ℝ)).affine_preimage _
    have hn := convexHull_min hZero hC (hT' ▸ hX)
    exact hXNeg.ne (show f i x=0 from hn)
  obtain ⟨z,hz,hRat,hAll⟩ := finite_negative_rows_joint_rational_witness
    W hCv f hBase hWe hRow
  refine ⟨z,?_,hRat⟩
  rw [tupleFibre_eq_strict]
  exact ⟨hz.1,fun i hi => hAll ⟨i,hi⟩⟩

/-- A weak face can only replace nonzero signs with zero signs. -/
def signSpecializes {ι : Type*} (a b : ι→Ordering) : Prop :=
  ∀ i, a i = b i ∨ a i = .eq

theorem mem_weak_sign_iff_specializes {r : ℕ} {x : TupleSpace r}
    {s : TupleAffineTest r→Ordering} :
    x∈weakTupleSignPolyhedron 1 s ↔
      signSpecializes (affineSignCode (tupleAffineForm 1) x) s := by
  constructor
  · intro h i
    change affineTestSign (tupleAffineForm 1 i x) = s i ∨
      affineTestSign (tupleAffineForm 1 i x) = .eq
    by_cases hZero : tupleAffineForm 1 i x = 0
    · exact Or.inr ((affineTestSign_eq_eq _).mpr hZero)
    left
    cases hs : s i with
    | eq =>
      have hh : orientedTupleAffineMap 1 s i x = 0 := h.1 i hs
      rw [orientedTupleAffineMap_apply] at hh
      exact (hZero (by simpa [hs] using hh)).elim
    | lt =>
      have hh : orientedTupleAffineMap 1 s i x ≤ 0 := h.2 i (by simp [hs])
      rw [orientedTupleAffineMap_apply] at hh
      have hn : tupleAffineForm 1 i x ≤ 0 := by simpa [hs] using hh
      exact (affineTestSign_eq_lt _).mpr (lt_of_le_of_ne hn hZero)
    | gt =>
      have hh : orientedTupleAffineMap 1 s i x ≤ 0 := h.2 i (by simp [hs])
      rw [orientedTupleAffineMap_apply] at hh
      have hn : 0 ≤ tupleAffineForm 1 i x := by simpa [hs] using hh
      exact (affineTestSign_eq_gt _).mpr (lt_of_le_of_ne hn (fun hh => hZero hh.symm))
  · intro h
    refine ⟨?_,?_⟩
    · intro i (hi : s i = .eq)
      change orientedTupleAffineMap 1 s i x = 0
      have hz : affineTestSign (tupleAffineForm 1 i x) = .eq := (h i).elim
        (fun e => e.trans hi) id
      simpa [orientedTupleAffineMap_apply,hi] using (affineTestSign_eq_eq _).mp hz
    · intro i (hi : s i ≠ .eq)
      change orientedTupleAffineMap 1 s i x ≤ 0
      rw [orientedTupleAffineMap_apply]
      rcases h i with hSame|hZero
      · cases hs : s i with
        | eq => exact (hi hs).elim
        | lt =>
          have he : tupleAffineForm 1 i x < 0 := (affineTestSign_eq_lt _).mp (hSame.trans hs)
          simpa [hs] using he.le
        | gt =>
          have he : 0 < tupleAffineForm 1 i x := (affineTestSign_eq_gt _).mp (hSame.trans hs)
          simpa [hs] using he.le
      · have he : tupleAffineForm 1 i x = 0 := (affineTestSign_eq_eq _).mp hZero
        simp [he]

theorem compact_of_signSpecializes {r : ℕ} {s t : TupleAffineTest r→Ordering}
    (h : signSpecializes t s) (hc : IsCompact (weakTupleSignPolyhedron 1 s)) :
    IsCompact (weakTupleSignPolyhedron 1 t) := by
  apply hc.of_isClosed_subset
  · rw [weak_sign_eq_finiteAffinePolyhedron]
    have he : finiteAffinePolyhedron (signWeakConstraint 1 t) (fun _=>0) =
        ⋂ i, (signWeakConstraint 1 t i) ⁻¹' Iic (0:ℝ) := by
      ext x
      simp [finiteAffinePolyhedron]
    rw [he]
    exact isClosed_iInter (fun i => isClosed_Iic.preimage (continuous_signWeakConstraint 1 t i))
  · intro x hx
    have hX := mem_weak_sign_iff_specializes.mp hx
    apply mem_weak_sign_iff_specializes.mpr
    intro i
    rcases hX i with he|he
    · exact (h i).elim (fun hh => Or.inl (he.trans hh)) (fun hh => Or.inr (he.trans hh))
    · exact Or.inr he

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRadialSignFaces.lean =====
section
namespace CyrusianKaplan
open Set

theorem signWeakConstraint_lt_of_fibre {r : ℕ} {s : TupleAffineTest r→Ordering}
    {x : TupleSpace r} (hx : x∈affineSignFibre (tupleAffineForm 1) s)
    (i : TupleAffineTest r × Bool) :
    signWeakConstraint 1 s i x < 0 ↔ s i.1 ≠ .eq := by
  have hs : affineTestSign (tupleAffineForm 1 i.1 x) = s i.1 := congrFun hx i.1
  rw [signWeakConstraint_apply]
  cases he : s i.1 with
  | eq =>
    have h := (affineTestSign_eq_eq _).mp (hs.trans he)
    simp [h]
  | lt =>
    have h := (affineTestSign_eq_lt _).mp (hs.trans he)
    simp [h]
  | gt =>
    have h := (affineTestSign_eq_gt _).mp (hs.trans he)
    simp [h]

theorem signWeakConstraint_eq_zero_iff {r : ℕ} (s : TupleAffineTest r→Ordering)
    (x : TupleSpace r) (i : TupleAffineTest r × Bool) :
    signWeakConstraint 1 s i x = 0 ↔ affineSignCode (tupleAffineForm 1) x i.1 = .eq := by
  rw [signWeakConstraint_apply]
  change _ ↔ affineTestSign (tupleAffineForm 1 i.1 x) = .eq
  rw [affineTestSign_eq_eq]
  split_ifs <;> simp

theorem mem_radialBoundary_iff_specializes_ne {r : ℕ}
    {s : TupleAffineTest r→Ordering} {x y : TupleSpace r}
    (hx : x∈affineSignFibre (tupleAffineForm 1) s) :
    y∈radialBoundary (signWeakConstraint 1 s) (fun _=>0) x ↔
      signSpecializes (affineSignCode (tupleAffineForm 1) y) s ∧
        affineSignCode (tupleAffineForm 1) y ≠ s := by
  change (y∈finiteAffinePolyhedron (signWeakConstraint 1 s) (fun _=>0) ∧
    ∃ i,signWeakConstraint 1 s i x<0 ∧ signWeakConstraint 1 s i y=0) ↔ _
  rw [← weak_sign_eq_finiteAffinePolyhedron,mem_weak_sign_iff_specializes]
  constructor
  · rintro ⟨h,i,hX,hY⟩
    refine ⟨h,fun he => ?_⟩
    exact (signWeakConstraint_lt_of_fibre hx i).mp hX
      ((congrFun he i.1).symm.trans ((signWeakConstraint_eq_zero_iff s y i).mp hY))
  · rintro ⟨h,hn⟩
    obtain ⟨i,hi⟩ : ∃ i, affineSignCode (tupleAffineForm 1) y i ≠ s i := by
      by_contra! hAll
      exact hn (funext hAll)
    have hZero : affineSignCode (tupleAffineForm 1) y i = .eq := (h i).resolve_left hi
    refine ⟨h,(i,false),?_,(signWeakConstraint_eq_zero_iff s y (i,false)).mpr hZero⟩
    exact (signWeakConstraint_lt_of_fibre hx (i,false)).mpr (fun he => hi (hZero.trans he.symm))

noncomputable def signNonzeros {ι : Type*} [Fintype ι] (s : ι→Ordering) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => s i ≠ .eq

theorem mem_signNonzeros {ι : Type*} [Fintype ι] {s : ι→Ordering} {i : ι} :
    i∈signNonzeros s ↔ s i ≠ .eq := by
  classical
  simp [signNonzeros]

theorem signNonzeros_card_lt_of_specializes_ne {ι : Type*} [Fintype ι] {s t : ι→Ordering}
    (h : signSpecializes t s) (hne : t ≠ s) :
    (signNonzeros t).card < (signNonzeros s).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    rw [mem_signNonzeros] at hi ⊢
    exact ((h i).resolve_right hi) ▸ hi
  · intro he
    apply hne
    funext i
    rcases h i with hh|hh
    · exact hh
    · by_contra! hn
      have hs : i∈signNonzeros s := mem_signNonzeros.mpr (fun he => hn (hh.trans he.symm))
      exact (mem_signNonzeros.mp (show i∈signNonzeros t from he.symm ▸ hs)) hh

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanSignRadii.lean =====
section
namespace CyrusianKaplan
open Set

theorem tuple_mem_weak_of_fibre {r : ℕ} {s : TupleAffineTest r→Ordering}
    {x : TupleSpace r} (hx : x∈affineSignFibre (tupleAffineForm 1) s) :
    x∈weakTupleSignPolyhedron 1 s := by
  apply mem_weak_sign_iff_specializes.mpr
  intro i
  exact Or.inl (congrFun hx i)

theorem lineMap_mem_tuple_fibre {r : ℕ} {s : TupleAffineTest r→Ordering}
    {x z : TupleSpace r} (hx : x∈affineSignFibre (tupleAffineForm 1) s)
    (hz : z∈weakTupleSignPolyhedron 1 s) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hStrict : t<1) :
    AffineMap.lineMap x z t∈affineSignFibre (tupleAffineForm 1) s := by
  rw [tupleFibre_eq_strict] at hx ⊢
  constructor
  · intro i hi
    change orientedTupleAffineMap 1 s i (AffineMap.lineMap x z t)=0
    rw [(orientedTupleAffineMap 1 s i).apply_lineMap,AffineMap.lineMap_apply_ring]
    simp only [hx.1 i hi,hz.1 i hi,mul_zero,add_zero]
  · intro i hi
    change orientedTupleAffineMap 1 s i (AffineMap.lineMap x z t)<0
    rw [(orientedTupleAffineMap 1 s i).apply_lineMap,AffineMap.lineMap_apply_ring]
    exact add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.mpr hStrict) (hx.2 i hi))
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (hz.2 i hi))

theorem tuple_fibre_open_radius {r : ℕ} {s : TupleAffineTest r→Ordering}
    (hc : IsCompact (weakTupleSignPolyhedron 1 s)) {x y : TupleSpace r}
    (hx : x∈affineSignFibre (tupleAffineForm 1) s)
    (hy : y∈affineSignFibre (tupleAffineForm 1) s) (hne : x≠y) :
    ∃! p : TupleSpace r × ℝ,
      (signSpecializes (affineSignCode (tupleAffineForm 1) p.1) s ∧
        affineSignCode (tupleAffineForm 1) p.1 ≠ s) ∧
      p.2∈Ioo (0:ℝ) 1 ∧ AffineMap.lineMap x p.1 p.2=y := by
  let f := signWeakConstraint 1 s
  have hW : weakTupleSignPolyhedron 1 s = finiteAffinePolyhedron f (fun _=>0) :=
    weak_sign_eq_finiteAffinePolyhedron _ _
  have hxW : x∈finiteAffinePolyhedron f (fun _=>0) := hW ▸ tuple_mem_weak_of_fibre hx
  have hyW : y∈finiteAffinePolyhedron f (fun _=>0) := hW ▸ tuple_mem_weak_of_fibre hy
  have hyN : y∉radialBoundary f (fun _=>0) x :=
    fun h => ((mem_radialBoundary_iff_specializes_ne hx).mp h).2 hy
  have he := compact_finiteAffinePolyhedron_open_radius f (fun _=>0) (hW ▸ hc) hxW hyW hne hyN
  simpa only [f,mem_radialBoundary_iff_specializes_ne hx] using he

theorem tuple_radius_not_centre {r : ℕ} {s : TupleAffineTest r→Ordering}
    {x z : TupleSpace r} (hx : x∈affineSignFibre (tupleAffineForm 1) s)
    (hz : affineSignCode (tupleAffineForm 1) z ≠ s) {t : ℝ} (ht : 0<t) :
    AffineMap.lineMap x z t ≠ x := by
  have hxz : x≠z := fun he => hz (he ▸ hx)
  intro he
  have he' : AffineMap.lineMap x z t=AffineMap.lineMap x z (0:ℝ) := by
    rw [AffineMap.lineMap_apply_zero,he]
  exact ht.ne' (AffineMap.lineMap_injective ℝ hxz he')

/-- Distinct boundary faces have a separating actual row, so a
point in the parent stratum is not on their affine hyperplane. -/
theorem specialized_sign_face_separating_row {r : ℕ} {s t : TupleAffineTest r→Ordering}
    (hst : signSpecializes t s) (hne : t≠s) :
    ∃ i : TupleAffineTest r, t i=.eq ∧ s i≠.eq := by
  obtain ⟨i,hi⟩ : ∃ i,t i≠s i := by
    by_contra! h
    exact hne (funext h)
  have heq := (hst i).resolve_left hi
  exact ⟨i,heq,fun hs => hi (heq.trans hs.symm)⟩

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanOpenSimplexCone.lean =====
section
namespace CyrusianKaplan
open Set

/-- Positive barycentric coordinates, using the finite vertex family
itself rather than an ambient convex-hull description. -/
def openBarycentricSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (v : Fin n→E) : Set E :=
  {p | ∃ a : Fin n→ℝ, (∀ i,0<a i) ∧ (∑ i,a i)=1 ∧ (∑ i,a i • v i)=p}

theorem openBarycentricSimplex_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E) : openBarycentricSimplex (fun _ : Fin 1 => x) = {x} := by
  ext p
  change (∃ a : Fin 1 → ℝ, (∀ i,0<a i) ∧ (∑ i,a i)=1 ∧ (∑ i,a i • x)=p) ↔ p=x
  simp only [Fin.sum_univ_one]
  constructor
  · rintro ⟨a,_,h,e⟩
    rwa [h,one_smul,eq_comm] at e
  · rintro rfl
    exact ⟨fun _ => 1,fun _ => zero_lt_one,rfl,one_smul _ _⟩

/-- Positive barycentric weights at a new centre are exactly the
open cone over the smaller positive barycentric simplex. -/
theorem mem_openBarycentricSimplex_cons {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0<n) (x : E) (v : Fin n→E) (p : E) :
    p∈openBarycentricSimplex (Fin.cons x v) ↔
      ∃ z∈openBarycentricSimplex v,∃ t∈Ioo (0:ℝ) 1,AffineMap.lineMap x z t=p := by
  constructor
  · rintro ⟨w,hw,hSum,hP⟩
    change (∑ i : Fin (n+1),w i)=1 at hSum
    rw [Fin.sum_univ_succ] at hSum
    let t := 1-w 0
    have hW : (∑ i : Fin n,w i.succ)=t := by
      dsimp [t]
      linarith
    have hT : t<1 := by
      dsimp [t]
      linarith [hw 0]
    have hPos : 0<t := by
      rw [← hW]
      exact Finset.sum_pos (fun i _ => hw i.succ)
        ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    let u (i : Fin n) := w i.succ/t
    let z := ∑ i,u i • v i
    refine ⟨z,⟨u,(fun i => div_pos (hw i.succ) hPos),?_,rfl⟩,t,⟨hPos,hT⟩,?_⟩
    · change (∑ i : Fin n,w i.succ/t)=1
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul,hW,mul_inv_cancel₀ hPos.ne']
    · rw [AffineMap.lineMap_apply_module]
      change (1-t) • x+t • (∑ i,u i • v i)=p
      have hA : 1-t=w 0 := by dsimp [t]; ring
      rw [hA,Finset.smul_sum]
      simp only [smul_smul,u]
      have hCancel (a : ℝ) : t*(a/t)=a := by field_simp
      simp only [hCancel]
      simpa [Fin.sum_univ_succ] using hP
  · rintro ⟨z,⟨u,hu,hs,hz⟩,t,ht,hp⟩
    let w : Fin (n+1)→ℝ := Fin.cons (1-t) (fun i : Fin n => t*u i)
    refine ⟨w,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact sub_pos.mpr ht.2
      · exact mul_pos ht.1 (hu j)
    · rw [Fin.sum_univ_succ]
      simp only [w,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,hs,mul_one]
      ring
    · change (∑ i : Fin (n+1),w i • Fin.cons x v i)=p
      rw [Fin.sum_univ_succ]
      simp only [w,Fin.cons_zero,Fin.cons_succ,← smul_smul,← Finset.smul_sum,hz]
      simpa [AffineMap.lineMap_apply_module] using hp

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanOpenSimplexIndependent.lean =====
section
namespace CyrusianKaplan

private theorem sum_smul_affineMap {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] (f : E →ᵃ[ℝ] ℝ) (a : ι→ℝ) (v : ι→E) :
    (∑ i,a i * f (v i)) =
      f.linear (∑ i,a i • v i) + (∑ i,a i)*f 0 := by
  rw [map_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : f (v i)=f.linear (v i)+f 0 :=
    congrFun f.decomp (v i)
  simp [he,mul_add,map_smul]

/-- Coning a simplex over a hyperplane not containing its centre
preserves affine independence. -/
theorem affineIndependent_cons_of_affine_hyperplane {E : Type*}
    [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {x : E} {v : Fin n→E} (hv : AffineIndependent ℝ v)
    (f : E →ᵃ[ℝ] ℝ) (c : ℝ) (hx : f x ≠ c) (hf : ∀ i,f (v i)=c) :
    AffineIndependent ℝ (Fin.cons x v) := by
  rw [affineIndependent_iff]
  intro s w hA hB j hj
  classical
  let a (i : Fin (n+1)) : ℝ := if i∈s then w i else 0
  have hSum : (∑ i,a i)=0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => (if_neg hi : a i=0))]
    exact (Finset.sum_congr rfl (fun i hi => (if_pos hi : a i=w i))).trans hA
  have hSumV : (∑ i,a i • (@Fin.cons n (fun _ => E) x v) i)=0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (fun i _ hi => show a i • (@Fin.cons n (fun _ => E) x v) i=0 by simp [a,hi])]
    exact (Finset.sum_congr rfl (fun i hi => by simp [a,hi])).trans hB
  have hRow : (∑ i,a i * f ((@Fin.cons n (fun _ => E) x v) i)) = 0 := by
    rw [sum_smul_affineMap, hSumV, hSum]
    simp
  rw [Fin.sum_univ_succ] at hSum hSumV hRow
  simp only [Fin.cons_zero, Fin.cons_succ, hf, ← Finset.sum_mul] at hRow
  have hZero : a 0 = 0 := by
    have he : a 0 * (f x-c)=0 := by
      calc
        _ = (a 0 * f x + (∑ i : Fin n,a i.succ)*c) -
            (a 0+(∑ i : Fin n,a i.succ))*c := by ring
        _ = 0 := by rw [hRow,hSum]; ring
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx)
  simp only [hZero, zero_add, Fin.cons_zero, Fin.cons_succ, zero_smul] at hSum hSumV
  have hTail (i : Fin n) : a i.succ=0 :=
    hv.eq_zero_of_sum_eq_zero (s:=Finset.univ) hSum hSumV i (Finset.mem_univ _)
  have h : a j=0 := Fin.cases hZero hTail j
  simpa [a,hj] using h

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanActualTriangulation.lean =====
section
namespace CyrusianKaplan
open Set

structure RationalSimplexTile (r : ℕ) where
  size : ℕ
  positive : 0<size
  vertices : Fin size→TupleSpace r
  rational : ∀ i,RationalTuple (vertices i)
  independent : AffineIndependent ℝ vertices

def RationalSimplexTile.carrier {r : ℕ} (v : RationalSimplexTile r) : Set (TupleSpace r) :=
  openBarycentricSimplex v.vertices

def RationalSimplexTile.singleton {r : ℕ} (x : TupleSpace r) (h : RationalTuple x) :
    RationalSimplexTile r where
  size := 1
  positive := Nat.one_pos
  vertices := fun _ => x
  rational := fun _ => h
  independent := by
    rw [affineIndependent_iff]
    intro s w hw _ i hi
    have hS : s={i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,fun j _ => Subsingleton.elim _ _⟩
    simpa [hS] using hw

theorem RationalSimplexTile.carrier_singleton {r : ℕ} (x : TupleSpace r) (h : RationalTuple x) :
    (RationalSimplexTile.singleton x h).carrier = {x} :=
  openBarycentricSimplex_singleton x

def RationalSimplexTile.cone {r : ℕ} (v : RationalSimplexTile r) {x : TupleSpace r}
    (hx : RationalTuple x) (f : TupleSpace r →ᵃ[ℝ] ℝ) (c : ℝ) (hn : f x≠c)
    (hV : ∀ i,f (v.vertices i)=c) : RationalSimplexTile r where
  size := v.size+1
  positive := Nat.succ_pos _
  vertices := Fin.cons x v.vertices
  rational := fun i => Fin.cases hx v.rational i
  independent := affineIndependent_cons_of_affine_hyperplane v.independent f c hn hV

theorem RationalSimplexTile.mem_carrier_cone {r : ℕ} (v : RationalSimplexTile r) {x y : TupleSpace r}
    (hx : RationalTuple x) (f : TupleSpace r →ᵃ[ℝ] ℝ) (c : ℝ) (hn : f x≠c)
    (hV : ∀ i,f (v.vertices i)=c) :
    y∈(v.cone hx f c hn hV).carrier ↔
      ∃ z∈v.carrier,∃ t∈Ioo (0:ℝ) 1,AffineMap.lineMap x z t=y :=
  mem_openBarycentricSimplex_cons v.positive x v.vertices y

def IsSignFibreTriangulation {r : ℕ} (s : TupleAffineTest r→Ordering)
    {I : Type*} (v : I→RationalSimplexTile r) : Prop :=
  (∀ j i,(v j).vertices i∈weakTupleSignPolyhedron 1 s) ∧
  (∀ y, y∈affineSignFibre (tupleAffineForm 1) s ↔ ∃ j,y∈(v j).carrier) ∧
  Pairwise (fun i j => Disjoint (v i).carrier (v j).carrier)

theorem IsSignFibreTriangulation.reindex {r : ℕ} {s : TupleAffineTest r→Ordering}
    {I J : Type*} {v : I→RationalSimplexTile r} (h : IsSignFibreTriangulation s v)
    (j : J≃I) : IsSignFibreTriangulation s (fun k => v (j k)) := by
  refine ⟨(fun k i => h.1 (j k) i),?_,?_⟩
  · intro y
    rw [h.2.1]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨j.symm i,by simpa only [Equiv.apply_symm_apply] using hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨j i,hi⟩
  · intro i k hik
    exact h.2.2 (fun hh => hik (j.injective hh))

private theorem zero_form_of_weak_eq {r : ℕ} {t : TupleAffineTest r→Ordering}
    {z : TupleSpace r} (hz : z∈weakTupleSignPolyhedron 1 t) {i : TupleAffineTest r}
    (hi : t i=.eq) : tupleAffineMap 1 i z=0 := by
  have h : orientedTupleAffineMap 1 t i z=0 := hz.1 i hi
  rw [orientedTupleAffineMap_apply] at h
  rw [tupleAffineMap_apply]
  simpa [hi] using h

private theorem form_ne_of_fibre_ne {r : ℕ} {s : TupleAffineTest r→Ordering}
    {x : TupleSpace r} (hx : x∈affineSignFibre (tupleAffineForm 1) s)
    {i : TupleAffineTest r} (hi : s i≠.eq) : tupleAffineMap 1 i x≠0 := by
  intro hz
  apply hi
  rw [tupleAffineMap_apply] at hz
  exact (congrFun hx i).symm.trans ((affineTestSign_eq_eq _).mpr hz)

/-- Every compact, nonempty cell of the literal sign arrangement
admits a finite disjoint decomposition into rational open simplices.
The recursion is on the number of strict rows: each actual boundary
sign pattern has fewer, and radial uniqueness gives disjointness. -/
theorem compact_tupleSignFibre_triangulation {r : ℕ}
    (s : TupleAffineTest r→Ordering) (hc : IsCompact (weakTupleSignPolyhedron 1 s))
    (hS : (affineSignFibre (tupleAffineForm 1) s).Nonempty) :
    ∃ N : ℕ, ∃ v : Fin N→RationalSimplexTile r, IsSignFibreTriangulation s v := by
  classical
  let S (s : TupleAffineTest r→Ordering) := affineSignFibre (tupleAffineForm 1) s
  let W (s : TupleAffineTest r→Ordering) := weakTupleSignPolyhedron 1 s
  let card (s : TupleAffineTest r→Ordering) := (signNonzeros s).card
  have ind (n : ℕ) (s : TupleAffineTest r→Ordering) (hn : card s=n)
      (hc : IsCompact (W s)) (hs : (S s).Nonempty) :
      ∃ N : ℕ, ∃ v : Fin N→RationalSimplexTile r, IsSignFibreTriangulation s v := by
    induction n using Nat.strong_induction_on generalizing s with
    | h n ih =>
      obtain ⟨y,hy⟩ := hs
      obtain ⟨x,hx,hq⟩ := compact_signFibre_has_rational_point s y hc hy
      let Face := {t : TupleAffineTest r→Ordering // signSpecializes t s ∧ t≠s ∧ (S t).Nonempty}
      have hTiles (t : Face) :
          ∃ N,∃ v : Fin N→RationalSimplexTile r, IsSignFibreTriangulation t.val v := by
        have hlt : card t.val<n := hn ▸ signNonzeros_card_lt_of_specializes_ne t.property.1 t.property.2.1
        exact ih (card t.val) hlt t.val rfl (compact_of_signSpecializes t.property.1 hc) t.property.2.2
      choose N v hv using hTiles
      have hRow (t : Face) : ∃ i : TupleAffineTest r,t.val i=.eq ∧ s i≠.eq :=
        specialized_sign_face_separating_row t.property.1 t.property.2.1
      choose row hZero hNe using hRow
      have hz (t : Face) (j : Fin (N t)) (i : Fin (v t j).size) :
          tupleAffineMap 1 (row t) ((v t j).vertices i)=0 :=
        zero_form_of_weak_eq ((hv t).1 j i) (hZero t)
      let Cone (t : Face) (j : Fin (N t)) :=
        (v t j).cone hq (tupleAffineMap 1 (row t)) 0 (form_ne_of_fibre_ne hx (hNe t)) (hz t j)
      let I := Option (Σ t : Face, Fin (N t))
      let V : I→RationalSimplexTile r := fun u =>
        u.elim (RationalSimplexTile.singleton x hq) (fun tj => Cone tj.1 tj.2)
      have hC (t : Face) (j : Fin (N t)) {p : TupleSpace r} :
          p∈(Cone t j).carrier ↔
            ∃ z∈(v t j).carrier,∃ a∈Ioo (0:ℝ) 1,AffineMap.lineMap x z a=p :=
        RationalSimplexTile.mem_carrier_cone _ _ _ _ _ _
      have hFaceMem (t : Face) {z : TupleSpace r} (hzv : ∃ j,z∈(v t j).carrier) :
          affineSignCode (tupleAffineForm 1) z=t.val := ((hv t).2.1 z).mpr hzv
      have hxW : x∈W s := tuple_mem_weak_of_fibre hx
      have hPart : IsSignFibreTriangulation s V := by
        refine ⟨?_,?_,?_⟩
        · intro j i
          cases j with
          | none => exact hxW
          | some tj =>
            obtain ⟨t,j⟩ := tj
            revert i
            change ∀ i : Fin ((v t j).size+1),
              (@Fin.cons (v t j).size (fun _ => TupleSpace r) x (v t j).vertices) i∈W s
            intro i
            refine Fin.cases hxW (fun k => ?_) i
            have h := mem_weak_sign_iff_specializes.mp ((hv t).1 j k)
            apply mem_weak_sign_iff_specializes.mpr
            intro l
            rcases h l with he|he
            · exact (t.property.1 l).elim (fun hh => Or.inl (he.trans hh)) (fun hh => Or.inr (he.trans hh))
            · exact Or.inr he
        · intro p
          constructor
          · intro hp
            by_cases e : x=p
            · exact ⟨none,by simp [V,RationalSimplexTile.carrier_singleton,e]⟩
            · obtain ⟨z,hzr,_⟩ := tuple_fibre_open_radius hc hx hp e
              let t : Face := ⟨affineSignCode (tupleAffineForm 1) z.1,
                hzr.1.1,hzr.1.2,⟨z.1,rfl⟩⟩
              obtain ⟨j,hj⟩ := ((hv t).2.1 z.1).mp (show z.1∈S t.val from rfl)
              exact ⟨some ⟨t,j⟩,(hC t j).mpr ⟨z.1,hj,z.2,hzr.2⟩⟩
          · rintro ⟨j,hj⟩
            cases j with
            | none =>
              have he : p=x := by simpa [V,RationalSimplexTile.carrier_singleton] using hj
              rwa [he]
            | some tj =>
              obtain ⟨t,j⟩ := tj
              obtain ⟨z,hzv,a,ha,rfl⟩ := (hC t j).mp hj
              have hZ : z∈W s := by
                apply mem_weak_sign_iff_specializes.mpr
                rw [hFaceMem t ⟨j,hzv⟩]
                exact t.property.1
              exact lineMap_mem_tuple_fibre hx hZ ⟨ha.1.le,ha.2.le⟩ ha.2
        · intro j k hjk
          apply Set.disjoint_left.mpr
          intro p hp h'p
          have data (tj : Σ t : Face, Fin (N t)) (hp : p∈(V (some tj)).carrier) :
              ∃ z : TupleSpace r,∃ a : ℝ,
                z∈(v tj.1 tj.2).carrier ∧ affineSignCode (tupleAffineForm 1) z=tj.1.val ∧
                a∈Ioo (0:ℝ) 1 ∧ AffineMap.lineMap x z a=p := by
            obtain ⟨z,hz,a,ha,he⟩ := (hC tj.1 tj.2).mp hp
            exact ⟨z,a,hz,hFaceMem tj.1 ⟨tj.2,hz⟩,ha,he⟩
          cases j with
          | none =>
            have p_eq : p=x := by simpa [V,RationalSimplexTile.carrier_singleton] using hp
            cases k with
            | none => exact hjk rfl
            | some k =>
              obtain ⟨z,a,_,hco,ha,he⟩ := data k h'p
              exact tuple_radius_not_centre hx (hco.symm ▸ k.1.property.2.1) ha.1 (he.trans p_eq)
          | some j =>
            obtain ⟨z,a,hz,hco,ha,he⟩ := data j hp
            have hnZ : affineSignCode (tupleAffineForm 1) z≠s := hco.symm ▸ j.1.property.2.1
            have hne : x≠p := fun hp => tuple_radius_not_centre hx hnZ ha.1 (he.trans hp.symm)
            cases k with
            | none =>
              exact hne (by simpa [V,RationalSimplexTile.carrier_singleton,eq_comm] using h'p)
            | some k =>
              obtain ⟨z',a',hz',hco',ha',he'⟩ := data k h'p
              have hZ : signSpecializes (affineSignCode (tupleAffineForm 1) z) s := hco.symm ▸ j.1.property.1
              have hZ' : signSpecializes (affineSignCode (tupleAffineForm 1) z') s ∧
                  affineSignCode (tupleAffineForm 1) z'≠s :=
                hco'.symm ▸ ⟨k.1.property.1,k.1.property.2.1⟩
              have hpS : p∈S s := by
                rw [← he]
                exact lineMap_mem_tuple_fibre hx (mem_weak_sign_iff_specializes.mpr hZ)
                  ⟨ha.1.le,ha.2.le⟩ ha.2
              obtain ⟨w,_,hu⟩ := tuple_fibre_open_radius hc hx hpS hne
              have heq : (z,a)=(z',a') :=
                (hu (z,a) ⟨⟨hZ,hnZ⟩,ha,he⟩).trans (hu (z',a') ⟨hZ',ha',he'⟩).symm
              have hzEq : z=z' := congrArg Prod.fst heq
              have htEq : j.1=k.1 := Subtype.ext (hco.symm.trans (hzEq ▸ hco'))
              obtain ⟨t,j⟩ := j
              obtain ⟨t',k⟩ := k
              change t=t' at htEq
              subst t'
              have hjne : j≠k := fun e => hjk (by cases e; rfl)
              exact Set.disjoint_left.mp ((hv t).2.2 hjne) hz (hzEq.symm ▸ hz')
      let e := Fintype.equivFin I
      exact ⟨Fintype.card I,fun i => V (e.symm i),hPart.reindex e.symm⟩
  exact ind (card s) s rfl hc hS

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanTriangulationCheckpoint.lean =====
section
/-! A finite, disjoint rational open-simplex decomposition of every
nonempty compact cell of the actual Cyrusian–Kaplan sign arrangement.
The checkpoint gives exact geometry, not a count or monotonicity. -/
end

-- ===== from lean/Conjectures/CyrusianKaplanGapCorrespondence.lean =====
section
namespace CyrusianKaplan

open Finset

/-- An additive submonoid of the natural numbers with its actual
finite set of positive gaps. The specification does not impose
any artificial upper bound on the gaps. -/
structure GappedSemigroup where
  carrier : AddSubmonoid ℕ
  gaps : Finset ℕ
  mem_gap : ∀ n : ℕ,n∈gaps ↔ 0<n ∧ n∉carrier

namespace GappedSemigroup

def genus (S : GappedSemigroup) : ℕ := S.gaps.card

noncomputable def lowMembers (S : GappedSemigroup) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 S.genus).filter fun n=>n∈S.carrier

def highGaps (S : GappedSemigroup) : Finset ℕ :=
  S.gaps.filter fun n=>S.genus<n

theorem lowMembers_subset (S : GappedSemigroup) : S.lowMembers⊆Finset.Icc 1 S.genus := by
  classical
  exact Finset.filter_subset _ _

/-- The Frobenius bound, proved for every positive gap by reflecting
the semigroup members below it into the complementary finite set. -/
theorem gap_lt_twice_genus (S : GappedSemigroup) (z : ℕ) (hz : z∈S.gaps) :
    z<2*S.genus := by
  classical
  let T := Finset.range (z+1)
  let U := T.filter fun n=>n∈S.carrier
  let V := T.filter fun n=>n∉S.carrier
  have hx : z∉S.carrier := ((S.mem_gap z).mp hz).2
  have hRef : U.card≤V.card := by
    apply Finset.card_le_card_of_injOn (fun n=>z-n)
    · intro a ha
      have ⟨haT,haS⟩ : a∈T∧a∈S.carrier := Finset.mem_filter.mp ha
      have haZ : a≤z := Nat.lt_succ_iff.mp (Finset.mem_range.mp haT)
      change z-a∈V
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega),?_⟩
      intro ha'
      have h := S.carrier.add_mem ha' haS
      rw [Nat.sub_add_cancel haZ] at h
      exact hx h
    · intro a ha b hb he
      have haZ : a≤z := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have hbZ : b≤z := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
      change z-a=z-b at he
      omega
  have hPart : U.card+V.card=z+1 := by
    simpa only [U,V,T,Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s:=T) (fun n=>n∈S.carrier))
  have hV : V.card≤S.genus := by
    apply Finset.card_le_card
    intro n hn
    refine (S.mem_gap n).mpr ⟨?_,(Finset.mem_filter.mp hn).2⟩
    by_contra! h
    exact (Finset.mem_filter.mp hn).2 (by simpa only [Nat.eq_zero_of_le_zero h] using S.carrier.zero_mem)
  omega

theorem highGaps_subset (S : GappedSemigroup) : S.highGaps⊆Finset.Ioo S.genus (2*S.genus) := by
  intro n hn
  have ⟨hGap,hHigh⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_Ioo.mpr ⟨hHigh,S.gap_lt_twice_genus n hGap⟩

/-- There are exactly as many gaps above genus as positive
members at or below genus. -/
theorem card_highGaps_eq_card_lowMembers (S : GappedSemigroup) :
    S.highGaps.card=S.lowMembers.card := by
  classical
  let L := (Finset.Icc 1 S.genus).filter fun n=>n∉S.carrier
  have hLow : S.lowMembers.card+L.card=S.genus := by
    simpa [lowMembers,L,Nat.card_Icc] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.Icc 1 S.genus) (fun n=>n∈S.carrier))
  have hFilter : S.gaps.filter (fun n=>¬S.genus<n)=L := by
    ext n
    simp only [L,Finset.mem_filter,S.mem_gap,not_lt,Finset.mem_Icc]
    exact ⟨fun ⟨⟨h₁,h₂⟩,h₃⟩=>⟨⟨h₁,h₃⟩,h₂⟩,fun ⟨⟨h₁,h₂⟩,h₃⟩=>⟨⟨h₁,h₃⟩,h₂⟩⟩
  have hHigh : S.highGaps.card+L.card=S.genus := by
    rw [← hFilter]
    exact Finset.card_filter_add_card_filter_not (s:=S.gaps) (fun n=>S.genus<n)
  omega

/-- The low/high encoding recovers actual membership, not a
surrogate statistic. -/
theorem mem_iff_encoded (S : GappedSemigroup) (n : ℕ) :
    n∈S.carrier ↔ EncodedMember S.genus S.highGaps S.lowMembers n := by
  classical
  by_cases hn : n=0
  · subst n
    exact iff_of_true S.carrier.zero_mem (encodedMember_zero _ _ _)
  · have hp : 0<n := Nat.pos_of_ne_zero hn
    have h1 : 1≤n := hp
    by_cases hl : n≤S.genus
    · simp [EncodedMember,lowMembers,hl,h1,hn,not_lt_of_ge hl]
    · have hH : S.genus<n := lt_of_not_ge hl
      simp [EncodedMember,highGaps,hl,hn,hH,S.mem_gap,hp]

theorem encodingTests (S : GappedSemigroup) : EncodingTests S.genus S.highGaps S.lowMembers := by
  apply (encodedMember_add_closed_iff S.genus S.highGaps S.lowMembers
    S.highGaps_subset S.lowMembers_subset).mp
  intro x y hx hy
  exact (S.mem_iff_encoded _).mp (S.carrier.add_mem
    ((S.mem_iff_encoded _).mpr hx) ((S.mem_iff_encoded _).mpr hy))

end GappedSemigroup

def decodeEncoding (g : ℕ) (A B : Finset ℕ)
    (hA : A⊆Finset.Ioo g (2*g)) (hB : B⊆Finset.Icc 1 g)
    (hT : EncodingTests g A B) : GappedSemigroup where
  carrier := encodedSubmonoid g A B hA hB hT
  gaps := encodedGaps g A B
  mem_gap := mem_encodedGaps_iff g A B hA

theorem decodeEncoding_genus (g : ℕ) (A B : Finset ℕ)
    (hA : A⊆Finset.Ioo g (2*g)) (hB : B⊆Finset.Icc 1 g)
    (hT : EncodingTests g A B) (hCard : A.card=B.card) :
    (decodeEncoding g A B hA hB hT).genus=g :=
  encodedGaps_card g A B hA hB hCard

/-- Every actual gapped additive submonoid is recovered by encoding
it and reconstructing the resulting carrier. -/
theorem encode_decode_carrier (S : GappedSemigroup) :
    (decodeEncoding S.genus S.highGaps S.lowMembers S.highGaps_subset
      S.lowMembers_subset S.encodingTests).carrier=S.carrier := by
  ext n
  exact (S.mem_iff_encoded n).symm

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanEncodingEquivalence.lean =====
section
namespace CyrusianKaplan

open Finset

/-- The precise two finite sets of size r from the written encoding. -/
structure IntegerEncoding (g r : ℕ) where
  highGaps : Finset ℕ
  lowMembers : Finset ℕ
  highBounds : highGaps⊆Finset.Ioo g (2*g)
  lowBounds : lowMembers⊆Finset.Icc 1 g
  highCard : highGaps.card=r
  lowCard : lowMembers.card=r
  tests : EncodingTests g highGaps lowMembers

abbrev ExactGenusIndexClass (g r : ℕ) :=
  {S : GappedSemigroup // S.genus=g ∧ S.lowMembers.card=r}

theorem GappedSemigroup.eq_of_carrier_eq {S T : GappedSemigroup} (h : S.carrier=T.carrier) :
    S=T := by
  have hg : S.gaps=T.gaps := by
    ext n
    rw [S.mem_gap,T.mem_gap,h]
  cases S
  cases T
  congr

theorem IntegerEncoding.eq_of_parts {g r : ℕ} {A B : IntegerEncoding g r}
    (h₁ : A.highGaps=B.highGaps) (h₂ : A.lowMembers=B.lowMembers) : A=B := by
  cases A
  cases B
  congr

noncomputable def toEncoding {g r : ℕ} (S : ExactGenusIndexClass g r) :
    IntegerEncoding g r where
  highGaps := S.val.highGaps
  lowMembers := S.val.lowMembers
  highBounds := by
    have h := S.val.highGaps_subset
    rwa [S.property.1] at h
  lowBounds := by
    have h := S.val.lowMembers_subset
    rwa [S.property.1] at h
  highCard := S.val.card_highGaps_eq_card_lowMembers.trans S.property.2
  lowCard := S.property.2
  tests := by
    have h := S.val.encodingTests
    rwa [S.property.1] at h

def decoded {g r : ℕ} (E : IntegerEncoding g r) : GappedSemigroup :=
  decodeEncoding g E.highGaps E.lowMembers E.highBounds E.lowBounds E.tests

theorem decoded_genus {g r : ℕ} (E : IntegerEncoding g r) :
    (decoded E).genus=g :=
  decodeEncoding_genus _ _ _ _ _ _ (E.highCard.trans E.lowCard.symm)

theorem decoded_lowMembers {g r : ℕ} (E : IntegerEncoding g r) :
    (decoded E).lowMembers=E.lowMembers := by
  classical
  ext n
  change n∈(Finset.Icc 1 (decoded E).genus).filter
    (fun x=>EncodedMember g E.highGaps E.lowMembers x)↔n∈E.lowMembers
  rw [decoded_genus]
  constructor
  · intro hn
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hn
    have hp := Finset.mem_Icc.mp hi
    rcases hm with hz|⟨_,hb⟩|⟨hgt,_⟩
    · omega
    · exact hb
    · omega
  · intro h
    exact Finset.mem_filter.mpr ⟨E.lowBounds h,encodedMember_of_low_mem E.lowBounds h⟩

theorem decoded_highGaps {g r : ℕ} (E : IntegerEncoding g r) :
    (decoded E).highGaps=E.highGaps := by
  ext n
  change n∈((Finset.Icc 1 g\E.lowMembers)∪E.highGaps).filter
    (fun x=>(decoded E).genus<x)↔n∈E.highGaps
  rw [decoded_genus]
  constructor
  · intro hn
    obtain ⟨h,hh⟩ := Finset.mem_filter.mp hn
    rcases Finset.mem_union.mp h with hlo|hhi
    · exact ((not_lt_of_ge (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlo).1).2) hh).elim
    · exact hhi
  · intro hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr hn),
      (Finset.mem_Ioo.mp (E.highBounds hn)).1⟩

/-- A bijection of actual numerical semigroups of genus g and
positive-low-member count r with the admissible finite
encodings, without assuming large genus. -/
noncomputable def exact_genus_index_encoding_equiv (g r : ℕ) :
    ExactGenusIndexClass g r ≃ IntegerEncoding g r where
  toFun := toEncoding
  invFun E := ⟨decoded E,decoded_genus E,(congrArg Finset.card (decoded_lowMembers E)).trans E.lowCard⟩
  left_inv S := by
    apply Subtype.ext
    apply GappedSemigroup.eq_of_carrier_eq
    ext n
    change EncodedMember g S.val.highGaps S.val.lowMembers n↔n∈S.val.carrier
    have h := (S.val.mem_iff_encoded n).symm
    rwa [S.property.1] at h
  right_inv E := IntegerEncoding.eq_of_parts (decoded_highGaps E) (decoded_lowMembers E)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanOrdinarizationStep.lean =====
section
namespace CyrusianKaplan

open Finset

namespace GappedSemigroup

private theorem max_gap_of_high (S : GappedSemigroup) {F : ℕ} (hF : F∈S.highGaps)
    (hBig : ∀ n∈S.highGaps,n≤F) :
    ∀ n∈S.gaps,n≤F := by
  intro n hn
  by_cases h : S.genus<n
  · exact hBig n (Finset.mem_filter.mpr ⟨hn,h⟩)
  · exact (le_of_not_gt h).trans (Finset.mem_filter.mp hF).2.le

private theorem min_positive_of_low (S : GappedSemigroup) {m : ℕ} (hm : m∈S.lowMembers)
    (hSmall : ∀ n∈S.lowMembers,m≤n) :
    ∀ n,0<n→n∈S.carrier→m≤n := by
  classical
  intro n hn hS
  by_cases h : n≤S.genus
  · apply hSmall
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hn,h⟩,hS⟩
  · exact ((Finset.mem_Icc.mp (S.lowMembers_subset hm)).2).trans (le_of_not_ge h)

private theorem erase_encoding_member_iff (S : GappedSemigroup) {m F : ℕ}
    (hm : m∈S.lowMembers) (hF : F∈S.highGaps) (n : ℕ) :
    EncodedMember S.genus (S.highGaps.erase F) (S.lowMembers.erase m) n ↔
      (n∈S.carrier ∨ n=F) ∧ n≠m := by
  classical
  have hm0 := (Finset.mem_Icc.mp (S.lowMembers_subset hm)).1
  have hmG := (Finset.mem_Icc.mp (S.lowMembers_subset hm)).2
  have hFG := (Finset.mem_filter.mp hF).2
  rw [S.mem_iff_encoded n]
  by_cases hn : n=0
  · subst n
    simp [EncodedMember,show 0≠m by omega]
  · by_cases hG : n≤S.genus
    · have hne : n≠F := by omega
      simp only [EncodedMember,hn,hG,not_lt_of_ge hG,Finset.mem_erase,hne,false_or,
        true_and,false_and,or_false]
      exact and_comm
    · have hG' : S.genus<n := by omega
      have hne : n≠m := by omega
      by_cases hnF : n=F
      · subst n
        exact iff_of_true (Or.inr (Or.inr ⟨hFG,fun h=>(Finset.mem_erase.mp h).1 rfl⟩))
          ⟨Or.inr rfl,by omega⟩
      · simp [EncodedMember,hn,hG,hG',hne,hnF]

/-- The literal ordinarization step deletes the smallest positive
semigroup member and inserts the largest gap. Its genus is preserved
and the positive low-member count decreases by exactly one. -/
theorem exists_ordinarization_step (S : GappedSemigroup) (hN : S.lowMembers.Nonempty) :
    ∃ T : GappedSemigroup, ∃ m F : ℕ,
      0< m ∧ m∈S.carrier ∧ (∀ n,0<n→n∈S.carrier→m≤n) ∧
      F∈S.gaps ∧ (∀ n∈S.gaps,n≤F) ∧
      T.genus=S.genus ∧ T.lowMembers.card+1=S.lowMembers.card ∧
      (∀ n : ℕ,n∈T.carrier↔(n∈S.carrier∨n=F)∧n≠m) := by
  classical
  have hA : S.highGaps.Nonempty := by
    apply Finset.card_pos.mp
    rw [S.card_highGaps_eq_card_lowMembers]
    exact Finset.card_pos.mpr hN
  let m := S.lowMembers.min' hN
  let F := S.highGaps.max' hA
  have hm : m∈S.lowMembers := Finset.min'_mem _ _
  have hF : F∈S.highGaps := Finset.max'_mem _ _
  have hml := (Finset.mem_Icc.mp (S.lowMembers_subset hm)).1
  have hmS : m∈S.carrier := (Finset.mem_filter.mp hm).2
  have hmin : ∀ n,0<n→n∈S.carrier→m≤n :=
    S.min_positive_of_low hm (fun n h=>Finset.min'_le _ _ h)
  have hmax : ∀ n∈S.gaps,n≤F :=
    S.max_gap_of_high hF (fun n h=>Finset.le_max' _ _ h)
  have hmF : m<F := ((Finset.mem_Icc.mp (S.lowMembers_subset hm)).2).trans_lt
    (Finset.mem_filter.mp hF).2
  let A := S.highGaps.erase F
  let B := S.lowMembers.erase m
  have hAS : A⊆Finset.Ioo S.genus (2*S.genus) :=
    (Finset.erase_subset _ _).trans S.highGaps_subset
  have hBS : B⊆Finset.Icc 1 S.genus :=
    (Finset.erase_subset _ _).trans S.lowMembers_subset
  have he (n : ℕ) : EncodedMember S.genus A B n↔(n∈S.carrier∨n=F)∧n≠m :=
    S.erase_encoding_member_iff hm hF n
  have hi : (∀ x y,EncodedMember S.genus A B x→EncodedMember S.genus A B y→
      EncodedMember S.genus A B (x+y)) := by
    intro x y hx hy
    by_cases hx0 : x=0
    · simpa only [hx0,zero_add] using hy
    by_cases hy0 : y=0
    · simpa only [hy0,add_zero] using hx
    obtain ⟨hx,_⟩ := (he x).mp hx
    obtain ⟨hy,_⟩ := (he y).mp hy
    have hxpos : 0<x := Nat.pos_of_ne_zero hx0
    have hypos : 0<y := Nat.pos_of_ne_zero hy0
    have hTop (u : ℕ) (hu : F<u) : u∈S.carrier := by
      by_contra h
      have hz := hmax u ((S.mem_gap u).mpr ⟨by omega,h⟩)
      omega
    apply (he (x+y)).mpr
    rcases hx with hxS|hxF
    · rcases hy with hyS|hyF
      · exact ⟨Or.inl (S.carrier.add_mem hxS hyS),by
          have h := hmin x hxpos hxS
          omega⟩
      · exact ⟨Or.inl (hTop _ (by omega)),by omega⟩
    · exact ⟨Or.inl (hTop _ (by omega)),by omega⟩
  have hT := (encodedMember_add_closed_iff S.genus A B hAS hBS).mp hi
  let T := decodeEncoding S.genus A B hAS hBS hT
  have hC : A.card=B.card := by
    unfold A B
    rw [Finset.card_erase_of_mem hF,Finset.card_erase_of_mem hm,S.card_highGaps_eq_card_lowMembers]
  have hG : T.genus=S.genus := decodeEncoding_genus _ _ _ _ _ _ hC
  have hB : T.lowMembers=B := by
    ext n
    change n∈(Finset.Icc 1 T.genus).filter (fun a=>EncodedMember S.genus A B a)↔n∈B
    rw [hG]
    constructor
    · intro hn
      obtain ⟨hInt,hMem⟩ := Finset.mem_filter.mp hn
      have hBox := Finset.mem_Icc.mp hInt
      rcases hMem with hz|⟨_,h⟩|⟨hg,_⟩
      · omega
      · exact h
      · omega
    · intro hn
      exact Finset.mem_filter.mpr ⟨hBS hn,encodedMember_of_low_mem hBS hn⟩
  refine ⟨T,m,F,by omega,hmS,hmin,(Finset.mem_filter.mp hF).1,hmax,hG,?_,he⟩
  rw [hB]
  unfold B
  rw [Finset.card_erase_of_mem hm]
  have hCard := Finset.card_pos.mpr hN
  omega

end GappedSemigroup
end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanOrdinarizationCount.lean =====
section
namespace CyrusianKaplan

open Finset

def GappedSemigroup.IsOrdinary (S : GappedSemigroup) : Prop :=
  ∀ n : ℕ,n∈S.carrier ↔ n=0 ∨ S.genus<n

theorem GappedSemigroup.ordinary_iff_lowMembers_card_zero (S : GappedSemigroup) :
    S.IsOrdinary ↔ S.lowMembers.card=0 := by
  classical
  constructor
  · intro h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    have hIn := Finset.mem_Icc.mp (S.lowMembers_subset hn)
    rcases (h n).mp (Finset.mem_filter.mp hn).2 with h0|hG <;> omega
  · intro h
    have hB := Finset.card_eq_zero.mp h
    have hA : S.highGaps=∅ := Finset.card_eq_zero.mp
      (S.card_highGaps_eq_card_lowMembers.trans h)
    intro n
    rw [S.mem_iff_encoded n,hA,hB]
    simp [EncodedMember]

/-- A literal step in the ordinarization tree, using only the
extremal member and gap and the changed carrier. Genus preservation
and the member-count change are conclusions, not fields. -/
structure OrdinarizationStep (S T : GappedSemigroup) : Prop where
  nonordinary : S.lowMembers.Nonempty
  transform : ∃ m F : ℕ,0< m ∧ m∈S.carrier ∧
    (∀ n,0<n→n∈S.carrier→m≤n) ∧
    F∈S.gaps ∧ (∀ n∈S.gaps,n≤F) ∧
    (∀ n : ℕ,n∈T.carrier↔(n∈S.carrier∨n=F)∧n≠m)

theorem OrdinarizationStep.genus_and_count {S T : GappedSemigroup}
    (h : OrdinarizationStep S T) :
    T.genus=S.genus ∧ T.lowMembers.card+1=S.lowMembers.card := by
  classical
  obtain ⟨m,F,hm,hmS,hMin,hF,hMax,hMem⟩ := h.transform
  have hgap : T.gaps=insert m (S.gaps.erase F) := by
    ext n
    rw [T.mem_gap,hMem,Finset.mem_insert,Finset.mem_erase,S.mem_gap]
    by_cases hnm : n=m
    · subst n
      simp [hm]
    · by_cases hnF : n=F
      · subst n
        have hmF : F≠m := hnm
        simp [hmF]
      · simp [hnm,hnF]
  have hmG : m∉S.gaps.erase F := by
    intro h'
    exact ((S.mem_gap _).mp (Finset.mem_erase.mp h').2).2 hmS
  have hG : T.genus=S.genus := by
    unfold GappedSemigroup.genus
    rw [hgap,Finset.card_insert_of_notMem hmG,Finset.card_erase_of_mem hF]
    have hP := Finset.card_pos.mpr ⟨F,hF⟩
    omega
  have hf : S.genus<F := by
    have hP : S.highGaps.Nonempty := by
      apply Finset.card_pos.mp
      rw [S.card_highGaps_eq_card_lowMembers]
      exact Finset.card_pos.mpr h.nonordinary
    obtain ⟨g,hg⟩ := hP
    exact (Finset.mem_filter.mp hg).2.trans_le (hMax g (Finset.mem_filter.mp hg).1)
  have hm' : m∈S.lowMembers := by
    obtain ⟨j,hj⟩ := h.nonordinary
    have hi := Finset.mem_Icc.mp (S.lowMembers_subset hj)
    have hjS := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm,(hMin j hi.1 hjS).trans hi.2⟩,hmS⟩
  have he : T.lowMembers=S.lowMembers.erase m := by
    ext n
    simp only [GappedSemigroup.lowMembers,Finset.mem_filter,Finset.mem_erase,Finset.mem_Icc,hG,hMem]
    by_cases hn : n≤S.genus
    · have hN : n≠F := by omega
      simp only [hN,hn,and_true]
      tauto
    · simp [hn]
  refine ⟨hG,?_⟩
  rw [he,Finset.card_erase_of_mem hm']
  have hP := Finset.card_pos.mpr h.nonordinary
  omega

inductive OrdinarizationPath : GappedSemigroup → ℕ → GappedSemigroup → Prop
  | nil (S : GappedSemigroup) : OrdinarizationPath S 0 S
  | cons {S T U : GappedSemigroup} {k : ℕ} :
      OrdinarizationStep S T → OrdinarizationPath T k U →
        OrdinarizationPath S (k+1) U

theorem OrdinarizationPath.length_eq_count_difference {S T : GappedSemigroup} {k : ℕ}
    (h : OrdinarizationPath S k T) : S.lowMembers.card=T.lowMembers.card+k := by
  induction h with
  | nil S => simp
  | cons hStep _ ih =>
      have hD := hStep.genus_and_count.2
      omega

/-- Any ordinarization path to the ordinary semigroup has exactly
as many steps as the initial number of positive low members. -/
theorem ordinary_path_length_eq_lowMembers {S T : GappedSemigroup} {k : ℕ}
    (h : OrdinarizationPath S k T) (hT : T.IsOrdinary) : k=S.lowMembers.card := by
  have hCount := h.length_eq_count_difference
  rw [(T.ordinary_iff_lowMembers_card_zero).mp hT,zero_add] at hCount
  exact hCount.symm

/-- A path of the specified length exists for every numerical
semigroup; hence the model's encoded index is the literal tree
distance, including the ordinary case. -/
theorem exists_path_to_ordinary (S : GappedSemigroup) :
    ∃ T : GappedSemigroup,T.IsOrdinary∧OrdinarizationPath S S.lowMembers.card T := by
  generalize hK : S.lowMembers.card=k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
      by_cases hz : k=0
      · refine ⟨S,(S.ordinary_iff_lowMembers_card_zero).mpr (hK.trans hz),?_⟩
        rw [hz]
        exact OrdinarizationPath.nil S
      · have hN : S.lowMembers.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨U,m,F,hm,hmS,hMin,hF,hMax,_,hDec,hMem⟩ := S.exists_ordinarization_step hN
        have hStep : OrdinarizationStep S U := ⟨hN,m,F,hm,hmS,hMin,hF,hMax,hMem⟩
        obtain ⟨T,hOrd,hPath⟩ := ih U.lowMembers.card (by omega) U rfl
        refine ⟨T,hOrd,?_⟩
        have he : U.lowMembers.card+1=k := hDec.trans hK
        rw [← he]
        exact OrdinarizationPath.cons hStep hPath

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanExactCount.lean =====
section
namespace CyrusianKaplan

open Finset

/-- Actual finite pairs (high gaps, low members) with the two
addition tests, for every genus and index. -/
noncomputable def admissibleEncodingPairs (g r : ℕ) : Finset (Finset ℕ × Finset ℕ) := by
  classical
  exact (((Finset.Ioo g (2*g)).powersetCard r) ×ˢ ((Finset.Icc 1 g).powersetCard r)).filter
    (fun z=>EncodingTests g z.1 z.2)

theorem mem_admissibleEncodingPairs_iff (g r : ℕ) (A B : Finset ℕ) :
    (A,B)∈admissibleEncodingPairs g r ↔
    (A⊆Finset.Ioo g (2*g) ∧ A.card=r) ∧
    (B⊆Finset.Icc 1 g ∧ B.card=r) ∧ EncodingTests g A B := by
  classical
  simp only [admissibleEncodingPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_powersetCard]
  exact and_assoc

noncomputable def admissibleEncodingPairs_equiv (g r : ℕ) :
    IntegerEncoding g r ≃ ↥(admissibleEncodingPairs g r) where
  toFun E := ⟨(E.highGaps,E.lowMembers),
    (mem_admissibleEncodingPairs_iff g r E.highGaps E.lowMembers).mpr
      ⟨⟨E.highBounds,E.highCard⟩,⟨E.lowBounds,E.lowCard⟩,E.tests⟩⟩
  invFun p := by
    have h := (mem_admissibleEncodingPairs_iff g r p.val.1 p.val.2).mp p.property
    exact ⟨p.val.1,p.val.2,h.1.1,h.2.1.1,h.1.2,h.2.1.2,h.2.2⟩
  left_inv := by intro E; cases E; rfl
  right_inv := by intro E; apply Subtype.ext; rfl

abbrev ExactOrdinarizationClass (g r : ℕ) :=
  {S : GappedSemigroup // S.genus=g ∧ ∃ T : GappedSemigroup,
    T.IsOrdinary ∧ OrdinarizationPath S r T}

theorem exact_ordinarization_index_iff (S : GappedSemigroup) (r : ℕ) :
    (∃ T : GappedSemigroup,T.IsOrdinary ∧ OrdinarizationPath S r T) ↔
      S.lowMembers.card=r := by
  constructor
  · rintro ⟨T,hT,hP⟩
    exact (ordinary_path_length_eq_lowMembers hP hT).symm
  · intro h
    rw [← h]
    exact exists_path_to_ordinary S

noncomputable def exact_ordinarization_encoding_equiv (g r : ℕ) :
    ExactOrdinarizationClass g r ≃ ↥(admissibleEncodingPairs g r) := by
  let E : ExactOrdinarizationClass g r ≃ ExactGenusIndexClass g r :=
    { toFun := fun S=>⟨S.val,S.property.1,
        (exact_ordinarization_index_iff S.val r).mp S.property.2⟩
      invFun := fun S=>⟨S.val,S.property.1,
        (exact_ordinarization_index_iff S.val r).mpr S.property.2⟩
      left_inv := by intro S; apply Subtype.ext; rfl
      right_inv := by intro S; apply Subtype.ext; rfl }
  exact E.trans ((exact_genus_index_encoding_equiv g r).trans (admissibleEncodingPairs_equiv g r))

/-- Exact cardinality bridge for the count n_{g,r}. No limiting or
large-genus hypothesis enters, and the class uses the actual
ordinarization step rather than a surrogate index. -/
theorem exact_ordinarization_count (g r : ℕ) :
    Nat.card (ExactOrdinarizationClass g r)=(admissibleEncodingPairs g r).card := by
  rw [Nat.card_congr (exact_ordinarization_encoding_equiv g r),Nat.card_eq_fintype_card, Fintype.card_coe]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanDilation.lean =====
section
namespace CyrusianKaplan

open Finset

private theorem nat_cast_box_A_iff (g : ℕ) (A : Finset ℕ) :
    (∀ a∈A.map natRealEmbedding,(g:ℝ)<a ∧ a<2*(g:ℝ))↔
      A⊆Finset.Ioo g (2*g) := by
  constructor
  · intro h n hn
    have hmem : (n:ℝ)∈A.map natRealEmbedding := Finset.mem_map.mpr ⟨n,hn,rfl⟩
    have he := h (n:ℝ) hmem
    exact Finset.mem_Ioo.mpr ⟨by exact_mod_cast he.1,by exact_mod_cast he.2⟩
  · intro h x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hx
    have ha := Finset.mem_Ioo.mp (h hn)
    change (g:ℝ)<(n:ℝ) ∧ (n:ℝ)<2*(g:ℝ)
    exact ⟨by exact_mod_cast ha.1,by exact_mod_cast ha.2⟩

private theorem nat_cast_box_B_iff (g : ℕ) (B : Finset ℕ) :
    (∀ b∈B.map natRealEmbedding,0<b ∧ b≤(g:ℝ))↔
      B⊆Finset.Icc 1 g := by
  constructor
  · intro h n hn
    have hmem : (n:ℝ)∈B.map natRealEmbedding := Finset.mem_map.mpr ⟨n,hn,rfl⟩
    have he := h (n:ℝ) hmem
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast he.1,by exact_mod_cast he.2⟩
  · intro h x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hx
    have hb := Finset.mem_Icc.mp (h hn)
    change (0:ℝ)<(n:ℝ) ∧ (n:ℝ)≤(g:ℝ)
    have hp : 0<n := hb.1
    exact ⟨by exact_mod_cast hp,by exact_mod_cast hb.2⟩

theorem mem_admissibleEncodingPairs_real_iff (g r : ℕ) (A B : Finset ℕ) :
    (A,B)∈admissibleEncodingPairs g r ↔
      RealAdmissibleEncoding (g:ℝ) r (A.map natRealEmbedding) (B.map natRealEmbedding) := by
  rw [mem_admissibleEncodingPairs_iff]
  unfold RealAdmissibleEncoding
  rw [Finset.card_map,Finset.card_map,nat_cast_box_A_iff,nat_cast_box_B_iff]
  constructor
  · rintro ⟨⟨hA,hAC⟩,⟨hB,hBC⟩,hT⟩
    exact ⟨hAC,hBC,hA,hB,(realEncodingTests_nat_iff g A B hA hB).mpr hT⟩
  · rintro ⟨hAC,hBC,hA,hB,hT⟩
    exact ⟨⟨hA,hAC⟩,⟨hB,hBC⟩,(realEncodingTests_nat_iff g A B hA hB).mp hT⟩

/-- The actual integer encoding set at every positive genus is
obtained from the same genus-one real region by inverse scaling.
The strict boundary inequalities are preserved exactly. -/
theorem mem_admissibleEncodingPairs_normalized_iff (g r : ℕ) (hg : 0<g) (A B : Finset ℕ) :
    (A,B)∈admissibleEncodingPairs g r ↔
      RealAdmissibleEncoding 1 r
        ((A.map natRealEmbedding).map (positiveScaleEmbedding (g:ℝ)⁻¹
          (inv_pos.mpr (by exact_mod_cast hg))))
        ((B.map natRealEmbedding).map (positiveScaleEmbedding (g:ℝ)⁻¹
          (inv_pos.mpr (by exact_mod_cast hg)))) := by
  have hg' : (0:ℝ)<(g:ℝ) := by exact_mod_cast hg
  have h := realAdmissibleEncoding_scale_iff (c:=(g:ℝ)⁻¹) (g:=(g:ℝ))
    (inv_pos.mpr hg') r (A.map natRealEmbedding) (B.map natRealEmbedding)
  rw [inv_mul_cancel₀ hg'.ne'] at h
  exact (mem_admissibleEncodingPairs_real_iff g r A B).trans h.symm

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanTupleLattice.lean =====
section
namespace CyrusianKaplan

open Finset Set

private theorem indexedFinset_cast {r : ℕ} (a : Fin r → ℕ) :
    indexedFinset (fun i => (a i : ℝ)) = (indexedFinset a).map natRealEmbedding := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,rfl⟩ := (mem_indexedFinset_iff _ _).mp hx
    exact Finset.mem_map.mpr ⟨a i,(mem_indexedFinset_iff _ _).mpr ⟨i,rfl⟩,rfl⟩
  · intro hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨i,rfl⟩ := (mem_indexedFinset_iff _ _).mp hn
    exact (mem_indexedFinset_iff _ _).mpr ⟨i,rfl⟩

def natTupleCast (r : ℕ) (z : (Fin r → ℕ) × (Fin r → ℕ)) : TupleSpace r :=
  (fun i => z.1 i,fun i => z.2 i)

/-- Integer lattice points inside the positivity box are exactly
lifts of natural coordinate vectors. Using natural coordinates
does not alter the lattice-point count in this region. -/
def tupleLatticePoints (g r : ℕ) :=
  {z : TupleSpace r // z ∈ admissibleTupleRegion r (g:ℝ) ∧ z ∈ Set.range (natTupleCast r)}

theorem tupleCast_mem_iff (g r : ℕ) (a b : Fin r → ℕ) :
    natTupleCast r (a,b) ∈ admissibleTupleRegion r (g:ℝ) ↔
      StrictMono a ∧ StrictMono b ∧ (indexedFinset a,indexedFinset b) ∈ admissibleEncodingPairs g r := by
  unfold admissibleTupleRegion
  change (StrictMono (fun i => (a i:ℝ)) ∧ StrictMono (fun i => (b i:ℝ)) ∧
    RealAdmissibleEncoding (g:ℝ) r (indexedFinset (fun i => (a i:ℝ)))
      (indexedFinset (fun i => (b i:ℝ)))) ↔ _
  rw [indexedFinset_cast,indexedFinset_cast,← mem_admissibleEncodingPairs_real_iff]
  simp only [StrictMono,Nat.cast_lt]

noncomputable def fromEncodingPair (g r : ℕ) (p : ↥(admissibleEncodingPairs g r)) :
    tupleLatticePoints g r := by
  have hX := (mem_admissibleEncodingPairs_iff g r p.val.1 p.val.2).mp p.property
  have hA := hX.1
  have hB := hX.2.1
  let a := (sortedCoordinateEquiv r ℕ).symm ⟨p.val.1,hA.2⟩
  let b := (sortedCoordinateEquiv r ℕ).symm ⟨p.val.2,hB.2⟩
  have ea : indexedFinset a.val = p.val.1 :=
    congrArg Subtype.val ((sortedCoordinateEquiv r ℕ).apply_symm_apply ⟨p.val.1,hA.2⟩)
  have eb : indexedFinset b.val = p.val.2 :=
    congrArg Subtype.val ((sortedCoordinateEquiv r ℕ).apply_symm_apply ⟨p.val.2,hB.2⟩)
  refine ⟨natTupleCast r (a.val,b.val),(tupleCast_mem_iff g r _ _).mpr
    ⟨a.property,b.property,?_⟩,Set.mem_range_self _⟩
  rw [ea,eb]
  exact p.property

private noncomputable def toEncodingPair (g r : ℕ) (z : tupleLatticePoints g r) :
    ↥(admissibleEncodingPairs g r) := by
  let a := z.property.2.choose.1
  let b := z.property.2.choose.2
  have hz : natTupleCast r (a,b)=z.val := z.property.2.choose_spec
  have hm : natTupleCast r (a,b) ∈ admissibleTupleRegion r (g:ℝ) := hz ▸ z.property.1
  exact ⟨(indexedFinset a,indexedFinset b),((tupleCast_mem_iff g r a b).mp hm).2.2⟩

/-- Actual count-preserving equivalence to the fixed-dimensional
coordinate lattice, before applying any polytope counting theorem. -/
noncomputable def ordinarizationTupleLatticeEquiv (g r : ℕ) :
    ↥(admissibleEncodingPairs g r) ≃ tupleLatticePoints g r := by
  apply Equiv.ofBijective (fromEncodingPair g r)
  constructor
  · intro p q hpq
    have hc := congrArg Subtype.val hpq
    have hP := (mem_admissibleEncodingPairs_iff g r p.val.1 p.val.2).mp p.property
    have hQ := (mem_admissibleEncodingPairs_iff g r q.val.1 q.val.2).mp q.property
    let E := sortedCoordinateEquiv r ℕ
    let ap := E.symm ⟨p.val.1,hP.1.2⟩
    let bp := E.symm ⟨p.val.2,hP.2.1.2⟩
    let aq := E.symm ⟨q.val.1,hQ.1.2⟩
    let bq := E.symm ⟨q.val.2,hQ.2.1.2⟩
    change natTupleCast r (ap.val,bp.val) = natTupleCast r (aq.val,bq.val) at hc
    have ha : ap=aq := Subtype.ext (funext fun i =>
      Nat.cast_injective (congrFun (congrArg Prod.fst hc) i))
    have hb : bp=bq := Subtype.ext (funext fun i =>
      Nat.cast_injective (congrFun (congrArg Prod.snd hc) i))
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (E.symm.injective ha)
    · exact congrArg Subtype.val (E.symm.injective hb)
  · intro z
    let a := z.property.2.choose.1
    let b := z.property.2.choose.2
    have hz : natTupleCast r (a,b)=z.val := z.property.2.choose_spec
    have hm : natTupleCast r (a,b) ∈ admissibleTupleRegion r (g:ℝ) := hz ▸ z.property.1
    obtain ⟨ha,hb,hp⟩ := (tupleCast_mem_iff g r a b).mp hm
    let p : ↥(admissibleEncodingPairs g r) := ⟨(indexedFinset a,indexedFinset b),hp⟩
    refine ⟨p,Subtype.ext ?_⟩
    let E := sortedCoordinateEquiv r ℕ
    have ea := E.symm_apply_apply ⟨a,ha⟩
    have eb := E.symm_apply_apply ⟨b,hb⟩
    have h := (mem_admissibleEncodingPairs_iff g r p.val.1 p.val.2).mp p.property
    change natTupleCast r ((E.symm ⟨p.val.1,h.1.2⟩).val,
      (E.symm ⟨p.val.2,h.2.1.2⟩).val) = z.val
    change E.symm (⟨indexedFinset a,card_indexedFinset a ha⟩ : {A : Finset ℕ // A.card=r}) =
      ⟨a,ha⟩ at ea
    change E.symm (⟨indexedFinset b,card_indexedFinset b hb⟩ : {B : Finset ℕ // B.card=r}) =
      ⟨b,hb⟩ at eb
    change natTupleCast r ((E.symm ⟨indexedFinset a,card_indexedFinset a ha⟩).val,
      (E.symm ⟨indexedFinset b,card_indexedFinset b hb⟩).val) = z.val
    rw [ea,eb]
    exact hz

theorem exact_ordinarization_count_lattice (g r : ℕ) :
    Nat.card (ExactOrdinarizationClass g r)=Nat.card (tupleLatticePoints g r) :=
  Nat.card_congr ((exact_ordinarization_encoding_equiv g r).trans
    (ordinarizationTupleLatticeEquiv g r))

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanIntegerLattice.lean =====
section
namespace CyrusianKaplan

open Set

def integerTupleCast (r : ℕ) (z : (Fin r → ℤ) × (Fin r → ℤ)) : TupleSpace r :=
  (fun i => z.1 i,fun i => z.2 i)

/-- The ambient integer lattice is the full `ℤ^(2r)`. In this
actual region, positivity makes its intersection exactly the
natural-coordinate points already counted by the semigroup bijection. -/
theorem integer_lattice_iff_natural_in_admissible_region {g r : ℕ} {x : TupleSpace r}
    (hx : x ∈ admissibleTupleRegion r (g:ℝ)) :
    x ∈ Set.range (integerTupleCast r) ↔ x ∈ Set.range (natTupleCast r) := by
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨ha,hb,hreg⟩ := hx
    have hBox := (real_admissibility_iff_ordered_tuple_tests (g:ℝ)
      (fun i => (a i:ℝ)) (fun i => (b i:ℝ)) ha hb).mp hreg
    refine ⟨(fun i => (a i).toNat, fun i => (b i).toNat), Prod.ext ?_ ?_⟩
    · funext i
      have hp : (0:ℝ) ≤ (a i:ℝ) := (Nat.cast_nonneg g).trans (hBox.1 i).1.le
      have hi : 0≤a i := by exact_mod_cast hp
      change ((a i).toNat:ℝ)=(a i:ℝ)
      exact_mod_cast Int.toNat_of_nonneg hi
    · funext i
      have hp : (0:ℝ) ≤ (b i:ℝ) := (hBox.2.1 i).1.le
      have hi : 0≤b i := by exact_mod_cast hp
      change ((b i).toNat:ℝ)=(b i:ℝ)
      exact_mod_cast Int.toNat_of_nonneg hi
  · rintro ⟨⟨a,b⟩,rfl⟩
    refine ⟨(fun i => (a i:ℤ),fun i => (b i:ℤ)),Prod.ext ?_ ?_⟩
    · funext i
      exact Int.cast_natCast (a i)
    · funext i
      exact Int.cast_natCast (b i)

/-- Exact count at every genus of the ambient integer lattice
inside the actual ordered tuple region. -/
theorem exact_ordinarization_count_integer_lattice (g r : ℕ) :
    Nat.card (ExactOrdinarizationClass g r) =
      Nat.card {x : TupleSpace r //
        x ∈ admissibleTupleRegion r (g:ℝ) ∧ x ∈ Set.range (integerTupleCast r)} := by
  rw [exact_ordinarization_count_lattice]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  constructor
  · intro hx
    exact ⟨hx.1,(integer_lattice_iff_natural_in_admissible_region hx.1).mpr hx.2⟩
  · intro hx
    exact ⟨hx.1,(integer_lattice_iff_natural_in_admissible_region hx.1).mp hx.2⟩

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanTupleFlatten.lean =====
section
namespace CyrusianKaplan

def tupleFlatten (r : ℕ) (α : Type*) :
    ((Fin r→α) × (Fin r→α)) ≃ (Fin (r+r)→α) where
  toFun z := Fin.append z.1 z.2
  invFun z := (fun i => z (Fin.castAdd r i),fun i => z (Fin.natAdd r i))
  left_inv z := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv z := Fin.append_castAdd_natAdd

def tupleFlattenLinear (r : ℕ) : TupleSpace r ≃ₗ[ℝ] (Fin (r+r)→ℝ) where
  toEquiv := tupleFlatten r ℝ
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [tupleFlatten,Fin.append_left]
    · simp only [tupleFlatten, Fin.append_right, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  map_smul' a x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [tupleFlatten,Fin.append_left]
    · simp only [tupleFlatten, Fin.append_right, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]

theorem tupleFlatten_cast_int {r : ℕ} (z : (Fin r → ℤ) × (Fin r → ℤ)) (i : Fin (r+r)) :
    tupleFlattenLinear r (integerTupleCast r z) i = ((tupleFlatten r ℤ z i:ℤ):ℝ) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [tupleFlattenLinear,tupleFlatten,Fin.append_left,integerTupleCast]
  · change Fin.append (fun i => (z.1 i:ℝ)) (fun i => (z.2 i:ℝ)) (Fin.natAdd r j) =
      (Fin.append z.1 z.2 (Fin.natAdd r j):ℤ)
    rw [Fin.append_right,Fin.append_right]

theorem tupleFlatten_cast_rat {r : ℕ} (a b : Fin r→ℚ) (i : Fin (r+r)) :
    tupleFlattenLinear r ((fun j => (a j:ℝ)),fun j => (b j:ℝ)) i =
      (tupleFlatten r ℚ (a,b) i:ℝ) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [tupleFlattenLinear,tupleFlatten,Fin.append_left]
  · change Fin.append (fun i => (a i:ℝ)) (fun i => (b i:ℝ)) (Fin.natAdd r j) =
      (Fin.append a b (Fin.natAdd r j):ℚ)
    rw [Fin.append_right,Fin.append_right]

theorem integerTupleCast_injective (r : ℕ) : Function.Injective (integerTupleCast r) := by
  intro z z' h
  apply Prod.ext
  · exact funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst h) i)
  · exact funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd h) i)

theorem affineIndependent_tuple_fin_card_le {r n : ℕ} {p : Fin n→TupleSpace r}
    (hp : AffineIndependent ℝ p) : n≤r+r+1 := by
  have hp' := hp.card_le_finrank_succ
  rw [Fintype.card_fin] at hp'
  have hD : Module.finrank ℝ (TupleSpace r)=r+r := by
    rw [(tupleFlattenLinear r).finrank_eq,Module.finrank_pi_fintype]
    simp
  have hl := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
  rw [hD] at hl
  exact hp'.trans (Nat.add_le_add_right hl 1)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanOpenCone.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

abbrev CoefficientSpace (d : ℕ) := Fin d → ℝ

def naturalCoordinates {d : ℕ} (q : Fin d → ℕ) : CoefficientSpace d :=
  fun i => q i

/-- The integer part for a positive coefficient uses a strict lower
end and a weak upper end. For integral x>0 its remainder is 1,
not 0, as required for the open simplicial cone. -/
noncomputable def openCoefficientIntegerPart (x : ℝ) : ℕ := ⌈x⌉₊ - 1

theorem openCoefficientIntegerPart_bounds {x : ℝ} (hx : 0<x) :
    (openCoefficientIntegerPart x : ℝ)<x ∧ x≤(openCoefficientIntegerPart x : ℝ)+1 := by
  have h := Nat.one_le_ceil_iff.mpr hx
  have ha := (Nat.ceil_eq_iff (by omega : ⌈x⌉₊ ≠ 0)).mp rfl
  refine ⟨ha.1,ha.2.trans_eq ?_⟩
  rw [openCoefficientIntegerPart,Nat.cast_sub h,Nat.cast_one,sub_add_cancel]

theorem openCoefficientIntegerPart_add {x : ℝ} (hx : 0<x ∧ x≤1) (n : ℕ) :
    openCoefficientIntegerPart (x+(n:ℝ))=n := by
  have h : ⌈x+(n:ℝ)⌉₊ = n+1 := by
    apply (Nat.ceil_eq_iff (by omega : n+1≠0)).mpr
    constructor
    · rw [show n+1-1=n by omega]
      linarith [hx.1]
    · rw [Nat.cast_add,Nat.cast_one]
      linarith [hx.2]
  rw [openCoefficientIntegerPart,h,Nat.add_sub_cancel]

def openConeLatticePoints {d : ℕ} (P : AddSubgroup (CoefficientSpace d)) :=
  {x : CoefficientSpace d // x∈P ∧ ∀ i,0<x i}

def openFundamentalBoxPoints {d : ℕ} (P : AddSubgroup (CoefficientSpace d)) :=
  {x : CoefficientSpace d // x∈P ∧ ∀ i,0<x i ∧ x i≤1}

noncomputable def openConeNaturalPart {d : ℕ} (x : CoefficientSpace d) : Fin d → ℕ :=
  fun i => openCoefficientIntegerPart (x i)

/-- Unique lattice decomposition in coefficient space for an open
simplicial cone. P can be the pullback of the ambient integer
lattice along its injective ray-coordinate map. The lattice with
integer coefficients lies in that pullback for integral rays. -/
noncomputable def openConeLatticeDecomposition {d : ℕ}
    (P : AddSubgroup (CoefficientSpace d))
    (hP : ∀ n : Fin d → ℕ, naturalCoordinates n ∈ P) :
    openConeLatticePoints P ≃ (Fin d → ℕ) × openFundamentalBoxPoints P where
  toFun x :=
    ⟨openConeNaturalPart x.val,⟨x.val-naturalCoordinates (openConeNaturalPart x.val),
      P.sub_mem x.property.1 (hP _),fun i => by
        have h := openCoefficientIntegerPart_bounds (x.property.2 i)
        change 0 < x.val i-(openCoefficientIntegerPart (x.val i):ℝ) ∧
          x.val i-(openCoefficientIntegerPart (x.val i):ℝ)≤1
        exact ⟨by linarith [h.1],by linarith [h.2]⟩⟩⟩
  invFun v :=
    ⟨v.2.val+naturalCoordinates v.1,P.add_mem v.2.property.1 (hP _),fun i => by
      exact add_pos_of_pos_of_nonneg (v.2.property.2 i).1 (Nat.cast_nonneg _)⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv v := by
    have h : openConeNaturalPart (v.2.val+naturalCoordinates v.1)=v.1 := by
      funext i
      exact openCoefficientIntegerPart_add (v.2.property.2 i) (v.1 i)
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change v.2.val+naturalCoordinates v.1-
        naturalCoordinates (openConeNaturalPart (v.2.val+naturalCoordinates v.1))=v.2.val
      rw [h,add_sub_cancel_right]

/-- The linear height is split exactly into its finite-box
contribution and the unrestricted nonnegative ray powers. -/
theorem weighted_height_lattice_decomposition {d : ℕ} (w : Fin d → ℝ)
    (P : AddSubgroup (CoefficientSpace d)) (hP : ∀ n : Fin d → ℕ,naturalCoordinates n∈P)
    (x : openConeLatticePoints P) :
    (∑ i, w i*x.val i) =
      (∑ i, w i*((openConeLatticeDecomposition P hP x).1 i : ℝ)) +
        ∑ i, w i*(openConeLatticeDecomposition P hP x).2.val i := by
  let v := openConeLatticeDecomposition P hP x
  have h := congrArg Subtype.val ((openConeLatticeDecomposition P hP).symm_apply_apply x)
  change v.2.val+naturalCoordinates v.1=x.val at h
  change (∑ i,w i*x.val i) = (∑ i,w i*(v.1 i:ℝ)) + ∑ i,w i*v.2.val i
  rw [← h]
  simp only [Pi.add_apply,naturalCoordinates,mul_add,Finset.sum_add_distrib]
  exact add_comm _ _

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanConeBoxFinite.lean =====
section
namespace CyrusianKaplan

open Finset
open scoped BigOperators

def integerCoordinatesHom (m : ℕ) : (Fin m → ℤ) →+ (Fin m → ℝ) where
  toFun z := fun j => z j
  map_zero' := by funext j; exact Int.cast_zero
  map_add' z y := by funext j; exact Int.cast_add (z j) (y j)

def coneRayCoordinateHom (m d : ℕ) (A : Fin m → Fin d → ℝ) :
    CoefficientSpace d →+ (Fin m → ℝ) where
  toFun x := fun j => ∑ i,A j i*x i
  map_zero' := by funext j; simp
  map_add' x y := by
    funext j
    change (∑ i,A j i*(x i+y i))=(∑ i,A j i*x i)+(∑ i,A j i*y i)
    simp only [mul_add,Finset.sum_add_distrib]

def rayCoordinateLattice (m d : ℕ) (A : Fin m → Fin d → ℝ) :
    AddSubgroup (CoefficientSpace d) :=
  (integerCoordinatesHom m).range.comap (coneRayCoordinateHom m d A)

theorem natural_ray_coefficients_in_lattice (m d : ℕ) (A : Fin m → Fin d → ℤ)
    (q : Fin d → ℕ) :
    naturalCoordinates q ∈ rayCoordinateLattice m d (fun j i => (A j i:ℝ)) := by
  change (coneRayCoordinateHom m d (fun j i => (A j i:ℝ))) (naturalCoordinates q) ∈
    (integerCoordinatesHom m).range
  refine ⟨fun j => ∑ i,A j i*(q i:ℤ),?_⟩
  funext j
  change ((∑ i,A j i*(q i:ℤ) : ℤ):ℝ) = ∑ i,(A j i:ℝ)*(q i:ℝ)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]

/-- An injective ray-coordinate map identifies each point in the
fundamental box with an actual bounded integer ambient point.
There are therefore finitely many numerator shifts, without
assuming a finite enumeration of sample genera. -/
theorem finite_openFundamentalBoxPoints_of_injective (m d : ℕ)
    (A : Fin m → Fin d → ℝ)
    (hA : Function.Injective (coneRayCoordinateHom m d A)) :
    Finite (openFundamentalBoxPoints (rayCoordinateLattice m d A)) := by
  classical
  let B (j : Fin m) : ℤ := ⌈∑ i,|A j i|⌉
  let z (x : openFundamentalBoxPoints (rayCoordinateLattice m d A)) : Fin m → ℤ :=
    x.property.1.choose
  have hz (x : openFundamentalBoxPoints (rayCoordinateLattice m d A)) (j : Fin m) :
      (z x j:ℝ)=∑ i,A j i*x.val i :=
    congrFun x.property.1.choose_spec j
  have hBound (x : openFundamentalBoxPoints (rayCoordinateLattice m d A)) (j : Fin m) :
      |z x j|≤B j := by
    have hAbs : |(z x j:ℝ)|≤∑ i,|A j i| := by
      rw [hz]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul,abs_of_pos (x.property.2 i).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (x.property.2 i).2
    have hB : (∑ i,|A j i|)≤(B j:ℝ) := Int.le_ceil _
    exact_mod_cast hAbs.trans hB
  have hNonneg (x : openFundamentalBoxPoints (rayCoordinateLattice m d A)) (j : Fin m) :
      0≤z x j+B j := by have hh := (abs_le.mp (hBound x j)).1; omega
  let E (x : openFundamentalBoxPoints (rayCoordinateLattice m d A)) :
      ∀ j, Fin ((2*B j).toNat+1) :=
    fun j => ⟨(z x j+B j).toNat,by
      have hu := (abs_le.mp (hBound x j)).2
      exact Nat.lt_succ_of_le (Int.toNat_le_toNat (by omega))⟩
  apply Finite.of_injective E
  intro x y h
  apply Subtype.ext
  apply hA
  funext j
  have hh := congrArg Fin.val (congrFun h j)
  change (z x j+B j).toNat=(z y j+B j).toNat at hh
  have hEq : z x j=z y j := by
    have hi := congrArg (fun n : ℕ => (n:ℤ)) hh
    rw [Int.toNat_of_nonneg (hNonneg x j),Int.toNat_of_nonneg (hNonneg y j)] at hi
    omega
  exact (hz x j).symm.trans ((congrArg (fun t : ℤ => (t:ℝ)) hEq).trans (hz y j))

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRayResidues.lean =====
section
namespace CyrusianKaplan

open Finset
open scoped BigOperators

/-- Split each nonnegative ray coefficient into a common-period
quotient and an individually bounded residue. -/
def rayPeriodDecomposition {d : ℕ} (w : Fin d → ℕ) (p : ℕ)
    (hp : 0<p) (hw : ∀ i,0<w i) (hdvd : ∀ i,w i∣p) :
    (Fin d → ℕ) ≃ (Fin d → ℕ) × (∀ i,Fin (p/w i)) := by
  have hm (i : Fin d) : 0<p/w i := Nat.div_pos (Nat.le_of_dvd hp (hdvd i)) (hw i)
  exact
    { toFun := fun n => (fun i => n i/(p/w i),fun i => ⟨n i%(p/w i),Nat.mod_lt _ (hm i)⟩)
      invFun := fun q i => (p/w i)*q.1 i+(q.2 i).val
      left_inv := fun n => funext fun i => Nat.div_add_mod (n i) (p/w i)
      right_inv := by
        intro q
        apply Prod.ext
        · funext i
          change (((p/w i)*q.1 i+(q.2 i).val)/(p/w i))=q.1 i
          rw [Nat.mul_add_div (hm i),Nat.div_eq_of_lt (q.2 i).isLt,Nat.add_zero]
        · funext i
          apply Fin.ext
          change ((p/w i)*q.1 i+(q.2 i).val)%(p/w i)=(q.2 i).val
          rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (q.2 i).isLt] }

theorem ray_period_weighted_height {d : ℕ} (w : Fin d → ℕ) (p : ℕ)
    (hp : 0<p) (hw : ∀ i,0<w i) (hdvd : ∀ i,w i∣p) (n : Fin d → ℕ) :
    (∑ i,w i*n i) =
      p*(∑ i,(rayPeriodDecomposition w p hp hw hdvd n).1 i)+
        ∑ i,w i*((rayPeriodDecomposition w p hp hw hdvd n).2 i).val := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change w i*n i=p*(n i/(p/w i))+w i*(n i%(p/w i))
  calc
    _ = w i*((p/w i)*(n i/(p/w i))+n i%(p/w i)) :=
      congrArg (w i*·) (Nat.div_add_mod (n i) (p/w i)).symm
    _ = (p/w i*w i)*(n i/(p/w i))+w i*(n i%(p/w i)) := by ring
    _ = _ := by rw [Nat.div_mul_cancel (hdvd i)]

/-- The finite numerator shift of an open simplicial cone never
exceeds d periods. Fundamental-box height is at most the sum
of all ray heights, and each residue leaves space for its ray. -/
theorem open_cone_shift_le_period_times_dimension {d : ℕ} (w : Fin d → ℕ) (p h : ℕ)
    (hdvd : ∀ i,w i∣p) (hh : h≤∑ i,w i) (r : ∀ i,Fin (p/w i)) :
    h+(∑ i,w i*(r i).val)≤d*p := by
  have hTerm (i : Fin d) : w i*(r i).val+w i≤p := by
    have hI := Nat.mul_le_mul_left (w i) (Nat.succ_le_of_lt (r i).isLt)
    rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,mul_comm (w i) (p/w i),
      Nat.div_mul_cancel (hdvd i)] at hI
    exact hI
  have hS : (∑ i,(w i*(r i).val+w i))≤∑ _i : Fin d,p :=
    Finset.sum_le_sum (fun i _ => hTerm i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hS
  exact (Nat.add_le_add_right hh _).trans (by simpa only [add_comm] using hS)

/-- On a positive genus of the same residue, the largest shift
cannot miss by d periods. The binomial polynomial for d rays
therefore has the exact zeros needed at the early positive genera. -/
theorem positive_genus_shift_deficit_bound {g h d p : ℕ}
    (hg : 0<g) (hh : h≤d*p) (hmod : g≡h [MOD p]) : h≤g+(d-1)*p := by
  by_cases hgh : g≤h
  · obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hgh).mp hmod
    have hpd : p*q<p*d := by rw [mul_comm p d]; omega
    have hqd : q<d := Nat.lt_of_mul_lt_mul_left hpd
    have hmul : p*q≤(d-1)*p := by
      rw [mul_comm (d-1) p]
      exact Nat.mul_le_mul_left p (by omega)
    omega
  · omega

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRayPolynomial.lean =====
section
namespace CyrusianKaplan

open Polynomial

/-- Polynomial encoding `choose (t+k) k` for the k+1 ray
stars-and-bars count. Its negative arguments in [-k,-1] give zero. -/
noncomputable def rayBinomialPolynomial (k : ℕ) : ℚ[X] :=
  (C ((k.factorial:ℚ)⁻¹) * descPochhammer ℚ k).comp (X+C (k:ℚ))

private theorem eval_unshifted_binomial_poly (k n : ℕ) :
    (C ((k.factorial:ℚ)⁻¹) * descPochhammer ℚ k).eval (n:ℚ) = (n.choose k : ℚ) := by
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k),one_mul]

theorem rayBinomialPolynomial_eval_integral (k : ℕ) (t : ℤ) (ht : -(k:ℤ)≤t) :
    (rayBinomialPolynomial k).eval (t:ℚ) =
      if 0≤t then (((t.toNat+k).choose k : ℕ):ℚ) else 0 := by
  let n := (t+(k:ℤ)).toNat
  have hn : (n:ℤ)=t+(k:ℤ) := Int.toNat_of_nonneg (by omega)
  have hnq : (n:ℚ)=(t:ℚ)+(k:ℚ) := by exact_mod_cast hn
  rw [rayBinomialPolynomial,eval_comp,eval_add,eval_X,eval_C,← hnq,
    eval_unshifted_binomial_poly]
  split_ifs with hz
  · have h : n=t.toNat+k := by
      have hInt : (t.toNat:ℤ)=t := Int.toNat_of_nonneg hz
      omega
    rw [h]
  · have hnlt : n<k := by omega
    rw [Nat.choose_eq_zero_of_lt hnlt,Nat.cast_zero]

/-- The exact polynomial for a single numerator shift on the
matching period class. It is evaluated at genus, not at a
truncated natural quotient. -/
noncomputable def shiftedRayPolynomial (k p h : ℕ) : ℚ[X] :=
  (rayBinomialPolynomial k).comp (C ((p:ℚ)⁻¹)*(X-C (h:ℚ)))

theorem shiftedRayPolynomial_eval (k p h g : ℕ) (hp : 0<p) (hg : 0<g)
    (hh : h≤(k+1)*p) (hmod : g≡h [MOD p]) :
    (shiftedRayPolynomial k p h).eval (g:ℚ) =
      if h≤g then ((((g-h)/p+k).choose k : ℕ):ℚ) else 0 := by
  have hSh := positive_genus_shift_deficit_bound hg hh hmod
  simp only [Nat.add_sub_cancel] at hSh
  have hPos : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  have hD : (p:ℤ)∣(g:ℤ)-(h:ℤ) := (Nat.modEq_iff_dvd.mp hmod.symm)
  obtain ⟨t,ht⟩ := hD
  have htQ : (g:ℚ)-(h:ℚ)=(p:ℚ)*(t:ℚ) := by exact_mod_cast ht
  have htLower : -(k:ℤ)≤t := by
    by_contra! hn
    have hmul := mul_lt_mul_of_pos_left hn (show 0<(p:ℤ) by exact_mod_cast hp)
    have hhI : (h:ℤ)≤(g:ℤ)+(k:ℤ)*(p:ℤ) := by exact_mod_cast hSh
    nlinarith [ht,hmul,hhI]
  unfold shiftedRayPolynomial
  rw [eval_comp,eval_mul,eval_C,eval_sub,eval_X,eval_C,htQ,← mul_assoc,
    inv_mul_cancel₀ hPos,one_mul,rayBinomialPolynomial_eval_integral k t htLower]
  have htSign : 0≤t ↔ h≤g := by
    have hEq : 0≤(g:ℤ)-(h:ℤ) ↔ 0≤t := by
      rw [ht,mul_nonneg_iff_of_pos_left (show (0:ℤ)<(p:ℤ) by exact_mod_cast hp)]
    exact hEq.symm.trans (sub_nonneg.trans Int.ofNat_le)
  by_cases he : h≤g
  · have htN : (t.toNat:ℤ)=t := Int.toNat_of_nonneg (htSign.mpr he)
    have heq : g-h=p*t.toNat := by
      apply Int.ofNat_inj.mp
      rw [Int.ofNat_sub he,Int.natCast_mul,htN]
      exact ht
    rw [if_pos (htSign.mpr he),if_pos he,
      heq,Nat.mul_comm p t.toNat,Nat.mul_div_cancel _ hp]
  · have hneg : ¬0≤t := fun ht0 => he (htSign.mp ht0)
    simp [he,hneg]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanWeakCompositions.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

def weakRayCompositions (d n : ℕ) :=
  {q : Fin d → ℕ // (∑ i,q i)=n}

/-- Exact stars-and-bars equivalence for the unrestricted common
period quotients, preserving the entire height sum. -/
noncomputable def weakRayCompositionsEquiv (d n : ℕ) :
    weakRayCompositions d n ≃ Sym (Fin d) n := by
  classical
  let E : (Fin d → ℕ) ≃ Multiset (Fin d) :=
    Finsupp.equivFunOnFinite.symm.trans (Multiset.toFinsupp.symm.toEquiv)
  apply E.subtypeEquiv
  intro q
  have h : (E q).card = ∑ i,q i := by
    change (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm q)).card = _
    rw [Finsupp.card_toMultiset,Finsupp.sum_fintype]
    · rfl
    · intro i
      rfl
  rw [h]

theorem weakRayCompositions_card (k n : ℕ) :
    Nat.card (weakRayCompositions (k+1) n)=(n+k).choose k := by
  rw [Nat.card_congr (weakRayCompositionsEquiv (k+1) n),Sym.natCard_sym_eq_choose,Nat.card_fin,
    show k+1+n-1=n+k by omega]
  exact Nat.choose_symm_add

theorem weakRayCompositions_finite (d n : ℕ) : Finite (weakRayCompositions d n) :=
  Finite.of_equiv (Sym (Fin d) n) (weakRayCompositionsEquiv d n).symm

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanQuasipolynomial.lean =====
section
namespace CyrusianKaplan

open Polynomial
open scoped BigOperators

/-- A genuine quasipolynomial on every positive genus, with
rational coefficients and a single finite period. A statement only
for sufficiently large genus does not imply this predicate. -/
def HasPositiveGenusQuasipolynomial (f : ℕ → ℚ) (degree : ℕ) : Prop :=
  ∃ p : ℕ, ∃ hp : 0<p, ∃ P : Fin p → ℚ[X],
    (∀ s, (P s).natDegree≤degree) ∧
    ∀ g : ℕ, 0<g → f g=(P ⟨g%p,Nat.mod_lt _ hp⟩).eval (g:ℚ)

theorem positive_genus_quasipolynomial_sum {ι : Type*} [Fintype ι]
    (f : ι → ℕ → ℚ) (D : ℕ) (hf : ∀ i,HasPositiveGenusQuasipolynomial (f i) D) :
    HasPositiveGenusQuasipolynomial (fun g => ∑ i,f i g) D := by
  classical
  choose p hp P hDegree hEval using hf
  let M := ∏ i,p i
  have hM : 0<M := by
    unfold M
    exact Finset.prod_pos (fun i _ => hp i)
  have hDiv (i : ι) : p i∣M := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  let Q (s : Fin M) : ℚ[X] :=
    ∑ i,P i ⟨s.val % p i,Nat.mod_lt _ (hp i)⟩
  refine ⟨M,hM,Q,?_,?_⟩
  · intro s
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => hDegree i _)
  · intro g hg
    change (∑ i,f i g)=((∑ i,P i ⟨(g%M)%p i,Nat.mod_lt _ (hp i)⟩).eval (g:ℚ))
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    have hs : (⟨(g%M)%p i,Nat.mod_lt _ (hp i)⟩ : Fin (p i)) =
        ⟨g%p i,Nat.mod_lt _ (hp i)⟩ := Fin.ext (Nat.mod_mod_of_dvd g (hDiv i))
    rw [hs]
    exact hEval i g hg

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRayShiftCount.lean =====
section
namespace CyrusianKaplan

open Polynomial
open scoped BigOperators

noncomputable def rayShiftCount (k p h g : ℕ) : ℕ :=
  Nat.card {q : Fin (k+1) → ℕ // h+p*(∑ i,q i)=g}

private theorem rayShiftCount_empty (k p h g : ℕ)
    (hN : ¬∃ q : Fin (k+1) → ℕ,h+p*(∑ i,q i)=g) : rayShiftCount k p h g=0 := by
  unfold rayShiftCount
  have hEmpty : IsEmpty {q : Fin (k+1) → ℕ // h+p*(∑ i,q i)=g} :=
    ⟨fun q => hN ⟨q.val,q.property⟩⟩
  exact Nat.card_eq_zero.mpr (Or.inl hEmpty)

theorem rayShiftCount_of_not_congruent (k p h g : ℕ) (hN : ¬g≡h [MOD p]) :
    rayShiftCount k p h g=0 := by
  apply rayShiftCount_empty
  rintro ⟨q,hq⟩
  apply hN
  unfold Nat.ModEq
  rw [← hq,add_comm,Nat.mul_add_mod]

theorem rayShiftCount_of_congruent (k p h g : ℕ) (hp : 0<p) (hC : g≡h [MOD p]) :
    rayShiftCount k p h g=if h≤g then ((g-h)/p+k).choose k else 0 := by
  split_ifs with hg
  · have hD := (Nat.modEq_iff_dvd' hg).mp hC.symm
    have hm : p*((g-h)/p)=g-h := by rw [mul_comm p _,Nat.div_mul_cancel hD]
    unfold rayShiftCount
    rw [← weakRayCompositions_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro q
    constructor
    · intro hq
      apply Nat.mul_left_cancel hp
      rw [hm]
      omega
    · intro hq
      change (∑ i,q i)=(g-h)/p at hq
      rw [hq,hm]
      omega
  · apply rayShiftCount_empty
    rintro ⟨q,hq⟩
    omega

theorem rayBinomialPolynomial_natDegree_le (k : ℕ) :
    (rayBinomialPolynomial k).natDegree≤k := by
  unfold rayBinomialPolynomial
  apply Polynomial.natDegree_comp_le.trans
  have hA : (C ((k.factorial:ℚ)⁻¹)*descPochhammer ℚ k).natDegree≤k := by
    exact Polynomial.natDegree_mul_le.trans (by simp [descPochhammer_natDegree])
  have hB : ((X : ℚ[X])+C (k:ℚ)).natDegree≤1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  exact (Nat.mul_le_mul hA hB).trans_eq (mul_one k)

theorem shiftedRayPolynomial_natDegree_le (k p h : ℕ) :
    (shiftedRayPolynomial k p h).natDegree≤k := by
  unfold shiftedRayPolynomial
  apply Polynomial.natDegree_comp_le.trans
  have hB : (C ((p:ℚ)⁻¹)*((X : ℚ[X])-C (h:ℚ))).natDegree≤1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    simpa only [Polynomial.natDegree_C,zero_add] using
      (Polynomial.natDegree_sub_le (X : ℚ[X]) (C (h:ℚ))).trans (by simp)
  exact (Nat.mul_le_mul (rayBinomialPolynomial_natDegree_le k) hB).trans_eq (mul_one k)

/-- A finite sum of literal common-period ray slices has a
quasipolynomial of degree at most k at every positive genus, when
each numerator shift is bounded by (k+1) periods. -/
theorem finite_ray_shifts_quasipolynomial {B : Type*} [Fintype B] (h : B → ℕ)
    (k p : ℕ) (hp : 0<p) (hB : ∀ b,h b≤(k+1)*p) :
    HasPositiveGenusQuasipolynomial
      (fun g => ∑ b,(rayShiftCount k p (h b) g:ℚ)) k := by
  let Q (s : Fin p) : ℚ[X] :=
    ∑ b, if s.val=(h b)%p then shiftedRayPolynomial k p (h b) else 0
  refine ⟨p,hp,Q,?_,?_⟩
  · intro s
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro b _
    split_ifs
    · exact shiftedRayPolynomial_natDegree_le _ _ _
    · simp
  · intro g hg
    change (∑ b,(rayShiftCount k p (h b) g:ℚ)) =
      ((∑ b,if g%p=(h b)%p then shiftedRayPolynomial k p (h b) else 0)).eval (g:ℚ)
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with hmod
    · rw [rayShiftCount_of_congruent _ _ _ _ hp hmod,
        shiftedRayPolynomial_eval _ _ _ _ hp hg (hB b) hmod]
      split_ifs <;> simp
    · rw [rayShiftCount_of_not_congruent _ _ _ _ hmod,Nat.cast_zero,Polynomial.eval_zero]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanOpenConeCount.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

def openConeHeightSlice {d : ℕ} (w : Fin d → ℕ)
    (P : AddSubgroup (CoefficientSpace d)) (g : ℕ) :=
  {x : openConeLatticePoints P // (∑ i,(w i:ℝ)*x.val i)=(g:ℝ)}

abbrev OpenConeNumerator (k : ℕ) (P : AddSubgroup (CoefficientSpace (k+1)))
    (w : Fin (k+1) → ℕ) (p : ℕ) :=
  openFundamentalBoxPoints P × (∀ i, Fin (p/w i))

def openConeNumeratorShift {k : ℕ} {P : AddSubgroup (CoefficientSpace (k+1))}
    {w : Fin (k+1) → ℕ} {p : ℕ} (H : openFundamentalBoxPoints P → ℕ)
    (z : OpenConeNumerator k P w p) : ℕ :=
  H z.1 + ∑ i,w i*(z.2 i).val

/-- Combining the open-box decomposition with individual ray
residues gives a determined numerator and an unrestricted
vector of common-period quotients. -/
noncomputable def openConePeriodEquiv {k : ℕ} (P : AddSubgroup (CoefficientSpace (k+1)))
    (hP : ∀ q : Fin (k+1) → ℕ,naturalCoordinates q∈P)
    (w : Fin (k+1) → ℕ) (p : ℕ)
    (hp : 0<p) (hw : ∀ i,0<w i) (hdvd : ∀ i,w i∣p) :
    openConeLatticePoints P ≃ OpenConeNumerator k P w p × (Fin (k+1) → ℕ) :=
  (openConeLatticeDecomposition P hP).trans
    (((rayPeriodDecomposition w p hp hw hdvd).prodCongr (Equiv.refl _)).trans
      { toFun := fun v => ((v.2,v.1.2),v.1.1)
        invFun := fun v => ((v.2,v.1.2),v.1.1)
        left_inv := fun v => by rcases v with ⟨⟨_,_⟩,_⟩; rfl
        right_inv := fun v => by rcases v with ⟨⟨_,_⟩,_⟩; rfl })

theorem openConePeriod_height {k : ℕ} (P : AddSubgroup (CoefficientSpace (k+1)))
    (hP : ∀ q : Fin (k+1) → ℕ,naturalCoordinates q∈P)
    (w : Fin (k+1) → ℕ) (p : ℕ)
    (hp : 0<p) (hw : ∀ i,0<w i) (hdvd : ∀ i,w i∣p)
    (H : openFundamentalBoxPoints P → ℕ)
    (hH : ∀ b,(∑ i,(w i:ℝ)*b.val i)=(H b:ℝ))
    (x : openConeLatticePoints P) :
    (∑ i,(w i:ℝ)*x.val i) =
      (((openConeNumeratorShift H (openConePeriodEquiv P hP w p hp hw hdvd x).1) +
      p*(∑ i,(openConePeriodEquiv P hP w p hp hw hdvd x).2 i) : ℕ):ℝ) := by
  let v := openConeLatticeDecomposition P hP x
  let q := rayPeriodDecomposition w p hp hw hdvd v.1
  have hr : (∑ i,(w i:ℝ)*(v.1 i:ℝ)) =
      (((p*(∑ i,q.1 i)+∑ i,w i*(q.2 i).val : ℕ)):ℝ) := by
    exact_mod_cast ray_period_weighted_height w p hp hw hdvd v.1
  rw [weighted_height_lattice_decomposition (fun i => (w i:ℝ)) P hP]
  change (∑ i,(w i:ℝ)*(v.1 i:ℝ))+(∑ i,(w i:ℝ)*v.2.val i) =
    (((H v.2 + (∑ i,w i*(q.2 i).val) + p*(∑ i,q.1 i) : ℕ)):ℝ)
  rw [hr,hH]
  simp only [Nat.cast_add,add_comm,add_left_comm]

/-- Literal height slices have the exact disjoint finite numerator
decomposition. The fibre equation uses the actual genus and all
ray multiplicities, without a sufficiently-large restriction. -/
noncomputable def openConeHeightSliceEquiv {k : ℕ}
    (P : AddSubgroup (CoefficientSpace (k+1)))
    (hP : ∀ q : Fin (k+1) → ℕ,naturalCoordinates q∈P)
    (w : Fin (k+1) → ℕ) (p : ℕ)
    (hp : 0<p) (hw : ∀ i,0<w i) (hdvd : ∀ i,w i∣p)
    (H : openFundamentalBoxPoints P → ℕ)
    (hH : ∀ b,(∑ i,(w i:ℝ)*b.val i)=(H b:ℝ))
    (g : ℕ) :
    openConeHeightSlice w P g ≃
      Σ b : OpenConeNumerator k P w p,
        {q : Fin (k+1) → ℕ // openConeNumeratorShift H b + p*(∑ i,q i)=g} := by
  let E := openConePeriodEquiv P hP w p hp hw hdvd
  let E' : openConeHeightSlice w P g ≃
      {q : OpenConeNumerator k P w p × (Fin (k+1) → ℕ) //
        openConeNumeratorShift H q.1+p*(∑ i,q.2 i)=g} :=
    E.subtypeEquiv (fun x => by
      rw [openConePeriod_height P hP w p hp hw hdvd H hH]
      exact Nat.cast_inj)
  exact E'.trans
    { toFun := fun q => ⟨q.val.1,⟨q.val.2,q.property⟩⟩
      invFun := fun ⟨b,q⟩ => ⟨(b,q.val),q.property⟩
      left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
      right_inv := by rintro ⟨_,⟨_,_⟩⟩; rfl }

private theorem finiteCommonPeriodHeightFibre (k p h g : ℕ) (hp : 0<p) :
    Finite {q : Fin (k+1) → ℕ // h+p*(∑ i,q i)=g} := by
  let E (q : {q : Fin (k+1) → ℕ // h+p*(∑ i,q i)=g}) : Fin (k+1) → Fin (g+1) :=
    fun i => ⟨q.val i,by
      have hTotal : (∑ i,q.val i)≤g := by
        have hMul : (∑ i,q.val i)≤p*(∑ i,q.val i) := by
          simpa only [one_mul] using Nat.mul_le_mul_right (∑ i,q.val i) (show 1≤p by omega)
        have hh := q.property
        omega
      have hi : q.val i≤∑ j,q.val j :=
        Finset.single_le_sum (fun j (_ : j∈Finset.univ) => Nat.zero_le (q.val j)) (Finset.mem_univ i)
      omega⟩
  apply Finite.of_injective E
  intro q r h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

theorem openConeHeightSlice_card {k : ℕ} (P : AddSubgroup (CoefficientSpace (k+1)))
    [Fintype (openFundamentalBoxPoints P)]
    (hP : ∀ q : Fin (k+1) → ℕ,naturalCoordinates q∈P)
    (w : Fin (k+1) → ℕ) (p : ℕ)
    (hp : 0<p) (hw : ∀ i,0<w i) (hdvd : ∀ i,w i∣p)
    (H : openFundamentalBoxPoints P → ℕ)
    (hH : ∀ b,(∑ i,(w i:ℝ)*b.val i)=(H b:ℝ))
    (g : ℕ) :
    Nat.card (openConeHeightSlice w P g) =
      ∑ b : OpenConeNumerator k P w p, rayShiftCount k p (openConeNumeratorShift H b) g := by
  have (b : OpenConeNumerator k P w p) :
      Finite {q : Fin (k+1) → ℕ // openConeNumeratorShift H b+p*(∑ i,q i)=g} :=
    finiteCommonPeriodHeightFibre k p (openConeNumeratorShift H b) g hp
  rw [Nat.card_congr (openConeHeightSliceEquiv P hP w p hp hw hdvd H hH g),Nat.card_sigma]
  rfl

/-- A literal height-slice count of an open simplicial lattice cone
is a quasipolynomial on all positive integral heights. The finite
box bound, integrality and finiteness are verified separately from
any triangulation of the actual ordinarization strata. -/
theorem openConeHeightSlice_quasipolynomial {k : ℕ}
    (P : AddSubgroup (CoefficientSpace (k+1))) [Fintype (openFundamentalBoxPoints P)]
    (hP : ∀ q : Fin (k+1) → ℕ,naturalCoordinates q∈P)
    (w : Fin (k+1) → ℕ) (p : ℕ)
    (hp : 0<p) (hw : ∀ i,0<w i) (hdvd : ∀ i,w i∣p)
    (H : openFundamentalBoxPoints P → ℕ)
    (hH : ∀ b,(∑ i,(w i:ℝ)*b.val i)=(H b:ℝ))
    (hB : ∀ b,H b≤∑ i,w i) :
    HasPositiveGenusQuasipolynomial (fun g => (Nat.card (openConeHeightSlice w P g):ℚ)) k := by
  have he : (fun g => (Nat.card (openConeHeightSlice w P g):ℚ)) =
      fun g => ∑ b : OpenConeNumerator k P w p,
        (rayShiftCount k p (openConeNumeratorShift H b) g:ℚ) := by
    funext g
    exact_mod_cast openConeHeightSlice_card P hP w p hp hw hdvd H hH g
  rw [he]
  apply finite_ray_shifts_quasipolynomial _ _ _ hp
  intro b
  exact open_cone_shift_le_period_times_dimension w p (H b.1) hdvd (hB b.1) b.2

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanIntegerRayQuasipolynomial.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

def integralRayWeights {m d : ℕ} (A : Fin m → Fin d → ℤ) (ell : Fin m) :
    Fin d → ℕ := fun i => (A ell i).toNat

/-- The literal integer-lattice points of an open cone at a fixed
ambient integer height. Injective ray coordinates are part of the
structure needed to recover every ambient point uniquely. -/
def integerRayHeightSlice {m d : ℕ} (A : Fin m → Fin d → ℤ) (ell : Fin m) (g : ℕ) :=
  {x : openConeLatticePoints (rayCoordinateLattice m d (fun j i => (A j i:ℝ))) //
    coneRayCoordinateHom m d (fun j i => (A j i:ℝ)) x.val ell=(g:ℝ)}

theorem weighted_real_eq_integral_ray_height {m d : ℕ}
    (A : Fin m → Fin d → ℤ) (ell : Fin m) (h : ∀ i,0<A ell i)
    (x : CoefficientSpace d) :
    (∑ i,(integralRayWeights A ell i : ℝ)*x i) =
      coneRayCoordinateHom m d (fun j i => (A j i:ℝ)) x ell := by
  apply Finset.sum_congr rfl
  intro i _
  have hi := Int.toNat_of_nonneg (h i).le
  have hr : (integralRayWeights A ell i:ℝ)=(A ell i:ℝ) := by
    unfold integralRayWeights
    exact_mod_cast hi
  rw [hr]

/-- The height is a nonnegative integer on the fundamental box
because the selected ambient coordinate is a lattice coordinate.
This verifies the integer-numerator condition rather than assuming it. -/
theorem integer_box_height_exists {m d : ℕ}
    (A : Fin m → Fin d → ℤ) (ell : Fin m) (h : ∀ i,0<A ell i)
    (b : openFundamentalBoxPoints (rayCoordinateLattice m d (fun j i => (A j i:ℝ)))) :
    ∃ H : ℕ, (∑ i,(integralRayWeights A ell i:ℝ)*b.val i)=(H:ℝ) := by
  let z := b.property.1.choose
  have hz : (z ell:ℝ)=
      coneRayCoordinateHom m d (fun j i => (A j i:ℝ)) b.val ell :=
    congrFun b.property.1.choose_spec ell
  rw [← weighted_real_eq_integral_ray_height A ell h] at hz
  have hN : (0:ℝ)≤(z ell:ℝ) := by
    rw [hz]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (b.property.2 i).1.le)
  have hZ : 0≤z ell := by exact_mod_cast hN
  have hCast : ((z ell).toNat:ℝ)=(z ell:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hZ
  exact ⟨(z ell).toNat,hz.symm.trans hCast.symm⟩

/-- A natural-coordinate height slice of any injective integral
open simplicial cone with positive ray heights has an exact
quasipolynomial count on all positive heights. This does not
assert a triangulation of any particular sign cell. -/
theorem integerRayHeightSlice_has_quasipolynomial {m k : ℕ}
    (A : Fin m → Fin (k+1) → ℤ) (ell : Fin m)
    (h : ∀ i,0<A ell i)
    (hA : Function.Injective (coneRayCoordinateHom m (k+1) (fun j i => (A j i:ℝ)))) :
    HasPositiveGenusQuasipolynomial (fun g => (Nat.card (integerRayHeightSlice A ell g):ℚ)) k := by
  classical
  let P := rayCoordinateLattice m (k+1) (fun j i => (A j i:ℝ))
  let w := integralRayWeights A ell
  let p := ∏ i,w i
  have hw (i : Fin (k+1)) : 0<w i := by
    change 0<(A ell i).toNat
    have hi := h i
    omega
  have hp : 0<p := Finset.prod_pos (fun i _ => hw i)
  have hdvd (i : Fin (k+1)) : w i∣p := Finset.dvd_prod_of_mem w (Finset.mem_univ i)
  have : Finite (openFundamentalBoxPoints P) :=
    finite_openFundamentalBoxPoints_of_injective _ _ _ hA
  let : Fintype (openFundamentalBoxPoints P) := Fintype.ofFinite _
  let H (b : openFundamentalBoxPoints P) : ℕ := (integer_box_height_exists A ell h b).choose
  have hH (b : openFundamentalBoxPoints P) :
      (∑ i,(w i:ℝ)*b.val i)=(H b:ℝ) := (integer_box_height_exists A ell h b).choose_spec
  have hB (b : openFundamentalBoxPoints P) : H b≤∑ i,w i := by
    have hRe : (H b:ℝ)≤(∑ i,(w i:ℝ)) := by
      rw [← hH]
      exact Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (b.property.2 i).2)
    exact_mod_cast hRe
  have hEq :
      (fun g => (Nat.card (integerRayHeightSlice A ell g):ℚ)) =
        fun g => (Nat.card (openConeHeightSlice w P g):ℚ) := by
    funext g
    apply congrArg (Nat.cast : ℕ → ℚ)
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    change (coneRayCoordinateHom m (k+1) (fun j i => (A j i:ℝ)) x.val ell=(g:ℝ)) ↔
      (∑ i,(w i:ℝ)*x.val i)=(g:ℝ)
    rw [weighted_real_eq_integral_ray_height A ell h]
  rw [hEq]
  exact openConeHeightSlice_quasipolynomial P (natural_ray_coefficients_in_lattice _ _ A)
    w p hp hw hdvd H hH hB

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRationalSimplexChart.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

/-- Homogeneous ray coordinates at height g are exactly positive
barycentric coordinates in the g-dilate of the simplex with
vertices A_i / w_i. No integer-coordinate or boundary case is
silently lost in this chart identity. -/
theorem positive_ray_coefficients_iff_barycentric {d m : ℕ}
    (A : Fin m → Fin d → ℝ) (w : Fin d → ℝ) (g : ℝ)
    (hw : ∀ i,0<w i) (hg : 0<g) (z : Fin m → ℝ) :
    (∃ x : Fin d → ℝ, (∀ i,0<x i) ∧
      (∑ i,w i*x i)=g ∧ ∀ j,z j=∑ i,A j i*x i) ↔
    (∃ u : Fin d → ℝ, (∀ i,0<u i) ∧
      (∑ i,u i)=1 ∧ ∀ j,z j=g*(∑ i,(A j i/w i)*u i)) := by
  constructor
  · rintro ⟨x,hx,hSum,hz⟩
    let u (i : Fin d) : ℝ := w i*x i/g
    have hU : (∑ i,u i)=1 := by
      unfold u
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul,hSum,mul_inv_cancel₀ hg.ne']
    refine ⟨u,fun i => div_pos (mul_pos (hw i) (hx i)) hg,hU,fun j => ?_⟩
    rw [hz,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold u
    field_simp [(hw i).ne',hg.ne']
  · rintro ⟨u,hu,hSum,hz⟩
    let x (i : Fin d) : ℝ := g*u i/w i
    have hX : (∑ i,w i*x i)=g := by
      calc
        _ = ∑ i,g*u i := by
          apply Finset.sum_congr rfl
          intro i _
          unfold x
          field_simp [(hw i).ne']
        _ = g := by rw [← Finset.mul_sum,hSum,mul_one]
    refine ⟨x,fun i => div_pos (mul_pos hg (hu i)) (hw i),hX,fun j => ?_⟩
    rw [hz,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold x
    field_simp [(hw i).ne']

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRationalSimplexCount.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

/-- Integral ambient points at height g in the g-dilate of the
positive barycentric simplex. Rats enter as the exact ratios
of a genuinely integral numerator and the selected height. -/
def openRationalSimplexLatticePoints {m d : ℕ}
    (A : Fin m → Fin d → ℤ) (ell : Fin m) (g : ℕ) :=
  {z : Fin m → ℤ // z ell=(g:ℤ) ∧ ∃ u : Fin d → ℝ,
    (∀ i,0<u i) ∧ (∑ i,u i)=1 ∧
    ∀ j,(z j:ℝ)=(g:ℝ)*(∑ i,((A j i:ℝ)/(A ell i:ℝ))*u i)}

noncomputable def simplexLatticePointOfRaySlice {m d : ℕ}
    (A : Fin m → Fin d → ℤ) (ell : Fin m) (g : ℕ)
    (h : ∀ i,0<A ell i) (hg : 0<g)
    (x : integerRayHeightSlice A ell g) :
    openRationalSimplexLatticePoints A ell g := by
  let z := x.val.property.1.choose
  have hz (j : Fin m) : (z j:ℝ)=∑ i,(A j i:ℝ)*x.val.val i :=
    congrFun x.val.property.1.choose_spec j
  have hHeight : (∑ i,(A ell i:ℝ)*x.val.val i)=(g:ℝ) := x.property
  have hzH : z ell=(g:ℤ) := by exact_mod_cast (hz ell).trans hHeight
  refine ⟨z,hzH,?_⟩
  exact (positive_ray_coefficients_iff_barycentric
    (fun j i => (A j i:ℝ)) (fun i => (A ell i:ℝ)) (g:ℝ)
    (fun i => by exact_mod_cast h i) (by exact_mod_cast hg) (fun j => (z j:ℝ))).mp
      ⟨x.val.val,x.val.property.2,hHeight,hz⟩

/-- The lattice count of the barycentric simplex is the height
slice of the same injective integral ray cone, with both
directions verified on the actual ambient integer coordinates. -/
noncomputable def openRationalSimplexLatticeEquiv {m d : ℕ}
    (A : Fin m → Fin d → ℤ) (ell : Fin m) (g : ℕ)
    (h : ∀ i,0<A ell i) (hg : 0<g)
    (hA : Function.Injective (coneRayCoordinateHom m d (fun j i => (A j i:ℝ)))) :
    integerRayHeightSlice A ell g ≃ openRationalSimplexLatticePoints A ell g := by
  apply Equiv.ofBijective (simplexLatticePointOfRaySlice A ell g h hg)
  constructor
  · intro x y hxy
    have hInt : x.val.property.1.choose=y.val.property.1.choose := congrArg Subtype.val hxy
    apply Subtype.ext
    apply Subtype.ext
    apply hA
    rw [← x.val.property.1.choose_spec,← y.val.property.1.choose_spec,hInt]
  · intro z
    obtain ⟨x,hX,hHeight,hz⟩ := (positive_ray_coefficients_iff_barycentric
      (fun j i => (A j i:ℝ)) (fun i => (A ell i:ℝ)) (g:ℝ)
      (fun i => by exact_mod_cast h i) (by exact_mod_cast hg)
        (fun j => (z.val j:ℝ))).mpr z.property.2
    have hL : x ∈ rayCoordinateLattice m d (fun j i => (A j i:ℝ)) :=
      ⟨z.val,funext hz⟩
    let X : integerRayHeightSlice A ell g := ⟨⟨x,hL,hX⟩,hHeight⟩
    refine ⟨X,Subtype.ext ?_⟩
    funext j
    have h := congrFun X.val.property.1.choose_spec j
    change (X.val.property.1.choose j:ℝ)=∑ i,(A j i:ℝ)*x i at h
    exact_mod_cast h.trans (hz j).symm

/-- Direct open-simplex Ehrhart count in a rational ray chart,
on all positive integral dilations and of degree at most k.
The missing bridge for the repository result is an exact
triangulation of its actual compact weak-sign regions. -/
theorem openRationalSimplex_lattice_quasipolynomial {m k : ℕ}
    (A : Fin m → Fin (k+1) → ℤ) (ell : Fin m)
    (h : ∀ i,0<A ell i)
    (hA : Function.Injective (coneRayCoordinateHom m (k+1) (fun j i => (A j i:ℝ)))) :
    HasPositiveGenusQuasipolynomial (fun g => (Nat.card (openRationalSimplexLatticePoints A ell g):ℚ)) k := by
  obtain ⟨p,hp,W,hDeg,hEval⟩ := integerRayHeightSlice_has_quasipolynomial A ell h hA
  refine ⟨p,hp,W,hDeg,fun g hg => ?_⟩
  change (Nat.card (openRationalSimplexLatticePoints A ell g):ℚ)=
    (W ⟨g%p,Nat.mod_lt _ hp⟩).eval (g:ℚ)
  rw [← Nat.card_congr (openRationalSimplexLatticeEquiv A ell g h hg hA)]
  exact hEval g hg

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRationalRayChart.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

def rationalVertexDenominator {d m : ℕ} (v : Fin d → Fin m → ℚ) (i : Fin d) : ℕ :=
  ∏ j,(v i j).den

theorem rationalVertexDenominator_positive {d m : ℕ} (v : Fin d → Fin m → ℚ) (i : Fin d) :
    0<rationalVertexDenominator v i :=
  Finset.prod_pos (fun j _ => Nat.pos_of_ne_zero (v i j).den_nz)

/-- Clear the rational vertex denominators, retaining the exact
homogeneous height as coordinate zero. -/
def rationalVertexRayMatrix {d m : ℕ} (v : Fin d → Fin m → ℚ)
    (j : Fin (m+1)) (i : Fin d) : ℤ :=
  Fin.cases (rationalVertexDenominator v i:ℤ)
    (fun j : Fin m => (v i j).num * (rationalVertexDenominator v i/(v i j).den:ℕ)) j

@[simp] theorem rationalVertexRayMatrix_height {d m : ℕ} (v : Fin d → Fin m → ℚ) (i : Fin d) :
    rationalVertexRayMatrix v 0 i=(rationalVertexDenominator v i:ℤ) := rfl

@[simp] theorem rationalVertexRayMatrix_coordinate {d m : ℕ} (v : Fin d → Fin m → ℚ)
    (j : Fin m) (i : Fin d) :
    rationalVertexRayMatrix v j.succ i=
      (v i j).num*(rationalVertexDenominator v i/(v i j).den:ℕ) := rfl

theorem rationalVertexRayMatrix_height_positive {d m : ℕ} (v : Fin d → Fin m → ℚ)
    (i : Fin d) : 0<rationalVertexRayMatrix v 0 i := by
  rw [rationalVertexRayMatrix_height]
  exact_mod_cast rationalVertexDenominator_positive v i

theorem rationalVertexRayMatrix_ratio {d m : ℕ} (v : Fin d → Fin m → ℚ) (i : Fin d) (j : Fin m) :
    (rationalVertexRayMatrix v j.succ i:ℝ)/(rationalVertexRayMatrix v 0 i:ℝ)=(v i j:ℝ) := by
  rw [rationalVertexRayMatrix_height,rationalVertexRayMatrix_coordinate,
    Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  let w := rationalVertexDenominator v i
  let a := v i j
  have hW : (w:ℝ)≠0 := by exact_mod_cast (rationalVertexDenominator_positive v i).ne'
  have hD : (a.den:ℝ)≠0 := by exact_mod_cast a.den_nz
  have hDiv : a.den∣w := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hMul : ((w/a.den:ℕ):ℝ)*(a.den:ℝ)=(w:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hDiv
  have hRat : (a.num:ℝ)/(a.den:ℝ)=(a:ℝ) := by exact_mod_cast Rat.num_div_den a
  change (a.num:ℝ)*((w/a.den:ℕ):ℝ)/(w:ℝ)=(a:ℝ)
  rw [← hRat]
  apply (div_eq_div_iff hW hD).mpr
  rw [mul_assoc,hMul]

/-- Affine independence of the literal rational vertices gives
injectivity of the cleared homogeneous ray chart. The height row
records the sum of the affine coefficients. -/
theorem rationalVertexRayMatrix_injective {d m : ℕ} (v : Fin d → Fin m → ℚ)
    (hv : AffineIndependent ℝ (fun i j => (v i j:ℝ))) :
    Function.Injective (coneRayCoordinateHom (m+1) d (fun j i => (rationalVertexRayMatrix v j i:ℝ))) := by
  let A := rationalVertexRayMatrix v
  intro x y h
  let u (i : Fin d) := (A 0 i:ℝ)*x i
  let z (i : Fin d) := (A 0 i:ℝ)*y i
  have hsum : (∑ i,u i)=(∑ i,z i) :=
    congrFun h (0:Fin (m+1))
  have hRows : (∑ i,u i • (fun j => (v i j:ℝ))) =
      (∑ i,z i • (fun j => (v i j:ℝ))) := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hTerm (t : ℝ) (i : Fin d) :
        ((A 0 i:ℝ)*t)*(v i j:ℝ)=(A j.succ i:ℝ)*t := by
      rw [← rationalVertexRayMatrix_ratio v i j]
      change (A 0 i:ℝ)*t*((A j.succ i:ℝ)/(A 0 i:ℝ))=_
      have hv₀ : (A 0 i:ℝ)≠0 := by exact_mod_cast (rationalVertexRayMatrix_height_positive v i).ne'
      field_simp [hv₀]
    unfold u z
    simp_rw [hTerm]
    exact congrFun h j.succ
  funext i
  have he := hv.eq_of_sum_eq_sum hsum hRows i (Finset.mem_univ i)
  have hi : (A 0 i:ℝ)≠0 := by exact_mod_cast (rationalVertexRayMatrix_height_positive v i).ne'
  exact mul_left_cancel₀ hi he

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanRationalSimplexGeneral.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

/-- Actual integer points in the positive-barycentric dilate of
a family of rational vertices. There is no extra height coordinate
in the defining set. -/
def rationalBarycentricLatticePoints {d m : ℕ} (v : Fin d → Fin m → ℚ) (g : ℕ) :=
  {z : Fin m → ℤ // ∃ u : Fin d → ℝ,(∀ i,0<u i) ∧ (∑ i,u i)=1 ∧
    ∀ j,(z j:ℝ)=(g:ℝ)*(∑ i,(v i j:ℝ)*u i)}

/-- Passing to the homogeneous chart gives an exact bijection
of actual ambient lattice points, with the height row fixed to g. -/
def rationalBarycentricLatticeEquiv {d m : ℕ} (v : Fin d → Fin m → ℚ) (g : ℕ) :
    rationalBarycentricLatticePoints v g ≃
      openRationalSimplexLatticePoints (rationalVertexRayMatrix v) 0 g where
  toFun z := by
    refine ⟨Fin.cases (g:ℤ) z.val,rfl,?_⟩
    obtain ⟨u,hU,hSum,hz⟩ := z.property
    refine ⟨u,hU,hSum,?_⟩
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · change ((g:ℤ):ℝ) = (g:ℝ)*
        (∑ i,((rationalVertexRayMatrix v 0 i:ℝ)/(rationalVertexRayMatrix v 0 i:ℝ))*u i)
      have hNZ (i : Fin d) : (rationalVertexRayMatrix v 0 i:ℝ)≠0 := by
        exact_mod_cast (rationalVertexRayMatrix_height_positive v i).ne'
      simp_rw [Int.cast_natCast,div_self (hNZ _),one_mul,hSum,mul_one]
    · change (z.val j:ℝ)=(g:ℝ)*
        (∑ i,((rationalVertexRayMatrix v j.succ i:ℝ)/(rationalVertexRayMatrix v 0 i:ℝ))*u i)
      simp_rw [rationalVertexRayMatrix_ratio]
      exact hz j
  invFun z := by
    refine ⟨fun j => z.val j.succ,?_⟩
    obtain ⟨u,hU,hSum,hz⟩ := z.property.2
    refine ⟨u,hU,hSum,fun j => ?_⟩
    have h := hz j.succ
    simp_rw [rationalVertexRayMatrix_ratio] at h
    exact h
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    exact z.property.1.symm

/-- The all-positive-genus open-simplex counting step in the
literal rational vertex formulation: no ray chart is assumed
in the statement. The construction clears denominators and
uses affine independence to check the chart's injectivity. -/
theorem rationalBarycentric_lattice_quasipolynomial {m k : ℕ}
    (v : Fin (k+1) → Fin m → ℚ)
    (hv : AffineIndependent ℝ (fun i j => (v i j:ℝ))) :
    HasPositiveGenusQuasipolynomial (fun g => (Nat.card (rationalBarycentricLatticePoints v g):ℚ)) k := by
  have he : (fun g => (Nat.card (rationalBarycentricLatticePoints v g):ℚ)) =
      fun g => (Nat.card (openRationalSimplexLatticePoints (rationalVertexRayMatrix v) 0 g):ℚ) := by
    funext g
    exact_mod_cast (Nat.card_congr (rationalBarycentricLatticeEquiv v g))
  rw [he]
  exact openRationalSimplex_lattice_quasipolynomial (rationalVertexRayMatrix v) 0
    (rationalVertexRayMatrix_height_positive v) (rationalVertexRayMatrix_injective v hv)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanTileLattice.lean =====
section
namespace CyrusianKaplan
open Set

/-- The exact lattice points in a positive dilate of an open tile. -/
def RationalSimplexTile.lattice {r : ℕ} (v : RationalSimplexTile r) (g : ℕ) :=
  {z : (Fin r→ℤ) × (Fin r→ℤ) //
    integerTupleCast r z ∈ (fun x : TupleSpace r => (g:ℝ) • x) '' v.carrier}

theorem RationalSimplexTile.lattice_coordinates {r : ℕ} (v : RationalSimplexTile r) :
    ∃ (κ : Fin (v.size-1+1) ≃ Fin v.size) (q : Fin (v.size-1+1) → Fin (r+r) → ℚ),
      (∀ i j,(q i j:ℝ)=tupleFlattenLinear r (v.vertices (κ i)) j) ∧
      ∀ g : ℕ, Nonempty (v.lattice g ≃ rationalBarycentricLatticePoints q g) := by
  classical
  have hpos := v.positive
  have hN : v.size-1+1 = v.size := by omega
  let κ : Fin (v.size-1+1) ≃ Fin v.size := Fin.castOrderIso hN |>.toEquiv
  let v' (i : Fin (v.size-1+1)) := v.vertices (κ i)
  choose a b hab using v.rational
  let q : Fin (v.size-1+1) → Fin (r+r) → ℚ :=
    fun i => tupleFlatten r ℚ (a (κ i),b (κ i))
  have hq (i : Fin (v.size-1+1)) (j : Fin (r+r)) :
      (q i j:ℝ)=tupleFlattenLinear r (v' i) j := by
    unfold q v'
    rw [← tupleFlatten_cast_rat, hab]
  have e (g : ℕ) : v.lattice g ≃ rationalBarycentricLatticePoints q g := by
    apply Equiv.subtypeEquiv (tupleFlatten r ℤ)
    intro z
    have hSum (u : Fin v.size→ℝ) :
        (∑ i : Fin (v.size-1+1),u (κ i)) = ∑ i,u i :=
      Equiv.sum_comp κ u
    have hVec (u : Fin v.size→ℝ) :
        (∑ i : Fin (v.size-1+1),u (κ i) • v' i) = ∑ i,u i • v.vertices i :=
      Equiv.sum_comp κ (fun i => u i • v.vertices i)
    have hCast (u : Fin (v.size-1+1)→ℝ) :
        ((g:ℝ) • (∑ i,u i • v' i) = integerTupleCast r z) ↔
          ∀ j,((tupleFlatten r ℤ z j:ℤ):ℝ)=(g:ℝ)*(∑ i,(q i j:ℝ)*u i) := by
      rw [← (tupleFlattenLinear r).injective.eq_iff]
      rw [map_smul,map_sum]
      constructor
      · intro h j
        have hh := congrFun h j
        simp only [Pi.smul_apply,Finset.sum_apply,map_smul,smul_eq_mul,
          tupleFlatten_cast_int,← hq] at hh
        simpa only [mul_comm (u _)] using hh.symm
      · intro h
        funext j
        have hh := (h j).symm
        simp only [Pi.smul_apply,Finset.sum_apply,map_smul,smul_eq_mul,
          tupleFlatten_cast_int,← hq]
        simpa only [mul_comm (u _)] using hh
    constructor
    · rintro ⟨x,⟨u,hu,hs,hV⟩,hz⟩
      refine ⟨fun i => u (κ i),fun i=>hu (κ i),(hSum u).trans hs,?_⟩
      apply (hCast _).mp
      rw [hVec u,hV]
      exact hz
    · rintro ⟨u,hu,hs,hZ⟩
      let w := u ∘ κ.symm
      have hUW : (fun i => w (κ i)) = u := funext fun i => by simp [w]
      have hW : ∑ i,w i=1 := by
        rw [← hSum w,hUW,hs]
      let x := ∑ i,w i • v.vertices i
      refine ⟨x,⟨w,fun i => hu (κ.symm i),hW,rfl⟩,?_⟩
      have hV := hVec w
      have hValue := (hCast u).mpr hZ
      change (g:ℝ) • (∑ i,w i • v.vertices i)=integerTupleCast r z
      rw [← hV]
      simpa [w] using hValue
  exact ⟨κ,q,hq,fun g => ⟨e g⟩⟩

theorem RationalSimplexTile.lattice_quasipolynomial_dimension {r : ℕ} (v : RationalSimplexTile r) :
    HasPositiveGenusQuasipolynomial (fun g => (Nat.card (v.lattice g):ℚ)) (v.size-1) := by
  obtain ⟨κ,q,hq,e⟩ := v.lattice_coordinates
  have hInd : AffineIndependent ℝ (fun i j => (q i j:ℝ)) := by
    simp_rw [hq]
    exact (tupleFlattenLinear r).toAffineEquiv.affineIndependent_iff.mpr
      (v.independent.comp_embedding κ.toEmbedding)
  have heq : (fun g => (Nat.card (v.lattice g):ℚ)) =
      fun g => (Nat.card (rationalBarycentricLatticePoints q g):ℚ) := by
    funext g
    obtain ⟨hg⟩ := e g
    exact_mod_cast Nat.card_congr hg
  rw [heq]
  exact rationalBarycentric_lattice_quasipolynomial q hInd

theorem RationalSimplexTile.lattice_quasipolynomial {r : ℕ} (v : RationalSimplexTile r) :
    HasPositiveGenusQuasipolynomial (fun g => (Nat.card (v.lattice g):ℚ)) (r+r) := by
  obtain ⟨p,hp,P,hP,hEval⟩ := v.lattice_quasipolynomial_dimension
  have hd := affineIndependent_tuple_fin_card_le v.independent
  exact ⟨p,hp,P,fun j => (hP j).trans (by omega),hEval⟩

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanLatticeFibres.lean =====
section
namespace CyrusianKaplan

open Set
open scoped BigOperators

theorem affineTestSign_scale {c : ℝ} (hc : 0<c) (x : ℝ) :
    affineTestSign (c*x)=affineTestSign x := by
  rcases lt_trichotomy x 0 with h|h|h
  · exact ((affineTestSign_eq_lt _).mpr (mul_neg_of_pos_of_neg hc h)).trans
      ((affineTestSign_eq_lt _).mpr h).symm
  · simp [h]
  · exact ((affineTestSign_eq_gt _).mpr (mul_pos hc h)).trans
      ((affineTestSign_eq_gt _).mpr h).symm

theorem tuple_sign_code_scale {r : ℕ} (g : ℝ) {c : ℝ} (hc : 0<c)
    (x : TupleSpace r) :
    affineSignCode (tupleAffineForm (c*g)) (c • x)=affineSignCode (tupleAffineForm g) x := by
  funext i
  change affineTestSign (tupleAffineForm (c*g) i (c • x)) =
    affineTestSign (tupleAffineForm g i x)
  rw [tupleAffineForm_scale,affineTestSign_scale hc]

/-- At genus g>0, the exact sign fibre is the dilation of its genus-one
fibre. This identity preserves equality hyperplanes as well as strict
signs; there is no asymptotic restriction. -/
theorem tuple_sign_fibre_is_dilation {r : ℕ} {g : ℝ} (hg : 0<g)
    (s : TupleAffineTest r → Ordering) :
    affineSignFibre (tupleAffineForm g) s =
      (fun x : TupleSpace r => g • x) '' affineSignFibre (tupleAffineForm 1) s := by
  ext x
  constructor
  · intro hx
    have hScale : g • (g⁻¹ • x)=x := by
      rw [smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
    refine ⟨g⁻¹ • x,?_,hScale⟩
    change affineSignCode (tupleAffineForm 1) (g⁻¹ • x)=s
    have h := tuple_sign_code_scale (1:ℝ) hg (g⁻¹ • x)
    rw [mul_one,hScale] at h
    exact h.symm.trans hx
  · rintro ⟨y,hy,rfl⟩
    change affineSignCode (tupleAffineForm g) (g • y)=s
    have h := tuple_sign_code_scale (1:ℝ) hg y
    rw [mul_one] at h
    exact h.trans hy

def tupleLatticeFibre (g r : ℕ) (s : TupleAffineTest r → Ordering) :=
  {x : tupleLatticePoints g r // affineSignCode (tupleAffineForm (g:ℝ)) x.val = s}

private noncomputable def tupleLatticeFibreSumEquiv (g r : ℕ) :
    tupleLatticePoints g r ≃ Σ s : TupleAffineTest r → Ordering, tupleLatticeFibre g r s where
  toFun x := ⟨affineSignCode (tupleAffineForm (g:ℝ)) x.val,⟨x,rfl⟩⟩
  invFun s := s.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s,x,hx⟩
    subst s
    rfl

/-- Partition the actual all-genus count into finitely many
pairwise-disjoint sign fibres. This is the exact finite sum that
the written proof evaluates using open Ehrhart theory. -/
theorem exact_ordinarization_count_sum_lattice_fibres (g r : ℕ) :
    Nat.card (ExactOrdinarizationClass g r) =
      ∑ s : TupleAffineTest r → Ordering, Nat.card (tupleLatticeFibre g r s) := by
  classical
  have : Finite (tupleLatticePoints g r) :=
    Finite.of_equiv _ (ordinarizationTupleLatticeEquiv g r)
  let : Fintype (tupleLatticePoints g r) := Fintype.ofFinite _
  let (s : TupleAffineTest r → Ordering) : Fintype (tupleLatticeFibre g r s) :=
    @Fintype.ofFinite _ (by unfold tupleLatticeFibre; infer_instance)
  rw [exact_ordinarization_count_lattice,Nat.card_congr (tupleLatticeFibreSumEquiv g r)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanTupleScale.lean =====
section
namespace CyrusianKaplan
open Set

private theorem indexedFinset_positive_scale {r : ℕ} (a : Fin r→ℝ) {c : ℝ} (hc : 0<c) :
    indexedFinset (fun j => c*a j) =
      (indexedFinset a).map (positiveScaleEmbedding c hc) := by
  ext z
  rw [mem_indexedFinset_iff]
  constructor
  · rintro ⟨i,rfl⟩
    exact Finset.mem_map.mpr ⟨a i,(mem_indexedFinset_iff _ _).mpr ⟨i,rfl⟩,rfl⟩
  · rintro hz
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hz
    obtain ⟨i,rfl⟩ := (mem_indexedFinset_iff _ _).mp hx
    exact ⟨i,he⟩

theorem admissibleTupleRegion_scale_iff {r : ℕ} {c : ℝ} (hc : 0<c)
    (g : ℝ) (z : TupleSpace r) :
    c • z∈admissibleTupleRegion r (c*g) ↔ z∈admissibleTupleRegion r g := by
  let a := z.1
  let b := z.2
  have hMono (u : Fin r→ℝ) : StrictMono (fun i => c*u i) ↔ StrictMono u := by
    constructor
    · intro h i j hij
      exact lt_of_mul_lt_mul_left (h hij) hc.le
    · intro h i j hij
      exact mul_lt_mul_of_pos_left (h hij) hc
  change (StrictMono (fun i => c*a i) ∧ StrictMono (fun i => c*b i) ∧
      RealAdmissibleEncoding (c*g) r (indexedFinset (fun i => c*a i))
        (indexedFinset (fun i => c*b i))) ↔
    (StrictMono a ∧ StrictMono b ∧
      RealAdmissibleEncoding g r (indexedFinset a) (indexedFinset b))
  rw [hMono,hMono,indexedFinset_positive_scale a hc,indexedFinset_positive_scale b hc,
    realAdmissibleEncoding_scale_iff hc]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanDegreeTransfer.lean =====
section
namespace CyrusianKaplan

open Polynomial Filter Asymptotics

/-- A count bounded below by a fixed positive multiple of g^d
forces every genuine residue polynomial to have degree at least d.
The existence of the residue polynomials is deliberately not an
input asserted as a theorem here. -/
theorem positive_growth_forces_residue_degree (N : ℕ → ℝ)
    (d m p q : ℕ) (hp : 0<p) (hq : q<p) (P : ℝ[X])
    (K : ℝ) (hK : 0<K)
    (hLow : ∀ g : ℕ, m≤g → (g:ℝ)^d ≤ K*N g)
    (hEval : ∀ g : ℕ, m≤g → g%p=q → P.eval (g:ℝ)=N g) :
    (d : WithBot ℕ) ≤ P.degree := by
  by_contra! hDeg
  have hDeg' : P.degree < ((X : ℝ[X])^d).degree := by
    simpa only [degree_X_pow] using hDeg
  have hO := Polynomial.isLittleO_atTop_of_degree_lt P ((X : ℝ[X])^d) hDeg'
  let c : ℝ := 1/(2*K)
  have hc : 0<c := by unfold c; positivity
  have hKc : K*c=1/2 := by unfold c; field_simp [hK.ne']
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hO.def hc)
  obtain ⟨a,ha⟩ := exists_nat_gt b
  let g : ℕ := (a+m+1)*p+q
  have hg0 : a+m+1≤g := by
    have h := Nat.mul_le_mul_left (a+m+1) (show 1≤p by omega)
    simpa only [Nat.mul_one] using h.trans (Nat.le_add_right _ _)
  have hgm : m≤g := by omega
  have hga : a≤g := by omega
  have hgp : 0<g := by omega
  have hg_mod : g%p=q := by
    unfold g
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt hq]
  have hgb : b≤(g:ℝ) := ha.le.trans (by exact_mod_cast hga)
  have hTest := hb (g:ℝ) hgb
  rw [hEval g hgm hg_mod,Polynomial.eval_pow,Polynomial.eval_X] at hTest
  rw [Real.norm_of_nonneg (by positivity : 0≤(g:ℝ)^d)] at hTest
  have hAbs : N g ≤ c*(g:ℝ)^d :=
    (by simpa only [Real.norm_eq_abs] using (le_abs_self (N g)).trans hTest)
  have hHalf : K*N g ≤ (1/2)*(g:ℝ)^d := by
    rw [← hKc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hAbs hK.le
  have hPos : 0 < (g:ℝ)^d := pow_pos (by exact_mod_cast hgp) _
  nlinarith [hLow g hgm,hHalf]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanTrueCountGrowth.lean =====
section
namespace CyrusianKaplan

open Finset

private theorem box_power_le_factorial_mul_choose {q k n : ℕ} (h : q+k≤n+1) :
    q^k≤k.factorial*n.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left (by omega : q≤n+1-k) k).trans
    (n.pow_sub_le_descFactorial k)

/-- A full-dimensional sub-box without exceptional coincidences.
High gaps are confined close to g, while sufficiently large low
members have sums above the high box and leave differences below
the low box. Every such pair passes the actual closure tests. -/
theorem uniform_box_subset_admissible (g r : ℕ) (_hg : 0<g) :
    ((Finset.Ioc g (g+g/8)).powersetCard r ×ˢ
      (Finset.Ioc (3*g/4) (7*g/8)).powersetCard r) ⊆ admissibleEncodingPairs g r := by
  intro P hP
  rcases P with ⟨A,B⟩
  obtain ⟨⟨hA,hAC⟩,⟨hB,hBC⟩⟩ :=
    (Finset.mem_product.mp hP).imp (Finset.mem_powersetCard.mp) (Finset.mem_powersetCard.mp)
  apply (mem_admissibleEncodingPairs_iff g r A B).mpr
  refine ⟨⟨?_,hAC⟩,⟨?_,hBC⟩,?_,?_⟩
  · intro a ha
    have h := Finset.mem_Ioc.mp (hA ha)
    exact Finset.mem_Ioo.mpr ⟨h.1,by omega⟩
  · intro b hb
    have h := Finset.mem_Ioc.mp (hB hb)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro b hb c hc
    have hb' := Finset.mem_Ioc.mp (hB hb)
    have hc' := Finset.mem_Ioc.mp (hB hc)
    exact Or.inr (Or.inr ⟨by omega,fun h =>
      have hi := Finset.mem_Ioc.mp (hA h)
      by omega⟩)
  · intro a ha b hb h
    have ha' := Finset.mem_Ioc.mp (hA ha)
    have hb' := Finset.mem_Ioc.mp (hB hb)
    rcases h with h0 | ⟨_,hMem⟩ | ⟨hOver,_⟩
    · omega
    · have hLow := Finset.mem_Ioc.mp (hB hMem)
      omega
    · omega

/-- A quantitative full-degree lower bound for the actual semigroup
count, independent of coefficient or regularity claims about
Ehrhart quasipolynomials. -/
theorem exact_ordinarization_count_scaled_power_lower (g r : ℕ)
    (hr : 1≤r) (hg : 32*r≤g) :
    g^(2*r) ≤ (32^(2*r)*(r.factorial*r.factorial)) *
      Nat.card (ExactOrdinarizationClass g r) := by
  let A := Finset.Ioc g (g+g/8)
  let B := Finset.Ioc (3*g/4) (7*g/8)
  let q := g/16
  have hiA : q+r≤A.card+1 := by
    unfold A q
    rw [Nat.card_Ioc]
    omega
  have hiB : q+r≤B.card+1 := by
    unfold B q
    rw [Nat.card_Ioc]
    omega
  have hA := box_power_le_factorial_mul_choose hiA
  have hB := box_power_le_factorial_mul_choose hiB
  have hChosen : A.card.choose r * B.card.choose r ≤ (admissibleEncodingPairs g r).card := by
    have h := Finset.card_le_card (uniform_box_subset_admissible g r (by omega))
    simpa only [A,B,Finset.card_product,Finset.card_powersetCard] using h
  have hQ : q^(2*r) ≤ (r.factorial*r.factorial)*(admissibleEncodingPairs g r).card := by
    calc
      _ = q^r*q^r := by rw [← pow_add,two_mul]
      _ ≤ (r.factorial*A.card.choose r)*(r.factorial*B.card.choose r) :=
        Nat.mul_le_mul hA hB
      _ = (r.factorial*r.factorial)*(A.card.choose r*B.card.choose r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hChosen
  have hgq : g≤32*q := by unfold q; omega
  rw [exact_ordinarization_count,mul_assoc]
  calc
    _ ≤ (32*q)^(2*r) := Nat.pow_le_pow_left hgq _
    _ = 32^(2*r)*q^(2*r) := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hQ

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanExactDegreeReduction.lean =====
section
namespace CyrusianKaplan

open Polynomial
open scoped BigOperators

/-- Reduces the exact quasipolynomial assertion to the remaining
per-stratum counting theorem. The exact finite sum and common period
preserve all positive genera and do not weaken the scope to eventual. -/
theorem ordinarization_quasipolynomial_of_literal_strata (r : ℕ)
    (h : ∀ s : TupleAffineTest r → Ordering,
      HasPositiveGenusQuasipolynomial
        (fun g => (Nat.card (tupleLatticeFibre g r s) : ℚ)) (2*r)) :
    HasPositiveGenusQuasipolynomial
      (fun g => (Nat.card (ExactOrdinarizationClass g r) : ℚ)) (2*r) := by
  have eq : (fun g => (Nat.card (ExactOrdinarizationClass g r) : ℚ)) =
      fun g => ∑ s : TupleAffineTest r → Ordering, (Nat.card (tupleLatticeFibre g r s):ℚ) := by
    funext g
    exact_mod_cast exact_ordinarization_count_sum_lattice_fibres g r
  rw [eq]
  exact positive_genus_quasipolynomial_sum _ _ h

/-- Once the literal stratum counts yield a quasipolynomial of
degree at most 2r, the verified actual-count growth forces exact
degree 2r in every residue class. No Ehrhart leading coefficient
is used for the lower degree bound. -/
theorem ordinarization_exact_degree_of_quasipolynomial (r : ℕ) (hr : 1≤r)
    (h : HasPositiveGenusQuasipolynomial
      (fun g => (Nat.card (ExactOrdinarizationClass g r) : ℚ)) (2*r)) :
    ∃ p : ℕ, ∃ hp : 0<p, ∃ P : Fin p → ℚ[X],
      (∀ s, (P s).natDegree=2*r) ∧
      ∀ g : ℕ, 0<g →
        (Nat.card (ExactOrdinarizationClass g r):ℚ)=
          (P ⟨g%p,Nat.mod_lt _ hp⟩).eval (g:ℚ) := by
  obtain ⟨p,hp,P,hD,hEq⟩ := h
  refine ⟨p,hp,P,?_,hEq⟩
  intro s
  apply le_antisymm (hD s)
  let R := (P s).map (algebraMap ℚ ℝ)
  let N (g : ℕ) : ℝ := Nat.card (ExactOrdinarizationClass g r)
  let K : ℕ := 32^(2*r)*(r.factorial*r.factorial)
  have hK : 0<(K:ℝ) := by
    have hkn : 0<K := by unfold K; positivity
    exact_mod_cast hkn
  have hLow (g : ℕ) (hg : 32*r≤g) : (g:ℝ)^(2*r)≤(K:ℝ)*N g := by
    have hh := exact_ordinarization_count_scaled_power_lower g r hr hg
    change g^(2*r)≤K*Nat.card (ExactOrdinarizationClass g r) at hh
    unfold N
    exact_mod_cast hh
  have hEval (g : ℕ) (hg : 32*r≤g) (hmod : g%p=s.val) :
      R.eval (g:ℝ)=N g := by
    have he := hEq g (by omega)
    have hs : (⟨g%p,Nat.mod_lt _ hp⟩ : Fin p)=s := Fin.ext hmod
    rw [hs] at he
    have hc : (algebraMap ℚ ℝ) (g:ℚ)=(g:ℝ) := map_natCast _ _
    unfold R N
    rw [← hc,Polynomial.eval_map_apply,← he,map_natCast]
  have hDeg := positive_growth_forces_residue_degree N (2*r) (32*r) p s.val hp s.isLt R
      (K:ℝ) hK hLow hEval
  have hn : 2*r≤R.natDegree := by
    exact_mod_cast hDeg.trans (Polynomial.degree_le_natDegree (p:=R))
  simpa only [R,Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective] using hn

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanStratumQuasipolynomial.lean =====
section
namespace CyrusianKaplan
open Set Polynomial

private theorem tuplePositiveSMul_injective {r : ℕ} {c : ℝ} (hc : 0<c) :
    Function.Injective (fun x : TupleSpace r => c • x) := by
  intro x y h
  have e : c⁻¹ • (c • x) = c⁻¹ • (c • y) := congrArg (fun z : TupleSpace r => c⁻¹ • z) h
  simpa [smul_smul,inv_mul_cancel₀ hc.ne'] using e

private noncomputable def tileLatticeSumEquiv {r N g : ℕ}
    {s : TupleAffineTest r→Ordering}
    (hg : 0<g) (v : Fin N→RationalSimplexTile r) (hv : IsSignFibreTriangulation s v)
    (hA : ∃ x∈admissibleTupleRegion r 1,x∈affineSignFibre (tupleAffineForm 1) s) :
    (Σ j : Fin N,(v j).lattice g) ≃ tupleLatticeFibre g r s := by
  let x₀ := hA.choose
  have hx₀ := hA.choose_spec.1
  have hs₀ := hA.choose_spec.2
  have hp : (0:ℝ)<(g:ℝ) := by exact_mod_cast hg
  have hAd (x : TupleSpace r) (hx : x∈affineSignFibre (tupleAffineForm 1) s) :
      x∈admissibleTupleRegion r 1 :=
    (admissibleTupleRegion_sign_invariant 1 ((show _=s from hx).trans (show _=s from hs₀).symm)).mpr hx₀
  let F (u : Σ j : Fin N,(v j).lattice g) : tupleLatticeFibre g r s := by
    let x := u.2.property.choose
    have hx := u.2.property.choose_spec.1
    have he : (g:ℝ) • x = integerTupleCast r u.2.val := u.2.property.choose_spec.2
    have hS := (hv.2.1 x).mpr ⟨u.1,hx⟩
    have hA' : integerTupleCast r u.2.val∈admissibleTupleRegion r (g:ℝ) := by
      rw [← he]
      simpa only [mul_one] using (admissibleTupleRegion_scale_iff hp 1 x).mpr (hAd x hS)
    refine ⟨⟨_,hA',(integer_lattice_iff_natural_in_admissible_region hA').mp (mem_range_self _)⟩,?_⟩
    change affineSignCode (tupleAffineForm (g:ℝ)) (integerTupleCast r u.2.val)=s
    have h := tuple_sign_code_scale (1:ℝ) hp x
    rwa [mul_one,he,hS] at h
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨j,z⟩ ⟨k,w⟩ e
    have hI : integerTupleCast r z.val = integerTupleCast r w.val :=
      congrArg (fun p : tupleLatticeFibre g r s => p.val.val) e
    obtain ⟨x,hx,hxe⟩ := z.property
    obtain ⟨y,hy,hye⟩ := w.property
    have he : x=y := tuplePositiveSMul_injective hp (hxe.trans (hI.trans hye.symm))
    have hjk : j=k := by
      by_contra hn
      exact Set.disjoint_left.mp (hv.2.2 hn) hx (he.symm ▸ hy)
    subst k
    have hz : z=w := Subtype.ext (integerTupleCast_injective r hI)
    cases hz
    rfl
  · intro p
    have hZ := (integer_lattice_iff_natural_in_admissible_region p.val.property.1).mpr p.val.property.2
    obtain ⟨z,hz⟩ := hZ
    have hpS : p.val.val∈affineSignFibre (tupleAffineForm (g:ℝ)) s := p.property
    rw [tuple_sign_fibre_is_dilation hp] at hpS
    obtain ⟨x,hx,he⟩ := hpS
    obtain ⟨j,hj⟩ := (hv.2.1 x).mp hx
    let q : (v j).lattice g := ⟨z,x,hj,he.trans hz.symm⟩
    exact ⟨⟨j,q⟩,Subtype.ext (Subtype.ext hz)⟩

private theorem card_tileLatticeSum {r N g : ℕ} {s : TupleAffineTest r→Ordering}
    (hg : 0<g) (v : Fin N→RationalSimplexTile r) (hv : IsSignFibreTriangulation s v)
    (hA : ∃ x∈admissibleTupleRegion r 1,x∈affineSignFibre (tupleAffineForm 1) s) :
    Nat.card (tupleLatticeFibre g r s) = ∑ j,Nat.card ((v j).lattice g) := by
  classical
  let e := tileLatticeSumEquiv hg v hv hA
  have : Finite (tupleLatticePoints g r) := Finite.of_equiv _ (ordinarizationTupleLatticeEquiv g r)
  have hF : Finite (tupleLatticeFibre g r s) := by unfold tupleLatticeFibre; infer_instance
  have hFinite : Finite (Σ j : Fin N,(v j).lattice g) := Finite.of_equiv _ e.symm
  let (j : Fin N) : Fintype ((v j).lattice g) := @Fintype.ofFinite _
    (Finite.of_injective (fun z => (⟨j,z⟩ : Σ k : Fin N,(v k).lattice g))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2))
  rw [← Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

/-- The actual sign fibre count (zero for inactive sign patterns)
is a genuine quasi-polynomial on every positive genus. -/
theorem literal_tuple_stratum_quasipolynomial (r : ℕ) (s : TupleAffineTest r→Ordering) :
    HasPositiveGenusQuasipolynomial
      (fun g => (Nat.card (tupleLatticeFibre g r s):ℚ)) (2*r) := by
  classical
  by_cases hA : ∃ x∈admissibleTupleRegion r 1,x∈affineSignFibre (tupleAffineForm 1) s
  · obtain ⟨x,hAd,hS⟩ := hA
    have hA : ∃ x∈admissibleTupleRegion r 1,x∈affineSignFibre (tupleAffineForm 1) s := ⟨x,hAd,hS⟩
    obtain ⟨N,v,hv⟩ := compact_tupleSignFibre_triangulation s
      (isCompact_admissibleWeakSignRegion 1 s x hAd hS) ⟨x,hS⟩
    have hh := positive_genus_quasipolynomial_sum
      (fun j : Fin N => fun g => (Nat.card ((v j).lattice g):ℚ)) (r+r)
      (fun j => (v j).lattice_quasipolynomial)
    rw [← two_mul] at hh
    obtain ⟨p,hp,P,hD,hE⟩ := hh
    refine ⟨p,hp,P,hD,fun g hg => ?_⟩
    change (Nat.card (tupleLatticeFibre g r s):ℚ)=_
    calc
      _ = ∑ j,(Nat.card ((v j).lattice g):ℚ) := by exact_mod_cast card_tileLatticeSum hg v hv hA
      _ = _ := hE g hg
  · refine ⟨1,Nat.one_pos,fun _ => 0,by simp,?_⟩
    intro g hg
    have hpos : (0:ℝ)<(g:ℝ) := by exact_mod_cast hg
    have hEmpty : IsEmpty (tupleLatticeFibre g r s) := ⟨fun p => hA (by
      have hS : p.val.val∈affineSignFibre (tupleAffineForm (g:ℝ)) s := p.property
      rw [tuple_sign_fibre_is_dilation hpos] at hS
      obtain ⟨x,hx,he⟩ := hS
      refine ⟨x,?_,hx⟩
      apply (admissibleTupleRegion_scale_iff hpos (1:ℝ) x).mp
      change (g:ℝ) • x=p.val.val at he
      rw [mul_one,he]
      exact p.val.property.1)⟩
    simp

/-- The actual ordinarization count is a single quasi-polynomial
with exact degree 2r in every residue class, for each r≥1. -/
theorem exact_ordinarization_quasipolynomial (r : ℕ) (hr : 1≤r) :
    ∃ p : ℕ, ∃ hp : 0<p, ∃ P : Fin p → ℚ[X],
      (∀ s, (P s).natDegree=2*r) ∧
      ∀ g : ℕ, 0<g →
        (Nat.card (ExactOrdinarizationClass g r):ℚ)=
          (P ⟨g%p,Nat.mod_lt _ hp⟩).eval (g:ℚ) := by
  exact ordinarization_exact_degree_of_quasipolynomial r hr
    (ordinarization_quasipolynomial_of_literal_strata r (literal_tuple_stratum_quasipolynomial r))

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanExactDegreeCheckpoint.lean =====
section
/-! The all-positive-genus quasi-polynomial of exact degree 2r for
each fixed positive r, on the actual numerical-semigroup count.
The eventual increase in genus is a separate statement. -/
end

-- ===== from lean/Conjectures/CyrusianKaplanBaselineCount.lean =====
section
namespace CyrusianKaplan

open Finset
open scoped BigOperators

abbrev BaselineRow := Σ _ : ℕ, Finset ℕ × Finset ℕ

/-- For each allowed least positive low member t, choose r high
gaps from (g,g+t] and r−1 further low members from (t,g]. -/
def baselineRows (g r : ℕ) : Finset BaselineRow :=
  (Finset.Ioc (g/2) g).sigma (fun t=>
    (Finset.Ioc g (g+t)).powersetCard r ×ˢ (Finset.Ioc t g).powersetCard (r-1))

def baselineDecode (z : BaselineRow) : Finset ℕ × Finset ℕ :=
  (z.2.1,insert z.1 z.2.2)

def baselinePairs (g r : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (baselineRows g r).image baselineDecode

private theorem baseline_tail_subset {g r t : ℕ} {A B : Finset ℕ}
    (h : (⟨t,A,B⟩:BaselineRow)∈baselineRows g r) : B⊆Finset.Ioc t g := by
  exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_sigma.mp h).2).2).1

theorem baselineDecode_injOn (g r : ℕ) :
    ((baselineRows g r : Finset BaselineRow) : Set BaselineRow).InjOn baselineDecode := by
  rintro ⟨t,A,B⟩ hx ⟨s,C,D⟩ hy he
  have hxB := baseline_tail_subset hx
  have hyD := baseline_tail_subset hy
  have hA : A=C := congrArg Prod.fst he
  have hB : insert t B=insert s D := congrArg Prod.snd he
  have h1 : s≤t := by
    have ht : t∈insert s D := by rw [← hB]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp ht with h|h
    · exact h.ge
    · exact (Finset.mem_Ioc.mp (hyD h)).1.le
  have h2 : t≤ s := by
    have hs : s∈insert t B := by rw [hB]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hs with h|h
    · exact h.ge
    · exact (Finset.mem_Ioc.mp (hxB h)).1.le
  have ht : t=s := le_antisymm h2 h1
  subst s
  have hNt : t∉B := fun h=>lt_irrefl _ (Finset.mem_Ioc.mp (hxB h)).1
  have hMt : t∉D := fun h=>lt_irrefl _ (Finset.mem_Ioc.mp (hyD h)).1
  have hRest : B=D := by
    ext n
    by_cases hn : n=t
    · simp [hn,hNt,hMt]
    · have h : n∈insert t B ↔ n∈insert t D := by rw [hB]
      simpa only [Finset.mem_insert,hn,false_or] using h
  rw [hA,hRest]

/-- Exact finite version of the binomial baseline (3) of the
written proof, for every genus and fixed positive r. -/
theorem card_baselinePairs (g r : ℕ) :
    (baselinePairs g r).card =
      ∑ t ∈ Finset.Ioc (g/2) g, (g-t).choose (r-1)*t.choose r := by
  unfold baselinePairs
  rw [Finset.card_image_of_injOn (baselineDecode_injOn g r)]
  unfold baselineRows
  rw [Finset.card_sigma]
  simp only [Finset.card_product,Finset.card_powersetCard,Nat.card_Ioc,Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro t _
  exact Nat.mul_comm _ _

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanOffHyperplanes.lean =====
section
namespace CyrusianKaplan

/-- The baseline off the arrangement in the written proof. Pairwise
bounds are equivalent to the extremal bound when both tuples are nonempty. -/
def TupleBaseline {r : ℕ} (g : ℝ) (a b : Fin r → ℝ) : Prop :=
  (∀ i, g < b i + b i) ∧ ∀ i j, a i - b j < g

/-- The equalities needed to compare the actual admissible region and
the baseline. Equalities that only define their shared box are unnecessary. -/
def OffCorrectionHyperplanes {r : ℕ} (g : ℝ) (a b : Fin r → ℝ) : Prop :=
  (∀ i, b i + b i ≠ g) ∧
  (∀ i j k, b i + b j ≠ b k) ∧
  (∀ i j k, b i + b j ≠ a k) ∧
  (∀ i j, a i - b j ≠ g) ∧
  (∀ i j k, a i - b j ≠ a k)

/-- Off the explicit equality hyperplanes, the closure tests select
exactly the baseline inside the common ordered box. -/
theorem real_admissibility_iff_baseline_off_hyperplanes {r : ℕ} (g : ℝ)
    (a b : Fin r → ℝ) (ha : StrictMono a) (hb : StrictMono b)
    (hA : ∀ i, g < a i ∧ a i < 2 * g)
    (hB : ∀ i, 0 < b i ∧ b i ≤ g)
    (hOff : OffCorrectionHyperplanes g a b) :
    RealAdmissibleEncoding g r (indexedFinset a) (indexedFinset b) ↔
      TupleBaseline g a b := by
  rcases hOff with ⟨_hDouble,hLow,hHigh,hDiff,hGap⟩
  rw [real_admissibility_iff_ordered_tuple_tests g a b ha hb]
  constructor
  · rintro ⟨_,_,hPlus,hMinus⟩
    constructor
    · intro i
      rcases hPlus i i with h0 | ⟨_hLe,k,hk⟩ | ⟨hGt,_⟩
      · have := (hB i).1
        linarith
      · exact (hLow i i k hk.symm).elim
      · exact hGt
    · intro i j
      by_contra! hLe
      exact hMinus i j (Or.inr (Or.inr
        ⟨lt_of_le_of_ne hLe (Ne.symm (hDiff i j)),hGap i j⟩))
  · rintro ⟨hAbove,hBelow⟩
    refine ⟨hA,hB,?_,?_⟩
    · intro i j
      exact Or.inr (Or.inr ⟨by linarith [hAbove i,hAbove j],hHigh i j⟩)
    · intro i j h
      rcases h with h0 | ⟨_,k,hk⟩ | ⟨hG,_⟩
      · linarith [(hA i).1,(hB j).2]
      · exact hHigh j k i (by linarith)
      · exact (not_lt_of_ge hG.le) (hBelow i j)

/-- A doubling exceptional hyperplane can meet an admissible encoding
only where a low member also lies on a genus boundary. This is the
second equation used in the written codimension argument. -/
theorem doubling_hyperplane_forces_genus_boundary {r : ℕ} (g : ℝ)
    (a b : Fin r → ℝ) (ha : StrictMono a) (hb : StrictMono b)
    (h : RealAdmissibleEncoding g r (indexedFinset a) (indexedFinset b))
    (i : Fin r) (hi : b i + b i = g) : ∃ k, b k = g := by
  obtain ⟨_,hB,hPlus,_⟩ := (real_admissibility_iff_ordered_tuple_tests g a b ha hb).mp h
  have hPos : 0 < g := by linarith [(hB i).1]
  have hMem := hPlus i i
  rw [hi] at hMem
  rcases hMem with h0 | ⟨_,k,hk⟩ | ⟨hLt,_⟩
  · exact (hPos.ne' h0).elim
  · exact ⟨k,hk⟩
  · exact (lt_irrefl _ hLt).elim

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanCorrectionSupport.lean =====
section
namespace CyrusianKaplan

open Set

/-- The closed baseline includes the endpoint a=2g when it is
permitted by a-b≤g. That endpoint was excluded from the true
semigroup region but must not be discarded from the baseline. -/
def baselineTupleRegion (r : ℕ) (g : ℝ) : Set (TupleSpace r) :=
  {z | StrictMono z.1 ∧ StrictMono z.2 ∧
      (∀ i,g<z.1 i ∧ z.1 i≤2*g) ∧ (∀ i,0<z.2 i ∧ z.2 i≤g) ∧
      (∀ i,g<z.2 i+z.2 i) ∧ ∀ i j,z.1 i-z.2 j≤g}

def regularCorrectionPoint {r : ℕ} (g : ℝ) (z : TupleSpace r) : Prop :=
  OffCorrectionHyperplanes g z.1 z.2 ∧ ∀ i,z.1 i≠2*g

theorem baseline_and_admissible_iff_at_regular_point {r : ℕ} (g : ℝ) (z : TupleSpace r)
    (h : regularCorrectionPoint g z) :
    z ∈ admissibleTupleRegion r g ↔ z ∈ baselineTupleRegion r g := by
  constructor
  · intro ⟨ha,hb,hR⟩
    have hTests :=
      (real_admissibility_iff_ordered_tuple_tests g z.1 z.2 ha hb).mp hR
    have hBase :=
      (real_admissibility_iff_baseline_off_hyperplanes g z.1 z.2 ha hb
        hTests.1 hTests.2.1 h.1).mp hR
    exact ⟨ha,hb,fun i => ⟨(hTests.1 i).1,(hTests.1 i).2.le⟩,hTests.2.1,
      hBase.1,fun i j => (hBase.2 i j).le⟩
  · intro ⟨ha,hb,hA,hB,hSum,hDiff⟩
    have hA' (i : Fin r) : g<z.1 i ∧ z.1 i<2*g :=
      ⟨(hA i).1,lt_of_le_of_ne (hA i).2 (h.2 i)⟩
    have hD (i j : Fin r) : z.1 i-z.2 j<g :=
      lt_of_le_of_ne (hDiff i j) (h.1.2.2.2.1 i j)
    exact ⟨ha,hb,(real_admissibility_iff_baseline_off_hyperplanes g z.1 z.2 ha hb
        hA' hB h.1).mpr ⟨hSum,hD⟩⟩

/-- The set-theoretic correction support is contained in the
exceptional affine arrangement, in either direction. -/
theorem both_corrections_supported_on_exceptional_rows (r : ℕ) (g : ℝ) :
    ((admissibleTupleRegion r g \ baselineTupleRegion r g) ∪
      (baselineTupleRegion r g \ admissibleTupleRegion r g)) ⊆
      {z | ¬regularCorrectionPoint g z} := by
  intro z hz (hReg : regularCorrectionPoint g z)
  have h := baseline_and_admissible_iff_at_regular_point g z hReg
  rcases hz with ⟨hta,htb⟩|⟨htb,hta⟩
  · exact htb (h.mp hta)
  · exact hta (h.mpr htb)

theorem admissible_doubling_forces_distinct_boundary_row {r : ℕ} (g : ℝ) (hg : 0<g)
    (z : TupleSpace r) (hz : z ∈ admissibleTupleRegion r g)
    (i : Fin r) (hi : z.2 i+z.2 i=g) :
    ∃ k, k≠i ∧ z.2 k=g := by
  obtain ⟨ha,hb,hR⟩ := hz
  obtain ⟨k,hk⟩ := doubling_hyperplane_forces_genus_boundary g z.1 z.2 ha hb hR i hi
  refine ⟨k,?_,hk⟩
  intro he
  subst k
  linarith

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanBaselineTuplePairs.lean =====
section
namespace CyrusianKaplan
open Finset Set

theorem baselinePairs_mem_iff {g r : ℕ} (hr : 1≤r) (A B : Finset ℕ) :
    (A,B)∈baselinePairs g r ↔ A.card=r ∧ B.card=r ∧
      (∀ b∈B,g<b+b ∧ b≤g) ∧ (∀ a∈A,g<a ∧ ∀ b∈B,a≤g+b) := by
  constructor
  · intro h
    obtain ⟨⟨t,C,D⟩,hRow,he⟩ := Finset.mem_image.mp h
    have eA : C=A := congrArg Prod.fst he
    have eB : insert t D=B := congrArg Prod.snd he
    have ht : g/2<t ∧ t≤g := Finset.mem_Ioc.mp (Finset.mem_sigma.mp hRow).1
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp hRow).2
    obtain ⟨hcS,hcCard⟩ := Finset.mem_powersetCard.mp hc
    obtain ⟨hdS,hdCard⟩ := Finset.mem_powersetCard.mp hd
    have hNt : t∉D := fun h => lt_irrefl _ (Finset.mem_Ioc.mp (hdS h)).1
    subst A
    subst B
    have hCard : (insert t D).card=r := by
      rw [Finset.card_insert_of_notMem hNt,hdCard]
      omega
    have hRange (b : ℕ) (hb : b∈insert t D) : t≤b ∧ b≤g := by
      rcases Finset.mem_insert.mp hb with h|h
      · subst b; exact ⟨le_rfl,ht.2⟩
      · have he := Finset.mem_Ioc.mp (hdS h)
        exact ⟨he.1.le,he.2⟩
    refine ⟨hcCard,hCard,?_,?_⟩
    · intro b hb
      have := hRange b hb
      omega
    · intro a ha
      have ha' := Finset.mem_Ioc.mp (hcS ha)
      exact ⟨ha'.1,fun b hb => ha'.2.trans (Nat.add_le_add_left (hRange b hb).1 g)⟩
  · rintro ⟨hA,hB,hLow,hHigh⟩
    have hbn : B.Nonempty := Finset.card_pos.mp (by omega)
    let t := B.min' hbn
    have ht : t∈B := Finset.min'_mem _ _
    have hb := hLow t ht
    let D := B.erase t
    have hd : D.card=r-1 := by rw [Finset.card_erase_of_mem ht,hB]
    have hD : D⊆Finset.Ioc t g := by
      intro b hb'
      have h := Finset.mem_erase.mp hb'
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne (Finset.min'_le _ _ h.2) h.1.symm,
        (hLow b h.2).2⟩
    have hC : A⊆Finset.Ioc g (g+t) := by
      intro a ha
      exact Finset.mem_Ioc.mpr ⟨(hHigh a ha).1,(hHigh a ha).2 t ht⟩
    refine Finset.mem_image.mpr ⟨⟨t,A,D⟩,?_,?_⟩
    · have htCut : g/2<t := by omega
      apply Finset.mem_sigma.mpr
      exact ⟨Finset.mem_Ioc.mpr ⟨htCut,hb.2⟩,Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hC,hA⟩,Finset.mem_powersetCard.mpr ⟨hD,hd⟩⟩⟩
    · exact Prod.ext rfl (Finset.insert_erase ht)

/-- Check directly that the sorted natural coordinates enumerate
exactly the baseline row construction, including the upper boundary. -/
theorem natTupleCast_mem_baseline_iff {g r : ℕ} (hr : 1≤r) (a b : Fin r→ℕ) :
    natTupleCast r (a,b)∈baselineTupleRegion r (g:ℝ) ↔ StrictMono a ∧ StrictMono b ∧
      (indexedFinset a,indexedFinset b)∈baselinePairs g r := by
  rw [baselinePairs_mem_iff hr]
  change (StrictMono (fun i => (a i:ℝ)) ∧ StrictMono (fun i => (b i:ℝ)) ∧
      (∀ i,(g:ℝ)<(a i:ℝ) ∧ (a i:ℝ)≤2*(g:ℝ)) ∧ (∀ i,0<(b i:ℝ) ∧ (b i:ℝ)≤(g:ℝ)) ∧
      (∀ i,(g:ℝ)<(b i:ℝ)+(b i:ℝ)) ∧ ∀ i j,(a i:ℝ)-(b j:ℝ)≤(g:ℝ)) ↔ _
  constructor
  · rintro ⟨ha,hb,hA,hB,hLo,hHi⟩
    have ha' : StrictMono a := fun i j hij => Nat.cast_lt.mp (ha hij)
    have hb' : StrictMono b := fun i j hij => Nat.cast_lt.mp (hb hij)
    refine ⟨ha',hb',card_indexedFinset _ ha',card_indexedFinset _ hb',?_,?_⟩
    · rw [forall_indexedFinset_iff]
      intro i
      exact ⟨by exact_mod_cast hLo i,by exact_mod_cast (hB i).2⟩
    · rw [forall_indexedFinset_iff]
      intro i
      refine ⟨by exact_mod_cast (hA i).1,?_⟩
      rw [forall_indexedFinset_iff]
      intro j
      have he : (a i:ℝ)≤(g:ℝ)+(b j:ℝ) := by linarith [hHi i j]
      exact_mod_cast he
  · rintro ⟨ha,hb,_,_,hLow,hHigh⟩
    rw [forall_indexedFinset_iff] at hLow hHigh
    have hD (i j : Fin r) : (a i:ℝ)≤(g:ℝ)+(b j:ℝ) := by
      have h := (forall_indexedFinset_iff b _).mp (hHigh i).2 j
      exact_mod_cast h
    have hBg (j : Fin r) : (b j:ℝ)≤(g:ℝ) := by exact_mod_cast (hLow j).2
    let zero : Fin r := ⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩
    refine ⟨(fun i j h => Nat.cast_lt.mpr (ha h)),(fun i j h => Nat.cast_lt.mpr (hb h)),?_,?_,?_,?_⟩
    · intro i
      exact ⟨by exact_mod_cast (hHigh i).1,by linarith [hD i zero,hBg zero]⟩
    · intro i
      exact ⟨by exact_mod_cast (show 0<b i by have := (hLow i).1; omega),hBg i⟩
    · intro i
      exact_mod_cast (hLow i).1
    · intro i j
      linarith [hD i j]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanBaselineIntegerLattice.lean =====
section
namespace CyrusianKaplan
open Set

def BaselineIntegerPoints (g r : ℕ) :=
  {z : (Fin r→ℤ) × (Fin r→ℤ) // integerTupleCast r z∈baselineTupleRegion r (g:ℝ)}

def natBaselinePoint (g r : ℕ) :=
  {z : (Fin r→ℕ) × (Fin r→ℕ) // natTupleCast r z∈baselineTupleRegion r (g:ℝ)}

def liftNatPair {r : ℕ} (z : (Fin r→ℕ) × (Fin r→ℕ)) : (Fin r→ℤ) × (Fin r→ℤ) :=
  (fun i => z.1 i,fun i => z.2 i)

theorem integerTupleCast_liftNatPair {r : ℕ} (z : (Fin r→ℕ) × (Fin r→ℕ)) :
    integerTupleCast r (liftNatPair z)=natTupleCast r z := by
  apply Prod.ext <;> funext i
  · exact Int.cast_natCast (z.1 i)
  · exact Int.cast_natCast (z.2 i)

def baselineNatIntEquiv (g r : ℕ) : natBaselinePoint g r ≃ BaselineIntegerPoints g r where
  toFun z := ⟨liftNatPair z.val,(integerTupleCast_liftNatPair z.val).symm ▸ z.property⟩
  invFun z := by
    let u : (Fin r→ℕ) × (Fin r→ℕ) := (fun i => (z.val.1 i).toNat,fun i => (z.val.2 i).toNat)
    have h0 (i : Fin r) : 0≤z.val.1 i := by
      have h : (0:ℝ)≤(z.val.1 i:ℝ) := (Nat.cast_nonneg g).trans (z.property.2.2.1 i).1.le
      exact_mod_cast h
    have h1 (i : Fin r) : 0≤z.val.2 i := by
      have h : (0:ℝ)≤(z.val.2 i:ℝ) := (z.property.2.2.2.1 i).1.le
      exact_mod_cast h
    have h : liftNatPair u=z.val := by
      apply Prod.ext <;> funext i
      · exact Int.toNat_of_nonneg (h0 i)
      · exact Int.toNat_of_nonneg (h1 i)
    refine ⟨u,?_⟩
    rw [← integerTupleCast_liftNatPair,h]
    exact z.property
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · exact Int.toNat_natCast (z.val.1 i)
    · exact Int.toNat_natCast (z.val.2 i)
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · have h : (0:ℝ)≤(z.val.1 i:ℝ) := (Nat.cast_nonneg g).trans (z.property.2.2.1 i).1.le
      exact Int.toNat_of_nonneg (by exact_mod_cast h)
    · have h : (0:ℝ)≤(z.val.2 i:ℝ) := (z.property.2.2.2.1 i).1.le
      exact Int.toNat_of_nonneg (by exact_mod_cast h)

noncomputable def baselineNatPairsEquiv (g r : ℕ) (hr : 1≤r) :
    natBaselinePoint g r ≃ ↥(baselinePairs g r) := by
  let f (p : natBaselinePoint g r) : ↥(baselinePairs g r) :=
    ⟨(indexedFinset p.val.1,indexedFinset p.val.2),
      ((natTupleCast_mem_baseline_iff hr _ _).mp p.property).2.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    obtain ⟨ha,ha',_⟩ := (natTupleCast_mem_baseline_iff hr _ _).mp a.property
    obtain ⟨hb,hb',_⟩ := (natTupleCast_mem_baseline_iff hr _ _).mp b.property
    have he := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((sortedCoordinateEquiv r ℕ).injective
        (Subtype.ext (congrArg Prod.fst he) :
          sortedCoordinateEquiv r ℕ ⟨a.val.1,ha⟩=sortedCoordinateEquiv r ℕ ⟨b.val.1,hb⟩))
    · exact congrArg Subtype.val ((sortedCoordinateEquiv r ℕ).injective
        (Subtype.ext (congrArg Prod.snd he) :
          sortedCoordinateEquiv r ℕ ⟨a.val.2,ha'⟩=sortedCoordinateEquiv r ℕ ⟨b.val.2,hb'⟩))
  · intro p
    obtain ⟨hA,hB,_,_⟩ := (baselinePairs_mem_iff hr _ _).mp p.property
    let a := (sortedCoordinateEquiv r ℕ).symm ⟨p.val.1,hA⟩
    let b := (sortedCoordinateEquiv r ℕ).symm ⟨p.val.2,hB⟩
    have ha : indexedFinset a.val = p.val.1 :=
      congrArg Subtype.val ((sortedCoordinateEquiv r ℕ).apply_symm_apply ⟨p.val.1,hA⟩)
    have hb : indexedFinset b.val = p.val.2 :=
      congrArg Subtype.val ((sortedCoordinateEquiv r ℕ).apply_symm_apply ⟨p.val.2,hB⟩)
    have h : (indexedFinset a.val,indexedFinset b.val)=p.val := Prod.ext ha hb
    exact ⟨⟨(a.val,b.val),(natTupleCast_mem_baseline_iff hr _ _).mpr
      ⟨a.property,b.property,h.symm ▸ p.property⟩⟩,Subtype.ext h⟩

/-- The closed-boundary baseline of the signed lattice correction
has exactly the Pascal-sum cardinality used in the written proof. -/
noncomputable def baselineIntegerPairsEquiv (g r : ℕ) (hr : 1≤r) :
    BaselineIntegerPoints g r ≃ ↥(baselinePairs g r) :=
  (baselineNatIntEquiv g r).symm.trans (baselineNatPairsEquiv g r hr)

theorem card_baselineIntegerPoints (g r : ℕ) (hr : 1≤r) :
    Nat.card (BaselineIntegerPoints g r) = (baselinePairs g r).card := by
  rw [Nat.card_congr (baselineIntegerPairsEquiv g r hr)]
  simp [Nat.card_eq_fintype_card]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanIntegerCorrection.lean =====
section
namespace CyrusianKaplan
open Set

def TrueIntegerPoints (g r : ℕ) :=
  {z : (Fin r→ℤ) × (Fin r→ℤ) // integerTupleCast r z∈admissibleTupleRegion r (g:ℝ)}

private noncomputable def integer_image_subtype_equiv {r : ℕ} (U : Set (TupleSpace r)) :
    {z : (Fin r→ℤ) × (Fin r→ℤ) // integerTupleCast r z ∈ U} ≃
      {x : TupleSpace r // x∈U ∧ x∈Set.range (integerTupleCast r)} := by
  let f (z : {z : (Fin r→ℤ) × (Fin r→ℤ) // integerTupleCast r z∈U}) :
      {x : TupleSpace r // x∈U ∧ x∈Set.range (integerTupleCast r)} :=
    ⟨integerTupleCast r z.val,z.property,Set.mem_range_self _⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact Subtype.ext (integerTupleCast_injective r (congrArg Subtype.val h))
  · intro x
    obtain ⟨z,hz⟩ := x.property.2
    exact ⟨⟨z,hz.symm ▸ x.property.1⟩,Subtype.ext hz⟩

theorem card_trueIntegerPoints (g r : ℕ) :
    Nat.card (TrueIntegerPoints g r) = Nat.card (ExactOrdinarizationClass g r) :=
  (Nat.card_congr (integer_image_subtype_equiv (admissibleTupleRegion r (g:ℝ)))).trans
    (exact_ordinarization_count_integer_lattice g r).symm

instance trueIntegerPoints_finite (g r : ℕ) : Finite (TrueIntegerPoints g r) := by
  let e := (integer_image_subtype_equiv (admissibleTupleRegion r (g:ℝ))).symm
  have : Finite (tupleLatticePoints g r) := Finite.of_equiv _ (ordinarizationTupleLatticeEquiv g r)
  have e₁ : tupleLatticePoints g r ≃ {x : TupleSpace r // x∈admissibleTupleRegion r (g:ℝ) ∧
      x∈Set.range (integerTupleCast r)} := by
    apply Equiv.subtypeEquivRight
    intro x
    constructor
    · intro h
      exact ⟨h.1,(integer_lattice_iff_natural_in_admissible_region h.1).mpr h.2⟩
    · intro h
      exact ⟨h.1,(integer_lattice_iff_natural_in_admissible_region h.1).mp h.2⟩
  exact Finite.of_equiv _ (e₁.trans e)

def integerCorrectionRegion (g r : ℕ) (positive : Bool) : Set ((Fin r→ℤ) × (Fin r→ℤ)) :=
  if positive then {z | integerTupleCast r z∈admissibleTupleRegion r (g:ℝ) ∧
                         integerTupleCast r z∉baselineTupleRegion r (g:ℝ)}
  else {z | integerTupleCast r z∈baselineTupleRegion r (g:ℝ) ∧
              integerTupleCast r z∉admissibleTupleRegion r (g:ℝ)}

abbrev IntegerCorrectionPoints (g r : ℕ) (positive : Bool) := ↥(integerCorrectionRegion g r positive)

private noncomputable def exclusive_and_common_equiv {α : Type*} (P Q : α→Prop) :
    {x // P x} ≃ ({x // P x ∧ Q x} ⊕ {x // P x ∧ ¬Q x}) := by
  classical
  refine
    { toFun := fun x => if H : Q x.val then .inl ⟨x.val,x.property,H⟩ else .inr ⟨x.val,x.property,H⟩,
      invFun := fun y => y.elim (fun x => ⟨x.val,x.property.1⟩) (fun x => ⟨x.val,x.property.1⟩),
      left_inv := ?_,
      right_inv := ?_ }
  · intro x
    by_cases h : Q x.val <;> simp [h]
  · intro y
    cases y with
    | inl a => simp [a.property.2]
    | inr b => simp [b.property.2]

/-- The overlap cancels exactly in the actual count minus the
closed-boundary binomial baseline. Only the two one-sided
integer-lattice corrections remain, with signs +1 and −1. -/
theorem exact_signed_integerCorrection (g r : ℕ) (hr : 1≤r) :
    (Nat.card (ExactOrdinarizationClass g r):ℚ) - ((baselinePairs g r).card:ℚ) =
      (Nat.card (IntegerCorrectionPoints g r true):ℚ) -
        (Nat.card (IntegerCorrectionPoints g r false):ℚ) := by
  let P : ((Fin r→ℤ) × (Fin r→ℤ)) → Prop :=
    fun z => integerTupleCast r z∈admissibleTupleRegion r (g:ℝ)
  let Q : ((Fin r→ℤ) × (Fin r→ℤ)) → Prop :=
    fun z => integerTupleCast r z∈baselineTupleRegion r (g:ℝ)
  have hB : Finite (BaselineIntegerPoints g r) := Finite.of_equiv _ (baselineIntegerPairsEquiv g r hr).symm
  have pF {R : ((Fin r→ℤ) × (Fin r→ℤ)) → Prop} :
      Finite {x // P x ∧ R x} := by
    let f : {x // P x ∧ R x} → TrueIntegerPoints g r := fun x => ⟨x.val,x.property.1⟩
    exact Finite.of_injective f
      (fun _ _ h => Subtype.ext (congrArg (fun q : TrueIntegerPoints g r => q.val) h))
  have qF {R : ((Fin r→ℤ) × (Fin r→ℤ)) → Prop} :
      Finite {x // Q x ∧ R x} := by
    let f : {x // Q x ∧ R x} → BaselineIntegerPoints g r := fun x => ⟨x.val,x.property.1⟩
    exact @Finite.of_injective _ _ hB f
      (fun _ _ h => Subtype.ext (congrArg (fun q : BaselineIntegerPoints g r => q.val) h))
  let := pF (R:=Q)
  let := pF (R:=fun x => ¬Q x)
  let := qF (R:=P)
  let := qF (R:=fun x => ¬P x)
  have hP := Nat.card_congr (exclusive_and_common_equiv P Q)
  have hQ := Nat.card_congr (exclusive_and_common_equiv Q P)
  rw [Nat.card_sum] at hP hQ
  have hC : Nat.card {x // P x ∧ Q x} = Nat.card {x // Q x ∧ P x} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_comm))
  change Nat.card (TrueIntegerPoints g r) = _ at hP
  change Nat.card (BaselineIntegerPoints g r) = _ at hQ
  rw [hC,card_trueIntegerPoints] at hP
  rw [card_baselineIntegerPoints g r hr] at hQ
  rw [hP,hQ]
  push_cast
  change _ = (Nat.card {x // P x ∧ ¬Q x}:ℚ)-(Nat.card {x // Q x ∧ ¬P x}:ℚ)
  ring

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanBaselineSigns.lean =====
section
namespace CyrusianKaplan
open Set

/-- The baseline is a literal union of the same sign fibres;
its inclusive boundaries are retained in the code inequalities. -/
def baselineSignCode {r : ℕ} (s : TupleAffineTest r→Ordering) : Prop :=
  (∀ i j,i<j → s (.highOrder i j)=.lt) ∧
  (∀ i j,i<j → s (.lowOrder i j)=.lt) ∧
  (∀ i,s (.highLower i)=.lt ∧ s (.highUpper i)≠.gt) ∧
  (∀ i,s (.lowLower i)=.lt ∧ s (.lowUpper i)≠.gt) ∧
  (∀ i,s (.sumCut i i)=.gt) ∧ ∀ i j,s (.diffCut i j)≠.gt

theorem baselineTupleRegion_iff_baselineSignCode {r : ℕ} (g : ℝ) (z : TupleSpace r) :
    z∈baselineTupleRegion r g ↔ baselineSignCode (affineSignCode (tupleAffineForm g) z) := by
  unfold baselineSignCode baselineTupleRegion
  simp only [Set.mem_ofPred_eq,affineSignCode, affineTestSign_eq_lt, affineTestSign_eq_gt,
    tupleAffineForm,ne_eq,not_lt,sub_neg,sub_pos,neg_lt_zero,StrictMono]

theorem baselineTupleRegion_sign_invariant {r : ℕ} (g : ℝ) {x y : TupleSpace r}
    (h : affineSignCode (tupleAffineForm g) x = affineSignCode (tupleAffineForm g) y) :
    x∈baselineTupleRegion r g ↔ y∈baselineTupleRegion r g := by
  rw [baselineTupleRegion_iff_baselineSignCode,baselineTupleRegion_iff_baselineSignCode,h]

theorem baselineTupleRegion_scale_iff {r : ℕ} {c : ℝ} (hc : 0<c) (g : ℝ) (z : TupleSpace r) :
    c • z∈baselineTupleRegion r (c*g) ↔ z∈baselineTupleRegion r g := by
  rw [baselineTupleRegion_iff_baselineSignCode,baselineTupleRegion_iff_baselineSignCode,
    tuple_sign_code_scale g hc]

theorem isCompact_baselineWeakSignRegion {r : ℕ} (g : ℝ)
    (s : TupleAffineTest r → Ordering)
    (x : TupleSpace r) (hx : x∈baselineTupleRegion r g)
    (hs : affineSignCode (tupleAffineForm g) x=s) :
    IsCompact (weakTupleSignPolyhedron g s) := by
  let A : Set (Fin r → ℝ) := Set.univ.pi (fun _ => Icc g (2*g))
  let B : Set (Fin r → ℝ) := Set.univ.pi (fun _ => Icc 0 g)
  have hA : IsCompact A := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hBox : IsCompact (A ×ˢ B) := hA.prod hB
  have hSub : affineSignFibre (tupleAffineForm g) s ⊆ A ×ˢ B := by
    intro y (hy : affineSignCode (tupleAffineForm g) y=s)
    obtain ⟨_,_,hHigh,hLow,_,_⟩ := (baselineTupleRegion_sign_invariant g (hs.trans hy.symm)).mp hx
    exact ⟨fun i _ => ⟨(hHigh i).1.le,(hHigh i).2⟩,fun i _ => ⟨(hLow i).1.le,(hLow i).2⟩⟩
  rw [← closure_tupleSignFibre_eq g s ⟨x,hs⟩]
  exact hBox.of_isClosed_subset isClosed_closure (closure_minimal hSub hBox.isClosed)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanHyperplaneSimplex.lean =====
section
namespace CyrusianKaplan

/-- The simplex in a proper hyperplane has at most as many
vertices as the ambient dimension. At equality it spans the
full hyperplane. This also gives the exact affine weights of
an integer origin supplied by a primitive lattice row. -/
theorem affineIndependent_hyperplane_size_and_weights {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {v : Fin n→E}
    (hv : AffineIndependent ℝ v) (f : E →ᵃ[ℝ] ℝ) (c : ℝ) {x : E}
    (hx : f x≠c) (hV : ∀ i,f (v i)=c) :
    n ≤ Module.finrank ℝ E ∧ (n = Module.finrank ℝ E →
      ∀ z : E,f z=c → ∃ w : Fin n→ℝ,(∑ i,w i)=1 ∧ z=∑ i,w i • v i) := by
  let q : Fin (n+1)→E := Fin.cons x v
  have hI : AffineIndependent ℝ q := affineIndependent_cons_of_affine_hyperplane hv f c hx hV
  have hh := hI.card_le_finrank_succ
  rw [Fintype.card_fin] at hh
  have hLe := Submodule.finrank_le (vectorSpan ℝ (Set.range q))
  refine ⟨by omega,?_⟩
  intro hn z hz
  have hFull : affineSpan ℝ (Set.range q)=⊤ :=
    (hI.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by rw [Fintype.card_fin,hn])
  have hzS : z∈affineSpan ℝ (Set.range q) := by simp [hFull]
  obtain ⟨s,w,hSum,hzC⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ E).mp hzS
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hSum] at hzC
  classical
  let a (i : Fin (n+1)) := if i∈s then w i else 0
  have ha : (∑ i,a i)=1 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => (if_neg hi : a i=0))]
    exact (Finset.sum_congr rfl (fun i hi => (if_pos hi : a i=w i))).trans hSum
  have hq : (∑ i,a i • q i)=z := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => show a i • q i=0 by simp [a,hi])]
    exact (Finset.sum_congr rfl (fun i hi => by simp [a,hi])).trans hzC.symm
  have hApply : ∑ i,a i*f (q i)=c := by
    have he (u : E) : f u=f.linear u+f 0 := congrFun f.decomp u
    calc
      _ = f.linear (∑ i,a i • q i)+(∑ i,a i)*f 0 := by
        rw [map_sum,Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [he (q i),mul_add,map_smul]
      _ = c := by rw [hq,ha,one_mul,← he z,hz]
  rw [Fin.sum_univ_succ] at ha hq hApply
  simp only [q,Fin.cons_zero,Fin.cons_succ,hV,← Finset.sum_mul] at hApply
  have hZero : a 0=0 := by
    have hEq : a 0*(f x-c)=0 := by
      calc
        _ = (a 0*f x+(∑ i : Fin n,a i.succ)*c)-(a 0+(∑ i : Fin n,a i.succ))*c := by ring
        _ = 0 := by rw [hApply,ha,one_mul,sub_self]
    exact (mul_eq_zero.mp hEq).resolve_right (sub_ne_zero.mpr hx)
  refine ⟨fun i => a i.succ,?_,?_⟩
  · simpa only [hZero,zero_add] using ha
  · simpa only [q,Fin.cons_zero,Fin.cons_succ,hZero,zero_smul,zero_add] using hq.symm

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanIntegralSlice.lean =====
section
namespace CyrusianKaplan

/-- An integral normal is primitive here when its integer values
contain 1. This formulation works uniformly in the actual coordinate
lattice and gives an integral origin for every integral intercept. -/
def PrimitiveIntegralNormal {V : Type*} [AddCommGroup V]
    (f : V →ₗ[ℤ] ℤ) : Prop := ∃ v, f v = 1

theorem integral_intercept_has_lattice_origin {V : Type*} [AddCommGroup V]
    (f : V →ₗ[ℤ] ℤ) (h : PrimitiveIntegralNormal f) (c : ℤ) :
    ∃ v, f v = c := by
  obtain ⟨u,hu⟩ := h
  refine ⟨c • u,?_⟩
  rw [map_zsmul,hu]
  simp

/-- The degree-dependent hyperplane has exactly the fixed kernel
lattice after translation by g times an integral origin. This is
the lattice identification used for codimension-one corrections. -/
def integral_hyperplane_translate {V : Type*} [AddCommGroup V]
    (f : V →ₗ[ℤ] ℤ) (c g : ℤ) (v : V) (hv : f v = c) :
    {x : V // f x = g*c} ≃ ↥(LinearMap.ker f) where
  toFun x := ⟨x.val - g • v,by
    rw [LinearMap.mem_ker,map_sub,map_zsmul,hv,x.property]
    simp⟩
  invFun x := ⟨x.val + g • v,by
    rw [map_add,map_zsmul,hv,LinearMap.mem_ker.mp x.property]
    simp⟩
  left_inv x := Subtype.ext (by change x.val - g • v + g • v = x.val; abel)
  right_inv x := Subtype.ext (by change x.val + g • v - g • v = x.val; abel)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanPrimitiveNormals.lean =====
section
namespace CyrusianKaplan

abbrev IntegerTupleSpace (r : ℕ) := (Fin r → ℤ) × (Fin r → ℤ)

def intHighCoord {r : ℕ} (i : Fin r) : IntegerTupleSpace r →ₗ[ℤ] ℤ :=
  (LinearMap.proj i).comp (LinearMap.fst ℤ _ _)

def intLowCoord {r : ℕ} (i : Fin r) : IntegerTupleSpace r →ₗ[ℤ] ℤ :=
  (LinearMap.proj i).comp (LinearMap.snd ℤ _ _)

/-- Integral normal of the written hyperplane. Negating one row
does not affect its equation or its lattice primitivity. -/
def tupleIntegralNormal {r : ℕ} (i : TupleAffineTest r) :
    IntegerTupleSpace r →ₗ[ℤ] ℤ :=
  match i with
  | .highLower i => intHighCoord i
  | .highUpper i => intHighCoord i
  | .lowLower i => intLowCoord i
  | .lowUpper i => intLowCoord i
  | .highOrder i j => intHighCoord i - intHighCoord j
  | .lowOrder i j => intLowCoord i - intLowCoord j
  | .sumCut i j => intLowCoord i + intLowCoord j
  | .sumLow i j k => intLowCoord i + intLowCoord j - intLowCoord k
  | .sumHigh i j k => intLowCoord i + intLowCoord j - intHighCoord k
  | .diffCut i j => intHighCoord i - intLowCoord j
  | .diffLow i j k => intHighCoord i - intLowCoord j - intLowCoord k
  | .diffHigh i j k => intHighCoord i - intLowCoord j - intHighCoord k

private def highSpike {r : ℕ} (i : Fin r) : IntegerTupleSpace r :=
  (fun j => if j=i then 1 else 0,0)

private def lowSpike {r : ℕ} (i : Fin r) : IntegerTupleSpace r :=
  (0,fun j => if j=i then 1 else 0)

@[simp] theorem intHighCoord_apply {r : ℕ} (i : Fin r) (z : IntegerTupleSpace r) :
    intHighCoord i z=z.1 i := rfl

@[simp] theorem intLowCoord_apply {r : ℕ} (i : Fin r) (z : IntegerTupleSpace r) :
    intLowCoord i z=z.2 i := rfl

/-- Identity comparison rows may be zero, and doubling rows are
the sole nonzero exception to primitive coefficients. -/
def standardPrimitiveRow {r : ℕ} (test : TupleAffineTest r) : Prop :=
  match test with
  | .highOrder i j | .lowOrder i j | .sumCut i j => i≠j
  | _ => True

theorem tupleIntegralNormal_primitive {r : ℕ} (test : TupleAffineTest r)
    (h : standardPrimitiveRow test) :
    PrimitiveIntegralNormal (tupleIntegralNormal test) := by
  cases test with
  | highLower i => exact ⟨highSpike i,by simp [tupleIntegralNormal,highSpike]⟩
  | highUpper i => exact ⟨highSpike i,by simp [tupleIntegralNormal,highSpike]⟩
  | lowLower i => exact ⟨lowSpike i,by simp [tupleIntegralNormal,lowSpike]⟩
  | lowUpper i => exact ⟨lowSpike i,by simp [tupleIntegralNormal,lowSpike]⟩
  | highOrder i j => exact ⟨highSpike i,by simp [tupleIntegralNormal,highSpike,Ne.symm h]⟩
  | lowOrder i j => exact ⟨lowSpike i,by simp [tupleIntegralNormal,lowSpike,Ne.symm h]⟩
  | sumCut i j => exact ⟨lowSpike i,by simp [tupleIntegralNormal,lowSpike,Ne.symm h]⟩
  | sumLow i j k =>
    by_cases hki : k=i
    · subst k
      exact ⟨lowSpike j,by simp [tupleIntegralNormal,lowSpike]⟩
    · by_cases hkj : k=j
      · subst k
        exact ⟨lowSpike i,by simp [tupleIntegralNormal,lowSpike]⟩
      · refine ⟨-lowSpike k,?_⟩
        rw [map_neg]
        simp [tupleIntegralNormal,lowSpike,Ne.symm hki,Ne.symm hkj]
  | sumHigh i j k =>
    refine ⟨-highSpike k,?_⟩
    rw [map_neg]
    simp [tupleIntegralNormal,highSpike]
  | diffCut i j => exact ⟨highSpike i,by simp [tupleIntegralNormal,highSpike]⟩
  | diffLow i j k => exact ⟨highSpike i,by simp [tupleIntegralNormal,highSpike]⟩
  | diffHigh i j k =>
    refine ⟨-lowSpike j,?_⟩
    rw [map_neg]
    simp [tupleIntegralNormal,lowSpike]

theorem tupleIntegralNormal_doubling_even {r : ℕ} (i : Fin r)
    (z : IntegerTupleSpace r) :
    Even (tupleIntegralNormal (.sumCut i i) z) :=
  ⟨z.2 i, by simp [tupleIntegralNormal]⟩

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanHyperplaneLattice.lean =====
section
namespace CyrusianKaplan

/-- Genus-one intercept of the normalized integral affine equation. -/
def tupleIntegralIntercept {r : ℕ} : TupleAffineTest r → ℤ
  | .highLower _ | .lowUpper _ | .sumCut _ _ | .diffCut _ _ => 1
  | .highUpper _ => 2
  | _ => 0

/-- Identify the zero of the actual real arrangement row with
the exact lattice equation at every integral dilation. -/
theorem exact_tuple_hyperplane_equation {r : ℕ} (test : TupleAffineTest r)
    (g : ℤ) (z : IntegerTupleSpace r) :
    tupleAffineForm (g:ℝ) test (integerTupleCast r z) = 0 ↔
      tupleIntegralNormal test z = g*tupleIntegralIntercept test := by
  cases test
  all_goals
    simp only [tupleAffineForm,tupleIntegralNormal,tupleIntegralIntercept,
      integerTupleCast,LinearMap.add_apply,LinearMap.sub_apply,intHighCoord_apply,
      intLowCoord_apply,mul_one,mul_zero,neg_eq_zero,sub_eq_zero]
    try rw [mul_comm g 2]
    try norm_cast
    try exact eq_comm

/-- Every nondegenerate primitive arrangement row has exactly the
lattice of its normal's kernel after translation by an integral
origin times the genus. This statement concerns the literal
arrangement, not an unrelated abstract slice. -/
noncomputable def exact_tuple_hyperplane_translate {r : ℕ} (test : TupleAffineTest r)
    (ht : standardPrimitiveRow test) (g : ℤ) :
    {z : IntegerTupleSpace r // tupleAffineForm (g:ℝ) test (integerTupleCast r z)=0} ≃
      ↥(LinearMap.ker (tupleIntegralNormal test)) := by
  let c := tupleIntegralIntercept test
  let f := tupleIntegralNormal test
  have h := integral_intercept_has_lattice_origin f (tupleIntegralNormal_primitive test ht) c
  exact (Equiv.subtypeEquivRight (fun z => exact_tuple_hyperplane_equation test g z)).trans
    (integral_hyperplane_translate f c g h.choose h.choose_spec)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanPrimitiveCorrection.lean =====
section
namespace CyrusianKaplan
open Set

/-- Any active signed correction point lies on a primitive row.
If the first exceptional row is a doubling row, baseline points
cannot be on it, and admissible points lie on a primitive low-upper
row as well. This yields a primitive containing plane directly. -/
theorem primitive_row_of_correctionPoint {r : ℕ} {g : ℝ} (hg : 0<g)
    {z : TupleSpace r}
    (hz : (z∈admissibleTupleRegion r g ∧ z∉baselineTupleRegion r g) ∨
      (z∈baselineTupleRegion r g ∧ z∉admissibleTupleRegion r g)) :
    ∃ t : TupleAffineTest r, standardPrimitiveRow t ∧ tupleAffineForm g t z=0 := by
  have hn : ¬regularCorrectionPoint g z :=
    both_corrections_supported_on_exceptional_rows r g (show z∈_ from hz)
  by_contra! hNo
  apply hn
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    rcases hz with ⟨ha,_⟩|⟨hb,_⟩
    · obtain ⟨k,_,hk⟩ := admissible_doubling_forces_distinct_boundary_row g hg z ha i hi
      exact hNo (.lowUpper k) trivial (sub_eq_zero.mpr hk)
    · exact (ne_of_gt (hb.2.2.2.2.1 i)) hi
  · exact fun i j k he => hNo (.sumLow i j k) trivial (sub_eq_zero.mpr he)
  · exact fun i j k he => hNo (.sumHigh i j k) trivial (sub_eq_zero.mpr he)
  · exact fun i j he => hNo (.diffCut i j) trivial (sub_eq_zero.mpr he)
  · exact fun i j k he => hNo (.diffHigh i j k) trivial (sub_eq_zero.mpr he)
  · exact fun i hi => hNo (.highUpper i) trivial (sub_eq_zero.mpr hi)

theorem primitive_row_integral_genus_one_point {r : ℕ} (t : TupleAffineTest r)
    (ht : standardPrimitiveRow t) :
    ∃ z : IntegerTupleSpace r,tupleAffineForm 1 t (integerTupleCast r z)=0 := by
  obtain ⟨v,hv⟩ := tupleIntegralNormal_primitive t ht
  let z := tupleIntegralIntercept t • v
  refine ⟨z,?_⟩
  have he := (exact_tuple_hyperplane_equation t 1 z).mpr (by
    change tupleIntegralNormal t (tupleIntegralIntercept t • v) = _
    rw [map_smul,hv]
    simp)
  norm_num at he
  exact he

theorem primitive_row_genus_one_nonzero_somewhere {r : ℕ} (t : TupleAffineTest r)
    (ht : standardPrimitiveRow t) : ∃ x : TupleSpace r, tupleAffineMap 1 t x≠0 := by
  obtain ⟨v,hv⟩ := tupleIntegralNormal_primitive t ht
  let z := (tupleIntegralIntercept t+1) • v
  refine ⟨integerTupleCast r z,?_⟩
  rw [tupleAffineMap_apply]
  intro h
  have h' : tupleAffineForm ((1:ℤ):ℝ) t (integerTupleCast r z)=0 := by norm_num; exact h
  have he := (exact_tuple_hyperplane_equation t 1 z).mp h'
  change tupleIntegralNormal t ((tupleIntegralIntercept t+1) • v) = _ at he
  rw [map_smul,hv] at he
  simp at he

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanQuasiUniformSum.lean =====
section
namespace CyrusianKaplan
open Polynomial

/-- Exact all-positive-genus quasi-polynomial with the same top
coefficient on every residue class (possibly zero). -/
def HasUniformTopGenusQuasipolynomial (f : ℕ→ℚ) (D : ℕ) : Prop :=
  ∃ p : ℕ, ∃ hp : 0<p, ∃ C : ℚ, ∃ P : Fin p → ℚ[X],
    (∀ s,(P s).natDegree≤D) ∧ (∀ s,(P s).coeff D=C) ∧
    ∀ g : ℕ, 0<g → f g=(P ⟨g%p,Nat.mod_lt _ hp⟩).eval (g:ℚ)

theorem uniform_top_of_lower_degree {f : ℕ→ℚ} {d D : ℕ}
    (h : HasPositiveGenusQuasipolynomial f d) (hlt : d<D) :
    HasUniformTopGenusQuasipolynomial f D := by
  obtain ⟨p,hp,P,hP,hEval⟩ := h
  refine ⟨p,hp,0,P,fun s => (hP s).trans hlt.le,fun s => ?_,hEval⟩
  exact coeff_eq_zero_of_natDegree_lt ((hP s).trans_lt hlt)

theorem uniform_top_positive_genus_signed_sum {ι : Type*} [Fintype ι]
    (w : ι→ℚ) (f : ι→ℕ→ℚ) (D : ℕ)
    (hf : ∀ i,HasUniformTopGenusQuasipolynomial (f i) D) :
    HasUniformTopGenusQuasipolynomial (fun g => ∑ i,w i*f i g) D := by
  classical
  choose p hp C P hDegree hCoeff hEval using hf
  let M := ∏ i,p i
  have hM : 0<M := by
    unfold M
    exact Finset.prod_pos (fun i _ => hp i)
  have hDiv (i : ι) : p i∣M := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  let Q (s : Fin M) : ℚ[X] :=
    ∑ i,w i • P i ⟨s.val % p i,Nat.mod_lt _ (hp i)⟩
  refine ⟨M,hM,∑ i,w i*C i,Q,?_,?_,?_⟩
  · intro s
    apply Polynomial.natDegree_sum_le_of_forall_le _ _
    intro i _
    exact (Polynomial.natDegree_smul_le _ _).trans (hDegree i _)
  · intro s
    change (∑ i,w i • P i ⟨s.val % p i,Nat.mod_lt _ (hp i)⟩).coeff D=_
    simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_smul,smul_eq_mul,hCoeff]
  · intro g hg
    change (∑ i,w i*f i g)=((∑ i,w i • P i ⟨(g%M)%p i,Nat.mod_lt _ (hp i)⟩).eval (g:ℚ))
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    have hs : (⟨(g%M)%p i,Nat.mod_lt _ (hp i)⟩ : Fin (p i)) =
        ⟨g%p i,Nat.mod_lt _ (hp i)⟩ := Fin.ext (Nat.mod_mod_of_dvd g (hDiv i))
    rw [hs,Polynomial.smul_eq_C_mul,Polynomial.eval_mul,Polynomial.eval_C,hEval i g hg]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanIntegralRayHeightHom.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

theorem integer_ray_coefficients_in_lattice {m d : ℕ} (A : Fin m → Fin d → ℤ)
    (z : Fin d → ℤ) :
    integerCoordinatesHom d z∈rayCoordinateLattice m d (fun j i => (A j i:ℝ)) := by
  change coneRayCoordinateHom m d (fun j i => (A j i:ℝ)) (integerCoordinatesHom d z) ∈
    (integerCoordinatesHom m).range
  refine ⟨fun j => ∑ i,A j i*z i,?_⟩
  funext j
  change ((∑ i,A j i*z i:ℤ):ℝ) = ∑ i,(A j i:ℝ)*(z i:ℝ)
  simp only [Int.cast_sum,Int.cast_mul]

noncomputable def actualRayHeightOfPoint {m d : ℕ} (A : Fin m → Fin d → ℤ) (ell : Fin m)
    (x : rayCoordinateLattice m d (fun j i => (A j i:ℝ))) : ℤ :=
  x.property.choose ell

theorem actualRayHeightOfPoint_cast {m d : ℕ} (A : Fin m → Fin d → ℤ) (ell : Fin m)
    (x : rayCoordinateLattice m d (fun j i => (A j i:ℝ))) :
    (actualRayHeightOfPoint A ell x:ℝ)=
      coneRayCoordinateHom m d (fun j i => (A j i:ℝ)) x.val ell :=
  congrFun x.property.choose_spec ell

/-- The selected ambient coordinate restricts to an integer
additive map on the literal ray lattice. It is not a separate
weight function imposed from outside the proof. -/
noncomputable def actualRayHeightHom {m d : ℕ} (A : Fin m → Fin d → ℤ) (ell : Fin m) :
    rayCoordinateLattice m d (fun j i => (A j i:ℝ)) →+ ℤ where
  toFun := actualRayHeightOfPoint A ell
  map_zero' := by
    have h := actualRayHeightOfPoint_cast A ell (0:rayCoordinateLattice m d (fun j i => (A j i:ℝ)))
    change (actualRayHeightOfPoint A ell 0:ℝ)=
      coneRayCoordinateHom m d (fun j i => (A j i:ℝ)) 0 ell at h
    rw [map_zero,Pi.zero_apply] at h
    exact_mod_cast h
  map_add' x y := by
    have h := actualRayHeightOfPoint_cast A ell (x+y)
    change (actualRayHeightOfPoint A ell (x+y):ℝ)=
      coneRayCoordinateHom m d (fun j i => (A j i:ℝ)) (x.val+y.val) ell at h
    rw [map_add,Pi.add_apply,← actualRayHeightOfPoint_cast A ell x,
      ← actualRayHeightOfPoint_cast A ell y] at h
    exact_mod_cast h

theorem actualRayHeightHom_eq_weighted_sum {m d : ℕ} (A : Fin m → Fin d → ℤ)
    (ell : Fin m) (h : ∀ i,0<A ell i)
    (x : rayCoordinateLattice m d (fun j i => (A j i:ℝ))) :
    (actualRayHeightHom A ell x:ℝ)=∑ i,(integralRayWeights A ell i:ℝ)*x.val i :=
  (actualRayHeightOfPoint_cast A ell x).trans (weighted_real_eq_integral_ray_height A ell h x.val).symm

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanPeriodReduction.lean =====
section
namespace CyrusianKaplan

noncomputable def openPeriodOffset (m x : ℝ) : ℤ := ⌈x/m⌉ - 1

noncomputable def reduceOpenPeriod (m x : ℝ) : ℝ :=
  x-m*(openPeriodOffset m x:ℝ)

/-- The representative of an arbitrary real coordinate lies in
(0,m]. The upper endpoint, not zero, represents integral multiples. -/
theorem reduceOpenPeriod_bounds {m : ℝ} (hm : 0< m) (x : ℝ) :
    0<reduceOpenPeriod m x ∧ reduceOpenPeriod m x≤ m := by
  have h := (Int.ceil_eq_iff (a:=x/m) (z:=⌈x/m⌉)).mp rfl
  have hLower := (lt_div_iff₀ hm).mp h.1
  have hUpper := (div_le_iff₀ hm).mp h.2
  unfold reduceOpenPeriod openPeriodOffset
  rw [Int.cast_sub,Int.cast_one]
  constructor <;> nlinarith

theorem reduceOpenPeriod_eq_self {m x : ℝ} (hm : 0< m) (hx : 0<x ∧ x≤ m) :
    reduceOpenPeriod m x=x := by
  have h : ⌈x/m⌉ = (1:ℤ) := by
    apply Int.ceil_eq_iff.mpr
    constructor
    · simpa only [Int.cast_one,sub_self] using div_pos hx.1 hm
    · rw [Int.cast_one,div_le_iff₀ hm,one_mul]
      exact hx.2
  unfold reduceOpenPeriod openPeriodOffset
  rw [h,sub_self,Int.cast_zero,mul_zero,sub_zero]

/-- Adding any period multiple leaves the representative unchanged,
including negative multiples and translates across zero. -/
theorem reduceOpenPeriod_add_int_period {m : ℝ} (hm : 0< m) (x : ℝ) (z : ℤ) :
    reduceOpenPeriod m (x+m*(z:ℝ))=reduceOpenPeriod m x := by
  have he : (x+m*(z:ℝ))/m=x/m+(z:ℝ) := by
    rw [add_div,mul_comm m (z:ℝ),mul_div_cancel_right₀ (z:ℝ) hm.ne']
  unfold reduceOpenPeriod openPeriodOffset
  rw [he,Int.ceil_add_intCast]
  push_cast
  ring

/-- Reduction commutes with any subsequent translate followed by
reduction. This allows a height-one translate to be inverted by
a height-minus-one translate on the finite numerator box. -/
theorem reduceOpenPeriod_translate_restore {m : ℝ} (hm : 0< m) (x y : ℝ) :
    reduceOpenPeriod m (reduceOpenPeriod m x+y)=reduceOpenPeriod m (x+y) := by
  let z := openPeriodOffset m x
  have he : reduceOpenPeriod m x+y=(x+y)+m*((-z:ℤ):ℝ) := by
    change x-m*(z:ℝ)+y=(x+y)+m*((-z:ℤ):ℝ)
    rw [Int.cast_neg]
    ring
  rw [he,reduceOpenPeriod_add_int_period hm]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanPeriodBox.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

def PeriodBoxPoints {d : ℕ} (P : AddSubgroup (CoefficientSpace d)) (m : Fin d → ℕ) :=
  {x : CoefficientSpace d // x∈P ∧ ∀ i,0<x i ∧ x i≤(m i:ℝ)}

noncomputable def reduceOpenPeriodTuple {d : ℕ} (m : Fin d → ℕ) (x : CoefficientSpace d) :
    CoefficientSpace d :=
  fun i => reduceOpenPeriod (m i:ℝ) (x i)

theorem reduceOpenPeriodTuple_mem {d : ℕ} (P : AddSubgroup (CoefficientSpace d))
    (hInt : ∀ n : Fin d → ℤ,integerCoordinatesHom d n∈P)
    (m : Fin d → ℕ) (x : CoefficientSpace d) (hx : x∈P) :
    reduceOpenPeriodTuple m x∈P := by
  let k (i : Fin d) : ℤ := (m i:ℤ)*openPeriodOffset (m i:ℝ) (x i)
  have hk := P.sub_mem hx (hInt k)
  have hEq : reduceOpenPeriodTuple m x=x-integerCoordinatesHom d k := by
    funext i
    change x i-(m i:ℝ)*(openPeriodOffset (m i:ℝ) (x i):ℝ)=
      x i-(((m i:ℤ)*openPeriodOffset (m i:ℝ) (x i):ℤ):ℝ)
    rw [Int.cast_mul,Int.cast_natCast]
  rwa [hEq]

noncomputable def reduceOpenPeriodToBox {d : ℕ} (P : AddSubgroup (CoefficientSpace d))
    (hInt : ∀ n : Fin d → ℤ,integerCoordinatesHom d n∈P)
    (m : Fin d → ℕ) (hm : ∀ i,0< m i) (x : P) : PeriodBoxPoints P m :=
  ⟨reduceOpenPeriodTuple m x.val,reduceOpenPeriodTuple_mem P hInt m x.val x.property,
    fun i => reduceOpenPeriod_bounds (by exact_mod_cast hm i) (x.val i)⟩

/-- Arbitrary lattice translation is a bijection of half-open
period-box representatives, including translations from height zero
to one. The inverse uses the negated lattice vector. -/
noncomputable def periodBoxTranslation {d : ℕ} (P : AddSubgroup (CoefficientSpace d))
    (hInt : ∀ n : Fin d → ℤ,integerCoordinatesHom d n∈P)
    (m : Fin d → ℕ) (hm : ∀ i,0< m i) (v : P) :
    PeriodBoxPoints P m ≃ PeriodBoxPoints P m where
  toFun x := reduceOpenPeriodToBox P hInt m hm
    ⟨x.val+v.val,P.add_mem x.property.1 v.property⟩
  invFun x := reduceOpenPeriodToBox P hInt m hm
    ⟨x.val-v.val,P.sub_mem x.property.1 v.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    let p := (m i:ℝ)
    have hp : 0<p := by change (0:ℝ)<(m i:ℝ); exact_mod_cast hm i
    change reduceOpenPeriod p (reduceOpenPeriod p (x.val i+v.val i)-v.val i)=x.val i
    calc
      _ = reduceOpenPeriod p ((x.val i+v.val i)+(-v.val i)) := by
        rw [sub_eq_add_neg,reduceOpenPeriod_translate_restore hp]
      _ = x.val i := by
        rw [add_assoc,add_neg_cancel,add_zero,reduceOpenPeriod_eq_self hp (x.property.2 i)]
  right_inv x := by
    apply Subtype.ext
    funext i
    let p := (m i:ℝ)
    have hp : 0<p := by change (0:ℝ)<(m i:ℝ); exact_mod_cast hm i
    change reduceOpenPeriod p (reduceOpenPeriod p (x.val i-v.val i)+v.val i)=x.val i
    rw [reduceOpenPeriod_translate_restore hp,sub_add_cancel,
      reduceOpenPeriod_eq_self hp (x.property.2 i)]

/-- When each coordinate period contributes the same integer p
to the height, reducing a tuple changes its height by a multiple
of p. This is the exact algebra behind uniform residue fibres. -/
theorem reduceOpenPeriodTuple_weighted_height {d : ℕ} (w m : Fin d → ℕ) (p : ℕ)
    (h : ∀ i,w i*m i=p) (x : CoefficientSpace d) :
    (∑ i,(w i:ℝ)*reduceOpenPeriodTuple m x i) =
      (∑ i,(w i:ℝ)*x i)-(p:ℝ)*
        ((∑ i,openPeriodOffset (m i:ℝ) (x i):ℤ):ℝ) := by
  rw [Int.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h' : (w i:ℝ)*(m i:ℝ)=(p:ℝ) := by exact_mod_cast h i
  change (w i:ℝ)*(x i-(m i:ℝ)*(openPeriodOffset (m i:ℝ) (x i):ℝ)) = _
  rw [mul_sub,← mul_assoc,h']

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanNumeratorPeriodBox.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

/-- The finite numerator data used by the stars-and-bars formula
is exactly the half-open period box, not just a surjective encoding
of it. Its box point and all bounded ray residues are unique. -/
noncomputable def periodBoxNumeratorEquiv {d : ℕ}
    (P : AddSubgroup (CoefficientSpace d))
    (hP : ∀ q : Fin d → ℕ,naturalCoordinates q∈P) (m : Fin d → ℕ) :
    PeriodBoxPoints P m ≃ openFundamentalBoxPoints P × (∀ i,Fin (m i)) := by
  let first : PeriodBoxPoints P m ≃
      {x : openConeLatticePoints P // ∀ i,x.val i≤(m i:ℝ)} :=
    { toFun := fun x => ⟨⟨x.val,x.property.1,fun i => (x.property.2 i).1⟩,fun i => (x.property.2 i).2⟩
      invFun := fun x => ⟨x.val.val,x.val.property.1,fun i => ⟨x.val.property.2 i,x.property i⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := openConeLatticeDecomposition P hP
  let second : {x : openConeLatticePoints P // ∀ i,x.val i≤(m i:ℝ)} ≃
      {v : (Fin d → ℕ) × openFundamentalBoxPoints P // ∀ i,v.1 i< m i} :=
    E.subtypeEquiv (fun x => by
      constructor
      · intro h i
        have h1 := (openCoefficientIntegerPart_bounds (x.property.2 i)).1
        have hlt : ((E x).1 i:ℝ)<(m i:ℝ) := h1.trans_le (h i)
        exact_mod_cast hlt
      · intro h i
        let v := E x
        have hBounds : ((v.1 i:ℝ)+1)≤(m i:ℝ) := by
          have hh : v.1 i+1≤ m i := Nat.succ_le_of_lt (h i)
          exact_mod_cast hh
        have hy := congrArg (fun z : openConeLatticePoints P => z.val i) (E.symm_apply_apply x)
        change v.2.val i+(v.1 i:ℝ)=x.val i at hy
        linarith [(v.2.property.2 i).2])
  let third : {v : (Fin d → ℕ) × openFundamentalBoxPoints P // ∀ i,v.1 i< m i} ≃
      openFundamentalBoxPoints P × (∀ i,Fin (m i)) :=
    { toFun := fun x => (x.val.2,fun i => ⟨x.val.1 i,x.property i⟩)
      invFun := fun x => ⟨(fun i => (x.2 i).val,x.1),fun i => (x.2 i).isLt⟩
      left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
      right_inv := by rintro ⟨_,_⟩; rfl }
  exact first.trans (second.trans third)

theorem periodBoxNumeratorEquiv_coordinate {d : ℕ}
    (P : AddSubgroup (CoefficientSpace d))
    (hP : ∀ q : Fin d → ℕ,naturalCoordinates q∈P) (m : Fin d → ℕ)
    (x : PeriodBoxPoints P m) (i : Fin d) :
    x.val i = (periodBoxNumeratorEquiv P hP m x).1.val i +
      (((periodBoxNumeratorEquiv P hP m x).2 i).val:ℝ) := by
  let q : openConeLatticePoints P := ⟨x.val,x.property.1,fun i => (x.property.2 i).1⟩
  let E := openConeLatticeDecomposition P hP
  have h := congrArg (fun z : openConeLatticePoints P => z.val i) (E.symm_apply_apply q)
  change (E q).2.val i+((E q).1 i:ℝ)=x.val i at h
  exact h.symm

/-- Period-box weighted height is the exact numerator shift. -/
theorem periodBoxNumeratorEquiv_weighted_height {d : ℕ}
    (P : AddSubgroup (CoefficientSpace d))
    (hP : ∀ q : Fin d → ℕ,naturalCoordinates q∈P) (m w : Fin d → ℕ)
    (x : PeriodBoxPoints P m) :
    (∑ i,(w i:ℝ)*x.val i)=
      (∑ i,(w i:ℝ)*(periodBoxNumeratorEquiv P hP m x).1.val i) +
        ∑ i,(w i:ℝ)*(((periodBoxNumeratorEquiv P hP m x).2 i).val:ℝ) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [periodBoxNumeratorEquiv_coordinate P hP m x i,mul_add]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanUniformNumerator.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

def asPeriodLatticePoint {d : ℕ} {P : AddSubgroup (CoefficientSpace d)}
    {m : Fin d → ℕ} (x : PeriodBoxPoints P m) : P :=
  ⟨x.val,x.property.1⟩

theorem periodBoxTranslation_height_modEq {d : ℕ} (P : AddSubgroup (CoefficientSpace d))
    (hInt : ∀ n : Fin d → ℤ, integerCoordinatesHom d n∈P)
    (w m : Fin d → ℕ) (hm : ∀ i,0< m i) (p : ℕ)
    (hp : ∀ i,w i*m i=p)
    (H : P →+ ℤ) (hH : ∀ x : P,(H x:ℝ)=∑ i,(w i:ℝ)*x.val i)
    (v : P) (x : PeriodBoxPoints P m) :
    H (asPeriodLatticePoint (periodBoxTranslation P hInt m hm v x))
      ≡ H (asPeriodLatticePoint x)+H v [ZMOD (p:ℤ)] := by
  let X := asPeriodLatticePoint x+v
  let Y := asPeriodLatticePoint (periodBoxTranslation P hInt m hm v x)
  let a := ∑ i,openPeriodOffset (m i:ℝ) (X.val i)
  have hReal : (H Y:ℝ)=(H X:ℝ)-(p:ℝ)*(a:ℝ) := by
    rw [hH Y,hH X]
    change (∑ i,(w i:ℝ)*reduceOpenPeriodTuple m X.val i) =
      (∑ i,(w i:ℝ)*X.val i)-(p:ℝ)*(a:ℝ)
    exact reduceOpenPeriodTuple_weighted_height w m p hp X.val
  have hI : H Y=H X-(p:ℤ)*a := by exact_mod_cast hReal
  show H Y ≡ H (asPeriodLatticePoint x)+H v [ZMOD (p:ℤ)]
  rw [← map_add]
  change H Y ≡ H X [ZMOD (p:ℤ)]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨a,?_⟩
  rw [hI]
  abel

/-- A unit integral height in the coefficient lattice gives
equal cardinalities in all modular height fibres of the literal
half-open period box, via invertible translated representatives. -/
theorem periodBox_residue_card_eq {d : ℕ} (P : AddSubgroup (CoefficientSpace d))
    (hInt : ∀ n : Fin d → ℤ,integerCoordinatesHom d n∈P)
    (w m : Fin d → ℕ) (hm : ∀ i,0< m i) (p : ℕ)
    (hp : ∀ i,w i*m i=p)
    (H : P →+ ℤ) (hH : ∀ x : P,(H x:ℝ)=∑ i,(w i:ℝ)*x.val i)
    (v₀ : P) (hv₀ : H v₀=1) (a b : ℤ) :
    Nat.card {x : PeriodBoxPoints P m // H (asPeriodLatticePoint x)≡a [ZMOD (p:ℤ)]} =
      Nat.card {x : PeriodBoxPoints P m // H (asPeriodLatticePoint x)≡b [ZMOD (p:ℤ)]} := by
  let v := (b-a) • v₀
  have hv : H v=b-a := by
    unfold v
    rw [map_zsmul,hv₀]
    simp
  let E := periodBoxTranslation P hInt m hm v
  apply Nat.card_congr
  apply E.subtypeEquiv
  intro x
  have hM := periodBoxTranslation_height_modEq P hInt w m hm p hp H hH v x
  change
    H (asPeriodLatticePoint x) ≡ a [ZMOD (p:ℤ)] ↔
      H (asPeriodLatticePoint (E x)) ≡ b [ZMOD (p:ℤ)]
  change H (asPeriodLatticePoint (E x)) ≡ H (asPeriodLatticePoint x)+H v [ZMOD (p:ℤ)] at hM
  have hB : a+H v=b := by rw [hv]; abel
  constructor
  · intro h
    exact hM.trans (hB ▸ h.add_right (H v))
  · intro h
    have hh : H (asPeriodLatticePoint x)+H v ≡ a+H v [ZMOD (p:ℤ)] := by
      rw [hB]
      exact hM.symm.trans h
    exact Int.ModEq.add_right_cancel' (H v) hh

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanResidueLeading.lean =====
section
namespace CyrusianKaplan

open Polynomial
open scoped BigOperators

theorem shiftedRayPolynomial_top_coeff (k p h : ℕ) (hp : 0<p) :
    (shiftedRayPolynomial k p h).coeff k =
      (k.factorial:ℚ)⁻¹*((p:ℚ)⁻¹)^k := by
  have hF : (k.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hP : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  let Q := rayBinomialPolynomial k
  let S : ℚ[X] := C ((p:ℚ)⁻¹)*(X-C (h:ℚ))
  have hQdeg : Q.natDegree=k := by
    unfold Q rayBinomialPolynomial
    rw [natDegree_comp,natDegree_C_mul (inv_ne_zero hF),descPochhammer_natDegree,
      natDegree_X_add_C,mul_one]
  have hQL : Q.leadingCoeff=(k.factorial:ℚ)⁻¹ := by
    unfold Q rayBinomialPolynomial
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
      leadingCoeff_mul,leadingCoeff_C,(monic_descPochhammer ℚ k).leadingCoeff,
      leadingCoeff_X_add_C,one_pow,mul_one,mul_one]
  have hSdeg : S.natDegree=1 := by
    unfold S
    rw [natDegree_C_mul (inv_ne_zero hP),natDegree_X_sub_C]
  have hSL : S.leadingCoeff=(p:ℚ)⁻¹ := by
    unfold S
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_sub_C,mul_one]
  have hDeg : (Q.comp S).natDegree=k := by rw [natDegree_comp,hQdeg,hSdeg,mul_one]
  change (Q.comp S).coeff k=_
  rw [← hDeg,coeff_natDegree,leadingCoeff_comp (by rw [hSdeg]; exact one_ne_zero),hQL,hSL,hQdeg,hDeg]

/-- Translation by any lift of b-a gives a bijection of additive
height fibres. The quotient version of the numerator correction
uses this, with surjectivity provided by a lattice point at height one. -/
noncomputable def additive_fibres_equiv_of_surjective {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) (a b : H) :
    {x : G // f x=a} ≃ {x : G // f x=b} := by
  let u := (hf (b-a)).choose
  have hu : f u=b-a := (hf (b-a)).choose_spec
  exact
    { toFun := fun x => ⟨x.val+u,by rw [map_add,x.property,hu]; abel⟩
      invFun := fun x => ⟨x.val-u,by rw [map_sub,x.property,hu]; abel⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun x => Subtype.ext (sub_add_cancel _ _) }

theorem additive_fibres_equal_cardinality {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) (a b : H) :
    Nat.card {x : G // f x=a}=Nat.card {x : G // f x=b} :=
  Nat.card_congr (additive_fibres_equiv_of_surjective f hf a b)

/-- A numerator period polynomial's top coefficient depends only
on the number of numerator terms of that residue, not their shifts. -/
theorem finite_ray_residue_top_coeff {B : Type*} [Fintype B] (h : B → ℕ)
    (k p : ℕ) (hp : 0<p) (r : ℕ) :
    (∑ b, if r=(h b)%p then shiftedRayPolynomial k p (h b) else 0 : ℚ[X]).coeff k =
      ((Finset.univ.filter fun b => r=(h b)%p).card:ℚ)*
        ((k.factorial:ℚ)⁻¹*((p:ℚ)⁻¹)^k) := by
  rw [finsetSum_coeff]
  simp_rw [apply_ite (fun f : ℚ[X] => f.coeff k),shiftedRayPolynomial_top_coeff k p _ hp,
    coeff_zero]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanUniformLeadingBridge.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

/-- The numerator's finite index set carries the very same modular
height as the half-open period box, so integral unit height gives
equally many numerator terms of each residue. -/
theorem numerator_shift_residue_card_eq {k : ℕ}
    (P : AddSubgroup (CoefficientSpace (k+1)))
    (hInt : ∀ n : Fin (k+1) → ℤ,integerCoordinatesHom (k+1) n∈P)
    (hNat : ∀ n : Fin (k+1) → ℕ,naturalCoordinates n∈P)
    (w : Fin (k+1) → ℕ) (p : ℕ) (hp : 0<p)
    (hw : ∀ i,0<w i) (hdvd : ∀ i,w i∣p)
    (H : P →+ ℤ) (hH : ∀ x : P,(H x:ℝ)=∑ i,(w i:ℝ)*x.val i)
    (H₀ : openFundamentalBoxPoints P → ℕ)
    (hH₀ : ∀ x,(∑ i,(w i:ℝ)*x.val i)=(H₀ x:ℝ))
    (v₀ : P) (hv₀ : H v₀=1) (r s : Fin p) :
    Nat.card {b : OpenConeNumerator k P w p // r.val=(openConeNumeratorShift H₀ b)%p} =
      Nat.card {b : OpenConeNumerator k P w p // s.val=(openConeNumeratorShift H₀ b)%p} := by
  let m (i : Fin (k+1)) := p/w i
  have hm (i : Fin (k+1)) : 0< m i := Nat.div_pos (Nat.le_of_dvd hp (hdvd i)) (hw i)
  have hMul (i : Fin (k+1)) : w i*m i=p := by
    unfold m
    rw [mul_comm,Nat.div_mul_cancel (hdvd i)]
  let E : PeriodBoxPoints P m ≃ OpenConeNumerator k P w p :=
    periodBoxNumeratorEquiv P hNat m
  have hExact (x : PeriodBoxPoints P m) :
      H (asPeriodLatticePoint x)=
        (openConeNumeratorShift H₀ (E x):ℤ) := by
    have hr : (H (asPeriodLatticePoint x):ℝ) =
        (openConeNumeratorShift H₀ (E x):ℝ) := by
      rw [hH]
      change (∑ i,(w i:ℝ)*x.val i)=(openConeNumeratorShift H₀ (E x):ℝ)
      rw [periodBoxNumeratorEquiv_weighted_height P hNat m w x]
      change (∑ i,(w i:ℝ)*(E x).1.val i) +
        ∑ i,(w i:ℝ)*(((E x).2 i).val:ℝ) =
          (openConeNumeratorShift H₀ (E x):ℝ)
      rw [hH₀,openConeNumeratorShift,Nat.cast_add,Nat.cast_sum]
      simp only [Nat.cast_mul]
    exact_mod_cast hr
  let fibre (t : Fin p) :
      {x : PeriodBoxPoints P m // H (asPeriodLatticePoint x)≡(t.val:ℤ) [ZMOD (p:ℤ)]} ≃
      {b : OpenConeNumerator k P w p // t.val=(openConeNumeratorShift H₀ b)%p} :=
    E.subtypeEquiv (fun x => by
      rw [hExact,Int.natCast_modEq_iff]
      change ((openConeNumeratorShift H₀ (E x))%p)=t.val%p ↔ _
      rw [Nat.mod_eq_of_lt t.isLt]
      exact eq_comm)
  rw [← Nat.card_congr (fibre r),← Nat.card_congr (fibre s)]
  exact periodBox_residue_card_eq P hInt w m hm p hMul H hH v₀ hv₀ r.val s.val

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanUniformRayTop.lean =====
section
namespace CyrusianKaplan

open Polynomial
open scoped BigOperators

private theorem natCard_residue_fibre_eq_filter {B : Type*} [Fintype B]
    (h : B → ℕ) (p r : ℕ) :
    Nat.card {b : B // r=(h b)%p}=(Finset.univ.filter (fun b=>r=(h b)%p)).card := by
  let E : {b : B // r=(h b)%p} ≃ ↥(Finset.univ.filter (fun b=>r=(h b)%p)) :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- A genuine unit-height lattice point forces the top coefficient
to be independent of residue in an actual integral open ray chart.
This is the algebraic counterpart of a fixed affine-lattice leading
coefficient in codimension one. -/
theorem integerRayHeightSlice_has_uniform_top_quasipolynomial {m k : ℕ}
    (A : Fin m → Fin (k+1) → ℤ) (ell : Fin m)
    (h : ∀ i,0<A ell i)
    (hA : Function.Injective (coneRayCoordinateHom m (k+1) (fun j i => (A j i:ℝ))))
    (v₀ : rayCoordinateLattice m (k+1) (fun j i => (A j i:ℝ)))
    (hv₀ : actualRayHeightHom A ell v₀=1) :
    ∃ p : ℕ, ∃ hp : 0<p, ∃ C : ℚ, ∃ Q : Fin p→ℚ[X],
      (∀ s,(Q s).natDegree≤k) ∧ (∀ s,(Q s).coeff k=C) ∧
      ∀ g : ℕ,0<g →
        (Nat.card (integerRayHeightSlice A ell g):ℚ)=(Q ⟨g%p,Nat.mod_lt _ hp⟩).eval (g:ℚ) := by
  classical
  let P := rayCoordinateLattice m (k+1) (fun j i => (A j i:ℝ))
  let w := integralRayWeights A ell
  let p := ∏ i,w i
  have hw (i : Fin (k+1)) : 0<w i := by
    change 0<(A ell i).toNat
    have hi := h i
    omega
  have hp : 0<p := Finset.prod_pos (fun i _ => hw i)
  have hdvd (i : Fin (k+1)) : w i∣p := Finset.dvd_prod_of_mem w (Finset.mem_univ i)
  have : Finite (openFundamentalBoxPoints P) :=
    finite_openFundamentalBoxPoints_of_injective _ _ _ hA
  let : Fintype (openFundamentalBoxPoints P) := Fintype.ofFinite _
  let H := actualRayHeightHom A ell
  have hH (x : P) : (H x:ℝ)=∑ i,(w i:ℝ)*x.val i := actualRayHeightHom_eq_weighted_sum A ell h x
  let H₀ (z : openFundamentalBoxPoints P) : ℕ := (integer_box_height_exists A ell h z).choose
  have hH₀ (b : openFundamentalBoxPoints P) :
      (∑ i,(w i:ℝ)*b.val i)=(H₀ b:ℝ) := (integer_box_height_exists A ell h b).choose_spec
  have hB (b : openFundamentalBoxPoints P) : H₀ b≤∑ i,w i := by
    have hRe : (H₀ b:ℝ)≤(∑ i,(w i:ℝ)) := by
      rw [← hH₀]
      exact Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (b.property.2 i).2)
    exact_mod_cast hRe
  let B := OpenConeNumerator k P w p
  let n (b : B) := openConeNumeratorShift H₀ b
  let Q (s : Fin p) : ℚ[X] :=
    ∑ b : B, if s.val=(n b)%p then shiftedRayPolynomial k p (n b) else 0
  let s₀ : Fin p := ⟨0,hp⟩
  refine ⟨p,hp,(Q s₀).coeff k,Q,?_,?_,?_⟩
  · intro s
    unfold Q
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro b _
    split_ifs
    · exact shiftedRayPolynomial_natDegree_le _ _ _
    · simp
  · intro s
    unfold Q
    rw [finite_ray_residue_top_coeff n k p hp s.val,
      finite_ray_residue_top_coeff n k p hp s₀.val,
      ← natCard_residue_fibre_eq_filter,← natCard_residue_fibre_eq_filter]
    have hCard := numerator_shift_residue_card_eq P
      (integer_ray_coefficients_in_lattice A) (natural_ray_coefficients_in_lattice _ _ A)
      w p hp hw hdvd H hH H₀ hH₀ v₀ hv₀ s s₀
    change Nat.card {b : B // s.val=(n b)%p} =
      Nat.card {b : B // s₀.val=(n b)%p} at hCard
    rw [hCard]
  · intro g hg
    have he : Nat.card (integerRayHeightSlice A ell g) = Nat.card (openConeHeightSlice w P g) := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro x
      change (coneRayCoordinateHom m (k+1) (fun j i => (A j i:ℝ)) x.val ell=(g:ℝ)) ↔
        (∑ i,(w i:ℝ)*x.val i)=(g:ℝ)
      rw [weighted_real_eq_integral_ray_height A ell h]
    rw [he,openConeHeightSlice_card P (natural_ray_coefficients_in_lattice _ _ A)
      w p hp hw hdvd H₀ hH₀ g,Nat.cast_sum]
    change (∑ b : B,(rayShiftCount k p (n b) g:ℚ)) =
      ((∑ b : B,if g%p=(n b)%p then shiftedRayPolynomial k p (n b) else 0)).eval (g:ℚ)
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with hmod
    · have hn : n b≤(k+1)*p :=
        open_cone_shift_le_period_times_dimension w p (H₀ b.1) hdvd (hB b.1) b.2
      rw [rayShiftCount_of_congruent _ _ _ _ hp hmod,
        shiftedRayPolynomial_eval _ _ _ _ hp hg hn hmod]
      split_ifs <;> simp
    · rw [rayShiftCount_of_not_congruent _ _ _ _ hmod,Nat.cast_zero,Polynomial.eval_zero]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanAffineLatticeUnit.lean =====
section
namespace CyrusianKaplan

open scoped BigOperators

/-- An integer point of the normalized affine span supplies a
unit-height lattice vector. Its affine coefficients need not be
nonnegative, so it need not lie inside the open simplex. -/
theorem unit_height_from_integral_affine_point {m d : ℕ}
    (A : Fin m → Fin d → ℤ) (ell : Fin m) (h : ∀ i,0<A ell i)
    (z : Fin m → ℤ) (u : Fin d → ℝ)
    (hu : (∑ i,u i)=1)
    (hz : ∀ j,(z j:ℝ)=∑ i,((A j i:ℝ)/(A ell i:ℝ))*u i) :
    ∃ v : rayCoordinateLattice m d (fun j i => (A j i:ℝ)),
      actualRayHeightHom A ell v=1 := by
  let q (i : Fin d) : ℝ := u i/(A ell i:ℝ)
  have hq : integerCoordinatesHom m z=coneRayCoordinateHom m d (fun j i => (A j i:ℝ)) q := by
    funext j
    change (z j:ℝ)=∑ i,(A j i:ℝ)*q i
    rw [hz]
    apply Finset.sum_congr rfl
    intro i _
    unfold q
    simp only [div_eq_mul_inv]
    ring
  have hz₁ : z ell=1 := by
    have hzR := hz ell
    have hNZ (i : Fin d) : (A ell i:ℝ)≠0 := by exact_mod_cast (h i).ne'
    simp_rw [div_self (hNZ _),one_mul,hu] at hzR
    exact_mod_cast hzR
  let v : rayCoordinateLattice m d (fun j i => (A j i:ℝ)) := ⟨q,⟨z,hq⟩⟩
  refine ⟨v,?_⟩
  have hV := actualRayHeightOfPoint_cast A ell v
  change (actualRayHeightHom A ell v:ℝ)=
    coneRayCoordinateHom m d (fun j i => (A j i:ℝ)) q ell at hV
  rw [← hq] at hV
  change (actualRayHeightHom A ell v:ℝ)=(z ell:ℝ) at hV
  exact (by exact_mod_cast hV : actualRayHeightHom A ell v=z ell).trans hz₁

/-- Exact open-simplex quasipolynomial with uniform top coefficient
when the actual affine span has an integer point. This is the
local count used for top-dimensional primitive correction cells. -/
theorem openRationalSimplex_lattice_quasipolynomial_uniform_top {m k : ℕ}
    (A : Fin m → Fin (k+1) → ℤ) (ell : Fin m) (h : ∀ i,0<A ell i)
    (hA : Function.Injective (coneRayCoordinateHom m (k+1) (fun j i => (A j i:ℝ))))
    (z : Fin m → ℤ) (u : Fin (k+1) → ℝ)
    (hu : (∑ i,u i)=1)
    (hz : ∀ j,(z j:ℝ)=∑ i,((A j i:ℝ)/(A ell i:ℝ))*u i) :
    ∃ p : ℕ, ∃ hp : 0<p, ∃ C : ℚ, ∃ Q : Fin p→Polynomial ℚ,
      (∀ s,(Q s).natDegree≤k) ∧ (∀ s,(Q s).coeff k=C) ∧
      ∀ g : ℕ,0<g →
        (Nat.card (openRationalSimplexLatticePoints A ell g):ℚ)=
          (Q ⟨g%p,Nat.mod_lt _ hp⟩).eval (g:ℚ) := by
  obtain ⟨v,hv⟩ := unit_height_from_integral_affine_point A ell h z u hu hz
  obtain ⟨p,hp,C,Q,hD,hC,hEval⟩ := integerRayHeightSlice_has_uniform_top_quasipolynomial A ell h hA v hv
  refine ⟨p,hp,C,Q,hD,hC,fun g hg => ?_⟩
  rw [← Nat.card_congr (openRationalSimplexLatticeEquiv A ell g h hg hA)]
  exact hEval g hg

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanTileUniformTop.lean =====
section
namespace CyrusianKaplan
open Polynomial

/-- The primitive-containing-plane case yields a fixed common top
coefficient for the actual integer lattice count of the tile. -/
theorem RationalSimplexTile.lattice_uniform_top_of_primitive_row {r : ℕ}
    (v : RationalSimplexTile r) (t : TupleAffineTest r) (ht : standardPrimitiveRow t)
    (hv : ∀ i,tupleAffineMap 1 t (v.vertices i)=0) :
    HasUniformTopGenusQuasipolynomial (fun g => (Nat.card (v.lattice g):ℚ)) (r+r-1) := by
  obtain ⟨x,hx⟩ := primitive_row_genus_one_nonzero_somewhere t ht
  obtain ⟨z,hz⟩ := primitive_row_integral_genus_one_point t ht
  have hD : Module.finrank ℝ (TupleSpace r)=r+r := by
    rw [(tupleFlattenLinear r).finrank_eq,Module.finrank_pi_fintype]
    simp
  obtain ⟨hSize,hAffine⟩ :=
    affineIndependent_hyperplane_size_and_weights v.independent (tupleAffineMap 1 t) 0 hx hv
  rw [hD] at hSize hAffine
  by_cases h : v.size=r+r
  · obtain ⟨w,hw,he⟩ := hAffine h (integerTupleCast r z) (by rwa [tupleAffineMap_apply])
    obtain ⟨κ,q,hq,e⟩ := v.lattice_coordinates
    have hInd : AffineIndependent ℝ (fun i j => (q i j:ℝ)) := by
      simp_rw [hq]
      exact (tupleFlattenLinear r).toAffineEquiv.affineIndependent_iff.mpr
        (v.independent.comp_embedding κ.toEmbedding)
    let w' (i : Fin (v.size-1+1)) := w (κ i)
    have hw' : (∑ i,w' i)=1 := (Equiv.sum_comp κ w).trans hw
    let z' : Fin (r+r+1)→ℤ := Fin.cases (1:ℤ) (tupleFlatten r ℤ z)
    let A := rationalVertexRayMatrix q
    have hA := rationalVertexRayMatrix_height_positive q
    have hX (j : Fin (r+r+1)) :
        (z' j:ℝ)=∑ i,((A j i:ℝ)/(A 0 i:ℝ))*w' i := by
      refine Fin.cases ?_ (fun j => ?_) j
      · have hNZ (i : Fin (v.size-1+1)) : (A 0 i:ℝ)≠0 := by
          exact_mod_cast (hA i).ne'
        change ((1:ℤ):ℝ) = ∑ i,((A 0 i:ℝ)/(A 0 i:ℝ))*w' i
        simp_rw [Int.cast_one,div_self (hNZ _),one_mul,hw']
      · change ((tupleFlatten r ℤ z j:ℤ):ℝ) = ∑ i,((A j.succ i:ℝ)/(A 0 i:ℝ))*w' i
        simp only [A,rationalVertexRayMatrix_ratio,hq]
        rw [← tupleFlatten_cast_int,he,← Equiv.sum_comp κ (fun i => w i • v.vertices i),
          map_sum,Finset.sum_apply]
        simp only [map_smul,Pi.smul_apply,smul_eq_mul,w',mul_comm]
    obtain ⟨p,hp,C,P,hP,hC,hEq⟩ :=
      openRationalSimplex_lattice_quasipolynomial_uniform_top A 0 hA
        (rationalVertexRayMatrix_injective q hInd) z' w' hw' hX
    refine ⟨p,hp,C,P,fun j => (hP j).trans_eq (congrArg (fun k : ℕ => k-1) h),?_,?_⟩
    · intro j
      simpa only [h] using hC j
    · intro g hg
      obtain ⟨eg⟩ := e g
      change (Nat.card (v.lattice g):ℚ) = _
      rw [Nat.card_congr (eg.trans (rationalBarycentricLatticeEquiv q g))]
      exact hEq g hg
  · have hp := v.positive
    exact uniform_top_of_lower_degree v.lattice_quasipolynomial_dimension (by omega)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanCorrectionFibres.lean =====
section
namespace CyrusianKaplan
open Set

def realCorrectionRegion (r : ℕ) (g : ℝ) (positive : Bool) : Set (TupleSpace r) :=
  if positive then admissibleTupleRegion r g \ baselineTupleRegion r g
  else baselineTupleRegion r g \ admissibleTupleRegion r g

theorem mem_integerCorrectionRegion_iff {g r : ℕ} {positive : Bool}
    (z : IntegerTupleSpace r) :
    z∈integerCorrectionRegion g r positive ↔
      integerTupleCast r z∈realCorrectionRegion r (g:ℝ) positive := by
  cases positive <;> rfl

theorem realCorrectionRegion_sign_invariant {r : ℕ} (g : ℝ) (positive : Bool)
    {x y : TupleSpace r}
    (h : affineSignCode (tupleAffineForm g) x = affineSignCode (tupleAffineForm g) y) :
    x∈realCorrectionRegion r g positive ↔ y∈realCorrectionRegion r g positive := by
  cases positive <;> simp [realCorrectionRegion,admissibleTupleRegion_sign_invariant g h,
    baselineTupleRegion_sign_invariant g h]

theorem realCorrectionRegion_scale_iff {r : ℕ} {c : ℝ} (hc : 0<c)
    (g : ℝ) (x : TupleSpace r) (positive : Bool) :
    c • x∈realCorrectionRegion r (c*g) positive ↔ x∈realCorrectionRegion r g positive := by
  cases positive <;> simp [realCorrectionRegion,admissibleTupleRegion_scale_iff hc,
    baselineTupleRegion_scale_iff hc]

abbrev NormalizedCorrectionSigns (r : ℕ) (positive : Bool) :=
  {s : TupleAffineTest r→Ordering // ∃ x∈realCorrectionRegion r 1 positive,
    affineSignCode (tupleAffineForm 1) x=s}

noncomputable instance normalizedCorrectionSigns_fintype (r : ℕ) (positive : Bool) :
    Fintype (NormalizedCorrectionSigns r positive) := Fintype.ofFinite _

abbrev IntegerSignLattice (g r : ℕ) (s : TupleAffineTest r→Ordering) :=
  {z : IntegerTupleSpace r // affineSignCode (tupleAffineForm (g:ℝ)) (integerTupleCast r z)=s}

private theorem integer_sign_lattice_mem_correction {r g : ℕ} {positive : Bool}
    (hg : 0<g) (s : NormalizedCorrectionSigns r positive) (z : IntegerSignLattice g r s.val) :
    z.val∈integerCorrectionRegion g r positive := by
  apply (mem_integerCorrectionRegion_iff _).mpr
  obtain ⟨x,hx,hs⟩ := s.property
  have hp : (0:ℝ)<(g:ℝ) := by exact_mod_cast hg
  have hc : affineSignCode (tupleAffineForm (g:ℝ)) ((g:ℝ) • x) = s.val := by
    have he := tuple_sign_code_scale (1:ℝ) hp x
    rwa [mul_one,hs] at he
  apply (realCorrectionRegion_sign_invariant (g:ℝ) positive (hc.trans z.property.symm)).mp
  have he := (realCorrectionRegion_scale_iff hp (1:ℝ) x positive).mpr hx
  rwa [mul_one] at he

private theorem integer_correction_to_normalized_sign {r g : ℕ} {positive : Bool}
    (hg : 0<g) (z : IntegerCorrectionPoints g r positive) :
    ∃ x∈realCorrectionRegion r 1 positive,
      affineSignCode (tupleAffineForm 1) x =
        affineSignCode (tupleAffineForm (g:ℝ)) (integerTupleCast r z.val) := by
  have hp : (0:ℝ)<(g:ℝ) := by exact_mod_cast hg
  let x := (g:ℝ)⁻¹ • integerTupleCast r z.val
  have hx : (g:ℝ) • x=integerTupleCast r z.val := by
    simp [x,smul_smul,mul_inv_cancel₀ hp.ne']
  refine ⟨x,?_,?_⟩
  · apply (realCorrectionRegion_scale_iff hp (1:ℝ) x positive).mp
    rw [mul_one,hx]
    exact (mem_integerCorrectionRegion_iff _).mp z.property
  · have h := tuple_sign_code_scale (1:ℝ) hp x
    rw [mul_one,hx] at h
    exact h.symm

private noncomputable def correctionSignEquiv (r g : ℕ) (positive : Bool) (hg : 0<g) :
    IntegerCorrectionPoints g r positive ≃
      Σ s : NormalizedCorrectionSigns r positive,IntegerSignLattice g r s.val where
  toFun z := ⟨⟨_,integer_correction_to_normalized_sign hg z⟩,z.val,rfl⟩
  invFun z := ⟨z.2.val,integer_sign_lattice_mem_correction hg z.1 z.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨s,hs⟩,z,hz⟩
    change affineSignCode (tupleAffineForm (g:ℝ)) (integerTupleCast r z)=s at hz
    subst s
    rfl

theorem integerCorrectionPoints_finite (g r : ℕ) (positive : Bool) (hr : 1≤r) :
    Finite (IntegerCorrectionPoints g r positive) := by
  cases positive
  · let f : IntegerCorrectionPoints g r false → BaselineIntegerPoints g r :=
      fun z => ⟨z.val,z.property.1⟩
    exact @Finite.of_injective _ _ (Finite.of_equiv _ (baselineIntegerPairsEquiv g r hr).symm) f
      (fun _ _ e => Subtype.ext (congrArg (fun q : BaselineIntegerPoints g r => q.val) e))
  · let f : IntegerCorrectionPoints g r true → TrueIntegerPoints g r :=
      fun z => ⟨z.val,z.property.1⟩
    exact Finite.of_injective f
      (fun _ _ e => Subtype.ext (congrArg (fun q : TrueIntegerPoints g r => q.val) e))

theorem integerSignLattice_finite {g r : ℕ} {positive : Bool}
    (hg : 0<g) (hr : 1≤r) (s : NormalizedCorrectionSigns r positive) :
    Finite (IntegerSignLattice g r s.val) := by
  let f : IntegerSignLattice g r s.val → IntegerCorrectionPoints g r positive :=
    fun z => ⟨z.val,integer_sign_lattice_mem_correction hg s z⟩
  exact @Finite.of_injective _ _ (integerCorrectionPoints_finite g r positive hr) f
    (fun _ _ e => Subtype.ext (congrArg (fun q : IntegerCorrectionPoints g r positive => q.val) e))

theorem card_integerCorrection_sum_sign_lattices (g r : ℕ) (positive : Bool)
    (hg : 0<g) (hr : 1≤r) :
    Nat.card (IntegerCorrectionPoints g r positive) =
      ∑ s : NormalizedCorrectionSigns r positive,Nat.card (IntegerSignLattice g r s.val) := by
  classical
  let := integerCorrectionPoints_finite g r positive hr
  let (s : NormalizedCorrectionSigns r positive) : Fintype (IntegerSignLattice g r s.val) :=
    @Fintype.ofFinite _ (integerSignLattice_finite hg hr s)
  rw [Nat.card_congr (correctionSignEquiv r g positive hg)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

/-- Each active one-sided correction fibre at genus one is
compact in closure and lies in one primitive arrangement plane. -/
theorem correction_signFibre_compact_primitive {r : ℕ} {positive : Bool}
    (s : NormalizedCorrectionSigns r positive) :
    IsCompact (weakTupleSignPolyhedron 1 s.val) ∧
    (affineSignFibre (tupleAffineForm 1) s.val).Nonempty ∧
    ∃ t : TupleAffineTest r, standardPrimitiveRow t ∧ s.val t=.eq := by
  obtain ⟨x,hx,hs⟩ := s.property
  have hp : x∈admissibleTupleRegion r 1 ∧ x∉baselineTupleRegion r 1 ∨
      x∈baselineTupleRegion r 1 ∧ x∉admissibleTupleRegion r 1 := by
    cases positive
    · exact Or.inr hx
    · exact Or.inl hx
  obtain ⟨t,ht,hRow⟩ := primitive_row_of_correctionPoint zero_lt_one hp
  refine ⟨?_,⟨x,hs⟩,t,ht,?_⟩
  · rcases hp with h|h
    · exact isCompact_admissibleWeakSignRegion 1 s.val x h.1 hs
    · exact isCompact_baselineWeakSignRegion 1 s.val x h.1 hs
  · exact (congrFun hs t).symm.trans ((affineTestSign_eq_eq _).mpr hRow)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanBaselineGrowth.lean =====
section
namespace CyrusianKaplan

open Finset
open scoped BigOperators

private theorem power_le_factorial_mul_choose {q k n : ℕ} (h : q+k≤n+1) :
    q^k≤k.factorial*n.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left (by omega : q≤n+1-k) k).trans
    (n.pow_sub_le_descFactorial k)

/-- A uniform lower bound of the full baseline degree, proved
from an explicit central window rather than from sample genera. -/
theorem baseline_power_lower (g r : ℕ) (hr : 1≤r) (hg : 16*r≤g) :
    (g/8)^(2*r)≤((r-1).factorial*r.factorial)*(baselinePairs g r).card := by
  let q := g/8
  let C := Finset.Icc (g/2+1) (3*g/4)
  let R := Finset.Ioc (g/2) g
  let F (t : ℕ) := (g-t).choose (r-1)*t.choose r
  let K := (r-1).factorial*r.factorial
  have hCR : C⊆R := by
    intro t ht
    have h := Finset.mem_Icc.mp ht
    exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
  have hC : q≤C.card := by
    unfold q C
    rw [Nat.card_Icc]
    omega
  have hTerm (t : ℕ) (ht : t∈C) : q^(2*r-1)≤K*F t := by
    have hh := Finset.mem_Icc.mp ht
    have hL : q^(r-1)≤(r-1).factorial*(g-t).choose (r-1) :=
      power_le_factorial_mul_choose (by unfold q; omega)
    have hR : q^r≤r.factorial*t.choose r :=
      power_le_factorial_mul_choose (by unfold q; omega)
    calc
      _ = q^(r-1)*q^r := by rw [← pow_add,show r-1+r=2*r-1 by omega]
      _ ≤ ((r-1).factorial*(g-t).choose (r-1))*(r.factorial*t.choose r) :=
        Nat.mul_le_mul hL hR
      _ = _ := by unfold K F; ring
  rw [card_baselinePairs]
  change q^(2*r)≤K*∑ t∈R,F t
  rw [Finset.mul_sum]
  calc
    q^(2*r) = q*q^(2*r-1) := by rw [← pow_succ',show 2*r-1+1=2*r by omega]
    _ ≤ C.card*q^(2*r-1) := Nat.mul_le_mul_right _ hC
    _ = ∑ _t∈C,q^(2*r-1) := (Finset.sum_const_nat (fun _ _=>rfl)).symm
    _ ≤ ∑ t∈C,K*F t := Finset.sum_le_sum hTerm
    _ ≤ ∑ t∈R,K*F t := Finset.sum_le_sum_of_subset_of_nonneg hCR (fun _ _ _=>Nat.zero_le _)

/-- An integer denominator version of the constant-times g^(2r)
lower bound in the written proof. -/
theorem baseline_scaled_power_lower (g r : ℕ) (hr : 1≤r) (hg : 16*r≤g) :
    g^(2*r)≤(16^(2*r)*((r-1).factorial*r.factorial))*(baselinePairs g r).card := by
  have hg8 : g≤16*(g/8) := by omega
  calc
    _ ≤ (16*(g/8))^(2*r) := Nat.pow_le_pow_left hg8 _
    _ = 16^(2*r)*(g/8)^(2*r) := mul_pow _ _ _
    _ ≤ 16^(2*r)*(((r-1).factorial*r.factorial)*(baselinePairs g r).card) :=
      Nat.mul_le_mul_left _ (baseline_power_lower g r hr hg)
    _ = _ := by simp only [mul_assoc]

/-- Uniform lower bound for each of the two Pascal increment sums
(and for the baseline itself), with explicit factorial denominator. -/
theorem choose_product_sum_scaled_power_lower (g r k l : ℕ)
    (hr : 1 ≤ r) (hg : 16*r ≤ g) (hk : k ≤ r) (hl : l ≤ r) :
    g^(k+l+1) ≤ (16^(k+l+1)*(k.factorial*l.factorial)) *
      (∑ t ∈ Finset.Ioc (g/2) g,(g-t).choose k*t.choose l) := by
  let q := g/8
  let C := Finset.Icc (g/2+1) (3*g/4)
  let R := Finset.Ioc (g/2) g
  let F (t : ℕ) := (g-t).choose k*t.choose l
  let K := k.factorial*l.factorial
  have hCR : C ⊆ R := by
    intro t ht
    have hh := Finset.mem_Icc.mp ht
    exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
  have hC : q ≤ C.card := by
    unfold q C
    rw [Nat.card_Icc]
    omega
  have hTerm (t : ℕ) (ht : t ∈ C) : q^(k+l) ≤ K*F t := by
    have hh := Finset.mem_Icc.mp ht
    have hL : q^k ≤ k.factorial*(g-t).choose k :=
      power_le_factorial_mul_choose (by unfold q; omega)
    have hR : q^l ≤ l.factorial*t.choose l :=
      power_le_factorial_mul_choose (by unfold q; omega)
    calc
      _ = q^k*q^l := pow_add _ _ _
      _ ≤ (k.factorial*(g-t).choose k)*(l.factorial*t.choose l) := Nat.mul_le_mul hL hR
      _ = _ := by unfold K F; ring
  have hInner : q^(k+l+1) ≤ K * ∑ t∈R,F t := by
    rw [Finset.mul_sum]
    calc
      _ = q*q^(k+l) := pow_succ' _ _
      _ ≤ C.card*q^(k+l) := Nat.mul_le_mul_right _ hC
      _ = ∑ _t∈C,q^(k+l) := (Finset.sum_const_nat (fun _ _=>rfl)).symm
      _ ≤ ∑ t∈C,K*F t := Finset.sum_le_sum hTerm
      _ ≤ ∑ t∈R,K*F t :=
        Finset.sum_le_sum_of_subset_of_nonneg hCR (fun _ _ _=>Nat.zero_le _)
  have hgq : g ≤ 16*q := by unfold q; omega
  change g^(k+l+1) ≤ (16^(k+l+1)*K)*(∑ t∈R,F t)
  rw [mul_assoc]
  calc
    _ ≤ (16*q)^(k+l+1) := Nat.pow_le_pow_left hgq _
    _ = 16^(k+l+1)*q^(k+l+1) := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hInner

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanBaselineIncrements.lean =====
section
namespace CyrusianKaplan

open Finset
open scoped BigOperators

/-- At even genus, Pascal's rule gives the displayed positive
increment from the old summation range when r≥2. -/
theorem even_baseline_increment (g r : ℕ) (he : Even g) (hr : 2≤r) :
    (baselinePairs g r).card+
      (∑ t ∈ Finset.Ioc (g/2) g,(g-t).choose (r-2)*t.choose r)
      ≤(baselinePairs (g+1) r).card := by
  have hFloor : (g+1)/2=g/2 := by obtain ⟨x,hx⟩ := he; omega
  rw [card_baselinePairs,card_baselinePairs,hFloor,← Finset.sum_add_distrib]
  have hSub : Finset.Ioc (g/2) g⊆Finset.Ioc (g/2) (g+1) := by
    intro t ht
    have hh := Finset.mem_Ioc.mp ht
    exact Finset.mem_Ioc.mpr ⟨hh.1,by omega⟩
  refine (Finset.sum_le_sum (fun t ht=>?_ )).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>Nat.zero_le _))
  have htG := (Finset.mem_Ioc.mp ht).2
  have hv : g+1-t=(g-t)+1 := by omega
  have hP : ((g-t)+1).choose (r-1)=(g-t).choose (r-2)+(g-t).choose (r-1) := by
    simpa only [show r-2+1=r-1 by omega] using Nat.choose_succ_succ' (g-t) (r-2)
  rw [hv,hP]
  apply le_of_eq
  ring

/-- The r=1 even-genus gain is exactly the newly available term. -/
theorem even_baseline_increment_one (g : ℕ) (he : Even g) :
    (baselinePairs (g+1) 1).card=(baselinePairs g 1).card+(g+1) := by
  have hFloor : (g+1)/2=g/2 := by obtain ⟨x,hx⟩ := he; omega
  have hInsert : Finset.Ioc (g/2) (g+1)=insert (g+1) (Finset.Ioc (g/2) g) := by
    ext t
    simp only [Finset.mem_Ioc,Finset.mem_insert]
    omega
  rw [card_baselinePairs,card_baselinePairs,hFloor,hInsert,Finset.sum_insert]
  · simp only [Nat.sub_self,Nat.choose_zero_right,one_mul,Nat.choose_one_right]
    omega
  · simp

/-- At odd genus, shift every old minimum up by one. The first
binomial factor is unchanged; the second has the exact Pascal gain. -/
theorem odd_baseline_increment (g r : ℕ) (ho : Odd g) (hr : 1≤r) :
    (baselinePairs (g+1) r).card=(baselinePairs g r).card+
      ∑ t ∈ Finset.Ioc (g/2) g,(g-t).choose (r-1)*t.choose (r-1) := by
  have hFloor : (g+1)/2=g/2+1 := by obtain ⟨x,hx⟩ := ho; omega
  let R := Finset.Ioc (g/2) g
  have hShift : R.image (fun t : ℕ=>t+1)=Finset.Ioc ((g+1)/2) (g+1) := by
    ext t
    constructor
    · intro ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
      have hS := Finset.mem_Ioc.mp hs
      exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro ht
      have hT := Finset.mem_Ioc.mp ht
      exact Finset.mem_image.mpr
        ⟨t-1,Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [card_baselinePairs,card_baselinePairs,← Finset.sum_add_distrib,← hShift]
  rw [Finset.sum_image (by
    intro a _ b _ h
    change a+1=b+1 at h
    omega)]
  apply Finset.sum_congr rfl
  intro t _
  have hv : g+1-(t+1)=g-t := by omega
  have hP : (t+1).choose r=t.choose (r-1)+t.choose r := by
    simpa only [show r-1+1=r by omega] using Nat.choose_succ_succ' t (r-1)
  rw [hv,hP]
  ring

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanIncrementGrowth.lean =====
section
namespace CyrusianKaplan
open scoped BigOperators

/-- A positive constant times g^(2r-1) lower-bounds the baseline
increment. The exact quantified integer estimate includes both
parities and the even r=1 exception in the proof. -/
theorem baseline_increment_scaled_power_lower (r : ℕ) (hr : 1 ≤ r) :
    ∃ K : ℕ, 0 < K ∧ ∀ g : ℕ, 16*r ≤ g →
      g^(2*r-1) ≤ K * ((baselinePairs (g+1) r).card - (baselinePairs g r).card) := by
  let Ke := 16^(2*r-1)*((r-2).factorial*r.factorial)
  let Ko := 16^(2*r-1)*((r-1).factorial*(r-1).factorial)
  refine ⟨1+Ke+Ko,by omega,?_⟩
  intro g hg
  let e := (baselinePairs (g+1) r).card - (baselinePairs g r).card
  change g^(2*r-1) ≤ (1+Ke+Ko)*e
  rcases Nat.even_or_odd g with hE|hO
  · rcases (show r=1 ∨ 2≤r by omega) with h1|h2
    · subst r
      have h := even_baseline_increment_one g hE
      have he : g ≤ e := by unfold e; omega
      simpa only [show 2*1-1=1 by decide,pow_one] using
        he.trans (show e≤(1+Ke+Ko)*e by
          simpa only [one_mul] using Nat.mul_le_mul_right e (show 1≤1+Ke+Ko by omega))
    · have hInc := even_baseline_increment g r hE h2
      have hP := choose_product_sum_scaled_power_lower g r (r-2) r hr hg (by omega) le_rfl
      rw [show r-2+r+1=2*r-1 by omega] at hP
      have hSum : (∑ t ∈ Finset.Ioc (g/2) g,(g-t).choose (r-2)*t.choose r) ≤ e := by
        unfold e
        omega
      exact hP.trans ((Nat.mul_le_mul_left Ke hSum).trans
        (Nat.mul_le_mul_right e (show Ke≤1+Ke+Ko by omega)))
  · have hInc := odd_baseline_increment g r hO hr
    have hP := choose_product_sum_scaled_power_lower g r (r-1) (r-1) hr hg (by omega) (by omega)
    rw [show r-1+(r-1)+1=2*r-1 by omega] at hP
    have hSum : (∑ t ∈ Finset.Ioc (g/2) g,(g-t).choose (r-1)*t.choose (r-1)) ≤ e := by
      unfold e
      omega
    exact hP.trans ((Nat.mul_le_mul_left Ko hSum).trans
      (Nat.mul_le_mul_right e (show Ko≤1+Ke+Ko by omega)))

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanMonotonicityTransfer.lean =====
section
namespace CyrusianKaplan

/-- The binomial/Pascal estimate and the common leading correction
coefficient imply eventual monotonicity. The correction estimate is
explicitly an input: this theorem does not claim Ehrhart asymptotics. -/
theorem eventually_increasing_of_fixed_leading_correction
    (N M : ℕ → ℝ) (d m : ℕ) (hd : 1 ≤ d)
    (K C D : ℝ) (hK : 0 < K) (hD : 0 ≤ D)
    (hΔ : ∀ g : ℕ, m ≤ g → (g:ℝ)^d ≤ K*(M (g+1)-M g))
    (hR : ∀ g : ℕ, m ≤ g → |N g-M g-C*(g:ℝ)^d| ≤ D*(g:ℝ)^(d-1)) :
    ∃ m' : ℕ, ∀ g : ℕ, m' ≤ g → N g < N (g+1) := by
  let L : ℝ := 2^(d-1)
  let B : ℝ := D+D*L+|C| *((d:ℝ)*L)
  obtain ⟨a,ha⟩ := exists_nat_gt (K*B)
  refine ⟨max m (max a 1),?_⟩
  intro g hg
  have hgm : m ≤ g := (le_max_left m _).trans hg
  have hga : a ≤ g := (le_max_left a 1).trans ((le_max_right m _).trans hg)
  have hg1 : 1 ≤ g := (le_max_right a 1).trans ((le_max_right m _).trans hg)
  have hx : (1:ℝ) ≤ (g:ℝ) := by exact_mod_cast hg1
  let x : ℝ := g
  change 1 ≤ x at hx
  have hxP : 0 < x := by linarith
  have hxa : K*B < x := by
    change K*B < (g:ℝ)
    exact ha.trans_le (by exact_mod_cast hga)
  have hPow : (x+1)^(d-1) ≤ L*x^(d-1) := by
    unfold L
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hDiff : |x^d-(x+1)^d| ≤ ((d:ℝ)*L)*x^(d-1) := by
    have h := abs_pow_sub_pow_le (a:=x) (b:=x+1) (n:=d)
    rw [show x-(x+1) = -1 by ring,abs_neg,abs_one,one_mul,
      abs_of_nonneg hxP.le, abs_of_pos (by linarith : 0<x+1),
      max_eq_right (by linarith : x≤x+1)] at h
    exact h.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg _))
  have hC : C*(x^d-(x+1)^d) ≤ (|C| *((d:ℝ)*L))*x^(d-1) := by
    calc
      _ ≤ |C * (x^d-(x+1)^d)| := le_abs_self _
      _ = |C| *|x^d-(x+1)^d| := abs_mul _ _
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hDiff (abs_nonneg _)
  have h0 := (le_abs_self _).trans (hR g hgm)
  have h1 := (neg_le_neg (hR (g+1) (by omega))).trans (neg_abs_le _)
  rw [Nat.cast_add,Nat.cast_one] at h1
  change N g-M g-C*x^d ≤ D*x^(d-1) at h0
  change -(D*(x+1)^(d-1)) ≤ N (g+1)-M (g+1)-C*(x+1)^d at h1
  have h1' : -(D*(L*x^(d-1))) ≤ N (g+1)-M (g+1)-C*(x+1)^d :=
    (neg_le_neg (mul_le_mul_of_nonneg_left hPow hD)).trans h1
  have hL : B*x^(d-1) < M (g+1)-M g := by
    apply (mul_lt_mul_iff_right₀ hK).mp
    have hkx : (K*B)*x^(d-1) < x*x^(d-1) :=
      mul_lt_mul_of_pos_right hxa (pow_pos hxP _)
    have hgd : d-1+1=d := by omega
    rw [← pow_succ', hgd] at hkx
    exact (by simpa only [mul_assoc] using hkx.trans_le (hΔ g hgm))
  unfold B at hL
  nlinarith [hL,h1',h0,hC]

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanExactMonotonicityReduction.lean =====
section
namespace CyrusianKaplan

/-- The sole remaining estimate in the monotonicity argument:
the actual count minus the exact binomial baseline has a common
leading coefficient with a power-saving error. This predicate is
a hypothesis, not an asserted Ehrhart theorem. -/
def HasOrdinarizationCorrectionEstimate (r : ℕ) : Prop :=
  ∃ C D : ℝ, 0≤D ∧ ∃ m : ℕ, ∀ g : ℕ, m≤g →
    |(Nat.card (ExactOrdinarizationClass g r):ℝ)-
      ((baselinePairs g r).card:ℝ)-C*(g:ℝ)^(2*r-1)|≤D*(g:ℝ)^(2*r-2)

theorem eventual_ordinarization_increase_of_correction_estimate (r : ℕ) (hr : 1≤r)
    (hc : HasOrdinarizationCorrectionEstimate r) :
    ∃ m : ℕ, ∀ g : ℕ, m≤g →
      Nat.card (ExactOrdinarizationClass g r)<Nat.card (ExactOrdinarizationClass (g+1) r) := by
  obtain ⟨C,D,hD,m,hCorr⟩ := hc
  obtain ⟨K,hK,hInc⟩ := baseline_increment_scaled_power_lower r hr
  let N (g : ℕ) : ℝ := Nat.card (ExactOrdinarizationClass g r)
  let M (g : ℕ) : ℝ := (baselinePairs g r).card
  have hK' : (0:ℝ)<(K:ℝ) := by exact_mod_cast hK
  let m0 := max m (16*r)
  have hIncReal (g : ℕ) (hg : m0≤g) :
      (g:ℝ)^(2*r-1) ≤ (K:ℝ)*(M (g+1)-M g) := by
    have h16 : 16*r≤g := le_trans (le_max_right _ _) hg
    have h := hInc g h16
    have hPow : 0<g^(2*r-1) := Nat.pow_pos (by omega)
    have hle : (baselinePairs g r).card≤(baselinePairs (g+1) r).card := by
      by_contra! hNot
      rw [Nat.sub_eq_zero_of_le hNot.le,Nat.mul_zero] at h
      omega
    change (g:ℝ)^(2*r-1) ≤ (K:ℝ)*
      (((baselinePairs (g+1) r).card:ℝ)-((baselinePairs g r).card:ℝ))
    rw [← Nat.cast_sub hle]
    exact_mod_cast h
  have hCorrReal (g : ℕ) (hg : m0≤g) :
      |N g-M g-C*(g:ℝ)^(2*r-1)|≤D*(g:ℝ)^((2*r-1)-1) := by
    rw [show 2*r-1-1=2*r-2 by omega]
    exact hCorr g (le_trans (le_max_left _ _) hg)
  obtain ⟨m1,hFinal⟩ :=
    eventually_increasing_of_fixed_leading_correction N M (2*r-1) m0 (by omega)
      (K:ℝ) C D hK' hD hIncReal hCorrReal
  refine ⟨m1,fun g hg => ?_⟩
  have h := hFinal g hg
  change (Nat.card (ExactOrdinarizationClass g r):ℝ) <
    (Nat.card (ExactOrdinarizationClass (g+1) r):ℝ) at h
  exact_mod_cast h

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanPolynomialError.lean =====
section
namespace CyrusianKaplan

open Polynomial Finset
open scoped BigOperators

/-- If all residue polynomials have the same coefficient in degree
d and none has larger degree, subtracting that monomial leaves a
uniform explicit bound of order x^(d-1), including small x≥1. -/
theorem finite_polynomials_common_top_uniform_error {ι : Type*} [Fintype ι]
    (P : ι → ℝ[X]) (d : ℕ) (C : ℝ)
    (hD : ∀ i,(P i).natDegree≤d)
    (hC : ∀ i,(P i).coeff d=C) :
    ∃ D : ℝ, 0≤D ∧ ∀ (i : ι) (x : ℝ), 1≤x →
      |(P i).eval x-C*x^d|≤D*x^(d-1) := by
  let D := ∑ i, ∑ j∈range d,|(P i).coeff j|
  have hPos (i : ι) : 0 ≤ ∑ j∈range d,|(P i).coeff j| :=
    sum_nonneg (fun j _ => abs_nonneg _)
  refine ⟨D,sum_nonneg (fun i _ => hPos i),?_⟩
  intro i x hx
  have hD' : (P i).natDegree<d+1 := Nat.lt_succ_of_le (hD i)
  rw [eval_eq_sum_range' hD',Finset.sum_range_succ,hC i,add_sub_cancel_right]
  have hRow : (∑ j∈range d,|(P i).coeff j|)≤D :=
    Finset.single_le_sum (fun k _ => hPos k) (Finset.mem_univ i)
  calc
    _ ≤ ∑ j∈range d, |(P i).coeff j*x^j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈range d, |(P i).coeff j| *x^(d-1) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0≤x) _)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (by have hh := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
    _ = (∑ j∈range d,|(P i).coeff j|)*x^(d-1) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hRow (pow_nonneg (by linarith : 0≤x) _)

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanCommonTopTransfer.lean =====
section
namespace CyrusianKaplan

open Polynomial

/-- The written monotonicity conclusion follows once the signed
correction has residue polynomials of degree at most 2r-1 with a
single shared top coefficient. This route does not require
introducing a measure-theoretic volume normalization into Lean. -/
theorem exact_ordinarization_eventually_increasing_of_common_correction_coeff
    (r p m : ℕ) (hr : 1≤r) (hp : 0<p)
    (P : Fin p → ℝ[X]) (C : ℝ)
    (hDeg : ∀ s,(P s).natDegree≤2*r-1)
    (hC : ∀ s,(P s).coeff (2*r-1)=C)
    (hEq : ∀ g : ℕ, m≤g →
      (Nat.card (ExactOrdinarizationClass g r):ℝ)-((baselinePairs g r).card:ℝ)=
        (P ⟨g%p,Nat.mod_lt _ hp⟩).eval (g:ℝ)) :
    ∃ m' : ℕ, ∀ g : ℕ, m'≤g →
      Nat.card (ExactOrdinarizationClass g r)<Nat.card (ExactOrdinarizationClass (g+1) r) := by
  apply eventual_ordinarization_increase_of_correction_estimate r hr
  obtain ⟨D,hD,hErr⟩ := finite_polynomials_common_top_uniform_error P (2*r-1) C hDeg hC
  refine ⟨C,D,hD,max m 1,fun g hg => ?_⟩
  rw [hEq g ((le_max_left m 1).trans hg)]
  have hG : (1:ℝ)≤(g:ℝ) := by
    exact_mod_cast (le_max_right m 1).trans hg
  simpa only [show 2*r-1-1=2*r-2 by omega] using
    hErr ⟨g%p,Nat.mod_lt _ hp⟩ (g:ℝ) hG

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanCorrectionUniformCount.lean =====
section
namespace CyrusianKaplan
open Set Polynomial

private noncomputable def correctionTileSumEquiv {r N g : ℕ}
    {s : TupleAffineTest r→Ordering} (hg : 0<g) (v : Fin N→RationalSimplexTile r)
    (hv : IsSignFibreTriangulation s v) :
    (Σ j : Fin N,(v j).lattice g) ≃ IntegerSignLattice g r s := by
  have hp : (0:ℝ)<(g:ℝ) := by exact_mod_cast hg
  let F (u : Σ j : Fin N,(v j).lattice g) : IntegerSignLattice g r s := ⟨u.2.val,by
    have h : integerTupleCast r u.2.val∈affineSignFibre (tupleAffineForm (g:ℝ)) s := by
      rw [tuple_sign_fibre_is_dilation hp]
      obtain ⟨x,hx,he⟩ := u.2.property
      exact ⟨x,(hv.2.1 x).mpr ⟨u.1,hx⟩,he⟩
    exact h⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨j,z⟩ ⟨k,w⟩ he
    have hzw : z.val=w.val := congrArg Subtype.val he
    obtain ⟨a,ha,ea⟩ := z.property
    obtain ⟨b,hb,eb⟩ := w.property
    have hS : (g:ℝ) • a=(g:ℝ) • b := ea.trans ((congrArg (integerTupleCast r) hzw).trans eb.symm)
    have hV := congrArg (fun u : TupleSpace r => (g:ℝ)⁻¹ • u) hS
    have hab : a=b := by simpa [smul_smul,inv_mul_cancel₀ hp.ne'] using hV
    have hjk : j=k := by
      by_contra hne
      exact Set.disjoint_left.mp (hv.2.2 hne) ha (hab.symm ▸ hb)
    subst k
    have e : z=w := Subtype.ext hzw
    cases e
    rfl
  · intro p
    have h : integerTupleCast r p.val∈affineSignFibre (tupleAffineForm (g:ℝ)) s := p.property
    rw [tuple_sign_fibre_is_dilation hp] at h
    obtain ⟨x,hx,he⟩ := h
    obtain ⟨j,hj⟩ := (hv.2.1 x).mp hx
    exact ⟨⟨j,⟨p.val,x,hj,he⟩⟩,rfl⟩

private theorem cardinality_signLattice_sum_tiles {r N g : ℕ} {s : TupleAffineTest r→Ordering}
    (hg : 0<g) (hF : Finite (IntegerSignLattice g r s)) (v : Fin N→RationalSimplexTile r)
    (hv : IsSignFibreTriangulation s v) :
    Nat.card (IntegerSignLattice g r s) = ∑ j,Nat.card ((v j).lattice g) := by
  classical
  let e := correctionTileSumEquiv hg v hv
  have hFinite : Finite (Σ j : Fin N,(v j).lattice g) := Finite.of_equiv _ e.symm
  let (j : Fin N) : Fintype ((v j).lattice g) := @Fintype.ofFinite _
    (Finite.of_injective (fun z => (⟨j,z⟩ : Σ k : Fin N,(v k).lattice g))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2))
  rw [← Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

/-- A normalized sign fibre supporting the signed correction has
a uniform top coefficient in degree at most 2r−1. This applies
to every positive genus and retains the literal integer count. -/
theorem correctionSignLattice_uniform_top {r : ℕ} (hr : 1≤r) {positive : Bool}
    (s : NormalizedCorrectionSigns r positive) :
    HasUniformTopGenusQuasipolynomial
      (fun g => (Nat.card (IntegerSignLattice g r s.val):ℚ)) (2*r-1) := by
  obtain ⟨hc,hn,t,ht,hrow⟩ := correction_signFibre_compact_primitive s
  obtain ⟨N,v,hv⟩ := compact_tupleSignFibre_triangulation s.val hc hn
  have hDense (j : Fin N) :
      HasUniformTopGenusQuasipolynomial (fun g => (Nat.card ((v j).lattice g):ℚ)) (2*r-1) := by
    rw [two_mul]
    apply (v j).lattice_uniform_top_of_primitive_row t ht
    intro i
    rw [tupleAffineMap_apply]
    have h := (mem_weak_sign_iff_specializes.mp (hv.1 j i)) t
    exact (affineTestSign_eq_eq _).mp (h.elim (fun hh => hh.trans hrow) id)
  have hSum := uniform_top_positive_genus_signed_sum (fun _ : Fin N => (1:ℚ)) _ _ hDense
  obtain ⟨p,hp,C,P,hD,hC,hEq⟩ := hSum
  refine ⟨p,hp,C,P,hD,hC,fun g hg => ?_⟩
  have hCard := cardinality_signLattice_sum_tiles hg (integerSignLattice_finite hg hr s) v hv
  change (Nat.card (IntegerSignLattice g r s.val):ℚ) = _
  simpa only [one_mul,← Nat.cast_sum,hCard] using hEq g hg

theorem one_sided_integerCorrection_uniform_top (r : ℕ) (hr : 1≤r) (positive : Bool) :
    HasUniformTopGenusQuasipolynomial
      (fun g => (Nat.card (IntegerCorrectionPoints g r positive):ℚ)) (2*r-1) := by
  classical
  have hFam (s : NormalizedCorrectionSigns r positive) := correctionSignLattice_uniform_top hr s
  have h := uniform_top_positive_genus_signed_sum (fun _ : NormalizedCorrectionSigns r positive => (1:ℚ))
    _ _ hFam
  obtain ⟨p,hp,C,P,hD,hC,hEq⟩ := h
  refine ⟨p,hp,C,P,hD,hC,fun g hg => ?_⟩
  have he := card_integerCorrection_sum_sign_lattices g r positive hg hr
  change (Nat.card (IntegerCorrectionPoints g r positive):ℚ)=_
  simpa only [one_mul,← Nat.cast_sum,he] using hEq g hg

/-- All residues of the signed correction share the coefficient
of degree 2r−1, with no extrapolation from sampled genera. -/
theorem exact_ordinarization_correction_uniform_top (r : ℕ) (hr : 1≤r) :
    HasUniformTopGenusQuasipolynomial
      (fun g => (Nat.card (ExactOrdinarizationClass g r):ℚ)-((baselinePairs g r).card:ℚ)) (2*r-1) := by
  let w : Bool→ℚ := fun s => if s then 1 else -1
  have he (s : Bool) := one_sided_integerCorrection_uniform_top r hr s
  obtain ⟨p,hp,C,P,hD,hC,hEq⟩ := uniform_top_positive_genus_signed_sum w _ _ he
  refine ⟨p,hp,C,P,hD,hC,fun g hg => ?_⟩
  change (Nat.card (ExactOrdinarizationClass g r):ℚ)-((baselinePairs g r).card:ℚ)=_
  rw [exact_signed_integerCorrection g r hr]
  simpa [w,Fintype.sum_bool,sub_eq_add_neg,add_comm] using hEq g hg

/-- For each fixed positive r, the actual numerical-semigroup
ordinarization count eventually increases strictly in the genus. -/
theorem exact_ordinarization_count_eventually_strictly_increasing (r : ℕ) (hr : 1≤r) :
    ∃ m : ℕ,∀ g : ℕ,m≤g →
      Nat.card (ExactOrdinarizationClass g r)<Nat.card (ExactOrdinarizationClass (g+1) r) := by
  obtain ⟨p,hp,C,P,hD,hC,hE⟩ := exact_ordinarization_correction_uniform_top r hr
  let Q (s : Fin p) := (P s).map (algebraMap ℚ ℝ)
  apply exact_ordinarization_eventually_increasing_of_common_correction_coeff
    r p 1 hr hp Q (C:ℝ)
  · intro s
    simpa only [Q,Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective] using hD s
  · intro s
    simp only [Q,Polynomial.coeff_map,hC,show (algebraMap ℚ ℝ) C=(C:ℝ) from rfl]
  · intro g hg
    let i : Fin p := ⟨g%p,Nat.mod_lt _ hp⟩
    have he := congrArg (algebraMap ℚ ℝ) (hE g (Nat.zero_lt_of_lt hg))
    change (algebraMap ℚ ℝ) ((Nat.card (ExactOrdinarizationClass g r):ℚ) -
      ((baselinePairs g r).card:ℚ)) = (algebraMap ℚ ℝ) ((P i).eval (g:ℚ)) at he
    rw [map_sub,map_natCast,map_natCast] at he
    have hEval := Polynomial.eval_map_apply (f:=algebraMap ℚ ℝ) (p:=P i) (g:ℚ)
    rw [map_natCast] at hEval
    exact he.trans hEval.symm

end CyrusianKaplan
end

-- ===== from lean/Conjectures/CyrusianKaplanFullCheckpoint.lean =====
section
namespace CyrusianKaplan

open Polynomial

/-- The complete scoped written Cyrusian–Kaplan result: for each
fixed positive ordinarization number, the actual numerical-semigroup
count has an exact degree-2r quasipolynomial on all positive genera
and is eventually strictly increasing in genus. This is not the
Bras-Amorós assertion of monotonicity at every genus. -/
theorem cyrusian_kaplan_ordinarization_resolution (r : ℕ) (hr : 1≤r) :
    (∃ p : ℕ, ∃ hp : 0<p, ∃ P : Fin p → ℚ[X],
      (∀ s, (P s).natDegree=2*r) ∧
      ∀ g : ℕ, 0<g →
        (Nat.card (ExactOrdinarizationClass g r):ℚ)=
          (P ⟨g%p,Nat.mod_lt _ hp⟩).eval (g:ℚ)) ∧
    (∃ m : ℕ,∀ g : ℕ,m≤g →
      Nat.card (ExactOrdinarizationClass g r)<Nat.card (ExactOrdinarizationClass (g+1) r)) :=
  ⟨exact_ordinarization_quasipolynomial r hr,
    exact_ordinarization_count_eventually_strictly_increasing r hr⟩

end CyrusianKaplan
end

namespace CyrusianKaplanBridge
open CyrusianKaplan

lemma mem_compl_iff' (S : AddSubmonoid ℕ) (n : ℕ) :
    n ∈ ((S : Set ℕ))ᶜ ↔ 0 < n ∧ n ∉ S := by
  simp only [Set.mem_compl_iff, SetLike.mem_coe]
  constructor
  · intro h
    exact ⟨Nat.pos_of_ne_zero fun h0 => h (h0 ▸ S.zero_mem), h⟩
  · exact fun h => h.2

/-- A platform semigroup with finite complement as a source `GappedSemigroup`. -/
noncomputable def toGapped (S : AddSubmonoid ℕ) (hfin : ((S : Set ℕ))ᶜ.Finite) :
    GappedSemigroup :=
  ⟨S, hfin.toFinset, fun n => by rw [Set.Finite.mem_toFinset]; exact mem_compl_iff' S n⟩

lemma compl_eq (T : GappedSemigroup) : ((T.carrier : Set ℕ))ᶜ = (T.gaps : Set ℕ) := by
  ext n
  rw [mem_compl_iff', Finset.mem_coe, T.mem_gap]

lemma low_ncard (T : GappedSemigroup) :
    ((T.carrier : Set ℕ) ∩ Set.Icc 1 T.genus).ncard = T.lowMembers.card := by
  classical
  unfold GappedSemigroup.lowMembers
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- Platform semigroups of genus `g` and ordinarization number `r`, as a subtype. -/
noncomputable def classEquiv (g r : ℕ) :
    ↥(Prove2MeCyrusianKaplanOrdinarization.Semigroups g r) ≃ ExactOrdinarizationClass g r where
  toFun S := ⟨toGapped S.1 S.2.1, by
    have hgen : (toGapped S.1 S.2.1).genus = g := by
      show S.2.1.toFinset.card = g
      rw [← Set.ncard_eq_toFinset_card _ S.2.1]
      exact S.2.2.1
    refine ⟨hgen, (exact_ordinarization_index_iff _ r).2 ?_⟩
    rw [← low_ncard, hgen]
    exact S.2.2.2⟩
  invFun T := ⟨T.1.carrier, by
    refine ⟨by rw [compl_eq]; exact Finset.finite_toSet _,
      by rw [compl_eq, Set.ncard_coe_finset]; exact T.2.1, ?_⟩
    have hlow := (exact_ordinarization_index_iff T.1 r).1 T.2.2
    have h2 := low_ncard T.1
    rw [T.2.1] at h2
    rw [h2]
    exact hlow⟩
  left_inv S := rfl
  right_inv T := by
    obtain ⟨⟨c, gs, hgs⟩, hT⟩ := T
    apply Subtype.ext
    show toGapped c _ = ⟨c, gs, hgs⟩
    unfold toGapped
    congr 1
    ext n
    rw [Set.Finite.mem_toFinset, mem_compl_iff', hgs]

lemma count_eq (g r : ℕ) :
    Prove2MeCyrusianKaplanOrdinarization.count g r = Nat.card (ExactOrdinarizationClass g r) := by
  unfold Prove2MeCyrusianKaplanOrdinarization.count
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (classEquiv g r)

end CyrusianKaplanBridge

open Prove2MeCyrusianKaplanOrdinarization

open scoped BigOperators

theorem solution (r : ℕ) (_hr : 0 < r) :
    ∃ (period : ℕ) (_hperiod : 0 < period) (poly : ℕ → Polynomial ℚ),
      (∀ j < period, (poly j).natDegree = 2*r) ∧
      ∀ g : ℕ, 0 < g → (poly (g%period)).eval (g : ℚ) = (count g r : ℚ) := by
  obtain ⟨⟨p, hp, P, hdeg, heval⟩, _⟩ :=
    CyrusianKaplan.cyrusian_kaplan_ordinarization_resolution r _hr
  refine ⟨p, hp, fun j => if h : j < p then P ⟨j, h⟩ else 0, ?_, ?_⟩
  · intro j hj
    simp only [dif_pos hj]
    exact hdeg _
  · intro g hg
    simp only [dif_pos (Nat.mod_lt g hp)]
    rw [CyrusianKaplanBridge.count_eq, heval g hg]
