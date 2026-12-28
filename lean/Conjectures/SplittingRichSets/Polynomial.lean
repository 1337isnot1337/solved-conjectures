import Conjectures.PolynomialJSets.VanDerWaerden
import Conjectures.SplittingRichSets.Families
import Mathlib.Algebra.Polynomial.Cardinal

/-!
# PP-rich sets: colorings, partitions and almost disjoint families

The polynomial part of the splitting results. The finite pattern theorem that the written proof
cites is replaced by the polynomial van der Waerden theorem `PolynomialJSets.poly_vdw`, applied in
the coefficient ring `D[X]` to the constant sequence `X`.
-/

open Cardinal Set Polynomial

universe u

namespace SplittingRichSets

variable {S D : Type u} [AddCommSemigroup S] [CommRing D]

/-- `ι` identifies `S` with a subsemigroup of the additive group of the ring `D`, every element of
`D` is a difference of two elements of `S`, and `0` is not in `S`. Thus `D` is the difference group
of `S` with a multiplication. -/
structure IsDifferenceRing (ι : S →ₙ+ D) : Prop where
  injective : Function.Injective ι
  exists_sub : ∀ d, ∃ s t, d = ι s - ι t
  ne_zero : ∀ s, ι s ≠ 0

/-- `A` is PP-rich: for every finite nonempty set `R` of polynomials with zero constant term there
are `a, x ∈ S` such that `a + f x ∈ A` for all `f ∈ R`. -/
def PPRich (ι : S →ₙ+ D) (A : Set S) : Prop :=
  ∀ R : Finset D[X], R.Nonempty → (∀ f ∈ R, f.eval 0 = 0) →
    ∃ a x : S, ∀ f ∈ R, ∃ s ∈ A, ι s = ι a + f.eval (ι x)

variable {ι : S →ₙ+ D} {A : Set S}

theorem PPRich.nonempty (h : PPRich ι A) : A.Nonempty := by
  obtain ⟨a, x, h⟩ := h {0} (Finset.singleton_nonempty _) (by simp)
  obtain ⟨s, hs, -⟩ := h 0 (Finset.mem_singleton_self _)
  exact ⟨s, hs⟩

theorem PPRich.mono {B : Set S} (hAB : A ⊆ B) (h : PPRich ι A) : PPRich ι B := fun R hR h0 => by
  obtain ⟨a, x, h⟩ := h R hR h0
  exact ⟨a, x, fun f hf => (h f hf).imp fun s hs => ⟨hAB hs.1, hs.2⟩⟩

/-- One may require `a ∈ A` in the definition. -/
theorem PPRich.exists_mem (hι : Function.Injective ι) (h : PPRich ι A) (R : Finset D[X])
    (h0 : ∀ f ∈ R, f.eval 0 = 0) :
    ∃ a ∈ A, ∃ x : S, ∀ f ∈ R, ∃ s ∈ A, ι s = ι a + f.eval (ι x) := by
  classical
  obtain ⟨a, x, h⟩ := h (insert 0 R) (Finset.insert_nonempty _ _) (by simpa using h0)
  obtain ⟨s, hs, hsa⟩ := h 0 (Finset.mem_insert_self _ _)
  obtain rfl : s = a := hι (by simpa using hsa)
  exact ⟨s, hs, x, fun f hf => h f (Finset.mem_insert_of_mem hf)⟩

theorem exists_nsmul (ι : S →ₙ+ D) (x : S) {n : ℕ} (hn : 1 ≤ n) : ∃ y, ι y = n * ι x := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨x, by simp⟩
  | succ n _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y + x, by rw [map_add, hy]; push_cast; ring⟩

/-- The finite pattern theorem of Section 2: finitely many pairs `(g, n)` with `g` a polynomial with
zero constant term and `n ≥ 1` suffice to find, in every coloring, `g` of the same color as all
`g + f(nX)`, `f ∈ R`. -/
theorem exists_formal_patterns (R : Finset D[X]) (h0 : ∀ f ∈ R, f.eval 0 = 0) (r : ℕ) :
    ∃ W : Finset (D[X] × ℕ), (∀ p ∈ W, p.1.eval 0 = 0 ∧ 1 ≤ p.2) ∧
      ∀ c : D[X] → Fin r, ∃ p ∈ W, ∀ f ∈ R, c (p.1 + f.comp ((p.2 : D[X]) * X)) = c p.1 := by
  classical
  obtain ⟨W, h1, h2⟩ := PolynomialJSets.poly_vdw (D := D[X]) {fun _ => X}
    (R.image fun f => f.map C) (by
      intro P hP
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hP
      rw [← C_0, eval_map, eval₂_at_apply, h0 f hf]) (ULift.{u} (Fin r))
  refine ⟨W.image fun p => (p.1 - C (p.1.eval 0), p.2.card), ?_, fun c => ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨by simp, (h1 p hp).card_pos⟩
  · obtain ⟨p, hp, h3⟩ := h2 fun g => ULift.up (c (g - C (g.eval 0)))
    refine ⟨_, Finset.mem_image_of_mem _ hp, fun f hf => ?_⟩
    have h4 := congrArg ULift.down
      (h3 _ (Finset.mem_image_of_mem _ hf) _ (Finset.mem_singleton_self _))
    simp only [Finset.sum_const, nsmul_eq_mul] at h4
    have h5 : (f.map C).eval ((p.2.card : D[X]) * X) = f.comp ((p.2.card : D[X]) * X) := by
      rw [comp, eval₂_eq_eval_map]
    rw [← h4, h5]
    congr 1
    have h6 : (f.comp ((p.2.card : D[X]) * X)).eval 0 = 0 := by
      rw [eval_comp]; simpa using h0 f hf
    rw [eval_add, h6, add_zero]
    ring

/-- **Question 5.8.** In every finite coloring of a PP-rich set some cell is PP-rich. -/
theorem PPRich.exists_cell (h : PPRich ι A) {r : ℕ} (c : A → Fin r) :
    ∃ i, PPRich ι {s | ∃ hs : s ∈ A, c ⟨s, hs⟩ = i} := by
  classical
  by_contra hcon
  have hcon : ∀ i, ∃ R : Finset D[X], R.Nonempty ∧ (∀ f ∈ R, f.eval 0 = 0) ∧
      ¬ ∃ a x : S, ∀ f ∈ R, ∃ s ∈ {s | ∃ hs : s ∈ A, c ⟨s, hs⟩ = i}, ι s = ι a + f.eval (ι x) := by
    simpa [PPRich] using hcon
  choose R hR h0 hfail using hcon
  let R' : Finset D[X] := Finset.univ.biUnion R
  have h0' : ∀ f ∈ R', f.eval 0 = 0 := fun f hf => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hf
    exact h0 i f hi
  obtain ⟨W, hW, hc⟩ := exists_formal_patterns R' h0' r
  let I : Finset D[X] := insert 0 (W.biUnion fun p =>
    insert p.1 (R'.image fun f => p.1 + f.comp ((p.2 : D[X]) * X)))
  obtain ⟨a, x, hax⟩ := h I (Finset.insert_nonempty _ _) (fun g hg => by
    rcases Finset.mem_insert.1 hg with rfl | hg
    · simp
    obtain ⟨p, hp, hg⟩ := Finset.mem_biUnion.1 hg
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact (hW p hp).1
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    rw [eval_add, (hW p hp).1, eval_comp]
    simpa using h0' f hf)
  obtain ⟨s₀, hs₀⟩ := h.nonempty
  have : Nonempty S := ⟨s₀⟩
  choose! s hs hsa using hax
  let c' : D[X] → Fin r := fun g => if hg : s g ∈ A then c ⟨s g, hg⟩ else c ⟨s₀, hs₀⟩
  obtain ⟨p, hp, hmono⟩ := hc c'
  have hpI : p.1 ∈ I :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_insert_self _ _⟩)
  have hfI : ∀ f ∈ R', p.1 + f.comp ((p.2 : D[X]) * X) ∈ I := fun f hf =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hf)⟩)
  obtain ⟨y, hy⟩ := exists_nsmul ι x (hW p hp).2
  refine hfail (c' p.1) ⟨s p.1, y, fun f hf => ?_⟩
  have hf' : f ∈ R' := Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hf⟩
  refine ⟨s (p.1 + f.comp ((p.2 : D[X]) * X)), ⟨hs _ (hfI f hf'), ?_⟩, ?_⟩
  · rw [← hmono f hf']
    simp only [c', hs _ (hfI f hf'), dite_true]
  · rw [hsa _ (hfI f hf'), hsa _ hpI, hy, eval_add, eval_comp, add_assoc]
    simp

theorem IsDifferenceRing.infinite [Infinite S] (hι : IsDifferenceRing ι) : Infinite D :=
  Infinite.of_injective ι hι.injective

theorem IsDifferenceRing.mk_eq [Infinite S] (hι : IsDifferenceRing ι) : #D = #S := by
  refine le_antisymm ?_ (mk_le_of_injective hι.injective)
  have : Function.Surjective fun p : S × S => ι p.1 - ι p.2 := fun d => by
    obtain ⟨s, t, h⟩ := hι.exists_sub d
    exact ⟨(s, t), h.symm⟩
  refine (mk_le_of_surjective this).trans_eq ?_
  rw [mk_prod, lift_id, mul_eq_self (aleph0_le_mk S)]

/-- A PP-rich set has the cardinality of the semigroup. -/
theorem PPRich.mk_eq [IsDomain D] [Infinite S] (hι : IsDifferenceRing ι) (h : PPRich ι A) :
    #A = #S := by
  classical
  refine le_antisymm (mk_set_le A) ?_
  have hD := hι.infinite
  have key : ∀ d : D, ∃ p : A × A × A, ∃ x : S, ι p.2.1 - ι p.1 = ι x ∧
      ι p.2.2 - ι p.1 = d * ι x := fun d => by
    obtain ⟨a, x, h⟩ := h {0, X, C d * X} (by simp) (by simp)
    obtain ⟨s, hs, h1⟩ := h 0 (by simp)
    obtain ⟨t, ht, h2⟩ := h X (by simp)
    obtain ⟨w, hw, h3⟩ := h (C d * X) (by simp)
    exact ⟨(⟨s, hs⟩, ⟨t, ht⟩, ⟨w, hw⟩), x, by simp [h1, h2], by simp [h1, h3]⟩
  choose p x h1 h2 using key
  have hinj : Function.Injective p := fun d e hde => by
    have h3 : ι (x d) = ι (x e) := by rw [← h1, ← h1, hde]
    have h4 : d * ι (x d) = e * ι (x d) := by
      conv_rhs => rw [h3]
      rw [← h2, ← h2, hde]
    exact mul_right_cancel₀ (hι.ne_zero _) h4
  have hle : #D ≤ #A * (#A * #A) := by simpa using mk_le_of_injective hinj
  have hA : ℵ₀ ≤ #A := by
    by_contra! hlt
    exact ((aleph0_le_mk D).trans hle).not_gt (mul_lt_aleph0 hlt (mul_lt_aleph0 hlt hlt))
  rw [mul_eq_self hA, mul_eq_self hA] at hle
  exact (mk_le_of_injective hι.injective).trans hle

/-- Deleting fewer than `#S` points leaves a PP-rich set. -/
theorem PPRich.sdiff [IsDomain D] [Infinite S] (hι : IsDifferenceRing ι) (h : PPRich ι A)
    {B : Set S} (hB : #B < #S) : PPRich ι (A \ B) := by
  classical
  obtain ⟨i, hi⟩ := h.exists_cell (r := 2) fun s => if s.1 ∈ B then 0 else 1
  by_cases h1 : i = 0
  · refine absurd (hi.mk_eq hι) (ne_of_lt ((mk_le_mk_of_subset ?_).trans_lt hB))
    rintro s ⟨hs, h2⟩
    by_contra h3
    simp [h3, h1] at h2
  · refine hi.mono ?_
    rintro s ⟨hs, h2⟩
    exact ⟨hs, fun h3 => h1 (by simpa [h3] using h2.symm)⟩

/-- `W` contains `a + f x`, `f ∈ R`, for some `a, x`. -/
def PPTest (ι : S →ₙ+ D) (R : Finset D[X]) (W : Set S) : Prop :=
  ∃ a x : S, ∀ f ∈ R, ∃ s ∈ W, ι s = ι a + f.eval (ι x)

/-- Pairwise disjoint finite witnesses in a PP-rich set, indexed by `S × S`. -/
theorem PPRich.exists_grid [IsDomain D] [Infinite S] (hι : IsDifferenceRing ι) (h : PPRich ι A) :
    ∃ W : S × S → Set S, (∀ p, (W p).Finite ∧ (W p).Nonempty ∧ W p ⊆ A) ∧
      (Pairwise fun p q => Disjoint (W p) (W q)) ∧
      ∀ f : S → S, PPRich ι (⋃ i, W (i, f i)) := by
  classical
  have hD := hι.infinite
  let J := {R : Finset D[X] // R.Nonempty ∧ ∀ f ∈ R, f.eval 0 = 0}
  have hJ : #J ≤ #S := by
    refine (mk_subtype_le _).trans ?_
    rw [mk_finset_of_infinite, cardinalMk_eq_max, hι.mk_eq, max_eq_left (aleph0_le_mk S)]
  have : Nonempty J := ⟨⟨{0}, by simp⟩⟩
  obtain ⟨g⟩ := hJ
  let e : S → J := Function.invFun g
  have he : Function.Surjective e := Function.invFun_surjective g.injective
  obtain ⟨W, h1, h2⟩ := grid (Ξ := S) (fun i W => PPTest ι (e i).1 W) A fun i B hB => by
    obtain ⟨a, x, hax⟩ := h.sdiff hι hB (e i).1 (e i).2.1 (e i).2.2
    choose s hs hsa using fun f : (e i).1 => hax f.1 f.2
    have : Nonempty (e i).1 := (e i).2.1.to_subtype
    refine ⟨range s, finite_range s, range_nonempty s, ?_, ⟨a, x, fun f hf => ⟨s ⟨f, hf⟩, ⟨_, rfl⟩,
      hsa ⟨f, hf⟩⟩⟩, disjoint_left.2 ?_⟩
    · rintro _ ⟨f, rfl⟩; exact (hs f).1
    · rintro _ ⟨f, rfl⟩; exact (hs f).2
  refine ⟨W, fun p => ⟨(h1 p).1, (h1 p).2.1, (h1 p).2.2.1⟩, h2, fun f R hR h0 => ?_⟩
  obtain ⟨i, hi⟩ := he ⟨R, hR, h0⟩
  obtain ⟨a, x, hax⟩ := (h1 (i, f i)).2.2.2
  simp only [hi] at hax
  exact ⟨a, x, fun q hq => (hax q hq).imp fun s hs => ⟨mem_iUnion.2 ⟨i, hs.1⟩, hs.2⟩⟩

/-- **Question 5.9, disjoint families.** A PP-rich set has a partition into `#S` PP-rich sets. -/
theorem PPRich.exists_partition [IsDomain D] [Infinite S] (hι : IsDifferenceRing ι)
    (h : PPRich ι A) :
    ∃ 𝒟, DisjointFamily (PPRich ι) A 𝒟 ∧ ⋃₀ 𝒟 = A ∧ #𝒟 = #S := by
  obtain ⟨W, h1, h2, h3⟩ := h.exists_grid hι
  obtain ⟨a, b⟩ := DisjointFamily.of_index (I := S) (P := PPRich ι) (A := A)
    (fun ξ => ⋃ i, W (i, ξ)) (fun ξ => ⟨iUnion_subset fun i => (h1 _).2.2, h3 fun _ => ξ⟩)
    (fun ξ => (h3 fun _ => ξ).nonempty)
    (fun ξ η h => disjoint_iUnion_left.2 fun i => disjoint_iUnion_right.2 fun j =>
      h2 fun h' => h (congrArg Prod.snd h'))
  obtain ⟨𝒟, c, d, e⟩ := a.exists_partition (range_nonempty _) (fun _ h => h.nonempty)
    fun _ _ hD _ h => h.mono hD
  exact ⟨𝒟, c, d, e.trans b⟩

/-- **Question 5.9, almost disjoint families.** Every size of an almost disjoint family on `S` is
the size of an almost disjoint family of PP-rich subsets of `A`. -/
theorem PPRich.exists_adFamily [IsDomain D] [Infinite S] (hι : IsDifferenceRing ι)
    (h : PPRich ι A) {𝒴 : Set (Set S)} (h𝒴 : AlmostDisjointFamily univ 𝒴) :
    ∃ 𝒜, AlmostDisjointFamily A 𝒜 ∧ (∀ B ∈ 𝒜, PPRich ι B) ∧ #𝒜 = #𝒴 := by
  obtain ⟨W, h1, h2, h3⟩ := h.exists_grid hι
  obtain ⟨𝒵, a, b⟩ := h𝒴.transfer (Z := A) (by rw [mk_univ, h.mk_eq hι])
  obtain ⟨𝒜, c, d, e⟩ := SplittingRichSets.exists_adFamily (PPRich ι) A (h.mk_eq hι) W h1 h2 h3 a
  exact ⟨𝒜, c, d, e.trans b⟩

end SplittingRichSets
