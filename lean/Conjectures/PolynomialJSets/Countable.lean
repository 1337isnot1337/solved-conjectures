import Conjectures.PolynomialJSets.VanDerWaerden
import Conjectures.PolynomialJSets.Sparse
import Conjectures.PolynomialJSets.Defs
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The splitting properties in countable semigroups

This module formalizes Section 5 of `SPLITTING.md`. It also proves the positive result quoted in
`PROOF.md`, that every finite coloring of the whole semigroup has a `J_p` cell (`exists_jp_cell`).
-/

namespace PolynomialJSets

open Polynomial

universe u

/-- Zhang's setting: `S` is a nonempty additive semigroup inside the ring `D`, it does not contain
zero, and every element of `D` is a difference of two elements of `S`. -/
structure IsAmbient {D : Type u} [CommRing D] (S : Set D) : Prop where
  add_mem : ∀ s ∈ S, ∀ t ∈ S, s + t ∈ S
  zero_notMem : (0 : D) ∉ S
  diff : ∀ d : D, ∃ s ∈ S, ∃ t ∈ S, d = s - t

section

variable {D : Type u} [CommRing D] {S : Set D}

theorem IsAmbient.nonempty (hS : IsAmbient S) : S.Nonempty := by
  obtain ⟨s, hs, -⟩ := hS.diff 0
  exact ⟨s, hs⟩

theorem IsAmbient.add_sum_mem (hS : IsAmbient S) {a : D} (ha : a ∈ S) (g : ℕ → D) (H : Finset ℕ)
    (hg : ∀ h ∈ H, g h ∈ S) : a + ∑ h ∈ H, g h ∈ S := by
  classical
  induction H using Finset.induction_on with
  | empty => simpa using ha
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, show a + (g x + ∑ h ∈ s, g h) = (a + ∑ h ∈ s, g h) + g x by ring]
    exact hS.add_mem _ (ih fun h hh => hg h (Finset.mem_insert_of_mem hh)) _
      (hg x (Finset.mem_insert_self _ _))

theorem IsAmbient.exists_shift (hS : IsAmbient S) (T : Finset D) :
    ∃ t ∈ S, ∀ x ∈ T, t + x ∈ S := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨s, hs⟩ := hS.nonempty
    exact ⟨s, hs, by simp⟩
  | insert x T _ ih =>
    obtain ⟨t, ht, h⟩ := ih
    obtain ⟨s, hs, v, hv, rfl⟩ := hS.diff x
    refine ⟨t + v, hS.add_mem _ ht _ hv, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [show t + v + (s - v) = t + s by ring]
      exact hS.add_mem _ ht _ hs
    · rw [show t + v + y = t + y + v by ring]
      exact hS.add_mem _ (h y hy) _ hv

/-- Every finite coloring of the semigroup has a color class that is a `J_p`-set. -/
theorem exists_jp_cell (hS : IsAmbient S) (κ : Type u) [Finite κ] (c : D → κ) :
    ∃ k, IsJp S {s | s ∈ S ∧ c s = k} := by
  classical
  have := Fintype.ofFinite κ
  by_contra hno
  have fail : ∀ k, ∃ (F : Finset (ℕ → D)) (Q : Finset D[X]), (∀ P ∈ Q, P.eval 0 = 0) ∧
      ¬ ∃ a ∈ S, ∃ H : Finset ℕ, H.Nonempty ∧
        ∀ P ∈ Q, ∀ f ∈ F, a + P.eval (∑ h ∈ H, f h) ∈ {s | s ∈ S ∧ c s = k} := by
    intro k
    by_contra h
    exact hno ⟨k, fun F Q _ _ _ hQ => by
      by_contra h'
      exact h ⟨F, Q, fun P hP => (hQ P hP).2, h'⟩⟩
  choose F Q hQ hFQ using fail
  obtain ⟨W, hW, hcol⟩ := poly_vdw (Finset.univ.biUnion F) (Finset.univ.biUnion Q) (by
    intro P hP
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hP
    exact hQ k P hk) κ
  obtain ⟨t, -, ht⟩ := hS.exists_shift (W.image Prod.fst ∪
    (W ×ˢ (Finset.univ.biUnion Q ×ˢ Finset.univ.biUnion F)).image
      fun z => z.1.1 + z.2.1.eval (∑ h ∈ z.1.2, z.2.2 h))
  obtain ⟨p, hp, h⟩ := hcol fun x => c (t + x)
  refine hFQ (c (t + p.1)) ⟨t + p.1, ht _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
    p.2, hW p hp, fun P hP f hf => ?_⟩
  have hP' := Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hP⟩
  have hf' := Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hf⟩
  rw [add_assoc]
  exact ⟨ht _ (Finset.mem_union_right _ (Finset.mem_image.2
    ⟨(p, P, f), Finset.mem_product.2 ⟨hp, Finset.mem_product.2 ⟨hP', hf'⟩⟩, rfl⟩)), h P hP' f hf'⟩

/-- The shifts in `S` that put all values of a test for the index set `H` into `A`. -/
def shifts (S A : Set D) (F : Finset (ℕ → D)) (Q : Finset D[X]) (H : Finset ℕ) : Set D :=
  {a | a ∈ S ∧ ∀ P ∈ Q, ∀ f ∈ F, a + P.eval (∑ h ∈ H, f h) ∈ A}

theorem infinite_shifts_of_syndetic (hS : IsAmbient S) (hinf : S.Infinite) (A : Set D)
    (F : Finset (ℕ → D)) (Q : Finset D[X]) (hQ : ∀ P ∈ Q, P.eval 0 = 0) (D₀ : Finset D)
    (hD₀ : ∀ d ∈ D₀, d ∈ S) (hsyn : ∀ x ∈ S, ∃ d ∈ D₀, x + d ∈ A) :
    ∃ H : Finset ℕ, H.Nonempty ∧ (shifts S A F Q H).Infinite := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  obtain ⟨d₀, hd₀, -⟩ := hsyn s₀ hs₀
  obtain ⟨W, hW, hcol⟩ := poly_vdw F Q hQ {d : D // d ∈ D₀}
  let T : Finset D := W.biUnion fun p =>
    insert p.1 ((Q ×ˢ F).image fun z => p.1 + z.1.eval (∑ h ∈ p.2, z.2 h))
  obtain ⟨t, ht, hT⟩ := hS.exists_shift T
  have : (Filter.cofinite ⊓ Filter.principal S).NeBot := hinf.cofinite_inf_principal_neBot
  let U : Ultrafilter D := Ultrafilter.of (Filter.cofinite ⊓ Filter.principal S)
  have hU : (U : Filter D) ≤ Filter.cofinite ⊓ Filter.principal S := Ultrafilter.of_le _
  have hUS : S ∈ U := (hU.trans inf_le_right) (Filter.mem_principal_self S)
  have hch : ∀ y : D, t + y ∈ S → ∃ d : {d : D // d ∈ D₀}, {s | s + (t + y) + d ∈ A} ∈ U := by
    intro y hy
    have h1 : (⋃ d ∈ (D₀ : Set D), {s | s + (t + y) + d ∈ A}) ∈ U := by
      refine Filter.mem_of_superset hUS fun s hs => ?_
      obtain ⟨d, hd, h⟩ := hsyn _ (hS.add_mem _ hs _ hy)
      exact Set.mem_biUnion (Finset.mem_coe.2 hd) h
    obtain ⟨d, hd, h2⟩ := (Ultrafilter.finite_biUnion_mem_iff D₀.finite_toSet).1 h1
    exact ⟨⟨d, hd⟩, h2⟩
  let c : D → {d : D // d ∈ D₀} := fun y => if h : t + y ∈ S then (hch y h).choose else ⟨d₀, hd₀⟩
  have hc : ∀ y, t + y ∈ S → {s | s + (t + y) + (c y : D) ∈ A} ∈ U := by
    intro y hy
    simp only [c, hy, dite_true]
    exact (hch y hy).choose_spec
  obtain ⟨⟨a, H⟩, hp, hmono⟩ := hcol c
  have ha : t + a ∈ S := hT a (Finset.mem_biUnion.2 ⟨_, hp, Finset.mem_insert_self _ _⟩)
  refine ⟨H, hW _ hp, ?_⟩
  have hall : (S ∩ ⋂ z ∈ (Q ×ˢ F : Finset _),
      {s | s + (t + (a + z.1.eval (∑ h ∈ H, z.2 h))) + (c a : D) ∈ A}) ∈ U := by
    refine Filter.inter_mem hUS ((Filter.biInter_finset_mem _).2 fun z hz => ?_)
    have h1 := hmono z.1 (Finset.mem_product.1 hz).1 z.2 (Finset.mem_product.1 hz).2
    simp only at h1
    rw [← h1]
    exact hc _ (hT _ (Finset.mem_biUnion.2 ⟨_, hp,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz)⟩))
  have hinf' : (S ∩ ⋂ z ∈ (Q ×ˢ F : Finset _),
      {s | s + (t + (a + z.1.eval (∑ h ∈ H, z.2 h))) + (c a : D) ∈ A}).Infinite := by
    intro hfin
    have h1 := (hU.trans inf_le_left) hfin.compl_mem_cofinite
    exact Ultrafilter.compl_notMem_iff.2 hall h1
  refine (hinf'.image (f := fun s => s + (t + a) + (c a : D)) ?_).mono ?_
  · intro x _ y _ h
    simpa using h
  · rintro _ ⟨s, ⟨hs, h⟩, rfl⟩
    refine ⟨hS.add_mem _ (hS.add_mem _ hs _ ha) _ (hD₀ _ (c a).2), fun P hP f hf => ?_⟩
    have := Set.mem_iInter₂.1 h (P, f) (Finset.mem_product.2 ⟨hP, hf⟩)
    simp only [Set.mem_ofPred_eq] at this
    rwa [show s + (t + a) + (c a : D) + P.eval (∑ h ∈ H, f h) =
      s + (t + (a + P.eval (∑ h ∈ H, f h))) + (c a : D) by ring]

/-- The claim of Section 5: each test of a `J_p`-set has an index set with infinitely many shifts. -/
theorem exists_infinite_shifts (hS : IsAmbient S) (hinf : S.Infinite) {Cf : Set D[X]}
    (hX : (X : D[X]) ∈ Cf) (A : Set D) (hA : IsJpWith S Cf A) (F : Finset (ℕ → D))
    (Q : Finset D[X]) (hFS : ∀ f ∈ F, ∀ n, f n ∈ S)
    (hQ : ∀ P ∈ Q, P ∈ Cf ∧ P.eval 0 = 0) :
    ∃ H : Finset ℕ, H.Nonempty ∧ (shifts S A F Q H).Infinite := by
  classical
  by_cases hsyn : ∃ D₀ : Finset D, (∀ d ∈ D₀, d ∈ S) ∧ ∀ x ∈ S, ∃ d ∈ D₀, x + d ∈ A
  · obtain ⟨D₀, h1, h2⟩ := hsyn
    exact infinite_shifts_of_syndetic hS hinf A F Q (fun P hP => (hQ P hP).2) D₀ h1 h2
  · by_contra hno
    have hfin : ∀ H : Finset ℕ, H.Nonempty → (shifts S A F Q H).Finite := fun H hH => by
      by_contra h
      exact hno ⟨H, hH, h⟩
    let T : Finset ℕ → Finset D := fun H => if h : H.Nonempty then (hfin H h).toFinset else ∅
    have hT : ∀ H, H.Nonempty → ∀ a, a ∈ T H ↔ a ∈ shifts S A F Q H := by
      intro H hH a
      simp [T, hH]
    have := (⟨0⟩ : Nonempty D)
    obtain ⟨g, hg⟩ := exists_greedy (α := D)
      (fun n g x => (∀ m < n, g m ∈ S) → x ∈ S ∧ ∀ H ∈ (Finset.range (n + 1)).powerset, n ∈ H →
        ∀ a ∈ T H, x + (a + ∑ h ∈ H.erase n, g h) ∉ A) (by
        intro n g g' hgg x h hS'
        obtain ⟨h1, h2⟩ := h fun m hm => by rw [hgg m hm]; exact hS' m hm
        refine ⟨h1, fun H hH hn a ha => ?_⟩
        have e : ∑ h ∈ H.erase n, g' h = ∑ h ∈ H.erase n, g h := by
          refine Finset.sum_congr rfl fun h hh => (hgg h ?_).symm
          have a1 := Finset.mem_range.1 (Finset.mem_powerset.1 hH (Finset.mem_of_mem_erase hh))
          have a2 := Finset.ne_of_mem_erase hh
          omega
        rw [e]
        exact h2 H hH hn a ha) (by
        intro n g
        by_cases hgS : ∀ m < n, g m ∈ S
        · let E₀ : Finset D := ((Finset.range (n + 1)).powerset.filter (n ∈ ·)).biUnion fun H =>
            (T H).image fun a => a + ∑ h ∈ H.erase n, g h
          have hE : ∀ d ∈ E₀, d ∈ S := by
            intro d hd
            obtain ⟨H, hH, hd⟩ := Finset.mem_biUnion.1 hd
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hd
            obtain ⟨hH, hn⟩ := Finset.mem_filter.1 hH
            refine hS.add_sum_mem ((hT H ⟨n, hn⟩ a).1 ha).1 g _ fun h hh => hgS h ?_
            have a1 := Finset.mem_range.1 (Finset.mem_powerset.1 hH (Finset.mem_of_mem_erase hh))
            have a2 := Finset.ne_of_mem_erase hh
            omega
          have h1 : ¬ ∀ x ∈ S, ∃ d ∈ E₀, x + d ∈ A := fun h => hsyn ⟨E₀, hE, h⟩
          push Not at h1
          obtain ⟨x, hx, h1⟩ := h1
          refine ⟨x, fun _ => ⟨hx, fun H hH hn a ha => h1 _ ?_⟩⟩
          exact Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨hH, hn⟩, Finset.mem_image_of_mem _ ha⟩
        · exact ⟨0, fun h => absurd h hgS⟩)
    have hgS : ∀ n, g n ∈ S := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih => exact (hg n ih).1
    obtain ⟨a, ha, H, hH, h⟩ := hA (insert g F) (insert X Q) (by simp) (by simp)
      (by
        intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        exacts [hgS, hFS f hf])
      (by
        intro P hP
        rcases Finset.mem_insert.1 hP with rfl | hP
        exacts [⟨hX, by simp⟩, hQ P hP])
    have hn := H.max'_mem hH
    have h1 := (hg (H.max' hH) fun m _ => hgS m).2 H (Finset.mem_powerset.2 fun x hx =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (H.le_max' x hx))) hn a ((hT H hH a).2
        ⟨ha, fun P hP f hf => h P (Finset.mem_insert_of_mem hP) f (Finset.mem_insert_of_mem hf)⟩)
    apply h1
    have h2 := h X (Finset.mem_insert_self _ _) g (Finset.mem_insert_self _ _)
    rw [eval_X, ← Finset.add_sum_erase _ _ hn] at h2
    rwa [show g (H.max' hH) + (a + ∑ h ∈ H.erase (H.max' hH), g h) =
      a + (g (H.max' hH) + ∑ h ∈ H.erase (H.max' hH), g h) by ring]

/-- Disjoint nonempty finite subsets `T i j` of a `J_p`-set such that every set containing one
`T i (j i)` for each `i` is a `J_p`-set. -/
theorem exists_blocks (hS : IsAmbient S) (hc : S.Countable) (hinf : S.Infinite) {Cf : Set D[X]}
    (hX : (X : D[X]) ∈ Cf) (hX0 : S.Nonempty) (A : Set D) (hA : IsJpWith S Cf A) :
    ∃ T : ℕ → ℕ → Finset D, (∀ i j, (T i j).Nonempty) ∧ (∀ i j, (T i j : Set D) ⊆ A) ∧
      (∀ i j i' j' z, z ∈ T i j → z ∈ T i' j' → i = i' ∧ j = j') ∧
      ∀ (C : Set D) (j : ℕ → ℕ), (∀ i, (T i (j i) : Set D) ⊆ C) → IsJpWith S Cf C := by
  classical
  have hD : Countable D := by
    have h1 : (Set.image2 (fun s t => s - t) S S).Countable := hc.image2 hc _
    refine Set.countable_univ_iff.1 (h1.mono fun d _ => ?_)
    obtain ⟨s, hs, t, ht, rfl⟩ := hS.diff d
    exact ⟨s, hs, t, ht, rfl⟩
  let G := {V : Finset D // V.Nonempty ∧ {a | a ∈ S ∧ ∀ y ∈ V, a + y ∈ A}.Infinite}
  have key : ∀ (F : Finset (ℕ → D)) (Q : Finset D[X]), F.Nonempty → Q.Nonempty →
      (∀ f ∈ F, ∀ n, f n ∈ S) → (∀ P ∈ Q, P ∈ Cf ∧ P.eval 0 = 0) →
      ∃ H : Finset ℕ, H.Nonempty ∧ ∃ V : G, ∀ P ∈ Q, ∀ f ∈ F, P.eval (∑ h ∈ H, f h) ∈ V.1 := by
    intro F Q hF hQ hFS hQP
    obtain ⟨H, hH, h⟩ := exists_infinite_shifts hS hinf hX A hA F Q hFS hQP
    refine ⟨H, hH, ⟨(Q ×ˢ F).image fun z => z.1.eval (∑ h ∈ H, z.2 h),
      (hQ.product hF).image _, h.mono fun a ha => ⟨ha.1, fun y hy => ?_⟩⟩, fun P hP f hf => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact ha.2 _ (Finset.mem_product.1 hz).1 _ (Finset.mem_product.1 hz).2
    · exact Finset.mem_image_of_mem (fun z : D[X] × (ℕ → D) => z.1.eval (∑ h ∈ H, z.2 h))
        (Finset.mem_product.2 ⟨hP, hf⟩ : (P, f) ∈ Q ×ˢ F)
  have : Nonempty G := by
    obtain ⟨s, hs⟩ := hX0
    obtain ⟨-, -, V, -⟩ := key {fun _ => s} {X} (by simp) (by simp) (by simpa using hs)
      (by simpa using hX)
    exact ⟨V⟩
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have : Nonempty D := ⟨0⟩
  let B : ℕ → D → Finset D := fun n a => (e n.unpair.1).1.image (a + ·)
  obtain ⟨g, hg⟩ := exists_greedy (α := D)
    (fun n g a => a ∈ S ∧ (∀ y ∈ (e n.unpair.1).1, a + y ∈ A) ∧ ∀ m < n, Disjoint (B n a) (B m (g m)))
    (by
      rintro n g g' hgg x ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun m hm => hgg m hm ▸ h3 m hm⟩)
    (by
      intro n g
      let old : Finset D := (Finset.range n).biUnion fun m => B m (g m)
      let bad : Finset D := (old ×ˢ (e n.unpair.1).1).image fun z => z.1 - z.2
      obtain ⟨a, ⟨ha1, ha2⟩, hab⟩ := ((e n.unpair.1).2.2.sdiff bad.finite_toSet).nonempty
      refine ⟨a, ha1, ha2, fun m hm => ?_⟩
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      apply hab
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a + y, y), Finset.mem_product.2 ⟨?_, hy⟩, ?_⟩)
      · exact Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hm, hz'⟩
      · simp)
  refine ⟨fun i j => B (Nat.pair i j) (g (Nat.pair i j)), ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (e _).2.1.image _
  · intro i j z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact (hg _).2.1 y hy
  · intro i j i' j' z h1 h2
    have h3 : Nat.pair i j = Nat.pair i' j' := by
      rcases lt_trichotomy (Nat.pair i j) (Nat.pair i' j') with h | h | h
      · exact absurd h1 (Finset.disjoint_left.1 ((hg _).2.2 _ h) h2)
      · exact h
      · exact absurd h2 (Finset.disjoint_left.1 ((hg _).2.2 _ h) h1)
    exact Nat.pair_eq_pair.1 h3
  · intro C j hC F Q hF hQ hFS hQP
    obtain ⟨H, hH, V, hV⟩ := key F Q hF hQ hFS hQP
    obtain ⟨i, hi⟩ := he V
    refine ⟨g (Nat.pair i (j i)), (hg _).1, H, hH, fun P hP f hf => hC i ?_⟩
    refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ ?_)
    rw [Nat.unpair_pair, hi]
    exact hV P hP f hf

open Cardinal in
/-- **The countable theorem of `SPLITTING.md`.** In a countably infinite semigroup in Zhang's
setting, every `J_p`-set is a disjoint union of countably many `J_p`-sets, and it contains `2 ^ ℵ₀`
many infinite `J_p`-sets with pairwise finite intersections. The polynomials of the tests may be
restricted to any class `Cf` containing `X`. -/
theorem countable_splitting (hS : IsAmbient S) (hc : S.Countable) (hinf : S.Infinite)
    {Cf : Set D[X]} (hX : (X : D[X]) ∈ Cf) (A : Set D) (hA : IsJpWith S Cf A) :
    (∃ B : ℕ → Set D, (∀ j, IsJpWith S Cf (B j)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ⋃ j, B j = A) ∧
    ∃ U : Set (Set D), #U = 𝔠 ∧ (∀ C ∈ U, C ⊆ A ∧ C.Infinite ∧ IsJpWith S Cf C) ∧
      ∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → (C ∩ C').Finite := by
  classical
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := exists_blocks hS hc hinf hX hS.nonempty A hA
  constructor
  · let C : ℕ → Set D := fun j => ⋃ i, (T i j : Set D)
    let R : Set D := ⋃ j, C (j + 1)
    have hCA : ∀ j, C j ⊆ A := fun j => Set.iUnion_subset fun i => hT2 i j
    have hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro z hz hz'
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz'
      exact hij (hT3 _ _ _ _ z hm hn).2
    refine ⟨fun j => if j = 0 then A \ R else C j, fun j => ?_, fun i j hij => ?_, ?_⟩
    · by_cases hj : j = 0
      · simp only [hj, ite_true]
        refine hT4 _ (fun _ => 0) fun i z hz => ⟨hT2 _ _ hz, fun hR => ?_⟩
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hR
        exact Set.disjoint_left.1 (hdis 0 (m + 1) (by omega)) (Set.mem_iUnion.2 ⟨i, hz⟩) hm
      · simp only [hj, ite_false]
        exact hT4 _ (fun _ => j) fun i => Set.subset_iUnion (fun i => (T i j : Set D)) i
    · have h0 : ∀ j, j ≠ 0 → Disjoint (A \ R) (C j) := by
        intro j hj
        rw [Set.disjoint_left]
        rintro z ⟨-, hz⟩ hz'
        exact hz (Set.mem_iUnion.2 ⟨j - 1, by rwa [Nat.sub_add_cancel (by omega)]⟩)
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
        simp only [hi, hj, ite_true, ite_false]
        exact h0 j hj
      · by_cases hj : j = 0
        · simp only [hi, hj, ite_true, ite_false]
          exact (h0 i hi).symm
        · simp only [hi, hj, ite_false]
          exact hdis i j hij
    · ext z
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz
        by_cases h0 : j = 0
        · simp only [h0, ite_true] at hj; exact hj.1
        · simp only [h0, ite_false] at hj; exact hCA j hj
      · intro hz
        by_cases hR : z ∈ R
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hR
          exact Set.mem_iUnion.2 ⟨j + 1, by simpa using hj⟩
        · exact Set.mem_iUnion.2 ⟨0, by simpa using ⟨hz, hR⟩⟩
  · let code : (ℕ → Bool) → ℕ → ℕ := fun x i => Encodable.encode ((List.range i).map x)
    let V : (ℕ → Bool) → Set D := fun x => ⋃ i, (T i (code x i) : Set D)
    have hinfV : ∀ x, (V x).Infinite := by
      intro x
      choose z hz using fun i => hT1 i (code x i)
      refine Set.infinite_of_injective_forall_mem (f := z) ?_ fun i => Set.mem_iUnion.2 ⟨i, hz i⟩
      intro i i' h
      exact (hT3 _ _ _ _ (z i) (hz i) (h ▸ hz i')).1
    have hfin : ∀ x y, x ≠ y → (V x ∩ V y).Finite := by
      intro x y hxy
      obtain ⟨m, hm⟩ := Function.ne_iff.1 hxy
      refine ((Finset.range (m + 1)).biUnion fun i => T i (code x i)).finite_toSet.subset ?_
      rintro z ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
      obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 h2
      obtain ⟨rfl, h3⟩ := hT3 _ _ _ _ z hi hi'
      refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 ?_, hi⟩)
      by_contra hlt
      have h4 := List.map_inj_left.1 (Encodable.encode_injective h3) m
        (List.mem_range.2 (by omega))
      exact hm h4
    have hinj : Function.Injective V := by
      intro x y h
      by_contra hne
      have := hfin x y hne
      rw [h, Set.inter_self] at this
      exact hinfV y this
    refine ⟨Set.range V, ?_, ?_, ?_⟩
    · have h1 := Cardinal.mk_range_eq_of_injective hinj
      rw [Cardinal.lift_uzero] at h1
      rw [h1]
      simp
    · rintro _ ⟨x, rfl⟩
      exact ⟨Set.iUnion_subset fun i => hT2 _ _, hinfV x,
        hT4 _ (code x) fun i => Set.subset_iUnion (fun i => (T i (code x i) : Set D)) i⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      exact hfin x y fun h => hne (by rw [h])

end

theorem isAmbient_posInts : IsAmbient posInts where
  add_mem s hs t ht := by
    have h1 : 0 < s := hs
    have h2 : 0 < t := ht
    change 0 < s + t; omega
  zero_notMem h := by
    have : (0 : ℤ) < 0 := h
    omega
  diff d := ⟨|d| + 1 + d, by have := neg_abs_le d; change 0 < |d| + 1 + d; omega,
    |d| + 1, by have := abs_nonneg d; change 0 < |d| + 1; omega, by ring⟩

theorem infinite_posInts : posInts.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℤ) + 1)
    (fun a b h => by simp only at h; omega) (fun n => by change (0 : ℤ) < (n : ℤ) + 1; omega)

/-- Every finite coloring of the positive integers has a `J_p` cell. -/
theorem exists_nat_jp_cell (κ : Type) [Finite κ] (c : ℕ → κ) :
    ∃ k, IsJpNat {n | 0 < n ∧ c n = k} := by
  obtain ⟨k, hk⟩ := exists_jp_cell isAmbient_posInts κ fun z => c z.toNat
  refine ⟨k, (isJpNat_iff _).2 ((hk.mono_poly (Set.subset_univ _)).mono ?_)⟩
  rintro z ⟨hz, hc⟩
  have hz' : 0 < z := hz
  exact ⟨z.toNat, ⟨by omega, hc⟩, by simp only; omega⟩

open Cardinal in
/-- The countable theorem for the positive integers in the convention of nonnegative coefficients. -/
theorem nat_splitting (A : Set ℕ) (hA : IsJpNat A) :
    (∃ B : ℕ → Set ℕ, (∀ j, IsJpNat (B j)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ⋃ j, B j = A) ∧
    ∃ U : Set (Set ℕ), #U = 𝔠 ∧ (∀ C ∈ U, C ⊆ A ∧ C.Infinite ∧ IsJpNat C) ∧
      ∀ C ∈ U, ∀ C' ∈ U, C ≠ C' → (C ∩ C').Finite := by
  classical
  let i : ℕ → ℤ := fun n => (n : ℤ)
  have hi : Function.Injective i := Nat.cast_injective
  obtain ⟨⟨B, h1, h2, h3⟩, U, h4, h5, h6⟩ := countable_splitting isAmbient_posInts
    (Set.to_countable _) infinite_posInts (Cf := nonnegPoly)
    (fun n => by rw [coeff_X]; split_ifs <;> norm_num) _ ((isJpNat_iff A).1 hA)
  have back : ∀ C : Set ℤ, C ⊆ i '' A → i '' (i ⁻¹' C) = C := fun C hC =>
    Set.image_preimage_eq_of_subset (hC.trans (Set.image_subset_range _ _))
  have hBA : ∀ j, B j ⊆ i '' A := fun j => by rw [← h3]; exact Set.subset_iUnion B j
  constructor
  · refine ⟨fun j => i ⁻¹' B j, fun j => ?_, fun j k hjk => (h2 j k hjk).preimage i, ?_⟩
    · rw [isJpNat_iff]
      change IsJpWith _ _ (i '' _)
      rw [back _ (hBA j)]
      exact h1 j
    · rw [← Set.preimage_iUnion, h3, Set.preimage_image_eq _ hi]
  · refine ⟨(fun C => i ⁻¹' C) '' U, ?_, ?_, ?_⟩
    · rw [Cardinal.mk_image_eq_of_injOn, h4]
      intro C hC C' hC' h
      rw [← back C (h5 C hC).1, ← back C' (h5 C' hC').1]
      exact congrArg (i '' ·) h
    · rintro _ ⟨C, hC, rfl⟩
      obtain ⟨a1, a2, a3⟩ := h5 C hC
      refine ⟨fun n hn => ?_, fun hf => a2 (by rw [← back C a1]; exact hf.image i), ?_⟩
      · obtain ⟨m, hm, h⟩ := a1 hn
        rwa [← hi h]
      · rw [isJpNat_iff]
        change IsJpWith _ _ (i '' _)
        rwa [back C a1]
    · rintro _ ⟨C, hC, rfl⟩ _ ⟨C', hC', rfl⟩ hne
      exact Set.Finite.preimage (f := i) hi.injOn (h6 C hC C' hC' fun h => hne (by rw [h]))

end PolynomialJSets
