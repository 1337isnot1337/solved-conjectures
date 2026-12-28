import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Self-embeddings of graphs: definitions and exchange lemmas

A finite graph `F` embeds in its complement when some permutation of its vertices sends every edge
to a nonedge.  This file defines this notion, the two exceptional graphs of the
self-embedding bound, and the exchange lemmas which extend a packing of a vertex-deleted subgraph.
-/

open Finset

namespace ZakSelfEmbedding

open SimpleGraph
open scoped Classical

variable {V W : Type*}

/-- `F` embeds in its complement: a permutation of the vertices sends every edge to a nonedge. -/
def SelfPacks (F : SimpleGraph V) : Prop :=
  ∃ f : Equiv.Perm V, ∀ x y, F.Adj x y → ¬ F.Adj (f x) (f y)

/-- `r` disjoint copies of `K₄` together with `n - 4 r` isolated vertices, on `n` vertices. -/
def k4s (r n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val / 4 = j.val / 4 ∧ i.val / 4 < r
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (r n : ℕ) : DecidableRel (k4s r n).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `F` is one of the two exceptional graphs `2K₄ ∪ 3K₁` and `3K₄ ∪ 2K₁`. -/
def IsException (F : SimpleGraph V) : Prop :=
  Nonempty (F ≃g k4s 2 11) ∨ Nonempty (F ≃g k4s 3 14)

lemma SelfPacks.mono {F G : SimpleGraph V} (h : SelfPacks G) (hle : F ≤ G) : SelfPacks F := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun x y hxy hadj => hf x y (hle hxy) (hle hadj)⟩

lemma SelfPacks.of_iso {F : SimpleGraph V} {G : SimpleGraph W} (e : F ≃g G) (h : SelfPacks G) :
    SelfPacks F := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(e.toEquiv.trans f).trans e.toEquiv.symm, fun x y hxy hadj => ?_⟩
  refine hf (e x) (e y) (e.map_adj_iff.mpr hxy) ?_
  have := e.map_adj_iff.mpr hadj
  change G.Adj (e.toEquiv (e.toEquiv.symm _)) (e.toEquiv (e.toEquiv.symm _)) at this
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- A self-packing is the same as an injective homomorphism into the complement. -/
theorem selfPacks_iff_exists_hom [Finite V] (F : SimpleGraph V) :
    SelfPacks F ↔ ∃ f : F →g Fᶜ, Function.Injective f := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨f, fun {x y} h => ?_⟩, f.injective⟩
    rw [compl_adj]
    exact ⟨fun e => h.ne (f.injective e), hf x y h⟩
  · rintro ⟨f, hf⟩
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun x y h hadj => ?_⟩
    exact ((compl_adj _ _ _).mp (f.map_adj h)).2 hadj

lemma selfPacks_of_no_edges {F : SimpleGraph V} (h : ∀ x y, ¬ F.Adj x y) : SelfPacks F :=
  ⟨1, fun x y hxy => absurd hxy (h x y)⟩

/-! ## Packings outside a finite set -/

/-- The graph obtained by deleting the vertices of `s`. -/
abbrev del (F : SimpleGraph V) (s : Finset V) : SimpleGraph {x // x ∉ s} :=
  F.comap Subtype.val

/-- A permutation fixing `s` pointwise and packing the edges outside `s`. -/
def PackOff (F : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ f : Equiv.Perm V, (∀ x ∈ s, f x = x) ∧
    ∀ x ∉ s, ∀ y ∉ s, F.Adj x y → ¬ F.Adj (f x) (f y)

lemma packOff_of_del {F : SimpleGraph V} {s : Finset V} (h : SelfPacks (del F s)) :
    PackOff F s := by
  obtain ⟨g, hg⟩ := h
  refine ⟨Equiv.Perm.ofSubtype g, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem g (by simpa using hx)
  · rw [Equiv.Perm.ofSubtype_apply_of_mem g hx, Equiv.Perm.ofSubtype_apply_of_mem g hy]
    exact hg ⟨x, hx⟩ ⟨y, hy⟩ hxy

/-- An isolated vertex can be exchanged with any other vertex. -/
lemma selfPacks_of_isolated {F : SimpleGraph V} {v z : V} (hz : ∀ y, ¬ F.Adj z y)
    (h : PackOff F {v, z}) : SelfPacks F := by
  obtain ⟨f, hfix, hf⟩ := h
  have fv : f v = v := hfix v (by simp)
  have fz : f z = z := hfix z (by simp)
  refine ⟨f * Equiv.swap v z, fun x y hxy hadj => ?_⟩
  have hz' : ∀ y, ¬ F.Adj y z := fun y hy => hz y hy.symm
  have hxz : x ≠ z := fun e => hz y (e ▸ hxy)
  have hyz : y ≠ z := fun e => hz x (e ▸ hxy.symm)
  simp only [Equiv.Perm.mul_apply] at hadj
  by_cases hxv : x = v
  · rw [hxv, Equiv.swap_apply_left, fz] at hadj
    exact hz _ hadj
  by_cases hyv : y = v
  · rw [hyv, Equiv.swap_apply_left, fz] at hadj
    exact hz' _ hadj
  rw [Equiv.swap_apply_of_ne_of_ne hxv hxz, Equiv.swap_apply_of_ne_of_ne hyv hyz] at hadj
  exact hf x (by simp [hxv, hxz]) y (by simp [hyv, hyz]) hxy hadj

/-- A component `K₂` can absorb any vertex outside it. -/
lemma selfPacks_of_edge {F : SimpleGraph V} {p q v : V} (hp : ∀ y, F.Adj p y → y = q)
    (hq : ∀ y, F.Adj q y → y = p) (hvp : v ≠ p) (hvq : v ≠ q)
    (h : PackOff F {p, q, v}) : SelfPacks F := by
  obtain ⟨f, hfix, hf⟩ := h
  have fv : f v = v := hfix v (by simp)
  have fp : f p = p := hfix p (by simp)
  have fq : f q = q := hfix q (by simp)
  by_cases hpq : p = q
  · subst hpq
    have hz : ∀ y, ¬ F.Adj p y := fun y hy => hy.ne (hp y hy).symm
    exact selfPacks_of_isolated hz ⟨f, by simpa [or_comm] using hfix, by simpa [or_comm] using hf⟩
  have key : ∀ x y, F.Adj x y →
      F.Adj (f (Equiv.swap v p x)) (f (Equiv.swap v p y)) → x ≠ v ∧ x ≠ p := by
    intro x y hxy hadj
    constructor
    · rintro rfl
      rw [Equiv.swap_apply_left, fp] at hadj
      have h1 := hp _ hadj
      have h2 : Equiv.swap x p y = q := f.injective (h1.trans fq.symm)
      have h3 : y = q := by
        rw [← Equiv.swap_apply_of_ne_of_ne (a := x) (b := p) hvq.symm (Ne.symm hpq)] at h2
        exact (Equiv.swap x p).injective h2
      exact hvp (hq x (h3 ▸ hxy.symm))
    · rintro rfl
      rw [hp y hxy, Equiv.swap_apply_right, fv, Equiv.swap_apply_of_ne_of_ne hvq.symm
        (Ne.symm hpq), fq] at hadj
      exact hvp (hq v hadj.symm)
  refine ⟨f * Equiv.swap v p, fun x y hxy hadj => ?_⟩
  simp only [Equiv.Perm.mul_apply] at hadj
  obtain ⟨hxv, hxp⟩ := key x y hxy hadj
  obtain ⟨hyv, hyp⟩ := key y x hxy.symm hadj.symm
  have hxq : x ≠ q := fun e => hyp (hq y (e ▸ hxy))
  have hyq : y ≠ q := fun e => hxp (hq x (e ▸ hxy.symm))
  rw [Equiv.swap_apply_of_ne_of_ne hxv hxp, Equiv.swap_apply_of_ne_of_ne hyv hyp] at hadj
  exact hf x (by simp [hxv, hxp, hxq]) y (by simp [hyv, hyp, hyq]) hxy hadj

/-- The neighbours of `x` other than `u`. -/
noncomputable def nb [Fintype V] (F : SimpleGraph V) (u x : V) : Finset V :=
  (F.neighborFinset x).erase u

lemma mem_nb [Fintype V] {F : SimpleGraph V} {u x y : V} :
    y ∈ nb F u x ↔ y ≠ u ∧ F.Adj x y := by simp [nb]

/-- The exchange: the deleted vertex `u` takes the place of a suitable vertex `i`. -/
lemma selfPacks_of_exchange {F : SimpleGraph V} {u i : V} {f : Equiv.Perm V} (hu : f u = u)
    (hf : ∀ x, x ≠ u → ∀ y, y ≠ u → F.Adj x y → ¬ F.Adj (f x) (f y)) (hi : i ≠ u)
    (h1 : ∀ a, F.Adj u a → a ≠ i → ¬ F.Adj (f i) (f a))
    (h2 : ∀ b, b ≠ u → F.Adj i b → ¬ F.Adj u (f b))
    (h3 : F.Adj u i → ¬ F.Adj u (f i)) : SelfPacks F := by
  have key : ∀ y, F.Adj u y →
      ¬ F.Adj (f (Equiv.swap u i u)) (f (Equiv.swap u i y)) := by
    intro y huy hadj
    rw [Equiv.swap_apply_left] at hadj
    by_cases hyi : y = i
    · rw [hyi, Equiv.swap_apply_right, hu] at hadj
      exact h3 (hyi ▸ huy) hadj.symm
    · rw [Equiv.swap_apply_of_ne_of_ne huy.ne.symm hyi] at hadj
      exact h1 y huy hyi hadj
  have key2 : ∀ y, y ≠ u → F.Adj i y →
      ¬ F.Adj (f (Equiv.swap u i i)) (f (Equiv.swap u i y)) := by
    intro y hyu hiy hadj
    rw [Equiv.swap_apply_right, hu, Equiv.swap_apply_of_ne_of_ne hyu hiy.ne.symm] at hadj
    exact h2 y hyu hiy hadj
  refine ⟨f * Equiv.swap u i, fun x y hxy hadj => ?_⟩
  simp only [Equiv.Perm.mul_apply] at hadj
  by_cases hxu : x = u
  · subst hxu; exact key y hxy hadj
  by_cases hyu : y = u
  · subst hyu; exact key x hxy.symm hadj.symm
  by_cases hxi : x = i
  · subst hxi; exact key2 y hyu hxy hadj
  by_cases hyi : y = i
  · subst hyi; exact key2 x hxu hxy.symm hadj.symm
  rw [Equiv.swap_apply_of_ne_of_ne hxu hxi, Equiv.swap_apply_of_ne_of_ne hyu hyi] at hadj
  exact hf x hxu y hyu hxy hadj

/-- Reinsertion of a vertex by counting the forbidden exchanges. `D` bounds all degrees and `δ`
bounds the degrees of the neighbours of the reinserted vertex. -/
lemma selfPacks_of_insert [Fintype V] {F : SimpleGraph V} {u : V} {D δ : ℕ}
    (hD : ∀ x, F.degree x ≤ D) (hδ : ∀ x, F.Adj u x → F.degree x ≤ δ) (hδD : δ ≤ D)
    (hn : 2 * D * F.degree u + 2 * δ < Fintype.card V + 2 * D)
    (h : PackOff F {u}) : SelfPacks F := by
  obtain ⟨f, hfix, hf⟩ := h
  have fu : f u = u := hfix u (by simp)
  have hf' : ∀ x, x ≠ u → ∀ y, y ≠ u → F.Adj x y → ¬ F.Adj (f x) (f y) := fun x hx y hy =>
    hf x (by simpa using hx) y (by simpa using hy)
  set S := F.neighborFinset u with hS
  have memS : ∀ x, x ∈ S ↔ F.Adj u x := fun x => by simp [hS]
  set R := S.filter (fun a => f a ∈ S) with hR
  by_cases hR0 : R = ∅
  · refine ⟨f, fun x y hxy hadj => ?_⟩
    have h0 : ∀ y, F.Adj u y → ¬ F.Adj u (f y) := fun y h1 h2 => by
      have : y ∈ R := by rw [hR, mem_filter, memS, memS]; exact ⟨h1, h2⟩
      rw [hR0] at this
      exact absurd this (notMem_empty _)
    by_cases hxu : x = u
    · subst hxu; rw [fu] at hadj; exact h0 y hxy hadj
    by_cases hyu : y = u
    · subst hyu; rw [fu] at hadj; exact h0 x hxy.symm hadj.symm
    exact hf' x hxu y hyu hxy hadj
  by_contra hno
  set B1 := S.biUnion (fun a => (nb F u (f a)).map f.symm.toEmbedding) with hB1
  set B2 := S.biUnion (fun a => nb F u (f.symm a)) with hB2
  have hcov : (univ : Finset V).erase u ⊆ B1 ∪ B2 ∪ R := by
    intro i hi
    have hiu : i ≠ u := ne_of_mem_erase hi
    by_contra hc
    simp only [mem_union, not_or] at hc
    refine hno (selfPacks_of_exchange fu hf' hiu ?_ ?_ ?_)
    · intro a ha _ hadj
      refine hc.1.1 (mem_biUnion.mpr ⟨a, (memS a).mpr ha, ?_⟩)
      rw [mem_map_equiv, Equiv.symm_symm, mem_nb]
      exact ⟨fun e => hiu (f.injective (e.trans fu.symm)), hadj.symm⟩
    · intro b hb hib hadj
      refine hc.1.2 (mem_biUnion.mpr ⟨f b, (memS _).mpr hadj, ?_⟩)
      rw [Equiv.symm_apply_apply, mem_nb]
      exact ⟨hiu, hib.symm⟩
    · intro h1 h2
      exact hc.2 (by rw [hR, mem_filter, memS, memS]; exact ⟨h1, h2⟩)
  have hnb : ∀ x, x ≠ u → (nb F u x).card + (if x ∈ S then D - δ + 1 else 0) ≤ D := by
    intro x hx
    have hc : (F.neighborFinset x).card = F.degree x := rfl
    by_cases hxS : x ∈ S
    · have h1 := (memS x).mp hxS
      have h2 := hδ x h1
      have h3 : 0 < F.degree x := (F.degree_pos_iff_exists_adj x).mpr ⟨u, h1.symm⟩
      rw [ite_eq_left hxS, nb, card_erase_of_mem (by simpa using h1.symm), hc]
      omega
    · rw [ite_eq_right hxS, nb]
      exact (card_erase_le.trans_eq hc).trans (hD x)
  have hne : ∀ a ∈ S, a ≠ u := fun a ha e => F.irrefl (e ▸ (memS a).mp ha)
  have c1 : B1.card + R.card * (D - δ + 1) ≤ S.card * D := by
    have h1 : B1.card ≤ ∑ a ∈ S, (nb F u (f a)).card := by
      refine card_biUnion_le.trans (sum_le_sum fun a _ => ?_)
      rw [card_map]
    have h2 : R.card * (D - δ + 1) = ∑ a ∈ S, if f a ∈ S then D - δ + 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    rw [h2]
    refine (Nat.add_le_add_right h1 _).trans ?_
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun a ha => hnb _ fun e => hne a ha (f.injective (e.trans fu.symm))
  have hR' : (S.filter (fun a => f.symm a ∈ S)).card = R.card := by
    refine (card_bij (fun a _ => f a) ?_ ?_ ?_).symm
    · intro a ha
      rw [hR, mem_filter] at ha
      simp only [mem_filter, Equiv.symm_apply_apply]
      exact ⟨ha.2, ha.1⟩
    · intro a _ b _ e; exact f.injective e
    · intro b hb
      rw [mem_filter] at hb
      exact ⟨f.symm b, by rw [hR, mem_filter, Equiv.apply_symm_apply]; exact ⟨hb.2, hb.1⟩,
        f.apply_symm_apply b⟩
  have c2 : B2.card + R.card * (D - δ + 1) ≤ S.card * D := by
    have h2 : R.card * (D - δ + 1) = ∑ a ∈ S, if f.symm a ∈ S then D - δ + 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, hR']
    rw [h2]
    refine (Nat.add_le_add_right card_biUnion_le _).trans ?_
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun a ha => hnb _ fun e => hne a ha (by
      rw [← f.apply_symm_apply a, e, fu])
  have c3 := card_le_card hcov
  rw [card_erase_of_mem (mem_univ _), card_univ] at c3
  have c4 := (card_union_le (B1 ∪ B2) R).trans (Nat.add_le_add_right (card_union_le B1 B2) _)
  have hr : 1 ≤ R.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hR0)
  have hSc : S.card = F.degree u := rfl
  rw [hSc] at c1 c2
  have c5 : R.card + 2 * (D - δ) + 1 ≤ 2 * (R.card * (D - δ + 1)) := by nlinarith
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have e1 : 2 * D * F.degree u = 2 * (F.degree u * D) := by ring
  omega

/-- Reinsertion of a leaf `u` with neighbour `w`, unless `w` is adjacent to exactly half of the
vertices. -/
lemma selfPacks_of_leaf [Fintype V] {F : SimpleGraph V} {u w : V} (huw : F.Adj u w)
    (hu : ∀ y, F.Adj u y → y = w) (hw : 2 * F.degree w ≠ Fintype.card V)
    (h : PackOff F {u}) : SelfPacks F := by
  obtain ⟨f, hfix, hf⟩ := h
  have fu : f u = u := hfix u (by simp)
  have hf' : ∀ x, x ≠ u → ∀ y, y ≠ u → F.Adj x y → ¬ F.Adj (f x) (f y) := fun x hx y hy =>
    hf x (by simpa using hx) y (by simpa using hy)
  by_cases hfw : f w = w
  swap
  · refine ⟨f, fun x y hxy hadj => ?_⟩
    by_cases hxu : x = u
    · subst hxu; rw [fu, hu y hxy] at hadj; exact hfw (hu _ hadj)
    by_cases hyu : y = u
    · subst hyu; rw [fu, hu x hxy.symm] at hadj; exact hfw (hu _ hadj.symm)
    exact hf' x hxu y hyu hxy hadj
  by_contra hno
  set N := nb F u w with hN
  have hNc : N.card + 1 = F.degree w := by
    rw [hN, nb, card_erase_of_mem (by simpa using huw.symm)]
    have : 0 < F.degree w := (F.degree_pos_iff_exists_adj w).mpr ⟨u, huw.symm⟩
    change F.degree w - 1 + 1 = _
    omega
  have hNu : ∀ x ∈ N, x ≠ u ∧ x ≠ w := fun x hx =>
    ⟨(mem_nb.mp hx).1, (mem_nb.mp hx).2.ne.symm⟩
  have hNf : ∀ x ∈ N.map f.symm.toEmbedding, x ≠ u ∧ x ≠ w := by
    intro x hx
    rw [mem_map_equiv, Equiv.symm_symm] at hx
    exact ⟨fun e => (hNu _ hx).1 (e ▸ fu), fun e => (hNu _ hx).2 (e ▸ hfw)⟩
  have hd : Disjoint N (N.map f.symm.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_map_equiv, Equiv.symm_symm] at hx'
    have h1 := hf' w huw.ne.symm x (hNu x hx).1 (mem_nb.mp hx).2
    rw [hfw] at h1
    exact h1 (mem_nb.mp hx').2
  have h1 : (univ.erase u).erase w = N ∪ N.map f.symm.toEmbedding := by
    refine Subset.antisymm ?_ ?_
    · intro i hi
      rw [mem_erase, mem_erase] at hi
      by_contra hc
      rw [mem_union, not_or] at hc
      refine hno (selfPacks_of_exchange fu hf' hi.2.1 ?_ ?_ ?_)
      · intro a ha _ hadj
        rw [hu a ha, hfw] at hadj
        refine hc.2 ?_
        rw [mem_map_equiv, Equiv.symm_symm, hN, mem_nb]
        exact ⟨fun e => hi.2.1 (f.injective (e.trans fu.symm)), hadj.symm⟩
      · intro b _ hib hadj
        have : b = w := f.injective ((hu _ hadj).trans hfw.symm)
        rw [this] at hib
        exact hc.1 (mem_nb.mpr ⟨hi.2.1, hib.symm⟩)
      · intro hui; exact absurd (hu i hui) hi.1
    · intro x hx
      rw [mem_erase, mem_erase]
      rcases mem_union.mp hx with hx | hx
      · exact ⟨(hNu x hx).2, (hNu x hx).1, mem_univ _⟩
      · exact ⟨(hNf x hx).2, (hNf x hx).1, mem_univ _⟩
  have h2 := congrArg card h1
  rw [card_union_of_disjoint hd, card_map, card_erase_of_mem (by simp [huw.ne.symm]),
    card_erase_of_mem (mem_univ _), card_univ] at h2
  have h3 : 2 ≤ Fintype.card V := by
    have := card_le_card (subset_univ ({u, w} : Finset V))
    rwa [card_pair huw.ne, card_univ] at this
  omega

end ZakSelfEmbedding
