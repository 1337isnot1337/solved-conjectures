import Conjectures.FaithfulUniversalGraphs.Basic

/-!
# Clique sums and graphs of small pathwidth

* `noMinor_cliqueSum`: a graph that is glued from two graphs without a `K_t` minor along a clique has no
  `K_t` minor.
* `noMinor_of_pathwidthLE`: a graph of pathwidth at most `t - 2` has no `K_t` minor.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph TreePartitionsPathwidth
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

variable {V : Type u} {G : SimpleGraph V} {t : ℕ}

/-- If all branch sets meet the side `A` of a separation along a clique, they can be cut down to `A`. -/
lemma not_noMinor_side {A B : Set V} (hAB : A ∪ B = Set.univ)
    (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) (hcl : G.IsClique (A ∩ B)) {S : Fin t → Set V}
    (hS : IsModel (⊤ : SimpleGraph (Fin t)) G S) (hA : ∀ i, (S i ∩ A).Nonempty) :
    ¬ NoMinor t (G.induce A) := by
  have hcov : ∀ x, x ∉ A → x ∈ B := fun x hx =>
    ((hAB ▸ Set.mem_univ x : x ∈ A ∪ B)).resolve_left hx
  have hbd : ∀ x ∈ A, ∀ y, y ∉ A → G.Adj x y → x ∈ B := fun x hx y hy hxy => by
    by_contra hxB
    exact hsep x ⟨hx, hxB⟩ y ⟨hcov y hy, hy⟩ hxy
  refine not_noMinor (ι := Fin t) (by simp) (fun i => {a : A | a.1 ∈ S i}) (fun i => ?_)
    (fun i j hij => ?_) (fun i j hij => ?_)
  · refine (connected_iff_cut _ _).2 ⟨?_, ?_⟩
    · obtain ⟨x, hx, hxA⟩ := hA i
      exact ⟨⟨x, hxA⟩, hx⟩
    rintro T ⟨a, ha, haT⟩ ⟨b, hb, hbT⟩
    by_contra! H
    have H' : ∀ x (hx : x ∈ A), x ∈ S i → ⟨x, hx⟩ ∈ T → ∀ y (hy : y ∈ A), y ∈ S i → G.Adj x y →
        ⟨y, hy⟩ ∈ T := fun x hx hxS hxT y hy hyS hxy => by
      by_contra hyT
      exact H ⟨x, hx⟩ hxS hxT ⟨y, hy⟩ hyS hyT hxy
    -- the clique lies on one side of the cut
    by_cases hside : ∃ x, ∃ hx : x ∈ A, x ∈ B ∧ x ∈ S i ∧ ⟨x, hx⟩ ∈ T
    · obtain ⟨x, hx, hxB, hxS, hxT⟩ := hside
      have hall : ∀ y (hy : y ∈ A), y ∈ B → y ∈ S i → ⟨y, hy⟩ ∈ T := fun y hy hyB hyS => by
        by_cases hxy : x = y
        · subst hxy; exact hxT
        · exact H' x hx hxS hxT y hy hyS (hcl ⟨hx, hxB⟩ ⟨hy, hyB⟩ hxy)
      obtain ⟨c, hc, hcT, d, hd, hdT, hcd⟩ := Conn.exists_adj (hS.connected i)
        (A := {x | ∀ hx : x ∈ A, ⟨x, hx⟩ ∈ T}) ⟨a, ha, fun _ => haT⟩ ⟨b, hb, fun h => hbT (h b.2)⟩
      obtain ⟨hdA, hdT⟩ : ∃ hd : d ∈ A, ⟨d, hd⟩ ∉ T := by
        by_contra! h; exact hdT h
      by_cases hcA : c ∈ A
      · exact hdT (H' c hcA hc (hcT hcA) d hdA hd hcd)
      · exact hdT (hall d hdA (hbd d hdA c hcA hcd.symm) hd)
    · push Not at hside
      obtain ⟨c, hc, ⟨hcA, hcT⟩, d, hd, hdT, hcd⟩ := Conn.exists_adj (hS.connected i)
        (A := {x | ∃ hx : x ∈ A, ⟨x, hx⟩ ∈ T}) ⟨a, ha, a.2, haT⟩ ⟨b, hb, fun ⟨_, h⟩ => hbT h⟩
      by_cases hdA : d ∈ A
      · exact hdT ⟨hdA, H' c hcA hc hcT d hdA hd hcd⟩
      · exact hside c hcA (hbd c hcA d hdA hcd) hc hcT
  · refine Set.disjoint_left.2 fun a ha ha' => ?_
    exact Set.disjoint_left.1 (hS.disjoint i j hij) ha ha'
  · -- a branch set with a vertex outside `A` contains a vertex of the clique
    have hmeet : ∀ i, (∃ x ∈ S i, x ∈ B) → ∃ x ∈ S i, x ∈ A ∧ x ∈ B := by
      rintro i ⟨x, hx, hxB⟩
      by_cases hxA : x ∈ A
      · exact ⟨x, hx, hxA, hxB⟩
      obtain ⟨y, hy, hyA⟩ := hA i
      obtain ⟨c, hc, hcA, d, hd, hdA, hcd⟩ := Conn.exists_adj (hS.connected i) (A := A)
        ⟨y, hy, hyA⟩ ⟨x, hx, hxA⟩
      exact ⟨c, hc, hcA, hbd c hcA d hdA hcd⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hS.edge i j hij
    by_cases h : x ∈ A ∧ y ∈ A
    · exact ⟨⟨x, h.1⟩, hx, ⟨y, h.2⟩, hy, hxy⟩
    · have hB : x ∈ B ∧ y ∈ B := by
        by_cases hxA : x ∈ A
        · have hyA : y ∉ A := fun h' => h ⟨hxA, h'⟩
          exact ⟨hbd x hxA y hyA hxy, hcov y hyA⟩
        · refine ⟨hcov x hxA, ?_⟩
          by_cases hyA : y ∈ A
          · exact hbd y hyA x hxA hxy.symm
          · exact hcov y hyA
      obtain ⟨x', hx', hxA, hxB⟩ := hmeet i ⟨x, hx, hB.1⟩
      obtain ⟨y', hy', hyA, hyB⟩ := hmeet j ⟨y, hy, hB.2⟩
      refine ⟨⟨x', hxA⟩, hx', ⟨y', hyA⟩, hy', hcl ⟨hxA, hxB⟩ ⟨hyA, hyB⟩ fun h => ?_⟩
      exact Set.disjoint_left.1 (hS.disjoint i j hij) hx' (h ▸ hy')

/-- **Clique sums.** If `V = A ∪ B`, there is no edge between `A \ B` and `B \ A`, the set `A ∩ B` is a
clique and neither `G[A]` nor `G[B]` has a `K_t` minor, then `G` has no `K_t` minor. -/
theorem noMinor_cliqueSum {A B : Set V} (hAB : A ∪ B = Set.univ)
    (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) (hcl : G.IsClique (A ∩ B))
    (hA : NoMinor t (G.induce A)) (hB : NoMinor t (G.induce B)) : NoMinor t G := by
  rintro ⟨S, hS⟩
  by_cases h1 : ∀ i, (S i ∩ A).Nonempty
  · exact not_noMinor_side hAB hsep hcl hS h1 hA
  by_cases h2 : ∀ i, (S i ∩ B).Nonempty
  · exact not_noMinor_side (by rw [Set.union_comm, hAB]) (fun b hb a ha h => hsep a ha b hb h.symm)
      (by rwa [Set.inter_comm]) hS h2 hB
  push Not at h1 h2
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have hi' : ∀ x ∈ S i, x ∈ B \ A := fun x hx => by
    have hxA : x ∉ A := fun h => (Set.eq_empty_iff_forall_notMem.1 hi) x ⟨hx, h⟩
    exact ⟨((hAB ▸ Set.mem_univ x : x ∈ A ∪ B)).resolve_left hxA, hxA⟩
  have hj' : ∀ x ∈ S j, x ∈ A \ B := fun x hx => by
    have hxB : x ∉ B := fun h => (Set.eq_empty_iff_forall_notMem.1 hj) x ⟨hx, h⟩
    exact ⟨((hAB ▸ Set.mem_univ x : x ∈ A ∪ B)).resolve_right hxB, hxB⟩
  by_cases hij : i = j
  · obtain ⟨x, hx⟩ := (Conn.nonempty (hS.connected i))
    exact (hi' x hx).2 (hj' x (hij ▸ hx)).1
  · obtain ⟨x, hx, y, hy, hxy⟩ := hS.edge i j hij
    exact hsep y (hj' y hy) x (hi' x hx) hxy.symm

/-- Graphs of pathwidth at most `t - 2` have no `K_t` minor. -/
theorem noMinor_of_pathwidthLE {V : Type*} [Fintype V] {G : SimpleGraph V} (ht : 2 ≤ t)
    (h : PathwidthLE G (t - 2)) : NoMinor t G := by
  obtain ⟨lo, hi, -, hle, hadj, hcard⟩ := h.exists_intervals
  rintro ⟨S, hS⟩
  -- the last interval that starts among the first ends
  have hne : ∀ i, ∃ x ∈ S i, ∀ y ∈ S i, hi y ≤ hi x := fun i =>
    (S i).toFinite.exists_maximalFor hi _ (Conn.nonempty (hS.connected i)) |>.imp fun x hx =>
      ⟨hx.1, fun y hy => (le_total (hi x) (hi y)).elim (fun h => hx.2 hy h) id⟩
  choose e he hemax using hne
  obtain ⟨i₀, -, hi₀⟩ := (univ : Finset (Fin t)).exists_min_image (fun i => hi (e i))
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let p := hi (e i₀)
  -- every branch set has a vertex in the bag `p`
  have key : ∀ i, ∃ x ∈ S i, lo x ≤ p ∧ p ≤ hi x := by
    intro i
    by_cases hii : i = i₀
    · exact ⟨e i₀, hii ▸ he i₀, hle _, le_rfl⟩
    by_contra! hc
    obtain ⟨x, hx, y, hy, hxy⟩ := hS.edge i i₀ hii
    have h1 : lo x ≤ p := (hadj x y hxy).trans (hemax i₀ y hy)
    have h2 : p ≤ hi (e i) := hi₀ i (mem_univ _)
    have h3 := hc x hx h1
    have h4 : ¬ lo (e i) ≤ p := fun h => absurd (hc _ (he i) h) (not_lt.2 h2)
    obtain ⟨a, ha, haA, b, hb, hbA, hab⟩ := Conn.exists_adj (hS.connected i) (A := {x | lo x ≤ p})
      ⟨x, hx, h1⟩ ⟨e i, he i, h4⟩
    have h5 := hc a ha haA
    have h6 := hadj b a hab.symm
    simp only [Set.mem_ofPred_eq] at hbA
    omega
  choose x hx hx1 using key
  have hinj : Function.Injective x := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hS.disjoint i j hne) (hx i) (hij ▸ hx j)
  have := (card_le_card_of_injOn (s := univ) (t := univ.filter fun v => lo v ≤ p ∧ p ≤ hi v) x
    (fun i _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, hx1 i⟩)) hinj.injOn).trans (hcard p)
  rw [card_univ, Fintype.card_fin] at this
  omega

end FaithfulUniversalGraphs
