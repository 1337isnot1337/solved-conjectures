import Conjectures.Erdos84CycleSets.Paths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# An edge with many short detours

A dense graph has an edge whose ends stay joined by a short path after the deletion of any small
set of other vertices. This is the last part of Section 1 of `THINNING.md`.
-/

set_option linter.style.header false

open Finset SimpleGraph

namespace Erdos84CycleSets

variable {V : Type*}

open Classical in
/-- The number of ordered adjacent pairs of vertices of `X`. -/
noncomputable def pairs (H : SimpleGraph V) (X : Finset V) : ℕ :=
  #((X ×ˢ X).filter fun p => H.Adj p.1 p.2)

open Classical in
lemma pairs_mono_of_adj {H : SimpleGraph V} {X Y : Finset V}
    (h : ∀ u v, H.Adj u v → u ∈ Y ∧ v ∈ Y) : pairs H X ≤ pairs H Y := by
  classical
  refine card_le_card fun p hp => ?_
  obtain ⟨-, h3⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨mem_product.2 (h _ _ h3), h3⟩

open Classical in
/-- Deleting one vertex. -/
lemma pairs_erase (H : SimpleGraph V) {X : Finset V} {x : V} (hx : x ∈ X) :
    pairs H X ≤ pairs H (X.erase x) + 2 * #(X.filter (H.Adj x)) := by
  have : (X ×ˢ X).filter (fun p => H.Adj p.1 p.2) ⊆
      ((X.erase x ×ˢ X.erase x).filter fun p => H.Adj p.1 p.2) ∪
        ((X.filter (H.Adj x)).image (fun y => (x, y)) ∪
          (X.filter (H.Adj x)).image (fun y => (y, x))) := by
    rintro ⟨a, b⟩ hab
    simp only [mem_filter, mem_product] at hab
    obtain ⟨⟨ha, hb⟩, h1⟩ := hab
    simp only [mem_union, mem_filter, mem_product, mem_erase, mem_image, Prod.mk.injEq]
    by_cases h2 : a = x
    · subst h2; exact .inr (.inl ⟨b, ⟨hb, h1⟩, rfl, rfl⟩)
    by_cases h3 : b = x
    · subst h3; exact .inr (.inr ⟨a, ⟨ha, h1.symm⟩, rfl, rfl⟩)
    · exact .inl ⟨⟨⟨h2, ha⟩, h3, hb⟩, h1⟩
  refine (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := X.filter (H.Adj x)) (f := fun y => (x, y))
  have h2 := card_image_le (s := X.filter (H.Adj x)) (f := fun y => (y, x))
  omega

open Classical in
/-- A graph with many edges has a nonempty part of large minimum degree. -/
lemma exists_min_degree (H : SimpleGraph V) {X : Finset V} {K : ℕ} (h : 2 * K * #X < pairs H X) :
    ∃ Y ⊆ X, Y.Nonempty ∧ ∀ y ∈ Y, K ≤ #(Y.filter (H.Adj y)) := by
  obtain ⟨Y, hY, hmax⟩ := exists_max_image X.powerset (fun Y => (pairs H Y : ℤ) - 2 * K * #Y)
    ⟨X, mem_powerset_self X⟩
  have h1 := hmax X (mem_powerset_self X)
  have h2 : (2 * K * #X : ℤ) < pairs H X := by exact_mod_cast h
  have hne : Y.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have h3 : pairs H ∅ = 0 := by simp [pairs]
    simp only [h3, card_empty] at h1
    push_cast at h1
    linarith
  refine ⟨Y, mem_powerset.1 hY, hne, fun y hy => ?_⟩
  have h3 := hmax (Y.erase y) (mem_powerset.2 ((erase_subset _ _).trans (mem_powerset.1 hY)))
  have h4 : (pairs H Y : ℤ) ≤ pairs H (Y.erase y) + 2 * #(Y.filter (H.Adj y)) := by
    exact_mod_cast pairs_erase H hy
  have h5 : (#(Y.erase y) : ℤ) = #Y - 1 := by
    have := card_erase_add_one hy
    omega
  rw [h5] at h3
  have : (K : ℤ) ≤ #(Y.filter (H.Adj y)) := by linarith
  exact_mod_cast this

/-- In a graph without short cycles a neighbour of the end of a short path that lies on the path is
the vertex before the end. -/
lemma eq_getVert_of_mem {Γ : SimpleGraph V} {k : ℕ} (hg : ∀ ℓ ∈ cycleLengths Γ, 2 * k < ℓ)
    {x y z : V} {p : Γ.Walk x y} (hp : p.IsPath) (hl : p.length + 1 ≤ 2 * k) (hz : Γ.Adj z y)
    (hzp : z ∈ p.support) : z = p.getVert (p.length - 1) := by
  classical
  have h1 : p.dropUntil z hzp = .cons hz .nil := by
    by_contra hne
    obtain ⟨w, -, -, c, hc, hcl⟩ := (hp.dropUntil hzp).exists_isCycle_length_le_add_of_ne
      (q := .cons hz .nil) (by simp [hz.ne]) hne
    have h2 := hg _ ⟨w, c, hc, rfl⟩
    have h3 := p.length_dropUntil_le_length hzp
    simp at hcl
    omega
  have h2 := congrArg Walk.length (p.take_spec hzp)
  rw [Walk.length_append, h1] at h2
  have h3 := p.getVert_length_takeUntil hzp
  rw [← h3]; congr 1
  simp at h2; omega

/-- The Moore bound in the form needed here. -/
lemma pow_le_card_of_girth {Γ : SimpleGraph V} {k K : ℕ}
    (hg : ∀ ℓ ∈ cycleLengths Γ, 2 * k < ℓ) {Y : Finset V} (hY : Y.Nonempty)
    (hdeg : ∀ y ∈ Y, ∃ N ⊆ Y, K + 1 ≤ #N ∧ ∀ z ∈ N, Γ.Adj y z) : K ^ k ≤ #Y := by
  classical
  obtain ⟨x, hx⟩ := hY
  have key : ∀ i ≤ k, ∃ E ⊆ Y, K ^ i ≤ #E ∧ ∀ y ∈ E, ∃ p : Γ.Walk x y, p.IsPath ∧ p.length = i := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨{x}, by simpa using hx, by simp, fun y hy => by
        rw [mem_singleton] at hy; subst hy; exact ⟨.nil, .nil, rfl⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨E, hEY, hE, hp⟩ := ih (by omega)
      have h1 : ∀ y, ∃ N : Finset V, y ∈ E → N ⊆ Y ∧ K ≤ #N ∧ ∀ z ∈ N, ∃ p : Γ.Walk x z,
          p.IsPath ∧ p.length = i + 1 ∧ p.penultimate = y := by
        intro y
        by_cases hy : y ∈ E
        swap
        · exact ⟨∅, fun h => absurd h hy⟩
        obtain ⟨p, hp1, hp2⟩ := hp y hy
        obtain ⟨N, hN1, hN2, hN3⟩ := hdeg y (hEY hy)
        refine ⟨N.erase (p.getVert (i - 1)), fun _ => ⟨(erase_subset _ _).trans hN1, ?_,
          fun z hz => ?_⟩⟩
        · have := pred_card_le_card_erase (s := N) (a := p.getVert (i - 1))
          omega
        · obtain ⟨hz1, hz2⟩ := mem_erase.1 hz
          have h2 := hN3 z hz2
          refine ⟨p.concat h2, ?_, by simp [hp2], by simp⟩
          refine hp1.concat (fun h3 => hz1 ?_) h2
          have := eq_getVert_of_mem hg hp1 (by omega) h2.symm h3
          rwa [hp2] at this
      choose N hN using h1
      refine ⟨E.biUnion N, biUnion_subset.2 fun y hy => (hN y hy).1, ?_, fun z hz => ?_⟩
      · rw [card_biUnion]
        · calc K ^ (i + 1) = K ^ i * K := pow_succ _ _
            _ ≤ #E * K := Nat.mul_le_mul_right _ hE
            _ = ∑ _y ∈ E, K := by rw [sum_const, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun y hy => (hN y hy).2.1
        · intro y hy y' hy' hne
          refine disjoint_left.2 fun z hz hz' => hne ?_
          obtain ⟨p, p1, p2, p3⟩ := (hN y hy).2.2 z hz
          obtain ⟨p', p1', p2', p3'⟩ := (hN y' hy').2.2 z hz'
          by_contra hyy
          obtain ⟨w, -, -, c, hc, hcl⟩ := p1.exists_isCycle_length_le_add_of_ne p1' fun h => hyy (by
            rw [← p3, ← p3', h])
          have := hg _ ⟨w, c, hc, rfl⟩
          omega
      · obtain ⟨y, hy, hz⟩ := mem_biUnion.1 hz
        obtain ⟨p, p1, p2, -⟩ := (hN y hy).2.2 z hz
        exact ⟨p, p1, p2⟩
  obtain ⟨E, h1, h2, -⟩ := key k le_rfl
  exact h2.trans (card_le_card h1)

/-- A graph without cycles of length at most `2 k` has few edges. -/
lemma pairs_le_of_girth {Γ : SimpleGraph V} {k K : ℕ}
    (hg : ∀ ℓ ∈ cycleLengths Γ, 2 * k < ℓ) {X : Finset V} (hX : #X < K ^ k) :
    pairs Γ X ≤ 2 * (K + 1) * #X := by
  classical
  by_contra! h
  obtain ⟨Y, h1, h2, h3⟩ := exists_min_degree Γ h
  have := pow_le_card_of_girth hg h2 fun y hy =>
    ⟨Y.filter (Γ.Adj y), filter_subset _ _, h3 y hy, fun z hz => (mem_filter.1 hz).2⟩
  exact absurd (this.trans (card_le_card h1)) (by omega)

variable [Fintype V]

open Classical in
/-- The number of maps to `Fin (q + 1)` that vanish on a given set. -/
lemma card_vanish (q : ℕ) (T : Finset V) :
    #(univ.filter fun ω : V → Fin (q + 1) => ∀ t ∈ T, ω t = 0) = (q + 1) ^ #(univ \ T) := by
  have h1 : (univ.filter fun ω : V → Fin (q + 1) => ∀ t ∈ T, ω t = 0) =
      Fintype.piFinset fun v => if v ∈ T then ({0} : Finset (Fin (q + 1))) else univ := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun v => ?_
    by_cases hv : v ∈ T <;> simp [hv]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ v, #(if v ∈ T then ({0} : Finset (Fin (q + 1))) else univ) =
      if v ∈ T then 1 else q + 1 := fun v => by split_ifs <;> simp
  simp_rw [h2]
  rw [← prod_sdiff (subset_univ T), prod_congr rfl (g := fun _ => q + 1), prod_const,
    prod_congr rfl (g := fun _ => 1) (s₁ := T) (s₂ := T), prod_const_one, mul_one]
  · intro v hv; simp [hv]
  · intro v hv; simp [(mem_sdiff.1 hv).2]

open Classical in
/-- At least half of the maps vanishing at two vertices are nonzero on a small set. -/
lemma card_vanish_avoid {q : ℕ} {u v : V} (huv : u ≠ v) {Z : Finset V} (hu : u ∉ Z) (hv : v ∉ Z)
    (hZ : 2 * #Z ≤ q + 1) :
    (q + 1) ^ #(univ \ {u, v}) ≤ 2 * #(univ.filter fun ω : V → Fin (q + 1) =>
      ω u = 0 ∧ ω v = 0 ∧ ∀ z ∈ Z, ω z ≠ 0) := by
  set A := univ.filter fun ω : V → Fin (q + 1) => ∀ t ∈ ({u, v} : Finset V), ω t = 0 with hA
  have h1 : #A = (q + 1) ^ #(univ \ ({u, v} : Finset V)) := card_vanish q {u, v}
  have h2 : A ⊆ (univ.filter fun ω : V → Fin (q + 1) => ω u = 0 ∧ ω v = 0 ∧ ∀ z ∈ Z, ω z ≠ 0) ∪
      Z.biUnion fun z => univ.filter fun ω : V → Fin (q + 1) => ∀ t ∈ insert z ({u, v} : Finset V), ω t = 0 := by
    intro ω hω
    have h3 := (mem_filter.1 hω).2
    by_cases h4 : ∀ z ∈ Z, ω z ≠ 0
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3 u (by simp), h3 v (by simp), h4⟩)
    · push Not at h4
      obtain ⟨z, hz, h5⟩ := h4
      refine mem_union_right _ (mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨mem_univ _, fun t ht => ?_⟩⟩)
      rcases mem_insert.1 ht with rfl | ht
      · exact h5
      · exact h3 t ht
  have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp only [sum_empty, add_zero, notMem_empty] at h3 ⊢
    omega
  set m := #(univ \ insert z₀ ({u, v} : Finset V)) with hm
  have hcard : ∀ z ∈ Z, #(univ \ insert z ({u, v} : Finset V)) + 1 = #(univ \ ({u, v} : Finset V)) := by
    intro z hz
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hu (h ▸ hz), fun h => hv (h ▸ hz)⟩)]
    have : #({u, v} : Finset V) < Fintype.card V := by
      rw [← card_univ]
      refine card_lt_card ⟨subset_univ _, fun h => ?_⟩
      have h5 := h (mem_univ z)
      simp only [mem_insert, mem_singleton] at h5
      rcases h5 with rfl | rfl <;> contradiction
    rw [card_univ]; omega
  have h4 : ∑ z ∈ Z, #(univ.filter fun ω : V → Fin (q + 1) => ∀ t ∈ insert z ({u, v} : Finset V), ω t = 0) =
      #Z * (q + 1) ^ m := by
    rw [sum_congr rfl (g := fun _ => (q + 1) ^ m), sum_const, smul_eq_mul]
    intro z hz
    rw [card_vanish]
    congr 1
    have := hcard z hz; have := hcard z₀ hz₀; omega
  rw [h4, h1, ← hcard z₀ hz₀, ← hm, pow_succ] at h3
  rw [← hcard z₀ hz₀, ← hm, pow_succ]
  have h5 : 2 * (#Z * (q + 1) ^ m) ≤ (q + 1) ^ m * (q + 1) := by
    calc 2 * (#Z * (q + 1) ^ m) = (q + 1) ^ m * (2 * #Z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hZ
  omega

/-- In a dense graph some edge has a short detour around every small set of vertices. -/
theorem exists_robust_edge (H : SimpleGraph V) {X : Finset V} {k K B : ℕ} (hB : 1 ≤ B)
    (hX : #X < K ^ k) (hden : 16 * B * (K + 1) * #X < pairs H X) :
    ∃ u ∈ X, ∃ v ∈ X, H.Adj u v ∧ ∀ Z : Finset V, u ∉ Z → v ∉ Z → #Z < B →
      ∃ ℓ, 2 ≤ ℓ ∧ ℓ < 2 * k ∧ PathIn H {x | x ∈ X ∧ x ∉ Z} u v ℓ := by
  classical
  by_contra! hcon
  have h1 : ∀ u v, ∃ Z : Finset V, u ∈ X → v ∈ X → H.Adj u v → u ∉ Z ∧ v ∉ Z ∧ #Z < B ∧
      ∀ ℓ, 2 ≤ ℓ → ℓ < 2 * k → ¬ PathIn H {x | x ∈ X ∧ x ∉ Z} u v ℓ := by
    intro u v
    by_cases h : u ∈ X ∧ v ∈ X ∧ H.Adj u v
    · obtain ⟨Z, hZ⟩ := hcon u h.1 v h.2.1 h.2.2
      exact ⟨Z, fun _ _ _ => hZ⟩
    · exact ⟨∅, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose Z hZ using h1
  obtain ⟨q, hq⟩ : ∃ q, q + 1 = 4 * B := ⟨4 * B - 1, by omega⟩
  let T : (V → Fin (q + 1)) → Finset V := fun ω => X.filter fun x => ω x = 0
  let Γ : (V → Fin (q + 1)) → SimpleGraph V := fun ω =>
    { Adj := fun u v => H.Adj u v ∧ u ∈ T ω ∧ v ∈ T ω ∧ (∀ z ∈ Z u v ∪ Z v u, ω z ≠ 0)
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [union_comm]; exact h.2.2.2⟩⟩
      loopless := ⟨fun u h => h.1.ne rfl⟩ }
  have hΓH : ∀ ω, Γ ω ≤ H := fun ω u v h => h.1
  have hΓT : ∀ ω u v, (Γ ω).Adj u v → u ∈ T ω ∧ v ∈ T ω := fun ω u v h => ⟨h.2.1, h.2.2.1⟩
  have hgirth : ∀ ω, ∀ ℓ ∈ cycleLengths (Γ ω), 2 * k < ℓ := by
    rintro ω ℓ ⟨v, p, hp, rfl⟩
    by_contra! hle
    have h3 := hp.three_le_length
    cases p with
    | nil => simp at h3
    | @cons _ u _ hvu p =>
      obtain ⟨hp1, -⟩ := (Walk.cons_isCycle_iff p hvu).1 hp
      rw [Walk.length_cons] at h3 hle
      obtain ⟨e1, e2, e3, e4⟩ := hvu
      have h5 : ∀ x ∈ p.support, x ∈ T ω := by
        intro x hx
        by_cases hxv : x = v
        · exact hxv ▸ e2
        · exact ((p.dropUntil x hx).adj_snd (Walk.not_nil_of_ne hxv)).2.1
      refine (hZ u v (mem_filter.1 e3).1 (mem_filter.1 e2).1 e1.symm).2.2.2 p.length (by omega)
        (by omega) (PathIn.mono_graph ⟨p, hp1, rfl, fun x hx => ?_⟩ (hΓH ω))
      have h6 := mem_filter.1 (h5 x hx)
      exact ⟨h6.1, fun h7 => e4 x (mem_union_right _ h7) h6.2⟩
  -- the average number of edges
  have hup : ∀ ω, pairs (Γ ω) X ≤ 2 * (K + 1) * #(T ω) := by
    intro ω
    have h2 := pairs_le_of_girth (hgirth ω) (X := T ω) ((card_le_card (filter_subset _ _)).trans_lt hX)
    exact (pairs_mono_of_adj fun u v h => hΓT ω u v h).trans h2
  have hsum := sum_le_sum (s := univ) fun ω _ => hup ω
  set E := (X ×ˢ X).filter fun p => H.Adj p.1 p.2 with hE
  have hEc : #E = pairs H X := rfl
  have hlow : ∀ p ∈ E, (q + 1) ^ #(univ \ ({p.1, p.2} : Finset V)) ≤
      2 * #(univ.filter fun ω => (Γ ω).Adj p.1 p.2) := by
    intro p hp
    obtain ⟨h2, h3⟩ := mem_filter.1 hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 h2
    have z1 := hZ _ _ hp1 hp2 h3
    have z2 := hZ _ _ hp2 hp1 h3.symm
    refine (card_vanish_avoid (Z := Z p.1 p.2 ∪ Z p.2 p.1) h3.ne (by simp [z1.1, z2.2.1])
      (by simp [z1.2.1, z2.1]) ?_).trans (Nat.mul_le_mul_left _ (card_le_card fun ω hω => ?_))
    · have := card_union_le (Z p.1 p.2) (Z p.2 p.1)
      have := z1.2.2.1; have := z2.2.2.1
      omega
    · obtain ⟨-, h4, h5, h6⟩ := mem_filter.1 hω
      exact mem_filter.2 ⟨mem_univ _, h3, mem_filter.2 ⟨hp1, h4⟩, mem_filter.2 ⟨hp2, h5⟩, h6⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N + 2 := by
    have : 0 < #E := by rw [hEc]; omega
    obtain ⟨p, hp⟩ := card_pos.1 this
    have h3 := (mem_filter.1 hp).2.ne
    have := card_le_univ ({p.1, p.2} : Finset V)
    rw [card_pair h3] at this
    exact ⟨Fintype.card V - 2, by omega⟩
  have hL : #E * (q + 1) ^ N ≤ 2 * ∑ ω, pairs (Γ ω) X := by
    have h2 : ∑ ω, pairs (Γ ω) X = ∑ p ∈ X ×ˢ X, #(univ.filter fun ω => (Γ ω).Adj p.1 p.2) := by
      simp_rw [pairs, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun ω _ => ?_
      congr
    rw [h2, mul_sum]
    calc #E * (q + 1) ^ N = ∑ _p ∈ E, (q + 1) ^ N := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ E, 2 * #(univ.filter fun ω => (Γ ω).Adj p.1 p.2) := by
          refine sum_le_sum fun p hp => ?_
          refine le_trans (le_of_eq ?_) (hlow p hp)
          rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair (mem_filter.1 hp).2.ne, hN]
          rfl
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hR : ∑ ω, #(T ω) = #X * (q + 1) ^ (N + 1) := by
    simp_rw [T, card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    rw [sum_congr rfl (g := fun _ => (q + 1) ^ (N + 1)), sum_const, smul_eq_mul]
    intro x _
    have h2 := card_vanish q ({x} : Finset V)
    simp only [mem_singleton, forall_eq] at h2
    rw [h2, card_sdiff_of_subset (subset_univ _), card_univ, card_singleton, hN]
    rfl
  rw [← mul_sum, hR] at hsum
  have h3 : #E * (q + 1) ^ N ≤ 16 * B * (K + 1) * #X * (q + 1) ^ N := by
    calc _ ≤ 2 * (2 * (K + 1) * (#X * (q + 1) ^ (N + 1))) := hL.trans (Nat.mul_le_mul_left _ hsum)
      _ = 4 * (K + 1) * #X * (q + 1) * (q + 1) ^ N := by rw [pow_succ]; ring
      _ = _ := by rw [hq]; ring
  have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
  omega

end Erdos84CycleSets
