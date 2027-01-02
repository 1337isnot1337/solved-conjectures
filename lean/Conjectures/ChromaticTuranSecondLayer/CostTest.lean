import Conjectures.ChromaticTuranSecondLayer.Structure
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-!
# The finite cost test

A base is a fixed graph with a distinguished `r`-clique. The vertices that may be added without cost
are sorted by their neighborhoods in the base. One auxiliary graph with a vertex for every allowed
type decides by its chromatic number whether some finite admissible graph extends the base without
further cost. Hence both minimum costs are determined by finitely many bases.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

section Extend

variable {A ι : Type*}

/-- Add to `B` the vertices `i : ι` with neighborhood `N i` in the base and adjacency `E` among
themselves. -/
def extend (B : SimpleGraph A) (N : ι → Finset A) (E : SimpleGraph ι) : SimpleGraph (A ⊕ ι) where
  Adj
    | .inl a, .inl b => B.Adj a b
    | .inl a, .inr i => a ∈ N i
    | .inr i, .inl a => a ∈ N i
    | .inr i, .inr j => E.Adj i j
  symm := ⟨by rintro (a | i) (b | j) h; exacts [B.adj_symm h, h, h, E.adj_symm h]⟩
  loopless := ⟨by rintro (a | i) h; exacts [B.loopless.irrefl a h, E.loopless.irrefl i h]⟩

variable {B : SimpleGraph A} {N : ι → Finset A} {E : SimpleGraph ι}

@[simp] lemma extend_ll (a b : A) : (extend B N E).Adj (.inl a) (.inl b) ↔ B.Adj a b := Iff.rfl
@[simp] lemma extend_lr (a : A) (i : ι) : (extend B N E).Adj (.inl a) (.inr i) ↔ a ∈ N i := Iff.rfl
@[simp] lemma extend_rl (a : A) (i : ι) : (extend B N E).Adj (.inr i) (.inl a) ↔ a ∈ N i := Iff.rfl
@[simp] lemma extend_rr (i j : ι) : (extend B N E).Adj (.inr i) (.inr j) ↔ E.Adj i j := Iff.rfl

lemma isNClique_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ} {S : Finset V}
    (hS : G.IsNClique n S) (f : V → W) (h : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → H.Adj (f u) (f v)) :
    H.IsNClique n (S.image f) := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact h u hu v hv (hS.1 hu hv fun h => hab (by rw [h]))
  · rw [card_image_of_injOn, hS.2]
    intro u hu v hv huv
    by_contra hne
    exact (h u hu v hv (hS.1 hu hv hne)).ne huv

/-- The base with one new vertex of neighborhood `N`. -/
def addOne (B : SimpleGraph A) (N : Finset A) : SimpleGraph (A ⊕ Unit) := extend B (fun _ => N) ⊥

/-- The base with two adjacent new vertices of neighborhoods `N` and `N'`. -/
def addTwo (B : SimpleGraph A) (N N' : Finset A) : SimpleGraph (A ⊕ Bool) :=
  extend B (fun b => if b then N else N') ⊤

lemma addTwo_comm {N N' : Finset A} {n : ℕ} (h : (addTwo B N N').CliqueFree n) :
    (addTwo B N' N).CliqueFree n := by
  refine cliqueFree_of_hom (⟨Sum.map id not, ?_⟩ : addTwo B N' N →g addTwo B N N') h
  rintro (a | b) (a' | b') h
  · exact h
  · cases b' <;> simpa [addTwo] using h
  · cases b <;> simpa [addTwo] using h
  · simpa [addTwo] using h

/-- When the new vertices span no triangle, the tests on one and on two new vertices suffice. -/
theorem extend_cliqueFree {n : ℕ} (hB : B.CliqueFree n) (h1 : ∀ i, (addOne B (N i)).CliqueFree n)
    (h2 : ∀ i j, E.Adj i j → (addTwo B (N i) (N j)).CliqueFree n) (hE : E.CliqueFree 3) :
    (extend B N E).CliqueFree n := by
  intro S hS
  let T : Finset ι := S.toRight
  have hmem : ∀ i, i ∈ T ↔ Sum.inr i ∈ S := fun i => mem_toRight
  have hT : E.IsClique (T : Set ι) := fun i hi j hj hij => by
    have := hS.1 ((hmem i).1 hi) ((hmem j).1 hj) fun h => hij (Sum.inr_injective h)
    exact this
  have hcard : #T ≤ 2 := by
    by_contra hcon
    obtain ⟨T', hT', h3⟩ := exists_subset_card_eq (show 3 ≤ #T by omega)
    exact hE T' ⟨hT.subset (by exact_mod_cast hT'), h3⟩
  rcases Nat.lt_or_ge 1 #T with h3 | h3
  · obtain ⟨i, j, hij, hTe⟩ := card_eq_two.1 (show #T = 2 by omega)
    have hadj : E.Adj i j := hT (by simp [hTe]) (by simp [hTe]) hij
    have hin : ∀ k, Sum.inr k ∈ S → k = i ∨ k = j := fun k hk => by
      have := (hmem k).2 hk; rw [hTe] at this; simpa using this
    refine h2 i j hadj _ (isNClique_image hS (Sum.map id fun k => decide (k = i)) ?_)
    rintro (a | k) hu (a' | k') hv h
    · exact h
    · rcases hin k' hv with rfl | rfl
      · simpa [addTwo] using h
      · simpa [addTwo, hij.symm] using h
    · rcases hin k hu with rfl | rfl
      · simpa [addTwo] using h
      · simpa [addTwo, hij.symm] using h
    · rcases hin k hu with rfl | rfl <;> rcases hin k' hv with rfl | rfl
      · exact absurd h (SimpleGraph.irrefl _)
      · simp [addTwo, hij.symm]
      · simp [addTwo, hij.symm]
      · exact absurd h (SimpleGraph.irrefl _)
  · by_cases h4 : ∃ i, i ∈ T
    · obtain ⟨i, hi⟩ := h4
      have hin : ∀ k, Sum.inr k ∈ S → k = i := fun k hk =>
        card_le_one.1 h3 _ ((hmem k).2 hk) _ hi
      refine h1 i _ (isNClique_image hS (Sum.map id fun _ => ()) ?_)
      rintro (a | k) hu (a' | k') hv h
      · exact h
      · rw [hin k' hv] at h; exact h
      · rw [hin k hu] at h; exact h
      · rw [hin k hu, hin k' hv] at h; exact absurd h (SimpleGraph.irrefl _)
    · have hin : ∀ k, Sum.inr k ∉ S := fun k hk => h4 ⟨k, (hmem k).2 hk⟩
      by_cases hA : Nonempty A
      · refine hB _ (isNClique_image hS (Sum.elim id fun _ => Classical.arbitrary A) ?_)
        rintro (a | k) hu (a' | k') hv h
        · exact h
        · exact absurd hv (hin k')
        · exact absurd hu (hin k)
        · exact absurd hu (hin k)
      · have h5 : S = ∅ := by
          refine eq_empty_of_forall_notMem ?_
          rintro (a | k) hu
          · exact hA ⟨a⟩
          · exact hin k hu
        have h6 := hS.2
        rw [h5, card_empty] at h6
        subst h6
        exact hB ∅ ⟨by simp, rfl⟩

end Extend

section Test

variable {A : Type} [Fintype A] {r s : ℕ}

/-- A set of base vertices is an allowed type: it meets the distinguished clique in exactly `r - 1`
vertices, and one new vertex with this neighborhood creates no clique of order `r + 1`. -/
def IsType (B : SimpleGraph A) (c : Fin r → A) (N : Finset A) : Prop :=
  #(univ.filter fun i => c i ∈ N) = r - 1 ∧ (addOne B N).CliqueFree (r + 1)

/-- Two distinct types are adjacent when two adjacent new vertices of these types create no clique
of order `r + 1`. -/
def typeGraph (B : SimpleGraph A) (c : Fin r → A) : SimpleGraph {N : Finset A // IsType B c N} where
  Adj N N' := N ≠ N' ∧ (addTwo B N.1 N'.1).CliqueFree (r + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, addTwo_comm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The auxiliary graph of the cost test: the base with one vertex of every allowed type. -/
def testGraph (B : SimpleGraph A) (c : Fin r → A) : SimpleGraph (A ⊕ {N : Finset A // IsType B c N}) :=
  extend B Subtype.val (typeGraph B c)

/-- If the base has no clique of order `r + 1` and its auxiliary graph needs at least `s` colors, then
the base extends to a finite admissible graph whose further vertices all see exactly `r - 1` members of
the distinguished clique. The proof blows up the auxiliary graph along a triangle-free graph of large
chromatic number. -/
theorem exists_extension (B : SimpleGraph A) (c : Fin r → A) (hB : B.CliqueFree (r + 1))
    (hs : (s : ℕ∞) ≤ (testGraph B c).chromaticNumber) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (φ : B ↪g G), Admissible r s G ∧
      ∀ v, v ∉ Set.range φ → kdeg G (fun i => φ (c i)) v = r - 1 := by
  let T := {N : Finset A // IsType B c N}
  obtain ⟨M, hM, hM2⟩ := Erdos1011Mycielskian.exists_witness (Fintype.card (T → Fin (s - 1)) + 1)
  let E : SimpleGraph (T × Fin (2 ^ (Fintype.card (T → Fin (s - 1)) + 1) - 1)) :=
    { Adj := fun x y => (typeGraph B c).Adj x.1 y.1 ∧ M.Adj x.2 y.2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2.ne rfl⟩ }
  let G := extend B (fun x : T × Fin (2 ^ (Fintype.card (T → Fin (s - 1)) + 1) - 1) => x.1.1) E
  refine ⟨_, inferInstance, G, ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · refine extend_cliqueFree hB (fun x => x.1.2.2) (fun x y h => h.1.2) ?_
    exact cliqueFree_of_hom (⟨Prod.snd, fun h => h.2⟩ : E →g M) hM
  · by_contra hcon
    have hs0 : s ≠ 0 := by rintro rfl; exact hcon (by simp)
    have hcol : G.Colorable (s - 1) := by
      have h1 : G.chromaticNumber < s := not_le.1 hcon
      refine SimpleGraph.chromaticNumber_le_iff_colorable.1 ?_
      have h2 : ((s - 1 : ℕ) : ℕ∞) + 1 = s := by exact_mod_cast (show s - 1 + 1 = s by omega)
      rw [← h2] at h1
      exact ENat.lt_natCast_add_one_iff.1 h1
    obtain ⟨C⟩ := hcol
    -- two adjacent vertices with the same colors on all types
    obtain ⟨x, y, hxy, he⟩ : ∃ x y, M.Adj x y ∧ ∀ N : T, C (.inr (N, x)) = C (.inr (N, y)) := by
      by_contra hno
      push Not at hno
      have h1 : M.Colorable (Fintype.card (T → Fin (s - 1))) :=
        SimpleGraph.Coloring.colorable (SimpleGraph.Coloring.mk (fun x N => C (.inr (N, x)))
          fun {x y} hxy h => by
            obtain ⟨N, hN⟩ := hno x y hxy
            exact hN (congrFun h N))
      have h2 := hM2.trans h1.chromaticNumber_le
      have h3 : Fintype.card (T → Fin (s - 1)) + 1 ≤ Fintype.card (T → Fin (s - 1)) := by exact_mod_cast h2
      omega
    have h1 : (testGraph B c).Colorable (s - 1) := by
      have h3 := SimpleGraph.Coloring.colorable (SimpleGraph.Coloring.mk (G := testGraph B c)
        (Sum.elim (fun a => C (.inl a)) fun N => C (.inr (N, x))) (by
          rintro (a | N) (a' | N') h
          · exact C.valid (v := .inl a) (w := .inl a') h
          · exact C.valid (v := .inl a) (w := .inr (N', x)) h
          · exact C.valid (v := .inr (N, x)) (w := .inl a') h
          · change C _ ≠ C _
            rw [he N']
            exact C.valid (v := .inr (N, x)) (w := .inr (N', y)) ⟨h, hxy⟩))
      simpa using h3
    have h2 := hs.trans h1.chromaticNumber_le
    have h3 : s ≤ s - 1 := by exact_mod_cast h2
    omega
  · rintro (a | ⟨N, x⟩) hv
    · exact absurd ⟨a, rfl⟩ hv
    · refine Eq.trans ?_ N.2.1
      unfold kdeg
      congr!

/-- An admissible extension without further cost maps to the auxiliary graph. -/
theorem le_test_of_extension {B : SimpleGraph A} {c : Fin r → A} {V : Type} [Fintype V]
    {G : SimpleGraph V} (φ : B ↪g G) (hG : Admissible r s G) (hc : IsFrame B c)
    (h : ∀ v, v ∉ Set.range φ → kdeg G (fun i => φ (c i)) v = r - 1) :
    (s : ℕ∞) ≤ (testGraph B c).chromaticNumber := by
  let N : V → Finset A := fun v => univ.filter fun a => G.Adj v (φ a)
  have hN : ∀ v a, a ∈ N v ↔ G.Adj v (φ a) := fun v a => by simp [N]
  have htype : ∀ v, v ∉ Set.range φ → IsType B c (N v) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [← h v hv, kdeg]; simp only [hN]
    · refine cliqueFree_of_hom (⟨Sum.elim φ fun _ => v, ?_⟩ : addOne B (N v) →g G) hG.1
      rintro (a | u) (b | u') h
      · exact φ.map_adj_iff.2 h
      · exact ((hN v a).1 h).symm
      · exact (hN v b).1 h
      · exact absurd h id
  have htwo : ∀ u v, G.Adj u v → (addTwo B (N u) (N v)).CliqueFree (r + 1) := by
    intro u v huv
    refine cliqueFree_of_hom (⟨Sum.elim φ fun b => if b then u else v, ?_⟩ : addTwo B (N u) (N v) →g G) hG.1
    rintro (a | b) (a' | b') h
    · exact φ.map_adj_iff.2 h
    · cases b'
      · exact ((hN v a).1 h).symm
      · exact ((hN u a).1 h).symm
    · cases b
      · exact (hN v a').1 h
      · exact (hN u a').1 h
    · cases b <;> cases b'
      · exact absurd h (SimpleGraph.irrefl _)
      · exact huv.symm
      · exact huv
      · exact absurd h (SimpleGraph.irrefl _)
  -- adjacent vertices have distinct types
  have hne : ∀ u v, u ∉ Set.range φ → G.Adj u v → N u ≠ N v := by
    intro u v hu huv he
    have h1 := h u hu
    have hφ : IsFrame G fun i => φ (c i) := fun i j hij => φ.map_adj_iff.2 (hc i j hij)
    have h2 := (hφ.isNClique (univ.filter fun i => G.Adj u (φ (c i)))).insert (a := v) fun b hb => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
      have h3 := (mem_filter.1 hi).2
      rw [← hN, he, hN] at h3; exact h3
    have h3 := h2.insert (a := u) fun b hb => by
      rcases mem_insert.1 hb with rfl | hb
      · exact huv
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
        exact (mem_filter.1 hi).2
    rw [kdeg] at h1
    rw [h1] at h3
    exact hG.1.mono (by omega) _ h3
  have hex : ∀ v, v ∈ Set.range φ → ∃ a, φ a = v := fun v hv => hv
  let f : V → A ⊕ {N : Finset A // IsType B c N} := fun v =>
    if hv : v ∈ Set.range φ then .inl (hex v hv).choose else .inr ⟨N v, htype v hv⟩
  refine hG.2.trans (SimpleGraph.chromaticNumber_mono_of_hom (⟨f, ?_⟩ : G →g testGraph B c))
  intro u v huv
  simp only [f]
  split_ifs with hu hv hv
  · change B.Adj _ _
    rw [← φ.map_adj_iff, (hex u hu).choose_spec, (hex v hv).choose_spec]; exact huv
  · change _ ∈ N v
    rw [hN, (hex u hu).choose_spec]; exact huv.symm
  · change _ ∈ N u
    rw [hN, (hex v hv).choose_spec]; exact huv
  · exact ⟨fun h => hne u v hu huv (congrArg Subtype.val h), htwo u v huv⟩

/-- **The finite cost test.** A base extends to a finite admissible graph whose further vertices
have no cost exactly when its auxiliary graph needs at least `s` colors. -/
theorem cost_test {B : SimpleGraph A} {c : Fin r → A} (hB : B.CliqueFree (r + 1)) (hc : IsFrame B c) :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (φ : B ↪g G), Admissible r s G ∧
      ∀ v, v ∉ Set.range φ → kdeg G (fun i => φ (c i)) v = r - 1) ↔
      (s : ℕ∞) ≤ (testGraph B c).chromaticNumber :=
  ⟨fun ⟨_, _, _, φ, hG, h⟩ => le_test_of_extension φ hG hc h, exists_extension B c hB⟩

end Test

section Costs

variable {r s : ℕ}

/-- The extension preserves every sum of charges that vanish at `r - 1`. -/
lemma sum_charge_extension {A V : Type} [Fintype A] [Fintype V] {B : SimpleGraph A} {G : SimpleGraph V}
    (φ : B ↪g G) (c : Fin r → A) (h : ∀ v, v ∉ Set.range φ → kdeg G (fun i => φ (c i)) v = r - 1)
    (q : ℕ → ℕ) (hq : q (r - 1) = 0) :
    ∑ v, q (kdeg G (fun i => φ (c i)) v) = ∑ a, q (kdeg B c a) := by
  have h1 : ∑ a, q (kdeg B c a) = ∑ v ∈ univ.map φ.toEmbedding, q (kdeg G (fun i => φ (c i)) v) := by
    rw [sum_map]
    refine sum_congr rfl fun a _ => ?_
    congr 1
    unfold kdeg
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact (φ.map_adj_iff).symm
  rw [h1]
  refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
  rw [h v fun ⟨a, ha⟩ => hv (mem_map.2 ⟨a, mem_univ _, ha⟩), hq]

/-- The finite test for a cost given by a charge that vanishes at `r - 1` and is positive below. -/
theorem charge_test (q : ℕ → ℕ) (hq : q (r - 1) = 0) (hq' : ∀ k, k < r - 1 → 0 < q k) (L : ℕ) :
    (∃ (C : Type) (_ : Fintype C) (H : SimpleGraph C) (c : Fin r → C),
      Admissible r s H ∧ IsFrame H c ∧ ∑ v, q (kdeg H c v) = L) ↔
    ∃ m ≤ r + L, ∃ (B : SimpleGraph (Fin m)) (c : Fin r → Fin m), B.CliqueFree (r + 1) ∧ IsFrame B c ∧
      ∑ v, q (kdeg B c v) = L ∧ (s : ℕ∞) ≤ (testGraph B c).chromaticNumber := by
  constructor
  · rintro ⟨C, _, H, c, hH, hc, hL⟩
    obtain ⟨F, rfl⟩ := exists_frame hH.1 hc
    let S : Finset C := univ.image F.c ∪ F.exc
    have hcS : ∀ i, F.c i ∈ S := fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    let e : S ≃ Fin #S := S.equivFin
    let B : SimpleGraph (Fin #S) := H.comap fun x => (e.symm x : C)
    let φ : B ↪g H := ⟨⟨fun x => (e.symm x : C), Subtype.val_injective.comp e.symm.injective⟩, Iff.rfl⟩
    let c' : Fin r → Fin #S := fun i => e ⟨F.c i, hcS i⟩
    have hφ : (fun i => φ (c' i)) = F.c := by
      funext i
      change ((e.symm (e _) : S) : C) = _
      rw [Equiv.symm_apply_apply]
    have hc' : IsFrame B c' := fun i j hij => by
      have h1 := F.frame i j hij
      rw [← hφ] at h1
      exact φ.map_adj_iff.1 h1
    have h1 : ∀ v, v ∉ Set.range φ → kdeg H (fun i => φ (c' i)) v = r - 1 := by
      intro v hv
      rw [hφ]
      refine F.kdeg_regular fun h => hv ⟨e ⟨v, mem_union_right _ h⟩, ?_⟩
      change ((e.symm (e _) : S) : C) = _
      rw [Equiv.symm_apply_apply]
    have h2 := sum_charge_extension φ c' h1 q hq
    rw [hφ, hL] at h2
    refine ⟨#S, ?_, B, c', cliqueFree_of_hom φ.toHom hH.1, hc', h2.symm,
      le_test_of_extension φ hH hc' h1⟩
    refine (card_union_le _ _).trans (add_le_add (card_image_le.trans (by simp)) ?_)
    rw [← hL, card_eq_sum_ones]
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (subset_univ _))
    have := F.kdeg_exc hv
    exact hq' _ (by omega)
  · rintro ⟨m, -, B, c, hB, hc, hL, hs⟩
    obtain ⟨V, _, G, φ, hG, h⟩ := exists_extension B c hB hs
    exact ⟨V, inferInstance, G, fun i => φ (c i), hG, fun i j hij => φ.map_adj_iff.2 (hc i j hij),
      (sum_charge_extension φ c h q hq).trans hL⟩

/-- **The linear costs are decided by finitely many bases.** -/
theorem isCostL_iff (r s L : ℕ) : IsCostL r s L ↔
    ∃ m ≤ r + L, ∃ (B : SimpleGraph (Fin m)) (c : Fin r → Fin m), B.CliqueFree (r + 1) ∧ IsFrame B c ∧
      costL B c = L ∧ (s : ℕ∞) ≤ (testGraph B c).chromaticNumber :=
  charge_test (fun k => r - 1 - k) (by simp) (fun k hk => by omega) L

/-- **The quadratic costs are decided by finitely many bases.** -/
theorem isCostW_iff (r s w : ℕ) : IsCostW r s w ↔
    ∃ m ≤ r + w, ∃ (B : SimpleGraph (Fin m)) (c : Fin r → Fin m), B.CliqueFree (r + 1) ∧ IsFrame B c ∧
      costW B c = w ∧ (s : ℕ∞) ≤ (testGraph B c).chromaticNumber :=
  charge_test (fun k => (r - 1) ^ 2 - k ^ 2) (by simp)
    (fun k hk => Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hk (by norm_num))) w

end Costs

end ChromaticTuranSecondLayer
