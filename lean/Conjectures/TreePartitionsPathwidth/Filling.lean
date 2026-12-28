import Conjectures.TreePartitionsPathwidth.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Rooted trees with partitions, and how they are joined along a path

A rooted tree is given by a parent function `par` on a finite type and a height function that
decreases from a node to its parent.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical

/-- The graph of a parent function with root `r`. -/
def parentGraph {X : Type*} (r : X) (par : X → X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ((x ≠ r ∧ y = par x) ∨ (y ≠ r ∧ x = par y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma parentGraph_isTree {X : Type*} [Fintype X] (r : X) (par : X → X) (ht : X → ℕ)
    (h : ∀ x, x ≠ r → ht (par x) < ht x) : (parentGraph r par).IsTree := by
  have hreach : ∀ n x, ht x ≤ n → (parentGraph r par).Reachable x r := by
    intro n
    induction n with
    | zero =>
      intro x hx
      by_cases hr : x = r
      · rw [hr]
      · have := h x hr; omega
    | succ n ih =>
      intro x hx
      by_cases hr : x = r
      · rw [hr]
      · have h1 := h x hr
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih (par x) (by omega))
        exact ⟨fun he => by rw [← he] at h1; omega, Or.inl ⟨hr, rfl⟩⟩
  have hconn : (parentGraph r par).Connected :=
    { preconnected := fun x y => (hreach _ x le_rfl).trans (hreach _ y le_rfl).symm
      nonempty := ⟨r⟩ }
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  have hsub : (parentGraph r par).edgeSet ⊆ ((univ.erase r).image fun x => s(x, par x) :
      Finset (Sym2 X)) := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro hxy
      rw [SimpleGraph.mem_edgeSet] at hxy
      simp only [coe_image, Set.mem_image, mem_coe, mem_erase, mem_univ, and_true]
      rcases hxy.2 with h1 | h1
      · exact ⟨x, h1.1, by rw [h1.2]⟩
      · exact ⟨y, h1.1, by rw [h1.2, Sym2.eq_swap]⟩
  have h1 : Nat.card (parentGraph r par).edgeSet ≤ (univ.erase r).card := by
    refine (Nat.card_mono (Finset.finite_toSet _) hsub).trans ?_
    rw [Nat.card_eq_card_toFinset, Finset.toFinset_coe]
    exact card_image_le
  rw [card_erase_of_mem (mem_univ _), card_univ] at h1
  rw [Nat.card_eq_fintype_card (α := X)]
  have : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨r⟩
  omega

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- There is a rooted tree of pathwidth at most `n` with a partition of `G[S]` into bags of at most
`M` vertices such that all vertices of `S ∩ N₀` are in the bag of the root. -/
def Filled (S N₀ : Finset V) (M n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (r : X) (par : X → X) (ht lo hi : X → ℕ) (f : V → X),
    (∀ x, x ≠ r → ht (par x) < ht x) ∧ (∀ x, lo x ≤ hi x) ∧
    (∀ x, x ≠ r → lo x ≤ hi (par x) ∧ lo (par x) ≤ hi x) ∧
    (∀ p, (univ.filter fun x => lo x ≤ p ∧ p ≤ hi x).card ≤ n + 1) ∧
    (∀ x, (S.filter fun v => f v = x).card ≤ M) ∧
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u = f v ∨ (f u ≠ r ∧ f v = par (f u)) ∨
      (f v ≠ r ∧ f u = par (f v))) ∧
    ∀ v ∈ S, v ∈ N₀ → f v = r

variable {G}

omit [Fintype V] in
lemma filled_empty (N₀ : Finset V) (M n : ℕ) : Filled G ∅ N₀ M n :=
  ⟨Unit, inferInstance, (), id, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => (), by simp, by simp,
    by simp, fun p => (card_le_univ _).trans (by simp), by simp, by simp, by simp⟩

/-- A filling of all vertices is a tree-partition. -/
lemma Filled.exists_treePartition {N₀ : Finset V} {M n : ℕ} (h : Filled G univ N₀ M n) :
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q),
      IsTreePartition G T f ∧ PathwidthLE T n ∧ WidthLE f M := by
  obtain ⟨X, _, r, par, ht, lo, hi, f, h1, h2, h3, h4, h5, h6, -⟩ := h
  have hP : IsTreePartition G (parentGraph r par) f := by
    refine ⟨parentGraph_isTree r par ht h1, fun u v huv => ?_⟩
    by_cases he : f u = f v
    · exact Or.inl he
    · exact Or.inr ⟨he, (h6 u (mem_univ _) v (mem_univ _) huv).resolve_left he⟩
  have hw : PathwidthLE (parentGraph r par) n := by
    refine pathwidthLE_of_intervals lo hi h2 (fun u v huv => ?_) h4
    rcases huv.2 with h | h
    · rw [h.2]; exact (h3 u h.1).1
    · rw [h.2]; exact (h3 v h.1).2
  refine ⟨_, _, _, hP.comap_equiv (Fintype.equivFin X), ?_, WidthLE.comp_equiv h5 _⟩
  exact hw.of_injective (Fintype.equivFin X).symm (Equiv.injective _) fun u v h => h

/-- Fillings of the sets `{v ∈ S | κ v = some c}` are attached to a path with `h` nodes. The filling
with index `c` is attached to the node `lev c`, and a vertex `v` with `κ v = none` is put into the
bag of the node `lvl v`. The pathwidth increases by at most one. -/
lemma glue {ι : Type} [Fintype ι] {S N₀ : Finset V} {M n h : ℕ} (κ : V → Option ι) (lvl : V → ℕ)
    (lev : ι → ℕ) (hh : 0 < h) (hlev : ∀ c, lev c < h) (hlvl : ∀ v ∈ S, lvl v < h)
    (hbag : ∀ i, (S.filter fun v => κ v = none ∧ lvl v = i).card ≤ M)
    (hedge : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → κ u = none → κ v = none → lvl u ≤ lvl v + 1)
    (hcross : ∀ u ∈ S, ∀ v ∈ S, ∀ c, G.Adj u v → κ u = some c → κ v = none → lvl v = lev c)
    (hcc : ∀ u ∈ S, ∀ v ∈ S, ∀ c c', G.Adj u v → κ u = some c → κ v = some c' → c = c')
    (hfill : ∀ c, Filled G (S.filter fun v => κ v = some c)
      (univ.filter fun v => ∃ u ∈ S, κ u = none ∧ G.Adj u v) M n)
    (hN : ∀ v ∈ S, v ∈ N₀ → κ v = none ∧ lvl v = 0) : Filled G S N₀ M (n + 1) := by
  choose X hX r par ht lo hi f h1 h2 h3 h4 h5 h6 h7 using hfill
  -- positions of the trees
  let N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let L := (univ.sup fun c => univ.sup (hi c)) + 2
  have hL : ∀ c x, hi c x + 2 ≤ L := fun c x => by
    have h1 : hi c x ≤ univ.sup (hi c) := le_sup (mem_univ x)
    have h2 := le_sup (f := fun c => univ.sup (hi c)) (mem_univ c)
    omega
  have he : ∀ c, (e c : ℕ) * L + L ≤ N * L := fun c => by
    have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (e c).2)
    rwa [Nat.succ_mul] at this
  let D := N * L + 1
  have hD : ∀ a, (a + 1) * D = a * D + N * L + 1 := fun a => by
    rw [Nat.succ_mul, Nat.add_assoc]
  let off : ι → ℕ := fun c => lev c * D + e c * L + 1
  have hoff : ∀ c, off c = lev c * D + e c * L + 1 := fun _ => rfl
  clear_value D
  let P : Fin h ⊕ (Σ c, X c) → Fin h ⊕ (Σ c, X c) := fun y => match y with
    | .inl i => .inl ⟨i - 1, by omega⟩
    | .inr ⟨c, x⟩ => if x = r c then .inl ⟨lev c, hlev c⟩ else .inr ⟨c, par c x⟩
  let H : Fin h ⊕ (Σ c, X c) → ℕ := fun y => match y with
    | .inl i => i
    | .inr ⟨c, x⟩ => h + ht c x
  let A : Fin h ⊕ (Σ c, X c) → ℕ := fun y => match y with
    | .inl i => i * D
    | .inr ⟨c, x⟩ => off c + lo c x
  let B : Fin h ⊕ (Σ c, X c) → ℕ := fun y => match y with
    | .inl i => (i + 1) * D
    | .inr ⟨c, x⟩ => off c + hi c x
  let F : V → Fin h ⊕ (Σ c, X c) := fun v => match κ v with
    | none => if hv : lvl v < h then .inl ⟨lvl v, hv⟩ else .inl ⟨0, hh⟩
    | some c => .inr ⟨c, f c v⟩
  have hFn : ∀ v (hv : v ∈ S), κ v = none → F v = .inl ⟨lvl v, hlvl v hv⟩ := fun v hv hk => by
    simp [F, hk, hlvl v hv]
  have hFs : ∀ v c, κ v = some c → F v = .inr ⟨c, f c v⟩ := fun v c hk => by simp [F, hk]
  have huniq : ∀ a b p, a * D < p → p < (a + 1) * D → b * D ≤ p → p ≤ (b + 1) * D → a = b := by
    intro a b p h1 h2 h3 h4
    have h5 : a < b + 1 := Nat.lt_of_mul_lt_mul_right (h1.trans_le h4)
    have h6 : b < a + 1 := Nat.lt_of_mul_lt_mul_right (h3.trans_lt h2)
    omega
  refine ⟨Fin h ⊕ (Σ c, X c), inferInstance, .inl ⟨0, hh⟩, P, H, A, B, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | ⟨c, x⟩) hx
    · have : (i : ℕ) ≠ 0 := fun h0 => hx (by congr 1; exact Fin.ext h0)
      simp only [P, H]
      omega
    · by_cases hr : x = r c
      · have := hlev c
        simp only [P, H, hr, ite_true]
        omega
      · have := h1 c x hr
        simp only [P, H, hr, ite_false]
        omega
  · rintro (i | ⟨c, x⟩)
    · exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · exact Nat.add_le_add_left (h2 c x) _
  · rintro (i | ⟨c, x⟩) hx
    · have : (i : ℕ) ≠ 0 := fun h0 => hx (by congr 1; exact Fin.ext h0)
      simp only [P, A, B]
      exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩
    · by_cases hr : x = r c
      · simp only [P, A, B, hr, ite_true, hD, hoff]
        have := he c
        have := hL c (r c)
        have := h2 c (r c)
        constructor <;> omega
      · simp only [P, A, B, hr, ite_false]
        have := h3 c x hr
        omega
  · intro p
    by_cases hc : ∃ c x, A (.inr ⟨c, x⟩) ≤ p ∧ p ≤ B (.inr ⟨c, x⟩)
    · obtain ⟨c, x, h8, h9⟩ := hc
      simp only [A, B, hoff] at h8 h9
      have g1 := he c
      have g2 := hL c x
      have g3 := hD (lev c)
      have hsub : (univ.filter fun y => A y ≤ p ∧ p ≤ B y) ⊆
          insert (.inl ⟨lev c, hlev c⟩) ((univ.filter fun x => lo c x ≤ p - off c ∧
            p - off c ≤ hi c x).map ⟨fun x => .inr ⟨c, x⟩, fun a b hab => by simpa using hab⟩) := by
        rintro (i | ⟨c', x'⟩) hy
        · simp only [mem_filter, mem_univ, true_and, A, B] at hy
          have := huniq (lev c) i p (by omega) (by omega) hy.1 hy.2
          rw [mem_insert]
          exact Or.inl (by congr 1; exact Fin.ext this.symm)
        · simp only [mem_filter, mem_univ, true_and, A, B, hoff] at hy
          have g1' := he c'
          have g2' := hL c' x'
          have g3' := hD (lev c')
          have hl := huniq (lev c) (lev c') p (by omega) (by omega) (by omega) (by omega)
          have hcc' : c = c' := by
            rw [← hl] at hy
            have k1 : (e c : ℕ) * L < ((e c' : ℕ) + 1) * L := by rw [Nat.succ_mul]; omega
            have k2 : (e c' : ℕ) * L < ((e c : ℕ) + 1) * L := by rw [Nat.succ_mul]; omega
            have k3 := Nat.lt_of_mul_lt_mul_right k1
            have k4 := Nat.lt_of_mul_lt_mul_right k2
            exact e.injective (Fin.ext (by omega))
          subst hcc'
          simp only [mem_insert, mem_map, mem_filter, mem_univ, true_and]
          refine Or.inr ⟨x', ?_, rfl⟩
          rw [hoff]
          omega
      refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
      rw [card_map]
      exact Nat.succ_le_succ (h4 c _)
    · push Not at hc
      have hD0 : 0 < D := by have := hD 0; omega
      have hsub : ((univ.filter fun y => A y ≤ p ∧ p ≤ B y).image H) ⊆ {p / D, p / D - 1} := by
        intro a ha
        simp only [mem_image, mem_filter, mem_univ, true_and] at ha
        obtain ⟨(i | ⟨c, x⟩), h8, rfl⟩ := ha
        · simp only [A, B] at h8
          have k1 : (i : ℕ) ≤ p / D := (Nat.le_div_iff_mul_le hD0).2 h8.1
          have k2 : p / D ≤ i + 1 := by
            have := Nat.div_le_div_right (c := D) h8.2
            rwa [Nat.mul_div_cancel _ hD0] at this
          simp only [H, mem_insert, mem_singleton]
          omega
        · exact absurd h8.2 (by have := hc c x h8.1; omega)
      have hinj : Set.InjOn H (univ.filter fun y => A y ≤ p ∧ p ≤ B y) := by
        rintro (i | ⟨c, x⟩) h8 (j | ⟨c', x'⟩) h9 hij
        · congr 1; exact Fin.ext hij
        all_goals simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h8 h9
        · exact absurd h9.2 (by have := hc c' x' h9.1; omega)
        · exact absurd h8.2 (by have := hc c x h8.1; omega)
        · exact absurd h8.2 (by have := hc c x h8.1; omega)
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans (card_le_two.trans (by omega))
  · rintro (i | ⟨c, x⟩)
    · refine (card_le_card ?_).trans (hbag i)
      intro v hv
      replace hv := (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 hv
      refine mem_filter.2 ⟨hv.1, ?_⟩
      rcases hk : κ v with _ | c
      · rw [hFn v hv.1 hk] at hv
        exact ⟨rfl, congrArg Fin.val (Sum.inl_injective hv.2)⟩
      · rw [hFs v c hk] at hv
        simp at hv
    · refine (card_le_card ?_).trans (h5 c x)
      intro v hv
      replace hv := (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 hv
      rcases hk : κ v with _ | c'
      · rw [hFn v hv.1 hk] at hv
        simp at hv
      · rw [hFs v c' hk] at hv
        have := Sum.inr_injective hv.2
        obtain ⟨rfl, h9⟩ := Sigma.mk.inj_iff.1 this
        simp [hv.1, hk, eq_of_heq h9]
  · intro u hu v hv huv
    have key : ∀ u ∈ S, ∀ v ∈ S, ∀ c, G.Adj u v → κ u = some c → κ v = none →
        F u ≠ .inl ⟨0, hh⟩ ∧ F v = P (F u) := by
      intro u hu v hv c huv hku hkv
      rw [hFs u c hku, hFn v hv hkv]
      have h8 : f c u = r c := h7 c u (by simp [hu, hku]) (by simpa using ⟨v, hv, hkv, huv.symm⟩)
      refine ⟨by simp, ?_⟩
      simp only [P, h8, ite_true]
      congr 1
      exact Fin.ext (hcross u hu v hv c huv hku hkv)
    rcases hku : κ u with _ | c <;> rcases hkv : κ v with _ | c'
    · have h8 := hedge u hu v hv huv hku hkv
      have h9 := hedge v hv u hu huv.symm hkv hku
      rw [hFn u hu hku, hFn v hv hkv]
      simp only [P, Sum.inl.injEq, Fin.mk.injEq, ne_eq]
      omega
    · exact Or.inr (Or.inr (key v hv u hu c' huv.symm hkv hku))
    · exact Or.inr (Or.inl (key u hu v hv c huv hku hkv))
    · have := hcc u hu v hv c c' huv hku hkv
      subst this
      rw [hFs u c hku, hFs v c hkv]
      rcases h6 c u (by simp [hu, hku]) v (by simp [hv, hkv]) huv with h8 | ⟨h8, h9⟩ | ⟨h8, h9⟩
      · exact Or.inl (by rw [h8])
      · exact Or.inr (Or.inl ⟨by simp, by simp [P, h8, h9]⟩)
      · exact Or.inr (Or.inr ⟨by simp, by simp [P, h8, h9]⟩)
  · intro v hv hv0
    obtain ⟨h8, h9⟩ := hN v hv hv0
    rw [hFn v hv h8]
    congr 1
    exact Fin.ext h9

end TreePartitionsPathwidth
