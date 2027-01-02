import Conjectures.GyarfasNearlyBipartite.Basic

/-!
# Transversals of signed graphs across small boundaries

The two gluing steps of the projective reduction. A balanced summand of a clique sum does not change
the transversal number. Replacing a balanced side with at most three boundary vertices by a part that
still joins these vertices does not lower the transversal number.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph

variable {V : Type*}

/-- The signed graph is balanced after deletion of `D`: there are bits at the vertices whose sum
along each surviving edge is its label. -/
def BalancedOff (G : SimpleGraph V) (σ : V → V → ZMod 2) (D : Finset V) : Prop :=
  ∃ c : V → ZMod 2, ∀ u v, G.Adj u v → u ∉ D → v ∉ D → c u + c v = σ u v

/-- For labels one this is the condition that the deletion leaves a bipartite graph. -/
theorem balancedOff_one_iff {G : SimpleGraph V} {D : Finset V} :
    BalancedOff G (fun _ _ => 1) D ↔ BipartiteOff G D := by
  have key : ∀ a b : ZMod 2, a + b = 1 ↔ a ≠ b := by decide
  rw [bipartiteOff_iff]
  simp only [BalancedOff, key]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, fun u v hu hv h => hc u v h hu hv⟩,
    fun ⟨c, hc⟩ => ⟨c, fun u v h hu hv => hc u v hu hv h⟩⟩

/-- Let `G₁` have its edges in `A` and `G₂` its edges in `B`, where any two vertices of `A ∩ B` are
adjacent in both graphs. If `G₂` is balanced, every transversal of `G₁` is a transversal of the
union. -/
theorem BalancedOff.cliqueSum {G₁ G₂ : SimpleGraph V} {σ : V → V → ZMod 2} {A B : Set V}
    (h₁ : ∀ u v, G₁.Adj u v → u ∈ A ∧ v ∈ A) (h₂ : ∀ u v, G₂.Adj u v → u ∈ B ∧ v ∈ B)
    (hS : ∀ u v, u ∈ A ∩ B → v ∈ A ∩ B → u ≠ v → G₁.Adj u v ∧ G₂.Adj u v) {D : Finset V}
    (hD : BalancedOff G₁ σ D) (hB : BalancedOff G₂ σ ∅) : BalancedOff (G₁ ⊔ G₂) σ D := by
  classical
  obtain ⟨c, hc⟩ := hD
  obtain ⟨b, hb⟩ := hB
  obtain ⟨e, he⟩ : ∃ e : ZMod 2, ∀ s ∈ A ∩ B, s ∉ D → c s = b s + e := by
    by_cases h : ∃ s ∈ A ∩ B, s ∉ D
    · obtain ⟨s, hs, hsD⟩ := h
      refine ⟨b s + c s, fun u hu huD => ?_⟩
      by_cases hus : u = s
      · subst hus
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      · have h3 := hS u s hu hs hus
        have h4 := hc u s h3.1 huD hsD
        have h5 := hb u s h3.2 (Finset.notMem_empty _) (Finset.notMem_empty _)
        have key : ∀ p q r t : ZMod 2, p + q = r + t → p = r + (t + q) := by decide
        exact key _ _ _ _ (h4.trans h5.symm)
    · exact ⟨0, fun s hs hsD => absurd ⟨s, hs, hsD⟩ h⟩
  have hval : ∀ v ∈ B, v ∉ D → (if v ∈ A then c v else b v + e) = b v + e := by
    intro v hv hvD
    split
    · next h => exact he v ⟨h, hv⟩ hvD
    · rfl
  refine ⟨fun v => if v ∈ A then c v else b v + e, fun u v huv hu hv => ?_⟩
  dsimp only
  rcases huv with huv | huv
  · rw [ite_eq_left (h₁ u v huv).1, ite_eq_left (h₁ u v huv).2]
    exact hc u v huv hu hv
  · rw [hval u (h₂ u v huv).1 hu, hval v (h₂ u v huv).2 hv,
      ← hb u v huv (Finset.notMem_empty _) (Finset.notMem_empty _)]
    have key : ∀ p q r : ZMod 2, p + r + (q + r) = p + q := by decide
    exact key _ _ _

/-- Along a walk on which two families of bits both match the labels, their sum is constant. -/
theorem bits_walk {H : SimpleGraph V} {c b : V → ZMod 2} {u v : V}
    (p : H.Walk u v)
    (h : ∀ x y, H.Adj x y → x ∈ p.support → y ∈ p.support → c x + c y = b x + b y) :
    c u + b u = c v + b v := by
  induction p with
  | nil => rfl
  | @cons u w v huw p ih =>
    have h1 := h u w huw (by simp) (by simp)
    have h2 := ih fun x y hxy hx hy => h x y hxy (by simp [hx]) (by simp [hy])
    have key : ∀ p q r s : ZMod 2, p + q = r + s → p + r = q + s := by decide
    exact (key _ _ _ _ h1).trans h2

/-- Replacement across at most three boundary vertices. The sides are `A` and `B`, the boundary is
`S`, and every edge of `G` with an end outside `A` has both ends in `B`. These edges are balanced.
The graph `T` consists of some of them and joins any two vertices of `S` by a walk whose other
vertices lie outside `A`, for instance a tree in which the vertices of `S` are leaves. Keep `T` and
the edges of `G` with both ends in `A`. For every transversal of this graph, `G` has one of at most
the same size. -/
theorem BalancedOff.replace {G H T : SimpleGraph V} {σ : V → V → ZMod 2} {A B : Set V}
    {S : Finset V} (hS : ∀ v, v ∈ S ↔ v ∈ A ∧ v ∈ B) (hcard : S.card ≤ 3)
    (hG : ∀ u v, G.Adj u v → (u ∉ A ∨ v ∉ A) → u ∈ B ∧ v ∈ B)
    (hbal : ∃ b : V → ZMod 2, ∀ u v, G.Adj u v → (u ∉ A ∨ v ∉ A) → b u + b v = σ u v)
    (hT : ∀ u v, T.Adj u v → G.Adj u v ∧ (u ∉ A ∨ v ∉ A))
    (hjoin : ∀ s ∈ S, ∀ t ∈ S, ∃ p : T.Walk s t, ∀ x ∈ p.support, x = s ∨ x = t ∨ x ∉ A)
    (hH : ∀ u v, H.Adj u v ↔ (G.Adj u v ∧ u ∈ A ∧ v ∈ A) ∨ T.Adj u v)
    {X : Finset V} (hX : BalancedOff H σ X) :
    ∃ Y : Finset V, Y.card ≤ X.card ∧ BalancedOff G σ Y := by
  classical
  obtain ⟨b, hb⟩ := hbal
  obtain ⟨c, hc⟩ := hX
  have finish : ∀ (Y : Finset V) (e : ZMod 2), (∀ v ∈ X, v ∈ A → v ∈ Y) →
      (∀ s ∈ S, s ∉ Y → c s = b s + e) → BalancedOff G σ Y := by
    intro Y e hY he
    have hval : ∀ v ∈ B, v ∉ Y → (if v ∈ A then c v else b v + e) = b v + e := by
      intro v hv hvY
      split
      · next h => exact he v ((hS v).2 ⟨h, hv⟩) hvY
      · rfl
    refine ⟨fun v => if v ∈ A then c v else b v + e, fun u v huv hu hv => ?_⟩
    dsimp only
    by_cases h : u ∈ A ∧ v ∈ A
    · rw [ite_eq_left h.1, ite_eq_left h.2]
      exact hc u v ((hH u v).2 (Or.inl ⟨huv, h⟩)) (fun hx => hu (hY u hx h.1))
        fun hx => hv (hY v hx h.2)
    · rw [not_and_or] at h
      have h2 := hG u v huv h
      rw [hval u h2.1 hu, hval v h2.2 hv, ← hb u v huv h]
      have key : ∀ p q r : ZMod 2, p + r + (q + r) = p + q := by decide
      exact key _ _ _
  by_cases hout : ∀ v ∈ X, v ∈ A
  · by_cases hs : ∃ s ∈ S, s ∉ X
    · obtain ⟨s, hs, hsX⟩ := hs
      refine ⟨X, le_rfl, finish X (b s + c s) (fun v hv _ => hv) fun t ht htX => ?_⟩
      obtain ⟨p, hp⟩ := hjoin t ht s hs
      have havoid : ∀ x ∈ p.support, x ∉ X := by
        intro x hx hxX
        rcases hp x hx with rfl | rfl | h
        · exact htX hxX
        · exact hsX hxX
        · exact h (hout x hxX)
      have h1 := bits_walk (c := c) (b := b) p fun x y hxy hx hy =>
        (hc x y ((hH x y).2 (Or.inr hxy)) (havoid x hx) (havoid y hy)).trans
          (hb x y (hT x y hxy).1 (hT x y hxy).2).symm
      have key : ∀ p q r t : ZMod 2, p + q = r + t → p = q + (t + r) := by decide
      exact key _ _ _ _ h1
    · exact ⟨X, le_rfl, finish X 0 (fun v hv _ => hv) fun s hsS hsX => absurd ⟨s, hsS, hsX⟩ hs⟩
  · push Not at hout
    obtain ⟨z, hzX, hzA⟩ := hout
    obtain ⟨e, he⟩ : ∃ e : ZMod 2, (S.filter fun s => c s ≠ b s + e).card ≤ 1 := by
      have h1 : (S.filter fun s => c s ≠ b s + 0).card + (S.filter fun s => c s ≠ b s + 1).card =
          S.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := S) fun s => c s ≠ b s + 0]
        congr 2
        refine Finset.filter_congr fun s _ => ?_
        have key : ∀ p q : ZMod 2, p ≠ q + 1 ↔ ¬p ≠ q + 0 := by decide
        exact key _ _
      by_contra hcon
      push Not at hcon
      have h2 := hcon 0
      have h3 := hcon 1
      omega
    refine ⟨X.erase z ∪ S.filter fun s => c s ≠ b s + e, ?_, finish _ e ?_ ?_⟩
    · have h1 := Finset.card_union_le (X.erase z) (S.filter fun s => c s ≠ b s + e)
      have h2 := Finset.card_erase_add_one hzX
      omega
    · intro v hv hvA
      exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun h => hzA (h ▸ hvA), hv⟩)
    · intro s hs hsY
      by_contra h
      exact hsY (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, h⟩))

end GyarfasNearlyBipartite
