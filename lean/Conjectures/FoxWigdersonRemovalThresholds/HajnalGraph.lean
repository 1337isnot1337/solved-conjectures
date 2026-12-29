import Conjectures.FoxWigdersonRemovalThresholds.Rate
import Conjectures.FoxWigdersonRemovalThresholds.SparseGadget

/-!
# A lower bound for the chromatic threshold

If `H` has no independent set `S` whose complement contains no four-cycle and such that no two
neighbours of a common vertex are joined by a walk of odd length at most `L` outside `S`, then
`δ_χ(H) ≥ 1/3`. The graphs that show this consist of two sets of `2N` and `N` vertices that are
completely joined, and of a small graph with large chromatic number whose vertices have almost half
of the larger set as neighbours.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph HomomorphismThresholdPositivity

variable {S Y : Type}

/-- The adjacency of the graph below. -/
def hajnalAdj (K : SimpleGraph S) (R : S → Y → Prop) (t : ℕ) :
    (Y × Fin (2 * t)) ⊕ (Y × Fin t) ⊕ S → (Y × Fin (2 * t)) ⊕ (Y × Fin t) ⊕ S → Prop
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inl x, .inr (.inr a) => R a x.1
  | .inr (.inr a), .inl x => R a x.1
  | .inr (.inr a), .inr (.inr b) => K.Adj a b
  | _, _ => False

/-- The graph with the parts `X = Y × Fin (2t)`, `Y × Fin t` and `S`. -/
def hajnalGraph (K : SimpleGraph S) (R : S → Y → Prop) (t : ℕ) :
    SimpleGraph ((Y × Fin (2 * t)) ⊕ (Y × Fin t) ⊕ S) where
  Adj := hajnalAdj K R t
  symm := ⟨by
    rintro (x | y | a) (x' | y' | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (x | y | a) h
    · exact h
    · exact h
    · exact h.ne rfl⟩

variable {K : SimpleGraph S} {R : S → Y → Prop} {t : ℕ}

open Classical in
theorem hajnalGraph_degree [Fintype S] [Fintype Y] {δ : ℝ}
    (hR : ∀ x, (1 / 2 - δ) * Fintype.card Y ≤ (univ.filter fun y => R x y).card) (hδ : 0 ≤ δ)
    (v : (Y × Fin (2 * t)) ⊕ (Y × Fin t) ⊕ S) :
    (1 - 2 * δ) * (Fintype.card Y * t) ≤ (hajnalGraph K R t).degree v := by
  have h0 : (0 : ℝ) ≤ Fintype.card Y * t := by positivity
  have h1 : (1 - 2 * δ) * (Fintype.card Y * t) ≤ (Fintype.card Y : ℝ) * t := by nlinarith
  rw [← card_neighborFinset_eq_degree]
  rcases v with x | y | a
  · refine h1.trans ?_
    have h2 : Fintype.card (Y × Fin t) ≤ ((hajnalGraph K R t).neighborFinset (.inl x)).card := by
      rw [← card_univ]
      refine card_le_card_of_injOn (fun y => .inr (.inl y)) (fun y _ => ?_) fun y _ y' _ h => ?_
      · rw [mem_coe, mem_neighborFinset]
        exact trivial
      · simpa using h
    rw [Fintype.card_prod, Fintype.card_fin] at h2
    exact_mod_cast h2
  · refine h1.trans ?_
    have h2 : Fintype.card (Y × Fin (2 * t)) ≤
        ((hajnalGraph K R t).neighborFinset (.inr (.inl y))).card := by
      rw [← card_univ]
      refine card_le_card_of_injOn (fun y => .inl y) (fun y _ => ?_) fun y _ y' _ h => ?_
      · rw [mem_coe, mem_neighborFinset]
        exact trivial
      · simpa using h
    rw [Fintype.card_prod, Fintype.card_fin] at h2
    have h3 : Fintype.card Y * t ≤ ((hajnalGraph K R t).neighborFinset (.inr (.inl y))).card :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) h2
    exact_mod_cast h3
  · have h2 : ((univ.filter fun y => R a y) ×ˢ (univ : Finset (Fin (2 * t)))).card ≤
        ((hajnalGraph K R t).neighborFinset (.inr (.inr a))).card := by
      refine card_le_card_of_injOn (fun y => .inl y) (fun y hy => ?_) fun y _ y' _ h => ?_
      · rw [mem_coe, mem_neighborFinset]
        exact (mem_filter.1 (mem_product.1 hy).1).2
      · simpa using h
    rw [card_product, card_univ, Fintype.card_fin] at h2
    calc _ = (1 / 2 - δ) * Fintype.card Y * (2 * t) := by ring
      _ ≤ ((univ.filter fun y => R a y).card : ℝ) * (2 * t) := by gcongr; exact hR a
      _ ≤ _ := by exact_mod_cast h2

theorem hajnalGraph_colorable {s : ℕ} (h : (hajnalGraph K R t).Colorable s) : K.Colorable s :=
  h.of_hom ⟨fun a => .inr (.inr a), fun h => h⟩

/-- A walk of positive length outside `X` runs in `S`. -/
theorem walk_outside {u v : (Y × Fin (2 * t)) ⊕ (Y × Fin t) ⊕ S}
    (w : (hajnalGraph K R t).Walk u v) (hw : ∀ z ∈ w.support, ∀ x, z ≠ .inl x) (h0 : 0 < w.length) :
    ∃ (a b : S) (p : K.Walk a b), u = .inr (.inr a) ∧ v = .inr (.inr b) ∧ p.length = w.length := by
  induction w with
  | nil => simp at h0
  | @cons u u' v h w ih =>
    obtain ⟨a, b, rfl, rfl, hab⟩ : ∃ a b, u = .inr (.inr a) ∧ u' = .inr (.inr b) ∧ K.Adj a b := by
      have h1 := hw u (by simp)
      have h2 := hw u' (by simp)
      rcases u with x | y | a
      · exact absurd rfl (h1 x)
      · rcases u' with x' | y' | b
        · exact absurd rfl (h2 x')
        · exact h.elim
        · exact h.elim
      · rcases u' with x' | y' | b
        · exact absurd rfl (h2 x')
        · exact h.elim
        · exact ⟨a, b, rfl, rfl, h⟩
    rcases Nat.eq_zero_or_pos w.length with h1 | h1
    · obtain rfl := Walk.eq_of_length_eq_zero h1
      exact ⟨a, b, .cons hab .nil, rfl, rfl, by simp [h1]⟩
    · obtain ⟨a', b', p, h2, h3, h4⟩ := ih (fun z hz => hw z (by simp [hz])) h1
      obtain rfl : b = a' := by simpa using h2
      exact ⟨a, b', .cons hab p, rfl, h3, by simp [h4]⟩

/-- The condition on `H` under which the construction applies. -/
def HasSparseSplit {W : Type*} (H : SimpleGraph W) (L : ℕ) : Prop :=
  ∃ F : Set W, H.IsIndepSet Fᶜ ∧
    (∀ a ∈ F, ∀ a' ∈ F, ∀ b ∈ F, ∀ b' ∈ F, a ≠ a' → H.Adj b a → H.Adj b a' → H.Adj b' a →
      H.Adj b' a' → b = b') ∧
    ∀ (s u v : W) (w : H.Walk u v), H.Adj s u → H.Adj s v → (∀ z ∈ w.support, z ∈ F) →
      Odd w.length → L < w.length

theorem hasSparseSplit_of_copy {W : Type*} {H : SimpleGraph W} {L : ℕ} (hK : NoOdd K (L + 2))
    (hK4 : ∀ a a' b b', a ≠ a' → K.Adj b a → K.Adj b a' → K.Adj b' a → K.Adj b' a' → b = b')
    (hR : ∀ x x' y, R x y → R x' y → ∀ w : K.Walk x x', Odd w.length → L + 2 < w.length)
    (h : H ⊑ hajnalGraph K R t) : HasSparseSplit H L := by
  obtain ⟨φ⟩ := h
  have hadj : ∀ {u v}, H.Adj u v → (∀ x, φ u ≠ .inl x) → (∀ x, φ v ≠ .inl x) →
      ∃ a b, φ u = .inr (.inr a) ∧ φ v = .inr (.inr b) ∧ K.Adj a b := by
    intro u v huv hu hv
    obtain ⟨a, b, p, h1, h2, h3⟩ := walk_outside (.cons (φ.toHom.map_adj huv) .nil)
      (fun z hz => by
        rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hu
        · exact hv) (by simp)
    refine ⟨a, b, h1, h2, ?_⟩
    have := φ.toHom.map_adj huv
    change (hajnalGraph K R t).Adj (φ u) (φ v) at this
    rw [show φ u = _ from h1, show φ v = _ from h2] at this
    exact this
  refine ⟨{u | ∀ x, φ u ≠ .inl x}, fun u hu v hv _ huv => ?_, ?_, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hu hv
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy⟩ := hv
    have := φ.toHom.map_adj huv
    change (hajnalGraph K R t).Adj (φ u) (φ v) at this
    rw [hx, hy] at this
    exact this
  · intro a ha a' ha' b hb b' hb' hne h1 h2 h3 h4
    obtain ⟨p, q, e1, e2, g1⟩ := hadj h1 hb ha
    obtain ⟨p₂, q', e3, e4, g2⟩ := hadj h2 hb ha'
    obtain ⟨p', q₂, e5, e6, g3⟩ := hadj h3 hb' ha
    obtain ⟨p₃, q₃, e7, e8, g4⟩ := hadj h4 hb' ha'
    obtain rfl : p = p₂ := by simpa [e1] using e3
    obtain rfl : q = q₂ := by simpa [e2] using e6
    obtain rfl : p' = p₃ := by simpa [e5] using e7
    obtain rfl : q' = q₃ := by simpa [e4] using e8
    have hq : q ≠ q' := fun h => hne (φ.injective (by
      change φ a = φ a'
      rw [e2, e4, h]))
    have hp := hK4 q q' p p' hq g1 g2 g3 g4
    exact φ.injective (by change φ b = φ b'; rw [e1, e5, hp])
  · intro s u v w hu hv hw hodd
    obtain ⟨a, b, p, h1, h2, h3⟩ := walk_outside (w.map φ.toHom) (by
      intro z hz x
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hw y hy x) (by rw [Walk.length_map]; exact hodd.pos)
    rw [Walk.length_map] at h3
    have g1 : (hajnalGraph K R t).Adj (φ s) (φ u) := φ.toHom.map_adj hu
    have g2 : (hajnalGraph K R t).Adj (φ s) (φ v) := φ.toHom.map_adj hv
    rw [show φ u = _ from h1] at g1
    rw [show φ v = _ from h2] at g2
    generalize φ s = z at g1 g2
    rcases z with x | y | c
    · have := hR a b x.1 g1 g2 p (h3 ▸ hodd)
      omega
    · exact g1.elim
    · have g1 : K.Adj c a := g1
      have g2 : K.Adj c b := g2
      have := hK c (.cons g1 (p.concat g2.symm)) (by
        rw [Walk.length_cons, Walk.length_concat, h3]
        exact (hodd.add_one).add_one)
      rw [Walk.length_cons, Walk.length_concat, h3] at this
      omega

/-- The lower bound `1/3`. -/
theorem third_le_chromaticThreshold {W : Type} {H : SimpleGraph W} {L : ℕ}
    (hH : ¬ HasSparseSplit H L) : 1 / 3 ≤ chromaticThreshold H := by
  classical
  refine le_csInf (s := {γ | 0 ≤ γ ∧ ChromBounded H γ}) ⟨1, zero_le_one, chromBounded_one H⟩ ?_
  rintro γ ⟨hγ0, C, hC⟩
  by_contra! hγ
  set δ := (1 / 3 - γ) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨S, Y, _, _, K, R, hY, hKc, hKo, hK4, hR, hdens⟩ :=
    exists_sparse_gadget C (L + 2) hδ0 (by linarith)
  have hY0 : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  obtain ⟨t, ht⟩ := exists_nat_ge (Fintype.card S / δ + 1)
  have hS : (Fintype.card S : ℝ) ≤ δ * t := by
    have : (Fintype.card S : ℝ) / δ ≤ t := by linarith
    rwa [div_le_iff₀' hδ0] at this
  have hS' : (Fintype.card S : ℝ) ≤ δ * (Fintype.card Y * t) := by
    have h1 : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
    refine hS.trans ?_
    gcongr
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  have ht0 : 0 < t := by
    have h1 : (0 : ℝ) ≤ Fintype.card S / δ := by positivity
    have : (0 : ℝ) < t := by linarith
    exact_mod_cast this
  refine hKc (hajnalGraph_colorable (t := t) (R := R) (hC _ (hajnalGraph K R t)
    (fun h => hH (hasSparseSplit_of_copy hKo hK4 hR h)) ?_))
  have hne : Nonempty ((Y × Fin (2 * t)) ⊕ (Y × Fin t) ⊕ S) :=
    ⟨.inr (.inl (Classical.arbitrary Y, ⟨0, ht0⟩))⟩
  obtain ⟨v, hv⟩ := (hajnalGraph K R t).exists_minimal_degree_vertex
  rw [hv]
  refine le_trans ?_ (hajnalGraph_degree hdens hδ0.le v)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  set A : ℝ := Fintype.card Y * t with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : γ * (Fintype.card Y * (2 * t) + (A + Fintype.card S)) ≤ γ * (3 * A + δ * A) := by
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    have h2 : (Fintype.card Y : ℝ) * (2 * t) = 2 * A := by rw [hA]; ring
    linarith
  nlinarith

end FoxWigdersonRemovalThresholds
