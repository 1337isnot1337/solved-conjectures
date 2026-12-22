import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

/-!
# Multicolour Ramsey numbers

`multicolorRamsey k H` is the least `n` such that every labelling of the edges of the complete
graph on `n` vertices by `k` colours has a monochromatic (not necessarily induced) copy of `H`.
We prove that such an `n` exists for every finite `H`, so the infimum is attained.
-/

namespace Erdos554OddCycleRatios

open Finset SimpleGraph

/-- Every `k`-colouring of the edges of the complete graph on `n` vertices contains a
monochromatic copy of `H`. -/
def Forces {W : Type*} (k : ℕ) (H : SimpleGraph W) (n : ℕ) : Prop :=
  ∀ C : TopEdgeLabeling (Fin n) (Fin k), ∃ i : Fin k, H ⊑ C.labelGraph i

/-- The `k`-colour Ramsey number `R_k(H)`. -/
noncomputable def multicolorRamsey {W : Type*} (k : ℕ) (H : SimpleGraph W) : ℕ :=
  sInf {n | Forces k H n}

/-- The colouring of pairs of `V'` induced along an injection. -/
lemma Forces.of_embedding {W V : Type*} {k n : ℕ} {H : SimpleGraph W} (h : Forces k H n)
    (f : Fin n ↪ V) (C : TopEdgeLabeling V (Fin k)) : ∃ i, H ⊑ C.labelGraph i := by
  obtain ⟨i, hi⟩ := h (C.pullback f)
  refine ⟨i, hi.trans ⟨⟨⟨f, ?_⟩, f.injective⟩⟩⟩
  intro a b hab
  rw [TopEdgeLabeling.labelGraph_adj] at hab ⊢
  obtain ⟨h1, h2⟩ := hab
  exact ⟨fun h => h1 (f.injective h), h2⟩

lemma Forces.mono {W : Type*} {k m n : ℕ} {H : SimpleGraph W} (h : Forces k H m) (hmn : m ≤ n) :
    Forces k H n := fun C => h.of_embedding (Fin.castLEEmb hmn) C

/-- A finite multicolour Ramsey theorem, for symmetric functions. -/
lemma exists_clique (k : ℕ) : ∀ (s : ℕ) (r : Fin k → ℕ), ∑ i, r i = s →
    ∃ N, ∀ (V : Type) [DecidableEq V] (X : Finset V) (χ : V → V → Fin k),
      (∀ x y, χ x y = χ y x) → N ≤ #X →
      ∃ i, ∃ Y ⊆ X, #Y = r i ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → χ x y = i := by
  intro s
  induction s with
  | zero =>
    intro r hr
    refine ⟨2, fun V _ X χ _ hX => ?_⟩
    obtain ⟨x, _, y, _, _⟩ := one_lt_card.mp (show 1 < #X by omega)
    refine ⟨χ x y, ∅, by simp, ?_, by simp⟩
    have := (Finset.sum_eq_zero_iff.mp hr) (χ x y) (mem_univ _)
    simp [this]
  | succ s ih =>
    intro r hr
    by_cases h0 : ∃ i, r i = 0
    · obtain ⟨i, hi⟩ := h0
      exact ⟨0, fun V _ X χ _ _ => ⟨i, ∅, by simp, by simp [hi], by simp⟩⟩
    push Not at h0
    have hstep : ∀ i : Fin k, ∑ j, Function.update r i (r i - 1) j = s := by
      intro i
      have h1 := Finset.sum_update_of_mem (mem_univ i) r (r i - 1)
      have h2 := Finset.add_sum_erase univ r (mem_univ i)
      have h3 := h0 i
      rw [h1, Finset.sdiff_singleton_eq_erase]
      omega
    choose N hN using fun i => ih _ (hstep i)
    refine ⟨1 + ∑ i, N i + 1, fun V _ X χ hχ hX => ?_⟩
    obtain ⟨v, hv⟩ : X.Nonempty := card_pos.mp (by omega)
    have hcard : ∑ i, #{x ∈ X.erase v | χ v x = i} = #(X.erase v) :=
      (card_eq_sum_card_fiberwise (fun _ _ => by simp)).symm
    have h1 : ∑ i, N i < ∑ i, #{x ∈ X.erase v | χ v x = i} := by
      rw [hcard, card_erase_of_mem hv]; omega
    obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt h1
    obtain ⟨j, Y, hYX, hYc, hY⟩ := hN i V _ χ hχ hi.le
    by_cases hij : j = i
    · subst hij
      refine ⟨j, insert v Y, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact mem_of_mem_erase (mem_filter.mp (hYX hx)).1
      · rw [card_insert_of_notMem, hYc, Function.update_self]
        · have := h0 j; omega
        · intro h
          exact (mem_erase.mp (mem_filter.mp (hYX h)).1).1 rfl
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hx]; exact (mem_filter.mp (hYX hy)).2
        · rw [hy, hχ]; exact (mem_filter.mp (hYX hx)).2
        · exact hY x hx y hy hxy
    · refine ⟨j, Y, fun x hx => mem_of_mem_erase (mem_filter.mp (hYX hx)).1, ?_, hY⟩
      rw [hYc, Function.update_of_ne hij]

/-- For every finite graph the defining set of the Ramsey number is nonempty. -/
theorem exists_forces {W : Type*} [Fintype W] (k : ℕ) (H : SimpleGraph W) :
    ∃ n, Forces k H n := by
  classical
  obtain ⟨N, hN⟩ := exists_clique k _ (fun _ => Fintype.card W) rfl
  refine ⟨N + 2, fun C => ?_⟩
  let i0 : Fin k := C.get 0 1 (by simp)
  let χ : Fin (N + 2) → Fin (N + 2) → Fin k :=
    fun x y => if h : x ≠ y then C.get x y h else i0
  obtain ⟨i, Y, -, hYc, hY⟩ := hN _ univ χ (by
    intro x y
    by_cases h : x = y
    · subst h; rfl
    · have h' : y ≠ x := fun e => h e.symm
      simp only [χ]
      rw [dite_eq_left h, dite_eq_left h']
      exact EdgeLabeling.get_comm _ _ _) (by simp)
  have e : W ≃ Y := Fintype.equivOfCardEq (by simp [hYc])
  refine ⟨i, ⟨⟨⟨fun w => (e w : Fin (N + 2)), ?_⟩, ?_⟩⟩⟩
  · intro a b hab
    have hne : (e a : Fin (N + 2)) ≠ e b := fun h => hab.ne (e.injective (Subtype.ext h))
    rw [TopEdgeLabeling.labelGraph_adj]
    refine ⟨hne, ?_⟩
    have := hY _ (e a).2 _ (e b).2 hne
    simpa [χ, hne] using this
  · intro a b h
    exact e.injective (Subtype.ext h)

/-- The infimum is attained. -/
theorem forces_multicolorRamsey {W : Type*} [Fintype W] (k : ℕ) (H : SimpleGraph W) :
    Forces k H (multicolorRamsey k H) :=
  Nat.sInf_mem (exists_forces k H)

/-- `R_k(H) ≤ n` exactly when `n` vertices force a monochromatic copy. -/
theorem multicolorRamsey_le_iff {W : Type*} [Fintype W] (k : ℕ) (H : SimpleGraph W) (n : ℕ) :
    multicolorRamsey k H ≤ n ↔ Forces k H n :=
  ⟨fun h => (forces_multicolorRamsey k H).mono h, fun h => Nat.sInf_le h⟩

/-- A symmetric function gives an edge labelling. -/
def ofFun {V : Type*} {k : ℕ} (χ : V → V → Fin k) (h : ∀ x y, χ x y = χ y x) :
    TopEdgeLabeling V (Fin k) :=
  EdgeLabeling.mk (fun x y _ => χ x y) (fun x y _ => h y x)

/-- Lower bounds for Ramsey numbers from avoiding colourings. -/
theorem card_lt_multicolorRamsey {W V : Type*} [Fintype W] [Fintype V] {k : ℕ}
    {H : SimpleGraph W} (C : TopEdgeLabeling V (Fin k)) (hC : ∀ i, ¬ H ⊑ C.labelGraph i) :
    Fintype.card V < multicolorRamsey k H := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := ((multicolorRamsey_le_iff k H _).mp h).of_embedding
    (Fintype.equivFin V).symm.toEmbedding C
  exact hC i hi

/-- Upper bounds for Ramsey numbers, for symmetric functions. -/
theorem multicolorRamsey_le_of_fun {W : Type*} {k : ℕ} (hk : 0 < k) {H : SimpleGraph W}
    {n : ℕ} (h : ∀ χ : Fin n → Fin n → Fin k, (∀ x y, χ x y = χ y x) →
      ∃ i, ∃ f : W → Fin n, Function.Injective f ∧ ∀ a b, H.Adj a b → χ (f a) (f b) = i) :
    multicolorRamsey k H ≤ n := by
  classical
  apply Nat.sInf_le
  intro C
  obtain ⟨i, f, hf, hi⟩ := h (fun x y => if h : x ≠ y then C.get x y h else ⟨0, hk⟩) (by
    intro x y
    by_cases h : x = y
    · subst h; rfl
    · have h' : y ≠ x := fun e => h e.symm
      rw [dite_eq_left h, dite_eq_left h']
      exact EdgeLabeling.get_comm _ _ _)
  refine ⟨i, ⟨⟨⟨f, ?_⟩, hf⟩⟩⟩
  intro a b hab
  have hne : f a ≠ f b := fun h => hab.ne (hf h)
  rw [TopEdgeLabeling.labelGraph_adj]
  exact ⟨hne, by simpa [hne] using hi a b hab⟩

end Erdos554OddCycleRatios
