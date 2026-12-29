import Conjectures.HindmanStraussDensityJ.Insensitive
import Conjectures.EssentialCrMatrixPreimages.Localized

/-!
# The Graham–Rothschild theorem for lines

A finite colouring of the lines of a high-dimensional cube has a subspace of prescribed dimension
all of whose lines have one colour. Lines over `α` are words over `Option α` in which the extra
letter occurs. The proof uses the Hales–Jewett theorem of Mathlib and the finite unions theorem.
-/

open Finset Combinatorics
open scoped Classical

namespace HindmanStraussDensityJ

variable {α ι κ η : Type}

/-- The fixed letters of a subspace over `Option α` belong to `α`. -/
def Pure (W : Subspace η (Option α) ι) : Prop := ∀ a x, W (repl a x) = repl a (W x)

theorem exists_support_subspace [Fintype α] (m : ℕ) : ∀ (F : Type) [Finite F],
    ∃ (ι : Type) (_ : Fintype ι), ∀ c : (ι → Option α) → F, ∃ W : Subspace (Fin m) (Option α) ι,
      Pure W ∧ ∀ x y, (∀ j, x j = none ↔ y j = none) → c (W x) = c (W y) := by
  induction m with
  | zero =>
    refine fun F _ => ⟨Empty, inferInstance, fun c => ⟨⟨Empty.elim, fun j => j.elim0⟩,
      fun _ _ => funext fun i => i.elim, fun x y _ => congrArg c (funext fun i => i.elim)⟩⟩
  | succ m ih =>
    intro F _
    obtain ⟨κ, _, hκ⟩ := ih (Option α → F)
    obtain ⟨ι, _, hι⟩ := Line.exists_mono_in_high_dimension α ((κ → Option α) → F)
    refine ⟨ι ⊕ κ, inferInstance, fun c => ?_⟩
    obtain ⟨l, q, hl⟩ := hι fun w p => c (glue (Equiv.refl _) (fun i => some (w i)) p)
    obtain ⟨V, hV, hVc⟩ := hκ fun p s => c (glue (Equiv.refl _) (l.map some s) p)
    obtain ⟨W, hW⟩ := exists_line_prod (Equiv.refl _) (l.map some) V
    refine ⟨W, fun a x => ?_, fun x y hxy => ?_⟩
    · rw [hW, hW, repl_glue]
      refine congrArg₂ (glue _) ?_ ?_
      · funext i
        cases h : l.idxFun i <;> simp [Line.map, repl, h]
      · rw [← hV]; rfl
    · rw [hW, hW]
      have h1 := congrFun (hVc (fun j => x j.succ) (fun j => y j.succ) fun j => hxy j.succ) (x 0)
      refine h1.trans ?_
      have h2 : ∀ b : α, (l.map some (some b) : ι → Option α) = fun i => some (l b i) := fun b => by
        rw [Line.map_apply]; rfl
      cases hx : x 0 with
      | none => rw [(hxy 0).1 hx]
      | some b =>
        cases hy : y 0 with
        | none => rw [(hxy 0).2 hy] at hx; cases hx
        | some b' =>
          rw [h2, h2]
          exact congrFun ((hl b).trans (hl b').symm) _

/-- The Graham–Rothschild theorem for lines. -/
theorem graham_rothschild [Fintype α] [Nonempty α] (m : ℕ) (F : Type) [Finite F] :
    ∃ (ι : Type) (_ : Fintype ι), ∀ c : (ι → Option α) → F, ∃ W : Subspace (Fin m) (Option α) ι,
      Pure W ∧ ∃ q, ∀ x, (∃ j, x j = none) → c (W x) = q := by
  obtain ⟨L, -, hL⟩ := EssentialCrMatrixPreimages.finite_unions m F
  obtain ⟨ι, hF, hι⟩ := exists_support_subspace (α := α) L F
  refine ⟨ι, hF, fun c => ?_⟩
  obtain ⟨V, hV, hVc⟩ := hι c
  let a₀ : α := Classical.arbitrary α
  let word : Finset (Fin L) → Fin L → Option α := fun S j => if j ∈ S then none else some a₀
  obtain ⟨B, hB, hdisj, q, hq⟩ := hL fun S => c (V (word S))
  let U : Subspace (Fin m) (Option α) (Fin L) :=
    ⟨fun j => if h : ∃ r, j ∈ B r then .inr h.choose else .inl (some a₀), fun r => by
      obtain ⟨j, hj⟩ := hB r
      have h : ∃ r, j ∈ B r := ⟨r, hj⟩
      refine ⟨j, ?_⟩
      rw [dite_eq_left h]
      by_contra hne
      exact disjoint_left.1 (hdisj fun h' => hne (congrArg Sum.inr h')) h.choose_spec hj⟩
  have hU : ∀ x j r, j ∈ B r → U x j = x r := fun x j r hj => by
    have h : ∃ r, j ∈ B r := ⟨r, hj⟩
    refine Subspace.apply_inr (l := U) ?_
    change (if h : ∃ r, j ∈ B r then _ else _) = _
    rw [dite_eq_left h]
    by_contra hne
    exact disjoint_left.1 (hdisj fun h' => hne (congrArg Sum.inr h')) h.choose_spec hj
  have hU' : ∀ x j, (¬ ∃ r, j ∈ B r) → U x j = some a₀ := fun x j hj => by
    refine Subspace.apply_inl (l := U) ?_
    change (if h : ∃ r, j ∈ B r then _ else _) = _
    rw [dite_eq_right hj]
  obtain ⟨W, hW⟩ := exists_comp V U
  refine ⟨W, fun a x => ?_, q, fun x ⟨r, hr⟩ => ?_⟩
  · rw [hW, hW, ← hV]
    refine congrArg _ (funext fun j => ?_)
    by_cases hj : ∃ r, j ∈ B r
    · obtain ⟨r, hr⟩ := hj
      simp [repl, hU _ j r hr]
    · simp [repl, hU' _ j hj]
  · rw [hW, ← hq (univ.filter fun r => x r = none) ⟨r, by simpa using hr⟩]
    refine hVc _ _ fun j => ?_
    by_cases hj : ∃ r, j ∈ B r
    · obtain ⟨r, hr⟩ := hj
      rw [hU _ j r hr]
      have h1 : j ∈ (univ.filter fun r => x r = none).biUnion B ↔ x r = none := by
        rw [mem_biUnion]
        refine ⟨fun ⟨r', h2, h3⟩ => ?_, fun h => ⟨r, by simpa using h, hr⟩⟩
        have : r' = r := by
          by_contra hne
          exact disjoint_left.1 (hdisj hne) h3 hr
        rw [← this]
        simpa using h2
      by_cases h2 : x r = none <;> simp [word, h1, h2]
    · rw [hU' _ j hj]
      have h1 : j ∉ (univ.filter fun r => x r = none).biUnion B := fun h => by
        obtain ⟨r', -, h3⟩ := mem_biUnion.1 h
        exact hj ⟨r', h3⟩
      simp [word, h1]

end HindmanStraussDensityJ
