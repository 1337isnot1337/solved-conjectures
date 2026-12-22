import Conjectures.TutteGrowth.Decay

/-!
# Distance and the size of a connecting class

If a class joins two distant vertices, grow a reachable subset from the first
one. As long as it misses the second vertex some edge crosses its boundary.
Thus the class must include at least one new vertex for each step. The bound
applies to each edge subset separately, even in a disconnected graph.
-/

namespace TutteGrowth

open Finset

variable {V : Type*} {E F : Finset (Sym2 V)} {x y v u : V} {m n : ℕ}

/-- Existence of a walk of at most the given length. The empty walk is allowed. -/
inductive Within (E : Finset (Sym2 V)) : ℕ → V → V → Prop where
  | refl {n : ℕ} {x : V} : Within E n x x
  | step {n : ℕ} {x y z : V} : s(x, y) ∈ E → Within E n y z → Within E (n + 1) x z

theorem Within.weaken (h : Within E n x y) (e : E ⊆ F) (hn : n ≤ m) :
    Within F m x y := by
  induction h generalizing m with
  | refl => exact .refl
  | step h _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step (e h) (ih (by omega))

theorem Within.snoc (h : Within E n x y) (he : s(y, v) ∈ E) :
    Within E (n + 1) x v := by
  induction h with
  | refl => exact .step he .refl
  | step h _ ih => exact .step h (ih he)

theorem Within.symm (h : Within E n x y) : Within E n y x := by
  induction h with
  | refl => exact .refl
  | step h _ ih => exact ih.snoc (Sym2.eq_swap ▸ h)

theorem Within.join (h : Within E n x y) : TutteGrowth.join ⊥ E x y := by
  induction h with
  | refl => exact (TutteGrowth.join ⊥ E).refl' _
  | step h _ ih => exact (TutteGrowth.join ⊥ E).trans' (join_edge h) ih

theorem crossing {S : Finset V} (h : join ⊥ F v u) (hv : v ∈ S) (hu : u ∉ S) :
    ∃ a b, s(a, b) ∈ F ∧ a ∈ S ∧ b ∉ S := by
  by_contra! hc
  let r : Setoid V := ⟨fun p q => p ∈ S ↔ q ∈ S, ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩⟩
  have hr : join ⊥ F ≤ r :=
    join_le.mpr ⟨bot_le, fun a b he => ⟨hc a b he, hc b a (Sym2.eq_swap ▸ he)⟩⟩
  exact hu ((hr h).mp hv)

variable [Fintype V]

private theorem grow (h : join ⊥ F v u) (hd : ¬ Within F n v u) :
    ∃ S ⊆ cls (join ⊥ F) v, v ∈ S ∧ n + 1 ≤ S.card ∧ ∀ a ∈ S, Within F n v a := by
  classical
  induction n with
  | zero =>
    refine ⟨{v}, singleton_subset_iff.mpr self_mem_cls, mem_singleton_self _, by simp, ?_⟩
    intro a ha
    obtain rfl := mem_singleton.mp ha
    exact .refl
  | succ n ih =>
    obtain ⟨S, hs, hv, hc, hw⟩ := ih fun h' => hd (h'.weaken (by rfl) (by omega))
    have hu : u ∉ S := fun hu => hd ((hw u hu).weaken (by rfl) (by omega))
    obtain ⟨a, b, he, ha, hb⟩ := crossing h hv hu
    have hn := (hw a ha).snoc he
    refine ⟨insert b S, insert_subset (mem_cls.mpr hn.join) hs, mem_insert_of_mem hv, ?_, ?_⟩
    · rw [card_insert_of_notMem hb]
      omega
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hn
      · exact (hw p hp).weaken (by rfl) (by omega)

theorem separated_of_far (hd : ¬ Within E n v u) : Separated ⊥ E v u (n + 1) := by
  intro F hf hj
  have h : ¬ Within F n v u := fun h => hd (h.weaken hf le_rfl)
  obtain ⟨S, hs, _, hc, _⟩ := grow hj h
  exact hc.trans (card_le_card hs)

end TutteGrowth
