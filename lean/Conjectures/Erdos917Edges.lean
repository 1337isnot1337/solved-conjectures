import Conjectures.Erdos917Forced

/-! # Extracting a critical graph without losing a single edge between grids -/

noncomputable section
namespace Erdos917
open SimpleGraph
open scoped Classical

variable {t m : ℕ} {α : Type} {s : Spares t}

/-- A graph of chromatic number `q+1` in which any edge deletion lowers it.
Isolated vertices are allowed. -/
def Critical (G : SimpleGraph α) (q : ℕ) : Prop :=
  G.chromaticNumber = (q : ℕ∞) + 1 ∧ ∀ K < G, K.Colorable q

def Joined (e : V t m ↪ α) (G : SimpleGraph α) : Prop :=
  ∀ a b : Cell t m, a.1 ≠ b.1 → G.Adj (e (cell a)) (e (cell b))

variable (e : V t m ↪ α) {H : SimpleGraph α} (hH : H ≤ (grid s m).map e)

include hH in
theorem conflict_of_map (w : State t m) {u v : α} (huv : H.Adj u v)
    (he : Function.extend e (code s w) (fun _ => none) u =
      Function.extend e (code s w) (fun _ => none) v) :
    (u = e (cell w.l) ∧ v = e (cell w.r)) ∨ (u = e (cell w.r) ∧ v = e (cell w.l)) := by
  obtain ⟨x,y,h,rfl,rfl⟩ := (map_adj e _ _ _).mp (hH huv)
  rw [e.injective.extend_apply, e.injective.extend_apply] at he
  rcases sole_conflict s w h he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

include hH in
theorem joined_of_not_colorable (h : ¬H.Colorable (t+3)) : Joined e H := by
  intro a b hab
  by_contra hne
  let w : State t m := ⟨a,b,hab⟩
  let C : H.Coloring (Hue t) := Coloring.mk
    (Function.extend e (code s w) (fun _ => none)) (by
      intro u v huv he
      rcases conflict_of_map e hH w huv he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hne huv
      · exact hne huv.symm)
  exact h (by simpa [Hue] using C.colorable)

include hH in
theorem upper_colors (w : State t m) : H.Colorable (t+3+1) := by
  let d := Function.extend e (code s w) (fun _ => none)
  let C : H.Coloring (Option (Hue t)) := Coloring.mk
    (fun x => if x = e (cell w.l) then none else some (d x)) (by
      intro u v huv he
      split_ifs at he with h₁ h₂ h₃
      · exact huv.ne (h₁.trans h₂.symm)
      rcases conflict_of_map e hH w huv (Option.some.inj he) with ⟨hx,_⟩ | ⟨_,hy⟩
      · contradiction
      · contradiction)
  exact (by simpa [Hue] using C.colorable)

include hH in
theorem independent (hm : 0 < m) (i : Fin t) (x y : Fin m × Fin m) :
    ¬ H.Adj (e (cell (i,x))) (e (cell (i,y))) := by
  intro ha
  have hg := map_adj_apply.mp (hH ha)
  let z : Fin m := ⟨0,hm⟩
  let w : State t m :=
    ⟨(s.get i true,z,z),(s.get i false,z,z),(s.inj i).ne (by decide)⟩
  have hh : ¬w.active i := fun h => h.elim
    (fun he => s.avoid i true he.symm) (fun he => s.avoid i false he.symm)
  rcases hg with ⟨_,h⟩ | ⟨a,b,hab,ha',hb'⟩
  · apply h w
    simp [code, cell, State.entry, hh]
  · simp only [cell, Sum.inr.injEq] at ha' hb'
    subst a b
    exact hab rfl

theorem extract [Fintype α] (s : Spares t) (ht : 3 ≤ t) (hm : 0 < m) :
    ∃ H : SimpleGraph α, H ≤ (grid s m).map e ∧ Critical H (t+3) ∧ Joined e H := by
  let S : Set (SimpleGraph α) := {K | K ≤ (grid s m).map e ∧ ¬K.Colorable (t+3)}
  have hne : S.Nonempty := by
    refine ⟨_,le_rfl,fun hc => not_colorable s ht hm ?_⟩
    exact hc.of_hom (Embedding.map e _).toHom
  obtain ⟨H,⟨h₁,h₂⟩,hmin⟩ := S.toFinite.exists_minimal hne
  refine ⟨H,h₁,⟨?_,?_⟩,joined_of_not_colorable e h₁ h₂⟩
  · exact chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨upper_colors e h₁ (witness s ⟨0,by omega⟩ hm).some,h₂⟩
  · intro K hK
    by_contra h
    exact hK.not_ge (hmin ⟨hK.le.trans h₁,h⟩ hK.le)

section Count
open Finset
variable [Fintype α]

theorem card_darts (G : SimpleGraph α) :
    Fintype.card G.Dart = 2 * G.edgeSet.ncard := by
  rw [dart_card_eq_twice_card_edges, edgeFinset_card, Set.fintypeCard_eq_ncard]

theorem cell_injective : Function.Injective (cell (t := t) (m := m)) := by
  intro a b h
  simpa [cell] using h

theorem lower_count (hj : Joined e H) : t * (t-1) * m^4 ≤ 2 * H.edgeSet.ncard := by
  let A := (univ : Finset (Fin t)).offDiag
  let P := Fin m × Fin m
  let f : (↥A × P × P) → H.Dart := fun ⟨i,x,y⟩ =>
    ⟨(e (cell (i.val.1,x)),e (cell (i.val.2,y))),
      hj (i.val.1,x) (i.val.2,y) (mem_offDiag.mp i.property).2.2⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨i,j⟩,hij⟩,x,y⟩ ⟨⟨⟨a,b⟩,hab⟩,u,v⟩ h
    have h' := congrArg Dart.toProd h
    simpa [f, e.injective.eq_iff, cell, and_assoc, and_left_comm, and_comm] using h'
  have h := Fintype.card_le_of_injective f hf
  rw [card_darts] at h
  simp only [A, P, Fintype.card_prod, Fintype.card_coe, offDiag_card,
    card_univ, Fintype.card_fin] at h
  rw [Nat.mul_sub, mul_one, show m^4 = (m*m)*(m*m) by ring]
  exact h

include hH in
theorem upper_count (hm : 0 < m) :
    2 * H.edgeSet.ncard + t * m^4 ≤ (Fintype.card α)^2 := by
  let P := Fin m × Fin m
  let f : H.Dart ⊕ (Fin t × P × P) → α × α :=
    Sum.elim Dart.toProd (fun ⟨i,x,y⟩ => (e (cell (i,x)),e (cell (i,y))))
  have hf : Function.Injective f := by
    rintro (a|⟨i,x,y⟩) (b|⟨j,u,v⟩) h
    · exact congrArg Sum.inl (Dart.ext a b h)
    · have hh := a.adj
      change a.toProd = _ at h
      change H.Adj a.toProd.1 a.toProd.2 at hh
      rw [h] at hh
      exact (independent e hH hm j u v hh).elim
    · have hh := b.adj
      change _ = b.toProd at h
      change H.Adj b.toProd.1 b.toProd.2 at hh
      rw [← h] at hh
      exact (independent e hH hm i x y hh).elim
    · simp [f, e.injective.eq_iff, cell] at h
      grind
  have h := Fintype.card_le_of_injective f hf
  simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_darts] at h
  rw [sq, show m^4 = (m*m)*(m*m) by ring]
  exact h

end Count
end Erdos917
