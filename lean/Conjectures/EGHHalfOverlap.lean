import Conjectures.EGHHalfOverlapUniform

/-! The full existence range for regular successors and the original
Erdős–Galvin–Hajnal Problem 11 at the second uncountable cardinal. -/

namespace EGHHalfOverlap
open Cardinal
open scoped Classical
noncomputable section

theorem regular_successor (κ : Cardinal.{0}) (hκ : κ.IsRegular)
    (V C : Type) (hv : #V = Order.succ κ) (hc : #C = κ)
    {r i : ℕ} (hr : 3 ≤ r) (hi : r ≤ 2*i) :
    ∃ E : Set (Finset V), #E = Order.succ κ ∧ (∀ P ∈ E, P.card = r) ∧
      (∀ P ∈ E, ∀ Q ∈ E, P ≠ Q → (P ∩ Q).card ≤ i) ∧
      (∃ c : V → C, Proper E c) ∧ ∀ D : Type, #D < κ → ¬∃ c : V → D, Proper E c := by
  let K := (Order.succ κ).ord.ToType
  let I := κ.ord.ToType
  have hh : #K = Order.succ κ := mk_ord_toType _
  have hh' : #I = κ := mk_ord_toType _
  have he : #V = #(K × I) := by
    rw [hv,mk_prod,lift_id,lift_id,hh,hh',mul_eq_max (hκ.aleph0_le.trans (Order.le_succ _))
      hκ.aleph0_le,max_eq_left (Order.le_succ _)]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  obtain ⟨p⟩ := Cardinal.eq.mp (hh'.trans hc.symm)
  let d := SquareBracket.initial κ hκ
  obtain ⟨F,hF⟩ := instructions d (SquareBracket.successor_regular κ hκ)
  obtain ⟨E,hE,hsize,hov,⟨f,hf⟩,hl⟩ :=
    uniform d e hF hr (n := (r+1)/2) (by omega) (by omega)
  refine ⟨E,hE.trans hh,hsize,fun P hp Q hq hn => (hov _ hp _ hq hn).trans (show (r+1)/2 ≤ i by omega),
    ⟨p ∘ f,?_⟩,fun D hd => hl D (hd.trans_eq hh'.symm)⟩
  intro P hp
  obtain ⟨x,hx,y,hy,hxy⟩ := hf P hp
  exact ⟨x,hx,y,hy,fun h => hxy (p.injective h)⟩

abbrev Vertices := (Cardinal.aleph.{0} 2).out
abbrev Colors := (Cardinal.aleph.{0} 1).out

/-- The infinite construction works uniformly in n and needs no additional hypotheses. -/
theorem uniform_half_overlap (n : ℕ) (hn : 2 ≤ n) :
    ∃ E : Set (Finset Vertices), #E = ℵ_ 2 ∧
      (∀ e ∈ E, e.card = 2*n) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ n) ∧
      (∃ c : Vertices → Colors, Proper E c) ∧
      ¬∃ c : Vertices → ℕ, Proper E c := by
  have he : Order.succ (ℵ_ 1 : Cardinal.{0}) = ℵ_ 2 := by rw [succ_aleph,one_add_one_eq_two]
  obtain ⟨E,hE,hsize,hov,hp,hl⟩ := regular_successor _ isRegular_aleph_one Vertices Colors
    ((mk_out _).trans he.symm) (mk_out _) (r := 2*n) (by omega) (i := n) le_rfl
  exact ⟨E,hE.trans he,hsize,hov,hp,hl ℕ (by rw [mk_nat,← succ_aleph0];exact Order.lt_succ _)⟩

end
end EGHHalfOverlap
