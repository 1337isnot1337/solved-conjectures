import TriangleEdgeBase

/-! Exact effect of removing a closed neighbourhood in a triangle-free graph. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

def rest (G : SimpleGraph V) (S : Finset V) (v : V) := S \ insert v (nb G S v)
def weight (G : SimpleGraph V) (S : Finset V) (v : V) := ∑ x ∈ nb G S v, d G S x

@[simp] theorem mem_rest :
    x ∈ rest G S v ↔ x ∈ S ∧ x ≠ v ∧ ¬G.Adj v x := by
  simp only [rest, mem_sdiff, mem_insert, mem_nb]
  tauto

theorem smaller (G : SimpleGraph V) (hv : v ∈ S) : rest G S v ⊂ S := by
  exact ⟨sdiff_subset, fun h => (mem_rest.mp (h hv)).2.1 rfl⟩

theorem away (h : G.Adj v x) : x ∉ rest G S v := fun k => (mem_rest.mp k).2.2 h

theorem outside (ht : G.CliqueFree 3) (vx : G.Adj v x)
    (xy : G.Adj x y) (hy : y ∈ S) (ne : y ≠ v) : y ∈ rest G S v :=
  mem_rest.mpr ⟨hy, ne, no_tri ht vx.symm xy⟩

theorem step_size (G : SimpleGraph V) (hv : v ∈ S) :
    #(rest G S v) + (d G S v + 1) = #S := by
  have sub : insert v (nb G S v) ⊆ S := insert_subset hv (filter_subset ..)
  have k := card_sdiff_add_card_eq_card sub
  have hn : v ∉ nb G S v := fun h => G.irrefl (mem_nb.mp h).2
  rw [card_insert_of_notMem hn] at k
  exact k

theorem d_rest (G : SimpleGraph V) (hx : x ∈ rest G S v) :
    d G (rest G S v) x + d G (nb G S v) x = d G S x := by
  have h : nb G (rest G S v) x = nb G (S \ nb G S v) x := by
    ext y
    simp only [mem_nb, mem_rest, mem_sdiff]
    constructor
    · rintro ⟨⟨a, _, c⟩, p⟩
      exact ⟨⟨a, fun k => c k.2⟩, p⟩
    · rintro ⟨⟨a, c⟩, p⟩
      exact ⟨⟨a, fun e => (mem_rest.mp hx).2.2 (e ▸ p.symm), fun k => c ⟨a, k⟩⟩, p⟩
  change #(nb _ _ _) + _ = _
  rw [h]
  exact d_split G (show nb G S v ⊆ S from filter_subset ..) x

theorem step_edges (ht : G.CliqueFree 3) (hv : v ∈ S) :
    e G (rest G S v) + weight G S v = e G S := by
  have hn : v ∉ nb G S v := fun h => G.irrefl (mem_nb.mp h).2
  have sub : insert v (nb G S v) ⊆ S := insert_subset hv (filter_subset ..)
  have star : e G (insert v (nb G S v)) = d G S v := by
    have root : d G (insert v (nb G S v)) v = d G S v :=
      d_same sub (fun y hy vy => mem_insert.mpr (.inr (mem_nb.mpr ⟨hy, vy⟩)))
    have leaf : ∀ y ∈ nb G S v, d G (insert v (nb G S v)) y = 1 := by
      intro y hy
      apply card_eq_one.mpr
      refine ⟨v, ?_⟩
      have vy := (mem_nb.mp hy).2
      ext z
      rw [mem_nb, mem_singleton]
      constructor
      · rintro ⟨hz, yz⟩
        rcases mem_insert.mp hz with e|e
        · exact e
        · exact (no_tri ht vy (mem_nb.mp e).2 yz).elim
      · rintro rfl
        exact ⟨mem_insert_self .., vy.symm⟩
    have a := sum_d G (insert v (nb G S v))
    rw [sum_insert hn, root, sum_const_nat leaf] at a
    unfold d at *
    omega
  have h := edges_split G sub
  rw [star, sum_insert hn] at h
  unfold rest weight
  omega

theorem step_alpha (G : SimpleGraph V) (hv : v ∈ S) :
    alpha G (rest G S v) + 1 ≤ alpha G S := by
  obtain ⟨I, hi, ind, eq⟩ := attain G (rest G S v)
  have k : v ∉ I := fun h => (mem_rest.mp (hi h)).2.1 rfl
  rw [eq, ← card_insert_of_notMem k]
  apply alpha_le (insert_subset hv (Subset.trans hi (smaller G hv).1))
  apply indep_iff.mpr
  intro x hx y hy
  rcases mem_insert.mp hx with rfl|x'
  · rcases mem_insert.mp hy with rfl|y'
    · exact G.irrefl
    · exact (mem_rest.mp (hi y')).2.2
  · rcases mem_insert.mp hy with rfl|y'
    · exact fun h => (mem_rest.mp (hi x')).2.2 h.symm
    · exact indep_iff.mp ind _ x' _ y'

theorem step (ht : G.CliqueFree 3) (hv : v ∈ S) {b : ℤ} (hb : 5 ≤ b) :
    score G b (rest G S v) + weight G S v + (2 - (d G S v : ℤ)) * b - 5 ≤ score G b S := by
  have e₁ : (e G (rest G S v) : ℤ) + weight G S v = e G S := by
    exact_mod_cast step_edges ht hv
  have n₁ : (#(rest G S v) : ℤ) + (d G S v + 1) = #S := by
    exact_mod_cast step_size G hv
  have a₁ : (alpha G (rest G S v) : ℤ) + 1 ≤ alpha G S := by
    exact_mod_cast step_alpha G hv
  unfold score
  rw [← e₁, ← n₁]
  linarith only [mul_le_mul_of_nonneg_left a₁ (show 0 ≤ 3 * b - 5 by omega)]

theorem positive_degree (hx : x ∈ S) (a : G.Adj v x) : 1 ≤ d G S v :=
  card_pos.mpr ⟨x, mem_nb.mpr ⟨hx, a⟩⟩

theorem two {v : V} (dv : d G S v = 2) (hx : x ∈ S) (vx : G.Adj v x) :
    ∃ y ∈ S, G.Adj v y ∧ y ≠ x ∧ nb G S v = {x, y} ∧ weight G S v = d G S x + d G S y := by
  have h : x ∈ nb G S v := mem_nb.mpr ⟨hx, vx⟩
  obtain ⟨y, hy, ne⟩ := Finset.exists_mem_ne (show 1 < #(nb G S v) from by change 1 < d G S v; omega) x
  have s : nb G S v = {x, y} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset h (singleton_subset_iff.mpr hy))
      (by rw [show #(nb G S v) = 2 from dv]; simp [ne.symm])
  exact ⟨y, (mem_nb.mp hy).1, (mem_nb.mp hy).2, ne, s, by simp [weight, s, ne.symm]⟩

def NoSquare (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ c ∈ S, ∀ f ∈ S,
    G.Adj a c → G.Adj a f → G.Adj b c → G.Adj b f → c = f

theorem NoSquare.down (h : NoSquare G S) (sub : T ⊆ S) : NoSquare G T :=
  fun a ha b hb e c hc f hf => h a (sub ha) b (sub hb) e c (sub hc) f (sub hf)

theorem NoSquare.drop (h : NoSquare G S) (hv : v ∈ S) (hx : x ∈ rest G S v) :
    d G S x ≤ d G (rest G S v) x + 1 := by
  have k : d G (nb G S v) x ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨na, xa⟩ := mem_nb.mp ha
    obtain ⟨nb', xb⟩ := mem_nb.mp hb
    obtain ⟨h₁, va⟩ := mem_nb.mp na
    obtain ⟨h₂, vb⟩ := mem_nb.mp nb'
    exact h x (mem_rest.mp hx).1 v hv (mem_rest.mp hx).2.1 a h₁ b h₂ xa xb va vb
  have := d_rest G hx
  omega

end
end TriangleFreeIndependenceRatio.Edge
