import Conjectures.UlamMatching

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {A M : System V} {x : V} {s : ℕ}

theorem matching_cover (sub : M ⊆ A) (dis : Matching M)
    (large : ∀ N ⊆ A, Matching N → N.card ≤ M.card)
    {p : Finset V} (hp : p ∈ A) (pos : p.Nonempty) :
    ∃ v ∈ p, v ∈ M.biUnion id := by
  by_contra! h
  have apart : ∀ q ∈ M, Disjoint p q := by
    intro q hq
    exact disjoint_left.mpr fun v hv hv' => h v hv (mem_biUnion.mpr ⟨q,hq,hv'⟩)
  have free : p ∉ M := by
    intro hm
    obtain ⟨v,hv⟩ := pos
    exact disjoint_left.mp (apart p hm) hv hv
  have a := large _ (insert_subset hp sub) (dis.add apart)
  rw [card_insert_of_notMem free] at a
  omega

theorem StarBound.cover (h : StarBound A s) (t : Triple A) (x : V) :
    ∃ C : Finset V, C.card ≤ 2*s ∧ x ∉ C ∧
      ∀ e ∈ A, x ∈ e → ∃ y ∈ C, y ∈ e := by
  obtain ⟨M,sub,dis,large⟩ := maximum_matching (link A x)
  refine ⟨M.biUnion id,?_,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    have e : ∀ p ∈ M, (id p).card = 2 := fun _ hp => t.pair (sub hp)
    rw [sum_congr rfl e,sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (h x M sub dis)
  · intro hx
    obtain ⟨p,hp,m⟩ := mem_biUnion.mp hx
    exact (mem_link.mp (sub hp)).1 m
  · intro e he hx
    have m : e.erase x ∈ link A x :=
      mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hx⟩,rfl⟩
    obtain ⟨v,hv,hc⟩ := matching_cover sub dis large m
      (card_pos.mp (by rw [t.pair m]; decide))
    exact ⟨v,hc,(mem_erase.mp hv).2⟩

theorem StarBound.degree_le (h : StarBound A s) (t : Triple A) {d : ℕ}
    (top : ∀ p : Finset V, p.card = 2 → codegree A p ≤ d) (x : V) :
    degree A x ≤ 2*s*d := by
  obtain ⟨C,small,free,cover⟩ := h.cover t x
  let S (y : V) := A.filter fun e => ({x,y} : Finset V) ⊆ e
  have bound (y : V) (hy : y ∈ C) : (S y).card ≤ d :=
    top _ (card_pair (show x ≠ y from fun eq => free (eq.symm ▸ hy)))
  have sub : (A.filter fun e => x ∈ e) ⊆ C.biUnion S := by
    intro e he
    obtain ⟨m,hx⟩ := mem_filter.mp he
    obtain ⟨y,hy,hye⟩ := cover e m hx
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨m,insert_subset hx (singleton_subset_iff.mpr hye)⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum bound).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ small

end
end Ulam
