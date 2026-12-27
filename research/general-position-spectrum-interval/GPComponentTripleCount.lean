import GPComponentDefs

/-!
# Charging two attachments to distinct components

An attachment that is selected costs one vertex in its assigned clique.
The two charges can be added because the assigned cliques are different.
-/

namespace GPInterval.Rank.Pair.ComponentSplit
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {S X C F P Q : Finset V} {p q : V}

theorem exterior (split : ComponentSplit U X C F p q) (x : V) :
    x ∈ C ∪ F ↔ x ≠ q ∧ x ≠ p ∧ x ∉ X := by
  simp only [split.union, mem_erase, mem_sdiff, mem_univ, true_and]

theorem outside (split : ComponentSplit U X C F p q) :
    Disjoint X (C ∪ F) :=
  disjoint_left.mpr fun x hx h => ((split.exterior x).mp h).2.2 hx

theorem separate (split : ComponentSplit U X C F p q) :
    ∀ x ∈ X, ∀ y ∈ C ∪ F, ¬ U x y := by
  intro x hx y hy e
  obtain ⟨nq,np,nx⟩ := (split.exterior y).mp hy
  exact (split.cut.adj x hx y e).elim nx (fun h => h.elim np nq)

omit [Fintype V] in
private theorem charge {a n : ℕ} (bound : a ≤ n) (cost : p ∈ S → a < n) :
    a + (S ∩ {p}).card ≤ n := by
  by_cases hp : p ∈ S
  · have := cost hp
    have h := card_le_card (show S ∩ {p} ⊆ {p} from inter_subset_right)
    rw [card_singleton] at h
    omega
  have e : S ∩ {p} = ∅ := by
    ext x
    simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
    rintro ⟨h,rfl⟩
    exact hp h
  simpa [e] using bound

omit [Fintype V] in
private theorem assigned {H : Finset V} {n : ℕ} (dis : P ≠ Q)
    (bound : (S ∩ H).card ≤ n)
    (payP : P = H → p ∈ S → (S ∩ H).card < n)
    (payQ : Q = H → q ∈ S → (S ∩ H).card < n) :
    (S ∩ H).card + (if P = H then (S ∩ {p}).card else 0) +
      (if Q = H then (S ∩ {q}).card else 0) ≤ n := by
  by_cases ph : P = H
  · have qh : Q ≠ H := fun e => dis (ph.trans e.symm)
    simpa [ph, qh] using charge bound (payP ph)
  by_cases qh : Q = H
  · simpa [ph, qh] using charge bound (payQ qh)
  simpa [ph, qh] using bound

omit [Fintype V] in
private theorem budget (member : P ∈ ({X,C,F} : Finset (Finset V))) (n : ℕ) :
    n ≤ (if P = X then n else 0) + (if P = C then n else 0) +
      (if P = F then n else 0) := by
  simp only [mem_insert, mem_singleton] at member
  rcases member with h | h | h <;> rw [ite_eq_left h] <;> omega

theorem count (split : ComponentSplit U X C F p q) (S : Finset V)
    (hp : P ∈ ({X,C,F} : Finset (Finset V))) (hq : Q ∈ ({X,C,F} : Finset (Finset V)))
    (dis : P ≠ Q) (x c f : ℕ)
    (xb : (S ∩ X).card ≤ x) (cb : (S ∩ C).card ≤ c) (fb : (S ∩ F).card ≤ f)
    (xp : P = X → p ∈ S → (S ∩ X).card < x) (xq : Q = X → q ∈ S → (S ∩ X).card < x)
    (cp : P = C → p ∈ S → (S ∩ C).card < c) (cq : Q = C → q ∈ S → (S ∩ C).card < c)
    (fp : P = F → p ∈ S → (S ∩ F).card < f) (fq : Q = F → q ∈ S → (S ∩ F).card < f) :
    S.card ≤ c + f + x := by
  have sub : S ⊆ ((((S ∩ X) ∪ (S ∩ C)) ∪ (S ∩ F)) ∪ (S ∩ {p})) ∪ (S ∩ {q}) := by
    intro v hv
    simp only [mem_union, mem_inter, mem_singleton, hv, true_and]
    by_cases vq : v = q
    · exact .inr vq
    by_cases vp : v = p
    · exact .inl (.inr vp)
    by_cases vx : v ∈ X
    · exact .inl (.inl (.inl (.inl vx)))
    rcases mem_union.mp ((split.exterior v).mpr ⟨vq,vp,vx⟩) with vc | vf
    · exact .inl (.inl (.inl (.inr vc)))
    exact .inl (.inl (.inr vf))
  have h₀ := card_le_card sub
  have h₁ := card_union_le (S ∩ X) (S ∩ C)
  have h₂ := card_union_le ((S ∩ X) ∪ (S ∩ C)) (S ∩ F)
  have h₃ := card_union_le (((S ∩ X) ∪ (S ∩ C)) ∪ (S ∩ F)) (S ∩ {p})
  have h₄ := card_union_le ((((S ∩ X) ∪ (S ∩ C)) ∪ (S ∩ F)) ∪ (S ∩ {p})) (S ∩ {q})
  have ax := assigned dis xb xp xq
  have ac := assigned dis cb cp cq
  have af := assigned dis fb fp fq
  have bp := budget hp (S ∩ {p}).card
  have bq := budget hq (S ∩ {q}).card
  omega

end GPInterval.Rank.Pair.ComponentSplit
