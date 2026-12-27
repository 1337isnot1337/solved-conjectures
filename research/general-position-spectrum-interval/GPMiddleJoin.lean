import GPTwinPath
import GPMiddleForce

/-!
# Prepending the interior of the separated block in reverse order

Choose y next to q and keep it off the path. Read the rest of X from
y back to p, then follow an outside path from p. Every neighbour of y
on that path is at or before p. Exits before p have to go to y or q.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
  {X P : Finset V} {y p q : V} {t : ℕ} {r s : V → ℕ}

theorem GapPath.piece (path : GapPath U t r X p q) (_sym : ∀ u v, U u v ↔ U v u) :
    ∃ y, y ∈ X ∧ r y + 1 = r q ∧ U y q ∧ HasPath U X := by
  have := path.pq
  obtain ⟨y, hy, ry⟩ := path.ord.onto (r q - 1) (by have := path.lt q; rw [card_univ]; omega)
  refine ⟨y, (path.inside y).mpr (by omega), by omega,
    path.ord.next y hy q (mem_univ _) (by omega), _,
    middle_order path.ord X (r p+1) (r q) path.pq.le (path.lt q).le ?_⟩
  intro z
  rw [path.inside]
  omega

private def prep (X : Finset V) (r s : V → ℕ) (y v : V) : ℕ :=
  if v ∈ X then r y - 1 - r v else X.card - 1 + s v

private theorem joined (path : GapPath U t r X p q) (sym : ∀ u v, U u v ↔ U v u)
    (hy : y ∈ X) (last : r y + 1 = r q) (ord : PathOrder U P s) (dis : Disjoint X P)
    (hp : p ∈ P) (first : s p = 0) :
    PathOrder U (X.erase y ∪ P) (prep X r s y) := by
  have card := path.card
  have size := card_union_of_disjoint (Disjoint.mono_left (erase_subset y X) dis)
  have one := card_erase_add_one hy
  have upper (v : V) (hv : v ∈ X.erase y) : r p < r v ∧ r v < r y := by
    have := (path.inside v).mp (mem_of_mem_erase hv)
    have neq : r v ≠ r y := fun e => (mem_erase.mp hv).1 (path.ord.inj v (mem_univ _) y (mem_univ _) e)
    omega
  have onX (v : V) (hv : v ∈ X.erase y) :
      prep X r s y v = r y - 1 - r v :=
    ite_eq_left (mem_of_mem_erase hv)
  have onP (v : V) (hv : v ∈ P) :
      prep X r s y v = X.card - 1 + s v :=
    ite_eq_right (disjoint_right.mp dis hv)
  constructor
  · intro v hv
    rcases mem_union.mp hv with hx | hv
    · rw [onX v hx]
      have := upper v hx
      omega
    rw [onP v hv]
    have := ord.lt v hv
    omega
  · intro i hi
    by_cases small : i < X.card - 1
    · obtain ⟨v, _, rv⟩ := path.ord.onto (r y - 1 - i) (by
        rw [card_univ]
        have := path.lt y
        omega)
      have ne : v ≠ y := fun eq => by subst v; omega
      have h : v ∈ X.erase y := mem_erase.mpr ⟨ne, (path.inside v).mpr (by omega)⟩
      exact ⟨v, mem_union_left _ h, by rw [onX _ h]; omega⟩
    obtain ⟨v, hv, rv⟩ := ord.onto (i - (X.card - 1)) (by omega)
    exact ⟨v, mem_union_right _ hv, by rw [onP v hv]; omega⟩
  · intro u hu v hv eq
    rcases mem_union.mp hu with h | h <;> rcases mem_union.mp hv with g | g
    · rw [onX u h, onX v g] at eq
      have := upper u h
      have := upper v g
      exact path.ord.inj _ (mem_univ _) _ (mem_univ _) (by omega)
    · rw [onX u h, onP v g] at eq
      have := upper u h
      omega
    · rw [onP u h, onX v g] at eq
      have := upper v g
      omega
    rw [onP u h, onP v g] at eq
    exact ord.inj u h v g (by omega)
  intro u hu v hv next
  rcases mem_union.mp hu with h | h <;> rcases mem_union.mp hv with g | g
  · rw [onX u h, onX v g] at next
    have := upper u h
    have := upper v g
    exact (sym v u).mp (path.ord.next _ (mem_univ _) _ (mem_univ _) (by omega))
  · rw [onX u h, onP v g] at next
    have := upper u h
    rw [ord.inj v g p hp (by omega)]
    exact (sym p u).mp (path.ord.next _ (mem_univ _) _ (mem_univ _) (by omega))
  · rw [onP u h, onX v g] at next
    have := upper v g
    omega
  rw [onP u h, onP v g] at next
  exact ord.next u h v g (by omega)

theorem GapPath.append (path : GapPath U t r X p q) (sym : ∀ u v, U u v ↔ U v u)
    (hy : y ∈ X) (last : r y + 1 = r q) (ord : PathOrder U P s) (dis : Disjoint X P)
    (hp : p ∈ P) (first : s p = 0) : HasPath U (X.erase y ∪ P) :=
  ⟨_, joined path sym hy last ord dis hp first⟩

/-- Traversing the interior to p before following P prevents an earlier
exit unless it goes straight to q. -/
theorem GapPath.gate (path : GapPath U t r X p q) (m : MissingDegree U t)
    (hy : y ∈ X) (last : r y + 1 = r q) (ord : PathOrder U P s) (dis : Disjoint X P)
    (hp : p ∈ P) (first : s p = 0) (qa : q ∉ P)
    (capEq : GPInterval.cap U (insert y ((univ \ X) \ P)) = t) :
    ¬ ContainsP3 U ((univ \ X) \ P) := by
  intro bad
  let A := X.erase y ∪ P
  have ya : y ∉ A := by simp [A, disjoint_left.mp dis hy]
  have qx := path.ear.qx
  have qo : q ∉ A := by simp [A, qx, qa]
  have comp : univ \ A = insert y ((univ \ X) \ P) := by
    ext z
    by_cases eq : z = y
    · subst z
      simp [ya]
    simp [A, eq]
  have hbad : ContainsP3 U ((univ \ A).erase y) := by
    rw [comp, erase_insert (by simp [hy])]
    exact bad
  have off {v : V} (out : v ∉ A) (ne : v ≠ y) (x : V) (hx : x ∈ X) (edge : U x v) :
      v = q := by
    rcases path.ear.adj x hx v edge with h | h | h
    · exact (out (mem_union_left _ (mem_erase.mpr ⟨ne, h⟩))).elim
    · subst v
      exact (out (mem_union_right _ hp)).elim
    exact h
  have only (v : V) (h : v ∈ univ \ A) : U y v ↔ v = q := by
    refine ⟨fun e => off (mem_sdiff.mp h).2 (fun he => m.loopless y (he ▸ e)) y hy e, ?_⟩
    rintro rfl
    exact path.ord.next _ (mem_univ _) _ (mem_univ _) last
  have := path.card
  have := (path.inside y).mp hy
  have head (v : V) (hv : v ∈ A) (zero : prep X r s y v = 0) : U y v := by
    apply (m.sym _ _).mp
    apply path.ord.next _ (mem_univ _) _ (mem_univ _)
    rcases mem_union.mp hv with hx | hv
    · obtain ⟨ne, hx⟩ := mem_erase.mp hx
      have := (path.inside v).mp hx
      have neq : r v ≠ r y := fun h => ne (path.ord.inj _ (mem_univ _) _ (mem_univ _) h)
      simp [prep, hx] at zero
      omega
    simp only [prep, ite_eq_right (disjoint_right.mp dis hv)] at zero
    rw [ord.inj v hv p hp (by omega)]
    omega
  have joinedPath := joined path m.sym hy last ord dis hp first
  apply m.miss
  rw [← capEq, ← comp]
  refine middle_gate m.sym m.loopless joinedPath ya qo head only ?_ hbad
  intro a ha edge b hb w out wy bw
  rcases mem_union.mp hb with hx | h
  · exact .inr (off out wy b (mem_of_mem_erase hx) bw)
  left
  have bval : prep X r s y b = X.card - 1 + s b := ite_eq_right (disjoint_right.mp dis h)
  rw [bval]
  rcases path.ear.adj y hy a edge with h | h | h
  · have := (path.inside a).mp h
    rw [prep, ite_eq_left h]
    omega
  · subst a
    rw [prep, ite_eq_right path.ear.px, first]
    omega
  exact (qo (h ▸ ha)).elim

end GPInterval.Rank.Pair.Gap
