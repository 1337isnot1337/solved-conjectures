import StarEqualLowCover
import StarEqualLowCount
import StarEqualTwin

/-! # The high points and the host triples meeting just one of them -/

namespace Stars.Eleven.Light

variable {A : Type*} [DecidableEq A] [Fintype A] {E H : Finset (Finset A)} {V : Finset A}

/-- If all high points are pairwise adjacent, there are exactly four of
them. The six other points have clique degree six and at most two host
triples contain exactly one high point. -/
theorem low_reduction (s : Setup E H V) (ten : V.card = 10) (count : E.card = 16)
    (light : ∀ x ∈ V, linkDegree E {x} ≤ 7)
    (high : ∀ x ∈ V, 7 ≤ linkDegree E {x} → linkDegree H {x} = 11 ∧ (nbr E x).card = 6)
    (adj : ∀ x ∈ V, linkDegree E {x} = 7 → ∀ y ∈ V, linkDegree E {y} = 7 → y ≠ x → y ∈ nbr E x) :
    ∃ B : Finset A, B ⊆ V ∧ B.card = 4 ∧ (∀ x ∈ B, linkDegree E {x} = 7) ∧
      (∀ x ∈ V \ B, linkDegree E {x} = 6) ∧ (H.filter fun T => (T ∩ B).card = 1).card ≤ 2 := by
  let B := V.filter fun x => linkDegree E {x} = 7
  have sub : B ⊆ V := Finset.filter_subset _ _
  have top (x) (hx : x ∈ B) : linkDegree E {x} = 7 := (Finset.mem_filter.mp hx).2
  have rich (x) (hx : x ∈ B) := high x (sub hx) (top x hx).ge
  have low (x) (hx : x ∈ V \ B) : linkDegree E {x} ≤ 6 := by
    obtain ⟨hv, out⟩ := Finset.mem_sdiff.mp hx
    have ne : linkDegree E {x} ≠ 7 := fun h => out (Finset.mem_filter.mpr ⟨hv, h⟩)
    have := light x hv
    omega
  obtain ⟨p, hp, miss⟩ := Low.missed s ten rich
    (fun x hx => has_twin s (top x hx) (rich x hx).1 (rich x hx).2)
    (fun x hx y hy => adj x (sub hx) (top x hx) y (sub hy) (top y hy)) sub
  obtain ⟨four, six⟩ := Low.six_low s ten count sub top low hp miss
  have avoid := Low.fifteen_low s hp miss (six p hp)
  exact ⟨B, sub, four, top, six, Low.few_single s ten four (fun x hx => (rich x hx).1) avoid⟩

end Stars.Eleven.Light
