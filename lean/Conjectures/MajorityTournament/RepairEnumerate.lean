module

public import Conjectures.MajorityTournament.RepairCheck

/-!
# Enumerating the displayed layouts

Display the violations and the tight rows. If these already cost at least
16, display the flags as well. Otherwise only singles are allowed. Sort
the rows by tag and sort colour names by a common numerical rank. Tied
ranks need no special handling since the list includes all such orders.
-/

@[expose] public section

namespace MajorityTournament.Repair

def rank (ts : List ℕ) (j : Color) : ℕ :=
  (ts.map fun t => if tint t == j then 8^(t/3) else 0).sum

def canonical (ts : List ℕ) : Bool :=
  (allowDouble ts || ts.all fun t => decide (t < 9)) &&
  decide (rank ts 0 ≤ rank ts 1) && decide (rank ts 1 ≤ rank ts 2)

/-- Sorted suffixes with lower bound `lo`, at most `k` entries, and
a total cost bounded by `budget`. -/
def tails : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | k+1, lo, budget =>
    [] :: (List.range 12).flatMap fun t =>
      if lo ≤ t ∧ weight t ≤ budget then
        (tails k t (budget - weight t)).map (t :: ·)
      else []

theorem in_tails {ts : List ℕ} {k lo budget : ℕ}
    (hcost : (ts.map weight).sum ≤ budget) (hlen : (ts.map weight).sum ≤ k)
    (hord : ts.Pairwise (· ≤ ·)) (hbound : ∀ t ∈ ts, lo ≤ t ∧ t < 12) :
    ts ∈ tails k lo budget := by
  induction ts generalizing k lo budget with
  | nil => cases k <;> simp [tails]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons] at hcost hlen
    have hpos : 0 < weight t := by unfold weight; split_ifs <;> decide
    obtain ⟨hl,ht⟩ := hbound t (by simp)
    obtain ⟨hmin,hsort⟩ := List.pairwise_cons.mp hord
    cases k with
    | zero => omega
    | succ k =>
      rw [tails]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, ?_⟩)
      rw [ite_eq_left (And.intro hl (show weight t ≤ budget by omega))]
      refine List.mem_map.mpr ⟨ts,ih (by omega) (by omega) hsort ?_,rfl⟩
      exact fun u hu => ⟨hmin u hu,(hbound u (List.mem_cons_of_mem _ hu)).2⟩

def rooted (t : ℕ) : List (List ℕ) :=
  ((tails 18 t (18 - weight t)).map (t :: ·)).filter canonical

def layouts : List (List ℕ) := (List.range 6).flatMap rooted

theorem in_layouts {ts : List ℕ} (hcost : (ts.map weight).sum ≤ 18)
    (hord : ts.Pairwise (· ≤ ·)) (hbound : ∀ t ∈ ts, t < 12)
    (hbad : ∃ t ∈ ts, t < 6) (hcan : canonical ts = true) :
    ts ∈ layouts := by
  cases ts with
  | nil => simp at hbad
  | cons t ts =>
    simp only [List.map_cons, List.sum_cons] at hcost
    obtain ⟨hmin,hsort⟩ := List.pairwise_cons.mp hord
    obtain ⟨u,hu,hsmall⟩ := hbad
    have ht : t < 6 := by
      rcases List.mem_cons.mp hu with rfl|h
      · exact hsmall
      · exact lt_of_le_of_lt (hmin u h) hsmall
    refine List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,List.mem_filter.mpr ⟨?_,hcan⟩⟩
    refine List.mem_map.mpr ⟨ts,in_tails (by omega) (by omega) hsort ?_,rfl⟩
    exact fun u hu => ⟨hmin u hu,hbound u (List.mem_cons_of_mem _ hu)⟩

def Solved (ts : List ℕ) : Prop := ∃ cert, check ts cert = true

theorem solved_cons {t : List ℕ} {ts : List (List ℕ)}
    (h : Solved t) (hs : ∀ u ∈ ts, Solved u) : ∀ u ∈ t :: ts, Solved u := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact h
  · exact hs _ hu

theorem solved_nil : ∀ u ∈ ([] : List (List ℕ)), Solved u := by simp

end MajorityTournament.Repair
