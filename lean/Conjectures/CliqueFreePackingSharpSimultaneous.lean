import Conjectures.CliqueFreePackingSharpLocation

/-! One outcome meeting every test. A read via the cutoff can reach
one more board beyond a tested neighbor, followed by the center of
the group. Thus disjointness holds beyond radius six. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V A S : Type} [Fintype B] [DecidableEq B] {k : ℕ} {G : SimpleGraph V}
    {D : B → Board k V} {s b : B}

private def around [Fintype A] (G : SimpleGraph V) (D : B → Board k V) (loc : A → B) (b : B) :=
  univ.filter fun j => loc j ∈ reach (closed G D) 3 b

private theorem separated [Fintype A] (loc : A → B) (far : s ∉ reach (closed G D) 6 b) :
    Disjoint (around G D loc b) (around G D loc s) :=
  disjoint_left.mpr fun _ hb hs => far (reach_join (mem_filter.mp hb).2
    (reach_reverse (fun _ _ => closed_sym) (mem_filter.mp hs).2))

variable [Fintype V] [DecidableEq V] {f : Weights B k V} {q d : Cell B k V → ℝ}
    {F : Finset (Finset (Cell B k V))} {π : S → ℝ} {M mark Z : Cell B k V → (↥F → S) → ℝ}
    {a : Rates} {U μ p g ε : ℝ} {Δ : ℕ}

private theorem center_reach (center : ↥F → Cell B k V)
    (hc : ∀ j : ↥F, j.val ⊆ trimmed G D (center j))
    (hu : 0 < U) (hr : 0 < a.R) {i : Cell B k V} (hi : i.1 ∈ closed G D b)
    {j : ↥F} (hj : j ∈ affectedBy (trimmed G D) f.x U a.R F i) :
    j ∈ around G D (fun l => (center l).1) b := by
  have step : ∃ y ∈ j.val, y.1 ∈ closed G D i.1 := by
    rcases mem_affectedBy.mp hj with member|cutoff
    · exact ⟨i,member,closed_self _ _ _⟩
    have ht := (div_pos hr hu).trans_le cutoff
    have ne : (trimmed G D i ∩ j.val).Nonempty := by
      by_contra hn
      rw [load,mass,not_nonempty_iff_eq_empty.mp hn,sum_empty] at ht
      exact lt_irrefl _ ht
    obtain ⟨y,hy⟩ := ne
    obtain ⟨e,e'⟩ := mem_inter.mp hy
    exact ⟨y,e',neighbor_near e⟩
  obtain ⟨y,hy,e⟩ := step
  have last := closed_sym (neighbor_near (hc j hy))
  exact mem_filter.mpr ⟨mem_univ _,reach_next.mpr ⟨i.1,hi,
    reach_next.mpr ⟨y.1,e,reach_next.mpr ⟨_,last,mem_singleton_self _⟩⟩⟩⟩

variable [Fintype S] [Nonempty S]

theorem simultaneous (safe : Safety D f q a U μ)
    (ld : LocalData (trimmed G D) D f q d (covered F) π M mark a ε U)
    (hg : Groups (trimmed G D) f.x p g F)
    (read : ReadsGroups (trimmed G D) f U a.R F M mark)
    (h : Raw F π Z U) (hw : ∀ i, 0 ≤ f.w i)
    (small : (k:ℝ)^2*tailBase U μ a.E ≤ 1) (degree : ∀ b, (closed G D b).card ≤ Δ)
    (err : 4*((Δ:ℝ)^6+1)*boardMiss k U μ a.E ≤ 1) :
    ∃ u, ∀ b, Sharp.boardGood G D f q M mark Z π a b u := by
  choose center hc using fun j : ↥F => (hg.eligible _ j.property).center
  let loc := fun j => (center j).1
  have hu : 0 < U := by linarith only [safe.tails.large]
  refine joint h.nonneg h.total ld.rare.nonneg (fun i => (ld.rare.lt_one i).le)
    (Sharp.boardGood G D f q M mark Z π a)
    (around G D loc) (around G D Prod.fst) (reach (closed G D) 6) (Δ^6)
    (reach_card degree _) (fun _ _ far => ⟨separated loc far,separated Prod.fst far⟩) ?_ ?_
  · intro b u v groups flags
    refine Location.transfer ?_ ?_ ?_
    · intro s hs i hi
      exact flags i (mem_filter.mpr ⟨mem_univ _,reach_next.mpr ⟨s,hs,
        reach_next.mpr ⟨i.1,hi,reach_self (closed_self G D) 1 _⟩⟩⟩)
    · intro i hi
      exact read i _ _ fun j hj => groups j (center_reach center hc hu ld.rates.load hi hj)
    intro i hi
    have e : i.1 ∈ closed G D b := by rw [(supported_iff.mp hi).1]; exact closed_self _ _ _
    exact h.member i _ _ fun j hj => groups j
      (center_reach (f:=f) center hc hu ld.rates.load e
        (mem_affectedBy.mpr (Or.inl (mem_memberOf.mp hj))))
  intro b
  rw [Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_left (board_tail safe ld hg read h hw small b)
    (by positivity)).trans err

end
end CliqueFreePacking.Sharp
