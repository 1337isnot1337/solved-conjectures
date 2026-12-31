import HookAdvanceFrame
import HookAdvanceParity

/-!
# Equality forces all gaps into the common interior

The maximal score chosen in the interior only has to dominate
one set of scores supplied by the matching bound.
-/

namespace HookAudit.Gaps
open Finset Moves

variable {P H G : Finset ℕ} {N n : ℕ} {f : ℕ → ℕ}

theorem Swap.card_top (a : Swap G P H N f) :
    (fromTop G H N f).card = (H.filter fun b => N-b ∉ G).card := by
  apply card_image_of_injOn
  intro b hb c hc h
  change N-f b = N-f c at h
  apply a.inv.injective
  have := (a.hole b (mem_filter.mp hb).1).2
  have := (a.hole c (mem_filter.mp hc).1).2
  omega

theorem Swap.card_side (a : Swap G P H N f) :
    (fromSide G P f).card = (P.filter fun p => p ∉ G).card :=
  card_image_of_injective _ a.inv.injective

private theorem remain (tail : ∀ i ∈ G, i+2 ≤ n) {S : Finset ℕ} {t : ℕ}
    (low : ∀ i ∈ S, i ≤ t ∧ i ∉ G) (b : t ≤ n) :
    G.card + S.card + (offsets G t n).card ≤ n+1 := by
  let Z := (offsets G t n).image (fun i => t+i)
  have card : Z.card = (offsets G t n).card :=
    card_image_of_injOn fun _ _ _ _ h => Nat.add_left_cancel h
  have dis : Disjoint G S :=
    disjoint_left.mpr fun i h k => (low i k).2 h
  have sep : Disjoint (G ∪ S) Z := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨d,e⟩ := mem_filter.mp hj
    have := (mem_Icc.mp d).1
    rcases mem_union.mp hi with l|l
    · exact e l
    have := (low _ l).1
    omega
  have sub : G ∪ S ∪ Z ⊆ range (n+1) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with l|l
    · rcases mem_union.mp l with x|x
      · have := tail i x
        omega
      have := (low i x).1
      omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp l
    have := (mem_Icc.mp (mem_filter.mp hj).1).2
    omega
  have m := card_le_card sub
  rwa [card_union_of_disjoint sep,card_union_of_disjoint dis,card,card_range] at m

def interiorMarks (G P H : Finset ℕ) :=
  ∑ p ∈ P, (marks G H p).card

def markTotal (G P H : Finset ℕ) (N : ℕ) :=
  interiorMarks G P H + (H.filter fun b => N-b ∉ G).card +
    (P.filter fun p => p ∉ G).card + if N ∈ G then 0 else 1

theorem Frame.spanData (r : Frame P H N n) (sem : Closed G)
    (tail : ∀ i ∈ G, i+2 ≤ n) (assumeEq : n ≤ G.card + markTotal G P H N) :
    ∃ f, Swap G P H N f ∧
      SpanData G (offsets G (score H f) n) (fromTop G H N f) (fromSide G P f)
        N (n-score H f) := by
  obtain ⟨S,card,hit⟩ := scores (r.board G)
  have non := card_pos.mp ((Nat.zero_le _).trans_lt card)
  obtain ⟨g,mat,gmax⟩ := hit _ (max'_mem S non)
  obtain ⟨f,a,e⟩ := r.swap mat
  have low (i) (hi : i ∈ S) : i ≤ score H f ∧ i ∉ G := by
    refine ⟨by rw [e,gmax]; exact le_max' _ _ hi,?_⟩
    obtain ⟨h,m,rfl⟩ := hit i hi
    obtain ⟨k,c,eq⟩ := r.swap m
    rw [← eq]
    exact c.good sem (Subset.rfl)
  have bound := (r.area a).base
  have key := remain tail low (by omega)
  refine ⟨f,a,r.gains a sem tail ?_⟩
  rw [a.card_top,a.card_side]
  unfold markTotal interiorMarks at assumeEq
  omega

theorem Swap.score_even (a : Swap G P H N f)
    (small : ∀ j, 0 < j → j < N → j ∉ G → j%2 = 0) : score H f % 2 = 0 := by
  have aux (J : Finset ℕ) (s : J ⊆ H) : score J f % 2 = 0 := by
    induction J using Finset.induction_on with
    | empty => simp [score]
    | @insert i J h ih =>
      obtain ⟨p,u⟩ := insert_subset_iff.mp s
      have e : (f i-i)%2 = 0 := by
        rcases a.left i p with b|b
        · simp [b]
        have := (a.piv _ b.1).2
        exact small _ (by omega) (by omega) b.2.2
      rw [score,sum_insert h]
      have t := ih u
      unfold score at t
      omega
  exact aux H (Subset.rfl)

theorem Frame.outer (r : Frame P H N n) (sem : Closed G)
    (tail : Tail G n) (assumeEq : n ≤ G.card + markTotal G P H N) :
    ∀ i ∈ G, i+N < n := by
  obtain ⟨f,a,span⟩ := r.spanData sem (fun i hi => by
    have := (tail i hi).1
    omega) assumeEq
  let t := score H f
  let D := n-t
  have size : 3 ≤ N ∧ N ≤ D := span.size
  have eq : t+D = n := by unfold D at *; omega
  have good : t ∉ G := a.good sem (Subset.rfl)
  have third : D-2 ∈ offsets G t n := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by unfold D; omega⟩,?_⟩
    intro m
    have := (tail _ m).1
    omega
  rcases span.spacing third with ⟨e,all⟩|⟨e,d,parity⟩
  · intro i hi
    change D = N at e
    have ne : i ≠ t := fun z => good (z ▸ hi)
    by_contra! large
    have b := (tail i hi).1
    have m := (mem_filter.mp (all (i-t) (by omega) (by omega))).2
    exact m (by rw [show score H f+(i-t) = i by unfold t at *; omega]; exact hi)
  change D = N+1 at e
  change D%2 = 0 at d
  have m : t%2 = 0 := by
    apply a.score_even
    intro i lo hi no
    apply parity _ _ hi.ne
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,by change i ≤ D; omega⟩,sem.add _ good _ no⟩
  have g : t+(D-3) ∉ G := by
    intro h
    have := (tail _ h).2 (by omega)
    omega
  have k : D-3 ∈ offsets G t n :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by unfold D; omega⟩,g⟩
  have := parity _ k (by omega)
  omega

end HookAudit.Gaps
