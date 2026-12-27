import GPPairChoice

/-!
# Selecting a terminal clique at its own score

Keep the first two vertices of the clique on the initial geodesic.
Orient its remaining vertices transitively, with all boundary arcs
pointing from the geodesic into that transitive part. The entire
clique is then in general position and has the maximum possible size.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {A X B : Finset V} {r : V → ℕ}

/-- A geodesic in the restriction costs all but two of its vertices. -/
private theorem on_path_bound (ord : PathOrder U A r) (sub : A ⊆ X)
    (rank : Ranked D A r A.card) : scoreOn D X ≤ (X \ A).card + 2 := by
  obtain ⟨S, sx, g, size⟩ := scoreOn_max D X
  have ranked : Ranked (restricted D X) A r A.card :=
    ⟨rank.lt, rank.onto, fun u hu v hv e => ⟨rank.next u hu v hv e, sub hu, sub hv⟩,
      fun u v hv e => rank.step u v hv e.1⟩
  have small : (S ∩ A).card ≤ 2 := by
    refine rank_count _ _ r 1 (show General (restricted D X) (S ∩ A) from
      fun _ hu _ hv _ hw => g _ (inter_subset_left hu) _ (inter_subset_left hv)
        _ (inter_subset_left hw)) ?_ ?_
    · intro u hu v hv w hw
      exact ranked_between _ _ _ _ ranked (inter_subset_right hu) (inter_subset_right hv)
        (inter_subset_right hw)
    intro j
    apply card_le_one_iff.mpr
    intro u v hu hv
    obtain ⟨hu, eu⟩ := mem_filter.mp hu
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    exact ord.inj _ (inter_subset_right hu) _ (inter_subset_right hv) (eu.trans ev.symm)
  have bound := card_le_card (sdiff_subset_sdiff_left A sx)
  have := card_inter_add_card_sdiff S A
  omega

private theorem within_tail (rank : Ranked D A r A.card) (tr : TransitiveOn D (X \ A))
    {x y : V} {n : ℕ} (yx : y ∈ X) (out : x ∉ A) (w : Walk (restricted D X) n x y) :
    y ∉ A ∧ (x = y ∨ D x y) := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = y := w
    exact ⟨out, .inl rfl⟩
  | succ n ih =>
    obtain ⟨v, ⟨edge, xx, vx⟩, tail⟩ := w
    have va : v ∉ A := fun h => out (rank.step _ _ h edge).1
    obtain ⟨ya, step⟩ := ih va tail
    refine ⟨ya, .inr ?_⟩
    rcases step with rfl | vy
    · exact edge
    exact tr _ (mem_sdiff.mpr ⟨xx, out⟩) _ (mem_sdiff.mpr ⟨vx, va⟩)
      _ (mem_sdiff.mpr ⟨yx, ya⟩) edge vy

variable [Fintype V]

/-- A selection containing exactly two path vertices and the entire
transitive tail is optimal if those two vertices see the whole tail. -/
private theorem two_and_tail (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U A r) (sub : A ⊆ X) (bx : B ⊆ X)
    (size : (B ∩ A).card = 2) (tail : X \ A ⊆ B) (cl : Clique U (X \ A))
    (all : ∀ a ∈ B ∩ A, ∀ b ∈ X \ A, U a b) :
    ∃ D, Orients U D ∧ scoreOn D X = B.card ∧ General (restricted D X) B := by
  obtain ⟨F, of', _, step⟩ := key_order sym loopless (fun _ => 0)
  have tr : TransitiveOn F (X \ A) := by
    intro u hu v _ w hw uv vw
    obtain ⟨ne, direct⟩ := step u v w uv vw
    exact direct (cl _ hu _ hw ne)
  obtain ⟨D, o, prep, rank⟩ := prepare_order U F ∅ A (X \ A) ⟨sym, by simp⟩ of'
    (fun _ h => ⟨notMem_empty _, (mem_sdiff.mp h).2⟩) tr r ord
  rw [empty_sdiff, empty_union] at prep
  have g : General (restricted D X) B := by
    rintro a ha b hb c hc ab bc ac ⟨i, j, left, right, short⟩
    have ni : i ≠ 0 := by rintro rfl; exact ab left
    have nj : j ≠ 0 := by rintro rfl; exact bc right
    have no (e : D a c) : False :=
      short 1 (by omega) ⟨c, ⟨e, bx ha, bx hc⟩, rfl⟩
    by_cases aa : a ∈ A
    · by_cases ca : c ∈ A
      · have ba : b ∈ A := by_contra fun out =>
          (within_tail rank prep.trans (bx hc) out right).1 ca
        have := two_lt_card_iff.mpr ⟨a,b,c,mem_inter.mpr ⟨ha,aa⟩,
          mem_inter.mpr ⟨hb,ba⟩, mem_inter.mpr ⟨hc,ca⟩,ab,ac,bc⟩
        omega
      exact no (prep.out _ aa _ ca (all _ (mem_inter.mpr ⟨ha,aa⟩)
        _ (mem_sdiff.mpr ⟨bx hc,ca⟩)))
    obtain ⟨ba, first⟩ := within_tail rank prep.trans (bx hb) aa left
    obtain ⟨ca, second⟩ := within_tail rank prep.trans (bx hc) ba right
    exact no (prep.trans _ (mem_sdiff.mpr ⟨bx ha,aa⟩) _ (mem_sdiff.mpr ⟨bx hb,ba⟩)
      _ (mem_sdiff.mpr ⟨bx hc,ca⟩) (first.resolve_left ab) (second.resolve_left bc))
  refine ⟨D, o, le_antisymm ?_ (scoreOn_bound D X B bx g), g⟩
  have eq : B \ A = X \ A := Subset.antisymm (sdiff_subset_sdiff_left _ bx)
    (fun _ h => mem_sdiff.mpr ⟨tail h, (mem_sdiff.mp h).2⟩)
  have high := on_path_bound ord sub rank
  have sum := card_inter_add_card_sdiff B A
  rw [eq] at sum
  omega

/-- The terminal clique is a maximum general position set in X. -/
theorem dual_clique (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U X r) (sub : B ⊆ X)
    (suffix : ∀ x ∈ X, x ∈ B ↔ X.card - B.card ≤ r x)
    (cl : Clique U B) (big : 2 ≤ B.card) :
    ∃ D, Orients U D ∧ scoreOn D X = B.card ∧ General (restricted D X) B := by
  let k := X.card - B.card + 2
  let A := before X r k
  have bound := card_le_card sub
  obtain ⟨size, _, path⟩ := path_parts ord (show k ≤ X.card by unfold k; omega)
  have tail : X \ A ⊆ B := by
    intro x hx
    obtain ⟨xx, xa⟩ := mem_sdiff.mp hx
    apply (suffix _ xx).mpr
    exact le_of_not_gt fun lt => xa (mem_filter.mpr ⟨xx, by unfold k; omega⟩)
  have eq : B \ A = X \ A := Subset.antisymm (sdiff_subset_sdiff_left _ sub)
    (fun _ h => mem_sdiff.mpr ⟨tail h, (mem_sdiff.mp h).2⟩)
  have two : (B ∩ A).card = 2 := by
    have sum := card_inter_add_card_sdiff B A
    rw [eq] at sum
    change (X \ A).card = X.card - k at size
    unfold k at size
    omega
  refine two_and_tail sym loopless path (filter_subset _ _) sub two tail
    (fun _ h _ h' => cl _ (tail h) _ (tail h')) ?_
  intro a ha b hb
  exact cl _ (inter_subset_left ha) _ (tail hb)
    (fun e => (mem_sdiff.mp hb).2 (e ▸ inter_subset_right ha))

/-- Orient a traceable side of order at least two as a single geodesic. -/
theorem dual_two (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U X r) (big : 2 ≤ X.card) :
    ∃ D, Orients U D ∧ scoreOn D X = 2 := by
  obtain ⟨B, sub, size⟩ := exists_subset_card_eq big
  obtain ⟨D, o, exactSize, _⟩ := two_and_tail sym loopless ord (Subset.refl _)
    sub (by rwa [inter_eq_left.mpr sub]) (by simp) (by simp [Clique]) (by simp)
  exact ⟨D, o, exactSize.trans size⟩

end GPInterval.Rank.Pair
