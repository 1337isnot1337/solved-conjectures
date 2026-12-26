import GPPairDefs

/-!
# Forcing a selected order while fixing one side

A sink move at a selected vertex of B or at q preserves all fixed
parts of the orientation. The proof adapts Bip.make_sink to these
constraints and reuses the weighted ordering argument.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A B H W : Finset V}
    {U D E F : Arcs V} {p q x : V} {r : V → ℕ}

omit [Fintype V] in
private theorem keep (cut : Cut U A B W p q r) (st : State U F A B W p q r D)
    (hx : x ∈ insert q B) (o : Orients U E) (same : Outside D E x)
    (sink : ∀ y, ¬ E x y) : State U F A B W p q r E := by
  have ax (v : V) (h : v ∈ A) : v ≠ x := by
    rintro rfl
    exact (mem_insert.mp hx).elim (fun e => cut.qa (e ▸ h)) (disjoint_left.mp cut.ab h)
  have wx (v : V) (h : v ∈ W) : v ≠ x := by
    rintro rfl
    exact (mem_insert.mp hx).elim (fun e => cut.qw (e ▸ h)) (disjoint_left.mp cut.bw.symm h)
  have keep (u v : V) (ne : u ≠ x) (d : D u v) : E u v := by
    by_cases vx : v = x
    · subst v
      exact ((o u x).2.2 ((st.o u x).1 d)).resolve_right (sink u)
    exact (same u v ne vx).mp d
  refine ⟨o, ⟨st.rank.lt, st.rank.onto, ?_, ?_⟩,
    fun u hu v hv => (same u v (wx u hu) (wx v hv)).symm.trans (st.fixed u hu v hv),
    fun u hu v hv e => keep u v (ax u hu) (st.out u hu v hv e),
    fun u hu e => keep u q (wx u hu) (st.sink u hu e)⟩
  · exact fun u hu v hv eq => keep u v (ax u hu) (st.rank.next _ hu _ hv eq)
  intro u v hv d
  have ne : u ≠ x := fun eq => sink v (eq ▸ d)
  exact st.rank.step u v hv ((same u v ne (ax v hv)).mpr d)

/-- Keep the maximum set for counting on the fixed side after forcing
a prescribed order on all selected edges in H. -/
theorem force (cut : Cut U A B W p q r) (st : State U F A B W p q r D)
    {t : ℕ} (hi : t ≤ score D) (miss : Bip.Missing U t) (sub : H ⊆ insert q B)
    (k : V → ℕ) (inj : ∀ u ∈ H, ∀ v ∈ H, k u = k v → u = v) :
    ∃ E S, State U F A B W p q r E ∧ General E S ∧ t < S.card ∧
      TransitiveOn E (S ∩ H) ∧
      ∀ x ∈ S ∩ H, ∀ y ∈ S ∩ H, E x y → k x < k y := by
  let P : Arcs V → Prop := fun E => State U F A B W p q r E ∧ t ≤ score E
  obtain ⟨E, ⟨state, big⟩, best⟩ := extremal U cut.sym H k inj P
    ⟨D, st, hi⟩ (fun _ h => h.1.o)
  obtain ⟨S, g, size⟩ := score_max E
  have high := big.lt_of_ne (miss E state.o).symm
  have tr := general_transitive state.o g
  refine ⟨E, S, state, g, by omega, fun _ a _ b _ c =>
    tr _ (inter_subset_left a) _ (inter_subset_left b) _ (inter_subset_left c), ?_⟩
  intro x hx y hy
  obtain ⟨xs, xh⟩ := mem_inter.mp hx
  obtain ⟨L, o, out, src, fresh⟩ := Track.make_source U (Bip.rev E) cut.sym
    (Bip.orients_rev cut.sym state.o) x S (Bip.general_rev g) xs
  have same : Outside E (Bip.rev L) x := fun a b ha hb => out b a hb ha
  have new := keep cut state (sub xh) (Bip.orients_rev cut.sym o) same src
  have bound : t ≤ score (Bip.rev L) := by
    have := score_bound (Bip.rev L) _ (Bip.general_rev fresh)
    have := card_erase_add_one xs
    omega
  exact best x xh (Bip.rev L) ⟨new, bound⟩ same
    (fun v e => ((new.o v x).2.2 e).resolve_right (src v)) y (mem_inter.mp hy).2

end GPInterval.Rank.Pair
