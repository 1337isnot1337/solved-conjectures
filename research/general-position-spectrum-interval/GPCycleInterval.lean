import GPCycleBands

/-!
# Two representatives together with all extra copies

Orient the representatives as a directed path with an additional arc
from the first to the last. Every extra copy is a source. A shortest
walk to the last representative cannot use the second internally.
-/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m : ℕ} (C : Cycle V m) {u v w : V}

def shortcut : Arcs V := C.patched (fun i => i+1 < m) (fun _ => True)

/-- Arcs between representatives advance one position or use the shortcut. -/
private theorem shortcut_step (hu : C.Main u) (uv : C.shortcut u v) :
    C.Main v ∧ (C.pos u + 1 = C.pos v ∨ C.pos u = 0 ∧ C.pos v + 1 = m) := by
  rcases uv.2 with ⟨_,hv,next⟩ | ⟨out,_⟩ | ⟨_,bad⟩
  · refine ⟨hv,?_⟩
    have := C.lt u
    have := C.lt v
    unfold Next at next
    omega
  · exact (out hu).elim
  exact (bad trivial).elim

private theorem target (uv : C.shortcut u v) : C.Main v := by
  rcases uv.2 with h | ⟨out,_⟩ | ⟨_,bad⟩
  · exact h.2.1
  · exact (C.one_main uv.1).resolve_left out
  exact (bad trivial).elim

/-- From any vertex at position zero the last representative is adjacent
in the forward direction. -/
theorem shortcut_end (hu : C.pos u = 0) : C.shortcut u (C.rep (m-1)) := by
  have := C.hm
  have last := C.at_rep (m-1) (by omega)
  have e : Next m (C.pos (C.rep (m-1))) (C.pos u) := .inr ⟨by omega,hu⟩
  refine ⟨.inr e,?_⟩
  by_cases main : C.Main u
  · exact .inl ⟨main,C.main_rep (by omega),.inr ⟨e,by omega⟩⟩
  exact .inr (.inl ⟨main,trivial⟩)

private theorem sink_last (arc : C.shortcut (C.rep (m-1)) v) : False := by
  have := C.hm
  have := C.lt v
  have := C.at_rep (m-1) (by omega)
  have := (C.shortcut_step (C.main_rep (by omega)) arc).2
  omega

/-- A predecessor at position zero can go straight to the end. The other
possible predecessor is an extra copy at position two and can skip ahead
to position three. -/
private theorem avoid_second (ne : u ≠ C.rep 1)
    (bet : Between C.shortcut u (C.rep 1) (C.rep (m-1))) : False := by
  have := C.hm
  have second := C.at_rep 1 (by omega)
  have last := C.at_rep (m-1) (by omega)
  obtain ⟨i,j,p,q,short⟩ := bet
  cases i with
  | zero => exact ne p
  | succ i =>
    obtain ⟨a,pa,arc⟩ := Two.last_arc p
    have adj := arc.1
    unfold graph Next at adj
    cases j with
    | zero =>
      have := congrArg C.pos (show C.rep 1 = C.rep (m-1) from q)
      omega
    | succ j =>
      by_cases first : C.pos a = 0
      · have e : Walk C.shortcut 1 a (C.rep (m-1)) := ⟨_,C.shortcut_end first,rfl⟩
        exact short (i+1) (by omega) (Two.append pa e)
      have two : C.pos a = 2 := by omega
      have extra : ¬ C.Main a := by
        intro main
        have := (C.shortcut_step main arc).2
        omega
      obtain ⟨b,ab,tail⟩ := q
      obtain ⟨hb,step⟩ := C.shortcut_step (C.main_rep (by omega)) ab
      cases j with
      | zero =>
        have := congrArg C.pos (show b = C.rep (m-1) from tail)
        omega
      | succ j =>
        obtain ⟨c,bc,rest⟩ := tail
        have := (C.shortcut_step hb bc).2
        have ac : C.shortcut a c := ⟨.inl (.inl (by omega)),.inr (.inl ⟨extra,trivial⟩)⟩
        exact short (i+(j+1)) (by omega)
          (Two.append pa (show Walk C.shortcut (j+1) a _ from ⟨c,ac,rest⟩))

private theorem lower_general {S : Finset V}
    (sel : ∀ x ∈ S, x = C.rep 1 ∨ x = C.rep (m-1) ∨ ∀ v, ¬C.shortcut v x) :
    General C.shortcut S := by
  intro x _ y hy z hz xy yz _ bet
  have ⟨i,j,p,q,_⟩ := bet
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by
    rintro rfl
    exact xy p)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by
    rintro rfl
    exact yz q)
  obtain ⟨a,_,ay⟩ := Two.last_arc p
  obtain ⟨b,_,bz⟩ := Two.last_arc q
  obtain ⟨c,yc,_⟩ := q
  rcases sel y hy with rfl | rfl | src
  · rcases sel z hz with rfl | rfl | src
    · exact yz rfl
    · exact C.avoid_second xy bet
    · exact src b bz
  · exact C.sink_last yc
  exact src a ay

/-- When both neighbours are singletons, the first representative is a source. -/
private theorem source_first (h1 : C.Single 1) (hm1 : C.Single (m-1)) (v : V) :
    ¬C.shortcut v (C.rep 0) := by
  intro edge
  have := C.hm
  have first := C.at_rep 0 (by omega)
  have sing : C.Single (C.pos v) := by
    have adj := edge.1
    unfold graph Next at adj
    rcases (show C.pos v = 1 ∨ C.pos v = m-1 by omega) with h | h
    · rwa [h]
    rwa [h]
  have := (C.shortcut_step (sing v rfl) edge).2
  omega

/-- Select every extra copy, the second representative and the last.
Select the first as well when both its neighbours are singletons. -/
theorem shortcut_lower [Fintype V] : C.extra.card + 2 ≤ score C.shortcut ∧
    (C.Single 1 → C.Single (m-1) → C.extra.card + 3 ≤ score C.shortcut) := by
  classical
  have := C.hm
  have first := C.at_rep 0 (by omega)
  have second := C.at_rep 1 (by omega)
  have last := C.at_rep (m-1) (by omega)
  have main (i : ℕ) (hi : i < m) : C.rep i ∉ C.extra :=
    fun h => C.mem_extra.mp h (C.main_rep hi)
  let L := insert (C.rep 1) (insert (C.rep (m-1)) C.extra)
  have dist : C.rep 1 ≠ C.rep (m-1) := fun eq => by
    have := congrArg C.pos eq
    omega
  have size : L.card = C.extra.card + 2 := by
    have h : C.rep 1 ∉ insert (C.rep (m-1)) C.extra := by
      simp only [mem_insert,not_or]
      exact ⟨dist,main 1 (by omega)⟩
    unfold L
    rw [card_insert_of_notMem h, card_insert_of_notMem (main _ (by omega))]
  have sel : ∀ x ∈ L, x = C.rep 1 ∨ x = C.rep (m-1) ∨ ∀ v, ¬C.shortcut v x := by
    intro x hx
    simp only [L,mem_insert] at hx
    exact hx.imp_right (Or.imp_right (fun h _ e => C.mem_extra.mp h (C.target e)))
  refine ⟨by rw [←size]; exact score_bound _ L (C.lower_general sel), ?_⟩
  intro h1 hm1
  have missing : C.rep 0 ∉ L := by
    simp only [L,mem_insert,not_or]
    refine ⟨?_,?_,main _ (by omega)⟩ <;> intro eq <;> have := congrArg C.pos eq <;> omega
  have size' : (insert (C.rep 0) L).card = C.extra.card + 3 := by
    rw [card_insert_of_notMem missing, size]
  rw [←size']
  apply score_bound
  apply C.lower_general
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact .inr (.inr (C.source_first h1 hm1))
  exact sel x hx

end GPInterval.Copies.Cycle

/-! # Exact scores from the shortcut orientation -/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m : ℕ} [Fintype V] (C : Cycle V m)

/-- Removing either endpoint from the representative path leaves a geodesic.
At equality all vertices outside this geodesic must be selected. -/
private theorem shortcut_cover {S : Finset V} (gen : General C.shortcut S)
    (r : ℕ) (endpt : r = 0 ∨ r = m-1) :
    S.card ≤ Fintype.card V - m + 3 ∧
      (Fintype.card V - m + 2 < S.card → ∀ x, C.pos x = r ∨ ¬ C.Main x → x ∈ S) := by
  classical
  have := C.hm
  let P := (range m).erase r
  have lt : ∀ i ∈ P, i < m := fun i hi => mem_range.mp (mem_erase.mp hi).2
  have small : (S ∩ P.image C.rep).card ≤ 2 := by
    apply C.path_count _ _ gen P lt
    intro i hi j _ k hk ij jk
    have km := lt _ hk
    have neq := (mem_erase.mp hi).1
    have neq' := (mem_erase.mp hk).1
    have cut : ∃ b, b+1 < m ∧ (k ≤ b ∨ b < i) := by
      rcases endpt with h | h
      · exact ⟨0, by omega, .inr (by omega)⟩
      exact ⟨k, by omega, .inl le_rfl⟩
    obtain ⟨b,bm,side⟩ := cut
    exact C.patched_between (fun t => t+1 < m) (fun _ => True)
      ij jk km (fun t ht => by omega) (by omega) bm side
  have card : (P.image C.rep).card = m-1 := by
    rw [card_image_of_injOn]
    · unfold P
      rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range]
    exact fun i hi j hj h => C.inj_rep (lt i hi) (lt j hj) h
  have sum := card_union_add_card_inter S (P.image C.rep)
  have all := card_le_univ (S ∪ P.image C.rep)
  refine ⟨by omega, ?_⟩
  intro high x hx
  have eq : S ∪ P.image C.rep = univ := eq_univ_of_card _ (by omega)
  have mem : x ∈ S ∪ P.image C.rep := eq.symm ▸ mem_univ x
  refine (mem_union.mp mem).resolve_right ?_
  intro h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  rcases hx with h | h
  · exact (mem_erase.mp hi).1 ((C.at_rep _ (lt _ hi)).symm.trans h)
  exact h (C.main_rep (lt _ hi))

omit [Fintype V] in
/-- An extra copy of the last position reaches its representative by a
two-arc geodesic through the first representative. -/
private theorem last_copy {x : V} (last : C.pos x = m-1) (ne : x ≠ C.rep (m-1)) :
    Between C.shortcut x (C.rep 0) (C.rep (m-1)) := by
  have := C.hm
  have first := C.at_rep 0 (by omega)
  have final := C.at_rep (m-1) (by omega)
  have extra : ¬ C.Main x := by rwa [Main,last]
  have edge : C.shortcut x (C.rep 0) :=
    ⟨.inl (.inr ⟨by omega,first⟩),.inr (.inl ⟨extra,trivial⟩)⟩
  refine ⟨1,1,⟨_,edge,rfl⟩,⟨_,C.shortcut_end first,rfl⟩,?_⟩
  intro k short walk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact ne walk
  have arc : C.shortcut x (C.rep (m-1)) := by simpa [Walk] using walk
  have adj := arc.1
  unfold graph Next at adj
  omega

/-- Enlarging the last position forces a loss of one at the upper bound. -/
theorem shortcut_two (big : ¬ C.Single (m-1)) :
    score C.shortcut = Fintype.card V - m + 2 := by
  have := C.hm
  refine le_antisymm ?_ (by rw [← C.extra_card]; exact C.shortcut_lower.1)
  obtain ⟨S,gen,eq⟩ := score_max C.shortcut
  rw [← eq]
  by_contra! high
  have fst := (C.shortcut_cover gen 0 (.inl rfl)).2 high
  have lst := (C.shortcut_cover gen (m-1) (.inr rfl)).2 high
  unfold Single at big
  push Not at big
  obtain ⟨x,hx,ne⟩ := big
  have first := C.at_rep 0 (by omega)
  have last := C.at_rep (m-1) (by omega)
  refine gen x (lst _ (.inl hx)) _ (fst _ (.inl first)) _ (lst _ (.inl last))
    ?_ ?_ ne (C.last_copy hx ne) <;> intro h <;> have := congrArg C.pos h <;> omega

/-- The score with singleton positions on both sides of the initial vertex.
This includes the cycle with no extra copies. -/
theorem shortcut_three_single (h1 : C.Single 1) (hm1 : C.Single (m-1)) :
    score C.shortcut = Fintype.card V - m + 3 := by
  refine le_antisymm ?_ (by rw [← C.extra_card]; exact C.shortcut_lower.2 h1 hm1)
  obtain ⟨S,gen,eq⟩ := score_max C.shortcut
  rw [← eq]
  exact (C.shortcut_cover gen 0 (.inl rfl)).1

/-- Enlarging the first position ensures both of its neighbours are singletons. -/
theorem shortcut_three (big : ¬ C.Single 0) :
    score C.shortcut = Fintype.card V - m + 3 := by
  have := C.hm
  apply C.shortcut_three_single
  · exact (C.sparse 0 (by omega) 1 (by omega) (.inl rfl)).resolve_left big
  exact (C.sparse (m-1) (by omega) 0 (by omega) (.inr ⟨by omega,rfl⟩)).resolve_right big

end GPInterval.Copies.Cycle

/-! # The full interval of orientation scores for a cycle with copies -/

namespace GPInterval.Copies
open Finset
variable {V : Type*} {m : ℕ} [Fintype V]

namespace Cycle
variable (C : Cycle V m)

private theorem two_after : C.HasScore (Fintype.card V - m + 2) := by
  classical
  have hm := C.hm
  by_cases h : ∃ i < m, ¬ C.Single i
  · obtain ⟨i, hi, big⟩ := h
    obtain ⟨B, eq, hB⟩ := C.enlarged_at i hi big (m-1) (by omega)
    exact C.transfer eq ⟨_, B.patched_orients _ _, B.shortcut_two hB⟩
  have small : C.extra = ∅ := by
    ext v
    simp only [mem_extra, notMem_empty, iff_false, not_not]
    by_contra ne
    exact h ⟨C.pos v, C.lt v, fun sing => ne (sing v rfl)⟩
  have eq := C.extra_card
  rw [small, card_empty] at eq
  rw [← eq, zero_add]
  refine ⟨_, C.cyclic_orients, le_antisymm ?_ (C.two_le _)⟩
  obtain ⟨S, gen, size⟩ := score_max C.cyclic
  by_contra! gt
  obtain ⟨i, hi, bad, -⟩ := C.cyclic_fiber gen (by omega)
  exact h ⟨i, hi, bad⟩

private theorem three_after : C.HasScore (Fintype.card V - m + 3) := by
  have hm := C.hm
  by_cases h : ∃ i < m, ¬ C.Single i
  · obtain ⟨i, hi, big⟩ := h
    obtain ⟨B, eq, hB⟩ := C.enlarged_at i hi big 0 (by omega)
    exact C.transfer eq ⟨_, B.patched_orients _ _, B.shortcut_three hB⟩
  push Not at h
  exact ⟨_, C.patched_orients _ _, C.shortcut_three_single (h 1 (by omega)) (h _ (by omega))⟩

/-- Scores above any chosen orientation, up to the sharp parity ceiling. -/
theorem raise (D : Arcs V) (o : Orients C.graph D) (k : ℕ)
    (lo : score D ≤ k) (hi : k ≤ Fintype.card V - m%2) : C.HasScore k := by
  by_cases low : k ≤ Fintype.card V - m + 1
  · exact C.lower_band D o k lo low
  by_cases high : Fintype.card V - m + 4 ≤ k
  · exact C.long_band k high hi
  rcases (show k = Fintype.card V - m + 2 ∨ k = Fintype.card V - m + 3 by omega)
    with rfl | rfl
  · exact C.two_after
  · exact C.three_after

theorem interval : Interval C.graph :=
  fun D _ o e k lo hi => C.raise D o k lo (hi.trans (C.ceiling e))

theorem spectrum : ∃ a, 2 ≤ a ∧ a ≤ Fintype.card V - m%2 ∧
    ∀ k, C.HasScore k ↔ a ≤ k ∧ k ≤ Fintype.card V - m%2 := by
  have no_loop (u : V) : ¬ C.graph u u := by
    have := C.hm
    unfold graph Next
    omega
  obtain ⟨a, b, ab, spec⟩ := interval_exact _ C.sym no_loop C.interval
  obtain ⟨D, o, h⟩ := (spec a).2 ⟨le_rfl, ab⟩
  refine ⟨a, h ▸ C.two_le D, h ▸ C.ceiling o, fun k => ?_⟩
  exact ⟨fun ⟨E, e, g⟩ => ⟨((spec k).1 ⟨E, e, g⟩).1, g ▸ C.ceiling e⟩,
    fun ⟨lo, hi⟩ => C.raise D o k (h.trans_le lo) hi⟩

/-- With at most two copies per position the cyclic orientation attains the minimum. -/
theorem doubled_spectrum (small : ∀ i < m, (C.fiber i).card ≤ 2) (k : ℕ) :
    C.HasScore k ↔ 2 ≤ k ∧ k ≤ Fintype.card V - m%2 := by
  refine ⟨fun ⟨D, o, e⟩ => ⟨e ▸ C.two_le D, e ▸ C.ceiling o⟩, fun ⟨lo, hi⟩ => ?_⟩
  exact C.raise _ C.cyclic_orients k (((C.cyclic_le 2).2 ⟨le_rfl, small⟩).trans lo) hi

end Cycle

/-- The interval theorem in terms of a surjective position map. -/
theorem cycle_spectrum {pos : V → ℕ} (h : Presentation V m pos) :
    ∃ a, 2 ≤ a ∧ a ≤ Fintype.card V - m%2 ∧ ∀ k,
      (∃ D, Orients (fun u v => Next m (pos u) (pos v) ∨ Next m (pos v) (pos u)) D ∧
        score D = k) ↔ a ≤ k ∧ k ≤ Fintype.card V - m%2 := by
  obtain ⟨C, rfl⟩ := h.to_cycle
  exact C.spectrum

end GPInterval.Copies

/-! # A graph with a surjection onto cyclic positions -/

namespace GPInterval.Copies

private theorem cycle_of_surjective {V : Type*} [Fintype V] {m : ℕ} {U : Arcs V}
    (hm : 4 ≤ m) (pos : V → Fin m) (onto : Function.Surjective pos)
    (edges : ∀ a b, U a b ↔ Next m (pos a) (pos b) ∨ Next m (pos b) (pos a))
    (sparse : ∀ a b c d, a ≠ b → pos a = pos b → c ≠ d → pos c = pos d → ¬ U a c) :
    ∃ C : Cycle V m, U = C.graph := by
  have h : Presentation V m (fun v => (pos v).val) := by
    refine ⟨hm, fun v => (pos v).isLt, ?_, ?_⟩
    · intro i hi
      obtain ⟨v,hv⟩ := onto ⟨i,hi⟩
      exact ⟨v,congrArg Fin.val hv⟩
    intro i _ j _ edge
    by_contra! bad
    obtain ⟨⟨a,b,ai,bi,ab⟩,⟨c,d,cj,dj,cd⟩⟩ := bad
    exact sparse a b c d ab (Fin.ext (ai.trans bi.symm)) cd (Fin.ext (cj.trans dj.symm))
      ((edges a c).mpr (.inl (by rw [ai,cj]; exact edge)))
  obtain ⟨C,eq⟩ := h.to_cycle
  have same : U = C.graph := by
    funext a b
    unfold Cycle.graph
    rw [eq]
    exact propext (edges a b)
  exact ⟨C, same⟩

/-- The spectrum is an interval when adjacency is exactly adjacency of
positions on a cycle, and no edge joins two enlarged positions. -/
theorem cycle_interval_of_surjective {V : Type*} [Fintype V] {m : ℕ} {U : Arcs V}
    (hm : 4 ≤ m) (pos : V → Fin m) (onto : Function.Surjective pos)
    (edges : ∀ a b, U a b ↔ Next m (pos a) (pos b) ∨ Next m (pos b) (pos a))
    (sparse : ∀ a b c d, a ≠ b → pos a = pos b → c ≠ d → pos c = pos d → ¬ U a c) :
    Interval U := by
  obtain ⟨C, rfl⟩ := cycle_of_surjective hm pos onto edges sparse
  exact C.interval

/-- A direct statement for a surjective map onto a cycle with the exact upper endpoint. -/
theorem cycle_spectrum_of_surjective {V : Type*} [Fintype V] {m : ℕ} {U : Arcs V}
    (hm : 4 ≤ m) (pos : V → Fin m) (onto : Function.Surjective pos)
    (edges : ∀ a b, U a b ↔ Next m (pos a) (pos b) ∨ Next m (pos b) (pos a))
    (sparse : ∀ a b c d, a ≠ b → pos a = pos b → c ≠ d → pos c = pos d → ¬ U a c) :
    ∃ a, 2 ≤ a ∧ a ≤ Fintype.card V - m%2 ∧ ∀ k,
      (∃ D, Orients U D ∧ score D = k) ↔ a ≤ k ∧ k ≤ Fintype.card V - m%2 := by
  obtain ⟨C, rfl⟩ := cycle_of_surjective hm pos onto edges sparse
  exact C.spectrum

end GPInterval.Copies
