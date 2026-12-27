import GPThreeDefs

/-!
# Growing a terminal set with one separator

The complement of the terminal set is a path, and we remove vertices
from its end. Two induced triples survive on opposite sides of a cut.
Every capacity reached this way is a score by the two-side ordering lemma.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {H P Q L C S : Finset V} {s : V → ℕ} {z : V} {t : ℕ}

/-- Growing a terminal set by deleting a final segment of its exterior
path traverses every intermediate capacity. -/
private theorem terminal_between (m : MissingDegree U t)
    (path : PathOrder U P s) (incl : Q ⊆ P)
    (first : ∀ x ∈ Q, ∀ y ∈ P, s y ≤ s x → y ∈ Q)
    (lo : cap U (univ \ P) ≤ t) (hi : t ≤ cap U (univ \ Q)) :
    ∃ H, univ \ P ⊆ H ∧ H ⊆ univ \ Q ∧ HasPath U (univ \ H) ∧ cap U H = t := by
  classical
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  let T (k : ℕ) := univ \ before P s k
  have full : before P s P.card = P :=
    Subset.antisymm (filter_subset _ _) (fun x h => mem_filter.mpr ⟨h, path.lt x h⟩)
  have last : Q ⊆ before P s P.card ∧ cap U (T P.card) ≤ t := by
    simpa only [T, full] using And.intro incl lo
  have ex : ∃ k, Q ⊆ before P s k ∧ cap U (T k) ≤ t := ⟨P.card, last⟩
  have lim := Nat.find_min' ex last
  obtain ⟨sub, low⟩ := Nat.find_spec ex
  refine ⟨T (Nat.find ex), sdiff_subset_sdiff Subset.rfl (filter_subset _ _),
    sdiff_subset_sdiff Subset.rfl sub, ?_, le_antisymm low ?_⟩
  · simpa [T] using
      (show HasPath U (before P s (Nat.find ex)) from ⟨s, (path_parts path lim).2.2⟩)
  have stop (done : before P s (Nat.find ex) ⊆ Q) : t ≤ cap U (T (Nat.find ex)) := by
    unfold T
    rwa [Subset.antisymm done sub]
  by_cases eq : Nat.find ex = 0
  · exact stop (by rw [eq]; simp [before])
  obtain ⟨j, je⟩ := Nat.exists_eq_succ_of_ne_zero eq
  obtain ⟨x, hx, pos⟩ := path.onto j (by omega)
  by_cases hit : x ∈ Q
  · apply stop
    intro y hy
    obtain ⟨inP, le⟩ := mem_filter.mp hy
    exact first x hit y inP (by omega)
  have pre : Q ⊆ before P s j := by
    rw [je, ← Gap.advance path hx pos] at sub
    exact fun y hy => (mem_insert.mp (sub hy)).resolve_left fun h => hit (h ▸ hy)
  have high := Nat.lt_of_not_le (fun h => Nat.find_min ex (show j < Nat.find ex by omega) ⟨pre, h⟩)
  have step : T (Nat.find ex) = (T j).erase x := by
    unfold T
    rw [je, ← Gap.advance path hx pos]
    ext v
    simp only [mem_erase, mem_sdiff, mem_insert]
    tauto
  have bound := cap_growth U D o _ _ (erase_subset x (T j))
  have one : T j \ (T j).erase x ⊆ {x} := by
    intro y hy
    obtain ⟨a, b⟩ := mem_sdiff.mp hy
    exact mem_singleton.mpr (by_contra fun ne => b (mem_erase.mpr ⟨ne, a⟩))
  have := (card_le_card one).trans_eq (card_singleton _)
  rw [step]
  omega

/-- The surviving triples belong to anticomplete parts after z is removed.
The anchored order therefore loses two against ordinary capacity as well. -/
private theorem three_dual (m : MissingDegree U t) (split : ThreeSplit U C S)
    (single : S ∩ H = {z}) (left : ContainsP3 U (H.erase z ∩ C))
    (right : ContainsP3 U (H.erase z \ C)) :
    ∃ f : V → ℕ, Function.Injective f ∧ ∀ T ⊆ H, ∀ D, Orients U D → TransitiveOn D T →
      (∀ x ∈ T, ∀ y ∈ T, D x y → f x < f y) → T.card + 2 ≤ cap U H := by
  let A := H.erase z ∩ C
  let B := H.erase z \ C
  have inside : z ∈ H := (mem_inter.mp (show z ∈ S ∩ H by simp [single])).2
  have avoid (x : V) (hx : x ∈ H.erase z) : x ∉ S := by
    intro h
    have hit : x ∈ S ∩ H := mem_inter.mpr ⟨h, mem_of_mem_erase hx⟩
    rw [single] at hit
    exact (mem_erase.mp hx).1 (mem_singleton.mp hit)
  have dis : Disjoint A B :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
  have sep (a) (ha : a ∈ A) (b) (hb : b ∈ B) : ¬ U a b := by
    obtain ⟨ah, ac⟩ := mem_inter.mp ha
    obtain ⟨bh, bc⟩ := mem_sdiff.mp hb
    exact fun edge => bc ((split a (avoid a ah) b (avoid b bh) edge).mp ac)
  have za : z ∉ A := fun h => notMem_erase _ _ (mem_inter.mp h).1
  have zb : z ∉ B := fun h => notMem_erase _ _ (mem_sdiff.mp h).1
  obtain ⟨f, inj, _, bound⟩ := dual_order m.sym m.loopless dis sep za zb left right
  have eq : insert z (A ∪ B) = H := by
    have cover : A ∪ B = H.erase z := by
      ext x
      simp only [A, B, mem_union, mem_inter, mem_sdiff]
      tauto
    rw [cover, insert_erase inside]
  rw [eq] at bound
  refine ⟨f, inj, ?_⟩
  intro T sub D o tr fw
  obtain ⟨Y, ys, ⟨E, oe, te, _⟩, size⟩ := anchored_max o z H
  exact (bound T sub D o tr fw).1.trans (size.symm.trans_le (trans_bound oe ys te))

/-- The capacity of the complement stays below a missing score while
we shorten the extending path. At the final complement we also retain
a single order with a two-vertex loss. -/
theorem three_grow (m : MissingDegree U t) (split : ThreeSplit U C S)
    (ord : ThreeExt U P L) (hz : z ∈ S) (single : ∀ v ∈ S, v ∉ P → v = z)
    (out : z ∉ P ∪ L) (left : ContainsP3 U ((univ \ (P ∪ L)).erase z ∩ C))
    (right : ContainsP3 U ((univ \ (P ∪ L)).erase z \ C))
    (lo : cap U (univ \ (P ∪ L)) ≤ t) : cap U (univ \ P) < t ∧ ThreeLoss U P t := by
  have loss (H : Finset V) (low : univ \ (P ∪ L) ⊆ H) (high : H ⊆ univ \ P) :
      ∃ f : V → ℕ, Function.Injective f ∧ ∀ T ⊆ H, ∀ D, Orients U D → TransitiveOn D T →
        (∀ x ∈ T, ∀ y ∈ T, D x y → f x < f y) → T.card + 2 ≤ cap U H := by
    have only : S ∩ H = {z} := by
      ext x
      rw [mem_inter, mem_singleton]
      exact ⟨fun h => single x h.1 (mem_sdiff.mp (high h.2)).2,
        by rintro rfl; exact ⟨hz, low (mem_sdiff.mpr ⟨mem_univ _, out⟩)⟩⟩
    have keep {X Y : Finset V} (sub : X ⊆ Y) (h : ContainsP3 U X) : ContainsP3 U Y := by
      obtain ⟨a, ha, b, hb, c, hc, g⟩ := h
      exact ⟨a, sub ha, b, sub hb, c, sub hc, g⟩
    have sub : (univ \ (P ∪ L)).erase z ⊆ H.erase z := by
      intro a h
      exact mem_erase.mpr ⟨(mem_erase.mp h).1, low (mem_of_mem_erase h)⟩
    exact three_dual m split only (keep (inter_subset_inter sub Subset.rfl) left)
      (keep (sdiff_subset_sdiff sub Subset.rfl) right)
  have lt : cap U (univ \ P) < t := by
    by_contra! hi
    obtain ⟨s, path, first⟩ := ord
    have init (x) (hx : x ∈ P) (y) (hy : y ∈ P ∪ L) (le : s y ≤ s x) : y ∈ P :=
      (mem_union.mp hy).resolve_right fun h => le.not_gt (first x hx y h)
    obtain ⟨H, low, high, rest, eq⟩ := terminal_between m path subset_union_left init lo hi
    obtain ⟨f, inj, bound⟩ := loss H low high
    exact m.miss (order_score m.sym m.loopless rest eq.ge f (fun _ _ _ _ h => inj h)
      fun T sub D o tr fw => (bound T sub D o tr fw).trans_eq eq)
  obtain ⟨f, inj, bound⟩ := loss _ (sdiff_subset_sdiff Subset.rfl subset_union_left) Subset.rfl
  exact ⟨lt, f, inj, fun T sub D o tr fw => (bound T sub D o tr fw).trans_lt lt⟩

end GPInterval.Rank.Pair
