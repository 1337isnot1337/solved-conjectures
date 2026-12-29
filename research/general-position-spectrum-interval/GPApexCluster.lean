import GPTouchUpper
import GPMiddleReposition

/-!
# End segments after deleting a vertex

If t is missing, consider the first t−2 vertices of a spanning
path in the graph without z. Their union with z has capacity below t.
The complementary path cannot meet a noncomplete component there.
Thus these t−2 vertices form a clique missing z.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U : Arcs V} {z : V}
  {A X : Finset V} {r : V → ℕ} {t : ℕ}

private theorem path_conn (path : HasPath U X) : ¬ DisconnectedOn U X := by
  intro cut
  have empty : HasPath U ∅ := ⟨fun _ => 0, by constructor <;> simp⟩
  obtain ⟨_,⟨y,hy⟩,_⟩ := split_paths path empty (by simpa using cut)
  exact notMem_empty y hy

variable [Fintype V]

private theorem apex_size (cover : A = univ \ {z}) : A.card + 1 = Fintype.card V := by
  rw [cover, sdiff_singleton_eq_erase, card_erase_add_one (mem_univ _), card_univ]

/-- Joining z to the start of a path on all other vertices gives a spanning path. -/
theorem apex_prepend (cover : A = univ \ {z}) (ord : PathOrder U A r)
    (hit : ∀ x ∈ A, r x = 0 → U z x) : HasPath U univ := by
  have left : PathOrder U {z} (fun _ => 0) := by
    constructor
    · simp
    · intro i hi
      rw [card_singleton] at hi
      exact ⟨z, mem_singleton_self _, by omega⟩
    · intro x hx y hy _
      exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    · simp
  have dis : Disjoint {z} A := by simp [cover]
  obtain ⟨s,path,_,_⟩ := concatenate left ord dis (by
    intro x hx _ y hy first
    rw [mem_singleton.mp hx]
    exact hit _ hy first)
  have all : {z} ∪ A = univ := by ext x; simp [cover]
  exact ⟨s, all ▸ path⟩

/-- For every spanning order of the graph with z removed, a missing
score forces the initial segment of length t−2 to be a clique missing z. -/
theorem apex_end (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cover : A = univ \ {z}) (ord : PathOrder U A r)
    (lo : 3 ≤ t) (hi : t ≤ cap U univ) (miss : Bip.Missing U t) :
    Clique U (before A r (t-2)) ∧ ∀ x ∈ before A r (t-2), ¬ U z x := by
  let k := t-2
  let X := before A r k
  let B := A \ X
  have n := hi.trans (capacity_le_card U univ)
  rw [card_univ] at n
  have size := apex_size cover
  have bound : k < A.card := by unfold k; omega
  have pos : 0 < k := by unfold k; omega
  obtain ⟨count, tail, head⟩ := path_parts ord bound.le
  have xs : X ⊆ A := filter_subset _ _
  have nx : X.card = k := by
    have h := card_sdiff_add_card_eq_card xs
    change (A \ X).card = A.card - k at count
    omega
  have full : univ \ B = insert z X := by
    ext x
    have eq : x ∈ A ↔ x ≠ z := by simp [cover]
    simp [B,eq,or_iff_not_imp_left]
  have low : cap U (univ \ B) < t := by
    apply lt_of_le_of_lt (capacity_le_card _ _)
    rw [full]
    have := card_insert_le z X
    unfold k at nx
    omega
  obtain ⟨e,he,re⟩ := ord.onto k bound
  have eb : e ∈ B := mem_sdiff.mpr ⟨he, fun h => (mem_filter.mp h).2.ne re⟩
  obtain ⟨v,hv,rv⟩ := ord.onto (k-1) (by omega)
  have vx : v ∈ X := mem_filter.mpr ⟨hv, by omega⟩
  have ev : U e v := (sym v e).mp (ord.next v hv e he (by omega))
  have no (K : Finset V) (sub : K ⊆ insert z X) (vk : v ∈ K)
      (conn : ¬ DisconnectedOn U K) : ¬ ContainsP3 U K := by
    intro seed
    obtain ⟨D,o,eq⟩ := path_touch_upper sym loopless tail eb (by simp [re])
      (show K ⊆ univ \ B by rwa [full]) conn seed ⟨v,vk,ev⟩ t low hi
    exact miss D o eq
  have path : HasPath U X := ⟨r,head⟩
  have conn := path_conn path
  have cl : Clique U X := (clique_or_path sym path).resolve_right
    (no X (subset_insert _ _) vx conn)
  refine ⟨cl, ?_⟩
  intro x hx zx
  have nc := no (insert z X) (Subset.refl _) (mem_insert_of_mem vx)
    (touch_connected conn ⟨x,hx,zx⟩)
  have pathG : HasPath U univ := by
    apply apex_prepend cover ord
    intro a ha first
    have ax : a ∈ X := mem_filter.mpr ⟨ha, by omega⟩
    by_cases xa : x = a
    · exact xa ▸ zx
    have az : a ≠ z := by simpa [cover] using ha
    exact by_contra fun gap => nc ⟨z,mem_insert_self ..,x,mem_insert_of_mem hx,a,
      mem_insert_of_mem ax,zx,cl x hx a ax xa,az.symm,gap⟩
  obtain ⟨D,o,eq⟩ := (traceable_spectrum U sym loopless pathG (by omega) t).mpr
    ⟨by omega,hi⟩
  exact miss D o eq

end GPInterval.Rank.Pair.Top
