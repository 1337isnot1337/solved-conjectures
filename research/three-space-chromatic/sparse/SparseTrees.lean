import SparseMonochrome

/-!
# Small induced trees inside one colour

Order a tree from its root, so every later vertex has just one
earlier neighbour. The girth hypothesis is expressed by the edge
bound on every nonempty induced subgraph of order less than g.
-/

namespace SparseColour
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- A finite graph has girth at least g exactly when all these sets span
forests. Count oriented edges to avoid division by two. -/
def ShortForests (A : Finset V) (g : ℕ) :=
  ∀ Y ⊆ A, Y.Nonempty → Y.card < g → (arcs G Y Y).card < 2*Y.card

def TreeOrder (T : SimpleGraph ℕ) (m d : ℕ) : Prop :=
  (∀ j, 0 < j → j < m → ∃ p < j, ∀ i < j, T.Adj j i ↔ i = p) ∧
  ∀ j < m, (neighbours T (range m) j).card ≤ d

def CopyOn (T : SimpleGraph ℕ) (A : Finset V) (n : ℕ) (f : ℕ → V) : Prop :=
  (∀ i < n, f i ∈ A) ∧ Set.InjOn f (range n) ∧
    ∀ i < n, ∀ j < n, G.Adj (f i) (f j) ↔ T.Adj i j

private theorem extend_count {Y : Finset V} {x : V} (new : x ∉ Y) :
    (arcs G (insert x Y) (insert x Y)).card =
      (arcs G Y Y).card + 2*(neighbours G Y x).card := by
  have head (Z : Finset V) : (arcs G (insert x Y) Z).card =
      (neighbours G Z x).card + (arcs G Y Z).card := by
    rw [arcs_sum,sum_insert new,arcs_sum]
  have e : neighbours G (insert x Y) x = neighbours G Y x := by
    ext z
    by_cases h : x = z
    · subst z
      simp [neighbours]
    simp [neighbours,Ne.symm h]
  rw [head,e,arcs_swap G Y (insert x Y),head]
  omega

private theorem embedding {A : Finset V} {g m d : ℕ} (ne : A.Nonempty)
    (sparse : ShortForests G A g) (high : ∀ x ∈ A, d < (neighbours G A x).card)
    {T : SimpleGraph ℕ} (tree : TreeOrder T m d) (small : m < g)
    (n : ℕ) (pos : 1 ≤ n) (nm : n ≤ m) :
    ∃ f, CopyOn G T A n f ∧
      (arcs G ((range n).image f) ((range n).image f)).card + 2 = 2*n := by
  induction n, pos using Nat.le_induction with
  | base =>
    obtain ⟨x,hx⟩ := ne
    refine ⟨fun _ => x,⟨fun _ _ => hx,?_,?_⟩,?_⟩
    · intro i hi j hj _
      simp only [mem_coe,mem_range] at hi hj
      omega
    · intro i hi j hj
      have : i = j := by omega
      subst j
      simp
    · simp [arcs]
  | succ n pn ih =>
    obtain ⟨f,⟨fa,inj,adj⟩,count⟩ := ih (by omega)
    obtain ⟨p,lt,parent⟩ := tree.1 n pn (by omega)
    let Y := (range n).image f
    have ys : Y.card = n := (card_image_iff.mpr inj).trans (card_range n)
    have yi : ∀ i < n, f i ∈ Y := fun i hi => mem_image_of_mem f (mem_range.mpr hi)
    have inc : Y ⊆ A := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact fa i (mem_range.mp hi)
    have sub : neighbours G Y (f p) ⊆ (neighbours T (range m) p).image f := by
      intro y hy
      obtain ⟨yY,a⟩ := mem_filter.mp hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp yY
      have l := mem_range.mp hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),(adj p lt i l).mp a⟩,rfl⟩
    have cap := ((card_le_card sub).trans card_image_le).trans (tree.2 p (by omega))
    obtain ⟨x,hx,hnew⟩ := exists_mem_notMem_of_card_lt_card (cap.trans_lt (high _ (fa p lt)))
    obtain ⟨xA,px⟩ := mem_filter.mp hx
    have fresh : x ∉ Y := fun h => hnew (mem_filter.mpr ⟨h,px⟩)
    have step := extend_count G fresh
    have forest := sparse (insert x Y) (insert_subset_iff.mpr ⟨xA,inc⟩) (insert_nonempty _ _)
      (by rw [card_insert_of_notMem fresh,ys]; omega)
    rw [card_insert_of_notMem fresh,ys] at forest
    change (arcs G Y Y).card + 2 = 2*n at count
    have edge : f p ∈ neighbours G Y x := mem_filter.mpr ⟨yi p lt,px.symm⟩
    have positive := card_pos.mpr ⟨f p,edge⟩
    have unique : (neighbours G Y x).card ≤ 1 := by omega
    have link (i) (l : i < n) : G.Adj x (f i) ↔ T.Adj n i := by
      rw [parent i l]
      refine ⟨fun a => inj (mem_range.mpr l) (mem_range.mpr lt) ?_, by rintro rfl; exact px.symm⟩
      exact card_le_one.mp unique _ (mem_filter.mpr ⟨yi i l,a⟩) _ edge
    let f' := Function.update f n x
    have old {i} (l : i < n) : f' i = f i := Function.update_of_ne l.ne _ _
    have last : f' n = x := Function.update_self ..
    have eq : (range (n+1)).image f' = insert x Y := by
      rw [range_add_one,image_insert,last]
      exact congrArg (insert x) (image_congr fun i hi => old (mem_range.mp hi))
    refine ⟨f',⟨?_,?_,?_⟩,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ n) with l|rfl
      · rw [old l]
        exact fa i l
      · rwa [last]
    · apply card_image_iff.mp
      rw [eq,card_insert_of_notMem fresh,ys,card_range]
    · intro i hi j hj
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ n) with a|a <;>
        rcases Nat.lt_or_eq_of_le (by omega : j ≤ n) with b|b
      · rw [old a,old b]
        exact adj i a j b
      · subst j
        rw [old a,last,G.adj_comm,T.adj_comm]
        exact link i a
      · subst i
        rw [last,old b]
        exact link j b
      · subst i
        subst j
        simp
    · rw [eq]
      omega

variable [Fintype V] {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A single colour works for all the specified trees. Different trees
may use different subsets of that colour. -/
theorem forced_trees {A : Finset V} {t k d g : ℕ} (ht : 0 < t) {c : R}
    (sparse : ShortForests G A g) (lo : c*A.card ≤ price R G k t A)
    (u : V → Option (Fin k))
    (budget : ((holes u A).card : R) + d*A.card / (t : R) < c*A.card) :
    ∃ i : Fin k, ∀ (T : SimpleGraph ℕ) (m : ℕ), 1 ≤ m → m < g → TreeOrder T m d →
      ∃ f, CopyOn G T A m f ∧ ∀ j < m, u (f j) = some i := by
  obtain ⟨i,S,sub,ne,colour,degree⟩ := forced_core G ht lo u budget
  have inh : ShortForests G S g :=
    fun Y ys ny sm => sparse Y (ys.trans sub) ny sm
  refine ⟨i,?_⟩
  intro T m pm sm tree
  obtain ⟨f,⟨im,inj,adj⟩,_⟩ := embedding G ne inh degree tree sm m pm le_rfl
  exact ⟨f,⟨fun j l => sub (im j l),inj,adj⟩,fun j l => colour (f j) (im j l)⟩

end
end SparseColour
