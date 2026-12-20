import Conjectures.CliqueFreePackingIteration

/-! Maximal disjoint groups of cells with heavy common neighborhoods.
The membership threshold p and the required gain g are left as parameters. -/

namespace CliqueFreePacking.Sharp
open Finset
noncomputable section

variable {I : Type} [DecidableEq I]

def mass (x : I → ℝ) (S : Finset I) := ∑ j ∈ S, x j

def load (N : I → Finset I) (x : I → ℝ) (i : I) (S : Finset I) := mass x (N i ∩ S)

def covered (F : Finset (Finset I)) := F.biUnion id

structure Eligible (N : I → Finset I) (x : I → ℝ) (p g : ℝ) (S : Finset I) : Prop where
  active : S.Nonempty
  center : ∃ i, S ⊆ N i
  reward : ∀ j ∈ S, g ≤ mass x ((N j).filter fun i => p ≤ load N x i S)

structure Groups (N : I → Finset I) (x : I → ℝ) (p g : ℝ) (F : Finset (Finset I)) : Prop where
  eligible : ∀ S ∈ F, Eligible N x p g S
  disjoint : (↑F : Set (Finset I)).PairwiseDisjoint id
  maximal : ∀ S, Eligible N x p g S → Disjoint S (covered F) → False

variable {N : I → Finset I} {x : I → ℝ} {p g : ℝ} {F : Finset (Finset I)}
    {S T : Finset I} {i j : I}

omit [DecidableEq I] in
theorem mass_nonneg (hx : ∀ i, 0 ≤ x i) (S : Finset I) : 0 ≤ mass x S :=
  sum_nonneg fun i _ => hx i

omit [DecidableEq I] in
theorem mass_mono (hx : ∀ i, 0 ≤ x i) (h : S ⊆ T) : mass x S ≤ mass x T :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hx i)

theorem load_nonneg (hx : ∀ i, 0 ≤ x i) (i : I) (S : Finset I) :
    0 ≤ load N x i S := mass_nonneg hx _

theorem load_le (hx : ∀ i, 0 ≤ x i) (i : I) (S : Finset I) :
    load N x i S ≤ mass x (N i) := mass_mono hx inter_subset_left

theorem load_mono (hx : ∀ i, 0 ≤ x i) (i : I) (hs : S ⊆ T) :
    load N x i S ≤ load N x i T := mass_mono hx (inter_subset_inter (Subset.refl _) hs)

theorem load_sum (N : I → Finset I) (x : I → ℝ) (i : I) (S : Finset I) :
    load N x i S = ∑ j ∈ S, if j ∈ N i then x j else 0 := by
  rw [← sum_filter,load,mass,inter_comm]
  congr 1

theorem mem_covered : i ∈ covered F ↔ ∃ S ∈ F, i ∈ S := mem_biUnion

theorem subset_covered (hs : S ∈ F) : S ⊆ covered F :=
  fun _ hi => mem_covered.mpr ⟨S,hs,hi⟩

theorem Groups.unique (h : Groups N x p g F) (hs : S ∈ F) (ht : T ∈ F)
    (hi : i ∈ S) (hj : i ∈ T) : S = T :=
  by_contra fun ne => disjoint_left.mp (h.disjoint hs ht ne) hi hj

theorem Groups.free (h : Groups N x p g F)
    (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hs : S ∈ F) (hi : i ∈ S) (hj : j ∈ S) : j ∉ N i := by
  obtain ⟨a,ha⟩ := (h.eligible S hs).center
  exact tri a i j (ha hi) (ha hj)

theorem Groups.self (h : Groups N x p g F)
    (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hs : S ∈ F) (hi : i ∈ S) : load N x i S = 0 := by
  rw [load_sum]
  exact sum_eq_zero fun _ hj => ite_eq_right (h.free tri hs hi hj)

theorem Groups.sum_load (h : Groups N x p g F) (i : I) :
    ∑ S ∈ F, load N x i S = load N x i (covered F) := by
  simp only [load_sum,covered,sum_biUnion h.disjoint,id_eq]

theorem groups_exist [Fintype I] (N : I → Finset I) (x : I → ℝ) (p g : ℝ) :
    ∃ F, Groups N x p g F := by
  classical
  let P (F : Finset (Finset I)) := (∀ S ∈ F, Eligible N x p g S) ∧
      (↑F : Set (Finset I)).PairwiseDisjoint id
  let L := univ.filter P
  have he : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [P]⟩⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image L card he
  obtain ⟨ha,hd⟩ := (mem_filter.mp hF).2
  refine ⟨F,ha,hd,?_⟩
  intro S hs ht
  have hn : S ∉ F := by
    intro h
    obtain ⟨i,hi⟩ := hs.active
    exact disjoint_left.mp ht hi (subset_covered h hi)
  have hh : insert S F ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro T h
      rcases mem_insert.mp h with rfl|hm
      · exact hs
      exact ha T hm
    rw [coe_insert]
    exact hd.insert fun T h _ => ht.mono_right (subset_covered h)
  have := hmax _ hh
  rw [card_insert_of_notMem hn] at this
  omega

end
end CliqueFreePacking.Sharp
