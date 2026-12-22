import Conjectures.KitaevMaximal
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.List.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Kitaev's half-order bound from fractional perfect matching weights

Apply Hall to the positive entries of a doubly stochastic array. Each
cycle of the resulting permutation either supplies an odd graph cycle
or splits into disjoint edges along its list of vertices.
-/

namespace KitaevTours
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {S R : Finset V}

/-- A doubly stochastic array supported on graph edges gives an injective
choice of a neighbor at each vertex. The array need not be symmetric. -/
theorem neighbor_permutation [Fintype V] (p : V → V → ℝ)
    (nonneg : ∀ x y, 0 ≤ p x y)
    (support : ∀ x y, 0 < p x y → G.Adj x y)
    (rows : ∀ x, ∑ y, p x y = 1) (cols : ∀ y, ∑ x, p x y = 1) :
    ∃ f : V → V, Function.Injective f ∧ ∀ x, G.Adj x (f x) := by
  let N (x : V) := univ.filter (fun y => 0 < p x y)
  have hall (U : Finset V) : U.card ≤ (U.biUnion N).card := by
    have eq (x) (hx : x ∈ U) : ∑ y ∈ U.biUnion N, p x y = 1 := by
      rw [← rows x]
      refine sum_subset (subset_univ _) fun y _ hy => ?_
      exact (nonneg x y).antisymm' (le_of_not_gt fun h =>
        hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
    have bound (y) : ∑ x ∈ U, p x y ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => nonneg x y)).trans_eq (cols y)
    have size : (U.card:ℝ) ≤ (U.biUnion N).card := by
      calc
        _ = ∑ x ∈ U, ∑ y ∈ U.biUnion N, p x y := by
          rw [sum_congr rfl eq]
          simp
        _ = ∑ y ∈ U.biUnion N, ∑ x ∈ U, p x y := sum_comm
        _ ≤ ∑ _y ∈ U.biUnion N, (1:ℝ) := sum_le_sum fun y _ => bound y
        _ = _ := by simp
    exact_mod_cast size
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨f,hf,fun x => support x (f x) (mem_filter.mp (he x)).2⟩

variable [DecidableEq V]

theorem MatchingOn.join (h : Disjoint S R)
    (ms : ∃ f, MatchingOn G S f) (mr : ∃ g, MatchingOn G R g) :
    ∃ m, MatchingOn G (S ∪ R) m := by
  obtain ⟨f,hf⟩ := ms
  obtain ⟨g,hg⟩ := mr
  refine ⟨fun x => if x ∈ S then f x else g x,?_⟩
  intro x hx
  rcases mem_union.mp hx with hs|hr
  · obtain ⟨hy,hi,he⟩ := hf x hs
    simp only [ite_eq_left hs, ite_eq_left hy]
    exact ⟨mem_union_left _ hy,hi,he⟩
  obtain ⟨hy,hi,he⟩ := hg x hr
  have hnx := disjoint_right.mp h hr
  have hny := disjoint_right.mp h hy
  simp only [ite_eq_right hnx, ite_eq_right hny]
  exact ⟨mem_union_right _ hy,hi,he⟩

theorem MatchingOn.pair {x y : V} (edge : G.Adj x y) :
    ∃ mate, MatchingOn G ({x,y} : Finset V) mate := by
  refine ⟨fun v => if v = x then y else x,?_⟩
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · simp [edge.ne.symm,edge]
  · simp [edge.ne.symm,edge.symm]

/-- Match consecutive pairs in an even path. -/
theorem even_chain (xs : List V) (unique : xs.Nodup)
    (path : List.IsChain G.Adj xs) (even : Even xs.length) :
    ∃ mate, MatchingOn G xs.toFinset mate := by
  match xs with
  | [] => exact ⟨id,by simp [MatchingOn]⟩
  | [x] =>
    obtain ⟨n,hn⟩ := even
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | x :: y :: xs =>
    obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp path
    have htail : List.IsChain G.Adj xs := tail.tail
    have hn := (List.nodup_cons.mp (List.nodup_cons.mp unique).2).2
    have hlen : Even xs.length := by
      obtain ⟨n,he⟩ := even
      simp only [List.length_cons] at he
      exact ⟨n-1,by omega⟩
    have rest := even_chain xs hn htail hlen
    have hd : Disjoint ({x,y} : Finset V) xs.toFinset := by
      simpa [disjoint_insert_left,disjoint_singleton_left] using
        (show x ∉ xs ∧ y ∉ xs by simp at unique; tauto)
    simpa using MatchingOn.join hd (MatchingOn.pair edge) rest

variable [Fintype V] {f : V → V}

open Function in
private theorem orbit (hf : Injective f) (edges : ∀ x ∈ S, G.Adj x (f x))
    (closed : ∀ x ∈ S, f x ∈ S) {u : V} (hu : u ∈ S) :
    ∃ vs : List V, (u :: vs).Nodup ∧ List.IsChain G.Adj ((u :: vs) ++ [u]) ∧
      (u :: vs).toFinset ⊆ S ∧
      (∀ x ∈ S \ (u :: vs).toFinset, f x ∈ S \ (u :: vs).toFinset) := by
  let k := minimalPeriod f u
  let xs := (List.range k).map (fun i => f^[i] u)
  have hp : 0 < k := minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts u)
  have period : f^[k] u = u := isPeriodicPt_minimalPeriod f u
  have unique : xs.Nodup := by
    unfold xs
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj he
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (List.mem_range.mp hi) (List.mem_range.mp hj)).mp he
  have each (i : ℕ) : f^[i] u ∈ S := by
    induction i with
    | zero => exact hu
    | succ i ih => rw [iterate_succ_apply']; exact closed _ ih
  have chain : List.IsChain G.Adj (xs ++ [u]) := by
    have h : List.IsChain G.Adj ((List.range k.succ).map (fun i => f^[i] u)) := by
      rw [List.isChain_map, List.isChain_range_succ]
      intro i _
      rw [iterate_succ_apply']
      exact edges _ (each i)
    rw [List.range_succ, List.map_append, List.map_singleton, period] at h
    exact h
  have sub : xs.toFinset ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact each i
  have image : xs.toFinset.image f = xs.toFinset := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ hf).ge
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i+1)%k,List.mem_range.mpr
      (Nat.mod_lt _ hp),?_⟩)
    change f^[(i+1) % minimalPeriod f u] u = _
    rw [iterate_mod_minimalPeriod_eq,iterate_succ_apply']
  have shape : ∃ vs, xs = u :: vs := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    unfold xs
    rw [hn,List.range_succ_eq_map,List.map_cons]
    exact ⟨_,rfl⟩
  obtain ⟨vs,hvs⟩ := shape
  refine ⟨vs, hvs ▸ unique, hvs ▸ chain, hvs ▸ sub,?_⟩
  rw [← hvs]
  intro x hx
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨closed x hs,?_⟩
  intro he
  obtain ⟨y,hy,eq⟩ := mem_image.mp (show f x ∈ xs.toFinset.image f by rwa [image])
  exact hn (hf eq ▸ hy)

/-- Split a closed set of vertices under a permutation into odd graph cycles
and paired edges. The permutation must follow graph edges only on this set. -/
theorem partition_on (hf : Function.Injective f) (S : Finset V)
    (edges : ∀ x ∈ S, G.Adj x (f x)) (closed : ∀ x ∈ S, f x ∈ S) :
    ∃ (cycles : List (Tour V)) (mate : V → V),
      (∀ T ∈ cycles, T.OddCycle G) ∧ (cycles.flatMap Tour.nodes).Nodup ∧
      (cycles.flatMap Tour.nodes).toFinset ⊆ S ∧
      MatchingOn G (S \ (cycles.flatMap Tour.nodes).toFinset) mate := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨u,hu⟩ := ne
      obtain ⟨vs,unique,chain,sub,rest⟩ := orbit hf edges closed hu
      let T : Tour V := ⟨u,vs⟩
      let A := T.nodes.toFinset
      have lt : S \ A ⊂ S :=
        sdiff_ssubset sub ⟨u,List.mem_toFinset.mpr (List.mem_cons_self)⟩
      obtain ⟨cs,mate,odd,hn,hsub,hm⟩ := ih _ lt (fun x hx => edges x (mem_sdiff.mp hx).1) rest
      let B := (cs.flatMap Tour.nodes).toFinset
      have disjoint : Disjoint A B :=
        disjoint_left.mpr fun _ hx hb => (mem_sdiff.mp (hsub hb)).2 hx
      by_cases even : Even T.nodes.length
      · have adjacent : T.nodes.IsChain G.Adj := chain.left_of_append
        have matching := even_chain T.nodes unique adjacent even
        have hd : Disjoint A ((S \ A) \ B) :=
          disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_sdiff.mp hy).1).2 hx
        obtain ⟨m,h⟩ := MatchingOn.join hd matching ⟨mate,hm⟩
        have eq : A ∪ ((S \ A) \ B) = S \ B := by
          ext x
          simp only [mem_union,mem_sdiff]
          have h₁ : x ∈ A → x ∈ S := fun hx => sub hx
          have h₂ : x ∈ A → x ∉ B := fun hx => disjoint_left.mp disjoint hx
          tauto
        rw [eq] at h
        exact ⟨cs,m,odd,hn,hsub.trans sdiff_subset,h⟩
      have size : 1 < T.nodes.length := by
        change 1 < (u :: vs).length
        cases vs with
        | nil => exact ((List.isChain_cons_cons.mp chain).1.ne rfl).elim
        | cons => simp
      have neq : T.nodes.length ≠ T.nodes.length / 2 + T.nodes.length / 2 :=
        fun h => even ⟨_,h⟩
      have ho : T.OddCycle G := ⟨⟨T.nodes.length / 2,by omega,by omega⟩,unique,chain⟩
      refine ⟨T :: cs,mate,?_,?_,?_,?_⟩
      · intro U hU
        rcases List.mem_cons.mp hU with rfl|h
        · exact ho
        exact odd _ h
      · rw [List.flatMap_cons,List.nodup_append']
        exact ⟨unique,hn,fun x hx hy =>
          disjoint_left.mp disjoint (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)⟩
      · rw [List.flatMap_cons,List.toFinset_append]
        exact union_subset sub (hsub.trans sdiff_subset)
      · rw [List.flatMap_cons,List.toFinset_append, Finset.sdiff_union_distrib, ← Finset.sdiff_sdiff_left']
        exact hm
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨[],id,by simp,by simp,by simp,by simp [MatchingOn]⟩

/-- An injection along graph edges splits into odd graph cycles and
a matching of all remaining vertices. -/
theorem partition_of_permutation (hf : Function.Injective f) (edges : ∀ x, G.Adj x (f x)) :
    ∃ (cycles : List (Tour V)) (mate : V → V),
      (∀ T ∈ cycles, T.OddCycle G) ∧ (cycles.flatMap Tour.nodes).Nodup ∧
      MatchingOn G (univ \ (cycles.flatMap Tour.nodes).toFinset) mate := by
  obtain ⟨cycles,mate,odd,unique,_,matching⟩ := partition_on hf univ (fun x _ => edges x) (by simp)
  exact ⟨cycles,mate,odd,unique,matching⟩

variable {w : List V}

theorem Represents.doubly_stochastic (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (p : V → V → ℝ) (nonneg : ∀ x y, 0 ≤ p x y)
    (support : ∀ x y, 0 < p x y → G.Adj x y)
    (rows : ∀ x, ∑ y, p x y = 1) (cols : ∀ y, ∑ x, p x y = 1) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨_,hf,edges⟩ := neighbor_permutation p nonneg support rows cols
  obtain ⟨cycles,_,odd,unique,matching⟩ := partition_of_permutation hf edges
  exact hw.edges_and_odd_cycles hn cycles odd unique matching

/-- A perfect fractional matching suffices for Kitaev's half-order bound.
Weights are symmetric, supported on edges and sum to one at each vertex. -/
theorem Represents.fractional_matching (hw : Represents G w) (hn : 4 ≤ Fintype.card V)
    (p : V → V → ℝ) (nonneg : ∀ x y, 0 ≤ p x y) (symm : ∀ x y, p x y = p y x)
    (support : ∀ x y, 0 < p x y → G.Adj x y)
    (unit : ∀ x, ∑ y, p x y = 1) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  refine hw.doubly_stochastic hn p nonneg support unit fun y => ?_
  exact (sum_congr rfl fun x _ => symm x y).trans (unit y)

end
end KitaevTours
