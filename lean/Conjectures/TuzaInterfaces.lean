import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset

/-!
# Gluing along shared edges and Tuza's inequality

The interface theorems of `results/tuza-conjecture/PROOF.md`. A graph enters only through
its set of edges and the family `Tri` of edge sets of its triangles, so everything here is
proved for an arbitrary family of nonempty edge sets.
-/

open Finset

namespace TuzaInterfaces

variable {E : Type*} [DecidableEq E] (Tri : Finset (Finset E))

/-- The triangle packings using only edges of `F`. -/
noncomputable def packings (F : Finset E) : Finset (Finset (Finset E)) := by
  classical exact
  Tri.powerset.filter fun M => (∀ t ∈ M, t ⊆ F) ∧ (M : Set (Finset E)).PairwiseDisjoint id

/-- The largest number of edge-disjoint triangles inside `F`. -/
noncomputable def nu (F : Finset E) : ℕ := (packings Tri F).sup card

/-- The edge sets inside `F` meeting every triangle inside `F`. -/
def covers (F : Finset E) : Finset (Finset E) :=
  F.powerset.filter fun C => ∀ t ∈ Tri, t ⊆ F → (t ∩ C).Nonempty

/-- Tuza's inequality for the edge set `F`: some cover has at most twice as many edges as
the largest packing has triangles. -/
def Tuza (F : Finset E) : Prop := ∃ C ∈ covers Tri F, #C ≤ 2 * nu Tri F

variable {Tri}

theorem mem_packings {F : Finset E} {M : Finset (Finset E)} :
    M ∈ packings Tri F ↔
      M ⊆ Tri ∧ (∀ t ∈ M, t ⊆ F) ∧ (M : Set (Finset E)).PairwiseDisjoint id := by
  classical
  rw [packings, mem_filter, mem_powerset]

theorem mem_covers {F C : Finset E} :
    C ∈ covers Tri F ↔ C ⊆ F ∧ ∀ t ∈ Tri, t ⊆ F → (t ∩ C).Nonempty := by
  rw [covers, mem_filter, mem_powerset]

theorem empty_mem_packings (F : Finset E) : ∅ ∈ packings Tri F :=
  mem_packings.2 ⟨empty_subset _, by simp, by simp⟩

theorem card_le_nu {F : Finset E} {M : Finset (Finset E)} (h : M ∈ packings Tri F) :
    #M ≤ nu Tri F :=
  le_sup (f := card) h

theorem exists_packing (F : Finset E) : ∃ M ∈ packings Tri F, #M = nu Tri F := by
  obtain ⟨M, hM, e⟩ := exists_mem_eq_sup _ ⟨∅, empty_mem_packings F⟩ card
  exact ⟨M, hM, e.symm⟩

theorem nu_mono {F G : Finset E} (h : F ⊆ G) : nu Tri F ≤ nu Tri G :=
  Finset.sup_le fun M hM => by
    obtain ⟨sub, inside, disj⟩ := mem_packings.1 hM
    exact card_le_nu (mem_packings.2 ⟨sub, fun t ht => (inside t ht).trans h, disj⟩)

/-- A cover bounds every packing. -/
theorem nu_le_card_cover {F C : Finset E} (h : C ∈ covers Tri F) : nu Tri F ≤ #C := by
  obtain ⟨M, hM, size⟩ := exists_packing (Tri := Tri) F
  obtain ⟨sub, inside, disj⟩ := mem_packings.1 hM
  have meets := fun t (ht : t ∈ M) => (mem_covers.1 h).2 t (sub ht) (inside t ht)
  have split : M ⊆ C.biUnion fun a => M.filter fun t => a ∈ t := by
    intro t ht
    obtain ⟨a, ha⟩ := meets t ht
    exact mem_biUnion.2 ⟨a, (mem_inter.1 ha).2, mem_filter.2 ⟨ht, (mem_inter.1 ha).1⟩⟩
  have one : ∀ a ∈ C, #(M.filter fun t => a ∈ t) ≤ 1 := by
    refine fun a _ => card_le_one.2 fun s hs t ht => ?_
    obtain ⟨sM, sa⟩ := mem_filter.1 hs
    obtain ⟨tM, ta⟩ := mem_filter.1 ht
    by_contra ne
    exact disjoint_left.1 (disj sM tM ne) sa ta
  rw [← size]
  refine (card_le_card split).trans (card_biUnion_le.trans ((sum_le_sum one).trans_eq ?_))
  rw [card_eq_sum_ones]

/-- Adding one edge raises the packing number by at most one. -/
theorem nu_insert_le (e : E) (F : Finset E) : nu Tri (insert e F) ≤ nu Tri F + 1 := by
  obtain ⟨M, hM, size⟩ := exists_packing (Tri := Tri) (insert e F)
  obtain ⟨sub, inside, disj⟩ := mem_packings.1 hM
  have rest : M.filter (fun t => e ∉ t) ∈ packings Tri F := by
    refine mem_packings.2 ⟨(filter_subset _ _).trans sub, fun t ht a ha => ?_,
      disj.subset (coe_subset.2 (filter_subset _ _))⟩
    obtain ⟨tM, no⟩ := mem_filter.1 ht
    rcases mem_insert.1 (inside t tM ha) with rfl | h
    · exact absurd ha no
    · exact h
  have one : #(M.filter fun t => e ∈ t) ≤ 1 := by
    refine card_le_one.2 fun s hs t ht => ?_
    obtain ⟨sM, es⟩ := mem_filter.1 hs
    obtain ⟨tM, et⟩ := mem_filter.1 ht
    by_contra ne
    exact disjoint_left.1 (disj sM tM ne) es et
  have := card_filter_add_card_filter_not (s := M) fun t => e ∈ t
  have := card_le_nu rest
  omega

/-- Adding a set of edges raises the packing number by at most its size. -/
theorem nu_union_le (F A : Finset E) : nu Tri (F ∪ A) ≤ nu Tri F + #A := by
  induction A using Finset.induction with
  | empty => simp
  | insert e A he ih =>
    rw [union_insert, card_insert_of_notMem he, ← add_assoc]
    exact (nu_insert_le e _).trans (by omega)

/-- A cover of `F \ {e}`-type restrictions extends by buying the omitted edges. -/
theorem cover_union {F A C : Finset E} (h : C ∈ covers Tri F) :
    C ∪ A ∈ covers Tri (F ∪ A) := by
  obtain ⟨sub, meets⟩ := mem_covers.1 h
  refine mem_covers.2 ⟨union_subset_union sub Subset.rfl, fun t ht inside => ?_⟩
  by_cases inF : t ⊆ F
  · exact (meets t ht inF).mono (inter_subset_inter_left subset_union_left)
  obtain ⟨a, ha, no⟩ := not_subset.1 inF
  have aA : a ∈ A := (mem_union.1 (inside ha)).resolve_left no
  exact ⟨a, mem_inter.2 ⟨ha, mem_union_right _ aA⟩⟩

/-! ### Pieces glued along an interface -/

/-- Pieces `P i ∪ S` sharing the interface `S`, with disjoint private edge sets, such that
every triangle lies in one piece. -/
structure Gluing (Tri : Finset (Finset E)) (ι : Type*) [Fintype ι] where
  S : Finset E
  P : ι → Finset E
  interface : ∀ i, Disjoint (P i) S
  apart : Pairwise fun i j => Disjoint (P i) (P j)
  located : ∀ t ∈ Tri, ∃ i, t ⊆ P i ∪ S
  nonempty : ∀ t ∈ Tri, t.Nonempty

namespace Gluing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Gluing Tri ι)

/-- The whole edge set. -/
def all : Finset E := G.S ∪ univ.biUnion G.P

/-- Baseline packing number of a piece. -/
noncomputable def b (i : ι) : ℕ := nu Tri (G.P i)

/-- Gain of a piece from the interface edges `T`. -/
noncomputable def f (i : ι) (T : Finset E) : ℕ := nu Tri (G.P i ∪ T) - G.b i

/-- Sum of the baselines. -/
noncomputable def B : ℕ := ∑ i, G.b i

/-- Ways of handing disjoint sets of interface edges to the pieces. -/
noncomputable def splits : Finset (ι → Finset E) := by
  classical exact
  (Fintype.piFinset fun _ => G.S.powerset).filter fun T => Pairwise fun i j => Disjoint (T i) (T j)

/-- The global gain. -/
noncomputable def g : ℕ := G.splits.sup fun T => ∑ i, G.f i (T i)

theorem mem_splits {T : ι → Finset E} :
    T ∈ G.splits ↔ (∀ i, T i ⊆ G.S) ∧ Pairwise fun i j => Disjoint (T i) (T j) := by
  classical
  simp [splits, Fintype.mem_piFinset]

omit [DecidableEq ι] in
theorem b_add_f (i : ι) (T : Finset E) : G.b i + G.f i T = nu Tri (G.P i ∪ T) :=
  Nat.add_sub_cancel' (nu_mono subset_union_left)

omit [DecidableEq ι] in
theorem f_empty (i : ι) : G.f i ∅ = 0 := by simp [f, b]

omit [DecidableEq ι] in
theorem f_mono (i : ι) {T U : Finset E} (h : T ⊆ U) : G.f i T ≤ G.f i U :=
  Nat.sub_le_sub_right (nu_mono (union_subset_union Subset.rfl h)) _

omit [DecidableEq ι] in
theorem f_insert_le (i : ι) (e : E) (T : Finset E) : G.f i (insert e T) ≤ G.f i T + 1 := by
  have := nu_insert_le (Tri := Tri) e (G.P i ∪ T)
  rw [← union_insert, ← G.b_add_f, ← G.b_add_f] at this
  omega

omit [DecidableEq ι] in
theorem f_le_add (i : ι) (T U : Finset E) : G.f i T ≤ G.f i (T ∩ U) + #(T \ U) := by
  have := nu_union_le (Tri := Tri) (G.P i ∪ T ∩ U) (T \ U)
  rw [union_assoc, union_comm (T ∩ U), sdiff_union_inter, ← G.b_add_f, ← G.b_add_f] at this
  omega

theorem sum_f_le_g {T : ι → Finset E} (h : T ∈ G.splits) : ∑ i, G.f i (T i) ≤ G.g := by
  unfold g
  exact le_sup (s := G.splits) (f := fun U : ι → Finset E => ∑ i, G.f i (U i)) h

theorem splits_nonempty : G.splits.Nonempty :=
  ⟨fun _ => ∅, G.mem_splits.2 ⟨fun _ => empty_subset _, fun _ _ _ => disjoint_empty_left _⟩⟩

omit [DecidableEq ι] in
theorem piece_subset_all (i : ι) {T : Finset E} (h : T ⊆ G.S) : G.P i ∪ T ⊆ G.all :=
  union_subset ((subset_biUnion_of_mem G.P (mem_univ i)).trans subset_union_right)
    (h.trans subset_union_left)

/-- **Exact packing optimization.** -/
theorem nu_glue : nu Tri G.all = G.B + G.g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, size⟩ := exists_packing (Tri := Tri) G.all
    obtain ⟨sub, inside, disj⟩ := mem_packings.1 hM
    have home : ∀ t ∈ M, ∃ i, t ⊆ G.P i ∪ G.S := fun t ht => G.located t (sub ht)
    -- send every triangle of the packing to one piece containing it
    classical
    set part : ι → Finset (Finset E) := fun i =>
      M.filter fun t => ∃ h : t ∈ M, (home t h).choose = i with hpart
    have partM : ∀ i, part i ⊆ M := fun i => filter_subset _ _
    have inPiece : ∀ i, ∀ t ∈ part i, t ⊆ G.P i ∪ G.S := by
      intro i t ht
      obtain ⟨-, h, e⟩ := mem_filter.1 ht
      exact e ▸ (home t h).choose_spec
    have cover : #M ≤ ∑ i, #(part i) := by
      refine (card_le_card fun t ht => ?_).trans card_biUnion_le
      exact mem_biUnion.2 ⟨(home t ht).choose, mem_univ _, mem_filter.2 ⟨ht, ht, rfl⟩⟩
    set T : ι → Finset E := fun i => (part i).biUnion id ∩ G.S with hT
    have split : T ∈ G.splits := by
      refine G.mem_splits.2 ⟨fun i => inter_subset_right, fun i j ne => ?_⟩
      refine disjoint_left.2 fun a ha hb => ?_
      obtain ⟨s, hs, as⟩ := mem_biUnion.1 (mem_inter.1 ha).1
      obtain ⟨t, ht, at'⟩ := mem_biUnion.1 (mem_inter.1 hb).1
      obtain ⟨sM, _, es⟩ := mem_filter.1 hs
      obtain ⟨tM, _, et⟩ := mem_filter.1 ht
      rcases eq_or_ne s t with rfl | st
      · exact ne (es.symm.trans et)
      · exact disjoint_left.1 (disj sM tM st) as at'
    have bound : ∀ i, #(part i) ≤ G.b i + G.f i (T i) := by
      intro i
      rw [G.b_add_f]
      refine card_le_nu (mem_packings.2 ⟨(partM i).trans sub, fun t ht a ha => ?_,
        disj.subset (coe_subset.2 (partM i))⟩)
      rcases mem_union.1 (inPiece i t ht ha) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.2 ⟨mem_biUnion.2 ⟨t, ht, ha⟩, h⟩)
    calc nu Tri G.all = #M := size.symm
      _ ≤ ∑ i, #(part i) := cover
      _ ≤ ∑ i, (G.b i + G.f i (T i)) := sum_le_sum fun i _ => bound i
      _ = G.B + ∑ i, G.f i (T i) := sum_add_distrib
      _ ≤ G.B + G.g := Nat.add_le_add_left (G.sum_f_le_g split) _
  · obtain ⟨T, hT, e⟩ := exists_mem_eq_sup _ G.splits_nonempty fun T => ∑ i, G.f i (T i)
    obtain ⟨inS, disjT⟩ := G.mem_splits.1 hT
    have local_ : ∀ i, ∃ N ∈ packings Tri (G.P i ∪ T i), #N = G.b i + G.f i (T i) :=
      fun i => by rw [G.b_add_f]; exact exists_packing _
    choose N hN size using local_
    have cross : ∀ i j, i ≠ j → ∀ s ∈ N i, ∀ t ∈ N j, Disjoint s t := by
      intro i j ne s hs t ht
      refine disjoint_of_subset_left ((mem_packings.1 (hN i)).2.1 s hs)
        (disjoint_of_subset_right ((mem_packings.1 (hN j)).2.1 t ht) ?_)
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨G.apart ne, (G.interface i).mono_right (inS j)⟩,
        ((G.interface j).mono_right (inS i)).symm, disjT ne⟩
    have apartN : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint N := by
      intro i _ j _ ne
      refine disjoint_left.2 fun t hi hj => ?_
      obtain ⟨a, ha⟩ := G.nonempty t ((mem_packings.1 (hN i)).1 hi)
      exact disjoint_left.1 (cross i j ne t hi t hj) ha ha
    have union : univ.biUnion N ∈ packings Tri G.all := by
      refine mem_packings.2 ⟨biUnion_subset.2 fun i _ => (mem_packings.1 (hN i)).1,
        fun t ht => ?_, ?_⟩
      · obtain ⟨i, -, hi⟩ := mem_biUnion.1 ht
        exact ((mem_packings.1 (hN i)).2.1 t hi).trans (G.piece_subset_all i (inS i))
      · intro s hs t ht ne
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 hs
        obtain ⟨j, -, hj⟩ := mem_biUnion.1 ht
        by_cases ij : i = j
        · subst ij
          exact (mem_packings.1 (hN i)).2.2 hi hj ne
        · exact cross i j ij s hi t hj
    have := card_le_nu union
    rw [card_biUnion apartN, sum_congr rfl fun i _ => size i, sum_add_distrib] at this
    change G.B + G.splits.sup _ ≤ _
    rw [e]
    exact this

/-! ### Covers -/

omit [DecidableEq ι] in
/-- Local covers, together with the omitted interface edges, cover the whole graph. -/
theorem cover_glue (T : Finset E) (C : ι → Finset E)
    (hC : ∀ i, C i ∈ covers Tri (G.P i ∪ T)) (sub : T ⊆ G.S) :
    univ.biUnion C ∪ (G.S \ T) ∈ covers Tri G.all := by
  refine mem_covers.2 ⟨union_subset (biUnion_subset.2 fun i _ =>
    (mem_covers.1 (hC i)).1.trans (G.piece_subset_all i sub))
    (sdiff_subset.trans subset_union_left), fun t ht _ => ?_⟩
  by_cases out : (t ∩ (G.S \ T)).Nonempty
  · exact out.mono (inter_subset_inter_left subset_union_right)
  obtain ⟨i, hi⟩ := G.located t ht
  have inside : t ⊆ G.P i ∪ T := by
    intro a ha
    rcases mem_union.1 (hi ha) with h | h
    · exact mem_union_left _ h
    by_cases aT : a ∈ T
    · exact mem_union_right _ aT
    exact absurd ⟨a, mem_inter.2 ⟨ha, mem_sdiff.2 ⟨h, aT⟩⟩⟩ out
  exact ((mem_covers.1 (hC i)).2 t ht inside).mono
    (inter_subset_inter_left ((subset_biUnion_of_mem C (mem_univ i)).trans subset_union_left))

omit [DecidableEq ι] in
/-- Covers of the pieces with sizes at most `c i` give a cover of the whole graph. -/
theorem exists_cover {T : Finset E} (sub : T ⊆ G.S) (c : ι → ℕ)
    (h : ∀ i, ∃ C ∈ covers Tri (G.P i ∪ T), #C ≤ c i) :
    ∃ C ∈ covers Tri G.all, #C ≤ #(G.S \ T) + ∑ i, c i := by
  choose C hC size using h
  refine ⟨_, G.cover_glue T C hC sub, (card_union_le _ _).trans ?_⟩
  rw [add_comm]
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun i _ => size i)) _

/-- Every piece with every interface restriction satisfies Tuza. -/
def Local : Prop := ∀ i, ∀ T ⊆ G.S, Tuza Tri (G.P i ∪ T)

omit [DecidableEq ι] in
theorem local_cover (loc : G.Local) (i : ι) {T : Finset E} (sub : T ⊆ G.S) :
    ∃ C ∈ covers Tri (G.P i ∪ T), #C ≤ 2 * (G.b i + G.f i T) := by
  rw [G.b_add_f]
  exact loc i T sub

omit [DecidableEq ι] in
/-- **The cover inequality.** -/
theorem tau_le (loc : G.Local) {T : Finset E} (sub : T ⊆ G.S) :
    ∃ C ∈ covers Tri G.all, #C ≤ #(G.S \ T) + 2 * G.B + 2 * ∑ i, G.f i T := by
  obtain ⟨C, hC, size⟩ := G.exists_cover sub _ fun i => G.local_cover loc i sub
  refine ⟨C, hC, size.trans (le_of_eq ?_)⟩
  rw [← mul_sum, sum_add_distrib, B]
  ring

/-! ### The certificate -/

/-- The value of the restriction of the interface to `T`. -/
noncomputable def value (T : Finset E) : ℕ := #(G.S \ T) + ∑ i, G.f i T

/-- The profile-union bound `q`. -/
noncomputable def q : ℕ := (G.S.powerset.image G.value).min' ((powerset_nonempty _).image _)

omit [DecidableEq ι] in
theorem q_le {T : Finset E} (h : T ⊆ G.S) : G.q ≤ G.value T :=
  min'_le _ _ (mem_image_of_mem _ (mem_powerset.2 h))

omit [DecidableEq ι] in
theorem exists_q : ∃ T ⊆ G.S, G.value T = G.q := by
  obtain ⟨T, hT, e⟩ := mem_image.1 (min'_mem (G.S.powerset.image G.value)
    ((powerset_nonempty _).image _))
  exact ⟨T, mem_powerset.1 hT, e⟩

/-- **The weak inequality.** -/
theorem g_le_q : G.g ≤ G.q := by
  obtain ⟨T, sub, e⟩ := G.exists_q
  rw [← e]
  refine Finset.sup_le fun U hU => ?_
  obtain ⟨inS, disj⟩ := G.mem_splits.1 hU
  have omitted : ∑ i, #(U i \ T) ≤ #(G.S \ T) := by
    rw [← card_biUnion fun i _ j _ ne => (disj ne).mono sdiff_subset sdiff_subset]
    exact card_le_card (biUnion_subset.2 fun i _ => sdiff_subset_sdiff (inS i) Subset.rfl)
  calc ∑ i, G.f i (U i) ≤ ∑ i, (G.f i T + #(U i \ T)) :=
        sum_le_sum fun i _ => (G.f_le_add i (U i) T).trans
          (Nat.add_le_add_right (G.f_mono i inter_subset_right) _)
    _ = ∑ i, G.f i T + ∑ i, #(U i \ T) := sum_add_distrib
    _ ≤ G.value T := by
        rw [value, add_comm]
        exact Nat.add_le_add_right omitted _

/-- **The certificate.** A minimizer `T` of `q` bounds the excess over twice the packing
number by `2 (q - g) - |S \ T|`. -/
theorem certificate (loc : G.Local) {T : Finset E} (sub : T ⊆ G.S) (min : G.value T = G.q) :
    ∃ C ∈ covers Tri G.all, #C + #(G.S \ T) ≤ 2 * nu Tri G.all + 2 * (G.q - G.g) := by
  obtain ⟨C, hC, size⟩ := G.tau_le loc sub
  refine ⟨C, hC, ?_⟩
  have := G.g_le_q
  have := G.nu_glue
  rw [value] at min
  omega

/-- A cut at least twice the profile-union gap is sufficient. -/
theorem tuza_of_cut (loc : G.Local) {T : Finset E} (sub : T ⊆ G.S) (min : G.value T = G.q)
    (cut : 2 * (G.q - G.g) ≤ #(G.S \ T)) : Tuza Tri G.all := by
  obtain ⟨C, hC, size⟩ := G.certificate loc sub min
  exact ⟨C, hC, by omega⟩

/-- When the profile-union formula is exact, as matroid union gives for submodular gains,
Tuza's inequality transfers across an interface of any size. -/
theorem tuza_of_exact (loc : G.Local) (exact_ : G.g = G.q) : Tuza Tri G.all := by
  obtain ⟨T, sub, min⟩ := G.exists_q
  exact G.tuza_of_cut loc sub min (by omega)

/-! ### Small interfaces -/

omit [DecidableEq ι] in
theorem local_base (loc : G.Local) (i : ι) :
    ∃ C ∈ covers Tri (G.P i ∪ ∅), #C ≤ 2 * G.b i := by
  obtain ⟨C, hC, size⟩ := G.local_cover loc i (empty_subset _)
  rw [G.f_empty, add_zero] at size
  exact ⟨C, hC, size⟩

omit [DecidableEq ι] in
/-- Buying the whole interface and using baseline covers. -/
theorem tau_le_card (loc : G.Local) :
    ∃ C ∈ covers Tri G.all, #C ≤ #G.S + 2 * G.B := by
  obtain ⟨C, hC, size⟩ := G.exists_cover (empty_subset _) _ fun i => G.local_base loc i
  rw [sdiff_empty, ← mul_sum] at size
  exact ⟨C, hC, size⟩

theorem tuza_of_gain_zero (loc : G.Local) (zero : G.g = 0) : Tuza Tri G.all := by
  have full : ∀ i, G.f i G.S = 0 := by
    intro i
    have split : (fun j => if j = i then G.S else ∅) ∈ G.splits := by
      refine G.mem_splits.2 ⟨fun j => ?_, fun j k ne => ?_⟩
      · split_ifs
        exacts [Subset.rfl, empty_subset _]
      · change Disjoint (if j = i then G.S else ∅) (if k = i then G.S else ∅)
        split_ifs with h h'
        · exact absurd (h.trans h'.symm) ne
        all_goals simp
    have := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (G.sum_f_le_g split)
    simp only [ite_true] at this
    omega
  obtain ⟨C, hC, size⟩ := G.tau_le loc (Subset.refl G.S)
  refine ⟨C, hC, ?_⟩
  rw [sum_eq_zero fun i _ => full i, sdiff_self, G.nu_glue, zero] at *
  simpa using size

/-- **Interfaces of at most two edges.** -/
theorem tuza_of_card_le_two (loc : G.Local) (two : #G.S ≤ 2) : Tuza Tri G.all := by
  rcases Nat.eq_zero_or_pos G.g with zero | pos
  · exact G.tuza_of_gain_zero loc zero
  obtain ⟨C, hC, size⟩ := G.tau_le_card loc
  refine ⟨C, hC, ?_⟩
  rw [G.nu_glue]
  omega

/-- **Three interface edges** always give the factor two up to one edge. -/
theorem tau_le_succ (loc : G.Local) (three : #G.S = 3) :
    ∃ C ∈ covers Tri G.all, #C ≤ 2 * nu Tri G.all + 1 := by
  rcases Nat.eq_zero_or_pos G.g with zero | pos
  · obtain ⟨C, hC, size⟩ := G.tuza_of_gain_zero loc zero
    exact ⟨C, hC, by omega⟩
  obtain ⟨C, hC, size⟩ := G.tau_le_card loc
  refine ⟨C, hC, ?_⟩
  rw [G.nu_glue]
  omega

/-- Gains of different pieces on disjoint interface sets add up. -/
theorem two_gains {i j : ι} (ne : i ≠ j) {T U : Finset E} (hT : T ⊆ G.S) (hU : U ⊆ G.S)
    (disj : Disjoint T U) : G.f i T + G.f j U ≤ G.g := by
  set V : ι → Finset E := fun k => if k = i then T else if k = j then U else ∅ with hV
  have split : V ∈ G.splits := by
    refine G.mem_splits.2 ⟨fun k => ?_, fun k l kl => ?_⟩
    · simp only [hV]
      split_ifs
      exacts [hT, hU, empty_subset _]
    · simp only [hV]
      split_ifs <;> first
        | exact disj
        | exact disj.symm
        | exact disjoint_empty_left _
        | exact disjoint_empty_right _
        | exact absurd (by subst_vars; rfl) kl
  refine le_trans ?_ (G.sum_f_le_g split)
  have := sum_le_univ_sum_of_nonneg (s := {i, j}) (f := fun k => G.f k (V k))
    fun _ => Nat.zero_le _
  rw [sum_pair ne] at this
  simpa [hV, ne.symm] using this

/-! ### What a three-edge obstruction would require -/

/-- The properties of a failure of the factor two across three interface edges. -/
structure Obstruction (i : ι) : Prop where
  /-- The global gain is one. -/
  gain : G.g = 1
  /-- Every interface edge is active in the piece `i`. -/
  active : ∀ e ∈ G.S, G.f i {e} = 1
  /-- No other piece gains on a proper subset of the interface. -/
  silent : ∀ j ≠ i, ∀ T ⊂ G.S, G.f j T = 0
  /-- Some other piece gains on the full interface. -/
  partner : ∃ j ≠ i, G.f j G.S = 1
  /-- The covering number of the active piece on `T` is `2 b + min 2 |T|`. -/
  cover_active : ∀ T ⊆ G.S, ∀ C ∈ covers Tri (G.P i ∪ T), 2 * G.b i + min 2 #T ≤ #C
  /-- Every minimum cover of the full active piece avoids the interface. -/
  avoids : ∀ C ∈ covers Tri (G.P i ∪ G.S), #C = 2 * G.b i + 2 → Disjoint C G.S
  /-- Every other piece is tight on every proper restriction. -/
  cover_other : ∀ j ≠ i, ∀ T ⊂ G.S, ∀ C ∈ covers Tri (G.P j ∪ T), 2 * G.b j ≤ #C

/-- A cover of the whole graph from covers of one piece, and of all the others. -/
theorem assemble (loc : G.Local) (i : ι) {T : Finset E} (sub : T ⊆ G.S) {C : Finset E}
    (hC : C ∈ covers Tri (G.P i ∪ T)) (zero : ∀ j ≠ i, G.f j T = 0) :
    ∃ D ∈ covers Tri G.all, #D + 2 * G.b i ≤ #(G.S \ T) + #C + 2 * G.B := by
  have h : ∀ j, ∃ D ∈ covers Tri (G.P j ∪ T), #D ≤ if j = i then #C else 2 * G.b j := by
    intro j
    split_ifs with e
    · subst e
      exact ⟨C, hC, le_rfl⟩
    obtain ⟨D, hD, size⟩ := G.local_cover loc j sub
    rw [zero j e, add_zero] at size
    exact ⟨D, hD, size⟩
  obtain ⟨D, hD, size⟩ := G.exists_cover sub _ h
  refine ⟨D, hD, ?_⟩
  have sum : (∑ j, if j = i then #C else 2 * G.b j) + 2 * G.b i = #C + 2 * G.B := by
    rw [B, mul_sum, ← sum_erase_add univ _ (mem_univ i), ← sum_erase_add univ
      (fun j => 2 * G.b j) (mem_univ i), ite_eq_left rfl]
    rw [sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)]
    ring
  omega

/-- **The three-edge obstruction.** If Tuza fails across three interface edges, then the
pieces have the stated rigid form. -/
theorem obstruction (loc : G.Local) (three : #G.S = 3) (fails : ¬Tuza Tri G.all) :
    ∃ i, G.Obstruction i := by
  have big : ∀ C ∈ covers Tri G.all, 2 * G.B + 2 * G.g < #C := by
    intro C hC
    by_contra h
    exact fails ⟨C, hC, by rw [G.nu_glue]; omega⟩
  have one : G.g = 1 := by
    rcases Nat.lt_trichotomy G.g 1 with h | h | h
    · exact absurd (G.tuza_of_gain_zero loc (by omega)) fails
    · exact h
    obtain ⟨C, hC, size⟩ := G.tau_le_card loc
    have := big C hC
    omega
  have active : ∀ e ∈ G.S, ∃ i, G.f i {e} ≠ 0 := by
    intro e he
    by_contra h
    push Not at h
    have sub : ({e} : Finset E) ⊆ G.S := singleton_subset_iff.2 he
    obtain ⟨C, hC, size⟩ := G.tau_le loc sub
    have := big C hC
    have : #(G.S \ {e}) = 2 := by rw [card_sdiff_of_subset sub, three, card_singleton]
    rw [sum_eq_zero fun i _ => h i] at size
    omega
  obtain ⟨e, he⟩ := card_pos.1 (show 0 < #G.S by omega)
  obtain ⟨i, hi⟩ := active e he
  have single : ∀ a ∈ G.S, ({a} : Finset E) ⊆ G.S := fun a ha => singleton_subset_iff.2 ha
  have mine : ∀ a ∈ G.S, G.f i {a} ≠ 0 := by
    intro a ha
    rcases eq_or_ne a e with rfl | ne
    · exact hi
    obtain ⟨j, hj⟩ := active a ha
    rcases eq_or_ne j i with rfl | ji
    · exact hj
    have := G.two_gains ji (single a ha) (single e he) (by simpa using ne)
    omega
  have le_one : ∀ j, ∀ T ⊆ G.S, G.f j T ≤ 1 := by
    intro j T sub
    have := G.two_gains (i := j) (T := T) (U := ∅) (j := if j = i then i else i)
    by_cases h : j = i
    · have split : (fun k => if k = j then T else ∅) ∈ G.splits := by
        refine G.mem_splits.2 ⟨fun k => ?_, fun k l ne => ?_⟩
        · split_ifs
          exacts [sub, empty_subset _]
        · change Disjoint (if k = j then T else ∅) (if l = j then T else ∅)
          split_ifs with h1 h2
          · exact absurd (h1.trans h2.symm) ne
          all_goals simp
      have := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
        (G.sum_f_le_g split)
      simp only [ite_true] at this
      omega
    · have := G.two_gains h sub (empty_subset _) (disjoint_empty_right _)
      omega
  have active_one : ∀ a ∈ G.S, G.f i {a} = 1 := fun a ha => by
    have := le_one i _ (single a ha)
    have := mine a ha
    omega
  have silent : ∀ j ≠ i, ∀ T ⊂ G.S, G.f j T = 0 := by
    intro j ne T proper
    obtain ⟨a, ha, out⟩ := exists_of_ssubset proper
    have := G.two_gains ne proper.subset (single a ha) (disjoint_singleton_right.2 out)
    have := active_one a ha
    omega
  have full_le : 1 ≤ G.f i G.S :=
    (active_one e he).symm.le.trans (G.f_mono i (single e he))
  have partner : ∃ j ≠ i, G.f j G.S = 1 := by
    by_contra h
    push Not at h
    have zero : ∀ j ≠ i, G.f j G.S = 0 := fun j ne => by
      have := le_one j _ Subset.rfl
      have := h j ne
      omega
    obtain ⟨C, hC, size⟩ := G.local_cover loc i Subset.rfl
    obtain ⟨D, hD, total⟩ := G.assemble loc i Subset.rfl hC zero
    have := big D hD
    have := le_one i _ Subset.rfl
    rw [sdiff_self] at total
    simp only [bot_eq_empty, card_empty, zero_add] at total
    omega
  -- no cover of the full active piece is small, nor uses the interface at size `2 b + 2`
  have baseline : ∀ j ≠ i, ∀ s ∈ G.S, G.f j (G.S.erase s) = 0 := fun j ne s hs =>
    silent j ne _ (erase_ssubset hs)
  have no_use : ∀ C ∈ covers Tri (G.P i ∪ G.S), ∀ s ∈ G.S, s ∈ C → 2 * G.b i + 2 < #C := by
    intro C hC s hs sC
    have restricted : C ∈ covers Tri (G.P i ∪ G.S) := hC
    -- the other pieces are covered after deleting `s`, which `C` already contains
    have h : ∀ j, ∃ D ∈ covers Tri (G.P j ∪ G.S.erase s),
        #D ≤ if j = i then #C - 1 else 2 * G.b j := by
      intro j
      split_ifs with e'
      · subst e'
        obtain ⟨-, meets⟩ := mem_covers.1 restricted
        have out : s ∉ G.P j ∪ G.S.erase s := by
          rw [mem_union, not_or]
          exact ⟨fun h => disjoint_left.1 (G.interface j) h hs, notMem_erase _ _⟩
        refine ⟨C ∩ (G.P j ∪ G.S.erase s), mem_covers.2 ⟨inter_subset_right, fun t ht inside =>
          ?_⟩, ?_⟩
        · obtain ⟨a, ha⟩ := meets t ht
            (inside.trans (union_subset_union Subset.rfl (erase_subset _ _)))
          obtain ⟨at', aC⟩ := mem_inter.1 ha
          exact ⟨a, mem_inter.2 ⟨at', mem_inter.2 ⟨aC, inside at'⟩⟩⟩
        · rw [← card_erase_of_mem sC]
          exact card_le_card fun a ha => mem_erase.2
            ⟨fun e => out (e ▸ (mem_inter.1 ha).2), (mem_inter.1 ha).1⟩
      obtain ⟨D, hD, size⟩ := G.local_cover loc j (erase_subset s G.S)
      rw [baseline j e' s hs, add_zero] at size
      exact ⟨D, hD, size⟩
    choose D hD size using h
    have whole : univ.biUnion D ∪ {s} ∈ covers Tri G.all := by
      have := G.cover_glue (G.S.erase s) D hD (erase_subset _ _)
      rwa [sdiff_erase hs, sdiff_self, bot_eq_empty, insert_empty] at this
    have bound := big _ whole
    by_contra small
    have inD : #(univ.biUnion D ∪ {s}) ≤ ∑ j, (if j = i then #C - 1 else 2 * G.b j) + 1 :=
      (card_union_le _ _).trans (Nat.add_le_add
        (card_biUnion_le.trans (sum_le_sum fun j _ => size j)) (card_singleton _).le)
    have sum : (∑ j, if j = i then #C - 1 else 2 * G.b j) + 2 * G.b i =
        #C - 1 + 2 * G.B := by
      rw [B, mul_sum, ← sum_erase_add univ _ (mem_univ i), ← sum_erase_add univ
        (fun j => 2 * G.b j) (mem_univ i), ite_eq_left rfl]
      rw [sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)]
      ring
    have := card_pos.2 ⟨s, sC⟩
    omega
  have no_small : ∀ C ∈ covers Tri (G.P i ∪ G.S), 2 * G.b i + 2 ≤ #C := by
    intro C hC
    by_contra small
    obtain ⟨sub, meets⟩ := mem_covers.1 hC
    have : C ∪ {e} ∈ covers Tri (G.P i ∪ G.S) := by
      refine mem_covers.2 ⟨union_subset sub (singleton_subset_iff.2 (mem_union_right _ he)),
        fun t ht inside => (meets t ht inside).mono (inter_subset_inter_left subset_union_left)⟩
    have := no_use _ this e he (mem_union_right _ (mem_singleton_self _))
    have := card_union_le C {e}
    rw [card_singleton] at this
    omega
  have erased : ∀ s ∈ G.S, ∀ C ∈ covers Tri (G.P i ∪ G.S.erase s), 2 * G.b i + 2 ≤ #C := by
    intro s hs C hC
    by_contra small
    have whole : C ∪ {s} ∈ covers Tri (G.P i ∪ G.S) := by
      have := cover_union (A := {s}) hC
      rwa [union_assoc, union_comm (G.S.erase s), ← insert_eq, insert_erase hs] at this
    have := no_use _ whole s hs (mem_union_right _ (mem_singleton_self _))
    have := card_union_le C {s}
    rw [card_singleton] at this
    omega
  have cover_active : ∀ T ⊆ G.S, ∀ C ∈ covers Tri (G.P i ∪ T), 2 * G.b i + min 2 #T ≤ #C := by
    intro T sub C hC
    have le := card_le_card sub
    -- extend `T` by one edge at a time up to a two-edge set
    have step : ∀ U : Finset E, ∀ a : E, ∀ D ∈ covers Tri (G.P i ∪ U),
        D ∪ {a} ∈ covers Tri (G.P i ∪ insert a U) := by
      intro U a D hD
      have := cover_union (A := {a}) hD
      rwa [union_assoc, union_comm U, ← insert_eq] at this
    have card_step : ∀ D : Finset E, ∀ a, #(D ∪ {a}) ≤ #D + 1 := fun D a =>
      (card_union_le _ _).trans (by rw [card_singleton])
    have two : ∀ U ⊆ G.S, #U = 2 → ∀ D ∈ covers Tri (G.P i ∪ U), 2 * G.b i + 2 ≤ #D := by
      intro U hU size D hD
      have : #(G.S \ U) = 1 := by rw [card_sdiff_of_subset hU, three, size]
      obtain ⟨s, hs⟩ := card_eq_one.1 this
      have sS : s ∈ G.S := (mem_sdiff.1 (hs.symm ▸ mem_singleton_self s : s ∈ G.S \ U)).1
      have : U = G.S.erase s := by
        rw [erase_eq, ← hs, Finset.sdiff_sdiff_eq_self hU]
      exact erased s sS D (this ▸ hD)
    have small : #T = 0 ∨ #T = 1 ∨ #T = 2 ∨ #T = 3 := by omega
    rcases small with h | h | h | h
    · rw [card_eq_zero] at h
      subst h
      obtain ⟨u, v, ne, uv⟩ : ∃ u v, u ≠ v ∧ ({u, v} : Finset E) ⊆ G.S := by
        obtain ⟨U, hU, size⟩ := exists_subset_card_eq (show 2 ≤ #G.S by omega)
        obtain ⟨u, v, ne, rfl⟩ := card_eq_two.1 size
        exact ⟨u, v, ne, hU⟩
      have uS : u ∈ G.S := uv (mem_insert_self _ _)
      have vS : v ∈ G.S := uv (mem_insert_of_mem (mem_singleton_self _))
      have first := step ∅ u C hC
      rw [insert_empty] at first
      have := two {v, u} (insert_subset vS (singleton_subset_iff.2 uS)) (card_pair ne.symm) _
        (step {u} v _ first)
      have := card_step C u
      have := card_step (C ∪ {u}) v
      simp only [card_empty]
      omega
    · obtain ⟨u, rfl⟩ := card_eq_one.1 h
      have uS : u ∈ G.S := sub (mem_singleton_self u)
      obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(G.S.erase u) by
        rw [card_erase_of_mem uS]; omega)
      obtain ⟨vu, vS⟩ := mem_erase.1 hv
      have := two {v, u} (insert_subset vS sub) (card_pair vu) _ (step {u} v C hC)
      have := card_step C v
      omega
    · have := two T sub h C hC
      omega
    · have : T = G.S := eq_of_subset_of_card_le sub (by omega)
      subst this
      have := no_small C hC
      omega
  refine ⟨i, one, active_one, silent, partner, cover_active, fun C hC size => ?_, ?_⟩
  · refine disjoint_left.2 fun s sC sS => ?_
    have := no_use C hC s sS sC
    omega
  · intro j ne T proper C hC
    by_contra small
    have sub := proper.subset
    have lt : #T < 3 := three ▸ card_lt_card proper
    -- a cover of the active piece of size `2 b + min 2 |T|`
    obtain ⟨A, hA, sizeA⟩ : ∃ A ∈ covers Tri (G.P i ∪ T), #A ≤ 2 * G.b i + min 2 #T := by
      have cases : #T = 0 ∨ #T = 1 ∨ #T = 2 := by omega
      rcases cases with h | h | h
      · rw [card_eq_zero] at h
        subst h
        simpa using G.local_base loc i
      · obtain ⟨u, rfl⟩ := card_eq_one.1 h
        obtain ⟨A, hA, size⟩ := G.local_base loc i
        have := cover_union (A := {u}) hA
        rw [union_empty] at this
        refine ⟨A ∪ {u}, this, (card_union_le A {u}).trans ?_⟩
        simp only [card_singleton]
        omega
      · obtain ⟨A, hA, size⟩ := G.local_cover loc i sub
        have := le_one i T sub
        exact ⟨A, hA, by omega⟩
    let c : ι → ℕ := fun k => if k = i then #A else if k = j then #C else 2 * G.b k
    have h : ∀ k, ∃ D ∈ covers Tri (G.P k ∪ T), #D ≤ c k := by
      intro k
      simp only [c]
      split_ifs with ki kj
      · subst ki
        exact ⟨A, hA, le_rfl⟩
      · subst kj
        exact ⟨C, hC, le_rfl⟩
      obtain ⟨D, hD, size⟩ := G.local_cover loc k sub
      rw [silent k ki T proper, add_zero] at size
      exact ⟨D, hD, size⟩
    obtain ⟨D, hD, size⟩ := G.exists_cover sub c h
    have bound := big D hD
    have sum : ∑ k, c k + 2 * G.b i + 2 * G.b j = #A + #C + 2 * G.B := by
      have jm : j ∈ univ.erase i := mem_erase.2 ⟨ne, mem_univ _⟩
      rw [B, mul_sum, ← sum_erase_add univ c (mem_univ i), ← sum_erase_add _ c jm,
        ← sum_erase_add univ (fun k => 2 * G.b k) (mem_univ i),
        ← sum_erase_add _ (fun k => 2 * G.b k) jm]
      have rest : ∑ k ∈ (univ.erase i).erase j, c k =
          ∑ k ∈ (univ.erase i).erase j, 2 * G.b k := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨kj, hk⟩ := mem_erase.1 hk
        simp only [c, ite_eq_right (ne_of_mem_erase hk), ite_eq_right kj]
      have ci : c i = #A := ite_eq_left rfl
      have cj : c j = #C := by simp only [c, ite_eq_right ne, ite_true]
      rw [rest, ci, cj]
      ring
    have : #(G.S \ T) + #T = 3 := by rw [card_sdiff_add_card_eq_card sub, three]
    omega

/-! ### A triangle as the interface, and edge subgraphs -/

/-- **A triangle interface.** If the three interface edges form a triangle, Tuza's
inequality transfers. -/
theorem tuza_of_triangle (loc : G.Local) (three : #G.S = 3) (triangle : G.S ∈ Tri) :
    Tuza Tri G.all := by
  by_contra fails
  obtain ⟨i, o⟩ := G.obstruction loc three fails
  obtain ⟨C, hC, size⟩ := G.local_cover loc i (Subset.refl G.S)
  have low := o.cover_active G.S Subset.rfl C hC
  have le : G.f i G.S ≤ 1 := by
    have split : (fun k => if k = i then G.S else ∅) ∈ G.splits := by
      refine G.mem_splits.2 ⟨fun k => ?_, fun k l ne => ?_⟩
      · split_ifs
        exacts [Subset.rfl, empty_subset _]
      · change Disjoint (if k = i then G.S else ∅) (if l = i then G.S else ∅)
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) ne
        all_goals simp
    have := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (G.sum_f_le_g split)
    rw [o.gain] at this
    simpa using this
  have disj := o.avoids C hC (by omega)
  obtain ⟨a, ha⟩ := (mem_covers.1 hC).2 G.S triangle subset_union_right
  obtain ⟨aS, aC⟩ := mem_inter.1 ha
  exact disjoint_left.1 disj aC aS

/-- The pieces cut down to the edge set `F`. -/
def restrict (F : Finset E) : Gluing (Tri.filter (· ⊆ F)) ι where
  S := G.S ∩ F
  P i := G.P i ∩ F
  interface i := (G.interface i).mono inter_subset_left inter_subset_left
  apart _ _ ne := (G.apart ne).mono inter_subset_left inter_subset_left
  located t ht := by
    obtain ⟨tT, tF⟩ := mem_filter.1 ht
    obtain ⟨i, hi⟩ := G.located t tT
    refine ⟨i, fun a ha => ?_⟩
    rcases mem_union.1 (hi ha) with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨h, tF ha⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨h, tF ha⟩)
  nonempty t ht := G.nonempty t (mem_filter.1 ht).1

end Gluing

/-- Restricting the triangle family to `F` changes nothing inside `F`. -/
theorem tuza_filter {F H : Finset E} (h : H ⊆ F) :
    Tuza (Tri.filter (· ⊆ F)) H ↔ Tuza Tri H := by
  have p : packings (Tri.filter (· ⊆ F)) H = packings Tri H := by
    ext M
    simp only [mem_packings]
    refine ⟨fun ⟨sub, rest⟩ => ⟨sub.trans (filter_subset _ _), rest⟩, fun ⟨sub, inside, disj⟩ =>
      ⟨fun t ht => mem_filter.2 ⟨sub ht, (inside t ht).trans h⟩, inside, disj⟩⟩
  have c : covers (Tri.filter (· ⊆ F)) H = covers Tri H := by
    ext C
    simp only [mem_covers, mem_filter]
    exact ⟨fun ⟨sub, m⟩ => ⟨sub, fun t ht inside => m t ⟨ht, inside.trans h⟩ inside⟩,
      fun ⟨sub, m⟩ => ⟨sub, fun t ht inside => m t ht.1 inside⟩⟩
  rw [Tuza, Tuza, nu, nu, p, c]

namespace Gluing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Gluing Tri ι)

/-- Every edge subgraph of every piece satisfies Tuza. -/
def Hereditary : Prop := ∀ i, ∀ H ⊆ G.P i ∪ G.S, Tuza Tri H

/-- **Closure under gluing.** If every edge subgraph of every piece satisfies Tuza, then so
does every edge subgraph of the union, across at most two edges or across a triangle. -/
theorem tuza_hereditary (her : G.Hereditary)
    (small : #G.S ≤ 2 ∨ #G.S = 3 ∧ G.S ∈ Tri) {F : Finset E} (sub : F ⊆ G.all) :
    Tuza Tri F := by
  set R := G.restrict F with hR
  have whole : R.all = F := by
    ext a
    simp only [all, hR, restrict, mem_union, mem_inter, mem_biUnion, mem_univ, true_and]
    refine ⟨fun h => ?_, fun ha => ?_⟩
    · rcases h with h | ⟨_, h⟩
      exacts [h.2, h.2]
    rcases mem_union.1 (sub ha) with h | h
    · exact .inl ⟨h, ha⟩
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
    exact .inr ⟨i, hi, ha⟩
  have loc : R.Local := by
    intro i T hT
    have inside : G.P i ∩ F ∪ T ⊆ F :=
      union_subset inter_subset_right (hT.trans inter_subset_right)
    exact (tuza_filter inside).2 (her i _
      (union_subset_union inter_subset_left (hT.trans inter_subset_left)))
  suffices Tuza (Tri.filter (· ⊆ F)) R.all by
    rw [whole] at this
    exact (tuza_filter Subset.rfl).1 this
  have le : #R.S ≤ #G.S := card_le_card inter_subset_left
  rcases small with two | ⟨three, triangle⟩
  · exact R.tuza_of_card_le_two loc (le.trans two)
  by_cases inF : G.S ⊆ F
  · have same : R.S = G.S := inter_eq_left.2 inF
    exact R.tuza_of_triangle loc (same ▸ three) (same ▸ mem_filter.2 ⟨triangle, inF⟩)
  have : #R.S < #G.S := card_lt_card
    ⟨inter_subset_left, fun h => inF (h.trans inter_subset_right)⟩
  exact R.tuza_of_card_le_two loc (by omega)

end Gluing

/-! ### The gains need not be submodular -/

/-- Edges `ab, bc, ca, ax, bx, by, cy` are numbered `0, …, 6`. -/
def chordalTriangles : Finset (Finset (Fin 7)) := {{0, 1, 2}, {0, 3, 4}, {1, 5, 6}}

set_option maxRecDepth 8000 in
/-- One piece with interface `{ax, cy}`. -/
def chordalPiece : Gluing chordalTriangles Unit where
  S := {3, 6}
  P _ := {0, 1, 2, 4, 5}
  interface _ := by decide
  apart _ _ ne := absurd (Subsingleton.elim _ _) ne
  located t ht := ⟨(), by
    revert t
    decide⟩
  nonempty := by decide

set_option maxRecDepth 8000 in
/-- Neither interface edge alone gains a triangle, but the two together gain one. -/
theorem not_submodular :
    chordalPiece.f () {3} = 0 ∧ chordalPiece.f () {6} = 0 ∧
      chordalPiece.f () {3, 6} = 1 := by
  have exactly : ∀ (F : Finset (Fin 7)) (M : Finset (Finset (Fin 7))) (C : Finset (Fin 7)),
      M ⊆ chordalTriangles → (∀ t ∈ M, t ⊆ F) → (∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t) →
      C ⊆ F → (∀ t ∈ chordalTriangles, t ⊆ F → (t ∩ C).Nonempty) → #M = #C →
      nu chordalTriangles F = #C := by
    intro F M C h1 h2 h3 h4 h5 e
    refine le_antisymm (nu_le_card_cover (mem_covers.2 ⟨h4, h5⟩)) (e ▸ card_le_nu ?_)
    exact mem_packings.2 ⟨h1, h2, fun s hs t ht ne => h3 s hs t ht ne⟩
  have base := exactly {0, 1, 2, 4, 5} {{0, 1, 2}} {0} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have left := exactly ({0, 1, 2, 4, 5} ∪ {3}) {{0, 1, 2}} {0} (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have right := exactly ({0, 1, 2, 4, 5} ∪ {6}) {{0, 1, 2}} {1} (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have both := exactly ({0, 1, 2, 4, 5} ∪ {3, 6}) {{0, 3, 4}, {1, 5, 6}} {0, 1} (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [Gluing.f, Gluing.b, chordalPiece]
  rw [base, left, right, both]
  decide

end TuzaInterfaces
