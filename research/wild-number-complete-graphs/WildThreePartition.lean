import WildThreeDefs

/-!
# Seven triples and fourteen wild edges

The root z completes the matchings. After its deletion, test the unions
of rows avoiding a distinguished seed triple. A cut missed by the two
wild edges in every triple respects the partition, so one of its sides
is among the tested unions.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {z : V} {P : Finset (Finset V)}

/-- A partition of the nonroot points into seven triples. -/
structure SevenTriples (z : V) (P : Finset (Finset V)) : Prop where
  number : P.card = 7
  three : ∀ T ∈ P, T.card = 3
  avoid : ∀ T ∈ P, z ∉ T
  separate : ∀ T ∈ P, ∀ U ∈ P, T ≠ U → Disjoint T U
  cover : ∀ x, x ≠ z → ∃ T ∈ P, x ∈ T

variable (F : Factorization V C)

/-- R consists of the six rows other than the seed. -/
def SpoiledSeven (z : V) (R : Finset (Finset V)) (c : C) : Prop :=
  ∃ U ⊆ R, U.Nonempty ∧ F.ThreeClosed z c (U.biUnion id)

def SurvivingSeven (z : V) (P : Finset (Finset V)) : Prop :=
  SevenTriples z P ∧ ∃ T ∈ P, ∀ c, ¬ F.SpoiledSeven z (P.erase T) c

/-- Count unordered partitions, each of which has some successful seed. -/
def ManySeven (z : V) (n : ℕ) : Prop :=
  ∃ L : Finset (Finset (Finset V)), n ≤ L.card ∧ ∀ P ∈ L, F.SurvivingSeven z P

/-- For a tree on one triple, equality of membership along its two edges
forces equality of membership on the whole triple. -/
private theorem two_edges (T : Finset V) :
    ∃ E : Finset (Finset V), T.card = 3 →
      E.card = 2 ∧ (∀ e ∈ E, e.card = 2 ∧ e ⊆ T) ∧
      ∀ S : Finset V, (∀ x y, ({x,y} : Finset V) ∈ E → (x ∈ S ↔ y ∈ S)) →
        ∀ x ∈ T, x ∈ S → T ⊆ S := by
  by_cases size : T.card = 3
  · obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := card_eq_three.mp size
    refine ⟨{{a,b},{a,d}}, fun _ => ⟨card_pair ?_, ?_, ?_⟩⟩
    · intro eq
      have mem : b ∈ ({a,d} : Finset V) := eq ▸ (show b ∈ ({a,b} : Finset V) by simp)
      simp [ab.symm,bd] at mem
    · intro e he
      rcases mem_insert.mp he with rfl | h
      · exact ⟨card_pair ab, by simp [insert_subset_iff]⟩
      obtain rfl := mem_singleton.mp h
      exact ⟨card_pair ad, by simp [insert_subset_iff]⟩
    intro S same
    have all (x : V) (hx : x ∈ ({a,b,d} : Finset V)) : a ∈ S ↔ x ∈ S := by
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact same _ _ (by simp)
      exact same _ _ (by simp)
    exact fun x hx xs y hy => (all y hy).mp ((all x hx).mpr xs)
  exact ⟨∅, fun h => (size h).elim⟩

private theorem SevenTriples.forest (h : SevenTriples z P) :
    ∃ E : Finset (Finset V), E.card = 14 ∧ (∀ e ∈ E, e.card = 2 ∧ z ∉ e) ∧
      ∀ S : Finset V, (∀ x y, ({x,y} : Finset V) ∈ E → (x ∈ S ↔ y ∈ S)) →
        ∀ T ∈ P, ∀ x ∈ T, x ∈ S → T ⊆ S := by
  choose tree spec using (two_edges (V := V))
  have ok (T) (ht : T ∈ P) := spec T (h.three T ht)
  have dis : (P : Set (Finset V)).PairwiseDisjoint tree := by
    intro T ht U hu ne
    refine disjoint_left.mpr ?_
    intro e et eu
    obtain ⟨sz,st⟩ := (ok T ht).2.1 e et
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by omega)
    exact disjoint_left.mp (h.separate _ ht _ hu ne) (st hv) (((ok U hu).2.1 e eu).2 hv)
  refine ⟨P.biUnion tree,?_,?_,?_⟩
  · rw [card_biUnion dis,sum_const_nat (fun T ht => (ok T ht).1),h.number]
  · intro e he
    obtain ⟨T,ht,et⟩ := mem_biUnion.mp he
    obtain ⟨sz,sub⟩ := (ok T ht).2.1 e et
    exact ⟨sz,fun hz => h.avoid _ ht (sub hz)⟩
  intro S same T ht
  exact (ok T ht).2.2 S fun x y he => same x y (mem_biUnion.mpr ⟨T,ht,he⟩)

/-- A nonempty closed set which misses one seed point and respects the
triples is the union of a nonempty selection of the six remaining rows. -/
private theorem SevenTriples.spoiled {F : Factorization V C} (h : SevenTriples z P)
    {T S : Finset V} {a : V} {c : C} (ha : a ∈ T) (out : a ∉ S)
    (hz : z ∉ S) (pos : S.Nonempty) (closed : F.ThreeClosed z c S)
    (whole : ∀ U ∈ P, ∀ x ∈ U, x ∈ S → U ⊆ S) : F.SpoiledSeven z (P.erase T) c := by
  let R := P.filter (· ⊆ S)
  have sub : R ⊆ P.erase T := by
    intro U hu
    obtain ⟨up,us⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨fun eq => out (us (eq.symm ▸ ha)),up⟩
  have equal : R.biUnion id = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨U,hu,xu⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hu).2 xu
    intro hx
    obtain ⟨U,hu,xu⟩ := h.cover x (fun eq => hz (eq ▸ hx))
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hu,whole _ hu _ xu hx⟩,xu⟩
  obtain ⟨x,hx⟩ := pos
  obtain ⟨U,hu,_⟩ := mem_biUnion.mp (show x ∈ R.biUnion id by rwa [equal])
  exact ⟨R,sub,⟨U,hu⟩,by rwa [equal]⟩

variable [Fintype V]

/-- Fourteen wild edges after deleting the root. Every nontrivial cut
is crossed by an edge of the prescribed colour or a wild edge. -/
def Winning14 (z : V) : Prop :=
  ∃ E : Finset (Finset V), E.card = 14 ∧
    (∀ e ∈ E, e.card = 2 ∧ z ∉ e) ∧
    ∀ c : C, ∀ A : Finset V, z ∉ A → A.Nonempty → (univ.erase z \ A).Nonempty →
      ∃ x ∈ A, ∃ y ∈ univ.erase z \ A, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E

/-- Fourteen wild edges for the full factorization, including the root. -/
def FullWinning14 : Prop :=
  ∃ E : Finset (Finset V), E.card = 14 ∧ (∀ e ∈ E, e.card = 2) ∧
    ∀ c : C, ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E

variable {F : Factorization V C}

theorem SurvivingSeven.winning (g : F.SurvivingSeven z P) : F.Winning14 z := by
  obtain ⟨h,T,ht,good⟩ := g
  obtain ⟨E,sz,edges,respect⟩ := h.forest
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by rw [h.three _ ht]; decide)
  refine ⟨E,sz,edges,?_⟩
  intro c A za left right
  by_contra none
  -- Take the side of the cut missing a fixed point of the seed.
  have side : ∃ S : Finset V, z ∉ S ∧ S.Nonempty ∧ a ∉ S ∧
      ∀ x ∈ S, ∀ y ∉ S, y ≠ z → ¬ (F.mate c x = y ∨ ({x,y} : Finset V) ∈ E) := by
    by_cases aa : a ∈ A
    · refine ⟨univ.erase z \ A, by simp, right, fun m => (mem_sdiff.mp m).2 aa, ?_⟩
      intro x hx y hy ne e
      have ya : y ∈ A := by
        by_contra out
        exact hy (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,out⟩)
      apply none
      refine ⟨y,ya,x,hx,?_⟩
      rcases e with rfl | e
      · exact .inl (F.invol _ _)
      exact .inr (by rwa [pair_comm])
    exact ⟨A,za,left,aa,fun x hx y hy ne e =>
      none ⟨x,hx,y,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,hy⟩,e⟩⟩
  obtain ⟨S,hz,pos,out,cut⟩ := side
  apply good c
  refine h.spoiled ha out hz pos ?_ (respect S ?_)
  · intro x hx
    unfold oddMate
    split
    · exact hx
    next ne => exact by_contra fun gone => cut _ hx _ gone ne (.inl rfl)
  intro x y xy
  have avoid := (edges _ xy).2
  constructor
  · intro xs
    by_contra ys
    exact cut _ xs _ ys (fun e => avoid (e ▸ (show y ∈ ({x,y} : Finset V) by simp))) (.inr xy)
  intro ys
  by_contra xs
  exact cut _ ys _ xs (fun e => avoid (e ▸ (show x ∈ ({x,y} : Finset V) by simp)))
    (.inr (by rwa [pair_comm]))

theorem ManySeven.winning {n : ℕ} (g : F.ManySeven z n) (pos : 0 < n) : F.Winning14 z := by
  obtain ⟨L,sz,good⟩ := g
  obtain ⟨P,hp⟩ := card_pos.mp (pos.trans_le sz)
  exact (good _ hp).winning

/-- Restoring the root adds its matching edge to each colour. The same
fourteen wild edges then suffice on the full vertex set. -/
theorem Winning14.restore (g : F.Winning14 z) : F.FullWinning14 := by
  obtain ⟨E,sz,edges,win⟩ := g
  refine ⟨E,sz,fun e he => (edges _ he).1,?_⟩
  intro c
  have away (A : Finset V) (za : z ∉ A) (pos : A.Nonempty) :
      ∃ x ∈ A, ∃ y ∈ Aᶜ, F.mate c x = y ∨ ({x,y} : Finset V) ∈ E := by
    by_cases m : F.mate c z ∈ A
    · exact ⟨_,m,z,mem_compl.mpr za,.inl (F.invol _ _)⟩
    obtain ⟨x,hx,y,hy,e⟩ := win c A za pos
      ⟨F.mate c z,mem_sdiff.mpr ⟨mem_erase.mpr ⟨F.ne _ _,mem_univ _⟩,m⟩⟩
    exact ⟨x,hx,y,mem_compl.mpr (mem_sdiff.mp hy).2,e⟩
  intro A left right
  by_cases za : z ∈ A
  · obtain ⟨x,hx,y,hy,e⟩ := away Aᶜ (fun h => mem_compl.mp h za) right
    rw [compl_compl] at hy
    refine ⟨y,hy,x,hx,?_⟩
    rcases e with rfl | e
    · exact .inl (F.invol _ _)
    exact .inr (by rwa [pair_comm])
  exact away A za left

end WildFour.Factorization
