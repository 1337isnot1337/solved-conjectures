module

public import Conjectures.MajorityRegular.ProfileDraws

/-!
# Survival probabilities have nonnegative mixed differences
-/

@[expose] public section

/-! Symmetrize the three sets of occupied positions. The hypotheses
allow an arbitrary decreasing test per label for each exterior draw. -/
namespace RegularMajority.Paired.Counts
open Finset Equiv
open scoped Classical
noncomputable section

variable {X Ω : Type*} [Fintype X] [Fintype Ω]
variable {A B C D E F : Finset X}
def Apart (A B C : Finset X) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C

omit [Fintype X] in
lemma Apart.sub (h : Apart A B C) (a : D ⊆ A) (b : E ⊆ B) (c : F ⊆ C) : Apart D E F :=
  ⟨h.1.mono a b,h.2.1.mono a c,h.2.2.mono b c⟩

def code (A B C : Finset X) (x : X) : Option Label :=
  if x ∈ A then some 0 else if x ∈ B then some 1 else if x ∈ C then some 2 else none

omit [Fintype X] in
lemma Apart.codes (h : Apart A B C) (x : X) :
    (code A B C x = some 0 ↔ x ∈ A) ∧ (code A B C x = some 1 ↔ x ∈ B) ∧
    (code A B C x = some 2 ↔ x ∈ C) ∧ (code A B C x = none ↔ x ∉ A ∪ B ∪ C) := by
  by_cases a : x ∈ A
  · simp [code,a,disjoint_left.mp h.1 a,disjoint_left.mp h.2.1 a,show (0:Label) ≠ 1 by decide,
      show (0:Label) ≠ 2 by decide]
  by_cases b : x ∈ B
  · simp [code,a,b,disjoint_left.mp h.2.2 b,show (1:Label) ≠ 2 by decide]
  by_cases c : x ∈ C <;> simp [code,a,b,c,show (2:Label) ≠ 1 by decide]

lemma options (q : Label) : q = 0 ∨ q = 1 ∨ q = 2 := by unfold Label at *; omega

lemma fibers (h : Apart A B C) (q : Option Label) :
    Fintype.card {x // code A B C x = q} =
      if q = some 0 then A.card else if q = some 1 then B.card else if q = some 2 then C.card
      else Fintype.card X - (A.card + B.card + C.card) := by
  rw [Fintype.card_subtype]
  cases q with
  | none =>
    have e : univ.filter (fun x => code A B C x = none) = univ \ (A ∪ B ∪ C) := by
      ext x; simp [(h.codes x).2.2.2]
    rw [e,card_sdiff_of_subset (subset_univ _),card_union_of_disjoint
      (disjoint_union_left.mpr h.2),card_union_of_disjoint h.1]
    simp
  | some a =>
    rcases options a with rfl|rfl|rfl
    · have e : univ.filter (fun x => code A B C x = some 0) = A := by
        ext x; simp [(h.codes x).1]
      rw [e,ite_eq_left rfl]
    · have e : univ.filter (fun x => code A B C x = some 1) = B := by
        ext x; simp [(h.codes x).2.1]
      rw [e,ite_eq_right (by decide),ite_eq_left rfl]
    · have e : univ.filter (fun x => code A B C x = some 2) = C := by
        ext x; simp [(h.codes x).2.2.1]
      rw [e,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl]

lemma reshape (h : Apart A B C) (g : Apart D E F) (a : A.card = D.card)
    (b : B.card = E.card) (c : C.card = F.card) :
    ∃ σ : Perm X, A.map σ.toEmbedding = D ∧ B.map σ.toEmbedding = E ∧ C.map σ.toEmbedding = F := by
  let p : ∀ q, {x // code A B C x = q} ≃ {x // code D E F x = q} :=
    fun q => Fintype.equivOfCardEq (by rw [fibers h,fibers g,a,b,c])
  let σ : Perm X := ofFiberEquiv p
  have r (x : X) : code D E F (σ x) = code A B C x := ofFiberEquiv_map p x
  have t (M N : Finset X) (q : Option Label) (u : ∀ x, code A B C x = q ↔ x ∈ M)
      (v : ∀ x, code D E F x = q ↔ x ∈ N) : M.map σ.toEmbedding = N := by
    ext x
    obtain ⟨y,rfl⟩ := σ.surjective x
    rw [← v, r, u]
    simp
  exact ⟨σ,t A D (some 0) (fun x => (h.codes x).1) (fun x => (g.codes x).1),
    t B E (some 1) (fun x => (h.codes x).2.1) (fun x => (g.codes x).2.1),
    t C F (some 2) (fun x => (h.codes x).2.2.1) (fun x => (g.codes x).2.2.1)⟩

lemma boxes {i j k : ℕ} (h : i+j+k ≤ Fintype.card X) :
    ∃ A B C : Finset X, Apart A B C ∧ A.card = i ∧ B.card = j ∧ C.card = k := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := i)
    (by rw [card_univ]; omega)
  obtain ⟨B,hb',hb⟩ := exists_subset_card_eq (s := univ \ A) (n := j)
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ,ha]; omega)
  obtain ⟨C,hc',hc⟩ := exists_subset_card_eq (s := univ \ (A ∪ B)) (n := k) (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := card_union_le A B
    omega)
  refine ⟨A,B,C,⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩,ha,hb,hc⟩
  · exact fun _ x y => (mem_sdiff.mp (hb' y)).2 x
  · exact fun _ x y => (mem_sdiff.mp (hc' y)).2 (mem_union_left _ x)
  · exact fun _ x y => (mem_sdiff.mp (hc' y)).2 (mem_union_right _ x)

abbrev Model (X Ω : Type*) := Ω → Label → Finset X → Prop

def closed (H : Model X Ω) : Prop := ∀ u a ⦃A B⦄, A ⊆ B → H u a B → H u a A

def triple (H : Model X Ω) (A B C : Finset X) : ℝ :=
  ∑ σ : Perm X, ∑ u : Ω, mark (H u 0 (A.map σ.toEmbedding)) *
    mark (H u 1 (B.map σ.toEmbedding)) * mark (H u 2 (C.map σ.toEmbedding))

lemma constant (H : Model X Ω) (h : Apart A B C) (g : Apart D E F) (a : A.card = D.card)
    (b : B.card = E.card) (c : C.card = F.card) : triple H A B C = triple H D E F := by
  obtain ⟨τ,rfl,rfl,rfl⟩ := reshape h g a b c
  symm
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  simp only [map_map,show τ.toEmbedding.trans σ.toEmbedding =
    ((Equiv.mulRight τ) σ).toEmbedding from rfl]

lemma model_exists (H : Model X Ω) (size : Fintype.card X = 76) :
    ∃ f : Profile, (∀ i j k, 76 < i+j+k → f i j k = 0) ∧
      ∀ A B C, Apart A B C → f A.card B.card C.card = triple H A B C := by
  have each (i j k : ℕ) : ∃ z : ℝ, (76 < i+j+k → z = 0) ∧
      ∀ A B C, Apart A B C → A.card = i → B.card = j → C.card = k → z = triple H A B C := by
    by_cases h : i+j+k ≤ Fintype.card X
    · obtain ⟨A,B,C,hg,ha,hb,hc⟩ := boxes h
      exact ⟨triple H A B C,by omega,fun _ _ _ hh e f g => constant H hg hh (ha.trans e.symm)
        (hb.trans f.symm) (hc.trans g.symm)⟩
    refine ⟨0,fun _ => rfl,fun A B C e a b c => ?_⟩
    have t := card_le_univ (A ∪ B ∪ C)
    rw [card_union_of_disjoint (disjoint_union_left.mpr e.2),card_union_of_disjoint e.1] at t
    omega
  choose f h g using each
  exact ⟨f,h,fun A B C e => g _ _ _ A B C e rfl rfl rfl⟩

end
end RegularMajority.Paired.Counts

namespace RegularMajority.Paired.Counts
open Finset Equiv
open scoped Classical
noncomputable section
variable {X Ω : Type*} [Fintype X] [Fintype Ω] {H : Model X Ω}
  {A B C D E F : Finset X} {f : Profile}

omit [Fintype X] [Fintype Ω] in
lemma change_mark (h : closed H) (σ : Perm X) (u : Ω) (a : Label) (e : A ⊆ D) :
    0 ≤ mark (H u a (A.map σ.toEmbedding)) - mark (H u a (D.map σ.toEmbedding)) := by
  by_cases hd : H u a (D.map σ.toEmbedding)
  · simp [mark,hd,h u a (map_subset_map.mpr e) hd]
  simpa [mark,hd] using mark_nn (H u a (A.map σ.toEmbedding))

def FitsProfile (H : Model X Ω) (f : Profile) := ∀ A B C,
  Apart A B C → f A.card B.card C.card = triple H A B C

lemma triple_nn (H : Model X Ω) (A B C : Finset X) : 0 ≤ triple H A B C :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mark_nn _) (mark_nn _)) (mark_nn _)

lemma diff_x (h : closed H) (h0 : A ⊆ D) :
    triple H D B C ≤
    triple H A B C := by
  apply sub_nonneg.mp
  unfold triple
  simp only [← sum_sub_distrib]
  apply sum_nonneg
  intro σ _
  apply sum_nonneg
  intro u _
  have ht := mul_nonneg (mul_nonneg (change_mark h σ u 0 h0) (mark_nn (H u 1 (B.map σ.toEmbedding)))) (mark_nn (H u 2 (C.map σ.toEmbedding)))
  linarith only [ht]

lemma diff_y (h : closed H) (h1 : B ⊆ E) :
    triple H A E C ≤
    triple H A B C := by
  apply sub_nonneg.mp
  unfold triple
  simp only [← sum_sub_distrib]
  apply sum_nonneg
  intro σ _
  apply sum_nonneg
  intro u _
  have ht := mul_nonneg (mul_nonneg (mark_nn (H u 0 (A.map σ.toEmbedding))) (change_mark h σ u 1 h1)) (mark_nn (H u 2 (C.map σ.toEmbedding)))
  linarith only [ht]

lemma diff_z (h : closed H) (h2 : C ⊆ F) :
    triple H A B F ≤
    triple H A B C := by
  apply sub_nonneg.mp
  unfold triple
  simp only [← sum_sub_distrib]
  apply sum_nonneg
  intro σ _
  apply sum_nonneg
  intro u _
  have ht := mul_nonneg (mul_nonneg (mark_nn (H u 0 (A.map σ.toEmbedding))) (mark_nn (H u 1 (B.map σ.toEmbedding)))) (change_mark h σ u 2 h2)
  linarith only [ht]

lemma diff_xy (h : closed H) (h0 : A ⊆ D) (h1 : B ⊆ E) :
    triple H D B C + triple H A E C ≤
    triple H A B C + triple H D E C := by
  apply sub_nonneg.mp
  unfold triple
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_nonneg
  intro σ _
  apply sum_nonneg
  intro u _
  have ht := mul_nonneg (mul_nonneg (change_mark h σ u 0 h0) (change_mark h σ u 1 h1)) (mark_nn (H u 2 (C.map σ.toEmbedding)))
  linarith only [ht]

lemma diff_xz (h : closed H) (h0 : A ⊆ D) (h2 : C ⊆ F) :
    triple H D B C + triple H A B F ≤
    triple H A B C + triple H D B F := by
  apply sub_nonneg.mp
  unfold triple
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_nonneg
  intro σ _
  apply sum_nonneg
  intro u _
  have ht := mul_nonneg (mul_nonneg (change_mark h σ u 0 h0) (mark_nn (H u 1 (B.map σ.toEmbedding)))) (change_mark h σ u 2 h2)
  linarith only [ht]

lemma diff_yz (h : closed H) (h1 : B ⊆ E) (h2 : C ⊆ F) :
    triple H A E C + triple H A B F ≤
    triple H A B C + triple H A E F := by
  apply sub_nonneg.mp
  unfold triple
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_nonneg
  intro σ _
  apply sum_nonneg
  intro u _
  have ht := mul_nonneg (mul_nonneg (mark_nn (H u 0 (A.map σ.toEmbedding))) (change_mark h σ u 1 h1)) (change_mark h σ u 2 h2)
  linarith only [ht]

lemma diff_xyz (h : closed H) (h0 : A ⊆ D) (h1 : B ⊆ E) (h2 : C ⊆ F) :
    triple H D B C + triple H A E C + triple H A B F + triple H D E F ≤
    triple H D E C + triple H D B F + triple H A E F + triple H A B C := by
  apply sub_nonneg.mp
  unfold triple
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_nonneg
  intro σ _
  apply sum_nonneg
  intro u _
  have ht := mul_nonneg (mul_nonneg (change_mark h σ u 0 h0) (change_mark h σ u 1 h1)) (change_mark h σ u 2 h2)
  linarith only [ht]

set_option maxHeartbeats 1000000 in
lemma positive (h : closed H) (size : Fintype.card X = 76) (fit : FitsProfile H f) : Positive f := by
  constructor
  · intro i j k he
    obtain ⟨D,B,C,hg,e0,e1,e2⟩ :=
      boxes (X := X) (i := i+1) (j := j) (k := k) (by omega)
    obtain ⟨A,h0,c0⟩ := exists_subset_card_eq (s := D) (n := i) (by omega)
    have eq := diff_x h h0 (B := B) (C := C)
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub h0 Subset.rfl Subset.rfl)] at eq
    rwa [e0,e1,e2,c0] at eq
  · intro i j k he
    obtain ⟨A,E,C,hg,e0,e1,e2⟩ :=
      boxes (X := X) (i := i) (j := j+1) (k := k) (by omega)
    obtain ⟨B,h1,c1⟩ := exists_subset_card_eq (s := E) (n := j) (by omega)
    have eq := diff_y h h1 (A := A) (C := C)
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl h1 Subset.rfl)] at eq
    rwa [e0,e1,e2,c1] at eq
  · intro i j k he
    obtain ⟨A,B,F,hg,e0,e1,e2⟩ :=
      boxes (X := X) (i := i) (j := j) (k := k+1) (by omega)
    obtain ⟨C,h2,c2⟩ := exists_subset_card_eq (s := F) (n := k) (by omega)
    have eq := diff_z h h2 (A := A) (B := B)
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl h2)] at eq
    rwa [e0,e1,e2,c2] at eq
  · intro i j k he
    obtain ⟨D,E,C,hg,e0,e1,e2⟩ :=
      boxes (X := X) (i := i+1) (j := j+1) (k := k) (by omega)
    obtain ⟨A,h0,c0⟩ := exists_subset_card_eq (s := D) (n := i) (by omega)
    obtain ⟨B,h1,c1⟩ := exists_subset_card_eq (s := E) (n := j) (by omega)
    have eq := diff_xy h h0 h1 (C := C)
    rw [← fit _ _ _ (hg.sub Subset.rfl h1 Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub h0 Subset.rfl Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub h0 h1 Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl Subset.rfl)] at eq
    rwa [e0,e1,e2,c0,c1] at eq
  · intro i j k he
    obtain ⟨D,B,F,hg,e0,e1,e2⟩ :=
      boxes (X := X) (i := i+1) (j := j) (k := k+1) (by omega)
    obtain ⟨A,h0,c0⟩ := exists_subset_card_eq (s := D) (n := i) (by omega)
    obtain ⟨C,h2,c2⟩ := exists_subset_card_eq (s := F) (n := k) (by omega)
    have eq := diff_xz h h0 h2 (B := B)
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl h2)] at eq
    rw [← fit _ _ _ (hg.sub h0 Subset.rfl Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub h0 Subset.rfl h2)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl Subset.rfl)] at eq
    rwa [e0,e1,e2,c0,c2] at eq
  · intro i j k he
    obtain ⟨A,E,F,hg,e0,e1,e2⟩ :=
      boxes (X := X) (i := i) (j := j+1) (k := k+1) (by omega)
    obtain ⟨B,h1,c1⟩ := exists_subset_card_eq (s := E) (n := j) (by omega)
    obtain ⟨C,h2,c2⟩ := exists_subset_card_eq (s := F) (n := k) (by omega)
    have eq := diff_yz h h1 h2 (A := A)
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl h2)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl h1 Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl h1 h2)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl Subset.rfl)] at eq
    rwa [e0,e1,e2,c1,c2] at eq
  · intro i j k he
    obtain ⟨D,E,F,hg,e0,e1,e2⟩ :=
      boxes (X := X) (i := i+1) (j := j+1) (k := k+1) (by omega)
    obtain ⟨A,h0,c0⟩ := exists_subset_card_eq (s := D) (n := i) (by omega)
    obtain ⟨B,h1,c1⟩ := exists_subset_card_eq (s := E) (n := j) (by omega)
    obtain ⟨C,h2,c2⟩ := exists_subset_card_eq (s := F) (n := k) (by omega)
    have eq := diff_xyz h h0 h1 h2
    rw [← fit _ _ _ (hg.sub Subset.rfl h1 h2)] at eq
    rw [← fit _ _ _ (hg.sub h0 Subset.rfl h2)] at eq
    rw [← fit _ _ _ (hg.sub h0 h1 Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl Subset.rfl h2)] at eq
    rw [← fit _ _ _ (hg.sub Subset.rfl h1 Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub h0 Subset.rfl Subset.rfl)] at eq
    rw [← fit _ _ _ (hg.sub h0 h1 h2)] at eq
    rwa [e0,e1,e2,c0,c1,c2] at eq

def vacant (H : Model X Ω) := triple H ∅ ∅ ∅
lemma upper (h : closed H) (A B C : Finset X) :
    triple H A B C ≤ vacant H :=
  (diff_x (B := B) (C := C) h (empty_subset A)).trans
    ((diff_y (A := ∅) (C := C) h (empty_subset B)).trans
      (diff_z (A := ∅) (B := ∅) h (empty_subset C)))

lemma ready_of {z : ℝ} (h : closed H) (size : Fintype.card X = 76)
    (fit : FitsProfile H f) (hi : ∀ i j k, 76 < i+j+k → f i j k = 0)
    (hz : 0 ≤ z) (hv : vacant H ≤ 400*z) : ready f z := by
  have t (i j k : ℕ) : 0 ≤ f i j k ∧ f i j k ≤ 400*z := by
    by_cases e : i+j+k ≤ Fintype.card X
    · obtain ⟨A,B,C,d,a,b,c⟩ := boxes e
      rw [← a,← b,← c,fit A B C d]
      exact ⟨triple_nn _ _ _ _,(upper h A B C).trans hv⟩
    rw [hi _ _ _ (by omega)]
    exact ⟨le_rfl,by positivity⟩
  exact ⟨positive h size fit,fun i j k => (t i j k).1,fun i j k => (t i j k).2,hi⟩

end
end RegularMajority.Paired.Counts
