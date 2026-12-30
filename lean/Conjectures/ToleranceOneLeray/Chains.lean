import Conjectures.UnexpectedParametersAcyclic.Homology
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Relative chains of convex families

A family `A` of finite sets is convex if it contains every set between two of its members. Such a
family is the difference of two simplicial complexes, and its chain complex is the relative one.
The chains are functions on finite sets, as in `UnexpectedParametersAcyclic`. The regularity bound
`RegLE ε A m` says that the relative homology of all induced families `A[W]` vanishes at the sets
with more than `m` elements.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k]

/-- The members of the family that are subsets of `W`. -/
def res (A : Set (Finset V)) (W : Finset V) : Set (Finset V) := {F | F ∈ A ∧ F ⊆ W}

/-- Every relative cycle of `A` on the sets with `s` elements is a relative boundary. -/
def RelExact (ε : V → Finset V → k) (A : Set (Finset V)) (s : ℕ) : Prop :=
  ∀ f, IsChainOn A s f → (∀ G ∈ A, boundary ε f G = 0) →
    ∃ g, IsChainOn A (s + 1) g ∧ ∀ G ∈ A, boundary ε g G = f G

/-- The regularity of the convex family `A` is at most `m`. -/
def RegLE (ε : V → Finset V → k) (A : Set (Finset V)) (m : ℕ) : Prop :=
  ∀ W s, m < s → RelExact ε (res A W) s

/-- `Q` contains the members of `P` that are subsets of members of `Q`. -/
def DownIn (Q P : Set (Finset V)) : Prop := ∀ F ∈ Q, ∀ G ∈ P, G ⊆ F → G ∈ Q

/-- The part of a chain on a family. -/
noncomputable def restr (A : Set (Finset V)) (f : Finset V → k) (F : Finset V) : k :=
  open Classical in if F ∈ A then f F else 0

omit [Fintype V] [DecidableEq V] in
theorem restr_mem {A : Set (Finset V)} {F : Finset V} (h : F ∈ A) (f : Finset V → k) :
    restr A f F = f F := by simp [restr, h]

omit [Fintype V] [DecidableEq V] in
theorem restr_notMem {A : Set (Finset V)} {F : Finset V} (h : F ∉ A) (f : Finset V → k) :
    restr A f F = 0 := by simp [restr, h]

variable {ε : V → Finset V → k}

theorem boundary_congr {f g : Finset V → k} {G : Finset V}
    (h : ∀ u ∉ G, f (insert u G) = g (insert u G)) : boundary ε f G = boundary ε g G := by
  rw [boundary_apply, boundary_apply]
  exact sum_congr rfl fun u hu => by rw [h u (by simpa using hu)]

theorem boundary_eq_zero {f : Finset V → k} {G : Finset V}
    (h : ∀ u ∉ G, f (insert u G) = 0) : boundary ε f G = 0 := by
  rw [boundary_congr (g := 0) (by simpa using h)]; simp

theorem isChainOn_boundary {f : Finset V → k} {s : ℕ} (A B : Set (Finset V))
    (hf : IsChainOn A (s + 1) f) (hB : ∀ G, boundary ε f G ≠ 0 → G ∈ B) :
    IsChainOn B s (boundary ε f) := by
  refine fun G hG => ⟨hB G hG, ?_⟩
  by_contra h
  refine hG (boundary_eq_zero fun u hu => ?_)
  by_contra h'
  have := (hf _ h').2
  rw [card_insert_of_notMem hu] at this
  omega

/-- The relative boundary does not change if it is computed in the full simplex. -/
theorem boundary_outside {P : Set (Finset V)} (hP : P.OrdConnected) {s : ℕ} {g : Finset V → k}
    (hg : IsChainOn P s g) {G H : Finset V} (hG : G ∈ P) (hGH : G ⊆ H) (hH : H ∉ P) :
    boundary ε g H = 0 :=
  boundary_eq_zero fun u _ => by
    by_contra h
    exact hH (hP.out hG (hg _ h).1 ⟨hGH, subset_insert _ _⟩)

theorem relExact_empty (s : ℕ) : RelExact ε (∅ : Set (Finset V)) s :=
  fun _ _ _ => ⟨0, fun _ h => absurd rfl h, fun _ h => h.elim⟩

theorem relExact_iff_exactAt {D : Set (Finset V)} (hD : Down D) {s : ℕ} :
    RelExact ε D s ↔ ExactAt ε D s := by
  have key : ∀ j f, IsChainOn D j f → ∀ G ∉ D, boundary ε f G = 0 := fun j f hf G hG =>
    boundary_eq_zero fun u _ => by
      by_contra h
      exact hG (hD _ (hf _ h).1 _ (subset_insert _ _))
  constructor
  · intro h f hf h0
    obtain ⟨g, hg, h1⟩ := h f hf fun G _ => by rw [h0]; rfl
    refine ⟨g, hg, funext fun G => ?_⟩
    by_cases hG : G ∈ D
    · exact h1 G hG
    · rw [key _ g hg G hG]
      by_contra h'
      exact hG (hf G (Ne.symm h')).1
  · intro h f hf h0
    obtain ⟨g, hg, h1⟩ := h f hf (funext fun G => by
      by_cases hG : G ∈ D
      · exact h0 G hG
      · exact key _ f hf G hG)
    exact ⟨g, hg, fun G _ => by rw [h1]⟩

/-! ### Short exact sequences -/

omit [Fintype V] [DecidableEq V] in
theorem isChainOn_restr {A : Set (Finset V)} {s : ℕ} {f : Finset V → k}
    (hf : ∀ F ∈ A, f F ≠ 0 → #F = s) : IsChainOn A s (restr A f) := fun F hF => by
  by_cases h : F ∈ A
  · exact ⟨h, hf F h (by rwa [restr_mem h] at hF)⟩
  · exact absurd (restr_notMem h f) hF

/-- An extension: if the homology of `Q` and of `P \ Q` vanishes, so does the one of `P`. -/
theorem RelExact.extension (hε : Inc ε) {P Q : Set (Finset V)} (hP : P.OrdConnected) (hQP : Q ⊆ P)
    (hQ : DownIn Q P) {s : ℕ} (h1 : RelExact ε Q s) (h2 : RelExact ε (P \ Q) s) :
    RelExact ε P s := by
  intro z hz h0
  have hup : ∀ G ∈ P \ Q, ∀ u, insert u G ∉ Q := fun G hG u h =>
    hG.2 (hQ _ h _ hG.1 (subset_insert _ _))
  obtain ⟨g, hg, hgz⟩ := h2 (restr (P \ Q) z) (isChainOn_restr fun F _ h => (hz F h).2) (by
    intro G hG
    rw [← h0 G hG.1]
    refine boundary_congr fun u _ => ?_
    by_cases h : insert u G ∈ P
    · exact restr_mem (A := P \ Q) ⟨h, hup G hG u⟩ z
    · rw [restr_notMem (A := P \ Q) fun h' => h h'.1]
      by_contra h'
      exact h (hz _ (Ne.symm h')).1)
  have hgP : IsChainOn P (s + 1) g := fun F hF => ⟨(hg F hF).1.1, (hg F hF).2⟩
  have hcard := isChainOn_boundary (ε := ε) P Set.univ hgP fun _ _ => trivial
  obtain ⟨g', hg', hgz'⟩ := h1 (restr Q (z - boundary ε g)) (isChainOn_restr fun F _ h => by
      by_cases h' : z F = 0
      · exact (hcard F fun h'' => h (by simp [h', h''])).2
      · exact (hz F h').2) (by
    intro G hG
    have hb : boundary ε (z - boundary ε g) G = 0 := by
      rw [map_sub, boundary_boundary hε, sub_zero, h0 G (hQP hG)]
    rw [← hb]
    refine boundary_congr fun u _ => ?_
    by_cases h : insert u G ∈ Q
    · exact restr_mem h _
    · rw [restr_notMem h, Pi.sub_apply]
      by_cases h' : insert u G ∈ P
      · rw [hgz _ ⟨h', h⟩, restr_mem (A := P \ Q) ⟨h', h⟩, sub_self]
      · rw [boundary_outside hP hgP (hQP hG) (subset_insert _ _) h', sub_zero]
        by_contra h''
        exact h' (hz _ (Ne.symm h'')).1)
  refine ⟨g + g', hgP.add fun F hF => ⟨hQP (hg' F hF).1, (hg' F hF).2⟩, fun G hG => ?_⟩
  rw [map_add, Pi.add_apply]
  by_cases h : G ∈ Q
  · rw [hgz' G h, restr_mem h]; simp
  · rw [hgz G ⟨hG, h⟩, restr_mem (A := P \ Q) ⟨hG, h⟩, boundary_eq_zero (f := g') fun u _ => ?_, add_zero]
    by_contra h'
    exact hup G ⟨hG, h⟩ u (hg' _ h').1

/-- A quotient: the homology of `P \ Q` vanishes if the one of `P` does and the one of `Q` does
one dimension lower. -/
theorem RelExact.quotient (hε : Inc ε) {P Q : Set (Finset V)} (hP : P.OrdConnected) (hQP : Q ⊆ P)
    (hQ : DownIn Q P) {s : ℕ} (h1 : RelExact ε P s) (h2 : ∀ t, t + 1 = s → RelExact ε Q t) :
    RelExact ε (P \ Q) s := by
  intro z hz h0
  have hup : ∀ G ∈ P \ Q, ∀ u, insert u G ∉ Q := fun G hG u h =>
    hG.2 (hQ _ h _ hG.1 (subset_insert _ _))
  have hzP : IsChainOn P s z := fun F hF => ⟨(hz F hF).1.1, (hz F hF).2⟩
  obtain ⟨e, he, hez⟩ : ∃ e, IsChainOn Q s e ∧ ∀ G ∈ Q, boundary ε e G = boundary ε z G := by
    rcases s with _ | t
    · refine ⟨0, fun s h => absurd rfl h, fun G _ => ?_⟩
      rw [boundary_eq_zero (f := z) fun u _ => ?_, map_zero, Pi.zero_apply]
      by_contra h
      exact insert_ne_empty u G (card_eq_zero.mp (hz _ h).2)
    · have hc := isChainOn_boundary (ε := ε) P Set.univ hzP fun _ _ => trivial
      obtain ⟨e, he, h3⟩ := h2 t rfl (restr Q (boundary ε z))
        (isChainOn_restr fun F _ h => (hc F h).2) (by
          intro G hG
          have hb : boundary ε (boundary ε z) G = 0 := by rw [boundary_boundary hε]; rfl
          rw [← hb]
          refine boundary_congr fun u _ => ?_
          by_cases h : insert u G ∈ Q
          · exact restr_mem h _
          · rw [restr_notMem h]
            by_cases h' : insert u G ∈ P
            · rw [h0 _ ⟨h', h⟩]
            · rw [boundary_outside hP hzP (hQP hG) (subset_insert _ _) h'])
      exact ⟨e, he, fun G hG => by rw [h3 G hG, restr_mem hG]⟩
  have hez' : ∀ G ∈ P \ Q, boundary ε e G = 0 := fun G hG => boundary_eq_zero fun u _ => by
    by_contra h'
    exact hup G hG u (he _ h').1
  obtain ⟨g, hg, hgz⟩ := h1 (z + -e)
    (hzP.add (IsChainOn.neg fun F hF => ⟨hQP (he F hF).1, (he F hF).2⟩)) (by
      intro G hG
      rw [map_add, map_neg, Pi.add_apply, Pi.neg_apply]
      by_cases h : G ∈ Q
      · rw [hez G h, add_neg_cancel]
      · rw [h0 G ⟨hG, h⟩, hez' G ⟨hG, h⟩, neg_zero, add_zero])
  refine ⟨restr (P \ Q) g, isChainOn_restr fun F _ h => (hg F h).2, fun G hG => ?_⟩
  have h3 : boundary ε (restr (P \ Q) g) G = boundary ε g G := boundary_congr fun u _ => by
    by_cases h : insert u G ∈ P
    · exact restr_mem (A := P \ Q) ⟨h, hup G hG u⟩ g
    · rw [restr_notMem (A := P \ Q) fun h' => h h'.1]
      by_contra h'
      exact h (hg _ (Ne.symm h')).1
  have h4 : e G = 0 := by
    by_contra h
    exact hG.2 (he G h).1
  rw [h3, hgz G hG.1, Pi.add_apply, Pi.neg_apply, h4, neg_zero, add_zero]

/-- The Mayer–Vietoris argument for two families. -/
theorem RelExact.union (hε : Inc ε) {A B : Set (Finset V)} (hAB : (A ∪ B).OrdConnected)
    (hA : DownIn A (A ∪ B)) (hB : DownIn B (A ∪ B)) {s : ℕ} (h1 : RelExact ε A s)
    (h2 : RelExact ε B s) (h3 : ∀ t, t + 1 = s → RelExact ε (A ∩ B) t) :
    RelExact ε (A ∪ B) s := by
  refine h1.extension hε hAB Set.subset_union_left hA ?_
  have e : (A ∪ B) \ A = B \ (A ∩ B) := by ext x; simp
  rw [e]
  have hBc : B.OrdConnected := ⟨fun F hF H hH G hG =>
    hB H hH G (hAB.out (Or.inr hF) (Or.inr hH) hG) hG.2⟩
  exact h2.quotient hε hBc Set.inter_subset_right
    (fun F hF G hG h => ⟨hA F hF.1 G (Or.inr hG) h, hG⟩) h3

/-! ### Regularity -/

omit [Fintype V] [DecidableEq V] in
theorem res_ordConnected {A : Set (Finset V)} (hA : A.OrdConnected) (W : Finset V) :
    (res A W).OrdConnected :=
  ⟨fun _ hF _ hH _ hG => ⟨hA.out hF.1 hH.1 hG, hG.2.trans hH.2⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem DownIn.res {Q P : Set (Finset V)} (h : DownIn Q P) (W : Finset V) :
    DownIn (res Q W) (res P W) := fun F hF G hG hGF => ⟨h F hF.1 G hG.1 hGF, hG.2⟩

omit [Fintype V] [DecidableEq V] in
theorem res_diff (P Q : Set (Finset V)) (W : Finset V) : res (P \ Q) W = res P W \ res Q W := by
  ext F; simp only [res, Set.mem_ofPred_eq, Set.mem_sdiff]; tauto

omit [Fintype V] [DecidableEq V] in
theorem res_inter (P Q : Set (Finset V)) (W : Finset V) : res (P ∩ Q) W = res P W ∩ res Q W := by
  ext F; simp only [res, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto

omit [Fintype V] [DecidableEq V] in
theorem res_union (P Q : Set (Finset V)) (W : Finset V) : res (P ∪ Q) W = res P W ∪ res Q W := by
  ext F; simp only [res, Set.mem_ofPred_eq, Set.mem_union]; tauto

omit [Fintype V] [DecidableEq V] in
theorem res_mono {P Q : Set (Finset V)} (h : P ⊆ Q) (W : Finset V) : res P W ⊆ res Q W :=
  fun _ hF => ⟨h hF.1, hF.2⟩

theorem RegLE.mono {A : Set (Finset V)} {m n : ℕ} (h : RegLE ε A m) (hmn : m ≤ n) :
    RegLE ε A n := fun W s hs => h W s (hmn.trans_lt hs)

theorem RegLE.extension (hε : Inc ε) {P Q : Set (Finset V)} (hP : P.OrdConnected) (hQP : Q ⊆ P)
    (hQ : DownIn Q P) {m : ℕ} (h1 : RegLE ε Q m) (h2 : RegLE ε (P \ Q) m) : RegLE ε P m :=
  fun W s hs => (h1 W s hs).extension hε (res_ordConnected hP W) (res_mono hQP W) (hQ.res W)
    (res_diff P Q W ▸ h2 W s hs)

theorem RegLE.quotient (hε : Inc ε) {P Q : Set (Finset V)} (hP : P.OrdConnected) (hQP : Q ⊆ P)
    (hQ : DownIn Q P) {m : ℕ} (h1 : RegLE ε P (m + 1)) (h2 : RegLE ε Q m) :
    RegLE ε (P \ Q) (m + 1) := fun W s hs => by
  rw [res_diff]
  exact (h1 W s hs).quotient hε (res_ordConnected hP W) (res_mono hQP W) (hQ.res W)
    fun t ht => h2 W t (by omega)

/-- A union of families that are closed under subsets in a convex family `C`. If the intersections
of `j` of them have regularity at most `c - j`, the union has regularity at most `c - 1`. -/
theorem relExact_biUnion (hε : Inc ε) {ι : Type*} [DecidableEq ι] {C : Set (Finset V)}
    (hC : C.OrdConnected) (W : Finset V) (T : Finset ι) :
    ∀ (B : ι → Set (Finset V)) (c : ℕ), (∀ i, B i ⊆ C) → (∀ i, DownIn (B i) C) →
      (∀ Y ⊆ T, Y.Nonempty → ∀ s, c < s + #Y → RelExact ε (res {F | ∀ i ∈ Y, F ∈ B i} W) s) →
      ∀ s, c < s + 1 → RelExact ε (res {F | ∃ i ∈ T, F ∈ B i} W) s := by
  induction T using Finset.induction_on with
  | empty =>
    intro B c _ _ _ s _
    have : res {F | ∃ i ∈ (∅ : Finset ι), F ∈ B i} W = ∅ := by ext; simp [res]
    rw [this]; exact relExact_empty s
  | insert a T ha ih =>
    intro B c hB hBd h s hs
    have e1 : {F | ∃ i ∈ insert a T, F ∈ B i} = B a ∪ {F | ∃ i ∈ T, F ∈ B i} := by ext; simp
    have hsub : B a ∪ {F | ∃ i ∈ T, F ∈ B i} ⊆ C := by
      rintro F (hF | ⟨i, _, hF⟩)
      exacts [hB _ hF, hB _ hF]
    have hd : DownIn (B a ∪ {F | ∃ i ∈ T, F ∈ B i}) C := by
      rintro F (hF | ⟨i, hi, hF⟩) G hG hGF
      exacts [Or.inl (hBd _ F hF G hG hGF), Or.inr ⟨i, hi, hBd _ F hF G hG hGF⟩]
    have hoc : (B a ∪ {F | ∃ i ∈ T, F ∈ B i}).OrdConnected :=
      ⟨fun F hF H hH G hG => hd H hH G (hC.out (hsub hF) (hsub hH) hG) hG.2⟩
    rw [e1, res_union]
    refine RelExact.union hε (by rw [← res_union]; exact res_ordConnected hoc W) ?_ ?_ ?_ ?_ ?_
    · rw [← res_union]
      exact DownIn.res (fun F hF G hG hGF => hBd a F hF G (hsub hG) hGF) W
    · rw [← res_union]
      refine DownIn.res (fun F hF G hG hGF => ?_) W
      obtain ⟨i, hi, hF⟩ := hF
      exact ⟨i, hi, hBd i F hF G (hsub hG) hGF⟩
    · have := h {a} (by simp) (by simp) s (by simpa using hs)
      simpa using this
    · exact ih B c hB hBd (fun Y hY => h Y (hY.trans (subset_insert _ _))) s hs
    · intro t ht
      have e2 : B a ∩ {F | ∃ i ∈ T, F ∈ B i} = {F | ∃ i ∈ T, F ∈ B a ∩ B i} := by
        ext F; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h, i, hi, h'⟩ => ⟨i, hi, h, h'⟩, fun ⟨i, hi, h, h'⟩ => ⟨h, i, hi, h'⟩⟩
      rw [← res_inter, e2]
      refine ih (fun i => B a ∩ B i) (c - 1) (fun i => Set.inter_subset_left.trans (hB a))
        (fun i F hF G hG hGF => ⟨hBd a F hF.1 G hG hGF, hBd i F hF.2 G hG hGF⟩) ?_ t (by omega)
      intro Y hY hY0 u hu
      have := h (insert a Y) (insert_subset_insert _ hY) (insert_nonempty _ _) u
        (by rw [card_insert_of_notMem fun h => ha (hY h)]; omega)
      convert this using 2
      ext F
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_insert, forall_eq_or_imp]
      obtain ⟨i, hi⟩ := hY0
      exact ⟨fun h => ⟨(h i hi).1, fun j hj => (h j hj).2⟩, fun h j hj => ⟨h.1, h.2 j hj⟩⟩

/-! ### Adding points to all members of a family -/

theorem RelExact.insert_point (hε : Inc ε) {A : Set (Finset V)} {v : V} (hA : ∀ F ∈ A, v ∉ F)
    {s : ℕ} (h : RelExact ε A s) : RelExact ε {F | v ∈ F ∧ F.erase v ∈ A} (s + 1) := by
  have hins : ∀ G ∈ A, insert v G ∈ {F | v ∈ F ∧ F.erase v ∈ A} := fun G hG =>
    ⟨mem_insert_self _ _, by rwa [erase_insert (hA G hG)]⟩
  have hbd : ∀ j (g : Finset V → k), IsChainOn A j g → ∀ G ∈ A,
      boundary ε (conePart ε v g) (insert v G) = - ((ε v G)⁻¹ * boundary ε g G) := by
    intro j g hg G hG
    have hg0 : ∀ s, v ∈ s → g s = 0 := fun s hs => by
      by_contra h'
      exact hA s (hg s h').1 hs
    rw [boundary_conePart hε hg0, Pi.sub_apply, hg0 _ (mem_insert_self _ _), conePart,
      ite_eq_left (mem_insert_self _ _), erase_insert (hA G hG), zero_sub]
  have hcone : ∀ j (g : Finset V → k), IsChainOn A j g →
      IsChainOn {F | v ∈ F ∧ F.erase v ∈ A} (j + 1) (conePart ε v g) := by
    intro j g hg F hF
    by_cases hv : v ∈ F
    · rw [conePart, ite_eq_left hv] at hF
      obtain ⟨h1, h2⟩ := hg _ (right_ne_zero_of_mul hF)
      exact ⟨⟨hv, h1⟩, by rw [← h2, card_erase_add_one hv]⟩
    · simp [conePart, hv] at hF
  intro z hz h0
  have hz1 : IsChainOn A s (lkPart ε v z) := fun F hF => by
    by_cases hv : v ∈ F
    · simp [lkPart, hv] at hF
    · rw [lkPart, ite_eq_right hv] at hF
      obtain ⟨h1, h2⟩ := hz _ (right_ne_zero_of_mul hF)
      rw [card_insert_of_notMem hv] at h2
      exact ⟨by simpa [erase_insert hv] using h1.2, by omega⟩
  have hzc : conePart ε v (lkPart ε v z) = z := by
    conv_rhs => rw [← freePart_add hε v z]
    have : freePart v z = 0 := funext fun F => by
      by_cases hv : v ∈ F
      · simp [freePart, hv]
      · simp only [freePart, hv, ite_false, Pi.zero_apply]
        by_contra h'
        exact hv (hz F h').1.1
    rw [this, zero_add]
  obtain ⟨g, hg, hgz⟩ := h (lkPart ε v z) hz1 (fun G hG => by
    have h1 := hbd s _ hz1 G hG
    rw [hzc, h0 _ (hins G hG)] at h1
    simpa [hε.ne v G (hA G hG)] using h1.symm)
  refine ⟨-conePart ε v g, (hcone _ g hg).neg, fun G hG => ?_⟩
  have hG' : insert v (G.erase v) = G := insert_erase hG.1
  rw [map_neg, Pi.neg_apply, ← hG', hbd _ g hg _ hG.2, neg_neg, hgz _ hG.2]
  conv_rhs => rw [← hzc, conePart, ite_eq_left (mem_insert_self _ _), erase_insert (notMem_erase _ _)]

/-- The sets `G ∪ F` with `F` in the family `A`, for sets `F` that do not meet `G`. -/
def shift (G : Finset V) (A : Set (Finset V)) : Set (Finset V) := {F | G ⊆ F ∧ F \ G ∈ A}

/-- Fact (e): adding the points of `G` to all members raises the regularity by at most `|G|`. -/
theorem RegLE.shift_points (hε : Inc ε) {A : Set (Finset V)} {m : ℕ} (h : RegLE ε A m) (G : Finset V)
    (hA : ∀ F ∈ A, Disjoint G F) : RegLE ε (shift G A) (m + #G) := by
  induction G using Finset.induction_on with
  | empty => simpa [shift] using h
  | insert v G hv ih =>
    have ih := ih fun F hF => (hA F hF).mono_left (subset_insert _ _)
    have hv' : ∀ F ∈ shift G A, v ∉ F := fun F hF h' =>
      (disjoint_left.mp (hA _ hF.2) (mem_insert_self v G)) (mem_sdiff.mpr ⟨h', hv⟩)
    have e : shift (insert v G) A =
        {F | v ∈ F ∧ F.erase v ∈ shift G A} := by
      ext F
      simp only [shift, Set.mem_ofPred_eq, insert_subset_iff, subset_erase]
      have : F \ insert v G = F.erase v \ G := by ext x; simp; tauto
      rw [this]; tauto
    intro W s hs
    rw [card_insert_of_notMem hv] at hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [e]
    by_cases hW : v ∈ W
    · have := (ih W t (by omega)).insert_point hε (v := v) fun F hF => hv' F hF.1
      convert this using 1
      ext F
      simp only [res, Set.mem_ofPred_eq, and_assoc]
      refine and_congr_right fun hF => and_congr_right fun _ =>
        ⟨fun h => (erase_subset _ _).trans h, fun h => ?_⟩
      rw [← insert_erase hF]; exact insert_subset hW h
    · convert relExact_empty (ε := ε) (t + 1)
      ext F
      simp only [res, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hW (h.2 h.1.1)

end ToleranceOneLeray
