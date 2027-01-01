import Conjectures.CellularCoarseStructures.Tree
import Mathlib.Order.Zorn

/-!
# The recursion

Section 5.3 of the written proof.
-/

namespace CellularCoarseStructures

open Set Cardinal

variable {O : HIdx → Set (Set ℕ)} {α : HIdx}

/-! ### Choosing distinct representatives -/

/-- If there are at most `𝔠` sets, each of size at least `𝔠`, then distinct representatives
can be chosen. -/
theorem exists_injective_choice {J β : Type} (S : J → Set β) (hJ : #J ≤ 𝔠)
    (hS : ∀ j, 𝔠 ≤ #(S j)) : ∃ f : J → β, Function.Injective f ∧ ∀ j, f j ∈ S j := by
  classical
  rcases isEmpty_or_nonempty J with hJe | ⟨⟨j₀⟩⟩
  · exact ⟨fun j => (IsEmpty.false j).elim, fun a => (IsEmpty.false a).elim,
      fun j => (IsEmpty.false j).elim⟩
  have : Nonempty β := by
    have : (S j₀).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← mk_ne_zero_iff]
      exact (aleph0_pos.trans (aleph0_lt_continuum.trans_le (hS j₀))).ne'
    exact ⟨this.some⟩
  obtain ⟨e⟩ : Nonempty (J ↪ (𝔠 : Cardinal.{0}).ord.ToType) := by
    rw [← Cardinal.le_def]
    simpa using hJ
  let r : J → J → Prop := InvImage (· < ·) e
  have hr : WellFounded r := InvImage.wf e wellFounded_lt
  have hsmall : ∀ j, #{i | r i j} < 𝔠 := by
    intro j
    refine lt_of_le_of_lt ?_ (show #(Iio (e j)) < 𝔠 from
      (Cardinal.mk_Iio_lt (e j) (by simp)).trans_eq (by simp))
    refine mk_le_of_injective (f := fun i : {i | r i j} => (⟨e i.1, i.2⟩ : Iio (e j))) ?_
    intro a b hab
    exact Subtype.ext (e.injective (congrArg Subtype.val hab))
  have hfree : ∀ (j : J) (prev : ∀ i, r i j → β),
      ∃ y ∈ S j, ∀ i (h : r i j), prev i h ≠ y := by
    intro j prev
    by_contra! hc
    have hsub : S j ⊆ range fun i : {i | r i j} => prev i.1 i.2 := by
      intro y hy
      obtain ⟨i, hi, h⟩ := hc y hy
      exact ⟨⟨i, hi⟩, h⟩
    exact (hsmall j).not_ge ((hS j).trans ((mk_le_mk_of_subset hsub).trans mk_range_le))
  let f : J → β := hr.fix fun j prev => Classical.epsilon fun y =>
    y ∈ S j ∧ ∀ i (h : r i j), prev i h ≠ y
  have hf : ∀ j, f j ∈ S j ∧ ∀ i, r i j → f i ≠ f j := by
    intro j
    have h1 : f j = Classical.epsilon fun y => y ∈ S j ∧ ∀ i, r i j → f i ≠ y :=
      hr.fix_eq _ j
    have h2 := Classical.epsilon_spec (p := fun y => y ∈ S j ∧ ∀ i, r i j → f i ≠ y)
      (hfree j fun i _ => f i)
    rwa [← h1] at h2
  refine ⟨f, fun a b hab => ?_, fun j => (hf j).1⟩
  rcases lt_trichotomy (e a) (e b) with h | h | h
  · exact absurd hab ((hf b).2 a h)
  · exact e.injective h
  · exact absurd hab.symm ((hf a).2 b h)

/-! ### Matchings between infinite sets -/

theorem exists_link {P Q : Set ℕ} (hP : P.Infinite) (hQ : Q.Infinite) (hd : Disjoint P Q) :
    ∃ k : Link, k.P = P ∧ k.Q = Q := by
  classical
  have := hP.to_subtype
  have := hQ.to_subtype
  obtain ⟨e⟩ : Nonempty (P ≃ Q) := nonempty_equiv_of_countable
  let f : ℕ → ℕ := fun x =>
    if h : x ∈ P then e ⟨x, h⟩ else if h' : x ∈ Q then e.symm ⟨x, h'⟩ else x
  have hPQ : ∀ x ∈ Q, x ∉ P := fun x hx hxP => Set.disjoint_left.1 hd hxP hx
  have hfP : ∀ x (h : x ∈ P), f x = e ⟨x, h⟩ := fun x h => by simp [f, h]
  have hfQ : ∀ x (h : x ∈ Q), f x = e.symm ⟨x, h⟩ := fun x h => by simp [f, h, hPQ x h]
  have hinv : Function.Involutive f := by
    intro x
    by_cases h : x ∈ P
    · rw [hfP x h, hfQ _ (e ⟨x, h⟩).2]
      simp
    by_cases h' : x ∈ Q
    · rw [hfQ x h', hfP _ (e.symm ⟨x, h'⟩).2]
      simp
    have : f x = x := by simp [f, h, h']
    rw [this, this]
  refine ⟨⟨P, Q, hinv.toPerm f, hinv, hP, hd, ?_, fun x h h' => ?_⟩, rfl, rfl⟩
  · show f '' P = Q
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfP x hx]
      exact (e _).2
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm _).2, ?_⟩
      rw [hfP _ (e.symm ⟨y, hy⟩).2]
      simp
  · show f x = x
    simp [f, h, h']

/-! ### Maximal almost disjoint subfamilies -/

theorem exists_maximal_ad (W S : Set (Set ℕ)) (hSW : S ⊆ W)
    (hS : ∀ M ∈ S, ∀ N ∈ S, (M ∩ N).Infinite → M = N) :
    ∃ T, S ⊆ T ∧ T ⊆ W ∧ (∀ M ∈ T, ∀ N ∈ T, (M ∩ N).Infinite → M = N) ∧
      ∀ X ∈ W, X.Infinite → ∃ N ∈ T, (X ∩ N).Infinite := by
  let F : Set (Set (Set ℕ)) :=
    {T | T ⊆ W ∧ ∀ M ∈ T, ∀ N ∈ T, (M ∩ N).Infinite → M = N}
  obtain ⟨T, hST, hT⟩ := zorn_subset_nonempty F (fun c hcF hc _ => by
    refine ⟨⋃₀ c, ⟨sUnion_subset fun t ht => (hcF ht).1, ?_⟩, fun t ht => subset_sUnion_of_mem ht⟩
    rintro M ⟨s, hs, hMs⟩ N ⟨t, ht, hNt⟩ h
    rcases hc.total hs ht with hst | hts
    · exact (hcF ht).2 M (hst hMs) N hNt h
    · exact (hcF hs).2 M hMs N (hts hNt) h) S ⟨hSW, hS⟩
  refine ⟨T, hST, hT.1.1, hT.1.2, fun X hXW hX => ?_⟩
  by_contra! hc
  have hXT : X ∈ T := by
    refine hT.2 (y := insert X T) ⟨insert_subset hXW hT.1.1, ?_⟩ (subset_insert _ _)
      (mem_insert _ _)
    intro M hM N hN h
    rcases mem_insert_iff.1 hM with hM | hM <;> rcases mem_insert_iff.1 hN with hN | hN
    · rw [hM, hN]
    · rw [hM] at h
      exact (h (hc N hN)).elim
    · rw [hN, inter_comm] at h
      exact (h (hc M hM)).elim
    · exact hT.1.2 M hM N hN h
  exact hX (by simpa using hc X hXT)

/-! ### Branches and components -/

variable (h : Hist α)

/-- The branches of length `α`. -/
abbrev Br := {b : Iio α → Set ℕ // IsBranch h b}

/-- Every infinite set has an infinite subset lying on a branch. -/
theorem exists_lies_subset (hg : Good O h) (X : Set ℕ)
    (hX : X.Infinite) : ∃ A ⊆ X, A.Infinite ∧ ∃ b, IsBranch h b ∧ Lies A b := by
  let D : Iio α → Set (Set ℕ) := fun β =>
    {A | A.Infinite ∧ ∃ N ∈ (h β).T, AlmostSub A N}
  have hD : ∀ β, DenseOpen (D β) := by
    intro β
    refine ⟨fun C hC => ?_, fun A hA B hB hBA => ?_⟩
    · obtain ⟨N, hN, hinf⟩ := (hg β).max C hC
      exact ⟨C ∩ N, inter_subset_left, hinf, hinf, N, hN, .of_subset inter_subset_right⟩
    · obtain ⟨N, hN, hsub⟩ := hA.2
      exact ⟨hB, N, hN, hBA.trans hsub⟩
  obtain ⟨A, hAX, hA, hmem⟩ := denseInter_of_lt_hh D hD (mk_Iio_HIdx α) X hX
  choose N hN hsub using fun β => (hmem β).2
  exact ⟨A, hAX, hA, N, ⟨hN, A, hA, hsub⟩, hA, hsub⟩

/-- Branches joined by a walk. -/
def connected (hg : Good O h) : Setoid (Br h) where
  r b b' := ∃ w, Walk h b.1 w b'.1
  iseqv := ⟨fun b => ⟨[], .nil _ b.2⟩, fun ⟨w, hw⟩ => ⟨w.reverse, hw.reverse hg⟩,
    fun ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u ++ v, hu.append hv⟩⟩

/-- A walk is determined by the levels of its links. -/
theorem walk_end_eq (hg : Good O h) {b c c' : Iio α → Set ℕ} {w w'} (hw : Walk h b w c)
    (hw' : Walk h b w' c') (hmap : w.map Prod.fst = w'.map Prod.fst) : c = c' := by
  induction hw generalizing w' c' with
  | nil =>
    cases w' with
    | nil => cases hw'; rfl
    | cons y w' => simp at hmap
  | cons hb hx _ ih =>
    cases w' with
    | nil => simp at hmap
    | cons y w' =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      cases hw' with
      | cons _ hy hw' =>
        obtain rfl := acts_unique hg hx hy hmap.1
        exact ih hw' hmap.2

/-- The size of components. -/
noncomputable def compSize (α : HIdx) : Cardinal.{0} := max #(Iio α) ℵ₀

theorem compSize_lt_hh (α : HIdx) : compSize α < hh :=
  max_lt (mk_Iio_HIdx α) aleph0_lt_hh

theorem compSize_lt_continuum (α : HIdx) : compSize α < 𝔠 :=
  (compSize_lt_hh α).trans_le hh_le_continuum

theorem mk_component_le (hg : Good O h) (r : Iio α → Set ℕ) :
    #{b : Br h | ∃ w, Walk h r w b.1} ≤ compSize α := by
  have hex : ∀ b : {b : Br h | ∃ w, Walk h r w b.1}, ∃ l : List (Iio α), ∃ w,
      Walk h r w b.1.1 ∧ w.map Prod.fst = l.map Subtype.val := by
    rintro ⟨b, w, hw⟩
    have : ∀ x ∈ w, x.1 < α := hw.level_lt
    refine ⟨w.attach.map fun x => ⟨x.1.1, this x.1 x.2⟩, w, hw, ?_⟩
    rw [List.map_map]
    exact (List.attach_map_val (l := w) (f := Prod.fst)).symm
  choose l hl using hex
  have hinj : Function.Injective l := by
    intro a b hab
    obtain ⟨w, hw, hm⟩ := hl a
    obtain ⟨w', hw', hm'⟩ := hl b
    exact Subtype.ext (Subtype.ext (walk_end_eq h hg hw hw' (by rw [hm, hm', hab])))
  refine (mk_le_of_injective hinj).trans (mk_list_le_max _ |>.trans ?_)
  rw [compSize, max_comm]

/-! ### The recursion step -/

/-- Some infinite subset of `X` lies on the branch. -/
def Meets (X : Set ℕ) (b : Br h) : Prop := ∃ A ⊆ X, Lies A b.1

/-- Section 5.3: given the levels below `α`, there is a level at `α`. -/
theorem exists_level (hO : ∀ a, DenseOpen (O a)) (hg : Good O h) : ∃ l, LevelOK O α h l := by
  classical
  let K := Quotient (connected h hg)
  let cl : Br h → K := Quotient.mk _
  have hcl : ∀ b b' : Br h, cl b = cl b' ↔ ∃ w, Walk h b.1 w b'.1 :=
    fun b b' => ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩
  -- the sets which meet `𝔠` branches, and `𝔠` components for each of them
  let Xs := {X : Set ℕ // X.Infinite ∧ 𝔠 ≤ #{b : Br h | Meets h X b}}
  have hcomp : ∀ X : Xs, 𝔠 ≤ #(cl '' {b | Meets h X.1 b}) := by
    intro X
    by_contra! hlt
    set C := cl '' {b | Meets h X.1 b} with hC
    let U : C → Set (Br h) := fun c => {b | cl b = c.1}
    have hsub : {b : Br h | Meets h X.1 b} ⊆ ⋃ c, U c :=
      fun b hb => mem_iUnion.2 ⟨⟨cl b, b, hb, rfl⟩, rfl⟩
    have hU : ∀ c, #(U c) ≤ compSize α := by
      rintro ⟨c, b, -, rfl⟩
      refine (mk_le_mk_of_subset fun b' hb' => ?_).trans (mk_component_le h hg b.1)
      exact (hcl _ _).1 hb'.symm
    have h1 : #{b : Br h | Meets h X.1 b} ≤ #C * compSize α :=
      (mk_le_mk_of_subset hsub).trans ((mk_iUnion_le U).trans
        (mul_le_mul_right (ciSup_le' hU) _))
    exact (X.2.2.trans h1).not_gt (mul_lt_of_lt aleph0_lt_continuum.le hlt
      (compSize_lt_continuum α))
  -- distinct components for all pairs
  have hXs : #Xs ≤ 𝔠 := (mk_subtype_le _).trans (by simp)
  have hJ : #(Xs × Xs × Bool) ≤ 𝔠 := by
    have h2 : #Bool ≤ 𝔠 := (lt_aleph0_of_finite Bool).le.trans aleph0_le_continuum
    simp only [mk_prod, lift_id]
    refine (mul_le_mul' hXs (mul_le_mul' hXs h2)).trans ?_
    rw [continuum_mul_self, continuum_mul_self]
  let side : Xs × Xs × Bool → Xs := fun j => if j.2.2 then j.2.1 else j.1
  obtain ⟨f, hfinj, hf⟩ := exists_injective_choice
    (fun j => cl '' {b | Meets h (side j).1 b}) hJ (fun j => hcomp (side j))
  choose br hbr hbrf using hf
  -- roots of the components
  let root : K → Br h := fun c => if hc : ∃ j, f j = c then br hc.choose else c.out
  have hroot : ∀ c, cl (root c) = c := by
    intro c
    by_cases hc : ∃ j, f j = c
    · simp only [root, dite_eq_left hc]
      rw [hbrf, hc.choose_spec]
    · simp only [root, dite_eq_right hc]
      exact c.out_eq
  have hroot_f : ∀ j, root (f j) = br j := by
    intro j
    have hc : ∃ i, f i = f j := ⟨j, rfl⟩
    simp only [root, dite_eq_left hc]
    rw [hfinj hc.choose_spec]
  -- the maps from the roots
  have hwalk : ∀ b : Br h, ∃ w, Walk h (root (cl b)).1 w b.1 :=
    fun b => (hcl _ _).1 (hroot (cl b))
  choose walkTo hwalkTo using hwalk
  let φ : Br h → Equiv.Perm ℕ := fun b => wmap (walkTo b)
  have hφ : ∀ (c : K) (b : Br h), cl b = c → ∀ w, Walk h (root c).1 w b.1 → φ b = wmap w := by
    rintro c b rfl w hw
    exact wmap_eq hg (hwalkTo b) hw
  -- the families `W_c`
  let W : K → Set (Set ℕ) := fun c =>
    {A | Lies A (root c).1 ∧ ∀ b : Br h, cl b = c → φ b '' A ∈ O α}
  have hWmono : ∀ c, ∀ A ∈ W c, ∀ B : Set ℕ, B.Infinite → AlmostSub B A → B ∈ W c := by
    rintro c A ⟨hA, hAO⟩ B hB hBA
    exact ⟨⟨hB, fun β => hBA.trans (hA.2 β)⟩, fun b hb =>
      (hO α).mono _ (hAO b hb) _ (hB.image (φ b).injective.injOn) (hBA.image _)⟩
  have hWdense : ∀ c (A : Set ℕ), Lies A (root c).1 → ∃ B ⊆ A, B ∈ W c := by
    intro c A hA
    let Kc : Set (Br h) := {b | cl b = c}
    have hKc : #Kc < hh := by
      refine lt_of_le_of_lt ?_ (compSize_lt_hh α)
      refine (mk_le_mk_of_subset fun b hb => ?_).trans (mk_component_le h hg (root c).1)
      exact (hcl _ _).1 ((hroot c).trans hb.symm)
    let D : Kc → Set (Set ℕ) := fun b => {B | B.Infinite ∧ φ b.1 '' B ∈ O α}
    have hD : ∀ b, DenseOpen (D b) := by
      intro b
      have himg : ∀ E : Set ℕ, φ b.1 '' ((φ b.1).symm '' E) = E := fun E =>
        (φ b.1).image_symm_image E
      refine ⟨fun C hC => ?_, fun B hB B' hB' hsub => ⟨hB', (hO α).mono _ hB.2 _
        (hB'.image (φ b.1).injective.injOn) (hsub.image _)⟩⟩
      obtain ⟨E, hEC, hE, hEO⟩ := (hO α).dense _ (hC.image (φ b.1).injective.injOn)
      have h1 : ((φ b.1).symm '' E).Infinite := hE.image (φ b.1).symm.injective.injOn
      refine ⟨(φ b.1).symm '' E, ?_, h1, h1, (himg E).symm ▸ hEO⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hEC hy
      rwa [Equiv.symm_apply_apply]
    obtain ⟨B, hBA, hB, hmem⟩ := denseInter_of_lt_hh D hD hKc A hA.1
    exact ⟨B, hBA, ⟨hB, fun β => (AlmostSub.of_subset hBA).trans (hA.2 β)⟩,
      fun b hb => (hmem ⟨b, hb⟩).2⟩
  -- the ends of the new links
  have hend : ∀ j, ∃ A ⊆ (side j).1, A ∈ W (f j) := by
    intro j
    obtain ⟨A, hAX, hA⟩ := hbr j
    rw [← hroot_f j] at hA
    obtain ⟨B, hBA, hB⟩ := hWdense (f j) A hA
    exact ⟨B, hBA.trans hAX, hB⟩
  choose E hEX hEW using hend
  have hEinf : ∀ j, (E j).Infinite := fun j => (hEW j).1.1
  -- make the two ends of a pair disjoint
  let P : Xs × Xs → Set ℕ := fun p => E (p.1, p.2, false) \ E (p.1, p.2, true)
  let Q : Xs × Xs → Set ℕ := fun p => E (p.1, p.2, true)
  have hfin : ∀ p : Xs × Xs, (E (p.1, p.2, false) ∩ E (p.1, p.2, true)).Finite := by
    intro p
    by_contra hinf
    have h1 := (hEW (p.1, p.2, false)).1
    have h2 := (hEW (p.1, p.2, true)).1
    have heq : (root (f (p.1, p.2, false))).1 = (root (f (p.1, p.2, true))).1 :=
      lies_unique hg (A := E (p.1, p.2, false) ∩ E (p.1, p.2, true)) (root _).2 (root _).2
        ⟨hinf, fun β => (AlmostSub.of_subset inter_subset_left).trans (h1.2 β)⟩
        ⟨hinf, fun β => (AlmostSub.of_subset inter_subset_right).trans (h2.2 β)⟩
    have := congrArg cl (Subtype.ext heq)
    rw [hroot, hroot] at this
    simpa using hfinj this
  have hPinf : ∀ p, (P p).Infinite := fun p => by
    have : P p = E (p.1, p.2, false) \ (E (p.1, p.2, false) ∩ E (p.1, p.2, true)) := by
      simp [P]
    rw [this]
    exact (hEinf _).sdiff (hfin p)
  have hPW : ∀ p : Xs × Xs, P p ∈ W (f (p.1, p.2, false)) := fun p =>
    hWmono _ _ (hEW _) _ (hPinf p) (.of_subset sdiff_subset)
  have hlink : ∀ p : Xs × Xs, ∃ k : Link, k.P = P p ∧ k.Q = Q p := fun p =>
    exists_link (hPinf p) (hEinf _) disjoint_sdiff_left
  choose lk hlkP hlkQ using hlink
  -- the chosen set of each index, and every end is one of them
  let chosen : Xs × Xs × Bool → Set ℕ := fun j => if j.2.2 then Q (j.1, j.2.1) else P (j.1, j.2.1)
  have hchosen : ∀ j, chosen j ∈ W (f j) := by
    rintro ⟨X, Y, _ | _⟩
    exacts [hPW (X, Y), hEW (X, Y, true)]
  have hisEnd : ∀ p Z, (lk p).IsEnd Z → ∃ i, Z = chosen (p.1, p.2, i) := by
    rintro p Z (rfl | rfl)
    exacts [⟨false, hlkP p⟩, ⟨true, hlkQ p⟩]
  -- maximal almost disjoint families
  have hT : ∀ c : K, ∃ T, {A | ∃ j, f j = c ∧ chosen j = A} ⊆ T ∧ T ⊆ W c ∧
      (∀ M ∈ T, ∀ N ∈ T, (M ∩ N).Infinite → M = N) ∧
      ∀ X ∈ W c, X.Infinite → ∃ N ∈ T, (X ∩ N).Infinite := by
    intro c
    refine exists_maximal_ad _ _ ?_ ?_
    · rintro _ ⟨j, rfl, rfl⟩
      exact hchosen j
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ -
      rw [hfinj (hi.trans hj.symm)]
  choose Tc hTS hTW hTad hTmax using hT
  let T : Set (Set ℕ) := {N | ∃ b : Br h, ∃ A ∈ Tc (cl b), N = φ b '' A}
  -- members of `T` lie on their branches
  have hφlies : ∀ (b : Br h) (A : Set ℕ), Lies A (root (cl b)).1 → Lies (φ b '' A) b.1 :=
    fun b A hA => (hwalkTo b).lies hg A hA
  have hTlies : ∀ (b : Br h), ∀ A ∈ Tc (cl b), Lies (φ b '' A) b.1 :=
    fun b A hA => hφlies b A (hTW _ hA).1
  have hchosenT : ∀ j, chosen j ∈ T ∧ Lies (chosen j) (br j).1 := by
    intro j
    have hc : cl (br j) = f j := hbrf j
    have hr : root (f j) = br j := hroot_f j
    have h1 : φ (br j) = Equiv.refl ℕ :=
      hφ (f j) (br j) hc [] (by rw [hr]; exact .nil _ (br j).2)
    refine ⟨⟨br j, chosen j, ?_, by simp [h1]⟩, ?_⟩
    · rw [hc]
      exact hTS _ ⟨j, rfl, rfl⟩
    · rw [← hr]
      exact (hchosen j).1
  refine ⟨⟨T, range lk⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- infinite
    rintro _ ⟨b, A, hA, rfl⟩
    exact (hTlies b A hA).1
  · -- almost disjoint
    rintro _ ⟨b, A, hA, rfl⟩ _ ⟨b', A', hA', rfl⟩ hinf
    have h1 := hTlies b A hA
    have h2 := hTlies b' A' hA'
    obtain rfl : b = b' := Subtype.ext <|
      lies_unique hg (A := φ b '' A ∩ φ b' '' A') b.2 b'.2
        ⟨hinf, fun β => (AlmostSub.of_subset inter_subset_left).trans (h1.2 β)⟩
        ⟨hinf, fun β => (AlmostSub.of_subset inter_subset_right).trans (h2.2 β)⟩
    rw [← image_inter (φ b).injective] at hinf
    rw [hTad _ A hA A' hA' fun hf => hinf (hf.image _)]
  · -- maximal
    intro X hX
    obtain ⟨A, hAX, hA, b, hb, hlies⟩ := exists_lies_subset h hg X hX
    let b₀ : Br h := ⟨b, hb⟩
    have hback : Lies ((φ b₀).symm '' A) (root (cl b₀)).1 := by
      have := ((hwalkTo b₀).reverse hg).lies hg A hlies
      rwa [wmap_reverse] at this
    obtain ⟨B, hBA, hB⟩ := hWdense _ _ hback
    obtain ⟨N, hN, hinf⟩ := hTmax _ B hB hB.1.1
    refine ⟨φ b₀ '' N, ⟨b₀, N, hN, rfl⟩, ?_⟩
    refine (hinf.image (φ b₀).injective.injOn).mono ?_
    rintro _ ⟨y, ⟨hyB, hyN⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hBA hyB
    exact ⟨by simpa using hAX hx, _, hyN, rfl⟩
  · -- dense
    rintro _ ⟨b, A, hA, rfl⟩
    exact (hTW _ hA).2 b rfl
  · -- refines the levels below
    rintro _ ⟨b, A, hA, rfl⟩ β
    exact ⟨b.1 β, b.2.1 β, (hTlies b A hA).2 β⟩
  · -- ends
    rintro _ ⟨p, rfl⟩
    exact ⟨hlkP p ▸ (hchosenT (p.1, p.2, false)).1, hlkQ p ▸ (hchosenT (p.1, p.2, true)).1⟩
  · -- different links have no common end
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ Z hZp hZq
    obtain ⟨i, hi⟩ := hisEnd p Z hZp
    obtain ⟨i', hi'⟩ := hisEnd q Z hZq
    have h1 := (hchosenT (p.1, p.2, i)).2
    have h2 := (hchosenT (q.1, q.2, i')).2
    rw [← hi] at h1
    rw [← hi'] at h2
    have hb := lies_unique hg (br _).2 (br _).2 h1 h2
    have := congrArg cl (Subtype.ext hb)
    rw [hbrf, hbrf] at this
    have := hfinj this
    simp only [Prod.mk.injEq] at this
    rw [Prod.ext this.1 this.2.1]
  · -- invariance
    rintro x b hb _ ⟨b', A, hA, rfl⟩ hlies hx
    obtain rfl : b = b'.1 := lies_unique hg hb b'.2 hlies (hTlies b' A hA)
    have h1 := act_spec hg b'.2 hx
    let b'' : Br h := ⟨act h x b'.1, h1.1⟩
    have hw : Walk h b'.1 [x] b''.1 := .cons b'.2 hx (.nil _ h1.1)
    have hc : cl b'' = cl b' := ((hcl _ _).2 ⟨_, hw⟩).symm
    refine ⟨b'', A, hc ▸ hA, ?_⟩
    have hwb : Walk h (root (cl b')).1 (walkTo b' ++ [x]) b''.1 := (hwalkTo b').append hw
    rw [hφ _ b'' hc _ hwb, wmap_append, Equiv.coe_trans, image_comp]
    rfl
  · -- ends lie in different components
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ Z Z' hZ hZ' b b' w hZb hZb' hw
    obtain ⟨i, hi⟩ := hisEnd p Z hZ
    obtain ⟨i', hi'⟩ := hisEnd q Z' hZ'
    have h1 := (hchosenT (p.1, p.2, i)).2
    have h2 := (hchosenT (q.1, q.2, i')).2
    rw [← hi] at h1
    rw [← hi'] at h2
    have hb : b = (br (p.1, p.2, i)).1 :=
      lies_unique hg hw.isBranch_left (br _).2 hZb h1
    have hb' : b' = (br (q.1, q.2, i')).1 :=
      lies_unique hg hw.isBranch_right (br _).2 hZb' h2
    rw [hb, hb'] at hw
    have := (hcl _ _).2 ⟨w, hw⟩
    rw [hbrf, hbrf] at this
    rw [hi, hi', hfinj this]
  · -- all pairs of large sets are treated
    intro X Y hX hY hXc hYc
    let X' : Xs := ⟨X, hX, hXc⟩
    let Y' : Xs := ⟨Y, hY, hYc⟩
    refine ⟨lk (X', Y'), ⟨_, rfl⟩, ?_, ?_⟩
    · rw [hlkP]
      exact sdiff_subset.trans (hEX (X', Y', false))
    · rw [hlkQ]
      exact hEX (X', Y', true)

end CellularCoarseStructures
