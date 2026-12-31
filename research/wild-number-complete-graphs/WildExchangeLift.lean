import WildTwoExchanges
import WildComplete
import WildColourCuts
import WildThreeLower

/-!
# Returning to the original complete graph

Use the completion and cut definitions from the order 21 and 22
calculation. The same 22 edges work simultaneously for all the
colours that succeed in a layout. This does not assume a layout wins.
-/

namespace WildExchange
open WildFour Finset

variable {V C : Type*} [DecidableEq V]
  {F : Factorization V C} {L : Layout V} {c : C}

private def centre (i : Block) : Option Port := some (i,0)
private def leaf (b : Block × Fin 2) : Option Port := some (b.1,b.2.succ)

/-- Two spokes from the first point of each triple. -/
def spokes (L : Layout V) : Finset (Finset V) :=
  univ.image fun b : Block × Fin 2 => {L (centre b.1), L (leaf b)}

theorem spokes_size (L : Layout V) :
    (spokes L).card = 22 ∧ ∀ e ∈ spokes L, e.card = 2 ∧ L none ∉ e := by
  have apart (b : Block × Fin 2) (j : Block) : L (leaf b) ≠ L (centre j) := by
    simp [leaf, centre]
  constructor
  · have inj : Function.Injective fun b : Block × Fin 2 =>
        ({L (centre b.1),L (leaf b)} : Finset V) := by
      intro a b eq
      dsimp only at eq
      have m : L (leaf a) ∈ ({L (centre b.1),L (leaf b)} : Finset V) := by
        rw [← eq]
        simp
      simp only [mem_insert,mem_singleton] at m
      have e := L.injective (m.resolve_left (apart _ _))
      have g : (a.1,a.2.succ) = (b.1,b.2.succ) := Option.some.inj e
      exact Prod.ext (Prod.mk.inj g).1 (Fin.succ_injective _ (Prod.mk.inj g).2)
    rw [spokes,card_image_of_injective _ inj,card_univ]
    simp [Block]
  intro e he
  obtain ⟨b,_,rfl⟩ := mem_image.mp he
  exact ⟨card_pair (apart b _).symm,by simp [centre,leaf]⟩

/-- Per-colour part of WildFour.WildCuts. -/
def crosses [Fintype V] (col : V → V → C) (E : Finset (Finset V)) (c : C) :=
  ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
    ∃ x ∈ S, ∃ y ∈ Sᶜ, col x y = c ∨ ({x,y} : Finset V) ∈ E

private def splitBy (col : V → V → C) (E : Finset (Finset V)) (c : C) :=
  ∃ f : V → Prop, (∃ x, f x) ∧ (∃ y, ¬f y) ∧
    (∀ x y, x ≠ y → col x y = c → (f x ↔ f y)) ∧
    (∀ x y, ({x,y} : Finset V) ∈ E → (f x ↔ f y))

private theorem split_iff [Fintype V] {col : V → V → C} {E : Finset (Finset V)}
    (sym : ∀ x y, col x y = col y x) :
    splitBy col E c ↔ ¬crosses col E c := by
  classical
  constructor
  · rintro ⟨f,⟨u,hu⟩,⟨v,hv⟩,edge,wild⟩ all
    let S := univ.filter f
    have m (x : V) : x ∈ S ↔ f x := by simp [S]
    obtain ⟨x,hx,y,hy,h⟩ := all S ⟨u,(m _).mpr hu⟩
      ⟨v,mem_compl.mpr (mt (m v).mp hv)⟩
    have ne : x ≠ y := fun e => mem_compl.mp hy (e ▸ hx)
    have equivalent : f x ↔ f y := h.elim (edge x y ne) (wild x y)
    exact mem_compl.mp hy ((m _).mpr (equivalent.mp ((m _).mp hx)))
  unfold crosses
  push Not
  rintro ⟨S,⟨u,hu⟩,⟨v,hv⟩,no⟩
  refine ⟨(· ∈ S),⟨u,hu⟩,⟨v,mem_compl.mp hv⟩,?_,?_⟩
  · intro x y _ h
    constructor
    · intro hx
      by_contra hy
      exact (no x hx y (mem_compl.mpr hy)).1 h
    · intro hy
      by_contra hx
      exact (no y hy x (mem_compl.mpr hx)).1 ((sym y x).trans h)
  · intro x y h
    constructor
    · intro hx
      by_contra hy
      exact (no x hx y (mem_compl.mpr hy)).2 h
    · intro hy
      by_contra hx
      exact (no y hy x (mem_compl.mpr hx)).2 (by rwa [pair_comm])

private theorem block_const (f : V → Prop)
    (wild : ∀ x y, ({x,y} : Finset V) ∈ spokes L → (f x ↔ f y))
    (p : Option Port) : f (L p) ↔ f (L ((p.map Prod.fst).bind centre)) := by
  match p with
  | none => rfl
  | some (b,i) =>
    refine Fin.cases Iff.rfl (fun j => ?_) i
    exact (wild _ _ (mem_image.mpr ⟨(b,j),mem_univ _,rfl⟩)).symm

private theorem block_split :
    Fails F L c ↔ splitBy F.colour (spokes L) c := by
  classical
  constructor
  · rintro ⟨U,⟨i,hi⟩,proper,closed⟩
    obtain ⟨j,hj⟩ : ∃ j, j ∉ U := by
      by_contra! all
      exact proper (eq_univ_of_forall all)
    let f := fun x => (L.symm x).map Prod.fst ∈ U
    have read (b : Option Block) : f (L (b.bind centre)) ↔ b ∈ U := by
      cases b <;> simp [f,centre]
    have stay (x : V) : f x → f (F.mate c x) := by
      intro hx
      have step := closed (L.symm x) hx
      rwa [L.apply_symm_apply] at step
    refine ⟨f,⟨_,(read i).mpr hi⟩,⟨_,mt (read j).mp hj⟩,?_,?_⟩
    · intro x y ne e
      rw [← (F.edge c x y ne).mp e]
      exact ⟨stay x,fun h => by simpa only [F.invol] using stay _ h⟩
    · intro x y h
      obtain ⟨b,_,eq⟩ := mem_image.mp h
      have same (z) (hz : z ∈ ({x,y} : Finset V)) : f z ↔ some b.1 ∈ U := by
        rw [← eq,mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [f,centre,leaf]
      exact (same _ (mem_insert_self _ _)).trans
        (same _ (mem_insert_of_mem (mem_singleton_self _))).symm
  rintro ⟨f,⟨x,hx⟩,⟨y,hy⟩,edge,wild⟩
  let U := univ.filter fun b : Option Block => f (L (b.bind centre))
  have m (p : Option Port) : p.map Prod.fst ∈ U ↔ f (L p) := by
    unfold U
    rw [mem_filter]
    exact (and_iff_right (mem_univ _)).trans (block_const f wild p).symm
  refine ⟨U,⟨_,(m (L.symm x)).mpr (by simpa only [L.apply_symm_apply] using hx)⟩,?_,?_⟩
  · intro e
    have := (m (L.symm y)).mp (by rw [e]; exact mem_univ _)
    exact hy (by simpa only [L.apply_symm_apply] using this)
  · intro p hp
    apply (m _).mpr
    rw [L.apply_symm_apply]
    exact (edge _ _ (F.ne c _).symm (F.mate_colour _ _)).mp ((m p).mp hp)

private theorem ordinary_split {G : Factorization (Option V) C}
    {col : V → V → C} (same : ∀ x y, G.colour (some x) (some y) = col x y)
    {E : Finset (Finset (Option V))} (clear : ∀ e ∈ E, none ∉ e) :
    splitBy G.colour E c ↔ splitBy col (E.image eraseNone) c := by
  have back (e) (he : e ∈ E) : (eraseNone e).image some = e := by
    rw [image_some_eraseNone,erase_eq_of_notMem (clear e he)]
  obtain ⟨r,hr⟩ : ∃ r, G.mate c none = some r := by
    cases e : G.mate c none with
    | none => exact (G.ne c none e).elim
    | some r => exact ⟨r,rfl⟩
  have linked : G.colour none (some r) = c := (G.edge c _ _ (by simp)).mpr hr
  have pull (x y : V) :
      ({x,y} : Finset V) ∈ E.image eraseNone ↔
      ({some x,some y} : Finset (Option V)) ∈ E := by
    constructor
    · intro h
      obtain ⟨e,he,eq⟩ := mem_image.mp h
      have e' := back e he
      rw [eq,image_insert,image_singleton] at e'
      rwa [e']
    · exact fun h => mem_image.mpr ⟨_,h,by ext z; simp⟩
  constructor
  · rintro ⟨f,⟨x,hx⟩,⟨y,hy⟩,edge,wild⟩
    have eq := edge none (some r) (by simp) linked
    refine ⟨fun v => f (some v),?_,?_,?_,?_⟩
    · cases x with
      | none => exact ⟨r,eq.mp hx⟩
      | some a => exact ⟨a,hx⟩
    · cases y with
      | none => exact ⟨r,mt eq.mpr hy⟩
      | some a => exact ⟨a,hy⟩
    · exact fun a b ne h => edge _ _ (by simpa using ne) ((same a b).trans h)
    · exact fun a b h => wild _ _ ((pull a b).mp h)
  rintro ⟨f,⟨x,hx⟩,⟨y,hy⟩,edge,wild⟩
  refine ⟨fun v => f (v.getD r),⟨some x,hx⟩,⟨some y,hy⟩,?_,?_⟩
  · rintro (_|u) (_|v) ne hit
    · exact (ne rfl).elim
    · have eq := G.colour_inj (by simp : none ≠ some v) (by simp : none ≠ some r)
        (hit.trans linked.symm)
      rw [Option.some.inj eq]
      rfl
    · have eq := G.colour_inj (by simp : none ≠ some u) (by simp : none ≠ some r)
        (((G.symm none _).trans hit).trans linked.symm)
      rw [Option.some.inj eq]
      rfl
    · exact edge u v (mt (congrArg some) ne) ((same u v).symm.trans hit)
  · rintro (_|u) (_|v) h
    · exact (clear _ h (mem_insert_self _ _)).elim
    · exact (clear _ h (mem_insert_self _ _)).elim
    · exact (clear _ h (mem_insert_of_mem (mem_singleton_self _))).elim
    · exact wild u v ((pull u v).mpr h)

variable [Fintype V] [Fintype C]

/-- The 22 spokes and an individual colour cross every nontrivial cut
of the complete graph exactly when that colour succeeds. -/
theorem full_crosses (G : Factorization V C) (P : Layout V) (d : C) :
    crosses G.colour (spokes P) d ↔ d ∉ bad G P := by
  classical
  rw [mem_bad, block_split, split_iff G.symm, not_not]

/-- A prescribed root is never incident to a selected edge. -/
theorem order34 (col : V → V → C) (nv : Fintype.card V = 34)
    (nc : Fintype.card C = 33) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) :
    ∃ G : Factorization V C, G.colour = col ∧ ∀ P : Layout V,
      (spokes P).card = 22 ∧ (∀ e ∈ spokes P, e.card = 2 ∧ P none ∉ e) ∧
      (∀ d, crosses col (spokes P) d ↔ d ∉ bad G P) ∧
      (bad G P = ∅ → HasWildNumber col 22) := by
  obtain ⟨G,rfl⟩ := completeEven 16 col nv nc sym inj
  refine ⟨G,rfl,fun P => ⟨(spokes_size P).1,(spokes_size P).2,full_crosses G P,?_⟩⟩
  intro win
  refine ⟨⟨_,(spokes_size P).1,fun _ he => ((spokes_size P).2 _ he).1,
    fun d => (full_crosses G P d).mpr (by simp [win])⟩,?_⟩
  intro E h
  have size := G.full_lower (by omega) h.1 (E := E) (by
    intro d A ha hb
    obtain ⟨x,hx,y,hy,cut⟩ := h.2 d A ha hb
    have ne : x ≠ y := fun e => mem_compl.mp hy (e ▸ hx)
    exact ⟨x,hx,y,hy,cut.imp_left (G.edge d x y ne).mp⟩)
  omega

/-- Deleting the auxiliary root leaves the same set of failed colours.
All pairs in the conclusion are pairs of the original vertices. -/
theorem order33 (col : V → V → C) (nv : Fintype.card V = 33)
    (nc : Fintype.card C = 33) (sym : ∀ x y, col x y = col y x)
    (inj : ∀ x y w, x ≠ y → x ≠ w → col x y = col x w → y = w) :
    ∃ G : Factorization (Option V) C, (∀ x y, G.colour (some x) (some y) = col x y) ∧
    ∀ P : Layout (Option V), P none = none →
      let E := (spokes P).image eraseNone
      E.card = 22 ∧ (∀ e ∈ E, e.card = 2) ∧
      (∀ d, crosses col E d ↔ d ∉ bad G P) ∧ (bad G P = ∅ → HasWildNumber col 22) := by
  obtain ⟨G,same,_⟩ := completeOdd 16 col nv nc sym inj
  refine ⟨G,same,?_⟩
  intro P root
  have info := (spokes_size P).2
  rw [root] at info
  let E := (spokes P).image eraseNone
  have count : E.card = 22 := by
    have back (e) (he : e ∈ spokes P) : (eraseNone e).image some = e := by
      rw [image_some_eraseNone,erase_eq_of_notMem (info _ he).2]
    refine Eq.trans (card_image_iff.mpr ?_) (spokes_size P).1
    intro e he f hf eq
    exact (back _ he).symm.trans ((congrArg (Finset.image some) eq).trans (back _ hf))
  have pairs : ∀ e ∈ E, e.card = 2 := by
    intro e he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp he
    exact (card_eraseNone_of_notMem (info _ hq).2).trans (info _ hq).1
  have eq (d : C) : crosses col E d ↔ d ∉ bad G P := by
    classical
    rw [mem_bad, block_split,ordinary_split same (fun e he => (info e he).2),
      split_iff sym,not_not]
  refine ⟨count,pairs,eq,?_⟩
  intro win
  refine ⟨⟨_,count,pairs,fun d => (eq d).mpr (by simp [win])⟩,?_⟩
  intro B h
  have size := colour_lower col (by omega) (by omega) sym inj h.1 h.2
  omega

end WildExchange
