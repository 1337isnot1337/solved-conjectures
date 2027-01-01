import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Common edge decompositions: basic notions

Edge sets are finite sets of unordered pairs. `Iso P Q` says that a permutation of the vertex
set carries `P` to `Q`. `Can F r` says that there is one list of `r` pieces (empty pieces are
allowed here) such that every member of `F` can be partitioned into correspondingly isomorphic
parts.
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

/-- No edge of `G` is a loop. -/
def Loopless (G : Finset (Sym2 V)) : Prop := ∀ e ∈ G, ¬ e.IsDiag

lemma Loopless.mono {G H : Finset (Sym2 V)} (h : Loopless H) (hGH : G ⊆ H) : Loopless G :=
  fun e he => h e (hGH he)

/-- The degree of `v` in the edge set `G`. -/
def deg (G : Finset (Sym2 V)) (v : V) : ℕ := (G.filter (v ∈ ·)).card

lemma deg_mono {G H : Finset (Sym2 V)} (h : G ⊆ H) (v : V) : deg G v ≤ deg H v :=
  card_le_card (filter_subset_filter _ h)

lemma deg_le_card (G : Finset (Sym2 V)) (v : V) : deg G v ≤ G.card := card_filter_le _ _

lemma deg_union {G H : Finset (Sym2 V)} (h : Disjoint G H) (v : V) :
    deg (G ∪ H) v = deg G v + deg H v := by
  unfold deg; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

lemma deg_sdiff_add {G H : Finset (Sym2 V)} (h : H ⊆ G) (v : V) :
    deg (G \ H) v + deg H v = deg G v := by
  rw [← deg_union sdiff_disjoint, sdiff_union_of_subset h]

/-- The vertex permutation `σ` carries `P` to `Q`. -/
def Iso (P Q : Finset (Sym2 V)) : Prop := ∃ σ : Equiv.Perm V, P.image (Sym2.map σ) = Q

lemma Iso.refl (P : Finset (Sym2 V)) : Iso P P :=
  ⟨Equiv.refl V, by simp⟩

lemma Iso.symm {P Q : Finset (Sym2 V)} (h : Iso P Q) : Iso Q P := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ.symm, ?_⟩
  rw [image_image]
  conv_rhs => rw [← image_id (s := P)]
  refine image_congr fun e _ => ?_
  simp [Sym2.map_map]

lemma Iso.trans {P Q R : Finset (Sym2 V)} (h : Iso P Q) (h' : Iso Q R) : Iso P R := by
  obtain ⟨σ, rfl⟩ := h
  obtain ⟨τ, rfl⟩ := h'
  refine ⟨σ.trans τ, ?_⟩
  rw [image_image]
  refine image_congr fun e _ => ?_
  simp [Sym2.map_map]

lemma Iso.card_eq {P Q : Finset (Sym2 V)} (h : Iso P Q) : P.card = Q.card := by
  obtain ⟨σ, rfl⟩ := h
  exact (card_image_of_injective _ (Sym2.map.injective σ.injective)).symm

/-- Two edge sets have no vertex in common. -/
def VDisj (P Q : Finset (Sym2 V)) : Prop := ∀ e ∈ P, ∀ f ∈ Q, ∀ v : V, v ∈ e → v ∉ f

lemma VDisj.symm {P Q : Finset (Sym2 V)} (h : VDisj P Q) : VDisj Q P :=
  fun f hf e he v hvf hve => h e he f hf v hve hvf

lemma VDisj.disjoint {P Q : Finset (Sym2 V)} (h : VDisj P Q) : Disjoint P Q := by
  rw [disjoint_left]
  intro e he hf
  induction e with
  | _ a b => exact h _ he _ hf a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)

/-- An injection on the vertices used by `P` extends to a permutation. -/
lemma iso_of_injOn [Finite V] (P : Finset (Sym2 V)) (f : V → V)
    (hf : ∀ e ∈ P, ∀ e' ∈ P, ∀ x ∈ e, ∀ y ∈ e', f x = f y → x = y) :
    Iso P (P.image (Sym2.map f)) := by
  classical
  let S : Set V := {v | ∃ e ∈ P, v ∈ e}
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : S => (x : V))
    (fun x : S => f x) Subtype.val_injective (fun x y h => by
      obtain ⟨e, he, hx⟩ := x.2
      obtain ⟨e', he', hy⟩ := y.2
      exact Subtype.ext (hf e he e' he' _ hx _ hy h))
  refine ⟨σ, image_congr fun e he => ?_⟩
  refine Sym2.map_congr fun x hx => ?_
  exact hσ ⟨x, e, he, hx⟩

lemma exists_injOn_of_iso {P Q : Finset (Sym2 V)} (h : Iso P Q) :
    ∃ f : V → V, Function.Injective f ∧ P.image (Sym2.map f) = Q :=
  let ⟨σ, hσ⟩ := h
  ⟨σ, σ.injective, hσ⟩

/-- Vertex disjoint unions of isomorphic pieces are isomorphic. -/
lemma iso_biUnion [Finite V] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P Q : ι → Finset (Sym2 V)) (h : ∀ i ∈ s, Iso (P i) (Q i))
    (hP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → VDisj (P i) (P j))
    (hQ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → VDisj (Q i) (Q j)) :
    Iso (s.biUnion P) (s.biUnion Q) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : ∀ R : Finset (Sym2 V), R = ∅ := fun R => by
      refine eq_empty_of_forall_notMem fun e _ => ?_
      induction e with
      | _ a b => exact hV.elim a
    rw [this (s.biUnion P), this (s.biUnion Q)]
    exact Iso.refl _
  choose! f hf hfQ using fun i hi => exists_injOn_of_iso (h i hi)
  let g : V → V := fun x =>
    if hx : ∃ i ∈ s, ∃ e ∈ P i, x ∈ e then f hx.choose x else x
  have hg : ∀ i ∈ s, ∀ e ∈ P i, ∀ x ∈ e, g x = f i x := by
    intro i hi e he x hx
    have hex : ∃ i ∈ s, ∃ e ∈ P i, x ∈ e := ⟨i, hi, e, he, hx⟩
    obtain ⟨hj, e', he', hx'⟩ := hex.choose_spec
    have : hex.choose = i := by
      by_contra hne
      exact hP _ hj i hi hne e' he' e he x hx' hx
    simp only [g, dite_eq_left hex, this]
  have himg : ∀ i ∈ s, (P i).image (Sym2.map g) = Q i := by
    intro i hi
    rw [← hfQ i hi]
    exact image_congr fun e he => Sym2.map_congr fun x hx => hg i hi e he x hx
  have : s.biUnion Q = (s.biUnion P).image (Sym2.map g) := by
    rw [biUnion_image]
    exact biUnion_congr rfl fun i hi => (himg i hi).symm
  rw [this]
  refine iso_of_injOn _ _ fun e he e' he' x hx y hy hxy => ?_
  obtain ⟨i, hi, hei⟩ := mem_biUnion.1 he
  obtain ⟨j, hj, hej⟩ := mem_biUnion.1 he'
  rw [hg i hi e hei x hx, hg j hj e' hej y hy] at hxy
  by_cases hij : i = j
  · subst hij
    exact hf i hi hxy
  · exfalso
    have h1 : Sym2.map (f i) e ∈ Q i := hfQ i hi ▸ mem_image_of_mem _ hei
    have h2 : Sym2.map (f j) e' ∈ Q j := hfQ j hj ▸ mem_image_of_mem _ hej
    exact hQ i hi j hj hij _ h1 _ h2 (f i x) (Sym2.mem_map.2 ⟨x, hx, rfl⟩)
      (Sym2.mem_map.2 ⟨y, hy, hxy.symm⟩)

/-- A star at `v` is the set of edges from `v` to some other vertices. -/
lemma star_eq_image {v : V} {P : Finset (Sym2 V)} (hv : ∀ e ∈ P, v ∈ e) (hP : Loopless P) :
    ∃ L : Finset V, v ∉ L ∧ L.card = P.card ∧ L.image (fun x => s(v, x)) = P := by
  classical
  let other : Sym2 V → V := fun e => if h : v ∈ e then Sym2.Mem.other h else v
  have ho : ∀ e ∈ P, s(v, other e) = e := fun e he => by
    simp only [other, dite_eq_left (hv e he)]; exact Sym2.other_spec _
  refine ⟨P.image other, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨e, he, heq⟩ := mem_image.1 h
    have := ho e he
    rw [heq] at this
    exact hP e he (this ▸ rfl)
  · refine card_image_of_injOn fun a ha b hb hab => ?_
    rw [← ho a ha, ← ho b hb, hab]
  · rw [image_image]
    conv_rhs => rw [← image_id (s := P)]
    exact image_congr fun e he => ho e he

lemma card_image_star (v : V) (L : Finset V) : (L.image fun x => s(v, x)).card = L.card :=
  card_image_of_injective _ fun _ _ h => Sym2.congr_right.1 h

/-- Stars with equally many edges are isomorphic. -/
lemma star_iso [Finite V] {v w : V} {P Q : Finset (Sym2 V)} (hv : ∀ e ∈ P, v ∈ e)
    (hP : Loopless P) (hw : ∀ e ∈ Q, w ∈ e) (hQ : Loopless Q) (h : P.card = Q.card) :
    Iso P Q := by
  classical
  obtain ⟨L, hvL, hL, rfl⟩ := star_eq_image hv hP
  obtain ⟨M, hwM, hM, rfl⟩ := star_eq_image hw hQ
  rw [card_image_star, card_image_star] at h
  let e := Finset.equivOfCardEq h
  let f : V → V := fun x => if hx : x ∈ L then (e ⟨x, hx⟩ : V) else w
  have hfL : ∀ x (hx : x ∈ L), f x = e ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have hfv : f v = w := dite_eq_right hvL
  have hfinj : Set.InjOn f (insert v (L : Set V)) := by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · rw [hfv, hfL b hb] at hab
      exact absurd (hab ▸ (e ⟨b, hb⟩).2) hwM
    · rw [hfv, hfL a ha] at hab
      exact absurd (hab ▸ (e ⟨a, ha⟩).2) hwM
    · rw [hfL a ha, hfL b hb] at hab
      exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  have himg : (L.image fun x => s(v, x)).image (Sym2.map f) = M.image fun x => s(w, x) := by
    rw [image_image]
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      refine mem_image.2 ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).2, ?_⟩
      simp [Sym2.map_mk, hfv, hfL x hx]
    · rw [card_image_star, card_image_of_injOn, h]
      intro a ha b hb hab
      simp only [Function.comp, Sym2.map_mk, hfv, Sym2.congr_right] at hab
      exact hfinj (Set.mem_insert_of_mem _ ha) (Set.mem_insert_of_mem _ hb) hab
  rw [← himg]
  refine iso_of_injOn _ _ fun a ha b hb x hx y hy hxy => hfinj ?_ ?_ hxy
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 ha
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ hz]
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ hz]

/-- A matching: no loops, and distinct edges have no common vertex. -/
def IsMatching (M : Finset (Sym2 V)) : Prop :=
  Loopless M ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v : V, v ∈ e → v ∈ f → e = f

lemma IsMatching.mono {M N : Finset (Sym2 V)} (h : IsMatching N) (hMN : M ⊆ N) : IsMatching M :=
  ⟨h.1.mono hMN, fun e he f hf => h.2 e (hMN he) f (hMN hf)⟩

/-- Matchings of the same size are isomorphic. -/
lemma matching_iso [Finite V] {M N : Finset (Sym2 V)} (hM : IsMatching M) (hN : IsMatching N)
    (h : M.card = N.card) : Iso M N := by
  classical
  let e := Finset.equivOfCardEq h
  have hcov : ∀ {N : Finset (Sym2 V)}, N.attach.biUnion (fun x => {x.1}) = N := by
    intro N; ext z; simp
  have h2 : M.attach.biUnion (fun x => {(e x).1}) = N := by
    ext z
    simp only [mem_biUnion, mem_attach, true_and, mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩; exact (e x).2
    · intro hz; exact ⟨e.symm ⟨z, hz⟩, by simp⟩
  have key := iso_biUnion M.attach (fun x => {x.1}) (fun x => {(e x).1}) ?_ ?_ ?_
  · rwa [hcov, h2] at key
  · rintro ⟨x, hx⟩ _
    have h1 : ∀ z : Sym2 V, ∃ v : V, v ∈ z := fun z => by
      induction z with
      | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
    obtain ⟨v, hv⟩ := h1 x
    obtain ⟨w, hw⟩ := h1 (e ⟨x, hx⟩).1
    refine star_iso (v := v) (w := w) (by simpa using hv) ?_ (by simpa using hw) ?_ (by simp)
    · intro z hz; rw [mem_singleton] at hz; exact hz ▸ hM.1 x hx
    · intro z hz; rw [mem_singleton] at hz; exact hz ▸ hN.1 _ (e ⟨x, hx⟩).2
  · intro i _ j _ hij a ha b hb v hva hvb
    rw [mem_singleton] at ha hb
    subst ha hb
    exact hij (Subtype.ext (hM.2 _ i.2 _ j.2 v hva hvb))
  · intro i _ j _ hij a ha b hb v hva hvb
    rw [mem_singleton] at ha hb
    subst ha hb
    exact hij (e.injective (Subtype.ext (hN.2 _ (e i).2 _ (e j).2 v hva hvb)))

/-- The parts `P` partition the edge set `G`. -/
def Splits {ι : Type*} (G : Finset (Sym2 V)) (P : ι → Finset (Sym2 V)) : Prop :=
  Pairwise (Function.onFun Disjoint P) ∧ ∀ e, e ∈ G ↔ ∃ i, e ∈ P i

/-- One list of `r` pieces, possibly empty, serves every member of `F`. -/
def Can (F : Set (Finset (Sym2 V))) (r : ℕ) : Prop :=
  ∃ H : Fin r → Finset (Sym2 V), ∀ G ∈ F, ∃ P : Fin r → Finset (Sym2 V),
    Splits G P ∧ ∀ i, Iso (H i) (P i)

lemma Can.subfamily {F F' : Set (Finset (Sym2 V))} {r : ℕ} (h : Can F r) (hF : F' ⊆ F) :
    Can F' r :=
  let ⟨H, hH⟩ := h
  ⟨H, fun G hG => hH G (hF hG)⟩

lemma Can.of_fintype {ι : Type*} [Fintype ι] {F : Set (Finset (Sym2 V))}
    (H : ι → Finset (Sym2 V))
    (h : ∀ G ∈ F, ∃ P : ι → Finset (Sym2 V), Splits G P ∧ ∀ i, Iso (H i) (P i)) :
    Can F (Fintype.card ι) := by
  refine ⟨fun i => H ((Fintype.equivFin ι).symm i), fun G hG => ?_⟩
  obtain ⟨P, ⟨hd, hc⟩, hiso⟩ := h G hG
  refine ⟨fun i => P ((Fintype.equivFin ι).symm i), ⟨?_, fun e => ?_⟩, fun i => hiso _⟩
  · exact hd.comp_of_injective (Fintype.equivFin ι).symm.injective
  · rw [hc]
    exact ⟨fun ⟨i, hi⟩ => ⟨Fintype.equivFin ι i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨_, hi⟩⟩

lemma Can.zero {F : Set (Finset (Sym2 V))} (h : ∀ G ∈ F, G = ∅) : Can F 0 :=
  ⟨fun i => i.elim0, fun G hG => ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun e => by
    simp [h G hG]⟩, fun i => i.elim0⟩⟩

lemma Can.mono {F : Set (Finset (Sym2 V))} {r r' : ℕ} (h : Can F r) (hr : r ≤ r') :
    Can F r' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨H, hH⟩ := h
  have := Can.of_fintype (F := F) (ι := Fin r ⊕ Fin d) (Sum.elim H fun _ => ∅) (fun G hG => by
    obtain ⟨P, ⟨hd, hc⟩, hiso⟩ := hH G hG
    refine ⟨Sum.elim P fun _ => ∅, ⟨?_, fun e => ?_⟩, ?_⟩
    · rintro (i | i) (j | j) hij <;> simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr,
        disjoint_empty_left, disjoint_empty_right]
      exact hd fun h => hij (congrArg _ h)
    · simp [hc]
    · rintro (i | i)
      exacts [hiso i, Iso.refl _])
  simpa using this

/-- Remove `q` parts of prescribed types, then decompose what is left. -/
lemma Can.step {F F' : Set (Finset (Sym2 V))} {r q : ℕ} (h : Can F' r)
    (H : Fin q → Finset (Sym2 V))
    (hstep : ∀ G ∈ F, ∃ P : Fin q → Finset (Sym2 V), Pairwise (Function.onFun Disjoint P) ∧
      (∀ i, P i ⊆ G) ∧ (∀ i, Iso (H i) (P i)) ∧ G \ univ.biUnion P ∈ F') :
    Can F (r + q) := by
  obtain ⟨H', hH'⟩ := h
  have := Can.of_fintype (F := F) (ι := Fin r ⊕ Fin q) (Sum.elim H' H) (fun G hG => by
    obtain ⟨P, hPd, hPs, hPi, hG'⟩ := hstep G hG
    obtain ⟨Q, ⟨hQd, hQc⟩, hQi⟩ := hH' _ hG'
    have hQP : ∀ i j, Disjoint (Q i) (P j) := by
      intro i j
      rw [disjoint_left]
      intro e he hej
      have := (hQc e).2 ⟨i, he⟩
      exact (mem_sdiff.1 this).2 (mem_biUnion.2 ⟨j, mem_univ _, hej⟩)
    refine ⟨Sum.elim Q P, ⟨?_, fun e => ?_⟩, ?_⟩
    · rintro (i | i) (j | j) hij <;>
        simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr]
      · exact hQd fun h => hij (congrArg _ h)
      · exact hQP i j
      · exact (hQP j i).symm
      · exact hPd fun h => hij (congrArg _ h)
    · constructor
      · intro he
        by_cases hu : e ∈ univ.biUnion P
        · obtain ⟨j, _, hj⟩ := mem_biUnion.1 hu
          exact ⟨Sum.inr j, hj⟩
        · obtain ⟨i, hi⟩ := (hQc e).1 (mem_sdiff.2 ⟨he, hu⟩)
          exact ⟨Sum.inl i, hi⟩
      · rintro ⟨i | i, hi⟩
        · exact (mem_sdiff.1 ((hQc e).2 ⟨i, hi⟩)).1
        · exact hPs i hi
    · rintro (i | i)
      exacts [hQi i, hPi i])
  simpa using this

/-- Remove one part of a prescribed type. -/
lemma Can.step_one {F F' : Set (Finset (Sym2 V))} {r : ℕ} (h : Can F' r)
    (H : Finset (Sym2 V))
    (hstep : ∀ G ∈ F, ∃ P ⊆ G, Iso H P ∧ G \ P ∈ F') : Can F (r + 1) := by
  refine Can.step h (fun _ : Fin 1 => H) fun G hG => ?_
  obtain ⟨P, hP, hi, h'⟩ := hstep G hG
  refine ⟨fun _ => P, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => hP,
    fun _ => hi, ?_⟩
  simpa using h'

/-- Using one part for each edge. -/
lemma Can.singles [Finite V] {F : Set (Finset (Sym2 V))} {m : ℕ}
    (h : ∀ G ∈ F, Loopless G ∧ G.card = m) : Can F m := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨G₀, hG₀⟩
  · exact ⟨fun _ => ∅, fun G hG => absurd hG (Set.notMem_empty _)⟩
  have hm := (h G₀ hG₀).2
  have := Can.of_fintype (F := F) (ι := G₀) (fun e => {e.1}) (fun G hG => by
    let f := Finset.equivOfCardEq (hm.trans (h G hG).2.symm)
    refine ⟨fun e => {(f e).1}, ⟨?_, fun e => ?_⟩, fun i => ?_⟩
    · intro i j hij
      simp only [Function.onFun, disjoint_singleton]
      exact fun h' => hij (f.injective (Subtype.ext h'))
    · simp only [mem_singleton]
      exact ⟨fun he => ⟨f.symm ⟨e, he⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (f i).2⟩
    · refine matching_iso ?_ ?_ (by simp) <;> refine ⟨?_, fun a ha b hb _ _ _ => ?_⟩
      · intro z hz; rw [mem_singleton] at hz; exact hz ▸ (h G₀ hG₀).1 _ i.2
      · rw [mem_singleton] at ha hb; rw [ha, hb]
      · intro z hz; rw [mem_singleton] at hz; exact hz ▸ (h G hG).1 _ (f i).2
      · rw [mem_singleton] at ha hb; rw [ha, hb])
  rwa [Fintype.card_coe, hm] at this

section Counting

variable [Fintype V]

lemma card_filter_mem_edge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (univ.filter (· ∈ e)).card = 2 := by
  induction e with
  | _ a b =>
    have hab : a ≠ b := by simpa using he
    have : univ.filter (· ∈ s(a, b)) = {a, b} := by ext v; simp
    rw [this, card_pair hab]

/-- The handshake identity. -/
lemma sum_deg {G : Finset (Sym2 V)} (hG : Loopless G) : ∑ v, deg G v = 2 * G.card := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter, card_filter_mem_edge (hG e he)]

/-- The degree sum of a set of vertices is at most `|G|` plus the number of pairs in it. -/
lemma sum_deg_le (G : Finset (Sym2 V)) (S : Finset V) :
    ∑ v ∈ S, deg G v ≤ G.card + S.card * S.card := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm]
  have h1 : ∀ e ∈ G, ∑ v ∈ S, (if v ∈ e then 1 else 0) ≤
      1 + ∑ p ∈ S ×ˢ S, (if s(p.1, p.2) = e ∧ p.1 ≠ p.2 then 1 else 0) := by
    intro e _
    rw [← card_filter, ← card_filter]
    rcases le_or_gt (S.filter (· ∈ e)).card 1 with h | h
    · omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h
    rw [mem_filter] at ha hb
    have he : e = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨ha.2, hb.2⟩
    have h2 : (S.filter (· ∈ e)) ⊆ {a, b} := by
      intro v hv
      rw [mem_filter, he, Sym2.mem_iff] at hv
      simpa using hv.2
    have h3 := (card_le_card h2).trans card_le_two
    have h4 : 1 ≤ ((S ×ˢ S).filter fun p => s(p.1, p.2) = e ∧ p.1 ≠ p.2).card := by
      refine card_pos.2 ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha.1, hb.1⟩, he.symm, hab⟩⟩
    omega
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_comm, ← card_product]
  refine Nat.add_le_add_left ?_ _
  rw [card_eq_sum_ones]
  refine sum_le_sum fun p _ => ?_
  rw [← card_filter]
  refine card_le_one.2 fun x hx y hy => ?_
  rw [mem_filter] at hx hy
  exact hx.2.1.symm.trans hy.2.1

lemma deg_le_pred {G : Finset (Sym2 V)} (hG : Loopless G) (v : V) :
    deg G v ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨L, hvL, hL, -⟩ := star_eq_image (v := v) (P := G.filter (v ∈ ·))
    (fun e he => (mem_filter.1 he).2) (hG.mono (filter_subset _ _))
  unfold deg
  rw [← hL, ← card_univ, ← card_erase_of_mem (mem_univ v)]
  exact card_le_card fun x hx => mem_erase.2 ⟨fun h => hvL (h ▸ hx), mem_univ _⟩

end Counting

/-- Loopless edge sets with `E` edges and all degrees at most `D`. -/
def cls (V : Type*) [DecidableEq V] (E D : ℕ) : Set (Finset (Sym2 V)) :=
  {G | Loopless G ∧ G.card = E ∧ ∀ v, deg G v ≤ D}

end CommonDecompositions
