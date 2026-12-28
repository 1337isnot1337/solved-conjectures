import Conjectures.BlowupThresholdInterval.Defs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The lower bound: the graphs `G(L,h)`

With `κ = k - 1`, the graph `LG κ N h L` contains no copy of `H (κ+1) N`. For fixed `h` and large
`L` the ratio of its minimum degree and its order is at least `(N+κ+1)/(3N+κ+3) - o(1)`. If `h` is
large compared with `|F|`, then no `H (κ+1) N`-free graph above it on the same vertices is a blowup
of `F`.
-/

namespace BlowupThresholdInterval

open SimpleGraph Finset

/-- A template also works for graphs on an arbitrary finite vertex type. -/
lemma IsTemplate.apply {W X V : Type*} [Fintype V] {H : SimpleGraph W} {α : ℝ} {F : SimpleGraph X}
    (h : IsTemplate H α F) (G : SimpleGraph V) [DecidableRel G.Adj] (hG : MaximalFree H G)
    (hd : α * Fintype.card V ≤ G.minDegree) : IsBlowup G F := by
  classical
  let e := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let i : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  have hmin : G'.minDegree = G.minDegree := i.minDegree_eq
  have hmax : MaximalFree H G' := by
    refine ⟨(free_congr_right i).2 hG.1, ?_⟩
    intro G'' hfree hle
    let j : G''.comap e ≃g G'' := SimpleGraph.Iso.comap e G''
    have h1 : G''.comap e ≤ G := hG.2 ((free_congr_right j).2 hfree) (by
      intro u v huv
      exact hle (by simpa [G', e] using huv))
    intro u v huv
    exact h1 (by simpa [e] using huv)
  obtain ⟨φ, hφ⟩ := h _ G' hmax (by rw [hmin]; exact hd)
  exact ⟨φ ∘ e, fun u v => by rw [Function.comp, Function.comp, ← hφ]; simp [G', e]⟩

/-- The vertices of the lower-bound graph. The part `A` consists of `s`, `p`, `a`, `m`
(`m` is the large set `A_*`), and the part `B` of `z`, `b`, `d` (`d` is the large set `B_*`). -/
inductive LV (κ N h L : ℕ) : Type
  | s (i : Fin N) (e : Bool)
  | p
  | a (i : Fin h)
  | m (x : Fin (N + 1) ⊕ Fin κ) (l : Fin L)
  | z (j : Fin κ) (e : Bool)
  | b (i : Fin h)
  | d (j : Fin (N + 1)) (e : Bool) (l : Fin L)
  deriving DecidableEq, Fintype

/-- The cyclic condition `j ∈ {i, i+1, …, i+κ-1}` modulo `N+1`. -/
def InT (κ : ℕ) {N : ℕ} (i j : Fin (N + 1)) : Prop := (j - i).val < κ

/-- The edges of the lower-bound graph, each listed in one direction or in both. -/
def LRel {κ N h L : ℕ} : LV κ N h L → LV κ N h L → Prop
  | .s i e, .s i' e' => i = i' ∧ e ≠ e'
  | .p, .a _ => True
  | .z j e, .z j' e' => j = j' ∧ e ≠ e'
  | .m _ _, .z _ _ => True
  | .m _ _, .b _ => True
  | .m _ _, .d _ _ _ => True
  | .s i e, .d j e' _ => InT κ i.castSucc j ∨ e' = e
  | .p, .d j e' _ => InT κ (Fin.last N) j ∨ e' = false
  | .a _, .d j e' _ => InT κ (Fin.last N) j ∨ e' = true
  | .b _, .p => True
  | .b _, .s i _ => i.val < κ
  | .a i, .b i' => i = i'
  | _, _ => False

/-- The graph `G(L,h)` of the written proof. -/
def LG (κ N h L : ℕ) : SimpleGraph (LV κ N h L) := SimpleGraph.fromRel LRel

lemma LG_adj {κ N h L : ℕ} {u v : LV κ N h L} :
    (LG κ N h L).Adj u v ↔ u ≠ v ∧ (LRel u v ∨ LRel v u) := SimpleGraph.fromRel_adj _ _ _

lemma card_LV_le (κ N h L : ℕ) :
    Fintype.card (LV κ N h L) ≤ (3 * N + κ + 3) * L + (2 * h + 2 * N + 2 * κ + 1) := by
  let g : ((Fin N × Bool) ⊕ Unit ⊕ Fin h ⊕ ((Fin (N + 1) ⊕ Fin κ) × Fin L)) ⊕
      ((Fin κ × Bool) ⊕ Fin h ⊕ (Fin (N + 1) × Bool × Fin L)) → LV κ N h L
    | .inl (.inl (i, e)) => .s i e
    | .inl (.inr (.inl _)) => .p
    | .inl (.inr (.inr (.inl i))) => .a i
    | .inl (.inr (.inr (.inr (x, l)))) => .m x l
    | .inr (.inl (j, e)) => .z j e
    | .inr (.inr (.inl i)) => .b i
    | .inr (.inr (.inr (j, e, l))) => .d j e l
  have hg : Function.Surjective g := by
    rintro (⟨i, e⟩ | _ | i | ⟨x, l⟩ | ⟨j, e⟩ | i | ⟨j, e, l⟩)
    exacts [⟨.inl (.inl (i, e)), rfl⟩, ⟨.inl (.inr (.inl ())), rfl⟩,
      ⟨.inl (.inr (.inr (.inl i))), rfl⟩, ⟨.inl (.inr (.inr (.inr (x, l)))), rfl⟩,
      ⟨.inr (.inl (j, e)), rfl⟩, ⟨.inr (.inr (.inl i)), rfl⟩, ⟨.inr (.inr (.inr (j, e, l))), rfl⟩]
  refine (Fintype.card_le_of_surjective g hg).trans (le_of_eq ?_)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

lemma inT_add {κ N : ℕ} (hκ : κ ≤ N) (i : Fin (N + 1)) (r : Fin κ) :
    InT κ i (i + ⟨r.val, by omega⟩) := by
  simp [InT]

/-- Every vertex has at least `(N+κ+1)L` neighbours. -/
lemma le_degree {κ N h L : ℕ} (hκ : κ ≤ N) [DecidableRel (LG κ N h L).Adj] (v : LV κ N h L) :
    (N + 1 + κ) * L ≤ (LG κ N h L).degree v := by
  have key : ∀ g : (Fin (N + 1) ⊕ Fin κ) × Fin L → LV κ N h L, Function.Injective g →
      (∀ x, (LG κ N h L).Adj v (g x)) → (N + 1 + κ) * L ≤ (LG κ N h L).degree v := by
    intro g hg ha
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := (LG κ N h L).neighborFinset v) g
      (fun x _ => by simpa using ha x) hg.injOn
    simpa using this
  -- the neighbours in the large part of `B` of a vertex that sees `T_i` and one half
  have key2 : ∀ (i : Fin (N + 1)) (e : Bool),
      (∀ j e' l, InT κ i j ∨ e' = e → (LG κ N h L).Adj v (.d j e' l)) →
      (N + 1 + κ) * L ≤ (LG κ N h L).degree v := by
    intro i e ha
    refine key (fun x => match x with
      | (.inl j, l) => .d j e l
      | (.inr r, l) => .d (i + ⟨r.val, by omega⟩) (!e) l) ?_ ?_
    · rintro ⟨j | r, l⟩ ⟨j' | r', l'⟩ hx
      · simpa using hx
      · simp at hx
      · simp at hx
      · simp only [LV.d.injEq, add_right_inj, Fin.mk.injEq] at hx
        simp [Fin.ext_iff, hx.1, hx.2.2]
    · rintro ⟨j | r, l⟩
      · exact ha _ _ _ (Or.inr rfl)
      · exact ha _ _ _ (Or.inl (inT_add hκ i r))
  have key3 : (∀ x l, (LG κ N h L).Adj v (.m x l)) →
      (N + 1 + κ) * L ≤ (LG κ N h L).degree v := by
    intro ha
    refine key (fun x => .m x.1 x.2) ?_ fun x => ha _ _
    rintro ⟨x, l⟩ ⟨x', l'⟩ hx
    simpa using hx
  rcases v with ⟨i, e⟩ | _ | i | ⟨x, l⟩ | ⟨j, e⟩ | i | ⟨j, e, l⟩
  · exact key2 i.castSucc e fun j e' l h => LG_adj.2 ⟨by simp, Or.inl h⟩
  · exact key2 (Fin.last N) false fun j e' l h => LG_adj.2 ⟨by simp, Or.inl h⟩
  · exact key2 (Fin.last N) true fun j e' l h => LG_adj.2 ⟨by simp, Or.inl h⟩
  · exact key2 0 true fun j e' l h => LG_adj.2 ⟨by simp, Or.inl trivial⟩
  all_goals exact key3 fun x l => LG_adj.2 ⟨by simp, Or.inr trivial⟩

section NoCopy

variable {κ N h L : ℕ}

/-- The members of a matching in a neighbourhood that all meet `R` number at most `|R|`. -/
lemma matching_le {V : Type*} [DecidableEq V] {k : ℕ} (f : Fin k → Bool → V)
    (hf : ∀ j e j' e', f j e = f j' e' → j = j') (R : Finset V) (J : Finset (Fin k))
    (hR : ∀ j ∈ J, ∃ e, f j e ∈ R) : J.card ≤ R.card := by
  classical
  choose! g hg using hR
  exact Finset.card_le_card_of_injOn (fun j => f j (g j)) (fun j hj => hg j hj)
    fun j _ j' _ hjj => hf _ _ _ _ hjj

lemma nb_m {x l} {u v : LV κ N h L} (hu : (LG κ N h L).Adj (.m x l) u)
    (hv : (LG κ N h L).Adj (.m x l) v) (huv : (LG κ N h L).Adj u v) :
    ∃ j, u = .z j false ∨ v = .z j false := by
  rw [LG_adj] at hu hv huv
  rcases u with ⟨i, e⟩ | _ | i | ⟨x, l⟩ | ⟨j, e⟩ | i | ⟨j, e, l⟩ <;>
    rcases v with ⟨i', e'⟩ | _ | i' | ⟨x', l'⟩ | ⟨j', e'⟩ | i' | ⟨j', e', l'⟩ <;>
    simp [LRel] at hu hv huv ⊢
  cases e <;> cases e' <;> simp_all

lemma nb_a {i} {u v : LV κ N h L} (hu : (LG κ N h L).Adj (.a i) u)
    (hv : (LG κ N h L).Adj (.a i) v) (huv : (LG κ N h L).Adj u v) : u = .p ∨ v = .p := by
  rw [LG_adj] at hu hv huv
  rcases u with ⟨i, e⟩ | _ | i | ⟨x, l⟩ | ⟨j, e⟩ | i | ⟨j, e, l⟩ <;>
    rcases v with ⟨i', e'⟩ | _ | i' | ⟨x', l'⟩ | ⟨j', e'⟩ | i' | ⟨j', e', l'⟩ <;>
    simp [LRel] at hu hv huv ⊢

/-- The vertex of the `i`-th pair of `A` that is used as its name. -/
def rep (κ N h L : ℕ) (i : Fin (N + 1)) : LV κ N h L :=
  if hi : i.val < N then .s ⟨i.val, hi⟩ false else .p

lemma nb_d {j e l} {u v : LV κ N h L} (hu : (LG κ N h L).Adj (.d j e l) u)
    (hv : (LG κ N h L).Adj (.d j e l) v) (huv : (LG κ N h L).Adj u v) :
    ∃ i, InT κ i j ∧ (u = rep κ N h L i ∨ v = rep κ N h L i) := by
  have hs : ∀ i : Fin N, rep κ N h L i.castSucc = .s i false := fun i => by simp [rep]
  have hp : rep κ N h L (Fin.last N) = .p := by simp [rep]
  rw [LG_adj] at hu hv huv
  rcases u with ⟨i, e⟩ | _ | i | ⟨x, l⟩ | ⟨j, e⟩ | i | ⟨j, e, l⟩ <;>
    rcases v with ⟨i', e'⟩ | _ | i' | ⟨x', l'⟩ | ⟨j', e'⟩ | i' | ⟨j', e', l'⟩ <;>
    simp [LRel] at hu hv huv
  · obtain rfl : i = i' := by grind
    refine ⟨i.castSucc, ?_, ?_⟩
    · cases e <;> cases e' <;> grind
    · rw [hs]; cases e <;> cases e' <;> simp_all
  · refine ⟨Fin.last N, ?_, Or.inl hp.symm⟩
    grind
  · refine ⟨Fin.last N, ?_, Or.inr hp.symm⟩
    grind

lemma nb_b {i} {u v : LV κ N h L} (hu : (LG κ N h L).Adj (.b i) u)
    (hv : (LG κ N h L).Adj (.b i) v) (huv : (LG κ N h L).Adj u v) :
    (∃ i' : Fin N, i'.val < κ ∧ (u = .s i' false ∨ v = .s i' false)) ∨
      (u = .p ∧ v = .a i) ∨ (u = .a i ∧ v = .p) := by
  rw [LG_adj] at hu hv huv
  rcases u with ⟨i, e⟩ | _ | i | ⟨x, l⟩ | ⟨j, e⟩ | i | ⟨j, e, l⟩ <;>
    rcases v with ⟨i', e'⟩ | _ | i' | ⟨x', l'⟩ | ⟨j', e'⟩ | i' | ⟨j', e', l'⟩ <;>
    simp [LRel] at hu hv huv ⊢
  · cases e <;> cases e' <;> simp_all
  · exact hv
  · exact hu

lemma card_inT (j : Fin (N + 1)) [DecidablePred fun i => InT κ i j] :
    (Finset.univ.filter fun i : Fin (N + 1) => InT κ i j).card ≤ κ := by
  have : (Finset.univ.filter fun i : Fin (N + 1) => InT κ i j).card ≤ (Finset.range κ).card := by
    refine Finset.card_le_card_of_injOn (fun i => (j - i).val) (fun i hi => ?_) ?_
    · simpa [InT] using (Finset.mem_filter.1 hi).2
    · intro i _ i' _ h
      exact sub_right_injective (Fin.ext h)
  simpa using this

/-- `G(L,h)` contains no copy of `H (κ+1) N`. -/
theorem LG_free (hκ1 : 1 ≤ κ) (hκ : κ ≤ N) : (H (κ + 1) N).Free (LG κ N h L) := by
  classical
  rintro ⟨φ⟩
  have hinj := φ.injective
  have hadj : ∀ a b, HRel a b → a ≠ b → (LG κ N h L).Adj (φ a) (φ b) := fun a b h1 h2 =>
    φ.toHom.map_adj (H_adj h1 h2)
  have huf : ∀ i j e, (LG κ N h L).Adj (φ (.u i)) (φ (.f j e)) := fun i j e =>
    hadj _ _ trivial (by simp)
  have hff : ∀ j, (LG κ N h L).Adj (φ (.f j false)) (φ (.f j true)) := fun j =>
    hadj _ _ (by simp [HRel]) (by simp)
  have hfinj : ∀ j e j' e', φ (.f j e) = φ (.f j' e') → j = j' := fun j e j' e' h => by
    have := hinj h
    simp at this
    exact this.1
  -- the set `Y` of `2N+2κ+1` exceptional vertices
  let y : (Fin N × Bool) ⊕ Unit ⊕ (Fin κ × Bool) → LV κ N h L
    | .inl (i, e) => .s i e
    | .inr (.inl _) => .p
    | .inr (.inr (j, e)) => .z j e
  let Y : Finset (LV κ N h L) := Finset.univ.image y
  have hY : Y.card ≤ 2 * N + 2 * κ + 1 := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_unit]
    ring
  have hsY : ∀ i e, LV.s i e ∈ Y := fun i e =>
    Finset.mem_image.2 ⟨.inl (i, e), Finset.mem_univ _, rfl⟩
  have hpY : LV.p ∈ Y := Finset.mem_image.2 ⟨.inr (.inl ()), Finset.mem_univ _, rfl⟩
  have hzY : ∀ i e, LV.z i e ∈ Y := fun i e =>
    Finset.mem_image.2 ⟨.inr (.inr (i, e)), Finset.mem_univ _, rfl⟩
  -- a vertex of `U` outside `Y` is some `b i`, and `p a_i` is one of the edges
  have claim : ∀ i, φ (.u i) ∉ Y → ∃ i', φ (.u i) = .b i' ∧
      ∃ j e e', φ (.f j e) = .p ∧ φ (.f j e') = .a i' := by
    intro i hi
    have bound : ∀ R : Finset (LV κ N h L), R.card ≤ κ →
        ∃ j, ∀ e, φ (.f j e) ∉ R := by
      intro R hR
      by_contra hcon
      push Not at hcon
      have := matching_le (fun j e => φ (.f j e)) hfinj R Finset.univ fun j _ => hcon j
      simp at this
      omega
    have h1 := fun j => huf i j false
    have h2 := fun j => huf i j true
    rcases hu : φ (.u i) with ⟨i', e⟩ | _ | i' | ⟨x, l⟩ | ⟨j, e⟩ | i' | ⟨j, e, l⟩
    · exact (hi (hu ▸ hsY _ _)).elim
    · exact (hi (hu ▸ hpY)).elim
    · obtain ⟨j, hj⟩ := bound {.p} (by simpa using hκ1)
      rw [hu] at h1 h2
      rcases nb_a (h1 j) (h2 j) (hff j) with h | h
      · exact (hj false (by simp [h])).elim
      · exact (hj true (by simp [h])).elim
    · obtain ⟨j, hj⟩ := bound (Finset.univ.image fun j => .z j false)
        (Finset.card_image_le.trans (by simp))
      rw [hu] at h1 h2
      obtain ⟨j', h | h⟩ := nb_m (h1 j) (h2 j) (hff j)
      · exact (hj false (by simp [h])).elim
      · exact (hj true (by simp [h])).elim
    · exact (hi (hu ▸ hzY _ _)).elim
    · obtain ⟨j, hj⟩ := bound (Finset.univ.image fun r : Fin κ => .s ⟨r.val, by omega⟩ false)
        (Finset.card_image_le.trans (by simp))
      rw [hu] at h1 h2
      refine ⟨i', rfl, j, ?_⟩
      rcases nb_b (h1 j) (h2 j) (hff j) with ⟨r, hr, h | h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact (hj false (Finset.mem_image.2 ⟨⟨r.val, hr⟩, Finset.mem_univ _, by simp [h]⟩)).elim
      · exact (hj true (Finset.mem_image.2 ⟨⟨r.val, hr⟩, Finset.mem_univ _, by simp [h]⟩)).elim
      · exact ⟨false, true, h, h'⟩
      · exact ⟨true, false, h', h⟩
    · obtain ⟨j', hj⟩ := bound ((Finset.univ.filter fun r => InT κ r j).image (rep κ N h L))
        (Finset.card_image_le.trans (card_inT j))
      rw [hu] at h1 h2
      obtain ⟨r, hr, h | h⟩ := nb_d (h1 j') (h2 j') (hff j')
      · exact (hj false (Finset.mem_image.2 ⟨r, by simpa using hr, h.symm⟩)).elim
      · exact (hj true (Finset.mem_image.2 ⟨r, by simpa using hr, h.symm⟩)).elim
  have huinj : Function.Injective fun i => φ (.u i) := fun i i' h => by simpa using hinj h
  have hcard : 1 < ((Finset.univ.image fun i => φ (.u i)) \ Y).card := by
    have h1 := Finset.le_card_sdiff Y (Finset.univ.image fun i => φ (.u i))
    rw [Finset.card_image_of_injective _ huinj] at h1
    simp at h1
    omega
  obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.1 hcard
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hu2
  obtain ⟨⟨i1, rfl⟩, h1⟩ := hu1
  obtain ⟨⟨i2, rfl⟩, h2⟩ := hu2
  obtain ⟨r1, hr1, j1, e1, e1', hp1, ha1⟩ := claim i1 h1
  obtain ⟨r2, hr2, j2, e2, e2', hp2, ha2⟩ := claim i2 h2
  have hj : j1 = j2 := hfinj _ _ _ _ (hp1.trans hp2.symm)
  subst hj
  have he : e1 = e2 := by simpa using hinj (hp1.trans hp2.symm)
  have hne1 : e1' ≠ e1 := by rintro rfl; rw [hp1] at ha1; simp at ha1
  have hne2 : e2' ≠ e2 := by rintro rfl; rw [hp2] at ha2; simp at ha2
  have he' : e1' = e2' := by
    subst he; cases e1 <;> cases e1' <;> cases e2' <;> simp_all
  subst he'
  rw [ha1] at ha2
  exact hne (by rw [hr1, hr2]; simpa using ha2)

end NoCopy

/-- If all `a (I i)` are joined to all `b (I j)`, then a graph above `G(L,h)` contains
`H (κ+1) N`. -/
theorem contains_of_complete {κ N h L : ℕ} (hκ1 : 1 ≤ κ) (hκ : κ ≤ N) (hL : 2 ≤ L)
    (G : SimpleGraph (LV κ N h L)) (hG : LG κ N h L ≤ G)
    (I : Fin (2 * N + 2 * (κ + 1) + 1) → Fin h) (hI : Function.Injective I)
    (hc : ∀ i j, G.Adj (.a (I i)) (.b (I j))) : H (κ + 1) N ⊑ G := by
  have hrel : ∀ u v, LRel u v → u ≠ v → G.Adj u v := fun u v h1 h2 =>
    hG (LG_adj.2 ⟨h2, Or.inl h1⟩)
  have hrel' : ∀ u v, LRel v u → u ≠ v → G.Adj u v := fun u v h1 h2 =>
    hG (LG_adj.2 ⟨h2, Or.inr h1⟩)
  let l0 : Fin L := ⟨0, by omega⟩
  let l1 : Fin L := ⟨1, by omega⟩
  have hl : l0 ≠ l1 := by simp [l0, l1]
  -- the vertex `v` of the `i`-th triangle and its other two vertices
  let t0 : Fin N → LV κ N h L := fun i => if i.val < κ then .m (.inl i.castSucc) l0 else .s i false
  let t1 : Fin N → LV κ N h L := fun i => if hi : i.val < κ then .z ⟨i, hi⟩ false else .s i true
  let t2 : Fin N → LV κ N h L := fun i =>
    if hi : i.val < κ then .z ⟨i, hi⟩ true else .d i.castSucc false l0
  let f0 : Fin (κ + 1) → Bool → LV κ N h L := fun j e =>
    if hj : j.val < κ then .s ⟨j.val, by omega⟩ e else if e then .a (I 0) else .p
  let g : HV (κ + 1) N → LV κ N h L
    | .u i => .b (I i)
    | .f j e => f0 j e
    | .tri i r => if r = 0 then t0 i else if r = 1 then t1 i else t2 i
    | .y i => .m (.inl i.castSucc) l1
    | .z i => .d i.castSucc false l1
  have hT : ∀ i : Fin N, 0 < κ → InT κ i.castSucc i.castSucc := fun i h => by simpa [InT] using h
  have hgi : Function.Injective g := by
    rintro (i | ⟨j, e⟩ | ⟨i, r⟩ | i | i) (i' | ⟨j', e'⟩ | ⟨i', r'⟩ | i' | i') hx
    all_goals
      simp only [g, f0, t0, t1, t2] at hx
      (try split_ifs at hx) <;>
      first
        | (simp only [LV.b.injEq] at hx; rw [hI hx])
        | (simp [Fin.ext_iff, l0, l1] at hx ⊢; done)
        | (simp [Fin.ext_iff, l0, l1] at hx ⊢; omega)
        | (simp [Fin.ext_iff] at hx ⊢; exact ⟨by omega, by simp_all⟩)
  refine H_isContained g hgi ?_
  rintro (i | ⟨j, e⟩ | ⟨i, r⟩ | i | i) (i' | ⟨j', e'⟩ | ⟨i', r'⟩ | i' | i') hx <;>
    simp only [HRel] at hx
  · -- `U` and the edges `f`
    simp only [g, f0]
    split_ifs with h1 h2
    · exact hrel _ _ h1 (by simp)
    · exact (hc _ _).symm
    · exact hrel _ _ trivial (by simp)
  · exact hrel' _ _ trivial (by simp)
  · obtain ⟨rfl, hne⟩ := hx
    simp only [g, f0]
    split_ifs with h1 h2 h3 h3
    · exact hrel _ _ ⟨rfl, hne⟩ (by simpa using hne)
    · simp_all
    · exact hrel' _ _ trivial (by simp)
    · exact hrel _ _ trivial (by simp)
    · simp_all
  · -- the triangles
    obtain ⟨rfl, hne⟩ := hx
    have h01 : G.Adj (t0 i) (t1 i) := by
      simp only [t0, t1]
      split_ifs
      · exact hrel _ _ trivial (by simp)
      · exact hrel _ _ ⟨rfl, by simp⟩ (by simp)
    have h02 : G.Adj (t0 i) (t2 i) := by
      simp only [t0, t2]
      split_ifs
      · exact hrel _ _ trivial (by simp)
      · exact hrel _ _ (Or.inr rfl) (by simp)
    have h12 : G.Adj (t1 i) (t2 i) := by
      simp only [t1, t2]
      split_ifs
      · exact hrel _ _ ⟨rfl, by simp⟩ (by simp)
      · exact hrel _ _ (Or.inl (hT i hκ1)) (by simp)
    fin_cases r <;> fin_cases r' <;>
      first
        | exact (hne rfl).elim
        | exact h01
        | exact h02
        | exact h12
        | exact h01.symm
        | exact h02.symm
        | exact h12.symm
  · subst hx
    exact hrel _ _ trivial (by simp)
  · -- the edge from the path to the triangle
    obtain ⟨rfl, rfl⟩ := hx
    simp only [g, t0, ite_true]
    split_ifs
    · exact hrel' _ _ trivial (by simp)
    · exact hrel' _ _ (Or.inr rfl) (by simp)

/-- The density of the lower-bound graphs: no `α < (N+κ+1)/(3N+κ+3)` has a template. -/
theorem not_isTemplate {κ N : ℕ} (hκ1 : 1 ≤ κ) (hκ : κ ≤ N) {α : ℝ}
    (hα : α < (N + κ + 1 : ℝ) / (3 * N + κ + 3)) {m : ℕ} (F : SimpleGraph (Fin m)) :
    ¬ IsTemplate (H (κ + 1) N) α F := by
  classical
  intro hF
  set t := 2 * N + 2 * (κ + 1) + 1 with ht
  set h := t * (m * m) with hh
  set c : ℕ := 2 * h + 2 * N + 2 * κ + 1 with hc
  have hD : (0 : ℝ) < 3 * N + κ + 3 := by positivity
  rw [lt_div_iff₀ hD] at hα
  obtain ⟨L0, hL0⟩ := exists_nat_ge (|α| * c / ((N + κ + 1) - α * (3 * N + κ + 3)))
  set L := L0 + 2 with hL
  have hgap : (0 : ℝ) < (N + κ + 1) - α * (3 * N + κ + 3) := by linarith
  have hL1 : |α| * c ≤ ((N + κ + 1) - α * (3 * N + κ + 3)) * L := by
    rw [div_le_iff₀ hgap] at hL0
    have : (L : ℝ) = L0 + 2 := by simp [hL]
    rw [this]; nlinarith
  obtain ⟨G, hle, hG⟩ := Finite.exists_le_maximal
    (p := fun G : SimpleGraph (LV κ N h L) => (H (κ + 1) N).Free G) (LG_free (L := L) hκ1 hκ)
  have hcard := card_LV_le κ N h L
  have hmin : (N + 1 + κ) * L ≤ G.minDegree := by
    have : Nonempty (LV κ N h L) := ⟨.p⟩
    refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v => ?_
    exact (le_degree hκ v).trans (SimpleGraph.degree_le_of_le hle)
  have hcard' : (Fintype.card (LV κ N h L) : ℝ) ≤ (3 * N + κ + 3) * L + c := by
    exact_mod_cast hcard
  have hmin' : ((N + 1 + κ) * L : ℝ) ≤ G.minDegree := by exact_mod_cast hmin
  obtain ⟨φ, hφ⟩ := hF.apply G hG (by
    rcases le_or_gt α 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    · rw [abs_of_pos h0] at hL1
      nlinarith)
  have : Nonempty (Fin m × Fin m) := ⟨(φ .p, φ .p)⟩
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := t)
    (fun i : Fin h => (φ (.a i), φ (.b i))) (by simp [hh, mul_comm])
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hy
  let I : Fin t → Fin h := fun i => T.orderEmbOfFin hTc i
  have hI : ∀ i, φ (.a (I i)) = y.1 ∧ φ (.b (I i)) = y.2 := by
    intro i
    have := hT (T.orderEmbOfFin_mem hTc i)
    simpa [Prod.ext_iff] using this
  refine hG.1 (contains_of_complete hκ1 hκ (by omega) G hle I (T.orderEmbOfFin hTc).injective ?_)
  intro i j
  have hab : G.Adj (.a (I i)) (.b (I i)) := hle (LG_adj.2 ⟨by simp, Or.inl rfl⟩)
  rw [hφ, (hI i).1, (hI i).2] at hab
  rw [hφ, (hI i).1, (hI j).2]
  exact hab

end BlowupThresholdInterval
