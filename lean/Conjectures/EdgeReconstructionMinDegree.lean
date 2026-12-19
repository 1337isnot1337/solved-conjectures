import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Minimum degrees and four-vertex paths in edge reconstruction

Lean formalization of the written partial results in
`results/edge-reconstruction/README.md` on Harary's edge reconstruction conjecture.
-/

namespace EdgeReconstructionMinDegree

open SimpleGraph Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Elementary edge surgery -/

/-- Add the edge `uv` (no effect if `u = v`). -/
def addE (X : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := X.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  symm := by
    constructor
    intro x y h
    rcases h with h | ⟨hne, h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, by tauto⟩
  loopless := by
    constructor
    intro x h
    rcases h with h | ⟨hne, _⟩
    · exact X.loopless.irrefl x h
    · exact hne rfl

/-- Delete the edge `uv`. -/
def delE (X : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := X.Adj x y ∧ ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, by tauto⟩
  loopless := by
    constructor
    intro x h
    exact X.loopless.irrefl x h.1

@[simp] lemma addE_adj (X : SimpleGraph V) (u v x y : V) :
    (addE X u v).Adj x y ↔ X.Adj x y ∨ (x ≠ y ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :=
  Iff.rfl

@[simp] lemma delE_adj (X : SimpleGraph V) (u v x y : V) :
    (delE X u v).Adj x y ↔ X.Adj x y ∧ ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u)) :=
  Iff.rfl

lemma addE_delE {X : SimpleGraph V} {u v : V} (h : X.Adj u v) : addE (delE X u v) u v = X := by
  ext x y
  simp only [addE_adj, delE_adj]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact h1
    · exact h
    · exact h.symm
  · intro hxy
    by_cases hc : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · exact Or.inr ⟨hxy.ne, hc⟩
    · exact Or.inl ⟨hxy, hc⟩

lemma addE_comm (X : SimpleGraph V) (u v : V) : addE X u v = addE X v u := by
  ext x y; simp only [addE_adj]; tauto

lemma addE_addE_comm (X : SimpleGraph V) (a b c e : V) :
    addE (addE X a b) c e = addE (addE X c e) a b := by
  ext x y; simp only [addE_adj]; tauto

lemma delE_not_adj (X : SimpleGraph V) (u v : V) : ¬ (delE X u v).Adj u v := by
  simp

/-! ## Degrees -/

/-- Degree, as the number of neighbours. -/
noncomputable def dg (X : SimpleGraph V) (w : V) : ℕ := (univ.filter (fun y => X.Adj w y)).card

lemma dg_eq_degree (X : SimpleGraph V) (w : V) : dg X w = X.degree w := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  unfold dg
  congr 1

lemma dg_addE (X : SimpleGraph V) {u v : V} (huv : u ≠ v) (hn : ¬ X.Adj u v) (w : V) :
    dg (addE X u v) w = dg X w + if (w = u ∨ w = v) then 1 else 0 := by
  unfold dg
  by_cases hwu : w = u
  · subst hwu
    have : univ.filter (fun y => (addE X w v).Adj w y) = insert v (univ.filter (fun y => X.Adj w y)) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, addE_adj]
      constructor <;> intro h <;> aesop
    rw [this, card_insert_of_notMem (by simpa using hn)]
    simp
  · by_cases hwv : w = v
    · subst hwv
      have : univ.filter (fun y => (addE X u w).Adj w y) = insert u (univ.filter (fun y => X.Adj w y)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, addE_adj]
        constructor <;> intro h <;> aesop
      rw [this, card_insert_of_notMem (by simpa using fun h => hn h.symm)]
      simp
    · have : univ.filter (fun y => (addE X u v).Adj w y) = univ.filter (fun y => X.Adj w y) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, addE_adj]
        constructor
        · rintro (h | ⟨_, (⟨h1, _⟩ | ⟨h1, _⟩)⟩)
          · exact h
          · exact absurd h1 hwu
          · exact absurd h1 hwv
        · intro h; exact Or.inl h
      rw [this]
      simp [hwu, hwv]

lemma dg_delE (X : SimpleGraph V) {u v : V} (h : X.Adj u v) (w : V) :
    dg X w = dg (delE X u v) w + if (w = u ∨ w = v) then 1 else 0 := by
  conv_lhs => rw [← addE_delE h]
  exact dg_addE _ h.ne (delE_not_adj X u v) w

lemma dg_iso {X A : SimpleGraph V} (φ : X ≃g A) (w : V) : dg A (φ w) = dg X w := by
  unfold dg
  symm
  refine card_equiv φ.toEquiv ?_
  intro y
  simp only [mem_filter, mem_univ, true_and]
  exact φ.map_adj_iff.symm

/-- Number of vertices of degree `k`. -/
noncomputable def hist (X : SimpleGraph V) (k : ℕ) : ℕ := (univ.filter (fun w => dg X w = k)).card

lemma hist_iso {X A : SimpleGraph V} (φ : X ≃g A) (k : ℕ) : hist A k = hist X k := by
  unfold hist
  symm
  refine card_equiv φ.toEquiv ?_
  intro y
  simp only [mem_filter, mem_univ, true_and]
  rw [show φ.toEquiv y = φ y from rfl, dg_iso]

end Basic

/-! ## Edge decks -/

section Deck

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Isomorphism of graphs on a common vertex type, as a setoid. -/
def isoSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r A B := Nonempty (A ≃g B)
  iseqv := ⟨fun _ => ⟨RelIso.refl _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- Isomorphism classes of simple graphs on `V`. -/
def IsoClass (V : Type*) : Type _ := Quotient (isoSetoid V)

/-- The isomorphism class of a graph. -/
def cls (A : SimpleGraph V) : IsoClass V := Quotient.mk (isoSetoid V) A

/-- The **edge deck** of `G`: the multiset of isomorphism classes of the cards `G - e`,
one for each edge `e` of `G`.  Every card keeps all vertices of `G`. -/
noncomputable def edgeDeck (G : SimpleGraph V) : Multiset (IsoClass V) :=
  G.edgeFinset.val.map (fun e => cls (G.deleteEdges {e}))

lemma card_edgeDeck (G : SimpleGraph V) : Multiset.card (edgeDeck G) = G.edgeFinset.card := by
  simp [edgeDeck]

lemma sum_map_edgeDeck {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) (Ψ : IsoClass V → M) :
    ((edgeDeck G).map Ψ).sum = ∑ e ∈ G.edgeFinset, Ψ (cls (G.deleteEdges {e})) := by
  unfold edgeDeck
  rw [Multiset.map_map]
  rfl

lemma delE_eq_deleteEdges (A : SimpleGraph V) (x y : V) : delE A x y = A.deleteEdges {s(x, y)} := by
  ext a b
  simp [deleteEdges_adj]

/-- Ordered non-adjacent pairs of distinct vertices. -/
noncomputable def NE (C : SimpleGraph V) : Finset (V × V) :=
  univ.filter (fun p => p.1 ≠ p.2 ∧ ¬ C.Adj p.1 p.2)

/-- Ordered adjacent pairs. -/
noncomputable def OE (A : SimpleGraph V) : Finset (V × V) :=
  univ.filter (fun q => A.Adj q.1 q.2)

lemma sum_OE_eq_two_mul {M : Type*} [AddCommMonoid M] (A : SimpleGraph V) (g : Sym2 V → M) :
    ∑ q ∈ OE A, g s(q.1, q.2) = 2 • ∑ e ∈ A.edgeFinset, g e := by
  rw [← sum_fiberwise_of_maps_to (s := OE A) (t := A.edgeFinset) (g := fun q => s(q.1, q.2))]
  · rw [smul_sum]
    refine sum_congr rfl (fun e he => ?_)
    rw [sum_congr rfl (fun q hq => by rw [(mem_filter.1 hq).2])]
    rw [sum_const]
    congr 1
    induction e using Sym2.ind with
    | h x y =>
      have hxy : A.Adj x y := by simpa using he
      have : (OE A).filter (fun q => s(q.1, q.2) = s(x, y)) = {(x, y), (y, x)} := by
        ext ⟨a, b⟩
        simp only [OE, mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [this, card_pair]
      intro h
      simp only [Prod.mk.injEq] at h
      exact hxy.ne h.1
  · intro q hq
    simp only [OE, mem_filter, mem_univ, true_and] at hq
    simpa using hq

end Deck

/-! ## Counting isomorphisms with permutations -/

section Iso

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `σ` maps `X` isomorphically onto `A`. -/
def IsIsoPerm (X A : SimpleGraph V) (σ : Equiv.Perm V) : Prop :=
  ∀ x y, X.Adj x y ↔ A.Adj (σ x) (σ y)

/-- Number of isomorphisms from `X` onto `A`. -/
noncomputable def isoC (X A : SimpleGraph V) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm V => IsIsoPerm X A σ)).card

/-- The order of the automorphism group of `A`. -/
noncomputable def autC (A : SimpleGraph V) : ℕ := isoC A A

/-- `X` is isomorphic to `A`. -/
def ty (X A : SimpleGraph V) : Prop := Nonempty (X ≃g A)

/-- An isomorphism given by a permutation. -/
def isoOfPerm {X A : SimpleGraph V} (σ : Equiv.Perm V) (h : IsIsoPerm X A σ) : X ≃g A :=
  ⟨σ, fun {a b} => (h a b).symm⟩

lemma isIsoPerm_of_iso {X A : SimpleGraph V} (φ : X ≃g A) : IsIsoPerm X A φ.toEquiv :=
  fun _ _ => φ.map_adj_iff.symm

lemma autC_pos (A : SimpleGraph V) : 0 < autC A :=
  card_pos.mpr ⟨1, by rw [mem_filter]; exact ⟨mem_univ _, fun _ _ => Iff.rfl⟩⟩

lemma isoC_of_iso {X A : SimpleGraph V} (φ : X ≃g A) : isoC X A = autC A := by
  unfold autC isoC
  symm
  refine card_equiv (Equiv.mulRight φ.toEquiv) ?_
  intro τ
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply,
    IsIsoPerm]
  constructor
  · intro h x y
    rw [← h]
    exact φ.map_adj_iff.symm
  · intro h a b
    have h1 := h (φ.symm a) (φ.symm b)
    have e1 : φ.toEquiv (φ.symm a) = a := φ.apply_symm_apply a
    have e2 : φ.toEquiv (φ.symm b) = b := φ.apply_symm_apply b
    rw [e1, e2] at h1
    rw [← h1]
    have := (φ.symm).map_adj_iff (v := a) (w := b)
    exact this.symm

lemma isoC_of_not {X A : SimpleGraph V} (h : ¬ ty X A) : isoC X A = 0 := by
  unfold isoC
  rw [card_eq_zero, filter_eq_empty_iff]
  intro σ _ hσ
  exact h ⟨isoOfPerm σ hσ⟩

lemma isoC_eq (X A : SimpleGraph V) : isoC X A = if ty X A then autC A else 0 := by
  split_ifs with h
  · exact isoC_of_iso h.some
  · exact isoC_of_not h

lemma isoC_congr_right (C : SimpleGraph V) {B B' : SimpleGraph V} (ψ : B ≃g B') :
    isoC C B = isoC C B' := by
  unfold isoC
  refine card_equiv (Equiv.mulLeft ψ.toEquiv) ?_
  intro σ
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply,
    IsIsoPerm]
  refine forall_congr' (fun x => forall_congr' (fun y => ?_))
  have : B.Adj (σ x) (σ y) ↔ B'.Adj (ψ (σ x)) (ψ (σ y)) := ψ.map_adj_iff.symm
  rw [this]
  rfl

lemma key_iff (C A : SimpleGraph V) (σ : Equiv.Perm V) (u v : V) :
    ((u ≠ v ∧ ¬ C.Adj u v) ∧ IsIsoPerm (addE C u v) A σ) ↔
      (A.Adj (σ u) (σ v) ∧ IsIsoPerm C (delE A (σ u) (σ v)) σ) := by
  constructor
  · rintro ⟨⟨huv, hn⟩, h⟩
    refine ⟨(h u v).1 (Or.inr ⟨huv, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩
    intro x y
    simp only [delE_adj, σ.injective.eq_iff]
    rw [← h x y]
    simp only [addE_adj]
    constructor
    · intro hc
      refine ⟨Or.inl hc, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hn hc
      · exact hn hc.symm
    · rintro ⟨(hc | ⟨_, hc⟩), hne⟩
      · exact hc
      · exact absurd hc hne
  · rintro ⟨hA, h⟩
    have huv : u ≠ v := by
      intro e; rw [e] at hA; exact hA.ne rfl
    refine ⟨⟨huv, fun hc => ?_⟩, ?_⟩
    · have := (h u v).1 hc
      simp at this
    · intro x y
      simp only [addE_adj]
      rw [h x y]
      simp only [delE_adj, σ.injective.eq_iff]
      constructor
      · rintro (⟨ha, _⟩ | ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
        · exact ha
        · exact hA
        · exact hA.symm
      · intro ha
        by_cases hc : (x = u ∧ y = v ∨ x = v ∧ y = u)
        · refine Or.inr ⟨fun hxy => ha.ne (by rw [hxy]), hc⟩
        · exact Or.inl ⟨ha, hc⟩

/-- Double counting of pairs (non-edge of the card, isomorphism). -/
lemma count_swap (C A : SimpleGraph V) :
    ∑ p ∈ NE C, isoC (addE C p.1 p.2) A = ∑ q ∈ OE A, isoC C (delE A q.1 q.2) := by
  unfold isoC
  simp only [card_filter]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl (fun σ _ => ?_)
  rw [← card_filter, ← card_filter]
  unfold NE OE
  rw [filter_filter, filter_filter]
  refine card_equiv (σ.prodCongr σ) ?_
  intro p
  simp only [mem_filter, mem_univ, true_and, Equiv.prodCongr_apply, Prod.map]
  exact key_iff C A σ p.1 p.2

/-- **Signed card identity.**  If `G` and `H` have the same edge deck then, for every labelled
graph `C`, the numbers of labelled completions `C + uv` isomorphic to `G` and to `H`, weighted by
the automorphism group orders, agree. -/
theorem completion_balance {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H)
    (C : SimpleGraph V) :
    ∑ p ∈ NE C, isoC (addE C p.1 p.2) G = ∑ p ∈ NE C, isoC (addE C p.1 p.2) H := by
  rw [count_swap, count_swap]
  let Ψ : IsoClass V → ℕ := Quotient.lift (isoC C) (fun _ _ ⟨ψ⟩ => isoC_congr_right C ψ)
  have key : ∀ A : SimpleGraph V,
      ∑ q ∈ OE A, isoC C (delE A q.1 q.2) = 2 • ((edgeDeck A).map Ψ).sum := by
    intro A
    rw [sum_map_edgeDeck]
    rw [← sum_OE_eq_two_mul A (fun e => Ψ (cls (A.deleteEdges {e})))]
    refine sum_congr rfl (fun q _ => ?_)
    rw [delE_eq_deleteEdges]
    rfl
  rw [key, key, hdeck]

end Iso

/-! ## Reconstructing the degree histogram (Kelly-type counting) -/

section Kelly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of `j`-edge stars, `∑_v binom(deg v, j)`. -/
noncomputable def S (j : ℕ) (X : SimpleGraph V) : ℕ := ∑ v, (dg X v).choose j

lemma S_iso (j : ℕ) {X A : SimpleGraph V} (φ : X ≃g A) : S j X = S j A := by
  unfold S
  refine Fintype.sum_equiv φ.toEquiv _ _ (fun v => ?_)
  rw [show φ.toEquiv v = φ v from rfl, dg_iso]

lemma card_incident (A : SimpleGraph V) (v : V) :
    (A.edgeFinset.filter (fun e => v ∈ e)).card = dg A v := by
  unfold dg
  symm
  refine card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    simp [hw]
  · intro a _ b _ h
    exact Sym2.congr_right.mp h
  · intro e he
    simp only [mem_filter, mem_edgeFinset] at he
    obtain ⟨he, hv⟩ := he
    induction e using Sym2.ind with
    | h x y =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨y, by simpa using he, rfl⟩
      · exact ⟨x, by simpa using he.symm, Sym2.eq_swap⟩

lemma dg_le_card (A : SimpleGraph V) (v : V) : dg A v ≤ A.edgeFinset.card := by
  rw [← card_incident]; exact card_filter_le _ _

lemma dg_deleteEdges (A : SimpleGraph V) {e : Sym2 V} (he : e ∈ A.edgeFinset) (v : V) :
    dg (A.deleteEdges {e}) v + (if v ∈ e then 1 else 0) = dg A v := by
  induction e using Sym2.ind with
  | h x y =>
    have hxy : A.Adj x y := by simpa using he
    rw [← delE_eq_deleteEdges, dg_delE A hxy v]
    simp [Sym2.mem_iff]

lemma choose_identity (m k j : ℕ) (hk : k ≤ m) :
    k * (k - 1).choose j + (m - k) * k.choose j = (m - j) * k.choose j := by
  have h1 : k * (k - 1).choose j = k.choose j * (k - j) := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rw [mul_comm]
      exact Nat.choose_mul_succ_eq k j
  rw [h1]
  by_cases hj : j ≤ k
  · have : (k - j) + (m - k) = m - j := by omega
    rw [← this]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma kelly_sum (A : SimpleGraph V) (j : ℕ) :
    ∑ e ∈ A.edgeFinset, S j (A.deleteEdges {e}) = (A.edgeFinset.card - j) * S j A := by
  unfold S
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun v _ => ?_)
  have h1 : ∀ e ∈ A.edgeFinset, (dg (A.deleteEdges {e}) v).choose j =
      if v ∈ e then (dg A v - 1).choose j else (dg A v).choose j := by
    intro e he
    have := dg_deleteEdges A he v
    split_ifs at this ⊢
    · congr 1; omega
    · congr 1
  rw [sum_congr rfl h1, sum_ite, sum_const, sum_const, card_incident, smul_eq_mul, smul_eq_mul]
  have h2 := card_filter_add_card_filter_not (s := A.edgeFinset) (fun e => v ∈ e)
  rw [card_incident] at h2
  have h3 : (A.edgeFinset.filter (fun e => ¬ v ∈ e)).card = A.edgeFinset.card - dg A v := by
    omega
  rw [h3]
  exact choose_identity _ _ _ (dg_le_card A v)

lemma S_eq_sum_hist (X : SimpleGraph V) (m j : ℕ) (hm : ∀ v, dg X v ≤ m) :
    S j X = ∑ k ∈ range (m + 1), hist X k * k.choose j := by
  unfold S hist
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (m + 1)) (g := fun v => dg X v)]
  · refine sum_congr rfl (fun k _ => ?_)
    rw [sum_congr rfl (fun v hv => by rw [(mem_filter.1 hv).2]), sum_const, smul_eq_mul]
  · intro v _
    simpa [Nat.lt_succ_iff] using hm v

lemma sum_dg (X : SimpleGraph V) : ∑ v, dg X v = 2 * X.edgeFinset.card := by
  simp only [dg_eq_degree]
  exact sum_degrees_eq_twice_card_edges X

lemma hist_eq_zero_of_gt (X : SimpleGraph V) {k : ℕ} (hk : X.edgeFinset.card < k) : hist X k = 0 := by
  unfold hist
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _ hv
  have := dg_le_card X v
  omega

lemma hist_top_le_one (X : SimpleGraph V) (hm : 2 ≤ X.edgeFinset.card) :
    hist X X.edgeFinset.card ≤ 1 := by
  unfold hist
  rw [card_le_one]
  intro v hv w hw
  simp only [mem_filter, mem_univ, true_and] at hv hw
  by_contra hvw
  have hall : ∀ x, dg X x = X.edgeFinset.card → ∀ e ∈ X.edgeFinset, x ∈ e := by
    intro x hx
    have hsub : X.edgeFinset.filter (fun e => x ∈ e) ⊆ X.edgeFinset := filter_subset _ _
    have heq := eq_of_subset_of_card_le hsub (by rw [card_incident, hx])
    intro e he
    rw [← heq] at he
    exact (mem_filter.1 he).2
  have hsub : X.edgeFinset ⊆ {s(v, w)} := by
    intro e he
    rw [mem_singleton]
    exact (Sym2.mem_and_mem_iff hvw).mp ⟨hall v hv e he, hall w hw e he⟩
  have := card_le_card hsub
  rw [card_singleton] at this
  omega

end Kelly


section Hist

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_eq_of_deck {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H) :
    H.edgeFinset.card = G.edgeFinset.card := by
  rw [← card_edgeDeck, ← card_edgeDeck, hdeck]

lemma deck_S {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H) (j : ℕ) :
    (G.edgeFinset.card - j) * S j G = (G.edgeFinset.card - j) * S j H := by
  let Ψ : IsoClass V → ℕ := Quotient.lift (S j) (fun _ _ ⟨φ⟩ => S_iso j φ)
  have key : ∀ A : SimpleGraph V,
      (A.edgeFinset.card - j) * S j A = ((edgeDeck A).map Ψ).sum := by
    intro A
    rw [sum_map_edgeDeck, ← kelly_sum]
    rfl
  have h := key H
  rw [card_eq_of_deck hdeck] at h
  rw [key G, h, hdeck]

lemma deck_S_lt {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H) {j : ℕ}
    (hj : j < G.edgeFinset.card) : S j G = S j H := by
  have := deck_S hdeck j
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

lemma top_transfer {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H)
    (h4 : 4 ≤ G.edgeFinset.card) (hG : 0 < hist G G.edgeFinset.card) :
    0 < hist H G.edgeFinset.card := by
  set m := G.edgeFinset.card with hm
  have hmH : H.edgeFinset.card = m := card_eq_of_deck hdeck
  by_contra hcon
  have h0 : hist H m = 0 := by omega
  have hS := deck_S_lt hdeck (j := m - 1) (by omega)
  -- lower bound for G
  obtain ⟨v, hv⟩ : ∃ v, dg G v = m := by
    unfold hist at hG
    obtain ⟨v, hv⟩ := card_pos.mp hG
    exact ⟨v, by simpa using hv⟩
  have hGS : m ≤ S (m - 1) G := by
    unfold S
    have : (dg G v).choose (m - 1) = m := by
      rw [hv, Nat.choose_symm (by omega : 1 ≤ m), Nat.choose_one_right]
    calc m = (dg G v).choose (m - 1) := this.symm
      _ ≤ _ := single_le_sum (f := fun w => (dg G w).choose (m - 1)) (fun _ _ => Nat.zero_le _)
        (mem_univ v)
  -- upper bound for H
  have hHv : ∀ w, dg H w ≤ m - 1 := by
    intro w
    have h1 := dg_le_card H w
    have h2 : dg H w ≠ m := by
      intro h
      have : w ∈ univ.filter (fun x => dg H x = m) := by simp [h]
      unfold hist at h0
      rw [card_eq_zero] at h0
      rw [h0] at this
      simp at this
    omega
  have hle : ∀ w, (m - 1) * (dg H w).choose (m - 1) ≤ dg H w := by
    intro w
    rcases (hHv w).lt_or_eq with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [h, Nat.choose_self]; simp
  have hsum : (m - 1) * S (m - 1) H ≤ 2 * m := by
    unfold S
    rw [mul_sum]
    calc ∑ w, (m - 1) * (dg H w).choose (m - 1) ≤ ∑ w, dg H w := sum_le_sum (fun w _ => hle w)
      _ = 2 * H.edgeFinset.card := sum_dg H
      _ = 2 * m := by rw [hmH]
  rw [← hS] at hsum
  have : (m - 1) * m ≤ (m - 1) * S (m - 1) G := Nat.mul_le_mul_left _ hGS
  have h3 : (m - 1) * m ≤ 2 * m := le_trans this hsum
  have h5 : m - 1 ≤ 2 := Nat.le_of_mul_le_mul_right h3 (by omega)
  omega

lemma eq_of_sum_eq_of_ne {s : Finset ℕ} {f g : ℕ → ℕ} {a : ℕ} (ha : a ∈ s)
    (hsum : ∑ x ∈ s, f x = ∑ x ∈ s, g x) (hne : ∀ x ∈ s, x ≠ a → f x = g x) : f a = g a := by
  have h1 := add_sum_erase s f ha
  have h2 := add_sum_erase s g ha
  have h3 : ∑ x ∈ s.erase a, f x = ∑ x ∈ s.erase a, g x :=
    sum_congr rfl (fun x hx => hne x (mem_of_mem_erase hx) (ne_of_mem_erase hx))
  omega

/-- **The degree histogram is edge-reconstructible** (for at least four edges). -/
theorem hist_eq_of_deck {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H)
    (h4 : 4 ≤ G.edgeFinset.card) (k : ℕ) : hist G k = hist H k := by
  obtain ⟨m, hm⟩ : ∃ m, G.edgeFinset.card = m := ⟨_, rfl⟩
  have hmH : H.edgeFinset.card = m := (card_eq_of_deck hdeck).trans hm
  have htop : hist G m = hist H m := by
    have a1 : hist G m ≤ 1 := by
      have := hist_top_le_one G (by omega); rwa [hm] at this
    have a2 : hist H m ≤ 1 := by
      have := hist_top_le_one H (by omega); rwa [hmH] at this
    have b1 : 0 < hist G m → 0 < hist H m := by
      have := top_transfer hdeck h4; rwa [hm] at this
    have b2 : 0 < hist H m → 0 < hist G m := by
      have := top_transfer hdeck.symm (by omega); rwa [hmH] at this
    omega
  have hGm : ∀ v, dg G v ≤ m := fun v => hm ▸ dg_le_card G v
  have hHm : ∀ v, dg H v ≤ m := fun v => hmH ▸ dg_le_card H v
  have main : ∀ i k, m ≤ k + i → hist G k = hist H k := by
    intro i
    induction i with
    | zero =>
      intro k hk
      rcases (show m = k ∨ m < k by omega) with h | h
      · rw [← h]; exact htop
      · rw [hist_eq_zero_of_gt G (by omega), hist_eq_zero_of_gt H (by omega)]
    | succ i ih =>
      intro k hk
      by_cases h : m ≤ k + i
      · exact ih k h
      · have hk' : k < m := by omega
        have hS := deck_S_lt hdeck (j := k) (by omega)
        rw [S_eq_sum_hist G m k hGm, S_eq_sum_hist H m k hHm] at hS
        have hkmem : k ∈ range (m + 1) := by rw [mem_range]; omega
        have := eq_of_sum_eq_of_ne (f := fun x => hist G x * x.choose k)
          (g := fun x => hist H x * x.choose k) (a := k) hkmem hS (by
            intro x _ hx
            rcases Nat.lt_or_gt_of_ne hx with hx | hx
            · simp [Nat.choose_eq_zero_of_lt hx]
            · rw [ih x (by omega)])
        simpa using this
  exact main m k (by omega)

end Hist

lemma ite1 {p : Prop} [Decidable p] (h : p) : (if p then (1 : ℕ) else 0) = 1 := by simp [h]
lemma ite0 {p : Prop} [Decidable p] (h : ¬ p) : (if p then (1 : ℕ) else 0) = 0 := by simp [h]

/-! ## The abstract setting of a hypothetical counterexample pair -/

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The consequences of `edgeDeck G = edgeDeck H`, `G ≇ H` (at least four edges, no isolated
vertices) that the arguments use, with `d` the common minimum degree.  All fields are
*proved* from the deck hypothesis in `setup_of_deck` below. -/
structure Setup (G H : SimpleGraph V) (d : ℕ) : Prop where
  noniso : ¬ ty G H
  hist_eq : ∀ k, hist G k = hist H k
  balance : ∀ C : SimpleGraph V,
    ∑ p ∈ NE C, isoC (addE C p.1 p.2) G = ∑ p ∈ NE C, isoC (addE C p.1 p.2) H
  dpos : 1 ≤ d
  mindeg : ∀ v, d ≤ dg G v

/-- `X` is a labelled copy of `G` or of `H`. -/
def inS (G H X : SimpleGraph V) : Prop := ty X G ∨ ty X H

/-- `Y` has the type opposite to that of `X`. -/
def opp (G H X Y : SimpleGraph V) : Prop := (ty X G → ty Y H) ∧ (ty X H → ty Y G)

variable {G H : SimpleGraph V} {d : ℕ}

lemma ty_trans {X Y Z : SimpleGraph V} (h1 : ty X Y) (h2 : ty Y Z) : ty X Z :=
  ⟨h1.some.trans h2.some⟩

lemma ty_symm {X Y : SimpleGraph V} (h : ty X Y) : ty Y X := ⟨h.some.symm⟩

lemma ty_refl (X : SimpleGraph V) : ty X X := ⟨RelIso.refl _⟩

lemma Setup.not_both (hs : Setup G H d) {X : SimpleGraph V} (h1 : ty X G) (h2 : ty X H) :
    False :=
  hs.noniso (ty_trans (ty_symm h1) h2)

lemma Setup.opp_self (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X)
    (h : opp G H X X) : False := by
  rcases hX with h1 | h1
  · exact hs.not_both h1 (h.1 h1)
  · exact hs.not_both (h.2 h1) h1

lemma inS_of_opp {X Y : SimpleGraph V} (hX : inS G H X) (h : opp G H X Y) : inS G H Y := by
  rcases hX with h1 | h1
  · exact Or.inr (h.1 h1)
  · exact Or.inl (h.2 h1)

lemma Setup.opp_triangle (hs : Setup G H d) {X Y Z : SimpleGraph V} (hX : inS G H X)
    (h1 : opp G H X Y) (h2 : opp G H X Z) (h3 : opp G H Y Z) : False := by
  rcases hX with hx | hx
  · exact hs.not_both (h3.2 (h1.1 hx)) (h2.1 hx)
  · exact hs.not_both (h2.2 hx) (h3.1 (h1.2 hx))

lemma Setup.hist_of_inS (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) (k : ℕ) :
    hist X k = hist G k := by
  rcases hX with h | h
  · exact (hist_iso h.some k).symm
  · rw [hs.hist_eq]; exact (hist_iso h.some k).symm

lemma Setup.mindeg_of_inS (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) (v : V) :
    d ≤ dg X v := by
  by_contra h
  push Not at h
  have h1 : 0 < hist X (dg X v) := card_pos.mpr ⟨v, by simp⟩
  rw [hs.hist_of_inS hX] at h1
  obtain ⟨w, hw⟩ := card_pos.mp h1
  have hw' := (mem_filter.1 hw).2
  have := hs.mindeg w
  omega

/-- Signed weight: `|Aut G|` on copies of `G`, `-|Aut H|` on copies of `H`, zero otherwise. -/
noncomputable def sgn (G H X : SimpleGraph V) : ℤ := (isoC X G : ℤ) - (isoC X H : ℤ)

lemma sgn_of_not {X : SimpleGraph V} (h : ¬ inS G H X) : sgn G H X = 0 := by
  unfold sgn inS at *
  push Not at h
  rw [isoC_of_not h.1, isoC_of_not h.2]
  simp

lemma Setup.sgn_of_G (hs : Setup G H d) {X : SimpleGraph V} (h : ty X G) :
    sgn G H X = autC G := by
  unfold sgn
  rw [isoC_of_iso h.some, isoC_of_not (fun h' => hs.not_both h h')]
  simp

lemma Setup.sgn_of_H (hs : Setup G H d) {X : SimpleGraph V} (h : ty X H) :
    sgn G H X = - autC H := by
  unfold sgn
  rw [isoC_of_iso h.some, isoC_of_not (fun h' => hs.not_both h' h)]
  simp

lemma Setup.sum_sgn (hs : Setup G H d) (C : SimpleGraph V) :
    ∑ p ∈ NE C, sgn G H (addE C p.1 p.2) = 0 := by
  unfold sgn
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hs.balance C, sub_self]

lemma mem_NE {C : SimpleGraph V} {u v : V} : (u, v) ∈ NE C ↔ u ≠ v ∧ ¬ C.Adj u v := by
  unfold NE; rw [mem_filter]; simp

/-- Every card has a completion of the opposite type. -/
lemma Setup.completion (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) {x y : V}
    (hxy : X.Adj x y) :
    ∃ u v, u ≠ v ∧ ¬ (delE X x y).Adj u v ∧ opp G H X (addE (delE X x y) u v) := by
  have hmem : (x, y) ∈ NE (delE X x y) := mem_NE.2 ⟨hxy.ne, delE_not_adj X x y⟩
  have hbal := hs.balance (delE X x y)
  have hCX : addE (delE X x y) x y = X := addE_delE hxy
  by_contra hno
  push Not at hno
  rcases hX with hG | hH
  · have hz : ∀ p ∈ NE (delE X x y), isoC (addE (delE X x y) p.1 p.2) H = 0 := by
      intro p hp
      apply isoC_of_not
      intro hty
      rw [mem_NE] at hp
      exact hno p.1 p.2 hp.1 hp.2 ⟨fun _ => hty, fun h => (hs.not_both hG h).elim⟩
    rw [sum_eq_zero hz] at hbal
    have := single_le_sum (f := fun p : V × V => isoC (addE (delE X x y) p.1 p.2) G)
      (fun _ _ => Nat.zero_le _) hmem
    simp only at this
    rw [hCX, isoC_of_iso hG.some] at this
    have := autC_pos G
    omega
  · have hz : ∀ p ∈ NE (delE X x y), isoC (addE (delE X x y) p.1 p.2) G = 0 := by
      intro p hp
      apply isoC_of_not
      intro hty
      rw [mem_NE] at hp
      exact hno p.1 p.2 hp.1 hp.2 ⟨fun h => (hs.not_both h hH).elim, fun _ => hty⟩
    rw [sum_eq_zero hz] at hbal
    have := single_le_sum (f := fun p : V × V => isoC (addE (delE X x y) p.1 p.2) H)
      (fun _ _ => Nat.zero_le _) hmem
    simp only at this
    rw [hCX, isoC_of_iso hH.some] at this
    have := autC_pos H
    omega

lemma dg_swap {X : SimpleGraph V} {x y u v : V} (hxy : X.Adj x y) (huv : u ≠ v)
    (hn : ¬ (delE X x y).Adj u v) (w : V) :
    dg (addE (delE X x y) u v) w + (if w = x ∨ w = y then 1 else 0) =
      dg X w + (if w = u ∨ w = v then 1 else 0) := by
  rw [dg_addE _ huv hn, dg_delE X hxy w]
  ring

lemma hist_addE (C : SimpleGraph V) {u v : V} (huv : u ≠ v) (hn : ¬ C.Adj u v) (k : ℕ) :
    hist (addE C u v) k + ((if dg C u = k then 1 else 0) + (if dg C v = k then 1 else 0)) =
      hist C k + ((if dg C u + 1 = k then 1 else 0) + (if dg C v + 1 = k then 1 else 0)) := by
  unfold hist
  rw [card_filter, card_filter]
  have e1 : ∀ (P : V → Prop) [DecidablePred P] (a : V),
      (if P a then 1 else 0) = ∑ w, if w = a then (if P w then 1 else 0) else 0 := by
    intro P _ a
    rw [sum_ite_eq']
    simp
  rw [e1 (fun w => dg C w = k) u, e1 (fun w => dg C w = k) v, e1 (fun w => dg C w + 1 = k) u,
    e1 (fun w => dg C w + 1 = k) v, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl (fun w _ => ?_)
  rw [dg_addE C huv hn w]
  by_cases h1 : w = u
  · subst h1
    simp [huv]
    split_ifs <;> omega
  · by_cases h2 : w = v
    · subst h2
      simp [h1]
      split_ifs <;> omega
    · simp [h1, h2]

lemma pair_eq {a b c e : ℕ}
    (h : ∀ k, (if a = k then 1 else 0) + (if b = k then 1 else 0) =
      (if c = k then 1 else 0) + (if e = k then 1 else 0)) :
    (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  have h1 := h a
  have h2 := h b
  rw [ite1 (rfl : a = a)] at h1
  rw [ite1 (rfl : b = b)] at h2
  split_ifs at h1 h2 <;> omega

/-- In a fixed labelled card the endpoint degrees of any completion inside the class are
determined as a multiset (consequence of the reconstructed degree histogram). -/
lemma Setup.card_deg (hs : Setup G H d) {C : SimpleGraph V} {x y u v : V} (hxy : x ≠ y)
    (hnxy : ¬ C.Adj x y) (huv : u ≠ v) (hnuv : ¬ C.Adj u v) (h1 : inS G H (addE C x y))
    (h2 : inS G H (addE C u v)) :
    (dg C u = dg C x ∧ dg C v = dg C y) ∨ (dg C u = dg C y ∧ dg C v = dg C x) := by
  have e : ∀ k, hist (addE C x y) k = hist (addE C u v) k := fun k => by
    rw [hs.hist_of_inS h1, hs.hist_of_inS h2]
  have E : ∀ k, (if dg C u = k then 1 else 0) + (if dg C v = k then 1 else 0) +
      ((if dg C x + 1 = k then 1 else 0) + (if dg C y + 1 = k then 1 else 0)) =
      (if dg C x = k then 1 else 0) + (if dg C y = k then 1 else 0) +
      ((if dg C u + 1 = k then 1 else 0) + (if dg C v + 1 = k then 1 else 0)) := by
    intro k
    have a := hist_addE C hxy hnxy k
    have b := hist_addE C huv hnuv k
    have c := e k
    omega
  have key : ∀ k, (if dg C u = k then 1 else 0) + (if dg C v = k then 1 else 0) =
      (if dg C x = k then 1 else 0) + (if dg C y = k then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      have := E 0
      simp only [Nat.add_one_ne_zero, ite_false] at this
      omega
    | succ k ih =>
      have := E (k + 1)
      simp only [Nat.add_right_cancel_iff] at this
      omega
  exact pair_eq key

/-- Completion of a card obtained by deleting an edge at a minimum-degree vertex `x`: the new
edge joins `x` to a vertex other than `y`. -/
lemma Setup.completion_low (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) {x y : V}
    (hxy : X.Adj x y) (hx : dg X x = d) :
    ∃ w, x ≠ w ∧ w ≠ y ∧ ¬ (delE X x y).Adj x w ∧ opp G H X (addE (delE X x y) x w) := by
  obtain ⟨u, v, huv, hn, hopp⟩ := hs.completion hX hxy
  have hY := inS_of_opp hX hopp
  have ex := dg_swap hxy huv hn x
  have mx := hs.mindeg_of_inS hY x
  have hxuv : x = u ∨ x = v := by
    by_contra h
    rw [ite1 (Or.inl rfl), ite0 h] at ex
    omega
  obtain ⟨w, hxw, hwn, hopp'⟩ : ∃ w, x ≠ w ∧ ¬ (delE X x y).Adj x w ∧
      opp G H X (addE (delE X x y) x w) := by
    rcases hxuv with rfl | rfl
    · exact ⟨v, huv, hn, hopp⟩
    · exact ⟨u, huv.symm, fun h => hn h.symm, by rwa [addE_comm]⟩
  refine ⟨w, hxw, ?_, hwn, hopp'⟩
  rintro rfl
  rw [addE_delE hxy] at hopp'
  exact hs.opp_self hX hopp'

/-- **Part 1, independence.** The minimum-degree vertices are independent. -/
lemma Setup.low_indep (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) {x y : V}
    (hxy : X.Adj x y) (hx : dg X x = d) (hy : dg X y = d) : False := by
  obtain ⟨w, hxw, hwy, hn, hopp⟩ := hs.completion_low hX hxy hx
  have hY := inS_of_opp hX hopp
  have ey := dg_swap hxy hxw hn y
  have my := hs.mindeg_of_inS hY y
  have hne : y ≠ x := hxy.ne.symm
  rw [ite1 (Or.inr rfl), ite0 (by tauto)] at ey
  omega

end Core

section Layers

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {d : ℕ}

/-- Number of minimum-degree neighbours of `y` in `X` (with `d` the minimum degree). -/
noncomputable def lowCnt (X : SimpleGraph V) (d : ℕ) (y : V) : ℕ :=
  (univ.filter (fun z => X.Adj y z ∧ dg X z = d)).card

lemma Setup.core1 (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) {x y z : V}
    (hyx : X.Adj y x) (hyz : X.Adj y z) (hxz : x ≠ z) (hy : dg X y = d + 1) (hx : dg X x = d)
    (hz : dg X z = d) :
    ¬ X.Adj x z ∧ opp G H X (addE (delE X x y) x z) := by
  have hxy : X.Adj x y := hyx.symm
  have hnxz : ¬ X.Adj x z := fun h => hs.low_indep hX h hx hz
  refine ⟨hnxz, ?_⟩
  obtain ⟨w, hxw, hwy, hn, hopp⟩ := hs.completion_low hX hxy hx
  by_cases hwz : w = z
  · rw [← hwz]; exact hopp
  · exfalso
    have hY := inS_of_opp hX hopp
    have hyx' : y ≠ x := hyx.ne
    have hyz' : y ≠ z := hyz.ne
    have ey := dg_swap hxy hxw hn y
    rw [ite1 (Or.inr rfl), ite0 (by tauto)] at ey
    have ez := dg_swap hxy hxw hn z
    rw [ite0 (by tauto), ite0 (by tauto)] at ez
    have hadj : (addE (delE X x y) x w).Adj y z := by
      simp only [addE_adj, delE_adj]
      left
      refine ⟨hyz, ?_⟩
      tauto
    exact hs.low_indep hY hadj (by omega) (by omega)

/-- **Part 1, case `t = 1`.** A vertex of degree `d + 1` has at most one neighbour of degree
`d`. -/
lemma Setup.low_nbrs_one (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) {x y z : V}
    (hyx : X.Adj y x) (hyz : X.Adj y z) (hxz : x ≠ z) (hy : dg X y = d + 1) (hx : dg X x = d)
    (hz : dg X z = d) : False := by
  obtain ⟨hnxz, h1⟩ := hs.core1 hX hyx hyz hxz hy hx hz
  obtain ⟨-, h2⟩ := hs.core1 hX hyz hyx hxz.symm hy hz hx
  have hY1 := inS_of_opp hX h1
  have hxy : X.Adj x y := hyx.symm
  have hyx' : y ≠ x := hyx.ne
  have hyz' : y ≠ z := hyz.ne
  have hn : ¬ (delE X x y).Adj x z := fun h => hnxz h.1
  have ez := dg_swap hxy hxz hn z
  rw [ite0 (by tauto), ite1 (Or.inr rfl)] at ez
  have ey := dg_swap hxy hxz hn y
  rw [ite1 (Or.inr rfl), ite0 (by tauto)] at ey
  have ex := dg_swap hxy hxz hn x
  rw [ite1 (Or.inl rfl), ite1 (Or.inl rfl)] at ex
  have hzy : (addE (delE X x y) x z).Adj z y := by
    simp only [addE_adj, delE_adj]
    left
    exact ⟨hyz.symm, by tauto⟩
  have hzx : (addE (delE X x y) x z).Adj z x := by
    simp only [addE_adj, delE_adj]
    right
    exact ⟨hxz.symm, by tauto⟩
  obtain ⟨-, h3⟩ := hs.core1 hY1 hzy hzx hyx' (by omega) (by omega) (by omega)
  have heq : addE (delE (addE (delE X x y) x z) y z) y x = addE (delE X z y) z x := by
    ext a b
    simp only [addE_adj, delE_adj]
    constructor
    · rintro (⟨(⟨h, h'⟩ | ⟨h, h'⟩), h''⟩ | ⟨h, h'⟩)
      · left; exact ⟨h, by tauto⟩
      · right; exact ⟨h, by tauto⟩
      · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; exact ⟨hxy.symm, by tauto⟩
        · left; exact ⟨hxy, by tauto⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · by_cases hc : (a = x ∧ b = y ∨ a = y ∧ b = x)
        · right; exact ⟨h.ne, by tauto⟩
        · left; refine ⟨Or.inl ⟨h, hc⟩, by tauto⟩
      · left; refine ⟨Or.inr ⟨h, by tauto⟩, ?_⟩
        intro hc
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hyz' (h1.symm.trans h3)
        · exact hyx' (h1.symm.trans h3)
        · exact hyx' (h2.symm.trans h4)
        · exact hyz' (h2.symm.trans h4)
  rw [heq] at h3
  exact hs.opp_triangle hX h1 h2 h3

/-- **Part 1.** In both types, a vertex of degree `d + t` (`t ≥ 1`) has at most `t`
neighbours of minimum degree `d`. -/
lemma Setup.low_nbrs (hs : Setup G H d) : ∀ t, 1 ≤ t → ∀ X : SimpleGraph V, inS G H X →
    ∀ y, dg X y = d + t → lowCnt X d y ≤ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro X hX y hy
    by_contra h
    obtain ⟨x, hx, z, hz, hxz⟩ := one_lt_card.mp (by omega : 1 < lowCnt X d y)
    simp only [mem_filter, mem_univ, true_and] at hx hz
    exact hs.low_nbrs_one hX hx.1 hz.1 hxz hy hx.2 hz.2
  | succ t ht ih =>
    intro X hX y hy
    by_contra h
    obtain ⟨x, hx⟩ := card_pos.mp (by unfold lowCnt at h; omega :
      0 < (univ.filter (fun z => X.Adj y z ∧ dg X z = d)).card)
    simp only [mem_filter, mem_univ, true_and] at hx
    have hxy : X.Adj x y := hx.1.symm
    have hyx' : y ≠ x := hx.1.ne
    obtain ⟨w, hxw, hwy, hn, hopp⟩ := hs.completion_low hX hxy hx.2
    have hY := inS_of_opp hX hopp
    have hcd := hs.card_deg (C := delE X x y) hxy.ne (delE_not_adj X x y) hxw hn
      (by rw [addE_delE hxy]; exact hX) hY
    have dx := dg_delE X hxy x
    rw [ite1 (Or.inl rfl)] at dx
    have dy := dg_delE X hxy y
    rw [ite1 (Or.inr rfl)] at dy
    have hdw : dg (delE X x y) w = d + t := by
      rcases hcd with ⟨_, h2⟩ | ⟨h1, _⟩
      · omega
      · omega
    have ey := dg_swap hxy hxw hn y
    rw [ite1 (Or.inr rfl), ite0 (by tauto)] at ey
    have hsub : (univ.filter (fun z => X.Adj y z ∧ dg X z = d)).erase x ⊆
        univ.filter (fun z => (addE (delE X x y) x w).Adj y z ∧
          dg (addE (delE X x y) x w) z = d) := by
      intro z hz
      rw [mem_erase] at hz
      obtain ⟨hzx, hz⟩ := hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      have hzy : z ≠ y := hz.1.ne.symm
      have dz := dg_delE X hxy z
      rw [ite0 (by tauto)] at dz
      have hzw : z ≠ w := by
        rintro rfl
        omega
      refine ⟨?_, ?_⟩
      · simp only [addE_adj, delE_adj]
        left
        exact ⟨hz.1, by tauto⟩
      · have ez := dg_swap hxy hxw hn z
        rw [ite0 (by tauto), ite0 (by tauto)] at ez
        omega
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (by simp [hx])] at h1
    have h2 := ih _ hY y (by omega)
    unfold lowCnt at h h2
    omega

/-- **Part 2.** If two adjacent vertices `b, c` outside the minimum layer both have residual
degree `d` (degree `d` after deleting all minimum-degree vertices), then one of them has exactly
one minimum-degree neighbour.  Stated in the form: they cannot both have at least two. -/
lemma Setup.two_low (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) {b c : V}
    (hbc : X.Adj b c) (hb : dg X b = d + lowCnt X d b) (hc : dg X c = d + lowCnt X d c)
    (hb2 : 2 ≤ lowCnt X d b) (hc2 : 2 ≤ lowCnt X d c) : False := by
  obtain ⟨u, v, huv, hn, hopp⟩ := hs.completion hX hbc
  have hY := inS_of_opp hX hopp
  have hcd := hs.card_deg (C := delE X b c) hbc.ne (delE_not_adj X b c) huv hn
    (by rw [addE_delE hbc]; exact hX) hY
  have db := dg_delE X hbc b
  rw [ite1 (Or.inl rfl)] at db
  have dc := dg_delE X hbc c
  rw [ite1 (Or.inr rfl)] at dc
  have hdu : d + 1 ≤ dg (delE X b c) u := by rcases hcd with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hdv : d + 1 ≤ dg (delE X b c) v := by rcases hcd with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hbne : b ≠ c := hbc.ne
  -- each endpoint must be used
  have key : ∀ y y', X.Adj y y' → (y = b ∧ y' = c ∨ y = c ∧ y' = b) →
      dg X y = d + lowCnt X d y → 2 ≤ lowCnt X d y → d < dg X y' → (y = u ∨ y = v) := by
    intro y y' hyy' hyc hyd hy2 hy'
    by_contra hyuv
    have ey := dg_swap hbc huv hn y
    rw [ite1 (by tauto), ite0 hyuv] at ey
    have hsub : univ.filter (fun z => X.Adj y z ∧ dg X z = d) ⊆
        univ.filter (fun z => (addE (delE X b c) u v).Adj y z ∧
          dg (addE (delE X b c) u v) z = d) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      have hzy' : z ≠ y' := by
        rintro rfl
        omega
      have hzy : z ≠ y := hz.1.ne.symm
      have hzbc : ¬ (z = b ∨ z = c) := by
        rcases hyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      have dz := dg_delE X hbc z
      rw [ite0 hzbc] at dz
      have hzu : z ≠ u := by rintro rfl; omega
      have hzv : z ≠ v := by rintro rfl; omega
      refine ⟨?_, ?_⟩
      · simp only [addE_adj, delE_adj]
        left
        refine ⟨hz.1, ?_⟩
        rcases hyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      · have ez := dg_swap hbc huv hn z
        rw [ite0 hzbc, ite0 (by tauto)] at ez
        omega
    have h1 := card_le_card hsub
    have h2 := hs.low_nbrs (lowCnt X d y - 1) (by omega) _ hY y (by omega)
    unfold lowCnt at h2 hy2
    omega
  have hbuv := key b c hbc (Or.inl ⟨rfl, rfl⟩) hb hb2 (by omega)
  have hcuv := key c b hbc.symm (Or.inr ⟨rfl, rfl⟩) hc hc2 (by omega)
  have : addE (delE X b c) u v = X := by
    rcases hbuv with rfl | rfl <;> rcases hcuv with h | h
    · exact absurd h hbne.symm
    · rw [← h]; exact addE_delE hbc
    · rw [← h, addE_comm]; exact addE_delE hbc
    · exact absurd h hbne.symm
  rw [this] at hopp
  exact hs.opp_self hX hopp

/-- **Part 3, distinct low neighbours.** Two adjacent vertices of degree `d + 1` cannot share a
neighbour of degree `d`. -/
lemma Setup.no_shared (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) {a b c : V}
    (hbc : X.Adj b c) (hb : dg X b = d + 1) (hc : dg X c = d + 1) (hab : X.Adj a b)
    (hac : X.Adj a c) (ha : dg X a = d) : False := by
  obtain ⟨u, v, huv, hn, hopp⟩ := hs.completion hX hbc
  have hY := inS_of_opp hX hopp
  have hab' : a ≠ b := hab.ne
  have hac' : a ≠ c := hac.ne
  have hbc' : b ≠ c := hbc.ne
  have Cab : (delE X b c).Adj a b := ⟨hab, by tauto⟩
  have Cac : (delE X b c).Adj a c := ⟨hac, by tauto⟩
  have ea := dg_swap hbc huv hn a
  have eb := dg_swap hbc huv hn b
  have ec := dg_swap hbc huv hn c
  rw [ite0 (by tauto)] at ea
  rw [ite1 (Or.inl rfl)] at eb
  rw [ite1 (Or.inr rfl)] at ec
  -- the completing pair meets `{a, b}` and `{a, c}`
  have hYadj : ∀ p q, (delE X b c).Adj p q → (addE (delE X b c) u v).Adj p q :=
    fun p q h => Or.inl h
  have m1 : a = u ∨ a = v ∨ b = u ∨ b = v := by
    by_contra h
    push Not at h
    rw [ite0 (by tauto)] at ea eb
    exact hs.low_indep hY (hYadj _ _ Cab) (by omega) (by omega)
  have m2 : a = u ∨ a = v ∨ c = u ∨ c = v := by
    by_contra h
    push Not at h
    rw [ite0 (by tauto)] at ea ec
    exact hs.low_indep hY (hYadj _ _ Cac) (by omega) (by omega)
  by_cases hauv : a = u ∨ a = v
  · -- the other endpoint `w` is neither `b` nor `c`
    have hbuv : ¬ (b = u ∨ b = v) := by
      rintro (rfl | rfl) <;> rcases hauv with rfl | rfl
      · exact hab' rfl
      · exact hn Cab.symm
      · exact hn Cab
      · exact hab' rfl
    have hcuv : ¬ (c = u ∨ c = v) := by
      rintro (rfl | rfl) <;> rcases hauv with rfl | rfl
      · exact hac' rfl
      · exact hn Cac.symm
      · exact hn Cac
      · exact hac' rfl
    rw [ite1 hauv] at ea
    rw [ite0 hbuv] at eb
    rw [ite0 hcuv] at ec
    exact hs.low_nbrs_one hY (hYadj _ _ Cab) (hYadj _ _ Cac) hbc' (by omega) (by omega) (by omega)
  · have hb' : b = u ∨ b = v := by tauto
    have hc' : c = u ∨ c = v := by tauto
    have : addE (delE X b c) u v = X := by
      rcases hb' with rfl | rfl <;> rcases hc' with h | h
      · exact absurd h hbc'.symm
      · rw [← h]; exact addE_delE hbc
      · rw [← h, addE_comm]; exact addE_delE hbc
      · exact absurd h hbc'.symm
    rw [this] at hopp
    exact hs.opp_self hX hopp

end Layers

/-! ## The signed equation on four-vertex paths -/

section Paths

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {d : ℕ}

/-- The frozen exterior `X₀` together with the path `a - b - c - e`. -/
def path4 (X₀ : SimpleGraph V) (a b c e : V) : SimpleGraph V :=
  addE (addE (addE X₀ a b) b c) c e

lemma path4_adj (X₀ : SimpleGraph V) (a b c e x y : V) :
    (path4 X₀ a b c e).Adj x y ↔ X₀.Adj x y ∨ (x ≠ y ∧ (((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨
      ((x = b ∧ y = c) ∨ (x = c ∧ y = b)) ∨ ((x = c ∧ y = e) ∨ (x = e ∧ y = c)))) := by
  simp only [path4, addE_adj]
  tauto

lemma path4_rev (X₀ : SimpleGraph V) (a b c e : V) : path4 X₀ a b c e = path4 X₀ e c b a := by
  ext x y; simp only [path4_adj]; tauto

/-- Four distinct positions with no edges of `X₀` among them, each of degree `d - 1` in `X₀`. -/
structure Fz (X₀ : SimpleGraph V) (d : ℕ) (a b c e : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ae : a ≠ e
  bc : b ≠ c
  be : b ≠ e
  ce : c ≠ e
  nab : ¬ X₀.Adj a b
  nac : ¬ X₀.Adj a c
  nae : ¬ X₀.Adj a e
  nbc : ¬ X₀.Adj b c
  nbe : ¬ X₀.Adj b e
  nce : ¬ X₀.Adj c e
  da : dg X₀ a + 1 = d
  db : dg X₀ b + 1 = d
  dc : dg X₀ c + 1 = d
  de : dg X₀ e + 1 = d

lemma Fz.rot {X₀ : SimpleGraph V} {a b c e : V} (h : Fz X₀ d a b c e) : Fz X₀ d b c e a :=
  ⟨h.bc, h.be, h.ab.symm, h.ce, h.ac.symm, h.ae.symm, h.nbc, h.nbe, fun x => h.nab x.symm,
    h.nce, fun x => h.nac x.symm, fun x => h.nae x.symm, h.db, h.dc, h.de, h.da⟩

lemma Fz.swap {X₀ : SimpleGraph V} {a b c e : V} (h : Fz X₀ d a b c e) : Fz X₀ d b a c e :=
  ⟨h.ab.symm, h.bc, h.be, h.ac, h.ae, h.ce, fun x => h.nab x.symm, h.nbc, h.nbe, h.nac, h.nae,
    h.nce, h.db, h.da, h.dc, h.de⟩

lemma dg_addE2 {X₀ : SimpleGraph V} {p q r t : V} (hpq : p ≠ q) (hn1 : ¬ X₀.Adj p q) (hrt : r ≠ t)
    (hn2 : ¬ (addE X₀ p q).Adj r t) (w : V) :
    dg (addE (addE X₀ p q) r t) w =
      dg X₀ w + (if w = p ∨ w = q then 1 else 0) + (if w = r ∨ w = t then 1 else 0) := by
  rw [dg_addE _ hrt hn2, dg_addE _ hpq hn1]

/-- The low-set analysis for the card `X₀ + bc + ce` (path with its first edge deleted). -/
lemma Setup.claimA_inner (hs : Setup G H d) {X₀ : SimpleGraph V} {a b c e : V}
    (hf : Fz X₀ d a b c e) {w : V} (haw : a ≠ w)
    (hn : ¬ (addE (addE X₀ b c) c e).Adj a w)
    (hY : inS G H (addE (addE (addE X₀ b c) c e) a w)) : w = b ∨ w = e := by
  have h1 : ¬ X₀.Adj b c := hf.nbc
  have h2 : ¬ (addE X₀ b c).Adj c e := by
    simp only [addE_adj]
    have := hf.nce; have := hf.bc; have := hf.be; tauto
  have dC := dg_addE2 hf.bc h1 hf.ce h2
  have dY := dg_addE _ haw hn
  by_contra hw
  push Not at hw
  obtain ⟨hwb, hwe⟩ := hw
  have Yab : ∀ x y, (addE (addE X₀ b c) c e).Adj x y →
      (addE (addE (addE X₀ b c) c e) a w).Adj x y := fun x y h => Or.inl h
  have Ccb : (addE (addE X₀ b c) c e).Adj c b :=
    Or.inl (Or.inr ⟨hf.bc.symm, Or.inr ⟨rfl, rfl⟩⟩)
  have Cce : (addE (addE X₀ b c) c e).Adj c e :=
    Or.inr ⟨hf.ce, Or.inl ⟨rfl, rfl⟩⟩
  have eb := dY b
  rw [dC b, ite1 (Or.inl rfl), ite0 (by have := hf.be; have := hf.bc; tauto),
    ite0 (by have := hf.ab; tauto)] at eb
  have ee := dY e
  rw [dC e, ite0 (by have := hf.be; have := hf.ce; tauto), ite1 (Or.inr rfl),
    ite0 (by have := hf.ae; tauto)] at ee
  by_cases hwc : w = c
  · subst hwc
    have ec := dY w
    rw [dC w, ite1 (Or.inr rfl), ite1 (Or.inl rfl), ite1 (Or.inr rfl)] at ec
    have ea := dY a
    rw [dC a, ite0 (by have := hf.ab; have := hf.ac; tauto),
      ite0 (by have := hf.ac; have := hf.ae; tauto), ite1 (Or.inl rfl)] at ea
    have hle := hs.low_nbrs 2 (by norm_num) _ hY w (by have := hf.dc; omega)
    have hsub : ({a, b, e} : Finset V) ⊆ univ.filter (fun z =>
        (addE (addE (addE X₀ b w) w e) a w).Adj w z ∧
          dg (addE (addE (addE X₀ b w) w e) a w) z = d) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      simp only [mem_filter, mem_univ, true_and]
      rcases hz with rfl | rfl | rfl
      · exact ⟨Or.inr ⟨haw.symm, Or.inr ⟨rfl, rfl⟩⟩, by have := hf.da; omega⟩
      · exact ⟨Yab _ _ Ccb, by have := hf.db; omega⟩
      · exact ⟨Yab _ _ Cce, by have := hf.de; omega⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hf.ab, hf.ae]),
      card_pair hf.be] at this
    unfold lowCnt at hle
    omega
  · have ec := dY c
    rw [dC c, ite1 (Or.inr rfl), ite1 (Or.inl rfl),
      ite0 (by have := hf.ac; tauto)] at ec
    exact hs.low_nbrs_one hY (Yab _ _ Ccb) (Yab _ _ Cce) hf.be (by have := hf.dc; omega)
      (by have := hf.db; omega) (by have := hf.de; omega)

/-- **Rotation rule.** `F(bcea) = -F(abce)`. -/
lemma Setup.claimA (hs : Setup G H d) {X₀ : SimpleGraph V} {a b c e : V}
    (hf : Fz X₀ d a b c e) :
    sgn G H (path4 X₀ a b c e) + sgn G H (path4 X₀ b c e a) = 0 := by
  set C := addE (addE X₀ b c) c e with hC
  have nCab : ¬ C.Adj a b := by
    simp only [hC, addE_adj]
    have := hf.nab; have := hf.ab; have := hf.ac; have := hf.ae; have := hf.bc; tauto
  have nCae : ¬ C.Adj a e := by
    simp only [hC, addE_adj]
    have := hf.nae; have := hf.ab; have := hf.ac; have := hf.ae; have := hf.ce; tauto
  have hsub : ({(a, b), (b, a), (a, e), (e, a)} : Finset (V × V)) ⊆ NE C := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_NE.2 ⟨hf.ab, nCab⟩
    · exact mem_NE.2 ⟨hf.ab.symm, fun h => nCab h.symm⟩
    · exact mem_NE.2 ⟨hf.ae, nCae⟩
    · exact mem_NE.2 ⟨hf.ae.symm, fun h => nCae h.symm⟩
  have hzero : ∀ p ∈ NE C, p ∉ ({(a, b), (b, a), (a, e), (e, a)} : Finset (V × V)) →
      sgn G H (addE C p.1 p.2) = 0 := by
    intro p hp hnot
    apply sgn_of_not
    intro hY
    apply hnot
    obtain ⟨u, v⟩ := p
    dsimp only at hY
    rw [mem_NE] at hp
    obtain ⟨huv, hn⟩ := hp
    -- `a` must be an endpoint
    have h1 : ¬ X₀.Adj b c := hf.nbc
    have h2 : ¬ (addE X₀ b c).Adj c e := by
      simp only [addE_adj]
      have := hf.nce; have := hf.bc; have := hf.be; tauto
    have dC := dg_addE2 hf.bc h1 hf.ce h2
    have dY := dg_addE _ huv hn a
    rw [dC a, ite0 (by have := hf.ab; have := hf.ac; tauto),
      ite0 (by have := hf.ac; have := hf.ae; tauto)] at dY
    have mY := hs.mindeg_of_inS hY a
    have hauv : a = u ∨ a = v := by
      by_contra h
      rw [ite0 h] at dY
      have := hf.da
      omega
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    rcases hauv with rfl | rfl
    · rcases hs.claimA_inner hf huv hn hY with rfl | rfl <;> simp
    · have := hs.claimA_inner hf huv.symm (fun h => hn h.symm) (by rwa [addE_comm])
      rcases this with rfl | rfl <;> simp
  have hsum := hs.sum_sgn C
  rw [← sum_subset hsub hzero] at hsum
  have hab := hf.ab; have hae := hf.ae; have hbe := hf.be
  rw [sum_insert (by simp [hab, hae, hbe, hab.symm, hae.symm, hbe.symm]),
    sum_insert (by simp [hab, hae, hbe, hab.symm, hae.symm, hbe.symm]),
    sum_insert (by simp [hab, hae, hbe, hab.symm, hae.symm, hbe.symm]), sum_singleton] at hsum
  simp only at hsum
  have e1 : addE C a b = path4 X₀ a b c e := by
    ext x y; simp only [hC, addE_adj, path4_adj]; tauto
  have e2 : addE C b a = path4 X₀ a b c e := by rw [addE_comm]; exact e1
  have e3 : addE C e a = path4 X₀ b c e a := rfl
  have e4 : addE C a e = path4 X₀ b c e a := by rw [addE_comm]; exact e3
  rw [e1, e2, e3, e4] at hsum
  linarith

/-- The low-set analysis for the card `X₀ + ab + ce` (path with its middle edge deleted). -/
lemma Setup.claimB_inner (hs : Setup G H d) {X₀ : SimpleGraph V} {a b c e : V}
    (hf : Fz X₀ d a b c e) {u v : V} (huv : u ≠ v)
    (hn : ¬ (addE (addE X₀ a b) c e).Adj u v)
    (hY : inS G H (addE (addE (addE X₀ a b) c e) u v)) :
    (u = a ∧ v = c) ∨ (u = c ∧ v = a) ∨ (u = a ∧ v = e) ∨ (u = e ∧ v = a) ∨
      (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨ (u = b ∧ v = e) ∨ (u = e ∧ v = b) := by
  have h1 : ¬ X₀.Adj a b := hf.nab
  have h2 : ¬ (addE X₀ a b).Adj c e := by
    simp only [addE_adj]
    have := hf.nce; have := hf.ac; have := hf.ae; have := hf.bc; have := hf.be; tauto
  have dC := dg_addE2 hf.ab h1 hf.ce h2
  have dY := dg_addE _ huv hn
  have Yab : (addE (addE (addE X₀ a b) c e) u v).Adj a b :=
    Or.inl (Or.inl (Or.inr ⟨hf.ab, Or.inl ⟨rfl, rfl⟩⟩))
  have Yce : (addE (addE (addE X₀ a b) c e) u v).Adj c e :=
    Or.inl (Or.inr ⟨hf.ce, Or.inl ⟨rfl, rfl⟩⟩)
  have m1 : a = u ∨ a = v ∨ b = u ∨ b = v := by
    by_contra h
    push Not at h
    have ea := dY a
    rw [dC a, ite1 (Or.inl rfl), ite0 (by have := hf.ac; have := hf.ae; tauto),
      ite0 (by tauto)] at ea
    have eb := dY b
    rw [dC b, ite1 (Or.inr rfl), ite0 (by have := hf.bc; have := hf.be; tauto),
      ite0 (by tauto)] at eb
    exact hs.low_indep hY Yab (by have := hf.da; omega) (by have := hf.db; omega)
  have m2 : c = u ∨ c = v ∨ e = u ∨ e = v := by
    by_contra h
    push Not at h
    have ec := dY c
    rw [dC c, ite0 (by have := hf.ac; have := hf.bc; tauto), ite1 (Or.inl rfl),
      ite0 (by tauto)] at ec
    have ee := dY e
    rw [dC e, ite0 (by have := hf.ae; have := hf.be; tauto), ite1 (Or.inr rfl),
      ite0 (by tauto)] at ee
    exact hs.low_indep hY Yce (by have := hf.dc; omega) (by have := hf.de; omega)
  have := hf.ab; have := hf.ac; have := hf.ae; have := hf.bc; have := hf.be; have := hf.ce
  rcases m1 with rfl | rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl | rfl <;> simp_all

/-- **Middle-edge rule.** `F(abce) + F(bace) + F(abec) + F(baec) = 0`. -/
lemma Setup.claimB (hs : Setup G H d) {X₀ : SimpleGraph V} {a b c e : V}
    (hf : Fz X₀ d a b c e) :
    sgn G H (path4 X₀ a b c e) + sgn G H (path4 X₀ b a c e) + sgn G H (path4 X₀ a b e c) +
      sgn G H (path4 X₀ b a e c) = 0 := by
  set C := addE (addE X₀ a b) c e with hC
  have hab := hf.ab; have hac := hf.ac; have hae := hf.ae; have hbc := hf.bc
  have hbe := hf.be; have hce := hf.ce
  have nC : ∀ x y, (x = a ∨ x = b) → (y = c ∨ y = e) → ¬ C.Adj x y := by
    intro x y hx hy
    simp only [hC, addE_adj]
    have := hf.nac; have := hf.nae; have := hf.nbc; have := hf.nbe
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
  let S8 : Finset (V × V) := {(a, c), (c, a), (a, e), (e, a), (b, c), (c, b), (b, e), (e, b)}
  have hsub : S8 ⊆ NE C := by
    intro p hp
    simp only [S8, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_NE.2 ⟨hac, nC _ _ (Or.inl rfl) (Or.inl rfl)⟩
    · exact mem_NE.2 ⟨hac.symm, fun h => nC _ _ (Or.inl rfl) (Or.inl rfl) h.symm⟩
    · exact mem_NE.2 ⟨hae, nC _ _ (Or.inl rfl) (Or.inr rfl)⟩
    · exact mem_NE.2 ⟨hae.symm, fun h => nC _ _ (Or.inl rfl) (Or.inr rfl) h.symm⟩
    · exact mem_NE.2 ⟨hbc, nC _ _ (Or.inr rfl) (Or.inl rfl)⟩
    · exact mem_NE.2 ⟨hbc.symm, fun h => nC _ _ (Or.inr rfl) (Or.inl rfl) h.symm⟩
    · exact mem_NE.2 ⟨hbe, nC _ _ (Or.inr rfl) (Or.inr rfl)⟩
    · exact mem_NE.2 ⟨hbe.symm, fun h => nC _ _ (Or.inr rfl) (Or.inr rfl) h.symm⟩
  have hzero : ∀ p ∈ NE C, p ∉ S8 → sgn G H (addE C p.1 p.2) = 0 := by
    intro p hp hnot
    apply sgn_of_not
    intro hY
    apply hnot
    obtain ⟨u, v⟩ := p
    dsimp only at hY
    rw [mem_NE] at hp
    have := hs.claimB_inner hf hp.1 hp.2 hY
    simp only [S8, mem_insert, mem_singleton, Prod.mk.injEq]
    tauto
  have hsum := hs.sum_sgn C
  rw [← sum_subset hsub hzero] at hsum
  simp only [S8] at hsum
  rw [sum_insert (by simp [hab, hac, hae, hbc, hbe, hce, hab.symm, hac.symm, hae.symm, hbc.symm, hbe.symm, hce.symm]), sum_insert (by simp [hab, hac, hae, hbc, hbe, hce, hab.symm, hac.symm, hae.symm, hbc.symm, hbe.symm, hce.symm]),
    sum_insert (by simp [hab, hac, hae, hbc, hbe, hce, hab.symm, hac.symm, hae.symm, hbc.symm, hbe.symm, hce.symm]), sum_insert (by simp [hab, hac, hae, hbc, hbe, hce, hab.symm, hac.symm, hae.symm, hbc.symm, hbe.symm, hce.symm]),
    sum_insert (by simp [hab, hac, hae, hbc, hbe, hce, hab.symm, hac.symm, hae.symm, hbc.symm, hbe.symm, hce.symm]), sum_insert (by simp [hab, hac, hae, hbc, hbe, hce, hab.symm, hac.symm, hae.symm, hbc.symm, hbe.symm, hce.symm]),
    sum_insert (by simp [hab, hac, hae, hbc, hbe, hce, hab.symm, hac.symm, hae.symm, hbc.symm, hbe.symm, hce.symm]), sum_singleton] at hsum
  simp only at hsum
  have e1 : addE C a c = path4 X₀ b a c e := by
    simp only [hC, path4]
    rw [addE_addE_comm (addE X₀ a b) c e a c, addE_comm X₀ a b]
  have e2 : addE C a e = path4 X₀ b a e c := by
    simp only [hC, path4]
    rw [addE_addE_comm (addE X₀ a b) c e a e, addE_comm X₀ a b]
    conv_rhs => rw [addE_comm _ e c]
  have e3 : addE C b c = path4 X₀ a b c e := by
    simp only [hC, path4]
    rw [addE_addE_comm (addE X₀ a b) c e b c]
  have e4 : addE C b e = path4 X₀ a b e c := by
    simp only [hC, path4]
    rw [addE_addE_comm (addE X₀ a b) c e b e]
    conv_rhs => rw [addE_comm _ e c]
  rw [addE_comm C c a, addE_comm C e a, addE_comm C c b, addE_comm C e b, e1, e2, e3, e4] at hsum
  linarith

/-- **Transposition rule.** `F(bace) = -F(abce)`. -/
lemma Setup.claimSwap (hs : Setup G H d) {X₀ : SimpleGraph V} {a b c e : V}
    (hf : Fz X₀ d a b c e) :
    sgn G H (path4 X₀ b a c e) = - sgn G H (path4 X₀ a b c e) := by
  have B := hs.claimB hf
  have A1 := hs.claimA hf
  have A2 := hs.claimA hf.rot
  have A3 := hs.claimA hf.swap
  have A4 := hs.claimA hf.swap.rot
  have r1 : path4 X₀ c e a b = path4 X₀ b a e c := by
    ext x y; simp only [path4_adj]; tauto
  have r2 : path4 X₀ c e b a = path4 X₀ a b e c := by
    ext x y; simp only [path4_adj]; tauto
  rw [r1] at A2
  rw [r2] at A4
  linarith

end Paths

/-! ## All twelve path orders -/

section PermSec

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {d : ℕ}

/-- The frozen exterior `X₀` with the path `q 0 - q 1 - q 2 - q 3` added. -/
def pathOrd (X₀ : SimpleGraph V) (q : Fin 4 → V) : SimpleGraph V :=
  path4 X₀ (q 0) (q 1) (q 2) (q 3)

/-- Symmetric form of the frozen-exterior hypothesis. -/
def FrozenQ (X₀ : SimpleGraph V) (d : ℕ) (q : Fin 4 → V) : Prop :=
  Function.Injective q ∧ (∀ i j, ¬ X₀.Adj (q i) (q j)) ∧ ∀ i, dg X₀ (q i) + 1 = d

lemma FrozenQ.comp {X₀ : SimpleGraph V} {q : Fin 4 → V} (h : FrozenQ X₀ d q)
    (π : Equiv.Perm (Fin 4)) : FrozenQ X₀ d (q ∘ π) :=
  ⟨h.1.comp π.injective, fun _ _ => h.2.1 _ _, fun _ => h.2.2 _⟩

lemma FrozenQ.fz {X₀ : SimpleGraph V} {q : Fin 4 → V} (h : FrozenQ X₀ d q) :
    Fz X₀ d (q 0) (q 1) (q 2) (q 3) :=
  ⟨h.1.ne (by decide), h.1.ne (by decide), h.1.ne (by decide), h.1.ne (by decide),
    h.1.ne (by decide), h.1.ne (by decide), h.2.1 0 1, h.2.1 0 2, h.2.1 0 3, h.2.1 1 2,
    h.2.1 1 3, h.2.1 2 3, h.2.2 0, h.2.2 1, h.2.2 2, h.2.2 3⟩

lemma Setup.F_rot (hs : Setup G H d) {X₀ : SimpleGraph V} {q : Fin 4 → V} (hq : FrozenQ X₀ d q) :
    sgn G H (pathOrd X₀ (q ∘ finRotate 4)) = - sgn G H (pathOrd X₀ q) := by
  have := hs.claimA hq.fz
  unfold pathOrd
  simp only [Function.comp_apply]
  rw [show finRotate 4 0 = 1 by decide, show finRotate 4 1 = 2 by decide,
    show finRotate 4 2 = 3 by decide, show finRotate 4 3 = 0 by decide]
  linarith

lemma Setup.F_swap (hs : Setup G H d) {X₀ : SimpleGraph V} {q : Fin 4 → V}
    (hq : FrozenQ X₀ d q) :
    sgn G H (pathOrd X₀ (q ∘ Equiv.swap 0 (finRotate 4 0))) = - sgn G H (pathOrd X₀ q) := by
  have := hs.claimSwap hq.fz
  unfold pathOrd
  simp only [Function.comp_apply]
  rw [show Equiv.swap (0 : Fin 4) (finRotate 4 0) 0 = 1 by decide,
    show Equiv.swap (0 : Fin 4) (finRotate 4 0) 1 = 0 by decide,
    show Equiv.swap (0 : Fin 4) (finRotate 4 0) 2 = 2 by decide,
    show Equiv.swap (0 : Fin 4) (finRotate 4 0) 3 = 3 by decide]
  exact this

/-- **The signed equation on paths.** For a frozen exterior, the signed weight of the path order
`q ∘ π` is `sign π` times that of `q`. -/
lemma Setup.F_perm (hs : Setup G H d) {X₀ : SimpleGraph V} (π : Equiv.Perm (Fin 4)) :
    ∀ q : Fin 4 → V, FrozenQ X₀ d q →
      sgn G H (pathOrd X₀ (q ∘ π)) = (Equiv.Perm.sign π : ℤ) * sgn G H (pathOrd X₀ q) := by
  have hcl := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n := 2))
    (support_finRotate (n := 2)) 0
  have hπ : π ∈ Subgroup.closure ({finRotate 4, Equiv.swap 0 (finRotate 4 0)} :
      Set (Equiv.Perm (Fin 4))) := by
    rw [hcl]; exact Subgroup.mem_top π
  refine Subgroup.closure_induction (p := fun (π : Equiv.Perm (Fin 4)) _ =>
      ∀ q : Fin 4 → V, FrozenQ X₀ d q →
      sgn G H (pathOrd X₀ (q ∘ ⇑π)) = (Equiv.Perm.sign π : ℤ) * sgn G H (pathOrd X₀ q))
    ?_ ?_ ?_ ?_ hπ
  · intro x hx q hq
    rcases hx with rfl | hx
    · rw [hs.F_rot hq, show Equiv.Perm.sign (finRotate 4) = -1 by decide]
      simp
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hs.F_swap hq, show Equiv.Perm.sign (Equiv.swap (0 : Fin 4) (finRotate 4 0)) = -1 by
        decide]
      simp
  · intro q _
    simp
  · intro x y _ _ hx hy q hq
    have e : q ∘ ⇑(x * y) = (q ∘ ⇑x) ∘ ⇑y := by
      funext i; simp
    rw [e, hy _ (hq.comp x), hx q hq, map_mul, Units.val_mul]
    ring
  · intro x _ hx q hq
    have h1 := hx (q ∘ ⇑x⁻¹) (hq.comp _)
    have e : (q ∘ ⇑x⁻¹) ∘ ⇑x = q := by
      funext i; simp
    rw [e] at h1
    rw [Equiv.Perm.sign_inv]
    have hsq : (Equiv.Perm.sign x : ℤ) * (Equiv.Perm.sign x : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]; rfl
    calc sgn G H (pathOrd X₀ (q ∘ ⇑x⁻¹))
        = ((Equiv.Perm.sign x : ℤ) * (Equiv.Perm.sign x : ℤ)) *
            sgn G H (pathOrd X₀ (q ∘ ⇑x⁻¹)) := by rw [hsq, one_mul]
      _ = (Equiv.Perm.sign x : ℤ) * sgn G H (pathOrd X₀ q) := by rw [h1]; ring

end PermSec

/-! ## Assembling part 3 inside the abstract setting -/

section Part3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G H : SimpleGraph V} {d : ℕ}

/-- The graph with the three path edges `ab, bc, ce` erased (the frozen exterior). -/
def ext3 (X : SimpleGraph V) (a b c e : V) : SimpleGraph V := delE (delE (delE X a b) b c) c e

lemma ext3_adj (X : SimpleGraph V) (a b c e x y : V) :
    (ext3 X a b c e).Adj x y ↔ X.Adj x y ∧ ¬ (x = a ∧ y = b ∨ x = b ∧ y = a) ∧
      ¬ (x = b ∧ y = c ∨ x = c ∧ y = b) ∧ ¬ (x = c ∧ y = e ∨ x = e ∧ y = c) := by
  simp only [ext3, delE_adj]
  tauto

lemma path4_ext3 {X : SimpleGraph V} {a b c e : V} (hab : X.Adj a b) (hbc : X.Adj b c)
    (hce : X.Adj c e) : path4 (ext3 X a b c e) a b c e = X := by
  ext x y
  rw [path4_adj, ext3_adj]
  constructor
  · rintro (⟨h, -, -, -⟩ | ⟨-, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact h
    · exact hab
    · exact hab.symm
    · exact hbc
    · exact hbc.symm
    · exact hce
    · exact hce.symm
  · intro h
    by_cases h1 : (x = a ∧ y = b ∨ x = b ∧ y = a)
    · exact Or.inr ⟨h.ne, Or.inl h1⟩
    · by_cases h2 : (x = b ∧ y = c ∨ x = c ∧ y = b)
      · exact Or.inr ⟨h.ne, Or.inr (Or.inl h2)⟩
      · by_cases h3 : (x = c ∧ y = e ∨ x = e ∧ y = c)
        · exact Or.inr ⟨h.ne, Or.inr (Or.inr h3)⟩
        · exact Or.inl ⟨h, h1, h2, h3⟩

lemma pathOrd_ext3 {X : SimpleGraph V} {a b c e : V} (hab : X.Adj a b) (hbc : X.Adj b c)
    (hce : X.Adj c e) : pathOrd (ext3 X a b c e) ![a, b, c, e] = X :=
  path4_ext3 hab hbc hce

lemma dg_ext3 {X : SimpleGraph V} {a b c e : V} (hab : X.Adj a b) (hbc : X.Adj b c)
    (hce : X.Adj c e) (hac : a ≠ c) (hbe : b ≠ e) (w : V) :
    dg X w = dg (ext3 X a b c e) w + (if w = a ∨ w = b then 1 else 0) +
      (if w = b ∨ w = c then 1 else 0) + (if w = c ∨ w = e then 1 else 0) := by
  have h2 : (delE X a b).Adj b c := ⟨hbc, by have := hab.ne; tauto⟩
  have h3 : (delE (delE X a b) b c).Adj c e := ⟨⟨hce, by have := hbc.ne; tauto⟩,
    by have := hce.ne; tauto⟩
  rw [dg_delE X hab w, dg_delE _ h2 w, dg_delE _ h3 w]
  unfold ext3
  ring

lemma Fz.frozenQ {X₀ : SimpleGraph V} {a b c e : V} (h : Fz X₀ d a b c e) :
    FrozenQ X₀ d ![a, b, c, e] := by
  have := h.ab; have := h.ac; have := h.ae; have := h.bc; have := h.be; have := h.ce
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have := h.nab; have := h.nac; have := h.nae; have := h.nbc; have := h.nbe; have := h.nce
    have s1 : ¬ X₀.Adj b a := fun h' => h.nab h'.symm
    have s2 : ¬ X₀.Adj c a := fun h' => h.nac h'.symm
    have s3 : ¬ X₀.Adj e a := fun h' => h.nae h'.symm
    have s4 : ¬ X₀.Adj c b := fun h' => h.nbc h'.symm
    have s5 : ¬ X₀.Adj e b := fun h' => h.nbe h'.symm
    have s6 : ¬ X₀.Adj e c := fun h' => h.nce h'.symm
    intro i j hadj
    fin_cases i <;> fin_cases j <;> simp at hadj <;> simp_all
  · have := h.da; have := h.db; have := h.dc; have := h.de
    intro i
    fin_cases i <;> simpa

/-- The structural part of part 3 (distinct low neighbours, induced path, external neighbours,
frozen exterior). -/
lemma Setup.part3_struct (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) {b c : V}
    (hbc : X.Adj b c) (hb : dg X b = d + 1) (hc : dg X c = d + 1) (hsb : lowCnt X d b = 1)
    (hsc : lowCnt X d c = 1) :
    ∃ a e, X.Adj a b ∧ X.Adj c e ∧ dg X a = d ∧ dg X e = d ∧ a ≠ e ∧ ¬ X.Adj a c ∧
      ¬ X.Adj b e ∧ ¬ X.Adj a e ∧ Fz (ext3 X a b c e) d a b c e ∧
      (∀ z, X.Adj b z → dg X z = d → z = a) ∧ (∀ z, X.Adj c z → dg X z = d → z = e) := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hsb
  obtain ⟨e, he⟩ := card_eq_one.mp hsc
  have hamem : a ∈ univ.filter (fun z => X.Adj b z ∧ dg X z = d) := by rw [ha]; simp
  have hemem : e ∈ univ.filter (fun z => X.Adj c z ∧ dg X z = d) := by rw [he]; simp
  simp only [mem_filter, mem_univ, true_and] at hamem hemem
  have uniqa : ∀ z, X.Adj b z → dg X z = d → z = a := by
    intro z h1 h2
    have : z ∈ univ.filter (fun z => X.Adj b z ∧ dg X z = d) := by simp [h1, h2]
    rw [ha] at this; simpa using this
  have uniqe : ∀ z, X.Adj c z → dg X z = d → z = e := by
    intro z h1 h2
    have : z ∈ univ.filter (fun z => X.Adj c z ∧ dg X z = d) := by simp [h1, h2]
    rw [he] at this; simpa using this
  have hab : X.Adj a b := hamem.1.symm
  have hce : X.Adj c e := hemem.1
  have hae : a ≠ e := by
    rintro rfl
    exact hs.no_shared hX hbc hb hc hab hce.symm hamem.2
  have hnac : ¬ X.Adj a c := fun h => hae (uniqe a h.symm hamem.2)
  have hnbe : ¬ X.Adj b e := fun h => hae (uniqa e h hemem.2).symm
  have hnae : ¬ X.Adj a e := fun h => hs.low_indep hX h hamem.2 hemem.2
  have hac : a ≠ c := by rintro rfl; omega
  have hbe : b ≠ e := by rintro rfl; omega
  have hab' : a ≠ b := hab.ne
  have hbc' : b ≠ c := hbc.ne
  have hce' : c ≠ e := hce.ne
  refine ⟨a, e, hab, hce, hamem.2, hemem.2, hae, hnac, hnbe, hnae, ?_, uniqa, uniqe⟩
  have D := dg_ext3 hab hbc hce hac hbe
  have Da := D a
  rw [ite1 (Or.inl rfl), ite0 (by tauto), ite0 (by tauto)] at Da
  have Db := D b
  rw [ite1 (Or.inr rfl), ite1 (Or.inl rfl), ite0 (by tauto)] at Db
  have Dc := D c
  rw [ite0 (by tauto), ite1 (Or.inr rfl), ite1 (Or.inl rfl)] at Dc
  have De := D e
  rw [ite0 (by tauto), ite0 (by tauto), ite1 (Or.inr rfl)] at De
  refine ⟨hab', hac, hae, hbc', hbe, hce', ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega,
    by omega⟩
  · rw [ext3_adj]; tauto
  · rw [ext3_adj]; tauto
  · rw [ext3_adj]; tauto
  · rw [ext3_adj]; tauto
  · rw [ext3_adj]; tauto
  · rw [ext3_adj]; tauto

lemma Setup.sgn_cases (hs : Setup G H d) (Y : SimpleGraph V) :
    (sgn G H Y = 0) ∨ (ty Y G ∧ sgn G H Y = autC G) ∨ (ty Y H ∧ sgn G H Y = - autC H) := by
  by_cases h1 : ty Y G
  · exact Or.inr (Or.inl ⟨h1, hs.sgn_of_G h1⟩)
  · by_cases h2 : ty Y H
    · exact Or.inr (Or.inr ⟨h2, hs.sgn_of_H h2⟩)
    · exact Or.inl (sgn_of_not (by unfold inS; tauto))

/-- The twelve-orders conclusion in the abstract setting: every reordering of the path is a copy
of `G` or `H`, of the same type as `X` exactly for even permutations; and `|Aut G| = |Aut H|`. -/
lemma Setup.twelve (hs : Setup G H d) {X : SimpleGraph V} (hX : inS G H X) {a b c e : V}
    (hab : X.Adj a b) (hbc : X.Adj b c) (hce : X.Adj c e) (hf : Fz (ext3 X a b c e) d a b c e) :
    (∀ π : Equiv.Perm (Fin 4),
      inS G H (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ π)) ∧
      (ty (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ π)) X ↔ Equiv.Perm.sign π = 1)) ∧
    autC G = autC H := by
  have hP := fun π => hs.F_perm π ![a, b, c, e] hf.frozenQ
  rw [pathOrd_ext3 hab hbc hce] at hP
  have pG := autC_pos G
  have pH := autC_pos H
  -- an odd permutation forces equal automorphism counts
  have hodd := hP (Equiv.swap 0 1)
  rw [show Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 by decide] at hodd
  have haut : autC G = autC H := by
    rcases hX with hXG | hXH
    · rw [hs.sgn_of_G hXG] at hodd
      rcases hs.sgn_cases (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ ⇑(Equiv.swap 0 1)))
        with h | ⟨_, h⟩ | ⟨_, h⟩
      · rw [h] at hodd; push_cast at hodd; omega
      · rw [h] at hodd; push_cast at hodd; omega
      · rw [h] at hodd; push_cast at hodd; omega
    · rw [hs.sgn_of_H hXH] at hodd
      rcases hs.sgn_cases (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ ⇑(Equiv.swap 0 1)))
        with h | ⟨_, h⟩ | ⟨_, h⟩
      · rw [h] at hodd; push_cast at hodd; omega
      · rw [h] at hodd; push_cast at hodd; omega
      · rw [h] at hodd; push_cast at hodd; omega
  refine ⟨fun π => ?_, haut⟩
  have h := hP π
  set Y := pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ ⇑π)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs1 | hs1
  · rw [hs1] at h
    simp only [Units.val_one, one_mul] at h
    rcases hX with hXG | hXH
    · rw [hs.sgn_of_G hXG] at h
      rcases hs.sgn_cases Y with h' | ⟨hy, h'⟩ | ⟨_, h'⟩
      · omega
      · exact ⟨Or.inl hy, ⟨fun _ => hs1, fun _ => ty_trans hy (ty_symm hXG)⟩⟩
      · omega
    · rw [hs.sgn_of_H hXH] at h
      rcases hs.sgn_cases Y with h' | ⟨_, h'⟩ | ⟨hy, h'⟩
      · omega
      · omega
      · exact ⟨Or.inr hy, ⟨fun _ => hs1, fun _ => ty_trans hy (ty_symm hXH)⟩⟩
  · rw [hs1] at h
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h
    have hne : Equiv.Perm.sign π ≠ 1 := by rw [hs1]; decide
    rcases hX with hXG | hXH
    · rw [hs.sgn_of_G hXG] at h
      rcases hs.sgn_cases Y with h' | ⟨_, h'⟩ | ⟨hy, h'⟩
      · omega
      · omega
      · refine ⟨Or.inr hy, ⟨fun ht => (hs.not_both (ty_trans ht hXG) hy).elim, fun h => (hne h).elim⟩⟩
    · rw [hs.sgn_of_H hXH] at h
      rcases hs.sgn_cases Y with h' | ⟨hy, h'⟩ | ⟨_, h'⟩
      · omega
      · refine ⟨Or.inl hy, ⟨fun ht => (hs.not_both hy (ty_trans ht hXH)).elim, fun h => (hne h).elim⟩⟩
      · omega

end Part3

/-! ## Main theorems -/

section Main

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma autC_eq_natCard (A : SimpleGraph V) : autC A = Nat.card (A ≃g A) := by
  let e : (A ≃g A) ≃ {σ : Equiv.Perm V // IsIsoPerm A A σ} :=
    { toFun := fun φ => ⟨φ.toEquiv, isIsoPerm_of_iso φ⟩
      invFun := fun σ => isoOfPerm σ.1 σ.2
      left_inv := fun φ => RelIso.ext (fun _ => rfl)
      right_inv := fun σ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- All abstract hypotheses follow from equality of edge decks. -/
theorem setup_of_deck {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H)
    (hne : ¬ Nonempty (G ≃g H)) (h4 : 4 ≤ G.edgeFinset.card) (hiso : ∀ v, 0 < G.degree v) :
    Setup G H G.minDegree := by
  have : Nonempty V := by
    obtain ⟨e, _⟩ := card_pos.mp (by omega : 0 < G.edgeFinset.card)
    exact ⟨(Quot.out e).1⟩
  refine ⟨hne, hist_eq_of_deck hdeck h4, completion_balance hdeck, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]; exact hiso v
  · intro v; rw [dg_eq_degree]; exact G.minDegree_le_degree v

/-- Vertices of minimum degree (the layer `L`). -/
noncomputable def lowSet (X : SimpleGraph V) : Finset V :=
  univ.filter (fun v => X.degree v = X.minDegree)

/-- Number of neighbours of `v` in `L`. -/
noncomputable def lowNbrs (X : SimpleGraph V) (v : V) : ℕ :=
  (X.neighborFinset v ∩ lowSet X).card

/-- Residual degree: the degree of `v` in the graph induced on the complement of `L`. -/
noncomputable def remDeg (X : SimpleGraph V) (v : V) : ℕ :=
  (X.neighborFinset v \ lowSet X).card

lemma degree_split (X : SimpleGraph V) (v : V) : X.degree v = lowNbrs X v + remDeg X v := by
  rw [← card_neighborFinset_eq_degree]
  exact (card_inter_add_card_sdiff _ _).symm

variable {G H : SimpleGraph V}

lemma Setup.minDegree_eq (hs : Setup G H G.minDegree) {X : SimpleGraph V}
    (hX : X = G ∨ X = H) : X.minDegree = G.minDegree := by
  rcases hX with rfl | rfl
  · rfl
  · have hne : Nonempty V := by
      by_contra h
      have := hs.dpos
      rw [not_nonempty_iff] at h
      have : G.minDegree = 0 := by
        unfold SimpleGraph.minDegree
        simp [univ_eq_empty]
      omega
    have h1 : 0 < hist X G.minDegree := by
      rw [← hs.hist_eq]
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      exact card_pos.mpr ⟨v, by simp [dg_eq_degree, hv]⟩
    obtain ⟨v, hv⟩ := card_pos.mp h1
    have hv' : X.degree v = G.minDegree := by
      rw [← dg_eq_degree]; exact (mem_filter.1 hv).2
    apply le_antisymm
    · rw [← hv']; exact X.minDegree_le_degree v
    · apply X.le_minDegree_of_forall_le_degree
      intro w
      rw [← dg_eq_degree]
      exact hs.mindeg_of_inS (Or.inr (ty_refl X)) w

lemma inS_of_mem {X : SimpleGraph V} (hX : X = G ∨ X = H) : inS G H X := by
  rcases hX with rfl | rfl
  · exact Or.inl (ty_refl _)
  · exact Or.inr (ty_refl _)

lemma Setup.lowCnt_eq (hs : Setup G H G.minDegree) {X : SimpleGraph V} (hX : X = G ∨ X = H)
    (v : V) : lowCnt X G.minDegree v = lowNbrs X v := by
  unfold lowCnt lowNbrs lowSet
  congr 1
  ext z
  simp [mem_neighborFinset, dg_eq_degree, hs.minDegree_eq hX]

lemma Setup.mem_lowSet (hs : Setup G H G.minDegree) {X : SimpleGraph V} (hX : X = G ∨ X = H)
    (v : V) : v ∈ lowSet X ↔ dg X v = G.minDegree := by
  unfold lowSet
  simp [dg_eq_degree, hs.minDegree_eq hX]

/-- **Main theorem, part 1** (`results/edge-reconstruction/README.md`, "The first layer").
Let `G, H` be nonisomorphic graphs on a common finite vertex set with the same edge deck and at
least four edges, `G` without isolated vertices (isolates stripped).  Then, in either graph `X`,
the minimum degree is the common value `d = G.minDegree`; the set `L` of minimum-degree vertices
is independent; a vertex of degree `d + t` (`t ≥ 1`) has at most `t` neighbours in `L`; and every
vertex outside `L` keeps degree at least `d` after deleting `L`. -/
theorem first_layer (hdeck : edgeDeck G = edgeDeck H) (hne : ¬ Nonempty (G ≃g H))
    (h4 : 4 ≤ G.edgeFinset.card) (hiso : ∀ v, 0 < G.degree v)
    (X : SimpleGraph V) (hX : X = G ∨ X = H) :
    X.minDegree = G.minDegree ∧
    (∀ x y, X.Adj x y → x ∈ lowSet X → y ∈ lowSet X → False) ∧
    (∀ y t, 1 ≤ t → X.degree y = X.minDegree + t → lowNbrs X y ≤ t) ∧
    (∀ v, v ∉ lowSet X → X.minDegree ≤ remDeg X v) := by
  have hs := setup_of_deck hdeck hne h4 hiso
  have hm := hs.minDegree_eq hX
  have hXS := inS_of_mem hX
  have hbound : ∀ y t, 1 ≤ t → X.degree y = X.minDegree + t → lowNbrs X y ≤ t := by
    intro y t ht hy
    rw [← hs.lowCnt_eq hX]
    exact hs.low_nbrs t ht X hXS y (by rw [dg_eq_degree, hy, hm])
  refine ⟨hm, ?_, hbound, ?_⟩
  · intro x y hxy hx hy
    rw [hs.mem_lowSet hX] at hx hy
    exact hs.low_indep hXS hxy hx hy
  · intro v hv
    rw [hs.mem_lowSet hX] at hv
    have h1 := hs.mindeg_of_inS hXS v
    obtain ⟨t, ht⟩ : ∃ t, X.degree v = X.minDegree + t := ⟨X.degree v - X.minDegree, by
      rw [← dg_eq_degree, hm]; omega⟩
    have h2 := hbound v t (by rw [← dg_eq_degree, hm] at ht; omega) ht
    have := degree_split X v
    omega

/-- **Main theorem, part 2** ("An edge in the second layer").  If two adjacent vertices outside
`L` both have residual degree `d`, at least one of them has exactly one neighbour in `L`. -/
theorem second_layer_edge (hdeck : edgeDeck G = edgeDeck H) (hne : ¬ Nonempty (G ≃g H))
    (h4 : 4 ≤ G.edgeFinset.card) (hiso : ∀ v, 0 < G.degree v)
    (X : SimpleGraph V) (hX : X = G ∨ X = H) {b c : V} (hbc : X.Adj b c)
    (hb : b ∉ lowSet X) (hc : c ∉ lowSet X) (hrb : remDeg X b = X.minDegree)
    (hrc : remDeg X c = X.minDegree) :
    lowNbrs X b = 1 ∨ lowNbrs X c = 1 := by
  have hs := setup_of_deck hdeck hne h4 hiso
  have hm := hs.minDegree_eq hX
  have hXS := inS_of_mem hX
  rw [hs.mem_lowSet hX] at hb hc
  have sb := degree_split X b
  have sc := degree_split X c
  have mb := hs.mindeg_of_inS hXS b
  have mc := hs.mindeg_of_inS hXS c
  rw [dg_eq_degree] at hb hc mb mc
  by_contra h
  push Not at h
  have pb : 1 ≤ lowNbrs X b := by omega
  have pc : 1 ≤ lowNbrs X c := by omega
  refine hs.two_low hXS hbc ?_ ?_ ?_ ?_
  · rw [hs.lowCnt_eq hX, dg_eq_degree]; omega
  · rw [hs.lowCnt_eq hX, dg_eq_degree]; omega
  · rw [hs.lowCnt_eq hX]; omega
  · rw [hs.lowCnt_eq hX]; omega

lemma path4_perm {X₀ : SimpleGraph V} {σ : Equiv.Perm V}
    (hσ : ∀ x y, X₀.Adj (σ x) (σ y) ↔ X₀.Adj x y) (a b c e : V) :
    IsIsoPerm (path4 X₀ a b c e) (path4 X₀ (σ a) (σ b) (σ c) (σ e)) σ := by
  intro x y
  simp only [path4_adj, hσ, σ.injective.eq_iff, ne_eq]

lemma swap_aut {Y : SimpleGraph V} {u v : V} (h : ∀ w, Y.Adj u w ↔ Y.Adj v w) :
    ∀ x y, Y.Adj (Equiv.swap u v x) (Equiv.swap u v y) ↔ Y.Adj x y := by
  intro x y
  have huv : ¬ Y.Adj u v := fun h' => Y.loopless.irrefl _ ((h v).1 h')
  by_cases hxu : x = u
  · subst hxu
    rw [Equiv.swap_apply_left]
    by_cases hyu : y = x
    · subst hyu; rw [Equiv.swap_apply_left]; simp
    · by_cases hyv : y = v
      · subst hyv; rw [Equiv.swap_apply_right]; exact Y.adj_comm _ _
      · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact (h y).symm
  · by_cases hxv : x = v
    · subst hxv
      rw [Equiv.swap_apply_right]
      by_cases hyu : y = u
      · subst hyu; rw [Equiv.swap_apply_left]; exact Y.adj_comm _ _
      · by_cases hyv : y = x
        · subst hyv; rw [Equiv.swap_apply_right]; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact h y
    · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
      by_cases hyu : y = u
      · subst hyu; rw [Equiv.swap_apply_left, Y.adj_comm, ← h x, Y.adj_comm]
      · by_cases hyv : y = v
        · subst hyv; rw [Equiv.swap_apply_right, Y.adj_comm, h x, Y.adj_comm]
        · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]

/-- **Main theorem, part 3** ("The signed equation on paths").  If moreover `b` and `c` each have
exactly one neighbour in `L`, these neighbours `a ≠ e` are distinct, `a b c e` is an induced path,
each of the four vertices has exactly `d - 1` neighbours outside it, all of degree `> d`; and,
holding fixed the rest of the graph (`ext3 X a b c e`, the graph with the three path edges
erased), every one of the 24 orders `![a,b,c,e] ∘ π` of the path gives a labelled copy of `G` or
`H`, of the same type as `X` exactly when `π` is even.  Consequently `|Aut G| = |Aut H|`, no odd
permutation of the four places extends to an automorphism of the exterior, and in particular no
two of the four vertices have the same external neighbourhood. -/
theorem four_path (hdeck : edgeDeck G = edgeDeck H) (hne : ¬ Nonempty (G ≃g H))
    (h4 : 4 ≤ G.edgeFinset.card) (hiso : ∀ v, 0 < G.degree v)
    (X : SimpleGraph V) (hX : X = G ∨ X = H) {b c : V} (hbc : X.Adj b c)
    (_hb : b ∉ lowSet X) (_hc : c ∉ lowSet X) (hrb : remDeg X b = X.minDegree)
    (hrc : remDeg X c = X.minDegree) (hsb : lowNbrs X b = 1) (hsc : lowNbrs X c = 1) :
    ∃ a e, a ∈ lowSet X ∧ e ∈ lowSet X ∧ a ≠ e ∧ X.Adj a b ∧ X.Adj c e ∧
      ¬ X.Adj a c ∧ ¬ X.Adj b e ∧ ¬ X.Adj a e ∧
      (∀ i : Fin 4, (univ.filter (fun w => X.Adj (![a, b, c, e] i) w ∧
          ∀ j, w ≠ ![a, b, c, e] j)).card + 1 = X.minDegree) ∧
      (∀ i : Fin 4, ∀ w, X.Adj (![a, b, c, e] i) w → (∀ j, w ≠ ![a, b, c, e] j) →
          X.minDegree < X.degree w) ∧
      pathOrd (ext3 X a b c e) ![a, b, c, e] = X ∧
      (∀ π : Equiv.Perm (Fin 4),
        (Nonempty (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ π) ≃g G) ∨
          Nonempty (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ π) ≃g H)) ∧
        (Nonempty (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ π) ≃g X) ↔
          Equiv.Perm.sign π = 1)) ∧
      Nat.card (G ≃g G) = Nat.card (H ≃g H) ∧
      (∀ (σ : Equiv.Perm V) (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = -1 →
        (∀ x y, (ext3 X a b c e).Adj (σ x) (σ y) ↔ (ext3 X a b c e).Adj x y) →
        ¬ ∀ i, σ (![a, b, c, e] i) = ![a, b, c, e] (π i)) ∧
      (∀ i j : Fin 4, i ≠ j → ¬ ∀ w, (∀ k, w ≠ ![a, b, c, e] k) →
        (X.Adj (![a, b, c, e] i) w ↔ X.Adj (![a, b, c, e] j) w)) := by
  have hs := setup_of_deck hdeck hne h4 hiso
  have hm := hs.minDegree_eq hX
  have hXS := inS_of_mem hX
  have sb := degree_split X b
  have sc := degree_split X c
  rw [← dg_eq_degree] at sb sc
  obtain ⟨a, e, hab, hce, ha, he, hae, hnac, hnbe, hnae, hf, uniqa, uniqe⟩ :=
    hs.part3_struct hXS hbc (by omega) (by omega) (by rw [hs.lowCnt_eq hX]; exact hsb)
      (by rw [hs.lowCnt_eq hX]; exact hsc)
  obtain ⟨hT, haut⟩ := hs.twelve hXS hab hbc hce hf
  set q : Fin 4 → V := ![a, b, c, e] with hq
  have hac : a ≠ c := hf.ac
  have hbe : b ≠ e := hf.be
  have hab' : a ≠ b := hf.ab
  have hbc' : b ≠ c := hf.bc
  have hce' : c ≠ e := hf.ce
  -- the only edges inside the four vertices are the path edges
  have hext : ∀ i w, (ext3 X a b c e).Adj (q i) w ↔ X.Adj (q i) w ∧ ∀ j, w ≠ q j := by
    intro i w
    rw [ext3_adj]
    have s1 : ¬ X.Adj c a := fun h' => hnac h'.symm
    have s2 : ¬ X.Adj e b := fun h' => hnbe h'.symm
    have s3 : ¬ X.Adj e a := fun h' => hnae h'.symm
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, fun j hj => ?_⟩
      subst hj
      fin_cases i <;> fin_cases j <;> simp [hq] at h1 h2 h3 h4 <;> simp_all
    · rintro ⟨h1, h2⟩
      have w0 := h2 0; have w1 := h2 1; have w2 := h2 2; have w3 := h2 3
      simp only [hq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at w0 w1 w2 w3
      refine ⟨h1, ?_, ?_, ?_⟩ <;> tauto
  refine ⟨a, e, (hs.mem_lowSet hX a).2 ha, (hs.mem_lowSet hX e).2 he, hae, hab, hce, hnac, hnbe,
    hnae, ?_, ?_, pathOrd_ext3 hab hbc hce, ?_, ?_, ?_, ?_⟩
  · -- external neighbour counts
    intro i
    have hcount : (univ.filter (fun w => X.Adj (q i) w ∧ ∀ j, w ≠ q j)).card =
        dg (ext3 X a b c e) (q i) := by
      unfold dg
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact (hext i w).symm
    rw [hcount, hm]
    have := hf.frozenQ.2.2 i
    exact this
  · -- external neighbours have degree `> d`
    intro i w hw hwU
    rw [hm, ← dg_eq_degree]
    have h1 := hs.mindeg_of_inS hXS w
    by_contra h2
    have hwd : dg X w = G.minDegree := by omega
    have w0 := hwU 0; have w1 := hwU 1; have w2 := hwU 2; have w3 := hwU 3
    simp only [hq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at w0 w1 w2 w3
    fin_cases i <;> simp [hq] at hw
    · exact hs.low_indep hXS hw ha hwd
    · exact w0 (uniqa w hw hwd)
    · exact w3 (uniqe w hw hwd)
    · exact hs.low_indep hXS hw he hwd
  · intro π
    obtain ⟨h1, h2⟩ := hT π
    exact ⟨h1, h2⟩
  · rw [← autC_eq_natCard, ← autC_eq_natCard]; exact haut
  · -- odd symmetries of the exterior are impossible
    intro σ π hπ hσ hσq0
    have hσq : ∀ i, σ (q i) = q (π i) := hσq0
    have hiso' := path4_perm hσ a b c e
    have heq : pathOrd (ext3 X a b c e) (q ∘ π) =
        path4 (ext3 X a b c e) (σ a) (σ b) (σ c) (σ e) := by
      unfold pathOrd
      simp only [Function.comp_apply]
      rw [← hσq 0, ← hσq 1, ← hσq 2, ← hσq 3]
      rfl
    have hty : ty (pathOrd (ext3 X a b c e) (q ∘ π)) X := by
      rw [heq]
      refine ty_symm ?_
      have := isoOfPerm σ hiso'
      rw [path4_ext3 hab hbc hce] at this
      exact ⟨this⟩
    have := (hT π).2.1 hty
    rw [hπ] at this
    exact absurd this (by decide)
  · -- twins are impossible
    intro i j hij htw
    have htw0 : ∀ w, (ext3 X a b c e).Adj (q i) w ↔ (ext3 X a b c e).Adj (q j) w := by
      intro w
      rw [hext i w, hext j w]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(htw w h2).1 h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(htw w h2).2 h1, h2⟩
    have hinj := hf.frozenQ.1
    refine (?_ : ∀ (σ : Equiv.Perm V) (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = -1 →
        (∀ x y, (ext3 X a b c e).Adj (σ x) (σ y) ↔ (ext3 X a b c e).Adj x y) →
        ¬ ∀ k, σ (q k) = q (π k)) (Equiv.swap (q i) (q j)) (Equiv.swap i j)
      (Equiv.Perm.sign_swap hij) (swap_aut htw0) ?_
    · intro σ π hπ hσ hσq
      have hiso' := path4_perm hσ a b c e
      have heq : pathOrd (ext3 X a b c e) (q ∘ π) =
          path4 (ext3 X a b c e) (σ a) (σ b) (σ c) (σ e) := by
        unfold pathOrd
        simp only [Function.comp_apply]
        rw [← hσq 0, ← hσq 1, ← hσq 2, ← hσq 3]
        rfl
      have hty : ty (pathOrd (ext3 X a b c e) (q ∘ π)) X := by
        rw [heq]
        refine ty_symm ?_
        have := isoOfPerm σ hiso'
        rw [path4_ext3 hab hbc hce] at this
        exact ⟨this⟩
      have := (hT π).2.1 hty
      rw [hπ] at this
      exact absurd this (by decide)
    · intro k
      by_cases hki : k = i
      · subst hki; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hkj : k = j
        · subst hkj; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj,
            Equiv.swap_apply_of_ne_of_ne (hinj.ne hki) (hinj.ne hkj)]

end Main

/-! ## Stripping isolated vertices -/

section Strip

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The vertices of positive degree. -/
abbrev NZ (B : SimpleGraph W) : Type _ := {w : W // 0 < B.degree w}

/-- `G` with its isolated vertices removed: the subgraph induced on the vertices of positive
degree (this is `G.induce {v | 0 < G.degree v}`). -/
def strip (G : SimpleGraph V) : SimpleGraph (NZ G) := G.comap (Function.Embedding.subtype _)

lemma strip_adj (G : SimpleGraph V) (x y : NZ G) : (strip G).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- `strip G` is Mathlib's induced subgraph on the vertices of positive degree. -/
lemma strip_iso_induce (G : SimpleGraph V) :
    Nonempty (strip G ≃g G.induce {v | 0 < G.degree v}) :=
  ⟨⟨Equiv.refl _, Iff.rfl⟩⟩

/-- Equality up to isolated vertices: an adjacency-preserving bijection between the vertices of
positive degree. -/
def CoreEq (B : SimpleGraph W) (A : SimpleGraph V) : Prop :=
  ∃ ψ : NZ B ≃ NZ A, ∀ x y : NZ B, B.Adj x y ↔ A.Adj (ψ x) (ψ y)

lemma CoreEq.symm {B : SimpleGraph W} {A : SimpleGraph V} (h : CoreEq B A) : CoreEq A B := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ.symm, fun x y => ?_⟩
  rw [hψ]; simp

lemma CoreEq.trans {U : Type*} [Fintype U] [DecidableEq U] {B : SimpleGraph W}
    {A : SimpleGraph V} {C : SimpleGraph U} (h1 : CoreEq B A) (h2 : CoreEq A C) :
    CoreEq B C := by
  obtain ⟨ψ, hψ⟩ := h1
  obtain ⟨χ, hχ⟩ := h2
  exact ⟨ψ.trans χ, fun x y => (hψ x y).trans (hχ _ _)⟩

/-- Every vertex outside the range of `j` is isolated in `A`. -/
def OutIso (A : SimpleGraph V) (j : W ↪ V) : Prop := ∀ v, (∀ w, j w ≠ v) → ∀ u, ¬ A.Adj v u

lemma OutIso.mem_range {A : SimpleGraph V} {j : W ↪ V} (h : OutIso A j) {v u : V}
    (hvu : A.Adj v u) : ∃ w, j w = v := by
  exact Classical.by_contradiction fun hc => h v (fun w hw => hc ⟨w, hw⟩) u hvu

lemma comap_degree {A : SimpleGraph V} {j : W ↪ V} (h : OutIso A j) (w : W) :
    (A.comap j).degree w = A.degree (j w) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← Finset.card_map j]
  congr 1
  ext v
  simp only [mem_map, mem_neighborFinset, comap_adj]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro hv
    obtain ⟨u, rfl⟩ := h.mem_range hv.symm
    exact ⟨u, hv, rfl⟩

lemma coreEq_comap {A : SimpleGraph V} {j : W ↪ V} (h : OutIso A j) :
    CoreEq (A.comap j) A := by
  let f : NZ (A.comap j) → NZ A := fun x => ⟨j x.1, by rw [← comap_degree h]; exact x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact j.injective (congrArg Subtype.val hxy)
    · intro v
      obtain ⟨u, hu⟩ := (A.degree_pos_iff_exists_adj v.1).1 v.2
      obtain ⟨w, hw⟩ := h.mem_range hu
      refine ⟨⟨w, ?_⟩, ?_⟩
      · have := comap_degree h w
        rw [hw] at this
        convert v.2 using 1
        exact this
      · apply Subtype.ext; exact hw
  refine ⟨Equiv.ofBijective f hf, fun x y => ?_⟩
  simp [f]

lemma coreEq_of_iso {B : SimpleGraph W} {A : SimpleGraph V} (φ : B ≃g A) : CoreEq B A := by
  have h := coreEq_comap (A := A) (j := φ.toEquiv.toEmbedding) (fun v hv _ _ => hv (φ.symm v) (by simp))
  have hB : A.comap φ.toEquiv.toEmbedding = B := by
    ext x y; exact φ.map_adj_iff
  rw [hB] at h
  exact h

lemma not_adj_of_not_pos {B : SimpleGraph W} {w : W} (h : ¬ 0 < B.degree w) (u : W) :
    ¬ B.Adj w u := fun hu => h ((B.degree_pos_iff_exists_adj w).2 ⟨u, hu⟩)

/-- Two graphs on vertex sets of the same size that agree up to isolated vertices are
isomorphic. -/
lemma iso_of_coreEq {B : SimpleGraph W} {A : SimpleGraph V}
    (hc : Fintype.card W = Fintype.card V) (h : CoreEq B A) : Nonempty (B ≃g A) := by
  obtain ⟨ψ, hψ⟩ := h
  have hc2 : Fintype.card {w // ¬ 0 < B.degree w} = Fintype.card {v // ¬ 0 < A.degree v} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr ψ, hc]
  let χ := Fintype.equivOfCardEq hc2
  let Φ : W ≃ V := (Equiv.sumCompl (fun w => 0 < B.degree w)).symm.trans
    ((ψ.sumCongr χ).trans (Equiv.sumCompl (fun v => 0 < A.degree v)))
  have hpos : ∀ x (hx : 0 < B.degree x), Φ x = (ψ ⟨x, hx⟩).1 := by
    intro x hx; simp [Φ, Equiv.sumCompl, hx]
  have hneg : ∀ x (hx : ¬ 0 < B.degree x), Φ x = (χ ⟨x, hx⟩).1 := by
    intro x hx; simp [Φ, Equiv.sumCompl, hx]
  refine ⟨⟨Φ, fun {x y} => ?_⟩⟩
  by_cases hx : 0 < B.degree x
  · by_cases hy : 0 < B.degree y
    · rw [hpos x hx, hpos y hy]
      exact (hψ ⟨x, hx⟩ ⟨y, hy⟩).symm
    · rw [hneg y hy]
      constructor
      · intro h; exact absurd h.symm (not_adj_of_not_pos (χ ⟨y, hy⟩).2 _)
      · intro h; exact absurd h.symm (not_adj_of_not_pos hy _)
  · rw [hneg x hx]
    constructor
    · intro h; exact absurd h (not_adj_of_not_pos (χ ⟨x, hx⟩).2 _)
    · intro h; exact absurd h (not_adj_of_not_pos hx _)

variable (W) in
/-- Transport of an isomorphism class on `V` to one on `W` agreeing with it up to isolated
vertices (arbitrary if there is none). -/
noncomputable def stripCls (c : IsoClass V) : IsoClass W :=
  if h : ∃ B : SimpleGraph W, CoreEq B (@Quotient.out _ (isoSetoid V) c) then cls h.choose
  else cls ⊥

lemma stripCls_spec {B : SimpleGraph W} {A : SimpleGraph V} (h : CoreEq B A) :
    stripCls W (cls A) = cls B := by
  have hA : Nonempty ((@Quotient.out _ (isoSetoid V) (cls A)) ≃g A) :=
    Quotient.exact (s := isoSetoid V) (Quotient.out_eq (cls A))
  have h' : CoreEq B (@Quotient.out _ (isoSetoid V) (cls A)) :=
    h.trans (coreEq_of_iso hA.some).symm
  have hex : ∃ B : SimpleGraph W, CoreEq B (@Quotient.out _ (isoSetoid V) (cls A)) := ⟨B, h'⟩
  unfold stripCls
  split_ifs
  apply Quotient.sound
  exact iso_of_coreEq rfl (hex.choose_spec.trans h'.symm)

lemma comap_deleteEdges (A : SimpleGraph V) (j : W ↪ V) (e : Sym2 W) :
    (A.deleteEdges {Sym2.map j e}).comap j = (A.comap j).deleteEdges {e} := by
  ext x y
  simp only [comap_adj, deleteEdges_adj, Set.mem_singleton_iff]
  rw [← Sym2.map_mk, (Sym2.map.injective j.injective).eq_iff]

lemma edgeFinset_comap_map {A : SimpleGraph V} {j : W ↪ V} (h : OutIso A j) :
    (A.comap j).edgeFinset.map ⟨Sym2.map j, Sym2.map.injective j.injective⟩ = A.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
  simp only [mem_map, mem_edgeFinset, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e', he', hee⟩
    induction e' using Sym2.ind with
    | _ a b =>
    rw [Sym2.map_mk] at hee
    rw [← hee]; exact he'
  · intro hxy
    obtain ⟨a, rfl⟩ := h.mem_range hxy
    obtain ⟨b, rfl⟩ := h.mem_range hxy.symm
    exact ⟨s(a, b), hxy, by rw [Sym2.map_mk]⟩

lemma card_edgeFinset_comap {A : SimpleGraph V} {j : W ↪ V} (h : OutIso A j) :
    (A.comap j).edgeFinset.card = A.edgeFinset.card := by
  rw [← edgeFinset_comap_map h, card_map]

/-- The edge deck of a graph with isolated vertices outside `j` removed is computed from the
original edge deck (the cards may have new isolated vertices). -/
lemma edgeDeck_comap {A : SimpleGraph V} {j : W ↪ V} (h : OutIso A j) :
    edgeDeck (A.comap j) = (edgeDeck A).map (stripCls W) := by
  unfold edgeDeck
  conv_rhs => rw [← edgeFinset_comap_map h]
  rw [Finset.map_val, Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  simp only [Function.comp_apply, Function.Embedding.coeFn_mk]
  symm
  apply stripCls_spec
  rw [← comap_deleteEdges]
  apply coreEq_comap
  intro v hv u hvu
  exact h v hv u (deleteEdges_adj.1 hvu).1

lemma outIso_subtype (G : SimpleGraph V) :
    OutIso G (Function.Embedding.subtype (fun v => 0 < G.degree v)) := by
  intro v hv u hvu
  exact hv ⟨v, (G.degree_pos_iff_exists_adj v).2 ⟨u, hvu⟩⟩ rfl

lemma card_NZ (G : SimpleGraph V) : Fintype.card (NZ G) = Fintype.card V - hist G 0 := by
  rw [Fintype.card_subtype, hist, ← card_univ, ← card_filter_add_card_filter_not (s := univ)
    (fun v => 0 < G.degree v)]
  have : univ.filter (fun w => dg G w = 0) = univ.filter (fun v => ¬ 0 < G.degree v) := by
    ext v; simp [dg_eq_degree]
  rw [this]; omega


/-- **Stripping isolated vertices** (`README.md`, "Conventions and degree information").
Let `G, H` be nonisomorphic graphs on a common finite vertex set with the same edge deck and at
least four edges.  Remove from each graph its isolated vertices.  Then the two stripped graphs
have equally many vertices, so the stripped `H` has a labelled copy `H'` on the vertex set of
the stripped `G`; and the pair `strip G, H'` is again a nonisomorphic pair with equal edge decks,
the same number of edges, no isolated vertices, and unchanged vertex degrees. -/
theorem strip_isolates {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H)
    (hne : ¬ Nonempty (G ≃g H)) (h4 : 4 ≤ G.edgeFinset.card) :
    ∃ H' : SimpleGraph (NZ G),
      Nonempty (H' ≃g strip H) ∧
      edgeDeck (strip G) = edgeDeck H' ∧
      ¬ Nonempty (strip G ≃g H') ∧
      (strip G).edgeFinset.card = G.edgeFinset.card ∧
      (∀ v, (strip G).degree v = G.degree v.1) ∧
      (∀ v, 0 < (strip G).degree v) := by
  have hcard : Fintype.card (NZ G) = Fintype.card (NZ H) := by
    rw [card_NZ, card_NZ, hist_eq_of_deck hdeck h4 0]
  let e : NZ G ≃ NZ H := Fintype.equivOfCardEq hcard
  let jG : NZ G ↪ V := Function.Embedding.subtype _
  let jH : NZ G ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hG : OutIso G jG := outIso_subtype G
  have hH : OutIso H jH := by
    intro v hv u hvu
    have hp : 0 < H.degree v := (H.degree_pos_iff_exists_adj v).2 ⟨u, hvu⟩
    exact hv (e.symm ⟨v, hp⟩) (by simp [jH])
  let H' : SimpleGraph (NZ G) := H.comap jH
  have hdeg : ∀ v, (strip G).degree v = G.degree v.1 := fun v => comap_degree hG v
  refine ⟨H', ⟨⟨e, fun {x y} => Iff.rfl⟩⟩, ?_, ?_, card_edgeFinset_comap hG, hdeg, ?_⟩
  · change edgeDeck (G.comap jG) = edgeDeck (H.comap jH)
    rw [edgeDeck_comap hG, edgeDeck_comap hH, hdeck]
  · rintro ⟨φ⟩
    have h1 : CoreEq G H :=
      ((coreEq_comap hG).symm.trans (coreEq_of_iso φ)).trans (coreEq_comap hH)
    exact hne (iso_of_coreEq rfl h1)
  · intro v; rw [hdeg]; exact v.2

/-- **Parts 1–3 for arbitrary graphs, isolated vertices included.**  Let `G, H` be
nonisomorphic graphs on a common finite vertex set with the same edge deck and at least four
edges.  Strip their isolated vertices, and let `H'` be the labelled copy of the stripped `H` on
the vertex set of the stripped `G` given by `strip_isolates`.  Then the conclusions of
`first_layer`, `second_layer_edge` and `four_path` hold for `X = strip G` and `X = H'`. -/
theorem layers_after_stripping {G H : SimpleGraph V} (hdeck : edgeDeck G = edgeDeck H)
    (hne : ¬ Nonempty (G ≃g H)) (h4 : 4 ≤ G.edgeFinset.card) :
    ∃ H' : SimpleGraph (NZ G),
      Nonempty (H' ≃g strip H) ∧
      edgeDeck (strip G) = edgeDeck H' ∧
      ¬ Nonempty (strip G ≃g H') ∧
      (∀ v, 0 < (strip G).degree v) ∧
      -- part 1
      (∀ X, X = strip G ∨ X = H' →
        X.minDegree = (strip G).minDegree ∧
        (∀ x y, X.Adj x y → x ∈ lowSet X → y ∈ lowSet X → False) ∧
        (∀ y t, 1 ≤ t → X.degree y = X.minDegree + t → lowNbrs X y ≤ t) ∧
        (∀ v, v ∉ lowSet X → X.minDegree ≤ remDeg X v)) ∧
      -- part 2
      (∀ X, X = strip G ∨ X = H' → ∀ b c, X.Adj b c → b ∉ lowSet X → c ∉ lowSet X →
        remDeg X b = X.minDegree → remDeg X c = X.minDegree →
        lowNbrs X b = 1 ∨ lowNbrs X c = 1) ∧
      -- part 3
      (∀ X, X = strip G ∨ X = H' → ∀ b c, X.Adj b c → b ∉ lowSet X → c ∉ lowSet X →
        remDeg X b = X.minDegree → remDeg X c = X.minDegree →
        lowNbrs X b = 1 → lowNbrs X c = 1 →
        ∃ a e, a ∈ lowSet X ∧ e ∈ lowSet X ∧ a ≠ e ∧ X.Adj a b ∧ X.Adj c e ∧
          ¬ X.Adj a c ∧ ¬ X.Adj b e ∧ ¬ X.Adj a e ∧
          (∀ i : Fin 4, (univ.filter (fun w => X.Adj (![a, b, c, e] i) w ∧
              ∀ j, w ≠ ![a, b, c, e] j)).card + 1 = X.minDegree) ∧
          (∀ i : Fin 4, ∀ w, X.Adj (![a, b, c, e] i) w → (∀ j, w ≠ ![a, b, c, e] j) →
              X.minDegree < X.degree w) ∧
          pathOrd (ext3 X a b c e) ![a, b, c, e] = X ∧
          (∀ π : Equiv.Perm (Fin 4),
            (Nonempty (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ π) ≃g strip G) ∨
              Nonempty (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ π) ≃g H')) ∧
            (Nonempty (pathOrd (ext3 X a b c e) (![a, b, c, e] ∘ π) ≃g X) ↔
              Equiv.Perm.sign π = 1)) ∧
          Nat.card (strip G ≃g strip G) = Nat.card (H' ≃g H') ∧
          (∀ (σ : Equiv.Perm (NZ G)) (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = -1 →
            (∀ x y, (ext3 X a b c e).Adj (σ x) (σ y) ↔ (ext3 X a b c e).Adj x y) →
            ¬ ∀ i, σ (![a, b, c, e] i) = ![a, b, c, e] (π i)) ∧
          (∀ i j : Fin 4, i ≠ j → ¬ ∀ w, (∀ k, w ≠ ![a, b, c, e] k) →
            (X.Adj (![a, b, c, e] i) w ↔ X.Adj (![a, b, c, e] j) w))) := by
  obtain ⟨H', hH', hd, hn, hE, -, hpos⟩ := strip_isolates hdeck hne h4
  have h4' : 4 ≤ (strip G).edgeFinset.card := by rw [hE]; exact h4
  exact ⟨H', hH', hd, hn, hpos,
    fun X hX => first_layer hd hn h4' hpos X hX,
    fun X hX b c hbc hb hc hrb hrc => second_layer_edge hd hn h4' hpos X hX hbc hb hc hrb hrc,
    fun X hX b c hbc hb hc hrb hrc hsb hsc =>
      four_path hd hn h4' hpos X hX hbc hb hc hrb hrc hsb hsc⟩

end Strip

end EdgeReconstructionMinDegree
