import Conjectures.ToleranceOneLeray.Leray
import Conjectures.ToleranceOneLeray.Product
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Sum.Order

/-!
# Leray numbers of joins and intersections

The Leray number of an intersection is at most the sum of the Leray numbers. This is the case of
simplicial complexes of the bound for the regularity of a product of modules. The proof starts with
the join of the two complexes on two copies of the points, and identifies the two copies of one
point after the other.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k]

omit [Fintype V] in
theorem res_join (S : Finset V) (X Y : Set (Finset V)) (W : Finset V) :
    res (join S X Y) W = join S (res X W) (res Y W) := by
  ext F
  simp only [res, join, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, inter_subset_left.trans h3⟩, h2, sdiff_subset.trans h3⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨h1, h3⟩, ?_⟩
    rw [← sdiff_union_inter F S]
    exact union_subset h4 h2

/-- The Leray number of a join is at most the sum of the Leray numbers. -/
theorem RegLE.join_points {ε : V → Finset V → k} (hε : Inc ε) (S : Finset V) {X Y : Set (Finset V)}
    (hX : Down X) (hY : Down Y) (hXS : ∀ F ∈ X, F ⊆ S) (hYS : ∀ F ∈ Y, Disjoint F S) {m n : ℕ}
    (h1 : RegLE ε X m) (h2 : RegLE ε Y n) : RegLE ε (join S X Y) (m + n) := by
  intro W s hs
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have e : (o.toDecidableEq : DecidableEq V) = ‹DecidableEq V› := Subsingleton.elim _ _
  rw [relExact_iff_exactAt (down_res (down_join hX hY S) W), res_join]
  refine ExactAt.congr_sign (inc_orderSign o) hε ?_
  refine exactAt_join S (down_res hX W) (down_res hY W) (fun F hF => hXS F hF.1)
    (fun F hF => hYS F hF.1) fun p q hpq => ?_
  rcases Nat.lt_or_ge m p with hp | hp
  · exact Or.inl (((relExact_iff_exactAt (down_res hX W)).mp (h1 W p hp)).congr_sign hε
      (inc_orderSign o))
  · exact Or.inr (((relExact_iff_exactAt (down_res hY W)).mp (h2 W q (by omega))).congr_sign hε
      (inc_orderSign o))

/-- The Leray number of an intersection is at most the sum of the Leray numbers. -/
theorem RegLE.inter {ε : V → Finset V → k} (hε : Inc ε) {X Y : Set (Finset V)}
    (hX : Down X) (hY : Down Y) {m n : ℕ} (h1 : RegLE ε X m) (h2 : RegLE ε Y n) :
    RegLE ε (X ∩ Y) (m + n) := by
  let o : LinearOrder (V ⊕ V) := LinearOrder.lift' (Fintype.equivFin (V ⊕ V))
    (Fintype.equivFin (V ⊕ V)).injective
  set ε' : V ⊕ V → Finset (V ⊕ V) → k := orderSign k o with hε'def
  have hε' : Inc ε' := inc_orderSign o
  let pl : Finset (V ⊕ V) → Finset V := fun S => univ.filter fun v => Sum.inl v ∈ S
  let pr : Finset (V ⊕ V) → Finset V := fun S => univ.filter fun v => Sum.inr v ∈ S
  have hpl : ∀ S v, v ∈ pl S ↔ Sum.inl v ∈ S := fun S v => by simp [pl]
  have hpr : ∀ S v, v ∈ pr S ↔ Sum.inr v ∈ S := fun S v => by simp [pr]
  -- change of signs
  have hsign : ∀ {ε₁ ε₂ : V → Finset V → k} (_ : Inc ε₁) (_ : Inc ε₂) {Z : Set (Finset V)}
      (_ : Down Z) {a : ℕ}, RegLE ε₁ Z a → RegLE ε₂ Z a := fun i1 i2 Z hZ a h =>
    (isLeray_iff i2 hZ).mp ((isLeray_iff i1 hZ).mpr h)
  -- the join on two copies
  let L : Finset (V ⊕ V) := univ.map Function.Embedding.inl
  have hL : ∀ v, Sum.inl v ∈ L := fun v => by simp [L]
  have hL' : ∀ v, Sum.inr v ∉ L := fun v => by simp [L]
  have cut : ∀ (Z : Set (Finset (V ⊕ V))) (_ : Down Z) (T : Finset (V ⊕ V)) (a : ℕ),
      RegLE ε' Z a → RegLE ε' (res Z T) a := fun Z hZ T a h W s hs => by
    have : res (res Z T) W = res Z (T ∩ W) := by
      ext F; simp only [res, Set.mem_ofPred_eq, subset_inter_iff, and_assoc]
    rw [this]; exact h _ s hs
  let X' : Set (Finset (V ⊕ V)) := {S | pl S ∈ X}
  let Y' : Set (Finset (V ⊕ V)) := {S | pr S ∈ Y}
  have hX' : Down X' := fun S hS T hT => hX _ hS _ fun v hv => by rw [hpl] at hv ⊢; exact hT hv
  have hY' : Down Y' := fun S hS T hT => hY _ hS _ fun v hv => by rw [hpr] at hv ⊢; exact hT hv
  have hX'' : RegLE ε' X' m := RegLE.of_preimage hε' Function.Embedding.inl hX
    (hsign hε (inc_pullSign _ hε') hX h1)
  have hY'' : RegLE ε' Y' n := RegLE.of_preimage hε' Function.Embedding.inr hY
    (hsign hε (inc_pullSign _ hε') hY h2)
  have hJ := RegLE.join_points hε' L (down_res hX' L) (down_res hY' Lᶜ) (fun F hF => hF.2)
    (fun F hF => disjoint_left.mpr fun x hx => by simpa using hF.2 hx)
    (cut _ hX' L _ hX'') (cut _ hY' Lᶜ _ hY'')
  -- identify the points of `T`
  let Z : Finset V → Set (Finset (V ⊕ V)) := fun T =>
    {S | (∀ v ∈ T, Sum.inr v ∉ S) ∧ pl S ∈ X ∧ pr S ∪ (pl S ∩ T) ∈ Y}
  have hZd : ∀ T, Down (Z T) := fun T S hS S' hS' =>
    ⟨fun v hv h => hS.1 v hv (hS' h), hX' _ hS.2.1 _ hS', hY _ hS.2.2 _
      (union_subset_union (fun v hv => by rw [hpr] at hv ⊢; exact hS' hv)
        (inter_subset_inter_right fun v hv => by rw [hpl] at hv ⊢; exact hS' hv))⟩
  have hZ : ∀ T, RegLE ε' (Z T) (m + n) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      convert hJ using 1
      ext S
      have e1 : pl (S ∩ L) = pl S := by ext v; simp [hpl, hL]
      have e2 : pr (S \ L) = pr S := by ext v; simp [hpr, hL']
      simp only [Z, join, res, X', Y', Set.mem_ofPred_eq, e1, e2, notMem_empty, false_imp_iff,
        implies_true, true_and, inter_empty, union_empty, inter_subset_right, and_true]
      refine and_congr_right fun _ => (and_iff_left ?_).symm
      exact fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
    | insert v T hv ih =>
      have h3 := ih.identify hε' (hZd T) (v := Sum.inl v) (v' := Sum.inr v) (by simp)
      convert h3 using 1
      ext S
      have e1 : pl (insert (Sum.inr v) S) = pl S := by ext u; simp [hpl]
      have e2 : pr (insert (Sum.inr v) S) = insert v (pr S) := by ext u; simp [hpr]
      simp only [Z, glue, Set.mem_ofPred_eq, e1, e2, mem_insert, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6, h7⟩
        have h8 : pr S ∪ pl S ∩ T ∈ Y :=
          hY _ h7 _ (union_subset_union_right (inter_subset_inter_left (subset_insert _ _)))
        refine ⟨h4, ⟨h5, h6, h8⟩, fun h9 => ⟨fun u hu => ?_, h6, ?_⟩⟩
        · simp only [Sum.inr.injEq, not_or]
          exact ⟨fun e => hv (e ▸ hu), h5 u hu⟩
        · rwa [insert_union, ← union_insert, ← inter_insert_of_mem ((hpl S v).mpr h9)]
      · rintro ⟨h4, ⟨h5, h6, h7⟩, h8⟩
        refine ⟨⟨h4, h5⟩, h6, ?_⟩
        by_cases h9 : Sum.inl v ∈ S
        · have := (h8 h9).2.2
          rwa [insert_union, ← union_insert, ← inter_insert_of_mem ((hpl S v).mpr h9)] at this
        · rwa [inter_insert_of_notMem fun h => h9 ((hpl S v).mp h)]
  have hXY : Down (X ∩ Y) := fun F hF G hG => ⟨hX _ hF.1 _ hG, hY _ hF.2 _ hG⟩
  have hfin := RegLE.comap Function.Embedding.inl (hZd univ) (hZ univ)
  refine hsign (inc_pullSign Function.Embedding.inl hε') hε hXY ?_
  convert hfin using 1
  ext F
  have e1 : pl (F.map Function.Embedding.inl) = F := by ext v; simp [hpl]
  have e2 : pr (F.map Function.Embedding.inl) = ∅ := by ext v; simp [hpr]
  simp only [Z, Set.mem_ofPred_eq, e1, e2, inter_univ, empty_union, Set.mem_inter_iff]
  exact (and_iff_right fun v _ => by simp).symm

/-- The intersection of a finite family of complexes with Leray number at most `m`. -/
theorem RegLE.iInter {ε : V → Finset V → k} (hε : Inc ε) {ι : Type*} [DecidableEq ι]
    (T : Finset ι) {X : ι → Set (Finset V)} {m : ℕ} (hX : ∀ i ∈ T, Down (X i))
    (h : ∀ i ∈ T, RegLE ε (X i) m) : RegLE ε {F | ∀ i ∈ T, F ∈ X i} (#T * m) := by
  induction T using Finset.induction_on with
  | empty =>
    intro W s hs
    have hd : Down (res {F : Finset V | ∀ i ∈ (∅ : Finset ι), F ∈ X i} W) :=
      fun F hF G hG => ⟨by simp, hG.trans hF.2⟩
    rw [relExact_iff_exactAt hd]
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · refine exactAt_of_large fun F hF => ?_
      rw [subset_empty.mp hF.2, card_empty]; exact (Nat.zero_le _).trans_lt hs
    · have hc : ∀ F ∈ res {F : Finset V | ∀ i ∈ (∅ : Finset ι), F ∈ X i} W,
          insert v F ∈ res {F : Finset V | ∀ i ∈ (∅ : Finset ι), F ∈ X i} W := fun F hF =>
        ⟨fun i hi => absurd hi (notMem_empty i), insert_subset hv hF.2⟩
      exact exactAt_cone hε hc s
  | insert i T hi ih =>
    have h1 := RegLE.inter hε (hX i (mem_insert_self _ _)) (Y := {F | ∀ j ∈ T, F ∈ X j})
      (fun F hF G hG j hj => hX j (mem_insert_of_mem hj) _ (hF j hj) _ hG)
      (h i (mem_insert_self _ _)) (ih (fun j hj => hX j (mem_insert_of_mem hj))
        fun j hj => h j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    convert h1 using 1
    ext F; simp

end ToleranceOneLeray
