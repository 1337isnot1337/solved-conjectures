import Conjectures.ToleranceOneLeray.Duality
import Conjectures.ToleranceOneLeray.Collapse
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Prod.Lex.Basic

/-!
# The topological colourful Helly theorem

The theorem of Kalai and Meshulam for partition matroids: let the points of a `(m - 1)`-Leray
complex be divided into `m` classes. If every set with at most one point of each class is a face,
then one of the classes is a face.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

section Double

variable {V : Type*} [LinearOrder V] {k : Type*} [Field k]

/-- The order on two copies of `V` in which the two copies of a point are neighbours. -/
@[instance_reducible]
def doubleOrder (V : Type*) [LinearOrder V] : LinearOrder (V ⊕ V) :=
  LinearOrder.lift' (fun x => toLex (Sum.elim id id x, x.isRight) : V ⊕ V → V ×ₗ Bool) (by
    rintro (a | a) (b | b) h <;> simp at h ⊢ <;> exact h)

theorem double_lt (x y : V ⊕ V) : (doubleOrder V).lt x y ↔
    Sum.elim id id x < Sum.elim id id y ∨
      Sum.elim id id x = Sum.elim id id y ∧ x.isRight < y.isRight := by
  change toLex (Sum.elim id id x, x.isRight) < toLex (Sum.elim id id y, y.isRight) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]

/-- The signs on two copies of `V`. -/
noncomputable def dsg (k : Type*) [Field k] (V : Type*) [LinearOrder V] :
    V ⊕ V → Finset (V ⊕ V) → k := orderSign k (doubleOrder V)

theorem dsg_inl (u : V) (A B : Finset V) :
    dsg k V (Sum.inl u) (A.disjSum B) = sg k V u A * sg k V u B := by
  let := doubleOrder V
  simp only [dsg, sg, orderSign]
  rw [← pow_add, ← card_disjSum]
  congr 2
  ext (x | x) <;> simp [double_lt, mem_filter]

theorem dsg_inr (u : V) (A B : Finset V) :
    dsg k V (Sum.inr u) (A.disjSum B) =
      (if u ∈ A then -1 else 1) * (sg k V u A * sg k V u B) := by
  let := doubleOrder V
  have h1 : #{x ∈ A | x ≤ u} = #{x ∈ A | x < u} + if u ∈ A then 1 else 0 := by
    by_cases h : u ∈ A
    · have : ({x ∈ A | x ≤ u} : Finset V) = insert u {x ∈ A | x < u} := by
        ext x; simp only [mem_filter, mem_insert, le_iff_lt_or_eq]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          exacts [Or.inr ⟨h1, h2⟩, Or.inl h2]
        · rintro (rfl | ⟨h1, h2⟩)
          exacts [⟨h, Or.inr rfl⟩, ⟨h1, Or.inl h2⟩]
      rw [this, card_insert_of_notMem (by simp), ite_eq_left h]
    · rw [ite_eq_right h, add_zero]
      congr 1
      ext x; simp only [mem_filter, le_iff_lt_or_eq]
      exact and_congr_right fun h1 => or_iff_left fun e => h (e ▸ h1)
  have h2 : dsg k V (Sum.inr u) (A.disjSum B) = (-1) ^ (#{x ∈ A | x ≤ u} + #{x ∈ B | x < u}) := by
    simp only [dsg, orderSign]
    rw [← card_disjSum]
    congr 2
    ext (x | x) <;> simp [double_lt, mem_filter, le_iff_lt_or_eq]
  rw [h2, h1]
  simp only [sg, orderSign]
  split_ifs <;> ring

/-- The chain map induced by the map from two copies of `V` to `V`. -/
def push (w : Finset (V ⊕ V) → k) (G : Finset V) : k := ∑ A ∈ G.powerset, w (A.disjSum (G \ A))

theorem insert_inl_disjSum (u : V) (A B : Finset V) :
    insert (Sum.inl u) (A.disjSum B) = (insert u A).disjSum B := by ext (x | x) <;> simp

theorem insert_inr_disjSum (u : V) (A B : Finset V) :
    insert (Sum.inr u) (A.disjSum B) = A.disjSum (insert u B) := by ext (x | x) <;> simp

theorem sg_insert_self (u : V) (B : Finset V) : sg k V u (insert u B) = sg k V u B := by
  simp only [sg, orderSign]
  congr 2
  rw [filter_insert, ite_eq_right (lt_irrefl u)]

theorem push_boundary [Fintype V] (w : Finset (V ⊕ V) → k) :
    push (boundary (dsg k V) w) = boundary (sg k V) (push w) := by
  funext G
  let a : V → Finset V → k := fun u A =>
    (if u ∈ A then 0 else dsg k V (Sum.inl u) (A.disjSum (G \ A)) *
      w ((insert u A).disjSum (G \ A))) +
    (if u ∈ G \ A then 0 else dsg k V (Sum.inr u) (A.disjSum (G \ A)) *
      w (A.disjSum (insert u (G \ A))))
  have h1 : push (boundary (dsg k V) w) G = ∑ u, ∑ A ∈ G.powerset, a u A := by
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [boundary_apply, sum_add_distrib]
    have e : ∀ f : V ⊕ V → k, ∑ x ∈ (A.disjSum (G \ A))ᶜ, f x =
        ∑ x, if x ∈ A.disjSum (G \ A) then 0 else f x := fun f => by
      rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ A.disjSum (G \ A)),
        sum_eq_zero (fun x hx => ite_eq_left (mem_filter.mp hx).2), zero_add]
      refine sum_congr (by ext x; simp) fun x hx => ?_
      exact (ite_eq_right (mem_filter.mp hx).2).symm
    rw [e, Fintype.sum_sum_type]
    simp only [inl_mem_disjSum, inr_mem_disjSum, insert_inl_disjSum, insert_inr_disjSum]
  rw [h1, boundary_apply, ← sum_add_sum_compl G]
  have h2 : ∑ u ∈ G, ∑ A ∈ G.powerset, a u A = 0 := by
    refine sum_eq_zero fun u hu => ?_
    obtain ⟨G', hG', rfl⟩ : ∃ G', u ∉ G' ∧ insert u G' = G :=
      ⟨G.erase u, notMem_erase u G, insert_erase hu⟩
    rw [sum_powerset_insert hG', ← sum_add_distrib]
    refine sum_eq_zero fun A hA => ?_
    have hAG := mem_powerset.mp hA
    have huA : u ∉ A := fun h => hG' (hAG h)
    have e1 : insert u G' \ A = insert u (G' \ A) := insert_sdiff_of_notMem _ huA
    have e2 : insert u G' \ insert u A = G' \ A := by
      ext x; simp only [mem_sdiff, mem_insert]
      by_cases hx : x = u
      · subst hx; simp [hG']
      · simp [hx]
    have h3 : u ∉ G' \ A := fun h => hG' (mem_sdiff.mp h).1
    simp only [a, e1, e2, mem_insert_self, ite_true, ite_eq_right huA, ite_eq_right h3, zero_add,
      add_zero, dsg_inl, dsg_inr, sg_insert_self]
    ring
  rw [h2, zero_add]
  refine sum_congr rfl fun u hu => ?_
  have hu' : u ∉ G := by simpa using hu
  rw [push, sum_powerset_insert hu', ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  have hAG := mem_powerset.mp hA
  have huA : u ∉ A := fun h => hu' (hAG h)
  have h3 : u ∉ G \ A := fun h => hu' (mem_sdiff.mp h).1
  have e1 : insert u G \ A = insert u (G \ A) := insert_sdiff_of_notMem _ huA
  have e2 : insert u G \ insert u A = G \ A := by
    ext x; simp only [mem_sdiff, mem_insert]
    by_cases hx : x = u
    · subst hx; simp [hu']
    · simp [hx]
  have e3 : sg k V u G = sg k V u A * sg k V u (G \ A) := by
    rw [← sg_union disjoint_sdiff, union_sdiff_of_subset hAG]
  simp only [a, e1, e2, ite_eq_right huA, ite_eq_right h3, dsg_inl, dsg_inr, e3]
  ring

end Double

section Transversal

variable {V : Type*} [Fintype V] [LinearOrder V] {k : Type*} [Field k] {ι : Type*} [DecidableEq ι]

/-- The sets with at most one point of each class. The class of `v` is `c v`. -/
def transversals (c : V → ι) : Set (Finset V) := {F | ∀ a ∈ F, ∀ b ∈ F, c a = c b → a = b}

omit [Fintype V] [LinearOrder V] [DecidableEq ι] in
theorem down_transversals (c : V → ι) : Down (transversals c) :=
  fun _ hF _ hG a ha b hb => hF a (hG ha) b (hG hb)

/-- If `F` contains points of all classes in `T`, then the complex of the sets in `F` with at most
one point of each class in `T` has no homology below its top dimension. -/
theorem exactAt_transversals (c : V → ι) (F : Finset V) (T : Finset ι)
    (hT : ∀ i ∈ T, ∃ v ∈ F, c v = i) : ∀ a < #T,
      ExactAt (sg k V) {G | G ∈ transversals c ∧ G ⊆ F ∧ ∀ v ∈ G, c v ∈ T} a := by
  induction T using Finset.induction_on with
  | empty => intro a ha; simp at ha
  | insert i T hi ih =>
    intro a ha
    rw [card_insert_of_notMem hi] at ha
    have ih := ih fun j hj => hT j (mem_insert_of_mem hj)
    obtain ⟨v, hv, hvi⟩ := hT i (mem_insert_self _ _)
    let S := F.filter fun v => c v = i
    let X : Set (Finset V) := {G | G ⊆ S ∧ #G ≤ 1}
    let Y : Set (Finset V) := {G | G ∈ transversals c ∧ G ⊆ F ∧ ∀ v ∈ G, c v ∈ T}
    have hX : Down X := fun F hF G hG => ⟨hG.trans hF.1, (card_le_card hG).trans hF.2⟩
    have hY : Down Y := fun F hF G hG =>
      ⟨down_transversals c _ hF.1 _ hG, hG.trans hF.2.1, fun v hv => hF.2.2 v (hG hv)⟩
    have h1 := exactAt_join (k := k) S (s := a) hX hY (fun F hF => hF.1)
      (fun G hG => disjoint_left.mpr fun x hx h => hi ((mem_filter.mp h).2 ▸ hG.2.2 x hx))
      fun p q hpq => by
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · refine Or.inl (exactAt_zero inc_sg (v := v) ⟨?_, by simp⟩)
          exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hv, hvi⟩)
        · exact Or.inr (ih q (by omega))
    convert h1 using 1
    ext G
    constructor
    · rintro ⟨h2, h3, h4⟩
      refine ⟨⟨inter_subset_right, card_le_one.mpr fun x hx y hy => ?_⟩,
        down_transversals c _ h2 _ sdiff_subset, sdiff_subset.trans h3, fun x hx => ?_⟩
      · obtain ⟨h5, h6⟩ := mem_inter.mp hx
        obtain ⟨h7, h8⟩ := mem_inter.mp hy
        exact h2 x h5 y h7 ((mem_filter.mp h6).2.trans (mem_filter.mp h8).2.symm)
      · obtain ⟨h5, h6⟩ := mem_sdiff.mp hx
        exact (mem_insert.mp (h4 x h5)).resolve_left fun e => h6 (mem_filter.mpr ⟨h3 h5, e⟩)
    · rintro ⟨⟨h2, h3⟩, h4, h5, h6⟩
      have h7 : ∀ x ∈ G, x ∈ S ∨ x ∈ G \ S := fun x hx => by
        by_cases h : x ∈ S
        exacts [Or.inl h, Or.inr (mem_sdiff.mpr ⟨hx, h⟩)]
      refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rcases h7 x hx with hx' | hx' <;> rcases h7 y hy with hy' | hy'
        · exact card_le_one.mp h3 x (mem_inter.mpr ⟨hx, hx'⟩) y (mem_inter.mpr ⟨hy, hy'⟩)
        · exact absurd ((hxy.symm.trans (mem_filter.mp hx').2) ▸ h6 y hy') hi
        · exact absurd ((hxy.trans (mem_filter.mp hy').2) ▸ h6 x hx') hi
        · exact h4 x hx' y hy' hxy
      · exact (h7 x hx).elim (fun h => (mem_filter.mp h).1) fun h => h5 h
      · exact (h7 x hx).elim (fun h => mem_insert.mpr (Or.inl (mem_filter.mp h).2)) fun h =>
          mem_insert_of_mem (h6 x h)

/-- The Alexander dual of `X`, on the subsets of `F`. -/
def dualOn (X : Set (Finset V)) (F : Finset V) : Set (Finset V) := {ρ | ρ ⊆ F ∧ ρᶜ ∉ X}

omit [Fintype V] [LinearOrder V] in
theorem down_subsets (F : Finset V) : Down {G : Finset V | G ⊆ F} := fun _ h _ hG => hG.trans h

theorem down_dualOn {X : Set (Finset V)} (hX : Down X) (F : Finset V) : Down (dualOn X F) :=
  fun _ hρ _ h => ⟨h.trans hρ.1, fun h' => hρ.2 (hX _ h' _ (compl_subset_compl.mpr h))⟩

/-- The homology of the Alexander dual of an `n`-Leray complex vanishes in low dimensions. -/
theorem exactAt_dualOn {X : Set (Finset V)} (hX : Down X) {n : ℕ} (h : RegLE (sg k V) X n)
    (F : Finset V) {b : ℕ} (hb : b + (n + 1) < #F) : ExactAt (sg k V) (dualOn X F) b := by
  have hε : Inc (sg k V) := inc_sg
  have hlF : lnk X Fᶜ ⊆ {G | G ⊆ F} := fun G hG x hx => by
    by_contra h1
    exact disjoint_left.mp hG.1 hx (mem_compl.mpr h1)
  have h1 : RegLE (sg k V) ({G | G ⊆ F} \ lnk X Fᶜ) (n + 1) :=
    RegLE.quotient hε (down_ordConnected (down_subsets F)) hlF (down_downIn (hX.link _) _)
      ((regLE_simplex hε F).mono (Nat.zero_le _)) (h.link hε hX _)
  have h2 := h1.shift_points hε Fᶜ fun G hG =>
    disjoint_left.mpr fun x hx h1 => mem_compl.mp hx (hG.1 h1)
  have hc := card_add_card_compl F
  obtain ⟨t, ht⟩ : ∃ t, b + (t + 1) = Fintype.card V := ⟨Fintype.card V - b - 1, by omega⟩
  have h3 := h2 univ (t + 1) (by omega)
  have e : ∀ A : Set (Finset V), res A univ = A := fun A => by ext G; simp [res]
  rw [e] at h3
  have hup : ∀ σ ∈ shift Fᶜ ({G | G ⊆ F} \ lnk X Fᶜ), ∀ σ', σ ⊆ σ' →
      σ' ∈ shift Fᶜ ({G | G ⊆ F} \ lnk X Fᶜ) := by
    rintro σ ⟨h4, h5, h6⟩ σ' h7
    refine ⟨h4.trans h7, fun x hx => ?_, fun h8 => h6 ⟨sdiff_disjoint, ?_⟩⟩
    · by_contra h8
      exact (mem_sdiff.mp hx).2 (mem_compl.mpr h8)
    · exact hX _ h8.2 _ (union_subset_union_left (sdiff_subset_sdiff h7 subset_rfl))
  have h4 := (exactAt_compl hup h3 ht).congr_sign (inc_dualSign hε) hε
  convert h4 using 1
  ext ρ
  have h5 : Fᶜ ⊆ ρᶜ ↔ ρ ⊆ F := compl_subset_compl
  constructor
  · rintro ⟨h6, h7⟩
    refine ⟨h5.mpr h6, fun x hx => ?_, fun h8 => h7 ?_⟩
    · by_contra h8
      exact (mem_sdiff.mp hx).2 (mem_compl.mpr h8)
    · have := h8.2
      rwa [sdiff_union_of_subset (h5.mpr h6)] at this
  · rintro ⟨h6, -, h7⟩
    refine ⟨h5.mp h6, fun h8 => h7 ⟨sdiff_disjoint, ?_⟩⟩
    rwa [sdiff_union_of_subset h6]

/-- The carrier of `F`: the join of the sets in `F` with at most one point of each class and of the
Alexander dual of `X` on `F`. -/
def carrier (c : V → ι) (X : Set (Finset V)) (F : Finset V) : Set (Finset (V ⊕ V)) :=
  {E | ∃ A B, E = A.disjSum B ∧ A ∈ transversals c ∧ A ⊆ F ∧ B ∈ dualOn X F}

theorem exactAt_carrier [Fintype ι] (c : V → ι) {X : Set (Finset V)} (hX : Down X) {n : ℕ}
    (hn : Fintype.card ι = n + 1) (h : RegLE (sg k V) X n)
    (hc : ∀ i, univ.filter (fun v => c v = i) ∉ X) (F : Finset V) {s : ℕ} (hs : s < #F) :
    ExactAt (dsg k V) (carrier c X F) s := by
  let := doubleOrder V
  let M : Set (Finset V) := {G | G ∈ transversals c ∧ G ⊆ F ∧ ∀ v ∈ G, c v ∈ (univ : Finset ι)}
  have hM : Down M := fun G hG H hH =>
    ⟨down_transversals c _ hG.1 _ hH, hH.trans hG.2.1, fun _ _ => mem_univ _⟩
  have hD := down_dualOn hX F
  have hdown : ∀ (φ : V ↪ V ⊕ V) (Z : Set (Finset V)), Down Z → Down ((fun G => G.map φ) '' Z) := by
    rintro φ Z hZ _ ⟨G, hG, rfl⟩ H hH
    obtain ⟨H', h1, rfl⟩ := subset_map_iff.mp hH
    exact ⟨H', hZ _ hG _ h1, rfl⟩
  have key := exactAt_join (k := k) (V := V ⊕ V) (univ.map Function.Embedding.inl) (s := s)
    (X := (fun G => G.map Function.Embedding.inl) '' M)
    (Y := (fun G => G.map Function.Embedding.inr) '' dualOn X F) (hdown _ _ hM) (hdown _ _ hD)
    (by rintro _ ⟨G, -, rfl⟩; exact map_subset_map.mpr (subset_univ _))
    (by rintro _ ⟨G, -, rfl⟩; exact disjoint_left.mpr fun x hx => by
          obtain ⟨y, -, rfl⟩ := mem_map.mp hx; simp)
    fun p q hpq => by
      rw [exactAt_map_iff _ hM, exactAt_map_iff _ hD]
      have hc1 : ∀ {Z : Set (Finset V)} {j : ℕ} (φ : V ↪ V ⊕ V), ExactAt (sg k V) Z j →
          ExactAt (pullSign φ (sg k (V ⊕ V))) Z j := fun φ h =>
        h.congr_sign inc_sg (inc_pullSign φ inc_sg)
      by_cases hF : Fᶜ ∈ X
      · by_cases hp : p < n + 1
        · refine Or.inl (hc1 _ (exactAt_transversals c F univ (fun i _ => ?_) p (by
            rw [card_univ, hn]; exact hp)))
          by_contra h1
          push Not at h1
          refine hc i (hX _ hF _ fun v hv => mem_compl.mpr fun h2 => ?_)
          exact h1 v h2 (mem_filter.mp hv).2
        · exact Or.inr (hc1 _ (exactAt_dualOn hX h F (by omega)))
      · obtain ⟨v, hv⟩ : F.Nonempty := card_pos.mp (by omega)
        refine Or.inr (hc1 _ (exactAt_cone inc_sg (v := v) (fun ρ hρ => ?_) q))
        have h1 : insert v ρ ⊆ F := insert_subset hv hρ.1
        exact ⟨h1, fun h2 => hF (hX _ h2 _ (compl_subset_compl.mpr h1))⟩
  suffices e : carrier c X F = join (univ.map Function.Embedding.inl)
      ((fun G => G.map Function.Embedding.inl) '' M)
      ((fun G => G.map Function.Embedding.inr) '' dualOn X F) by rw [e]; exact key
  ext E
  constructor
  · rintro ⟨A, B, rfl, h1, h2, h3⟩
    refine ⟨⟨A, ⟨h1, h2, fun _ _ => mem_univ _⟩, ?_⟩, ⟨B, h3, ?_⟩⟩ <;> ext (x | x) <;> simp
  · rintro ⟨⟨A, h1, h2⟩, ⟨B, h3, h4⟩⟩
    refine ⟨A, B, ?_, h1.1, h1.2.1, h3⟩
    ext (x | x)
    · have := Finset.ext_iff.mp h2 (Sum.inl x)
      simpa using this.symm
    · have := Finset.ext_iff.mp h4 (Sum.inr x)
      simpa using this.symm

omit [DecidableEq ι] in
theorem carrier_mono (c : V → ι) (X : Set (Finset V)) {F F' : Finset V} (h : F ⊆ F') :
    carrier c X F ⊆ carrier c X F' := by
  rintro _ ⟨A, B, rfl, h1, h2, h3⟩
  exact ⟨A, B, rfl, h1, h2.trans h, h3.1.trans h, h3.2⟩

/-- The topological colourful Helly theorem (Kalai and Meshulam) in terms of regularity. -/
theorem exists_class_mem [Fintype ι] (c : V → ι) {X : Set (Finset V)} (hX : Down X) {n : ℕ}
    (hn : Fintype.card ι = n + 1) (h : RegLE (sg k V) X n) (hT : transversals c ⊆ X) :
    ∃ i, univ.filter (fun v => c v = i) ∈ X := by
  by_contra hc
  push Not at hc
  have hε : Inc (sg k V) := inc_sg
  have hε' : Inc (dsg k V) := inc_orderSign _
  have hu : (univ : Finset V) ∉ X := by
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact fun h1 => hc i (hX _ h1 _ (subset_univ _))
  -- the chain map
  let Good : (Finset V → Finset (V ⊕ V) → k) → Finset V → Prop := fun ψ F =>
    IsChainOn (carrier c X F) #F (ψ F) ∧
      ∀ E, boundary (dsg k V) (ψ F) E = cobd (sg k V) (fun G => ψ G E) F
  have hψ : ∀ j, ∃ ψ : Finset V → Finset (V ⊕ V) → k, ψ ∅ = Pi.single ∅ 1 ∧
      ∀ F, #F ≤ j → Good ψ F := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ => Pi.single ∅ 1, rfl, fun F hF => ?_⟩
      obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hF)
      constructor
      · intro E hE
        have : E = ∅ := by by_contra h1; simp [h1] at hE
        subst this
        exact ⟨⟨∅, ∅, by simp, by intro a ha; simp at ha, subset_rfl, subset_rfl, by simpa⟩, rfl⟩
      · intro E
        rw [boundary_eq_zero fun x _ => Pi.single_eq_of_ne (insert_ne_empty _ _) _]
        simp [cobd]
    | succ j ih =>
      obtain ⟨ψ, h0, hψ⟩ := ih
      have hex : ∀ F : Finset V, #F = j + 1 → ∃ w, IsChainOn (carrier c X F) #F w ∧
          ∀ E, boundary (dsg k V) w E = cobd (sg k V) (fun G => ψ G E) F := by
        intro F hF
        have hsmall : ∀ v ∈ F, Good ψ (F.erase v) := fun v hv =>
          hψ _ (by rw [card_erase_of_mem hv]; omega)
        obtain ⟨w, hw, hw'⟩ := exactAt_carrier c hX hn h hc F (s := j) (by omega)
          (fun E => cobd (sg k V) (fun G => ψ G E) F) (fun E hE => by
            obtain ⟨v, hv, h1⟩ := exists_ne_zero_of_sum_ne_zero hE
            obtain ⟨h2, h3⟩ := (hsmall v hv).1 E (right_ne_zero_of_mul h1)
            rw [card_erase_of_mem hv, hF] at h3
            exact ⟨carrier_mono c X (erase_subset _ _) h2, by omega⟩) (by
            funext E
            have e1 : boundary (dsg k V) (fun E => cobd (sg k V) (fun G => ψ G E) F) E =
                ∑ v ∈ F, sg k V v (F.erase v) * boundary (dsg k V) (ψ (F.erase v)) E := by
              simp only [boundary_apply, cobd, mul_sum]
              rw [sum_comm]
              exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring
            have e2 : boundary (dsg k V) (fun E => cobd (sg k V) (fun G => ψ G E) F) E =
                cobd (sg k V) (cobd (sg k V) fun G => ψ G E) F := by
              rw [e1]
              exact sum_congr rfl fun v hv => by rw [(hsmall v hv).2 E]
            rw [e2]
            have h1 := congrFun (boundary_boundary (inc_dualSign hε) fun ρ => ψ ρᶜ E) Fᶜ
            rw [boundary_dualSign, compl_compl] at h1
            simp only [boundary_dualSign, compl_compl] at h1
            exact h1)
        exact ⟨w, by rwa [hF], fun E => congrFun hw' E⟩
      choose! w hw using hex
      let ψ' : Finset V → Finset (V ⊕ V) → k := fun F => if #F = j + 1 then w F else ψ F
      have h1 : ∀ F, #F ≤ j → ψ' F = ψ F := fun F hF => ite_eq_right (by omega)
      have h2 : ∀ F, #F ≤ j + 1 → ∀ E, cobd (sg k V) (fun G => ψ' G E) F =
          cobd (sg k V) (fun G => ψ G E) F := fun F hF E =>
        sum_congr rfl fun v hv => by
          have : #(F.erase v) ≤ j := by rw [card_erase_of_mem hv]; omega
          simp only [h1 _ this]
      refine ⟨ψ', by rw [h1 ∅ (by simp), h0], fun F hF => ?_⟩
      by_cases h3 : #F = j + 1
      · have h4 : ψ' F = w F := ite_eq_left h3
        refine ⟨by rw [h4]; exact (hw F h3).1, fun E => ?_⟩
        rw [h2 F hF, h4]; exact (hw F h3).2 E
      · have h4 := h1 F (by omega)
        obtain ⟨h5, h6⟩ := hψ F (by omega)
        refine ⟨by rw [h4]; exact h5, fun E => ?_⟩
        rw [h2 F hF, h4]; exact h6 E
  obtain ⟨ψ, h0, hψ⟩ := hψ (Fintype.card V)
  have hψ : ∀ F, Good ψ F := fun F => hψ F (card_le_univ F)
  -- the coefficient of the image of `ψ F` at `F`
  have hsupp : ∀ F G, push (ψ F) G ≠ 0 → G ⊆ F := fun F G hG => by
    obtain ⟨A, hA, h1⟩ := exists_ne_zero_of_sum_ne_zero hG
    obtain ⟨⟨A', B', h2, h3, h4, h5⟩, -⟩ := (hψ F).1 _ h1
    obtain ⟨rfl, rfl⟩ : A = A' ∧ G \ A = B' := by
      constructor
      · ext x; have := Finset.ext_iff.mp h2 (Sum.inl x); simpa using this
      · ext x; have := Finset.ext_iff.mp h2 (Sum.inr x); simpa using this
    rw [← union_sdiff_of_subset (mem_powerset.mp hA)]
    exact union_subset h4 h5.1
  have hcoef : ∀ F, push (ψ F) F = 1 := by
    intro F
    induction F using Finset.induction_on with
    | empty => rw [push, h0]; simp
    | insert v G hv ih =>
      have h1 : push (boundary (dsg k V) (ψ (insert v G))) G =
          sg k V v G * push (ψ (insert v G)) (insert v G) := by
        rw [push_boundary, boundary_apply, sum_eq_single v]
        · intro u hu huv
          by_contra h2
          have h3 := hsupp _ _ (right_ne_zero_of_mul h2) (mem_insert_self u G)
          exact (mem_compl.mp hu) ((mem_insert.mp h3).resolve_left huv)
        · intro h2; exact absurd (mem_compl.mpr hv) h2
      have h2 : push (boundary (dsg k V) (ψ (insert v G))) G = sg k V v G * push (ψ G) G := by
        have e : push (boundary (dsg k V) (ψ (insert v G))) G =
            ∑ u ∈ insert v G, sg k V u ((insert v G).erase u) *
              push (ψ ((insert v G).erase u)) G := by
          simp only [push, (hψ (insert v G)).2, cobd, mul_sum]
          rw [sum_comm]
        rw [e, sum_eq_single v]
        · rw [erase_insert hv]
        · intro u hu huv
          by_contra h2
          have h3 := hsupp _ _ (right_ne_zero_of_mul h2)
          exact notMem_erase u _ (h3 ((mem_insert.mp hu).resolve_left huv))
        · intro h2; exact absurd (mem_insert_self _ _) h2
      rw [ih] at h2
      exact mul_left_cancel₀ (hε.ne v G hv) (h1.symm.trans h2)
  refine one_ne_zero (α := k) ((hcoef univ).symm.trans (sum_eq_zero fun A _ => ?_))
  by_contra h1
  obtain ⟨⟨A', B', h2, h3, -, h5⟩, -⟩ := (hψ univ).1 _ h1
  have hA : A = A' := by
    ext x; have := Finset.ext_iff.mp h2 (Sum.inl x); simpa using this
  have hB : univ \ A = B' := by
    ext x; have := Finset.ext_iff.mp h2 (Sum.inr x); simpa using this
  refine h5.2 ?_
  rw [← hB, ← compl_eq_univ_sdiff, compl_compl]
  exact hT (hA ▸ h3)

/-- The theorem of Kalai and Meshulam for partition matroids: if `X` is `n`-Leray, its points are
divided into `n + 1` classes and all sets with at most one point of each class are faces, then all
points of some class form a face. -/
theorem kalai_meshulam_partition {V : Type*} [Fintype V] [D : DecidableEq V] [Fintype ι]
    (c : V → ι) {X : Set (Finset V)} (hX : Down X) {n : ℕ} (hn : Fintype.card ι = n + 1)
    (h : IsLeray k X n) (hT : transversals c ⊆ X) : ∃ i, univ.filter (fun v => c v = i) ∈ X := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain rfl : D = o.toDecidableEq := Subsingleton.elim _ _
  exact exists_class_mem (k := k) c hX hn ((isLeray_iff inc_sg hX).mp h) hT

end Transversal

end ToleranceOneLeray
