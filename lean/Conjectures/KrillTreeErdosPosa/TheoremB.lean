import Conjectures.KrillTreeErdosPosa.Small
import Conjectures.KrillTreeErdosPosa.TreeTheorems

/-!
# Theorem B

The statement `RV` for graphs, the first regular uncountable cardinal with this property, and the
three parts of Theorem B (`theoremB`, `theoremB_isInaccessible`, `theoremB_lt`).
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal Order SimpleGraph Forest

/-- `RV(κ)`: for every sequence of length `κ` of rayless rooted trees of size less than `κ`, there
are `a < b` such that the tree with number `a` has a subgraph embedding into the tree with number
`b` that sends root to root. -/
def RV (κ : Cardinal.{u}) : Prop :=
  ∀ (V : κ.ord.ToType → Type u) (G : ∀ a, SimpleGraph (V a)) (r : ∀ a, V a),
    (∀ a, (G a).IsTree) → (∀ a, Rayless (G a)) → (∀ a, #(V a) < κ) →
      ∃ a b, a < b ∧ ∃ f : Copy (G a) (G b), f (r a) = r b

/-- `ρ` is the cardinal `𝔯` of the written proof, the first regular uncountable cardinal with
`RV`. -/
def IsFirstRV (ρ : Cardinal.{u}) : Prop := IsLeast {κ | ℵ₀ < κ ∧ κ.IsRegular ∧ RV κ} ρ

/-- Every rayless tree with a root is given by an element of `RT`. -/
theorem exists_rt {V : Type u} {T : Forest V} (hT : Rayless T.graph) (r : V) :
    ∃ S : RT.{u}, #(RT.V S) ≤ #V ∧
      BLe (RT.forest S) (RT.root S) T r ∧ BLe T r (RT.forest S) (RT.root S) := by
  obtain ⟨code, h⟩ := exists_code T hT
  obtain ⟨f, hf, hf'⟩ := h r
  refine ⟨code r, mk_le_of_injective (f := f) fun a b hab =>
    hf.inj (RT.desc_root _ _) (RT.desc_root _ _) hab, ⟨f, hf⟩, hf.exists_inverse fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := hf' y hy
  exact ⟨x, RT.desc_root _ _, hx⟩

theorem rv_iff {κ : Cardinal.{u}} : RV κ ↔ RV' κ := by
  constructor
  · intro h G hG
    obtain ⟨a, b, hab, f, hf⟩ := h _ (fun a => (RT.forest (G a)).graph) (fun a => RT.root (G a))
      (fun a => RT.isTree _) (fun a => RT.rayless _) hG
    exact ⟨a, b, hab, (RT.le_of_isBranchMap
      (isBranchMap_of_copy ((RT.lev_eq_zero _ _).2 rfl) f hf)).1⟩
  · intro h V G r hG hG' hV
    choose T hT hT' using fun a => ofTree (hG a) (r a)
    choose S hS hS1 hS2 using fun a => exists_rt (T := T a) (by rw [hT]; exact hG' a) (r a)
    obtain ⟨a, b, hab, hle⟩ := h S fun a => (hS a).trans_lt (hV a)
    have h1 := BLe.copy (fun v => (hT' a v).1) (((hS2 a).trans (RT.bLe_of_le hle)).trans (hS1 b))
    rw [hT, hT] at h1
    exact ⟨a, b, hab, h1⟩

/-- A proper descendant lies above a child. -/
theorem exists_child_above {V : Type u} {T : Forest V} {v : V} :
    ∀ y, T.Desc v y → y = v ∨ ∃ c, T.Child v c ∧ T.Desc c y := by
  refine Desc.rec_child (Or.inl rfl) fun y hy hne ih => Or.inr ?_
  rcases ih with h | ⟨c, hc, hcy⟩
  · have := hy.child hne
    rw [h] at this
    exact ⟨y, this, T.desc_refl y⟩
  · exact ⟨c, hc, hcy.trans (T.desc_par y)⟩

/-- Trees of size at least `𝔯`: a rayless tree of size at least `ρ` is a proper subgraph of itself if
`ρ` is regular and uncountable and has the property `RV`. -/
theorem properSelf_of_RV {ρ : Cardinal.{u}} (hρ : ℵ₀ < ρ) (hreg : ρ.IsRegular) (hRV : RV' ρ)
    {V : Type u} {G : SimpleGraph V} (hG : G.IsTree) (hG' : Rayless G) (hV : ρ ≤ #V) :
    ProperSelf G := by
  obtain ⟨r⟩ := hG.connected.nonempty
  obtain ⟨T, rfl, hT⟩ := ofTree hG r
  -- a vertex with a large branch above which all branches are small
  obtain ⟨v, hv, hmin⟩ := ((rayless_iff_wf T).1 hG').has_min {v | ρ ≤ #{x | T.Desc v x}} ⟨r, by
    have : {x | T.Desc r x} = Set.univ :=
      eq_univ_of_forall (desc_of_root fun v h => (hT v).1 h)
    change ρ ≤ #{x | T.Desc r x}
    rw [this, mk_univ]; exact hV⟩
  have hsmall : ∀ c, T.Child v c → #{x | T.Desc c x} < ρ := fun c hc =>
    not_le.1 fun h => hmin c h hc
  have hmany : ρ ≤ #{c | T.Child v c} := by
    by_contra h
    rw [not_le] at h
    have hsub : {x | T.Desc v x} ⊆ {v} ∪ ⋃ c ∈ {c | T.Child v c}, {x | T.Desc c x} := by
      intro y hy
      rcases exists_child_above y hy with h | ⟨c, hc, hcy⟩
      · exact Or.inl h
      · exact Or.inr (mem_biUnion (x := c) hc hcy)
    refine ((mk_le_mk_of_subset hsub).trans_lt ((mk_union_le _ _).trans_lt
      (add_lt_of_lt hreg.aleph0_le ?_ ?_))).not_ge hv
    · rw [mk_singleton]; exact one_lt_aleph0.trans hρ
    · exact (card_biUnion_lt_iff_forall_of_isRegular hreg h).2 hsmall
  rw [← mk_ord_toType ρ] at hmany
  obtain ⟨e⟩ := hmany
  obtain ⟨code, hcode⟩ := exists_code T hG'
  have hcc : ∀ a b, RT.le (code a) (code b) → BLe T a T b := fun a b h => by
    obtain ⟨f, hf, hf'⟩ := hcode a
    obtain ⟨g, hg, -⟩ := hcode b
    refine ((hf.exists_inverse fun y hy => ?_).trans (RT.bLe_of_le h)).trans ⟨g, hg⟩
    obtain ⟨x, hx⟩ := hf' y hy
    exact ⟨x, RT.desc_root _ _, hx⟩
  have hcard : ∀ a, #(RT.V (code (e a).1)) < ρ := fun a => by
    obtain ⟨f, hf, -⟩ := hcode (e a).1
    refine lt_of_le_of_lt ?_ (hsmall _ (e a).2)
    exact mk_le_of_injective (f := fun x => ⟨f x, hf.desc x (RT.desc_root _ _)⟩) fun x y h =>
      hf.inj (RT.desc_root _ _) (RT.desc_root _ _) (congrArg Subtype.val h)
  -- some member of a large set embeds in many later members
  let up : Set ρ.ord.ToType → ρ.ord.ToType → Set ρ.ord.ToType := fun A a =>
    {b | b ∈ A ∧ a < b ∧ RT.le (code (e a).1) (code (e b).1)}
  have hclaim : ∀ A : Set ρ.ord.ToType, ρ ≤ #A → ∃ a ∈ A, ρ ≤ #(up A a) := by
    intro A hA
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := exists_seq_avoid (M := ρ.ord.ToType) hreg card_Iio_ord hA
      (B := fun a => Iic a ∪ up A a) fun a ha => by
        refine (mk_union_le _ _).trans_lt (add_lt_of_lt hreg.aleph0_le ?_ (h a ha))
        rw [← Iio_insert]
        exact mk_insert_le.trans_lt (add_lt_of_lt hreg.aleph0_le (card_Iio_ord a)
          (one_lt_aleph0.trans hρ))
    obtain ⟨a, b, hab, hle⟩ := hRV (fun a => code (e (c a)).1) fun a => hcard _
    have h1 := (hc b).2 a hab
    simp only [mem_union, mem_Iic, not_or, not_le] at h1
    exact h1.2 ⟨(hc b).1, h1.1, hle⟩
  have : Nonempty ρ.ord.ToType :=
    mk_ne_zero_iff.1 (by rw [mk_ord_toType]; exact hreg.pos.ne')
  choose! a ha ha' using hclaim
  let A : ℕ → {A : Set ρ.ord.ToType // ρ ≤ #A} := fun n =>
    Nat.rec ⟨Set.univ, by rw [mk_univ, mk_ord_toType]⟩ (fun _ B => ⟨up B.1 (a B.1), ha' _ B.2⟩) n
  have hnext : ∀ n, a (A (n + 1)).1 ∈ up (A n).1 (a (A n).1) := fun n => ha _ (A (n + 1)).2
  have hmono : StrictMono fun n => a (A n).1 := strictMono_nat_of_lt_succ fun n => (hnext n).2.1
  exact properSelf_of_branches (c := fun n => (e (a (A n).1)).1) (fun n => (e _).2)
    (fun m n h => hmono.injective (e.injective (Subtype.ext h))) fun n => hcc _ _ (hnext n).2.2

/-- A family as in `FamQ` gives a tree that is not a proper subgraph of itself. -/
theorem exists_rayless_not_properSelf {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (h : FamQ κ) :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ Rayless G ∧ #V = κ ∧ ¬ ProperSelf G := by
  obtain ⟨H, h1, h2, h3⟩ := h
  let S : RT.{u} := RT.mk κ.ord.ToType H
  have hS : RT.Rigid S := RT.rigid_mk h1 h3
  refine ⟨RT.V S, (RT.forest S).graph, RT.isTree S, RT.rayless S, le_antisymm
    (RT.card_mk_le hκ.le (mk_ord_toType κ).le fun i => (h2 i).le)
    ((mk_ord_toType κ).symm.trans_le RT.index_le_mk), ?_⟩
  rintro ⟨f, hf⟩
  have hroot : κ ≤ #((RT.forest S).graph.neighborSet (RT.root S)) := by
    rw [← mk_ord_toType κ]
    refine mk_le_of_injective (f := fun i => ⟨(some ⟨i, RT.root (H i)⟩ : Option (Σ i, RT.V (H i))),
      Or.inl (RT.child_root.2 ⟨i, rfl⟩)⟩) fun i j h => ?_
    exact (Sigma.mk.inj (Option.some.inj (congrArg Subtype.val h))).1
  have himg : κ ≤ #((RT.forest S).graph.neighborSet (f (RT.root S))) :=
    hroot.trans (mk_le_of_injective (f := fun x => ⟨f x.1, f.toHom.map_adj x.2⟩) fun x y h =>
      Subtype.ext (f.injective (congrArg Subtype.val h)))
  have hother : ∀ i x, #((RT.forest S).graph.neighborSet
      (some ⟨i, x⟩ : Option (Σ i, RT.V (H i)))) < κ := by
    intro i x
    refine lt_of_le_of_lt (mk_le_mk_of_subset (t := insert (none : Option (Σ i, RT.V (H i)))
      (range fun y : RT.V (H i) => some ⟨i, y⟩)) ?_) (mk_insert_le.trans_lt (add_lt_of_lt hκ.le
        (mk_range_le.trans_lt (h2 i)) (one_lt_aleph0.trans hκ)))
    rintro (_ | ⟨j, y⟩) hy
    · exact Or.inl rfl
    · refine Or.inr ?_
      rcases hy with hy | hy
      · obtain ⟨c, hc, -⟩ := (node_child_some (F := fun i => RT.forest (H i))).1 hy
        exact ⟨c, hc.symm⟩
      · obtain ⟨c, hc, -⟩ := (node_child_some (F := fun i => RT.forest (H i))).1 hy
        obtain ⟨rfl, -⟩ := Sigma.mk.inj (Option.some.inj hc)
        exact ⟨y, rfl⟩
  have hfix : f (RT.root S) = RT.root S := by
    generalize f (RT.root S) = z at himg
    rcases z with _ | ⟨i, x⟩
    · rfl
    · exact absurd himg (hother i x).not_ge
  exact hS ((RT.le_of_isBranchMap (isBranchMap_of_copy ((RT.lev_eq_zero _ _).2 rfl) f hfix)).2 hf)

/-- **Theorem B**, first part. For every uncountable cardinal `κ` there is a rayless tree of size
`κ` that is not a proper subgraph of itself if and only if `κ` is smaller than `𝔯`, where this is
read as true if `𝔯` does not exist. -/
theorem theoremB {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    (∃ (V : Type u) (G : SimpleGraph V), G.IsTree ∧ Rayless G ∧ #V = κ ∧ ¬ ProperSelf G) ↔
      ∀ ρ, IsFirstRV ρ → κ < ρ := by
  constructor
  · rintro ⟨V, G, h1, h2, h3, h4⟩ ρ hρ
    by_contra h
    exact h4 (properSelf_of_RV hρ.1.1 hρ.1.2.1 (rv_iff.1 hρ.1.2.2) h1 h2 (h3 ▸ not_lt.1 h))
  · intro h
    refine exists_rayless_not_properSelf hκ ((family_of_lt κ hκ.le fun ρ hρ h1 h2 h3 => ?_).2 hκ)
    have hmem : ρ ∈ {κ | ℵ₀ < κ ∧ κ.IsRegular ∧ RV κ} := ⟨h1, h2, rv_iff.2 h3⟩
    have hleast : IsFirstRV (sInf {κ : Cardinal.{u} | ℵ₀ < κ ∧ κ.IsRegular ∧ RV κ}) :=
      ⟨csInf_mem ⟨ρ, hmem⟩, fun _ h => csInf_le' h⟩
    exact ((h _ hleast).trans_le ((csInf_le' hmem).trans hρ)).false

/-- **Theorem B**, second part. The cardinal `𝔯` is strongly inaccessible if it exists. -/
theorem theoremB_isInaccessible {ρ : Cardinal.{u}} (hρ : IsFirstRV ρ) : ρ.IsInaccessible :=
  isInaccessible_of_RV hρ.1.1 (rv_iff.1 hρ.1.2.2) fun _ h h1 h2 h3 =>
    (hρ.2 ⟨h1, h2, rv_iff.2 h3⟩).not_gt h

/-- **Theorem B**, third part. If the first `ω`-Erdős cardinal exists, so does `𝔯`, and `𝔯` is
smaller. -/
theorem theoremB_lt {lam : Cardinal.{u}} (hlam : IsErdosCardinal lam) :
    ∃ ρ, IsFirstRV ρ ∧ ρ < lam := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_RV_lt hlam.1
  have hmem : ρ ∈ {κ | ℵ₀ < κ ∧ κ.IsRegular ∧ RV κ} := ⟨h2, h3, rv_iff.2 h4⟩
  exact ⟨sInf {κ | ℵ₀ < κ ∧ κ.IsRegular ∧ RV κ}, ⟨csInf_mem ⟨ρ, hmem⟩, fun _ h => csInf_le' h⟩,
    (csInf_le' hmem).trans_lt h1⟩

end KrillTreeErdosPosa
