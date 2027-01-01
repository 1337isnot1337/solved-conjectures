import Conjectures.KrillTreeErdosPosa.Glue
import Conjectures.KrillTreeErdosPosa.Gadgets

/-!
# From rooted to unrooted embeddings

Three constructions of trees. `unroot` turns rooted trees into trees for which subgraph embeddings
give rooted embeddings; with it the rooted antichain becomes Theorem 3.1 of the written proof
(`exists_antichain`). `joinForest` shows that the graph of Lemma 4.1 is a tree, rayless if the
given trees are. `chainForest` is a variant of the construction of Krill used for (2) implies (6) in
Theorem A: a tree, glued from the members of an antichain, whose only embedding into itself is the identity.
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal SimpleGraph Forest

theorem Forest.rayless_iff_wf {V : Type u} (T : Forest V) :
    Rayless T.graph ↔ WellFounded fun c v : V => T.Child v c := by
  rw [T.rayless_iff, wellFounded_iff_isEmpty_descending_chain]
  exact ⟨fun h => ⟨fun e => h e.1 e.2⟩, fun h x hx => h.false ⟨x, hx⟩⟩

/-- A copy of a graph in which every vertex has infinitely many neighbours keeps this property. -/
theorem infinite_of_injective {V : Type u} {K : Type u} [Infinite K] {G : SimpleGraph V} {v : V}
    (f : K → V) (hf : Function.Injective f) (h : ∀ k, G.Adj v (f k)) :
    (G.neighborSet v).Infinite :=
  (infinite_range_of_injective hf).mono (by rintro _ ⟨k, rfl⟩; exact h k)

/-! ### Fixing the root -/

section Unroot

/-- The vertices of `unroot`. -/
inductive UV (K V : Type u) : Type u
  | r : UV K V
  | lr (k : K) : UV K V
  | s (v : V) : UV K V
  | m (v : V) : UV K V
  | l (v : V) (k : K) : UV K V

variable {V V' : Type u} (K : Type u) (F : Forest V)

open Classical in
/-- Subdivide each edge of `F` once, attach leaves indexed by `K` to each old vertex, and join the
root to a new vertex `r`, which also has leaves indexed by `K`. -/
noncomputable def unroot : Forest (UV K V) where
  par
    | .r => .r
    | .lr _ => .r
    | .s v => if F.lev v = 0 then .r else .m v
    | .m v => .s (F.par v)
    | .l v _ => .s v
  lev
    | .r => 0
    | .lr _ => 1
    | .s v => 2 * F.lev v + 1
    | .m v => 2 * F.lev (F.par v) + 2
    | .l v _ => 2 * F.lev v + 2
  par_root a h := by rcases a <;> simp at h ⊢
  lev_par a h := by
    rcases a with _ | _ | v | v | ⟨v, k⟩
    · exact absurd rfl h
    · rfl
    · by_cases hv : F.lev v = 0
      · simp [hv]
      · have := F.lev_par v hv
        simp only [hv, ↓reduceIte]; omega
    · rfl
    · rfl

/-- The pairs of a parent and a child in `unroot`. -/
inductive UE : UV K V → UV K V → Prop
  | lr (k : K) : UE .r (.lr k)
  | rs (v : V) : F.lev v = 0 → UE .r (.s v)
  | sm (v : V) : UE (.s (F.par v)) (.m v)
  | ms (v : V) : F.lev v ≠ 0 → UE (.m v) (.s v)
  | sl (v : V) (k : K) : UE (.s v) (.l v k)

variable {K F}

theorem unroot_child {a b : UV K V} : (unroot K F).Child a b ↔ UE K F a b := by
  constructor
  · rintro ⟨h1, rfl⟩
    rcases b with _ | k | v | v | ⟨v, k⟩
    · exact absurd rfl h1
    · exact .lr k
    · by_cases hv : F.lev v = 0
      · simpa [unroot, hv] using UE.rs (K := K) v hv
      · simpa [unroot, hv] using UE.ms (K := K) v hv
    · exact .sm v
    · exact .sl v k
  · rintro (_ | ⟨v, hv⟩ | _ | ⟨v, hv⟩ | _)
    · exact ⟨by simp [unroot], rfl⟩
    · exact ⟨by simp [unroot], by simp [unroot, hv]⟩
    · exact ⟨by simp [unroot], rfl⟩
    · exact ⟨by simp [unroot], by simp [unroot, hv]⟩
    · exact ⟨by simp [unroot], rfl⟩

theorem unroot_adj {a b : UV K V} : (unroot K F).graph.Adj a b ↔ UE K F a b ∨ UE K F b a := by
  rw [graph_adj, unroot_child, unroot_child]

theorem unroot_isTree : (unroot K F).graph.IsTree :=
  (unroot K F).isTree .r fun v h => by rcases v <;> simp [unroot] at h ⊢

theorem unroot_rayless (h : Rayless F.graph) : Rayless (unroot K F).graph := by
  rw [rayless_iff_wf] at h ⊢
  have hl : ∀ v k, Acc (fun c v => (unroot K F).Child v c) (.l v k) := fun v k =>
    ⟨_, fun b hb => by cases unroot_child.1 hb⟩
  have hlr : ∀ k, Acc (fun c v => (unroot K F).Child v c) (.lr k) := fun k =>
    ⟨_, fun b hb => by cases unroot_child.1 hb⟩
  have hs : ∀ v, Acc (fun c v => (unroot K F).Child v c) (.s v) := by
    intro v
    induction v using h.induction with
    | _ v ih =>
      refine ⟨_, fun b hb => ?_⟩
      have hb := unroot_child.1 hb
      generalize ha : UV.s v = a at hb
      cases hb with
      | lr => cases ha
      | rs => cases ha
      | ms => cases ha
      | sl => exact hl _ _
      | sm w =>
        cases ha
        refine ⟨_, fun c hc => ?_⟩
        cases unroot_child.1 hc with
        | ms _ hw => exact ih w ⟨hw, rfl⟩
  have hm : ∀ v, Acc (fun c v => (unroot K F).Child v c) (.m v) := fun v =>
    ⟨_, fun c hc => by cases unroot_child.1 hc; exact hs _⟩
  refine ⟨fun a => ?_⟩
  rcases a with _ | k | v | v | ⟨v, k⟩
  · refine ⟨_, fun c hc => ?_⟩
    cases unroot_child.1 hc
    · exact hlr _
    · exact hs _
  exacts [hlr k, hs v, hm v, hl v k]

theorem card_unroot {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hK : #K = κ) (hV : #V ≤ κ) :
    #(UV K V) = κ := by
  refine le_antisymm ?_ ?_
  · let e : UV K V → Option (K ⊕ V ⊕ V ⊕ V × K)
      | .r => none
      | .lr k => some (.inl k)
      | .s v => some (.inr (.inl v))
      | .m v => some (.inr (.inr (.inl v)))
      | .l v k => some (.inr (.inr (.inr (v, k))))
    have he : Function.Injective e := by
      rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all [e]
    refine (mk_le_of_injective he).trans ?_
    simp only [mk_option, mk_sum, mk_prod, lift_id, hK]
    have h1 := one_lt_aleph0.le.trans hκ
    exact add_le_of_le hκ (add_le_of_le hκ le_rfl (add_le_of_le hκ hV (add_le_of_le hκ hV
      (mul_le_of_le hκ hV le_rfl)))) h1
  · rw [← hK]
    exact mk_le_of_injective (f := UV.lr) fun a b h => by cases h; rfl

theorem unroot_infinite {a : UV K V} (h : ((unroot K F).graph.neighborSet a).Infinite) :
    a = .r ∨ ∃ v, a = .s v := by
  rcases a with _ | k | v | v | ⟨v, k⟩
  · exact Or.inl rfl
  · refine absurd ((toFinite {.r}).subset fun b hb => ?_) h
    rcases unroot_adj.1 hb with h | h <;> cases h; rfl
  · exact Or.inr ⟨v, rfl⟩
  · refine absurd ((toFinite {.s v, .s (F.par v)}).subset fun b hb => ?_) h
    rcases unroot_adj.1 hb with h | h <;> cases h <;> simp
  · refine absurd ((toFinite {.s v}).subset fun b hb => ?_) h
    rcases unroot_adj.1 hb with h | h <;> cases h; rfl

/-- A subgraph embedding of `unroot` graphs restricts to a rooted embedding. -/
theorem bLe_of_unroot [Infinite K] {F' : Forest V'} {ρ : V} {ρ' : V'}
    (hρ : ∀ v, F.lev v = 0 ↔ v = ρ) (hρ' : ∀ v, F'.lev v = 0 ↔ v = ρ') (hc : ∃ c, F.Child ρ c)
    (f : Copy (unroot K F).graph (unroot K F').graph) : BLe F ρ F' ρ' := by
  have hadj : ∀ {a b}, UE K F a b → UE K F' (f a) (f b) ∨ UE K F' (f b) (f a) := fun h =>
    unroot_adj.1 (f.toHom.map_adj (unroot_adj.2 (Or.inl h)))
  have hr : f .r = .r ∨ ∃ v, f .r = .s v := unroot_infinite (Copy.infinite_neighbors f
    (infinite_of_injective UV.lr (fun a b h => by cases h; rfl) fun k =>
      unroot_adj.2 (Or.inl (.lr k))))
  have hs : ∀ v, f (.s v) = .r ∨ ∃ w, f (.s v) = .s w := fun v => unroot_infinite
    (Copy.infinite_neighbors f (infinite_of_injective (UV.l v) (fun a b h => by cases h; rfl) fun k =>
      unroot_adj.2 (Or.inl (.sl v k))))
  have hρ0 := (hρ ρ).2 rfl
  have hρ0' := (hρ' ρ').2 rfl
  have hne : ∀ {a b}, a ≠ b → f a ≠ f b := fun h h' => h (f.injective h')
  have h0 := hadj (.rs ρ hρ0)
  have hrr : f .r = .r := by
    rcases hr with hr | ⟨v, hr⟩
    · exact hr
    exfalso
    have hsr : f (.s ρ) = .r := by
      rcases hs ρ with h | ⟨w, h⟩
      · exact h
      · rw [hr, h] at h0
        rcases h0 with h0 | h0 <;> cases h0
    obtain ⟨c, hc1, hc2⟩ := hc
    have h1 := hadj (.sm c)
    have h2 := hadj (.ms c hc1)
    have h3 := hne (a := .r) (b := .m c) (by simp)
    have h4 := hne (a := .s ρ) (b := .s c) (by rintro ⟨⟩; exact hc1 hρ0)
    rw [hc2] at h1
    rw [hsr] at h1 h4
    rw [hr, hsr] at h0
    rw [hr] at h3
    have hv : F'.lev v = 0 := by rcases h0 with h0 | h0 <;> cases h0; assumption
    generalize f (.m c) = z at h1 h2 h3
    generalize f (.s c) = y at h2 h4
    rcases h1 with h1 | h1 <;> cases h1
    · rcases h2 with h2 | h2 <;> cases h2
      exact h4 rfl
    · next w hw =>
      exact h3 (by rw [(hρ' _).1 hv, (hρ' _).1 hw])
  have hss : ∀ v, ∃ w, f (.s v) = .s w := fun v => (hs v).resolve_left fun h =>
    hne (a := .s v) (b := .r) (by simp) (h.trans hrr.symm)
  choose g hg using hss
  have hgρ : g ρ = ρ' := by
    rw [hrr, hg] at h0
    generalize g ρ = x at h0
    rcases h0 with h0 | h0 <;> cases h0
    exact (hρ' _).1 ‹_›
  have hinj : Function.Injective g := fun a b h => by
    have := f.injective ((hg a).trans ((congrArg UV.s h).trans (hg b).symm))
    cases this; rfl
  have hall : ∀ v, F.Desc ρ v → (v ≠ ρ → F'.Child (g (F.par v)) (g v)) := by
    refine Desc.rec_child (fun h => absurd rfl h) fun v hv hvρ ih _ => ?_
    have hv0 : F.lev v ≠ 0 := fun h => hvρ ((hρ v).1 h)
    have h1 := hadj (.sm v)
    have h2 := hadj (.ms v hv0)
    have h3 := hne (a := .r) (b := .m v) (by simp)
    have h4 : g v ≠ g (F.par v) := fun h => by
      have h5 := hinj h
      have := F.lev_par v hv0
      rw [← h5] at this; omega
    rw [hrr] at h3
    rw [hg] at h1 h2
    generalize hu : g (F.par v) = u at h1 h4 ih
    generalize hw : g v = w at h2 h4
    generalize f (.m v) = z at h1 h2 h3
    rcases h1 with h1 | h1
    · generalize ha : UV.s u = a at h1
      cases h1 with
      | lr => cases ha
      | rs => cases ha
      | ms => cases ha
      | sm x =>
        cases ha
        rcases h2 with h2 | h2
        · cases h2; exact ⟨‹_›, rfl⟩
        · generalize ha' : UV.s w = a' at h2
          cases h2; cases ha'; exact absurd rfl h4
      | sl =>
        cases ha
        rcases h2 with h2 | h2 <;> cases h2; exact absurd rfl h4
    · cases h1 with
      | rs => exact absurd rfl h3
      | ms _ hu0 =>
        exfalso
        rcases h2 with h2 | h2
        · cases h2; exact h4 rfl
        · generalize ha' : UV.s w = a' at h2
          cases h2; cases ha'
          by_cases hp : F.par v = ρ
          · rw [hp, hgρ] at hu
            exact hu0 (hu ▸ hρ0')
          · have h5 := ih hp
            have h6 := hinj (hw.trans h5.2)
            have h7 := F.lev_par v hv0
            have h8 := F.lev_par_le (F.par v)
            rw [← h6] at h8; omega
  exact ⟨g, hgρ, fun v hv hne => hall v hv hne, fun a _ b _ h => hinj h⟩

end Unroot

/-- **Theorem 3.1.** If `κ` is infinite and the partition relation fails for `κ`, there are `κ`
rayless trees of size `κ`, none of which is a subgraph of another. -/
theorem exists_antichain {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (h : ¬ Arrow κ) :
    ∃ (V : κ.out → Type u) (G : ∀ i, SimpleGraph (V i)), (∀ i, #(V i) = κ) ∧
      (∀ i, (G i).IsTree) ∧ (∀ i, Rayless (G i)) ∧ Antichain G := by
  let α := κ.ord.ToType
  have hα : #α = κ := mk_ord_toType κ
  have h' : ¬ ErdosProp α := fun h1 => h (by rw [← hα]; exact arrow_mk.2 h1)
  obtain ⟨T, hT, hT', hT''⟩ := exists_rooted_antichain h' hκ hα.le
  obtain ⟨e⟩ := Cardinal.eq.1 ((mk_out κ).trans hα.symm)
  have : Infinite κ.out := infinite_iff.2 (by rwa [mk_out])
  refine ⟨fun i => UV κ.out (RT.V (T (e i))), fun i => (unroot κ.out (RT.forest (T (e i)))).graph,
    fun i => card_unroot hκ (mk_out κ) (hT _), fun i => unroot_isTree,
    fun i => unroot_rayless (RT.rayless _), fun i j hij ⟨f⟩ => ?_⟩
  refine hT'' (e i) (e j) (e.injective.ne hij) (RT.bLe_iff.1 (bLe_of_unroot
    (RT.lev_eq_zero _) (RT.lev_eq_zero _) ?_ f))
  obtain ⟨X, Y, h1⟩ := hT' (e i)
  rw [h1]
  exact ⟨_, RT.child_root.2 ⟨⟨true⟩, rfl⟩⟩

/-! ### The join of trees -/

section Join

variable {ι : Type u} {V : ι → Type u} (K : Type u) (F : ∀ i, Forest (V i))

open Classical in
/-- The graph of Lemma 4.1 as a rooted tree. -/
noncomputable def joinForest : Forest (JV V K) where
  par
    | .r => .r
    | .m _ => .r
    | .t i x => if (F i).lev x = 0 then .m i else .t i ((F i).par x)
    | .l i x _ => .t i x
  lev
    | .r => 0
    | .m _ => 1
    | .t i x => (F i).lev x + 2
    | .l i x _ => (F i).lev x + 3
  par_root a h := by rcases a <;> simp at h ⊢
  lev_par a h := by
    rcases a with _ | _ | ⟨i, x⟩ | _
    · exact absurd rfl h
    · rfl
    · by_cases hx : (F i).lev x = 0
      · simp [hx]
      · have := (F i).lev_par x hx
        simp only [hx, ↓reduceIte]; omega
    · rfl

variable {K F}

theorem joinForest_child {a b : JV V K} : (joinForest K F).Child a b ↔
    (∃ i, a = .r ∧ b = .m i) ∨ (∃ i x, (F i).lev x = 0 ∧ a = .m i ∧ b = .t i x) ∨
      (∃ i x y, (F i).Child x y ∧ a = .t i x ∧ b = .t i y) ∨ ∃ i x k, a = .t i x ∧ b = .l i x k := by
  constructor
  · rintro ⟨h1, rfl⟩
    rcases b with _ | i | ⟨i, x⟩ | ⟨i, x, k⟩
    · exact absurd rfl h1
    · exact Or.inl ⟨i, rfl, rfl⟩
    · by_cases hx : (F i).lev x = 0
      · exact Or.inr (Or.inl ⟨i, x, hx, by simp [joinForest, hx], rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, _, x, ⟨hx, rfl⟩, by simp [joinForest, hx], rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, x, k, rfl, rfl⟩))
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, x, hx, rfl, rfl⟩ | ⟨i, x, y, ⟨h1, rfl⟩, rfl, rfl⟩ |
      ⟨i, x, k, rfl, rfl⟩)
    · exact ⟨by simp [joinForest], rfl⟩
    · exact ⟨by simp [joinForest], by simp [joinForest, hx]⟩
    · exact ⟨by simp [joinForest], by simp [joinForest, h1]⟩
    · exact ⟨by simp [joinForest], rfl⟩

theorem joinForest_graph {t : ∀ i, V i} (ht : ∀ i x, (F i).lev x = 0 ↔ x = t i) :
    (joinForest K F).graph = joinGraph K (fun i => (F i).graph) t := by
  ext a b
  have h1 : ∀ a b, (joinForest K F).Child a b → JE (fun i => (F i).graph) t (K := K) a b := by
    intro a b h
    rcases joinForest_child.1 h with ⟨i, rfl, rfl⟩ | ⟨i, x, hx, rfl, rfl⟩ |
      ⟨i, x, y, hxy, rfl, rfl⟩ | ⟨i, x, k, rfl, rfl⟩
    · exact .rm i
    · rw [(ht i x).1 hx]; exact .mt i
    · exact .tt i x y (Or.inl hxy)
    · exact .tl i x k
  have h2 : ∀ a b, JE (fun i => (F i).graph) t (K := K) a b → (joinForest K F).graph.Adj a b := by
    rintro _ _ (i | i | ⟨i, x, y, h⟩ | ⟨i, x, k⟩)
    · exact Or.inl (joinForest_child.2 (Or.inl ⟨i, rfl, rfl⟩))
    · exact Or.inl (joinForest_child.2 (Or.inr (Or.inl ⟨i, _, (ht i _).2 rfl, rfl, rfl⟩)))
    · rcases h with h | h
      · exact Or.inl (joinForest_child.2 (Or.inr (Or.inr (Or.inl ⟨i, x, y, h, rfl, rfl⟩))))
      · exact Or.inr (joinForest_child.2 (Or.inr (Or.inr (Or.inl ⟨i, y, x, h, rfl, rfl⟩))))
    · exact Or.inl (joinForest_child.2 (Or.inr (Or.inr (Or.inr ⟨i, x, k, rfl, rfl⟩))))
  exact ⟨fun h => h.imp (h1 a b) (h1 b a), fun h => h.elim (h2 a b) fun h => (h2 b a h).symm⟩

theorem joinForest_rayless (h : ∀ i, Rayless (F i).graph) : Rayless (joinForest K F).graph := by
  rw [rayless_iff_wf]
  have hl : ∀ i x k, Acc (fun c v => (joinForest K F).Child v c) (.l i x k) := fun i x k =>
    ⟨_, fun b hb => by
      rcases joinForest_child.1 hb with ⟨_, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩ |
        ⟨_, _, _, h, -⟩ <;> cases h⟩
  have ht : ∀ i x, Acc (fun c v => (joinForest K F).Child v c) (.t i x) := by
    intro i x
    induction x using ((rayless_iff_wf _).1 (h i)).induction with
    | _ x ih =>
      refine ⟨_, fun b hb => ?_⟩
      rcases joinForest_child.1 hb with ⟨_, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, _, y, hy, h, rfl⟩ |
        ⟨_, _, _, h, rfl⟩ <;> cases h
      · exact ih y hy
      · exact hl _ _ _
  have hm : ∀ i, Acc (fun c v => (joinForest K F).Child v c) (.m i) := fun i =>
    ⟨_, fun b hb => by
      rcases joinForest_child.1 hb with ⟨_, h, -⟩ | ⟨_, _, -, h, rfl⟩ | ⟨_, _, _, -, h, -⟩ |
        ⟨_, _, _, h, -⟩ <;> cases h
      exact ht _ _⟩
  refine ⟨fun a => ?_⟩
  rcases a with _ | i | ⟨i, x⟩ | ⟨i, x, k⟩
  · refine ⟨_, fun b hb => ?_⟩
    rcases joinForest_child.1 hb with ⟨_, -, rfl⟩ | ⟨_, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩ |
        ⟨_, _, _, h, -⟩
    · exact hm _
    all_goals cases h
  exacts [hm i, ht i x, hl i x k]

theorem card_join {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hι : #ι = κ) (hK : #K ≤ κ)
    (hV : ∀ i, #(V i) ≤ κ) : #(JV V K) = κ := by
  refine le_antisymm ?_ ?_
  · let e : JV V K → Option (ι ⊕ (Σ i, V i) ⊕ (Σ i, V i) × K)
      | .r => none
      | .m i => some (.inl i)
      | .t i x => some (.inr (.inl ⟨i, x⟩))
      | .l i x k => some (.inr (.inr (⟨i, x⟩, k)))
    have he : Function.Injective e := by
      rintro (_ | _ | ⟨i, x⟩ | ⟨i, x, k⟩) (_ | _ | ⟨j, y⟩ | ⟨j, y, k'⟩) h <;> simp [e, and_assoc] at h ⊢ <;>
        exact h
    have hS : #(Σ i, V i) ≤ κ := by
      rw [mk_sigma]
      exact (sum_le_mk_mul_iSup _).trans (mul_le_of_le hκ hι.le (ciSup_le' hV))
    refine (mk_le_of_injective he).trans ?_
    simp only [mk_option, mk_sum, mk_prod, lift_id, hι]
    exact add_le_of_le hκ (add_le_of_le hκ le_rfl (add_le_of_le hκ hS
      (mul_le_of_le hκ hS hK))) (one_lt_aleph0.le.trans hκ)
  · rw [← hι]
    exact mk_le_of_injective (f := JV.m) fun a b h => by cases h; rfl

end Join

/-- **Lemma 4.1** for trees: an infinite antichain of `μ` trees gives a tree with neither the
`μ`-EPP nor the EPP, which is rayless if the given trees are. -/
theorem exists_tree_not_epp {ι K : Type u} [Infinite ι] [Infinite K] {V : ι → Type u}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).IsTree) (hA : Antichain G) :
    ∃ T : SimpleGraph (JV V K), T.IsTree ∧ ((∀ i, Rayless (G i)) → Rayless T) ∧
      ¬ KappaEPP #ι T ∧ ¬ EPP T := by
  have hne : ∀ i, Nonempty (V i) := fun i => (hG i).connected.nonempty
  let t : ∀ i, V i := fun i => (hne i).some
  choose F hF hF' using fun i => Forest.ofTree (hG i) (t i)
  have h1 := joinForest_graph (K := K) hF'
  simp_rw [hF] at h1
  refine ⟨joinGraph K G t, ?_, fun hr => ?_, join_not_epp (fun i => (hG i).connected) hA⟩
  · rw [← h1]
    exact isTree _ .r fun v h => by rcases v <;> simp [joinForest] at h ⊢
  · rw [← h1]
    exact joinForest_rayless fun i => by rw [hF]; exact hr i

/-! ### A tree with only one embedding into itself -/

section Chain

/-- The vertices of `chainForest`. The pieces are indexed by finite sequences. The vertex `m l p` is
the middle of a path from the vertex `p.1` of the piece `l` to the root of the piece `p :: l`. -/
inductive PV (K : Type u) : Type u
  | s (l : List (K × K)) (x : K) : PV K
  | m (l : List (K × K)) (p : K × K) : PV K

variable {K : Type u} (F : List (K × K) → Forest K)

/-- The level of the root of a piece. -/
def chainLev : List (K × K) → ℕ
  | [] => 0
  | p :: l => chainLev l + (F l).lev p.1 + 2

open Classical in
/-- Glue the trees `F l`. -/
noncomputable def chainForest : Forest (PV K) where
  par
    | .s l x => if (F l).lev x = 0 then
        match l with
        | [] => .s [] x
        | p :: l => .m l p
      else .s l ((F l).par x)
    | .m l p => .s l p.1
  lev
    | .s l x => chainLev F l + (F l).lev x
    | .m l p => chainLev F l + (F l).lev p.1 + 1
  par_root a h := by
    rcases a with ⟨l, x⟩ | ⟨l, p⟩
    · simp only [Nat.add_eq_zero_iff] at h
      rcases l with _ | ⟨p, l⟩
      · simp [h.2]
      · simp [chainLev] at h
    · simp at h
  lev_par a h := by
    rcases a with ⟨l, x⟩ | ⟨l, p⟩
    · by_cases hx : (F l).lev x = 0
      · rcases l with _ | ⟨p, l⟩
        · simp [chainLev, hx] at h
        · simp [chainLev, hx]
      · have := (F l).lev_par x hx
        simp only [hx, ↓reduceIte]; omega
    · rfl

/-- The pairs of a parent and a child in `chainForest`. -/
inductive PE : PV K → PV K → Prop
  | ss (l : List (K × K)) (x y : K) : (F l).Child x y → PE (.s l x) (.s l y)
  | sm (l : List (K × K)) (p : K × K) : PE (.s l p.1) (.m l p)
  | ms (l : List (K × K)) (p : K × K) (x : K) : (F (p :: l)).lev x = 0 → PE (.m l p) (.s (p :: l) x)

variable {F}

theorem chain_child {a b : PV K} : (chainForest F).Child a b ↔ PE F a b := by
  constructor
  · rintro ⟨h1, rfl⟩
    rcases b with ⟨l, x⟩ | ⟨l, p⟩
    · by_cases hx : (F l).lev x = 0
      · rcases l with _ | ⟨p, l⟩
        · simp [chainForest, chainLev, hx] at h1
        · simpa [chainForest, hx] using PE.ms l p x hx
      · simpa [chainForest, hx] using PE.ss l _ x ⟨hx, rfl⟩
    · exact .sm l p
  · rintro (⟨l, x, y, h1, rfl⟩ | _ | ⟨l, p, x, h⟩)
    · exact ⟨by simp [chainForest, h1], by simp [chainForest, h1]⟩
    · exact ⟨by simp [chainForest], rfl⟩
    · exact ⟨by simp [chainForest, chainLev], by simp [chainForest, h]⟩

theorem chain_adj {a b : PV K} : (chainForest F).graph.Adj a b ↔ PE F a b ∨ PE F b a := by
  rw [graph_adj, chain_child, chain_child]

theorem card_chain [Infinite K] : #(PV K) = #K := by
  have hκ := aleph0_le_mk K
  refine le_antisymm ?_ ?_
  · let e : PV K → List (K × K) × K ⊕ List (K × K) × (K × K)
      | .s l x => .inl (l, x)
      | .m l p => .inr (l, p)
    have he : Function.Injective e := by
      rintro (_ | _) (_ | _) h <;> simp_all [e]
    refine (mk_le_of_injective he).trans (le_of_eq ?_)
    simp [mk_list_eq_mk, mul_eq_self hκ, add_eq_self hκ]
  · exact mk_le_of_injective (f := PV.s []) fun a b h => by cases h; rfl

theorem chain_infinite [Infinite K] {a : PV K}
    (h : ((chainForest F).graph.neighborSet a).Infinite)
    (hF : ∀ l, ∃ r, ∀ x, (F l).lev x = 0 ↔ x = r) : ∃ l x, a = .s l x := by
  rcases a with ⟨l, x⟩ | ⟨l, p⟩
  · exact ⟨l, x, rfl⟩
  · obtain ⟨r, hr⟩ := hF (p :: l)
    refine absurd ((toFinite {.s l p.1, .s (p :: l) r}).subset fun b hb => ?_) h
    rcases chain_adj.1 hb with h | h <;> cases h
    · next x hx => rw [(hr x).1 hx]; simp
    · simp

/-- If the trees `F l` are pairwise incomparable, every subgraph embedding of the glued tree into
itself is the identity. -/
theorem chain_rigid [Infinite K] (hF : ∀ l, ∃ r, ∀ x, (F l).lev x = 0 ↔ x = r)
    (hA : Antichain fun l => (F l).graph) (f : Copy (chainForest F).graph (chainForest F).graph) :
    ∀ a, f a = a := by
  have hadj : ∀ {a b}, PE F a b → PE F (f a) (f b) ∨ PE F (f b) (f a) := fun h =>
    chain_adj.1 (f.toHom.map_adj (chain_adj.2 (Or.inl h)))
  have hs : ∀ l x, ∃ l' x', f (.s l x) = .s l' x' := fun l x => chain_infinite
    (Copy.infinite_neighbors f (infinite_of_injective (fun k => PV.m l (x, k))
      (fun a b h => by cases h; rfl) fun k => chain_adj.2 (Or.inl (.sm l (x, k))))) hF
  have hedge : ∀ l x y, (F l).graph.Adj x y → ∃ l' x' y', f (.s l x) = .s l' x' ∧
      f (.s l y) = .s l' y' ∧ (F l').graph.Adj x' y' := by
    have key : ∀ l x y, (F l).Child x y → ∃ l' x' y', f (.s l x) = .s l' x' ∧
        f (.s l y) = .s l' y' ∧ (F l').graph.Adj x' y' := by
      intro l x y h
      have h := hadj (.ss l x y h)
      obtain ⟨l₁, x₁, h1⟩ := hs l x
      obtain ⟨l₂, x₂, h2⟩ := hs l y
      rw [h1, h2] at h
      rcases h with h | h <;> cases h <;> exact ⟨_, _, _, h1, h2, by simp_all [graph_adj]⟩
    intro l x y h
    rcases h with h | h
    · exact key l x y h
    · obtain ⟨l', x', y', h1, h2, h3⟩ := key l y x h
      exact ⟨l', y', x', h2, h1, h3.symm⟩
  have hpiece : ∀ l, ∃ g : K → K, ∀ x, f (.s l x) = .s l (g x) := by
    intro l
    obtain ⟨r, hr⟩ := hF l
    have hT := (F l).isTree r fun v h => (hr v).1 h
    obtain ⟨l', r', h0⟩ := hs l r
    have hall : ∀ x, ∃ x', f (.s l x) = .s l' x' := by
      intro x
      obtain ⟨p⟩ := hT.connected.preconnected r x
      have : ∀ a b, (F l).graph.Walk a b → (∃ x', f (.s l a) = .s l' x') →
          ∃ x', f (.s l b) = .s l' x' := by
        intro a b p
        induction p with
        | nil => exact id
        | @cons a b _ h _ ih =>
          rintro ⟨a', ha⟩
          obtain ⟨l₁, x₁, y₁, h1, h2, -⟩ := hedge l a b h
          rw [ha] at h1
          cases h1
          exact ih ⟨_, h2⟩
      exact this _ _ p ⟨_, h0⟩
    choose g hg using hall
    have hl : l = l' := by
      by_contra hne
      refine hA l l' hne ⟨⟨⟨g, fun {a b} h => ?_⟩, fun a b h => ?_⟩⟩
      · obtain ⟨l₁, x₁, y₁, h1, h2, h3⟩ := hedge l a b h
        rw [hg] at h1 h2
        cases h1; cases h2
        exact h3
      · have := f.injective ((hg a).trans ((congrArg (PV.s l') h).trans (hg b).symm))
        cases this; rfl
    subst hl
    exact ⟨g, hg⟩
  choose g hg using hpiece
  have hmid : ∀ l p, f (.m l p) = .m l p ∧ g l p.1 = p.1 := by
    intro l p
    obtain ⟨r, hr⟩ := hF (p :: l)
    have h1 := hadj (.sm l p)
    have h2 := hadj (.ms l p r ((hr r).2 rfl))
    rw [hg] at h1 h2
    generalize f (.m l p) = z at h1 h2
    generalize g l p.1 = x at h1 ⊢
    generalize g (p :: l) r = y at h2
    have hlen : ∀ q : K × K, l ≠ q :: p :: l := fun q h => by
      have := congrArg List.length h
      simp only [List.length_cons] at this; omega
    have hlen' : l ≠ p :: l := fun h => by
      have := congrArg List.length h
      simp at this
    rcases z with ⟨l', z⟩ | ⟨l', q⟩
    · exfalso
      have e1 : l' = l := by rcases h1 with h1 | h1 <;> cases h1 <;> rfl
      have e2 : l' = p :: l := by rcases h2 with h2 | h2 <;> cases h2 <;> rfl
      exact hlen' (e1.symm.trans e2)
    · have e1 : (l' = l ∧ q.1 = x) ∨ l = q :: l' := by
        rcases h1 with h1 | h1 <;> cases h1
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr rfl
      have e2 : l' = p :: l ∨ p :: l = q :: l' := by
        rcases h2 with h2 | h2 <;> cases h2
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases e1 with ⟨rfl, rfl⟩ | e1
      · rcases e2 with e2 | e2
        · exact absurd e2 hlen'
        · cases e2; exact ⟨rfl, rfl⟩
      · exfalso
        rcases e2 with rfl | e2
        · exact hlen _ e1
        · cases e2; exact hlen' e1
  rintro (⟨l, x⟩ | ⟨l, p⟩)
  · rw [hg, (hmid l (x, x)).2]
  · exact (hmid l p).1

/-- (2) implies (6) in Theorem A: an antichain of `κ` trees of size `κ` gives a tree of size `κ`
that is not a proper subgraph of itself. -/
theorem exists_tree_not_properSelf {ι K : Type u} [Infinite K] (hι : #ι = #K) {V : ι → Type u}
    {G : ∀ i, SimpleGraph (V i)} (hV : ∀ i, #(V i) = #K) (hG : ∀ i, (G i).IsTree)
    (hA : Antichain G) : ∃ T : SimpleGraph (PV K), T.IsTree ∧ ¬ ProperSelf T := by
  have hL : #(List (K × K)) = #ι := by
    rw [hι]; simp [mk_list_eq_mk, mul_eq_self (aleph0_le_mk K)]
  obtain ⟨e⟩ := Cardinal.eq.1 hL
  let c := fun i => (Cardinal.eq.1 (hV i).symm).some
  have hne : ∀ i, Nonempty (V i) := fun i => (hG i).connected.nonempty
  have hiso : ∀ l, ((G (e l)).comap (c (e l))) ≃g G (e l) := fun l => Iso.comap (c (e l)) _
  have hT : ∀ l, ((G (e l)).comap (c (e l))).IsTree := fun l => (hiso l).isTree_iff.2 (hG _)
  choose F hF hF' using fun l => Forest.ofTree (hT l) ((c (e l)).symm (hne _).some)
  refine ⟨(chainForest F).graph, isTree _ (.s [] ((c (e [])).symm (hne _).some)) fun v h => ?_, ?_⟩
  · rcases v with ⟨l, x⟩ | ⟨l, p⟩
    · simp only [chainForest, Nat.add_eq_zero_iff] at h
      rcases l with _ | ⟨p, l⟩
      · rw [(hF' [] x).1 h.2]
      · simp [chainLev] at h
    · simp [chainForest] at h
  · rintro ⟨f, hf⟩
    refine hf fun a => ⟨a, chain_rigid (fun l => ⟨_, hF' l⟩) (fun l l' hl => ?_) f a⟩
    dsimp only
    rw [hF, hF]
    rintro ⟨g⟩
    exact hA _ _ (e.injective.ne hl)
      ⟨((hiso l').toCopy.comp g).comp (hiso l).symm.toCopy⟩

end Chain

end KrillTreeErdosPosa
