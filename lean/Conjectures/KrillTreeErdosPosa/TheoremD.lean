import Conjectures.KrillTreeErdosPosa.GraphAntichain
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Theorem D

Disjoint unions of graphs that separate the `κ`-EPP, the `μ`-EPP and the EPP: a connected graph with
isolated vertices (`theoremD_one`), many copies of one connected graph (`theoremD_two`) and the
disjoint union of all finite cycles (`theoremD_three`).
-/

universe u v w

namespace KrillTreeErdosPosa

open Set Cardinal Order SimpleGraph

section Union

variable {ι : Type v} {V : ι → Type u}

/-- The edges of a disjoint union. -/
inductive DE (G : ∀ i, SimpleGraph (V i)) : (Σ i, V i) → (Σ i, V i) → Prop
  | mk (i : ι) (x y : V i) : (G i).Adj x y → DE G ⟨i, x⟩ ⟨i, y⟩

/-- The disjoint union of a family of graphs. -/
def disjUnion (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj := DE G
  symm := ⟨fun _ _ ⟨i, x, y, h⟩ => ⟨i, y, x, h.symm⟩⟩
  loopless := ⟨fun a h => by
    have : ∀ a b, DE G a b → a ≠ b := by
      rintro _ _ ⟨i, x, y, h⟩ e
      cases e
      exact (G i).loopless.irrefl _ h
    exact this _ _ h rfl⟩

variable {G : ∀ i, SimpleGraph (V i)}

/-- The inclusion of a member of the family. -/
def copyIn (G : ∀ i, SimpleGraph (V i)) (i : ι) : Copy (G i) (disjUnion G) :=
  ⟨⟨fun x => ⟨i, x⟩, fun h => .mk i _ _ h⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

/-- Disjoint copies of the members of the family give a copy of the union. -/
def unionCopy {W : Type w} {Γ : SimpleGraph W} (c : ∀ i, Copy (G i) Γ)
    (hc : ∀ i j, i ≠ j → ∀ x y, c i x ≠ c j y) : Copy (disjUnion G) Γ :=
  ⟨⟨fun x => c x.1 x.2, fun {_ _} ⟨i, _, _, h⟩ => (c i).toHom.map_adj h⟩, by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    by_cases hij : i = j
    · subst hij
      exact congrArg _ ((c i).injective h)
    · exact absurd h (hc i j hij x y)⟩

/-- A copy of a connected graph in a disjoint union lies in one member of the family. -/
theorem copy_component {U : Type w} {J : SimpleGraph U} (hJ : J.Connected)
    (f : Copy J (disjUnion G)) : ∃ i, ∃ g : Copy J (G i), ∀ x, f x = ⟨i, g x⟩ := by
  obtain ⟨c⟩ := hJ.nonempty
  have hstep : ∀ u v, J.Walk u v → (f u).1 = (f v).1 := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons u v _ h _ ih =>
      rw [← ih]
      have h1 : DE G (f u) (f v) := f.toHom.map_adj h
      generalize f u = a, f v = b at h1
      cases h1; rfl
  have hall : ∀ x, ∃ y, f x = ⟨(f c).1, y⟩ := fun x => by
    obtain ⟨p⟩ := hJ.preconnected c x
    have := hstep _ _ p
    generalize (f c).1 = i at this ⊢
    subst this
    exact ⟨_, rfl⟩
  choose g hg using hall
  refine ⟨_, ⟨⟨g, fun {x y} h => ?_⟩, fun x y h => f.injective ?_⟩, hg⟩
  · have h1 : DE G (f x) (f y) := f.toHom.map_adj h
    rw [hg x, hg y] at h1
    cases h1; assumption
  · change f x = f y
    rw [hg x, hg y]; exact congrArg _ h

end Union

/-- Greedy choice of disjoint copies. If fewer than `κ` members of a family of at most `κ` graphs
always have fewer than `κ` vertices together, the disjoint union of the family has the `κ`-EPP. -/
theorem kappaEPP_disjUnion {K ι : Type u} [Infinite K] (hι : #ι ≤ #K) {V : ι → Type u}
    (G : ∀ i, SimpleGraph (V i))
    (hV : ∀ (T : Type u) (φ : T → ι), #T < #K → #(Σ t, V (φ t)) < #K) :
    KappaEPP #K (disjUnion G) := by
  classical
  refine kappaEPP_iff.2 fun W Γ hΓ => ?_
  have hL : #(K × ι) ≤ #(#K).ord.ToType := by
    rw [mk_ord_toType, mk_prod, lift_id, lift_id]
    exact mul_le_of_le (aleph0_le_mk K) le_rfl hι
  obtain ⟨e⟩ := hL
  have hF : ∀ (l : K × ι) (X : Set W), ∃ f : Copy (G l.2) Γ, #X < #K → ∀ x, f x ∉ X := by
    intro l X
    by_cases hX : #X < #K
    · obtain ⟨f, hf⟩ := hΓ X hX
      exact ⟨f.comp (copyIn G l.2), fun _ x => hf _⟩
    · obtain ⟨f, -⟩ := hΓ ∅ (by
        rw [mk_set_eq_zero_iff.2 rfl]; exact aleph0_pos.trans_le (aleph0_le_mk K))
      exact ⟨f.comp (copyIn G l.2), fun h => absurd h hX⟩
  choose F hF using hF
  have hwf : WellFounded fun l m : K × ι => e l < e m := InvImage.wf e wellFounded_lt
  let c : ∀ l : K × ι, Copy (G l.2) Γ := hwf.fix fun l ih =>
    F l (⋃ j : {j // e j < e l}, range (ih j.1 j.2))
  have hc : ∀ l, c l = F l (⋃ j : {j // e j < e l}, range (c j.1)) := fun l =>
    WellFounded.fix_eq _ _ _
  have hcard : ∀ l, #(⋃ j : {j // e j < e l}, range (c j.1) : Set W) < #K := by
    intro l
    refine lt_of_le_of_lt ?_ (hV {j // e j < e l} (fun j => j.1.2) ?_)
    · refine mk_le_of_surjective (f := fun x : Σ j : {j // e j < e l}, V j.1.2 =>
        ⟨c x.1.1 x.2, mem_iUnion.2 ⟨x.1, x.2, rfl⟩⟩) ?_
      rintro ⟨w, hw⟩
      obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hw
      exact ⟨⟨j, x⟩, rfl⟩
    · refine lt_of_le_of_lt ?_ (card_Iio_ord (e l))
      exact mk_le_of_injective (f := fun j => ⟨e j.1, j.2⟩) fun a b h =>
        Subtype.ext (e.injective (congrArg Subtype.val h))
  have hlt : ∀ l m, e m < e l → ∀ x y, c l x ≠ c m y := fun l m hm x y h => by
    have h1 := hF l _ (hcard l) x
    rw [← hc] at h1
    exact h1 (mem_iUnion.2 ⟨⟨m, hm⟩, y, h.symm⟩)
  have hne : ∀ l m, l ≠ m → ∀ x y, c l x ≠ c m y := fun l m hlm x y => by
    rcases lt_or_gt_of_ne (e.injective.ne hlm) with h | h
    · exact (hlt m l h y x).symm
    · exact hlt l m h x y
  refine ⟨fun k => unionCopy (fun i => c (k, i)) fun i j hij => hne (k, i) (k, j) fun h => hij (congrArg Prod.snd h),
    fun k k' hk => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hne (k', y.1) (k, x.1) (fun h => hk (congrArg Prod.fst h).symm) _ _ hy

/-! ### Part 1 -/

section Isolated

variable {U : Type u} (J : SimpleGraph U) (K : Type u)

/-- One graph together with single vertices. -/
def IsoV (U K : Type u) : Option K → Type u
  | none => U
  | some _ => PUnit

/-- One graph together with single vertices. -/
def isoG : ∀ i, SimpleGraph (IsoV U K i)
  | none => J
  | some _ => ⊥

/-- The disjoint union of `J` and isolated vertices indexed by `K`. -/
def withIsolated : SimpleGraph (Σ i, IsoV U K i) := disjUnion (isoG J K)

theorem card_isoV_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hU : #U ≤ κ) (i : Option K) :
    #(IsoV U K i) ≤ κ := by
  rcases i with _ | k
  · exact hU
  · change #PUnit ≤ κ
    rw [mk_punit]; exact one_lt_aleph0.le.trans hκ

/-- A graph with fewer than `κ` vertices together with `κ` isolated vertices has the `κ`-EPP. -/
theorem kappaEPP_withIsolated [Infinite K] (hU : #U < #K) :
    KappaEPP #K (withIsolated J K) := by
  have hκ := aleph0_le_mk K
  refine kappaEPP_disjUnion ?_ _ fun T φ hT => ?_
  · rw [mk_option]; exact add_le_of_le hκ le_rfl (one_lt_aleph0.le.trans hκ)
  · have hm : max 1 #U < #K := max_lt (one_lt_aleph0.trans_le hκ) hU
    rw [mk_sigma]
    refine ((sum_le_mk_mul_iSup _).trans ?_).trans_lt (mul_lt_of_lt hκ hT hm)
    refine mul_le_mul' le_rfl (ciSup_le' fun t => ?_)
    generalize φ t = i
    rcases i with _ | k
    · exact le_max_right _ _
    · change #PUnit ≤ _
      rw [mk_punit]; exact le_max_left _ _

variable {J K} {W : Type u} {Γ : SimpleGraph W}

/-- A copy of an infinite connected graph with isolated vertices gives a copy of the graph in the
main part of the host graph. -/
theorem copy_of_withIsolated [Infinite U] (hJ : J.Connected)
    (f : Copy (withIsolated J K) (withIsolated Γ K)) :
    ∃ g : Copy J Γ, ∀ x : U, f ⟨none, x⟩ = ⟨none, g x⟩ := by
  obtain ⟨i, g, hg⟩ := copy_component hJ (f.comp (copyIn (isoG J K) none))
  rcases i with _ | k
  · exact ⟨g, hg⟩
  · exfalso
    obtain ⟨a, b, hab⟩ := exists_pair_ne U
    have h1 : ∀ x y : IsoV W K (some k), x = y := fun _ _ => rfl
    exact hab (g.injective (h1 _ _))

theorem withIsolated_not_epp [Infinite U] (hJ : J.Connected) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hμK : μ < #K) (h1 : ∀ f g : Copy J Γ, ∃ v w, f v = g w)
    (h2 : ∀ X : Set W, #X < μ → ∃ f : Copy J Γ, ∀ v, f v ∉ X) :
    ¬ KappaEPP μ (withIsolated J K) ∧ ¬ EPP (withIsolated J K) := by
  refine not_epp_of_host (Γ := withIsolated Γ K) hμ (fun f g => ?_) fun X hX => ?_
  · obtain ⟨f', hf⟩ := copy_of_withIsolated hJ f
    obtain ⟨g', hg⟩ := copy_of_withIsolated hJ g
    obtain ⟨v, w, h⟩ := h1 f' g'
    exact ⟨⟨none, v⟩, ⟨none, w⟩, by rw [hf, hg, h]⟩
  · have : Infinite K := infinite_iff.2 (hμ.trans hμK.le)
    obtain ⟨f, hf⟩ := h2 {w | (⟨none, w⟩ : Σ i, IsoV W K i) ∈ X} ((mk_le_of_injective
      (f := fun w => (⟨⟨none, w.1⟩, w.2⟩ : X)) fun a b h => Subtype.ext
        (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)).trans_lt hX)
    let Y : Set K := {k | (⟨some k, PUnit.unit⟩ : Σ i, IsoV W K i) ∈ X}
    have hY : #Y < #K := ((mk_le_of_injective
      (f := fun k => (⟨⟨some k.1, PUnit.unit⟩, k.2⟩ : X)) fun a b h => Subtype.ext (by
        have := congrArg Sigma.fst (congrArg Subtype.val h)
        simpa using this)).trans_lt hX).trans hμK
    obtain ⟨e⟩ := Cardinal.eq.1 (mk_compl_of_infinite Y hY).symm
    let c : ∀ i, Copy (isoG J K i) (withIsolated Γ K) := fun i => match i with
      | none => (copyIn (isoG Γ K) none).comp f
      | some k => ⟨⟨fun _ => ⟨some (e k).1, PUnit.unit⟩, fun {a b} h => h.elim⟩, fun _ _ _ => rfl⟩
    refine ⟨unionCopy c ?_, ?_⟩
    · rintro (_ | k) (_ | k') hne x y h
      · exact hne rfl
      · have h3 : (none : Option K) = some (e k').1 := congrArg Sigma.fst h
        cases h3
      · have h3 : some (e k).1 = (none : Option K) := congrArg Sigma.fst h
        cases h3
      · have h3 := congrArg Sigma.fst h
        have h4 : (e k).1 = (e k').1 := Option.some.inj h3
        exact hne (congrArg some (e.injective (Subtype.ext h4)))
    · rintro ⟨_ | k, x⟩
      · exact hf x
      · exact (e k).2

end Isolated

/-- **Theorem D**, part 1. For all infinite cardinals `μ < κ` there is a graph of size `κ` that has
the `κ`-EPP but neither the `μ`-EPP nor the EPP. -/
theorem theoremD_one {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ) :
    ∃ (V : Type u) (G : SimpleGraph V), #V = κ ∧ KappaEPP κ G ∧ ¬ KappaEPP μ G ∧ ¬ EPP G := by
  obtain ⟨U, W, J, Γ, hU, hJ, h1, h2⟩ := exists_connected_host hμ
  have hκ := hμ.trans hμκ.le
  have hK := mk_out κ
  have : Infinite U := infinite_iff.2 (hU ▸ hμ)
  have : Infinite κ.out := infinite_iff.2 (by rwa [hK])
  have h3 := kappaEPP_withIsolated J κ.out (by rw [hK, hU]; exact hμκ)
  rw [hK] at h3
  refine ⟨_, withIsolated J κ.out, le_antisymm ?_ ?_, h3,
    withIsolated_not_epp hJ hμ (by rwa [hK]) h1 h2⟩
  · rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans (mul_le_of_le hκ ?_ (ciSup_le' fun i =>
      card_isoV_le κ.out hκ (hU.trans_le hμκ.le) i))
    rw [mk_option, hK]; exact add_le_of_le hκ le_rfl (one_lt_aleph0.le.trans hκ)
  · refine hK.symm.trans_le (mk_le_of_injective
      (f := fun k => (⟨some k, PUnit.unit⟩ : Σ i, IsoV U κ.out i)) fun a b h => ?_)
    exact Option.some.inj (congrArg Sigma.fst h)

/-! ### Part 2 -/

section Copies

variable {U : Type u} (J : SimpleGraph U) (ι : Type u)

/-- The disjoint union of copies of `J` indexed by `ι`. -/
def manyCopies : SimpleGraph (Σ _ : ι, U) := disjUnion fun _ : ι => J

variable {J ι}

theorem hasDisjointCopies_manyCopies [Infinite ι] {W : Type u} {Γ : SimpleGraph W}
    (h : manyCopies J ι ⊑ Γ) : HasDisjointCopies ι (manyCopies J ι) Γ := by
  obtain ⟨f⟩ := h
  have hι : #(ι × ι) = #ι := by rw [mk_prod, lift_id, mul_eq_self (aleph0_le_mk ι)]
  obtain ⟨e⟩ := Cardinal.eq.1 hι
  have hne : ∀ p q : ι × ι, p ≠ q → ∀ x y : U, f ⟨e p, x⟩ ≠ f ⟨e q, y⟩ := fun p q hpq x y h =>
    hpq (e.injective (congrArg Sigma.fst (f.injective h)))
  refine ⟨fun k => unionCopy (fun i => f.comp (copyIn (fun _ : ι => J) (e (k, i))))
    fun i j hij => hne (k, i) (k, j) fun h => hij (congrArg Prod.snd h), fun k k' hk => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hne (k', y.1) (k, x.1) (fun h => hk (congrArg Prod.fst h).symm) _ _ hy

/-- A disjoint union of `μ` copies of one graph has the `ρ`-EPP for all infinite `ρ ≤ μ`. -/
theorem kappaEPP_manyCopies [Infinite ι] {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) (hρι : ρ ≤ #ι) :
    KappaEPP ρ (manyCopies J ι) := by
  intro W Γ
  by_cases h : manyCopies J ι ⊑ Γ
  · rw [← mk_out ρ] at hρι
    obtain ⟨e⟩ := hρι
    exact Or.inl ((hasDisjointCopies_manyCopies h).congr e)
  · refine Or.inr ⟨∅, ?_, fun h' => h ?_⟩
    · rw [mk_set_eq_zero_iff.2 rfl]; exact aleph0_pos.trans_le hρ
    · obtain ⟨f, -⟩ := contained_induce_iff.1 h'
      exact ⟨f⟩

/-- A disjoint union of infinitely many copies of one graph has the EPP. -/
theorem epp_manyCopies [Infinite ι] : EPP (manyCopies J ι) := by
  refine ⟨fun _ => 0, fun k W Γ => ?_⟩
  by_cases h : manyCopies J ι ⊑ Γ
  · exact Or.inl ((hasDisjointCopies_manyCopies h).congr
      (Fin.valEmbedding.trans (Infinite.natEmbedding ι)))
  · refine Or.inr ⟨∅, by simp, fun h' => h ?_⟩
    obtain ⟨f, -⟩ := contained_induce_iff.1 h'
    exact ⟨f⟩

end Copies

/-- **Theorem D**, part 2. For all infinite cardinals `μ < κ` there is a graph of size `κ` that has
the EPP and the `ρ`-EPP for every infinite `ρ ≤ μ`, but not the `κ`-EPP. -/
theorem theoremD_two {μ κ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ) :
    ∃ (V : Type u) (G : SimpleGraph V), #V = κ ∧ EPP G ∧
      (∀ ρ : Cardinal.{u}, ℵ₀ ≤ ρ → ρ ≤ μ → KappaEPP ρ G) ∧ ¬ KappaEPP κ G := by
  have hκ := hμ.trans hμκ.le
  obtain ⟨U, W, J, Γ, hU, hJ, h1, h2⟩ := exists_connected_host hκ
  have hι := mk_out μ
  have : Infinite μ.out := infinite_iff.2 (by rwa [hι])
  refine ⟨_, manyCopies J μ.out, ?_, epp_manyCopies, fun ρ hρ hρμ =>
    kappaEPP_manyCopies hρ (by rwa [hι]), fun h => ?_⟩
  · have h3 : #(Σ _ : μ.out, U) = μ * κ := by
      rw [mk_sigma, sum_const, lift_id, lift_id, hι, hU]
    rw [h3, mul_eq_right hκ hμκ.le (aleph0_pos.trans_le hμ).ne']
  rcases h _ (manyCopies Γ μ.out) with ⟨f, hf⟩ | ⟨X, hX, hX'⟩
  · obtain ⟨i₀⟩ : Nonempty μ.out := inferInstance
    choose p g hg using fun k => copy_component hJ ((f k).comp (copyIn (fun _ : μ.out => J) i₀))
    obtain ⟨k, k', hp, hk⟩ : ∃ k k', p k = p k' ∧ k ≠ k' := by
      by_contra hcon
      push Not at hcon
      have h3 := mk_le_of_injective (f := p) hcon
      rw [hι, mk_out] at h3
      exact h3.not_gt hμκ
    obtain ⟨v, w, hvw⟩ := h1 (g k) (g k')
    refine Set.disjoint_left.1 (hf k k' hk) ⟨⟨i₀, v⟩, rfl⟩ ⟨⟨i₀, w⟩, ?_⟩
    have h4 : f k ⟨i₀, v⟩ = ⟨p k, g k v⟩ := hg k v
    have h5 : f k' ⟨i₀, w⟩ = ⟨p k', g k' w⟩ := hg k' w
    rw [h4, h5, hvw, hp]
  · refine hX' (contained_induce_iff.2 ?_)
    choose f hf using fun i : μ.out => h2 {w | (⟨i, w⟩ : Σ _ : μ.out, W) ∈ X}
      ((mk_le_of_injective (f := fun w => (⟨⟨i, w.1⟩, w.2⟩ : X)) fun a b h => Subtype.ext
        (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)).trans_lt hX)
    exact ⟨unionCopy (fun i => (copyIn (fun _ : μ.out => Γ) i).comp (f i)) fun i j hij x y h =>
      hij (congrArg Sigma.fst h), fun x => hf x.1 x.2⟩

/-! ### Part 3 -/

/-- The cycle of length `n`, on a vertex set in the universe `u`. -/
def cyc (n : ℕ) : SimpleGraph (ULift.{u} (Fin n)) := (cycleGraph n).comap ULift.down

/-- The disjoint union of the cycles of all lengths `m ≥ 3`, where the cycle with index `n` has
length `n + 3`. -/
def allCycles : SimpleGraph (Σ n : ULift.{u} ℕ, ULift.{u} (Fin (n.down + 3))) :=
  disjUnion fun n => cyc (n.down + 3)

theorem cyc_connected (n : ℕ) : (cyc.{u} (n + 3)).Connected :=
  (Iso.comap Equiv.ulift (cycleGraph (n + 3))).connected_iff.2 (connected_cycleGraph_add_one)

/-- Cycles of different lengths do not embed in each other. -/
theorem eq_of_copy_cyc {a b : ℕ} (f : Copy (cyc.{u} (a + 3)) (cyc.{u} (b + 3))) : a = b := by
  let i := fun n => Iso.comap (Equiv.ulift.{u}) (cycleGraph (n + 3))
  let g : Copy (cycleGraph (a + 3)) (cycleGraph (b + 3)) :=
    ((i b).toCopy.comp f).comp (i a).symm.toCopy
  have hle : a + 3 ≤ b + 3 := by
    simpa using Fintype.card_le_of_injective g g.injective
  have hnb : ∀ x y, (cycleGraph (b + 3)).Adj (g x) y → ∃ x', g x' = y := by
    intro x y hy
    have h1 : ((cycleGraph (a + 3)).neighborFinset x).map ⟨g, g.injective⟩ ⊆
        (cycleGraph (b + 3)).neighborFinset (g x) := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
      rw [mem_neighborFinset] at hw ⊢
      exact g.toHom.map_adj hw
    have h2 := Finset.eq_of_subset_of_card_le h1 (by
      rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        cycleGraph_degree_three_le, cycleGraph_degree_three_le])
    have h3 := (mem_neighborFinset _ _ _).2 hy
    rw [← h2] at h3
    obtain ⟨w, -, hw⟩ := Finset.mem_map.1 h3
    exact ⟨w, hw⟩
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨p⟩ := (connected_cycleGraph_add_one (n := b + 2)).preconnected (g 0) y
    have : ∀ u v, (cycleGraph (b + 3)).Walk u v → (∃ x, g x = u) → ∃ x, g x = v := by
      intro u v p
      induction p with
      | nil => exact id
      | cons h _ ih =>
        rintro ⟨x, rfl⟩
        exact ih (hnb x _ h)
    exact this _ _ p ⟨0, rfl⟩
  have hge : b + 3 ≤ a + 3 := by
    simpa using Fintype.card_le_of_surjective g hsurj
  omega

theorem kappaEPP_allCycles : KappaEPP ℵ₀ allCycles.{u} := by
  have hK : #(ULift.{u} ℕ) = ℵ₀ := by simp
  rw [← hK]
  refine kappaEPP_disjUnion le_rfl _ fun T φ hT => ?_
  rw [hK] at hT ⊢
  have : Finite T := lt_aleph0_iff_finite.1 hT
  exact lt_aleph0_of_finite _

section Host

variable (a : ℕ)

/-- The components of the host graph: a complete graph with `2 (a + 3) - 1` vertices and countably
many copies of each cycle whose length is not `a + 3`. -/
def CV : Option (ULift.{u} (ℕ × {n : ℕ // n ≠ a})) → Type u
  | none => ULift.{u} (Fin (2 * a + 5))
  | some p => ULift.{u} (Fin (p.down.2.1 + 3))

/-- The components of the host graph. -/
def cG : ∀ i, SimpleGraph (CV.{u} a i)
  | none => ⊤
  | some p => cyc (p.down.2.1 + 3)

variable {a}

theorem exists_copy_in_top (f : Copy (cyc.{u} (a + 3)) (disjUnion (cG.{u} a))) :
    ∃ g : ULift.{u} (Fin (a + 3)) → ULift.{u} (Fin (2 * a + 5)), Function.Injective g ∧
      ∀ x, f x = ⟨none, g x⟩ := by
  obtain ⟨i, g, hg⟩ := copy_component (cyc_connected a) f
  rcases i with _ | p
  · exact ⟨g, g.injective, hg⟩
  · exact absurd (eq_of_copy_cyc g).symm p.down.2.2

theorem host_no_two : ¬ HasDisjointCopies (Fin 2) allCycles.{u} (disjUnion (cG.{u} a)) := by
  rintro ⟨f, hf⟩
  let c := copyIn (fun n : ULift.{u} ℕ => cyc.{u} (n.down + 3)) ⟨a⟩
  obtain ⟨g, hg, hg'⟩ := exists_copy_in_top ((f 0).comp c)
  obtain ⟨k, hk, hk'⟩ := exists_copy_in_top ((f 1).comp c)
  have hinj : Function.Injective (Sum.elim g k) := by
    refine hg.sumElim hk fun x y h => ?_
    refine Set.disjoint_left.1 (hf 0 1 (by decide)) ⟨⟨⟨a⟩, x⟩, rfl⟩ ⟨⟨⟨a⟩, y⟩, ?_⟩
    have h1 : f 0 ⟨⟨a⟩, x⟩ = ⟨none, g x⟩ := hg' x
    have h2 : f 1 ⟨⟨a⟩, y⟩ = ⟨none, k y⟩ := hk' y
    rw [h1, h2, h]
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_sum, Fintype.card_ulift, Fintype.card_fin] at this
  omega

/-- Rename the vertices of a cycle along an equality of lengths. -/
def recast {m n : ℕ} (h : m = n) (x : ULift.{u} (Fin m)) : ULift.{u} (Fin n) := ⟨x.down.cast h⟩

theorem recast_injective {m n : ℕ} (h : m = n) : Function.Injective (recast.{u} h) := by
  subst h
  exact fun _ _ h => h

theorem host_avoid (X : Finset (Σ i, CV.{u} a i)) (hX : X.card ≤ a + 2) :
    ∃ f : Copy allCycles.{u} (disjUnion (cG.{u} a)), ∀ v, f v ∉ (X : Set (Σ i, CV.{u} a i)) := by
  classical
  -- the cycle of length `a + 3` goes to the complete graph
  let Y : Finset (ULift.{u} (Fin (2 * a + 5))) :=
    Finset.univ.filter fun v => (⟨none, v⟩ : Σ i, CV.{u} a i) ∈ X
  have hY : Y.card ≤ a + 2 := by
    refine (Finset.card_le_card_of_injOn (fun v => (⟨none, v⟩ : Σ i, CV.{u} a i))
      (fun v hv => (Finset.mem_filter.1 hv).2) fun v _ w _ h => ?_).trans hX
    exact eq_of_heq (Sigma.mk.inj h).2
  have hY' : Fintype.card (ULift.{u} (Fin (a + 3))) ≤ Fintype.card {v // v ∈ Yᶜ} := by
    rw [Fintype.card_coe, Finset.card_compl]
    simp only [Fintype.card_ulift, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hY'
  have he : ∀ x, (⟨none, (e x).1⟩ : Σ i, CV.{u} a i) ∉ X := fun x hx =>
    Finset.mem_compl.1 (e x).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
  -- each other cycle has a copy that `X` does not meet
  have hk : ∀ n : {n : ℕ // n ≠ a}, ∃ k : ℕ, ∀ x, (⟨some ⟨(k, n)⟩, x⟩ : Σ i, CV.{u} a i) ∉ X := by
    intro n
    by_contra hcon
    push Not at hcon
    choose x hx using hcon
    refine not_injective_infinite_finite (fun k : ℕ => (⟨_, hx k⟩ : X)) fun k k' h => ?_
    have h1 := Option.some.inj (congrArg Sigma.fst (congrArg Subtype.val h))
    exact congrArg (fun p => p.down.1) h1
  choose k hk using hk
  let c : ∀ n : ULift.{u} ℕ, Copy (cyc.{u} (n.down + 3)) (disjUnion (cG.{u} a)) := fun n =>
    if h : n.down = a then
      (copyIn (cG.{u} a) none).comp ⟨⟨fun x => (e (recast (congrArg (· + 3) h) x)).1, fun {x y} hxy =>
        (top_adj _ _).2 fun h' => hxy.ne
          (recast_injective _ (e.injective (Subtype.ext h')))⟩, fun x y h' =>
            recast_injective _ (e.injective (Subtype.ext h'))⟩
    else copyIn (cG.{u} a) (some ⟨(k ⟨n.down, h⟩, ⟨n.down, h⟩)⟩)
  have hc1 : ∀ n : ULift.{u} ℕ, n.down = a → ∀ x, ∃ y, c n x = ⟨none, (e y).1⟩ := fun n h x => by
    simp only [c, h, ↓reduceDIte]
    exact ⟨_, rfl⟩
  have hc2 : ∀ (n : ULift.{u} ℕ) (h : n.down ≠ a), ∀ x,
      c n x = ⟨some ⟨(k ⟨n.down, h⟩, ⟨n.down, h⟩)⟩, x⟩ := fun n h x => by
    simp only [c, h, ↓reduceDIte]
    rfl
  refine ⟨unionCopy c fun m n hmn x y hxy => ?_, ?_⟩
  · by_cases hm : m.down = a <;> by_cases hn : n.down = a
    · exact hmn (ULift.down_injective (hm.trans hn.symm))
    · obtain ⟨z, hz⟩ := hc1 m hm x
      rw [hz, hc2 n hn] at hxy
      cases congrArg Sigma.fst hxy
    · obtain ⟨z, hz⟩ := hc1 n hn y
      rw [hz, hc2 m hm] at hxy
      cases congrArg Sigma.fst hxy
    · rw [hc2 m hm, hc2 n hn] at hxy
      have h1 := Option.some.inj (congrArg Sigma.fst hxy)
      exact hmn (ULift.down_injective (congrArg (fun p => p.down.2.1) h1))
  · rintro ⟨n, x⟩
    change c n x ∉ (X : Set _)
    by_cases hn : n.down = a
    · obtain ⟨z, hz⟩ := hc1 n hn x
      rw [hz]; exact he z
    · rw [hc2 n hn]; exact hk ⟨n.down, hn⟩ x

end Host

/-- **Theorem D**, part 3. The disjoint union of the cycles of all lengths `m ≥ 3` has the
`ℵ₀`-EPP but not the EPP. -/
theorem theoremD_three : KappaEPP ℵ₀ allCycles.{u} ∧ ¬ EPP allCycles.{u} := by
  refine ⟨kappaEPP_allCycles, ?_⟩
  rintro ⟨f, hf⟩
  rcases hf 2 _ (disjUnion (cG.{u} (f 2))) with h | ⟨X, hX, hX'⟩
  · exact host_no_two h
  · exact hX' (contained_induce_iff.2 (host_avoid X (by omega)))

end KrillTreeErdosPosa
