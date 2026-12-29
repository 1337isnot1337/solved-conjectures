import Conjectures.MetricCompletionsInd.Space
import Conjectures.MetricCompletionsInd.CubeDimension

/-!
# The covering dimension of `Y`

Section 6 of `results/metric-completions-ind/PROOF.md`. The upper bound follows the text. For the
lower bound the text uses the completion theorem of Katětov and Morita. Here it is derived directly
from Lemma 6 and the theorem of Poincaré and Miranda.
-/

open Set Topology WeakSelectionsMetrizable

namespace MetricCompletionsInd

universe u

section Partitions
variable {T : Type u} [TopologicalSpace T] {ι : Type}

/-- Finitely many members of the family `r` of equivalence relations control `f` near every
point. -/
def Ctl (r : ι → Setoid T) {Z : Type*} [TopologicalSpace Z] (f : T → Z) : Prop :=
  ∀ t, ∀ O : Set Z, IsOpen O → f t ∈ O → ∃ F : Finset ι, ∀ t', (∀ j ∈ F, r j t t') → f t' ∈ O

omit [TopologicalSpace T] in
theorem Ctl.prodMk {r : ι → Setoid T} {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
    {f : T → Z} {g : T → Z'} (hf : Ctl r f) (hg : Ctl r g) : Ctl r fun t => (f t, g t) := by
  classical
  intro t O hO ht
  obtain ⟨O1, O2, h1, h2, hx1, hx2, h12⟩ := isOpen_prod_iff.1 hO _ _ ht
  obtain ⟨F, hF⟩ := hf t O1 h1 hx1
  obtain ⟨F', hF'⟩ := hg t O2 h2 hx2
  exact ⟨F ∪ F', fun t' h => h12 ⟨hF t' fun j hj => h j (Finset.mem_union_left _ hj),
    hF' t' fun j hj => h j (Finset.mem_union_right _ hj)⟩⟩

omit [TopologicalSpace T] in
theorem Ctl.pi {r : ι → Setoid T} {κ : Type*} {Z : κ → Type*} [∀ i, TopologicalSpace (Z i)]
    {f : ∀ i, T → Z i} (hf : ∀ i, Ctl r (f i)) : Ctl r fun t i => f i t := by
  classical
  intro t O hO ht
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hO _ ht
  have : ∀ i, ∃ F : Finset ι, i ∈ I → ∀ t', (∀ j ∈ F, r j t t') → f i t' ∈ u i := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨F, hF⟩ := hf i t (u i) (hu i hi).1 (hu i hi).2
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose F hF using this
  exact ⟨I.biUnion F, fun t' h => hI fun i hi => hF i hi t' fun j hj =>
    h j (Finset.mem_biUnion.2 ⟨i, hi, hj⟩)⟩

/-- A space whose topology is induced by countably many partitions into open sets has covering
dimension `0`. This is the statement that subspaces of countable products of discrete spaces have
covering dimension `0`. -/
theorem dimLE_zero_of_ctl [Countable ι] (r : ι → Setoid T) (hr : ∀ j t, IsOpen {t' | r j t t'})
    (h : Ctl r (id : T → T)) : DimLE T 0 := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Option ι)
  let r' : Option ι → Setoid T := fun o => o.elim ⊤ r
  have hr' : ∀ j t, IsOpen {t' | r' j t t'} := by
    rintro (_ | j) t
    · convert isOpen_univ
      exact eq_univ_of_forall fun t' => trivial
    · exact hr j t
  let D : ℕ → Type u := fun k => ∀ i : Fin k, Quotient (r' (e i))
  let p : ∀ k, T → D k := fun k t i => Quotient.mk (r' (e i)) t
  let : ∀ k, TopologicalSpace (D k) := fun k => ⊥
  have : ∀ k, DiscreteTopology (D k) := fun k => ⟨rfl⟩
  have hfib : ∀ k t, p k ⁻¹' {p k t} = ⋂ i : Fin k, {t' | r' (e i) t t'} := by
    intro k t
    ext t'
    rw [mem_preimage, mem_singleton_iff, funext_iff, mem_iInter]
    exact forall_congr' fun i => ⟨fun h => Quotient.exact h.symm, fun h => (Quotient.sound h).symm⟩
  refine covDim_eq_zero_iff.1 (covDim_eq_zero_of_partitions p (fun k => ?_) fun t O hO ht => ?_)
  · refine continuous_discrete_rng.2 fun d => isOpen_iff_mem_nhds.2 fun t ht => ?_
    obtain rfl : p k t = d := ht
    rw [hfib]
    exact (isOpen_iInter_of_finite (ι := Fin k) fun i => hr' (e i) t).mem_nhds
      (mem_iInter.2 fun i => (r' (e i)).refl t)
  · obtain ⟨F, hF⟩ := h t O hO ht
    choose n hn using fun j => he (some j)
    refine ⟨F.sup n + 1, fun t' ht' => hF t' fun j hj => ?_⟩
    rw [hfib] at ht'
    have := mem_iInter.1 ht' ⟨n j, Nat.lt_succ_of_le (Finset.le_sup hj)⟩
    have h1 : r' (e (n j)) t t' := this
    rw [hn j] at h1
    exact h1

end Partitions

namespace CutSystem
variable {X : Type u} [TopologicalSpace X] {m : ℕ} (S : CutSystem X m)

/-- For a subspace `A` of `X` with a base of clopen sets the preimage `p⁻¹(A)` has covering
dimension `0`. -/
theorem dimLE_preimage [CompactSpace X] [SecondCountableTopology X] {A : Set X} (hA : ZeroDim A) :
    DimLE (S.p ⁻¹' A) 0 := by
  classical
  obtain ⟨C, hC, hCb⟩ := exists_clopen_seq hA
  let T := ↥(S.p ⁻¹' A)
  let π : T → A := fun t => ⟨S.p t.1, t.2⟩
  have hπ : Continuous π := (S.continuous_p.comp continuous_subtype_val).subtype_mk _
  let r₁ : ℕ → Setoid T := fun j => Setoid.ker fun t => π t ∈ C j
  let r₂ : Fin m × ℕ × ℕ → Setoid T := fun q => Setoid.ker fun t => S.lab t.1 q.1 q.2.1 q.2.2
  let f : ∀ q : Fin m × ℕ × ℕ, T → Option (Lab X q.1) := fun q t =>
    if π t ∈ C q.2.2 ∧ Subtype.val '' C q.2.2 ⊆ S.U q.1 q.2.1 then some (S.lab t.1 q.1 q.2.1)
    else none
  let r₃ : Fin m × ℕ × ℕ → Setoid T := fun q => Setoid.ker (f q)
  let r : ℕ ⊕ (Fin m × ℕ × ℕ) ⊕ (Fin m × ℕ × ℕ) → Setoid T := Sum.elim r₁ (Sum.elim r₂ r₃)
  refine dimLE_zero_of_ctl r ?_ ?_
  · -- the partitions are open
    rintro (j | q | ⟨k, i, j⟩) t
    · by_cases ht : π t ∈ C j
      · convert (hC j).isOpen.preimage hπ using 1
        ext t'
        exact ⟨fun h => (iff_of_eq h).1 ht, fun h => propext (iff_of_true ht h)⟩
      · convert (hC j).compl.isOpen.preimage hπ using 1
        ext t'
        exact ⟨fun h h' => ht ((iff_of_eq h).2 h'), fun h => propext (iff_of_false ht h)⟩
    · have hc : Continuous fun t : T => S.lab t.1 q.1 q.2.1 q.2.2 :=
        (continuous_apply q.2.2).comp ((S.continuous_lab q.1 q.2.1).comp continuous_subtype_val)
      convert (isOpen_discrete {S.lab t.1 q.1 q.2.1 q.2.2}).preimage hc using 1
      ext t'
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · by_cases hj : Subtype.val '' C j ⊆ S.U k i
      · by_cases ht : π t ∈ C j
        · have hU : S.p t.1 ∈ S.U k i := hj ⟨_, ht, rfl⟩
          have h1 := (S.lemma_3 k i (((S.adm t.1 k) i).1 hU) Subset.rfl (S.isOpen_U k i)
            inter_subset_right).isOpen
          convert ((hC j).isOpen.preimage hπ).inter (h1.preimage continuous_subtype_val) using 1
          ext t'
          change f (k, i, j) t = f (k, i, j) t' ↔ _
          simp only [f, ht, hj, and_self, ite_true, and_true]
          constructor
          · intro h
            split_ifs at h with h'
            exact ⟨h', ⟨hj ⟨_, h', rfl⟩, (Option.some.inj h).symm⟩, hj ⟨_, h', rfl⟩⟩
          · rintro ⟨h', ⟨-, h2⟩, -⟩
            have h' : π t' ∈ C j := h'
            simp only [h', ite_true, h2]
        · convert (hC j).compl.isOpen.preimage hπ using 1
          ext t'
          change f (k, i, j) t = f (k, i, j) t' ↔ _
          simp only [f, ht, hj, ite_false, and_true]
          constructor
          · intro h h'
            have h' : π t' ∈ C j := h'
            simp [h'] at h
          · intro h
            have h' : π t' ∉ C j := h
            simp only [h', ite_false]
      · convert isOpen_univ
        refine eq_univ_of_forall fun t' => ?_
        change f (k, i, j) t = f (k, i, j) t'
        simp only [f, hj, and_false, ite_false]
  · -- the partitions determine the topology
    have hp : Ctl r fun t : T => S.p t.1 := by
      intro t O hO ht
      obtain ⟨j, h1, h2⟩ := hCb (π t) (Subtype.val ⁻¹' O) (hO.preimage continuous_subtype_val) ht
      refine ⟨{Sum.inl j}, fun t' h => ?_⟩
      have h3 : (π t ∈ C j) = (π t' ∈ C j) := h _ (Finset.mem_singleton_self _)
      exact h2 ((iff_of_eq h3).1 h1)
    have hlab : ∀ k i l, Ctl r fun t : T => S.lab t.1 k i l := by
      intro k i l t O hO ht
      refine ⟨{Sum.inr (Sum.inl (k, i, l))}, fun t' h => ?_⟩
      have h3 : S.lab t.1 k i l = S.lab t'.1 k i l := h _ (Finset.mem_singleton_self _)
      change S.lab t'.1 k i l ∈ O
      rw [← h3]; exact ht
    have hco : ∀ k i, Ctl r fun t : T => (t.1.1.2 k).2 i := by
      intro k i t O hO ht
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ ht
      obtain ⟨F, hF⟩ := hp t (S.d k i ⁻¹' Metric.ball (S.d k i (S.p t.1)) ε)
        (Metric.isOpen_ball.preimage (S.continuous_d k i)) (Metric.mem_ball_self hε)
      by_cases htU : S.p t.1 ∈ S.U k i
      · obtain ⟨j, h1, h2⟩ := hCb (π t) (Subtype.val ⁻¹' S.U k i)
          ((S.isOpen_U k i).preimage continuous_subtype_val) htU
        have hj : Subtype.val '' C j ⊆ S.U k i := image_subset_iff.2 h2
        refine ⟨insert (Sum.inr (Sum.inr (k, i, j))) F, fun t' h => hb ?_⟩
        have h3 : f (k, i, j) t = f (k, i, j) t' := h _ (Finset.mem_insert_self _ _)
        have hd : dist (S.d k i (S.p t'.1)) (S.d k i (S.p t.1)) < ε :=
          hF t' fun j hj => h j (Finset.mem_insert_of_mem hj)
        have hl : S.lab t'.1 k i = S.lab t.1 k i := by
          simp only [f, h1, hj, and_self, ite_true, and_true] at h3
          split_ifs at h3
          exact (Option.some.inj h3).symm
        rw [Metric.mem_ball]
        dsimp only
        rw [S.coord, S.coord, hl]
        exact ((lp.isometry_single (E := fun _ : Lab X k => ℝ) (p := 2)
          (S.lab t.1 k i)).dist_eq _ _).trans_lt hd
      · refine ⟨F, fun t' h => hb ?_⟩
        have hd : dist (S.d k i (S.p t'.1)) (S.d k i (S.p t.1)) < ε := hF t' h
        rw [Metric.mem_ball]
        dsimp only
        rw [S.coord, S.coord, S.d_eq_zero htU, spine_zero, dist_zero_right, norm_spine]
        rwa [S.d_eq_zero htU, Real.dist_eq, sub_zero] at hd
    have hall : Ctl r fun t : T => t.1.1 := by
      have hk : ∀ k : Fin m, Ctl r fun t : T => t.1.1.2 k := fun k =>
        (Ctl.pi fun i => Ctl.pi fun l => hlab k i l).prodMk (Ctl.pi fun i => hco k i)
      exact hp.prodMk (Ctl.pi hk)
    intro t O hO ht
    have hi : IsInducing fun t : T => t.1.1 := IsInducing.subtypeVal.comp IsInducing.subtypeVal
    obtain ⟨O', hO', rfl⟩ := hi.isOpen_iff.1 hO
    exact hall t O' hO' ht

/-- The upper bound: if `X` is the union of `n + 1` subspaces with a base of clopen sets, then
`dim Y ≤ n`. -/
theorem dimLE_Y [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {n : ℕ}
    (Z : Fin (n + 1) → Set X) (hc : ⋃ j, Z j = univ) (hZ : ∀ j, ZeroDim (Z j)) : DimLE S.Y n := by
  let := TopologicalSpace.metrizableSpaceMetric X
  exact dimLE_of_decomposition (fun j => S.p ⁻¹' Z j) (by rw [← preimage_iUnion, hc]; rfl)
    fun j => S.dimLE_preimage (hZ j)

/-- The lower bound: for the cube `I^(n+1)` the space `Y` does not satisfy `dim Y ≤ n`. -/
theorem not_dimLE_Y {n : ℕ} (S : CutSystem (Cube (n + 1)) m) : ¬ DimLE S.Y n := by
  intro h
  have hpl : ∀ l, Continuous fun y : S.Y => S.p y l := fun l =>
    (continuous_apply l).comp S.continuous_p
  obtain ⟨N, hN, hNe⟩ := h.inessential (fun l => {y | S.p y l = 0}) (fun l => {y | S.p y l = 1})
    (fun l => isClosed_eq (hpl l) continuous_const) (fun l => isClosed_eq (hpl l) continuous_const)
    fun l => disjoint_left.2 fun x h0 h1 => zero_ne_one ((mem_ofPred.1 h0).symm.trans h1)
  choose hNc G H hG hH hGH hAG hBH hNGH using hN
  -- disjoint open sets of `E` that extend `G l` and `H l`
  have hext : ∀ l, ∃ V : Bool → Set S.Amb, (∀ b, IsOpen (V b)) ∧
      (∀ b, Subtype.val '' (cond b (G l) (H l)) ⊆ V b) ∧
        ∀ b c x, x ∈ V b → x ∈ V c → b = c := by
    intro l
    refine exists_disjoint_extension (fun b => cond b (G l) (H l)) ?_ ?_
    · rintro (_ | _); exacts [hH l, hG l]
    · rintro (_ | _) (_ | _) z h1 h2
      exacts [rfl, ((hGH l).le_bot ⟨h2, h1⟩).elim, ((hGH l).le_bot ⟨h1, h2⟩).elim, rfl]
  choose V v1 v2 v3 using hext
  have hq : ∀ l, Continuous fun z : S.Amb => z.1 l := fun l =>
    (continuous_apply l).comp continuous_fst
  let G' : Fin (n + 1) → Set S.Amb := fun l => V l true ∩ {z | z.1 l ≠ 1}
  let H' : Fin (n + 1) → Set S.Amb := fun l => V l false ∩ {z | z.1 l ≠ 0}
  have hG' : ∀ l, IsOpen (G' l) := fun l => (v1 l true).inter (isOpen_ne_fun (hq l) continuous_const)
  have hH' : ∀ l, IsOpen (H' l) := fun l =>
    (v1 l false).inter (isOpen_ne_fun (hq l) continuous_const)
  have hY : S.Y ⊆ ⋃ l, (G' l ∪ H' l) := by
    intro z hz
    by_contra hn
    have : (⟨z, hz⟩ : S.Y) ∈ ⋂ l, N l := mem_iInter.2 fun l => by
      by_contra hl
      have h1 : (⟨z, hz⟩ : S.Y) ∈ G l ∪ H l := hNGH l ▸ hl
      refine hn (mem_iUnion.2 ⟨l, h1.imp (fun h => ⟨v2 l true ⟨_, h, rfl⟩, fun e => ?_⟩)
        fun h => ⟨v2 l false ⟨_, h, rfl⟩, fun e => ?_⟩⟩)
      · exact (hGH l).le_bot ⟨h, hBH l e⟩
      · exact (hGH l).le_bot ⟨hAG l e, h⟩
    rw [hNe] at this
    exact this
  obtain ⟨a, ha⟩ := S.lemma_6 (isOpen_iUnion fun l => (hG' l).union (hH' l)).isGδ hY
  have hs := (S.isEmbedding_s a).continuous
  obtain ⟨x, hx⟩ := faces_essential (G := fun l => (fun x => S.s x a) ⁻¹' G' l)
    (H := fun l => (fun x => S.s x a) ⁻¹' H' l) (fun l => (hG' l).preimage hs)
    (fun l => (hH' l).preimage hs)
    (fun l => disjoint_left.2 fun x h1 h2 => Bool.noConfusion (v3 l true false _ h1.1 h2.1))
    (fun x l hl h => h.2 hl) (fun x l hl h => h.2 hl)
  obtain ⟨l, hl⟩ := mem_iUnion.1 (ha x)
  exact hl.elim (hx l).1 (hx l).2

end CutSystem

end MetricCompletionsInd
