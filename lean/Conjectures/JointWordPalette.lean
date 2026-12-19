import Conjectures.JointWordBlockComparison

/-! For every fixed accuracy a single finite palette and a common
exception bound suffice for all the ranked tests in a finite family. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {I C D V : Type*} [Fintype V] {n : ℕ} [NeZero n]
    {w : Fin n → Bool} {F : Perm V → ℝ} {W : Perm V} {ρ : ℝ} {B : ℕ}

theorem widen_cover (hc : CutCover C w true B ρ ρ F W)
    (e : C ↪ D) {B' : ℕ} (hb : B ≤ B') (hp : 0 ≤ ρ) :
    CutCover D w true B' ρ ρ F W := by
  obtain ⟨d,E,hE,hd,ht,hs⟩ := hc
  refine ⟨e ∘ d,E,hE.trans hb,fun v hv => congrArg e (hd v hv),?_,?_⟩
  · intro z
    by_cases h : ∃ c, e c = z
    · obtain ⟨c,rfl⟩ := h
      exact (fraction_mono fun v hv => e.injective hv).trans (ht c)
    · have hz : (fun v => (e ∘ d) v = z) = fun _ => False :=
        funext fun v => propext ⟨fun hu => h ⟨d v,hu⟩,False.elim⟩
      rw [hz,← mean_event]
      simpa [uniformMean] using hp
  · intro x y u v hx hy hi
    refine hs x y u v (funext fun k => e.injective (congrFun hx k))
      (funext fun k => e.injective (congrFun hy k)) ?_
    change Function.Injective (bothRows (e ∘ (d ∘ x)) (e ∘ (d ∘ y))) at hi
    rw [← bothRows_comp] at hi
    exact hi.of_comp

theorem rank_covers (w : Fin n → Bool) (G : RankTest) :
    FineCovers w true (fun N => rankTest (N := N) G) := by
  intro ρ hρ
  obtain ⟨m,_,hm⟩ := rank_uniform_approx G.continuous (show 0 < ρ / 4 by positivity)
  let H := fun r : Fin m → Fin m → Prop => G (blockRanks r)
  have hH : ∀ r, |H r| ≤ ‖G‖ := fun r => by simpa [H] using G.norm_coe_le_norm (blockRanks r)
  obtain ⟨q,B,hq,he⟩ := sample_covers w true (norm_nonneg _) hH _ (half_pos hρ)
  refine ⟨q,B,hq,?_⟩
  filter_upwards [he,eventually_gt_atTop (0 : ℕ)] with N hN hpos
  intro P
  obtain ⟨d,E,hE,hd,ht,hs⟩ := hN P
  refine ⟨d,E,hE,hd,fun z => (ht z).trans (half_le_self hρ.le),?_⟩
  intro x y u v hx hy hi
  have hu := hs x y u v hx hy hi
  let _ : DecidableEq (Fin N) := fun a b => Classical.propDecidable (a = b)
  rw [cutChange,cutChange,sub_sub_sub_cancel_right] at hu ⊢
  let U := P * switches w true x y n
  let V := P * switches w true u v n
  change |sampleRankTest m G U - sampleRankTest m G V| ≤ _ at hu
  have ha := hm N hpos U
  have hb := hm N hpos V
  change |rankTest G U - rankTest G V| ≤ ρ
  exact abs_sub_le_iff.mpr (by constructor <;>
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hb).1,(abs_le.mp hb).2])

theorem common_cover [Fintype I] (len : I → ℕ) [∀ i, NeZero (len i)]
    (w : ∀ i, Fin (len i) → Bool) (G : I → RankTest) (hp : 0 < ρ) :
    ∃ m B : ℕ, 0 < m ∧ ∀ᶠ N : ℕ in atTop, ∀ i : I, ∀ P : Perm (Fin (N+1)),
      CutCover (Fin m) (w i) true B ρ ρ (atRank (G i) N) P := by
  choose m D _ he using fun i => rank_covers (w i) (G i) ρ hp
  refine ⟨univ.sup m + 1,univ.sup D,Nat.succ_pos _,?_⟩
  have hl : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  filter_upwards [hl.eventually (Filter.eventually_all.mpr he)] with N hN
  intro i P
  have ha : atRank (G i) N = rankTest (G i) := by
    funext W
    rw [atRank,rankTest,blockRanks_eq_rankedCycles]
  rw [ha]
  exact widen_cover (hN i P)
    (Fin.castLEEmb ((Finset.le_sup (f := m) (mem_univ i)).trans (Nat.le_succ _)))
    (Finset.le_sup (mem_univ i)) hp.le


end
end FerayNonpower.Joint
