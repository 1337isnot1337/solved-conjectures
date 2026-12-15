import Conjectures.JointWordTestLimit

/-! At a positive limiting slot, the old integer length tends to infinity.
The split fraction and residue may therefore be averaged independently
in the limit. An unused fraction at a merger leaves the formula unchanged. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P : Type} {m : ℕ} [NeZero m]

def lastOffset (D : ℕ) (x : ℝ) := ⌊(D : ℝ) * x⌋₊ - 1

theorem offsets_grow {d : ℕ → ℕ} {f : ℕ → ℝ} {x : ℝ}
    (hd : Tendsto d atTop atTop) (hx : 0 < x) (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => lastOffset (d n) (f n)) atTop atTop := by
  have hm := tendsto_nat_floor_atTop.comp
    (Tendsto.atTop_mul_pos hx (tendsto_natCast_atTop_atTop.comp hd) hf)
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hm.eventually (eventually_ge_atTop (k+1))] with n hn
  exact Nat.le_sub_of_add_le hn

variable (e : Option P ≃ P) (p : P × P)
    {F : ℕ → SlotTest P (ZMod m)} {L : SlotTest P (ZMod m)}
    {Z : ℕ → SlotState P (ZMod m)} {z : SlotState P (ZMod m)}

def offsetPlay (D : ℕ) (H : SlotTest P (ZMod m)) (y : SlotState P (ZMod m)) :=
  markedGrid (fun a u => H (play e p y u a)) 0 (lastOffset D (y.1 p.1))

theorem TestLimit.pair (h : TestLimit F L) (hz : Matches Z z)
    (h₁ : 0 < z.1 p.1) (h₂ : 0 < z.1 p.2)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun n => offsetPlay e p (φ n) (F (φ n)) (Z n)) atTop
      (𝓝 (∫ u, afterPlay e p L z u ∂unitUniform)) := by
  let H := fun a u => L (play e p z (min (max u 0) 1) a)
  have he (a : ZMod m) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      H a u = L (play e p z u a) := by
    simp only [H,max_eq_left hu.1,min_eq_left hu.2]
  let q := fun n => lastOffset (φ n) ((Z n).1 p.1)
  have hq : Tendsto q atTop atTop := offsets_grow hφ h₁ (hz.masses p.1)
  have hm := (marked_mesh_limit H (StableTest.split_continuous e p (L := L) (fun hx => h.stable hx) hz.limit h₁ h₂)).comp hq
  have hi : (∫ u, (uniformMean fun a => H a u) ∂unitUniform) =
      ∫ u, afterPlay e p L z u ∂unitUniform := by
    apply integral_congr_ae
    filter_upwards [unit_interval] with u hu
    exact congrArg uniformMean (funext fun a => he a u (Set.Ico_subset_Icc_self hu))
  rw [hi] at hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : ∀ᶠ n in atTop, ∀ a : ZMod m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |F (φ n) (play e p (Z n) u a) - L (play e p z u a)| ≤ ε/2 :=
    Filter.eventually_all.mpr fun a => h.play_close e p hz h₁ h₂ hφ a (half_pos hε)
  filter_upwards [hc,(Metric.tendsto_nhds.mp hm) _ (half_pos hε)] with n hn ht
  have hd : dist (offsetPlay e p (φ n) (F (φ n)) (Z n)) (markedGrid H 0 (q n)) ≤ ε/2 := by
    rw [Real.dist_eq,offsetPlay,markedGrid,markedGrid]
    refine offset_le _ (Nat.succ_pos _) _ _ fun k hk => ?_
    rw [he _ _ (mesh_mem hk.le)]
    exact hn _ _ (mesh_mem hk.le)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hd ht).trans_eq (add_halves ε))

end
end FerayNonpower.Joint
