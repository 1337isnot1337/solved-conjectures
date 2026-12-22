import Conjectures.TutteGrowth.Stability

/-!
# Finite depth bounds for a root message

The extra quantifier over the mark budget matters here. Staying at the old
root creates one additional mark, while moving across an edge pins that root
and decreases the degree at the new one. For each fixed depth both subproblems
have a uniform radius threshold.
-/

namespace TutteGrowth

open Filter Set Finset

universe u

def Approaches (w c z : ℝ) (d h : ℕ) (l r : ℝ) : Prop :=
  ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ L : ℕ in atTop,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)} {v : V}
      {ζ : V → ℝ} {S : Finset V}, Geometry E v d h L → Marks w c z E ζ S v M L →
      ∃ a ∈ Icc l r, |rho w c ⊥ E ζ v - a| ≤ ε

variable {w c z K l r : ℝ} {d h : ℕ}

theorem Regime.initial (p : Regime w c z K) (d h : ℕ) : Approaches.{u} w c z d h 0 1 := by
  intro M ε hε
  filter_upwards [p.light M, (p.tail_tendsto M).eventually (gt_mem_nhds hε)]
    with L hl he V _ _ E v ζ S _ m
  have ht := m.root_bound p hl
  let x := rho w c ⊥ E ζ v
  have hx : -tailSize z K M L ≤ x := ht.1
  have hy : x ≤ z + tailSize z K M L := ht.2
  rcases le_total x 0 with ha | ha
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    change |x - 0| ≤ ε
    rw [sub_zero, abs_of_nonpos ha]
    linarith
  rcases le_total x 1 with hb | hb
  · exact ⟨x, ⟨ha, hb⟩, by change |x - x| ≤ ε; simpa using hε.le⟩
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    change |x - 1| ≤ ε
    rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith [p.strict]

theorem Regime.product_range (p : Regime w c z K)
    (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : a ∈ Icc (response w c z h l) (response w c z h r))
    (hb : b ∈ Icc l r) :
    a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
    a * rootMap w c b ∈ Icc (response w c z (h + 1) l) (response w c z (h + 1) r) := by
  have hL := response_range p.edge p.lower p.field h hl
  have hR := response_range p.edge p.lower p.field h hr
  have hab : a ∈ Icc (0 : ℝ) 1 := ⟨hL.1.le.trans ha.1, ha.2.trans (hR.2.trans p.strict.le)⟩
  have hbb : b ∈ Icc (0 : ℝ) 1 := ⟨hl.1.trans hb.1, hb.2.trans hr.2⟩
  have hw := p.edge
  have hb' := rootDen_pos hw p.lower hbb
  have hf : 0 ≤ rootMap w c b := le_trans (by positivity) (rootMap_interval hw p.lower hbb).1
  rw [response_succ, response_succ]
  refine ⟨hab, hbb, ?_, ?_⟩
  · exact mul_le_mul ha.1 (rootMap_mono hw p.lower (rootDen_pos hw p.lower hl) hb' hb.1)
      (le_trans (by positivity) (rootMap_interval hw p.lower hl).1) hab.1
  · exact mul_le_mul ha.2 (rootMap_mono hw p.lower hb' (rootDen_pos hw p.lower hr) hb.2)
      hf hR.1.le

private theorem eventually_successor {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P (n + 1)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 hp
  apply eventually_atTop.2
  refine ⟨n + 1, ?_⟩
  rintro (_ | m) hm
  · omega
  exact hn m (by omega)

theorem Regime.grow (p : Regime w c z K) (hl : l ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (child : Approaches.{u} w c z d (d - 1) l r) (h : ℕ) :
    Approaches.{u} w c z d h (response w c z h l) (response w c z h r) := by
  induction h with
  | zero =>
    intro M ε hε
    filter_upwards [p.light M] with L ht V _ _ E v ζ S g m
    refine ⟨z, by simp [response], ?_⟩
    rw [m.isolated p ht g, sub_self, abs_zero]
    exact hε.le
  | succ h ih =>
    intro M ε hε
    obtain ⟨δ, hδ, bound⟩ := p.stable hε
    apply eventually_successor
    have next := tendsto_add_atTop_nat 1
    filter_upwards [next.eventually (p.light M), p.light (M + 1),
      next.eventually (p.step_small M hδ), ih (M + 1) δ hδ, child M δ hδ]
      with L h₀ h₁ he hs hm V _ _ E v ζ S g m
    obtain ⟨u, e⟩ := g.choose
    obtain ⟨a, ha, ha'⟩ := hs (g.stay e) (m.stay g e)
    obtain ⟨b, hb, hb'⟩ := hm (g.move e) (m.move g e)
    obtain ⟨xa, xb, hx⟩ := p.product_range hl hr ha hb
    have hstar := (m.star p h₀).below (below_of_subset (erase_subset s(v, u) E))
    have hd := rootDen_lower p.edge p.lower hstar (m.cover p h₀ e)
    exact ⟨_, hx, bound _ _ _ _ _ xa xb hd ha' hb' ((m.step_error p g h₀ h₁ e).trans he)⟩

theorem Regime.iteration (p : Regime w c z K) (d n : ℕ) :
    Approaches.{u} w c z d (d - 1) (iterateTree w c z (d - 1) 0 n)
      (iterateTree w c z (d - 1) 1 n) := by
  induction n with
  | zero => exact p.initial d (d - 1)
  | succ n ih =>
    have ht {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) := iterateTree_mem p.edge p.lower p.field p.strict.le (d - 1) hx
    exact p.grow (ht ⟨le_rfl, zero_le_one⟩ n) (ht ⟨zero_le_one, le_rfl⟩ n) ih (d - 1)

end TutteGrowth
