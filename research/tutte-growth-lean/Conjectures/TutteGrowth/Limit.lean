import Conjectures.TutteGrowth.Comparison

/-!
# Uniform local limit for signed messages

For a fixed mark budget and error, a single radius works for all finite graphs
and all roots satisfying the local degree, detour and weight conditions. In
particular it works with no marks and a constant field on connected graphs.
-/

namespace TutteGrowth

open Filter Set Topology

universe u

variable {w c z K : ℝ}

noncomputable def treeValue (w c z : ℝ) (d h : ℕ) : ℝ :=
  response w c z h (leastRoot w c z (d - 1))

theorem Regime.tree_bounds (p : Regime w c z K) (d h : ℕ) :
    treeValue w c z d h ∈ Ioc (0 : ℝ) z :=
  response_range p.edge p.lower p.field h
    (leastRoot_spec p.edge p.lower p.field p.strict.le (d - 1)).1

theorem Regime.limit_response (p : Regime w c z K) (d h : ℕ) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : Tendsto (iterateTree w c z (d - 1) a) atTop (𝓝 (leastRoot w c z (d - 1)))) :
    Tendsto (fun n => response w c z h (iterateTree w c z (d - 1) a n)) atTop
      (𝓝 (treeValue w c z d h)) := by
  have hx := (leastRoot_spec p.edge p.lower p.field p.strict.le (d - 1)).1
  have hm : ∀ᶠ n in atTop, iterateTree w c z (d - 1) a n ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall (iterateTree_mem p.edge p.lower p.field p.strict.le (d - 1) ha)
  exact (response_continuous p.edge p.lower z h _ hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, hm⟩)

theorem Regime.local_limit (p : Regime w c z K) (hc : c ≤ 1) (d h M : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)}
      {v : V} {ζ : V → ℝ} {S : Finset V}, Geometry E v d h L → Marks w c z E ζ S v M L →
      0 < W₀ w c ⊥ E ζ v ∧ |rho w c ⊥ E ζ v - treeValue w c z d h| < ε := by
  have hl := p.limit_response d h ⟨le_rfl, zero_le_one⟩
    (lower_converges p.edge p.lower p.field p.strict.le (d - 1))
  have hr := p.limit_response d h ⟨zero_le_one, le_rfl⟩
    (upper_converges p.edge p.lower hc p.field p.strict (d - 1))
  have hp : 0 < ε / 2 := half_pos hε
  obtain ⟨n, hn, hn'⟩ := ((hl.eventually (lt_mem_nhds (sub_lt_self _ hp))).and
    (hr.eventually (gt_mem_nhds (lt_add_of_pos_right _ hp)))).exists
  have hi := p.grow
    (iterateTree_mem p.edge p.lower p.field p.strict.le (d - 1) ⟨le_rfl, zero_le_one⟩ n)
    (iterateTree_mem p.edge p.lower p.field p.strict.le (d - 1) ⟨zero_le_one, le_rfl⟩ n)
    (p.iteration.{u} d n) h M (ε / 2) hp
  filter_upwards [hi, p.light M] with L hL hs V _ _ E v ζ S g m
  obtain ⟨a, ha, he⟩ := hL g m
  refine ⟨(m.valid p hs).1, ?_⟩
  rw [abs_le] at he
  rw [abs_lt]
  constructor
  · linarith only [he.1, hn, ha.1]
  · linarith only [he.2, hn', ha.2]

theorem Regime.ordinary_limit (p : Regime w c z K) (hc : c ≤ 1) (d h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)}
      {v : V}, Geometry E v d h L → (∀ x, join ⊥ E v x) →
      0 < W₀ w c ⊥ E (fun _ => z) v ∧
      |rho w c ⊥ E (fun _ => z) v - treeValue w c z d h| < ε := by
  filter_upwards [p.local_limit.{u} hc d h 0 hε] with L hL V _ _ E v g conn
  apply hL g (S := ∅)
  exact ⟨by simp, by simp, fun _ _ => Or.inr rfl, by simp,
    fun _ _ => ⟨Finset.notMem_empty _, rfl⟩, fun x => Or.inl (conn x)⟩

end TutteGrowth
