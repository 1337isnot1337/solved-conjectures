import Conjectures.TenCycleCounts

/-! For a prescribed intermediate point the two incident lines are
unique. A coordinate flip affects at most the points on that line,
and only lines through the endpoints need to be exposed. -/
namespace DukeErdosRodlTenCycles.Sample
open Finset Real CliqueFreePacking.Sharp CliqueFreePacking.Drift
noncomputable section

variable {Λ P : Type} [Fintype Λ] [DecidableEq Λ] [Fintype P] [DecidableEq P]
    {pts : Λ → Finset P} {r D s : ℕ} {p T d : ℝ}

def routes (pts : Λ → Finset P) (a b : P) (ω : Λ → Bool) :=
  Zset (fun i : ↥(selected ω) => pts i.1) a b

omit [DecidableEq Λ] [DecidableEq P] in
lemma route_iff {a b z : P} {ω : Λ → Bool} :
    z ∈ routes pts a b ω ↔ z ≠ a ∧ z ≠ b ∧ ∃ i j, i ≠ j ∧ a ∈ pts i ∧ z ∈ pts i ∧
      z ∈ pts j ∧ b ∈ pts j ∧ ω i = true ∧ ω j = true := by
  rw [routes, mem_Zset]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i, j, hij, ha, hz, hw, hb⟩
    exact ⟨i, j, fun e => hij (Subtype.ext e), ha, hz, hw, hb,
      mem_selected.mp i.property, mem_selected.mp j.property⟩
  rintro ⟨i, j, hij, ha, hz, hw, hb, hi, hj⟩
  exact ⟨⟨i, mem_selected.mpr hi⟩, ⟨j, mem_selected.mpr hj⟩,
    fun e => hij (congrArg Subtype.val e), ha, hz, hw, hb⟩

omit [DecidableEq Λ] [DecidableEq P] in
lemma routes_sub (pts : Λ → Finset P) (a b : P) (ω : Λ → Bool) :
    routes pts a b ω ⊆ Zset pts a b := by
  intro z hz
  obtain ⟨hza, hzb, i, j, hij, ha, hu, hv, hb, -⟩ := route_iff.mp hz
  exact mem_Zset.mpr ⟨hza, hzb, i, j, hij, ha, hu, hv, hb⟩

omit [DecidableEq P] in
lemma route_probability (lh : LineHyp pts r) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {a b z : P} (hz : z ∈ Zset pts a b) :
    Pr p (fun ω => z ∈ routes pts a b ω) ≤ p^2 := by
  obtain ⟨hza, hzb, i, j, hij, ha, hu, hv, hb⟩ := mem_Zset.mp hz
  have inc : ∀ ω, z ∈ routes pts a b ω → ({i, j} : Finset Λ) ⊆ selected ω := by
    intro ω hw
    obtain ⟨-, -, l, m, -, hl, hz', hz'', hm, wl, wm⟩ := route_iff.mp hw
    have el := lh.linear l i z a hza hz' hl hu ha
    have em := lh.linear m j z b hzb hz'' hm hv hb
    subst l m
    intro k hk
    rcases mem_insert.mp hk with hk|hk
    · exact mem_selected.mpr (hk.symm ▸ wl)
    · exact mem_selected.mpr ((mem_singleton.mp hk).symm ▸ wm)
  refine (Pr_mono hp hp' inc).trans_eq ?_
  rw [Pr_all]
  simp [hij]

omit [DecidableEq Λ] in
lemma route_candidates (lh : LineHyp pts r) (a b : P)
    (deg : (univ.filter fun i => a ∈ pts i).card ≤ s) : (Zset pts a b).card ≤ s*r := by
  let U := univ.filter fun i => a ∈ pts i
  have h : Zset pts a b ⊆ U.biUnion pts := by
    intro z hz
    obtain ⟨-, -, i, -, -, ha, hu, -⟩ := mem_Zset.mp hz
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ha⟩, hu⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  simpa [lh.card] using Nat.mul_le_mul_right r deg

lemma route_mean (lh : LineHyp pts r) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (a b : P) (deg : (univ.filter fun i => a ∈ pts i).card ≤ s) :
    mean (groupLaw (coin p)) (fun ω => ((routes pts a b ω).card : ℝ)) ≤
      ((s:ℝ)*r)*p^2 := by
  rw [mean_card p _ _ (routes_sub pts a b)]
  refine (sum_le_sum (fun _ hz => route_probability lh hp hp' hz)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast route_candidates lh a b deg) (sq_nonneg _)

omit [DecidableEq Λ] in
lemma route_changes (lh : LineHyp pts r) (a b : P) :
    Changes (fun i => if a ∈ pts i ∨ b ∈ pts i then (r:ℝ) else 0)
      (fun ω => ((routes pts a b ω).card : ℝ)) := by
  let B (i : Λ) := if a ∈ pts i ∨ b ∈ pts i then pts i else ∅
  have eq : (fun i => if a ∈ pts i ∨ b ∈ pts i then (r:ℝ) else 0) =
      fun i => ((B i).card : ℝ) := by
    ext i
    by_cases h : a ∈ pts i ∨ b ∈ pts i <;> simp only [B, h, lh.card, ↓reduceIte,
      card_empty, Nat.cast_zero]
  rw [eq]
  refine changes_card (X := routes pts a b) B ?_
  intro i ω ω' e z hz
  obtain ⟨hza, hzb, l, m, hlm, hl, hu, hv, hm, wl, wm⟩ := route_iff.mp hz
  by_cases il : l = i
  · subst l
    exact mem_union_right _ (by simpa [B, hl] using hu)
  by_cases im : m = i
  · subst m
    exact mem_union_right _ (by simpa [B, hm] using hv)
  exact mem_union_left _ (route_iff.mpr ⟨hza, hzb, l, m, hlm, hl, hu, hv, hm,
    (e l il).symm.trans wl, (e m im).symm.trans wm⟩)

omit [DecidableEq Λ] [Fintype P] in
lemma route_variance (deg : ∀ a, (univ.filter fun i => a ∈ pts i).card ≤ s) (a b : P) :
    (∑ i, (if a ∈ pts i ∨ b ∈ pts i then (r:ℝ) else 0)^2) ≤ 2*(s:ℝ)*r^2 := by
  classical
  let U (a : P) := univ.filter fun i => a ∈ pts i
  have e : (univ.filter fun i => a ∈ pts i ∨ b ∈ pts i) = U a ∪ U b := by
    ext i
    simp [U]
  have m := (card_union_le (U a) (U b)).trans (add_le_add (deg a) (deg b))
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [← sum_filter, e, sum_const, nsmul_eq_mul, two_mul (s:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast m) (sq_nonneg _)

lemma route_upper (lh : LineHyp pts r) (deg : ∀ a, (univ.filter fun i => a ∈ pts i).card ≤ s)
    (h : Bounds r D s p T d) (a b : P) :
    Pr p (fun ω => (D:ℝ)/r^12 ≤ ((routes pts a b ω).card : ℝ)) ≤ exp (-(r:ℝ)) := by
  refine tail h.pos h.unit (route_changes lh a b) h.size ?_
    ((route_variance deg a b).trans h.var) h.margin ?_
  · intro i
    split
    · exact h.line
    · exact h.size.le
  exact (add_le_add (route_mean lh h.pos h.unit a b (deg a)) le_rfl).trans h.avg

end
end DukeErdosRodlTenCycles.Sample
