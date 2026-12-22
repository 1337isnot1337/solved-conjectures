import Conjectures.TutteGrowth.Seq.Fixed
import Conjectures.TutteGrowth.Seq.Local
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The local limit of the ratio

`Bd` says that the ratio at a root of degree `h` lies between `lo` and `hi` up to an error that
tends to zero as the radius of the tree neighbourhood tends to infinity.  The recursion turns bounds
for the degree `d - 1` into better ones.  Since the fixed point is unique, both bounds meet.
-/

namespace TutteGrowth

open Filter Topology Set

universe u

variable {w c z a A lo hi lo' hi' t : ℝ} {d h k : ℕ}

/-- Bounds for the ratio at a root of degree `h`, uniform in the graph. -/
def Bd (w c z a : ℝ) (d h : ℕ) (lo hi : ℝ) : Prop :=
  ∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (P S : Finset V) (v : V), Nice c d E P S v h L M →
      lo - ε ≤ rho w c E (wt z a P S) v ∧ rho w c E (wt z a P S) v ≤ hi + ε

theorem Bd.weaken (H : Bd.{u} w c z a d h lo hi) (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') :
    Bd.{u} w c z a d h lo' hi' := fun M ε hε => by
  obtain ⟨L₀, H⟩ := H M ε hε
  refine ⟨L₀, fun L hL V _ _ E P S v hN => ?_⟩
  obtain ⟨h₃, h₄⟩ := H L hL V E P S v hN
  constructor <;> linarith

theorem Bd.of_forall (H : ∀ ε : ℝ, 0 < ε → ∃ lo' hi', Bd.{u} w c z a d h lo' hi' ∧
    lo - ε ≤ lo' ∧ hi' ≤ hi + ε) : Bd.{u} w c z a d h lo hi := fun M ε hε => by
  obtain ⟨lo', hi', H, h₁, h₂⟩ := H (ε / 2) (half_pos hε)
  obtain ⟨L₀, H⟩ := H M (ε / 2) (half_pos hε)
  refine ⟨L₀, fun L hL V _ _ E P S v hN => ?_⟩
  obtain ⟨h₃, h₄⟩ := H L hL V E P S v hN
  constructor <;> linarith

theorem eventually_small (q : Par w c z a A) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, z ^ L * A ^ M ≤ ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one q.z_pos.le q.z_lt).mul_const (A ^ M)
  rw [zero_mul] at h
  exact (h.eventually (gt_mem_nhds hε)).mono fun _ h => h.le

theorem eventually_Small (q : Par w c z a A) (M : ℕ) : ∀ᶠ L in atTop, Small c z A L M := by
  have hc : 0 < 2 * (|c| + 1) := by positivity
  filter_upwards [eventually_small q M (one_div_pos.2 hc)] with L hL
  rw [Small]
  calc _ ≤ 2 * (|c| + 1) * (1 / (2 * (|c| + 1))) := mul_le_mul_of_nonneg_left hL hc.le
    _ = 1 := by field_simp

theorem Bd.trivial (q : Par w c z a A) : Bd.{u} w c z a d h 0 1 := fun M ε hε => by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((eventually_small q M hε).and (eventually_Small q M))
  refine ⟨L₀, fun L hL V _ _ E P S v hN => ?_⟩
  obtain ⟨h₁, h₂⟩ := hL₀ L hL
  obtain ⟨h₃, h₄⟩ := hN.rho_mem q h₂
  have := q.z_lt
  constructor <;> linarith

/-- A root without edges. -/
theorem rho_of_deg_zero {V : Type u} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)} {ζ : V → ℝ}
    {v : V} (h : deg E v = 0) (h₀ : W₀ w c ⊥ E ζ v ≠ 0) : rho w c E ζ v = ζ v := by
  have hE : ¬ ∃ x y, s(x, y) ∈ E ∧ (⊥ : Setoid V) v x ∧ ¬ (⊥ : Setoid V) v y := by
    rintro ⟨x, y, he, hx, -⟩
    have hx : v = x := hx
    have : s(x, y) ∈ E.filter (v ∈ ·) :=
      Finset.mem_filter.2 ⟨he, hx ▸ Sym2.mem_mk_left _ _⟩
    rw [Finset.card_eq_zero.1 h] at this
    exact Finset.notMem_empty _ this
  have h₁ : W₁ w c ⊥ E ζ v = ζ v * W₀ w c ⊥ E ζ v := by
    rw [W₁, W₀, ← cs_mul]
    refine cs_congr fun F hF => ?_
    have hv : cls (⊥ : Setoid V) v = {v} := by
      ext x
      rw [mem_cls, Finset.mem_singleton]
      exact eq_comm
    rw [cls_const hE hF, hv, mono, Finset.prod_singleton]
  rw [rho, h₁, mul_div_cancel_right₀ _ h₀]

theorem exists_edge_of_deg {V : Type u} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)} {v : V}
    (h : 0 < deg E v) : ∃ u, s(v, u) ∈ E := by
  obtain ⟨e, he⟩ := Finset.card_pos.1 h
  obtain ⟨he, hv⟩ := Finset.mem_filter.1 he
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
  exact ⟨u, he⟩

/-- **One step of the recursion for the bounds.** -/
theorem Bd.step (q : Par w c z a A) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ 1)
    (H : Bd.{u} w c z a d (d - 1) lo hi) (h : ℕ) :
    Bd.{u} w c z a d h (z * ff w c lo ^ h) (z * ff w c hi ^ h) := by
  have hf₁ := ff_pos q.w_pos q.c_gt hlo (hlh.trans hhi)
  have hf₂ := ff_pos q.w_pos q.c_gt (hlo.trans hlh) hhi
  have hz := q.z_pos
  induction h with
  | zero =>
    intro M ε hε
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (eventually_Small q M)
    refine ⟨L₀, fun L hL V _ _ E P S v hN => ?_⟩
    have h₁ : wt z a P S v = z := by
      rw [wt, ite_eq_right hN.root.1, ite_eq_right hN.root.2]
    rw [rho_of_deg_zero hN.deg_root (hN.pos q (hL₀ L hL)).ne', h₁]
    constructor <;> linarith
  | succ h ih =>
    intro M ε hε
    have e₁ := step_upper (K := w * (1 - 1 / c)) q.w_pos q.c_gt
      (mul_nonneg hz.le (pow_nonneg hf₂.le h)) (hlo.trans hlh) hhi hε
    have e₂ := step_lower (K := w * (1 - 1 / c)) q.w_pos q.c_gt
      (mul_pos hz (pow_pos hf₁ h)) hlo (hlh.trans hhi) hε
    obtain ⟨δ, ⟨h₁, h₂⟩, hδ⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
    have hδ : 0 < δ := hδ
    obtain ⟨L₁, H₁⟩ := ih (M + 1) δ hδ
    obtain ⟨L₂, H₂⟩ := H M δ hδ
    obtain ⟨L₃, H₃⟩ := eventually_atTop.1 (((eventually_small q M hδ).and
      (eventually_Small q (M + 1))).and (eventually_Small q M))
    refine ⟨max L₁ (max L₂ L₃) + 1, fun L hL V _ _ E P S v hN => ?_⟩
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt (Nat.lt_of_succ_le hL))
    have hL' := Nat.le_of_succ_le_succ hL
    have hL₁ : L₁ ≤ L := (le_max_left _ _).trans hL'
    have hL₂ : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL')
    have hL₃ : L₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL')
    obtain ⟨⟨hη, hs⟩, hs'⟩ := H₃ L hL₃
    obtain ⟨u, he⟩ := exists_edge_of_deg (hN.deg_root.symm ▸ Nat.succ_pos h : 0 < deg E v)
    obtain ⟨e, he', -, hr⟩ := hN.rho_edge q hs he
    have hm := hN.mark he
    have hp := hN.pin he
    obtain ⟨x₁, x₂⟩ := H₁ L hL₁ V _ _ _ _ hm
    obtain ⟨y₁, y₂⟩ := H₂ L hL₂ V _ _ _ _ hp
    obtain ⟨y₃, y₄⟩ := hp.rho_mem q hs'
    have hzl := q.z_lt
    have hr' : rho w c E (wt z a P S) v =
        rho w c (E.erase s(v, u)) (wt z a P (insert u S)) v *
          ff w c (rho w c (E.erase s(v, u)) (wt z a (insert v P) S) u) +
        w * (1 - 1 / c) * e / fA w c (rho w c (E.erase s(v, u)) (wt z a (insert v P) S) u) := hr
    rw [hr', pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact ⟨h₂ _ _ _ x₁ y₁ (by linarith) (he'.trans hη),
      h₁ _ _ _ x₂ (by linarith) y₂ (he'.trans hη)⟩

theorem Bd.step_mem (q : Par w c z a A) (hlo : 0 ≤ lo) (hhi : lo ≤ 1) :
    0 ≤ z * ff w c lo ^ h ∧ z * ff w c lo ^ h ≤ 1 := by
  have h₁ := ff_pos q.w_pos q.c_gt hlo hhi
  have h₂ := ff_le_one q.w_pos q.c_gt hlo hhi
  have h₃ := pow_le_one₀ (n := h) h₁.le h₂
  exact ⟨mul_nonneg q.z_pos.le (pow_nonneg h₁.le _),
    (mul_le_mul q.z_lt.le h₃ (pow_nonneg h₁.le _) zero_le_one).trans_eq (one_mul 1)⟩

/-- **The local limit.**  The ratio at a root of degree `h` tends to `z * ff t ^ h`, where `t` is the
fixed point for the weight `z`. -/
theorem local_limit (q : Par w c z a A) (hc1 : c ≤ 1) (hd : 2 ≤ d) (h0 : 0 ≤ t) (h1 : t < 1)
    (hz : zf w c (d - 1) t = z) (h : ℕ) :
    Bd.{u} w c z a d h (z * ff w c t ^ h) (z * ff w c t ^ h) := by
  have hk : 1 ≤ d - 1 := by omega
  have hzt : zf w c (d - 1) t < 1 := hz ▸ q.z_lt
  have hf : ∀ {s}, 0 ≤ s → s ≤ 1 → 0 < ff w c s ^ (d - 1) := fun h₀ h₁ =>
    pow_pos (ff_pos q.w_pos q.c_gt h₀ h₁) _
  refine Bd.step q h0 le_rfl h1.le ?_ h
  have hup : Bd.{u} w c z a d (d - 1) 0 t := by
    set T : Set ℝ := {s | 0 ≤ s ∧ s ≤ 1 ∧ Bd.{u} w c z a d (d - 1) 0 s} with hT
    have hne : T.Nonempty := ⟨1, zero_le_one, le_rfl, Bd.trivial q⟩
    have hbd : BddBelow T := ⟨0, fun s hs => hs.1⟩
    have hs0 : 0 ≤ sInf T := le_csInf hne fun s hs => hs.1
    have hs1 : sInf T ≤ 1 := csInf_le hbd ⟨zero_le_one, le_rfl, Bd.trivial q⟩
    have hB : Bd.{u} w c z a d (d - 1) 0 (sInf T) := Bd.of_forall fun ε hε => by
      obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf T) hε)
      exact ⟨0, s, hs.2.2, by linarith, hlt.le⟩
    have hm := Bd.step_mem (h := d - 1) q hs0 hs1
    have hmem : z * ff w c (sInf T) ^ (d - 1) ∈ T := ⟨hm.1, hm.2,
      (hB.step q le_rfl hs0 hs1 (d - 1)).weaken (Bd.step_mem q le_rfl zero_le_one).1 le_rfl⟩
    have hle : sInf T ≤ z * ff w c (sInf T) ^ (d - 1) := csInf_le hbd hmem
    have hst : sInf T ≤ t := by
      by_contra hlt
      push Not at hlt
      have := lt_zf_of_lt q.w_pos q.c_gt hc1 hk h0 hlt hs1 hzt
      rw [hz, zf, lt_div_iff₀ (hf hs0 hs1)] at this
      linarith
    exact hB.weaken le_rfl hst
  have hlow : Bd.{u} w c z a d (d - 1) t 1 := by
    set T : Set ℝ := {s | 0 ≤ s ∧ s ≤ 1 ∧ Bd.{u} w c z a d (d - 1) s 1} with hT
    have hne : T.Nonempty := ⟨0, le_rfl, zero_le_one, Bd.trivial q⟩
    have hbd : BddAbove T := ⟨1, fun s hs => hs.2.1⟩
    have hs1 : sSup T ≤ 1 := csSup_le hne fun s hs => hs.2.1
    have hs0 : 0 ≤ sSup T := le_csSup hbd ⟨le_rfl, zero_le_one, Bd.trivial q⟩
    have hB : Bd.{u} w c z a d (d - 1) (sSup T) 1 := Bd.of_forall fun ε hε => by
      obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup T) hε)
      exact ⟨s, 1, hs.2.2, hlt.le, by linarith⟩
    have hm := Bd.step_mem (h := d - 1) q hs0 hs1
    have hmem : z * ff w c (sSup T) ^ (d - 1) ∈ T := ⟨hm.1, hm.2,
      (hB.step q hs0 hs1 le_rfl (d - 1)).weaken le_rfl (Bd.step_mem q zero_le_one le_rfl).2⟩
    have hle : z * ff w c (sSup T) ^ (d - 1) ≤ sSup T := le_csSup hbd hmem
    have hst : t ≤ sSup T := by
      by_contra hlt
      push Not at hlt
      have := zf_lt_of_lt q.w_pos q.c_gt hc1 hk hs0 hlt h1 hzt
      rw [hz, zf, div_lt_iff₀ (hf hs0 hs1)] at this
      linarith
    exact hB.weaken hst le_rfl
  intro M ε hε
  obtain ⟨L₁, H₁⟩ := hup M ε hε
  obtain ⟨L₂, H₂⟩ := hlow M ε hε
  exact ⟨max L₁ L₂, fun L hL V _ _ E P S v hN =>
    ⟨(H₂ L ((le_max_right _ _).trans hL) V E P S v hN).1,
      (H₁ L ((le_max_left _ _).trans hL) V E P S v hN).2⟩⟩

end TutteGrowth
