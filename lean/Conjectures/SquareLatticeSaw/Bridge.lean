import Conjectures.SquareLatticeSaw.Growth
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Weak-bridge tests and the finite constant `b_w`

For the cube `Q_m = {0,…,m-1}^d`, vertices `p, q` and a coordinate `i`, `bridges m p q i`
is the set of self-avoiding walks from `p` to `q` inside `Q_m` whose `i`-coordinates
stay in `[p_i, q_i]` (weak bridges; zero span and the one-vertex walk are allowed), and
`bridgePoly m p q i z` is the polynomial `B_{p,q,i}(z) = ∑ z^{|γ|}`.
`zw w` is the largest `z ∈ [0,1]` with `z B_{p,q,i}(z) ≤ 1` for every test in `Q_{2w}`,
and `bw w = 1 / zw w`.
-/

namespace SquareLatticeSaw

open Finset Filter Topology

variable {d : ℕ}

/-! ## Lattice maps -/

/-- Interchange of the coordinates `a` and `i`. -/
def coordSwap (a i : Fin d) : LatticeMap d d where
  toFun x := fun j => x (Equiv.swap a i j)
  inj x y h := by
    funext j
    have := congrFun h (Equiv.swap a i j)
    simpa using this
  adj x y h := by
    obtain ⟨k, hk, hj⟩ := adj_iff.mp h
    refine adj_iff.mpr ⟨Equiv.swap a i k, by simpa using hk, fun j hj' => hj _ ?_⟩
    intro e; apply hj'; rw [← e]; simp

/-- Reflection `x_a ↦ c - x_a` of the coordinate `a`. -/
def reflect (a : Fin d) (c : ℤ) : LatticeMap d d where
  toFun x := Function.update x a (c - x a)
  inj x y h := by
    funext j
    have := congrFun h j
    by_cases hj : j = a
    · subst hj; simp at this; omega
    · simpa [hj] using this
  adj x y h := by
    obtain ⟨k, hk, hj⟩ := adj_iff.mp h
    refine adj_iff.mpr ⟨k, ?_, fun j hj' => ?_⟩
    · by_cases hka : k = a
      · subst hka; simp; omega
      · simp [hka]; exact hk
    · by_cases hja : j = a
      · subst hja; simp [hj _ hj']
      · simp [hja, hj _ hj']

@[simp] theorem reflect_apply_self (a : Fin d) (c : ℤ) (x : Pt d) :
    (reflect a c).toFun x a = c - x a := by simp [reflect]

@[simp] theorem reflect_apply_ne {a j : Fin d} (h : j ≠ a) (c : ℤ) (x : Pt d) :
    (reflect a c).toFun x j = x j := by simp [reflect, h]

theorem reflect_involutive (a : Fin d) (c : ℤ) (x : Pt d) :
    (reflect a c).toFun ((reflect a c).toFun x) = x := by
  funext j; by_cases h : j = a
  · subst h; simp
  · simp [h]

theorem len_map (f : Pt d → Pt d) (γ : List (Pt d)) : len (γ.map f) = len γ := by
  simp [len]

theorem len_reverse (γ : List (Pt d)) : len γ.reverse = len γ := by simp [len]

/-! ## A splitting lemma for lists -/

theorem append_inj_of_pred {α : Type*} (P : α → Prop) {l₁ l₂ l₁' l₂' : List α}
    (h₁ : ∀ x ∈ l₁, P x) (h₁' : ∀ x ∈ l₁', P x) (h₂ : ∀ x ∈ l₂, ¬ P x)
    (h₂' : ∀ x ∈ l₂', ¬ P x) (h : l₁ ++ l₂ = l₁' ++ l₂') : l₁ = l₁' ∧ l₂ = l₂' := by
  induction l₁ generalizing l₁' with
  | nil =>
    cases l₁' with
    | nil => simpa using h
    | cons x t =>
      exfalso
      simp at h
      exact h₂ x (by rw [h]; simp) (h₁' x (by simp))
  | cons x t ih =>
    cases l₁' with
    | nil =>
      exfalso
      simp at h
      exact h₂' x (by rw [← h]; simp) (h₁ x (by simp))
    | cons y t' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := ih (fun z hz => h₁ z (by simp [hz])) (fun z hz => h₁' z (by simp [hz])) h
      exact ⟨by rw [this.1], this.2⟩

/-! ## Tests -/

/-- Weak bridges from `p` to `q` in direction `i` inside the cube `Q_m`. -/
noncomputable def bridges (m : ℕ) (p q : Pt d) (i : Fin d) : Finset (List (Pt d)) := by
  classical
  exact (sawsIn (box 0 m) p).filter fun γ => γ.getLast? = some q ∧ ∀ v ∈ γ, p i ≤ v i ∧ v i ≤ q i

theorem mem_bridges {m : ℕ} {p q : Pt d} {i : Fin d} {γ : List (Pt d)} :
    γ ∈ bridges m p q i ↔ (IsSAW p γ ∧ ∀ v ∈ γ, v ∈ box 0 m) ∧ γ.getLast? = some q ∧
      ∀ v ∈ γ, p i ≤ v i ∧ v i ≤ q i := by
  classical
  simp [bridges, mem_sawsIn]

/-- The bridge polynomial `B_{p,q,i}(z)`. -/
noncomputable def bridgePoly (m : ℕ) (p q : Pt d) (i : Fin d) (z : ℝ) : ℝ :=
  ∑ γ ∈ bridges m p q i, wt z γ

/-- Admissible values of `z`: `z ∈ [0,1]` and `z B_{p,q,i}(z) ≤ 1` for every test in `Q_{2w}`.
(For `p, q` outside the cube or `p_i > q_i` the polynomial vanishes.) -/
def zSet (d w : ℕ) : Set ℝ :=
  {z | 0 ≤ z ∧ z ≤ 1 ∧ ∀ (p q : Pt d) (i : Fin d), z * bridgePoly (2 * w) p q i z ≤ 1}

/-- `z_w`, the largest admissible `z`. -/
noncomputable def zw (d w : ℕ) : ℝ := sSup (zSet d w)

/-- `b_w = 1 / z_w`. -/
noncomputable def bw (d w : ℕ) : ℝ := (zw d w)⁻¹

theorem card_sawsIn_le (S : Finset (Pt d)) (p : Pt d) :
    (sawsIn S p).card ≤ ∑ n ∈ range S.card, (2 * d) ^ n := by
  classical
  unfold sawsIn
  refine card_biUnion_le.trans (sum_le_sum fun n _ => ?_)
  exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (card_allWalks_le _ _))

/-- A crude bound on every bridge polynomial on `[0,1]`. -/
noncomputable def crude (d m : ℕ) : ℝ := ∑ n ∈ range (m ^ d), ((2 * d : ℕ) : ℝ) ^ n

theorem bridgePoly_le_crude {m : ℕ} {p q : Pt d} {i : Fin d} {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    bridgePoly m p q i z ≤ crude d m := by
  classical
  unfold bridgePoly
  calc ∑ γ ∈ bridges m p q i, wt z γ ≤ ∑ _γ ∈ bridges m p q i, (1 : ℝ) :=
        sum_le_sum fun γ _ => pow_le_one₀ h0 h1
    _ ≤ ∑ _γ ∈ sawsIn (box 0 m) p, (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => zero_le_one)
    _ = (sawsIn (box 0 m) p).card := by simp
    _ ≤ crude d m := by
        have := card_sawsIn_le (box 0 m) p
        rw [card_box] at this
        unfold crude
        exact_mod_cast this

theorem crude_nonneg (d m : ℕ) : 0 ≤ crude d m := sum_nonneg fun _ _ => by positivity

theorem bridgePoly_nonneg {m : ℕ} {p q : Pt d} {i : Fin d} {z : ℝ} (h0 : 0 ≤ z) :
    0 ≤ bridgePoly m p q i z := sum_nonneg fun γ _ => wt_nonneg h0 γ

theorem zSet_isClosed (d w : ℕ) : IsClosed (zSet d w) := by
  have : zSet d w = Set.Icc 0 1 ∩ ⋂ (p : Pt d) (q : Pt d) (i : Fin d),
      {z : ℝ | z * bridgePoly (2 * w) p q i z ≤ 1} := by
    ext z; simp [zSet, and_assoc]
  rw [this]
  refine isClosed_Icc.inter (isClosed_iInter fun p => isClosed_iInter fun q =>
    isClosed_iInter fun i => isClosed_le ?_ continuous_const)
  unfold bridgePoly wt
  fun_prop

theorem inv_crude_mem (d w : ℕ) : (crude d (2 * w) + 1)⁻¹ ∈ zSet d w := by
  have hc := crude_nonneg d (2 * w)
  have hpos : 0 < crude d (2 * w) + 1 := by linarith
  refine ⟨by positivity, inv_le_one_of_one_le₀ (by linarith), fun p q i => ?_⟩
  have h := bridgePoly_le_crude (p := p) (q := q) (i := i) (m := 2 * w)
    (inv_nonneg.mpr hpos.le) (inv_le_one_of_one_le₀ (by linarith))
  rw [inv_mul_le_iff₀ hpos]
  linarith

theorem zw_mem (d w : ℕ) : zw d w ∈ zSet d w :=
  (zSet_isClosed d w).csSup_mem ⟨_, inv_crude_mem d w⟩ ⟨1, fun _ hz => hz.2.1⟩

theorem le_zw {z : ℝ} (h : z ∈ zSet d w) : z ≤ zw d w :=
  le_csSup ⟨1, fun _ hz => hz.2.1⟩ h

theorem zw_pos (d w : ℕ) : 0 < zw d w :=
  lt_of_lt_of_le (inv_pos.mpr (by linarith [crude_nonneg d (2 * w)])) (le_zw (inv_crude_mem d w))

theorem zw_le_one (d w : ℕ) : zw d w ≤ 1 := (zw_mem d w).2.1

theorem one_le_bw (d w : ℕ) : 1 ≤ bw d w := one_le_inv₀ (zw_pos d w) |>.mpr (zw_le_one d w)

theorem bw_pos (d w : ℕ) : 0 < bw d w := inv_pos.mpr (zw_pos d w)

/-- `z_w B_{p,q,i}(z_w) ≤ 1`, i.e. `B_{p,q,i}(z_w) ≤ b_w`. -/
theorem zw_mul_bridgePoly_le (p q : Pt d) (i : Fin d) :
    zw d w * bridgePoly (2 * w) p q i (zw d w) ≤ 1 := (zw_mem d w).2.2 p q i

/-! ## Section 1: `b_w ≤ μ_{2w}` -/

section Concat

variable (a : Fin d) (m : ℕ) (P Q : Pt d)

/-- Shift by `k` along the axis `a`. -/
def shiftA (k : ℤ) : LatticeMap d d := translate (Pi.single a k)

/-- The double block `β₁` followed by the reversed reflected copy of `β₂`. -/
def block (β₁ β₂ : List (Pt d)) : List (Pt d) :=
  β₁ ++ (β₂.map (reflect a (2 * Q a + 1)).toFun).reverse

/-- Concatenations of `k` double blocks, each shifted by `2s+2` along the axis. -/
noncomputable def chains (F : Finset (List (Pt d))) : ℕ → Finset (List (Pt d))
  | 0 => {[]}
  | k + 1 => by
    classical
    exact ((F ×ˢ F) ×ˢ chains F k).image fun x =>
      block a Q x.1.1 x.1.2 ++ x.2.map (shiftA a (2 * (Q a - P a) + 2)).toFun

end Concat

/-- Hypotheses on the family of bridges used in the concatenation. -/
structure BridgeFamily (a : Fin d) (m : ℕ) (P Q : Pt d) (F : Finset (List (Pt d))) : Prop where
  saw : ∀ β ∈ F, IsSAW P β
  last : ∀ β ∈ F, β.getLast? = some Q
  range : ∀ β ∈ F, ∀ v ∈ β, P a ≤ v a ∧ v a ≤ Q a
  inTube : ∀ β ∈ F, ∀ v ∈ β, v ∈ tube a m

theorem shiftA_apply_self (a : Fin d) (k : ℤ) (x : Pt d) : (shiftA a k).toFun x a = x a + k := by
  simp [shiftA, translate]

theorem shiftA_apply_ne {a j : Fin d} (h : j ≠ a) (k : ℤ) (x : Pt d) :
    (shiftA a k).toFun x j = x j := by
  simp [shiftA, translate, h]

theorem BridgeFamily.block_props {a : Fin d} {m : ℕ} {P Q : Pt d} {F : Finset (List (Pt d))}
    (hF : BridgeFamily a m P Q F) {β₁ β₂ : List (Pt d)} (h₁ : β₁ ∈ F) (h₂ : β₂ ∈ F) :
    IsSAW P (block a Q β₁ β₂) ∧
      (block a Q β₁ β₂).getLast? = some ((reflect a (2 * Q a + 1)).toFun P) ∧
      (∀ v ∈ block a Q β₁ β₂, P a ≤ v a ∧ v a ≤ 2 * Q a + 1 - P a) ∧
      (∀ v ∈ block a Q β₁ β₂, v ∈ tube a m) ∧
      (block a Q β₁ β₂).length = β₁.length + β₂.length := by
  set ρ := reflect a (2 * Q a + 1)
  have hρ2 : IsSAW (ρ.toFun Q) (β₂.map ρ.toFun).reverse := by
    refine (hF.saw β₂ h₂).map ρ |>.reverse ?_
    obtain ⟨t, ht⟩ := (hF.saw β₂ h₂).eq_cons
    have := hF.last β₂ h₂
    rw [List.getLast?_map, this]; rfl
  refine ⟨?_, ?_, ?_, ?_, by simp [block]⟩
  · refine (hF.saw β₁ h₁).append hρ2 (hF.last β₁ h₁) ?_ ?_
    · refine adj_iff.mpr ⟨a, Or.inl (by simp [ρ]; ring), fun j hj => by simp [ρ, hj]⟩
    · intro x hx hx2
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx2)
      have h1 := (hF.range β₁ h₁ _ hx).2
      have h2 := (hF.range β₂ h₂ u hu).2
      simp at h1; omega
  · unfold block
    obtain ⟨t, ht⟩ := (hF.saw β₂ h₂).eq_cons
    rw [ht]; simp [List.getLast?_append, List.getLast?_reverse]; rfl
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · have := hF.range β₁ h₁ v hv; omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
      have := hF.range β₂ h₂ u hu
      simp; omega
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hF.inTube β₁ h₁ v hv
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
      intro j hj
      have := hF.inTube β₂ h₂ u hu j hj
      simpa [ρ, hj] using this

theorem BridgeFamily.chain_props {a : Fin d} {m : ℕ} {P Q : Pt d} {F : Finset (List (Pt d))}
    (hF : BridgeFamily a m P Q F) (hPQ : P a ≤ Q a) (k : ℕ) :
    ∀ γ ∈ chains a P Q F k, ((k = 0 ∧ γ = []) ∨ (k ≠ 0 ∧ IsSAW P γ)) ∧
      (∀ v ∈ γ, P a ≤ v a ∧ v a < P a + k * (2 * (Q a - P a) + 2)) ∧
      (∀ v ∈ γ, v ∈ tube a m) ∧
      (k ≠ 0 → γ.getLast? = some
        ((shiftA a ((k - 1 : ℤ) * (2 * (Q a - P a) + 2))).toFun
          ((reflect a (2 * Q a + 1)).toFun P))) := by
  classical
  induction k with
  | zero =>
    intro γ hγ
    simp [chains] at hγ; subst hγ; simp
  | succ k ih =>
    intro γ hγ
    simp only [chains, mem_image, mem_product] at hγ
    obtain ⟨⟨⟨β₁, β₂⟩, γ'⟩, ⟨⟨h₁, h₂⟩, hγ'⟩, rfl⟩ := hγ
    obtain ⟨hb1, hb2, hb3, hb4, -⟩ := hF.block_props h₁ h₂
    obtain ⟨hc1, hc2, hc3, hc4⟩ := ih γ' hγ'
    set s := 2 * (Q a - P a) + 2 with hs
    have hσrange : ∀ v ∈ γ'.map (shiftA a s).toFun,
        P a + s ≤ v a ∧ v a < P a + (k + 1 : ℕ) * s := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have := hc2 u hu
      rw [shiftA_apply_self]; push_cast; constructor <;> nlinarith
    refine ⟨Or.inr ⟨by omega, ?_⟩, ?_, ?_, ?_⟩
    · rcases hc1 with ⟨-, rfl⟩ | ⟨-, hc1⟩
      · simpa using hb1
      · refine hb1.append (hc1.map _) hb2 ?_ ?_
        · refine adj_iff.mpr ⟨a, Or.inl ?_, fun j hj => ?_⟩
          · rw [shiftA_apply_self]; simp; omega
          · rw [shiftA_apply_ne hj]; simp [hj]
        · intro x hx hx2
          have := (hb3 x hx).2
          have := (hσrange x hx2).1
          omega
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · have := hb3 v hv; push_cast; constructor <;> nlinarith
      · have := hσrange v hv; constructor <;> omega
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hb4 v hv
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        intro j hj
        rw [shiftA_apply_ne hj]; exact hc3 u hu j hj
    · intro _
      rcases hc1 with ⟨rfl, rfl⟩ | ⟨hk, hc1⟩
      · simp only [List.map_nil, List.append_nil, hb2]
        congr 1; funext j
        by_cases hj : j = a
        · subst hj; simp [shiftA_apply_self]
        · rw [shiftA_apply_ne hj]
      · obtain ⟨t, ht⟩ := hc1.eq_cons
        rw [List.getLast?_append, List.getLast?_map, hc4 hk]
        simp only [Option.map_some, Option.some_or]
        congr 1; funext j
        by_cases hj : j = a
        · subst hj; simp only [shiftA_apply_self]; push_cast; ring
        · simp only [shiftA_apply_ne hj]

theorem BridgeFamily.sum_chains {a : Fin d} {m : ℕ} {P Q : Pt d} {F : Finset (List (Pt d))}
    (hF : BridgeFamily a m P Q F) (hPQ : P a ≤ Q a) (z : ℝ) (k : ℕ) :
    ∑ γ ∈ chains a P Q F k, z ^ γ.length = (z * ∑ β ∈ F, wt z β) ^ (2 * k) := by
  classical
  induction k with
  | zero => simp [chains]
  | succ k ih =>
    simp only [chains]
    set s := 2 * (Q a - P a) + 2 with hs
    rw [sum_image]
    · rw [sum_product, sum_product]
      have hlen : ∀ β ∈ F, β.length = len β + 1 := by
        intro β hβ; have := (hF.saw β hβ).length_pos; unfold len; omega
      have : ∀ β₁ ∈ F, ∀ β₂ ∈ F, ∑ γ ∈ chains a P Q F k,
          z ^ (block a Q β₁ β₂ ++ γ.map (shiftA a s).toFun).length =
          (z * wt z β₁) * (z * wt z β₂) * ∑ γ ∈ chains a P Q F k, z ^ γ.length := by
        intro β₁ h₁ β₂ h₂
        rw [mul_sum]
        refine sum_congr rfl fun γ _ => ?_
        simp only [List.length_append, List.length_map, block, List.length_reverse, wt]
        rw [hlen β₁ h₁, hlen β₂ h₂]; ring
      rw [sum_congr rfl fun β₁ h₁ => sum_congr rfl fun β₂ h₂ => this β₁ h₁ β₂ h₂, ih]
      calc _ = (∑ β₁ ∈ F, z * wt z β₁) * (∑ β₂ ∈ F, z * wt z β₂) *
            (z * ∑ β ∈ F, wt z β) ^ (2 * k) := by
            rw [sum_mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by rw [sum_mul]
        _ = _ := by rw [← mul_sum]; ring
    · rintro ⟨⟨β₁, β₂⟩, γ⟩ hx ⟨⟨β₁', β₂'⟩, γ'⟩ hx' h
      simp only [mem_coe, mem_product] at hx hx'
      simp only at h
      obtain ⟨-, -, hb3, -, -⟩ := hF.block_props hx.1.1 hx.1.2
      obtain ⟨-, -, hb3', -, -⟩ := hF.block_props hx'.1.1 hx'.1.2
      have hc2 := (hF.chain_props hPQ k γ hx.2).2.1
      have hc2' := (hF.chain_props hPQ k γ' hx'.2).2.1
      have key := append_inj_of_pred (fun v : Pt d => v a ≤ 2 * Q a + 1 - P a)
        (fun v hv => (hb3 v hv).2) (fun v hv => (hb3' v hv).2)
        (by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
          have := (hc2 u hu).1; rw [shiftA_apply_self]; omega)
        (by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
          have := (hc2' u hu).1; rw [shiftA_apply_self]; omega) h
      have hγ : γ = γ' := List.map_injective_iff.mpr (shiftA a s).inj key.2
      unfold block at key
      have key2 := append_inj_of_pred (fun v : Pt d => v a ≤ Q a)
        (fun v hv => (hF.range _ hx.1.1 v hv).2) (fun v hv => (hF.range _ hx'.1.1 v hv).2)
        (by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
          have := (hF.range _ hx.1.2 u hu).2; simp; omega)
        (by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
          have := (hF.range _ hx'.1.2 u hu).2; simp; omega) key.1
      have hβ₂ : β₂ = β₂' :=
        List.map_injective_iff.mpr (reflect a (2 * Q a + 1)).inj (List.reverse_injective key2.2)
      rw [key2.1, hβ₂, hγ]

/-- Growth of the tube bounds weighted sums of tube walks from `P`. -/
theorem tube_sum_bounded (a : Fin d) (m : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : z * muTube a m < 1) :
    ∃ C : ℝ, ∀ (P : Pt d), P ∈ tube a m → ∀ G : Finset (List (Pt d)),
      (∀ γ ∈ G, IsSAW P γ ∧ ∀ v ∈ γ, v ∈ tube a m) → ∑ γ ∈ G, wt z γ ≤ C := by
  classical
  -- choose `r` with `μ_m < r < 1/z`
  obtain ⟨r, hr1, hr2⟩ : ∃ r, muTube a m < r ∧ z * r < 1 := by
    by_cases hz' : z = 0
    · exact ⟨muTube a m + 1, by linarith, by simp [hz']⟩
    · have hzpos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz')
      have hinv : 0 < z⁻¹ := inv_pos.mpr hzpos
      have hlt : muTube a m < z⁻¹ := by
        have := mul_lt_mul_of_pos_right hz hinv
        rwa [mul_comm z, mul_assoc, mul_inv_cancel₀ hz', mul_one, one_mul] at this
      refine ⟨(muTube a m + z⁻¹) / 2, by linarith, ?_⟩
      rw [mul_div_assoc', mul_add, mul_inv_cancel₀ hz']
      linarith
  have hr0 : 0 < r := lt_of_le_of_lt (ge_of_tendsto' (tendsto_muTube a m)
    fun n => by positivity) hr1
  have hev : ∀ᶠ n in atTop, (tubeCount a m n : ℝ) * z ^ n ≤ (z * r) ^ n := by
    have := (tendsto_muTube a m).eventually (gt_mem_nhds hr1)
    filter_upwards [this, eventually_ne_atTop 0] with n hn hn0
    have h1 : (tubeCount a m n : ℝ) ≤ r ^ n := by
      have h2 := Real.rpow_le_rpow (by positivity) hn.le (show (0:ℝ) ≤ n by positivity)
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by exact_mod_cast hn0),
        Real.rpow_one, Real.rpow_natCast] at h2
    rw [mul_pow, mul_comm (z ^ n)]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hz0 _)
  have hsum : Summable fun n => (tubeCount a m n : ℝ) * z ^ n := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by positivity) hr2) ?_
    filter_upwards [hev] with n hn
    rw [Real.norm_of_nonneg (by positivity)]; exact hn
  refine ⟨∑' n, (tubeCount a m n : ℝ) * z ^ n, fun P hP G hG => ?_⟩
  -- group by length
  set N := G.sup fun γ => γ.length with hN
  have hsub : ∀ γ ∈ G, γ ∈ (range N).biUnion fun n => sawsR (tube a m) P n := by
    intro γ hγ
    obtain ⟨hs, ht⟩ := hG γ hγ
    have h1 := hs.length_pos
    have h2 : γ.length ≤ N := le_sup (f := fun γ => γ.length) hγ
    refine mem_biUnion.mpr ⟨γ.length - 1, mem_range.mpr (by omega), mem_sawsR.mpr ⟨⟨hs, by omega⟩, ht⟩⟩
  calc ∑ γ ∈ G, wt z γ ≤ ∑ γ ∈ (range N).biUnion fun n => sawsR (tube a m) P n, wt z γ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wt_nonneg hz0 _
    _ = ∑ n ∈ range N, ∑ γ ∈ sawsR (tube a m) P n, wt z γ := by
        rw [sum_biUnion]
        intro n _ n' _ hnn'
        simp only [Function.onFun]
        rw [disjoint_left]
        intro γ h1 h2
        have := (mem_sawsR.mp h1).1.2; have := (mem_sawsR.mp h2).1.2; omega
    _ = ∑ n ∈ range N, (countIn (tube a m) P n : ℝ) * z ^ n := by
        refine sum_congr rfl fun n _ => ?_
        rw [countIn, ← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun γ hγ => ?_
        have := (mem_sawsR.mp hγ).1.2
        simp [wt, len, this]
    _ ≤ ∑ n ∈ range N, (tubeCount a m n : ℝ) * z ^ n := by
        refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz0 _)
        exact_mod_cast countIn_le_tubeCount hP n
    _ ≤ ∑' n, (tubeCount a m n : ℝ) * z ^ n :=
        hsum.sum_le_tsum _ fun n _ => by positivity

/-- The concatenation bound: a family of bridges in the tube has `z ∑ z^{|β|} ≤ 1`
whenever `z < 1/μ_m`. -/
theorem BridgeFamily.weight_le {a : Fin d} {m : ℕ} {P Q : Pt d} {F : Finset (List (Pt d))}
    (hF : BridgeFamily a m P Q F) (hPQ : P a ≤ Q a) (hP : P ∈ tube a m)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z * muTube a m < 1) : z * ∑ β ∈ F, wt z β ≤ 1 := by
  classical
  obtain ⟨C, hC⟩ := tube_sum_bounded a m hz0 hz
  set X := z * ∑ β ∈ F, wt z β
  have hX0 : 0 ≤ X := mul_nonneg hz0 (sum_nonneg fun β _ => wt_nonneg hz0 β)
  by_contra hX
  push Not at hX
  have hbound : ∀ k, X ^ (2 * (k + 1)) ≤ z * C := by
    intro k
    rw [← hF.sum_chains hPQ z (k + 1)]
    have hne : ∀ γ ∈ chains a P Q F (k + 1), IsSAW P γ ∧ ∀ v ∈ γ, v ∈ tube a m := by
      intro γ hγ
      obtain ⟨h1, -, h3, -⟩ := hF.chain_props hPQ (k + 1) γ hγ
      refine ⟨?_, h3⟩
      rcases h1 with ⟨h, -⟩ | ⟨-, h1⟩
      · omega
      · exact h1
    calc ∑ γ ∈ chains a P Q F (k + 1), z ^ γ.length
        = ∑ γ ∈ chains a P Q F (k + 1), z * wt z γ := by
          refine sum_congr rfl fun γ hγ => ?_
          have := (hne γ hγ).1.length_pos
          simp only [wt, len]; rw [← pow_succ']; congr 1; omega
      _ = z * ∑ γ ∈ chains a P Q F (k + 1), wt z γ := by rw [mul_sum]
      _ ≤ z * C := mul_le_mul_of_nonneg_left (hC P hP _ hne) hz0
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (z * C) hX
  have h1 := hbound n
  have h2 : X ^ n ≤ X ^ (2 * (n + 1)) := pow_le_pow_right₀ hX.le (by omega)
  linarith

end SquareLatticeSaw
