import Conjectures.MinimalUpmd.Construct
import Conjectures.MinimalUpmd.Sparse
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Cubes in `X`

Section 6 of the written proof, and Theorem 1 (`exists_minimal_independent`).
-/

namespace MinimalUpmd

open Set Topology Filter
open scoped Pointwise unitInterval ENNReal

variable {Γ : Type*} [Group Γ]

/-! ### Replacing coordinates -/

/-- Replace the real coordinate and the first `n` marker coordinates of `b` by those of `a`. -/
def merge (n : ℕ) (a b : Symbol) : Symbol := (a.1, fun i => if i < n then a.2 i else b.2 i)

open scoped Classical in
/-- The point that arises from `v` if for every `h ∈ J` the coordinates of level `n` at the places of
`hG` are replaced by those of `w h`. -/
noncomputable def splice (n : ℕ) (J G : Set Γ) (w : Γ → Config Γ) (v : Config Γ) : Config Γ :=
  fun g => if h : ∃ a ∈ J, g ∈ a • G then merge n (w h.choose g) (v g) else v g

section Splice

variable {n : ℕ} {J G : Set Γ} {w : Γ → Config Γ} {v : Config Γ}

lemma splice_of_mem (hJ : Packed G J) {h g : Γ} (hh : h ∈ J) (hg : g ∈ h • G) :
    splice n J G w v g = merge n (w h g) (v g) := by
  have H : ∃ a ∈ J, g ∈ a • G := ⟨h, hh, hg⟩
  have : H.choose = h := by
    obtain ⟨d, hd, h1⟩ := H.choose_spec.2
    obtain ⟨d', hd', h2⟩ := hg
    exact hJ _ H.choose_spec.1 h hh d hd d' hd' (h1.trans h2.symm)
  rw [splice, dite_eq_left H, this]

lemma splice_of_notMem {g : Γ} (hg : ∀ h ∈ J, g ∉ h • G) : splice n J G w v g = v g :=
  dite_eq_right fun ⟨h, hh, hg'⟩ => hg h hh hg'

lemma splice_congr {v' : Config Γ} {g : Γ} (h : v g = v' g) :
    splice n J G w v g = splice n J G w v' g := by
  simp only [splice, h]

omit [Group Γ] in
lemma merge_blank {u v : Config Γ} (hu : Blank n u) (hv : Blank n v) (g : Γ) :
    merge n (u g) (v g) = u g := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i < n
  · simp [merge, hi]
  · simp [merge, hi, hu g i (not_lt.1 hi), hv g i (not_lt.1 hi)]

lemma splice_put {k : ℕ} (hk : n ≤ k) (c : Set Γ) :
    splice n J G w (put k v c) = put k (splice n J G w v) c := by
  funext g
  by_cases h : ∃ a ∈ J, g ∈ a • G
  · simp only [splice, dite_eq_left h, put, merge]
    refine Prod.ext rfl (funext fun i => ?_)
    rcases eq_or_ne i k with rfl | hi
    · simp [not_lt.2 hk]
    · simp [Function.update_of_ne hi]
  · simp only [splice, dite_eq_right h, put]

end Splice

/-! ### All levels -/

namespace Tower

variable (T : Tower Γ)

lemma monoW : Monotone fun n => (T.s n).W := monotone_nat_of_le_succ fun n => (T.step n).subW

lemma monoM : Monotone fun n => (T.s n).M := monotone_nat_of_le_succ fun n => (T.step n).subM

lemma monoN : Monotone fun n => (T.s n).N := monotone_nat_of_le_succ fun n => (T.step n).subN

/-- The sets `Gₙ`. -/
def G (n : ℕ) : Set Γ := (T.s n).G (T.F n)

/-- The sets `Λₙ`. -/
def L (n : ℕ) : Set Γ := (T.s n).L (T.F n)

/-- The sets `Vₙ`. -/
def V (n : ℕ) : Set Γ := (T.s n).V (T.F n) (T.S n)

lemma monoG : Monotone T.G := fun _ _ h =>
  mul_subset_mul (mul_subset_mul (T.monoF h) (T.monoM h)) (T.monoN h)

lemma monoL : Monotone T.L := fun _ _ h =>
  mul_subset_mul (T.monoG h) (inv_subset_inv.2 (T.monoW h))

lemma finG (n : ℕ) : (T.G n).Finite := ((T.finF n).mul (T.s n).level.finM).mul (T.s n).level.finN

lemma finL (n : ℕ) : (T.L n).Finite := (T.finG n).mul (T.s n).level.finW.inv

lemma finV (n : ℕ) : (T.V n).Finite := ((((T.step n).params.finS.mul (T.s n).level.finM).mul
  (T.s n).level.finW.inv).mul (T.s n).level.finW).mul (T.finG n).inv

lemma F_subset_G (n : ℕ) : T.F n ⊆ T.G n := fun f hf => by
  have := mul_mem_mul (mul_mem_mul hf (T.s n).level.oneM) (T.s n).level.oneN
  simpa [G, Stage.G] using this

lemma FM_subset_G (n : ℕ) : T.F n * (T.s n).M ⊆ T.G n := fun f hf => by
  have := mul_mem_mul hf (T.s n).level.oneN
  simpa [G, Stage.G] using this

lemma G_subset_L (n : ℕ) : T.G n ⊆ T.L n := fun f hf => by
  have := mul_mem_mul hf (inv_mem_inv.2 (T.s n).level.oneW)
  simpa [L, Stage.L, G] using this

/-- **The claim of Section 6.** Let the sets `hΛₙ`, `h ∈ J`, be disjoint, and let `c k` be legal for
the step from `k` to `k + 1` with `J ∩ c k · Vₖ = ∅` for `k ≥ n`. Then every `Yₖ` contains a point `v`
in which the coordinates of level `n` on the sets `hGₙ` can be replaced independently. -/
theorem exists_splice {n : ℕ} {J : Set Γ} (hJ : Packed (T.L n) J) {u : Config Γ}
    (hu : u ∈ (T.s n).Y) {c : ℕ → Set Γ} (hc : ∀ k, Legal (T.D k) (T.E k) (c k))
    (hJc : ∀ k, n ≤ k → ∀ h ∈ J, h ∉ c k * T.V k) (k : ℕ) (hk : n ≤ k) :
    ∃ v ∈ (T.s k).Y, ∀ w : Γ → Config Γ,
      (∀ h ∈ J, w h ∈ (T.s n).Y ∧ ∀ g ∉ h • T.G n, w h g = u g) →
        splice n J (T.G n) w v ∈ (T.s k).Y := by
  have hJG : Packed (T.G n) J := hJ.mono (T.G_subset_L n)
  induction k, hk using Nat.le_induction with
  | base =>
    have l := (T.s n).level
    refine ⟨u, hu, fun w hw => l.propW.mem_of_local fun g => ?_⟩
    by_cases h : ∃ h ∈ J, ∃ s ∈ (T.s n).W, g * s ∈ h • T.G n
    · obtain ⟨h, hh, s, hs, x, hx, hxs⟩ := h
      refine ⟨w h, (hw h hh).1, fun s' hs' => ?_⟩
      by_cases h' : g * s' ∈ h • T.G n
      · rw [splice_of_mem hJG hh h']
        exact merge_blank (l.blank _ (hw h hh).1) (l.blank _ hu) _
      · rw [(hw h hh).2 _ h']
        refine splice_of_notMem fun a ha ⟨y, hy, hys⟩ => h' ?_
        have : a = h := by
          refine hJ a ha h hh (y * s'⁻¹) (mul_mem_mul hy (inv_mem_inv.2 hs')) (x * s⁻¹)
            (mul_mem_mul hx (inv_mem_inv.2 hs)) ?_
          simp only [smul_eq_mul] at hxs hys
          rw [← mul_assoc, ← mul_assoc, hxs, hys, mul_inv_cancel_right, mul_inv_cancel_right]
        exact this ▸ ⟨y, hy, hys⟩
    · push Not at h
      exact ⟨u, hu, fun s hs => splice_of_notMem fun a ha => h a ha s hs⟩
  | succ k hk ih =>
    obtain ⟨u', hu', ih⟩ := ih
    have l := (T.s k).level
    have st := T.step k
    have p := st.params
    obtain ⟨v, hv, hv1, hv2⟩ := l.exists_write st.memz (p.subSM l.oneN) (legal_iff.1 (hc k)).1 hu'
    refine ⟨put k v (c k), ?_, fun w hw => ?_⟩
    · rw [st.eqY]
      exact ⟨v, hv, c k, hc k, hv1, rfl⟩
    -- the sets `hG` stay away from the windows that meet the new patterns
    have hav : ∀ g, ∀ s₀ ∈ (T.s k).W, g * s₀ ∈ c k * (T.S k * (T.s k).M) → ∀ s ∈ (T.s k).W,
        ∀ h ∈ J, g * s ∉ h • T.G n := by
      rintro g s₀ hs₀ ⟨a, ha, _, ⟨x, hx, m, hm, rfl⟩, he⟩ s hs h hh ⟨y, hy, hys⟩
      refine hJc k hk h hh ⟨a, ha, x * m * s₀⁻¹ * s * y⁻¹, ?_, ?_⟩
      · exact mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul hx hm) (inv_mem_inv.2 hs₀)) hs)
          (inv_mem_inv.2 (T.monoG hk hy))
      · simp only [smul_eq_mul] at he hys ⊢
        rw [show a * (x * m * s₀⁻¹ * s * y⁻¹) = a * (x * m) * s₀⁻¹ * s * y⁻¹ by simp [mul_assoc],
          he, mul_inv_cancel_right, ← hys, mul_inv_cancel_right]
    rw [splice_put hk, st.eqY]
    refine ⟨_, l.propW.mem_of_local fun g => ?_, c k, hc k, fun g hg s hs => ?_, rfl⟩
    · by_cases h : ∃ s₀ ∈ (T.s k).W, g * s₀ ∈ c k * (T.S k * (T.s k).M)
      · obtain ⟨s₀, hs₀, h⟩ := h
        exact ⟨v, hv, fun s hs => splice_of_notMem fun a ha => hav g s₀ hs₀ h s hs a ha⟩
      · push Not at h
        exact ⟨_, ih w hw, fun s hs => splice_congr (hv2 _ (h s hs))⟩
    · rw [splice_of_notMem fun a ha => ?_, hv1 g hg s hs]
      have := hav (g * s) 1 l.oneW ⟨g, hg, s * 1, mul_mem_mul hs l.oneM, by simp⟩ 1 l.oneW a ha
      simpa using this

/-- *One coordinate.* For two points `x⁰, x¹` of `X` and every `h` there is a path in `Xₙ` that moves
only on `hGₙ`, starts with the values of `h x⁰` on `hFₙ` and ends with those of `h x¹`. -/
lemma exists_coordinate_path (n : ℕ) {x₀ x₁ : Γ → I} (h₀ : x₀ ∈ T.X) (h₁ : x₁ ∈ T.X) {u : Config Γ}
    (hu : u ∈ (T.s n).Y) (h : Γ) : ∃ (γ : C(I, Γ → I)) (w : I → Config Γ),
      (∀ t, w t ∈ (T.s n).Y ∧ proj (w t) = γ t ∧ ∀ g ∉ h • T.G n, w t g = u g) ∧
      ∀ f ∈ T.F n, γ 0 (h * f) = x₀ f ∧ γ 1 (h * f) = x₁ f := by
  have l := (T.s n).level
  obtain ⟨y₀, hy₀, rfl⟩ := mem_iInter.1 h₀ n
  obtain ⟨y₁, hy₁, rfl⟩ := mem_iInter.1 h₁ n
  obtain ⟨u₀, hu₀, h1, h2⟩ := l.propM _ (l.propW.shift_mem h hy₀) u hu (h • T.F n)
  obtain ⟨u₁, hu₁, k1, k2⟩ := l.propM _ (l.propW.shift_mem h hy₁) u hu (h • T.F n)
  have hlink := l.propN (h • T.F n * (T.s n).M) u₀ hu₀ u₁ hu₁ fun g hg => (h2 g hg).trans (k2 g hg).symm
  obtain ⟨γ, hγ⟩ := hlink.exists_path
  choose w hw1 hw2 hw3 using hγ
  have hG : h • T.F n * (T.s n).M * (T.s n).N = h • T.G n := by
    simp only [G, Stage.G, smul_mul_assoc]
  rw [hG] at hw3
  refine ⟨γ.toContinuousMap, w, fun t => ⟨hw1 t, hw2 t, fun g hg => (hw3 t g hg).trans (h2 g ?_)⟩,
    fun f hf => ⟨?_, ?_⟩⟩
  · intro hg'
    rw [smul_mul_assoc] at hg'
    exact hg (smul_set_mono (T.FM_subset_G n) hg')
  · have := h1 (h * f) ⟨f, hf, rfl⟩
    simp [proj, this, shift]
  · have := k1 (h * f) ⟨f, hf, rfl⟩
    simp [proj, this, shift]

/-- The free places: every finite `F` contains a subset `J` with `|J| ≥ qₙ|F|/2` that is separated and
is not touched by the markers of suitable legal sets of all later steps. -/
lemma exists_free [Countable Γ] (n : ℕ) (F : Finset Γ) : ∃ J : Finset Γ, J ⊆ F ∧
    (F.card : ℝ) ≤ 2 * (T.L n * (T.L n)⁻¹).ncard * J.card ∧ Packed (T.L n) (J : Set Γ) ∧
    ∃ c : ℕ → Set Γ, (∀ k, Legal (T.D k) (T.E k) (c k)) ∧
      ∀ k, n ≤ k → ∀ h ∈ J, h ∉ c k * T.V k := by
  classical
  have h1L : ∀ k, (1 : Γ) ∈ T.L k := fun k => T.G_subset_L k (T.F_subset_G k (T.oneF k))
  let K : ℕ → ℕ := fun k => (T.L k * (T.L k)⁻¹).ncard
  have hKf : ∀ k, (T.L k * (T.L k)⁻¹).Finite := fun k => (T.finL k).mul (T.finL k).inv
  have hK : ∀ k, 0 < K k := fun k => (ncard_pos (hKf k)).2 ⟨1, 1, h1L k, 1, by simpa using h1L k, by simp⟩
  have hKmono : ∀ k, n ≤ k → K n ≤ K k := fun k hk =>
    ncard_le_ncard (mul_subset_mul (T.monoL hk) (inv_subset_inv.2 (T.monoL hk))) (hKf k)
  obtain ⟨H, hHF, hHp, hHm⟩ := exists_maximal_packed (F : Set Γ) (h1L n)
  have hHf : H.Finite := F.finite_toSet.subset hHF
  -- the size of `H`
  have hHcard : F.card ≤ H.ncard * K n := by
    have hsub : (F : Set Γ) ⊆ (fun p : Γ × Γ => p.1 * p.2) '' (H ×ˢ (T.L n * (T.L n)⁻¹)) := by
      intro f hf
      obtain ⟨h, hh, d, hd, d', hd', he⟩ := hHm f hf
      refine ⟨(h, d' * d⁻¹), ⟨hh, mul_mem_mul hd' (inv_mem_inv.2 hd)⟩, ?_⟩
      simp only
      rw [← mul_assoc, ← he, mul_inv_cancel_right]
    have := (ncard_le_ncard hsub ((hHf.prod (hKf n)).image _)).trans (ncard_image_le (hHf.prod (hKf n)))
    rwa [ncard_coe_finset, ncard_prod] at this
  -- the legal sets
  have hex : ∀ k, ∃ c, Legal (T.D k) (T.E k) c ∧
      ((F : Set Γ) ∩ (c * T.V k)).ncard * (T.D k).ncard ≤ F.card * (T.V k).ncard := by
    intro k
    have p := (T.step k).params
    have l := (T.s k).level
    have h1D := p.oneD l.oneM l.oneN
    obtain ⟨c, hc, h⟩ := exists_sparse_legal (p.finB.mul p.finD) (p.subD₁ h1D) p.subD₁ p.subE'
      F.finite_toSet (T.finV k)
    refine ⟨c, hc, ?_⟩
    have hD : (T.D k).ncard ≠ 0 := ((ncard_pos p.finD).2 ⟨1, h1D⟩).ne'
    rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hD)) (.inl (by simp)),
      ncard_coe_finset] at h
    exact_mod_cast h
  choose c hc hcc using hex
  -- the loss at each step
  have hloss : ∀ k, n ≤ k → 2 ^ (k + 2) * K n * ((F : Set Γ) ∩ (c k * T.V k)).ncard ≤ F.card := by
    intro k hk
    have p := (T.step k).params
    have l := (T.s k).level
    have h1 := (T.step k).large
    have h2 : 2 ^ (k + 2) * (T.V k).ncard * K k ≤ (T.D k).ncard := h1
    have hV : 0 < (T.V k).ncard := by
      refine (ncard_pos (T.finV k)).2 ⟨1, ?_⟩
      have := mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul p.oneS l.oneM)
        (inv_mem_inv.2 l.oneW)) l.oneW) (inv_mem_inv.2 (T.F_subset_G k (T.oneF k)))
      simpa [V, Stage.V, G] using this
    refine Nat.le_of_mul_le_mul_right ?_ hV
    calc 2 ^ (k + 2) * K n * ((F : Set Γ) ∩ (c k * T.V k)).ncard * (T.V k).ncard
        ≤ 2 ^ (k + 2) * K k * ((F : Set Γ) ∩ (c k * T.V k)).ncard * (T.V k).ncard := by
          gcongr; exact hKmono k hk
      _ = ((F : Set Γ) ∩ (c k * T.V k)).ncard * (2 ^ (k + 2) * (T.V k).ncard * K k) := by ring
      _ ≤ ((F : Set Γ) ∩ (c k * T.V k)).ncard * (T.D k).ncard := by gcongr
      _ ≤ _ := hcc k
  let J : Finset Γ := hHf.toFinset.filter fun h => ∀ k, n ≤ k → h ∉ c k * T.V k
  refine ⟨J, fun h hh => ?_, ?_, ?_, c, hc, fun k hk h hh => (Finset.mem_filter.1 hh).2 k hk⟩
  · exact hHF (hHf.mem_toFinset.1 (Finset.mem_filter.1 hh).1)
  · -- only finitely many steps remove points of `H`
    have hbad : ∀ h : Γ, ∃ m, (∃ k, n ≤ k ∧ h ∈ c k * T.V k) → ∃ k, n ≤ k ∧ k < m ∧ h ∈ c k * T.V k := by
      intro h
      by_cases hb : ∃ k, n ≤ k ∧ h ∈ c k * T.V k
      · obtain ⟨k, hk, hh⟩ := hb
        exact ⟨k + 1, fun _ => ⟨k, hk, k.lt_succ_self, hh⟩⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose m hm using hbad
    let R := F.sup m
    have hsub : hHf.toFinset \ J ⊆ (Finset.Ico n R).biUnion fun k =>
        (F.finite_toSet.inter_of_left (c k * T.V k)).toFinset := by
      intro h hh
      simp only [J, Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall, not_not] at hh
      obtain ⟨hH, hb⟩ := hh
      obtain ⟨k, hk, hhk⟩ := hb hH
      obtain ⟨k, hk, hkm, hhk⟩ := hm h ⟨k, hk, hhk⟩
      have hF := hHF (hHf.mem_toFinset.1 hH)
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finite.mem_toFinset]
      exact ⟨k, ⟨hk, hkm.trans_le (Finset.le_sup (f := m) hF)⟩, hF, hhk⟩
    have h1 : (hHf.toFinset.card : ℝ) ≤ J.card + ∑ k ∈ Finset.Ico n R,
        (((F : Set Γ) ∩ (c k * T.V k)).ncard : ℝ) := by
      have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h3 : hHf.toFinset.card ≤ (hHf.toFinset \ J).card + J.card :=
        Finset.card_le_card_sdiff_add_card
      simp only [← ncard_eq_toFinset_card] at h2
      have h4 : hHf.toFinset.card ≤ J.card + ∑ k ∈ Finset.Ico n R,
        ((F : Set Γ) ∩ (c k * T.V k)).ncard := by omega
      exact_mod_cast h4
    have hK0 : (0 : ℝ) < K n := by exact_mod_cast hK n
    have h2 : (K n : ℝ) * ∑ k ∈ Finset.Ico n R, (((F : Set Γ) ∩ (c k * T.V k)).ncard : ℝ) ≤
        F.card * (1 / 2) := by
      calc _ ≤ ∑ k ∈ Finset.Ico n R, (F.card : ℝ) * ((1 / 4) * (1 / 2) ^ k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk => ?_
            have h3 : (2 ^ (k + 2) * K n * ((F : Set Γ) ∩ (c k * T.V k)).ncard : ℝ) ≤ F.card := by
              exact_mod_cast hloss k (Finset.mem_Ico.1 hk).1
            have h4 : (1 / 4 : ℝ) * (1 / 2) ^ k = 1 / 2 ^ (k + 2) := by
              rw [pow_add, one_div_pow]; ring
            rw [h4, mul_one_div, le_div_iff₀ (by positivity)]
            linarith
        _ ≤ ∑ k ∈ Finset.range R, (F.card : ℝ) * ((1 / 4) * (1 / 2) ^ k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
              simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; exact hk.2)
              fun _ _ _ => by positivity
        _ = F.card * ((1 / 4) * ∑ k ∈ Finset.range R, (1 / 2 : ℝ) ^ k) := by
            simp only [Finset.mul_sum]
        _ ≤ F.card * (1 / 2) := by
            gcongr
            have : ∑ k ∈ Finset.range R, (1 / 2 : ℝ) ^ k ≤ 2 := by
              rw [geom_sum_eq (by norm_num)]
              have : (0 : ℝ) < (1 / 2) ^ R := by positivity
              rw [div_le_iff_of_neg (by norm_num)]
              linarith
            linarith
    have h3 : (F.card : ℝ) ≤ hHf.toFinset.card * K n := by
      rw [← ncard_eq_toFinset_card _ hHf]; exact_mod_cast hHcard
    have h4 := mul_le_mul_of_nonneg_right h1 hK0.le
    change (F.card : ℝ) ≤ 2 * K n * J.card
    linarith
  · intro g hg h hh
    exact hHp g (hHf.mem_toFinset.1 (Finset.mem_filter.1 hg).1) h
      (hHf.mem_toFinset.1 (Finset.mem_filter.1 hh).1)

/-- The cubes of Theorem 1 in the set `X` of the construction. -/
theorem exists_cube [Countable Γ] {x₀ x₁ : Γ → I} (h₀ : x₀ ∈ T.X) (h₁ : x₁ ∈ T.X) {O₀ O₁ : Set (Γ → I)}
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (hx₀ : x₀ ∈ O₀) (hx₁ : x₁ ∈ O₁) :
    ∃ q : ℝ, 0 < q ∧ ∀ F : Finset Γ, ∃ J ⊆ F, q * F.card ≤ J.card ∧
      ∃ Φ : (J → I) → Γ → I, Continuous Φ ∧ ∀ t, Φ t ∈ T.X ∧ ∀ h : J,
        (t h = 0 → shift (h : Γ)⁻¹ (Φ t) ∈ O₀) ∧ (t h = 1 → shift (h : Γ)⁻¹ (Φ t) ∈ O₁) := by
  classical
  -- a level that sees the neighbourhoods
  have hnear : ∀ {x : Γ → I} {O : Set (Γ → I)}, IsOpen O → x ∈ O →
      ∃ m, ∀ n, m ≤ n → ∀ y : Γ → I, (∀ f ∈ T.F n, y f = x f) → y ∈ O := by
    intro x O hO hx
    obtain ⟨s, U, hU, hsub⟩ := isOpen_pi_iff.1 hO x hx
    choose m hm using T.coverF
    refine ⟨s.sup m, fun n hn y hy => hsub fun f hf => ?_⟩
    rw [hy f (T.monoF ((Finset.le_sup (f := m) hf).trans hn) (hm f))]
    exact (hU f hf).2
  obtain ⟨m₀, hm₀⟩ := hnear hO₀ hx₀
  obtain ⟨m₁, hm₁⟩ := hnear hO₁ hx₁
  let n := max m₀ m₁
  have hKf : (T.L n * (T.L n)⁻¹).Finite := (T.finL n).mul (T.finL n).inv
  have h1L : (1 : Γ) ∈ T.L n := T.G_subset_L n (T.F_subset_G n (T.oneF n))
  have hK : (0 : ℝ) < (T.L n * (T.L n)⁻¹).ncard := by
    exact_mod_cast (ncard_pos hKf).2 ⟨1, 1, h1L, 1, by simpa using h1L, by simp⟩
  refine ⟨1 / (2 * (T.L n * (T.L n)⁻¹).ncard), by positivity, fun F => ?_⟩
  obtain ⟨J, hJF, hcard, hJp, c, hc, hJc⟩ := T.exists_free n F
  have hJG : Packed (T.G n) (J : Set Γ) := hJp.mono (T.G_subset_L n)
  refine ⟨J, hJF, ?_, ?_⟩
  · rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨u, hu⟩ := (T.s n).level.nonempty
  choose γ w hw hγ using fun h => T.exists_coordinate_path n h₀ h₁ hu h
  choose v hv hvs using fun i : ℕ => T.exists_splice hJp hu hc hJc (n + i) (Nat.le_add_right n i)
  -- a limit point `z` of the values outside the sets `hGₙ`
  obtain ⟨z, -, hz⟩ := isCompact_univ.ultrafilter_le_nhds
    ((Ultrafilter.of (atTop : Filter ℕ)).map fun i => proj (v i)) (by simp)
  have hz' : Tendsto (fun i => proj (v i)) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 z) := hz
  let Φ : (J → I) → Γ → I := fun t g =>
    if h : ∃ a : J, g ∈ (a : Γ) • T.G n then γ h.choose (t h.choose) g else z g
  have hΦ : ∀ t (a : J) g, g ∈ (a : Γ) • T.G n → Φ t g = γ a (t a) g := by
    intro t a g hg
    have H : ∃ a : J, g ∈ (a : Γ) • T.G n := ⟨a, hg⟩
    have : H.choose = a := by
      obtain ⟨d, hd, h1⟩ := H.choose_spec
      obtain ⟨d', hd', h2⟩ := hg
      exact Subtype.ext (hJG _ H.choose.2 a a.2 d hd d' hd' (h1.trans h2.symm))
    simp only [Φ, dite_eq_left H, this]
  have hΦ' : ∀ t g, (∀ a : J, g ∉ (a : Γ) • T.G n) → Φ t g = z g := fun t g hg =>
    dite_eq_right (not_exists.2 hg)
  refine ⟨Φ, continuous_pi fun g => ?_, fun t => ⟨?_, fun h => ⟨fun ht => ?_, fun ht => ?_⟩⟩⟩
  · by_cases H : ∃ a : J, g ∈ (a : Γ) • T.G n
    · obtain ⟨a, ha⟩ := H
      simp only [hΦ _ a g ha]
      exact (continuous_apply g).comp ((γ a).continuous.comp (continuous_apply a))
    · simp only [hΦ' _ g (not_exists.1 H)]
      exact continuous_const
  · -- the limit belongs to `X`
    let W : Γ → Config Γ := fun h => if hh : h ∈ J then w h (t ⟨h, hh⟩) else u
    have hW : ∀ h ∈ (J : Set Γ), W h ∈ (T.s n).Y ∧ ∀ g ∉ h • T.G n, W h g = u g := by
      intro h hh
      have hh' : h ∈ J := hh
      simp only [W, hh', dite_true]
      exact ⟨(hw h _).1, (hw h _).2.2⟩
    have hlim : Tendsto (fun i => proj (splice n J (T.G n) W (v i)))
        (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (Φ t)) := by
      refine tendsto_pi_nhds.2 fun g => ?_
      by_cases H : ∃ a : J, g ∈ (a : Γ) • T.G n
      · obtain ⟨a, ha⟩ := H
        refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
        change Φ t g = (splice n J (T.G n) W (v i) g).1
        rw [hΦ t a g ha, splice_of_mem hJG a.2 ha]
        have h1 : W a = w a (t a) := by simp [W]
        rw [h1, ← (hw a (t a)).2.1]
        rfl
      · rw [hΦ' t g (not_exists.1 H)]
        refine (tendsto_pi_nhds.1 hz' g).congr fun i => ?_
        change (v i g).1 = (splice n J (T.G n) W (v i) g).1
        rw [splice_of_notMem fun a ha hg => H ⟨⟨a, ha⟩, hg⟩]
    refine mem_iInter.2 fun m => (T.isCompact_Xn m).isClosed.mem_of_tendsto hlim ?_
    have h1 : ∀ᶠ i in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), m ≤ i :=
      Ultrafilter.of_le _ (eventually_ge_atTop m)
    filter_upwards [h1] with i hi
    exact T.Xn_antitone (hi.trans (Nat.le_add_left i n)) ⟨_, hvs i W hW, rfl⟩
  · refine hm₀ n (le_max_left _ _) _ fun f hf => ?_
    rw [shift, inv_inv, hΦ t h (h * f) ⟨f, T.F_subset_G n hf, rfl⟩, ht, (hγ h f hf).1]
  · refine hm₁ n (le_max_right _ _) _ fun f hf => ?_
    rw [shift, inv_inv, hΦ t h (h * f) ⟨f, T.F_subset_G n hf, rfl⟩, ht, (hγ h f hf).2]

end Tower

/-- **Theorem 1.** Every countably infinite group `Γ` has a closed invariant set `X ⊆ [0,1]^Γ` with more
than one point on which every orbit is dense, and for any two points `x₀ ≠ x₁` of `X` with open
neighbourhoods `O₀`, `O₁` there is `q > 0` such that every finite `F ⊆ Γ` contains a set `J` with
`|J| ≥ q|F|` and a continuous map `Φ : [0,1]^J → X` with `h⁻¹Φ(t) ∈ O₀` if `t_h = 0` and
`h⁻¹Φ(t) ∈ O₁` if `t_h = 1`. Open sets of `X` are the traces of open sets of `[0,1]^Γ`. -/
theorem exists_minimal_independent (Γ : Type*) [Group Γ] [Countable Γ] [Infinite Γ] :
    ∃ X : Set (Γ → I), IsClosed X ∧ (∀ g : Γ, ∀ x ∈ X, shift g x ∈ X) ∧ X.Nontrivial ∧
      (∀ x ∈ X, X ⊆ closure (range fun g : Γ => shift g x)) ∧
      ∀ x₀ ∈ X, ∀ x₁ ∈ X, x₀ ≠ x₁ → ∀ O₀ O₁ : Set (Γ → I), IsOpen O₀ → IsOpen O₁ →
        x₀ ∈ O₀ → x₁ ∈ O₁ → ∃ q : ℝ, 0 < q ∧ ∀ F : Finset Γ, ∃ J ⊆ F, q * F.card ≤ J.card ∧
          ∃ Φ : (J → I) → Γ → I, Continuous Φ ∧ ∀ t, Φ t ∈ X ∧ ∀ h : J,
            (t h = 0 → shift (h : Γ)⁻¹ (Φ t) ∈ O₀) ∧ (t h = 1 → shift (h : Γ)⁻¹ (Φ t) ∈ O₁) := by
  obtain ⟨T⟩ := nonempty_tower Γ
  exact ⟨T.X, T.isClosed_X, fun g x hx => T.shift_mem_X g hx, T.X_nontrivial,
    fun x hx => T.X_minimal hx, fun x₀ h₀ x₁ h₁ _ O₀ O₁ hO₀ hO₁ hx₀ hx₁ =>
      T.exists_cube h₀ h₁ hO₀ hO₁ hx₀ hx₁⟩

end MinimalUpmd
