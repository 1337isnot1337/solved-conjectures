import Conjectures.PlateauedFourierRank.Assembly
import Conjectures.PlateauedFourierRank.Selector

/-!
# Induction at half the denominator (Section 6 of the proof)
-/


open Module Finset

noncomputable section

open Classical

namespace PlateauedFourierRank

theorem sum_single_ite {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, AddCommGroup (H i)]
    [∀ i, Fintype (H i)] (i : ι) (F : ((j : ι) → H j) → ℤ) :
    ∑ h : (j : ι) → H j, (if h = Pi.single i (h i) then F h else 0) = ∑ s : H i, F (Pi.single i s) := by
  rw [← Finset.sum_filter]
  have : univ.filter (fun h : (j : ι) → H j => h = Pi.single i (h i)) = univ.image (Pi.single i) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hh; exact ⟨h i, hh.symm⟩
    · rintro ⟨s, rfl⟩; simp
  rw [this, Finset.sum_image (fun s _ s' _ h => Pi.single_injective i h)]

theorem functional_prod_decomp {G : Type} [AddCommGroup G] [Module (ZMod 2) G] {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : ι → Type} [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod 2) (H i)]
    (Φ : Dual (ZMod 2) (G × ((i : ι) → H i))) (g : G) (h : (i : ι) → H i) :
    Φ (g, h) = Φ (g, 0) + ∑ i, Φ (0, Pi.single i (h i)) := by
  have e1 : (g, h) = (g, (0 : (i : ι) → H i)) + ((0 : G), h) := by ext <;> simp
  have e2 : ((0 : G), h) = ∑ i, ((0 : G), Pi.single i (h i)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; simp
    · rw [Prod.snd_sum]; exact (Finset.univ_sum_single h).symm
  rw [e1, map_add, e2, map_sum]

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

local notation "V" => Dual (ZMod 2) G

variable {a : G → ℤ} (hspan : Spans a) (hper : HasPeriods a)

/-- Index type of the terminal components. -/
abbrev CI (a : G → ℤ) := {C // C ∈ comps a}

/-- `t_C = dim T_C`. -/
def tC (a : G → ℤ) (i : CI a) : ℕ := finrank (ZMod 2) (T a i.1)

/-- A selector of scale `p_C / 2` for every component. -/
def sel (a : G → ℤ) (q : ℕ) (i : CI a) : Selector (2 ^ (q - tC a i - 1)) :=
  Classical.choice (selector_exists _)

/-- The coefficients of the auxiliary sign `F` of Section 6. -/
def auxc (a : G → ℤ) (q : ℕ) (w : G × ((i : CI a) → (sel a q i).H)) : ℤ :=
  (if w = 0 then (2 : ℤ) ^ (q - 1) else 0)
    - ∑ i, (if w.2 = 0 ∧ w.1 ∈ T a i.1 then (2 : ℤ) ^ (q - tC a i - 1) * lam a (bp i.1) w.1 else 0)
    + ∑ i, (if w.1 ∈ T a i.1 ∧ w.2 = Pi.single i (w.2 i) then lam a (bp i.1) w.1 * (sel a q i).c (w.2 i) else 0)

include hspan hper in
theorem auxc_sign (q : ℕ) (hq : 1 ≤ q) (hsign : IsSign (2 ^ q) a)
    (htq : ∀ C ∈ comps a, finrank (ZMod 2) (T a C) < q) :
    IsSign (2 ^ (q - 1)) (auxc a q) := by
  intro Φ
  set φ : V := Φ ∘ₗ LinearMap.inl (ZMod 2) G _
  set ψ : (i : CI a) → Dual (ZMod 2) (sel a q i).H := fun i =>
    Φ ∘ₗ LinearMap.inr (ZMod 2) G _ ∘ₗ LinearMap.single (ZMod 2) (fun i => (sel a q i).H) i
  have hΦ0 : ∀ g, Φ (g, 0) = φ g := fun g => rfl
  have hΦs : ∀ g i s, Φ (g, Pi.single i s) = φ g + ψ i s := by
    intro g i s
    rw [functional_prod_decomp Φ g (Pi.single i s)]
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
      simp only [ψ, LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coe_single]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, Pi.single_zero]
      have : ((0 : G), (0 : (i : CI a) → (sel a q i).H)) = 0 := rfl
      rw [this, map_zero]
    · simp
  -- the indicator identity for each component
  have hind : ∀ i : CI a, ∑ g ∈ fs (T a i.1), lam a (bp i.1) g * sgn (φ g) =
      if Eset a i.1 (bp i.1) φ then (2 : ℤ) ^ tC a i else 0 := by
    intro i
    have := (mem_comps.mp i.2).indicator hspan hper (bp_mem (mem_comps.mp i.2).nonempty) φ
    rw [this, card_fs_eq_pow]; push_cast; rfl
  have hS1 : ∑ w, (if w = 0 then (2 : ℤ) ^ (q - 1) else 0) * sgn (Φ w) = 2 ^ (q - 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro w _ hw; simp [hw]
    · simp
  have hS2 : ∀ i : CI a, ∑ w, (if w.2 = 0 ∧ w.1 ∈ T a i.1 then (2 : ℤ) ^ (q - tC a i - 1) * lam a (bp i.1) w.1 else 0) * sgn (Φ w) =
      (2 : ℤ) ^ (q - tC a i - 1) * (if Eset a i.1 (bp i.1) φ then (2 : ℤ) ^ tC a i else 0) := by
    intro i
    rw [← hind i, Fintype.sum_prod_type, Finset.mul_sum]
    simp only [fs]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_eq_single 0]
    · by_cases hg : g ∈ T a i.1
      · simp only [hg, and_self, ite_true, hΦ0]; ring
      · simp [hg]
    · intro h _ hh; simp [hh]
    · simp
  have hS3 : ∀ i : CI a, ∑ w, (if w.1 ∈ T a i.1 ∧ w.2 = Pi.single i (w.2 i) then lam a (bp i.1) w.1 * (sel a q i).c (w.2 i) else 0) * sgn (Φ w) =
      (if Eset a i.1 (bp i.1) φ then (2 : ℤ) ^ tC a i else 0) * spec (sel a q i).c (ψ i) := by
    intro i
    rw [← hind i, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [fs]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases hg : g ∈ T a i.1
    · simp only [hg, true_and, ite_true, ite_mul, zero_mul]
      rw [sum_single_ite i (fun h => lam a (bp i.1) g * (sel a q i).c (h i) * sgn (Φ (g, h)))]
      unfold spec
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [hΦs, sgn_add]; simp only [Pi.single_eq_same]; ring
    · simp [hg]
  have hspec : spec (auxc a q) Φ = 2 ^ (q - 1) +
      ∑ i : CI a, (if Eset a i.1 (bp i.1) φ then (2 : ℤ) ^ tC a i else 0) *
        (spec (sel a q i).c (ψ i) - 2 ^ (q - tC a i - 1)) := by
    show ∑ w, auxc a q w * sgn (Φ w) = _
    unfold auxc
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := (univ : Finset (G × ((i : CI a) → (sel a q i).H))))]
    rw [Finset.sum_comm (s := (univ : Finset (G × ((i : CI a) → (sel a q i).H))))]
    simp only [hS1, hS2, hS3]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have : ∀ i : CI a, (if Eset a i.1 (bp i.1) φ then (2 : ℤ) ^ tC a i else 0) * 2 ^ (q - tC a i - 1)
        = 2 ^ (q - tC a i - 1) * (if Eset a i.1 (bp i.1) φ then (2 : ℤ) ^ tC a i else 0) := fun i => mul_comm _ _
    simp only [this]; ring
  rw [hspec]
  have hpow : ∀ i : CI a, (2 : ℤ) ^ tC a i * 2 ^ (q - tC a i - 1) = 2 ^ (q - 1) := by
    intro i
    rw [← pow_add]; congr 1
    have := htq i.1 i.2; unfold tC; omega
  by_cases hex : ∃ i : CI a, Eset a i.1 (bp i.1) φ
  · obtain ⟨i0, hi0⟩ := hex
    rw [Finset.sum_eq_single i0]
    · rw [ite_eq_left hi0]
      rcases (sel a q i0).sign (ψ i0) with h | h <;> rw [h] <;> push_cast
      · left; ring
      · right
        have := hpow i0
        have h2 : (2 : ℤ) ^ q = 2 * 2 ^ (q - 1) := by
          rw [← pow_succ']; congr 1; omega
        linear_combination (-2) * this
    · intro j _ hj
      rw [ite_eq_right]; · ring
      intro hE
      exact Eset_disjoint hspan hper hsign (mem_comps.mp j.2) (mem_comps.mp i0.2)
        (fun h => hj (Subtype.ext h)) hE hi0
    · simp
  · push Not at hex
    left
    rw [Finset.sum_eq_zero (fun i _ => by rw [ite_eq_right (hex i)]; ring), add_zero]
    push_cast; ring

theorem single_ne_zero' {ι : Type} [DecidableEq ι] {H : ι → Type} [∀ i, AddCommGroup (H i)]
    (i : ι) {s : H i} (hs : s ≠ 0) : Pi.single i s ≠ (0 : (j : ι) → H j) := by
  intro h; apply hs; have := congrFun h i; simpa using this

theorem auxc_single (q : ℕ) (i : CI a) {g : G} (hg : g ∈ T a i.1) {s : (sel a q i).H} (hs : s ≠ 0) :
    auxc a q (g, Pi.single i s) = lam a (bp i.1) g * (sel a q i).c s := by
  have hne := single_ne_zero' (H := fun j => (sel a q j).H) i hs
  unfold auxc
  have h1 : ((g, Pi.single i s) : G × ((j : CI a) → (sel a q j).H)) ≠ 0 := by
    intro h; exact hne (congrArg Prod.snd h)
  rw [ite_eq_right h1, zero_sub]
  rw [Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right (fun h => hne h.1)]), neg_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left ⟨hg, by simp⟩]; simp
  · intro j _ hj
    rw [ite_eq_right]
    rintro ⟨_, h⟩
    have := congrFun h i
    simp [Ne.symm hj] at this
    exact hs this
  · simp

include hspan hper in
theorem half_bound (q : ℕ) (hq : 1 ≤ q) (hsign : IsSign (2 ^ q) a)
    (htq : ∀ C ∈ comps a, finrank (ZMod 2) (T a C) < q)
    (IH : ∀ (G' : Type) [AddCommGroup G'] [Module (ZMod 2) G'] [Fintype G'] (a' : G' → ℤ),
      IsSign (2 ^ (q - 1)) a' → ∀ x, affdim a' + (a' x).natAbs ≤ 2 * 2 ^ (q - 1) - 1) :
    finrank (ZMod 2) (Ttot a) + ∑ i : CI a, (2 ^ (q - tC a i) - 1) ≤ 2 ^ q - 1 := by
  set W := G × ((i : CI a) → (sel a q i).H)
  have hF := auxc_sign hspan hper q hq hsign htq
  set S : Submodule (ZMod 2) W := Submodule.span (ZMod 2) (supp (auxc a q) : Set W)
  have hbp : ∀ i : CI a, a (bp i.1) ≠ 0 := fun i =>
    ((mem_comps.mp i.2).supp (bp_mem (mem_comps.mp i.2).nonempty)).1
  have hmem : ∀ (i : CI a) (g : G), g ∈ T a i.1 → ∀ s : (sel a q i).H, (sel a q i).c s ≠ 0 →
      ((g, Pi.single i s) : W) ∈ S := by
    intro i g hg s hs
    have hs0 : s ≠ 0 := fun h => hs (by rw [h]; exact (sel a q i).zero)
    apply Submodule.subset_span
    simp only [Finset.mem_coe, mem_supp]
    rw [auxc_single q i hg hs0]
    have hl := (mem_comps.mp i.2).lam_pm (bp_mem (mem_comps.mp i.2).nonempty) hg
    rcases hl with h | h <;> rw [h] <;> simpa using hs
  have hT : ∀ (i : CI a) (g : G), g ∈ T a i.1 → ((g, 0) : W) ∈ S := by
    intro i g hg
    obtain ⟨s0, hs0⟩ : (supp (sel a q i).c).Nonempty := by
      rw [← Finset.card_pos, (sel a q i).card]; positivity
    rw [mem_supp] at hs0
    have e : ((g, 0) : W) = (g, Pi.single i s0) - (0, Pi.single i s0) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [e]
    exact S.sub_mem (hmem i g hg s0 hs0) (hmem i 0 (T a i.1).zero_mem s0 hs0)
  have hH : ∀ (i : CI a) (s : (sel a q i).H), ((0, Pi.single i s) : W) ∈ S := by
    intro i s
    have hs : s ∈ Submodule.span (ZMod 2) (supp (sel a q i).c : Set _) := by
      rw [(sel a q i).span_top]; trivial
    refine Submodule.span_induction (p := fun s _ => ((0, Pi.single i s) : W) ∈ S) ?_ ?_ ?_ ?_ hs
    · intro x hx
      exact hmem i 0 (T a i.1).zero_mem x (mem_supp.mp hx)
    · simp only [Pi.single_zero]; exact S.zero_mem
    · intro x y _ _ hx hy
      have : ((0, Pi.single i (x + y)) : W) = (0, Pi.single i x) + (0, Pi.single i y) := by
        refine Prod.ext ?_ ?_ <;> simp [Pi.single_add]
      rw [this]; exact S.add_mem hx hy
    · intro c x _ hx
      have : ((0, Pi.single i (c • x)) : W) = c • (0, Pi.single i x) := by
        refine Prod.ext ?_ ?_ <;> simp [Pi.single_smul]
      rw [this]; exact S.smul_mem c hx
  have hTtot : ∀ g ∈ Ttot a, ((g, 0) : W) ∈ S := by
    have : Ttot a ≤ S.comap (LinearMap.inl (ZMod 2) G _) := by
      unfold Ttot
      refine Finset.sup_le (fun C hC => ?_)
      intro g hg
      exact hT ⟨C, hC⟩ g hg
    exact fun g hg => this hg
  -- the injective map
  let Lm : (Ttot a × ((i : CI a) → (sel a q i).H)) →ₗ[ZMod 2] W :=
    LinearMap.prodMap (Ttot a).subtype LinearMap.id
  have hLinj : Function.Injective Lm := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  have hLrange : ∀ x, Lm x ∈ S := by
    intro x
    have e : Lm x = ((x.1 : G), 0) + ∑ i, ((0 : G), Pi.single i (x.2 i)) := by
      refine Prod.ext ?_ ?_
      · show (x.1 : G) = _
        rw [Prod.fst_add, Prod.fst_sum]; simp
      · show x.2 = _
        rw [Prod.snd_add, Prod.snd_sum, zero_add]; exact (Finset.univ_sum_single x.2).symm
    rw [e]
    exact S.add_mem (hTtot _ x.1.2) (S.sum_mem (fun i _ => hH i _))
  let Lr : (Ttot a × ((i : CI a) → (sel a q i).H)) →ₗ[ZMod 2] S := Lm.codRestrict S hLrange
  have hLrinj : Function.Injective Lr := by
    intro x y h; apply hLinj
    have := congrArg Subtype.val h
    exact this
  have hdimle := LinearMap.finrank_le_finrank_of_injective hLrinj
  rw [Module.finrank_prod, Module.finrank_pi_fintype] at hdimle
  have hHdim : ∀ i : CI a, finrank (ZMod 2) (sel a q i).H = 2 ^ (q - tC a i) - 1 := by
    intro i
    rw [(sel a q i).dim]
    have := htq i.1 i.2
    obtain ⟨k, hk⟩ : ∃ k, q - tC a i = k + 1 := ⟨q - tC a i - 1, by unfold tC; omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ, mul_comm]
  simp only [hHdim] at hdimle
  -- induction hypothesis
  have hQ : 0 < 2 ^ (q - 1) := by positivity
  obtain ⟨x0, hx0⟩ := hF.supp_nonempty hQ
  have hih := IH W (auxc a q) hF x0
  have hx0' : (auxc a q x0).natAbs ≠ 0 := by simpa using (mem_supp.mp hx0)
  have hspan_le := finrank_span_le_affdim_add_one (supp (auxc a q) : Set W) ⟨x0, hx0⟩
  have h2q : 2 * 2 ^ (q - 1) = 2 ^ q := by rw [← pow_succ']; congr 1; omega
  unfold affdim at hih
  change finrank (ZMod 2) S ≤ _ at hspan_le
  omega

end PlateauedFourierRank
