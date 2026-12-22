import Conjectures.PlateauedFourierRank.HalfDenominator

/-!
# The main inequality in spectral form

`MainStmt q` says: for every finite `𝔽₂`-vector space `G` of frequencies and every
coefficient function `a : G → ℤ` whose spectrum takes only the values `±2^q`,
`affdim (supp a) + |a x| ≤ 2·2^q - 1` for every frequency `x`.
-/


open Module Finset

noncomputable section

open Classical

namespace PlateauedFourierRank

/-- The main theorem at denominator `2^q`, for coefficient functions on an arbitrary finite
`𝔽₂`-vector space. -/
def MainStmt (q : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] (a : G → ℤ),
    IsSign (2 ^ q) a → ∀ x, affdim a + (a x).natAbs ≤ 2 * 2 ^ q - 1

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

local notation "V" => Dual (ZMod 2) G

/-- Quotients of finite spaces are finite. -/
noncomputable scoped instance instFintypeQuot (W : Submodule (ZMod 2) G) : Fintype (G ⧸ W) :=
  Fintype.ofFinite _

theorem affdim_eq_of_spans {a : G → ℤ} (hspan : Spans a) (h0 : a 0 ≠ 0) :
    affdim a = finrank (ZMod 2) G := by
  unfold affdim
  rw [vectorSpan_eq_span_of_zero_mem (by simpa using h0)]
  unfold Spans at hspan; rw [hspan, finrank_top]

theorem fibre_mkQ (x y : G) :
    univ.filter (fun y' => (Submodule.span (ZMod 2) {x}).mkQ y' = (Submodule.span (ZMod 2) {x}).mkQ y)
      = {y, y + x} := by
  ext y'
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Submodule.mkQ_apply,
    Submodule.Quotient.eq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rcases zmod2_cases c with rfl | rfl
    · left; rw [zero_smul] at hc; exact (sub_eq_zero.mp hc.symm)
    · right; rw [one_smul] at hc; rw [eq_sub_iff_add_eq] at hc; rw [← hc, add_comm]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

theorem push_mkQ {x : G} (hx : x ≠ 0) (c : G → ℤ) (y : G) :
    push (Submodule.span (ZMod 2) {x}).mkQ c ((Submodule.span (ZMod 2) {x}).mkQ y) = c y + c (y + x) := by
  unfold push
  rw [fibre_mkQ, Finset.sum_pair]
  intro h
  apply hx
  have := congrArg (fun z => z + y) h
  rw [add_self', add_comm y x, add_assoc, add_self', add_zero] at this
  exact this.symm

/-- The restriction step of Section 2: if some nonzero frequency has no period, restrict to a
hyperplane and use the induction hypothesis in a smaller dimension. -/
theorem restriction_step (q : ℕ) {a : G → ℤ} (hsign : IsSign (2 ^ q) a) (ha0 : 0 ≤ a 0)
    {x : G} (hx : a x ≠ 0) (hx0 : x ≠ 0) (hU : ∀ u ∈ U a x, u = 0)
    (IH : ∀ (G' : Type) [AddCommGroup G'] [Module (ZMod 2) G'] [Fintype G'],
      finrank (ZMod 2) G' < finrank (ZMod 2) G → ∀ a' : G' → ℤ,
      IsSign (2 ^ q) a' → ∀ x, affdim a' + (a' x).natAbs ≤ 2 * 2 ^ q - 1) :
    finrank (ZMod 2) G + (a 0).natAbs ≤ 2 * 2 ^ q - 1 := by
  set W := Submodule.span (ZMod 2) ({x} : Set G)
  obtain ⟨φ1, hφ1⟩ := exists_dual_eq_one hx0
  set φ0 : V := if 0 < a x then 0 else φ1
  have hs : sgn (φ0 x) = Int.sign (a x) := by
    by_cases h : 0 < a x
    · simp only [φ0, ite_eq_left h, LinearMap.zero_apply, sgn_zero, Int.sign_eq_one_of_pos h]
    · have h' : a x < 0 := lt_of_le_of_ne (not_lt.mp h) hx
      simp only [φ0, ite_eq_right h, hφ1, sgn_one, Int.sign_eq_neg_one_of_neg h']
  set c : G → ℤ := fun y => a y * sgn (φ0 y)
  set b := push W.mkQ c
  have hb : IsSign (2 ^ q) b := (hsign.twist φ0).push W.mkQ
  have hbf : ∀ y, b (W.mkQ y) = c y + c (y + x) := push_mkQ hx0 c
  have hcx : ∀ y, c (y + x) = a (y + x) * sgn (φ0 y) * Int.sign (a x) := by
    intro y; simp only [c, map_add, sgn_add, hs]; ring
  have hb0 : b 0 = a 0 + (a x).natAbs := by
    have := hbf 0
    rw [map_zero] at this
    rw [this, hcx, zero_add]
    simp only [c, map_zero, sgn_zero, mul_one]
    rcases lt_trichotomy (a x) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; omega
    · exact absurd h hx
    · rw [Int.sign_eq_one_of_pos h]; omega
  have hbspan : Spans b := by
    by_contra hne
    obtain ⟨ψ, hψ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set u : V := ψ ∘ₗ W.mkQ
    have hu : u ∈ U a x := by
      rw [mem_U]
      refine ⟨?_, fun y hy => ?_⟩
      · show ψ (W.mkQ x) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_span_singleton_self x), map_zero]
      · have hy' : ψ (W.mkQ y) = 1 := hy
        have hby : b (W.mkQ y) = 0 := by
          by_contra hne'
          have := hle (Submodule.subset_span (mem_supp.mpr hne'))
          rw [LinearMap.mem_ker, hy'] at this
          exact one_ne_zero this
        rw [hbf, hcx] at hby
        simp only [c] at hby
        have h1 : sgn (φ0 y) * (a y + a (y + x) * Int.sign (a x)) = 0 := by linear_combination hby
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h (sgn_ne_zero _)
        · unfold eps
          rcases sign_pm hx with h' | h' <;> rw [h'] at h ⊢ <;> linarith
    have hu0 := hU u hu
    apply hψ
    ext z
    have := congrArg (fun f : V => f z) hu0
    simpa [u] using this
  have hfin := Submodule.finrank_quotient_add_finrank W
  rw [finrank_span_singleton hx0] at hfin
  have hb0ne : b 0 ≠ 0 := by rw [hb0]; have := Int.natAbs_pos.mpr hx; omega
  have hih := IH (G ⧸ W) (by omega) b hb 0
  rw [affdim_eq_of_spans hbspan hb0ne, hb0] at hih
  have : (a 0 + ((a x).natAbs : ℤ)).natAbs = (a 0).natAbs + (a x).natAbs := by omega
  rw [this] at hih
  have := Int.natAbs_pos.mpr hx
  omega

/-- The reduced form of the main theorem: the support spans, and the coefficient at `0` is
nonnegative. -/
theorem reduced (q : ℕ) {a : G → ℤ} (hsign : IsSign (2 ^ q) a) (hspan : Spans a) (ha0 : 0 ≤ a 0)
    (IHin : ∀ (G' : Type) [AddCommGroup G'] [Module (ZMod 2) G'] [Fintype G'],
      finrank (ZMod 2) G' < finrank (ZMod 2) G → ∀ a' : G' → ℤ,
      IsSign (2 ^ q) a' → ∀ x, affdim a' + (a' x).natAbs ≤ 2 * 2 ^ q - 1)
    (IHout : 1 ≤ q → MainStmt (q - 1)) :
    finrank (ZMod 2) G + (a 0).natAbs ≤ 2 * 2 ^ q - 1 := by
  have hQ : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  by_cases hper : HasPeriods a
  · by_cases hce : comps a = ∅
    · have hr := rank_bound hspan hper
      rw [Ttot, hce, Finset.sup_empty, finrank_bot, Finset.sum_empty] at hr
      have := hsign.natAbs_le 0
      omega
    · obtain ⟨C0, hC0⟩ := Finset.nonempty_of_ne_empty hce
      have hcon := fun C (hC : C ∈ comps a) => (mem_comps.mp hC).constants hspan hper q hsign
      have hq : 1 ≤ q := by have := (hcon C0 hC0).1; omega
      let cf : Finset G → ℕ := fun C => if hC : C ∈ comps a then Classical.choose (hcon C hC).2 else 0
      have hcf : ∀ C (hC : C ∈ comps a), cf C < 2 ^ (q - finrank (ZMod 2) (T a C)) ∧
          hdim a C + cf C + 1 ≤ 2 * 2 ^ (q - finrank (ZMod 2) (T a C)) ∧
          ∀ φ, Eset a C (bp C) φ → |bpart a C φ| = cf C * 2 ^ finrank (ZMod 2) (T a C) := by
        intro C hC
        simp only [cf, dite_eq_left hC]
        exact Classical.choose_spec (hcon C hC).2
      have hmean := mean_bound hspan hper q hsign cf (fun C hC => (hcf C hC).2.2)
        (fun C hC => (hcon C hC).1.le)
      have hhalf := half_bound hspan hper q hq hsign (fun C hC => (hcon C hC).1) (IHout hq)
      have hrank := rank_bound hspan hper
      -- move everything to sums over `comps a` in `ℤ`
      have hsum : ∑ i : CI a, (2 ^ (q - tC a i) - 1) =
          ∑ C ∈ comps a, (2 ^ (q - finrank (ZMod 2) (T a C)) - 1) :=
        Finset.sum_coe_sort (comps a) (fun C => 2 ^ (q - finrank (ZMod 2) (T a C)) - 1)
      rw [hsum] at hhalf
      have hhalfZ : (finrank (ZMod 2) (Ttot a) : ℤ) +
          ∑ C ∈ comps a, ((2 : ℤ) ^ (q - finrank (ZMod 2) (T a C)) - 1) ≤ 2 ^ q - 1 := by
        have h := (Nat.cast_le (α := ℤ)).mpr hhalf
        push_cast [Nat.cast_sub hQ] at h
        have e : ∀ C ∈ comps a, (((2 ^ (q - finrank (ZMod 2) (T a C)) - 1 : ℕ)) : ℤ) =
            (2 : ℤ) ^ (q - finrank (ZMod 2) (T a C)) - 1 := by
          intro C _; push_cast [Nat.cast_sub Nat.one_le_two_pow]; ring
        rw [Finset.sum_congr rfl e] at h
        exact h
      have hrankZ : (finrank (ZMod 2) G : ℤ) ≤ finrank (ZMod 2) (Ttot a) + ∑ C ∈ comps a, (hdim a C : ℤ) := by
        exact_mod_cast hrank
      have hdimZ : ∑ C ∈ comps a, (hdim a C : ℤ) ≤
          ∑ C ∈ comps a, (((2 : ℤ) ^ (q - finrank (ZMod 2) (T a C)) - cf C) +
            ((2 : ℤ) ^ (q - finrank (ZMod 2) (T a C)) - 1)) := by
        refine Finset.sum_le_sum (fun C hC => ?_)
        have h := (hcf C hC).2.1
        have h' : ((hdim a C + cf C + 1 : ℕ) : ℤ) ≤ ((2 * 2 ^ (q - finrank (ZMod 2) (T a C)) : ℕ) : ℤ) :=
          by exact_mod_cast h
        push_cast at h'
        linarith
      rw [Finset.sum_add_distrib] at hdimZ
      have hfinal : (finrank (ZMod 2) G : ℤ) + a 0 ≤ 2 * 2 ^ q - 1 := by linarith
      have hQZ : ((2 * 2 ^ q - 1 : ℕ) : ℤ) = 2 * 2 ^ q - 1 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * 2 ^ q)]; ring
      have : ((finrank (ZMod 2) G + (a 0).natAbs : ℕ) : ℤ) ≤ ((2 * 2 ^ q - 1 : ℕ) : ℤ) := by
        rw [hQZ]; push_cast; rw [abs_of_nonneg ha0]; exact hfinal
      exact_mod_cast this
  · simp only [HasPeriods, not_forall, not_exists, not_and, exists_prop] at hper
    obtain ⟨x, hx, hx0, hU⟩ := hper
    exact restriction_step q hsign ha0 hx hx0 (fun u hu => by_contra (hU u hu)) IHin

/-- **Main theorem (spectral form).** -/
theorem mainStmt (q : ℕ) : MainStmt q := by
  induction q using Nat.strong_induction_on with
  | _ q IHq =>
  have IHout : 1 ≤ q → MainStmt (q - 1) := fun hq => IHq (q - 1) (by omega)
  suffices H : ∀ n, ∀ (G : Type) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G],
      finrank (ZMod 2) G = n → ∀ a : G → ℤ, IsSign (2 ^ q) a → ∀ x, affdim a + (a x).natAbs ≤ 2 * 2 ^ q - 1 by
    intro G _ _ _ a h x; exact H _ G rfl a h x
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IHn =>
  intro G _ _ _ hn a hsign x
  obtain ⟨xs, _, hmax⟩ := Finset.exists_max_image univ (fun y => (a y).natAbs) univ_nonempty
  obtain ⟨y0, hy0⟩ := hsign.supp_nonempty (by positivity)
  have hxs0 : a xs ≠ 0 := by
    have h1 := hmax y0 (mem_univ _)
    have h2 := Int.natAbs_pos.mpr (mem_supp.mp hy0)
    intro h; rw [h] at h1; simp at h1; omega
  set s := Int.sign (a xs)
  have hs : s = 1 ∨ s = -1 := sign_pm hxs0
  set a' : G → ℤ := fun y => s * a (y + xs)
  have hsign' : IsSign (2 ^ q) a' := (hsign.translate xs).smul_sign s hs
  have ha'0 : a' 0 = (a xs).natAbs := by
    simp only [a', zero_add, s]
    rcases lt_trichotomy (a xs) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; omega
    · exact absurd h hxs0
    · rw [Int.sign_eq_one_of_pos h]; omega
  have haff : affdim a' = affdim a := by
    rw [show affdim a' = affdim (fun y => s * (fun y => a (y + xs)) y) from rfl,
      affdim_smul_sign _ s (by rcases hs with h | h <;> rw [h] <;> norm_num), affdim_translate]
  set Wsp := Submodule.span (ZMod 2) (supp a' : Set G)
  have ha'0ne : a' 0 ≠ 0 := by rw [ha'0]; have := Int.natAbs_pos.mpr hxs0; omega
  have hWsp : affdim a' = finrank (ZMod 2) Wsp := by
    unfold affdim; rw [vectorSpan_eq_span_of_zero_mem (by simpa using ha'0ne)]
  set b := restr Wsp a'
  have hbsign : IsSign (2 ^ q) b :=
    hsign'.restr Wsp (fun y hy => Submodule.subset_span (mem_supp.mpr hy))
  have himg : (Wsp.subtype '' (supp b : Set Wsp)) = (supp a' : Set G) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, mem_supp, b, restr, Submodule.coe_subtype]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hy; exact ⟨⟨y, Submodule.subset_span (mem_supp.mpr hy)⟩, hy, rfl⟩
  have hbspan : Spans b := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_span, himg]
  have hb0 : b 0 = a' 0 := rfl
  have hWle : finrank (ZMod 2) Wsp ≤ n := hn ▸ Submodule.finrank_le Wsp
  have hred := reduced q hbsign hbspan (by rw [hb0, ha'0]; positivity)
    (fun G' _ _ _ hG' a'' h'' x'' => IHn _ (by omega) G' rfl a'' h'' x'') IHout
  rw [hb0, ha'0, Int.natAbs_natCast] at hred
  have := hmax x (mem_univ _)
  omega

end PlateauedFourierRank
