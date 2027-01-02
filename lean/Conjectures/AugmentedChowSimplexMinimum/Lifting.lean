import Conjectures.AugmentedChowSimplexMinimum.Subfacet
import Conjectures.AugmentedChowSimplexMinimum.Gamma

/-!
# Ehrenborg's lifting theorem

The statement (b) in the proof of Theorem 3.1 of R. Ehrenborg, *Lifting inequalities for polytopes*, and Theorem 3.1
itself. The proof is by induction on the dimension and uses the step of a line shelling. The statement is applied
to the star of a vertex, which gives the second part of Lemma 6.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial Finset W Module

set_option linter.unusedSectionVars false

/-! ### The pairing of products -/

lemma pair_smul (a : ℝ) (H φ : CD) : pair H (a • φ) = a * pair H φ := map_smul _ _ _

lemma pair_ext {f g : CD → CD → ℝ} (hf : ∀ H φ ψ, f H (φ + ψ) = f H φ + f H ψ) (hf' : ∀ a H φ, f H (a • φ) = a * f H φ)
    (hg : ∀ H φ ψ, g H (φ + ψ) = g H φ + g H ψ) (hg' : ∀ a H φ, g H (a • φ) = a * g H φ)
    (kf : ∀ H K φ, f (H + K) φ = f H φ + f K φ) (kf' : ∀ a H φ, f (a • H) φ = a * f H φ)
    (kg : ∀ H K φ, g (H + K) φ = g H φ + g K φ) (kg' : ∀ a H φ, g (a • H) φ = a * g H φ)
    (h : ∀ u v, f (mon u) (mon v) = g (mon u) (mon v)) (H φ : CD) : f H φ = g H φ := by
  refine CD.induction (P := fun H => f H φ = g H φ) H (fun u => ?_) (fun H K h1 h2 => by rw [kf, kg, h1, h2])
    fun a H h => by rw [kf', kg', h]
  exact CD.induction (P := fun φ => f (mon u) φ = g (mon u) φ) φ (h u) (fun φ ψ h1 h2 => by rw [hf, hg, h1, h2])
    fun a φ h => by rw [hf', hg', h]

lemma pair_cc (H φ : CD) : pair (H * lc) (φ * lc) = pair H φ :=
  pair_ext (f := fun H φ => pair (H * lc) (φ * lc)) (g := pair) (fun _ _ _ => by rw [add_mul, pair_add])
    (fun _ _ _ => by rw [smul_mul_assoc, pair_smul]) pair_add (fun _ _ _ => pair_smul _ _ _)
    (fun _ _ _ => by rw [add_mul, pair_add_left]) (fun _ _ _ => by rw [smul_mul_assoc, pair_smul_left]) pair_add_left
    (fun _ _ _ => pair_smul_left _ _ _)
    (fun u v => by rw [← mon_c, ← mon_c, pair_mon, pair_mon, coeff_mon, coeff_mon]; simp) H φ

lemma pair_dd (H φ : CD) : pair (H * ld) (φ * ld) = pair H φ :=
  pair_ext (f := fun H φ => pair (H * ld) (φ * ld)) (g := pair) (fun _ _ _ => by rw [add_mul, pair_add])
    (fun _ _ _ => by rw [smul_mul_assoc, pair_smul]) pair_add (fun _ _ _ => pair_smul _ _ _)
    (fun _ _ _ => by rw [add_mul, pair_add_left]) (fun _ _ _ => by rw [smul_mul_assoc, pair_smul_left]) pair_add_left
    (fun _ _ _ => pair_smul_left _ _ _)
    (fun u v => by rw [← mon_d, ← mon_d, pair_mon, pair_mon, coeff_mon, coeff_mon]; simp) H φ

lemma pair_cd (H φ : CD) : pair (H * lc) (φ * ld) = 0 :=
  pair_ext (f := fun H φ => pair (H * lc) (φ * ld)) (g := fun _ _ => 0) (fun _ _ _ => by rw [add_mul, pair_add])
    (fun _ _ _ => by rw [smul_mul_assoc, pair_smul]) (by simp) (by simp)
    (fun _ _ _ => by rw [add_mul, pair_add_left]) (fun _ _ _ => by rw [smul_mul_assoc, pair_smul_left]) (by simp) (by simp)
    (fun u v => by rw [← mon_c, ← mon_d, pair_mon, coeff_mon]; simp) H φ

lemma pair_dc (H φ : CD) : pair (H * ld) (φ * lc) = 0 :=
  pair_ext (f := fun H φ => pair (H * ld) (φ * lc)) (g := fun _ _ => 0) (fun _ _ _ => by rw [add_mul, pair_add])
    (fun _ _ _ => by rw [smul_mul_assoc, pair_smul]) (by simp) (by simp)
    (fun _ _ _ => by rw [add_mul, pair_add_left]) (fun _ _ _ => by rw [smul_mul_assoc, pair_smul_left]) (by simp) (by simp)
    (fun u v => by rw [← mon_c, ← mon_d, pair_mon, coeff_mon]; simp) H φ

lemma pair_mul_c (H : CD) (v : W) (φ ψ : CD) : pair (H * mon (c v)) (φ * lc + ψ * ld) = pair (H * mon v) φ := by
  rw [mon_c, ← mul_assoc, pair_add, pair_cc, pair_cd, add_zero]

lemma pair_mul_d (H : CD) (v : W) (φ ψ : CD) : pair (H * mon (d v)) (φ * lc + ψ * ld) = pair (H * mon v) ψ := by
  rw [mon_d, ← mul_assoc, pair_add, pair_dd, pair_dc, zero_add]

lemma pair_revCD (H φ : CD) : pair (revCD H) (revCD φ) = pair H φ :=
  pair_ext (f := fun H φ => pair (revCD H) (revCD φ)) (g := pair) (fun _ _ _ => by rw [map_add, pair_add])
    (fun _ _ _ => by rw [map_smul, pair_smul]) pair_add (fun _ _ _ => pair_smul _ _ _)
    (fun _ _ _ => by rw [map_add, pair_add_left]) (fun _ _ _ => by rw [map_smul, pair_smul_left]) pair_add_left
    (fun _ _ _ => pair_smul_left _ _ _)
    (fun u v => by
      rw [revCD_mon, revCD_mon, pair_mon, pair_mon, coeff_mon, coeff_mon]
      congr 1
      exact propext ⟨fun h => by rw [← rev_rev v, h, rev_rev], fun h => by rw [h]⟩) H φ

/-! ### The first and the last step of a shelling -/

/-- The `cd`-index of a semisuspension as a sum over the faces of the complex and the faces of its boundary. -/
lemma semiCD_eq {N : ℕ} (P : Polytope N) {S : Set (Face P)} (hS : ∃ G ∈ S, ⊥ ≤ G) (hb : InBd S ⊥) (h2 : 2 ≤ frank P ⊤)
    {A B : Finset (Face P)} (hA : ∀ x, x ∈ A ↔ x ≠ ⊥ ∧ ∃ G ∈ S, x ≤ G) (hB : ∀ x, x ∈ B ↔ x ≠ ⊥ ∧ InBd S x) :
    semiCD P S = ee (frank P ⊤ - 1) + (1 / 2 : ℝ) • (∑ x ∈ A, cdx (frank P) ⊥ x * kap (frank P ⊤ - frank P x) +
      (ee (frank P ⊤ - 2) + (1 / 2 : ℝ) • ∑ x ∈ B, cdx (frank P) ⊥ x * kap (frank P ⊤ - 1 - frank P x)) * lc) := by
  classical
  have e1 : A = univ.filter fun x => x ≠ ⊥ ∧ ∃ G ∈ S, x ≤ G := by ext x; rw [mem_filter, hA]; simp
  have e2 : B = univ.filter fun x => x ≠ ⊥ ∧ InBd S x := by ext x; rw [mem_filter, hB]; simp
  rw [semiCD, dite_eq_left hS, cdx_semi _ _ (frank_bot P) h2 _ hb, e1, e2]
  congr!

section ends

variable {N : ℕ} (P : Polytope N) {F : Face P} (hF : F ⋖ ⊤) (hP : 2 ≤ P.dim)
include hF hP

lemma exists_ridge {x : Face P} (hx : x < F) : ∃ R G, x ≤ R ∧ R ⋖ F ∧ G ⋖ ⊤ ∧ G ≠ F ∧ R ≤ G ∧ frank P R + 2 = frank P ⊤ := by
  classical
  have hE := isEulerian_face P
  obtain ⟨R, hR⟩ := (Ico x F).exists_maximal ⟨x, mem_Ico.2 ⟨le_rfl, hx⟩⟩
  obtain ⟨h1, h2⟩ := mem_Ico.1 hR.1
  have h3 : R ⋖ F := ⟨h2, fun z h3 h4 => h3.not_ge (hR.2 (mem_Ico.2 ⟨h1.trans h3.le, h4⟩) h3.le)⟩
  have h4 := hE.cov _ _ h3
  have h5 := hE.cov _ _ hF
  have hc := card_Ioo_two hE (h2.trans hF.lt) (by omega)
  obtain ⟨G, h7, h8⟩ := exists_mem_ne (by rw [hc]; norm_num) F
  obtain ⟨h9, h10⟩ := mem_Ioo.1 h7
  have h11 := hE.mono h9
  exact ⟨R, G, h1, h3, covBy_of_rank hE h10 (by omega), h8, h9.le, by omega⟩

/-- The semisuspension of a single facet. -/
lemma semiCD_singleton : semiCD P {F} = cdx (frank P) ⊥ F * lc := by
  classical
  have hE := isEulerian_face P
  have h1 := hE.cov _ _ hF
  have h2 := frank_top P
  have hb : ⊥ < F := bot_lt_iff_ne_bot.2 fun h => by rw [h, frank_bot] at h1; omega
  have hbd : ∀ x, InBd {F} x ↔ x < F := fun x => by
    constructor
    · rintro ⟨R, h3, G, ⟨rfl, h4⟩, _⟩; exact h3.trans_lt h4.lt
    · intro h
      obtain ⟨R, G, h3, h4, _⟩ := exists_ridge P hF hP h
      exact ⟨R, h3, F, ⟨rfl, h4⟩, fun _ h => h.1⟩
  have hex : ∃ G ∈ ({F} : Set (Face P)), ⊥ ≤ G := ⟨F, rfl, bot_le⟩
  rw [semiCD_eq P hex ((hbd _).2 hb) (by omega) (A := Ioc ⊥ F) (B := Ioo ⊥ F)
    (fun x => by rw [mem_Ioc, bot_lt_iff_ne_bot]; simp) (fun x => by rw [mem_Ioo, bot_lt_iff_ne_bot, hbd]), h1]
  have e1 : ∑ x ∈ Ioc ⊥ F, cdx (frank P) ⊥ x * kap (frank P F + 1 - frank P x) =
      cdx (frank P) ⊥ F * lc - (2 : ℝ) • ee (frank P F) := by
    have h4 := cdx_shift hE hb 1
    have h5 := hE.mono hb
    rw [frank_bot] at h4 h5
    rw [sum_Ioc_eq hb, sum_congr rfl fun x hx => by
      have := hE.mono (mem_Ioo.1 hx).2
      rw [show frank P F + 1 - frank P x = frank P F - frank P x + 1 by omega], h4, Nat.add_sub_cancel_left,
      show frank P F - 0 - 1 + 1 = frank P F by omega, show ee 1 = 0 from ee_odd 0, show kap 1 = lc from (kap_odd 0).trans (by simp)]
    simp only [mul_zero, smul_zero, zero_sub]; abel
  have e2 : ee (frank P F + 1 - 2) + (1 / 2 : ℝ) • ∑ x ∈ Ioo ⊥ F, cdx (frank P) ⊥ x *
      kap (frank P F + 1 - 1 - frank P x) = cdx (frank P) ⊥ F := by
    rw [cdx_eq (frank P) ⊥ F, frank_bot, Nat.add_sub_cancel, show frank P F + 1 - 2 = frank P F - 0 - 1 by omega]
  rw [e1, e2, Nat.add_sub_cancel]
  module

/-- The semisuspension of all facets but one has the `cd`-index of the polytope. -/
lemma semiCD_compl : semiCD P {G | G ⋖ ⊤ ∧ G ≠ F} = cdIndex P := by
  classical
  have hE := isEulerian_face P
  have h1 := hE.cov _ _ hF
  have h2 := frank_top P
  have hb : ⊥ < F := bot_lt_iff_ne_bot.2 fun h => by rw [h, frank_bot] at h1; omega
  have hS : ∀ G ∈ {G : Face P | G ⋖ ⊤ ∧ G ≠ F}, G ⋖ ⊤ := fun _ h => h.1
  have hbd : ∀ x, InBd {G : Face P | G ⋖ ⊤ ∧ G ≠ F} x ↔ x < F := fun x => by
    constructor
    · intro h
      obtain ⟨⟨G, h3, h4⟩, G', h5, h6, h7⟩ := exists_of_inBd hE hS h
      have h8 : G' = F := by_contra fun h8 => h6 ⟨h5, h8⟩
      subst h8
      refine lt_of_le_of_ne h7 fun h8 => ?_
      rw [h8] at h4
      exact (hF.eq_or_eq h4 h3.1.le).elim h3.2 h3.1.ne
    · intro h
      obtain ⟨R, G, h3, h4, h5, h6, h7, h8⟩ := exists_ridge P hF hP h
      exact inBd_of_ridge hE hS h3 h8 ⟨h5, h6⟩ h7 hF (fun h => h.2 rfl) h4.le
  have hco : ∀ x : Face P, (∃ G ∈ {G : Face P | G ⋖ ⊤ ∧ G ≠ F}, x ≤ G) ↔ x < ⊤ ∧ x ≠ F := fun x => by
    constructor
    · rintro ⟨G, h3, h4⟩
      refine ⟨h4.trans_lt h3.1.lt, ?_⟩
      rintro rfl
      exact (hF.eq_or_eq h4 h3.1.le).elim h3.2 h3.1.ne
    · rintro ⟨h3, h4⟩
      obtain ⟨G, h5, h6⟩ := exists_coatom_le h3
      by_cases h7 : G = F
      · subst h7
        obtain ⟨R, G, h8, _, h9, h10, h11, _⟩ := exists_ridge P hF hP (lt_of_le_of_ne h6 h4)
        exact ⟨G, ⟨h9, h10⟩, h8.trans h11⟩
      · exact ⟨G, ⟨h5, h7⟩, h6⟩
  have hex : ∃ G ∈ {G : Face P | G ⋖ ⊤ ∧ G ≠ F}, ⊥ ≤ G := (hco ⊥).2 ⟨face_bot_lt_top P, hb.ne⟩
  rw [semiCD_eq P hex ((hbd _).2 hb) (by omega) (A := (Ioo ⊥ ⊤).erase F) (B := Ioo ⊥ F)
    (fun x => by rw [mem_erase, mem_Ioo, bot_lt_iff_ne_bot, hco]; tauto) (fun x => by rw [mem_Ioo, bot_lt_iff_ne_bot, hbd]), cdIndex, cdx_eq (frank P) ⊥ ⊤, h1]
  have e2 : ee (frank P F + 1 - 2) + (1 / 2 : ℝ) • ∑ x ∈ Ioo ⊥ F, cdx (frank P) ⊥ x *
      kap (frank P F + 1 - 1 - frank P x) = cdx (frank P) ⊥ F := by
    rw [cdx_eq (frank P) ⊥ F, frank_bot, Nat.add_sub_cancel, show frank P F + 1 - 2 = frank P F - 0 - 1 by omega]
  rw [e2, frank_bot, Nat.sub_zero]
  congr 2
  rw [← add_sum_erase _ _ (mem_Ioo.2 ⟨hb, hF.lt⟩ : F ∈ Ioo ⊥ ⊤), add_comm]
  rw [Nat.add_sub_cancel_left, show kap 1 = lc from (kap_odd 0).trans (by simp)]

end ends

/-! ### The induction -/

section chain

variable {N : ℕ} {P : Polytope N} (hP : 2 ≤ P.dim) {q : Eu N} (hq : q ∈ P.carrier) (hq' : ∀ F : Face P, q ∈ F.1 → F = ⊤)
  {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ}
  (ha : ∀ F, ∀ x ∈ P.carrier, a F (x - q) ≤ 1 ∧ (a F (x - q) = 1 ↔ x ∈ F.1.1))
  {dir : Eu N} (hdir : dir ∈ vectorSpan ℝ P.carrier) (h0 : ∀ F, a F dir ≠ 0) (hinj : ∀ F G, a F dir = a G dir → F = G)

/-- The facets that come not later than `F` in the line shelling with direction `dir`. -/
def upTo (a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ) (dir : Eu N) (F : {F : Face P // F ⋖ ⊤}) : Set (Face P) :=
  {G | ∃ h : G ⋖ ⊤, a F dir ≤ a ⟨G, h⟩ dir}

/-- The pairings of `H` with the `cd`-indices of polytopes of dimension `k` are nonnegative. -/
def PolyNonneg (k : ℕ) (H : CD) : Prop := ∀ (N : ℕ) (Q : Polytope N), Q.dim = k → 0 ≤ pair H (cdIndex Q)

/-- The two inequalities that are proved by induction on the dimension `n`. -/
def LiftAt (n : ℕ) : Prop := ∀ (k : ℕ) (H : CD), PolyNonneg k H → ∀ v, BeginsD v → k + v.deg = n →
  ∀ (N : ℕ) (P : Polytope N), P.dim = n → 0 ≤ pair (H * mon v) (cdIndex P) ∧
    ∀ (q p : Eu N) (a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ) (σ : ℝ), q ∈ P.carrier → (∀ F : Face P, q ∈ F.1 → F = ⊤) →
      (∀ F, ∀ x ∈ P.carrier, a F (x - q) ≤ 1 ∧ (a F (x - q) = 1 ↔ x ∈ F.1.1)) → p - q ∈ vectorSpan ℝ P.carrier →
      (∀ F, a F (p - q) ≠ 1) → σ ≠ 0 → Side a q p σ ⊥ → Side a q p (-σ) ⊥ →
      pair (H * mon v) (semiCD P (sideSet a q p σ)) ≤ pair (H * mon v) (cdIndex P)

variable {k : ℕ} {H : CD} (hH : PolyNonneg k H) {v : W} (hv : BeginsD v) (hk : k + v.deg = P.dim)
  (ih : ∀ n < P.dim, LiftAt n)
include hP hq hq' ha hdir h0 hinj hH hv hk ih

/-- Adding the next facet of a line shelling does not decrease the pairing. -/
lemma upTo_step {F F₁ : {F : Face P // F ⋖ ⊤}} (h1 : a F dir < a F₁ dir) (h2 : ∀ G, a F dir < a G dir → a F₁ dir ≤ a G dir)
    (h3 : ∃ G, a G dir < a F dir) :
    pair (H * mon v) (semiCD P (upTo a dir F₁)) ≤ pair (H * mon v) (semiCD P (upTo a dir F)) := by
  obtain ⟨PF, q', p, b, σ, M, Q, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := facet_step P hq hq' ha F hP hdir (h0 F)
    (fun G h => hinj _ _ h) (S := upTo a dir F₁) (S' := upTo a dir F)
    (fun G => ⟨fun ⟨h, h4⟩ => ⟨h, h1.trans_le h4⟩, fun ⟨h, h4⟩ => ⟨h, h2 _ h4⟩⟩)
    (fun G => ⟨fun ⟨h, h4⟩ => by
        rcases h4.eq_or_lt with h5 | h5
        · exact Or.inl (congrArg Subtype.val (hinj _ _ h5)).symm
        · exact Or.inr ⟨h, h2 _ h5⟩, by
        rintro (rfl | ⟨h, h4⟩)
        · exact ⟨F.2, le_rfl⟩
        · exact ⟨h, h1.le.trans h4⟩⟩)
    ⟨F₁.1, F₁.2, le_rfl⟩ h3
  rw [← sub_nonneg, ← pair_sub, h14]
  cases v with
  | one => exact hv.elim
  | c v =>
    rw [pair_mul_c, pair_sub, sub_nonneg]
    rw [deg_c] at hk
    exact ((ih PF.dim (by omega)) k H hH v hv (by omega) N PF rfl).2 q' p b σ h6 h7 h8 h9 h10 h11 h12 h13
  | d v =>
    rw [pair_mul_d]
    rw [deg_d] at hk
    rcases hv with rfl | hv
    · rw [mon_one, mul_one]; rw [deg_one] at hk; exact hH _ Q (by omega)
    · exact ((ih Q.dim (by omega)) k H hH v hv (by omega) M Q rfl).1

/-- The pairings increase to the pairing with the polytope. -/
lemma upTo_le (F : {F : Face P // F ⋖ ⊤}) (h3 : ∃ G, a G dir < a F dir) :
    pair (H * mon v) (semiCD P (upTo a dir F)) ≤ pair (H * mon v) (cdIndex P) := by
  classical
  induction hn : #{G | a G dir < a F dir} using Nat.strong_induction_on generalizing F with
  | _ n ih2 =>
    obtain ⟨G₀, hG₀⟩ := h3
    obtain ⟨G, hG, hmax⟩ := exists_max_image {G | a G dir < a F dir} (fun G => a G dir) ⟨G₀, by simpa using hG₀⟩
    have hG' : a G dir < a F dir := (mem_filter.1 hG).2
    have hnext : ∀ G', a G dir < a G' dir → a F dir ≤ a G' dir := fun G' h => by
      by_contra h4
      exact (hmax G' (mem_filter.2 ⟨mem_univ _, not_le.1 h4⟩)).not_gt h
    by_cases h4 : ∃ G', a G' dir < a G dir
    · refine (upTo_step hP hq hq' ha hdir h0 hinj hH hv hk ih hG' hnext h4).trans (ih2 _ ?_ G h4 rfl)
      rw [← hn]
      refine card_lt_card (ssubset_iff_of_subset (fun G' h => ?_) |>.2 ⟨G, hG, by simp⟩)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.trans hG'⟩
    · push Not at h4
      have h5 : upTo a dir F = {G' | G' ⋖ ⊤ ∧ G' ≠ G.1} := by
        ext G'
        constructor
        · rintro ⟨h, h5⟩
          refine ⟨h, ?_⟩
          rintro rfl
          exact h5.not_gt hG'
        · rintro ⟨h, h5⟩
          exact ⟨h, hnext _ (lt_of_le_of_ne (h4 _) fun h6 => h5 (congrArg Subtype.val (hinj _ _ h6)).symm)⟩
      rw [h5, semiCD_compl P G.2 hP]

/-- The pairings are nonnegative. -/
lemma upTo_nonneg (F : {F : Face P // F ⋖ ⊤}) (h3 : ∃ G, a G dir < a F dir) :
    0 ≤ pair (H * mon v) (semiCD P (upTo a dir F)) := by
  classical
  induction hn : #{G | a F dir < a G dir} using Nat.strong_induction_on generalizing F with
  | _ n ih2 =>
    by_cases h4 : ∃ G, a F dir < a G dir
    · obtain ⟨G₀, hG₀⟩ := h4
      obtain ⟨G, hG, hmin⟩ := exists_min_image {G | a F dir < a G dir} (fun G => a G dir) ⟨G₀, by simpa using hG₀⟩
      have hG' : a F dir < a G dir := (mem_filter.1 hG).2
      refine (ih2 _ ?_ G ⟨F, hG'⟩ rfl).trans (upTo_step hP hq hq' ha hdir h0 hinj hH hv hk ih hG'
        (fun G' h => hmin G' (mem_filter.2 ⟨mem_univ _, h⟩)) h3)
      rw [← hn]
      refine card_lt_card (ssubset_iff_of_subset (fun G' h => ?_) |>.2 ⟨G, hG, by simp⟩)
      exact mem_filter.2 ⟨mem_univ _, hG'.trans (mem_filter.1 h).2⟩
    · push Not at h4
      have h5 : upTo a dir F = {F.1} := by
        ext G'
        constructor
        · rintro ⟨h, h5⟩
          exact congrArg Subtype.val (hinj _ _ (le_antisymm (h4 ⟨G', h⟩) h5))
        · rintro rfl
          exact ⟨F.2, le_rfl⟩
      have h1 := (isEulerian_face P).cov _ _ F.2
      have h2 := frank_top P
      have hF : F.1 ≠ ⊥ := fun h => by rw [h, frank_bot] at h1; omega
      have h6 := frank_top (faceP P F.1 hF)
      have h7 : frank (faceP P F.1 hF) ⊤ = frank P F.1 := rfl
      rw [h5, semiCD_singleton P F.2 hP, ← cdIndex_faceP P F.1 hF, ← add_zero (_ * lc), ← zero_mul ld]
      cases v with
      | one => exact hv.elim
      | c v =>
        rw [pair_mul_c]
        rw [deg_c] at hk
        exact ((ih (faceP P F.1 hF).dim (by omega)) k H hH v hv (by omega) N _ rfl).1
      | d v => rw [pair_mul_d]; exact (map_zero (ev _)).ge

end chain

lemma BeginsD.two_le_deg {v : W} (hv : BeginsD v) : 2 ≤ v.deg := by
  induction v with
  | one => exact hv.elim
  | c v ih => have := ih hv; rw [deg_c]; omega
  | d v => rw [deg_d]; omega

lemma exists_two_facets {N : ℕ} (P : Polytope N) (hP : 1 ≤ P.dim) : ∃ F G : {F : Face P // F ⋖ ⊤}, F ≠ G := by
  have hE := isEulerian_face P
  have h2 := frank_top P
  obtain ⟨V, h3, _⟩ := exists_cover (face_bot_lt_top P)
  have h4 := hE.cov _ _ h3
  rw [frank_bot] at h4
  have hVt : V < ⊤ := lt_of_le_of_ne le_top fun h => by rw [h] at h4; omega
  obtain ⟨F, h5, h6⟩ := exists_coatom_not_ge hE (face_hinf P) h3.lt hVt
  obtain ⟨G, h7, h8⟩ := exists_coatom_le hVt
  refine ⟨⟨F, h5⟩, ⟨G, h7⟩, fun h => h6 ?_⟩
  rw [show F = G from congrArg Subtype.val h]; exact h8

theorem liftAt (n : ℕ) : LiftAt n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k H hH v hv hk N P hPn
    have hd := hv.two_le_deg
    have hP : 2 ≤ P.dim := by omega
    subst hPn
    have h2 := frank_top P
    constructor
    · obtain ⟨q, hq, hq'⟩ := exists_interior P
      have hT : ∀ F : {F : Face P // F ⋖ ⊤}, ∃ a : Eu N →ₗ[ℝ] ℝ, ∀ x ∈ P.carrier, a (x - q) ≤ 1 ∧ (a (x - q) = 1 ↔ x ∈ F.1.1) :=
        fun F => exists_normal hq fun h => F.2.ne (hq' _ h)
      choose a ha using hT
      obtain ⟨dir, hdir, h0, hinj, -⟩ := exists_perturb P (by omega) hq ha (Submodule.zero_mem _) 0
      obtain ⟨F, G, hFG⟩ := exists_two_facets P (by omega)
      have h3 : ∃ F G : {F : Face P // F ⋖ ⊤}, a G dir < a F dir := by
        rcases lt_or_gt_of_ne fun h => hFG (hinj _ _ h) with h | h
        · exact ⟨_, _, h⟩
        · exact ⟨_, _, h⟩
      obtain ⟨F, h3⟩ := h3
      exact (upTo_nonneg hP hq hq' ha hdir h0 hinj hH hv hk ih F h3).trans
        (upTo_le hP hq hq' ha hdir h0 hinj hH hv hk ih F h3)
    · intro q p a σ hq hq' ha hp hne hσ h3 h4
      obtain ⟨dir, hdir, h0, hinj, -, h5, h6⟩ := exists_perturb P (by omega) hq ha (Submodule.smul_mem _ σ hp) σ
      have h7 : ∀ F, 0 < σ * (a F (p - q) - 1) ↔ σ < a F dir := fun F => by
        have h8 := h5 F
        have h9 := h6 F
        have h10 : σ * (a F (p - q) - 1) ≠ 0 := mul_ne_zero hσ (sub_ne_zero.2 (hne F))
        rw [map_smul, smul_eq_mul] at h8 h9
        constructor
        · intro h; exact h8 (by linarith)
        · intro h
          by_contra h11
          have h12 := lt_of_le_of_ne (not_lt.1 h11) h10
          have := h9 (by linarith)
          linarith
      obtain ⟨G, -, hG⟩ := h3
      obtain ⟨G', -, hG'⟩ := h4
      obtain ⟨F, hF, hmin⟩ := exists_min_image {G | σ < a G dir} (fun G => a G dir) ⟨G, by simpa using (h7 G).1 hG⟩
      have hF' : σ < a F dir := (mem_filter.1 hF).2
      have h8 : sideSet a q p σ = upTo a dir F := by
        ext K
        exact ⟨fun ⟨h, h9⟩ => ⟨h, hmin _ (mem_filter.2 ⟨mem_univ _, (h7 _).1 h9⟩)⟩, fun ⟨h, h9⟩ => ⟨h, (h7 _).2 (hF'.trans_le h9)⟩⟩
      rw [h8]
      refine upTo_le hP hq hq' ha hdir h0 hinj hH hv hk ih F ⟨G', ?_⟩
      have h9 : ¬ σ < a G' dir := fun h => by have := (h7 G').2 h; linarith
      exact (not_lt.1 h9).trans_lt hF'

/-! ### The theorem of Ehrenborg -/

lemma beginsD_of_ne {v : W} (h1 : v ≠ one) (h2 : ∀ x, v ≠ c one * x) : BeginsD v := by
  have key : ∀ w : W, w = one ∨ BeginsD w ∨ ∃ x, w = c one * x := by
    intro w
    induction w with
    | one => exact Or.inl rfl
    | c w ih =>
      rcases ih with rfl | h | ⟨x, rfl⟩
      · exact Or.inr (Or.inr ⟨one, rfl⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨c x, rfl⟩)
    | d w ih =>
      rcases ih with rfl | h | ⟨x, rfl⟩
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr ⟨d x, rfl⟩)
  rcases key v with h | h | ⟨x, h⟩
  · exact absurd h h1
  · exact h
  · exact absurd h (h2 x)

lemma PolyNonneg.revCD {k : ℕ} {H : CD} (hH : PolyNonneg k H) : PolyNonneg k (revCD H) := fun N Q hQ => by
  obtain ⟨M, Q', f, h1, h2⟩ := exists_polar Q
  obtain ⟨h3, h4⟩ := cdIndex_polar f h1 h2
  rw [← revCD_revCD (cdIndex Q), pair_revCD, ← h3]
  exact hH M Q' (h4.trans hQ)

lemma PolyNonneg.mul_mon {k : ℕ} {H : CD} (hH : PolyNonneg k H) {v : W} (hv : ∀ x, v ≠ c one * x) :
    PolyNonneg (k + v.deg) (H * mon v) := fun N Q hQ => by
  by_cases h1 : v = one
  · subst h1
    rw [mon_one, mul_one]; exact hH N Q hQ
  · exact ((liftAt Q.dim) k H hH v (beginsD_of_ne h1 hv) hQ.symm N Q rfl).1

lemma PolyNonneg.mon_mul {k : ℕ} {H : CD} (hH : PolyNonneg k H) {u : W} (hu : ∀ x, u ≠ x * c one) :
    PolyNonneg (u.deg + k) (mon u * H) := by
  have h1 := (hH.revCD.mul_mon (v := rev u) fun x h => hu (rev x) (by
    rw [← rev_rev u, h, rev_mul]; rfl)).revCD
  rw [revCD_mul, revCD_mon, rev_rev, revCD_revCD, deg_rev, add_comm] at h1
  exact h1

/-- **Ehrenborg's lifting theorem**, Theorem 3.1 of R. Ehrenborg, *Lifting inequalities for polytopes*. Let `H` be
a `cd`-polynomial whose pairing with the `cd`-index of every polytope of dimension `k` is nonnegative. If the word `u` does
not end in `c` and the word `v` does not begin with `c`, then the pairing of `u H v` with the `cd`-index of every polytope of
dimension `deg u + k + deg v` is nonnegative. -/
theorem ehrenborg_lifting {k : ℕ} {H : CD} (hH : ∀ (N : ℕ) (Q : Polytope N), Q.dim = k → 0 ≤ pair H (cdIndex Q)) {u v : W}
    (hu : ∀ x, u ≠ x * c one) (hv : ∀ x, v ≠ c one * x) {N : ℕ} (P : Polytope N) (hP : P.dim = u.deg + k + v.deg) :
    0 ≤ pair (mon u * H * mon v) (cdIndex P) :=
  (PolyNonneg.mon_mul hH hu).mul_mon hv N P hP

/-- **Ehrenborg's lifting theorem for line shellings**, statement (b) in the proof of Theorem 3.1 of R.
Ehrenborg, *Lifting inequalities for polytopes*. Let `H`, `u` and `v` be as in the theorem, with `v ≠ 1`, and let
`F_1, …, F_m` be a line shelling of a polytope `P` of dimension `deg u + k + deg v`. Then the pairings
of `u H v` with the `cd`-indices of the semisuspensions of `F_1`, `F_1 ∪ F_2`, …, `F_1 ∪ ⋯ ∪ F_{m-1}` and with the
`cd`-index of `P` are nonnegative and weakly increasing. -/
theorem ehrenborg_lifting_shelling {k : ℕ} {H : CD}
    (hH : ∀ (N : ℕ) (Q : Polytope N), Q.dim = k → 0 ≤ pair H (cdIndex Q)) {u v : W} (hu : ∀ x, u ≠ x * c one)
    (hv : ∀ x, v ≠ c one * x) (hv1 : v ≠ one) {N : ℕ} (P : Polytope N) (hP : P.dim = u.deg + k + v.deg) {m : ℕ}
    (S : LineShelling P m) :
    0 ≤ pair (mon u * H * mon v) (semiCD P (S.facet '' {i | i.1 < 1})) ∧
    (∀ r, 1 ≤ r → r + 1 < m → pair (mon u * H * mon v) (semiCD P (S.facet '' {i | i.1 < r})) ≤
      pair (mon u * H * mon v) (semiCD P (S.facet '' {i | i.1 < r + 1}))) ∧
    pair (mon u * H * mon v) (semiCD P (S.facet '' {i | i.1 < m - 1})) ≤ pair (mon u * H * mon v) (cdIndex P) := by
  have hv' := beginsD_of_ne hv1 hv
  have h2 := hv'.two_le_deg
  have hP2 : 2 ≤ P.dim := by omega
  have hK := PolyNonneg.mon_mul hH hu
  choose e he using fun F : {F : Face P // F ⋖ ⊤} => (S.isFacet F.1).1 F.2
  let a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ := fun F => S.a (e F)
  let G : Fin m → {F : Face P // F ⋖ ⊤} := fun i => ⟨S.facet i, (S.isFacet _).2 ⟨i, rfl⟩⟩
  have heG : ∀ i, e (G i) = i := fun i => S.injective (he (G i))
  have hGe : ∀ F, G (e F) = F := fun F => Subtype.ext (he F)
  have ha : ∀ F, ∀ x ∈ P.carrier, a F (x - S.q) ≤ 1 ∧ (a F (x - S.q) = 1 ↔ x ∈ F.1.1) := fun F x hx =>
    ⟨S.le_one _ x hx, by rw [S.eq_one _ x hx, he]⟩
  have haG : ∀ i, a (G i) S.dir = S.a i S.dir := fun i => by simp only [a]; rw [heG]
  have hq' : ∀ F : Face P, S.q ∈ F.1 → F = ⊤ := fun F hF => by
    by_contra h
    obtain ⟨K, h3, h4⟩ := exists_coatom_le (lt_top_iff_ne_top.2 h)
    have h5 := ((ha ⟨K, h3⟩ S.q S.q_mem).2).2 (h4 hF)
    rw [sub_self, map_zero] at h5
    exact zero_ne_one h5
  have hinj : ∀ F K, a F S.dir = a K S.dir → F = K := fun F K h => by
    rw [← hGe F, ← hGe K, S.strictAnti.injective h]
  have hup : ∀ i : Fin m, S.facet '' {j | j.1 < i.1 + 1} = upTo a S.dir (G i) := fun i => by
    ext K
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(G j).2, ?_⟩
      rw [haG, show a ⟨S.facet j, (G j).2⟩ S.dir = S.a j S.dir from haG j]
      exact S.strictAnti.antitone (Fin.le_def.2 (Nat.lt_succ_iff.1 hj))
    · rintro ⟨h, h3⟩
      refine ⟨e ⟨K, h⟩, ?_, he _⟩
      rw [haG] at h3
      exact Nat.lt_succ_iff.2 (Fin.le_def.1 (S.strictAnti.le_iff_ge.1 h3))
  have hm : 2 ≤ m := by
    obtain ⟨F, K, h⟩ := exists_two_facets P (by omega)
    by_contra h3
    refine h ?_
    rw [← hGe F, ← hGe K, show e F = e K from Fin.ext (by have := (e F).2; have := (e K).2; omega)]
  have hlow : ∀ i : Fin m, i.1 + 1 < m → ∃ K, a K S.dir < a (G i) S.dir := fun i hi =>
    ⟨G ⟨i.1 + 1, hi⟩, by rw [haG, haG]; exact S.strictAnti (Fin.lt_def.2 (Nat.lt_succ_self _))⟩
  have h0 : ∀ F, a F S.dir ≠ 0 := fun F => S.ne_zero _
  have hkk : u.deg + k + v.deg = P.dim := hP.symm
  refine ⟨?_, fun r h3 h4 => ?_, ?_⟩
  · have := upTo_nonneg hP2 S.q_mem hq' ha S.dir_mem h0 hinj hK hv' hkk (fun n _ => liftAt n) (G ⟨0, by omega⟩)
      (hlow _ (by simp only; omega))
    rwa [← hup] at this
  · have := upTo_step hP2 S.q_mem hq' ha S.dir_mem h0 hinj hK hv' hkk (fun n _ => liftAt n) (F := G ⟨r, by omega⟩)
      (F₁ := G ⟨r - 1, by omega⟩) (by rw [haG, haG]; exact S.strictAnti (Fin.lt_def.2 (by simp only; omega)))
      (fun K hK => by
        rw [← hGe K, haG, haG] at hK ⊢
        have h5 := Fin.lt_def.1 (S.strictAnti.lt_iff_gt.1 hK)
        exact S.strictAnti.antitone (Fin.le_def.2 (by simp only at h5 ⊢; omega)))
      (hlow _ h4)
    rw [← hup, ← hup] at this
    simpa only [Nat.sub_add_cancel h3] using this
  · have := upTo_le hP2 S.q_mem hq' ha S.dir_mem h0 hinj hK hv' hkk (fun n _ => liftAt n) (G ⟨m - 2, by omega⟩)
      (hlow _ (by simp only; omega))
    rw [← hup] at this
    simpa only [show m - 2 + 1 = m - 1 by omega] using this

lemma BeginsD.ne_c_mul {v : W} (hv : BeginsD v) : v ≠ W.one ∧ ∀ x, v ≠ W.c W.one * x := by
  refine ⟨by rintro rfl; exact hv, fun x => ?_⟩
  rintro rfl
  induction x with
  | one => exact hv
  | c x ih => exact ih hv
  | d x ih =>
    rcases hv with h | h
    · cases x <;> cases h
    · exact ih h

/-- The pairing of `H v` with an initial segment of a line shelling is at most the pairing with the polytope. -/
lemma semi_le {k : ℕ} {H : CD} (hH : ∀ (N : ℕ) (Q : Polytope N), Q.dim = k → 0 ≤ pair H (cdIndex Q)) {N : ℕ}
    (P : Polytope N) {m : ℕ} (S : LineShelling P m) {v : W} (hv : BeginsD v) (hk : k + v.deg = P.dim) {r : ℕ}
    (h1 : 1 ≤ r) (h2 : r < m) :
    pair (H * mon v) (semiCD P (S.facet '' {i | i.1 < r})) ≤ pair (H * mon v) (cdIndex P) := by
  obtain ⟨_, h3, h4⟩ := ehrenborg_lifting_shelling hH (u := one) (v := v) (fun x => by cases x <;> simp) hv.ne_c_mul.2
    hv.ne_c_mul.1 P (by rw [deg_one]; omega) S
  rw [mon_one, one_mul] at h3 h4
  have h5 : ∀ j, r + j < m → pair (H * mon v) (semiCD P (S.facet '' {i | i.1 < r})) ≤
      pair (H * mon v) (semiCD P (S.facet '' {i | i.1 < r + j})) := by
    intro j
    induction j with
    | zero => exact fun _ => le_rfl
    | succ j ih => exact fun hj => (ih (by omega)).trans (h3 (r + j) (by omega) hj)
  have h6 := h5 (m - 1 - r) (by omega)
  rw [show r + (m - 1 - r) = m - 1 by omega] at h6
  exact h6.trans h4

/-- **Lemma 6, second part.** The polynomials `N_v` of the class `D` of a polytope at a vertex have nonnegative
coefficients if the word `v` begins with `d`. -/
theorem NN_Dcl_top {N : ℕ} (P : Polytope N) {V : Face P} (hV : frank P V = 1) (hVt : V < ⊤)
    {v : W} (hv : BeginsD v) {k : ℕ} (hk : k + v.deg = P.dim)
    (h : ∀ (N : ℕ) (Q : Polytope N), Q.dim = k → PNN (ev gam (cdIndex Q))) : PNN (NN v (Dcl (frank P) V ⊤)) := by
  have hEu := isEulerian_face P
  obtain ⟨m, S, r, h1, h2, h3⟩ := exists_shelling P hV hVt
  have hHom : Hom (k + v.deg) (Dcl (frank P) V ⊤) :=
    (Hom_Dcl hEu (frank_bot P) hV hVt.le).cast (by rw [frank_top, hk]; rfl)
  intro i
  rw [← pair_gpoly_mul i v hHom]
  have hex : ∃ F ∈ {F : Face P | F ⋖ ⊤ ∧ V ≤ F}, ⊥ ≤ F := by
    obtain ⟨F, h4, h5⟩ := exists_coatom_le hVt
    exact ⟨F, ⟨h4, h5⟩, bot_le⟩
  have h4 : Dcl (frank P) V ⊤ = cdIndex P - semiCD P (S.facet '' {i | i.1 < r}) := by
    rw [h3, semiCD, dite_eq_left hex]
    exact Dcl_eq_star hEu (frank_bot P) hV hVt (face_hinf P) hex
  rw [h4, pair_sub, sub_nonneg]
  refine semi_le (k := k) (fun N Q hQ => ?_) P S hv hk h1 h2
  have h5 : Hom k (cdIndex Q) := (Hom_cdx (isEulerian_face Q) (face_bot_lt_top Q)).cast (by
    rw [frank_top, frank_bot, hQ]; rfl)
  rw [pair_gpoly i h5]
  exact h N Q hQ i

end AugmentedChowSimplexMinimum
