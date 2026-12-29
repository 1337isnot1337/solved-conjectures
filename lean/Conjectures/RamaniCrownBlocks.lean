import Conjectures.RamaniCrownBlocks.ArcPlane
import Conjectures.RamaniCrownBlocks.Turan

/-!
# Ramani's truncated-plane question for generalized crowns

A block is a nonempty finite family of `r`-element sets, any two distinct members of which meet in
exactly one point (`IsBlock`). For `h = r - k + 2`, the parameter `rho r k` is the supremum of
`#G / τ_h(G)` over all blocks `G`, where `τ_h(G)` is the least size of a set of points meeting every
edge in at least `h` points. Ramani (arXiv:2608.16035v1, Problem 10.1) asked whether the truncated
projective plane, with ratio `q / h`, is optimal for `r = q + 1`, some odd prime power `q` and some
`2 ≤ h < q`.

* `le_rho`: `q / h + 1 / q ≤ rho (q + 1) (q - h + 3)` whenever a plane of order `q` exists;
  `truncated_not_optimal` answers the question in the negative for every prime power `q`.
* `ratio_le`, `rho_eq`, `ratio_eq_iff`: if `h² ≥ q (q - h)` and `(q, h) ≠ (8, 5)`, this value is an
  upper bound for every block, and it is attained exactly by the pencil construction.
* `ratio_le_eight`, `rho_eight`, `ratio_eq_eight_iff`: for `(q, h) = (8, 5)` the optimum is
  `64 / 37`, attained exactly by the construction from ten lines with no three concurrent.
* `exLin_lower`: the lower bound for the linear Turán number of the crown.
* `ratio_le_ceiling`, `dvd_of_ceiling`, `rho_lt_ceiling`: the ceiling `(q + 1) / h`, and the
  necessary condition `h ∣ q` for attaining it.
-/

open Finset Configuration

namespace RamaniCrownBlocks

universe u

/-- The block parameter `ρ_{r,k}`: the supremum of `#G / τ_{r-k+2}(G)` over all `r`-uniform blocks.
Every block is finite, so it is enough to take blocks on the natural numbers. -/
noncomputable def rho (r k : ℕ) : ℝ :=
  sSup {x | ∃ G : Finset (Finset ℕ), IsBlock r G ∧ x = #G / tau (r + 2 - k) G}

variable {V : Type u} [DecidableEq V] {G : Finset (Finset V)} {B : Finset V} {q h : ℕ}

/-! ### The incidence ceiling -/

lemma IsBlock.card_pos_of_transversal {r : ℕ} (hG : IsBlock r G) (hB : IsTransversal h G B)
    (h0 : 0 < h) : 0 < #B := by
  obtain ⟨F, hF⟩ := hG.nonempty
  have := hB.2 F hF
  have := card_le_card (inter_subset_right (s₁ := F) (s₂ := B))
  omega

/-- A star has fewer edges than any `h`-fold transversal has points, for `h ≥ 2`. -/
lemma IsBlock.lt_of_star {r : ℕ} (hG : IsBlock r G) (hB : IsTransversal h G B) (h2 : 2 ≤ h) {c : V}
    (hc : ∀ F ∈ G, c ∈ F) : #G < #B := by
  have h1 := hG.star_bound hB.2 (by omega) hc
  have : 1 * #G ≤ (h - 1) * #G := Nat.mul_le_mul_right _ (by omega)
  omega

lemma ceiling_nat (hG : IsBlock (q + 1) G) (hB : IsTransversal h G B) (h2 : 2 ≤ h) (hq : h ≤ q) :
    h * #G ≤ (q + 1) * #B := by
  by_cases hs : ∀ c, ∃ F ∈ G, c ∉ F
  · have h1 := sum_le_sum hB.2
    rw [← sum_deg, sum_const, smul_eq_mul] at h1
    have h3 : ∑ x ∈ B, deg G x ≤ ∑ _x ∈ B, (q + 1) := sum_le_sum fun x _ => by
      obtain ⟨E, hE, hxE⟩ := hs x
      exact hG.deg_le hE hxE
    rw [sum_const, smul_eq_mul] at h3
    linarith
  · push Not at hs
    obtain ⟨c, hc⟩ := hs
    exact Nat.mul_le_mul (by omega) (hG.lt_of_star hB h2 hc).le

/-- **The ceiling.** `#G / #B ≤ (q + 1) / h` for every block and every `h`-fold transversal. -/
theorem ratio_le_ceiling (hG : IsBlock (q + 1) G) (hB : IsTransversal h G B) (h2 : 2 ≤ h)
    (hq : h ≤ q) : (#G / #B : ℝ) ≤ (q + 1) / h := by
  have hb : (0 : ℝ) < #B := by exact_mod_cast hG.card_pos_of_transversal hB (by omega)
  have hh : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  rw [div_le_div_iff₀ hb hh, mul_comm]
  exact_mod_cast ceiling_nat hG hB h2 hq

/-- **Attaining the ceiling forces `h ∣ q`.** -/
theorem dvd_of_ceiling (hG : IsBlock (q + 1) G) (hB : IsTransversal h G B) (h2 : 2 ≤ h)
    (hq : h ≤ q) (he : (#G / #B : ℝ) = (q + 1) / h) : h ∣ q := by
  have hb0 := hG.card_pos_of_transversal hB (by omega)
  have he' : h * #G = (q + 1) * #B := by
    have hb : (0 : ℝ) < #B := by exact_mod_cast hb0
    have hh : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    rw [div_eq_div_iff hb.ne' hh.ne', mul_comm] at he
    exact_mod_cast he
  have hs : ∀ c, ∃ F ∈ G, c ∉ F := by
    by_contra! hs
    obtain ⟨c, hc⟩ := hs
    have h1 := hG.lt_of_star hB h2 hc
    have h3 := Nat.mul_le_mul hq h1.le
    nlinarith
  have h1 := sum_le_sum hB.2
  have h3 : ∀ x ∈ B, deg G x ≤ q + 1 := fun x _ => by
    obtain ⟨E, hE, hxE⟩ := hs x
    exact hG.deg_le hE hxE
  have h4 := sum_le_sum h3
  have h5 := sum_deg (G := G) B
  have h6 : ∑ _x ∈ B, (q + 1) = ∑ _F ∈ G, h := by
    rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_comm, ← he', mul_comm]
  have hfull := (sum_eq_sum_iff_of_le h3).1 (by omega)
  have htight := (sum_eq_sum_iff_of_le hB.2).1 (by omega)
  obtain ⟨x, hx⟩ := card_pos.1 hb0
  have h7 := hG.sum_full_mem (hfull x hx) hB.1 hx
  rw [sum_congr rfl fun F hF => (htight F (mem_filter.1 hF).1).symm, sum_const, smul_eq_mul,
    show #{F ∈ G | x ∈ F} = q + 1 from hfull x hx] at h7
  -- a point outside `B`
  obtain ⟨F, hF⟩ := hG.nonempty
  obtain ⟨y, hy⟩ := card_pos.1 (by
    have := card_inter_add_card_sdiff F B
    rw [← htight F hF, hG.card_edge F hF] at this
    omega : 0 < #(F \ B))
  rw [mem_sdiff] at hy
  have hyG := subset_points hF hy.1
  have h8 : ∑ z ∈ B, codeg G y z = #B := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun z hz => by
      rw [codeg_comm]
      exact hG.codeg_eq_one (hfull z hz) hyG (by rintro rfl; exact hy.2 hz)
  rw [sum_codeg, sum_congr rfl fun F hF => (htight F (mem_filter.1 hF).1).symm, sum_const,
    smul_eq_mul] at h8
  have h9 : #{F ∈ G | y ∈ F} * h + q = (q + 1) * h := by omega
  exact (Nat.dvd_add_right (Dvd.intro_left _ rfl)).1 (h9 ▸ Dvd.intro_left _ rfl)

/-! ### Basic facts about the parameter -/

lemma rho_index (hq : h < q) : q + 1 + 2 - (q - h + 3) = h := by omega

lemma bddAbove_ratios (h2 : 2 ≤ h) (hq : h ≤ q) :
    BddAbove {x : ℝ | ∃ G : Finset (Finset ℕ), IsBlock (q + 1) G ∧ x = #G / tau h G} := by
  refine ⟨(q + 1) / h, ?_⟩
  rintro x ⟨G, hG, rfl⟩
  obtain ⟨B, hB⟩ := hG.exists_min (h := h) (by omega)
  rw [hB.tau_eq]
  exact ratio_le_ceiling hG hB.1 h2 hq

/-- Every finite block, on any type of points, is counted in `rho`. -/
theorem ratio_le_rho (hG : IsBlock (q + 1) G) (hB : IsMinTransversal h G B)
    (h2 : 2 ≤ h) (hq : h < q) : (#G / #B : ℝ) ≤ rho (q + 1) (q - h + 3) := by
  classical
  -- move the block to the finite type of its own points, and from there to `ℕ`
  let G' : Finset (Finset (Pt G)) := {E | E.map (ptEmb G) ∈ G}
  have hmap : ∀ S ⊆ points G, ∃ S' : Finset (Pt G), S'.map (ptEmb G) = S := fun S hS => by
    refine ⟨({p | p.1 ∈ S} : Finset (Pt G)), ?_⟩
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hx => ⟨⟨x, hS hx⟩, hx, rfl⟩⟩
  have hG' : relabel (ptEmb G) G' = G := by
    ext E
    rw [mem_relabel]
    refine ⟨by rintro ⟨E', hE', rfl⟩; exact (mem_filter.1 hE').2, fun hE => ?_⟩
    obtain ⟨E', rfl⟩ := hmap E (subset_points hE)
    exact ⟨E', mem_filter.2 ⟨mem_univ _, hE⟩, rfl⟩
  obtain ⟨B', hB'⟩ := hmap B hB.1.1
  have hblock : IsBlock (q + 1) G' := IsBlock.of_relabel (ptEmb G) (by rwa [hG'])
  have hmin : IsMinTransversal h G' B' :=
    IsMinTransversal.of_relabel (ptEmb G) (by rwa [hG', hB'])
  let f : Pt G ↪ ℕ := (Fintype.equivFin (Pt G)).toEmbedding.trans Fin.valEmbedding
  rw [rho, rho_index hq]
  refine le_csSup (bddAbove_ratios h2 hq.le) ⟨relabel f G', hblock.relabel f, ?_⟩
  rw [(hmin.relabel f).tau_eq, card_relabel, card_map, ← card_relabel (ptEmb G), hG', ← hB',
    card_map]

lemma rho_le {c : ℝ} (hc : 0 ≤ c) (hq : h < q)
    (H : ∀ (G : Finset (Finset ℕ)) (B : Finset ℕ), IsBlock (q + 1) G → IsMinTransversal h G B →
      (#G / #B : ℝ) ≤ c) : rho (q + 1) (q - h + 3) ≤ c := by
  rw [rho, rho_index hq]
  refine Real.sSup_le ?_ hc
  rintro x ⟨G, hG, rfl⟩
  obtain ⟨B, hB⟩ := hG.exists_min (h := h) (by omega)
  rw [hB.tau_eq]
  exact H G B hG hB

/-- **The ceiling is not reached when `h ∤ q`**: the supremum is then strictly smaller. -/
theorem rho_lt_ceiling (h2 : 2 ≤ h) (hq : h < q) (hd : ¬ h ∣ q) :
    rho (q + 1) (q - h + 3) < (q + 1) / h := by
  have hh : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hq' : (h : ℝ) + 1 ≤ q := by exact_mod_cast hq
  set T : ℕ := (q ^ 2 + q + 1) * (q + 1) with hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.succ_le_of_lt (by positivity) : 1 ≤ T)
  have hT0 : (0 : ℝ) < T := by linarith
  have hinv : 1 / (h * T : ℝ) ≤ 1 / h :=
    one_div_le_one_div_of_le hh (le_mul_of_one_le_right hh.le hT1)
  have hone : 1 ≤ (q + 1 : ℝ) / h - 1 / (h * T) := by
    have : 1 + 1 / (h : ℝ) ≤ (q + 1) / h := by
      rw [le_div_iff₀ hh, add_mul, one_div, inv_mul_cancel₀ hh.ne']; linarith
    linarith
  refine lt_of_le_of_lt (rho_le (c := (q + 1 : ℝ) / h - 1 / (h * T)) (by linarith) hq
    fun G B hG hB => ?_) (sub_lt_self _ (by positivity))
  have hb0 := hG.card_pos_of_transversal hB.1 (by omega)
  have hb : (0 : ℝ) < #B := by exact_mod_cast hb0
  by_cases hs : ∀ c, ∃ F ∈ G, c ∉ F
  · have hm : #G ≤ q ^ 2 + q + 1 := by
      obtain ⟨F, hF⟩ := hG.nonempty
      have h1 := hG.sum_deg_edge hF
      have h3 : ∑ x ∈ F, deg G x ≤ ∑ _x ∈ F, (q + 1) := sum_le_sum fun x _ => by
        obtain ⟨E, hE, hxE⟩ := hs x
        exact hG.deg_le hE hxE
      rw [sum_const, smul_eq_mul, hG.card_edge F hF] at h3
      nlinarith
    have hbT : #B ≤ T := by
      refine (card_le_card hB.1.1).trans (card_biUnion_le.trans ?_)
      rw [sum_congr rfl fun F hF => show #(id F) = q + 1 from hG.card_edge F hF, sum_const,
        smul_eq_mul]
      exact Nat.mul_le_mul_right _ hm
    have hlt : h * #G + 1 ≤ (q + 1) * #B := by
      refine Nat.succ_le_of_lt (lt_of_le_of_ne (ceiling_nat hG hB.1 h2 hq.le) fun he => hd ?_)
      refine dvd_of_ceiling hG hB.1 h2 hq.le ?_
      rw [div_eq_div_iff hb.ne' hh.ne', mul_comm]
      exact_mod_cast he
    have hlt' : (h : ℝ) * #G + 1 ≤ (q + 1) * #B := by exact_mod_cast hlt
    have h3 : 1 / (h * T : ℝ) ≤ 1 / (h * #B) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hbT) hh.le)
    have h4 : (#G / #B : ℝ) ≤ (q + 1) / h - 1 / (h * #B) := by
      rw [show (q + 1 : ℝ) / h - 1 / (h * #B) = ((q + 1) * #B - 1) / (h * #B) by field_simp,
        div_le_div_iff₀ hb (by positivity)]
      nlinarith
    linarith
  · push Not at hs
    obtain ⟨c, hc⟩ := hs
    refine le_trans ?_ hone
    rw [div_le_one hb]
    exact_mod_cast (hG.lt_of_star hB.1 h2 hc).le

/-! ### The lower bound -/

lemma value_eq (h0 : 0 < h) (hq : 0 < q) :
    (q / h + 1 / q : ℝ) = (q ^ 2 + h : ℕ) / (h * q : ℕ) := by
  have : (0 : ℝ) < h := by exact_mod_cast h0
  have : (0 : ℝ) < q := by exact_mod_cast hq
  push_cast
  field_simp

/-- In a plane of order `q` there are `h` lines through a point, for each `h ≤ q + 1`. -/
lemma exists_lines {P L : Type*} [Fintype P] [Fintype L] [Membership P L] [ProjectivePlane P L]
    (hh : h ≤ ProjectivePlane.order P L + 1) :
    ∃ (o : P) (S : Finset L), #S = h ∧ ∀ l ∈ S, o ∈ l := by
  classical
  obtain ⟨o, -⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (hh.trans (card_lines_through (L := L) o).ge)
  exact ⟨o, S, hc, fun l hl => (mem_filter.1 (hS hl)).2⟩

/-- **The truncated plane.** The `q²` lines avoiding a point `o` have `h`-fold transversal number
`h q`, so their ratio is `q / h`. -/
theorem truncated_plane {P L : Type*} [Fintype P] [Fintype L] [Membership P L]
    [ProjectivePlane P L] [DecidableEq P] (o : P) (hq : h ≤ ProjectivePlane.order P L) :
    IsBlock (ProjectivePlane.order P L + 1) (pencilBlock o (∅ : Finset L)) ∧
      #(pencilBlock o (∅ : Finset L)) = ProjectivePlane.order P L ^ 2 ∧
      tau h (pencilBlock o (∅ : Finset L)) = h * ProjectivePlane.order P L := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq
    ((hq.trans (Nat.le_succ _)).trans (card_lines_through (L := L) o).ge)
  have hoS : ∀ l ∈ S, o ∈ l := fun l hl => (mem_filter.1 (hS hl)).2
  subst hc
  exact ⟨isBlock_pencil, by rw [card_pencilBlock (by simp), card_empty, add_zero],
    by rw [(isMinTransversal_pencil hoS (empty_subset S) hq).tau_eq, card_pencilSet hoS]⟩

/-- **Restoring `h` lines.** Whenever a projective plane of order `q` exists,
`ρ_{q+1,q-h+3} ≥ q / h + 1 / q`. -/
theorem le_rho (hP : PlaneExists q) (h2 : 2 ≤ h) (hq : h < q) :
    (q / h + 1 / q : ℝ) ≤ rho (q + 1) (q - h + 3) := by
  classical
  obtain ⟨P, L, _, _, _, _, rfl⟩ := hP
  obtain ⟨o, S, rfl, hS⟩ := exists_lines (P := P) (L := L) (h := h) (by omega)
  have h1 := ratio_le_rho (isBlock_pencil (o := o) (S := S))
    (isMinTransversal_pencil hS subset_rfl hq.le) h2 hq
  rwa [card_pencilBlock hS, card_pencilSet hS, ← value_eq (by omega) (by omega)] at h1

/-- **The truncated plane is never optimal** (the last question of Problem 10.1). For every prime power `q`, odd or even, and all
`2 ≤ h < q` the ratio `q / h` of the truncated plane is not optimal. -/
theorem truncated_not_optimal (hq : IsPrimePow q) (h2 : 2 ≤ h) (hhq : h < q) :
    (q / h : ℝ) < rho (q + 1) (q - h + 3) := by
  have h1 := le_rho (planeExists_of_isPrimePow hq) h2 hhq
  have h3 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have : (0 : ℝ) < 1 / q := by positivity
  linarith

/-! ### The exact value and the optimal pairs -/

/-- All pairs with ratio at least `q / h + 1 / q`, in natural numbers. -/
lemma large_ratio (hG : IsBlock (q + 1) G) (hB : IsMinTransversal h G B) (h2 : 2 ≤ h) (hq : h < q)
    (hr : q * (q - h) ≤ h ^ 2) (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) :
    (#B = h * q ∧ #G = q ^ 2 + h) ∨ (q = 8 ∧ h = 5 ∧ #G = 64 ∧ #B = 37 ∧ IsArcPair G B) := by
  rcases le_or_gt (h * q) #B with hb | hb
  · exact .inl (eq_of_le_card hG hB h2 hq hR hb)
  · right
    rcases le_or_gt (2 * q) (3 * h) with hm | hm
    · exact (false_of_high hG hB h2 hq hR hb hm).elim
    · obtain ⟨h1, h3⟩ := eq_of_middle hG hB h2 hq hR hb hr hm
      obtain ⟨rfl, rfl, h4⟩ := arc_of_eq hG hB h2 hq hR hb h1 h3 hr hm
      exact ⟨rfl, rfl, h1, by omega, h4⟩

omit [DecidableEq V] in
lemma ratio_ge_iff (hb : 0 < #B) (h0 : 0 < h) (hq : 0 < q) :
    (q / h + 1 / q : ℝ) ≤ #G / #B ↔ #B * (q ^ 2 + h) ≤ #G * (h * q) := by
  have h1 : (0 : ℝ) < (h * q : ℕ) := by exact_mod_cast Nat.mul_pos h0 hq
  have h3 : (0 : ℝ) < #B := by exact_mod_cast hb
  rw [value_eq h0 hq, div_le_div_iff₀ h1 h3, mul_comm]
  exact_mod_cast Iff.rfl

/-- **The upper bound**, with no assumption on the existence of a plane. -/
theorem ratio_le (hG : IsBlock (q + 1) G) (hB : IsMinTransversal h G B) (h2 : 2 ≤ h) (hq : h < q)
    (hr : q * (q - h) ≤ h ^ 2) (hne : ¬(q = 8 ∧ h = 5)) : (#G / #B : ℝ) ≤ q / h + 1 / q := by
  by_contra! hc
  have hb := hG.card_pos_of_transversal hB.1 (by omega)
  rcases large_ratio hG hB h2 hq hr ((ratio_ge_iff hb (by omega) (by omega)).1 hc.le) with h1 | h1
  · rw [h1.1, h1.2, ← value_eq (by omega) (by omega)] at hc
    exact lt_irrefl _ hc
  · exact hne ⟨h1.1, h1.2.1⟩

/-- **The optimal pairs.** In the range `h² ≥ q (q - h)`, except for `(q, h) = (8, 5)`, a block and a
minimum `h`-fold transversal have ratio `q / h + 1 / q` exactly when they arise from a projective
plane of order `q` by the pencil construction. -/
theorem ratio_eq_iff (h2 : 2 ≤ h) (hq : h < q) (hr : q * (q - h) ≤ h ^ 2)
    (hne : ¬(q = 8 ∧ h = 5)) :
    (IsBlock (q + 1) G ∧ IsMinTransversal h G B ∧ (#G / #B : ℝ) = q / h + 1 / q) ↔
      IsPencilPair q h G B := by
  constructor
  · rintro ⟨hG, hB, he⟩
    have hb := hG.card_pos_of_transversal hB.1 (by omega)
    rcases large_ratio hG hB h2 hq hr ((ratio_ge_iff hb (by omega) (by omega)).1 he.ge) with h1 | h1
    · exact isPencilPair_of_eq hG hB h2 hq h1.1 h1.2
    · exact absurd ⟨h1.1, h1.2.1⟩ hne
  · intro hp
    obtain ⟨hG, hB, h1, h3⟩ := hp.spec hq.le
    exact ⟨hG, hB, by rw [h1, h3, ← value_eq (by omega) (by omega)]⟩

/-- **The exact value** for every order of a projective plane in the range. -/
theorem rho_eq (hP : PlaneExists q) (h2 : 2 ≤ h) (hq : h < q) (hr : q * (q - h) ≤ h ^ 2)
    (hne : ¬(q = 8 ∧ h = 5)) : rho (q + 1) (q - h + 3) = q / h + 1 / q :=
  le_antisymm (rho_le (by positivity) hq fun _ _ hG hB => ratio_le hG hB h2 hq hr hne)
    (le_rho hP h2 hq)

/-- The exact value for all odd prime powers in the range. -/
theorem rho_eq_of_odd (hq : IsPrimePow q) (hodd : Odd q) (h2 : 2 ≤ h) (hhq : h < q)
    (hr : q * (q - h) ≤ h ^ 2) : rho (q + 1) (q - h + 3) = q / h + 1 / q :=
  rho_eq (planeExists_of_isPrimePow hq) h2 hhq hr
    (by rintro ⟨rfl, -⟩; exact absurd hodd (by decide))

/-- The range `h² ≥ q (q - h)` is `h ≥ ((√5 - 1) / 2) q`. -/
theorem range_iff (hq : h ≤ q) : q * (q - h) ≤ h ^ 2 ↔ (√5 - 1) / 2 * q ≤ (h : ℝ) := by
  have h1 : (q * (q - h) ≤ h ^ 2) ↔ (q : ℝ) * (q - h) ≤ h ^ 2 := by
    rw [← Nat.cast_sub hq]; exact_mod_cast Iff.rfl
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  have h7 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h8 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  rw [h1]
  have key : (h : ℝ) ^ 2 - q * (q - h) =
      (h - (√5 - 1) / 2 * q) * (h + (√5 + 1) / 2 * q) := by linear_combination (q ^ 2 / 4 : ℝ) * h5
  constructor
  · intro h9
    by_contra! hc
    have h10 : (0 : ℝ) < h + (√5 + 1) / 2 * q := by
      rcases h7.eq_or_lt with h11 | h11
      · rw [← h11, mul_zero] at hc; linarith
      · positivity
    have := mul_neg_of_neg_of_pos (sub_neg.2 hc) h10
    linarith
  · intro h9
    have := mul_nonneg (sub_nonneg.2 h9) (by positivity : (0 : ℝ) ≤ h + (√5 + 1) / 2 * q)
    linarith

/-- **Four petals.** For every order `q ≥ 3` of a projective plane, `ρ_{q+1,4} = q/(q-1) + 1/q`. -/
theorem rho_four (hP : PlaneExists q) (hq : 3 ≤ q) :
    rho (q + 1) 4 = q / (q - 1) + 1 / q := by
  have h1 := rho_eq (h := q - 1) hP (by omega) (by omega)
    (by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [show 3 + s - (3 + s - 1) = 1 by omega, show 3 + s - 1 = s + 2 by omega]
      nlinarith)
    (by omega)
  rw [show q - (q - 1) + 3 = 4 by omega, Nat.cast_sub (by omega)] at h1
  exact_mod_cast h1

/-- The smallest case: `ρ_{4,4} = 11/6`. -/
theorem rho_four_four : rho 4 4 = 11 / 6 := by
  have := rho_four (planeExists_of_isPrimePow Nat.prime_three.isPrimePow) le_rfl
  norm_num at this
  exact this

/-- **A fixed number of petals.** For `k ≥ 4` petals and every order `q ≥ 3 (k - 3)` of a
projective plane the value is exact. -/
theorem rho_fixed_petals {k : ℕ} (hk : 4 ≤ k) (hP : PlaneExists q) (hq : 3 * (k - 3) ≤ q) :
    rho (q + 1) k = q / (q + 3 - k) + 1 / q := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ k)
  rw [Nat.add_sub_cancel_left] at hq
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h1 := rho_eq (h := 2 * u + s) hP (by omega) (by omega)
    (by rw [show 3 * u + s - (2 * u + s) = u by omega]; nlinarith) (by omega)
  rw [show 3 * u + s - (2 * u + s) + 3 = 3 + u by omega] at h1
  rw [h1]
  push_cast
  congr 2
  ring

/-! ### The exception of order eight -/

/-- For `(q, h) = (8, 5)` every ratio is at most `64 / 37`. -/
theorem ratio_le_eight (hG : IsBlock 9 G) (hB : IsMinTransversal 5 G B) :
    (#G / #B : ℝ) ≤ 64 / 37 := by
  by_contra! hc
  have hb := hG.card_pos_of_transversal hB.1 (by omega)
  have hb' : (0 : ℝ) < #B := by exact_mod_cast hb
  have h1 : ((8 : ℕ) / (5 : ℕ) + 1 / (8 : ℕ) : ℝ) ≤ #G / #B := by
    refine le_trans ?_ hc.le; norm_num
  rcases large_ratio (q := 8) hG hB (by omega) (by omega) (by omega)
    ((ratio_ge_iff hb (by omega) (by omega)).1 h1) with h3 | h3
  · rw [h3.1, h3.2] at hc; norm_num at hc
  · rw [h3.2.2.1, h3.2.2.2.1] at hc; norm_num at hc

/-- **The optimal pairs for `(q, h) = (8, 5)`** are those from ten lines of a plane of order eight,
no three of them concurrent. -/
theorem ratio_eq_eight_iff :
    (IsBlock 9 G ∧ IsMinTransversal 5 G B ∧ (#G / #B : ℝ) = 64 / 37) ↔ IsArcPair G B := by
  constructor
  · rintro ⟨hG, hB, he⟩
    have hb := hG.card_pos_of_transversal hB.1 (by omega)
    have h1 : ((8 : ℕ) / (5 : ℕ) + 1 / (8 : ℕ) : ℝ) ≤ #G / #B := by rw [he]; norm_num
    rcases large_ratio (q := 8) hG hB (by omega) (by omega) (by omega)
      ((ratio_ge_iff hb (by omega) (by omega)).1 h1) with h3 | h3
    · rw [h3.1, h3.2] at he; norm_num at he
    · exact h3.2.2.2.2
  · intro hp
    obtain ⟨hG, hB, h1, h3⟩ := hp.spec
    exact ⟨hG, hB, by rw [h1, h3]; norm_num⟩

/-- **The exceptional value** `ρ_{9,6} = 64/37`. It exceeds the value `69/40` of the pencil. -/
theorem rho_eight : rho 9 6 = 64 / 37 ∧ (69 / 40 : ℝ) < 64 / 37 := by
  refine ⟨le_antisymm (rho_le (q := 8) (h := 5) (by norm_num) (by omega)
    fun _ _ hG hB => ratio_le_eight hG hB) ?_, by norm_num⟩
  obtain ⟨G, B, hp⟩ := exists_isArcPair
  obtain ⟨hG, hB, h1, h3⟩ := hp.spec
  refine le_csSup (bddAbove_ratios (q := 8) (h := 5) (by omega) (by omega)) ⟨G, hG, ?_⟩
  rw [hB.tau_eq, h1, h3]; norm_num

/-! ### The linear Turán number of the crown -/

/-- **Lower bound for crowns.** Whenever a projective plane of order `q` exists, linear
`(q + 1)`-uniform hypergraphs on `n` vertices without a `(q - h + 3)`-crown can have
`(q / h + 1 / q) n - O(√n)` edges. -/
theorem exLin_lower (hP : PlaneExists q) (h2 : 2 ≤ h) (hq : h < q) :
    ∃ C : ℝ, ∀ n : ℕ, (q / h + 1 / q : ℝ) * n - C * √n ≤ exLin (q + 1) (q - h + 3) n := by
  classical
  obtain ⟨P, L, _, _, _, _, rfl⟩ := hP
  obtain ⟨o, S, rfl, hS⟩ := exists_lines (P := P) (L := L) (h := h) (by omega)
  have h1 := exists_exLin_lower (k := ProjectivePlane.order P L - #S + 3)
    (isBlock_pencil (o := o) (S := S)) (by omega) (by omega)
    (B := pencilSet o S) (by
      rw [rho_index hq]
      exact (isMinTransversal_pencil hS subset_rfl hq.le).1.2)
  rwa [card_pencilBlock hS, card_pencilSet hS, ← value_eq (by omega) (by omega)] at h1

/-- Minimality among all `h`-fold transversals, whether or not their points lie on edges, is the same
condition. So asking for `B ⊆ points G` in `IsTransversal` does not change `τ_h(G)`. -/
theorem isMinTransversal_iff_forall : IsMinTransversal h G B ↔
    (∀ F ∈ G, h ≤ #(F ∩ B)) ∧ ∀ C : Finset V, (∀ F ∈ G, h ≤ #(F ∩ C)) → #B ≤ #C := by
  have key : ∀ C : Finset V, (∀ F ∈ G, h ≤ #(F ∩ C)) → IsTransversal h G (C ∩ points G) :=
    fun C hC => ⟨inter_subset_right, fun F hF => by
      rw [inter_comm C, ← inter_assoc, inter_eq_left.2 (subset_points hF)]
      exact hC F hF⟩
  refine ⟨fun hB => ⟨hB.1.2, fun C hC => (hB.2 _ (key C hC)).trans (card_le_card inter_subset_left)⟩,
    fun hB => ⟨⟨?_, hB.1⟩, fun C hC => hB.2 C hC.2⟩⟩
  have h1 := hB.2 _ (key B hB.1).2
  exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left h1)

/-- A finite projective plane in any universes, of order `q`, gives `PlaneExists q`. So the choice of
`Type` in `PlaneExists` loses nothing. -/
theorem PlaneExists.of_plane {P : Type*} {L : Type*} [Finite P] [Finite L] [Membership P L]
    [ProjectivePlane P L] : PlaneExists (ProjectivePlane.order P L) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin P
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin L
  let _ : Membership (Fin n) (Fin m) := ⟨fun l p => e.symm p ∈ g.symm l⟩
  have hmem : ∀ (p : Fin n) (l : Fin m), p ∈ l ↔ e.symm p ∈ g.symm l := fun _ _ => Iff.rfl
  let I : ProjectivePlane (Fin n) (Fin m) :=
    { exists_point := fun l => by
        obtain ⟨p, hp⟩ := Nondegenerate.exists_point (P := P) (g.symm l)
        exact ⟨e p, by rwa [hmem, e.symm_apply_apply]⟩
      exists_line := fun p => by
        obtain ⟨l, hl⟩ := Nondegenerate.exists_line (L := L) (e.symm p)
        exact ⟨g l, by rwa [hmem, g.symm_apply_apply]⟩
      eq_or_eq := fun h1 h2 h3 h4 =>
        (Nondegenerate.eq_or_eq (P := P) (L := L) h1 h2 h3 h4).imp
          (fun h => e.symm.injective h) fun h => g.symm.injective h
      mkPoint := fun h => e (HasPoints.mkPoint (P := P) (g.symm.injective.ne h))
      mkPoint_ax := fun h => by
        simpa only [hmem, e.symm_apply_apply] using
          HasPoints.mkPoint_ax (P := P) (g.symm.injective.ne h)
      mkLine := fun h => g (HasLines.mkLine (L := L) (e.symm.injective.ne h))
      mkLine_ax := fun h => by
        simpa only [hmem, g.symm_apply_apply] using
          HasLines.mkLine_ax (L := L) (e.symm.injective.ne h)
      exists_config := by
        obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, h⟩ := ProjectivePlane.exists_config (P := P) (L := L)
        exact ⟨e p₁, e p₂, e p₃, g l₁, g l₂, g l₃, by
          simpa only [hmem, e.symm_apply_apply, g.symm_apply_apply] using h⟩ }
  refine ⟨Fin n, Fin m, inferInstance, inferInstance, inferInstance, I, ?_⟩
  obtain ⟨p, -⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  have h1 := ProjectivePlane.lineCount_eq L p
  have h2 := ProjectivePlane.lineCount_eq (Fin m) (e p)
  have h3 : lineCount (Fin m) (e p) = lineCount L p :=
    Nat.card_congr (g.symm.subtypeEquiv fun l => by rw [hmem, e.symm_apply_apply])
  omega

end RamaniCrownBlocks
