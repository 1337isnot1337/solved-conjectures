import Conjectures.SudakovDegenerateRamsey.OuterTools
import Conjectures.SudakovDegenerateRamsey.ManyGroups

/-!
# Completing the embedding outside the core

The core is already embedded, with a reserve and a small total score. The vertices of large weight go
to the reserve, and the others to the prepared layers.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The numerical conditions for the main theorem. The relative size in the core is `2^(-R)`, and `k`
groups of `g` layers are prepared. -/
structure ParamsC (d h t g b Y k R : ℕ) : Prop where
  grp : GroupParams d h t g b Y
  hh : 1 ≤ h
  ht : 32 * d ≤ 2 ^ t
  hTd : (15 * h + 1) * d ≤ 2 * t
  hE : 2 * groupLoss t h ≤ g * t
  hR : 10 ^ 6 * d ^ 2 ≤ R
  hY : 15000 * (d * R) ≤ Y
  hloss : groupLoss t h * k + groupLoss t h + 6 * t + 2 ≤ R
  hk : 300 * R ≤ k * (g * t)

/-- The score of a vertex `v` outside the core. -/
def outerScore (K : SimpleGraph V) (H : SimpleGraph W) {q : ℕ} (A : Fin q → Finset V) (col : W → Fin q)
    (Bh Uh : ℕ → Finset V) (r : W → ℕ) (C : Finset W) (φ₀ : W → V) (θ : ℝ) (t d : ℕ) (v : W) : ℝ :=
  total (risk K (others A (col v)) (A (col v)) (Uh (r v)) (Bh (r v)) θ ((1 / 2) ^ (2 * t)) (64 * d))
    univ (8 * d) ((nb H v C).image φ₀)

lemma outerScore_nonneg {K : SimpleGraph V} {H : SimpleGraph W} {q : ℕ} {A : Fin q → Finset V}
    {col : W → Fin q} {Bh Uh : ℕ → Finset V} {r : W → ℕ} {C : Finset W} {φ₀ : W → V} {θ : ℝ}
    (hθ : 0 ≤ θ) (t d : ℕ) (v : W) : 0 ≤ outerScore K H A col Bh Uh r C φ₀ θ t d v := by
  unfold outerScore total
  exact sum_nonneg fun ℓ _ => pavg_nonneg fun z _ => risk_nonneg hθ _ _

/-- The total weight of the special vertices is small. -/
lemma special_weight {d R : ℕ} (hd : 1 ≤ d) (hR : 12 ≤ R) {n a : ℝ} (hn : 0 ≤ n)
    (ha : a ≤ n * (1 / 2) ^ (7300 * (d * R))) :
    4 * (2 * ((2 ^ (300 * R) : ℕ) : ℝ) * 2 ^ (305 * R)) ^ (12 * d) * a ≤ n * (1 / 2) ^ (5 * R) := by
  have h1 : 4 * (2 * ((2 ^ (300 * R) : ℕ) : ℝ) * 2 ^ (305 * R)) ^ (12 * d) =
      2 ^ (2 + (1 + 300 * R + 305 * R) * (12 * d)) := by
    push_cast
    rw [pow_add _ 2, pow_mul _ _ (12 * d), pow_add _ _ (305 * R), pow_add _ 1, pow_one]
    norm_num only
  have h2 : 2 + (1 + 300 * R + 305 * R) * (12 * d) + 5 * R ≤ 7300 * (d * R) := by
    have : R ≤ d * R := Nat.le_mul_of_pos_left _ hd
    have : 12 * d ≤ d * R := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hR
    have h3 : (1 + 300 * R + 305 * R) * (12 * d) = 12 * d + 7260 * (d * R) := by ring
    omega
  rw [h1]
  generalize 2 + (1 + 300 * R + 305 * R) * (12 * d) = x at h2 ⊢
  calc (2 : ℝ) ^ x * a ≤ 2 ^ x * (n * (1 / 2) ^ (7300 * (d * R))) := by gcongr
    _ ≤ 2 ^ x * (n * (1 / 2) ^ (x + 5 * R)) := by have := half_le h2; gcongr
    _ = ((1 / 2) ^ x * 2 ^ x) * (n * (1 / 2) ^ (5 * R)) := by rw [pow_add]; ring
    _ = _ := by rw [half_mul_two, one_mul]

set_option maxHeartbeats 1000000 in
-- The embedding plan has many fields, all proved in one place.
/-- **The vertices outside the core.** -/
theorem embeds_outer {G : SimpleGraph V} {H : SimpleGraph W} {d h t g b Y k R k' : ℕ}
    (hH : DegenerateLE H d) (hp : ParamsC d h t g b Y k R)
    (hn : 2 ^ (300 * R) ≤ Fintype.card W)
    (hN : (Fintype.card W : ℝ) * 2 ^ (200 * (t * h)) ≤ #(univ : Finset V)) (hk' : k' ≤ k)
    {r : W → ℕ} (r1 : ∀ v, #{w | H.Adj v w ∧ r v ≤ r w} ≤ 2 ^ (2 * t))
    (r2 : ∀ v, #{w | H.Adj v w ∧ r v < r w} < 4 * d)
    (r4 : ∀ j, 2 ^ (j * t) * #{v | j ≤ r v} ≤ 2 * Fintype.card W)
    {B U : ℕ → ℕ → Finset V} {S : ℕ → Finset V} {F : Finset V}
    (hP : Prepared G d h t g Y #(univ : Finset V) k' B U S F)
    {C : Finset W} (hCr : ∀ v, v ∉ C → r v < k' * g)
    (hCdeg : ∀ v, v ∉ C → #(nb H v univ) ≤ 2 ^ (300 * R))
    (hCcl : ∀ v, v ∉ C → #(nb H v C) < 4 * d)
    {col : W → Fin (d + 1)} (hcol : ∀ v w, H.Adj v w → col v ≠ col w) {c : Bool}
    {A : Fin (d + 1) → Finset V} {b' : ℕ} (hA : HostSets (hue G c) F A ((1 / 2) ^ R) d b')
    {φ₀ : W → V} (φ1 : Set.InjOn φ₀ C) (φ2 : ∀ v ∈ C, φ₀ v ∈ A (col v))
    (φ3 : ∀ v ∈ C, ∀ w ∈ C, H.Adj v w → (hue G c).Adj (φ₀ v) (φ₀ w))
    {Rs : Fin (d + 1) → Finset V} (s1 : ∀ i, Rs i ⊆ A i) (s2 : ∀ v ∈ C, ∀ i, φ₀ v ∉ Rs i)
    (s3 : ∀ i, ∀ r ≤ 12 * d, ∀ y : Fin r → V, (∀ k, y k ∈ others A i) →
      (#(com (hue G c) (univ.image y) (A i)) : ℝ) / (4 * (d + 1 : ℕ)) ≤
        #(com (hue G c) (univ.image y) (Rs i)))
    (hscore : ∑ v ∈ Cᶜ, outerScore (hue G c) H A col (lay B g) (lay U g) r C φ₀
      (((1 / 2) ^ R) ^ 2 * #F) t d v ≤ Fintype.card W * (1 / 2) ^ (7300 * (d * R))) :
    ∃ φ : W → V, Function.Injective φ ∧ ∀ v w, H.Adj v w → (hue G c).Adj (φ v) (φ w) := by
  obtain ⟨hgrp, hh, ht, hTd, hE, hR, hY, hloss, hk⟩ := hp
  have hg := hgrp.hg
  have hd := hgrp.hd
  have ht1 := hgrp.ht1
  set n := Fintype.card W
  set L := groupLoss t h
  have hL : L ≤ 46 * (t * h) := groupLoss_le ht1 hh
  have hth : 1 ≤ t * h := Nat.mul_pos ht1 hh
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_two_pow.trans hn
  have hd2 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
  have hRd : 10 ^ 6 * d ≤ R := by omega
  set N : ℝ := ((#(univ : Finset V) : ℕ) : ℝ)
  have hnN : (n : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by norm_num))) hN
  have hNpos : 0 < N := by linarith
  have hVne : (univ : Finset V).Nonempty := card_pos.mp (Nat.cast_pos.mp hNpos)
  have : Nonempty V := univ_nonempty_iff.mp hVne
  set K := hue G c
  set ξ : ℝ := (1 / 2) ^ R with hξdef
  have hξ : 0 < ξ := by positivity
  have hFN : N ≤ 2 ^ R * #F := hP.F_card.trans (by
    change 2 ^ (L * k') * _ ≤ _
    have : L * k' ≤ L * k := Nat.mul_le_mul_left _ hk'
    exact mul_le_mul_of_nonneg_right (two_pow_mono (by omega)) (by positivity))
  have hdiv : ∀ {j}, j < k' * g → j / g < k' := fun hj => (Nat.div_lt_iff_lt_mul hg).mpr hj
  have hSN : ∀ i < k', N ≤ 2 ^ (L * i + L) * #(S i) := fun i hi =>
    (hP.S_card i hi).trans (by
      have : cutLoss (2 * t) h ≤ L := Nat.le_add_right _ _
      exact mul_le_mul_of_nonneg_right (two_pow_mono (Nat.add_le_add_left this _)) (by positivity))
  have hSR : ∀ i < k', N ≤ 2 ^ R * #(S i) := fun i hi => (hSN i hi).trans (by
    have : L * i ≤ L * k := Nat.mul_le_mul_left _ (by omega)
    exact mul_le_mul_of_nonneg_right (two_pow_mono (by omega)) (by positivity))
  set θ : ℝ := ξ ^ 2 * #F
  have hFpos : (0 : ℝ) < #F := by
    by_contra h
    have h1 : (2 : ℝ) ^ R * #F ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hθ : 0 < θ := by positivity
  set a : W → ℝ := outerScore K H A col (lay B g) (lay U g) r C φ₀ θ t d
  have hrisk := fun v => risk_nonneg (K := K) (O := others A (col v)) (A := A (col v))
    (L := lay U g (r v)) (B := lay B g (r v)) (τ := (1 / 2) ^ (2 * t)) hθ.le (64 * d)
  have ha0 : ∀ v, 0 ≤ a v := outerScore_nonneg hθ.le t d
  have hcmem : ∀ {v}, v ∈ Cᶜ ↔ v ∉ C := mem_compl
  set M := 2 ^ (300 * R)
  have hM : 1 ≤ M := Nat.one_le_two_pow
  set Pf : ℝ := 2 ^ (305 * R)
  have hPf : 1 ≤ Pf := one_le_pow₀ (by norm_num)
  obtain ⟨lam, l1, l2, l3⟩ := exists_lambda (H := H) Cᶜ (D := 12 * d) hM
    (fun v hv => hCdeg v (hcmem.mp hv)) ha0 hPf
  have hl0 : ∀ v, 0 < lam v := fun v => one_pos.trans_le (l1 v)
  have hXsum := l3.trans (special_weight (R := R) hd (by omega) (by positivity) hscore)
  obtain ⟨E, pos, e1, e2, e3, e4, e5, e6, e7⟩ := exists_special hH hd Cᶜ (fun v => (hl0 v).le)
    (Cᶜ.filter fun v => 1 < lam v) (filter_subset _ _) (fun v hvC hv x hx => by
      have h1 := (mem_filter.mp hx).2
      have h2 : ¬ 1 < lam v := fun h => hv (mem_filter.mpr ⟨hvC, h⟩)
      linarith)
  have hEC : ∀ v ∈ E, v ∉ C := fun v hv => hcmem.mp (e2 hv)
  have hl1 : ∀ v, v ∉ C → v ∉ E → lam v = 1 := fun v hvC hvE =>
    le_antisymm (not_lt.mp fun h => hvE (e1 (mem_filter.mpr ⟨hcmem.mpr hvC, h⟩))) (l1 v)
  obtain ⟨ρ, p1, p2, p3⟩ := exists_rank hH
  let fE : W → Finset W := fun v => {w | H.Adj v w ∧ (w ∈ C ∨ w ∈ E ∧ pos w < pos v)}
  let P : Plan K H :=
    { C := C, φ₀ := φ₀, E := E, pos := pos, ρ := ρ, r := r, J := k' * g
      Bh := lay B g, Uh := lay U g, Sh := fun j => S (j / g), T := fun _ => univ
      Q := fun v => Rs (col v)
      g := fun v φ => if (fE v).image φ ⊆ others A (col v) then
        defect θ #(com K ((fE v).image φ) (A (col v))) ^ (64 * d) else 0
      a := a, γ := fun u => Pf * lam u, τE := fun u => θ / (4 * (d + 1 : ℕ)) / lam u
      p := (1 / 2) ^ (15 * h), ε := (1 / 2) ^ (10 * (2 * t)), t := (1 / 2) ^ (2 * t)
      d := d, q := 2 ^ (2 * t) }
  have hγ : ∀ u, 0 < P.γ u := fun u => mul_pos (by positivity) (hl0 u)
  have hsE : ∀ v ∈ E, P.stage v = 1 := fun v hv => by
    unfold Plan.stage
    rw [ite_eq_right (show v ∉ P.C from hEC v hv), ite_eq_left (show v ∈ P.E from hv)]
  have hsO : ∀ v, v ∉ C → v ∉ E → P.stage v = 2 + (k' * g - r v) := fun v h1 h2 =>
    Plan.stage_ord h1 h2
  have hsC : ∀ v ∈ C, P.stage v = 0 := fun v hv => Plan.stage_C hv
  have hsub : ∀ v, P.sub v < n := fun v => by
    unfold Plan.sub; split_ifs with h1 h2
    · exact p2 v
    · exact (e4 v h2).trans_le (card_le_univ E)
    · exact p2 v
  have hrk : ∀ v w, P.rk v < P.rk w → P.stage v ≤ P.stage w := fun v w h => by
    by_contra hcon
    have h1 := hsub w
    have h2 : (P.stage w + 1) * n ≤ P.stage v * n := Nat.mul_le_mul_right _ (not_le.mp hcon)
    have h3 : P.stage v * n + P.sub v < P.stage w * n + P.sub w := h
    rw [add_mul, one_mul] at h2
    omega
  have hfarE : ∀ v ∈ E, P.far v = fE v := by
    intro v hv
    rw [Plan.far_E (show v ∈ P.E from hv)]
    ext w
    simp only [fE, mem_filter, mem_univ, true_and]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hwC : w ∈ C
      · exact .inl hwC
      · right
        have h1 := hrk w v h
        rw [hsE v hv] at h1
        have hwE : w ∈ E := by
          by_contra hwE
          rw [hsO w hwC hwE] at h1; omega
        refine ⟨hwE, ?_⟩
        have h2 : P.stage w * n + P.sub w < P.stage v * n + P.sub v := h
        rw [hsE v hv, hsE w hwE] at h2
        have h3 : ∀ u ∈ E, P.sub u = pos u := fun u hu => by
          unfold Plan.sub
          rw [ite_eq_right (show u ∉ P.C from hEC u hu), ite_eq_left (show u ∈ P.E from hu)]
        rw [h3 v hv, h3 w hwE] at h2
        omega
    · have h0 : P.sub v = pos v := by
        unfold Plan.sub
        rw [ite_eq_right (show v ∉ P.C from hEC v hv), ite_eq_left (show v ∈ P.E from hv)]
      change P.stage w * n + P.sub w < P.stage v * n + P.sub v
      rw [hsE v hv]
      rcases h with h | ⟨h1, h2⟩
      · rw [hsC w h]; have := hsub w; omega
      · have h3 : P.sub w = pos w := by
          unfold Plan.sub
          rw [ite_eq_right (show w ∉ P.C from hEC w h1), ite_eq_left (show w ∈ P.E from h1)]
        rw [hsE w h1, h0, h3]; omega
  have hfarO : ∀ v, v ∉ C → v ∉ E → ∀ w ∈ P.far v, H.Adj v w ∧
      (w ∈ C ∨ w ∈ E ∨ r v < r w) := by
    intro v hvC hvE w hw
    rw [Plan.far_ord (show v ∉ P.E from hvE)] at hw
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hw
    refine ⟨h1, ?_⟩
    by_cases hwC : w ∈ C
    · exact .inl hwC
    by_cases hwE : w ∈ E
    · exact .inr (.inl hwE)
    rw [hsO v hvC hvE, hsO w hwC hwE] at h2
    exact .inr (.inr (by omega))
  have hfar_adj : ∀ v, v ∉ C → ∀ w ∈ P.far v, H.Adj v w := fun v hv w hw => by
    by_cases hvE : v ∈ E
    · rw [hfarE v hvE] at hw; exact (mem_filter.mp hw).2.1
    · exact (hfarO v hv hvE w hw).1
  have hfar_inter : ∀ v, v ∉ C → P.far v ∩ C = nb H v C := by
    intro v hv; ext w
    rw [mem_inter, mem_nb]
    refine ⟨fun h => ⟨h.2, hfar_adj v hv w h.1⟩, fun h => ⟨?_, h.1⟩⟩
    by_cases hvE : v ∈ E
    · rw [hfarE v hvE]; exact mem_filter.mpr ⟨mem_univ _, h.2, .inl h.1⟩
    · rw [Plan.far_ord (show v ∉ P.E from hvE)]
      refine mem_filter.mpr ⟨mem_univ _, h.2, ?_⟩
      rw [hsC w h.1, hsO v hv hvE]; omega
  have hfar_sdiff : ∀ v, v ∉ C → #(P.far v \ C) ≤ 8 * d := by
    intro v hv
    by_cases hvE : v ∈ E
    · refine (card_le_card fun w hw => ?_).trans ((e5 v hvE).trans (by omega))
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hw
      rw [hfarE v hvE] at h1
      obtain ⟨_, h3, h4⟩ := mem_filter.mp h1
      rcases h4 with h4 | h4
      · exact absurd h4 h2
      · exact mem_filter.mpr ⟨h4.1, h3, h4.2⟩
    · have h1 : P.far v \ C ⊆ nb H v E ∪ ({w | H.Adj v w ∧ r v < r w} : Finset W) := fun w hw => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hw
        obtain ⟨h3, h4⟩ := hfarO v hv hvE w h1
        rcases h4 with h4 | h4 | h4
        · exact absurd h4 h2
        · exact mem_union_left _ (mem_nb.mpr ⟨h4, h3⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h3, h4⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 := e7 v (hcmem.mpr hv) hvE
      have h4 := r2 v
      omega
  have hfar_card : ∀ v, v ∉ C → #(P.far v) ≤ 12 * d := fun v hv => by
    have h1 := card_sdiff_add_card_inter (P.far v) C
    rw [hfar_inter v hv] at h1
    have h2 := hfar_sdiff v hv
    have h3 := hCcl v hv
    omega
  have hprod : ∀ v, v ∉ C → P.a v * ∏ u ∈ P.far v \ P.C, P.γ u ≤ lam v ^ (12 * d + 1) / 2 :=
    fun v hv => l2 v (hcmem.mpr hv) _ (fun u hu => hcmem.mpr (mem_sdiff.mp hu).2)
      ((hfar_sdiff v hv).trans (by omega)) fun u hu => hfar_adj v hv u (mem_sdiff.mp hu).1
  -- the cost of the scores
  have hcost : ∀ u, u ∉ C → ∑ v with v ∉ P.C ∧ u ∈ P.far v, (#(P.T v) : ℝ) / P.γ u ≤
      (1 / 2) ^ (5 * R) * N / lam u := by
    intro u hu
    change ∑ v with v ∉ P.C ∧ u ∈ P.far v, N / P.γ u ≤ _
    rw [sum_const, nsmul_eq_mul]
    have h1 : (#({v | v ∉ P.C ∧ u ∈ P.far v} : Finset W) : ℝ) ≤ 2 ^ (300 * R) := by
      have h3 : ({v | v ∉ P.C ∧ u ∈ P.far v} : Finset W) ⊆ nb H u univ := fun v hv => by
        obtain ⟨_, h4, h5⟩ := mem_filter.mp hv
        exact mem_nb.mpr ⟨mem_univ _, (hfar_adj v h4 u h5).symm⟩
      exact_mod_cast (card_le_card h3).trans (hCdeg u hu)
    have h2 := hl0 u
    calc _ ≤ (2 : ℝ) ^ (300 * R) * (N / (Pf * lam u)) := by gcongr
      _ = (1 / 2) ^ (5 * R) * (2 ^ (300 * R) * 2 ^ (5 * R)) * N / (Pf * lam u) := by
          rw [mul_left_comm ((1 / 2 : ℝ) ^ (5 * R)), half_mul_two]; ring
      _ = _ := by
          rw [← pow_add, show 300 * R + 5 * R = 305 * R by ring]
          change _ * Pf * N / (Pf * lam u) = _
          have : Pf ≠ 0 := by positivity
          field_simp
  have hroom : ∀ j < k' * g, 4 * ((1 / 2 : ℝ) ^ (10 * (2 * t)) * #(S (j / g))) ≤
      (1 / 2) ^ (6 * t) * #(S (j / g)) := by
    intro j _
    have : (1 / 2 : ℝ) ^ (10 * (2 * t)) * #(S (j / g)) ≤ (1 / 2) ^ (6 * t + 2) * #(S (j / g)) :=
      mul_le_mul_of_nonneg_right (half_le (by omega)) (by positivity)
    rw [pow_add (1 / 2 : ℝ) (6 * t) 2] at this
    linarith
  have hsmall : ∀ v, v ∉ C → v ∉ E → P.a v * ∏ u ∈ P.far v \ P.C, P.γ u < 1 := fun v h1 h2 => by
    have h3 := hprod v h1
    rw [hl1 v h1 h2, one_pow] at h3
    linarith
  have hstart : ∀ v, v ∉ P.C → score (fun _ => P.T v) (P.f v) P.C P.φ₀ ≤ P.a v := by
    intro v hv
    have h1 := score_le_total (F := risk K (others A (col v)) (A (col v)) (lay U g (r v))
      (lay B g (r v)) θ ((1 / 2) ^ (2 * t)) (64 * d)) (hrisk v) (f := P.f v) (far := P.far v)
      (C := C) (m := 8 * d) (fun φ => ?_) (hfar_sdiff v hv) φ₀
    · rw [hfar_inter v hv] at h1; exact h1
    · unfold risk Plan.f
      by_cases hvE : v ∈ E
      · rw [ite_eq_left (show v ∈ P.E from hvE), hfarE v hvE]
        refine le_add_of_nonneg_right ?_
        split_ifs <;> norm_num
      · rw [ite_eq_right (show v ∉ P.E from hvE)]
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left ?_)
        · unfold Plan.bad
          simp only [image_subset_iff]
          rfl
        · split_ifs
          · exact pow_nonneg (defect_nonneg hθ.le _) _
          · exact le_rfl
  have hfinish : ∀ v ∈ P.E, ∀ φ : W → V, (∀ w ∈ P.C, φ w = P.φ₀ w) →
      (∀ w ∈ P.far v, w ∉ P.C → φ w ∈ P.pool w) →
      P.g v φ ≤ P.a v * ∏ u ∈ P.far v \ P.C, P.γ u →
      P.τE v ≤ #(com K ((P.far v).image φ) (P.Q v)) := by
    intro v hv φ h1 h2 h3
    have hvC := hEC v hv
    have h4 := h3.trans (hprod v hvC)
    have hfv := hfarE v hv
    have h5 : ∀ x ∈ (P.far v).image φ, x ∈ others A (col v) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      refine mem_others.mpr ⟨col w, (hcol v w (hfar_adj v hvC w hw)).symm, ?_⟩
      by_cases hwC : w ∈ C
      · rw [h1 w hwC]; exact φ2 w hwC
      · have h6 := h2 w hw hwC
        rw [hfv] at hw
        have hwE : w ∈ E := by
          rcases (mem_filter.mp hw).2.2 with h | h
          · exact absurd h hwC
          · exact h.1
        rw [show P.pool w = Rs (col w) from ite_eq_left hwE] at h6
        exact s1 _ h6
    have h6 : P.g v φ = defect θ #(com K ((P.far v).image φ) (A (col v))) ^ (64 * d) := by
      rw [hfv] at h5 ⊢
      exact ite_eq_left h5
    rw [h6] at h4
    obtain ⟨y, hy⟩ := exists_tuple ((P.far v).image φ)
    have h7 : #((P.far v).image φ) ≤ 12 * d := card_image_le.trans (hfar_card v hvC)
    have h8 : ∀ k, y k ∈ others A (col v) := fun k =>
      h5 _ (hy ▸ mem_image_of_mem y (mem_univ k))
    have h9 := s3 (col v) _ h7 y h8
    have h10 := ((hA (col v)).2.2 _ h7).1 y h8
    rw [hy] at h9 h10
    have h11 := le_of_defect_pow (card_pos.mpr h10) hθ.le (l1 v) (by omega) h4
    change θ / (4 * (d + 1 : ℕ)) / lam v ≤ #(com K ((P.far v).image φ) (Rs (col v)))
    refine le_trans ?_ h9
    rw [div_right_comm]
    gcongr
  have hbudgetE : ∀ u ∈ P.E, (#{w ∈ P.E | P.pos w < P.pos u} : ℝ)
      + ∑ v with v ∉ P.C ∧ u ∈ P.far v, (#(P.T v) : ℝ) / P.γ u < P.τE u := by
    intro u hu
    have h1 := hcost u (hEC u hu)
    have h2 := hl0 u
    have h3 : (#{w ∈ P.E | P.pos w < P.pos u} : ℝ) ≤ 2 * ((1 / 2) ^ (5 * R) * N) / lam u := by
      have h4 : #{w ∈ P.E | P.pos w < P.pos u} ≤ pos u := by
        have h5 : #{w ∈ P.E | P.pos w < P.pos u} ≤ #(range (pos u)) :=
          card_le_card_of_injOn pos (fun w hw => mem_coe.mpr (mem_range.mpr (mem_filter.mp hw).2))
            (e3.mono fun w hw => (mem_filter.mp hw).1)
        rwa [card_range] at h5
      rw [le_div_iff₀ h2]
      calc _ ≤ (pos u : ℝ) * lam u := by gcongr
        _ ≤ 2 * ∑ x ∈ Cᶜ with 1 < lam x, lam x := e6 u hu
        _ ≤ 2 * (n * (1 / 2) ^ (5 * R)) := by gcongr
        _ ≤ 2 * (N * (1 / 2) ^ (5 * R)) := by gcongr
        _ = _ := by ring
    have h4 : 3 * ((1 / 2) ^ (5 * R) * N) < θ / (4 * (d + 1 : ℕ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have h5 : (12 * (d + 1 : ℕ) : ℝ) < 2 ^ R := by
        have h6 : R < 2 ^ R := Nat.lt_two_pow_self
        have h7 : 12 * (d + 1) < 2 ^ R := by omega
        exact_mod_cast h7
      have h6 : 0 < (1 / 2 : ℝ) ^ (5 * R) * N := by positivity
      calc 3 * ((1 / 2) ^ (5 * R) * N) * (4 * (d + 1 : ℕ)) =
            (1 / 2 : ℝ) ^ (5 * R) * N * (12 * (d + 1 : ℕ)) := by ring
        _ < (1 / 2 : ℝ) ^ (5 * R) * N * 2 ^ R := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ (5 * R) * (2 ^ R * #F) * 2 ^ R := by gcongr
        _ = ((1 / 2) ^ (2 * R) * 2 ^ (2 * R)) * (1 / 2 : ℝ) ^ (3 * R) * #F := by
            rw [show 5 * R = 2 * R + 3 * R by ring, pow_add, show (2 : ℝ) ^ (2 * R) = 2 ^ R * 2 ^ R by
              rw [← pow_add]; congr 1; ring]; ring
        _ ≤ (1 / 2 : ℝ) ^ (2 * R) * #F := by
            rw [half_mul_two, one_mul]
            exact mul_le_mul_of_nonneg_right (half_le (by omega)) (by positivity)
        _ = θ := by simp only [θ, ξ]; rw [← pow_mul, mul_comm R 2]
    change _ < θ / (4 * (d + 1 : ℕ)) / lam u
    have h5 := (div_lt_div_iff_of_pos_right h2).mpr h4
    refine lt_of_le_of_lt (add_le_add h3 h1) (lt_of_le_of_lt (le_of_eq ?_) h5)
    rw [← add_div]; congr 1; ring
  have hbudget : ∀ u, u ∉ P.C → u ∉ P.E → (#{w | P.r u ≤ P.r w} : ℝ)
      + ∑ v with v ∉ P.C ∧ u ∈ P.far v, (#(P.T v) : ℝ) / P.γ u
      + P.q * (4 * (P.ε * #(P.Sh (P.r u)))) < (P.p / 2) ^ P.d * (P.t * #(P.Bh (P.r u))) := by
    intro u hu huE
    have hu' := hCr u hu
    have hi := hdiv hu'
    refine lt_of_lt_of_le ?_ (hP.cand_bound hg hTd hu')
    set m : ℝ := (#(S (r u / g)) : ℝ)
    have hm := hSR _ hi
    have hmpos : 0 < m := by
      by_contra h
      have h1 : (2 : ℝ) ^ R * m ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
      linarith
    have q1 : (#{w | P.r u ≤ P.r w} : ℝ) ≤ (1 / 2) ^ (6 * t + 2) * m :=
      (remaining_le r4 hE hL hth hN (Nat.div_mul_le_self _ _) (hSN _ hi)).trans
        (mul_le_mul_of_nonneg_right (half_le (by
          have : t ≤ t * h := Nat.le_mul_of_pos_right _ hh
          omega)) hmpos.le)
    have q2 := hcost u hu
    rw [hl1 u hu huE, div_one] at q2
    have q2' : (1 / 2 : ℝ) ^ (5 * R) * N ≤ (1 / 2) ^ (6 * t + 2) * m := by
      calc _ ≤ (1 / 2 : ℝ) ^ (5 * R) * (2 ^ R * m) := by gcongr
        _ = ((1 / 2) ^ R * 2 ^ R) * ((1 / 2) ^ (4 * R) * m) := by
            rw [show 5 * R = R + 4 * R by ring, pow_add]; ring
        _ ≤ _ := by
            rw [half_mul_two, one_mul]
            exact mul_le_mul_of_nonneg_right (half_le (by omega)) hmpos.le
    have q3 : (P.q : ℝ) * (4 * (P.ε * #(P.Sh (P.r u)))) ≤ (1 / 2) ^ (6 * t + 2) * m :=
      near_cost ht1 hmpos.le
    have q4 : (0 : ℝ) < (1 / 2) ^ (6 * t) * m := by positivity
    have q5 : (1 / 2 : ℝ) ^ (6 * t + 2) * m = (1 / 2) ^ (6 * t) * m / 4 := by rw [pow_add]; ring
    rw [q5] at q1 q2' q3
    linarith
  have hAF : ∀ i, A i ⊆ F := fun i => (hA i).1
  have hFU : ∀ j < k' * g, F ⊆ lay U g j := fun j hj => hP.F_sub _ (hdiv hj) _ (Nat.mod_lt _ hg)
  have hPg : P.Good :=
    { CE := disjoint_left.mpr fun v h1 h2 => hEC v h2 h1
      φ₀_inj := φ1
      φ₀_adj := φ3
      pos_inj := e3
      pos_lt := fun v hv => (e4 v hv).trans_le (card_le_univ E)
      ρ_inj := p1
      ρ_lt := p2
      ρ_deg := p3
      r_lt := fun v hv _ => hCr v hv
      r_deg := r1
      Bh_sub := fun j hj => hP.B_sub _ (hdiv hj) _ (Nat.mod_lt _ hg)
      BU := fun j hj => hP.disj _ (hdiv hj) _ (Nat.mod_lt _ hg)
      Bh_Uh := fun i j hij hj => hP.lay_nest hg hij hj
      dense := fun j hj => hP.dense _ (hdiv hj) c
      Sh_big := fun j hj => by
        refine le_half_mul ?_
        rw [one_mul]
        have h1 : (2 : ℝ) ^ (300 * R) ≤ n := by exact_mod_cast hn
        have h2 := h1.trans (hnN.trans (hSR _ (hdiv hj)))
        have h3 : (2 : ℝ) ^ R * 2 ^ (10 * (2 * t)) ≤ 2 ^ (300 * R) := by
          rw [← pow_add]; exact two_pow_mono (by omega)
        exact le_of_mul_le_mul_left (h3.trans h2) (by positivity)
      φ₀_U := fun v hv j hj => hFU j hj (hAF _ (φ2 v hv))
      φ₀_Q := fun v hv u _ => s2 v hv _
      Q_U := fun v _ j hj => (s1 _).trans ((hAF _).trans (hFU j hj))
      Q_T := fun _ _ _ _ => subset_univ _
      U_T := fun _ _ _ => subset_univ _
      T_ne := fun _ _ => hVne
      g_nonneg := fun v y => by
        simp only [P]; split_ifs
        · exact pow_nonneg (defect_nonneg hθ.le _) _
        · exact le_rfl
      g_dep := fun v hv y z h => by
        rw [hfarE v hv] at h
        simp only [P]
        rw [image_congr (s := fE v) fun w hw => h w hw]
      γ_pos := hγ
      start := hstart
      finishE := hfinish
      small := hsmall
      p_pos := by simp only [P]; positivity
      p_le := pow_le_one₀ (by norm_num) (by norm_num)
      t_nonneg := by simp only [P]; positivity
      ε_pos := by simp only [P]; positivity
      τE_nonneg := fun v => div_nonneg (div_nonneg hθ.le (by positivity)) (hl0 v).le
      room := fun j hj => (hroom j hj).trans (hP.cand_bound hg hTd hj)
      budgetE := hbudgetE
      budget := hbudget }
  exact hPg.embeds

end

end SudakovDegenerateRamsey
