import Conjectures.SudakovDegenerateRamsey.Groups
import Conjectures.SudakovDegenerateRamsey.Layers

/-!
# Many groups of layers of bounded edge span

This gives the bound (B) with integer parameters, collected in `ParamsB`.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph
open EvenPathPackings (DegenerateLE)

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V W : Type*} [Fintype W]

/-- Layer `j` is the layer number `j % g` of the group number `j / g`. -/
def lay (B : ℕ → ℕ → Finset V) (g j : ℕ) : Finset V := B (j / g) (j % g)

section View

variable {G : SimpleGraph V} {d h t g Y k : ℕ} {N : ℝ} {B U : ℕ → ℕ → Finset V}
  {S : ℕ → Finset V} {F : Finset V}

lemma Prepared.lay_nest (hP : Prepared G d h t g Y N k B U S F) (hg : 1 ≤ g) {i j : ℕ} (hij : i < j)
    (hj : j < k * g) : lay B g j ⊆ lay U g i := by
  have hjk : j / g < k := (Nat.div_lt_iff_lt_mul hg).mpr hj
  have hle : i / g ≤ j / g := Nat.div_le_div_right hij.le
  rcases hle.lt_or_eq with h | h
  · exact (hP.B_sub _ hjk _ (Nat.mod_lt _ hg)).trans (hP.nest' _ _ h hjk _ (Nat.mod_lt _ hg))
  · unfold lay
    rw [h]
    refine hP.nest _ hjk _ _ ?_ (Nat.mod_lt _ hg)
    have h1 := Nat.div_add_mod i g
    have h2 := Nat.div_add_mod j g
    rw [h] at h1; omega

/-- The candidates that remain in a layer after all neighbours inside the layer. -/
lemma Prepared.cand_bound (hP : Prepared G d h t g Y N k B U S F) (hg : 1 ≤ g)
    (hTd : (15 * h + 1) * d ≤ 2 * t) {j : ℕ} (hj : j < k * g) :
    (1 / 2 : ℝ) ^ (6 * t) * #(S (j / g)) ≤
      ((1 / 2 : ℝ) ^ (15 * h) / 2) ^ d * ((1 / 2) ^ (2 * t) * #(lay B g j)) := by
  have h1 := hP.B_card (j / g) ((Nat.div_lt_iff_lt_mul hg).mpr hj) (j % g) (Nat.mod_lt _ hg)
  have h3 : (1 / 2 : ℝ) ^ (2 * t) ≤ ((1 / 2 : ℝ) ^ (15 * h) / 2) ^ d := by
    have : (1 / 2 : ℝ) ^ (15 * h) / 2 = (1 / 2) ^ (15 * h + 1) := by rw [pow_succ]; ring
    rw [this, ← pow_mul]; exact half_le hTd
  calc _ = (1 / 2 : ℝ) ^ (2 * t) * ((1 / 2) ^ (2 * t) * ((1 / 2) ^ (2 * t) * #(S (j / g)))) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
    _ ≤ _ := by unfold lay; gcongr

end View

lemma div_span {g a b K : ℕ} (hg : 1 ≤ g) (h : b ≤ a + K) : b / g ≤ a / g + K / g + 1 := by
  have h2 := Nat.div_add_mod a g
  have h3 := Nat.div_add_mod K g
  have h4 := Nat.mod_lt a hg
  have h5 := Nat.mod_lt K hg
  rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul hg]
  nlinarith

/-- The cost of the near neighbours. -/
lemma near_cost {t : ℕ} {M : ℝ} (ht : 1 ≤ t) (hM : 0 ≤ M) :
    ((2 ^ (2 * t) : ℕ) : ℝ) * (4 * ((1 / 2 : ℝ) ^ (10 * (2 * t)) * M)) ≤
      (1 / 2) ^ (6 * t + 2) * M := by
  push_cast
  have h1 : (1 / 2 : ℝ) ^ (10 * (2 * t)) * M ≤ (1 / 2) ^ (8 * t + 4) * M :=
    mul_le_mul_of_nonneg_right (half_le (by omega)) hM
  calc _ ≤ (2 : ℝ) ^ (2 * t) * (4 * ((1 / 2) ^ (8 * t + 4) * M)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((1 / 2) ^ (2 * t) * 2 ^ (2 * t)) * ((1 / 2) ^ (6 * t + 2) * M) := by
        rw [show 8 * t + 4 = 2 * t + (6 * t + 2) + 2 by ring, pow_add _ _ 2, pow_add]; ring
    _ = _ := by rw [half_mul_two, one_mul]

/-- A uniform bound for a score that grows by a factor `2^G` at most `m` times. -/
lemma small_score {G Y m : ℕ} (h : G * m + 1 ≤ Y) : (1 / 2 : ℝ) ^ Y * (2 ^ G) ^ m < 1 := by
  rw [← pow_mul]
  calc _ ≤ (1 / 2 : ℝ) ^ (G * m + 1) * 2 ^ (G * m) :=
        mul_le_mul_of_nonneg_right (half_le h) (by positivity)
    _ = ((1 / 2 : ℝ) ^ (G * m) * 2 ^ (G * m)) * (1 / 2) := by rw [pow_succ]; ring
    _ < 1 := by rw [half_mul_two]; norm_num

/-- The numerical conditions for many groups. The maximum degree is at most `2^X`, an edge spans at
most `K` layers, and `k` groups of `g` layers suffice for the whole graph. -/
structure ParamsB (d h n ℓ X t g b G Y K k : ℕ) : Prop where
  grp : GroupParams d h t g b Y
  hh : 1 ≤ h
  hn : 1 ≤ n
  hℓ : n ≤ 2 ^ ℓ
  ht : 32 * d ≤ 2 ^ t
  hTd : (15 * h + 1) * d ≤ 2 * t
  hK : X + 3 ≤ K * t
  hE : 2 * groupLoss t h ≤ g * t
  hk : ℓ + 2 ≤ k * g * t
  hN : 2 ^ (groupLoss t h * k + groupLoss t h + 20 * t + 1) ≤ n * 2 ^ (200 * t * h)
  hG : X + groupLoss t h * (K / g + 2) + 6 * t + 2 ≤ G
  hY : 4 * d * G + 1 ≤ Y

lemma groupLoss_le {t h : ℕ} (ht : 1 ≤ t) (hh : 1 ≤ h) : groupLoss t h ≤ 46 * (t * h) := by
  have := cutLoss_le (T := 2 * t) (h := h) (by omega)
  have h1 : t ≤ t * h := by nlinarith
  unfold groupLoss; linarith [this, h1]

/-- Few vertices of the target remain when layer `j` is reached, compared to the size `m` of the host
at that time. -/
lemma remaining_le {r : W → ℕ} {t h g L n : ℕ} {N : ℝ}
    (hr : ∀ j, 2 ^ (j * t) * #{v | j ≤ r v} ≤ 2 * n) (hE : 2 * L ≤ g * t)
    (hL : L ≤ 46 * (t * h)) (hth : 1 ≤ t * h) (hN : (n : ℝ) * 2 ^ (200 * (t * h)) ≤ N)
    {i j : ℕ} {m : ℝ} (hij : i * g ≤ j) (hm : N ≤ 2 ^ (L * i + L) * m) :
    (#{w | j ≤ r w} : ℝ) ≤ (1 / 2) ^ (100 * (t * h)) * m := by
  have hrem : ∀ i j, i * g ≤ j → (#{w | j ≤ r w} : ℝ) * 2 ^ (L * (2 * i)) ≤ 2 * n := by
    intro i j hij
    have h1 : 2 ^ (j * t) * #{w | j ≤ r w} ≤ 2 * n := hr j
    have h2 : L * (2 * i) ≤ j * t := by
      calc L * (2 * i) = i * (2 * L) := by ring
        _ ≤ i * (g * t) := Nat.mul_le_mul_left _ hE
        _ = i * g * t := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hij
    have h3 : #{w | j ≤ r w} * 2 ^ (L * (2 * i)) ≤ 2 * n := by
      refine le_trans ?_ h1
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h2)
    exact_mod_cast h3
  refine le_half_mul ?_
  have h1 := hrem i j hij
  have h2 : (n : ℝ) * 2 ^ (200 * (t * h)) ≤ 2 ^ (L * i + L) * m := by exact hN.trans hm
  have h3 : (#{w | j ≤ r w} : ℝ) * 2 ^ (100 * (t * h)) * 2 ^ (L * i + L) ≤
      m * 2 ^ (L * i + L) := by
    calc _ ≤ (#{w | j ≤ r w} : ℝ) * 2 ^ (L * (2 * i) + (200 * (t * h) - 1)) := by
          rw [mul_assoc, ← pow_add]
          have : L * i ≤ L * (2 * i) := Nat.mul_le_mul_left _ (by omega)
          exact mul_le_mul_of_nonneg_left (two_pow_mono (by omega)) (by positivity)
      _ = (#{w | j ≤ r w} : ℝ) * 2 ^ (L * (2 * i)) * 2 ^ (200 * (t * h) - 1) := by
          rw [pow_add]; ring
      _ ≤ 2 * n * 2 ^ (200 * (t * h) - 1) := by gcongr
      _ = n * 2 ^ (200 * (t * h)) := by
          obtain ⟨x, hx⟩ : ∃ x, 200 * (t * h) = x + 1 := ⟨200 * (t * h) - 1, by omega⟩
          rw [hx, Nat.add_sub_cancel, pow_succ]; ring
      _ ≤ _ := by rw [mul_comm m]; exact h2
  exact le_of_mul_le_mul_right h3 (by positivity)

set_option maxHeartbeats 1000000 in
-- The embedding plan has many fields, all proved in one place.
/-- In every host with `n 2^(200th)` vertices there is a monochromatic copy of the target. -/
theorem embeds_manyGroups {H : SimpleGraph W} {d h ℓ X t g b G Y K k : ℕ}
    (hH : DegenerateLE H d) (hX : ∀ v, #(nb H v univ) ≤ 2 ^ X)
    (hp : ParamsB d h (Fintype.card W) ℓ X t g b G Y K k) (G₀ : SimpleGraph V) (Ω : Finset V)
    (hΩ : #Ω = Fintype.card W * 2 ^ (200 * t * h)) :
    ∃ c, ∃ φ : W → V, Function.Injective φ ∧ ∀ v w, H.Adj v w → (hue G₀ c).Adj (φ v) (φ w) := by
  obtain ⟨hgrp, hh, hn, hℓ, ht, hTd, hK, hE, hk, hN, hG, hY⟩ := hp
  have hg := hgrp.hg
  have ht1 := hgrp.ht1
  have hdh := hgrp.hdh
  set n := Fintype.card W
  set L := groupLoss t h
  have hcL : cutLoss (2 * t) h + 1 ≤ L := by
    have : cutLoss (2 * t) h + 2 * t = L := rfl
    omega
  have hL : L ≤ 46 * (t * h) := groupLoss_le ht1 hh
  have hth : t ≤ t * h := Nat.le_mul_of_pos_right _ hh
  have hNr : (#Ω : ℝ) = n * 2 ^ (200 * (t * h)) := by rw [hΩ]; push_cast; rw [mul_assoc]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (2 : ℝ) ^ (L * k + L + 20 * t + 1) ≤ #Ω := by rw [hΩ]; exact_mod_cast hN
  obtain ⟨r, r1, r2, r3, r4⟩ := exists_layers hH hgrp.hd (t := t) (K := K) (Δ := 2 ^ X) hX ht (by
    calc 8 * 2 ^ X = 2 ^ (X + 3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hK)
  obtain ⟨ρ, p1, p2, p3⟩ := exists_rank hH
  obtain ⟨col, hcol⟩ := exists_proper hH
  obtain ⟨k', hk', B, U, S, F, -, hP, hor⟩ := exists_prepared G₀ hgrp (X := Ω) hh k
    (le_trans (two_pow_mono (show L * k + L + 1 ≤ L * k + L + 20 * t + 1 by omega)) hN')
  set N : ℝ := (#Ω : ℝ)
  have hrk : ∀ v, r v < k * g := by
    intro v
    by_contra hv
    have h1 := r4 (k * g)
    have h2 : 1 ≤ #({v | k * g ≤ r v} : Finset W) := card_pos.mpr ⟨v, by simpa using hv⟩
    have h3 : 2 ^ (ℓ + 2) ≤ 2 ^ (k * g * t) := Nat.pow_le_pow_right (by norm_num) hk
    have h4 : 2 ^ (ℓ + 2) = 4 * 2 ^ ℓ := by rw [pow_add]; ring
    have h5 := Nat.mul_le_mul h3 h2
    change _ ≤ 2 * n at h1
    have h6 : 0 < 2 ^ ℓ := by positivity
    omega
  have hor' : ∃ c, ∃ A : Fin (d + 1) → Finset V,
      ∀ v, k' * g ≤ r v → CleanFamily G₀ c F ((1 / 2) ^ (h + 8)) A ∧
        ∀ i, (#F : ℝ) ≤ 2 ^ (cutLoss (2 * t) h + 1) * #(A i) := by
    rcases hor with rfl | ⟨c, A, h1, h2⟩
    · exact ⟨true, fun _ => ∅, fun v hv => absurd (hrk v) (not_lt.mpr hv)⟩
    · exact ⟨c, A, fun _ _ => ⟨h1, h2⟩⟩
  obtain ⟨c, A, hA⟩ := hor'
  refine ⟨c, ?_⟩
  have hused : ∀ i j (m : ℝ), i * g ≤ j → N ≤ 2 ^ (L * i + L) * m →
      (#{w | j ≤ r w} : ℝ) ≤ (1 / 2) ^ (100 * (t * h)) * m := fun i j m hij hm =>
    remaining_le r4 hE hL (by omega) hNr.ge hij hm
  have hSN : ∀ i < k', N ≤ 2 ^ (L * i + L) * #(S i) := fun i hi =>
    (hP.S_card i hi).trans (by
      exact mul_le_mul_of_nonneg_right (two_pow_mono (Nat.add_le_add_left (by omega) _))
        (by positivity))
  have hSbig : ∀ i < k', (2 : ℝ) ^ (20 * t) ≤ #(S i) := by
    intro i hi
    have h1 := hN'.trans (hSN i hi)
    have h2 : (2 : ℝ) ^ (L * i + L) * 2 ^ (20 * t) ≤ 2 ^ (L * k + L + 20 * t + 1) := by
      rw [← pow_add]
      have : L * i ≤ L * k := Nat.mul_le_mul_left _ (by omega)
      exact two_pow_mono (by omega)
    exact le_of_mul_le_mul_left (h2.trans h1) (by positivity)
  have hFbig : (1 : ℝ) ≤ #F := by
    have h1 := hN'.trans hP.F_card
    have h2 : (2 : ℝ) ^ (L * k') ≤ 2 ^ (L * k + L + 20 * t + 1) := by
      have : L * k' ≤ L * k := Nat.mul_le_mul_left _ hk'
      exact two_pow_mono (by omega)
    refine le_of_mul_le_mul_left (a := (2 : ℝ) ^ (L * k')) ?_ (by positivity)
    rw [mul_one]; exact h2.trans h1
  have hFne : F.Nonempty := card_pos.mp (by exact_mod_cast hFbig)
  have hdiv : ∀ {j}, j < k' * g → j / g < k' := fun hj => (Nat.div_lt_iff_lt_mul hg).mpr hj
  have hSne : ∀ i < k', (S i).Nonempty := fun i hi => card_pos.mp (by
    have : (0 : ℝ) < #(S i) := lt_of_lt_of_le (by positivity) (hSbig i hi)
    exact_mod_cast this)
  have hspan : ∀ u v, H.Adj v u → r u / g ≤ r v / g + K / g + 1 :=
    fun u v huv => div_span hg (r3 v u huv)
  let P : Plan (hue G₀ c) H :=
    { C := ∅, φ₀ := fun _ => hFne.choose, E := univ.filter fun v => k' * g ≤ r v
      pos := ρ, ρ := ρ, r := r, J := k' * g
      Bh := lay B g, Uh := lay U g, Sh := fun j => S (j / g)
      T := fun v => if k' * g ≤ r v then F else S (r v / g)
      Q := fun v => A (col v), g := fun _ _ => 0
      a := fun v => if k' * g ≤ r v then 0 else (1 / 2) ^ Y, γ := fun _ => 2 ^ G
      τE := fun v => #(A (col v)) / 2, p := (1 / 2) ^ (15 * h), ε := (1 / 2) ^ (10 * (2 * t))
      t := (1 / 2) ^ (2 * t), d := d, q := 2 ^ (2 * t) }
  have hE : ∀ v, v ∈ P.E ↔ k' * g ≤ r v := fun v =>
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have hE' : ∀ v, v ∉ P.E ↔ r v < k' * g := fun v => by rw [hE, not_le]
  have hTF : ∀ v, k' * g ≤ r v → P.T v = F := fun v hv => ite_eq_left hv
  have hTS : ∀ v, ¬ k' * g ≤ r v → P.T v = S (r v / g) := fun v hv => ite_eq_right hv
  have haS : ∀ v, ¬ k' * g ≤ r v → P.a v = (1 / 2) ^ Y := fun v hv => ite_eq_right hv
  have hCe : ∀ v, v ∉ P.C := fun v => notMem_empty v
  have hsub : ∀ v, P.sub v = ρ v := fun v => by
    unfold Plan.sub; rw [ite_eq_right (hCe v)]; exact ite_self _
  have hs1 : ∀ v, k' * g ≤ r v → P.stage v = 1 := fun v hv => by
    unfold Plan.stage; rw [ite_eq_right (hCe v), ite_eq_left ((hE v).mpr hv)]
  have hfarE : ∀ v, k' * g ≤ r v → ∀ w ∈ P.far v, k' * g ≤ r w ∧ ρ w < ρ v ∧ H.Adj v w := by
    intro v hv w hw
    rw [Plan.far_E ((hE v).mpr hv)] at hw
    simp only [mem_filter, mem_univ, true_and] at hw
    have hsv := hs1 v hv
    by_cases hwE : k' * g ≤ r w
    · have hsw := hs1 w hwE
      have h1 := hw.2
      have h2 := hsub v
      have h3 := hsub w
      unfold Plan.rk at h1
      rw [hsv, hsw, h2, h3] at h1
      exact ⟨hwE, by omega, hw.1⟩
    · exfalso
      have h1 := hw.2
      have h2 := p2 v
      have h3 := hsub v
      have h4 : P.stage w = 2 + (k' * g - r w) :=
        Plan.stage_ord (hCe w) ((hE' w).mpr (not_le.mp hwE))
      unfold Plan.rk at h1
      rw [hsv, h3, h4] at h1
      have h5 := Nat.mul_le_mul_right (Fintype.card W) (Nat.le_add_right 2 (k' * g - r w))
      omega
  have hfar : ∀ v, r v < k' * g → ∀ w ∈ P.far v, H.Adj v w ∧ r v < r w := by
    intro v hv w hw
    rw [Plan.far_ord ((hE' v).mpr hv)] at hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine ⟨hw.1, ?_⟩
    by_cases hwE : k' * g ≤ r w
    · omega
    · have h1 := hw.2
      rw [Plan.stage_ord (notMem_empty _) ((hE' v).mpr hv),
        Plan.stage_ord (notMem_empty _) ((hE' w).mpr (not_le.mp hwE))] at h1
      change 2 + (k' * g - r w) < 2 + (k' * g - r v) at h1
      omega
  have hfarc : ∀ v, r v < k' * g → #(P.far v) < 4 * d := fun v hv =>
    lt_of_le_of_lt (card_le_card fun w hw => by
      have := hfar v hv w hw; simp [this.1, this.2]) (r2 v)
  -- the cost of the scores, for a vertex `u` whose host has size `m`
  have hscore : ∀ u (m : ℝ), 0 ≤ m →
      (∀ v, u ∈ P.far v → (#(P.T v) : ℝ) ≤ 2 ^ (L * (K / g + 2)) * m) →
      ∑ v with v ∉ P.C ∧ u ∈ P.far v, (#(P.T v) : ℝ) / P.γ u ≤ (1 / 2) ^ (6 * t + 2) * m := by
    intro u m hm hT
    have h1 : ∀ v ∈ ({v | v ∉ P.C ∧ u ∈ P.far v} : Finset W), (#(P.T v) : ℝ) / P.γ u ≤
        2 ^ (L * (K / g + 2)) * m / 2 ^ G := fun v hv =>
      div_le_div_of_nonneg_right (hT v (mem_filter.mp hv).2.2) (by positivity)
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h2 : (#({v | v ∉ P.C ∧ u ∈ P.far v} : Finset W) : ℝ) ≤ 2 ^ X := by
      have h3 : ({v | v ∉ P.C ∧ u ∈ P.far v} : Finset W) ⊆ nb H u univ := by
        intro v hv
        have h4 := (mem_filter.mp hv).2.2
        refine mem_nb.mpr ⟨mem_univ _, ?_⟩
        by_cases h5 : k' * g ≤ r v
        · exact (hfarE v h5 u h4).2.2.symm
        · exact (hfar v (not_le.mp h5) u h4).1.symm
      exact_mod_cast (card_le_card h3).trans (hX u)
    have h3 : (1 / 2 : ℝ) ^ G ≤ (1 / 2) ^ (X + L * (K / g + 2) + (6 * t + 2)) := half_le (by omega)
    calc _ ≤ (2 : ℝ) ^ X * (2 ^ (L * (K / g + 2)) * m / 2 ^ G) := by gcongr
      _ = (1 / 2) ^ G * (2 ^ X * 2 ^ (L * (K / g + 2)) * m) := by rw [one_div, inv_pow]; field_simp
      _ ≤ (1 / 2) ^ (X + L * (K / g + 2) + (6 * t + 2)) * (2 ^ X * 2 ^ (L * (K / g + 2)) * m) := by
          gcongr
      _ = ((1 / 2) ^ X * 2 ^ X) * ((1 / 2) ^ (L * (K / g + 2)) * 2 ^ (L * (K / g + 2))) *
          ((1 / 2) ^ (6 * t + 2) * m) := by rw [pow_add, pow_add]; ring
      _ = _ := by rw [half_mul_two, half_mul_two]; ring
  have hPg : P.Good := by
    refine
      { CE := disjoint_empty_left _
        φ₀_inj := by simp [P]
        φ₀_adj := fun v hv => absurd hv (notMem_empty v)
        pos_inj := fun a _ b _ h => p1 h
        pos_lt := fun v _ => p2 v
        ρ_inj := p1
        ρ_lt := p2
        ρ_deg := p3
        r_lt := fun v _ hv => (hE' v).mp hv
        r_deg := r1
        Bh_sub := fun j hj => hP.B_sub _ (hdiv hj) _ (Nat.mod_lt _ hg)
        BU := fun j hj => hP.disj _ (hdiv hj) _ (Nat.mod_lt _ hg)
        Bh_Uh := fun i j hij hj => hP.lay_nest hg hij hj
        dense := fun j hj => hP.dense _ (hdiv hj) c
        Sh_big := fun j hj => ?_
        φ₀_U := fun v hv => absurd hv (notMem_empty v)
        φ₀_Q := fun v hv => absurd hv (notMem_empty v)
        Q_U := fun v hv j hj => ((hA v ((hE v).mp hv)).1.sub _).trans
          (hP.F_sub _ (hdiv hj) _ (Nat.mod_lt _ hg))
        Q_T := fun v hv u hu => ?_
        U_T := fun v _ hv => ?_
        T_ne := fun v _ => ?_
        g_nonneg := fun _ _ => le_rfl
        g_dep := fun _ _ _ _ _ => rfl
        γ_pos := fun _ => by simp only [P]; positivity
        start := fun v _ => ?_
        finishE := fun v hv φ _ hφ _ => ?_
        small := fun v _ hv => ?_
        p_pos := by simp only [P]; positivity
        p_le := pow_le_one₀ (by norm_num) (by norm_num)
        t_nonneg := by simp only [P]; positivity
        ε_pos := by simp only [P]; positivity
        τE_nonneg := fun _ => by simp only [P]; positivity
        room := fun j hj => le_trans ?_ (hP.cand_bound hg hTd hj)
        budgetE := fun u hu => ?_
        budget := fun u _ hu => lt_of_lt_of_le ?_ (hP.cand_bound hg hTd ((hE' u).mp hu)) }
    · refine le_half_mul ?_
      rw [one_mul, show 10 * (2 * t) = 20 * t by ring]; exact hSbig _ (hdiv hj)
    · rw [hTF v ((hE v).mp hv)]; exact (hA v ((hE v).mp hv)).1.sub _
    · have h1 := (hE' v).mp hv
      rw [hTS v (not_le.mpr h1)]
      exact hP.U_sub _ (hdiv h1) _ (Nat.mod_lt _ hg)
    · by_cases h1 : k' * g ≤ r v
      · rw [hTF v h1]; exact hFne
      · rw [hTS v h1]; exact hSne _ (hdiv (not_le.mp h1))
    · rw [show P.C = ∅ from rfl, score_empty]
      by_cases hv : k' * g ≤ r v
      · have h1 : P.f v = fun _ => 0 := ite_eq_left ((hE v).mpr hv)
        have h2 := hTF v hv
        rw [h1, h2, pavg_const (fun _ => hFne)]; exact (ite_eq_left hv).ge
      · have hv' := not_le.mp hv
        have h1 : P.f v = P.bad v := ite_eq_right ((hE' v).mpr hv')
        have h2 := hTS v hv
        have h3 := haS v hv
        rw [h1, h2, h3]
        exact mean_bad (hP.few _ (hdiv hv') _ (Nat.mod_lt _ hg) c) (hSne _ (hdiv hv')) (P.far v)
          ((hfarc v hv').le.trans (by omega))
    · have hv' := (hE v).mp hv
      obtain ⟨hA1, hA2⟩ := hA v hv'
      have hmem : ∀ x ∈ (P.far v).image φ, ∃ j, j ≠ col v ∧ x ∈ A j := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨h1, _, h2⟩ := hfarE v hv' w hw
        have h4 := hφ w hw (notMem_empty w)
        have h5 : P.pool w = A (col w) := ite_eq_left ((hE w).mpr h1)
        rw [h5] at h4
        exact ⟨col w, (hcol v w h2).symm, h4⟩
      have h4 := hA1.com_ge (col v) _ hmem
      have h5 : #((P.far v).image φ) ≤ d := by
        refine card_image_le.trans ((card_le_card fun w hw => ?_).trans (p3 v))
        obtain ⟨_, h1, h2⟩ := hfarE v hv' w hw
        simp [h1, h2]
      have h6 : (#((P.far v).image φ) : ℝ) * (1 / 2) ^ (h + 8) ≤ 1 / 2 := by
        have h7 : (#((P.far v).image φ) : ℝ) ≤ 2 ^ h := by
          have h8 : #((P.far v).image φ) ≤ 2 ^ h := h5.trans ((Nat.le_succ d).trans hdh)
          exact_mod_cast h8
        calc _ ≤ (2 : ℝ) ^ h * (1 / 2) ^ (h + 8) := by gcongr
          _ = ((1 / 2) ^ h * 2 ^ h) * (1 / 2) ^ 8 := by rw [pow_add]; ring
          _ ≤ _ := by rw [half_mul_two]; norm_num
      change (#(A (col v)) : ℝ) / 2 ≤ #(com (hue G₀ c) ((P.far v).image φ) (A (col v)))
      have h7 := mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ #(A (col v)) by positivity)
      linarith
    · have hv' := (hE' v).mp hv
      simp only [show P.C = ∅ from rfl, sdiff_empty]
      have h3 := haS v (not_le.mpr hv')
      rw [h3]
      change _ * ∏ u ∈ P.far v, (2 : ℝ) ^ G < 1
      rw [prod_const]
      refine small_score ?_
      have h4 := Nat.mul_le_mul_left G (hfarc v hv').le
      rw [show G * (4 * d) = 4 * d * G by ring] at h4
      exact (Nat.succ_le_succ h4).trans hY
    · change 4 * ((1 / 2 : ℝ) ^ (10 * (2 * t)) * #(S (j / g))) ≤ _
      have : (1 / 2 : ℝ) ^ (10 * (2 * t)) * #(S (j / g)) ≤ (1 / 2) ^ (6 * t + 2) * #(S (j / g)) :=
        mul_le_mul_of_nonneg_right (half_le (by omega)) (by positivity)
      rw [pow_add (1 / 2 : ℝ) (6 * t) 2] at this
      linarith
    · have hu' := (hE u).mp hu
      obtain ⟨hA1, hA2⟩ := hA u hu'
      set m : ℝ := (#(A (col u)) : ℝ)
      have hFm : (#F : ℝ) ≤ 2 ^ L * m := (hA2 (col u)).trans (by
        have : cutLoss (2 * t) h + 1 ≤ L := by omega
        gcongr; norm_num)
      have hmpos : 0 < m := by
        by_contra hm
        have h1 : (2 : ℝ) ^ L * m ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hm)
        linarith
      have e1 : (#{w ∈ P.E | P.pos w < P.pos u} : ℝ) ≤ (1 / 2) ^ (100 * (t * h)) * m := by
        refine le_trans ?_ (hused k' (k' * g) m le_rfl ?_)
        · exact_mod_cast card_le_card (filter_subset _ _)
        · calc N ≤ 2 ^ (L * k') * #F := hP.F_card
            _ ≤ 2 ^ (L * k') * (2 ^ L * m) := by gcongr
            _ = _ := by rw [pow_add]; ring
      have e2 := hscore u m hmpos.le fun v huv => by
        by_cases hv : k' * g ≤ r v
        · have h2 := hTF v hv
          rw [h2]
          refine hFm.trans ?_
          have : L ≤ L * (K / g + 2) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          gcongr; norm_num
        · have hv' := not_le.mp hv
          have h2 := hTS v hv
          rw [h2]
          have h3 := hspan u v (hfar v hv' u huv).1
          have h4 : k' ≤ r u / g := (Nat.le_div_iff_mul_le hg).mpr hu'
          have h5 : k' - r v / g + 1 ≤ K / g + 2 := by
            revert h3 h4
            generalize r u / g = x
            generalize r v / g = y
            generalize K / g = z
            omega
          calc (#(S (r v / g)) : ℝ) ≤ 2 ^ (L * (k' - r v / g)) * #F := hP.S_F _ (hdiv hv')
            _ ≤ 2 ^ (L * (k' - r v / g)) * (2 ^ L * m) := by gcongr
            _ = 2 ^ (L * (k' - r v / g + 1)) * m := by rw [mul_add, mul_one, pow_add]; ring
            _ ≤ _ := by
              have : L * (k' - r v / g + 1) ≤ L * (K / g + 2) := Nat.mul_le_mul_left _ h5
              gcongr; norm_num
      change _ < m / 2
      have e3 : (1 / 2 : ℝ) ^ (100 * (t * h)) * m ≤ (1 / 2) ^ 3 * m :=
        mul_le_mul_of_nonneg_right (half_le (by omega)) hmpos.le
      have e4 : (1 / 2 : ℝ) ^ (6 * t + 2) * m ≤ (1 / 2) ^ 3 * m :=
        mul_le_mul_of_nonneg_right (half_le (by omega)) hmpos.le
      linarith
    · have hu' := (hE' u).mp hu
      have hi := hdiv hu'
      set m : ℝ := (#(S (r u / g)) : ℝ)
      have hmpos : 0 < m := lt_of_lt_of_le (by positivity) (hSbig _ hi)
      have e1 : (#{w | P.r u ≤ P.r w} : ℝ) ≤ (1 / 2) ^ (6 * t + 2) * m :=
        (hused (r u / g) (r u) m (Nat.div_mul_le_self _ _) (hSN _ hi)).trans
          (mul_le_mul_of_nonneg_right (half_le (by omega)) hmpos.le)
      have e2 := hscore u m hmpos.le fun v huv => by
        by_cases hv : k' * g ≤ r v
        · exact absurd (hfarE v hv u huv).1 (not_le.mpr hu')
        · have hv' := not_le.mp hv
          have h2 := hTS v hv
          rw [h2]
          have h5 := hfar v hv' u huv
          have h3 := hspan u v h5.1
          refine (hP.S_S _ _ (Nat.div_le_div_right h5.2.le) hi).trans ?_
          have : groupLoss t h * (r u / g - r v / g) + cutLoss (2 * t) h ≤ L * (K / g + 2) := by
            have h6 : r u / g - r v / g + 1 ≤ K / g + 2 := by
              revert h3
              generalize r u / g = x
              generalize r v / g = y
              generalize K / g = z
              omega
            calc _ ≤ L * (r u / g - r v / g) + L := Nat.add_le_add_left (by omega) _
              _ = L * (r u / g - r v / g + 1) := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ h6
          gcongr; norm_num
      have e3 : (P.q : ℝ) * (4 * (P.ε * #(P.Sh (P.r u)))) ≤ (1 / 2) ^ (6 * t + 2) * m :=
        near_cost ht1 hmpos.le
      have e4 : (0 : ℝ) < (1 / 2) ^ (6 * t) * m := by positivity
      change _ < (1 / 2 : ℝ) ^ (6 * t) * m
      rw [pow_add (1 / 2 : ℝ) (6 * t) 2] at e1 e2 e3
      linarith
  exact hPg.embeds

/-- The bound (B) with integer parameters. -/
theorem ramsey_le_manyGroups {H : SimpleGraph W} {d h ℓ X t g b G Y K k : ℕ}
    (hH : DegenerateLE H d) (hX : ∀ v, #(nb H v univ) ≤ 2 ^ X)
    (hp : ParamsB d h (Fintype.card W) ℓ X t g b G Y K k) :
    ramsey H ≤ Fintype.card W * 2 ^ (200 * t * h) :=
  ramsey_le fun G₀ => embeds_manyGroups hH hX hp G₀ univ (by simp)

end

end SudakovDegenerateRamsey
