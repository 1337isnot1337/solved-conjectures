import Conjectures.Erdos84CycleSets.Nodes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Families of links with distinct left endpoints

Section 4 of `ENDPOINTS.md`, for one family of links.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

section

variable {n q L : ℕ} {G : SimpleGraph (Fin n)} {c : ℕ → Fin n} {h s : ℕ} {w : ℕ × ℕ → Fin n}
  {F : Finset (ℕ × ℕ)}

/-- The links stored at a node. -/
def stored (F : Finset (ℕ × ℕ)) (v : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  F.filter fun p => v.1 ≤ p.1 ∧ p.1 ≤ v.2.1 ∧ v.2.1 < p.2 ∧ p.2 ≤ v.2.2

/-- The path lengths realized at a node with at most four stored links. -/
def nodeLens (c : ℕ → Fin n) (h s : ℕ) (w : ℕ × ℕ → Fin n) (F : Finset (ℕ × ℕ))
    (v : ℕ × ℕ × ℕ) : Set ℕ :=
  {ℓ | ∃ X ⊆ stored F v, #X ≤ 4 ∧ ℓ ∈ pathLens c h s w v.1 v.2.2 X}

lemma nodeLens_finite (v : ℕ × ℕ × ℕ) : (nodeLens c h s w F v).Finite := by
  refine (Set.finite_Iio n).subset ?_
  rintro ℓ ⟨X, -, -, p, hp, rfl, -⟩
  simpa using hp.length_lt

/-- A family of intervals which each have `t` path lengths is small. Here any `q / D` links generate
fewer than `q` cycle lengths. -/
lemma Links.card_nodes {D : ℕ} (hL : Links G c h s w F)
    (hfew : ∀ X ⊆ F, #X * D ≤ q → ∀ T : Finset ℕ, (T : Set ℕ) ⊆ cycLens c h s w X → #T < q)
    {N : Finset (ℕ × ℕ × ℕ)} (hN1 : ∀ v ∈ N, 1 ≤ v.1 ∧ v.1 < v.2.2 ∧ v.2.2 ≤ h)
    (hN2 : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → v.2.2 < v'.1 ∨ v'.2.2 < v.1) {t : ℕ}
    (hD1 : 1 ≤ D) (ht : 6400 * D ^ 2 ≤ t) (htq : t ≤ q)
    (hN3 : ∀ v ∈ N, t ≤ (nodeLens c h s w F v).ncard) : #N * t ≤ 10 * q := by
  classical
  set u := Nat.sqrt t with hu
  have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD1
  have hu1 : 80 * D ≤ u := by
    rw [hu, Nat.le_sqrt]
    calc 80 * D * (80 * D) = 6400 * D ^ 2 := by ring
      _ ≤ t := ht
  have hu2 : u * u ≤ t := Nat.sqrt_le t
  have hu3 : t < (u + 1) * (u + 1) := Nat.lt_succ_sqrt t
  set k := 4 * q / t + 1 with hk
  have hk1 : 4 * q < k * t := by
    have := Nat.lt_div_mul_add (a := 4 * q) (b := t) (by omega)
    rw [hk, add_mul]; omega
  have hk2 : k * t ≤ 5 * q := by
    have := Nat.div_mul_le_self (4 * q) t
    rw [hk, add_mul]; omega
  have hmain := hL.intervals (B := k * (4 * (u + 1 + t / (u + 1) + 1)))
    (fun X hX hXc T hT => hfew X hX ((Nat.mul_le_mul_right _ hXc).trans ?_) T hT) (t := t) (k := k) (r := u + 1) (by omega) (by omega)
    (by nlinarith) (Nat.succ_le_succ (Nat.zero_le _)) hk1.le le_rfl
    (N.image fun v => (v.1, v.2.2)) ?_ ?_ ?_
  · rw [card_image_of_injOn] at hmain
    · nlinarith
    · intro v hv v' hv' he
      by_contra hne
      have h1 := hN2 v hv v' hv' hne
      have h2 := hN1 v hv
      have h3 := hN1 v' hv'
      simp only [Prod.mk.injEq] at he
      omega
  · have h1 : t / (u + 1) ≤ u := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hu3)
    refine Nat.le_of_mul_le_mul_left (c := u) ?_ (by omega)
    calc u * (k * (4 * (u + 1 + t / (u + 1) + 1)) * D)
        ≤ u * (k * (4 * (4 * u)) * D) := by gcongr; omega
      _ = 16 * D * (k * (u * u)) := by ring
      _ ≤ 16 * D * (k * t) := by gcongr
      _ ≤ 16 * D * (5 * q) := by gcongr
      _ = 80 * D * q := by ring
      _ ≤ u * q := by gcongr
  · intro v hv
    obtain ⟨v, hv0, rfl⟩ := mem_image.1 hv
    exact hN1 v hv0
  · intro v hv v' hv' hne
    obtain ⟨v, hv0, rfl⟩ := mem_image.1 hv
    obtain ⟨v', hv0', rfl⟩ := mem_image.1 hv'
    exact hN2 v hv0 v' hv0' fun h1 => hne (by rw [h1])
  · intro v hv
    obtain ⟨v, hv0, rfl⟩ := mem_image.1 hv
    refine ⟨(nodeLens_finite (c := c) (h := h) (s := s) (w := w) (F := F) v).toFinset, ?_, ?_⟩
    · rw [← Set.ncard_eq_toFinset_card _ (nodeLens_finite v)]; exact hN3 v hv0
    · intro ℓ hℓ
      rw [Set.Finite.mem_toFinset] at hℓ
      obtain ⟨X, h1, h2, h3⟩ := hℓ
      refine ⟨X, h1.trans (filter_subset _ _), h2, fun p hp => ?_, h3⟩
      have := (mem_filter.1 (h1 hp)).2
      exact ⟨this.1, this.2.2.2⟩

/-- There are at most `q` disjoint intervals that contain a link. -/
lemma NoCertificate.card_depth (hC : NoCertificate n q L (cycleLengths G)) (hq : 1 ≤ q)
    (hL : Links G c h s w F) {N : Finset (ℕ × ℕ × ℕ)}
    (hN : ∀ v ∈ N, ∃ p ∈ F, v.1 ≤ p.1 ∧ p.2 ≤ v.2.2)
    (hN2 : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → v.2.2 < v'.1 ∨ v'.2.2 < v.1) : #N ≤ q := by
  classical
  have h1 : ∀ v, ∃ p, v ∈ N → p ∈ F ∧ v.1 ≤ p.1 ∧ p.2 ≤ v.2.2 := fun v => by
    by_cases hv : v ∈ N
    · obtain ⟨p, hp, h3⟩ := hN v hv
      exact ⟨p, fun _ => ⟨hp, h3⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose g hg using h1
  have hgF : N.image g ⊆ F := image_subset_iff.2 fun v hv => (hg v hv).1
  have h2 := hC.disjoint_links hq (hL.subset hgF) (fun p hp p' hp' hne => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
    obtain ⟨v', hv', rfl⟩ := mem_image.1 hp'
    have h3 := hN2 v hv v' hv' fun h => hne (by rw [h])
    have h4 := (hg v hv).2
    have h5 := (hg v' hv').2
    omega)
  rw [card_image_of_injOn] at h2
  · exact h2.le
  · intro v hv v' hv' he
    by_contra hne
    have h3 := hN2 v hv v' hv' hne
    have h4 := (hg v hv).2
    have h5 := (hg v' hv').2
    have h6 := hL.gap _ (hg v hv).1
    rw [he] at h4 h6
    omega

/-- Links with distinct left endpoints are few. Here `x` is the cube root of `q`. -/
theorem card_links_le (hC : NoCertificate n q L (cycleLengths G)) (hL : Links G c h s w F)
    (hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ))) (hL9 : 9 ≤ L) (hnL : n ≤ 2 ^ L) (hqn : q ≤ n)
    {x : ℝ} (hx : 1 ≤ x) (hxq : x ^ 3 = q) (hlarge : 2 * 10 ^ 6 * (L : ℝ) ^ 16 ≤ x ^ 2) :
    (#F : ℝ) ≤ 10 ^ 11 * L ^ 4 * x ^ 5 := by
  classical
  have hhn : h ≤ n := hL.rim.le_card
  have hhL : h ≤ 2 ^ L := hhn.trans hnL
  have hL1' : (9 : ℝ) ≤ L := by exact_mod_cast hL9
  have hlarge' : 45 * (L : ℝ) ^ 2 ≤ x := by
    have h1 : (45 * (L : ℝ) ^ 2) ^ 2 ≤ x ^ 2 := by
      refine le_trans ?_ hlarge
      have h2 : (L : ℝ) ^ 4 ≤ L ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ q := by rw [← hxq]; exact one_le_pow₀ hx
    exact_mod_cast this
  have hFc : #F < 2 ^ (L + 1) := by
    have h1 : #F ≤ #(Icc 1 h) := card_le_card_of_injOn Prod.fst (fun p hp => by
      have := hL.left p hp
      have := hL.right p hp
      have := hL.gap p hp
      rw [coe_Icc, Set.mem_Icc]; omega) hinj
    rw [Nat.card_Icc] at h1
    rw [pow_succ]; omega
  obtain ⟨N, n1, n2, n3, -⟩ := exists_nodes (L + 1) F 1 h hFc fun p hp =>
    ⟨hL.left p hp, by have := hL.gap p hp; omega, hL.right p hp⟩
  have hsF : ∀ v, stored F v ⊆ F := fun v => filter_subset _ _
  have hNiv : ∀ i, ∀ v ∈ N i, 1 ≤ v.1 ∧ v.1 < v.2.2 ∧ v.2.2 ≤ h := fun i v hv => by
    obtain ⟨h1, h2, p, hp, h3, h4⟩ := n2 i v hv
    have := hL.gap p hp
    exact ⟨h1, by omega, h2⟩
  -- the number of nodes at one depth
  have hNq : ∀ i, #(N i) ≤ q := fun i =>
    hC.card_depth hq1 hL (fun v hv => (n2 i v hv).2.2) (n3 i)
  -- the two bounds at a node
  have hcert : ∀ v, (#(stored F v) : ℝ) ≤ 3 * 10 ^ 9 * L ^ 3 * x ^ 5 := fun v =>
    (hL.subset (hsF v)).node_cert_bound (hinj.mono (coe_subset.2 (hsF v))) (j := v.2.1)
      (fun p hp => ⟨(mem_filter.1 hp).2.2.1, (mem_filter.1 hp).2.2.2.1⟩) (by omega) hhL
      (fun X hX hXc T hT => hC.links hL (hX.trans (hsF v)) hXc hT) hx hxq hlarge'
  have hpath : ∀ i, ∀ v ∈ N i, ∀ y : ℝ, 1 ≤ y → ∀ P : ℕ, (nodeLens c h s w F v).ncard ≤ P →
      y ^ 3 = P → (#(stored F v) : ℝ) ≤ 2 * 10 ^ 6 * L * y ^ 5 := by
    intro i v hv y hy P hP hyP
    have h1 := hNiv i v hv
    refine (hL.subset (hsF v)).node_path_bound (hinj.mono (coe_subset.2 (hsF v))) h1.1 h1.2.2
      (j := v.2.1) (fun p hp => (mem_filter.1 hp).2) (by omega) hhL (fun T hT => ?_) hy hyP
    have h2 := Set.ncard_le_ncard (s := (T : Set ℕ)) (fun ℓ hℓ => hT ℓ hℓ) (nodeLens_finite v)
    rw [Set.ncard_coe_finset] at h2
    exact h2.trans hP
  -- sum over one depth
  have hdepth : ∀ i, (∑ v ∈ N i, (#(stored F v) : ℝ)) ≤ 4 * 10 ^ 10 * L ^ 3 * x ^ 5 := by
    intro i
    set P : ℕ × ℕ × ℕ → ℕ := fun v => (nodeLens c h s w F v).ncard with hP
    have hx5 : 0 < x ^ 5 := by positivity
    set A := (N i).filter fun v => P v < L ^ 9 with hA
    set B := (N i).filter fun v => q ≤ P v with hB
    set D : ℕ → Finset (ℕ × ℕ × ℕ) := fun j =>
      (N i).filter fun v => L ^ 9 ≤ P v ∧ P v < q ∧ 2 ^ j ≤ P v ∧ P v < 2 ^ (j + 1) with hD
    have hcov : N i ⊆ A ∪ B ∪ (range (L + 1)).biUnion D := by
      intro v hv
      rcases lt_or_ge (P v) (L ^ 9) with h1 | h1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hv, h1⟩))
      rcases le_or_gt q (P v) with h2 | h2
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv, h2⟩))
      have h3 : P v ≠ 0 := by
        have : 0 < L ^ 9 := by positivity
        omega
      refine mem_union_right _ (mem_biUnion.2 ⟨Nat.log 2 (P v), ?_, mem_filter.2 ⟨hv, h1, h2,
        Nat.pow_log_le_self 2 h3, Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩)
      rw [mem_range]
      refine Nat.log_lt_of_lt_pow h3 ?_
      rw [pow_succ]; omega
    have hsumA : (∑ v ∈ A, (#(stored F v) : ℝ)) ≤ x ^ 5 := by
      calc (∑ v ∈ A, (#(stored F v) : ℝ)) ≤ ∑ v ∈ A, 2 * 10 ^ 6 * (L : ℝ) ^ 16 := by
            refine sum_le_sum fun v hv => ?_
            obtain ⟨h1, h2⟩ := mem_filter.1 hv
            refine (hpath i v h1 (L ^ 3) (one_le_pow₀ (by linarith)) (L ^ 9) h2.le
              (by push_cast; ring)).trans (le_of_eq (by ring))
        _ = #A * (2 * 10 ^ 6 * (L : ℝ) ^ 16) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ q * x ^ 2 := by
            gcongr
            exact_mod_cast (card_le_card (filter_subset _ _)).trans (hNq i)
        _ = x ^ 5 := by rw [← hxq]; ring
    have hL49 : 6400 * L ^ 4 * 2 ≤ L ^ 9 := by
      calc 6400 * L ^ 4 * 2 = L ^ 4 * 12800 := by ring
        _ ≤ L ^ 4 * 9 ^ 5 := by gcongr; norm_num
        _ ≤ L ^ 4 * L ^ 5 := by gcongr
        _ = L ^ 9 := by ring
    have hqL : 6400 * L ^ 4 ≤ q := by
      have h1 : (6400 * (L : ℝ) ^ 4) ≤ q := by
        rw [← hxq]
        have h2 : (L : ℝ) ^ 4 ≤ L ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h3 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx (by norm_num)
        have h4 : 0 ≤ (L : ℝ) ^ 4 := by positivity
        linarith
      exact_mod_cast h1
    have hsumB : (∑ v ∈ B, (#(stored F v) : ℝ)) ≤ 3 * 10 ^ 10 * L ^ 3 * x ^ 5 := by
      have h1 := hL.card_nodes (D := L ^ 2) (fun X hX hXc T hT => hC.links hL hX hXc hT) (N := B) (fun v hv => hNiv i v (mem_filter.1 hv).1)
        (fun v hv v' hv' => n3 i v (mem_filter.1 hv).1 v' (mem_filter.1 hv').1) (t := q)
        (Nat.one_le_pow _ _ (by omega)) (by rw [← pow_mul]; exact hqL) le_rfl fun v hv => (mem_filter.1 hv).2
      have h2 : #B ≤ 10 := Nat.le_of_mul_le_mul_right h1 (by omega)
      calc (∑ v ∈ B, (#(stored F v) : ℝ)) ≤ ∑ v ∈ B, 3 * 10 ^ 9 * L ^ 3 * x ^ 5 :=
            sum_le_sum fun v _ => hcert v
        _ = #B * (3 * 10 ^ 9 * L ^ 3 * x ^ 5) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 10 * (3 * 10 ^ 9 * L ^ 3 * x ^ 5) := by gcongr; exact_mod_cast h2
        _ = _ := by ring
    have hsumD : ∀ j, (∑ v ∈ D j, (#(stored F v) : ℝ)) ≤ 8 * 10 ^ 7 * L * x ^ 5 := by
      intro j
      rcases (D j).eq_empty_or_nonempty with he | ⟨v₀, hv₀⟩
      · rw [he, sum_empty]; positivity
      obtain ⟨-, e1, e2, e3, e4⟩ := mem_filter.1 hv₀
      rw [pow_succ] at e4
      have h1 := hL.card_nodes (D := L ^ 2) (fun X hX hXc T hT => hC.links hL hX hXc hT) (N := D j) (fun v hv => hNiv i v (mem_filter.1 hv).1)
        (fun v hv v' hv' => n3 i v (mem_filter.1 hv).1 v' (mem_filter.1 hv').1) (t := 2 ^ j)
        (Nat.one_le_pow _ _ (by omega)) (by rw [show (L ^ 2) ^ 2 = L ^ 4 by ring]; omega) (by omega) fun v hv => (mem_filter.1 hv).2.2.2.1
      set z : ℝ := ((2 : ℝ) ^ j) ^ ((1 : ℝ) / 3) with hz
      have hz3 : z ^ 3 = 2 ^ j := by
        rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hz0 : 0 ≤ z := by positivity
      have hzx : z ≤ x := by
        refine (pow_le_pow_iff_left₀ hz0 (by positivity) three_ne_zero).1 ?_
        rw [hz3, hxq]; exact_mod_cast (show 2 ^ j ≤ q by omega)
      have h1' : (#(D j) : ℝ) * z ^ 3 ≤ 10 * x ^ 3 := by
        rw [hz3, hxq]; exact_mod_cast h1
      have h2 : ∀ v ∈ D j, (#(stored F v) : ℝ) ≤ 8 * 10 ^ 6 * L * z ^ 5 := by
        intro v hv
        obtain ⟨k0, k1, k2, k3, k4⟩ := mem_filter.1 hv
        set y : ℝ := (P v : ℝ) ^ ((1 : ℝ) / 3) with hy
        have hy3 : y ^ 3 = P v := by
          rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hPv : 1 ≤ P v := by
          have : 0 < L ^ 9 := by positivity
          omega
        have hy1 : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast hPv) (by norm_num)
        have h3 : y ^ 3 ≤ 2 * z ^ 3 := by
          rw [hy3, hz3]
          have : P v ≤ 2 * 2 ^ j := by rw [pow_succ] at k4; omega
          exact_mod_cast this
        have h4 : y ^ 5 ≤ 4 * z ^ 5 := by
          refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero).1 ?_
          calc (y ^ 5) ^ 3 = (y ^ 3) ^ 5 := by ring
            _ ≤ (2 * z ^ 3) ^ 5 := by gcongr
            _ = 32 * z ^ 15 := by ring
            _ ≤ 64 * z ^ 15 := by gcongr; norm_num
            _ = _ := by ring
        calc (#(stored F v) : ℝ) ≤ 2 * 10 ^ 6 * L * y ^ 5 := hpath i v k0 y hy1 _ le_rfl hy3
          _ ≤ 2 * 10 ^ 6 * L * (4 * z ^ 5) := by gcongr
          _ = _ := by ring
      calc (∑ v ∈ D j, (#(stored F v) : ℝ)) ≤ ∑ v ∈ D j, 8 * 10 ^ 6 * L * z ^ 5 :=
            sum_le_sum h2
        _ = 8 * 10 ^ 6 * L * z ^ 2 * (#(D j) * z ^ 3) := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ 8 * 10 ^ 6 * L * x ^ 2 * (10 * x ^ 3) := by gcongr
        _ = _ := by ring
    have hpos : ∀ v ∈ A ∪ B ∪ (range (L + 1)).biUnion D, v ∉ N i → 0 ≤ (#(stored F v) : ℝ) :=
      fun v _ _ => by positivity
    have hun : ∀ S T : Finset (ℕ × ℕ × ℕ), (∑ v ∈ S ∪ T, (#(stored F v) : ℝ)) ≤
        (∑ v ∈ S, (#(stored F v) : ℝ)) + ∑ v ∈ T, (#(stored F v) : ℝ) := fun S T => by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun v _ => by positivity)
    have hbi : (∑ v ∈ (range (L + 1)).biUnion D, (#(stored F v) : ℝ)) ≤
        ∑ j ∈ range (L + 1), ∑ v ∈ D j, (#(stored F v) : ℝ) := by
      rw [← sum_biUnion]
      · intro j _ j' _ hjj
        refine disjoint_left.2 fun v hv hv' => hjj ?_
        obtain ⟨-, -, -, k3, k4⟩ := mem_filter.1 hv
        obtain ⟨-, -, -, k5, k6⟩ := mem_filter.1 hv'
        have a1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (k3.trans_lt k6)
        have a2 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (k5.trans_lt k4)
        omega
    have hDs : ∑ j ∈ range (L + 1), ∑ v ∈ D j, (#(stored F v) : ℝ) ≤
        (L + 1) * (8 * 10 ^ 7 * L * x ^ 5) := by
      refine (sum_le_sum fun j _ => hsumD j).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have htot := (sum_le_sum_of_subset_of_nonneg hcov hpos).trans ((hun _ _).trans
      (add_le_add_left (hun _ _) _))
    have hL3 : x ^ 5 * (1 + (L + 1) * (8 * 10 ^ 7 * L)) ≤ x ^ 5 * (10 ^ 10 * L ^ 3) := by
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.2 hL1') (sub_nonneg.2 hL1'),
        mul_le_mul_of_nonneg_right hL1' (by positivity : (0 : ℝ) ≤ L ^ 2)]
    nlinarith
  have hcovF : F ⊆ (range (L + 1)).biUnion fun i => (N i).biUnion (stored F) := by
    intro p hp
    obtain ⟨i, hi, v, hv, h1⟩ := n1 p hp
    exact mem_biUnion.2 ⟨i, mem_range.2 hi, mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨hp, h1⟩⟩⟩
  have h1 : (#F : ℝ) ≤ ∑ i ∈ range (L + 1), ∑ v ∈ N i, (#(stored F v) : ℝ) := by
    have h2 := (card_le_card hcovF).trans (card_biUnion_le.trans
      (sum_le_sum fun i _ => card_biUnion_le))
    exact_mod_cast h2
  calc (#F : ℝ) ≤ ∑ _i ∈ range (L + 1), 4 * 10 ^ 10 * (L : ℝ) ^ 3 * x ^ 5 :=
        h1.trans (sum_le_sum fun i _ => hdepth i)
    _ = (L + 1) * (4 * 10 ^ 10 * (L : ℝ) ^ 3 * x ^ 5) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 * L) * (4 * 10 ^ 10 * (L : ℝ) ^ 3 * x ^ 5) := by gcongr; linarith
    _ = 8 * 10 ^ 10 * L ^ 4 * x ^ 5 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Links with distinct right endpoints are few. -/
theorem card_links_le_right (hC : NoCertificate n q L (cycleLengths G)) (hL : Links G c h s w F)
    (hinj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ))) (hL9 : 9 ≤ L) (hnL : n ≤ 2 ^ L) (hqn : q ≤ n)
    {x : ℝ} (hx : 1 ≤ x) (hxq : x ^ 3 = q) (hlarge : 2 * 10 ^ 6 * (L : ℝ) ^ 16 ≤ x ^ 2) :
    (#F : ℝ) ≤ 10 ^ 11 * L ^ 4 * x ^ 5 := by
  have hb : ∀ p ∈ F, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ h := fun p hp =>
    ⟨hL.left p hp, by have := hL.gap p hp; omega, hL.right p hp⟩
  have h1 := card_links_le hC hL.reflect (fun p hp p' hp' he => by
    obtain ⟨r, hr, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    obtain ⟨r', hr', rfl⟩ := mem_image.1 (mem_coe.1 hp')
    have := hb r hr
    have := hb r' hr'
    simp only at he
    rw [hinj hr hr' (by omega)]) hL9 hnL hqn hx hxq hlarge
  rwa [card_image_of_injOn] at h1
  intro p hp p' hp' he
  have := hb p hp
  have := hb p' hp'
  simp only [Prod.mk.injEq] at he
  exact Prod.ext (by omega) (by omega)

end

end Erdos84CycleSets
