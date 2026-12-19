import Conjectures.DaviesKangOccupancy.Squares

/-!
# Davies–Kang occupancy: structure of an extremal instance (`PROOF.md`)
-/

open Finset Filter Topology
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace DaviesKangOccupancy

universe u

variable {V : Type u} [Fintype V]

/-! ### directions -/

/-- a direction supported on three vertices. -/
def dir3 (i j k : V) (a b c : ℝ) : V → ℝ :=
  fun v => (if v = i then a else 0) + (if v = j then b else 0) + (if v = k then c else 0)

theorem dir3_off {i j k v : V} (a b c : ℝ) (hi : v ≠ i) (hj : v ≠ j) (hk : v ≠ k) :
    dir3 i j k a b c v = 0 := by simp [dir3, hi, hj, hk]

theorem dir3_i {i j k : V} (a b c : ℝ) (hij : i ≠ j) (hik : i ≠ k) : dir3 i j k a b c i = a := by
  simp [dir3, hij, hik]

theorem dir3_j {i j k : V} (a b c : ℝ) (hij : i ≠ j) (hjk : j ≠ k) : dir3 i j k a b c j = b := by
  simp [dir3, hij.symm, hjk]

theorem dir3_k {i j k : V} (a b c : ℝ) (hik : i ≠ k) (hjk : j ≠ k) : dir3 i j k a b c k = c := by
  simp [dir3, hik.symm, hjk.symm]

theorem sum_dir3 (i j k : V) (a b c : ℝ) : ∑ v, dir3 i j k a b c v = a + b + c := by
  simp [dir3, sum_add_distrib]

theorem sN_dir3 (G : SimpleGraph V) (i j k : V) (a b c : ℝ) (w : V) :
    sN G (dir3 i j k a b c) w =
      (if i ∈ nb G w then a else 0) + (if j ∈ nb G w then b else 0) +
        (if k ∈ nb G w then c else 0) := by
  simp [sN, dir3, sum_add_distrib]

/-! ### the second-difference test -/

section

variable {G : SimpleGraph V} {x : V → ℝ} {c T : ℝ}

theorem sum_perturb (x h : V → ℝ) (s : ℝ) (hh : ∑ v, h v = 0) :
    ∑ v, (x v + s * h v) = ∑ v, x v := by
  rw [sum_add_distrib, ← mul_sum, hh, mul_zero, add_zero]

theorem second_diff_test
    (hgood : ∀ x' : V → ℝ, (∀ v, 0 < x' v) → ∑ v, x' v ≤ T → c * bnd G x' ≤ occ G x')
    (heq : occ G x = c * bnd G x) (hT : ∑ v, x v ≤ T) (h : V → ℝ) (hh : ∑ v, h v = 0) (t : ℝ)
    (hp : ∀ v, 0 < x v + t * h v) (hm : ∀ v, 0 < x v + (-t) * h v) :
    c * (bnd G (fun v => x v + t * h v) + bnd G (fun v => x v + (-t) * h v) - 2 * bnd G x) ≤
      occ G (fun v => x v + t * h v) + occ G (fun v => x v + (-t) * h v) - 2 * occ G x := by
  have h1 := hgood _ hp (by rw [sum_perturb x h t hh]; exact hT)
  have h2 := hgood _ hm (by rw [sum_perturb x h (-t) hh]; exact hT)
  rw [heq]; linarith

end

/-- the positive second difference of the bound when every term is controlled. -/
theorem bnd2_pos (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 < x v) (h : V → ℝ) {t : ℝ}
    (ht0 : 0 < t) (hp : ∀ v, 0 < x v + t * h v) (hm : ∀ v, 0 < x v + (-t) * h v)
    (hterm : ∀ w, h w = 0 ∨ sN G h w = 0) (hex : ∃ w, h w = 0 ∧ sN G h w ≠ 0) :
    0 < bnd G (fun v => x v + t * h v) + bnd G (fun v => x v + (-t) * h v) - 2 * bnd G x := by
  have hs : ∀ w, 0 ≤ sN G x w := fun w => sN_nonneg (G := G) (fun v => (hx v).le) w
  have hu : ∀ w, 0 < 1 + sN G x w := fun w => by linarith [hs w]
  have h1 : ∀ w, 0 < 1 + sN G x w + t * sN G h w := by
    intro w
    have := sN_nonneg (G := G) (fun v => (hp v).le) w
    rw [sN_lin] at this; linarith
  have h2 : ∀ w, 0 < 1 + sN G x w - t * sN G h w := by
    intro w
    have := sN_nonneg (G := G) (fun v => (hm v).le) w
    rw [sN_lin] at this; linarith
  rw [bnd_second_diff G x h t hu h1 h2]
  have hden : ∀ w, 0 < (1 + sN G x w) * ((1 + sN G x w) ^ 2 - t ^ 2 * sN G h w ^ 2) := by
    intro w
    apply mul_pos (hu w)
    have : (1 + sN G x w) ^ 2 - t ^ 2 * sN G h w ^ 2 =
        (1 + sN G x w + t * sN G h w) * (1 + sN G x w - t * sN G h w) := by ring
    rw [this]; exact mul_pos (h1 w) (h2 w)
  apply sum_pos'
  · intro w _
    apply div_nonneg _ (hden w).le
    rcases hterm w with h0 | h0
    · rw [h0, zero_mul, sub_zero]
      have := (hx w).le
      have : sN G h w * (x w * sN G h w) = x w * sN G h w ^ 2 := by ring
      rw [this]; positivity
    · rw [h0]; simp
  · obtain ⟨w, hw0, hwd⟩ := hex
    refine ⟨w, mem_univ w, div_pos ?_ (hden w)⟩
    rw [hw0, zero_mul, sub_zero]
    have : sN G h w * (x w * sN G h w) = x w * sN G h w ^ 2 := by ring
    rw [this]
    have := hx w
    positivity

/-- small admissible step sizes. -/
theorem exists_small {x : V → ℝ} (hx : ∀ v, 0 < x v) : ∃ t0, 0 < t0 ∧ ∀ v, t0 < x v := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1, one_pos, fun v => (IsEmpty.false v).elim⟩
  · obtain ⟨m, -, hm⟩ := Finset.exists_min_image univ x univ_nonempty
    exact ⟨x m / 2, by linarith [hx m], fun v => by linarith [hm v (mem_univ v), hx m]⟩

theorem feasible {x h : V → ℝ} {t0 t : ℝ} (hx0 : ∀ v, t0 < x v) (hh : ∀ v, |h v| ≤ 1)
    (ht : 0 < t) (ht0 : t < t0) : (∀ v, 0 < x v + t * h v) ∧ ∀ v, 0 < x v + (-t) * h v := by
  constructor <;> intro v <;> have := abs_le.1 (hh v) <;> have := hx0 v
  · nlinarith
  · nlinarith

/-! ### clique directions -/

section clique

variable {G : SimpleGraph V} {x : V → ℝ} {c T : ℝ}

theorem clique_dir_absurd (hx : ∀ v, 0 < x v) (hT : ∑ v, x v ≤ T) (hc : 0 < c)
    (hgood : ∀ x' : V → ℝ, (∀ v, 0 < x' v) → ∑ v, x' v ≤ T → c * bnd G x' ≤ occ G x')
    (heq : occ G x = c * bnd G x) (Q : Finset V) (hQ : IsCliqueF G Q) (h : V → ℝ)
    (hsupp : ∀ v, v ∉ Q → h v = 0) (hsum : ∑ v ∈ Q, h v = 0)
    (hZ : ∑ v ∈ Q, h v * Zv G x v = 0) (hbd : ∀ v, |h v| ≤ 1)
    (hex : ∃ w, w ∉ Q ∧ sN G h w ≠ 0) : False := by
  have hsum' : ∑ v, h v = 0 := by
    rw [← hsum]; symm
    exact sum_subset (subset_univ Q) (fun v _ hv => hsupp v hv)
  obtain ⟨t0, ht0, hx0⟩ := exists_small hx
  set t := min (t0 / 2) 1 with ht_def
  have htp : 0 < t := lt_min (by linarith) one_pos
  have htt : t < t0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨hp, hm⟩ := feasible hx0 hbd htp htt
  have hdiff := second_diff_test hgood heq hT h hsum' t hp hm
  -- the occupancy second difference vanishes
  have hZt : ∀ s : ℝ, Z G (fun v => x v + s * h v) = Z G x := by
    intro s
    rw [Z, S_clique_perturb G x _ _ Q hQ (fun u hu => by simp [hsupp u hu]) (fun _ => True)]
    have : ∑ v ∈ Q, (x v + s * h v - x v) * S G x (fun J => Disjoint J (nb G v) ∧ True)
        (fun J => (fun _ => (1 : ℝ)) (insert v J)) = s * ∑ v ∈ Q, h v * Zv G x v := by
      rw [mul_sum]; apply sum_congr rfl; intro v _
      rw [Zv, S_congr (Q := fun J => Disjoint J (nb G v)) (g := fun _ => 1)
        (fun _ _ => by simp) (fun _ _ _ => rfl)]
      ring
    rw [this, hZ, mul_zero, add_zero]; rfl
  have hYt : ∀ s : ℝ, Y G (fun v => x v + s * h v) = Y G x + s * ∑ v ∈ Q, h v *
      S G x (fun J => Disjoint J (nb G v) ∧ True) (fun J => ((insert v J).card : ℝ)) := by
    intro s
    rw [Y, S_clique_perturb G x _ _ Q hQ (fun u hu => by simp [hsupp u hu]) (fun _ => True),
      mul_sum]
    congr 1; apply sum_congr rfl; intro v _; ring
  have hocc : occ G (fun v => x v + t * h v) + occ G (fun v => x v + (-t) * h v) -
      2 * occ G x = 0 := by
    simp only [occ, hZt, hYt]
    have := Z_pos (G := G) (fun v => (hx v).le)
    field_simp; ring
  have hb := bnd2_pos G hx h htp hp hm ?_ ?_
  · rw [hocc] at hdiff; nlinarith
  · intro w
    by_cases hw : w ∈ Q
    · right; rw [sN]
      rw [← sum_subset (clique_subset_nb hQ hw) (fun v _ hv => hsupp v hv)]; exact hsum
    · left; exact hsupp w hw
  · obtain ⟨w, hw, hd⟩ := hex
    exact ⟨w, hsupp w hw, hd⟩

theorem exists_distinguish {G : SimpleGraph V} {i j : V} (hij : G.Adj i j)
    (hne : nb G i ≠ nb G j) :
    ∃ w, w ≠ i ∧ w ≠ j ∧ ¬ (i ∈ nb G w ↔ j ∈ nb G w) := by
  have : ∃ w, ¬ (w ∈ nb G i ↔ w ∈ nb G j) := by
    by_contra hc; push Not at hc; exact hne (Finset.ext hc)
  obtain ⟨w, hw⟩ := this
  have hi1 : i ∈ nb G i := self_mem_nb G i
  have hi2 : i ∈ nb G j := mem_nb.2 (Or.inr hij.symm)
  have hj1 : j ∈ nb G i := mem_nb.2 (Or.inr hij)
  have hj2 : j ∈ nb G j := self_mem_nb G j
  refine ⟨w, ?_, ?_, ?_⟩
  · rintro rfl; exact hw ⟨fun _ => hi2, fun _ => hi1⟩
  · rintro rfl; exact hw ⟨fun _ => hj2, fun _ => hj1⟩
  · rwa [mem_nb_comm (u := i), mem_nb_comm (u := j)]

theorem dir3_abs_le {i j k : V} {a b c : ℝ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (v : V) : |dir3 i j k a b c v| ≤ 1 := by
  by_cases hvi : v = i
  · subst hvi; rw [dir3_i a b c hij hik]; exact ha
  by_cases hvj : v = j
  · subst hvj; rw [dir3_j a b c hij hjk]; exact hb
  by_cases hvk : v = k
  · subst hvk; rw [dir3_k a b c hik hjk]; exact hc
  rw [dir3_off a b c hvi hvj hvk]; simp

/-- vacancies differ across every edge. -/
theorem edge_vac_ne (hx : ∀ v, 0 < x v) (hT : ∑ v, x v ≤ T) (hc : 0 < c)
    (hgood : ∀ x' : V → ℝ, (∀ v, 0 < x' v) → ∑ v, x' v ≤ T → c * bnd G x' ≤ occ G x')
    (heq : occ G x = c * bnd G x) (htw : ∀ i j, G.Adj i j → nb G i ≠ nb G j)
    {i j : V} (hij : G.Adj i j) : vac G x i ≠ vac G x j := by
  intro he
  have hne : i ≠ j := G.ne_of_adj hij
  have hZ := Z_pos (G := G) (fun v => (hx v).le)
  have hZv : Zv G x i = Zv G x j := by
    have : Zv G x i / Z G x = Zv G x j / Z G x := he
    field_simp at this; linarith
  obtain ⟨w, hwi, hwj, hw⟩ := exists_distinguish hij (htw i j hij)
  refine clique_dir_absurd hx hT hc hgood heq {i, j} ?_ (dir3 i j j 1 (-1) 0) ?_ ?_ ?_ ?_ ?_
  · intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hij
    · exact hij.symm
    · exact (huv rfl).elim
  · intro v hv
    simp only [mem_insert, mem_singleton, not_or] at hv
    simp [dir3, hv.1, hv.2]
  · rw [sum_pair hne]; simp [dir3, hne, hne.symm]
  · rw [sum_pair hne]; simp [dir3, hne, hne.symm, hZv]
  · intro v; simp only [dir3]; split_ifs <;> norm_num
  · refine ⟨w, by simp [hwi, hwj], ?_⟩
    rw [sN_dir3]
    by_cases hi : i ∈ nb G w <;> by_cases hj : j ∈ nb G w <;> simp_all

end clique

/-! ### no strict betweenness along a path -/

section path

variable {G : SimpleGraph V} {x : V → ℝ} {c T : ℝ}

theorem mobius_gap {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) :
    x * (1 / u - 1 / (u + y)) < x * y * (1 / u ^ 2) := by
  have e : x * (1 / u - 1 / (u + y)) = x * y / (u * (u + y)) := by
    field_simp; ring
  rw [e, ← div_eq_mul_one_div]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  nlinarith

theorem edge_alg {Z Y E1 Ec p c A B a b : ℝ} (hZ : 0 < Z) (hZp : 0 < Z - p * E1)
    (hE1 : 0 ≤ E1) (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b)
    (h : Y / Z - (Y - p * Ec) / (Z - p * E1) ≤ c * (A + B)) (hA : A < p * a) (hB : B < p * b) :
    (Ec * Z - E1 * Y) / (Z * Z) < c * (a + b) := by
  have e : Y / Z - (Y - p * Ec) / (Z - p * E1) = p * ((Ec * Z - E1 * Y) / (Z * (Z - p * E1))) := by
    field_simp; ring
  rw [e] at h
  have h2 : p * ((Ec * Z - E1 * Y) / (Z * (Z - p * E1))) < p * (c * (a + b)) := by
    have : c * (A + B) < c * (p * a + p * b) := by
      apply mul_lt_mul_of_pos_left _ hc; linarith
    nlinarith
  have h3 := lt_of_mul_lt_mul_left h2 hp.le
  have hab : 0 < c * (a + b) := mul_pos hc (by linarith)
  by_cases hN : Ec * Z - E1 * Y ≤ 0
  · have : (Ec * Z - E1 * Y) / (Z * Z) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hN (by positivity)
    linarith
  · push Not at hN
    have h4 : (Ec * Z - E1 * Y) / (Z * Z) ≤ (Ec * Z - E1 * Y) / (Z * (Z - p * E1)) := by
      apply div_le_div_of_nonneg_left hN.le (by positivity)
      have : 0 ≤ p * E1 := by positivity
      nlinarith
    linarith

theorem path_absurd (hx : ∀ v, 0 < x v) (hT : ∑ v, x v ≤ T) (hc : 0 < c)
    (hgood : ∀ x' : V → ℝ, (∀ v, 0 < x' v) → ∑ v, x' v ≤ T → c * bnd G x' ≤ occ G x')
    (heq : occ G x = c * bnd G x) {i j k : V} (hij : G.Adj i j) (hjk : G.Adj j k)
    (hik : ¬ G.Adj i k) (hik' : i ≠ k)
    (hplus : c * bnd (addEdge G i k) x ≤ occ (addEdge G i k) x)
    {hi hk : ℝ} (hi0 : 0 < hi) (hk0 : 0 < hk) (hs : hi + hk = 1)
    (hvac : hi * vac G x i - vac G x j + hk * vac G x k = 0) : False := by
  have hne_ij : i ≠ j := G.ne_of_adj hij
  have hne_jk : j ≠ k := G.ne_of_adj hjk
  have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
  set h := dir3 i j k hi (-1) hk with h_def
  have hdi : h i = hi := dir3_i _ _ _ hne_ij hik'
  have hdj : h j = -1 := dir3_j _ _ _ hne_ij hne_jk
  have hdk : h k = hk := dir3_k _ _ _ hik' hne_jk
  have hoff : ∀ u, u ≠ i → u ≠ j → u ≠ k → h u = 0 := fun u a b c => dir3_off _ _ _ a b c
  have hsum : ∑ v, h v = 0 := by rw [h_def, sum_dir3]; linarith
  have hbd : ∀ v, |h v| ≤ 1 := dir3_abs_le hne_ij hik' hne_jk
    (by rw [abs_le]; constructor <;> linarith) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
  have hZ := Z_pos (G := G) hx0
  set Z0 := Z G x
  set Y0 := Y G x
  have hZ0 : hi * Ev G x i (fun _ => 1) - Ev G x j (fun _ => 1) + hk * Ev G x k (fun _ => 1) = 0 := by
    have e : ∀ v, Ev G x v (fun _ => 1) = vac G x v * Z0 := by
      intro v; change Zv G x v = Zv G x v / Z G x * Z G x; exact (div_mul_cancel₀ _ hZ.ne').symm
    rw [e, e, e]; linear_combination Z0 * hvac
  set E1 := Eik G x i k (fun _ => 1) with hE1d
  set Ec := Eik G x i k (fun I => (I.card : ℝ)) with hEcd
  set L := hi * Ev G x i (fun I => (I.card : ℝ)) - Ev G x j (fun I => (I.card : ℝ)) +
    hk * Ev G x k (fun I => (I.card : ℝ))
  have hE1 : 0 ≤ E1 := S_nonneg hx0 (fun _ _ _ => zero_le_one)
  have hZt : ∀ t : ℝ, Z G (fun v => x v + t * h v) = Z0 + t ^ 2 * (hi * hk * E1) := by
    intro t
    rw [Z, S_path_perturb G x _ _ hij hjk hik hik' (fun u a b c => by simp [hoff u a b c])]
    rw [hdi, hdj, hdk, show S G x (fun _ => True) (fun _ => 1) = Z0 from rfl, ← hE1d]
    linear_combination t * hZ0
  have hYt : ∀ t : ℝ, Y G (fun v => x v + t * h v) = Y0 + t * L + t ^ 2 * (hi * hk * Ec) := by
    intro t
    rw [Y, S_path_perturb G x _ _ hij hjk hik hik' (fun u a b c => by simp [hoff u a b c])]
    rw [hdi, hdj, hdk, show S G x (fun _ => True) (fun I => (I.card : ℝ)) = Y0 from rfl, ← hEcd]
    ring
  set K := hi * hk * E1
  set K' := hi * hk * Ec
  have hK : 0 ≤ K := by positivity
  -- the bound's second-difference terms
  set u : V → ℝ := fun w => 1 + sN G x w
  set d : V → ℝ := fun w => sN G h w
  have hu : ∀ w, 0 < u w := fun w => by
    have := sN_nonneg (G := G) hx0 w; simp only [u]; linarith
  set Φ : ℝ → ℝ := fun t => (K' * Z0 - K * Y0) / (Z0 * (Z0 + t ^ 2 * K)) -
    c * ∑ w, d w * (x w * d w - h w * u w) / (u w * (u w ^ 2 - t ^ 2 * d w ^ 2)) with hΦ
  -- feasibility of small steps gives Φ ≥ 0
  obtain ⟨t0, ht0, hxt0⟩ := exists_small hx
  have hΦpos : ∀ t, 0 < t → t < t0 → 0 ≤ Φ t := by
    intro t ht htt
    obtain ⟨hp, hm⟩ := feasible hxt0 hbd ht htt
    have hdiff := second_diff_test hgood heq hT h hsum t hp hm
    have h1 : ∀ w, 0 < 1 + sN G x w + t * sN G h w := by
      intro w
      have := sN_nonneg (G := G) (fun v => (hp v).le) w
      rw [sN_lin] at this; linarith
    have h2 : ∀ w, 0 < 1 + sN G x w - t * sN G h w := by
      intro w
      have := sN_nonneg (G := G) (fun v => (hm v).le) w
      rw [sN_lin] at this; linarith
    rw [bnd_second_diff G x h t hu h1 h2] at hdiff
    have hocc : occ G (fun v => x v + t * h v) + occ G (fun v => x v + (-t) * h v) -
        2 * occ G x = 2 * t ^ 2 * ((K' * Z0 - K * Y0) / (Z0 * (Z0 + t ^ 2 * K))) := by
      simp only [occ, hZt, hYt]
      change (Y0 + t * L + t ^ 2 * K') / (Z0 + t ^ 2 * K) +
        (Y0 + -t * L + (-t) ^ 2 * K') / (Z0 + (-t) ^ 2 * K) - 2 * (Y0 / Z0) = _
      have : 0 < Z0 + t ^ 2 * K := by positivity
      rw [neg_sq]
      field_simp; ring
    have hb : ∑ w, 2 * t ^ 2 * (sN G h w * (x w * sN G h w - h w * (1 + sN G x w))) /
        ((1 + sN G x w) * ((1 + sN G x w) ^ 2 - t ^ 2 * sN G h w ^ 2)) =
        2 * t ^ 2 * ∑ w, d w * (x w * d w - h w * u w) / (u w * (u w ^ 2 - t ^ 2 * d w ^ 2)) := by
      rw [mul_sum]; apply sum_congr rfl; intro w _; rw [mul_div_assoc]
    rw [hocc, hb] at hdiff
    have : 0 < 2 * t ^ 2 := by positivity
    simp only [hΦ]
    nlinarith
  -- Φ is continuous at 0
  have hcont : ContinuousAt Φ 0 := by
    apply ContinuousAt.sub
    · apply ContinuousAt.div continuousAt_const (by fun_prop)
      simp; exact hZ.ne'
    · apply ContinuousAt.mul continuousAt_const
      apply tendsto_finsetSum
      intro w _
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      have := hu w
      simp; positivity
  -- Φ(0) < 0
  have hd_i : d i = -hk := by
    simp only [d]; rw [h_def, sN_dir3]
    have a1 : i ∈ nb G i := self_mem_nb G i
    have a2 : j ∈ nb G i := mem_nb.2 (Or.inr hij)
    have a3 : k ∉ nb G i := by
      rw [mem_nb]; rintro (h' | h'); exact hik' h'.symm; exact hik h'
    simp [a1, a2, a3]; linarith
  have hd_k : d k = -hi := by
    simp only [d]; rw [h_def, sN_dir3]
    have a1 : i ∉ nb G k := by
      rw [mem_nb]; rintro (h' | h'); exact hik' h'; exact hik h'.symm
    have a2 : j ∈ nb G k := mem_nb.2 (Or.inr hjk.symm)
    have a3 : k ∈ nb G k := self_mem_nb G k
    simp [a1, a2, a3]; linarith
  have hd_j : d j = 0 := by
    simp only [d]; rw [h_def, sN_dir3]
    have a1 : i ∈ nb G j := mem_nb.2 (Or.inr hij.symm)
    have a2 : j ∈ nb G j := self_mem_nb G j
    have a3 : k ∈ nb G j := mem_nb.2 (Or.inr hjk)
    simp [a1, a2, a3]; linarith
  have hR0 : hi * hk * (1 / u i ^ 2 + 1 / u k ^ 2) ≤
      ∑ w, d w * (x w * d w - h w * u w) / (u w * (u w ^ 2 - 0 ^ 2 * d w ^ 2)) := by
    have e : ∀ w, d w * (x w * d w - h w * u w) / (u w * (u w ^ 2 - 0 ^ 2 * d w ^ 2)) =
        x w * d w ^ 2 / u w ^ 3 - h w * d w / u w ^ 2 := by
      intro w; have := (hu w).ne'; field_simp; ring
    simp_rw [e]
    rw [sum_sub_distrib]
    have e2 : ∀ w, h w * d w / u w ^ 2 = (if w = i then hi * d w / u w ^ 2 else 0) +
        (if w = j then -(d w / u w ^ 2) else 0) + (if w = k then hk * d w / u w ^ 2 else 0) := by
      intro w
      by_cases a : w = i
      · rw [a]; simp [hdi, hne_ij, hik']
      by_cases b : w = j
      · rw [b]; simp [hdj, hne_jk, Ne.symm hne_ij]; ring
      by_cases c' : w = k
      · rw [c']; simp [hdk, Ne.symm hik', Ne.symm hne_jk]
      simp [hoff w a b c', a, b, c']
    simp_rw [e2]
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, if_true]
    rw [hd_i, hd_j, hd_k]
    have : 0 ≤ ∑ w, x w * d w ^ 2 / u w ^ 3 := by
      apply sum_nonneg; intro w _; have := hu w; have := hx0 w; positivity
    have e3 : hi * -hk / u i ^ 2 + -(0 / u j ^ 2) + hk * -hi / u k ^ 2 =
        -(hi * hk * (1 / u i ^ 2 + 1 / u k ^ 2)) := by ring
    linarith
  -- the edge-addition inequality
  have hedge : (Ec * Z0 - E1 * Y0) / (Z0 * Z0) < c * (1 / u i ^ 2 + 1 / u k ^ 2) := by
    have hZp : Z (addEdge G i k) x = Z0 - x i * x k * E1 := S_addEdge G x _ hik hik'
    have hYp : Y (addEdge G i k) x = Y0 - x i * x k * Ec := S_addEdge G x _ hik hik'
    have hZp0 : 0 < Z (addEdge G i k) x := Z_pos hx0
    have hbp := bnd_addEdge G x hik hik'
    apply edge_alg hZ (by rw [← hZp]; exact hZp0) hE1 (mul_pos (hx i) (hx k)) hc
      (by have := hu i; positivity) (by have := hu k; positivity)
      (A := x i * (1 / (1 + sN G x i) - 1 / (1 + sN G x i + x k)))
      (B := x k * (1 / (1 + sN G x k) - 1 / (1 + sN G x k + x i)))
    · have : occ G x - occ (addEdge G i k) x ≤ c * (bnd G x - bnd (addEdge G i k) x) := by
        rw [heq]; linarith
      rw [hbp] at this
      simp only [occ, hZp, hYp] at this
      linarith
    · exact mobius_gap (hx i) (hx k) (hu i)
    · have := mobius_gap (hx k) (hx i) (hu k)
      linarith [mul_comm (x i) (x k)]
  have hΦ0 : Φ 0 < 0 := by
    simp only [hΦ]
    have e : (K' * Z0 - K * Y0) / (Z0 * (Z0 + 0 ^ 2 * K)) =
        hi * hk * ((Ec * Z0 - E1 * Y0) / (Z0 * Z0)) := by
      simp only [K, K']; ring_nf
    rw [e]
    have hhk : 0 < hi * hk := mul_pos hi0 hk0
    have := mul_lt_mul_of_pos_left hedge hhk
    have := mul_le_mul_of_nonneg_left hR0 hc.le
    nlinarith
  -- contradiction
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Φ t < 0 ∧ t < t0 ∧ 0 < t := by
    refine ((hcont.eventually (gt_mem_nhds hΦ0)).filter_mono nhdsWithin_le_nhds).and ?_
    refine (((gt_mem_nhds ht0)).filter_mono nhdsWithin_le_nhds).and ?_
    exact self_mem_nhdsWithin
  obtain ⟨t, hΦt, htt, ht⟩ := hev.exists
  linarith [hΦpos t ht htt]

theorem no_between (hx : ∀ v, 0 < x v) (hT : ∑ v, x v ≤ T) (hc : 0 < c)
    (hgood : ∀ (G' : SimpleGraph V) (x' : V → ℝ), (∀ v, 0 < x' v) → ∑ v, x' v ≤ T →
      c * bnd G' x' ≤ occ G' x')
    (heq : occ G x = c * bnd G x) (htw : ∀ i j, G.Adj i j → nb G i ≠ nb G j)
    {i j k : V} (hij : G.Adj i j) (hjk : G.Adj j k) (hik' : i ≠ k)
    (h1 : vac G x i < vac G x j) (h2 : vac G x j < vac G x k) : False := by
  have hne_ij : i ≠ j := G.ne_of_adj hij
  have hne_jk : j ≠ k := G.ne_of_adj hjk
  set ai := vac G x i
  set aj := vac G x j
  set ak := vac G x k
  have hd : 0 < ak - ai := by linarith
  set hi := (ak - aj) / (ak - ai) with hhi
  set hk := (aj - ai) / (ak - ai) with hhk
  have hi0 : 0 < hi := div_pos (by linarith) hd
  have hk0 : 0 < hk := div_pos (by linarith) hd
  have hs : hi + hk = 1 := by rw [hhi, hhk]; field_simp; ring
  have hvac : hi * ai - aj + hk * ak = 0 := by rw [hhi, hhk]; field_simp; ring
  by_cases hik : G.Adj i k
  · have hZ := Z_pos (G := G) (fun v => (hx v).le)
    have e : ∀ v, Zv G x v = vac G x v * Z G x := fun v => (div_mul_cancel₀ _ hZ.ne').symm
    obtain ⟨w, hwi, hwj, hw⟩ := exists_distinguish hij (htw i j hij)
    have hwk : w ≠ k := by
      rintro rfl
      exact hw ⟨fun _ => mem_nb.2 (Or.inr hjk.symm), fun _ => mem_nb.2 (Or.inr hik.symm)⟩
    have hiQ : i ∉ ({j, k} : Finset V) := by simp [hne_ij, hik']
    refine clique_dir_absurd hx hT hc (hgood G) heq {i, j, k} ?_ (dir3 i j k hi (-1) hk)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu v hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact (huv rfl).elim | assumption | exact G.adj_symm ‹_›
    · intro v hv
      simp only [mem_insert, mem_singleton, not_or] at hv
      exact dir3_off _ _ _ hv.1 hv.2.1 hv.2.2
    · rw [sum_insert hiQ, sum_pair hne_jk, dir3_i _ _ _ hne_ij hik', dir3_j _ _ _ hne_ij hne_jk,
        dir3_k _ _ _ hik' hne_jk]; linarith
    · rw [sum_insert hiQ, sum_pair hne_jk, dir3_i _ _ _ hne_ij hik', dir3_j _ _ _ hne_ij hne_jk,
        dir3_k _ _ _ hik' hne_jk, e, e, e]
      linear_combination Z G x * hvac
    · exact dir3_abs_le hne_ij hik' hne_jk (by rw [abs_le]; constructor <;> linarith)
        (by norm_num) (by rw [abs_le]; constructor <;> linarith)
    · refine ⟨w, by simp [hwi, hwj, hwk], ?_⟩
      rw [sN_dir3]
      by_cases a : i ∈ nb G w <;> by_cases b : j ∈ nb G w <;> by_cases c' : k ∈ nb G w <;>
        simp only [a, b, c', if_true, if_false] <;> first
          | (exfalso; exact hw ⟨fun _ => b, fun _ => a⟩)
          | (exfalso; exact hw ⟨fun h => (a h).elim, fun h => (b h).elim⟩)
          | (intro h0; linarith)
  · exact path_absurd hx hT hc (hgood G) heq hij hjk hik hik' (hgood _ x hx hT) hi0 hk0 hs hvac

end path

/-! ### twins -/

section twins

variable {G : SimpleGraph V} {i j : V}

/-- the map identifying `j` with `i`. -/
def tw (i j : V) (u : V) : V := if u = j then i else u

theorem tw_ne (hij : i ≠ j) (u : V) : tw i j u ≠ j := by
  unfold tw; split_ifs with h
  · exact hij
  · exact h

theorem twin_adj (_hij : G.Adj i j) (hnb : nb G i = nb G j) {b : V} (hbi : b ≠ i) (hbj : b ≠ j) :
    G.Adj j b ↔ G.Adj i b := by
  have := congrArg (fun s => b ∈ s) hnb
  simp only [mem_nb, eq_iff_iff, hbi, hbj, false_or] at this
  exact this.symm

theorem tw_adj (hij : G.Adj i j) (hnb : nb G i = nb G j) {a b : V} (hab : tw i j a ≠ tw i j b) :
    G.Adj a b ↔ G.Adj (tw i j a) (tw i j b) := by
  unfold tw at hab ⊢
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp only [ha, hb, if_true, if_false] at hab ⊢
  · exact (hab rfl).elim
  · subst ha; exact twin_adj hij hnb (Ne.symm hab) hb
  · subst hb
    rw [G.adj_comm, twin_adj hij hnb hab ha, G.adj_comm]

theorem cluster_of_twin (hij : G.Adj i j) (hnb : nb G i = nb G j)
    (hC : Cluster (G.comap (Function.Embedding.subtype (fun v => v ≠ j)))) : Cluster G := by
  have hne : i ≠ j := G.ne_of_adj hij
  have key : ∀ {b}, b ≠ i → b ≠ j → (G.Adj j b ↔ G.Adj i b) :=
    fun hbi hbj => twin_adj hij hnb hbi hbj
  intro u v w huv hvw huw
  have pair : ∀ a b, tw i j a = tw i j b → a ≠ b → (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    intro a b h hab
    unfold tw at h
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp only [ha, hb, if_true, if_false] at h
    · exact (hab (ha.trans hb.symm)).elim
    · exact Or.inr ⟨ha, h.symm⟩
    · exact Or.inl ⟨h, hb⟩
    · exact (hab h).elim
  by_cases h1 : tw i j u = tw i j w
  · rcases pair u w h1 huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hij
    · exact hij.symm
  by_cases h2 : tw i j u = tw i j v
  · have hwu : w ≠ u := Ne.symm huw
    have hwv : w ≠ v := (G.ne_of_adj hvw).symm
    rcases pair u v h2 (G.ne_of_adj huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (key hwu hwv).1 hvw
    · exact (key hwv hwu).2 hvw
  by_cases h3 : tw i j v = tw i j w
  · have hu1 : u ≠ v := G.ne_of_adj huv
    rcases pair v w h3 (G.ne_of_adj hvw) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [G.adj_comm] at huv ⊢; exact (key hu1 huw).2 huv
    · rw [G.adj_comm] at huv ⊢; exact (key huw hu1).1 huv
  have a1 := (tw_adj hij hnb h2).1 huv
  have a2 := (tw_adj hij hnb h3).1 hvw
  have := hC ⟨tw i j u, tw_ne hne u⟩ ⟨tw i j v, tw_ne hne v⟩ ⟨tw i j w, tw_ne hne w⟩ a1 a2
    (fun h => h1 (congrArg Subtype.val h))
  exact (tw_adj hij hnb h1).2 this

end twins

theorem sum_transport {W : Type u} [Fintype W] (f : W ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range f → x v = 0) : ∑ w, x (f w) = ∑ v, x v := by
  rw [← Finset.sum_map univ f x]
  apply sum_subset (subset_univ _)
  intro v _ hv
  apply hx
  rintro ⟨w, rfl⟩
  exact hv (mem_map_of_mem f (mem_univ w))

/-! ### the extremal instance does not exist -/

theorem no_extremal {T c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (G : SimpleGraph V) (x : V → ℝ)
    (hx : ∀ v, 0 < x v) (hT : ∑ v, x v ≤ T)
    (hgood : ∀ (G' : SimpleGraph V) (x' : V → ℝ), (∀ v, 0 < x' v) → ∑ v, x' v ≤ T →
      c * bnd G' x' ≤ occ G' x')
    (heq : occ G x = c * bnd G x) (hnc : ¬ Cluster G)
    (hmin : ∀ (W : Type u) [Fintype W] (G' : SimpleGraph W) (x' : W → ℝ),
      Fintype.card W < Fintype.card V → (∀ v, 0 < x' v) → ∑ v, x' v ≤ T →
        occ G' x' = c * bnd G' x' → Cluster G') : False := by
  have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
  -- (1) no adjacent twins
  have htw : ∀ i j, G.Adj i j → nb G i ≠ nb G j := by
    intro i j hij hnb
    have hne : i ≠ j := G.ne_of_adj hij
    apply hnc
    apply cluster_of_twin hij hnb
    set x' := Function.update (Function.update x i (x i + x j)) j 0 with hx'
    set f := Function.Embedding.subtype (fun v : V => v ≠ j)
    have hval : ∀ v, x' v = x v + (if v = i then x j else 0) - (if v = j then x j else 0) := by
      intro v
      simp only [hx', Function.update]
      by_cases a : v = j
      · subst a; simp [Ne.symm hne]
      · by_cases b : v = i
        · subst b; simp [a]
        · simp [a, b]
    have hxr : ∀ v, v ∉ Set.range f → x' v = 0 := by
      intro v hv
      have : v = j := by
        by_contra h; exact hv ⟨⟨v, h⟩, rfl⟩
      subst this; simp [hx']
    have hsum : ∑ v, x' v = ∑ v, x v := by
      simp_rw [hval]; rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp
    apply hmin {v // v ≠ j} (G.comap f) (x' ∘ f)
    · exact Fintype.card_subtype_lt (p := fun v => v ≠ j) (x := j) (by simp)
    · intro w
      have hw : (w : V) ≠ j := w.2
      change 0 < x' w
      rw [hval]
      by_cases b : (w : V) = i
      · simp [b, hne, hx i, hx j]; linarith [hx i, hx j]
      · simp [b, hw, hx]
    · change ∑ w, x' (f w) ≤ T
      rw [sum_transport f x' hxr, hsum]; exact hT
    · rw [← occ_transport G f x' hxr, ← bnd_transport G f x' hxr, hx', bnd_twin G x hij hnb]
      rw [occ, Y, Z, S_twin G x hij hnb (fun n => (n : ℝ)), S_twin G x hij hnb (fun _ => 1)]
      exact heq
  -- (2) vacancies differ on edges
  have hE : ∀ i j, G.Adj i j → vac G x i ≠ vac G x j := fun i j hij =>
    edge_vac_ne hx hT hc (hgood G) heq htw hij
  -- (3) no strict betweenness
  have hB : ∀ i j k, G.Adj i j → G.Adj j k → i ≠ k → vac G x i < vac G x j →
      vac G x j < vac G x k → False := fun i j k hij hjk hik h1 h2 =>
    no_between hx hT hc hgood heq htw hij hjk hik h1 h2
  -- (4) the bipartition
  set U := univ.filter (fun i => ∀ j, G.Adj i j → vac G x j < vac G x i) with hU_def
  have hord : ∀ i j, G.Adj i j → i ∈ U → vac G x j < vac G x i := by
    intro i j hij hi
    rw [hU_def, mem_filter] at hi
    exact hi.2 j hij
  have hU : ∀ i j, G.Adj i j → (i ∈ U ↔ j ∉ U) := by
    intro i j hij
    constructor
    · intro hi hj
      have := hord i j hij hi
      have := hord j i hij.symm hj
      linarith
    · intro hj
      rw [hU_def, mem_filter] at hj ⊢
      push Not at hj
      obtain ⟨k, hjk, hk⟩ := hj (mem_univ j)
      have hk' : vac G x j < vac G x k := lt_of_le_of_ne hk (hE j k hjk)
      have hji : vac G x j < vac G x i := by
        rcases lt_or_gt_of_ne (hE i j hij) with h | h
        · exfalso
          refine hB i j k hij hjk ?_ h hk'
          rintro rfl; linarith
        · exact h
      refine ⟨mem_univ i, fun l hil => ?_⟩
      rcases lt_or_gt_of_ne (hE i l hil) with h | h
      · exfalso
        refine hB j i l hij.symm hil ?_ hji h
        rintro rfl; linarith
      · exact h
  -- (5) the scaling derivative
  have hvar_up : var G x ≤ c * ∑ v, x v / (1 + sN G x v) ^ 2 := by
    have hd := (hasDerivAt_occ_scale (G := G) hx0).sub
      ((hasDerivAt_bnd_scale (G := G) hx0).const_mul c)
    have := deriv_nonpos_of_left_min hd (by
      show occ G (fun v => 1 * x v) - c * bnd G (fun v => 1 * x v) = 0
      simp only [one_mul]; rw [heq]; ring) one_pos
      (by
        intro t ht1 ht2
        have ht : 0 < t := by linarith
        have hp : ∀ v, 0 < t * x v := fun v => mul_pos ht (hx v)
        have hs : ∑ v, t * x v ≤ T := by
          rw [← mul_sum]
          have : 0 ≤ ∑ v, x v := sum_nonneg (fun v _ => hx0 v)
          nlinarith
        have := hgood G _ hp hs
        show 0 ≤ occ G (fun v => t * x v) - c * bnd G (fun v => t * x v); linarith)
    linarith
  -- (6) the variance lower bound
  obtain ⟨u0, v0, hedge⟩ : ∃ u v, G.Adj u v := by
    by_contra h
    push Not at h
    exact hnc (fun u v _ huv _ _ => (h u v huv).elim)
  have hZ := Z_pos (G := G) hx0
  have hvar_low := var_lower G hx0
  have hD : 0 < ∑ i, ∑ j, (if G.Adj i j then
      x i * x j * Zij G x i j * (vac G x i - vac G x j) ^ 2 else 0) := by
    have hterm : ∀ i j, 0 ≤ (if G.Adj i j then
        x i * x j * Zij G x i j * (vac G x i - vac G x j) ^ 2 else 0) := by
      intro i j
      split_ifs
      · have : 0 ≤ Zij G x i j := S_nonneg hx0 (fun _ _ _ => zero_le_one)
        have := hx0 i; have := hx0 j; positivity
      · exact le_refl 0
    apply sum_pos' (fun i _ => sum_nonneg (fun j _ => hterm i j))
    refine ⟨u0, mem_univ _, sum_pos' (fun j _ => hterm u0 j) ⟨v0, mem_univ _, ?_⟩⟩
    rw [if_pos hedge]
    have : 1 ≤ Zij G x u0 v0 := S_one_ge hx0 ⟨disjoint_empty_left _, disjoint_empty_left _⟩
    have : 0 < (vac G x u0 - vac G x v0) ^ 2 := by
      have := hE u0 v0 hedge
      have : vac G x u0 - vac G x v0 ≠ 0 := sub_ne_zero.2 this
      positivity
    have := hx u0; have := hx v0
    positivity
  have hlow : ∑ i, x i * vac G x i ^ 2 < var G x := by
    by_contra h
    push Not at h
    nlinarith
  -- (7) the comparison of squares
  have hsq := squares_comparison G hx U hU hord
  have e : ∑ v, x v / (1 + sN G x v) ^ 2 = ∑ v, x v * (1 / (1 + sN G x v)) ^ 2 := by
    apply sum_congr rfl; intro v _; rw [one_div_pow, ← div_eq_mul_one_div]
  have hS : 0 ≤ ∑ v, x v / (1 + sN G x v) ^ 2 := by
    apply sum_nonneg; intro v _
    have := sN_nonneg (G := G) hx0 v; have := hx0 v; positivity
  have : c * ∑ v, x v / (1 + sN G x v) ^ 2 ≤ ∑ v, x v / (1 + sN G x v) ^ 2 := by nlinarith
  linarith

end DaviesKangOccupancy
