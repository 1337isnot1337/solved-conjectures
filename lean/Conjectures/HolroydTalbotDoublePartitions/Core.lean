import Conjectures.HolroydTalbotDoublePartitions.Count

/-!
# The strict weighted star theorem for double partitions
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

namespace DP

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (D : DP V ι κ)

open Classical in
/-- The full star at `x` on the ranks in `J`. -/
noncomputable def star (J : Finset ℕ) (x : V) : Finset (Finset V) :=
  univ.filter fun A => D.Adm A ∧ A.card ∈ J ∧ x ∈ A

theorem mem_star {J : Finset ℕ} {x : V} {A : Finset V} :
    A ∈ D.star J x ↔ D.Adm A ∧ A.card ∈ J ∧ x ∈ A := by simp [star]

/-- The weight of a family, each member weighted by its rank. -/
noncomputable def W (lam : ℕ → ℝ) (F : Finset (Finset V)) : ℝ := ∑ A ∈ F, lam A.card

variable {D}
variable {J : Finset ℕ} {lam : ℕ → ℝ} (hlam : ∀ k ∈ J, 0 < lam k) {F : Finset (Finset V)}

theorem W_eq (hJ : ∀ A ∈ F, A.card ∈ J) :
    W lam F = ∑ k ∈ J, lam k * ((F.filter fun A => A.card = k).card : ℝ) := by
  unfold W
  rw [← sum_fiberwise_of_maps_to hJ]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl (fun A hA => by rw [(mem_filter.1 hA).2] :
    ∀ A ∈ F.filter fun A => A.card = k, lam A.card = lam k), sum_const, nsmul_eq_mul, mul_comm]

theorem W_star {x : V} (hx : x ∈ D.O) :
    W lam (D.star J x) = ∑ k ∈ J, lam k * ((D.admQ (fun T => x ∈ T) k).card : ℝ) := by
  rw [W_eq (J := J) fun A hA => (D.mem_star.1 hA).2.1]
  refine sum_congr rfl fun k hk => ?_
  congr 3
  ext A
  rw [mem_filter, D.mem_star, D.mem_admQ, mem_inter]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, d, c, hx⟩
  · rintro ⟨a, b, c, -⟩; exact ⟨⟨a, b ▸ hk, c⟩, b⟩

include hlam in
theorem eq_of_subset_of_W {F' : Finset (Finset V)} (hJ : ∀ A ∈ F', A.card ∈ J) (h : F ⊆ F')
    (hW : W lam F' ≤ W lam F) : F = F' := by
  refine Subset.antisymm h fun A hA => ?_
  by_contra hAF
  have h1 : W lam F < W lam F' :=
    sum_lt_sum_of_subset h hA hAF (hlam _ (hJ A hA)) fun B hB _ => (hlam _ (hJ B hB)).le
  linarith

variable {r : ℕ} (hr : r ∈ J) (hJr : ∀ k ∈ J, 0 < k ∧ k ≤ r) (hw : D.Wide (2 * r))

include hw in
theorem two_mul_le_O : 2 * r ≤ D.O.card := by
  rw [D.card_O]; exact hw D.top D.blk_top

/-- An admissible set of size `r` through a vertex, avoiding a small set. -/
theorem exists_adm_disjoint (hw : D.Wide (2 * r)) (hr0 : 0 < r) (y : V) (B : Finset V)
    (hB : B.card ≤ r) (hy : y ∉ B) : ∃ K, D.Adm K ∧ K.card = r ∧ y ∈ K ∧ Disjoint K B := by
  classical
  let g : ι → κ := fun i => if i = D.blk (D.c y) then D.c y else D.top i
  have g1 : ∀ i, D.blk (g i) = i := by
    intro i
    by_cases h : i = D.blk (D.c y)
    · simp only [g, h, ite_true]
    · simp only [g, h, ite_false, D.blk_top]
  let M : Finset V := univ.filter fun v => D.c v = g (D.blk (D.c v))
  have hM : M.card = ∑ i, (D.part (g i)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun v => D.blk (D.c v)) (t := univ)
      (fun v _ => mem_coe.2 (mem_univ _))]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ext v
    rw [mem_filter, mem_filter, D.mem_part]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; rw [h1, h2]
    · intro h
      have : D.blk (D.c v) = i := by rw [h, g1]
      exact ⟨⟨mem_univ _, by rw [this, h]⟩, this⟩
  have hMa : D.Adm M := fun u hu v hv h => by
    rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2, h]
  have hyM : y ∈ M := mem_filter.2 ⟨mem_univ _, by simp [g]⟩
  have h1 : r ≤ (M \ B).card := by
    have := hw g g1
    have := le_card_sdiff B M
    omega
  obtain ⟨K, h2, h3, h4⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.2 (mem_sdiff.2 ⟨hyM, hy⟩)) (by rw [card_singleton]; omega) h1
  exact ⟨K, hMa.mono (h3.trans sdiff_subset), h4, h2 (mem_singleton_self y),
    disjoint_of_subset_left h3 sdiff_disjoint⟩

/-- Up-closure of the traces on the first parts. -/
def trA (D : DP V ι κ) (F : Finset (Finset V)) (T : Finset V) : Prop := ∃ A ∈ F, A ∩ D.O ⊆ T

variable (hF : ∀ A ∈ F, D.Adm A) (hFJ : ∀ A ∈ F, A.card ∈ J)
  (hgood : ∀ A ∈ F, ∀ B ∈ F, ∃ y ∈ A, y ∈ B ∧ y ∈ D.O)
  (hmax : ∀ x, W lam (D.star J x) ≤ W lam F)

include hgood in
theorem trA_inter (T T' : Finset V) (h : trA D F T) (h' : trA D F T') : (T ∩ T').Nonempty := by
  obtain ⟨A, hA, hAT⟩ := h
  obtain ⟨B, hB, hBT⟩ := h'
  obtain ⟨y, h1, h2, h3⟩ := hgood A hA B hB
  exact ⟨y, mem_inter.2 ⟨hAT (mem_inter.2 ⟨h1, h3⟩), hBT (mem_inter.2 ⟨h2, h3⟩)⟩⟩

theorem trA_up (T T' : Finset V) (h : trA D F T) (h' : T ⊆ T') : trA D F T' := by
  obtain ⟨A, hA, hAT⟩ := h
  exact ⟨A, hA, hAT.trans h'⟩

include hgood in
/-- A star of traces on enough points forces a common vertex. -/
theorem common_vertex (hc : ∀ A ∈ F, A.card ≤ r) {S : Finset V} {x : V}
    (hxS : x ∈ S) {t : ℕ} (ht : 0 < t) (hrt : r + t ≤ S.card)
    (hst : ∀ T ⊆ S, T.card = t → x ∈ T → trA D F T) : ∀ A ∈ F, x ∈ A := by
  intro A hA
  by_contra hxA
  have h1 : t ≤ (S \ A).card := by
    have := le_card_sdiff A S
    have := hc A hA
    omega
  obtain ⟨T, h2, h3, h4⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.2 (mem_sdiff.2 ⟨hxS, hxA⟩)) (by rw [card_singleton]; omega) h1
  obtain ⟨B, hB, hBT⟩ := hst T (h3.trans sdiff_subset) h4 (h2 (mem_singleton_self x))
  obtain ⟨y, y1, y2, y3⟩ := hgood A hA B hB
  exact (mem_sdiff.1 (h3 (hBT (mem_inter.2 ⟨y2, y3⟩)))).2 y1

include hgood hw in
theorem group_le {p : V → ℝ} (hp : Allocated (trA D F) r p) {k : ℕ} (hk : k ≤ r)
    (H : Finset ι) :
    ∑ t ∈ range (k + 1), ((D.outs H (k - t)).card : ℝ) * trc (trA D F) (D.av H) t ≤
      (∑ x ∈ D.av H, p x) *
        ∑ t ∈ range (k + 1), ((D.outs H (k - t)).card : ℝ) * cc (D.av H).card t := by
  rcases (D.av H).eq_empty_or_nonempty with h | h
  · rw [h, sum_empty, zero_mul]
    refine (sum_eq_zero fun t _ => ?_).le
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [trc_zero (trA_inter hgood)]; simp
    · rw [trc_eq_zero_of_lt _ (by simpa using ht)]; simp
  · exact group_bound (trA_inter hgood) trA_up hp (D.av H) (card_pos.2 h) hk
      (fun l => ((D.outs H l).card : ℝ)) (fun l => by positivity)
      (fun l hl => outs_extension (m := r + k)
        (fun g hg => (by omega : r + k ≤ 2 * r).trans (hw g hg)) H l hl)

/-- The weighted star count, grouped by outside sets. -/
theorem sum_groups_star (p : V → ℝ) (k : ℕ) :
    ∑ H : Finset ι, (∑ x ∈ D.av H, p x) *
        ∑ t ∈ range (k + 1), ((D.outs H (k - t)).card : ℝ) * cc (D.av H).card t =
      ∑ x ∈ D.O, p x * ((D.admQ (fun T => x ∈ T) k).card : ℝ) := by
  classical
  have h : ∀ x, p x * ((D.admQ (fun T => x ∈ T) k).card : ℝ) = ∑ H : Finset ι,
      if x ∈ D.av H then
        p x * ∑ t ∈ range (k + 1), ((D.outs H (k - t)).card : ℝ) * cc (D.av H).card t else 0 := by
    intro x
    rw [D.card_admQ]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun H _ => ?_
    simp only [trc_mem]
    split_ifs <;> simp
  rw [sum_congr rfl fun x _ => h x, sum_comm]
  refine sum_congr rfl fun H _ => ?_
  rw [← sum_filter, sum_mul]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  rw [mem_filter]
  exact ⟨fun hx => ⟨D.av_subset H hx, hx⟩, fun hx => hx.2⟩

include hlam hr hJr hw hF hFJ hgood hmax in
/-- Tightness of every group at the top rank for an extremal compressed family. -/
theorem tight : ∃ p, Allocated (trA D F) r p ∧ ∑ x ∈ D.O, p x = 1 ∧ ∀ H : Finset ι,
    ∑ t ∈ range (r + 1), ((D.outs H (r - t)).card : ℝ) * trc (trA D F) (D.av H) t =
      (∑ x ∈ D.av H, p x) *
        ∑ t ∈ range (r + 1), ((D.outs H (r - t)).card : ℝ) * cc (D.av H).card t := by
  obtain ⟨p, hp⟩ := exists_allocated (trA_inter hgood) (trA_up (D := D) (F := F)) r
  refine ⟨p, hp, ?_⟩
  have hr0 : 0 < r := (hJr r hr).1
  -- the extremal weight is positive
  have hWpos : 0 < W lam F := by
    have h1 := two_mul_le_O hw
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < D.O.card)
    obtain ⟨K, k1, k2, k3, -⟩ := exists_adm_disjoint hw hr0 x ∅ (by simp) (by simp)
    have h2 : K ∈ D.star J x := D.mem_star.2 ⟨k1, k2 ▸ hr, k3⟩
    have h3 : 0 < W lam (D.star J x) :=
      sum_pos (fun A hA => hlam _ (D.mem_star.1 hA).2.1) ⟨K, h2⟩
    exact h3.trans_le (hmax x)
  have ub : ∀ k ∈ J, ((D.admQ (trA D F) k).card : ℝ) ≤
      ∑ x ∈ D.O, p x * ((D.admQ (fun T => x ∈ T) k).card : ℝ) := by
    intro k hk
    rw [← sum_groups_star, D.card_admQ]
    push_cast
    exact sum_le_sum fun H _ => group_le hw hgood hp (hJr k hk).2 H
  have h1 : W lam F ≤ ∑ k ∈ J, lam k * ((D.admQ (trA D F) k).card : ℝ) := by
    rw [W_eq hFJ]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hlam k hk).le
    refine Nat.cast_le.2 (card_le_card fun A hA => ?_)
    obtain ⟨a, b⟩ := mem_filter.1 hA
    exact D.mem_admQ.2 ⟨hF A a, b, A, a, Subset.rfl⟩
  have h2 : ∑ k ∈ J, lam k * ((D.admQ (trA D F) k).card : ℝ) ≤
      ∑ k ∈ J, lam k * ∑ x ∈ D.O, p x * ((D.admQ (fun T => x ∈ T) k).card : ℝ) :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (ub k hk) (hlam k hk).le
  have h3 : ∑ k ∈ J, lam k * ∑ x ∈ D.O, p x * ((D.admQ (fun T => x ∈ T) k).card : ℝ) =
      ∑ x ∈ D.O, p x * W lam (D.star J x) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [W_star hx, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have h4 : ∑ x ∈ D.O, p x * W lam (D.star J x) ≤ (∑ x ∈ D.O, p x) * W lam F := by
    rw [sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmax x) (hp.nonneg x)
  have h5 : ∑ x ∈ D.O, p x ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hp.nonneg x).trans hp.total
  have h6 : (∑ x ∈ D.O, p x) * W lam F ≤ W lam F := by nlinarith
  refine ⟨?_, ?_⟩
  · have h7 : (∑ x ∈ D.O, p x) * W lam F = 1 * W lam F := by linarith
    exact mul_right_cancel₀ hWpos.ne' h7
  · have h7 := (sum_eq_sum_iff_of_le fun k hk => mul_le_mul_of_nonneg_left (ub k hk)
      (hlam k hk).le).1 (by linarith) r hr
    have h8 := mul_left_cancel₀ (hlam r hr).ne' h7
    rw [← sum_groups_star, D.card_admQ] at h8
    push_cast at h8
    intro H
    exact (sum_eq_sum_iff_of_le fun H _ => group_le hw hgood hp le_rfl H).1 h8 H (mem_univ _)

include hlam hr hJr hw hF hFJ hgood hmax in
/-- The strict theorem for families whose members pairwise meet inside the first parts. -/
theorem compressed_star (hι : 3 ≤ Fintype.card ι) :
    ∃ x ∈ D.O, F = D.star J x := by
  classical
  obtain ⟨p, hp, hp1, heq⟩ := tight hlam hr hJr hw hF hFJ hgood hmax
  have hr0 : 0 < r := (hJr r hr).1
  have hFr : ∀ A ∈ F, A.card ≤ r := fun A hA => (hJr _ (hFJ A hA)).2
  -- a common vertex suffices
  suffices h : ∃ x ∈ D.O, ∀ A ∈ F, x ∈ A by
    obtain ⟨x, hx, h⟩ := h
    exact ⟨x, hx, eq_of_subset_of_W hlam (fun A hA => (D.mem_star.1 hA).2.1)
      (fun A hA => D.mem_star.2 ⟨hF A hA, hFJ A hA, h A hA⟩) (hmax x)⟩
  have hα := two_mul_le_O hw
  rcases hα.eq_or_lt with hα | hα
  · -- the boundary
    set P : ι → ℕ := fun i => (D.part (D.top i)).card with hP
    have hP0 : ∀ i, 0 < P i := fun i => by
      obtain ⟨v, hv⟩ := D.part_ne (D.top i)
      exact card_pos.2 ⟨v, D.mem_part.2 hv⟩
    have hPs : ∑ i, P i = 2 * r := by rw [hα, D.card_O]
    have hsz : ∀ i j, D.blk j = i → (D.part j).card = (D.part (D.top i)).card := by
      intro i j hj
      refine le_antisymm (hj ▸ D.sz_le j) ?_
      let g : ι → κ := fun i' => if i' = i then j else D.top i'
      have h1 := hw g fun i' => by
        by_cases h : i' = i
        · simp only [g, h, ite_true, hj]
        · simp only [g, h, ite_false, D.blk_top]
      rw [← hPs, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)] at h1
      rw [sum_congr rfl (fun i' hi' => by simp only [g, ne_of_mem_erase hi', ite_false, hP] :
        ∀ i' ∈ univ.erase i, (D.part (g i')).card = P i')] at h1
      simp only [g, ite_true, hP] at h1
      omega
    -- the test for one short block
    have test : ∀ i, P i < r → ∑ x ∈ D.av {i}, p x = 0 ∨ ∃ x ∈ D.O, ∀ A ∈ F, x ∈ A := by
      intro i hi
      have hs : (D.av {i}).card = 2 * r - P i := by
        rw [D.card_av]
        have h1 := sum_add_sum_compl {i} P
        rw [sum_singleton, hPs] at h1
        change ∑ i' ∈ {i}ᶜ, P i' = _
        omega
      have hPi := hP0 i
      obtain ⟨N, hN, hNl⟩ := D.card_outs_single i (hsz i)
      have conv : ∀ g : ℕ → ℝ,
          ∑ t ∈ range (r + 1), ((D.outs {i} (r - t)).card : ℝ) * g t =
          N * ∑ t ∈ range ((D.av {i}).card + 1),
            comp (D.av {i}).card r t * ((if t < r then 1 else 0) * g t) := by
        intro g
        have h1 : ∑ t ∈ range ((D.av {i}).card + 1),
            comp (D.av {i}).card r t * ((if t < r then 1 else 0) * g t) =
            ∑ t ∈ range (r + 1), comp (D.av {i}).card r t * ((if t < r then 1 else 0) * g t) := by
          symm
          refine sum_subset (range_subset_range.2 (by omega)) fun t _ ht => ?_
          rw [mem_range, not_lt] at ht
          rw [ite_eq_right (by omega)]; simp
        rw [h1, mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have ht' := mem_range.1 ht
        by_cases h : t < r
        · rw [hNl _ (by omega), ite_eq_left h]
          unfold comp
          rw [ite_eq_left (by omega), hs, show 2 * r - (2 * r - P i) = P i by omega]
          push_cast; ring
        · have : r - t = 0 := by omega
          rw [this, D.card_outs_zero (singleton_nonempty i), ite_eq_right h]; simp
      have h1 := heq {i}
      rw [conv, conv] at h1
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h2 := mul_left_cancel₀ hN'.ne' (h1.trans (by ring :
        _ = (N : ℝ) * ((∑ x ∈ D.av {i}, p x) * ∑ t ∈ range ((D.av {i}).card + 1),
          comp (D.av {i}).card r t * ((if t < r then 1 else 0) * cc (D.av {i}).card t))))
      rcases group_equality (trA_inter hgood) trA_up hp (D.av {i}) (by omega) (by omega)
        (by omega) h2 with h3 | ⟨x, hx, h3⟩
      · exact Or.inl h3
      · exact Or.inr ⟨x, D.av_subset _ hx, common_vertex hgood hFr hx
          (by omega) (by omega) h3⟩
    -- two short blocks exist
    obtain ⟨i₁, i₂, hne, h1, h2⟩ : ∃ i₁ i₂, i₁ ≠ i₂ ∧ P i₁ < r ∧ P i₂ < r := by
      have hbad : (univ.filter fun i => ¬ P i < r).card ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        by_contra hab
        have ha' := (mem_filter.1 ha).2
        have hb' := (mem_filter.1 hb).2
        obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, b} : Finset ι) := by
          by_contra hcon
          push Not at hcon
          have := card_le_card (fun x _ => hcon x : (univ : Finset ι) ⊆ {a, b})
          have := card_le_two (a := a) (b := b)
          rw [card_univ] at *
          omega
        have h3 : ∑ i ∈ insert c {a, b}, P i ≤ ∑ i, P i :=
          sum_le_sum_of_subset (subset_univ _)
        rw [sum_insert hc, sum_pair hab, hPs] at h3
        have := hP0 c
        omega
      have h4 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => P i < r)
      rw [card_univ] at h4
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1
        (by omega : 1 < (univ.filter fun i => P i < r).card)
      exact ⟨a, b, hab, (mem_filter.1 ha).2, (mem_filter.1 hb).2⟩
    rcases test i₁ h1 with z1 | h3
    · rcases test i₂ h2 with z2 | h3
      · exfalso
        have hcov : D.O ⊆ D.av {i₁} ∪ D.av {i₂} := by
          intro v hv
          rw [mem_union, D.mem_av, D.mem_av, mem_singleton, mem_singleton]
          by_cases h : D.blk (D.c v) = i₁
          · exact Or.inr ⟨hv, fun h' => hne (h.symm.trans h')⟩
          · exact Or.inl ⟨hv, h⟩
        have h5 := sum_le_sum_of_subset_of_nonneg hcov fun x _ _ => hp.nonneg x
        have h6 := sum_union_inter (s₁ := D.av {i₁}) (s₂ := D.av {i₂}) (f := p)
        have h7 : 0 ≤ ∑ x ∈ D.av {i₁} ∩ D.av {i₂}, p x := sum_nonneg fun x _ => hp.nonneg x
        rw [z1, z2] at h6
        linarith
      · exact h3
    · exact h3
  · -- more than `2r` points in the first parts
    have h1 := heq ∅
    rw [D.av_empty, hp1, one_mul] at h1
    have key : ∀ g : ℕ → ℝ,
        ∑ t ∈ range (r + 1), ((D.outs ∅ (r - t)).card : ℝ) * g t = g r := by
      intro g
      rw [sum_eq_single r]
      · rw [card_outs_empty]; simp
      · intro t ht htr
        have := mem_range.1 ht
        rw [card_outs_empty, ite_eq_right (by omega)]; simp
      · intro h; exact absurd (mem_range.2 (by omega)) h
    rw [key, key] at h1
    obtain ⟨x, hx, h2⟩ := pure_equality (trA_inter hgood) D.O hr0 hα h1
    exact ⟨x, hx, common_vertex hgood hFr hx hr0 (by omega) h2⟩

/-- The parts which are not the chosen first parts. -/
def nontop (D : DP V ι κ) : Finset κ := univ.filter fun j => j ≠ D.top (D.blk j)

include hlam hr hJr hw in
/-- Induction undoing all compressions. -/
theorem slice_star (hι : 3 ≤ Fintype.card ι) : ∀ N : Finset κ, N ⊆ D.nontop →
    ∀ F : Finset (Finset V), (∀ A ∈ F, D.Adm A) → (∀ A ∈ F, A.card ∈ J) →
      (∀ x, W lam (D.star J x) ≤ W lam F) → Good D F (D.nontop \ N) →
      (∃ y, SliceStar D F r y) ∧ ∃ x ∈ D.O, W lam (D.star J x) = W lam F := by
  classical
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ F hF hFJ hmax hgood
    rw [sdiff_empty] at hgood
    obtain ⟨x, hx, h⟩ := compressed_star hlam hr hJr hw hF hFJ (fun A hA B hB => by
      obtain ⟨y, h1, h2, h3⟩ := hgood A hA B hB
      refine ⟨y, h1, h2, ?_⟩
      by_contra h
      exact h3 (mem_filter.2 ⟨mem_univ _, fun h' => h (D.mem_O.2 h')⟩)) hmax hι
    refine ⟨⟨x, fun K hK => ?_⟩, x, hx, by rw [← h]⟩
    rw [h, D.mem_star, hK]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hr, h.2⟩⟩
  | insert j N hjN ih =>
    intro hN F hF hFJ hmax hgood
    have hj : j ≠ D.top (D.blk j) := (mem_filter.1 (hN (mem_insert_self _ _))).2
    have hWc : W lam (D.compr j F) = W lam F := sum_compr hF lam
    have hset : insert j (D.nontop \ insert j N) = D.nontop \ N := by
      ext k
      simp only [mem_insert, mem_sdiff, not_or]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨hN (mem_insert_self _ _), hjN⟩
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        by_cases h : k = j
        · exact Or.inl h
        · exact Or.inr ⟨h1, h, h2⟩
    have hg := good_compr hj hF (X := D.nontop \ insert j N)
      (fun k hk => (mem_filter.1 (mem_sdiff.1 hk).1).2) hgood
    rw [hset] at hg
    obtain ⟨⟨x, hx⟩, z, hz, hzW⟩ := ih ((subset_insert _ _).trans hN) (D.compr j F) (adm_compr hF)
      (card_mem_compr hF hFJ) (fun x => by rw [hWc]; exact hmax x) hg
    refine ⟨slice_of_compr hj hF (hJr r hr).1 (two_mul_le_O hw) (fun A hA B hB => ?_) hx,
      z, hz, by rw [hzW, hWc]⟩
    obtain ⟨y, h1, h2, -⟩ := hgood A hA B hB
    exact ⟨y, h1, h2⟩

include hlam hr hJr hw in
/-- A star centred in a part smaller than the first part of its block is not extremal, once some
rank is at least two. -/
theorem star_lt (hr2 : 2 ≤ r) {y : V}
    (hy : (D.part (D.c y)).card < (D.part (D.top (D.blk (D.c y)))).card) :
    W lam (D.star J y) < W lam (D.star J (D.φ y)) := by
  classical
  set j := D.c y with hj
  have hinj : Set.InjOn (D.push j) (D.star J y : Set (Finset V)) := by
    intro A hA B hB h
    obtain ⟨a1, -, a3⟩ := D.mem_star.1 (mem_coe.1 hA)
    obtain ⟨b1, -, b3⟩ := D.mem_star.1 (mem_coe.1 hB)
    exact push_inj a1 b1 a3 rfl b3 rfl h
  have h1 : W lam (D.star J y) = W lam ((D.star J y).image (D.push j)) := by
    unfold W
    rw [sum_image hinj]
    refine sum_congr rfl fun A hA => ?_
    rw [card_push (D.mem_star.1 hA).1]
  have hsub : (D.star J y).image (D.push j) ⊆ D.star J (D.φ y) := by
    intro K hK
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hK
    obtain ⟨a1, a2, a3⟩ := D.mem_star.1 hA
    exact D.mem_star.2 ⟨adm_push a1, by rwa [card_push a1], φ_mem_push a3 rfl⟩
  -- a vertex of the first part which is not an image
  obtain ⟨z, hz, hzi⟩ : ∃ z ∈ D.part (D.top (D.blk j)), z ∉ (D.part j).image D.φ :=
    exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt hy)
  have hzO : z ∈ D.O := by
    have := D.mem_part.1 hz
    rw [D.mem_O, this, D.blk_top]
  have hyO : D.φ y ∈ D.O := by rw [D.mem_O, D.blk_φ, D.c_φ]
  obtain ⟨K, k1, k2, k3⟩ := exists_subsuperset_card_eq
    (show ({D.φ y, z} : Finset V) ⊆ D.O from insert_subset hyO (singleton_subset_iff.2 hzO))
    (card_le_two.trans hr2) (by have := two_mul_le_O hw; omega : r ≤ D.O.card)
  have hK : K ∈ D.star J (D.φ y) := D.mem_star.2
    ⟨D.adm_O.mono k2, k3 ▸ hr, k1 (mem_insert_self _ _)⟩
  have hK' : K ∉ (D.star J y).image (D.push j) := by
    intro h
    obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    obtain ⟨a1, -, a3⟩ := D.mem_star.1 hA
    have hzK : z ∈ D.push j A := k1 (mem_insert_of_mem (mem_singleton_self z))
    obtain ⟨w, hw, hwj, hwz⟩ := mem_push_inside a1 a3 rfl hzK
      (by rw [D.mem_part.1 hz, D.blk_top])
    exact hzi (mem_image.2 ⟨w, D.mem_part.2 hwj, hwz⟩)
  rw [h1]
  exact sum_lt_sum_of_subset hsub hK hK' (hlam _ (k3 ▸ hr)) fun B hB _ =>
    (hlam _ (D.mem_star.1 hB).2.1).le

include hlam hr hJr hw in
/-- **Strict weighted star theorem**, double-partition form. -/
theorem strict_star (hι : 3 ≤ Fintype.card ι) (hF : ∀ A ∈ F, D.Adm A)
    (hFJ : ∀ A ∈ F, A.card ∈ J) (hint : ∀ A ∈ F, ∀ B ∈ F, ∃ y ∈ A, y ∈ B)
    (hmax : ∀ x, W lam (D.star J x) ≤ W lam F) :
    (∃ y, F = D.star J y ∧ (2 ≤ r → ∀ j, D.blk j = D.blk (D.c y) →
      (D.part j).card ≤ (D.part (D.c y)).card)) ∧
    ∃ x, (∀ j, D.blk j = D.blk (D.c x) → (D.part j).card ≤ (D.part (D.c x)).card) ∧
      W lam (D.star J x) = W lam F := by
  classical
  obtain ⟨⟨y, hy⟩, x, hx, hxW⟩ := slice_star hlam hr hJr hw hι D.nontop Subset.rfl F hF hFJ hmax
    (fun A hA B hB => by
      obtain ⟨y, h1, h2⟩ := hint A hA B hB
      exact ⟨y, h1, h2, by simp⟩)
  have hall : ∀ A ∈ F, y ∈ A := by
    intro A hA
    by_contra hyA
    obtain ⟨K, k1, k2, k3, k4⟩ := exists_adm_disjoint hw (hJr r hr).1 y A
      (hJr _ (hFJ A hA)).2 hyA
    obtain ⟨z, z1, z2⟩ := hint K ((hy K k2).2 ⟨k1, k3⟩) A hA
    exact disjoint_left.1 k4 z1 z2
  have hFy : F = D.star J y := eq_of_subset_of_W hlam (fun A hA => (D.mem_star.1 hA).2.1)
    (fun A hA => D.mem_star.2 ⟨hF A hA, hFJ A hA, hall A hA⟩) (hmax y)
  refine ⟨⟨y, hFy, fun hr2 j hj => ?_⟩, x, fun j hj => ?_, hxW⟩
  · by_contra hcon
    have h1 : (D.part (D.c y)).card < (D.part (D.top (D.blk (D.c y)))).card :=
      (not_le.1 hcon).trans_le (hj ▸ D.sz_le j)
    have h2 := star_lt hlam hr hJr hw hr2 h1
    have h3 := hmax (D.φ y)
    rw [← hFy] at h2
    linarith
  · have h1 := D.sz_le j
    rw [hj, ← D.mem_O.1 hx] at h1
    exact h1

end DP

end HolroydTalbotDoublePartitions
