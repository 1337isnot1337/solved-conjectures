import Conjectures.HouWangEvenLinearStars.Upper

/-!
# Hou and Wang's even linear stars and expanded trees

Let `k ≥ 4` be even and `r ≥ 4`. For all large `n` we determine the largest `r`-uniform families on
`n` points in the three problems of Hou and Wang, Problem 4.1(a).

* `star_extremizers` and `star_turan_number`: no linear star with `k` petals. The largest families
  are exactly the copies of the construction `StarFamily r k`, of size `coreSize r k n`.
* `star_pair_extremizers` and `star_pair_turan_number`: in addition no two disjoint linear stars
  with `k - 1` petals. The answer is the same.
* `tree_extremizers` and `tree_turan_number`: no copy of the expansion of a tree whose smaller
  colour class `A` has minimum degree `k`. With `q = |A| - 1` the largest families consist of all
  `r`-sets meeting a `q`-set and a copy of the construction off that set.
* `core_graph`, `extra_trace_card` and `extra_trace_four`: the statements about the core graph and
  about the traces that contain the vertex `x` as an isolated vertex.

No published theorem is assumed. The bound on the edges of a graph with bounded degree and matching
number, the number of rich triples on the core with the case of equality, and the stability of the
set `W` are proved in the submodules and in `Conjectures.HouWangSharedNeighbors`.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

noncomputable section

/-- An even `k ≥ 4` is `2l + 2` with `l ≥ 1`. -/
lemma exists_param {k : ℕ} (hk : 4 ≤ k) (he : Even k) : ∃ l, k = 2 * l + 2 ∧ 1 ≤ l := by
  obtain ⟨m, rfl⟩ := he
  exact ⟨m - 1, by omega, by omega⟩

/-- The classification of the largest families and the greatest size follow from the upper bound, the
avoidance and the size of the construction. -/
lemma extremal_of_bounds {n s : ℕ} {P Q : Family n → Prop} (hex : ∃ F, Q F)
    (hfree : ∀ F, Q F → P F) (hcard : ∀ F, Q F → F.card = s) (hup : ∀ F, P F → s ≤ F.card → Q F) :
    (∀ F, (P F ∧ ∀ G, P G → G.card ≤ F.card) ↔ Q F) ∧
      IsGreatest {t : ℕ | ∃ F, P F ∧ F.card = t} s := by
  obtain ⟨F₀, h₀⟩ := hex
  have hle : ∀ G, P G → G.card ≤ s := fun G hG => by
    by_contra h; push Not at h
    exact h.ne' (hcard G (hup G hG h.le))
  refine ⟨fun F => ⟨fun ⟨h1, h2⟩ => hup F h1 (hcard F₀ h₀ ▸ h2 F₀ (hfree F₀ h₀)),
    fun h => ⟨hfree F h, fun G hG => (hle G hG).trans (hcard F h).ge⟩⟩,
    ⟨F₀, hfree F₀ h₀, hcard F₀ h₀⟩, ?_⟩
  rintro _ ⟨G, hG, rfl⟩; exact hle G hG

/-- The construction exists for large `n`, avoids both configurations and has the stated size. -/
lemma star_facts {n r l : ℕ} (hl : 1 ≤ l) (hn : 4 * l + 3 ≤ n) :
    (∃ F : Family n, StarFamily r (2 * l + 2) F) ∧
      ∀ F : Family n, StarFamily r (2 * l + 2) F → StarPairFree r (2 * l + 2) F ∧
        F.card = coreSize r (2 * l + 2) n := by
  constructor
  · obtain ⟨C, -⟩ := Cfg.exists_of_embedding hl (Fin.castLEEmb hn)
    exact ⟨_, (starFamily_iff hl).mpr ⟨C, rfl⟩⟩
  · intro F hF
    obtain ⟨C, rfl⟩ := (starFamily_iff hl).mp hF
    refine ⟨⟨⟨fun X hX => (mem_powersetCard.mp (mem_filter.mp hX).1).2, C.no_star r⟩,
      C.no_two_stars r⟩, ?_⟩
    rw [C.fam_card (disjoint_empty_left _), card_empty, Nat.sub_zero, Nat.sub_self, zero_add]

/-- Both star problems in one statement. -/
theorem star_classification (r k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((∀ F : Family n, (StarFree r k F ∧ ∀ G : Family n, StarFree r k G → G.card ≤ F.card) ↔
          StarFamily r k F) ∧
        IsGreatest {s : ℕ | ∃ F : Family n, StarFree r k F ∧ F.card = s} (coreSize r k n)) ∧
      (∀ F : Family n, (StarPairFree r k F ∧ ∀ G : Family n, StarPairFree r k G →
          G.card ≤ F.card) ↔ StarFamily r k F) ∧
        IsGreatest {s : ℕ | ∃ F : Family n, StarPairFree r k F ∧ F.card = s} (coreSize r k n) := by
  obtain ⟨l, rfl, hl⟩ := exists_param hk he
  obtain ⟨n₀, hup⟩ := star_upper hr hl
  refine ⟨n₀ + 4 * l + 3, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := star_facts (n := n) (r := r) hl (by omega)
  exact ⟨extremal_of_bounds h1 (fun F hF => (h2 F hF).1.1) (fun F hF => (h2 F hF).2)
      fun F hF hv => hup n (by omega) F hF hv,
    extremal_of_bounds h1 (fun F hF => (h2 F hF).1) (fun F hF => (h2 F hF).2)
      fun F hF hv => hup n (by omega) F hF.1 hv⟩

/-- **Extremal families for the linear star.** -/
theorem star_extremizers (r k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Family n,
      (StarFree r k F ∧ ∀ G : Family n, StarFree r k G → G.card ≤ F.card) ↔ StarFamily r k F := by
  obtain ⟨N, h⟩ := star_classification r k hr hk he
  exact ⟨N, fun n hn => (h n hn).1.1⟩

/-- **Turán number of the linear star.** -/
theorem star_turan_number (r k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsGreatest {s : ℕ | ∃ F : Family n, StarFree r k F ∧ F.card = s} (coreSize r k n) := by
  obtain ⟨N, h⟩ := star_classification r k hr hk he
  exact ⟨N, fun n hn => (h n hn).1.2⟩

/-- **Extremal families for the linear star together with two disjoint smaller stars.** -/
theorem star_pair_extremizers (r k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Family n,
      (StarPairFree r k F ∧ ∀ G : Family n, StarPairFree r k G → G.card ≤ F.card) ↔
        StarFamily r k F := by
  obtain ⟨N, h⟩ := star_classification r k hr hk he
  exact ⟨N, fun n hn => (h n hn).2.1⟩

/-- **Turán number of the linear star together with two disjoint smaller stars.** -/
theorem star_pair_turan_number (r k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsGreatest {s : ℕ | ∃ F : Family n, StarPairFree r k F ∧ F.card = s} (coreSize r k n) := by
  obtain ⟨N, h⟩ := star_classification r k hr hk he
  exact ⟨N, fun n hn => (h n hn).2.2⟩

/-- The tree problem in one statement. The hypothesis `2 * |A| ≤ m` is not needed. -/
theorem tree_classification (r m k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m)) (ht : T.IsTree)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k) :
    let q := A.card - 1
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ F : Family n, (Free T r F ∧ ∀ G : Family n, Free T r G → G.card ≤ F.card) ↔
        TreeFamily r q k F) ∧
      IsGreatest {s : ℕ | ∃ F : Family n, Free T r F ∧ F.card = s}
        (n.choose r - (n - q).choose r + coreSize r k (n - q)) := by
  obtain ⟨l, rfl, hl⟩ := exists_param hk he
  have hdeg : ∀ x, T.degree x = (nb T x).card := fun x => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; rw [SimpleGraph.mem_neighborFinset, mem_nb]
  simp only [hdeg] at hd
  obtain ⟨x₀, hx₀, h₀⟩ := hd.1
  intro q
  have hA : A.card = q + 1 := by have := card_pos.mpr ⟨x₀, hx₀⟩; omega
  obtain ⟨n₀, hup⟩ := tree_upper hr hl ht.isAcyclic hp ⟨x₀, hx₀, h₀⟩ hA
  refine ⟨n₀ + q + 4 * l + 3, fun n hn => extremal_of_bounds ?_ (fun F hF => ?_) (fun F hF => ?_)
    fun F hF hv => hup n (by omega) F hF hv⟩
  · obtain ⟨C, -⟩ := Cfg.exists_of_embedding hl (Fin.castLEEmb (by omega : 4 * l + 3 ≤ n))
    obtain ⟨W, hW, hWc⟩ := exists_subset_card_eq (s := univ \ C.S) (n := q) (by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, C.card_S]; omega)
    exact ⟨_, (treeFamily_iff hl).mpr ⟨C, W, hWc,
      disjoint_left.mpr fun x hx => (mem_sdiff.mp (hW hx)).2, rfl⟩⟩
  · obtain ⟨C, W, hW, -, rfl⟩ := (treeFamily_iff hl).mp hF
    exact C.fam_free hl ht.isAcyclic hp (fun x hx => hd.2 ⟨x, hx, rfl⟩) (by omega)
  · obtain ⟨C, W, hW, hWS, rfl⟩ := (treeFamily_iff hl).mp hF
    rw [C.fam_card hWS, hW]

/-- **Extremal families for expanded trees.** `T` is a tree with colour classes `A` and its
complement, `A` is not the larger one, and the minimum degree over `A` is `k`. -/
theorem tree_extremizers (r m k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m)) (ht : T.IsTree)
    (_ha : 2 * A.card ≤ m) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Family n,
      (Free T r F ∧ ∀ G : Family n, Free T r G → G.card ≤ F.card) ↔
        TreeFamily r (A.card - 1) k F := by
  obtain ⟨N, h⟩ := tree_classification r m k hr hk he T A ht hp hd
  exact ⟨N, fun n hn => (h n hn).1⟩

/-- **Turán number of expanded trees.** With `q = |A| - 1` it is
`C(n, r) - C(n - q, r) + c_r(n - q)`. -/
theorem tree_turan_number (r m k : ℕ) (hr : 4 ≤ r) (hk : 4 ≤ k) (he : Even k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m)) (ht : T.IsTree)
    (_ha : 2 * A.card ≤ m) (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsGreatest {s : ℕ | ∃ F : Family n, Free T r F ∧ F.card = s}
        (n.choose r - (n - (A.card - 1)).choose r + coreSize r k (n - (A.card - 1))) := by
  obtain ⟨N, h⟩ := tree_classification r m k hr hk he T A ht hp hd
  exact ⟨N, fun n hn => (h n hn).2⟩

/-! ### The core graph and the extra traces -/

/-- The core graph has `k² - 3k/2` edges, degree `k - 2` at `x` and degree `k - 1` elsewhere. -/
theorem core_graph (k : ℕ) (hk : 4 ≤ k) (he : Even k) :
    (prs (coreGr k false (2 * k - 1))).card = k ^ 2 - 3 * k / 2 ∧
      ∀ v : Fin (2 * k - 1), (nb (coreGr k false (2 * k - 1)) v).card =
        if v.val = 2 * (k - 1) then k - 2 else k - 1 := by
  obtain ⟨l, rfl, hl⟩ := exists_param hk he
  have key : ∀ h, h = 4 * l + 3 → (prs (coreGr (2 * l + 2) false h)).card =
      (2 * l + 1) * (2 * l + 1) + l ∧ ∀ v : Fin h, (nb (coreGr (2 * l + 2) false h) v).card =
        if v.val = 4 * l + 2 then 2 * l else 2 * l + 1 := by
    rintro _ rfl
    obtain ⟨C, hu⟩ := Cfg.exists_of_embedding hl (Function.Embedding.refl (Fin (4 * l + 3)))
    have hG : coreGr (2 * l + 2) false (4 * l + 3) = C.G := by
      ext i j; exact (hu.adj i j).symm
    have hS : ∀ v, v ∈ C.S := fun v => by rw [← hu.im]; simp
    rw [hG]
    refine ⟨C.edges, fun v => ?_⟩
    have hz := hu.z v
    rw [Function.Embedding.refl_apply] at hz
    by_cases h : v = C.z
    · rw [ite_eq_left (hz.mp h), h, C.deg_z]
    · rw [ite_eq_right fun h' => h (hz.mpr h'), C.deg (hS v) h]
  obtain ⟨h1, h2⟩ := key (2 * (2 * l + 2) - 1) (by omega)
  refine ⟨?_, fun v => ?_⟩
  · rw [h1, show 3 * (2 * l + 2) / 2 = 3 * l + 3 by omega]
    refine (Nat.sub_eq_of_eq_add ?_).symm; ring
  · rw [h2, show 2 * (2 * l + 2 - 1) = 4 * l + 2 by omega]
    split_ifs <;> omega

/-- A permitted trace in which `x` is isolated and which omits `v_*` has at least `k / 2 + 2`
points. -/
theorem extra_trace_card (k : ℕ) (hk : 4 ≤ k) (he : Even k) (Q : Finset (Fin (2 * k - 1)))
    (hQ : Allowed k Q) (hx : ¬ ∀ i ∈ Q, ∃ j ∈ Q, Core k false i.val j.val)
    (hv : ∀ i ∈ Q, i.val ≠ 2 * (k - 1) - 1) : k / 2 + 2 ≤ Q.card := by
  obtain ⟨l, rfl, hl⟩ := exists_param hk he
  have e : (2 * l + 2 - 1) / 2 = l := by omega
  rcases hQ with h | ⟨⟨x, hxQ, h1⟩, -, -, ⟨y, hyQ, h2, h3⟩, h4⟩
  · exact absurd h.2 hx
  have hU := h4.resolve_left fun ⟨i, hi, h⟩ => hv i hi h
  rw [e] at hU h2
  let T : Finset (Fin (2 * (2 * l + 2) - 1)) := univ.filter fun i => l ≤ i.val ∧ i.val < 2 * l + 1
  have hT : T.card = l + 1 := by
    rw [← card_image_of_injective _ Fin.val_injective]
    have : T.image Fin.val = Ico l (2 * l + 1) := by
      ext i; simp only [T, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
      exact ⟨fun ⟨j, h, e⟩ => e ▸ h, fun h => ⟨⟨i, by omega⟩, h, rfl⟩⟩
    rw [this, Nat.card_Ico]; omega
  have hyT : y ∉ T := fun h => by have := (mem_filter.mp h).2; omega
  have hxT : x ∉ insert y T := fun h => by
    rcases mem_insert.mp h with h | h
    · rw [h] at h1; omega
    · have := (mem_filter.mp h).2; omega
  have : insert x (insert y T) ⊆ Q := insert_subset hxQ (insert_subset hyQ fun i hi => by
    have h5 := (mem_filter.mp hi).2
    have h6 : i.val < 2 * l + 2 - 1 := h5.2
    exact hU i h5.1 h6)
  have := card_le_card this
  rw [card_insert_of_notMem hxT, card_insert_of_notMem hyT, hT] at this
  omega

end

end HouWangEvenLinearStars

/-! The next statement is outside the scope of classical decidability, so that the kernel can check
all subsets. -/

namespace HouWangEvenLinearStars

open HouWangSharedNeighbors

set_option synthInstance.maxSize 1000 in
/-- For `k = 4` the only permitted trace in which `x` is isolated and which omits `v_*` is
`{x, u₂, u₃, v₂}`. -/
theorem extra_trace_four (Q : Finset (Fin (2 * 4 - 1))) :
    (Allowed 4 Q ∧ (¬ ∀ i ∈ Q, ∃ j ∈ Q, Core 4 false i.val j.val) ∧
      ∀ i ∈ Q, i.val ≠ 2 * (4 - 1) - 1) ↔ Q = {6, 1, 2, 4} := by
  simp only [Allowed, Core, Bool.false_eq_true, ite_false]
  revert Q
  decide +kernel

open Finset HouWangSharedNeighbors

set_option synthInstance.maxSize 1000 in
/-- Membership in the family of permitted traces is decidable. -/
instance {k h : ℕ} : DecidablePred (Allowed k (h := h)) := fun Q => by
  simp only [Allowed, Core, Bool.false_eq_true, ite_false]
  infer_instance

/-- For `k = 4` there are 10, 21 and 31 permitted traces with 2, 3 and 4 points, and none with
fewer. -/
theorem allowed_four_counts :
    ∀ j ∈ range 5, ((univ : Finset (Finset (Fin (2 * 4 - 1)))).filter
      fun Q => Allowed 4 Q ∧ Q.card = j).card =
        if j = 2 then 10 else if j = 3 then 21 else if j = 4 then 31 else 0 := by
  decide +kernel

/-- The number `c_4(N)` for four petals. -/
theorem coreSize_four (N : ℕ) :
    coreSize 4 4 N = 10 * (N - 7).choose 2 + 21 * (N - 7) + 31 := by
  have h₀ : coreSize 4 4 N = ∑ Q ∈ (univ : Finset (Finset (Fin (2 * 4 - 1)))).filter
      (fun Q => Allowed 4 Q ∧ Q.card ≤ 4), (N - 7).choose (4 - Q.card) := by
    unfold coreSize; congr!
  have h : coreSize 4 4 N = ∑ j ∈ range 5, ((univ : Finset (Finset (Fin (2 * 4 - 1)))).filter
      fun Q => Allowed 4 Q ∧ Q.card = j).card * (N - 7).choose (4 - j) := by
    rw [h₀, ← sum_fiberwise_of_maps_to (t := range 5) (g := card) (fun Q hQ => by
      have := (mem_filter.mp hQ).2.2; exact mem_range.mpr (by omega))]
    refine sum_congr rfl fun j hj => ?_
    rw [card_eq_sum_ones, sum_mul]
    refine sum_congr ?_ fun Q hQ => ?_
    · ext Q
      have := mem_range.mp hj
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    · rw [(mem_filter.mp hQ).2.2, one_mul]
  have h' : coreSize 4 4 N = ∑ j ∈ range 5,
      (if j = 2 then 10 else if j = 3 then 21 else if j = 4 then 31 else 0) *
        (N - 7).choose (4 - j) := by
    rw [h]
    refine sum_congr rfl fun j hj => ?_
    rw [← allowed_four_counts j hj]
  rw [h']
  simp [sum_range_succ]

/-- For `r = k = 4` and all large `n`, both star problems have maximum
`10 C(n - 7, 2) + 21 (n - 7) + 31`. -/
theorem star_turan_number_four :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      IsGreatest {s : ℕ | ∃ F : Family n, StarFree 4 4 F ∧ F.card = s}
        (10 * (n - 7).choose 2 + 21 * (n - 7) + 31) ∧
      IsGreatest {s : ℕ | ∃ F : Family n, StarPairFree 4 4 F ∧ F.card = s}
        (10 * (n - 7).choose 2 + 21 * (n - 7) + 31) := by
  obtain ⟨N₁, h₁⟩ := star_turan_number 4 4 le_rfl le_rfl (by decide)
  obtain ⟨N₂, h₂⟩ := star_pair_turan_number 4 4 le_rfl le_rfl (by decide)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [← coreSize_four n]
  exact ⟨h₁ n ((le_max_left _ _).trans hn), h₂ n ((le_max_right _ _).trans hn)⟩

end HouWangEvenLinearStars
