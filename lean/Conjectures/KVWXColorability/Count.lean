import Conjectures.KVWXColorability.Bound

/-!
# The bound for one edge set

`signed_bound`: the sum of the weights of all valid configurations on a test graph with `t`
vertices and `m` edges is at most `n^(-b t) exp (K (t log (2+t) + m))`.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace KVWXColorability

variable {n q T : ℕ}

/-! ### Cancellation on a small component -/

/-- The factor of one maximal block in the leading term. -/
noncomputable def gfac (q : ℕ) (M : Finset (Sym2 (Fin n))) (o : Option (Fin n)) : ℝ :=
  o.elim ((-1) ^ M.card / (q : ℝ) ^ ((verts M).card - 1)) (fun _ => (1 / 3) ^ M.card * coefB q M)

lemma gfac_some_eq {M : Finset (Sym2 (Fin n))} (r : Fin n) :
    gfac q M (some r)
      = (-1) ^ (M.card + 1) / (q : ℝ) ^ ((verts M).card - 1) / (verts M).card := by
  have h : (1 / 3 : ℝ) ^ M.card * 3 ^ M.card = 1 := by
    rw [← mul_pow]; norm_num
  change (1 / 3 : ℝ) ^ M.card * ((-1) ^ (M.card + 1) * 3 ^ M.card /
    ((verts M).card * (q : ℝ) ^ ((verts M).card - 1))) = _
  rw [mul_div_assoc', show (1 / 3 : ℝ) ^ M.card * ((-1) ^ (M.card + 1) * 3 ^ M.card)
    = (-1) ^ (M.card + 1) * ((1 / 3) ^ M.card * 3 ^ M.card) by ring, h, mul_one, div_div,
    mul_comm]

lemma sum_gfac {M : Finset (Sym2 (Fin n))} (hM : IsBlock M) :
    ∑ o ∈ insertNone (verts M), gfac q M o = 0 := by
  have hv : ((verts M).card : ℝ) ≠ 0 := by
    have := hM.two_le
    exact Nat.cast_ne_zero.2 (by omega)
  rw [sum_insertNone]
  simp only [gfac_some_eq]
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hv]
  change (-1 : ℝ) ^ M.card / (q : ℝ) ^ ((verts M).card - 1) + _ = 0
  rw [pow_succ]
  ring

lemma abs_gfac_le {M : Finset (Sym2 (Fin n))} (hM : IsBlock M) (o : Option (Fin n)) :
    |gfac q M o| ≤ 1 / (q : ℝ) ^ ((verts M).card - 1) := by
  cases o with
  | none =>
    change |(-1 : ℝ) ^ M.card / (q : ℝ) ^ ((verts M).card - 1)| ≤ _
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
  | some r =>
    have h1 : (1 : ℝ) ≤ (verts M).card := by
      have := hM.two_le
      exact_mod_cast (show 1 ≤ (verts M).card by omega)
    rw [gfac_some_eq, abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ ((verts M).card - 1)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((verts M).card : ℝ))]
    exact div_le_self (by positivity) h1

section Local

variable {G : Finset (Sym2 (Fin n))} (hG : ∀ e ∈ G, ¬ e.IsDiag)
include hG

lemma isBlock_edge {e : Sym2 (Fin n)} (he : e ∈ G) : IsBlock ({e} : Finset (Sym2 (Fin n))) := by
  have hd := hG e he
  clear he
  induction e using Sym2.ind with
  | _ x y => exact isBlock_singleton (by simpa using hd)

lemma maxBlocks_biUnion : (maxBlocks G).biUnion id = G := by
  refine Subset.antisymm (biUnion_subset.2 fun M hM => (mem_maxBlocks.1 hM).1) fun e he => ?_
  obtain ⟨M, hM, h⟩ := exists_maxBlock (singleton_subset_iff.2 he) (isBlock_edge hG he)
  exact mem_biUnion.2 ⟨M, hM, h (mem_singleton_self _)⟩

lemma maxBlocks_disjoint :
    (maxBlocks G : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id := by
  intro M hM N hN hne
  refine disjoint_left.2 fun e heM heN => hne ?_
  exact maxBlocks_unique (hG e ((mem_maxBlocks.1 hM).1 heM)) hM hN heM heN

lemma card_maxBlocks_le : (maxBlocks G).card ≤ G.card := by
  conv_rhs => rw [← maxBlocks_biUnion hG]
  rw [card_biUnion (maxBlocks_disjoint hG), card_eq_sum_ones]
  exact sum_le_sum fun M hM => (mem_maxBlocks.1 hM).2.1.nonempty.card_pos

/-- The weight of a local configuration is the leading term times a probability ratio. -/
lemma wt_loc (a : Finset (Sym2 (Fin n)) → Option (Fin n)) (hq : 0 < q) :
    wt q G (loc G a) = (∏ M ∈ maxBlocks G, gfac q M (a M)) *
      (prS q G (loc G a).1 * (q : ℝ) ^ (∑ M ∈ locE G a, ((verts M).card - 1))) := by
  classical
  set R := (maxBlocks G).filter (fun M => ¬ a M = none) with hR
  have hE : (locE G a : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id :=
    (maxBlocks_disjoint hG).subset (coe_subset.2 (filter_subset _ _))
  have hRd : (R : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint id :=
    (maxBlocks_disjoint hG).subset (coe_subset.2 (filter_subset _ _))
  have hScard : (loc G a).1.card = ∑ M ∈ locE G a, M.card := card_biUnion hE
  have hsd : G \ (loc G a).1 = R.biUnion id := by
    ext e
    rw [mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨he, hn⟩
      rw [← maxBlocks_biUnion hG, mem_biUnion] at he
      obtain ⟨M, hM, heM⟩ := he
      refine ⟨M, mem_filter.2 ⟨hM, fun h => hn ?_⟩, heM⟩
      exact mem_biUnion.2 ⟨M, mem_filter.2 ⟨hM, h⟩, heM⟩
    · rintro ⟨M, hM, heM⟩
      obtain ⟨hMm, hMa⟩ := mem_filter.1 hM
      have heG := (mem_maxBlocks.1 hMm).1 heM
      refine ⟨heG, fun h => ?_⟩
      obtain ⟨N, hN, heN⟩ := mem_biUnion.1 h
      obtain ⟨hNm, hNa⟩ := mem_filter.1 hN
      exact hMa (maxBlocks_unique (hG e heG) hMm hNm heM heN ▸ hNa)
  have hocc : ∏ p ∈ occ (loc G a).2, coefB q p.2 = ∏ M ∈ R, coefB q M := by
    rw [occ_prod (loc G a).2 (fun _ B => coefB q B)]
    have h1 := prod_fiberwise_of_maps_to (s := maxBlocks G) (t := univ) (g := a)
      (fun _ _ => mem_univ _) (fun M => if a M = none then 1 else coefB q M)
    rw [Fintype.prod_option] at h1
    have h2 : ∏ M ∈ (maxBlocks G).filter (fun M => a M = none),
        (if a M = none then (1 : ℝ) else coefB q M) = 1 :=
      prod_eq_one fun M hM => ite_eq_left (mem_filter.1 hM).2
    have h3 : ∀ i, ∏ M ∈ (maxBlocks G).filter (fun M => a M = some i),
        (if a M = none then (1 : ℝ) else coefB q M) = ∏ B ∈ (loc G a).2 i, coefB q B := by
      intro i
      refine prod_congr rfl fun M hM => ite_eq_right fun h => ?_
      rw [(mem_filter.1 hM).2] at h
      exact Option.some_ne_none i h
    rw [h2, one_mul, prod_congr rfl fun i _ => h3 i] at h1
    rw [h1, hR, prod_filter]
    exact prod_congr rfl fun M _ => by rw [ite_not]
  have hg : ∏ M ∈ maxBlocks G, gfac q M (a M)
      = (∏ M ∈ locE G a, ((-1) ^ M.card / (q : ℝ) ^ ((verts M).card - 1))) *
        ∏ M ∈ R, ((1 / 3) ^ M.card * coefB q M) := by
    rw [← prod_filter_mul_prod_filter_not (maxBlocks G) (fun M => a M = none), ← hR]
    congr 1
    · exact prod_congr rfl fun M hM => by rw [(mem_filter.1 hM).2]; rfl
    · refine prod_congr rfl fun M hM => ?_
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hM).2
      rw [hr]; rfl
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have e1 : ∏ M ∈ locE G a, ((-1 : ℝ) ^ M.card / (q : ℝ) ^ ((verts M).card - 1))
      = (-1) ^ (∑ M ∈ locE G a, M.card) / (q : ℝ) ^ (∑ M ∈ locE G a, ((verts M).card - 1)) := by
    rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  have e2 : ∏ M ∈ R, ((1 / 3 : ℝ) ^ M.card * coefB q M)
      = (1 / 3) ^ (∑ M ∈ R, M.card) * ∏ M ∈ R, coefB q M := by
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  have e3 : (G \ (loc G a).1).card = ∑ M ∈ R, M.card := by
    rw [hsd, card_biUnion hRd]; rfl
  unfold wt
  rw [hocc, hg, e1, e2, e3, hScard]
  have hx : (q : ℝ) ^ (∑ M ∈ locE G a, ((verts M).card - 1)) ≠ 0 := pow_ne_zero _ hqr
  generalize (q : ℝ) ^ (∑ M ∈ locE G a, ((verts M).card - 1)) = y at hx ⊢
  generalize ∏ M ∈ R, coefB q M = c
  generalize prS q G (loc G a).1 = z
  field_simp

/-- The probability of exactly the prescribed equalities is close to `q^(-rank)`. -/
lemma prS_loc_ge (a : Finset (Sym2 (Fin n)) → Option (Fin n)) (hq : 0 < q) :
    (1 / (q : ℝ) ^ (∑ M ∈ locE G a, ((verts M).card - 1))) * (1 - G.card / q)
      ≤ prS q G (loc G a).1 := by
  set E := locE G a with hE
  set S := (loc G a).1 with hS
  set r := ∑ M ∈ E, ((verts M).card - 1) with hr
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hne : ∀ M ∈ E, (verts M).Nonempty := fun M hM =>
    card_pos.1 (Nat.zero_lt_two.trans_le (mem_maxBlocks.1 (mem_filter.1 hM).1).2.1.two_le)
  have hEf : HForest verts E := (maxBlocks_forest G).mono (filter_subset _ _)
  set I : (Fin n → Fin q) → ℝ := fun L =>
    if ∀ M ∈ E, ∀ x ∈ verts M, ∀ y ∈ verts M, L x = L y then 1 else 0 with hI
  have h0 : 𝔼 L, I L = 1 / (q : ℝ) ^ r := by
    have h := prob_const_on_forest (P := verts) (s := E) hEf hne hq
    rw [← hr] at h
    rw [← h]
    refine expect_congr rfl fun L _ => ?_
    simp only [hI]
    split_ifs <;> rfl
  have h1 : ∀ e ∈ G \ S,
      𝔼 L : Fin n → Fin q, (if Mono L e then I L else 0) ≤ 1 / (q : ℝ) ^ (r + 1) := by
    intro e he
    obtain ⟨heG, heS⟩ := mem_sdiff.1 he
    obtain ⟨M0, hM0, hsub⟩ := exists_maxBlock (singleton_subset_iff.2 heG) (isBlock_edge hG heG)
    have heM0 := hsub (mem_singleton_self _)
    have hM0E : M0 ∉ E := fun h => heS (mem_biUnion.2 ⟨M0, h, heM0⟩)
    set P : Finset (Sym2 (Fin n)) → Finset (Fin n) := fun M =>
      if M = M0 then verts {e} else verts M with hP
    have hPE : ∀ M ∈ E, P M = verts M := fun M hM => ite_eq_right fun h : M = M0 => hM0E (h ▸ hM)
    have hPM0 : P M0 = verts {e} := ite_eq_left rfl
    have he2 : (verts ({e} : Finset (Sym2 (Fin n)))).card = 2 := by
      have hd := hG e heG
      have hle := card_verts_le ({e} : Finset (Sym2 (Fin n)))
      have hge := (isBlock_edge hG heG).two_le
      rw [card_singleton] at hle
      omega
    have hPf : HForest P (insert M0 E) := by
      refine ((maxBlocks_forest G).mono (insert_subset hM0 (filter_subset _ _))).shrink
        (fun M _ => ?_) (fun M hM => ?_)
      · simp only [hP]
        split
        · next h => exact h ▸ verts_mono hsub
        · exact Subset.refl _
      · rcases mem_insert.1 hM with rfl | hM
        · rw [hPM0]; exact card_pos.1 (by omega)
        · rw [hPE M hM]; exact hne M hM
    have hPne : ∀ M ∈ insert M0 E, (P M).Nonempty := by
      intro M hM
      rcases mem_insert.1 hM with rfl | hM
      · rw [hPM0]; exact card_pos.1 (by omega)
      · rw [hPE M hM]; exact hne M hM
    have h2 := prob_const_on_forest (P := P) (s := insert M0 E) hPf hPne hq
    have h3 : ∑ M ∈ insert M0 E, ((P M).card - 1) = r + 1 := by
      rw [sum_insert hM0E, hPM0, he2,
        sum_congr rfl (g := fun M => (verts M).card - 1) (fun M hM => by rw [hPE M hM]), ← hr,
        add_comm]
    rw [h3] at h2
    rw [← h2]
    refine expect_le_expect fun L _ => ?_
    split
    swap
    · split <;> positivity
    next hm =>
    simp only [hI]
    split
    swap
    · split <;> positivity
    next hc =>
    rw [ite_eq_left]
    intro M hM x hx y hy
    rcases mem_insert.1 hM with rfl | hM
    · rw [hPM0] at hx hy
      exact const_of_mono (isBlock_edge hG heG) (fun e' he' => by
        rw [mem_singleton] at he'; rw [he']; exact hm) x hx y hy
    · rw [hPE M hM] at hx hy
      exact hc M hM x hx y hy
  have h2 : ∀ L : Fin n → Fin q, I L - ∑ e ∈ G \ S, (if Mono L e then I L else 0)
      ≤ if (∀ e ∈ G, Mono L e ↔ e ∈ S) then 1 else 0 := by
    intro L
    have hI0 : 0 ≤ I L := by simp only [hI]; split <;> positivity
    have hsum0 : 0 ≤ ∑ e ∈ G \ S, (if Mono L e then I L else 0) :=
      sum_nonneg fun e _ => by split <;> [exact hI0; exact le_rfl]
    have hind : (0 : ℝ) ≤ if (∀ e ∈ G, Mono L e ↔ e ∈ S) then 1 else 0 := by
      split <;> positivity
    by_cases hc : ∀ M ∈ E, ∀ x ∈ verts M, ∀ y ∈ verts M, L x = L y
    swap
    · have : I L = 0 := ite_eq_right hc
      linarith
    have hIL : I L = 1 := ite_eq_left hc
    by_cases hm : ∃ e ∈ G \ S, Mono L e
    · obtain ⟨e, he, hem⟩ := hm
      have := single_le_sum (f := fun e => if Mono L e then I L else 0)
        (fun e _ => by split <;> [exact hI0; exact le_rfl]) he
      rw [ite_eq_left hem] at this
      linarith
    rw [ite_eq_left (show ∀ e ∈ G, Mono L e ↔ e ∈ S from fun e he => ?_)]
    · linarith
    refine ⟨fun h => by_contra fun hn => hm ⟨e, mem_sdiff.2 ⟨he, hn⟩, h⟩, fun h => ?_⟩
    obtain ⟨M, hM, heM⟩ := mem_biUnion.1 h
    induction e using Sym2.ind with
    | _ x y =>
      rw [mono_mk]
      exact hc M hM x (mem_verts.2 ⟨_, heM, Sym2.mem_mk_left _ _⟩) y
        (mem_verts.2 ⟨_, heM, Sym2.mem_mk_right _ _⟩)
  have h3 : 𝔼 L, I L - ∑ e ∈ G \ S, 𝔼 L : Fin n → Fin q, (if Mono L e then I L else 0)
      ≤ prS q G S := by
    rw [← expect_sum_comm, ← expect_sub_distrib]
    exact expect_le_expect fun L _ => h2 L
  refine le_trans ?_ h3
  have h4 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul] at h4
  have h5 : ((G \ S).card : ℝ) * (1 / (q : ℝ) ^ (r + 1)) ≤ G.card * (1 / (q : ℝ) ^ (r + 1)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) (by positivity)
  have h6 : (1 / (q : ℝ) ^ r) * (1 - G.card / q)
      = 1 / (q : ℝ) ^ r - G.card * (1 / (q : ℝ) ^ (r + 1)) := by
    rw [pow_succ]; field_simp
  rw [h0, h6]
  linarith

end Local

/-- **Cancellation.** The sum over the local configurations of a component on at most `T + 1`
vertices is of order `q^(-|C|)`. -/
lemma lambda_bound (hq : 0 < q) {G : Finset (Sym2 (Fin n))} (hG : ∀ e ∈ G, ¬ e.IsDiag)
    (hconn : ConnOn G (verts G)) (hne : (verts G).Nonempty) (hsize : (verts G).card ≤ T + 1) :
    |∑ a ∈ assigns G, wt q G (loc G a)|
      ≤ (T + 2) ^ (T + 1) ^ 2 * (T + 1) ^ 2 / (q : ℝ) ^ (verts G).card := by
  classical
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hGc : G.card ≤ (T + 1) ^ 2 := by
    have h1 := card_le_sq_verts hG
    have h2 := Nat.pow_le_pow_left hsize 2
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨e0, he0, _⟩ := mem_verts.1 hv
  obtain ⟨M0, hM0, _⟩ := exists_maxBlock (singleton_subset_iff.2 he0) (isBlock_edge hG he0)
  set ρ := ∑ M ∈ maxBlocks G, ((verts M).card - 1) with hρ
  have hρC : ρ + 1 = (verts G).card := by
    refine le_antisymm ?_ ?_
    · have h1 := maxBlocks_forest G (maxBlocks G) (Subset.refl _) ⟨M0, hM0⟩
      exact h1.trans (card_le_card (biUnion_subset.2 fun M hM =>
        verts_mono (mem_maxBlocks.1 hM).1))
    · have hcon : HConn verts (maxBlocks G) := by
        intro S hS ⟨u, hu⟩
        obtain ⟨huU, huS⟩ := mem_inter.1 hu
        have hU : (maxBlocks G).biUnion verts = verts G := by
          refine Subset.antisymm (biUnion_subset.2 fun M hM =>
            verts_mono (mem_maxBlocks.1 hM).1) fun w hw => ?_
          obtain ⟨e, he, hwe⟩ := mem_verts.1 hw
          rw [← maxBlocks_biUnion hG, mem_biUnion] at he
          obtain ⟨M, hM, heM⟩ := he
          exact mem_biUnion.2 ⟨M, hM, mem_verts.2 ⟨e, heM, hwe⟩⟩
        rw [hU] at huU ⊢
        intro w hw
        have key : ∀ a b, (fromEdgeSet (G : Set (Sym2 (Fin n)))).Walk a b → a ∈ S → b ∈ S := by
          intro a b p
          induction p with
          | nil => exact id
          | @cons a c b hadj p ih =>
            intro ha
            rw [fromEdgeSet_adj] at hadj
            have he := mem_coe.1 hadj.1
            rw [← maxBlocks_biUnion hG, mem_biUnion] at he
            obtain ⟨M, hM, heM⟩ := he
            refine ih (hS M hM ⟨a, mem_inter.2 ⟨mem_verts.2 ⟨_, heM, Sym2.mem_mk_left _ _⟩, ha⟩⟩
              (mem_verts.2 ⟨_, heM, Sym2.mem_mk_right _ _⟩))
        obtain ⟨p⟩ := hconn u huU w hw
        exact key u w p huS
      have h1 := hcon.card_le (R := {M0}) (singleton_subset_iff.2 hM0) (by
        rw [singleton_biUnion]
        exact card_pos.1 (Nat.zero_lt_two.trans_le (mem_maxBlocks.1 hM0).2.1.two_le))
      rw [singleton_biUnion, sdiff_singleton_eq_erase] at h1
      have h2 : (maxBlocks G).biUnion verts = verts G := by
        refine Subset.antisymm (biUnion_subset.2 fun M hM =>
          verts_mono (mem_maxBlocks.1 hM).1) fun w hw => ?_
        obtain ⟨e, he, hwe⟩ := mem_verts.1 hw
        rw [← maxBlocks_biUnion hG, mem_biUnion] at he
        obtain ⟨M, hM, heM⟩ := he
        exact mem_biUnion.2 ⟨M, hM, mem_verts.2 ⟨e, heM, hwe⟩⟩
      rw [h2] at h1
      have h3 := add_sum_erase (maxBlocks G) (fun M => (verts M).card - 1) hM0
      have h4 := (mem_maxBlocks.1 hM0).2.1.two_le
      omega
  set θ : (Finset (Sym2 (Fin n)) → Option (Fin n)) → ℝ := fun a =>
    prS q G (loc G a).1 * (q : ℝ) ^ (∑ M ∈ locE G a, ((verts M).card - 1)) with hθ
  set Pg : (Finset (Sym2 (Fin n)) → Option (Fin n)) → ℝ := fun a =>
    ∏ M ∈ maxBlocks G, gfac q M (a M) with hPg
  have hzero : ∑ a ∈ assigns G, Pg a = 0 := by
    set t : Finset (Sym2 (Fin n)) → Finset (Option (Fin n)) := fun M =>
      if M ∈ maxBlocks G then insertNone (verts M) else {none} with ht
    set g : Finset (Sym2 (Fin n)) → Option (Fin n) → ℝ := fun M o =>
      if M ∈ maxBlocks G then gfac q M o else 1 with hg
    have h1 : ∀ a : Finset (Sym2 (Fin n)) → Option (Fin n), Pg a = ∏ M, g M (a M) := by
      intro a
      simp only [hg, hPg]
      rw [prod_ite_mem, univ_inter]
    have h2 : assigns G = Fintype.piFinset t := by
      ext a
      simp only [assigns, ht]
    rw [h2, sum_congr rfl fun a _ => h1 a, ← prod_univ_sum t g]
    refine prod_eq_zero (mem_univ M0) ?_
    simp only [ht, hg, ite_eq_left hM0]
    exact sum_gfac (mem_maxBlocks.1 hM0).2.1
  have hPgle : ∀ a, |Pg a| ≤ 1 / (q : ℝ) ^ ρ := by
    intro a
    rw [hPg]
    dsimp only
    rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun M hM => abs_gfac_le (mem_maxBlocks.1 hM).2.1 (a M))).trans_eq ?_
    rw [prod_div_distrib, prod_const_one, prod_pow_eq_pow_sum]
  have hθ1 : ∀ a, |θ a - 1| ≤ (T + 1) ^ 2 / (q : ℝ) := by
    intro a
    set r := ∑ M ∈ locE G a, ((verts M).card - 1) with hr
    have hqp : (0 : ℝ) < (q : ℝ) ^ r := pow_pos hqr r
    have h1 : θ a ≤ 1 := by
      have h := prS_le hq (F := G) (S := (loc G a).1) loc_S_sub
      rw [maxBlocks_locS, ← hr, le_div_iff₀ hqp] at h
      exact h
    have h2 : 1 - (G.card : ℝ) / q ≤ θ a := by
      have h := mul_le_mul_of_nonneg_right (prS_loc_ge hG a hq) hqp.le
      rw [← hr] at h
      refine le_trans (le_of_eq ?_) h
      field_simp
    have h3 : (G.card : ℝ) / q ≤ (T + 1) ^ 2 / (q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hGc) hqr.le
    have h4 : (0 : ℝ) ≤ (T + 1) ^ 2 / (q : ℝ) := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcount : ((assigns G).card : ℝ) ≤ (T + 2) ^ (T + 1) ^ 2 := by
    have h1 : (assigns G).card ≤ (T + 2) ^ (T + 1) ^ 2 := by
      have h2 : (assigns G).card
          = ∏ M ∈ maxBlocks G, (insertNone (verts M)).card := by
        have : assigns G = Fintype.piFinset (fun M =>
            if M ∈ maxBlocks G then insertNone (verts M) else {none}) := by
          ext a; simp only [assigns]
        rw [this, Fintype.card_piFinset]
        simp only [apply_ite card, card_singleton]
        rw [prod_ite_mem, univ_inter]
      rw [h2]
      refine (prod_le_pow_card (maxBlocks G) _ (T + 2) (fun M hM => ?_)).trans
        (Nat.pow_le_pow_right (by omega) ((card_maxBlocks_le hG).trans hGc))
      rw [card_insertNone]
      have := card_le_card (verts_mono (mem_maxBlocks.1 hM).1)
      omega
    exact_mod_cast h1
  have hsum : ∑ a ∈ assigns G, wt q G (loc G a) = ∑ a ∈ assigns G, Pg a * (θ a - 1) := by
    have : ∀ a, wt q G (loc G a) = Pg a * (θ a - 1) + Pg a := by
      intro a
      rw [wt_loc hG a hq]
      simp only [hPg, hθ]
      ring
    simp only [this]
    rw [sum_add_distrib, hzero, add_zero]
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ a ∈ assigns G, |Pg a * (θ a - 1)|
      ≤ (1 / (q : ℝ) ^ ρ) * ((T + 1) ^ 2 / (q : ℝ)) := by
    intro a _
    rw [abs_mul]
    exact mul_le_mul (hPgle a) (hθ1 a) (abs_nonneg _) (by positivity)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, ← hρC, pow_succ]
  refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_
  field_simp
  exact pow_succ _ _

/-! ### Configurations without tree classes -/

/-- Hidden occurrences. -/
noncomputable def uH (F : Finset (Sym2 (Fin n))) (κ : Config n) : ℕ :=
  ∑ p ∈ occ κ.2, (verts p.2 \ verts F).card

/-- Hidden labels. -/
noncomputable def hH (F : Finset (Sym2 (Fin n))) (κ : Config n) : ℕ :=
  ((occ κ.2).biUnion (fun p => verts p.2 \ verts F)).card

/-- The numerical requirement on `q`. -/
structure Large (n q T : ℕ) (ε : ℝ) : Prop where
  eps : 0 < ε
  eps1 : ε ≤ 1 / 2
  n_pos : 1 ≤ n
  q_ge : (n : ℝ) ^ (1 / 2 + ε) ≤ q
  T_ge : 1 / ε ≤ T

variable {ε : ℝ}

lemma Large.q_pos (h : Large n q T ε) : 0 < q := by
  have h1 : (0 : ℝ) < (n : ℝ) ^ (1 / 2 + ε) :=
    Real.rpow_pos_of_pos (by exact_mod_cast h.n_pos) _
  exact_mod_cast h1.trans_le h.q_ge

lemma Large.n_le (h : Large n q T ε) : n ≤ q ^ 2 := by
  have h0 := h.eps
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h.n_pos
  have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans h.q_ge
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
  norm_num at h3
  exact_mod_cast h3

/-- The gain of one class which is not a small tree. -/
lemma class_gain (h : Large n q T ε) (a s : ℕ) (hs : a ≤ s + 1) (hns : ¬ (s + 1 ≤ a ∧ a ≤ T + 1)) :
    (n : ℝ) ^ ((1 / 2 + ε / 2) * a) ≤ (q : ℝ) ^ s := by
  have h0 := h.eps
  have h1 := h.eps1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.n_pos
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast h.q_pos
  have hqs : ∀ k : ℕ, (n : ℝ) ^ ((1 / 2 + ε) * k) ≤ (q : ℝ) ^ k := by
    intro k
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) h.q_ge k
  by_cases hsa : a ≤ s
  · refine le_trans ?_ ((hqs a).trans (pow_le_pow_right₀ hq hsa))
    exact Real.rpow_le_rpow_of_exponent_le hn
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have has : a = s + 1 := by omega
  have haT : T + 2 ≤ a := by omega
  refine le_trans ?_ (hqs s)
  refine Real.rpow_le_rpow_of_exponent_le hn ?_
  have h2 : (T : ℝ) + 2 ≤ a := by exact_mod_cast haT
  have h3 : (a : ℝ) = s + 1 := by exact_mod_cast has
  have h4 := h.T_ge
  rw [div_le_iff₀ h0] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 h0.le
  nlinarith

/-- The weight of a configuration without tree classes. -/
lemma wt_bound (h : Large n q T ε) {F : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ¬ e.IsDiag)
    {κ : Config n} (hκ : Valid T F κ) (htr : trees T F κ = ∅) :
    |wt q F κ| ≤ 3 ^ (∑ p ∈ occ κ.2, p.2.card) /
      ((n : ℝ) ^ ((1 / 2 + ε / 2) * (verts F).card) * (q : ℝ) ^ uH F κ) := by
  classical
  have hq := h.q_pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  set σ := ∑ p ∈ pieces κ, ((vis F p).card - 1) with hσ
  -- split the pieces into classes
  set V := verts F with hV
  set cl : Piece n → Finset (Fin n) := fun p =>
    V.filter (fun w => ∃ v ∈ vis F p, (link F κ).Reachable v w) with hcl
  set classes := V.image (cls F κ) with hclasses
  have hcls_self : ∀ v ∈ V, v ∈ cls F κ v := fun v hv => mem_cls.2 ⟨hv, .refl _⟩
  have hcls_eq : ∀ v w, w ∈ cls F κ v → cls F κ w = cls F κ v := by
    intro v w hw
    obtain ⟨_, h1⟩ := mem_cls.1 hw
    ext u
    rw [mem_cls, mem_cls]
    exact and_congr_right fun _ => ⟨h1.trans, h1.symm.trans⟩
  have hpc : ∀ p ∈ pieces κ, cl p ∈ classes := by
    intro p hp
    have h2 := (hκ.piece_block hF hp).2
    obtain ⟨v, hv⟩ := card_pos.1 (Nat.zero_lt_two.trans_le h2)
    have hvV := (mem_inter.1 hv).2
    refine mem_image.2 ⟨v, hvV, Finset.ext fun w => ?_⟩
    rw [mem_cls, mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ⟨v, hv, h⟩, fun ⟨u, hu, h⟩ => ?_⟩
    exact (mem_cls.1 (vis_subset_cls hp hv hu)).2.trans h
  have hfib : ∀ J ∈ classes, (pieces κ).filter (fun p => cl p = J) = pcs F κ J := by
    intro J hJ
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hJ
    ext p
    rw [mem_filter, pcs, mem_filter]
    refine and_congr_right fun hp => ?_
    have h2 := (hκ.piece_block hF hp).2
    obtain ⟨u, hu⟩ := card_pos.1 (Nat.zero_lt_two.trans_le h2)
    have huV := (mem_inter.1 hu).2
    have hcu : cl p = cls F κ u := by
      ext w
      rw [mem_cls, mem_filter]
      refine and_congr_right fun _ => ⟨fun ⟨u', hu', h⟩ => ?_, fun h => ⟨u, hu, h⟩⟩
      exact (mem_cls.1 (vis_subset_cls hp hu hu')).2.trans h
    constructor
    · intro h
      rw [← h, hcu]
      exact vis_subset_cls hp hu
    · intro h
      rw [hcu]
      exact hcls_eq v u (h hu)
  have hσsum : σ = ∑ J ∈ classes, ∑ p ∈ pcs F κ J, ((vis F p).card - 1) := by
    rw [hσ, ← sum_fiberwise_of_maps_to hpc]
    exact sum_congr rfl fun J hJ => by rw [hfib J hJ]
  have hVsum : V.card = ∑ J ∈ classes, J.card := by
    rw [card_eq_sum_card_image (cls F κ) V]
    refine sum_congr rfl fun J hJ => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hJ
    congr 1
    ext w
    rw [mem_filter]
    exact ⟨fun ⟨hw, h⟩ => h ▸ hcls_self w hw,
      fun hw => ⟨(mem_cls.1 hw).1, hcls_eq v w hw⟩⟩
  have hgain : (n : ℝ) ^ ((1 / 2 + ε / 2) * V.card) ≤ (q : ℝ) ^ σ := by
    have h1 : (n : ℝ) ^ ((1 / 2 + ε / 2) * V.card)
        = ∏ J ∈ classes, (n : ℝ) ^ ((1 / 2 + ε / 2) * J.card) := by
      rw [← Real.rpow_sum_of_pos hn0, ← mul_sum, ← Nat.cast_sum, ← hVsum]
    rw [h1, hσsum, ← prod_pow_eq_pow_sum]
    refine prod_le_prod₀ (fun _ _ => by positivity) (fun J hJ => ?_)
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hJ
    refine class_gain h _ _ ?_ (fun hc => ?_)
    · have hne : ((vis F) '' (pcs F κ (cls F κ v) : Set (Piece n))).Nonempty := by
        obtain ⟨e, he, hve⟩ := mem_verts.1 (hV ▸ hv)
        obtain ⟨p, hp, hep⟩ := hκ.cover hF he
        have hvp : v ∈ vis F p :=
          mem_inter.2 ⟨mem_verts.2 ⟨e, hep, hve⟩, mem_verts.2 ⟨e, he, hve⟩⟩
        exact ⟨_, p, mem_pcs_of_meet hp hvp (hcls_self v hv), rfl⟩
      obtain ⟨_, p0, hp0, rfl⟩ := hne
      rw [mem_coe] at hp0
      have h2 := (hκ.piece_block hF (mem_filter.1 hp0).1).2
      have h3 := (hκ.hconn hF v).card_le (R := {p0}) (singleton_subset_iff.2 hp0) (by
        rw [singleton_biUnion]; exact card_pos.1 (by omega))
      rw [hκ.biUnion_pcs hF, singleton_biUnion, sdiff_singleton_eq_erase] at h3
      have h4 := add_sum_erase (pcs F κ (cls F κ v)) (fun p => (vis F p).card - 1) hp0
      omega
    · have : cls F κ v ∈ trees T F κ := mem_trees.2 ⟨⟨v, hv, rfl⟩, hc.1, hc.2⟩
      rw [htr] at this
      exact notMem_empty _ this
  -- the weight
  have hdisj : Disjoint ((maxBlocks κ.1).image (fun M => ((none, M) : Piece n)))
      ((occ κ.2).image (fun p => ((some p.1, p.2) : Piece n))) := by
    refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨M, _, rfl⟩ := mem_image.1 hx
    obtain ⟨p, _, hp⟩ := mem_image.1 hy
    exact Option.some_ne_none _ (Prod.mk.inj hp).1
  have hσ2 : σ = (∑ M ∈ maxBlocks κ.1, ((verts M).card - 1))
      + ∑ p ∈ occ κ.2, ((vis F (some p.1, p.2)).card - 1) := by
    rw [hσ, pieces, sum_union hdisj, sum_image (fun x _ y _ h => (Prod.mk.inj h).2),
      sum_image]
    · congr 1
      refine sum_congr rfl fun M hM => ?_
      have : verts M ⊆ V := verts_mono ((mem_maxBlocks.1 hM).1.trans hκ.S_sub)
      rw [vis, ← hV, inter_eq_left.2 this]
    · intro x _ y _ hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      exact Prod.ext (Option.some.inj h1) h2
  have hocc : ∀ p ∈ occ κ.2, |coefB q p.2| ≤ 3 ^ p.2.card /
      (q : ℝ) ^ (((vis F (some p.1, p.2)).card - 1) + (verts p.2 \ V).card) := by
    rintro ⟨i, B⟩ hp
    rw [mem_occ] at hp
    have hb := (hκ.coll i).block B hp
    have h2 := (hκ.piece_block hF (mem_pieces_some.2 hp)).2
    have h3 : ((vis F (some i, B)).card - 1) + (verts B \ V).card = (verts B).card - 1 := by
      have := card_sdiff_add_card_inter (verts B) V
      have e : vis F (some i, B) = verts B ∩ V := rfl
      rw [e] at h2 ⊢
      omega
    have h4 : (1 : ℝ) ≤ (verts B).card := by
      have := hb.two_le
      exact_mod_cast (show 1 ≤ (verts B).card by omega)
    dsimp only
    rw [h3, coefB, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ B.card),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) h4)
  have hprod := prod_le_prod₀ (fun _ _ => abs_nonneg _) hocc
  rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, sum_add_distrib] at hprod
  have hpr := prS_le hq (F := F) hκ.S_sub
  have h3 : |wt q F κ| ≤ prS q F κ.1 * ∏ p ∈ occ κ.2, |coefB q p.2| := by
    unfold wt
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (prS_nonneg _ _), abs_prod, abs_pow]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => abs_nonneg _)
    refine mul_le_of_le_one_right (prS_nonneg _ _) (pow_le_one₀ (abs_nonneg _) ?_)
    rw [abs_of_nonneg (by positivity)]; norm_num
  refine h3.trans ((mul_le_mul hpr hprod (prod_nonneg fun _ _ => abs_nonneg _)
    (by positivity)).trans ?_)
  rw [div_mul_div_comm, one_mul, ← pow_add]
  refine div_le_div_of_nonneg_left (by positivity)
    (mul_pos (Real.rpow_pos_of_pos hn0 _) (pow_pos hqr _)) ?_
  refine (mul_le_mul_of_nonneg_right hgain (by positivity)).trans_eq ?_
  rw [← pow_add, hσ2]
  congr 1
  unfold uH
  rw [← hV]
  omega

/-! ### Induction over the tree classes -/

/-- The configurations which the final count runs over. -/
noncomputable def cand (T : ℕ) (F : Finset (Sym2 (Fin n))) : Finset (Config n) := by
  classical exact univ.filter (fun κ => κ.1 ⊆ F ∧ (∀ i, IsColl T i (κ.2 i)) ∧
    (∀ i, ∀ e ∈ uni (κ.2 i), i ∈ e → e ∈ F) ∧ 2 * hH F κ ≤ uH F κ)

lemma mem_cand {F : Finset (Sym2 (Fin n))} {κ : Config n} :
    κ ∈ cand T F ↔ κ.1 ⊆ F ∧ (∀ i, IsColl T i (κ.2 i)) ∧
      (∀ i, ∀ e ∈ uni (κ.2 i), i ∈ e → e ∈ F) ∧ 2 * hH F κ ≤ uH F κ := by
  classical simp [cand]

/-- Every hidden label is used twice. -/
lemma Valid.two_hH_le {F : Finset (Sym2 (Fin n))} {κ : Config n} (hκ : Valid T F κ) :
    2 * hH F κ ≤ uH F κ := by
  classical
  set Y := (occ κ.2).biUnion (fun p => verts p.2 \ verts F) with hY
  have h1 : uH F κ = ∑ y ∈ Y, ((occ κ.2).filter (fun p => y ∈ verts p.2)).card := by
    unfold uH
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := occ κ.2) (t := Y) (fun p y => y ∈ verts p.2)
    refine Eq.trans (sum_congr rfl fun p hp => ?_) h
    congr 1
    ext y
    rw [bipartiteAbove, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hy, hn⟩
      exact ⟨mem_biUnion.2 ⟨p, hp, mem_sdiff.2 ⟨hy, hn⟩⟩, hy⟩
    · rintro ⟨hyY, hy⟩
      obtain ⟨p', _, h⟩ := mem_biUnion.1 hyY
      exact ⟨hy, (mem_sdiff.1 h).2⟩
  rw [h1, hH, ← hY, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨⟨i, B⟩, hp, hyp⟩ := mem_biUnion.1 hy
  obtain ⟨hyB, hyF⟩ := mem_sdiff.1 hyp
  have hB := mem_occ.1 hp
  have hb := (hκ.coll i).block B hB
  obtain ⟨e, heB, hye⟩ := mem_verts.1 hyB
  have heF : e ∉ F := fun h => hyF (mem_verts.2 ⟨e, h, hye⟩)
  have hie : i ∉ e := fun h => heF (hκ.root_mem i e (mem_biUnion.2 ⟨B, hB, heB⟩) h).1
  obtain ⟨i', B', hB', he', hne⟩ := hκ.second hB heB hie heF
  refine one_lt_card.2 ⟨(i, B), mem_filter.2 ⟨hp, hyB⟩, (i', B'),
    mem_filter.2 ⟨mem_occ.2 hB', mem_verts.2 ⟨e, he', hye⟩⟩, fun h => hne ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [h1, h2]

/-- Peeling the tree classes one at a time. -/
lemma fib_bound (h : Large n q T ε) {F₀ : Finset (Sym2 (Fin n))}
    (Z : Finset (Finset (Fin n))) :
    ∀ (F : Finset (Sym2 (Fin n))) (X : Finset (Fin n)), (∀ e ∈ F, ¬ e.IsDiag) → F ⊆ F₀ →
      verts F₀ ⊆ verts F ∪ X → Disjoint X (verts F) →
      |∑ κ ∈ fib T F X Z, wt q F κ|
        ≤ (∏ C ∈ Z, ((T + 2) ^ (T + 1) ^ 2 * (T + 1) ^ 2 / (q : ℝ) ^ C.card)) /
          (n : ℝ) ^ ((1 / 2 + ε / 2) * ((verts F).card - ∑ C ∈ Z, (C.card : ℝ))) *
          (3 ^ ((verts F₀).card * (T + 1) ^ 2) * ∑ κ ∈ cand T F₀, 1 / (q : ℝ) ^ uH F₀ κ) := by
  classical
  have hq := h.q_pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  set A : ℝ := 3 ^ ((verts F₀).card * (T + 1) ^ 2) * ∑ κ ∈ cand T F₀, 1 / (q : ℝ) ^ uH F₀ κ
    with hA
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  induction Z using Finset.induction_on with
  | empty =>
    intro F X hF hsub hcov hX
    rw [prod_empty, sum_empty, sub_zero]
    have key : ∀ κ ∈ fib T F X ∅, κ ∈ cand T F₀ ∧ |wt q F κ| ≤
        1 / (n : ℝ) ^ ((1 / 2 + ε / 2) * (verts F).card) *
          (3 ^ ((verts F₀).card * (T + 1) ^ 2) * (1 / (q : ℝ) ^ uH F₀ κ)) := by
      intro κ hκm
      obtain ⟨hκ, hav, htr⟩ := mem_fib.1 hκm
      have hsd : ∀ p ∈ occ κ.2, verts p.2 \ verts F₀ = verts p.2 \ verts F := by
        rintro ⟨i, B⟩ hp
        rw [mem_occ] at hp
        ext v
        simp only [mem_sdiff]
        refine and_congr_right fun hv => ⟨fun h0 hF' => h0 ?_, fun h1 h0 => ?_⟩
        · obtain ⟨e, he, hve⟩ := mem_verts.1 hF'
          exact mem_verts.2 ⟨e, hsub he, hve⟩
        · rcases mem_union.1 (hcov h0) with h | h
          exacts [h1 h, disjoint_left.1 (hav i B hp) hv h]
      have hu : uH F₀ κ = uH F κ := sum_congr rfl fun p hp => by rw [hsd p hp]
      have hh : hH F₀ κ = hH F κ := by
        unfold hH
        congr 1
        ext v
        simp only [mem_biUnion]
        exact exists_congr fun p => and_congr_right fun hp => by rw [hsd p hp]
      have hcand : κ ∈ cand T F₀ := mem_cand.2 ⟨hκ.S_sub.trans hsub, hκ.coll,
        fun i e he hie => hsub (hκ.root_mem i e he hie).1, by
          rw [hu, hh]; exact hκ.two_hH_le⟩
      refine ⟨hcand, (wt_bound h hF hκ htr).trans ?_⟩
      have hsize : ∑ p ∈ occ κ.2, p.2.card ≤ (verts F₀).card * (T + 1) ^ 2 := by
        have h1 : ∑ p ∈ occ κ.2, p.2.card = ∑ i, (uni (κ.2 i)).card := by
          have h2 : ∏ p ∈ occ κ.2, (2 : ℕ) ^ p.2.card = ∏ i, ∏ B ∈ κ.2 i, 2 ^ B.card :=
            occ_prod κ.2 (fun _ B => 2 ^ B.card)
          rw [prod_pow_eq_pow_sum] at h2
          simp only [prod_pow_eq_pow_sum] at h2
          have h3 := Nat.pow_right_injective (le_refl 2) h2
          exact h3.trans (sum_congr rfl fun i _ => (hκ.coll i).card_uni.symm)
        rw [h1]
        have h4 : ∀ i, (uni (κ.2 i)).card ≤ if i ∈ verts F₀ then (T + 1) ^ 2 else 0 := by
          intro i
          split
          · exact (hκ.coll i).card_uni_le
          next hi =>
          refine Nat.le_of_eq (card_eq_zero.2 (eq_empty_of_forall_notMem fun e he => hi ?_))
          obtain ⟨B, hB, heB⟩ := mem_biUnion.1 he
          have hne : (κ.2 i).Nonempty := ⟨B, hB⟩
          obtain ⟨j, hj⟩ := (hκ.coll i).roots_nonempty hne
          have h5 := (mem_filter.1 hj).2
          have h6 := hsub (hκ.root_mem i _ h5 (Sym2.mem_mk_left _ _)).1
          exact mem_verts.2 ⟨_, h6, Sym2.mem_mk_left _ _⟩
        refine (sum_le_sum fun i _ => h4 i).trans_eq ?_
        rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
      have h7 : (3 : ℝ) ^ (∑ p ∈ occ κ.2, p.2.card) ≤ 3 ^ ((verts F₀).card * (T + 1) ^ 2) :=
        pow_le_pow_right₀ (by norm_num) hsize
      rw [hu]
      refine (div_le_div_of_nonneg_right h7
        (mul_nonneg (Real.rpow_nonneg hn0.le _) (pow_nonneg hqr.le _))).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun κ hκ => (key κ hκ).2).trans ?_)
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (fun κ hκ => (key κ hκ).1) fun _ _ _ => by positivity
  | @insert C Z hCZ ih =>
    intro F X hF hsub hcov hX
    rcases (fib T F X (insert C Z)).eq_empty_or_nonempty with he | ⟨κ, hκm⟩
    · rw [he, sum_empty, abs_zero]
      exact mul_nonneg (div_nonneg (prod_nonneg fun _ _ => by positivity)
        (Real.rpow_nonneg hn0.le _)) hA0
    obtain ⟨hκ, _, htr⟩ := mem_fib.1 hκm
    have htc : IsTreeCls T F κ C := mem_trees.1 (htr.symm ▸ mem_insert_self _ _)
    obtain ⟨v, hv, hvC⟩ := htc.cls
    have hC : IsComp F C := by
      rw [← hvC]
      exact hκ.isComp hF (by rw [hvC]; exact htc.tree) hv
    rw [sum_fib_split hF hC htc.small hq (mem_insert_self _ _) hX, abs_mul, erase_insert hCZ]
    have h1 := lambda_bound (T := T) hq (G := inE F C) (fun e he => hF e (mem_filter.1 he).1)
      (hC.verts_in.symm ▸ hC.conn) (hC.verts_in.symm ▸ hC.nonempty)
      (hC.verts_in.symm ▸ htc.small)
    rw [hC.verts_in] at h1
    have hF' : ∀ e ∈ outE F C, ¬ e.IsDiag := fun e he => hF e (mem_filter.1 he).1
    have h2 := ih (outE F C) (X ∪ C) hF' ((filter_subset _ _).trans hsub) (by
      rw [hC.verts_out]
      intro w hw
      rcases mem_union.1 (hcov hw) with h | h
      · by_cases hwC : w ∈ C
        · exact mem_union_right _ (mem_union_right _ hwC)
        · exact mem_union_left _ (mem_sdiff.2 ⟨h, hwC⟩)
      · exact mem_union_right _ (mem_union_left _ h)) (by
      rw [hC.verts_out]
      refine disjoint_union_left.2 ⟨hX.mono_right sdiff_subset, disjoint_sdiff⟩)
    have h3 : ((verts (outE F C)).card : ℝ) = (verts F).card - C.card := by
      rw [hC.verts_out, card_sdiff_of_subset hC.sub, Nat.cast_sub (card_le_card hC.sub)]
    rw [h3] at h2
    refine (mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (by positivity)
      (pow_nonneg hqr.le _))).trans_eq ?_
    rw [prod_insert hCZ, sum_insert hCZ]
    rw [show ((verts F).card : ℝ) - C.card - ∑ C ∈ Z, (C.card : ℝ)
      = (verts F).card - (C.card + ∑ C ∈ Z, (C.card : ℝ)) by ring]
    ring

/-! ### Counting -/

/-- The sum of `q^(-u)` over maps from slots to labels in which every hidden label occurs twice. -/
lemma sum_slots_le {I : Type*} [Fintype I] [DecidableEq I] (V : Finset (Fin n)) (hn : 0 < n)
    (hq : 0 < q) (hnq : n ≤ q ^ 2) (s t : ℕ) (hs : Fintype.card I = s) (ht : V.card ≤ t)
    (D : Finset (I → Option (Fin n)))
    (hD : ∀ f ∈ D, 2 * ((univ.filter (fun x => ∃ w, f x = some w ∧ w ∉ V)).image
      (fun x => (f x).getD ⟨0, hn⟩)).card
        ≤ (univ.filter (fun x => ∃ w, f x = some w ∧ w ∉ V)).card) :
    ∑ f ∈ D, 1 / (q : ℝ) ^ (univ.filter (fun x => ∃ w, f x = some w ∧ w ∉ V)).card
      ≤ (2 * (t + 1) * s) ^ s := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set hid : (I → Option (Fin n)) → Finset I :=
    fun f => univ.filter (fun x => ∃ w, f x = some w ∧ w ∉ V) with hhid
  have hfib : ∀ H : Finset I, ∑ f ∈ D.filter (fun f => hid f = H), 1 / (q : ℝ) ^ (hid f).card
      ≤ (((t : ℝ) + 1) * s) ^ s := by
    intro H
    set S := D.filter (fun f => hid f = H) with hS
    set k := H.card / 2 with hk
    set dom : Finset ((I → Option V) × (H → Fin n)) :=
      univ ×ˢ univ.filter (fun g : H → Fin n => (univ.image g).card ≤ k) with hdom
    set enc : (I → Option (Fin n)) → (I → Option V) × (H → Fin n) := fun f =>
      (fun x => (f x).bind (fun w => if h : w ∈ V then some ⟨w, h⟩ else none),
        fun x => (f x.1).getD ⟨0, hn⟩) with henc
    have hcard : S.card ≤ dom.card := by
      refine card_le_card_of_injOn enc (fun f hf => ?_) (fun f hf g hg he => ?_)
      · obtain ⟨hfD, hfH⟩ := mem_filter.1 hf
        refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        have h1 : univ.image (enc f).2 = H.image (fun x => (f x).getD ⟨0, hn⟩) := by
          ext w
          simp only [henc, mem_image, mem_univ, true_and, Subtype.exists, exists_prop]
        have h2 := hD f hfD
        change 2 * ((hid f).image (fun x => (f x).getD ⟨0, hn⟩)).card ≤ (hid f).card at h2
        rw [hfH] at h2
        rw [h1, hk]; omega
      · obtain ⟨_, hfH⟩ := mem_filter.1 hf
        obtain ⟨_, hgH⟩ := mem_filter.1 hg
        obtain ⟨h1, h2⟩ := Prod.mk.inj he
        funext x
        have hmem : ∀ f : I → Option (Fin n), hid f = H →
            (x ∈ H ↔ ∃ w, f x = some w ∧ w ∉ V) := by
          intro f hf
          rw [← hf]; simp [hhid]
        by_cases hx : x ∈ H
        · obtain ⟨w, hw, _⟩ := (hmem f hfH).1 hx
          obtain ⟨w', hw', _⟩ := (hmem g hgH).1 hx
          have := congr_fun h2 ⟨x, hx⟩
          simp only [hw, hw', Option.getD_some] at this
          rw [hw, hw', this]
        · have h3 := congr_fun h1 x
          have h4 : ∀ f : I → Option (Fin n), hid f = H →
              ∀ w, f x = some w → w ∈ V := fun f hf w hw =>
            by_contra fun h => hx ((hmem f hf).2 ⟨w, hw, h⟩)
          rcases hfx : f x with _ | w <;> rcases hgx : g x with _ | w'
          · rfl
          · simp [hfx, hgx, h4 g hgH w' hgx] at h3
          · simp [hfx, hgx, h4 f hfH w hfx] at h3
          · simp [hfx, hgx, h4 f hfH w hfx, h4 g hgH w' hgx] at h3
            rw [h3]
    have hHs : H.card ≤ s := hs ▸ card_le_univ H
    have hdc : dom.card ≤ (t + 1) ^ s * (s ^ s * n ^ k) := by
      rw [hdom, card_product, card_univ, Fintype.card_fun, Fintype.card_option,
        Fintype.card_coe, hs]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) ?_
      have h1 := card_small_image_le (α := H) (β := Fin n) k
      rw [Fintype.card_coe, Fintype.card_fin] at h1
      refine h1.trans (Nat.mul_le_mul_right _ ?_)
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · have : H.card = 0 := by omega
        rw [this, h0]
      · exact (Nat.pow_le_pow_left hHs _).trans (Nat.pow_le_pow_right h0 hHs)
    have hnk : (n : ℝ) ^ k ≤ (q : ℝ) ^ H.card := by
      have h1 : n ^ k ≤ q ^ H.card := by
        refine (Nat.pow_le_pow_left hnq k).trans ?_
        rw [← pow_mul]
        exact Nat.pow_le_pow_right hq (by omega)
      exact_mod_cast h1
    rw [sum_congr rfl (g := fun _ => 1 / (q : ℝ) ^ H.card)
      (fun f hf => by rw [(mem_filter.1 hf).2]), sum_const, nsmul_eq_mul, mul_one_div,
      div_le_iff₀ (pow_pos hqr _)]
    have h2 : (S.card : ℝ) ≤ ((t : ℝ) + 1) ^ s * ((s : ℝ) ^ s * (n : ℝ) ^ k) := by
      exact_mod_cast hcard.trans hdc
    refine h2.trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hnk (by positivity)
  have hmaps : ∀ f ∈ D, hid f ∈ (univ : Finset (Finset I)) := fun _ _ => mem_univ _
  change ∑ f ∈ D, 1 / (q : ℝ) ^ (hid f).card ≤ _
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum fun H _ => hfib H).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_finset, hs, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  ring

/-- The count of the candidate configurations. -/
lemma sum_cand_le (hn : 0 < n) (hq : 0 < q) (hnq : n ≤ q ^ 2) {F : Finset (Sym2 (Fin n))} :
    ∑ κ ∈ cand T F, 1 / (q : ℝ) ^ uH F κ
      ≤ 2 ^ F.card * (2 ^ ((T + 1) ^ 2 * (verts F).card) *
        (2 * ((verts F).card + 1) * ((verts F).card * T)) ^ ((verts F).card * T)) := by
  classical
  set V := verts F with hV
  set t := V.card with ht
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  set cB : Finset (Fin n → Finset (Finset (Sym2 (Fin n)))) :=
    univ.filter (fun 𝓑 => (∀ i, IsColl T i (𝓑 i)) ∧ (∀ i, ∀ e ∈ uni (𝓑 i), i ∈ e → e ∈ F) ∧
      2 * hH F (∅, 𝓑) ≤ uH F (∅, 𝓑)) with hcB
  have h1 : cand T F ⊆ F.powerset ×ˢ cB := by
    intro κ hκ
    obtain ⟨h1, h2, h3, h4⟩ := mem_cand.1 hκ
    exact mem_product.2 ⟨mem_powerset.2 h1, mem_filter.2 ⟨mem_univ _, h2, h3, h4⟩⟩
  have h2 : ∑ κ ∈ cand T F, 1 / (q : ℝ) ^ uH F κ
      ≤ (2 : ℝ) ^ F.card * ∑ 𝓑 ∈ cB, 1 / (q : ℝ) ^ uH F (∅, 𝓑) := by
    refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => by positivity).trans_eq ?_
    rw [sum_product]
    change ∑ S ∈ F.powerset, ∑ 𝓑 ∈ cB, 1 / (q : ℝ) ^ uH F (∅, 𝓑) = _
    rw [sum_const, card_powerset, nsmul_eq_mul]
    push_cast; ring
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- encode a family of collections by shapes and slots
  let I := V × Fin T
  set shapes : Finset (V → Finset (Sym2 (Fin (T + 1)))) := univ with hshapes
  set hid : (I → Option (Fin n)) → Finset I :=
    fun f => univ.filter (fun x => ∃ w, f x = some w ∧ w ∉ V) with hhid
  set D : Finset (I → Option (Fin n)) := univ.filter (fun f =>
    2 * ((hid f).image (fun x => (f x).getD ⟨0, hn⟩)).card ≤ (hid f).card) with hD
  have henc : ∀ 𝓑 ∈ cB, ∃ sh : V → Finset (Sym2 (Fin (T + 1))), ∃ f ∈ D,
      (∀ i : V, uni (𝓑 i.1) = (sh i).image (Sym2.map
        (Fin.cons i.1 (fun k => (f (i, k)).getD i.1) : Fin (T + 1) → Fin n))) ∧
      (∀ i ∉ V, 𝓑 i = ∅) ∧ uH F (∅, 𝓑) = (hid f).card := by
    intro 𝓑 h𝓑
    obtain ⟨_, hc, hr, h4⟩ := mem_filter.1 h𝓑
    have hout : ∀ i ∉ V, 𝓑 i = ∅ := by
      intro i hi
      refine eq_empty_of_forall_notMem fun B hB => hi ?_
      obtain ⟨j, hj⟩ := (hc i).roots_nonempty ⟨B, hB⟩
      have h5 := (mem_filter.1 hj).2
      exact mem_verts.2 ⟨_, hr i _ h5 (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
    set W : Fin n → Finset (Fin n) := fun i => (verts (uni (𝓑 i))).erase i with hW
    have hWT : ∀ i, (W i).card ≤ T := fun i => (hc i).card_erase.trans_le (hc i).size
    set f : I → Option (Fin n) := fun x =>
      if h : x.2.val < (W x.1.1).card then some ((W x.1.1).equivFin.symm ⟨x.2.val, h⟩).1
      else none with hf
    have hfsome : ∀ (i : V) (w : Fin n), w ∈ W i.1 → ∃ k : Fin T, f (i, k) = some w := by
      intro i w hw
      set j := (W i.1).equivFin ⟨w, hw⟩ with hj
      refine ⟨⟨j.val, j.isLt.trans_le (hWT _)⟩, ?_⟩
      simp only [hf, dite_eq_left j.isLt]
      simp [hj]
    have hfmem : ∀ (i : V) (k : Fin T) (w : Fin n), f (i, k) = some w → w ∈ W i.1 := by
      intro i k w h
      simp only [hf] at h
      split at h
      · rw [← Option.some.inj h]; exact ((W i.1).equivFin.symm _).2
      · exact absurd h (by simp)
    have hfinj : ∀ (i : V) (k k' : Fin T) (w : Fin n), f (i, k) = some w → f (i, k') = some w →
        k = k' := by
      intro i k k' w h h'
      simp only [hf] at h h'
      split at h
      swap
      · exact absurd h (by simp)
      split at h'
      swap
      · exact absurd h' (by simp)
      have := (W i.1).equivFin.symm.injective
        (Subtype.ext ((Option.some.inj h).trans (Option.some.inj h').symm))
      exact Fin.ext (Fin.mk.inj_iff.1 this)
    -- hidden vertices
    have hsd : ∀ i : V, ((verts (uni (𝓑 i.1))) \ V) = W i.1 \ V := by
      intro i
      ext v
      simp only [hW, mem_sdiff, mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun h => h2 (h ▸ i.2), h1⟩, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.2, h2⟩⟩
    have hu : uH F (∅, 𝓑) = (hid f).card := by
      have e1 : uH F (∅, 𝓑) = ∑ i, ((verts (uni (𝓑 i))) \ V).card := by
        have h2 : ∏ p ∈ occ 𝓑, (2 : ℕ) ^ (verts p.2 \ V).card
            = ∏ i, ∏ B ∈ 𝓑 i, 2 ^ (verts B \ V).card :=
          occ_prod 𝓑 (fun _ B => 2 ^ (verts B \ V).card)
        rw [prod_pow_eq_pow_sum] at h2
        simp only [prod_pow_eq_pow_sum] at h2
        refine (Nat.pow_right_injective (le_refl 2) h2).trans (sum_congr rfl fun i _ => ?_)
        by_cases hi : i ∈ V
        swap
        · simp [hout i hi, uni, verts]
        rw [verts_uni]
        have e2 : (𝓑 i).biUnion verts \ V = (𝓑 i).biUnion (fun B => verts B \ V) := by
          ext v
          simp only [mem_sdiff, mem_biUnion]
          exact ⟨fun ⟨⟨B, hB, hv⟩, hn⟩ => ⟨B, hB, hv, hn⟩,
            fun ⟨B, hB, hv, hn⟩ => ⟨⟨B, hB, hv⟩, hn⟩⟩
        rw [e2, card_biUnion]
        intro B hB B' hB' hne
        refine disjoint_left.2 fun v hv hv' => ?_
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
        have := mem_singleton.1 ((hc i).inter B hB B' hB' hne
          (mem_inter.2 ⟨h1, (mem_sdiff.1 hv').1⟩))
        exact h2 (this ▸ hi)
      have e3 : ∑ i, ((verts (uni (𝓑 i))) \ V).card
          = ∑ i : V, ((verts (uni (𝓑 i.1))) \ V).card := by
        rw [sum_coe_sort V (fun i => ((verts (uni (𝓑 i))) \ V).card)]
        refine (sum_subset (subset_univ V) fun i _ hi => ?_).symm
        simp [hout i hi, uni, verts]
      have e4 : (hid f).card = ∑ i : V, (univ.filter (fun k => (i, k) ∈ hid f)).card := by
        rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun i _ => ?_
        refine card_bij' (fun x _ => x.2) (fun k _ => (i, k)) (fun x hx => ?_) (fun k hk => ?_)
          (fun x hx => ?_) (fun _ _ => rfl)
        · obtain ⟨h1, h2⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨mem_univ _, by rw [← h2]; exact h1⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hk).2, rfl⟩
        · exact Prod.ext (mem_filter.1 hx).2.symm rfl
      rw [e1, e3, e4]
      refine sum_congr rfl fun i _ => ?_
      rw [hsd]
      symm
      refine card_bij (fun k hk => (f (i, k)).getD i.1) (fun k hk => ?_)
        (fun k hk k' hk' he => ?_) (fun w hw => ?_)
      · obtain ⟨w, hw, hwV⟩ := (mem_filter.1 (mem_filter.1 hk).2).2
        rw [hw, Option.getD_some]
        exact mem_sdiff.2 ⟨hfmem i k w hw, hwV⟩
      · obtain ⟨w, hw, _⟩ := (mem_filter.1 (mem_filter.1 hk).2).2
        obtain ⟨w', hw', _⟩ := (mem_filter.1 (mem_filter.1 hk').2).2
        rw [hw, hw', Option.getD_some, Option.getD_some] at he
        exact hfinj i k k' w hw (he ▸ hw')
      · obtain ⟨hwW, hwV⟩ := mem_sdiff.1 hw
        obtain ⟨k, hk⟩ := hfsome i w hwW
        refine ⟨k, mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, w, hk, hwV⟩⟩, ?_⟩
        rw [hk, Option.getD_some]
    have hh : hH F (∅, 𝓑) = ((hid f).image (fun x => (f x).getD ⟨0, hn⟩)).card := by
      unfold hH
      congr 1
      ext v
      rw [mem_biUnion, mem_image]
      constructor
      · rintro ⟨⟨i, B⟩, hp, hv⟩
        rw [mem_occ] at hp
        change B ∈ 𝓑 i at hp
        obtain ⟨hvB, hvV⟩ := mem_sdiff.1 hv
        have hi : i ∈ V := by_contra fun hi => by
          rw [hout i hi] at hp
          exact notMem_empty _ hp
        have hvW : v ∈ W i := by
          refine mem_erase.2 ⟨fun h => hvV (h ▸ hi), ?_⟩
          rw [verts_uni]; exact mem_biUnion.2 ⟨B, hp, hvB⟩
        obtain ⟨k, hk⟩ := hfsome ⟨i, hi⟩ v hvW
        refine ⟨(⟨i, hi⟩, k), mem_filter.2 ⟨mem_univ _, v, hk, hvV⟩, ?_⟩
        rw [hk, Option.getD_some]
      · rintro ⟨⟨i, k⟩, hx, rfl⟩
        obtain ⟨w, hw, hwV⟩ := (mem_filter.1 hx).2
        rw [hw, Option.getD_some]
        have h1 := (mem_erase.1 (hfmem i k w hw)).2
        rw [verts_uni] at h1
        obtain ⟨B, hB, hwB⟩ := mem_biUnion.1 h1
        exact ⟨(i.1, B), mem_occ.2 hB, mem_sdiff.2 ⟨hwB, hwV⟩⟩
    set sh : V → Finset (Sym2 (Fin (T + 1))) := fun i =>
      (allPairs univ).filter (fun z => z.map
        (Fin.cons i.1 (fun k => (f (i, k)).getD i.1) : Fin (T + 1) → Fin n) ∈ uni (𝓑 i.1)) with hsh
    refine ⟨sh, f, mem_filter.2 ⟨mem_univ _, by rw [← hh, ← hu]; exact h4⟩, fun i => ?_, hout, hu⟩
    refine (image_filter_map (fun e he => ?_) _ (fun v hv => ?_)).symm
    · obtain ⟨B, hB, heB⟩ := mem_biUnion.1 he
      exact ((hc i.1).block B hB).not_diag e heB
    by_cases hvi : v = i.1
    · exact ⟨0, by rw [Fin.cons_zero, hvi]⟩
    · obtain ⟨k, hk⟩ := hfsome i v (mem_erase.2 ⟨hvi, hv⟩)
      exact ⟨k.succ, by rw [Fin.cons_succ, hk, Option.getD_some]⟩
  have : Nonempty ((V → Finset (Sym2 (Fin (T + 1)))) × (I → Option (Fin n))) :=
    ⟨(fun _ => ∅, fun _ => none)⟩
  have henc' : ∀ 𝓑 ∈ cB, ∃ p : (V → Finset (Sym2 (Fin (T + 1)))) × (I → Option (Fin n)),
      p.2 ∈ D ∧ (∀ i : V, uni (𝓑 i.1) = (p.1 i).image (Sym2.map
        (Fin.cons i.1 (fun k => (p.2 (i, k)).getD i.1) : Fin (T + 1) → Fin n))) ∧
      (∀ i ∉ V, 𝓑 i = ∅) ∧ uH F (∅, 𝓑) = (hid p.2).card := by
    intro 𝓑 h𝓑
    obtain ⟨sh, f, h1, h2⟩ := henc 𝓑 h𝓑
    exact ⟨(sh, f), h1, h2⟩
  choose! enc henc1 using henc'
  have hinj : Set.InjOn enc (cB : Set _) := by
    intro 𝓑 h 𝓑' h' he
    rw [mem_coe] at h h'
    funext i
    by_cases hi : i ∈ V
    swap
    · rw [(henc1 𝓑 h).2.2.1 i hi, (henc1 𝓑' h').2.2.1 i hi]
    have h1 := (henc1 𝓑 h).2.1 ⟨i, hi⟩
    have h2 := (henc1 𝓑' h').2.1 ⟨i, hi⟩
    rw [he] at h1
    refine uni_injOn T i ?_ ?_ (h1.trans h2.symm)
    · exact mem_colls.2 ((mem_filter.1 h).2.1 i)
    · exact mem_colls.2 ((mem_filter.1 h').2.1 i)
  have h3 : ∑ 𝓑 ∈ cB, 1 / (q : ℝ) ^ uH F (∅, 𝓑)
      ≤ ∑ p ∈ shapes ×ˢ D, 1 / (q : ℝ) ^ (hid p.2).card := by
    rw [sum_congr rfl (g := fun 𝓑 => 1 / (q : ℝ) ^ (hid (enc 𝓑).2).card)
      (fun 𝓑 h => by rw [(henc1 𝓑 h).2.2.2]),
      ← sum_image (f := fun p => 1 / (q : ℝ) ^ (hid p.2).card) hinj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun 𝓑 h =>
      mem_product.2 ⟨mem_univ _, (henc1 𝓑 h).1⟩) fun _ _ _ => by positivity
  refine h3.trans ?_
  rw [sum_product]
  dsimp only
  rw [sum_const, nsmul_eq_mul]
  have h4 := sum_slots_le (I := I) V hn hq hnq (t * T) t
    (by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]) le_rfl D
    (fun f hf => (mem_filter.1 hf).2)
  refine mul_le_mul ?_ (h4.trans_eq (by push_cast; ring)) (sum_nonneg fun _ _ => by positivity)
    (by positivity)
  have h5 : shapes.card ≤ 2 ^ ((T + 1) ^ 2 * t) := by
    rw [hshapes, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_finset,
      Sym2.card, pow_mul]
    refine Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos ?_) _
    rw [Fintype.card_fin, Nat.choose_two_right]
    refine Nat.div_le_of_le_mul ?_
    rw [show T + 1 + 1 - 1 = T + 1 by omega, sq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast h5

/-! ### The bound -/

/-- The test components of `F`. -/
noncomputable def comps (F : Finset (Sym2 (Fin n))) : Finset (Finset (Fin n)) := by
  classical exact (verts F).image (fun v =>
    (verts F).filter (fun w => (fromEdgeSet (F : Set (Sym2 (Fin n)))).Reachable v w))

lemma trees_subset_comps {F : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ¬ e.IsDiag) {κ : Config n}
    (hκ : Valid T F κ) : trees T F κ ⊆ comps F := by
  classical
  intro J hJ
  have htc := mem_trees.1 hJ
  obtain ⟨v, hv, hvJ⟩ := htc.cls
  have hC : IsComp F J := by
    rw [← hvJ]
    exact hκ.isComp hF (by rw [hvJ]; exact htc.tree) hv
  have hvmem : v ∈ J := hvJ ▸ mem_cls.2 ⟨hv, .refl _⟩
  refine mem_image.2 ⟨v, hv, Finset.ext fun w => ?_⟩
  rw [mem_filter]
  constructor
  · rintro ⟨_, ⟨p⟩⟩
    have key : ∀ a b, (fromEdgeSet (F : Set (Sym2 (Fin n)))).Walk a b → a ∈ J → b ∈ J := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a c b hadj p ih =>
        intro ha
        rw [fromEdgeSet_adj] at hadj
        exact ih (hC.closed _ (mem_coe.1 hadj.1) a (Sym2.mem_mk_left _ _) ha c
          (Sym2.mem_mk_right _ _))
    exact key v w p hvmem
  · intro hw
    exact ⟨hC.sub hw, (hC.conn v hvmem w hw).mono
      (fromEdgeSet_mono (coe_subset.2 (filter_subset _ _)))⟩

/-- **The bound for one edge set**, for the signed rows. -/
theorem signed_bound (ε : ℝ) (T : ℕ) (hT : 1 ≤ T) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n q : ℕ), Large n q T ε → ∀ F : Finset (Sym2 (Fin n)),
      (∀ e ∈ F, ¬ e.IsDiag) →
      |∑ κ ∈ valids T F, wt q F κ| ≤ (n : ℝ) ^ (-((1 / 2 + ε / 2) * (verts F).card)) *
        Real.exp (K * ((verts F).card * Real.log (2 + (verts F).card) + F.card)) := by
  classical
  set M := (T + 1) ^ 2 with hM
  set Λ : ℝ := (T + 2) ^ M * M with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have h1 : (1 : ℝ) ≤ (T + 2) ^ M := one_le_pow₀ (by
      have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      linarith)
    have h2 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from Nat.one_le_pow _ _ (by omega))
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set c₁ : ℝ := Real.log 2 + Real.log Λ + M * Real.log 3 + M * Real.log 2 + T * Real.log (2 * T)
    with hc₁
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hc0 : 0 ≤ c₁ := by
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 := Real.log_nonneg hΛ1
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
    rw [hc₁]; positivity
  refine ⟨2 * c₁ + 2 * T + Real.log 2 + 1, ?_, fun n q h F hF => ?_⟩
  · have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hq := h.q_pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h.n_pos
  set t := (verts F).card with ht
  set b : ℝ := 1 / 2 + ε / 2 with hb
  set A : ℝ := 3 ^ (t * M) * ∑ κ ∈ cand T F, 1 / (q : ℝ) ^ uH F κ with hA
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  have hmaps : ∀ κ ∈ valids T F, trees T F κ ∈ (comps F).powerset := fun κ hκ =>
    mem_powerset.2 (trees_subset_comps hF (mem_valids.1 hκ))
  have hfib : ∀ Z, (valids T F).filter (fun κ => trees T F κ = Z) = fib T F ∅ Z := by
    intro Z
    ext κ
    rw [mem_filter, mem_valids, mem_fib]
    exact and_congr_right fun _ => ⟨fun h => ⟨fun i B _ => disjoint_empty_right _, h⟩, And.right⟩
  have hcomps : (comps F).card ≤ t := by
    unfold comps
    exact card_image_le
  have hterm : ∀ Z ∈ (comps F).powerset, |∑ κ ∈ fib T F ∅ Z, wt q F κ|
      ≤ Λ ^ t / (n : ℝ) ^ (b * t) * A := by
    intro Z hZ
    have h1 := fib_bound h (F₀ := F) Z F ∅ hF (Subset.refl _)
      (by rw [union_empty]) (disjoint_empty_left _)
    rw [← ht, ← hM, ← hA] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hA0)
    have hZt : Z.card ≤ t := (card_le_card (mem_powerset.1 hZ)).trans hcomps
    have h2 : ∀ C ∈ Z, (T + 2 : ℝ) ^ M * (T + 1) ^ 2 / (q : ℝ) ^ C.card
        ≤ Λ / (n : ℝ) ^ (b * C.card) := by
      intro C _
      have e : (T + 2 : ℝ) ^ M * (T + 1) ^ 2 = Λ := by
        rw [hΛ, hM]; push_cast; ring
      rw [e]
      refine div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hn0 _) ?_
      have h3 : b ≤ 1 / 2 + ε := by rw [hb]; linarith [h.eps]
      refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.n_pos)
        (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))).trans ?_
      rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) h.q_ge _
    have h4 : ∏ C ∈ Z, ((T + 2 : ℝ) ^ M * (T + 1) ^ 2 / (q : ℝ) ^ C.card)
        ≤ Λ ^ Z.card / (n : ℝ) ^ (b * ∑ C ∈ Z, (C.card : ℝ)) := by
      refine (prod_le_prod₀ (fun _ _ => by positivity) h2).trans_eq ?_
      rw [prod_div_distrib, prod_const, mul_sum, Real.rpow_sum_of_pos hn0]
    refine (div_le_div_of_nonneg_right h4 (Real.rpow_nonneg hn0.le _)).trans ?_
    rw [div_div, ← Real.rpow_add hn0]
    rw [show b * ∑ C ∈ Z, (C.card : ℝ) + b * ((t : ℝ) - ∑ C ∈ Z, (C.card : ℝ)) = b * t by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hΛ1 hZt) (Real.rpow_nonneg hn0.le _)
  have htot : |∑ κ ∈ valids T F, wt q F κ| ≤ 2 ^ t * (Λ ^ t / (n : ℝ) ^ (b * t) * A) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    simp only [hfib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcomps)
      (mul_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg hn0.le _)) hA0)
  have hcount := sum_cand_le (T := T) h.n_pos hq h.n_le (F := F)
  rw [← ht, ← hM] at hcount
  set Q : ℝ := (2 * ((t : ℝ) + 1) * ((t : ℝ) * T)) ^ (t * T) with hQ
  have hQle : Q ≤ Real.exp ((t * T : ℕ) * (Real.log (2 * T) + 2 * Real.log (2 + t))) := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [hQ, h0]; simp
    have htr : (1 : ℝ) ≤ t := by exact_mod_cast h0
    have h2 : 2 * ((t : ℝ) + 1) * ((t : ℝ) * T) ≤ 2 * T * (2 + t) ^ 2 := by
      have h3 : ((t : ℝ) + 1) * t ≤ (2 + t) ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * T by positivity)
      linear_combination h4
    rw [hQ, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) (h2.trans_eq ?_) _
    rw [Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < 2 * T),
      show 2 * Real.log (2 + t) = (2 : ℕ) * Real.log (2 + t) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by positivity)]
  have hfinal : 2 ^ t * (Λ ^ t * A)
      ≤ Real.exp ((2 * c₁ + 2 * T + Real.log 2 + 1) * (t * Real.log (2 + t) + F.card)) := by
    have hpow : ∀ (x : ℝ), 0 < x → ∀ k : ℕ, x ^ k = Real.exp (k * Real.log x) := fun x hx k => by
      rw [Real.exp_nat_mul, Real.exp_log hx]
    have h1 : A ≤ 3 ^ (t * M) * (2 ^ F.card * (2 ^ (M * t) * Q)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    have h2 : 2 ^ t * (Λ ^ t * A)
        ≤ 2 ^ t * (Λ ^ t * (3 ^ (t * M) * (2 ^ F.card * (2 ^ (M * t) *
          Real.exp ((t * T : ℕ) * (Real.log (2 * T) + 2 * Real.log (2 + t))))))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans ?_)
        (pow_nonneg (by linarith) _)) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQle (by positivity)) (by positivity)) (by positivity)
    refine h2.trans ?_
    rw [hpow 2 two_pos t, hpow Λ (by linarith) t, hpow 3 three_pos (t * M),
      hpow 2 two_pos F.card, hpow 2 two_pos (M * t)]
    simp only [← Real.exp_add]
    rw [Real.exp_le_exp]
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
      norm_num at this ⊢; linarith
    have hlt : Real.log 2 ≤ Real.log (2 + t) :=
      Real.log_le_log two_pos (by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith)
    have htl : (t : ℝ) ≤ 2 * (t * Real.log (2 + t)) := by
      have := mul_le_mul_of_nonneg_left (hl2.trans hlt) (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)
      linarith
    have hX : 0 ≤ (t : ℝ) * Real.log (2 + t) := by
      have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith
    have hm : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left htl hc0
    have h4 : 0 ≤ Real.log 2 * (t * Real.log (2 + t)) :=
      mul_nonneg (by linarith) hX
    have h5 : 0 ≤ (2 * c₁ + 2 * T + 1) * (F.card : ℝ) :=
      mul_nonneg (by positivity) hm
    push_cast
    linear_combination h3 + h4 + h5 + hX + (t : ℝ) * hc₁.ge
  refine htot.trans ?_
  rw [Real.rpow_neg hn0.le]
  have e : 2 ^ t * (Λ ^ t / (n : ℝ) ^ (b * t) * A)
      = ((n : ℝ) ^ (b * t))⁻¹ * (2 ^ t * (Λ ^ t * A)) := by
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hfinal (inv_nonneg.2 (Real.rpow_nonneg hn0.le _))

end KVWXColorability
