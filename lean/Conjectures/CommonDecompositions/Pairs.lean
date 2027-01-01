import Conjectures.CommonDecompositions.Batches

/-!
# The bound (4) for sparse pairs (Section 3)

The high edges of the two graphs are first paired with one another. The remaining high edges of
the first graph go with low edges of the second in batches of stars, and what is left is split
into matchings.
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

-- the argument of Section 3 is one construction with a long shared context
set_option maxHeartbeats 800000 in
/-- The estimate (4), with the first graph having at least as many high edges as the second.
`K = (r + 1) ^ 2` is the degree threshold, `D` the largest number of edges reserved at one
vertex of `A`. -/
lemma sparse_aux [Nonempty V] {A B : Finset (Sym2 V)} (hA : Loopless A) (hB : Loopless B)
    (hAB : A.card = B.card) (hm : A.card ≤ 4 * Fintype.card V) {r : ℕ}
    (hr : r = (Fintype.card V).sqrt.sqrt) (HA HB : Finset V)
    (hHA : HA = univ.filter fun v => (r + 1) ^ 2 < deg A v)
    (hHB : HB = univ.filter fun v => (r + 1) ^ 2 < deg B v)
    (hiA hiB : Finset (Sym2 V)) (hhiA : hiA = A.filter fun e => ∃ v ∈ e, v ∈ HA)
    (hhiB : hiB = B.filter fun e => ∃ v ∈ e, v ∈ HB) (hle : hiB.card ≤ hiA.card) :
    ∃ D k : ℕ, Matched A B k ∧ D ≤ B.card - hiB.card ∧
      D * A.card ≤ Fintype.card V * (B.card - hiB.card) + A.card ∧ (∃ v, D ≤ deg A v) ∧
      k * (2 * (B.card - hiB.card) + Fintype.card V) ≤
        2 * Fintype.card V * D +
          100 * (r + 1) ^ 3 * (2 * (B.card - hiB.card) + Fintype.card V) ∧
      ∀ v, deg B v ≤ hiB.card + (r + 1) ^ 2 := by
  classical
  set n := Fintype.card V with hn
  set K := (r + 1) ^ 2 with hK
  set L := r + 1 with hL
  have hKL : K = L * L := by rw [hK, sq]
  have hnL : n < K * K := by
    have h1 : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
    have h2 : n.sqrt + 1 ≤ K := by
      have h3 : n.sqrt < (r + 1) * (r + 1) := hr ▸ Nat.lt_succ_sqrt n.sqrt
      rw [hKL]
      exact h3
    exact h1.trans_le (Nat.mul_le_mul h2 h2)
  have hn0 : 0 < n := Fintype.card_pos
  have hL1 : 1 ≤ L := Nat.le_add_left 1 r
  have hhiAs : hiA ⊆ A := hhiA ▸ filter_subset _ _
  have hhiBs : hiB ⊆ B := hhiB ▸ filter_subset _ _
  -- few vertices have large degree
  have hHc : ∀ (X : Finset (Sym2 V)), Loopless X → X.card ≤ 4 * n → ∀ H : Finset V,
      (H = univ.filter fun v => K < deg X v) → H.card ≤ 8 * K := by
    intro X hX hXc H hH
    have h1 : H.card * K ≤ ∑ v, deg X v := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum H _ K fun v hv => ?_).trans
        (sum_le_sum_of_subset (subset_univ _))
      rw [hH] at hv
      exact (mem_filter.1 hv).2.le
    rw [sum_deg hX] at h1
    have h2 : H.card * K ≤ (8 * K) * K := by
      have h3 : 8 * n ≤ 8 * (K * K) := Nat.mul_le_mul_left _ hnL.le
      rw [mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_right h2 (by rw [hKL]; exact Nat.mul_pos hL1 hL1)
  have hHAc : HA.card ≤ 8 * K := hHc A hA hm HA hHA
  have hHBc : HB.card ≤ 8 * K := hHc B hB (hAB ▸ hm) HB hHB
  -- an ordering of the vertices and the owner of a high edge
  set rk : V → ℕ := fun v => Fintype.equivFin V v with hrk
  have hrkinj : Function.Injective rk := fun a b h =>
    (Fintype.equivFin V).injective (Fin.ext h)
  have hrklt : ∀ v, rk v < n := fun v => (Fintype.equivFin V v).2
  have howner : ∀ (H : Finset V) (e : Sym2 V), (∃ v ∈ e, v ∈ H) →
      ∃ v, v ∈ e ∧ v ∈ H ∧ ∀ w ∈ e, w ∈ H → rk v ≤ rk w := by
    rintro H e ⟨v, hv, hvH⟩
    obtain ⟨u, hu, hmin⟩ := exists_min_image (H.filter (· ∈ e)) rk
      ⟨v, mem_filter.2 ⟨hvH, hv⟩⟩
    rw [mem_filter] at hu
    exact ⟨u, hu.2, hu.1, fun w hw hwH => hmin w (mem_filter.2 ⟨hwH, hw⟩)⟩
  set key : Finset V → Sym2 V → ℕ := fun H e =>
    if h : ∃ v ∈ e, v ∈ H then rk (howner H e h).choose else 0 with hkey
  have hkeyspec : ∀ (H : Finset V) (e : Sym2 V), (∃ v ∈ e, v ∈ H) →
      ∃ v, v ∈ e ∧ v ∈ H ∧ rk v = key H e ∧ ∀ w ∈ e, w ∈ H → key H e ≤ rk w := by
    intro H e h
    have hs := (howner H e h).choose_spec
    refine ⟨_, hs.1, hs.2.1, ?_, fun w hw hwH => ?_⟩
    · simp only [hkey, dite_eq_left h]
    · simp only [hkey, dite_eq_left h]
      exact hs.2.2 w hw hwH
  have hhiAmem : ∀ e ∈ hiA, ∃ v ∈ e, v ∈ HA := fun e he => by
    rw [hhiA] at he; exact (mem_filter.1 he).2
  have hhiBmem : ∀ e ∈ hiB, ∃ v ∈ e, v ∈ HB := fun e he => by
    rw [hhiB] at he; exact (mem_filter.1 he).2
  -- quotas
  set a := hiA.card with ha
  set b := hiB.card with hb
  set m := A.card with hmm
  have hBm : B.card = m := hAB.symm
  have ham : a ≤ m := card_le_card hhiAs
  have hbm : b ≤ m := hBm ▸ card_le_card hhiBs
  set c := a - b with hc
  set own : ℕ → Finset (Sym2 V) := fun j => hiA.filter (key HA · = j) with hown
  set S : ℕ → ℕ := fun j => ∑ i ∈ range j, (own i).card with hS
  set q : ℕ → ℕ := fun j => S j * c / a with hq
  set d : ℕ → ℕ := fun j => q (j + 1) - q j with hd
  have hkeylt : ∀ e ∈ hiA, key HA e < n := by
    intro e he
    obtain ⟨v, -, -, hv, -⟩ := hkeyspec HA e (hhiAmem e he)
    exact hv ▸ hrklt v
  have hSn : S n = a := by
    rw [ha, card_eq_sum_card_fiberwise fun e he => mem_range.2 (hkeylt e he)]
  have hSsucc : ∀ j, S (j + 1) = S j + (own j).card := fun j => sum_range_succ _ _
  have hqmono : Monotone q := monotone_nat_of_le_succ fun j =>
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by rw [hSsucc]; omega))
  have hq0 : q 0 = 0 := by simp [hq, hS]
  have hqn : q n = c := by
    simp only [hq, hSn]
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [hc, h]; simp
    · exact Nat.mul_div_cancel_left c h
  have hdown : ∀ j, d j ≤ (own j).card := by
    intro j
    simp only [hd, hq, hSsucc, Nat.sub_le_iff_le_add]
    rcases Nat.eq_zero_or_pos a with h | h
    · simp [h]
    · rw [add_mul]
      refine (Nat.div_le_div_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (show c ≤ a by omega)) _)).trans ?_
      rw [Nat.add_mul_div_right _ _ h, add_comm]
  have hownA : ∀ j v, rk v = j → own j ⊆ A.filter (v ∈ ·) := by
    intro j v hv e he
    simp only [hown] at he
    rw [mem_filter] at he
    obtain ⟨w, hwe, -, hw, -⟩ := hkeyspec HA e (hhiAmem e he.1)
    have : w = v := hrkinj (by rw [hw, he.2, hv])
    exact mem_filter.2 ⟨hhiAs he.1, this ▸ hwe⟩
  set D := (range n).sup d with hD
  have hDM : D ≤ m - b := by
    refine Finset.sup_le fun j _ => ?_
    have h1 : q (j + 1) ≤ c := by
      rcases le_or_gt (j + 1) n with h | h
      · exact hqn ▸ hqmono h
      · have : S (j + 1) ≤ a := by
          have : (range (j + 1)).biUnion own ⊆ hiA :=
            biUnion_subset.2 fun i _ => filter_subset _ _
          refine le_trans (le_of_eq ?_) (card_le_card this)
          rw [card_biUnion]
          intro x _ y _ hxy
          exact disjoint_filter.2 fun e _ h1 h2 => hxy (h1.symm.trans h2)
        simp only [hq]
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · rw [h0, Nat.div_zero]; exact Nat.zero_le _
        · exact (Nat.div_le_div_right (Nat.mul_le_mul_right c this)).trans
            (Nat.mul_div_cancel_left c h0).le
    have h2 : d j ≤ q (j + 1) := Nat.sub_le _ _
    omega
  obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ range n, D = d j :=
    exists_mem_eq_sup _ (nonempty_range_iff.2 hn0.ne') _
  have hDdeg : ∃ v, D ≤ deg A v := by
    obtain ⟨v, hv⟩ : ∃ v, rk v = j₀ ∨ D = 0 := by
      rcases lt_or_ge j₀ n with h | h
      · exact ⟨(Fintype.equivFin V).symm ⟨j₀, h⟩, Or.inl (by simp [hrk])⟩
      · have : (own j₀).card = 0 := by
          rw [card_eq_zero]
          refine filter_eq_empty_iff.2 fun e he h' => ?_
          have := hkeylt e he
          omega
        have := hdown j₀
        exact ⟨Classical.arbitrary V, Or.inr (by omega)⟩
    refine ⟨v, ?_⟩
    rcases hv with hv | hv
    · rw [hj₀]
      exact (hdown j₀).trans (card_le_card (hownA j₀ v hv))
    · omega
  have hDn : D ≤ n := by
    obtain ⟨v, hv⟩ := hDdeg
    exact hv.trans ((deg_le_pred hA v).trans (Nat.sub_le _ _))
  have hDm : D * m ≤ n * (m - b) + m := by
    rw [hj₀]
    rcases Nat.eq_zero_or_pos a with h | h
    · have : d j₀ = 0 := by simp [hd, hq, h]
      simp [this]
    set s := (own j₀).card with hs
    have hsn : s ≤ n := by
      rcases lt_or_ge j₀ n with h' | h'
      · have := card_le_card (hownA j₀ ((Fintype.equivFin V).symm ⟨j₀, h'⟩) (by simp [hrk]))
        exact this.trans ((deg_le_pred hA _).trans (Nat.sub_le _ _))
      · have : own j₀ = ∅ := filter_eq_empty_iff.2 fun e he h'' => by
          have := hkeylt e he
          omega
        rw [hs, this, card_empty]
        exact Nat.zero_le _
    have h1 : d j₀ * a ≤ s * c + a := by
      simp only [hd, hq, hSsucc, ← hs]
      rw [Nat.sub_mul, add_mul]
      have h2 := Nat.div_mul_le_self (S j₀ * c + s * c) a
      have h3 := Nat.lt_div_mul_add (a := S j₀ * c) h
      omega
    exact quota_bound h hbm ham hc hsn h1
  -- the reserved edges
  have hres : ∀ j, ∃ T ⊆ own j, T.card = d j := fun j => exists_subset_card_eq (hdown j)
  choose res hres hresc using hres
  set R := (range n).biUnion res with hR
  have hRsub : R ⊆ hiA := biUnion_subset.2 fun j _ => (hres j).trans (filter_subset _ _)
  have hreskey : ∀ j, ∀ e ∈ res j, key HA e = j := fun j e he =>
    (mem_filter.1 (hres j he)).2
  have hRfib : ∀ j, j < n → R.filter (key HA · = j) = res j := by
    intro j hj
    ext e
    rw [mem_filter, hR, mem_biUnion]
    constructor
    · rintro ⟨⟨i, _, hi⟩, h⟩
      rwa [(hreskey i e hi).symm.trans h] at hi
    · intro he
      exact ⟨⟨j, mem_range.2 hj, he⟩, hreskey j e he⟩
  have hRc : R.card = c := by
    rw [hR, card_biUnion fun i _ j _ hij => disjoint_left.2 fun e hi hj =>
      hij ((hreskey i e hi).symm.trans (hreskey j e hj)),
      sum_congr rfl fun j _ => hresc j]
    simp only [hd]
    rw [sum_range_tsub hqmono, hqn, hq0, Nat.sub_zero]
  -- the first group of parts: high edges against high edges
  set U := hiA \ R with hU
  have hUc : U.card = hiB.card := by
    rw [hU, card_sdiff_of_subset hRsub, hRc, ← ha, ← hb]
    omega
  obtain ⟨f₁, hf₁, hf₁i, hf₁m⟩ := exists_monotone_bij U hiB (key HA) (key HB) hUc
  have part1 : Matched U hiB (HA.card + HB.card) := by
    have hstar : ∀ (X H : Finset (Sym2 V)) (T : Finset V), X ⊆ H →
        (∀ e ∈ H, ∃ v ∈ e, v ∈ T) → ∀ i, ∃ v : V, ∀ e ∈ X, key T e = i → v ∈ e := by
      intro X H T hXH hH i
      by_cases h : ∃ e ∈ X, key T e = i
      · obtain ⟨x, hx, hxi⟩ := h
        obtain ⟨v, -, -, hv, -⟩ := hkeyspec T x (hH x (hXH hx))
        refine ⟨v, fun e he hei => ?_⟩
        obtain ⟨u, hue, -, hu, -⟩ := hkeyspec T e (hH e (hXH he))
        have : u = v := hrkinj (by rw [hu, hv, hei, hxi])
        exact this ▸ hue
      · exact ⟨Classical.arbitrary V, fun e he hei => absurd ⟨e, he, hei⟩ h⟩
    have hmem : ∀ (H : Finset (Sym2 V)) (T : Finset V), (∀ e ∈ H, ∃ v ∈ e, v ∈ T) →
        ∀ e ∈ H, key T e ∈ T.image rk := by
      intro H T hH e he
      obtain ⟨v, -, hv, hvk, -⟩ := hkeyspec T e (hH e he)
      exact mem_image.2 ⟨v, hv, hvk⟩
    refine (matched_keys (key HA) (key HB) (HA.image rk) (HB.image rk)
      (hA.mono (sdiff_subset.trans hhiAs)) (hB.mono hhiBs) hUc
      (fun e he => hmem hiA HA hhiAmem e (mem_sdiff.1 he).1) (hmem hiB HB hhiBmem)
      (hstar U hiA HA sdiff_subset hhiAmem)
      (hstar hiB hiB HB Subset.rfl hhiBmem)).mono
      (Nat.add_le_add card_image_le card_image_le)
  -- the low edges of `B`, split into small stars
  set loB := B \ hiB with hloB
  set M := m - b with hM
  have hloBc : loB.card = M := by
    rw [hloB, card_sdiff_of_subset hhiBs, hBm]
  have hloBl : Loopless loB := hB.mono sdiff_subset
  have hlodeg : ∀ (X H : Finset (Sym2 V)) (T : Finset V),
      (T = univ.filter fun v => K < deg X v) →
      (H = X.filter fun e => ∃ v ∈ e, v ∈ T) → ∀ v, deg (X \ H) v ≤ K := by
    intro X H T hT hH v
    by_cases hv : v ∈ T
    · have : (X \ H).filter (v ∈ ·) = ∅ := by
        refine filter_eq_empty_iff.2 fun e he hve => ?_
        rw [mem_sdiff, hH, mem_filter] at he
        exact he.2 ⟨he.1, v, hve, hv⟩
      unfold deg
      rw [this, card_empty]
      exact Nat.zero_le _
    · rw [hT, mem_filter] at hv
      exact (deg_mono sdiff_subset v).trans (not_lt.1 fun h => hv ⟨mem_univ _, h⟩)
  have hloBd : ∀ v, deg loB v ≤ K := hlodeg B hiB HB hHB hhiB
  obtain ⟨C, hCcov, -, hCc⟩ := exists_cover hloBl
  rw [hloBc] at hCc
  have hcen : ∀ e : Sym2 V, ∃ v : V, e ∈ loB → v ∈ C ∧ v ∈ e := by
    intro e
    by_cases he : e ∈ loB
    · obtain ⟨v, hv, hve⟩ := hCcov e he
      exact ⟨v, fun _ => ⟨hv, hve⟩⟩
    · exact ⟨Classical.arbitrary V, fun h => absurd h he⟩
  choose cen hcen using hcen
  set atc : V → Finset (Sym2 V) := fun v => loB.filter (cen · = v) with hatc
  have hidx : ∀ v, ∃ ix : Sym2 V → ℕ, Set.InjOn ix (atc v) ∧
      (atc v).image ix = range (atc v).card := by
    intro v
    obtain ⟨ix, h1, h2⟩ := exists_injOn_image_eq (s := atc v) (t := range (atc v).card)
      (card_range _).symm
    exact ⟨ix, h2, h1⟩
  choose ix hixinj hiximg using hidx
  set g : Sym2 V → V × ℕ := fun e => (cen e, ix (cen e) e / L) with hg
  set I := loB.image g with hI
  set size : V × ℕ → ℕ := fun k => (loB.filter (g · = k)).card with hsize
  have hsizeL : ∀ k, size k ≤ L := by
    intro k
    have h1 : ((loB.filter (g · = k)).image (ix k.1)) ⊆ Ico (k.2 * L) (k.2 * L + L) := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := mem_image.1 hz
      rw [mem_filter] at he
      have h2 : cen e = k.1 := congrArg Prod.fst he.2
      have h3 : ix (cen e) e / L = k.2 := congrArg Prod.snd he.2
      rw [h2] at h3
      have h4 := Nat.div_add_mod (ix k.1 e) L
      have h5 := Nat.mod_lt (ix k.1 e) (show 0 < L by omega)
      rw [h3, mul_comm] at h4
      exact mem_Ico.2 ⟨by omega, by omega⟩
    have h6 : Set.InjOn (ix k.1) (loB.filter (g · = k)) := by
      refine (hixinj k.1).mono fun e he => ?_
      rw [mem_coe, mem_filter] at he
      exact mem_filter.2 ⟨he.1, congrArg Prod.fst he.2⟩
    have := card_le_card h1
    rw [card_image_of_injOn h6, Nat.card_Ico] at this
    simp only [hsize]
    omega
  have hsizesum : ∑ k ∈ I, size k = M := by
    rw [← hloBc]
    exact (card_eq_sum_card_fiberwise fun e he => mem_image_of_mem g he).symm
  set l := I.card with hl
  have hlM : l ≤ M := hloBc ▸ card_image_le
  have hMlL : M ≤ l * L := by
    rw [← hsizesum, hl, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun k _ => hsizeL k
  have hlC : l ≤ C.card + M / L := by
    have h1 : I ⊆ C.biUnion fun v =>
        (range (((atc v).card + L - 1) / L)).image fun t => (v, t) := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := mem_image.1 hk
      have heat : e ∈ atc (cen e) := mem_filter.2 ⟨he, rfl⟩
      refine mem_biUnion.2 ⟨cen e, (hcen e he).1, mem_image.2 ⟨_, mem_range.2 ?_, rfl⟩⟩
      have h2 : ix (cen e) e < (atc (cen e)).card :=
        mem_range.1 (hiximg (cen e) ▸ mem_image_of_mem _ heat)
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul]
      have := Nat.div_mul_le_self (ix (cen e) e) L
      omega
    have h3 : ∀ v, ((atc v).card + L - 1) / L ≤ (atc v).card / L + 1 := by
      intro v
      refine (Nat.div_le_div_right (show (atc v).card + L - 1 ≤ (atc v).card + L by omega)).trans
        ?_
      rw [Nat.add_div_right _ (show 0 < L by omega)]
    have h4 : ∑ v ∈ C, (atc v).card / L ≤ M / L := by
      rw [Nat.le_div_iff_mul_le (by omega), sum_mul]
      refine (sum_le_sum fun v _ => Nat.div_mul_le_self _ _).trans ?_
      rw [← hloBc, card_eq_sum_card_fiberwise (f := cen) (t := C) fun e he => (hcen e he).1]
    refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum fun v _ => card_image_le.trans ((card_range _).le.trans (h3 v))).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    omega
  clear_value l M I
  -- a balanced order of the stars
  obtain ⟨ord, hnd, hordI, hpre⟩ := exists_balanced_order
    (fun k => (l : ℤ) * size k - M) ((l : ℤ) * L) I (fun k hk => by
      have h1 := hsizeL k
      have h2 : (l : ℤ) * size k ≤ (l : ℤ) * L := by exact_mod_cast Nat.mul_le_mul_left l h1
      have h3 : (M : ℤ) ≤ (l : ℤ) * L := by exact_mod_cast hMlL
      have h4 : (0 : ℤ) ≤ (l : ℤ) * size k := by positivity
      exact abs_le.2 ⟨by omega, by omega⟩) 0
      (abs_zero.le.trans (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))) (by
      rw [zero_add, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hl, ← Nat.cast_sum,
        hsizesum]
      ring)
  have hordmem : ∀ e ∈ loB, g e ∈ ord := fun e he => by
    refine List.mem_toFinset.1 ?_
    rw [hordI, hI]
    exact mem_image_of_mem _ he
  obtain ⟨pos, hposinj, hposimg, hposb⟩ := exists_positions loB g ord hnd hordmem
  set start : ℕ → ℕ := fun j => ((ord.take j).map size).sum with hstart
  have hbal : ∀ j ≤ ord.length, |(l : ℤ) * start j - j * M| ≤ (l : ℤ) * L := by
    intro j hj
    have h1 : ∀ t : List (V × ℕ), (t.map fun k => (l : ℤ) * size k - M).sum =
        (l : ℤ) * ((t.map size).sum : ℕ) - t.length * M := by
      intro t
      induction t with
      | nil => simp
      | cons x t ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
        push_cast
        ring
    have h2 := hpre j
    rw [zero_add, h1, List.length_take, min_eq_left hj] at h2
    exact h2
  -- which quota interval an edge falls into
  set W := loB.filter (pos · < c) with hW
  set Z := loB \ W with hZ
  have hposM : loB.image pos = range M := hloBc ▸ hposimg
  have hcM : c ≤ M := by omega
  have hWimg : W.image pos = range c := by
    ext z
    rw [mem_image, mem_range]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (mem_filter.1 he).2
    · intro hz
      have : z ∈ loB.image pos := hposM ▸ mem_range.2 (hz.trans_le hcM)
      obtain ⟨e, he, rfl⟩ := mem_image.1 this
      exact ⟨e, mem_filter.2 ⟨he, hz⟩, rfl⟩
  have hWlo : W ⊆ loB := filter_subset _ _
  have hWinj : Set.InjOn pos W := hposinj.mono (coe_subset.2 hWlo)
  have hWc : W.card = c := by
    rw [← card_image_of_injOn hWinj, hWimg, card_range]
  have hex : ∀ p, p < c → ∃ j, j < n ∧ q j ≤ p ∧ p < q (j + 1) := by
    intro p hp
    have h1 : ∃ j, p < q (j + 1) := by
      refine ⟨n - 1, ?_⟩
      rw [Nat.sub_add_cancel hn0, hqn]
      exact hp
    refine ⟨Nat.find h1, ?_, ?_, Nat.find_spec h1⟩
    · have : Nat.find h1 ≤ n - 1 := Nat.find_min' h1 (by rw [Nat.sub_add_cancel hn0, hqn]; exact hp)
      omega
    · rcases Nat.eq_zero_or_pos (Nat.find h1) with h | h
      · rw [h, hq0]; exact Nat.zero_le _
      · have := Nat.find_min h1 (Nat.sub_lt h Nat.one_pos)
        rw [Nat.sub_add_cancel h] at this
        exact not_lt.1 this
  set iv : Sym2 V → ℕ := fun e =>
    if h : pos e < c then (hex (pos e) h).choose else 0 with hiv
  have hivspec : ∀ e ∈ W, iv e < n ∧ q (iv e) ≤ pos e ∧ pos e < q (iv e + 1) := by
    intro e he
    have h := (mem_filter.1 he).2
    simp only [hiv, dite_eq_left h]
    exact (hex (pos e) h).choose_spec
  have hivfib : ∀ j, (W.filter (iv · = j)).card = (R.filter (key HA · = j)).card := by
    intro j
    rcases lt_or_ge j n with hj | hj
    swap
    · rw [filter_eq_empty_iff.2 fun e he h => ?_, filter_eq_empty_iff.2 fun e he h => ?_]
      · have := hkeylt e (hRsub he)
        omega
      · have := (hivspec e he).1
        omega
    rw [hRfib j hj, hresc j]
    have himg : (W.filter (iv · = j)).image pos = Ico (q j) (q (j + 1)) := by
      ext z
      rw [mem_image, mem_Ico]
      constructor
      · rintro ⟨e, he, rfl⟩
        rw [mem_filter] at he
        exact he.2 ▸ (hivspec e he.1).2
      · rintro ⟨h1, h2⟩
        have hz : z < c := h2.trans_le (hqn ▸ hqmono hj)
        have : z ∈ W.image pos := hWimg ▸ mem_range.2 hz
        obtain ⟨e, he, rfl⟩ := mem_image.1 this
        refine ⟨e, mem_filter.2 ⟨he, ?_⟩, rfl⟩
        have h3 := hivspec e he
        rcases lt_trichotomy (iv e) j with h | h | h
        · have := hqmono (Nat.succ_le_of_lt h)
          rw [Nat.succ_eq_add_one] at this
          omega
        · exact h
        · have := hqmono (Nat.succ_le_of_lt h)
          rw [Nat.succ_eq_add_one] at this
          omega
    rw [← card_image_of_injOn (hWinj.mono (coe_subset.2 (filter_subset _ _))), himg,
      Nat.card_Ico]
  have : Nonempty (Sym2 V) := ⟨s(Classical.arbitrary V, Classical.arbitrary V)⟩
  obtain ⟨f₂, hf₂, hf₂i, hf₂k⟩ := exists_fiber_bij W R iv (key HA) hivfib
  have hf₂m : ∀ e ∈ W, f₂ e ∈ R := fun e he => hf₂i ▸ mem_image_of_mem _ he
  have hsame : ∀ i, ((W.filter (iv · = i)).image g).card ≤ l * D / M + 2 * L + 2 := by
    intro i
    set Wi := W.filter (iv · = i) with hWi
    rcases Wi.eq_empty_or_nonempty with h0 | ⟨w0, hw0⟩
    · rw [h0, image_empty, card_empty]
      exact Nat.zero_le _
    have hw0' := mem_filter.1 hw0
    have hM0 : 0 < M := by
      have := card_pos.2 ⟨w0, hWlo hw0'.1⟩
      omega
    have hin : i < n := hw0'.2 ▸ (hivspec w0 hw0'.1).1
    set J := Wi.image fun e => ord.idxOf (g e) with hJ
    have h1 : (Wi.image g).card ≤ J.card := by
      have hinj : Set.InjOn (fun k : V × ℕ => ord.idxOf k) (Wi.image g) := by
        intro x hx y _ hxy
        obtain ⟨e, he, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        exact (List.idxOf_inj (hordmem e (hWlo (mem_filter.1 he).1))).1 hxy
      rw [← card_image_of_injOn hinj, image_image]
      exact le_rfl
    refine h1.trans ?_
    have hJne : J.Nonempty := ⟨_, mem_image_of_mem _ hw0⟩
    have hJc : J.card ≤ J.max' hJne + 1 - J.min' hJne := by
      rw [← Nat.card_Icc]
      exact card_le_card fun x hx => mem_Icc.2 ⟨J.min'_le x hx, J.le_max' x hx⟩
    refine hJc.trans ?_
    obtain ⟨x0, hx0, hx0j⟩ := mem_image.1 (J.min'_mem hJne)
    obtain ⟨x1, hx1, hx1j⟩ := mem_image.1 (J.max'_mem hJne)
    rw [← hx0j, ← hx1j]
    have hx0' := mem_filter.1 hx0
    have hx1' := mem_filter.1 hx1
    have hp0 := hposb x0 (hWlo hx0'.1)
    have hp1 := hposb x1 (hWlo hx1'.1)
    have hi0 := (hivspec x0 hx0'.1).2
    have hi1 := (hivspec x1 hx1'.1).2
    rw [hx0'.2] at hi0
    rw [hx1'.2] at hi1
    have hdi : q (i + 1) ≤ q i + D := by
      have h1 : d i ≤ D := Finset.le_sup (f := d) (mem_range.2 hin)
      have h2 := hqmono (Nat.le_add_right i 1)
      simp only [hd] at h1
      omega
    have hlen0 := List.idxOf_lt_length_of_mem (hordmem x0 (hWlo hx0'.1))
    have hlen1 := List.idxOf_lt_length_of_mem (hordmem x1 (hWlo hx1'.1))
    refine group_span hM0 hlM (hbal _ hlen1.le) (hbal _ (Nat.succ_le_of_lt hlen0)) ?_
    have e1 : start (ord.idxOf (g x1)) ≤ pos x1 := hp1.1
    have e2 : pos x0 < start (ord.idxOf (g x0) + 1) := hp0.2
    omega
  have part2 : Matched R W (l * D / M + 2 * L + 2 + 1 + (L + 1) * (HA.card + K)) := by
    refine matched_batches hf₂ hf₂i hWlo hloBl (hA.mono (hRsub.trans hhiAs)) iv g
      (fun k => ?_) (fun e he => (hcen e (hWlo he)).2) hloBd HA rk hrkinj (fun e he => ?_) hsame
    · refine (card_le_card fun e he => ?_).trans (hsizeL k)
      rw [mem_filter] at he ⊢
      exact ⟨hWlo he.1, he.2⟩
    · obtain ⟨v, h1, h2, h3, h4⟩ := hkeyspec HA _ (hhiAmem _ (hRsub (hf₂m e he)))
      rw [hf₂k e he] at h3 h4
      exact ⟨v, h1, h2, h3, h4⟩
  -- the remaining edges, in matchings
  set loA := A \ hiA with hloA
  have hloAc : loA.card = m - a := by
    rw [hloA, card_sdiff_of_subset hhiAs]
  have hZc : Z.card = m - a := by
    rw [hZ, card_sdiff_of_subset hWlo, hloBc, hWc]
    omega
  have part3 : Matched loA Z (4 * K + 1) :=
    matched_matchings (hA.mono sdiff_subset) (hloBl.mono sdiff_subset) K
      (hlodeg A hiA HA hHA hhiA) (fun v => (deg_mono sdiff_subset v).trans (hloBd v))
      (hloAc.trans hZc.symm)
  -- assembling the three groups
  have h12 := part1.add part2 (show Disjoint U R from sdiff_disjoint)
    (show Disjoint hiB W from disjoint_of_subset_right hWlo disjoint_sdiff)
  have hAsplit : U ∪ R ∪ loA = A := by
    rw [hU, sdiff_union_of_subset hRsub, hloA, union_sdiff_of_subset hhiAs]
  have hBsplit : hiB ∪ W ∪ Z = B := by
    rw [union_assoc, hZ, union_sdiff_of_subset hWlo, hloB, union_sdiff_of_subset hhiBs]
  have h123 := h12.add part3
    (show Disjoint (U ∪ R) loA by
      rw [hU, sdiff_union_of_subset hRsub, hloA]; exact disjoint_sdiff)
    (show Disjoint (hiB ∪ W) Z by
      rw [disjoint_union_left]
      exact ⟨disjoint_of_subset_right sdiff_subset disjoint_sdiff, disjoint_sdiff⟩)
  rw [hAsplit, hBsplit] at h123
  have hBM : B.card - b = M := by rw [hBm, hM]
  rw [hBM]
  refine ⟨D, _, h123, hDM, hDm, hDdeg, ?_, fun v => ?_⟩
  swap
  · by_cases hv : v ∈ HB
    · have : B.filter (v ∈ ·) ⊆ hiB := fun e he => by
        rw [mem_filter] at he
        rw [hhiB]
        exact mem_filter.2 ⟨he.1, v, he.2, hv⟩
      exact (card_le_card this).trans (Nat.le_add_right _ _)
    · rw [hHB, mem_filter] at hv
      exact (not_lt.1 fun h => hv ⟨mem_univ _, h⟩).trans (Nat.le_add_left _ _)
  -- the count
  set t := l * D / M with ht
  set E := HA.card + HB.card + (2 * L + 3 + (L + 1) * (HA.card + K)) + (4 * K + 1) with hE
  have hk : HA.card + HB.card + (t + 2 * L + 2 + 1 + (L + 1) * (HA.card + K)) + (4 * K + 1)
      = t + E := by omega
  have hE' : E + L ^ 3 ≤ 100 * L ^ 3 := by
    have h1 : (L + 1) * (HA.card + K) ≤ (2 * L) * (9 * (L * L)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * L) * (9 * (L * L)) = 18 * L ^ 3 := by ring
    have h3 : L ≤ L ^ 3 := Nat.le_self_pow (by omega) L
    have h4 : L * L ≤ L ^ 3 := by
      rw [pow_succ, sq]
      exact Nat.le_mul_of_pos_right _ hL1
    have h5 : 1 ≤ L ^ 3 := hL1.trans h3
    omega
  have hDL : D / L ≤ L ^ 3 := by
    refine Nat.div_le_of_le_mul ?_
    have : K * K = L * L ^ 3 := by rw [hKL]; ring
    omega
  rw [hk, add_mul]
  have htb : t * (2 * M + n) ≤ 2 * n * D + L ^ 3 * (2 * M + n) := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · have : t = 0 := by rw [ht, h0, Nat.div_zero]
      rw [this, zero_mul]
      exact Nat.zero_le _
    refine Nat.le_of_mul_le_mul_right ?_ h0
    have h1 : t * M ≤ (C.card + M / L) * D :=
      (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_right _ hlC)
    have h2 : M / L * D ≤ M * L ^ 3 := by
      have h3 : D ≤ L * L ^ 3 := by
        have : K * K = L * L ^ 3 := by rw [hKL]; ring
        omega
      refine (Nat.mul_le_mul_left _ h3).trans ?_
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    calc t * (2 * M + n) * M = t * M * (2 * M + n) := by ring
      _ ≤ (C.card + M / L) * D * (2 * M + n) := Nat.mul_le_mul_right _ h1
      _ = C.card * (2 * M + n) * D + M / L * D * (2 * M + n) := by ring
      _ ≤ 2 * n * M * D + M * L ^ 3 * (2 * M + n) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hCc) (Nat.mul_le_mul_right _ h2)
      _ = (2 * n * D + L ^ 3 * (2 * M + n)) * M := by ring
  have h6 := Nat.mul_le_mul_right (2 * M + n) hE'
  rw [add_mul] at h6
  omega

end CommonDecompositions
