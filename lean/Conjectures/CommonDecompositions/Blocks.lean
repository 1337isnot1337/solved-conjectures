import Conjectures.CommonDecompositions.Matchings

/-!
# Blocks of star forests (Section 7)

`can_block` is the update (10) under the gaps (9). `exists_phase` runs blocks down to a degree
bound near `Bn` at the cost (11).
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

/-- The sizes of the stars in one part: `q` stars with two edges, one of them enlarged to three
edges when `β = 1`. -/
def sizes (q β : ℕ) (i : Fin q) : ℕ := 2 + if (i : ℕ) = 0 then β else 0

lemma sum_sizes {q β : ℕ} (hq : 0 < q) : ∑ i, sizes q β i = 2 * q + β := by
  unfold sizes
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  congr 1
  rw [sum_eq_single (⟨0, hq⟩ : Fin q)]
  · simp
  · intro b _ hb
    exact ite_eq_right fun h => hb (Fin.ext h)
  · simp

/-- One part of a block, with prescribed high degree centers. -/
lemma exists_part {q β D : ℕ} (hq : 0 < q) (hβ : β ≤ 1) {G : Finset (Sym2 V)} (hG : Loopless G)
    (hD : ∀ v, deg G v ≤ D) (W : Finset V) (hW : W.card ≤ q)
    (hWd : ∀ w ∈ W, 10 * (q + 1) ≤ deg G w)
    (h1 : (q - 1) * D + Fintype.card V / 2 + 40 * (q * (q + 1)) < G.card)
    (h2 : β = 1 → Fintype.card V + 40 * (q * (q + 1)) < G.card)
    (z : Option V) (hz : ∀ w, z = some w → w ∈ W) :
    ∃ F : StarForest G (sizes q β), (∀ w ∈ W, ∃ i, F.c i = w) ∧
      ∀ w, z = some w → F.c ⟨0, hq⟩ = w := by
  have hV : Nonempty V := by
    obtain ⟨e, -⟩ := card_pos.1 (show 0 < G.card by omega)
    induction e with
    | _ a b => exact ⟨a⟩
  set H := univ.filter fun v => 10 * (q + 1) ≤ deg G v with hH
  have hWH : W ⊆ H := fun w hw => mem_filter.2 ⟨mem_univ _, hWd w hw⟩
  obtain ⟨C, hWC, hCH, hCc⟩ : ∃ C, W ⊆ C ∧ C ⊆ H ∧ C.card = min q H.card :=
    exists_subsuperset_card_eq hWH (le_min hW (card_le_card hWH)) (min_le_right _ _)
  have hCq : C.card ≤ q := hCc ▸ min_le_left _ _
  obtain ⟨J, hJ0, -, hJc⟩ : ∃ J : Finset (Fin q),
      (if C.card = 0 then ∅ else {⟨0, hq⟩}) ⊆ J ∧ J ⊆ univ ∧ J.card = C.card := by
    refine exists_subsuperset_card_eq (subset_univ _) ?_ (by simpa using hCq)
    split
    · simp
    · rw [card_singleton]; omega
  have h0J : 0 < C.card → (⟨0, hq⟩ : Fin q) ∈ J := fun h =>
    hJ0 (by rw [ite_eq_right h.ne']; exact mem_singleton_self _)
  obtain ⟨c, hcJ, hcC, hcsur, hcz⟩ : ∃ c : Fin q → V, Set.InjOn c J ∧ (∀ i ∈ J, c i ∈ C) ∧
      (∀ v ∈ C, ∃ i ∈ J, c i = v) ∧ ∀ w, z = some w → c ⟨0, hq⟩ = w := by
    obtain ⟨v₀⟩ := hV
    let e := Finset.equivOfCardEq hJc
    set c : Fin q → V := fun i => if h : i ∈ J then (e ⟨i, h⟩ : V) else v₀ with hc
    have hinj : Set.InjOn c J := by
      intro a ha b hb hab
      rw [mem_coe] at ha hb
      simp only [hc, dite_eq_left ha, dite_eq_left hb] at hab
      exact congrArg Subtype.val (e.injective (Subtype.ext hab))
    have hmem : ∀ i ∈ J, c i ∈ C := fun i hi => by
      simp only [hc, dite_eq_left hi]
      exact (e ⟨i, hi⟩).2
    have hsur : ∀ v ∈ C, ∃ i ∈ J, c i = v := by
      intro v hv
      refine ⟨_, (e.symm ⟨v, hv⟩).2, ?_⟩
      simp only [hc]
      rw [dite_eq_left (e.symm ⟨v, hv⟩).2, Subtype.coe_eta, e.apply_symm_apply]
    rcases z with _ | w
    · exact ⟨c, hinj, hmem, hsur, by simp⟩
    have hwC : w ∈ C := hWC (hz w rfl)
    obtain ⟨i, hi, hiw⟩ := hsur w hwC
    have h0 := h0J (card_pos.2 ⟨w, hwC⟩)
    set π := Equiv.swap (⟨0, hq⟩ : Fin q) i with hπ
    have hπJ : ∀ a ∈ J, π a ∈ J := by
      intro a ha
      rw [hπ, Equiv.swap_apply_def]
      split
      · exact hi
      split
      · exact h0
      · exact ha
    refine ⟨c ∘ π, fun a ha b hb hab => ?_, fun a ha => hmem _ (hπJ a ha), fun v hv => ?_, ?_⟩
    · exact π.injective (hinj (hπJ a ha) (hπJ b hb) hab)
    · obtain ⟨a, ha, hav⟩ := hsur v hv
      refine ⟨π a, hπJ a ha, ?_⟩
      simp only [Function.comp, hπ, Equiv.swap_apply_self]
      exact hav
    · intro w' hw'
      cases hw'
      simp only [Function.comp, hπ, Equiv.swap_apply_left]
      exact hiw
  have hN : ∑ i, (sizes q β i + 1) ≤ 4 * q := by
    rw [sum_add_distrib, sum_sizes hq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hdeg : ∀ i ∈ J, 4 * q ≤ deg G (c i) := by
    intro i hi
    have := (mem_filter.1 (hCH (hcC i hi))).2
    omega
  obtain ⟨Δ, hout, hE⟩ : ∃ Δ, (∀ v, (∀ i ∈ J, c i ≠ v) → deg G v ≤ Δ) ∧
      ∀ i ∉ J, ∑ j ∈ J, deg G (c j) + 4 * q * Δ + Fintype.card V * (sizes q β i - 1) / 2
        < G.card := by
    rcases eq_or_lt_of_le hCq with hfull | hlt
    · have : J = univ := eq_univ_of_card _ (by simp [hJc, hfull])
      exact ⟨Fintype.card V, fun v _ => (deg_le_pred hG v).trans (Nat.sub_le _ _),
        fun i hi => absurd (this ▸ mem_univ i) hi⟩
    refine ⟨10 * (q + 1), fun v hv => ?_, fun i hi => ?_⟩
    · have hCH' : C = H := eq_of_subset_of_card_le hCH (by omega)
      by_contra h
      obtain ⟨i, hi, hiv⟩ := hcsur v (hCH' ▸ mem_filter.2 ⟨mem_univ _, by omega⟩)
      exact hv i hi hiv
    have hsum : ∑ j ∈ J, deg G (c j) ≤ C.card * D := by
      rw [← hJc, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun j _ => hD _
    have hconst : 4 * q * (10 * (q + 1)) = 40 * (q * (q + 1)) := by ring
    by_cases hi0 : (i : ℕ) = 0 ∧ β = 1
    · have hC0 : C.card = 0 := by
        by_contra h
        apply hi
        rw [show i = ⟨0, hq⟩ from Fin.ext hi0.1]
        exact h0J (Nat.pos_of_ne_zero h)
      have hs : sizes q β i = 3 := by simp [sizes, hi0.1, hi0.2]
      rw [hC0, zero_mul] at hsum
      have := h2 hi0.2
      rw [hs]
      omega
    · have hs : sizes q β i = 2 := by
        unfold sizes
        split
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hβ with h | h
          · omega
          · exact absurd ⟨by assumption, h⟩ hi0
        · rfl
      have : C.card * D ≤ (q - 1) * D := Nat.mul_le_mul_right _ (by omega)
      rw [hs]
      omega
  obtain ⟨F, hF⟩ := exists_starForest (s := sizes q β) hG hcJ (4 * q) Δ hN hdeg hout hE hV
  have h0 : ∀ w, z = some w → (⟨0, hq⟩ : Fin q) ∈ J := fun w hw =>
    h0J (card_pos.2 ⟨w, hWC (hz w hw)⟩)
  refine ⟨F, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨i, hi, hiw⟩ := hcsur w (hWC hw)
    exact ⟨i, (hF i hi).trans hiw⟩
  · exact (hF _ (h0 w hw)).trans (hcz w hw)

/-- The update (10): a block of `q` parts lowers the degree bound by `2q + β`. -/
lemma can_block {q β E D r : ℕ} (hq : 0 < q) (hβ : β ≤ 1)
    (h1 : (q - 1) * D + Fintype.card V / 2 + 50 * (q + 1) ^ 2 ≤ E)
    (h2 : β = 1 → Fintype.card V + 50 * (q + 1) ^ 2 ≤ E)
    (h3 : E + (q + 1) ^ 2 < (q + 1) * (D - (2 * q + β))) (h4 : 50 * (q + 1) ^ 2 ≤ D)
    (h : Can (cls V (E - q * (2 * q + β)) (D - (2 * q + β))) r) :
    Can (cls V E D) (r + q) := by
  set d₀ := 2 * q + β with hd₀
  have hbig : q * d₀ + 40 * (q * (q + 1)) < 50 * (q + 1) ^ 2 := by
    have : q * d₀ ≤ q * (2 * q + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have main : ∀ G ∈ cls V E D, ∃ P : ℕ → Finset (Sym2 V),
      (∀ k < q, ∃ G' : Finset (Sym2 V), ∃ F : StarForest G' (sizes q β), P k = F.edges ∧
        P k ⊆ G) ∧ (∀ k < q, ∀ l < q, k ≠ l → Disjoint (P k) (P l)) ∧
      G \ (range q).biUnion P ∈ cls V (E - q * d₀) (D - d₀) := by
    rintro G ⟨hG, hGE, hGD⟩
    set W := univ.filter fun v => D - d₀ < deg G v with hW
    have hWq : W.card ≤ q := by
      by_contra hc
      obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (show q + 1 ≤ W.card by omega)
      have h5 := sum_deg_le G S
      have h6 : S.card * (D - d₀ + 1) ≤ ∑ v ∈ S, deg G v := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 (hS hv)).2
      rw [hSc] at h5 h6
      rw [hGE, ← pow_two] at h5
      have : (q + 1) * (D - d₀) ≤ (q + 1) * (D - d₀ + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h0 : 0 < q := hq
    obtain ⟨g, hg⟩ : ∃ g : V → ℕ, Set.InjOn g W ∧ ∀ w ∈ W, g w < q := by
      let e := W.equivFin
      refine ⟨fun w => if h : w ∈ W then (e ⟨w, h⟩ : ℕ) else 0, fun a ha b hb hab => ?_,
        fun w hw => ?_⟩
      · rw [mem_coe] at ha hb
        simp only [dite_eq_left ha, dite_eq_left hb] at hab
        exact congrArg Subtype.val (e.injective (Fin.ext hab))
      · simp only [dite_eq_left hw]
        exact (e ⟨w, hw⟩).2.trans_le hWq
    have rounds : ∀ k ≤ q, ∃ P : ℕ → Finset (Sym2 V),
        (∀ i < k, ∃ G' : Finset (Sym2 V), ∃ F : StarForest G' (sizes q β), P i = F.edges ∧
          P i ⊆ G) ∧ (∀ i < k, ∀ l < k, i ≠ l → Disjoint (P i) (P l)) ∧
        ∀ w ∈ W, 2 * k + (if g w < k then β else 0) ≤ deg ((range k).biUnion P) w := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨P, hP, hPd, hPw⟩ := ih (by omega)
        set U := (range k).biUnion P with hU
        have hUG : U ⊆ G := biUnion_subset.2 fun i hi => by
          obtain ⟨_, _, _, h⟩ := hP i (mem_range.1 hi)
          exact h
        have hPc : ∀ i < k, (P i).card = d₀ := by
          intro i hi
          obtain ⟨_, F, h, -⟩ := hP i hi
          rw [h, F.card_edges, sum_sizes hq]
        have hUc : U.card = k * d₀ := by
          rw [hU, card_biUnion fun i hi l hl hil => hPd i (mem_range.1 hi) l (mem_range.1 hl) hil,
            sum_congr rfl fun i hi => hPc i (mem_range.1 hi), sum_const, card_range, smul_eq_mul]
        have hkd : k * d₀ + d₀ ≤ q * d₀ := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hk
        set G' := G \ U with hG'
        have hG'c : G'.card + k * d₀ = E := by
          rw [← hUc, ← hGE]
          exact card_sdiff_add_card_eq_card hUG
        have hWd : ∀ w ∈ W, 10 * (q + 1) ≤ deg G' w := by
          intro w hw
          have h5 := deg_sdiff_add hUG w
          rw [← hG'] at h5
          have h6 : D - d₀ < deg G w := (mem_filter.1 hw).2
          have h7 : deg U w ≤ q * d₀ := (deg_le_card _ _).trans (by omega)
          have h8 : q * d₀ ≤ q * (2 * q + 1) := Nat.mul_le_mul_left _ (by omega)
          have h9 : q * (2 * q + 1) + (2 * q + 1) + 10 * (q + 1) ≤ 50 * (q + 1) ^ 2 := by
            nlinarith
          omega
        set z : Option V := if h : β = 1 ∧ ∃ w ∈ W, g w = k then some h.2.choose else none
          with hz
        have hzspec : ∀ w, z = some w → β = 1 ∧ w ∈ W ∧ g w = k := by
          intro w hw
          rw [hz] at hw
          split at hw
          · rename_i h
            cases hw
            exact ⟨h.1, h.2.choose_spec⟩
          · exact absurd hw (by simp)
        obtain ⟨F, hFW, hF0⟩ := exists_part hq hβ (D := D) (hG.mono sdiff_subset)
          (fun v => (deg_mono sdiff_subset v).trans (hGD v)) W hWq hWd
          (show (q - 1) * D + Fintype.card V / 2 + 40 * (q * (q + 1)) < G'.card by omega)
          (fun hb => show Fintype.card V + 40 * (q * (q + 1)) < G'.card by
            have := h2 hb; omega) z (fun w hw => (hzspec w hw).2.1)
        have hFU : Disjoint F.edges U := disjoint_of_subset_left F.edges_subset sdiff_disjoint
        have hsub : F.edges ⊆ G := F.edges_subset.trans sdiff_subset
        set P' := Function.update P k F.edges with hP'
        have hP'k : P' k = F.edges := Function.update_self _ _ _
        have hP'i : ∀ i < k, P' i = P i := fun i hi => Function.update_of_ne hi.ne _ _
        have hPU : ∀ i < k, P i ⊆ U := fun i hi =>
          subset_biUnion_of_mem P (mem_range.2 hi)
        have hU' : (range (k + 1)).biUnion P' = F.edges ∪ U := by
          rw [range_add_one, biUnion_insert, hP'k]
          congr 1
          exact biUnion_congr rfl fun i hi => hP'i i (mem_range.1 hi)
        refine ⟨P', fun i hi => ?_, fun i hi l hl hil => ?_, fun w hw => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · rw [hP'i i hi]; exact hP i hi
          · exact ⟨G', F, hP'k, hP'k ▸ hsub⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi' <;>
            rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | hl'
          · rw [hP'i i hi', hP'i l hl']; exact hPd i hi' l hl' hil
          · rw [hP'i i hi', hl', hP'k]
            exact (disjoint_of_subset_right (hPU i hi') hFU).symm
          · rw [hP'i l hl', hi', hP'k]
            exact disjoint_of_subset_right (hPU l hl') hFU
          · exact absurd (hi'.trans hl'.symm) hil
        · rw [hU', deg_union hFU]
          have hprev := hPw w hw
          obtain ⟨i, hi⟩ := hFW w hw
          have hci : sizes q β i ≤ deg F.edges w := hi ▸ F.le_deg_edges i
          have h2i : 2 ≤ sizes q β i := Nat.le_add_right _ _
          by_cases hgk : g w = k
          · rw [ite_eq_right (by omega : ¬ g w < k)] at hprev
            rw [ite_eq_left (by omega : g w < k + 1)]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hβ with hb | hb
            · omega
            have hex : β = 1 ∧ ∃ w ∈ W, g w = k := ⟨hb, w, hw, hgk⟩
            have hch : hex.2.choose = w :=
              hg.1 hex.2.choose_spec.1 hw (hex.2.choose_spec.2.trans hgk.symm)
            have hzw : z = some w := by rw [hz, dite_eq_left hex, hch]
            have h3 : 2 + β ≤ deg F.edges w := by
              have := F.le_deg_edges ⟨0, hq⟩
              rw [hF0 w hzw] at this
              simpa [sizes] using this
            omega
          · have : (g w < k + 1) = (g w < k) := propext (by omega)
            simp only [this]
            omega
    obtain ⟨P, hP, hPd, hPw⟩ := rounds q le_rfl
    refine ⟨P, hP, hPd, ?_⟩
    have hUG : (range q).biUnion P ⊆ G := biUnion_subset.2 fun i hi => by
      obtain ⟨_, _, _, h⟩ := hP i (mem_range.1 hi)
      exact h
    have hUc : ((range q).biUnion P).card = q * d₀ := by
      rw [card_biUnion fun i hi l hl hil => hPd i (mem_range.1 hi) l (mem_range.1 hl) hil,
        sum_congr rfl fun i hi => show (P i).card = d₀ by
          obtain ⟨_, F, h, -⟩ := hP i (mem_range.1 hi)
          rw [h, F.card_edges, sum_sizes hq], sum_const, card_range, smul_eq_mul]
    refine ⟨hG.mono sdiff_subset, ?_, fun v => ?_⟩
    · rw [card_sdiff_of_subset hUG, hUc, hGE]
    · have h5 := deg_sdiff_add hUG v
      by_cases hv : v ∈ W
      · have h6 := hPw v hv
        rw [ite_eq_left (hg.2 v hv)] at h6
        have := hGD v
        omega
      · have : ¬ D - d₀ < deg G v := fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)
        omega
  rcases (cls V E D).eq_empty_or_nonempty with hemp | ⟨G₀, hG₀⟩
  · rw [hemp]
    exact ⟨fun _ => ∅, fun G hG => absurd hG (Set.notMem_empty _)⟩
  obtain ⟨P₀, hP₀, -, -⟩ := main G₀ hG₀
  refine h.step (fun k => P₀ k) fun G hG => ?_
  obtain ⟨P, hP, hPd, hrest⟩ := main G hG
  refine ⟨fun k => P k, fun i j hij => hPd _ i.2 _ j.2 fun h => hij (Fin.ext h), fun i => ?_,
    fun i => ?_, ?_⟩
  · obtain ⟨_, _, _, h⟩ := hP i i.2
    exact h
  · obtain ⟨_, F₀, h0, -⟩ := hP₀ i i.2
    obtain ⟨_, F, h1, -⟩ := hP i i.2
    simp only [h0, h1]
    exact F₀.iso F
  · have : univ.biUnion (fun k : Fin q => P k) = (range q).biUnion P := by
      ext e
      simp only [mem_biUnion, mem_univ, true_and, mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
    rw [this]
    exact hrest

/-- Several blocks. The gaps need only be checked at the final degree bound. -/
lemma can_blocks {q β r : ℕ} (hq : 0 < q) (hβ : β ≤ 1) :
    ∀ (b E D E' D' : ℕ), E = E' + b * (q * (2 * q + β)) → D = D' + b * (2 * q + β) →
      (q - 1) * D' + Fintype.card V / 2 + 50 * (q + 1) ^ 2 ≤ E' →
      (β = 1 → Fintype.card V + 50 * (q + 1) ^ 2 ≤ E') →
      E' + 50 * (q + 1) ^ 2 ≤ (q + 1) * D' → 50 * (q + 1) ^ 2 ≤ D' →
      Can (cls V E' D') r → Can (cls V E D) (r + b * q) := by
  intro b
  induction b with
  | zero =>
    intro E D E' D' hE hD _ _ _ _ h
    simp only [zero_mul, add_zero] at hE hD ⊢
    rwa [hE, hD]
  | succ b ih =>
    intro E D E' D' hE hD h1 h2 h3 h4 h
    set d₀ := 2 * q + β with hd₀
    have hEs : E - q * d₀ = E' + b * (q * d₀) := by rw [hE, Nat.succ_mul]; omega
    have hDs : D - d₀ = D' + b * d₀ := by rw [hD, Nat.succ_mul]; omega
    have hrec := ih (E - q * d₀) (D - d₀) E' D' hEs hDs h1 h2 h3 h4 h
    rw [show r + (b + 1) * q = (r + b * q) + q by ring]
    have hm : (q - 1) * (b * d₀) + (b + 1) * d₀ = b * (q * d₀) + d₀ := by
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hq
      simp only [zero_add, Nat.add_sub_cancel]
      ring
    have hD1 : (q - 1) * D = (q - 1) * D' + (q - 1) * ((b + 1) * d₀) := by rw [hD, mul_add]
    have hbq : (q - 1) * ((b + 1) * d₀) ≤ (b + 1) * (q * d₀) := by
      calc (q - 1) * ((b + 1) * d₀) ≤ q * ((b + 1) * d₀) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = (b + 1) * (q * d₀) := by ring
    refine can_block hq hβ (by omega) (fun hb => by have := h2 hb; omega) ?_
      (by omega) hrec
    have e1 : (q + 1) * (D - d₀) = (q + 1) * D' + b * (q * d₀) + b * d₀ := by rw [hDs]; ring
    have e2 : E = E' + b * (q * d₀) + q * d₀ := by rw [hE]; ring
    have e3 : q * d₀ + (q + 1) ^ 2 < 50 * (q + 1) ^ 2 := by
      have : q * d₀ ≤ q * (2 * q + 1) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    rw [← hd₀, e1]
    omega

/-- Run blocks until the degree bound is near `Bn`, keeping `R = E - qD`. -/
lemma exists_phase {q β E D : ℕ} (hq : 0 < q) (hβ : β ≤ 1) {B δ : ℝ} (R : ℤ)
    (hR : R = (E : ℤ) - q * D) (hδ : 0 ≤ δ)
    (hn : 50 * ((q : ℝ) + 1) ^ 2 + 1 ≤ δ * Fintype.card V) (hBδ : δ ≤ B)
    (hD : B * Fintype.card V ≤ D)
    (h1 : (1 / 2 + δ) * Fintype.card V ≤ R + B * Fintype.card V)
    (h2 : β = 1 → (1 + δ) * Fintype.card V ≤ R + q * (B * Fintype.card V))
    (h3 : (R : ℝ) ≤ (B - δ) * Fintype.card V) :
    ∃ b E' D' : ℕ, D = D' + b * (2 * q + β) ∧ E' ≤ E ∧ (E' : ℤ) - q * D' = R ∧
      B * Fintype.card V ≤ D' ∧ (D' : ℝ) ≤ B * Fintype.card V + (2 * q + β) ∧
      ∀ r, Can (cls V E' D') r → Can (cls V E D) (r + b * q) := by
  set n := Fintype.card V with hncard
  set d₀ := 2 * q + β with hd₀
  have hd0 : 0 < d₀ := by omega
  have hd0r : (0 : ℝ) < d₀ := by exact_mod_cast hd0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set x : ℝ := (D - B * n) / d₀ with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hd0r.le
  set b := ⌊x⌋₊ with hb
  have hb1 : (b : ℝ) * d₀ ≤ D - B * n := by
    have := Nat.floor_le hx0
    rwa [← hb, hx, le_div_iff₀ hd0r] at this
  have hb2 : (D : ℝ) - B * n < (b + 1) * d₀ := by
    have := Nat.lt_floor_add_one x
    rwa [← hb, hx, div_lt_iff₀ hd0r] at this
  have hbn : b * d₀ ≤ D := by
    have : ((b * d₀ : ℕ) : ℝ) ≤ D := by
      push_cast
      have : 0 ≤ B * n := mul_nonneg (hδ.trans hBδ) hn0
      linarith
    exact_mod_cast this
  set D' := D - b * d₀ with hD'
  have hD'r : (D' : ℝ) = D - b * d₀ := by rw [hD', Nat.cast_sub hbn]; push_cast; ring
  have hD1 : B * n ≤ D' := by rw [hD'r]; linarith
  have hD2 : (D' : ℝ) ≤ B * n + d₀ := by rw [hD'r]; linarith
  have hC : (50 * ((q : ℝ) + 1) ^ 2) ≤ δ * n := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hE'0 : 0 ≤ R + q * (D' : ℤ) := by
    have : (0 : ℝ) ≤ R + q * D' := by
      have h4 : (D' : ℝ) ≤ q * D' := le_mul_of_one_le_left (Nat.cast_nonneg _) hq1
      have h5 : 0 ≤ (1 / 2 + δ) * n := by positivity
      linarith
    exact_mod_cast this
  set E' := (R + q * (D' : ℤ)).toNat with hE'
  have hE'i : (E' : ℤ) = R + q * D' := Int.toNat_of_nonneg hE'0
  have hE'r : (E' : ℝ) = R + q * D' := by exact_mod_cast hE'i
  have hDD : D = D' + b * d₀ := by omega
  have hEE : E = E' + b * (q * d₀) := by
    have : (E : ℤ) = E' + b * (q * d₀) := by
      rw [hE'i, hR]
      have : (D : ℤ) = D' + b * d₀ := by exact_mod_cast hDD
      rw [this]; ring
    exact_mod_cast this
  refine ⟨b, E', D', hDD, by omega, by rw [hE'i]; ring, hD1, by
    simpa [hd₀] using hD2, fun r h => ?_⟩
  have hsq : (0 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := sq_nonneg _
  refine can_blocks hq hβ b E D E' D' hEE hDD ?_ (fun hb1' => ?_) ?_ ?_ h
  · have : (((q - 1) * D' : ℕ) : ℝ) + n / 2 + 50 * ((q : ℝ) + 1) ^ 2 ≤ E' := by
      rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q from hq), hE'r]
      push_cast
      linarith
    have h5 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
    rw [← hncard, ← Nat.cast_le (α := ℝ)]
    generalize (q - 1) * D' = X at this ⊢
    push_cast
    linarith
  · have h6 := h2 hb1'
    have : (n : ℝ) + 50 * ((q : ℝ) + 1) ^ 2 ≤ E' := by
      have h7 : (q : ℝ) * (B * n) ≤ q * D' := mul_le_mul_of_nonneg_left hD1 (Nat.cast_nonneg _)
      rw [hE'r]
      linarith
    exact_mod_cast this
  · have : (E' : ℝ) + 50 * ((q : ℝ) + 1) ^ 2 ≤ ((q : ℝ) + 1) * D' := by
      rw [hE'r]
      linarith
    exact_mod_cast this
  · have : 50 * ((q : ℝ) + 1) ^ 2 ≤ D' := by
      have h8 : δ * n ≤ B * n := mul_le_mul_of_nonneg_right hBδ hn0
      linarith
    exact_mod_cast this

end CommonDecompositions
