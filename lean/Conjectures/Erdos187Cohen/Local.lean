import Conjectures.Erdos187Cohen.Basic

/-!
# Choosing colors by finite counting

A counting form of the local lemma for two colors, and counts of random sparse assignments.
-/

namespace Erdos187Cohen

open Finset

/-! ### Avoiding prescribed partial colorings -/

section Avoid

variable {V : Type*} [DecidableEq V]

/-- The coloring with ones exactly on `Y`. -/
def ind (Y : Finset V) (v : V) : ZMod 2 := if v ∈ Y then 1 else 0

/-- The coloring `ind Y` agrees with the prescription `E`. -/
def Viol (E : Finset (V × ZMod 2)) (Y : Finset V) : Prop := ∀ p ∈ E, ind Y p.1 = p.2

/-- The variables of a prescription. -/
def vars (E : Finset (V × ZMod 2)) : Finset V := E.image Prod.fst

theorem Viol.congr {E : Finset (V × ZMod 2)} {Y Z : Finset V} (h : Viol E Y)
    (hYZ : ∀ v ∈ vars E, (v ∈ Y ↔ v ∈ Z)) : Viol E Z := by
  intro p hp
  rw [← h p hp]
  have := hYZ p.1 (mem_image_of_mem _ hp)
  simp [ind, this]

theorem Viol.card_vars {E : Finset (V × ZMod 2)} {Y : Finset V} (h : Viol E Y) :
    (vars E).card = E.card := by
  apply card_image_of_injOn
  intro p hp q hq hpq
  have h1 := h p hp
  have h2 := h q hq
  refine Prod.ext hpq ?_
  rw [← h1, ← h2]
  exact congrArg _ hpq

open Classical in
/-- Colorings of `X` avoiding all prescriptions supported in `X`. -/
noncomputable def good (𝓣 : Set (Finset (V × ZMod 2))) (X : Finset V) : Finset (Finset V) :=
  X.powerset.filter fun Y => ∀ E ∈ 𝓣, vars E ⊆ X → ¬ Viol E Y

theorem mem_good {𝓣 : Set (Finset (V × ZMod 2))} {X Y : Finset V} :
    Y ∈ good 𝓣 X ↔ Y ⊆ X ∧ ∀ E ∈ 𝓣, vars E ⊆ X → ¬ Viol E Y := by
  simp [good]

theorem tail_sum (n : ℕ) :
    ∑ r ∈ Ico 16 n, (2 : ℝ) ^ (r / 8) * (2 / 3) ^ (r - 1) ≤ 1 / 2 := by
  have h1 : ∀ r ∈ Ico 16 n, (2 : ℝ) ^ (r / 8) * (2 / 3) ^ (r - 1) ≤ 3 / 2 * (3 / 4) ^ r := by
    intro r hr
    have hr' : 16 ≤ r := (mem_Ico.1 hr).1
    have h2 : (2 : ℝ) ^ (r / 8) ≤ (9 / 8) ^ r := by
      calc (2 : ℝ) ^ (r / 8) ≤ ((9 / 8) ^ 8) ^ (r / 8) := by gcongr; norm_num
        _ = (9 / 8) ^ (8 * (r / 8)) := by rw [pow_mul]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le r 8)
    have h3 : ((2 : ℝ) / 3) ^ (r - 1) = 3 / 2 * (2 / 3) ^ r := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [h3]
    calc _ ≤ (9 / 8 : ℝ) ^ r * (3 / 2 * (2 / 3) ^ r) := by gcongr
      _ = 3 / 2 * ((9 / 8) * (2 / 3)) ^ r := by rw [mul_pow]; ring
      _ = _ := by norm_num
  calc _ ≤ ∑ r ∈ Ico 16 n, 3 / 2 * (3 / 4 : ℝ) ^ r := sum_le_sum h1
    _ = 3 / 2 * ∑ r ∈ Ico 16 n, (3 / 4 : ℝ) ^ r := by rw [mul_sum]
    _ ≤ 3 / 2 * ((3 / 4) ^ 16 / (1 - 3 / 4)) := by
        gcongr
        rcases le_or_gt 16 n with h | h
        · rw [geom_sum_Ico' (by norm_num) h]
          gcongr
          have : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
          linarith
        · rw [Ico_eq_empty (by omega), sum_empty]; positivity
    _ ≤ _ := by norm_num

theorem good_growth_of {𝓣 : Set (Finset (V × ZMod 2))} (h16 : ∀ E ∈ 𝓣, 16 ≤ E.card)
    (hT : ∀ v r, Bd {E | E ∈ 𝓣 ∧ E.card = r ∧ v ∈ vars E} (r / 8)) (n : ℕ) :
    ∀ X : Finset V, X.card = n → ∀ v ∉ X,
      (3 / 2 : ℝ) * (good 𝓣 X).card ≤ (good 𝓣 (insert v X)).card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  -- growth between nested sets
  have grow : ∀ m, ∀ X : Finset V, X.card ≤ n → ∀ W ⊆ X, (X \ W).card = m →
      (3 / 2 : ℝ) ^ m * (good 𝓣 W).card ≤ (good 𝓣 X).card := by
    intro m
    induction m with
    | zero =>
      intro X hX W hW h0
      have : X = W := by
        apply Subset.antisymm _ hW
        rw [← sdiff_eq_empty_iff_subset]; exact card_eq_zero.1 h0
      subst this; simp
    | succ m ihm =>
      intro X hX W hW hm
      obtain ⟨v, hv⟩ : (X \ W).Nonempty := card_pos.1 (by omega)
      have hvX := (mem_sdiff.1 hv).1
      have hvW := (mem_sdiff.1 hv).2
      have hlt : (X.erase v).card < X.card := card_erase_lt_of_mem hvX
      have h1 := ihm (X.erase v) (by omega) W
        (fun w hw => mem_erase.2 ⟨by rintro rfl; exact hvW hw, hW hw⟩) (by
          have : (X.erase v) \ W = (X \ W).erase v := by ext; simp; tauto
          rw [this, card_erase_of_mem hv]; omega)
      have h2 := ih (X.erase v).card (by omega) (X.erase v) rfl v (notMem_erase _ _)
      rw [insert_erase hvX] at h2
      calc _ = (3 / 2 : ℝ) * ((3 / 2) ^ m * (good 𝓣 W).card) := by rw [pow_succ]; ring
        _ ≤ (3 / 2 : ℝ) * (good 𝓣 (X.erase v)).card := by gcongr
        _ ≤ _ := h2
  intro X hX v hv
  classical
  choose F hF1 hF2 using fun r => hT v r
  let F' : ℕ → Finset (Finset (V × ZMod 2)) := fun r =>
    (F r).filter fun E => E ∈ 𝓣 ∧ E.card = r ∧ v ∈ vars E ∧ vars E ⊆ insert v X ∧
      (vars E).card = E.card
  let Bad : Finset (V × ZMod 2) → Finset (Finset V) := fun E =>
    (insert v X).powerset.filter fun Z => Z.erase v ∈ good 𝓣 X ∧ Viol E Z
  have hbad : ∀ r, ∀ E ∈ F' r, ((Bad E).card : ℝ) ≤ (2 / 3) ^ (r - 1) * (good 𝓣 X).card := by
    intro r E hE
    obtain ⟨-, hE𝓣, hEr, hvE, hEX, hcard⟩ := mem_filter.1 hE
    have h1 : (Bad E).card ≤ (good 𝓣 (X \ vars E)).card := by
      apply card_le_card_of_injOn (fun Z => Z \ vars E)
      · intro Z hZ
        obtain ⟨hZX, hZg, hZv⟩ := mem_filter.1 hZ
        rw [mem_powerset] at hZX
        have hg := (mem_good.1 hZg).2
        rw [mem_coe, mem_good]
        refine ⟨?_, ?_⟩
        · intro w hw
          obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
          rcases mem_insert.1 (hZX hw1) with rfl | h
          · exact absurd hvE hw2
          · exact mem_sdiff.2 ⟨h, hw2⟩
        · intro E' hE' hsub hviol
          refine hg E' hE' (hsub.trans sdiff_subset) (hviol.congr ?_)
          intro w hw
          have hw' := (mem_sdiff.1 (hsub hw)).2
          have : w ≠ v := by rintro rfl; exact hw' hvE
          simp [hw', this]
      · intro Z hZ Z' hZ' hZZ
        have a1 := (mem_filter.1 hZ).2.2
        have a2 := (mem_filter.1 hZ').2.2
        ext w
        by_cases hw : w ∈ vars E
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
          have b1 := a1 p hp
          have b2 := a2 p hp
          rw [← b2] at b1
          unfold ind at b1
          by_cases c1 : p.1 ∈ Z <;> by_cases c2 : p.1 ∈ Z' <;> simp_all
        · have := Finset.ext_iff.1 hZZ w
          simpa [hw] using this
    have h2 := grow (r - 1) X hX.le (X \ vars E) sdiff_subset (by
      have e1 : X \ (X \ vars E) = (vars E).erase v := by
        ext w
        simp only [mem_sdiff, mem_erase]
        constructor
        · rintro ⟨hw, h⟩
          exact ⟨by rintro rfl; exact hv hw, by tauto⟩
        · rintro ⟨hw, h⟩
          have := mem_insert.1 (hEX h)
          tauto
      rw [e1, card_erase_of_mem hvE, hcard, hEr])
    have h3 : ((2 : ℝ) / 3) ^ (r - 1) * (3 / 2) ^ (r - 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc ((Bad E).card : ℝ) ≤ (good 𝓣 (X \ vars E)).card := by exact_mod_cast h1
      _ = (2 / 3) ^ (r - 1) * ((3 / 2) ^ (r - 1) * (good 𝓣 (X \ vars E)).card) := by
          rw [← mul_assoc, h3, one_mul]
      _ ≤ _ := by gcongr
  let U := (Ico 16 (X.card + 2)).biUnion fun r => (F' r).biUnion Bad
  have hU : (U.card : ℝ) ≤ 1 / 2 * (good 𝓣 X).card := by
    calc (U.card : ℝ) ≤ ∑ r ∈ Ico 16 (X.card + 2), (((F' r).biUnion Bad).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ r ∈ Ico 16 (X.card + 2), ((2 : ℝ) ^ (r / 8) * (2 / 3) ^ (r - 1)) * (good 𝓣 X).card := by
          apply sum_le_sum
          intro r _
          calc (((F' r).biUnion Bad).card : ℝ) ≤ ∑ E ∈ F' r, ((Bad E).card : ℝ) := by
                exact_mod_cast card_biUnion_le
            _ ≤ ∑ E ∈ F' r, (2 / 3 : ℝ) ^ (r - 1) * (good 𝓣 X).card := sum_le_sum (hbad r)
            _ = (F' r).card * ((2 / 3 : ℝ) ^ (r - 1) * (good 𝓣 X).card) := by simp
            _ ≤ 2 ^ (r / 8) * ((2 / 3 : ℝ) ^ (r - 1) * (good 𝓣 X).card) := by
                gcongr
                have := (card_filter_le (F r) (fun E => E ∈ 𝓣 ∧ E.card = r ∧ v ∈ vars E ∧
                  vars E ⊆ insert v X ∧ (vars E).card = E.card)).trans (hF2 r)
                exact_mod_cast this
            _ = _ := by ring
      _ ≤ _ := by rw [← sum_mul]; gcongr; exact tail_sum _
  have hcov : good 𝓣 X ∪ (good 𝓣 X).image (insert v) ⊆ good 𝓣 (insert v X) ∪ U := by
    have main : ∀ Z ⊆ insert v X, Z.erase v ∈ good 𝓣 X → Z ∈ good 𝓣 (insert v X) ∪ U := by
      intro Z hZ hZg
      by_cases hz : Z ∈ good 𝓣 (insert v X)
      · exact mem_union_left _ hz
      · apply mem_union_right
        rw [mem_good] at hz
        push Not at hz
        obtain ⟨E, hE, hEX, hEv⟩ := hz hZ
        have hvE : v ∈ vars E := by
          by_contra hvE
          have hsub : vars E ⊆ X := fun w hw => by
            rcases mem_insert.1 (hEX hw) with rfl | h
            · exact absurd hw hvE
            · exact h
          refine (mem_good.1 hZg).2 E hE hsub (hEv.congr fun w hw => ?_)
          have : w ≠ v := by rintro rfl; exact hvE hw
          simp [this]
        have hc := hEv.card_vars
        refine mem_biUnion.2 ⟨E.card, ?_, mem_biUnion.2 ⟨E, ?_, ?_⟩⟩
        · rw [mem_Ico]
          refine ⟨h16 E hE, ?_⟩
          have := card_le_card hEX
          rw [card_insert_of_notMem hv] at this
          omega
        · exact mem_filter.2 ⟨hF1 _ E ⟨hE, rfl, hvE⟩, hE, rfl, hvE, hEX, hc⟩
        · exact mem_filter.2 ⟨mem_powerset.2 hZ, hZg, hEv⟩
    intro Z hZ
    rcases mem_union.1 hZ with hZ | hZ
    · have hs := (mem_good.1 hZ).1
      refine main Z (hs.trans (subset_insert _ _)) ?_
      rwa [erase_eq_of_notMem fun h => hv (hs h)]
    · obtain ⟨Y, hY, rfl⟩ := mem_image.1 hZ
      have hs := (mem_good.1 hY).1
      refine main _ (insert_subset_insert _ hs) ?_
      rwa [erase_insert fun h => hv (hs h)]
  have hdisj : (good 𝓣 X ∪ (good 𝓣 X).image (insert v)).card = 2 * (good 𝓣 X).card := by
    rw [card_union_of_disjoint, card_image_of_injOn]
    · ring
    · intro Y hY Y' hY' h
      have h1 := (mem_good.1 hY).1
      have h2 := (mem_good.1 hY').1
      have := congrArg (fun Z => Z.erase v) h
      simpa [erase_insert fun h => hv (h1 h), erase_insert fun h => hv (h2 h)] using this
    · rw [disjoint_left]
      intro Z hZ hZ'
      obtain ⟨Y, hY, rfl⟩ := mem_image.1 hZ'
      exact hv ((mem_good.1 hZ).1 (mem_insert_self _ _))
  have h1 := (card_le_card hcov).trans (card_union_le _ _)
  rw [hdisj] at h1
  have h2 : (2 : ℝ) * (good 𝓣 X).card ≤ (good 𝓣 (insert v X)).card + U.card := by
    exact_mod_cast h1
  linarith

/-- A local lemma for prescriptions of two-colorings, by counting. -/
theorem avoid {𝓣 : Set (Finset (V × ZMod 2))} (h16 : ∀ E ∈ 𝓣, 16 ≤ E.card)
    (hT : ∀ v r, Bd {E | E ∈ 𝓣 ∧ E.card = r ∧ v ∈ vars E} (r / 8)) (X : Finset V) :
    ∃ ξ : V → ZMod 2, ∀ E ∈ 𝓣, vars E ⊆ X → ¬ ∀ p ∈ E, ξ p.1 = p.2 := by
  have h : ∀ X : Finset V, 0 < (good 𝓣 X).card := by
    intro X
    induction X using Finset.induction_on with
    | empty =>
      apply card_pos.2
      refine ⟨∅, mem_good.2 ⟨Subset.rfl, ?_⟩⟩
      intro E hE hs hv
      have := hv.card_vars
      have h0 : vars E = ∅ := subset_empty.1 hs
      have h2 := h16 E hE
      rw [h0, card_empty] at this
      omega
    | insert v X hv ih =>
      have := good_growth_of h16 hT X.card X rfl v hv
      have h' : (0 : ℝ) < (good 𝓣 X).card := by exact_mod_cast ih
      have : (0 : ℝ) < (good 𝓣 (insert v X)).card := by linarith
      exact_mod_cast this
  obtain ⟨Y, hY⟩ := card_pos.1 (h X)
  exact ⟨ind Y, (mem_good.1 hY).2⟩

end Avoid

/-! ### Counting sparse assignments -/

section Random

theorem count_restricted {κ : Type*} [Fintype κ] [DecidableEq κ] {N s : ℕ} (Φ : Finset κ)
    (S : κ → Finset (Fin N)) (hS : ∀ φ ∈ Φ, (S φ).card ≤ s) (B : Finset (κ → Fin N))
    (hB : ∀ x ∈ B, ∀ φ ∈ Φ, x φ ∈ S φ) :
    B.card * N ^ Φ.card ≤ s ^ Φ.card * N ^ Fintype.card κ := by
  have h1 : B ⊆ Fintype.piFinset fun φ => if φ ∈ Φ then S φ else Finset.univ := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro φ
    by_cases h : φ ∈ Φ
    · simpa [h] using hB x hx φ h
    · simp [h]
  have h2 : B.card ≤ s ^ Φ.card * N ^ (Finset.univ \ Φ).card := by
    refine (card_le_card h1).trans ?_
    rw [Fintype.card_piFinset, ← prod_sdiff (subset_univ Φ), mul_comm]
    apply Nat.mul_le_mul
    · apply prod_le_pow_card
      intro φ hφ; simpa [hφ] using hS φ hφ
    · apply prod_le_pow_card
      intro φ hφ; simp [(mem_sdiff.1 hφ).2]
  calc _ ≤ s ^ Φ.card * N ^ (Finset.univ \ Φ).card * N ^ Φ.card := Nat.mul_le_mul_right _ h2
    _ = s ^ Φ.card * N ^ ((Finset.univ \ Φ).card + Φ.card) := by rw [pow_add]; ring
    _ = _ := by rw [card_sdiff_add_card_eq_card (subset_univ Φ), card_univ]

theorem self_pow_le (T : ℕ) : T ^ T ≤ 3 ^ T * T.factorial := by
  have h1 : (T : ℝ) ^ T / T.factorial ≤ Real.exp T :=
    Real.pow_div_factorial_le_exp T (by positivity) T
  have h2 : Real.exp T ≤ 3 ^ T := by
    have : Real.exp T = (Real.exp 1) ^ T := by rw [← Real.exp_nat_mul]; simp
    rw [this]
    have := Real.exp_one_lt_d9
    gcongr
    linarith
  have h3 : (0 : ℝ) < T.factorial := by positivity
  rw [div_le_iff₀ h3] at h1
  have : (T : ℝ) ^ T ≤ 3 ^ T * T.factorial := h1.trans (by gcongr)
  exact_mod_cast this

theorem choose_bound {m T u ν : ℕ} (hT : 0 < T) (h : 3 * m * 2 ^ u ≤ T * 2 ^ ν) :
    m.choose T * 2 ^ (u * T) ≤ (2 ^ ν) ^ T := by
  have h1 : m.choose T * T.factorial ≤ m ^ T := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have h2 := self_pow_le T
  have h3 : m.choose T * T ^ T ≤ (3 * m) ^ T := by
    calc _ ≤ m.choose T * (3 ^ T * T.factorial) := by gcongr
      _ = 3 ^ T * (m.choose T * T.factorial) := by ring
      _ ≤ 3 ^ T * m ^ T := by gcongr
      _ = _ := by rw [mul_pow]
  have h4 : (m.choose T * 2 ^ (u * T)) * T ^ T ≤ (2 ^ ν) ^ T * T ^ T := by
    calc _ = (m.choose T * T ^ T) * (2 ^ u) ^ T := by rw [pow_mul]; ring
      _ ≤ (3 * m) ^ T * (2 ^ u) ^ T := by gcongr
      _ = (3 * m * 2 ^ u) ^ T := by rw [mul_pow (3 * m)]
      _ ≤ (T * 2 ^ ν) ^ T := by gcongr
      _ = _ := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

/-- Few assignments take the value zero at many points of a given set. -/
theorem count_many_zeros {κ : Type*} [Fintype κ] [DecidableEq κ] {m T u ν : ℕ} (Φ : Finset κ)
    (hΦ : Φ.card ≤ m) (hT : 0 < T) (h : 3 * m * 2 ^ u ≤ T * 2 ^ ν)
    (B : Finset (κ → Fin (2 ^ ν)))
    (hB : ∀ x ∈ B, T ≤ (Φ.filter fun φ => (x φ : ℕ) = 0).card) :
    B.card * 2 ^ (u * T) ≤ (2 ^ ν) ^ Fintype.card κ := by
  let B' : Finset κ → Finset (κ → Fin (2 ^ ν)) := fun Ψ => B.filter fun x => ∀ φ ∈ Ψ, (x φ : ℕ) = 0
  have h1 : B ⊆ (Φ.powersetCard T).biUnion B' := by
    intro x hx
    obtain ⟨Ψ, hΨ, hc⟩ := exists_subset_card_eq (hB x hx)
    refine mem_biUnion.2 ⟨Ψ, mem_powersetCard.2 ⟨hΨ.trans (filter_subset _ _), hc⟩, ?_⟩
    exact mem_filter.2 ⟨hx, fun φ hφ => (mem_filter.1 (hΨ hφ)).2⟩
  have h2 : ∀ Ψ ∈ Φ.powersetCard T, (B' Ψ).card * (2 ^ ν) ^ T ≤ (2 ^ ν) ^ Fintype.card κ := by
    intro Ψ hΨ
    have hc := (mem_powersetCard.1 hΨ).2
    have := count_restricted (N := 2 ^ ν) (s := 1) Ψ
      (fun _ => Finset.univ.filter fun ω => (ω : ℕ) = 0) (by
        intro φ _
        rw [card_le_one]
        intro a ha b hb
        simp only [mem_filter, mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)) (B' Ψ) (by
        intro x hx φ hφ
        simpa using (mem_filter.1 hx).2 φ hφ)
    rwa [hc, one_pow, one_mul] at this
  have h3 : B.card * (2 ^ ν) ^ T ≤ m.choose T * (2 ^ ν) ^ Fintype.card κ := by
    calc _ ≤ (∑ Ψ ∈ Φ.powersetCard T, (B' Ψ).card) * (2 ^ ν) ^ T := by
          gcongr; exact (card_le_card h1).trans card_biUnion_le
      _ ≤ ∑ Ψ ∈ Φ.powersetCard T, (2 ^ ν) ^ Fintype.card κ := by
          rw [sum_mul]; exact sum_le_sum h2
      _ = (Φ.card).choose T * (2 ^ ν) ^ Fintype.card κ := by simp [card_powersetCard]
      _ ≤ _ := by gcongr
  have h4 : (B.card * 2 ^ (u * T)) * (2 ^ ν) ^ T ≤ (2 ^ ν) ^ Fintype.card κ * (2 ^ ν) ^ T := by
    calc _ = (B.card * (2 ^ ν) ^ T) * 2 ^ (u * T) := by ring
      _ ≤ m.choose T * (2 ^ ν) ^ Fintype.card κ * 2 ^ (u * T) := by gcongr
      _ = (m.choose T * 2 ^ (u * T)) * (2 ^ ν) ^ Fintype.card κ := by ring
      _ ≤ (2 ^ ν) ^ T * (2 ^ ν) ^ Fintype.card κ := by gcongr; exact choose_bound hT h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

theorem two_mul_pred_pow {N : ℕ} (hN : 1 ≤ N) : 2 * (N - 1) ^ N ≤ N ^ N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : (M + 1) ^ (M + 1) = (M + 1) * (M + 1) ^ M := by rw [pow_succ]; ring
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h2 : M ^ M + M * M ^ (M - 1) ≤ (M + 1) ^ M := by
    have := add_pow (M : ℕ) 1 M
    rw [this]
    obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ]
    simp
    nlinarith [Nat.zero_le (∑ x ∈ range L, (L + 1) ^ x * (L + 1).choose x)]
  have h3 : M * M ^ (M - 1) = M ^ M := by
    obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ (L + 1) L]; ring
  rw [h3] at h2
  calc 2 * M ^ (M + 1) = M * (M ^ M + M ^ M) := by rw [pow_succ]; ring
    _ ≤ (M + 1) * (M + 1) ^ M := by gcongr; omega
    _ = _ := h1.symm

theorem card_pattern_le {N : ℕ} (hN : 2 ≤ N) (P : Prop) [Decidable P] :
    (Finset.univ.filter fun ω : Fin N => ((ω : ℕ) = 0 ↔ P)).card ≤ N - 1 := by
  have key : ∀ a : Fin N, ¬ ((a : ℕ) = 0 ↔ P) →
      (Finset.univ.filter fun ω : Fin N => ((ω : ℕ) = 0 ↔ P)).card ≤ N - 1 := by
    intro a ha
    have := card_lt_univ_of_notMem (s := Finset.univ.filter fun ω : Fin N => ((ω : ℕ) = 0 ↔ P))
      (x := a) (fun h => ha (mem_filter.1 h).2)
    rw [Fintype.card_fin] at this
    omega
  by_cases h : P
  · exact key ⟨1, by omega⟩ (by simp [h])
  · exact key ⟨0, by omega⟩ (by simp [h])

/-- Few assignments have a prescribed zero pattern on a large set. -/
theorem count_pattern {κ : Type*} [Fintype κ] [DecidableEq κ] {ν w : ℕ} (hν : 1 ≤ ν)
    (Φ : Finset κ) (hΦ : w * 2 ^ ν ≤ Φ.card) (τ : κ → Prop) (B : Finset (κ → Fin (2 ^ ν)))
    (hB : ∀ x ∈ B, ∀ φ ∈ Φ, ((x φ : ℕ) = 0 ↔ τ φ)) :
    B.card * 2 ^ w ≤ (2 ^ ν) ^ Fintype.card κ := by
  classical
  obtain ⟨Ψ, hΨ, hc⟩ := exists_subset_card_eq hΦ
  have hN : 2 ≤ 2 ^ ν := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hν
  have h1 := count_restricted (N := 2 ^ ν) (s := 2 ^ ν - 1) Ψ
    (fun φ => Finset.univ.filter fun ω => ((ω : ℕ) = 0 ↔ τ φ)) (by
      exact fun φ _ => card_pattern_le hN (τ φ)) B (by
      intro x hx φ hφ
      simpa using hB x hx φ (hΨ hφ))
  rw [hc] at h1
  have h2 : 2 ^ w * (2 ^ ν - 1) ^ (w * 2 ^ ν) ≤ (2 ^ ν) ^ (w * 2 ^ ν) := by
    have := Nat.pow_le_pow_left (two_mul_pred_pow (N := 2 ^ ν) (by omega)) w
    rw [mul_pow, ← pow_mul, ← pow_mul] at this
    rwa [mul_comm w (2 ^ ν)]
  have h3 : (B.card * 2 ^ w) * (2 ^ ν) ^ (w * 2 ^ ν) ≤
      (2 ^ ν) ^ Fintype.card κ * (2 ^ ν) ^ (w * 2 ^ ν) := by
    calc _ = (B.card * (2 ^ ν) ^ (w * 2 ^ ν)) * 2 ^ w := by ring
      _ ≤ (2 ^ ν - 1) ^ (w * 2 ^ ν) * (2 ^ ν) ^ Fintype.card κ * 2 ^ w := by gcongr
      _ = (2 ^ w * (2 ^ ν - 1) ^ (w * 2 ^ ν)) * (2 ^ ν) ^ Fintype.card κ := by ring
      _ ≤ (2 ^ ν) ^ (w * 2 ^ ν) * (2 ^ ν) ^ Fintype.card κ := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- A bound on every fiber gives a bound on a set in a product. -/
theorem count_fibers {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] (i : ι) (S : Finset (∀ i, Ω i)) (m : ℕ)
    (h : ∀ x : ∀ i, Ω i, (Finset.univ.filter fun ω => Function.update x i ω ∈ S).card * m ≤
      Fintype.card (Ω i)) :
    S.card * m ≤ Fintype.card (∀ i, Ω i) := by
  by_cases hne : Nonempty (Ω i)
  swap
  · have : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x _
      exact hne ⟨x i⟩
    simp [this]
  have h1 : S.card * Fintype.card (Ω i) ≤
      ∑ x : ∀ i, Ω i, (Finset.univ.filter fun ω => Function.update x i ω ∈ S).card := by
    rw [← card_univ, ← card_product, ← card_sigma]
    apply card_le_card_of_injOn (fun p => ⟨Function.update p.1 i p.2, p.1 i⟩)
    · rintro ⟨x, ω⟩ hp
      have hp := (mem_product.1 hp).1
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, true_and, mem_filter]
      simpa using hp
    · rintro ⟨x, ω⟩ _ ⟨x', ω'⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨h1, h2⟩ := h
      have h3 : ω = ω' := by simpa using congrFun h1 i
      have h4 : x = x' := by
        funext j
        by_cases hj : j = i
        · subst hj; exact h2
        · simpa [hj] using congrFun h1 j
      rw [h3, h4]
  have h2 : S.card * m * Fintype.card (Ω i) ≤ Fintype.card (∀ i, Ω i) * Fintype.card (Ω i) := by
    calc _ = S.card * Fintype.card (Ω i) * m := by ring
      _ ≤ (∑ x : ∀ i, Ω i, (Finset.univ.filter fun ω => Function.update x i ω ∈ S).card) * m := by
          gcongr
      _ ≤ ∑ _x : ∀ i, Ω i, Fintype.card (Ω i) := by
          rw [sum_mul]; exact sum_le_sum fun x _ => h x
      _ = _ := by simp
  exact Nat.le_of_mul_le_mul_right h2 Fintype.card_pos

theorem exists_avoiding {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (I : Finset ℕ)
    (B : ℕ → Finset Ω) (h : ∀ j ∈ I, (B j).card * 2 ^ (j + 2) ≤ Fintype.card Ω) :
    ∃ x : Ω, ∀ j ∈ I, x ∉ B j := by
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.univ : Finset Ω) ⊆ I.biUnion B := by
    intro x _
    obtain ⟨j, hj, hx⟩ := hcon x
    exact mem_biUnion.2 ⟨j, hj, hx⟩
  have h2 : (Fintype.card Ω : ℝ) ≤ ∑ j ∈ I, ((B j).card : ℝ) := by
    have := (card_le_card h1).trans card_biUnion_le
    rw [card_univ] at this
    exact_mod_cast this
  have h3 : ∑ j ∈ I, ((B j).card : ℝ) ≤ ∑ j ∈ I, (Fintype.card Ω : ℝ) / 4 * (1 / 2) ^ j := by
    apply sum_le_sum
    intro j hj
    have : ((B j).card : ℝ) * 2 ^ (j + 2) ≤ Fintype.card Ω := by exact_mod_cast h j hj
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [pow_add] at this
    linarith
  have h4 : ∑ j ∈ I, (1 / 2 : ℝ) ^ j ≤ 2 := by
    have := Summable.sum_le_tsum I (fun j _ => by positivity) summable_geometric_two
    rwa [tsum_geometric_two] at this
  rw [← mul_sum] at h3
  have h5 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  nlinarith

end Random

end Erdos187Cohen
