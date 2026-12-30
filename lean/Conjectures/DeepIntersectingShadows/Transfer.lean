import Conjectures.DeepIntersectingShadows.Part
import Conjectures.DeepIntersectingShadows.Cross

/-!
# The transfer lemma

The loss at a central stage is passed to the premium for the next central stage.
-/

open Finset

namespace DeepIntersectingShadows

variable {t i q : ℕ} {T : Finset (Finset ℕ)}

/-- The complement inside the coordinates below the last one. -/
def cp (q : ℕ) (X : Finset ℕ) : Finset ℕ := range (q + 2) \ X

lemma cp_cp {X : Finset ℕ} (h : X ⊆ range (q + 2)) : cp q (cp q X) = X := by
  rw [cp, cp, Finset.sdiff_sdiff_eq_self h]

lemma cp_subset (X : Finset ℕ) : cp q X ⊆ range (q + 2) := sdiff_subset

lemma mem_cp {X : Finset ℕ} {x : ℕ} : x ∈ cp q X ↔ x < q + 2 ∧ x ∉ X := by
  rw [cp, mem_sdiff, mem_range]

/-- Two central traces meet in fewer than `t` points when their complements are disjoint. -/
lemma lt_iff_disjoint (hq : q + 3 = t + 2 * i) {X Y : Finset ℕ} (hX : X ⊆ range (q + 2))
    (hY : Y ⊆ range (q + 2)) (hXc : #X + 1 = t + i) (hYc : #Y + 1 = t + i) :
    #(X ∩ Y) < t ↔ Disjoint (cp q X) (cp q Y) := by
  have h1 := card_union_add_card_inter X Y
  have h2 : Disjoint (cp q X) (cp q Y) ↔ range (q + 2) ⊆ X ∪ Y := by
    rw [disjoint_left]
    constructor
    · intro h x hx
      rw [mem_union]
      by_contra hc
      rw [not_or] at hc
      exact h (mem_sdiff.2 ⟨hx, hc.1⟩) (mem_sdiff.2 ⟨hx, hc.2⟩)
    · intro h x hx hx'
      rcases mem_union.1 (h (mem_sdiff.1 hx).1) with h' | h'
      · exact (mem_sdiff.1 hx).2 h'
      · exact (mem_sdiff.1 hx').2 h'
  rw [h2]
  constructor
  · intro h
    refine (eq_of_subset_of_card_le (union_subset hX hY) ?_).ge
    rw [card_range]; omega
  · intro h
    have := card_le_card h
    rw [card_range] at this; omega

lemma piv_card (hq : q + 3 = t + 2 * i) (hp : ∀ X ∈ piv (q + 2) T, 2 * #X + 1 = q + 2 + t)
    {X : Finset ℕ} (hX : X ∈ piv (q + 2) T) : #X + 1 = t + i := by
  have := hp X hX; omega

section

variable (hq : q + 3 = t + 2 * i) (hi : 2 ≤ i)
  (hT : Adm t (range (q + 2 + 1)) T) (hs : Shifted T)
  (hp : ∀ X ∈ piv (q + 2) T, 2 * #X + 1 = q + 2 + t)

/-- The change of the premium score under a partial edit. -/
lemma pr_part {A R : Finset (Finset ℕ)} (hA : A ⊆ piv (q + 2) T) (hR : R ⊆ piv (q + 2) T)
    (hd : Disjoint A R) (hp : ∀ X ∈ piv (q + 2) T, 2 * #X + 1 = q + 2 + t) {s : ℕ}
    (hs : 2 * s + 1 = q + 2 + t) (a k N : ℕ) (z : ℝ) :
    pr t a k N (q + 2) z (part (q + 2) T A R) = pr t a k N (q + 2) z T +
      #A * (wt a k N s - z) - #R * (wt a k N (s + 1) + z) := by
  have h1 : ∀ {T'}, piv (q + 2) T' ⊆ piv (q + 2) T → mid t (q + 2) T' = piv (q + 2) T' :=
    fun h => filter_eq_self.2 fun X hX => hp X (h hX)
  have h2 := piv_part hA hR
  have h3 : #(piv (q + 2) (part (q + 2) T A R)) + #A + #R = #(piv (q + 2) T) := by
    have e1 := card_sdiff_add_card_eq_card hA
    have e2 := card_sdiff_add_card_eq_card
      (subset_sdiff.2 ⟨hR, hd.symm⟩ : R ⊆ piv (q + 2) T \ A)
    rw [h2]; omega
  have h3' : (#(piv (q + 2) (part (q + 2) T A R)) : ℝ) + #A + #R = #(piv (q + 2) T) := by
    exact_mod_cast h3
  rw [pr, pr, h1 (by rw [h2]; exact sdiff_subset.trans sdiff_subset), h1 Subset.rfl, W_part hA hR,
    sum_congr rfl (g := fun _ => wt a k N s) fun X hX => by
      rw [show #X = s by have := hp X (hA hX); omega],
    sum_congr (s₁ := R) rfl (g := fun _ => wt a k N (s + 1)) fun X hX => by
      rw [show #X = s by have := hp X (hR hX); omega], sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← h3']
  push_cast
  ring

include hq hi hT hs hp

/-- The complements of the pivotal traces of an optimal family satisfy the assumptions of the
matching argument. -/
lemma cross_of_optimal (ht : 1 ≤ t) {a k N : ℕ} {z : ℝ}
    (hmax : ∀ T', Adm t (range (q + 2 + 1)) T' → Last (q + 2) T' →
      pr t a k N (q + 2) z T' ≤ pr t a k N (q + 2) z T)
    (hU : 0 < (wt a k N (t + i) : ℝ) + z)
    (hUV : (wt a k N (t + i) : ℝ) + z ≤ wt a k N (t + i - 1) - z) :
    Cross i (t - 1) q ((piv (q + 2) T).image (cp q)) := by
  have hc := fun {X} => piv_card (X := X) hq hp
  have hsub : ∀ {X}, X ∈ piv (q + 2) T → X ⊆ range (q + 2) := fun hX => (mem_piv.1 hX).1
  have hmem : ∀ {I}, I ⊆ range (q + 2) →
      (I ∈ (piv (q + 2) T).image (cp q) ↔ cp q I ∈ piv (q + 2) T) := fun {I} hI => by
    rw [mem_image]
    exact ⟨fun ⟨X, hX, h⟩ => by rw [← h, cp_cp (hsub hX)]; exact hX, fun h => ⟨_, h, cp_cp hI⟩⟩
  have hinj : Set.InjOn (cp q) (piv (q + 2) T : Set (Finset ℕ)) := fun X hX Y hY h => by
    rw [← cp_cp (hsub (mem_coe.1 hX)), h, cp_cp (hsub (mem_coe.1 hY))]
  refine ⟨hi, by omega, ?_, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨X, -, rfl⟩ := mem_image.1 hI
    exact cp_subset X
  · intro I hI
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hI
    rw [cp, card_sdiff_of_subset (hsub hX), card_range]
    have := hc hX; omega
  · -- the order constraint
    intro I hI x hxI y hy hxy hyI hn J hJ
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hI
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hJ
    rw [mem_cp] at hxI
    have hyX : y ∈ X := by
      by_contra h; exact hyI (mem_cp.2 ⟨hy, h⟩)
    have hr : sw x y (range (q + 2)) = range (q + 2) := sw_eq_self (by simp; omega)
    have e : sw x y (cp q X) = cp q (sw x y X) := by
      ext v
      have := Finset.ext_iff.1 hr v
      simp only [mem_sw, mem_cp, mem_range] at this ⊢
      rw [this]
    have hsX : sw x y X ⊆ range (q + 2) := sw_subset (by simp; omega) (by simp; omega) (hsub hX)
    have hmX := notMem_of_subset_range (hsub hX)
    have h1 : insert (q + 2) (sw x y X) ∈ T := by
      have := hs _ (mem_piv.1 hX).2.2 x y hxy (mem_insert_of_mem hyX)
        (by simp only [mem_insert, not_or]; exact ⟨by omega, hxI.2⟩)
      convert this using 1
      ext v
      by_cases hv1 : v = x
      · subst hv1; simp [left_mem_sw, hyX]
      by_cases hv2 : v = y
      · subst hv2
        have a1 : v ≠ q + 2 := by omega
        have a2 : x ≠ q + 2 := by omega
        simp only [right_mem_sw, mem_insert, a1, a2, false_or]
      simp [mem_sw_of_ne hv1 hv2]
    rw [e, hmem (cp_subset _), cp_cp hsX, mem_piv] at hn
    have h2 : sw x y X ∈ T := by
      by_contra h; exact hn ⟨hsX, h, h1⟩
    have h3 := hT.int _ h2 _ (mem_piv.1 hY).2.2
    rw [inter_insert_of_notMem (notMem_of_subset_range hsX)] at h3
    rw [e, ← lt_iff_disjoint hq hsX (hsub hY) (by rw [card_sw]; exact hc hX) (hc hY)]
    omega
  · -- the bound for neighbourhoods
    intro S hS hSi
    set A := (piv (q + 2) T).filter fun X => cp q X ∈ S with hA
    set R := (piv (q + 2) T).filter fun Y => ∃ X ∈ A, #(X ∩ Y) < t with hR
    have hAp : A ⊆ piv (q + 2) T := filter_subset _ _
    have hRp : R ⊆ piv (q + 2) T := filter_subset _ _
    have hd : Disjoint A R := disjoint_left.2 fun X hX hX' => by
      obtain ⟨h1, Y, h2, h3⟩ := mem_filter.1 hX'
      rw [lt_iff_disjoint hq (hsub (hAp h2)) (hsub h1) (hc (hAp h2)) (hc h1)] at h3
      exact hSi _ (mem_filter.1 h2).2 _ (mem_filter.1 hX).2 h3
    have hAS : #A = #S := by
      rw [← card_image_of_injOn (hinj.mono (coe_subset.2 hAp))]
      congr 1
      ext I
      rw [mem_image]
      constructor
      · rintro ⟨X, hX, rfl⟩; exact (mem_filter.1 hX).2
      · intro hI
        obtain ⟨X, hX, rfl⟩ := mem_image.1 (hS hI)
        exact ⟨X, mem_filter.2 ⟨hX, hI⟩, rfl⟩
    have hRS : #R = #(((piv (q + 2) T).image (cp q)).filter fun J => ∃ I ∈ S, Disjoint I J) := by
      rw [← card_image_of_injOn (hinj.mono (coe_subset.2 hRp))]
      congr 1
      ext J
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨Y, hY, rfl⟩
        obtain ⟨h1, X, h2, h3⟩ := mem_filter.1 hY
        rw [lt_iff_disjoint hq (hsub (hAp h2)) (hsub h1) (hc (hAp h2)) (hc h1)] at h3
        exact ⟨⟨Y, h1, rfl⟩, _, (mem_filter.1 h2).2, h3⟩
      · rintro ⟨⟨Y, hY, rfl⟩, I, hI, h3⟩
        obtain ⟨X, hX, rfl⟩ := mem_image.1 (hS hI)
        rw [← lt_iff_disjoint hq (hsub hX) (hsub hY) (hc hX) (hc hY)] at h3
        exact ⟨Y, mem_filter.2 ⟨hY, X, mem_filter.2 ⟨hX, hI⟩, h3⟩, rfl⟩
    have h1 := hmax _ (adm_part hT (hs.last _) hAp hRp (fun X hX Y hY hYR => by
      by_contra hlt
      exact hYR (mem_filter.2 ⟨hY, X, hX, not_le.1 hlt⟩)) hd) (last_part (hs.last _) hAp hRp)
    rw [pr_part hAp hRp hd hp (s := t + i - 1) (by omega), show t + i - 1 + 1 = t + i by omega] at h1
    rw [← hAS, ← hRS]
    by_contra hlt
    have h2 : (#R : ℝ) < #A := by exact_mod_cast not_le.1 hlt
    have h3 := mul_le_mul_of_nonneg_left hUV (by positivity : (0 : ℝ) ≤ #A)
    have h4 := mul_lt_mul_of_pos_right h2 hU
    linarith

end

/-- **The transfer lemma.** The coordinates are `0, …, q + 2`, the premium for a central trace is `z`,
and `U`, `V` are the cost of dropping a trace and the gain from making it present. -/
theorem transfer_aux {a k N : ℕ} {z v : ℝ} (ht : 1 ≤ t) (hi : 2 ≤ i) (hq : q + 3 = t + 2 * i)
    (hN : N + (q + 2) + t = 2 * a)
    (hU : 0 < (wt a k N (t + i) : ℝ) + z)
    (hUV : (wt a k N (t + i) : ℝ) + z ≤ wt a k N (t + i - 1) - z)
    (hσ : ((wt a k N (t + i - 1) : ℝ) - z) * i ≤ (wt a k N (t + i) + z) * (i + (t - 1 : ℕ)))
    (hv : ∀ T, Adm t (range (q + 1)) T → Shifted T → pr t a k (N + 2) q
      ((2 * i + (t - 1 : ℕ) - 1) * ((i + (t - 1 : ℕ)) * (wt a k N (t + i) + z) -
        i * (wt a k N (t + i - 1) - z)) / (i * (i + (t - 1 : ℕ)))) T ≤ v)
    {T₀ : Finset (Finset ℕ)} (h₀ : Adm t (range (q + 3)) T₀) (hs₀ : Shifted T₀) :
    pr t a k N (q + 2) z T₀ ≤ v := by
  obtain ⟨T, hT, hs, hge, hp, hmax⟩ := exists_good (a := a) (k := k) (N := N) z ht hN h₀ hs₀
  refine hge.trans ?_
  have hcr := cross_of_optimal hq hi hT hs hp ht hmax hU hUV
  have hc := fun {X} => piv_card (X := X) hq hp
  have hsub : ∀ {X}, X ∈ piv (q + 2) T → X ⊆ range (q + 2) := fun hX => (mem_piv.1 hX).1
  set D := (piv (q + 2) T).image (cp q) with hD
  have hinj : Set.InjOn (cp q) (piv (q + 2) T : Set (Finset ℕ)) := fun X hX Y hY h => by
    rw [← cp_cp (hsub (mem_coe.1 hX)), h, cp_cp (hsub (mem_coe.1 hY))]
  have hloss := hcr.loss hU hUV hσ
  set ρ : ℝ := (2 * i + (t - 1 : ℕ) - 1) * ((i + (t - 1 : ℕ)) * (wt a k N (t + i) + z) -
        i * (wt a k N (t + i - 1) - z)) / (i * (i + (t - 1 : ℕ))) with hρ
  have hρ0 : 0 ≤ ρ := by
    have h1 : (2 : ℝ) ≤ i := by exact_mod_cast hi
    have h2 : (0 : ℝ) ≤ (t - 1 : ℕ) := by positivity
    rw [hρ]
    refine div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  -- the central edit at the point `q + 1`
  set c : Finset ℕ → Bool := fun X => decide (q + 1 ∉ X) with hcd
  set T' := edit (q + 2) T c with hT'
  have hT'a : Adm t (range (q + 1 + 1)) T' := adm_edit hT (hs.last _) fun X hX Y hY hcX hcY => by
    by_contra hlt
    have h1 := (conflict hT (hs.last _) hX hY (not_le.1 hlt)).1
    have h2 : q + 1 ∈ X ∪ Y := by rw [h1]; simp
    simp only [hcd, decide_eq_true_eq] at hcX hcY
    exact (mem_union.1 h2).elim hcX hcY
  have hmemT' : ∀ {X}, X ∈ T' ↔ (X ∈ T ∧ q + 2 ∉ X) ∨ (X ∈ piv (q + 2) T ∧ q + 1 ∉ X) := by
    intro X
    rw [hT', edit, mem_union, mem_low, mem_filter]
    simp [hcd]
  have hW' : pr t a k N (q + 2) z T = W a k (N + 1) T' +
      ((wt a k N (t + i) + z) * #(D.filter fun I => q + 1 ∉ I) -
        (wt a k N (t + i - 1) - z) * #(D.filter fun I => q + 1 ∈ I)) := by
    have h1 : mid t (q + 2) T = piv (q + 2) T := filter_eq_self.2 hp
    have h2 : ∀ (P : Finset ℕ → Prop) [DecidablePred P], #(D.filter P) =
        #((piv (q + 2) T).filter fun X => P (cp q X)) := fun P _ => by
      rw [hD, filter_image, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
    have h3 := card_filter_add_card_filter_not (s := piv (q + 2) T) fun X => q + 1 ∉ cp q X
    have h4 := h2 fun I => q + 1 ∉ I
    have h5 := h2 fun I => q + 1 ∈ I
    simp only [not_not] at h3
    rw [← h4, ← h5] at h3
    have h6 : ∑ X ∈ piv (q + 2) T, gam a k N #X (c X) =
        #(D.filter fun I => q + 1 ∈ I) * wt a k N (t + i - 1) -
          #(D.filter fun I => q + 1 ∉ I) * wt a k N (t + i) := by
      rw [← sum_filter_add_sum_filter_not _ (fun X => q + 1 ∈ cp q X), h4, h5, ← nsmul_eq_mul,
        ← nsmul_eq_mul, ← sum_const, ← sum_const, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      · refine sum_congr rfl fun X hX => ?_
        obtain ⟨h7, h8⟩ := mem_filter.1 hX
        have := hc h7
        rw [show c X = true by simpa [hcd] using (mem_cp.1 h8).2, gam, ite_eq_left rfl]
        congr 1; omega
      · refine sum_congr rfl fun X hX => ?_
        obtain ⟨h7, h8⟩ := mem_filter.1 hX
        have := hc h7
        have h9 : q + 1 ∈ X := by
          by_contra h; exact h8 (mem_cp.2 ⟨by omega, h⟩)
        rw [show c X = false by simpa [hcd] using h9, gam, ite_eq_right (by simp)]
        congr 2
    have h7 := W_edit (a := a) (k := k) (N := N) hT c
    rw [h6] at h7
    have h7' : (W a k (N + 1) T' : ℝ) = W a k N T + (#(D.filter fun I => q + 1 ∈ I) *
        wt a k N (t + i - 1) - #(D.filter fun I => q + 1 ∉ I) * wt a k N (t + i)) := by
      exact_mod_cast h7
    have h3' : (#(D.filter fun I => q + 1 ∉ I) : ℝ) + #(D.filter fun I => q + 1 ∈ I) =
      #(piv (q + 2) T) := by exact_mod_cast h3
    rw [pr, h1, h7', ← h3']
    ring
  have hl' : Last (q + 1) T' := by
    intro X hX hpX y hy hyX
    rw [hmemT'] at hX ⊢
    have h1 : X ∈ T ∧ q + 2 ∉ X := hX.resolve_right fun h => h.2 hpX
    exact Or.inl ⟨hs X h1.1 y (q + 1) hy hpX hyX, by
      rw [mem_sw_of_ne (by omega) (by omega)]; exact h1.2⟩
  -- the elimination of `q + 1`
  obtain ⟨c', -, hc2, hT''a, hgain⟩ := exists_edit (a := a) (k := k) (N := N + 1) ht hT'a hl'
    (fun _ _ => 0) (fun s hs d d' => by
      simp only [sub_zero]
      exact_mod_cast pair_wt (by omega) hs d d') (fun _ => false) (by simp)
  set T'' := edit (q + 1) T' c' with hT''
  have hW'' : (W a k (N + 1) T' : ℝ) ≤ W a k (N + 2) T'' := by
    have h1 := W_edit (a := a) (k := k) (N := N + 1) hT'a c'
    rw [filter_eq_self.2 fun X _ => by omega] at hgain
    simp only [sub_zero] at hgain
    have h2 : (0 : ℤ) ≤ ∑ X ∈ piv (q + 1) T', gam a k (N + 1) #X (c' X) := by exact_mod_cast hgain
    exact_mod_cast (by rw [h1]; linarith : W a k (N + 1) T' ≤ W a k (N + 1 + 1) T'')
  have hpT : ∀ {X}, X ∈ T' → q + 1 ∈ X → X ∈ T := fun hX h => by
    rw [hmemT'] at hX; exact (hX.resolve_right fun h' => h'.2 h).1
  have hl'' : Last q T'' := by
    intro X hX hqX y hy hyX
    have hpX : q + 1 ∉ X := notMem_of_subset_range (hT''a.sub _ hX)
    have hpX' : q + 1 ∉ sw y q X := by rwa [mem_sw_of_ne (by omega) (by omega)]
    rw [hT'', edit, mem_union, mem_low, mem_filter] at hX ⊢
    -- the insertion of a larger point commutes with the shift
    have hins : ∀ w, q < w → insert w (sw y q X) = sw y q (insert w X) := fun w hw => by
      ext v
      by_cases hv1 : v = y
      · subst hv1; simp [left_mem_sw, hqX]
      by_cases hv2 : v = q
      · subst hv2
        have a1 : v ≠ w := by omega
        have a2 : y ≠ w := by omega
        simp only [right_mem_sw, mem_insert, a1, a2, false_or]
      simp [mem_sw_of_ne hv1 hv2]
    have hsub' : sw y q X ⊆ range (q + 1) := by
      have h1 : X ⊆ range (q + 1) := hT''a.sub _ (by
        rw [hT'', edit, mem_union, mem_low, mem_filter]; exact hX)
      exact sw_subset (by simp; omega) (by simp) h1
    rcases hX with hX | hX
    · left
      refine ⟨?_, hpX'⟩
      rw [hmemT'] at hX ⊢
      rcases hX.1 with h1 | h1
      · exact Or.inl ⟨hs X h1.1 y q hy hqX hyX, by
          rw [mem_sw_of_ne (by omega) (by omega)]; exact h1.2⟩
      · have h2 := (mem_piv.1 h1.1).2.2
        have h3 := hs _ h2 y q hy (mem_insert_of_mem hqX)
          (by simp only [mem_insert, not_or]; exact ⟨by omega, hyX⟩)
        rw [← hins _ (by omega)] at h3
        have h4 : q + 2 ∉ sw y q X := by
          rw [mem_sw_of_ne (by omega) (by omega)]; exact notMem_of_subset_range (hsub h1.1)
        by_cases h5 : sw y q X ∈ T
        · exact Or.inl ⟨h5, h4⟩
        · exact Or.inr ⟨mem_piv.2 ⟨hsub'.trans (range_mono (by omega)), h5, h3⟩, hpX'⟩
    · obtain ⟨h1, h2, h3⟩ := mem_piv.1 hX.1
      have h5 := hpT h3 (mem_insert_self _ _)
      have h6 := hs _ h5 y q hy (mem_insert_of_mem hqX)
        (by simp only [mem_insert, not_or]; exact ⟨by omega, hyX⟩)
      rw [← hins _ (by omega)] at h6
      have h7 : insert (q + 1) (sw y q X) ∈ T' := by
        rw [hmemT']
        refine Or.inl ⟨h6, ?_⟩
        rw [mem_insert, not_or]
        exact ⟨by omega, fun h => by have := mem_range.1 (hsub' h); omega⟩
      by_cases h8 : sw y q X ∈ T'
      · exact Or.inl ⟨h8, hpX'⟩
      · refine Or.inr ⟨mem_piv.2 ⟨hsub', h8, h7⟩, ?_⟩
        rw [← hc2 X (sw y q X) (card_sw _ _ _).symm (by omega)]
        exact hX.2
  -- the class that contains `q + 1` but not `q` stays pivotal
  have hB : #(cls q D True False) ≤ #(mid t q T'') := by
    refine card_le_card_of_injOn (fun J => (cp q J).erase q) (fun J hJ => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := mem_cls.1 (mem_coe.1 hJ)
      simp only [iff_true, iff_false] at h2 h3
      obtain ⟨X, hX, rfl⟩ := mem_image.1 h1
      simp only
      rw [cp_cp (hsub hX)]
      have hpX : q + 1 ∉ X := (mem_cp.1 h2).2
      have hqX : q ∈ X := by
        by_contra h; exact h3 (mem_cp.2 ⟨by omega, h⟩)
      have hXT' : X ∈ T' := hmemT'.2 (Or.inr ⟨hX, hpX⟩)
      have hXc := hc hX
      have hec := card_erase_of_mem hqX
      have hnT : X ∉ T := (mem_piv.1 hX).2.1
      have hsZ : X.erase q ⊆ range q := by
        intro x hx
        rw [mem_erase] at hx
        have h4 := mem_range.1 (hsub hX hx.2)
        have h5 : x ≠ q + 1 := fun h => hpX (h ▸ hx.2)
        have := hx.1
        rw [mem_range]; omega
      refine mem_coe.2 (mem_mid.2 ⟨mem_piv.2 ⟨hsZ, fun h => ?_, ?_⟩, by omega⟩)
      · rw [hT'', edit, mem_union, mem_low, mem_filter] at h
        rcases h with h | h
        · rcases hmemT'.1 h.1 with h4 | h4
          · exact hnT (hT.up _ h4.1 _ (erase_subset _ _) ((hsub hX).trans (range_mono (by omega))))
          · have := hc h4.1; omega
        · have h4 := hpT (mem_piv.1 h.1).2.2 (mem_insert_self _ _)
          have h5 := hs _ h4 q (q + 1) (by omega) (mem_insert_self _ _) (by simp)
          rw [sw_eq_insert (mem_insert_self _ _) (by simp), erase_insert (by simp [hpX]),
            insert_erase hqX] at h5
          exact hnT h5
      · rw [insert_erase hqX, hT'', edit, mem_union, mem_low]
        exact Or.inl ⟨hXT', hpX⟩
    · intro J hJ J' hJ' h
      obtain ⟨h1, -, h2⟩ := mem_cls.1 (mem_coe.1 hJ)
      obtain ⟨h1', -, h2'⟩ := mem_cls.1 (mem_coe.1 hJ')
      simp only [iff_false] at h2 h2'
      have h3 : q ∈ cp q J := mem_cp.2 ⟨by omega, h2⟩
      have h3' : q ∈ cp q J' := mem_cp.2 ⟨by omega, h2'⟩
      simp only at h
      rw [← cp_cp (hcr.sub _ h1), ← insert_erase h3, h, insert_erase h3', cp_cp (hcr.sub _ h1')]
  have hB' : ρ * #(cls q D True False) ≤ ρ * #(mid t q T'') :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hB) hρ0
  have hfin := pr_le_of_shifted hv hT''a hl''
  rw [pr] at hfin
  rw [hW']
  linarith

end DeepIntersectingShadows
