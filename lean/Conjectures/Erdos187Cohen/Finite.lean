import Conjectures.Erdos187Cohen.Pert

/-!
# A coloring of a finite interval
-/

namespace Erdos187Cohen

open Finset

/-- The full label. -/
noncomputable def Wf (J : ℕ) (n : ℤ) : ℕ → Lab := WI (lvls J) n

/-- The indices of the coarse levels are constant on the progression. -/
def Tail (i : ℕ) (a d : ℤ) : Prop := ∀ t : ℕ, t < 2 ^ (40 * i) →
  (a + (t : ℤ) * d) / ((2 ^ al (i + 2) : ℕ) : ℤ) = a / ((2 ^ al (i + 2) : ℕ) : ℤ)

/-- A return of the active labels after `g` steps. -/
def Ret (i J : ℕ) (a d : ℤ) (g : ℕ) : Prop := ∃ t₀ : ℕ, t₀ + g < 2 ^ (40 * i) ∧
  WI (act i J) (a + ((t₀ + g : ℕ) : ℤ) * d) = WI (act i J) (a + (t₀ : ℤ) * d)

theorem coarse {i j : ℕ} (h : i + 3 ≤ j) {n n' : ℤ}
    (hn : n / ((2 ^ al (i + 2) : ℕ) : ℤ) = n' / ((2 ^ al (i + 2) : ℕ) : ℤ)) :
    n / (lv j).B = n' / (lv j).B := by
  obtain ⟨m, hm⟩ := B_dvd h
  rw [hm]; push_cast at hn ⊢
  rw [← Int.ediv_ediv_of_nonneg (by positivity), ← Int.ediv_ediv_of_nonneg (by positivity), hn]

theorem tail_eq {i J : ℕ} {a d : ℤ} (h : Tail i a d) {s t : ℕ} (hs : s < 2 ^ (40 * i))
    (ht : t < 2 ^ (40 * i)) {j : ℕ} (hj : j ∉ act i J) :
    Wf J (a + (s : ℤ) * d) j = Wf J (a + (t : ℤ) * d) j := by
  unfold Wf WI
  split_ifs with hl
  · have : i + 3 ≤ j := by
      by_contra hc
      exact hj (mem_act.2 ⟨mem_lvls.1 hl, by omega⟩)
    exact (lv j).lab_congr (coarse this ((h s hs).trans (h t ht).symm))
  · rfl

theorem act_sub {i J j : ℕ} (h : j ∈ act i J) : j ∈ lvls J := mem_lvls.2 (mem_act.1 h).1

theorem act_of_full {i J : ℕ} {n n' : ℤ} (h : Wf J n = Wf J n') :
    WI (act i J) n = WI (act i J) n' := by
  funext j
  have := congrFun h j
  unfold Wf WI at this
  unfold WI
  split_ifs with hj
  · simpa only [act_sub hj, ite_true] using this
  · rfl

theorem anchor_ret {i : ℕ} (J : ℕ) (hi : 1000 ≤ i) (v : ℕ → Lab) :
    Bd {u : Fin (2 ^ (40 * i)) → ℕ → Lab | ∃ a d : ℤ, Tail i a d ∧ (∃ g, 0 < g ∧ Ret i J a d g) ∧
      (∃ s : Fin (2 ^ (40 * i)), Wf J (a + ((s : ℕ) : ℤ) * d) = v) ∧
      u = fun t : Fin (2 ^ (40 * i)) => Wf J (a + ((t : ℕ) : ℤ) * d)}
      (2 ^ (6 * i + 23) + 40 * i) := by
  have h1 : Bd (Set.univ : Set (Fin (2 ^ (40 * i)))) (40 * i) := Bd.univ_of_card (by simp) _
  refine ((relAll_bd J hi).prod h1).code
    (fun p t j => if j ∈ act i J then (lv j).dec (v j) (p.1 p.2 j) (p.1 t j) else v j) ?_
  rintro u ⟨a, d, hT, ⟨g, hg, t₀, h2, h3⟩, ⟨s, hs⟩, rfl⟩
  refine ⟨((fun (t : Fin (2 ^ (40 * i))) j =>
    if j ∈ act i J then (lv j).rel a (a + ((t : ℕ) : ℤ) * d) else 0), s), ⟨⟨a, d, t₀, g, hg, h2, h3, rfl⟩, Set.mem_univ _⟩, ?_⟩
  funext t j
  by_cases hj : j ∈ act i J
  · simp only [hj, ite_true, ← hs]
    simp only [Wf, WI, act_sub hj, ite_true]
    exact (lv j).lab_eq_dec a _ _
  · simp only [hj, ite_false]
    rw [← hs]
    exact tail_eq hT t.2 s.2 hj

theorem anchor_all {i : ℕ} (J : ℕ) (hi : 1000 ≤ i) (v : ℕ → Lab) :
    Bd {u : Fin (2 ^ (40 * i)) → ℕ → Lab | ∃ a d : ℤ, Tail i a d ∧
      (∃ s : Fin (2 ^ (40 * i)), Wf J (a + ((s : ℕ) : ℤ) * d) = v) ∧
      u = fun t : Fin (2 ^ (40 * i)) => Wf J (a + ((t : ℕ) : ℤ) * d)}
      (2 ^ (40 * i - 12)) := by
  have hact : ∀ j ∈ act i J, 1000 ≤ j ∧ j ≤ i + 2 :=
    fun j hj => ⟨(mem_act.1 hj).1.1, (mem_act.1 hj).2⟩
  have hpi := Bd.pi (act i J) _ (fun j => 3 * 2 ^ (40 * j - 97) + 2 ^ (26 * i)) (fun _ => 0)
    (fun j hj => lab_cost hi (hact j hj).1 (hact j hj).2)
  refine (hpi.code (fun w t j => if j ∈ act i J then w j t else v j) ?_).mono (fun _ h => h) ?_
  · rintro u ⟨a, d, hT, ⟨s, hs⟩, rfl⟩
    refine ⟨fun j => if j ∈ act i J then fun t : Fin (2 ^ (40 * i)) =>
      (lv j).lab (a + ((t : ℕ) : ℤ) * d) else 0,
      ⟨fun j hj => ⟨a, d, by simp only [hj, ite_true]⟩, fun j hj => by simp only [hj, ite_false]⟩, ?_⟩
    funext t j
    by_cases hj : j ∈ act i J
    · simp only [hj, ite_true]
      simp only [Wf, WI, act_sub hj, ite_true]
    · simp only [hj, ite_false]
      rw [← hs]
      exact tail_eq hT t.2 s.2 hj
  · rw [sum_add_distrib, ← mul_sum]
    have g1 := geom_levels (i := i + 2) (e := 97) (by norm_num) (act i J) hact
    have g2 := sum_levels (act i J) (fun j hj => (hact j hj).2) (fun _ => 2 ^ (26 * i))
      (fun _ _ => le_rfl)
    have g3 : 3 * 2 ^ (40 * (i + 2) - 97 + 1) ≤ 2 ^ (40 * i - 13) := by
      calc _ ≤ 2 ^ 2 * 2 ^ (40 * (i + 2) - 97 + 1) := by gcongr; norm_num
        _ = 2 ^ (2 + (40 * (i + 2) - 97 + 1)) := by rw [← pow_add]
        _ ≤ _ := pow_mono (by omega)
    have g4 : 2 ^ (26 * i + i + 2) ≤ 2 ^ (40 * i - 13) := pow_mono (by omega)
    have g5 : 2 ^ (40 * i - 12) = 2 ^ (40 * i - 13) + 2 ^ (40 * i - 13) := by
      rw [← two_mul, ← pow_succ']; exact pe (by omega)
    rw [g5]
    exact Nat.add_le_add ((Nat.mul_le_mul_left _ g1).trans g3) (g2.trans g4)

open Classical in
/-- Tests from progressions with a short return and many labels. -/
def TA (J : ℕ) (b : ℕ → Key → ZMod 2) (i : ℕ) (E : Finset ((ℕ → Lab) × ZMod 2)) : Prop :=
  1000 ≤ i ∧ 2 ^ (38 * i - 8) < E.card ∧ ∃ a d : ℤ, Tail i a d ∧
    (∃ g, 0 < g ∧ g ≤ 2 ^ (16 * i) ∧ Ret i J a d g) ∧ ∃ c : ZMod 2,
    E = Finset.univ.image fun t : Fin (2 ^ (40 * i)) =>
      (Wf J (a + ((t : ℕ) : ℤ) * d), c - pert b (act i J) (a + ((t : ℕ) : ℤ) * d))

open Classical in
/-- Tests from blocks without returns. -/
def TB (J : ℕ) (b : ℕ → Key → ZMod 2) (P : ℕ → ∀ h : ℕ, Set (Fin h → ZMod 2)) (i : ℕ)
    (E : Finset ((ℕ → Lab) × ZMod 2)) : Prop :=
  1000 ≤ i ∧ 2 ^ (16 * i) ≤ E.card ∧ E.card ≤ 2 ^ (40 * i) ∧ ∃ a d : ℤ, Tail i a d ∧
    (E.card = 2 ^ (40 * i) ∨ Ret i J a d E.card) ∧
    ∃ t₁, t₁ + E.card ≤ 2 ^ (40 * i) ∧ (fun t : Fin E.card =>
      pert b (act i J) (a + ((t₁ + (t : ℕ) : ℕ) : ℤ) * d)) ∈ P i E.card ∧ ∃ c : ZMod 2,
    E = Finset.univ.image fun t : Fin E.card =>
      (Wf J (a + ((t₁ + (t : ℕ) : ℕ) : ℤ) * d),
        c - pert b (act i J) (a + ((t₁ + (t : ℕ) : ℕ) : ℤ) * d))

theorem bd_empty {α : Type*} {S : Set α} (h : ∀ x, x ∉ S) (e : ℕ) : Bd S e :=
  ⟨∅, fun x hx => absurd hx (h x), by simp⟩

theorem TA_bd (J : ℕ) (b : ℕ → Key → ZMod 2) (i r : ℕ) (v : ℕ → Lab) :
    Bd {E | TA J b i E ∧ E.card = r ∧ ∃ p ∈ E, p.1 = v} (r / 32) := by
  classical
  by_cases hi : 1000 ≤ i ∧ 2 ^ (38 * i - 8) < r
  swap
  · refine bd_empty ?_ _
    rintro E ⟨h1, h2, -⟩
    exact hi ⟨h1.1, h2 ▸ h1.2.1⟩
  obtain ⟨hi, hr⟩ := hi
  have hc : Bd (Set.univ : Set (ZMod 2)) 1 := Bd.univ_of_card (by simp [ZMod.card]) _
  refine ((((anchor_ret J hi v).prod (keyAll_bd J hi)).prod hc).code (fun p =>
    Finset.univ.image fun t : Fin (2 ^ (40 * i)) =>
      (p.1.1 t, p.2 - ∑ j ∈ act i J, b j (p.1.2 j t))) ?_).mono (fun _ h => h) ?_
  · rintro E ⟨⟨-, -, a, d, hT, ⟨g, hg, hg', t₀, h1, h2⟩, c, hE⟩, -, p, hp, hpv⟩
    refine ⟨((fun t : Fin (2 ^ (40 * i)) => Wf J (a + ((t : ℕ) : ℤ) * d),
      fun j (t : Fin (2 ^ (40 * i))) =>
        if j ∈ act i J then (lv j).key (a + ((t : ℕ) : ℤ) * d) else 0), c),
      ⟨⟨⟨a, d, hT, ⟨g, hg, t₀, h1, h2⟩, ?_, rfl⟩, ⟨a, d, short_active hg hg' h1 h2, rfl⟩⟩,
      Set.mem_univ _⟩, ?_⟩
    · rw [hE] at hp
      obtain ⟨s, -, rfl⟩ := mem_image.1 hp
      exact ⟨s, hpv⟩
    · rw [hE]
      refine image_congr fun t _ => ?_
      refine Prod.ext rfl ?_
      refine congrArg (fun x => c - x) ?_
      unfold pert
      refine sum_congr rfl fun j hj => ?_
      simp only [hj, ite_true]
  · have e1 : 2 ^ (38 * i - 8) = 2 ^ 8 * 2 ^ (38 * i - 16) := by
      rw [← pow_add]; exact pe (by omega)
    have e2 : 2 ^ (6 * i + 23) ≤ 2 ^ (38 * i - 16) := pow_mono (by omega)
    have e3 : 2 ^ (38 * i - 77) ≤ 2 ^ (38 * i - 16) := pow_mono (by omega)
    have e4 := lin_small (c := 41) hi (by norm_num)
    have e5 : 2 ^ (2 * i) ≤ 2 ^ (38 * i - 16) := pow_mono (by omega)
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    rw [e1] at hr
    generalize 2 ^ (38 * i - 16) = X at *
    omega

theorem TB_bd (J : ℕ) (b : ℕ → Key → ZMod 2) (P : ℕ → ∀ h : ℕ, Set (Fin h → ZMod 2))
    (hP : ∀ i h, 1000 ≤ i → 2 ^ (16 * i) ≤ h → h ≤ 2 ^ (40 * i) → Bd (P i h) (h / 2 ^ 7))
    (i r : ℕ) (v : ℕ → Lab) :
    Bd {E | TB J b P i E ∧ E.card = r ∧ ∃ p ∈ E, p.1 = v} (r / 32) := by
  classical
  by_cases hi : 1000 ≤ i ∧ 2 ^ (16 * i) ≤ r ∧ r ≤ 2 ^ (40 * i)
  swap
  · refine bd_empty ?_ _
    rintro E ⟨h1, h2, -⟩
    exact hi ⟨h1.1, h2 ▸ h1.2.1, h2 ▸ h1.2.2.1⟩
  obtain ⟨hi, hr1, hr2⟩ := hi
  have hrpos : 0 < r := lt_of_lt_of_le (Nat.two_pow_pos _) hr1
  have hc : Bd (Set.univ : Set (ZMod 2)) 1 := Bd.univ_of_card (by simp [ZMod.card]) _
  have hs : Bd (Set.univ : Set (Fin (2 ^ (40 * i)))) (40 * i) := Bd.univ_of_card (by simp) _
  have e1 : 2 ^ (16 * i) = 2 ^ 20 * 2 ^ (16 * i - 20) := by
    rw [← pow_add]; exact pe (by omega)
  have e4 := lin_small (c := 41) hi (by norm_num)
  have e5 : 2 ^ (2 * i) ≤ 2 ^ (16 * i - 20) := pow_mono (by omega)
  have hu : Bd {u : Fin (2 ^ (40 * i)) → ℕ → Lab | ∃ a d : ℤ, Tail i a d ∧
      (r = 2 ^ (40 * i) ∨ Ret i J a d r) ∧
      (∃ s : Fin (2 ^ (40 * i)), Wf J (a + ((s : ℕ) : ℤ) * d) = v) ∧
      u = fun t : Fin (2 ^ (40 * i)) => Wf J (a + ((t : ℕ) : ℤ) * d)} (r / 2 ^ 12) := by
    by_cases hrk : r = 2 ^ (40 * i)
    · refine (anchor_all J hi v).mono ?_ ?_
      · rintro u ⟨a, d, h1, -, h2, h3⟩; exact ⟨a, d, h1, h2, h3⟩
      · rw [hrk, Nat.pow_div (by omega) (by norm_num)]
    · refine (anchor_ret J hi v).mono ?_ ?_
      · rintro u ⟨a, d, h1, h4, h2, h3⟩
        exact ⟨a, d, h1, ⟨r, hrpos, h4.resolve_left hrk⟩, h2, h3⟩
      · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
        refine le_trans ?_ hr1
        have e2 : 2 ^ (6 * i + 23) ≤ 2 ^ (16 * i - 20) := pow_mono (by omega)
        rw [e1]
        generalize 2 ^ (16 * i - 20) = X at *
        norm_num
        omega
  refine ((((hu.prod hs).prod (hP i r hi hr1 hr2)).prod hc).code (fun p =>
    Finset.univ.image fun t : Fin r =>
      (p.1.1.1 ⟨((p.1.1.2 : ℕ) + t) % 2 ^ (40 * i), Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
        p.2 - p.1.2 t)) ?_).mono (fun _ h => h) ?_
  · rintro E ⟨⟨-, -, -, a, d, hT, h1, t₁, h2, h3, c, hE⟩, hEr, p, hp, hpv⟩
    subst hEr
    refine ⟨(((fun t : Fin (2 ^ (40 * i)) => Wf J (a + ((t : ℕ) : ℤ) * d), ⟨t₁, by omega⟩),
      fun t : Fin E.card => pert b (act i J) (a + ((t₁ + (t : ℕ) : ℕ) : ℤ) * d)), c),
      ⟨⟨⟨⟨a, d, hT, h1, ?_, rfl⟩, Set.mem_univ _⟩, h3⟩, Set.mem_univ _⟩, ?_⟩
    · have hp' := hp
      rw [hE] at hp'
      obtain ⟨s, -, hs⟩ := mem_image.1 hp'
      exact ⟨⟨t₁ + s, by omega⟩, by rw [← hpv, ← hs]⟩
    · refine hE.trans (image_congr fun t _ => ?_)
      have : (t₁ + (t : ℕ)) % 2 ^ (40 * i) = t₁ + t := Nat.mod_eq_of_lt (by omega)
      simp only [this]
  · rw [e1] at hr1
    generalize 2 ^ (16 * i - 20) = X at *
    norm_num at hr1 ⊢
    omega

/-- The coloring of the integers given by a coloring of the labels. -/
noncomputable def col (J : ℕ) (b : ℕ → Key → ZMod 2) (ξ : (ℕ → Lab) → ZMod 2) (n : ℤ) : ZMod 2 :=
  ξ (Wf J n) + pert b (lvls J) n

theorem col_act {i J : ℕ} {a d : ℤ} (b : ℕ → Key → ZMod 2) (h : Tail i a d) {s : ℕ}
    (hs : s < 2 ^ (40 * i)) :
    pert b (lvls J) (a + (s : ℤ) * d) = pert b (act i J) (a + (s : ℤ) * d) +
      ∑ j ∈ lvls J with ¬ j ≤ i + 2, b j ((lv j).key a) := by
  have e : act i J = (lvls J).filter (· ≤ i + 2) := by
    ext j; rw [mem_act, mem_filter, mem_lvls]
  unfold pert
  rw [e, ← sum_filter_add_sum_filter_not (lvls J) (· ≤ i + 2)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_filter.1 hj).2
  rw [(lv j).key_congr (coarse (show i + 3 ≤ j by omega) (h s hs))]

theorem finite_col (J : ℕ) (X : Finset ℤ) : ∃ C : ℤ → ZMod 2, ∀ i, 1000 ≤ i → i ≤ J →
    ∀ a d : ℤ, ((2 ^ al i : ℕ) : ℤ) ≤ d → d < ((2 ^ al (i + 1) : ℕ) : ℤ) → Tail i a d →
    (∀ t : ℕ, t < 2 ^ (40 * i) → a + (t : ℤ) * d ∈ X) →
    ¬ ∃ c, ∀ t : ℕ, t < 2 ^ (40 * i) → C (a + (t : ℤ) * d) = c := by
  classical
  obtain ⟨b, hb1, hb2⟩ := exists_sparse J
  have hfam := fun i h (H : 1000 ≤ i ∧ 2 ^ (16 * i) ≤ h ∧ h ≤ 2 ^ (40 * i)) =>
    pert_family (J := J) hb1 H.1 H.2.1 H.2.2
  choose! P hP1 hP2 using hfam
  let 𝓣 : Set (Finset ((ℕ → Lab) × ZMod 2)) := {E | ∃ i, TA J b i E ∨ TB J b P i E}
  have hbig : ∀ i E, (TA J b i E ∨ TB J b P i E) → 1000 ≤ i ∧ 2 ^ (16 * i) ≤ E.card := by
    rintro i E (h | h)
    · exact ⟨h.1, (pow_mono (by have := h.1; omega)).trans h.2.1.le⟩
    · exact ⟨h.1, h.2.1⟩
  have h16 : ∀ E ∈ 𝓣, 16 ≤ E.card := by
    rintro E ⟨i, h⟩
    obtain ⟨h1, h2⟩ := hbig i E h
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (16 * i) := pow_mono (by omega)
      _ ≤ _ := h2
  have hT : ∀ v r, Bd {E | E ∈ 𝓣 ∧ E.card = r ∧ v ∈ vars E} (r / 8) := by
    intro v r
    by_cases hr : 0 < r ∧ 16000 ≤ Nat.log 2 r
    swap
    · refine bd_empty ?_ _
      rintro E ⟨⟨i, h⟩, h2, -⟩
      obtain ⟨h3, h4⟩ := hbig i E h
      rw [h2] at h4
      have h5 : 0 < r := lt_of_lt_of_le (Nat.two_pow_pos _) h4
      have h6 : 16 * i ≤ Nat.log 2 r := (Nat.le_log_iff_pow_le (by norm_num) h5.ne').2 h4
      exact hr ⟨h5, by omega⟩
    have hr0 : 0 < r := hr.1
    let e := Nat.log 2 r
    have he : 16000 ≤ e := hr.2
    have he2 : 2 ^ e ≤ r := Nat.pow_log_le_self 2 hr0.ne'
    have hI : Bd {i : ℕ | i < 2 ^ e} e := Bd.nat_lt le_rfl
    have hB : Bd (Set.univ : Set Bool) 1 := Bd.univ_of_card (by simp) _
    refine ((hI.prod hB).bind (f := r / 32) (G := fun p => if p.2 then
      {E | TA J b p.1 E ∧ E.card = r ∧ ∃ q ∈ E, q.1 = v} else
      {E | TB J b P p.1 E ∧ E.card = r ∧ ∃ q ∈ E, q.1 = v}) ?_ ?_).mono (fun _ h => h) ?_
    · rintro ⟨i, β⟩ -
      cases β
      · exact TB_bd J b P (fun i h h1 h2 h3 => hP1 i h ⟨h1, h2, h3⟩) i r v
      · exact TA_bd J b i r v
    · rintro E ⟨⟨i, h⟩, h2, h3⟩
      obtain ⟨h4, h5⟩ := hbig i E h
      obtain ⟨q, hq, hqv⟩ := mem_image.1 h3
      have hie : i < 2 ^ e := by
        have h6 : 16 * i ≤ e := (Nat.le_log_iff_pow_le (by norm_num) hr0.ne').2 (h2 ▸ h5)
        have := lt_pow e
        omega
      rcases h with h | h
      · exact ⟨(i, true), ⟨hie, Set.mem_univ _⟩, h, h2, q, hq, hqv⟩
      · exact ⟨(i, false), ⟨hie, Set.mem_univ _⟩, h, h2, q, hq, hqv⟩
    · have h1 := lt_pow (e - 5)
      have h2 : 2 ^ e = 2 ^ 5 * 2 ^ (e - 5) := by rw [← pow_add]; exact pe (by omega)
      have h3 : e - 5 + 1 + 5 ≤ 2 * 2 ^ (e - 5) := by omega
      rw [h2] at he2
      generalize 2 ^ (e - 5) = Y at *
      norm_num at he2
      omega
  obtain ⟨ξ, hξ⟩ := avoid h16 hT (X.image (Wf J))
  refine ⟨col J b ξ, ?_⟩
  rintro i hi hiJ a d hd1 hd2 htail hX ⟨c, hc⟩
  -- the equation for the coloring of the labels
  obtain ⟨c', hc'⟩ : ∃ c', ∀ t : ℕ, t < 2 ^ (40 * i) →
      ξ (Wf J (a + (t : ℤ) * d)) = c' - pert b (act i J) (a + (t : ℤ) * d) := by
    refine ⟨c - ∑ j ∈ lvls J with ¬ j ≤ i + 2, b j ((lv j).key a), fun t ht => ?_⟩
    rw [← hc t ht]
    unfold col
    rw [col_act b htail ht]; ring
  have hk : 0 < 2 ^ (40 * i) := Nat.two_pow_pos _
  -- equality of the active labels is equality of the labels
  have hfull : ∀ s t : ℕ, s < 2 ^ (40 * i) → t < 2 ^ (40 * i) →
      WI (act i J) (a + (s : ℤ) * d) = WI (act i J) (a + (t : ℤ) * d) →
      Wf J (a + (s : ℤ) * d) = Wf J (a + (t : ℤ) * d) := by
    intro s t hs ht h
    funext j
    by_cases hj : j ∈ act i J
    · have := congrFun h j
      unfold Wf
      simpa only [WI, hj, act_sub hj, ite_true] using this
    · exact tail_eq htail hs ht hj
  by_cases hfew : FewCase i J a d
  · refine hb2 i (mem_lvls.2 ⟨hi, hiJ⟩) a d hfew
      (fun x => ξ fun j => if j ∈ act i J then x j else Wf J a j) c' fun t => ?_
    have h1 : (fun j => if j ∈ act i J then WI (act i J) (a + ((t : ℕ) : ℤ) * d) j
        else Wf J a j) = Wf J (a + ((t : ℕ) : ℤ) * d) := by
      funext j
      by_cases hj : j ∈ act i J
      · simp only [hj, ite_true, Wf, WI, act_sub hj]
      · simp only [hj, ite_false]
        have := tail_eq (s := 0) htail hk t.2 hj
        simpa only [Nat.cast_zero, zero_mul, add_zero] using this
    rw [h1, hc' t t.2]; ring
  by_cases hshort : ∃ g, 0 < g ∧ g ≤ 2 ^ (16 * i) ∧ Ret i J a d g
  · -- many labels
    let E := Finset.univ.image fun t : Fin (2 ^ (40 * i)) =>
      (Wf J (a + ((t : ℕ) : ℤ) * d), c' - pert b (act i J) (a + ((t : ℕ) : ℤ) * d))
    have hcard : 2 ^ (38 * i - 8) < E.card := by
      by_contra hcon
      apply hfew
      obtain ⟨g, h1, h2, t₀, h3, h4⟩ := hshort
      refine ⟨hd1, hd2, ⟨t₀, g, h1, h2, h3, h4⟩,
        Finset.univ.image fun t : Fin (2 ^ (40 * i)) =>
          WI (act i J) (a + ((t : ℕ) : ℤ) * d), ?_, fun t => mem_image_of_mem _ (mem_univ t)⟩
      refine le_trans ?_ (not_lt.1 hcon)
      refine card_image_le_of_factor _ _ ?_
      intro s t hst
      exact act_of_full (congrArg Prod.fst hst)
    refine hξ E ⟨i, Or.inl ⟨hi, hcard, a, d, htail, hshort, c', rfl⟩⟩ ?_ ?_
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
      obtain ⟨t, -, rfl⟩ := mem_image.1 hp
      exact mem_image_of_mem _ (hX t t.2)
    · intro p hp
      obtain ⟨t, -, rfl⟩ := mem_image.1 hp
      exact hc' t t.2
  -- the least return
  obtain ⟨h, h0, hhk, hret, hmin⟩ : ∃ h, 0 < h ∧ h ≤ 2 ^ (40 * i) ∧
      (h = 2 ^ (40 * i) ∨ Ret i J a d h) ∧ ∀ g, 0 < g → g < h → ¬ Ret i J a d g := by
    by_cases hr : ∃ g, 0 < g ∧ Ret i J a d g
    · refine ⟨Nat.find hr, (Nat.find_spec hr).1, ?_, Or.inr (Nat.find_spec hr).2, ?_⟩
      · obtain ⟨t₀, h1, -⟩ := (Nat.find_spec hr).2; omega
      · intro g h1 h2 h3
        exact Nat.find_min hr h2 ⟨h1, h3⟩
    · exact ⟨_, hk, le_rfl, Or.inl rfl, fun g h1 _ h3 => hr ⟨g, h1, h3⟩⟩
  have hlong : 2 ^ (16 * i) ≤ h := by
    by_contra hcon
    rcases hret with h1 | h1
    · have : 2 ^ (16 * i) ≤ 2 ^ (40 * i) := pow_mono (by omega)
      omega
    · exact hshort ⟨h, h0, by omega, h1⟩
  obtain ⟨t₁, h1, h2⟩ := hP2 i h ⟨hi, hlong, hhk⟩ a d hret
  let F : Fin h → (ℕ → Lab) × ZMod 2 := fun t => (Wf J (a + ((t₁ + (t : ℕ) : ℕ) : ℤ) * d),
        c' - pert b (act i J) (a + ((t₁ + (t : ℕ) : ℕ) : ℤ) * d))
  have hF : Function.Injective F := by
    have key : ∀ s t : Fin h, (s : ℕ) < t → F s ≠ F t := by
      intro s t hst he
      refine hmin (t - s) (by omega) (by omega) ⟨t₁ + s, by omega, ?_⟩
      have h3 := act_of_full (i := i) (congrArg Prod.fst he)
      rw [show t₁ + (s : ℕ) + (t - s) = t₁ + t by omega]
      exact h3.symm
    intro s t he
    rcases lt_trichotomy (s : ℕ) t with h3 | h3 | h3
    · exact absurd he (key s t h3)
    · exact Fin.ext h3
    · exact absurd he.symm (key t s h3)
  have hcard : (Finset.univ.image F).card = h := by
    rw [card_image_of_injective _ hF]; simp
  have hTB : TB J b P i (Finset.univ.image F) := by
    unfold TB
    rw [hcard]
    exact ⟨hi, hlong, hhk, a, d, htail, hret, t₁, h1, h2, c', rfl⟩
  refine hξ _ ⟨i, Or.inr hTB⟩ ?_ ?_
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
    obtain ⟨t, -, rfl⟩ := mem_image.1 hp
    exact mem_image_of_mem _ (hX _ (by omega))
  · intro p hp
    obtain ⟨t, -, rfl⟩ := mem_image.1 hp
    exact hc' _ (by omega)

end Erdos187Cohen
