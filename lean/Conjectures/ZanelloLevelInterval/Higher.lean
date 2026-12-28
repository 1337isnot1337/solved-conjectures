import Conjectures.ZanelloLevelInterval.Necessity
import Conjectures.ZanelloLevelInterval.MonomialLevel
import Conjectures.ZanelloLevelInterval.Counting

/-!
# The two monomial spaces for higher socle degrees

Two sets of monomials whose divisors are equally numerous in every degree except two.
-/

namespace ZanelloLevelInterval

variable {k : ℕ}

/-- The monomials divisible by `z ^ 2` or by `b ^ 3`. -/
def Big (z b : Fin k) (m : Fin k →₀ ℕ) : Prop := 2 ≤ m z ∨ 3 ≤ m b

/-- The monomials outside the first ideal: those that are not big, and the powers of `b`. -/
def OutA (z b : Fin k) (m : Fin k →₀ ℕ) : Prop := ¬ Big z b m ∨ m = Finsupp.single b m.degree

/-- The monomials outside the second ideal: those that are not big, and `z ^ 2 a ^ i`. -/
def OutB (z a b : Fin k) (m : Fin k →₀ ℕ) : Prop :=
  ¬ Big z b m ∨ ∃ i, m = Finsupp.single z 2 + Finsupp.single a i

/-- If the property `out` passes to divisors and every monomial with the property divides one of the
next degree, then the divisors of the monomials with the property are those with the property. -/
theorem divs_filter {out : (Fin k →₀ ℕ) → Prop} [DecidablePred out]
    (hdown : ∀ m m', m' ≤ m → out m → out m')
    (hup : ∀ m, out m → ∃ i, out (m + Finsupp.single i 1)) {d j : ℕ} (hj : j ≤ d) :
    divs ((monos (Fin k) d).filter out) j = (monos (Fin k) j).filter out := by
  ext b
  rw [mem_divs, Finset.mem_filter, mem_monos]
  constructor
  · rintro ⟨⟨m, hm, hle⟩, hb⟩
    exact ⟨hb, hdown m b hle (Finset.mem_filter.1 hm).2⟩
  · rintro ⟨hb, ho⟩
    refine ⟨?_, hb⟩
    have : ∀ i, ∃ m, m.degree = j + i ∧ out m ∧ b ≤ m := by
      intro i
      induction i with
      | zero => exact ⟨b, hb, ho, le_rfl⟩
      | succ i ih =>
        obtain ⟨m, h1, h2, h3⟩ := ih
        obtain ⟨l, hl⟩ := hup m h2
        exact ⟨_, by rw [map_add, h1, Finsupp.degree_single, add_assoc], hl,
          h3.trans le_self_add⟩
    obtain ⟨m, h1, h2, h3⟩ := this (d - j)
    exact ⟨m, Finset.mem_filter.2 ⟨mem_monos.2 (by omega), h2⟩, h3⟩

theorem not_big_of_le {z b : Fin k} {m m' : Fin k →₀ ℕ} (h : m' ≤ m) (hm : ¬ Big z b m) :
    ¬ Big z b m' := by
  have h1 := h z
  have h2 := h b
  unfold Big at *
  omega

theorem outA_down {z b : Fin k} (m m' : Fin k →₀ ℕ) (h : m' ≤ m) (hm : OutA z b m) :
    OutA z b m' := by
  rcases hm with hm | hm
  · exact Or.inl (not_big_of_le h hm)
  · right
    have h0 : ∀ l, l ≠ b → m' l = 0 := fun l hl => by
      have h1 := h l
      rw [hm, Finsupp.single_eq_of_ne hl] at h1
      omega
    have h1 : m'.degree = m' b := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.sum_eq_single b (fun l _ hl => h0 l hl)
        (fun h => absurd (Finset.mem_univ b) h)
    ext l
    by_cases hl : l = b
    · rw [hl, Finsupp.single_eq_same, h1]
    · rw [h0 l hl, Finsupp.single_eq_of_ne hl]

theorem outA_up {z a b : Fin k} (haz : a ≠ z) (hab : a ≠ b) (m : Fin k →₀ ℕ) (hm : OutA z b m) :
    ∃ i, OutA z b (m + Finsupp.single i 1) := by
  rcases hm with hm | hm
  · refine ⟨a, Or.inl ?_⟩
    unfold Big at *
    rwa [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne haz.symm,
      Finsupp.single_eq_of_ne hab.symm, add_zero, add_zero]
  · refine ⟨b, Or.inr ?_⟩
    rw [map_add, Finsupp.degree_single, Finsupp.single_add, ← hm]

theorem outB_down {z a b : Fin k} (haz : a ≠ z) (hab : a ≠ b) (hbz : b ≠ z) (m m' : Fin k →₀ ℕ)
    (h : m' ≤ m) (hm : OutB z a b m) : OutB z a b m' := by
  rcases hm with hm | ⟨i, hm⟩
  · exact Or.inl (not_big_of_le h hm)
  · have hz := h z
    have hb := h b
    rw [hm, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne haz.symm] at hz
    rw [hm, Finsupp.add_apply, Finsupp.single_eq_of_ne hbz, Finsupp.single_eq_of_ne hab.symm] at hb
    by_cases h2 : m' z = 2
    · refine Or.inr ⟨m' a, ?_⟩
      ext l
      by_cases hlz : l = z
      · rw [hlz, h2, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne haz.symm,
          add_zero]
      · by_cases hla : l = a
        · rw [hla, Finsupp.add_apply, Finsupp.single_eq_of_ne haz, Finsupp.single_eq_same, zero_add]
        · have h1 := h l
          rw [hm, Finsupp.add_apply, Finsupp.single_eq_of_ne hlz, Finsupp.single_eq_of_ne hla] at h1
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hlz, Finsupp.single_eq_of_ne hla]
          omega
    · left
      unfold Big
      omega

theorem outB_up {z a b : Fin k} (haz : a ≠ z) (hab : a ≠ b) (m : Fin k →₀ ℕ)
    (hm : OutB z a b m) : ∃ i, OutB z a b (m + Finsupp.single i 1) := by
  refine ⟨a, ?_⟩
  rcases hm with hm | ⟨i, hm⟩
  · left
    unfold Big at *
    rwa [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne haz.symm,
      Finsupp.single_eq_of_ne hab.symm, add_zero, add_zero]
  · refine Or.inr ⟨i + 1, ?_⟩
    rw [hm, Finsupp.single_add, add_assoc]

/-- The number of monomials of degree `j` that are not big. -/
noncomputable def small (z b : Fin k) (j : ℕ) : ℕ := by
  classical exact ((monos (Fin k) j).filter fun m => ¬ Big z b m).card

open Classical in
theorem small_eq (z b : Fin k) (j : ℕ) :
    small z b j = ((monos (Fin k) j).filter fun m => ¬ Big z b m).card := rfl

open Classical in
theorem card_big_add_small (z b : Fin k) (j : ℕ) :
    ((monos (Fin k) j).filter fun m => Big z b m).card + small z b j = Nat.multichoose k j := by
  rw [small_eq, ← card_monos_fin]
  exact Finset.card_filter_add_card_filter_not _

open Classical in
/-- Inclusion and exclusion for the big monomials. -/
theorem card_big {z b : Fin k} (hbz : b ≠ z) (j : ℕ) :
    ((monos (Fin k) (j + 3)).filter fun m => Big z b m).card +
      ((monos (Fin k) (j + 3)).filter fun m => Finsupp.single z 2 + Finsupp.single b 3 ≤ m).card =
      Nat.multichoose k (j + 1) + Nat.multichoose k j := by
  have h1 := card_multiples (Finsupp.single z 2) (j + 1)
  have h2 := card_multiples (Finsupp.single b 3) j
  rw [Finsupp.degree_single] at h1 h2
  have e1 : (monos (Fin k) (j + 3)).filter (fun m => Big z b m) =
      (monos (Fin k) (j + 3)).filter (fun m => Finsupp.single z 2 ≤ m) ∪
        (monos (Fin k) (j + 3)).filter (fun m => Finsupp.single b 3 ≤ m) := by
    rw [← Finset.filter_or]
    refine Finset.filter_congr fun m _ => ?_
    rw [Finsupp.single_le_iff, Finsupp.single_le_iff]
    rfl
  have e2 : (monos (Fin k) (j + 3)).filter
        (fun m => Finsupp.single z 2 + Finsupp.single b 3 ≤ m) =
      (monos (Fin k) (j + 3)).filter (fun m => Finsupp.single z 2 ≤ m) ∩
        (monos (Fin k) (j + 3)).filter (fun m => Finsupp.single b 3 ≤ m) := by
    rw [← Finset.filter_and]
    refine Finset.filter_congr fun m _ => ?_
    constructor
    · exact fun h => ⟨le_self_add.trans h, le_add_self.trans h⟩
    · rintro ⟨h3, h4⟩ l
      rw [Finsupp.single_le_iff] at h3 h4
      rw [Finsupp.add_apply]
      by_cases hlz : l = z
      · rw [hlz, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hbz.symm]
        exact h3
      · by_cases hlb : l = b
        · rw [hlb, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hbz, zero_add]
          exact h4
        · rw [Finsupp.single_eq_of_ne hlz, Finsupp.single_eq_of_ne hlb]
          exact Nat.zero_le _
  rw [e1, e2, ← h1, ← h2]
  exact Finset.card_union_add_card_inter _ _

open Classical in
theorem card_big_small_degree {z b : Fin k} (hbz : b ≠ z) {j : ℕ} (hj : j ≤ 1) :
    ((monos (Fin k) (j + 3)).filter fun m => Big z b m).card =
      Nat.multichoose k (j + 1) + Nat.multichoose k j := by
  have h0 : ((monos (Fin k) (j + 3)).filter
      fun m => Finsupp.single z 2 + Finsupp.single b 3 ≤ m).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun m hm h => ?_)
    have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
    rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, mem_monos.1 hm] at h1
    omega
  rw [← card_big hbz, h0, add_zero]

open Classical in
theorem card_outA {z b : Fin k} {j : ℕ} (hj : 3 ≤ j) :
    ((monos (Fin k) j).filter (OutA z b)).card = small z b j + 1 := by
  have h : (monos (Fin k) j).filter (OutA z b) =
      insert (Finsupp.single b j) ((monos (Fin k) j).filter fun m => ¬ Big z b m) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_insert, mem_monos, OutA]
    constructor
    · rintro ⟨h, h' | h'⟩
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl (h ▸ h')
    · rintro (h | h)
      · have : m.degree = j := by rw [h, Finsupp.degree_single]
        exact ⟨this, Or.inr (this.symm ▸ h)⟩
      · exact ⟨h.1, Or.inl h.2⟩
  rw [h, Finset.card_insert_of_notMem, small_eq]
  rw [Finset.mem_filter, not_and_not_right]
  intro _
  right
  rwa [Finsupp.single_eq_same]

open Classical in
theorem card_outB {z a b : Fin k} {j : ℕ} (hj : 2 ≤ j) :
    ((monos (Fin k) j).filter (OutB z a b)).card = small z b j + 1 := by
  have h : (monos (Fin k) j).filter (OutB z a b) =
      insert (Finsupp.single z 2 + Finsupp.single a (j - 2))
        ((monos (Fin k) j).filter fun m => ¬ Big z b m) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_insert, mem_monos, OutB]
    constructor
    · rintro ⟨h, h' | ⟨i, h'⟩⟩
      · exact Or.inr ⟨h, h'⟩
      · left
        rw [h', map_add, Finsupp.degree_single, Finsupp.degree_single] at h
        rw [h', ← h, Nat.add_sub_cancel_left]
    · rintro (h | h)
      · refine ⟨?_, Or.inr ⟨_, h⟩⟩
        rw [h, map_add, Finsupp.degree_single, Finsupp.degree_single]
        omega
      · exact ⟨h.1, Or.inl h.2⟩
  rw [h, Finset.card_insert_of_notMem, small_eq]
  rw [Finset.mem_filter, not_and_not_right]
  intro _
  left
  rw [Finsupp.add_apply, Finsupp.single_eq_same]
  exact le_self_add

theorem small_two {z b : Fin k} : small z b 2 + 1 = Nat.multichoose k 2 := by
  classical
  have h := card_multiples (Finsupp.single z 2) 0
  rw [Finsupp.degree_single, Nat.multichoose_zero_right] at h
  rw [← card_big_add_small z b 2, add_comm, ← h, zero_add]
  congr 2
  refine Finset.filter_congr fun m hm => ?_
  rw [Finsupp.single_le_iff, Big, or_iff_left]
  have h1 : m b ≤ m.degree := Finsupp.le_degree b m
  rw [mem_monos.1 hm] at h1
  omega

open Classical in
theorem card_outA_two {z b : Fin k} (hbz : b ≠ z) :
    ((monos (Fin k) 2).filter (OutA z b)).card = small z b 2 := by
  rw [small_eq]
  refine congrArg _ (Finset.filter_congr fun m hm => ?_)
  rw [OutA, or_iff_left_of_imp]
  intro h
  rw [mem_monos.1 hm] at h
  rw [h, Big, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hbz.symm]
  omega

open Classical in
theorem card_out_one {out : (Fin k →₀ ℕ) → Prop} {z b : Fin k} (h : ∀ m, ¬ Big z b m → out m) :
    ((monos (Fin k) 1).filter out).card = k := by
  rw [Finset.filter_true_of_mem, card_monos_fin, Nat.multichoose_one_right]
  intro m hm
  refine h m ?_
  have h1 : m b ≤ m.degree := Finsupp.le_degree b m
  have h2 : m z ≤ m.degree := Finsupp.le_degree z m
  rw [mem_monos.1 hm] at h1 h2
  unfold Big
  omega

/-- The outer entries, with `x` in degree `d - 1`, for forms of degree `d + 1`. Here `s j` is the
number of monomials of degree `j` outside either ideal, for `j ≥ 3`. -/
noncomputable def entries (s : ℕ → ℕ) (k t d x j : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 1 then t * s d + k else if j = d - 1 then x
  else if j = 2 then t * s (d - 1) + Nat.multichoose k 2
  else if j = d then s d + t * k else if j = d + 1 then t
  else if j < d then t * s (d + 1 - j) + s j + 1 else 0

variable (K : Type*) [Field K]

theorem level_lower {t d : ℕ} (hd : 4 ≤ d) (ht : 0 < t) {z a b : Fin k} (haz : a ≠ z) (hab : a ≠ b)
    (hbz : b ≠ z) :
    IsLevelHilbert K (d + 1) (entries (fun j => small z b j + 1) k t d
      (t * (Nat.multichoose k 2 - 1) + (small z b (d - 1) + 1) + 1)) := by
  classical
  have hdiv : ∀ j, j ≤ d → divs ((monos (Fin k) d).filter (OutA z b)) j =
      (monos (Fin k) j).filter (OutA z b) := fun j hj =>
    divs_filter outA_down (outA_up haz hab) hj
  have hc : ∀ j, 3 ≤ j → j ≤ d →
      (divs ((monos (Fin k) d).filter (OutA z b)) j).card = small z b j + 1 := fun j h1 h2 => by
    rw [hdiv j h2, card_outA h1]
  have hc1 : (divs ((monos (Fin k) d).filter (OutA z b)) 1).card = k := by
    rw [hdiv 1 (by omega), card_out_one (out := OutA z b) (fun m h => Or.inl h)]
  have hc2 : (divs ((monos (Fin k) d).filter (OutA z b)) 2).card + 1 = Nat.multichoose k 2 := by
    rw [hdiv 2 (by omega), card_outA_two hbz, small_two]
  have hz1 : Finsupp.single z 1 ∈ divs ((monos (Fin k) d).filter (OutA z b)) 1 := by
    rw [hdiv 1 (by omega), Finset.mem_filter, mem_monos, Finsupp.degree_single]
    refine ⟨rfl, Or.inl ?_⟩
    rw [Big, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hbz]
    omega
  have hz : ∀ i, 2 ≤ i → i ≤ d →
      Finsupp.single z i ∉ divs ((monos (Fin k) d).filter (OutA z b)) i := by
    intro i h1 h2
    rw [hdiv i h2, Finset.mem_filter, not_and]
    rintro - (h | h)
    · exact h (Or.inl (by rwa [Finsupp.single_eq_same]))
    · have := DFunLike.congr_fun h z
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hbz.symm] at this
      omega
  have hM : ∀ m ∈ (monos (Fin k) d).filter (OutA z b), m.degree = d :=
    fun m hm => mem_monos.1 (Finset.mem_filter.1 hm).1
  have hcd := hc d (by omega) le_rfl
  rw [divs_self hM] at hcd
  refine isLevelHilbert_of_monomials K hM (Finset.card_pos.1 (by rw [hcd]; exact Nat.succ_pos _))
    ht z True
    (by simp [entries]) ?_ ?_ ?_ ?_
  · simp only [entries]
    split_ifs <;> first | omega | contradiction
  · intro j hj
    simp only [entries]
    split_ifs <;> omega
  · intro i j hij hi hj _ hzi hzj
    have hi2 : 2 ≤ i := by
      by_contra h
      obtain rfl : i = 1 := by omega
      exact hzi hz1
    have hj2 : 2 ≤ j := by
      by_contra h
      obtain rfl : j = 1 := by omega
      exact hzj hz1
    by_cases h1 : j = d - 1
    · obtain rfl : i = 2 := by omega
      rw [h1, hc (d - 1) (by omega) (by omega), ← hc2, Nat.add_sub_cancel]
      simp only [entries]
      split_ifs <;> omega
    · rw [hc i (by omega) (by omega)]
      by_cases h2 : j = 2
      · subst h2
        obtain rfl : i = d - 1 := by omega
        simp only [entries]
        split_ifs <;> first | omega | contradiction
      · rw [hc j (by omega) (by omega), show i = d + 1 - j by omega]
        simp only [entries]
        split_ifs <;> omega
  · intro i j hij hi hj hn
    have h1 : i = 1 ∨ j = 1 := by
      by_contra h
      exact hn ⟨trivial, hz i (by omega) (by omega), hz j (by omega) (by omega)⟩
    rcases h1 with rfl | rfl
    · obtain rfl : j = d := by omega
      rw [hc1, hc j (by omega) le_rfl]
      simp only [entries]
      split_ifs <;> omega
    · obtain rfl : i = d := by omega
      rw [hc1, hc i (by omega) le_rfl]
      simp [entries]

theorem level_upper {t d : ℕ} (hd : 4 ≤ d) (ht : 0 < t) {z a b : Fin k} (haz : a ≠ z) (hab : a ≠ b)
    (hbz : b ≠ z) :
    IsLevelHilbert K (d + 1) (entries (fun j => small z b j + 1) k t d
      (t * Nat.multichoose k 2 + (small z b (d - 1) + 1))) := by
  classical
  have hdiv : ∀ j, j ≤ d → divs ((monos (Fin k) d).filter (OutB z a b)) j =
      (monos (Fin k) j).filter (OutB z a b) := fun j hj =>
    divs_filter (outB_down haz hab hbz) (outB_up haz hab) hj
  have hc : ∀ j, 2 ≤ j → j ≤ d →
      (divs ((monos (Fin k) d).filter (OutB z a b)) j).card = small z b j + 1 := fun j h1 h2 => by
    rw [hdiv j h2, card_outB h1]
  have hc1 : (divs ((monos (Fin k) d).filter (OutB z a b)) 1).card = k := by
    rw [hdiv 1 (by omega), card_out_one (out := OutB z a b) (fun m h => Or.inl h)]
  have hz1 : Finsupp.single z 1 ∈ divs ((monos (Fin k) d).filter (OutB z a b)) 1 := by
    rw [hdiv 1 (by omega), Finset.mem_filter, mem_monos, Finsupp.degree_single]
    refine ⟨rfl, Or.inl ?_⟩
    rw [Big, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hbz]
    omega
  have hz2 : Finsupp.single z 2 ∈ divs ((monos (Fin k) d).filter (OutB z a b)) 2 := by
    rw [hdiv 2 (by omega), Finset.mem_filter, mem_monos, Finsupp.degree_single]
    exact ⟨rfl, Or.inr ⟨0, by rw [Finsupp.single_zero, add_zero]⟩⟩
  have hz : ∀ i, 3 ≤ i → i ≤ d →
      Finsupp.single z i ∉ divs ((monos (Fin k) d).filter (OutB z a b)) i := by
    intro i h1 h2
    rw [hdiv i h2, Finset.mem_filter, not_and]
    rintro - (h | ⟨l, h⟩)
    · exact h (Or.inl (by rw [Finsupp.single_eq_same]; omega))
    · have := DFunLike.congr_fun h z
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne haz.symm] at this
      omega
  have hM : ∀ m ∈ (monos (Fin k) d).filter (OutB z a b), m.degree = d :=
    fun m hm => mem_monos.1 (Finset.mem_filter.1 hm).1
  have hcd := hc d (by omega) le_rfl
  rw [divs_self hM] at hcd
  refine isLevelHilbert_of_monomials K hM (Finset.card_pos.1 (by rw [hcd]; exact Nat.succ_pos _))
    ht z True
    (by simp [entries]) ?_ ?_ ?_ ?_
  · simp only [entries]
    split_ifs <;> first | omega | contradiction
  · intro j hj
    simp only [entries]
    split_ifs <;> omega
  · intro i j hij hi hj _ hzi hzj
    have h3 : ∀ i, 1 ≤ i → Finsupp.single z i ∉
        divs ((monos (Fin k) d).filter (OutB z a b)) i → 3 ≤ i := by
      intro i hi h
      by_contra h'
      obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      · exact h hz1
      · exact h hz2
    have hi3 := h3 i hi hzi
    have hj3 := h3 j hj hzj
    rw [hc i (by omega) (by omega), hc j (by omega) (by omega), show i = d + 1 - j by omega]
    simp only [entries]
    split_ifs <;> omega
  · intro i j hij hi hj hn
    have h1 : i ≤ 2 ∨ j ≤ 2 := by
      by_contra h
      exact hn ⟨trivial, hz i (by omega) (by omega), hz j (by omega) (by omega)⟩
    obtain rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ j = 1 ∨ j = 2 := by omega
    · obtain rfl : j = d := by omega
      rw [hc1, hc j (by omega) le_rfl]
      simp only [entries]
      split_ifs <;> omega
    · obtain rfl : j = d - 1 := by omega
      rw [hc 2 le_rfl (by omega), hc (d - 1) (by omega) (by omega), small_two]
      simp only [entries]
      split_ifs <;> omega
    · obtain rfl : i = d := by omega
      rw [hc1, hc i (by omega) le_rfl]
      simp [entries]
    · obtain rfl : i = d - 1 := by omega
      rw [hc 2 le_rfl (by omega), hc (d - 1) (by omega) (by omega), small_two]
      simp only [entries]
      split_ifs <;> first | omega | contradiction

/-- The values of the entry of degree `d - 1` that are excluded by the outer entries. -/
theorem entry_of_level {t d x : ℕ} {s : ℕ → ℕ} (hd : 4 ≤ d) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (htk : k * t < k + s d) (hN : ∀ α, α < k → k * Nat.multichoose α d ≤ s d * α)
    (hq : Nat.multichoose k d < s d + Nat.multichoose k (d - 2) + Nat.multichoose (k - 1) (d - 2))
    (h : IsLevelHilbert K (d + 1) (entries s k t d x)) :
    x ≤ t * (Nat.multichoose k 2 - 1) + Nat.multichoose k (d - 1) ∨
      t * Nat.multichoose k 2 + s (d - 1) ≤ x := by
  obtain ⟨s', q, h1, h2, h3⟩ := entries_of_outer h ht
    (numericalStep_of_le (by omega) ht htk hN) (by simp [entries])
    (by simp only [entries]; split_ifs <;> omega)
    (by simp only [entries]; split_ifs <;> first | omega | contradiction)
  obtain ⟨h4, h5, h6⟩ := h2 (d - 1) 2 (by omega) (by omega) (by omega)
  obtain ⟨h7, h8, h9⟩ := h2 2 (d - 1) (by omega) (by omega) (by omega)
  have h10 : ¬ s' 2 + 2 ≤ Nat.multichoose k 2 := fun hs => by
    have := h3 (k - 1) (d - 2) (by omega) (by omega) hs
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
    omega
  have h11 : entries s k t d x 2 = t * s (d - 1) + Nat.multichoose k 2 := by
    simp only [entries]
    split_ifs <;> first | omega | contradiction
  have h12 : entries s k t d x (d - 1) = x := by
    simp only [entries]
    split_ifs <;> omega
  rw [h11] at h4
  rw [h12] at h7
  have h13 : s' (d - 1) = s (d - 1) := by
    rcases lt_trichotomy (s' (d - 1)) (s (d - 1)) with hlt | heq | hlt
    · have := Nat.mul_le_mul_left t (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      omega
    · exact heq
    · have := Nat.mul_le_mul_left t (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      omega
  obtain h14 | h14 : s' 2 = Nat.multichoose k 2 - 1 ∨ s' 2 = Nat.multichoose k 2 := by omega
  · left
    rw [h7, h14]
    omega
  · right
    rw [h7, h14]
    omega

end ZanelloLevelInterval
