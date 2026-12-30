import Conjectures.PureOUnimodality.Sequences

/-!
# General facts

The inequality `h₁ ≤ h₂` for socle degree at least three, unimodality in at most two variables and in
socle degree at most three, and the passage from `r` to `r + 1` variables.
-/

namespace PureOUnimodality

open Finset

open PureOTypeFive (Unimodal unimodal_of_no_fall count)

section
variable {V : Type*} [DecidableEq V] {S : Finset (Multiset V)} {e : ℕ}

open scoped Classical in
/-- The share of the variable `x` in the quadric `u`, when `L` is the set of variables with a
square. -/
private noncomputable def share (L : V → Prop) (u : Multiset V) (x : V) : ℕ :=
  if u = {x, x} then 2 else if L x then 0 else if ∃ y ∈ u, L y then 2 else 1

/-- There are at least as many quadrics as variables. -/
theorem hfun_one_le_two (he : 3 ≤ e) (hS : Homog S e) : hfun S e 1 ≤ hfun S e 2 := by
  classical
  rw [hfun_one (by omega) hS, hfun, ite_eq_left (by omega)]
  set P := sh^[e - 2] S with hP
  have hmem : ∀ x y, ({x, y} : Multiset V) ∈ P ↔ ∃ w ∈ S, ({x, y} : Multiset V) ≤ w := fun x y => by
    rw [hP, mem_level hS (by omega)]
    exact and_iff_right rfl
  let L : V → Prop := fun x => ({x, x} : Multiset V) ∈ P
  have low : ∀ x ∈ vs S, 2 ≤ ∑ u ∈ P, if x ∈ u then share L u x else 0 := by
    intro x hx
    by_cases hLx : L x
    · refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hLx)
      simp [share]
    obtain ⟨w, hw, hxw⟩ := mem_vs.1 hx
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hxw
    have ht := hS _ hw
    rw [Multiset.card_cons] at ht
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < t.card)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.card_cons] at ht
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < t.card)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
    have hxy : ({x, y} : Multiset V) ∈ P := (hmem _ _).2 ⟨_, hw,
      Multiset.cons_le_cons x (Multiset.singleton_le.2 (by simp))⟩
    have hxz : ({x, z} : Multiset V) ∈ P := (hmem _ _).2 ⟨_, hw,
      Multiset.cons_le_cons x (Multiset.singleton_le.2 (by simp))⟩
    have hyz : ({y, z} : Multiset V) ∈ P := (hmem _ _).2 ⟨_, hw,
      (Multiset.cons_le_cons y (Multiset.singleton_le.2 (by simp))).trans
        (Multiset.le_cons_self _ _)⟩
    have hx1 : x ≠ y := fun h => hLx (by subst h; exact hxy)
    have hx2 : x ≠ z := fun h => hLx (by subst h; exact hxz)
    have key : ∀ v, x ≠ v → ({x, v} : Multiset V) ∈ P → L v →
        2 ≤ ∑ u ∈ P, if x ∈ u then share L u x else 0 := fun v h1 h2 h3 => by
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) h2)
      have h4 : ({x, v} : Multiset V) ≠ {x, x} := fun h => by
        have : v ∈ ({x, x} : Multiset V) := h ▸ (by simp)
        exact h1 (by simpa using this : v = x).symm
      rw [ite_eq_left (by simp), share, ite_eq_right h4, ite_eq_right hLx,
        ite_eq_left ⟨v, by simp, h3⟩]
    by_cases h1 : L y
    · exact key y hx1 hxy h1
    by_cases h2 : L z
    · exact key z hx2 hxz h2
    have hyz' : y ≠ z := fun h => h1 (by subst h; exact hyz)
    have hne : ({x, y} : Multiset V) ≠ {x, z} := fun h => by
      have : y ∈ ({x, z} : Multiset V) := h ▸ (by simp)
      simp [hx1.symm, hyz'] at this
    have h5 := sum_le_sum_of_subset (f := fun u => if x ∈ u then share L u x else 0)
      (insert_subset hxy (singleton_subset_iff.2 hxz))
    rw [sum_pair hne] at h5
    refine le_trans ?_ h5
    have one : ∀ v, x ≠ v → 1 ≤ share L {x, v} x := fun v h => by
      unfold share
      rw [ite_eq_right hLx]
      split_ifs <;> norm_num
    rw [ite_eq_left (by simp), ite_eq_left (by simp)]
    have := one y hx1
    have := one z hx2
    omega
  have up : ∀ u ∈ P, (∑ x ∈ vs S, if x ∈ u then share L u x else 0) ≤ 2 := by
    intro u hu
    have hu2 := ((mem_level hS (by omega)).1 hu).1
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 hu2
    rw [← sum_filter]
    have h1 : (vs S).filter (· ∈ ({a, b} : Multiset V)) ⊆ {a, b} := fun x hx => by
      simpa using (mem_filter.1 hx).2
    refine (sum_le_sum_of_subset h1).trans ?_
    by_cases hab : a = b
    · subst hab
      simp [share]
    · rw [sum_pair hab]
      have h2 : ({a, b} : Multiset V) ≠ {a, a} := fun h => by
        have : b ∈ ({a, a} : Multiset V) := h ▸ (by simp)
        exact hab (by simpa using this : b = a).symm
      have h3 : ({a, b} : Multiset V) ≠ {b, b} := fun h => by
        have : a ∈ ({b, b} : Multiset V) := h ▸ (by simp)
        exact hab (by simpa using this)
      unfold share
      rw [ite_eq_right h2, ite_eq_right h3]
      by_cases ha : L a <;> by_cases hb : L b <;> simp [ha, hb]
  have h1 := sum_le_sum low
  have h2 := sum_le_sum up
  rw [sum_comm] at h1
  simp only [sum_const, smul_eq_mul] at h1 h2
  omega

theorem hfun_zero (hne : S.Nonempty) (hS : Homog S e) : hfun S e 0 = 1 := by
  rw [hfun, ite_eq_left (Nat.zero_le _), card_eq_one]
  refine ⟨0, ?_⟩
  ext u
  rw [mem_level hS (Nat.zero_le _), mem_singleton, Multiset.card_eq_zero]
  refine and_iff_left_of_imp ?_
  rintro rfl
  obtain ⟨w, hw⟩ := hne
  exact ⟨w, hw, Multiset.zero_le _⟩

end

/-! ### Two variables -/

theorem two_ext {u v : Multiset (Fin 2)} (hc : u.card = v.card) (h : u.count 0 = v.count 0) :
    u = v := by
  have h1 : ∀ w : Multiset (Fin 2), w.card = w.count 0 + w.count 1 := fun w => by
    rw [← Multiset.sum_count_eq_card (s := univ) fun a _ => mem_univ a, Fin.sum_univ_two]
  have := h1 u
  have := h1 v
  ext i
  fin_cases i
  · exact h
  · change u.count 1 = v.count 1
    omega

theorem two_card_le {T : Finset (Multiset (Fin 2))} {l : ℕ} (hT : Homog T l) : T.card ≤ l + 1 := by
  rw [← card_range (l + 1)]
  refine card_le_card_of_injOn (Multiset.count 0) (fun u hu => ?_) fun u hu v hv h =>
    two_ext ((hT u hu).trans (hT v hv).symm) h
  have := Multiset.count_le_card 0 u
  rw [hT u hu] at this
  exact mem_coe.2 (mem_range.2 (by omega))

/-- If some monomial of degree `l` is missing, there are at most as many in the next degree. -/
theorem two_step {T : Finset (Multiset (Fin 2))} {l : ℕ} (hT : Homog T (l + 1))
    (h : (sh T).card ≤ l) : T.card ≤ (sh T).card := by
  have hcount : ∀ w : Multiset (Fin 2), w.card = w.count 0 + w.count 1 := fun w => by
    rw [← Multiset.sum_count_eq_card (s := univ) fun a _ => mem_univ a, Fin.sum_univ_two]
  obtain ⟨i, hi, hiT⟩ : ∃ i ≤ l + 1, ∀ u ∈ T, u.count 0 ≠ i := by
    by_contra! hall
    have : (range (l + 1)).card ≤ (sh T).card := by
      refine card_le_card_of_surjOn (Multiset.count 0) fun j hj => ?_
      have hj : j < l + 1 := mem_range.1 hj
      obtain ⟨u, hu, huj⟩ := hall j (by omega)
      have h1 := hcount u
      rw [hT u hu] at h1
      have h2 : 1 ∈ u := Multiset.count_pos.1 (by omega)
      refine ⟨u.erase 1, mem_sh.2 ⟨1, by rwa [Multiset.cons_erase h2]⟩, ?_⟩
      rw [Multiset.count_erase_of_ne (by decide), huj]
    rw [card_range] at this
    omega
  refine card_le_card_of_injOn (fun u => if u.count 0 < i then u.erase 1 else u.erase 0)
    (fun u hu => ?_) fun u hu v hv huv => ?_
  · have h1 := hcount u
    rw [hT u hu] at h1
    have h2 := hiT u hu
    change (if u.count 0 < i then u.erase 1 else u.erase 0) ∈ sh T
    split_ifs with h3
    · exact mem_sh.2 ⟨1, by rwa [Multiset.cons_erase (Multiset.count_pos.1 (by omega))]⟩
    · exact mem_sh.2 ⟨0, by rwa [Multiset.cons_erase (Multiset.count_pos.1 (by omega))]⟩
  · have h1 := hiT u hu
    have h2 := hiT v hv
    have h3 := congrArg (Multiset.count 0) huv
    refine two_ext ((hT u hu).trans (hT v hv).symm) ?_
    have e0 : ∀ w : Multiset (Fin 2), (w.erase 1).count 0 = w.count 0 := fun w =>
      Multiset.count_erase_of_ne (by decide) w
    have e1 : ∀ w : Multiset (Fin 2), (w.erase 0).count 0 = w.count 0 - 1 := fun w =>
      Multiset.count_erase_self 0 w
    dsimp only at h3
    split_ifs at h3 <;> simp only [e0, e1] at h3 <;> omega

/-! ### Sequences -/

section
variable {r e : ℕ} {h : ℕ → ℕ}

theorem IsPureO.eq_zero (hh : IsPureO r e h) {l : ℕ} (hl : e < l) : h l = 0 := by
  obtain ⟨n, t, Γ, -, hΓ, hc, -⟩ := hh
  rw [hc, count, card_eq_zero, filter_eq_empty_iff]
  intro v hv hvl
  obtain ⟨w, h2, h3⟩ := Γ.exists_le_maximal hv
  have h4 := hΓ.deg_eq _ h3
  have h5 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  omega

/-- It suffices to exclude a fall before a rise inside the range of the sequence. -/
theorem IsPureO.unimodal (hh : IsPureO r e h)
    (H : ∀ a i, a < i → i < e → h i < h (i + 1) → h a ≤ h (a + 1)) : Unimodal h :=
  unimodal_of_no_fall (N := e + 1) (fun l hl => hh.eq_zero hl) fun a i hai hi => by
    refine H a i hai ?_ hi
    by_contra hie
    rw [hh.eq_zero (l := i + 1) (by omega)] at hi
    omega

theorem not_unimodal_iff (hh : IsPureO r e h) : ¬ Unimodal h ↔
    ∃ a i, a < i ∧ i < e ∧ h (a + 1) < h a ∧ h i < h (i + 1) := by
  constructor
  · intro hu
    by_contra! H
    exact hu (hh.unimodal fun a i h1 h2 h3 => by
      by_contra! h4
      exact absurd h3 (H a i h1 h2 h4).not_gt)
  · rintro ⟨a, i, h1, -, h3, h4⟩ ⟨k, h5, h6⟩
    have hk : k ≤ a := by
      by_contra! hk
      exact (h5 (Set.mem_Iic.2 hk.le) (Set.mem_Iic.2 hk) (Nat.le_succ a)).not_gt h3
    exact (h6 (Set.mem_Ici.2 (hk.trans h1.le)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ i)).not_gt h4

theorem IsPureO.zero_one (he : 1 ≤ e) (hh : IsPureO r e h) : h 0 = 1 := by
  obtain ⟨S, hne, hS, -, hf⟩ := exists_gen_of_isPureO he hh
  rw [hf, hfun_zero hne hS]

theorem IsPureO.pos (he : 1 ≤ e) (hh : IsPureO r e h) {l : ℕ} (hl : l ≤ e) : 0 < h l := by
  obtain ⟨S, hne, hS, -, hf⟩ := exists_gen_of_isPureO he hh
  rw [hf]
  exact hfun_pos hne hS hl

/-- Part of Hibi's inequalities. -/
theorem IsPureO.one_le_two (he : 3 ≤ e) (hh : IsPureO r e h) : h 1 ≤ h 2 := by
  obtain ⟨S, -, hS, -, hf⟩ := exists_gen_of_isPureO (by omega) hh
  rw [hf, hf]
  exact hfun_one_le_two he hS

/-- In socle degree at most three all pure O-sequences are unimodal. -/
theorem forces_of_le_three (r : ℕ) (he : e ≤ 3) : Forces r e := fun h hh =>
  hh.unimodal fun a i h1 h2 h3 => by
    rcases (by omega : a = 0 ∨ a = 1 ∧ e = 3) with rfl | ⟨rfl, rfl⟩
    · rw [hh.zero_one (by omega)]
      exact hh.pos (by omega) (by omega)
    · exact hh.one_le_two le_rfl

theorem forces_two (e : ℕ) : Forces 2 e := fun h hh => hh.unimodal fun a i h1 h2 h3 => by
  obtain ⟨S, hne, hS, -, hf⟩ := exists_gen_of_isPureO (by omega) hh
  have hom : ∀ l ≤ e, Homog (sh^[e - l] S) l := fun l hl u hu => ((mem_level hS hl).1 hu).1
  have hle : ∀ l ≤ e, h l ≤ l + 1 := fun l hl => by
    rw [hf, hfun, ite_eq_left hl]
    exact two_card_le (hom l hl)
  have hstep : ∀ l < e, h l ≤ l → h (l + 1) ≤ h l := fun l hl => by
    rw [hf, hf, hfun, hfun, ite_eq_left (by omega), ite_eq_left (by omega),
      show e - l = e - (l + 1) + 1 by omega, Function.iterate_succ_apply']
    exact two_step (hom (l + 1) hl)
  have hfull : ∀ j ≤ i, i - j + 1 ≤ h (i - j) := fun j hj => by
    induction j with
    | zero =>
      by_contra! h4
      exact (hstep i h2 (by simpa using Nat.lt_succ_iff.1 h4)).not_gt h3
    | succ j ih =>
      by_contra! h4
      have h5 := hstep (i - (j + 1)) (by omega) (by omega)
      rw [show i - (j + 1) + 1 = i - j by omega] at h5
      have := ih (by omega)
      omega
  have h4 := hfull (i - (a + 1)) (by omega)
  rw [show i - (i - (a + 1)) = a + 1 by omega] at h4
  have := hle a (by omega)
  omega

/-- Adding the power `z^e` of a new variable adds one to every entry except the first one. -/
theorem IsPureO.add_var (he : 1 ≤ e) (hh : IsPureO r e h) :
    IsPureO (r + 1) e fun l => h l + if 1 ≤ l ∧ l ≤ e then 1 else 0 := by
  obtain ⟨S, hne, hS, hvs, hf⟩ := exists_gen_of_isPureO he hh
  let f : Fin r ↪ Fin (r + 1) := Fin.castSuccEmb
  have hrep : Homog ({Multiset.replicate e (Fin.last r)} : Finset (Multiset (Fin (r + 1)))) e :=
    fun w hw => by rw [mem_singleton.1 hw, Multiset.card_replicate]
  have hSm : Homog (S.map (ren f)) e := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
    rw [ren_apply, Multiset.card_map, hS u hu]
  set T := S.map (ren f) ∪ {Multiset.replicate e (Fin.last r)} with hTd
  have hT : Homog T e := fun w hw => (mem_union.1 hw).elim (hSm w) (hrep w)
  have hrl : ∀ l ≤ e, sh^[e - l] ({Multiset.replicate e (Fin.last r)} :
      Finset (Multiset (Fin (r + 1)))) = {Multiset.replicate l (Fin.last r)} := fun l hl => by
    ext u
    rw [mem_level hrep hl]
    simp only [mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨rfl, h1⟩
      exact Multiset.eq_replicate_card.2 fun b hb =>
        Multiset.eq_of_mem_replicate (Multiset.mem_of_le h1 hb)
    · rintro rfl
      exact ⟨Multiset.card_replicate _ _, Multiset.replicate_le_replicate _ |>.2 hl⟩
  have key : ∀ l, h l + (if 1 ≤ l ∧ l ≤ e then 1 else 0) = hfun T e l := fun l => by
    by_cases hl : l ≤ e
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · rw [hf, hfun_zero hne hS, hfun_zero ⟨_, mem_union_right _ (mem_singleton_self _)⟩ hT]
        simp
      · rw [ite_eq_left ⟨hl0, hl⟩, hf, hfun, hfun, ite_eq_left hl, ite_eq_left hl, hTd,
          iter_union, iter_map, hrl l hl, card_union_of_disjoint, card_map, card_singleton]
        rw [disjoint_singleton_right]
        intro hm
        obtain ⟨u, -, hu⟩ := Finset.mem_map.1 hm
        have h1 : Fin.last r ∈ ren f u := by
          rw [hu]; exact Multiset.mem_replicate.2 ⟨by omega, rfl⟩
        obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 h1
        exact (Fin.castSucc_lt_last x).ne hx
    · rw [hh.eq_zero (by omega), hfun, ite_eq_right hl, ite_eq_right (by omega)]
  have h1 := isPureO_of_gen he ⟨_, mem_union_right _ (mem_singleton_self _)⟩ hT
  rw [← hTd, ← hfun_one he hT, ← key 1, ite_eq_left ⟨le_rfl, he⟩, hf, hfun_one he hS, hvs,
    card_univ, Fintype.card_fin] at h1
  rwa [funext key]

theorem not_forces_succ (hn : ¬ Forces r e) : ¬ Forces (r + 1) e := by
  have he : 1 ≤ e := by
    by_contra h0
    exact hn (forces_of_le_three r (by omega))
  unfold Forces at hn ⊢
  push Not at hn ⊢
  obtain ⟨h, hh, hu⟩ := hn
  refine ⟨_, hh.add_var he, (not_unimodal_iff (hh.add_var he)).2 ?_⟩
  obtain ⟨a, i, h1, h2, h3, h4⟩ := (not_unimodal_iff hh).1 hu
  have h5 : a ≠ 0 := by
    rintro rfl
    have := hh.zero_one he
    have := hh.pos he (l := 0 + 1) (by omega)
    omega
  refine ⟨a, i, h1, h2, ?_, ?_⟩
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    omega
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    omega

/-- A nonunimodal example gives one in every larger codimension. -/
theorem not_forces_mono {r' : ℕ} (hr : r ≤ r') (hn : ¬ Forces r e) : ¬ Forces r' e := by
  induction r', hr using Nat.le_induction with
  | base => exact hn
  | succ r' _ ih => exact not_forces_succ ih

theorem Forces.anti {r' : ℕ} (hr : r ≤ r') (hf : Forces r' e) : Forces r e := by
  by_contra hn
  exact not_forces_mono hr hn hf

end

end PureOUnimodality
