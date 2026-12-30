import Conjectures.PureOUnimodality.Variables

/-!
# Positive link values, and the bound for the weight

Sections 7.4 to 7.6 of the written proof, followed by Proposition 4.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {S : Finset (Multiset V)}

theorem sum_wt (P : Finset (Multiset V)) : ∑ u ∈ P, wt u = 6 * P.card - loops P := by
  have : ∀ u : Multiset V, wt u = 6 - if u.toFinset.card = 1 then 1 else 0 := fun u => by
    unfold wt; split_ifs <;> rfl
  simp only [this, sum_sub_distrib, sum_const, nsmul_eq_mul, loops, card_filter]
  push_cast
  ring

theorem card_vs_le_loops (hS : Quartics S) (hsq : ∀ x ∈ vs S, x ∈ vs (sh (lk S x))) :
    (vs S).card ≤ loops (sh (sh S)) := by
  refine card_le_card_of_injOn (fun x => {x, x}) (fun x hx => mem_filter.2
    ⟨(mem_vs_lk hS).1 (hsq x hx), by simp⟩) fun a _ b _ h => ?_
  have h : ({a, a} : Multiset V) = {b, b} := h
  have : a ∈ ({b, b} : Multiset V) := h ▸ (by simp)
  simpa using this

theorem subset_mon_vs {k : ℕ} (hS : ∀ w ∈ S, w.card = k) : S ⊆ mon (vs S) k := fun w hw =>
  mem_mon.2 ⟨hS w hw, fun _ ha => mem_vs.2 ⟨w, hw, ha⟩⟩

theorem sh_subset_mon (hS : Quartics S) : sh S ⊆ mon (vs S) 3 := fun m hm =>
  mem_mon.2 ⟨hS.sh m hm, vs_of_mem_sh m hm⟩

theorem sh_sh_subset_mon (hS : Quartics S) : sh (sh S) ⊆ mon (vs S) 2 := fun u hu => by
  obtain ⟨v, hv⟩ := mem_sh.1 hu
  exact (cons_mem_mon.1 (sh_subset_mon hS hv)).2

theorem FullQ.subset {D : Finset V} (h : FullQ S D) : mon D 3 ⊆ sh S := by
  obtain ⟨-, T, h1, h2⟩ := h
  exact h2 ▸ sh_mono h1

theorem FullQ.nonempty {D : Finset V} (h : FullQ S D) : D.Nonempty := card_pos.1 (by rw [h.1]; omega)

theorem FullQ.vars {D : Finset V} (h : FullQ S D) : D ⊆ vs S := fun a ha =>
  vs_of_mem_sh ({a, a, a} : Multiset V) (h.subset (mem_mon.2 ⟨rfl, by simp [ha]⟩)) a (by simp)

/-- A monomial in `D ∪ E` that is neither on `D` nor on `E` has a mixed divisor. -/
theorem exists_mixed {D E : Finset V} {k : ℕ} {m : Multiset V} (hm : m ∈ mon (D ∪ E) k)
    (h1 : m ∉ mon D k) (h2 : m ∉ mon E k) :
    ∃ z z' t, z ∈ D \ E ∧ z' ∈ E \ D ∧ m = z ::ₘ z' ::ₘ t := by
  obtain ⟨hc, hm⟩ := mem_mon.1 hm
  simp only [mem_mon, hc, true_and, not_forall] at h1 h2
  obtain ⟨z', hz', h1⟩ := h1
  obtain ⟨z, hz, h2⟩ := h2
  have e1 : z ∈ D \ E := mem_sdiff.2 ⟨(mem_union.1 (hm z hz)).resolve_right h2, h2⟩
  have e2 : z' ∈ E \ D := mem_sdiff.2 ⟨(mem_union.1 (hm z' hz')).resolve_left h1, h1⟩
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hz
  have hne : z' ≠ z := by rintro rfl; exact h1 (mem_sdiff.1 e1).1
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 hz').resolve_left hne)
  exact ⟨z, z', t, e1, e2, rfl⟩

theorem mixed_not_mem {D E : Finset V} {k : ℕ} {z z' : V} {m : Multiset V} (hz : z ∈ D \ E)
    (hz' : z' ∈ E \ D) (h1 : z ∈ m) (h2 : z' ∈ m) : m ∉ mon D k ∪ mon E k := by
  rw [mem_sdiff] at hz hz'
  rw [mem_union, mem_mon, mem_mon]
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact hz'.2 (h _ h2)
  · exact hz.2 (h _ h1)

theorem card_union_mon {D E : Finset V} (k : ℕ) : (mon D k ∪ mon E k).card +
    (D ∩ E).card.multichoose k = D.card.multichoose k + E.card.multichoose k := by
  rw [← card_mon, ← card_mon, ← card_mon, ← mon_inter, card_union_add_card_inter]

variable [Fintype V]

section
variable (hV : Fintype.card V = 12) (hS : Quartics S) (h1 : HOne S) (h2 : lam S ≤ 75)
  (hR : Robust S)
include hV hS h1 h2 hR

theorem var_low {x : V} (hx : x ∈ vs S) (hchi : 1 ≤ chi (lk S x)) :
    22 ≤ 3 * ((sh (lk S x)).card : ℤ) - 2 * (vs (sh (lk S x))).card := by
  obtain ⟨-, ⟨D, -, -, -, h⟩ | ⟨A, -, -, -, -, -, -, h⟩ | ⟨A, -, -, -, -, -, h⟩ | ⟨A, -, -, -, -⟩⟩ :=
    var_bounds hV hS h1 h2 hR hx hchi
  · exact h
  · omega
  · omega
  · -- at least seven vertices
    have h3 := sum_dg (hS.lk x).sh
    obtain ⟨Γ, hc⟩ := exists_core (hS.lk x) (mem_vs_self.1 hx) (fun y hy => two_le_dg hS hR hy)
      (by omega)
    have hg := hc.good (hS.lk x)
    obtain ⟨-, c2, -⟩ := compare (hS.lk x).sh (sh_mono hc.sub) fun y hy => two_le_dg hS hR hy
    have c6 := hg.two_mul
    have c7 := hg.card_ge hc.ne
    have hc1 := hchi.trans hc.le
    rcases (by omega : (vs (sh Γ)).card = 4 ∨ (vs (sh Γ)).card = 5 ∨ 6 ≤ (vs (sh Γ)).card)
      with ha | ha | ha
    · have e8 : (sh Γ).card = 10 := by
        rw [(hg.of_four hc1 ha).1, card_mon, ha]; simp [Nat.multichoose]
      omega
    · have := hg.of_five hc1 ha
      omega
    · omega

/-- Section 7.4, first part: two full quadruples share two variables, and there are no others. -/
theorem two_full_vars (hchi : ∀ x ∈ vs S, 1 ≤ chi (lk S x)) {D E : Finset V} (hD : FullQ S D)
    (hE : FullQ S E) (hne : D ≠ E) : (D ∩ E).card = 2 ∧ vs S = D ∪ E := by
  obtain ⟨T, hT, hTD⟩ := hD.2
  obtain ⟨T', hT', hTE⟩ := hE.2
  have hsub : T ∪ T' ⊆ S := union_subset hT hT'
  have e1 : sh (T ∪ T') = mon D 3 ∪ mon E 3 := by rw [sh_union, hTD, hTE]
  have e2 : sh (sh (T ∪ T')) = mon D 2 ∪ mon E 2 := by
    rw [e1, sh_union, sh_mon hD.nonempty, sh_mon hE.nonempty]
  have c3 := card_union_mon (D := D) (E := E) 3
  have c2 := card_union_mon (D := D) (E := E) 2
  have hu := card_union_add_card_inter D E
  have hlt : (D ∩ E).card < 4 := by
    rw [← hD.1]
    refine card_lt_card (inter_subset_left.ssubset_of_ne fun h => hne ?_)
    exact eq_of_subset_of_card_le (inter_eq_left.1 h) (by rw [hD.1, hE.1])
  have hl := lam_mono (by omega) hS hsub
  rw [lam, e2, e1] at hl
  rw [hD.1, hE.1] at c3 c2 hu
  have hk : (D ∩ E).card = 2 := by
    generalize (D ∩ E).card = k at *
    interval_cases k
    · simp only [Nat.multichoose] at c2 c3; omega
    · simp only [Nat.multichoose] at c2 c3; omega
    · rfl
    · have := h1 (D ∪ E) (by omega)
      have h3 : mon D 3 ∪ mon E 3 ⊆ sh S ∩ mon (D ∪ E) 3 := subset_inter
        (union_subset hD.subset hE.subset)
        (union_subset (mon_mono subset_union_left _) (mon_mono subset_union_right _))
      have := card_le_card h3
      simp only [Nat.multichoose] at c3
      omega
  rw [hk] at c2 c3 hu
  simp only [Nat.multichoose] at c2 c3
  refine ⟨hk, ?_⟩
  · refine Subset.antisymm (fun v hv => ?_) (union_subset hD.vars hE.vars)
    by_contra hv'
    have h3 : T ∪ T' ⊆ del S v := fun w hw => by
      refine mem_del.2 ⟨hsub hw, fun hvw => hv' ?_⟩
      have h4 : w.erase v ∈ sh (T ∪ T') := mem_sh.2 ⟨v, by rwa [Multiset.cons_erase hvw]⟩
      -- some cubic divisor of `w` still contains `v`
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hvw
      have ht : t.card = 3 := by simpa using hS _ (hsub hw)
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < t.card)
      obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
      have h5 : v ::ₘ s ∈ sh (T ∪ T') := mem_sh.2 ⟨a, by rwa [Multiset.cons_swap]⟩
      rw [e1, mem_union, mem_mon, mem_mon] at h5
      rw [mem_union]
      exact h5.imp (fun h => h.2 v (Multiset.mem_cons_self _ _))
        fun h => h.2 v (Multiset.mem_cons_self _ _)
    have h5 : lam (T ∪ T') ≤ lam (del S v) :=
      lam_mono (by omega) (hS.mono (filter_subset _ _)) h3
    have h6 := lam_del hS hR v
    have h7 := var_low hV hS h1 h2 hR hv (hchi v hv)
    rw [lam, e2, e1] at h5
    omega

/-- Section 7.4. -/
theorem two_full (hchi : ∀ x ∈ vs S, 1 ≤ chi (lk S x)) {D E : Finset V} (hD : FullQ S D)
    (hE : FullQ S E) (hne : D ≠ E) : om S ≤ -4 := by
  obtain ⟨hk, hvs⟩ := two_full_vars hV hS h1 h2 hR hchi hD hE hne
  have c3 := card_union_mon (D := D) (E := E) 3
  have c2 := card_union_mon (D := D) (E := E) 2
  have hu := card_union_add_card_inter D E
  rw [hD.1, hE.1, hk] at c3 c2 hu
  simp only [Nat.multichoose] at c2 c3
  have hsq : ∀ x ∈ vs S, x ∈ vs (sh (lk S x)) := fun x hx =>
    (var_bounds hV hS h1 h2 hR hx (hchi x hx)).1
  have hc := sh_subset_mon hS
  have hp := sh_sh_subset_mon hS
  rw [hvs] at hc hp
  have hc' : mon D 3 ∪ mon E 3 ⊆ sh S := union_subset hD.subset hE.subset
  have hp' : mon D 2 ∪ mon E 2 ⊆ sh (sh S) := by
    rw [← sh_mon hD.nonempty 2, ← sh_mon hE.nonempty 2, ← sh_union]
    exact sh_mono hc'
  -- the additional cubics and quadrics
  set X := sh S \ (mon D 3 ∪ mon E 3) with hX
  set M := sh (sh S) \ (mon D 2 ∪ mon E 2) with hM
  have hXc := card_sdiff_add_card_eq_card hc'
  have hMc := card_sdiff_add_card_eq_card hp'
  rw [← hX] at hXc
  rw [← hM] at hMc
  have hmult : ∀ u ∈ M, 2 ≤ (X.filter (u ≤ ·)).card := fun u hu => by
    obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
    rw [mem_union, not_or] at hu2
    obtain ⟨z, z', t, hz, hz', rfl⟩ := exists_mixed (hp hu1) hu2.1 hu2.2
    obtain ⟨v, hv⟩ := mem_sh.1 hu1
    obtain ⟨v1, v2, hne, h3, h4⟩ := hR.2 _ hv
    have key : ∀ w, w ::ₘ v ::ₘ z ::ₘ z' ::ₘ t ∈ S →
        w ::ₘ z ::ₘ z' ::ₘ t ∈ X.filter (z ::ₘ z' ::ₘ t ≤ ·) := fun w hw => by
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_sh.2 ⟨v, by rwa [Multiset.cons_swap]⟩,
        mixed_not_mem hz hz' (by simp) (by simp)⟩, Multiset.le_cons_self _ _⟩
    exact one_lt_card.2 ⟨_, key v1 h3, _, key v2 h4, fun h => hne (by simpa using h)⟩
  have hdiv : ∀ m ∈ X, (M.filter (· ≤ m)).card ≤ 2 := fun m hm => by
    have hm3 := hS.sh m (mem_sdiff.1 hm).1
    obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 hm3
    have h3 : M.filter (· ≤ ({a, b, c} : Multiset V)) ⊆ {{a, b}, {a, c}, {b, c}} := fun u hu => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hu
      have h5 := hS.sh_sh u (mem_sdiff.1 h3).1
      obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.1 h4
      have h6 := congrArg Multiset.card hs
      rw [Multiset.card_add, h5] at h6
      obtain ⟨d, rfl⟩ := Multiset.card_eq_one.1
        (by simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at h6
            omega : s.card = 1)
      have h7 : u = ({a, b, c} : Multiset V).erase d := by
        rw [hs, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
      have hd : d ∈ ({a, b, c} : Multiset V) := by rw [hs]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hd
      simp only [mem_insert, mem_singleton]
      rcases hd with rfl | rfl | rfl
      · right; right
        rw [h7, Multiset.insert_eq_cons, Multiset.erase_cons_head]
      · right; left
        rw [h7, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_swap,
          Multiset.erase_cons_head, Multiset.insert_eq_cons]
      · left
        rw [h7, Multiset.pair_comm b d, Multiset.insert_eq_cons, Multiset.insert_eq_cons d,
          Multiset.cons_swap, Multiset.erase_cons_head, Multiset.insert_eq_cons]
    have hmix : ∀ p q : V, ({p, q} : Multiset V) ∈ M →
        (p ∈ D ∧ p ∉ E ∧ q ∈ E ∧ q ∉ D) ∨ (p ∈ E ∧ p ∉ D ∧ q ∈ D ∧ q ∉ E) := fun p q h => by
      obtain ⟨h3, h4⟩ := mem_sdiff.1 h
      have h5 := hp h3
      simp only [mem_union, mem_mon, Multiset.insert_eq_cons, Multiset.card_cons,
        Multiset.card_singleton, Multiset.mem_cons, Multiset.mem_singleton, forall_eq_or_imp,
        forall_eq] at h4 h5
      tauto
    by_contra! hlt
    have h4 : ∀ u ∈ ({{a, b}, {a, c}, {b, c}} : Finset (Multiset V)), u ∈ M := fun u hu => by
      rw [← eq_of_subset_of_card_le h3 (card_le_three.trans hlt)] at hu
      exact (mem_filter.1 hu).1
    have h5 := hmix a b (h4 _ (by simp))
    have h6 := hmix a c (h4 _ (by simp))
    have h7 := hmix b c (h4 _ (by simp))
    tauto
  have hdc : M.card * 2 ≤ X.card * 2 :=
    card_mul_le_card_mul (fun (u m : Multiset V) => u ≤ m) hmult hdiv
  have hX0 : X = ∅ := by
    by_contra hX0
    obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.2 hX0
    obtain ⟨hm1, hm2⟩ := mem_sdiff.1 hm
    rw [mem_union, not_or] at hm2
    obtain ⟨z, z', t, hz, hz', rfl⟩ := exists_mixed (hc hm1) hm2.1 hm2.2
    obtain ⟨c, rfl⟩ := Multiset.card_eq_one.1 (by simpa using hS.sh _ hm1 : t.card = 1)
    have h3 : ({z, z'} : Multiset V) ∈ M := mem_sdiff.2 ⟨mem_sh.2 ⟨c, by
      rw [← Multiset.insert_eq_cons z', Multiset.pair_comm, Multiset.insert_eq_cons c,
        Multiset.cons_swap] at hm1
      exact hm1⟩, mixed_not_mem hz hz' (by simp) (by simp)⟩
    have h4 := (hmult _ h3).trans (card_le_card (filter_subset _ _))
    unfold lam at h2
    omega
  rw [hX0, card_empty] at hXc hdc
  have hSc : S ⊆ mon D 4 ∪ mon E 4 := fun w hw => by
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hw' := subset_mon_vs hS hw
    rw [hvs] at hw'
    obtain ⟨z, z', t, hz, hz', rfl⟩ := exists_mixed hw' hcon.1 hcon.2
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1
      (by have : t.card = 2 := by simpa using hS _ hw
          omega : 0 < t.card)
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
    have h3 : z ::ₘ z' ::ₘ s ∈ X := mem_sdiff.2 ⟨mem_sh.2 ⟨a, by
      rwa [Multiset.cons_swap a, Multiset.cons_swap a]⟩, mixed_not_mem hz hz' (by simp) (by simp)⟩
    rw [hX0] at h3
    simp at h3
  have c4 := card_union_mon (D := D) (E := E) 4
  rw [hD.1, hE.1, hk] at c4
  simp only [Nat.multichoose] at c4
  have hSc' := card_le_card hSc
  have hw := card_vs_le_loops hS hsq
  rw [hvs] at hw
  rw [om, sum_wt]
  omega

/-- Sections 7.4 to 7.6: a robust set in which all link values are positive. -/
theorem om_le_of_chi_pos (hchi : ∀ x ∈ vs S, 1 ≤ chi (lk S x)) : om S ≤ -4 := by
  have hsq : ∀ x ∈ vs S, x ∈ vs (sh (lk S x)) := fun x hx =>
    (var_bounds hV hS h1 h2 hR hx (hchi x hx)).1
  have hsum := sum_q2 hS hsq
  have hvb := fun x hx => (var_bounds hV hS h1 h2 hR hx (hchi x hx)).2
  by_cases hF : ∃ D, FullQ S D
  · obtain ⟨D, hD⟩ := hF
    by_cases hF' : ∃ E, FullQ S E ∧ D ≠ E
    · obtain ⟨E, hE, hne⟩ := hF'
      exact two_full hV hS h1 h2 hR hchi hD hE hne
    -- Section 7.5
    push Not at hF'
    have hDv := hD.vars
    have hDc := card_sdiff_add_card_eq_card hDv
    have h20 : (mon D 3).card = 20 := by rw [card_mon, hD.1]; simp [Nat.multichoose]
    have hfree : ∀ x ∈ vs S \ D, _ := fun x hx =>
      (hvb x (mem_sdiff.1 hx).1).resolve_left fun ⟨E, hE, hxE, _⟩ =>
        (mem_sdiff.1 hx).2 (hF' E hE ▸ hxE)
    rcases (by omega : (vs S \ D).card = 0 ∨ (vs S \ D).card = 1 ∨ (vs S \ D).card = 2 ∨
      3 ≤ (vs S \ D).card) with hn | hn | hn | hn
    · have hvs : vs S = D := Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)) hDv
      have e1 := card_le_card (subset_mon_vs hS)
      have e2 := card_le_card hD.subset
      have e3 := card_le_card (sh_sh_subset_mon hS)
      have e4 := card_vs_le_loops hS hsq
      rw [hvs, card_mon, hD.1] at e1 e3
      rw [hvs, hD.1] at e4
      simp only [Nat.multichoose] at e1 e3
      rw [om, sum_wt]
      omega
    · exfalso
      obtain ⟨x, hx⟩ := card_eq_one.1 hn
      have hxm : x ∈ vs S \ D := by rw [hx]; exact mem_singleton_self _
      have h5 : (vs S).card = 5 := by rw [← hDc, hn, hD.1]
      rcases hfree x hxm with ⟨A, hA, -, hA5, h14, -⟩ | ⟨A, hA, -, hA6, -⟩ | ⟨A, hA, -, hA7, -⟩
      · obtain rfl := eq_of_subset_of_card_le hA (by omega)
        have e1 : mon D 3 ⊆ (sh S ∩ mon (vs S) 3).filter (x ∉ ·) := fun m hm =>
          mem_filter.2 ⟨mem_inter.2 ⟨hD.subset hm, mon_mono hDv _ hm⟩, fun hxm' =>
            (mem_sdiff.1 hxm).2 ((mem_mon.1 hm).2 x hxm')⟩
        have e2 := card_le_card e1
        have e3 := card_filter_add_card_filter_not (s := sh S ∩ mon (vs S) 3) (x ∈ ·)
        have e4 := h1 _ hA5
        omega
      · have := card_le_card hA; omega
      · have := card_le_card hA; omega
    · exfalso
      obtain ⟨x, y, hxy, hxy'⟩ := card_eq_two.1 hn
      have hxm : x ∈ vs S \ D := by rw [hxy']; simp
      have hym : y ∈ vs S \ D := by rw [hxy']; simp
      have h6 : (vs S).card = 6 := by rw [← hDc, hn, hD.1]
      have hbig : ∀ z ∈ vs S \ D, 14 ≤ (sh (lk S z)).card ∧
          32 ≤ 3 * ((sh (lk S z)).card : ℤ) - 2 * (vs (sh (lk S z))).card := fun z hz => by
        rcases hfree z hz with ⟨A, -, -, -, -, -, h3, h4⟩ | ⟨A, -, -, -, -, h3, h4⟩ | ⟨A, hA, -, hA7, -⟩
        · exact ⟨h3, h4⟩
        · exact ⟨by omega, by omega⟩
        · have := card_le_card hA; omega
      have e1 := (hbig x hxm).2
      have e2 := (hbig y hym).1
      have e3 := lam_del hS hR x
      have e4 : (sh (sh (del S x))).card ≤ 15 := by
        have h3 : sh (sh (del S x)) ⊆ mon ((vs S).erase x) 2 := fun u hu => by
          rw [sh_sh_del hR, mem_del] at hu
          obtain ⟨h4, h5⟩ := mem_mon.1 (sh_sh_subset_mon hS hu.1)
          exact mem_mon.2 ⟨h4, fun a ha => mem_erase.2 ⟨fun h => hu.2 (h ▸ ha), h5 a ha⟩⟩
        have h4 := card_le_card h3
        rw [card_mon, card_erase_of_mem (mem_sdiff.1 hxm).1, h6] at h4
        simpa [Nat.multichoose] using h4
      have e5 : 28 ≤ (sh (del S x)).card := by
        have h3 : mon D 3 ⊆ (del (sh S) x).filter (y ∉ ·) := fun m hm => by
          have h4 := (mem_mon.1 hm).2
          exact mem_filter.2 ⟨mem_del.2 ⟨hD.subset hm, fun h => (mem_sdiff.1 hxm).2 (h4 x h)⟩,
            fun h => (mem_sdiff.1 hym).2 (h4 y h)⟩
        have h4 := card_le_card h3
        have h5 := card_filter_add_card_filter_not (s := del (sh S) x) (y ∈ ·)
        have h6' : ((sh S).filter (y ∈ ·)).card = (sh (lk S y)).card := by
          rw [filter_mem_eq, card_map, sh_lk]
        have h7 := card_filter_add_card_filter_not (s := (sh S).filter (y ∈ ·)) (x ∈ ·)
        have h8 : ((sh S).filter (y ∈ ·)).filter (x ∉ ·) = (del (sh S) x).filter (y ∈ ·) := by
          rw [del, filter_comm]
        have h9 : (((sh S).filter (y ∈ ·)).filter (x ∈ ·)).card ≤ 6 := by
          rw [← h6]
          refine (card_le_card fun m hm => ?_).trans
            (card_image_le (s := vs S) (f := fun v => x ::ₘ y ::ₘ {v}))
          rw [mem_filter, mem_filter] at hm
          obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hm.2
          have hyt := (Multiset.mem_cons.1 hm.1.2).resolve_left hxy.symm
          obtain ⟨v, rfl⟩ := eq_pair (by simpa using hS.sh _ hm.1.1) hyt
          exact mem_image.2 ⟨v, vs_of_mem_sh _ hm.1.1 v (by simp), rfl⟩
        rw [h8] at h7
        rw [sh_del hR]
        omega
      have e6 : lam (del S x) = 3 * (sh (del S x)).card - 2 * (sh (sh (del S x))).card := rfl
      omega
    · exfalso
      have e1 : ∀ x ∈ D, (20 : ℤ) ≤ q2 S x := fun x hx => by
        rcases hvb x (hDv hx) with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
          ⟨_, _, _, _, h⟩ <;> omega
      have e2 : ∀ x ∈ vs S \ D, (24 : ℤ) ≤ q2 S x := fun x hx => by
        rcases hfree x hx with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h⟩ <;> omega
      have e3 : D.card • (20 : ℤ) ≤ ∑ x ∈ D, q2 S x := card_nsmul_le_sum _ _ _ e1
      have e4 : (vs S \ D).card • (24 : ℤ) ≤ ∑ x ∈ vs S \ D, q2 S x := card_nsmul_le_sum _ _ _ e2
      have e5 : ∑ x ∈ vs S \ D, q2 S x + ∑ x ∈ D, q2 S x = ∑ x ∈ vs S, q2 S x := sum_sdiff hDv
      rw [nsmul_eq_mul] at e3 e4
      rw [hD.1] at e3
      push_cast at e3
      omega
  · -- Section 7.6
    exfalso
    have hfree := fun x hx => (hvb x hx).resolve_left fun ⟨E, hE, _⟩ => hF ⟨E, hE⟩
    obtain ⟨w, hw⟩ := hR.1
    obtain ⟨x0, hx0⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hS w hw]; omega : 0 < w.card)
    have hx0 : x0 ∈ vs S := mem_vs.2 ⟨w, hw, hx0⟩
    have hge : 5 ≤ (vs S).card := by
      rcases hfree x0 hx0 with ⟨A, hA, -, hc, -⟩ | ⟨A, hA, -, hc, -⟩ | ⟨A, hA, -, hc, -⟩ <;>
      · have := card_le_card hA
        omega
    have key : ∀ c : ℤ, (∀ x ∈ vs S, c ≤ q2 S x) → (vs S).card * c ≤ 150 := fun c hc => by
      have : (vs S).card • c ≤ ∑ x ∈ vs S, q2 S x := card_nsmul_le_sum _ _ _ hc
      rw [nsmul_eq_mul] at this
      omega
    rcases (by omega : (vs S).card = 5 ∨ (vs S).card = 6 ∨ 7 ≤ (vs S).card) with hn | hn | hn
    · have h14 : ∀ x ∈ vs S, 14 ≤ ((sh S ∩ mon (vs S) 3).filter (x ∈ ·)).card := fun x hx => by
        rcases hfree x hx with ⟨A, hA, -, hA5, h14, -⟩ | ⟨A, hA, -, hA6, -⟩ | ⟨A, hA, -, hA7, -⟩
        · obtain rfl := eq_of_subset_of_card_le hA (by omega)
          exact h14
        · have := card_le_card hA; omega
        · have := card_le_card hA; omega
      have e1 : ∀ x ∈ vs S, ((mon (vs S) 3 \ sh S).filter (x ∈ ·)).card ≤ 1 := fun x hx => by
        have h3 : ((mon (vs S) 3).filter (x ∈ ·)).card = 15 := by
          rw [filter_mem_eq, card_map]
          have : lk (mon (vs S) 3) x = mon (vs S) 2 := by
            ext u
            rw [mem_lk, cons_mem_mon]
            exact and_iff_right hx
          rw [this, card_mon, hn]; simp [Nat.multichoose]
        have h4 : (sh S ∩ mon (vs S) 3).filter (x ∈ ·) ∪ (mon (vs S) 3 \ sh S).filter (x ∈ ·) =
            (mon (vs S) 3).filter (x ∈ ·) := by
          rw [← filter_union, inter_comm]
          exact congrArg _ (sup_inf_sdiff _ _)
        have h5 : Disjoint ((sh S ∩ mon (vs S) 3).filter (x ∈ ·))
            ((mon (vs S) 3 \ sh S).filter (x ∈ ·)) :=
          disjoint_filter_filter (disjoint_sdiff.mono_left inter_subset_left)
        have h6 := card_union_of_disjoint h5
        rw [h4, h3] at h6
        have := h14 x hx
        omega
      have e2 : (mon (vs S) 3 \ sh S).card ≤ 5 := by
        have : mon (vs S) 3 \ sh S ⊆
            (vs S).biUnion fun x => (mon (vs S) 3 \ sh S).filter (x ∈ ·) := fun m hm => by
          obtain ⟨h3, h4⟩ := mem_mon.1 (mem_sdiff.1 hm).1
          obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < m.card)
          exact mem_biUnion.2 ⟨a, h4 a ha, mem_filter.2 ⟨hm, ha⟩⟩
        refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 1 e1).trans ?_)
        omega
      have e3 := card_sdiff_add_card_inter (mon (vs S) 3) (sh S)
      rw [card_mon, hn, inter_comm] at e3
      simp only [Nat.multichoose] at e3
      have := h1 _ hn
      omega
    · have := key 26 fun x hx => by
        rcases hfree x hx with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨A, hA, _, h, _⟩
        · omega
        · omega
        · have := card_le_card hA; omega
      rw [hn] at this
      omega
    · have := key 24 fun x hx => by
        rcases hfree x hx with ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨A, hA, _, h, h'⟩ <;>
          omega
      omega

end

/-- Proposition 4. The values are doubled. -/
theorem om_bound (hV : Fintype.card V = 12) (hS : Quartics S) (h1 : HOne S) (h2 : lam S ≤ 75) :
    om S ≤ 0 ∧ (HasRobust S → om S ≤ -3) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨by simp [om], ?_⟩
    rintro ⟨R, h3, h4, -⟩
    exact absurd (subset_empty.1 h3) h4.ne_empty
  have hrec : ∀ T ⊆ S, T.card < S.card → om T ≤ 0 ∧ (HasRobust T → om T ≤ -3) :=
    fun T hT hlt => ih _ (hn ▸ hlt) (hS.mono hT)
      (fun K hK => (card_le_card (inter_subset_inter_right (sh_mono hT))).trans (h1 K hK))
      ((lam_mono (by omega) hS hT).trans h2) rfl
  by_cases hR : Robust S
  · have key : om S ≤ -3 := by
      by_cases hchi : ∀ x ∈ vs S, 1 ≤ chi (lk S x)
      · exact (om_le_of_chi_pos hV hS h1 h2 hR hchi).trans (by norm_num)
      · push Not at hchi
        obtain ⟨x, hx, hx'⟩ := hchi
        have hlt : (del S x).card < S.card := by
          have h3 := card_del_add_lk S x
          have h4 := card_pos.2 (mem_vs_self.1 hx)
          omega
        obtain ⟨h3, h4⟩ := hrec _ (filter_subset _ _) hlt
        exact om_le_of_chi_nonpos hV hS hR x (mem_vs_self.1 hx) (by omega) h3 h4
    exact ⟨by omega, fun _ => key⟩
  · obtain ⟨w, hw, hJ⟩ := exists_private hne hR
    obtain ⟨h3, h4⟩ := hrec _ (erase_subset w S) (card_erase_lt_of_mem hw)
    have h5 := om_le_erase (by omega) hS hw hJ
    refine ⟨h5.trans h3, fun ⟨R, hRS, hRR⟩ => h5.trans (h4 ⟨R, ?_, hRR⟩)⟩
    -- a quartic with a private cubic lies in no robust subset
    refine subset_erase.2 ⟨hRS, fun hwR => ?_⟩
    obtain ⟨m, hm⟩ := nonempty_iff_ne_empty.2 hJ
    obtain ⟨hm1, hm2⟩ := mem_sdiff.1 hm
    obtain ⟨v, hv⟩ := mem_sh.1 hm1
    rw [mem_singleton] at hv
    obtain ⟨v1, v2, hne', h6, h7⟩ := hRR.2 m (mem_sh.2 ⟨v, by rwa [hv]⟩)
    have key : ∀ v', v' ::ₘ m ∈ R → v' = v := fun v' hv' => by
      by_contra hcon
      exact hm2 (mem_sh.2 ⟨v', mem_erase.2 ⟨fun h => hcon (by simpa using h.trans hv.symm),
        hRS hv'⟩⟩)
    exact hne' ((key v1 h6).trans (key v2 h7).symm)

end PureOUnimodality
