import Conjectures.PureOUnimodality.Local
import Conjectures.PureOUnimodality.Small

/-!
# Links in a robust set, and link values at most zero

Sections 5 and 6 of the written proof.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- The link of `x`: the monomials `u` such that `x u` is in `G`. -/
def lk (G : Finset (Multiset V)) (x : V) : Finset (Multiset V) :=
  (G.filter (x ∈ ·)).image fun w => w.erase x

/-- The members not divisible by `x`. -/
def del (G : Finset (Multiset V)) (x : V) : Finset (Multiset V) := G.filter (x ∉ ·)

theorem mem_lk {G : Finset (Multiset V)} {x : V} {u : Multiset V} : u ∈ lk G x ↔ x ::ₘ u ∈ G := by
  simp only [lk, mem_image, mem_filter]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    rwa [Multiset.cons_erase h2]
  · exact fun h => ⟨_, ⟨h, Multiset.mem_cons_self _ _⟩, Multiset.erase_cons_head _ _⟩

theorem mem_del {G : Finset (Multiset V)} {x : V} {u : Multiset V} :
    u ∈ del G x ↔ u ∈ G ∧ x ∉ u := mem_filter

theorem filter_mem_eq (G : Finset (Multiset V)) (x : V) :
    G.filter (x ∈ ·) = (lk G x).map (mulv x) := by
  ext w
  simp only [mem_filter, Finset.mem_map, mem_lk, mulv_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨w.erase x, by rwa [Multiset.cons_erase h2], Multiset.cons_erase h2⟩
  · rintro ⟨u, h, rfl⟩
    exact ⟨h, Multiset.mem_cons_self _ _⟩

theorem card_del_add_lk (G : Finset (Multiset V)) (x : V) :
    G.card = (del G x).card + (lk G x).card := by
  rw [← card_filter_add_card_filter_not (s := G) (x ∈ ·), filter_mem_eq, card_map, add_comm]
  rfl

theorem sh_lk (G : Finset (Multiset V)) (x : V) : sh (lk G x) = lk (sh G) x := by
  ext u
  simp only [mem_sh, mem_lk]
  exact exists_congr fun v => by rw [Multiset.cons_swap]

/-- A variable as a monomial. -/
def sing : V ↪ Multiset V := ⟨fun y => {y}, fun _ _ h => by simpa using h⟩

@[simp] theorem sing_apply (y : V) : sing y = ({y} : Multiset V) := rfl

theorem sh_quads {B : Finset (Multiset V)} (hB : Quads B) :
    sh B = (vs B).map sing := by
  ext u
  simp only [mem_sh, Finset.mem_map, mem_vs, sing_apply]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 (by simpa using hB _ hv : u.card = 1)
    exact ⟨y, ⟨_, hv, by simp⟩, rfl⟩
  · rintro ⟨y, ⟨w, hw, hy⟩, rfl⟩
    obtain ⟨z, rfl⟩ := eq_pair (hB w hw) hy
    exact ⟨z, by rwa [← Multiset.insert_eq_cons, Multiset.pair_comm]⟩

theorem wt_pair (x y : V) : wt ({x, y} : Multiset V) = 6 - if y = x then 1 else 0 := by
  unfold wt
  by_cases h : y = x
  · subst h
    simp
  · have : ({x, y} : Multiset V).toFinset = {x, y} := by ext; simp
    rw [this, card_pair (Ne.symm h)]
    simp [h]

variable {S : Finset (Multiset V)}

theorem Quartics.lk (hS : Quartics S) (x : V) : Cubics (lk S x) := fun u hu => by
  simpa using hS _ (mem_lk.1 hu)

theorem Quartics.sh (hS : Quartics S) : Cubics (sh S) := card_of_mem_sh hS

theorem Quartics.sh_sh (hS : Quartics S) : Quads (PureOUnimodality.sh (PureOUnimodality.sh S)) :=
  card_of_mem_sh hS.sh

/-- `y` is a vertex of the link of `x` when `x y` divides a member of `S`. -/
theorem mem_vs_lk (hS : Quartics S) {x y : V} :
    y ∈ vs (sh (lk S x)) ↔ ({x, y} : Multiset V) ∈ sh (sh S) := by
  have h1 : ({x, y} : Multiset V) ∈ sh (sh S) ↔ ({y} : Multiset V) ∈ sh (sh (lk S x)) := by
    rw [sh_lk, sh_lk, mem_lk]; rfl
  rw [h1, sh_quads (hS.lk x).sh]
  simp

/-- In a robust set every edge of a link lies in two triangles. -/
theorem two_triangles (hR : Robust S) {x : V} {u : Multiset V} (hu : u ∈ sh (lk S x)) :
    ∃ v v', v ≠ v' ∧ v ::ₘ u ∈ lk S x ∧ v' ::ₘ u ∈ lk S x := by
  rw [sh_lk, mem_lk] at hu
  obtain ⟨v, v', h1, h2, h3⟩ := hR.2 _ hu
  refine ⟨v, v', h1, ?_, ?_⟩ <;> rwa [mem_lk, Multiset.cons_swap]

theorem edge_of_triangle {Γ : Finset (Multiset V)} {v y z : V} (h : v ::ₘ {y, z} ∈ Γ) :
    v ∈ nb (sh Γ) y := by
  rw [mem_nb, mem_sh]
  refine ⟨z, ?_⟩
  simp only [Multiset.insert_eq_cons] at h ⊢
  rw [Multiset.cons_swap z y, ← Multiset.insert_eq_cons z, Multiset.pair_comm,
    Multiset.insert_eq_cons, Multiset.cons_swap]
  exact h

theorem two_le_dg (hS : Quartics S) (hR : Robust S) {x y : V} (hy : y ∈ vs (sh (lk S x))) :
    2 ≤ dg (sh (lk S x)) y := by
  obtain ⟨u, hu, hyu⟩ := mem_vs.1 hy
  obtain ⟨z, rfl⟩ := eq_pair ((hS.lk x).sh _ hu) hyu
  obtain ⟨v, v', h1, h2, h3⟩ := two_triangles hR hu
  rw [dg_eq (hS.lk x).sh]
  exact one_lt_card.2 ⟨v, edge_of_triangle h2, v', edge_of_triangle h3, h1⟩

theorem three_le_dg (hS : Quartics S) (hR : Robust S) {x y : V} (hy : y ∈ vs (sh (lk S x)))
    (hl : loops (sh (lk S x)) = 0) : 3 ≤ dg (sh (lk S x)) y := by
  obtain ⟨u, hu, hyu⟩ := mem_vs.1 hy
  obtain ⟨z, rfl⟩ := eq_pair ((hS.lk x).sh _ hu) hyu
  obtain ⟨v, v', h1, h2, h3⟩ := two_triangles hR hu
  have key : ∀ w, w ::ₘ {y, z} ∈ lk S x → w ≠ z := by
    rintro w hw rfl
    have hw' : ({w, w} : Multiset V) ∈ sh (lk S x) := mem_sh.2 ⟨y, by
      simp only [Multiset.insert_eq_cons] at hw ⊢
      rwa [Multiset.cons_swap]⟩
    rw [loops, card_eq_zero] at hl
    have : ({w, w} : Multiset V) ∈ (sh (lk S x)).filter fun u => u.toFinset.card = 1 :=
      mem_filter.2 ⟨hw', by simp⟩
    rw [hl] at this
    simp at this
  rw [dg_eq (hS.lk x).sh]
  exact two_lt_card.2 ⟨v, edge_of_triangle h2, v', edge_of_triangle h3, z, mem_nb.2 hu,
    h1, key v h2, key v' h3⟩

/-- Inequality (4), in the form in which it is used. -/
theorem link_edges (hS : Quartics S) (hR : Robust S) {x : V} (hne : (lk S x).Nonempty) :
    2 * (vs (sh (lk S x))).card + 1 ≤ 2 * (sh (lk S x)).card := by
  have h1 := sum_dg (hS.lk x).sh
  obtain ⟨y, hy⟩ := vs_nonempty (hS.lk x) hne
  have h0 := card_pos.2 ⟨y, hy⟩
  rcases Nat.eq_zero_or_pos (loops (sh (lk S x))) with hl | hl
  · have h2 := card_nsmul_le_sum (vs (sh (lk S x))) (fun y => (dg (sh (lk S x)) y : ℤ)) 3
      fun y hy => by exact_mod_cast three_le_dg hS hR hy hl
    rw [nsmul_eq_mul] at h2
    omega
  · have h2 := card_nsmul_le_sum (vs (sh (lk S x))) (fun y => (dg (sh (lk S x)) y : ℤ)) 2
      fun y hy => by exact_mod_cast two_le_dg hS hR hy
    rw [nsmul_eq_mul] at h2
    omega

section removal

variable {x : V}

theorem del_sh_subset {G : Finset (Multiset V)} : sh (del G x) ⊆ del (sh G) x := fun _ hu =>
  mem_del.2 ⟨sh_mono (filter_subset _ _) hu, not_mem_of_mem_sh_filter hu⟩

theorem sh_del (hR : Robust S) : sh (del S x) = del (sh S) x := by
  refine del_sh_subset.antisymm fun u hu => ?_
  obtain ⟨h1, h2⟩ := mem_del.1 hu
  obtain ⟨v, v', hne, h3, h4⟩ := hR.2 u h1
  have key : ∀ w, w ::ₘ u ∈ S → x ≠ w → u ∈ sh (del S x) := fun w hw hxw =>
    mem_sh.2 ⟨w, mem_del.2 ⟨hw, by simp [hxw, h2]⟩⟩
  by_cases h : x = v
  · exact key v' h4 (h ▸ hne)
  · exact key v h3 h

theorem sh_sh_del (hR : Robust S) : sh (sh (del S x)) = del (sh (sh S)) x := by
  rw [sh_del hR]
  refine del_sh_subset.antisymm fun u hu => ?_
  obtain ⟨h1, h2⟩ := mem_del.1 hu
  obtain ⟨t, ht⟩ := mem_sh.1 h1
  have key : ∀ w, w ::ₘ u ∈ sh S → x ≠ w → u ∈ sh (del (sh S) x) := fun w hw hxw =>
    mem_sh.2 ⟨w, mem_del.2 ⟨hw, by simp [hxw, h2]⟩⟩
  by_cases h : x = t
  · subst h
    obtain ⟨v, v', hne, h3, h4⟩ := hR.2 _ ht
    have h5 : ∀ w, w ::ₘ x ::ₘ u ∈ S → w ::ₘ u ∈ sh S := fun w hw =>
      mem_sh.2 ⟨x, by rwa [Multiset.cons_swap]⟩
    by_cases h : x = v
    · exact key v' (h5 _ h4) (h ▸ hne)
    · exact key v (h5 _ h3) h
  · exact key t ht h

theorem card_vs_lk (hS : Quartics S) : (vs (sh (lk S x))).card = (lk (sh (sh S)) x).card := by
  rw [← sh_lk, ← sh_lk, sh_quads (hS.lk x).sh, card_map]

/-- Formula (5) for `λ`. -/
theorem lam_del (hS : Quartics S) (hR : Robust S) (x : V) : lam S = lam (del S x) +
    3 * (sh (lk S x)).card - 2 * (vs (sh (lk S x))).card := by
  rw [lam, lam, sh_sh_del hR, sh_del hR, card_vs_lk hS, sh_lk, card_del_add_lk (sh S) x,
    card_del_add_lk (sh (sh S)) x]
  push_cast
  ring

/-- Formula (5) for `ω`, doubled. -/
theorem om_del (hS : Quartics S) (hR : Robust S) (x : V) : om S = om (del S x) +
    2 * chi (lk S x) - if x ∈ vs (sh (lk S x)) then 1 else 0 := by
  have h1 : ∑ u ∈ sh (sh S), wt u = ∑ u ∈ del (sh (sh S)) x, wt u +
      (6 * (vs (sh (lk S x))).card - if x ∈ vs (sh (lk S x)) then 1 else 0) := by
    rw [← sum_filter_add_sum_filter_not (sh (sh S)) (x ∈ ·), filter_mem_eq, sum_map, ← sh_lk,
      ← sh_lk, sh_quads (hS.lk x).sh, sum_map, add_comm]
    congr 1
    have : ∀ y : V, wt (x ::ₘ ({y} : Multiset V)) = 6 - if y = x then 1 else 0 := wt_pair x
    simp only [mulv_apply, sing_apply, this, sum_sub_distrib, sum_const,
      sum_ite_eq', nsmul_eq_mul]
    ring
  rw [om, om, sh_sh_del hR, sh_del hR, h1, chi, card_del_add_lk (sh S) x, card_del_add_lk S x,
    ← sh_lk]
  push_cast
  ring

end removal

theorem multichoose_two (d : ℕ) : 2 * d.multichoose 2 = d * (d + 1) := by
  rw [Nat.multichoose_eq, show d + 2 - 1 = d + 1 by omega, Nat.choose_two_right,
    Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self d).two_dvd)]
  simp [mul_comm]

variable [Fintype V]

/-- The triangles of a core that avoid `x` outnumber their edges (Section 6, Case 3). -/
theorem core_del (hV : Fintype.card V = 12) {Γ : Finset (Multiset V)} (h : Good Γ)
    (hne : Γ.Nonempty) (h0 : 0 ≤ chi Γ) (x : V) :
    (sh (del Γ x)).card + 1 ≤ (del Γ x).card := by
  have ha4 := h.card_ge hne
  have ha : (vs (sh Γ)).card ≤ 12 := hV ▸ card_le_univ _
  have h1 := h.two_mul
  by_cases hx : x ∈ vs (sh Γ)
  · have e1 := card_filter_add_card_filter_not (s := Γ) (x ∈ ·)
    have e2 := card_filter_add_card_filter_not (s := sh Γ) (x ∈ ·)
    have e3 : (sh (del Γ x)).card ≤ ((sh Γ).filter (x ∉ ·)).card := card_le_card del_sh_subset
    have e4 := card_at_le h.cubics x
    have e5 := h.four x hx
    have e6 : dg (sh Γ) x ≤ 12 := by
      rw [dg_eq h.cubics.sh, ← hV]; exact card_le_univ _
    -- the degrees of the other vertices
    have e7 : 4 * ((vs (sh Γ)).card : ℤ) - 4 + dg (sh Γ) x + loops (sh Γ) ≤ 2 * (sh Γ).card := by
      have h2 := sum_dg h.cubics.sh
      rw [← add_sum_erase _ _ hx] at h2
      have h3 := card_nsmul_le_sum ((vs (sh Γ)).erase x) (fun y => (dg (sh Γ) y : ℤ)) 4
        fun y hy => by exact_mod_cast h.four y (mem_erase.1 hy).2
      have h4 := card_erase_add_one hx
      rw [nsmul_eq_mul] at h3
      omega
    -- the triangles at `x` correspond to edges
    have e8 : (Γ.filter (x ∈ ·)).card ≤ (sh Γ).card := by
      rw [filter_mem_eq, card_map]
      exact card_le_card fun _ hu => mem_sh.2 ⟨x, mem_lk.1 hu⟩
    have e9 : loops (sh Γ) = 0 → (Γ.filter (x ∈ ·)).card ≤ ((sh Γ).filter (x ∉ ·)).card := by
      intro hl
      rw [filter_mem_eq, card_map]
      refine card_le_card fun u hu => ?_
      have hu := mem_lk.1 hu
      refine mem_filter.2 ⟨mem_sh.2 ⟨x, hu⟩, fun hxu => ?_⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hxu
      obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (by simpa using h.cubics _ hu : t.card = 1)
      have hxx : ({x, x} : Multiset V) ∈ sh Γ := mem_sh.2 ⟨z, by
        simp only [Multiset.insert_eq_cons]
        rw [Multiset.cons_swap, ← Multiset.insert_eq_cons z, Multiset.pair_comm]
        exact hu⟩
      rw [loops, card_eq_zero] at hl
      have : ({x, x} : Multiset V) ∈ (sh Γ).filter fun u => u.toFinset.card = 1 :=
        mem_filter.2 ⟨hxx, by simp⟩
      rw [hl] at this
      simp at this
    have e10 := multichoose_two (dg (sh Γ) x)
    change (sh (del Γ x)).card + 1 ≤ (Γ.filter (x ∉ ·)).card
    unfold chi at h0
    change dg (sh Γ) x + _ = _ at e2
    generalize dg (sh Γ) x = d at *
    generalize d.multichoose 2 = t at *
    interval_cases d <;> omega
  · have : del Γ x = Γ := filter_true_of_mem fun γ hγ hxγ => by
      have := erase_mem_mon h.cubics hγ hxγ
      rw [mem_mon] at this
      obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < (γ.erase x).card)
      exact hx (mem_nb_mem_vs (mem_nb_comm.1 (this.2 z hz)))
    rw [this]
    unfold chi at h0
    omega

theorem IsCore.good {Γ Γ' : Finset (Multiset V)} (hΓ : Cubics Γ) (h : IsCore Γ Γ') : Good Γ' :=
  ⟨hΓ.mono h.sub, h.four⟩

/-- Section 6: a robust set with a link value at most zero. -/
theorem om_le_of_chi_nonpos (hV : Fintype.card V = 12) (hS : Quartics S) (hR : Robust S) (x : V)
    (hne : (lk S x).Nonempty) (hchi : chi (lk S x) ≤ 0) (h1 : om (del S x) ≤ 0)
    (h2 : HasRobust (del S x) → om (del S x) ≤ -3) : om S ≤ -3 := by
  have h3 := om_del hS hR x
  by_cases hr : HasRobust (del S x)
  · have := h2 hr
    split_ifs at h3 <;> omega
  have hdel : Quartics (del S x) := hS.mono (filter_subset _ _)
  have h4 := om_le_of_peelable (by omega) hdel hr
  by_cases hx : x ∈ vs (sh (lk S x))
  · rw [ite_eq_left hx] at h3
    rcases hchi.lt_or_eq with h | h
    · omega
    obtain ⟨Γ, hc⟩ := exists_core (hS.lk x) hne (fun y hy => two_le_dg hS hR hy) h.ge
    have h5 := core_del hV (hc.good (hS.lk x)) hc.ne (h ▸ hc.le) x
    have h6 := h4 (del Γ x) fun γ hγ => by
      rw [mem_del] at hγ
      rw [sh_del hR, mem_del]
      exact ⟨mem_sh.2 ⟨x, mem_lk.1 (hc.sub hγ.1)⟩, hγ.2⟩
    omega
  · rw [ite_eq_right hx] at h3
    have h5 := h4 (lk S x) fun γ hγ => by
      rw [sh_del hR, mem_del]
      refine ⟨mem_sh.2 ⟨x, mem_lk.1 hγ⟩, fun hxγ => hx ?_⟩
      have := erase_mem_mon (hS.lk x) hγ hxγ
      rw [mem_mon] at this
      obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < (γ.erase x).card)
      exact mem_nb_mem_vs (mem_nb_comm.1 (this.2 z hz))
    have h6 := link_edges hS hR hne
    unfold chi at h3
    omega

end PureOUnimodality
