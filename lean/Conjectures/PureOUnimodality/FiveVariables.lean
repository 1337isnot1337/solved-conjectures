import Conjectures.PureOUnimodality.Loads
import Conjectures.PureOUnimodality.Variables

/-!
# Few cubics on five variables

Lemma 2 of the written proof: if there are more quadrics than cubics and more quartics than cubics,
then at most `29` of the `35` cubics on any five of the twelve variables are divisors.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- The seven types of cubics with an outer variable. -/
theorem cubic_types {K : Finset V} {m : Multiset V} (hm : m.card = 3) (ho : oc K m ≠ 0) :
    (∃ y z t, y ∉ K ∧ z ∉ K ∧ t ∉ K ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t ∧ m = {y, z, t}) ∨
    (∃ y z, y ∉ K ∧ z ∉ K ∧ y ≠ z ∧ m = {y, y, z}) ∨
    (∃ y, y ∉ K ∧ m = {y, y, y}) ∨
    (∃ a y, a ∈ K ∧ y ∉ K ∧ m = {a, y, y}) ∨
    (∃ y a b, y ∉ K ∧ a ∈ K ∧ b ∈ K ∧ a ≠ b ∧ m = {y, a, b}) ∨
    (∃ y a, y ∉ K ∧ a ∈ K ∧ m = {y, a, a}) ∨
    ∃ a y z, a ∈ K ∧ y ∉ K ∧ z ∉ K ∧ y ≠ z ∧ m = {a, y, z} := by
  have h1 := Multiset.filter_add_not (· ∈ K) m
  have hin : ∀ v ∈ m.filter (· ∈ K), v ∈ K := fun v hv => (Multiset.mem_filter.1 hv).2
  have hout : ∀ v ∈ m.filter (· ∉ K), v ∉ K := fun v hv => (Multiset.mem_filter.1 hv).2
  have h2 := congrArg Multiset.card h1
  rw [Multiset.card_add, hm] at h2
  unfold oc at ho
  generalize m.filter (· ∈ K) = i at *
  generalize m.filter (· ∉ K) = o at *
  rcases (by omega : o.card = 1 ∨ o.card = 2 ∨ o.card = 3) with h | h | h
  · obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 h
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 (by omega : i.card = 2)
    rw [add_comm, Multiset.singleton_add] at h1
    by_cases hab : a = b
    · subst hab
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨y, a, hout y (by simp), hin a (by simp), h1.symm⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨y, a, b, hout y (by simp), hin a (by simp), hin b (by simp), hab, h1.symm⟩))))
  · obtain ⟨y, z, rfl⟩ := Multiset.card_eq_two.1 h
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 (by omega : i.card = 1)
    rw [Multiset.singleton_add] at h1
    by_cases hyz : y = z
    · subst hyz
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, y, hin a (by simp), hout y (by simp), h1.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨a, y, z, hin a (by simp), hout y (by simp), hout z (by simp), hyz, h1.symm⟩)))))
  · obtain ⟨y, z, t, rfl⟩ := Multiset.card_eq_three.1 h
    obtain rfl := Multiset.card_eq_zero.1 (by omega : i.card = 0)
    rw [zero_add] at h1
    have hy := hout y (by simp)
    have hz := hout z (by simp)
    have ht := hout t (by simp)
    by_cases h3 : y = z
    · subst h3
      by_cases h4 : y = t
      · subst h4
        exact Or.inr (Or.inr (Or.inl ⟨y, hy, h1.symm⟩))
      · exact Or.inr (Or.inl ⟨y, t, hy, ht, h4, h1.symm⟩)
    · by_cases h4 : y = t
      · subst h4
        refine Or.inr (Or.inl ⟨y, z, hy, hz, h3, ?_⟩)
        rw [← h1, Multiset.pair_comm z y]
      · by_cases h5 : z = t
        · subst h5
          refine Or.inr (Or.inl ⟨z, y, hz, hy, Ne.symm h3, ?_⟩)
          rw [← h1, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_swap,
            ← Multiset.insert_eq_cons y, Multiset.pair_comm]
          rfl
        · exact Or.inl ⟨y, z, t, hy, hz, ht, h3, h4, h5, h1.symm⟩

variable [Fintype V] {K : Finset V} {Z Q : Finset (Multiset V)}

/-- The cubic from which `m` takes over a surplus: the product of the variables of `m` and `Xs Q m`. -/
def giver (Q : Finset (Multiset V)) (m : Multiset V) : Multiset V := (m + (Xs Q m).val).dedup

theorem giver_eq {p q r : V} {m : Multiset V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : ∀ v, (v ∈ m ∨ v ∈ Xs Q m) ↔ v = p ∨ v = q ∨ v = r) : giver Q m = {p, q, r} := by
  refine (Multiset.Nodup.ext (Multiset.nodup_dedup _) ?_).2 fun v => ?_
  · simp [hpq, hpr, hqr]
  · rw [Multiset.mem_dedup, Multiset.mem_add, mem_val, h]
    simp

theorem eq_pair_of_subset {X : Finset V} {p q : V} (h : ∀ v ∈ X, v = p ∨ v = q)
    (hc : 2 ≤ X.card) : X = {p, q} :=
  eq_of_subset_of_card_le (fun v hv => by simpa using h v hv) (card_le_two.trans hc)

section
variable (hZ : ∀ m ∈ sh Q, oc K m = 0 → sh {m} ⊆ Z) (h2 : ∀ m ∈ Tc K Q, 2 ≤ (Xs Q m).card)
include hZ h2

theorem cons_triple (v p q : V) : v ::ₘ ({p, q} : Multiset V) = {v, p, q} := rfl

/-- The load of `a y z` when `Xs` is `{y, z}`. -/
theorem transfer_yz {a y z : V} (ha : a ∈ K) (hy : y ∉ K) (hz : z ∉ K) (hyz : y ≠ z)
    (hm : ({a, y, z} : Multiset V) ∈ Tc K Q) (hX : Xs Q {a, y, z} = {y, z}) :
    load K Z Q {a, y, z} ≤ 7 ∨
      ∃ m' ∈ Tc K Q, load K Z Q m' ≤ 19 / 3 ∧ giver Q m' = {a, y, z} := by
  have hay : a ≠ y := fun h => hy (h ▸ ha)
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  have hzQ : z ::ₘ ({a, y, y} : Multiset V) ∈ Q := by
    have : y ∈ Xs Q {a, y, z} := by rw [hX]; simp
    rw [mem_Xs] at this
    convert this using 1
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hm' : ({a, y, y} : Multiset V) ∈ Tc K Q := mem_filter.2 ⟨mem_sh.2 ⟨z, hzQ⟩, by
    rw [oc_triple]; simp [hy]⟩
  by_cases hv : ∃ v ∈ Xs Q {a, y, y}, v ≠ y ∧ v ≠ z
  · left
    obtain ⟨v, hv, hvy, hvz⟩ := hv
    have h0 := load_ayz_le hZ le_rfl (by norm_num) ha hy hz hyz hm (by rw [hX, card_pair hyz])
    have p1 := part_le_succ hZ hm (v := a) (by simp) (by rw [hX]; simp [hay, haz])
    have p2 := part_le_card hZ hm (v := y) (by simp) (by rw [hX, card_pair hyz]; omega)
    have p3 : part K Z Q (z ::ₘ {a, y}) z ≤ (gam K {a, y} : ℚ) / ({z, y, v} : Finset V).card := by
      refine part_le hZ ⟨z, by simp⟩ fun hu w hw => ?_
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · convert hm using 1
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
      · convert hm' using 1
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
      · refine cons_mem_Tc hZ hu (v := y) ?_
        rw [mem_Xs] at hv
        convert hv using 1
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
    have he : z ::ₘ ({a, y} : Multiset V) = {a, y, z} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      ac_rfl
    rw [he, card_eq_three.2 ⟨z, y, v, hyz.symm, hvz.symm, hvy.symm, rfl⟩, gam_pair] at p3
    rw [erase_1, gam_pair, hX, card_pair hyz] at p1
    rw [erase_2, gam_pair, hX, card_pair hyz] at p2
    simp only [hy, ha, hz, hay, haz, hyz, ite_false, ite_true] at p1 p2 p3
    have e1 : a ∉ Xs Q {a, y, z} := by rw [hX]; simp [hay, haz]
    have e2 : y ∈ Xs Q {a, y, z} := by rw [hX]; simp
    have e3 : z ∈ Xs Q {a, y, z} := by rw [hX]; simp
    rw [ite_eq_right e1, ite_eq_left e2, ite_eq_left e3] at h0
    norm_num [-Multiset.insert_eq_cons] at h0 p1 p2 p3
    linarith
  · right
    push Not at hv
    have hX' : Xs Q {a, y, y} = {y, z} := eq_pair_of_subset
      (fun v h => (em (v = y)).imp id (hv v h)) (h2 _ hm')
    refine ⟨_, hm', ?_, giver_eq hay haz hyz fun v => ?_⟩
    · refine ((load_ayy hZ le_rfl (by norm_num) ha hy hm' (by rw [hX', card_pair hyz])).2 ?_
        rfl).trans (by norm_num)
      rw [hX']; simp [hay, haz]
    · rw [hX']
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, mem_insert,
        mem_singleton]
      tauto

/-- The load of `a y z` when `Xs` is `{a, y}`. -/
theorem transfer_ay {a y z : V} (ha : a ∈ K) (hy : y ∉ K) (hz : z ∉ K) (hyz : y ≠ z)
    (hm : ({a, y, z} : Multiset V) ∈ Tc K Q) (hX : Xs Q {a, y, z} = {a, y}) :
    load K Z Q {a, y, z} ≤ 7 ∨
      ∃ m' ∈ Tc K Q, load K Z Q m' ≤ 19 / 3 ∧ giver Q m' = {a, y, z} := by
  have hay : a ≠ y := fun h => hy (h ▸ ha)
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  have haQ : a ::ₘ ({y, y, z} : Multiset V) ∈ Q := by
    have : y ∈ Xs Q {a, y, z} := by rw [hX]; simp
    rw [mem_Xs] at this
    convert this using 1
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hm' : ({y, y, z} : Multiset V) ∈ Tc K Q := mem_filter.2 ⟨mem_sh.2 ⟨a, haQ⟩, by
    rw [oc_triple]; simp [hy]⟩
  by_cases hv : ∃ v ∈ Xs Q {y, y, z}, v ≠ a ∧ v ≠ y
  · left
    obtain ⟨v, hv, hva, hvy⟩ := hv
    have h0 := load_ayz_le hZ le_rfl (by norm_num) ha hy hz hyz hm (by rw [hX, card_pair hay])
    have p3 := part_le_succ hZ hm (v := z) (by simp) (by rw [hX]; simp [haz.symm, hyz.symm])
    have p2 := part_le_card hZ hm (v := y) (by simp) (by rw [hX, card_pair hay]; omega)
    have p1 : part K Z Q (a ::ₘ {y, z}) a ≤ (gam K {y, z} : ℚ) / ({a, y, v} : Finset V).card := by
      refine part_le hZ ⟨a, by simp⟩ fun hu w hw => ?_
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hm
      · exact hm'
      · refine cons_mem_Tc hZ hu (v := y) ?_
        rw [mem_Xs] at hv
        convert hv using 1
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
        ac_rfl
    rw [cons_triple hZ h2, card_eq_three.2 ⟨a, y, v, hay, hva.symm, hvy.symm, rfl⟩, gam_pair] at p1
    rw [erase_3, gam_pair, hX, card_pair hay] at p3
    rw [erase_2, gam_pair, hX, card_pair hay] at p2
    simp only [hy, ha, hz, hay, haz, hyz, ite_false, ite_true] at p1 p2 p3
    have e1 : a ∈ Xs Q {a, y, z} := by rw [hX]; simp
    have e2 : y ∈ Xs Q {a, y, z} := by rw [hX]; simp
    have e3 : z ∉ Xs Q {a, y, z} := by rw [hX]; simp [haz.symm, hyz.symm]
    rw [ite_eq_left e1, ite_eq_left e2, ite_eq_right e3] at h0
    norm_num [-Multiset.insert_eq_cons] at h0 p1 p2 p3
    linarith
  · right
    push Not at hv
    have hX' : Xs Q {y, y, z} = {a, y} := eq_pair_of_subset
      (fun v h => (em (v = a)).imp id (hv v h)) (h2 _ hm')
    refine ⟨_, hm', ?_, giver_eq hay haz hyz fun v => ?_⟩
    · exact (load_yyz hZ le_rfl (by norm_num) hy hz hyz hm' (by rw [hX', card_pair hay])).trans
        (by norm_num)
    · rw [hX']
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, mem_insert,
        mem_singleton]
      tauto

/-- The second case of the induction for inequality (1). -/
theorem charge_two (hV : Fintype.card V = 12) (hK : K.card = 5) (hQ : Quartics Q)
    (ho : ∀ w ∈ Q, oc K w ≠ 0) :
    ∑ u ∈ Nq K Z Q, gam K u + Q.card ≤ 7 * (Tc K Q).card := by
  have key := sum_le_of_transfer (Tc K Q) (load K Z Q) (giver Q) fun m hm => by
    have h3 := h2 m hm
    have h4 : (Xs Q m).card ≤ 12 := hV ▸ card_le_univ _
    obtain ⟨h5, h6⟩ := mem_filter.1 hm
    rcases cubic_types (hQ.sh m h5) h6 with ⟨y, z, t, hy, hz, ht, hyz, hyt, hzt, rfl⟩ |
      ⟨y, z, hy, hz, hyz, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨a, y, ha, hy, rfl⟩ |
      ⟨y, a, b, hy, ha, hb, hab, rfl⟩ | ⟨y, a, hy, ha, rfl⟩ | ⟨a, y, z, ha, hy, hz, hyz, rfl⟩
    · exact Or.inl (load_yzt hZ h3 h4 hy hz ht hyz hyt hzt hm rfl)
    · exact Or.inl ((load_yyz hZ h3 h4 hy hz hyz hm rfl).trans (by norm_num))
    · exact Or.inl (load_yyy hZ h3 h4 hy hm rfl)
    · exact Or.inl ((load_ayy hZ h3 h4 ha hy hm rfl).1.trans (by norm_num))
    · exact Or.inl (load_yab hZ h3 h4 hy ha hb hab hm rfl)
    · exact Or.inl (load_yaa hZ h3 h4 (by rw [card_compl, hV, hK]) hy ha hm rfl)
    · rcases load_ayz hZ h3 h4 ha hy hz hyz hm rfl with h | ⟨h, -, h7 | h7 | h7⟩
      · exact Or.inl h
      · exact (transfer_yz hZ h2 ha hy hz hyz hm h7).imp id fun h8 => ⟨h, h8⟩
      · exact (transfer_ay hZ h2 ha hy hz hyz hm h7).imp id fun h8 => ⟨h, h8⟩
      · rw [Multiset.pair_comm y z] at hm h7 h ⊢
        exact (transfer_ay hZ h2 ha hz hy hyz.symm hm h7).imp id fun h8 => ⟨h, h8⟩
  rw [sum_load hQ ho] at key
  exact_mod_cast key

end

/-- Inequality (1). -/
theorem charge (hV : Fintype.card V = 12) (hK : K.card = 5) (hQ : Quartics Q)
    (ho : ∀ w ∈ Q, oc K w ≠ 0) (hZ : ∀ m ∈ sh Q, oc K m = 0 → sh {m} ⊆ Z) :
    ∑ u ∈ Nq K Z Q, gam K u + Q.card ≤ 7 * (Tc K Q).card := by
  induction hn : Q.card using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
  by_cases h2 : ∀ m ∈ Tc K Q, 2 ≤ (Xs Q m).card
  · exact hn ▸ charge_two hZ h2 hV hK hQ ho
  push Not at h2
  obtain ⟨m, hm, hlt⟩ := h2
  obtain ⟨v, hv⟩ := mem_sh.1 (mem_filter.1 hm).1
  have hJ : Tc K Q \ Tc K (Q.erase (v ::ₘ m)) ≠ ∅ := by
    refine nonempty_iff_ne_empty.1 ⟨m, mem_sdiff.2 ⟨hm, fun h => ?_⟩⟩
    obtain ⟨v', hv'⟩ := mem_sh.1 (mem_filter.1 h).1
    rw [mem_erase] at hv'
    have : 1 < (Xs Q m).card := one_lt_card.2 ⟨v, mem_Xs.2 hv, v', mem_Xs.2 hv'.2,
      fun h => hv'.1 (by rw [h])⟩
    omega
  have h3 := charge_step (by omega) hQ hZ hv hJ
  have h4 := ih _ (hn ▸ card_erase_lt_of_mem hv) (hQ.mono (erase_subset _ _))
    (fun w hw => ho w (mem_of_mem_erase hw))
    (fun m hm => hZ m (sh_mono (erase_subset _ _) hm)) rfl
  omega

omit [Fintype V] in
/-- Each of at most five cubics excludes five quartics, and two cubics exclude a common one at
most once. -/
theorem card_excluded {K : Finset V} (hK : K.card = 5) {M : Finset (Multiset V)}
    (hM : ∀ m ∈ M, m.card = 3) :
    5 * M.card ≤ (M.biUnion (up K)).card + M.card.choose 2 := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert u M hu ih =>
  have ih := ih fun m hm => hM m (mem_insert_of_mem hm)
  have hu3 := hM u (mem_insert_self _ _)
  have h1 : (up K u ∩ M.biUnion (up K)).card ≤ M.card := by
    refine card_le_card_of_surjOn (fun u' => u ∪ u') fun m hm => ?_
    rw [mem_coe, mem_inter, mem_biUnion] at hm
    obtain ⟨hm1, u', hu', hm2⟩ := hm
    exact ⟨u', hu', (common_multiple hu3 (hM u' (mem_insert_of_mem hu')) (fun h => hu (h ▸ hu'))
      (by rw [card_of_mem_up hm1, hu3]) (le_of_mem_up hm1) (le_of_mem_up hm2)).symm⟩
  rw [biUnion_insert, card_insert_of_notMem hu, choose_two_succ]
  have h4 := card_union_add_card_inter (up K u) (M.biUnion (up K))
  rw [card_up, hK] at h4
  omega

theorem mon_iff_oc {K : Finset V} {k : ℕ} {m : Multiset V} (hm : m.card = k) :
    m ∈ mon K k ↔ oc K m = 0 := by
  rw [mem_mon, oc_eq_zero, and_iff_right hm]

/-- Lemma 2. -/
theorem hOne_of_card (hV : Fintype.card V = 12) {S : Finset (Multiset V)} (hS : Quartics S)
    (hp : (sh S).card < (sh (sh S)).card) (hs : (sh S).card < S.card) : HOne S := by
  intro K hK
  by_contra! hlt
  set CK := sh S ∩ mon K 3 with hCK
  set PK := sh CK with hPK
  set Q := S.filter (oc K · ≠ 0) with hQd
  have hQ : Quartics Q := hS.mono (filter_subset _ _)
  have hCK' : CK = (sh S).filter (oc K · = 0) := by
    ext m
    rw [hCK, mem_inter, mem_filter]
    exact and_congr_right fun h => mon_iff_oc (hS.sh m h)
  have hT : Tc K Q = (sh S).filter (oc K · ≠ 0) := by
    ext m
    simp only [Tc, mem_filter, mem_sh]
    refine and_congr_left fun h => exists_congr fun v => ?_
    rw [hQd, mem_filter, oc_cons]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', by omega⟩⟩
  have hN : Nq K PK Q = sh (sh S) \ PK := by
    have h1 : sh S = CK ∪ Tc K Q := by
      rw [hCK', hT, filter_union_filter_not_eq]
    rw [Nq]
    conv_rhs => rw [h1, sh_union, union_sdiff_left]
  have hmain := charge (Z := PK) hV hK hQ (fun w hw => (mem_filter.1 hw).2) fun m hm h0 =>
    sh_mono (singleton_subset_iff.2 (by
      rw [hCK', mem_filter]; exact ⟨sh_mono (filter_subset _ _) hm, h0⟩))
  rw [hN, hT] at hmain
  -- counting
  have c1 := card_filter_add_card_filter_not (s := sh S) (oc K · = 0)
  rw [← hCK'] at c1
  have c2 := card_filter_add_card_filter_not (s := S) (oc K · = 0)
  have hPs : PK ⊆ sh (sh S) := sh_mono inter_subset_left
  have c3 := card_sdiff_add_card_eq_card hPs
  have hPm : PK ⊆ mon K 2 := by
    have : K.Nonempty := card_pos.1 (by omega)
    rw [← sh_mon this 2]
    exact sh_mono inter_subset_right
  have c4 := card_sdiff_add_card_eq_card hPm
  rw [card_mon, hK] at c4
  have hKc : (Kᶜ).card = 7 := by rw [card_compl, hV, hK]
  -- quadrics whose charge is less than six
  have c5 : 6 * (sh (sh S) \ PK).card ≤ ∑ u ∈ sh (sh S) \ PK, gam K u + 70 +
      6 * (mon K 2 \ PK).card := by
    have h1 : ∀ u ∈ sh (sh S) \ PK, 6 ≤ gam K u + ((if u ∈ mon Kᶜ 2 then
        (if u.toFinset.card = 1 then 1 else 3) else 0) + if u ∈ mon K 2 \ PK then 6 else 0) :=
      fun u hu => by
        obtain ⟨h2, h3⟩ := mem_sdiff.1 hu
        have hu2 := hS.sh_sh u h2
        by_cases h0 : oc K u = 0
        · rw [ite_eq_left (mem_sdiff.2 ⟨(mon_iff_oc hu2).2 h0, h3⟩)]
          omega
        · by_cases h1 : oc K u = 1
          · rw [gam, ite_eq_left h1]; omega
          · have h4 : u ∈ mon Kᶜ 2 := by
              refine mem_mon.2 ⟨hu2, fun a ha => mem_compl.2 fun haK => ?_⟩
              obtain ⟨z, rfl⟩ := eq_pair hu2 ha
              have : oc K ({a, z} : Multiset V) ≤ 1 := by
                rw [Multiset.insert_eq_cons, oc_cons, ← Multiset.cons_zero, oc_cons]
                simp only [haK, ite_true]
                split_ifs <;> simp [oc]
              omega
            rw [ite_eq_left h4, gam, ite_eq_right h1, ite_eq_right h0]
            split_ifs <;> omega
    have h2 := sum_le_sum h1
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib] at h2
    have h3 : ∑ u ∈ sh (sh S) \ PK, (if u ∈ mon Kᶜ 2 then
        (if u.toFinset.card = 1 then 1 else 3) else 0) ≤ 70 := by
      rw [← sum_filter]
      refine (sum_le_sum_of_subset (fun u hu => (mem_filter.1 hu).2 :
        _ ⊆ mon Kᶜ 2)).trans ?_
      have h4 : 7 ≤ ((mon Kᶜ 2).filter fun u => u.toFinset.card = 1).card := by
        rw [← hKc]
        refine card_le_card_of_injOn (fun x => {x, x}) (fun x hx => ?_) fun a _ b _ h => ?_
        · have hx : x ∈ Kᶜ := hx
          exact mem_filter.2 ⟨mem_mon.2 ⟨rfl, by simpa using hx⟩, by simp⟩
        · have h : ({a, a} : Multiset V) = {b, b} := h
          have : a ∈ ({b, b} : Multiset V) := h ▸ (by simp)
          simpa using this
      have h5 := card_filter_add_card_filter_not (s := mon Kᶜ 2) fun u => u.toFinset.card = 1
      rw [card_mon, hKc] at h5
      rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      simp only [Nat.multichoose] at h5
      omega
    have h6 : ∑ u ∈ sh (sh S) \ PK, (if u ∈ mon K 2 \ PK then 6 else 0) ≤
        6 * (mon K 2 \ PK).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_card fun u hu => (mem_filter.1 hu).2)
    omega
  -- the quartics on `K`
  have d1 := card_sdiff_add_card_inter (mon K 3) (sh S)
  rw [inter_comm, ← hCK, card_mon, hK] at d1
  have d2 := card_excluded hK (M := mon K 3 \ sh S) fun m hm => (mem_mon.1 (mem_sdiff.1 hm).1).1
  have d3 : (S.filter (oc K · = 0)).card + ((mon K 3 \ sh S).biUnion (up K)).card ≤ 70 := by
    have h70 : (mon K 4).card = 70 := by rw [card_mon, hK]; simp [Nat.multichoose]
    rw [← h70, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun w hw => ?_) fun w hw => ?_)
      · obtain ⟨h1, h2⟩ := mem_filter.1 hw
        exact (mon_iff_oc (hS w h1)).2 h2
      · obtain ⟨u, hu, hw⟩ := mem_biUnion.1 hw
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
        exact cons_mem_mon.2 ⟨hv, (mem_sdiff.1 hu).1⟩
    · rw [Finset.disjoint_left]
      intro w hw hw'
      obtain ⟨u, hu, hw'⟩ := mem_biUnion.1 hw'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw'
      exact (mem_sdiff.1 hu).2 (mem_sh.2 ⟨v, (mem_filter.1 hw).1⟩)
  simp only [Nat.multichoose] at c4 d1
  generalize (mon K 3 \ sh S).card = j at *
  have hj : j ≤ 5 := by omega
  change CK.card + (filter (oc K · ≠ 0) (sh S)).card = _ at c1
  change _ + Q.card = _ at c2
  interval_cases j <;> simp only [Nat.choose] at d2 <;> omega

end PureOUnimodality
