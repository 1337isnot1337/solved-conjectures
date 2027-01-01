import Conjectures.MinimalSpanningForests.Sites
import Conjectures.MinimalSpanningForests.Stable

/-!
# Uniqueness of the infinite open cluster in a face

This file proves Lemma 1 (c) of the written proof for the group `F₂ × ℤ × B`. A site `k` of a face
is bad if the edges that start in the fibre of `k` and end in the fibre of `k` or in the fibre of a
site `k a`, `k b`, `k z` fail to connect these four fibres. These events are independent for
different sites and have small probability. Hence the components of bad sites are finite, and
`false_of_two` gives the uniqueness.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph DegreeLE)

namespace MinimalSpanningForests

/-- Independent events with probability at most `r`. -/
lemma measure_biInter_le {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {J : Type*} [DecidableEq J]
    (s : Finset J) (S : J → Set ι) (E : J → Set (∀ i, X i))
    (hS : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j)) (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hES : ∀ i ∈ s, DependsOn (· ∈ E i) (S i)) {r : ℝ≥0∞}
    (hr : ∀ i ∈ s, Measure.infinitePi μ (E i) ≤ r) :
    Measure.infinitePi μ (⋂ i ∈ s, E i) ≤ r ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have e : ⋂ j ∈ insert i s, E j = E i ∩ ⋂ j ∈ s, E j := Finset.set_biInter_insert i s E
    rw [e, measure_inter_of_disjoint μ (S := S i) (T := ⋃ j ∈ s, S j), Finset.card_insert_of_notMem
      his, pow_succ, mul_comm]
    · refine mul_le_mul' (ih (fun a ha b hb ↦ hS a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb)) (fun a ha ↦ hE a (Finset.mem_insert_of_mem ha))
        (fun a ha ↦ hES a (Finset.mem_insert_of_mem ha))
        (fun a ha ↦ hr a (Finset.mem_insert_of_mem ha))) (hr i (Finset.mem_insert_self _ _))
    · refine disjoint_iUnion₂_right.2 fun j hj ↦ hS i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) ?_
      rintro rfl; exact his hj
    · exact hE i (Finset.mem_insert_self _ _)
    · exact Finset.measurableSet_biInter _ fun j hj ↦ hE j (Finset.mem_insert_of_mem hj)
    · exact hES i (Finset.mem_insert_self _ _)
    · intro ω ω' h
      refine propext ?_
      simp only [mem_iInter]
      refine forall₂_congr fun j hj ↦ ?_
      exact (hES j (Finset.mem_insert_of_mem hj) fun e he ↦
        h e (mem_iUnion₂.2 ⟨j, hj, he⟩)).to_iff

/-- The total exponent of a site. -/
def hgt (k : KK) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ)) k.1) + k.2

lemma hgt_st (s : Option (Fin 2)) (k : KK) : hgt (st s k) = hgt k + 1 := by
  cases s with
  | none => change _ + (k.2 + 1) = _ + k.2 + 1; rw [add_assoc]; rfl
  | some i =>
    change Multiplicative.toAdd (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ))
      (k.1 * FreeGroup.of i)) + k.2 = _
    rw [map_mul, FreeGroup.lift_apply_of, toAdd_mul, toAdd_ofAdd, hgt]; ring

lemma stq_cross {k k' : KK} {t t' : Option (Option (Fin 2))} (h1 : k = stq t' k')
    (h2 : stq t k = k') : k = k' ∧ t = none ∧ t' = none := by
  cases t with
  | none =>
    cases t' with
    | none => exact ⟨h1, rfl, rfl⟩
    | some s' =>
      have h2 : k = k' := h2
      have := hgt_st s' k'
      change k = st s' k' at h1
      rw [← h1, h2] at this; omega
  | some s =>
    have a := hgt_st s k
    change st s k = k' at h2
    cases t' with
    | none => change k = k' at h1; rw [h2, h1] at a; omega
    | some s' =>
      have b := hgt_st s' k'
      change k = st s' k' at h1
      rw [h2] at a; rw [← h1] at b; omega

variable {B : Type} [Group B]

/-- The vertex over the site `k` with coordinate `b` in the face of `x`. -/
noncomputable def vt (x : Gam B) (k : KK) (b : B) : Gam B := x * av k.1 k.2 b

lemma vt_inj {x : Gam B} {k k' : KK} {b b' : B} : vt x k b = vt x k' b' ↔ k = k' ∧ b = b' := by
  rw [vt, vt, mul_right_inj, av_inj]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Prod.ext h1 h2, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨by rw [h1], by rw [h1], h2⟩⟩

lemma vt_inv_mul (x : Gam B) (k k' : KK) (b b' : B) :
    (vt x k b)⁻¹ * vt x k' b' = av (k.1⁻¹ * k'.1) (k'.2 - k.2) (b⁻¹ * b') := by
  rw [vt, vt, mul_inv_rev, mul_assoc, inv_mul_cancel_left, av_inv, av_mul, neg_add_eq_sub]

lemma vt_adj (x : Gam B) (k : KK) (t : Option (Option (Fin 2))) {b c : B} (h : t ≠ none ∨ c ≠ b) :
    (vt x k c)⁻¹ * vt x (stq t k) b ∈ SA B := by
  rw [vt_inv_mul]
  rcases t with _ | _ | i
  · refine av_mem_SA (Or.inl ⟨inv_mul_cancel _, Or.inl (sub_self _)⟩) (Or.inr (Or.inr ?_))
    exact fun e ↦ (h.resolve_left (not_not.2 rfl)) (inv_mul_eq_one.1 e)
  · refine av_mem_SA (Or.inl ⟨inv_mul_cancel _, Or.inr (Or.inl ?_)⟩) (Or.inr (Or.inl ?_))
    · change k.2 + 1 - k.2 = 1; ring
    · change k.2 + 1 - k.2 ≠ 0; rw [add_sub_cancel_left]; exact one_ne_zero
  · refine av_mem_SA (Or.inr ⟨sub_self _, i, Or.inl (inv_mul_cancel_left _ _)⟩) (Or.inl ?_)
    change k.1⁻¹ * (k.1 * FreeGroup.of i) ≠ 1
    rw [inv_mul_cancel_left]; exact FreeGroup.of_ne_one i

/-- Every site of the face is a step away from an `A`-neighbour. -/
lemma step_of_SA {x y z : Gam B} {k l : KK} {b c : B} (hy : y = vt x k b) (hz : z = vt x l c)
    (h : y⁻¹ * z ∈ SA B) : k = l ∨ (∃ s, l = st s k) ∨ ∃ s, k = st s l := by
  obtain ⟨-, g, n, b', h1, h2⟩ := h
  rw [hy, hz, vt_inv_mul, av_inj] at h2
  obtain ⟨h2, h3, -⟩ := h2
  have h2 : l.1 = k.1 * g := (inv_mul_eq_iff_eq_mul).1 h2
  have h3 : l.2 = k.2 + n := by omega
  rcases h1 with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, i, rfl | rfl⟩
  · left; exact Prod.ext (by rw [h2, mul_one]) (by rw [h3, add_zero])
  · right; left; exact ⟨none, Prod.ext (by rw [h2, mul_one]; rfl) h3⟩
  · right; right; refine ⟨none, Prod.ext (by rw [st, h2, mul_one]) ?_⟩
    change k.2 = l.2 + 1; omega
  · right; left; exact ⟨some i, Prod.ext h2 (by rw [h3, add_zero]; rfl)⟩
  · right; right; refine ⟨some i, Prod.ext ?_ (by rw [st, h3, add_zero])⟩
    change k.1 = l.1 * FreeGroup.of i
    rw [h2, inv_mul_cancel_right]

/-- The vertex over `k` with coordinate `1` is joined to the vertex `(stq t k, b)` by an open path of
length two with the middle vertex over `k`. -/
def lk (x : Gam B) (p : ℝ) (k : KK) (t : Option (Option (Fin 2))) (b c : B) : Set (Om B) :=
  {ω | (openGraph ω p).Adj (vt x k 1) (vt x k c) ∧
    (openGraph ω p).Adj (vt x k c) (vt x (stq t k) b)}

/-- The bad sites of the face of `x`. -/
def Bds (x : Gam B) (ω : Om B) (p : ℝ) (k : KK) : Prop :=
  ∃ t b, (t ≠ none ∨ b ≠ 1) ∧ ∀ c, c ≠ 1 → c ≠ b → ω ∉ lk x p k t b c

/-- The edges that start at the fibre of `k`. -/
def eS (x : Gam B) (k : KK) : Set (Gr B).edgeSet :=
  {e | ∃ c t b, (e : Sym2 (Gam B)) = s(vt x k c, vt x (stq t k) b)}

lemma eS_disjoint (x : Gam B) {k k' : KK} (h : k ≠ k') : Disjoint (eS x k) (eS x k') := by
  refine disjoint_left.2 ?_
  rintro e ⟨c, t, b, h1⟩ ⟨c', t', b', h2⟩
  rw [h1, Sym2.eq_iff] at h2
  rcases h2 with ⟨h2, -⟩ | ⟨h2, h3⟩
  · exact h (vt_inj.1 h2).1
  · exact h (stq_cross (vt_inj.1 h2).1 (vt_inj.1 h3).1).1

lemma Bds_dependsOn (x : Gam B) (p : ℝ) (k : KK) :
    DependsOn (· ∈ {ω : Om B | Bds x ω p k}) (eS x k) := by
  intro ω ω' h
  refine propext ?_
  refine exists_congr fun t ↦ exists_congr fun b ↦ and_congr_right fun _ ↦
    forall_congr' fun c ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ not_congr (and_congr
      (openGraph_congr fun h' ↦ h _ ?_) (openGraph_congr fun h' ↦ h _ ?_))
  · exact ⟨1, none, c, rfl⟩
  · exact ⟨c, t, b, rfl⟩

lemma measurableSet_lk (x : Gam B) (p : ℝ) (k : KK) (t : Option (Option (Fin 2))) (b c : B) :
    MeasurableSet (lk x p k t b c) := (measurableSet_openAdj p _ _).inter (measurableSet_openAdj p _ _)

lemma measurableSet_Bds [Finite B] (x : Gam B) (p : ℝ) (k : KK) :
    MeasurableSet {ω : Om B | Bds x ω p k} := by
  have : {ω : Om B | Bds x ω p k} = ⋃ t, ⋃ b, ⋃ (_ : t ≠ none ∨ b ≠ 1), ⋂ c, ⋂ (_ : c ≠ 1),
      ⋂ (_ : c ≠ b), (lk x p k t b c)ᶜ := by
    ext ω; simp [Bds]
  rw [this]
  exact .iUnion fun t ↦ .iUnion fun b ↦ .iUnion fun _ ↦ .iInter fun c ↦ .iInter fun _ ↦
    .iInter fun _ ↦ (measurableSet_lk x p k t b c).compl

lemma law_open {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {x y : Gam B} (h : (Gr B).Adj x y) :
    law (Gr B) {ω | (openGraph ω p).Adj x y} = ENNReal.ofReal p := by
  have h2 := law_closed (G := Gr B) h0 h1 {⟨s(x, y), h⟩}
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h2
  have e : {ω : Om B | (openGraph ω p).Adj x y} = {ω : Om B | p < (ω ⟨s(x, y), h⟩ : ℝ)}ᶜ := by
    ext ω
    rw [mem_ofPred, openGraph_adj, mem_compl_iff, mem_ofPred, not_lt]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h' ↦ ⟨h, h'⟩⟩
  rw [e, measure_compl (measurableSet_closed _) (measure_ne_top _ _), h2, measure_univ,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1; ring

lemma law_lk_compl {x : Gam B} {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {k : KK}
    {t : Option (Option (Fin 2))} {b c : B} (hc : c ≠ 1) (hcb : c ≠ b) (ht : t ≠ none ∨ b ≠ 1) :
    law (Gr B) (lk x p k t b c)ᶜ ≤ ENNReal.ofReal (3 / 4) := by
  have a1 : (Gr B).Adj (vt x k 1) (vt x k c) := gr_adj.2 (Or.inl (vt_adj x k none (Or.inr hc.symm)))
  have a2 : (Gr B).Adj (vt x k c) (vt x (stq t k) b) := gr_adj.2 (Or.inl (vt_adj x k t (Or.inr hcb)))
  have hlk : law (Gr B) (lk x p k t b c) = ENNReal.ofReal p * ENNReal.ofReal p := by
    rw [← law_open (by linarith) h1 a1]
    nth_rewrite 2 [law_open (by linarith) h1 a1]
    rw [← law_open (by linarith) h1 a2]
    refine measure_inter_of_disjoint _ (S := {⟨s(vt x k 1, vt x k c), a1⟩})
      (T := {⟨s(vt x k c, vt x (stq t k) b), a2⟩}) ?_
      (measurableSet_openAdj p _ _) (measurableSet_openAdj p _ _) ?_ ?_
    · rw [disjoint_singleton]
      intro e
      rcases Sym2.eq_iff.1 (congrArg Subtype.val e) with ⟨h, -⟩ | ⟨h, -⟩
      · exact hc (vt_inj.1 h).2.symm
      · obtain ⟨h2, h3⟩ := vt_inj.1 h
        have := (stq_cross (t := none) h2 rfl).2.2
        exact ht.elim (fun h ↦ h this) fun h ↦ h h3.symm
    · exact fun ω ω' h ↦ propext (openGraph_congr fun _ ↦ h _ rfl)
    · exact fun ω ω' h ↦ propext (openGraph_congr fun _ ↦ h _ rfl)
  rw [measure_compl (measurableSet_lk x p k t b c) (measure_ne_top _ _), hlk, measure_univ,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

section Fin

variable [Finite B]

/-- The bound for the probability that a site is bad. -/
noncomputable def dl (M : ℕ) : ℝ≥0∞ := (4 * M : ℕ) * ENNReal.ofReal (3 / 4) ^ (M - 2)

lemma law_Bds_le (x : Gam B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (k : KK) :
    law (Gr B) {ω | Bds x ω p k} ≤ dl (Nat.card B) := by
  classical
  have := Fintype.ofFinite B
  have hsub : {ω : Om B | Bds x ω p k} ⊆ ⋃ q : Option (Option (Fin 2)) × B,
      {ω | (q.1 ≠ none ∨ q.2 ≠ 1) ∧ ω ∈ ⋂ c ∈ (Finset.univ.erase 1).erase q.2,
        (lk x p k q.1 q.2 c)ᶜ} := by
    rintro ω ⟨t, b, h, h'⟩
    refine mem_iUnion.2 ⟨(t, b), h, mem_iInter₂.2 fun c hc ↦ ?_⟩
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    exact h' c hc.2.1 hc.1
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (3 / 4) ^ (Nat.card B - 2)) ?_).trans ?_
  · rintro ⟨t, b⟩ -
    by_cases h : t ≠ none ∨ b ≠ 1
    · have hS : law (Gr B) (⋂ c ∈ (Finset.univ.erase (1 : B)).erase b, (lk x p k t b c)ᶜ) ≤
          ENNReal.ofReal (3 / 4) ^ ((Finset.univ.erase (1 : B)).erase b).card := by
        refine measure_biInter_le _ _ (fun c ↦ {e : (Gr B).edgeSet |
          (e : Sym2 (Gam B)) = s(vt x k 1, vt x k c) ∨
          (e : Sym2 (Gam B)) = s(vt x k c, vt x (stq t k) b)})
          (fun c ↦ (lk x p k t b c)ᶜ) ?_
          (fun c _ ↦ (measurableSet_lk x p k t b c).compl) ?_ ?_
        · intro c hc c' hc' hne
          rw [Finset.mem_erase, Finset.mem_erase] at hc hc'
          refine disjoint_left.2 ?_
          rintro e (h1 | h1) (h2 | h2) <;> rw [h1, Sym2.eq_iff] at h2
          · rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
            · exact hne (vt_inj.1 h2).2
            · exact hc'.2.1 (vt_inj.1 h2).2.symm
          · rcases h2 with ⟨h2, -⟩ | ⟨-, h2⟩
            · exact hc'.2.1 (vt_inj.1 h2).2.symm
            · exact hne (vt_inj.1 h2).2
          · rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩
            · exact hc.2.1 (vt_inj.1 h2).2
            · exact hne (vt_inj.1 h2).2
          · rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩
            · exact hne (vt_inj.1 h2).2
            · exact hc.1 (vt_inj.1 h2).2
        · intro c _ ω ω' h
          refine propext (not_congr (and_congr (openGraph_congr fun _ ↦ h _ (Or.inl rfl))
            (openGraph_congr fun _ ↦ h _ (Or.inr rfl))))
        · intro c hc
          rw [Finset.mem_erase, Finset.mem_erase] at hc
          exact law_lk_compl h0 h1 hc.2.1 hc.1 h
      refine (measure_mono fun ω hω ↦ hω.2).trans (hS.trans ?_)
      refine pow_le_pow_right_of_le_one' ?_ ?_
      · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      · have a := Finset.pred_card_le_card_erase (s := Finset.univ.erase (1 : B)) (a := b)
        have b := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset B)) (a := 1)
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at b
        omega
    · simp [h]
  · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card (α := B), dl]
    exact le_rfl

lemma law_Bds_all (x : Gam B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (W : Finset KK) :
    law (Gr B) {ω | ∀ k ∈ W, Bds x ω p k} ≤ dl (Nat.card B) ^ W.card := by
  classical
  have e : {ω : Om B | ∀ k ∈ W, Bds x ω p k} = ⋂ k ∈ W, {ω | Bds x ω p k} := by ext; simp
  rw [e]
  exact measure_biInter_le _ W (eS x) _ (fun i _ j _ h ↦ eS_disjoint x h)
    (fun k _ ↦ measurableSet_Bds x p k) (fun k _ ↦ Bds_dependsOn x p k)
    fun k _ ↦ law_Bds_le x h0 h1 k

end Fin

lemma dl_small {M : ℕ} (h : 200 ≤ M) : ENNReal.ofReal (Real.exp 1 * ((16 : ℕ) : ℝ)) * dl M ≤ 2⁻¹ := by
  have key : (M : ℝ) * (3 / 4) ^ M ≤ 1 / 10000 := by
    induction M, h using Nat.le_induction with
    | base => norm_num
    | succ M h ih =>
      have : (200 : ℝ) ≤ M := by exact_mod_cast h
      refine le_trans ?_ ih
      push_cast
      rw [pow_succ, ← mul_assoc, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e : dl M = ENNReal.ofReal (4 * M * (3 / 4) ^ (M - 2)) := by
    rw [dl, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    push_cast; rfl
  rw [e, ← ENNReal.ofReal_mul (by positivity),
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ((3 : ℝ) / 4) ^ M = (3 / 4) ^ (M - 2) * (9 / 16) := by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 2 := ⟨M - 2, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]; norm_num
  rw [h2] at key
  have h3 := Real.exp_one_lt_d9
  have h4 : (0 : ℝ) ≤ M * (3 / 4) ^ (M - 2) := by positivity
  push_cast
  nlinarith

lemma sq_degree (Bad : KK → Prop) : DegreeLE (sq Bad) 16 := by
  classical
  intro k
  have hsub : (sq Bad).neighborSet k ⊆ ((Finset.univ : Finset (Option (Option (Fin 2)) ×
      Option (Option (Fin 2)))).image fun q ↦ stq q.1 (stqi q.2 k) : Finset KK) := by
    rintro l ⟨-, -, -, w, t, t', h1, h2⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(t', t), Finset.mem_univ _, ?_⟩)
    change stq t' (stqi t k) = l
    rw [h1, stqi_stq, h2]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  refine (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  exact Finset.card_image_le

/-- Almost surely all components of bad sites are finite. -/
lemma ae_Bds_finite [Finite B] (hM : 200 ≤ Nat.card B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1)
    (x : Gam B) :
    ∀ᵐ ω ∂law (Gr B), ∀ k, Bds x ω p k → {l | (sq (Bds x ω p)).Reachable k l}.Finite := by
  have : Countable (FreeGroup (Fin 2)) := Quotient.countable
  refine ae_all_iff.2 fun k ↦ ?_
  have hn : ∀ n : ℕ, law (Gr B) {ω | ¬ (Bds x ω p k → {l | (sq (Bds x ω p)).Reachable k l}.Finite)} ≤
      2⁻¹ ^ (n + 1) := by
    intro n
    have hsub : {ω : Om B | ¬ (Bds x ω p k → {l | (sq (Bds x ω p)).Reachable k l}.Finite)} ⊆
        ⋃ W : an (sq fun _ ↦ True) k, {ω | (W : Finset KK).card = n + 1 ∧
          ∀ y ∈ (W : Finset KK), Bds x ω p y} := by
      intro ω hω
      obtain ⟨hk, hω⟩ := Classical.not_imp.1 hω
      obtain ⟨W, hW, hc, hr⟩ := exists_animal hω n
      have hle : sq (Bds x ω p) ≤ sq fun _ ↦ True := fun _ _ h ↦
        ⟨h.1, trivial, trivial, h.2.2.2⟩
      refine mem_iUnion.2 ⟨⟨W, an_mono hle k hW⟩, hc,
        fun y hy ↦ ?_⟩
      obtain ⟨q⟩ := (hr y hy).symm
      cases q with
      | nil => exact hk
      | cons h _ => exact h.2.1
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    have hterm : ∀ W : an (sq fun _ ↦ True) k, law (Gr B) {ω | (W : Finset KK).card = n + 1 ∧
        ∀ y ∈ (W : Finset KK), Bds x ω p y} ≤
        (fun m ↦ if m = n + 1 then dl (Nat.card B) ^ m else 0) (W : Finset KK).card := by
      intro W
      dsimp only
      split_ifs with h
      · simp only [h, true_and]
        rw [← h]; exact law_Bds_all x h0 h1 _
      · simp [h]
    refine (ENNReal.tsum_le_tsum hterm).trans ((tsum_an_le (sq_degree _) (by norm_num) k
      (fun m ↦ if m = n + 1 then dl (Nat.card B) ^ m else 0)).trans ?_)
    rw [tsum_eq_single n (fun m hm ↦ by
      rw [ite_eq_right (by omega), mul_zero]), ite_eq_left rfl, ← mul_pow]
    exact pow_le_pow_left' (dl_small hM) _
  have hlim := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).comp (Filter.tendsto_add_atTop_nat 1)
  exact ae_iff.2 (le_antisymm (ge_of_tendsto' hlim hn) zero_le)

lemma exists_vt {x y : Gam B} (h : fc x = fc y) : ∃ k b, y = vt x k b := by
  obtain ⟨g, n, b, h⟩ := mem_Asub.1 (fc_eq.1 h)
  exact ⟨(g, n), b, by rw [vt, ← h, mul_inv_cancel_left]⟩

/-- **Lemma 1 (c)**, uniqueness: almost surely each face has at most one infinite open
`A`-cluster. -/
theorem ae_Un [Finite B] (hM : 200 ≤ Nat.card B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) :
    ∀ᵐ ω ∂law (Gr B), Un ω p := by
  filter_upwards [ae_all_iff.2 fun x ↦ ae_Bds_finite hM h0 h1 x] with ω hω u v huv gu gv
  by_contra hr
  -- a good site joins the fibres that belong to it
  have hnice : ∀ k, ¬ Bds u ω p k → ∀ t b, (hg ∅ ω p).Reachable (vt u k 1) (vt u (stq t k) b) := by
    intro k hk t b
    by_cases h : t ≠ none ∨ b ≠ 1
    · unfold Bds at hk
      push Not at hk
      obtain ⟨c, hc1, hcb, h2, h3⟩ := hk t b h
      refine SimpleGraph.Reachable.trans (v := vt u k c) (SimpleGraph.Adj.reachable ?_)
        (SimpleGraph.Adj.reachable ?_)
      · exact hg_empty_adj.2 ⟨h2, vt_adj u k none (Or.inr hc1.symm)⟩
      · exact hg_empty_adj.2 ⟨h3, vt_adj u k t (Or.inr hcb)⟩
    · push Not at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have hnice' : ∀ k, ¬ Bds u ω p k → ∀ t t' b b',
      (hg ∅ ω p).Reachable (vt u (stq t k) b) (vt u (stq t' k) b') := fun k hk t t' b b' ↦
    (hnice k hk t b).symm.trans (hnice k hk t' b')
  let tch : Gam B → Set KK := fun w ↦ {k | ∃ b, (hg ∅ ω p).Reachable w (vt u k b)}
  have htinf : ∀ w, fc u = fc w → good ω p w → (tch w).Infinite := by
    intro w hw gw hfin
    have : {y | (hg ∅ ω p).Reachable w y} ⊆
        (fun q : KK × B ↦ vt u q.1 q.2) '' (tch w ×ˢ univ) := by
      intro y hy
      obtain ⟨k, b, rfl⟩ := exists_vt (hw.trans (reachable_fc hy))
      exact ⟨(k, b), ⟨⟨b, hy⟩, mem_univ _⟩, rfl⟩
    exact gw (((hfin.prod finite_univ).image _).subset this)
  have hclos : ∀ w, fc u = fc w → ∀ T : Set KK, (∃ k ∈ tch w, k ∈ T) →
      (∀ k s, k ∈ tch w → st s k ∈ tch w → (k ∈ T ↔ st s k ∈ T)) → tch w ⊆ T := by
    rintro w hw T ⟨k, ⟨b, hk⟩, hkT⟩ hT l ⟨c, hl⟩
    have key : ∀ {y z} (q : (hg ∅ ω p).Walk y z), (hg ∅ ω p).Reachable w y →
        (∀ k b, y = vt u k b → k ∈ T) → ∀ l c, z = vt u l c → l ∈ T := by
      intro y z q
      induction q with
      | nil => exact fun _ h ↦ h
      | @cons y y' z hyy' q ih =>
        intro hy hyT
        refine ih (hy.trans hyy'.reachable) ?_
        rintro k' b' rfl
        obtain ⟨k, b, rfl⟩ := exists_vt (hw.trans (reachable_fc hy))
        have hk1 : k ∈ tch w := ⟨b, hy⟩
        have hk2 : k' ∈ tch w := ⟨b', hy.trans hyy'.reachable⟩
        have hkT := hyT k b rfl
        rcases step_of_SA rfl rfl (hg_empty_adj.1 hyy').2 with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact hkT
        · exact (hT _ s hk1 hk2).1 hkT
        · exact (hT _ s hk2 hk1).2 hkT
    obtain ⟨q⟩ := hk.symm.trans hl
    exact key q hk (fun k' b' h ↦ (vt_inj.1 h).1 ▸ hkT) l c rfl
  refine false_of_two (Bad := Bds u ω p) (htinf u rfl gu) (htinf v huv gv) ?_ (hclos v huv) ?_ ?_
    (hω u)
  · intro ψ hψ k hk l hl
    refine (hclos u rfl {k' | ψ k = ψ k'} ⟨k, hk, rfl⟩ (fun k' s h h' ↦ ?_) hl)
    change ψ k = ψ k' ↔ ψ k = ψ (st s k')
    rw [hψ k' s h h']
  · intro k s hk
    constructor
    · rintro ⟨b, h⟩
      exact ⟨1, h.trans (hnice' k hk none (some s) b 1)⟩
    · rintro ⟨b, h⟩
      exact ⟨1, h.trans (hnice' k hk (some s) none b 1)⟩
  · rintro k ⟨b, h⟩ ⟨b', h'⟩
    by_contra hk
    exact hr (h.trans ((hnice' k hk none none b b').trans h'.symm))

end MinimalSpanningForests
