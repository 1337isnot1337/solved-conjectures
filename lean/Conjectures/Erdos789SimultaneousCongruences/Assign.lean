import Conjectures.Erdos789SimultaneousCongruences.Korsky

/-!
# Erdős 789: simultaneous valuation thresholds (deterministic part of Section 2)

For thresholds `T_p` at the primes of `PS` (all exceeding `k`), a label is assigned to `p`
when `v_p(b) = T_p` and `v_q(b) > T_q` for every other `q ∈ PS`. Taking a largest residue
class (capped at `p-1` members) of the labels assigned to each prime gives a certificate with
one group per prime and modulus `p^{T_p+1}`. Hence, if `ρ < k`, the number of assigned labels
is at most `X (k-1)` whenever all primes of `PS` are at most `X`.
-/

namespace Erdos789SimultaneousCongruences

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- A certificate from a disjoint family of groups indexed by `J`. -/
theorem hasCertificate_of_family {κ : Type*} [DecidableEq κ] [Nonempty κ] (b : ι → ℤ)
    (J : Finset κ) (G : κ → Finset ι) (q : κ → ℕ) (r : κ → ℤ)
    (hdisj : (J : Set κ).PairwiseDisjoint G)
    (hq : ∀ j ∈ J, 2 ≤ q j) (hcong : ∀ j ∈ J, ∀ i ∈ G j, b i ≡ r j [ZMOD (q j : ℤ)])
    (hcard : ∀ j ∈ J, (G j).card < resOrder (q j) (r j))
    (hout : ∀ j ∈ J, ∀ j' ∈ J, j' ≠ j → ∀ i ∈ G j', (q j : ℤ) ∣ b i) :
    HasCertificate b (J.biUnion G) := by
  have hsi : (J.image G).SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    rw [Finset.coe_image] at hX hY
    obtain ⟨j, hj, rfl⟩ := hX
    obtain ⟨j', hj', rfl⟩ := hY
    have : j ≠ j' := fun h => hXY (h ▸ rfl)
    exact hdisj hj hj' this
  have hsup : (J.image G).sup id = J.biUnion G := by
    rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]
  let P : Finpartition (J.biUnion G) := Finpartition.ofErase (J.image G) hsi hsup
  let jOf : Finset ι → κ := fun X => Function.invFunOn G J X
  have hjOf : ∀ X ∈ P.parts, jOf X ∈ J ∧ G (jOf X) = X := by
    intro X hX
    have hX' : X ∈ J.image G := Finset.mem_of_mem_erase hX
    rw [Finset.mem_image] at hX'
    exact ⟨Function.invFunOn_mem hX', Function.invFunOn_eq hX'⟩
  refine ⟨P, fun X => q (jOf X), fun X => r (jOf X), ?_⟩
  refine { two_le := ?_, cong := ?_, card_lt := ?_, dvd_out := ?_ }
  · intro X hX; exact hq _ (hjOf X hX).1
  · intro X hX i hi
    obtain ⟨h1, h2⟩ := hjOf X hX
    exact hcong _ h1 i (by rw [h2]; exact hi)
  · intro X hX
    obtain ⟨h1, h2⟩ := hjOf X hX
    have := hcard _ h1; rwa [h2] at this
  · intro X hX i hi hiX
    obtain ⟨h1, h2⟩ := hjOf X hX
    rw [Finset.mem_biUnion] at hi
    obtain ⟨j', hj', hij'⟩ := hi
    refine hout _ h1 j' hj' ?_ i hij'
    intro h; subst h; exact hiX (h2 ▸ hij')

/-- Label `i` is assigned to the prime `p ∈ PS` by the thresholds `T`. -/
def Assigned (b : ι → ℤ) (PS : Finset ℕ) (T : ℕ → ℤ) (i : ι) (p : ℕ) : Prop :=
  p ∈ PS ∧ (vp p (b i) : ℤ) = T p ∧ ∀ q ∈ PS, q ≠ p → T q < vp q (b i)

instance (b : ι → ℤ) (PS : Finset ℕ) (T : ℕ → ℤ) (p : ℕ) :
    DecidablePred (fun i => Assigned b PS T i p) := fun i => by
  unfold Assigned; infer_instance

omit [DecidableEq ι] in
theorem assigned_unique {b : ι → ℤ} {PS : Finset ℕ} {T : ℕ → ℤ} {i : ι} {p p' : ℕ}
    (h : Assigned b PS T i p) (h' : Assigned b PS T i p') : p = p' := by
  by_contra hne
  have := h'.2.2 p h.1 hne
  rw [← h.2.1] at this
  exact lt_irrefl _ this

/-- The unit part `b / p^{v_p(b)}`. -/
def unitPart (p : ℕ) (x : ℤ) : ℤ := x / ((p ^ vp p x : ℕ) : ℤ)

theorem eq_pow_mul_unitPart (p : ℕ) (x : ℤ) : x = ((p ^ vp p x : ℕ) : ℤ) * unitPart p x :=
  (Int.mul_ediv_cancel' (pow_vp_dvd p x)).symm

theorem not_dvd_unitPart {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    ¬ (p : ℤ) ∣ unitPart p x := by
  intro hd
  have e := eq_pow_mul_unitPart p x
  obtain ⟨u, hu⟩ : ∃ u, u = unitPart p x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = vp p x := ⟨_, rfl⟩
  rw [← hu, ← hv] at e
  rw [← hu] at hd
  obtain ⟨c, hc⟩ := hd
  have : ((p ^ (v + 1) : ℕ) : ℤ) ∣ x := ⟨c, by rw [e, hc]; push_cast; ring⟩
  have h2 : p ^ (v + 1) ∣ x.natAbs := Int.natCast_dvd.1 this
  have h3 := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hx)).1 h2
  rw [hv] at h3; simp only [vp] at h3; omega

theorem cong_of_same_class {p : ℕ} {x y : ℤ} (hv : vp p x = vp p y)
    (hc : ((unitPart p x : ℤ) : ZMod p) = ((unitPart p y : ℤ) : ZMod p)) :
    x ≡ y [ZMOD ((p ^ (vp p y + 1) : ℕ) : ℤ)] := by
  have hd : (p : ℤ) ∣ unitPart p y - unitPart p x :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hc
  have ex := eq_pow_mul_unitPart p x
  have ey := eq_pow_mul_unitPart p y
  obtain ⟨ux, hux⟩ : ∃ u, u = unitPart p x := ⟨_, rfl⟩
  obtain ⟨uy, huy⟩ : ∃ u, u = unitPart p y := ⟨_, rfl⟩
  obtain ⟨v, hvv⟩ : ∃ v, v = vp p y := ⟨_, rfl⟩
  rw [← hux, hv, ← hvv] at ex
  rw [← huy, ← hvv] at ey
  rw [← hux, ← huy] at hd
  rw [← hvv, Int.modEq_iff_dvd]
  have : y - x = ((p ^ v : ℕ) : ℤ) * (uy - ux) := by
    calc y - x = ((p ^ v : ℕ) : ℤ) * uy - ((p ^ v : ℕ) : ℤ) * ux := by
          exact congrArg₂ (· - ·) ey ex
      _ = _ := by ring
  rw [this, pow_succ, Nat.cast_mul]
  exact mul_dvd_mul_left _ hd

theorem resOrder_pow_succ {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    resOrder (p ^ (vp p x + 1)) x = p := by
  have hnd' := not_dvd_unitPart hp hx
  have e := eq_pow_mul_unitPart p x
  obtain ⟨u, hu⟩ : ∃ u, u = unitPart p x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = vp p x := ⟨_, rfl⟩
  rw [← hu, ← hv] at e
  rw [← hu] at hnd'
  rw [← hv]
  have hg : Int.gcd ((p ^ (v + 1) : ℕ) : ℤ) x = p ^ v := by
    rw [e, pow_succ, Nat.cast_mul, Int.gcd_mul_left]
    have : Int.gcd (p : ℤ) u = 1 := by
      have hnd : ¬ p ∣ u.natAbs := fun h => hnd' (Int.natCast_dvd.2 h)
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
    rw [this]; simp
  rw [resOrder, hg, pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]

/-- **Deterministic core of Section 2.** If `ρ < k`, all primes of `PS` exceed `k` and are at
most `X`, then for any thresholds the total number of assignments is at most `X (k-1)`. -/
theorem sum_assigned_le [Fintype ι] (b : ι → ℤ) (hb0 : ∀ i, b i ≠ 0) {k : ℕ}
    (hk : CertFails b k) (PS : Finset ℕ) (hP : ∀ p ∈ PS, p.Prime ∧ k < p) (X : ℕ)
    (hX : ∀ p ∈ PS, p ≤ X) (T : ℕ → ℤ) :
    ∑ p ∈ PS, (univ.filter (fun i => Assigned b PS T i p)).card ≤ X * (k - 1) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  set A : ℕ → Finset ι := fun p => univ.filter (fun i => Assigned b PS T i p) with hA
  -- residue classes
  let cls : ℕ → ι → ℤ := fun p i => unitPart p (b i)
  -- for each p, a largest class and its size
  have hmax : ∀ p ∈ PS, ∃ m : ℕ, ∃ C : Finset ι, C ⊆ A p ∧ C.card = m ∧
      (∀ i ∈ C, ∀ j ∈ C, ((cls p i : ℤ) : ZMod p) = ((cls p j : ℤ) : ZMod p)) ∧
      (A p).card ≤ (p - 1) * m ∧ ((A p).Nonempty → C.Nonempty) := by
    intro p hp
    have hpp := (hP p hp).1
    have := Fact.mk hpp
    rcases (A p).eq_empty_or_nonempty with he | hne
    · exact ⟨0, ∅, by simp, by simp, by simp, by rw [he]; simp, by rw [he]; simp⟩
    set g : ι → ZMod p := fun i => ((cls p i : ℤ) : ZMod p)
    obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image ((A p).image g)
      (fun c => ((A p).filter (fun i => g i = c)).card) (hne.image _)
    refine ⟨((A p).filter (fun i => g i = c)).card, (A p).filter (fun i => g i = c),
      Finset.filter_subset _ _, rfl, ?_, ?_, ?_⟩
    · intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      exact hi.2.trans hj.2.symm
    · have h1 := Finset.card_le_mul_card_image (A p) (f := g)
        (((A p).filter (fun i => g i = c)).card) (fun c' hc' => hcmax c' hc')
      have h2 : ((A p).image g).card ≤ p - 1 := by
        have hsub : (A p).image g ⊆ Finset.univ.erase (0 : ZMod p) := by
          intro z hz
          rw [Finset.mem_image] at hz
          obtain ⟨i, _, rfl⟩ := hz
          rw [Finset.mem_erase]
          refine ⟨fun h0 => not_dvd_unitPart hpp (hb0 i) ?_, Finset.mem_univ _⟩
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
        have := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at this
      calc (A p).card ≤ _ * ((A p).image g).card := h1
        _ ≤ _ * (p - 1) := Nat.mul_le_mul_left _ h2
        _ = _ := mul_comm _ _
    · intro _
      rw [Finset.mem_image] at hc
      obtain ⟨i, hi, hgi⟩ := hc
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  choose! m C hCA hCm hCcls hAm hCne using hmax
  -- cap at p - 1
  have hcap : ∀ p ∈ PS, ∃ G : Finset ι, G ⊆ C p ∧ G.card = min (m p) (p - 1) := by
    intro p hp
    exact Finset.exists_subset_card_eq (by rw [hCm p hp]; exact min_le_left _ _)
  choose! G hGC hGcard using hcap
  set J := PS.filter (fun p => (A p).Nonempty) with hJ
  have hJPS : J ⊆ PS := Finset.filter_subset _ _
  have hk0 : 0 < k := certFails_pos hk
  have hGne : ∀ p ∈ J, (G p).Nonempty := by
    intro p hp
    rw [hJ, Finset.mem_filter] at hp
    have hC := hCne p hp.1 hp.2
    have hm : 0 < m p := by rw [← hCm p hp.1]; exact Finset.card_pos.2 hC
    have hp1 : 0 < p - 1 := by have := (hP p hp.1).1.two_le; omega
    rw [← Finset.card_pos, hGcard p hp.1]; exact lt_min hm hp1
  have hGA : ∀ p ∈ PS, G p ⊆ A p := fun p hp => (hGC p hp).trans (hCA p hp)
  have hAssigned : ∀ p ∈ PS, ∀ i ∈ G p, Assigned b PS T i p := by
    intro p hp i hi
    have := hGA p hp hi
    rw [hA, Finset.mem_filter] at this
    exact this.2
  -- representative and data of each group
  choose! rep hrep using hGne
  have hcert : HasCertificate b (J.biUnion G) := by
    refine hasCertificate_of_family b J G (fun p => p ^ (vp p (b (rep p)) + 1))
      (fun p => b (rep p)) ?_ ?_ ?_ ?_ ?_
    · intro p hp p' hp' hpp'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact hpp' (assigned_unique (hAssigned p (hJPS hp) i hi) (hAssigned p' (hJPS hp') i hi'))
    · intro p hp
      have := (hP p (hJPS hp)).1.two_le
      calc 2 ≤ p := this
        _ ≤ p ^ (vp p (b (rep p)) + 1) := Nat.le_self_pow (by omega) _
    · intro p hp i hi
      have hpPS := hJPS hp
      have hv : vp p (b i) = vp p (b (rep p)) := by
        have h1 := (hAssigned p hpPS i hi).2.1
        have h2 := (hAssigned p hpPS (rep p) (hrep p hp)).2.1
        exact_mod_cast h1.trans h2.symm
      exact cong_of_same_class hv (hCcls p hpPS i (hGC p hpPS hi) (rep p) (hGC p hpPS (hrep p hp)))
    · intro p hp
      have hpPS := hJPS hp
      rw [resOrder_pow_succ (hP p hpPS).1 (hb0 _), hGcard p hpPS]
      have := (hP p hpPS).1.two_le
      exact lt_of_le_of_lt (min_le_right _ _) (by omega)
    · intro p hp p' hp' hpp' i hi
      have hpPS := hJPS hp
      have h1 := (hAssigned p' (hJPS hp') i hi).2.2 p hpPS (Ne.symm hpp')
      have h2 := (hAssigned p hpPS (rep p) (hrep p hp)).2.1
      rw [← h2] at h1
      have h3 : vp p (b (rep p)) + 1 ≤ vp p (b i) := by exact_mod_cast h1
      have h4 : p ^ (vp p (b (rep p)) + 1) ∣ (b i).natAbs :=
        (Nat.pow_dvd_pow p h3).trans (Nat.ordProj_dvd _ _)
      exact Int.natCast_dvd.2 h4
  have hsmall := hk _ hcert
  rw [Finset.card_biUnion (fun p hp p' hp' hpp' => by
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact hpp' (assigned_unique (hAssigned p (hJPS hp) i hi) (hAssigned p' (hJPS hp') i hi')))]
    at hsmall
  -- no truncation
  have hGm : ∀ p ∈ J, (G p).card = m p := by
    intro p hp
    have hpPS := hJPS hp
    rw [hGcard p hpPS]
    by_contra hne
    have hlt : p - 1 < m p := by
      rcases le_total (m p) (p - 1) with h | h
      · exact absurd (min_eq_left h) hne
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact absurd (by rw [h']; simp) hne
        · exact h'
    have h1 : (G p).card = p - 1 := by rw [hGcard p hpPS]; exact min_eq_right hlt.le
    have h2 : (G p).card ≤ ∑ p ∈ J, (G p).card :=
      Finset.single_le_sum (f := fun p => (G p).card) (fun _ _ => Nat.zero_le _) hp
    have := (hP p hpPS).2
    omega
  calc ∑ p ∈ PS, (A p).card = ∑ p ∈ J, (A p).card := by
        rw [hJ, Finset.sum_filter_of_ne]
        intro p _ hne
        exact Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    _ ≤ ∑ p ∈ J, X * (G p).card := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpPS := hJPS hp
        calc (A p).card ≤ (p - 1) * m p := hAm p hpPS
          _ ≤ X * m p := Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (hX p hpPS))
          _ = X * (G p).card := by rw [hGm p hp]
    _ = X * ∑ p ∈ J, (G p).card := by rw [Finset.mul_sum]
    _ ≤ X * (k - 1) := Nat.mul_le_mul_left _ (by omega)

end Erdos789SimultaneousCongruences
