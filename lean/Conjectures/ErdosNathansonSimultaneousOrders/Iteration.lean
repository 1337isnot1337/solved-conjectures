import Conjectures.ErdosNathansonSimultaneousOrders.StageProof
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Iterating the stage lemma (`construction.md`)
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- One element of a finite set plus `w` distinct members of a sparse set cover a tail, provided
every residue can be reached by admissible classes. -/
lemma eventually_cover {w : ℕ} {α : ℝ} {P R V : Set ℕ} (hS : Sparse w α P R) {q : ℕ}
    (hq : Admissible P q) (E : Finset ℕ) (hE : ∀ x ∈ E, x ∉ R)
    (h : ∀ g < q, ∃ x ∈ E, ∃ t : Fin w → ℕ, x + ∑ i, t i ≡ g [MOD q] ∧
      ∀ i, ∀ v ∈ R, v % q = t i % q → v ∈ V) :
    ∀ᶠ g in atTop, DSumRep (↑E ∪ V) (w + 1) g := by
  classical
  have key : ∀ g0 ∈ range q, ∀ᶠ g in atTop, g % q = g0 → DSumRep (↑E ∪ V) (w + 1) g := by
    intro g0 hg0
    obtain ⟨x, hx, t, ht, hV⟩ := h g0 (mem_range.1 hg0)
    have h1 : ∀ᶠ z : ℕ in atTop, (z ≡ ∑ i, t i [MOD q] →
        ∃ F : Finset (Fin w → ℕ), ((1 : ℕ) : ℝ) * Real.log z ^ 2 ≤ F.card ∧
          (∀ y ∈ F, IsRep R q t z y) ∧ DisjFam F) ∧ (1 : ℝ) ≤ Real.log z ^ 2 :=
      (hS.many q hq t 1).and (eventually_le_log_sq 1)
    filter_upwards [(tendsto_sub_atTop_nat x).eventually h1, eventually_ge_atTop x]
      with g hg hxg hmod
    have hz : g - x ≡ ∑ i, t i [MOD q] := by
      refine Nat.ModEq.add_left_cancel' x ?_
      rw [Nat.add_sub_cancel' hxg]
      exact (show g ≡ g0 [MOD q] by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt (mem_range.1 hg0)]).trans
        ht.symm
    obtain ⟨F, hF, hrep, -⟩ := hg.1 hz
    have hF0 : F.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < F.card := by
        have := hg.2
        rw [Nat.cast_one, one_mul] at hF
        linarith
      exact_mod_cast this
    obtain ⟨y, hy⟩ := hF0
    obtain ⟨hinj, hmem, hcls, hsum⟩ := hrep y hy
    have hxy : x ∉ univ.image y := by
      intro h'
      obtain ⟨i, -, hi⟩ := mem_image.1 h'
      exact hE x hx (hi ▸ hmem i)
    refine dsumRep_of_finset (insert x (univ.image y)) (fun v hv => ?_) ?_ ?_
    · rcases mem_insert.1 hv with rfl | hv
      · exact Or.inl hx
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        exact Or.inr (hV i _ (hmem i) (hcls i))
    · rw [card_insert_of_notMem hxy, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    · rw [sum_insert hxy, sum_image hinj.injOn, hsum]
      omega
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · exact absurd hq.1 (by omega)
  filter_upwards [(range q).eventually_all.2 key] with g hg
  exact hg _ (mem_range.2 (Nat.mod_lt _ hq0)) rfl

/-- The finite set secured so far, the sparse reservoir above the cutoff, the current class and the
labels used so far. -/
structure State where
  M : ℕ
  E : Finset ℕ
  R : Set ℕ
  m : ℕ
  d : ℕ
  lab : Finset ℕ

/-- The invariant of the iteration. -/
structure Inv (w : ℕ) (α : ℝ) (P R0 : Set ℕ) (N : ℕ) (s : State) : Prop where
  le : ∀ x ∈ s.E, x ≤ s.M
  ne : s.E.Nonempty
  sub : s.R ⊆ R0
  above : ∀ x ∈ s.R, s.M < x
  sparse : Sparse w α P s.R
  sidon : Sidon (↑s.E ∪ s.R)
  adm : Admissible P s.m
  res : ∀ r < s.m, ∃ x ∈ s.E, x % s.m = r
  cover : ∀ n ≥ N, DSumRep (↑s.E ∪ (s.R ∩ cls s.m s.d)) (w + 1) n
  from' : ∀ x ∈ s.E, x ∈ R0 ∨ x ∈ s.lab
  size : ∀ X : ℕ, (cnt ↑s.lab X : ℝ) ≤ (X : ℝ) ^ α

/-- What one step adds: a new omission for `b`, the shifts for deletions inside the old finite set
and a long initial segment on which `w`-fold sums are sparse. -/
structure Step (w i b : ℕ) (s t : State) : Prop where
  grow : s.M < t.M
  sub : s.E ⊆ t.E
  new : ∀ x ∈ t.E, x ∉ s.E → s.M < x
  omit_n : ∃ n, s.M < n ∧ n ≤ t.M ∧ ¬ SumRep (↑t.E \ {b}) (w + 2) n
  shift : ∃ a1 ∈ t.E, ∃ a2 ∈ t.E, a1 ≠ a2 ∧ s.M < a1 ∧ s.M < a2 ∧
    ∀ I ⊆ insert a1 (insert a2 s.E), I.Nonempty → I.card ≤ w + 1 →
      ∃ G : Fin (w + 2) → Finset ℕ, (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
        ∀ i, G i ⊆ t.E ∧ Disjoint (G i) s.E ∧ (G i).card = I.card + 2 ∧
          ∑ x ∈ G i, x = a1 + a2 + ∑ x ∈ I, x
  thin : ∃ n, s.M < n ∧ n ≤ t.M ∧ ∀ S : Finset ℕ, (∀ v ∈ S, v ≤ n ∧ SumRep ↑t.E w v) →
    S.card ≤ 2 * (n / (i + 1)) + 1

set_option maxHeartbeats 1000000 in
/-- The invariant can be kept while securing an omission for any `b` of the finite set. -/
theorem exists_step {w : ℕ} (hw : 3 ≤ w) {α : ℝ} (hα : 0 < α) (hα1 : ((w - 1 : ℕ) : ℝ) * α < 1)
    {P R0 : Set ℕ} (hP : P.Infinite) (hPp : ∀ p ∈ P, p.Prime) (hS0 : Sparse w α P R0) {N : ℕ}
    {s : State} (hs : Inv w α P R0 N s) (i : ℕ) {b : ℕ} (hb : b ∈ s.E) :
    ∃ t, Inv w α P R0 N t ∧ Step w i b s t := by
  classical
  obtain ⟨M, E, R, m, d, lab⟩ := s
  obtain ⟨hEM, hEne, hRsub, hRabove, hRsp, hsid, hm, hres, hcov, hfrom, hsize⟩ := hs
  dsimp only at *
  have hER : ∀ x ∈ E, x ∉ R := fun x hx h => by
    have := hEM x hx
    have := hRabove x h
    omega
  -- a new prime modulus and the restriction of the class `d`
  obtain ⟨r, hrP, hr⟩ := hP.exists_gt (max m 2)
  have hrp := hPp r hrP
  have hrm : m < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hr2 : 2 < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hcop : m.Coprime r :=
    ((Nat.coprime_of_lt_prime (by have := hm.1; omega) hrm hrp).symm)
  set V : Set ℕ := {v | v ∈ R ∧ v % m = d % m ∧ v % r ≠ b % r} with hV
  have hmr : Admissible P (m * r) := hm.mul (admissible_prime hrp hrP)
  have h1 : ∀ᶠ g in atTop, DSumRep (↑E ∪ V) (w + 1) g := by
    refine eventually_cover hRsp hmr E hER fun g _ => ?_
    obtain ⟨x, hx, hxm⟩ := hres (((g : ZMod m) - (w : ZMod m) * d).val) (by
      have : NeZero m := ⟨hm.1.ne'⟩
      exact ZMod.val_lt _)
    have hxz : (x : ZMod m) = (g : ZMod m) - (w : ZMod m) * d := by
      have : NeZero m := ⟨hm.1.ne'⟩
      rw [← ZMod.natCast_mod, hxm, ZMod.natCast_rightInverse]
    -- residues modulo `r` avoiding `b`
    have : NeZero r := ⟨by omega⟩
    have : Fact (1 < r) := ⟨by omega⟩
    set br : ZMod r := (b : ZMod r) with hbr
    set T : ZMod r := (g : ZMod r) - x - ((w - 2 : ℕ) : ZMod r) * (br + 1) with hT
    obtain ⟨z, hz⟩ : ∃ z, z ∉ ({br, T - br} : Finset (ZMod r)) := by
      refine (exists_mem_notMem_of_card_lt_card (s := {br, T - br}) (t := univ) ?_).imp
        fun z hz => hz.2
      rw [card_univ, ZMod.card]
      exact lt_of_le_of_lt card_le_two hr2
    rw [mem_insert, mem_singleton, not_or] at hz
    have hb1 : br + 1 ≠ br := fun h => one_ne_zero (α := ZMod r) (by linear_combination h)
    obtain ⟨y, hyb, hys⟩ : ∃ y : Fin w → ZMod r, (∀ j, y j ≠ br) ∧ ∑ j, y j = (g : ZMod r) - x := by
      have e : w = (w - 2) + 2 := by omega
      refine ⟨fun j => Fin.cons (α := fun _ => ZMod r) z
        (Fin.cons (α := fun _ => ZMod r) (T - z) fun _ => br + 1) (Fin.cast e j), fun j => ?_, ?_⟩
      · dsimp only
        generalize Fin.cast e j = k
        refine Fin.cases ?_ (fun k => ?_) k
        · rw [Fin.cons_zero]; exact hz.1
        rw [Fin.cons_succ]
        refine Fin.cases ?_ (fun k => ?_) k
        · rw [Fin.cons_zero]
          exact fun h => hz.2 (by linear_combination -h)
        · rw [Fin.cons_succ]; exact hb1
      · rw [show (∑ j : Fin w, Fin.cons (α := fun _ => ZMod r) z
            (Fin.cons (α := fun _ => ZMod r) (T - z) fun _ => br + 1) (Fin.cast e j)) =
            ∑ k : Fin (w - 2 + 2), Fin.cons (α := fun _ => ZMod r) z
              (Fin.cons (α := fun _ => ZMod r) (T - z) fun _ => br + 1) k from
          (finCongr e).sum_comp _, Fin.sum_cons, Fin.sum_cons, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, hT]
        ring
    set t : Fin w → ℕ := fun j => (Nat.chineseRemainder hcop d (y j).val).1 with ht
    have htm : ∀ j, t j ≡ d [MOD m] := fun j => (Nat.chineseRemainder hcop d (y j).val).2.1
    have htr : ∀ j, (t j : ZMod r) = y j := by
      intro j
      rw [← ZMod.natCast_rightInverse (y j), ZMod.natCast_eq_natCast_iff]
      exact (Nat.chineseRemainder hcop d (y j).val).2.2
    refine ⟨x, hx, t, ?_, fun j v hvR hv => ?_⟩
    · refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨?_, ?_⟩
      · rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [hxz, sum_congr rfl fun j _ => (ZMod.natCast_eq_natCast_iff _ _ _).2 (htm j), sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      · rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [sum_congr rfl fun j _ => htr j, hys]
        ring
    · have hv' : v ≡ t j [MOD m * r] := hv
      have h1 : v % m = d % m := (hv'.of_mul_right r).trans (htm j)
      refine ⟨hvR, h1, fun h => hyb j ?_⟩
      rw [← htr j, hbr, ← (ZMod.natCast_eq_natCast_iff _ _ _).2 (hv'.of_mul_left m),
        ZMod.natCast_eq_natCast_iff']
      exact h
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 h1
  -- the large power `Q` of `r` and the enlarged finite set
  set J := max (max M N1) (max 7 i) with hJ
  have hJM : M ≤ J := le_trans (le_max_left _ _) (le_max_left _ _)
  have hJN : N1 ≤ J := le_trans (le_max_right _ _) (le_max_left _ _)
  have hJ7 : 7 ≤ J := le_trans (le_max_left _ _) (le_max_right _ _)
  have hJi : i ≤ J := le_trans (le_max_right _ _) (le_max_right _ _)
  set Q := r ^ J with hQd
  have hJQ : J < Q := Nat.lt_pow_self (by omega)
  have hQ : Admissible P Q := (admissible_prime hrp hrP).pow J
  have : NeZero Q := ⟨by omega⟩
  set EV := E ∪ (range (J + 1)).filter (fun v => v ∈ R ∧ v ∈ cls m d) with hEV
  have hEVJ : ∀ x ∈ EV, x ≤ J := by
    intro x hx
    rcases mem_union.1 hx with h | h
    exacts [(hEM x h).trans hJM, Nat.le_of_lt_succ (mem_range.1 (mem_filter.1 h).1)]
  have hbEV : b ∈ EV := mem_union_left _ hb
  have hpick : ∀ ρ, ∃ v ∈ R, J < v ∧ v % Q = ρ % Q := fun ρ =>
    hRsp.exists_large (by omega) hQ ρ J
  choose pick hpR hpJ hpQ using hpick
  set miss := (range Q).filter (fun ρ => ¬ ∃ x ∈ EV, x % Q = ρ) with hmiss
  set E1 := EV ∪ miss.image pick with hE1
  have hEE1 : E ⊆ E1 := fun x hx => mem_union_left _ (mem_union_left _ hx)
  have hE1R : ∀ x ∈ E1, x ∈ E ∨ (x ∈ R ∧ M < x) := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · rcases mem_union.1 h with h | h
      exacts [Or.inl h, Or.inr ⟨(mem_filter.1 h).2.1, hRabove _ (mem_filter.1 h).2.1⟩]
    · obtain ⟨ρ, -, rfl⟩ := mem_image.1 h
      exact Or.inr ⟨hpR ρ, hRabove _ (hpR ρ)⟩
  have hE1res : ∀ ρ < Q, ∃ x ∈ E1, x % Q = ρ := by
    intro ρ hρ
    by_cases h : ∃ x ∈ EV, x % Q = ρ
    · obtain ⟨x, hx, hxρ⟩ := h
      exact ⟨x, mem_union_left _ hx, hxρ⟩
    · refine ⟨pick ρ, mem_union_right _ (mem_image_of_mem _
        (mem_filter.2 ⟨mem_range.2 hρ, h⟩)), ?_⟩
      rw [hpQ, Nat.mod_eq_of_lt hρ]
  have hbQ : b % Q = b := Nat.mod_eq_of_lt (lt_of_le_of_lt (hEVJ b hbEV) hJQ)
  have hE1b : ∀ x ∈ E1, x % Q = b % Q → x = b := by
    intro x hx h
    rcases mem_union.1 hx with hx | hx
    · rw [hbQ, Nat.mod_eq_of_lt (lt_of_le_of_lt (hEVJ x hx) hJQ)] at h
      exact h
    · obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hx
      obtain ⟨hρ, hm'⟩ := mem_filter.1 hρ
      rw [hpQ, Nat.mod_eq_of_lt (mem_range.1 hρ), hbQ] at h
      exact (hm' ⟨b, hbEV, hbQ.trans h.symm⟩).elim
  have hcovE1 : ∀ n ≥ N, DSumRep (↑E1 ∪ V) (w + 1) n := by
    intro n hn
    rcases le_or_gt n J with h | h
    · obtain ⟨x, hinj, hx, hsum⟩ := hcov n hn
      refine ⟨x, hinj, fun k => Or.inl ?_, hsum⟩
      have hle : x k ≤ n := hsum ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ k)
      refine mem_union_left _ ?_
      rcases hx k with h' | h'
      exacts [mem_union_left _ h', mem_union_right _
        (mem_filter.2 ⟨mem_range.2 (by omega), h'⟩)]
    · exact (hN1 n (by omega)).mono
        (Set.union_subset_union_left _ (coe_subset.2 hEE1))
  -- the class `c`
  set c := (b + 1) % Q with hcd
  have hc : c % Q ≠ b % Q := by
    rw [hcd, Nat.mod_mod]
    intro h
    have h' : b + 1 ≡ b + 0 [MOD Q] := h
    have := Nat.le_of_dvd one_pos (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' b h'))
    omega
  have h2 : ∀ᶠ g in atTop, DSumRep (↑E1 ∪ ((R \ ↑E1) ∩ cls Q c)) (w + 1) g := by
    refine eventually_cover (hRsp.diff E1) hQ E1 (fun x hx h => h.2 hx) fun g _ => ?_
    obtain ⟨x, hx, hxr⟩ := hE1res (((g : ZMod Q) - (w : ZMod Q) * c).val) (ZMod.val_lt _)
    have hxz : (x : ZMod Q) = (g : ZMod Q) - (w : ZMod Q) * c := by
      rw [← ZMod.natCast_mod, hxr, ZMod.natCast_rightInverse]
    refine ⟨x, hx, fun _ => c, ?_, fun _ v hv hvc => ⟨hv, hvc⟩⟩
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hxz]
    ring
  obtain ⟨J', hJ'⟩ := eventually_atTop.1 h2
  set O := E1 ∪ (range (J' + 1)).filter (· ∈ V) with hO
  have hE1O : E1 ⊆ O := subset_union_left
  have hOER : ∀ x ∈ O, x ∈ E ∨ (x ∈ R ∧ M < x) := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · exact hE1R x h
    · have h' := (mem_filter.1 h).2.1
      exact Or.inr ⟨h', hRabove x h'⟩
  set R' := R \ ↑O with hR'
  have hOsid : Sidon (↑O ∪ R') := by
    refine hsid.mono (Set.union_subset (fun x hx => ?_) fun x hx => Or.inr hx.1)
    exact (hOER x hx).imp_right And.left
  have hbO : b ∈ O := hE1O (hEE1 hb)
  have hOb : ∀ x ∈ O, x % Q = b % Q → x = b := by
    intro x hx h
    rcases mem_union.1 hx with hx | hx
    · exact hE1b x hx h
    · have hxV := (mem_filter.1 hx).2
      have hrQ : r ∣ Q := dvd_pow_self r (by omega)
      have := congrArg (· % r) h
      rw [Nat.mod_mod_of_dvd _ hrQ, Nat.mod_mod_of_dvd _ hrQ] at this
      exact (hxV.2.2 this).elim
  have hOcov : ∀ n ≥ N, DSumRep (↑O ∪ (R' ∩ cls Q c)) (w + 1) n := by
    intro n hn
    rcases le_or_gt n J' with h | h
    · obtain ⟨x, hinj, hx, hsum⟩ := hcovE1 n hn
      refine ⟨x, hinj, fun k => Or.inl ?_, hsum⟩
      have hle : x k ≤ n := hsum ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ k)
      rcases hx k with h' | h'
      exacts [hE1O h', mem_union_right _ (mem_filter.2 ⟨mem_range.2 (by omega), h'⟩)]
    · refine (hJ' n h.le).mono (Set.union_subset (fun x hx => Or.inl (hE1O hx)) fun x hx => ?_)
      by_cases hxO : x ∈ O
      · exact Or.inl hxO
      · exact Or.inr ⟨⟨hx.1.1, hxO⟩, hx.2⟩
  -- the stage
  set K := labelBound w Q O.card with hK
  obtain ⟨M1, hM1, hM1lab⟩ : ∃ M1, M ≤ M1 ∧ ((lab.card + K : ℕ) : ℝ) ≤ (M1 : ℝ) ^ α := by
    have h : Tendsto (fun x : ℕ => (x : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
    exact ((eventually_ge_atTop M).and (h.eventually_ge_atTop _)).exists
  have hthin : Thin R0 α := by
    obtain ⟨C, hC⟩ := hS0.growth
    exact ⟨max C 0, le_max_right _ _, fun X => (hC X).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  set K0 := O.card + K with hK0
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (eventually_cnt_small hthin hα.le (n := w - 1) hα1 0
    (K0 * (K0 + 1) ^ (w - 1)) 1 (i + 1) (Nat.succ_pos _))
  obtain ⟨n, W, R'', hnn0, hM1n, -, hst⟩ := stage hw hα hα1 hP hPp (hRsp.diff O) O
    (fun x hx h => h.2 hx) hOsid hQ (by omega) (fun ρ hρ => (hE1res ρ hρ).imp fun x hx => ⟨hE1O hx.1, hx.2⟩) hbO hOb hc hOcov M1 n0
  set M' := max n ((O ∪ W).sup id) with hM'
  set E' := O ∪ W ∪ (range (M' + 1)).filter (fun v => v ∈ R'' ∧ v ∈ cls Q c) with hE'
  set R3 := R'' \ ↑(range (M' + 1)) with hR3
  have hOE' : O ⊆ E' := fun x hx => mem_union_left _ (mem_union_left _ hx)
  have hWE' : W ⊆ E' := fun x hx => mem_union_left _ (mem_union_right _ hx)
  have hR''R : R'' ⊆ R := fun x hx => (hst.sub hx).1
  have hE'B : (↑E' : Set ℕ) ⊆ ↑O ∪ ↑W ∪ (R'' ∩ cls Q c) := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · exact Or.inl (mem_union.1 h)
    · exact Or.inr (mem_filter.1 h).2
  have hBE' : ↑O ∪ ↑W ∪ (R'' ∩ cls Q c) ⊆ (↑E' : Set ℕ) ∪ (R3 ∩ cls Q c) := by
    rintro x ((h | h) | h)
    · exact Or.inl (hOE' h)
    · exact Or.inl (hWE' h)
    by_cases hx : x ≤ M'
    · exact Or.inl (mem_union_right _ (mem_filter.2 ⟨mem_range.2 (by omega), h⟩))
    · exact Or.inr ⟨⟨h.1, fun h' => hx (Nat.le_of_lt_succ (mem_range.1 h'))⟩, h.2⟩
  have hMn : M < n := lt_of_le_of_lt hM1 hM1n
  have hOW : ∀ x ∈ O ∪ W, x ≤ M' := fun x hx => le_trans (le_sup (f := id) hx) (le_max_right _ _)
  have hEO : E ⊆ O := hEE1.trans hE1O
  refine ⟨⟨M', E', R3, Q, c, lab ∪ W⟩, ?_, ?_⟩
  · refine
      { le := fun x hx => ?_
        ne := ⟨b, hOE' hbO⟩
        sub := fun x hx => hRsub (hR''R hx.1)
        above := fun x hx => by
          have : ¬ x < M' + 1 := fun h => hx.2 (mem_range.2 h)
          dsimp only
          omega
        sparse := hst.sparse.diff _
        sidon := hst.sidon.mono (Set.union_subset
          (fun x hx => (hE'B hx).imp_right And.left) fun x hx => Or.inr hx.1)
        adm := hQ
        res := fun ρ hρ => ?_
        cover := fun k hk => (hst.cover k hk).mono hBE'
        from' := fun x hx => ?_
        size := fun X => ?_ }
    · rcases mem_union.1 hx with h | h
      exacts [hOW x h, Nat.le_of_lt_succ (mem_range.1 (mem_filter.1 h).1)]
    · obtain ⟨x, hx, h⟩ := hE1res ρ hρ
      exact ⟨x, hOE' (hE1O hx), h⟩
    · rcases mem_union.1 hx with h | h
      swap
      · exact Or.inl (hRsub (hR''R (mem_filter.1 h).2.1))
      rcases mem_union.1 h with h | h
      swap
      · exact Or.inr (mem_union_right _ h)
      rcases hOER x h with h | h
      exacts [(hfrom x h).imp_right (mem_union_left _), Or.inl (hRsub h.1)]
    · change (cnt ↑(lab ∪ W) X : ℝ) ≤ _
      by_cases h : ∃ y ∈ W, y ≤ X
      · obtain ⟨y, hy, hyX⟩ := h
        have hM1X : M1 ≤ X := ((hst.new y hy).1.le).trans hyX
        have h1 : cnt ↑(lab ∪ W) X ≤ lab.card + K := by
          refine (Set.ncard_le_ncard Set.inter_subset_left (lab ∪ W).finite_toSet).trans ?_
          rw [Set.ncard_coe_finset]
          exact (card_union_le _ _).trans (Nat.add_le_add_left hst.card _)
        refine le_trans (by exact_mod_cast h1) (hM1lab.trans ?_)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hM1X) hα.le
      · have h1 : cnt ↑(lab ∪ W) X = cnt ↑lab X := by
          refine congrArg Set.ncard (Set.ext fun y => ⟨fun hy => ⟨?_, hy.2⟩, fun hy =>
            ⟨mem_union_left _ hy.1, hy.2⟩⟩)
          rcases mem_union.1 hy.1 with h' | h'
          exacts [h', (h ⟨y, h', hy.2⟩).elim]
        rw [h1]
        exact hsize X
  · refine
      { grow := lt_of_lt_of_le hMn (le_max_left _ _)
        sub := hEO.trans hOE'
        new := fun x hx hxE => ?_
        omit_n := ⟨n, hMn, le_max_left _ _, fun h => hst.omit_n (h.mono fun x hx =>
          ⟨hE'B hx.1, hx.2⟩)⟩
        shift := ?_
        thin := ⟨n, hMn, le_max_left _ _, fun S hS => ?_⟩ }
    · change M < x
      rcases mem_union.1 hx with h | h
      swap
      · exact hRabove x (hR''R (mem_filter.1 h).2.1)
      rcases mem_union.1 h with h | h
      · rcases hOER x h with h | h
        exacts [(hxE h).elim, h.2]
      · exact lt_of_le_of_lt hM1 (hst.new x h).1
    · obtain ⟨a1, ha1, a2, ha2, h12, hn1, hn2, hG⟩ := hst.shift
      refine ⟨a1, hWE' ha1, a2, hWE' ha2, h12, hMn.trans hn1, hMn.trans hn2,
        fun I hI hne hcard => ?_⟩
      obtain ⟨G, hG1, hG2⟩ := hG I (hI.trans (insert_subset_insert _
        (insert_subset_insert _ hEO))) hne hcard
      refine ⟨G, hG1, fun k => ⟨(hG2 k).1.trans hWE', ?_, (hG2 k).2⟩⟩
      exact disjoint_left.2 fun x hx hxE => (hst.new x ((hG2 k).1 hx)).2.1 (hEO hxE)
    -- few `w`-fold sums up to `n`
    set S1 := S.filter (fun v => v % Q = (w * c) % Q) with hS1
    set S2 := S.filter (fun v => ¬ v % Q = (w * c) % Q) with hS2
    set Bn := (O ∪ W) ∪ (range (n + 1)).filter (· ∈ R0) with hBn
    have hS1c : S1.card ≤ n / (i + 1) + 1 := by
      have h1 : S1 ⊆ (range (n / Q + 1)).image fun k => Q * k + (w * c) % Q := by
        intro v hv
        obtain ⟨hvS, hvQ⟩ := mem_filter.1 hv
        refine mem_image.2 ⟨v / Q, mem_range.2 (Nat.lt_succ_of_le
          (Nat.div_le_div_right (hS v hvS).1)), ?_⟩
        rw [← hvQ, Nat.div_add_mod]
      refine (card_le_card h1).trans (card_image_le.trans ?_)
      rw [card_range]
      exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (Nat.succ_pos _)) 1
    have hS2c : S2.card ≤ (O ∪ W).card * Bn.card ^ (w - 1) := by
      have h1 : S2 ⊆ ((O ∪ W) ×ˢ Fintype.piFinset fun _ : Fin (w - 1) => Bn).image
          fun p => p.1 + ∑ k, p.2 k := by
        intro v hv
        obtain ⟨hvS, hvQ⟩ := mem_filter.1 hv
        obtain ⟨hvn, x, hx, hsum⟩ := hS v hvS
        have hxn : ∀ k, x k ≤ n := fun k => le_trans
          (hsum ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ k)) hvn
        have hxB : ∀ k, x k ∈ Bn := by
          intro k
          rcases hE'B (hx k) with h | h
          · exact mem_union_left _ (mem_union.2 h)
          · exact mem_union_right _ (mem_filter.2
              ⟨mem_range.2 (Nat.lt_succ_of_le (hxn k)), hRsub (hR''R h.1)⟩)
        obtain ⟨k0, hk0⟩ : ∃ k, x k ∈ O ∪ W := by
          by_contra h
          refine hvQ ?_
          have hxc : ∀ k, x k % Q = c % Q := by
            intro k
            rcases hE'B (hx k) with h' | h'
            exacts [(h ⟨k, mem_union.2 h'⟩).elim, h'.2]
          rw [← hsum, sum_nat_mod, sum_congr rfl fun k _ => hxc k, sum_const, card_univ,
            Fintype.card_fin, smul_eq_mul, Nat.mul_mod_mod]
        have e : w - 1 + 1 = w := by omega
        refine mem_image.2 ⟨(x k0, fun k => x (Fin.cast e ((Fin.cast e.symm k0).succAbove k))),
          mem_product.2 ⟨hk0, Fintype.mem_piFinset.2 fun k => hxB _⟩, ?_⟩
        have h3 := Fin.sum_univ_succAbove (fun k => x (Fin.cast e k)) (Fin.cast e.symm k0)
        rw [show (∑ k : Fin (w - 1 + 1), x (Fin.cast e k)) = ∑ k, x k from
          (finCongr e).sum_comp x, hsum] at h3
        exact h3.symm
      refine (card_le_card h1).trans (card_image_le.trans ?_)
      rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    have hS2n : S2.card ≤ n / (i + 1) := by
      have hOWc : (O ∪ W).card ≤ K0 := (card_union_le _ _).trans (Nat.add_le_add_left hst.card _)
      have hBnc : Bn.card ≤ (K0 + 1) * (cnt R0 (1 * n) + 1) := by
        have h1 : Bn.card ≤ K0 + cnt R0 n :=
          (card_union_le _ _).trans (Nat.add_le_add hOWc (card_filter_range_eq_cnt R0 n).le)
        have e : (K0 + 1) * (cnt R0 n + 1) = K0 * cnt R0 n + K0 + cnt R0 n + 1 := by ring
        rw [one_mul]
        omega
      refine hS2c.trans (le_trans (Nat.mul_le_mul hOWc (Nat.pow_le_pow_left hBnc _)) ?_)
      have := hn0 n hnn0.le
      rw [mul_pow, ← mul_assoc]
      omega
    have := card_filter_add_card_filter_not (s := S) (fun v => v % Q = (w * c) % Q)
    rw [← hS1, ← hS2] at this
    omega

end ErdosNathansonSimultaneousOrders
