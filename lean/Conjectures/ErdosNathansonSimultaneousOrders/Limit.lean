import Conjectures.ErdosNathansonSimultaneousOrders.Iteration

/-!
# The limit of the iteration (`construction.md`)
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Filter

/-- The union of the secured finite sets, built from any infinite sparse set. All properties are
stated before translating the minimum to zero. -/
theorem exists_basis_of_sparse {w : ℕ} (hw : 3 ≤ w) {α : ℝ} (hα : 0 < α)
    (hα1 : ((w - 1 : ℕ) : ℝ) * α < 1) {P R0 : Set ℕ} (hP : P.Infinite) (hPp : ∀ p ∈ P, p.Prime)
    (hS0 : Sparse w α P R0) :
    ∃ A : Set ℕ, A.Nonempty ∧ Sidon A ∧ (∀ᶠ n in atTop, DSumRep A (w + 1) n) ∧
      (∀ b ∈ A, ∀ M, ∃ n, M < n ∧ ¬ SumRep (A \ {b}) (w + 2) n) ∧
      (∀ D : Finset ℕ, D.Nonempty → ↑D ⊆ A → ∀ᶠ n in atTop, DSumRep (A \ ↑D) (w + 3) n) ∧
      (∀ k M, ∃ n, M < n ∧ ∀ S : Finset ℕ, (∀ v ∈ S, v ≤ n ∧ SumRep A w v) → k * S.card ≤ n) ∧
      ∃ C : ℝ, ∀ X : ℕ, (cnt A X : ℝ) ≤ C * (X : ℝ) ^ α := by
  classical
  -- the initial state
  have hR0 : R0.Nonempty := by
    obtain ⟨x, hx, -⟩ := hS0.exists_large (by omega) (admissible_one P) 0 0
    exact ⟨x, hx⟩
  set M0 := sInf R0 with hM0
  have hM0R : M0 ∈ R0 := Nat.sInf_mem hR0
  set R := R0 \ ↑({M0} : Finset ℕ) with hR
  have hRsp : Sparse w α P R := hS0.diff _
  have hRa : ∀ x ∈ R, M0 < x := by
    intro x hx
    have h1 : M0 ≤ x := Nat.sInf_le hx.1
    have h2 : x ≠ M0 := fun h => hx.2 (mem_singleton.2 h)
    omega
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, DSumRep (↑({M0} : Finset ℕ) ∪ R) (w + 1) n := by
    refine eventually_atTop.1 (eventually_cover hRsp (admissible_one P) {M0}
      (fun x hx h => h.2 hx) fun g _ => ⟨M0, mem_singleton_self _, fun _ => 0,
        Nat.modEq_one, fun _ v hv _ => hv⟩)
  have h0 : Inv w α P R0 N ⟨M0, {M0}, R, 1, 0, ∅⟩ :=
    { le := fun x hx => (mem_singleton.1 hx).le
      ne := singleton_nonempty _
      sub := fun x hx => hx.1
      above := hRa
      sparse := hRsp
      sidon := hS0.sidon.mono (Set.union_subset (fun x hx => (mem_singleton.1 hx) ▸ hM0R)
        fun x hx => hx.1)
      adm := admissible_one P
      res := fun r hr => ⟨M0, mem_singleton_self _, by dsimp only at hr ⊢; omega⟩
      cover := fun n hn => (hN n hn).mono (Set.union_subset_union_right _
        fun x hx => ⟨hx, by simp [cls, Nat.mod_one]⟩)
      from' := fun x hx => Or.inl ((mem_singleton.1 hx) ▸ hM0R)
      size := fun X => by
        have : cnt ↑(∅ : Finset ℕ) X = 0 := by simp [cnt]
        dsimp only
        rw [this, Nat.cast_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _ }
  -- the sequence of states, every natural number being scheduled infinitely often
  set bsel : ℕ → State → ℕ := fun i s =>
    if (Nat.unpair i).1 ∈ s.E then (Nat.unpair i).1 else sInf (↑s.E : Set ℕ) with hbsel
  have hbmem : ∀ i s, Inv w α P R0 N s → bsel i s ∈ s.E := by
    intro i s hs
    simp only [hbsel]
    split_ifs with h
    exacts [h, Nat.sInf_mem (s := (↑s.E : Set ℕ)) hs.ne.to_set]
  have hstep : ∀ i s, ∃ t, Inv w α P R0 N s → Inv w α P R0 N t ∧ Step w i (bsel i s) s t := by
    intro i s
    by_cases hs : Inv w α P R0 N s
    · obtain ⟨t, ht⟩ := exists_step hw hα hα1 hP hPp hS0 hs i (hbmem i s hs)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨s, fun h => (hs h).elim⟩
  choose next hnext using hstep
  set S : ℕ → State := fun i => Nat.rec ⟨M0, {M0}, R, 1, 0, ∅⟩ next i with hSd
  have hSs : ∀ i, S (i + 1) = next i (S i) := fun i => rfl
  have hInv : ∀ i, Inv w α P R0 N (S i) := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => exact (hnext i _ ih).1
  have hSt : ∀ i, Step w i (bsel i (S i)) (S i) (S (i + 1)) := fun i =>
    (hnext i _ (hInv i)).2
  have hMm : StrictMono fun i => (S i).M := strictMono_nat_of_lt_succ fun i => (hSt i).grow
  have hiM : ∀ i, i ≤ (S i).M := fun i => hMm.id_le i
  have hEm : Monotone fun i => (S i).E := monotone_nat_of_le_succ fun i => (hSt i).sub
  set A : Set ℕ := ⋃ i, ↑(S i).E with hA
  have hEA : ∀ i, ∀ x ∈ (S i).E, x ∈ A := fun i x hx => Set.mem_iUnion.2 ⟨i, hx⟩
  have hfin : ∀ D : Finset ℕ, ↑D ⊆ A → ∃ k, D ⊆ (S k).E := by
    intro D
    induction D using Finset.induction with
    | empty => exact fun _ => ⟨0, empty_subset _⟩
    | insert a D _ ih =>
      intro h
      rw [coe_insert, Set.insert_subset_iff] at h
      obtain ⟨k, hk⟩ := ih h.2
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h.1
      exact ⟨max j k, insert_subset (hEm (le_max_left _ _) hj)
        (hk.trans (hEm (le_max_right _ _)))⟩
  -- everything below a cutoff is already secured
  have hstab : ∀ i, ∀ x ∈ A, x ≤ (S i).M → x ∈ (S i).E := by
    intro i x hx hxM
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    have key : ∀ k, i ≤ k → x ∈ (S k).E → x ∈ (S i).E := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact id
      | succ k hk ih =>
        intro h
        by_cases h' : x ∈ (S k).E
        · exact ih h'
        have h1 := (hSt k).new x h h'
        have h2 : (S i).M ≤ (S k).M := hMm.monotone hk
        omega
    exact key _ (le_max_left i j) (hEm (le_max_right i j) hj)
  have hsmall : ∀ {j n} i, n ≤ (S i).M → SumRep A j n → SumRep ↑(S i).E j n := by
    rintro j n i hn ⟨x, hx, hs⟩
    exact ⟨x, fun k => hstab i _ (hx k) (le_trans
      (hs ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ k)) hn), hs⟩
  have htail : ∀ n ≥ N, DSumRep A (w + 1) n := by
    intro n hn
    obtain ⟨x, hinj, hx, hsum⟩ := (hInv n).cover n hn
    refine ⟨x, hinj, fun k => ?_, hsum⟩
    have hle : x k ≤ n := hsum ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ k)
    rcases hx k with h | h
    · exact hEA n _ h
    · have := (hInv n).above _ h.1
      have := hiM n
      omega
  refine ⟨A, ?_, ?_, eventually_atTop.2 ⟨N, htail⟩, fun b hb M => ?_, fun D hne hD => ?_,
    fun k M => ?_, ?_⟩
  · exact ⟨M0, hEA 0 _ (mem_singleton_self _)⟩
  · intro a ha b hb c hc d hd h
    have h4 : ↑({a, b, c, d} : Finset ℕ) ⊆ A := by
      simp [Set.insert_subset_iff, ha, hb, hc, hd]
    obtain ⟨k, hk⟩ := hfin _ h4
    exact (hInv k).sidon a (Or.inl (hk (by simp))) b (Or.inl (hk (by simp))) c
      (Or.inl (hk (by simp))) d (Or.inl (hk (by simp))) h
  · -- minimality
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hb
    set i := Nat.pair b (max k M) with hi
    have hij : max k M ≤ i := Nat.right_le_pair _ _
    have hbE : b ∈ (S i).E := hEm (le_trans (le_max_left _ _) hij) hk
    have hbi : bsel i (S i) = b := by
      have : (Nat.unpair i).1 = b := by rw [hi, Nat.unpair_pair]
      simp only [hbsel, this, ite_eq_left hbE]
    obtain ⟨n, hn1, hn2, hn3⟩ := (hSt i).omit_n
    rw [hbi] at hn3
    refine ⟨n, ?_, fun h => hn3 ?_⟩
    · have := hiM i
      have := le_max_right k M
      omega
    · obtain ⟨x, hx, hs⟩ := h
      refine ⟨x, fun j => ⟨hstab (i + 1) _ (hx j).1 (le_trans
        (hs ▸ single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ j)) hn2), (hx j).2⟩, hs⟩
  · -- finite deletions
    obtain ⟨k, hk⟩ := hfin D hD
    obtain ⟨a1, ha1, a2, ha2, h12, hM1, hM2, hshift⟩ := (hSt k).shift
    have ha1A := hEA (k + 1) _ ha1
    have ha2A := hEA (k + 1) _ ha2
    have ha1D : a1 ∉ D := fun h => by
      have := (hInv k).le _ (hk h)
      omega
    have ha2D : a2 ∉ D := fun h => by
      have := (hInv k).le _ (hk h)
      omega
    refine eventually_atTop.2 ⟨N + a1 + a2, fun g hg => ?_⟩
    obtain ⟨x, hinj, hx, hsum⟩ := htail (g - a1 - a2) (by omega)
    set X := univ.image x with hX
    have hXc : X.card = w + 1 := by
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hXs : ∑ v ∈ X, v = g - a1 - a2 := by rw [sum_image hinj.injOn, hsum]
    have hXA : ∀ v ∈ X, v ∈ A := by
      intro v hv
      obtain ⟨j, -, rfl⟩ := mem_image.1 hv
      exact hx j
    set I := X.filter (fun v => v ∈ D ∨ v = a1 ∨ v = a2) with hI
    have hrest : ∀ v ∈ X \ I, v ∉ D ∧ v ≠ a1 ∧ v ≠ a2 := by
      intro v hv
      obtain ⟨hvX, hvI⟩ := mem_sdiff.1 hv
      have := fun h => hvI (mem_filter.2 ⟨hvX, h⟩)
      exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr (Or.inl h)),
        fun h => this (Or.inr (Or.inr h))⟩
    rcases I.eq_empty_or_nonempty with hI0 | hIne
    · have hrest' : ∀ v ∈ X, v ∉ D ∧ v ≠ a1 ∧ v ≠ a2 := fun v hv =>
        hrest v (by rw [hI0, sdiff_empty]; exact hv)
      have h1 : a2 ∉ X := fun h => (hrest' _ h).2.2 rfl
      have h2 : a1 ∉ insert a2 X := by
        rw [mem_insert, not_or]
        exact ⟨h12, fun h => (hrest' _ h).2.1 rfl⟩
      refine dsumRep_of_finset (insert a1 (insert a2 X)) (fun v hv => ?_) ?_ ?_
      · rcases mem_insert.1 hv with rfl | hv
        · exact ⟨ha1A, ha1D⟩
        rcases mem_insert.1 hv with rfl | hv
        exacts [⟨ha2A, ha2D⟩, ⟨hXA v hv, (hrest' v hv).1⟩]
      · rw [card_insert_of_notMem h2, card_insert_of_notMem h1, hXc]
      · rw [sum_insert h2, sum_insert h1, hXs]
        omega
    have hIX : I ⊆ X := filter_subset _ _
    have hIc : I.card ≤ w + 1 := hXc ▸ card_le_card hIX
    have hIsub : I ⊆ insert a1 (insert a2 (S k).E) := by
      intro v hv
      rcases (mem_filter.1 hv).2 with h | h | h
      · exact mem_insert_of_mem (mem_insert_of_mem (hk h))
      · exact h ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (h ▸ mem_insert_self _ _)
    obtain ⟨G, hGd, hG⟩ := hshift I hIsub hIne hIc
    -- one of the `w + 2` disjoint groups avoids the rest of the representation
    obtain ⟨j, hj⟩ : ∃ j, Disjoint (G j) (X \ I) := by
      by_contra h
      have h' : ∀ j, ∃ v, v ∈ G j ∧ v ∈ X \ I := fun j => by
        by_contra h''
        exact h ⟨j, disjoint_left.2 fun v hv hv' => h'' ⟨v, hv, hv'⟩⟩
      choose f hfG hfX using h'
      have hinjf : Function.Injective f := fun j j' e => by
        by_contra hne'
        exact disjoint_left.1 (hGd j j' hne') (hfG j) (e ▸ hfG j')
      have := card_le_card (show univ.image f ⊆ X \ I from fun v hv => by
        obtain ⟨j, -, rfl⟩ := mem_image.1 hv
        exact hfX j)
      rw [card_image_of_injective _ hinjf, card_univ, Fintype.card_fin] at this
      have h2 := card_le_card (sdiff_subset (s := X) (t := I))
      omega
    obtain ⟨hGE, hGk, hGc, hGs⟩ := hG j
    refine dsumRep_of_finset (G j ∪ X \ I) (fun v hv => ?_) ?_ ?_
    · rcases mem_union.1 hv with hv | hv
      · exact ⟨hEA (k + 1) _ (hGE hv), fun h => disjoint_left.1 hGk hv (hk h)⟩
      · exact ⟨hXA v (mem_sdiff.1 hv).1, (hrest v hv).1⟩
    · rw [card_union_of_disjoint hj, hGc, card_sdiff_of_subset hIX, hXc]
      omega
    · rw [sum_union hj, hGs]
      have := sum_sdiff (f := fun v : ℕ => v) hIX
      omega
  · -- density of `w`-fold sums
    set i := max (3 * k) M with hi
    obtain ⟨n, hn1, hn2, hn3⟩ := (hSt i).thin
    have h1 := hiM i
    have h3k : 3 * k ≤ i := le_max_left _ _
    have hMi : M ≤ i := le_max_right _ _
    refine ⟨n, by omega, fun T hT => ?_⟩
    have hc := hn3 T fun v hv => ⟨(hT v hv).1,
      hsmall (i + 1) ((hT v hv).1.trans hn2) (hT v hv).2⟩
    have h2 : 3 * k * (n / (i + 1)) ≤ n :=
      (Nat.mul_le_mul_right _ (by omega : 3 * k ≤ i + 1)).trans (Nat.mul_div_le n (i + 1))
    have h4 := Nat.mul_le_mul_left (3 * k) hc
    have e : 3 * k * (2 * (n / (i + 1)) + 1) = 2 * (3 * k * (n / (i + 1))) + 3 * k := by ring
    have e' : 3 * k * T.card = 3 * (k * T.card) := by ring
    omega
  · -- counting function
    obtain ⟨C, hC⟩ := hS0.growth
    refine ⟨C + 1, fun X => ?_⟩
    have hsub : A ∩ Set.Iic X ⊆ (R0 ∩ Set.Iic X) ∪ (↑(S X).lab ∩ Set.Iic X) := by
      rintro x ⟨hx, hxX⟩
      have hxE := hstab X x hx (le_trans hxX (hiM X))
      exact ((hInv X).from' x hxE).imp (fun h => ⟨h, hxX⟩) (fun h => ⟨h, hxX⟩)
    have h1 : cnt A X ≤ cnt R0 X + cnt ↑(S X).lab X :=
      (Set.ncard_le_ncard hsub (((Set.finite_Iic X).inter_of_right _).union
        ((Set.finite_Iic X).inter_of_right _))).trans (Set.ncard_union_le _ _)
    have h2 : (cnt A X : ℝ) ≤ cnt R0 X + cnt ↑(S X).lab X := by exact_mod_cast h1
    have h3 := (hInv X).size X
    have h4 : (cnt R0 X : ℝ) ≤ C * (X : ℝ) ^ α := hC X
    linarith

end ErdosNathansonSimultaneousOrders
