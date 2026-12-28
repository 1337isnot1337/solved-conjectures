import Conjectures.RothbergerPropertySorgenfrey.Coding
import Mathlib.Order.Ideal
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.List.Infix

/-!
# Martin numbers and a set that separates the two families

The definitions of the cardinals `𝔪` and `𝔪_countable` follow D. H. Fremlin, *Measure Theory*,
511Dg and 517O.  If `𝔪_countable = 𝔠`, there is a set of reals that has Rothberger's property for
the usual topology and does not have it for the Sorgenfrey topology.
-/

open Set Topology Cardinal

namespace RothbergerPropertySorgenfrey

/-- Any two members of `R` have a common upper bound in `P`. -/
def IsUpLinked {P : Type*} [PartialOrder P] (R : Set P) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ∃ c, a ≤ c ∧ b ≤ c

/-- `𝒬` is a family of cofinal subsets of `P`, and for some `p` no upwards-linked subset of `P`
that contains `p` meets every member of `𝒬`. -/
def IsMartinFamily (P : Type) [PartialOrder P] (𝒬 : Set (Set P)) : Prop :=
  (∀ Q ∈ 𝒬, IsCofinal Q) ∧
    ∃ p : P, ¬∃ R : Set P, p ∈ R ∧ IsUpLinked R ∧ ∀ Q ∈ 𝒬, (R ∩ Q).Nonempty

/-- `P` is upwards-ccc: every set of pairwise incompatible elements is countable. -/
def IsUpCCC (P : Type) [PartialOrder P] : Prop :=
  ∀ A : Set P, (A.Pairwise fun a b => ¬∃ c, a ≤ c ∧ b ≤ c) → A.Countable

/-- `𝔪_countable`, the least cardinal of a family as in `IsMartinFamily` for a countable partially
ordered set. -/
noncomputable def mCountable : Cardinal.{0} :=
  sInf {κ | ∃ (P : Type) (_ : PartialOrder P), Countable P ∧ ∃ 𝒬, IsMartinFamily P 𝒬 ∧ #𝒬 = κ}

/-- `𝔪`, the least cardinal of a family as in `IsMartinFamily` for an upwards-ccc partially ordered
set. -/
noncomputable def mCCC : Cardinal.{0} :=
  sInf {κ | ∃ (P : Type) (_ : PartialOrder P), IsUpCCC P ∧ ∃ 𝒬, IsMartinFamily P 𝒬 ∧ #𝒬 = κ}

/-- Martin's axiom, `𝔪 = 𝔠`. -/
def MartinsAxiom : Prop := mCCC = 𝔠

/-- The continuum hypothesis, `ℵ₁ = 𝔠`. -/
def ContinuumHypothesis : Prop := (ℵ₁ : Cardinal.{0}) = 𝔠

/-- A set of lists such that any two members have a common extension determines a sequence. -/
theorem exists_limit {α : Type*} [Inhabited α] {R : Set (List α)}
    (hR : ∀ a ∈ R, ∀ b ∈ R, ∃ c, a <+: c ∧ b <+: c) :
    ∃ f : ℕ → α, ∀ s ∈ R, ∀ n (h : n < s.length), s[n] = f n := by
  have : ∀ n, ∃ a : α, ∀ s ∈ R, ∀ h : n < s.length, s[n] = a := by
    intro n
    by_cases h : ∃ s ∈ R, n < s.length
    · obtain ⟨s, hs, hn⟩ := h
      refine ⟨s[n], fun t ht hnt => ?_⟩
      obtain ⟨c, hsc, htc⟩ := hR s hs t ht
      rw [hsc.getElem hn, htc.getElem hnt]
    · exact ⟨default, fun s hs hn => absurd ⟨s, hs, hn⟩ h⟩
  choose f hf using this
  exact ⟨f, fun s hs n h => hf n s hs h⟩

/-- The order of end extension on finite sequences. -/
@[instance_reducible] def prefixOrder (α : Type) : PartialOrder (List α) where
  le a b := a <+: b
  le_refl a := List.prefix_refl a
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm _ _ h h' := h.eq_of_length_le h'.length_le

theorem exists_martinFamily_card_le :
    ∃ (P : Type) (_ : PartialOrder P), Countable P ∧ ∃ 𝒬, IsMartinFamily P 𝒬 ∧ #𝒬 ≤ 𝔠 := by
  let o := prefixOrder Bool
  let Q : (ℕ → Bool) → Set (List Bool) := fun f => {s | ∃ n, ∃ h : n < s.length, s[n] ≠ f n}
  refine ⟨List Bool, o, inferInstance, range Q, ⟨?_, [], ?_⟩, ?_⟩
  · rintro _ ⟨f, rfl⟩ s
    exact ⟨s ++ [!f s.length], ⟨s.length, by simp, by simp⟩, List.prefix_append _ _⟩
  · rintro ⟨R, -, hR, hQ⟩
    obtain ⟨f, hf⟩ := exists_limit hR
    obtain ⟨s, hs, n, hn, h⟩ := hQ (Q f) ⟨f, rfl⟩
    exact h (hf s hs n hn)
  · refine mk_range_le.trans ?_
    simp

theorem mCountable_le_continuum : mCountable ≤ 𝔠 := by
  obtain ⟨P, o, hP, 𝒬, h𝒬, hc⟩ := exists_martinFamily_card_le
  exact (show mCountable ≤ #𝒬 from csInf_le' ⟨P, o, hP, 𝒬, h𝒬, rfl⟩).trans hc

theorem mCCC_le_mCountable : mCCC ≤ mCountable := by
  refine csInf_le_csInf' ?_ ?_
  · obtain ⟨P, o, hP, 𝒬, h𝒬, -⟩ := exists_martinFamily_card_le
    exact ⟨_, P, o, hP, 𝒬, h𝒬, rfl⟩
  · rintro κ ⟨P, o, hP, h⟩
    exact ⟨P, o, fun A _ => A.to_countable, h⟩

theorem aleph_one_le_mCountable : ℵ₁ ≤ mCountable := by
  refine le_csInf ?_ ?_
  · obtain ⟨P, o, hP, 𝒬, h𝒬, -⟩ := exists_martinFamily_card_le
    exact ⟨_, P, o, hP, 𝒬, h𝒬, rfl⟩
  · rintro κ ⟨P, o, -, 𝒬, ⟨hc, p, hp⟩, rfl⟩
    rw [aleph_one_le_iff]
    by_contra hcon
    have : Countable 𝒬 := mk_le_aleph0_iff.1 (not_lt.1 hcon)
    have := Encodable.ofCountable 𝒬
    let D : 𝒬 → Order.Cofinal P := fun Q => ⟨Q, hc Q Q.2⟩
    refine hp ⟨Order.idealOfCofinals p D, Order.mem_idealOfCofinals p D, ?_, ?_⟩
    · intro a ha b hb
      obtain ⟨c, -, h1, h2⟩ := (Order.idealOfCofinals p D).directed a ha b hb
      exact ⟨c, h1, h2⟩
    · intro Q hQ
      obtain ⟨x, hx, hx'⟩ := Order.cofinal_meets_idealOfCofinals p D ⟨Q, hQ⟩
      exact ⟨x, hx', hx⟩

theorem mCountable_eq_of_martinsAxiom (h : MartinsAxiom) : mCountable = 𝔠 :=
  le_antisymm mCountable_le_continuum (h.symm.le.trans mCCC_le_mCountable)

theorem mCountable_eq_of_continuumHypothesis (h : ContinuumHypothesis) : mCountable = 𝔠 :=
  le_antisymm mCountable_le_continuum (h.symm.le.trans aleph_one_le_mCountable)

/-- Fewer than `𝔪_countable` cofinal subsets of a countable partially ordered set are met by one
upwards-linked set. -/
theorem exists_linked (P : Type) (o : PartialOrder P) [Countable P] (p : P) {ι : Type}
    (hι : #ι < mCountable) (Q : ι → Set P) (hQ : ∀ i, IsCofinal (Q i)) :
    ∃ R : Set P, IsUpLinked R ∧ ∀ i, (R ∩ Q i).Nonempty := by
  by_contra hcon
  have : IsMartinFamily P (range Q) := by
    refine ⟨by rintro _ ⟨i, rfl⟩; exact hQ i, p, ?_⟩
    rintro ⟨R, -, hR, h⟩
    exact hcon ⟨R, hR, fun i => h _ ⟨i, rfl⟩⟩
  have hle : mCountable ≤ #(range Q) := csInf_le' ⟨P, o, inferInstance, _, this, rfl⟩
  exact absurd (hle.trans mk_range_le) (not_le.2 hι)

/-- Sets of reals of cardinal less than `𝔪_countable` have strong measure zero. -/
theorem strongMeasureZero_of_mk_lt {A : Set ℝ} (hA : #A < mCountable) : StrongMeasureZero A := by
  intro ε hε
  obtain ⟨R, hR, hRQ⟩ := exists_linked (List ℚ) (prefixOrder ℚ) [] hA
    (fun x => {s | ∃ n, ∃ h : n < s.length, |(x : ℝ) - s[n]| < ε n / 2}) (by
      intro x s
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn
        (show (x : ℝ) - ε s.length / 2 < x by linarith [hε s.length])
      refine ⟨s ++ [q], ⟨s.length, by simp, ?_⟩, List.prefix_append _ _⟩
      rw [List.getElem_concat_length rfl, abs_lt]
      constructor <;> linarith [hε s.length])
  obtain ⟨f, hf⟩ := exists_limit hR
  refine ⟨fun n => {y | |y - f n| < ε n / 2}, ?_, ?_⟩
  · intro n x hx y hy
    rw [mem_ofPred_eq, abs_lt] at hx hy
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · intro x hx
    obtain ⟨s, hs, n, hn, h⟩ := hRQ ⟨x, hx⟩
    rw [hf s hs n hn] at h
    exact mem_iUnion.2 ⟨n, h⟩

/-- The indicator function of a finite set. -/
def fin (F : Finset ℕ) : ℕ → Bool := fun n => decide (n ∈ F)

/-- The finite conditions: a finite set `F ⊆ {0, …, N - 1}` whose `n`-th element is never `y n`. -/
def Cond (y : ℕ → ℕ) : Type :=
  {p : Finset ℕ × ℕ // (∀ i ∈ p.1, i < p.2) ∧ ∀ k ∈ p.1, y (p.1.filter (· < k)).card ≠ k}

/-- End extension of conditions. -/
@[instance_reducible] def condOrder (y : ℕ → ℕ) : PartialOrder (Cond y) where
  le p q := p.1.2 ≤ q.1.2 ∧ ∀ i < p.1.2, i ∈ q.1.1 ↔ i ∈ p.1.1
  le_refl _ := ⟨le_rfl, fun _ _ => Iff.rfl⟩
  le_trans _ _ _ h h' :=
    ⟨h.1.trans h'.1, fun i hi => (h'.2 i (hi.trans_le h.1)).trans (h.2 i hi)⟩
  le_antisymm p q h h' := by
    refine Subtype.ext (Prod.ext (Finset.ext fun i => ?_) (le_antisymm h.1 h'.1))
    exact ⟨fun hi => (h.2 i (p.2.1 i hi)).2 hi, fun hi => (h'.2 i (q.2.1 i hi)).2 hi⟩

/-- For fewer than `𝔪_countable` open sets that contain all points `pt 0 f` with finitely many
digits `true`, there is a point `pt 0 Z` in all of them such that `Z` has infinitely many digits
`true` and the `n`-th of their positions is never `y n`. -/
theorem exists_evading (y : ℕ → ℕ) {ι : Type} (hι : #ι < mCountable) (U : ι → Set ℝ)
    (hU : ∀ i, IsOpen (U i)) (hfin : ∀ i F, pt 0 (fin F) ∈ U i) :
    ∃ Z : ℕ → Bool, InfOften Z ∧ (∀ i, pt 0 Z ∈ U i) ∧
      ∀ k, Z k = true → y (Nat.count (fun i => Z i = true) k) ≠ k := by
  classical
  let o := condOrder y
  have hcard : #(ι ⊕ ℕ) < mCountable := by
    rw [mk_sum, lift_id, lift_id, mk_nat]
    have h0 : ℵ₀ < mCountable := aleph_one_le_iff.1 aleph_one_le_mCountable
    exact add_lt_of_lt h0.le hι h0
  have : Countable (Cond y) := by unfold Cond; infer_instance
  let Q : ι ⊕ ℕ → Set (Cond y) := Sum.elim
    (fun i => {p | ∀ Z : ℕ → Bool, (∀ n < p.1.2, Z n = true ↔ n ∈ p.1.1) → pt 0 Z ∈ U i})
    (fun m => {p | ∃ n ∈ p.1.1, m ≤ n})
  obtain ⟨R, hR, hRQ⟩ := exists_linked (Cond y) o ⟨(∅, 0), by simp, by simp⟩ hcard Q (by
    rintro (i | m) ⟨⟨F, N⟩, hN, hF⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU i) _ (hfin i F)
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < r * (2 / 3) by positivity)
        (show (1 : ℝ) / 3 < 1 by norm_num)
      refine ⟨⟨(F, max N M), fun i hi => (hN i hi).trans_le (le_max_left _ _), hF⟩, ?_,
        le_max_left _ _, fun _ _ => Iff.rfl⟩
      intro Z hZ
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : ∀ n < M, fin F n = Z n := by
        intro n hn
        have := hZ n (hn.trans_le (le_max_right _ _))
        rw [Bool.eq_iff_iff, this]
        simp [fin]
      have h2 := abs_sig_sub_le h1
      have h3 : pt 0 Z - pt 0 (fin F) = sig (fin F) - sig Z := by unfold pt; ring
      rw [h3]
      linarith
    · obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, N ≤ k ∧ m ≤ k ∧ y F.card ≠ k :=
        ⟨max (max N m) (y F.card + 1), by omega, by omega, by omega⟩
      have hfil : ∀ j ≤ k, (insert k F).filter (· < j) = F.filter (· < j) := by
        intro j hj
        rw [Finset.filter_insert, ite_eq_right (by omega)]
      refine ⟨⟨(insert k F, k + 1), ?_, ?_⟩, ⟨k, Finset.mem_insert_self _ _, hk2⟩, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Nat.lt_succ_self _
        · have := hN i hi
          simp only at this ⊢
          omega
      · intro j hj
        simp only at hj ⊢
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [hfil _ le_rfl, Finset.filter_true_of_mem fun i hi => (hN i hi).trans_le hk1]
          exact hk3
        · rw [hfil _ ((hN j hj).le.trans hk1)]
          exact hF j hj
      · exact hk1.trans (Nat.le_succ k)
      · intro i hi
        simp only at hi
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | h)
          · omega
          · exact h
        · exact Or.inr)
  let Z : ℕ → Bool := fun n => decide (∃ p ∈ R, n ∈ p.1.1)
  have hZ : ∀ p ∈ R, ∀ n < p.1.2, Z n = true ↔ n ∈ p.1.1 := by
    intro p hp n hn
    simp only [Z, decide_eq_true_eq]
    refine ⟨?_, fun h => ⟨p, hp, h⟩⟩
    rintro ⟨q, hq, h⟩
    obtain ⟨c, hpc, hqc⟩ := hR p hp q hq
    exact (hpc.2 n hn).1 ((hqc.2 n (q.2.1 n h)).2 h)
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro m
    obtain ⟨p, hp, n, hn, hmn⟩ := hRQ (Sum.inr m)
    exact ⟨n, hmn, (hZ p hp n (p.2.1 n hn)).2 hn⟩
  · intro i
    obtain ⟨p, hp, h⟩ := hRQ (Sum.inl i)
    exact h Z (hZ p hp)
  · intro k hk
    obtain ⟨p, hp, hkp⟩ := of_decide_eq_true hk
    have hkN := p.2.1 k hkp
    have : Nat.count (fun i => Z i = true) k = (p.1.1.filter (· < k)).card := by
      rw [Nat.count_eq_card_filter_range]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hZ p hp i (h1.trans hkN)).1 h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (hZ p hp i (h2.trans hkN)).2 h1⟩
    rw [this]
    exact p.2.2 k hkp

/-- If `𝔪_countable = 𝔠`, the two families are different. -/
theorem exists_mem_usual_not_mem_sorgenfrey (h : mCountable = 𝔠) :
    ∃ A ∈ Rbg ℝ usual, A ∉ Rbg ℝ sorgenfrey := by
  classical
  -- a list of all pairs of a sequence of positive numbers and a sequence of positions
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  let T := {ε : ℕ → ℝ // ∀ n, 0 < ε n} × (ℕ → ℕ)
  have hT : #T ≤ #I := by
    rw [mk_ord_toType, mk_prod, lift_id, lift_id]
    refine (mul_le_mul' (mk_subtype_le _) le_rfl).trans ?_
    simp [mk_real]
  have : Nonempty T := ⟨⟨⟨fun _ => 1, fun _ => one_pos⟩, fun _ => 0⟩⟩
  obtain ⟨e, he⟩ : ∃ e : I → T, Function.Surjective e := by
    obtain ⟨g⟩ := hT
    exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩
  obtain ⟨d, hd⟩ := (countable_range fun F : Finset ℕ => pt 0 (fin F)).exists_eq_range
    (range_nonempty _)
  let U : I → Set ℝ := fun i => ⋃ n, Metric.ball (d n) ((e i).1.1 (2 * n) / 2)
  have hU : ∀ i, IsOpen (U i) := fun i => isOpen_iUnion fun n => Metric.isOpen_ball
  have hUfin : ∀ i F, pt 0 (fin F) ∈ U i := by
    intro i F
    obtain ⟨n, hn⟩ : pt 0 (fin F) ∈ range d := hd ▸ ⟨F, rfl⟩
    exact mem_iUnion.2 ⟨n, hn ▸ Metric.mem_ball_self (half_pos ((e i).1.2 _))⟩
  have hsmall : ∀ i : I, #(Iio i) < mCountable := by
    intro i
    have := mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])
    rw [mk_ord_toType] at this
    exact this.trans_eq h.symm
  have hex := fun i : I => exists_evading (e i).2 (hsmall i) (fun j => U j) (fun j => hU j)
    (fun j => hUfin j)
  choose Z hZinf hZU hZe using hex
  refine ⟨range fun i => pt 0 (Z i), ?_, ?_⟩
  · rw [mem_rbg_usual_iff]
    intro ε hε
    obtain ⟨i, hi⟩ := he (⟨ε, hε⟩, fun _ => 0)
    have hrest : StrongMeasureZero ((fun j => pt 0 (Z j)) '' Iic i) := by
      refine strongMeasureZero_of_mk_lt (mk_image_le.trans_lt ?_)
      rw [← Iio_insert]
      refine (mk_insert_le).trans_lt ?_
      have h0 : ℵ₀ < mCountable := aleph_one_le_iff.1 aleph_one_le_mCountable
      exact add_lt_of_lt h0.le (hsmall i) (one_lt_aleph0.trans h0)
    obtain ⟨J, hJ, hJc⟩ := hrest (fun n => ε (2 * n + 1)) fun n => hε _
    refine ⟨fun n => if n % 2 = 0 then Metric.ball (d (n / 2)) (ε n / 2) else J (n / 2), ?_, ?_⟩
    · intro n x hx y hy
      simp only at hx hy
      split_ifs at hx hy with hn
      · linarith [dist_triangle_right x y (d (n / 2)), Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
      · have := hJ _ x hx y hy
        rwa [show 2 * (n / 2) + 1 = n by omega] at this
    · rintro _ ⟨j, rfl⟩
      rcases le_or_gt j i with hj | hj
      · obtain ⟨n, hn⟩ := mem_iUnion.1 (hJc ⟨j, hj, rfl⟩)
        refine mem_iUnion.2 ⟨2 * n + 1, ?_⟩
        rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]
        exact hn
      · obtain ⟨n, hn⟩ := mem_iUnion.1 (hZU j ⟨i, hj⟩)
        refine mem_iUnion.2 ⟨2 * n, ?_⟩
        rw [ite_eq_left (by omega), show 2 * n / 2 = n by omega]
        simp only [hi] at hn
        exact hn
  · intro hA
    obtain ⟨G, hG, hAG⟩ := hA (fun n => {G | IsOpen[sorgenfrey] G ∧ ∃ k, ∀ f, InfOften f →
        pt 0 f ∈ G → f k = true ∧ Nat.count (fun i => f i = true) k = n}) (by
      intro n
      have hcov : ∀ y : ℝ, ∃ G, (IsOpen[sorgenfrey] G ∧ ∃ k, ∀ f, InfOften f →
          pt 0 f ∈ G → f k = true ∧ Nat.count (fun i => f i = true) k = n) ∧ y ∈ G := by
        intro y
        rcases local_structure y with ⟨V, hV, hy, hVe⟩ | ⟨l, f, hf, rfl, hloc⟩
        · exact ⟨V, ⟨hV, 0, fun f hf h => absurd h (hVe 0 f hf)⟩, hy⟩
        · have hinf : (Set.ofPred fun i => f i = true).Infinite := by
            refine Set.infinite_of_not_bddAbove ?_
            rintro ⟨b, hb⟩
            obtain ⟨m, hm, hfm⟩ := hf (b + 1)
            have := hb hfm
            omega
          obtain ⟨V, hV, hy, hVe⟩ := hloc (Nat.nth (fun i => f i = true) n + 1)
          refine ⟨V, ⟨isOpen_sorgenfrey_of_isOpen hV, Nat.nth (fun i => f i = true) n,
            fun g _ hgV => ?_⟩, hy⟩
          obtain ⟨-, hag⟩ := hVe 0 g hgV
          constructor
          · rw [hag _ (Nat.lt_succ_self _)]
            exact Nat.nth_mem_of_infinite hinf n
          · refine Eq.trans ?_ (Nat.count_nth_of_infinite hinf n)
            rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
            congr 1
            refine Finset.filter_congr fun i hi => ?_
            rw [hag i ((Finset.mem_range.1 hi).trans (Nat.lt_succ_self _))]
      refine ⟨?_, fun G hG => hG.1, eq_univ_of_forall fun y => ?_⟩
      · obtain ⟨G, hG, -⟩ := hcov 0
        exact ⟨G, hG⟩
      · obtain ⟨G, hG, hy⟩ := hcov y
        exact ⟨G, hG, hy⟩)
    choose _ y hy using hG
    obtain ⟨i, hi⟩ := he (⟨fun _ => 1, fun _ => one_pos⟩, y)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAG ⟨i, rfl⟩)
    obtain ⟨h1, h2⟩ := hy n (Z i) (hZinf i) hn
    refine hZe i _ h1 ?_
    rw [h2, hi]

end RothbergerPropertySorgenfrey
