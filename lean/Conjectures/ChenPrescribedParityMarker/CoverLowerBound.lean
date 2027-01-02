import Conjectures.ChenPrescribedParityMarker.OddCycles
import Conjectures.FoxWigdersonRemovalThresholds.RandomGraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Cast

/-!
# The cover bound is at least of order `t log t`

A random graph has few short cycles and no large independent set.  After deleting a vertex of each
short cycle every set that meets all odd cycles is large, but every family of cycles with congestion
two is small.
-/

namespace ChenPrescribedParityMarker

open SimpleGraph Finset FoxWigdersonRemovalThresholds

/-- The next index in cyclic order. -/
def nx {l : ℕ} (i : Fin l) : Fin l :=
  if h : i.val + 1 < l then ⟨i.val + 1, h⟩ else ⟨0, i.pos⟩

lemma nx_val {l : ℕ} (i : Fin l) :
    (i.val + 1 < l ∧ (nx i).val = i.val + 1) ∨ (i.val + 1 = l ∧ (nx i).val = 0) := by
  unfold nx
  have := i.2
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

section

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  (A : Finset Ω)

/-- The values on the closed sequence `f` lie in `A`. -/
def ShortCycle {l : ℕ} (f : Fin l → V) (ω : Sym2 V → Ω) : Prop :=
  Function.Injective f ∧ ∀ i, ω s(f i, f (nx i)) ∈ A

open Classical in
lemma card_cycles {l : ℕ} (hl : 3 ≤ l) :
    ∑ f : Fin l → V, ((univ.filter fun ω : Sym2 V → Ω => ShortCycle A f ω).card : ℝ) ≤
      (Fintype.card V * ((A.card : ℝ) / Fintype.card Ω)) ^ l *
        (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
  have h2 : ∀ f : Fin l → V, ((univ.filter fun ω : Sym2 V → Ω => ShortCycle A f ω).card : ℝ) ≤
      ((A.card : ℝ) / Fintype.card Ω) ^ l * (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
    intro f
    unfold ShortCycle
    by_cases hf : Function.Injective f
    · simp only [hf, true_and]
      have hinj : Function.Injective fun i => s(f i, f (nx i)) := ?_
      · have h := card_all_mem _ hinj A
        rw [Fintype.card_fin] at h
        exact (le_of_eq (by congr!)).trans h.le
      intro i j h
      have hi := nx_val i
      have hj := nx_val j
      rcases Sym2.eq_iff.1 h with ⟨h3, _⟩ | ⟨h3, h4⟩
      · exact hf h3
      · have h5 := congrArg Fin.val (hf h3)
        have h6 := congrArg Fin.val (hf h4)
        exact absurd h5 (by omega)
    · simp only [hf, false_and, filter_false, card_empty, Nat.cast_zero]
      positivity
  calc _ ≤ ∑ _f : Fin l → V, _ := sum_le_sum fun f _ => h2 f
    _ = _ := by simp [mul_pow, mul_assoc]

open Classical in
lemma card_independent_set (a : ℕ) :
    ((univ.filter fun ω : Sym2 V → Ω => ∃ B : Finset V, B.card = a ∧
      ∀ u ∈ B, ∀ v ∈ B, ¬ (valueGraph A ω).Adj u v).card : ℝ) ≤
      2 ^ Fintype.card V * (((Aᶜ).card : ℝ) / Fintype.card Ω) ^ (a.choose 2) *
        (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
  have h1 : (univ.filter fun ω : Sym2 V → Ω => ∃ B : Finset V, B.card = a ∧
      ∀ u ∈ B, ∀ v ∈ B, ¬ (valueGraph A ω).Adj u v) ⊆
      (univ : Finset (Finset V)).biUnion fun B => univ.filter fun ω : Sym2 V → Ω =>
        B.card = a ∧ ∀ e : {e : Sym2 B // ¬ e.IsDiag}, ω (e.1.map (↑)) ∈ Aᶜ := by
    intro ω hω
    obtain ⟨B, hB, h⟩ := (mem_filter.1 hω).2
    refine mem_biUnion.2 ⟨B, mem_univ _, mem_filter.2 ⟨mem_univ _, hB, ?_⟩⟩
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      rw [Sym2.mk_isDiag_iff] at he
      exact mem_compl.2 fun h' => h i i.2 j j.2 ⟨fun h'' => he (Subtype.ext h''), h'⟩
  have h2 : ∀ B : Finset V, ((univ.filter fun ω : Sym2 V → Ω =>
      B.card = a ∧ ∀ e : {e : Sym2 B // ¬ e.IsDiag}, ω (e.1.map (↑)) ∈ Aᶜ).card : ℝ) ≤
      (((Aᶜ).card : ℝ) / Fintype.card Ω) ^ (a.choose 2) *
        (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
    intro B
    by_cases hB : B.card = a
    · simp only [hB, true_and]
      have hinj : Function.Injective fun e : {e : Sym2 B // ¬ e.IsDiag} =>
          e.1.map (Subtype.val : B → V) :=
        fun e e' h => Subtype.ext (Sym2.map.injective Subtype.val_injective h)
      have h := card_all_mem _ hinj Aᶜ
      rw [Sym2.card_subtype_not_diag, Fintype.card_coe, hB] at h
      exact (le_of_eq (by congr!)).trans h.le
    · simp only [hB, false_and, filter_false, card_empty, Nat.cast_zero]
      positivity
  calc _ ≤ ((∑ B : Finset V, (univ.filter fun ω : Sym2 V → Ω =>
        B.card = a ∧ ∀ e : {e : Sym2 B // ¬ e.IsDiag}, ω (e.1.map (↑)) ∈ Aᶜ).card : ℕ) : ℝ) :=
        Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)
    _ ≤ ∑ _B : Finset V, _ := by
        push_cast
        exact sum_le_sum fun B _ => h2 B
    _ = _ := by simp [mul_assoc]

open Classical in
/-- The vertices at which short cycles start. -/
noncomputable def shortStarts (m : ℕ) (ω : Sym2 V → Ω) : Finset V :=
  (Ico 3 m).biUnion fun l => (univ.filter fun f : Fin l → V => ShortCycle A f ω).biUnion
    fun f => univ.filter fun v => ∃ h : 0 < l, f ⟨0, h⟩ = v

open Classical in
omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
lemma card_shortStarts (m : ℕ) (ω : Sym2 V → Ω) :
    (shortStarts A m ω).card ≤ ∑ l ∈ Ico 3 m, ∑ f : Fin l → V, if ShortCycle A f ω then 1 else 0 := by
  refine card_biUnion_le.trans (sum_le_sum fun l _ => card_biUnion_le.trans ?_)
  rw [sum_filter]
  refine sum_le_sum fun f _ => ?_
  split_ifs
  · exact card_le_one.mpr fun v hv w hw => by
      obtain ⟨_, _, rfl⟩ := mem_filter.mp hv
      obtain ⟨_, _, rfl⟩ := mem_filter.mp hw
      rfl
  · exact le_rfl

lemma sum_pow_le (m : ℕ) : ∑ l ∈ Ico 3 m, (100 : ℝ) ^ l ≤ 100 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : 3 ≤ m
    · rw [sum_Ico_succ_top h, pow_succ]
      have : (0 : ℝ) ≤ 100 ^ m := by positivity
      linarith
    · rw [Ico_eq_empty (by omega)]; simp

/-- All starts of short cycles, over all functions. -/
lemma sum_shortStarts (m : ℕ) (hp : Fintype.card V * ((A.card : ℝ) / Fintype.card Ω) = 100) :
    ∑ ω : Sym2 V → Ω, ((shortStarts A m ω).card : ℝ) ≤
      100 ^ m * (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
  classical
  calc ∑ ω : Sym2 V → Ω, ((shortStarts A m ω).card : ℝ)
      ≤ ∑ ω : Sym2 V → Ω, ∑ l ∈ Ico 3 m, ∑ f : Fin l → V,
          (if ShortCycle A f ω then (1 : ℝ) else 0) := by
        refine sum_le_sum fun ω _ => ?_
        exact_mod_cast card_shortStarts A m ω
    _ = ∑ l ∈ Ico 3 m, ∑ f : Fin l → V,
          ((univ.filter fun ω : Sym2 V → Ω => ShortCycle A f ω).card : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun f _ => ?_
        rw [sum_boole]
    _ ≤ ∑ l ∈ Ico 3 m, 100 ^ l * (Fintype.card Ω : ℝ) ^ Fintype.card (Sym2 V) := by
        refine sum_le_sum fun l hl => ?_
        rw [← hp]
        exact card_cycles A (mem_Ico.mp hl).1
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_pow_le m) (by positivity)

end

/-- The probability bound for independent sets. -/
lemma independent_small {n a : ℕ} (hn : 100 ≤ n) (ha : n ≤ 4 * a) :
    (2 : ℝ) ^ n * (((n : ℝ) - 100) / n) ^ (a.choose 2) < 1 / 2 := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have ha' : (n : ℝ) ≤ 4 * a := by exact_mod_cast ha
  have h0 : ((n : ℝ) - 100) / n ≤ Real.exp (-(100 / n)) := by
    have h1 : ((n : ℝ) - 100) / n = -(100 / n) + 1 := by field_simp; ring
    rw [h1]; exact Real.add_one_le_exp _
  have h1 : 3 * (n : ℝ) ≤ (a.choose 2 : ℕ) * (100 / n) := by
    rw [Nat.cast_choose_two, mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have h2 : (((n : ℝ) - 100) / n) ^ (a.choose 2) ≤ Real.exp (-(3 * n)) := by
    refine (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h0 _).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : (2 : ℝ) ^ n ≤ Real.exp n := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine (pow_le_pow_left₀ (by norm_num) this n).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
  have h4 : Real.exp (-(2 * n : ℝ)) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (2 * n : ℝ)]
  calc (2 : ℝ) ^ n * (((n : ℝ) - 100) / n) ^ (a.choose 2)
      ≤ Real.exp n * Real.exp (-(3 * n)) :=
        mul_le_mul h3 h2 (pow_nonneg (div_nonneg (by linarith) (by linarith)) _) (Real.exp_pos _).le
    _ = Real.exp (-(2 * n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ < 1 / 2 := h4

/-- A graph with few starts of short cycles and without large independent sets. -/
lemma exists_values {n m a : ℕ} (hn : 100 ≤ n) (ha : n ≤ 4 * a) (hm : 8 * 100 ^ m < n) :
    ∃ (A : Finset (Fin n)) (ω : Sym2 (Fin n) → Fin n), 4 * (shortStarts A m ω).card ≤ n ∧
      ∀ B : Finset (Fin n), (∀ u ∈ B, ∀ v ∈ B, ¬ (valueGraph A ω).Adj u v) → B.card < a := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 100) (by simpa using hn)
  have hAc : ((Aᶜ).card : ℝ) = n - 100 := by
    rw [card_compl, hA, Fintype.card_fin, Nat.cast_sub hn]; simp
  refine ⟨A, ?_⟩
  by_contra hcon
  push Not at hcon
  let N : ℝ := (n : ℝ) ^ Fintype.card (Sym2 (Fin n))
  have hN : 0 < N := by positivity
  let B1 := univ.filter fun ω : Sym2 (Fin n) → Fin n => n < 4 * (shortStarts A m ω).card
  let B2 := univ.filter fun ω : Sym2 (Fin n) → Fin n => ∃ B : Finset (Fin n), B.card = a ∧
      ∀ u ∈ B, ∀ v ∈ B, ¬ (valueGraph A ω).Adj u v
  have hcov : (univ : Finset (Sym2 (Fin n) → Fin n)) ⊆ B1 ∪ B2 := by
    intro ω _
    rw [mem_union]
    by_cases h : 4 * (shortStarts A m ω).card ≤ n
    · obtain ⟨B, hB, hBa⟩ := hcon ω h
      obtain ⟨B', hB', hB'a⟩ := exists_subset_card_eq hBa
      exact Or.inr (mem_filter.mpr ⟨mem_univ _, B', hB'a, fun u hu v hv => hB u (hB' hu) v (hB' hv)⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have h0 : N ≤ B1.card + B2.card := by
    have h := (card_le_card hcov).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    change (n : ℝ) ^ Fintype.card (Sym2 (Fin n)) ≤ _
    exact_mod_cast h
  have h1 : (B1.card : ℝ) < N / 2 := by
    have h2 := sum_shortStarts (V := Fin n) A m (by rw [hA, Fintype.card_fin]; field_simp; norm_num)
    have h3 : (B1.card : ℝ) * (n / 4) ≤
        ∑ ω : Sym2 (Fin n) → Fin n, ((shortStarts A m ω).card : ℝ) := by
      calc (B1.card : ℝ) * (n / 4) = ∑ _ω ∈ B1, (n / 4 : ℝ) := by simp
        _ ≤ ∑ ω ∈ B1, ((shortStarts A m ω).card : ℝ) := by
            refine sum_le_sum fun ω hω => ?_
            have : (n : ℝ) < 4 * (shortStarts A m ω).card := by exact_mod_cast (mem_filter.mp hω).2
            linarith
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    have h4 : (8 * 100 ^ m : ℝ) < n := by exact_mod_cast hm
    have h5 := h3.trans h2
    rw [Fintype.card_fin] at h5
    change (B1.card : ℝ) * (n / 4) ≤ 100 ^ m * N at h5
    by_contra h6
    push Not at h6
    have h7 : N / 2 * (n / 4) ≤ B1.card * (n / 4) := mul_le_mul_of_nonneg_right h6 (by positivity)
    have h8 : N * (8 * 100 ^ m) < N * n := mul_lt_mul_of_pos_left h4 hN
    linarith
  have h2 : (B2.card : ℝ) < N / 2 := by
    have h3 := card_independent_set (V := Fin n) A a
    rw [hAc, Fintype.card_fin] at h3
    have h4 := mul_lt_mul_of_pos_right (independent_small hn ha) hN
    have h5 : (B2.card : ℝ) ≤ 2 ^ n * (((n : ℝ) - 100) / n) ^ (a.choose 2) * N :=
      (le_of_eq (by congr!)).trans h3
    linarith
  linarith

/-- Remove all edges at the vertices of `X`. -/
def cut {V : Type} (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ X ∧ v ∉ X
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma cut_cycle {V : Type} {G : SimpleGraph V} {X : Finset V} {u : V} (c : (cut G X).Walk u u)
    (hc : c.IsCycle) : ∀ v ∈ c.support, v ∉ X := by
  intro v hv
  obtain ⟨w, hw⟩ : ∃ w, (cut G X).Adj v w := by
    obtain ⟨e, he, hve⟩ := (c.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact ⟨w, c.adj_of_mem_edges he⟩
  exact hw.2.1

/-- For suitable `n` there is a graph on `n` vertices whose cycles have length at least `m` and such
that every set that meets all odd cycles has at least `n / 4` vertices. -/
lemma exists_graph {n m : ℕ} (hn : 100 ≤ n) (hm : 8 * 100 ^ m < n) :
    ∃ H : SimpleGraph (Fin n), (∀ (u : Fin n) (c : H.Walk u u), c.IsCycle → m ≤ c.length) ∧
      ∀ S, MeetsOddCycles H S → n ≤ 4 * S.card := by
  classical
  obtain ⟨A, ω, hX, hI⟩ := exists_values (a := (n + 3) / 4) hn (by omega) hm
  obtain ⟨X, hXdef⟩ : ∃ X, X = shortStarts A m ω := ⟨_, rfl⟩
  rw [← hXdef] at hX
  refine ⟨cut (valueGraph A ω) X, fun u c hc => ?_, fun S hS => ?_⟩
  · by_contra hlt
    push Not at hlt
    have h3 := hc.three_le_length
    refine cut_cycle c hc u c.start_mem_support ?_
    rw [hXdef]
    refine mem_biUnion.mpr ⟨c.length, mem_Ico.mpr ⟨h3, hlt⟩, mem_biUnion.mpr
      ⟨fun i => c.getVert i.val, mem_filter.mpr ⟨mem_univ _, ?_, fun i => ?_⟩,
        mem_filter.mpr ⟨mem_univ _, by omega, by simp⟩⟩⟩
    · intro i j hij
      exact Fin.ext (hc.getVert_injOn' (by have := i.2; simp only [Set.mem_ofPred_eq]; omega)
        (by have := j.2; simp only [Set.mem_ofPred_eq]; omega) hij)
    · have h4 := (c.adj_getVert_succ i.2).1.2
      rcases nx_val i with ⟨_, h5⟩ | ⟨h5, h6⟩
      · simpa only [h5] using h4
      · simp only [h6, Walk.getVert_zero]
        rw [h5, Walk.getVert_length] at h4
        exact h4
  · have hcol : (cut (cut (valueGraph A ω) X) S).Colorable 2 := by
      refine colorable_of_no_odd_cycle fun u c hc ho => ?_
      have hle : cut (cut (valueGraph A ω) X) S ≤ cut (valueGraph A ω) X := fun _ _ h => h.1
      obtain ⟨v, hv, hvc⟩ := hS u (c.mapLe hle) ((Walk.isCycle_mapLe hle).mpr hc)
        (by rw [(mapLe_data hle c).2.1]; exact ho)
      rw [(mapLe_data hle c).2.2] at hvc
      exact cut_cycle c hc v hvc hv
    obtain ⟨C⟩ := hcol
    have hcl : ∀ i : Fin 2, (univ.filter fun v => v ∉ X ∧ v ∉ S ∧ C v = i).card < (n + 3) / 4 := by
      intro i
      refine hI _ fun u hu v hv huv => ?_
      obtain ⟨-, u1, u2, u3⟩ := mem_filter.mp hu
      obtain ⟨-, v1, v2, v3⟩ := mem_filter.mp hv
      exact C.valid (show (cut (cut (valueGraph A ω) X) S).Adj u v from ⟨⟨huv, u1, v1⟩, u2, v2⟩)
        (u3.trans v3.symm)
    have hall : (univ : Finset (Fin n)) ⊆ (X ∪ S) ∪
        ((univ.filter fun v => v ∉ X ∧ v ∉ S ∧ C v = 0) ∪
          (univ.filter fun v => v ∉ X ∧ v ∉ S ∧ C v = 1)) := by
      intro v _
      simp only [mem_union, mem_filter, mem_univ, true_and]
      have : C v = 0 ∨ C v = 1 := by
        generalize C v = x
        revert x; decide
      tauto
    have h1 := card_le_card hall
    have h2 := card_union_le (X ∪ S) ((univ.filter fun v => v ∉ X ∧ v ∉ S ∧ C v = 0) ∪
          (univ.filter fun v => v ∉ X ∧ v ∉ S ∧ C v = 1))
    have h3 := card_union_le X S
    have h4 := card_union_le (univ.filter fun v => v ∉ X ∧ v ∉ S ∧ C v = 0)
          (univ.filter fun v => v ∉ X ∧ v ∉ S ∧ C v = 1)
    have h5 := hcl 0
    have h6 := hcl 1
    rw [card_univ, Fintype.card_fin] at h1
    omega

/-- **The cover bound is at least of order `t log t`.**  For a constant `c > 0` and all large `t`
there is a finite graph with demands for even paths such that every terminal has exactly one
neighbour, which is not adjacent to another terminal; no `t` eligible paths, even for repeated
demands, have at most two through each vertex; and every set that meets all eligible paths has at
least `c * t * log t` vertices. -/
theorem cover_lower_bound : ∃ (c : ℝ) (t0 : ℕ), 0 < c ∧ ∀ t : ℕ, t0 ≤ t →
    ∃ (V ι : Type) (_ : Fintype V) (G : SimpleGraph V) (d : ι × Bool ↪ V),
      (∀ x, ∃ w, (∀ y, G.Adj (d x) y ↔ y = w) ∧ ∀ x', G.Adj (d x') w → x' = x) ∧
      (∀ (I : Fin t → ι) (P : ∀ j, G.Walk (d (I j, false)) (d (I j, true))),
        (∀ j, Eligible G d (fun _ => true) (I j) (P j)) →
          ∃ v, 2 < Set.ncard {j | v ∈ (P j).support}) ∧
      ∀ S : Finset V, Covers G d (fun _ => true) S → c * t * Real.log t ≤ S.card := by
  classical
  refine ⟨1 / 3200, 100 ^ 20, by norm_num, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.log 100 t := ⟨_, rfl⟩
  have ht1 : 100 ≤ t := le_trans (by norm_num) ht
  have hm20 : 20 ≤ m := by rw [hm]; exact Nat.le_log_of_pow_le (by norm_num) ht
  have hpow : 100 ^ m ≤ t := by rw [hm]; exact Nat.pow_log_le_self _ (by omega)
  have hpow' : t < 100 ^ (m + 1) := by rw [hm]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have htm : t * 20 ≤ t * m := Nat.mul_le_mul_left _ hm20
  obtain ⟨n, hn⟩ : ∃ n, n = (t * m - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨H, hg, hS⟩ := exists_graph (n := n) (m := m) (by omega) (by omega)
  have hadj : ∀ x y, (OddGraph H).Adj (leafPairs (Fin n) H.edgeSet x) y ↔ y = .inner x := by
    intro x y
    constructor
    · intro h
      rcases gadget_cases h with h | h
      · cases h
      · cases h; rfl
    · rintro rfl
      exact gadget_adj (Or.inr (GAdj.tip x))
  refine ⟨GV (Fin n) H.edgeSet, H.edgeSet, inferInstance, OddGraph H, leafPairs (Fin n) H.edgeSet,
    fun x => ⟨.inner x, hadj x, fun x' h => ?_⟩, fun I P hP => ?_, fun S hc => ?_⟩
  · exact (GV.inner.inj ((hadj x' _).mp h)).symm
  · by_contra hcon
    push Not at hcon
    have := packing_bound H hg I P hP hcon
    rw [Fintype.card_fin] at this
    omega
  · obtain ⟨S', hS', h'⟩ := (covers_iff_meets_odd_cycles H S.card).mp ⟨S, le_rfl, hc⟩
    have h1 := hS S' h'
    have h2 : t * m ≤ 16 * S.card := by omega
    have h3 : (t : ℝ) * m ≤ 16 * S.card := by exact_mod_cast h2
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have h4 : Real.log t ≤ 200 * m := by
      have h5 : Real.log t ≤ Real.log (100 ^ (m + 1)) :=
        Real.log_le_log ht0 (by exact_mod_cast hpow'.le)
      rw [Real.log_pow] at h5
      have h6 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
      have h7 : (20 : ℝ) ≤ m := by exact_mod_cast hm20
      push_cast at h5
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left h4 ht0.le
    nlinarith

/-- Every function `f` that can serve as the bound in `parity_packing_or_cover`, even only for
demands that all ask for even paths, is at least a constant times `t log t` for large `t`. -/
theorem bound_lower_bound : ∃ (c : ℝ) (t0 : ℕ), 0 < c ∧ ∀ f : ℕ → ℕ,
    (∀ (t : ℕ) (V ι : Type) [Fintype V] (G : SimpleGraph V) (d : ι × Bool ↪ V),
      Packing G d (fun _ => true) t 2 ∨
        ∃ S : Finset V, S.card ≤ f t ∧ Covers G d (fun _ => true) S) →
    ∀ t : ℕ, t0 ≤ t → c * t * Real.log t ≤ f t := by
  obtain ⟨c, t0, hc, h⟩ := cover_lower_bound
  refine ⟨c, t0, hc, fun f hf t ht => ?_⟩
  obtain ⟨V, ι, _, G, d, _, h1, h2⟩ := h t ht
  rcases hf t V ι G d with ⟨I, P, hP, hcg⟩ | ⟨S, hS, hh⟩
  · obtain ⟨v, hv⟩ := h1 I P hP
    exact absurd (hcg v) (by omega)
  · exact (h2 S hh).trans (by exact_mod_cast hS)

end ChenPrescribedParityMarker
