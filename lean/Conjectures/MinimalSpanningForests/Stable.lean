import Conjectures.MinimalSpanningForests.Constants
import Conjectures.MinimalSpanningForests.Perc

/-!
# Bad vertices, blobs and stable events

Lemma 1 (a) and (b), Lemma 2 and Lemma 3 of the written proof. Here `M = Nat.card B ≥ 200` and
`1 / 2 ≤ p`.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph touching mem_touching)

namespace MinimalSpanningForests

variable {B : Type} [Group B] [Finite B]

/-- Every `A`-edge with exactly one endpoint in `Z` is closed. -/
def AC (p : ℝ) (Z : Finset (Gam B)) : Set (Om B) := {ω | ∀ e ∈ abd Z, p < (ω e : ℝ)}

lemma not_open_of_AC {p : ℝ} {Z : Finset (Gam B)} {ω : Om B} (h : ω ∈ AC p Z) {x y : Gam B}
    (hx : x ∈ Z) (hy : y ∉ Z) : ¬ (hg ∅ ω p).Adj x y := by
  rintro hadj
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg_empty_adj.1 hadj
  exact (h ⟨s(x, y), h1⟩ (mem_abd.2 ⟨x, hx, y, hy, h3, rfl⟩)).not_ge h2

lemma law_AC_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (Z : Finset (Gam B)) :
    law (Gr B) (AC p Z) ≤ qq p ^ (2 * Nat.card B * Z.card) := by
  rw [AC, law_closed h0 h1]
  exact pow_le_pow_right_of_le_one' (qq_le_one h0) (two_mul_le_card_abd Z)

/-- The exploration argument for Lemma 1 (a): the sets already explored are collected in `Z`. -/
lemma law_bad_aux {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {s E : ℝ≥0∞} (hs : s ≤ 1)
    (hsq : qq p ^ (2 * Nat.card B) ≤ s ^ 2)
    (hE : ∀ x : Gam B, ∑' W : an (Gr B) x, s ^ (W : Finset (Gam B)).card ≤ E)
    (X : Finset (Gam B)) [DecidableEq (Gam B)] : ∀ Z : Finset (Gam B),
      law (Gr B) (AC p Z ∩ {ω | ∀ x ∈ X, ¬ good ω p x}) ≤
        s ^ Z.card * s ^ (Z ∪ X).card * (1 + E) ^ X.card := by
  induction X using Finset.induction_on with
  | empty =>
    intro Z
    refine (measure_mono inter_subset_left).trans ((law_AC_le h0 h1 Z).trans ?_)
    rw [Finset.union_empty, Finset.card_empty, pow_zero, mul_one, ← pow_add, ← two_mul,
      pow_mul s, pow_mul (qq p)]
    exact pow_le_pow_left' hsq _
  | insert x X hxX ih =>
    intro Z
    by_cases hx : x ∈ Z
    · have e : Z ∪ insert x X = Z ∪ X := by
        rw [Finset.union_insert, Finset.insert_eq_self.2 (Finset.mem_union_left _ hx)]
      rw [e, Finset.card_insert_of_notMem hxX, pow_succ, ← mul_assoc]
      refine (measure_mono (inter_subset_inter_right _ fun ω
        (h : ∀ y ∈ insert x X, ¬ good ω p y) y hy ↦ h y (Finset.mem_insert_of_mem hy))).trans ((ih Z).trans ?_)
      exact le_mul_of_one_le_right' le_self_add
    · have hsub : AC p Z ∩ {ω | ∀ y ∈ insert x X, ¬ good ω p y} ⊆
          ⋃ W : {W : an (Gr B) x // Disjoint Z (W : Finset (Gam B))},
            AC p (Z ∪ (W.1 : Finset (Gam B))) ∩ {ω | ∀ y ∈ X, ¬ good ω p y} := by
        rintro ω ⟨hZ, hb⟩
        have hfin : {y | (hg ∅ ω p).Reachable x y}.Finite :=
          not_infinite.1 (hb x (Finset.mem_insert_self _ _))
        have hW : ∀ y, y ∈ hfin.toFinset ↔ (hg ∅ ω p).Reachable x y := fun y ↦ hfin.mem_toFinset
        have hnZ : ∀ y, (hg ∅ ω p).Reachable x y → y ∉ Z := by
          intro y ⟨q⟩ hy
          obtain ⟨d, -, hd1, hd2⟩ := q.exists_boundary_dart ((Z : Set (Gam B))ᶜ) hx
            (fun h ↦ h hy)
          have hd1 : d.fst ∉ Z := hd1
          have hd2 : d.snd ∈ Z := by simpa using hd2
          exact not_open_of_AC hZ hd2 hd1 d.adj.symm
        refine mem_iUnion.2 ⟨⟨⟨hfin.toFinset, mem_an_of_component (hg_le ∅ ω p) hW⟩, ?_⟩, ?_, ?_⟩
        · exact Finset.disjoint_left.2 fun y hy hy' ↦ hnZ y ((hW y).1 hy') hy
        · intro e he
          obtain ⟨y, hy, z, hz, hyz, hes⟩ := mem_abd.1 he
          rw [Finset.mem_union, not_or] at hz
          rcases Finset.mem_union.1 hy with hy | hy
          · exact hZ e (mem_abd.2 ⟨y, hy, z, hz.1, hyz, hes⟩)
          · by_contra hcon
            push Not at hcon
            refine hz.2 ((hW z).2 (((hW y).1 hy).trans (SimpleGraph.Adj.reachable ?_)))
            have h' : (Gr B).Adj y z := gr_adj.2 (Or.inl hyz)
            have : e = ⟨s(y, z), h'⟩ := Subtype.ext hes
            exact hg_empty_adj.2 ⟨⟨h', this ▸ hcon⟩, hyz⟩
        · exact fun y hy ↦ hb y (Finset.mem_insert_of_mem hy)
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
      have hterm : ∀ W : {W : an (Gr B) x // Disjoint Z (W : Finset (Gam B))},
          law (Gr B) (AC p (Z ∪ (W.1 : Finset (Gam B))) ∩ {ω | ∀ y ∈ X, ¬ good ω p y}) ≤
            s ^ (W.1 : Finset (Gam B)).card *
              (s ^ Z.card * s ^ (Z ∪ insert x X).card * (1 + E) ^ X.card) := by
        intro W
        refine (ih _).trans ?_
        rw [Finset.card_union_of_disjoint W.2, pow_add]
        calc s ^ Z.card * s ^ (W.1 : Finset (Gam B)).card *
              s ^ (Z ∪ (W.1 : Finset (Gam B)) ∪ X).card * (1 + E) ^ X.card
            ≤ s ^ Z.card * s ^ (W.1 : Finset (Gam B)).card *
              s ^ (Z ∪ insert x X).card * (1 + E) ^ X.card := by
              gcongr 2
              · refine pow_le_pow_right_of_le_one' hs (Finset.card_le_card ?_)
                intro y hy
                rcases Finset.mem_union.1 hy with hy | hy
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
                · rcases Finset.mem_insert.1 hy with rfl | hy
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ W.1.2.1)
                  · exact Finset.mem_union_right _ hy
          _ = _ := by ring
      refine (ENNReal.tsum_le_tsum hterm).trans ?_
      rw [ENNReal.tsum_mul_right]
      have h2 : ∑' W : {W : an (Gr B) x // Disjoint Z (W : Finset (Gam B))},
          s ^ (W.1 : Finset (Gam B)).card ≤ E :=
        (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun W : an (Gr B) x ↦ s ^ (W : Finset (Gam B)).card).trans (hE x)
      rw [Finset.card_insert_of_notMem hxX, pow_succ, ← mul_assoc (s ^ Z.card * _), mul_comm]
      exact mul_le_mul_right (h2.trans le_add_self) _

lemma tsum_sth_le (hM : 200 ≤ Nat.card B) (x : Gam B) :
    ∑' W : an (Gr B) x, sth (Nat.card B) ^ (W : Finset (Gam B)).card ≤ eps (Nat.card B) := by
  refine (tsum_an_le degreeLE (by omega) x fun n ↦ sth (Nat.card B) ^ n).trans ?_
  simp_rw [← mul_pow]
  exact tsum_grow_sth hM

/-- **Lemma 1 (a).** `P(X ⊆ Bad) ≤ ε ^ |X|`. -/
theorem law_bad_le (hM : 200 ≤ Nat.card B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1)
    (X : Finset (Gam B)) :
    law (Gr B) {ω | ∀ x ∈ X, ¬ good ω p x} ≤ eps (Nat.card B) ^ X.card := by
  classical
  have hp : 0 ≤ p := by linarith
  have h := law_bad_aux hp h1 (sth_le_one hM) (s := sth (Nat.card B)) (E := eps (Nat.card B)) (by
    rw [qq_pow hM]
    exact (mul_le_of_le_one_right' (qq_le_one hp)).trans (th_le hM h0)) (tsum_sth_le hM) X ∅
  have e : AC p (∅ : Finset (Gam B)) = univ := by
    ext ω
    refine ⟨fun _ ↦ trivial, fun _ e he ↦ ?_⟩
    obtain ⟨x, hx, -⟩ := mem_abd.1 he
    simp at hx
  rw [e, univ_inter, Finset.empty_union, Finset.card_empty, pow_zero, one_mul, ← mul_pow] at h
  exact h.trans (pow_le_pow_left' (sth_mul_le hM) _)

lemma law_bad_one (hM : 200 ≤ Nat.card B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B) :
    law (Gr B) {ω | ¬ good ω p x} ≤ eps (Nat.card B) := by
  have := law_bad_le hM h0 h1 {x}
  simpa using this

/-! ## Blobs -/

/-- The graph induced by the bad vertices. Its components are the blobs. -/
def badG (ω : Om B) (p : ℝ) : SimpleGraph (Gam B) where
  Adj x y := (Gr B).Adj x y ∧ ¬ good ω p x ∧ ¬ good ω p y
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ ↦ ⟨h.symm, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ (Gr B).irrefl h.1⟩

omit [Finite B] in
lemma badG_le (ω : Om B) (p : ℝ) : badG ω p ≤ Gr B := fun _ _ h ↦ h.1

/-- `W` is a finite union of blobs. -/
def UB (ω : Om B) (p : ℝ) (W : Finset (Gam B)) : Prop :=
  (∀ x ∈ W, ¬ good ω p x) ∧ ∀ x ∈ W, ∀ y ∉ W, (Gr B).Adj x y → good ω p y

/-- All blobs are finite. -/
def Bl (ω : Om B) (p : ℝ) : Prop := ∀ x, ¬ good ω p x → ∃ W ∈ an (Gr B) x, UB ω p W

/-- **Lemma 1 (b).** Almost surely all blobs are finite. -/
theorem ae_Bl (hM : 200 ≤ Nat.card B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) :
    ∀ᵐ ω ∂law (Gr B), Bl ω p := by
  refine ae_all_iff.2 fun x ↦ ?_
  have hinf : law (Gr B) {ω | {y | (badG ω p).Reachable x y}.Infinite ∧ ¬ good ω p x} = 0 := by
    have hn : ∀ n : ℕ, law (Gr B) {ω | {y | (badG ω p).Reachable x y}.Infinite ∧ ¬ good ω p x} ≤
        2⁻¹ ^ (n + 1) := by
      intro n
      have hsub : {ω : Om B | {y | (badG ω p).Reachable x y}.Infinite ∧ ¬ good ω p x} ⊆
          ⋃ W : an (Gr B) x, {ω | (W : Finset (Gam B)).card = n + 1 ∧
            ∀ y ∈ (W : Finset (Gam B)), ¬ good ω p y} := by
        rintro ω ⟨hω, hx⟩
        obtain ⟨W, hW, hc, hr⟩ := exists_animal hω n
        refine mem_iUnion.2 ⟨⟨W, an_mono (badG_le ω p) x hW⟩, hc, fun y hy ↦ ?_⟩
        obtain ⟨q⟩ := (hr y hy).symm
        cases q with
        | nil => exact hx
        | cons h _ => exact h.2.1
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
      have hterm : ∀ W : an (Gr B) x, law (Gr B) {ω | (W : Finset (Gam B)).card = n + 1 ∧
          ∀ y ∈ (W : Finset (Gam B)), ¬ good ω p y} ≤
          (fun m ↦ if m = n + 1 then eps (Nat.card B) ^ m else 0) (W : Finset (Gam B)).card := by
        intro W
        dsimp only
        split_ifs with h
        · simp only [h, true_and]
          rw [← h]; exact law_bad_le hM h0 h1 _
        · simp [h]
      refine (ENNReal.tsum_le_tsum hterm).trans
        ((tsum_an_le degreeLE (by omega) x
          (fun m ↦ if m = n + 1 then eps (Nat.card B) ^ m else 0)).trans ?_)
      rw [tsum_eq_single n (fun m hm ↦ by
        rw [ite_eq_right (by omega), mul_zero]), ite_eq_left rfl, ← mul_pow]
      exact pow_le_pow_left' (grow_eps hM) _
    have hlim := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)).comp (Filter.tendsto_add_atTop_nat 1)
    exact le_antisymm (ge_of_tendsto' hlim hn) zero_le
  have : ∀ᵐ ω ∂law (Gr B), ¬ ({y | (badG ω p).Reachable x y}.Infinite ∧ ¬ good ω p x) := by
    rw [ae_iff]; simpa using hinf
  filter_upwards [this] with ω hω hx
  have hfin : {y | (badG ω p).Reachable x y}.Finite := by
    by_contra h; exact hω ⟨h, hx⟩
  have hW : ∀ y, y ∈ hfin.toFinset ↔ (badG ω p).Reachable x y := fun y ↦ hfin.mem_toFinset
  refine ⟨hfin.toFinset, mem_an_of_component (badG_le ω p) hW, ?_, ?_⟩
  · intro y hy
    obtain ⟨q⟩ := ((hW y).1 hy).symm
    cases q with
    | nil => exact hx
    | cons h _ => exact h.2.1
  · intro y hy z hz hyz
    by_contra hg
    refine hz ((hW z).2 (((hW y).1 hy).trans (SimpleGraph.Adj.reachable ⟨hyz, ?_, hg⟩)))
    obtain ⟨q⟩ := ((hW y).1 hy).symm
    cases q with
    | nil => exact hx
    | cons h _ => exact h.2.1

/-- The existence of an infinite open `A`-cluster in each face, which is the first half of
**Lemma 1 (c)**. -/
theorem ae_Ex (hM : 200 ≤ Nat.card B) {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) :
    ∀ᵐ ω ∂law (Gr B), Ex ω p := by
  refine ae_all_iff.2 fun x ↦ ?_
  have hn : ∀ n : ℕ, law (Gr B) {ω | ¬ ∃ u, fc u = fc x ∧ good ω p u} ≤ eps (Nat.card B) ^ n := by
    intro n
    have hinj : Function.Injective fun k : ℕ ↦ x * av 1 (k : ℤ) (1 : B) := fun a b h ↦ by
      have := (av_inj.1 (mul_left_cancel h)).2.1
      exact_mod_cast this
    have := law_bad_le hM h0 h1 ((Finset.range n).map ⟨_, hinj⟩)
    rw [Finset.card_map, Finset.card_range] at this
    refine (measure_mono ?_).trans this
    intro ω hω y hy hg
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hy
    exact hω ⟨_, fc_mul_av x 1 k 1, hg⟩
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) hn)
    zero_le
  rw [eps, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((epsR_le hM).trans_lt (by norm_num))

/-! ## Stable events -/

/-- **Stable events.** If `W` is a finite union of blobs of a configuration in `D`, then the
configuration stays in `D` when the labels of the edges that touch `W` are changed in such a way that
all bridges that touch `W` are closed. Configurations in which some face has more than one infinite
open `A`-cluster are disregarded. -/
def Stable (p : ℝ) (D : Set (Om B)) : Prop :=
  ∀ ω ∈ D, Un ω p → ∀ W, UB ω p W → ∀ ω' : Om B,
    (∀ e : (Gr B).edgeSet, (∀ v ∈ W, v ∉ (e : Sym2 (Gam B))) → ω' e = ω e) →
    (∀ x y, (x ∈ W ∨ y ∈ W) → y = x * brg → ¬ (openGraph ω' p).Adj x y) → ω' ∈ D

omit [Finite B] in
lemma Stable.inter {p : ℝ} {D D' : Set (Om B)} (h : Stable p D) (h' : Stable p D') :
    Stable p (D ∩ D') := fun ω hω hU W hW ω' h1 h2 ↦
  ⟨h ω hω.1 hU W hW ω' h1 h2, h' ω hω.2 hU W hW ω' h1 h2⟩

omit [Finite B] in
lemma Stable.univ {p : ℝ} : Stable p (Set.univ : Set (Om B)) := fun _ _ _ _ _ _ _ _ ↦ trivial

/-- The bridge at `x`. -/
noncomputable def bE (x : Gam B) : (Gr B).edgeSet := ⟨s(x, x * brg), gr_adj.2 (Or.inr rfl)⟩

lemma measurableSet_UB (p : ℝ) (W : Finset (Gam B)) : MeasurableSet {ω : Om B | UB ω p W} := by
  have : {ω : Om B | UB ω p W} = (⋂ x ∈ W, {ω | ¬ good ω p x}) ∩
      ⋂ x ∈ W, ⋂ y ∈ (W : Set (Gam B))ᶜ, ⋂ (_ : (Gr B).Adj x y), {ω | good ω p y} := by
    ext ω; simp [UB]
  rw [this]
  exact (Finset.measurableSet_biInter _ fun x _ ↦ measurableSet_bad p x).inter
    (Finset.measurableSet_biInter _ fun x _ ↦ .biInter (to_countable _) fun y _ ↦
      .iInter fun _ ↦ measurableSet_good p y)

/-- **Lemma 2**, the first inequality. -/
theorem Stable.law_UB_le {p : ℝ} (hM : 200 ≤ Nat.card B) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hU : ∀ᵐ ω ∂law (Gr B), Un ω p) {D : Set (Om B)} (hm : MeasurableSet D) (hD : Stable p D)
    (W : Finset (Gam B)) :
    law (Gr B) (D ∩ {ω | UB ω p W}) ≤ th (Nat.card B) p ^ W.card * law (Gr B) D := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ : ∃ N : Set (Om B), (∀ ω ∈ N, Un ω p) ∧ MeasurableSet N ∧
      law (Gr B) Nᶜ = 0 := by
    obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hU)
    exact ⟨tᶜ, fun ω hω ↦ by by_contra h; exact hω (h1 h), h2.compl, by rwa [compl_compl]⟩
  have e1 : law (Gr B) (D ∩ {ω | UB ω p W}) = law (Gr B) (D ∩ {ω | UB ω p W} ∩ N) :=
    (measure_inter_conull hN0).symm
  let T : Set (Gr B).edgeSet := {e | ∃ v ∈ W, v ∈ (e : Sym2 (Gam B))}
  have hm1 : MeasurableSet (D ∩ {ω | UB ω p W} ∩ N) := (hm.inter (measurableSet_UB p W)).inter hNm
  have key : ∀ ω : Om B, law (Gr B) {η | mix T ω η ∈ D ∩ {ω | UB ω p W} ∩ N} ≤
      th (Nat.card B) p ^ W.card * law (Gr B) {η | mix T ω η ∈ D} := by
    intro ω
    by_cases hex : ∃ η, mix T ω η ∈ D ∩ {ω | UB ω p W} ∩ N
    · obtain ⟨η₀, ⟨hη1, hη2⟩, hη3⟩ := hex
      have a1 : law (Gr B) {η | mix T ω η ∈ D ∩ {ω | UB ω p W} ∩ N} ≤
          qq p ^ (2 * Nat.card B * W.card) := by
        refine (measure_mono ?_).trans (law_AC_le h0 h1 W)
        rintro η ⟨⟨-, hη⟩, -⟩ e he
        have hη : UB (mix T ω η) p W := hη
        obtain ⟨x, hx, y, hy, hxy, hes⟩ := mem_abd.1 he
        have hT : e ∈ T := ⟨x, hx, by rw [hes]; exact Sym2.mem_mk_left _ _⟩
        by_contra hcon
        push Not at hcon
        have h' : (Gr B).Adj x y := gr_adj.2 (Or.inl hxy)
        have he' : e = ⟨s(x, y), h'⟩ := Subtype.ext hes
        refine hη.1 x hx (good_of_reachable (SimpleGraph.Adj.reachable ?_) (hη.2 x hx y hy h'))
        refine (hg_empty_adj.2 ⟨⟨h', ?_⟩, hxy⟩ : (hg ∅ (mix T ω η) p).Adj x y).symm
        change (mix T ω η ⟨s(x, y), h'⟩ : ℝ) ≤ p
        rw [← he', mix_mem hT]; exact hcon
      have a2 : qq p ^ W.card ≤ law (Gr B) {η | mix T ω η ∈ D} := by
        have b1 : qq p ^ W.card ≤ law (Gr B) {η | ∀ e ∈ W.image bE, p < (η e : ℝ)} := by
          rw [law_closed h0 h1]
          exact pow_le_pow_right_of_le_one' (qq_le_one h0) Finset.card_image_le
        refine b1.trans (measure_mono fun η hη ↦ ?_)
        refine hD _ hη1 (hN _ hη3) W hη2 _ (fun e he ↦ ?_) ?_
        · have hT : e ∉ T := fun ⟨v, hv, hv'⟩ ↦ he v hv hv'
          rw [mix_notMem hT, mix_notMem hT]
        · rintro x y hxy rfl ⟨h', hle⟩
          have hle : (mix T ω η ⟨s(x, x * brg), h'⟩ : ℝ) ≤ p := hle
          have hT : (⟨s(x, x * brg), h'⟩ : (Gr B).edgeSet) ∈ T := by
            rcases hxy with h | h
            · exact ⟨_, h, Sym2.mem_mk_left _ _⟩
            · exact ⟨_, h, Sym2.mem_mk_right _ _⟩
          rw [mix_mem hT] at hle
          refine (hη _ ?_).not_ge hle
          rcases hxy with h | h
          · exact Finset.mem_image.2 ⟨x, h, rfl⟩
          · refine Finset.mem_image.2 ⟨_, h, Subtype.ext ?_⟩
            change s(x * brg, x * brg * brg) = s(x, x * brg)
            rw [mul_brg_brg, Sym2.eq_swap]
      calc _ ≤ qq p ^ (2 * Nat.card B * W.card) := a1
        _ = th (Nat.card B) p ^ W.card * qq p ^ W.card := by
          rw [pow_mul, qq_pow hM, mul_pow]
        _ ≤ _ := by gcongr
    · push Not at hex
      have : {η | mix T ω η ∈ D ∩ {ω | UB ω p W} ∩ N} = ∅ :=
        eq_empty_of_forall_notMem fun η hη ↦ hex η hη
      rw [this, measure_empty]
      exact zero_le
  have hint : ∀ E : Set (Om B), MeasurableSet E → law (Gr B) E =
      ∫⁻ ω, law (Gr B) {η | mix T ω η ∈ E} ∂law (Gr B) := by
    intro E hE
    rw [← lintegral_indicator_one hE, law, lintegral_mix _ T (measurable_one.indicator hE)]
    refine lintegral_congr fun ω ↦ ?_
    exact (lintegral_indicator_one (measurable_mix_right T ω hE))
  rw [e1, hint _ hm1, hint _ hm, ← lintegral_const_mul' _ _ (by
    exact ENNReal.pow_ne_top ((th_le_one h0).trans_lt ENNReal.one_lt_top).ne)]
  exact lintegral_mono key

/-- **Lemma 2**, the second inequality. -/
theorem Stable.law_bad_le {p : ℝ} (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1)
    (hU : ∀ᵐ ω ∂law (Gr B), Un ω p) {D : Set (Om B)} (hm : MeasurableSet D) (hD : Stable p D)
    (x : Gam B) :
    law (Gr B) (D ∩ {ω | ¬ good ω p x}) ≤ eps (Nat.card B) * law (Gr B) D := by
  have h2 : law (Gr B) (D ∩ {ω | ¬ good ω p x}) ≤
      law (Gr B) (⋃ W : an (Gr B) x, D ∩ {ω | UB ω p W}) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_Bl hM h0 h1] with ω hω h
    obtain ⟨W, hW, hW'⟩ := hω x h.2
    exact mem_iUnion.2 ⟨⟨W, hW⟩, h.1, hW'⟩
  refine h2.trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum (g := fun W : an (Gr B) x ↦
    th (Nat.card B) p ^ (W : Finset (Gam B)).card * law (Gr B) D) fun W ↦
      hD.law_UB_le hM (by linarith) h1 hU hm W).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine mul_le_mul_left ?_ _
  refine (ENNReal.tsum_le_tsum fun W ↦ ?_).trans (tsum_sth_le hM x)
  refine pow_le_pow_left' ((th_le hM h0).trans ?_) _
  rw [pow_two]
  exact mul_le_of_le_one_right' (sth_le_one hM)

omit [Finite B] in
/-- **Lemma 3.** The event that the infinite open `A`-clusters of two different faces are not joined
by an open path that uses only `A`-edges and bridges in `R` is stable. -/
theorem stable_sep {p : ℝ} (R : Set (Gam B)) {x y : Gam B} (hxy : fc x ≠ fc y) :
    Stable p {ω : Om B | sep R ω p x y} := by
  intro ω hω hU W hW ω' h1 h2 u v hu hv gu gv hr
  have hω : sep R ω p x y := hω
  have hsame : ∀ a b, a ∉ W → b ∉ W →
      ((openGraph ω' p).Adj a b ↔ (openGraph ω p).Adj a b) := fun a b ha hb ↦
    openGraph_congr fun h' ↦ h1 _ fun z hz hz' ↦ by
      rcases Sym2.mem_iff.1 hz' with rfl | rfl
      exacts [ha hz, hb hz]
  have hnb : ∀ a b, a ∈ W → b ∉ W → (openGraph ω' p).Adj a b → good ω p b := fun a b ha hb h ↦
    hW.2 a ha b hb h.1
  -- a good vertex outside `W` was good before
  have hA : ∀ z, z ∉ W → good ω' p z → good ω p z := by
    intro z hz gz
    by_contra hbad
    refine gz ((not_infinite.1 hbad).subset fun t ht ↦ ?_)
    obtain ⟨q⟩ := ht
    suffices ∀ {a b} (q : (hg ∅ ω' p).Walk a b), a ∉ W → ¬ good ω p a →
        (hg ∅ ω p).Reachable a b from this q hz hbad
    intro a b q ha hbad
    induction q with
    | nil => rfl
    | @cons a c b hac q ih =>
      obtain ⟨g1, g2⟩ := hg_empty_adj.1 hac
      have hc : c ∉ W := fun hc ↦ hbad (hnb c a hc ha g1.symm)
      have hac' : (hg ∅ ω p).Adj a c := hg_empty_adj.2 ⟨(hsame a c ha hc).1 g1, g2⟩
      exact hac'.reachable.trans (ih hc fun h ↦ hbad (good_of_reachable hac'.reachable.symm h))
  have hm := hg_mono (empty_subset R) ω p
  let Φ : Gam B → Prop := fun z ↦
    (z ∉ W ∧ ∃ a, good ω p a ∧ fc a = fc x ∧ (hg R ω p).Reachable a z) ∨
    (z ∈ W ∧ (fc z = fc x ∨
      ∃ a b, good ω p a ∧ fc a = fc x ∧ good ω p b ∧ fc b = fc z ∧ (hg R ω p).Reachable a b))
  have hstart : Φ u := by
    by_cases huW : u ∈ W
    · exact Or.inr ⟨huW, Or.inl hu⟩
    · exact Or.inl ⟨huW, u, hA u huW gu, hu, .rfl⟩
  have hstep : ∀ a b, (hg R ω' p).Adj a b → Φ a → Φ b := by
    intro a b hab ha
    have hSA : (a ∈ W ∨ b ∈ W) → a⁻¹ * b ∈ SA B := fun hWab ↦ by
      rcases hab.2 with h | ⟨h, -, -⟩
      · exact h
      · exact (h2 a b hWab h hab.1).elim
    rcases ha with ⟨haW, c, gc, hc, hr⟩ | ⟨haW, ha⟩
    · by_cases hb : b ∈ W
      · have hs := hSA (Or.inr hb)
        exact Or.inr ⟨hb, Or.inr ⟨c, a, gc, hc, hnb b a hb haW hab.1.symm, fc_eq_of_SA hs, hr⟩⟩
      · refine Or.inl ⟨hb, c, gc, hc, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
        exact ⟨(hsame a b haW hb).1 hab.1, hab.2⟩
    · have hf := fc_eq_of_SA (hSA (Or.inl haW))
      by_cases hb : b ∈ W
      · refine Or.inr ⟨hb, ?_⟩
        rw [← hf]; exact ha
      · have gb := hnb a b haW hb hab.1
        rcases ha with ha | ⟨c, d, gc, hc, gd, hd, hr⟩
        · exact Or.inl ⟨hb, b, gb, hf.symm.trans ha, .rfl⟩
        · exact Or.inl ⟨hb, c, gc, hc, hr.trans ((hU d b (hd.trans hf) gd gb).mono hm)⟩
  have hend : Φ v := by
    obtain ⟨q⟩ := hr
    suffices ∀ {a b} (q : (hg R ω' p).Walk a b), Φ a → Φ b from this q hstart
    intro a b q
    induction q with
    | nil => exact id
    | cons hac _ ih => exact fun h ↦ ih (hstep _ _ hac h)
  rcases hend with ⟨hvW, a, ga, ha, hr⟩ | ⟨-, h | ⟨a, b, ga, ha, gb, hb, hr⟩⟩
  · exact hω a v ha hv ga (hA v hvW gv) hr
  · exact hxy (h.symm.trans hv)
  · exact hω a b ha (hb.trans hv) ga gb hr

end MinimalSpanningForests
