import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Rich sets, greedy extension, and closures

A set `P` is rich in a family `F` if no set of at most `L` points meets `E \ P` for every member
`E ⊇ P` of `F`. Rich sets can be extended greedily. A set that is not rich has a small cover, and
the closures of subsets of a member `E` under such covers count the members of `F`.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No set of at most `L` points meets `E \ P` for every member `E ⊇ P` of `F`. -/
def Rich (F : Finset (Finset V)) (L : ℕ) (P : Finset V) : Prop :=
  ∀ X : Finset V, X.card ≤ L → ∃ E ∈ F, P ⊆ E ∧ Disjoint (E \ P) X

lemma Rich.mono {F F' : Finset (Finset V)} {L L' : ℕ} {P : Finset V} (h : Rich F L P)
    (hF : F ⊆ F') (hL : L' ≤ L) : Rich F' L' P := fun X hX => by
  obtain ⟨E, hE, h1⟩ := h X (hX.trans hL)
  exact ⟨E, hF hE, h1⟩

/-- Greedy extension of finitely many rich sets. -/
lemma exists_extensions {ι : Type*} [DecidableEq ι] {F : Finset (Finset V)} {L r : ℕ}
    (hr : ∀ E ∈ F, E.card ≤ r) (P : ι → Finset V) (X : Finset V) (s : Finset ι)
    (hP : ∀ i ∈ s, Rich F L (P i)) (hL : X.card + s.card * r ≤ L) :
    ∃ E : ι → Finset V, (∀ i ∈ s, E i ∈ F ∧ P i ⊆ E i ∧ Disjoint (E i \ P i) X) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i \ P i) (E j \ P j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hL
    obtain ⟨E, h1, h2⟩ := ih (fun i hi => hP i (mem_insert_of_mem hi)) (by nlinarith)
    have hc : (X ∪ s.biUnion fun i => E i \ P i).card ≤ L := by
      refine (card_union_le _ _).trans ?_
      have : (s.biUnion fun i => E i \ P i).card ≤ s.card * r :=
        card_biUnion_le_card_mul _ _ _ fun i hi =>
          (card_le_card sdiff_subset).trans (hr _ (h1 i hi).1)
      nlinarith
    obtain ⟨E₀, hE₀, hP₀, hd⟩ := hP a (mem_insert_self _ _) _ hc
    rw [disjoint_union_right] at hd
    have hd2 : ∀ i ∈ s, Disjoint (E₀ \ P a) (E i \ P i) := fun i hi =>
      disjoint_of_subset_right (subset_biUnion_of_mem (fun i => E i \ P i) hi) hd.2
    refine ⟨Function.update E a E₀, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using ⟨hE₀, hP₀, hd.1⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]; exact h1 i hi
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
      · exact absurd rfl hij
      · rw [Function.update_self, Function.update_of_ne hij.symm]; exact hd2 j hj'
      · rw [Function.update_self, Function.update_of_ne hij]; exact (hd2 i hi').symm
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' ha),
          Function.update_of_ne (ne_of_mem_of_not_mem hj' ha)]
        exact h2 i hi' j hj' hij

/-- `k` members of `F` whose pairwise intersections are the same singleton. -/
def HasLinStar (F : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ (c : V) (E : Fin k → Finset V), (∀ i, E i ∈ F ∧ c ∈ E i) ∧ ∀ i j, i ≠ j → E i ∩ E j = {c}

/-- Rich sets which pairwise meet only in `c` extend to a linear star, with new points avoiding
`X`. -/
lemma star_of_rich {F : Finset (Finset V)} {L r j : ℕ} (hr : ∀ E ∈ F, E.card ≤ r) (c : V)
    (P : Fin j → Finset V) (hP : ∀ i, Rich F L (P i)) (hc : ∀ i, c ∈ P i)
    (hPP : ∀ i i', i ≠ i' → P i ∩ P i' = {c}) (h3 : ∀ i, (P i).card ≤ 3) (X : Finset V)
    (hL : X.card + j * (r + 3) ≤ L) :
    ∃ E : Fin j → Finset V, (∀ i, E i ∈ F ∧ P i ⊆ E i ∧ Disjoint (E i \ P i) X) ∧
      ∀ i i', i ≠ i' → E i ∩ E i' = {c} := by
  have hc1 : (X ∪ univ.biUnion P).card ≤ X.card + j * 3 := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    simpa using card_biUnion_le_card_mul univ P 3 (fun i _ => h3 i)
  obtain ⟨E, h1, h2⟩ := exists_extensions hr P (X ∪ univ.biUnion P) univ (fun i _ => hP i)
    (by simp only [card_univ, Fintype.card_fin]; nlinarith)
  refine ⟨E, fun i => ?_, fun i i' hii => ?_⟩
  · obtain ⟨a, b, d⟩ := h1 i (mem_univ _)
    exact ⟨a, b, disjoint_of_subset_right subset_union_left d⟩
  · have hdis : ∀ i i', Disjoint (E i \ P i) (P i') := fun i i' =>
      disjoint_of_subset_right ((subset_biUnion_of_mem P (mem_univ i')).trans subset_union_right)
        (h1 i (mem_univ _)).2.2
    ext v
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hv, hv'⟩
      by_cases hp : v ∈ P i <;> by_cases hp' : v ∈ P i'
      · have : v ∈ P i ∩ P i' := mem_inter.mpr ⟨hp, hp'⟩
        rwa [hPP i i' hii, mem_singleton] at this
      · exact absurd hp (disjoint_left.mp (hdis i' i) (mem_sdiff.mpr ⟨hv', hp'⟩))
      · exact absurd hp' (disjoint_left.mp (hdis i i') (mem_sdiff.mpr ⟨hv, hp⟩))
      · exact absurd (mem_sdiff.mpr ⟨hv', hp'⟩)
          (disjoint_left.mp (h2 i (mem_univ _) i' (mem_univ _) hii) (mem_sdiff.mpr ⟨hv, hp⟩))
    · rintro rfl
      exact ⟨(h1 i (mem_univ _)).2.1 (hc i), (h1 i' (mem_univ _)).2.1 (hc i')⟩

/-- Rich sets through `c` and one further member of `F` through `c` give a linear star. -/
lemma star_of_rich_cons {F : Finset (Finset V)} {L r j : ℕ} (hr : ∀ E ∈ F, E.card ≤ r) (c : V)
    (P : Fin j → Finset V) (hP : ∀ i, Rich F L (P i)) (hc : ∀ i, c ∈ P i)
    (hPP : ∀ i i', i ≠ i' → P i ∩ P i' = {c}) (h3 : ∀ i, (P i).card ≤ 3)
    {E₀ : Finset V} (hE₀ : E₀ ∈ F) (hcE : c ∈ E₀) (hPE : ∀ i, P i ∩ E₀ = {c})
    (hL : (j + 1) * (r + 3) ≤ L) : HasLinStar F (j + 1) := by
  obtain ⟨E, h1, h2⟩ := star_of_rich hr c P hP hc hPP h3 E₀
    (by have := hr _ hE₀; nlinarith)
  have key : ∀ i, E i ∩ E₀ = {c} := by
    intro i; ext v
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hv, hv'⟩
      by_cases hp : v ∈ P i
      · have : v ∈ P i ∩ E₀ := mem_inter.mpr ⟨hp, hv'⟩
        rwa [hPE, mem_singleton] at this
      · exact absurd hv' (disjoint_left.mp (h1 i).2.2 (mem_sdiff.mpr ⟨hv, hp⟩))
    · rintro rfl; exact ⟨(h1 i).2.1 (hc i), hcE⟩
  refine ⟨c, Fin.cons E₀ E, fun i => ?_, fun i i' => ?_⟩
  · refine Fin.cases ⟨hE₀, hcE⟩ (fun i => ?_) i
    exact ⟨(h1 i).1, (h1 i).2.1 (hc i)⟩
  · refine Fin.cases (fun h => ?_) (fun i => ?_) i
    · revert h
      refine Fin.cases (fun h => absurd rfl h) (fun i' _ => ?_) i'
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [inter_comm]; exact key i'
    · refine Fin.cases (fun _ => ?_) (fun i' h => ?_) i'
      · simpa using key i
      · simpa using h2 i i' (fun e => h (by rw [e]))

/-! ## Covers and closures -/

/-- A cover witnessing that `P` is not rich (empty if `P` is rich). -/
def cover (F : Finset (Finset V)) (L : ℕ) (P : Finset V) : Finset V :=
  if h : ∃ X : Finset V, X.card ≤ L ∧ ∀ E ∈ F, P ⊆ E → ¬ Disjoint (E \ P) X then h.choose else ∅

lemma cover_card (F : Finset (Finset V)) (L : ℕ) (P : Finset V) : (cover F L P).card ≤ L := by
  unfold cover; split_ifs with h
  · exact h.choose_spec.1
  · simp

lemma cover_spec {F : Finset (Finset V)} {L : ℕ} {P : Finset V} (h : ¬ Rich F L P)
    {E : Finset V} (hE : E ∈ F) (hP : P ⊆ E) : ∃ v ∈ cover F L P, v ∈ E ∧ v ∉ P := by
  have h' : ∃ X : Finset V, X.card ≤ L ∧ ∀ E ∈ F, P ⊆ E → ¬ Disjoint (E \ P) X := by
    unfold Rich at h; push Not at h; exact h
  have := h'.choose_spec.2 E hE hP
  rw [not_disjoint_iff] at this
  obtain ⟨v, hv, hv'⟩ := this
  refine ⟨v, ?_, (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
  unfold cover; rw [dite_eq_left h']; exact hv'

/-- The members of `F` containing a set that is not rich. -/
lemma card_filter_poor {F : Finset (Finset V)} {L r : ℕ} (hr : ∀ E ∈ F, E.card = r)
    {P : Finset V} (h : ¬ Rich F L P) :
    (F.filter (P ⊆ ·)).card ≤ L * Fintype.card V ^ (r - P.card - 1) := by
  have hsub : F.filter (P ⊆ ·) ⊆ ((cover F L P) ×ˢ (powersetCard (r - P.card - 1) (univ : Finset V))).image
      (fun p => insert p.1 (P ∪ p.2)) := by
    intro E hE
    obtain ⟨hE, hPE⟩ := mem_filter.mp hE
    obtain ⟨v, hv, hvE, hvP⟩ := cover_spec h hE hPE
    refine mem_image.mpr ⟨(v, (E \ P).erase v), mem_product.mpr ⟨hv, mem_powersetCard.mpr
      ⟨subset_univ _, ?_⟩⟩, ?_⟩
    · rw [card_erase_of_mem (mem_sdiff.mpr ⟨hvE, hvP⟩), card_sdiff_of_subset hPE, hr E hE]
    · ext w
      simp only [mem_insert, mem_union, mem_erase, mem_sdiff]
      constructor
      · rintro (rfl | h | h)
        exacts [hvE, hPE h, h.2.1]
      · intro hw
        by_cases h1 : w = v
        · exact Or.inl h1
        · by_cases h2 : w ∈ P <;> tauto
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, card_powersetCard, card_univ]
  exact Nat.mul_le_mul (cover_card _ _ _) (Nat.choose_le_pow _ _)

/-- All points offered by the subsets of `K`. -/
def Cov (c : Finset V → Finset V) (K : Finset V) : Finset V := K.powerset.biUnion c

lemma Cov_mono (c : Finset V → Finset V) {K K' : Finset V} (h : K ⊆ K') : Cov c K ⊆ Cov c K' :=
  biUnion_subset_biUnion_of_subset_left _ (powerset_mono.mpr h)

lemma Cov_card {c : Finset V → Finset V} {L : ℕ} (hc : ∀ P, (c P).card ≤ L) (K : Finset V) :
    (Cov c K).card ≤ 2 ^ K.card * L := by
  rw [← card_powerset]; exact card_biUnion_le_card_mul _ _ _ fun P _ => hc P

/-- `K` is a subset of `E` that contains every point of `E` offered by a subset of `K`. -/
def Closed (c : Finset V → Finset V) (E K : Finset V) : Prop :=
  K ⊆ E ∧ ∀ v ∈ E, v ∈ Cov c K → v ∈ K

/-- The least closed subset of `E` containing `S`. -/
def cl (c : Finset V → Finset V) (E S : Finset V) : Finset V :=
  E.filter fun v => ∀ K, S ⊆ K → Closed c E K → v ∈ K

variable {c : Finset V → Finset V} {E S K : Finset V}

lemma cl_subset : cl c E S ⊆ E := filter_subset _ _

lemma subset_cl (h : S ⊆ E) : S ⊆ cl c E S := fun _ hv =>
  mem_filter.mpr ⟨h hv, fun _ hK _ => hK hv⟩

lemma cl_min (h : S ⊆ K) (hK : Closed c E K) : cl c E S ⊆ K := fun _ hv =>
  (mem_filter.mp hv).2 K h hK

lemma cl_closed : Closed c E (cl c E S) :=
  ⟨cl_subset, fun v hv hcov => mem_filter.mpr ⟨hv, fun _ hSK hK =>
    hK.2 v hv (Cov_mono c (cl_min hSK hK) hcov)⟩⟩

lemma Closed.inter {K' : Finset V} (h : Closed c E K) (h' : Closed c E K') :
    Closed c E (K ∩ K') :=
  ⟨inter_subset_left.trans h.1, fun v hv hc => mem_inter.mpr
    ⟨h.2 v hv (Cov_mono c inter_subset_left hc), h'.2 v hv (Cov_mono c inter_subset_right hc)⟩⟩

/-- Closed subsets of a member are rich if covers are among the offered points. -/
lemma Closed.rich {F : Finset (Finset V)} {L : ℕ} (hc : ∀ P, cover F L P ⊆ c P) (hE : E ∈ F)
    (h : Closed c E K) : Rich F L K := by
  by_contra hp
  obtain ⟨v, hv, hvE, hvK⟩ := cover_spec hp hE h.1
  exact hvK (h.2 v hvE (mem_biUnion.mpr ⟨K, mem_powerset_self K, hc K hv⟩))

/-- Sets reached from `S` by adding `i` offered points. -/
def gen (c : Finset V → Finset V) (r : ℕ) : ℕ → Finset V → Finset (Finset V)
  | 0, S => {S}
  | i + 1, S => ((gen c r i S).filter (·.card ≤ r)).biUnion fun K =>
      (Cov c K).image fun v => insert v K

lemma gen_card {L r : ℕ} (hc : ∀ P, (c P).card ≤ L) (i : ℕ) (S : Finset V) :
    (gen c r i S).card ≤ (2 ^ r * L) ^ i := by
  induction i with
  | zero => simp [gen]
  | succ i ih =>
    refine (card_biUnion_le_card_mul _ _ (2 ^ r * L) fun K hK => ?_).trans ?_
    · refine card_image_le.trans ((Cov_card hc K).trans ?_)
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (mem_filter.mp hK).2)
    · rw [pow_succ]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ih)

lemma exists_gen {r : ℕ} (hSE : S ⊆ E) (hE : E.card ≤ r) (i : ℕ)
    (hi : S.card + i ≤ (cl c E S).card) :
    ∃ K ∈ gen c r i S, S ⊆ K ∧ K ⊆ cl c E S ∧ K.card = S.card + i := by
  induction i with
  | zero => exact ⟨S, by simp [gen], subset_rfl, subset_cl hSE, rfl⟩
  | succ i ih =>
    obtain ⟨K, hK, h1, h2, h3⟩ := ih (by omega)
    have hn : ¬ Closed c E K := fun h => by
      have := card_le_card (cl_min h1 h); omega
    have : ∃ v ∈ E, v ∈ Cov c K ∧ v ∉ K := by
      by_contra hcon; push Not at hcon
      exact hn ⟨h2.trans cl_subset, hcon⟩
    obtain ⟨v, hv, hvc, hvK⟩ := this
    refine ⟨insert v K, ?_, h1.trans (subset_insert _ _), ?_, ?_⟩
    · refine mem_biUnion.mpr ⟨K, mem_filter.mpr ⟨hK, ?_⟩, mem_image_of_mem _ hvc⟩
      exact (card_le_card (h2.trans cl_subset)).trans hE
    · exact insert_subset (cl_closed.2 v hv (Cov_mono c h2 hvc)) h2
    · rw [card_insert_of_notMem hvK, h3]; ring

/-- Counting members in which some starting set of size `i` gains `s` points in its closure. -/
lemma card_gain {L r i s : ℕ} (hc : ∀ P, (c P).card ≤ L) (𝒮 𝓔 : Finset (Finset V))
    (h𝒮 : ∀ S ∈ 𝒮, S.card = i) (hr : ∀ E ∈ 𝓔, E.card = r)
    (h : ∀ E ∈ 𝓔, ∃ S ∈ 𝒮, S ⊆ E ∧ i + s ≤ (cl c E S).card) :
    𝓔.card ≤ 𝒮.card * (2 ^ r * L) ^ s * Fintype.card V ^ (r - i - s) := by
  have hsub : 𝓔 ⊆ ((𝒮.biUnion (gen c r s)) ×ˢ (powersetCard (r - i - s) (univ : Finset V))).image
      (fun p => p.1 ∪ p.2) := by
    intro E hE
    obtain ⟨S, hS, hSE, hgain⟩ := h E hE
    obtain ⟨K, hK, _, h2, h3⟩ := exists_gen hSE (hr E hE).le s (by rw [h𝒮 S hS]; exact hgain)
    have hKE := h2.trans cl_subset
    refine mem_image.mpr ⟨(K, E \ K), mem_product.mpr ⟨mem_biUnion.mpr ⟨S, hS, hK⟩,
      mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩, union_sdiff_of_subset hKE⟩
    rw [card_sdiff_of_subset hKE, hr E hE, h3, h𝒮 S hS]; omega
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, card_powersetCard, card_univ]
  exact Nat.mul_le_mul (card_biUnion_le_card_mul _ _ _ fun S _ => gen_card hc s S)
    (Nat.choose_le_pow _ _)

/-- Counting members in which some `i`-set gains `s` points in its closure. -/
lemma card_gain_all {L r i s : ℕ} (hc : ∀ P, (c P).card ≤ L) (𝓔 : Finset (Finset V))
    (hr : ∀ E ∈ 𝓔, E.card = r)
    (h : ∀ E ∈ 𝓔, ∃ S ⊆ E, S.card = i ∧ i + s ≤ (cl c E S).card) :
    𝓔.card ≤ (2 ^ r * L) ^ s * Fintype.card V ^ (r - s) := by
  rcases 𝓔.eq_empty_or_nonempty with rfl | ⟨E, hE⟩
  · simp
  have his : i + s ≤ r := by
    obtain ⟨S, _, _, h2⟩ := h E hE
    exact h2.trans ((card_le_card cl_subset).trans (hr E hE).le)
  refine (card_gain (s := s) hc (powersetCard i univ) 𝓔 (fun S hS => (mem_powersetCard.mp hS).2) hr
    fun E hE => ?_).trans ?_
  · obtain ⟨S, h1, h2, h3⟩ := h E hE
    exact ⟨S, mem_powersetCard.mpr ⟨subset_univ _, h2⟩, h1, h3⟩
  · rw [card_powersetCard, card_univ]
    calc (Fintype.card V).choose i * (2 ^ r * L) ^ s * Fintype.card V ^ (r - i - s)
        ≤ Fintype.card V ^ i * (2 ^ r * L) ^ s * Fintype.card V ^ (r - i - s) := by
          gcongr; exact Nat.choose_le_pow _ _
      _ = (2 ^ r * L) ^ s * (Fintype.card V ^ i * Fintype.card V ^ (r - i - s)) := by ring
      _ = _ := by rw [← pow_add]; congr 2; omega

end

end HouWangSharedNeighbors
