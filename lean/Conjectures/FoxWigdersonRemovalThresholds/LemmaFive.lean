import Conjectures.FoxWigdersonRemovalThresholds.Supersaturation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Adding a bipartite graph

The disjoint union of a graph `A` that is not bipartite with a bipartite graph `B` has the same
chromatic threshold, the same linear and the same polynomial removal threshold as `A`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph PolynomialRemovalThresholdsDense

section Copies

variable {W₁ W₂ V : Type} [Fintype W₁] [Fintype W₂] [Fintype V] {A : SimpleGraph W₁}
  {B : SimpleGraph W₂} {G : SimpleGraph V}

omit [Fintype W₁] [Fintype W₂] [Fintype V] in
theorem free_sum (h : A.Free G) : (A ⊕g B).Free G := by
  rintro ⟨f⟩
  exact h ⟨⟨⟨fun u => f (.inl u), fun {u v} huv => f.toHom.map_adj (by simpa using huv)⟩,
    fun u v huv => Sum.inl_injective (f.injective huv)⟩⟩

/-- Two copies with disjoint images give a copy of the disjoint union. -/
def sumCopy (f : Copy A G) (g : Copy B G) (h : ∀ u w, f u ≠ g w) : Copy (A ⊕g B) G :=
  ⟨⟨Sum.elim f g, fun {u v} huv => by
    rcases u with u | u <;> rcases v with v | v <;> simp only [sum_adj] at huv
    · exact f.toHom.map_adj huv
    · exact g.toHom.map_adj huv⟩, by
    rintro (u | u) (v | v) huv
    · exact congrArg _ (f.injective huv)
    · exact absurd huv (h u v)
    · exact absurd huv.symm (h v u)
    · exact congrArg _ (g.injective huv)⟩

instance : Finite (Copy A G) := DFunLike.finite _

open Classical in
/-- Few copies of `B` meet the image of a given copy of `A`. -/
theorem card_meeting_le (f : Copy A G) : Nat.card {g : Copy B G // ¬ ∀ u w, f u ≠ g w} *
    Fintype.card V ≤ Fintype.card W₂ * (Fintype.card W₁ * Fintype.card V ^ Fintype.card W₂) := by
  let S : Finset V := univ.image f
  have hS : S.card = Fintype.card W₁ := by
    rw [card_image_of_injective univ (f := f) f.injective, card_univ]
  let T : Finset (W₂ → V) := univ.biUnion fun w => univ.filter fun ψ => ψ w ∈ S
  have h1 : Nat.card {g : Copy B G // ¬ ∀ u w, f u ≠ g w} ≤ T.card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun g => ⟨g.1, ?_⟩) fun g g' h => ?_
    · have h2 := g.2
      push Not at h2
      obtain ⟨u, w, h2⟩ := h2
      exact mem_biUnion.2 ⟨w, mem_univ _, mem_filter.2 ⟨mem_univ _,
        mem_image.2 ⟨u, mem_univ _, h2⟩⟩⟩
    · exact Subtype.ext (DFunLike.coe_injective (Subtype.ext_iff.1 h))
  have h2 : ∀ w : W₂, (univ.filter fun ψ : W₂ → V => ψ w ∈ S).card * Fintype.card V =
      Fintype.card W₁ * Fintype.card V ^ Fintype.card W₂ := by
    intro w
    have h3 := card_filter_comp (V := V) (fun _ : Unit => w) (fun _ _ _ => rfl) fun y => y () ∈ S
    have h4 : (univ.filter fun y : Unit → V => y () ∈ S).card = S.card := by
      refine card_bij (fun y _ => y ()) (fun y hy => (mem_filter.1 hy).2)
        (fun y _ y' _ h => funext fun _ => h) fun v hv =>
        ⟨fun _ => v, mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩
    have hW : 0 < Fintype.card W₂ := Fintype.card_pos_iff.2 ⟨w⟩
    have h5 : (univ.filter fun ψ : W₂ → V => ψ w ∈ S).card =
        Fintype.card W₁ * Fintype.card V ^ (Fintype.card W₂ - 1) := by
      rw [← hS, ← h4]
      exact h3
    rw [h5, mul_assoc, ← pow_succ, Nat.sub_add_cancel hW]
  calc _ ≤ T.card * Fintype.card V := Nat.mul_le_mul_right _ h1
    _ ≤ (∑ w : W₂, (univ.filter fun ψ : W₂ → V => ψ w ∈ S).card) * Fintype.card V :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = _ := by rw [sum_mul, sum_congr rfl fun w _ => h2 w, sum_const, card_univ, smul_eq_mul]

open Classical in
/-- Many copies of `B` avoid the image of a copy of `A`. -/
theorem card_avoiding_ge (f : Copy A G) {c : ℝ} (hV : 0 < Fintype.card V)
    (hc : c * (Fintype.card V : ℝ) ^ Fintype.card W₂ ≤ G.labelledCopyCount B)
    (hn : (Fintype.card W₂ : ℝ) * Fintype.card W₁ ≤ c / 2 * Fintype.card V) :
    c / 2 * (Fintype.card V : ℝ) ^ Fintype.card W₂ ≤
      Nat.card {g : Copy B G // ∀ u w, f u ≠ g w} := by
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have h1 : (Nat.card {g : Copy B G // ¬ ∀ u w, f u ≠ g w} : ℝ) * Fintype.card V ≤
      Fintype.card W₂ * (Fintype.card W₁ * (Fintype.card V : ℝ) ^ Fintype.card W₂) := by
    exact_mod_cast card_meeting_le f
  have h2 : (Nat.card {g : Copy B G // ¬ ∀ u w, f u ≠ g w} : ℝ) ≤
      c / 2 * (Fintype.card V : ℝ) ^ Fintype.card W₂ := by
    refine le_of_mul_le_mul_right (h1.trans ?_) hn0
    rw [← mul_assoc]
    calc _ ≤ c / 2 * Fintype.card V * (Fintype.card V : ℝ) ^ Fintype.card W₂ := by gcongr
      _ = _ := by ring
  have h3 : Nat.card {g : Copy B G // ∀ u w, f u ≠ g w} +
      Nat.card {g : Copy B G // ¬ ∀ u w, f u ≠ g w} = Nat.card (Copy B G) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _)
  rw [labelledCopyCount_eq] at hc
  have h4 : (Nat.card {g : Copy B G // ∀ u w, f u ≠ g w} : ℝ) +
      Nat.card {g : Copy B G // ¬ ∀ u w, f u ≠ g w} = Nat.card (Copy B G) := by exact_mod_cast h3
  linarith

/-- Copies of the disjoint union from pairs of disjoint copies. -/
theorem copies_sum_ge {a : ℝ}
    (h : ∀ f : Copy A G, a ≤ Nat.card {g : Copy B G // ∀ u w, f u ≠ g w}) :
    G.labelledCopyCount A * a ≤ G.labelledCopyCount (A ⊕g B) := by
  classical
  have : Fintype (Copy A G) := Fintype.ofFinite _
  rw [labelledCopyCount_eq, labelledCopyCount_eq]
  let ι : (Σ f : Copy A G, {g : Copy B G // ∀ u w, f u ≠ g w}) → Copy (A ⊕g B) G := fun x =>
    sumCopy x.1 x.2.1 x.2.2
  have hι : Function.Injective ι := by
    rintro ⟨f, g, h⟩ ⟨f', g', h'⟩ he
    have h1 : ∀ x : W₁ ⊕ W₂, Sum.elim f g x = Sum.elim f' g' x := fun x =>
      DFunLike.congr_fun he x
    obtain rfl : f = f' := DFunLike.ext _ _ fun u => h1 (.inl u)
    obtain rfl : g = g' := DFunLike.ext _ _ fun u => h1 (.inr u)
    rfl
  have h1 := Nat.card_le_card_of_injective ι hι
  rw [Nat.card_sigma] at h1
  calc (Nat.card (Copy A G) : ℝ) * a = ∑ _f : Copy A G, a := by
        rw [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ∑ f : Copy A G, (Nat.card {g : Copy B G // ∀ u w, f u ≠ g w} : ℝ) :=
        sum_le_sum fun f _ => h f
    _ ≤ _ := by exact_mod_cast h1

/-- Every copy of the disjoint union contains a copy of `A`. -/
theorem copies_sum_le : G.labelledCopyCount (A ⊕g B) ≤
    G.labelledCopyCount A * Fintype.card V ^ Fintype.card W₂ := by
  classical
  rw [labelledCopyCount_eq, labelledCopyCount_eq, ← Fintype.card_fun, ← Nat.card_eq_fintype_card,
    ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun f : Copy (A ⊕g B) G => ((⟨⟨fun u => f (.inl u),
    fun {u v} huv => f.toHom.map_adj (by simpa using huv)⟩,
    fun u v huv => Sum.inl_injective (f.injective huv)⟩ : Copy A G), fun w => f (.inr w)))
    fun f f' h => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine DFunLike.ext _ _ ?_
  rintro (u | w)
  · exact DFunLike.congr_fun h1 u
  · exact congrFun h2 w

end Copies

section Pairs

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem card_pairs_eq :
    (univ.filter fun x : V × V => G.Adj x.1 x.2).card = 2 * G.edgeSet.ncard := by
  classical
  have h1 : (univ.filter fun x : V × V => G.Adj x.1 x.2).card = ∑ v, G.degree v := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  rw [h1, sum_degrees_eq_twice_card_edges, ← coe_edgeFinset, Set.ncard_coe_finset]

theorem card_edges_ge {γ : ℝ} (h : γ * Fintype.card V ≤ G.minDegree) :
    γ * (Fintype.card V : ℝ) ^ 2 ≤ 2 * G.edgeSet.ncard := by
  classical
  have h1 : ∑ v, G.degree v = 2 * G.edgeSet.ncard := by
    rw [sum_degrees_eq_twice_card_edges, ← coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : ∑ v, (G.degree v : ℝ) = 2 * G.edgeSet.ncard := by exact_mod_cast h1
  rw [← h2]
  calc γ * (Fintype.card V : ℝ) ^ 2 = ∑ _v : V, γ * Fintype.card V := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun v _ => h.trans (by exact_mod_cast G.minDegree_le_degree v)

end Pairs

section Union

variable {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] (A : SimpleGraph W₁) {B : SimpleGraph W₂}
  (hB : B.Colorable 2)

include hB

/-- A large graph with many edges that contains `A` contains many copies of `B` avoiding a given
copy of `A`. -/
theorem exists_many_avoiding {β : ℝ} (hβ : 0 < β) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V →
      β * (Fintype.card V : ℝ) ^ 2 ≤ 2 * G.edgeSet.ncard →
        ∀ f : Copy A G, c * (Fintype.card V : ℝ) ^ Fintype.card W₂ ≤
          Nat.card {g : Copy B G // ∀ u w, f u ≠ g w} := by
  obtain ⟨c, hc, n₀, h⟩ := copies_of_bipartite hB hβ
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((Fintype.card W₂ : ℝ) * Fintype.card W₁ / (c / 2))
  rw [div_lt_iff₀ (by positivity)] at hn₁
  refine ⟨c / 2, by positivity, max n₀ (n₁ + 1), by positivity, fun V _ G hn hd f => ?_⟩
  classical
  have h1 : n₁ + 1 ≤ Fintype.card V := (le_max_right _ _).trans hn
  refine card_avoiding_ge f (by omega) (h V G ((le_max_left _ _).trans hn)
    (hd.trans (le_of_eq (by exact_mod_cast (card_pairs_eq G).symm)))) ?_
  have : (n₁ : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : n₁ ≤ Fintype.card V)
  refine hn₁.le.trans ?_
  rw [mul_comm]
  gcongr

theorem exists_sum_contained {β : ℝ} (hβ : 0 < β) : ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), n₀ ≤ Fintype.card V →
      β * (Fintype.card V : ℝ) ^ 2 ≤ 2 * G.edgeSet.ncard →
        A ⊑ G → (A ⊕g B) ⊑ G := by
  obtain ⟨c, hc, n₀, hn₀, h⟩ := exists_many_avoiding A hB hβ
  refine ⟨n₀, hn₀, fun V _ G hn hd ⟨f⟩ => ?_⟩
  have h1 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn₀.trans_le hn
  have h2 : (0 : ℝ) < Nat.card {g : Copy B G // ∀ u w, f u ≠ g w} :=
    lt_of_lt_of_le (by positivity) (h V G hn hd f)
  obtain ⟨⟨g, hg⟩⟩ := (Nat.card_pos_iff.1 (Nat.cast_pos.1 h2)).1
  exact ⟨sumCopy f g hg⟩

/-- A rate for `A` gives a rate for the disjoint union. -/
theorem hasRate_sum {γ : ℝ} (hγ : 0 < γ) {g : ℝ → ℝ} (hg0 : ∀ ε, 0 < ε → ε < 1 → 0 ≤ g ε)
    (hg1 : ∀ ε, 0 < ε → ε < 1 → g ε ≤ 1) (h : HasRate A γ g) :
    ∃ c : ℝ, 0 < c ∧ HasRate (A ⊕g B) γ fun ε => c * g ε := by
  obtain ⟨c, hc, n₀, -, hav⟩ := exists_many_avoiding A hB hγ
  refine hasRate_of_large hc n₀ hg0 hg1 fun ε h0 h1 V _ G _ hn hd hr => ?_
  have hr' : ¬ CanRemove A G (ε * (Fintype.card V : ℝ) ^ 2) :=
    fun ⟨G', h2, h3, h4⟩ => hr ⟨G', h2, free_sum h3, h4⟩
  refine le_trans ?_ (copies_sum_ge (hav V G hn (card_edges_ge G hd)))
  have h2 := h ε h0 h1 V G hd hr'
  calc _ = g ε * (Fintype.card V : ℝ) ^ Fintype.card W₁ *
        (c * (Fintype.card V : ℝ) ^ Fintype.card W₂) := by rw [Fintype.card_sum, pow_add]; ring
    _ ≤ _ := by gcongr

/-- If `G` has large minimum degree and cannot be made `A`-free, it cannot be made free of the
disjoint union. -/
theorem exists_not_canRemove_sum {γ : ℝ} (hγ : 0 < γ) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    ∀ ε, 0 < ε → ε < 1 → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V → γ * Fintype.card V ≤ G.minDegree →
      ¬ CanRemove A G (ε * (Fintype.card V : ℝ) ^ 2) →
        ¬ CanRemove (A ⊕g B) G (s * ε * (Fintype.card V : ℝ) ^ 2) := by
  obtain ⟨n₀, hn₀, hcont⟩ := exists_sum_contained A hB (β := γ / 2) (by positivity)
  refine ⟨n₀, hn₀, min (γ / 4) 1, by positivity, min_le_right _ _,
    fun ε h0 h1 V _ G _ hn hd hr => ?_⟩
  set s := min (γ / 4) 1 with hs
  have hs0 : 0 < s := by positivity
  rintro ⟨G', h3, h4, h5⟩
  have h6 : A ⊑ G' := by
    by_contra h6
    refine hr ⟨G', h3, h6, h5.trans ?_⟩
    gcongr
    exact mul_le_of_le_one_left h0.le (min_le_right _ _)
  refine h4 (hcont V G' hn ?_ h6)
  have h7 := card_edges_ge G hd
  have h8 : (G.edgeSet \ G'.edgeSet).ncard + G'.edgeSet.ncard = G.edgeSet.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono h3) (Set.toFinite _)
  have h9 : ((G.edgeSet \ G'.edgeSet).ncard : ℝ) + G'.edgeSet.ncard = G.edgeSet.ncard := by
    exact_mod_cast h8
  have h10 : s * ε * (Fintype.card V : ℝ) ^ 2 ≤ γ / 4 * (Fintype.card V : ℝ) ^ 2 := by
    gcongr
    calc s * ε ≤ γ / 4 * 1 := by gcongr; exact min_le_left _ _
      _ = _ := mul_one _
  linarith

/-- A rate for the disjoint union gives a rate for `A`. -/
theorem hasRate_of_sum {γ : ℝ} (hγ : 0 < γ) {g : ℝ → ℝ} (hg0 : ∀ ε, 0 < ε → ε < 1 → 0 ≤ g ε)
    (hg1 : ∀ ε, 0 < ε → ε < 1 → g ε ≤ 1) (h : HasRate (A ⊕g B) γ g) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ s ≤ 1 ∧ HasRate A γ fun ε => c * g (s * ε) := by
  obtain ⟨n₀, hn₀, s, hs0, hs1, hnot⟩ := exists_not_canRemove_sum A hB hγ
  have hsε : ∀ ε, 0 < ε → ε < 1 → 0 < s * ε ∧ s * ε < 1 := fun ε h0 h1 =>
    ⟨by positivity, by nlinarith⟩
  obtain ⟨c, hc, hrate⟩ := hasRate_of_large (H := A) (γ := γ) (g := fun ε => g (s * ε)) one_pos n₀
    (fun ε h0 h1 => hg0 _ (hsε ε h0 h1).1 (hsε ε h0 h1).2)
    (fun ε h0 h1 => hg1 _ (hsε ε h0 h1).1 (hsε ε h0 h1).2) fun ε h0 h1 V _ G _ hn hd hr => by
      have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn₀.trans_le hn
      have h2 := h (s * ε) (hsε ε h0 h1).1 (hsε ε h0 h1).2 V G hd (hnot ε h0 h1 V G hn hd hr)
      have h3 : (G.labelledCopyCount (A ⊕g B) : ℝ) ≤
          G.labelledCopyCount A * (Fintype.card V : ℝ) ^ Fintype.card W₂ := by
        exact_mod_cast copies_sum_le (A := A) (B := B) (G := G)
      rw [one_mul]
      refine le_of_mul_le_mul_right ?_ (pow_pos hV (Fintype.card W₂))
      refine le_trans (le_of_eq ?_) (h2.trans h3)
      rw [Fintype.card_sum, pow_add]
      ring
  exact ⟨c, s, hc, hs0, hs1, hrate⟩

/-- The linear removal threshold does not change. -/
theorem linRemovalThreshold_sum : linRemovalThreshold (A ⊕g B) = linRemovalThreshold A := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun γ hγ => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun γ hγ => ?_)
  · rcases le_or_gt 1 γ with h1 | h1
    · exact (linRemovalThreshold_le_one _).trans h1
    have hγ0 := (linRemovalThreshold_nonneg _).trans_lt hγ
    obtain ⟨c, hc, h⟩ := exists_rate_of_lt hγ
    obtain ⟨c', hc', h'⟩ := hasRate_sum A hB hγ0 (g := fun ε => min c 1 * ε)
      (fun ε h0 _ => by positivity) (fun ε h0 h1 => by nlinarith [min_le_right c 1])
      (h.mono fun ε h0 _ => by gcongr; exact min_le_left _ _)
    exact linRemovalThreshold_le hγ0.le h1.le (c := c' * min c 1) (by positivity)
      (h'.mono fun ε _ _ => by rw [mul_assoc])
  · rcases le_or_gt 1 γ with h1 | h1
    · exact (linRemovalThreshold_le_one _).trans h1
    have hγ0 := (linRemovalThreshold_nonneg _).trans_lt hγ
    obtain ⟨c, hc, h⟩ := exists_rate_of_lt hγ
    obtain ⟨c', s, hc', hs, -, h'⟩ := hasRate_of_sum A hB hγ0 (g := fun ε => min c 1 * ε)
      (fun ε h0 _ => by positivity) (fun ε h0 h1 => by nlinarith [min_le_right c 1])
      (h.mono fun ε h0 _ => by gcongr; exact min_le_left _ _)
    exact linRemovalThreshold_le hγ0.le h1.le (c := c' * min c 1 * s) (by positivity)
      (h'.mono fun ε _ _ => le_of_eq (by ring))

/-- The polynomial removal threshold does not change. -/
theorem polyRemovalThreshold_sum (hA : ∃ u v, A.Adj u v) :
    polyRemovalThreshold (A ⊕g B) = polyRemovalThreshold A := by
  have hAB : ∃ u v, (A ⊕g B).Adj u v := by
    obtain ⟨u, v, huv⟩ := hA
    exact ⟨.inl u, .inl v, by simpa using huv⟩
  have hbd : ∀ μ ε : ℝ, 0 < μ → 0 < ε → ε < 1 → min μ 1 * ε ^ (1 / μ) ≤ 1 := by
    intro μ ε hμ h0 h1
    calc min μ 1 * ε ^ (1 / μ) ≤ 1 * 1 := by
          gcongr
          · exact min_le_right _ _
          · exact Real.rpow_le_one h0.le h1.le (by positivity)
      _ = 1 := one_mul 1
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun γ hγ => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun γ hγ => ?_)
  · rcases le_or_gt 1 γ with h1 | h1
    · exact (polyRemovalThreshold_le_one _).trans h1
    obtain ⟨hγ0, μ, hμ, h⟩ := exists_polyRate_of_lt hA hγ
    obtain ⟨c, hc, h'⟩ := hasRate_sum A hB hγ0 (g := fun ε => min μ 1 * ε ^ (1 / μ))
      (fun ε h0 _ => by positivity) (fun ε h0 h1 => hbd μ ε hμ h0 h1)
      (h.mono fun ε h0 _ => by gcongr; exact min_le_left _ _)
    exact polyRemovalThreshold_le_of_rate hAB hγ0.le h1.le (a := c * min μ 1) (b := 1 / μ)
      (by positivity) (by positivity) (h'.mono fun ε _ _ => by rw [mul_assoc])
  · rcases le_or_gt 1 γ with h1 | h1
    · exact (polyRemovalThreshold_le_one _).trans h1
    obtain ⟨hγ0, μ, hμ, h⟩ := exists_polyRate_of_lt hAB hγ
    obtain ⟨c, s, hc, hs, -, h'⟩ := hasRate_of_sum A hB hγ0 (g := fun ε => min μ 1 * ε ^ (1 / μ))
      (fun ε h0 _ => by positivity) (fun ε h0 h1 => hbd μ ε hμ h0 h1)
      (h.mono fun ε h0 _ => by gcongr; exact min_le_left _ _)
    exact polyRemovalThreshold_le_of_rate hA hγ0.le h1.le (a := c * min μ 1 * s ^ (1 / μ))
      (b := 1 / μ) (by positivity) (by positivity) (h'.mono fun ε h0 _ => le_of_eq (by
        rw [Real.mul_rpow hs.le h0.le]; ring))

/-- The chromatic threshold does not change. -/
theorem chromaticThreshold_sum : chromaticThreshold (A ⊕g B) = chromaticThreshold A := by
  classical
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun γ hγ => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun γ hγ => ?_)
  · obtain ⟨hγ0, C, hC⟩ := exists_chromBounded_of_lt hγ
    obtain ⟨n₀, hn₀, hcont⟩ := exists_sum_contained A hB hγ0
    refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨hγ0.le, max C n₀, fun V _ G _ hG hd => ?_⟩
    by_cases hA : A ⊑ G
    · have hn : Fintype.card V ≤ n₀ := by
        by_contra! hn
        exact hG (hcont V G hn.le (card_edges_ge G hd) hA)
      exact G.colorable_of_fintype.mono (hn.trans (le_max_right _ _))
    · exact (hC V G hA hd).mono (le_max_left _ _)
  · obtain ⟨hγ0, C, hC⟩ := exists_chromBounded_of_lt hγ
    exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨hγ0.le, C, fun V _ G _ hG hd => hC V G (free_sum hG) hd⟩

end Union

/-- **Lemma 5.** Adding a disjoint bipartite graph to a graph with chromatic number three does not
change the three thresholds. -/
theorem lemma_5 {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] (A : SimpleGraph W₁) (B : SimpleGraph W₂)
    (hA : A.chromaticNumber = 3) (hB : B.IsBipartite) :
    chromaticThreshold (A ⊕g B) = chromaticThreshold A ∧
      polyRemovalThreshold (A ⊕g B) = polyRemovalThreshold A ∧
        linRemovalThreshold (A ⊕g B) = linRemovalThreshold A := by
  refine ⟨chromaticThreshold_sum A hB, polyRemovalThreshold_sum A hB ?_, linRemovalThreshold_sum A hB⟩
  have h1 : 2 ≤ A.chromaticNumber := by rw [hA]; norm_num
  rw [two_le_chromaticNumber_iff_ne_bot, ne_bot_iff_exists_adj] at h1
  exact h1

end FoxWigdersonRemovalThresholds
