import Conjectures.JSetsPrescribedDifferences.Large
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Building sparse sets with prescribed differences

Thick sets, the weight condition, and the construction of Section 2 of `PROOF.md`: distant
translates of all allowed patterns are placed in long intervals of a thick set `D`.
-/

open Finset Filter Topology

namespace JSetsPrescribedDifferences

/-- The total weight of `A` is less than `ε`. -/
def Light (w : ℕ → ℝ) (ε : ℝ) (A : Set ℕ) : Prop :=
  Summable (A.indicator w) ∧ ∑' a, A.indicator w a < ε

/-! ### Thick sets -/

/-- A thick set contains all finite subsums of an infinite sequence. -/
theorem Thick.exists_sums {D : Set ℕ} (hD : Thick D) :
    ∃ x : ℕ → ℕ, (∀ i, 0 < x i) ∧ ∀ I : Finset ℕ, I.Nonempty → ∑ i ∈ I, x i ∈ D := by
  choose g hg hgD using hD
  let s : ℕ → ℕ := fun n => Nat.rec 0 (fun _ s => s + g s) n
  have hs : ∀ n, ∑ i ∈ range n, g (s i) = s n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ih]
  refine ⟨fun i => g (s i), fun i => hg _, fun I hI => ?_⟩
  have h1 := I.max'_mem hI
  set n := I.max' hI
  have h2 : ∑ i ∈ I.erase n, g (s i) ≤ s n := by
    rw [← hs n]
    refine sum_le_sum_of_subset fun i hi => mem_range.2 ?_
    exact lt_of_le_of_ne (I.le_max' i (mem_of_mem_erase hi)) (ne_of_mem_erase hi)
  rw [← add_sum_erase I _ h1]
  exact hgD (s n) _ (by omega) (by omega)

theorem IPStar.meets {S G : Set ℕ} (hS : IPStar S) (hG : Thick G) : ∃ t ∈ S, t ∈ G := by
  obtain ⟨x, hx, hxG⟩ := hG.exists_sums
  obtain ⟨I, hI, hIS⟩ := hS x hx
  exact ⟨_, hIS, hxG I hI⟩

/-- A set that meets every infinite finite-sums set has bounded gaps. -/
theorem IPStar.bounded_gaps {S : Set ℕ} (hS : IPStar S) :
    ∃ L, ∀ a, 0 < a → ∃ n ∈ S, a ≤ n ∧ n ≤ a + L := by
  by_contra h
  push Not at h
  obtain ⟨t, ht, ht'⟩ := hS.meets (G := Sᶜ) fun L => by
    obtain ⟨a, ha, hL⟩ := h L
    exact ⟨a, ha, fun n h1 h2 hn => (hL n hn h1).not_ge h2⟩
  exact ht' ht

/-- The positions `T > N` for which `[T - M, T + M']` lies in the thick set `D` form a thick set. -/
theorem Thick.positions {D : Set ℕ} (hD : Thick D) (N M M' : ℕ) :
    Thick {T | N < T ∧ ∀ n, T ≤ n + M → n ≤ T + M' → n ∈ D} := by
  intro L
  obtain ⟨a, ha, h⟩ := hD (N + 1 + M + L + M')
  exact ⟨a + N + 1 + M, by omega, fun T h1 h2 =>
    ⟨by omega, fun n h3 h4 => h n (by omega) (by omega)⟩⟩

/-! ### Finite stages -/

/-- A finite stage: elements and differences lie in `D`, and the weight is below `δ`. -/
structure Stage (D : Set ℕ) (w : ℕ → ℝ) (δ : ℝ) (A : Finset ℕ) : Prop where
  sub : ∀ a ∈ A, a ∈ D
  diff_sub : diff (A : Set ℕ) ⊆ D
  wt : ∑ a ∈ A, w a < δ

theorem Stage.empty {D : Set ℕ} {w : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) : Stage D w δ ∅ :=
  ⟨by simp, by rintro d ⟨_, a, ha, _⟩; simp at ha, by simpa using hδ⟩

/-- Far translates of a finite set do not spoil the weight bound. -/
theorem exists_far {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw : Tendsto w atTop (𝓝 0)) {δ : ℝ}
    {A : Finset ℕ} (hA : ∑ a ∈ A, w a < δ) (V : Finset ℕ) :
    ∃ N, ∀ T, N < T → ∑ a ∈ A ∪ V.image (T + ·), w a < δ := by
  have h1 : Tendsto (fun T => ∑ a ∈ A, w a + ∑ v ∈ V, w (T + v)) atTop
      (𝓝 (∑ a ∈ A, w a + ∑ v ∈ V, 0)) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun v _ => hw.comp (tendsto_add_atTop_nat v))
  rw [sum_const_zero, add_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const hA)
  refine ⟨N, fun T hT => lt_of_le_of_lt ?_ (hN T hT.le)⟩
  calc ∑ a ∈ A ∪ V.image (T + ·), w a
      ≤ ∑ a ∈ A, w a + ∑ a ∈ V.image (T + ·), w a := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hw0 _)
    _ = _ := by rw [sum_image fun _ _ _ _ h => Nat.add_left_cancel h]

/-- In a thick set, a pattern with differences in `D` can be added at a thick set of positions. -/
theorem Stage.add {D : Set ℕ} {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw : Tendsto w atTop (𝓝 0)) {δ : ℝ}
    {A : Finset ℕ} (hA : Stage D w δ A) (hD : Thick D) {V : Finset ℕ}
    (hV : diff (V : Set ℕ) ⊆ D) (N : ℕ) :
    ∃ G, Thick G ∧ ∀ T ∈ G, N < T ∧ Stage D w δ (A ∪ V.image (T + ·)) := by
  obtain ⟨N', hN'⟩ := exists_far hw0 hw hA.wt V
  refine ⟨_, hD.positions (N + N' + A.sup id) (A.sup id) (V.sup id), fun T hT => ?_⟩
  obtain ⟨hT, hTD⟩ := hT
  have hAle : ∀ a ∈ A, a ≤ A.sup id := fun a ha => Finset.le_sup (f := id) ha
  have hVle : ∀ a ∈ V, a ≤ V.sup id := fun a ha => Finset.le_sup (f := id) ha
  refine ⟨by omega, ?_, ?_, hN' T (by omega)⟩
  · intro a ha
    rcases mem_union.1 ha with ha | ha
    · exact hA.sub a ha
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      exact hTD _ (by omega) (by have := hVle v hv; omega)
  · rintro d ⟨hd, a, ha, had⟩
    rcases mem_union.1 (mem_coe.1 ha) with ha | ha <;>
      rcases mem_union.1 (mem_coe.1 had) with had | had
    · exact hA.diff_sub ⟨hd, a, ha, had⟩
    · obtain ⟨v, hv, h⟩ := mem_image.1 had
      have := hAle a ha
      have := hVle v hv
      exact hTD d (by omega) (by omega)
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      have := hAle _ had
      omega
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      obtain ⟨u, hu, h⟩ := mem_image.1 had
      exact hV ⟨hd, v, hv, by rwa [mem_coe, show v + d = u by omega]⟩

/-- The union of an increasing sequence of stages. -/
theorem Stage.iUnion {D : Set ℕ} {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) {δ ε : ℝ} (hδ : δ < ε)
    {A : ℕ → Finset ℕ} (hA : ∀ n, Stage D w δ (A n)) (hm : Monotone A) :
    (⋃ n, (A n : Set ℕ)) ⊆ D ∧ diff (⋃ n, (A n : Set ℕ)) ⊆ D ∧ Light w ε (⋃ n, (A n : Set ℕ)) := by
  classical
  refine ⟨Set.iUnion_subset fun n => (hA n).sub, ?_, ?_⟩
  · rintro d ⟨hd, a, ha, had⟩
    obtain ⟨m, hm'⟩ := Set.mem_iUnion.1 ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 had
    exact (hA (max m n)).diff_sub ⟨hd, a, hm (le_max_left m n) hm', hm (le_max_right m n) hn⟩
  · have h0 : ∀ a, 0 ≤ (⋃ n, (A n : Set ℕ)).indicator w a := fun a =>
      Set.indicator_nonneg (fun _ _ => hw0 _) a
    have h1 : ∀ u : Finset ℕ, ∑ a ∈ u, (⋃ n, (A n : Set ℕ)).indicator w a ≤ δ := by
      intro u
      have : ∀ᶠ n in atTop, ∀ a ∈ u, a ∈ (⋃ n, (A n : Set ℕ)) → a ∈ A n := by
        refine (eventually_all_finset u).2 fun a _ => ?_
        by_cases ha : a ∈ (⋃ n, (A n : Set ℕ))
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
          filter_upwards [eventually_ge_atTop n] with k hk _ using hm hk hn
        · exact Eventually.of_forall fun _ h => absurd h ha
      obtain ⟨n, hn⟩ := this.exists
      refine le_trans ?_ (hA n).wt.le
      rw [← sum_filter_add_sum_filter_not u (· ∈ (⋃ n, (A n : Set ℕ))),
        sum_congr rfl fun a ha => Set.indicator_of_mem (mem_filter.1 ha).2 w,
        sum_congr (s₁ := u.filter _) rfl fun a ha => Set.indicator_of_notMem (mem_filter.1 ha).2 w,
        sum_const_zero, add_zero]
      exact sum_le_sum_of_subset_of_nonneg
        (fun a ha => hn a (mem_filter.1 ha).1 (mem_filter.1 ha).2) fun _ _ _ => hw0 _
    have h2 := summable_of_sum_le h0 h1
    exact ⟨h2, (h2.tsum_le_of_sum_le h1).trans_lt hδ⟩

/-- A sequence of states built step by step. -/
theorem exists_run {σ : Type*} (Ok : σ → Prop) (R : ℕ → σ → σ → Prop) (s₀ : σ) (h₀ : Ok s₀)
    (h : ∀ n s, Ok s → ∃ s', Ok s' ∧ R n s s') :
    ∃ S : ℕ → σ, S 0 = s₀ ∧ (∀ n, Ok (S n)) ∧ ∀ n, R n (S n) (S (n + 1)) := by
  choose! g hg hR using h
  let S : ℕ → σ := fun n => Nat.rec s₀ g n
  have hS : ∀ n, Ok (S n) := fun n => by
    induction n with
    | zero => exact h₀
    | succ n ih => exact hg n _ ih
  exact ⟨S, rfl, hS, fun n => hR n _ (hS n)⟩

/-- Every element of a countable type can be listed infinitely often. -/
theorem exists_list (α : Type*) [Nonempty α] [Countable α] :
    ∃ e : ℕ → α, ∀ a N, ∃ n, N ≤ n ∧ e n = a := by
  obtain ⟨g, hg⟩ := exists_surjective_nat α
  refine ⟨fun n => g n.unpair.1, fun a N => ?_⟩
  obtain ⟨m, rfl⟩ := hg a
  exact ⟨Nat.pair m N, Nat.right_le_pair m N, by simp⟩

/-- For a thick set `D` there is a sparse set in `D` with difference set `D` that contains distant
translates of all patterns with differences in `D`. -/
theorem Thick.exists_hasTranslates {D : Set ℕ} (hD : Thick D) (h0 : 0 ∉ D) {w : ℕ → ℝ}
    (hw0 : ∀ n, 0 ≤ w n) (hw : Tendsto w atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ D, diff A = D ∧ Light w ε A ∧ HasTranslates Dᶜ A := by
  obtain ⟨e, he⟩ := exists_list (Finset ℕ)
  obtain ⟨S, -, hS, hR⟩ := exists_run (Stage D w (ε / 2))
    (fun n A A' => A ⊆ A' ∧ (Allowed Dᶜ (e n) → ∃ T, n < T ∧ ∀ q ∈ e n, T + q ∈ A')) ∅
    (Stage.empty (half_pos hε)) (fun n A hA => by
      by_cases hP : Allowed Dᶜ (e n)
      · obtain ⟨G, hG, hG'⟩ := hA.add hw0 hw hD (fun d hd => not_not.1 (hP.2 d hd)) n
        obtain ⟨T, -, hT⟩ := hG 0
        obtain ⟨h1, h2⟩ := hG' T (hT T le_rfl (by omega))
        exact ⟨_, h2, subset_union_left, fun _ => ⟨T, h1, fun q hq =>
          mem_union_right _ (mem_image_of_mem _ hq)⟩⟩
      · exact ⟨A, hA, Subset.rfl, fun h => absurd h hP⟩)
  have hm : Monotone S := monotone_nat_of_le_succ fun n => (hR n).1
  obtain ⟨h1, h2, h3⟩ := Stage.iUnion hw0 (half_lt_self hε) hS hm
  have h4 : HasTranslates Dᶜ (⋃ n, (S n : Set ℕ)) := fun P hP N => by
    obtain ⟨n, hn, rfl⟩ := he P N
    obtain ⟨T, hT, hTS⟩ := (hR n).2 hP
    exact ⟨T, by omega, fun q hq => Set.mem_iUnion.2 ⟨n + 1, hTS q hq⟩⟩
  refine ⟨_, h1, h2.antisymm fun d hd => ?_, h3, h4⟩
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => h0 (h ▸ hd)
  obtain ⟨T, -, hT⟩ := h4 {0, d} ⟨by simp, by
    rintro c ⟨hc, a, ha, hac⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hac
    have : c = d := by omega
    exact this ▸ not_not.2 hd⟩ 0
  exact ⟨hd0, T, by simpa using hT 0 (by simp), hT d (by simp)⟩

end JSetsPrescribedDifferences
