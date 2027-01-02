import Conjectures.Erdos84CycleSets.Reps
import Conjectures.Erdos84CycleSets.Scales

/-!
# The support lemma

The edges outside a long cycle of a graph without certificates have few incident vertices. This is
the main statement of `ENDPOINTS.md`.
-/

set_option linter.style.header false

open Finset Filter

namespace Erdos84CycleSets

section

variable {n q L : ℕ} {G : SimpleGraph (Fin n)} {c : ℕ → Fin n} {h : ℕ}

/-- The edges of a rim. -/
def RimEdge {V : Type*} (c : ℕ → V) (h : ℕ) (x y : V) : Prop :=
  (∃ i, 1 ≤ i ∧ i < h ∧ s(x, y) = s(c i, c (i + 1))) ∨ s(x, y) = s(c h, c 1)

/-- An explicit form of the support lemma. Here `x` is the cube root of `q`. -/
theorem card_support_le (hC : NoCertificate n q L (cycleLengths G)) (hr : Rim G c h)
    (hh : n < q + h) (hL9 : 9 ≤ L) (hnL : n ≤ 2 ^ L) (hqn : q ≤ n) {x : ℝ} (hx : 1 ≤ x)
    (hxq : x ^ 3 = q) (hlarge : 2 * 10 ^ 6 * (L : ℝ) ^ 16 ≤ x ^ 2) {S : Finset (Fin n)}
    (hS : ∀ u ∈ S, ∃ v, G.Adj u v ∧ ¬ RimEdge c h u v) :
    (#S : ℝ) ≤ 10 ^ 12 * L ^ 4 * x ^ 5 := by
  classical
  have h3 := hr.three_le
  set R := (Icc 1 h).image c with hR
  have hcinj : ∀ i ∈ Icc 1 h, ∀ j ∈ Icc 1 h, c i = c j → i = j := fun i hi j hj hij =>
    hr.inj (by simpa using hi) (by simpa using hj) hij
  have hRc : #R = h := by
    rw [hR, card_image_of_injOn fun i hi j hj hij => hcinj i hi j hj hij]; simp
  have hoff : #(univ \ R) ≤ q := by
    rw [card_sdiff_of_subset (subset_univ _), hRc, card_univ, Fintype.card_fin]; omega
  set B : ℝ := 10 ^ 11 * L ^ 4 * x ^ 5 with hB
  -- chords
  let Ch : ℕ → ℕ → Prop := fun a b => 1 ≤ a ∧ a + 1 < b ∧ b ≤ h ∧ b + 3 ≤ a + h + 1 ∧ G.Adj (c a) (c b)
  have hchord : ∀ F : Finset (ℕ × ℕ), (∀ p ∈ F, Ch p.1 p.2) → Links G c h 1 (fun _ => c 1) F :=
    fun F hF => ⟨hr, .inl rfl, fun p hp => (hF p hp).1, fun p hp => (hF p hp).2.1,
      fun p hp => (hF p hp).2.2.1, fun p hp => (hF p hp).2.2.2.1, fun _ p hp => (hF p hp).2.2.2.2,
      fun h => absurd h (by norm_num), fun h => absurd h (by norm_num),
      fun h => absurd h (by norm_num)⟩
  set A₁ := (Icc 1 h).filter fun a => ∃ b, Ch a b with hA₁
  set A₂ := (Icc 1 h).filter fun b => ∃ a, Ch a b with hA₂
  have hb₁ : (#A₁ : ℝ) ≤ B := by
    have : ∀ a, ∃ b, a ∈ A₁ → Ch a b := fun a => by
      by_cases ha : a ∈ A₁
      · obtain ⟨b, hb⟩ := (mem_filter.1 ha).2
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h => absurd h ha⟩
    choose g hg using this
    have hi : Function.Injective fun a => (a, g a) := fun a a' h => congrArg Prod.fst h
    rw [← card_image_of_injective A₁ hi]
    refine card_links_le hC (hchord _ fun p hp => ?_) ?_ hL9 hnL hqn hx hxq hlarge
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hp; exact hg a ha
    · intro p hp p' hp' he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_coe.1 hp')
      simp only at he; rw [he]
  have hb₂ : (#A₂ : ℝ) ≤ B := by
    have : ∀ b, ∃ a, b ∈ A₂ → Ch a b := fun b => by
      by_cases hb : b ∈ A₂
      · obtain ⟨a, ha⟩ := (mem_filter.1 hb).2
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose g hg using this
    have hi : Function.Injective fun b => (g b, b) := fun a a' h => congrArg Prod.snd h
    rw [← card_image_of_injective A₂ hi]
    refine card_links_le_right hC (hchord _ fun p hp => ?_) ?_ hL9 hnL hqn hx hxq hlarge
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hp; exact hg a ha
    · intro p hp p' hp' he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_coe.1 hp')
      simp only at he; rw [he]
  -- a maximal matching between the vertices off the rim and the rim
  let Mt : Finset (Fin n × ℕ) → Prop := fun M =>
    (∀ m ∈ M, m.1 ∉ R ∧ m.2 ∈ Icc 1 h ∧ G.Adj m.1 (c m.2)) ∧
      Set.InjOn Prod.fst (M : Set (Fin n × ℕ)) ∧ Set.InjOn Prod.snd (M : Set (Fin n × ℕ))
  obtain ⟨M, hM, hMmax⟩ := exists_max_image (((univ : Finset (Fin n)) ×ˢ Icc 1 h).powerset.filter Mt)
    card ⟨∅, by simp [Mt]⟩
  obtain ⟨-, hM1, hM2, hM3⟩ := mem_filter.1 hM
  have hMq : #M ≤ q := by
    rw [← card_image_of_injOn hM2]
    refine le_trans (card_le_card fun v hv => ?_) hoff
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hv
    exact mem_sdiff.2 ⟨mem_univ _, (hM1 m hm).1⟩
  have hmax : ∀ u ∉ R, ∀ i ∈ Icc 1 h, G.Adj u (c i) → u ∈ M.image Prod.fst ∨ i ∈ M.image Prod.snd := by
    intro u hu i hi hui
    by_contra hc
    push Not at hc
    have hnot : (u, i) ∉ M := fun h => hc.1 (mem_image_of_mem _ h)
    have := hMmax (insert (u, i) M) (mem_filter.2 ⟨mem_powerset.2 (insert_subset
      (mem_product.2 ⟨mem_univ _, hi⟩) fun m hm => mem_product.2 ⟨mem_univ _, (hM1 m hm).2.1⟩),
      ?_, ?_, ?_⟩)
    · rw [card_insert_of_notMem hnot] at this; omega
    · intro m hm
      rcases mem_insert.1 hm with rfl | hm
      · exact ⟨hu, hi, hui⟩
      · exact hM1 m hm
    · rw [coe_insert, Set.injOn_insert (by simpa using hnot)]
      exact ⟨hM2, by rw [← coe_image, mem_coe]; exact hc.1⟩
    · rw [coe_insert, Set.injOn_insert (by simpa using hnot)]
      exact ⟨hM3, by rw [← coe_image, mem_coe]; exact hc.2⟩
  have hanc : ∀ i, ∃ u, i ∈ M.image Prod.snd → (u, i) ∈ M := fun i => by
    by_cases hi : i ∈ M.image Prod.snd
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 hi
      exact ⟨m.1, fun _ => hm⟩
    · exact ⟨c 1, fun h => absurd h hi⟩
  choose ω hω using hanc
  have hω2 : ∀ a ∈ M.image Prod.snd, ∀ a' ∈ M.image Prod.snd, a ≠ a' → ω a ≠ ω a' :=
    fun a ha a' ha' hne he => hne (congrArg Prod.snd (hM2 (hω a ha) (hω a' ha') he))
  have hoffR : ∀ u ∉ R, ∀ i, 1 ≤ i → i ≤ h → u ≠ c i := fun u hu i h1 h2 he =>
    hu (he ▸ mem_image_of_mem _ (mem_Icc.2 ⟨h1, h2⟩))
  set E₁ := (Icc 1 h).filter fun i => ∃ m ∈ M, m.2 + 2 < i ∧ G.Adj m.1 (c i) with hE₁
  set E₂ := (Icc 1 h).filter fun i => ∃ m ∈ M, i + 2 < m.2 ∧ G.Adj m.1 (c i) with hE₂
  have hd₁ : (#E₁ : ℝ) ≤ B := by
    have : ∀ i, ∃ a, i ∈ E₁ → a ∈ M.image Prod.snd ∧ a + 2 < i ∧ G.Adj (ω a) (c i) := fun i => by
      by_cases hi : i ∈ E₁
      · obtain ⟨m, hm, h1, h2⟩ := (mem_filter.1 hi).2
        have h4 := mem_image_of_mem Prod.snd hm
        have h5 : ω m.2 = m.1 := congrArg Prod.fst (hM3 (hω _ h4) hm rfl)
        exact ⟨m.2, fun _ => ⟨h4, h1, by rw [h5]; exact h2⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose g hg using this
    have hi : Function.Injective fun b => (g b, b) := fun a a' h => congrArg Prod.snd h
    rw [← card_image_of_injective E₁ hi]
    have hpp : ∀ p ∈ E₁.image fun b => (g b, b), p.1 ∈ M.image Prod.snd ∧ p.1 + 2 < p.2 ∧
        p.2 ≤ h ∧ G.Adj (ω p.1) (c p.2) := fun p hp => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hp
      obtain ⟨h1, h2, h4⟩ := hg b hb
      exact ⟨h1, h2, (mem_Icc.1 (mem_filter.1 hb).1).2, h4⟩
    have hmem : ∀ a ∈ M.image Prod.snd, 1 ≤ a ∧ G.Adj (ω a) (c a) ∧ ω a ∉ R := fun a ha => by
      have := hM1 _ (hω a ha)
      exact ⟨(mem_Icc.1 this.2.1).1, this.2.2, this.1⟩
    refine card_links_le_right (s := 2) (w := fun p => ω p.1) hC ⟨hr, .inr rfl, fun p hp => ?_,
      fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun h => absurd h (by norm_num),
      fun _ p hp => ?_, fun _ p hp => ?_, fun _ p hp p' hp' h1 _ => ?_⟩ ?_ hL9 hnL hqn hx hxq hlarge
    · exact (hmem _ (hpp p hp).1).1
    · exact (hpp p hp).2.1
    · exact (hpp p hp).2.2.1
    · have := (hpp p hp).2.2.1
      have := (hmem _ (hpp p hp).1).1
      omega
    · exact ⟨(hmem _ (hpp p hp).1).2.1.symm, (hpp p hp).2.2.2⟩
    · exact hoffR _ (hmem _ (hpp p hp).1).2.2
    · exact hω2 _ (hpp p hp).1 _ (hpp p' hp').1 h1
    · intro p hp p' hp' he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_coe.1 hp')
      simp only at he; rw [he]
  have hd₂ : (#E₂ : ℝ) ≤ B := by
    have : ∀ i, ∃ a, i ∈ E₂ → a ∈ M.image Prod.snd ∧ i + 2 < a ∧ G.Adj (ω a) (c i) := fun i => by
      by_cases hi : i ∈ E₂
      · obtain ⟨m, hm, h1, h2⟩ := (mem_filter.1 hi).2
        have h4 := mem_image_of_mem Prod.snd hm
        have h5 : ω m.2 = m.1 := congrArg Prod.fst (hM3 (hω _ h4) hm rfl)
        exact ⟨m.2, fun _ => ⟨h4, h1, by rw [h5]; exact h2⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose g hg using this
    have hi : Function.Injective fun a => (a, g a) := fun a a' h => congrArg Prod.fst h
    rw [← card_image_of_injective E₂ hi]
    have hpp : ∀ p ∈ E₂.image fun a => (a, g a), p.2 ∈ M.image Prod.snd ∧ p.1 + 2 < p.2 ∧
        1 ≤ p.1 ∧ G.Adj (ω p.2) (c p.1) := fun p hp => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hp
      obtain ⟨h1, h2, h4⟩ := hg b hb
      exact ⟨h1, h2, (mem_Icc.1 (mem_filter.1 hb).1).1, h4⟩
    have hmem : ∀ a ∈ M.image Prod.snd, a ≤ h ∧ G.Adj (ω a) (c a) ∧ ω a ∉ R := fun a ha => by
      have := hM1 _ (hω a ha)
      exact ⟨(mem_Icc.1 this.2.1).2, this.2.2, this.1⟩
    refine card_links_le (s := 2) (w := fun p => ω p.2) hC ⟨hr, .inr rfl, fun p hp => ?_,
      fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun h => absurd h (by norm_num),
      fun _ p hp => ?_, fun _ p hp => ?_, fun _ p hp p' hp' _ h1 => ?_⟩ ?_ hL9 hnL hqn hx hxq hlarge
    · exact (hpp p hp).2.2.1
    · exact (hpp p hp).2.1
    · exact (hmem _ (hpp p hp).1).1
    · have := (hpp p hp).2.2.1
      have := (hmem _ (hpp p hp).1).1
      omega
    · exact ⟨(hpp p hp).2.2.2.symm, (hmem _ (hpp p hp).1).2.1⟩
    · exact hoffR _ (hmem _ (hpp p hp).1).2.2
    · exact hω2 _ (hpp p hp).1 _ (hpp p' hp').1 h1
    · intro p hp p' hp' he
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_coe.1 hp')
      simp only at he; rw [he]
  -- positions near an anchor
  set Nr := M.biUnion fun m => Icc (m.2 - 2) (m.2 + 2) with hNr
  have hNrc : #Nr ≤ 5 * q := by
    have := card_biUnion_le_card_mul M (fun m => Icc (m.2 - 2) (m.2 + 2)) 5 fun m _ => by
      rw [Nat.card_Icc]; omega
    calc #Nr ≤ #M * 5 := this
      _ ≤ q * 5 := Nat.mul_le_mul_right _ hMq
      _ = 5 * q := by ring
  have hcov : S ⊆ (univ \ R) ∪ (A₁ ∪ A₂ ∪ (E₁ ∪ E₂) ∪ Nr).image c := by
    intro u hu
    obtain ⟨v, huv, hne⟩ := hS u hu
    by_cases huR : u ∈ R
    swap
    · exact mem_union_left _ (mem_sdiff.2 ⟨mem_univ _, huR⟩)
    refine mem_union_right _ ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 huR
    refine mem_image_of_mem _ ?_
    have hi' := mem_Icc.1 hi
    by_cases hvR : v ∈ R
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hvR
      have hj' := mem_Icc.1 hj
      refine mem_union_left _ (mem_union_left _ ?_)
      have hij : i ≠ j := fun h => huv.ne (by rw [h])
      have e1 : j ≠ i + 1 := fun h => hne (.inl ⟨i, by omega, by omega, by rw [h]⟩)
      have e2 : i ≠ j + 1 := fun h =>
        hne (.inl ⟨j, by omega, by omega, by rw [h, Sym2.eq_swap]⟩)
      have e3 : ¬ (i = h ∧ j = 1) := fun h => hne (.inr (by rw [h.1, h.2]))
      have e4 : ¬ (j = h ∧ i = 1) := fun h => hne (.inr (by rw [h.1, h.2, Sym2.eq_swap]))
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact mem_union_left _ (mem_filter.2 ⟨hi, j, by omega, by omega, by omega, by omega, huv⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hi, j, by omega, by omega, by omega, by omega,
          huv.symm⟩)
    · rcases hmax v hvR i hi huv.symm with h1 | h1
      · obtain ⟨m, hm, rfl⟩ := mem_image.1 h1
        by_cases h2 : m.2 + 2 < i
        · exact mem_union_left _ (mem_union_right _ (mem_union_left _
            (mem_filter.2 ⟨hi, m, hm, h2, huv.symm⟩)))
        by_cases h4 : i + 2 < m.2
        · exact mem_union_left _ (mem_union_right _ (mem_union_right _
            (mem_filter.2 ⟨hi, m, hm, h4, huv.symm⟩)))
        · exact mem_union_right _ (mem_biUnion.2 ⟨m, hm, mem_Icc.2 ⟨by omega, by omega⟩⟩)
      · obtain ⟨m, hm, rfl⟩ := mem_image.1 h1
        exact mem_union_right _ (mem_biUnion.2 ⟨m, hm, mem_Icc.2 ⟨by omega, by omega⟩⟩)
  have hcard : #S ≤ q + (#A₁ + #A₂ + (#E₁ + #E₂) + 5 * q) := by
    refine (card_le_card hcov).trans ((card_union_le _ _).trans (add_le_add hoff ?_))
    refine card_image_le.trans ((card_union_le _ _).trans (add_le_add ?_ hNrc))
    exact (card_union_le _ _).trans (add_le_add (card_union_le _ _) (card_union_le _ _))
  have hcard' : (#S : ℝ) ≤ q + (#A₁ + #A₂ + (#E₁ + #E₂) + 5 * q) := by exact_mod_cast hcard
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hqx : (q : ℝ) ≤ L ^ 4 * x ^ 5 := by
    rw [← hxq]
    calc x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ hx (by norm_num)
      _ = 1 * x ^ 5 := by ring
      _ ≤ L ^ 4 * x ^ 5 := by gcongr; exact one_le_pow₀ hL1
  have h0 : 0 ≤ (L : ℝ) ^ 4 * x ^ 5 := by positivity
  rw [hB] at hb₁ hb₂ hd₁ hd₂
  nlinarith

end

/-- **Support lemma** (`ENDPOINTS.md`). There is a constant `C` such that the following holds for
all sufficiently large `n`. Let `n ^ 0.49 ≤ q ≤ n` and let `G` be a graph on `n` vertices whose set
of cycle lengths contains no certificate at `q`. Then for every cycle `p` of length greater than
`n - q`, the edges of `G` that are not edges of `p` have together at most `C q ^ (5/3) L ^ 12`
endpoints, where `L = ⌈log₂ n⌉`. -/
theorem support_lemma : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (n : ℝ) ^ (0.49 : ℝ) ≤ q →
    q ≤ n → ∀ G : SimpleGraph (Fin n), NoCertificate n q (Nat.clog 2 n) (cycleLengths G) →
      ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle → n < q + p.length →
        (({x | ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges} : Set (Fin n)).ncard : ℝ) ≤
          C * (q : ℝ) ^ (5 / 3 : ℝ) * (Nat.clog 2 n : ℝ) ^ 12 := by
  classical
  refine ⟨10 ^ 12, by positivity, ?_⟩
  filter_upwards [tendsto_clog.eventually_ge_atTop 9, eventually_ge_atTop 1,
    eventually_clog_pow_le_rpow (2 * 10 ^ 6) 16 (ε := 0.3) (by norm_num)] with n hL9 hn1 hlog
  intro q hq hqn G hC v p hp hlen
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hq1 : (1 : ℝ) ≤ q := (Real.one_le_rpow hn1' (by norm_num)).trans hq
  set x : ℝ := (q : ℝ) ^ ((1 : ℝ) / 3) with hx
  have hx3 : x ^ 3 = q := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hx5 : x ^ 5 = (q : ℝ) ^ (5 / 3 : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hx2 : (n : ℝ) ^ (0.3 : ℝ) ≤ x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    calc (n : ℝ) ^ (0.3 : ℝ) ≤ (n : ℝ) ^ ((0.49 : ℝ) * (1 / 3 * (2 : ℕ))) :=
          Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
      _ = ((n : ℝ) ^ (0.49 : ℝ)) ^ ((1 : ℝ) / 3 * (2 : ℕ)) := Real.rpow_mul (by positivity) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hq (by norm_num)
  have hrim := exists_rim hp
  have hedge : ∀ i < p.length, s(p.getVert i, p.getVert (i + 1)) ∈ p.edges := fun i hi =>
    p.mk_mem_edges_iff_exists.2 ⟨i, hi, rfl⟩
  have hmain := card_support_le hC hrim hlen hL9 (le_two_pow_clog n) hqn
    (Real.one_le_rpow hq1 (by norm_num)) hx3 (hlog.trans hx2)
    (S := univ.filter fun x => ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges) fun u hu => by
      obtain ⟨y, h1, h2⟩ := (mem_filter.1 hu).2
      refine ⟨y, h1, ?_⟩
      rintro (⟨i, -, h3, h4⟩ | h4)
      · exact h2 (h4 ▸ hedge i h3)
      · refine h2 (h4 ▸ ?_)
        have := hedge 0 (by have := hp.three_le_length; omega)
        simpa using this
  have hset : ({x | ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges} : Set (Fin n)).ncard =
      #(univ.filter fun x => ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [hset, ← hx5]
  refine hmain.trans ?_
  have hL1 : (1 : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast (show 1 ≤ Nat.clog 2 n by omega)
  calc 10 ^ 12 * (Nat.clog 2 n : ℝ) ^ 4 * x ^ 5 ≤ 10 ^ 12 * (Nat.clog 2 n : ℝ) ^ 12 * x ^ 5 := by
        gcongr
        norm_num
    _ = _ := by ring

end Erdos84CycleSets
