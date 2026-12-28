import Conjectures.AbelianMinimumCovers.Homocyclic

/-!
# Lower bounds for covers

* `card_ge_of_abelian`, `containsAll_product`: the least order of an abelian group that contains all
  abelian groups of order `p ^ m` is `p ^ f m`.
* `card_ge_of_lt_prime`: for `p > m` the same bound holds for all finite groups.
* `exists_minimum_abelian_cover`: Theorem 3 for a finite family of abelian `p`-groups of rank at most
  `p - 1`.
-/

namespace AbelianMinimumCovers

open Subgroup

universe u v

/-- `∏_{i = 1}^m C_{p^⌊m/i⌋}`. -/
abbrev AbelianCover (p m : ℕ) : Type := ∀ i : Fin m, C (p ^ (m / (i + 1)))

lemma card_abelianCover (p m : ℕ) : Nat.card (AbelianCover p m) = p ^ f m := by
  rw [f_eq_sum_range]
  exact card_pi_C p (fun i => m / (i + 1))

lemma succ_mul_le_of_antitone {l : ℕ → ℕ} (hl : Antitone l) {m : ℕ}
    (hs : ∑ i ∈ Finset.range m, l i = m) {i : ℕ} (hi : i < m) : (i + 1) * l i ≤ m := by
  calc (i + 1) * l i = ∑ _j ∈ Finset.range (i + 1), l i := by simp
    _ ≤ ∑ j ∈ Finset.range (i + 1), l j :=
        Finset.sum_le_sum fun j hj => hl (by simp at hj; omega)
    _ ≤ ∑ j ∈ Finset.range m, l j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = m := hs

lemma Embeds.pi_same {ι : Type*} {X Y : ι → Type*} [∀ i, Group (X i)] [∀ i, Group (Y i)]
    (h : ∀ i, Embeds (X i) (Y i)) : Embeds (∀ i, X i) (∀ i, Y i) :=
  Embeds.pi some (fun i => ⟨i, rfl⟩) (fun k i hk => by obtain rfl := Option.some.inj hk; exact h k)

theorem containsAll_product {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ContainsAllAbelian (p ^ m) (AbelianCover p m) := by
  intro A _ hA
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨l, hl, hs, h⟩ := exists_exponents_of_card A hA
  refine h.trans (Embeds.pi_same fun i => Embeds.cyclic hp ?_)
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
  exact succ_mul_le_of_antitone hl hs i.2

/-- Homocyclic groups inside a group that contains all abelian groups of order `p ^ m`. -/
lemma ContainsAllAbelian.homocyclic {p m : ℕ} {G : Type u} [Group G]
    (h : ContainsAllAbelian (p ^ m) G) (j : ℕ) :
    Embeds (Fin (m / (j + 1)) → C (p ^ (j + 1))) G := by
  refine Embeds.trans (B := (Fin (m / (j + 1)) → C (p ^ (j + 1))) × C (p ^ (m % (j + 1))))
    ⟨MonoidHom.inl _ _, fun a b hab => (Prod.mk.inj hab).1⟩ (h _ ?_)
  rw [Nat.card_prod, card_pi_C p (fun _ => j + 1), show Nat.card (C (p ^ (m % (j + 1)))) = _ from
    Nat.card_zmod _, ← pow_add]
  congr 1
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [mul_comm]; exact Nat.div_add_mod m (j + 1)

theorem card_ge_of_class {p R m : ℕ} [Fact p.Prime] {Φ : ∀ (G : Type u) [Group G], Prop}
    (hΦ : NormalizationClass p R Φ) (hm : m ≤ R) (G : Type u) [Group G] [Finite G] (hG : Φ G)
    (h : ContainsAllAbelian (p ^ m) G) : p ^ f m ≤ Nat.card G := by
  rw [f_eq_sum_range]
  exact card_ge_of_sections hΦ m (fun i => m / (i + 1)) (fun i _ => (Nat.div_le_self _ _).trans hm)
    G hG fun i _ => HasSection.of_embeds Fact.out (h.homocyclic i)

/-- A finite abelian group that contains all abelian groups of order `p ^ m` has order at least
`p ^ f m`. -/
theorem card_ge_of_abelian {p : ℕ} (hp : p.Prime) (m : ℕ) (G : Type u) [Group G] [Finite G]
    (hG : ∀ a b : G, a * b = b * a) (h : ContainsAllAbelian (p ^ m) G) : p ^ f m ≤ Nat.card G :=
  have : Fact p.Prime := ⟨hp⟩
  card_ge_of_class (normalizationClass_abelian p m) le_rfl G hG h

/-- A Sylow `p`-subgroup of a group that contains all abelian groups of order `p ^ m` contains them
as well. -/
lemma ContainsAllAbelian.sylow {p m : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (h : ContainsAllAbelian (p ^ m) G) (P : Sylow p G) : ContainsAllAbelian (p ^ m) P :=
  fun A _ hA => embeds_sylow P (IsPGroup.of_card hA) (h A hA)

/-- To bound the order of a finite cover from below it is enough to treat `p`-groups. -/
lemma card_ge_of_pGroup {p m k : ℕ} (hp : p.Prime)
    (H : ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G → ContainsAllAbelian (p ^ m) G →
      k ≤ Nat.card G) (G : Type u) [Group G] [Finite G] (h : ContainsAllAbelian (p ^ m) G) :
    k ≤ Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  exact (H P P.isPGroup' (h.sylow P)).trans
    (Nat.le_of_dvd Nat.card_pos (P : Subgroup G).card_subgroup_dvd_card)

/-- For `p > m` no group of order less than `p ^ f m` contains all abelian groups of order
`p ^ m`. -/
theorem card_ge_of_lt_prime {p m : ℕ} (hp : p.Prime) (hm : m < p) (G : Type u) [Group G] [Finite G]
    (h : ContainsAllAbelian (p ^ m) G) : p ^ f m ≤ Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  exact card_ge_of_pGroup hp (fun G _ _ hG h => card_ge_of_class (normalizationClass_pGroup p)
    (by omega) G hG h) G h

section General

variable {p : ℕ} [Fact p.Prime]

/-- The number of nontrivial cyclic factors is at most the rank. -/
lemma le_rank_of_embeds {A : Type v} [CommGroup A] [Finite A] {k : ℕ}
    (h : Embeds (Fin k → C (p ^ 1)) A) : k ≤ Group.rank A := by
  have hp := Fact.out (p := p.Prime)
  let P : A →* A := powMonoidHom p
  have h1 : p ^ k ≤ Nat.card P.ker := by
    obtain ⟨φ, hφ⟩ := h
    have h2 : ∀ x, φ x ∈ P.ker := fun x => by
      show (φ x) ^ p = 1
      rw [← map_pow, ← map_one φ]
      congr 1
      funext i
      show p • Multiplicative.toAdd (x i) = 0
      have h3 : ((p : ℕ) : ZMod (p ^ 1)) = 0 := by rw [ZMod.natCast_eq_zero_iff, pow_one]
      rw [nsmul_eq_mul, h3, zero_mul]
    have h3 : Embeds (Fin k → C (p ^ 1)) P.ker :=
      ⟨φ.codRestrict P.ker h2, fun a b hab => hφ (congrArg Subtype.val hab)⟩
    have h4 := h3.card_le
    rw [card_pi_C p (fun _ => 1)] at h4
    simpa using h4
  have h2 : Nat.card (A ⧸ P.range) = Nat.card P.ker := by
    have h3 : Nat.card P.range * Nat.card P.ker = Nat.card A := by
      rw [← index_ker, mul_comm, card_mul_index]
    have h4 := P.range.card_eq_card_quotient_mul_card_subgroup
    rw [← h3, mul_comm] at h4
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h4).symm
  have h3 : Nat.card (A ⧸ P.range) ∣ p ^ Group.rank (A ⧸ P.range) := by
    apply card_dvd_exponent_pow_rank'
    rintro ⟨a⟩
    exact (QuotientGroup.eq_one_iff (N := P.range) (a ^ p)).2 ⟨a, rfl⟩
  have h4 : Group.rank (A ⧸ P.range) ≤ Group.rank A :=
    Group.rank_le_of_surjective (QuotientGroup.mk' P.range) (QuotientGroup.mk'_surjective _)
  have h5 := Nat.le_of_dvd (pow_pos hp.pos _) h3
  rw [h2] at h5
  exact ((Nat.pow_le_pow_iff_right hp.one_lt).1 (h1.trans h5)).trans h4

/-- **Theorem 3**, for a class of groups with the normalization property. -/
theorem exists_minimum_abelian_cover_of_class {R : ℕ} {Φ : ∀ (G : Type u) [Group G], Prop}
    (hΦ : NormalizationClass p R Φ) (hΦp : ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G → Φ G)
    {ι : Type*} [Finite ι] (A : ι → Type v) [∀ i, CommGroup (A i)] [∀ i, Finite (A i)]
    (hA : ∀ i, IsPGroup p (A i)) (hr : ∀ i, Group.rank (A i) ≤ R) :
    ∃ (K : Type) (_ : CommGroup K) (_ : Finite K), (∀ i, Embeds (A i) K) ∧
      ∀ (G : Type u) [Group G] [Finite G], (∀ i, Embeds (A i) G) → Nat.card K ≤ Nat.card G := by
  classical
  have hp := Fact.out (p := p.Prime)
  have := Fintype.ofFinite ι
  choose n l hl hl0 hem using fun i => exists_exponents (p := p) (A i) (hA i)
  let N := Finset.univ.sup n
  let μ : ℕ → ℕ := fun k => Finset.univ.sup fun i => l i k
  have hN : ∀ i, n i ≤ N := fun i => Finset.le_sup (f := n) (Finset.mem_univ i)
  have hlμ : ∀ i k, l i k ≤ μ k := fun i k => Finset.le_sup (f := fun i => l i k) (Finset.mem_univ i)
  have hμ : Antitone μ := fun a b hab => Finset.sup_mono_fun fun i _ => hl i hab
  have hfin : ∀ k : Fin N, Finite (C (p ^ μ k)) := fun k =>
    have : NeZero (p ^ μ k) := ⟨(pow_pos hp.pos _).ne'⟩
    inferInstanceAs (Finite (ZMod (p ^ μ k)))
  refine ⟨∀ k : Fin N, C (p ^ μ k), inferInstance, inferInstance, fun i =>
    (hem i N (hN i)).1.trans (Embeds.pi_same fun k => Embeds.cyclic hp (hlμ i k)), ?_⟩
  intro G _ _ h
  -- pass to a Sylow subgroup
  let P : Sylow p G := default
  have hP : ∀ i, Embeds (A i) P := fun i => embeds_sylow P (hA i) (h i)
  refine le_trans ?_ (Nat.le_of_dvd Nat.card_pos (P : Subgroup G).card_subgroup_dvd_card)
  -- the number of exponents that are larger than `j`
  let s : ℕ → ℕ := fun j => ((Finset.range N).filter fun k => j < μ k).card
  have hsj : ∀ j, s j ≠ 0 → ∃ i, ∀ k < s j, k < N ∧ j < l i k := by
    intro j hj
    have hlt : j < μ (s j - 1) := by
      by_contra hle
      have hsub : (Finset.range N).filter (fun k => j < μ k) ⊆ Finset.range (s j - 1) := by
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_range]
        by_contra hge
        exact hle (hk.2.trans_le (hμ (not_lt.1 hge)))
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_range] at h1
      have h2 : s j ≤ s j - 1 := h1
      omega
    obtain ⟨i, -, hi⟩ := Finset.lt_sup_iff.1 hlt
    have hsN : s j ≤ N := by simpa using Finset.card_filter_le (Finset.range N) fun k => j < μ k
    exact ⟨i, fun k hk => ⟨by omega, hi.trans_le (hl i (by omega))⟩⟩
  have hs : ∀ j a, a ≤ j + 1 → s j ≠ 0 → ∃ i, Embeds (Fin (s j) → C (p ^ a)) (A i) := by
    intro j a ha hj
    obtain ⟨i, hi⟩ := hsj j hj
    refine ⟨i, Embeds.trans ?_ (hem i N (hN i)).2⟩
    refine Embeds.pi (fun k : Fin N => if h : k.1 < s j then some ⟨k, h⟩ else none)
      (fun k => ⟨⟨k, (hi k k.2).1⟩, by simp⟩) fun k k' hk => Embeds.cyclic hp ?_
    by_cases h : k.1 < s j
    · have := (hi k h).2
      omega
    · rw [dite_eq_right h] at hk; simp at hk
  have hsum : ∑ j ∈ Finset.range (μ 0), s j = ∑ k ∈ Finset.range N, μ k := by
    simp only [s, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.card_filter]
    have : (Finset.range (μ 0)).filter (fun j => j < μ k) = Finset.range (μ k) := by
      ext j
      have := hμ (Nat.zero_le k)
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  rw [card_pi_C p μ, ← hsum]
  refine card_ge_of_sections hΦ (μ 0) s (fun j _ => ?_) P (hΦp P P.isPGroup') fun j _ =>
    HasSection.of_embeds hp ?_
  · by_cases hj : s j = 0
    · omega
    · obtain ⟨i, hi⟩ := hs j 1 (by omega) hj
      exact (le_rank_of_embeds hi).trans (hr i)
  · by_cases hj : s j = 0
    · have : IsEmpty (Fin (s j)) := by rw [hj]; infer_instance
      exact Embeds.of_subsingleton
    · obtain ⟨i, hi⟩ := hs j (j + 1) le_rfl hj
      exact hi.trans (hP i)

/-- **Theorem 3.** Let `A i`, for `i` in a finite index type, be finite abelian `p`-groups of rank
at most `p - 1`. Then some finite abelian group `K` contains all of them, and no finite group that
contains all of them has smaller order than `K`. -/
theorem exists_minimum_abelian_cover {ι : Type*} [Finite ι] (A : ι → Type v)
    [∀ i, CommGroup (A i)] [∀ i, Finite (A i)] (hA : ∀ i, IsPGroup p (A i))
    (hr : ∀ i, Group.rank (A i) ≤ p - 1) :
    ∃ (K : Type) (_ : CommGroup K) (_ : Finite K), (∀ i, Embeds (A i) K) ∧
      ∀ (G : Type u) [Group G] [Finite G], (∀ i, Embeds (A i) G) → Nat.card K ≤ Nat.card G :=
  exists_minimum_abelian_cover_of_class (normalizationClass_pGroup p) (fun _ _ _ h => h) A hA hr

/-- **The remark after Theorem 3.** The hypothesis `hKJ` is a statement about normal elementary
abelian subgroups of order `p ^ n`, `n ≤ R`. For odd `p` and `R = 5` it is a theorem of Konvisser and
Jonah (1975), which is not proved here. -/
theorem exists_minimum_abelian_cover_of_normalization {R : ℕ}
    (hKJ : ∀ (G : Type u) [Group G] [Finite G], IsPGroup p G → ∀ n ≤ R, ∀ E : Subgroup G,
      IsElementary p E → Nat.card E = p ^ n →
        ∃ N : Subgroup G, N.Normal ∧ IsElementary p N ∧ Nat.card N = p ^ n)
    {ι : Type*} [Finite ι] (A : ι → Type v)
    [∀ i, CommGroup (A i)] [∀ i, Finite (A i)] (hA : ∀ i, IsPGroup p (A i))
    (hr : ∀ i, Group.rank (A i) ≤ R) :
    ∃ (K : Type) (_ : CommGroup K) (_ : Finite K), (∀ i, Embeds (A i) K) ∧
      ∀ (G : Type u) [Group G] [Finite G], (∀ i, Embeds (A i) G) → Nat.card K ≤ Nat.card G :=
  exists_minimum_abelian_cover_of_class (Φ := fun G _ => IsPGroup p G)
    { quotient := fun _ _ _ N _ h => h.to_quotient N
      normalize := fun G _ _ h n hn E hE hEc => by
        obtain ⟨N, hN, hN', hNc⟩ := hKJ G h n hn E hE hEc
        exact ⟨N, hN, hNc, hN'.pow_eq⟩ }
    (fun _ _ _ h => h) A hA hr

end General

end AbelianMinimumCovers
