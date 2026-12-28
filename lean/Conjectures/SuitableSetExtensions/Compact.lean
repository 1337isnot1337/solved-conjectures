import Conjectures.SuitableSetExtensions.Basic
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Compact groups and Theorem 2

A lift `s : ι → G` that converges to `1` modulo a compact subgroup `M` is improved step by step:
`exists_step` replaces `M` by a smaller subgroup `M ∩ ⋂ U n`, and `exists_limit` passes to the
intersection of a chain of subgroups. Zorn's lemma then gives a lift that converges to `1`
(`exists_lift_compact`). This replaces the transfinite recursion of the written proof, and it
needs neither the Peter–Weyl theorem nor Gleason's theorem on local sections. The same two steps
show that every compact group has a suitable set (`inS_of_compact`), a theorem of Hofmann and
Morris.
-/

universe u v

open Set Filter Topology Pointwise

namespace SuitableSetExtensions

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Closed symmetric neighborhoods `U n` of `1` with `U (n + 1) * U (n + 1) ⊆ U n`. -/
structure NhdSeq (U : ℕ → Set G) : Prop where
  mem_nhds : ∀ n, U n ∈ 𝓝 (1 : G)
  closed : ∀ n, IsClosed (U n)
  inv : ∀ n, ∀ x ∈ U n, x⁻¹ ∈ U n
  mul : ∀ n, ∀ x ∈ U (n + 1), ∀ y ∈ U (n + 1), x * y ∈ U n

namespace NhdSeq

variable {U : ℕ → Set G}

theorem one_mem (h : NhdSeq U) (n : ℕ) : (1 : G) ∈ U n := mem_of_mem_nhds (h.mem_nhds n)

theorem succ_subset (h : NhdSeq U) (n : ℕ) : U (n + 1) ⊆ U n := fun x hx => by
  simpa using h.mul n x hx 1 (h.one_mem _)

theorem antitone (h : NhdSeq U) : Antitone U := antitone_nat_of_succ_le h.succ_subset

/-- The intersection of the sets `U n` is a subgroup. -/
def core (h : NhdSeq U) : Subgroup G where
  carrier := ⋂ n, U n
  one_mem' := mem_iInter.2 h.one_mem
  mul_mem' hx hy := mem_iInter.2 fun n =>
    h.mul n _ (mem_iInter.1 hx _) _ (mem_iInter.1 hy _)
  inv_mem' hx := mem_iInter.2 fun n => h.inv n _ (mem_iInter.1 hx n)

theorem mem_core (h : NhdSeq U) {x : G} : x ∈ h.core ↔ ∀ n, x ∈ U n := mem_iInter

theorem isClosed_core (h : NhdSeq U) : IsClosed (h.core : Set G) := isClosed_iInter h.closed

end NhdSeq

variable [IsTopologicalGroup G]

/-- The neighborhoods `U n` can be chosen inside given neighborhoods `W n`. -/
theorem exists_nhdSeq_subset {W : ℕ → Set G} (hW : ∀ n, W n ∈ 𝓝 (1 : G)) :
    ∃ U : ℕ → Set G, NhdSeq U ∧ ∀ n, U n ⊆ W n := by
  have h0 : ∀ V ∈ 𝓝 (1 : G), ∃ W ∈ 𝓝 (1 : G), IsClosed W ∧ (∀ x ∈ W, x⁻¹ ∈ W) ∧
      ∀ x ∈ W, ∀ y ∈ W, x * y ∈ V := by
    intro V hV
    obtain ⟨W, hW, hWV⟩ := exists_nhds_one_split hV
    obtain ⟨C, hC, hCc, hCW⟩ := exists_mem_nhds_isClosed_subset hW
    refine ⟨C ∩ C⁻¹, inter_mem hC (inv_mem_nhds_one G hC), hCc.inter hCc.inv,
      fun x hx => ⟨hx.2, by simpa using hx.1⟩, fun x hx y hy => hWV x (hCW hx.1) y (hCW hy.1)⟩
  choose! f hf hfc hfi hfm using h0
  let U : ℕ → Set G := fun n => Nat.rec (f (W 0)) (fun n V => f (V ∩ W (n + 1))) n
  have hU : ∀ n, U n ∈ 𝓝 (1 : G) := by
    intro n
    induction n with
    | zero => exact hf _ (hW 0)
    | succ n ih => exact hf _ (inter_mem ih (hW _))
  have hU' n := inter_mem (hU n) (hW (n + 1))
  refine ⟨U, ⟨hU, fun n => ?_, fun n => ?_, fun n x hx y hy => (hfm _ (hU' n) x hx y hy).1⟩,
    fun n x hx => ?_⟩
  · cases n with
    | zero => exact hfc _ (hW 0)
    | succ n => exact hfc _ (hU' n)
  · cases n with
    | zero => exact hfi _ (hW 0)
    | succ n => exact hfi _ (hU' n)
  · cases n with
    | zero => simpa using hfm _ (hW 0) x hx 1 (mem_of_mem_nhds (hU 0))
    | succ n => simpa using (hfm _ (hU' n) x hx 1 (mem_of_mem_nhds (hU (n + 1)))).2

theorem exists_nhdSeq [T2Space G] {x : G} (hx : x ≠ 1) : ∃ U : ℕ → Set G, NhdSeq U ∧ x ∉ U 0 := by
  obtain ⟨U, hU, h⟩ := exists_nhdSeq_subset (W := fun _ => {x}ᶜ) fun _ =>
    isOpen_compl_singleton.mem_nhds hx.symm
  exact ⟨U, hU, fun hx => h 0 hx rfl⟩

/-- In a compact group the neighborhoods can be chosen invariant under conjugation. -/
theorem exists_nhdSeq_conj [T2Space G] [CompactSpace G] {x : G} (hx : x ≠ 1) :
    ∃ U : ℕ → Set G, NhdSeq U ∧ x ∉ U 0 ∧ ∀ n, ∀ y ∈ U n, ∀ g : G, g * y * g⁻¹ ∈ U n := by
  obtain ⟨U, hU, hxU⟩ := exists_nhdSeq hx
  refine ⟨fun n => {y | ∀ g : G, g * y * g⁻¹ ∈ U n}, ⟨fun n => ?_, fun n => ?_, fun n y hy g => ?_,
    fun n y hy z hz g => ?_⟩, fun h => hxU (by simpa using h 1), fun n y hy g k => ?_⟩
  · have h1 : ∀ g ∈ (univ : Set G), ∀ᶠ p : G × G in 𝓝 (1, g), p.2 * p.1 * p.2⁻¹ ∈ U n := by
      intro g _
      have hc : ContinuousAt (fun p : G × G => p.2 * p.1 * p.2⁻¹) (1, g) := by fun_prop
      exact hc.preimage_mem_nhds (by simpa using hU.mem_nhds n)
    have h2 := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun y g => g * y * g⁻¹ ∈ U n) h1
    filter_upwards [h2] with y hy g using hy g trivial
  · rw [ofPred_forall]
    exact isClosed_iInter fun g => (hU.closed n).preimage (by fun_prop)
  · have := hU.inv n _ (hy g)
    simpa [mul_assoc] using this
  · have := hU.mul n _ (hy g) _ (hz g)
    simpa [mul_assoc] using this
  · simpa [mul_assoc] using hy (k * g)

omit [IsTopologicalGroup G] in
/-- A decreasing sequence of sets `M ∩ U n` with `M` compact is finally contained in every
neighborhood of the intersection. -/
theorem NhdSeq.exists_subset [T2Space G] {U : ℕ → Set G} (hU : NhdSeq U) {M : Set G}
    (hM : IsCompact M) {V : Set G} (hV : IsOpen V) (h : M ∩ hU.core ⊆ V) : ∃ n, M ∩ U n ⊆ V := by
  refine exists_subset_nhds_of_isCompact (V := fun n => M ∩ U n) ?_
    (fun n => hM.inter_right (hU.closed n)) (hV.mem_nhdsSet.2 fun x hx => h ?_)
  · exact directed_of_isDirected_le fun a b hab => inter_subset_inter_right _ (hU.antitone hab)
  · rw [mem_iInter] at hx
    exact ⟨(hx 0).1, hU.mem_core.2 fun n => (hx n).2⟩

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A point of `P` that lies in all sets `U n` which meet `P`. -/
theorem exists_mem_of_antitone {U : ℕ → Set G} (hU : Antitone U) {P : Set G} (hP : P.Nonempty)
    (h : (∀ n, ∃ y ∈ U n, y ∈ P) → ∃ x ∈ P, ∀ n, x ∈ U n) :
    ∃ x ∈ P, ∀ n, (∃ y ∈ U n, y ∈ P) → x ∈ U n := by
  by_cases h1 : ∀ n, ∃ y ∈ U n, y ∈ P
  · obtain ⟨x, hx, hx'⟩ := h h1
    exact ⟨x, hx, fun n _ => hx' n⟩
  · push Not at h1
    classical
    have hn := Nat.find_spec h1
    have hm := fun k => Nat.find_min h1 (m := k)
    set n := Nat.find h1
    rcases Nat.eq_zero_or_eq_succ_pred n with h' | h'
    · obtain ⟨x, hx⟩ := hP
      exact ⟨x, hx, fun j ⟨z, hz, hz'⟩ => (hn z (hU (by omega : n ≤ j) hz) hz').elim⟩
    · have := hm n.pred (by omega)
      push Not at this
      obtain ⟨y, hy, hy'⟩ := this
      refine ⟨y, hy', fun j ⟨z, hz, hz'⟩ => hU (?_ : j ≤ n.pred) hy⟩
      by_contra hjk
      exact hn z (hU (by omega : n ≤ j) hz) hz'

variable {ι : Type v} {l : Filter ι}

/-- `s` converges to `1` along `l` modulo the subgroup `M`. -/
def ConvMod (l : Filter ι) (s : ι → G) (M : Subgroup G) : Prop :=
  ∀ V ∈ 𝓝 (1 : G), ∀ᶠ i in l, s i ∈ V * (M : Set G)

omit [IsTopologicalGroup G] in
theorem ConvMod.tendsto {s : ι → G} (h : ConvMod l s ⊥) : Tendsto s l (𝓝 1) := by
  intro V hV
  have := h V hV
  rw [Subgroup.coe_bot, Set.mul_singleton] at this
  filter_upwards [this] with i hi
  simpa using hi

/-- The successor step. -/
theorem exists_step [T2Space G] {U : ℕ → Set G} (hU : NhdSeq U) {M : Subgroup G}
    (hM : IsCompact (M : Set G)) {s : ι → G} (hs : ConvMod l s M) :
    ∃ s' : ι → G, (∀ i, (s i)⁻¹ * s' i ∈ M) ∧ ConvMod l s' (M ⊓ hU.core) := by
  -- choose `s' i` in `U n` whenever the coset of `s i` meets `U n`
  have h1 (i : ι) : ∃ x, (s i)⁻¹ * x ∈ M ∧
      ∀ n, (∃ y ∈ U n, (s i)⁻¹ * y ∈ M) → x ∈ U n := by
    refine exists_mem_of_antitone hU.antitone (P := {y | (s i)⁻¹ * y ∈ M}) ⟨s i, by simp⟩ fun h => ?_
    have hc : IsCompact {y | (s i)⁻¹ * y ∈ M} := by
      have := hM.image (continuous_const_mul (s i))
      convert this using 1
      ext y
      exact ⟨fun hy => ⟨_, hy, by simp⟩, by rintro ⟨m, hm, rfl⟩; simpa using hm⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => {y | (s i)⁻¹ * y ∈ M} ∩ U n)
      (fun n => inter_subset_inter_right _ (hU.succ_subset n))
      (fun n => by obtain ⟨y, hy, hy'⟩ := h n; exact ⟨y, hy', hy⟩)
      (hc.inter_right (hU.closed 0)) (fun n => hc.isClosed.inter (hU.closed n))
    rw [mem_iInter] at hx
    exact ⟨x, (hx 0).1, fun n => (hx n).2⟩
  choose s' h2 h3 using h1
  refine ⟨s', h2, fun V hV => ?_⟩
  -- `O * W ⊆ V` with `W` open
  obtain ⟨O, hO, hOV⟩ := exists_nhds_one_split hV
  obtain ⟨W, hWO, hW, hW1⟩ := mem_nhds_iff.1 hO
  obtain ⟨n, hn⟩ := hU.exists_subset hM (hW.mul_right (t := ((M ⊓ hU.core : Subgroup G) : Set G)))
    (fun x hx => ⟨1, hW1, x, hx, one_mul x⟩)
  filter_upwards [hs _ (inter_mem hO (hU.mem_nhds (n + 1)))] with i hi
  obtain ⟨v, ⟨hvO, hvU⟩, m, hm, hvm⟩ := hi
  have hvm : v * m = s i := hvm
  -- the coset of `s i` contains `v`
  have hv : s' i ∈ U (n + 1) := h3 i (n + 1) ⟨v, hvU, by
    rw [← hvm]; simpa using hm⟩
  have h4 : v⁻¹ * s' i ∈ (M : Set G) ∩ U n := by
    refine ⟨?_, hU.mul n _ (hU.inv _ _ hvU) _ hv⟩
    have := M.mul_mem hm (h2 i)
    rw [← hvm] at this
    simpa [mul_assoc] using this
  obtain ⟨w, hw, k, hk, hwk⟩ := hn h4
  refine ⟨v * w, hOV v hvO w (hWO hw), k, hk, ?_⟩
  have hwk : w * k = v⁻¹ * s' i := hwk
  simp [mul_assoc, hwk]

/-- The limit step: a directed family of compact subgroups with compatible lifts. -/
theorem exists_limit [T2Space G] {κ : Type*} [Nonempty κ] (M : κ → Subgroup G)
    (hM : ∀ a, IsCompact (M a : Set G)) (s : κ → ι → G) (hs : ∀ a, ConvMod l (s a) (M a))
    (hd : ∀ a b, ∃ c, M c ≤ M a ∧ M c ≤ M b ∧ (∀ i, (s a i)⁻¹ * s c i ∈ M a) ∧
      ∀ i, (s b i)⁻¹ * s c i ∈ M b) :
    ∃ s' : ι → G, (∀ a i, (s a i)⁻¹ * s' i ∈ M a) ∧ ConvMod l s' (⨅ a, M a) := by
  have h1 (i : ι) : (⋂ a, {y | (s a i)⁻¹ * y ∈ M a}).Nonempty := by
    have hc a : IsCompact {y | (s a i)⁻¹ * y ∈ M a} := by
      have := (hM a).image (continuous_const_mul (s a i))
      convert this using 1
      ext y
      exact ⟨fun hy => ⟨_, hy, by simp⟩, by rintro ⟨m, hm, rfl⟩; simpa using hm⟩
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_
      (fun a => ⟨s a i, by simp⟩) hc fun a => (hc a).isClosed
    intro a b
    obtain ⟨c, h1, h2, h3, h4⟩ := hd a b
    refine ⟨c, fun y hy => ?_, fun y hy => ?_⟩
    · simpa [mul_assoc] using (M a).mul_mem (h3 i) (h1 hy)
    · simpa [mul_assoc] using (M b).mul_mem (h4 i) (h2 hy)
  choose s' hs' using h1
  have hs' a i : (s a i)⁻¹ * s' i ∈ M a := mem_iInter.1 (hs' i) a
  refine ⟨s', hs', fun V hV => ?_⟩
  obtain ⟨O, hO, hOV⟩ := exists_nhds_one_split hV
  obtain ⟨W, hWO, hW, hW1⟩ := mem_nhds_iff.1 hO
  obtain ⟨a, ha⟩ : ∃ a, (M a : Set G) ⊆ W * ((⨅ a, M a : Subgroup G) : Set G) := by
    refine exists_subset_nhds_of_isCompact (V := fun a => (M a : Set G)) ?_ hM
      (hW.mul_right.mem_nhdsSet.2 ?_)
    · intro a b
      obtain ⟨c, h1, h2, -⟩ := hd a b
      exact ⟨c, h1, h2⟩
    · intro x hx
      refine ⟨1, hW1, x, ?_, one_mul x⟩
      rw [Subgroup.coe_iInf]
      exact hx
  filter_upwards [hs a O hO] with i ⟨v, hv, m, hm, hvm⟩
  have hvm : v * m = s a i := hvm
  have h4 : v⁻¹ * s' i ∈ M a := by
    have := (M a).mul_mem hm (hs' a i)
    rw [← hvm] at this
    simpa [mul_assoc] using this
  obtain ⟨w, hw, k, hk, hwk⟩ := ha h4
  refine ⟨v * w, hOV v hv w (hWO hw), k, hk, ?_⟩
  have hwk : w * k = v⁻¹ * s' i := hwk
  simp [mul_assoc, hwk]

/-- A lift that converges to `1` modulo a compact subgroup `N` can be changed inside the cosets of
`N` such that it converges to `1`. -/
theorem exists_lift_compact [T2Space G] {N : Subgroup G} (hN : IsCompact (N : Set G)) {s : ι → G}
    (hs : ConvMod l s N) : ∃ s' : ι → G, (∀ i, (s i)⁻¹ * s' i ∈ N) ∧ Tendsto s' l (𝓝 1) := by
  let P := {p : Subgroup G × (ι → G) // IsCompact (p.1 : Set G) ∧ p.1 ≤ N ∧
    (∀ i, (s i)⁻¹ * p.2 i ∈ N) ∧ ConvMod l p.2 p.1}
  let r : P → P → Prop := fun p q => q.1.1 ≤ p.1.1 ∧ ∀ i, (p.1.2 i)⁻¹ * q.1.2 i ∈ p.1.1
  have hr : ∀ {p q t : P}, r p q → r q t → r p t := fun {p q t} h1 h2 =>
    ⟨h2.1.trans h1.1, fun i => by
      simpa [mul_assoc] using p.1.1.mul_mem (h1.2 i) (h1.1 (h2.2 i))⟩
  have hrefl : ∀ p : P, r p p := fun p => ⟨le_rfl, fun i => by simp⟩
  obtain ⟨m, hm⟩ : ∃ m : P, ∀ a, r m a → r a m := by
    refine exists_maximal_of_chains_bounded (fun c hc => ?_) hr
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⟨(N, s), hN, le_rfl, fun i => by simp, hs⟩, by simp⟩
    have := hne.to_subtype
    obtain ⟨s', h1, h2⟩ := exists_limit (fun a : c => a.1.1.1) (fun a => a.1.2.1)
      (fun a => a.1.1.2) (fun a => a.1.2.2.2.2) (by
        intro a b
        rcases eq_or_ne a b with rfl | hab
        · exact ⟨a, le_rfl, le_rfl, (hrefl a.1).2, (hrefl a.1).2⟩
        rcases hc a.2 b.2 (Subtype.coe_injective.ne hab) with h | h
        · exact ⟨b, h.1, le_rfl, h.2, (hrefl b.1).2⟩
        · exact ⟨a, le_rfl, h.1, (hrefl a.1).2, h.2⟩)
    obtain ⟨a₀⟩ := this
    refine ⟨⟨(⨅ a : c, a.1.1.1, s'), ?_, ?_, fun i => ?_, h2⟩, fun a ha => ?_⟩
    · refine a₀.1.2.1.of_isClosed_subset ?_ (iInf_le (fun a : c => a.1.1.1) a₀)
      rw [Subgroup.coe_iInf]
      exact isClosed_iInter fun a => a.1.2.1.isClosed
    · exact (iInf_le (fun a : c => a.1.1.1) a₀).trans a₀.1.2.2.1
    · simpa [mul_assoc] using N.mul_mem (a₀.1.2.2.2.1 i) (a₀.1.2.2.1 (h1 a₀ i))
    · exact ⟨iInf_le (fun a : c => a.1.1.1) ⟨a, ha⟩, h1 ⟨a, ha⟩⟩
  obtain ⟨⟨M, t⟩, hMc, hMN, hst, ht⟩ := m
  have hbot : M = ⊥ := by
    by_contra hne
    obtain ⟨x, hxM, hx⟩ := M.bot_or_exists_ne_one.resolve_left hne
    obtain ⟨U, hU, hxU⟩ := exists_nhdSeq hx
    obtain ⟨t', h1, h2⟩ := exists_step hU hMc ht
    have := hm ⟨(M ⊓ hU.core, t'), hMc.inter_right hU.isClosed_core, inf_le_left.trans hMN,
      fun i => by simpa [mul_assoc] using N.mul_mem (hst i) (hMN (h1 i)), h2⟩
      ⟨inf_le_left, h1⟩
    exact hxU (hU.mem_core.1 (this.1 hxM).2 0)
  subst hbot
  exact ⟨t, hst, ht.tendsto⟩

/-- Lifting to `G` from the quotient by a compact normal subgroup. -/
theorem exists_section_compact [T2Space G] {N : Subgroup G} [N.Normal]
    (hN : IsCompact (N : Set G)) (S₀ : Set (G ⧸ N)) :
    ∃ σ : G ⧸ N → G, (∀ z ∈ S₀, (σ z : G ⧸ N) = z) ∧ Tendsto σ (𝓝[S₀] 1) (𝓝 1) := by
  let q : G ⧸ N → G := Quotient.out
  have hq (z : G ⧸ N) : (q z : G ⧸ N) = z := Quotient.out_eq z
  obtain ⟨σ, h1, h2⟩ := exists_lift_compact (l := 𝓝[S₀] (1 : G ⧸ N)) (s := q) hN (by
    intro V hV
    have : (QuotientGroup.mk '' V : Set (G ⧸ N)) ∈ 𝓝 (1 : G ⧸ N) :=
      QuotientGroup.isOpenMap_coe.image_mem_nhds hV
    filter_upwards [mem_nhdsWithin_of_mem_nhds this] with z ⟨v, hv, hvz⟩
    refine ⟨v, hv, v⁻¹ * q z, ?_, by simp⟩
    exact QuotientGroup.eq.1 (hvz.trans (hq z).symm))
  exact ⟨σ, fun z _ => by rw [← QuotientGroup.eq.2 (h1 z), hq], h2⟩

/-- Every neighborhood of `1` modulo `M ⊓ hU.core` contains all but finitely many points of a set
`T ⊆ M` that generates `M` modulo `M ⊓ hU.core`. -/
theorem exists_generators [T2Space G] {U : ℕ → Set G} (hU : NhdSeq U) {M : Subgroup G}
    (hM : IsCompact (M : Set G)) : ∃ T ⊆ (M : Set G),
      (∀ V ∈ 𝓝 (1 : G), (T \ (V * ((M ⊓ hU.core : Subgroup G) : Set G))).Finite) ∧
      ∀ L : Subgroup G, IsClosed (L : Set G) → T ⊆ L → M ⊓ hU.core ≤ L → M ≤ L := by
  let A : ℕ → Set G := fun n => Nat.casesOn n (M : Set G) fun n => M ∩ U n
  have hAM n : A n ⊆ M := by
    cases n with
    | zero => exact subset_rfl
    | succ n => exact inter_subset_left
  have hAc n : IsCompact (A n) := by
    cases n with
    | zero => exact hM
    | succ n => exact hM.inter_right (hU.closed n)
  have h1 n : ∃ t ⊆ A n, t.Finite ∧ ∀ x ∈ A n, ∃ y ∈ t, y⁻¹ * x ∈ U n := by
    obtain ⟨t, ht, htA⟩ := (hAc n).elim_nhds_subcover (fun x => (fun y => x⁻¹ * y) ⁻¹' U n)
      fun x _ => by
        have hc : ContinuousAt (fun y => x⁻¹ * y) x := by fun_prop
        exact hc.preimage_mem_nhds (by simpa using hU.mem_nhds n)
    refine ⟨t, ht, t.finite_toSet, fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.1 (htA hx)
    exact ⟨y, hy, hyx⟩
  choose t htA htf ht using h1
  refine ⟨⋃ n, t n, iUnion_subset fun n => (htA n).trans (hAM n), fun V hV => ?_,
    fun L hL htL hcL x hx => ?_⟩
  · obtain ⟨W, hWV, hW, hW1⟩ := mem_nhds_iff.1 hV
    obtain ⟨n, hn⟩ := hU.exists_subset hM
      (hW.mul_right (t := ((M ⊓ hU.core : Subgroup G) : Set G)))
      (fun x hx => ⟨1, hW1, x, hx, one_mul x⟩)
    refine ((finite_Iic n).biUnion fun j _ => htf j).subset ?_
    rintro x ⟨hx, hxV⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    refine mem_biUnion (x := j) (?_ : j ≤ n) hj
    by_contra hlt
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h2 : x ∈ (M : Set G) ∩ U i := htA _ hj
    exact hxV (Set.mul_subset_mul_right hWV (hn ⟨h2.1, hU.antitone (by omega) h2.2⟩))
  · have step : ∀ n, ∃ y ∈ L, y⁻¹ * x ∈ A n := by
      intro n
      induction n with
      | zero => exact ⟨1, L.one_mem, by simpa [A] using hx⟩
      | succ n ih =>
        obtain ⟨y, hy, hyx⟩ := ih
        obtain ⟨z, hz, hzx⟩ := ht n _ hyx
        refine ⟨y * z, L.mul_mem hy (htL (mem_iUnion.2 ⟨n, hz⟩)), ?_, ?_⟩
        · have := M.mul_mem (M.inv_mem (hAM _ (htA n hz))) (hAM _ hyx)
          simpa [mul_assoc] using this
        · simpa [mul_assoc] using hzx
    have hLc : IsClosed {m : G | x * m⁻¹ ∈ L} := hL.preimage (by fun_prop)
    obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => A (n + 1) ∩ {m : G | x * m⁻¹ ∈ L})
      (fun n => inter_subset_inter_left _ (inter_subset_inter_right _ (hU.succ_subset n)))
      (fun n => by
        obtain ⟨y, hy, hyx⟩ := step (n + 1)
        exact ⟨_, hyx, by simpa [mul_assoc] using hy⟩)
      ((hAc 1).inter_right hLc) (fun n => (hAc (n + 1)).isClosed.inter hLc)
    rw [mem_iInter] at hm
    have h3 : m ∈ L := hcL ⟨(hm 0).1.1, hU.mem_core.2 fun n => (hm n).1.2⟩
    have := L.mul_mem (hm 0).2 h3
    simpa using this

/-- Every compact group has a suitable set. -/
theorem inS_of_compact [T2Space G] [CompactSpace G] : InS G := by
  -- The index set is large enough to add new points at every step.
  let ι := Subgroup G × G
  let P := {p : Subgroup G × (ι → G) // (p.1.Normal ∧ IsClosed (p.1 : Set G)) ∧
    ConvMod cofinite p.2 p.1 ∧ (∀ J ≤ p.1, ∀ x, p.2 (J, x) ∈ p.1) ∧
    ∀ L : Subgroup G, IsClosed (L : Set G) → range p.2 ⊆ L → p.1 ≤ L → L = ⊤}
  let r : P → P → Prop := fun p q => q.1.1 ≤ p.1.1 ∧ ∀ i, (p.1.2 i)⁻¹ * q.1.2 i ∈ p.1.1
  have hr : ∀ {p q t : P}, r p q → r q t → r p t := fun {p q t} h1 h2 =>
    ⟨h2.1.trans h1.1, fun i => by
      simpa [mul_assoc] using p.1.1.mul_mem (h1.2 i) (h1.1 (h2.2 i))⟩
  have hrefl : ∀ p : P, r p p := fun p => ⟨le_rfl, fun i => by simp⟩
  obtain ⟨m, hm⟩ : ∃ m : P, ∀ a, r m a → r a m := by
    refine exists_maximal_of_chains_bounded (fun c hc => ?_) hr
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨⟨(⊤, fun _ => 1), ⟨inferInstance, by simp⟩, fun V hV => ?_, by simp,
        fun L _ _ h => top_le_iff.1 h⟩, by simp⟩
      exact Eventually.of_forall fun i => ⟨1, mem_of_mem_nhds hV, 1, trivial, by simp⟩
    have := hne.to_subtype
    have hdir : ∀ a b : c, ∃ d : c, r a.1 d.1 ∧ r b.1 d.1 := by
      intro a b
      rcases eq_or_ne a b with rfl | hab
      · exact ⟨a, hrefl _, hrefl _⟩
      rcases hc a.2 b.2 (Subtype.coe_injective.ne hab) with h | h
      · exact ⟨b, h, hrefl _⟩
      · exact ⟨a, hrefl _, h⟩
    obtain ⟨s', h1, h2⟩ := exists_limit (fun a : c => a.1.1.1) (fun a => a.1.2.1.2.isCompact)
      (fun a => a.1.1.2) (fun a => a.1.2.2.1) (fun a b => by
        obtain ⟨d, h1, h2⟩ := hdir a b
        exact ⟨d, h1.1, h2.1, h1.2, h2.2⟩)
    have hle (a : c) : (⨅ a : c, a.1.1.1) ≤ a.1.1.1 := iInf_le (fun a : c => a.1.1.1) a
    refine ⟨⟨(⨅ a : c, a.1.1.1, s'), ⟨?_, ?_⟩, h2, fun J hJ x => ?_, fun L hL hsL hML => ?_⟩,
      fun a ha => ⟨hle ⟨a, ha⟩, h1 ⟨a, ha⟩⟩⟩
    · exact Subgroup.normal_iInf_normal fun a => a.1.2.1.1
    · change IsClosed (((⨅ a : c, a.1.1.1 : Subgroup G)) : Set G)
      rw [Subgroup.coe_iInf]
      exact isClosed_iInter fun a => a.1.2.1.2
    · refine Subgroup.mem_iInf.2 fun a => ?_
      have := a.1.1.1.mul_mem (a.1.2.2.2.1 J (hJ.trans (hle a)) x) (h1 a (J, x))
      simpa using this
    · -- `L * M a` is a closed subgroup for every member `M a` of the chain
      have h3 (a : c) : L ⊔ a.1.1.1 = ⊤ := by
        have := a.1.2.1.1
        refine a.1.2.2.2.2 _ ?_ ?_ le_sup_right
        · rw [Subgroup.mul_normal]
          exact (hL.isCompact.mul a.1.2.1.2.isCompact).isClosed
        · rintro _ ⟨i, rfl⟩
          have h4 := (L ⊔ a.1.1.1).mul_mem ((le_sup_left : L ≤ _) (hsL ⟨i, rfl⟩))
            ((le_sup_right : a.1.1.1 ≤ L ⊔ a.1.1.1) (a.1.1.1.inv_mem (h1 a i)))
          simpa using h4
      refine eq_top_iff.2 fun x _ => ?_
      have h4 : (⋂ a : c, (a.1.1.1 : Set G) ∩ {m : G | x * m⁻¹ ∈ L}).Nonempty := by
        have hLc : IsClosed {m : G | x * m⁻¹ ∈ L} := hL.preimage (by fun_prop)
        refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_
          (fun a => (a.1.2.1.2.inter hLc).isCompact) fun a => a.1.2.1.2.inter hLc
        · intro a b
          obtain ⟨d, h1, h2⟩ := hdir a b
          exact ⟨d, inter_subset_inter_left _ h1.1, inter_subset_inter_left _ h2.1⟩
        · intro a
          have := a.1.2.1.1
          have h5 : x ∈ ((L ⊔ a.1.1.1 : Subgroup G) : Set G) := by rw [h3 a]; trivial
          rw [Subgroup.mul_normal] at h5
          obtain ⟨y, hy, z, hz, rfl⟩ := h5
          exact ⟨z, hz, by simpa using hy⟩
      obtain ⟨m, hm⟩ := h4
      rw [mem_iInter] at hm
      have h5 : m ∈ L := hML (Subgroup.mem_iInf.2 fun a => (hm a).1)
      obtain ⟨a⟩ := this
      simpa using L.mul_mem (hm a).2 h5
  obtain ⟨⟨M, s⟩, ⟨hMn, hMc⟩, hs, hsM, hgen⟩ := m
  have hbot : M = ⊥ := by
    by_contra hne
    obtain ⟨x, hxM, hx⟩ := M.bot_or_exists_ne_one.resolve_left hne
    obtain ⟨U, hU, hxU, hUc⟩ := exists_nhdSeq_conj hx
    obtain ⟨t, h1, h2⟩ := exists_step hU hMc.isCompact hs
    obtain ⟨T, hTM, hTf, hTg⟩ := exists_generators hU hMc.isCompact
    have hlt : ¬ M ≤ M ⊓ hU.core := fun h => hxU (hU.mem_core.1 (h hxM).2 0)
    have hcn : (hU.core).Normal :=
      ⟨fun y hy g => hU.mem_core.2 fun n => hUc n y (hU.mem_core.1 hy n) g⟩
    classical
    let s' : ι → G := fun i => if i.1 ≤ M then (if i.1 = M ∧ i.2 ∈ T then i.2 else 1) else t i
    have h3 : ∀ i, (s i)⁻¹ * s' i ∈ M := by
      rintro ⟨J, y⟩
      by_cases hJ : J ≤ M
      · refine M.mul_mem (M.inv_mem (hsM J hJ y)) ?_
        simp only [s', hJ, ite_true]
        split_ifs with h
        · exact hTM h.2
        · exact M.one_mem
      · simpa [s', hJ] using h1 (J, y)
    have := hm ⟨(M ⊓ hU.core, s'), ⟨inferInstance, hMc.inter hU.isClosed_core⟩, ?_, ?_, ?_⟩
      ⟨inf_le_left, h3⟩
    · exact hlt this.1
    · intro V hV
      have hf : ((fun y => (M, y)) '' (T \ (V * ((M ⊓ hU.core : Subgroup G) : Set G))) :
        Set ι).Finite := (hTf V hV).image _
      filter_upwards [h2 V hV, hf.compl_mem_cofinite] with i hi hi'
      by_cases hJ : i.1 ≤ M
      · simp only [s', hJ, ite_true]
        split_ifs with h
        · by_contra hcon
          exact hi' ⟨i.2, ⟨h.2, hcon⟩, Prod.ext h.1.symm rfl⟩
        · exact ⟨1, mem_of_mem_nhds hV, 1, Subgroup.one_mem _, by simp⟩
      · simpa only [s', hJ, ite_false] using hi
    · intro J hJ y
      have hJM : J ≠ M := fun h => hlt (h ▸ hJ)
      have : s' (J, y) = 1 := by simp [s', hJ.trans inf_le_left, hJM]
      change s' (J, y) ∈ _
      rw [this]
      exact Subgroup.one_mem _
    · intro L hL hsL hML
      have hMs : M ≤ L := hTg L hL (fun y hy => hsL ⟨(M, y), by simp [s', hy]⟩) hML
      refine hgen L hL ?_ hMs
      rintro _ ⟨i, rfl⟩
      have := L.mul_mem (hsL ⟨i, rfl⟩) (hMs (M.inv_mem (h3 i)))
      simpa using this
  subst hbot
  have hs := hs.tendsto
  refine ⟨range s \ {1}, isSuitable_of_isolate (by simp) (fun g hg => ?_) ?_⟩
  · obtain ⟨A, B, hA, hB, hgA, hB1, hAB⟩ := t2_separation hg
    have hf : (s '' (s ⁻¹' B)ᶜ \ {g}).Finite :=
      (Set.Finite.image s (hs (hB.mem_nhds hB1))).sdiff
    refine ⟨A \ (s '' (s ⁻¹' B)ᶜ \ {g}), (hA.sdiff hf.isClosed).mem_nhds
      ⟨hgA, fun h => h.2 rfl⟩, ?_⟩
    rintro _ ⟨⟨i, rfl⟩, -⟩ ⟨h1, h2⟩
    by_contra hne
    exact h2 ⟨⟨i, fun h => hAB.le_bot ⟨h1, h⟩, rfl⟩, hne⟩
  · rw [closure_diff_one, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe,
      hgen _ (Subgroup.isClosed_topologicalClosure _)
        (Subgroup.subset_closure.trans (Subgroup.le_topologicalClosure _)) bot_le]
    rfl

/-- **Theorem 2.** Let `N` be a compact normal subgroup of a Hausdorff group `G`. If `G ⧸ N` has a
suitable set, then so has `G`. If `N` and `G ⧸ N` have suitable sets that generate them, then so
has `G`. -/
theorem theorem_2 [T2Space G] (N : Subgroup G) [N.Normal] (hN : IsCompact (N : Set G)) :
    (InS (G ⧸ N) → InS G) ∧ (InSg N → InSg (G ⧸ N) → InSg G) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN
  exact extension_of_lift hN.isClosed inS_of_compact fun S₀ _ _ => exists_section_compact hN S₀

end SuitableSetExtensions
