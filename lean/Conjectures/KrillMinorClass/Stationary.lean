import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Stationary sets for Pitz's graphs

Auxiliary facts on a well-order `M` whose order type is an uncountable regular cardinal: closure
points of a function on finite sequences form a club, an injective function into finite sequences is
not regressive on a stationary set, and for a successor cardinal there are many pairwise disjoint
stationary sets of points of cofinality `ω` (Ulam's argument).
-/

universe u

open Cardinal Order Set

namespace KrillMinorClass

variable {M : Type u} [LinearOrder M] [WellFoundedLT M] [IsRegularCardinalOrder M]

theorem exists_upper (s : Set M) (hs : #s < #M) : ∃ b, ∀ a ∈ s, a < b := by
  rw [← cof_eq_cardinalMk (α := M)] at hs
  exact not_isCofinal_iff.1 fun h => (cof_le h).not_gt hs

theorem exists_above (hM : ℵ₀ < #M) (a : M) : ∃ b, a < b := by
  obtain ⟨b, hb⟩ := exists_upper {a} (by simpa using one_lt_aleph0.trans hM)
  exact ⟨b, hb a rfl⟩

theorem isClub_Ioi (hM : ℵ₀ < #M) (a : M) : IsClub (Ioi a) where
  dirSupClosed := by
    rintro t ht ⟨c, hc⟩ _ x hx
    exact lt_of_lt_of_le (ht hc) (hx.1 hc)
  isCofinal b := by
    obtain ⟨c, hc⟩ := exists_above hM (max a b)
    exact ⟨c, (le_max_left _ _).trans_lt hc, ((le_max_right _ _).trans_lt hc).le⟩

theorem cof_ne (hM : ℵ₀ < #M) : cof M ≠ ℵ₀ := by
  rw [cof_eq_cardinalMk]; exact hM.ne'

theorem exists_isLUB (hM : ℵ₀ < #M) (g : ℕ → M) : ∃ x, IsLUB (range g) x := by
  obtain ⟨b, hb⟩ := exists_upper (range g) ((countable_range g).le_aleph0.trans_lt hM)
  obtain ⟨x, hx, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := M)) (upperBounds (range g))
    ⟨b, fun a ha => (hb a ha).le⟩
  exact ⟨x, hx, fun y hy => not_lt.1 (hmin y hy)⟩

/-- The points closed under a function on finite sequences form a club. -/
theorem isClub_closed (hM : ℵ₀ < #M) (h : List M → M) :
    IsClub {d : M | ∀ l : List M, (∀ a ∈ l, a < d) → h l < d} where
  dirSupClosed := by
    rintro t ht ⟨c, hc⟩ _ x hx l hl
    have : ∃ d ∈ t, ∀ a ∈ l, a < d := by
      induction l with
      | nil => exact ⟨c, hc, by simp⟩
      | cons a l ih =>
        obtain ⟨d, hd, hd'⟩ := ih fun b hb => hl b (by simp [hb])
        obtain ⟨e, he, hae⟩ := (lt_isLUB_iff hx).1 (hl a (by simp))
        rcases le_total d e with hde | hde
        · refine ⟨e, he, fun b hb => ?_⟩
          rcases List.mem_cons.1 hb with rfl | hb
          exacts [hae, (hd' b hb).trans_le hde]
        · refine ⟨d, hd, fun b hb => ?_⟩
          rcases List.mem_cons.1 hb with rfl | hb
          exacts [hae.trans_le hde, hd' b hb]
    obtain ⟨d, hd, hd'⟩ := this
    exact (ht hd l hd').trans_le (hx.1 hd)
  isCofinal a := by
    have step : ∀ b : M, ∃ c, b < c ∧ ∀ l : List M, (∀ a ∈ l, a < b) → h l < c := by
      intro b
      have hb : #(Iio b) < #M := mk_Iio_lt b (by simp)
      have hc : #(range fun l : List (Iio b) => h (l.map (·.1))) < #M :=
        mk_range_le.trans_lt ((mk_list_le_max _).trans_lt (max_lt hM hb))
      obtain ⟨c, hc⟩ := exists_upper _ hc
      obtain ⟨d, hd⟩ := exists_above hM (max b c)
      refine ⟨d, (le_max_left _ _).trans_lt hd, fun l hl => ?_⟩
      refine (hc _ ⟨l.attach.map fun a => ⟨a.1, hl a.1 a.2⟩, ?_⟩).trans
        ((le_max_right _ _).trans_lt hd)
      simp [Function.comp_def]
    choose g hg hg' using step
    obtain ⟨x, hx⟩ := exists_isLUB hM fun n : ℕ => g^[n] a
    refine ⟨x, fun l hl => ?_, hx.1 ⟨0, rfl⟩⟩
    have hmono : StrictMono fun n : ℕ => g^[n] a := strictMono_nat_of_lt_succ fun n => by
      rw [Function.iterate_succ_apply']; exact hg _
    have : ∃ n : ℕ, ∀ a' ∈ l, a' < g^[n] a := by
      induction l with
      | nil => exact ⟨0, by simp⟩
      | cons b l ih =>
        obtain ⟨n, hn⟩ := ih fun b hb => hl b (by simp [hb])
        obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (lt_isLUB_iff hx).1 (hl b (by simp))
        refine ⟨max n m, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hm.trans_le (hmono.monotone (le_max_right _ _))
        · exact (hn c hc).trans_le (hmono.monotone (le_max_left _ _))
    obtain ⟨n, hn⟩ := this
    have h1 := hg' _ l hn
    rw [← Function.iterate_succ_apply' g] at h1
    exact h1.trans_le (hx.1 ⟨n + 1, rfl⟩)

theorem stationary_inter_club (hM : ℵ₀ < #M) {S C : Set M} (hS : IsStationary S) (hC : IsClub C) :
    IsStationary (S ∩ C) := by
  intro D hD
  rw [inter_assoc]
  exact hS (hC.inter (cof_ne hM) hD)

/-- An injective function into finite sequences is not regressive on a stationary set. -/
theorem not_injOn_regressive (hM : ℵ₀ < #M) {S : Set M} (hS : IsStationary S) (F : M → List M)
    (hF : ∀ s ∈ S, ∀ a ∈ F s, a < s) (hinj : InjOn F S) : False := by
  have : Infinite M := infinite_iff.2 hM.le
  obtain ⟨e⟩ := Cardinal.eq.1 (mk_list_eq_mk M)
  obtain ⟨a, ha⟩ := exists_isStationary_preimage_singleton (f := fun s => e (F s)) (cof_ne hM)
    (stationary_inter_club hM hS (isClub_closed hM e)) (fun x hx => hx.2 _ (hF x hx.1))
  obtain ⟨x, hx⟩ := ha.nonempty
  obtain ⟨y, hy, hxy⟩ := ha (isClub_Ioi hM x)
  have h1 : e (F x) = a := hx.2
  have h2 : e (F y) = a := hy.2
  exact (ne_of_lt hxy) (hinj hx.1.1 hy.1.1 (e.injective (h1.trans h2.symm)))

/-- `d` is the limit of a strictly increasing sequence of length `ω`. -/
def CofOmega (d : M) : Prop := ∃ f : ℕ → M, StrictMono f ∧ IsLUB (range f) d

theorem stationary_cofOmega (hM : ℵ₀ < #M) : IsStationary {d : M | CofOmega d} := by
  intro C hC
  have step : ∀ b : M, ∃ c ∈ C, b < c := fun b => by
    obtain ⟨b', hb'⟩ := exists_above hM b
    obtain ⟨c, hc, hbc⟩ := hC.isCofinal b'
    exact ⟨c, hc, hb'.trans_le hbc⟩
  choose g hgC hg using step
  have : Nonempty M := mk_ne_zero_iff.1 (aleph0_pos.trans hM).ne'
  let a : M := Classical.arbitrary M
  obtain ⟨x, hx⟩ := exists_isLUB hM fun n : ℕ => g^[n + 1] a
  refine ⟨x, ⟨_, strictMono_nat_of_lt_succ fun n => ?_, hx⟩, ?_⟩
  · rw [Function.iterate_succ_apply' g (n + 1)]; exact hg _
  · refine hC.isLUB_mem ?_ (range_nonempty _) hx
    rintro _ ⟨n, rfl⟩
    simp only [Function.iterate_succ_apply']
    exact hgC _

/-- Ulam's argument: if `#M` is the successor of `#K`, then there are `#M` pairwise disjoint
stationary sets of points of cofinality `ω`. -/
theorem exists_disjoint_stationary {K : Type u} (hK : ℵ₀ ≤ #K) (hMK : #M = succ #K) :
    ∃ S : M → Set M, (∀ x, IsStationary (S x)) ∧ (∀ x, ∀ d ∈ S x, CofOmega d) ∧
      ∀ x y, x ≠ y → Disjoint (S x) (S y) := by
  have hKM : #K < #M := hMK ▸ lt_succ _
  have hM : ℵ₀ < #M := hK.trans_lt hKM
  have he : ∀ d : M, Nonempty (Iio d ↪ K) := fun d => by
    have hb : #(Iio d) < #M := mk_Iio_lt d (by simp)
    rw [hMK, lt_succ_iff] at hb
    exact hb
  let e : ∀ d : M, Iio d ↪ K := fun d => (he d).some
  let A : M → K → Set M := fun x k => {d | CofOmega d ∧ ∃ h : x < d, e d ⟨x, h⟩ = k}
  have h1 : ∀ x, ∃ k, IsStationary (A x k) := by
    intro x
    rw [← isStationary_iUnion_iff (cof_ne hM) (by simpa [cof_eq_cardinalMk] using hKM)]
    refine (stationary_inter_club hM (stationary_cofOmega hM) (isClub_Ioi hM x)).mono ?_
    rintro d ⟨hd, hxd⟩
    exact mem_iUnion.2 ⟨e d ⟨x, hxd⟩, hd, hxd, rfl⟩
  choose k hk using h1
  obtain ⟨c, hc⟩ := infinite_pigeonhole_card_lt k hKM hM.le
  have hc' : #M ≤ #(k ⁻¹' {c}) := by
    rw [hMK]; exact succ_le_of_lt hc
  obtain ⟨j⟩ := hc'
  refine ⟨fun x => A (j x).1 c, fun x => ?_, fun x d hd => hd.1, fun x y hxy => ?_⟩
  · have h := hk (j x).1
    rw [show k (j x).1 = c from (j x).2] at h
    exact h
  · rw [Set.disjoint_left]
    rintro d ⟨-, h, h'⟩ ⟨-, g, g'⟩
    have := (e d).injective (h'.trans g'.symm)
    exact hxy (j.injective (Subtype.ext (congrArg (fun z : Iio d => z.1) this)))

end KrillMinorClass
