import Conjectures.EulerianLatticeUpperBound.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset

/-!
# Closed Eulerian complexes

The face poset of a closed Eulerian complex, with the empty face included.  Two constructions:
simplicial complexes given by their finite set of faces, and products.
-/

namespace EulerianLatticeUpperBound

open Finset

/-- The face poset (with the empty face `⊥`) of a closed Eulerian complex of dimension `D`.
A cell of dimension `i` has rank `i + 1`.  Two cells have a meet, all intervals below a cell are
Eulerian, every cell lies in a cell of dimension `D`, and for every nonempty cell `x` the sum of
`(-1)^(rank y)` over the cells `y ≥ x` is `(-1)^(D+1)`.  For even `D` the last condition says that
the sum of `(-1)^(dim y)` over these cells is `1`. -/
structure EulerianComplex (D : ℕ) where
  /-- the cells and the empty face -/
  carrier : Type
  [inf : SemilatticeInf carrier]
  [bot : OrderBot carrier]
  [fintype : Fintype carrier]
  [dec : DecidableLE carrier]
  [decEq : DecidableEq carrier]
  /-- the dimension plus one -/
  rank : carrier → ℕ
  rank_bot : rank ⊥ = 0
  rank_strictMono : StrictMono rank
  gap : ∀ x y, x < y → rank x + 1 < rank y → ∃ z, x < z ∧ z < y
  pure : ∀ x, ∃ y, x ≤ y ∧ rank y = D + 1
  lower : ∀ x y, x < y → ∑ z with x ≤ z ∧ z ≤ y, sg (rank z) = 0
  upper : ∀ x, x ≠ ⊥ → ∑ z with x ≤ z, sg (rank z) = sg (D + 1)

attribute [instance] EulerianComplex.inf EulerianComplex.bot EulerianComplex.fintype
  EulerianComplex.dec EulerianComplex.decEq

namespace EulerianComplex

variable {D : ℕ} (M : EulerianComplex D)

/-- The number of `i`-dimensional cells. -/
def f (i : ℕ) : ℕ := #{x : M.carrier | M.rank x = i + 1}

/-- The Euler characteristic, the sum of `(-1)^(dim x)` over the nonempty cells. -/
def chi : ℤ := ∑ i ∈ range (D + 1), (-1) ^ i * (M.f i : ℤ)

lemma rank_le (x : M.carrier) : M.rank x ≤ D + 1 := by
  obtain ⟨y, h, hy⟩ := M.pure x
  exact hy ▸ M.rank_strictMono.monotone h

lemma rank_eq_zero {x : M.carrier} : M.rank x = 0 ↔ x = ⊥ := by
  refine ⟨fun h => ?_, fun h => h ▸ M.rank_bot⟩
  by_contra hx
  have := M.rank_strictMono (bot_lt_iff_ne_bot.2 hx)
  omega

lemma rank_pos {x : M.carrier} (h : x ≠ ⊥) : 0 < M.rank x :=
  Nat.pos_of_ne_zero fun h' => h (M.rank_eq_zero.1 h')

lemma eq_of_le_of_rank {x y : M.carrier} (h : x ≤ y) (hr : M.rank y ≤ M.rank x) : x = y := by
  rcases h.eq_or_lt with h | h
  · exact h
  · exact absurd (M.rank_strictMono h) (by omega)

lemma sum_nonbot : ∑ x with x ≠ ⊥, sg (M.rank x) = -M.chi := by
  have h : ∀ x ∈ univ.filter (fun x : M.carrier => x ≠ ⊥), M.rank x - 1 ∈ range (D + 1) := by
    intro x _
    have := M.rank_le x
    simp only [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to h, chi, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : (univ.filter fun x : M.carrier => x ≠ ⊥).filter (fun x => M.rank x - 1 = i) =
      univ.filter fun x => M.rank x = i + 1 := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have := M.rank_pos h1; omega
    · intro h1
      exact ⟨fun h => by rw [h, M.rank_bot] at h1; omega, by omega⟩
  rw [e, sum_congr rfl (g := fun _ => sg (i + 1)), sum_const, f, nsmul_eq_mul, sg_succ, sg]
  · ring
  · intro x hx; rw [(mem_filter.1 hx).2]

lemma sum_below {y : M.carrier} (hy : y ≠ ⊥) :
    ∑ x with x ≠ ⊥ ∧ x ≤ y, sg (M.rank x) = -1 := by
  have h := M.lower ⊥ y (bot_lt_iff_ne_bot.2 hy)
  have e : (univ.filter fun z => ⊥ ≤ z ∧ z ≤ y) =
      insert ⊥ (univ.filter fun z => z ≠ ⊥ ∧ z ≤ y) := by
    ext z
    by_cases hz : z = ⊥ <;> simp [hz]
  rw [e, sum_insert (by simp), M.rank_bot] at h
  simp only [sg, pow_zero] at h ⊢
  linarith

end EulerianComplex

/-! ### Simplicial complexes -/

lemma sum_boolean {V : Type*} [DecidableEq V] {S U : Finset V} (h : S ⊂ U) :
    ∑ T ∈ U.powerset with S ⊆ T, sg #T = 0 := by
  have h1 : ∑ T ∈ U.powerset with S ⊆ T, sg #T = ∑ R ∈ (U \ S).powerset, sg #S * sg #R := by
    refine sum_nbij' (fun T => T \ S) (fun R => S ∪ R) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT ⊢
      exact sdiff_subset_sdiff hT.1 le_rfl
    · intro R hR
      simp only [mem_filter, mem_powerset] at hR ⊢
      exact ⟨union_subset h.1 (hR.trans sdiff_subset), subset_union_left⟩
    · intro T hT
      exact union_sdiff_of_subset (mem_filter.1 hT).2
    · intro R hR
      have : Disjoint S R := by
        rw [disjoint_left]; intro a ha hb
        exact (mem_sdiff.1 (mem_powerset.1 hR hb)).2 ha
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint this.symm]
    · intro T hT
      rw [← sg_add, add_comm, card_sdiff_add_card_eq_card (mem_filter.1 hT).2]
  rw [h1, ← mul_sum]
  have h2 : (U \ S).Nonempty := sdiff_nonempty.2 h.2
  have h3 := sum_powerset_neg_one_pow_card_of_nonempty h2
  simp only [sg] at h3 ⊢
  rw [h3, mul_zero]

/-- A finite set `Δ` of finite sets that is a simplicial complex, pure of dimension `D`, in which
all sums over the faces above a nonempty face have the required value. -/
structure SimplicialData (V : Type) [DecidableEq V] (D : ℕ) (Δ : Finset (Finset V)) : Prop where
  down : ∀ S ∈ Δ, ∀ T ⊆ S, T ∈ Δ
  empty : ∅ ∈ Δ
  pure : ∀ S ∈ Δ, ∃ T ∈ Δ, S ⊆ T ∧ #T = D + 1
  upper : ∀ S ∈ Δ, S ≠ ∅ → ∑ T ∈ Δ with S ⊆ T, sg #T = sg (D + 1)

lemma sum_subtype_filter {V : Type} [DecidableEq V] (Δ : Finset (Finset V))
    (p : Finset V → Prop) [DecidablePred p] (g : Finset V → ℤ) :
    ∑ z : {S // S ∈ Δ} with p z.1, g z.1 = ∑ S ∈ Δ with p S, g S := by
  rw [sum_filter, sum_filter, ← sum_coe_sort Δ]

/-- The complex of a finite set of faces. -/
@[reducible] def EulerianComplex.ofFaces {V : Type} [DecidableEq V] {D : ℕ} {Δ : Finset (Finset V)}
    (h : SimplicialData V D Δ) : EulerianComplex D where
  carrier := {S : Finset V // S ∈ Δ}
  inf := Subtype.semilatticeInf fun x _ hx _ => h.down x hx _ inter_subset_left
  bot := { bot := ⟨∅, h.empty⟩, bot_le := fun x => empty_subset x.1 }
  fintype := inferInstance
  dec := fun x y => inferInstanceAs (Decidable (x.1 ⊆ y.1))
  rank := fun S => #S.1
  rank_bot := card_empty
  rank_strictMono := fun x y hxy => card_lt_card hxy
  gap := by
    intro x y hxy hr
    have hxy' : x.1 ⊂ y.1 := hxy
    obtain ⟨T, h1, h2, h3⟩ := exists_subsuperset_card_eq hxy'.1 (Nat.le_succ _) hr.le
    refine ⟨⟨T, h.down _ y.2 _ h2⟩, ?_, ?_⟩
    · exact (Finset.ssubset_iff_subset_ne.2 ⟨h1, by rintro h4; rw [h4] at h3; omega⟩ : x.1 ⊂ T)
    · exact (Finset.ssubset_iff_subset_ne.2 ⟨h2, by rintro h4; rw [h4] at h3; omega⟩ : T ⊂ y.1)
  pure := by
    intro x
    obtain ⟨T, h1, h2, h3⟩ := h.pure x.1 x.2
    exact ⟨⟨T, h1⟩, h2, h3⟩
  lower := by
    intro x y hxy
    refine (sum_subtype_filter Δ (fun z => x.1 ⊆ z ∧ z ⊆ y.1) (fun z => sg #z)).trans ?_
    rw [← sum_boolean (S := x.1) (U := y.1) hxy]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h1 => ⟨h1.2.2, h1.2.1⟩, fun h1 => ⟨h.down _ y.2 _ h1.1, h1.2, h1.1⟩⟩
  upper := by
    intro x hx
    refine (sum_subtype_filter Δ (fun z => x.1 ⊆ z) (fun z => sg #z)).trans ?_
    exact h.upper x.1 x.2 fun h1 => hx (Subtype.ext h1)

lemma EulerianComplex.ofFaces_f {V : Type} [DecidableEq V] {D : ℕ} {Δ : Finset (Finset V)}
    (h : SimplicialData V D Δ) (i : ℕ) :
    (EulerianComplex.ofFaces h).f i = #{S ∈ Δ | #S = i + 1} := by
  have := sum_subtype_filter Δ (fun z => #z = i + 1) (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

/-! ### Products -/

section Product

variable {D E : ℕ} (M : EulerianComplex D) (N : EulerianComplex E)

/-- The cells of the product of two complexes: pairs of nonempty cells, and the empty face,
represented by the pair of empty faces. -/
abbrev ProdCell : Type := {p : M.carrier × N.carrier // p.1 = ⊥ ↔ p.2 = ⊥}

/-- Replace a pair with an empty component by the empty face. -/
def normCell (p : M.carrier × N.carrier) : ProdCell M N :=
  if h : p.1 = ⊥ ∨ p.2 = ⊥ then ⟨(⊥, ⊥), by simp⟩ else ⟨p, by tauto⟩

lemma normCell_le (p : M.carrier × N.carrier) : (normCell M N p).1 ≤ p := by
  unfold normCell
  split_ifs
  · exact ⟨bot_le, bot_le⟩
  · exact le_rfl

lemma le_normCell (p : M.carrier × N.carrier) (z : ProdCell M N) (h : z.1 ≤ p) :
    z ≤ normCell M N p := by
  unfold normCell
  split_ifs with h1
  · have : z.1 = (⊥, ⊥) := by
      rcases h1 with h1 | h1
      · have a : z.1.1 = ⊥ := le_bot_iff.1 (h.1.trans h1.le)
        exact Prod.ext a (z.2.1 a)
      · have a : z.1.2 = ⊥ := le_bot_iff.1 (h.2.trans h1.le)
        exact Prod.ext (z.2.2 a) a
    exact this.le
  · exact h

instance prodInf : SemilatticeInf (ProdCell M N) :=
  { (inferInstance : PartialOrder (ProdCell M N)) with
    inf := fun x y => normCell M N (x.1 ⊓ y.1)
    inf_le_left := fun _ _ => (normCell_le M N _).trans inf_le_left
    inf_le_right := fun _ _ => (normCell_le M N _).trans inf_le_right
    le_inf := fun _ _ _ h1 h2 => le_normCell M N _ _ (le_inf h1 h2) }

instance prodBot : OrderBot (ProdCell M N) where
  bot := ⟨(⊥, ⊥), by simp⟩
  bot_le := fun _ => ⟨bot_le, bot_le⟩

/-- Rank of a product cell: dimensions add. -/
def prodRank (p : ProdCell M N) : ℕ := M.rank p.1.1 + N.rank p.1.2 - 1

variable {M N}

lemma prodCell_ne_bot {p : ProdCell M N} (h : p ≠ ⊥) : p.1.1 ≠ ⊥ ∧ p.1.2 ≠ ⊥ := by
  by_contra hh
  have h1 : p.1.1 = ⊥ := by have := p.2; tauto
  exact h (Subtype.ext (Prod.ext h1 (p.2.1 h1)))

lemma sg_prodRank {a : M.carrier} (ha : a ≠ ⊥) (b : N.carrier) :
    sg (M.rank a + N.rank b - 1) = -(sg (M.rank a) * sg (N.rank b)) := by
  have := M.rank_pos ha
  rw [← sg_add]
  obtain ⟨n, hn⟩ : ∃ n, M.rank a + N.rank b = n + 1 := ⟨M.rank a + N.rank b - 1, by omega⟩
  rw [hn, sg_succ]; simp

/-- Sums over sets of nonempty product cells factor. -/
lemma sum_prod (p : M.carrier → Prop) (q : N.carrier → Prop) (r : ProdCell M N → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hp : ∀ a, p a → a ≠ ⊥) (hq : ∀ b, q b → b ≠ ⊥)
    (hr : ∀ z, r z ↔ p z.1.1 ∧ q z.1.2) :
    ∑ z with r z, sg (prodRank M N z) =
      -((∑ a with p a, sg (M.rank a)) * ∑ b with q b, sg (N.rank b)) := by
  rw [sum_mul_sum, ← sum_product', ← sum_neg_distrib]
  refine sum_bij' (fun z _ => z.1)
    (fun x hx => ⟨x, by
      simp only [mem_product, mem_filter, mem_univ, true_and] at hx
      have := hp _ hx.1; have := hq _ hx.2; tauto⟩) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simpa [hr] using hz
  · intro x hx
    simpa [hr] using hx
  · intros; rfl
  · intros; rfl
  · intro z hz
    exact sg_prodRank (hp _ ((hr z).1 (mem_filter.1 hz).2).1) _

lemma prodRank_strictMono : StrictMono (prodRank M N) := by
  intro x y h
  have hy : y ≠ ⊥ := (bot_le.trans_lt h).ne'
  obtain ⟨h1, h2⟩ := prodCell_ne_bot hy
  have r1 := M.rank_pos h1
  have r2 := N.rank_pos h2
  have hle : x.1 ≤ y.1 := h.le
  have m1 := M.rank_strictMono.monotone hle.1
  have m2 := N.rank_strictMono.monotone hle.2
  by_cases hx : x = ⊥
  · subst hx
    have : prodRank M N ⊥ = 0 := by
      change M.rank ⊥ + N.rank ⊥ - 1 = 0
      rw [M.rank_bot, N.rank_bot]
    rw [this]; unfold prodRank; omega
  · obtain ⟨h3, h4⟩ := prodCell_ne_bot hx
    have r3 := M.rank_pos h3
    unfold prodRank
    by_contra hh
    apply h.ne
    exact Subtype.ext (Prod.ext (M.eq_of_le_of_rank hle.1 (by omega))
      (N.eq_of_le_of_rank hle.2 (by omega)))

variable (M N)

/-- The product complex. -/
@[reducible] def EulerianComplex.prod : EulerianComplex (D + E) where
  carrier := ProdCell M N
  dec := fun x y => inferInstanceAs (Decidable (x.1 ≤ y.1))
  rank := prodRank M N
  rank_bot := by
    change M.rank ⊥ + N.rank ⊥ - 1 = 0
    rw [M.rank_bot, N.rank_bot]
  rank_strictMono := prodRank_strictMono
  gap := by
    intro x y h hr
    have hy : y ≠ ⊥ := (bot_le.trans_lt h).ne'
    obtain ⟨h1, h2⟩ := prodCell_ne_bot hy
    have r1 := M.rank_pos h1
    have r2 := N.rank_pos h2
    have hle : x.1 ≤ y.1 := h.le
    by_cases hx : x = ⊥
    · subst hx
      have h0 : prodRank M N ⊥ = 0 := by
        change M.rank ⊥ + N.rank ⊥ - 1 = 0
        rw [M.rank_bot, N.rank_bot]
      rw [h0] at hr
      unfold prodRank at hr
      by_cases h3 : 1 < M.rank y.1.1
      · obtain ⟨z, z1, z2⟩ := M.gap ⊥ y.1.1 (bot_lt_iff_ne_bot.2 h1) (by rw [M.rank_bot]; omega)
        refine ⟨⟨(z, y.1.2), by simp [h2, z1.ne']⟩, bot_lt_iff_ne_bot.2 fun h4 => ?_, ?_⟩
        · exact h2 (congrArg (fun p => p.1.2) h4)
        · exact lt_of_le_of_ne (⟨z2.le, le_rfl⟩ : (z, y.1.2) ≤ y.1)
            fun h4 => z2.ne (congrArg (fun p => p.1.1) h4)
      · obtain ⟨z, z1, z2⟩ := N.gap ⊥ y.1.2 (bot_lt_iff_ne_bot.2 h2) (by rw [N.rank_bot]; omega)
        refine ⟨⟨(y.1.1, z), by simp [h1, z1.ne']⟩, bot_lt_iff_ne_bot.2 fun h4 => ?_, ?_⟩
        · exact h1 (congrArg (fun p => p.1.1) h4)
        · exact lt_of_le_of_ne (⟨le_rfl, z2.le⟩ : (y.1.1, z) ≤ y.1)
            fun h4 => z2.ne (congrArg (fun p => p.1.2) h4)
    · obtain ⟨h3, h4⟩ := prodCell_ne_bot hx
      have r3 := M.rank_pos h3
      have r4 := N.rank_pos h4
      unfold prodRank at hr
      by_cases h5 : x.1.1 = y.1.1
      · have h6 : x.1.2 < y.1.2 :=
          lt_of_le_of_ne hle.2 fun h7 => h.ne (Subtype.ext (Prod.ext h5 h7))
        obtain ⟨z, z1, z2⟩ := N.gap _ _ h6 (by rw [h5] at hr; omega)
        refine ⟨⟨(y.1.1, z), by simp [h1, (bot_le.trans_lt z1).ne']⟩, ?_, ?_⟩
        · exact lt_of_le_of_ne (⟨hle.1, z1.le⟩ : x.1 ≤ (y.1.1, z))
            fun h4 => z1.ne (congrArg (fun p => p.1.2) h4)
        · exact lt_of_le_of_ne (⟨le_rfl, z2.le⟩ : (y.1.1, z) ≤ y.1)
            fun h4 => z2.ne (congrArg (fun p => p.1.2) h4)
      · by_cases h6 : x.1.2 = y.1.2
        · obtain ⟨z, z1, z2⟩ := M.gap _ _ (lt_of_le_of_ne hle.1 h5) (by rw [h6] at hr; omega)
          refine ⟨⟨(z, y.1.2), by simp [h2, (bot_le.trans_lt z1).ne']⟩, ?_, ?_⟩
          · exact lt_of_le_of_ne (⟨z1.le, hle.2⟩ : x.1 ≤ (z, y.1.2))
              fun h4 => z1.ne (congrArg (fun p => p.1.1) h4)
          · exact lt_of_le_of_ne (⟨z2.le, le_rfl⟩ : (z, y.1.2) ≤ y.1)
              fun h4 => z2.ne (congrArg (fun p => p.1.1) h4)
        · refine ⟨⟨(x.1.1, y.1.2), by simp [h3, h2]⟩, ?_, ?_⟩
          · exact lt_of_le_of_ne (⟨le_rfl, hle.2⟩ : x.1 ≤ (x.1.1, y.1.2))
              fun h4 => h6 (congrArg (fun p => p.1.2) h4)
          · exact lt_of_le_of_ne (⟨hle.1, le_rfl⟩ : (x.1.1, y.1.2) ≤ y.1)
              fun h4 => h5 (congrArg (fun p => p.1.1) h4)
  pure := by
    intro x
    obtain ⟨a, a1, a2⟩ := M.pure x.1.1
    obtain ⟨b, b1, b2⟩ := N.pure x.1.2
    have ha : a ≠ ⊥ := fun h => by rw [h, M.rank_bot] at a2; omega
    have hb : b ≠ ⊥ := fun h => by rw [h, N.rank_bot] at b2; omega
    refine ⟨⟨(a, b), by simp [ha, hb]⟩, ⟨a1, b1⟩, ?_⟩
    simp only [prodRank, a2, b2]; omega
  lower := by
    intro x y h
    have hy : y ≠ ⊥ := (bot_le.trans_lt h).ne'
    obtain ⟨h1, h2⟩ := prodCell_ne_bot hy
    have hle : x.1 ≤ y.1 := h.le
    by_cases hx : x = ⊥
    · subst hx
      have e : (univ.filter fun z : ProdCell M N => ⊥ ≤ z ∧ z ≤ y) =
          insert ⊥ (univ.filter fun z => z ≠ ⊥ ∧ z ≤ y) := by
        ext z
        by_cases hz : z = ⊥ <;> simp [hz]
      have h0 : prodRank M N ⊥ = 0 := by
        change M.rank ⊥ + N.rank ⊥ - 1 = 0
        rw [M.rank_bot, N.rank_bot]
      rw [e, sum_insert (by simp), sum_prod (fun a => a ≠ ⊥ ∧ a ≤ y.1.1)
        (fun b => b ≠ ⊥ ∧ b ≤ y.1.2) _ (fun a h => h.1) (fun b h => h.1),
        M.sum_below h1, N.sum_below h2, h0]
      · simp [sg]
      · intro z
        constructor
        · rintro ⟨h3, h4⟩
          have := prodCell_ne_bot h3
          exact ⟨⟨this.1, h4.1⟩, this.2, h4.2⟩
        · rintro ⟨⟨h3, h4⟩, h5, h6⟩
          exact ⟨fun h7 => h3 (congrArg (fun p => p.1.1) h7), h4, h6⟩
    · obtain ⟨h3, h4⟩ := prodCell_ne_bot hx
      rw [sum_prod (fun a => x.1.1 ≤ a ∧ a ≤ y.1.1) (fun b => x.1.2 ≤ b ∧ b ≤ y.1.2) _
        (fun a h h5 => h3 (le_bot_iff.1 (h5 ▸ h.1))) (fun a h h5 => h4 (le_bot_iff.1 (h5 ▸ h.1)))]
      · rcases hle.1.eq_or_lt with h5 | h5
        · have h6 : x.1.2 < y.1.2 :=
            lt_of_le_of_ne hle.2 fun h7 => h.ne (Subtype.ext (Prod.ext h5 h7))
          rw [N.lower _ _ h6]; simp
        · rw [M.lower _ _ h5]; simp
      · intro z
        exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
  upper := by
    intro x hx
    obtain ⟨h3, h4⟩ := prodCell_ne_bot hx
    rw [sum_prod (fun a => x.1.1 ≤ a) (fun b => x.1.2 ≤ b) (fun z => x ≤ z)
        (fun a h h5 => h3 (le_bot_iff.1 (h5 ▸ h))) (fun a h h5 => h4 (le_bot_iff.1 (h5 ▸ h)))
        (fun z => Iff.rfl), M.upper _ h3, N.upper _ h4, ← sg_add,
      show D + 1 + (E + 1) = D + E + 1 + 1 by ring, sg_succ (D + E + 1), neg_neg]

/-- Cells of a product: the numbers multiply and dimensions add. -/
lemma EulerianComplex.prod_f (i : ℕ) :
    (M.prod N).f i = ∑ p ∈ antidiagonal i, M.f p.1 * N.f p.2 := by
  classical
  have h : ∀ z ∈ (univ.filter fun z : ProdCell M N => prodRank M N z = i + 1),
      (M.rank z.1.1 - 1, N.rank z.1.2 - 1) ∈ antidiagonal i := by
    intro z hz
    have hz' := (mem_filter.1 hz).2
    have : z ≠ ⊥ := by
      rintro rfl
      have : prodRank M N ⊥ = 0 := (M.prod N).rank_bot
      omega
    obtain ⟨h1, h2⟩ := prodCell_ne_bot this
    have r1 := M.rank_pos h1
    have r2 := N.rank_pos h2
    unfold prodRank at hz'
    rw [mem_antidiagonal]; simp only; omega
  change #(univ.filter fun z : ProdCell M N => prodRank M N z = i + 1) = _
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [EulerianComplex.f, EulerianComplex.f, ← card_product]
  refine card_bij' (fun z _ => z.1) (fun x hx => ⟨x, by
      simp only [mem_product, mem_filter, mem_univ, true_and] at hx
      have h1 : x.1 ≠ ⊥ := fun h => by rw [h, M.rank_bot] at hx; omega
      have h2 : x.2 ≠ ⊥ := fun h => by rw [h, N.rank_bot] at hx; omega
      tauto⟩) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨hz, hz'⟩ := hz
    have : z ≠ ⊥ := by
      rintro rfl
      have : prodRank M N ⊥ = 0 := (M.prod N).rank_bot
      omega
    obtain ⟨h1, h2⟩ := prodCell_ne_bot this
    have r1 := M.rank_pos h1
    have r2 := N.rank_pos h2
    have e1 := congrArg Prod.fst hz'
    have e2 := congrArg Prod.snd hz'
    simp only at e1 e2
    simp only [mem_product, mem_filter, mem_univ, true_and]
    omega
  · intro x hx
    simp only [mem_product, mem_filter, mem_univ, true_and] at hx ⊢
    unfold prodRank
    refine ⟨by simp only; omega, Prod.ext ?_ ?_⟩ <;> simp only <;> omega
  · intros; rfl
  · intros; rfl

end Product

end EulerianLatticeUpperBound
