import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# At most 22 edges

A graph with all degrees at most five and no five pairwise disjoint edges has at most 22 edges.
Matchings are treated as involutions along edges.  If every vertex is missed by a maximum
matching, then two vertices missed by a common maximum matching lie in different classes of an
equivalence relation containing adjacency.
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {α : Type*} {G : SimpleGraph α} {μ ν : α → α}

/-- An involution that moves vertices only along edges: a matching. -/
def IsPairing (G : SimpleGraph α) (μ : α → α) : Prop :=
  (∀ x, μ (μ x) = x) ∧ ∀ x, μ x ≠ x → G.Adj x (μ x)

section
variable [Fintype α] [DecidableEq α]

/-- The number of matched vertices. -/
def moved (μ : α → α) : ℕ := #{x | μ x ≠ x}

lemma IsPairing.even_moved (h : IsPairing G μ) : Even (moved μ) := by
  have h1 : ∑ x ∈ ({x | μ x ≠ x} : Finset α), (1 : ZMod 2) = 0 :=
    sum_involution (fun x _ => μ x) (fun _ _ => by decide) (fun x hx _ => (mem_filter.1 hx).2)
      (fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        rw [h.1]; exact hx.symm) (fun x _ => h.1 x)
  rw [sum_const, nsmul_eq_mul, mul_one] at h1
  exact (ZMod.natCast_eq_zero_iff_even).1 h1

/-- Exchanging two matchings on a set closed under both. -/
lemma IsPairing.swap (h : IsPairing G μ) (h' : IsPairing G ν) (P : Finset α)
    (hP : ∀ x ∈ P, μ x ∈ P ∧ ν x ∈ P) :
    IsPairing G (fun x => if x ∈ P then ν x else μ x) ∧
      moved (fun x => if x ∈ P then ν x else μ x) + moved (fun x => if x ∈ P then μ x else ν x) =
        moved μ + moved ν := by
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, ?_⟩
  · by_cases hx : x ∈ P
    · simp [hx, (hP x hx).2, h'.1]
    · have : μ x ∉ P := fun hm => hx (by simpa [h.1] using (hP _ hm).1)
      simp [hx, this, h.1]
  · by_cases hx : x ∈ P
    · simpa [hx] using h'.2 x
    · simpa [hx] using h.2 x
  · simp only [moved, card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ P
    · simp only [hx, ite_true]; omega
    · simp only [hx, ite_false]

/-- No matching with `m` matched vertices misses two different vertices `u` and `v`. -/
def Tied (G : SimpleGraph α) (m : ℕ) (u v : α) : Prop :=
  ∀ μ, IsPairing G μ → moved μ = m → μ u = u → μ v = v → u = v

lemma Tied.trans {m : ℕ} (hmax : ∀ μ, IsPairing G μ → moved μ ≤ m)
    (hall : ∀ x, ∃ μ, IsPairing G μ ∧ moved μ = m ∧ μ x = x) {u t v : α}
    (h1 : Tied G m u t) (h2 : Tied G m t v) : Tied G m u v := by
  classical
  intro μ hμ hm hu hv
  by_contra huv
  obtain ⟨ν, hν, hνm, ht⟩ := hall t
  -- the alternating path from `t`, stopped at `u` or `v`
  let a : ℕ → α := fun n =>
    Nat.rec (motive := fun _ => α) t (fun n x => if Even n then μ x else ν x) n
  have a0 : a 0 = t := rfl
  have ae : ∀ n, Even n → a (n + 1) = μ (a n) := fun n h => ite_eq_left h
  have ao : ∀ n, ¬ Even n → a (n + 1) = ν (a n) := fun n h => ite_eq_right h
  let Q : ℕ → Prop := fun j => ∀ i < j, a i ≠ u ∧ a i ≠ v
  have Qs : ∀ j, Q (j + 1) → Q j := fun j h i hi => h i (by omega)
  have Qn : ∀ j, Q j → a j ≠ u → a j ≠ v → Q (j + 1) := by
    intro j h h3 h4 i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h5 | rfl
    exacts [h i h5, ⟨h3, h4⟩]
  let P : Finset α := univ.filter fun x : α => ∃ j : ℕ, Q j ∧ a j = x
  have mP : ∀ {j}, Q j → a j ∈ P := fun {j} h =>
    mem_filter.2 ⟨mem_univ (a j), j, h, rfl⟩
  have hP : ∀ x ∈ P, μ x ∈ P ∧ ν x ∈ P := by
    intro x hx
    obtain ⟨-, j, hj, rfl⟩ := mem_filter.1 hx
    by_cases he : Even j
    · constructor
      · by_cases hju : a j = u
        · rw [hju, hu, ← hju]; exact mP hj
        by_cases hjv : a j = v
        · rw [hjv, hv, ← hjv]; exact mP hj
        rw [← ae j he]; exact mP (Qn j hj hju hjv)
      · cases j with
        | zero => rw [a0, ht, ← a0]; exact mP hj
        | succ j =>
          rw [ao j (by simpa [Nat.even_add_one] using he), hν.1]; exact mP (Qs j hj)
    · cases j with
      | zero => exact absurd Even.zero he
      | succ j =>
        have hje : Even j := by simpa [Nat.even_add_one] using he
        have h3 := hj j (by omega)
        constructor
        · rw [ae j hje, hμ.1]; exact mP (Qs j hj)
        · rw [← ao (j + 1) he]
          refine mP (Qn _ hj (fun h => h3.1 ?_) fun h => h3.2 ?_)
          · rw [ae j hje] at h; rw [← hμ.1 (a j), h, hu]
          · rw [ae j hje] at h; rw [← hμ.1 (a j), h, hv]
  have htP : t ∈ P := mP (j := 0) fun i hi => absurd hi (Nat.not_lt_zero i)
  have hnot : u ∉ P ∨ v ∉ P := by
    by_contra! hcon
    obtain ⟨-, i, hi, hi'⟩ := mem_filter.1 hcon.1
    obtain ⟨-, j, hj, hj'⟩ := mem_filter.1 hcon.2
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hj i h).1 hi'
    · exact huv (hi'.symm.trans hj')
    · exact (hi j h).2 hj'
  obtain ⟨h3, h4⟩ := hμ.swap hν P hP
  have h5 := hmax _ (hν.swap hμ P fun x hx => (hP x hx).symm).1
  have h6 := hmax _ h3
  have h7 : moved (fun x => if x ∈ P then ν x else μ x) = m := by omega
  have h8 : (fun x => if x ∈ P then ν x else μ x) t = t := by simp [htP, ht]
  rcases hnot with h | h
  · exact h (h1 _ h3 h7 (by simp [h, hu]) h8 ▸ htP)
  · exact h (h2 _ h3 h7 h8 (by simp [h, hv]) ▸ htP)

/-- Adjacent vertices are tied. -/
lemma Tied.of_adj {m : ℕ} (hmax : ∀ μ, IsPairing G μ → moved μ ≤ m) {u v : α} (h : G.Adj u v) :
    Tied G m u v := by
  intro μ hμ hm hu hv
  exfalso
  have hne := h.ne
  let σ : α → α := fun x => if x = u then v else if x = v then u else μ x
  have hμu : ∀ x, x ≠ u → μ x ≠ u := fun x hx h => hx (by rw [← hμ.1 x, h, hu])
  have hμv : ∀ x, x ≠ v → μ x ≠ v := fun x hx h => hx (by rw [← hμ.1 x, h, hv])
  have hσ : IsPairing G σ := by
    constructor
    · intro x
      by_cases h1 : x = u
      · simp [σ, h1, hne.symm]
      by_cases h2 : x = v
      · simp [σ, h2, hne.symm]
      simp [σ, h1, h2, hμu x h1, hμv x h2, hμ.1]
    · intro x
      by_cases h1 : x = u
      · subst h1; simpa [σ] using fun _ => h
      by_cases h2 : x = v
      · subst h2; simpa [σ, h1] using fun _ => h.symm
      simpa [σ, h1, h2] using hμ.2 x
  have h1 : moved μ < moved σ := by
    refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
    · have hx' := (mem_filter.1 hx).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h1 : x ≠ u := fun h => hx' (h ▸ hu)
      have h2 : x ≠ v := fun h => hx' (h ▸ hv)
      simpa [σ, h1, h2] using hx'
    · exact (mem_filter.1 (hs (mem_filter.2 ⟨mem_univ u, by simpa [σ] using hne.symm⟩))).2 hu
  have := hmax σ hσ
  omega

/-- The case in which every vertex is missed by a maximum matching. -/
lemma degree_sum_of_missed [DecidableRel G.Adj] {m : ℕ} (hm : m ≤ 8)
    (hdeg : ∀ x, G.degree x ≤ 5) (hmax : ∀ μ, IsPairing G μ → moved μ ≤ m)
    (hall : ∀ x, ∃ μ, IsPairing G μ ∧ moved μ = m ∧ μ x = x) :
    ∑ x, G.degree x ≤ 5 * m + 5 := by
  classical
  rcases isEmpty_or_nonempty α with h | ⟨⟨x₀⟩⟩
  · simp
  obtain ⟨μ, hμ, hμm, -⟩ := hall x₀
  let s : Setoid α := ⟨Tied G m, fun x _ _ _ _ _ => rfl,
    fun h μ h1 h2 h3 h4 => (h μ h1 h2 h4 h3).symm, fun h1 h2 => h1.trans hmax hall h2⟩
  let C : Quotient s → Finset α := fun q => {x | ⟦x⟧ = q}
  have hC : ∀ {q x}, x ∈ C q ↔ (⟦x⟧ : Quotient s) = q := by simp [C]
  have hfib : ∀ f : α → ℕ, ∑ x, f x = ∑ q, ∑ x ∈ C q, f x := fun f =>
    (sum_fiberwise univ (fun x => (⟦x⟧ : Quotient s)) f).symm
  have hpos : ∀ q, 1 ≤ #(C q) := fun q => by
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    exact card_pos.2 ⟨x, hC.2 hx⟩
  have h1 : ∑ q, (#(C q) - 1) ≤ m := by
    rw [← hμm, moved, card_filter, hfib]
    refine sum_le_sum fun q _ => ?_
    rw [← card_filter]
    have h2 : #{x ∈ C q | ¬ μ x ≠ x} ≤ 1 := card_le_one.2 fun x hx y hy => by
      simp only [mem_filter, not_not] at hx hy
      have h3 : (⟦x⟧ : Quotient s) = ⟦y⟧ := (hC.1 hx.1).trans (hC.1 hy.1).symm
      exact (Quotient.exact h3 : Tied G m x y) μ hμ hμm hx.2 hy.2
    have := card_filter_add_card_filter_not (s := C q) (fun x => μ x ≠ x)
    omega
  have h2 : ∀ x, G.degree x ≤ #(C ⟦x⟧) - 1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_erase_of_mem (hC.2 rfl : x ∈ C ⟦x⟧)]
    refine card_le_card fun y hy => ?_
    have h := (G.mem_neighborFinset _ _).1 hy
    exact mem_erase.2 ⟨h.ne', hC.2 (Quotient.sound (Tied.of_adj hmax h.symm))⟩
  let big : Finset (Quotient s) := {q | 6 ≤ #(C q)}
  have hbig : #big ≤ 1 := by
    have h3 : ∑ q ∈ big, 5 ≤ ∑ q, (#(C q) - 1) :=
      (sum_le_sum fun q hq => by have := (mem_filter.1 hq).2; omega).trans
        (sum_le_sum_of_subset (subset_univ _))
    rw [sum_const, smul_eq_mul] at h3
    omega
  have h3 : ∀ q, ∑ x ∈ C q, G.degree x ≤ 5 * (#(C q) - 1) + if q ∈ big then 5 else 0 := by
    intro q
    have h4 : ∑ x ∈ C q, G.degree x ≤ #(C q) * min 5 (#(C q) - 1) := by
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => le_min (hdeg x) ?_
      have := h2 x
      rwa [hC.1 hx] at this
    refine h4.trans ?_
    have h5 := hpos q
    simp only [big, mem_filter, mem_univ, true_and]
    split_ifs with h6
    · rw [min_eq_left (by omega)]; omega
    · push Not at h6
      interval_cases #(C q) <;> simp
  rw [hfib]
  refine (sum_le_sum fun q _ => h3 q).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
  omega

lemma degree_sum_le (k : ℕ) (hk : k ≤ 4) : ∀ (G : SimpleGraph α) [DecidableRel G.Adj],
    (∀ x, G.degree x ≤ 5) → (∀ μ, IsPairing G μ → moved μ ≤ 2 * k) →
    ∑ x, G.degree x ≤ 10 * k + 5 := by
  classical
  induction k with
  | zero =>
    intro G _ hdeg hmax
    exact degree_sum_of_missed (by norm_num) hdeg hmax fun x =>
      ⟨id, ⟨fun _ => rfl, fun _ h => absurd rfl h⟩, by simp [moved], rfl⟩
  | succ k ih =>
    intro G _ hdeg hmax
    by_cases hall : ∀ x, ∃ μ, IsPairing G μ ∧ moved μ = 2 * (k + 1) ∧ μ x = x
    · have := degree_sum_of_missed (by omega) hdeg hmax hall
      omega
    push Not at hall
    obtain ⟨t, ht⟩ := hall
    -- delete the edges at a vertex met by all maximum matchings
    let G' : SimpleGraph α :=
      { Adj := fun x y => G.Adj x y ∧ x ≠ t ∧ y ≠ t
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => G.irrefl h.1⟩ }
    have h1 : ∀ μ, IsPairing G' μ → moved μ ≤ 2 * k := by
      intro μ hμ
      have h2 : IsPairing G μ := ⟨hμ.1, fun x hx => (hμ.2 x hx).1⟩
      have h3 : μ t = t := by
        by_contra h; exact (hμ.2 t h).2.1 rfl
      have h4 := ht μ h2
      have h5 := hmax μ h2
      obtain ⟨c, hc⟩ := h2.even_moved
      have : moved μ ≠ 2 * (k + 1) := fun h => h4 h h3
      omega
    have h2 : ∀ x, G'.degree x ≤ G.degree x := fun x =>
      card_le_card fun y hy => by
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy.1
    have h3 := ih (by omega) G' (fun x => (h2 x).trans (hdeg x)) h1
    have h4 : ∀ x, G.degree x ≤ G'.degree x + ((if G.Adj t x then 1 else 0) +
        if x = t then 5 else 0) := by
      intro x
      by_cases hx : x = t
      · subst hx; have := hdeg x; simp only [ite_true]; omega
      · have h5 : G.neighborFinset x ⊆ G'.neighborFinset x ∪ if G.Adj t x then {t} else ∅ := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          by_cases hyt : y = t
          · subst hyt; simp [hy.symm]
          · exact mem_union_left _ ((G'.mem_neighborFinset _ _).2 ⟨hy, hx, hyt⟩)
        have h6 := (card_le_card h5).trans (card_union_le _ _)
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree] at h6
        refine h6.trans ?_
        split_ifs <;> simp
    have h5 := sum_le_sum fun x (_ : x ∈ (univ : Finset α)) => h4 x
    rw [sum_add_distrib, sum_add_distrib, ← card_filter, sum_ite_eq' univ t] at h5
    have h6 : #{x | G.Adj t x} ≤ 5 := by
      have h7 := hdeg t
      rwa [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at h7
    simp only [mem_univ, ite_true] at h5
    omega

/-- **The edge bound.** A graph with all degrees at most five and without five pairwise disjoint
edges has at most 22 edges. -/
theorem card_edges_le_twentytwo (G : SimpleGraph α) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x ≤ 5)
    (hM : ∀ M ⊆ G.edgeFinset, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x, x ∈ e → x ∉ f) → #M ≤ 4) :
    #G.edgeFinset ≤ 22 := by
  have h := degree_sum_le 4 le_rfl G hdeg fun μ hμ => by
    let M : Finset (Sym2 α) := ({x | μ x ≠ x} : Finset α).image fun x => s(x, μ x)
    have h1 : ∀ e ∈ M, ∀ x ∈ e, e = s(x, μ x) := by
      intro e he x hx
      obtain ⟨y, -, rfl⟩ := mem_image.1 he
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · rfl
      · rw [hμ.1, Sym2.eq_swap]
    have h2 : #M ≤ 4 := by
      refine hM M (fun e he => ?_) fun e he f hf hef x hx hx' =>
        hef ((h1 e he x hx).trans (h1 f hf x hx').symm)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 he
      exact SimpleGraph.mem_edgeFinset.2 (hμ.2 y (mem_filter.1 hy).2)
    have h3 : moved μ ≤ 2 * #M := by
      refine card_le_mul_card_image _ 2 fun e he => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 he
      refine (card_le_card (t := {y, μ y}) fun x hx => ?_).trans card_le_two
      have h4 : x ∈ s(y, μ y) := by
        rw [← (mem_filter.1 hx).2]; exact Sym2.mem_mk_left _ _
      simpa using h4
    omega
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at h
  omega

end

end EdgeCriticalTreeTriples
