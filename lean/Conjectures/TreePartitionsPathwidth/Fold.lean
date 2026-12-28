import Conjectures.TreePartitionsPathwidth.Star

/-!
# Folding a path-decomposition

The proof of the upper bound: the path-decomposition is folded along a path, and the remaining
cells are treated by induction.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical

variable {V : Type*} {lo hi : V → ℕ}

/-- The positions `z 0 < ... < z n` at which the path-decomposition is folded. -/
lemma exists_fold_aux (U : Finset V) (q : ℕ) :
    ∀ l p, q - p ≤ l → p < q → (∀ v ∈ U, ¬ (lo v ≤ p ∧ q ≤ hi v)) →
      ∃ (n : ℕ) (z : ℕ → ℕ), 1 ≤ n ∧ z 0 = p ∧ z n = q ∧ (∀ j < n, z j < z (j + 1)) ∧
        (∀ j < n, ∀ i, z j < i → i < z (j + 1) →
          ∃ v ∈ bag lo hi U i, lo v ≤ z j ∨ z (j + 1) ≤ hi v) ∧
        ∀ j < n, ∀ v ∈ U, ¬ (lo v ≤ z j ∧ z (j + 1) ≤ hi v) := by
  intro l
  induction l with
  | zero => intro p h1 h2; omega
  | succ l ih =>
    intro p hl hpq hdis
    have hex : ∃ i, p < i ∧ ∀ v ∈ U, ¬ (lo v ≤ p ∧ i ≤ hi v) := ⟨q, hpq, hdis⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    have hmin : ∀ i, i < Nat.find hex → ¬ (p < i ∧ ∀ v ∈ U, ¬ (lo v ≤ p ∧ i ≤ hi v)) :=
      fun i => Nat.find_min hex
    have hle : Nat.find hex ≤ q := Nat.find_min' hex ⟨hpq, hdis⟩
    generalize Nat.find hex = i₀ at *
    have hmeet : ∀ i, p < i → i < i₀ → ∃ v ∈ bag lo hi U i, lo v ≤ p := by
      intro i hi1 hi2
      have := hmin i hi2
      push Not at this
      obtain ⟨v, hv, h3, h4⟩ := this hi1
      exact ⟨v, mem_bag.2 ⟨hv, by omega, h4⟩, h3⟩
    by_cases hc : i₀ < q ∧ ∀ v ∈ U, ¬ (lo v ≤ i₀ ∧ q ≤ hi v)
    · obtain ⟨n, z, g1, g2, g3, g4, g5, g6⟩ := ih i₀ (by omega) hc.1 hc.2
      refine ⟨n + 1, fun j => if j = 0 then p else z (j - 1), by omega, by simp, by simp [g3],
        ?_, ?_, ?_⟩
      · rintro (_ | j) hj
        · simpa [g2] using h1
        · simpa using g4 j (by omega)
      · rintro (_ | j) hj
        · simp only [ite_true, zero_add, one_ne_zero, ite_false, Nat.sub_self, g2]
          intro i hi1 hi2
          obtain ⟨v, hv, h3⟩ := hmeet i hi1 hi2
          exact ⟨v, hv, Or.inl h3⟩
        · simpa using g5 j (by omega)
      · rintro (_ | j) hj
        · simpa [g2] using h2
        · simpa using g6 j (by omega)
    · refine ⟨1, fun j => if j = 0 then p else q, le_rfl, by simp, by simp, ?_, ?_, ?_⟩
      · intro j hj
        obtain rfl : j = 0 := by omega
        simpa using hpq
      · intro j hj
        obtain rfl : j = 0 := by omega
        simp only [ite_true, zero_add, one_ne_zero, ite_false]
        intro i hi1 hi2
        by_cases hii : i < i₀
        · obtain ⟨v, hv, h3⟩ := hmeet i hi1 hii
          exact ⟨v, hv, Or.inl h3⟩
        · have : ¬ ∀ v ∈ U, ¬ (lo v ≤ i₀ ∧ q ≤ hi v) := fun h => hc ⟨by omega, h⟩
          push Not at this
          obtain ⟨v, hv, h3, h4⟩ := this
          exact ⟨v, mem_bag.2 ⟨hv, by omega, by omega⟩, Or.inr h4⟩
      · intro j hj
        obtain rfl : j = 0 := by omega
        simpa using hdis

lemma exists_fold (U R : Finset V) {p q : ℕ} (hpq : p < q) :
    ∃ (n : ℕ) (z : ℕ → ℕ), 1 ≤ n ∧ z 0 = p ∧ z n = q ∧ (∀ j < n, z j < z (j + 1)) ∧
      (R.Nonempty ∨ ∀ j < n, ∀ i, z j < i → i < z (j + 1) →
        ∃ v ∈ bag lo hi U i, lo v ≤ z j ∨ z (j + 1) ≤ hi v) ∧
      (n = 1 ∨ (R = ∅ ∧ ∀ j < n, ∀ v ∈ U, ¬ (lo v ≤ z j ∧ z (j + 1) ≤ hi v))) := by
  by_cases hR : R.Nonempty ∨ ∃ v ∈ U, lo v ≤ p ∧ q ≤ hi v
  · refine ⟨1, fun j => if j = 0 then p else q, le_rfl, by simp, by simp, ?_, ?_, Or.inl rfl⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa using hpq
    · refine hR.imp id ?_
      rintro ⟨v, hv, h1, h2⟩ j hj i hi1 hi2
      obtain rfl : j = 0 := by omega
      simp only [ite_true, zero_add, one_ne_zero, ite_false] at *
      exact ⟨v, mem_bag.2 ⟨hv, by omega, by omega⟩, Or.inl h1⟩
  · push Not at hR
    obtain ⟨n, z, h1, h2, h3, h4, h5, h6⟩ := exists_fold_aux (lo := lo) (hi := hi) U q (q - p) p
      le_rfl hpq fun v hv h => by have := hR.2 v hv h.1; omega
    exact ⟨n, z, h1, h2, h3, h4, Or.inr h5, Or.inr ⟨hR.1, h6⟩⟩

/-- The code of a vertex: `2 * j` if it is in the bag `z j`, and `2 * j + 1` if it lies strictly
between `z j` and `z (j + 1)`. -/
lemma exists_code (h : ∀ v, lo v ≤ hi v) {U R : Finset V} {n : ℕ} {z : ℕ → ℕ}
    (hdis : n = 1 ∨ (R = ∅ ∧ ∀ j < n, ∀ v ∈ U, ¬ (lo v ≤ z j ∧ z (j + 1) ≤ hi v)))
    {v : V} (hv : v ∈ rest lo hi U R (z 0) (z n)) :
    ∃ e, 1 ≤ e ∧ e ≤ 2 * n - 1 ∧ z ((e - 1) / 2) < lo v ∧ hi v < z (e / 2 + 1) ∧
      (e % 2 = 0 → lo v ≤ z (e / 2) ∧ z (e / 2) ≤ hi v) := by
  obtain ⟨hvU, h1, h2, -⟩ := mem_rest.1 hv
  have hlh := h v
  have hex : ∃ j, lo v ≤ z j := ⟨n, by omega⟩
  obtain ⟨j, hj, hmin⟩ : ∃ j, lo v ≤ z j ∧ ∀ i, i < j → ¬ lo v ≤ z i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i => Nat.find_min hex⟩
  have hle : j ≤ n := by
    by_contra hc
    exact hmin n (by omega) (by omega)
  have hj0 : j ≠ 0 := by rintro rfl; omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hi' := hmin i (Nat.lt_succ_self _)
  rw [Nat.succ_eq_add_one] at *
  by_cases hc : z (i + 1) ≤ hi v
  · have hin : i + 1 ≠ n := by rintro rfl; omega
    refine ⟨2 * i + 2, by omega, by omega, ?_, ?_, fun _ => ?_⟩
    · rw [show (2 * i + 2 - 1) / 2 = i by omega]; omega
    · rw [show (2 * i + 2) / 2 + 1 = i + 1 + 1 by omega]
      have := (hdis.resolve_left (by omega)).2 (i + 1) (by omega) v hvU
      omega
    · rw [show (2 * i + 2) / 2 = i + 1 by omega]; exact ⟨hj, hc⟩
  · refine ⟨2 * i + 1, by omega, by omega, ?_, ?_, fun h => by omega⟩
    · rw [show (2 * i + 1 - 1) / 2 = i by omega]; omega
    · rw [show (2 * i + 1) / 2 + 1 = i + 1 by omega]; omega

variable [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- The induction step: a piece is folded, and all its cells are filled by induction. -/
lemma fill_step (h : ∀ v, lo v ≤ hi v) (hadj : ∀ u v, G.Adj u v → lo u ≤ hi v)
    (hdeg : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ d) (hd : 0 < d) {m b k : ℕ}
    (ih : AllFilled G lo hi m b ((74 * d + 4 * b) * m) k) :
    AllFilled G lo hi m b ((74 * d + 4 * b) * m) (k + 1) := by
  intro p q w U R hpq hU hR hw hwm hpot
  obtain ⟨n, z, hn, rfl, rfl, hz, hbase, hdis⟩ := exists_fold (lo := lo) (hi := hi) U R hpq
  have hzm : ∀ i j, i ≤ j → j ≤ n → z i ≤ z j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (hz j (by omega)).le
  have hzlt : ∀ i j, i ≤ n → z i < z j → i < j := fun i j hi hij => by
    by_contra hc
    have := hzm j i (by omega) hi
    omega
  set S := rest lo hi U R (z 0) (z n) with hSdef
  choose! e he1 he2 he3 he4 he5 using fun v (hv : v ∈ S) => exists_code h hdis hv
  -- the segments
  let U' : ℕ → Finset V := fun j => U.filter fun v => lo v ≤ z (j + 1) ∧ z j ≤ hi v
  have hstar := fun j (hj : j < n) => exists_star (U := U' j) (R := R) (L := z n + 1)
    (p := z j) (q := z (j + 1)) h hadj hdeg hd (hz j hj) b (w := w)
    (fun v hv => (mem_filter.1 hv).2) hR
    (fun i h1 h2 => (card_le_card fun v hv => by
      obtain ⟨h3, h4⟩ := mem_bag.1 hv
      exact mem_bag.2 ⟨(mem_filter.1 h3).1, h4⟩).trans
        (hw i ((hzm 0 j (by omega) hj.le).trans h1) (h2.trans (hzm _ n hj le_rfl)))) hwm
    (hbase.imp id fun h0 i h1 h2 => by
      obtain ⟨v, hv, h3⟩ := h0 j hj i h1 h2
      obtain ⟨h4, h5⟩ := mem_bag.1 hv
      exact ⟨v, mem_bag.2 ⟨mem_filter.2 ⟨h4, by omega, by omega⟩, h5⟩, h3⟩)
    (Nat.lt_succ_of_le (hzm _ n hj le_rfl)) (by push_cast at hpot; linarith) ih
  choose! κ' hκ1 hκ2 hκ3 hκ4 using hstar
  have hseg : ∀ j < n, ∀ v, v ∈ rest lo hi (U' j) R (z j) (z (j + 1)) ↔ v ∈ S ∧ e v = 2 * j + 1 := by
    intro j hj v
    have hv0 := h v
    constructor
    · intro hv
      obtain ⟨h1, h2, h3, h4⟩ := mem_rest.1 hv
      have g1 := hzm 0 j (by omega) hj.le
      have g2 := hzm (j + 1) n hj le_rfl
      have hvS : v ∈ S := mem_rest.2 ⟨(mem_filter.1 h1).1, by omega, by omega, h4⟩
      refine ⟨hvS, ?_⟩
      have g3 := he1 v hvS
      have g4 := he2 v hvS
      have g5 := hzlt ((e v - 1) / 2) (j + 1) (by omega) (by have := he3 v hvS; omega)
      have g6 := hzlt j (e v / 2 + 1) hj.le (by have := he4 v hvS; omega)
      by_contra hc
      have h7 : e v = 2 * j ∨ e v = 2 * (j + 1) := by omega
      have h8 := he5 v hvS (by omega)
      rcases h7 with h7 | h7 <;> rw [h7, Nat.mul_div_cancel_left _ (by norm_num)] at h8 <;> omega
    · rintro ⟨hv, hev⟩
      have h1 := he3 v hv
      have h2 := he4 v hv
      rw [hev, show (2 * j + 1 - 1) / 2 = j by omega] at h1
      rw [hev, show (2 * j + 1) / 2 + 1 = j + 1 by omega] at h2
      obtain ⟨h3, -, -, h4⟩ := mem_rest.1 hv
      exact mem_rest.2 ⟨mem_filter.2 ⟨h3, by omega, by omega⟩, h1, h2, h4⟩
  have hedge : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (e u - 1) / 2 ≤ e v / 2 := by
    intro u hu v hv huv
    have h1 := hadj u v huv
    have h2 := hzlt ((e u - 1) / 2) (e v / 2 + 1) (by have := he2 u hu; omega)
      (by have := he3 u hu; have := he4 v hv; omega)
    omega
  -- a vertex in a cell has only neighbours with the same code
  have hin : ∀ j < n, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → e u = 2 * j + 1 → κ' j u ≠ none →
      e v = 2 * j + 1 := by
    intro j hj u hu v hv huv heu hκu
    have h1 := hedge u hu v hv huv
    have h2 := hedge v hv u hu huv.symm
    have h3 := he1 v hv
    by_contra hc
    have h7 : e v = 2 * j ∨ e v = 2 * (j + 1) := by omega
    have h8 := he5 v hv (by omega)
    refine hκu (hκ2 j hj u ((hseg j hj u).2 ⟨hu, heu⟩) (mem_nb.2 ⟨v, ?_, huv.symm⟩))
    have h9 := hz j hj
    refine mem_placed.2 ⟨mem_filter.2 ⟨(mem_rest.1 hv).1, ?_⟩, ?_⟩
    all_goals
      rcases h7 with h7 | h7 <;> rw [h7, Nat.mul_div_cancel_left _ (by norm_num)] at h8 <;> omega
  let κ : V → Option (Fin n × Fin (z n + 1)) := fun v =>
    if hv : e v % 2 = 1 ∧ e v / 2 < n then (κ' (e v / 2) v).map (Prod.mk ⟨e v / 2, hv.2⟩) else none
  have hκodd : ∀ v (j : ℕ) (hj : j < n), e v = 2 * j + 1 → κ v = (κ' j v).map (Prod.mk ⟨j, hj⟩) := by
    intro v j hj hv
    have h1 : e v / 2 = j := by omega
    subst h1
    have h2 : e v % 2 = 1 ∧ e v / 2 < n := ⟨by omega, hj⟩
    simp only [κ, h2, and_self, dite_true]
  have hκsome : ∀ v ∈ S, ∀ j c, κ v = some (j, c) → e v = 2 * j + 1 ∧ κ' j v = some c := by
    intro v hv j c hc
    by_cases h1 : e v % 2 = 1 ∧ e v / 2 < n
    · have h2 := hκodd v (e v / 2) h1.2 (by omega)
      rw [h2, Option.map_eq_some_iff] at hc
      obtain ⟨c', h3, h4⟩ := hc
      obtain ⟨h5, rfl⟩ := Prod.mk.inj h4
      rw [← h5]
      exact ⟨by simp only; omega, h3⟩
    · simp [κ, h1] at hc
  have hκnone : ∀ v (j : ℕ), j < n → e v = 2 * j + 1 → κ v = none → κ' j v = none := by
    intro v j hj hv hc
    rwa [hκodd v j hj hv, Option.map_eq_none_iff] at hc
  refine glue (h := n) κ (fun v => (min (e v) (2 * n - e v) - 1) / 2)
    (fun c => min (c.1 : ℕ) (n - 1 - c.1)) hn (fun c => by have := c.1.2; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have := he1 v hv
    have := he2 v hv
    omega
  · -- the sizes of the bags on the path
    intro i
    by_cases hin' : i < n
    · let A : ℕ → Finset V := fun j =>
        (rest lo hi (U' j) R (z j) (z (j + 1))).filter fun v => κ' j v = none
      have hsub : (S.filter fun v => κ v = none ∧ (min (e v) (2 * n - e v) - 1) / 2 = i) ⊆
          (A i ∪ A (n - 1 - i)) ∪ (bag lo hi U (z (i + 1)) ∪ bag lo hi U (z (n - 1 - i))) := by
        intro v hv
        obtain ⟨hv, h1, h2⟩ := mem_filter.1 hv
        have h3 := he1 v hv
        have h4 := he2 v hv
        have hodd : ∀ j < n, e v = 2 * j + 1 → v ∈ A j := fun j hj h5 =>
          mem_filter.2 ⟨(hseg j hj v).2 ⟨hv, h5⟩, hκnone v j hj h5 h1⟩
        have heven : ∀ j, e v = 2 * j → v ∈ bag lo hi U (z j) := fun j h5 => by
          have h6 := he5 v hv (by omega)
          rw [h5, Nat.mul_div_cancel_left _ (by norm_num)] at h6
          exact mem_bag.2 ⟨(mem_rest.1 hv).1, h6⟩
        have h5 : e v = 2 * i + 1 ∨ e v = 2 * (n - 1 - i) + 1 ∨ e v = 2 * (i + 1) ∨
            e v = 2 * (n - 1 - i) := by omega
        simp only [mem_union]
        rcases h5 with h5 | h5 | h5 | h5
        · exact Or.inl (Or.inl (hodd i hin' h5))
        · exact Or.inl (Or.inr (hodd _ (by omega) h5))
        · exact Or.inr (Or.inl (heven _ h5))
        · exact Or.inr (Or.inr (heven _ h5))
      have hb : ∀ j ≤ n, (bag lo hi U (z j)).card ≤ m := fun j hj =>
        (hw _ (hzm 0 j (by omega) hj) (hzm j n hj le_rfl)).trans hwm
      have h1 := card_union_le (A i ∪ A (n - 1 - i))
        (bag lo hi U (z (i + 1)) ∪ bag lo hi U (z (n - 1 - i)))
      have h2 := card_union_le (A i) (A (n - 1 - i))
      have h3 := card_union_le (bag lo hi U (z (i + 1))) (bag lo hi U (z (n - 1 - i)))
      have h4 := hκ1 i hin'
      have h5 := hκ1 (n - 1 - i) (by omega)
      have h6 := hb (i + 1) hin'
      have h7 := hb (n - 1 - i) (by omega)
      have h8 : 2 * ((32 * d + 2 * b) * m) + 2 * m ≤ (74 * d + 4 * b) * m := by
        rw [← mul_assoc, ← add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have h9 := card_le_card hsub
      simp only [A] at h1 h2 h9
      omega
    · rw [filter_eq_empty_iff.2]
      · simp
      · intro v hv h1
        have := he1 v hv
        have := he2 v hv
        omega
  · intro u hu v hv huv _ _
    have h1 := hedge u hu v hv huv
    have h2 := hedge v hv u hu huv.symm
    have h3 := he1 u hu
    have h4 := he1 v hv
    have h5 := he2 u hu
    have h6 := he2 v hv
    omega
  · rintro u hu v hv ⟨j, c⟩ huv hc _
    obtain ⟨h1, h2⟩ := hκsome u hu j c hc
    have h3 := hin j j.2 u hu v hv huv h1 (by simp [h2])
    have := j.2
    simp only [h3]
    omega
  · rintro u hu v hv ⟨j, c⟩ ⟨j', c'⟩ huv hc hc'
    obtain ⟨h1, h2⟩ := hκsome u hu j c hc
    obtain ⟨h3, h4⟩ := hκsome v hv j' c' hc'
    have h5 := hin j j.2 u hu v hv huv h1 (by simp [h2])
    obtain rfl : j = j' := Fin.ext (by omega)
    rw [hκ3 j j.2 u ((hseg j j.2 u).2 ⟨hu, h1⟩) v ((hseg j j.2 v).2 ⟨hv, h3⟩) c c' huv h2 h4]
  · rintro ⟨j, c⟩
    have h1 := hκ4 j j.2 c
    have h2 := h1.mono_root (N₁ := univ.filter fun v => ∃ u ∈ S, κ u = none ∧ G.Adj u v)
      fun v hv hv' => by
        obtain ⟨hv, hvc⟩ := mem_filter.1 hv
        obtain ⟨hv, hev⟩ := (hseg j j.2 v).1 hv
        obtain ⟨-, u, hu, huc, huv⟩ := mem_filter.1 hv'
        have h3 := hin j j.2 v hv u hu huv.symm hev (by simp [hvc])
        exact mem_filter.2 ⟨mem_univ _, u, (hseg j j.2 u).2 ⟨hu, h3⟩, hκnone u j j.2 h3 huc, huv⟩
    convert h2 using 1
    ext v
    simp only [mem_filter, hseg j j.2]
    constructor
    · rintro ⟨hv, hc⟩
      obtain ⟨h1, h2⟩ := hκsome v hv j c hc
      exact ⟨⟨hv, h1⟩, h2⟩
    · rintro ⟨⟨hv, h1⟩, h2⟩
      exact ⟨hv, by rw [hκodd v j j.2 h1, h2]; rfl⟩
  · -- the neighbours of the placed vertices are in the root
    intro v hv hv'
    obtain ⟨u, hu, huv⟩ := mem_nb.1 hv'
    obtain ⟨huU, hu⟩ := mem_placed.1 hu
    have g1 := hadj u v huv
    have g2 := hadj v u huv.symm
    have g3 := he1 v hv
    have g4 := he2 v hv
    have g5 := he3 v hv
    have g6 := he4 v hv
    have g7 := hU u huU
    have hev : ∀ j < n, e v = 2 * j + 1 → u ∈ placed lo hi (U' j) R (z j) (z (j + 1)) →
        κ v = none := by
      intro j hj h1 h2
      rw [hκodd v j hj h1, hκ2 j hj v ((hseg j hj v).2 ⟨hv, h1⟩) (mem_nb.2 ⟨u, h2, huv⟩)]
      rfl
    have heven : e v % 2 = 0 → κ v = none := fun h1 => by
      simp [κ, h1]
    rcases hdis with rfl | ⟨rfl, hdis⟩
    · have h1 : e v = 2 * 0 + 1 := by omega
      refine ⟨hev 0 one_pos h1 (mem_placed.2 ⟨mem_filter.2 ⟨huU, g7⟩, hu⟩), by omega⟩
    · rcases hu with hu | hu | hu
      · have h2 := hdis 0 hn u huU
        have h3 := hzlt ((e v - 1) / 2) (0 + 1) (by omega) (by omega)
        refine ⟨?_, by omega⟩
        rcases Nat.mod_two_eq_zero_or_one (e v) with h4 | h4
        · exact heven h4
        · refine hev 0 hn (by omega) (mem_placed.2 ⟨mem_filter.2 ⟨huU, ?_, g7.2⟩, Or.inl hu⟩)
          have := hz 0 hn
          omega
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
        have h2 := hdis n (by omega) u huU
        have h3 := hzlt n (e v / 2 + 1) (by omega) (by omega)
        refine ⟨?_, by omega⟩
        rcases Nat.mod_two_eq_zero_or_one (e v) with h4 | h4
        · exact heven h4
        · refine hev n (by omega) (by omega)
            (mem_placed.2 ⟨mem_filter.2 ⟨huU, g7.1, ?_⟩, Or.inr (Or.inl hu)⟩)
          have := hz n (by omega)
          omega
      · simp at hu

/-- **Proposition 3.** All pieces have fillings. -/
lemma allFilled (h : ∀ v, lo v ≤ hi v) (hadj : ∀ u v, G.Adj u v → lo u ≤ hi v)
    (hdeg : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ d) (hd : 0 < d) (m b k : ℕ) :
    AllFilled G lo hi m b ((74 * d + 4 * b) * m) k := by
  induction k with
  | succ k ih => exact fill_step h hadj hdeg hd ih
  | zero =>
    intro p q w U R hpq hU hR hw hwm hpot
    have hw0 : w = 0 := by
      by_contra hc
      have h1 : (1 : ℝ) ≤ w := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
      have h2 := one_le_coeff m b
      have h3 := logb_nonneg R.card
      unfold pot at hpot
      push_cast at hpot
      nlinarith
    have : rest lo hi U R p q = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨h1, h2, h3, -⟩ := mem_rest.1 hv
      have h4 := h v
      have h5 := hw (lo v) (by omega) (by omega)
      rw [hw0, Nat.le_zero, card_eq_zero] at h5
      have : v ∈ bag lo hi U (lo v) := mem_bag.2 ⟨h1, le_rfl, h4⟩
      rw [h5] at this
      simp at this
    rw [this]
    exact filled_empty _ _ _

/-- The upper bound with the constant `74 * d + 4 * b`. -/
lemma upper_aux (hdeg : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ d) (hd : 0 < d) (b : ℕ) {k : ℕ}
    (hG : PathwidthLE G k) :
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q), IsTreePartition G T f ∧
      (pathwidth T : ℝ) ≤ (1 + Real.logb 2 (k + 2) / t b) * (k + 1) ∧
      WidthLE f ((74 * d + 4 * b) * (k + 1)) := by
  obtain ⟨lo, hi, h0, h1, h2, h3⟩ := hG.exists_intervals
  have hpos : 0 ≤ pot (k + 1) b (k + 1) 0 := by
    have := one_le_coeff (k + 1) b
    unfold pot
    simp only [Nat.cast_zero, add_zero, Real.logb_one]
    positivity
  have hq : ∀ v, hi v < univ.sup hi + 1 := fun v => Nat.lt_succ_of_le (le_sup (mem_univ v))
  have h4 := allFilled h1 h2 hdeg hd (k + 1) b ⌊pot (k + 1) b (k + 1) 0⌋₊ 0 (univ.sup hi + 1) (k + 1)
    univ ∅ (by omega) (fun v _ => ⟨by have := h1 v; have := hq v; omega, Nat.zero_le _⟩) (by simp)
    (fun i _ _ => h3 i) le_rfl (by simpa using Nat.lt_floor_add_one _)
  have h5 : rest lo hi univ ∅ 0 (univ.sup hi + 1) = univ := by
    ext v
    simp only [mem_rest, mem_univ, notMem_empty, not_false_eq_true, and_true, true_and, iff_true]
    exact ⟨h0 v, hq v⟩
  rw [h5] at h4
  obtain ⟨q, T, f, g1, g2, g3⟩ := h4.exists_treePartition
  refine ⟨q, T, f, g1, ?_, g3⟩
  have h6 : (pathwidth T : ℝ) ≤ ⌊pot (k + 1) b (k + 1) 0⌋₊ := by
    exact_mod_cast pathwidth_le_iff.2 g2
  refine h6.trans ((Nat.floor_le hpos).trans (le_of_eq ?_))
  unfold pot coeff
  push_cast
  rw [add_zero, Real.logb_one, add_zero, show (k : ℝ) + 1 + 1 = k + 2 by ring]

end TreePartitionsPathwidth
