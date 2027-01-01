import Mathlib.Data.Multiset.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-! # The sum left after removing the `k` largest entries of a multiset -/

namespace ExcursionCoverage

section generic

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]

/-- The sum of what is left of `s` after the `k` largest entries (with multiplicity) are removed. -/
def resid (k : ℕ) (s : Multiset α) : α := ((s.sort (· ≥ ·)).drop k).sum

omit [IsOrderedCancelAddMonoid α] in
lemma exists_resid (k : ℕ) (s : Multiset α) :
    ∃ t r : Multiset α, t + r = s ∧ t.card ≤ k ∧ r.sum = resid k s := by
  refine ⟨((s.sort (· ≥ ·)).take k : List α), ((s.sort (· ≥ ·)).drop k : List α), ?_, ?_, ?_⟩
  · rw [Multiset.coe_add, List.take_append_drop, Multiset.sort_eq]
  · simp
  · simp [resid]

lemma list_resid_le : ∀ (l : List α) (k : ℕ) (t r : Multiset α), l.Pairwise (· ≥ ·) →
    (∀ a ∈ l, 0 ≤ a) → t + r = (l : Multiset α) → t.card ≤ k → (l.drop k).sum ≤ r.sum := by
  intro l
  induction l with
  | nil =>
    intro k t r _ _ h _
    have : r = 0 := by
      have := congrArg Multiset.card h
      simp at this
      exact this.2
    simp [this]
  | cons a l ih =>
    intro k t r hs h0 h ht
    rw [List.pairwise_cons] at hs
    have h0' : ∀ b ∈ l, 0 ≤ b := fun b hb => h0 b (List.mem_cons_of_mem _ hb)
    have ha := h0 a List.mem_cons_self
    cases k with
    | zero =>
      have : t = 0 := by simpa using ht
      subst this
      rw [zero_add] at h
      rw [h]; simp
    | succ k =>
      rw [List.drop_succ_cons]
      rw [← Multiset.cons_coe] at h
      by_cases hat : a ∈ t
      · obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hat
        rw [Multiset.cons_add, Multiset.cons_inj_right] at h
        exact ih k t' r hs.2 h0' h (by simpa using ht)
      · have har : a ∈ r := by
          have : a ∈ t + r := by rw [h]; exact Multiset.mem_cons_self _ _
          exact (Multiset.mem_add.1 this).resolve_left hat
        obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem har
        rw [Multiset.add_cons, Multiset.cons_inj_right] at h
        rw [Multiset.sum_cons]
        rcases Multiset.empty_or_exists_mem t with rfl | ⟨b, hb⟩
        · refine (ih k 0 r' hs.2 h0' h (by simp)).trans ?_
          exact le_add_of_nonneg_left ha
        · obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hb
          have h2 : t' + (b ::ₘ r') = (l : Multiset α) := by
            rw [← h, Multiset.add_cons, Multiset.cons_add]
          refine (ih k t' (b ::ₘ r') hs.2 h0' h2 (by simpa using ht)).trans ?_
          rw [Multiset.sum_cons]
          have hbl : b ∈ l := by
            have : b ∈ (l : Multiset α) := by rw [← h2]; simp
            simpa using this
          have := hs.1 b hbl
          gcongr

lemma resid_le {k : ℕ} {s t r : Multiset α} (h0 : ∀ a ∈ s, 0 ≤ a) (h : t + r = s)
    (ht : t.card ≤ k) : resid k s ≤ r.sum := by
  refine list_resid_le _ k t r (Multiset.pairwise_sort s _) (fun a ha => h0 a ?_) ?_ ht
  · simpa using ha
  · rw [Multiset.sort_eq, h]

omit [IsOrderedCancelAddMonoid α] in
@[simp] lemma resid_zero (s : Multiset α) : resid 0 s = s.sum := by
  rw [resid, List.drop_zero, ← Multiset.sum_coe, Multiset.sort_eq]

lemma resid_nonneg {k : ℕ} {s : Multiset α} (h0 : ∀ a ∈ s, 0 ≤ a) : 0 ≤ resid k s := by
  obtain ⟨t, r, h, -, hr⟩ := exists_resid k s
  rw [← hr]
  exact Multiset.sum_nonneg fun a ha => h0 a (by rw [← h]; simp [ha])

lemma resid_anti {k k' : ℕ} (hk : k ≤ k') {s : Multiset α} (h0 : ∀ a ∈ s, 0 ≤ a) :
    resid k' s ≤ resid k s := by
  obtain ⟨t, r, h, ht, hr⟩ := exists_resid k s
  exact (resid_le h0 h (ht.trans hk)).trans hr.le

lemma resid_add {a b : ℕ} {s t : Multiset α} (hs : ∀ a ∈ s, 0 ≤ a) (ht : ∀ a ∈ t, 0 ≤ a) :
    resid (a + b) (s + t) ≤ resid a s + resid b t := by
  obtain ⟨t1, r1, h1, c1, e1⟩ := exists_resid a s
  obtain ⟨t2, r2, h2, c2, e2⟩ := exists_resid b t
  rw [← e1, ← e2, ← Multiset.sum_add]
  refine resid_le (t := t1 + t2) ?_ ?_ ?_
  · intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    exacts [hs x h, ht x h]
  · rw [← h1, ← h2]; abel
  · rw [Multiset.card_add]; omega

lemma resid_mono_add {k : ℕ} {s t : Multiset α} (hs : ∀ a ∈ s, 0 ≤ a) (ht : ∀ a ∈ t, 0 ≤ a) :
    resid k s ≤ resid k (s + t) := by
  classical
  obtain ⟨u, r, h, hu, hr⟩ := exists_resid k (s + t)
  have h1 : u ∩ s + (s - u ∩ s) = s := add_tsub_cancel_of_le Multiset.inter_le_right
  have h2 : s - u ∩ s ≤ r := by
    rw [Multiset.le_iff_count]
    intro a
    have := congrArg (Multiset.count a) h
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter] at *
    omega
  rw [← hr]
  refine (resid_le hs h1 ((Multiset.card_le_card Multiset.inter_le_left).trans hu)).trans ?_
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 h2
  rw [Multiset.sum_add]
  refine le_add_of_nonneg_right (Multiset.sum_nonneg fun a ha => ?_)
  have : a ∈ s + t := by rw [← h]; simp [ha]
  rcases Multiset.mem_add.1 this with h | h
  exacts [hs a h, ht a h]

lemma resid_succ_cons {k : ℕ} {a : α} {s : Multiset α} (ha : 0 ≤ a) (hs : ∀ a ∈ s, 0 ≤ a) :
    resid (k + 1) (a ::ₘ s) ≤ resid k s := by
  obtain ⟨t, r, h, ht, hr⟩ := exists_resid k s
  rw [← hr]
  refine resid_le (t := a ::ₘ t) ?_ (by rw [Multiset.cons_add, h]) (by simpa using ht)
  simpa [ha] using hs

lemma resid_cons_le {k : ℕ} {a : α} {s : Multiset α} (ha : 0 ≤ a) (hs : ∀ a ∈ s, 0 ≤ a) :
    resid k (a ::ₘ s) ≤ a + resid k s := by
  have := resid_add (a := 0) (b := k) (s := {a}) (t := s) (by simpa using ha) hs
  simpa using this

omit [IsOrderedCancelAddMonoid α] in
/-- If the entries of `a` dominate those of `b`, removing `card a` entries leaves `b`. -/
lemma resid_split {a b : Multiset α}
    (h : ∀ x ∈ a, ∀ y ∈ b, y ≤ x) : resid a.card (a + b) = b.sum := by
  have : (a + b).sort (· ≥ ·) = a.sort (· ≥ ·) ++ b.sort (· ≥ ·) := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_append]
      refine ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, fun x hx y hy => ?_⟩
      exact h x (by simpa using hx) y (by simpa using hy)
    · rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
      simp only [Multiset.sort_eq]
  rw [resid, this, List.drop_left' (by simp), ← Multiset.sum_coe, Multiset.sort_eq]

end generic

/-- Dropping fewer entries costs at most `sum / (i + 1)` for each of them. -/
lemma resid_step (i : ℕ) (s : Multiset ℝ) (h0 : ∀ a ∈ s, 0 ≤ a) :
    resid i s ≤ resid (i + 1) s + s.sum / (i + 1) := by
  set l := s.sort (· ≥ ·) with hl
  have hp : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort s _
  have hsum : l.sum = s.sum := by rw [← Multiset.sum_coe, hl, Multiset.sort_eq]
  have hl0 : ∀ a ∈ l, 0 ≤ a := fun a ha => h0 a (by simpa [hl] using ha)
  have hs0 : 0 ≤ s.sum := Multiset.sum_nonneg h0
  change (l.drop i).sum ≤ (l.drop (i + 1)).sum + _
  by_cases hi : i < l.length
  · rw [List.drop_eq_getElem_cons hi, List.sum_cons]
    have key : ((i : ℝ) + 1) * l[i] ≤ s.sum := by
      have h1 : (l.take (i + 1)).sum ≤ l.sum := by
        conv_rhs => rw [← List.take_append_drop (i + 1) l, List.sum_append]
        exact le_add_of_nonneg_right
          (List.sum_nonneg fun a ha => hl0 a (List.mem_of_mem_drop ha))
      have h2 : (l.take (i + 1)).length • l[i] ≤ (l.take (i + 1)).sum := by
        refine List.length_nsmul_le_sum _ _ fun a ha => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
        rw [List.length_take] at hj
        rw [List.getElem_take]
        rcases Nat.lt_or_ge j i with h | h
        · exact List.pairwise_iff_getElem.1 hp j i (by omega) hi h
        · have : j = i := by omega
          subst this; exact le_rfl
      rw [List.length_take, min_eq_left (by omega), nsmul_eq_mul] at h2
      push_cast at h2
      linarith
    have : l[i] ≤ s.sum / (i + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    simp only [List.sum_nil, zero_add]
    positivity

lemma resid_le_resid_add {i k : ℕ} (hik : i ≤ k) (s : Multiset ℝ) (h0 : ∀ a ∈ s, 0 ≤ a) :
    resid i s ≤ resid k s + (k - i : ℝ) * (s.sum / (i + 1)) := by
  have hs0 : 0 ≤ s.sum := Multiset.sum_nonneg h0
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 := resid_step k s h0
    have h2 : s.sum / ((k : ℝ) + 1) ≤ s.sum / (i + 1) := by gcongr
    push_cast
    linarith

lemma resid_map_mul {β : Type*} {c : ℝ} (hc : 0 < c) (k : ℕ) (s : Multiset β) (f : β → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ f a) :
    resid k (s.map fun b => c * f b) = c * resid k (s.map f) := by
  have key : ∀ (c : ℝ) (_ : 0 < c) (f : β → ℝ), (∀ a ∈ s, 0 ≤ f a) →
      resid k (s.map fun b => c * f b) ≤ c * resid k (s.map f) := by
    intro c hc f h0
    obtain ⟨t, r, h, ht, hr⟩ := exists_resid k (s.map f)
    have e : c * r.sum = (r.map (c * ·)).sum := by rw [Multiset.sum_map_mul_left, Multiset.map_id']
    rw [← hr, e]
    refine resid_le (t := t.map (c * ·)) ?_ ?_ (by simpa using ht)
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      exact mul_nonneg hc.le (h0 b hb)
    · rw [← Multiset.map_add, h, Multiset.map_map]; rfl
  refine le_antisymm (key c hc f h0) ?_
  have := key c⁻¹ (inv_pos.2 hc) (fun b => c * f b) (fun a ha => mul_nonneg hc.le (h0 a ha))
  simp only [inv_mul_cancel_left₀ hc.ne'] at this
  rwa [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm] at this

/-- Changing each entry by at most `e` changes the residual by at most `card * e`. -/
lemma resid_map_le {β : Type*} (k : ℕ) (s : Multiset β) (f g : β → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ a ∈ s, 0 ≤ f a) (h : ∀ a ∈ s, f a ≤ g a + e) :
    resid k (s.map f) ≤ resid k (s.map g) + s.card * e := by
  obtain ⟨t, r, h1, ht, hr⟩ := exists_resid k (s.map g)
  have : ∃ t' r' : Multiset β, t' + r' = s ∧ t'.map g = t ∧ r'.map g = r := by
    clear hr ht
    induction t using Multiset.induction generalizing s with
    | empty => exact ⟨0, s, by simp, by simp, by simpa using h1.symm⟩
    | cons a t ih =>
      have : a ∈ s.map g := by rw [← h1]; simp
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 this
      obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.map_cons, Multiset.cons_add, Multiset.cons_inj_right] at h1
      obtain ⟨t', r', e1, e2, e3⟩ := ih s' (fun a ha => hf a (by simp [ha]))
        (fun a ha => h a (by simp [ha])) h1
      exact ⟨b ::ₘ t', r', by rw [Multiset.cons_add, e1], by simp [e2], e3⟩
  obtain ⟨t', r', rfl, rfl, rfl⟩ := this
  rw [← hr]
  refine (resid_le (t := t'.map f) ?_ (by rw [← Multiset.map_add]) (by simpa using ht)).trans ?_
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact hf b hb
  · have h2 : (r'.map f).sum ≤ (r'.map fun a => g a + e).sum :=
      Multiset.sum_map_le_sum_map _ _ fun a ha => h a (by simp [ha])
    rw [Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h2
    refine h2.trans ?_
    gcongr
    simp

/-- Passing from natural to real entries. -/
lemma resid_cast (k : ℕ) (s : Multiset ℕ) :
    resid k (s.map (fun a : ℕ => (a : ℝ))) = ((resid k s : ℕ) : ℝ) := by
  have : (s.map (fun a : ℕ => (a : ℝ))).sort (· ≥ ·) = (s.sort (· ≥ ·)).map (fun a : ℕ => (a : ℝ)) := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_map]
      exact (Multiset.pairwise_sort s (· ≥ ·)).imp fun h => by exact_mod_cast h
    · rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.sort_eq]
  rw [resid, resid, this, ← List.map_drop]
  simp [Nat.cast_list_sum]

end ExcursionCoverage
