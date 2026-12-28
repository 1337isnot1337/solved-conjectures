import Conjectures.JSetsPrescribedDifferences.Patterns
import Conjectures.UnavoidableEquationsJSets.Defs

/-!
# Building a set from distant blocks

The construction of Section 5 of `PROOF.md` for an arbitrary class of finite sets of integers in
which distant translates can be joined, and the ultrafilter step of Section 7. The lists of blocks
`Rep`, the predicate `Detects` and the idempotent theorem come from `JSetsPrescribedDifferences`.
-/

open Finset Filter
open scoped Pointwise

namespace UnavoidableEquationsJSets

open JSetsPrescribedDifferences

/-! ### Colorings -/

/-- Every finite coloring of `B` has a cell in `L`. -/
def Star (L : Set ℕ → Prop) (B : Set ℕ) : Prop :=
  ∀ (r : ℕ) (c : ℕ → Fin r), ∃ i, L (B ∩ c ⁻¹' {i})

theorem Star.self {L : Set ℕ → Prop} (hL : ∀ {A B : Set ℕ}, L A → A ⊆ B → L B) {B : Set ℕ}
    (h : Star L B) : L B := by
  obtain ⟨i, hi⟩ := h 1 fun _ => 0
  exact hL hi Set.inter_subset_left

theorem regular_star {L : Set ℕ → Prop} (hL : ∀ {A B : Set ℕ}, L A → A ⊆ B → L B) (h0 : ¬ L ∅)
    (hs : ∀ (x : ℕ) (C : Set ℕ), L {y | x + y ∈ C} → L C) : Regular (Star L) where
  empty h := h0 (h.self hL)
  split := by
    classical
    intro A B C hA hABC
    by_contra hcon
    simp only [Star, not_or, not_forall, not_exists] at hcon
    obtain ⟨⟨r, b, hb⟩, t, c, hc⟩ := hcon
    obtain ⟨i, hi⟩ := hA (r + t) fun x => finSumFinEquiv (if x ∈ B then .inl (b x) else .inr (c x))
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rcases j with j | j
    · refine hb j (hL hi ?_)
      rintro x ⟨hx, hx'⟩
      have hx' := finSumFinEquiv.injective hx'
      split_ifs at hx' with h
      exact ⟨h, Sum.inl.inj hx'⟩
    · refine hc j (hL hi ?_)
      rintro x ⟨hx, hx'⟩
      have hx' := finSumFinEquiv.injective hx'
      split_ifs at hx' with h
      exact ⟨(hABC hx).resolve_left h, Sum.inr.inj hx'⟩
  shift x C h r c := (h r fun y => c (x + y)).imp fun i hi => hs x _ hi

theorem essential_imp {L L' : Set ℕ → Prop} (h : ∀ B, L B → L' B) {A : Set ℕ}
    (hA : Essential L A) : Essential L' A :=
  let ⟨p, h1, h2, h3⟩ := hA
  ⟨p, h1, h2, fun B hB => h B (h3 B hB)⟩

theorem essential_self {L : Set ℕ → Prop} {A : Set ℕ} (hA : Essential L A) : L A :=
  let ⟨_, _, h2, h3⟩ := hA
  h3 A h2

section Idempotent

attribute [local instance] Ultrafilter.add

/-- **Section 7.** Let `L` be closed upwards and under translations. If the sets `V m` decrease,
have the concatenation property, and every finite coloring of each `V m` has a cell in `L`, then
some idempotent ultrafilter contains all `V m` and has all its members in `L`. -/
theorem exists_idempotent_of_colorings {L : Set ℕ → Prop}
    (hL : ∀ {A B : Set ℕ}, L A → A ⊆ B → L B) (h0 : ¬ L ∅)
    (hs : ∀ (x : ℕ) (C : Set ℕ), L {y | x + y ∈ C} → L C) (V : ℕ → Set ℕ) (hV : Antitone V)
    (hVL : ∀ m, Star L (V m)) (hadd : ∀ m, ∀ x ∈ V m, ∃ n, ∀ y ∈ V n, x + y ∈ V m) :
    ∃ p : Ultrafilter ℕ, p + p = p ∧ (∀ m, V m ∈ p) ∧ ∀ B ∈ p, L B :=
  let ⟨p, h1, h2, h3⟩ := (regular_star hL h0 hs).exists_idempotent V hV hVL hadd
  ⟨p, h1, h2, fun B hB => (h3 B hB).self hL⟩

end Idempotent

/-! ### The construction -/

/-- A class of finite nonempty sets of integers, closed under translations and nonempty subsets, in
which any two members can be joined after a translation by arbitrarily large positive integers. -/
structure FarClass (K : Set (Finset ℤ)) : Prop where
  nonempty : K.Nonempty
  ne : ∀ P ∈ K, P.Nonempty
  shift : ∀ P ∈ K, ∀ t : ℤ, P.image (t + ·) ∈ K
  sub : ∀ P ∈ K, ∀ Q ⊆ P, Q.Nonempty → Q ∈ K
  join : ∀ U ∈ K, ∀ V ∈ K, ∀ N : ℕ, ∃ T : ℕ, N < T ∧ U ∪ V.image ((T : ℤ) + ·) ∈ K

/-- **Section 5.** If the class `L` is detected by `K`, there is a set of positive integers in an
idempotent ultrafilter with all members in `L`, whose finite subsets together with zero lie in
`K`. -/
theorem FarClass.exists_essential {K : Set (Finset ℤ)} (h : FarClass K) {L : Set ℕ → Prop}
    (hL : Regular L) (hdet : Detects L K) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ Essential L A ∧
      ∀ Q : Finset ℕ, (Q : Set ℕ) ⊆ A → insert 0 (toInt Q) ∈ K := by
  classical
  obtain ⟨e, he⟩ := exists_list (ℕ × Finset ℕ)
  let U : ℕ → Finset ℕ → Finset ℕ := fun n B => insert 0 (B.filter (· ≤ (e n).1))
  let good : ℕ → Finset ℕ → Prop := fun n B => (e n).2.Nonempty ∧ toInt (U n B + (e n).2) ∈ K
  have hsingle : insert 0 (toInt ∅) ∈ K := by
    obtain ⟨P, hP⟩ := h.nonempty
    obtain ⟨a, ha⟩ := h.ne P hP
    refine h.sub _ (h.shift P hP (-a)) _ (fun b hb => ?_) (insert_nonempty _ _)
    have : b = 0 := by simpa [toInt] using hb
    exact mem_image.2 ⟨a, ha, by omega⟩
  obtain ⟨S, -, hS, hR⟩ := exists_run (fun B : Finset ℕ => 0 ∉ B ∧ insert 0 (toInt B) ∈ K)
    (fun n B B' => B ⊆ B' ∧
      ∃ T, good n B → n < T ∧ ∀ u ∈ U n B, ∀ q ∈ (e n).2, T + (u + q) ∈ B') ∅
    ⟨by simp, hsingle⟩ (by
      intro n B hB
      by_cases hg : good n B
      · obtain ⟨T, hT, hTK⟩ := h.join _ hB.2 _ hg.2 n
        have hmem : insert 0 (toInt B) ∪ (toInt (U n B + (e n).2)).image ((T : ℤ) + ·) =
            insert 0 (toInt (B ∪ (U n B + (e n).2).image (T + ·))) := by
          simp only [toInt, image_union, image_image, insert_union]
          congr 3
        refine ⟨B ∪ (U n B + (e n).2).image (T + ·), ⟨fun h0 => ?_, hmem ▸ hTK⟩,
          subset_union_left, T, fun _ => ⟨hT, fun u hu q hq =>
            mem_union_right _ (mem_image_of_mem _ (add_mem_add hu hq))⟩⟩
        rcases mem_union.1 h0 with h0 | h0
        · exact hB.1 h0
        · obtain ⟨v, -, hv⟩ := mem_image.1 h0
          omega
      · exact ⟨B, hB, Subset.rfl, 0, fun h => absurd h hg⟩)
  choose T hT using fun n => (hR n).2
  have hmB : Monotone S := monotone_nat_of_le_succ fun n => (hR n).1
  refine ⟨⋃ n, (S n : Set ℕ), fun a ha => ?_, ?_, fun Q hQ => ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
    exact Nat.pos_of_ne_zero fun h => (hS n).1 (h ▸ hn)
  swap
  · have : ∀ᶠ n in atTop, ∀ x ∈ Q, x ∈ S n := (eventually_all_finset Q).2 fun x hx => by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hQ hx)
      filter_upwards [eventually_ge_atTop n] with k hk using hmB hk hn
    obtain ⟨n, hn⟩ := this.exists
    exact h.sub _ (hS n).2 _ (insert_subset_insert _ (image_subset_image hn)) (insert_nonempty _ _)
  let V : ℕ → Set ℕ := fun m =>
    {x | 0 < x ∧ ∃ i, Rep (fun n => good n (S n)) (fun n => (e n).1) T (fun n => (e n).2) m i x}
  have hVB : ∀ {m i x}, Rep (fun n => good n (S n)) (fun n => (e n).1) T
      (fun n => (e n).2) m i x → x = 0 ∨ x ∈ S i := by
    intro m i x hx
    induction hx with
    | nil => exact Or.inl rfl
    | @step i x _ j hij hj hh q hq ih =>
      right
      rw [show x + (T j + q) = T j + (x + q) by ring]
      refine (hT j hj).2 x ?_ q hq
      rcases ih with rfl | ih
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.2 ⟨hmB hij ih, by omega⟩)
  obtain ⟨p, hp, hVp, hpL⟩ := hL.exists_idempotent V
    (fun m n hmn x ⟨hx, i, hi⟩ => ⟨hx, i, hi.mono hmn⟩) (fun m => by
      let B' : Finset ℕ := (range (m + 1)).filter fun x => ∃ n, x ∈ S n
      have hB' : ∀ᶠ n in atTop, ∀ x ∈ B', x ∈ S n := (eventually_all_finset B').2 fun x hx => by
        obtain ⟨n, hn⟩ := (mem_filter.1 hx).2
        filter_upwards [eventually_ge_atTop n] with k hk using hmB hk hn
      obtain ⟨N, hN⟩ := eventually_atTop.1 hB'
      have hfil : ∀ n, N ≤ n → (S n).filter (· ≤ m) = B' := fun n hn => by
        ext x
        simp only [B', mem_filter, mem_range]
        exact ⟨fun hx => ⟨by omega, n, hx.1⟩, fun hx =>
          ⟨hN n hn x (mem_filter.2 ⟨mem_range.2 hx.1, hx.2⟩), by omega⟩⟩
      refine hdet (toInt (insert 0 B')) ?_ _ fun P hP hPK => ?_
      · refine h.sub _ (hS N).2 _ (fun a ha => ?_) ((insert_nonempty _ _).image _)
        rw [toInt, image_insert, Nat.cast_zero] at ha
        refine insert_subset_insert _ (image_subset_image ?_) ha
        rw [← hfil N le_rfl]
        exact filter_subset _ _
      · obtain ⟨n, hn, hen⟩ := he (m, P) N
        have hU : U n (S n) = insert 0 B' := by
          simp only [U, hen]
          rw [hfil n hn]
        have hg : good n (S n) := by
          refine ⟨by rwa [hen], ?_⟩
          rw [hU, hen]
          convert hPK
          exact image_add (Nat.castAddMonoidHom ℤ)
        have hTn := (hT n hg).1
        refine ⟨T n, by omega, fun q hq => ⟨by omega, n + 1, ?_⟩⟩
        have := Rep.step (T := T) (Rep.nil (ok := fun n => good n (S n))
          (h := fun n => (e n).1) (T := T) (P := fun n => (e n).2) (m := m)) n (Nat.zero_le n) hg
          (by simp [hen]) q (by rwa [hen])
        rwa [zero_add] at this) (by
    rintro m x ⟨hx, i, hi⟩
    refine ⟨m + x + (range i).sup (fun j => (e j).1) + 1, fun y ⟨hy, j, hj⟩ => ?_⟩
    refine ⟨by omega, j, (hi.concat (by omega) (fun k hk => ?_) hj).resolve_left (by omega)⟩
    have := Finset.le_sup (f := fun j => (e j).1) (mem_range.2 hk)
    omega)
  refine ⟨p, hp, mem_of_superset (hVp 0) ?_, hpL⟩
  rintro x ⟨hx, i, hi⟩
  exact Set.mem_iUnion.2 ⟨i, (hVB hi).resolve_left (by omega)⟩

end UnavoidableEquationsJSets
