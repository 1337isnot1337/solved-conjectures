import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Equal windows

Ramsey's theorem for increasing tuples of integers, and its consequence `exists_equal_windows`:
if an equivalence relation on `r`-tuples identifies, in every increasing sequence, two windows
whose offsets lie in a fixed finite set, then it identifies two windows of an increasing sequence
at offsets `0` and `d`, for every `d`. A limit along an ultrafilter makes this finite.
-/

namespace HomomorphismThresholdPositivity

open Filter

/-- Ramsey's theorem for finite colourings of increasing `R`-tuples. -/
theorem ramsey {κ : Type*} [Finite κ] (R : ℕ) : ∀ (c : (Fin R → ℕ) → κ) (A : Set ℕ), A.Infinite →
    ∃ B ⊆ A, B.Infinite ∧ ∃ k, ∀ ψ : Fin R → ℕ, StrictMono ψ → (∀ i, ψ i ∈ B) → c ψ = k := by
  induction R with
  | zero =>
    intro c A hA
    exact ⟨A, subset_rfl, hA, c Fin.elim0, fun ψ _ _ => congrArg c (Subsingleton.elim _ _)⟩
  | succ R ih =>
    intro c A hA
    have step : ∀ P : {P : Set ℕ // P.Infinite}, ∃ (a : ℕ) (Q : {P : Set ℕ // P.Infinite}) (k : κ),
        a ∈ P.1 ∧ Q.1 ⊆ P.1 ∧ (∀ q ∈ Q.1, a < q) ∧
        ∀ ψ : Fin R → ℕ, StrictMono ψ → (∀ i, ψ i ∈ Q.1) → c (Fin.cons a ψ) = k := by
      rintro ⟨P, hP⟩
      obtain ⟨a, ha⟩ := hP.nonempty
      have hP' : (P \ Set.Iic a).Infinite := hP.sdiff (Set.finite_Iic a)
      obtain ⟨Q, hQ, hQi, k, hk⟩ := ih (fun ψ => c (Fin.cons a ψ)) _ hP'
      exact ⟨a, ⟨Q, hQi⟩, k, ha, fun q hq => (hQ hq).1, fun q hq => not_le.1 (hQ hq).2, hk⟩
    choose a Q k ha hQ hlt hk using step
    let P : ℕ → {P : Set ℕ // P.Infinite} := fun n => Q^[n] ⟨A, hA⟩
    have hP : ∀ n, P (n + 1) = Q (P n) := fun n => Function.iterate_succ_apply' _ _ _
    have hanti : Antitone fun n => (P n).1 := antitone_nat_of_succ_le fun n => by
      rw [hP]
      exact hQ _
    have hmem : ∀ m n, m < n → a (P n) ∈ (Q (P m)).1 := fun m n h => by
      rw [← hP]
      exact hanti (Nat.succ_le_of_lt h) (ha _)
    have hmono : StrictMono fun n => a (P n) := fun m n h => hlt _ _ (hmem m n h)
    obtain ⟨k₀, hk₀⟩ := Finite.exists_infinite_fiber fun n => k (P n)
    rw [Set.infinite_coe_iff] at hk₀
    refine ⟨(fun n => a (P n)) '' ((fun n => k (P n)) ⁻¹' {k₀}), ?_,
      hk₀.image hmono.injective.injOn, k₀, ?_⟩
    · rintro _ ⟨n, -, rfl⟩
      exact hanti (Nat.zero_le n) (ha _)
    · intro ψ hψ hB
      obtain ⟨n, hn, hn'⟩ := hB 0
      have h1 : ψ = Fin.cons (a (P n)) (Fin.tail ψ) := by
        rw [show a (P n) = ψ 0 from hn', Fin.cons_self_tail]
      rw [h1, hk _ (Fin.tail ψ) (fun i j h => hψ (Fin.succ_lt_succ_iff.2 h))]
      · exact hn
      · intro i
        obtain ⟨m, -, hm⟩ := hB i.succ
        have : a (P n) < a (P m) := by
          rw [show a (P n) = ψ 0 from hn', show a (P m) = _ from hm]
          exact hψ (Fin.succ_pos i)
        have := hmem n m (hmono.lt_iff_lt.1 this)
        rwa [show a (P m) = _ from hm] at this

/-- The window of length `r` at the offset `i` in a tuple of length `R`. -/
def win {R r : ℕ} {α : Type*} (z : Fin R → α) (i : ℕ) (h : i + r ≤ R) : Fin r → α :=
  fun p => z ⟨i + p, by omega⟩

variable {V : Type*} [Finite V] {a : V → ℕ} {r R : ℕ}

/-- The infinite form of `exists_equal_windows`. -/
theorem exists_equal_windows_infinite (ha : Function.Injective a) (hR : ∀ v, a v + r ≤ R) (d : ℕ)
    (e : Setoid (Fin r → ℕ)) (he : ∀ z : Fin R → ℕ, StrictMono z →
      ∃ u v, u ≠ v ∧ e (win z (a u) (hR u)) (win z (a v) (hR v))) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ e (fun p => z p) (fun p => z (d + p)) := by
  classical
  -- the colour of a tuple is a pair of offsets with equal windows
  have h0 : ∃ q : V × V, True := by
    obtain ⟨u, v, -⟩ := he (fun i => i) fun i j h => h
    exact ⟨(u, v), trivial⟩
  obtain ⟨q₀, -⟩ := h0
  have hc : ∀ z : Fin R → ℕ, ∃ q : V × V, StrictMono z →
      a q.1 < a q.2 ∧ e (win z (a q.1) (hR _)) (win z (a q.2) (hR _)) := by
    intro z
    by_cases hz : StrictMono z
    · obtain ⟨u, v, huv, h⟩ := he z hz
      rcases lt_or_gt_of_ne (ha.ne huv) with hl | hl
      · exact ⟨(u, v), fun _ => ⟨hl, h⟩⟩
      · exact ⟨(v, u), fun _ => ⟨hl, e.symm h⟩⟩
    · exact ⟨q₀, fun h => absurd h hz⟩
  choose c hc using hc
  obtain ⟨B, -, hB, ⟨u, v⟩, hk⟩ := ramsey R c Set.univ Set.infinite_univ
  have := hB.to_subtype
  let φ : ℕ → ℕ := fun n => Nat.orderEmbeddingOfSet B n
  have hφ : StrictMono φ := fun i j h => (Nat.orderEmbeddingOfSet B).strictMono h
  have hφB : ∀ n, φ n ∈ B := fun n => by
    have := Nat.orderEmbeddingOfSet_range B
    exact this ▸ Set.mem_range_self n
  have key : ∀ s : ℕ → ℕ, StrictMono s → ∀ i, a u ≤ i → a u < a v ∧
      e (fun p => φ (s (i + p))) (fun p => φ (s (i + (a v - a u) + p))) := by
    intro s hs i hi
    have hz : StrictMono fun j : Fin R => φ (s (i - a u + j)) :=
      fun j j' h => hφ (hs (by simpa using h))
    have h1 := hk _ hz fun j => hφB _
    have h2 := hc _ hz
    rw [h1] at h2
    refine ⟨h2.1, ?_⟩
    convert h2.2 using 1
    · funext p
      simp only [win]
      congr 2
      omega
    · funext p
      simp only [win]
      congr 2
      have := h2.1
      dsimp only at this
      omega
  have hlt : a u < a v := (key id strictMono_id (a u) le_rfl).1
  have iter : ∀ s : ℕ → ℕ, StrictMono s → ∀ t, e (fun p => φ (s (a u + p)))
      (fun p => φ (s (a u + t * (a v - a u) + p))) := by
    intro s hs t
    induction t with
    | zero => simpa using e.refl _
    | succ t ih =>
      refine e.trans ih ?_
      have := (key s hs (a u + t * (a v - a u)) (by omega)).2
      rwa [show a u + (t + 1) * (a v - a u) = a u + t * (a v - a u) + (a v - a u) by
        rw [Nat.succ_mul]; omega]
  -- two sequences that agree after position `a u + r`
  let s : ℕ → ℕ → ℕ := fun b n => if n < a u + r then n + b else n + d
  have hs : ∀ b ≤ d, StrictMono (s b) := by
    intro b hb i j h
    simp only [s]
    split_ifs <;> omega
  have h1 := iter (s 0) (hs 0 (Nat.zero_le d)) r
  have h2 := iter (s d) (hs d le_rfl) r
  have hr : r ≤ r * (a v - a u) := Nat.le_mul_of_pos_right r (by omega)
  refine ⟨fun n => φ (a u + n), fun i j h => hφ (by omega), ?_⟩
  have e1 : (fun p : Fin r => φ (s 0 (a u + p))) = fun p : Fin r => φ (a u + p) := by
    funext p
    have := p.2
    simp only [s]
    rw [ite_eq_left (by omega)]
    rfl
  have e2 : (fun p : Fin r => φ (s d (a u + p))) = fun p : Fin r => φ (a u + (d + p)) := by
    funext p
    have := p.2
    simp only [s]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  have e3 : (fun p : Fin r => φ (s 0 (a u + r * (a v - a u) + p))) =
      fun p : Fin r => φ (s d (a u + r * (a v - a u) + p)) := by
    funext p
    simp only [s]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [e1, e3] at h1
  rw [e2] at h2
  exact e.trans h1 (e.symm h2)

/-- For large `N`, an equivalence relation on `r`-tuples that identifies two windows with offsets
`a u ≠ a v` in every increasing `R`-tuple below `N` identifies two windows of an increasing
sequence at the offsets `0` and `d`, with both windows below `N`. -/
theorem exists_equal_windows (ha : Function.Injective a) (hR : ∀ v, a v + r ≤ R) (d : ℕ) :
    ∃ N : ℕ, ∀ e : Setoid (Fin r → ℕ), (∀ z : Fin R → ℕ, StrictMono z → (∀ i, z i < N) →
      ∃ u v, u ≠ v ∧ e (win z (a u) (hR u)) (win z (a v) (hR v))) →
    ∃ z : ℕ → ℕ, StrictMono z ∧ z (d + r) < N ∧ e (fun p => z p) (fun p => z (d + p)) := by
  by_contra hno
  push Not at hno
  choose e he hz using hno
  let U := hyperfilter ℕ
  have hU : ∀ m : ℕ, ∀ᶠ N in (U : Filter ℕ), m < N := fun m =>
    (Nat.hyperfilter_le_atTop) (eventually_gt_atTop m)
  let E : Setoid (Fin r → ℕ) :=
    { r := fun x y => ∀ᶠ N in (U : Filter ℕ), e N x y
      iseqv := ⟨fun x => .of_forall fun N => (e N).refl x,
        fun h => h.mono fun N h => (e N).symm h,
        fun h h' => (h.and h').mono fun N h => (e N).trans h.1 h.2⟩ }
  obtain ⟨z, h1, h2⟩ := exists_equal_windows_infinite ha hR d E (by
    intro z hz
    by_contra hne
    push Not at hne
    have h1 : ∀ q : V × V, ∀ᶠ N in (U : Filter ℕ), q.1 ≠ q.2 →
        ¬ e N (win z (a q.1) (hR _)) (win z (a q.2) (hR _)) := by
      rintro ⟨u, v⟩
      by_cases huv : u = v
      · exact .of_forall fun N h => absurd huv h
      · exact (Ultrafilter.eventually_not.2 (hne u v huv)).mono fun N h _ => h
    have h2 : ∀ᶠ N in (U : Filter ℕ), ∀ i, z i < N := eventually_all.2 fun i => hU (z i)
    obtain ⟨N, h3, h4⟩ := ((eventually_all.2 h1).and h2).exists
    obtain ⟨u, v, huv, h⟩ := he N z hz h4
    exact h3 (u, v) huv h)
  obtain ⟨N, h3, h4⟩ := (Eventually.and h2 (hU (z (d + r)))).exists
  exact hz N z h1 h4 h3

end HomomorphismThresholdPositivity
