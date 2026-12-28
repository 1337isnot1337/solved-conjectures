import Conjectures.ListColourUniversal.Sparse
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Lattice.Nat

/-!
# Attached cliques

In a `d`-choosable graph, all `d`-cliques that are attached to a set `A` of `m` vertices, one
neighbour in `A` for every vertex of the clique, lie in a set of `O(m)` vertices.
-/

namespace ListColourUniversal

open Finset

universe u

variable {V : Type*}

/-- `x` lists the vertices of a clique attached to `A`: the `d` vertices `x i` are pairwise
adjacent, lie outside `A`, and each has a neighbour in `A`. -/
def IsAttached (G : SimpleGraph V) (A : Finset V) {d : ℕ} (x : Fin d → V) : Prop :=
  (∀ i j, i ≠ j → G.Adj (x i) (x j)) ∧ ∀ i, x i ∉ A ∧ ∃ a ∈ A, G.Adj (x i) a

lemma IsAttached.injective {G : SimpleGraph V} {A : Finset V} {d : ℕ} {x : Fin d → V}
    (h : IsAttached G A x) : Function.Injective x := fun i j hij => by
  by_contra hne
  exact (h.1 i j hne).ne hij

/-- The proportion of functions with `d` prescribed values. -/
lemma card_prescribed {T C : Type*} [Fintype T] [Fintype C] [DecidableEq T] [DecidableEq C] {d : ℕ}
    (g : Fin d → T) (c : Fin d → C) (hgc : ∀ i j, g i = g j → c i = c j) :
    Fintype.card C ^ Fintype.card T ≤
      Fintype.card C ^ d * #{τ : T → C | ∀ i, τ (g i) = c i} := by
  classical
  let F : (T → C) → (Fin d → C) × (T → C) := fun τ =>
    (τ ∘ g, fun t => if h : ∃ i, g i = t then c h.choose else τ t)
  have hF : ∀ τ ∈ (univ : Finset (T → C)), F τ ∈
      (univ : Finset (Fin d → C)) ×ˢ (univ.filter fun τ : T → C => ∀ i, τ (g i) = c i) := by
    intro τ _
    simp only [mem_product, mem_univ, true_and, mem_filter, F]
    intro i
    have h : ∃ j, g j = g i := ⟨i, rfl⟩
    rw [dite_eq_left h]
    exact hgc _ _ h.choose_spec
  have hinj : Set.InjOn F (univ : Finset (T → C)) := by
    intro τ _ σ _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    funext t
    by_cases ht : ∃ i, g i = t
    · obtain ⟨i, rfl⟩ := ht
      exact congrFun h1 i
    · have := congrFun h2 t
      simpa only [F, dite_eq_right ht] using this
  have := card_le_card_of_injOn F hF hinj
  rwa [card_product, card_univ, card_univ, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin] at this

lemma pair_injective (a : ℕ) : Function.Injective (Nat.pair a) := fun _ _ h =>
  (Nat.pair_eq_pair.1 h).2

/-- The counting step of the claim, once the classes `τ` are fixed and all `k` are good. The colours
are pairs of a class and a number: the class is `τ w` for the list of `w ∈ A ∪ Y`, where `d` is the
class of the neighbours in `A`, and the class `d + 1` consists of the common colours `R`. -/
lemma card_good_lt {d : ℕ} (hd : 1 ≤ d) {K₀ : ℕ}
    (hK₀ : d * (d ^ d - 1) ^ K₀ < (d ^ d) ^ K₀) {G : SimpleGraph V} (hG : Choosable G d)
    [DecidableEq V] {A Y : Finset V} (hA : A.Nonempty) {κ : Type*} [Fintype κ]
    (x a : κ → Fin d → V) (hx : ∀ k, IsAttached G A (x k))
    (ha : ∀ k i, a k i ∈ A ∧ G.Adj (x k i) (a k i))
    (hne : ∀ k, ∃ i, x k i ∉ Y)
    (hdisj : ∀ k l i j, x k i ∉ Y → x k i = x l j → k = l)
    (τ : V → ℕ) (hτY : ∀ k i, x k i ∈ Y → τ (x k i) = i)
    (hτA : ∀ k i, x k i ∉ Y → τ (a k i) = d) :
    Fintype.card κ < K₀ * #(A ∪ Y) := by
  classical
  by_contra! hcon
  let Z : κ → Finset V := fun k => (univ.image (x k)) \ Y
  have hZ : ∀ {k v}, v ∈ Z k ↔ ∃ i, x k i = v ∧ v ∉ Y := by
    intro k v; simp [Z]
  let I : κ → Finset (Fin d) := fun k => univ.filter fun i => x k i ∉ Y
  let J : κ → Finset (Fin d) := fun k => univ.filter fun i => x k i ∈ Y
  have hIJ : ∀ k, #(J k) + #(I k) = d := fun k => by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) fun i => x k i ∈ Y
    rwa [card_univ, Fintype.card_fin] at this
  have hI : ∀ k, 0 < #(I k) := fun k =>
    card_pos.2 ⟨(hne k).choose, mem_filter.2 ⟨mem_univ _, (hne k).choose_spec⟩⟩
  let idx : κ → V → Fin d := fun k v => if h : ∃ i, x k i = v then h.choose else ⟨0, hd⟩
  have hidx : ∀ k i, idx k (x k i) = i := fun k i => by
    have h : ∃ j, x k j = x k i := ⟨i, rfl⟩
    simp only [idx, dite_eq_left h]
    exact (hx k).injective h.choose_spec
  let ℓ : κ → (Fin d → Fin d) → V → Finset ℕ := fun k γ v =>
    ((J k).image fun i : Fin d => Nat.pair i (γ i)) ∪ ({Nat.pair d (γ (idx k v))} ∪
      (range (#(I k) - 1)).image (Nat.pair (d + 1)))
  refine not_choosable_of_blocked (G := G) (d := d) (A ∪ Y) Z ?_ ?_
    (fun v => (range d).image (Nat.pair (τ v))) ?_ ℓ ?_ ?_ ?_ hG
  · intro k z hz hzW
    obtain ⟨i, rfl, hi⟩ := hZ.1 hz
    rcases mem_union.1 hzW with h | h
    · exact ((hx k).2 i).1 h
    · exact hi h
  · intro k l z hz hz'
    obtain ⟨i, rfl, hi⟩ := hZ.1 hz
    obtain ⟨j, hj, -⟩ := hZ.1 hz'
    exact hdisj k l i j hi hj.symm
  · intro v
    rw [card_image_of_injective _ (pair_injective _), card_range]
  · intro k γ v _
    have h1 : #((J k).image fun i : Fin d => Nat.pair i (γ i)) = #(J k) :=
      card_image_of_injective _ fun i j h => Fin.ext (Nat.pair_eq_pair.1 h).1
    have h2 : #((range (#(I k) - 1)).image (Nat.pair (d + 1))) = #(I k) - 1 := by
      rw [card_image_of_injective _ (pair_injective _), card_range]
    rw [card_union_of_disjoint, card_union_of_disjoint, h1, h2, card_singleton]
    · have := hIJ k; have := hI k; omega
    · rw [disjoint_singleton_left]
      intro h
      obtain ⟨j, -, hj⟩ := mem_image.1 h
      have := (Nat.pair_eq_pair.1 hj).1
      omega
    · rw [disjoint_left]
      intro c hc hc'
      obtain ⟨i, -, rfl⟩ := mem_image.1 hc
      have hi := i.2
      rcases mem_union.1 hc' with h | h
      · have := (Nat.pair_eq_pair.1 (mem_singleton.1 h)).1
        omega
      · obtain ⟨j, -, hj⟩ := mem_image.1 h
        have := (Nat.pair_eq_pair.1 hj).1
        omega
  · intro k f hf
    have hfd : ∀ w ∈ A ∪ Y, ∃ j : Fin d, f w = Nat.pair (τ w) j := fun w hw => by
      obtain ⟨j, hj, hjw⟩ := mem_image.1 (hf w hw)
      exact ⟨⟨j, mem_range.1 hj⟩, hjw.symm⟩
    let p : Fin d → V := fun i => if x k i ∈ Y then x k i else a k i
    have hp : ∀ i, p i ∈ A ∪ Y := fun i => by
      by_cases h : x k i ∈ Y
      · simp [p, h]
      · simp [p, h, (ha k i).1]
    choose γ hγ using fun i => hfd (p i) (hp i)
    refine ⟨γ, fun g hg hgZ => ?_⟩
    have hR : ∀ i ∈ I k, g (x k i) ∈ (range (#(I k) - 1)).image (Nat.pair (d + 1)) := by
      intro i hi
      have hiY : x k i ∉ Y := (mem_filter.1 hi).2
      have h := hgZ (x k i) (hZ.2 ⟨i, rfl, hiY⟩)
      rcases mem_union.1 h with h | h
      · exfalso
        obtain ⟨j, hj, hjg⟩ := mem_image.1 h
        have hjY : x k j ∈ Y := (mem_filter.1 hj).2
        have h1 : f (x k j) = Nat.pair j (γ j) := by
          have := hγ j
          simpa only [p, ite_eq_left hjY, hτY k j hjY] using this
        refine g.valid ((hx k).1 i j fun hij => hiY (hij ▸ hjY)) ?_
        rw [← hjg, ← h1, hg _ (mem_union_right _ hjY)]
      · rcases mem_union.1 h with h | h
        · exfalso
          rw [hidx, mem_singleton] at h
          have h1 : f (a k i) = Nat.pair d (γ i) := by
            have := hγ i
            simpa only [p, ite_eq_right hiY, hτA k i hiY] using this
          refine g.valid (ha k i).2 ?_
          rw [h, ← h1, hg _ (mem_union_left _ (ha k i).1)]
        · exact h
    have hinj : Set.InjOn (fun i => g (x k i)) (I k) := fun i _ j _ hij => by
      by_contra hne
      exact g.valid ((hx k).1 i j hne) hij
    have := card_le_card_of_injOn (fun i => g (x k i)) hR hinj
    rw [card_image_of_injective _ (pair_injective _), card_range] at this
    have := hI k
    omega
  · have hW : #(A ∪ Y) ≠ 0 := by
      have := card_pos.2 (hA.mono (subset_union_left (s₂ := Y)))
      omega
    rw [Fintype.card_fun, Fintype.card_fin]
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hcon
    have hq : 0 < d ^ d := by positivity
    rw [he, pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
    calc _ ≤ (d * (d ^ d - 1) ^ K₀) ^ #(A ∪ Y) * (d ^ d) ^ e := by
          gcongr; omega
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hK₀ hW) (by positivity)

/-- **The claim in Lemma 2.** Attached cliques that are pairwise disjoint outside `Y`, and not
contained in `Y`, are few. -/
lemma exists_claim_const {d : ℕ} (hd : 1 ≤ d) : ∃ K, ∀ {V : Type u} {G : SimpleGraph V},
    Choosable G d → ∀ (A Y : Finset V), A.Nonempty → Disjoint A Y →
    ∀ F : Finset (Fin d → V), (∀ x ∈ F, IsAttached G A x) → (∀ x ∈ F, ∃ i, x i ∉ Y) →
    (∀ x ∈ F, ∀ y ∈ F, ∀ i j, x i ∉ Y → x i = y j → x = y) → #F ≤ K * (#A + #Y) := by
  classical
  obtain ⟨K₀, hK₀⟩ := exists_mul_pow_lt d (d ^ d) (Nat.one_le_pow _ _ hd)
  refine ⟨(d + 1) ^ d * K₀, fun {V G} hG A Y hA hAY F hF hFne hFd => ?_⟩
  have hVne : Nonempty V := ⟨hA.choose⟩
  choose! a ha using fun (x : Fin d → V) (hx : x ∈ F) => fun i => ((hF x hx).2 i).2
  let W := A ∪ Y
  let g : F → Fin d → W := fun x i => if h : x.1 i ∈ Y then ⟨x.1 i, mem_union_right _ h⟩ else
    ⟨a x.1 i, mem_union_left _ (ha x.1 x.2 i).1⟩
  let c : F → Fin d → Fin (d + 1) := fun x i => if x.1 i ∈ Y then i.castSucc else Fin.last d
  have hgc : ∀ x i j, g x i = g x j → c x i = c x j := by
    intro x i j h
    have hdis : ∀ i j, x.1 i ∈ Y → x.1 i ≠ a x.1 j := fun i j h1 h2 =>
      disjoint_left.1 hAY (ha x.1 x.2 j).1 (h2 ▸ h1)
    have h := congrArg Subtype.val h
    by_cases hi : x.1 i ∈ Y <;> by_cases hj : x.1 j ∈ Y
    · simp only [g, hi, hj, dite_true] at h
      rw [(hF x.1 x.2).injective h]
    · simp only [g, hi, hj, dite_true, dite_false] at h
      exact absurd h (hdis i j hi)
    · simp only [g, hi, hj, dite_true, dite_false] at h
      exact absurd h.symm (hdis j i hj)
    · simp only [c, hi, hj, ite_false]
  obtain ⟨τ, hτ⟩ : ∃ τ : W → Fin (d + 1),
      #F ≤ (d + 1) ^ d * #{x : F | ∀ i, τ (g x i) = c x i} := by
    by_contra! hcon
    have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset (W → Fin (d + 1))))
      univ_nonempty fun τ _ => hcon τ
    have hle : ∑ _τ : W → Fin (d + 1), #F ≤
        ∑ τ : W → Fin (d + 1), (d + 1) ^ d * #{x : F | ∀ i, τ (g x i) = c x i} := by
      rw [← mul_sum]
      simp_rw [card_filter]
      rw [sum_comm, mul_sum]
      calc ∑ _τ : W → Fin (d + 1), #F = ∑ _x : F, (d + 1) ^ Fintype.card W := by
            simp [mul_comm]
        _ ≤ _ := by
            refine sum_le_sum fun x _ => ?_
            rw [← card_filter]
            simpa using card_prescribed (g x) (c x) (hgc x)
    omega
  have hlt : Fintype.card {x : F // ∀ i, τ (g x i) = c x i} < K₀ * #(A ∪ Y) := by
    refine card_good_lt hd (hK₀ K₀ le_rfl) hG hA (fun x => x.1.1) (fun x => a x.1.1)
      (fun x => hF _ x.1.2) (fun x i => ha _ x.1.2 i) (fun x => hFne _ x.1.2)
      (fun x y i j h1 h2 => Subtype.ext (Subtype.ext (hFd _ x.1.2 _ y.1.2 i j h1 h2)))
      (fun v => if h : v ∈ W then (τ ⟨v, h⟩ : ℕ) else 0) (fun x i h => ?_) (fun x i h => ?_)
    · have h1 := x.2 i
      simp only [g, c, h, dite_true, ite_true] at h1
      rw [dite_eq_left (mem_union_right _ h), h1, Fin.val_castSucc]
    · have h1 := x.2 i
      simp only [g, c, h, dite_false, ite_false] at h1
      rw [dite_eq_left (mem_union_left _ (ha _ x.1.2 i).1), h1, Fin.val_last]
  rw [Fintype.card_subtype, card_union_of_disjoint hAY] at hlt
  calc #F ≤ _ := hτ
    _ ≤ (d + 1) ^ d * (K₀ * (#A + #Y)) := Nat.mul_le_mul_left _ hlt.le
    _ = _ := by ring

/-- One step of the construction of `X*`: add a maximal family of attached cliques. -/
lemma exists_extend {d K : ℕ} {G : SimpleGraph V} {A : Finset V}
    (hK : ∀ Y : Finset V, Disjoint A Y → ∀ F : Finset (Fin d → V), (∀ x ∈ F, IsAttached G A x) →
      (∀ x ∈ F, ∃ i, x i ∉ Y) → (∀ x ∈ F, ∀ y ∈ F, ∀ i j, x i ∉ Y → x i = y j → x = y) →
      #F ≤ K * (#A + #Y)) (Y : Finset V) (hAY : Disjoint A Y) :
    ∃ Y', Y ⊆ Y' ∧ Disjoint A Y' ∧ #Y' ≤ #Y + d * (K * (#A + #Y)) ∧
      ∀ x : Fin d → V, IsAttached G A x → (∃ i, x i ∉ Y) → ∃ i, x i ∈ Y' ∧ x i ∉ Y := by
  classical
  let P : Finset (Fin d → V) → Prop := fun F => (∀ x ∈ F, IsAttached G A x) ∧
    (∀ x ∈ F, ∃ i, x i ∉ Y) ∧ (∀ x ∈ F, ∀ y ∈ F, ∀ i j, x i ∉ Y → x i = y j → x = y)
  have hP : ∀ F, P F → #F ≤ K * (#A + #Y) := fun F hF => hK Y hAY F hF.1 hF.2.1 hF.2.2
  let N : Set ℕ := {n | ∃ F, P F ∧ #F = n}
  have hN : N.Nonempty := ⟨0, ∅, ⟨by simp, by simp, by simp⟩, rfl⟩
  have hNb : BddAbove N := ⟨_, by rintro _ ⟨F, hF, rfl⟩; exact hP F hF⟩
  obtain ⟨F, hF, hFn⟩ := Nat.sSup_mem hN hNb
  have hmax : ∀ F', P F' → #F' ≤ #F := fun F' h => hFn ▸ le_csSup hNb ⟨F', h, rfl⟩
  refine ⟨Y ∪ F.biUnion fun x => univ.image x, subset_union_left, ?_, ?_, fun x hx hxY => ?_⟩
  · rw [disjoint_union_right, disjoint_biUnion_right]
    refine ⟨hAY, fun x hx => ?_⟩
    rw [disjoint_right]
    intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact ((hF.1 x hx).2 i).1
  · refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine (card_biUnion_le_card_mul F _ d fun x _ => ?_).trans ?_
    · exact card_image_le.trans (by simp)
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP F hF)
  · by_cases h : ∃ y ∈ F, ∃ i j, x i ∉ Y ∧ x i = y j
    · obtain ⟨y, hy, i, j, hi, hij⟩ := h
      exact ⟨i, mem_union_right _ (mem_biUnion.2 ⟨y, hy, mem_image.2 ⟨j, mem_univ _, hij.symm⟩⟩),
        hi⟩
    · exfalso
      push Not at h
      have hxF : x ∉ F := fun hxF => h x hxF _ _ hxY.choose_spec rfl
      have := hmax (insert x F) ⟨?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hxF] at this
        omega
      · simpa using ⟨hx, hF.1⟩
      · simpa using ⟨hxY, hF.2.1⟩
      · intro y hy z hz i j hi hij
        rcases mem_insert.1 hy with rfl | hy' <;> rcases mem_insert.1 hz with rfl | hz'
        · rfl
        · exact absurd hij (h z hz' i j hi)
        · exact absurd hij.symm (h y hy' j i (hij ▸ hi))
        · exact hF.2.2 y hy' z hz' i j hi hij

/-- **Lemma 2.** For every `d ≥ 1` there is a constant `C₁` such that for every nonempty finite set
`A` of vertices of a `d`-choosable graph some set of at most `C₁ |A|` vertices outside `A` contains
all attached `d`-cliques. -/
theorem exists_attached_const {d : ℕ} (hd : 1 ≤ d) : ∃ C₁, ∀ {V : Type u} {G : SimpleGraph V},
    Choosable G d → ∀ A : Finset V, A.Nonempty →
    ∃ X : Finset V, Disjoint A X ∧ #X ≤ C₁ * #A ∧
      ∀ x : Fin d → V, IsAttached G A x → ∀ i, x i ∈ X := by
  classical
  obtain ⟨K, hK⟩ := exists_claim_const.{u} hd
  have step : ∀ j, ∃ C, ∀ {V : Type u} {G : SimpleGraph V}, Choosable G d → ∀ A : Finset V,
      A.Nonempty → ∃ Y : Finset V, Disjoint A Y ∧ #Y ≤ C * #A ∧
      ∀ x : Fin d → V, IsAttached G A x → (∀ i, x i ∈ Y) ∨ j ≤ #{i | x i ∈ Y} := by
    intro j
    induction j with
    | zero => exact ⟨0, fun {V G} hG A hA => ⟨∅, by simp, by simp, fun x _ => Or.inr (by simp)⟩⟩
    | succ j ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨C + d * (K * (1 + C)), fun {V G} hG A hA => ?_⟩
      obtain ⟨Y, hAY, hY, hYx⟩ := hC hG A hA
      obtain ⟨Y', hYY', hAY', hY', hYx'⟩ := exists_extend (fun Y h => hK hG A Y hA h) Y hAY
      refine ⟨Y', hAY', ?_, fun x hx => ?_⟩
      · calc #Y' ≤ #Y + d * (K * (#A + #Y)) := hY'
          _ ≤ C * #A + d * (K * (#A + C * #A)) := by gcongr
          _ = _ := by ring
      · rcases hYx x hx with h | h
        · exact Or.inl fun i => hYY' (h i)
        · by_cases hxY : ∃ i, x i ∉ Y
          · obtain ⟨i, hi, hiY⟩ := hYx' x hx hxY
            refine Or.inr (h.trans_lt (card_lt_card ?_))
            refine ⟨fun k hk => ?_, fun hsub => ?_⟩
            · simp only [mem_filter, mem_univ, true_and] at hk ⊢
              exact hYY' hk
            · have := hsub (mem_filter.2 ⟨mem_univ i, hi⟩)
              exact hiY (mem_filter.1 this).2
          · push Not at hxY
            exact Or.inl fun i => hYY' (hxY i)
  obtain ⟨C, hC⟩ := step d
  refine ⟨C, fun {V G} hG A hA => ?_⟩
  obtain ⟨Y, hAY, hY, hYx⟩ := hC hG A hA
  refine ⟨Y, hAY, hY, fun x hx i => ?_⟩
  rcases hYx x hx with h | h
  · exact h i
  · have : ({i | x i ∈ Y} : Finset (Fin d)) = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) (by simpa using h))
    have hi := mem_univ i
    rw [← this] at hi
    exact (mem_filter.1 hi).2

end ListColourUniversal
