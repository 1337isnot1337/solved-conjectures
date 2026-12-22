import Conjectures.LocRamPairs

/-!
# From branches to arbitrary sets

A set of leaves with fewer than `q` branches at each depth holding `H` of its
members has fewer than `4TqH` members. So a merging statement for `q` branches
gives a statement for all sets of that size.
-/

namespace LocRam

open Finset

variable {T : ℕ}

/-- The part of `X` in the branch of `v` at depth `j`. -/
def fibre (X : Finset (Leaf T)) (j : ℕ) (v : Leaf T) : Finset (Leaf T) := {u ∈ X | pre j u = v}

/-- The branches at depth `j` with at least `H` members of `X`. -/
def heavy (X : Finset (Leaf T)) (H j : ℕ) : Finset (Leaf T) :=
  {v ∈ X.image (pre j) | H ≤ #(fibre X j v)}

/-- A branch has two halves. -/
theorem card_children (X S : Finset (Leaf T)) (j : ℕ) (hS : ∀ u ∈ X, pre j u ∈ S) :
    #(X.image (pre (j+1))) ≤ #S*2 := by
  let g (e : Leaf T × Bool) : Leaf T := fun i => if i.1 = j then e.2 else e.1 i
  have : X.image (pre (j+1)) ⊆ (S ×ˢ univ).image g := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨(pre j u, if h : j < T then u ⟨j, h⟩ else false),
      mem_product.mpr ⟨hS u hu, mem_univ _⟩, ?_⟩
    funext i
    simp only [g, pre]
    by_cases h : i.1 = j
    · have : j < T := h ▸ i.2
      have h2 : (⟨j, this⟩ : Fin T) = i := Fin.ext h.symm
      simp [h, h2, this]
    · by_cases h2 : i.1 < j
      · simp [h, h2, show i.1 < j+1 by omega]
      · simp [h, h2, show ¬i.1 < j+1 by omega]
  refine (card_le_card this).trans (card_image_le.trans ?_)
  rw [card_product]; simp

theorem count_heavy (X : Finset (Leaf T)) (T0 : 0 < T) {q H : ℕ} (q0 : 0 < q) (H0 : 0 < H)
    (hq : ∀ j < T, #(heavy X H (j+1)) < q) : #X < 4*T*q*H := by
  have big : H ≤ 4*T*q*H := Nat.le_mul_of_pos_left _ (by positivity)
  by_cases hX : #X < H
  · exact hX.trans_le big
  rw [not_lt] at hX
  let R (j : ℕ) := {u ∈ X | pre j u ∈ heavy X H j}
  have hh (j) (hj : j ≤ T) : #(heavy X H j) ≤ q := by
    rcases j with _ | j
    · refine (card_le_one.mpr fun u hu v hv => ?_).trans q0
      obtain ⟨u', -, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
      obtain ⟨v', -, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
      funext i; simp [pre]
    · exact (hq j (by omega)).le
  have hR0 : R 0 = X := by
    refine filter_true_of_mem fun u hu => mem_filter.mpr ⟨mem_image_of_mem _ hu, ?_⟩
    have : fibre X 0 (pre 0 u) = X := filter_true_of_mem fun v _ => by
      funext i; simp [pre]
    rwa [this]
  have step (j) (hj : j < T) : #(R j) ≤ #(R (j+1))+2*q*H := by
    let L := {u ∈ R j | u ∉ R (j+1)}
    have h1 : #(R j) ≤ #(R (j+1))+#L := by
      rw [← card_filter_add_card_filter_not (s := R j) fun u => u ∈ R (j+1)]
      exact Nat.add_le_add_right (card_le_card fun u hu => (mem_filter.mp hu).2) _
    have h2 : #L ≤ H*#(L.image (pre (j+1))) := by
      refine card_le_mul_card_image _ _ fun v hv => ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
      have huX := (mem_filter.mp hu1).1
      have h3 : ¬H ≤ #(fibre X (j+1) (pre (j+1) u)) := fun h => hu2 (mem_filter.mpr
        ⟨huX, mem_filter.mpr ⟨mem_image_of_mem _ huX, h⟩⟩)
      refine le_trans (card_le_card fun u' hu' => ?_) (not_le.mp h3).le
      obtain ⟨h4, h5⟩ := mem_filter.mp hu'
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h4).1).1, h5⟩
    have h3 : #(L.image (pre (j+1))) ≤ #(heavy X H j)*2 :=
      card_children L _ j fun u hu => (mem_filter.mp (mem_filter.mp hu).1).2
    have h4 := hh j hj.le
    calc #(R j) ≤ _ := h1
      _ ≤ #(R (j+1))+H*(q*2) := Nat.add_le_add_left
          (h2.trans (Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_right _ h4)))) _
      _ = _ := by ring
  have tel (j) (hj : j ≤ T) : #X ≤ #(R j)+j*(2*q*H) := by
    induction j with
    | zero => rw [hR0]; omega
    | succ j ih =>
      have := ih (by omega); have := step j (by omega)
      rw [add_mul, one_mul]; omega
  have hRT : #(R T) ≤ q := by
    refine le_trans (card_le_card_of_injOn id (fun u hu => ?_) fun u _ v _ h => h) (hh T le_rfl)
    have := (mem_filter.mp hu).2
    rwa [pre_self le_rfl] at this
  have h1 := tel T le_rfl
  have h2 : 2*q ≤ T*(2*q*H) := by
    calc 2*q = 1*(2*q*1) := by ring
      _ ≤ T*(2*q*H) := Nat.mul_le_mul T0 (Nat.mul_le_mul_left _ H0)
  calc #X < T*(2*q*H)+T*(2*q*H) := by omega
    _ = 4*T*q*H := by ring

/-- A property of sets that holds inside the union of any `q` heavy branches
holds inside every set with `4TqH` members. -/
theorem of_branches {P : Finset (Leaf T) → Prop} (T0 : 0 < T) {q H : ℕ} (q0 : 0 < q) (H0 : 0 < H)
    (X : Finset (Leaf T)) (hX : 4*T*q*H ≤ #X)
    (hP : ∀ j < T, ∀ b : Fin q → Leaf T,
      (∀ i i', pre (j+1) (b i) = pre (j+1) (b i') → i = i') →
      (∀ i, H ≤ #(fibre X (j+1) (pre (j+1) (b i)))) → ∃ S ⊆ X, P S) : ∃ S ⊆ X, P S := by
  by_contra hc
  refine (count_heavy X T0 q0 H0 fun j hj => ?_).not_ge hX
  by_contra! hl
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq hl
  let e := (B.equivFinOfCardEq hBc).symm
  have he (i) : pre (j+1) (e i).1 = (e i).1 := by
    obtain ⟨u, -, hu⟩ := mem_image.mp (mem_filter.mp (hB (e i).2)).1
    rw [← hu, pre_pre le_rfl]
  refine hc (hP j hj (fun i => (e i).1) (fun i i' h => ?_) fun i => ?_)
  · rw [he, he] at h; exact e.injective (Subtype.ext h)
  · rw [he]; exact (mem_filter.mp (hB (e i).2)).2

/-- Every set of `M` leaves has a clique of order `a` in colour `c`. -/
def Good (x : Coin T → Bool) (c : Bool) (a M : ℕ) : Prop :=
  ∀ S : Finset (Leaf T), M ≤ #S → ∃ A ⊆ S, #A = a ∧ Mono (T+1) x c A

theorem good_one (x : Coin T → Bool) (c : Bool) : Good x c 1 1 := fun S hS => by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq hS
  refine ⟨A, hA, hc, fun u hu v hv huv => absurd ?_ huv⟩
  exact card_le_one.mp hc.le u hu v hv

theorem good_four {x : Coin T → Bool} {c : Bool} {q h a m s M : ℕ} (T0 : 0 < T) (q0 : 0 < q)
    (M0 : 0 < M) (hM : Good x c a M) (hgood : ∀ j < T, FourGood x (T+1) j q h c)
    {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (hz : q*(Real.exp (z*a)/2^(h+1))+(q:ℝ)^2*Real.exp (-(z^2*(m+1 : ℕ))) < 1)
    (hs : s+24*m ≤ 4*a) : Good x c s (4*T*q*M) := by
  intro X hX
  refine of_branches T0 q0 M0 X hX fun j hj b hb hH => ?_
  choose A hA hAa hAm using fun i => hM _ (hH i)
  obtain ⟨S, hS, h1, h2⟩ := four_merge (hgood j hj) b hb A (fun i => ⟨hAa i, hAm i, fun v hv =>
    (mem_filter.mp (hA i hv)).2⟩) z0 z1 hz hs
  refine ⟨S, hS.trans (biUnion_subset.mpr fun i _ => (hA i).trans (filter_subset _ _)), h1, h2⟩

theorem good_two {x : Coin T → Bool} {c : Bool} {q h a s D H M k : ℕ} {β θ : ℝ} (T0 : 0 < T)
    (q0 : 0 < q) (H0 : 0 < H) (hM : Good x c a M) (hgood : ∀ j < T, TwoGood x T j q h c)
    (hsurv : Survive x c a D H β) (t1 : θ ≤ 1) (hθ : (q:ℝ)^2*(1-θ)^(h+1) < 1) (hk : M+k*a ≤ H)
    (hD : D+2*θ*H ≤ k) (hMb : 4*M ≤ β*H) (hs : s ≤ 2*a) : Good x c s (4*T*q*H) := by
  intro X hX
  refine of_branches T0 q0 H0 X hX fun j hj b hb hH => ?_
  choose Y hY hYc using fun i => exists_subset_card_eq (hH i)
  obtain ⟨S, hS, h1, h2⟩ := two_merge (hgood j hj) hsurv hM b hb Y hYc H0
    (fun i v hv => (mem_filter.mp (hY i hv)).2) t1 hθ hk hD hMb hs
  refine ⟨S, hS.trans (biUnion_subset.mpr fun i _ => (hY i).trans (filter_subset _ _)), h1, h2⟩

end LocRam
