import GrekosHeightAnchor
import GrekosHeightRows

/-!
# Clipping, guarded completions and the opposite height

The same forced long row controls both the joint weight and the actual
range of the complementary tuple. Construct the two lists of anchors,
then the two capacity vectors, before either digit selection.
-/

namespace GrekosHeight
open Finset
open scoped Pointwise

variable {m C p B d L : ℕ} {s : Scale m C}

/-- The row is anchored at an unchanged nominal endpoint or at a
split of the opposite boundary. -/
def Placed (r : Resolution s) (l u base : Fin m → Endpoint) (e : Endpoint)
    (R : Fin m → ℤ) (z : Fin m → ℕ) : Prop :=
  (∀ i, (z i : ℤ) = (base i).val s) ∨
  ∃ a : Fin m → Anchor, Split r l u e R a ∧ ∀ i, (z i : ℤ) = (a i).val r

private theorem place (r : Resolution s) (l u base : Fin m → Endpoint) (h : Profile s l u)
    (legal : ∀ i, 0 ≤ (l i).val s) (nonneg : ∀ i, 0 ≤ (base i).val s)
    (e : Endpoint) (small : e.Small m)
    (joint : (aggregate l).weight + (aggregate u).weight + e.weight ≤ (m-3)*C)
    (R : Fin m → ℤ) (tiny : ∀ i, |R i| ≤ r.D) (zero : ∑ i, R i = 0)
    (n : ℤ) (inside : n ∈ Set.Icc ((aggregate l).val s) ((aggregate u).val s))
    (pick : n = (aggregate base).val s ∨ n = s.K - e.val s) :
    ∃ z : Fin m → ℕ, ↑(∑ i, z i) = n ∧ Placed r l u base e R z := by
  rcases pick with rfl | rfl
  · refine ⟨fun i => ((base i).val s).toNat, ?_, .inl (fun i => Int.toNat_of_nonneg (nonneg i))⟩
    rw [Nat.cast_sum, aggregate_val]
    exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (nonneg i)
  obtain ⟨a,h⟩ := displaced_anchors r l u h e small joint inside R tiny zero
  have valid (i) : (((a i).val r).toNat : ℤ) = (a i).val r := by
    have := (h.2.2.2.2 i).1
    have := legal i
    have := s.pos
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨fun i => ((a i).val r).toNat, ?_, .inr ⟨a,h,valid⟩⟩
  rw [Nat.cast_sum, ← h.1]
  exact sum_congr rfl fun i _ => valid i

private theorem coarse_le_leading (r : Resolution s) : s.H ≤ s.G := by
  have mid := le_mul_of_one_le_left (s.pos.le.trans s.coarse) (show (1 : ℤ) ≤ C+6 by omega)
  have h := s.coarse.trans (mid.trans r.large)
  rw [r.leading]
  exact h.trans (le_mul_of_one_le_left (s.pos.le.trans h) (by have := r.positive.1; omega))

private theorem reserved (r : Resolution s) (l u : Fin m → Endpoint)
    (legal : ∀ i, 0 ≤ (l i).val s ∧ (l i).val s + 10*s.G ≤ (u i).val s)
    (height : s.H = (↑(B^d) : ℤ))
    {a b : Endpoint} {R₁ R₂ : Fin m → ℤ} {z v : Fin m → ℕ}
    (lo : Placed r l u l b R₁ z) (hi : Placed r l u u a R₂ v) :
    (∀ i, ((l i).val s).toNat ≤ z i ∧ z i + (B^d-1) ≤ ((u i).val s).toNat) ∧
    (∀ i, ((l i).val s).toNat + (B^d-1) ≤ v i ∧ v i ≤ ((u i).val s).toNat) := by
  have hg := coarse_le_leading r
  constructor
  · intro i
    have := legal i
    rcases lo with same | ⟨q,split,atQ⟩
    · have := same i; omega
    have := split.2.2.2.2 i
    have := atQ i
    omega
  intro i
  have := legal i
  rcases hi with same | ⟨q,split,atQ⟩
  · have := same i; omega
  have := split.2.2.2.2 i
  have := atQ i
  omega

/-- For any nonempty intersection, construct both rows, including the
anchors. Every completed height belongs to the intersection and admits
the opposite height from the same complementary tuple. -/
theorem guarded_cover (r : Resolution s) (pos : 0 < B) (height : s.H = (↑(B^d) : ℤ))
    (limit : s.L = L) {x y : Tuple p} (rows : Forced m x y) (arity : p+1 = m)
    (cx : x.Bounded C) (cy : y.Bounded C) (l u : Fin m → Endpoint) (profile : Profile s l u)
    (legal : ∀ i, 0 ≤ (l i).val s ∧ (l i).val s + 10*s.G ≤ (u i).val s)
    (row : x.Inherits ((aggregate l).weight + (aggregate u).weight))
    (a b : Endpoint) (lo : y.Inherits a.weight) (hi : y.Inherits b.weight)
    (ha : a.Small m) (hb : b.Small m) (S : Fin p → Set ℕ) (f g : Fin p → ℕ)
    (bounds : ∀ i, S i ⊆ Set.Icc (f i) (g i)) (ends : ∀ i, f i ∈ S i ∧ g i ∈ S i)
    (cap : ∀ i, g i ≤ L) (full : ∀ i ∈ y.full, S i = Set.Icc 0 L)
    (first : a.val s = ↑(∑ i, f i)) (last : b.val s = ↑(∑ i, g i))
    (R₁ R₂ : Fin m → ℤ) (tiny₁ : ∀ i, |R₁ i| ≤ r.D) (zero₁ : ∑ i, R₁ i = 0)
    (tiny₂ : ∀ i, |R₂ i| ≤ r.D) (zero₂ : ∑ i, R₂ i = 0)
    (meets : max ((aggregate l).val s) (s.K - b.val s) ≤
      min ((aggregate u).val s) (s.K - a.val s)) :
    let e₁ := max ((aggregate l).val s) (s.K - b.val s)
    let e₂ := min ((aggregate u).val s) (s.K - a.val s)
    4*m*s.H ≤ s.margin ∧ e₁ + s.margin ≤ e₂ ∧
    ∃ z v t q : Fin m → ℕ, ↑(∑ i, z i) = e₁ ∧ ↑(∑ i, v i) = e₂ ∧
      Placed r l u l b R₁ z ∧ Placed r l u u a R₂ v ∧
      (∑ i, t i) = (e₂.toNat-e₁.toNat)/(2*B^d) ∧
      (∑ i, q i) = (e₂.toNat-e₁.toNat)/(2*B^d) ∧
      ∀ sel sel' : ℕ → Fin m,
        (∀ i, lowerRow B d z t sel i ⊆ Set.Icc ((l i).val s).toNat ((u i).val s).toNat ∧
          upperRow B d v q sel' i ⊆ Set.Icc ((l i).val s).toNat ((u i).val s).toNat) ∧
        let completed := (∑ i, lowerRow B d z t sel i) ∪ (∑ i, upperRow B d v q sel' i)
        completed = Set.Icc e₁.toNat e₂.toNat ∧
        ∀ n ∈ completed, ∃ w : Fin p → ℕ, (∀ i, w i ∈ S i) ∧ (n : ℤ) + ↑(∑ i, w i) = s.K := by
  intro e₁ e₂
  obtain ⟨twice,supply⟩ := complementary_heights rows arity bounds ends cap full
  have nominal : (aggregate l).val s + 10*m*s.G ≤ (aggregate u).val s := by
    have h := sum_le_sum (s := univ) fun i _ => (legal i).2
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [aggregate_val, aggregate_val, show 10*m*s.G = m*(10*s.G) by ring]
    exact h
  obtain ⟨strong,width⟩ := clipped_width s rows arity cx cy _ _ a b row lo hi
    (aggregate_small l profile.smallL) (aggregate_small u profile.smallU) ha hb
    nominal (by omega) meets
  have nonneg (i) := (legal i).1
  have upper (i) : 0 ≤ (u i).val s := by
    have := legal i
    have := coarse_le_leading r
    have := s.pos
    omega
  obtain ⟨z,low,left⟩ := place r l u l profile nonneg nonneg b hb
    (joint_bound rows arity cx cy row hi)
    R₁ tiny₁ zero₁ e₁ ⟨by omega,by omega⟩ (by omega)
  obtain ⟨v,high,right⟩ := place r l u u profile nonneg upper a ha
    (joint_bound rows arity cx cy row lo)
    R₂ tiny₂ zero₂ e₂ ⟨by omega,by omega⟩ (by omega)
  obtain ⟨fit,fit'⟩ := reserved r l u legal height left right
  have wide : e₁.toNat + 4*m*B^d ≤ e₂.toNat := by
    rw [height] at strong
    have h : (e₁.toNat : ℤ) + 4*m*↑(B^d) ≤ ↑e₂.toNat := by omega
    exact_mod_cast h
  obtain ⟨t,q,tops,tops',cover⟩ := guarded_rows s.order pos d
    (fun i => ((l i).val s).toNat) (fun i => ((u i).val s).toNat) z v _ _
    (by omega) (by omega) fit fit' wide
  refine ⟨strong,width,z,v,t,q,low,high,left,right,tops,tops',fun sel sel' => ?_⟩
  obtain ⟨good,eq⟩ := cover sel sel'
  refine ⟨good,eq,?_⟩
  intro n hn
  rw [eq, Set.mem_Icc] at hn
  have target : (s.K - n).toNat ∈ Set.Icc (∑ i, f i) (∑ i, g i) := ⟨by omega,by omega⟩
  obtain ⟨w,hw,rep⟩ := supply _ target
  exact ⟨w,hw,by omega⟩

end GrekosHeight
