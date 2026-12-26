import WildElevenRows

/-!
# Equality in the ten-vertex bound

If the six-sets all have weight at least four, the seven-sets all have
weight at least ten. Averaging and the upper bound on the ten-set force
equality. Deleting a pair of vertices then determines how many rare
colours occur at both vertices.
-/

namespace WildFour.Factorization.Seven
open Finset Eleven

variable {V C : Type*} [DecidableEq V] [Fintype C]
  {F : Factorization V C} {O : Finset V}

structure Tight (F : Factorization V C) (O : Finset V) : Prop where
  size : O.card = 10
  palette : Fintype.card C = 15
  seven : ∀ B ⊆ O, B.card = 7 → (F.collisions B).card = 10
  range : ∀ c, (F.ends O c).card = 4 ∨ (F.ends O c).card = 10
  frequent : (colours F O 10).card = 5

private theorem seven_bound (six : ∀ A ⊆ O, A.card = 6 → 4 ≤ (F.collisions A).card)
    (B : Finset V) (sub : B ⊆ O) (size : B.card = 7) : 10 ≤ (F.collisions B).card := by
  have all : (∑ _ ∈ B.powersetCard 6, (4 : ℕ)) ≤
      ∑ A ∈ B.powersetCard 6, (F.collisions A).card :=
    sum_le_sum fun A h => six A ((mem_powersetCard.mp h).1.trans sub) (mem_powersetCard.mp h).2
  rw [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ (by decide), size,
    show Nat.choose 7 6 = 7 by decide, show Nat.choose (7 - 4) (6 - 4) = 3 by decide] at all
  omega

theorem tight_of_four [Fintype V] (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (size : O.card = 10) (six : ∀ A ⊆ O, A.card = 6 → 4 ≤ (F.collisions A).card) :
    Tight F O := by
  have low : (∑ _ ∈ O.powersetCard 7, (10 : ℕ)) ≤
      ∑ B ∈ O.powersetCard 7, (F.collisions B).card :=
    sum_le_sum fun B h => seven_bound six B (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2
  rw [sum_const, nsmul_eq_mul, card_powersetCard, F.collision_sum _ _ (by decide), size,
    show Nat.choose 10 7 = 120 by decide, show Nat.choose (10 - 4) (7 - 4) = 20 by decide] at low
  let n (c : C) := (F.ends O c).card
  have cases (c : C) : n c = 4 ∨ n c = 6 ∨ n c = 8 ∨ n c = 10 := by
    have := F.endpoints_range O c
    have := F.endpoints_even O c
    unfold n
    omega
  have point (c : C) (_ : c ∈ univ) : n c * (n c - 2) + 40 ≤ 12 * n c := by
    rcases cases c with h | h | h | h <;> rw [h] <;> decide
  have total := sum_le_sum point
  have sumleft : (∑ c, (n c * (n c - 2) + 40)) = 8 * (F.collisions O).card + 600 := by
    unfold n
    rw [sum_add_distrib, ← F.collision_mass, sum_const, nsmul_eq_mul, card_univ, nc]
    omega
  have sumright : (∑ c, 12 * n c) = 1080 := by
    unfold n
    rw [← mul_sum, F.mass, size]
    decide
  rw [sumleft, sumright] at total
  have wt : (F.collisions O).card = 60 := by omega
  have either (c : C) : n c = 4 ∨ n c = 10 := by
    by_contra no
    have strict : n c * (n c - 2) + 40 < 12 * n c := by
      rcases cases c with h | h | h | h <;> rw [h] at no ⊢ <;> omega
    have lt := sum_lt_sum point ⟨c, mem_univ _, strict⟩
    rw [sumleft, sumright] at lt
    omega
  refine ⟨size, nc, F.collision_uniform (by decide) (seven_bound six) ?_, either, ?_⟩
  · rw [size, wt]
    decide
  have count (c : C) : n c = 4 + 6 * (if n c = 10 then 1 else 0) := by
    rcases either c with h | h <;> rw [h] <;> decide
  have all := sum_congr (s₁ := univ) rfl (fun c _ => count c)
  unfold n at all
  rw [F.mass, size, sum_add_distrib, ← mul_sum, ← card_filter, sum_const, nsmul_eq_mul,
    card_univ, nc] at all
  unfold colours
  omega

namespace Tight
variable (d : Tight F O)
include d

theorem eight {B : Finset V} (sub : B ⊆ O) (size : B.card = 8) :
    (F.collisions B).card = 20 := by
  have h := F.collision_sum B 7 (by decide)
  rw [sum_const_nat (m := 10) (fun X hx =>
    d.seven X ((mem_powersetCard.mp hx).1.trans sub) (mem_powersetCard.mp hx).2),
    card_powersetCard, size, show Nat.choose 8 7 = 8 by decide,
    show Nat.choose (8 - 4) (7 - 4) = 4 by decide] at h
  omega

theorem all_hit {c : C} (hc : c ∈ colours F O 10) {x : V} (hx : x ∈ O) :
    F.mate c x ∈ O := by
  have eq := eq_of_subset_of_card_le (show F.ends O c ⊆ O from filter_subset _ _)
    (d.size.trans (mem_colours.mp hc).symm).le
  exact (mem_filter.mp (show x ∈ F.ends O c by rw [eq]; exact hx)).2

end Tight

variable [DecidableEq C]

def rareAt (F : Factorization V C) (O : Finset V) (x : V) :=
  hit F O x \ colours F O 10

namespace Tight
variable (d : Tight F O)
include d

theorem four {x : V} (hx : x ∈ O) : (rareAt F O x).card = 4 := by
  have sub : colours F O 10 ⊆ hit F O x := fun _ hc => mem_hit.mpr (d.all_hit hc hx)
  rw [rareAt, card_sdiff_of_subset sub, hit_card F hx, d.size, d.frequent]

/-- After deleting x and y, a frequent colour has three edges left, or
four for the edge xy itself. A rare colour still contributes a collision
precisely if it missed both vertices. -/
private theorem pair_mass {x y : V} (hx : x ∈ O) (hy : y ∈ O) (ne : x ≠ y) (c : C) :
    let n := (F.ends ((O.erase x).erase y) c).card
    n * (n - 2) = 24 * (if c ∈ colours F O 10 then 1 else 0) +
      24 * (if c = F.colour y x then (if c ∈ colours F O 10 then 1 else 0) else 0) +
      8 * (if c ∉ hit F O x ∪ hit F O y then 1 else 0) := by
  have a := erase_ends F hx c
  have b := erase_ends F (mem_erase.mpr ⟨ne.symm, hy⟩) c
  have linked : c = F.colour y x ↔ F.mate c y = x := eq_comm.trans (F.edge c _ _ ne.symm)
  simp only [mem_erase] at b
  simp only [linked, mem_union, mem_hit]
  rcases d.range c with hc | hc
  · have rare : c ∉ colours F O 10 := fun h => by have := mem_colours.mp h; omega
    rw [ite_eq_right rare]
    rw [hc] at a
    have link (e : F.mate c y = x) : F.mate c x ∈ O := by rw [← e, F.invol]; exact hy
    by_cases both : F.mate c x ∈ O ∨ F.mate c y ∈ O
    · have few : (F.ends ((O.erase x).erase y) c).card = 0 ∨
          (F.ends ((O.erase x).erase y) c).card = 2 := by
        split at a <;> split at b <;> grind
      simp only [both, not_true_eq_false, ite_false, ite_self]
      rcases few with h | h <;> rw [h]
    have keep : (F.ends ((O.erase x).erase y) c).card = 4 := by
      split at a <;> split at b <;> grind
    simp [keep, both]
  · have freq : c ∈ colours F O 10 := mem_colours.mpr hc
    have h₁ := d.all_hit freq hx
    have h₂ := d.all_hit freq hy
    simp only [hc, h₁, h₂, ite_true, and_true] at a b
    simp only [freq, h₁, ite_true, true_or, not_true_eq_false, ite_false]
    by_cases h : F.mate c y = x
    · rw [ite_eq_left h, show (F.ends ((O.erase x).erase y) c).card = 8 by simp [h] at b; omega]
    rw [ite_eq_right h, show (F.ends ((O.erase x).erase y) c).card = 6 by simp [h] at b; omega]

theorem pair {x y : V} (hx : x ∈ O) (hy : y ∈ O) (ne : x ≠ y) :
    (rareAt F O x ∩ rareAt F O y).card =
      if F.colour x y ∈ colours F O 10 then 0 else 3 := by
  have sy := mem_erase.mpr ⟨ne.symm, hy⟩
  have wt := d.eight ((erase_subset y (O.erase x)).trans (erase_subset _ _))
    (by rw [card_erase_of_mem sy, card_erase_of_mem hx, d.size])
  have total := sum_congr (s₁ := univ) rfl (fun c _ => d.pair_mass hx hy ne c)
  rw [← F.collision_mass, wt, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ← card_filter, filter_mem_eq_inter, univ_inter, d.frequent, sum_ite_eq',
    ite_eq_left (mem_univ _), F.symm y x, ← card_filter, filter_notMem_eq_sdiff,
    card_sdiff_of_subset (subset_univ _), card_univ, d.palette] at total
  have sub : colours F O 10 ⊆ hit F O x ∩ hit F O y :=
    fun _ h => mem_inter.mpr ⟨mem_hit.mpr (d.all_hit h hx), mem_hit.mpr (d.all_hit h hy)⟩
  have eq : rareAt F O x ∩ rareAt F O y = (hit F O x ∩ hit F O y) \ colours F O 10 := by
    ext c
    simp only [rareAt, mem_sdiff, mem_inter]
    tauto
  rw [eq, card_sdiff_of_subset sub, d.frequent]
  have counts := card_union_add_card_inter (hit F O x) (hit F O y)
  rw [hit_card F hx, hit_card F hy, d.size] at counts
  split at total <;> split <;> first | contradiction | omega

theorem chain {x y z : V} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (a : F.colour x y ∉ colours F O 10) (b : F.colour y z ∉ colours F O 10) :
    F.colour x z ∉ colours F O 10 := by
  intro h
  have e := d.pair hx hy xy
  have f := d.pair hy hz yz
  have g := d.pair hx hz xz
  rw [ite_eq_right a] at e
  rw [ite_eq_right b] at f
  rw [ite_eq_left h, card_eq_zero, ← disjoint_iff_inter_eq_empty] at g
  have le := card_le_card (show (rareAt F O x ∩ rareAt F O y) ∪
      (rareAt F O y ∩ rareAt F O z) ⊆ rareAt F O y from
    union_subset inter_subset_right inter_subset_left)
  rw [card_union_of_disjoint (g.mono inter_subset_left inter_subset_right), e, f, d.four hy] at le
  omega

end Tight
end WildFour.Factorization.Seven
