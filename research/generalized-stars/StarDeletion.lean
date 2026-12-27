import StarPuncture
import StarResidual
import StarCliques

/-!
# Exact counts after deleting one point of a Steiner system

After removing a fixed point, each link one level below the cap has
one shortened block. This gives the rounded count at every such link.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A]
    {B E H : Finset (Finset A)} {i r t : ℕ}

def puncture (B : Finset (Finset A)) (z : A) (r : ℕ) :=
  (B.biUnion (powersetCard r)).filter fun F => z ∉ F

theorem ShortLinks.rounded_avoid (cap : ShortLinks E (i+1) t) (u : Uniform E r)
    (gap : i+3 ≤ r) (z : A) (sub : ∀ e ∈ E, z ∉ e) :
    E.card * r.choose i ≤ (Fintype.card A - 1).choose i *
      rounded (Fintype.card A - 1 - i) (t+1) (r-i) := by
  have h := cap.rounded_on u gap (univ.erase z)
    (fun e he => subset_erase.mpr ⟨subset_univ _, sub e he⟩)
  rwa [card_erase_of_mem (mem_univ _), card_univ] at h

theorem cliques_avoid (z : A) (hs : ∀ e ∈ H, z ∉ e) (gap : i+3 ≤ r) :
    ∀ X ∈ cliques H (i+1) r, z ∉ X := by
  intro X hx hz
  obtain ⟨F, zf, fx, sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hz)
    (show ({z} : Finset A).card ≤ i+2 by simp)
    (show i+2 ≤ X.card by rw [cliques_uniform H _ r X hx]; omega)
  exact hs F ((mem_filter.mp hx).2 (mem_powersetCard.mpr ⟨fx, sz⟩))
    (singleton_subset_iff.mp zf)

private theorem IsSteiner.deleted_support (design : IsSteiner B (i+1) (i+1+t)) (z : A)
    (gap : i+1 < r) (fit : r ≤ i+1+t) :
    Uniform (puncture B z r) r ∧ ShortLinks (puncture B z r) (i+1) t ∧
      ∀ e ∈ puncture B z r, z ∉ e := by
  obtain ⟨u, cap, _⟩ := design.attains gap fit
  exact ⟨fun e he => u e (mem_filter.mp he).1, cap.mono (filter_subset _ _),
    fun _ he => (mem_filter.mp he).2⟩

theorem IsSteiner.deleted (design : IsSteiner B (i+1) (i+1+t)) (z : A)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) :
    let E := puncture B z r
    Uniform E r ∧ ShortLinks E (i+1) t ∧ (∀ e ∈ E, z ∉ e) ∧
    E.card * r.choose i = (Fintype.card A - 1).choose i *
      rounded (Fintype.card A - 1 - i) (t+1) (r-i) := by
  obtain ⟨u, cap, out⟩ := design.deleted_support z (show i+1 < r by omega) fit
  refine ⟨u, cap, out, ?_⟩
  rw [← sum_linkDegree_on u i (univ.erase z)
    (fun e he => subset_erase.mpr ⟨subset_univ _, out e he⟩)]
  refine (sum_congr rfl fun P hp => design.puncture_degree z gap fit P
    (mem_powersetCard.mp hp).2 (subset_erase.mp (mem_powersetCard.mp hp).1).2).trans ?_
  rw [sum_const, smul_eq_mul, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]

theorem IsSteiner.deleted_cliques (design : IsSteiner B (i+1) (i+1+t)) (z : A)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) :
    let H := puncture B z (i+2)
    Uniform H (i+2) ∧ (∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t) ∧
    (∀ e ∈ H, z ∉ e) ∧ cliques H (i+1) r = puncture B z r := by
  let H := puncture B z (i+2)
  obtain ⟨u, cap, out⟩ := design.deleted_support z (Nat.lt_succ_self (i+1)) (by omega)
  have deg (P : Finset A) (hp : P.card = i+1) : linkDegree H P ≤ t := by
    have h := cap.degree_le u hp
    rwa [show i+2-(i+1) = 1 by omega, Nat.choose_one_right] at h
  refine ⟨u, deg, out, ?_⟩
  have bound := (cliques_short deg r).rounded_avoid (cliques_uniform _ _ _) gap z
    (cliques_avoid z out gap)
  have count := (design.deleted z gap fit).2.2.2
  apply Eq.symm
  refine eq_of_subset_of_card_le ?_
    (Nat.le_of_mul_le_mul_right (bound.trans_eq count.symm) (Nat.choose_pos (by omega)))
  intro X hx
  obtain ⟨e, zx⟩ := mem_filter.mp hx
  obtain ⟨Y, hy, xy⟩ := mem_biUnion.mp e
  obtain ⟨inside, sz⟩ := mem_powersetCard.mp xy
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, sz⟩, ?_⟩
  intro F hf
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨Y, hy, powersetCard_mono inside hf⟩,
    fun h => zx ((mem_powersetCard.mp hf).1 h)⟩

end Stars
