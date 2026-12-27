import StarRigidity
import StarHostRank

/-!
# Recovering a punctured design from higher-rank hosts

The host has rank j+1 and the degree is measured on (i+1)-sets.
The rank condition transfers the degree cap to a bound on the
supports of clique links. In the one-point residue class, equality
then recovers the design including every host edge. The converse
uses uniqueness of the block covering any (i+1)-set.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A]
    {B H : Finset (Finset A)} {i j t r : ℕ}

/-- If every host edge avoids z, every clique of at least the host rank
also avoids z. -/
theorem rank_cliques_avoid (z : A) (out : ∀ e ∈ H, z ∉ e) (high : j+1 ≤ r) :
    ∀ X ∈ cliques H j r, z ∉ X := by
  intro X hx hz
  obtain ⟨F,zf,fx,sf⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hz)
    (show ({z} : Finset A).card ≤ j+1 by simp)
    (show j+1 ≤ X.card by rw [cliques_uniform H _ r X hx]; exact high)
  exact out F ((mem_filter.mp hx).2 (mem_powersetCard.mpr ⟨fx,sf⟩))
    (singleton_subset_iff.mp zf)

/-- In the punctured (j+1)-shadow, every clique of order r lies in a
single block. Fix i+1 of its vertices and extend them with each remaining
vertex to a host edge. All these edges lie in the same block. -/
theorem IsSteiner.deleted_rank_cliques (design : IsSteiner B (i+1) (i+1+t)) (z : A)
    (low : i+1 < j+1) (high : j+1 ≤ r) (fit : r ≤ i+1+t) :
    let H := puncture B z (j+1)
    Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t.choose (j+1-(i+1))) ∧
      (∀ e ∈ H, z ∉ e) ∧ cliques H j r = puncture B z r := by
  let H := puncture B z (j+1)
  obtain ⟨uniform, cap, _⟩ := design.attains low (high.trans fit)
  have sub : H ⊆ B.biUnion (powersetCard (j+1)) := filter_subset _ _
  have u : Uniform H (j+1) := fun e he => uniform e (sub he)
  have out : ∀ e ∈ H, z ∉ e := fun _ h => (mem_filter.mp h).2
  refine ⟨u, fun _ hp => (cap.mono sub).degree_le u hp, out, ?_⟩
  ext X
  constructor
  · intro hx
    have size := cliques_uniform H j r X hx
    obtain ⟨P,px,hp⟩ := exists_subset_card_eq (show i+1 ≤ X.card by omega)
    obtain ⟨Y,by',py⟩ := (design.2 P hp).exists
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨Y,by',mem_powersetCard.mpr ⟨?_,size⟩⟩,
      rank_cliques_avoid z out high X hx⟩
    intro x h
    obtain ⟨F,xf,fx,sf⟩ := exists_subsuperset_card_eq (insert_subset h px)
      ((card_insert_le _ _).trans (show P.card + 1 ≤ j+1 by omega)) (by omega)
    have hf := (mem_filter.mp hx).2 (mem_powersetCard.mpr ⟨fx,sf⟩)
    obtain ⟨Z,bz,fz⟩ := mem_biUnion.mp (sub hf)
    have fz := (mem_powersetCard.mp fz).1
    have eq : Z = Y := (design.2 P hp).unique
      ⟨bz, (subset_insert _ _).trans (xf.trans fz)⟩ ⟨by',py⟩
    exact eq ▸ fz (xf (mem_insert_self ..))
  intro hx
  obtain ⟨e,zx⟩ := mem_filter.mp hx
  obtain ⟨Y,hy,xy⟩ := mem_biUnion.mp e
  obtain ⟨xy,size⟩ := mem_powersetCard.mp xy
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩, ?_⟩
  intro F hf
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨Y,hy,powersetCard_mono xy hf⟩,
    fun h => zx ((mem_powersetCard.mp hf).1 h)⟩

/-- The rounded clique bound on the remaining points after excluding z. -/
theorem cliques_rounded_avoid_of_room {D : ℕ} (z : A) (out : ∀ e ∈ H, z ∉ e)
    (degree : ∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ D)
    (low : i+1 < j+1) (high : j+1 ≤ r) (gap : i+3 ≤ r) (fit : r ≤ i+1+t)
    (rank : HostRankRoom (r-(i+1)) (j+1-(i+1)) t D) :
    (cliques H j r).card * r.choose i ≤
      (Fintype.card A - 1).choose i * rounded (Fintype.card A - 1 - i) (t+1) (r-i) :=
  (cliques_short_of_room degree low high fit rank).rounded_avoid (cliques_uniform H j r)
    gap z (rank_cliques_avoid z out high)

/-- The classification for all hosts, including edges that a priori
need not belong to a clique. -/
theorem punctured_rank_cliques_iff (z : A) (low : i+1 < j+1) (high : j+1 ≤ r)
    (gap : i+3 ≤ r) (fit : r ≤ i+t)
    (rank : HostRankGap (r-(i+1)) (j+1-(i+1)) t)
    (rem : (Fintype.card A - 1 - i) % (t+1) = t) :
    (Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t.choose (j+1-(i+1))) ∧
      (∀ e ∈ H, z ∉ e) ∧ (cliques H j r).card * r.choose i =
        (Fintype.card A - 1).choose i * rounded (Fintype.card A - 1 - i) (t+1) (r-i)) ↔
    ∃ D, IsSteiner D (i+1) (i+1+t) ∧ H = puncture D z (j+1) := by
  constructor
  · rintro ⟨u, degree, out, eq⟩
    have size : (univ.erase z).card = Fintype.card A - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
    obtain ⟨B, inside, shapes, cover, small, shadow⟩ := punctured_blocks
      (cliques_short_of_gap degree low high (by omega) rank)
      (cliques_uniform _ _ _) gap fit (univ.erase z)
      (fun e he => subset_erase.mpr ⟨subset_univ _, rank_cliques_avoid z out high e he⟩)
      (by rwa [size]) (by rwa [size])
    obtain ⟨D, design, back⟩ := restore z (by omega : 1 ≤ t) inside shapes cover small
    refine ⟨D, design, Eq.trans ?_ (back (j+1)).symm⟩
    apply leftover_edges (s := j+1) inside shapes cover small low u
      (fun e he => subset_erase.mpr ⟨subset_univ _, out e he⟩) degree
    intro X hx
    obtain ⟨Y, hy, xy⟩ := mem_biUnion.mp hx
    obtain ⟨xy, sx⟩ := mem_powersetCard.mp xy
    obtain ⟨F, xf, fy, sf⟩ := exists_subsuperset_card_eq xy (by omega : X.card ≤ r)
      (show r ≤ Y.card by rcases shapes Y hy with h | h <;> omega)
    have hf : F ∈ cliques H j r := by
      rw [shadow]
      exact mem_biUnion.mpr ⟨Y, hy, mem_powersetCard.mpr ⟨fy, sf⟩⟩
    exact (mem_filter.mp hf).2 (mem_powersetCard.mpr ⟨xf, sx⟩)
  rintro ⟨D, design, rfl⟩
  obtain ⟨u, deg, out, eq⟩ := design.deleted_rank_cliques z low high (by omega)
  exact ⟨u, deg, out, by rw [eq]; exact (design.deleted z gap (by omega)).2.2.2⟩

end Stars
