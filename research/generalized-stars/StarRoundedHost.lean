import StarLeftover
import StarSingle
import StarResidue

/-!
# Hosts attaining the rounded bound

Each full block exhausts the degree allowance on its (i+1)-sets.
A remainder large enough for an r-set gives a unique short block
through each i-set, so the s-shadow is forced. For smaller remainders
extra s-edges are possible only if all their (i+1)-sets are in the
leave. This condition also suffices for the degree bound.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A]
    {B H : Finset (Finset A)} {i t r s : ℕ}

/-- If b = (n-i) mod (t+1) is at least r-i then no extra edge can occur. -/
theorem RoundedBlocks.exact_shadow (d : RoundedBlocks univ B i t r)
    (gap : i+3 ≤ r) (large : r-i ≤ (Fintype.card A-i)%(t+1))
    (lo : i+2 ≤ s) (u : Uniform H s)
    (degree : ∀ Q : Finset A, Q.card = i+1 → linkDegree H Q ≤ t.choose (s-(i+1)))
    (inside : B.biUnion (powersetCard s) ⊆ H) : H = B.biUnion (powersetCard s) := by
  have h : r-i ≤ ((univ : Finset A).card-i)%(t+1) := by simpa using large
  have shapes := d.shapes
  simp only [shortWidth, ite_eq_right (not_lt.mpr h)] at shapes
  exact leftover_edges d.inside shapes d.cover (d.unique_short gap h) lo u
    (fun _ _ => subset_univ _) degree inside

/-- Through a member Q of the leave, even the family of all allowed
extra edges uses at most b-1 further vertices, where b is the remainder. -/
theorem RoundedBlocks.leave_degree (d : RoundedBlocks univ B i t r)
    (pos : 0 < t) (lo : i+2 ≤ s) (u : Uniform H s)
    (extra : ∀ F ∈ H, F ∉ B.biUnion (powersetCard s) → powersetCard (i+1) F ⊆ B)
    {Q : Finset A} (hq : Q.card = i+1) (leave : Q ∈ B) :
    linkDegree H Q ≤ ((Fintype.card A-i)%(t+1)-1).choose (s-(i+1)) := by
  obtain ⟨P,pq,hp⟩ := exists_subset_card_eq (show i ≤ Q.card by omega)
  let C := B.filter fun X => P ⊆ X ∧ X.card = i+1+t
  let R := (univ \ P) \ C.biUnion (· \ P)
  have size : R.card = (Fintype.card A-i)%(t+1) := by
    simpa only [card_univ] using d.leave_size P (subset_univ _) hp
  -- A vertex extending P to a member of the leave avoids every full block on P.
  have free (F : Finset A) (pf : P ⊆ F) (all : powersetCard (i+1) F ⊆ B) :
      F \ P ⊆ R := by
    intro x hx
    obtain ⟨xf,xp⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,xp⟩, ?_⟩
    intro hit
    obtain ⟨X, cx, xx⟩ := mem_biUnion.mp hit
    obtain ⟨bx, px, big⟩ := mem_filter.mp cx
    have sx : (insert x P).card = i+1 := by rw [card_insert_of_notMem xp,hp]
    have small := all (mem_powersetCard.mpr ⟨insert_subset xf pf, sx⟩)
    have eq : X = insert x P := (d.cover _ (subset_univ _) sx).unique
      ⟨bx, insert_subset (mem_sdiff.mp xx).1 px⟩ ⟨small, Subset.rfl⟩
    rw [eq] at big
    omega
  have qr : Q \ P ⊆ R := by
    apply free Q pq
    intro Y hy
    obtain ⟨yq,sy⟩ := mem_powersetCard.mp hy
    rwa [eq_of_subset_of_card_le yq (by omega)]
  have room : (R \ (Q \ P)).card = (Fintype.card A-i)%(t+1)-1 := by
    rw [card_sdiff_of_subset qr, size, card_sdiff_of_subset pq, hq, hp]
    simp
  have sub : linkFamily H Q ⊆ powersetCard (s-(i+1)) (R \ (Q \ P)) := by
    intro E he
    obtain ⟨F, hf, rfl⟩ := mem_image.mp he
    obtain ⟨hf, qf⟩ := mem_filter.mp hf
    have sf := u F hf
    have out : F ∉ B.biUnion (powersetCard s) := by
      intro hit
      obtain ⟨X,bx,fx⟩ := mem_biUnion.mp hit
      have sub := (mem_powersetCard.mp fx).1
      have eq : X = Q := (d.cover Q (subset_univ _) hq).unique
        ⟨bx, qf.trans sub⟩ ⟨leave, Subset.rfl⟩
      rw [eq] at sub
      have := card_le_card sub
      omega
    refine mem_powersetCard.mpr ⟨?_, by rw [card_sdiff_of_subset qf, sf, hq]⟩
    exact fun x hx => mem_sdiff.mpr ⟨free F (pq.trans qf) (extra F hf out)
      (sdiff_subset_sdiff (Subset.refl _) pq hx), fun h => (mem_sdiff.mp hx).2 (mem_sdiff.mp h).1⟩
  rw [← linkFamily_card, ← room, ← card_powersetCard]
  exact card_le_card sub

/-- For an s-uniform host containing the s-shadow of the rounded blocks,
the degree condition is equivalent to requiring every (i+1)-subset
of every extra edge to be a member of the leave. -/
theorem RoundedBlocks.host_iff (d : RoundedBlocks univ B i t r)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) (lo : i+2 ≤ s) (hi : s ≤ r)
    (u : Uniform H s) (inside : B.biUnion (powersetCard s) ⊆ H) :
    (∀ Q : Finset A, Q.card = i+1 → linkDegree H Q ≤ t.choose (s-(i+1))) ↔
      ∀ F ∈ H, F ∉ B.biUnion (powersetCard s) → powersetCard (i+1) F ⊆ B := by
  constructor
  · intro degree F hf out Q hQ
    by_cases large : r-i ≤ (Fintype.card A-i)%(t+1)
    · rw [d.exact_shadow gap large lo u degree inside] at hf
      exact (out hf).elim
    obtain ⟨qf,hq⟩ := mem_powersetCard.mp hQ
    obtain ⟨X,bx,qx⟩ := (d.cover Q (subset_univ _) hq).exists
    have short := (d.shapes X bx).resolve_left
      (extra_avoids_full lo degree inside hf out qf hq bx qx)
    rw [shortWidth, card_univ] at short
    rwa [eq_of_subset_of_card_le qx (by split at short <;> omega)]
  intro extra Q hq
  have rem := Nat.mod_lt (Fintype.card A-i) (show 0 < t+1 by omega)
  by_cases leave : Q ∈ B
  · have pos : 0 < t := Nat.lt_of_add_lt_add_left
      (show i+1+0 < i+1+t from lt_of_lt_of_le (Nat.lt_of_succ_le lo) (hi.trans fit))
    exact (d.leave_degree pos lo u extra hq leave).trans
      (Nat.choose_le_choose _ (by omega))
  -- Otherwise every edge through Q lies in its unique covering block.
  obtain ⟨X,bx,qx⟩ := (d.cover Q (subset_univ _) hq).exists
  have sub : H.filter (Q ⊆ ·) ⊆ (powersetCard s X).filter (Q ⊆ ·) := by
    intro F hf
    obtain ⟨hf,qf⟩ := mem_filter.mp hf
    have hit : F ∈ B.biUnion (powersetCard s) := by
      by_contra out
      exact leave (extra F hf out (mem_powersetCard.mpr ⟨qf,hq⟩))
    obtain ⟨Y,by',fy⟩ := mem_biUnion.mp hit
    have eq : Y = X := (d.cover Q (subset_univ _) hq).unique
      ⟨by', qf.trans (mem_powersetCard.mp fy).1⟩ ⟨bx, qx⟩
    exact mem_filter.mpr ⟨eq ▸ fy,qf⟩
  apply (card_le_card sub).trans
  rw [card_filter_powersetCard_subset Q X s qx (by omega), hq]
  apply Nat.choose_le_choose
  rcases d.shapes X bx with h | h
  · omega
  rw [shortWidth, card_univ] at h
  split at h <;> omega

/-- An extra s-edge requires a remainder large enough to hold its
s-i extensions, but too small to hold the r-i extensions of an r-set.
In particular the host is forced when s = r. -/
theorem RoundedBlocks.extra_range (d : RoundedBlocks univ B i t r)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) (lo : i+2 ≤ s) (hi : s ≤ r)
    (u : Uniform H s) (inside : B.biUnion (powersetCard s) ⊆ H)
    (degree : ∀ Q : Finset A, Q.card = i+1 → linkDegree H Q ≤ t.choose (s-(i+1)))
    {F : Finset A} (hf : F ∈ H) (out : F ∉ B.biUnion (powersetCard s)) :
    s-i ≤ (Fintype.card A-i)%(t+1) ∧ (Fintype.card A-i)%(t+1) < r-i := by
  refine ⟨?_, lt_of_not_ge fun large => out ?_⟩
  · have extra := (d.host_iff gap fit lo hi u inside).mp degree
    obtain ⟨Q,qf,hq⟩ := exists_subset_card_eq (show i+1 ≤ F.card by rw [u F hf]; omega)
    have leave := extra F hf out (mem_powersetCard.mpr ⟨qf,hq⟩)
    have pos : 0 < linkDegree H Q := card_pos.mpr ⟨F, mem_filter.mpr ⟨hf,qf⟩⟩
    have bound := d.leave_degree (by omega) lo u extra hq leave
    have := Nat.choose_ne_zero_iff.mp (pos.trans_le bound).ne'
    omega
  rwa [← d.exact_shadow gap large lo u degree inside]

end Stars
