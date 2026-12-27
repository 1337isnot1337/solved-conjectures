import WildRootCentrePair
import WildRootOmissions

/-!
# Extensions of leaf pairs outside a group

A pair of leaves already occurs with the centre. Its other two
occurrences either give a triple of leaves, use an outside point,
or repeat an occurrence. An outside point gives a four-set with
exactly two supported faces.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) {G J P : Finset V} {x y s : V}

private def rows : Finset (Σ _ : Finset V, Σ _ : V, Finset V) :=
  ((pool z).powersetCard 5).sigma fun G =>
    (centres F z G).sigma fun x => (G.erase x).powersetCard 2

private def outside (G P : Finset V) : Finset V :=
  (pool z \ G).filter fun s => 0 < wt F z (insert s P)

private def debt (P : Finset V) : ℕ :=
  ∑ s ∈ pool z \ P, repeatAt F z (insert s P)

private theorem row_mem :
    ⟨G, x, P⟩ ∈ rows F z ↔ G ∈ (pool z).powersetCard 5 ∧
      x ∈ centres F z G ∧ P ∈ (G.erase x).powersetCard 2 := by
  simp only [rows, mem_sigma]

private theorem same_row (hg : G ∈ (pool z).powersetCard 5) (hx : x ∈ centres F z G)
    (hp : P ∈ (G.erase x).powersetCard 2)
    (hj : J ∈ (pool z).powersetCard 5) (hy : x ∈ centres F z J)
    (hp' : P ∈ (J.erase x).powersetCard 2) : G = J := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < P.card by rw [(mem_powersetCard.mp hp).2]; decide)
  exact centre_pair F z hg hx ((mem_powersetCard.mp hp).1 ha)
    hj hy ((mem_powersetCard.mp hp').1 ha)


private theorem through (hg : G ∈ (pool z).powersetCard 5) (hx : x ∈ centres F z G)
    (hp : P ∈ (G.erase x).powersetCard 2) :
    x ∈ pool z \ P ∧ wt F z (insert x P) = 1 := by
  obtain ⟨sub, two⟩ := mem_powersetCard.mp hp
  refine ⟨mem_sdiff.mpr ⟨(mem_powersetCard.mp hg).1 (mem_filter.mp hx).1,
    fun h => notMem_erase _ _ (sub h)⟩, ?_⟩
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp two
  obtain ⟨ha, hb⟩ := insert_subset_iff.mp sub
  obtain ⟨bx, bg⟩ := mem_erase.mp (singleton_subset_iff.mp hb)
  exact centre_wt_one F z hg hx ha (mem_sdiff.mpr ⟨bg, by simp [bx, ne.symm]⟩)

section
variable [DecidableEq C]

/-- Repetition leaves room for at most one centre above a leaf pair. -/
private theorem repeated (hp : P ∈ (pool z).powersetCard 2) (rep : debt F z P ≠ 0)
    (hx : x ∈ pool z \ P) (wx : wt F z (insert x P) = 1)
    (hy : y ∈ pool z \ P) (wy : wt F z (insert y P) = 1) : x = y := by
  unfold debt at rep
  obtain ⟨a, ha, extra⟩ := exists_ne_zero_of_sum_ne_zero rep
  unfold repeatAt at extra
  have xa : x ≠ a := by rintro rfl; omega
  have ya : y ≠ a := by rintro rfl; omega
  by_contra ne
  have sub : ({x,y,a} : Finset V) ⊆ pool z \ P :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr ha))
  have h := (sum_le_sum_of_subset (f := fun s => wt F z (insert s P)) sub).trans_eq
    (pair_mass F z hp)
  simp [ne, xa, ya, wx, wy] at h
  omega

private theorem debt_total :
    (∑ t ∈ rows F z, debt F z t.2.2) ≤ 3 * reps F z := by
  have total : (∑ P ∈ (pool z).powersetCard 2, debt F z P) = 3 * reps F z := by
    unfold debt
    rw [← face_sum (S := pool z) 2 (fun T _ => repeatAt F z T), reps, mul_sum]
    refine sum_congr rfl ?_
    intro T hT
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard, (mem_powersetCard.mp hT).2]
    rfl
  rw [← total, ← sum_filter_ne_zero]
  refine sum_le_sum_of_injOn (fun t => t.2.2) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  · rintro ⟨G, x, P⟩ ht ⟨J, y, A⟩ hu eq
    change P = A at eq
    subst A
    obtain ⟨ht, rep⟩ := mem_filter.mp ht
    obtain ⟨hg, hx, hp⟩ := (row_mem F z).mp ht
    obtain ⟨hj, hy, hp'⟩ := (row_mem F z).mp (mem_filter.mp hu).1
    obtain ⟨px, wx⟩ := through F z hg hx hp
    obtain ⟨py, wy⟩ := through F z hj hy hp'
    have pp := powersetCard_mono ((erase_subset x G).trans (mem_powersetCard.mp hg).1) hp
    have := repeated F z pp rep px wx py wy
    subst y
    rw [same_row F z hg hx hp hj hy hp']
  intro P hP
  obtain ⟨⟨G,x,A⟩, ht, rfl⟩ := mem_image.mp hP
  obtain ⟨hg, _, hp⟩ := (row_mem F z).mp (mem_filter.mp ht).1
  exact powersetCard_mono ((erase_subset x G).trans (mem_powersetCard.mp hg).1) hp


private theorem pair_bound (hg : G ∈ (pool z).powersetCard 5)
    (hp : P ∈ (G.erase x).powersetCard 2) :
    2 ≤ (outside F z G P).card + debt F z P +
      (((G.erase x) \ P).filter fun s => 0 < wt F z (insert s P)).card := by
  let good (s : V) := 0 < wt F z (insert s P)
  let W := ((G.erase x) \ P).filter good
  have pp := powersetCard_mono ((erase_subset x G).trans (mem_powersetCard.mp hg).1) hp
  have total : ((pool z \ P).filter good).card + debt F z P = 3 := by
    rw [debt, card_filter, ← sum_add_distrib, ← pair_mass F z pp]
    refine sum_congr rfl ?_
    intro a _
    unfold repeatAt
    split <;> omega
  have sub : (pool z \ P).filter good ⊆ insert x (W ∪ outside F z G P) := by
    intro a ha
    obtain ⟨h, pos⟩ := mem_filter.mp ha
    obtain ⟨hin, out⟩ := mem_sdiff.mp h
    rw [mem_insert, mem_union]
    by_cases ax : a = x
    · exact Or.inl ax
    right
    by_cases ag : a ∈ G
    · exact Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨ax, ag⟩, out⟩, pos⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hin, ag⟩, pos⟩)
  have h := (card_le_card sub).trans (card_insert_le _ _)
  have u := card_union_le W (outside F z G P)
  change 2 ≤ _ + W.card
  omega

private theorem leaf_pairs (hg : G ∈ (pool z).powersetCard 5) (hx : x ∈ centres F z G) :
    12 ≤ (∑ P ∈ (G.erase x).powersetCard 2, (outside F z G P).card) +
      (∑ P ∈ (G.erase x).powersetCard 2, debt F z P) + 3 * (faces F z (G.erase x)).card := by
  let L := G.erase x
  have size : L.card = 4 := by
    unfold L
    rw [card_erase_of_mem (mem_filter.mp hx).1, (mem_powersetCard.mp hg).2]
  have inside : (∑ P ∈ L.powersetCard 2,
      ((L \ P).filter fun a => 0 < wt F z (insert a P)).card) = 3 * (faces F z L).card := by
    simp only [faces, card_filter]
    rw [← face_sum (S := L) 2 (fun T _ => if 0 < wt F z T then (1 : ℕ) else 0), mul_sum]
    apply sum_congr rfl
    intro T ht
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard, (mem_powersetCard.mp ht).2]
    rfl
  have total := sum_le_sum (s := L.powersetCard 2) (fun P hp => pair_bound F z hg hp)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_powersetCard, size, sum_add_distrib,
    inside, sum_add_distrib] at total
  exact total

private theorem rows_bound :
    12 * fours F z ≤ (∑ t ∈ rows F z, (outside F z t.1 t.2.2).card) +
      (∑ t ∈ rows F z, debt F z t.2.2) +
      3 * ∑ G ∈ (pool z).powersetCard 5, ∑ x ∈ centres F z G, (faces F z (G.erase x)).card := by
  rw [← fours_eq]
  simp only [rows, sum_sigma, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro G hg
  rw [show 12 * (centres F z G).card = ∑ _ ∈ centres F z G, 12 by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]]
  apply sum_le_sum
  intro x hx
  rw [sum_add_distrib]
  exact leaf_pairs F z hg hx


end

private theorem absent (hg : G ∈ (pool z).powersetCard 5) (hx : x ∈ centres F z G)
    (hy : y ∈ G.erase x) (hs : s ∈ pool z \ G) : wt F z {s,x,y} = 0 := by
  obtain ⟨hs, out⟩ := mem_sdiff.mp hs
  have sx : s ≠ x := fun e => out (e.symm ▸ (mem_filter.mp hx).1)
  have sy : s ≠ y := fun e => out (e.symm ▸ mem_of_mem_erase hy)
  by_contra ne
  have hit : s ∈ nb F z x y := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨sx, hs⟩, sy, ?_⟩
    rw [pair_comm y s, insert_comm x s]
    exact Nat.pos_of_ne_zero ne
  rw [centre_nb F z hg hx hy] at hit
  exact out (mem_sdiff.mp hit).1

private def marks (Q : Finset V) : Finset V :=
  Q.filter fun y => 0 < wt F z (Q.erase y)

private theorem shape (hg : G ∈ (pool z).powersetCard 5) (hx : x ∈ centres F z G)
    (hp : P ∈ (G.erase x).powersetCard 2) (hs : s ∈ outside F z G P) :
    insert s (insert x P) ∈ (pool z).powersetCard 4 ∧ s ≠ x ∧
      marks F z (insert s (insert x P)) = {s,x} := by
  obtain ⟨ins, ws⟩ := mem_filter.mp hs
  obtain ⟨px, wx⟩ := through F z hg hx hp
  obtain ⟨sub, two⟩ := mem_powersetCard.mp hp
  have xg := (mem_filter.mp hx).1
  have xp := (mem_sdiff.mp px).2
  have inc : insert x P ⊆ G := insert_subset xg (sub.trans (erase_subset ..))
  have out : s ∉ insert x P := fun h => (mem_sdiff.mp ins).2 (inc h)
  have sx : s ≠ x := fun e => out (mem_insert.mpr (Or.inl e))
  refine ⟨mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mp ins).1
    (inc.trans (mem_powersetCard.mp hg).1),
    by rw [card_insert_of_notMem out, card_insert_of_notMem xp, two]⟩, sx, ?_⟩
  apply Subset.antisymm
  · intro a ha
    obtain ⟨h, pos⟩ := mem_filter.mp ha
    by_contra miss
    obtain ⟨as', ax⟩ := not_or.mp (show ¬ (a = s ∨ a = x) by simpa using miss)
    have ap := (mem_insert.mp ((mem_insert.mp h).resolve_left as')).resolve_left ax
    obtain ⟨b, eq⟩ := card_eq_one.mp
      (show (P.erase a).card = 1 by rw [card_erase_of_mem ap, two])
    have bp : b ∈ P := mem_of_mem_erase (show b ∈ P.erase a by rw [eq]; simp)
    rw [erase_insert_of_ne (Ne.symm as'), erase_insert_of_ne (Ne.symm ax), eq,
      absent F z hg hx (sub bp) ins] at pos
    exact Nat.lt_irrefl 0 pos
  refine insert_subset (mem_filter.mpr ⟨mem_insert_self .., ?_⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr
      ⟨mem_insert_of_mem (mem_insert_self ..), ?_⟩))
  · rw [erase_insert out, wx]
    decide
  rw [erase_insert_of_ne sx, erase_insert xp]
  exact ws


private theorem recover (hx : x ∈ centres F z G)
    (hp : P ∈ (G.erase x).powersetCard 2) (hs : s ∈ outside F z G P) :
    ((insert s (insert x P)).erase s).erase x = P := by
  have sub := (mem_powersetCard.mp hp).1
  have inc : insert x P ⊆ G := insert_subset (mem_filter.mp hx).1 (sub.trans (erase_subset ..))
  have out : s ∉ insert x P := fun h => (mem_sdiff.mp (mem_filter.mp hs).1).2 (inc h)
  rw [erase_insert out, erase_insert (show x ∉ P from fun h => notMem_erase _ _ (sub h))]

/-- Mark the centre as one of the two omissions. The other omission
recovers the outside point. Removing both recovers the leaf pair,
which together with the centre determines the group. -/
private theorem outside_total :
    (∑ t ∈ rows F z, (outside F z t.1 t.2.2).card) ≤ 2 * count F z 2 := by
  let A := ((pool z).powersetCard 4).filter fun Q => (faces F z Q).card = 2
  let B := A.sigma (fun Q => marks F z Q)
  have size : B.card = 2 * count F z 2 := by
    rw [show B = A.sigma (fun Q => marks F z Q) from rfl, card_sigma]
    have both (Q) (hq : Q ∈ A) : (marks F z Q).card = 2 :=
      (omitted_card F z (mem_powersetCard.mp (mem_filter.mp hq).1).2).trans (mem_filter.mp hq).2
    rw [sum_congr rfl both, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
    rfl
  rw [← size, ← card_sigma (σ := fun _ => V)]
  apply card_le_card_of_injOn
    (fun u => ⟨insert u.2 (insert u.1.2.1 u.1.2.2), u.1.2.1⟩)
  · rintro ⟨⟨G,x,P⟩,s⟩ hu
    obtain ⟨ht, hs⟩ := mem_sigma.mp hu
    obtain ⟨hg, hx, hp⟩ := (row_mem F z).mp ht
    obtain ⟨hq, sx, eq⟩ := shape F z hg hx hp hs
    have count := (omitted_card F z (mem_powersetCard.mp hq).2).symm.trans
      ((congrArg card eq).trans (card_pair sx))
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hq, count⟩,
      eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  rintro ⟨⟨G,x,P⟩,s⟩ hu ⟨⟨J,y,D⟩,a⟩ hv eq
  obtain ⟨ht, hs⟩ := mem_sigma.mp hu
  obtain ⟨ht', ha⟩ := mem_sigma.mp hv
  obtain ⟨hg, hx, hp⟩ := (row_mem F z).mp ht
  obtain ⟨hj, hy, hd⟩ := (row_mem F z).mp ht'
  obtain ⟨same, ex⟩ := Sigma.mk.inj eq
  have xy : x = y := eq_of_heq ex
  subst y
  change insert s (insert x P) = insert a (insert x D) at same
  obtain ⟨_, sx, e⟩ := shape F z hg hx hp hs
  have ea := (shape F z hj hy hd ha).2.2
  rw [same, ea] at e
  have sa : s = a := by
    have mem : s ∈ ({a,x} : Finset V) := by rw [e]; exact mem_insert_self ..
    exact (mem_insert.mp mem).resolve_right (by simpa using sx)
  subst a
  have pd : P = D := by
    have r := recover F z hx hp hs
    rw [same, recover F z hy hd ha] at r
    exact r.symm
  subst D
  rw [same_row F z hg hx hp hj hy hd]

variable [DecidableEq C]

theorem outside_bound :
    12 * fours F z ≤ 2 * count F z 2 + 3 * reps F z +
      3 * ∑ G ∈ (pool z).powersetCard 5, ∑ x ∈ centres F z G, (faces F z (G.erase x)).card := by
  exact (rows_bound F z).trans
    (Nat.add_le_add (Nat.add_le_add (outside_total F z) (debt_total F z)) le_rfl)

end WildFour.Factorization.Rooted
