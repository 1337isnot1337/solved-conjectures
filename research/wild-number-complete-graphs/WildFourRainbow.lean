import WildFourLink
import WildFourDeficit

/-!
# Counting rainbow five-sets outside two or three prescribed vertices

Compare complementary pairs of a rainbow four-set. An extension point
missed by both pairs produces a rainbow five-set. Summing over ordered
quadruples counts each such five-set 120 times.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C] (F : Factorization V C)

/-- Five-element subsets of U with at most one edge in every colour. -/
noncomputable def rainbowFives (U : Finset V) : Finset (Finset V) := by
  classical
  exact (U.powersetCard 5).filter fun W =>
    ∀ e, (F.ends W e).card = 0 ∨ (F.ends W e).card = 2

private def total (U : Finset V) (f : V → V → V → V → ℕ) :=
  ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U, f a b c d

private abbrev picks (W : Finset V) (a b c d : V) : Prop :=
  a ∈ W ∧ b ∈ W.erase a ∧ c ∈ (W.erase a).erase b ∧ d ∈ ((W.erase a).erase b).erase c

private noncomputable def through (U : Finset V) (a b c d : V) : Finset (Finset V) :=
  (F.rainbowFives U).filter fun W => picks W a b c d

omit [DecidableEq C] in
private theorem ordered_four {U W : Finset V} (sub : W ⊆ U) (size : W.card = 5) :
    total U (fun a b c d => if picks W a b c d then 1 else 0) = 120 := by
  simp only [total, picks, ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter,
    filter_mem_eq_inter]
  rw [inter_eq_right.mpr sub, sum_const_nat (m := 24) ?_, size]
  intro a ha
  have sa := (erase_subset a W).trans sub
  rw [inter_eq_right.mpr sa, sum_const_nat (m := 6) ?_, card_erase_of_mem ha, size]
  intro b hb
  have sb := (erase_subset b _).trans sa
  rw [inter_eq_right.mpr sb, sum_const_nat (m := 2) ?_, card_erase_of_mem hb,
    card_erase_of_mem ha, size]
  intro c hc
  have sc := (erase_subset c _).trans sb
  rw [inter_eq_right.mpr sc, sum_const_nat (m := 1) (fun _ _ => rfl), card_erase_of_mem hc,
    card_erase_of_mem hb, card_erase_of_mem ha, size]

omit [DecidableEq C] in
private theorem through_total (U : Finset V) :
    total U (fun a b c d => (F.through U a b c d).card) = (F.rainbowFives U).card * 120 := by
  classical
  simp only [total, through, card_filter, sum_comm (t := F.rainbowFives U)]
  apply sum_const_nat
  intro W hW
  obtain ⟨sub, size⟩ := mem_powersetCard.mp (mem_filter.mp hW).1
  exact ordered_four sub size

private theorem exchange (a b c d : V) : F.link a b c d = F.link c d a b := by
  rw [F.link_swap a b c d, F.link_root a c b d,
    F.link_flip c a b d, F.link_swap c a d b]

private def nbr (U : Finset V) (a b c : V) : Finset V :=
  U.filter fun d => 0 < F.link a b c d

private def cost (U : Finset V) (a b c d : V) : ℕ :=
  6 - (F.nbr U a b c ∪ F.nbr U a b d).card

private abbrev clear (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ F.link a b c d = 0

private def restrict (f : V → V → V → V → ℕ) (a b c d : V) : ℕ :=
  if F.clear a b c d then f a b c d else 0

private theorem restrict_sum {U : Finset V} {a b : V} (ab : a ≠ b)
    (f : V → V → V → V → ℕ) :
    (∑ c ∈ U, ∑ d ∈ U, F.restrict f a b c d) =
    ∑ c ∈ U \ {a,b}, ∑ d ∈ U \ {a,b},
      if c ≠ d ∧ d ∉ F.nbr U a b c then f a b c d else 0 := by
  have eq : U \ {a,b} = U.filter (fun x => x ∉ ({a,b} : Finset V)) :=
    filter_notMem_eq_sdiff.symm
  rw [eq, sum_filter]
  apply sum_congr rfl
  intro c _
  simp only [sum_filter, restrict, clear, mem_insert, mem_singleton, not_or]
  by_cases hc : c ≠ a ∧ c ≠ b
  · rw [ite_eq_left hc]
    apply sum_congr rfl
    intro d hd
    simp only [nbr, mem_filter, hd, true_and, not_lt, Nat.le_zero]
    split_ifs <;> grind
  · rw [ite_eq_right hc]
    apply sum_eq_zero
    intro d _
    split <;> grind

variable [Fintype V]

/-- Total weight of the ordered edges internal to E in the link at a,b. -/
def excludedLink (E : Finset V) (a b : V) :=
  ∑ p ∈ E, ∑ q ∈ E, F.link a b p q

private theorem row_mass {E : Finset V} {a b p : V}
    (ha : a ∈ univ \ E) (hb : b ∈ univ \ E) (ab : a ≠ b) (hp : p ∈ E) :
    (∑ c ∈ (univ \ E) \ {a,b}, F.link a b c p) + (∑ q ∈ E, F.link a b p q) = 3 := by
  have ap : a ≠ p := fun h => (mem_sdiff.mp ha).2 (h.symm ▸ hp)
  have bp : b ≠ p := fun h => (mem_sdiff.mp hb).2 (h.symm ▸ hp)
  have h := sum_sdiff (f := F.link a b p) (subset_univ E)
  rw [F.link_sum ab ap bp] at h
  simp_rw [F.link_flip a b _ p]
  rw [← h]
  congr 1
  refine sum_subset sdiff_subset ?_
  intro x hx hx'
  have ht : x ∈ ({a,b} : Finset V) := by
    by_contra hn
    exact hx' (mem_sdiff.mpr ⟨hx,hn⟩)
  rcases mem_insert.mp ht with rfl | hx
  · simp [link]
  · obtain rfl := mem_singleton.mp hx
    simp [link]

private theorem nbr_bound {E : Finset V} {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (F.nbr (univ \ E) a b c).card + (∑ p ∈ E, F.link a b c p) ≤ 3 := by
  have h := sum_sdiff (f := F.link a b c) (subset_univ E)
  rw [F.link_sum ab ac bc] at h
  have le := sum_le_sum (s := univ \ E) (f := fun d => if 0 < F.link a b c d then 1 else 0)
    (g := F.link a b c) (fun _ _ => by split <;> omega)
  rw [sum_boole, Nat.cast_id] at le
  unfold nbr
  omega

private theorem loss_bound {E : Finset V} {a b : V}
    (ha : a ∈ univ \ E) (hb : b ∈ univ \ E) (ab : a ≠ b) :
    E.card * 3 ≤ F.excludedLink E a b + ∑ c ∈ (univ \ E) \ {a,b},
      (3 - (F.nbr (univ \ E) a b c).card) := by
  have mass := sum_const_nat (s := E) (fun p hp => F.row_mass ha hb ab (p := p) hp)
  rw [sum_add_distrib, sum_comm] at mass
  have le := sum_le_sum (s := (univ \ E) \ {a,b})
    (f := fun c => ∑ p ∈ E, F.link a b c p)
    (g := fun c => 3 - (F.nbr (univ \ E) a b c).card) (fun c hc => by
      have h := (mem_sdiff.mp hc).2
      simp only [mem_insert, mem_singleton, not_or] at h
      have := F.nbr_bound (E := E) ab (Ne.symm h.1) (Ne.symm h.2)
      omega)
  unfold excludedLink
  omega

/-- Fix an excluded pair. From the weighted cubic link, omit the
remaining excluded vertex and the three edges incident to it. -/
private theorem remaining_edges {E : Finset V} {p q : V}
    (he : E.card = 3) (hu : (univ \ E).card = 13)
    (hp : p ∈ E) (hq : q ∈ E) (pq : p ≠ q) :
    (∑ a ∈ univ \ E, ∑ b ∈ univ \ E, F.link a b p q) = 36 := by
  have pair : ({p,q} : Finset V) ⊆ E := by simp [insert_subset_iff, hp, hq]
  have one : (E \ {p,q}).card = 1 := by rw [card_sdiff_of_subset pair, he, card_pair pq]
  obtain ⟨r, hr⟩ := card_eq_one.mp one
  have mem : r ∈ E \ {p,q} := by rw [hr]; simp
  obtain ⟨_, out⟩ := mem_sdiff.mp mem
  simp only [mem_insert, mem_singleton, not_or] at out
  have rest (x : V) : (∑ y ∈ E, F.link p q x y) = F.link p q x r := by
    rw [← sum_sdiff pair, hr, sum_pair pq, sum_singleton]
    simp [link]
  have rows (a : V) (ha : a ∈ univ \ E) :
      (∑ b ∈ univ \ E, F.link a b p q) + F.link p q a r = 3 := by
    have pa : p ≠ a := fun h => (mem_sdiff.mp ha).2 (h ▸ hp)
    have qa : q ≠ a := fun h => (mem_sdiff.mp ha).2 (h ▸ hq)
    have h := sum_sdiff (f := F.link p q a) (subset_univ E)
    rw [F.link_sum pq pa qa, rest] at h
    simpa only [F.exchange a _ p q] using h
  have total := sum_const_nat rows
  rw [sum_add_distrib, hu] at total
  have h := sum_sdiff (f := F.link p q r) (subset_univ E)
  rw [F.link_sum pq (Ne.symm out.1) (Ne.symm out.2), rest, show F.link p q r r = 0 by simp [link]] at h
  simp_rw [F.link_flip p q _ r] at total
  omega

/-- There are six ordered excluded pairs, each contributing 36. -/
theorem excluded_link_total {E : Finset V}
    (he : E.card = 3) (hu : (univ \ E).card = 13) :
    (∑ a ∈ univ \ E, ∑ b ∈ univ \ E, F.excludedLink E a b) = 216 := by
  let U := univ \ E
  have swap : (∑ a ∈ U, ∑ b ∈ U, F.excludedLink E a b) =
      ∑ p ∈ E, ∑ q ∈ E, ∑ a ∈ U, ∑ b ∈ U, F.link a b p q := by
    have h := sum_comm (s := U ×ˢ U) (t := E ×ˢ E)
      (f := fun (i j : V × V) => F.link i.1 i.2 j.1 j.2)
    simpa only [sum_product, excludedLink] using h
  rw [swap, sum_const_nat (m := 72) ?_, he]
  intro p hp
  have term (q : V) (hq : q ∈ E) :
      (∑ a ∈ U, ∑ b ∈ U, F.link a b p q) = if p ≠ q then 36 else 0 := by
    by_cases pq : p ≠ q
    · exact (F.remaining_edges he hu hp hq pq).trans (ite_eq_left pq).symm
    obtain rfl := not_not.mp pq
    simp [link]
  rw [sum_congr rfl term, ← sum_filter, filter_ne, sum_const, card_erase_of_mem hp, he]
  rfl

omit [DecidableEq C] in
private theorem omit_two {p q : V} (pq : p ≠ q) (f : V → ℕ) :
    (∑ x ∈ univ \ {p,q}, f x) + f p + f q = ∑ x, f x := by
  have h := sum_sdiff (f := f) (subset_univ ({p,q} : Finset V))
  rwa [sum_pair pq, ← Nat.add_assoc] at h

private theorem total_link {p q : V} (pq : p ≠ q)
    (hu : (univ \ {p,q} : Finset V).card = 14) :
    (∑ a ∈ univ \ {p,q}, ∑ b ∈ univ \ {p,q}, F.link a b p q) = 42 := by
  have h (a : V) (ha : a ∈ (univ \ {p,q} : Finset V)) :
      (∑ b ∈ univ \ {p,q}, F.link a b p q) = 3 := by
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at ha
    have s := omit_two pq (F.link p q a)
    rw [F.link_sum pq (Ne.symm ha.1) (Ne.symm ha.2), show F.link p q a p = 0 by simp [link],
      show F.link p q a q = 0 by simp [link], Nat.add_zero] at s
    simpa only [F.exchange a _ p q] using s
  rw [sum_congr rfl h, sum_const, hu]
  rfl

/-- The link on the fourteen ordinary vertices has 42 directed edges.
Each orientation of the two excluded vertices contributes once. -/
theorem excluded_pair_total {E : Finset V} (he : E.card = 2)
    (hu : (univ \ E).card = 14) :
    (∑ a ∈ univ \ E, ∑ b ∈ univ \ E, F.excludedLink E a b) = 84 := by
  obtain ⟨p,q,pq,rfl⟩ := card_eq_two.mp he
  have twice (a b : V) : F.excludedLink {p,q} a b = F.link a b p q + F.link a b p q := by
    unfold excludedLink
    simp only [sum_pair pq, F.link_flip a b q p]
    simp [link]
  simp_rw [twice, sum_add_distrib, F.total_link pq hu]

private abbrev ones (_a _b _c _d : V) := 1

/-- Each point outside both neighbourhood unions gives a distinct rainbow
five-set through this ordered quadruple. -/
private theorem local_upper {E : Finset V}
    (hu : (univ \ E : Finset V).card + E.card = 16)
    {a b c d : V} (ha : a ∈ (univ \ E : Finset V))
    (hb : b ∈ (univ \ E : Finset V)) (hc : c ∈ (univ \ E : Finset V))
    (hd : d ∈ (univ \ E : Finset V)) :
    let U := (univ \ E : Finset V)
    F.restrict (F.cost U) a b c d + F.restrict (F.cost U) c d a b ≤
      E.card * F.restrict ones a b c d + (F.through U a b c d).card := by
  classical
  let U : Finset V := univ \ E
  have rev : F.clear c d a b ↔ F.clear a b c d := by
    unfold clear
    rw [F.exchange a b c d]
    grind
  simp only [restrict, rev]
  by_cases h : F.clear a b c d
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    obtain ⟨ab, ac, ad, bc, bd, cd, hzero⟩ := h
    let L := F.nbr U a b c ∪ F.nbr U a b d
    let R := F.nbr U c d a ∪ F.nbr U c d b
    let outside := U \ {a,b,c,d}
    have charge : (outside \ (L ∪ R)).card ≤ (F.through U a b c d).card := by
      apply card_le_card_of_injOn (fun x => ({a,b,c,d,x} : Finset V))
      · intro x hx
        obtain ⟨hx, missed⟩ := mem_sdiff.mp hx
        obtain ⟨hx, out⟩ := mem_sdiff.mp hx
        simp only [L, R, mem_union, nbr, mem_filter, hx, true_and, not_or, not_lt,
          Nat.le_zero] at missed
        have acdx : F.link a c d x = 0 := by
          rw [F.link_root a c d x, F.link_swap c a d x]
          exact missed.2.1
        have bcdx : F.link b c d x = 0 := by
          rw [F.link_root b c d x, F.link_swap c b d x]
          exact missed.2.2
        simp only [mem_insert, mem_singleton, not_or] at out
        have size : ({a,b,c,d,x} : Finset V).card = 5 := by
          rw [card_insert_of_notMem (by simp [ab, ac, ad, Ne.symm out.1]),
            card_insert_of_notMem (by simp [bc, bd, Ne.symm out.2.1]),
            card_insert_of_notMem (by simp [cd, Ne.symm out.2.2.1]),
            card_pair (Ne.symm out.2.2.2)]
        have sub : ({a,b,c,d,x} : Finset V) ⊆ U := by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨ha,hb,hc,hd,hx⟩
        refine mem_filter.mpr ⟨?_, ?_⟩
        · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,size⟩,
            F.rainbow_five size hzero missed.1.1 missed.1.2 acdx bcdx⟩
        · simp [picks, ab.symm, ac.symm, ad.symm, bc.symm, bd.symm, cd.symm]
      · intro x hx y _ eq
        have out := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
        dsimp only at eq
        have mem : x ∈ ({a,b,c,d,y} : Finset V) := by rw [← eq]; simp
        simp only [mem_insert, mem_singleton, not_or] at out mem
        grind
    have size : ({a,b,c,d} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [ab,ac,ad]),
        card_insert_of_notMem (by simp [bc,bd]), card_pair cd]
    have sub : ({a,b,c,d} : Finset V) ⊆ U := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨ha,hb,hc,hd⟩
    have bound := (le_card_sdiff (L ∪ R) outside).trans charge
    have both := card_union_le L R
    unfold outside at bound
    rw [card_sdiff_of_subset sub, size] at bound
    have sizeU : U.card + E.card = 16 := hu
    have left : L.card ≤ 6 := by
      apply (card_union_le _ _).trans
      have := F.nbr_bound (E := E) ab ac bc
      have := F.nbr_bound (E := E) ab ad bd
      unfold U
      omega
    have right : R.card ≤ 6 := by
      apply (card_union_le _ _).trans
      have := F.nbr_bound (E := E) cd ac.symm ad.symm
      have := F.nbr_bound (E := E) cd bc.symm bd.symm
      unfold U
      omega
    change 6 - L.card + (6 - R.card) ≤ E.card * 1 + (F.through U a b c d).card
    omega
  · simp [h]

omit [DecidableEq V] [DecidableEq C] [Fintype V] in
private theorem total_swap (U : Finset V) (f : V → V → V → V → ℕ) :
    total U (fun a b c d => f c d a b) = total U f := by
  have h := sum_comm (s := U ×ˢ U) (t := U ×ˢ U)
    (f := fun (p q : V × V) => f q.1 q.2 p.1 p.2)
  simpa only [sum_product, total] using h

private theorem upper {E : Finset V}
    (hu : (univ \ E : Finset V).card + E.card = 16) :
    let U := (univ \ E : Finset V)
    2 * total U (F.restrict (F.cost U)) ≤
      E.card * total U (F.restrict ones) + (F.rainbowFives U).card * 120 := by
  intro U
  let w := F.restrict (F.cost U)
  have le := sum_le_sum (s := U) fun a ha => sum_le_sum (s := U) fun b hb =>
    sum_le_sum (s := U) fun c hc => sum_le_sum (s := U) fun d hd =>
      F.local_upper hu ha hb hc hd
  simp only [sum_add_distrib, ← mul_sum] at le
  change total U w + total U (fun a b c d => w c d a b) ≤
    E.card * total U (F.restrict ones) + total U (fun a b c d => (F.through U a b c d).card) at le
  rw [total_swap U w, F.through_total U, ← two_mul] at le
  exact le

/-- Apply the deficit estimate to the link at one pair. -/
private theorem local_lower {E : Finset V} (he : E.card = 2 ∨ E.card = 3)
    (hu : (univ \ E : Finset V).card + E.card = 16)
    (a : V) (ha : a ∈ (univ \ E : Finset V))
    (b : V) (hb : b ∈ (univ \ E : Finset V)) :
    let U := (univ \ E : Finset V)
    E.card * (∑ c ∈ U, ∑ d ∈ U, F.restrict ones a b c d) + (if a ≠ b then E.card * 18 else 0) ≤
      2 * (∑ c ∈ U, ∑ d ∈ U, F.restrict (F.cost U) a b c d) +
        (if E.card = 2 then 38 else 33) * F.excludedLink E a b := by
  intro U
  by_cases ab : a ≠ b
  · rw [F.restrict_sum ab, F.restrict_sum ab, ite_eq_left ab]
    let S := U \ {a,b}
    have size : S.card + E.card = 14 := by
      have sub : ({a,b} : Finset V) ⊆ U := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨ha,hb⟩
      rw [show S = U \ {a,b} from rfl, card_sdiff_of_subset sub, card_pair ab]
      have sizeU : U.card + E.card = 16 := hu
      omega
    refine ordered_deficit S (F.nbr U a b) (F.excludedLink E a b) he size ?_ ?_ ?_ ?_
      (F.loss_bound ha hb ab)
    · intro c _ d hd
      obtain ⟨hd, pos⟩ := mem_filter.mp hd
      refine mem_sdiff.mpr ⟨hd, ?_⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl) <;> simp [link] at pos
    · intro c _ h
      have pos := (mem_filter.mp h).2
      simp [link] at pos
    · intro c hc d hd
      simp only [nbr, mem_filter, (mem_sdiff.mp hc).1, (mem_sdiff.mp hd).1, true_and]
      rw [F.link_flip]
    · intro c hc
      have h := (mem_sdiff.mp hc).2
      simp only [mem_insert, mem_singleton, not_or] at h
      have := F.nbr_bound (E := E) ab (Ne.symm h.1) (Ne.symm h.2)
      unfold U
      omega
  · obtain rfl := not_not.mp ab
    simp [restrict, clear]

/-- The complementary-pair estimate and the ordered nonedge estimate
use the same sum over ordered quadruples. It cancels in both cases. -/
private theorem aggregate {E : Finset V} (he : E.card = 2 ∨ E.card = 3)
    (hu : (univ \ E).card + E.card = 16) :
    let U := univ \ E
    U.card * ((U.card - 1) * (E.card * 18)) ≤
      (if E.card = 2 then 38 else 33) * (∑ a ∈ U, ∑ b ∈ U, F.excludedLink E a b) +
      (F.rainbowFives U).card * 120 := by
  intro U
  have outer (a : V) (ha : a ∈ U) :
      (∑ b ∈ U, if a ≠ b then E.card * 18 else 0) = (U.card - 1) * (E.card * 18) := by
    rw [← sum_filter, filter_ne, sum_const, card_erase_of_mem ha, nsmul_eq_mul, Nat.cast_id]
  have le := sum_le_sum (s := U) fun a ha => sum_le_sum (s := U) fun b hb =>
    F.local_lower he hu a ha b hb
  simp only [sum_add_distrib, ← mul_sum] at le
  rw [sum_congr rfl outer, sum_const, nsmul_eq_mul] at le
  have up := F.upper hu
  change 2 * total U (F.restrict (F.cost U)) ≤
    E.card * total U (F.restrict ones) + (F.rainbowFives U).card * 120 at up
  change E.card * total U (F.restrict ones) + U.card * ((U.card - 1) * (E.card * 18)) ≤
    2 * total U (F.restrict (F.cost U)) +
      (if E.card = 2 then 38 else 33) * (∑ a ∈ U, ∑ b ∈ U, F.excludedLink E a b) at le
  omega

/-- At least 28 rainbow five-sets avoid any two prescribed vertices. -/
theorem rainbow_pair_count (hv : Fintype.card V = 16) {E : Finset V} (he : E.card = 2) :
    28 ≤ (F.rainbowFives (univ \ E)).card := by
  have hu : (univ \ E).card = 14 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hv, he]
  have bound := F.aggregate (.inl he) (by omega)
  simp only [hu, he, F.excluded_pair_total he hu, ite_true] at bound
  omega

/-- At least eleven rainbow five-sets avoid any three prescribed vertices. -/
theorem rainbow_triple_count (hv : Fintype.card V = 16) {E : Finset V} (he : E.card = 3) :
    11 ≤ (F.rainbowFives (univ \ E)).card := by
  have hu : (univ \ E).card = 13 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hv, he]
  have bound := F.aggregate (.inr he) (by omega)
  simp only [hu, he, F.excluded_link_total he hu, ite_eq_right (show (3 : ℕ) ≠ 2 by decide)] at bound
  omega

omit [DecidableEq C] in
private theorem exists_outside {E : Finset V} (bound : 0 < (F.rainbowFives (univ \ E)).card) :
    ∃ W : Finset V, Disjoint E W ∧ W.card = 5 ∧
      ∀ d, (F.ends W d).card = 0 ∨ (F.ends W d).card = 2 := by
  classical
  obtain ⟨W, hW⟩ := card_pos.mp bound
  obtain ⟨hW, rainbow⟩ := mem_filter.mp hW
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hW
  exact ⟨W, disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (sub h')).2 h), size, rainbow⟩

/-- A one-factorization has a rainbow five-set avoiding any given pair. -/
theorem rainbow_pair (hv : Fintype.card V = 16) {E : Finset V} (he : E.card = 2) :
    ∃ W : Finset V, Disjoint E W ∧ W.card = 5 ∧
      ∀ d, (F.ends W d).card = 0 ∨ (F.ends W d).card = 2 :=
  F.exists_outside (lt_of_lt_of_le (by decide) (F.rainbow_pair_count hv he))

/-- A one-factorization has a rainbow five-set avoiding any given triple. -/
theorem rainbow_triple (hv : Fintype.card V = 16) {E : Finset V} (he : E.card = 3) :
    ∃ W : Finset V, Disjoint E W ∧ W.card = 5 ∧
      ∀ d, (F.ends W d).card = 0 ∨ (F.ends W d).card = 2 :=
  F.exists_outside (lt_of_lt_of_le (by decide) (F.rainbow_triple_count hv he))

end WildFour.Factorization
