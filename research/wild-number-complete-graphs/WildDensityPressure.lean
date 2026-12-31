import WildDensityArrows

/-!
# Many incoming arrows force repeated pairs of rows

Group the arrows meeting either of the two busiest rows by the
other row. Each outside row gives at most two units of slack in
twice the size of its group compared with ordered repetitions.
-/

noncomputable section
namespace WildExchange.Double.Density
open Finset

variable {f : Port → Port} {a b : Block}

private theorem charge (S : Finset Port)
    (alike : ∀ p ∈ S, S ⊆ copies f p) :
    S.card*(S.card-1) ≤ ∑ p ∈ S, repeats f p := by
  rw [← Nat.nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => Nat.sub_le_sub_right (card_le_card (alike p hp)) _

private theorem outer (far : Far f) (n : a ≠ b) :
    2*(hit f a \ hit f b).card ≤ 18 + ∑ p ∈ hit f a \ hit f b, repeats f p := by
  let S := hit f a \ hit f b
  let E := (univ.erase a).erase b
  let other := fun p : Port => if p.1 = a then (f p).1 else p.1
  have dest : ∀ p ∈ S, other p ∈ E := by
    intro p h
    simp only [S,mem_sdiff,mem_hit] at h
    simp only [E,mem_erase,mem_univ,other]
    have u := far p
    grind
  have by_class (i : Block) (_ : i ∈ E) :
      2*(S.filter fun p => other p = i).card ≤
        2 + ∑ p ∈ S.filter (fun p => other p = i), repeats f p := by
    let T := S.filter fun p => other p = i
    have alike : ∀ p ∈ T, T ⊆ copies f p := by
      intro p hp q hq
      simp only [T,S,other,mem_filter,mem_sdiff,mem_hit,copies,mem_inter] at hp hq ⊢
      grind
    refine le_trans ?_ (Nat.add_le_add_left (charge T alike) 2)
    change 2*T.card ≤ _
    generalize T.card = k
    cases k with
    | zero => decide
    | succ u =>
      rw [Nat.succ_sub_one]
      cases u with
      | zero => decide
      | succ v => nlinarith
  have total := sum_le_sum by_class
  have sz : E.card = 9 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,mem_univ b⟩),card_erase_of_mem (mem_univ a)]
    rfl
  rw [← mul_sum,← card_eq_sum_card_fiberwise dest,sum_add_distrib,
    sum_const,Nat.nsmul_eq_mul,sz,sum_fiberwise_of_maps_to dest] at total
  exact total

private theorem pressure (far : Far f) (n : a ≠ b) :
    let m := (hit f a ∩ hit f b).card
    2*(arrivals f a+3+arrivals f b+3) + m*(m-1) ≤
      36 + 4*m + ∑ p, repeats f p := by
  intro m
  let S := hit f a \ hit f b
  let T := hit f b \ hit f a
  let E := hit f a ∩ hit f b
  have h : m*(m-1) ≤ ∑ p ∈ E, repeats f p := by
    apply charge E
    intro p hp q hq
    simp only [E,copies,mem_inter,mem_hit] at hp hq ⊢
    grind
  have d : Disjoint S T := by
    exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1
  have e : Disjoint (S ∪ T) E := by
    apply disjoint_left.mpr
    intro p hp hq
    rcases mem_union.mp hp with x|x
    · exact (mem_sdiff.mp x).2 (mem_inter.mp hq).2
    exact (mem_sdiff.mp x).2 (mem_inter.mp hq).1
  have w := sum_le_sum_of_subset (f := repeats f) (subset_univ (S ∪ T ∪ E))
  rw [sum_union e,sum_union d] at w
  have h₁ := outer far n
  have h₂ := outer far n.symm
  have x := card_sdiff_add_card_inter (hit f a) (hit f b)
  have y := card_sdiff_add_card_inter (hit f b) (hit f a)
  rw [hit_size f far] at x
  rw [inter_comm,hit_size f far] at y
  unfold S T E at w
  unfold E m at h
  unfold m
  omega

private theorem scalar : ∀ x y : Fin 19, ∀ m : Fin 7,
    y.val ≤ x.val → x.val + y.val ≤ 33 → x.val+y.val ≤ 27+m.val →
    324 + (x.val*x.val + y.val*(33-x.val)) + 36 + 4*m.val ≤
      825 + 2*(x.val+3+y.val+3) + m.val*(m.val-1) := by decide +kernel

theorem many (far : Far f) (cap : Limited f) : 324 ≤ (arrows f).card := by
  obtain ⟨a,ha,max₁⟩ := exists_max_image univ (arrivals f) univ_nonempty
  have ne : (univ.erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem ha]
    decide
  obtain ⟨b,hb,max₂⟩ := exists_max_image (univ.erase a) (arrivals f) ne
  have n := (mem_erase.mp hb).1.symm
  have sum : (∑ i ∈ univ.erase a, arrivals f i) + arrivals f a = 33 :=
    (sum_erase_add _ _ ha).trans (arrivals_sum f)
  have pair : arrivals f a + arrivals f b ≤ 33 := by
    have t := single_le_sum (f := arrivals f) (fun _ _ => Nat.zero_le _) hb
    omega
  have sq : (∑ i, arrivals f i * arrivals f i) ≤
      arrivals f a * arrivals f a + arrivals f b * (33-arrivals f a) := by
    rw [← sum_erase_add _ _ ha,add_comm,show 33-arrivals f a =
      ∑ i ∈ univ.erase a, arrivals f i by omega,mul_sum]
    exact Nat.add_le_add_left (sum_le_sum fun i h => Nat.mul_le_mul_right _ (max₂ i h)) _
  let m := (hit f a ∩ hit f b).card
  have le : m ≤ 6 := by
    have sub : hit f a ∩ hit f b ⊆ depart a ∪ depart b := by
      intro p hp
      simp only [mem_inter,mem_hit,mem_union,mem_depart] at hp ⊢
      grind
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_depart,card_depart]))
  have both : arrivals f a + arrivals f b ≤ 27 + m := by
    have eq := card_union_add_card_inter (hit f a) (hit f b)
    rw [hit_size f far,hit_size f far] at eq
    have u : (hit f a ∪ hit f b).card ≤ 33 := card_le_univ _
    unfold m
    omega
  have k := scalar ⟨arrivals f a,Nat.lt_succ_of_le (cap a)⟩
    ⟨arrivals f b,Nat.lt_succ_of_le (cap b)⟩ ⟨m,Nat.lt_succ_of_le le⟩
    (max₁ _ (mem_univ b)) pair both
  dsimp only at k
  have w := account f far
  have z := pressure far n
  dsimp only at z
  unfold m at k
  omega

end WildExchange.Double.Density
