import Conjectures.EdgeCriticalTreeTriples.TripleCount

/-!
# The finite optimization on eight and nine points

`Q` is the complement of the graph of rich pairs.
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {β : Type*} [Fintype β] [DecidableEq β] {Q : SimpleGraph β} [DecidableRel Q.Adj]

/-- `K` is a complete component of `Q`. -/
def ClosedClique (Q : SimpleGraph β) [DecidableRel Q.Adj] (K : Finset β) : Prop :=
  ∀ v ∈ K, Q.neighborFinset v = K.erase v

lemma ClosedClique.not_adj {K : Finset β} (hK : ClosedClique Q K) {u v : β} (hv : v ∈ K)
    (hu : u ∉ K) : ¬ Q.Adj u v := by
  intro h
  have : u ∈ Q.neighborFinset v := by simpa using h.symm
  rw [hK v hv] at this
  exact hu (mem_erase.1 this).2

/-- A vertex with pairwise adjacent neighbours of the same degree gives a complete component. -/
lemma closedClique_of {x : β} {d : ℕ} (hx : #(Q.neighborFinset x) = d)
    (hall : ∀ y ∈ Q.neighborFinset x, ∀ z ∈ Q.neighborFinset x, y ≠ z → Q.Adj y z)
    (hd : ∀ y ∈ Q.neighborFinset x, #(Q.neighborFinset y) = d) :
    ClosedClique Q (insert x (Q.neighborFinset x)) := by
  intro v hv
  have hxx : x ∉ Q.neighborFinset x := by simp
  rcases mem_insert.1 hv with rfl | hv'
  · rw [erase_insert hxx]
  · have hsub : (insert x (Q.neighborFinset x)).erase v ⊆ Q.neighborFinset v := by
      intro u hu
      obtain ⟨hne, hu⟩ := mem_erase.1 hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases mem_insert.1 hu with rfl | hu
      · simpa using (show Q.Adj u v by simpa using hv').symm
      · exact hall v hv' u hu hne.symm
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [hd v hv', card_erase_of_mem hv, card_insert_of_notMem hxx, hx]; omega

/-- **Eight points.** -/
theorem internal_eight (hc : Fintype.card β = 8) (hd : ∀ x, #(Q.neighborFinset x) = 2)
    {T : Finset (Finset β)} (hT : IsTripleSystem T)
    (hR : ∀ x u v, {x, u, v} ∈ T → u ≠ v → Q.Adj x u → ¬ Q.Adj x v) : #T ≤ 50 := by
  have h1 := six_mul_card_le (Q := Q) T hT
  have hbad : badTriples Q T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨x, y, z, rfl, hne, h2, h3⟩ := badTriples_cases hT ht
    exact hR x y z (mem_filter.1 ht).1 hne h2 h3
  let S : Finset β := {x | triAt Q x ≠ 0}
  have hclos : ∀ x ∈ S, ClosedClique Q (insert x (Q.neighborFinset x)) := by
    intro x hx
    refine closedClique_of (hd x) ?_ fun y _ => hd y
    obtain ⟨y, hy, h⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 hx).2
    obtain ⟨z, hz⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    have hyz : Q.Adj y z := by simpa using hz2
    have he : Q.neighborFinset x = {y, z} := (eq_of_subset_of_card_le
      (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hy, hz1⟩)
      (by rw [hd, card_pair hyz.ne])).symm
    rw [he]
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [absurd rfl hab, hyz, hyz.symm, absurd rfl hab]
  have hS : #S ≤ 4 := by
    by_contra! hcon
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #S)
    have kc : ∀ x, #(insert x (Q.neighborFinset x)) = 3 := fun x => by
      rw [card_insert_of_notMem (by simp), hd]
    obtain ⟨x', hx', hxx'⟩ := exists_mem_notMem_of_card_lt_card
      (show #(insert x (Q.neighborFinset x)) < #S by rw [kc]; omega)
    have k1 := hclos x hx
    have k2 := hclos x' hx'
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < #(insert x (Q.neighborFinset x) ∪
        insert x' (Q.neighborFinset x'))ᶜ by
      have := card_union_le (insert x (Q.neighborFinset x)) (insert x' (Q.neighborFinset x'))
      rw [kc, kc] at this
      rw [card_compl, hc]; omega)
    have hdis : Disjoint (insert x (Q.neighborFinset x)) (insert x' (Q.neighborFinset x')) := by
      rw [disjoint_right]
      intro v hv hv'
      rcases mem_insert.1 hv with rfl | hv
      · exact hxx' hv'
      · exact k1.not_adj hv' hxx' (by simpa using hv)
    have hsub : Q.neighborFinset r ⊆ ((insert x (Q.neighborFinset x) ∪
        insert x' (Q.neighborFinset x'))ᶜ).erase r := by
      intro v hv
      have hrv : Q.Adj r v := by simpa using hv
      rw [mem_compl, mem_union, not_or] at hr
      refine mem_erase.2 ⟨hrv.ne.symm, ?_⟩
      rw [mem_compl, mem_union, not_or]
      exact ⟨fun h => k1.not_adj h hr.1 hrv, fun h => k2.not_adj h hr.2 hrv⟩
    have := card_le_card hsub
    rw [hd, card_erase_of_mem hr, card_compl, card_union_of_disjoint hdis, kc, kc, hc] at this
    omega
  have hsum : ∑ x, triAt Q x ≤ 8 := by
    rw [← sum_subset (subset_univ S) fun x _ hx => by simpa [S] using hx]
    exact (sum_le_card_nsmul _ _ 2 fun x _ => triAt_le 2 (hd x)).trans (by
      rw [smul_eq_mul]; omega)
  simp only [hd, hc, hbad, card_empty, sum_const, card_univ] at h1
  simp at h1; omega

section nine
variable {h : β} {T : Finset (Finset β)}

omit [Fintype β] in
/-- The exceptional triples on nine points contain the vertex `h`. -/
lemma bad_cases (hT : IsTripleSystem T)
    (hR : ∀ x u v, x ≠ h → {x, u, v} ∈ T → u ≠ v → Q.Adj x u → ¬ Q.Adj x v) {t : Finset β}
    (ht : t ∈ badTriples Q T) : ∃ u v, t = {h, u, v} ∧ u ≠ v ∧ Q.Adj h u ∧ Q.Adj h v ∧
      ¬ Q.Adj u v := by
  obtain ⟨x, y, z, rfl, hne, h2, h3⟩ := badTriples_cases hT ht
  have htT := (mem_filter.1 ht).1
  have hx : x = h := by
    by_contra hx; exact hR x y z hx htT hne h2 h3
  subst hx
  refine ⟨y, z, rfl, hne, h2, h3, fun h' => ?_⟩
  exact hR y x z h2.ne.symm (by rwa [Finset.insert_comm]) h3.ne h2.symm h'

/-- At most three exceptional triples. -/
lemma card_bad_le_three (hh : #(Q.neighborFinset h) = 4) (hT : IsTripleSystem T)
    (hR : ∀ x u v, x ≠ h → {x, u, v} ∈ T → u ≠ v → Q.Adj x u → ¬ Q.Adj x v)
    (hR2 : ∀ u v u' v', {h, u, v} ∈ T → {h, u', v'} ∈ T → Q.Adj h u → Q.Adj h v → Q.Adj h u' →
      Q.Adj h v' → ¬ [u, v, u', v'].Nodup) : #(badTriples Q T) ≤ 3 := by
  set A := Q.neighborFinset h
  have hAh : h ∉ A := by simp [A]
  have key : ∀ t ∈ badTriples Q T, h ∈ t ∧ t.erase h ∈ powersetCard 2 A ∧
      ∀ t' ∈ badTriples Q T, t'.erase h ≠ A \ t.erase h := by
    intro t ht
    obtain ⟨u, v, rfl, hne, h1, h2, -⟩ := bad_cases hT hR ht
    have e1 : ({h, u, v} : Finset β).erase h = {u, v} :=
      erase_insert (by simp [h1.ne, h2.ne])
    refine ⟨by simp, ?_, fun t' ht' h' => ?_⟩
    · rw [e1, mem_powersetCard]
      exact ⟨by simp [insert_subset_iff, A, h1, h2], card_pair hne⟩
    · obtain ⟨u', v', rfl, hne', h1', h2', -⟩ := bad_cases hT hR ht'
      have e2 : ({h, u', v'} : Finset β).erase h = {u', v'} :=
        erase_insert (by simp [h1'.ne, h2'.ne])
      rw [e1, e2] at h'
      have a1 : u' ∈ A \ {u, v} := by rw [← h']; simp
      have a2 : v' ∈ A \ {u, v} := by rw [← h']; simp
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at a1 a2
      refine hR2 u v u' v' (mem_filter.1 ht).1 (mem_filter.1 ht').1 h1 h2 h1' h2' ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨hne, Ne.symm a1.2.1, Ne.symm a2.2.1⟩, ⟨Ne.symm a1.2.2, Ne.symm a2.2.2⟩, hne', by simp⟩
  let F := (badTriples Q T).image fun t => t.erase h
  have hF : #F = #(badTriples Q T) := card_image_of_injOn fun t ht t' ht' he => by
    rw [← insert_erase (key t ht).1, he, insert_erase (key t' ht').1]
  have hFA : ∀ f ∈ F, f ∈ powersetCard 2 A := by
    intro f hf
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hf; exact (key t ht).2.1
  have hF' : #(F.image fun f => A \ f) = #F := card_image_of_injOn fun f hf f' hf' he => by
    rw [← Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 (hFA f hf)).1, he,
      Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 (hFA f' hf')).1]
  have hdis : Disjoint F (F.image fun f => A \ f) := by
    rw [disjoint_left]
    intro f hf hf'
    obtain ⟨f', hf'', rfl⟩ := mem_image.1 hf'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hf''
    obtain ⟨t', ht', he⟩ := mem_image.1 hf
    exact (key t ht).2.2 t' ht' he
  have hle : #(F ∪ F.image fun f => A \ f) ≤ #(powersetCard 2 A) := by
    refine card_le_card (union_subset hFA fun f hf => ?_)
    obtain ⟨f', hf', rfl⟩ := mem_image.1 hf
    have := mem_powersetCard.1 (hFA f' hf')
    rw [mem_powersetCard, card_sdiff_of_subset this.1, this.2, hh]
    exact ⟨sdiff_subset, rfl⟩
  rw [card_union_of_disjoint hdis, hF', hF, card_powersetCard, hh] at hle
  have : (4 : ℕ).choose 2 = 6 := rfl
  omega

/-- Either `Q` has a complete component on four points without `h`, or it has few triangles. -/
theorem triangles_nine (hc : Fintype.card β = 9) (hh : #(Q.neighborFinset h) = 4)
    (hd : ∀ x, x ≠ h → #(Q.neighborFinset x) = 3) :
    (∃ K : Finset β, #K = 4 ∧ h ∉ K ∧ ClosedClique Q K) ∨ ∑ x, triAt Q x ≤ 40 := by
  by_contra! hcon
  obtain ⟨hno, hbig⟩ := hcon
  -- a vertex other than `h` in no clique containing `h` has at most four ordered triangles
  have h4 : ∀ x, x ≠ h → (triAt Q x ≤ 4 ∨ h ∈ Q.neighborFinset x ∧
      ∀ y ∈ Q.neighborFinset x, ∀ z ∈ Q.neighborFinset x, y ≠ z → Q.Adj y z) := by
    intro x hx
    by_cases hall : ∀ y ∈ Q.neighborFinset x, ∀ z ∈ Q.neighborFinset x, y ≠ z → Q.Adj y z
    · right
      refine ⟨?_, hall⟩
      by_contra hhx
      refine hno _ ?_ ?_ (closedClique_of (hd x hx) hall fun y hy => hd y fun h' => hhx (h' ▸ hy))
      · rw [card_insert_of_notMem (by simp), hd x hx]
      · simpa [hx.symm] using hhx
    · left
      push Not at hall
      obtain ⟨y, hy, z, hz, hne, hyz⟩ := hall
      exact triAt_le_four (hd x hx) (by simpa using hy) (by simpa using hz) hne hyz
  have hh0 : triAt Q h ≤ 8 := by
    rw [triAt, show 8 = #(Q.neighborFinset h) • 2 by rw [hh]; rfl]
    refine sum_le_card_nsmul _ _ _ fun y hy => ?_
    have hyh : Q.Adj h y := by simpa using hy
    have h5 : Q.neighborFinset h ∩ Q.neighborFinset y ⊆ (Q.neighborFinset y).erase h := by
      rw [inter_comm]; exact inter_subset_erase h
    have := card_le_card h5
    rwa [card_erase_of_mem (by simpa using hyh.symm), hd y hyh.ne.symm] at this
  have hsplit : ∑ x, triAt Q x = triAt Q h + ∑ x ∈ univ.erase h, triAt Q x :=
    (add_sum_erase _ _ (mem_univ h)).symm
  have hce : #((univ : Finset β).erase h) = 8 := by rw [card_erase_of_mem (mem_univ _), card_univ, hc]
  obtain ⟨x, hxh, hx5⟩ : ∃ x, x ≠ h ∧ 4 < triAt Q x := by
    by_contra! hle
    have := sum_le_card_nsmul (univ.erase h) (fun x => triAt Q x) 4 fun x hx =>
      hle x (mem_erase.1 hx).1
    rw [hce, smul_eq_mul] at this; omega
  obtain ⟨hhx, hall⟩ := (h4 x hxh).resolve_left (by omega)
  -- the clique `K` at `x` contains `h`
  set K := insert x (Q.neighborFinset x) with hK
  have hKc : #K = 4 := by rw [hK, card_insert_of_notMem (by simp), hd x hxh]
  have hhK : h ∈ K := mem_insert_of_mem hhx
  have hKadj : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Q.Adj u v := by
    intro u hu v hv huv
    rcases mem_insert.1 hu with rfl | hu <;> rcases mem_insert.1 hv with rfl | hv
    · exact absurd rfl huv
    · simpa using hv
    · exact (show Q.Adj v u by simpa using hu).symm
    · exact hall u hu v hv huv
  have hKsub : ∀ v ∈ K, K.erase v ⊆ Q.neighborFinset v := fun v hv u hu => by
    have := hKadj v hv u (mem_erase.1 hu).2 (mem_erase.1 hu).1.symm; simpa using this
  have hKn : ∀ v ∈ K, v ≠ h → Q.neighborFinset v = K.erase v := fun v hv hvh =>
    (eq_of_subset_of_card_le (hKsub v hv) (by rw [hd v hvh, card_erase_of_mem hv, hKc])).symm
  have hKout : ∀ v ∈ K, v ≠ h → ∀ u ∉ K, ¬ Q.Adj u v := by
    intro v hv hvh u hu hadj
    have : u ∈ Q.neighborFinset v := by simpa using hadj.symm
    rw [hKn v hv hvh] at this; exact hu (mem_erase.1 this).2
  -- the remaining neighbour `a` of `h`
  obtain ⟨a, ha⟩ : ∃ a, Q.neighborFinset h \ K.erase h = {a} := card_eq_one.1 (by
    rw [card_sdiff_of_subset (hKsub h hhK), hh, card_erase_of_mem hhK, hKc])
  have ha' : Q.Adj h a ∧ a ∉ K := by
    have : a ∈ Q.neighborFinset h \ K.erase h := by rw [ha]; simp
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_erase, not_and] at this
    exact ⟨this.1, this.2 this.1.ne.symm⟩
  have hah : a ≠ h := ha'.1.ne.symm
  have hhn : ∀ u, Q.Adj h u → u ∈ K ∨ u = a := by
    intro u hu
    by_contra! hcon
    have : u ∈ Q.neighborFinset h \ K.erase h := by simp [hu, hcon.1]
    rw [ha, mem_singleton] at this; exact hcon.2 this
  -- outside `K`, the neighbours avoid `K`, except for the pair `a, h`
  have hout : ∀ u ∉ K, u ≠ a → ∀ v ∈ K, ¬ Q.Adj u v := by
    intro u hu hua v hv hadj
    by_cases hvh : v = h
    · subst hvh; rcases hhn u hadj.symm with h' | h'
      exacts [hu h', hua h']
    · exact hKout v hv hvh u hu hadj
  have hKcc : #Kᶜ = 5 := by rw [card_compl, hc, hKc]
  -- no two further neighbours of `a` are adjacent
  have hanb : ∀ b c, Q.Adj a b → Q.Adj a c → b ≠ h → c ≠ h → b ≠ c → ¬ Q.Adj b c := by
    intro b c hab hac hbh hch hbc hadj
    have hbK : b ∉ K := fun h' => hKout b h' hbh a ha'.2 hab
    have hcK : c ∉ K := fun h' => hKout c h' hch a ha'.2 hac
    have hsub : ({a, b, c} : Finset β) ⊆ Kᶜ := by
      simp [insert_subset_iff, ha'.2, hbK, hcK]
    have hthree : #({a, b, c} : Finset β) = 3 := by
      rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc]
    obtain ⟨p, q, hpq, hpqe⟩ := card_eq_two.1 (show #(Kᶜ \ {a, b, c}) = 2 by
      rw [card_sdiff_of_subset hsub, hKcc, hthree])
    have han : Q.neighborFinset a = {h, b, c} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, ha'.1.symm, hab, hac]) (by
        rw [hd a hah, card_insert_of_notMem (by simp [hbh.symm, hch.symm]), card_pair hbc])).symm
    have hp : ∀ p ∈ Kᶜ \ {a, b, c}, Q.Adj p b := by
      intro p hp
      simp only [mem_sdiff, mem_compl, mem_insert, mem_singleton, not_or] at hp
      have hph : p ≠ h := fun h' => hp.1 (h' ▸ hhK)
      have hs : Q.neighborFinset p ⊆ (Kᶜ.erase a).erase p := by
        intro v hv
        have hpv : Q.Adj p v := by simpa using hv
        refine mem_erase.2 ⟨hpv.ne.symm, mem_erase.2 ⟨?_, ?_⟩⟩
        · rintro rfl
          have : p ∈ Q.neighborFinset v := by simpa using hpv.symm
          rw [han] at this; simp [hph, hp.2.2] at this
        · rw [mem_compl]; exact fun h' => hout p hp.1 hp.2.1 v h' hpv
      have he := eq_of_subset_of_card_le hs (by
        rw [card_erase_of_mem (by simp [hp.1, hp.2.1]), card_erase_of_mem (by simp [ha'.2]), hKcc,
          hd p hph])
      have : b ∈ Q.neighborFinset p := by
        rw [he]; simp [hbK, hab.ne.symm, Ne.symm hp.2.2.1]
      simpa using this
    have hp1 := hp p (by rw [hpqe]; simp)
    have hq1 := hp q (by rw [hpqe]; simp)
    have hpm : p ∈ Kᶜ \ {a, b, c} := by rw [hpqe]; simp
    have hqm : q ∈ Kᶜ \ {a, b, c} := by rw [hpqe]; simp
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hpm hqm
    have hs : ({a, c, p, q} : Finset β) ⊆ Q.neighborFinset b := by
      simp [insert_subset_iff, hab.symm, hadj, hp1.symm, hq1.symm]
    have := card_le_card hs
    rw [hd b hbh, card_insert_of_notMem, card_insert_of_notMem, card_pair hpq] at this
    · omega
    · simp [Ne.symm hpm.2.2.2, Ne.symm hqm.2.2.2]
    · simp [hac.ne, Ne.symm hpm.2.1, Ne.symm hqm.2.1]
  -- the contributions
  have ta : triAt Q a = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have hay : Q.Adj a y := by simpa using hy
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz
    simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hz
    by_cases hyh : y = h
    · subst hyh
      rcases hhn z hz.2 with h' | rfl
      · by_cases hzy : z = y
        · exact hz.2.ne hzy.symm
        · exact hKout z h' hzy a ha'.2 hz.1
      · exact hz.1.ne rfl
    by_cases hzh : z = h
    · subst hzh
      rcases hhn y hz.2.symm with h' | rfl
      · exact hKout y h' hyh a ha'.2 hay
      · exact hay.ne rfl
    exact hanb y z hay hz.1 hyh hzh hz.2.ne hz.2
  have th : triAt Q h ≤ 6 := by
    have haN : a ∈ Q.neighborFinset h := by simpa using ha'.1
    rw [triAt, ← insert_erase haN, sum_insert (notMem_erase _ _), insert_erase haN]
    have h1 : #(Q.neighborFinset h ∩ Q.neighborFinset a) = 0 := by
      have h2 := sum_eq_zero_iff.1 ta h (by simpa using ha'.1.symm)
      rwa [inter_comm] at h2
    rw [h1, zero_add]
    have h3 : #((Q.neighborFinset h).erase a) = 3 := by rw [card_erase_of_mem haN, hh]
    rw [show 6 = #((Q.neighborFinset h).erase a) • 2 by rw [h3]; rfl]
    refine sum_le_card_nsmul _ _ _ fun y hy => ?_
    have hyh : Q.Adj h y := by simpa using (mem_erase.1 hy).2
    have h5 : Q.neighborFinset h ∩ Q.neighborFinset y ⊆ (Q.neighborFinset y).erase h := by
      rw [inter_comm]; exact inter_subset_erase h
    have := card_le_card h5
    rwa [card_erase_of_mem (by simpa using hyh.symm), hd y hyh.ne.symm] at this
  have tK : ∑ x ∈ K.erase h, triAt Q x ≤ 18 := by
    have := sum_le_card_nsmul (K.erase h) (fun x => triAt Q x) 6 fun x hx =>
      triAt_le 3 (hd x (mem_erase.1 hx).1)
    rwa [card_erase_of_mem hhK, hKc] at this
  have tR : ∑ x ∈ Kᶜ.erase a, triAt Q x ≤ 16 := by
    have := sum_le_card_nsmul (Kᶜ.erase a) (fun x => triAt Q x) 4 fun x hx => by
      obtain ⟨hxa, hxK⟩ := mem_erase.1 hx
      rw [mem_compl] at hxK
      refine (h4 x fun h' => hxK (h' ▸ hhK)).resolve_right fun h' => ?_
      exact hout x hxK hxa h hhK (by simpa using h'.1)
    rwa [card_erase_of_mem (by simp [ha'.2]), hKcc] at this
  have e1 : ∑ x, triAt Q x = ∑ x ∈ K, triAt Q x + ∑ x ∈ Kᶜ, triAt Q x :=
    (sum_add_sum_compl K _).symm
  rw [← add_sum_erase _ _ hhK, ← add_sum_erase _ _ (mem_compl.2 ha'.2), ta] at e1
  omega

end nine

end EdgeCriticalTreeTriples
