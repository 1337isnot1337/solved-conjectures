import WildTightFinish

/-!
# No eight pairwise tight colours

Outside the common ten-set the colours commute. Their orbits
have size a power of two, and a nonempty orbit of eight different
matchings has size at least nine. This is impossible on 24 points.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {F : Factorization V C} {K : Finset C} {S : Finset V} {x : V}

private theorem orbit (st : Stable F K S) (hx : x ∈ S)
    (comm : ∀ a ∈ K, ∀ b ∈ K, ∀ y ∈ S,
      F.mate a (F.mate b y) = F.mate b (F.mate a y)) :
    ∃ U ⊆ S, x ∈ U ∧ Stable F K U ∧ (∃ n : ℕ, U.card = 2^n) ∧
      ∀ W, x ∈ W → Stable F K W → U ⊆ W := by
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp [Stable],⟨0,by simp⟩,
      fun W h _ => singleton_subset_iff.mpr h⟩
  | @insert d K _ ih =>
    have sub := subset_insert d K
    obtain ⟨U,us,xu,act,⟨n,sz⟩,least⟩ := ih (st.restrict sub)
      (fun a ha b hb => comm a (sub ha) b (sub hb))
    let T := U.image (F.mate d)
    have same : T.card = U.card := card_image_of_injective _ (F.mate_inj d)
    have ts : T ⊆ S := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact st d (mem_insert_self ..) _ (us hz)
    have alt : Stable F K T := by
      intro a ha y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      rw [comm a (sub ha) d (mem_insert_self ..) z (us hz)]
      exact mem_image_of_mem _ (act a ha _ hz)
    refine ⟨U ∪ T,union_subset us ts,mem_union_left _ xu,?_,?_,?_⟩
    · intro a ha y hy
      rcases mem_insert.mp ha with rfl|i
      · rcases mem_union.mp hy with h|h
        · exact mem_union_right _ (mem_image_of_mem _ h)
        obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        rw [F.invol]
        exact mem_union_left _ hz
      · exact (mem_union.mp hy).elim (fun h => mem_union_left _ (act a i _ h))
          (fun h => mem_union_right _ (alt a i _ h))
    · by_cases h : x ∈ T
      · exact ⟨n,by rw [union_eq_right.mpr (least T h alt),same,sz]⟩
      have l := least _ (mem_sdiff.mpr ⟨xu,h⟩) (act.diff alt)
      have sep : Disjoint U T := disjoint_left.mpr fun _ m => (mem_sdiff.mp (l m)).2
      exact ⟨n+1,by rw [card_union_of_disjoint sep,same,sz,pow_succ,mul_two]⟩
    · intro W hw sw
      have u := least _ hw (sw.restrict sub)
      refine union_subset u ?_
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact sw d (mem_insert_self ..) _ (u hz)

variable [Fintype V] [Fintype C]

theorem no_eight (F : Factorization V C) (nv : Fintype.card V = 34) :
    Free (tight F) univ 8 := by
  rintro ⟨K,_,sz,cl⟩
  obtain ⟨H,ten,st⟩ := ten_clique nv (by omega : 4 ≤ K.card) cl
  let S := univ \ H
  have count : S.card = 24 := by
    rw [show S = univ \ H by rfl,card_sdiff_of_subset (subset_univ _),card_univ,nv,ten]
  have act : Stable F K S := (show Stable F K univ from fun _ _ _ _ => mem_univ _).diff st
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have comm (a) (ha : a ∈ K) (b) (hb : b ∈ K) (y) (hy : y ∈ S) :
      F.mate a (F.mate b y) = F.mate b (F.mate a y) := by
    by_cases ne : a = b
    · rw [ne]
    have ab : Good F a b := ⟨ne,cl _ ha _ hb ne⟩
    have sub := leftover_subset nv (card_pair ne) ab.full ten
      (st.restrict (show ({a,b} : Finset C) ⊆ K by simp [insert_subset_iff,ha,hb]))
    exact ab.square.mp (fun p => (mem_sdiff.mp hy).2 (sub p))
  obtain ⟨U,sub,m,u,⟨n,s⟩,_⟩ := orbit act hx comm
  have l := u.large (card_pos.mpr ⟨x,m⟩)
  have r := card_le_card sub
  have small : n < 5 := by
    by_contra! h
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have val : U.card = 16 := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with h|h|h|h|h <;>
      rw [h] at s <;> norm_num at s <;> omega
  have diff := card_sdiff_add_card_eq_card sub
  have := (act.diff u).large (by omega)
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
