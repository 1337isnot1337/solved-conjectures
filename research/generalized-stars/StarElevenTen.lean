import StarElevenCommon
import StarElevenOutside

/-!
# Excluding seventeen four-cliques on ten points

At most two points have clique degree below seven. Every point of
degree seven must miss one of them, by counting triples meeting the
three points outside its closed neighbourhood. The two low points
would then have no common neighbour.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V : Finset A} {x : A}

private theorem degree_sum {r : ℕ} (u : Uniform E r) (sub : ∀ F ∈ E, F ⊆ V) :
    ∑ v ∈ V, linkDegree E {v} = E.card * r := by
  have total := sum_linkDegree_on u 1 V sub
  rw [powersetCard_one, sum_map, Nat.choose_one_right] at total
  exact total

/-- The seven triples opposite a high point are part of the host. -/
private theorem opposite (s : Setup E H V) (x : A) :
    linkFamily E {x} ⊆ powersetCard 3 (nbr E x) ∩ H := by
  intro T ht
  have sub : T ⊆ nbr E x := subset_biUnion_of_mem id ht
  obtain ⟨F, hf, rfl⟩ := mem_image.mp ht
  obtain ⟨ef, xf⟩ := mem_filter.mp hf
  have sz : (F \ {x}).card = 3 := by
    rw [card_sdiff_of_subset xf, s.uniform F ef, card_singleton]
  refine mem_inter.mpr ⟨mem_powersetCard.mpr ⟨sub, sz⟩, ?_⟩
  rw [s.shadow]
  exact mem_biUnion.mpr ⟨F, ef, mem_powersetCard.mpr ⟨sdiff_subset, sz⟩⟩

private theorem low_data (s : Setup E H V) (size : V.card = 10) (count : E.card = 17)
    (cap : ∀ v ∈ V, linkDegree E {v} ≤ 7) :
    (V.filter fun v => linkDegree E {v} < 7).card ≤ 2 ∧
    ∀ v ∈ V, 5 ≤ (nbr E v).card := by
  have deficit : ∑ v ∈ V, (7 - linkDegree E {v}) = 2 := by
    have total : (∑ v ∈ V, (7 - linkDegree E {v})) + (∑ v ∈ V, linkDegree E {v}) =
        ∑ _ ∈ V, (7 : ℕ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v hv => Nat.sub_add_cancel (cap v hv)
    rw [degree_sum s.uniform s.inside, count, sum_const, size, smul_eq_mul] at total
    omega
  constructor
  · rw [card_filter, ← deficit]
    exact sum_le_sum fun v _ => by split <;> omega
  intro v hv
  have single := single_le_sum (f := fun v => 7 - linkDegree E {v})
    (fun _ _ => Nat.zero_le _) hv
  rw [deficit] at single
  have bound := card_le_card ((opposite s v).trans inter_subset_left)
  rw [linkFamily_card, card_powersetCard] at bound
  by_contra small
  have few := bound.trans (Nat.choose_le_choose 3 (show (nbr E v).card ≤ 4 by omega))
  rw [show Nat.choose 4 3 = 4 by decide] at few
  omega

/-- A high point accounts for at least eighteen of at most thirty-six
triples within its closed neighbourhood. The remaining triples cannot
support three more high points outside. -/
private theorem high_misses (s : Setup E H V) (size : V.card = 10)
    (high : ∀ v ∈ V, 7 ≤ linkDegree E {v} → (nbr E v).card = 6 ∧ linkDegree H {v} = 11)
    (hx : x ∈ V) (many : 7 ≤ linkDegree E {x}) :
    ∃ p ∈ V, linkDegree E {p} < 7 ∧ p ∉ nbr E x := by
  obtain ⟨six, eleven⟩ := high x hx many
  let Z := V \ insert x (nbr E x)
  have out : x ∉ nbr E x := fun h => (mem_nbr.mp h).1 rfl
  have three : Z.card = 3 := by
    unfold Z
    rw [card_sdiff_of_subset (insert_subset hx (s.nbr_subset x)),
      size, card_insert_of_notMem out, six]
  by_contra! bad
  have big := outside_many s three (fun z hz =>
    high z (mem_sdiff.mp hz).1 (le_of_not_gt fun l =>
      (mem_sdiff.mp hz).2 (mem_insert_of_mem (bad z (mem_sdiff.mp hz).1 l))))
  have total : H.card * 3 ≤ 110 := by
    rw [← degree_sum s.host_uniform s.host_inside]
    exact (sum_le_sum (s := V) (fun v _ => s.cap v)).trans_eq (by
      rw [sum_const, size, smul_eq_mul])
  let X := H.filter ({x} ⊆ ·)
  have separate : Disjoint X (linkFamily E {x}) := by
    refine disjoint_left.mpr fun T hT ht => out ?_
    have sub := (mem_powersetCard.mp (mem_inter.mp (opposite s x ht)).1).1
    exact sub (singleton_subset_iff.mp (mem_filter.mp hT).2)
  have inner : X ∪ linkFamily E {x} ⊆ H.filter (fun T => Disjoint T Z) := by
    intro T ht
    have mem : T ∈ H ∧ T ⊆ insert x (nbr E x) := by
      rcases mem_union.mp ht with h | h
      · obtain ⟨t, xt⟩ := mem_filter.mp h
        exact ⟨t, s.host_nbr t (singleton_subset_iff.mp xt)⟩
      obtain ⟨t, m⟩ := mem_inter.mp (opposite s x h)
      exact ⟨m, (mem_powersetCard.mp t).1.trans (subset_insert _ _)⟩
    exact mem_filter.mpr ⟨mem.1, disjoint_of_subset_left mem.2 sdiff_disjoint.symm⟩
  have bound := card_le_card inner
  change X.card = 11 at eleven
  rw [card_union_of_disjoint separate, eleven, linkFamily_card] at bound
  have split := card_filter_add_card_filter_not (s := H) (fun T => Disjoint T Z)
  omega

/-- On ten points the incidence bound cannot be tight enough to
contain a seventeenth clique when all clique degrees are at most seven. -/
theorem ten_impossible (setup : Setup E H V) (size : V.card = 10) (count : E.card = 17)
    (cap : ∀ v ∈ V, linkDegree E {v} ≤ 7)
    (high : ∀ v ∈ V, 7 ≤ linkDegree E {v} → (nbr E v).card = 6 ∧ linkDegree H {v} = 11) :
    False := by
  let L := V.filter fun v => linkDegree E {v} < 7
  obtain ⟨few, many⟩ := low_data setup size count cap
  change L.card ≤ 2 at few
  have miss (v) (hv : v ∈ V) (h : v ∉ L) : ∃ p ∈ L, p ∉ nbr E v := by
    obtain ⟨p, hp, low, out⟩ := high_misses setup size high hv
      (le_of_not_gt fun l => h (mem_filter.mpr ⟨hv, l⟩))
    exact ⟨p, mem_filter.mpr ⟨hp, low⟩, out⟩
  obtain ⟨x, hx, top⟩ := exists_mem_notMem_of_card_lt_card (show L.card < V.card by omega)
  obtain ⟨p, hp, _⟩ := miss x hx top
  have pv := (mem_filter.mp hp).1
  have pn := many p pv
  obtain ⟨u, up, hu⟩ := exists_mem_notMem_of_card_lt_card
    (show L.card < (nbr E p).card by omega)
  obtain ⟨q, hq, out⟩ := miss u (setup.nbr_subset p up) hu
  have ne : p ≠ q := by
    obtain ⟨np, F, hf, pf, uf⟩ := mem_nbr.mp up
    exact fun eq => out (eq ▸ mem_nbr.mpr ⟨np.symm, F, hf, uf, pf⟩)
  have pair : ({p,q} : Finset A) = L := eq_of_subset_of_card_le
    (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [card_pair ne]; exact few)
  have qv := (mem_filter.mp hq).1
  obtain ⟨v, hv, vp, vq⟩ := common_nbr setup size pv qv ne pn (many q qv)
  have all : L ⊆ nbr E v := by rw [← pair]; exact insert_subset vp (singleton_subset_iff.mpr vq)
  obtain ⟨r, hr, absent⟩ := miss v hv (fun h => (mem_nbr.mp (all h)).1 rfl)
  exact absent (all hr)

end Stars.Eleven
