import WildRedrawEdges

/-!
# Losses of old labels under a Steiner redraw

Count only the labels that disappear. An old block disappears exactly
when it loses all three labels.
-/

namespace WildFour.Factorization.Rooted.Design.Redraw
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  (F G : Factorization V C) (z : V) (S : Finset C)

/-- Assumptions on the two one-factorizations. Colours are named by
their root mates, and the colours outside S keep their matchings. -/
structure FromSteiner : Prop where
  size : Fintype.card V = 34
  old : (blocks F z).card = 176
  names : ∀ d, G.mate d z = F.mate d z
  keep : ∀ d ∉ S, G.mate d = F.mate d

def lost (T : Finset V) := F.doubles (insert z T) \ G.doubles (insert z T)

def vanished := (blocks F z \ blocks G z).card

variable {F G z S} (h : FromSteiner F G z S)
include h

/-- On an old block, any colour whose root mate is present is a label. -/
theorem FromSteiner.full {T : Finset V} (ht : T ∈ blocks F z) {d : C}
    (m : F.mate d z ∈ T) : d ∈ F.doubles (insert z T) := by
  let f := fun c => F.mate c z
  have eq : (F.doubles (insert z T)).image f = T := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
      exact mate_mem F z (mem_filter.mp ht).1 hc
    rw [card_image_of_injective _ (F.colour_mate_inj z), (block F z ht).2.1]
    exact ((all_three F z h.size).mp h.old T ht).ge
  have hd : f d ∈ (F.doubles (insert z T)).image f := eq.symm ▸ m
  obtain ⟨a,ha,eq⟩ := mem_image.mp hd
  exact (F.colour_mate_inj z eq) ▸ ha

theorem FromSteiner.loss {T : Finset V} (ht : T ∈ blocks F z) :
    (lost F G z T).card + wt G z T = 3 := by
  have sub : G.doubles (insert z T) ⊆ F.doubles (insert z T) := by
    intro d hd
    apply h.full ht
    rw [← h.names d]
    exact mate_mem G z (mem_filter.mp ht).1 hd
  exact (card_sdiff_add_card_eq_card sub).trans ((all_three F z h.size).mp h.old T ht)

theorem FromSteiner.charged {T : Finset V} (ht : T ∈ blocks F z) : lost F G z T ⊆ S := by
  intro d hd
  obtain ⟨old,no⟩ := mem_sdiff.mp hd
  by_contra out
  apply no
  rw [closes G z (mem_filter.mp ht).1, h.keep d out]
  exact (closes F z (mem_filter.mp ht).1 d).mp old

theorem FromSteiner.loss_total :
    (∑ T ∈ blocks F z, (lost F G z T).card) + unchanged F G z S = 16 * S.card := by
  rw [unchanged,← sum_add_distrib,← label_total F z S h.size]
  refine sum_congr rfl fun T ht => ?_
  have eq : lost F G z T = (S ∩ F.doubles (insert z T)) \ G.doubles (insert z T) := by
    ext d
    exact ⟨fun hd => mem_sdiff.mpr ⟨mem_inter.mpr ⟨h.charged ht hd,(mem_sdiff.mp hd).1⟩,
      (mem_sdiff.mp hd).2⟩,fun hd => mem_sdiff.mpr
      ⟨(mem_inter.mp (mem_sdiff.mp hd).1).2,(mem_sdiff.mp hd).2⟩⟩
  rw [eq,card_sdiff_add_card_inter]

theorem FromSteiner.loss_pairs :
    (∑ T ∈ blocks F z, (lost F G z T).card.choose 2) ≤ S.card.choose 2 := by
  have le := card_filter_le (S.powersetCard 2) (· ∈ squares F z)
  rw [square_count_on F z S,card_powersetCard] at le
  refine le_trans (sum_le_sum fun T ht => ?_) le
  rw [← card_powersetCard,← card_powersetCard]
  exact card_le_card (powersetCard_mono (subset_inter (h.charged ht) sdiff_subset))

/-- Exactly one new label outside the old support for each old label lost. -/
theorem FromSteiner.outside :
    (∑ T ∈ blocks G z \ blocks F z, wt G z T) = ∑ T ∈ blocks F z, (lost F G z T).card := by
  have eq := sum_congr (s₁ := blocks F z) rfl fun _ ht => h.loss ht
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),h.old] at eq
  have all := sum_filter_add_sum_filter_not (blocks G z) (· ∈ blocks F z) (wt G z)
  rw [filter_mem_eq_inter,filter_notMem_eq_sdiff,labels G z h.size, inter_comm] at all
  have overlap : (∑ T ∈ blocks F z ∩ blocks G z, wt G z T) = ∑ T ∈ blocks F z, wt G z T := by
    rw [← filter_mem_eq_inter]
    exact sum_filter_of_ne fun T ht ne =>
      mem_filter.mpr ⟨(mem_filter.mp ht).1,Nat.pos_of_ne_zero ne⟩
  rw [overlap] at all
  omega

/-- A double on an old block is exactly one lost label there. -/
theorem FromSteiner.doubles :
    (∑ T ∈ blocks F z, (lost F G z T).card) + 3 * vanished F G z ≤
      2 * S.card.choose 2 + hist G z 2 := by
  have row (T) (ht : T ∈ blocks F z) :
      (lost F G z T).card + 3 * (if T ∉ blocks G z then 1 else 0) =
      2 * (lost F G z T).card.choose 2 + (if wt G z T = 2 then 1 else 0) := by
    have eq := h.loss ht
    have test : T ∈ blocks G z ↔ 0 < wt G z T :=
      ⟨fun ht => (mem_filter.mp ht).2, fun p => mem_filter.mpr ⟨(mem_filter.mp ht).1,p⟩⟩
    have cases : (lost F G z T).card = 0 ∨ (lost F G z T).card = 1 ∨
        (lost F G z T).card = 2 ∨ (lost F G z T).card = 3 := by omega
    have test' : T ∉ blocks G z ↔ wt G z T = 0 := by rw [not_iff_not.mpr test]; omega
    rw [if_congr test' rfl rfl]
    rcases cases with e|e|e|e <;> rw [e] <;> simp [Nat.choose] <;> split_ifs <;> omega
  have eq := sum_congr rfl row
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← card_filter,← card_filter,
    filter_notMem_eq_sdiff] at eq
  rw [vanished,eq]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ h.loss_pairs) (card_le_card ?_)
  intro T ht
  obtain ⟨inF,two⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp inF).1,by omega⟩,two⟩

/-- Both bounds account for b disappeared blocks as well as λ unchanged edges. -/
theorem FromSteiner.refined :
    (blocks G z).card + unchanged F G z S + vanished F G z ≤ 176 + 16 * S.card ∧
    16 * S.card + 3 * vanished F G z ≤
      hist G z 2 + unchanged F G z S + S.card * (S.card - 1) := by
  have bound := (weight_bounds G z (show blocks G z \ blocks F z ⊆ blocks G z
    from sdiff_subset)).1
  rw [h.outside] at bound
  have c₁ := card_sdiff_add_card_inter (blocks G z) (blocks F z)
  have c₂ := card_sdiff_add_card_inter (blocks F z) (blocks G z)
  rw [inter_comm,h.old] at c₂
  have d := h.doubles
  rw [Nat.choose_two_right] at d
  have := h.loss_total
  unfold vanished at *
  omega

end WildFour.Factorization.Rooted.Design.Redraw
