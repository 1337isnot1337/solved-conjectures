import Conjectures.PropertySConstruction

/-! # Uniform counterexamples

Take more than 328r copies. A monochromatic edge in each copy gives
a color and size, with at most 328 possible records. Group equal records
and add head vertices in one further copy to reach the exact order.
-/

noncomputable section
namespace PropertyS
open Finset
open scoped Classical

abbrev Copies (r : ℕ) := Fin (328*r+1)
abbrev Blowup (r : ℕ) := Σ _ : Copies r, V
variable {r : ℕ}

structure Grouping (r : ℕ) where
  active : Finset (Copies r)
  extraCopy : Copies r
  fresh : extraCopy ∉ active
  padding : Finset V

def group (F : Copies r → Edge V) (z : Grouping r) : Edge (Blowup r) where
  verts := (z.active.sigma fun i => (F i).verts) ∪
    (({z.extraCopy} : Finset _).sigma fun _ => z.padding)
  tails := z.active.sigma fun i => (F i).tails

theorem group_safe (F G : Copies r → Edge V) (z w : Grouping r) (h : ∀ i, Safe (F i) (G i)) :
    Safe (group F z) (group G w) := by
  rintro ⟨i,x⟩ hx hx'
  obtain ⟨hi,hx⟩ := mem_sigma.mp hx
  obtain ⟨hi',hx'⟩ := mem_sigma.mp hx'
  obtain ⟨y,hne,hy,hy'⟩ := h i x hx hx'
  exact ⟨⟨i,y⟩,by simp [hne],mem_union.mpr (.inl (mem_sigma.mpr ⟨hi,hy⟩)),
    mem_union.mpr (.inl (mem_sigma.mpr ⟨hi',hy'⟩))⟩

theorem group_valid (F : Copies r → Edge V) (z : Grouping r)
    (hv : ∀ i, Valid (F i) (fun n => 3 ≤ n ∧ n ≤ 163))
    (hs : z.padding.card < z.active.card)
    (hr : (∑ i ∈ z.active, (F i).verts.card) + z.padding.card = r) :
    Valid (group F z) (· = r) := by
  have he : (group F z).verts.card =
      (∑ i ∈ z.active, (F i).verts.card) + z.padding.card := by
    unfold group
    rw [card_union_of_disjoint]
    · simp
    · rw [disjoint_left]
      rintro ⟨i,x⟩ hi hx
      have ha : i ∈ z.active := (mem_sigma.mp hi).1
      have hb : i = z.extraCopy := mem_singleton.mp (mem_sigma.mp hx).1
      exact z.fresh (hb ▸ ha)
  have ht : (group F z).tails.card = ∑ i ∈ z.active, (F i).tails.card := card_sigma ..
  refine ⟨?_,?_,?_,he.trans hr⟩
  · rintro ⟨i,x⟩ hi
    obtain ⟨ha,hx⟩ := mem_sigma.mp hi
    exact mem_union.mpr (.inl (mem_sigma.mpr ⟨ha,(hv i).1 hx⟩))
  · have h := sum_le_sum (s := z.active) (f := fun i => (F i).tails.card + 1)
      (g := fun i => (F i).verts.card) (fun i _ => (hv i).2.1)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h
    rw [he,ht]
    omega
  · have h := sum_le_sum (s := z.active) (f := fun i => (F i).verts.card + 1)
      (g := fun i => 2*(F i).tails.card) (fun i _ => (hv i).2.2.1)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← Finset.mul_sum] at h
    rw [he,ht]
    omega

theorem choose_group (hr : 26569 ≤ r) (c : Blowup r → Bool) (F : Copies r → Edge V)
    (hv : ∀ i, Valid (F i) (fun n => 3 ≤ n ∧ n ≤ 163))
    (hc : ∀ i, ∃ b, ∀ x ∈ (F i).verts, c ⟨i,x⟩ = b) :
    ∃ z, Valid (group F z) (· = r) ∧ ∃ b, ∀ x ∈ (group F z).verts, c x = b := by
  choose color hcolor using hc
  let tag (i : Copies r) : Fin 164 × Bool :=
    (⟨(F i).verts.card, Nat.lt_succ_of_le (hv i).2.2.2.2⟩,color i)
  obtain ⟨⟨n,b⟩,s,hs,hf⟩ := pigeon tag (n := r) (by simp [Copies])
  let d := n.val
  have info (i) (hi : i ∈ s) : (F i).verts.card = d ∧
      ∀ x ∈ (F i).verts, c ⟨i,x⟩ = b := by
    have hh := hf i hi
    exact ⟨congrArg (fun a => a.1.val) hh,fun x hx =>
      (hcolor i x hx).trans (congrArg Prod.snd hh)⟩
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have hd : 3 ≤ d ∧ d ≤ 163 := (info a ha).1 ▸ (hv a).2.2.2
  have hp : 0 < d := by omega
  have hb := Nat.mod_lt r hp
  have hn : d ≤ r/d := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith)
  obtain ⟨I,hI,hcard⟩ := exists_subset_card_eq
    (show r/d ≤ (s.erase a).card by rw [card_erase_of_mem ha,hs]; exact Nat.div_le_self ..)
  obtain ⟨B,hB,hcard'⟩ := exists_subset_card_eq
    (show r%d ≤ (F a).verts.card by rw [(info a ha).1]; exact hb.le)
  let z : Grouping r := ⟨I,a,fun h => notMem_erase _ _ (hI h),B⟩
  have hi {i} (h : i ∈ I) : i ∈ s := (mem_erase.mp (hI h)).2
  refine ⟨z,group_valid F z hv ?_ ?_,b,?_⟩
  · exact show B.card < I.card by omega
  · change (∑ i ∈ I, (F i).verts.card) + B.card = r
    rw [sum_congr rfl (fun i h => (info i (hi h)).1), sum_const,smul_eq_mul,hcard,hcard',mul_comm]
    exact Nat.div_add_mod r d
  · rintro ⟨i,x⟩ hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨h₁,h₂⟩ := mem_sigma.mp h
      exact (info i (hi h₁)).2 _ h₂
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp h
    have hia : i = a := mem_singleton.mp h₁
    subst i
    exact (info _ ha).2 _ (hB h₂)

theorem uniform_witness (hr : 26569 ≤ r) : Witness (Blowup r) (· = r) := by
  obtain ⟨E,hE,hS⟩ := counter
  let F (c : Blowup r → Bool) (i : Copies r) := E (fun x => c ⟨i,x⟩)
  have h (c : Blowup r → Bool) := choose_group hr c (F c)
    (fun _ => (hE _).1) (fun _ => (hE _).2)
  choose z hz using h
  exact ⟨fun c => group (F c) (z c),hz,
    fun c d => group_safe _ _ _ _ fun _ => hS _ _⟩

theorem uniform (hr : 26569 ≤ r) :
    ∃ H : Graph (Blowup r), H.S ∧ ¬ H.B ∧
      ∀ e ∈ H.edges, (H.heads e).Nonempty ∧ e.card = r :=
  realize (uniform_witness hr)

theorem conjecture_five_false :
    ¬ ∀ (α : Type) [Fintype α] (H : Graph α), H.S → H.B := by
  intro h
  obtain ⟨H,hs,hb,_⟩ := counterexample.2
  exact hb (h V H hs)

end PropertyS
