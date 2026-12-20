import Conjectures.PCFFirstOutside

/-! Color witnesses from ordered nonedges. Both orders of the same
pair give the same target set of proposers. -/

namespace PCF.FirstLaw
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {x : V} {f g : V → Option C}

def two (G : Finset (V × V)) (L : V → Finset C) (c : C) :=
  (G.filter fun p => c ∈ L p.1 ∩ L p.2).image fun p => ({p.1,p.2} : Finset V)

theorem mem_two {L : V → Finset C} {c : C} {T : Finset V} :
    T ∈ two (gaps N x) L c ↔ ∃ i ∈ N x, ∃ j ∈ N x,
      i ≠ j ∧ j ∉ N i ∧ c ∈ L i ∧ c ∈ L j ∧ T = {i,j} := by
  simp only [two,gaps,mem_image,mem_filter,mem_offDiag,mem_inter]
  constructor
  · rintro ⟨⟨i,j⟩,⟨⟨⟨hi,hj,ne⟩,hn⟩,hc,hc'⟩,he⟩
    exact ⟨i,hi,j,hj,ne,hn,hc,hc',he.symm⟩
  · rintro ⟨i,hi,j,hj,ne,hn,hc,hc',rfl⟩
    exact ⟨(i,j),⟨⟨⟨hi,hj,ne⟩,hn⟩,hc,hc'⟩,rfl⟩

theorem two_good {L : V → Finset C} (incl : ∀ i, L i ⊆ A i) (c : C) (T : Finset V)
    (h : T ∈ two (gaps N x) L c) :
    T ⊆ N x ∧ T.card = 2 ∧ ∀ i ∈ T, c ∈ A i := by
  obtain ⟨i,hi,j,hj,ne,_,hc,hc',rfl⟩ := mem_two.mp h
  simp [insert_subset_iff,hi,hj,ne,incl i hc,incl j hc']

private theorem image_bound (G : Finset (V × V)) :
    G.card ≤ 2 * (G.image fun p => ({p.1,p.2} : Finset V)).card := by
  let F (p : V × V) := ({p.1,p.2} : Finset V)
  rw [card_eq_sum_card_image F G,mul_comm 2,← sum_const_nat (s:=G.image F)
    (f:=fun _ => 2) (fun _ _ => rfl)]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp ht
  have sub : G.filter (fun p => F p = F (i,j)) ⊆ {(i,j),(j,i)} := by
    rintro ⟨a,b⟩ h
    have he : ({a,b} : Finset V) = {i,j} := (mem_filter.mp h).2
    have ha : a = i ∨ a = j := by simpa [he] using (show a ∈ ({i,j} : Finset V) by rw [← he]; simp)
    have hb : b = i ∨ b = j := by simpa using (show b ∈ ({i,j} : Finset V) by rw [← he]; simp)
    have hi : i = a ∨ i = b := by simpa using (show i ∈ ({a,b} : Finset V) by rw [he]; simp)
    have hj : j = a ∨ j = b := by simpa using (show j ∈ ({a,b} : Finset V) by rw [he]; simp)
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  exact (card_le_card sub).trans (card_le_two)

variable [Fintype C]

theorem two_card (G : Finset (V × V)) (L : V → Finset C) :
    ∑ p ∈ G, ((L p.1 ∩ L p.2).card:ℝ) ≤ 2 * ∑ c, ((two G L c).card:ℝ) := by
  have he (p : V × V) : ((L p.1 ∩ L p.2).card:ℝ) =
      ∑ c, if c ∈ L p.1 ∩ L p.2 then (1:ℝ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp
  simp only [he]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro c _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast image_bound (G.filter fun p => c ∈ L p.1 ∩ L p.2)

theorem score_two (simple : Simple N) (h : ∀ i, i ∉ N x → g i = f i) (A : V → Finset C) :
    score (two (gaps N x) (outside N A (N x) f)) (N x) g ≤ slack (A x) (keep N g) (N x) := by
  apply score_slack
  intro c hc
  obtain ⟨i,hi,j,hj,ne,hn,hc,hc',he⟩ := mem_two.mp hc
  have hn' : i ∉ N j := fun h => hn (simple.symm h)
  have gi : g i = some c := (mem_filter.mp
    (show i ∈ fiber g (N x) c by rw [he]; simp)).2
  have gj : g j = some c := (mem_filter.mp
    (show j ∈ fiber g (N x) c by rw [he]; simp)).2
  have ki := outside_keep h hc gi (by rw [he]; simp [simple.loopless,hn])
  have kj := outside_keep h hc' gj (by rw [he]; simp [simple.loopless,hn'])
  have sub : ({i,j} : Finset V) ⊆ fiber (keep N g) (N x) c := by
    simp [insert_subset_iff,fiber,hi,hj,ki,kj]
  exact Or.inr (le_trans (by simp [ne]) (card_le_card sub))

end
end PCF.FirstLaw
