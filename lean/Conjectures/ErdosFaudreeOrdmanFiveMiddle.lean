import Conjectures.ErdosFaudreeOrdmanFiveGram

/-! Coordinate data for five covers after excluding the large star.
Label and ordered-triple entries are rounded down to millionths. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift Packing
open scoped Classical
noncomputable section

def label : ℕ → ℕ
  | 1 => 1000000
  | 2 => 545893
  | 3 => 454972
  | 4 => 454697
  | _ => 0

def tri : ℕ → ℕ
  | 2 => 64117
  | 3 => 53489
  | 4 => 44095
  | _ => 0

def unused : ℕ → ℕ
  | 2 => 330
  | 3 => 276
  | 4 => 103
  | _ => 0

def room (i : Face) : ℝ := (unused i.card:ℝ)/1000

def prod (a b d : ℕ) : ℕ :=
  d*label a*label b + commonTriples 5 a b d*tri a*tri b

def plain := angles (fun a => (label a:ℝ)/1000000) (fun a => (tri a:ℝ)/1000000)

def vector (u : Fin 5 → ℝ) (i : Face) :=
  if i = univ then (Sum.elim u (fun _ => 0) : Axis 5 → ℝ) else plain i

theorem plain_gram (i j : Face) :
    gram plain i j = (prod i.card j.card (i ∩ j).card:ℝ)/10^12 := by
  rw [plain,angles_gram,prod]
  push_cast
  ring

theorem gram_regular {u : Fin 5 → ℝ} {i j : Face} (hi : i ≠ univ) (hj : j ≠ univ) :
    gram (vector u) i j = (prod i.card j.card (i ∩ j).card:ℝ)/10^12 := by
  rw [← plain_gram]
  simp only [gram,vector,ite_eq_right hi,ite_eq_right hj]

theorem gram_arm (u : Fin 5 → ℝ) {i : Face} (hi : i ≠ univ) :
    gram (vector u) univ i = (∑ c ∈ i, u c) * ((label i.card:ℝ)/1000000) := by
  rw [gram,Fintype.sum_sum_type]
  simp only [vector,ite_true,ite_eq_right hi,Sum.elim_inl,Sum.elim_inr,zero_mul,
    sum_const_zero,add_zero,plain,angles,mul_ite,mul_zero,sum_ite_mem,univ_inter,← sum_mul]

theorem proper {i : Face} (hi : i ≠ univ) : i.card < 5 := by
  by_contra! he
  exact hi (eq_of_subset_of_card_le (subset_univ _) (by simpa using he))

theorem room_nn (i : Face) : 0 ≤ room i := by unfold room; positivity

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {u : Fin 5 → ℝ}

theorem Entries.diag (a : Entries Y x u) (i : Face) :
    gram (vector u) i i + room i ≤ 1 := by
  by_cases hi : i = univ
  · subst i
    rw [gram,Fintype.sum_sum_type]
    simpa [vector,room,unused,pow_two] using a.norm
  rw [gram_regular hi hi,inter_self,room]
  have tab : ∀ b ∈ range 5, prod b b b + 10^9*unused b ≤ 10^12 := by decide +kernel
  have he : (prod i.card i.card i.card : ℝ) + 10^9 * unused i.card ≤ 10^12 :=
    by exact_mod_cast tab _ (mem_range.mpr (proper hi))
  linarith only [he]

theorem Entries.coordinates (a : Entries Y x u) :
    Allocation.Coordinates (masks 5) (vector u) := by
  have nn (i : Face) (s : Axis 5) : 0 ≤ vector u i s := by
    by_cases hi : i = univ
    · rw [vector,ite_eq_left hi]
      rcases s with c|c
      · exact le_trans (by norm_num) (a.floor c)
      exact le_rfl
    rw [vector,ite_eq_right hi]
    exact angles_nn (fun _ => by positivity) (fun _ => by positivity) i s
  refine ⟨nn,?_,fun i => by linarith only [a.diag i,room_nn i]⟩
  intro i j s hi hj
  rcases s with c|⟨c,d,e⟩
  · simp only [meet,masks,mem_filter,mem_univ,true_and]
    refine ⟨c,?_,?_⟩
    · by_contra hn
      have h : i ≠ univ := fun e => hn (e ▸ mem_univ _)
      simp [vector,h,plain,angles,hn] at hi
    by_contra hn
    have h : j ≠ univ := fun e => hn (e ▸ mem_univ _)
    simp [vector,h,plain,angles,hn] at hj
  have hi' : i ≠ univ := by intro he; simp [vector,he] at hi
  have hj' : j ≠ univ := by intro he; simp [vector,he] at hj
  rw [vector,ite_eq_right hi'] at hi
  rw [vector,ite_eq_right hj'] at hj
  exact angles_clique _ _ i j _ hi hj

/-- Above the indicated inner product, no directed allocation is needed. -/
theorem direct {g p : ℝ} (hg : 90000 ≤ 14*14142*g) (hp : 0 ≤ p) (hu : p ≤ 1) :
    charge p g ≤ target p := by
  let g₀ : ℝ := 90000/(14*14142)
  have lo : g₀ ≤ g := by unfold g₀; linarith only [hg]
  have nn : 0 ≤ g₀ := by unfold g₀; norm_num
  have a : p ≤ slope p := le_max_left _ _
  have b : 2*p-5858/10000 ≤ slope p := le_max_right _ _
  have v := mul_le_mul_of_nonneg_right lo (hp.trans a)
  have t1 := mul_le_mul_of_nonneg_left a nn
  have t2 := mul_le_mul_of_nonneg_left b nn
  unfold g₀ at v t1 t2
  unfold charge target
  rcases le_total (2*p) 1 with h|h
  · rw [min_eq_right h]
    linarith only [v,t1,hp]
  rw [min_eq_left h]
  linarith only [v,t2,hu]

theorem Entries.arm (a : Entries Y x u) (h : Dual (masks 5) Y) {i : Face} (hi : i ≠ univ)
    (hx : 0 < x univ) (hx' : 0 < x i) (hy : 0 < Y univ i) :
    charge (Y univ i) (gram (vector u) univ i) ≤ target (Y univ i) := by
  rw [gram_arm _ hi]
  have hm := h.present _ _ hy.ne'
  obtain ⟨k,_,hk⟩ := hm
  have hl : 0 < i.card := card_pos.mpr ⟨k,(mem_filter.mp hk).2⟩
  have hu := proper hi
  by_cases hs : i.card = 1
  · obtain ⟨c,rfl⟩ := card_eq_one.mp hs
    have e := a.cover c hx hx'
    rw [max_eq_right hy.le] at e
    simpa [label] using e
  apply direct _ hy.le (h.entry _ _)
  have bound (i : Face) : (i.card:ℝ)*(410/1000) ≤ ∑ c ∈ i, u c := by
    simpa using sum_le_sum (s:=i) (fun c _ => a.floor c)
  by_cases he : i.card = 2
  · obtain ⟨c,d,ne,rfl⟩ := card_eq_two.mp he
    rw [he,sum_pair ne]
    norm_num [label]
    linarith only [a.pair c d ne]
  have q := bound i
  have hc : i.card = 3 ∨ i.card = 4 := by omega
  rcases hc with h3|h4
  · rw [h3] at q ⊢
    norm_num [label] at q ⊢
    linarith only [q]
  rw [h4] at q ⊢
  norm_num [label] at q ⊢
  linarith only [q]

end
end ErdosFaudreeOrdmanRectangle.Five
