import Conjectures.CliqueFreePackingSharpGroups

/-! A pruning inequality for the weighted edges between two sets.
If one side lies in an uncovered neighborhood, repeatedly delete a
vertex whose weighted degree falls below the threshold for that side.
The two sets need not be disjoint. -/

namespace CliqueFreePacking.Sharp
open Finset
noncomputable section

variable {I : Type} [DecidableEq I] {N : I → Finset I} {x : I → ℝ} {p g R : ℝ}
    {F : Finset (Finset I)} {A B : Finset I}

def links (N : I → Finset I) (x : I → ℝ) (A B : Finset I) :=
  ∑ i ∈ A, x i * load N x i B

theorem links_sym (hs : ∀ i j, j ∈ N i → i ∈ N j) (x : I → ℝ) (A B : Finset I) :
    links N x A B = links N x B A := by
  simp only [links,load_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have he : j ∈ N i ↔ i ∈ N j := ⟨hs i j,hs j i⟩
  simp only [he]
  split
  · rw [mul_comm]
  simp

theorem links_upper (hx : ∀ i, 0 ≤ x i) (hh : ∀ i ∈ A, load N x i B ≤ R) :
    links N x A B ≤ R*mass x A := by
  rw [links,mass,mul_sum]
  exact sum_le_sum fun i hi =>
    (mul_le_mul_of_nonneg_left (hh i hi) (hx i)).trans_eq (mul_comm _ _)

theorem links_lower (hx : ∀ i, 0 ≤ x i) (hh : ∀ i ∈ A, R ≤ load N x i B) :
    R*mass x A ≤ links N x A B := by
  rw [links,mass,mul_sum]
  exact sum_le_sum fun i hi => (mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_left (hh i hi) (hx i))

private theorem erase_rule {j : I} (hj : j ∈ A) (hx : 0 ≤ x j) (hl : load N x j B < g)
    (h : links N x (A.erase j) B ≤ g*mass x (A.erase j)+p*mass x B) :
    links N x A B ≤ g*mass x A+p*mass x B := by
  unfold links mass at h ⊢
  rw [← add_sum_erase A _ hj,← add_sum_erase A x hj]
  linarith only [h,mul_le_mul_of_nonneg_left hl.le hx]

theorem Groups.residual (h : Groups N x p g F) (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hx : ∀ i, 0 ≤ x i) (hp : 0 ≤ p) {i : I}
    (ha : A ⊆ N i) (hd : Disjoint A (covered F)) (B : Finset I) :
    links N x A B ≤ g*mass x A+p*mass x B := by
  suffices aux : ∀ m : ℕ, ∀ S T : Finset I, S.card+T.card ≤ m →
      S ⊆ A → links N x S T ≤ g*mass x S+p*mass x T from
    aux _ A B le_rfl (Subset.refl _)
  intro m
  induction m with
  | zero =>
    intro S T hn _
    have he : S = ∅ := card_eq_zero.mp (by omega)
    rw [he]
    simpa [links,mass] using mul_nonneg hp (mass_nonneg hx T)
  | succ m ih =>
    intro S T hn hsub
    by_cases hS : ∀ j ∈ S, g ≤ load N x j T
    · by_cases hT : ∀ j ∈ T, p ≤ load N x j S
      · rcases eq_empty_or_nonempty S with he|he
        · rw [he]
          simpa [links,mass] using mul_nonneg hp (mass_nonneg hx T)
        exfalso
        refine h.maximal S ⟨he,⟨i,hsub.trans ha⟩,?_⟩ (hd.mono_left hsub)
        intro j hj
        refine (hS j hj).trans (mass_mono hx ?_)
        intro z hz
        exact mem_filter.mpr ⟨(mem_inter.mp hz).1,hT z (mem_inter.mp hz).2⟩
      push Not at hT
      obtain ⟨j,hj,hj'⟩ := hT
      have he := card_erase_add_one hj
      have hr := ih S (T.erase j) (by omega) hsub
      rw [links_sym hs x S (T.erase j),add_comm] at hr
      rw [links_sym hs x S T,add_comm (g*_)]
      exact erase_rule hj (hx j) hj' hr
    push Not at hS
    obtain ⟨j,hj,hj'⟩ := hS
    have he := card_erase_add_one hj
    exact erase_rule hj (hx j) hj' (ih _ T (by omega) ((erase_subset _ _).trans hsub))

theorem links_limit (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R) (A B : Finset I) :
    links N x B A ≤ R*mass x A := by
  rw [links_sym hs]
  exact links_upper hx fun i _ => (load_le hx i B).trans (hr i)

/-- The middle contribution uses a first-moment estimate to bound the
mass on the threshold side. -/
theorem Groups.medium (h : Groups N x p g F) (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hp : 0 ≤ p) (hg : 0 ≤ g) {δ : ℝ} (hδ : 0 < δ) {i : I}
    (ha : A ⊆ N i) (hd : Disjoint A (covered F)) (hb : ∀ z ∈ B, δ ≤ load N x z A) :
    links N x B A ≤ g*R+p*(R^2/δ) := by
  have hm := (mass_mono hx ha).trans (hr i)
  have hR := (mass_nonneg hx A).trans hm
  have hl : mass x B ≤ R^2/δ := by
    rw [le_div_iff₀ hδ,mul_comm,pow_two]
    exact (links_lower hx hb).trans ((links_limit hs hx hr A B).trans
      (mul_le_mul_of_nonneg_left hm hR))
  rw [links_sym hs]
  exact (h.residual hs hx hp ha hd B).trans (add_le_add
    (mul_le_mul_of_nonneg_left hm hg) (mul_le_mul_of_nonneg_left hl hp))

/-- For the heavy contribution apply the pruning inequality in the
opposite direction separately in each neighborhood. -/
theorem Groups.heavy (h : Groups N x p g F) (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hp : 0 ≤ p) {T : ℝ} (ht : g < T) {i : I}
    (ha : A ⊆ N i) (hd : Disjoint B (covered F)) (hb : ∀ z ∈ B, T ≤ load N x z A) :
    links N x B A ≤ R*(p*R/(T-g)) := by
  have hm := (mass_mono hx ha).trans (hr i)
  have hR := (mass_nonneg hx A).trans hm
  rw [links_sym hs,mul_comm R]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm
    (div_nonneg (mul_nonneg hp hR) (sub_nonneg.mpr ht.le)))
  refine links_upper hx fun j _ => ?_
  have hl : T*mass x (N j ∩ B) ≤ links N x (N j ∩ B) A :=
    links_lower hx fun z hz => hb z (mem_inter.mp hz).2
  have hu := h.residual hs hx hp (show N j ∩ B ⊆ N j from inter_subset_left)
    (hd.mono_left inter_subset_right) A
  rw [load,le_div_iff₀ (sub_pos.mpr ht)]
  linarith only [hl,hu,mul_le_mul_of_nonneg_left hm hp]

end
end CliqueFreePacking.Sharp
