import Conjectures.YanPengPlaceCount
import Conjectures.YanPengPlaceFiber

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

namespace Place
variable {ι V : Type} [DecidableEq ι] {D S : Finset ι} {m r : ℕ} {x : ι}
  {A : D × Fin m → V} {f₀ f : ι → V}

theorem freq_fiber [Nonempty (Draw D m)] (ha : Function.Injective A)
    (hs : S ⊆ D) (hr : S.card ≤ r) (f₀ f : ι → V)
    {n B : ℝ} (hn : 0 ≤ n) (hb : 1 ≤ B) (scale : n ≤ B * (((D.card-r)*m:ℕ):ℝ)) :
    freq (fun ω => ∀ i ∈ S, sample A f₀ ω i = f i) * n^S.card ≤ B^r := by
  let L := ((D.card-r)*m:ℕ)
  have hp : 0 < (Fintype.card (Draw D m):ℝ) := by exact_mod_cast Fintype.card_pos
  have he : event (fun ω => ∀ i ∈ S, sample A f₀ ω i = f i) = fiber A f₀ S f := by
    ext; rw [mem_event,mem_fiber]
  have h : ((fiber A f₀ S f).card:ℝ) * (L:ℝ)^S.card ≤ Fintype.card (Draw D m) := by
    exact_mod_cast fiber_bound ha hs hr f₀ f
  unfold freq
  rw [he,div_mul_eq_mul_div,div_le_iff₀ hp]
  have pb : 0 ≤ B := by linarith
  calc
    _ ≤ ((fiber A f₀ S f).card:ℝ) * (B*(L:ℝ))^S.card := by gcongr
    _ = B^S.card * (((fiber A f₀ S f).card:ℝ)*(L:ℝ)^S.card) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hb hr) h (by positivity) (by positivity)

variable [DecidableEq V]

theorem freq_assign [Nonempty (Draw D m)] (ha : Function.Injective A)
    (hs : S ⊆ D) (hr : S.card ≤ r) (f₀ : ι → V)
    {n B : ℝ} (hn : 0 ≤ n) (hb : 1 ≤ B) (scale : n ≤ B * (((D.card-r)*m:ℕ):ℝ))
    {T : Finset V} (ht : T.card ≤ r) (pr : 1 ≤ r) :
    freq (fun ω => S.image (sample A f₀ ω) ⊆ T) * n^S.card ≤ (r:ℝ)^r * B^r := by
  let assign (g : S → T) (i : ι) := if h : i ∈ S then (g ⟨i,h⟩).val else f₀ i
  let E (g : S → T) (ω : Draw D m) := ∀ i ∈ S, sample A f₀ ω i = assign g i
  have sub (ω : Draw D m) (h : S.image (sample A f₀ ω) ⊆ T) :
      ∃ g ∈ (univ : Finset (S → T)), E g ω := by
    let g : S → T := fun i => ⟨sample A f₀ ω i.val,h (mem_image_of_mem _ i.property)⟩
    refine ⟨g,mem_univ _,fun i hi => ?_⟩
    simp [assign,hi,g]
  have h := (freq_mono sub).trans (freq_union univ E)
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hn _)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun g _ => freq_fiber ha hs hr f₀ (assign g) hn hb scale)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
  have p : 0 ≤ B := by linarith
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.pow_le_pow_left ht S.card).trans (Nat.pow_le_pow_right pr hr)

end Place

end
end YanPengSparsePerfection.Turan
