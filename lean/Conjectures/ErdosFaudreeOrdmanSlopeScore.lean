import Conjectures.ErdosFaudreeOrdmanMatched

/-! The slope-two threshold and its exchange inequalities. Only the
weight on a matching edge changes from the earlier matching argument. -/

namespace ErdosFaudreeOrdmanRectangle.Slope
open Finset Matching
open scoped Classical
noncomputable section

def κ := c^2
def limit := 1-κ

theorem threshold : 17157/100000 < κ ∧ κ < 172/1000 := by
  have h : 414/1000 < c ∧ c < 414215/1000000 := by
    unfold c
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  unfold κ
  constructor <;> linarith [c_eq,h.1,h.2]

theorem κ_pos : 0 < κ := by linarith [threshold.1]
theorem limit_pos : 0 < limit := by unfold limit; linarith [threshold.2]
theorem limit_eq : limit = 2*c := by unfold limit κ; linarith [c_eq]

variable {I C : Type} {S : C → Finset I} {Y p : I → I → ℝ}
    {s : Finset I} {x r : I → ℝ} {i j k l : I}

def weight (Y : I → I → ℝ) (i j : I) := max 0 (2*Y i j-1-κ)

theorem nn (Y : I → I → ℝ) (i j : I) : 0 ≤ weight Y i j := le_max_left _ _
theorem sym (h : Dual S Y) (i j : I) : weight Y i j = weight Y j i := by
  simp only [weight,h.sym i j]

theorem value (hw : 0 < weight Y i j) : weight Y i j = 2*Y i j-1-κ :=
  max_eq_right (le_of_lt (by simpa [weight] using hw))

theorem cap (h : Dual S Y) (i j : I) : weight Y i j ≤ limit :=
  max_le limit_pos.le (by unfold limit; linarith [h.entry i j])

theorem neighbors (h : Dual S Y) (hj : 0 < weight Y i j) (hk : 0 < weight Y i k)
    (hm : meet S j k) : weight Y i j + weight Y i k + 2*κ + 2*Y j k ≤ 0 := by
  have e {a b : I} (ha : 0 < weight Y a b) :
      excess Y b a = weight Y a b+κ := by
    rw [value ha]
    rw [value ha] at ha
    rw [excess,h.sym b a,max_eq_right (by linarith [κ_pos])]
    ring
  have ej : 0 < excess Y j i := (e hj).symm ▸ add_pos hj κ_pos
  have ek : 0 < excess Y k i := (e hk).symm ▸ add_pos hk κ_pos
  have hneg := h.high_pair hm ej ek
  rw [e hj,e hk,negative] at hneg
  rcases max_choice 0 (-Y j k) with u|u <;> rw [u] at hneg <;> linarith [κ_pos]

theorem triangle (h : Dual S Y) (hj : 0 < weight Y i j) (hk : 0 < weight Y i k)
    (hm : meet S j k) : weight Y j k = 0 :=
  max_eq_left (by linarith [neighbors h hj hk hm,κ_pos])

variable [Fintype I]

private theorem exchange (m : Split (weight Y) x p r) (h : Dual S Y)
    (cl : Clique S s) (hx : On s x) (ij : 0 < p i j) (kl : 0 < p k l) :
    between (weight Y) i j k l ≤ weight Y i j + weight Y k l := by
  have ji : 0 < p j i := (m.sym i j) ▸ ij
  have lk : 0 < p l k := (m.sym k l) ▸ kl
  have mem {a b : I} (ha : 0 < p a b) := hx.mem a (m.left ha)
  have swap := m.swap i j l k ij lk
  rw [sym h l j,sym h l k] at swap
  unfold between
  rcases (nn Y i k).eq_or_lt with hik|hik
  · rcases (nn Y j l).eq_or_lt with hjl|hjl
    · have aux := m.swap i j k l ij kl
      rw [sym h k j] at aux
      linarith
    have a := triangle h (m.high j i ji) hjl (cl _ (mem ij) _ (mem lk))
    have b := triangle h (m.high l k lk) (by rw [sym h l j]; exact hjl)
      (cl _ (mem kl) _ (mem ji))
    rw [sym h k j] at b
    linarith
  have a := triangle h (m.high i j ij) hik (cl _ (mem ji) _ (mem kl))
  have b := triangle h (m.high k l kl) (by rw [sym h k i]; exact hik)
    (cl _ (mem lk) _ (mem ij))
  rw [sym h l i] at b
  linarith

theorem matching (h : Dual S Y) (cl : Clique S s) (hx : Law s x)
    (hv : bilinear x (weight Y) x ≠ 0) :
    ∃ p r a, MatchingLaw s (weight Y) p r ∧ (0:ℝ) < a ∧ a • x = sites p + r := by
  obtain ⟨q,t,m⟩ := split_exists (nn Y) (sym h) hx.nn hx.one
  have ht : 0 < total q := by
    have pos (i : I) : 0 ≤ ∑ j, q i j := sum_nonneg fun j _ => m.nn _ _
    refine lt_of_le_of_ne (sum_nonneg fun i _ => pos i) ?_
    intro eq
    have hr : t = x := by
      funext i
      have hr := (sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp eq.symm i (mem_univ i)
      simpa only [hr,zero_add] using m.margin i
    exact hv (hr ▸ off_support m.rest m.zero)
  let p (i j : I) := q i j / total q
  let a := 2 / total q
  have ha : 0 < a := by unfold a; positivity
  have hp {i j : I} (hi : 0 < p i j) : 0 < q i j := (div_pos_iff_of_pos_right ht).mp hi
  have hr {i : I} (hi : 0 < (a • t) i) : 0 < t i := pos_of_mul_pos_right hi ha.le
  have hmem {i j : I} (hij : 0 < q i j) := hx.mem i (m.left hij)
  refine ⟨p,a • t,a,⟨fun i j => div_nonneg (m.nn _ _) ht.le,?_,?_,?_,?_,?_,?_⟩,ha,?_⟩
  · simp only [total,p,← sum_div]
    exact div_self ht.ne'
  · intro i j hij
    exact ⟨hmem (hp hij),hmem ((m.sym i j) ▸ hp hij),m.high i j (hp hij)⟩
  · exact ⟨fun i => mul_nonneg ha.le (m.rest _),fun i hi => hx.mem i (m.remaining (hr hi))⟩
  · exact fun i j hi hj => m.zero i j (hr hi) (hr hj)
  · exact fun _ _ _ _ he hf => exchange m h cl hx.toOn (hp he) (hp hf)
  · exact fun i j k l he hk hl => m.spare i j k l (hp he) (hr hk) (hr hl)
  ext i
  have flip : (∑ j, q j i) = ∑ j, q i j := sum_congr rfl fun j _ => m.sym _ _
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,sites,p,← sum_div,flip,← m.margin i,a]
  ring

end
end ErdosFaudreeOrdmanRectangle.Slope
