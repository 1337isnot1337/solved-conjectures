import Conjectures.Asides.Xkcd2529Speed
import Conjectures.Asides.Xkcd2529Repeat

/-! # Any high excursion contains a bridge of at least the same height -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def vertical (v : ℝ) (n : ℕ) (w : Path) := ∃ p ∈ w, v*n ≤ (p.2:ℝ)

def segment (v : ℝ) (i m k : ℕ) (w : Path) :=
  ∃ a b c, SAW i a ∧ SAW m b ∧ SAW k c ∧ fast v m b ∧ join (join a b) c = w

variable {w : Path} {n : ℕ} {v : ℝ}

theorem has_segment (hw : SAW n w) (h : vertical v n w) (hv : 0 < v) :
    ∃ i m : ℕ, i+m ≤ n ∧ v*n ≤ m ∧ segment v i m (n-(i+m)) w := by
  obtain ⟨p,hp,hv'⟩ := h
  have h₀ := valid hw
  obtain ⟨t,ht,eq⟩ := h₀.time hp
  obtain ⟨j,hj,hmax⟩ := (Icc 0 (len w)).exists_max_image (y w)
    ⟨t,mem_Icc.mpr ⟨Nat.zero_le _,ht⟩⟩
  have hj' := (mem_Icc.mp hj).2
  obtain ⟨i,hi,hmin,hstrict⟩ := last_best (Icc 0 j)
    ⟨j,mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩⟩ (fun k => -y w k)
  have hi' := (mem_Icc.mp hi).2
  have low : y w i ≤ 0 := by
    have h := hmin 0 (mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩)
    rw [h₀.ystart] at h
    omega
  have high : p.2 ≤ y w j := by
    rw [← eq]
    exact hmax t (mem_Icc.mpr ⟨Nat.zero_le _,ht⟩)
  obtain ⟨u,c,hu,hc,eu,ec⟩ := split_at h₀ hj'
  obtain ⟨a,b,ha,hb,ea,eb⟩ := split_at hu (i := i) (by omega)
  have e₁ : len a+len b = j :=
    (len_join ha hb).symm.trans ((congrArg len eb).trans eu)
  have e₂ : j+len c = n := by
    have e := congrArg len ec
    rw [len_join hu hc,eu,len_eq hw] at e
    exact e
  have coords (k : ℕ) (hk : k ≤ len b) : y w (i+k) = y w i + y b k := by
    have e : y w (i+k) = (tip a).2 + y b k := by
      rw [← ec,y_left hu hc (by omega),← eb,← ea,y_right ha hb hk]
    have e' : y w i = (tip a).2 := by
      rw [← ec,y_left hu hc (by omega),← eb,← ea,y_left ha hb le_rfl,ha.yend]
    rw [e,e']
  have endpt := coords _ le_rfl
  rw [show i + len b = j by omega,hb.yend] at endpt
  have big : v*n ≤ ((tip b).2:ℝ) :=
    hv'.trans (Int.cast_le.mpr (by omega))
  have hm : v*n ≤ (len b:ℝ) := big.trans (by exact_mod_cast hb.walk.high _ hb.walk.has_tip)
  have hg : Bridge b := by
    constructor
    · intro q hq ne
      obtain ⟨k,hk,rfl⟩ := hb.time hq
      have hp : 0 < k := Nat.pos_of_ne_zero (fun e => ne (e ▸ hb.zero))
      have hs := hstrict (i+k) (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
      rw [coords k hk] at hs
      change 0 < y b k
      omega
    · intro q hq
      obtain ⟨k,hk,rfl⟩ := hb.time hq
      have hs := hmax (i+k) (mem_Icc.mpr ⟨by omega,by omega⟩)
      rw [coords k hk] at hs
      change y b k ≤ _
      omega
  have hs : v*len b ≤ v*n := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hv.le
  refine ⟨len a,len b,by omega,hm,a,b,c,ha.walk,hb.walk,?_,⟨hg,hs.trans big⟩,?_⟩
  · rw [show n - (len a+len b) = len c by omega]
    exact hc.walk
  · rw [eb,ec]

theorem segment_weight (v : ℝ) (i m k : ℕ) :
    weight (i+m+k) (segment v i m k) ≤
      weight i (fun _ => True) * weight m (fast v m) * weight k (fun _ => True) := by
  let S := (space i ×ˢ (space m).filter (fast v m)) ×ˢ space k
  have sub : (space (i+m+k)).filter (segment v i m k) ⊆
      S.image (fun t => join (join t.1.1 t.1.2) t.2) := by
    intro w hw
    obtain ⟨a,b,c,ha,hb,hc,h,e⟩ := (mem_filter.mp hw).2
    exact mem_image.mpr ⟨((a,b),c),mem_product.mpr ⟨mem_product.mpr ⟨mem_space.mpr ha,
      mem_filter.mpr ⟨mem_space.mpr hb,h⟩⟩,mem_space.mpr hc⟩,e⟩
  have h : volume (i+m+k) (segment v i m k) ≤ volume i (fun _ => True) *
      volume m (fast v m) * volume k (fun _ => True) := by
    rw [volume_eq,volume_all,volume_eq,volume_all]
    have he := (card_le_card sub).trans card_image_le
    simp only [S,card_product] at he
    exact_mod_cast he
  unfold weight
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq
  simp only [Nat.cast_add,neg_add,add_mul,Real.exp_add]
  ring

end
end MarbleWalk.Bridges
