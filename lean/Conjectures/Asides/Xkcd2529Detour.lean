import Conjectures.Asides.Xkcd2529Insert

/-! # Counting low-scoring walks by a one-detour injection -/

namespace MarbleWalk

/-- Splitting after n steps gives a pair of walks from the origin.
For an upper bound we can ignore all intersections between them. -/
theorem submultiplicative (n m : ℕ) :
    (space (n+m)).card ≤ (space n).card * (space m).card := by
  have h : space (n+m) ⊆ (space n ×ˢ space m).image (fun p => join p.1 p.2) := by
    intro w hw
    obtain ⟨a,b,ha,hb,e⟩ := cut (mem_space.mp hw)
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨mem_space.mpr ha,mem_space.mpr hb⟩,e⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))

namespace Detour

def excluded (w : Path) :=
  Finset.Icc (-2 : ℤ) 2 ∪ Finset.Icc ((tip w).1 - 2) ((tip w).1 + 2)

def available (w : Path) := w.toFinset.image Prod.fst \ excluded w

theorem many {N k t : ℕ} (hN : 0 < N) {w : Path} (hw : SAW (N*k) w)
    (hm : maximum N k w ≤ t) : k ≤ t * ((available w).card + 10) := by
  have he : (excluded w).card ≤ 10 := by
    apply (Finset.card_union_le _ _).trans
    rw [Int.card_Icc,Int.card_Icc]
    omega
  have hs : beads N k w ⊆ w.toFinset :=
    fun _ hp => List.mem_toFinset.mpr (beads_subset hN hw hp)
  have hc : ((beads N k w).image Prod.fst).card ≤ (available w).card + 10 :=
    (Finset.card_le_card (Finset.image_mono _ hs)).trans
      (Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left he _))
  exact (beads_card hN hw).ge.trans ((columns_bound _).trans (Nat.mul_le_mul hm hc))

theorem free {w : Path} {z : ℤ} (h : z ∈ available w) :
    (∃ p ∈ w, p.1 = z) ∧ ∀ x : ℤ, (x-z).natAbs ≤ 2 → Free w x := by
  obtain ⟨hz,he⟩ := Finset.mem_sdiff.mp h
  constructor
  · simpa using Finset.mem_image.mp hz
  · simp only [excluded, Finset.mem_union, Finset.mem_Icc] at he
    intro x hx
    unfold Free
    omega

def low (N k t : ℕ) := (space (N*k)).filter fun w => maximum N k w ≤ t

private theorem injection {N k t : ℕ} (hN : 0 < N) :
    ∑ w ∈ low N k t, (available w).card ≤ (space (N*k + 2*(N*(t+1)+2))).card * 24 := by
  let r := N*(t+1)
  let s : Finset (Σ _ : Path, ℤ) := (low N k t).sigma available
  let u := space (N*k + 2*(r+2)) ×ˢ codes
  let R (x : ↥s) (y : ↥u) : Prop :=
    Insert r x.val.1 x.val.2 y.val.2.1 y.val.2.2.1 y.val.2.2.2.1 y.val.2.2.2.2 y.val.1
  have exist (x : ↥s) : ∃ y : ↥u, R x y := by
    obtain ⟨hw,hz⟩ := Finset.mem_sigma.mp x.property
    obtain ⟨v,hv,c,hc,e⟩ := can_insert (mem_space.mp (Finset.mem_filter.mp hw).1) r
      (free hz).1 (free hz).2
    exact ⟨⟨(v,c), Finset.mem_product.mpr ⟨hv,hc⟩⟩, e⟩
  choose f hf using exist
  have short (x : ↥s) : ∀ z, ¬ Tall (r+1) z x.val.1 := by
    obtain ⟨hw,hm⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp x.property).1
    intro z hz
    exact (Nat.not_succ_le_self t) ((Tall.score hN (mem_space.mp hw) hz).trans hm)
  have inj : Function.Injective f := by
    intro x x' e
    have h' : R x' (f x) := e.symm ▸ hf x'
    have hn := (mem_space.mp (Finset.mem_product.mp (f x).property).1).2.2
    obtain ⟨ew,ez⟩ := recover (short x) (short x') hn (hf x) h'
    exact Subtype.ext (Sigma.ext ew (heq_of_eq ez))
  have h := Finset.card_le_card_of_injective inj
  simpa only [s,u,Finset.card_sigma,Finset.card_product,codes_card] using h

end Detour

/-- Single-detour estimate. C counts walks with at most t aligned marks.
No limiting or probabilistic input is required. -/
theorem detour_count {N : ℕ} (hN : 0 < N) (k t : ℕ) :
    C N k t * k ≤ (space (N*k)).card * (34 * t * (space (2*(N*(t+1)+2))).card) := by
  let s := Detour.low N k t
  let n := N*k
  let m := 2*(N*(t+1)+2)
  have bound : s.card ≤ (space n).card := Finset.card_filter_le _ _
  have key : s.card * k ≤ t * ((∑ w ∈ s, (Detour.available w).card) + s.card * 10) := by
    calc
      _ = ∑ _ ∈ s, k := (Finset.sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ w ∈ s, t * ((Detour.available w).card + 10) :=
        Finset.sum_le_sum fun w hw => Detour.many hN
          (mem_space.mp (Finset.mem_filter.mp hw).1) (Finset.mem_filter.mp hw).2
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const_nat (m := 10)
        (f := fun _ => 10) (fun _ _ => rfl)]
  have many : (∑ w ∈ s, (Detour.available w).card) ≤
      (space n).card * (space m).card * 24 :=
    (Detour.injection (t := t) (k := k) hN).trans (Nat.mul_le_mul_right _ (submultiplicative n m))
  have hs : s.card ≤ (space n).card * (space m).card :=
    bound.trans (Nat.le_mul_of_pos_right _ (space_pos _))
  rw [C_eq]
  refine key.trans ((Nat.mul_le_mul_left t
    (Nat.add_le_add many (Nat.mul_le_mul_right 10 hs))).trans_eq ?_)
  change _ = (space n).card * (34 * t * (space m).card)
  ring

end MarbleWalk
