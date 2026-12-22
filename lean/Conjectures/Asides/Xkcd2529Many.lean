import Conjectures.Asides.Xkcd2529Recover

/-! # Iterated insertions and the binomial lower-tail bound -/

namespace MarbleWalk.Detour

noncomputable def family (n k t r j : ℕ) : Finset Path :=
  (space n).filter fun w => k ≤ t * (columns w).card ∧ (long r w).card ≤ 2*j

private theorem avail {n k t r j : ℕ} {w : Path} (h : w ∈ family n k t r j) :
    k - 10*t ≤ t * (available w).card := by
  have he : (excluded w).card ≤ 10 := by
    apply (Finset.card_union_le _ _).trans
    rw [Int.card_Icc,Int.card_Icc]
    omega
  have hc : (columns w).card ≤ (available w).card + 10 :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left he _)
  have hk := (Finset.mem_filter.mp h).2.1.trans (Nat.mul_le_mul_left t hc)
  rw [Nat.mul_add, Nat.mul_comm t 10] at hk
  omega

private def tags : Finset (Kind × ℤ × Bool) :=
  ({.flat,.stair,.wrap} : Finset Kind) ×ˢ ({1,-1} : Finset ℤ) ×ˢ (Finset.univ : Finset Bool)

private theorem tags_card : tags.card = 12 := by decide +kernel

private theorem iterate (n k t r j : ℕ) :
    (family n k t r j).card * (k - 10*t) ≤
      (family (n + 2*(r+2)) k t r (j+1)).card * (24*t*(j+1)) := by
  let A := family n k t r j
  let B := family (n + 2*(r+2)) k t r (j+1)
  let S : Finset (Σ _ : Path, ℤ) := A.sigma available
  let T : Finset (Σ _ : Path, ℤ × Kind × ℤ × Bool) := B.sigma fun v => long r v ×ˢ tags
  let R (p : ↥S) (q : ↥T) : Prop :=
    let s := q.val.2.2.1
    let d := q.val.2.2.2.1
    let g := q.val.2.2.2.2
    base p.val.2 d g = q.val.2.1 ∧ ∃ f, Insert r p.val.1 p.val.2 s d f g q.val.1
  have exist (p : ↥S) : ∃ q : ↥T, R p q := by
    obtain ⟨hw,hz⟩ := Finset.mem_sigma.mp p.property
    obtain ⟨hs,hk,hl⟩ := Finset.mem_filter.mp hw
    obtain ⟨v,hv,⟨s,d,f,g⟩,hc,he⟩ :=
      can_insert (mem_space.mp hs) r (free hz).1 (free hz).2
    have hb : v ∈ B := by
      refine Finset.mem_filter.mpr ⟨hv,hk.trans (Nat.mul_le_mul_left _ (Finset.card_le_card he.width)),
        he.change.2.trans ?_⟩
      omega
    have ht : (s,d,g) ∈ tags := by simpa [tags,codes] using hc
    exact ⟨⟨⟨v,base p.val.2 d g,s,d,g⟩,Finset.mem_sigma.mpr
      ⟨hb,Finset.mem_product.mpr ⟨he.change.1,ht⟩⟩⟩,rfl,f,he⟩
  choose F hF using exist
  have hinj : Function.Injective F := by
    intro p p' e
    obtain ⟨a,f,hf⟩ := hF p
    obtain ⟨b,g,hg⟩ := (show R p' (F p) from e.symm ▸ hF p')
    have hn := (mem_space.mp (Finset.mem_filter.mp
      (Finset.mem_sigma.mp (F p).property).1).1).2.2
    obtain ⟨ew,ez⟩ := recover_recorded hn (a.trans b.symm) hf hg
    exact Subtype.ext (Sigma.ext ew (heq_of_eq ez))
  have h₁ : A.card * (k - 10*t) ≤ t * S.card := by
    rw [show S.card = ∑ w ∈ A, (available w).card from Finset.card_sigma _ _, Finset.mul_sum]
    calc
      _ = ∑ _ ∈ A, (k - 10*t) := (Finset.sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ _ := Finset.sum_le_sum fun _ h => avail h
  have h₂ : T.card ≤ B.card * (2*(j+1)*12) := by
    rw [show T.card = ∑ v ∈ B, (long r v ×ˢ tags).card from Finset.card_sigma _ _]
    apply le_trans _ (Finset.sum_const_nat (s := B) (m := 2*(j+1)*12)
      (f := fun _ => 2*(j+1)*12) (fun _ _ => rfl)).le
    refine Finset.sum_le_sum fun v hv => ?_
    rw [Finset.card_product,tags_card]
    exact Nat.mul_le_mul_right 12 (Finset.mem_filter.mp hv).2.2
  refine h₁.trans ((Nat.mul_le_mul_left _
    ((Finset.card_le_card_of_injective hinj).trans h₂)).trans_eq ?_)
  change _ = B.card * _
  ring

private theorem iterated (n k t r s : ℕ) :
    (family n k t r 0).card * (k - 10*t)^s ≤
      (family (n + 2*(r+2)*s) k t r s).card * (24*t)^s * s.factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ,← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    rw [Nat.mul_succ (2*(r+2)), ← Nat.add_assoc, pow_succ, Nat.factorial_succ]
    have h := iterate (n + 2*(r+2)*s) k t r s
    calc
      _ = (family (n + 2*(r+2)*s) k t r s).card * (k-10*t) * ((24*t)^s * s.factorial) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq (by ring)

private theorem count_mul (n h s : ℕ) :
    (space (n+h*s)).card ≤ (space n).card * (space h).card ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,← Nat.mul_assoc]
    exact (submultiplicative _ _).trans (Nat.mul_le_mul_right _ ih)

theorem raw {N : ℕ} (hN : 0 < N) (k t s : ℕ) :
    C N k t * (k - 10*t)^s ≤
      (space (N*k)).card * (24*t*(space (2*(N*(t+1)+2))).card)^s * s.factorial := by
  let n := N*k
  let r := N*(t+1)
  have hs : low N k t ⊆ family n k t r 0 := by
    intro w hw
    obtain ⟨h,hm⟩ := Finset.mem_filter.mp hw
    have ha := mem_space.mp h
    have no : long r w = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      exact fun _ h' => (Nat.not_succ_le_self t) ((Tall.score hN ha (mem_long.mp h')).trans hm)
    have hc : (beads N k w).image Prod.fst ⊆ columns w :=
      Finset.image_mono _ fun _ hp => List.mem_toFinset.mpr (beads_subset hN ha hp)
    exact Finset.mem_filter.mpr ⟨h,(beads_card hN ha).ge.trans
      ((columns_bound _).trans (Nat.mul_le_mul hm (Finset.card_le_card hc))),by simp [no]⟩
  have he : (family (n+2*(r+2)*s) k t r s).card ≤ (space n).card * (space (2*(r+2))).card^s :=
    (Finset.card_filter_le _ _).trans (count_mul _ _ _)
  rw [C_eq]
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans
    ((iterated n k t r s).trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)).trans_eq ?_))
  change _ = (space n).card * (24*t*(space (2*(r+2))).card)^s * _
  rw [mul_pow]
  ring

end MarbleWalk.Detour
