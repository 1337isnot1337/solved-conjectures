import Conjectures.TutteGrowth.Seq.Box

/-!
# Growth of balls and nets of pins

Around a good vertex of a regular graph of degree at least three the balls grow exponentially.  So
few additional pins make every vertex close to a pin.
-/

set_option linter.unusedSectionVars false

namespace TutteGrowth

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {E E' F : Finset (Sym2 V)} {P Q B S : Finset V}
  {v u x y g : V} {w c z : ℝ} {d h L M R K m n : ℕ}

/-- No edge near `v` lies on a short cycle. -/
def Good (E : Finset (Sym2 V)) (L : ℕ) (v : V) : Prop :=
  ∀ x y, s(x, y) ∈ E → Near E L v x → ¬ Near (E.erase s(x, y)) L x y

theorem Good.le (h : Good E L v) (hL : M ≤ L) : Good E M v := fun x y he hn hc =>
  h x y he (hn.le hL) (hc.le hL)

theorem Good.nice (hg : Good E L v) (hd : ∀ x, deg E x = d) (hv : ∀ p ∈ P, ¬ Near E L v p)
    (hc : 0 < c ∨ Pinned E P) : Nice c d E P ∅ v d L 0 where
  deg_root := hd v
  root := ⟨fun h => hv v h (.refl _ _), Finset.notMem_empty _⟩
  reg x _ hx := ⟨hd x, fun h => hv x h hx, Finset.notMem_empty _⟩
  cyc := hg
  far x hx := absurd hx (Finset.notMem_empty _)
  card := by simp
  conn := hc.imp_right fun hP x => .inr <| (hP x).imp fun _ hg => ⟨.inl hg.1, hg.2⟩

theorem ball_mono (hE : E' ⊆ E) (hn : n ≤ m) : ball E' n v ⊆ ball E m v := fun _ h =>
  mem_ball.2 (((mem_ball.1 h).mono hE).le hn)

/-- **Balls around a tree-like root grow exponentially.** -/
theorem Nice.card_ball (hd : 3 ≤ d) (R : ℕ) : ∀ (h L M : ℕ) (E : Finset (Sym2 V)) (P S : Finset V)
    (v : V), Nice (1 : ℝ) d E P S v h L M → (R + 1) * (d + 2) + h ≤ L →
      1 + h * 2 ^ R ≤ (ball E (R + 1) v).card := by
  induction R with
  | zero =>
    intro h
    induction h with
    | zero => exact fun _ _ E _ _ v _ _ => Finset.card_pos.2 ⟨v, mem_ball.2 (.refl _ _)⟩
    | succ h ih =>
      intro L M E P S v H hL
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ L by omega)
      obtain ⟨e, he⟩ := Finset.card_pos.1 (H.deg_root.symm ▸ Nat.succ_pos h : 0 < deg E v)
      obtain ⟨he, hv⟩ := Finset.mem_filter.1 he
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
      have h₁ := ih L (M + 1) _ _ _ v (H.mark he) (by omega)
      have hu : u ∉ ball (E.erase s(v, u)) (0 + 1) v := fun hu =>
        H.not_near he ((mem_ball.1 hu).le (by omega))
      have hs : insert u (ball (E.erase s(v, u)) (0 + 1) v) ⊆ ball E (0 + 1) v :=
        Finset.insert_subset (mem_ball.2 (near_edge he))
          (ball_mono (Finset.erase_subset _ _) le_rfl)
      have h₂ := Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem hu] at h₂
      omega
  | succ R IH =>
    intro h
    induction h with
    | zero =>
      intro _ _ E _ _ v _ _
      rw [zero_mul]
      exact Finset.card_pos.2 ⟨v, mem_ball.2 (.refl _ _)⟩
    | succ h ih =>
      intro L M E P S v H hL
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ L by nlinarith)
      obtain ⟨e, he⟩ := Finset.card_pos.1 (H.deg_root.symm ▸ Nat.succ_pos h : 0 < deg E v)
      obtain ⟨he, hv⟩ := Finset.mem_filter.1 he
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
      have hR : (R + 1 + 1) * (d + 2) = (R + 1) * (d + 2) + (d + 2) := by ring
      have hR' : 2 * (R + 1) ≤ (R + 1) * (d + 2) := by nlinarith
      have h₁ := ih L (M + 1) _ _ _ v (H.mark he) (by omega)
      have h₂ := IH (d - 1) L M _ _ _ u (H.pin he) (by omega)
      have hdis : Disjoint (ball (E.erase s(v, u)) (R + 1 + 1) v)
          (ball (E.erase s(v, u)) (R + 1) u) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        exact H.not_near he (((mem_ball.1 hy).trans (mem_ball.1 hy').symm).le (by omega))
      have hs : ball (E.erase s(v, u)) (R + 1 + 1) v ∪ ball (E.erase s(v, u)) (R + 1) u ⊆
          ball E (R + 1 + 1) v := by
        refine Finset.union_subset (ball_mono (Finset.erase_subset _ _) le_rfl) fun y hy => ?_
        exact mem_ball.2 (((near_edge he).trans
          ((mem_ball.1 hy).mono (Finset.erase_subset _ _))).le (by omega))
      have h₃ := Finset.card_le_card hs
      rw [Finset.card_union_of_disjoint hdis] at h₃
      have h₄ : 2 ^ (R + 1) ≤ 1 + (d - 1) * 2 ^ R := by
        rw [pow_succ]
        have : 2 * 2 ^ R ≤ (d - 1) * 2 ^ R := Nat.mul_le_mul_right _ (by omega)
        omega
      have h₅ : (h + 1) * 2 ^ (R + 1) = h * 2 ^ (R + 1) + 2 ^ (R + 1) := by ring
      omega

theorem Good.card_ball (hg : Good E L v) (hdeg : ∀ x, deg E x = d) (hd : 3 ≤ d)
    (hL : (R + 1) * (d + 2) + d ≤ L) : 2 ^ (R + 1) ≤ (ball E (R + 1) v).card := by
  have h := Nice.card_ball hd R d L 0 E ∅ ∅ v
    (hg.nice hdeg (fun p hp => absurd hp (Finset.notMem_empty _)) (.inl one_pos)) hL
  have : 2 * 2 ^ R ≤ d * 2 ^ R := Nat.mul_le_mul_right _ (by omega)
  rw [pow_succ]
  omega

/-- Balls have bounded size. -/
theorem card_ball_le (hdeg : ∀ x, deg E x = d) (n : ℕ) (v : V) :
    (ball E n v).card ≤ (d + 1) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Finset.card_le_one]
    intro a ha b hb
    exact (mem_ball.1 ha).zero.symm.trans (mem_ball.1 hb).zero
  | succ n ih =>
    have hN : ∀ x, (univ.filter fun y => s(x, y) ∈ E).card ≤ d := fun x => by
      rw [← hdeg x, deg]
      refine Finset.card_le_card_of_injOn (fun y => s(x, y)) (fun y hy => ?_) fun y _ y' _ h => ?_
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).2, Sym2.mem_mk_left _ _⟩
      · exact Sym2.congr_right.1 h
    have hs : ball E (n + 1) v ⊆
        (ball E n v).biUnion fun x => insert x (univ.filter fun y => s(x, y) ∈ E) := by
      intro y hy
      rw [Finset.mem_biUnion]
      cases mem_ball.1 hy with
      | refl => exact ⟨v, mem_ball.2 (.refl _ _), Finset.mem_insert_self _ _⟩
      | step h he => exact ⟨_, mem_ball.2 h, Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)⟩
    calc _ ≤ _ := Finset.card_le_card hs
      _ ≤ (ball E n v).card * (d + 1) := Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hN x) 1)
      _ ≤ (d + 1) ^ n * (d + 1) := Nat.mul_le_mul_right _ ih
      _ = (d + 1) ^ (n + 1) := (pow_succ _ _).symm

/-- **A net of pins.**  All vertices outside `B` have balls of radius `R` with at least `K` elements. -/
theorem exists_net (hw : 0 < w) (hc : -1 - w < c) (hc0 : c < 0) (hP : Pinned E P)
    (hB : ∀ v, v ∉ B → K ≤ (ball E R v).card) :
    ∃ Q N, P ⊆ Q ∧ (∀ x, ∃ g ∈ Q, Near E (2 * R) g x) ∧ K * N ≤ Fintype.card V + K * B.card ∧
      Z w c ⊥ E (pw 1 Q) ≤ (pinCost w c ^ (2 * R + 1)) ^ N * Z w c ⊥ E (pw 1 P) := by
  classical
  have hC := one_le_pinCost hc hc0
  let I : Finset V → ℕ → Prop := fun Q N => P ⊆ Q ∧
    K * N ≤ (Q.biUnion (ball E R)).card + K * (B ∩ Q).card ∧
    Z w c ⊥ E (pw 1 Q) ≤ (pinCost w c ^ (2 * R + 1)) ^ N * Z w c ⊥ E (pw 1 P)
  have h₀ : (univ.filter fun Q => ∃ N, I Q N).Nonempty :=
    ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, subset_rfl, by simp, by simp⟩⟩
  obtain ⟨Q, hQ, hmax⟩ := Finset.exists_max_image _ Finset.card h₀
  obtain ⟨-, N, hPQ, hN, hZ⟩ := Finset.mem_filter.1 hQ
  refine ⟨Q, N, hPQ, ?_, hN.trans (Nat.add_le_add (Finset.card_le_univ _)
    (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_left))), hZ⟩
  by_contra hx
  push Not at hx
  obtain ⟨x, hx⟩ := hx
  obtain ⟨g, hg, hj⟩ := hP x
  obtain ⟨n, hn⟩ := exists_near hj
  have key : ∃ z, (∃ q ∈ Q, Near E (2 * R + 1) q z) ∧ ∀ q ∈ Q, ¬ Near E (2 * R) q z := by
    have hgQ := hPQ hg
    clear hj hg
    induction hn with
    | refl => exact absurd (.refl _ _) (hx _ hgQ)
    | @step n a b e h he ih =>
      by_cases hb : ∃ q ∈ Q, Near E (2 * R) q b
      · obtain ⟨q, hq, hqb⟩ := hb
        exact ⟨e, ⟨q, hq, hqb.step he⟩, hx⟩
      · push Not at hb
        exact ih hb hgQ
  obtain ⟨z, ⟨q, hq, hqz⟩, hz⟩ := key
  have hzQ : z ∉ Q := fun h => hz z h (.refl _ _)
  have hnew : I (insert z Q) (N + 1) := by
    refine ⟨hPQ.trans (Finset.subset_insert _ _), ?_, ?_⟩
    · have hd : Disjoint (ball E R z) (Q.biUnion (ball E R)) := by
        rw [Finset.disjoint_left]
        intro y hy hy'
        obtain ⟨q', hq', hy'⟩ := Finset.mem_biUnion.1 hy'
        exact hz q' hq' (((mem_ball.1 hy').trans (mem_ball.1 hy).symm).le (by omega))
      rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hd, mul_add, mul_one]
      by_cases hzB : z ∈ B
      · rw [Finset.inter_insert_of_mem hzB, Finset.card_insert_of_notMem
          fun h => hzQ (Finset.mem_inter.1 h).2, mul_add, mul_one]
        omega
      · rw [Finset.inter_insert_of_notMem hzB]
        have := hB z hzB
        omega
    · rw [pw_insert, pow_succ, mul_comm (_ ^ N), mul_assoc]
      have hb := box_pw (z := 1) zero_le_one le_rfl (hP.mono hPQ)
      exact (hb.pin_near hw hc hc0 (by rw [pw, ite_eq_left hq]) hqz).trans
        (mul_le_mul_of_nonneg_left hZ (by positivity))
  have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, N + 1, hnew⟩)
  rw [Finset.card_insert_of_notMem hzQ] at this
  omega

/-- One pin in each component is few pins. -/
theorem card_pins_le (hP : ∀ p ∈ P, ∀ q ∈ P, join ⊥ E p q → p = q)
    (hB : ∀ v, v ∉ B → K ≤ (ball E R v).card) :
    K * P.card ≤ Fintype.card V + K * B.card := by
  classical
  have key : ∀ p ∈ P, K ≤ (cls (join ⊥ E) p).card + K * (B ∩ cls (join ⊥ E) p).card := by
    intro p _
    by_cases h : (B ∩ cls (join ⊥ E) p).Nonempty
    · have := Nat.mul_le_mul_left K (Finset.card_pos.2 h)
      omega
    · have hp : p ∉ B := fun hp => h ⟨p, Finset.mem_inter.2 ⟨hp, self_mem_cls⟩⟩
      exact (hB p hp).trans ((Finset.card_le_card ball_subset_cls).trans (Nat.le_add_right _ _))
  have hd : ∀ X : Finset V, ∑ p ∈ P, (X ∩ cls (join ⊥ E) p).card ≤ X.card := by
    intro X
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_left)
    · intro p hp q hq hne
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      have h₁ := mem_cls.1 (Finset.mem_inter.1 hx).2
      have h₂ := mem_cls.1 (Finset.mem_inter.1 hx').2
      exact hne (hP p hp q hq ((join ⊥ E).trans' h₁ ((join ⊥ E).symm' h₂)))
  calc K * P.card = ∑ p ∈ P, K := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ P, ((cls (join ⊥ E) p).card + K * (B ∩ cls (join ⊥ E) p).card) :=
        Finset.sum_le_sum key
    _ = ∑ p ∈ P, (univ ∩ cls (join ⊥ E) p).card + K * ∑ p ∈ P, (B ∩ cls (join ⊥ E) p).card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp only [Finset.univ_inter]
    _ ≤ _ := Nat.add_le_add ((hd univ).trans_eq Finset.card_univ) (Nat.mul_le_mul_left K (hd B))

end TutteGrowth
