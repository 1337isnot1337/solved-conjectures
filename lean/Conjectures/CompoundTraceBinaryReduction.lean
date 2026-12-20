import Conjectures.CompoundTraceBinaryPackets

/-! Integer permanent requests using actual binary multiplication. The
charge covers the packet, the scale word and the external sampler. The
rescaling of replies and later rational arithmetic are separate. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding Batch IntegerQuery

def extra (n b : ℕ) :=
  let w := n*b+1
  n*n*n*step b + (w+1+n*(n+1)*step w) + (w+1)

theorem step_mono : Monotone step := by
  intro a b h
  unfold step unitCost
  gcongr

private theorem extra_le {n b L : ℕ} (hb : 0 < b) (hn : n ≤ b)
    (hp : packet n b ≤ L) : extra n b ≤ packet n b * (3*step L+2) := by
  let p := packet n b
  have hh : n ≤ n*n := by
    rcases Nat.eq_zero_or_pos n with h|h
    · rw [h,zero_mul]
    exact Nat.le_mul_of_pos_left _ h
  have hnb := Nat.mul_le_mul_right b hh
  have hs := Nat.le_mul_of_pos_right (n*n) hb
  have hu : b ≤ p := by unfold p packet; omega
  have hw : n*b+1+1 ≤ p := by unfold p packet; omega
  have hc : n*n*n ≤ p := (Nat.mul_le_mul_left (n*n) hn).trans (by unfold p packet; omega)
  have hd : n*(n+1) ≤ p := by rw [Nat.mul_succ]; unfold p packet; omega
  have hc' := Nat.mul_le_mul hc (step_mono (hu.trans hp))
  have hd' := Nat.mul_le_mul hd
    (step_mono ((show n*b+1 ≤ p by omega).trans hp))
  have e : packet n b * (3*step L+2) = 3*(p*step L)+2*p := by unfold p; ring
  dsimp only [extra]
  rw [e]
  omega

variable {I : Type} [Fintype I] [LinearOrder I] {A d : ℕ} (S : Sampler A d)
  (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I)
  (ω : Tape A d Q ε δ)

def job (j : Calls Q ε δ) : ℚ × ℕ :=
  let u := index e Q ε j.2
  let D := closed (request Q ε j.2)
  let b := width Q ε
  let n := order Q ε
  let f := build u D b
  let y := S.draw (packet n b) f.bits (ω j.1)
  let z := divisor u D (n*b+1)
  (y.reply.value / readWord z.bits, f.work + z.work + (n*b+1+1) + y.charge)

theorem job_eq (hQ : ∀ i j, 0 ≤ Q i j) (j : Calls Q ε δ) :
    job S e Q ε δ ω j =
      ((S.job e Q ε δ ω j).1,(S.job e Q ε δ ω j).2 + extra (order Q ε) (width Q ε)) := by
  have hb : order Q ε * digits (closed (request Q ε j.2))+1 ≤ width Q ε :=
    Nat.succ_le_succ (Nat.mul_le_mul_left _ (request_digits hQ ε j.2))
  have hw := Nat.succ_le_succ (Nat.mul_le_mul_left (order Q ε) hb)
  dsimp only [job,Sampler.job,matrix]
  rw [build_eq _ _ hb,divisor_read _ _ hw,divisor_eq _ _ hw]
  dsimp only [bump,extra]
  have h (a b c d e : ℕ) : a+b+c+d+e = a+e+(b+c+d) := by omega
  exact Prod.ext rfl (h _ _ _ _ _)

def run : Report :=
  let t := collect (job S e Q ε δ ω) (plan Q ε δ)
  ⟨finish Q ε δ k t.rows,t.calls,t.charged⟩

private theorem rows_eq (hQ : ∀ i j, 0 ≤ Q i j) (xs : List (Calls Q ε δ)) :
    (collect (job S e Q ε δ ω) xs).rows = (collect (S.job e Q ε δ ω) xs).rows := by
  induction xs with
  | nil => rfl
  | cons j js ih => simp only [collect,job_eq S e Q ε δ ω hQ,ih]

theorem run_eq (hQ : ∀ i j, 0 ≤ Q i j) :
    run S e Q ε δ k ω =
      ⟨(S.run e Q ε δ k ω).result,(S.run e Q ε δ k ω).calls,
        (S.run e Q ε δ k ω).charged +
          Fintype.card (Calls Q ε δ) * extra (order Q ε) (width Q ε)⟩ := by
  dsimp only [run,Sampler.run]
  rw [rows_eq S e Q ε δ ω hQ,(trace _ _).2,(trace _ _).2,cost _ (plan_nodup Q ε δ),
    cost _ (plan_nodup Q ε δ),plan_full]
  simp only [job_eq S e Q ε δ ω hQ,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul]

private theorem total_extra {L : ℕ} (ht : Tables A d Q ε δ L) :
    Fintype.card (Calls Q ε δ) * extra (order Q ε) (width Q ε) ≤ L * (3*step L+2) := by
  have hp : Fintype.card (Calls Q ε δ) * packet (order Q ε) (width Q ε) ≤ L :=
    (Nat.mul_le_mul_left _ (by omega : packet (order Q ε) (width Q ε) ≤
      packet (order Q ε) (width Q ε) + 2 * block A d Q ε + 1)).trans ht.traffic
  have hw := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hp
  have hn : order Q ε ≤ width Q ε := by
    dsimp only [width]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_succ _)
  apply (Nat.mul_le_mul_left _ (extra_le (Nat.succ_pos _) hn hw)).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hp

/-- The packet and scale calculations and the sampler's stated charges
together are bounded by a cubic in the existing polynomial resource bound. -/
theorem reduction (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ) :
    let L := (polynomial A d).eval (parameter Q ε δ)
    let F := run S e Q ε δ k
    Tables A d Q ε δ L ∧ (∀ x, Arithmetic S.oracle e Q ε δ k x L) ∧
    (∀ x, (F x).calls = Fintype.card (Calls Q ε δ) ∧
      (F x).charged ≤ 8*L+L*(3*step L+2) ∧ 0 ≤ (F x).result) ∧
    (rho (lift Q) k = 0 → ∀ x, (F x).result = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun x => Close ε (rho (lift Q) k) (F x).result) := by
  obtain ⟨ht,ha,hc,hz,hp⟩ := S.reduction e Q ε δ k hQ he h1 hd
  simp only [run_eq S e Q ε δ k _ hQ]
  refine ⟨ht,ha,?_,hz,hp⟩
  intro x
  obtain ⟨hx,hc',hn⟩ := hc x
  exact ⟨hx,Nat.add_le_add hc' (total_extra Q ε δ ht),hn⟩

end CompoundTrace.RandomTape.Binary
