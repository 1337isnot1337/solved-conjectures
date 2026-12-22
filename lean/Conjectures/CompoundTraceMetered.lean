import Conjectures.CompoundTraceOracleTraffic

/-! Assemble each integer request while counting the multiplications for
clearing denominators. The combined counter also includes the packet
builder's work units and the charges supplied by the external sampler. -/

namespace CompoundTrace.RandomTape.Metered
open Encoding Batch Products IntegerQuery

variable {n b : ℕ}

private def entry (b : ℕ) (x : Item) : Frame :=
  let t := word b x.value
  {t with work := t.work + x.count}

private theorem pack_bits {f g : Fin n → Frame} (h : ∀ i, (f i).bits = (g i).bits) :
    (pack n f).bits = (pack n g).bits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := ih (f:=fun i => f i.succ) (g:=fun i => g i.succ) (fun i => h i.succ)
    simp only [pack,join,h,ht]

variable {J : Type} (u : J ≃ Fin n) (D : J → J → ℚ)

def build (b : ℕ) : Frame :=
  header n (header b (pack n fun i => pack n fun j => entry b (cell u D i j)))

theorem build_shape (b : ℕ) :
    Shape (build u D b) (packet n b) (n*n)
      (5*(n*n)*b+2*(n*n)+3*n+2*b+2+n*n*n) := by
  have h (i j : Fin n) : Shape (entry b (cell u D i j)) b 1 (b+1+n) := by
    obtain ⟨hl,hc,hw⟩ := word_shape b (cell u D i j).value
    exact ⟨hl,hc,congrArg₂ (· + ·) hw (cell_count u D i j)⟩
  obtain ⟨hl,hc,hw⟩ := pack_shape (n:=n) fun i => pack_shape (h i)
  unfold Shape build
  simp only [header,List.length_append,List.length_replicate,List.length_cons,hl,hc,hw,packet]
  constructor
  · ring
  constructor <;> ring

variable [Fintype J] [DecidableEq J]

theorem build_bits (b : ℕ) :
    (build u D b).bits =
      (encode n b (fun i j => integer D (u.symm i) (u.symm j))).bits := by
  simp only [build,encode,header]
  congr 1
  congr 1
  congr 1
  congr 1
  apply pack_bits
  intro i
  apply pack_bits
  intro j
  simp only [entry,cell_eq]

private theorem increased {K : Type} (f g : K → ℚ × ℕ) (d : ℕ)
    (h : ∀ j, f j = ((g j).1, (g j).2+d)) (xs : List K) :
    (collect f xs).rows = (collect g xs).rows ∧
    (collect f xs).calls = (collect g xs).calls ∧
    (collect f xs).charged = (collect g xs).charged + xs.length*d := by
  induction xs with
  | nil => simp [collect]
  | cons j xs ih =>
    simp only [collect,h,ih.1,ih.2.1,ih.2.2,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,trivial,by omega⟩

variable {I : Type} [Fintype I] [LinearOrder I] {A d : ℕ} (S : Sampler A d)
  (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I)
  (ω : Tape A d Q ε δ)

def job (j : Calls Q ε δ) : ℚ × ℕ :=
  let u := index e Q ε j.2
  let D := closed (request Q ε j.2)
  let f := build u D (width Q ε)
  let y := S.draw (packet (order Q ε) (width Q ε)) f.bits (ω j.1)
  let z := overall u D
  (y.reply.value / z.value, f.work + z.count + y.charge)

def extra (n : ℕ) := n*n*n + n*(n+1)

theorem job_eq (j : Calls Q ε δ) :
    job S e Q ε δ ω j =
      ((S.job e Q ε δ ω j).1,(S.job e Q ε δ ω j).2 + extra (order Q ε)) := by
  dsimp only [job,Sampler.job,matrix]
  rw [build_bits,overall_eq,overall_count,(build_shape _ _ _).2.2,
    (encode_shape _ _ _).2.2]
  unfold extra
  have h (a b c d : ℕ) : a+b+c+d = a+d+(b+c) := by omega
  exact Prod.ext rfl (h _ _ _ _)

def run : Report :=
  let t := collect (job S e Q ε δ ω) (plan Q ε δ)
  ⟨finish Q ε δ k t.rows,t.calls,t.charged⟩

theorem run_eq :
    run S e Q ε δ k ω =
      ⟨(S.run e Q ε δ k ω).result,(S.run e Q ε δ k ω).calls,
        (S.run e Q ε δ k ω).charged + Fintype.card (Calls Q ε δ) * extra (order Q ε)⟩ := by
  obtain ⟨hr,hc,hz⟩ := increased _ _ _ (job_eq S e Q ε δ ω) (plan Q ε δ)
  rw [← List.toFinset_card_of_nodup (plan_nodup Q ε δ),plan_full,Finset.card_univ] at hz
  dsimp only [run,Sampler.run]
  rw [hr,hc,hz]

omit [LinearOrder I] in
private theorem extra_le :
    extra (order Q ε) ≤ 2 * packet (order Q ε) (width Q ε) := by
  have hp : 0 < width Q ε := Nat.succ_pos _
  have hd : order Q ε ≤ width Q ε := by
    unfold width
    dsimp only
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_succ _)
  have h := Nat.mul_le_mul_left (order Q ε * order Q ε) hd
  have h' := Nat.le_mul_of_pos_right (order Q ε * order Q ε) hp
  unfold extra packet
  rw [Nat.mul_succ]
  omega

private theorem packet_bound {L : ℕ} (ht : Tables A d Q ε δ L) :
    Fintype.card (Calls Q ε δ) * packet (order Q ε) (width Q ε) ≤ L :=
  (Nat.mul_le_mul_left _ (by omega : packet (order Q ε) (width Q ε) ≤
    packet (order Q ε) (width Q ε) + 2 * block A d Q ε + 1)).trans ht.traffic

def ProductWidths (L : ℕ) :=
  ∀ a : Schedule Q ε,
    let u := index e Q ε a
    let D := closed (request Q ε a)
    (∀ i j, (cell u D i j).peak ≤ L) ∧ (overall u D).peak ≤ L

theorem widths {L : ℕ} (ht : Tables A d Q ε δ L) (hQ : ∀ i j, 0 ≤ Q i j) :
    ProductWidths e Q ε L := by
  have hp : packet (order Q ε) (width Q ε) ≤ L :=
    (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans (packet_bound Q ε δ ht)
  have hn : order Q ε ≤ order Q ε * order Q ε := by
    rcases Nat.eq_zero_or_pos (order Q ε) with h|h
    · rw [h,zero_mul]
    exact Nat.le_mul_of_pos_left _ h
  have hm := Nat.mul_le_mul_right (width Q ε) hn
  unfold packet at hp
  intro a
  let D := closed (request Q ε a)
  have hw : order Q ε * digits D + 1 ≤ width Q ε :=
    Nat.succ_le_succ (Nat.mul_le_mul_left _ (request_digits hQ ε a))
  constructor
  · intro i j
    exact (cell_fits _ _ i j).2.trans (hw.trans (by omega))
  exact (overall_fits _ _).2.trans
    ((Nat.succ_le_succ (Nat.mul_le_mul_left (order Q ε) hw)).trans (by omega))

/-- The charge includes the counted multiplications in the integer
matrix and scale, packet operations and the sampler's charge. The
assignment and postprocessing have separate size and iteration bounds. -/
theorem reduction (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ) :
    let L := (polynomial A d).eval (parameter Q ε δ)
    let F := run S e Q ε δ k
    Tables A d Q ε δ L ∧ ProductWidths e Q ε L ∧
    (∀ x, Arithmetic S.oracle e Q ε δ k x L) ∧
    (∀ x, (F x).calls = Fintype.card (Calls Q ε δ) ∧ (F x).charged ≤ 10*L ∧
      0 ≤ (F x).result) ∧
    (rho (lift Q) k = 0 → ∀ x, (F x).result = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun x => Close ε (rho (lift Q) k) (F x).result) := by
  obtain ⟨ht,ha,hc,hz,hp⟩ := S.reduction e Q ε δ k hQ he h1 hd
  have hext := Nat.mul_le_mul_left (Fintype.card (Calls Q ε δ)) (extra_le Q ε)
  rw [mul_left_comm (Fintype.card (Calls Q ε δ)) 2 (packet (order Q ε) (width Q ε))] at hext
  have h := hext.trans (Nat.mul_le_mul_left 2 (packet_bound Q ε δ ht))
  simp only [run_eq]
  refine ⟨ht,widths e Q ε δ ht hQ,ha,?_,hz,hp⟩
  intro x
  obtain ⟨hx,hc',hn⟩ := hc x
  exact ⟨hx,by omega,hn⟩

end CompoundTrace.RandomTape.Metered
