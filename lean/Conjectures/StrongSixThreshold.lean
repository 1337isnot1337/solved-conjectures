import Conjectures.StrongSixFrames
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The density threshold in the strong six-cycle construction

We use integer powers to express the density condition in Lemma 1.
The size of the field only needs to exceed a constant depending on
the dimensions of the input matrices.
-/

namespace StrongSixShift

private theorem scale {p d t m : ℕ} (hd : 0 < d) (hm : m ≤ p^d)
    (hp : (2*d)^(2*d) * 32^(2*d*(t+1)) < p)
    (hdense : (p^d)^(2*d*(t+1)) ≤ p * m^(2*d*(t+1))) :
    ∃ u : ℕ, 0 < u ∧ 8*p^d ≤ u*m ∧ (2*d*(2*u)^(t+1))^d < p := by
  let e := 2*d*(t+1)
  let N := p^d
  have hpos : 0 < p := (Nat.zero_le _).trans_lt hp
  have hN : 0 < N := pow_pos hpos _
  have hmpos : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    rw [this,zero_pow (show 2*d*(t+1) ≠ 0 by positivity),mul_zero] at hdense
    exact (pow_pos hN _).not_ge hdense
  let u := 8 * (N/m + 1)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u,hu,?_,?_⟩
  · change 8*N ≤ 8*(N/m+1)*m
    rw [mul_assoc,mul_comm _ m]
    exact Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ N hmpos).le
  have hu' : 2*u*m ≤ 32*N := by
    change 2*(8*(N/m+1))*m ≤ 32*N
    change m ≤ N at hm
    rw [mul_assoc,mul_assoc,add_mul,one_mul]
    have := Nat.div_mul_le_self N m
    omega
  have hscale : (2*u)^e ≤ 32^e*p := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hmpos e)
    calc
      (2*u)^e*m^e = (2*u*m)^e := (mul_pow _ _ _).symm
      _ ≤ (32*N)^e := Nat.pow_le_pow_left hu' _
      _ = 32^e*N^e := mul_pow _ _ _
      _ ≤ 32^e*(p*m^e) := Nat.mul_le_mul_left _ hdense
      _ = 32^e*p*m^e := (mul_assoc _ _ _).symm
  have hsq : ((2*d*(2*u)^(t+1))^d)^2 < p^2 := by
    rw [← pow_mul,mul_pow,← pow_mul,show (t+1)*(d*2) = e from by unfold e; ring,
      mul_comm d 2,pow_two p]
    exact (Nat.mul_le_mul_left _ hscale).trans_lt (by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hp hpos)
  exact lt_of_not_ge fun h => hsq.not_ge (Nat.pow_le_pow_left h 2)

private theorem rounded {x u : ℕ} (hu : 0 < u) (hx : u ≤ x) :
    0 < x/u ∧ x ≤ 2*u*(x/u) := by
  have hx' : 1 ≤ x/u := (Nat.le_div_iff_mul_le hu).mpr (by simpa using hx)
  have := Nat.lt_mul_div_succ x hu
  have h := Nat.le_mul_of_pos_right u hx'
  rw [mul_add,mul_one] at this
  rw [mul_assoc]
  exact ⟨hx',by omega⟩

private theorem parameters {p d r t m : ℕ} (hd : 0 < d) (hr : 0 < r) (hm : m ≤ p^d)
    (hp : (2*d)^(2*d) * 32^(2*d*(t+1)) < p)
    (hdense : (p^d)^(2*d*(t+1)) ≤ p * m^(2*d*(t+1))) :
    ∃ b n L : ℕ, p^(r-1) ≤ b ∧ n*p^r + 2*(p^d*(2*b)) ≤ m*p^r ∧
      d*p^d*L*(p^r)^t < n*b^t*p ∧ p^d < L^d*p := by
  obtain ⟨u,hu,hmul,hpow⟩ := scale hd hm hp hdense
  let T := 2*d*(2*u)^(t+1)
  let L := p/T+1
  have hT : 0 < T := by unfold T; positivity
  have hL : 0 < L := Nat.succ_pos _
  have hsmall : T < p := (Nat.le_self_pow hd.ne' T).trans_lt hpow
  have hup : u ≤ p := calc
    u ≤ 2*u := by omega
    _ ≤ (2*u)^(t+1) := Nat.le_self_pow (Nat.succ_ne_zero t) _
    _ ≤ T := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ p := hsmall.le
  let N := p^d
  let Q := p^r
  let n := N/u
  let b := Q/u
  obtain ⟨hn,hn'⟩ := rounded hu (hup.trans (Nat.le_self_pow hd.ne' p))
  obtain ⟨hb,hb'⟩ := rounded hu (hup.trans (Nat.le_self_pow hr.ne' p))
  refine ⟨b,n,L,?_,?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hu).mpr
    exact (Nat.mul_le_mul_left _ hup).trans_eq (by rw [← pow_succ,Nat.sub_add_cancel hr])
  · apply Nat.le_of_mul_le_mul_left _ hu
    calc
      u*(n*Q + 2*(N*(2*b))) = (u*n)*Q + 4*(N*(u*b)) := by ring
      _ ≤ N*Q + 4*(N*Q) := Nat.add_le_add (Nat.mul_le_mul_right Q (Nat.mul_div_le N u))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le Q u)))
      _ ≤ 8*N*Q := by rw [mul_assoc]; omega
      _ ≤ u*m*Q := Nat.mul_le_mul_right Q hmul
      _ = u*(m*Q) := mul_assoc _ _ _
  · have hTL : T*L < 2*p := by
      change T*(p/T+1) < 2*p
      rw [mul_add,mul_one]
      have := Nat.mul_div_le p T
      omega
    have hnb : 0 < n*b^t := Nat.mul_pos hn (pow_pos hb _)
    apply Nat.lt_of_mul_lt_mul_left
    calc
      2*(d*N*L*Q^t) ≤ 2*(d*(2*u*n)*L*(2*u*b)^t) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ hn')) (Nat.pow_le_pow_left hb' _))
      _ = T*L*(n*b^t) := by unfold T; rw [mul_pow,pow_succ]; ring
      _ < 2*p*(n*b^t) := Nat.mul_lt_mul_of_pos_right hTL hnb
      _ = 2*(n*b^t*p) := by ac_rfl
  · calc
      p^d ≤ (T*L)^d := Nat.pow_le_pow_left (Nat.lt_mul_div_succ p hT).le _
      _ = L^d*T^d := by rw [mul_pow,mul_comm]
      _ < L^d*p := Nat.mul_lt_mul_of_pos_left hpow (pow_pos hL _)

variable {K I J F : Type} [Field F] [Fintype F] [Fintype K] [Fintype I]
  [DecidableEq K] [DecidableEq I] [Nonempty I]

/-- Lemma 1 over any sufficiently large finite field. For input matrices
with d entries in r columns the required density is p^(-1/(2d(2r+3))).
Raising to the denominator of the exponent gives the integer hypothesis below. -/
theorem dense_rigidity (a c : K) (hac : a ≠ c) {m : ℕ} :
    let p := Fintype.card F
    let d := Fintype.card (K × I)
    let r := Fintype.card I
    let e := 2*d*(2*r+3)
    (2*d)^(2*d) * 32^e < p → (p^d)^e ≤ p*m^e → Rigidity K I J F m := by
  intro p d r e hp hm A f hA hf
  let : Nonempty K := ⟨a⟩
  have hM : Fintype.card (Matrix K I F) = p^d := by
    change Fintype.card (K → I → F) = Fintype.card F ^ Fintype.card (K × I)
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_prod,← pow_mul,mul_comm]
  have hle : m ≤ p^d := hA.trans (A.card_le_univ.trans_eq hM)
  have he : e = 2*d*(2*(r+1)+1) := by unfold e; ring
  rw [he] at hp hm
  obtain ⟨b,n,L,hb,discard,keep,large⟩ :=
    parameters (d := d) (r := r) Fintype.card_pos Fintype.card_pos hle hp hm
  refine rigidity_count (J := J) a c hac (b := b) (n := n) (L := L) hb ?_ ?_ ?_ A f hA hf
  · rw [hM,Fintype.card_fun]
    exact discard
  · rw [Fintype.card_fun,Fintype.card_fun]
    exact keep
  · rw [hM]
    exact large

/-- In a strong subgraph of a lift with separating slopes, the active
left indices have density strictly below the threshold from Lemma 1. -/
theorem active_density {T : Type} [AddCommGroup T]
    {E : Left K I J F T → Right K I J F T → Prop} {C : Set (Matrix I J F)}
    {ξ : Matrix K I F → Matrix I J F → T} (a c : K) (hac : a ≠ c)
    (h : Strong E) (hl : Lifted E C ξ) (sep : Separates K C)
    (V : Finset (Left K I J F T)) (active : ∀ x ∈ V, ∃ s, E x s) :
    let p := Fintype.card F
    let d := Fintype.card (K × I)
    let r := Fintype.card I
    let e := 2*d*(2*r+3)
    (2*d)^(2*d) * 32^e < p → p*V.card^e < (p^d)^e := by
  intro p d r e hp
  by_contra! hm
  exact (lt_irrefl V.card) (active_bound h hl sep (dense_rigidity a c hac hp hm) V active)

end StrongSixShift
