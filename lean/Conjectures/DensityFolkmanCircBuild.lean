import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Conjectures.DensityFolkmanCircuit

/-!
# Polynomial-Size Boolean Circuits for Modular Polynomial Evaluation

Provides a lightweight bottom-up builder (`RevCirc`) for fan-in-2 `BoolCircuit`s
implementing unsigned addition, subtraction/comparison, modulo-`p` addition,
modulo-`p` multiplication, and Horner evaluation of a degree-`< d` polynomial
over `ZMod p`, proving `exists_polyLt_circuit` with `O(d * L^2)` gates.
-/

namespace DensityFolkman

namespace RevCirc

/-- A single fan-in-2 gate: left input wire, right input wire, truth table. -/
abbrev Gate := ℕ × ℕ × (Bool → Bool → Bool)

/-- A reversed gate list (newest gate at head) is valid for `L` input wires if
every gate reads strictly earlier wires. -/
def valid (L : ℕ) : List Gate → Prop
  | [] => True
  | (a, b, _) :: gs => a < L + gs.length ∧ b < L + gs.length ∧ valid L gs

/-- Evaluate wire `w` of a reversed gate list `gs` on input `x : Fin L → Bool`. -/
def eval (L : ℕ) : List Gate → (Fin L → Bool) → ℕ → Bool
  | [], x, w => if h : w < L then x ⟨w, h⟩ else false
  | (a, b, f) :: gs, x, w =>
    if w = L + gs.length then f (eval L gs x a) (eval L gs x b) else eval L gs x w

/-- `gs` extends `gs₀` by prepending new gates. -/
def Extends (gs₀ gs : List Gate) : Prop := ∃ extra, gs = extra ++ gs₀

lemma Extends.refl (gs : List Gate) : Extends gs gs := ⟨[], rfl⟩

lemma Extends.trans {gs₀ gs₁ gs₂ : List Gate}
    (h₁ : Extends gs₀ gs₁) (h₂ : Extends gs₁ gs₂) : Extends gs₀ gs₂ := by
  rcases h₁ with ⟨e₁, rfl⟩; rcases h₂ with ⟨e₂, rfl⟩
  exact ⟨e₂ ++ e₁, by simp⟩

lemma Extends.cons (g : Gate) (gs : List Gate) : Extends gs (g :: gs) := ⟨[g], rfl⟩

lemma Extends.le_length {gs₀ gs : List Gate} (h : Extends gs₀ gs) : gs₀.length ≤ gs.length := by
  rcases h with ⟨e, rfl⟩; simp

lemma eval_cons_lt {L : ℕ} (g : Gate) (gs : List Gate) (x : Fin L → Bool) {w : ℕ}
    (hw : w < L + gs.length) : eval L (g :: gs) x w = eval L gs x w := by
  rcases g with ⟨a, b, f⟩
  simp only [eval, Nat.ne_of_lt hw, ↓reduceIte]

lemma eval_cons_self {L : ℕ} (a b : ℕ) (f : Bool → Bool → Bool) (gs : List Gate)
    (x : Fin L → Bool) :
    eval L ((a, b, f) :: gs) x (L + gs.length) = f (eval L gs x a) (eval L gs x b) := by
  simp only [eval, ↓reduceIte]

lemma Extends.eval_eq {L : ℕ} {gs₀ gs : List Gate} (h : Extends gs₀ gs) (x : Fin L → Bool)
    {w : ℕ} (hw : w < L + gs₀.length) : eval L gs x w = eval L gs₀ x w := by
  rcases h with ⟨extra, rfl⟩
  induction extra with
  | nil => rfl
  | cons g rest ih =>
    rw [List.cons_append, eval_cons_lt _ _ _ (by simp; omega)]
    exact ih

lemma eval_input {L : ℕ} (gs : List Gate) (x : Fin L → Bool) (i : Fin L) :
    eval L gs x i.1 = x i := by
  have hext : Extends [] gs := ⟨gs, by simp⟩
  have h := hext.eval_eq x (by simp; exact i.2)
  simpa [eval, i.2] using h

private lemma valid_get {L : ℕ} (gs : List Gate) (hv : valid L gs) :
    ∀ (i : ℕ) (hi : i < gs.length),
      (gs[i]'hi).1 < L + (gs.length - 1 - i) ∧ (gs[i]'hi).2.1 < L + (gs.length - 1 - i) := by
  induction gs with
  | nil => intro i hi; simp at hi
  | cons g rest ih =>
    rcases g with ⟨a, b, f⟩
    rcases hv with ⟨ha, hb, hrest⟩
    intro i hi
    cases i with
    | zero => simpa using And.intro ha hb
    | succ k =>
      have hk : k < rest.length := by simp at hi; omega
      have hsub : rest.length - (k + 1) = rest.length - 1 - k := by omega
      simpa [hsub] using ih hrest k hk

/-- Convert a valid reversed gate list `gs` into a `BoolCircuit L gs.length`. -/
def toBoolCircuit {L : ℕ} (gs : List Gate) (hv : valid L gs) : BoolCircuit L gs.length where
  inL g := ⟨(gs[gs.length - 1 - g.1]'(by omega)).1, by
    have h := (valid_get gs hv (gs.length - 1 - g.1) (by omega)).1
    have hidx : gs.length - 1 - (gs.length - 1 - g.1) = g.1 := by omega
    rwa [hidx] at h⟩
  inR g := ⟨(gs[gs.length - 1 - g.1]'(by omega)).2.1, by
    have h := (valid_get gs hv (gs.length - 1 - g.1) (by omega)).2
    have hidx : gs.length - 1 - (gs.length - 1 - g.1) = g.1 := by omega
    rwa [hidx] at h⟩
  table g := (gs[gs.length - 1 - g.1]'(by omega)).2.2

private lemma eval_gate_step {L : ℕ} (gs : List Gate) (hv : valid L gs) (x : Fin L → Bool) :
    ∀ (g : Fin gs.length),
      eval L gs x (L + g.1) =
        (toBoolCircuit gs hv).table g
          (eval L gs x ((toBoolCircuit gs hv).inL g).1)
          (eval L gs x ((toBoolCircuit gs hv).inR g).1) := by
  induction gs with
  | nil => intro g; exact Fin.elim0 g
  | cons hd rest ih =>
    rcases hd with ⟨a, b, f⟩
    rcases hv with ⟨ha, hb, hrest⟩
    intro g
    by_cases htop : g.1 = rest.length
    · have hidx : rest.length - g.1 = 0 := by omega
      have htable : (toBoolCircuit ((a, b, f) :: rest) ⟨ha, hb, hrest⟩).table g = f := by
        simp [toBoolCircuit, hidx]
      have hinL : ((toBoolCircuit ((a, b, f) :: rest) ⟨ha, hb, hrest⟩).inL g).1 = a := by
        simp [toBoolCircuit, hidx]
      have hinR : ((toBoolCircuit ((a, b, f) :: rest) ⟨ha, hb, hrest⟩).inR g).1 = b := by
        simp [toBoolCircuit, hidx]
      rw [htable, hinL, hinR, htop, eval_cons_self, eval_cons_lt _ _ _ ha, eval_cons_lt _ _ _ hb]
    · have hlt : g.1 < rest.length := by have := g.2; simp at this; omega
      let g' : Fin rest.length := ⟨g.1, hlt⟩
      have hidx : rest.length - g.1 = (rest.length - 1 - g'.1) + 1 := by
        dsimp only [g']; omega
      have htable : (toBoolCircuit ((a, b, f) :: rest) ⟨ha, hb, hrest⟩).table g =
          (toBoolCircuit rest hrest).table g' := by
        simp [toBoolCircuit, hidx]
      have hinL : ((toBoolCircuit ((a, b, f) :: rest) ⟨ha, hb, hrest⟩).inL g).1 =
          ((toBoolCircuit rest hrest).inL g').1 := by
        simp [toBoolCircuit, hidx]
      have hinR : ((toBoolCircuit ((a, b, f) :: rest) ⟨ha, hb, hrest⟩).inR g).1 =
          ((toBoolCircuit rest hrest).inR g').1 := by
        simp [toBoolCircuit, hidx]
      have hl_lt : ((toBoolCircuit rest hrest).inL g').1 < L + rest.length := by
        have := ((toBoolCircuit rest hrest).inL g').2; omega
      have hr_lt : ((toBoolCircuit rest hrest).inR g').1 < L + rest.length := by
        have := ((toBoolCircuit rest hrest).inR g').2; omega
      rw [htable, hinL, hinR, eval_cons_lt _ _ _ (by omega),
        eval_cons_lt _ _ _ hl_lt, eval_cons_lt _ _ _ hr_lt]
      exact ih hrest g'

lemma toBoolCircuit_evalWire {L : ℕ} (gs : List Gate) (hv : valid L gs) (x : Fin L → Bool)
    (w : ℕ) (hw : w < L + gs.length) :
    (toBoolCircuit gs hv).evalWire x w hw = eval L gs x w := by
  let val : Fin (L + gs.length) → Bool := fun u => eval L gs x u.1
  have hcons := (BoolCircuit.wire_consistent_iff (toBoolCircuit gs hv) val).mp
    (fun g => eval_gate_step gs hv x g)
  have h := hcons ⟨w, hw⟩
  have hx : (fun i : Fin L => val ⟨i.1, by omega⟩) = x := funext fun i => eval_input gs x i
  rw [hx] at h
  exact h.symm

/-! ## Little-endian bit-list integer value -/

/-- Value of a little-endian list of Booleans. -/
def bitsValList : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsValList bs

lemma bitsValList_lt_pow (bs : List Bool) : bitsValList bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsValList]
  | cons b rest ih =>
    simp only [bitsValList, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma bitsValList_append (bs₁ bs₂ : List Bool) :
    bitsValList (bs₁ ++ bs₂) = bitsValList bs₁ + 2 ^ bs₁.length * bitsValList bs₂ := by
  induction bs₁ with
  | nil => simp [bitsValList]
  | cons b rest ih =>
    simp only [List.cons_append, bitsValList, List.length_cons, pow_succ', ih]
    ring

lemma bitsValList_map_not (bs : List Bool) :
    bitsValList (bs.map (!·)) + bitsValList bs + 1 = 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsValList]
  | cons b rest ih =>
    simp only [List.map_cons, bitsValList, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma bitsValList_take_of_lt {bs : List Bool} {B : ℕ} (hB : B ≤ bs.length)
    (hlt : bitsValList bs < 2 ^ B) : bitsValList (bs.take B) = bitsValList bs := by
  have hsplit : bs = bs.take B ++ bs.drop B := (List.take_append_drop B bs).symm
  have hlen : (bs.take B).length = B := List.length_take_of_le hB
  have hval := congrArg bitsValList hsplit
  rw [bitsValList_append, hlen] at hval
  have hzero : bitsValList (bs.drop B) = 0 := by
    by_contra hne
    have h1 : 1 ≤ bitsValList (bs.drop B) := by omega
    have h2 : 2 ^ B ≤ 2 ^ B * bitsValList (bs.drop B) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hzero, mul_zero, add_zero] at hval
  exact hval.symm

lemma bitsValList_natBits (L n : ℕ) :
    bitsValList (List.ofFn (natBits L n)) = n % 2 ^ L := by
  induction L generalizing n with
  | zero => simp [bitsValList, Nat.mod_one]
  | succ L ih =>
    rw [List.ofFn_succ, bitsValList]
    have htail : (fun i : Fin L => natBits (L + 1) n i.succ) = natBits L (n / 2) := by
      funext i
      simp only [natBits, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [htail, ih (n / 2)]
    have h0 : natBits (L + 1) n 0 = (n % 2 == 1) := by simp [natBits]
    rw [h0]
    have hmod2 : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
    have hdiv := Nat.div_add_mod n 2
    have hrem := Nat.div_add_mod (n / 2) (2 ^ L)
    have hlt1 : (n % 2) + 2 * ((n / 2) % 2 ^ L) < 2 ^ (L + 1) := by
      have := Nat.mod_lt (n / 2) (by positivity : 0 < 2 ^ L); omega
    have hdecomp : n = (n % 2 + 2 * ((n / 2) % 2 ^ L)) + 2 ^ (L + 1) * ((n / 2) / 2 ^ L) := by
      rw [hpow]; linarith
    have hmod_eq : n % 2 ^ (L + 1) = n % 2 + 2 * ((n / 2) % 2 ^ L) := by
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
    rw [hmod_eq]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [h]

/-! ## Gate-level combinators -/

/-- Prepend a single gate returning its wire index `L + gs.length`. -/
def addGate (L : ℕ) (gs : List Gate) (a b : ℕ) (f : Bool → Bool → Bool) : List Gate × ℕ :=
  ((a, b, f) :: gs, L + gs.length)

/-- Constant-bit gate (requires `0 < L`). -/
def constBit (L : ℕ) (gs : List Gate) (c : Bool) : List Gate × ℕ :=
  addGate L gs 0 0 (fun _ _ => c)

/-- Constant `B`-bit integer (little-endian `n % 2^B`). -/
def constBits (L : ℕ) (gs : List Gate) : ℕ → ℕ → List Gate × List ℕ
  | 0, _ => (gs, [])
  | B + 1, n =>
    let (gs₁, w) := constBit L gs (n % 2 == 1)
    let (gs₂, ws) := constBits L gs₁ B (n / 2)
    (gs₂, w :: ws)

lemma constBits_spec {L : ℕ} (hL : 0 < L) (gs : List Gate) (hv : valid L gs) (B n : ℕ) :
    let r := constBits L gs B n
    Extends gs r.1 ∧ valid L r.1 ∧ r.1.length = gs.length + B ∧ r.2.length = B ∧
    (∀ w ∈ r.2, w < L + r.1.length) ∧
    (∀ x, bitsValList (r.2.map (eval L r.1 x)) = n % 2 ^ B) := by
  induction B generalizing gs n with
  | zero =>
    refine ⟨Extends.refl gs, hv, by simp [constBits], by simp [constBits],
      by simp [constBits], fun _ => by simp [constBits, bitsValList, Nat.mod_one]⟩
  | succ B ih =>
    let gs₁ : List Gate := (0, 0, fun _ _ => (n % 2 == 1)) :: gs
    have hv₁ : valid L gs₁ := ⟨by omega, by omega, hv⟩
    rcases h₂ : constBits L gs₁ B (n / 2) with ⟨gs₂, ws⟩
    have hs₂ := ih gs₁ hv₁ (n / 2)
    rw [h₂] at hs₂; dsimp only at hs₂
    rcases hs₂ with ⟨hext₂, hv₂, hlen₂, hwlen₂, hmem₂, hval₂⟩
    have hcb : constBits L gs (B + 1) n = (gs₂, (L + gs.length) :: ws) := by
      simp [constBits, constBit, addGate, gs₁, h₂]
    rw [hcb]; dsimp only
    refine ⟨(Extends.cons _ gs).trans hext₂, hv₂, by simp only [gs₁, List.length_cons] at hlen₂ ⊢; omega,
      by simp [hwlen₂], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · have := hext₂.le_length; simp only [gs₁, List.length_cons] at this; omega
      · exact hmem₂ w hmem
    · intro x
      simp only [List.map_cons, bitsValList]
      have hw0 : eval L gs₂ x (L + gs.length) = (n % 2 == 1) := by
        rw [hext₂.eval_eq x (by simp only [gs₁, List.length_cons]; omega), eval_cons_self]
      rw [hw0, hval₂ x]
      have hmod2 : n % 2 < 2 := Nat.mod_lt n (by norm_num)
      have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
      have hdiv := Nat.div_add_mod n 2
      have hrem := Nat.div_add_mod (n / 2) (2 ^ B)
      have hlt1 : (n % 2) + 2 * ((n / 2) % 2 ^ B) < 2 ^ (B + 1) := by
        have := Nat.mod_lt (n / 2) (by positivity : 0 < 2 ^ B); omega
      have hdecomp : n = (n % 2 + 2 * ((n / 2) % 2 ^ B)) + 2 ^ (B + 1) * ((n / 2) / 2 ^ B) := by
        rw [hpow]; linarith
      have hmod_eq : n % 2 ^ (B + 1) = n % 2 + 2 * ((n / 2) % 2 ^ B) := by
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
      rw [hmod_eq]
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [h]

/-- Negate a single wire (1 gate). -/
def notBit (L : ℕ) (gs : List Gate) (a : ℕ) : List Gate × ℕ :=
  addGate L gs a a (fun u _ => !u)

/-- Bitwise negation of a wire list (`ws.length` gates). -/
def notBits (L : ℕ) (gs : List Gate) : List ℕ → List Gate × List ℕ
  | [] => (gs, [])
  | w :: ws =>
    let (gs₁, nw) := notBit L gs w
    let (gs₂, nws) := notBits L gs₁ ws
    (gs₂, nw :: nws)

lemma notBits_spec {L : ℕ} (gs : List Gate) (hv : valid L gs) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < L + gs.length) :
    let r := notBits L gs ws
    Extends gs r.1 ∧ valid L r.1 ∧ r.1.length = gs.length + ws.length ∧ r.2.length = ws.length ∧
    (∀ w ∈ r.2, w < L + r.1.length) ∧
    (∀ x, r.2.map (eval L r.1 x) = (ws.map (eval L gs x)).map (!·)) := by
  induction ws generalizing gs with
  | nil => exact ⟨Extends.refl gs, hv, by simp [notBits], rfl, by simp [notBits], fun _ => rfl⟩
  | cons w rest ih =>
    have hw : w < L + gs.length := hws w List.mem_cons_self
    let gs₁ : List Gate := (w, w, fun u _ => !u) :: gs
    have hv₁ : valid L gs₁ := ⟨hw, hw, hv⟩
    have hrest : ∀ u ∈ rest, u < L + gs₁.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem w hu); simp [gs₁]; omega
    rcases h₂ : notBits L gs₁ rest with ⟨gs₂, nws⟩
    have hs₂ := ih gs₁ hv₁ hrest
    rw [h₂] at hs₂; dsimp only at hs₂
    rcases hs₂ with ⟨hext₂, hv₂, hlen₂, hwlen₂, hmem₂, hval₂⟩
    have hnb : notBits L gs (w :: rest) = (gs₂, (L + gs.length) :: nws) := by
      simp [notBits, notBit, addGate, gs₁, h₂]
    rw [hnb]; dsimp only
    refine ⟨(Extends.cons _ gs).trans hext₂, hv₂, by simp only [gs₁, List.length_cons] at hlen₂ ⊢; omega,
      by simp [hwlen₂], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · have := hext₂.le_length; simp only [gs₁, List.length_cons] at this; omega
      · exact hmem₂ u hmem
    · intro x
      simp only [List.map_cons]
      congr 1
      · rw [hext₂.eval_eq x (by simp only [gs₁, List.length_cons]; omega), eval_cons_self]
      · rw [hval₂ x]
        congr 1
        refine List.map_congr_left fun u hu => ?_
        exact eval_cons_lt _ _ _ (hws u (List.mem_cons_of_mem w hu))

/-- 2-to-1 multiplexer `if sel then t else f` (3 gates). -/
def muxBit (L : ℕ) (gs : List Gate) (sel t f : ℕ) : List Gate × ℕ :=
  let (gs₁, a) := addGate L gs sel t (fun s u => s && u)
  let (gs₂, b) := addGate L gs₁ sel f (fun s v => (!s) && v)
  addGate L gs₂ a b (fun u v => u || v)

lemma muxBit_spec {L : ℕ} (gs : List Gate) (hv : valid L gs) {sel t f : ℕ}
    (hsel : sel < L + gs.length) (ht : t < L + gs.length) (hf : f < L + gs.length) :
    let r := muxBit L gs sel t f
    Extends gs r.1 ∧ valid L r.1 ∧ r.1.length = gs.length + 3 ∧ r.2 < L + r.1.length ∧
    (∀ x, eval L r.1 x r.2 = if eval L gs x sel then eval L gs x t else eval L gs x f) := by
  dsimp only [muxBit, addGate]
  have hv1 : valid L ((sel, t, fun s u => s && u) :: gs) := ⟨hsel, ht, hv⟩
  have hv2 : valid L ((sel, f, fun s v => (!s) && v) :: (sel, t, fun s u => s && u) :: gs) :=
    ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, hv1⟩
  have hv3 : valid L ((L + gs.length, L + ((sel, t, fun s u => s && u) :: gs).length, fun u v => u || v) ::
      (sel, f, fun s v => (!s) && v) :: (sel, t, fun s u => s && u) :: gs) :=
    ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, hv2⟩
  refine ⟨⟨[_, _, _], rfl⟩, hv3, by simp, by simp only [List.length_cons]; omega, fun x => ?_⟩
  rw [eval_cons_self, eval_cons_lt _ _ _ (by simp only [List.length_cons]; omega), eval_cons_self, eval_cons_self,
    eval_cons_lt _ _ _ hsel, eval_cons_lt _ _ _ hf]
  cases eval L gs x sel <;> cases eval L gs x t <;> cases eval L gs x f <;> rfl

/-- Bitwise multiplexer on equal-length wire lists (`3 * ts.length` gates). -/
def muxBits (L : ℕ) (gs : List Gate) (sel : ℕ) : List ℕ → List ℕ → List Gate × List ℕ
  | [], _ => (gs, [])
  | _, [] => (gs, [])
  | t :: ts, f :: fs =>
    let (gs₁, w) := muxBit L gs sel t f
    let (gs₂, ws) := muxBits L gs₁ sel ts fs
    (gs₂, w :: ws)

lemma muxBits_spec {L : ℕ} (gs : List Gate) (hv : valid L gs) {sel : ℕ}
    (hsel : sel < L + gs.length) (ts fs : List ℕ) (hlen : ts.length = fs.length)
    (hts : ∀ w ∈ ts, w < L + gs.length) (hfs : ∀ w ∈ fs, w < L + gs.length) :
    let r := muxBits L gs sel ts fs
    Extends gs r.1 ∧ valid L r.1 ∧ r.1.length = gs.length + 3 * ts.length ∧ r.2.length = ts.length ∧
    (∀ w ∈ r.2, w < L + r.1.length) ∧
    (∀ x, r.2.map (eval L r.1 x) = if eval L gs x sel then ts.map (eval L gs x) else fs.map (eval L gs x)) := by
  induction ts generalizing gs fs with
  | nil =>
    cases fs with
    | nil => exact ⟨Extends.refl gs, hv, by simp [muxBits], rfl, by simp [muxBits], fun _ => by simp [muxBits]⟩
    | cons _ _ => simp at hlen
  | cons t ts' ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs' =>
      have ht := hts t List.mem_cons_self
      have hf := hfs f List.mem_cons_self
      rcases h₁ : muxBit L gs sel t f with ⟨gs₁, w₁⟩
      have hs₁ := muxBit_spec gs hv hsel ht hf
      rw [h₁] at hs₁; dsimp only at hs₁
      rcases hs₁ with ⟨hext₁, hv₁, hlen₁, hw₁, hval₁⟩
      have hts' : ∀ u ∈ ts', u < L + gs₁.length := fun u hu => by
        have := hts u (List.mem_cons_of_mem t hu); omega
      have hfs' : ∀ u ∈ fs', u < L + gs₁.length := fun u hu => by
        have := hfs u (List.mem_cons_of_mem f hu); omega
      rcases h₂ : muxBits L gs₁ sel ts' fs' with ⟨gs₂, ws'⟩
      have hs₂ := ih gs₁ hv₁ (by omega) fs' (by simp at hlen; omega) hts' hfs'
      rw [h₂] at hs₂; dsimp only at hs₂
      rcases hs₂ with ⟨hext₂, hv₂, hlen₂, hwlen₂, hmem₂, hval₂⟩
      have hmb : muxBits L gs sel (t :: ts') (f :: fs') = (gs₂, w₁ :: ws') := by
        simp [muxBits, h₁, h₂]
      rw [hmb]; dsimp only
      refine ⟨hext₁.trans hext₂, hv₂, by simp; omega, by simp [hwlen₂], ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hmem
        · have := hext₂.le_length; omega
        · exact hmem₂ u hmem
      · intro x
        simp only [List.map_cons]
        have hhead : eval L gs₂ x w₁ = if eval L gs x sel then eval L gs x t else eval L gs x f := by
          rw [hext₂.eval_eq x hw₁, hval₁ x]
        have htail : ws'.map (eval L gs₂ x) =
            if eval L gs x sel then ts'.map (eval L gs x) else fs'.map (eval L gs x) := by
          rw [hval₂ x, hext₁.eval_eq x hsel]
          have h1 : ts'.map (eval L gs₁ x) = ts'.map (eval L gs x) :=
            List.map_congr_left fun u hu => hext₁.eval_eq x (hts u (List.mem_cons_of_mem t hu))
          have h2 : fs'.map (eval L gs₁ x) = fs'.map (eval L gs x) :=
            List.map_congr_left fun u hu => hext₁.eval_eq x (hfs u (List.mem_cons_of_mem f hu))
          rw [h1, h2]
        rw [hhead, htail]
        split_ifs <;> rfl

/-- 1-bit full adder returning `(gs', sumWire, carryOutWire)` (5 gates). -/
def fullAdder (L : ℕ) (gs : List Gate) (a b cin : ℕ) : List Gate × ℕ × ℕ :=
  let (gs₁, t1) := addGate L gs a b (fun u v => xor u v)
  let (gs₂, s) := addGate L gs₁ t1 cin (fun u v => xor u v)
  let (gs₃, t2) := addGate L gs₂ a b (fun u v => u && v)
  let (gs₄, t3) := addGate L gs₃ t1 cin (fun u v => u && v)
  let (gs₅, cout) := addGate L gs₄ t2 t3 (fun u v => u || v)
  (gs₅, s, cout)

lemma fullAdder_spec {L : ℕ} (gs : List Gate) (hv : valid L gs) {a b cin : ℕ}
    (ha : a < L + gs.length) (hb : b < L + gs.length) (hcin : cin < L + gs.length) :
    let r := fullAdder L gs a b cin
    Extends gs r.1 ∧ valid L r.1 ∧ r.1.length = gs.length + 5 ∧
    r.2.1 < L + r.1.length ∧ r.2.2 < L + r.1.length ∧
    (∀ x, (if eval L r.1 x r.2.1 then 1 else 0) + 2 * (if eval L r.1 x r.2.2 then 1 else 0) =
      (if eval L gs x a then 1 else 0) + (if eval L gs x b then 1 else 0) +
        (if eval L gs x cin then 1 else 0)) := by
  dsimp only [fullAdder, addGate]
  set gs₁ : List Gate := (a, b, fun u v => xor u v) :: gs
  set t1 : ℕ := L + gs.length
  set gs₂ : List Gate := (t1, cin, fun u v => xor u v) :: gs₁
  set s : ℕ := L + gs₁.length
  set gs₃ : List Gate := (a, b, fun u v => u && v) :: gs₂
  set t2 : ℕ := L + gs₂.length
  set gs₄ : List Gate := (t1, cin, fun u v => u && v) :: gs₃
  set t3 : ℕ := L + gs₃.length
  set gs₅ : List Gate := (t2, t3, fun u v => u || v) :: gs₄
  set cout : ℕ := L + gs₄.length
  have hl1 : gs₁.length = gs.length + 1 := rfl
  have hl2 : gs₂.length = gs.length + 2 := by simp [gs₂, hl1]
  have hl3 : gs₃.length = gs.length + 3 := by simp [gs₃, hl2]
  have hl4 : gs₄.length = gs.length + 4 := by simp [gs₄, hl3]
  have hl5 : gs₅.length = gs.length + 5 := by simp [gs₅, hl4]
  have hv1 : valid L gs₁ := ⟨ha, hb, hv⟩
  have hv2 : valid L gs₂ := ⟨by omega, by omega, hv1⟩
  have hv3 : valid L gs₃ := ⟨by omega, by omega, hv2⟩
  have hv4 : valid L gs₄ := ⟨by omega, by omega, hv3⟩
  have hv5 : valid L gs₅ := ⟨by omega, by omega, hv4⟩
  refine ⟨⟨[_, _, _, _, _], rfl⟩, hv5, hl5, by omega, by omega, fun x => ?_⟩
  have ht1 : eval L gs₁ x t1 = xor (eval L gs x a) (eval L gs x b) := eval_cons_self _ _ _ gs x
  have hs2 : eval L gs₂ x s = xor (eval L gs₁ x t1) (eval L gs₁ x cin) := eval_cons_self _ _ _ gs₁ x
  have hcin1 : eval L gs₁ x cin = eval L gs x cin := eval_cons_lt _ gs x hcin
  have hs5 : eval L gs₅ x s = xor (xor (eval L gs x a) (eval L gs x b)) (eval L gs x cin) := by
    rw [eval_cons_lt _ gs₄ x (by omega), eval_cons_lt _ gs₃ x (by omega),
      eval_cons_lt _ gs₂ x (by omega), hs2, ht1, hcin1]
  have ht2 : eval L gs₃ x t2 = (eval L gs x a && eval L gs x b) := by
    rw [eval_cons_self, eval_cons_lt _ gs₁ x (by omega), eval_cons_lt _ gs x ha,
      eval_cons_lt _ gs₁ x (by omega), eval_cons_lt _ gs x hb]
  have ht3 : eval L gs₄ x t3 = (xor (eval L gs x a) (eval L gs x b) && eval L gs x cin) := by
    rw [eval_cons_self, eval_cons_lt _ gs₂ x (by omega), eval_cons_lt _ gs₁ x (by omega), ht1,
      eval_cons_lt _ gs₂ x (by omega), eval_cons_lt _ gs₁ x (by omega), hcin1]
  have hcout5 : eval L gs₅ x cout =
      ((eval L gs x a && eval L gs x b) || (xor (eval L gs x a) (eval L gs x b) && eval L gs x cin)) := by
    rw [eval_cons_self, eval_cons_lt _ gs₃ x (by omega), ht2, ht3]
  rw [hs5, hcout5]
  cases eval L gs x a <;> cases eval L gs x b <;> cases eval L gs x cin <;> decide

/-- Ripple-carry adder on equal-length little-endian wire lists (`5 * xs.length` gates). -/
def addBitsCarry (L : ℕ) (gs : List Gate) (cin : ℕ) : List ℕ → List ℕ → List Gate × List ℕ × ℕ
  | [], _ => (gs, [], cin)
  | _, [] => (gs, [], cin)
  | a :: xs, b :: ys =>
    let (gs₁, s, c1) := fullAdder L gs a b cin
    let (gs₂, ss, cout) := addBitsCarry L gs₁ c1 xs ys
    (gs₂, s :: ss, cout)

lemma addBitsCarry_spec {L : ℕ} (gs : List Gate) (hv : valid L gs) {cin : ℕ}
    (hcin : cin < L + gs.length) (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < L + gs.length) (hys : ∀ w ∈ ys, w < L + gs.length) :
    let r := addBitsCarry L gs cin xs ys
    Extends gs r.1 ∧ valid L r.1 ∧ r.1.length = gs.length + 5 * xs.length ∧ r.2.1.length = xs.length ∧
    (∀ w ∈ r.2.1, w < L + r.1.length) ∧ r.2.2 < L + r.1.length ∧
    (∀ x, bitsValList (r.2.1.map (eval L r.1 x)) + (if eval L r.1 x r.2.2 then 2 ^ xs.length else 0) =
      (if eval L gs x cin then 1 else 0) +
        bitsValList (xs.map (eval L gs x)) + bitsValList (ys.map (eval L gs x))) := by
  induction xs generalizing gs cin ys with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨Extends.refl gs, hv, by simp [addBitsCarry], rfl, by simp [addBitsCarry], hcin,
        fun x => by simp [addBitsCarry, bitsValList]⟩
    | cons _ _ => simp at hlen
  | cons a xs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys' =>
      have ha := hxs a List.mem_cons_self
      have hb := hys b List.mem_cons_self
      rcases h₁ : fullAdder L gs a b cin with ⟨gs₁, s₁, c₁⟩
      have hs₁ := fullAdder_spec gs hv ha hb hcin
      rw [h₁] at hs₁; dsimp only at hs₁
      rcases hs₁ with ⟨hext₁, hv₁, hlen₁, hs₁, hc₁, hfa⟩
      have hxs' : ∀ u ∈ xs', u < L + gs₁.length := fun u hu => by
        have := hxs u (List.mem_cons_of_mem a hu); omega
      have hys' : ∀ u ∈ ys', u < L + gs₁.length := fun u hu => by
        have := hys u (List.mem_cons_of_mem b hu); omega
      rcases h₂ : addBitsCarry L gs₁ c₁ xs' ys' with ⟨gs₂, ss', cout⟩
      have hs₂ := ih gs₁ hv₁ hc₁ ys' (by simp at hlen; omega) hxs' hys'
      rw [h₂] at hs₂; dsimp only at hs₂
      rcases hs₂ with ⟨hext₂, hv₂, hlen₂, hslen₂, hmem₂, hcout₂, hval₂⟩
      have hab : addBitsCarry L gs cin (a :: xs') (b :: ys') = (gs₂, s₁ :: ss', cout) := by
        simp [addBitsCarry, h₁, h₂]
      rw [hab]; dsimp only
      refine ⟨hext₁.trans hext₂, hv₂, by simp; omega, by simp [hslen₂], ?_, hcout₂, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hmem
        · have := hext₂.le_length; omega
        · exact hmem₂ u hmem
      · intro x
        simp only [List.map_cons, bitsValList, List.length_cons, pow_succ']
        have hs_eq : eval L gs₂ x s₁ = eval L gs₁ x s₁ := hext₂.eval_eq x hs₁
        have hxs_eq : xs'.map (eval L gs₁ x) = xs'.map (eval L gs x) :=
          List.map_congr_left fun u hu => hext₁.eval_eq x (hxs u (List.mem_cons_of_mem a hu))
        have hys_eq : ys'.map (eval L gs₁ x) = ys'.map (eval L gs x) :=
          List.map_congr_left fun u hu => hext₁.eval_eq x (hys u (List.mem_cons_of_mem b hu))
        have h2 := hval₂ x
        rw [hxs_eq, hys_eq] at h2
        have h1 := hfa x
        rw [hs_eq]
        cases hc : eval L gs₂ x cout <;> cases hc1 : eval L gs₁ x c₁ <;>
          simp [hc, hc1] at h1 h2 ⊢ <;> linarith

/-- Unsigned `B`-bit subtraction/comparison `(ge, diff)` (`6 * xs.length + 1` gates):
`ge = decide (val xs ≥ val ys)`, and when `val xs ≥ val ys`, `val diff = val xs - val ys`. -/
def subGeBits (L : ℕ) (gs : List Gate) (xs ys : List ℕ) : List Gate × ℕ × List ℕ :=
  let (gs₁, one) := constBit L gs true
  let (gs₂, nys) := notBits L gs₁ ys
  let (gs₃, diff, cout) := addBitsCarry L gs₂ one xs nys
  (gs₃, cout, diff)

lemma subGeBits_spec {L : ℕ} (hL : 0 < L) (gs : List Gate) (hv : valid L gs)
    (xs ys : List ℕ) (hlen : xs.length = ys.length)
    (hxs : ∀ w ∈ xs, w < L + gs.length) (hys : ∀ w ∈ ys, w < L + gs.length) :
    let r := subGeBits L gs xs ys
    Extends gs r.1 ∧ valid L r.1 ∧ r.1.length = gs.length + 6 * xs.length + 1 ∧
    r.2.1 < L + r.1.length ∧ r.2.2.length = xs.length ∧ (∀ w ∈ r.2.2, w < L + r.1.length) ∧
    (∀ x,
      (eval L r.1 x r.2.1 = true ↔ bitsValList (ys.map (eval L gs x)) ≤ bitsValList (xs.map (eval L gs x))) ∧
      (bitsValList (ys.map (eval L gs x)) ≤ bitsValList (xs.map (eval L gs x)) →
        bitsValList (r.2.2.map (eval L r.1 x)) =
          bitsValList (xs.map (eval L gs x)) - bitsValList (ys.map (eval L gs x)))) := by
  let gs₁ : List Gate := (0, 0, fun _ _ => true) :: gs
  let oneW : ℕ := L + gs.length
  have hv₁ : valid L gs₁ := ⟨by omega, by omega, hv⟩
  have hys₁ : ∀ w ∈ ys, w < L + gs₁.length := fun w hw => by
    have := hys w hw; simp [gs₁]; omega
  rcases h₂ : notBits L gs₁ ys with ⟨gs₂, nys⟩
  have hs₂ := notBits_spec gs₁ hv₁ ys hys₁
  rw [h₂] at hs₂; dsimp only at hs₂
  rcases hs₂ with ⟨hext₂, hv₂, hlen₂, hny_len, hny_mem, hny_val⟩
  have hone₂ : oneW < L + gs₂.length := by have := hext₂.le_length; simp only [gs₁, oneW, List.length_cons] at this ⊢; omega
  have hxs₂ : ∀ w ∈ xs, w < L + gs₂.length := fun w hw => by
    have := hxs w hw; have := hext₂.le_length; simp only [gs₁, List.length_cons] at this; omega
  rcases h₃ : addBitsCarry L gs₂ oneW xs nys with ⟨gs₃, diff, ge⟩
  have hs₃ := addBitsCarry_spec gs₂ hv₂ hone₂ xs nys (by omega) hxs₂ hny_mem
  rw [h₃] at hs₃; dsimp only at hs₃
  rcases hs₃ with ⟨hext₃, hv₃, hlen₃, hdiff_len, hdiff_mem, hge₃, hadd⟩
  have hsg : subGeBits L gs xs ys = (gs₃, ge, diff) := by
    simp [subGeBits, constBit, addGate, gs₁, oneW, h₂, h₃]
  rw [hsg]; dsimp only
  have hext12 : Extends gs gs₂ := (Extends.cons _ gs).trans hext₂
  refine ⟨hext12.trans hext₃, hv₃, by simp only [gs₁, List.length_cons] at hlen₂; omega, hge₃, hdiff_len, hdiff_mem, ?_⟩
  intro x
  have hone_eval : eval L gs₂ x oneW = true := by
    rw [hext₂.eval_eq x (by simp only [gs₁, oneW, List.length_cons]; omega), eval_cons_self]
  have hxs_eq : xs.map (eval L gs₂ x) = xs.map (eval L gs x) :=
    List.map_congr_left fun u hu => hext12.eval_eq x (hxs u hu)
  have hys_eq : ys.map (eval L gs₁ x) = ys.map (eval L gs x) :=
    List.map_congr_left fun u hu => eval_cons_lt _ _ _ (hys u hu)
  have hnot_sum := bitsValList_map_not (ys.map (eval L gs x))
  have hny_sum : bitsValList (nys.map (eval L gs₂ x)) + bitsValList (ys.map (eval L gs x)) + 1 =
      2 ^ xs.length := by
    rw [hny_val x, hys_eq]; simpa [hlen] using hnot_sum
  have ha := hadd x
  rw [hone_eval, hxs_eq] at ha
  have hdiff_lt : bitsValList (diff.map (eval L gs₃ x)) < 2 ^ xs.length := by
    simpa [hdiff_len] using bitsValList_lt_pow (diff.map (eval L gs₃ x))
  have hxs_lt : bitsValList (xs.map (eval L gs x)) < 2 ^ xs.length := by
    simpa using bitsValList_lt_pow (xs.map (eval L gs x))
  have hys_lt : bitsValList (ys.map (eval L gs x)) < 2 ^ xs.length := by
    simpa [hlen] using bitsValList_lt_pow (ys.map (eval L gs x))
  constructor
  · cases hge : eval L gs₃ x ge <;> simp [hge] at ha ⊢ <;> omega
  · intro hle
    have hge : eval L gs₃ x ge = true := by
      cases h : eval L gs₃ x ge with
      | true => rfl
      | false => simp [h] at ha; omega
    simp [hge] at ha
    omega

/-- Modulo-`p` addition of two `B`-bit numbers `< p` (`14 * B + 8` gates). -/
def addModBits (L : ℕ) (gs : List Gate) (B : ℕ) (pWires xs ys : List ℕ) : List Gate × List ℕ :=
  let (gs₁, zWire) := constBit L gs false
  let (gs₂, sLow, sHi) := addBitsCarry L gs₁ zWire xs ys
  let s := sLow ++ [sHi]
  let (gs₃, ge, diff) := subGeBits L gs₂ s pWires
  muxBits L gs₃ ge (diff.take B) sLow

lemma addModBits_spec {L : ℕ} (hL : 0 < L) (gs : List Gate) (hv : valid L gs)
    {B p : ℕ} (hp_lt : 2 * p < 2 ^ (B + 1)) (pWires xs ys : List ℕ)
    (hp_len : pWires.length = B + 1) (hx_len : xs.length = B) (hy_len : ys.length = B)
    (hpw : ∀ w ∈ pWires, w < L + gs.length)
    (hxs : ∀ w ∈ xs, w < L + gs.length) (hys : ∀ w ∈ ys, w < L + gs.length)
    (hp_val : ∀ x, bitsValList (pWires.map (eval L gs x)) = p)
    (hx_lt : ∀ x, bitsValList (xs.map (eval L gs x)) < p)
    (hy_lt : ∀ x, bitsValList (ys.map (eval L gs x)) < p) :
    let r := addModBits L gs B pWires xs ys
    Extends gs r.1 ∧ valid L r.1 ∧ r.1.length = gs.length + 14 * B + 8 ∧
    r.2.length = B ∧ (∀ w ∈ r.2, w < L + r.1.length) ∧
    (∀ x, bitsValList (r.2.map (eval L r.1 x)) =
      (bitsValList (xs.map (eval L gs x)) + bitsValList (ys.map (eval L gs x))) % p) := by
  let gs₁ : List Gate := (0, 0, fun _ _ => false) :: gs
  let zWire : ℕ := L + gs.length
  have hv₁ : valid L gs₁ := ⟨by omega, by omega, hv⟩
  have hxs₁ : ∀ w ∈ xs, w < L + gs₁.length := fun w hw => by have := hxs w hw; simp [gs₁]; omega
  have hys₁ : ∀ w ∈ ys, w < L + gs₁.length := fun w hw => by have := hys w hw; simp [gs₁]; omega
  rcases h₂ : addBitsCarry L gs₁ zWire xs ys with ⟨gs₂, sLow, sHi⟩
  have hs₂ := addBitsCarry_spec gs₁ hv₁ (cin := zWire) (by simp only [gs₁, zWire, List.length_cons]; omega) xs ys (by omega) hxs₁ hys₁
  rw [h₂] at hs₂; dsimp only at hs₂
  rcases hs₂ with ⟨hext₂, hv₂, hlen₂, hsLow_len, hsLow_mem, hsHi_lt, hadd⟩
  have hext12 : Extends gs gs₂ := (Extends.cons _ gs).trans hext₂
  have hs_mem : ∀ w ∈ sLow ++ [sHi], w < L + gs₂.length := fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact hsLow_mem w h
    · simp at h; subst h; exact hsHi_lt
  have hpw₂ : ∀ w ∈ pWires, w < L + gs₂.length := fun w hw => by
    have := hpw w hw; have := hext12.le_length; omega
  rcases h₃ : subGeBits L gs₂ (sLow ++ [sHi]) pWires with ⟨gs₃, ge, diff⟩
  have hs₃ := subGeBits_spec hL gs₂ hv₂ (sLow ++ [sHi]) pWires
    (by simp [hsLow_len, hp_len, hx_len]) hs_mem hpw₂
  rw [h₃] at hs₃; dsimp only at hs₃
  rcases hs₃ with ⟨hext₃, hv₃, hlen₃, hge₃, hdiff_len, hdiff_mem, hsub⟩
  have hdt_len : (diff.take B).length = B := List.length_take_of_le (by simp [hdiff_len, hsLow_len, hx_len])
  have hdt_mem : ∀ w ∈ diff.take B, w < L + gs₃.length := fun w hw =>
    hdiff_mem w (List.mem_of_mem_take hw)
  have hsLow_mem₃ : ∀ w ∈ sLow, w < L + gs₃.length := fun w hw => by
    have := hsLow_mem w hw; have := hext₃.le_length; omega
  rcases h₄ : muxBits L gs₃ ge (diff.take B) sLow with ⟨gs₄, res⟩
  have hs₄ := muxBits_spec gs₃ hv₃ hge₃ (diff.take B) sLow (by omega) hdt_mem hsLow_mem₃
  rw [h₄] at hs₄; dsimp only at hs₄
  rcases hs₄ with ⟨hext₄, hv₄, hlen₄, hres_len, hres_mem, hmux⟩
  have ham : addModBits L gs B pWires xs ys = (gs₄, res) := by
    simp [addModBits, constBit, addGate, gs₁, zWire, h₂, h₃, h₄]
  rw [ham]; dsimp only
  refine ⟨(hext12.trans hext₃).trans hext₄, hv₄, ?_, by omega, hres_mem, ?_⟩
  · simp only [gs₁, List.length_cons, List.length_append, List.length_nil, hx_len, hsLow_len, hdt_len] at hlen₂ hlen₃ hlen₄ ⊢; omega
  · intro x
    have hz_eval : eval L gs₁ x zWire = false := eval_cons_self 0 0 (fun _ _ => false) gs x
    have hxs_eq : xs.map (eval L gs₁ x) = xs.map (eval L gs x) :=
      List.map_congr_left fun u hu => eval_cons_lt _ _ _ (hxs u hu)
    have hys_eq : ys.map (eval L gs₁ x) = ys.map (eval L gs x) :=
      List.map_congr_left fun u hu => eval_cons_lt _ _ _ (hys u hu)
    have hpw_eq : pWires.map (eval L gs₂ x) = pWires.map (eval L gs x) :=
      List.map_congr_left fun u hu => hext12.eval_eq x (hpw u hu)
    have hs_val : bitsValList ((sLow ++ [sHi]).map (eval L gs₂ x)) =
        bitsValList (xs.map (eval L gs x)) + bitsValList (ys.map (eval L gs x)) := by
      rw [List.map_append, bitsValList_append, List.map_singleton, List.length_map, hsLow_len, hx_len]
      have ha := hadd x
      rw [hz_eval, hxs_eq, hys_eq, hx_len] at ha
      simp only [bitsValList, mul_zero, add_zero] at ha ⊢
      cases hs : eval L gs₂ x sHi <;> simp [hs] at ha ⊢ <;> omega
    have hsLow_eq : sLow.map (eval L gs₃ x) = sLow.map (eval L gs₂ x) :=
      List.map_congr_left fun u hu => hext₃.eval_eq x (hsLow_mem u hu)
    have hsub_x := hsub x
    rw [hs_val, hpw_eq, hp_val x] at hsub_x
    have hsum_lt : bitsValList (xs.map (eval L gs x)) + bitsValList (ys.map (eval L gs x)) < 2 * p := by
      have := hx_lt x; have := hy_lt x; omega
    have h2B : p < 2 ^ B := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
      omega
    rw [hmux x]
    by_cases hge_p : p ≤ bitsValList (xs.map (eval L gs x)) + bitsValList (ys.map (eval L gs x))
    · have hge_t : eval L gs₃ x ge = true := hsub_x.1.mpr hge_p
      simp only [hge_t, ↓reduceIte]
      have hd_val := hsub_x.2 hge_p
      rw [List.map_take, bitsValList_take_of_lt (by simp [hdiff_len, hsLow_len, hx_len]) (by omega), hd_val]
      have hmod : (bitsValList (xs.map (eval L gs x)) + bitsValList (ys.map (eval L gs x))) % p =
          bitsValList (xs.map (eval L gs x)) + bitsValList (ys.map (eval L gs x)) - p := by
        rw [Nat.mod_eq_sub_mod hge_p, Nat.mod_eq_of_lt (by omega)]
      exact hmod.symm
    · have hge_f : eval L gs₃ x ge = false := by
        cases h : eval L gs₃ x ge
        · rfl
        · exact absurd (hsub_x.1.mp h) hge_p
      simp only [hge_f, Bool.false_eq_true, ↓reduceIte, hsLow_eq]
      have ha := hadd x
      rw [hz_eval, hxs_eq, hys_eq, hx_len] at ha
      have hsHi_f : eval L gs₂ x sHi = false := by
        cases h : eval L gs₂ x sHi
        · rfl
        · simp [h] at ha; omega
      simp [hsHi_f] at ha
      rw [ha, Nat.mod_eq_of_lt (by omega)]

/-- Modulo-`p` multiplication of `xs` by `ys` (`val xs < p`, `B`-bit result,
at most `B + ys.length * (31 * B + 16)` gates). -/
def mulModBits (L : ℕ) (gs : List Gate) (B : ℕ) (pWires xs : List ℕ) :
    List ℕ → List Gate × List ℕ
  | [] => constBits L gs B 0
  | y :: ys =>
    let (gs₁, r) := mulModBits L gs B pWires xs ys
    let (gs₂, dbl) := addModBits L gs₁ B pWires r r
    let (gs₃, add) := addModBits L gs₂ B pWires dbl xs
    muxBits L gs₃ y add dbl

lemma mulModBits_spec {L : ℕ} (hL : 0 < L) (gs : List Gate) (hv : valid L gs)
    {B p : ℕ} (hp_pos : 0 < p) (hp_lt : 2 * p < 2 ^ (B + 1)) (pWires xs ys : List ℕ)
    (hp_len : pWires.length = B + 1) (hx_len : xs.length = B)
    (hpw : ∀ w ∈ pWires, w < L + gs.length)
    (hxs : ∀ w ∈ xs, w < L + gs.length)
    (hys : ∀ w ∈ ys, w < L + gs.length)
    (hp_val : ∀ x, bitsValList (pWires.map (eval L gs x)) = p)
    (hx_lt : ∀ x, bitsValList (xs.map (eval L gs x)) < p) :
    let r := mulModBits L gs B pWires xs ys
    Extends gs r.1 ∧ valid L r.1 ∧ r.1.length = gs.length + B + ys.length * (31 * B + 16) ∧
    r.2.length = B ∧ (∀ w ∈ r.2, w < L + r.1.length) ∧
    (∀ x, bitsValList (r.2.map (eval L r.1 x)) =
      (bitsValList (xs.map (eval L gs x)) * bitsValList (ys.map (eval L gs x))) % p) := by
  induction ys generalizing gs with
  | nil =>
    dsimp only [mulModBits]
    rcases h₀ : constBits L gs B 0 with ⟨gs₀, z⟩
    have hs₀ := constBits_spec hL gs hv B 0
    rw [h₀] at hs₀; dsimp only at hs₀
    rcases hs₀ with ⟨hext, hv', hlen, hwlen, hmem, hval⟩
    exact ⟨hext, hv', by simp [hlen], hwlen, hmem, fun x => by simp [hval x, bitsValList]⟩
  | cons y ys' ih =>
    have hys' : ∀ w ∈ ys', w < L + gs.length := fun w hw => hys w (List.mem_cons_of_mem y hw)
    rcases h₁ : mulModBits L gs B pWires xs ys' with ⟨gs₁, r⟩
    have hs₁ := ih gs hv hpw hxs hys' hp_val hx_lt
    rw [h₁] at hs₁; dsimp only at hs₁
    rcases hs₁ with ⟨hext₁, hv₁, hlen₁, hr_len, hr_mem, hr_val⟩
    have hpw₁ : ∀ w ∈ pWires, w < L + gs₁.length := fun w hw => by
      have := hpw w hw; have := hext₁.le_length; omega
    have hpw_val₁ : ∀ x, bitsValList (pWires.map (eval L gs₁ x)) = p := fun x => by
      rw [List.map_congr_left fun u hu => hext₁.eval_eq x (hpw u hu)]; exact hp_val x
    have hr_lt : ∀ x, bitsValList (r.map (eval L gs₁ x)) < p := fun x => by
      rw [hr_val x]; exact Nat.mod_lt _ hp_pos
    rcases h₂ : addModBits L gs₁ B pWires r r with ⟨gs₂, dbl⟩
    have hs₂ := addModBits_spec hL gs₁ hv₁ hp_lt pWires r r hp_len hr_len hr_len hpw₁ hr_mem hr_mem
      hpw_val₁ hr_lt hr_lt
    rw [h₂] at hs₂; dsimp only at hs₂
    rcases hs₂ with ⟨hext₂, hv₂, hlen₂, hdbl_len, hdbl_mem, hdbl_val⟩
    have hext12 : Extends gs gs₂ := hext₁.trans hext₂
    have hpw₂ : ∀ w ∈ pWires, w < L + gs₂.length := fun w hw => by
      have := hpw w hw; have := hext12.le_length; omega
    have hxs₂ : ∀ w ∈ xs, w < L + gs₂.length := fun w hw => by
      have := hxs w hw; have := hext12.le_length; omega
    have hpw_val₂ : ∀ x, bitsValList (pWires.map (eval L gs₂ x)) = p := fun x => by
      rw [List.map_congr_left fun u hu => hext12.eval_eq x (hpw u hu)]; exact hp_val x
    have hxs_val₂ : ∀ x, bitsValList (xs.map (eval L gs₂ x)) = bitsValList (xs.map (eval L gs x)) := fun x => by
      rw [List.map_congr_left fun u hu => hext12.eval_eq x (hxs u hu)]
    have hdbl_lt : ∀ x, bitsValList (dbl.map (eval L gs₂ x)) < p := fun x => by
      rw [hdbl_val x]; exact Nat.mod_lt _ hp_pos
    rcases h₃ : addModBits L gs₂ B pWires dbl xs with ⟨gs₃, add⟩
    have hs₃ := addModBits_spec hL gs₂ hv₂ hp_lt pWires dbl xs hp_len hdbl_len hx_len hpw₂ hdbl_mem hxs₂
      hpw_val₂ hdbl_lt (fun x => by rw [hxs_val₂ x]; exact hx_lt x)
    rw [h₃] at hs₃; dsimp only at hs₃
    rcases hs₃ with ⟨hext₃, hv₃, hlen₃, hadd_len, hadd_mem, hadd_val⟩
    have hext13 : Extends gs gs₃ := hext12.trans hext₃
    have hy₃ : y < L + gs₃.length := by
      have := hys y List.mem_cons_self; have := hext13.le_length; omega
    have hdbl_mem₃ : ∀ w ∈ dbl, w < L + gs₃.length := fun w hw => by
      have := hdbl_mem w hw; have := hext₃.le_length; omega
    rcases h₄ : muxBits L gs₃ y add dbl with ⟨gs₄, res⟩
    have hs₄ := muxBits_spec gs₃ hv₃ hy₃ add dbl (by omega) hadd_mem hdbl_mem₃
    rw [h₄] at hs₄; dsimp only at hs₄
    rcases hs₄ with ⟨hext₄, hv₄, hlen₄, hres_len, hres_mem, hmux⟩
    have hmm : mulModBits L gs B pWires xs (y :: ys') = (gs₄, res) := by
      simp [mulModBits, h₁, h₂, h₃, h₄]
    rw [hmm]; dsimp only
    refine ⟨hext13.trans hext₄, hv₄, ?_, by omega, hres_mem, ?_⟩
    · simp only [List.length_cons, hadd_len] at hlen₁ hlen₂ hlen₃ hlen₄ ⊢; ring_nf at *; omega
    · intro x
      rw [hmux x, hext13.eval_eq x (hys y List.mem_cons_self)]
      have hdbl_eq : dbl.map (eval L gs₃ x) = dbl.map (eval L gs₂ x) :=
        List.map_congr_left fun u hu => hext₃.eval_eq x (hdbl_mem u hu)
      simp only [List.map_cons, bitsValList]
      set X := bitsValList (xs.map (eval L gs x))
      set Y' := bitsValList (ys'.map (eval L gs x))
      have hdbl_v : bitsValList (dbl.map (eval L gs₂ x)) = (X * (2 * Y')) % p := by
        rw [hdbl_val x, hr_val x, ← Nat.add_mod]
        congr 1; ring
      have hadd_v : bitsValList (add.map (eval L gs₃ x)) = (X * (1 + 2 * Y')) % p := by
        rw [hadd_val x, hdbl_v, hxs_val₂ x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; ring
      cases eval L gs x y
      · simp [hdbl_eq, hdbl_v]
      · simp [hadd_v]

/-- Evaluate `∑_{i < cs.length} cs[i] * x^i` in `ZMod p` by Horner's rule. -/
def hornerVal {p : ℕ} : List (ZMod p) → ZMod p → ZMod p
  | [], _ => 0
  | c :: cs, x => c + x * hornerVal cs x

/-- Circuit computing `(hornerVal cs (x : ZMod p)).val` in `B` bits. -/
def hornerModBits (L : ℕ) (gs : List Gate) (B : ℕ) (pWires xWires : List ℕ) {p : ℕ} :
    List (ZMod p) → List Gate × List ℕ
  | [] => constBits L gs B 0
  | c :: cs =>
    let (gs₁, r) := hornerModBits L gs B pWires xWires cs
    let (gs₂, prod) := mulModBits L gs₁ B pWires r xWires
    let (gs₃, cWires) := constBits L gs₂ B c.val
    addModBits L gs₃ B pWires prod cWires

lemma hornerModBits_spec {L : ℕ} (hL : 0 < L) (gs : List Gate) (hv : valid L gs)
    {B p : ℕ} [NeZero p] (hp_lt : 2 * p < 2 ^ (B + 1)) (pWires xWires : List ℕ)
    (hp_len : pWires.length = B + 1) (hx_len : xWires.length = B)
    (hpw : ∀ w ∈ pWires, w < L + gs.length)
    (hxs : ∀ w ∈ xWires, w < L + gs.length)
    (hp_val : ∀ x, bitsValList (pWires.map (eval L gs x)) = p)
    (hx_lt : ∀ x, bitsValList (xWires.map (eval L gs x)) < p)
    (cs : List (ZMod p)) :
    let r := hornerModBits L gs B pWires xWires cs
    Extends gs r.1 ∧ valid L r.1 ∧
    r.1.length = gs.length + B + cs.length * (B * (31 * B + 16) + 16 * B + 8) ∧
    r.2.length = B ∧ (∀ w ∈ r.2, w < L + r.1.length) ∧
    (∀ x, bitsValList (r.2.map (eval L r.1 x)) =
      (hornerVal cs ((bitsValList (xWires.map (eval L gs x)) : ℕ) : ZMod p)).val) := by
  have hp_pos : 0 < p := NeZero.pos p
  have hp_lt_2B : p < 2 ^ B := by
    have : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
    omega
  induction cs generalizing gs with
  | nil =>
    dsimp only [hornerModBits]
    rcases h₀ : constBits L gs B 0 with ⟨gs₀, z⟩
    have hs₀ := constBits_spec hL gs hv B 0
    rw [h₀] at hs₀; dsimp only at hs₀
    rcases hs₀ with ⟨hext, hv', hlen, hwlen, hmem, hval⟩
    exact ⟨hext, hv', by simp [hlen], hwlen, hmem, fun x => by simp [hval x, hornerVal]⟩
  | cons c cs' ih =>
    rcases h₁ : hornerModBits L gs B pWires xWires cs' with ⟨gs₁, r⟩
    have hs₁ := ih gs hv hpw hxs hp_val hx_lt
    rw [h₁] at hs₁; dsimp only at hs₁
    rcases hs₁ with ⟨hext₁, hv₁, hlen₁, hr_len, hr_mem, hr_val⟩
    have hpw₁ : ∀ w ∈ pWires, w < L + gs₁.length := fun w hw => by
      have := hpw w hw; have := hext₁.le_length; omega
    have hxs₁ : ∀ w ∈ xWires, w < L + gs₁.length := fun w hw => by
      have := hxs w hw; have := hext₁.le_length; omega
    have hpw_val₁ : ∀ x, bitsValList (pWires.map (eval L gs₁ x)) = p := fun x => by
      rw [List.map_congr_left fun u hu => hext₁.eval_eq x (hpw u hu)]; exact hp_val x
    have hxs_val₁ : ∀ x, bitsValList (xWires.map (eval L gs₁ x)) =
        bitsValList (xWires.map (eval L gs x)) := fun x => by
      rw [List.map_congr_left fun u hu => hext₁.eval_eq x (hxs u hu)]
    have hr_lt : ∀ x, bitsValList (r.map (eval L gs₁ x)) < p := fun x => by
      rw [hr_val x]; exact ZMod.val_lt _
    rcases h₂ : mulModBits L gs₁ B pWires r xWires with ⟨gs₂, prod⟩
    have hs₂ := mulModBits_spec hL gs₁ hv₁ hp_pos hp_lt pWires r xWires hp_len hr_len hpw₁ hr_mem hxs₁
      hpw_val₁ hr_lt
    rw [h₂] at hs₂; dsimp only at hs₂
    rcases hs₂ with ⟨hext₂, hv₂, hlen₂, hpr_len, hpr_mem, hpr_val⟩
    rcases h₃ : constBits L gs₂ B c.val with ⟨gs₃, cWires⟩
    have hs₃ := constBits_spec hL gs₂ hv₂ B c.val
    rw [h₃] at hs₃; dsimp only at hs₃
    rcases hs₃ with ⟨hext₃, hv₃, hlen₃, hc_len, hc_mem, hc_val⟩
    have hext13 : Extends gs gs₃ := (hext₁.trans hext₂).trans hext₃
    have hpw₃ : ∀ w ∈ pWires, w < L + gs₃.length := fun w hw => by
      have := hpw w hw; have := hext13.le_length; omega
    have hpr_mem₃ : ∀ w ∈ prod, w < L + gs₃.length := fun w hw => by
      have := hpr_mem w hw; have := hext₃.le_length; omega
    have hpw_val₃ : ∀ x, bitsValList (pWires.map (eval L gs₃ x)) = p := fun x => by
      rw [List.map_congr_left fun u hu => hext13.eval_eq x (hpw u hu)]; exact hp_val x
    have hpr_eq₃ : ∀ x, bitsValList (prod.map (eval L gs₃ x)) =
        bitsValList (prod.map (eval L gs₂ x)) := fun x => by
      rw [List.map_congr_left fun u hu => hext₃.eval_eq x (hpr_mem u hu)]
    have hpr_lt₃ : ∀ x, bitsValList (prod.map (eval L gs₃ x)) < p := fun x => by
      rw [hpr_eq₃ x, hpr_val x]; exact Nat.mod_lt _ hp_pos
    have hc_val_eq : ∀ x, bitsValList (cWires.map (eval L gs₃ x)) = c.val := fun x => by
      rw [hc_val x, Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt c) hp_lt_2B)]
    have hc_lt₃ : ∀ x, bitsValList (cWires.map (eval L gs₃ x)) < p := fun x => by
      rw [hc_val_eq x]; exact ZMod.val_lt c
    rcases h₄ : addModBits L gs₃ B pWires prod cWires with ⟨gs₄, res⟩
    have hs₄ := addModBits_spec hL gs₃ hv₃ hp_lt pWires prod cWires hp_len hpr_len hc_len hpw₃ hpr_mem₃ hc_mem
      hpw_val₃ hpr_lt₃ hc_lt₃
    rw [h₄] at hs₄; dsimp only at hs₄
    rcases hs₄ with ⟨hext₄, hv₄, hlen₄, hres_len, hres_mem, hres_val⟩
    have hhm : hornerModBits L gs B pWires xWires (c :: cs') = (gs₄, res) := by
      simp [hornerModBits, h₁, h₂, h₃, h₄]
    rw [hhm]; dsimp only
    refine ⟨hext13.trans hext₄, hv₄, ?_, hres_len, hres_mem, ?_⟩
    · simp only [List.length_cons, hx_len] at hlen₁ hlen₂ hlen₃ hlen₄ ⊢; ring_nf at *; omega
    · intro x
      rw [hres_val x, hpr_eq₃ x, hpr_val x, hr_val x, hxs_val₁ x, hc_val_eq x]
      simp only [hornerVal]
      set X : ℕ := bitsValList (xWires.map (eval L gs x))
      set H := hornerVal cs' (X : ZMod p)
      have hZ : (c + (X : ZMod p) * H).val = ((H.val * X) % p + c.val) % p := by
        rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, Nat.add_comm]
        have hmul : (X % p * H.val) % p = (H.val * X) % p := by
          rw [Nat.mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [hmul]
      exact hZ.symm

lemma hornerVal_eq_sum {p d : ℕ} (c : Fin d → ZMod p) (x : ZMod p) :
    hornerVal (List.ofFn c) x = ∑ i : Fin d, c i * x ^ i.1 := by
  induction d with
  | zero => simp [hornerVal]
  | succ d ih =>
    rw [List.ofFn_succ, hornerVal, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']; ring

/-- Exact gate count of the modular polynomial evaluation `< w` circuit (depends only on `L` and `d`). -/
def polyLtNumGates (L d : ℕ) : ℕ :=
  let B := L + 2
  (3 * B + 3) + d * (B * (31 * B + 16) + 16 * B + 8) + 6 * B + 2

lemma polyLtNumGates_pos (L d : ℕ) : 0 < polyLtNumGates L d := by
  dsimp only [polyLtNumGates]; omega

lemma polyLtNumGates_le {L : ℕ} (hL : 2 ≤ L) (d : ℕ) :
    polyLtNumGates L d ≤ (d + 1) * (200 * L ^ 2) := by
  dsimp only [polyLtNumGates]
  set B := L + 2
  have hB_le : B ≤ 2 * L := by omega
  have h1 : B * (31 * B + 16) + 16 * B + 8 ≤ 200 * L ^ 2 := by nlinarith
  have h2 : (3 * B + 3) + 6 * B + 2 ≤ 200 * L ^ 2 := by nlinarith
  have h3 : d * (B * (31 * B + 16) + 16 * B + 8) ≤ d * (200 * L ^ 2) :=
    Nat.mul_le_mul_left d h1
  nlinarith

private lemma eval_cast {L n m : ℕ} (h : n = m) (C : BoolCircuit L n)
    (hn : 0 < n) (hm : 0 < m) (x : Fin L → Bool) :
    (h ▸ C).eval hm x = C.eval hn x := by
  subst h; rfl

/-- Main circuit-builder theorem: for any `L ≥ 2`, `2^L < p ≤ 2^(L+1)`, `w ≤ p`,
and `c : Fin d → ZMod p`, there exists a `BoolCircuit L (polyLtNumGates L d)`
deciding `(∑ i, c i * x^i).val < w`. -/
theorem exists_polyLt_circuit {L p d : ℕ} [NeZero p] (hL : 2 ≤ L)
    (hp_gt : 2 ^ L < p) (hp_le : p ≤ 2 ^ (L + 1)) (w : ℕ) (hw_le : w ≤ p)
    (c : Fin d → ZMod p) :
    ∃ C : BoolCircuit L (polyLtNumGates L d),
      ∀ x : Fin (2 ^ L),
        C.eval (polyLtNumGates_pos L d) (natBits L x.1) = true ↔
          (∑ i : Fin d, c i * ((x.1 : ℕ) : ZMod p) ^ i.1).val < w := by
  let B : ℕ := L + 2
  have hL_pos : 0 < L := by omega
  have hp_lt_2B1 : 2 * p < 2 ^ (B + 1) := by
    have : 2 ^ (B + 1) = 4 * 2 ^ (L + 1) := by dsimp only [B]; ring
    omega
  have hp_lt_2B : p < 2 ^ B := by
    have : 2 ^ B = 2 * 2 ^ (L + 1) := by dsimp only [B]; ring
    omega
  -- Build: 2 zero padding bits for `xWires` (`L + 2 = B` bits), `pWires` (`B+1` bits), `wWires` (`B` bits).
  rcases h₁ : constBits L [] 2 0 with ⟨gs₁, zPad⟩
  have hs₁ := constBits_spec hL_pos [] trivial 2 0
  rw [h₁] at hs₁; dsimp only at hs₁
  rcases hs₁ with ⟨hext₁, hv₁, hlen₁, hz_len, hz_mem, hz_val⟩
  rcases h₂ : constBits L gs₁ (B + 1) p with ⟨gs₂, pWires⟩
  have hs₂ := constBits_spec hL_pos gs₁ hv₁ (B + 1) p
  rw [h₂] at hs₂; dsimp only at hs₂
  rcases hs₂ with ⟨hext₂, hv₂, hlen₂, hp_len, hp_mem, hp_val⟩
  rcases h₃ : constBits L gs₂ B w with ⟨gs₃, wWires⟩
  have hs₃ := constBits_spec hL_pos gs₂ hv₂ B w
  rw [h₃] at hs₃; dsimp only at hs₃
  rcases hs₃ with ⟨hext₃, hv₃, hlen₃, hw_len, hw_mem, hw_val⟩
  let xWires : List ℕ := List.range L ++ zPad
  have hx_len : xWires.length = B := by simp [xWires, hz_len, B]
  have hx_mem₃ : ∀ u ∈ xWires, u < L + gs₃.length := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · have := List.mem_range.mp h; omega
    · have := hz_mem u h; have := (hext₂.trans hext₃).le_length; omega
  have hp_mem₃ : ∀ u ∈ pWires, u < L + gs₃.length := fun u hu => by
    have := hp_mem u hu; have := hext₃.le_length; omega
  have hp_val₃ : ∀ f, bitsValList (pWires.map (eval L gs₃ f)) = p := fun f => by
    rw [List.map_congr_left fun u hu => hext₃.eval_eq f (hp_mem u hu), hp_val f,
      Nat.mod_eq_of_lt (lt_trans hp_lt_2B (by
        have : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
        omega))]
  have hx_val₃ : ∀ x : Fin (2 ^ L),
      bitsValList (xWires.map (eval L gs₃ (natBits L x.1))) = x.1 := fun x => by
    rw [List.map_append, bitsValList_append, List.length_map, List.length_range]
    have hlow : (List.range L).map (eval L gs₃ (natBits L x.1)) = List.ofFn (natBits L x.1) := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact eval_input gs₃ (natBits L x.1) ⟨i, by simpa using hi₁⟩
    have hhi : bitsValList (zPad.map (eval L gs₃ (natBits L x.1))) = 0 := by
      rw [List.map_congr_left fun u hu => (hext₂.trans hext₃).eval_eq _ (hz_mem u hu), hz_val]
      simp
    rw [hlow, hhi, mul_zero, add_zero, bitsValList_natBits, Nat.mod_eq_of_lt x.2]
  have hx_lt₃ : ∀ f, bitsValList (xWires.map (eval L gs₃ f)) < p := fun f => by
    rw [List.map_append, bitsValList_append, List.length_map, List.length_range]
    have hhi : bitsValList (zPad.map (eval L gs₃ f)) = 0 := by
      rw [List.map_congr_left fun u hu => (hext₂.trans hext₃).eval_eq _ (hz_mem u hu), hz_val]
      simp
    rw [hhi, mul_zero, add_zero]
    have hlt := bitsValList_lt_pow ((List.range L).map (eval L gs₃ f))
    simp at hlt; omega
  rcases h₄ : hornerModBits L gs₃ B pWires xWires (List.ofFn c) with ⟨gs₄, acc⟩
  have hs₄ := hornerModBits_spec hL_pos gs₃ hv₃ hp_lt_2B1 pWires xWires hp_len hx_len hp_mem₃ hx_mem₃
    hp_val₃ hx_lt₃ (List.ofFn c)
  rw [h₄] at hs₄; dsimp only at hs₄
  rcases hs₄ with ⟨hext₄, hv₄, hlen₄, hacc_len, hacc_mem, hacc_val⟩
  have hw_mem₄ : ∀ u ∈ wWires, u < L + gs₄.length := fun u hu => by
    have := hw_mem u hu; have := hext₄.le_length; omega
  rcases h₅ : subGeBits L gs₄ acc wWires with ⟨gs₅, geW, diffW⟩
  have hs₅ := subGeBits_spec hL_pos gs₄ hv₄ acc wWires (by omega) hacc_mem hw_mem₄
  rw [h₅] at hs₅; dsimp only at hs₅
  rcases hs₅ with ⟨hext₅, hv₅, hlen₅, hge₅, _, _, hsub₅⟩
  let gs₆ : List Gate := (geW, geW, fun u _ => !u) :: gs₅
  have hv₆ : valid L gs₆ := ⟨hge₅, hge₅, hv₅⟩
  have hlen_exact : gs₆.length = polyLtNumGates L d := by
    simp only [gs₆, List.length_cons, hlen₅, hlen₄, hlen₃, hlen₂, hlen₁, List.length_nil,
      List.length_ofFn, hacc_len, polyLtNumGates, B]
    ring
  refine ⟨hlen_exact ▸ toBoolCircuit gs₆ hv₆, fun x => ?_⟩
  rw [eval_cast hlen_exact (toBoolCircuit gs₆ hv₆) (by simp only [gs₆, List.length_cons]; omega)]
  unfold BoolCircuit.eval
  rw [toBoolCircuit_evalWire gs₆ hv₆]
  have htop : L + gs₆.length - 1 = L + gs₅.length := by simp [gs₆]
  rw [htop, eval_cons_self]
  have hw_eq₄ : wWires.map (eval L gs₄ (natBits L x.1)) = wWires.map (eval L gs₃ (natBits L x.1)) :=
    List.map_congr_left fun u hu => hext₄.eval_eq _ (hw_mem u hu)
  have hw_v : bitsValList (wWires.map (eval L gs₄ (natBits L x.1))) = w := by
    rw [hw_eq₄, hw_val, Nat.mod_eq_of_lt (lt_of_le_of_lt hw_le hp_lt_2B)]
  have hge_iff := (hsub₅ (natBits L x.1)).1
  rw [hw_v, hacc_val (natBits L x.1), hx_val₃ x, hornerVal_eq_sum] at hge_iff
  cases h : eval L gs₅ (natBits L x.1) geW
  · simp only [Bool.not_false, true_iff]
    by_contra hge
    exact Bool.false_ne_true (h.symm.trans (hge_iff.mpr (by omega)))
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_lt]
    exact hge_iff.mp h

end RevCirc

end DensityFolkman
