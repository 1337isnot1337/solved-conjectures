import Conjectures.Asides.Xkcd2529Labelling

/-! # Finite masks for letters and their possible future intersections -/

namespace MarbleWalk.Sweep

def Axis.bits (d : Axis) : Path → ℕ
  | [] => 0
  | p::w => 2^d.idx p ||| bits d w

theorem Axis.bits_at (d : Axis) (w : Path) (i : ℕ) :
    (d.bits w).testBit i = true ↔ ∃ p ∈ w, d.idx p = i := by
  induction w with
  | nil => simp [bits]
  | cons p w ih => simp [bits,Nat.testBit_or,Nat.testBit_two_pow,ih]

structure Band where
  step : ℕ
  short : ℕ
  full : ℕ
  bins : Letter → List ℕ

namespace Band
variable (b : Band)

def covers : State → ℕ
  | .stop => 0
  | .free | .jump | .link => b.short
  | _ => b.full

/-- All bits above the cutoff are passed through unchanged. -/
def keep (t : State) (x : ℕ) := (x &&& b.covers t) ||| ((x >>> 128) <<< 128)

def active (t : State) (i : ℕ) := 128 ≤ i ∨ (b.covers t).testBit i = true

def advance (a : Rule) (x : ℕ) := b.keep a.dest (x >>> (a.move*b.step))

theorem kept {t : State} {i : ℕ} (x : ℕ) (hi : b.active t i) :
    (b.keep t x).testBit i = x.testBit i := by
  simp only [keep,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : 128 ≤ i
  · rw [decide_eq_true h,Nat.add_sub_of_le h]
    cases x.testBit i <;> simp
  simp [hi.resolve_left h,h]

def safe : Prop := ∀ t ∈ states, ∀ a ∈ rules t,
  (((b.covers a.dest <<< (a.move*b.step)) % 2^128) ||| b.covers t) = b.covers t ∧
  ∀ c ∈ a.letters, ∀ x ∈ b.bins c, (x ||| b.covers t) = b.covers t

instance : Decidable b.safe := by unfold safe;infer_instance

def represents (d : Axis) : Prop :=
  b.step = d.inc ∧ ∀ c ∈ alphabet, ((d.letters c).map d.bits).insertionSort (· ≤ ·) = b.bins c

instance (d : Axis) : Decidable (b.represents d) := by unfold represents;infer_instance

theorem letters_perm {d : Axis} (hr : b.represents d) (c : Letter) :
    (b.bins c).Perm ((d.letters c).map d.bits) := by
  rw [← hr.2 c (in_alphabet _)]
  exact List.perm_insertionSort _ _

theorem inherit_bit (hs : b.safe) {t : State} {a : Rule} (ha : a ∈ rules t) {i : ℕ}
    (hi : b.active a.dest i) : b.active t (a.move*b.step+i) := by
  let j := a.move*b.step
  by_cases h : 128 ≤ j+i
  · exact Or.inl h
  have he := congrArg (fun x : ℕ => x.testBit (j+i)) (hs _ (in_states _) _ ha).1
  have hb := hi.resolve_left (by omega)
  simp only [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    ← show j = a.move*b.step from rfl] at he
  simp [show j+i < 128 by omega,hb] at he
  exact Or.inr he

theorem uses (hs : b.safe) {t : State} {a : Rule} (ha : a ∈ rules t)
    {d : Axis} (hr : b.represents d) {c : Letter} (hc : c ∈ a.letters)
    {w : Path} (hw : w ∈ d.letters c) {p : Point} (hp : p ∈ w) :
    b.active t (d.idx p) := by
  have h : d.bits w ∈ b.bins c :=
    (b.letters_perm hr c).mem_iff.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩)
  have e := congrArg (fun x : ℕ => x.testBit (d.idx p)) ((hs _ (in_states _) _ ha).2 _ hc _ h)
  have he := (d.bits_at w _).mpr ⟨p,hp,rfl⟩
  simp [Nat.testBit_or,he] at e
  exact Or.inr e

end Band
end MarbleWalk.Sweep
