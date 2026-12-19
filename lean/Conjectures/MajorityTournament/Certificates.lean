module

public import Conjectures.MajorityTournament.Score
public import Conjectures.MajorityTournament.Lanes

/-!
# The finite row bounds

The early rows of the order will use the number of wins in weighted triples
and the statistic 2b + 5f. Both give lower bounds on the corresponding full
counts. Monotone envelopes turn those lower bounds into upper bounds on cost.
Later rows use just the two constraints on their position.
-/

@[expose] public section

namespace MajorityTournament.Charge
open Rotation Lane

def all : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && all n p

theorem all_ok {n : ℕ} {p : ℕ → Bool} (h : all n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [all, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 i (by omega)

def disc (d : ℕ) : ℕ := if d = 3 then 640000 else 0

def reach (d b f c : ℕ) := min ((2*d - c)/3) (2*b+4*f+c)

def test (av lv a b f c : ℕ) : Bool :=
  let d := size a b f c
  let t := reach d b f c
  let u := digit av (min (2*b+5*f) 135)
  let v := if t < 28 then u else min u (digit lv t)
  1000000 * units a b f c ≤ (v + disc d) * 3^(a+b)

def check (av lv c d : ℕ) : Bool :=
  all ((d-c)/3+1) fun f =>
    all ((d-c-3*f)/2+1) fun b =>
      test av lv (d-c-3*f-2*b) b f c

def Checks (A : ℕ → ℕ → ℕ) (L : ℕ → ℕ) :=
  ∀ c ≤ 2, ∀ d, 3 ≤ d → d < 186 → check (A c (min (d-c) 81)) (L c) c d = true

def tidy (v n : ℕ) : Bool := (v < modulus n) &&
  all n (fun i => digit v i < 2000000 && digit v (i+1) ≤ digit v i)

def safe (A : ℕ → ℕ → ℕ) (L : ℕ → ℕ) : Bool :=
  all 3 fun c => tidy (L c) 160 && all 82 (fun g => tidy (A c g) 136)

theorem test_ok {A : ℕ → ℕ → ℕ} {L : ℕ → ℕ} (h : Checks A L)
    (a b f c d : ℕ) (hc : c ≤ 2) (he : d = size a b f c) (hl : 3 ≤ d) (hh : d < 186) :
    test (A c (min (d-c) 81)) (L c) a b f c = true := by
  have w := h c hc d hl hh
  unfold size at he
  have u := all_ok w f (by omega)
  have v := all_ok u b (by omega)
  rwa [show a = d-c-3*f-2*b by omega]

end MajorityTournament.Charge
