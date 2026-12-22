import Conjectures.Asides.Xkcd2529Shadow

/-! # A checker for a finite table of proposed numerators

All states within an orientation class have a common denominator.
For each entry, expand one transition and compare integer polynomials.
A missing successor returns none and fails the certificate.
-/

namespace MarbleWalk.Sweep

abbrev Table := State → List (ℕ × Poly)

def lookup (x : ℕ) : List (ℕ × Poly) → Option Poly
  | [] => none
  | (y,p)::xs => if x = y then some p else lookup x xs

theorem lookup_mem {x : ℕ} {s : List (ℕ × Poly)} {p : Poly} (h : lookup x s = some p) :
    (x,p) ∈ s := by
  induction s with
  | nil => simp [lookup] at h
  | cons a s ih =>
    rcases a with ⟨y,q⟩
    rw [lookup] at h
    split at h
    next e => simp [e,Option.some.inj h]
    exact List.mem_cons_of_mem _ (ih h)

theorem collect_all {α : Type} {f : α → Option Poly} {s : List α} {p : Poly}
    (h : collect f s = some p) : ∀ x ∈ s, ∃ q, f x = some q := by
  induction s generalizing p with
  | nil => simp
  | cons a s ih =>
    cases ha : f a with
    | none => simp [collect,ha] at h
    | some q =>
      cases hs : collect f s with
      | none => simp [collect,ha,hs] at h
      | some r =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨_,ha⟩
        exact ih hs _ hx

theorem collect_via {A B : Type} {f : A → Option Poly} {s : List A} {u : List B}
    {g : B → A} (hm : s.Perm (u.map g)) {n : ℕ} (v : B → ℤ)
    (h : ∀ w ∈ u, ∀ q, f (g w) = some q → atDeg q n = v w)
    (p : Poly) (hp : collect f s = some p) : atDeg p n = (u.map v).sum := by
  let a := fun x => atDeg ((f x).getD []) n
  rw [collect_sound s a (fun x _ q he => by simp [a,he]) p hp,(hm.map a).sum_eq,List.map_map]
  congr 1
  apply List.map_congr_left
  intro w hw
  obtain ⟨q,hq⟩ := collect_all hp (g w) (hm.mem_iff.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩))
  simpa [a,hq] using h _ hw _ hq

namespace Band
variable (b : Band) (T : Table) (q : Poly)

def follow (out : ℕ → Option Poly) : List Letter → ℕ → Option Poly
  | [], x => out x
  | c::cs, x => collect (fun y =>
      if x &&& y = 0 then follow out cs (x ||| y) else some []) (b.bins c)

def part (x : ℕ) (a : Rule) : Option Poly :=
  (b.follow (fun z => lookup (b.advance a z) (T a.dest)) a.letters x).map (delay a.cost)

def row (t : State) (x : ℕ) : Option Poly :=
  if t = .stop then some q else collect (b.part T x) (rules t)

def check (t : State) (x : ℕ) (p : Poly) : Bool :=
  match b.row T q t x with
  | none => false
  | some y => sameP p y

def valid : Bool :=
  states.all fun t => (T t).all fun item => b.check T q t item.1 item.2

theorem valid_at {b : Band} {T : Table} {q p : Poly} {t : State} {x : ℕ}
    (h : b.valid T q) (hp : (x,p) ∈ T t) :
    ∃ y, b.row T q t x = some y ∧ ∀ n, atDeg p n = atDeg y n := by
  have e : b.check T q t x p := List.all_eq_true.mp
    (List.all_eq_true.mp h _ (in_states t)) _ hp
  cases hy : b.row T q t x with
  | none => simp [check,hy] at e
  | some y =>
    simp [check,hy] at e
    exact ⟨y,rfl,sameP_sound e⟩

end Band
end MarbleWalk.Sweep
