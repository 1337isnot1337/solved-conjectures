import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# A kernel checker for self-packings of small graphs

A labelled graph on the vertices `0, …, n - 1` with `n ≤ 15` is coded by one natural number `T`.
Bits `0` to `31` hold a tag which the soundness proofs ignore (it separates the hash values of
literals in the kernel).  Bits `32 + 16 j` to `47 + 16 j` hold the neighbours of `j`.

* `run` searches for a self-packing by depth-first search;
* `row` enumerates codes which contain every graph with a given list of degrees;
* `descend` removes edges from a code until the remaining graphs pack.

The functions use explicit recursors, so that the kernel evaluates them quickly.
-/

namespace ZakSelfEmbedding

/-- Saved branching points `(i, p, A)` of the search. -/
inductive Stk
  | nil
  | cons (i p A : Nat) (tl : Stk)

/-- Classes of unprocessed vertices: the mask `w` of processed neighbours, the number `c` of
unprocessed neighbours, the size `s` and the degree `d`. -/
inductive Cls
  | nil
  | cons (w c s d : Nat) (tl : Cls)

/-- Evaluation of a number before its use. -/
noncomputable def force {β : Type} (x : Nat) (k : Nat → β) : β :=
  Nat.rec (k 0) (fun n _ => k (Nat.succ n)) x

/-- `a` if `x = 0` and `b` otherwise. -/
noncomputable def z {β : Type} (x : Nat) (a b : β) : β := Nat.rec a (fun _ _ => b) x

/-- `a` if `c` holds and `b` otherwise. -/
noncomputable def ifb {β : Type} (c : Bool) (a b : β) : β := Bool.rec b a c

/-- The number with bits `0, 16, …, 240`. -/
def ones : Nat := 0x0001000100010001000100010001000100010001000100010001000100010001

/-- Moves bit `q` to bit `16 q`. -/
noncomputable def spread (m : Nat) : Nat :=
  Nat.land (Nat.mul m 0x200040008001000200040008001000200040008001000200040008001) ones

/-- The neighbours of `j`. -/
noncomputable def rowOf (T j : Nat) : Nat :=
  Nat.land (Nat.shiftRight T (Nat.add 32 (Nat.mul 16 j))) 65535

/-- Depth-first search for a packing. Vertex `i` is to be placed on an element of `p`, elements
below the mask `lo` first; slot `k` of `A` lists the places allowed for vertex `i + k`. -/
noncomputable def run (n T lo : Nat) (fuel : Nat) : Nat → Nat → Nat → Stk → Bool :=
  Nat.rec (fun _ _ _ _ => false) (fun _ ih i p A stk =>
    z p (Stk.rec false (fun i' p' A' tl _ => ih i' p' A' tl) stk)
      (z (Nat.sub n (Nat.succ i)) true
      (force (Nat.log2 (z (Nat.land p lo) p (Nat.land p lo))) fun j =>
        force (Nat.pow 2 j) fun bj =>
        force (Nat.lor (Nat.mul (spread (Nat.shiftRight (rowOf T i) (Nat.succ i))) (rowOf T j))
          (Nat.mul bj ones)) fun X =>
        force (Nat.shiftRight A 16) fun B =>
        force (Nat.xor B (Nat.land B X)) fun A' =>
        ih (Nat.succ i) (Nat.land A' 65535) A' (Stk.cons i (Nat.xor p bj) A stk)))) fuel

/-- Search with several orders of preference. -/
noncomputable def tries (n T A : Nat) (l : List Nat) : Bool :=
  List.rec false (fun lo _ ih =>
    ifb (run n T lo 25 0 (Nat.land A 65535) A Stk.nil) true ih) l

/-- Search inside prescribed sets of places. -/
noncomputable def hints (n T F : Nat) (l : List Nat) : Bool :=
  List.rec false (fun h _ ih => ifb (force (Nat.land h F) fun A =>
    run n T 0 n 0 (Nat.land A 65535) A Stk.nil) true ih) l

/-- Membership in a list. -/
noncomputable def memb (T : Nat) (l : List Nat) : Bool :=
  List.rec false (fun a _ ih => ifb (Nat.beq T a) true ih) l

/-- Data for a leaf: the order, the preference masks, prescribed places and the list of codes
which need not pack. -/
structure Par where
  n : Nat
  los : List Nat
  hs : List Nat
  L : List Nat

/-- The code packs or belongs to the list. -/
noncomputable def leaf (P : Par) (T : Nat) : Bool :=
  force P.n fun n => force (Nat.mul (Nat.pred (Nat.pow 2 n)) ones) fun F =>
    ifb (tries n T F P.los) true (ifb (memb T P.L) true (hints n T F P.hs))

/-- Attaches the tag to the 16-bit rows `x`. -/
noncomputable def tag (x : Nat) : Nat :=
  Nat.add (Nat.mul x 4294967296) (Nat.mod x 4294967291)

/-- Adds the vertex `i` with neighbours `w`. -/
noncomputable def ins (i w T : Nat) : Nat :=
  tag (Nat.lor (Nat.shiftRight T 32)
    (Nat.lor (Nat.shiftLeft w (Nat.mul 16 i)) (Nat.shiftLeft (spread w) i)))

/-! ## Enumeration by degrees -/

/-- A class, omitted when empty. -/
noncomputable def mk0 (w c s d : Nat) (L : Cls) : Cls := z s L (Cls.cons w c s d L)

/-- Splits a class of size `s` into neighbours and nonneighbours of the new vertex. -/
noncomputable def splitCls (w c d w' : Nat) (ih : Nat → (Cls → Bool) → Bool) (K : Cls → Bool)
    (s : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun t need => ih need fun L => K (mk0 w' (Nat.pred c) t d L))
    (fun s' ihs t need =>
      ifb (ih need fun L => K (mk0 w' (Nat.pred c) t d (Cls.cons w c (Nat.succ s') d L)))
        (z need true (ihs (Nat.succ t) (Nat.pred need))) false) s

/-- Distributes `need` neighbours of the new vertex over the classes. For a class of degree `d` the
value `md d` is `0` without restriction, `1` if no vertex may be chosen and at least `2` if all
vertices must be chosen. -/
noncomputable def dist (b : Nat) (md : Nat → Nat) (cl : Cls) : Nat → (Cls → Bool) → Bool :=
  Cls.rec (fun need K => z need (K Cls.nil) true)
    (fun w c s d _ ih need K =>
      z c (ih need fun L => K (Cls.cons w c s d L))
        (Nat.rec (force (Nat.lor w b) fun w' => splitCls w c d w' ih K s 0 need)
          (fun m _ => z m (ih need fun L => K (Cls.cons w c s d L))
            (ifb (Nat.ble s need)
              (force (Nat.lor w b) fun w' =>
                ih (Nat.sub need s) fun L => K (Cls.cons w' (Nat.pred c) s d L)) true))
          (md d))) cl

/-- All classes have degree at most two, and `e` holds or some class has no processed
neighbour. -/
noncomputable def small (cl : Cls) : Bool → Bool :=
  Cls.rec (fun e => e)
    (fun w _ _ d _ ih e => ifb (Nat.ble d 2) (ih (ifb (Nat.beq w 0) true e)) false) cl

/-- Restrictions on adjacencies by the degrees of the two ends, a rule for vertices of degree two,
and the part of the enumeration which is examined. -/
structure Rule where
  md : Nat → Nat → Nat
  r2 : Bool
  i0 : Nat
  K : Nat
  r : Nat

/-- The enumeration: vertex `i` is taken from the first class. -/
noncomputable def row (P : Par) (Q : Rule) (k : Nat) : Nat → Nat → Cls → Bool :=
  Nat.rec (fun _ T _ => leaf P T)
    (fun _ ih i T cl => Cls.rec true (fun w c s d tl _ =>
      ifb (ifb (Nat.beq i Q.i0) (ifb (Nat.beq (Nat.mod T Q.K) Q.r) false true) false) true
      (ifb (ifb Q.r2 (ifb (Nat.beq d 2) (small tl (Nat.beq w 0)) false) false) true
      (force s fun s => force c fun c => force (ins i w T) fun T' => force (Nat.pow 2 i) fun b =>
        dist b (Q.md d) (mk0 w c (Nat.pred s) d tl) c fun L => ih (Nat.succ i) T' L))) cl) k

/-- Classes from a list of pairs (degree, number of vertices). -/
noncomputable def start (v : List (Nat × Nat)) : Cls :=
  List.rec Cls.nil (fun a _ ih => mk0 0 a.1 a.2 a.1 ih) v

/-- The enumeration for one list of degrees. -/
noncomputable def gen (P : Par) (Q : Rule) (v : List (Nat × Nat)) : Bool :=
  row P Q P.n 0 0 (start v)

/-- The enumeration for several lists of degrees. -/
noncomputable def gens (P : Par) (Q : Rule) (vs : List (List (Nat × Nat))) : Bool :=
  List.rec true (fun v _ ih => ifb (gen P Q v) ih false) vs

/-- No restriction. -/
def free : Nat → Nat → Nat := fun _ _ => 0

/-- Vertices of degree at most two are pairwise adjacent. -/
noncomputable def lowClique (a b : Nat) : Nat := ifb (Nat.ble a 2) (ifb (Nat.ble b 2) 2 0) 0

/-- A vertex of degree one is adjacent only to a vertex of degree one or `n / 2`. -/
noncomputable def leafRule (n a b : Nat) : Nat :=
  ifb (Nat.beq a 1) (ifb (Nat.beq b 1) 0 (ifb (Nat.beq (Nat.mul 2 b) n) 0 1))
    (ifb (Nat.beq b 1) (ifb (Nat.beq (Nat.mul 2 a) n) 0 1) 0)

/-! ## Descent to subgraphs -/

/-- Bit `e` of `m`. -/
noncomputable def bitb (m e : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m e) 1) 1

/-- The edges `16 a + b` with `a < b` of a code, among those in the list. -/
noncomputable def edg (T : Nat) (l : List Nat) : List Nat :=
  List.rec [] (fun e _ ih => ifb (bitb T (Nat.add 32 e)) (e :: ih) ih) l

/-- `a` is an end of the pair `e`. -/
noncomputable def inc (a e : Nat) : Bool :=
  ifb (Nat.beq (Nat.div e 16) a) true (Nat.beq (Nat.mod e 16) a)

/-- The number of pairs in the list with end `a`. -/
noncomputable def degIn (a : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun e _ ih => ifb (inc a e) (Nat.succ ih) ih) l

/-- The bound on the number of edges for maximum degree `d`: `t` if `d ≤ c`, else `s - d`. -/
noncomputable def cap (c t s d : Nat) : Nat := ifb (Nat.ble d c) t (Nat.sub s d)

/-- Some vertex `a < k` violates the bound for `len` edges. -/
noncomputable def viol (c t s : Nat) (E : List Nat) (len : Nat) (k : Nat) : Bool :=
  Nat.rec false (fun a ih => ifb (Nat.blt (cap c t s (degIn a E)) len) true ih) k

/-- `a + 1` for a vertex `a < k` whose edges alone violate the bound, `0` if there is none. -/
noncomputable def star (c t s : Nat) (E : List Nat) (k : Nat) : Nat :=
  Nat.rec 0 (fun a ih => force (degIn a E) fun d => ifb (Nat.blt (cap c t s d) d) (Nat.succ a) ih) k

/-- Some vertex `a < k` is isolated. -/
noncomputable def hasIso (T k : Nat) : Bool :=
  Nat.rec false (fun a ih => z (rowOf T a) true ih) k

/-- Removes the edge `16 a + b`. -/
noncomputable def cut (T e : Nat) : Nat :=
  tag (Nat.xor (Nat.shiftRight T 32)
    (Nat.lor (Nat.pow 2 e) (Nat.pow 2 (Nat.add (Nat.mul 16 (Nat.mod e 16)) (Nat.div e 16)))))

/-- The bound `cap`, a switch for isolated vertices, an exceptional code and the list of pairs. -/
structure Bnd where
  c : Nat
  t : Nat
  s : Nat
  iso : Bool
  exc : Nat
  prs : List Nat

/-- Removes in turn every edge which satisfies `f` and is still marked in `m`, and tests the
resulting code with `ih`. An edge which has been tried loses its mark. -/
noncomputable def branch (ih : Nat → Nat → Bool) (T : Nat) (f : Nat → Bool) (l : List Nat) :
    Nat → Bool :=
  List.rec (fun _ => true) (fun e _ ihl m =>
    ifb (ifb (bitb T (Nat.add 32 e)) (ifb (bitb m e) (f e) false) false)
      (force (Nat.xor m (Nat.pow 2 e)) fun m' =>
        ifb (force (cut T e) fun T' => ih T' m') (ihl m') false) (ihl m)) l

/-- Descent through subgraphs. The edges marked in `m` can still be removed. -/
noncomputable def descend (P : Par) (B : Bnd) (fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih T m =>
    ifb (ifb B.iso (hasIso T P.n) false) true
    (ifb (leaf P T) true
    (Nat.rec
      (ifb (ifb (Nat.beq T B.exc) true
          (viol B.c B.t B.s (edg T B.prs) (edg T B.prs).length P.n))
        (branch ih T (fun _ => true) B.prs m) false)
      (fun a _ => branch ih T (inc a) B.prs m)
      (star B.c B.t B.s (edg T B.prs) P.n)))) fuel

/-- All pairs are marked. -/
def allMarks : Nat := 2 ^ 256 - 1

/-- Descent from every code of a list. -/
noncomputable def descends (P : Par) (B : Bnd) (Ms : List Nat) : Bool :=
  List.rec true (fun M _ ih => ifb (descend P B 60 M allMarks) ih false) Ms

/-- Descent from all codes obtained from those in `Ms` by adding vertex `i` with neighbours in
`ws`. -/
noncomputable def exts (P : Par) (B : Bnd) (i : Nat) (ws Ms : List Nat) : Bool :=
  List.rec true (fun M _ ihM => ifb (List.rec true (fun w _ ih =>
    ifb (force (ins i w M) fun T => descend P B 60 T allMarks) ih false) ws : Bool) ihM false) Ms

/-- The pairs `16 a + b` with `a < b < n`. -/
def pairs (n : Nat) : List Nat :=
  (List.range n).flatMap fun a => ((List.range n).filter (a < ·)).map (16 * a + ·)

/-! ## Unfolding lemmas -/

@[simp] lemma force_eq {β : Type} (x : Nat) (k : Nat → β) : force x k = k x := by
  cases x <;> rfl

@[simp] lemma z_eq {β : Type} (x : Nat) (a b : β) : z x a b = if x = 0 then a else b := by
  cases x <;> rfl

@[simp] lemma ifb_eq {β : Type} (c : Bool) (a b : β) : ifb c a b = if c = true then a else b := by
  cases c <;> rfl

lemma run_zero (n T lo i p A : Nat) (stk : Stk) : run n T lo 0 i p A stk = false := rfl

lemma run_succ_nil (n T lo f i A : Nat) : run n T lo (f + 1) i 0 A Stk.nil = false := rfl

lemma run_succ_cons (n T lo f i A i' p' A' : Nat) (tl : Stk) :
    run n T lo (f + 1) i 0 A (Stk.cons i' p' A' tl) = run n T lo f i' p' A' tl := rfl

/-- The slots after vertex `i` has been placed on `j`. -/
noncomputable def next (T i j A : Nat) : Nat :=
  let X := spread (rowOf T i >>> (i + 1)) * rowOf T j ||| 2 ^ j * ones
  (A >>> 16) ^^^ (A >>> 16 &&& X)

/-- The place chosen in `p`. -/
noncomputable def pick (p lo : Nat) : Nat := Nat.log2 (if p &&& lo = 0 then p else p &&& lo)

lemma run_succ (n T lo f i p A : Nat) (stk : Stk) (hp : p ≠ 0) :
    run n T lo (f + 1) i p A stk = if n - (i + 1) = 0 then true else
      run n T lo f (i + 1) (next T i (pick p lo) A &&& 65535) (next T i (pick p lo) A)
        (Stk.cons i (p ^^^ 2 ^ pick p lo) A stk) := by
  change z p _ (z (n - (i + 1)) true
    (force (Nat.log2 (z (p &&& lo) p (p &&& lo))) fun j => force (2 ^ j) fun bj =>
      force (spread (rowOf T i >>> (i + 1)) * rowOf T j ||| bj * ones) fun X =>
      force (A >>> 16) fun B => force (B ^^^ (B &&& X)) fun A' =>
      run n T lo f (i + 1) (A' &&& 65535) A' (Stk.cons i (p ^^^ bj) A stk))) = _
  rw [z_eq, ite_eq_right hp, z_eq, force_eq, force_eq, force_eq, force_eq, force_eq, z_eq]
  rfl

end ZakSelfEmbedding
