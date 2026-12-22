import Conjectures.CompoundTraceJSVRuntime

/-!
# A polynomially metered permanent sampler for integer packets

For a packet of length m the same bound covers the fair bits supplied,
the output words and the counted work. If the dimensions are malformed
the parser can return zero without entering the simulation.
-/

namespace CompoundTrace.RandomTape.JSV
open IntegerQuery

private theorem space (m n b : ℕ) (e : packet n b = m) :
    budget n b ≤ capacity m ∧ outputBits n b ≤ capacity m ∧
      Decode.headerCost m + responseCost n b ≤ capacity m := by
  subst m
  have h := capacity_bound n b
  omega

private def submit (m : ℕ) (p : Decode.Packet) (hw : p.work ≤ Decode.headerCost m)
    (u : Bits (capacity m)) : Sample (capacity m) :=
  if e : packet p.n p.b = m then
    let h := space m p.n p.b e
    let v := Adaptive.takeBits h.1 u
    let r := response p.n p.b p.data v
    have ok := response_bound p.n p.b p.data v
    ⟨⟨r.1,ok.1.mono h.2.1⟩,p.work+r.2,(Nat.add_le_add hw ok.2).trans h.2.2⟩
  else
    have h := header_room m
    ⟨⟨0,Width.zero.mono ((Nat.le_add_left _ _).trans h)⟩,p.work,hw.trans (Nat.le_of_succ_le h)⟩

def draw (m : ℕ) (bs : List Bool) (u : Bits (capacity m)) : Sample (capacity m) :=
  submit m (Decode.parse m bs) (Decode.parse_bound m bs).1 u

theorem draw_eq {n b : ℕ} {bs : List Bool} (hl : bs.length = packet n b)
    (hd : dimensions bs = (n,b)) (u : Bits (capacity (packet n b))) :
    (draw (packet n b) bs u).reply.value = (response n b (Decode.payload bs)
      (Adaptive.takeBits (space (packet n b) n b rfl).1 u)).1 := by
  obtain ⟨hn,hb,e⟩ := Decode.parse_dims hl hd
  have aux (p : Decode.Packet) (hw : p.work ≤ Decode.headerCost (packet n b))
      (ei : p.n = n) (ej : p.b = b) (ex : p.data = Decode.payload bs) :
      (submit (packet n b) p hw u).reply.value = (response n b (Decode.payload bs)
        (Adaptive.takeBits (space (packet n b) n b rfl).1 u)).1 := by
    rcases p with ⟨i,j,x,w⟩
    dsimp only at ei ej ex
    subst i j x
    simp [submit]
  exact aux _ _ hn hb e

theorem draw_good (n b : ℕ) (bs : List Bool) (hl : bs.length = packet n b)
    (hd : dimensions bs = (n,b)) :
    3/4 ≤ chance fair (fun u =>
      Good (decoded n bs) (draw (packet n b) bs u).reply.value) := by
  simp only [draw_eq hl hd]
  exact (response_good hd).trans_eq (Adaptive.pad (space (packet n b) n b rfl).1 _).symm

/-- Fixed relative accuracy 1/4 with success probability at least 3/4.
All dimensions, the initial and updated weights and the confidence
budget are computed from the packet itself. -/
def sampler : Sampler coefficient exponent where
  draw := draw
  correct := draw_good

end CompoundTrace.RandomTape.JSV
