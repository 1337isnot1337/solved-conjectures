import Conjectures.Asides.Xkcd2529Data

/-! # Oblique certificate for spacing 4

Each entry pairs an occupied-site mask with a proposed integer numerator.
The check recomputes every outgoing transition and compares the result.
-/

namespace MarbleWalk.Sweep.E4
open PowerSeries

private def p0 : Poly := [0,1]
private def p1 : Poly := [0,60,18]
private def p2 : Poly := [0,63,6]
private def p3 : Poly := [0,67,-10]
private def p4 : Poly := [0,68,-14]

def table : Table
  | .stop => [
      (0x0, denom)]
  | .free => [
      (0x0, p0),
      (0x10000000000000000000, [])]
  | .stem => [
      (0x40100402000000000, p4),
      (0x40100802000000000, p3),
      (0x40200802000000000, p2),
      (0x80200802000000000, p1)]
  | .jump => []
  | .back => []
  | .link => []
  | .pair => []
  | .start => [
      (0x0, initial)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checked : band.valid table denom := by decide +kernel

theorem equation {d : Axis} (hn : d.N = 4) (hb : choose d = band) :
    poly denom * directional d = poly numer := by
  have ht : band.represents d := hb ▸ reflects d
  have h := certificate (T := table) (p := initial) (closed.2.2.2.2) ht checked (by decide +kernel)
  apply truncate (by rw [hn];exact at_four : (space d.N).card = 100) h
  norm_num [initial,denom,numer,poly_cons,poly_nil]
  ring

end MarbleWalk.Sweep.E4
