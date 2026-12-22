import Conjectures.Asides.Xkcd2529Data

/-! # Axial certificate for spacing 3

Each entry pairs an occupied-site mask with a proposed integer numerator.
The check recomputes every outgoing transition and compares the result.
-/

namespace MarbleWalk.Sweep.A3
open PowerSeries

private def p0 : Poly := [0,1]
private def p1 : Poly := [0,1,-1]
private def p2 : Poly := [0,1,1]
private def p3 : Poly := [0,16,7,2]
private def p4 : Poly := [0,25,7,-4]
private def p5 : Poly := [0,14,11,4]

def table : Table
  | .stop => [
      (0x0, denom)]
  | .free => [
      (0x0, p2),
      (0x80000000000000000, p0),
      (0x2000000000000000000000, p0),
      (0x2000080000000000000000, p1),
      (0x2010080000000000000000, []),
      (0x2020080000000000000000, p1),
      (0x2030080000000000000000, []),
      (0x4030080000000000000000, []),
      (0x6030000000000000000000, []),
      (0x802000080000000000000000, p1),
      (0x802010080000000000000000, []),
      (0x804010080000000000000000, []),
      (0x806010000000000000000000, []),
      (0x1004010080000000000000000, []),
      (0x1006010000000000000000000, [])]
  | .stem => [
      (0x40100400000000000, p4),
      (0xc0200000000000000, p3),
      (0xc0300400000000000, p3),
      (0x80e0300000000000000, p5),
      (0x80e0300400000000000, p5),
      (0x80e0300c00000000000, p5),
      (0x2008040000000000000000, p3),
      (0x2008040100400000000000, p3),
      (0x2008040300800000000000, p5),
      (0x2008040300c00000000000, p5),
      (0x2008060300c00000000000, p5)]
  | .jump => []
  | .back => []
  | .link => []
  | .pair => []
  | .start => [
      (0x0, initial)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checked : band.valid table denom := by decide +kernel

theorem equation {d : Axis} (hn : d.N = 3) (hb : choose d = band) :
    poly denom * directional d = poly numer := by
  have ht : band.represents d := hb ▸ reflects d
  have h := certificate (T := table) (p := initial) (closed.1) ht checked (by decide +kernel)
  apply truncate (by rw [hn];exact at_three : (space d.N).card = 36) h
  norm_num [initial,denom,numer,poly_cons,poly_nil]
  ring

end MarbleWalk.Sweep.A3
