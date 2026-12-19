import Conjectures.Asides.Xkcd2529Success

/-! # Five classes up to reflection or interchange of axes

The hexadecimal masks are checked for closure under every transfer.
The contents of the letter bins are computed from the actual walks.
-/

namespace MarbleWalk.Sweep
open PowerSeries

def modelBand (d : Axis) (s f : ℕ) : Band where
  step := d.inc
  short := s
  full := f
  bins c := ((d.letters c).map d.bits).insertionSort (· ≤ ·)

namespace A3
def band := modelBand ⟨3,(1,0),by decide,by decide⟩
  0xe0380e0380e030080000000000000000 0xf8fe3f8fc3f0f83e0f03c00000000000
def denom : Poly := [1,-2,-1]
def numer : Poly := [114,42]
def initial : Poly := [0,36,42,6]
end A3

namespace B3
def band := modelBand ⟨3,(2,1),by decide,by decide⟩
  0x300c0201806010000000000000000000 0x781e0f83c0f0781e0703c00000000000
def denom : Poly := [1,-3]
def numer : Poly := [138]
def initial : Poly := [0,36,30]
end B3

namespace C4
def band := modelBand ⟨4,(2,0),by decide,by decide⟩
  0xe0380e0380e030080000000000000000 0xf9ff3f9fe3f1fc3e1f83c1f000000000
def denom : Poly := [1,-6,1]
def numer : Poly := [774,-218,16]
def initial : Poly := [0,100,174,-118,16]
end C4

namespace D4
def band := modelBand ⟨4,(1,1),by decide,by decide⟩
  0x180e0301c060380c0000000000000000 0x3c1f0783e0f07c1e0f83c1f000000000
def denom : Poly := [1,-10,16,-2,-11,8,-2]
def numer : Poly := [1152,-1944,612,328,-68,-112,56]
def initial : Poly := [0,100,152,-344,412,-772,732,-312,56]
end D4

namespace E4
def band := modelBand ⟨4,(3,1),by decide,by decide⟩
  0x30080601806010000000000000000000 0xf87f0f87e1f0fc1e0f83c1f000000000
def denom : Poly := [1,-4]
def numer : Poly := [516]
def initial : Poly := [0,100,116]
end E4

def choose (d : Axis) : Band :=
  if d.N = 3 then
    if d.inc = 10 then A3.band else B3.band
  else if d.inc = 20 then C4.band else if d.inc = 19 then D4.band else E4.band

set_option maxHeartbeats 5000000 in
theorem reflects (d : Axis) : (choose d).represents d := by
  have h : ∀ u ∈ axes, (choose u).represents u := by decide +kernel
  exact h _ (in_axes d)

set_option maxHeartbeats 3000000 in
theorem closed : A3.band.safe ∧ B3.band.safe ∧ C4.band.safe ∧ D4.band.safe ∧ E4.band.safe := by
  decide +kernel

theorem at_three : (space 3).card = 36 := by decide +kernel
theorem at_four : (space 4).card = 100 := by decide +kernel

end MarbleWalk.Sweep
