import HookQuintic

/-!
# Eight sets of reciprocal hooks for the fifteen partitions of seven

Conjugate tails have the same hooks. In each certificate Lean checks
the denominator recurrence, the quadratic error and the small indices.
-/

namespace HookAudit.Seven

def b4111 : Curve := ⟨[7,3,3,2,2,1],2903040,760,2400,6206816,42,
  [[(0,34072,0)],
   [(0,22680,0),(0,-22680,0)],
   [(0,35840,0),(0,-17920,-71680),(0,-17920,71680)],
   [(0,0,0),(0,0,-414720),(0,0,414720),
    (0,0,0),(0,0,0),(0,0,0),
    (0,0,0)]]⟩

private theorem check4111 : b4111.check := by decide +kernel
private theorem bounds4111 : b4111.bounds := by decide +kernel

theorem certified4111 : Valid b4111 :=
  ⟨bounds4111,by decide,reciprocal check4111⟩

def b331 : Curve := ⟨[5,4,3,2,2,1],2764800,590,5100,6710176,60,
  [[(0,19395,0)],
   [(2700,0,-116100),(-2700,0,116100)],
   [(0,0,102400),(0,0,-102400),(0,0,0)],
   [(0,0,86400),(0,0,86400),(0,0,-86400),
    (0,0,-86400)],
   [(0,0,221184),(0,0,-110592),(0,0,110592),
    (0,0,-221184),(0,0,0)]]⟩

private theorem check331 : b331.check := by decide +kernel
private theorem bounds331 : b331.bounds := by decide +kernel

theorem certified331 : Valid b331 :=
  ⟨bounds331,by decide,reciprocal check331⟩

def b421 : Curve := ⟨[6,4,3,2,1,1],1658880,670,2940,6903776,12,
  [[(0,25747,0)],
   [(540,0,-16020),(-540,0,16020)],
   [(0,5120,20480),(0,5120,-20480),(0,-10240,0)],
   [(0,0,51840),(0,0,51840),(0,0,-51840),
    (0,0,-51840)],
   [(0,0,-46080),(0,0,46080),(0,0,92160),
    (0,0,46080),(0,0,-46080),(0,0,-92160)]]⟩

private theorem check421 : b421.check := by decide +kernel
private theorem bounds421 : b421.bounds := by decide +kernel

theorem certified421 : Valid b421 :=
  ⟨bounds421,by decide,reciprocal check421⟩

def b511 : Curve := ⟨[7,4,3,2,2,1],3870720,830,6180,3631936,84,
  [[(0,39987,0)],
   [(3780,0,-253260),(-3780,0,253260)],
   [(0,0,143360),(0,0,0),(0,0,-143360)],
   [(0,0,120960),(0,0,-120960),(0,0,-120960),
    (0,0,120960)],
   [(0,0,0),(0,0,0),(0,0,0),
    (0,0,0),(0,0,552960),(0,0,-552960),
    (0,0,0)]]⟩

private theorem check511 : b511.check := by decide +kernel
private theorem bounds511 : b511.bounds := by decide +kernel

theorem certified511 : Valid b511 :=
  ⟨bounds511,by decide,reciprocal check511⟩

def b43 : Curve := ⟨[5,4,3,3,2,1],4147200,640,2400,7484576,60,
  [[(0,22600,0)],
   [(0,16200,0),(0,-16200,0)],
   [(0,51200,0),(0,-25600,51200),(0,-25600,-51200)],
   [(0,0,259200),(0,0,0),(0,0,-259200),
    (0,0,0)],
   [(0,0,331776),(0,0,0),(0,0,-331776),
    (0,0,165888),(0,0,-165888)]]⟩

private theorem check43 : b43.check := by decide +kernel
private theorem bounds43 : b43.bounds := by decide +kernel

theorem certified43 : Valid b43 :=
  ⟨bounds43,by decide,reciprocal check43⟩

def b52 : Curve := ⟨[6,5,3,2,2,1],4147200,790,5100,4580576,30,
  [[(0,35275,0)],
   [(2700,0,-134100),(-2700,0,134100)],
   [(0,12800,102400),(0,-25600,0),(0,12800,-102400)],
   [(0,0,165888),(0,0,-165888),(0,0,331776),
    (0,0,0),(0,0,-331776)],
   [(0,0,115200),(0,0,230400),(0,0,115200),
    (0,0,-115200),(0,0,-230400),(0,0,-115200)]]⟩

private theorem check52 : b52.check := by decide +kernel
private theorem bounds52 : b52.bounds := by decide +kernel

theorem certified52 : Valid b52 :=
  ⟨bounds52,by decide,reciprocal check52⟩

def b61 : Curve := ⟨[7,5,4,3,2,1],9676800,1040,2400,4133271,420,
  [[(0,60840,0)],
   [(0,37800,0),(0,-37800,0)],
   [(0,0,358400),(0,0,0),(0,0,-358400)],
   [(0,0,604800),(0,0,0),(0,0,-604800),
    (0,0,0)],
   [(0,0,774144),(0,0,-387072),(0,0,387072),
    (0,0,-774144),(0,0,0)],
   [(0,0,1382400),(0,0,0),(0,0,0),
    (0,0,0),(0,0,0),(0,0,0),
    (0,0,-1382400)]]⟩

private theorem check61 : b61.check := by decide +kernel
private theorem bounds61 : b61.bounds := by decide +kernel

theorem certified61 : Valid b61 :=
  ⟨bounds61,by decide,reciprocal check61⟩

def b7 : Curve := ⟨[7,6,5,4,3,2],58060800,1390,21300,41465761,420,
  [[(0,105955,0)],
   [(18900,0,-1921500),(-18900,0,1921500)],
   [(0,358400,0),(0,-179200,-716800),(0,-179200,716800)],
   [(0,0,1814400),(0,0,-1814400),(0,0,-1814400),
    (0,0,1814400)],
   [(0,0,4644864),(0,0,-2322432),(0,0,2322432),
    (0,0,-4644864),(0,0,0)],
   [(0,0,3225600),(0,0,1612800),(0,0,-1612800),
    (0,0,-3225600),(0,0,-1612800),(0,0,1612800)],
   [(0,0,8294400),(0,0,-8294400),(0,0,0),
    (0,0,0),(0,0,0),(0,0,0),
    (0,0,0)]]⟩

private theorem check7 : b7.check := by decide +kernel
private theorem bounds7 : b7.bounds := by decide +kernel

theorem certified7 : Valid b7 :=
  ⟨bounds7,by decide,reciprocal check7⟩

end HookAudit.Seven
