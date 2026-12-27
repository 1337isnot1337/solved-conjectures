"""Independent rational interval check by ordinary-frequency convolution.
Pass the path to PHASE-BANDS.md as the sole argument. The calculation uses
only the printed table from the paper. Run with Python assertions enabled.
"""
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 check_frequencies.py PHASE-BANDS.md")
proof = Path(sys.argv[1]).read_bytes()
print("proof sha256", sha256(proof).hexdigest())
table = [list(map(int, s.split())) for s in
         proof.decode().split("```text")[1].split("```")[0].strip().splitlines()]
assert len(table) == len(set(tuple(z[:4]) for z in table)) == 19
assert all(len(z)==5 and z[0]>0 and all(abs(e)<=4 for e in z[:4]) for z in table)
r = F(25,8)
b = 1/r**4
# In any four-term relation each phase coordinate has absolute value
# at most 16. A nonzero polynomial with these integer coefficients
# cannot vanish at b, by the rational root theorem.
assert b.denominator>16
modes = [(sum(z[j]*b**j for j in range(4)), F(z[4],1000)) for z in table]
lo, hi = min(modes)[0], max(modes)[0]
assert lo>0
print("frequency interval",lo,hi)
D = 6
tones = [(x*b**i, c/r**i, i) for i in range(D+1) for x,c in modes]
assert len(set(f for f,c,i in tones))==len(tones)
# Compute the ordinary square of a seven-scale polynomial. Keep only
# frequencies first appearing when its highest band is attached.
square = defaultdict(F)
hits = Counter()
attached = set()
old = set()
for x,c,i in tones:
    for y,a,j in tones:
        square[x+y] += c*a
        hits[x+y] += 1
        (attached if min(i,j)==0 else old).add(x+y)
assert not attached & old
print("classes",len(attached),"multiplicities",sorted(Counter(hits[x] for x in attached).items()))
print("ordered pairs",sum(hits[x] for x in attached),"surviving ordered quadruples",sum(hits[x]**2 for x in attached))
assert sum(hits[x] for x in attached)==(2*D+1)*len(modes)**2
s = 10**21
def floor(q):
    return (q*s)//1
def bounds(q):
    return (F(floor(q),s), F(floor(q)+1,s))
def fmt(q):
    return f'{floor(q)//s}.{floor(q)%s:021d}'
def show(name,lower,upper):
    print(name,fmt(lower),fmt(upper+F(1,s)))
W = sum(bounds(square[x]**2/(2*x))[0] for x in attached)
Wp = W+F(len(attached),s)
show("W",W,Wp)
E = (2*sum(c*c for x,c in modes)*sum(c*c/x for x,c in modes)
     * (1/r**2)**(D+1)/(1-1/r**2))
Em = E/(1+b**(D+1)*hi/lo)
show("tail",Em,E)
M = sum(F(isqrt((s*s*c**4)//x),s) for x,c in modes)
Mp = M+F(len(modes),s)
show("M",M,Mp)
def atan_interval(e):
    t = F(1,e)
    v = sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(44))
    return v, v+t**89/89
def log_interval(e):
    t = (e-1)/(e+1)
    v = 2*sum(t**(2*j+1)/(2*j+1) for j in range(32))
    return v, v+2*t**65/(65*(1-t**2))
# pi/4=atan(1/2)+atan(1/3), r=2*(5/4)^2
pi,pip = [4*(x+y) for x,y in zip(atan_interval(2),atan_interval(3))]
ln,lnp = [x+2*y for x,y in zip(log_interval(F(2)),log_interval(F(5,4)))]
show("pi",pi,pip)
show("log",ln,lnp)
assert Wp<F("0.520373") and E<F("0.0000004") and M>F("1.14889")
assert lnp<F("1.139435") and pi>F("3.14159")
rounded = 8*F("1.139435")*(F("0.520373")+F("0.0000004"))/(F("3.14159")*F("1.14889")**2)
KL = 8*ln*(W+Em)/(pip*Mp**2)
KU = 8*lnp*(Wp+E)/(pi*M**2)
show("k",KL,KU)
print("ceiling from displayed rounded bounds",fmt(rounded+F(1,s)))
assert KL<KU<rounded<F(143,125)
