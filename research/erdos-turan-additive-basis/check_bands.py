"""Rational check of the phase construction, using only the Python standard library."""
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt

r = F(25, 8)
Q = r**4
# Each tuple is the four phase coefficients followed by 1000 times the amplitude.
rows = (
    (1, 0, 0, 0, 1000), (2,-1, 0, 0,-405), (3,-2, 0, 0,110), (4,-3, 0, 0,-20),
    (2,-2, 1, 0, 110), (2, 0,-1, 0,-95), (1,-1, 1, 0, 30), (3,-1,-1, 0, 65),
    (3,-3, 1, 0,-71), (4,-2,-1, 0,-27), (4,-4, 1, 0, 28), (2,-3, 2, 0,-27),
    (2, 0, 0,-1,-25), (2, 0,-2, 1, 29), (2,-2, 2,-1,-27), (1,-1, 0, 1, 21),
    (2,-2, 0, 1, 26), (3,-1, 0,-1, 19), (3,-3, 0, 1,-17),
)


def check():
    assert len({row[:4] for row in rows}) == len(rows)
    modes = []
    D = 6
    for *z, thousand in rows:
        xi = sum(v*Q**(-k) for k,v in enumerate(z))
        assert z[0]>0 and xi>0
        modes.append((tuple(z),F(thousand,1000),xi))

    # Group all terms in the square by the exponents of independent phases,
    # setting the larger of the two band indices to zero.
    groups = defaultdict(F)
    for z,c,xi in modes:
        for y,a,eta in modes:
            for d in range(D+1):
                phase = [0]*(4+D)
                for j in range(4):
                    phase[j] += z[j]
                    phase[d+j] += y[j]
                assert xi + Q**(-d)*eta == sum(x*Q**(-j) for j,x in enumerate(phase))
                groups[tuple(phase)] += (2 if d else 1)*c*a*r**(-d)
    fourth = sum(value**2/(2*sum(v*Q**(-j) for j,v in enumerate(key)))
                 for key,value in groups.items())
    tail = 2*r**(-2*D)/(r*r-1)*sum(c*c/xi for _,c,xi in modes)*sum(c*c for _,c,_ in modes)
    scale = 10**12
    mass = sum(c*c*F(scale,isqrt((xi.numerator*scale**2)//xi.denominator)+1)
               for _,c,xi in modes)

    # ln(r) by the atanh series, pi by Machin's identity.
    z = (r-1)/(r+1)
    n = 24
    log_upper = 2*(sum(z**(2*j+1)/(2*j+1) for j in range(n))
                   +z**(2*n+1)/((2*n+1)*(1-z*z)))
    def arctan(x,n):
        return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    pi_lower = 16*arctan(F(1,5),12)-4*arctan(F(1,239),5)
    upper = 8*log_upper*(fourth+tail)/(pi_lower*mass**2)
    assert upper < F(143,125)
    print("Phase bands:",len(modes),"modes,",len(groups),"phase classes.")
    for name,value,lower in (("mass",mass,True),("fourth",fourth,False),
                             ("tail",tail,False),("kappa",upper,False)):
        unit = 10**10
        floor_value = value.numerator * unit // value.denominator
        print(name,">=" if lower else "<",floor_value if lower else floor_value+1,"/ 10^10")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
