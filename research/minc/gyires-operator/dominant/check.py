"""Run all rational checks and the small-order enumeration. Python 3.9+, C++17."""
from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path
import subprocess
import tempfile

C = F(2535, 1000)
SMALL = F(2524, 1000)
ALPHA = F(19, 100)
BETA = F(13, 100)

# Order, pairs before and after connectivity test, level maxima from 0 to n.
TABLE = [
    (3, 1, 1, 256, 0, 0, 0),
    (4, 6, 6, 1296, 16, 96, 16, 16),
    (5, 25, 25, 7056, 160, 800, 96, 80, 0),
    (6, 322, 321, 40000, 2200, 6528, 832, 576, 32, 64),
    (7, 2317, 2311, 230400, 16800, 46592, 5056, 3584, 448, 224, 0),
    (8, 33192, 33095, 1336336, 112928, 317888, 39648, 26720, 3072, 2048, 192, 256),
    (9, 347187, 346457, 7772944, 844800, 2104128, 215872, 197856, 19040, 10496,
     1280, 1088, 0),
]

# First column gives 100a, then the three trial weights, then 10^6 times the bound.
TRIALS = [
    (0, 633398, 183301, 183301, 2534738),
    (2, 633337, 189157, 177506, 2534848),
    (5, 633017, 198052, 168931, 2535423),
    (10, 631877, 213159, 154964, 2537477),
    (16, 629513, 231718, 138769, 2541755),
    (25, 623961, 260331, 115708, 2551904),
    (40, 609558, 309580, 80861, 2578912),
    (60, 581225, 376501, 42274, 2635202),
    (85, 533779, 457141, 9080, 2741031),
    (100, 1, 1, 0, 2828430),
]


def entropy_bounds():
    points = []
    for percent, u, v, w, ceiling in TRIALS:
        a = F(percent, 100)
        b = F(ceiling, 10**6)
        points.append((a, b))
        if a == 1:
            assert b**2 >= 8
            continue
        weights = (u, v, w)
        entries = (F(2), 1+a, 1-a)
        for i in range(3):
            top = entries[i]**6 * sum(weights)**2
            top *= prod(weights[i]+weights[j] for j in range(3) if i != j)
            assert top <= b**6 * weights[i]**4
    for (x, b), (y, d) in zip(points, points[1:]):
        slope = (d-b)/(y-x)
        s = slope/(2*C*BETA)
        assert C*(1+BETA*s*s) >= b+slope*(s-x)
    print("Row trial weights and interpolating lines passed")


def constants():
    a = ALPHA
    assert 6*a*2 > 2
    assert SMALL**9 > 6*C**7
    assert SMALL**18 > 6*F("40.8")*C**12
    # Bound the two-heavy column expression by 40.8 using u=s+t, st <= u^2/4.
    q = F("40.8")
    assert 8-2*q*a**2 > 0
    p2 = q*a**2-(8-2*q*a**2)/4
    p1 = 2*q*a-16
    assert p2 > 0 and 4*p2*(q-40) > p1**2
    assert 1+(ALPHA-BETA)*F("0.81")/(1+ALPHA) > (C/SMALL)**9
    assert 4/SMALL-1 + ALPHA*F("1.71") < F("0.92")
    assert 2*ALPHA*(1+1/F("0.71")) < F("0.92")
    assert F(4, 3)*2*(F(1, 3)+F(1, 81)) > F("0.92")
    for n in range(5, 11):
        bound = C if n == 10 else SMALL
        assert factorial(n)*bound**n < 4*n**n
    assert C*10**10 < 11**10
    print("Column, cycle and order cutoffs passed")


def levels():
    # Row k of each vector, in thousandths. Verify by squaring.
    rounded = [
        (996, 0, 0, 0),
        (888, 99, 148, 25, 7),
        (821, 124, 175, 28, 8, 0),
        (774, 182, 202, 34, 10, 1, 1),
        (736, 199, 217, 35, 12, 2, 1, 0),
        (702, 205, 227, 40, 13, 2, 1, 1, 1),
        (671, 222, 233, 38, 15, 2, 1, 1, 1, 0),
    ]
    for n, _, _, *values in TABLE:
        b = [F(t, 1000) for t in rounded[n-3]]
        assert len(b) == len(values) == n+1
        for k, t in enumerate(values):
            assert t*comb(n, k) <= b[k]**2 * n**k * SMALL**(2*n)
        if n == 3:
            assert b[0] < 1 and not any(b[1:])
            continue
        x = F("0.9")
        a = sum(b[k]*x**(k-2) for k in range(2, n+1))-ALPHA
        assert b[1]+2*a*x >= 0
        assert b[0]+b[1]*x+a*x**2 < 1
    print("All seven coefficient estimates passed")


def enumeration():
    src = Path(__file__).resolve().with_name("coefficients.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"coefficients"
        subprocess.run(["c++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-pedantic",
                        str(src), "-o", str(exe)], check=True)
        out = subprocess.check_output([str(exe)], text=True)
    rows = [tuple(map(int, line.split())) for line in out.splitlines()]
    assert rows == TABLE
    print(out, end="")
    print("Every level maximum matched")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    entropy_bounds()
    constants()
    levels()
    enumeration()
