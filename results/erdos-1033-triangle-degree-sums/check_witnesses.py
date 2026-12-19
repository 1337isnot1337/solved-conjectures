"""Exact checks for the two highest classes in witnesses.md."""
from sympy import Rational as Q, discriminant, factor, symbols


def main():
    l, v, d, h, y, j = symbols("l v d h y j")
    # y here means gamma, the small complementary parameter.
    r = (1 + h/l)/2
    m = (1+d+j)/2
    b = (1-y*(1+l)-h)/2
    raw = y*(1+l)+h+v*h-d*(l*v-1)-(d-v*h)*j-j*j
    assert factor(2*(m-b-j*m-l*v*(r*d-h*m/l)) - raw) == 0
    c = Q(3, 125)
    a = (1+1/v)*(Q(107, 250)-Q(9, 250)*l)-Q(1, 3)-2*c/(1+v)
    D = 4+1/v+2/(1+v)
    L = 3*b-1-d
    sign = Q(1, 3)+3*d+j-(1+1/v)*L+2*(d+h)/(1+v)
    assert factor(sign.subs({h: c, y: c})-(j-a+D*d)) == 0
    f = raw.subs({h: c, y: c, j: a-D*d})
    assert factor(f.diff(d, 2)-2*D*(1-D)) == 0
    poly = (27*(v*v+v)*l*l-(71*v*v+240*v+9)*l+72*v*v+269*v+357)
    assert factor(750*v*D*f.subs(d, a/D)-poly) == 0
    assert discriminant(poly, l) == 81-2735*v**4-2748*v**3-8730*v**2-34236*v
    q = (321+17*v-72*v*v-27*l*(v+1))/(750*v)
    assert factor(a-c*v*D-q) == 0
    assert factor(f.subs(d, c*v)-c*(l+2+2*v-l*v*v)+q*q) == 0
    q1 = q.subs(l, 1)
    assert q1.subs(v, 2) < 0
    for lo, hi, upper in [(1, Q(6, 5), Q(283, 1000)), (Q(6, 5), 2, Q(1, 5))]:
        assert q1.subs(v, lo) <= upper
        assert c*(3+2*hi-hi*hi) > upper*upper
    print("Witness size, both endpoints and discriminant verified.")


if __name__ == "__main__":
    main()
