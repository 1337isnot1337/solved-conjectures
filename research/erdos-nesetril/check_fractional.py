"""Exact scalar checks for FRACTIONAL.md. No external dependencies."""

from fractions import Fraction as F


def vals(s):
    return tuple(map(F, s.split()))


def verify():
    ell = F(1, 321)
    assert 1/(F("1.25")+ell/2) > F(".799")
    assert (1-2*ell)/2 > F(".49")
    bounds = (
        ".49 .865 .92 .24 .0085840402 0 1.10 0",
        ".865 1.03 .599 .545 .0034109793 0 .664 0",
        "1.03 1.14 .599 .545 .002853072 0 .655 0",
        "1.14 1.2 .55 .56 .0025482423 .12 .623 0",
        "1.2 1.25 .55 .56 .0036 .43 .625 .006",
    )
    margins = []
    for row in bounds:
        lo, hi, B, K, gain, xi, bound, g = vals(row)
        for p in (lo, hi):
            assert (B+K*p)**2/(2*p) <= bound
            loss = bound*(F("2.799")-F("1.598")*p)*ell
            margins.append(gain+g*(hi-p)-loss-F(".035")*F(".133")*xi)
    assert min(margins) > 0

    v, delta, E, h, gap, m, cap = vals(".45 .10 .05 .053 .046 .00315 .293")
    f = F("1.25")-ell/2
    j = delta+gap
    assert 3*v-2*gap > 1
    assert delta/(2-gap/v) < h
    assert gap*h+h*h/4 < m
    assert gap+h <= F(".099")
    assert E/v**2 < F(".5")
    assert 2*m/(F(".29")-ell) < F(".022")
    assert 2*(gap+h)<F(".29")<v-gap-F(".022")

    def quota(w):
        return F(".9")*w-F(".7")*w*w

    def used(w):
        return E*(F(".9")-F(".7")*w)+ell**2

    assert F(".9")**2/F("2.8")+ell < cap
    assert 2*gap < F(".2")*F(".708")
    for x in (gap, F(".2")+h):
        assert x*(v-x)>used(F(".8"))
    assert F(".4")-delta>cap
    assert (v-gap-cap)*v > used(0)
    assert v-gap-cap>2*E*F(".7")
    assert (v-gap-cap)*(v-cap)>used(3*cap)
    b, a, q = vals(".315 .347 .90")
    assert a-h>cap
    assert b-h>quota(q)+ell
    assert v-gap-F(".4")>0
    assert v-gap-a>F(".7")*E
    assert v-F(".4")>F(".7")*E
    assert -2*v+gap+F(2,3)+3*E*F(".7")<0
    assert (v-gap-b)*(v-b)>used(3*b)
    for x in (b,a):
        assert (v-gap-x)*(v-q+2*x)>used(q)
    for x in (F(1,3),F(".4")):
        assert (v-x)*(v-1+2*x)>used(1)

    assert max(1-F(".05")+delta+3*gap,1+j)+E < f
    assert 4*j+2*m+E < f
    assert f-2*m-E-2*j>F(".899")
    assert E/F(".899")<F(".056")
    assert 2*gap*h+F(".056")+ell/2<F(".063")
    assert 1+v-F(".063")/v>1/F(".77")
    assert 2*gap*h+(F(".77")/F(".13")+1)*ell/2<F(".016")
    assert 1+v-F(".016")/v>1/F(".71")
    assert F(".5")/F(".19")<F("2.64")
    a=F(".483")
    assert F(".5")-F("4.64")*ell/(2*v)>a
    assert 5+F(".71")*F("2.64")+F(".5")<F("7.38")
    assert F("1.5")-(F("1.32")+1+F("7.38"))*ell/a>1/F(".7")
    assert F("2.5")*ell/a**2<F(".035")
    assert F("1.4")-F(".6")*F(".035")>F("1.35")
    for q in (1,3):
        assert F("1.35")*a*max(1,F(q,2))-F(".1")*q>F(".5")
    assert F(".4")/F("1.35")<F(".297")
    assert F(".5")-ell/2>F(".498")
    assert (v-j-F(".05"))**2>F("1.69")*ell
    assert (F(".498")-j-F(".297"))*(F(".498")-F(".297"))>F("1.69")*ell
    assert (a-2*j)**2>F("1.69")*ell
    assert F(".5")+ell/2+2*F(".297")<1/F(".7")
    assert F(".2")/F("1.35")<F(".149")
    m,e=F(".149")*ell,F("1.8")*ell
    a,s,t=vals(".495 .404 .0155")
    assert F(".5")-3*ell/2>a
    assert 5*m+F(".7")*e+ell/2<=F("2.505")*ell
    assert F("1.5")-3*ell/2-F("2.505")*ell/a>1/F(".676")
    assert gap+h+3*ell<F(".109")
    assert (v-j-F(".05"))**2>2*m+e
    assert (a-F(".109")-F(".35"))*a>2*m+e
    assert (a-s-t)*(a-s)>2*m+e
    assert 2*m/t<F(".060")
    assert F(".060")<F(".676")*F(".35")**2-F(".015")
    assert (a-s-F(".04"))*(a-1+2*s)>2*m+e
    assert s-m/F(".04")>F(".39")
    assert 1/(4*F(".676"))<F(".39")-F(".015")
    for lo,hi,err,source,w in (vals(".046 .08 .035 .415 .91"),
                               vals(".08 .192 .022 .404 .808")):
        for x in (lo,hi):
            available=x*(a-x)-4*m-e
            assert available>0
            assert 3*ell+(1-a+2*x)*m/available<err
        assert 2*F(".676")*w>1
        assert w-source+err<F(".676")*w*w-F(".015")
    assert 1-3*ell-F(".08")>F(".91")
    assert F(".014")/F("1.64")<F(".009")
    assert F(".014")/F(".352")<F(".04")
    assert 4*F(".009")+F("1.5")+2*F(".009")+F(".014")<F("1.57")
    assert a-2*F(".009")>F(".47")
    assert F(".47")**2>F("1.57")*ell
    assert F(".47")*4>F("1.57")
    print("Fractional scalar checks passed. Smallest flag margin:", min(margins))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without optimization so assertions are active.")
    verify()
