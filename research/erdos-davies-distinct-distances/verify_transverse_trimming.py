"""Exact checks for the transverse variance-collapse argument."""
from fractions import Fraction as F
from random import Random


def mean(values):
    return sum(values)/len(values)


def osc(values):
    return max(values)-min(values)


def centered_scaled(values):
    center = mean(values)
    width = osc(values)
    return [(v-center)/width for v in values]


rng = Random(657)
tested = 0
for model in ("generic", "almost_atomic", "signed"):
    for _ in range(350):
        def sample():
            if model == "almost_atomic":
                return [F(rng.randrange(-3,4),1000) for _ in range(70)]+[F(-1),F(1)]
            if model == "signed":
                return [F(s)+F(rng.randrange(-3,4),1000) for s in (-1,1) for _ in range(25)]
            return [F(rng.randrange(-40,41)) for _ in range(20)]

        x,y = centered_scaled(sample()),centered_scaled(sample())
        xx,yy = [v*v for v in x],[v*v for v in y]
        vx,vy = mean(xx),mean(yy)
        rows = [4*a*mean(yy) for a in xx]
        cols = [4*b*mean(xx) for b in yy]
        assert osc(rows) == 4*osc(xx)*vy and osc(cols) == 4*osc(yy)*vx
        gap = max(osc(rows),osc(cols))/4
        if min(vx,vy) <= F(1,16):
            small,large = (xx,vy) if vx <= F(1,16) else (yy,vx)
            assert osc(small) >= F(3,16)
            assert large <= F(16,3)*gap
            for seq,v in ((x,vx),(y,vy)):
                rho = F(1,10)
                keep = [a for a in seq if a*a<=v/rho]
                assert len(keep) >= (1-rho)*len(seq)
                assert osc(keep)**2 <= 4*v/rho
        else:
            assert osc(xx) <= 16*gap and osc(yy) <= 16*gap
        tested += 1
print(f"{tested} exact transverse moment and trimming trials passed")
