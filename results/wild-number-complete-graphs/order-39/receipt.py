"""Check a sum of inequalities and rational squared norms."""

from collections import deque
from fractions import Fraction as F
from math import comb

from frame import Form, table, terms
from model import build


class Weights:
    def __init__(self, receipt):
        self.scale = receipt["scale"]
        self.equal = deque(receipt["eq"])
        self.positive = deque(receipt["ge"])
        self.squares = deque(receipt["sq"])
        assert self.scale > 0 and min(self.positive) >= 0
        self.result = Form()

    def add(self, v, weight):
        if not weight:
            return
        for k, u in v.items():
            if u:
                self.result[k] = self.result.get(k, 0) + u * weight

    def eq(self, *forms):
        for v in forms:
            self.add(v, self.equal.popleft() * self.scale)

    def ge(self, *forms):
        for v in forms:
            self.add(v, self.positive.popleft() * self.scale)

    def mat(self, h, r, name, keys, at):
        self.psd((h, r, name), table(keys, at), None)

    def psd(self, tag, grid, unused):
        # Multiply the entire inequality by scale squared.
        name, rows = self.squares.popleft()
        assert name == str(tag)
        assert all(len(r) == len(grid) for r in rows)
        for i in range(len(grid)):
            for j in range(i + 1):
                x = sum(r[i] * r[j] for r in rows)
                self.add(grid[j][i], x * (2 if i != j else 1))


def unpack(h, i):
    return [(-1, 1)] if i[1] == "U" else terms((39 - h) // 3, i)


def expand(result, scale):
    final = Form()
    for k, v in result.items():
        if not v:
            continue
        price = F(v, scale**2)
        if k[0] == "mean":
            _, h, i = k
            for j, w in unpack(h, i):
                u = ("mean", h, i[0], j)
                final[u] = final.get(u, 0) + price * w
        elif k[0] == "raw":
            _, h, i, j, l = k
            for a, w in unpack(h, i):
                for b, y in unpack(h, j):
                    u = ("raw", h, i[0], j[0], l, a, b)
                    final[u] = final.get(u, 0) + price * w * y
        else:
            final[k] = price
    return final


def evaluate(certificate, degrees):
    model = Weights(certificate)
    target = build(model, degrees)
    model.add(target, -(model.scale**2))
    assert not (model.equal or model.positive or model.squares)
    poly = expand(model.result, model.scale)
    residual = sum(abs(v) for k, v in poly.items() if k[0] == "variable")
    c = poly.pop(("delta",), F(0))
    r = poly.pop(("rho",), F(0))
    fixed = {k: v for k, v in poly.items() if k[0] != "variable" and v}
    for h in range(6, 37, 3):
        t = (39 - h) // 3
        for a in range(3, min(h // 2, 9) + 1, 3):
            assert (
                sum(
                    F(39 * comb(t, j) * comb(19, (a + 3 * j) // 2), comb(39, a + 3 * j))
                    for j in range(t + 1)
                )
                <= 1
            )
    fixed[("one",)] = fixed.get(("one",), 0) + 39 * residual
    return residual, c, r, fixed
