"""Exact small-box tests for the two row estimates in ROWS.md."""

from math import lcm


def check(width, height):
    n = width * height
    scale = lcm(*range(1, n + 1))
    patterns = range(1, 1 << n, 2)
    positions = range(n)
    boxes = []
    for p in positions:
        x, y = p % width, p // width
        boxes.append(sum(1 << i for i in positions if i % width <= x and i // width <= y))
    prefixes = [boxes[i % width] << (width * (i // width)) for i in positions]
    bottom = boxes[width - 1]
    top = prefixes[-1]
    shifts = [boxes[n - p - 1] << p for p in positions]

    def minimum(mask, family):
        return min((mask & t).bit_count() * scale // t.bit_count() for t in family)

    def add(a, b):
        ans = 0
        while b:
            bit = b & -b
            j = bit.bit_length() - 1
            ans |= (a << j) & shifts[j]
            b ^= bit
        return ans

    def powers(b):
        out = [1]
        for _ in range(4):
            out.append(add(out[-1], b))
        return out

    rect = {a: minimum(a, boxes) for a in patterns}
    lower = [t for t in patterns if all(not (t >> i & 1) or t & boxes[i] == boxes[i]
                                       for i in positions)]
    tableau = {a: minimum(a, lower) for a in patterns}
    total = positive = sharp_input = gaps = basis = 0
    for b in patterns:
        full = powers(b)
        horizontal = powers(b & bottom)
        for k in (2, 3, 4):
            beta = rect[full[k]]
            for r in range(1, k):
                ell = min(r, k - r)
                t = add(horizontal[k - ell], full[ell])
                jump = add(horizontal[r - ell], full[ell])
                gamma = minimum(t, prefixes)
                if gamma > beta or (height <= ell + 1 and t != full[k]):
                    raise ArithmeticError((width, height, b, k, r, "row condition"))
                for a in patterns:
                    alpha = rect[a]
                    across = add(a, horizontal[r]).bit_count()
                    last = (add(a, jump) & top).bit_count()
                    rhs = alpha ** (k - r) * gamma ** r
                    if (across * scale) ** (k - r) * (last * scale) ** r < (
                            n ** (k - r) * width ** r * rhs):
                        raise ArithmeticError((width, height, a, b, k, r, "product"))
                    if rect[add(a, full[r])] ** k < rhs:
                        raise ArithmeticError((width, height, a, b, k, r, "rectangle"))
                    total += 1
                    positive += gamma > 0
                    sharp_input += gamma == beta
                    gaps += gamma == beta and beta > alpha > tableau[a]
                    basis += gamma == beta == scale and beta > alpha > tableau[a]
    print(f"{width} by {height}, {total} tests, {positive} positive row minima, "
          f"{sharp_input} matching rectangular minima, {gaps} strict input gaps "
          f"among the matches ({basis} with full coverage)")


if __name__ == "__main__":
    for dims in ((3, 2), (2, 3), (3, 3)):
        check(*dims)
