"""Exact interval checks for the central bound with denominator five."""


S = 17 * 2**17
START = 36 * (S // 17)


def up(n, d):
    return -(-n // d)


def phi(t, y):
    j = up(t, y)
    return up(2 * j * y - t, j * (j + 1))


def exclude(x, X, a, A):
    # Closed box in (target, least member). Positions are in units of 1/S.
    r = (8 * S - X) // 20
    if 3 * (a + r) >= X:
        return True
    u, U = x - 2 * S, X - 2 * S
    holes = []

    def fresh(y):
        if y <= a:
            return 0
        tail = min(y - a, phi(u, y))
        four = min(tail, max(up(y, 2), y - (4 * r - 3 * S + x)))
        z = max(phi(x, y), up(tail, 5), up(four, 4))
        for j in range(3, 9):
            z = min(z, up(max(X - j * a, j * y - x), j))
        return min(y - a, z)

    def mass(y):
        h = fresh(y)
        for l, v, w in holes:
            if y <= l:
                break
            h = min(h, w + max(0, y - v))
            if y > v:
                h = min(h, w + up(max(X - a - 3 * v, 3 * y - x + A), 3))
        return h

    def bad(b, B):
        # A member with limit in [b,B] would contradict a window bound.
        y = S - b
        w = mass(y)
        if B + 2 * w <= 2 * r:
            return True
        margin = min(3 * r - B, (17 * x - 36 * S) // 20)
        if 2 * w + mass(min(y, U)) <= margin:
            return True
        if B + w + max(0, y - u - b) + mass(min(y - b, U)) <= 2 * r:
            return True
        if y > u + b:
            return False
        room = min(b, u + b - y)
        j = room // A
        for h in (j, j + 1):
            loss = max(0, h * A - room)
            if B + mass(y - h * a) + mass(min(y, U)) + loss <= 2 * r:
                return True
        # One full lower layer and one possibly shortened one.
        loss = max(0, 2 * y - u - b)
        return B + mass(y - b) + loss + mass(min(y - b, U - S + B)) <= 2 * r

    def multiple():
        return a > 0 and any(bad(k * a, k * A) for k in range(1, min(32, S // A) + 1))

    if multiple():
        return True
    if X - x > S // 64 or A - a > S // 64:
        return False

    # Close a proved gap under inverse dilations and shifts by the minimum.
    def add(l, h):
        if h <= l:
            return False
        if h - l >= A:
            return True
        intervals = [(p, q) for p, q, _ in holes]
        for j in range(1, 9):
            intervals.append((up(l, j), h // j))
            intervals.append((l - j * a, h - j * A))
        holes.clear()
        for p, q in sorted(intervals):
            if p <= 0 or q <= p:
                continue
            if holes and p <= holes[-1][1]:
                p, end, _ = holes.pop()
                q = max(q, end)
            if q - p >= A or (a and up(p, a) * A <= q):
                return True
            holes.append((p, q, mass(p)))
        return multiple() or mass(S) <= r

    if add(S - a, 3 * r):
        return True
    l = h = max(S // 3, (3 * S - x) // 2)
    for divisor in (64, 256, 1024, 4096, 512, 2048, 8192):
        width = S // divisor
        for _ in range(36):
            if l > width and bad(l - width, l):
                l -= width
            elif h + width <= S and bad(h, h + width):
                h += width
            else:
                break
        if add(l, h):
            return True
    return False


def cover(x, X, a, A):
    if exclude(x, X, a, A):
        return 1
    if max(X - x, A - a) < S // 32768:
        raise ArithmeticError([v / S for v in (x, X, a, A)])
    if X - x > A - a:
        m = (X + x) // 2
        return cover(x, m, a, A) + cover(m, X, a, A)
    m = (a + A) // 2
    return cover(x, X, a, m) + cover(x, X, m, A)


if __name__ == '__main__':
    print(cover(START, 3 * S, 0, S))
