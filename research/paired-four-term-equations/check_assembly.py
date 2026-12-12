"""Cross-check the auxiliary form via squared differences and test one insertion."""

from pathlib import Path
from runpy import run_path

main = run_path(str(Path(__file__).with_name("check_integers.py")))
assemble, extract, require = (main[k] for k in ("assemble", "extract", "require"))
D, coefficients = main["D"], main["COEFFICIENTS"]


def difference(rows, shift):
    """Subtract a right translate using zero extension."""
    result = []
    for i in range(len(rows)+shift):
        x = rows[i].copy() if i < len(rows) else {}
        if i >= shift:
            for j, c in rows[i-shift].items():
                x[j] = x.get(j, 0)-c
        result.append({j:c for j, c in x.items() if c})
    return result


def compare(b, s, N, M):
    """Build (1) directly using sparse linear forms, including the end terms."""
    n = b*N + s
    x, y, w = (*coefficients[b], 0)[:3]
    C = [[0]*len(M) for _ in M]

    def add(rows, weight):
        if weight:
            for row in rows:
                for j, u in row.items():
                    for k, v in row.items():
                        C[j][k] += weight*u*v

    def add_p(rows, weight):
        scale, r = divmod(weight, 1600000)
        require(r == 0)
        add(rows, 16*x*scale)
        once = difference(rows, 1)
        add(once, 4*y*scale)
        add(difference(once, 1), w*scale)

    Z = [{i:1} for i in range(n-1)]
    add(difference(Z, N), (b-s)*D)
    add(difference(Z, N+1), s*D)
    add_p(Z, -b*D)
    for side in range(2):
        start = n-1 + side*(n-b)
        W = [{start+i:1} for i in range(n-b)]
        add(W, D)
        H = [{start+j:1 for j in range(max(0, i-b+1), min(i+1, n-b))}
             for i in range(n-1)]
        add_p(H, b*D//2)
        for d in range(1, N+1):
            i = (n-d if side else d) - 1
            if b*d < n:
                for j in H[b*d-1]:
                    C[i][j] += 2*D
                    C[j][i] += 2*D
    require(C == M)


def insertion(b, s, N, h, M, cols):
    """Relabel the retained blocks and compare all entries after insertion."""
    larger, more = assemble(b, s, N+h)
    left, right = sum(cols[s:s+h], []), sum(cols[s+h:s+2*h], [])
    mid = sum(more[s+h:s+2*h], [])
    a, c = sum(more[:s+h], []), sum(more[s+2*h:], [])
    A, B = extract(M, left, left), extract(M, left, right)
    require(extract(larger, mid, mid) == A)
    require(extract(larger, a[-len(left):], mid) == B)
    require(extract(larger, mid, c[:len(right)]) == B)
    other = a[:-len(left)] + c[len(right):]
    require(not any(larger[i][j] for i in mid for j in other))
    for i in left:
        for j in right:
            M[i][j] = M[j][i] = 0
    ids = sum(cols, [])
    require(extract(M, ids, ids) == extract(larger, a+c, a+c))


def run():
    count = 0
    for b in range(5, 16):
        h = len(coefficients[b])-1
        for s in range(b):
            for j in range(h):
                N = s + 2*h + 2 + j
                M, cols = assemble(b, s, N)
                compare(b, s, N, M)
                insertion(b, s, N, h, M, cols)
                count += 1
    print(count, "full matrix expansions and insertions passed.")


if __name__ == "__main__":
    run()
