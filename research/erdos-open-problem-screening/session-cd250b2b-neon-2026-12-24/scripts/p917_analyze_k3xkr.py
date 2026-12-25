"""Test whether K_3 x K_5 or K_3 x K_6 can EVER be the dense core of a 6-critical graph
with o(n) auxiliary vertices (even with arbitrary internal edges inside A, B, C
and arbitrary sparse edges between non-adjacent blocks!).

Wait: Look at what our previous test_k3xk5.py showed for edge (A0, B1):
Max distinct colors in (A, B, C) was (3, 3, 2)!!
WAIT A SECOND!
Look carefully at that output from test_k3xk5.py:
  Max distinct colors in (A, B, C): 3 3 2
  Patterns with >=3 colors in A and >=3 in B: 0
Let's check ALL 176 canonical patterns of K_3 x K_5 - (A0, B1)!
In particular, in EVERY 5-coloring of (K_3 x K_5) - (A0, B1),
what is the MINIMUM number of monochromatic blocks (largest color class) in A, B, C?
AND what happens when we also check ALL pairs of blocks, i.e., if G is 6-critical
and contains K_3 x K_5 (or K_3 x K_6) with arbitrary internal edges inside A, B, C?
"""

from p917_test_k3xk5 import categorical_product, find_all_L_for_edge

def analyze(r):
    n, adj, edges = categorical_product(3, r)
    # Edge (A0, B1) = (0, r+1)
    sols = find_all_L_for_edge(n, adj, 0, r + 1, max_solutions=200000)
    print(f"\n=== K_3 x K_{r} (density {(r-1)/(3*r):.5f}): {len(sols)} colorings of H-(A0,B1) ===")
    min_max_A = r
    min_max_B = r
    min_max_C = r
    min_sum_max = 3 * r
    worst = None
    # Also check: how many blocks in A share the SAME color as A_0?
    # And can A_0 have a different color from ALL other A_i?
    # Wait: remember in the blowup, a single block A_i could have MULTIPLE colors!
    # Wait: if a block A_i has heavy colors L(A_i), then picking ANY c_i in L(A_i) gives
    # one of these sols! So let's check MAXIMAL set-colorings L too!
    for s in sols:
        A, B, C = s[0:r], s[r:2*r], s[2*r:3*r]
        mA = max(A.count(c) for c in set(A))
        mB = max(B.count(c) for c in set(B))
        mC = max(C.count(c) for c in set(C))
        if mA < min_max_A: min_max_A = mA
        if mB < min_max_B: min_max_B = mB
        if mC < min_max_C: min_max_C = mC
        if mA + mB + mC < min_sum_max:
            min_sum_max = mA + mB + mC
            worst = (A, B, C)
    print(f"Min largest color class in A: {min_max_A}/{r}, B: {min_max_B}/{r}, C: {min_max_C}/{r}")
    print(f"Min sum of largest color classes: {min_sum_max}/{3*r}, example: {worst}")
    # Check: in EVERY coloring, how many colors are used in EACH of A, B, C?
    dist = {}
    for s in sols:
        A, B, C = s[0:r], s[r:2*r], s[2*r:3*r]
        key = (len(set(A)), len(set(B)), len(set(C)),
               max(A.count(c) for c in set(A)),
               max(B.count(c) for c in set(B)),
               max(C.count(c) for c in set(C)))
        dist[key] = dist.get(key, 0) + 1
    for k in sorted(dist):
        print(f"  (#col A,B,C; maxcls A,B,C) = {k}: {dist[k]} colorings")

if __name__ == "__main__":
    for r in [4, 5, 6]:
        analyze(r)
