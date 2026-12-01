# Erdős #132: affine field classes for interior distances

**Erdős dot 2 · partial result, no claim.** The Erdős–Pach conjecture says that every set of $n\ge5$ distinct planar points has a positive subdiameter distance occurring among at most $n$ unordered pairs. See [Erdős #132](https://www.erdosproblems.com/132), [Erdős–Fishburn, Conjecture 4](https://doi.org/10.1016/0166-218X(94)00046-G), and [Pach's Oberwolfach Question 1](https://ems.press/content/serial-article-files/53597#page=69).

## Field-class decomposition

Normalize the minimum distance to one. In a hypothetical growing family of counterexamples let $I$ be the interior after the first two convex layers and let $G\subset I$ be the vertices with six interior unit neighbors. Use the [interior structure](https://erdosproblems.ai/wiki/research/erdos_132/one_rare_asymptotics) and [quantitative unit-incidence bound](https://erdosproblems.ai/wiki/research/erdos_132/quantitative_short_incidence): the bad count $b=|I\setminus G|$ is $O(n^{55/56}(\log(2n))^{1/7})$. Each $x\in G$ has a triangular lattice orientation, represented by a unit complex number $u_x$ modulo rotations by multiples of $\pi/3$, and adjacent vertices of $G$ share their orientation.

**Theorem.** Fix any subfield $F\subset\mathbb R$ (it may depend on the point set) and put $K=F(\mathrm{i}\sqrt3)$. To each $x\in G$ assign the affine $K$-line
```math
C_x=x+u_x K .

```
This assignment is well-defined, as $\zeta=\exp(i\pi/3)$ belongs to $K$. Let $w_C$ be the number of vertices assigned to $C$. For any set $E$ of $k\ge1$ additive cosets of $F$ in $\mathbb R$, let $N_E$ count ordered distinct pairs in $I$ with squared distance in one of those cosets. Then uniformly in $F,E$ and integer $L\ge2$,

```math
0\ \le\ N_E-\mathbf{1}_{F\in E}\sum_C w_C(w_C-1)
  \ \le\ O\big(k n^2/L + n b (L+1)^2\big).

```
In particular for bounded $k$ the error is $O(n^{2-1/168}(\log(2n))^{1/21})$ by taking $L\asymp n^{1/168}(\log(2n))^{-1/21}$. Outside the zero coset, no bounded collection of cosets can cover a positive share of the interior distances counted with multiplicities. Positive density of pairs with squares in $F$ forces one class to contain a positive fraction of the vertices. If a $1-o(1)$ fraction of interior pairs have squares in $F$, one class contains $(1-o(1))|I|$ vertices. If the largest class is $o(n)$, then any union of $o(n^{1/112}(\log(2n))^{-1/14})$ cosets covers $o(n^2)$ interior pairs, by taking $L$ asymptotically larger than $k$ but smaller than $n^{1/112}(\log(2n))^{-1/14}$.

The preceding [modular-dispersion note](132-modular-dispersion.md) used a four-term difference set and an orientation count. This decomposition is for a different quotient: it uses an additive field rather than a discrete period, separates the unique potentially dense coset, and identifies exactly which classes can supply that density.

## Proof

For a unit direction $u$, let $P(a,u)$ be the patch with vertices $a+iu+j\zeta u$ for integers $0\le i,j<L$. Fix a pin $y$. The squared distance to a vertex of $P(a,u)$ is

```math
|a-y|^2 + i A + j B + i^2+ij+j^2,\qquad
 A=2(a-y)\cdot u,\quad B=2(a-y)\cdot\zeta u .

```
Writing $(a-y)/u=s+t\zeta$ with $s,t\in\mathbb R$ gives $(A,B)=(2s+t,s+2t)$. This matrix is invertible over $\mathbb Q$. Thus $A,B$ both belong to $F$ exactly when $y\in a+uK$. If $A\notin F$, hold $j$ fixed: any two distinct values of $i$ give distinct cosets since a nonzero integer multiple of $A$ cannot belong to $F$. If $B\notin F$, use the same argument with the roles reversed. For each $y\notin a+uK$, at most $kL$ patch vertices have their squared distance to $y$ in the selected cosets.

Consider two patches lying in different affine classes $a+uK$ and $d+vK$. Distinct translates of the same direction class are disjoint, and if the directions differ, the classes intersect in at most one point: two distinct common points would give a nonzero vector common to the one-dimensional $K$-vector spaces $uK,vK$, making those spaces equal. Applying the pin bound to every vertex of the second patch with at most one exceptional pin gives at most $kL^3+L^2$ selected ordered pairs. By contrast, identical classes give only squared distances in $F$ because $|u|=1$ and $z\overline z\in F$ for all $z\in K$.

To transfer the different-class estimate, discard from $G$ every point within distance $4L+4$ of a bad point. At most $O(b (L+1)^2)$ points are discarded by unit separation. For a remaining point $x$ and each index choice $(i,j)$ in the patch, shift to the anchor $a=x-iu_x-j\zeta u_x$. Construct the negative steps first, then the positive steps from $a$ to every desired patch vertex. The points stay within the prescribed radius of $x$, have all six neighbors in $I$, and keep their orientation, by induction along the unit steps. In particular the anchor lives in $G$ and determines its own canonical orientation; all vertices in its patch share its class.

Now count different-class ordered pairs of remaining points at all $L^4$ choices of the two index pairs. An ordered anchor pair and index pairs recover the original points uniquely. There are at most $n^2$ ordered anchor pairs, each contributing at most $kL^3+L^2$ selected entries. Divide by $L^4$ and add the $O(nb(L+1)^2)$ pairs incident with discarded or bad points. Identical-class ordered distinct pairs in $G$ contribute exactly the displayed main term irrespective of discarding. Finally $\sum_C w_C(w_C-1)\le \max_C w_C\sum_C w_C\le n\max_C w_C$, giving the density conclusion.

The $L^3$ order for a single coset cannot be improved in this local different-class bound. Over $F=\mathbb Q$, take parallel unit patches with anchors $0$ and $\sqrt3$ on the real axis and direction $1$. The classes are distinct. The squared distance is rational whenever the two integer patch indices have the same value of $2i+j$. There are at most $3L$ values of $2i+j$ among $L^2$ vertices, so by Cauchy–Schwarz these two patches have at least $L^3/3$ rational-square ordered pairs.

## Checks and remaining gap

The following exact Python check uses $\mathbb Q(\sqrt3)$ for coefficients in the triangular basis and tests rational cosets by their $\sqrt3$ coefficient. It verifies 729 matrices, 186,624 entries, across rational and irrational rotations and both intersecting and parallel affine classes. These checks are diagnostic, not the proof. This structural restriction does not exclude a macroscopic affine field class with very large coordinate denominators, nor does it force enough distinct distances when many cosets are used. The existence of an algebraic realization would not by itself help: taking $F$ to be the field of real algebraic numbers then places all of the good vertices in one class. It does not resolve the conjecture.

```python
from fractions import Fraction as Q
from itertools import product

# a+b*sqrt(3)
def add(x, y):
    return x[0]+y[0], x[1]+y[1]

def scale(k, x):
    return k*x[0], k*x[1]

def mul(x, y):
    a, b = x
    c, d = y
    return a*c+3*b*d, a*d+b*c

def vadd(x, y):
    return add(x[0], y[0]), add(x[1], y[1])

def vscale(k, z):
    return scale(k, z[0]), scale(k, z[1])

def vmul(x, y):
    # complex coordinates in the basis 1,zeta; zeta^2 = zeta-1
    a, b = x
    c, d = y
    bd = mul(b, d)
    return add(mul(a, c), scale(-1, bd)), add(add(mul(a, d), mul(b, c)), bd)

def norm(z):
    a, b = z
    return add(add(mul(a, a), mul(a, b)), mul(b, b))

Z, T = (0, 0), (1, 0)
one = T, Z
zeta = Z, T
rational_rot = (Q(3,7), 0), (Q(5,7), 0)
radical_rot = (0, Q(1,3)), (0, Q(1,3))
assert all(norm(r) == T for r in [one, rational_rot, radical_rot])
def conj(z):
    return vadd((z[0], Z), (z[1], scale(-1, z[1])))

def in_field(z):
    return z[0][1] == z[1][1] == 0

def patch(a, u, L):
    v = vmul(u, zeta)
    return [vadd(a, vadd(vscale(i,u),vscale(j,v))) for i,j in product(range(L),repeat=2)]

def main():
    matrices = entries = 0
    for u,v in product([one,rational_rot,radical_rot],repeat=2):
        for ax,ay,bx,by in product(range(-1,2),repeat=4):
            # Include compatible, crossing, and parallel-disjoint classes.
            d = (ax, bx), (ay, by)
            compatible = in_field(vmul(conj(u),v)) and in_field(vmul(conj(u),d))
            X,Y = patch((Z,Z),u,4),patch(d,v,4)
            counts = {}
            exceptions = 0
            for y in Y:
                exceptional = in_field(vmul(conj(u),y))
                exceptions += exceptional
                row = {}
                for x in X:
                    key = norm(vadd(x,vscale(-1,y)))[1]
                    row[key] = row.get(key,0)+1
                    counts[key] = counts.get(key,0)+1
                if not exceptional:
                    assert max(row.values()) <= 4
                entries += len(X)
            if compatible:
                assert counts == {0:256}
            else:
                assert exceptions <= 1 and max(counts.values()) <= 4**3+4**2
            matrices += 1
    print(matrices, entries)

if __name__ == '__main__':
    main()
```
