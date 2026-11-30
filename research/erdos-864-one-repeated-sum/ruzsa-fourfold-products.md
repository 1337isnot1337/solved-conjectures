# Fourfold coverage for dense subsets of the Ruzsa Sidon set

**Partial result for [Erdős #864](https://www.erdosproblems.com/864), not a resolution.** This extends the [Bose parity-coset obstruction](bose-two-cosets.md) to the classical Ruzsa set, with an estimate on the number of ordered representations. It concerns modular fourfold sums, not the integer signed sums in [Ruzsa reflections](ruzsa-reflections.md).

Let $p$ be an odd prime and $m=p(p-1)$. Use the CRT coordinates $\mathbb F_p\times\mathbb Z/(p-1)\mathbb Z$ for $\mathbb Z/m\mathbb Z$. Fix a primitive root $g$, and let $a(x)$ have coordinates $(x,\log_g x)$ for $x\in\mathbb F_p^\times$. This is [Ruzsa's modular Sidon set](https://doi.org/10.4064/aa-77-4-353-359); a pair sum determines the sum and product of its two field parameters, hence the unordered pair. For $V\subseteq\mathbb F_p^\times$ write $S=a(V)$ and $r=|V|$.

**Theorem.** Uniformly in the target $b$ modulo $m$, the number of ordered quadruples in $S^4$ summing to $b$ is at least
~~~math
 3r^2-2(p-1)r-O(p^{7/4})
~~~
with an absolute implied constant. In particular, if $4S$ omits even one target, $r\le 2(p-1)/3+O(p^{3/4})$.

## Pair-completion estimate

Put $s=b\bmod p$ and $t=g^b\ne0$. The four parameters must add to $s$ and have product $t$. For fixed nonzero $x,y$ the last two parameters are the roots of
~~~math
 Z^2-(s-x-y)Z+t/(xy)=0.
~~~
The product is nonzero, so every root used is nonzero. There are exactly $1+\chi(P_x(y))$ ordered completions, including the double-root case, where $\chi$ is the quadratic character with $\chi(0)=0$ and
~~~math
 P_x(Y)=x^2Y^2(s-x-Y)^2-4txY
       =xY\bigl(xY(s-x-Y)^2-4t\bigr).
~~~
Here the discriminant was multiplied by the nonzero square $(xy)^2$.

Let $L$ be the real matrix $L_{xy}=\chi(P_x(y))$, indexed by nonzero field parameters. For each row $x$, the cubic $xY(s-x-Y)^2-4t$ has nonzero constant term, so it has a nonzero root $\alpha$ of odd multiplicity over the algebraic closure. Any row $z$ whose quartic vanishes at $\alpha$ satisfies
~~~math
 z\alpha(s-z-\alpha)^2=4t.
~~~
As a polynomial in $z$ this has degree three and nonzero leading coefficient. There are at most three such rows, counting the row $x$ itself. For every other row $z$, the product $P_xP_z$ has an odd-multiplicity root at $\alpha$. By the [Weil bound for multiplicative character sums](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf) the corresponding inner product is $O(\sqrt p)$: the polynomial has degree eight and is not a constant times a square. The summand at zero vanishes, so using only nonzero field parameters makes no difference. The at most three exceptional inner products cost at most $p-1$ each.

The absolute row sums of $LL^{\mathsf T}$ are therefore $O(p^{3/2})$. The matrix is real symmetric, so its spectral norm is at most its maximum absolute row sum. It follows that $`\|L\|_{2\to2}=O(p^{3/4})`$. For any $U,W\subseteq\mathbb F_p^\times$, the count of ordered quadruples whose first two parameters lie in $U,W$, with the other two unrestricted, differs from $|U||W|$ by at most
~~~math
 \|L\|_{2\to2}\sqrt{|U||W|}=O(p^{7/4}).
~~~
Permutation symmetry gives this estimate for all distinct ordered positions.

## Counting four selected coordinates

Let $\mathcal Q$ be the set of all ordered quadruples of target $b$ in the full Ruzsa set, and let $j(q)$ count positions of $q$ in $S$. The pair estimate, taking $U=W=V$ or taking one of the two sets to be the full parameter set, gives
~~~math
 \sum_{q\in\mathcal Q} j(q)(j(q)-1)=12r^2+O(p^{7/4}),
 \qquad
 \sum_{q\in\mathcal Q}j(q)=4r(p-1)+O(p^{7/4}).
~~~
For $j=0,1,2,3,4$, one has $`j(j-1)-2j\le 4\,1_{\{j=4\}}`$. This proves the lower bound. In the omitted-target case either $r\le2(p-1)/3$ already, or $r\gg p$ and division by $r$ proves the claimed threshold.

The parity construction $2S\cup(b-2S)$ in $\mathbb Z/(2m)\mathbb Z$ requires $b$ odd and $b\bmod m\notin4S$ to avoid a second repeated sum **modulo** $2m$. Its required density for a disproof via this modular criterion is $r/\sqrt m>\sqrt{2/3}$ by a fixed margin. The theorem excludes this route for Ruzsa subsets, and also for their affine images under units. It does not imply that each modular collision survives as an equality in an arbitrary ordinary integer lift. A route using wraparound to separate such collisions is not ruled out, nor is a route using another Sidon family.

## Exact check

This checks the pair-completion formula at all targets and parameter pairs for several small primes, and checks the positional moment identities against direct fourfold counts for every subset at the smaller primes. It is a finite algebra regression, not evidence of the asymptotic Weil estimate.

~~~python
from itertools import product

pair_checks = subset_checks = 0
for p in (3, 5, 7, 11, 13, 17):
    F = tuple(range(1, p))
    chi = {0: 0, **dict.fromkeys(F, -1)}
    chi.update({x * x % p: 1 for x in F})
    for s, t in product(range(p), F):
        full = []
        pairs = {}
        for x, y in product(F, repeat=2):
            tail = [(z, (s - x - y - z) % p) for z in F]
            tail = [(z, w) for z, w in tail if x * y * z * w % p == t]
            P = x*x*y*y*(s - x - y)**2 - 4*t*x*y
            assert len(tail) == 1 + chi[P % p]
            pairs[x, y] = len(tail)
            full.extend((x, y, z, w) for z, w in tail)
            pair_checks += 1
        if p <= 7:
            for mask in range(1 << len(F)):
                V = {x for x in F if mask & (1 << (x - 1))}
                js = [sum(x in V for x in q) for q in full]
                assert sum(js) == 4 * sum(pairs[x, y] for x in V for y in F)
                assert sum(j*(j-1) for j in js) == 12 * sum(
                    pairs[x, y] for x, y in product(V, repeat=2)
                )
                assert sum(j*(j-1)-2*j for j in js) <= 4 * js.count(4)
                subset_checks += 1
print(pair_checks, subset_checks)
~~~
