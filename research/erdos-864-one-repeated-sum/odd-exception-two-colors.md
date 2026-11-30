# Two Sidon colors for an odd exceptional sum

**Partial result for [Erdős #864](https://www.erdosproblems.com/864)** (the [original statement](https://hrj.episciences.org/125/pdf) appears on pp. 39–40). This gives an exact two-set reformulation for any odd exception, including unpaired marks. It also rules out the centered parity lift with two independently trimmed and translated Ruzsa bases. It does not settle the odd-exception sector or the whole conjecture.

## Exact reformulation

For a finite set $A$ of integers and a specified odd integer $s$, write its even and odd parts uniquely as
~~~math
 A=2E\ \cup\ (s-2F).
~~~
Let $C=E\cap F$ and let $D(X)$ denote the set of positive differences in $X$. Then all unordered pair sums in $A$ (diagonals allowed) are unique except possibly $s$ if and only if
~~~math
 E,F\text{ are Sidon},\qquad D(E)\cap D(F)=D(C),
 \qquad s\notin E+E+F+F .
~~~
The number of unordered representations of $s$ is exactly $|C|$.

Indeed even output sums come either from two even inputs or two odd inputs. Uniqueness within each type is precisely the Sidon property of its normalized color, and a collision between types is precisely a representation of $s$ in $E+E+F+F$. Odd output sums are $s+2(e-f)$, with precisely one input of each color. A collision $e_1-f_1=e_2-f_2$ between distinct pairs, after labeling so $e_1>e_2$, yields the common positive difference $e_1-e_2=f_1-f_2$. Since each color is Sidon, the positive difference has a unique ordered pair in each color. The mixed collision is at $s$ exactly when those ordered pairs are the same, which is exactly membership in $D(C)$.

There is a useful additional identity: the cross-sum set $P=E+F$ has size
~~~math
 |P|=|E||F|-\binom{|C|}{2}.
~~~
Indeed $e_1+f_1=e_2+f_2$ similarly gives a common positive difference in the two colors, with the second pair reversed. The two representations must swap distinct elements of $C$, and those are the only possible nontrivial multiplicities. Thus the forbidden fourfold target is $P\cap(s-P)=\varnothing$ for a cross-sum set of exactly known cardinality, not just some arbitrary sum-free choice. For $A\subseteq[0,2m-1]$ and $s=2m-1$, both colors are in $[0,m-1]$. In this centered case the disjointness forces $|P|\le m$, since the union of $P$ and $s-P$ lies in $[0,2m-1]$. This capacity alone does not imply the conjecture.

## Independent Ruzsa colors

Let $m=p(p-1)$ for prime $p$, and use the same base $a(x)$ as in the [exact integer-carry result](ruzsa-fourfold-lifts.md). Let $E_0,F_0$ each be formed as least residues modulo $m$ of this base after multiplication by the **same** unit $\lambda$ and translation by possibly different $\nu_E,\nu_F$. Let $E\subseteq E_0$, $F\subseteq F_0$, with $d_E=|E_0\setminus E|$, $d_F=|F_0\setminus F|$. Ordered quadruples with the first two entries in $E$ and the last two in $F$, of exact sum $2m-1$, number at least
~~~math
 \frac23p^2-\frac32p(d_E+d_F)-o(p^2)
~~~
uniformly in these parameters.

To verify the transfer of the previous carry estimate, the original CRT target for the four untransformed parameters is now $\lambda^{-1}(2m-1-2\nu_E-2\nu_F)$. Fix any one field coordinate in any one of the four positions. The three other field coordinates obey the same cubic equation as before, with at most four singular rows in that position. For any two of the three free coordinates, their two least-residue marks in their designated colors again have uniform two-torus row distribution: the different translations contribute only constant Fourier phase factors. The common unit preserves the simple pole in the additive phase. The remaining normalized mark is then prescribed modulo one by the exact integer sum target and the other three marks, regardless of its color. Consequently each smooth row has count $`pF_3((2m-1-a_*)/m)+o(p)`$ uniformly, where $`a_*`$ is the fixed mark of its specified color and $F_3$ is the density of the sum of three independent unit uniforms. Averaging over either color gives $(2/3+o(1))p^2$ for the full two-color count. Since $F_3\le3/4$, each deletion in one color affects only its two positions and costs at most $(3/2+o(1))p$ outside the exceptional rows; the exceptional cost is $O(p)$ altogether.

It follows that the exact forbidden target occurs if $|E|+|F|>(14/9+\varepsilon)(p-1)$ with any fixed $\varepsilon>0$. For $N=2m$ the proposed Erdős–Freud upper constant would require total size asymptotic to at least $`2\sqrt{2/3}\,p`$, strictly higher. Even without requiring a large reflected core, this eliminates these independently trimmed and translated bases as counterexamples with this prescribed odd exception. Independent **multipliers** are not included: the product condition for the row need not give the same plane cubic in that case.

## Checks

This finite regression verifies the reformulation and the cross-sum size for all subsets at small $N$ and every odd candidate sum, including cases where the candidate is not repeated. It does not test the asymptotic curve estimate.

~~~python
from collections import Counter
from itertools import combinations, combinations_with_replacement


def positive_differences(A):
    return {abs(a-b) for a, b in combinations(A, 2)}


def sidon(A):
    sums = [a+b for a, b in combinations_with_replacement(A, 2)]
    return len(sums) == len(set(sums))


cases = 0
for N in range(2, 12):
    for mask in range(1 << N):
        A = {i for i in range(N) if mask & (1 << i)}
        R = Counter(a+b for a, b in combinations_with_replacement(A, 2))
        for s in range(1, 2*N-2, 2):
            E = {a//2 for a in A if a % 2 == 0}
            F = {(s-a)//2 for a in A if a % 2 == 1}
            C = E & F
            V = {e+f for e in E for f in F}
            predicted = (
                sidon(E) and sidon(F)
                and positive_differences(E) & positive_differences(F)
                == positive_differences(C)
                and not any(s-u in V for u in V)
            )
            assert predicted == all(v <= 1 or k == s for k, v in R.items())
            assert R[s] == len(C)
            if predicted:
                c = len(C)
                assert len(V) == len(E)*len(F) - c*(c-1)//2
            cases += 1
print(cases)
~~~
