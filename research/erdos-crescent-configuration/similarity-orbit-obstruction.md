# The similarity-orbit construction cannot give planar crescents

Partial result for [Erdős #217](https://www.erdosproblems.com/217), tracked in [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). The logarithmic spiral is a natural construction to test: it is an orbit of a planar similarity and is useful for [the general-position angle problem](https://doi.org/10.1016/j.disc.2022.113283). The [three-dimensional helix construction](https://arxiv.org/abs/2610.38368) gives crescents for every size using an isometry in space. Neither argument answers the planar conjecture. The exact triangular histogram, rather than just the size of the palette, gives the following obstruction.

**Proposition.** No set of $n\ge5$ consecutive points of a single planar similarity orbit is a planar crescent. In fact, if the similarity ratio is not one, its orbit segment on $n\ge5$ distinct points cannot have the exact distance multiplicities $1,2,\ldots,n-1$ even without the general-position restrictions.

## 1. The full histogram forces nested geometric rows

Write the points as $p_i=F^i(p_0)$ for $0\le i\lt n$. If the similarity ratio is not one, reverse the finite list and replace $F$ by its inverse if necessary, so that the length ratio $a$ is greater than one. Write $L_k=|p_k-p_0|$. The row of edges with index gap $k$ uses exactly the distinct lengths
~~~math
 S_k=\{L_k,aL_k,\ldots,a^{n-k-1}L_k\},\qquad 1\le k\le n-1.
~~~
If the stipulated histogram holds, the incidence matrix of rows against length classes is a zero-one matrix with row sizes $n-1,n-2,\ldots,1$ and column sizes the same, ordered by decreasing multiplicity. The first column has a one in every row. The last row can therefore use only that column. Delete the first column and the last row, and repeat. Induction gives a unique triangular matrix: the row of gap $k$ consists precisely of the $n-k$ most frequent lengths, and $`S_{k+1}\subset S_k`$.

In particular the row minima are $`L_k=L_1a^{j_k}`$, where $j_1=0$ and $`j_{k+1}-j_k\in\{0,1\}`$. Indeed $S_k$ is consecutive in the common exponent grid, and the next row is shorter by exactly one. Put $t=a^2>1$.

## 2. Direct similarities fail by gap four

A nonisometric direct similarity has a unique fixed point. Translate it to zero and use complex coordinates, so $F(z)=\lambda z$, with $`|\lambda|^2=t`$. Divide lengths by $L_1$. The squared ratio at gap $k$ is $`|1+\lambda+\cdots+\lambda^{k-1}|^2=t^{j_k}`$. Put $x=\Re\lambda$.

At gap two, the value $1+t+2x$ is either $1$ or $t$. Accordingly $x=-t/2$ with $j_2=0$, or $x=-1/2$ with $j_2=1$. At gap three the squared ratio expands to
~~~math
 1-t+t^2+2(1+t)x+4x^2=(t-1)^2
~~~
in both cases. If $j_2=0$, the required value at gap three is either $1$ or $t$, permitting $t=2$ with $j_3=0$ or $`t=(3+\sqrt5)/2`$ with $j_3=1$. If $j_2=1$, the required value is $t$ or $t^2$; since $t>1$, only $`t=(3+\sqrt5)/2`$ with $j_3=1$ survives.

At gap four factor $`1+\lambda+\lambda^2+\lambda^3=(1+\lambda)(1+\lambda^2)`$. Its squared modulus is
~~~math
 t^{j_2}(1+t^2+4x^2-2t).
~~~
For $t=2$ and $j_2=0$ this gives $5$, not $1$ or $2$. For the other possible value of $t$, use $t^2=3t-1$. If $j_2=0$, the squared modulus is $4t-1$. If $j_2=1$, it is $t(t+1)=4t-1$ as well. In either case it exceeds $t^2$ and so is neither $t$ nor $t^2$, the only permitted values at gap four. Contradiction.

## 3. Reversing similarities and isometries

For nonisometric reversing $F$, center at its fixed point. Its linear part is $a$ times an orthogonal reflection, so $F^2=tI$ and $F^4=t^2I$. Therefore $L_4/L_2=t+1$. But the row nesting permits $`L_4/L_2=a^{j_4-j_2}\le a^2=t`$. This again contradicts the histogram.

It remains to consider isometries, where the length sequence in a gap row need not be injective. A direct planar isometry is a translation or a rotation, whose orbit lies on one line or one circle. A reversing one squares to a translation, including the identity. In an orbit segment of five **distinct** points the even iterates $p_0,p_2,p_4$ are distinct and collinear. These violate general position.

## Scope and next route

This excludes a plausible construction template in every size at once, including reversing similarity steps. It does not exclude subsets taken at nonconsecutive times, varying similarity steps, or general point sets. A useful next target is an inverse for the triangular distance histogram that forces approximate or exact nesting of gap rows under some ordering. The Ferrers argument here applies only when each row starts with no repeated label, not to arbitrary orderings; general position alone does not supply that hypothesis.

An independent symbolic sanity check took the polynomial gcd for each of the eight allowed exponent itineraries through gap four. None has a real common root greater than one; the proof above does not require the computation.
