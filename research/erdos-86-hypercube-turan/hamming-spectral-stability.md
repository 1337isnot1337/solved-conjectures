# Spectral stability of pair rules in Hamming neighborhoods

Use the [extended Hamming formulation](hamming-center-templates.md) with $n=2^m$ and code $\mathcal C$. Give each pair $(i,j)$ of distinct labels a Boolean rule $f_{ij}$ on the entire code. Normalize the density of this model by $n^2|\mathcal C|$, so that it is exactly the density among all cube edges when no edges incident to the codewords are included.

Fix a space $V$ of linear measurements on $\mathcal C$, of dimension at most $h$. For a character $\chi$ of the code, let $d_{ij}(\chi)$ be the least number of coordinates outside $`\{i,j\}`$ in a parity representing $\chi$ modulo the characters from $V$. Set

```math
\Delta=\frac1{n^2}\sum_{i\ne j}\sum_\chi \widehat f_{ij}(\chi)^2\frac{d_{ij}(\chi)}n.
```

**For every fixed $h,\epsilon>0$ there are positive constants $c_1,c_2$ such that, in sufficiently large dimensions, density at least $1/2+\epsilon$ and $\Delta\le c_1$ force at least $c_2 n^3|\mathcal C|$ full squares.** Consequently, square-free models with $\Delta=o(1)$ have limiting upper density at most one half. The same bound holds if an $o(1)$ fraction of all cube edges can be deleted to make the model square-free, since each edge lies in at most $n-1$ squares.

For instance, the result applies when each pair has an arbitrary rule reading its own set of $o(n)$ bits and any bounded number of linear measurements shared across pairs. The queried sets can be different for every pair and can grow with $n$. Every character of such a rule has a representative modulo $V$ supported on its queried bits. The Fourier hypothesis also allows many bits to be used jointly when most of the spectral mass is close to those shared measurements.

## Correcting one bit while staying in a measurement class

Extend a basis of $V$ to the ambient coordinate space and color each label by its vector of evaluations. There are at most $2^h$ colors. For each label $r$, look for ordered triples $(a,b,d)$ of distinct other labels in its own color such that $r+a+b+d=0$. The vector

```math
\delta_r=e_r+e_a+e_b+e_d
```

lies in $\mathcal C$ and annihilates $V$. For a fixed small $\mu>0$, call the label usable if at least $\mu n^2$ triples are available. The fraction of unusable labels is at most $2^h(\mu+3/n)^{1/3}$. To see this, let $B$ be the unusable labels of one color. The number of solutions of $r+a+b+d=0$ in $B^4$ is at least $|B|^4/n$ by Cauchy–Schwarz applied to the representation counts of pair sums. For each $r\in B$, there are fewer than $\mu n^2$ nondegenerate solutions, and at most $3n$ degenerate ones. Comparing the bounds proves the assertion.

For each usable $r$, independently choose a uniform ordered triple from its available triples and use the resulting $\delta_r$. Any specified label other than $r$ appears in that correction with probability at most $3/(\mu n)$, since specifying that label in one of the three positions leaves at most $n$ choices. In particular the corrections at the four labels of a uniform additive rectangle avoid the other three rectangle labels with probability $1-O(1/(\mu n))$ whenever the labels are usable.

## A common two-bit table on a rectangle

Choose a uniform center $c$. For each usable pair $(i,j)$ whose corrections do not meet the other label of the pair, form the Boolean table

```math
T^c_{ij}(s,t)=f_{ij}\bigl(c+(c_i+s)\delta_i+(c_j+t)\delta_j\bigr).
```

The two arguments of this table specify the pair's bits after correction. Treat all omitted pairs as zero tables. For a retained pair, averaging the four table entries over $c$ gives exactly $\mathbb E_c f_{ij}(c)$. Indeed, for fixed $c$ the average of the entries is the average over its coset of $\langle\delta_i,\delta_j\rangle$, so averaging over $c$ gives the uniform codeword mean.

Choose $\mu$ small enough in terms of $h,\epsilon$ that pairs with unusable labels cost at most $\epsilon/8$ in density for large $n$. The expected additional cost from corrections meeting the other pair label is $O(1/(\mu n))$. It follows that with probability bounded below over $c$ and the corrections, the normalized average of the table entries is above $1/2+\epsilon/2$. A positive fraction of the pairs then have tables accepting at least three entries. One such table and one ordered pair of colors occur on a positive fraction of all pairs, with a uniform lower bound depending only on $h,\epsilon$.

Use the [additive grid count](hamming-center-templates.md#a-finite-template-list-forces-many-full-squares) with dimension one. There are $\Omega(n^3)$ ordered additive rectangles $(i,k,j,l)$ with four distinct usable labels, $i+k=j+l$, and this same table on all four pairs between rows $i,k$ and columns $j,l$. The rows have the same color, and the columns have the same color. Thus a uniform independent rectangle, with $c$ and the random corrections, has this property with probability bounded below by a constant depending on $h,\epsilon$. Discarding rectangles where any of the corrections hits another rectangle label costs $O(1/(\mu n))$ in probability.

## From tables to physical squares

A table with at least three accepted entries has a row value $s$ accepting both column values. Reset the row bits of $c$ by putting

```math
q=(c_i+s)\delta_i+(c_k+1-s)\delta_k,\qquad v=c+q,
\qquad u=e_i+e_k+e_j+e_l.
```

All bit operations here are over $\mathbb F_2$. The two row bits we need are $v_i=s$ and $(v+u)_k=s$. Thus the common table predicts retention of both pairs from row $i$ at $v$ and both pairs from row $k$ at $v+u$. The physical square is full if all four predictions are correct.

We bound the probability of an incorrect prediction without conditioning on the table event. For a pair $(r,t)$ in the rectangle, the point used for the prediction is $c+b_r\delta_r+b_t\delta_t$, where $b_r,b_t$ set its two bits to match those of the actual center $v$ or $v+u$. The difference between the actual and predicted centers has the form

```math
a=b_i'\delta_i+b_k'\delta_k+e+b_r\delta_r+b_t\delta_t,\qquad
e\in\{0,u\}.
```

It annihilates $V$ and has zeros at $r,t$. The coefficients can depend on $c$. To control that dependence, test all finitely many coefficient choices, retaining only those that give zeros at $r,t$. For each fixed choice with a valid rectangle and corrections, the translated argument in the table is uniform when $c$ is uniform. By the character identity,

```math
\mathbb E_c\bigl(f_{rt}(c+a)-f_{rt}(c)\bigr)^2
=4\sum_{\chi:\chi(a)=-1}\widehat f_{rt}(\chi)^2.
```

For a character choose a representative modulo $V$ that attains $d_{rt}(\chi)$. Its coordinates at $r,t$ cannot contribute. Any nonzero contribution to its evaluation on $a$ must use one of the other two rectangle labels or a non-designated label of a correction. Conditioned on the two specified positions $r,t$ of a uniform ordered additive rectangle, the other two labels are each uniform outside $r,t$. Each non-designated correction label has the probability bound from the preceding section. The probability of hitting the representative outside $r,t$ is therefore $O(d_{rt}(\chi)/(\mu n))$, even after multiplying by the indicator that colors and corrections are valid. The marginal law of each pair $(r,t)$ in a uniform rectangle is uniform over distinct ordered pairs. Averaging the character identity and summing over the finitely many pairs and coefficient choices bounds the total failure probability by $O(\Delta/\mu)$.

Choose $c_1$ small enough that this last probability is less than half the lower bound for finding a common table. A positive fraction of the random records produce full physical squares. For a fixed rectangle and corrections, a given resulting center $v$ can come from at most four values of $c$, since the reset uses two corrections. Each physical square fixes its two centers and its additive rectangle up to a bounded number of orderings. Thus each individual square has probability $O((n^3|\mathcal C|)^{-1})$ of being produced by a random record. This proves the stated count.

## An example using a linear number of bits

The table proof also applies directly when each pair reads $c_i,c_j$, the shared measurements, and the number of ones on a set $I_{ij}$ of $\lfloor n/3\rfloor$ other labels. For each setting of the local bits and measurements allow a separate threshold on that count. The direction of the threshold can depend on that setting. Every comparison shift $a$ above preserves the local bits and measurements and changes at most twenty bits. A disagreement therefore requires the count to be within twenty of one of at most $4\cdot2^h$ thresholds. The bits on $I_{ij}$ are uniform and independent under a uniform codeword, by the dual minimum distance. The probability of such an interval is $O_h(n^{-1/2})$ by the largest binomial atom bound. This gives vanishing total prediction error in the same argument, regardless of how the sets $I_{ij}$ overlap across pairs.

The result is a condition on the spectra or on specific rules. The [uniform pair marginals](hamming-pair-marginals.md) of unrestricted near-extremizers alone give no bound on $\Delta$.
