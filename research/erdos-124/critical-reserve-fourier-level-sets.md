# Erdős #124: entropy bound for slowly decaying reserve Fourier products

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This extends the
[exponential gap-tail checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/8e701442a430d8c472ba9ff8f00430adde65dd78).
It bounds the frequency set where the reserve does not mix at
a power rate. It does not assume that the omitted-integer set
or the retained-sum set has a regular spectral measure.

## 1. A finite-frequency entropy estimate

Use any one selected base $d$ of a critical reserve and its exponent
indices $j_1<j_2<\cdots$. For each fixed integer $L$, the long gap
estimate gives
```math
 \limsup_{N\to\infty}\frac1N
 \sum_{i:\,j_{i+1}\le N,\;j_{i+1}-j_i>L}(j_{i+1}-j_i)
 \le C e^{-cL}.
```
The last reserved exponent at or below $N$ is $N-O(\log N)$.
Let $P_N(\theta)=\prod_{j_i\le N}|\cos(\pi d^{j_i}\theta)|$.
For sufficiently small $a>0$, the finite-frequency level set
$`E_N(a)=\{\theta:P_N(\theta)\ge e^{-aN}\}`$ has, for all sufficiently
large $N$ depending on $a$, a cover by at most
$\exp(C_1 a^\eta N)$ intervals of length $d^{-N+O(\log N)}$ for
some $\eta>0$ independent of $a$ and $N$.

To prove this, put $\tau=[4(d^L+1)]^{-1}$.
Since $`|\cos(\pi t)|\le\exp(-2\|t\|^2)`$, a point of $E_N(a)$
has at most $aN/(2\tau^2)$ bad indices (where the norm
exceeds $\tau$). Put $B=\min(N,\lfloor aN/(2\tau^2)\rfloor)$
and $\beta=a/(2\tau^2)$; choose parameters so $\beta<1/2$.
The bad-index pattern costs at most
$\exp(N H(\beta))$ possibilities, where
$H(t)=-t\log t-(1-t)\log(1-t)$ (pad the exponent list to
length $N$). For each pattern, use nearest integers $r_i$
to $d^{j_i}\theta$ in $0\le\theta<1$, resolving ties by one rule.
At a short edge with both endpoints good, the error in
$r_{i+1}-d^{j_{i+1}-j_i}r_i$ is bounded by
$(1+d^L)\tau<1$, so that integer is zero.
Any other edge of length $g$ has at most $d^g+2$ possibilities
given $r_i$, by the same calculation with tolerance $1/2$ instead.
The total length of long edges is at most $2C N e^{-cL}$
for $N$ sufficiently large. Short edges touching a bad endpoint
have total length at most $2LB$. Including $d^{j_1}+1$ initial
choices, the cover has logarithmic size at most
```math
 O_d(1)+N H(\beta)+O_d(N e^{-cL}+L B).
```
Indeed each final nearest integer gives a single interval of
length $d^{-j_k}$ for the last used index $j_k$. Take
$L=\lfloor\log(1/a)/(4\log d)\rfloor$:
then $\beta=O(\sqrt a)$, and both $H(\beta)$ and $L\beta$
are $O(\sqrt a\log(1/a))$. The term $e^{-cL}$ is also a
positive power of $a$. This yields the asserted cover.

For example, the Hausdorff dimension of the limsup of $E_N(a)$ is
$O(a^\eta)$ by summing the cover costs. In particular the set
```math
 \{\theta:\limsup_{N\to\infty} N^{-1}\log P_N(\theta)=0\}
```
has dimension zero. This bound uses a product of *all* factors
up to a given size, in contrast to the earlier fixed-tolerance
bound that requires individual convergence along the reserve.
Adding the other reserve bases only decreases the product.

## 2. A consequence for regular measures

Suppose a finite positive measure $\lambda$ on the circle obeys
$\lambda(I)\le K|I|^s$ for all intervals and some $s>0$.
Choose $a>0$ small enough that $C_1a^\eta<s\log d/2$.
The cover gives $\lambda(E_N(a))\le O_\lambda(e^{-c_sN})$
since its interval lengths are $d^{-N+O(\log N)}$.
On the complement $P_N^p\le e^{-paN}$ for each fixed $p>0$.
Thus $`\int P_N^p\,d\lambda=O_{\lambda,p}(e^{-\kappa N})`$,
a power saving in coin size. Without a rate, convergence
to zero also holds for any finite positive measure assigning
zero mass to all sets of Hausdorff dimension zero, by dominated
convergence. These conditions on the measure have not been
shown for the convolution needed in #124.

## 3. Why the metric theorem alone cannot yield density one

A one-base example gives an explicit obstruction to replacing
arithmetic by gap entropy. Take all $d^j$ except indices in
$[k!,k!+k^2]$, $k\ge k_0$. For each fixed $L$, the fraction
of exponent time in gaps longer than $L$ tends to zero,
so it satisfies even the preceding exponential gap-tail bound.
It has gaps $O((\log j)^2)$ (not the logarithmic bound
of the actual mixed reserve). Let $\theta$ have a single
base-$`d`$ digit $1$ at each place $k!+\lfloor k^2/2\rfloor$
and all other digits zero. These nonperiodic digits make
$\theta$ irrational. Each nonintegral contribution from one
such digit is summed only over $j<k!$ in the reserve, so
```math
 \sum_{j\ \mathrm{kept}}\|d^j\theta\|
 \le \sum_{k\ge k_0}O_d(d^{-\lfloor k^2/2\rfloor})<1/100
```
for large $k_0$. Let $`S=\{n\ge0:n\theta\bmod1\in[0,1/4]\}`$;
it is syndetic by compactness and density of the forward
irrational rotation. Every finite subset sum of reserve coins
has rotation phase within $1/100$ of zero, so $`S+\mathop{\mathrm{FS}}(C)`$
misses all positive integers with phase in $[1/3,5/6]$, a set
of natural density $1/2$. The example can even have logarithmic
gaps: replace $k^2$ everywhere by $k$ and the sum still converges,
while $k=O(\log(k!))$. This is not a mixed-power counterexample
to the conjecture (the retained $S$ here is freely chosen).
It shows why one needs simultaneous arithmetic information,
not just the size of the slowly decaying frequency set.

## Exact diagnostic

Checked 73,764 nearest-integer transitions (9,895 short
good-to-good ones) with exact rational arithmetic. This replays
the digit-branching bound, not the asymptotic dimension estimates.

~~~js
let tests=0,short=0;
for (const d of [3n,4n,5n]) for (const ex of [[1,2,4,6,7],[2,3,5,9,10],[1,6,8,9,12]]) {
  const den=2n*d**BigInt(ex.at(-1));
  for(let i=0n;i<=2048n;i++){
    const num=i*den/2048n, cutoff=4n*(d*d+1n);
    const A=ex.map(j=>{
      const v=num*d**BigInt(j), r=(2n*v+den)/(2n*den);
      return [r, (v-r*den)**2n*cutoff**2n<=den**2n];
    });
    for(let k=0;k+1<ex.length;k++){
      const g=ex[k+1]-ex[k], q=d**BigInt(g), diff=A[k+1][0]-q*A[k][0], a=diff<0n?-diff:diff;
      if(2n*a>q+1n)throw Error("unrestricted");
      if(g<=2&&A[k][1]&&A[k+1][1]){ if(a!==0n)throw Error("short"); short++; }
      tests++;
    }
  }
}
console.log({tests,short});
~~~
