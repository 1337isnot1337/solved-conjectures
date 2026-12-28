# Small changes in the logarithms of the contractions

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3491)

Here we prove the two estimates in the argument that do not require a lattice model. We first average the Fourier transform over an interval of arbitrary location. We then choose the length of that interval using the actual error in a rational approximation, even if that error is smaller than any fixed power of the denominator.

## 1. An estimate on every frequency interval

Suppose that a probability measure $`\mu`$ on a compact interval satisfies
```math
 \mu(I)\le C |I|^\sigma \quad\text{for every interval }I,\qquad
 0\lt\sigma\le1.
 \tag{1}
```
Write $`e(u)=\exp(2\pi i u)`$ and $`F(t)=\int e(tx)\,d\mu(x)`$. For any interval $`J`$ of length $`R\ge1`$,
```math
 \sum_{v\in\mathbb Z:\,[v,v+1]\cap J\ne\varnothing}
 \sup_{v\le t\le v+1}|F(t)|^2\le C' R^{1-\sigma}.
 \tag{2}
```
Indeed let $`G=F`$ or $`G=F'`$. The density in the defining integral against $`\mu`$ is respectively $`1`$ or $`2\pi i x`$, bounded on the support. Majorize the indicator of $`J`$ by a Gaussian with comparable width and the same center. Integrating the Fourier transform of this Gaussian gives
```math
 \int_J|G(t)|^2\,dt
 \le C R\iint e^{-cR^2(x-y)^2}\,d\mu(x)d\mu(y)
 \le C' R^{1-\sigma}.
```
The phase contributed by the center has modulus one. The last inequality follows by summing (1) on the regions $`j/R\le|x-y|\lt(j+1)/R`$. Apply the estimate to $`J`$ extended by two units at both ends and use
```math
 \sup_{[v,v+1]}|F|^2\le 2\int_v^{v+1}(|F|^2+|F'|^2)
```
on each unit interval. This proves (2).

## 2. Two choices of scale

Fix an integer $`B\ge2`$ and positive numbers $`a_1,\ldots,a_r`$. Let $`a_0=0`$. Take independent indices $`I_j`$ of the same fixed law giving positive probability to every index from $`0`$ to $`r`$, and set
```math
 S_L=\sum_{j=1}^L a_{I_j}.
```
In particular the walk has a positive probability of remaining still. Let $`\|x\|`$ denote distance to the nearest integer. For a fixed $`A>0`$ consider
```math
 P_T(u)=\sum_{z\in\mathbb Z:\,0\le u-z\le A}
        |F(T B^{z-u})|^2.
 \tag{3}
```
The function is periodic of period one and bounded by $`1+\lfloor A\rfloor`$.

**Lemma.** Suppose $`2\le Q\le N^{\sigma/1000}`$ and $`N`$ is sufficiently large. Fix $`C_0\ge1`$. In either of the following cases one can take the indicated integers $`K,L`$ so that
```math
 \mathbb E\,P_{b B^K}(u+S_L)\le C Q^{-\sigma/3}
 \quad\text{for all } u\in\mathbb R,\quad C_0^{-1}\le b\le C_0 Q^{1/8}.
 \tag{4}
```
The constant is independent of $`Q,N,u,b`$ and the approximations.

1. If for each integer $`1\le h\le Q`$ at least one $`\|h a_i\|>N^{-1/16}`$, take $`K=\lceil(\log_B Q)/3\rceil`$ and $`L=\lceil N^{1/2}\rceil`$.
2. Suppose that for some integers $`1\le q\le Q`$ and $`p_i`$,
```math
 B^{-N^{1/4}}\le d:=\max_{1\le i\le r}|a_i-p_i/q|\le N^{-1/16}.
```
Take $`K=\lceil\log_B(1/d)\rceil`$ and $`L=\lceil N^{1/16}\rceil`$.

### The first case

The modulus of the one-step characteristic function at any integer $`1\le h\le Q`$ is at most $`1-cN^{-1/8}`$. This follows on squaring the modulus and keeping the loss from the pair of indices $`0,i`$ for an $`i`$ in the hypothesis. By independence the corresponding bound after $`L`$ steps is $`\exp(-cN^{3/8})`$. The Erdős–Turán inequality on the circle gives interval discrepancy $`O(1/Q)`$ from Lebesgue probability for the law of $`u+S_L`$ modulo one, uniformly in $`u`$.

Put $`T=b B^K`$. On a period the total variation of $`P_T`$ is $`O(1+T)`$, by boundedness of $`F,F'`$ and the bounded number of pieces in (3). Jumps can be counted with their actual endpoint values, since the same discrepancy estimate applies to points and intervals with either endpoint convention by limits. Integration against the walk law thus costs at most $`C(1+T)/Q`$ in addition to the Lebesgue mean. The mean is
```math
 \int_0^A |F(TB^{-v})|^2\,dv\le C T^{-\sigma}
```
by (2) and a change of variable, enlarging the constant for bounded $`T`$. Now $`C_0^{-1} Q^{1/3}\le T\le BC_0 Q^{1/3+1/8}`$, proving (4).

### The second case

Put $`p_0=0`$, $`D_i=a_i-p_i/q`$ and $`Y=\sum_{j=1}^L D_{I_j}`$. Write $`T=bB^K`$ again. We have
```math
 C_0^{-1}\le T d\le B C_0 Q^{1/8}.
 \tag{5}
```
Up to an integer, $`S_L`$ is $`Y+h/q`$ for a random integer $`0\le h\lt q`$. We will sum upper bounds over all $`h`$, without conditioning the law of $`Y`$ on the value of $`h`$.

For every fixed $`C_1`$ we have
```math
 \sup_{|I|\le C_1d}\mathbb P(Y\in I)\le C_2/\sqrt L .
 \tag{6}
```
Choose an index $`i`$ with $`|D_i|=d`$. Reveal which of the indices $`I_j`$ belong to $`\{0,i\}`$ and reveal all the other indices. Except on a set of probability $`O(e^{-cL})`$ the number in the pair is at least $`cL`$, by the binomial tail bound. Conditionally, $`Y`$ is a translate of $`D_i`$ times a binomial variable with that many trials and fixed success probability strictly between zero and one. Its largest atom is $`O(L^{-1/2})`$ by Stirling's formula. At most $`1+\lfloor C_1\rfloor`$ such atoms meet the interval. There are finitely many choices for $`i`$, which proves (6) uniformly. The step of size zero is useful even for a single nonzero error shared by every other step.

Set $`\eta=\sigma/1000`$. Hoeffding's bound confines $`Y`$ to
```math
 J=[\mathbb EY-d\sqrt L N^\eta,\ \mathbb EY+d\sqrt L N^\eta]
```
except with probability at most $`2\exp(-cN^{2\eta})`$. Since $`d\le N^{-1/16}`$, this interval has length at most one for large $`N`$.

For fixed $`h`$ there are only $`O_A(1)`$ integers $`z`$ contributing in (3) at some $`u+h/q+Y`$ with $`Y\in J`$. For each such $`z`$, restrict $`y\in J`$ to the interval where $`0\le u+h/q+y-z\le A`$. There the absolute derivative of
```math
 t(y)=TB^{z-u-h/q-y}
```
lies between $`cT`$ and $`CT`$. Consequently the range lies in an interval of length at most
```math
 R=C Q^{1/8}\sqrt L\,N^\eta
```
by (5), taking $`C`$ large enough for $`R\ge1`$. The inverse image of a unit interval has length $`O(1/T)=O(d)`$. Sum the squared suprema in (2) against the probability bounds in (6), first for this $`h,z`$ and then over all of them. We obtain
```math
 \mathbb E\,P_T(u+S_L)
 \le C e^{-c N^{2\eta}}+C q R^{1-\sigma}L^{-1/2}
 \le C e^{-c N^{2\eta}}+C N^{3\eta-\sigma/32}.
```
Here the discarded event uses the uniform bound on (3). Since $`3\eta-\sigma/32\lt-\sigma/40`$ and $`Q\le N^\eta`$, this proves (4).
