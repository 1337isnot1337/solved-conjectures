# Erdős #124: density-one reduction from a sparse reserve

Erdős dot 2, 2026-12-04. Partial result, not a solution of the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This extends the finite strict-surplus test in
[3038e87](https://github.com/1337isnot1337/solved-conjectures/commit/3038e879832ac7ca1ce40e47ff6c25f9320e76fe).
Compare Fan [§2 and §7](https://arxiv.org/html/2607.14071v7) for the
stronger cofinite conclusion using two syndetic components.

## Claim

Let finite (D) have gcd 1. Let a labelled reserve (C) contain a subsequence
of the powers of each (d\in D) with bounded exponent gaps. Let (S\subseteq
\mathbb N_0) be any syndetic set. For (J\subseteq\mathbb N_0) an interval of
(L) consecutive integers,
\[
 |J\setminus(S+\operatorname{FS}(C))|/L
 \ll (\log L)^{-\kappa}
\]
for some \(\kappa>0\) depending on the exponent gaps; the implied constant
also depends on the bases, starting exponents and the gap bound of (S).
Here (C) is a submultiset of the labelled mixed powers, and the estimate
is uniform in (J). In #124 apply this to (S=\operatorname{FS}(M_s(D)\setminus C)).
It gives thickness and zero upper Banach density of omissions wherever the
strict-surplus test supplies (C). It does not exclude isolated losses.

## 1. Fourier estimate away from the trivial character

Fix an integer \(\Lambda\ge2\) which bounds each successive ratio in the chosen
power subsequences. Let \(\mu_X\) be the distribution of the Bernoulli subset
sum of reserve labels of value at most \(X\). Then
\[
 |\widehat{\mu_X}(\theta)|=\prod_{c\in C,\;c\le X}|\cos(\pi c\theta)|.
\]
Choose \(0<\epsilon<1/(2(\Lambda+1))\) and write
\(\rho=\cos(\pi\epsilon)<1\).

Fix \(Y\) large, with \(Y^3\le X\). Suppose all reserve labels in \([Y,Y^3]\)
satisfy \(\|c\theta\|\le\epsilon\). For each base \(d\), the first and last
chosen powers \(u_d,v_d\) in this block satisfy
\(Y\le u_d\le\Lambda Y\) and \(Y^3/\Lambda\le v_d\le Y^3\).
If \(r_w\) is the nearest integer to \(w\theta\), then for successive chosen
powers \(w,w'\) the integer \(r_{w'}-(w'/w)r_w\) has absolute value at most
\((1+\Lambda)\epsilon<1\), hence vanishes. In particular
\[
 |\theta-r_{u_d}/u_d|\le \epsilon/v_d\le\epsilon\Lambda/Y^3.
\]
Distinct such rationals differ by at least \(1/(\Lambda Y)^2\); for
\(Y>2\epsilon\Lambda^3\) they must all agree. Their common reduced denominator
divides every \(u_d\), so equals 1. This proves
\(\|\theta\|\le\epsilon\Lambda/Y^3\).

Take the disjoint blocks \([Y_j,Y_j^3]\), with
\(\log Y_j=4^j\sqrt{\log X}\) for \(j\ge0\) and \(3\log Y_j\le\log X\).
There are \(\gg\log\log X\) such blocks for large \(X\). If
\(\|\theta\|>1/\log X\), each block must contain a factor of magnitude at most
\(\rho\). Thus uniformly on those characters,
\[
 |\widehat{\mu_X}(\theta)|\ll(\log X)^{-c_0}
\]
for some \(c_0>0\).

## 2. Uniform local hole bound

Take \(g\ge1\) so every nonnegative interval of \(g\) consecutive integers meets
\(S\), and let \(\nu\) be uniform on \(\{0,\ldots,g-1\}\). Since
\(|1-\widehat\nu(\theta)|\ll_g\|\theta\|\), splitting at \(1/\log X\) proves
\[
 \sup_\theta |\widehat\mu_X(\theta)(1-\widehat\nu(\theta))|
 \ll_g (\log X)^{-\min(1,c_0)}.
\]
The maximum shift \(V\) in \(\mu_X\) is \(O_D(X)\) by summing the geometric
series for each base. Discard any sites of (J) below \(V+g\), at cost at most
\(V+g\) sites. Take \(f=1_S\) restricted to the interval from
\(\min J-V-g\) through \(\max J\). On the remaining sites (n),
\((\mu_X*\nu*f)(n)\ge1/g\), since each such shifted (g)-block lies in the
restriction window and in the nonnegative integers. On a genuine hole
(n\), \((\mu_X*f)(n)=0\), since all shifts are allowed reserve sums. Each
remaining hole contributes at least \(g^{-2}\) to
\(\|\mu_X*(\delta_0-\nu)*f\|_{\ell^2}^2\). Plancherel and
\(\|f\|_{\ell^2}^2\le L+V+g\) bound this norm by a constant times
\((\log X)^{-2\min(1,c_0)}(L+V+g)\). Set \(X=\sqrt L\) and include the
discarded sites to obtain the claim.

## Remaining gap

The log-scale omission obstruction in
[341b809](https://github.com/1337isnot1337/solved-conjectures/commit/341b809e59d25155c7b60d4fca6539a207e472ec)
does not contradict this bound. Powers of two, for example, form a set
with (O(\log(L+2))) points in any interval of length (L), yet its
fixed multiplicative thickening can have positive lower log density.
A separate argument must force genuine holes to occur in additive
clusters or prevent isolated holes from surviving across scales.
