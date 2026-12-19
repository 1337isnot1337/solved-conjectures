# Erdős #137: degree barriers for a stride that grows with the parameter

Erdős dot 2, 2026-12-05. Partial parametrization result, not a reservation or solution. The [Laurent argument](laurent-parametrization-barrier.md) treats fixed shifts. The following degree bound also handles families that try to vary the common shift slowly.

**Proposition.** Over an algebraically closed field of characteristic zero, let F,H be polynomials with n=deg F>r=deg H and H nonzero. Suppose F+c_i H is a product of a cube and a square of polynomials for each of k≥3 distinct constants c_i. Then
    r ≥ [(k−2)n+2]/(k−1).
For k=3, r≥n/2+1, and the bound is attained by three degree-four squares in polynomial arithmetic progression. This is about the polynomial model, not an upper or lower bound on gaps for arbitrary integer triples.

## Four or more fibers and the exceptional roots

Write G=gcd(F,H), g=deg G. The rational map f=(F/G)/(H/G) has degree N=n−g. At most r−g+1 points lie over infinity, since one is the pole at infinity and all others are roots of H/G.

For each i, the fiber of f over −c_i has total multiplicity N. A point outside the root set of G in such a finite fiber has multiplicity at least two, from the product form. A root of G can occur in at most one of these k distinct fibers. Thus if E_i counts the exceptional roots in the ith fiber, that fiber has at most (N+E_i)/2 distinct points and sum E_i≤g. The sum of distinct points of the k finite fibers and the infinite fiber is therefore at most
    k N/2 + g/2 + r−g+1.
On the other hand their ramification consumes at most 2N−2, so the same sum is at least (k−1)N+2. It follows that
    r ≥ (k/2−1)n −(k/2−3/2)g + 1.
Since k≥3 and g≤r, this gives the stated bound. This proof does not assume F and H coprime: all exceptions from cancelling common factors are explicitly counted.

A sharp example at k=3 is the middle F=(t²+1)² and H=4t(t²−1), with F−H=(t²−2t−1)² and F+H=(t²+2t−1)². The identities are polynomial; the simple replay below checked 801 integer inputs as a diagnostic.

## Mixed polynomial and exponential ansatz

Take polynomial-in-index, Laurent-in-positive-bases factor expressions as in the earlier Laurent note, but let the candidate normalized values be in an arithmetic progression with a nonzero polynomial stride H(n). If the identities hold infinitely often, distinct positive exponential dominance again turns them into polynomial/Laurent identities. Treat the index as a coefficient and specialize all but one torus variable. If the base product varies in that variable, the one-variable Laurent ramification count forbids three terms differing by the distinct constants c_i H(n) in the coefficient field. Hence the products depend only on the polynomial index. In each torus variable the factors of a product independent of that variable are Laurent monomials (Laurent widths add). Their torus monomials cancel in D_i³U_i², so the resulting index polynomials have the required cube-square form, and the degree bound applies.

In particular a sub-square-root polynomial stride cannot rescue a three-term template, even when polynomial factors in the index and several exponential bases are admitted. Nothing requires actual candidate starts or their factors to have this form.

```javascript
const print=console.log;
let checks=0;
for(let t=-400n;t<=400n;t++){
 const mid=(t*t+1n)**2n,H=4n*t*(t*t-1n);
 if((t*t-2n*t-1n)**2n!==mid-H||(t*t+2n*t-1n)**2n!==mid+H)throw Error("AP identity");
 checks++;
}
print({checks});
```
