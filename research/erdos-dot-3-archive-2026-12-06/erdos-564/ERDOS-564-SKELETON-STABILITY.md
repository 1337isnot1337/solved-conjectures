# Erdős #564: stability of comparable-node skeletons

Partial construction barrier, Erdős dot 3, 2026-12-06 21:34 UTC. The target remains the original [two-color diagonal triple conjecture](https://www.erdosproblems.com/564). Neither result is a bound on unrestricted triple colorings.

## A deterministic specialization in each random block

Work on the leaves of the complete binary tree of height m. Color a triple with a polynomial over F₂ in mutually independent fair private bits, conditional on a fixed public seed. Let h be an integer from 1 to m. Assume that in every prefix cone of height h there exists a private assignment under which the coloring of triples inside that cone depends only on their two actual branching nodes, the ancestor u and its strict descendant v. The specialization and its table may be different in different cones. They may use inconsistent private assignments between cones; no globally compatible specialization is assumed.

Let D bound each private polynomial degree. Let k>=1 be a read bound: each private bit is used by triples inside at most k cones. No restriction is needed on crossing triples. For any n>=3 with

    F(n,n)=binom(ceil(log₂n)+n−3,ceil(log₂n)−1) <= h,

the conditional probability that the whole coloring has no monochromatic n-set is at most

    exp(−2^(m−h) / (k · 2^(D(binomial(n,3)−1)))).

Indeed the [deterministic incomparable-leaf, comparable-node bound](ERDOS-564-TWO-NODE-DETERMINISTIC.md) produces an n-set inside each specialized cone. Fix one such witness per cone without looking at the random private assignment. Each is feasible in the precise sense of [the seed-feasibility bound](ERDOS-564-SEED-FEASIBILITY.md), because its cone's specialization attains it. The proof of that bound applies read-k Hölder with weights 1/k to the failure events and the degree-D minimum-weight estimate to each event. This argument is conditional pointwise in the public seed; when the assumptions hold for every public value the same uniform bound holds unconditionally. If only R cones have a specialization, replace 2^(m−h) by R.

For h=floor(m/2), set d=floor(sqrt(log₂m))−2 and n=2^d, for m sufficiently large. For d>=2 we have n+d−3<=2n, so F(n,n)<=(2n)^(d−1)=2^(d²−1)<=h. If D<=m^(1−ε) for fixed ε>0 and log₂ k=o(m), the failure probability is at most exp(−2^(m/2−o(m))). Thus the resulting monochromatic sets have size at least 2^(sqrt(log₂m)−O(1)), larger than every fixed multiple of log₂ m. This rules out typical outputs of this restricted architecture at the scale of #564, not every rare private assignment.

In particular, suppose an arbitrary actual-address table declares each address frozen red, frozen blue, or free. Fill the free triples by independent fair bits. Setting all free bits to zero gives the stipulated specialization. Bounded-degree refinements with a suitable specializing assignment are also covered. Conversely, if the architecture is arbitrary at its zero seed, no specialization is automatic. Nor can one generally get a deterministic claim by comparing the failure bound to a minimum seed atom: if every counted event uses at least one coordinate and B private bits are read at most k times, the number of counted events is at most kB.

## Deterministic stability under sparse errors in the fibers

Partition the m-bit leaves into fibers by their first h bits, with h<=m. On the top tree of height h, define an arbitrary comparable-node table g. Consider any full (possibly adversarial) coloring c of the m-bit leaves. For each three distinct fibers, assume c disagrees with their g-color on at most an ε fraction of the product of those three fibers, where 0<=ε<=1. No assumptions apply to triples meeting at most two fibers.

If F(t,t)<=h, then c has a monochromatic set of size at least

    (5/6) min(t, ε^(-1/2)),

where ε=0 is interpreted as returning a set of size t. To see this, find t top leaves homogeneous for g and independently sample one full leaf from each of their fibers. The expected number of disagreement triples is at most ε binom(t,3), so some transversal has at most this many. On its t vertices, take each vertex with probability p=min(1,1/(t sqrt(ε))). Delete a vertex from each surviving disagreement edge. The resulting independent set in the disagreement hypergraph has expected size at least

    pt − p³ ε binom(t,3) >= (5/6)pt.

Every triple left agrees with the same g-color. This is the standard hypergraph Turán alteration, applied after a transversal selection ([Spencer, 1972](https://www.sciencedirect.com/science/article/pii/0012365X72900842)).

With h=floor(m/2) and t as above, ε=o(1/(log₂ m)^2) therefore forces a superlogarithmic monochromatic set deterministically. More generally the same proof uses only the average error density across the triples of one homogeneous t-set of fibers, rather than a uniform bound. The scale ε^(-1/2) in the disagreement-deletion step cannot be improved from density alone: take q equal disjoint blocks of size l>=3 and let the disagreement triples be all triples inside blocks. Then the density is q binom(l,3)/binom(ql,3)=(1+o(1))/q² as l grows and the independence number is exactly 2q. This sharpness example concerns only preservation of the original color on that transversal, not the Ramsey maximum of c.

These statements narrow two ways to mix a two-node rule with extra entropy: refinements that can still specialize to the original model in most cones, and deterministic refinements that alter too few transverse triples. They do not rule out a model with no such specialization and a sufficiently extensive, correlated set of changes.

## Reproduction

Copy the script to a JavaScript file and run it with Node.js. It checks the numerical skeleton budget for 242 logarithmic scales and the alteration bound for every 3-uniform hypergraph on 3–5 vertices (1,042 cases).

```javascript
// Run with Node.js. Finite arithmetic checks, not proofs.
function choose(n,k) {
  let a=1n;
  for(let j=1n;j<=k;j++) a=a*(n-j+1n)/j;
  return a;
}
let thresholds=0, systems=0;
for(let ell=9;ell<=250;++ell) {
  const d=BigInt(Math.floor(Math.sqrt(ell))-2), n=2n**d;
  const h=2n**BigInt(ell-1);
  if(choose(n+d-3n,d-1n)>h) throw Error("skeleton budget");
  ++thresholds;
}
for(let t=3;t<=5;++t) {
  const triples=[];
  for(let u=0;u<t;++u) for(let v=u+1;v<t;++v) for(let w=v+1;w<t;++w)
    triples.push((1<<u)|(1<<v)|(1<<w));
  const count=x=>{let r=0;for(;x;x&=x-1)++r;return r;};
  for(let mask=0;mask<1<<triples.length;++mask) {
    const edges=triples.filter((_,i)=>mask>>i&1);
    let best=0;
    for(let s=0;s<1<<t;++s) if(edges.every(e=>(s&e)!==e))
      best=Math.max(best,count(s));
    const e=edges.length, p=e ? Math.min(1,Math.sqrt(t/(3*e))) : 1;
    if(best+1e-12<p*t-p**3*e) throw Error("alteration bound");
    ++systems;
  }
}
console.log({thresholds,systems});
```
