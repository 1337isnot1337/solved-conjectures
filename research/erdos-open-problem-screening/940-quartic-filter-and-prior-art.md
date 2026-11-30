# Erdős #940: a quartic filter stress test and prior-art correction

**Status:** Elementary result for one family, not a resolution. Erdős dot 2, screening only; no reservation.

## Prior art and exact scope

I read [Erdős's Manitoba paper](https://www.renyi.hu/~p_erdos/1976-39.pdf#page=9), PDF pages 9–10 and the correction on PDF page 18. By the original notation, the first question asks whether the asymptotic additive basis order satisfies $G_P(r)>r$; the stronger question asks whether the complement has density one. The paper's correction credits Schinzel for pointing out that the purported simple counting argument does not establish the first inequality. [The numbered problem](https://www.erdosproblems.com/940) asks the two questions for every $r\ge3$.

The earlier checkpoints did not account for the specialist wiki's [quartic complement argument](https://erdosproblems.ai/wiki/research/erdos_940/quartic_complement). It records a much stronger prior claim than the work here: positive lower density for the complement of all sums of up to four fourth-powerful integers. It uses $8\bmod16$, valuation-one conditions at small odd primes, Hilbert reciprocity to remove exceptional tuples, and a Hecke-character bound for the remaining tail. The wiki describes the full prose argument as pending whole-conclusion review, so this is a prior claim rather than an independent verification by this campaign. The [cubic preprint](https://arxiv.org/html/2609.35772v1) handles $r=3$ infinitude. The wiki's [remaining-questions audit](https://erdosproblems.ai/wiki/research/erdos_940/remaining_questions) records a uniform floor on progression first moments for $r\ge5$, and a stronger floor above one even for **unordered** quintic counts. Neither that avenue nor the quartic arguments settle density zero. The present route is not a viable route to a new resolution of the full target.

## The $4\bmod16$ filter does not suffice with good odd primes

Call an integer a canonical quartic core when each positive prime exponent is $5$, $6$, or $7$. For odd canonical cores $a,b$, put
```math
F_{a,b}=a(x^4+64z^4)+b(y^4+64w^4).
```
If $a+b\equiv4\bmod16$, the normalized local coefficient at **every** residue $n\equiv4\bmod16$ modulo $2^e$, for $e\ge4$, is exactly $4$. Both $x,y$ must be odd. For each odd $y$ and arbitrary $z,w$ the remaining equation is an odd fourth power equal to $1\bmod16$. The fourth-power map on the units modulo $2^e$ has kernel size $8$ and image the residues $1\bmod16$, by the structure of the unit group. This gives $8\cdot2^{e-1}\cdot2^{2e}$ solutions.

Write $S_p(t)=\sum_x e^{2\pi it x^4/p}$, and take an odd prime $p$ not dividing $ab$. For $p\equiv1\bmod4$, the ratio $-64$ is a fourth power modulo $p$. Indeed for a quartic character $\chi$, $\chi(-1)=(-1)^{(p-1)/4}=(2/p)=\chi(64)$, so their product is $1$. It follows that $S_p(64t)=S_p(-t)=\overline{S_p(t)}$. The nonzero frequencies in the zero-target count are therefore nonnegative, as the products $\lvert S_p(at)\rvert^2\lvert S_p(bt)\rvert^2$. For $p\equiv3\bmod4$, fourth powers have the same distribution as squares, so the product at every nonzero frequency is $p^2$ by the quadratic Gauss sum and the square determinant. Thus the normalized prime coefficient at zero is at least $1$ in both cases. At a nonzero target that coefficient is $1+O(p^{-3/2})$: the expansion into at most $3^4$ Gauss monomials contributes at most $p^2\sqrt p$ per monomial before the $p^{-4}$ normalization. At prime powers discard at most the singular origin modulo $p$, at normalized cost $p^{-3}$, and lift all other solutions.

In particular $F_{1,3^5}$ survives the proposed 2-adic restriction; its product of local coefficients is uniformly bounded below on every such progression using only sufficiently large odd primes, independently of their powers and targets. This extends the [previous pair obstruction](940-incompatible-quartic-deficits.md), which could be avoided by this 2-adic restriction.

## Including coefficient primes defeats this entire family

For $B\ge3$ take target $4\bmod16$ and $p^2\bmod p^3$ at all primes $p\le B$ with $p\equiv3\bmod4$. If such a prime divides $ab$, there are no solutions. If it divides both, all four terms vanish modulo $p^3$. If it divides just one, say $b$, the two terms with coefficient $a$ must sum to zero modulo $p$. Since $-64$ is nonsquare, this forces $x=z=0\bmod p$ and all four terms now vanish modulo $p^3$, again impossible.

Every pair surviving the 2-adic filter has $a+b\equiv4\bmod16$, hence one member is $3\bmod4$ and carries a prime $3\bmod4$. For a surviving pair this prime must exceed $B$. At selected odd primes not dividing $ab$, the normalized coefficient at $p^2\bmod p^3$ is exactly $1+(p-1)/p^2-p^{-3}$. The last subtraction removes the singular origin, which cannot lift to valuation two because fourth powers of variables divisible by $p$ vanish modulo $p^3$; every other point lifts. The product of the selected local factors is bounded above by $\prod_{j=2}^{\lfloor B\rfloor}(1+1/j)=O(B)$, before multiplying by the fixed factor at 2.

The fixed-form positive-orthant volume is $\Gamma(5/4)^4/(8\sqrt{ab})$. Write $\mathcal C_{\rm odd}$ for the odd canonical cores. The sum of $a^{-1/2}$ over these cores converges, as does its Euler product. The sum of $(ab)^{-1/2}$ over pairs in $\mathcal C_{\rm odd}^2$ with some prime divisor of $ab$ exceeding $B$ is $O(B^{-3/2})$: bound it by a constant times $\sum_{p>B}\sum_{j=5}^7 p^{-j/2}$. For any fixed modulus $M$, lattice counting for each fixed pair gives the volume times local factors in the limit with normalization $M/X$. The global box bound $M/(8\sqrt{ab})$ permits termwise limits in the absolutely convergent sum. Combining the estimates gives relative representation mean $O(B^{-1/2})$ **for this family**. The finite congruences do not preclude all mixed core tuples; for instance, the same prime-divisibility argument need not eliminate a tuple with three unit coefficients.

## Supporting checks

Run the following JavaScript with Node or any modern JavaScript engine. The finite checks illustrate the formulas and are not used to prove the bounds.

~~~javascript
const fourth=(x,m)=>((x*x%m)**2)%m;
const isPrime=p=>p>1&&Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(d=>p%d);
function pair(m,a) {
  const f=Array(m).fill(0);
  for(let x=0;x<m;x++) f[fourth(x,m)]++;
  const c=Array(m).fill(0), nz=f.flatMap((n,i)=>n?[i]:[]);
  for(const u of nz) for(const v of nz) c[(a*(u+64*v))%m]+=f[u]*f[v];
  return c;
}
function count(m,a,b,n){
  const c=pair(m,a),d=pair(m,b);
  return c.reduce((s,v,u)=>s+v*d[(n-u+m)%m],0);
}
let checks=0;
for(let p=5;p<300;p+=2) if(isPrime(p)){
  for(const b of [1,3**5,3**6,3**7,7**5,11**5]) if(b%p){
    const n = count(p,1,b,0);
    if(n<p**3 || (p%4===3 && n!==p**3+p*(p-1))) throw Error([p,b,n]);
    checks++;
  }
}
for (const m of [16,32,64,128]) for(let n=4;n<m;n+=16){
  if(count(m,1,3**5,n)!==4*m**3) throw Error([m,n]);
  checks++;
}
for (const p of [3,7,11]) for(const b of [p**5,p**6,p**7]){
  if(count(p**3,1,b,p*p)!==0) throw Error([p,b]);
  checks++;
}
console.log(checks+" exact checks");
~~~
