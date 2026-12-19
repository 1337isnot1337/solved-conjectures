# Erdős #124: stretched-exponential residue mixing on a critical sparse reserve

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

Use the [critical near-safe calendars and greedy bounded-gap-preserving reserve](https://github.com/1337isnot1337/solved-conjectures/commit/8e701442a430d8c472ba9ff8f00430adde65dd78).
The selected bases must have gcd one and each must admit the indicated
calendar (with a fixed multiplicatively independent detector base for
that calendar). Use a fixed ratio spacing and a cycle through the selected
bases. In particular the ordinary nonexceptional case allows all its bases.
No assertion is made about families where no such gcd-one subset has
been constructed.

There exist α,β,c>0, with β>α, such that for sufficiently large log
scale T, the Bernoulli subset sum Z_T of these reserve labels with
log c in [T,2T] satisfies, uniformly in 2≤q≤exp(T^α),
```math
 \max_{a\bmod q}\bigl|q\,\Pr(Z_T=a\bmod q)-1\bigr|
 \le \exp(-cT^\beta).
```
Only the **reserve**, not the entire block of original exponent rays, is
used. The reserved sequence need not have bounded ratios. This covers
growing composite moduli without a base coprime to the full modulus.

## 1. Close returns charge all long edges, uniformly on sliding windows

Let r be the number of selected bases. Write J=τ log T, with τ a
sufficiently small fixed positive constant. The log-block calendar
bound and greedy cycling give union gaps O_D(log T) in the neighborhood
of [T,2T], and same-ray gaps at most r times that bound.

A union gap longer than J contains a wholly unsafe window of length
≫_D J in exponent time for the next demanded base: remove the fixed
spacing buffer and use the greedy choice. By the long-gap witness
argument of the cited checkpoint, there is a power of that base and a
power of its detector within logarithmic distance A exp(-aJ)
of one another. By the calendar's far-offset bound, this witness lies
within O_D(log T) of the gap, uniformly throughout the neighborhood.
One can take the worst positive a and largest A over the finitely
many pairs.

For one ordered pair, any two distinct witness locations are
separated by ≫_D exp(kJ) in log time for some k>0: subtract the
two integer exponent pairs and use the two-log lower bound for that
fixed pair, as in [joint reset rigidity](https://github.com/1337isnot1337/solved-conjectures/commit/d8e69426c25aa14cec2b20ec706c82cf87dd81b3).
That base-pair argument does not require the reserve to use only the
two bases. Count each witness location once. Thus after decreasing a
fixed λ>0 if needed, there are O_D(T^(1−λ)) witness locations
across all the pairs near [T,2T]. For example one can take
λ=min(kτ/2,1/2).

Every same-ray gap longer than rJ contains a union gap longer than J.
The whole same-ray gap lies within O_D(log T) of the witness for
that union gap, by the uniform gap bounds. Enlarge each witness by
this fixed multiple of log T (including near the endpoints). Outside
these exceptional intervals there are no same-ray edges longer than rJ.

## 2. A clean block contracts every nontrivial character

Partition [T,2T] into disjoint length-L log windows, using half-open
intervals to avoid double ownership, where
L=log q+4rJ+3. A witness neighborhood of length O_D(log T)
meets only O_D(1+log T/L)=O_D(1) windows. Choose
α<min(λ/2,(1−2rτ)/3) and 2rτ<1.
For q≤exp(T^α), the discarded count O_D(T^(1−λ))
is o(T/L), so ≫_D T/L windows are clean.

Fix a nonzero character θ modulo q, expressed as a reduced
fraction with denominator q'≥2. For a prime divisor p of q',
there is a selected base d not divisible by p. Thus every
d-power in the reserve has nonzero θ-phase modulo one
and distance from an integer at least 1/q. In each clean window
its first and last reserved d-powers have log difference at
least L−2rJ, and consecutive selected powers on that ray have
ratio ≤exp(rJ). To see the endpoint assertion, an uncovered
endpoint stretch longer than rJ would meet a same-ray gap
longer than rJ, already excluded. Set ε=exp(−rJ)/4.
If all the selected d-powers have distance ≤ε, their nearest
integers propagate by multiplication by the successive ratios:
the discrepancy is an integer of magnitude at most
(1+exp(rJ))ε<1. So the final phase distance is the first
distance multiplied by the last-to-first ratio, which is impossible
since that ratio exceeds q. At least one factor in the window
therefore has magnitude at most exp(−2ε²) in the Bernoulli
Fourier multiplier. The prime and ray may depend on the character;
the contraction is uniform.

Every fixed character receives one such factor per clean window.
The full Fourier coefficient is at most
exp(−c_D T^(1−2rτ)/L). With β=1−2rτ−α this is
at most exp(−c'_D T^β). Inversion sums at most q−1 coefficients,
absorbed by decreasing the constant since β>α. No simultaneous
Diophantine approximation for all inverse logs is needed.

## Limitation

The arithmetic starting floor 1/q is essential in this argument.
No uniform contraction for arbitrary real characters, no long
integer interval of subset sums, and no completeness conclusion
follow from it. It extends
[sliding modular correction for full rays](https://github.com/1337isnot1337/solved-conjectures/commit/8d85b9d)
to a different setting with a deletion budget; it is not an
improvement in modulus-versus-height cost for full rays.

## Exact bookkeeping diagnostic

The replay checks 1,582 synthetic windows, 7,543 exact nearest-integer
propagations, and 173,292 lower bounds from nonzero residues. It does
not simulate the true critical reserve or prove its gap bounds.

~~~js

let windows=0,recurrenceChecks=0,nonzeroMinChecks=0;
for(let T of [1000,5000,10000])for(let L of [20,37,80,105]){
 const W=37, events=[4,230,714,850,960].map(t=>T+t);
 const blocks=Math.floor(T/L);
 let contaminated=0;
 for(let i=0;i<blocks;i++){
  const x=T+i*L,y=x+L;
  if(events.some(e=>e-W<=y&&x<=e+W))contaminated++;
  windows++;
 }
 if(contaminated>events.length*(Math.floor(2*W/L)+3))throw Error("window charge");
}
for(let q=2n;q<=90n;q++)for(let h=1n;h<q;h++)for(let b of [3n,4n,7n]){
 let c=b;for(let i=0;i<5;i++,c*=b)for(let j of [1n,2n,3n]){
   const m=b**j, e=4n*m;
   const u=h*c, v=u*m, r=(2n*u+q)/(2n*q), s=(2n*v+q)/(2n*q);
   const abs=x=>x<0n?-x:x;
   if(e*abs(u-q*r)<=q&&e*abs(v-q*s)<=q){
     if(s!==m*r)throw Error("nearest integers did not propagate");
     recurrenceChecks++;
   }
   if(u%q!==0n){
     if(abs(u-q*r)<1n)throw Error("nonzero residue too small");
     nonzeroMinChecks++;
   }
 }
}
return {windows,recurrenceChecks,nonzeroMinChecks};
~~~
